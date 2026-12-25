#include <algorithm>
#include <atomic>
#include <chrono>
#include <climits>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <thread>
#include <vector>
using namespace std;
using u64 = uint64_t;
using i64 = int64_t;
using u32 = uint32_t;
using u128 = __uint128_t;

// Engine A for Erdos #1210:
// Certifies D(n) = M(n) - sum_{p < n} 1/p < 1 for all 7 <= n <= N
// using 100% outward-rounded integer fixed-point arithmetic at SCALE = 2^60.
// Active-item pruning: since z_p only increases during dual ascent, any composite with
// initial slack <= 0 stays <= 0 permanently and is discarded immediately.

static constexpr u64 SCALE = 1ULL << 60;
static inline u64 ceil_inv(u64 k) { return (SCALE + k - 1) / k; }
static inline u64 floor_inv(u64 k) { return SCALE / k; }

struct Item {
    u64 val;
    u64 zsum;
    u32 ps[8];
    int len;
};

int main(int argc, char** argv) {
    u32 N = (argc > 1) ? (u32)strtoul(argv[1], nullptr, 10) : 100000U;
    auto t0 = chrono::steady_clock::now();

    vector<u32> spf(N + 1, 0);
    for (u32 i = 2; i <= N; ++i) spf[i] = i;
    for (u32 i = 2; (u64)i * i <= N; ++i)
        if (spf[i] == i)
            for (u32 j = i * i; j <= N; j += i)
                if (spf[j] == j) spf[j] = i;

    vector<u32> primes;
    vector<u32> pi(N + 1, 0);
    vector<u128> pref_inv_p(N + 1, 0);
    for (u32 i = 2; i <= N; ++i) {
        pi[i] = pi[i - 1];
        pref_inv_p[i] = pref_inv_p[i - 1];
        if (spf[i] == i) {
            primes.push_back(i);
            ++pi[i];
            pref_inv_p[i] += floor_inv(i);
        }
    }

    auto upper_prime_tail = [&](u32 n, u32 sq, bool exact_mode) -> u128 {
        u128 sum = 0;
        u32 lo_p = sq + 1;
        if (lo_p >= n) return 0;
        if (exact_mode || n <= lo_p + 4096) {
            auto it = lower_bound(primes.begin(), primes.end(), lo_p);
            for (; it != primes.end() && *it < n; ++it) sum += ceil_inv(n - *it);
            return sum;
        }
        u32 cut = n - 4096;
        auto it = lower_bound(primes.begin(), primes.end(), cut);
        for (; it != primes.end() && *it < n; ++it) sum += ceil_inv(n - *it);
        u32 hi = cut - 1;
        while (hi >= lo_p) {
            u32 dist = n - hi;
            u32 w = max(1U, dist >> 8);
            u32 lo = (hi > lo_p + w - 1) ? (hi - w + 1) : lo_p;
            u32 cnt = pi[hi] - pi[lo - 1];
            if (cnt > 0) sum += (u128)cnt * ceil_inv(dist);
            if (lo == lo_p) break;
            hi = lo - 1;
        }
        return sum;
    };

    auto certify_one = [&](u32 n, u32 num_c, u32 den_c, bool exact_tail,
                           vector<u64>& z_small, vector<u32>& rad_seen, vector<Item>& items,
                           vector<u32>& active_primes, vector<u32>& p_stamp, u32& stamp_id,
                           vector<u64>& sls) -> i64 {
        u32 sq = (u32)sqrt((double)n);
        while ((u64)(sq + 1) * (sq + 1) <= n) ++sq;
        while ((u64)sq * sq > n) --sq;

        u128 pos = ceil_inv(n - 1) + upper_prime_tail(n, sq, exact_tail);
        u128 neg = pref_inv_p[n - 1];

        u32 n_sp = pi[sq];
        for (u32 idx = 0; idx < n_sp; ++idx) {
            u32 p = primes[idx];
            u64 mp = p;
            while (mp * p < n) mp *= p;
            u64 zp1 = ceil_inv(n - mp);
            u64 zp2 = (u64)(((u128)SCALE * num_c + (u128)den_c * p - 1) / ((u128)den_c * p));
            u64 zp = max(zp1, zp2);
            z_small[p] = zp;
            pos += zp;
        }

        u32 K_cut = min(n - 2, (u32)(((u64)sq * den_c) / num_c + 2));
        items.clear();
        active_primes.clear();
        ++stamp_id;

        for (u32 k = 1; k <= K_cut; ++k) {
            u32 a = n - k;
            u32 tmp = a, rad = 1;
            Item it;
            it.len = 0;
            u128 zsum = 0;
            while (tmp > 1) {
                u32 p = spf[tmp];
                it.ps[it.len++] = p;
                rad *= p;
                zsum += (p <= sq) ? z_small[p] : ceil_inv(n - p);
                while (tmp % p == 0) tmp /= p;
            }
            if (it.len < 2) continue;
            if (rad_seen[rad] == n) continue;
            rad_seen[rad] = n;
            u64 val = ceil_inv(k);
            if ((u128)val <= zsum) continue; // Permanently inactive since z_p only increases!
            it.val = val;
            it.zsum = (u64)zsum;
            items.push_back(it);
            for (int j = 0; j < it.len; ++j) {
                u32 q = it.ps[j];
                if (q <= sq && p_stamp[q] != stamp_id) {
                    p_stamp[q] = stamp_id;
                    active_primes.push_back(q);
                }
            }
        }
        sort(active_primes.begin(), active_primes.end());

        // Ascending-prime dual coordinate ascent over ONLY active items and active primes!
        for (int sweep = 0; sweep < 5; ++sweep) {
            bool changed = false;
            for (u32 p : active_primes) {
                sls.clear();
                for (const auto& it : items) {
                    if (it.val <= it.zsum) continue;
                    for (int j = 0; j < it.len; ++j) {
                        if (it.ps[j] == p) {
                            sls.push_back(it.val - it.zsum);
                            break;
                        }
                    }
                }
                if (sls.size() >= 2) {
                    nth_element(sls.begin(), sls.begin() + 1, sls.end(), greater<u64>());
                    u64 delta = sls[1];
                    if (delta > 0) {
                        z_small[p] += delta;
                        pos += delta;
                        changed = true;
                        for (auto& it : items) {
                            for (int j = 0; j < it.len; ++j) {
                                if (it.ps[j] == p) {
                                    it.zsum += delta;
                                    break;
                                }
                            }
                        }
                    }
                }
            }
            if (!changed) break;
        }

        for (const auto& it : items) {
            if (it.val > it.zsum) pos += (it.val - it.zsum);
        }
        return (i64)((__int128)pos - (__int128)neg);
    };

    const u32 BLK = 25000;
    u32 n_blks = (N + BLK - 1) / BLK;
    struct Res {
        u32 alerts = 0, fallbacks = 0;
        i64 max_ub = INT64_MIN; u32 max_n = 0;
        i64 max_ub_gt100k = INT64_MIN; u32 max_n_gt100k = 0;
        i64 max_ub_gt1m = INT64_MIN; u32 max_n_gt1m = 0;
        vector<pair<u32, i64>> alert_list;
    };
    vector<Res> bres(n_blks);
    atomic<u32> next_blk{0};

    auto worker = [&]() {
        u32 sq_max = (u32)sqrt((double)N) + 10;
        vector<u64> z_small(sq_max + 1, 0);
        vector<u32> rad_seen(N + 1, 0);
        vector<u32> p_stamp(sq_max + 1, 0);
        u32 stamp_id = 0;
        vector<Item> items; items.reserve(256);
        vector<u32> active_primes; active_primes.reserve(128);
        vector<u64> sls; sls.reserve(128);

        while (true) {
            u32 bid = next_blk.fetch_add(1);
            if (bid >= n_blks) break;
            u32 lo = max(7U, bid * BLK + 1);
            u32 hi = min(N, (bid + 1) * BLK);
            Res r;
            for (u32 n = lo; n <= hi; ++n) {
                i64 ub = certify_one(n, 1, 5, false, z_small, rad_seen, items, active_primes, p_stamp, stamp_id, sls);
                if (ub >= (i64)(SCALE - SCALE / 50)) {
                    ++r.fallbacks;
                    i64 ub2 = certify_one(n, 1, 10, true, z_small, rad_seen, items, active_primes, p_stamp, stamp_id, sls);
                    if (ub2 < ub) ub = ub2;
                }
                if (ub >= (i64)SCALE) {
                    ++r.alerts;
                    r.alert_list.push_back({n, ub});
                }
                if (ub > r.max_ub) { r.max_ub = ub; r.max_n = n; }
                if (n > 100000 && ub > r.max_ub_gt100k) { r.max_ub_gt100k = ub; r.max_n_gt100k = n; }
                if (n > 1000000 && ub > r.max_ub_gt1m) { r.max_ub_gt1m = ub; r.max_n_gt1m = n; }
            }
            bres[bid] = std::move(r);
        }
    };

    thread tA(worker), tB(worker);
    tA.join(); tB.join();

    u32 tot_alerts = 0, tot_fb = 0;
    i64 max_all = INT64_MIN, max_100k = INT64_MIN, max_1m = INT64_MIN;
    u32 mn_all = 0, mn_100k = 0, mn_1m = 0;
    for (u32 bid = 0; bid < n_blks; ++bid) {
        tot_alerts += bres[bid].alerts;
        tot_fb += bres[bid].fallbacks;
        if (bres[bid].max_ub > max_all) { max_all = bres[bid].max_ub; mn_all = bres[bid].max_n; }
        if (bres[bid].max_ub_gt100k > max_100k) { max_100k = bres[bid].max_ub_gt100k; mn_100k = bres[bid].max_n_gt100k; }
        if (bres[bid].max_ub_gt1m > max_1m) { max_1m = bres[bid].max_ub_gt1m; mn_1m = bres[bid].max_n_gt1m; }
        for (auto [an, aub] : bres[bid].alert_list) {
            cout << "ALERT n=" << an << " ub=" << fixed << setprecision(9) << ((double)aub / (double)SCALE) << "\n";
        }
    }
    auto t1 = chrono::steady_clock::now();
    cout << "ENGINE=A N=" << N << " alerts=" << tot_alerts << " fallbacks=" << tot_fb
         << " max_all=" << fixed << setprecision(6) << ((double)max_all / (double)SCALE) << "@" << mn_all
         << " max_gt100k=" << (mn_100k ? ((double)max_100k / (double)SCALE) : 0.0) << "@" << mn_100k
         << " max_gt1m=" << (mn_1m ? ((double)max_1m / (double)SCALE) : 0.0) << "@" << mn_1m
         << " elapsed_s=" << setprecision(3) << chrono::duration<double>(t1 - t0).count() << "\n";
    return 0;
}
