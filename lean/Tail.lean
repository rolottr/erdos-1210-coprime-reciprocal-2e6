import Obstruction
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Averaging over a prescribed primorial residue class

We retain a prefix with an exceptional prime and allow the remaining distances
to run all the way to n−1. This file concerns a fixed-factor relaxation of the
self-rough sum. The prime benchmark in Erdős 1210 is a different quantity.
-/

open Finset Real

namespace Shifted

noncomputable section

def freq (d : ℕ) : ℝ := 1 / ((d : ℝ) * log d)

lemma freq_nonneg {d : ℕ} (h : 2 ≤ d) : 0 ≤ freq d := by
  have hd : (1:ℝ) < d := by exact_mod_cast h
  have := log_pos hd
  unfold freq
  positivity

lemma log_ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y - x) / y ≤ log y - log x := by
  have := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at this
  rw [sub_div, div_self hy.ne']
  linarith

lemma freq_step {n : ℕ} (h : 2 ≤ n) :
    freq (n+1) ≤ log (log ((n+1 : ℕ) : ℝ)) - log (log (n : ℝ)) := by
  have hn : (1 : ℝ) < n := by exact_mod_cast h
  have hn' : (1 : ℝ) < ((n+1 : ℕ) : ℝ) := by push_cast; linarith
  apply le_trans _ (log_ratio (log_pos hn) (log_pos hn'))
  unfold freq
  rw [show ∀ x y : ℝ, 1 / (x*y) = 1 / x / y by intros; simp [div_eq_mul_inv, mul_comm]]
  apply div_le_div_of_nonneg_right _ (log_pos hn').le
  simpa using log_ratio (zero_lt_one.trans hn) (zero_lt_one.trans hn')

lemma freq_sum {X : ℕ} (hx : 2 ≤ X) :
    ∑ d ∈ Icc 3 X, freq d ≤ log (log X) - log (log 2) := by
  induction X, hx using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [sum_Icc_succ_top (show 3 ≤ n+1 by omega)]
    linarith [freq_step h]

def stepSize (K : ℕ) := K * primorial K
def ceiling (K : ℕ) := 2 * stepSize K ^ 2
def multipliers (r K : ℕ) := (Icc 1 K).filter (fun m => ¬ r ∣ m)

def logCost : ℝ := 1 + log 12 + |log (log 2)|

lemma logCost_pos : 0 < logCost := by
  have := log_pos (show (1:ℝ) < 12 by norm_num)
  unfold logCost
  positivity

lemma step_bounds {K : ℕ} (hK : 2 ≤ K) :
    K < stepSize K ∧ 2 ≤ ceiling K * K := by
  have h : 2 ≤ primorial K := by simpa using primorial_mono hK
  have hl : K < stepSize K := by unfold stepSize; nlinarith
  have hpos : 1 ≤ stepSize K ^ 2 := Nat.one_le_pow _ _ (by omega)
  exact ⟨hl, by unfold ceiling; nlinarith⟩

lemma log_ceiling {K : ℕ} (hK : 2 ≤ K) :
    log ((ceiling K * K : ℕ) : ℝ) ≤ 12 * K := by
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hkpos : (0 : ℝ) < K := by linarith
  have hp : (0 : ℝ) < primorial K := by exact_mod_cast primorial_pos K
  have hθ : log (primorial K : ℝ) ≤ log 4 * K := by
    have := Chebyshev.theta_le_log4_mul_x hkpos.le
    rwa [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at this
  have h₂ := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have h₄ := log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
  unfold ceiling stepSize
  push_cast
  rw [log_mul (by positivity) hkpos.ne', log_mul (by norm_num) (by positivity),
    log_pow, log_mul hkpos.ne' hp.ne']
  push_cast
  nlinarith [log_le_sub_one_of_pos hkpos, mul_le_mul_of_nonneg_right h₄ hkpos.le]

lemma harmonic_mass (K : ℕ) : (harmonic K : ℝ) = mass (Icc 1 K) := by
  simp [harmonic_eq_sum_Icc, mass, one_div]

lemma mass_ge_one {K : ℕ} (hK : 2 ≤ K) : 1 ≤ mass (Icc 1 K) := by
  have h := mass_mono (show ({1} : Finset ℕ) ⊆ Icc 1 K by
    exact singleton_subset_iff.mpr (mem_Icc.mpr ⟨le_rfl, by omega⟩))
  simpa [mass] using h

lemma loglog_le {K : ℕ} (hK : 2 ≤ K) :
    log (log ((ceiling K * K : ℕ) : ℝ)) - log (log 2) ≤ logCost * mass (Icc 1 K) := by
  have hN : (1 : ℝ) < ((ceiling K * K : ℕ) : ℝ) := by exact_mod_cast (step_bounds hK).2
  have hkpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hlog := log_le_log (log_pos hN) (log_ceiling hK)
  rw [log_mul (by norm_num) hkpos.ne'] at hlog
  have h := log_add_one_le_harmonic K
  rw [harmonic_mass] at h
  have hk := (log_le_log hkpos (show (K:ℝ) ≤ ↑(K+1 : ℕ) by push_cast; linarith)).trans h
  have hc : 0 ≤ log 12 + |log (log 2)| :=
    add_nonneg (log_pos (by norm_num)).le (abs_nonneg _)
  have hm := mul_le_mul_of_nonneg_left (mass_ge_one hK) hc
  unfold logCost
  linarith [neg_le_abs (log (log 2))]

lemma multipliers_mass {K r : ℕ} (hr : r.Prime) :
    mass (Icc 1 K) ≤ 2 * mass (multipliers r K) := by
  let S := (Icc 1 K).filter (fun m => r ∣ m)
  have hsub : S ⊆ (Icc 1 K).image (fun p => r*p) := by
    intro m hm
    obtain ⟨hm, hd⟩ := mem_filter.mp hm
    obtain ⟨hmpos, hmk⟩ := mem_Icc.mp hm
    refine mem_image.mpr ⟨m/r, mem_Icc.mpr ⟨?_, (Nat.div_le_self _ _).trans hmk⟩,
      Nat.mul_div_cancel' hd⟩
    exact (Nat.le_div_iff_mul_le hr.pos).mpr (by simpa using Nat.le_of_dvd hmpos hd)
  have h := mass_mono hsub
  rw [bonus_mass hr] at h
  have he : mass S + mass (multipliers r K) = mass (Icc 1 K) :=
    sum_filter_add_sum_filter_not _ (fun m => r ∣ m) _
  have half : mass S ≤ mass (Icc 1 K) / 2 := h.trans
    (div_le_div_of_nonneg_left (sum_nonneg (by intros; positivity)) (by norm_num)
      (by exact_mod_cast hr.two_le))
  linarith

def eligible (b r K : ℕ) : Finset ℕ :=
  (Ioc (b*K) (ceiling K)).filter
    (fun d => ∀ m ∈ multipliers r K, Nat.Coprime m d)

variable {b K r : ℕ}

lemma eligible_bounds (hb : 1 ≤ b) {d : ℕ} (hd : d ∈ eligible b r K) :
    K < d ∧ d ≤ ceiling K :=
  ⟨(Nat.le_mul_of_pos_left K hb).trans_lt (mem_Ioc.mp (mem_filter.mp hd).1).1,
   (mem_Ioc.mp (mem_filter.mp hd).1).2⟩

lemma product_inj :
    Set.InjOn (fun a : ℕ × ℕ => a.1 * a.2) ↑(eligible b r K ×ˢ multipliers r K) := by
  rintro ⟨d,m⟩ h₁ ⟨e,k⟩ h₂ h
  obtain ⟨hd, hm⟩ := mem_product.mp h₁
  obtain ⟨he, hk⟩ := mem_product.mp h₂
  change d * m = e * k at h
  have hmk : m ∣ k := ((mem_filter.mp he).2 m hm).dvd_of_dvd_mul_left
    (show m ∣ e*k by rw [← h]; exact dvd_mul_left _ _)
  have hkm : k ∣ m := ((mem_filter.mp hd).2 k hk).dvd_of_dvd_mul_left
    (show k ∣ d*m by rw [h]; exact dvd_mul_left _ _)
  have heq := Nat.dvd_antisymm hmk hkm
  subst k
  have hpos : 0 < m := (mem_Icc.mp (mem_filter.mp hm).1).1
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right hpos h) rfl

lemma freq_product {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) (hm' : m ≤ d) :
    freq d * (1 / (m : ℝ)) ≤ 2 * freq (d*m) := by
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hmpos : (0:ℝ) < m := by exact_mod_cast hm
  have hdpos : (0:ℝ) < d := by linarith
  have hld := log_pos hd'
  have hlm := log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
  have hsum : 0 < log d + log m := by linarith
  have hle := log_le_log hmpos (show (m:ℝ) ≤ d by exact_mod_cast hm')
  unfold freq
  rw [Nat.cast_mul, log_mul hdpos.ne' hmpos.ne']
  field_simp
  linarith

lemma eligible_cost (hK : 2 ≤ K) (hb : 1 ≤ b) (hr : r.Prime) :
    ∑ d ∈ eligible b r K, freq d ≤ 4 * logCost := by
  let D := eligible b r K
  let U := multipliers r K
  let g : ℕ × ℕ → ℕ := fun a => a.1 * a.2
  have hsub : (D ×ˢ U).image g ⊆ Icc 3 (ceiling K * K) := by
    intro x hx
    obtain ⟨⟨d,m⟩, hdm, rfl⟩ := mem_image.mp hx
    obtain ⟨hd, hm⟩ := mem_product.mp hdm
    obtain ⟨hk, hdc⟩ := eligible_bounds hb hd
    obtain ⟨hp, hmk⟩ := mem_Icc.mp (mem_filter.mp hm).1
    change 1 ≤ m at hp
    change K < d at hk
    exact mem_Icc.mpr ⟨le_trans (show 3 ≤ d by omega) (Nat.le_mul_of_pos_right d hp),
      Nat.mul_le_mul hdc hmk⟩
  have hinj : Set.InjOn g ↑(D ×ˢ U) := product_inj
  have hsum : (∑ d ∈ D, freq d) * mass U ≤ 2 * (logCost * mass (Icc 1 K)) := by
    calc
      _ = ∑ a ∈ D ×ˢ U, freq a.1 * (1 / (a.2 : ℝ)) := by
        rw [sum_product, sum_mul]
        exact sum_congr rfl fun d _ => by rw [mass, mul_sum]
      _ ≤ ∑ a ∈ D ×ˢ U, 2 * freq (g a) := by
        refine sum_le_sum ?_
        rintro ⟨d,m⟩ hdm
        obtain ⟨hd, hm⟩ := mem_product.mp hdm
        obtain ⟨hp, hmk⟩ := mem_Icc.mp (mem_filter.mp hm).1
        have hkd := (eligible_bounds hb hd).1
        exact freq_product (hK.trans hkd.le) hp (hmk.trans hkd.le)
      _ = 2 * ∑ x ∈ (D ×ˢ U).image g, freq x := by rw [sum_image hinj, mul_sum]
      _ ≤ 2 * ∑ x ∈ Icc 3 (ceiling K * K), freq x := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_sum_of_subset_of_nonneg hsub
          (fun x hx _ => freq_nonneg (le_trans (by decide : 2 ≤ 3) (mem_Icc.mp hx).1))
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((freq_sum (step_bounds hK).2).trans (loglog_le hK)) (by norm_num)
  have hm : 0 < mass U := by
    have hu : mass (Icc 1 K) ≤ 2 * mass U := multipliers_mass hr
    linarith [mass_ge_one hK]
  apply le_of_mul_le_mul_right _ hm
  have hh := mul_le_mul_of_nonneg_left (multipliers_mass (K := K) hr) logCost_pos.le
  change (∑ d ∈ D, freq d) * mass U ≤ 4 * logCost * mass U
  unfold U at *
  linarith

def medium (b K d : ℕ) : Finset ℕ :=
  (primesTo d).filter (fun p => d < b * p ∧ p ≤ 2 * stepSize K)

lemma medium_bound {d : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b) (hbd : b*b ≤ d) :
    mass (medium b K d) ≤ (2 * b * log 4) / log d := by
  have hd1 : (1:ℝ) < d := by exact_mod_cast hd
  have hld := log_pos hd1
  have hd0 : (0:ℝ) < d := by linarith
  have hb0 : (0:ℝ) < b := by exact_mod_cast hb
  have theta : ∑ p ∈ primesTo d, log (p:ℝ) ≤ log 4 * d := by
    have h := Chebyshev.theta_le_log4_mul_x hd0.le
    rw [Chebyshev.theta_eq_sum_primesLE_log] at h
    exact h
  have hsum : ∑ p ∈ medium b K d, log (p:ℝ) ≤ log 4 * d := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) theta
    intro p hp _
    exact log_nonneg (by exact_mod_cast (mem_primesTo.mp hp).1.pos)
  unfold mass
  calc
    _ ≤ ∑ p ∈ medium b K d, (2 * b / ((d:ℝ) * log d)) * log p := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hprime, hlt, _⟩ := mem_filter.mp hp
      have hp1 := (mem_primesTo.mp hprime).1.one_lt
      have hl : (1:ℝ) < p := by exact_mod_cast hp1
      have hdp : d ≤ p*p := by
        have : b ≤ p := le_of_mul_le_mul_left (hbd.trans hlt.le) hb
        exact hlt.le.trans (Nat.mul_le_mul_right _ this)
      have hdpp := log_le_log hd0 (show (d:ℝ) ≤ (p:ℝ)*p by exact_mod_cast hdp)
      have hp0 : (0:ℝ) < p := by linarith
      rw [log_mul hp0.ne' hp0.ne'] at hdpp
      have hl' : (d:ℝ) < (b:ℝ)*p := by exact_mod_cast hlt
      have h₁ := mul_le_mul_of_nonneg_left hdpp hd0.le
      have h₂ := mul_le_mul_of_nonneg_right hl'.le (log_pos hl).le
      field_simp
      linarith
    _ = (2 * b / ((d:ℝ) * log d)) * ∑ p ∈ medium b K d, log p := (mul_sum ..).symm
    _ ≤ (2 * b / ((d:ℝ) * log d)) * (log 4 * d) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by field_simp

def endpoint (a K j : ℕ) := a + stepSize K * (j+1)

lemma step_coprime {p : ℕ} (hK : 2 ≤ K) (hp : p.Prime) (hkp : K < p) :
    p.Coprime (stepSize K) := by
  refine Nat.coprime_mul_iff_right.mpr ⟨hp.coprime_iff_not_dvd.mpr ?_, ?_⟩
  · intro hd
    exact hkp.not_ge (Nat.le_of_dvd (by omega) hd)
  · change p.Coprime (∏ q ∈ primesTo K, q)
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨hq, hl⟩ := mem_primesTo.mp hq
    exact (Nat.coprime_primes hp hq).mpr (hl.trans_lt hkp).ne'

lemma endpoints (hK : 2 ≤ K) {a j : ℕ} (ha : a < stepSize K)
    (hj : j ∈ range (stepSize K)) : K < endpoint a K j ∧ endpoint a K j ≤ ceiling K := by
  have h₁ := (step_bounds hK).1
  have h₂ : stepSize K ≤ stepSize K ^ 2 := by nlinarith
  have h₃ : stepSize K ≤ stepSize K * (j+1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos j)
  have h₄ := Nat.mul_le_mul_left (stepSize K) (show j+1 ≤ stepSize K from mem_range.mp hj)
  unfold endpoint ceiling
  constructor <;> nlinarith

lemma pattern_start {t : ℕ} (hK : 2 ≤ K) (hr : r.Prime) (hrK : r ≤ K)
    (ht : 1 ≤ t) (htr : t < r) :
    ∃ a : ℕ, a < stepSize K ∧ ∀ j : ℕ,
      Pattern (endpoint a K j) r t K ∧ MissingOne (endpoint a K j) r K := by
  obtain ⟨n, _, hn⟩ := realize hr htr K K
  have hpos : 0 < stepSize K := (show 0 < K by omega).trans (step_bounds hK).1
  refine ⟨n % stepSize K, Nat.mod_lt _ hpos, fun j => ?_⟩
  have he : n ≡ endpoint (n % stepSize K) K j [MOD stepSize K] := by
    exact Nat.modEq_add_modulus_mul_iff.mpr (by simp [Nat.ModEq])
  have hall : ∀ p : ℕ, p.Prime → p ≤ K →
      n ≡ endpoint (n % stepSize K) K j [MOD p] := by
    intro p hp hpk
    have hdiv : p ∣ primorial K :=
      dvd_prod_of_mem id (mem_primesTo.mpr ⟨hp, hpk⟩)
    exact he.of_dvd (dvd_mul_of_dvd_right hdiv K)
  have hres : endpoint (n % stepSize K) K j % r = t :=
    (show endpoint (n % stepSize K) K j % r = n % r from (hall _ hr hrK).symm).trans hn.1
  have hd : ∀ p : ℕ, p.Prime → p ≤ K → p ≠ r → p ∣ endpoint (n % stepSize K) K j := by
    intro p hp hpk hne
    exact Nat.modEq_zero_iff_dvd.mp ((hall p hp hpk).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr (hn.2 _ hp hpk hne)))
  exact ⟨⟨hres, hd⟩, ⟨fun h => by have := Nat.mod_eq_zero_of_dvd h; omega, hd⟩⟩

def hits (a K d p : ℕ) : Finset ℕ :=
  (range (stepSize K)).filter (fun j => d % p = endpoint a K j % p)

theorem hits_card {a d p : ℕ} (hK : 2 ≤ K) (hp : p.Prime)
    (hkp : K < p) (hup : p ≤ 2 * stepSize K) :
    ((hits a K d p).card : ℝ) ≤ (3 * stepSize K : ℝ) / p := by
  have h : (hits a K d p).card ≤ (range (stepSize K / p + 1)).card := by
    refine card_le_card_of_injOn (fun j => j/p) ?_ ?_
    · intro j hj
      have hj' := (mem_range.mp (mem_filter.mp hj).1).le
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hj'))
    · intro i hi j hj hij
      have h₁ : d ≡ endpoint a K i [MOD p] := (mem_filter.mp hi).2
      have h₂ : d ≡ endpoint a K j [MOD p] := (mem_filter.mp hj).2
      have h₃ : stepSize K * (i+1) ≡ stepSize K * (j+1) [MOD p] :=
        Nat.ModEq.add_left_cancel' a (h₁.symm.trans h₂)
      have h₄ : i+1 ≡ j+1 [MOD p] :=
        Nat.ModEq.cancel_left_of_coprime (step_coprime hK hp hkp) h₃
      have hmod : i % p = j % p := Nat.ModEq.add_right_cancel' 1 h₄
      change i / p = j / p at hij
      exact (Nat.mod_add_div i p).symm.trans
        ((congrArg₂ (· + ·) hmod (congrArg (p * ·) hij)).trans (Nat.mod_add_div j p))
  rw [card_range] at h
  apply (le_div_iff₀ (by exact_mod_cast hp.pos)).mpr
  have h' : (hits a K d p).card * p ≤ 3 * stepSize K := by
    apply (Nat.mul_le_mul_right p h).trans
    rw [add_mul, one_mul]
    have := Nat.div_mul_le_self (stepSize K) p
    omega
  exact_mod_cast h'

def penalty (b r K n : ℕ) : ℝ :=
  ∑ d ∈ eligible b r K, ∑ p ∈ medium b K d,
    if d % p = n % p then 1 / (d : ℝ) else 0

def avgCost (b : ℕ) : ℝ := 3 * (2 * b * log 4) * (4 * logCost)

lemma sum_penalty (a : ℕ) (hK : 2 ≤ K) (hr : r.Prime) (hb : 1 ≤ b) (hbk : b ≤ K) :
    ∑ j ∈ range (stepSize K), penalty b r K (endpoint a K j) ≤
      (stepSize K : ℝ) * avgCost b := by
  let V : ℝ := 3 * stepSize K * (2 * b * log 4)
  have hv : 0 ≤ V := by
    have := log_pos (show (1:ℝ) < 4 by norm_num)
    unfold V
    positivity
  unfold penalty
  rw [sum_comm]
  calc
    _ ≤ ∑ d ∈ eligible b r K, V * freq d := by
      refine sum_le_sum ?_
      intro d hd
      have h₁ := (eligible_bounds hb hd).1
      have hd' := hK.trans h₁.le
      have hdp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
      have hbd := (mem_Ioc.mp (mem_filter.mp hd).1).1
      have hbd' := (Nat.mul_le_mul_left b hbk).trans hbd.le
      rw [sum_comm]
      calc
        _ ≤ ∑ p ∈ medium b K d, ((3 * stepSize K : ℝ) / d) * (1 / (p:ℝ)) := by
          refine sum_le_sum ?_
          intro p hp
          obtain ⟨hp', hlt, hup⟩ := mem_filter.mp hp
          have hpr := (mem_primesTo.mp hp').1
          have hkp : K < p := lt_of_mul_lt_mul_left (hbd.trans hlt) (by omega)
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          calc
            _ ≤ ((3 * stepSize K : ℝ) / p) * (1 / (d:ℝ)) :=
              mul_le_mul_of_nonneg_right (hits_card (a := a) (d := d) hK hpr hkp hup)
                (by positivity)
            _ = _ := by ring
        _ = ((3 * stepSize K : ℝ) / d) * mass (medium b K d) := by rw [mass, mul_sum]
        _ ≤ ((3 * stepSize K : ℝ) / d) * ((2 * b * log 4) / log d) :=
          mul_le_mul_of_nonneg_left (medium_bound hd' hb hbd') (by positivity)
        _ = _ := by unfold V freq; ring
    _ = V * ∑ d ∈ eligible b r K, freq d := (mul_sum ..).symm
    _ ≤ V * (4 * logCost) := mul_le_mul_of_nonneg_left (eligible_cost hK hb hr) hv
    _ = _ := by unfold V avgCost; ring

lemma one_endpoint (a : ℕ) (hK : 2 ≤ K) (hr : r.Prime) (hb : 1 ≤ b) (hbk : b ≤ K) :
    ∃ j ∈ range (stepSize K), penalty b r K (endpoint a K j) ≤ avgCost b := by
  by_contra! h
  have hnonempty : (range (stepSize K)).Nonempty :=
    nonempty_range_iff.mpr (by have := (step_bounds hK).1; omega)
  have hlt := sum_lt_sum_of_nonempty hnonempty h
  rw [sum_const, nsmul_eq_mul, card_range] at hlt
  exact hlt.not_ge (sum_penalty a hK hr hb hbk)

variable {n : ℕ}

lemma mass_union_le (D E : Finset ℕ) : mass (D ∪ E) ≤ mass D + mass E := by
  have he : mass (D ∪ E) + mass (D ∩ E) = mass D + mass E :=
    sum_union_inter
  have h : 0 ≤ mass (D ∩ E) := sum_nonneg (by intros; positivity)
  linarith

def far (n : ℕ) := (range n).filter (fun d => n ≤ 2*d)

lemma far_bound (hn : 0 < n) : mass (far n) ≤ 2 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ ∑ _d ∈ far n, (2:ℝ) / n := by
      refine sum_le_sum ?_
      intro d hd
      have h := (mem_filter.mp hd).2
      have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      exact (div_le_div_iff₀ hd' hp).mpr (by rw [one_mul]; exact_mod_cast h)
    _ ≤ ∑ _d ∈ range n, (2:ℝ) / n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp

lemma short_bound (b : ℕ) (hK : 2 ≤ K) : mass (Ioc K (b*K)) ≤ b := by
  have hp : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  calc
    _ ≤ ∑ _d ∈ Ioc K (b*K), (1:ℝ) / K := by
      refine sum_le_sum ?_
      intro d hd
      exact one_div_le_one_div_of_le hp (by exact_mod_cast (mem_Ioc.mp hd).1.le)
    _ ≤ ∑ _d ∈ Icc 1 (b*K), (1:ℝ) / K := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
      intro d hd
      obtain ⟨hl, hu⟩ := mem_Ioc.mp hd
      exact mem_Icc.mpr ⟨by omega, hu⟩
    _ = _ := by
      rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
      push_cast
      field_simp

lemma eligible_of_cut (hs : MissingOne n r K) (hn : n ≤ ceiling K)
    {d : ℕ} (hd : d ∈ cut n b (n-1)) (hbd : b*K < d) :
    d ∈ eligible b r K := by
  obtain ⟨⟨hpos, hu⟩, hcut⟩ := mem_cut.mp hd
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hbd, by omega⟩, ?_⟩
  intro m hm
  obtain ⟨hm, hmr⟩ := mem_filter.mp hm
  obtain ⟨hmpos, hmk⟩ := mem_Icc.mp hm
  apply Nat.coprime_of_dvd
  intro p hp hpm hpd
  have hpk := (Nat.le_of_dvd hmpos hpm).trans hmk
  have hpn := hs.2 _ hp hpk (by rintro rfl; contradiction)
  exact (not_lt.mpr ((Nat.mul_le_mul_left b hpk).trans hbd.le))
    (hcut _ hp (Nat.dvd_sub hpn hpd))

lemma medium_exists (hn : n ≤ ceiling K)
    {d : ℕ} (hd : d ∈ cut n b (n-1)) (hs : 2*d < n) (hr : ¬ Rough n d) :
    ∃ p ∈ medium b K d, d % p = n % p := by
  obtain ⟨⟨hpos, _⟩, hcut⟩ := mem_cut.mp hd
  unfold Rough at hr
  push Not at hr
  obtain ⟨q, hq, hqd, hle⟩ := hr
  let p := (n-d).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdiv : p ∣ n-d := Nat.minFac_dvd _
  have hpd : p ≤ d := (Nat.minFac_le_of_dvd hq.two_le hqd).trans hle
  have hnp : ¬(n-d).Prime := by
    intro h
    have heq : p = n-d := h.minFac_eq
    omega
  have hsq : p*p ≤ n-d :=
    (Nat.le_div_iff_mul_le hp.pos).mp (Nat.minFac_le_div (by omega) hnp)
  have hup : p ≤ 2 * stepSize K := by
    unfold ceiling at hn
    by_contra! h
    nlinarith [Nat.sub_le n d]
  exact ⟨p, mem_filter.mpr ⟨mem_primesTo.mpr ⟨hp,hpd⟩, hcut p hp hpdiv, hup⟩,
    (Nat.modEq_iff_dvd' (by omega : d ≤ n)).mpr hpdiv⟩

lemma tail_decomposition (hs : MissingOne n r K) (hn : n ≤ ceiling K)
    (hK : 2 ≤ K) (hkn : K < n) :
    mass (cut n b (n-1)) ≤ mass (cut n b K) + mass (lowerTail n K)
      + b + 2 + penalty b r K n := by
  let S := cut n b K ∪ lowerTail n K
  let U := S ∪ Ioc K (b*K)
  let V := U ∪ far n
  let D := cut n b (n-1)
  have hV : mass V ≤ mass (cut n b K) + mass (lowerTail n K) + b + 2 := by
    exact (mass_union_le _ _).trans (add_le_add
      ((mass_union_le _ _).trans (add_le_add (mass_union_le _ _) (short_bound b hK)))
      (far_bound (by omega)))
  have key : ∀ d ∈ D \ V, d ∈ eligible b r K ∧
      ∃ p ∈ medium b K d, d % p = n % p := by
    intro d hd
    obtain ⟨hd, hv⟩ := mem_sdiff.mp hd
    have hd' := mem_cut.mp hd
    have hdpos := hd'.1.1
    have hdn := hd'.1.2
    have hkd : K < d := by
      by_contra! h
      exact hv (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_cut.mpr ⟨⟨hdpos,h⟩,hd'.2⟩))))
    have hbd : b*K < d := by
      by_contra! h
      exact hv (mem_union_left _ (mem_union_right _ (mem_Ioc.mpr ⟨hkd,h⟩)))
    have hfar : 2*d < n := by
      by_contra! h
      exact hv (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩))
    have hr : ¬ Rough n d := by
      intro h
      have ha : d ∈ autoSet n := mem_auto.mpr ⟨⟨hdpos,by omega⟩,h⟩
      exact hv (mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨ha,hkd⟩))))
    exact ⟨eligible_of_cut hs hn hd hbd, medium_exists hn hd hfar hr⟩
  let f : ℕ → ℕ → ℝ := fun d p => if d % p = n % p then 1 / (d:ℝ) else 0
  have hf : ∀ d p, 0 ≤ f d p := by
    intro d p
    unfold f
    split <;> positivity
  have hpen : mass (D \ V) ≤ penalty b r K n := by
    calc
      _ ≤ ∑ d ∈ D \ V, ∑ p ∈ medium b K d, f d p := by
        refine sum_le_sum ?_
        intro d hd
        obtain ⟨p, hp, hmod⟩ := (key _ hd).2
        have h := single_le_sum (f := f d) (fun q _ => hf _ q) hp
        simpa only [f, ite_eq_left hmod] using h
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun d hd => (key _ hd).1)
        (fun d _ _ => sum_nonneg (fun p _ => hf d p))
  have hsub : D ⊆ V ∪ (D \ V) := by
    intro d hd
    by_cases h : d ∈ V
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hd,h⟩)
  exact (mass_mono hsub).trans ((mass_union_le _ _).trans (add_le_add hV hpen))

/-- The gap holds over the full interval, for arbitrarily large endpoints.
There is no uniform additive loss bound for any fixed multiplier b. -/
theorem fixed_cutoff_gap (b : ℕ) (hb : 1 ≤ b) (C : ℝ) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∃ A : Finset ℕ,
      (∀ a ∈ A, 1 ≤ a ∧ a < n) ∧
      (∀ a ∈ A, ∀ c ∈ A, a ≠ c → a.Coprime c) ∧
      mass (cut n b (n-1)) + C < ∑ a ∈ A, 1 / ((n : ℝ) - a) := by
  obtain ⟨r, hrb, hr⟩ := Nat.exists_infinite_primes (b + 1)
  let B : ℝ := C + b + 2 + avgCost b + mass (range (b*r))
  obtain ⟨t, ht, htr, T, hT, hmass⟩ := heavy_class hr (B * (r:ℝ))
  let K := max (max r N) (T.sup (fun p => r*p))
  have hrK : r ≤ K := (le_max_left r N).trans (le_max_left _ _)
  have hNK : N ≤ K := (le_max_right r N).trans (le_max_left _ _)
  have hK := hr.two_le.trans hrK
  obtain ⟨a, ha, hpat⟩ := pattern_start hK hr hrK ht htr
  obtain ⟨j, hj, hjcost⟩ := one_endpoint a hK hr hb (by omega)
  let n := endpoint a K j
  obtain ⟨hkn, hn⟩ := endpoints hK ha hj
  obtain ⟨hpat', hs⟩ := hpat j
  have hblocked : Blocked n r K T := by
    intro p hp
    have hl : r*p ≤ K := (le_sup (f := fun a => r*a) hp).trans (le_max_right _ _)
    have hpn := (Nat.le_mul_of_pos_left p hr.pos).trans (hl.trans hkn.le)
    exact ⟨(hT p hp).1, hl, (Nat.modEq_iff_dvd' hpn).mp ((hT p hp).2.trans hpat'.1.symm)⟩
  obtain ⟨A, hw, hc, hgain⟩ := one_exception_gain hs hkn hrb hr hblocked
  refine ⟨n, hNK.trans_lt hkn, A, hw, hc, ?_⟩
  have htail := tail_decomposition (b := b) hs hn hK hkn
  have hbonus := (lt_div_iff₀ (show (0:ℝ) < r by exact_mod_cast hr.pos)).mpr hmass
  change _ < shifted n A
  unfold B at hbonus
  change penalty b r K n ≤ _ at hjcost
  change mass (cut n b (n-1)) ≤ _ at htail
  dsimp only [n] at *
  linarith

theorem cutoff_one (n : ℕ) : cut n 1 (n-1) = autoSet n := by
  ext d
  rw [mem_cut, mem_auto]
  simp only [Cutoff, Rough, one_mul]
  have hw : (1 ≤ d ∧ d ≤ n-1) ↔ (1 ≤ d ∧ d < n) := by omega
  rw [hw]

theorem no_fixed_cutoff :
    ¬ ∃ b : ℕ, 1 ≤ b ∧ ∃ C : ℝ, ∀ n : ℕ, ∀ A : Finset ℕ,
      (∀ a ∈ A, 1 ≤ a ∧ a < n) →
      (∀ a ∈ A, ∀ c ∈ A, a ≠ c → a.Coprime c) →
      ∑ a ∈ A, (1 / ((n : ℝ) - a)) ≤ mass (cut n b (n-1)) + C := by
  rintro ⟨b, hb, C, h⟩
  obtain ⟨n, _, A, hw, hs, hgt⟩ := fixed_cutoff_gap b hb C 0
  exact hgt.not_ge (h n A hw hs)

end
end Shifted
