import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Shifted reciprocal sums and the self-rough family

The self-rough family is the one used in Li, arXiv:2606.17955v2, (1.5).
The saturated prefix and extension are in Koch, Zenodo 25666844, sections 5 and 1.
The unbounded gap below is relative to that family. The uniform upper bound
relative to primes in Erdős 1210 is not asserted here.
-/

open Finset

namespace Shifted

def Window (n : ℕ) (D : Finset ℕ) : Prop :=
  ∀ d ∈ D, 1 ≤ d ∧ d < n

def Separate (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a.Coprime b

def Compatible (n : ℕ) (D : Finset ℕ) : Prop :=
  ∀ d ∈ D, ∀ e ∈ D, d ≠ e → (n - d).Coprime (n - e)

def reflect (n : ℕ) (A : Finset ℕ) : Finset ℕ := A.image (fun a => n - a)

noncomputable def mass (D : Finset ℕ) : ℝ := ∑ d ∈ D, 1 / (d : ℝ)

noncomputable def shifted (n : ℕ) (A : Finset ℕ) : ℝ := ∑ a ∈ A, 1 / ((n : ℝ) - a)

def primesTo (K : ℕ) : Finset ℕ := (range (K + 1)).filter Nat.Prime

def Saturated (n K : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ K → p ∣ n

def Rough (n d : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n - d → d < p

noncomputable def autoSet (n : ℕ) : Finset ℕ := by
  classical
  exact (Ico 1 n).filter (Rough n)

lemma mem_auto {n d : ℕ} : d ∈ autoSet n ↔ (1 ≤ d ∧ d < n) ∧ Rough n d := by
  classical
  simp [autoSet]

lemma mem_primesTo {K p : ℕ} : p ∈ primesTo K ↔ p.Prime ∧ p ≤ K := by
  simp [primesTo, and_comm]

theorem residue_iff {n : ℕ} {D : Finset ℕ} (h : Window n D) :
    Compatible n D ↔ ∀ p : ℕ, p.Prime →
      (D.filter (fun d => d % p = n % p)).card ≤ 1 := by
  constructor
  · intro hc p hp
    refine card_le_one.mpr ?_
    intro d hd e he
    obtain ⟨hd, hd'⟩ := mem_filter.mp hd
    obtain ⟨he, he'⟩ := mem_filter.mp he
    by_contra hne
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp,
      (Nat.modEq_iff_dvd' (h d hd).2.le).mp hd',
      (Nat.modEq_iff_dvd' (h e he).2.le).mp he'⟩) (hc d hd e he hne)
  · intro hc d hd e he hne
    apply Nat.coprime_of_dvd
    intro p hp hpd hpe
    exact hne (card_le_one.mp (hc p hp) d
      (mem_filter.mpr ⟨hd, (Nat.modEq_iff_dvd' (h d hd).2.le).mpr hpd⟩) e
      (mem_filter.mpr ⟨he, (Nat.modEq_iff_dvd' (h e he).2.le).mpr hpe⟩))

lemma reflect_window {n : ℕ} {D : Finset ℕ} (h : Window n D) :
    Window n (reflect n D) := by
  intro a ha
  obtain ⟨d, hd, rfl⟩ := mem_image.mp ha
  have := h d hd
  omega

lemma reflect_compatible {n : ℕ} {D : Finset ℕ} (h : Window n D) :
    Separate (reflect n D) ↔ Compatible n D := by
  constructor
  · intro hs d hd e he hne
    have := h d hd
    have := h e he
    exact hs _ (mem_image_of_mem _ hd) _ (mem_image_of_mem _ he) (by dsimp; omega)
  · intro hc a ha b hb hne
    obtain ⟨d, hd, rfl⟩ := mem_image.mp ha
    obtain ⟨e, he, rfl⟩ := mem_image.mp hb
    exact hc d hd e he (by omega)

lemma reflect_twice {n : ℕ} {A : Finset ℕ} (h : Window n A) :
    reflect n (reflect n A) = A := by
  unfold reflect
  rw [image_image]
  exact image_congr (s := A) (g := id)
    (fun a ha => Nat.sub_sub_self (h a ha).2.le) |>.trans image_id

theorem dual_iff {n : ℕ} {A : Finset ℕ} (h : Window n A) :
    Separate A ↔ ∀ p : ℕ, p.Prime →
      ((reflect n A).filter (fun d => d % p = n % p)).card ≤ 1 := by
  rw [← residue_iff (reflect_window h), ← reflect_compatible (reflect_window h),
    reflect_twice h]

theorem shifted_eq {n : ℕ} {A : Finset ℕ} (h : Window n A) :
    shifted n A = mass (reflect n A) := by
  unfold shifted mass reflect
  rw [sum_image]
  · refine sum_congr rfl fun a ha => ?_
    rw [Nat.cast_sub (h a ha).2.le]
  · intro a ha b hb hab
    have h₁ := h a ha
    have h₂ := h b hb
    dsimp at hab
    omega

lemma common_lt {n d e p : ℕ} (hd : 1 ≤ d) (he : e < n) (hlt : d < e)
    (hdp : p ∣ n - d) (hep : p ∣ n - e) : p < e := by
  have hdiv := Nat.dvd_sub hdp hep
  have := Nat.le_of_dvd (show 0 < n - d - (n - e) by omega) hdiv
  omega

lemma auto_prefix {n K d : ℕ} (hs : Saturated n K) (hd : d ∈ autoSet n)
    (hk : d ≤ K) : d = 1 := by
  obtain ⟨⟨hpos, hn⟩, hr⟩ := mem_auto.mp hd
  by_contra hne
  have hp := Nat.minFac_prime hne
  have hl := Nat.minFac_le hpos
  have hdiv := hs _ hp (hl.trans hk)
  exact (not_lt.mpr hl) (hr _ hp (Nat.dvd_sub hdiv (Nat.minFac_dvd d)))

theorem saturated_iff {n K : ℕ} {D : Finset ℕ} (hs : Saturated n K)
    (hw : Window n D) (hk : ∀ d ∈ D, d ≤ K) : Compatible n D ↔ Separate D := by
  constructor
  · intro hc d hd e he hne
    apply Nat.coprime_of_dvd
    intro p hp hpd hpe
    have hn := hs p hp ((Nat.le_of_dvd (hw d hd).1 hpd).trans (hk d hd))
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, Nat.dvd_sub hn hpd,
      Nat.dvd_sub hn hpe⟩) (hc d hd e he hne)
  · intro hc d hd e he hne
    apply Nat.coprime_of_dvd
    intro p hp hpd hpe
    have hpK : p ≤ K := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact le_trans (common_lt (hw d hd).1 (hw e he).2 hlt hpd hpe).le (hk e he)
      · exact le_trans (common_lt (hw e he).1 (hw d hd).2 hlt hpe hpd).le (hk d hd)
    have hn := hs _ hp hpK
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp,
      (Nat.dvd_sub_iff_right (hw d hd).2.le hn).mp hpd,
      (Nat.dvd_sub_iff_right (hw e he).2.le hn).mp hpe⟩) (hc d hd e he hne)

theorem extension {n K : ℕ} {D : Finset ℕ} (hw : Window n D)
    (hk : ∀ d ∈ D, d ≤ K) (hc : Compatible n D) :
    Compatible n (D ∪ ((autoSet n).filter (fun d => K < d))) := by
  let U := D ∪ ((autoSet n).filter (fun d => K < d))
  have win : Window n U := by
    intro d hd
    rcases mem_union.mp hd with h | h
    · exact hw _ h
    · exact (mem_auto.mp (mem_filter.mp h).1).1
  have ordered : ∀ d ∈ U, ∀ e ∈ U, d < e → (n - d).Coprime (n - e) := by
    intro d hd e he hlt
    rcases mem_union.mp he with he | he
    · rcases mem_union.mp hd with hd | hd
      · exact hc d hd e he hlt.ne
      · have := (mem_filter.mp hd).2
        have := hk _ he
        omega
    · apply Nat.coprime_of_dvd
      intro p hp hpd hpe
      have ha := mem_auto.mp (mem_filter.mp he).1
      exact (not_lt.mpr (common_lt (win _ hd).1 ha.1.2 hlt hpd hpe).le)
        (ha.2 p hp hpe)
  intro d hd e he hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ordered d hd e he hlt
  · exact (ordered e he d hd hlt).symm

lemma primes_separate (K : ℕ) : Separate (primesTo K) := by
  intro p hp q hq hne
  exact (Nat.coprime_primes (mem_primesTo.mp hp).1 (mem_primesTo.mp hq).1).mpr hne

theorem minFac_injection {D : Finset ℕ} (hc : Separate D) :
    Set.InjOn Nat.minFac ↑(D.erase 1) := by
  intro d hd e he h
  obtain ⟨hd1, hdD⟩ := mem_erase.mp hd
  obtain ⟨_, heD⟩ := mem_erase.mp he
  by_contra hne
  have he' : d.minFac ∣ e := h.symm ▸ Nat.minFac_dvd e
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨d.minFac, Nat.minFac_prime hd1,
    Nat.minFac_dvd d, he'⟩) (hc d hdD e heD hne)

/-- Charge any subfamily whose distance dominates its assigned prime. -/
theorem charge {K : ℕ} {D : Finset ℕ}
    (f : ℕ → ℕ) (hinj : Set.InjOn f ↑D)
    (hprime : ∀ d ∈ D, (f d).Prime ∧ f d ≤ K ∧ f d ≤ d) :
    mass D ≤ mass (primesTo K) := by
  unfold mass
  calc
    _ ≤ ∑ d ∈ D, 1 / (f d : ℝ) := by
      refine sum_le_sum fun d hd => ?_
      have h := hprime d hd
      exact one_div_le_one_div_of_le (by exact_mod_cast h.1.pos) (by exact_mod_cast h.2.2)
    _ = ∑ p ∈ D.image f, 1 / (p : ℝ) := (sum_image (f := fun p : ℕ => 1 / (p : ℝ)) hinj).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨d, hd, rfl⟩ := mem_image.mp hp
        exact mem_primesTo.mpr ⟨(hprime d hd).1, (hprime d hd).2.1⟩
      · intro p _ _
        positivity

theorem saturated_upper {n K : ℕ} {D : Finset ℕ} (hs : Saturated n K)
    (hw : Window n D) (hk : ∀ d ∈ D, d ≤ K) (hc : Compatible n D) :
    mass D ≤ 1 + mass (primesTo K) := by
  have sep := (saturated_iff hs hw hk).mp hc
  have he : mass (D.erase 1) ≤ mass (primesTo K) := by
    refine charge Nat.minFac (minFac_injection sep) ?_
    intro d hd
    obtain ⟨hd1, hdD⟩ := mem_erase.mp hd
    have hl := Nat.minFac_le (hw d hdD).1
    exact ⟨Nat.minFac_prime hd1, hl.trans (hk d hdD), hl⟩
  by_cases hu : 1 ∈ D
  · have hsum : mass D = 1 + mass (D.erase 1) := by
      unfold mass
      rw [← add_sum_erase _ _ hu]
      simp
    rw [hsum]
    exact add_le_add_right he _
  · rw [erase_eq_of_notMem hu] at he
    linarith

lemma unitPrimes {n K : ℕ} (hn : K < n) (hk : 1 ≤ K) :
    Window n (insert 1 (primesTo K)) ∧
    (∀ d ∈ insert 1 (primesTo K), d ≤ K) ∧ Separate (insert 1 (primesTo K)) ∧
    mass (insert 1 (primesTo K)) = 1 + mass (primesTo K) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd
    rcases mem_insert.mp hd with rfl | h
    · exact ⟨le_rfl, hk.trans_lt hn⟩
    · exact ⟨(mem_primesTo.mp h).1.pos, (mem_primesTo.mp h).2.trans_lt hn⟩
  · intro d hd
    rcases mem_insert.mp hd with rfl | h
    · exact hk
    · exact (mem_primesTo.mp h).2
  · intro d hd e he hne
    rcases mem_insert.mp hd with rfl | hd
    · exact Nat.coprime_one_left _
    rcases mem_insert.mp he with rfl | he
    · exact Nat.coprime_one_right _
    exact primes_separate K _ hd _ he hne
  · have hu : 1 ∉ primesTo K := fun h => (mem_primesTo.mp h).1.ne_one rfl
    simp [mass, hu]

/-- At every endpoint divisible by the primes up to K, the saturated prefix
has exact maximum 1 plus the prime harmonic sum through K. -/
theorem prefix_exact {n K : ℕ} (hs : Saturated n K) (hn : K < n) (hk : 1 ≤ K) :
    IsGreatest {s : ℝ | ∃ D : Finset ℕ, Window n D ∧ (∀ d ∈ D, d ≤ K) ∧
      Compatible n D ∧ s = mass D} (1 + mass (primesTo K)) := by
  obtain ⟨hw, hK, sep, hm⟩ := unitPrimes hn hk
  refine ⟨⟨_, hw, hK, (saturated_iff hs hw hK).mpr sep, hm.symm⟩, ?_⟩
  rintro _ ⟨D, hw', hK', hc, rfl⟩
  exact saturated_upper hs hw' hK' hc

theorem prime_extension {n K : ℕ} (hs : Saturated n K) (hn : K < n) (hk : 1 ≤ K) :
    ∃ A : Finset ℕ, Window n A ∧ Separate A ∧
      shifted n A = mass (autoSet n) + mass (primesTo K) := by
  let D := autoSet n ∪ primesTo K
  have hw : Window n D := by
    intro d hd
    rcases mem_union.mp hd with h | h
    · exact (mem_auto.mp h).1
    · exact ⟨(mem_primesTo.mp h).1.pos, (mem_primesTo.mp h).2.trans_lt hn⟩
  have hdis : Disjoint (autoSet n) (primesTo K) := by
    refine disjoint_left.mpr ?_
    intro d hd hp
    exact (mem_primesTo.mp hp).1.ne_one (auto_prefix hs hd (mem_primesTo.mp hp).2)
  have heq : D = insert 1 (primesTo K) ∪ ((autoSet n).filter (fun d => K < d)) := by
    have h1 : 1 ∈ autoSet n :=
      mem_auto.mpr ⟨⟨le_rfl, hk.trans_lt hn⟩, fun _ hp _ => hp.one_lt⟩
    ext d
    simp only [D, mem_union, mem_insert, mem_filter]
    constructor
    · rintro (ha | hp)
      · rcases le_or_gt d K with hd | hd
        · exact Or.inl (Or.inl (auto_prefix hs ha hd))
        · exact Or.inr ⟨ha, hd⟩
      · exact Or.inl (Or.inr hp)
    · rintro ((rfl | hp) | ha)
      · exact Or.inl h1
      · exact Or.inr hp
      · exact Or.inl ha.1
  refine ⟨reflect n D, reflect_window hw, (reflect_compatible hw).mpr ?_, ?_⟩
  · obtain ⟨h, hK, hsep, _⟩ := unitPrimes hn hk
    rw [heq]
    exact extension h hK ((saturated_iff hs h hK).mpr hsep)
  · rw [shifted_eq (reflect_window hw), reflect_twice hw]
    exact sum_union hdis

theorem primes_unbounded (C : ℝ) : ∃ K : ℕ, C < mass (primesTo K) := by
  by_contra! h
  apply not_summable_one_div_on_primes
  refine summable_of_sum_range_le (fun n => Set.indicator_nonneg
    (fun p _ => by positivity) n) (c := C) ?_
  intro n
  apply le_trans _ (h n)
  unfold mass primesTo
  simp only [Set.indicator, Set.mem_ofPred_eq]
  rw [← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hp, hpr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hp).trans (Nat.lt_succ_self n)), hpr⟩
  · intro p _ _
    positivity

/-- No absolute additive constant suffices when the right side is the
self-rough sum. This conclusion concerns all distances through n-1. -/
theorem self_rough_gap (C : ℝ) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∃ A : Finset ℕ,
      (∀ a ∈ A, 1 ≤ a ∧ a < n) ∧
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → a.Coprime b) ∧
      mass (autoSet n) + C < ∑ a ∈ A, (1 / ((n : ℝ) - a)) := by
  obtain ⟨K, hK⟩ := primes_unbounded (max C 0)
  have hk : 1 ≤ K := by
    by_contra! h
    have hk0 : K = 0 := by omega
    have hzero : primesTo K = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro p hp
      have hl := (mem_primesTo.mp hp).2
      have := (mem_primesTo.mp hp).1.pos
      omega
    rw [hzero, show mass ∅ = 0 by simp [mass]] at hK
    exact (not_lt.mpr (le_max_right C 0)) hK
  let m := K + N + 3
  have hlt : m < m.factorial := Nat.lt_factorial_self (by dsimp [m]; omega)
  have hs : Saturated m.factorial K := by
    intro p hp hpK
    exact Nat.dvd_factorial hp.pos (by dsimp [m]; omega)
  obtain ⟨A, hw, hc, hm⟩ := prime_extension hs (by dsimp [m] at *; omega) hk
  refine ⟨m.factorial, by dsimp [m] at *; omega, A, hw, hc, ?_⟩
  change _ < shifted _ _
  rw [hm]
  exact add_lt_add_right ((le_max_left C 0).trans_lt hK) _


theorem paid_distances {n : ℕ} {D : Finset ℕ}
    (hw : Window n D) (hc : Compatible n D)
    (hpaid : ∀ d ∈ D, n - d ≠ 1 ∧ (n - d).minFac ≤ d) :
    mass D ≤ ∑ p ∈ (range n).filter Prime, 1 / (p : ℝ) := by
  by_cases hn : n = 0
  · have hempty : D = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun d hd => ?_
      have := hw d hd
      omega
    simp [hn, hempty, mass]
  have hpr : (range n).filter Prime = primesTo (n - 1) := by
    ext p
    rw [mem_primesTo, mem_filter, mem_range, ← Nat.prime_iff, and_comm]
    exact and_congr_right (fun _ => by omega)
  rw [hpr]
  refine charge (fun d => (n - d).minFac) ?_ ?_
  · intro d hd e he h
    have heq : n - d = n - e := minFac_injection ((reflect_compatible hw).mpr hc)
      (mem_erase.mpr ⟨(hpaid d hd).1, mem_image_of_mem _ hd⟩)
      (mem_erase.mpr ⟨(hpaid e he).1, mem_image_of_mem _ he⟩) h
    have h₁ := hw d hd
    have h₂ := hw e he
    omega
  · intro d hd
    have h := hpaid d hd
    have := hw d hd
    exact ⟨Nat.minFac_prime h.1, h.2.trans (by omega), h.2⟩

/-- The upstream bound would already apply to the leftward prime sum. -/
theorem prime_specialization
    (h : ∃ C : ℝ, ∀ n : ℕ, ∀ A : Finset ℕ,
      (∀ a ∈ A, 1 ≤ a ∧ a < n) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → a.Coprime b) →
      ∑ a ∈ A, (1 / ((n : ℝ) - a)) ≤ (∑ p ∈ (range n).filter Prime, (1 / (p : ℝ))) + C) :
    ∃ C : ℝ, ∀ n : ℕ, ∑ p ∈ (range n).filter Prime, 1 / ((n : ℝ) - p) ≤
      (∑ p ∈ (range n).filter Prime, 1 / (p : ℝ)) + C := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun n => hC n _ ?_ ?_⟩
  · intro p hp
    obtain ⟨hl, hp⟩ := mem_filter.mp hp
    exact ⟨(Nat.prime_iff.mpr hp).pos, mem_range.mp hl⟩
  · intro p hp q hq hne
    exact (Nat.coprime_primes (Nat.prime_iff.mpr (mem_filter.mp hp).2)
      (Nat.prime_iff.mpr (mem_filter.mp hq).2)).mpr hne

section Parity

open ArithmeticFunction

def weight (d : ℕ) : ℤ := 1 - liouville (d + 1)

theorem weight_values (d : ℕ) : weight d = 0 ∨ weight d = 2 := by
  rw [weight, liouville_apply (Nat.succ_ne_zero d)]
  rcases neg_one_pow_eq_or ℤ (cardFactors (d+1)) with h | h <;> rw [h] <;> norm_num

lemma shift_dvd {n d q : ℕ} (hd : d ≤ n) (hq : q ∣ n + 1) :
    q ∣ n - d ↔ q ∣ d + 1 := by
  rw [← Nat.dvd_sub_iff_right (Nat.add_le_add_right hd 1) hq, Nat.add_sub_add_right]

/-- At one endpoint n congruent to -1 for each modulus under consideration,
the same nonnegative weights furnish the exact divisor errors on every prefix.
The term d=0 has weight zero. -/
theorem divisor_identity {n X q : ℕ} (hx : X ≤ n) (hq : 0 < q) (hdiv : q ∣ n + 1) :
    ∑ d ∈ (range (X + 1)).filter (fun d => q ∣ n - d), weight d =
      (((X + 1) / q : ℕ) : ℤ) - liouville q *
        ∑ m ∈ Icc 1 ((X + 1) / q), liouville m := by
  let T := Icc 1 ((X + 1) / q)
  calc
    _ = ∑ m ∈ T, (1 - liouville q * liouville m) := by
      refine sum_nbij' (fun d => (d + 1) / q) (fun m => q*m - 1) ?_ ?_ ?_ ?_ ?_
      · intro d hd
        obtain ⟨hd, hdq⟩ := mem_filter.mp hd
        have hd' := mem_range.mp hd
        have hqd := (shift_dvd (show d ≤ n by omega) hdiv).mp hdq
        exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hq).mpr
          (by simpa using Nat.le_of_dvd (Nat.succ_pos d) hqd),
          Nat.div_le_div_right (by omega)⟩
      · intro m hm
        obtain ⟨hpos, hle⟩ := mem_Icc.mp hm
        have h := (Nat.le_div_iff_mul_le hq).mp hle
        rw [mul_comm] at h
        have hmpos : 0 < q*m := Nat.mul_pos hq hpos
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
        rw [shift_dvd (by omega) hdiv, Nat.sub_add_cancel hmpos]
        exact dvd_mul_right _ _
      · intro d hd
        obtain ⟨hd, hdq⟩ := mem_filter.mp hd
        have := mem_range.mp hd
        rw [Nat.mul_div_cancel' ((shift_dvd (by omega) hdiv).mp hdq)]
        omega
      · intro m hm
        have hmpos : 0 < q*m := Nat.mul_pos hq (mem_Icc.mp hm).1
        rw [Nat.sub_add_cancel hmpos, Nat.mul_div_cancel_left _ hq]
      · intro d hd
        obtain ⟨hd, hdq⟩ := mem_filter.mp hd
        have := mem_range.mp hd
        rw [weight, ← liouville_apply_mul,
          Nat.mul_div_cancel' ((shift_dvd (by omega) hdiv).mp hdq)]
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, sum_const]
      simp [T]

lemma rough_shift_iff {n d : ℕ} (hd : 1 ≤ d) (hdn : d < n)
    (hs : Saturated (n + 1) d) : Rough n d ↔ (d + 1).Prime := by
  constructor
  · intro hr
    have hpos : 0 < d + 1 := by omega
    have hprime := Nat.minFac_prime (show d + 1 ≠ 1 by omega)
    have hle := Nat.minFac_le hpos
    have heq : (d + 1).minFac = d + 1 := by
      by_contra hne
      have hq := hs _ hprime (by omega)
      have := hr _ hprime ((shift_dvd hdn.le hq).mpr (Nat.minFac_dvd _))
      omega
    rwa [heq] at hprime
  · intro hp p hpr hdiv
    by_contra! hle
    have := (shift_dvd hdn.le (hs p hpr hle)).mp hdiv
    exact (Nat.prime_def_lt'.mp hp).2 p hpr.two_le (by omega) this

/-- Double prime mass survives on every prefix in this weighted sieve model.
The endpoint can be K! - 1, so X is the prefix length, not the endpoint. -/
theorem parity_mass {n X : ℕ} (hx : X < n) (hs : Saturated (n + 1) X) :
    2 * mass (primesTo (X + 1)) ≤
      ∑ d ∈ (autoSet n).filter (fun d => d ≤ X), (weight d : ℝ) / d := by
  let T := (autoSet n).filter (fun d => d ≤ X)
  have heq : ∑ d ∈ T, (weight d : ℝ) / d =
      ∑ p ∈ primesTo (X + 1), 2 / ((p - 1 : ℕ) : ℝ) := by
    have key : ∀ d ∈ T, (d + 1).Prime := by
      intro d hd
      obtain ⟨ha, hl⟩ := mem_filter.mp hd
      obtain ⟨⟨hpos, hn⟩, hr⟩ := mem_auto.mp ha
      exact (rough_shift_iff hpos hn (fun p hp h => hs p hp (h.trans hl))).mp hr
    refine sum_nbij' (fun d => d + 1) (fun p => p - 1) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      exact mem_primesTo.mpr ⟨key d hd, Nat.add_le_add_right (mem_filter.mp hd).2 _⟩
    · intro p hp
      obtain ⟨hp, hl⟩ := mem_primesTo.mp hp
      have h₂ := hp.two_le
      have h₁ : 1 ≤ p - 1 := by omega
      have hn : p - 1 < n := by omega
      refine mem_filter.mpr ⟨mem_auto.mpr ⟨⟨h₁, hn⟩, ?_⟩, by omega⟩
      apply (rough_shift_iff h₁ hn (fun q hq h => hs q hq (by omega))).mpr
      rwa [Nat.sub_add_cancel hp.pos]
    · intro d _
      omega
    · intro p hp
      exact Nat.sub_add_cancel (mem_primesTo.mp hp).1.pos
    · intro d hd
      simp [weight, liouville_apply (Nat.succ_ne_zero d), cardFactors_apply_prime (key d hd)]
  change _ ≤ ∑ d ∈ T, _
  rw [heq, mass, mul_sum]
  refine sum_le_sum fun p hp => ?_
  have h := (mem_primesTo.mp hp).1.two_le
  rw [← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_left (by norm_num)
    (by exact_mod_cast (show 0 < p - 1 by omega)) (by exact_mod_cast Nat.sub_le p 1)

theorem common_endpoint {K : ℕ} (hK : 4 ≤ K) :
    ∃ n : ℕ, K < n ∧
      (∀ X ≤ K, ∀ q : ℕ, 1 ≤ q → q ≤ X →
        ∑ d ∈ (range (X + 1)).filter (fun d => q ∣ n - d), weight d =
          (((X + 1) / q : ℕ) : ℤ) - liouville q *
            ∑ m ∈ Icc 1 ((X + 1) / q), liouville m) ∧
      (∀ X ≤ K, 2 * mass (primesTo (X + 1)) ≤
        ∑ d ∈ (autoSet n).filter (fun d => d ≤ X), (weight d : ℝ) / d) := by
  let m := K + 1
  let n := m.factorial - 1
  have hn : n + 1 = m.factorial := Nat.sub_add_cancel (Nat.factorial_pos m)
  have hl : K < n := by
    have := Nat.lt_factorial_self (show 3 ≤ m by dsimp [m]; omega)
    dsimp [m] at *
    omega
  have hd : ∀ q : ℕ, 1 ≤ q → q ≤ K → q ∣ n + 1 := by
    intro q hp hq
    rw [hn]
    exact Nat.dvd_factorial hp (Nat.le_succ_of_le hq)
  exact ⟨n, hl, fun _ hx q hp hq => divisor_identity (hx.trans hl.le) hp
    (hd q hp (hq.trans hx)), fun _ hx => parity_mass (hx.trans_lt hl)
      (fun p hp h => hd p hp.pos (h.trans hx))⟩

end Parity

theorem witnesses :
    (∃ n A, Window n A ∧ Separate A ∧ (A : Finset ℕ).card = 4) ∧
    (∃ n m : ℕ, n < m ∧ ((Ioc n m).filter Nat.Prime).Nonempty) := by
  constructor
  · refine ⟨6, {1, 3, 4, 5}, ?_, ?_, by decide⟩
    · unfold Window
      decide
    · unfold Separate
      decide
  · exact ⟨1, 2, by decide, 2, by decide⟩

end Shifted
namespace Shifted

/-! A fixed-factor cutoff and one exceptional prime. -/

def Cutoff (n b d : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n - d → d < b * p

noncomputable def cut (n b K : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 K).filter (Cutoff n b)

noncomputable def core (n b r K : ℕ) : Finset ℕ :=
  (cut n b K).filter (fun d => b*r ≤ d)

def MissingOne (n r K : ℕ) : Prop :=
  ¬ r ∣ n ∧ ∀ p : ℕ, p.Prime → p ≤ K → p ≠ r → p ∣ n

def Blocked (n r K : ℕ) (T : Finset ℕ) : Prop :=
  ∀ p ∈ T, p.Prime ∧ r*p ≤ K ∧ r ∣ n-p

lemma mem_cut {n b K d : ℕ} : d ∈ cut n b K ↔ (1 ≤ d ∧ d ≤ K) ∧ Cutoff n b d := by
  classical
  simp [cut]

lemma mem_core {n b r K d : ℕ} :
    d ∈ core n b r K ↔ ((1 ≤ d ∧ d ≤ K) ∧ Cutoff n b d) ∧ b*r ≤ d := by
  rw [core, mem_filter, mem_cut]

variable {n b r K : ℕ} {T : Finset ℕ}

lemma core_factor (hs : MissingOne n r K) (hn : K < n) (hb : b < r)
    {d p : ℕ} (hd : d ∈ core n b r K) (hp : p.Prime) (hpK : p ≤ K)
    (hdiv : p ∣ n - d) : p ≠ r ∧ d = p := by
  obtain ⟨⟨⟨hpos, hK⟩, hcut⟩, hlo⟩ := mem_core.mp hd
  have hlt := hcut p hp hdiv
  have hne : p ≠ r := fun h => (not_lt.mpr hlo) (h ▸ hlt)
  refine ⟨hne, ?_⟩
  have hpd := (Nat.dvd_sub_iff_right (hK.trans hn.le) (hs.2 p hp hpK hne)).mp hdiv
  obtain ⟨k, rfl⟩ := hpd
  have hk : k < b := by
    rw [mul_comm b p] at hlt
    exact lt_of_mul_lt_mul_left hlt (by omega)
  by_cases hk1 : k = 1
  · rw [hk1, mul_one]
  have hkpos : 0 < k := Nat.pos_of_mul_pos_left hpos
  have hkl : k ≤ p*k := Nat.le_mul_of_pos_left k hp.pos
  have hq := Nat.minFac_prime hk1
  have hqk := Nat.minFac_le hkpos
  have hqr : k.minFac < r := hqk.trans_lt (hk.trans hb)
  have hqn := hs.2 _ hq (hqk.trans (hkl.trans hK)) hqr.ne
  have hqd : k.minFac ∣ p*k := dvd_mul_of_dvd_right (Nat.minFac_dvd k) p
  have := hcut _ hq (Nat.dvd_sub hqn hqd)
  exact ((not_lt.mpr ((Nat.mul_le_mul_left b hqr.le).trans hlo)) this).elim

lemma times_le (hr : r.Prime) (ht : Blocked n r K T) {p : ℕ} (hp : p ∈ T) :
    p ≤ K := (Nat.le_mul_of_pos_left p hr.pos).trans (ht p hp).2.1

lemma bonus_factor (hs : MissingOne n r K) (hn : K < n)
    (hr : r.Prime) (ht : Blocked n r K T) {d p : ℕ}
    (hd : d ∈ T.image (fun a => r*a)) (hp : p.Prime) (hpK : p ≤ K)
    (hdiv : p ∣ n - d) : d = r*p ∧ r ∣ n-p := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
  obtain ⟨ha', hK, hblock⟩ := ht a ha
  have hne : p ≠ r := by
    rintro rfl
    exact hs.1 ((Nat.dvd_sub_iff_left (hK.trans hn.le) (dvd_mul_right _ _)).mp hdiv)
  have hpd := (Nat.dvd_sub_iff_right (hK.trans hn.le) (hs.2 p hp hpK hne)).mp hdiv
  have hpa : p ∣ a := (hp.dvd_mul.mp hpd).resolve_left
    (fun h => hne ((Nat.dvd_prime hr).mp h |>.resolve_left hp.ne_one))
  have h := (Nat.dvd_prime ha').mp hpa |>.resolve_left hp.ne_one
  exact h.symm ▸ (show r*a = r*a ∧ r ∣ n-a from ⟨rfl, hblock⟩)

lemma core_not_blocked {d : ℕ} (hr : r.Prime) (hd : d ∈ core n b r K) :
    ¬ r ∣ n-d := by
  obtain ⟨⟨_, hc⟩, hl⟩ := mem_core.mp hd
  exact fun h => (not_lt.mpr hl) (hc r hr h)

lemma combined_compatible (hs : MissingOne n r K) (hn : K < n) (hb : b < r)
    (hr : r.Prime) (ht : Blocked n r K T) :
    let D := core n b r K ∪ T.image (fun p => r*p)
    Window n D ∧ (∀ d ∈ D, d ≤ K) ∧ Compatible n D := by
  let D := core n b r K ∪ T.image (fun p => r*p)
  have bounds : ∀ d ∈ D, 1 ≤ d ∧ d ≤ K := by
    intro d hd
    rcases mem_union.mp hd with hd | hd
    · exact (mem_core.mp hd).1.1
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
      exact ⟨Nat.mul_pos hr.pos (ht p hp).1.pos, (ht p hp).2.1⟩
  refine ⟨fun d hd => ⟨(bounds _ hd).1, (bounds _ hd).2.trans_lt hn⟩,
    fun d hd => (bounds _ hd).2, ?_⟩
  intro d hd e he hne
  apply Nat.coprime_of_dvd
  intro p hp hpd hpe
  have hpK : p ≤ K := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact (common_lt (bounds _ hd).1 ((bounds _ he).2.trans_lt hn) h hpd hpe).le.trans
        (bounds _ he).2
    · exact (common_lt (bounds _ he).1 ((bounds _ hd).2.trans_lt hn) h hpe hpd).le.trans
        (bounds _ hd).2
  have uniq : ∀ x ∈ D, p ∣ n-x → x = if r ∣ n-p then r*p else p := by
    intro x hx hpx
    rcases mem_union.mp hx with hx | hx
    · have hxp := (core_factor hs hn hb hx hp hpK hpx).2
      subst x
      exact (ite_eq_right (core_not_blocked hr hx)).symm
    · obtain ⟨hxp, hblock⟩ := bonus_factor hs hn hr ht hx hp hpK hpx
      exact hxp.trans (ite_eq_left hblock).symm
  exact hne ((uniq d hd hpd).trans (uniq e he hpe).symm)

lemma mass_union {D E : Finset ℕ} (h : Disjoint D E) :
    mass (D ∪ E) = mass D + mass E := sum_union h

lemma mass_mono {D E : Finset ℕ} (h : D ⊆ E) : mass D ≤ mass E :=
  sum_le_sum_of_subset_of_nonneg h (by intros; positivity)

lemma mass_split (n b r K : ℕ) :
    mass (cut n b K) ≤ mass (core n b r K) + mass (range (b*r)) := by
  have hs : core n b r K ⊆ cut n b K := filter_subset _ _
  have sub : cut n b K \ core n b r K ⊆ range (b*r) := by
    intro d hd
    obtain ⟨hc, hn⟩ := mem_sdiff.mp hd
    exact mem_range.mpr (lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨hc, h⟩)))
  have eq : mass (cut n b K \ core n b r K) + mass (core n b r K) = mass (cut n b K) :=
    sum_sdiff hs
  linarith [mass_mono sub]

lemma bonus_mass (hr : r.Prime) :
    mass (T.image (fun p => r*p)) = mass T / (r : ℝ) := by
  unfold mass
  rw [sum_image, div_eq_mul_inv (∑ d ∈ T, 1 / (d : ℝ)), sum_mul]
  · exact sum_congr rfl fun p _ => by simp [Nat.cast_mul]
  · intro p _ q _ h
    exact Nat.eq_of_mul_eq_mul_left hr.pos h

noncomputable def lowerTail (n K : ℕ) : Finset ℕ :=
  (autoSet n).filter (fun d => K < d)

theorem one_exception_gain (hs : MissingOne n r K) (hn : K < n) (hb : b < r)
    (hr : r.Prime) (ht : Blocked n r K T) :
    ∃ A : Finset ℕ, Window n A ∧ Separate A ∧
      mass (cut n b K) + mass (lowerTail n K) + mass T / (r : ℝ) ≤
        shifted n A + mass (range (b*r)) := by
  let D := core n b r K ∪ T.image (fun p => r*p)
  obtain ⟨hw, hk, hc⟩ := combined_compatible hs hn hb hr ht
  have hd : Disjoint (core n b r K) (T.image (fun p => r*p)) := by
    refine disjoint_left.mpr ?_
    intro d hd hm
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
    have hprime := (ht p hp).1
    have hpn := times_le hr ht hp
    have hneq : p ≠ r := by
      rintro rfl
      exact hs.1 ((Nat.dvd_sub_iff_left (hpn.trans hn.le) (dvd_refl _)).mp (ht _ hp).2.2)
    have hpd : p ∣ n - r*p := Nat.dvd_sub (hs.2 p hprime hpn hneq) (dvd_mul_left _ _)
    have heq := (core_factor hs hn hb hd hprime hpn hpd).2
    exact core_not_blocked hr hd (by rw [heq]; exact (ht p hp).2.2)
  have he : Disjoint D (lowerTail n K) := by
    exact disjoint_left.mpr (fun d hd he => (not_lt.mpr (hk d hd)) (mem_filter.mp he).2)
  have hu : Window n (D ∪ lowerTail n K) := by
    intro d hd
    rcases mem_union.mp hd with h | h
    · exact hw _ h
    · exact (mem_auto.mp (mem_filter.mp h).1).1
  refine ⟨reflect n (D ∪ lowerTail n K), reflect_window hu,
    (reflect_compatible hu).mpr (extension hw hk hc), ?_⟩
  rw [shifted_eq (reflect_window hu), reflect_twice hu, mass_union he,
    show mass D = _ from mass_union hd, bonus_mass hr]
  linarith [mass_split n b r K]

theorem heavy_class (hr : r.Prime) (C : ℝ) :
    ∃ t : ℕ, 1 ≤ t ∧ t < r ∧ ∃ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ p % r = t) ∧ C < mass T := by
  obtain ⟨Y, hY⟩ := primes_unbounded ((r : ℝ) * max C 0 + 1 / (r : ℝ))
  let S := (primesTo Y).erase r
  have hs : (r : ℝ) * max C 0 < mass S := by
    by_cases hrY : r ∈ primesTo Y
    · have h : mass S + 1 / (r : ℝ) = mass (primesTo Y) :=
        sum_erase_add _ _ hrY
      linarith
    · rw [show S = primesTo Y from erase_eq_of_notMem hrY]
      linarith [show (0:ℝ) ≤ 1 / (r : ℝ) by positivity]
  have hmap : ∀ p ∈ S, p % r ∈ range r := fun p _ => mem_range.mpr (Nat.mod_lt p hr.pos)
  have heq : ∑ t ∈ range r, mass (S.filter (fun p => p % r = t)) = mass S :=
    sum_fiberwise_of_maps_to hmap (fun p : ℕ => 1 / (p : ℝ))
  have hex : ∃ t ∈ range r, max C 0 < mass (S.filter (fun p => p % r = t)) := by
    by_contra! h
    have hl := sum_le_card_nsmul (range r) (fun t => mass (S.filter (fun p => p % r = t)))
      (max C 0) h
    rw [heq, card_range, nsmul_eq_mul] at hl
    exact hs.not_ge hl
  obtain ⟨t, ht, hmass⟩ := hex
  have htpos : 1 ≤ t := by
    by_contra! h
    have he : S.filter (fun p => p % r = t) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro p hp
      obtain ⟨hp, ht'⟩ := mem_filter.mp hp
      obtain ⟨hne, hprime⟩ := mem_erase.mp hp
      have hdiv := Nat.dvd_of_mod_eq_zero (show p % r = 0 by omega)
      exact hne (((Nat.dvd_prime (mem_primesTo.mp hprime).1).mp hdiv).resolve_left
        hr.ne_one).symm
    rw [he, show mass ∅ = 0 by simp [mass]] at hmass
    exact hmass.not_ge (le_max_right C 0)
  refine ⟨t, htpos, mem_range.mp ht, _, ?_, (le_max_left C 0).trans_lt hmass⟩
  intro p hp
  obtain ⟨hp, he⟩ := mem_filter.mp hp
  exact ⟨(mem_primesTo.mp (mem_erase.mp hp).2).1, he⟩

def Pattern (n r t K : ℕ) : Prop :=
  n % r = t ∧ ∀ p : ℕ, p.Prime → p ≤ K → p ≠ r → p ∣ n

theorem realize {t : ℕ} (hr : r.Prime) (ht : t < r) (K N : ℕ) :
    ∃ n : ℕ, N < n ∧ Pattern n r t K := by
  let S := (primesTo K).erase r
  let Q := ∏ p ∈ S, p
  have hco : r.Coprime Q := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨hne, hp⟩ := mem_erase.mp hp
    exact (Nat.coprime_primes hr (mem_primesTo.mp hp).1).mpr hne.symm
  have hQ : 0 < Q := prod_pos (fun p hp => (mem_primesTo.mp (mem_erase.mp hp).2).1.pos)
  obtain ⟨a, ha, haQ⟩ := Nat.chineseRemainder hco t 0
  let n := a + r * (Q * (N + 1))
  have hlt : N < n := by
    have h₁ := Nat.le_mul_of_pos_left (N + 1) hQ
    have h₂ := Nat.le_mul_of_pos_left (Q * (N + 1)) hr.pos
    dsimp [n]
    omega
  have ht' : n ≡ t [MOD r] := (Nat.modEq_add_modulus_mul_iff.mpr ha.symm).symm
  refine ⟨n, hlt, ?_, ?_⟩
  · exact (show n % r = t % r from ht').trans (Nat.mod_eq_of_lt ht)
  · intro p hp hpK hne
    have hpQ : p ∣ Q := dvd_prod_of_mem id (mem_erase.mpr ⟨hne, mem_primesTo.mpr ⟨hp, hpK⟩⟩)
    exact hpQ.trans (dvd_add (Nat.modEq_zero_iff_dvd.mp haQ)
      (dvd_mul_of_dvd_right (dvd_mul_right Q (N + 1)) r))

/-- For every fixed cutoff factor and every proposed loss, there is a
realizable residue pattern whose prefix beats the entire filtered prefix
by more than that loss, retaining the full later self-rough sum. -/
theorem prefix_gap (b : ℕ) (C : ℝ) :
    ∃ r t K : ℕ, r.Prime ∧ b < r ∧
      (∀ N : ℕ, ∃ n : ℕ, N < n ∧ Pattern n r t K) ∧
      ∀ n : ℕ, K < n → Pattern n r t K →
      ∃ A : Finset ℕ, Window n A ∧ Separate A ∧
        mass (cut n b K) + mass (lowerTail n K) + C < shifted n A := by
  obtain ⟨r, hrb, hr⟩ := Nat.exists_infinite_primes (b + 1)
  obtain ⟨t, ht, htr, T, hT, hmass⟩ :=
    heavy_class hr ((C + mass (range (b*r))) * (r : ℝ))
  let K := T.sup (fun p => r*p)
  refine ⟨r, t, K, hr, hrb, realize hr htr K, ?_⟩
  intro n hn hpat
  have hs : MissingOne n r K := by
    refine ⟨fun h => ?_, hpat.2⟩
    have hz := Nat.mod_eq_zero_of_dvd h
    have := hpat.1
    omega
  have ht' : Blocked n r K T := by
    intro p hp
    have hl : r*p ≤ K := le_sup (f := fun a => r*a) hp
    have hpn := (Nat.le_mul_of_pos_left p hr.pos).trans (hl.trans hn.le)
    exact ⟨(hT p hp).1, hl, (Nat.modEq_iff_dvd' hpn).mp ((hT p hp).2.trans hpat.1.symm)⟩
  obtain ⟨A, hw, hc, h⟩ := one_exception_gain hs hn hrb hr ht'
  refine ⟨A, hw, hc, ?_⟩
  have hd := (lt_div_iff₀ (show (0 : ℝ) < r by exact_mod_cast hr.pos)).mpr hmass
  linarith

end Shifted
