import OMAReductions.R_mo_315770_R1_H2_R3
import Mathlib
/-!
Rectangular enclosures for all pairs of distinct primes.
The tail is bounded by the difference of two geometric rectangles,
retaining the exact shifted denominators in the lower corner.
-/
namespace TwoPrimes
open Finset

def F (p q a b : ℕ) : ℚ :=
  ∑ i ∈ range (a+1), ∑ j ∈ range (b+1), 1 / ((p:ℚ)^i * (q:ℚ)^j + 1)

def R (p a : ℕ) : ℚ := ∑ i ∈ range (a+1), 1 / (p:ℚ)^i

def U (p a : ℕ) (fixed : Bool) : ℚ :=
  if fixed then R p a else (p:ℚ)/(p-1:ℚ)

lemma grow {f : ℕ → ℕ → ℚ} {i j a b : ℕ} (hi : i ≤ a) (hj : j ≤ b)
    (h : ∀ x y, 0 ≤ f x y) :
    (∑ x ∈ range (i+1), ∑ y ∈ range (j+1), f x y) ≤
    ∑ x ∈ range (a+1), ∑ y ∈ range (b+1), f x y := by
  apply le_trans (b := ∑ x ∈ range (i+1), ∑ y ∈ range (b+1), f x y)
  · exact sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg
      (range_mono (by omega)) (fun y _ _ => h x y)
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun x _ _ => sum_nonneg fun y _ => h x y)

lemma base_le {p q P Q a b : ℕ} (hp : p ≤ P ∨ a = 0) (hq : q ≤ Q ∨ b = 0) :
    F P Q a b ≤ F p q a b := by
  unfold F
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  have hpi : (p:ℚ)^i ≤ (P:ℚ)^i := by
    rcases hp with h|h
    · gcongr
    · rw [show i = 0 by simp at hi; omega]; simp
  have hqj : (q:ℚ)^j ≤ (Q:ℚ)^j := by
    rcases hq with h|h
    · gcongr
    · rw [show j = 0 by simp at hj; omega]; simp
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (mul_le_mul hpi hqj (by positivity) (by positivity)) _)

lemma cap {p i a : ℕ} (hp : 1 < p) (e : Bool) (he : e = false ∨ i = a) :
    R p a ≤ U p i e := by
  cases e
  · have h : (1:ℚ) < p := by exact_mod_cast hp
    have h0 : (0:ℚ) < p := by linarith
    have hh : (p:ℚ)⁻¹ < 1 := (inv_lt_one₀ h0).mpr h
    simp only [U, Bool.false_eq_true, if_false, R, one_div, ← inv_pow]
    rw [geom_sum_eq hh.ne]
    apply (div_le_iff_of_neg (sub_neg.mpr hh)).mpr
    have hp1 : (0:ℚ) < p-1 := by linarith
    rw [show (p:ℚ) / (p-1:ℚ) * ((p:ℚ)⁻¹-1) = -1 by field_simp; ring]
    linarith [pow_pos (inv_pos.mpr h0) (a+1)]
  · simp [U, he.resolve_left (by decide)]

lemma delta (p q a b : ℕ) : R p a * R q b - F p q a b =
    ∑ x ∈ range (a+1), ∑ y ∈ range (b+1),
      (1 / ((p:ℚ)^x * (q:ℚ)^y) - 1 / ((p:ℚ)^x * (q:ℚ)^y + 1)) := by
  simp only [R,F,sum_mul,mul_sum,div_mul_div_comm,one_mul,sum_sub_distrib]
  rw [sum_comm]

lemma upper {p q a b i j : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hi : i ≤ a) (hj : j ≤ b) (e f : Bool)
    (he : e = false ∨ i = a) (hf : f = false ∨ j = b) :
    F p q a b ≤ F p q i j + U p i e * U q j f - R p i * R q j := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have h : R p i * R q j - F p q i j ≤ R p a * R q b - F p q a b := by
    rw [delta,delta]
    exact grow hi hj (fun x y => sub_nonneg.mpr (one_div_le_one_div_of_le
      (by positivity) (by linarith)))
  have rp : 0 ≤ R p a := by unfold R; positivity
  have rq : 0 ≤ R q b := by unfold R; positivity
  linarith [mul_le_mul (cap hp e he) (cap hq f hf) rq (rp.trans (cap hp e he))]

lemma box {p q a b : ℕ} (z : ℤ)
    (P Q i j : ℕ) (e f : Bool) (u v : ℕ) (k : ℤ)
    (hp : 1 < P) (hq : 1 < Q) (hp' : P ≤ p) (hq' : Q ≤ q)
    (hi : i ≤ a) (hj : j ≤ b) (he : e = false ∨ i = a) (hf : f = false ∨ j = b)
    (hu : u ≤ a) (hv : v ≤ b) (hpu : p ≤ P ∨ u = 0) (hqv : q ≤ Q ∨ v = 0)
    (lo : (k:ℚ) < F P Q u v)
    (up : F P Q i j + U P i e * U Q j f - R P i * R Q j < (k:ℚ) + 1) :
    F p q a b ≠ z := by
  intro hz
  have lower : (k:ℚ) < z := by
    rw [← hz]
    exact (lo.trans_le (base_le hpu hqv)).trans_le
      (grow hu hv (fun x y => by positivity))
  have higher : (z:ℚ) < ↑(k+1 : ℤ) := by
    rw [← hz, Int.cast_add, Int.cast_one]
    exact (base_le (.inl hp') (.inl hq')).trans_lt
      ((upper hp hq hi hj e f he hf).trans_lt up)
  have : k < z := by exact_mod_cast lower
  have : z < k+1 := by exact_mod_cast higher
  omega

end TwoPrimes
open TwoPrimes

theorem OMA.solution : OMA.R_mo_315770_R1_H2_R3.H1 := by
  intro p q a b hp hq hpq ha hb z
  change F p q a b ≠ z
  have hp2 := hp.two_le
  have qp : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ 17 ≤ q := by
    by_cases h : q < 17
    · have h3 : 3 ≤ q := by omega
      interval_cases q <;> first | decide | norm_num at hq
    · omega
  have pp : p = 2 ∨ p = 3 ∨ 5 ≤ p := by
    have h : p ≠ 4 := by rintro rfl; norm_num at hp
    omega
  rcases pp with rfl | rfl | hp5
  · have cases : q = 3 ∨ q = 5 ∨ q = 7 ∨ q ≥ 11 := by omega
    rcases cases with h | h | h | h
    · by_cases h1a : a = 1
      · apply box z 2 3 1 1 true false 1 1 1
        all_goals first | decide +kernel | (left; decide) | (right; omega) | omega
      by_cases h2a : a = 2
      · apply box z 2 3 2 1 true false 2 1 1
        all_goals first | decide +kernel | (left; decide) | (right; omega) | omega
      by_cases h1b : b = 1
      · apply box z 2 3 3 1 false true 3 1 1
        all_goals first | decide +kernel | (left; decide) | (right; omega) | omega
      by_cases h3a : a = 3
      · apply box z 2 3 3 2 true false 3 2 1
        all_goals first | decide +kernel | (left; decide) | (right; omega) | omega
      by_cases h2b : b = 2
      · by_cases h4a : a = 4
        · apply box z 2 3 4 2 true true 4 2 1
          all_goals first | decide +kernel | (right; omega) | omega
        by_cases h5a : a = 5
        · apply box z 2 3 5 2 true true 5 2 1
          all_goals first | decide +kernel | (right; omega) | omega
        apply box z 2 3 6 2 false true 6 2 2
        all_goals first | decide +kernel | (left; decide) | (right; omega) | omega
      apply box z 2 3 4 3 false false 4 3 2
      all_goals first | decide +kernel | (left; decide) | (right; omega) | omega
    · apply box z 2 5 1 1 false false 1 1 1
      all_goals first | decide +kernel | (left; decide) | (right; omega) | omega
    · apply box z 2 7 1 1 false false 1 1 1
      all_goals first | decide +kernel | (left; decide) | (right; omega) | omega
    · by_cases h1a : a = 1
      · apply box z 2 11 1 1 true false 0 0 0
        all_goals first | decide +kernel | (left; decide) | (right; omega) | omega
      apply box z 2 11 2 1 false false 2 0 1
      all_goals first | decide +kernel | (left; decide) | (right; omega) | omega
  · have cases : q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q ≥ 17 := by omega
    rcases cases with h | h | h | h | h
    · by_cases h1a : a = 1
      · by_cases h1b : b = 1
        · apply box z 3 5 1 1 true true 1 1 0
          all_goals first | decide +kernel | (right; omega) | omega
        apply box z 3 5 1 2 true false 1 2 1
        all_goals first | decide +kernel | (left; decide) | (right; omega) | omega
      apply box z 3 5 2 1 false false 2 1 1
      all_goals first | decide +kernel | (left; decide) | (right; omega) | omega
    · by_cases h1a : a = 1
      · apply box z 3 7 1 1 true false 1 1 0
        all_goals first | decide +kernel | (left; decide) | (right; omega) | omega
      apply box z 3 7 2 1 false false 2 1 1
      all_goals first | decide +kernel | (left; decide) | (right; omega) | omega
    · by_cases h1a : a = 1
      · apply box z 3 11 1 1 true false 1 1 0
        all_goals first | decide +kernel | (left; decide) | (right; omega) | omega
      by_cases h2a : a = 2
      · apply box z 3 11 2 1 true false 2 1 0
        all_goals first | decide +kernel | (left; decide) | (right; omega) | omega
      apply box z 3 11 3 1 false false 3 1 1
      all_goals first | decide +kernel | (left; decide) | (right; omega) | omega
    · by_cases h1a : a = 1
      · apply box z 3 13 1 1 true false 1 1 0
        all_goals first | decide +kernel | (left; decide) | (right; omega) | omega
      by_cases h2a : a = 2
      · apply box z 3 13 2 1 true false 2 1 0
        all_goals first | decide +kernel | (left; decide) | (right; omega) | omega
      by_cases h3a : a = 3
      · by_cases h1b : b = 1
        · apply box z 3 13 3 1 true true 3 1 0
          all_goals first | decide +kernel | (right; omega) | omega
        apply box z 3 13 3 2 true false 3 2 1
        all_goals first | decide +kernel | (left; decide) | (right; omega) | omega
      apply box z 3 13 4 1 false false 4 1 1
      all_goals first | decide +kernel | (left; decide) | (right; omega) | omega
    · by_cases h1a : a = 1
      · apply box z 3 17 1 1 true false 0 0 0
        all_goals first | decide +kernel | (left; decide) | (right; omega) | omega
      apply box z 3 17 2 1 false false 0 0 0
      all_goals first | decide +kernel | (left; decide) | (right; omega) | omega
  · apply box z 5 7 1 1 false false 0 0 0
    all_goals first | decide +kernel | (left; decide) | (right; omega) | omega
