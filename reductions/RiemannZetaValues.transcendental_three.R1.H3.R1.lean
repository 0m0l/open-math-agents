import OMAReductions.R_RiemannZetaValues_transcendental_three_R1
import Mathlib.Tactic

/-!
# A return-count criterion for the reciprocal cube series

Count times n between zero and N at which n times each of the first
powers lies within 1/M of an integer. The zeroth power costs nothing.
A polynomial relation of degree d forces the count for d positive
powers to have a lower bound of order (N+1)/M^(d-1). The constant
depends on the relation but the bound is uniform in both parameters.

The transfer uses multiplication of the return time by the absolute
leading coefficient. Thus the open estimate involves no coefficients,
no divisibility restriction on the times and no prescribed rate of decay.
-/

namespace OMA.R_RiemannZetaValues_transcendental_three_R1_H3_R1

open Polynomial Finset
open scoped Classical

private noncomputable def visits (x : ℝ) (d M N : ℕ) : Finset ℕ :=
  (range (N+1)).filter fun n => ∀ i < d, ∃ z : ℤ, |(n : ℝ) * x^i - z| * M ≤ 1

/-- General simultaneous recurrence in d-1 coordinates. The factor two
allows both orders of a pair in the same box of a partition. -/
def H1 : Prop :=
  ∀ (x : ℝ) (d M N : ℕ), 2 ≤ d → 1 ≤ M →
    N + 1 ≤ 2 * M^(d-1) * (visits x d M N).card

/-- At the reciprocal cube series, the count in d coordinates can fall
below every positive multiple of the scale for d-1 coordinates. -/
def H2 : Prop :=
  let x : ℝ := ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1)^3
  ∀ d : ℕ, 2 ≤ d → ∀ C : ℕ, ∃ M N : ℕ, 1 ≤ M ∧
    C * M^(d-1) * (visits x (d+1) M N).card < N + 1

section Approximation

private theorem scaled_error {e : ℝ} {K M : ℕ} (h : |e| * (↑(K*M) : ℝ) ≤ 1)
    (c : ℤ) : |(c : ℝ) * e| * M * K ≤ (c.natAbs : ℝ) := by
  have hc : (c.natAbs : ℝ) = |(c : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [hc, abs_mul]
  push_cast at h
  nlinarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (c : ℝ))]

private theorem transfer {x : ℝ} {d K M n : ℕ} {a : ℤ} (c : ℕ → ℤ)
    (hk : 0 < K) (ha : a.natAbs ≤ K) (hc : (∑ i ∈ range d, (c i).natAbs) ≤ K)
    (rel : (∑ i ∈ range d, (c i : ℝ) * x^i) + (a : ℝ) * x^d = 0)
    (near : ∀ i < d, ∃ z : ℤ, |(n : ℝ) * x^i - z| * (↑(K*M) : ℝ) ≤ 1) :
    ∀ i < d+1, ∃ z : ℤ, (|((a.natAbs*n : ℕ) : ℝ) * x^i - z| * M ≤ 1) := by
  choose! z hz using near
  have pos : (0 : ℝ) < K := by exact_mod_cast hk
  intro i hi
  by_cases h : i < d
  · refine ⟨(a.natAbs : ℤ) * z i, ?_⟩
    apply le_of_mul_le_mul_right _ pos
    rw [one_mul]
    have he := scaled_error (hz i h) (a.natAbs : ℤ)
    rw [Int.natAbs_natCast] at he
    simp only [Nat.cast_mul, Int.cast_mul, Int.cast_natCast] at he ⊢
    rw [mul_assoc (↑a.natAbs : ℝ) (n : ℝ), ← mul_sub]
    exact he.trans (by exact_mod_cast ha)
  have hid : i = d := by omega
  subst i
  let s : ℤ := ∑ j ∈ range d, c j * z j
  have bound : |(a : ℝ) * n * x^d + (s : ℝ)| * M ≤ 1 := by
    let e := fun j => (c j : ℝ) * ((n : ℝ) * x^j - z j)
    have eq : (a : ℝ) * n * x^d + (s : ℝ) = -∑ j ∈ range d, e j := by
      dsimp [s, e]
      push_cast
      simp only [mul_sub, sum_sub_distrib, show ∀ j : ℕ,
        (c j : ℝ) * ((n : ℝ) * x^j) = n * ((c j : ℝ) * x^j) by intros; ring,
        ← mul_sum]
      linear_combination (n : ℝ) * rel
    rw [eq, abs_neg]
    apply le_of_mul_le_mul_right _ pos
    rw [one_mul]
    calc
      _ ≤ (∑ j ∈ range d, |e j|) * M * K :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs e _) (by positivity)) pos.le
      _ = ∑ j ∈ range d, |e j| * M * K := by rw [sum_mul, sum_mul]
      _ ≤ ∑ j ∈ range d, ((c j).natAbs : ℝ) :=
        sum_le_sum fun j hj => scaled_error (hz j (mem_range.mp hj)) (c j)
      _ ≤ K := by exact_mod_cast hc
  have hab : (a.natAbs : ℝ) = |(a : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rcases le_total 0 (a : ℝ) with hp | hp
  · refine ⟨-s, ?_⟩
    rw [Nat.cast_mul, hab, abs_of_nonneg hp, Int.cast_neg, sub_neg_eq_add]
    exact bound
  · refine ⟨s, ?_⟩
    rw [Nat.cast_mul, hab, abs_of_nonpos hp, neg_mul, neg_mul, ← neg_add', abs_neg]
    exact bound

end Approximation

theorem main : H1 → H2 → OMA.R_RiemannZetaValues_transcendental_three_R1.H3 := by
  intro lower thin P hP hd hroot
  let x : ℝ := ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1)^3
  let d := P.natDegree
  let a := P.leadingCoeff
  let q := a.natAbs
  let K := q + ∑ i ∈ range d, (P.coeff i).natAbs
  have hq : 0 < q := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hP)
  have hk : 0 < K := by unfold K; omega
  have rel : (∑ i ∈ range d, (P.coeff i : ℝ) * x^i) + (a : ℝ) * x^d = 0 := by
    rw [aeval_eq_sum_range, sum_range_succ, coeff_natDegree] at hroot
    simpa only [zsmul_eq_mul] using hroot
  obtain ⟨M, N, hM, hsmall⟩ := thin d hd (2*q*K^(d-1))
  have inject : (visits x d (K*M) (N/q)).card ≤ (visits x (d+1) M N).card := by
    apply card_le_card_of_injOn (fun n => q*n)
    · intro n hn
      obtain ⟨hb, ht⟩ := mem_filter.mp hn
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), ?_⟩
      · exact (Nat.mul_le_mul_left q (Nat.le_of_lt_succ (mem_range.mp hb))).trans
          (Nat.mul_div_le N q)
      · exact transfer P.coeff hk (Nat.le_add_right q _) (Nat.le_add_left _ _) rel ht
    · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hq h
  have low := lower x d (K*M) (N/q) hd (Nat.mul_pos hk hM)
  apply hsmall.not_ge
  calc
    N + 1 ≤ (N/q + 1) * q := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hq
    _ ≤ (2 * (K*M)^(d-1) * (visits x (d+1) M N).card) * q :=
      Nat.mul_le_mul_right q (low.trans (Nat.mul_le_mul_left _ inject))
    _ = _ := by rw [mul_pow]; ring

end OMA.R_RiemannZetaValues_transcendental_three_R1_H3_R1
