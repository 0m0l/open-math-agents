import OMAReductions.R_oeis_a362727_R1_H3_R1_H3_R1
import Mathlib

/-!
OEIS A362727, step R1.H3.R1.H3.R1.H2 (the tower moment at the levels r >= 3), reduction R1.

The series of the parent statement keeps only the odd indices of A: it is T(x) - T(-x), where T is the
plain tower series of A (no parity filter). Squaring, the parent coefficient at p^r j is
  (1 + (-1)^j) [x^(p^r j)] T^2  -  2 [x^(p^r j)] T(x) T(-x).
So the parent follows from:
- H1: the tower law for the plain square T^2. This is the 726 tower at the levels r >= 3 (the sibling step
  oeis-a362726.R1.H3.R1.H3.R1.H2), written with the alternating-sum form of A208675.
- H2: the same law for the signed product T(x) T(-x). At level 2 this signed part was the elementary half
  (palindrome and Lucas, no core needed).
Given H1, H2 is equivalent to the parent at even j (at odd j both sides vanish), so this step isolates the
727-specific part of the tower into the signed product.
-/

namespace OMA.SisterLevels727

open PowerSeries Finset

theorem div_parity (q i : ℕ) (hq : q % 2 = 1) (h : q ∣ i) : (i / q) % 2 = i % 2 := by
  obtain ⟨m, rfl⟩ := h
  have h0 : 0 < q := by omega
  rw [Nat.mul_div_cancel_left m h0, Nat.mul_mod, hq, one_mul, Nat.mod_mod]

theorem neg_sq_coeff (f : ℕ → ℚ) (N : ℕ) :
    coeff N ((mk fun i => (-1 : ℚ) ^ i * f i) ^ 2) = (-1 : ℚ) ^ N * coeff N ((mk f) ^ 2) := by
  rw [pow_two, pow_two, coeff_mul, coeff_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  simp only [coeff_mk]
  rw [← hx, pow_add]
  ring

theorem split_sq (f : ℕ → ℚ) (N : ℕ) :
    coeff N ((mk f - mk fun i => (-1 : ℚ) ^ i * f i) ^ 2) =
      (1 + (-1 : ℚ) ^ N) * coeff N ((mk f) ^ 2) - 2 * coeff N (mk f * mk fun i => (-1 : ℚ) ^ i * f i) := by
  have e : (mk f - mk fun i => (-1 : ℚ) ^ i * f i) ^ 2 = (mk f) ^ 2 + (mk fun i => (-1 : ℚ) ^ i * f i) ^ 2 -
      ((mk f * mk fun i => (-1 : ℚ) ^ i * f i) + (mk f * mk fun i => (-1 : ℚ) ^ i * f i)) := by ring
  rw [e, map_sub, map_add, map_add, neg_sq_coeff]
  ring

theorem coeff_G (A : ℕ → ℤ) (q : ℕ) (hq : q % 2 = 1) (N : ℕ) :
    coeff N ((mk fun i : ℕ => ((q : ℕ) : ℚ) *
        (if i % 2 = 1 then 2 * (A i : ℚ) / (i : ℚ) else 0) - if q ∣ i then
        (if (i / q) % 2 = 1 then 2 * (A (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0) else 0) ^ 2) =
      (1 + (-1 : ℚ) ^ N) * coeff N ((mk fun i : ℕ => ((q : ℕ) : ℚ) * ((A i : ℚ) / (i : ℚ)) -
        if q ∣ i then (A (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0) ^ 2) -
      2 * coeff N ((mk fun i : ℕ => ((q : ℕ) : ℚ) * ((A i : ℚ) / (i : ℚ)) -
        if q ∣ i then (A (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0) * mk fun i : ℕ => (-1 : ℚ) ^ i * (((q : ℕ) : ℚ) * ((A i : ℚ) / (i : ℚ)) -
        if q ∣ i then (A (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)) := by
  have hser : (mk fun i : ℕ => ((q : ℕ) : ℚ) *
        (if i % 2 = 1 then 2 * (A i : ℚ) / (i : ℚ) else 0) - if q ∣ i then
        (if (i / q) % 2 = 1 then 2 * (A (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0) else 0) =
      (mk fun i : ℕ => ((q : ℕ) : ℚ) * ((A i : ℚ) / (i : ℚ)) -
        if q ∣ i then (A (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0) - mk fun i : ℕ => (-1 : ℚ) ^ i * (((q : ℕ) : ℚ) * ((A i : ℚ) / (i : ℚ)) -
        if q ∣ i then (A (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0) := by
    ext i
    rw [map_sub, coeff_mk, coeff_mk, coeff_mk]
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · have hs : (-1 : ℚ) ^ i = 1 := (Nat.even_iff.mpr hi).neg_one_pow
      by_cases hd : q ∣ i
      · rw [if_pos hd, if_pos hd, div_parity q i hq hd, hi, hs]
        simp
      · rw [if_neg hd, if_neg hd, hs, hi]
        simp
    · have hs : (-1 : ℚ) ^ i = -1 := (Nat.odd_iff.mpr hi).neg_one_pow
      by_cases hd : q ∣ i
      · rw [if_pos hd, if_pos hd, div_parity q i hq hd, hs, if_pos hi, if_pos hi]
        ring
      · rw [if_neg hd, if_neg hd, hs, if_pos hi]
        ring
  rw [hser]
  exact split_sq _ N

end OMA.SisterLevels727

namespace OMA.R_oeis_a362727_R1_H3_R1_H3_R1_H2_R1

/-- The tower law at the levels r >= 3 for the plain square of the tower series of A (A = A208675 at
k >= 1): the 726 statement oeis-a362726.R1.H3.R1.H3.R1.H2, written for the alternating-sum form of A. -/
def H1 : Prop :=
  ∀ A : ℕ → ℤ, (∀ k, A k = (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i * (((k) - 1).choose i : ℤ) * ((2 * (k) - i - 1).choose ((k) - i) : ℤ) ^ 2)) →
  ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ r j : ℕ, 3 ≤ r → 0 < j → ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
    PowerSeries.coeff (p ^ r * j) ((PowerSeries.mk fun i : ℕ => ((p ^ r : ℕ) : ℚ) * ((A i : ℚ) / (i : ℚ)) -
        if p ^ r ∣ i then (A (i / p ^ r) : ℚ) / ((i / p ^ r : ℕ) : ℚ) else 0) ^ 2) -
      PowerSeries.coeff (p ^ (r - 1) * j) ((PowerSeries.mk fun i : ℕ => ((p ^ (r - 1) : ℕ) : ℚ) * ((A i : ℚ) / (i : ℚ)) -
        if p ^ (r - 1) ∣ i then (A (i / p ^ (r - 1)) : ℚ) / ((i / p ^ (r - 1) : ℕ) : ℚ) else 0) ^ 2) =
      (p : ℚ) ^ (3 * r) * u / v

/-- The same tower law for the signed product T(x) T(-x) of the tower series of A. -/
def H2 : Prop :=
  ∀ A : ℕ → ℤ, (∀ k, A k = (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i * (((k) - 1).choose i : ℤ) * ((2 * (k) - i - 1).choose ((k) - i) : ℤ) ^ 2)) →
  ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ r j : ℕ, 3 ≤ r → 0 < j → ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
    PowerSeries.coeff (p ^ r * j) ((PowerSeries.mk fun i : ℕ => ((p ^ r : ℕ) : ℚ) * ((A i : ℚ) / (i : ℚ)) -
        if p ^ r ∣ i then (A (i / p ^ r) : ℚ) / ((i / p ^ r : ℕ) : ℚ) else 0) *
        PowerSeries.mk fun i : ℕ => (-1 : ℚ) ^ i * (((p ^ r : ℕ) : ℚ) * ((A i : ℚ) / (i : ℚ)) -
        if p ^ r ∣ i then (A (i / p ^ r) : ℚ) / ((i / p ^ r : ℕ) : ℚ) else 0)) -
      PowerSeries.coeff (p ^ (r - 1) * j) ((PowerSeries.mk fun i : ℕ => ((p ^ (r - 1) : ℕ) : ℚ) * ((A i : ℚ) / (i : ℚ)) -
        if p ^ (r - 1) ∣ i then (A (i / p ^ (r - 1)) : ℚ) / ((i / p ^ (r - 1) : ℕ) : ℚ) else 0) *
        PowerSeries.mk fun i : ℕ => (-1 : ℚ) ^ i * (((p ^ (r - 1) : ℕ) : ℚ) * ((A i : ℚ) / (i : ℚ)) -
        if p ^ (r - 1) ∣ i then (A (i / p ^ (r - 1)) : ℚ) / ((i / p ^ (r - 1) : ℕ) : ℚ) else 0)) =
      (p : ℚ) ^ (3 * r) * u / v

theorem main : H1 → H2 → OMA.R_oeis_a362727_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_oeis_a362727_R1_H3_R1_H3_R1.H2
  intro A hA p hp hp7 r j hr hj
  obtain ⟨u1, v1, hv1, e1⟩ := h1 A hA p hp hp7 r j hr hj
  obtain ⟨u2, v2, hv2, e2⟩ := h2 A hA p hp hp7 r j hr hj
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hodd : ∀ m : ℕ, (p ^ m) % 2 = 1 := fun m => by rw [Nat.pow_mod, hpo, one_pow]; norm_num
  have hsgn : ∀ m : ℕ, (-1 : ℚ) ^ (p ^ m * j) = (-1 : ℚ) ^ j := fun m => by
    rw [pow_mul, (Nat.odd_iff.mpr (hodd m)).neg_one_pow]
  rw [OMA.SisterLevels727.coeff_G A (p ^ r) (hodd r), OMA.SisterLevels727.coeff_G A (p ^ (r - 1)) (hodd (r - 1)),
    hsgn, hsgn]
  refine ⟨(1 + (-1) ^ j) * u1 * v2 - 2 * u2 * v1, v1 * v2, ?_, ?_⟩
  · intro hd
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h | h
    · exact hv1 h
    · exact hv2 h
  · have hv1' : (v1 : ℚ) ≠ 0 := by exact_mod_cast (show v1 ≠ 0 from fun h => hv1 (h ▸ dvd_zero _))
    have hv2' : (v2 : ℚ) ≠ 0 := by exact_mod_cast (show v2 ≠ 0 from fun h => hv2 (h ▸ dvd_zero _))
    have hR : (p : ℚ) ^ (3 * r) * (((1 + (-1) ^ j) * u1 * v2 - 2 * u2 * v1 : ℤ) : ℚ) / ((v1 * v2 : ℤ) : ℚ) =
        (1 + (-1 : ℚ) ^ j) * ((p : ℚ) ^ (3 * r) * u1 / v1) - 2 * ((p : ℚ) ^ (3 * r) * u2 / v2) := by
      push_cast
      field_simp
    rw [hR, ← e1, ← e2]
    ring

end OMA.R_oeis_a362727_R1_H3_R1_H3_R1_H2_R1
