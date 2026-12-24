import OMAStatements.S_mo_408365
import Mathlib

namespace OMA_H_S
open OMA.S_mo_408365 Polynomial

lemma s0 : chebS 0 = 1 := by simp [chebS]
lemma s1 : chebS 1 = X := by simp [chebS]
lemma s2 (n : ℕ) : chebS (n+2) = X * chebS (n+1) - chebS n := by rw [chebS]

lemma deg (n : ℕ) : ((chebS n).natDegree = n ∧ (chebS n).Monic) ∧
    ((chebS (n+1)).natDegree = n+1 ∧ (chebS (n+1)).Monic) := by
  induction n with
  | zero => simp [s0, s1, monic_X]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨⟨d0, m0⟩, d1, m1⟩ := ih
    have hm : (X * chebS (n+1)).Monic := monic_X.mul m1
    have hd : (X * chebS (n+1)).natDegree = n+2 := by
      rw [monic_X.natDegree_mul m1, natDegree_X, d1]; omega
    have hlt : (chebS n).degree < (X * chebS (n+1)).degree := by
      rw [degree_eq_natDegree hm.ne_zero, degree_eq_natDegree m0.ne_zero, hd, d0]
      exact_mod_cast (by omega : n < n+2)
    rw [s2]
    refine ⟨?_, hm.sub_of_left hlt⟩
    rw [natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hlt), hd]

lemma xs (j : ℕ) (hj : 1 ≤ j) : X * chebS j = chebS (j+1) + chebS (j-1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j-1, by omega⟩
  rw [s2, Nat.add_sub_cancel]; ring

lemma cg (m : ℕ) : ∀ n, m ≤ n → chebS m * chebS n =
    ∑ k ∈ Finset.range (m + 1), chebS (m + n - 2 * k) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro n hn
    match m, ih, hn with
    | 0, _, _ => simp [s0]
    | 1, _, hn =>
      rw [s1, xs n hn, Finset.sum_range_succ, Finset.sum_range_one]
      congr 2 <;> omega
    | m+2, ih, hn =>
      have h1 := ih (m+1) (by omega) n (by omega)
      have h0 := ih m (by omega) n (by omega)
      have e : X * ∑ k ∈ Finset.range (m+2), chebS (m+1+n-2*k)
          = (∑ k ∈ Finset.range (m+2), chebS (m+2+n-2*k))
            + ∑ k ∈ Finset.range (m+2), chebS (m+n-2*k) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [xs _ (by omega)]
        congr 2 <;> omega
      rw [s2, sub_mul, mul_assoc, h1, h0, e, Finset.sum_range_succ (fun k => chebS (m+n-2*k)) (m+1),
        Finset.sum_range_succ (fun k => chebS (m+2+n-2*k)) (m+2)]
      have : m+n-2*(m+1) = m+2+n-2*(m+2) := by omega
      rw [this]; ring

lemma par (n : ℕ) : (chebS n).comp (-X) = (-1) ^ n * chebS n ∧
    (chebS (n+1)).comp (-X) = (-1) ^ (n+1) * chebS (n+1) := by
  induction n with
  | zero => simp [s0, s1]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [s2, sub_comp, mul_comp, X_comp, ih.1, ih.2]; ring

lemma ev (q : ℂ) (hq : q ≠ 0) (n : ℕ) :
    ((q - q⁻¹) * eval₂ (Int.castRingHom ℂ) (q + q⁻¹) (chebS n) = q ^ (n + 1) - (q⁻¹) ^ (n + 1)) ∧
    ((q - q⁻¹) * eval₂ (Int.castRingHom ℂ) (q + q⁻¹) (chebS (n+1)) = q ^ (n + 2) - (q⁻¹) ^ (n + 2)) := by
  have h : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
  induction n with
  | zero =>
    refine ⟨by simp [s0], ?_⟩
    rw [show chebS (0+1) = X from s1, eval₂_X]; ring
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [s2, eval₂_sub, eval₂_mul, eval₂_X]
    linear_combination (q + q⁻¹) * ih.2 - ih.1 + (q^(n+1) - q⁻¹^(n+1)) * h

lemma two (n : ℕ) : ((chebS n).eval 2 = (n:ℤ)+1 ∧ (chebS (n+1)).eval 2 = (n:ℤ)+2) := by
  induction n with
  | zero => simp [s0, s1]
  | succ n ih =>
    refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
    rw [s2, eval_sub, eval_mul, eval_X, ih.1, ih.2]; push_cast; ring

lemma ntwo (n : ℕ) : ((chebS n).eval (-2) = (-1)^n * ((n:ℤ)+1) ∧
    (chebS (n+1)).eval (-2) = (-1)^(n+1) * ((n:ℤ)+2)) := by
  induction n with
  | zero => simp [s0, s1]
  | succ n ih =>
    refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
    rw [s2, eval_sub, eval_mul, eval_X, ih.1, ih.2]; push_cast; ring

end OMA_H_S

open OMA.S_mo_408365 Polynomial OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_408365.main := by
  refine ⟨⟨fun n => ⟨(deg n).1.1, (deg n).1.2⟩, fun n => (par n).1, fun n q hq => (ev q hq n).1,
    fun n => ⟨(two n).1, (ntwo n).1⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro m n
    rcases le_total m n with h | h
    · rw [min_eq_left h]; exact cg m n h
    · rw [min_eq_right h, mul_comm, add_comm m n]; exact cg n m h
  · refine ⟨by norm_num [jonesTrefoil], by norm_num [jonesTrefoil], ?_, ?_, fun t => rfl,
      by norm_num [jonesTrefoil, jonesMirrorTrefoil]⟩
    · simp [polyTrefoil, derivative_pow]; try norm_num
    · simp [polyTrefoil, derivative_pow]; try norm_num
  · refine ⟨by norm_num [jonesFig8], by norm_num [jonesFig8], ?_, ?_, fun t _ => ?_⟩
    · simp [polyFig8Shifted, derivative_pow]; try norm_num
    · simp [polyFig8Shifted, derivative_pow]; try norm_num
    · simp only [jonesFig8, inv_inv]; ring
  · intro q h
    have hq : q ≠ 0 := by
      rintro rfl; norm_num at h
    have e : q + q⁻¹ = 1 := by
      field_simp
      linear_combination h
    rw [e, s2 0, s1, s0]
    simp
