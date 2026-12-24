import OMAStatements.S_mo_405692
import Mathlib
-- Credit: @pankajarm

open Polynomial

namespace OMA.P_mo_405692

theorem pell_unbounded : ∀ x : ℕ, ∃ y z : ℕ, x < y ∧ y ^ 2 = 2 * z ^ 2 + 1 := by
  intro x
  induction x with
  | zero => exact ⟨3, 2, by norm_num, by norm_num⟩
  | succ n ih =>
    obtain ⟨y, z, hy, hyz⟩ := ih
    refine ⟨3 * y + 4 * z, 2 * y + 3 * z, by omega, ?_⟩
    nlinarith [hyz]

theorem pell_const {D : Type*} [CommRing D] [LinearOrder D] [IsStrictOrderedRing D]
    (y z : D[X]) (h : y ^ 2 = 2 * z ^ 2 + 1) : y.natDegree = 0 := by
  let K := FractionRing D
  let L := AlgebraicClosure K
  let f : D →+* L := (algebraMap K L).comp (algebraMap D K)
  have hf : Function.Injective f :=
    (algebraMap K L).injective.comp (IsFractionRing.injective D K)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (2 : L)
  set Y := y.map f
  set Z := z.map f
  have hYZ : Y ^ 2 = 2 * Z ^ 2 + 1 := by
    have := congrArg (Polynomial.map f) h
    simpa [Y, Z, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul] using this
  have hprod : (Y - C s * Z) * (Y + C s * Z) = 1 := by
    have h2 : (C s * C s : L[X]) = 2 := by
      rw [← C_mul, ← hs]; rfl
    linear_combination hYZ - Z ^ 2 * h2
  have hu1 : IsUnit (Y - C s * Z) := IsUnit.of_mul_eq_one _ hprod
  have hu2 : IsUnit (Y + C s * Z) := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hprod)
  have d1 := natDegree_eq_zero_of_isUnit hu1
  have d2 := natDegree_eq_zero_of_isUnit hu2
  have hsum : C (2 : L) * Y = (Y - C s * Z) + (Y + C s * Z) := by
    rw [show (C (2 : L)) = 2 by rfl]; ring
  have h2ne : (2 : L) ≠ 0 := by
    have : f 2 ≠ 0 := by
      intro h0
      have : (2 : D) = 0 := hf (by rw [h0, map_zero])
      exact two_ne_zero this
    simpa using this
  have hdeg : (C (2 : L) * Y).natDegree = 0 := by
    rw [hsum]
    have := natDegree_add_le (Y - C s * Z) (Y + C s * Z)
    omega
  rw [natDegree_C_mul h2ne] at hdeg
  rwa [natDegree_map_eq_of_injective hf] at hdeg

end OMA.P_mo_405692

open OMA.P_mo_405692 in
theorem OMA.solution : type_of% @OMA.S_mo_405692.main := by
  refine ⟨pell_unbounded, ?_⟩
  intro D _ _ _ R _ _ ⟨u, _, hu0, h⟩
  obtain ⟨w, y, z, hw, _, _, h1, _, h3, h4⟩ :=
    h (X ^ (u.natDegree + 1)) ⟨fun i => by
      rw [coeff_X_pow]; split
      · exact (R i).one_mem
      · exact (R i).zero_mem, by rw [leadingCoeff_X_pow]; exact zero_le_one⟩
  have hy := pell_const y z h4
  rw [eq_C_of_natDegree_eq_zero hy] at h3
  have hw0 : w.natDegree = 0 := by
    by_contra hne
    have hlt : (C (y.coeff 0)).degree < w.degree := by
      calc (C (y.coeff 0)).degree ≤ 0 := degree_C_le
        _ < w.degree := by
          rw [degree_eq_natDegree (fun h0 => hne (by rw [h0, natDegree_zero]))]
          exact_mod_cast Nat.pos_of_ne_zero hne
    unfold OMA.S_mo_405692.Below at h3
    rw [leadingCoeff_sub_of_degree_lt' hlt] at h3
    have := hw.2
    linarith
  rw [eq_C_of_natDegree_eq_zero hw0] at h1
  unfold OMA.S_mo_405692.Below at h1
  have hdeg : (u * (C (w.coeff 0) + 1)).degree < (X ^ (u.natDegree + 1) : D[X]).degree := by
    rw [degree_X_pow]
    calc (u * (C (w.coeff 0) + 1)).degree ≤ (u * (C (w.coeff 0) + 1)).natDegree :=
          degree_le_natDegree
      _ ≤ (u.natDegree : WithBot ℕ) := by
          exact_mod_cast (natDegree_mul_le.trans (by
            rw [← C_1, ← C_add, natDegree_C]; simp))
      _ < ((u.natDegree + 1 : ℕ) : WithBot ℕ) := by exact_mod_cast Nat.lt_succ_self _
  rw [leadingCoeff_sub_of_degree_lt' hdeg, leadingCoeff_X_pow] at h1
  linarith
