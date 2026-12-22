import OMAStatements.S_mo_101248
import Mathlib



open Polynomial OMA.S_mo_101248 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_101248.main) := by
  intro H
  let J : Ideal (ZMod 2)[X] := Ideal.span {X ^ 2 - X}
  have hJ1 : (1 : (ZMod 2)[X]) ∉ J := by
    intro h
    rw [Ideal.mem_span_singleton] at h
    have hu := isUnit_of_dvd_one h
    have hd := natDegree_eq_zero_of_isUnit hu
    have : (X ^ 2 - X : (ZMod 2)[X]).natDegree = 2 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp
    omega
  have hL : ∀ a : ZMod 2, J ≤ Ideal.comap (translation a) J := by
    intro a
    rw [Ideal.span_le]
    rintro _ rfl
    rw [SetLike.mem_coe, Ideal.mem_comap]
    show eval₂ C (X + C a) (X ^ 2 - X) ∈ J
    have e : eval₂ C (X + C a) (X ^ 2 - X) = X ^ 2 - X + C (2 * a) * X + C (a ^ 2 - a) := by
      simp only [eval₂_sub, eval₂_X_pow, eval₂_X, map_mul, map_sub, map_pow, map_ofNat]; ring
    have h2 : (2 : ZMod 2) * a = 0 ∧ a ^ 2 - a = 0 := by clear e; revert a; decide
    rw [e, h2.1, h2.2, map_zero, zero_mul, add_zero, add_zero]
    exact Ideal.subset_span rfl
  have hR := (H (ZMod 2) J).mp hL
  have hmem : (X ^ 2 - X : (ZMod 2)[X]) ∈ J := Ideal.subset_span rfl
  have h2 := hR hmem
  rw [Ideal.mem_comap, Ideal.mem_map_C_iff] at h2
  have h3 := h2 2
  apply hJ1
  have e : rightUnit (ZMod 2) (X ^ 2 - X) = X ^ 2 + C (2 * X - 1) * X + C (X ^ 2 - X) := by
    show eval₂ (C.comp C) (C X + X) (X ^ 2 - X) = _
    simp only [eval₂_sub, eval₂_X_pow, eval₂_X, map_sub, map_mul, map_pow, map_ofNat, map_one]
    ring
  rw [e] at h3
  have hc : (X ^ 2 + C (2 * X - 1) * X + C (X ^ 2 - X) : ((ZMod 2)[X])[X]).coeff 2 = 1 := by
    rw [coeff_add, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
    simp
  rw [hc] at h3
  exact h3
