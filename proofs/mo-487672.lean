import OMAStatements.S_mo_487672

open Polynomial OMA.S_mo_487672

namespace OMA.P_mo_487672

private noncomputable def quad (R : Type) [CommRing R] : R[X] :=
  X ^ 2 + X + C 1

private theorem quad_degree (R : Type) [Field R] : (quad R).natDegree = 2 := by
  unfold quad
  rw [natDegree_add_C, natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · simp

private theorem quad_no_root (a : ZMod 2) : ¬ IsRoot (quad (ZMod 2)) a := by
  have h : ∀ b : ZMod 2, b ^ 2 + b + 1 ≠ 0 := by decide
  simpa only [IsRoot.def, quad, eval_add, eval_pow, eval_X, eval_C] using h a

private theorem quad_minpoly {K : Type} [Field K] [Algebra (ZMod 2) K]
    {a : K} (ha : a ^ 2 + a + 1 = 0) : minpoly (ZMod 2) a = quad (ZMod 2) := by
  symm
  apply minpoly.eq_of_irreducible_of_monic
  · exact irreducible_of_degree_le_three_of_not_isRoot (by rw [quad_degree]; decide)
      quad_no_root
  · simpa [quad] using ha
  · apply monic_of_natDegree_le_of_coeff_eq_one 2
    · rw [quad_degree]
    · simp only [quad, coeff_add, coeff_X_pow, coeff_X, coeff_C]
      simp

private theorem quartic_fixed {K : Type} [Field K] {a : K}
    (ha : a ^ 2 + a + 1 = 0) : a ^ 4 = a := by
  linear_combination (a * (a - 1)) * ha

private theorem fixed_in_subfield {K : Type} [Field K] {a : K}
    (ha : a ^ 2 + a + 1 = 0) (S : Subfield K) (haS : a ∈ S)
    (b : K) (hb : b ^ 4 = b) : b ∈ S := by
  have hz : b * (b - 1) * (b ^ 2 + b + 1) = 0 := by
    linear_combination hb
  rcases mul_eq_zero.mp hz with h01 | hquad
  · rcases mul_eq_zero.mp h01 with h0 | h1
    · rw [h0]
      exact S.zero_mem
    · rw [sub_eq_zero.mp h1]
      exact S.one_mem
  · have hf : (b - a) * (b + a + 1) = 0 := by
      linear_combination hquad - ha
    rcases mul_eq_zero.mp hf with h | h
    · rwa [sub_eq_zero.mp h]
    · have hb' : b = -(a + 1) := by linear_combination h
      rw [hb']
      exact S.neg_mem (S.add_mem haS S.one_mem)

private theorem root_not_base {K : Type} [Field K] [Algebra (ZMod 2) K]
    {a : K} (ha : a ^ 2 + a + 1 = 0) : a ∉ Set.range (algebraMap (ZMod 2) K) := by
  rintro ⟨b, rfl⟩
  apply quad_no_root b
  change (quad (ZMod 2)).eval b = 0
  apply (algebraMap (ZMod 2) K).injective
  simpa only [quad, eval_add, eval_pow, eval_X, eval_C, eval_one, map_add, map_pow, map_one, map_zero] using ha

private theorem root_in_sixteen {K : Type} [Field K] (hcard : Nat.card K = 16) :
    ∃ a : K, a ^ 2 + a + 1 = 0 := by
  have hs : (X ^ 16 - X : K[X]).Splits := by
    rw [← hcard]
    exact splits_X_pow_nat_card_sub_X
  have hd : quad K ∣ (X ^ 16 - X : K[X]) := by
    refine ⟨X * (X - 1) * (X ^ 12 + X ^ 9 + X ^ 6 + X ^ 3 + 1), ?_⟩
    unfold quad
    rw [map_one]
    ring
  have hdeg : (quad K).degree ≠ 0 := by
    rw [degree_eq_natDegree (by
      intro h
      have := quad_degree K
      rw [h, natDegree_zero] at this
      omega), quad_degree]
    decide
  obtain ⟨a, ha⟩ := (hs.of_dvd (by
    intro h
    have hcoeff := congrArg (fun p : K[X] => p.coeff 16) h
    simp [coeff_sub, coeff_X_pow, coeff_X] at hcoeff) hd).exists_eval_eq_zero hdeg
  exact ⟨a, by simpa [quad] using ha⟩

private theorem torsion_formula_false {K : Type} [Field K] [Algebra (ZMod 2) K]
    (a : K) :
    ¬ hasTorsionCharpoly 2 (operator a 2) (operator a 2) X
      ((quad (ZMod 2)).map C - C (quad (ZMod 2))) := by
  rintro ⟨e, M, he, hrel, _, hM, hchar⟩
  let f := Ideal.Quotient.mk (Ideal.span ({X} : Set (ZMod 2)[X]))
  have hzero : M.map f = 0 := by
    ext i j
    change f (M i j) = 0
    apply (Ideal.Quotient.eq_zero_iff_dvd X (M i j)).mpr
    apply (hrel (fun k => M k j)).mp _ i
    rw [← hM j]
    simpa using he j
  change M.charpoly.map f = ((quad (ZMod 2)).map C - C (quad (ZMod 2))).map f at hchar
  rw [← Matrix.charpoly_map, hzero, Matrix.charpoly_zero, Fintype.card_fin] at hchar
  have hcoeff := congrArg (fun p => Polynomial.coeff p 1) hchar
  have hfX : f X = 0 := Ideal.Quotient.mk_singleton_self X
  have h01 : (0 : (ZMod 2)[X] ⧸ Ideal.span ({X} : Set (ZMod 2)[X])) = 1 := by
    simpa [quad, coeff_sub, coeff_add, coeff_X_pow, coeff_X, coeff_C, hfX] using hcoeff
  have hunit : f (1 : (ZMod 2)[X]) = 0 := by simpa using h01.symm
  have hd := (Ideal.Quotient.eq_zero_iff_dvd X (1 : (ZMod 2)[X])).mp hunit
  simp [X_dvd_iff] at hd

end OMA.P_mo_487672

open OMA.P_mo_487672 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487672.main) := by
  intro h
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let K := GaloisField 2 4
  have hcard : Nat.card K = 16 := GaloisField.card 2 4 (by decide)
  obtain ⟨a, ha⟩ := root_in_sixteen hcard
  have hmin := quad_minpoly ha
  have hnot : ¬ (X : (ZMod 2)[X]) ∣ minpoly (ZMod 2) a := by
    rw [hmin, X_dvd_iff]
    simp only [quad, coeff_add, coeff_X_pow, coeff_X, coeff_C]
    simp
  have haFix : a ^ (Fintype.card (ZMod 2) ^ 2) = a := by
    rw [ZMod.card]
    exact quartic_fixed ha
  have hgen : ∀ S : Subfield K, a ∈ S →
      ∀ b : K, b ^ (Fintype.card (ZMod 2) ^ 2) = b → b ∈ S := by
    rw [ZMod.card]
    exact fixed_in_subfield ha
  have hres := h (ZMod 2) K 2 2 (by decide) (by decide)
    (by simpa [ZMod.card] using hcard) a a haFix hgen haFix (root_not_base ha)
    X irreducible_X hnot 0
  apply torsion_formula_false a
  simpa [hmin] using hres
