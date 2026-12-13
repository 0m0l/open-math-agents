import OMAStatements.S_mo_396048

open Polynomial

namespace D7Poly

lemma not_irred_factor (p f g : ℚ[X]) (he : p = f * g)
    (hf : 0 < f.natDegree) (hg : 0 < g.natDegree) : ¬ Irreducible p := by
  intro hp
  rcases hp.isUnit_or_isUnit he with h | h
  · have hzero := Polynomial.natDegree_eq_zero_of_isUnit h
    omega
  · have hzero := Polynomial.natDegree_eq_zero_of_isUnit h
    omega

theorem whole : type_of% @OMA.S_mo_396048.main := by
  have h1 : Irreducible (X - C 1 : ℚ[X]) := irreducible_X_sub_C 1
  have h2 : Irreducible (X ^ 2 + C 4 : ℚ[X]) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have hd : (X ^ 2 + C 4 : ℚ[X]).natDegree = 2 := by compute_degree <;> norm_num
      norm_num [hd]
    · intro x hx
      have h : x ^ 2 + 4 = 0 := by simpa [Polynomial.IsRoot] using hx
      nlinarith [sq_nonneg x]
  have he1 : ((X - C 1 : ℚ[X]).comp (X ^ 2)) =
      (X - C 1) * (X + C 1) := by
    simp [Polynomial.comp]
    ring
  have he2 : ((X ^ 2 + C 4 : ℚ[X]).comp (X ^ 2)) =
      (X ^ 2 + C 2 * X + C 2) * (X ^ 2 - C 2 * X + C 2) := by
    simp [Polynomial.comp]
    simp only [map_ofNat]
    ring
  have hd1 : (X - C 1 : ℚ[X]).natDegree = 1 := by compute_degree <;> norm_num
  have hd2 : (X + C 1 : ℚ[X]).natDegree = 1 := by compute_degree <;> norm_num
  have hd3 : (X ^ 2 + C 2 * X + C 2 : ℚ[X]).natDegree = 2 := by compute_degree <;> norm_num
  have hd4 : (X ^ 2 - C 2 * X + C 2 : ℚ[X]).natDegree = 2 := by compute_degree <;> norm_num
  refine ⟨⟨h1, not_irred_factor _ _ _ he1 (by omega) (by omega)⟩,
    h2, not_irred_factor _ _ _ he2 (by omega) (by omega), he2⟩

end D7Poly

theorem OMA.solution : type_of% @OMA.S_mo_396048.main := D7Poly.whole
