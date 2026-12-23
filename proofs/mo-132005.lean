import OMAStatements.S_mo_132005
import Mathlib

namespace OMA.Sol132005

open MvPolynomial

theorem finrank_hom (n : ℕ) :
    Module.finrank ℚ (homogeneousSubmodule (Fin 4) ℚ n) = (3 + n).choose n := by
  have hs : {d : Fin 4 →₀ ℕ | d.degree = n} =
      ((Finset.univ : Finset (Fin 4)).finsuppAntidiag n : Set (Fin 4 →₀ ℕ)) := by
    ext d
    simp [Finsupp.degree_eq_sum]
  have h1 : homogeneousSubmodule (Fin 4) ℚ n =
      restrictSupport ℚ ((Finset.univ : Finset (Fin 4)).finsuppAntidiag n : Set (Fin 4 →₀ ℕ)) := by
    rw [homogeneousSubmodule_eq_finsupp_supported, hs]
    rfl
  rw [h1, Module.finrank_eq_nat_card_basis (basisRestrictSupport ℚ _)]
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp

end OMA.Sol132005

open MvPolynomial OMA.Sol132005 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_132005.main) := by
  intro h
  have hfin : Module.Finite ℚ (homogeneousSubmodule (Fin 4) ℚ 1) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 4) ℚ 1)
  have hX : ∀ i : Fin 4, (X i : MvPolynomial (Fin 4) ℚ) ∈ homogeneousSubmodule (Fin 4) ℚ 1 :=
    fun i => isHomogeneous_X ℚ i
  have hX0 : (X 0 : MvPolynomial (Fin 4) ℚ) ≠ 0 := X_ne_zero 0
  obtain ⟨x, hx1, hxnz, hx⟩ := @h ℚ _ _ (MvPolynomial (Fin 4) ℚ) _ _
    (homogeneousSubmodule (Fin 4) ℚ) (MvPolynomial.gradedAlgebra)
    (by rw [homogeneousSubmodule_zero, Submodule.one_eq_range])
    hfin
    (by
      apply top_le_iff.mp
      rw [← adjoin_range_X]
      apply Algebra.adjoin_mono
      rintro _ ⟨i, rfl⟩
      exact hX i)
    ⟨X 0, hX 0, mem_nonZeroDivisors_of_ne_zero hX0⟩
    2 le_rfl
    ((homogeneousSubmodule (Fin 4) ℚ 1).map (LinearMap.mulLeft ℚ (X 0)))
    (by
      rintro _ ⟨p, hp, rfl⟩
      exact (isHomogeneous_X ℚ 0).mul hp)
    (by
      have h2 := Submodule.finrank_map_le (LinearMap.mulLeft ℚ (X 0 : MvPolynomial (Fin 4) ℚ))
        (homogeneousSubmodule (Fin 4) ℚ 1)
      have e1 := finrank_hom 1
      have e2 := finrank_hom 2
      have c1 : (3 + 1).choose 1 = 4 := by decide
      have c2 : (3 + 2).choose 2 = 10 := by decide
      rw [c1] at e1
      rw [c2] at e2
      show _ + Module.finrank ℚ (homogeneousSubmodule (Fin 4) ℚ 1) < _
      omega)
  have hmem : x * X 0 ∈ (homogeneousSubmodule (Fin 4) ℚ 1).map (LinearMap.mulLeft ℚ (X 0)) :=
    ⟨x, hx1, by simp [mul_comm]⟩
  have h0 := hx (X 0) (hX 0) hmem
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact nonZeroDivisors.ne_zero hxnz h1
  · exact hX0 h1
