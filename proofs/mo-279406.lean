import OMAStatements.S_mo_279406
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279406.main := by
  intro n hn
  let U : WeierstrassCurve (MvPolynomial (Fin 5) ℤ) :=
    ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4⟩
  refine ⟨⟨U.Φ n, U.ΨSq n, fun K _ W => ?_⟩, fun K _ W => ?_⟩
  · have hU : U.map (MvPolynomial.eval₂Hom (Int.castRingHom K) ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆])
        = W := by
      ext <;> simp [U]
    rw [← WeierstrassCurve.map_Φ, ← WeierstrassCurve.map_ΨSq, hU]
    exact ⟨rfl, rfl⟩
  · refine ⟨?_, W.leadingCoeff_Φ _, fun h => ?_⟩
    · rw [W.natDegree_Φ]; simp
    · have h' : ((n : ℤ) : K) ≠ 0 := by simpa using h
      refine ⟨?_, ?_⟩
      · rw [W.natDegree_ΨSq h']; simp
      · rw [W.leadingCoeff_ΨSq h']; simp
