import OMAStatements.S_mo_314897
import Mathlib

namespace OMA_H_S

theorem core {O : Type} [CommRing O] (I : Ideal O) {n : ℕ} (A B : Matrix (Fin n) (Fin n) O)
    (h : A.map (Ideal.Quotient.mk I) = B.map (Ideal.Quotient.mk I)) :
    (∀ k : ℕ, A.charpoly.coeff k - B.charpoly.coeff k ∈ I) ∧
      A.trace - B.trace ∈ I ∧ A.det - B.det ∈ I := by
  refine ⟨fun k => ?_, ?_, ?_⟩
  · rw [← Ideal.Quotient.eq, ← Polynomial.coeff_map, ← Polynomial.coeff_map,
      ← Matrix.charpoly_map, ← Matrix.charpoly_map, h]
  · rw [← Ideal.Quotient.eq]
    have := congrArg Matrix.trace h
    simpa [Matrix.trace, map_sum] using this
  · rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
    exact congrArg Matrix.det h

theorem red {O : Type} [CommRing O] (I : Ideal O) {n : ℕ} (A B : Matrix (Fin n) (Fin n) O)
    (h : ∀ i j, A i j - B i j ∈ I) : A.map (Ideal.Quotient.mk I) = B.map (Ideal.Quotient.mk I) := by
  ext i j
  simpa [Ideal.Quotient.eq] using h i j

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_314897.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro O _ I n G _ ρ₁ ρ₂ h
    have r := fun g => OMA_H_S.red I _ _ (h g)
    have c := fun g => OMA_H_S.core I _ _ (r g)
    exact ⟨fun g => (c g).2.1, fun g => (c g).2.2, fun g => (c g).1, r⟩
  · intro O _ I n A B U h
    have c := OMA_H_S.core I _ _ (OMA_H_S.red I _ _ h)
    have e1 : (U.1 * A * U⁻¹.1).charpoly = A.charpoly := by
      rw [Matrix.coe_units_inv]; exact Matrix.charpoly_units_conj U A
    rw [e1, Matrix.trace_units_conj, Matrix.det_units_conj] at c
    exact c
  · intro R _ _ a b c d hs hp
    have : (a - c) * (a - d) = 0 := by linear_combination a * hs - hp
    rcases mul_eq_zero.1 this with h | h
    · have h' := sub_eq_zero.1 h
      exact Or.inl ⟨h', by linear_combination hs - h'⟩
    · have h' := sub_eq_zero.1 h
      exact Or.inr ⟨h', by linear_combination hs - h'⟩
  · intro p _ A B
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [A, B, Matrix.trace_fin_two]
    · simp [A, B, Matrix.det_fin_two]
    · simp [A, B, Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    · intro h
      have := congrFun (congrFun h 0) 1
      simp [A, B] at this
