import OMAStatements.S_mo_41084
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Ideal.Quotient.Basic

open OMA.S_mo_41084

private theorem excludeProduct {R B : Type} [CommRing R] [IsDomain R] [CommRing B]
    (x y : B) (hx : x ≠ 0) (hy : y ≠ 0) (h : x * y = 0) :
    IsEmpty (R ≃+* B) := by
  refine ⟨fun e => ?_⟩
  have he : e.symm x * e.symm y = 0 := by
    rw [← map_mul, h, map_zero]
  rcases mul_eq_zero.mp he with h₁ | h₂
  · exact hx (e.symm.injective (h₁.trans (map_zero e.symm).symm))
  · exact hy (e.symm.injective (h₂.trans (map_zero e.symm).symm))

theorem OMA.solution : type_of% @OMA.S_mo_41084.main := by
  constructor
  · intro R _ _ r S _ _ hr
    let a : Fin r := ⟨0, by omega⟩
    let b : Fin r := ⟨1, by omega⟩
    have hba : b ≠ a := by simp [a, b]
    refine excludeProduct (B := ∀ i, S i)
      (fun i => if i = a then 1 else 0)
      (fun i => if i = a then 0 else 1) ?_ ?_ ?_
    · intro h
      simpa using congrFun h a
    · intro h
      simpa [hba] using congrFun h b
    · funext i
      by_cases hi : i = a <;> simp [hi]
  · intro k _ _
    let f : NodalRing k →+* k :=
      Ideal.Quotient.lift (Ideal.span {nodalPoly k}) MvPolynomial.constantCoeff (by
        intro p hp
        obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hp
        simp [nodalPoly])
    let q (a : k) := RingHom.ker (Polynomial.evalRingHom a)
    have hq (a : k) : (q a).IsPrime := RingHom.ker_isPrime _
    refine ⟨Polynomial.C.comp f, q 0, q 1, hq 0, hq 1, ?_, ?_, ?_⟩
    · intro h
      have hx : Polynomial.X ∈ q 0 := by simp [q]
      rw [h] at hx
      simpa [q] using hx
    · ext z
      simp [Ideal.mem_comap, q]
    · refine excludeProduct (1, 0) (0, 1) ?_ ?_ ?_ <;> simp
