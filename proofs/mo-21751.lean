import OMAStatements.S_mo_21751
import Mathlib

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_21751.main := by
  intro hinj
  let f1 : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ := Algebra.TensorProduct.lmul' ℝ
  let f2 : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ :=
    Algebra.TensorProduct.productMap (AlgHom.id ℝ ℂ) Complex.conjAe.toAlgHom
  let P1 : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := ⟨RingHom.ker f1.toRingHom, RingHom.ker_isPrime _⟩
  let P2 : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := ⟨RingHom.ker f2.toRingHom, RingHom.ker_isPrime _⟩
  have hne : P1 ≠ P2 := by
    intro h
    have hx : (Complex.I ⊗ₜ[ℝ] (1:ℂ) - (1:ℂ) ⊗ₜ[ℝ] Complex.I) ∈ P1.asIdeal := by
      simp [P1, f1, RingHom.mem_ker]
    rw [h] at hx
    simp [P2, f2, RingHom.mem_ker] at hx
  exact hne (hinj (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))
