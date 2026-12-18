import OMAStatements.S_mo_21751
import Mathlib

open TensorProduct

private noncomputable def ev (f : ℂ →ₐ[ℝ] ℂ) : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ :=
  Algebra.TensorProduct.lift (AlgHom.id ℝ ℂ) f (fun _ _ => Commute.all _ _)

private noncomputable def pt (f : ℂ →ₐ[ℝ] ℂ) : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) :=
  ⟨RingHom.ker (ev f).toRingHom, RingHom.ker_isPrime _⟩

theorem OMA.solution : type_of% @OMA.S_mo_21751.main := by
  intro h
  have e : pt (AlgHom.id ℝ ℂ) = pt Complex.conjAe.toAlgHom := h (Subsingleton.elim _ _)
  let x : ℂ ⊗[ℝ] ℂ := Complex.I ⊗ₜ[ℝ] 1 - 1 ⊗ₜ[ℝ] Complex.I
  have hx : x ∈ (pt (AlgHom.id ℝ ℂ)).asIdeal := by
    change ev _ x = 0
    simp [ev, x]
  rw [e] at hx
  change ev Complex.conjAe.toAlgHom x = 0 at hx
  simp [ev, x] at hx
