import OMAStatements.S_mo_416045
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416045.main) := by
  intro h
  let H := lp (fun _ : ℕ => ℂ) 2
  obtain ⟨U, -⟩ := h ℂ H (lp (fun _ : Set H => ℂ) 2) (StarAlgHom.ofId ℂ _) (StarAlgHom.ofId ℂ _) fun c hc => by
    by_contra hn
    have := hc.smul c⁻¹
    simp [Algebra.algebraMap_eq_smul_one, smul_smul, hn] at this
    have := this.finiteDimensional (𝕜 := ℂ)
    exact @not_finite ℕ _ (HilbertBasis.ofRepr (.refl ℂ H)).orthonormal.linearIndependent.finite
  exact Function.cantor_injective (fun s => (U 0).symm (WithLp.toLp 2 (0, lp.single 2 s 1))) fun s t e => by
    by_contra hn
    simpa [lp.single_apply, hn, Ne.symm hn] using congrArg (fun z => (WithLp.ofLp z).2 s) ((U 0).symm.injective e)
