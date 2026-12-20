import OMAStatements.S_mo_314779
import Mathlib
open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_314779.main := by
  intro G V _ _ _
  let c (s : Set V) : MvPolynomial V ℂ →ₐ[ℂ] MvPolynomial V ℂ := aeval (s.indicator X)
  let p (s : Set V) : PrimeSpectrum (MvPolynomial V ℂ) := ⟨RingHom.ker (c s), RingHom.ker_isPrime _⟩
  have H s t : s ⊆ t ↔ p s ∈ closure {p t} := by
    rw [PrimeSpectrum.closure_singleton]
    refine ⟨fun h f hf => ?_, fun h i hi => by_contra fun ht => ?_⟩
    · have e : (c s).comp (c t) = c s := algHom_ext fun i => by
        by_cases hi : i ∈ s
        · simp [c, hi, h hi]
        by_cases ht : i ∈ t <;> simp [c, hi, ht]
      change c s f = 0
      rw [← e, AlgHom.comp_apply, show c t f = 0 from hf, map_zero]
    · have := h (show X i ∈ RingHom.ker (c t) by simp [c, ht])
      simp [c, hi, p] at this
  exact ⟨_, _, inferInstance, fun s => p s.1, fun s t (h : p s.1 = p t.1) => Subtype.ext (((H _ _).2 (h ▸ subset_closure rfl)).antisymm ((H _ _).2 (h ▸ subset_closure rfl))), fun s t => H _ _⟩
