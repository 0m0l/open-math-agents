import OMAStatements.S_mo_281072
import Mathlib
open OMA.S_mo_281072 MvPolynomial
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281072.main) := by
  intro h
  let f : Chart ℝ 2 →ₐ[ℝ] ℝ := aeval 0
  let g : Chart ℝ 2 →ₐ[ℝ] ℂ := aeval ![Complex.I, 0]
  have hf : Function.Surjective f := fun r => ⟨C r, by simp [f]⟩
  have hm := RingHom.ker_isMaximal_of_surjective f hf
  have hn := RingHom.ker_isMaximal_of_surjective g fun z => ⟨C z.re + C z.im * X 0, by simp [g]⟩
  obtain ⟨a⟩ := h ℝ 2 le_rfl {⟨_, hm.isPrime⟩} {⟨_, hn.isPrime⟩} (by simpa using (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 hm) (by simpa using (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 hn) rfl
  have := congrArg (Ideal.Quotient.liftₐ _ f (by simp [vanishing]) ∘ a.symm) (Ideal.Quotient.eq.2 (by simp [vanishing, g] : X 0 * X 0 - (-1) ∈ vanishing {⟨_, hn.isPrime⟩}))
  simp at this
  nlinarith
