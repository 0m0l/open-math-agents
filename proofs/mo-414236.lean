import OMAStatements.S_mo_414236
import Mathlib

-- Problem: mo-414236
-- Upstream: https://mathoverflow.net/questions/414236
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux414236

theorem const_of_no_zero (n : ℕ) (p : MvPolynomial (Fin n) ℂ)
    (hp : ∀ z, MvPolynomial.eval z p ≠ 0) : ∃ c : ℂ, p = MvPolynomial.C c := by
  have h0 : MvPolynomial.zeroLocus ℂ (Ideal.span {p}) = ∅ := by
    ext x
    simp only [MvPolynomial.mem_zeroLocus_iff, Set.mem_empty_iff_false, iff_false]
    intro h
    have := h p (Ideal.subset_span rfl)
    rw [MvPolynomial.aeval_eq_eval] at this
    exact hp x this
  have h1 := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) (Ideal.span {p})
  rw [h0, MvPolynomial.vanishingIdeal_empty] at h1
  have h2 : Ideal.span {p} = ⊤ := Ideal.radical_eq_top.mp h1.symm
  rw [Ideal.span_singleton_eq_top] at h2
  obtain ⟨r, -, hr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp h2
  exact ⟨r, hr⟩

theorem sep (n : ℕ) (a : Fin n → ℂ) (S : Set (Fin n → ℂ)) (hS : S.Finite) (ha : a ∉ S) :
    ∃ h : (Fin n → ℂ) → ℂ, Differentiable ℂ h ∧ h a ≠ 0 ∧ ∀ s ∈ S, h s = 0 := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨fun _ => 1, differentiable_const _, one_ne_zero, by simp⟩
  | @insert b T hb hT ih =>
    have hab : a ≠ b := fun h => ha (h ▸ Set.mem_insert _ _)
    obtain ⟨h, hd, h1, h2⟩ := ih (fun h => ha (Set.mem_insert_of_mem _ h))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    refine ⟨fun z => h z * (z i - b i), ?_, ?_, ?_⟩
    · exact hd.mul ((differentiable_apply i).sub (differentiable_const _))
    · exact mul_ne_zero h1 (sub_ne_zero.mpr hi)
    · intro s hs
      rcases hs with rfl | hs
      · simp
      · simp [h2 s hs]

theorem interp (n : ℕ) (S : Set (Fin n → ℂ)) (hS : S.Finite) (v : (Fin n → ℂ) → ℂ) :
    ∃ g : (Fin n → ℂ) → ℂ, Differentiable ℂ g ∧ ∀ s ∈ S, g s = v s := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨fun _ => 0, differentiable_const _, by simp⟩
  | @insert a T ha hT ih =>
    obtain ⟨g, hg, hgv⟩ := ih
    obtain ⟨h, hd, h1, h2⟩ := sep n a T hT ha
    refine ⟨fun z => g z + (v a - g a) / h a * h z, ?_, ?_⟩
    · exact hg.add ((differentiable_const _).mul hd)
    · intro s hs
      rcases hs with rfl | hs
      · field_simp
        ring
      · simp [h2 s hs, hgv s hs]

end OMA.Aux414236

theorem OMA.solution : type_of% @OMA.S_mo_414236.main := by
  intro n S f hf
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨p, hp, hpf⟩
    obtain ⟨c, rfl⟩ := OMA.Aux414236.const_of_no_zero n p hp
    exact ⟨c, fun z hz => by rw [← hpf z hz]; simp⟩
  · rintro ⟨c, hc⟩
    by_cases h : c = 0
    · refine ⟨1, fun z => by simp, fun z hz => ?_⟩
      exact absurd ((hc z hz).trans h) (hf z hz)
    · exact ⟨MvPolynomial.C c, fun z => by simpa using h, fun z hz => by simp [hc z hz]⟩
  · intro hS
    obtain ⟨g, hg, hgv⟩ := OMA.Aux414236.interp n S hS (fun z => Complex.log (f z))
    refine ⟨fun z => Complex.exp (g z), hg.cexp.continuous, hg.cexp, fun z => Complex.exp_ne_zero _, ?_⟩
    intro z hz
    simp only [hgv z hz]
    exact Complex.exp_log (hf z hz)
