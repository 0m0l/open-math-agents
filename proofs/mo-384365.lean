import OMAStatements.S_mo_384365
import Mathlib

-- Problem: mo-384365
-- Upstream: https://mathoverflow.net/questions/384365
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_384365
open OMA.S_mo_384365

lemma vanish (x : ℝ) (a b : ℤ) (ha : x = a) (hb : x * Real.sqrt 2 = b) : x = 0 := by
  subst x
  by_contra hn
  exact irrational_sqrt_two.ne_rational b a ((eq_div_iff hn).2 (by rw [mul_comm, hb]))

lemma diagonal : ∀ H ∈ NS, H 0 1 = 0 ∧ H 1 0 = 0 := by
  intro H h
  have p : (0 : ℂ) ∈ Λ₁ := ⟨0, 0, by simp⟩
  have q : (1 : ℂ) ∈ Λ₁ := ⟨1, 0, by simp⟩
  have r : Complex.I ∈ Λ₁ := ⟨0, 1, by simp⟩
  have u : (0 : ℂ) ∈ Λ₂ := ⟨0, 0, by simp⟩
  have v : (1 : ℂ) ∈ Λ₂ := ⟨1, 0, by simp⟩
  have w : (Real.sqrt 2 : ℂ) * Complex.I ∈ Λ₂ := ⟨0, 1, by simp⟩
  obtain ⟨a, ha⟩ := h _ _ q p _ _ u v
  obtain ⟨b, hb⟩ := h _ _ r p _ _ u v
  obtain ⟨c, hc⟩ := h _ _ q p _ _ u w
  obtain ⟨d, hd⟩ := h _ _ r p _ _ u w
  obtain ⟨e, he⟩ := h _ _ p q _ _ v u
  obtain ⟨f, hf⟩ := h _ _ p r _ _ v u
  obtain ⟨g, hg⟩ := h _ _ p q _ _ w u
  obtain ⟨k, hk⟩ := h _ _ p r _ _ w u
  simp [Complex.mul_im, Complex.mul_re] at ha hb hc hd he hf hg hk
  constructor
  · apply Complex.ext
    · exact vanish _ b (-c) hb (by push_cast; linarith)
    · exact vanish _ a d ha (by linarith)
  · apply Complex.ext
    · exact vanish _ (-f) g (by push_cast; linarith) (by linarith)
    · exact vanish _ e k he (by linarith)

end OMA.Aux_mo_384365

open OMA.S_mo_384365 OMA.Aux_mo_384365

theorem OMA.solution : type_of% @OMA.S_mo_384365.main := by
  refine ⟨?_, diagonal, ?_⟩
  · intro α h
    obtain ⟨a, b, hab⟩ := h 1 ⟨1, 0, by simp⟩
    obtain ⟨c, d, hcd⟩ := h Complex.I ⟨0, 1, by simp⟩
    have hr := congrArg Complex.re hab
    have hi := congrArg Complex.im hab
    have hs := congrArg Complex.re hcd
    have ht := congrArg Complex.im hcd
    simp [Complex.mul_re, Complex.mul_im] at hr hi hs ht
    have hd := vanish _ d a rfl (ht.symm.trans hr)
    have hb := vanish _ b (-c) rfl (by push_cast; linarith)
    apply Complex.ext
    · simp [ht, hd]
    · simp [hi, hb]
  · intro h
    have hz : dz1_wedge_dz2bar 0 1 = 0 := by
      generalize dz1_wedge_dz2bar = M at h ⊢
      induction h using Submodule.span_induction with
      | mem H hH => exact (diagonal H hH).1
      | zero => rfl
      | add A B _ _ ha hb => simp [ha, hb]
      | smul a A _ ha => simp [ha]
    simp [dz1_wedge_dz2bar] at hz
