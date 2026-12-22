import OMAStatements.S_arxiv_2011_11206
import Mathlib

open Filter Set OMA.S_arxiv_2011_11206 in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_11206.main := by
  intro f p d hf hp1 hp2 hhom
  -- criticality is invariant under the weighted dilations
  have hcrit_dil : ∀ s : ℝ, 0 < s → ∀ z, Critical f z → Critical f (dilate p s z) := by
    intro s hs z hz hsurj
    apply hz
    let L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
      (s ^ p.1 • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (s ^ p.2 • ContinuousLinearMap.snd ℝ ℂ ℂ)
    have hL : ∀ w, L w = dilate p s w := by intro w; simp [L, dilate]
    have hfun : (f ∘ L) = fun w => (s ^ d) • f w := by
      funext w; simp only [Function.comp_apply, hL]; exact hhom s hs w
    have h1 : HasFDerivAt (f ∘ L) ((fderiv ℝ f (L z)).comp L) z :=
      (hf (L z)).hasFDerivAt.comp z L.hasFDerivAt
    have h2 : HasFDerivAt (f ∘ L) ((s ^ d) • fderiv ℝ f z) z := by
      rw [hfun]; exact (hf z).hasFDerivAt.const_smul (s ^ d)
    have heq := h1.unique h2
    intro w
    rw [← hL z] at hsurj
    obtain ⟨v, hv⟩ := hsurj ((s ^ d) • w)
    have hsd : (s ^ d) ≠ 0 := pow_ne_zero _ hs.ne'
    refine ⟨dilate p s⁻¹ v, ?_⟩
    have hLv : L (dilate p s⁻¹ v) = v := by
      rw [hL]; simp only [dilate, smul_smul, ← mul_pow, mul_inv_cancel₀ hs.ne', one_pow, one_smul]
    have := congrArg (fun T => T (dilate p s⁻¹ v)) heq
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, hLv, hv,
      ContinuousLinearMap.coe_smul', Pi.smul_apply] at this
    have := congrArg (fun u => (s ^ d)⁻¹ • u) this
    simp only [smul_smul, inv_mul_cancel₀ hsd, one_smul] at this
    exact this.symm
  constructor
  · intro hG q hq1 hq2 γ a b hγ hγ0 hcrit ha hb
    by_contra hab
    push Not at hab
    have e1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (t ^ q.1)⁻¹ • (γ t).1 ≠ 0 := ha.eventually_ne hab.1
    have e2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (t ^ q.2)⁻¹ • (γ t).2 ≠ 0 := hb.eventually_ne hab.2
    have epos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t0, hc, h1, h2, -⟩ := (hcrit.and (e1.and (e2.and epos))).exists
    have c1 : (γ t0).1 ≠ 0 := fun h => h1 (by rw [h, smul_zero])
    have c2 : (γ t0).2 ≠ 0 := fun h => h2 (by rw [h, smul_zero])
    have key := hG (fun s => dilate p s (γ t0)) (γ t0).1 (γ t0).2 ?_ ?_ ?_ ?_ ?_
    · rcases key with h | h
      · exact c1 h
      · exact c2 h
    · simp only [dilate]
      fun_prop
    · simp [dilate, zero_pow hp1.ne', zero_pow hp2.ne']
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact hcrit_dil s hs _ hc
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      simp [dilate]
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne')),
        one_mul]
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      simp [dilate]
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne')),
        one_mul]
  · intro h
    exact h p hp1 hp2
