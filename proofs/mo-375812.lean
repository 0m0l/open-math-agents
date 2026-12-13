import OMAStatements.S_mo_375812
import Mathlib

open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_375812.main := by
  set g : ℂ → ℂ := fun z => (z.re : ℂ) + ((2 * Real.arctan z.im : ℝ) : ℂ) * I with hg
  have gre : ∀ z, (g z).re = z.re := by
    intro z; simp only [hg, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  have gim : ∀ z, (g z).im = 2 * Real.arctan z.im := by
    intro z; simp only [hg, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
  have gim1 : ∀ z, -Real.pi < (g z).im := by
    intro z; rw [gim]; linarith [Real.neg_pi_div_two_lt_arctan z.im]
  have gim2 : ∀ z, (g z).im < Real.pi := by
    intro z; rw [gim]; linarith [Real.arctan_lt_pi_div_two z.im]
  have hlog : ∀ z, log (exp (g z)) = g z := fun z => log_exp (gim1 z) (gim2 z).le
  have hrange : Set.range (fun z => exp (g z)) = slitPlane := by
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      rw [mem_slitPlane_iff_arg]
      refine ⟨?_, exp_ne_zero _⟩
      rw [← log_im, hlog]
      exact (gim2 z).ne
    · intro hw
      have h1 := mem_slitPlane_iff_arg.mp hw
      have ha1 : -Real.pi < arg w := neg_pi_lt_arg w
      have ha2 : arg w < Real.pi := lt_of_le_of_ne (arg_le_pi w) h1.1
      refine ⟨⟨Real.log ‖w‖, Real.tan (arg w / 2)⟩, ?_⟩
      have : g ⟨Real.log ‖w‖, Real.tan (arg w / 2)⟩ = log w := by
        apply Complex.ext
        · rw [gre, log_re]
        · rw [gim, log_im]
          simp only
          rw [Real.arctan_tan (by linarith) (by linarith)]
          ring
      simp only
      rw [this, exp_log h1.2]
  have hcont : Continuous (fun z => exp (g z)) := by
    simp only [hg]; fun_prop
  have hinj : Function.Injective (fun z => exp (g z)) := by
    intro a b hab
    have h : g a = g b := by
      have := congrArg log hab
      simp only at this
      rwa [hlog, hlog] at this
    have hr : a.re = b.re := by rw [← gre a, ← gre b, h]
    have hi : Real.arctan a.im = Real.arctan b.im := by
      have := congrArg Complex.im h
      rw [gim, gim] at this
      linarith
    exact Complex.ext hr (Real.arctan_injective hi)
  refine ⟨fun z => exp (g z), hcont, hinj, ?_, hrange, ?_⟩
  · rw [DenseRange, hrange]
    intro z
    by_cases hz : z ∈ slitPlane
    · exact subset_closure hz
    · have him : z.im = 0 := by
        by_contra h
        exact hz (mem_slitPlane_iff.mpr (Or.inr h))
      have ht : Filter.Tendsto (fun t : ℝ => z + (t : ℂ) * I) (nhdsWithin 0 (Set.Ioi 0)) (nhds z) := by
        have : Filter.Tendsto (fun t : ℝ => z + (t : ℂ) * I) (nhds 0) (nhds (z + ((0:ℝ) : ℂ) * I)) :=
          (Continuous.tendsto (by fun_prop) 0)
        simpa using this.mono_left nhdsWithin_le_nhds
      apply mem_closure_of_tendsto ht
      filter_upwards [self_mem_nhdsWithin] with t (htp : (0:ℝ) < t)
      apply mem_slitPlane_iff.mpr
      right
      simp [him, htp.ne']
  · intro hp
    have hc : IsClosed (Set.range (fun z => exp (g z))) := hp.isClosedMap.isClosed_range
    rw [hrange] at hc
    rcases isClopen_iff.mp ⟨hc, isOpen_slitPlane⟩ with h | h
    · have : (1 : ℂ) ∈ slitPlane := one_mem_slitPlane
      rw [h] at this; exact this
    · have : (0 : ℂ) ∈ slitPlane := by rw [h]; trivial
      exact slitPlane_ne_zero this rfl
