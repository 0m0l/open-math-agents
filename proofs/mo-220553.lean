import OMAStatements.S_mo_220553
open OMA.S_mo_220553

namespace OMA.P_mo_220553
open Set Filter
open scoped Manifold ContDiff Topology

theorem hessian_zero {F : ℝ → ℝ} (a : ℝ)
    (h : ∀ t : ℝ, 0 < 1 + t → F t = (1 + t) * a) :
    deriv (deriv F) 0 = 0 := by
  have h1 : F =ᶠ[𝓝 0] fun t => (1 + t) * a := by
    have : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1 + t := by
      have hc : Continuous fun t : ℝ => 1 + t := by fun_prop
      exact hc.continuousAt.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [this] with t ht using h t ht
  have h2 : deriv F =ᶠ[𝓝 0] fun _ => a := by
    have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), F =ᶠ[𝓝 t] fun t => (1 + t) * a := h1.eventuallyEq_nhds
    filter_upwards [h3] with t ht
    rw [ht.deriv_eq]
    have := ((hasDerivAt_id t).const_add 1).mul_const a
    simp only [id, one_mul] at this
    exact this.deriv
  rw [h2.deriv_eq]
  simp

end OMA.P_mo_220553

/-- For nontrivial fibers, homogeneity makes the fiber second derivative along v + t v vanish, contradicting the Hessian hypothesis; for zero-dimensional models the space is discrete and singletons are geodesically convex. -/
theorem OMA.solution : type_of% @OMA.S_mo_220553.main := by
  intro E _ _ M _ _ _ _ _ _ F hF p
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hF0 : ∀ z, F z = 0 := by
      rintro ⟨x, v⟩
      have hv : (2 : ℝ) • v = v := @Subsingleton.elim E hE _ _
      have := hF.homogeneous x v 2 (by norm_num)
      rw [hv] at this
      linarith
    have hopen : IsOpen ({p} : Set M) := by
      have hs : (chartAt E p).source = {p} := by
        ext x
        simp only [Set.mem_singleton_iff]
        constructor
        · intro hx
          exact (chartAt E p).injOn hx (mem_chart_source E p) (@Subsingleton.elim E hE _ _)
        · rintro rfl; exact mem_chart_source E x
      rw [← hs]; exact (chartAt E p).open_source
    refine ⟨fun _ => {p}, fun _ => ⟨hopen, rfl, ?_⟩, fun V hV => ⟨0, ?_⟩⟩
    · intro x hx y hy
      rw [Set.mem_singleton_iff] at hx hy
      subst hx; subst hy
      refine ⟨Path.refl _, ⟨?_, fun t => by simp⟩, ?_⟩
      · have hg := Path.refl_extend (X := M) (a := y)
        refine ⟨?_, ⟨0, fun t _ => by simp [speed, hF0]⟩, ?_⟩
        · rw [hg]; exact contMDiffOn_const
        · intro t _
          refine ⟨1, one_pos, fun a _ b _ _ η _ _ _ => ?_⟩
          simp [length, speed, hF0]
      · rintro γ ⟨_, hγ⟩
        ext t
        exact hγ t
    · simpa using mem_of_mem_nhds hV
  · exfalso
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hpos := hF.positive_hessian p v v hv hv
    refine absurd hpos (not_lt.mpr (le_of_eq (OMA.P_mo_220553.hessian_zero (F ⟨p, v⟩) ?_)))
    intro t ht
    have h := hF.homogeneous p v (1 + t) ht
    convert h using 3
    exact (by rw [add_smul, one_smul] : (v + t • v : E) = (1 + t) • v)
