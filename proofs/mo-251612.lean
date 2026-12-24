import OMAStatements.S_mo_251612

open OMA.S_mo_251612
open Set Filter Function Metric
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_251612.main := by
  intro f hf hi y
  by_contra! hy
  let F : ℂ → ℂ := fun z => f z - y
  have hF : Differentiable ℂ F := hf.sub_const y
  have hFn : ∀ z, F z ≠ 0 := fun z => sub_ne_zero.mpr (hy z)
  have hFi : Injective F := by
    intro a b hab
    change f a - y = f b - y at hab
    exact hi (sub_left_inj.mp hab)
  letI : ContractibleSpace (Set.univ : Set ℂ) :=
    (convex_univ : Convex ℝ (Set.univ : Set ℂ)).contractibleSpace Set.univ_nonempty
  obtain ⟨g, hg, hsq⟩ := Complex.exists_continuousOn_pow_eq
    (show SimplyConnectedSpace (Set.univ : Set ℂ) from inferInstance)
    isOpen_univ hF.continuous.continuousOn
    (show (0 : ℂ) ∉ F '' Set.univ from by
      rintro ⟨z, _, hz⟩
      exact hFn z hz)
    (n := 2) (by decide)
  have hgc : Continuous g := continuousOn_univ.mp hg
  have hgn (z : ℂ) : g z ≠ 0 := by
    intro hz
    exact hFn z (by rw [← hsq, hz]; simp)
  have hgi : Injective g := by
    intro a b hab
    apply hFi
    rw [← hsq a, ← hsq b, hab]
  have hgd : Differentiable ℂ g := by
    intro z
    have hcomp : (fun w : ℂ => w ^ 2) ∘ g =ᶠ[𝓝 z] F :=
      Filter.Eventually.of_forall hsq
    have hh := HasDerivAt.of_comp_left (hgc.continuousAt (x := z))
      (hasDerivAt_pow 2 (g z)) (hF z).hasDerivAt
      (by simp [hgn z]) hcomp
    exact hh.differentiableAt
  have hgo : IsOpenMap g := by
    rcases (hgd.differentiableOn.analyticOnNhd isOpen_univ).is_constant_or_isOpenMap with ⟨c, hc⟩ | ho
    · exact False.elim (zero_ne_one (hgi ((hc 0).trans (hc 1).symm)))
    · exact ho
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (hgo Set.univ isOpen_univ)
    (g 0) (mem_image_of_mem g (mem_univ 0))
  have hneg (z w : ℂ) : g w ≠ -g z := by
    intro he
    have hzw : w = z := hFi (by rw [← hsq w, ← hsq z, he, neg_sq])
    subst w
    have hz : g z = 0 := by linear_combination (1 / 2 : ℂ) * he
    exact hgn z hz
  have hdist (z : ℂ) : r ≤ ‖g z + g 0‖ := by
    by_contra! hz
    have hm : -g z ∈ ball (g 0) r := by
      rw [mem_ball, dist_eq_norm, show -g z - g 0 = -(g z + g 0) by ring, norm_neg]
      exact hz
    obtain ⟨w, _, hw⟩ := hsub hm
    exact hneg z w hw
  let H : ℂ → ℂ := fun z => (g z + g 0)⁻¹
  have hHd : Differentiable ℂ H := (hgd.add_const (g 0)).inv (fun z => by
    intro hz
    have hh := hdist z
    rw [hz, norm_zero] at hh
    exact (not_le_of_gt hr) hh)
  have hHb : Bornology.IsBounded (range H) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨r⁻¹, ?_⟩
    rintro _ ⟨z, rfl⟩
    change ‖(g z + g 0)⁻¹‖ ≤ r⁻¹
    rw [norm_inv]
    exact inv_anti₀ hr (hdist z)
  have heq := hHd.apply_eq_apply_of_bounded hHb 0 1
  have heq' : g 0 + g 0 = g 1 + g 0 := inv_injective heq
  exact zero_ne_one (hgi (add_right_cancel heq'))
