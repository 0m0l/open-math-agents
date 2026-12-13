import OMAStatements.S_mo_153567

/-!
# Curvature and torsion cannot fill an open patch

Source: https://mathoverflow.net/questions/153567

The one-dimensional Sard theorem makes almost all nonzero curvature
values regular. Every parameter realizing a regular value is isolated
in that fiber, so the fiber is countable. Even with an arbitrary second
coordinate, almost every vertical line has countable intersection
with the plot. This rules out every open patch.

For either parametrization the space curve is nonconstant and
1-Lipschitz. Projecting onto distance from a fixed point proves the
matching lower bound on dimension. For the C⁴ assertion, the plot is
locally Lipschitz on the set of positive curvature, and the zero
curvature set contributes at most a singleton under our convention.
-/

namespace OMA.S_mo_153567

open Set Filter MeasureTheory
open scoped Topology

private lemma critical_null {f : ℝ → ℝ}
    (hf : ∀ t, f t ≠ 0 → DifferentiableAt ℝ f t) :
    volume (f '' {t | f t ≠ 0 ∧ deriv f t = 0}) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun _ => (0 : ℝ →L[ℝ] ℝ))
  · intro t ht
    have hd := (hf t ht.1).hasDerivAt
    rw [ht.2] at hd
    simpa using hd.hasFDerivAt.hasFDerivWithinAt
  · intro t _
    simp

private lemma countable_fibers {f : ℝ → ℝ}
    (hf : ∀ t, f t ≠ 0 → DifferentiableAt ℝ f t) :
    ∀ᵐ a : ℝ, {t | f t = a}.Countable := by
  have hcrit : ∀ᵐ a : ℝ, a ∉ f '' {t | f t ≠ 0 ∧ deriv f t = 0} := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using critical_null hf
  have hne : ∀ᵐ a : ℝ, a ≠ 0 := by simp [ae_iff]
  filter_upwards [hcrit,hne] with a ha h₀
  refine (isLindelof_iff_lindelofSpace.mpr (by infer_instance)).countable_of_isDiscrete ?_
  rw [isDiscrete_iff_nhdsNE]
  intro t ht
  change f t = a at ht
  have hnt : f t ≠ 0 := ht ▸ h₀
  have hdt : deriv f t ≠ 0 := fun h => ha ⟨t, ⟨hnt,h⟩, ht⟩
  rw [inf_principal_eq_bot]
  exact (hf t hnt).hasDerivAt.eventually_ne (c := a) hdt

private lemma point_cont {x y : ℝ → ℝ} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => point (x t) (y t)) := by
  change Continuous (WithLp.toLp 2 ∘ fun t => ![x t, y t])
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact hx
  · exact hy

/-- Almost all vertical sections are countable, even if g is arbitrary. -/
private lemma no_open_patch {f : ℝ → ℝ}
    (hf : ∀ t, f t ≠ 0 → DifferentiableAt ℝ f t) (g : ℝ → ℝ) :
    interior (range (fun t => point (f t) (g t))) = ∅ := by
  let U := interior (range (fun t => point (f t) (g t)))
  have ho : IsOpen U := isOpen_interior
  apply eq_empty_of_forall_notMem
  intro z hz
  have heq : point (z 0) (z 1) = z := by
    ext i
    fin_cases i <;> rfl
  let S := {x | point x (z 1) ∈ U}
  have hS : IsOpen S := ho.preimage (point_cont continuous_id continuous_const)
  have hsp : 0 < volume S := hS.measure_pos volume ⟨z 0, heq.symm ▸ hz⟩
  have hbad : ∀ᵐ x : ℝ, x ∉ S := by
    filter_upwards [countable_fibers hf] with x hx
    intro hxS
    let T := {y | point x y ∈ U}
    have hT : IsOpen T := ho.preimage (point_cont continuous_const continuous_id)
    have htp : 0 < volume T := hT.measure_pos volume ⟨z 1,hxS⟩
    have hsub : T ⊆ g '' {t | f t = x} := by
      intro y hy
      obtain ⟨t,ht⟩ := interior_subset (show point x y ∈ U from hy)
      exact ⟨t, congrArg (fun v : Plane => v 0) ht, congrArg (fun v : Plane => v 1) ht⟩
    exact htp.ne' ((hx.image g).mono hsub |>.measure_zero volume)
  exact hsp.ne' (by simpa [ae_iff] using hbad)

private lemma dimension_one {E : Type} [MetricSpace E] {f : ℝ → E}
    (hf : LipschitzWith 1 f) (hn : ∃ t, f t ≠ f 0) : dimH (range f) = 1 := by
  refine (hf.dimH_range_le.trans_eq Real.dimH_univ).antisymm ?_
  obtain ⟨t,ht⟩ := hn
  let g (z : E) := dist z (f 0)
  have hg : LipschitzWith 1 g := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    simpa [g, Real.dist_eq] using abs_dist_sub_le u v (f 0)
  have hr : 0 < g (f t) := dist_pos.mpr ht
  have hsub : Ioo 0 (g (f t)) ⊆ g '' range f := by
    have h := intermediate_value_univ 0 t (hg.continuous.comp hf.continuous)
    rw [range_comp, Function.comp_apply, Function.comp_apply] at h
    simpa [g] using (Ioo_subset_Icc_self.trans h)
  have hdim : dimH (Ioo 0 (g (f t))) = 1 := by
    have hi : (interior (Ioo 0 (g (f t)))).Nonempty := by
      rw [isOpen_Ioo.interior_eq]
      exact nonempty_Ioo.mpr hr
    simpa using Real.dimH_of_nonempty_interior hi
  exact hdim.symm.trans_le ((dimH_mono hsub).trans (hg.dimH_image_le _))

private lemma unit_dimension {γ : ℝ → Space} (h : UnitSpeed γ) :
    dimH (range γ) = 1 := by
  apply dimension_one (lipschitzWith_of_nnnorm_deriv_le h.1 ?_)
  · by_contra! he
    have hd : HasDerivAt γ 0 0 := by
      have eq : γ = (fun _ => γ 0) := funext he
      rw [eq]
      exact hasDerivAt_const _ _
    have hno := h.2 0
    rw [hd.deriv, norm_zero] at hno
    exact zero_ne_one hno
  · intro t
    change ‖deriv γ t‖₊ ≤ 1
    exact_mod_cast (h.2 t).le

private lemma by_length_dimension {E : Type} [MetricSpace E] {f : ℝ → E}
    (h : ByLength f) : dimH (range f) = 1 := by
  have hb (s t : ℝ) (hst : s ≤ t) : edist (f s) (f t) ≤ edist s t := by
    have H := eVariationOn.edist_le f (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
    rw [h _ _ hst] at H
    rwa [edist_dist s t, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  apply dimension_one
  · intro s t
    simp only [ENNReal.coe_one, one_mul]
    rcases le_total s t with h₀ | h₀
    · exact hb s t h₀
    · rw [edist_comm, edist_comm s t]
      exact hb t s h₀
  · by_contra! hn
    have hs : (f '' Icc (0:ℝ) 1).Subsingleton := by
      rintro _ ⟨s, -, rfl⟩ _ ⟨t, -, rfl⟩
      exact (hn s).trans (hn t).symm
    have he := eVariationOn.constant_on hs
    rw [h _ _ zero_le_one] at he
    norm_num at he

private lemma plane_interior {S : Set Plane} (h : dimH S = 1) : interior S = ∅ := by
  by_contra hn
  have hdim := Real.dimH_of_nonempty_interior (Set.nonempty_iff_ne_empty.mpr hn)
  rw [h,finrank_euclideanSpace_fin] at hdim
  norm_num at hdim

private lemma plot_regular {n : WithTop ℕ∞} (γ : ℝ → Space) (s : ℝ)
    (h₁ : ContDiff ℝ n (deriv γ))
    (h₂ : ContDiff ℝ n (deriv (deriv γ)))
    (h₃ : ContDiff ℝ n (deriv (deriv (deriv γ))))
    (hk : curvature γ s ≠ 0) :
    ContDiffAt ℝ n (curvature γ) s ∧ ContDiffAt ℝ n (torsion γ) s := by
  have hu := contDiff_euclidean.mp h₁
  have hv := contDiff_euclidean.mp h₂
  have hw := contDiff_euclidean.mp h₃
  have ht : ContDiff ℝ n (fun t => triple (deriv γ t) (deriv (deriv γ) t)
      (deriv (deriv (deriv γ)) t)) := by
    exact (((hu 0).mul (((hv 1).mul (hw 2)).sub ((hv 2).mul (hw 1)))).add
      ((hu 1).mul (((hv 2).mul (hw 0)).sub ((hv 0).mul (hw 2))))).add
      ((hu 2).mul (((hv 0).mul (hw 1)).sub ((hv 1).mul (hw 0))))
  exact ⟨h₂.contDiffAt.norm ℝ (norm_ne_zero_iff.mp hk),
    ht.contDiffAt.div (h₂.norm_sq ℝ).contDiffAt (pow_ne_zero 2 hk)⟩

private lemma torsion_continuous {γ : ℝ → Space} (h : ContDiff ℝ 3 γ)
    (s : ℝ) (hs : 0 < curvature γ s) : ContinuousAt (torsion γ) s := by
  apply (plot_regular (n := 0) γ s _ _ _ hs.ne').2.continuousAt
  · exact ContDiff.iterate_deriv' 0 1 (h.of_le (by norm_num))
  · exact ContDiff.iterate_deriv' 0 2 (h.of_le (by norm_num))
  · exact ContDiff.iterate_deriv' 0 3 (h.of_le (by norm_num))

private lemma plot_dimension {γ : ℝ → Space} (h : ContDiff ℝ 4 γ) :
    dimH (range (plot γ)) ≤ 1 := by
  let S := {s | curvature γ s ≠ 0}
  have hreg (s : ℝ) (hs : s ∈ S) : ContDiffAt ℝ 1 (plot γ) s := by
    have r := plot_regular (n := 1) γ s
      (ContDiff.iterate_deriv' 1 1 (h.of_le (by norm_num)))
      (ContDiff.iterate_deriv' 1 2 (h.of_le (by norm_num)))
      (ContDiff.iterate_deriv' 1 3 (h.of_le (by norm_num))) hs
    rw [contDiffAt_euclidean]
    intro i
    fin_cases i
    · exact r.1
    · exact r.2
  have him : dimH (plot γ '' S) ≤ dimH S := by
    apply dimH_image_le_of_locally_lipschitzOn
    intro s hs
    obtain ⟨C,t,ht,hl⟩ := (hreg s hs).exists_lipschitzOnWith
    exact ⟨C,t,mem_nhdsWithin_of_mem_nhds ht,hl⟩
  have hsub : range (plot γ) ⊆ plot γ '' S ∪ {point 0 0} := by
    rintro _ ⟨s,rfl⟩
    by_cases hs : curvature γ s = 0
    · right
      simp [plot,torsion,hs]
    · exact Or.inl ⟨s,hs,rfl⟩
  refine (dimH_mono hsub).trans ?_
  rw [dimH_union,dimH_singleton]
  exact max_le (him.trans ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ)) zero_le_one

private lemma result :
    (∀ γ : ℝ → Space, UnitSpeed γ → dimH (range γ) = 1 ∧
      (Differentiable ℝ (deriv γ) → Differentiable ℝ (deriv (deriv γ)) →
        (∀ s, 0 < curvature γ s → DifferentiableAt ℝ (curvature γ) s) ∧
          interior (range (plot γ)) = ∅) ∧
      (ContDiff ℝ 3 γ → ∀ s, 0 < curvature γ s → ContinuousAt (torsion γ) s) ∧
      (ContDiff ℝ 4 γ → dimH (range (plot γ)) ≤ 1)) ∧
    (∀ (γ : ℝ → Space) (p : ℝ → Plane), ByLength γ → ByLength p →
      dimH (range γ) = 1 ∧ dimH (range p) = 1 ∧ interior (range p) = ∅) := by
  constructor
  · intro γ h
    refine ⟨unit_dimension h, ?_, torsion_continuous, plot_dimension⟩
    intro _ h₃
    have hd (s : ℝ) (hs : curvature γ s ≠ 0) : DifferentiableAt ℝ (curvature γ) s :=
      (h₃ s).norm ℝ (norm_ne_zero_iff.mp hs)
    exact ⟨fun s hs => hd s hs.ne', no_open_patch hd (torsion γ)⟩
  · intro γ p hγ hp
    have hp' := by_length_dimension hp
    exact ⟨by_length_dimension hγ, hp', plane_interior hp'⟩

end OMA.S_mo_153567

theorem OMA.solution : type_of% @OMA.S_mo_153567.main :=
  OMA.S_mo_153567.result
