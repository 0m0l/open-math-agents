import OMAStatements.S_mo_506494

open OMA.S_mo_506494

namespace OMA.P_mo_506494

abbrev AC := AddCircle (1 : ℝ)

noncomputable def coordChar (a : ℝ) : Character :=
  ⟨{ toFun := fun x => AddCircle.toCircle ((a * x : ℝ) : AC)
     map_zero_eq_one' := by simp [AddCircle.coe_zero]
     map_add_eq_mul' := by
       intro x y
       rw [mul_add, AddCircle.coe_add, AddCircle.toCircle_add] },
   AddCircle.continuous_toCircle.comp
     ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.mul continuous_id))⟩

lemma coord_cont (a : ℝ) :
    @Continuous ℝ AC bohrTopology inferInstance (fun x => ((a * x : ℝ) : AC)) := by
  have h : @Continuous ℝ Circle bohrTopology inferInstance (coordChar a).val :=
    continuous_iff_le_induced.mpr (iInf_le _ (coordChar a))
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  have he (x : ℝ) : e.symm ((coordChar a).val x) = ((a * x : ℝ) : AC) := by
    apply e.injective
    rw [e.apply_symm_apply]
    change AddCircle.toCircle ((a * x : ℝ) : AC) =
      AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero ((a * x : ℝ) : AC)
    exact (AddCircle.homeomorphCircle_apply one_ne_zero _).symm
  have hc : @Continuous ℝ AC bohrTopology inferInstance (e.symm ∘ (coordChar a).val) :=
    @Continuous.comp ℝ Circle AC bohrTopology _ _ _ _ e.symm.continuous h
  simpa only [Function.comp_def, he] using hc

noncomputable def A (x : ℝ) : ℝ := ‖(x : AC)‖
noncomputable def B (x : ℝ) : ℝ := ‖((Real.sqrt 2 * x - 1 / 2 : ℝ) : AC)‖
noncomputable def f (x : ℝ) : ℂ := (A x / (A x + B x) : ℝ)

lemma int_zero (n : ℤ) : ((n : ℝ) : AC) = 0 := by
  apply (AddCircle.coe_eq_zero_iff _).2
  exact ⟨n, by simp [zsmul_eq_mul]⟩

lemma half_ne : ((1 / 2 : ℝ) : AC) ≠ 0 := by
  intro h
  have hn := AddCircle.norm_half_period_eq (1 : ℝ)
  change ‖((1 / 2 : ℝ) : AC)‖ = |(1 : ℝ)| / 2 at hn
  rw [h, norm_zero] at hn
  norm_num at hn

lemma denom_pos (x : ℝ) : 0 < A x + B x := by
  have ha : 0 ≤ A x := norm_nonneg _
  have hb : 0 ≤ B x := norm_nonneg _
  by_contra! h
  have h1 : (x : AC) = 0 := norm_eq_zero.mp (show A x = 0 by linarith)
  have h2 : ((Real.sqrt 2 * x - 1 / 2 : ℝ) : AC) = 0 :=
    norm_eq_zero.mp (show B x = 0 by linarith)
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).mp h1
  simp [zsmul_eq_mul] at hn
  subst x
  by_cases hz : n = 0
  · subst n
    have he : -((1 / 2 : ℝ) : AC) = 0 := by
      simpa [AddCircle.coe_neg] using h2
    exact half_ne (neg_eq_zero.mp he)
  · obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff _).mp h2
    simp [zsmul_eq_mul] at hm
    have hi : Irrational (Real.sqrt 2 * (n : ℝ) - 1 / 2) := by
      simpa using (irrational_sqrt_two.mul_intCast hz).sub_ratCast (q := 1 / 2)
    exact hi.ne_int m (by simpa [one_div] using hm.symm)

lemma span_uc (g : ℝ → ℂ) (hg : g ∈ Submodule.span ℂ characterFunctions) :
    UniformContinuous g := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨c, rfl⟩ := hg
    have hc : Continuous c.val.toMonoidHom := c.property.comp continuous_toAdd
    have hu : UniformContinuous c.val.toMonoidHom :=
      uniformContinuous_monoidHom_of_continuous hc
    exact uniformContinuous_subtype_val.comp (hu.comp uniformContinuous_ofAdd)
  | zero => exact uniformContinuous_const
  | add g h _ _ hg hh => exact hg.add hh
  | smul c g _ hg => exact hg.const_smul c

lemma ap_uc (g : ℝ → ℂ) (hg : g ∈ almostPeriodic) : UniformContinuous g := by
  apply uniformContinuous_of_uniform_approx_of_uniformContinuous
  intro u hu
  obtain ⟨ε, hp, hε⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨k, hk, he⟩ := hg ε hp
  exact ⟨k, span_uc k hk, fun x => hε (by rw [dist_eq_norm]; exact he x)⟩

lemma not_uc : ¬ UniformContinuous f := by
  intro h
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp h (1 / 2) (by norm_num)
  let t : ℝ := min (δ / 2) (1 / 4)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have htδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht₄ : t ≤ 1 / 4 := min_le_right _ _
  have hAt : A t = t := by
    unfold A
    rw [(AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).2 (by
      rw [abs_of_pos ht]; norm_num; linarith), abs_of_pos ht]
  have hden : DenseRange (fun n : ℤ => n • ((Real.sqrt 2 : ℝ) : AC)) := by
    apply AddCircle.denseRange_zsmul_coe_iff.mpr
    simpa using irrational_sqrt_two
  obtain ⟨n, hn⟩ := hden.exists_dist_lt (((1 / 2 - Real.sqrt 2 * t : ℝ) : AC)) ht
  have hB : B ((n : ℝ) + t) < t := by
    rw [dist_comm, dist_eq_norm, ← AddCircle.coe_zsmul, ← AddCircle.coe_sub] at hn
    unfold B
    rw [show Real.sqrt 2 * ((n : ℝ) + t) - 1 / 2 =
      (n : ℝ) * Real.sqrt 2 - (1 / 2 - Real.sqrt 2 * t) by ring]
    simpa only [zsmul_eq_mul] using hn
  have hA : A ((n : ℝ) + t) = t := by
    unfold A
    rw [AddCircle.coe_add, int_zero, zero_add]
    exact hAt
  have hf0 : f (n : ℝ) = 0 := by
    simp [f, A, int_zero]
  have hclose : dist ((n : ℝ) + t) (n : ℝ) < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht]
    exact htδ
  have hnA : 0 ≤ A ((n : ℝ) + t) := norm_nonneg _
  have hh := hd hclose
  rw [hf0, dist_zero_right, f, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hnA (denom_pos _).le), hA] at hh
  have hpos := denom_pos ((n : ℝ) + t)
  rw [hA] at hpos
  rw [div_lt_iff₀ hpos] at hh
  linarith

lemma shift_cont {X : Type} [TopologicalSpace X] {u : X → AC}
    (hu : Continuous u) : Continuous (fun x => u x - ((1 / 2 : ℝ) : AC)) :=
  hu.sub continuous_const

lemma ratio_cont {X : Type} [TopologicalSpace X] {u v : X → AC}
    (hu : Continuous u) (hv : Continuous v)
    (hp : ∀ x, ‖u x‖ + ‖v x‖ ≠ 0) :
    Continuous (fun x => ((‖u x‖ / (‖u x‖ + ‖v x‖) : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp (hu.norm.div (hu.norm.add hv.norm) hp)

end OMA.P_mo_506494

open OMA.P_mo_506494

theorem OMA.solution : type_of% @OMA.S_mo_506494.main := by
  refine ⟨f, ?_, ⟨1, ?_⟩, fun hf => not_uc (ap_uc f hf)⟩
  · have hu : @Continuous ℝ AC bohrTopology inferInstance (fun x => (x : AC)) := by
      simpa [one_mul] using coord_cont 1
    have hv : @Continuous ℝ AC bohrTopology inferInstance
        (fun x => ((Real.sqrt 2 * x - 1 / 2 : ℝ) : AC)) := by
      simpa only [← AddCircle.coe_sub] using
        (@shift_cont ℝ bohrTopology _ (coord_cont (Real.sqrt 2)))
    exact @ratio_cont ℝ bohrTopology _ _ hu hv (fun x => (denom_pos x).ne')
  · intro x
    have ha : 0 ≤ A x := norm_nonneg _
    rw [f, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg ha (denom_pos x).le),
      div_le_iff₀ (denom_pos x)]
    have hb : 0 ≤ B x := norm_nonneg _
    linarith
