import OMAStatements.S_mo_430382

open Set Topology Filter ContinuousMap OMA.S_mo_430382

namespace OMA.Mo430382

abbrev J := ↥(Ioo (0 : ℝ) 1)
abbrev E := EuclideanSpace ℝ (Fin 2)

def cylSum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (a : X ≃ₜ J) (b : Y ≃ₜ J) : (X × ↥unitInterval) ⊕ Y → J × ↥unitInterval :=
  Sum.elim (fun p => (a p.1, p.2)) (fun y => (b y, 1))

lemma cylRel_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (a : X ≃ₜ J) (b : Y ≃ₜ J) (x y : (X × ↥unitInterval) ⊕ Y)
    (h : cylinderRel (⇑(a.trans b.symm).toHomotopyEquiv.toFun) x y) :
    cylSum a b x = cylSum a b y := by
  obtain ⟨z, rfl, rfl⟩ := h
  change (a z, 1) = (b (b.symm (a z)), 1)
  rw [b.apply_symm_apply]

def cylHomeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (a : X ≃ₜ J) (b : Y ≃ₜ J) :
    MappingCylinder (⇑(a.trans b.symm).toHomotopyEquiv.toFun) ≃ₜ J × ↥unitInterval where
  toFun := Quot.lift (cylSum a b) (cylRel_eq a b)
  invFun p := Quot.mk _ (Sum.inl (a.symm p.1, p.2))
  left_inv := by
    intro p
    induction p using Quot.ind with
    | mk s =>
      rcases s with ⟨x,t⟩ | y
      · change Quot.mk _ (Sum.inl (a.symm (a x), t)) = Quot.mk _ (Sum.inl (x,t))
        rw [a.symm_apply_apply]
      · apply Quot.sound
        exact ⟨a.symm (b y), rfl, by change Sum.inr y = Sum.inr (b.symm (a (a.symm (b y)))); simp⟩
  right_inv := by
    rintro ⟨x,t⟩
    change (a (a.symm x), t) = (x,t)
    rw [a.apply_symm_apply]
  continuous_toFun := by
    apply continuous_quot_lift
    exact (a.continuous.comp continuous_fst |>.prodMk continuous_snd).sumElim
      (b.continuous.prodMk continuous_const)
  continuous_invFun := continuous_quot_mk.comp (continuous_inl.comp
    ((a.symm.continuous.comp continuous_fst).prodMk continuous_snd))

noncomputable def xy (x y : ℝ) : E := WithLp.toLp 2 ![x,y]

lemma xy_cont : Continuous (fun p : ℝ × ℝ => xy p.1 p.2) := by
  unfold xy
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

lemma min_pos_J (x : J) : 0 < min (x : ℝ) (1 - (x : ℝ)) :=
  lt_min x.2.1 (sub_pos.mpr x.2.2)

noncomputable def strip (p : J × ↥unitInterval) : E :=
  xy p.1 ((1 - (p.2 : ℝ)) / min (p.1 : ℝ) (1 - (p.1 : ℝ)))

lemma strip_embedding : IsEmbedding strip := by
  have h₁ : Continuous (fun p : J × ↥unitInterval => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have h₂ : Continuous (fun p : J × ↥unitInterval => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have he : Continuous strip := xy_cont.comp (h₁.prodMk
    ((continuous_const.sub h₂).div (h₁.min (continuous_const.sub h₁)) (fun p => (min_pos_J p.1).ne')))
  let g (v : E) : ℝ × ℝ := (v 0, 1 - v 1 * min (v 0) (1 - v 0))
  have hc (i : Fin 2) : Continuous (fun v : E => v i) := by fun_prop
  have hg : Continuous g := (hc 0).prodMk
    (continuous_const.sub ((hc 1).mul ((hc 0).min (continuous_const.sub (hc 0)))))
  have hh : g ∘ strip = fun p : J × ↥unitInterval => ((p.1 : ℝ), (p.2 : ℝ)) := by
    funext p
    change ((p.1 : ℝ), 1 - ((1 - (p.2 : ℝ)) / min (p.1 : ℝ) (1 - (p.1 : ℝ))) *
      min (p.1 : ℝ) (1 - (p.1 : ℝ))) = _
    rw [div_mul_cancel₀ _ (min_pos_J p.1).ne', sub_sub_cancel]
  have hi : IsEmbedding (g ∘ strip) := by
    rw [hh]
    exact IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  exact hi.of_comp he hg

noncomputable def jSeq (n : ℕ) : J := ⟨1 / ((n + 2 : ℕ) : ℝ), by
  constructor
  · positivity
  · apply (div_lt_one (by positivity)).2
    exact_mod_cast (show 1 < n + 2 by omega)⟩

noncomputable def jRev (x : J) : J := ⟨1 - (x : ℝ), sub_pos.mpr x.2.2, sub_lt_self _ x.2.1⟩

lemma jSeq_lim : Tendsto (fun n => (jSeq n : ℝ)) atTop (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)

lemma jRev_lim : Tendsto (fun n => (jRev (jSeq n) : ℝ)) atTop (𝓝 1) := by
  simpa [jRev] using (tendsto_const_nhds (x := (1 : ℝ))).sub jSeq_lim

lemma height_lim : Tendsto (fun n => 1 / min (jSeq n : ℝ) (1 - (jSeq n : ℝ))) atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  intro n
  have hn := one_div_le_one_div_of_le (min_pos_J (jSeq n))
    (min_le_left (jSeq n : ℝ) (1 - (jSeq n : ℝ)))
  simpa [jSeq, Function.comp_def] using hn

lemma height_rev_lim : Tendsto (fun n => 1 / min (jRev (jSeq n) : ℝ) (1 - (jRev (jSeq n) : ℝ))) atTop atTop := by
  simpa only [jRev, sub_sub_cancel, min_comm] using height_lim

lemma strip_start_lim {u : ℕ → J}
    (hu : Tendsto (fun n => 1 / min (u n : ℝ) (1 - (u n : ℝ))) atTop atTop) :
    Tendsto (fun n => OnePoint.some (strip (u n, 0))) atTop (𝓝 OnePoint.infty) := by
  apply OnePoint.tendsto_coe_infty.comp
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  apply tendsto_norm_atTop_iff_cobounded.mp
  refine tendsto_atTop_mono (fun n => ?_) hu
  have hh := PiLp.norm_apply_le (strip (u n, 0)) (1 : Fin 2)
  have ht : (strip (u n, 0)) 1 = 1 / min (u n : ℝ) (1 - (u n : ℝ)) := by
    change (1 - ((0 : ↥unitInterval) : ℝ)) / _ = _
    simp
  rw [ht, Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans hh

lemma strip_end_lim {u : ℕ → J} {c : ℝ} (hu : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n => OnePoint.some (strip (u n, 1))) atTop (𝓝 (OnePoint.some (xy c 0))) := by
  have he : ∀ x : J, strip (x, 1) = xy x 0 := by simp [strip]
  simp only [he]
  exact (OnePoint.continuous_coe.comp xy_cont).continuousAt.tendsto.comp
    (hu.prodMk_nhds tendsto_const_nhds)

lemma no_extension (F : AmbientSphere 2 → AmbientSphere 2) (hF : Continuous F)
    (h : ∀ x : J, F (OnePoint.some (strip (x, 0))) = OnePoint.some (strip (x, 1))) : False := by
  have hl {u : ℕ → J} {c : ℝ}
      (hs : Tendsto (fun n => 1 / min (u n : ℝ) (1 - (u n : ℝ))) atTop atTop)
      (he : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 c)) :
      F OnePoint.infty = OnePoint.some (xy c 0) := by
    apply tendsto_nhds_unique _ (strip_end_lim he)
    simpa only [Function.comp_def, h] using (hF.tendsto OnePoint.infty).comp (strip_start_lim hs)
  have hh := (hl height_lim jSeq_lim).symm.trans (hl height_rev_lim jRev_lim)
  injection hh with hh'
  have hh'' := congrArg (fun v : E => v 0) hh'
  change (0 : ℝ) = 1 at hh''
  exact zero_ne_one hh''

end OMA.Mo430382

open OMA.Mo430382

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430382.main) := by
  intro h
  let a : ULift J ≃ₜ J := Homeomorph.ulift
  let b : ULift J ≃ₜ J := Homeomorph.ulift
  obtain ⟨F, hF, G, hG⟩ := h 2 _ _ (a.trans b.symm).toHomotopyEquiv
    (strip ∘ cylHomeo a b) (strip_embedding.comp (cylHomeo a b).isEmbedding)
  refine no_extension F.toFun F.toFun.continuous ?_
  intro x
  have hx := hF (a.symm x)
  change F.toFun (OnePoint.some (strip (a (a.symm x), 0))) =
    OnePoint.some (strip (b (b.symm (a (a.symm x))), 1)) at hx
  simpa only [a.apply_symm_apply, b.apply_symm_apply] using hx
