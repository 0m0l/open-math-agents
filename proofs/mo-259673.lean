import OMAStatements.S_mo_259673

open OMA.S_mo_259673
open Set Filter Function Metric
open scoped NNReal ENNReal Topology

namespace OMA.P_mo_259673

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev U := Icc (0:ℝ) 1
abbrev T := unitInterval
abbrev B := BoundedContinuousFunction T E

lemma zU : (0:ℝ) ∈ U := by norm_num
lemma oU : (1:ℝ) ∈ U := by norm_num

lemma rep (f : ℝ → E) (hc : ContinuousOn f U) (hv : BoundedVariationOn f U) :
    ∃ g : ℝ → E, LipschitzOnWith (eVariationOn f U).toNNReal g U ∧ g '' U = f '' U := by
  let v := variationOnFromTo f U 0
  let L := (eVariationOn f U).toReal
  have hloc := hv.locallyBoundedVariationOn
  have hm : MonotoneOn v U := variationOnFromTo.monotoneOn hloc zU
  have h0 : v 0 = 0 := variationOnFromTo.self _ _ _
  have h1 : v 1 = L := by
    dsimp [v, L]
    rw [variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self]
  have hc' : ContinuousOn v U := by
    intro b hb
    rw [continuousWithinAt_iff_continuous_left'_right']
    constructor
    · simpa [v, ContinuousWithinAt] using variationOnFromTo.tendsto_left zU hb hloc
        ((hc b hb).mono inter_subset_left : ContinuousWithinAt f (U ∩ Iio b) b)
    · simpa [v, ContinuousWithinAt] using variationOnFromTo.tendsto_right zU hb hloc
        ((hc b hb).mono inter_subset_left : ContinuousWithinAt f (U ∩ Ioi b) b)
  have hi : v '' U = Icc 0 L := by
    apply subset_antisymm
    · rintro x ⟨t, ht, rfl⟩
      exact ⟨by simpa [h0] using hm zU ht ht.1, by simpa [h1] using hm ht oU ht.2⟩
    · simpa only [h0, h1] using intermediate_value_Icc zero_le_one hc'
  let p := naturalParameterization f U 0
  have hp : HasUnitSpeedOn p (Icc 0 L) := by
    rw [← hi]
    exact has_unit_speed_naturalParameterization f hloc zU
  have hpe : ∀ t ∈ U, p (v t) = f t := fun t ht =>
    edist_eq_zero.mp (edist_naturalParameterization_eq_zero hloc zU ht)
  have hpl : LipschitzOnWith 1 p (Icc 0 L) := by
    intro x hx y hy
    rw [ENNReal.coe_one, one_mul]
    wlog hxy : x ≤ y generalizing x y
    · rw [edist_comm (p x), edist_comm x]
      exact this hy hx (le_of_not_ge hxy)
    calc
      edist (p x) (p y) ≤ eVariationOn p (Icc 0 L ∩ Icc x y) :=
        eVariationOn.edist_le _ ⟨hx, le_rfl, hxy⟩ ⟨hy, hxy, le_rfl⟩
      _ = edist x y := by
        rw [hp hx hy, NNReal.coe_one, one_mul, edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy)]
        congr 1
        ring
  let g := fun t : ℝ => p (L*t)
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hmap : MapsTo (fun t : ℝ => L*t) U (Icc 0 L) := fun t ht =>
    ⟨mul_nonneg hL ht.1, by nlinarith [mul_le_mul_of_nonneg_left ht.2 hL]⟩
  refine ⟨g, ?_, ?_⟩
  · rw [lipschitzOnWith_iff_dist_le_mul] at hpl ⊢
    intro x hx y hy
    calc
      dist (g x) (g y) ≤ 1 * dist (L*x) (L*y) := hpl _ (hmap hx) _ (hmap hy)
      _ = _ := by simp [L, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hL, ENNReal.coe_toNNReal_eq_toReal]
  · have hscale : (fun t : ℝ => L*t) '' U = Icc 0 L := by
      refine subset_antisymm (image_subset_iff.mpr hmap) ?_
      intro t ht
      by_cases hz : L = 0
      · exact ⟨0, zU, by linarith [ht.1, ht.2]⟩
      · refine ⟨t/L, ⟨div_nonneg ht.1 hL, (div_le_iff₀ (lt_of_le_of_ne hL (Ne.symm hz))).2 (by simpa using ht.2)⟩, ?_⟩
        field_simp
    change (fun t : ℝ => p (L*t)) '' U = f '' U
    rw [← Set.image_image p (fun t : ℝ => L*t) U, hscale, ← hi, Set.image_image]
    exact EqOn.image_eq hpe

lemma bvTrans {a b c : E} (p : Path a b) (q : Path b c)
    (hp : BoundedVariationOn p.extend U) (hq : BoundedVariationOn q.extend U) :
    BoundedVariationOn (p.trans q).extend U := by
  have hl : eVariationOn (p.trans q).extend (Icc 0 (1/2:ℝ)) ≤ eVariationOn p.extend U := by
    rw [eVariationOn.eq_of_eqOn (f' := p.extend ∘ (fun t : ℝ => 2*t))]
    · exact eVariationOn.comp_le_of_monotoneOn _ _ (fun x _ y _ h => by linarith)
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    · exact fun t ht => Path.extend_trans_of_le_half p q ht.2
  have hr : eVariationOn (p.trans q).extend (Icc (1/2:ℝ) 1) ≤ eVariationOn q.extend U := by
    rw [eVariationOn.eq_of_eqOn (f' := q.extend ∘ (fun t : ℝ => 2*t-1))]
    · exact eVariationOn.comp_le_of_monotoneOn _ _ (fun x _ y _ h => by linarith)
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    · exact fun t ht => Path.extend_trans_of_half_le p q ht.1
  have he := eVariationOn.union (p.trans q).extend (isGreatest_Icc (by norm_num : (0:ℝ) ≤ 1/2))
    (isLeast_Icc (by norm_num : (1/2:ℝ) ≤ 1))
  rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at he
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hp, hq⟩) (he ▸ add_le_add hl hr)

lemma initial (M : Set E) (hc : IsCompact M) (hn : M.Nonempty)
    (h : ∀ x ∈ M, ∀ y ∈ M, ∃ γ : ℝ → E, ContinuousOn γ U ∧
      MapsTo γ U M ∧ γ 0 = x ∧ γ 1 = y ∧ BoundedVariationOn γ U)
    (ε : ℝ) (he : 0 < ε) : ∃ f, Admissible M ε f := by
  classical
  obtain ⟨s, hs, hf, hcover⟩ := finite_cover_balls_of_compact hc he
  obtain ⟨a, ha⟩ := hn
  have aux : ∀ t : Finset E, (↑t : Set E) ⊆ M →
      ∃ b, b ∈ M ∧ ∃ p : Path a b, range p ⊆ M ∧ BoundedVariationOn p.extend U ∧ (↑t : Set E) ⊆ range p := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨a, ha, Path.refl a, by simpa, by rw [BoundedVariationOn, Path.refl_extend, eVariationOn.constant_on]; simp; exact fun _ ⟨_,_,hx⟩ _ ⟨_,_,hy⟩ => hx.symm.trans hy, by simp⟩
    | @insert x t hxt ih =>
      intro ht
      obtain ⟨b, hb, p, hp, hv, hpoints⟩ := ih (by intro y hy; apply ht; simp_all)
      obtain ⟨f, fc, fm, f0, f1, fv⟩ := h b hb x (ht (by simp))
      let q : Path b x := ⟨⟨fun t => f t, continuousOn_iff_continuous_restrict.mp fc⟩, f0, f1⟩
      have hq : EqOn q.extend f U := fun t ht => q.extend_apply ht
      refine ⟨x, ht (by simp), p.trans q, ?_, bvTrans p q hv (by rwa [BoundedVariationOn, eVariationOn.eq_of_eqOn hq]), ?_⟩
      · rw [Path.trans_range]
        exact union_subset hp (by rintro _ ⟨t,rfl⟩; exact fm t.2)
      · rw [Path.trans_range, Finset.coe_insert]
        exact insert_subset_iff.mpr ⟨Or.inr q.target_mem_range, hpoints.trans subset_union_left⟩
  obtain ⟨b, hb, p, hp, hv, hs'⟩ := aux hf.toFinset (by simpa)
  refine ⟨p.extend, p.continuous_extend.continuousOn, ?_, hv, ?_⟩
  · exact fun t ht => hp ⟨⟨t,ht⟩, (p.extend_apply ht).symm⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover hx)
    obtain ⟨t, ht⟩ := hs' (by simpa using hy)
    exact ⟨t, t.2, by rw [p.extend_extends', ht, dist_comm]; exact (mem_ball.mp hxy).le⟩

lemma var_le {f : ℝ → E} {K : ℝ≥0} (h : LipschitzOnWith K f U) :
    eVariationOn f U ≤ (K : ℝ≥0∞) := by
  simpa [eVariationOn_id_Icc] using h.comp_eVariationOn_le (g := id) (mapsTo_id U)

noncomputable def extF (f : B) : ℝ → E := fun t => f (projIcc 0 1 zero_le_one t)

lemma extLip {f : B} {K : ℝ≥0} (h : LipschitzWith K f) :
    LipschitzWith K (extF f) := by
  change LipschitzWith K ((⇑f) ∘ projIcc 0 1 zero_le_one)
  simpa only [mul_one] using h.comp (LipschitzWith.projIcc (a := 0) (b := 1) zero_le_one)

end OMA.P_mo_259673

open OMA.P_mo_259673

theorem OMA.solution : type_of% @OMA.S_mo_259673.main := by
  classical
  intro M hc hn hh ε he
  obtain ⟨f, hf⟩ := initial M hc hn hh ε he
  let K := (eVariationOn f U).toNNReal
  let A : Set B := {g | LipschitzWith K g ∧ (∀ t, g t ∈ M) ∧ ∀ x ∈ M, ∃ t : T, dist (g t) x ≤ ε}
  have mk : ∀ f' : ℝ → E, Admissible M ε f' → eVariationOn f' U ≤ eVariationOn f U →
      ∃ g ∈ A, eVariationOn (extF g) U ≤ eVariationOn f' U := by
    intro f' hf' hle
    obtain ⟨p, hl, hr⟩ := rep f' hf'.1 hf'.2.2.1
    let g : B := BoundedContinuousFunction.mkOfCompact ⟨fun (t : T) => p t, continuousOn_iff_continuous_restrict.mp hl.continuousOn⟩
    have hgl : LipschitzWith (eVariationOn f' U).toNNReal g := fun (x y : T) => hl x.2 y.2
    refine ⟨g, ⟨hgl.weaken (ENNReal.toNNReal_mono hf.2.2.1 hle), ?_, ?_⟩, ?_⟩
    · intro t
      obtain ⟨u, hu, eq⟩ := hr ▸ (show p t ∈ p '' U from ⟨t, t.2, rfl⟩)
      change p t ∈ M
      rw [← eq]
      exact hf'.2.1 u hu
    · intro x hx
      obtain ⟨t, ht, hd⟩ := hf'.2.2.2 x hx
      obtain ⟨u, hu, eq⟩ := hr.symm ▸ (show f' t ∈ f' '' U from ⟨t, ht, rfl⟩)
      exact ⟨⟨u,hu⟩, by change dist (p u) x ≤ ε; rwa [eq]⟩
    · exact (var_le (extLip hgl).lipschitzOnWith).trans_eq (ENNReal.coe_toNNReal hf'.2.2.1)
  have hne : A.Nonempty := by
    obtain ⟨g, hg, _⟩ := mk f hf le_rfl
    exact ⟨g,hg⟩
  have hclosed : IsClosed A := by
    have H (x : E) : IsClosed {g : B | ∃ t : T, dist (g t) x ≤ ε} := by
      convert isClosedMap_fst_of_compactSpace (X := B) (Y := T)
        {p : B × T | dist (p.1 p.2) x ≤ ε}
        (isClosed_le (continuous_eval.dist continuous_const) continuous_const) using 1
      ext g
      simp
    have H' : IsClosed {g : B | ∀ t : T, g t ∈ M} := by
      convert isClosed_iInter (fun t : T => hc.isClosed.preimage (continuous_eval_const (F := B) t)) using 1
      ext g
      simp
    have H'' : IsClosed {g : B | LipschitzWith K g} := by
      simp only [lipschitzWith_iff_dist_le_mul, setOf_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_le ((continuous_eval_const x).dist (continuous_eval_const y)) continuous_const
    have Hd : IsClosed {g : B | ∀ x ∈ M, ∃ t : T, dist (g t) x ≤ ε} := by
      convert (isClosed_iInter fun x => isClosed_iInter fun _ : x ∈ M => H x) using 1
      ext g
      simp
    exact H''.inter (H'.inter Hd)
  have hcompact : IsCompact A := by
    apply BoundedContinuousFunction.arzela_ascoli₂ M hc A hclosed (fun g t hg => hg.2.1 t)
    apply UniformEquicontinuous.equicontinuous
    rw [Metric.uniformEquicontinuous_iff]
    intro δ hδ
    refine ⟨δ / ((K:ℝ)+1), by positivity, ?_⟩
    intro x y hxy g
    have h := g.2.1.dist_le_mul x y
    exact h.trans_lt (by have := (lt_div_iff₀ (by positivity : 0 < (K:ℝ)+1)).mp hxy; nlinarith [dist_nonneg (x := x) (y := y)])
  have hlsc : LowerSemicontinuous (fun g : B => eVariationOn (extF g) U) := by
    intro g
    apply eVariationOn.lowerSemicontinuous_aux
    intro x hx
    exact (continuous_eval_const (projIcc 0 1 zero_le_one x)).continuousAt
  obtain ⟨g, hg, hmin⟩ := (hlsc.lowerSemicontinuousOn A).exists_isMinOn hne hcompact
  have hval := var_le (extLip hg.1).lipschitzOnWith
  refine ⟨extF g, ⟨(extLip hg.1).continuous.continuousOn, fun t _ => hg.2.1 _, ne_top_of_le_ne_top ENNReal.coe_ne_top hval, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨t, ht⟩ := hg.2.2 x hx
    exact ⟨t, t.2, by simpa [extF, projIcc_val] using ht⟩
  · intro f' hf'
    by_cases h : eVariationOn f' U ≤ eVariationOn f U
    · obtain ⟨g', hg', hv⟩ := mk f' hf' h
      exact (hmin hg').trans hv
    · exact hval.trans ((ENNReal.coe_toNNReal hf.2.2.1).le.trans (le_of_not_ge h))
