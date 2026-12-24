import OMAStatements.S_mo_37345
import Mathlib

open CategoryTheory Opposite TopologicalSpace Filter

private abbrev BlX : Type :=
  {p : (ℂ × ℂ) × OnePoint ℂ //
    match p.2 with
    | some z => p.1.2 = p.1.1 * z
    | none => p.1.1 = 0 ∧ p.1.2 ≠ 0}

private def blF : C(BlX, ℂ × ℂ) :=
  ⟨fun p => p.val.1, continuous_fst.comp continuous_subtype_val⟩

private def blPi : C(BlX, OnePoint ℂ) :=
  ⟨fun p => p.val.2, continuous_snd.comp continuous_subtype_val⟩

private def blBall (ε : ℝ) : Set (ℂ × ℂ) :=
  {y | ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 < ε ^ 2}

private lemma onePoint_tendsto_infty_of_norm {α : Type*} {l : Filter α} {g : α → ℂ}
    (hg : ∀ R : ℝ, ∀ᶠ a in l, R < ‖g a‖) :
    Tendsto (fun a => (OnePoint.some (g a) : OnePoint ℂ)) l (nhds (OnePoint.infty : OnePoint ℂ)) := by
  change Tendsto (OnePoint.some ∘ g) l (nhds OnePoint.infty)
  rw [OnePoint.nhds_infty_eq]
  refine Tendsto.mono_right (tendsto_map'_iff.mpr ?_) le_sup_left
  intro S hS
  rw [Filter.mem_map, Filter.mem_coclosedCompact_iff] at hS
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall 0
  rw [Filter.mem_map]
  filter_upwards [hg R] with a ha
  by_contra hnot
  have hmem : g a ∈ closure (OnePoint.some ⁻¹' S)ᶜ := subset_closure hnot
  have hle : ‖g a‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
  linarith

private lemma onePoint_continuousAt_infty {Y : Type*} [TopologicalSpace Y]
    {g : OnePoint ℂ → Y}
    (h : Tendsto (fun z : ℂ => g (OnePoint.some z)) (coclosedCompact ℂ) (nhds (g OnePoint.infty))) :
    ContinuousAt g OnePoint.infty := by
  change Tendsto g (nhds OnePoint.infty) (nhds (g OnePoint.infty))
  rw [OnePoint.nhds_infty_eq, tendsto_sup]
  exact ⟨tendsto_map'_iff.mpr h, tendsto_pure_nhds g OnePoint.infty⟩

private lemma tendsto_coclosedCompact_of_norm {Y : Type*} [PseudoMetricSpace Y]
    {g : ℂ → Y} {y : Y}
    (h : ∀ η : ℝ, 0 < η → ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → dist (g z) y < η) :
    Tendsto g (coclosedCompact ℂ) (nhds y) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨R, hR⟩ := h η hη
  have hmem : (Metric.closedBall (0 : ℂ) R)ᶜ ∈ coclosedCompact ℂ := by
    rw [Filter.mem_coclosedCompact_iff, compl_compl, Metric.isClosed_closedBall.closure_eq]
    exact isCompact_closedBall 0 R
  filter_upwards [hmem] with z hz
  apply hR
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
  exact hz

private lemma onePoint_continuous_of_coe {Y : Type*} [TopologicalSpace Y]
    {g : OnePoint ℂ → Y}
    (hcoe : Continuous (fun z : ℂ => g (OnePoint.some z)))
    (hinf : Tendsto (fun z : ℂ => g (OnePoint.some z)) (coclosedCompact ℂ) (nhds (g OnePoint.infty))) :
    Continuous g := by
  rw [continuous_iff_continuousAt]
  intro w
  induction w using OnePoint.rec with
  | infty => exact onePoint_continuousAt_infty hinf
  | coe z =>
    have hemb : Topology.IsOpenEmbedding ((↑) : ℂ → OnePoint ℂ) := OnePoint.isOpenEmbedding_coe
    exact hemb.continuousAt_iff.mp (hcoe.continuousAt (x := z))

private def onePoint_W0_homeo :
    Homeomorph {w : OnePoint ℂ // w ≠ OnePoint.infty} ℂ where
  toFun w := match h : w.val with | some z => z | none => False.elim (w.property h)
  invFun z := ⟨OnePoint.some z, OnePoint.coe_ne_infty z⟩
  left_inv := fun ⟨w, hw⟩ => by
    induction w using OnePoint.rec with
    | coe z => rfl
    | infty => exact False.elim (hw rfl)
  right_inv _ := rfl
  continuous_invFun := OnePoint.continuous_coe.subtype_mk _
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨w, hw⟩
    induction w using OnePoint.rec with
    | infty => exact False.elim (hw rfl)
    | coe z =>
      have hopen : IsOpen (Set.range ((↑) : ℂ → OnePoint ℂ)) := OnePoint.isOpen_range_coe
      have hemb : Topology.IsOpenEmbedding ((↑) : ℂ → OnePoint ℂ) := OnePoint.isOpenEmbedding_coe
      have hsub : Topology.IsOpenEmbedding (fun x : ℂ =>
          (⟨OnePoint.some x, OnePoint.coe_ne_infty x⟩ :
            {w : OnePoint ℂ // w ≠ OnePoint.infty})) := by
        refine Topology.IsOpenEmbedding.of_comp (f := fun x : ℂ =>
            (⟨OnePoint.some x, OnePoint.coe_ne_infty x⟩ :
              {w : OnePoint ℂ // w ≠ OnePoint.infty}))
          (g := Subtype.val) ?_ ?_
        · exact (OnePoint.isClosed_infty.isOpen_compl.isOpenEmbedding_subtypeVal :
            Topology.IsOpenEmbedding (Subtype.val : {w : OnePoint ℂ // w ≠ OnePoint.infty} → OnePoint ℂ))
        · exact hemb
      exact (hsub.continuousAt_iff (x := z)).mp continuousAt_id

private noncomputable def onePoint_W1_homeo :
    Homeomorph {w : OnePoint ℂ // w ≠ OnePoint.some 0} ℂ where
  toFun w := match w.val with | some z => z⁻¹ | none => 0
  invFun z := ⟨if z = 0 then OnePoint.infty else OnePoint.some z⁻¹, by
    split_ifs with h
    · exact OnePoint.infty_ne_coe 0
    · exact fun hc => h (inv_eq_zero.mp (OnePoint.coe_eq_coe.mp hc))⟩
  left_inv := fun ⟨w, hw⟩ => by
    induction w using OnePoint.rec with
    | infty => apply Subtype.ext; simp
    | coe z =>
      have hz : z ≠ 0 := fun h => hw (by rw [h])
      apply Subtype.ext; simp [hz]
  right_inv z := by
    by_cases hz : z = 0
    · simp [hz]
    · simp [hz]
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨w, hw⟩
    induction w using OnePoint.rec with
    | coe z =>
      have hz : z ≠ 0 := fun h => hw (by rw [h])
      have hmap : Tendsto (fun u : {w : OnePoint ℂ // w ≠ OnePoint.some 0} => u.val)
          (nhds ⟨OnePoint.some z, hw⟩) (nhds (OnePoint.some z)) :=
        continuous_subtype_val.continuousAt
      have hthis : Tendsto (fun u : OnePoint ℂ => match u with | some x => x⁻¹ | none => (0 : ℂ))
          (nhds (OnePoint.some z)) (nhds z⁻¹) := by
        change Tendsto _ (nhds ((z : ℂ) : OnePoint ℂ)) (nhds z⁻¹)
        rw [OnePoint.nhds_coe_eq, tendsto_map'_iff]
        exact continuousAt_inv₀ hz
      exact hthis.comp hmap
    | infty =>
      have hmap : Tendsto (fun u : {w : OnePoint ℂ // w ≠ OnePoint.some 0} => u.val)
          (nhds ⟨OnePoint.infty, hw⟩) (nhds (OnePoint.infty : OnePoint ℂ)) :=
        continuous_subtype_val.continuousAt
      have hinf : Tendsto (fun u : OnePoint ℂ => match u with | some x => x⁻¹ | none => (0 : ℂ))
          (nhds OnePoint.infty) (nhds (0 : ℂ)) := by
        refine onePoint_continuousAt_infty ?_
        refine tendsto_coclosedCompact_of_norm fun η hη => ⟨η⁻¹, fun z hz => ?_⟩
        rw [dist_zero_right, norm_inv]
        have hpos : 0 < η⁻¹ := inv_pos.mpr hη
        rw [← inv_inv η]
        exact inv_strictAnti₀ hpos hz
      exact hinf.comp hmap
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      rw [ContinuousAt, show (if (0 : ℂ) = 0 then OnePoint.infty else OnePoint.some (0 : ℂ)⁻¹) =
          OnePoint.infty by simp]
      rw [OnePoint.nhds_infty_eq]
      intro S hS
      rw [Filter.mem_sup, Filter.mem_map, Filter.mem_pure] at hS
      obtain ⟨hS1, hS2⟩ := hS
      rw [Filter.mem_coclosedCompact_iff] at hS1
      obtain ⟨R, hR⟩ := hS1.isBounded.subset_closedBall 0
      have hRpos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
      have hball : Metric.ball (0 : ℂ) (max R 1)⁻¹ ∈ nhds 0 :=
        Metric.ball_mem_nhds 0 (inv_pos.mpr hRpos)
      rw [Filter.mem_map]
      filter_upwards [hball] with u hu
      by_cases hu0 : u = 0
      · simpa [hu0] using hS2
      · simp only [hu0, ↓reduceIte, Set.mem_preimage]
        by_contra hnot
        have hmem : u⁻¹ ∈ closure (OnePoint.some ⁻¹' S)ᶜ := subset_closure hnot
        have hle : ‖u⁻¹‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
        have hlt : ‖u‖ < (max R 1)⁻¹ := by simpa [Metric.mem_ball, dist_zero_right] using hu
        have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        have hgt : max R 1 < ‖u⁻¹‖ := by
          rw [norm_inv, ← inv_inv (max R 1)]
          exact inv_strictAnti₀ hpos hlt
        linarith [le_max_left R 1]
    · have hne : ∀ᶠ u : ℂ in nhds z, u ≠ 0 := isOpen_ne.mem_nhds hz
      have hc : ContinuousAt (fun u : ℂ => OnePoint.some u⁻¹) z :=
        OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)
      exact hc.congr (hne.mono fun u hu => by simp [hu])

private noncomputable def onePoint_W01_homeo :
    Homeomorph {w : OnePoint ℂ // w ≠ OnePoint.infty ∧ w ≠ OnePoint.some 0} {z : ℂ // z ≠ 0} where
  toFun w := ⟨onePoint_W0_homeo ⟨w.val, w.property.1⟩, by
    have hw1 := w.property.1
    have hw2 := w.property.2
    rcases w with ⟨w, h1, h2⟩
    induction w using OnePoint.rec with
    | infty => exact False.elim (h1 rfl)
    | coe z =>
      intro hz
      exact h2 (by dsimp [onePoint_W0_homeo] at hz; rw [hz])⟩
  invFun z := ⟨OnePoint.some z.val,
    ⟨OnePoint.coe_ne_infty z.val, fun h => z.property (OnePoint.coe_eq_coe.mp h)⟩⟩
  left_inv := fun ⟨w, h1, _⟩ => by
    induction w using OnePoint.rec with
    | infty => exact False.elim (h1 rfl)
    | coe z => rfl
  right_inv _ := rfl
  continuous_invFun := (OnePoint.continuous_coe.comp continuous_subtype_val).subtype_mk _
  continuous_toFun :=
    (onePoint_W0_homeo.continuous.comp
      (continuous_subtype_val.subtype_mk fun w => w.property.1)).subtype_mk fun w => by
        rcases w with ⟨w, h1, h2⟩
        induction w using OnePoint.rec with
        | infty => exact False.elim (h1 rfl)
        | coe z =>
          intro hz
          exact h2 (by dsimp [onePoint_W0_homeo] at hz; rw [hz])

private lemma blX_contractible_base : ContractibleSpace (ℂ × ℂ) := by
  infer_instance

private lemma blX_surj : Function.Surjective blF := by
  rintro ⟨x, y⟩
  by_cases hx : x = 0
  · subst hx
    by_cases hy : y = 0
    · subst hy
      exact ⟨⟨((0, 0), OnePoint.some 0), by simp⟩, rfl⟩
    · exact ⟨⟨((0, y), OnePoint.infty), ⟨rfl, hy⟩⟩, rfl⟩
  · exact ⟨⟨((x, y), OnePoint.some (y / x)), by simp [mul_div_cancel₀ y hx]⟩, rfl⟩

private lemma blX_pathConnected : PathConnectedSpace BlX := by
  let p0 : BlX := ⟨((0, 0), OnePoint.some 0), by simp⟩
  have hjoin_some : ∀ (x z : ℂ), Joined p0 ⟨((x, x * z), OnePoint.some z), rfl⟩ := by
    intro x z
    refine ⟨{
      toFun := fun t =>
        ⟨((((t : ℝ) : ℂ) * x, (((t : ℝ) : ℂ) * x) * (((t : ℝ) : ℂ) * z)),
          OnePoint.some (((t : ℝ) : ℂ) * z)), rfl⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
        · exact ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const).prodMk
            (((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const).mul
              ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const))
        · exact OnePoint.continuous_coe.comp
            ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
      source' := by apply Subtype.ext; simp [p0]
      target' := by apply Subtype.ext; simp }⟩
  have hjoin_none : ∀ (y : ℂ) (hy : y ≠ 0), Joined p0 ⟨((0, y), OnePoint.infty), ⟨rfl, hy⟩⟩ := by
    intro y hy
    let p1 : BlX := ⟨((y, y), OnePoint.some 1), by simp⟩
    have h01 : Joined p0 p1 := by simpa [p1] using hjoin_some y 1
    have h1n : Joined p1 ⟨((0, y), OnePoint.infty), ⟨rfl, hy⟩⟩ := by
      refine ⟨{
        toFun := fun t =>
          let s : ℂ := ((1 - (t : ℝ) : ℝ) : ℂ)
          ⟨((s * y, y), (onePoint_W1_homeo.symm s).val), by
            dsimp [onePoint_W1_homeo]
            split_ifs with h
            · exact ⟨by simp [h], hy⟩
            · change y = s * y * s⁻¹
              field_simp [h]⟩
        continuous_toFun := by
          have hs_cont : Continuous (fun t : unitInterval => ((1 - (t : ℝ) : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)
          refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
          · exact (hs_cont.mul continuous_const).prodMk continuous_const
          · exact continuous_subtype_val.comp (onePoint_W1_homeo.symm.continuous.comp hs_cont)
        source' := by apply Subtype.ext; simp [p1, onePoint_W1_homeo]
        target' := by apply Subtype.ext; simp [onePoint_W1_homeo] }⟩
      -- Note: prove membership right inside toFun!
    exact h01.trans h1n
  refine ⟨⟨p0⟩, ?_⟩
  intro a b
  have hj : ∀ c : BlX, Joined p0 c := by
    rintro ⟨⟨⟨x, y⟩, w⟩, hw⟩
    induction w using OnePoint.rec with
    | coe z => dsimp at hw; subst hw; exact hjoin_some x z
    | infty => rcases hw with ⟨hx, hy⟩; dsimp at hx hy; have h := hjoin_none y hy; exact h.trans (by have heq : (⟨((0, y), OnePoint.infty), ⟨rfl, hy⟩⟩ : BlX) = ⟨((x, y), OnePoint.infty), ⟨hx, hy⟩⟩ := Subtype.ext (Prod.ext (Prod.ext hx.symm rfl) rfl); rw [heq])
  exact (hj a).symm.trans (hj b)

private lemma blX_fiber_contractible (y : ℂ × ℂ) : ContractibleSpace (blF ⁻¹' {y}) := by
  by_cases hy : y = (0, 0)
  · subst hy
    let e : (blF ⁻¹' {(0, 0)}) ≃ₜ ℂ :=
      { toFun := fun p =>
          onePoint_W0_homeo ⟨p.val.val.2, by
            intro hn
            have hcond := p.val.property
            have hfp : p.val.val.1 = (0, 0) := p.property
            rw [hn] at hcond
            exact hcond.2 (by rw [hfp])⟩
        invFun := fun z => ⟨⟨((0, 0), OnePoint.some z), by simp⟩, rfl⟩
        left_inv := fun ⟨⟨⟨xy, w⟩, hw⟩, hp⟩ => by
          have hxy : xy = (0, 0) := hp
          induction w using OnePoint.rec with
          | coe z =>
            exact Subtype.ext (Subtype.ext (Prod.ext hxy.symm rfl))
          | infty =>
            dsimp at hw
            exact False.elim (hw.2 (by rw [hxy]))
        right_inv := fun _ => rfl
        continuous_toFun :=
          onePoint_W0_homeo.continuous.comp
            ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
              fun p hn => by
                have hcond := p.val.property
                have hfp : p.val.val.1 = (0, 0) := p.property
                change (match p.val.val.2 with
                  | some z => p.val.val.1.2 = p.val.val.1.1 * z
                  | none => p.val.val.1.1 = 0 ∧ p.val.val.1.2 ≠ 0) at hcond
                change p.val.val.2 = none at hn
                rw [hn] at hcond
                exact hcond.2 (by rw [hfp]))
        continuous_invFun :=
          ((continuous_const.prodMk OnePoint.continuous_coe).subtype_mk (fun z => by simp)).subtype_mk
            (fun _ => rfl) }
    exact e.contractibleSpace
  · have huniq : Nonempty (Unique (blF ⁻¹' {y})) := by
      obtain ⟨p0, hp0⟩ := blX_surj y
      refine ⟨⟨⟨⟨p0, hp0⟩⟩, fun ⟨q, hq⟩ => ?_⟩⟩
      apply Subtype.ext; apply Subtype.ext
      apply Prod.ext
      · exact hq.trans hp0.symm
      · have hp1 : p0.val.1 = y := hp0
        have hq1 : q.val.1 = y := hq
        have hc1 := p0.property
        have hc2 := q.property
        rcases p0 with ⟨⟨xy1, w1⟩, hw1⟩
        rcases q with ⟨⟨xy2, w2⟩, hw2⟩
        have hxy1 : xy1 = y := hp1
        have hxy2 : xy2 = y := hq1
        dsimp at hxy1 hxy2 ⊢
        rw [hxy1] at hw1; rw [hxy2] at hw2
        induction w1 using OnePoint.rec with
        | coe zp =>
          induction w2 using OnePoint.rec with
          | coe zq =>
            have hy1 : y.1 ≠ 0 := by
              intro h0; apply hy; apply Prod.ext
              · exact h0
              · dsimp at hw1; rw [hw1, h0, zero_mul]
            change y.2 = y.1 * zp at hw1
            change y.2 = y.1 * zq at hw2
            exact congrArg OnePoint.some (mul_left_cancel₀ hy1 (hw2.symm.trans hw1))
          | infty => exact False.elim (hw2.2 (by dsimp at hw1 hw2; rw [hw1, hw2.1, zero_mul]))
        | infty =>
          induction w2 using OnePoint.rec with
          | coe zq => exact False.elim (hw1.2 (by dsimp at hw1 hw2; rw [hw2, hw1.1, zero_mul]))
          | infty => rfl
    obtain ⟨_⟩ := huniq
    infer_instance

private lemma blX_not_proper : ¬ IsProperMap blF := by
  intro hp
  have hlim0 : Tendsto (fun n : ℕ => ((0 : ℂ), ((n + 1 : ℕ) : ℂ)⁻¹)) atTop (nhds (0, 0)) := by
    refine tendsto_const_nhds.prodMk_nhds ?_
    have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
    have h2 : Tendsto (fun n : ℕ => ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) atTop (nhds ((0 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp h1
    simpa only [Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_zero] using h2
  let K : Set (ℂ × ℂ) := insert (0, 0) (Set.range (fun n : ℕ => ((0 : ℂ), ((n + 1 : ℕ) : ℂ)⁻¹)))
  have hK : IsCompact K := hlim0.isCompact_insert_range
  have hpre : IsCompact (blF ⁻¹' K) := hp.isCompact_preimage hK
  let seq : ℕ → BlX := fun n => ⟨((0, ((n + 1 : ℕ) : ℂ)⁻¹), OnePoint.infty), ⟨rfl,
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))⟩⟩
  have hmem : ∀ n, seq n ∈ blF ⁻¹' K := fun n => Or.inr ⟨n, rfl⟩
  have hle : Filter.map seq atTop ≤ Filter.principal (blF ⁻¹' K) :=
    Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hmem)
  obtain ⟨a, _, hcl⟩ := hpre.exists_clusterPt hle
  have hcl1 : ClusterPt a.val.1 (Filter.map (fun n => (seq n).val.1) atTop) :=
    hcl.map (continuous_fst.comp continuous_subtype_val).continuousAt
      (Filter.tendsto_map' Filter.tendsto_id)
  have hcl1' : ClusterPt a.val.1 (nhds (0, 0)) := hcl1.mono hlim0
  have ha1 : a.val.1 = (0, 0) :=
    (eq_of_nhds_neBot (clusterPt_iff_nonempty.mp hcl1' |> fun _ => hcl1'.neBot)).symm |> fun _ =>
      by
        by_contra hne
        obtain ⟨U, V, hUo, hVo, haU, h0V, hdisj⟩ := t2_separation hne
        have h1 : U ∈ nhds a.val.1 := hUo.mem_nhds haU
        have h2 : V ∈ nhds (0, 0) := hVo.mem_nhds h0V
        obtain ⟨z, hzU, hzV⟩ := hcl1'.neBot.nonempty_of_mem (Filter.inter_mem_inf h1 h2)
        exact Set.disjoint_left.mp hdisj hzU hzV
  have hcl2 : ClusterPt a.val.2 (Filter.map (fun n => (seq n).val.2) atTop) :=
    hcl.map (continuous_snd.comp continuous_subtype_val).continuousAt
      (Filter.tendsto_map' Filter.tendsto_id)
  have hcl2' : ClusterPt a.val.2 (nhds OnePoint.infty) := hcl2.mono tendsto_const_nhds
  have ha2 : a.val.2 = OnePoint.infty := by
    by_contra hne
    obtain ⟨U, V, hUo, hVo, haU, h0V, hdisj⟩ := t2_separation hne
    obtain ⟨z, hzU, hzV⟩ := hcl2'.neBot.nonempty_of_mem (Filter.inter_mem_inf (hUo.mem_nhds haU) (hVo.mem_nhds h0V))
    exact Set.disjoint_left.mp hdisj hzU hzV
  have hcond := a.property
  rw [ha2, ha1] at hcond
  exact hcond.2 rfl

private lemma blX_section (ε : ℝ) (hε : 0 < ε) :
    ∃ σ : C(OnePoint ℂ, BlX),
      (∀ w, blF (σ w) ∈ blBall ε) ∧ (∀ w, blPi (σ w) = w) := by
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let g : OnePoint ℂ → (ℂ × ℂ) × OnePoint ℂ := fun w =>
    match w with
    | some z =>
      let d : ℝ := 1 + ‖z‖ ^ 2
      (((δ : ℂ) * starRingEnd ℂ z / (d : ℂ), (δ : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) / (d : ℂ)),
        OnePoint.some z)
    | none => ((0, (δ : ℂ)), OnePoint.infty)
  have hg_mem : ∀ w, match (g w).2 with
      | some z => (g w).1.2 = (g w).1.1 * z
      | none => (g w).1.1 = 0 ∧ (g w).1.2 ≠ 0 := by
    intro w
    induction w using OnePoint.rec with
    | coe z =>
      dsimp [g]
      have hz : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [div_mul_eq_mul_div, mul_assoc, hz]
    | infty =>
      dsimp [g]
      exact ⟨rfl, Complex.ofReal_ne_zero.mpr hδ.ne'⟩
  have hg_cont : Continuous g := by
    refine onePoint_continuous_of_coe ?_ ?_
    · have hd_pos : ∀ u : ℂ, (1 + ‖u‖ ^ 2 : ℝ) ≠ 0 := fun u => by positivity
      have hd : Continuous (fun u : ℂ => ((1 + ‖u‖ ^ 2 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_const.add (continuous_norm.pow 2))
      refine Continuous.prodMk (Continuous.prodMk ?_ ?_) OnePoint.continuous_coe
      · exact (continuous_const.mul Complex.continuous_conj).div hd
          (fun u => Complex.ofReal_ne_zero.mpr (hd_pos u))
      · exact (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_norm.pow 2))).div hd
          (fun u => Complex.ofReal_ne_zero.mpr (hd_pos u))
    · refine Tendsto.prodMk_nhds (Tendsto.prodMk_nhds ?_ ?_) ?_
      · refine tendsto_coclosedCompact_of_norm fun η hη => ⟨δ / η, fun z hz => ?_⟩
        rw [dist_zero_right]
        have hdpos : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le,
          Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hdpos.le]
        rw [div_lt_iff₀ hdpos]
        have h1 : δ < η * ‖z‖ := by
          have := (div_lt_iff₀ hη).mp hz
          linarith
        nlinarith [norm_nonneg z, sq_nonneg ‖z‖]
      · refine tendsto_coclosedCompact_of_norm fun η hη => ⟨Real.sqrt (δ / η), fun z hz => ?_⟩
        have hdpos : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
        have hdiff : (δ : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) - (δ : ℂ) =
            -((δ : ℂ) / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)) := by
          have hdne : ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdpos.ne'
          field_simp [hdne]
          push_cast; ring
        rw [dist_eq_norm, hdiff, norm_neg, norm_div, Complex.norm_real,
          Real.norm_of_nonneg hδ.le, Complex.norm_real, Real.norm_of_nonneg hdpos.le]
        have hz2 : δ / η < ‖z‖ ^ 2 := by
          have hsq : Real.sqrt (δ / η) ^ 2 < ‖z‖ ^ 2 :=
            sq_lt_sq' (by linarith [Real.sqrt_nonneg (δ / η), norm_nonneg z]) hz
          rwa [Real.sq_sqrt (div_pos hδ hη).le] at hsq
        rw [div_lt_iff₀ hdpos]
        have := (div_lt_iff₀ hη).mp hz2
        linarith
      · exact onePoint_tendsto_infty_of_norm fun R => by
          have hmem : (Metric.closedBall (0 : ℂ) R)ᶜ ∈ coclosedCompact ℂ := by
            rw [Filter.mem_coclosedCompact_iff, compl_compl, Metric.isClosed_closedBall.closure_eq]
            exact isCompact_closedBall 0 R
          filter_upwards [hmem] with z hz
          simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
          exact hz
  let σ : C(OnePoint ℂ, BlX) := ⟨fun w => ⟨g w, hg_mem w⟩, hg_cont.subtype_mk hg_mem⟩
  refine ⟨σ, ?_, ?_⟩
  · intro w
    induction w using OnePoint.rec with
    | coe z =>
      dsimp [blBall, blF, σ, g]
      have hdpos : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
      have hn1 : ‖(δ : ℂ) * starRingEnd ℂ z / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)‖ =
          δ * ‖z‖ / (1 + ‖z‖ ^ 2) := by
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le,
          Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hdpos.le]
      have hn2 : ‖(δ : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)‖ =
          δ * ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) := by
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le,
          Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
          Complex.norm_real, Real.norm_of_nonneg hdpos.le]
      rw [hn1, hn2]
      have hsq : (δ * ‖z‖ / (1 + ‖z‖ ^ 2)) ^ 2 + (δ * ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2)) ^ 2 =
          δ ^ 2 * (‖z‖ ^ 2 / (1 + ‖z‖ ^ 2)) := by
        field_simp [hdpos.ne']
      rw [hsq]
      have hfrac : ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) ≤ 1 := by
        rw [div_le_one hdpos]; linarith
      have hδ2 : δ ^ 2 < ε ^ 2 := by dsimp [δ]; nlinarith
      nlinarith [sq_nonneg δ]
    | infty =>
      dsimp [blBall, blF, σ, g]
      rw [norm_zero, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      dsimp [δ]; nlinarith
  · intro w
    induction w using OnePoint.rec <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_37345.main := by
  refine ⟨blX_contractible_base, blX_surj, blX_pathConnected, blX_fiber_contractible,
    blX_not_proper, blX_section, ?_⟩
  intro A _ _ H h0 h0_nat h1_C hmv
  let Cstar : Type := {z : ℂ // z ≠ 0}
  let V0 : Opens Cstar := ⟨{z : Cstar | z.val.im ≠ 0 ∨ 0 < z.val.re},
    (isOpen_ne.preimage (Complex.continuous_im.comp continuous_subtype_val)).union
      (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val))⟩
  let V1 : Opens Cstar := ⟨{z : Cstar | z.val.im ≠ 0 ∨ z.val.re < 0},
    (isOpen_ne.preimage (Complex.continuous_im.comp continuous_subtype_val)).union
      (isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const)⟩
  have hVsup : V0 ⊔ V1 = ⊤ := by
    apply Opens.ext; ext z
    simp only [Opens.carrier_eq_coe, Opens.coe_sup, Opens.coe_top, Set.mem_union, Set.mem_univ,
      iff_true]
    change (z.val.im ≠ 0 ∨ 0 < z.val.re) ∨ (z.val.im ≠ 0 ∨ z.val.re < 0)
    by_cases him : z.val.im = 0
    · have hre : z.val.re ≠ 0 := fun h0re => z.property (Complex.ext h0re him)
      rcases lt_or_gt_of_ne hre with hlt | hgt
      · exact Or.inr (Or.inr hlt)
      · exact Or.inl (Or.inr hgt)
    · exact Or.inl (Or.inl him)
  have hV0_conn : ConnectedSpace (V0 : Set Cstar) := by
    haveI : PathConnectedSpace (V0 : Set Cstar) := by
      let b : (V0 : Set Cstar) := ⟨⟨1, one_ne_zero⟩, Or.inr zero_lt_one⟩
      have hj : ∀ a : (V0 : Set Cstar), Joined b a := fun a =>
        ⟨{ toFun := fun t =>
             let z : ℂ := ((1 - (t : ℝ) : ℝ) : ℂ) + ((t : ℝ) : ℂ) * a.val.val
             ⟨⟨z, by
               rcases a.property with him | hre
               · intro hz
                 have him0 : (t : ℝ) * a.val.val.im = 0 := by
                   have := congrArg Complex.im hz
                   simpa [z, Complex.add_im, Complex.mul_im] using this
                 rcases mul_eq_zero.mp him0 with ht0 | hia
                 · have hre0 := congrArg Complex.re hz
                   simp [z, ht0] at hre0
                 · exact him hia
               · intro hz
                 have hre0 : 1 - (t : ℝ) + (t : ℝ) * a.val.val.re = 0 := by
                   have := congrArg Complex.re hz
                   simpa [z, Complex.add_re, Complex.mul_re] using this
                 have ht1 : 0 ≤ (t : ℝ) := t.2.1; have ht2 : (t : ℝ) ≤ 1 := t.2.2
                 by_cases ht0 : (t : ℝ) = 0
                 · rw [ht0] at hre0; norm_num at hre0
                 · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht1 (Ne.symm ht0)
                   first | (have := mul_pos htpos hre; linarith) | (have := mul_neg_of_pos_of_neg htpos hre; linarith)⟩, by
               rcases a.property with him | hre
               · by_cases ht0 : (t : ℝ) = 0
                 · right; simp [z, ht0]
                 · left
                   show z.im ≠ 0
                   simpa [z, Complex.add_im, Complex.mul_im, ht0] using him
               · right
                 show 0 < z.re
                 have : z.re = 1 - (t : ℝ) + (t : ℝ) * a.val.val.re := by
                   simp [z, Complex.add_re, Complex.mul_re]
                 rw [this]
                 have ht1 : 0 ≤ (t : ℝ) := t.2.1; have ht2 : (t : ℝ) ≤ 1 := t.2.2
                 by_cases ht0 : (t : ℝ) = 0
                 · rw [ht0]; norm_num
                 · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht1 (Ne.symm ht0)
                   first | (have := mul_pos htpos hre; linarith) | (have := mul_neg_of_pos_of_neg htpos hre; linarith)⟩
           continuous_toFun :=
             (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).add
               ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)).subtype_mk _).subtype_mk _
           source' := by apply Subtype.ext; apply Subtype.ext; simp [b]
           target' := by apply Subtype.ext; apply Subtype.ext; simp }⟩
      exact ⟨⟨b⟩, fun a c => (hj a).symm.trans (hj c)⟩
    infer_instance
  have hV1_conn : ConnectedSpace (V1 : Set Cstar) := by
    haveI : PathConnectedSpace (V1 : Set Cstar) := by
      let b : (V1 : Set Cstar) := ⟨⟨-1, neg_ne_zero.mpr one_ne_zero⟩, Or.inr (by norm_num)⟩
      have hj : ∀ a : (V1 : Set Cstar), Joined b a := fun a =>
        ⟨{ toFun := fun t =>
             let z : ℂ := -((1 - (t : ℝ) : ℝ) : ℂ) + ((t : ℝ) : ℂ) * a.val.val
             ⟨⟨z, by
               rcases a.property with him | hre
               · intro hz
                 have him0 : (t : ℝ) * a.val.val.im = 0 := by
                   have := congrArg Complex.im hz
                   simpa [z, Complex.add_im, Complex.mul_im] using this
                 rcases mul_eq_zero.mp him0 with ht0 | hia
                 · have hre0 := congrArg Complex.re hz
                   simp [z, ht0] at hre0
                 · exact him hia
               · intro hz
                 have hre0 : -(1 - (t : ℝ)) + (t : ℝ) * a.val.val.re = 0 := by
                   have := congrArg Complex.re hz
                   simpa [z, Complex.add_re, Complex.mul_re] using this
                 have ht1 : 0 ≤ (t : ℝ) := t.2.1; have ht2 : (t : ℝ) ≤ 1 := t.2.2
                 by_cases ht0 : (t : ℝ) = 0
                 · rw [ht0] at hre0; norm_num at hre0
                 · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht1 (Ne.symm ht0)
                   first | (have := mul_pos htpos hre; linarith) | (have := mul_neg_of_pos_of_neg htpos hre; linarith)⟩, by
               rcases a.property with him | hre
               · by_cases ht0 : (t : ℝ) = 0
                 · right; simp [z, ht0]
                 · left
                   show z.im ≠ 0
                   simpa [z, Complex.add_im, Complex.mul_im, ht0] using him
               · right
                 show z.re < 0
                 have : z.re = -(1 - (t : ℝ)) + (t : ℝ) * a.val.val.re := by
                   simp [z, Complex.add_re, Complex.mul_re]
                 rw [this]
                 have ht1 : 0 ≤ (t : ℝ) := t.2.1; have ht2 : (t : ℝ) ≤ 1 := t.2.2
                 by_cases ht0 : (t : ℝ) = 0
                 · rw [ht0]; norm_num
                 · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht1 (Ne.symm ht0)
                   first | (have := mul_pos htpos hre; linarith) | (have := mul_neg_of_pos_of_neg htpos hre; linarith)⟩
           continuous_toFun :=
             (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).neg.add
               ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)).subtype_mk _).subtype_mk _
           source' := by apply Subtype.ext; apply Subtype.ext; simp [b]
           target' := by apply Subtype.ext; apply Subtype.ext; simp }⟩
      exact ⟨⟨b⟩, fun a c => (hj a).symm.trans (hj c)⟩
    infer_instance
  obtain ⟨δ0, hδ0⟩ := hmv (TopCat.of Cstar) V0 V1 hVsup 0
  obtain ⟨a0, ha0⟩ := exists_ne (0 : A)
  let cLC : LocallyConstant (TopCat.of (V0 ⊓ V1 : Set Cstar)) A :=
    ⟨fun z => if 0 < z.val.val.im then a0 else 0, by
      rw [IsLocallyConstant.iff_isOpen_fiber]
      intro a
      by_cases h1 : a = a0
      · subst a
        have heq : (fun z : (V0 ⊓ V1 : Set Cstar) => if 0 < z.val.val.im then a0 else 0) ⁻¹' {a0} =
            {z | 0 < z.val.val.im} := by
          ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
          by_cases hpos : 0 < z.val.val.im
          · simp [hpos]
          · simp [hpos, ha0.symm]
        rw [heq]
        exact isOpen_lt continuous_const
          (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_subtype_val))
      · by_cases h2 : a = 0
        · subst a
          have heq : (fun z : (V0 ⊓ V1 : Set Cstar) => if 0 < z.val.val.im then a0 else 0) ⁻¹' {0} =
              {z | z.val.val.im < 0} := by
            ext z
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
            have hne : z.val.val.im ≠ 0 := by
              rcases z.property.1 with h | h
              · exact h
              · rcases z.property.2 with h' | h'
                · exact h'
                · linarith
            constructor
            · intro h; by_contra hle; push_neg at hle
              exact ha0 (by simpa [lt_of_le_of_ne hle hne.symm] using h)
            · intro hlt; simp [not_lt.mpr hlt.le]
          rw [heq]
          exact isOpen_lt
            (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_subtype_val))
            continuous_const
        · have heq : (fun z : (V0 ⊓ V1 : Set Cstar) => if 0 < z.val.val.im then a0 else 0) ⁻¹' {a} = ∅ := by
            ext z
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
            split_ifs
            · exact Ne.symm h1
            · exact Ne.symm h2
          rw [heq]; exact isOpen_empty⟩
  let x : (H 1).obj (op (TopCat.of Cstar)) := δ0 ((h0 (TopCat.of (V0 ⊓ V1 : Set Cstar))).symm cLC)
  have hx_ne : x ≠ 0 := by
    intro hx0
    obtain ⟨u, v, huv⟩ := (hδ0 _).mp hx0
    have hlc := congrArg (h0 (TopCat.of (V0 ⊓ V1 : Set Cstar))) huv
    rw [map_sub, h0_nat, h0_nat, AddEquiv.apply_symm_apply] at hlc
    let zp : (V0 ⊓ V1 : Set Cstar) := ⟨⟨Complex.I, Complex.I_ne_zero⟩, ⟨Or.inl (by simp), Or.inl (by simp)⟩⟩
    let zm : (V0 ⊓ V1 : Set Cstar) := ⟨⟨-Complex.I, neg_ne_zero.mpr Complex.I_ne_zero⟩, ⟨Or.inl (by simp), Or.inl (by simp)⟩⟩
    have hp := congrArg (fun f => f zp) hlc
    have hm := congrArg (fun f => f zm) hlc
    have hu_eq : (h0 (TopCat.of (V0 : Set Cstar)) u) ⟨zp.val, zp.property.1⟩ =
        (h0 (TopCat.of (V0 : Set Cstar)) u) ⟨zm.val, zm.property.1⟩ :=
      (h0 (TopCat.of (V0 : Set Cstar)) u).isLocallyConstant.apply_eq_of_isPreconnected
        isPreconnected_univ (Set.mem_univ _) (Set.mem_univ _)
    have hv_eq : (h0 (TopCat.of (V1 : Set Cstar)) v) ⟨zp.val, zp.property.2⟩ =
        (h0 (TopCat.of (V1 : Set Cstar)) v) ⟨zm.val, zm.property.2⟩ :=
      (h0 (TopCat.of (V1 : Set Cstar)) v).isLocallyConstant.apply_eq_of_isPreconnected
        isPreconnected_univ (Set.mem_univ _) (Set.mem_univ _)
    have hp' : (h0 (TopCat.of (V0 : Set Cstar)) u) ⟨zp.val, zp.property.1⟩ -
        (h0 (TopCat.of (V1 : Set Cstar)) v) ⟨zp.val, zp.property.2⟩ = a0 := by
      simpa [LocallyConstant.sub_apply, LocallyConstant.coe_comap_apply, cLC, zp] using hp
    have hm' : (h0 (TopCat.of (V0 : Set Cstar)) u) ⟨zm.val, zm.property.1⟩ -
        (h0 (TopCat.of (V1 : Set Cstar)) v) ⟨zm.val, zm.property.2⟩ = 0 := by
      simpa [LocallyConstant.sub_apply, LocallyConstant.coe_comap_apply, cLC, zm,
        show ¬ (0 : ℝ) < -1 by norm_num] using hm
    exact ha0 (by rw [← hp', hu_eq, hv_eq, hm'])
  let W0 : Opens (OnePoint ℂ) := ⟨{w | w ≠ OnePoint.infty}, isOpen_ne⟩
  let W1 : Opens (OnePoint ℂ) := ⟨{w | w ≠ OnePoint.some 0}, isOpen_ne⟩
  have hWsup : W0 ⊔ W1 = ⊤ := by
    apply Opens.ext; ext w
    simp only [Opens.carrier_eq_coe, Opens.coe_sup, Opens.coe_top, Set.mem_union, Set.mem_univ,
      iff_true]
    change w ≠ OnePoint.infty ∨ w ≠ OnePoint.some 0
    induction w using OnePoint.rec with
    | infty => exact Or.inr (OnePoint.infty_ne_coe 0)
    | coe z => exact Or.inl (OnePoint.coe_ne_infty z)
  obtain ⟨δ1, hδ1⟩ := hmv (TopCat.of (OnePoint ℂ)) W0 W1 hWsup 1
  let e01 : TopCat.of (W0 ⊓ W1 : Set (OnePoint ℂ)) ≅ TopCat.of Cstar :=
    TopCat.isoOfHomeo onePoint_W01_homeo
  let x' : (H 1).obj (op (TopCat.of (W0 ⊓ W1 : Set (OnePoint ℂ)))) :=
    (H 1).map e01.hom.op x
  let y : (H 2).obj (op (TopCat.of (OnePoint ℂ))) := δ1 x'
  have hy_ne : y ≠ 0 := by
    intro hy0
    obtain ⟨u, v, huv⟩ := (hδ1 x').mp hy0
    haveI := h1_C (TopCat.of (W0 : Set (OnePoint ℂ))) ⟨onePoint_W0_homeo⟩
    haveI := h1_C (TopCat.of (W1 : Set (OnePoint ℂ))) ⟨onePoint_W1_homeo⟩
    have hx'0 : x' = 0 := by
      rw [Subsingleton.elim u 0, Subsingleton.elim v 0, map_zero, map_zero, sub_self] at huv
      exact huv.symm
    have hx0 : x = 0 := by
      have h1 : (H 1).map e01.inv.op x' = 0 := by rw [hx'0, map_zero]
      have h2 : (H 1).map e01.inv.op ((H 1).map e01.hom.op x) = x := by
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, e01.inv_hom_id,
          op_id, CategoryTheory.Functor.map_id]; exact ConcreteCategory.id_apply _
      exact h2.symm.trans h1
    exact hx_ne hx0
  refine ⟨y, hy_ne, ?_⟩
  intro ε hε hyε
  obtain ⟨σ, hσB, hσπ⟩ := blX_section ε hε
  let σB : C(OnePoint ℂ, blF ⁻¹' blBall ε) :=
    ⟨fun w => ⟨σ w, hσB w⟩, σ.continuous.subtype_mk hσB⟩
  let πB : C(blF ⁻¹' blBall ε, OnePoint ℂ) :=
    ⟨fun p => blPi p.val, blPi.continuous.comp continuous_subtype_val⟩
  have hcomp : TopCat.ofHom σB ≫ TopCat.ofHom πB = 𝟙 (TopCat.of (OnePoint ℂ)) := by
    ext w; exact hσπ w
  have h1 : (H 2).map (TopCat.ofHom σB).op ((H 2).map (TopCat.ofHom πB).op y) = 0 := by
    have h0' : (H 2).map (TopCat.ofHom πB).op y = 0 := hyε
    rw [h0', map_zero]
  have h2 : (H 2).map (TopCat.ofHom σB).op ((H 2).map (TopCat.ofHom πB).op y) = y := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hcomp,
      op_id, CategoryTheory.Functor.map_id]; exact ConcreteCategory.id_apply _
  exact hy_ne (h2.symm.trans h1)
