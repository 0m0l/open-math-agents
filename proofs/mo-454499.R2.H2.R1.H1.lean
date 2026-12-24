import OMAReductions.R_mo_454499_R2_H2_R1
import Mathlib

open Set TopologicalSpace

private lemma metrizable_of_disjoint_open_cover {X ι : Type*} [TopologicalSpace X]
    (C : ι → Set X) (hopen : ∀ i, IsOpen (C i))
    (hcov : ∀ x : X, ∃ i, x ∈ C i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hmet : ∀ i, MetrizableSpace (C i)) :
    MetrizableSpace X := by
  classical
  choose idx hidx using hcov
  have hidx_eq : ∀ {i} {x : X}, x ∈ C i → idx x = i := by
    intro i x hx
    by_contra hne
    exact Set.disjoint_left.mp (hdisj (idx x) i hne) (hidx x) hx
  let m : ∀ i, MetricSpace (C i) := fun i =>
    @metrizableSpaceMetric (C i) _ (hmet i)
  let din : ∀ (i : ι) (x y : X), x ∈ C i → y ∈ C i → ℝ := fun i x y hx hy =>
    min (@dist (C i) (m i).toDist ⟨x, hx⟩ ⟨y, hy⟩) 1
  let d : X → X → ℝ := fun x y =>
    if h : idx x = idx y then din (idx x) x y (hidx x) (h ▸ hidx y) else 1
  have hd_in : ∀ {i} {x y : X} (hx : x ∈ C i) (hy : y ∈ C i), d x y = din i x y hx hy := by
    intro i x y hx hy
    have h1 : idx x = i := hidx_eq hx
    have h2 : idx y = i := hidx_eq hy
    have hxy : idx x = idx y := h1.trans h2.symm
    dsimp only [d]
    rw [dif_pos hxy]
    generalize hidx x = hx'
    generalize hxy ▸ hidx y = hy'
    cases h1
    rfl
  have hd_nonneg : ∀ x y, 0 ≤ d x y := by
    intro x y
    dsimp only [d]
    split_ifs
    · exact le_min (@dist_nonneg (C (idx x)) (m (idx x)).toPseudoMetricSpace _ _) zero_le_one
    · exact zero_le_one
  have hd_le_one : ∀ x y, d x y ≤ 1 := by
    intro x y
    dsimp only [d]
    split_ifs
    · exact min_le_right _ _
    · exact le_rfl
  have hd_self : ∀ x, d x x = 0 := by
    intro x
    rw [hd_in (hidx x) (hidx x)]
    dsimp only [din]
    have h0 : @dist (C (idx x)) (m (idx x)).toDist ⟨x, hidx x⟩ ⟨x, hidx x⟩ = 0 :=
      @dist_self (C (idx x)) (m (idx x)).toPseudoMetricSpace _
    rw [h0]
    exact min_eq_left zero_le_one
  have hd_comm : ∀ x y, d x y = d y x := by
    intro x y
    by_cases h : idx x = idx y
    · have hy : y ∈ C (idx x) := h ▸ hidx y
      rw [hd_in (hidx x) hy, hd_in hy (hidx x)]
      dsimp only [din]
      congr 1
      exact @dist_comm (C (idx x)) (m (idx x)).toPseudoMetricSpace _ _
    · dsimp only [d]
      rw [dif_neg h, dif_neg (Ne.symm h)]
  have hd_tri : ∀ x y z, d x z ≤ d x y + d y z := by
    intro x y z
    by_cases hxy : idx x = idx y
    · by_cases hyz : idx y = idx z
      · have hy : y ∈ C (idx x) := hxy ▸ hidx y
        have hz : z ∈ C (idx x) := (hxy.trans hyz) ▸ hidx z
        rw [hd_in (hidx x) hz, hd_in (hidx x) hy, hd_in hy hz]
        dsimp only [din]
        have ht := @dist_triangle (C (idx x)) (m (idx x)).toPseudoMetricSpace
          ⟨x, hidx x⟩ ⟨y, hy⟩ ⟨z, hz⟩
        have h1 : 0 ≤ @dist (C (idx x)) (m (idx x)).toDist ⟨x, hidx x⟩ ⟨y, hy⟩ :=
          @dist_nonneg (C (idx x)) (m (idx x)).toPseudoMetricSpace _ _
        have h2 : 0 ≤ @dist (C (idx x)) (m (idx x)).toDist ⟨y, hy⟩ ⟨z, hz⟩ :=
          @dist_nonneg (C (idx x)) (m (idx x)).toPseudoMetricSpace _ _
        rcases le_total (@dist (C (idx x)) (m (idx x)).toDist ⟨x, hidx x⟩ ⟨y, hy⟩) 1 with ha | ha <;>
        rcases le_total (@dist (C (idx x)) (m (idx x)).toDist ⟨y, hy⟩ ⟨z, hz⟩) 1 with hb | hb
        · rw [min_eq_left ha, min_eq_left hb]
          exact le_trans (min_le_left _ _) ht
        · rw [min_eq_left ha, min_eq_right hb]
          exact le_trans (min_le_right _ _) (by linarith)
        · rw [min_eq_right ha, min_eq_left hb]
          exact le_trans (min_le_right _ _) (by linarith)
        · rw [min_eq_right ha, min_eq_right hb]
          exact le_trans (min_le_right _ _) (by linarith)
      · have hyz1 : d y z = 1 := by dsimp only [d]; rw [dif_neg hyz]
        linarith [hd_le_one x z, hd_nonneg x y]
    · have hxy1 : d x y = 1 := by dsimp only [d]; rw [dif_neg hxy]
      linarith [hd_le_one x z, hd_nonneg y z]
  have hd_eq : ∀ x y, d x y = 0 → x = y := by
    intro x y h0
    by_cases h : idx x = idx y
    · have hy : y ∈ C (idx x) := h ▸ hidx y
      rw [hd_in (hidx x) hy] at h0
      dsimp only [din] at h0
      have hlt : @dist (C (idx x)) (m (idx x)).toDist ⟨x, hidx x⟩ ⟨y, hy⟩ = 0 := by
        rcases min_cases (@dist (C (idx x)) (m (idx x)).toDist ⟨x, hidx x⟩ ⟨y, hy⟩) 1 with
          ⟨hm, _⟩ | ⟨hm, _⟩
        · linarith
        · linarith
      have heq := @eq_of_dist_eq_zero (C (idx x)) (m (idx x)) _ _ hlt
      exact congrArg Subtype.val heq
    · have : d x y = 1 := by dsimp only [d]; rw [dif_neg h]
      linarith
  let pm : MetricSpace X :=
    MetricSpace.ofDistTopology d hd_self hd_comm hd_tri
      (by
        intro s
        constructor
        · intro hs x hx
          let i := idx x
          have hsub_open : IsOpen ((Subtype.val : C i → X) ⁻¹' s) :=
            hs.preimage continuous_subtype_val
          have hxC : (⟨x, hidx x⟩ : C i) ∈ (Subtype.val : C i → X) ⁻¹' s := hx
          obtain ⟨ε, hε, hball⟩ := (@Metric.isOpen_iff (C i) (m i).toPseudoMetricSpace _).mp
            hsub_open ⟨x, hidx x⟩ hxC
          refine ⟨min ε 1, lt_min hε zero_lt_one, ?_⟩
          intro y hy
          have hy1 : d x y < 1 := lt_of_lt_of_le hy (min_le_right _ _)
          have hyε : d x y < ε := lt_of_lt_of_le hy (min_le_left _ _)
          have hxy : idx x = idx y := by
            by_contra hne
            have : d x y = 1 := by dsimp only [d]; rw [dif_neg hne]
            linarith
          have hyi : y ∈ C i := by
            have : i = idx y := hxy
            rw [this]
            exact hidx y
          have hdy : @dist (C i) (m i).toDist ⟨y, hyi⟩ ⟨x, hidx x⟩ < ε := by
            have h1 : d x y = min (@dist (C i) (m i).toDist ⟨x, hidx x⟩ ⟨y, hyi⟩) 1 :=
              hd_in (hidx x) hyi
            rw [h1] at hy1 hyε
            have hlt1 : @dist (C i) (m i).toDist ⟨x, hidx x⟩ ⟨y, hyi⟩ < 1 := by
              by_contra hge
              push Not at hge
              rw [min_eq_right hge] at hy1
              exact lt_irrefl 1 hy1
            rw [min_eq_left (le_of_lt hlt1)] at hyε
            rwa [@dist_comm (C i) (m i).toPseudoMetricSpace]
          exact hball hdy
        · intro hball
          rw [isOpen_iff_forall_mem_open]
          intro x hx
          obtain ⟨ε, hε, hsub⟩ := hball x hx
          let i := idx x
          let B : Set (C i) := @Metric.ball (C i) (m i).toPseudoMetricSpace ⟨x, hidx x⟩ (min ε 1)
          have hBopen : IsOpen B := @Metric.isOpen_ball (C i) (m i).toPseudoMetricSpace _ _
          have hUopen : IsOpen ((Subtype.val : C i → X) '' B) :=
            (hopen i).isOpenEmbedding_subtypeVal.isOpenMap _ hBopen
          refine ⟨(Subtype.val : C i → X) '' B, ?_, hUopen, ?_⟩
          · rintro y ⟨⟨y', hy'⟩, hyB, rfl⟩
            apply hsub
            have h1 : d x y' = min (@dist (C i) (m i).toDist ⟨x, hidx x⟩ ⟨y', hy'⟩) 1 :=
              hd_in (hidx x) hy'
            rw [h1]
            have hdist : @dist (C i) (m i).toDist ⟨y', hy'⟩ ⟨x, hidx x⟩ < min ε 1 := hyB
            rw [@dist_comm (C i) (m i).toPseudoMetricSpace] at hdist
            exact lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le hdist (min_le_left _ _))
          · refine ⟨⟨x, hidx x⟩, ?_, rfl⟩
            exact @Metric.mem_ball_self (C i) (m i).toPseudoMetricSpace _ _ (lt_min hε zero_lt_one))
      hd_eq
  let _ : MetricSpace X := pm
  exact inferInstance

theorem OMA.solution : OMA.R_mo_454499_R2_H2_R1.H1 := by
  classical
  intro X _ _ _ U ho hm hcov _ _ hloc
  choose V hVopen hVx hVsep using hloc
  have href : ∀ n : ℕ, ∃ w : U n → Set (U n),
      (∀ x, IsOpen (w x)) ∧ (⋃ x, w x) = univ ∧ LocallyFinite w ∧
      ∀ x, w x ⊆ (Subtype.val : U n → X) ⁻¹' V x.val := by
    intro n
    let _ : MetricSpace (U n) := @metrizableSpaceMetric (U n) _ (hm n)
    have hcov_n : (⋃ x : U n, (Subtype.val : U n → X) ⁻¹' V x.val) = univ := by
      ext y
      simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
      exact ⟨y, hVx y.val⟩
    exact precise_refinement (fun x : U n => (Subtype.val : U n → X) ⁻¹' V x.val)
      (fun x => (hVopen x.val).preimage continuous_subtype_val) hcov_n
  choose w hw_open hw_cov hw_lf hw_sub using href
  let I := Σ n : ℕ, U n
  let W : I → Set X := fun p => (Subtype.val : U p.1 → X) '' w p.1 p.2
  have hW_open : ∀ p : I, IsOpen (W p) := fun p =>
    (ho p.1).isOpenEmbedding_subtypeVal.isOpenMap _ (hw_open p.1 p.2)
  have hW_subU : ∀ p : I, W p ⊆ U p.1 := by
    rintro p y ⟨z, _, rfl⟩; exact z.2
  have hW_subV : ∀ p : I, W p ⊆ V p.2.val := by
    rintro p y ⟨z, hz, rfl⟩; exact hw_sub p.1 p.2 hz
  have hW_cov : ∀ x : X, ∃ p : I, x ∈ W p := by
    intro x
    have hx : x ∈ ⋃ n, U n := by rw [hcov]; exact mem_univ x
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    have hmem : (⟨x, hn⟩ : U n) ∈ ⋃ y : U n, w n y := by rw [hw_cov n]; exact mem_univ _
    obtain ⟨y, hy⟩ := mem_iUnion.mp hmem
    exact ⟨⟨n, y⟩, ⟨⟨x, hn⟩, hy, rfl⟩⟩
  have hW_sep : ∀ p : I, SeparableSpace (W p) := by
    intro p
    have _ : SeparableSpace (V p.2.val) := hVsep p.2.val
    have hopen_in_V : IsOpen ((Subtype.val : V p.2.val → X) ⁻¹' W p) :=
      (hW_open p).preimage continuous_subtype_val
    have hsep_pre : SeparableSpace ((Subtype.val : V p.2.val → X) ⁻¹' W p) :=
      hopen_in_V.isOpenEmbedding_subtypeVal.separableSpace
    let e : ((Subtype.val : V p.2.val → X) ⁻¹' W p) ≃ₜ W p :=
      { toFun := fun z => ⟨z.1.1, z.2⟩
        invFun := fun z => ⟨⟨z.1, hW_subV p z.2⟩, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_induced_rng.mpr
          ((continuous_subtype_val : Continuous (Subtype.val : V p.2.val → X)).comp continuous_subtype_val)
        continuous_invFun := continuous_induced_rng.mpr
          (continuous_induced_rng.mpr continuous_subtype_val) }
    exact e.surjective.denseRange.separableSpace e.continuous
  have hW_sc : ∀ p : I, SecondCountableTopology (W p) := by
    intro p
    have _ : SeparableSpace (W p) := hW_sep p
    have _ : MetrizableSpace (U p.1) := hm p.1
    have hinc : Topology.IsEmbedding (fun z : W p => (⟨z.1, hW_subU p z.2⟩ : U p.1)) :=
      { eq_induced := by
          rw [instTopologicalSpaceSubtype, instTopologicalSpaceSubtype, induced_compose]
          rfl
        injective := fun a b h => Subtype.ext (congrArg (Subtype.val : U p.1 → X) h) }
    have _ : MetrizableSpace (W p) := hinc.metrizableSpace
    let _ := metrizableSpaceMetric (W p)
    exact UniformSpace.secondCountable_of_separable (W p)
  have hpt_cnt : ∀ x : X, {p : I | x ∈ W p}.Countable := by
    intro x
    have hsub : {p : I | x ∈ W p} ⊆ ⋃ n : ℕ, Sigma.mk n '' {y : U n | x ∈ W ⟨n, y⟩} := by
      rintro ⟨n, y⟩ hxy
      exact mem_iUnion.mpr ⟨n, y, hxy, rfl⟩
    refine (Set.countable_iUnion fun n => ?_).mono hsub
    apply Set.Countable.image
    by_cases hx : x ∈ U n
    · have hfin : {y : U n | (⟨x, hx⟩ : U n) ∈ w n y}.Finite :=
        (hw_lf n).point_finite ⟨x, hx⟩
      refine hfin.countable.mono ?_
      intro y hy
      rcases hy with ⟨z, hz, hzx⟩
      have : z = ⟨x, hx⟩ := Subtype.ext hzx
      rwa [← this]
    · have hemp : {y : U n | x ∈ W ⟨n, y⟩} = ∅ := by
        ext y
        simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hxy
        exact hx (hW_subU ⟨n, y⟩ hxy)
      rw [hemp]
      exact countable_empty
  have hnbr_cnt : ∀ p : I, {q : I | (W p ∩ W q).Nonempty}.Countable := by
    intro p
    have _ : SeparableSpace (W p) := hW_sep p
    obtain ⟨D, hDcnt, hDdense⟩ := exists_countable_dense (W p)
    have hsub : {q : I | (W p ∩ W q).Nonempty} ⊆ ⋃ d ∈ D, {q : I | d.val ∈ W q} := by
      intro q ⟨x, hxp, hxq⟩
      have hopen_q : IsOpen ((Subtype.val : W p → X) ⁻¹' W q) :=
        (hW_open q).preimage continuous_subtype_val
      have hne_q : ((Subtype.val : W p → X) ⁻¹' W q).Nonempty := ⟨⟨x, hxp⟩, hxq⟩
      obtain ⟨d, hdq, hdD⟩ := hDdense.inter_open_nonempty _ hopen_q hne_q
      exact mem_biUnion hdD hdq
    exact (hDcnt.biUnion fun d _ => hpt_cnt d.val).mono hsub
  let Rel : I → I → Prop := fun p q => (W p ∩ W q).Nonempty
  let E : I → I → Prop := Relation.EqvGen Rel
  have hclass_cnt : ∀ p : I, {q : I | E p q}.Countable := by
    intro p
    let step : Set I → Set I := fun S => S ∪ ⋃ a ∈ S, {b : I | Rel a b}
    have hstep_cnt : ∀ S : Set I, S.Countable → (step S).Countable := fun S hS =>
      hS.union (hS.biUnion fun a _ => hnbr_cnt a)
    have hiter_cnt : ∀ k : ℕ, (step^[k] {p}).Countable := by
      intro k
      induction k with
      | zero => exact countable_singleton p
      | succ k ih => rw [Function.iterate_succ_apply']; exact hstep_cnt _ ih
    let Comp : Set I := ⋃ k : ℕ, step^[k] {p}
    have hComp_cnt : Comp.Countable := countable_iUnion hiter_cnt
    have hmem_step : ∀ {k a b}, a ∈ step^[k] {p} → Rel a b → b ∈ step^[k + 1] {p} := by
      intro k a b ha hab
      rw [Function.iterate_succ_apply']
      exact Or.inr (mem_biUnion ha hab)
    have hRel_symm : ∀ {a b}, Rel a b → Rel b a := fun ⟨x, hx1, hx2⟩ => ⟨x, hx2, hx1⟩
    have hE_sub : ∀ {a b}, E a b → (a ∈ Comp ↔ b ∈ Comp) := by
      intro a b hab
      induction hab with
      | rel x y hxy =>
        constructor
        · intro hx
          obtain ⟨k, hk⟩ := mem_iUnion.mp hx
          exact mem_iUnion.mpr ⟨k + 1, hmem_step hk hxy⟩
        · intro hy
          obtain ⟨k, hk⟩ := mem_iUnion.mp hy
          exact mem_iUnion.mpr ⟨k + 1, hmem_step hk (hRel_symm hxy)⟩
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    have hp_mem : p ∈ Comp := mem_iUnion.mpr ⟨0, mem_singleton p⟩
    exact hComp_cnt.mono fun q hq => (hE_sub hq).mp hp_mem
  let setoidI : Setoid I := ⟨E, Relation.EqvGen.is_equivalence Rel⟩
  let C : Quotient setoidI → Set X := fun c => ⋃ p : {p : I // Quotient.mk setoidI p = c}, W p.val
  have hC_open : ∀ c, IsOpen (C c) := fun c => isOpen_iUnion fun p => hW_open p.val
  have hC_cov : ∀ x : X, ∃ c, x ∈ C c := by
    intro x
    obtain ⟨p, hp⟩ := hW_cov x
    exact ⟨Quotient.mk setoidI p, mem_iUnion.mpr ⟨⟨p, rfl⟩, hp⟩⟩
  have hC_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (C c₁) (C c₂) := by
    intro c₁ c₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    obtain ⟨⟨p, rfl⟩, hp⟩ := mem_iUnion.mp hx1
    obtain ⟨⟨q, rfl⟩, hq⟩ := mem_iUnion.mp hx2
    have hrel : Rel p q := ⟨x, hp, hq⟩
    exact hne (Quotient.sound (Relation.EqvGen.rel p q hrel))
  have hC_met : ∀ c, MetrizableSpace (C c) := by
    intro c
    induction c using Quotient.ind with
    | _ p0 =>
      let S : Set I := {p : I | Quotient.mk setoidI p = Quotient.mk setoidI p0}
      have hScnt : S.Countable := by
        refine (hclass_cnt p0).mono ?_
        intro p hp
        exact (Quotient.exact hp).symm
      have _ : Countable {p : I // Quotient.mk setoidI p = Quotient.mk setoidI p0} :=
        hScnt.to_subtype
      let cov : {p : I // Quotient.mk setoidI p = Quotient.mk setoidI p0} →
          Set (C (Quotient.mk setoidI p0)) :=
        fun p => (Subtype.val : C (Quotient.mk setoidI p0) → X) ⁻¹' W p.val
      have hcov_open : ∀ p, IsOpen (cov p) := fun p =>
        (hW_open p.val).preimage continuous_subtype_val
      have hcov_univ : (⋃ p, cov p) = univ := by
        ext ⟨x, hx⟩
        simp only [mem_iUnion, mem_preimage, mem_univ, iff_true, cov]
        exact mem_iUnion.mp hx
      have _ : ∀ p, SecondCountableTopology (cov p) := by
        intro p
        have _ := hW_sc p.val
        let e : cov p ≃ₜ W p.val :=
          { toFun := fun z => ⟨z.1.1, z.2⟩
            invFun := fun z => ⟨⟨z.1, mem_iUnion.mpr ⟨p, z.2⟩⟩, z.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := continuous_induced_rng.mpr
              ((continuous_subtype_val : Continuous (Subtype.val : C (Quotient.mk setoidI p0) → X)).comp continuous_subtype_val)
            continuous_invFun := continuous_induced_rng.mpr
              (continuous_induced_rng.mpr continuous_subtype_val) }
        exact e.isInducing.secondCountableTopology
      have _ : SecondCountableTopology (C (Quotient.mk setoidI p0)) :=
        secondCountableTopology_of_countable_cover hcov_open hcov_univ
      exact metrizableSpace_of_t3_secondCountable (C (Quotient.mk setoidI p0))
  exact metrizable_of_disjoint_open_cover C hC_open hC_cov hC_disj hC_met
