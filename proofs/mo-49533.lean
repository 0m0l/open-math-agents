import OMAStatements.S_mo_49533

open OMA.S_mo_49533
open unitInterval

namespace OMA.P_mo_49533

universe u

lemma isQuotientMap_prodMap_id {X₀ X Y : Type*} [TopologicalSpace X₀] [TopologicalSpace X]
    [TopologicalSpace Y] [LocallyCompactSpace Y] {f : X₀ → X}
    (hf : Topology.IsQuotientMap f) :
    Topology.IsQuotientMap (Prod.map f (id : Y → Y)) := by
  refine ⟨⟨le_antisymm ?_ ?_⟩, hf.surjective.prodMap Function.surjective_id⟩
  · have hcont : @Continuous (X × Y) (X × Y) inferInstance
        (TopologicalSpace.coinduced (Prod.map f id) inferInstance) id := by
      letI : TopologicalSpace (X × Y) :=
        TopologicalSpace.coinduced (Prod.map f id) inferInstance
      exact hf.continuous_lift_prod_left (Z := X × Y) continuous_coinduced_rng
    exact continuous_id_iff_le.mp hcont
  · exact (hf.continuous.prodMap continuous_id).coinduced_le

structure DiscFun : Type u where
  val : ℕ → ℕ

instance : TopologicalSpace DiscFun := ⊥

instance : DiscreteTopology DiscFun := ⟨rfl⟩

structure Hedgehog : Type u where
  val : ULift.{u} (Option (ℕ × {r : I // r ≠ 0}))

open scoped Classical in
noncomputable def qB : ULift.{u} (ℕ × I) → Hedgehog.{u} :=
  fun x => ⟨ULift.up (if hr : x.down.2 = 0 then none else some (x.down.1, ⟨x.down.2, hr⟩))⟩

noncomputable instance : TopologicalSpace Hedgehog.{u} :=
  TopologicalSpace.coinduced qB.{u} inferInstance

def b₀ : Hedgehog.{u} := ⟨ULift.up none⟩

lemma qB_zero (m : ℕ) : qB.{u} ⟨(m, 0)⟩ = b₀ := by
  simp [qB, b₀]

lemma qB_ne_zero (m : ℕ) (r : I) (hr : r ≠ 0) :
    qB.{u} ⟨(m, r)⟩ = ⟨ULift.up (some (m, ⟨r, hr⟩))⟩ := by
  simp [qB, hr]

lemma qB_surjective : Function.Surjective qB.{u} := by
  intro b
  rcases b with ⟨⟨o⟩⟩
  cases o with
  | none => exact ⟨⟨(0, 0)⟩, qB_zero 0⟩
  | some p => exact ⟨⟨(p.1, p.2.1)⟩, qB_ne_zero p.1 p.2.1 p.2.2⟩

lemma isQuotientMap_qB : Topology.IsQuotientMap qB.{u} :=
  ⟨⟨rfl⟩, qB_surjective⟩

lemma exists_le_mem_of_isOpen_b₀ {O : Set Hedgehog.{u}} (hO : IsOpen O) (hb : b₀ ∈ O) (m : ℕ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ r : I, (r : ℝ) ≤ η → qB.{u} ⟨(m, r)⟩ ∈ O := by
  have hpre : IsOpen (qB.{u} ⁻¹' O) := hO.preimage isQuotientMap_qB.continuous
  have hmem : (⟨(m, 0)⟩ : ULift.{u} (ℕ × I)) ∈ qB.{u} ⁻¹' O := by
    simpa [qB_zero] using hb
  have hcont : Continuous (fun r : I => (⟨(m, r)⟩ : ULift.{u} (ℕ × I))) :=
    continuous_uliftUp.comp (continuous_const.prodMk continuous_id)
  have hopenI : IsOpen ((fun r : I => qB.{u} ⟨(m, r)⟩) ⁻¹' O) :=
    hpre.preimage hcont
  have hnhds : ((fun r : I => qB.{u} ⟨(m, r)⟩) ⁻¹' O) ∈ nhds (0 : I) :=
    hopenI.mem_nhds (by simpa [qB_zero] using hb)
  rw [Metric.mem_nhds_iff] at hnhds
  obtain ⟨ε, hε, hball⟩ := hnhds
  refine ⟨min (ε / 2) 1, lt_min (half_pos hε) zero_lt_one, min_le_right _ _, ?_⟩
  intro r hr
  apply hball
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
    abs_of_nonneg r.2.1]
  have h1 : (r : ℝ) ≤ ε / 2 := le_trans hr (min_le_left _ _)
  linarith

def mulI (s r : I) : I :=
  ⟨(s : ℝ) * (r : ℝ), mul_nonneg s.2.1 r.2.1, mul_le_one₀ s.2.2 r.2.1 r.2.2⟩

lemma mulI_coe (s r : I) : (mulI s r : ℝ) = (s : ℝ) * (r : ℝ) := rfl

lemma continuous_mulI : Continuous (fun p : I × I => mulI p.1 p.2) :=
  Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)) _

noncomputable def H₀ : Hedgehog.{u} × I → Hedgehog.{u} :=
  fun p => match p.1.val.down with
    | none => b₀
    | some x => qB ⟨(x.1, mulI p.2 x.2.1)⟩

lemma H₀_qB (m : ℕ) (r s : I) : H₀ (qB.{u} ⟨(m, r)⟩, s) = qB.{u} ⟨(m, mulI s r)⟩ := by
  by_cases hr : r = 0
  · subst hr
    have h0 : mulI s 0 = 0 := by
      ext
      simp [mulI]
    simp [H₀, qB_zero, b₀, h0]
  · simp [H₀, qB_ne_zero m r hr]

lemma H₀_zero (b : Hedgehog.{u}) : H₀ (b, 0) = b₀ := by
  obtain ⟨⟨m, r⟩, rfl⟩ := qB_surjective b
  rw [H₀_qB]
  have h0 : mulI 0 r = 0 := by
    ext
    simp [mulI]
  rw [h0, qB_zero]

lemma continuous_H₀ : Continuous H₀.{u} := by
  apply isQuotientMap_qB.continuous_lift_prod_left
  have hfun : (fun p : ULift.{u} (ℕ × I) × I => H₀ (qB p.1, p.2)) =
      (fun p => qB ⟨(p.1.down.1, mulI p.2 p.1.down.2)⟩) := by
    ext ⟨⟨m, r⟩, s⟩
    exact H₀_qB m r s
  rw [hfun]
  refine isQuotientMap_qB.continuous.comp (continuous_uliftUp.comp ?_)
  refine (continuous_fst.comp (continuous_uliftDown.comp continuous_fst)).prodMk ?_
  exact continuous_mulI.comp (continuous_snd.prodMk
    (continuous_snd.comp (continuous_uliftDown.comp continuous_fst)))

abbrev ESpace : Type u := DiscFun.{u} × Hedgehog.{u}

def pMap : ESpace.{u} → Hedgehog.{u} := Prod.snd

lemma isHurewiczFibration_pMap : IsHurewiczFibration pMap.{u} := by
  refine ⟨continuous_snd, ?_⟩
  intro X _ H h hcompat
  refine ⟨⟨fun p => ((h p.1).1, H p),
    (h.continuous.fst.comp continuous_fst).prodMk H.continuous⟩, ?_, ?_⟩
  · intro x
    ext
    · rfl
    · exact (hcompat x).symm
  · intro x t
    rfl

noncomputable def tSeq (k : ℕ) : {t : I // t ≠ 1} := by
  have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have h1 : (0 : ℝ) ≤ 1 - 1 / ((k : ℝ) + 2) := by
    have : 1 / ((k : ℝ) + 2) ≤ 1 := by
      rw [div_le_one hk]
      linarith
    linarith
  have h2 : 1 - 1 / ((k : ℝ) + 2) < 1 := by
    have : 0 < 1 / ((k : ℝ) + 2) := div_pos zero_lt_one hk
    linarith
  refine ⟨⟨1 - 1 / ((k : ℝ) + 2), h1, le_of_lt h2⟩, ?_⟩
  intro heq
  have : (1 - 1 / ((k : ℝ) + 2) : ℝ) = 1 := congrArg Subtype.val heq
  linarith

lemma tSeq_coe (k : ℕ) : ((tSeq k).1 : ℝ) = 1 - 1 / ((k : ℝ) + 2) := rfl

noncomputable def mPt (f : DiscFun.{u}) (k : ℕ) : MappingCylinder pMap.{u} :=
  Sum.inl ((f, b₀), tSeq k)

noncomputable def xPt (f : DiscFun.{u}) (k : ℕ) :
    {m : MappingCylinder pMap.{u} // cylinderProjection pMap.{u} m = b₀} :=
  ⟨mPt f k, rfl⟩

def USet (f : DiscFun.{u}) (k : ℕ) : Set (MappingCylinder pMap.{u}) :=
  {m | ∃ b t, m = Sum.inl ((f, b), t) ∧ (t.1 : ℝ) < 1 - 1 / (2 * (k : ℝ) + 4)}

lemma cylinderQuotientMap_inl_one (e : ESpace.{u}) :
    cylinderQuotientMap pMap.{u} (Sum.inl (e, 1)) = Sum.inr (pMap e) := by
  dsimp only [cylinderQuotientMap, Sum.elim]
  exact dif_pos rfl

lemma cylinderQuotientMap_inl_ne_one (e : ESpace.{u}) (t : I) (ht : t ≠ 1) :
    cylinderQuotientMap pMap.{u} (Sum.inl (e, t)) = Sum.inl (e, ⟨t, ht⟩) := by
  dsimp only [cylinderQuotientMap, Sum.elim]
  exact dif_neg ht

lemma cylinderQuotientMap_inr (b : Hedgehog.{u}) :
    cylinderQuotientMap pMap.{u} (Sum.inr b) = Sum.inr b := rfl

lemma isOpen_USet (f : DiscFun.{u}) (k : ℕ) : IsOpen (USet f k) := by
  change IsOpen (cylinderQuotientMap pMap.{u} ⁻¹' USet f k)
  rw [isOpen_sum_iff]
  constructor
  · have heq : Sum.inl ⁻¹' (cylinderQuotientMap pMap.{u} ⁻¹' USet f k) =
        {p : (DiscFun.{u} × Hedgehog.{u}) × I |
          p.1.1 = f ∧ (p.2 : ℝ) < 1 - 1 / (2 * (k : ℝ) + 4)} := by
      ext ⟨⟨f', b⟩, t⟩
      simp only [Set.mem_preimage, Set.mem_setOf_eq, USet]
      by_cases ht : t = 1
      · subst ht
        rw [cylinderQuotientMap_inl_one]
        simp only [reduceCtorEq, false_and, exists_false, Set.Icc.coe_one,
          false_iff, not_and, not_lt]
        intro _
        have hk : (0 : ℝ) < 2 * (k : ℝ) + 4 := by positivity
        have : 0 < 1 / (2 * (k : ℝ) + 4) := div_pos zero_lt_one hk
        linarith
      · rw [cylinderQuotientMap_inl_ne_one (f', b) t ht]
        constructor
        · rintro ⟨b', t', heq, hlt⟩
          cases heq
          exact ⟨rfl, hlt⟩
        · rintro ⟨rfl, hlt⟩
          exact ⟨b, ⟨t, ht⟩, rfl, hlt⟩
    rw [heq]
    have h1 : IsOpen {p : (DiscFun.{u} × Hedgehog.{u}) × I | p.1.1 = f} :=
      (isOpen_discrete ({f} : Set DiscFun.{u})).preimage (continuous_fst.comp continuous_fst)
    have h2 : IsOpen {p : (DiscFun.{u} × Hedgehog.{u}) × I |
        (p.2 : ℝ) < 1 - 1 / (2 * (k : ℝ) + 4)} :=
      isOpen_Iio.preimage (continuous_subtype_val.comp continuous_snd)
    exact h1.inter h2
  · have heq : Sum.inr ⁻¹' (cylinderQuotientMap pMap.{u} ⁻¹' USet f k) = ∅ := by
      ext b
      simp only [Set.mem_preimage, cylinderQuotientMap_inr, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, _, h, _⟩
      cases h
    rw [heq]
    exact isOpen_empty

lemma mPt_mem_USet (f : DiscFun.{u}) (k : ℕ) : mPt f k ∈ USet f k := by
  refine ⟨b₀, tSeq k, rfl, ?_⟩
  rw [tSeq_coe]
  have hk1 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hk2 : (0 : ℝ) < 2 * (k : ℝ) + 4 := by positivity
  have hdiv : 1 / (2 * (k : ℝ) + 4) < 1 / ((k : ℝ) + 2) := by
    rw [one_div_lt_one_div hk2 hk1]
    linarith
  linarith

def WSet (c : DiscFun.{u} → ℕ → ℝ) : Set (MappingCylinder pMap.{u}) :=
  {m | match m with
    | Sum.inr _ => True
    | Sum.inl ((f, b), t) =>
        match b.val.down with
        | none => True
        | some (m, r) => (r.1 : ℝ) < c f m ∨ 1 - 1 / ((m : ℝ) + 2) < (t.1 : ℝ)}

lemma isOpen_WSet (c : DiscFun.{u} → ℕ → ℝ) (hc : ∀ f m, 0 < c f m) : IsOpen (WSet c) := by
  change IsOpen (cylinderQuotientMap pMap.{u} ⁻¹' WSet c)
  rw [isOpen_sum_iff]
  constructor
  · rw [isOpen_iff_mem_nhds]
    intro ⟨⟨f, b⟩, t⟩ hmem
    let S_f : Set (Hedgehog.{u} × I) :=
      {q | match q.1.val.down with
        | none => True
        | some (m, r) => (r.1 : ℝ) < c f m ∨ 1 - 1 / ((m : ℝ) + 2) < (q.2 : ℝ)}
    have hSf_open : IsOpen S_f := by
      have hq : Topology.IsQuotientMap (Prod.map qB.{u} (id : I → I)) :=
        isQuotientMap_prodMap_id isQuotientMap_qB
      rw [← hq.isOpen_preimage]
      have hpre : Prod.map qB.{u} (id : I → I) ⁻¹' S_f =
          {p : ULift.{u} (ℕ × I) × I |
            (p.1.down.2 : ℝ) < c f p.1.down.1 ∨
              1 - 1 / ((p.1.down.1 : ℝ) + 2) < (p.2 : ℝ)} := by
        ext ⟨⟨m, r⟩, t'⟩
        simp only [Set.mem_preimage, Prod.map_apply, id_eq, Set.mem_setOf_eq, S_f]
        by_cases hr : r = 0
        · subst hr
          simp [qB_zero, b₀, hc f m]
        · simp [qB_ne_zero m r hr]
      rw [hpre]
      rw [isOpen_iff_mem_nhds]
      intro ⟨⟨m, r⟩, t'⟩ hp
      have h1 : IsOpen {p : ULift.{u} (ℕ × I) × I | p.1.down.1 = m} :=
        (isOpen_discrete ({m} : Set ℕ)).preimage
          (continuous_fst.comp (continuous_uliftDown.comp continuous_fst))
      have h2 : IsOpen {p : ULift.{u} (ℕ × I) × I |
          (p.1.down.2 : ℝ) < c f m ∨ 1 - 1 / ((m : ℝ) + 2) < (p.2 : ℝ)} :=
        (isOpen_Iio.preimage (continuous_subtype_val.comp
          (continuous_snd.comp (continuous_uliftDown.comp continuous_fst)))).union
          (isOpen_Ioi.preimage (continuous_subtype_val.comp continuous_snd))
      refine Filter.mem_of_superset ((h1.inter h2).mem_nhds ⟨rfl, hp⟩) ?_
      rintro ⟨⟨m', r'⟩, t''⟩ ⟨hm', hdisj⟩
      simp only [Set.mem_setOf_eq] at hm' hdisj ⊢
      subst hm'
      exact hdisj
    have hF : IsOpen {p : (DiscFun.{u} × Hedgehog.{u}) × I | p.1.1 = f} :=
      (isOpen_discrete ({f} : Set DiscFun.{u})).preimage (continuous_fst.comp continuous_fst)
    have hBT : IsOpen {p : (DiscFun.{u} × Hedgehog.{u}) × I | (p.1.2, p.2) ∈ S_f} :=
      hSf_open.preimage ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    have hbt_mem : (b, t) ∈ S_f := by
      simp only [Set.mem_preimage] at hmem
      show match b.val.down with
        | none => True
        | some (m, r) => (r.1 : ℝ) < c f m ∨ 1 - 1 / ((m : ℝ) + 2) < (t : ℝ)
      by_cases ht : t = 1
      · subst ht
        cases hbd : b.val.down with
        | none => trivial
        | some x =>
          right
          have hx : (0 : ℝ) < (x.1 : ℝ) + 2 := by positivity
          have : 0 < 1 / ((x.1 : ℝ) + 2) := div_pos zero_lt_one hx
          simp only [Set.Icc.coe_one]
          linarith
      · rw [cylinderQuotientMap_inl_ne_one (f, b) t ht] at hmem
        exact hmem
    refine Filter.mem_of_superset ((hF.inter hBT).mem_nhds ⟨rfl, hbt_mem⟩) ?_
    rintro ⟨⟨f', b'⟩, t'⟩ ⟨hf', hbt'⟩
    simp only [Set.mem_setOf_eq] at hf' hbt'
    subst hf'
    simp only [Set.mem_preimage]
    by_cases ht' : t' = 1
    · subst ht'
      rw [cylinderQuotientMap_inl_one]
      trivial
    · rw [cylinderQuotientMap_inl_ne_one (f', b') t' ht']
      exact hbt'
  · have heq : Sum.inr ⁻¹' (cylinderQuotientMap pMap.{u} ⁻¹' WSet c) = Set.univ := by
      ext b
      simp only [Set.mem_preimage, cylinderQuotientMap_inr, Set.mem_univ, iff_true]
      trivial
    rw [heq]
    exact isOpen_univ

lemma exists_mPt_mem_of_isOpen {V : Set (MappingCylinder pMap.{u})}
    (hV : IsOpen V) (hb : Sum.inr b₀ ∈ V) (f : DiscFun.{u}) :
    ∃ k : ℕ, mPt f k ∈ V := by
  have hpre : IsOpen (cylinderQuotientMap pMap.{u} ⁻¹' V) :=
    hV.preimage continuous_coinduced_rng
  have hcont : Continuous (fun t : I => (Sum.inl ((f, b₀), t) : (ESpace.{u} × I) ⊕ Hedgehog.{u})) :=
    continuous_inl.comp (continuous_const.prodMk continuous_id)
  have hopenI : IsOpen ((fun t : I => cylinderQuotientMap pMap.{u} (Sum.inl ((f, b₀), t))) ⁻¹' V) :=
    hpre.preimage hcont
  have hmem1 : (1 : I) ∈ (fun t : I => cylinderQuotientMap pMap.{u} (Sum.inl ((f, b₀), t))) ⁻¹' V := by
    change cylinderQuotientMap pMap.{u} (Sum.inl ((f, b₀), 1)) ∈ V
    rw [cylinderQuotientMap_inl_one]
    exact hb
  have hnhds := hopenI.mem_nhds hmem1
  rw [Metric.mem_nhds_iff] at hnhds
  obtain ⟨ε, hε, hball⟩ := hnhds
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  refine ⟨k, ?_⟩
  have hmem : (tSeq k).1 ∈ (fun t : I => cylinderQuotientMap pMap.{u} (Sum.inl ((f, b₀), t))) ⁻¹' V := by
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, tSeq_coe, Set.Icc.coe_one]
    have hkpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hsub : 1 - 1 / ((k : ℝ) + 2) - 1 = -(1 / ((k : ℝ) + 2)) := by ring
    rw [hsub, abs_neg, abs_of_pos (div_pos zero_lt_one hkpos)]
    rw [div_lt_iff₀ hkpos]
    have h1 : 1 < (k : ℝ) * ε := by
      have := (div_lt_iff₀ hε).mp hk
      linarith
    nlinarith
  have hqt : cylinderQuotientMap pMap.{u} (Sum.inl ((f, b₀), (tSeq k).1)) = mPt f k := by
    rw [cylinderQuotientMap_inl_ne_one (f, b₀) (tSeq k).1 (tSeq k).2]
    rfl
  rw [← hqt]
  exact hmem

lemma not_isHurewiczFibration_cylinderProjection :
    ¬ IsHurewiczFibration (cylinderProjection pMap.{u}) := by
  intro hfib
  let X : Type u := {m : MappingCylinder pMap.{u} // cylinderProjection pMap.{u} m = b₀} × Hedgehog.{u}
  let h_map : C(X, MappingCylinder pMap.{u}) :=
    ⟨fun x => x.1.1, continuous_subtype_val.comp continuous_fst⟩
  let H_map : C(X × I, Hedgehog.{u}) :=
    ⟨fun p => H₀ (p.1.2, p.2),
      continuous_H₀.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)⟩
  have hcompat : ∀ x : X, cylinderProjection pMap.{u} (h_map x) = H_map (x, 0) := by
    intro x
    exact x.1.2.trans (H₀_zero x.2).symm
  obtain ⟨L, hL0, hLp⟩ := hfib.2 X H_map h_map hcompat
  have hloc : ∀ (f : DiscFun.{u}) (k : ℕ),
      ∃ (δ : ℝ) (ε : ℕ → ℝ),
        0 < δ ∧ δ ≤ 1 ∧ (∀ m, 0 < ε m ∧ ε m ≤ 1) ∧
        ∀ (m : ℕ) (r s : I), (r : ℝ) ≤ ε m → (s : ℝ) ≤ δ →
          L ((xPt f k, qB.{u} ⟨(m, r)⟩), s) ∈ USet f k := by
    intro f k
    have hmem : ((xPt f k, b₀), (0 : I)) ∈ L ⁻¹' USet f k := by
      simp only [Set.mem_preimage, hL0, h_map, ContinuousMap.coe_mk, xPt]
      exact mPt_mem_USet f k
    have hnhds : L ⁻¹' USet f k ∈ nhds ((xPt f k, b₀), (0 : I)) :=
      ((isOpen_USet f k).preimage L.continuous).mem_nhds hmem
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    obtain ⟨A, hA, B, hB, hAB⟩ := hnhds
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hA
    obtain ⟨A₁, hA₁, A₂, hA₂, hA₁₂⟩ := hA
    obtain ⟨O, hO_sub, hO_open, hO_mem⟩ := mem_nhds_iff.mp hA₂
    rw [Metric.mem_nhds_iff] at hB
    obtain ⟨δ₀, hδ₀, hB_ball⟩ := hB
    have hε_ex : ∀ m : ℕ, ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
        ∀ r : I, (r : ℝ) ≤ η → qB.{u} ⟨(m, r)⟩ ∈ O :=
      exists_le_mem_of_isOpen_b₀ hO_open hO_mem
    choose ε hε_pos hε_le hε_mem using hε_ex
    refine ⟨min (δ₀ / 2) 1, ε, lt_min (half_pos hδ₀) zero_lt_one, min_le_right _ _,
      fun m => ⟨hε_pos m, hε_le m⟩, ?_⟩
    intro m r s hr hs
    have hyO : qB.{u} ⟨(m, r)⟩ ∈ O := hε_mem m r hr
    have hxA : (xPt f k, qB.{u} ⟨(m, r)⟩) ∈ A :=
      hA₁₂ (Set.mk_mem_prod (mem_of_mem_nhds hA₁) (hO_sub hyO))
    have hsB : s ∈ B := by
      apply hB_ball
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
        abs_of_nonneg s.2.1]
      have : (s : ℝ) ≤ δ₀ / 2 := le_trans hs (min_le_left _ _)
      linarith
    exact hAB (Set.mk_mem_prod hxA hsB)
  choose δL εL hδL_pos hδL_le hεL_props hL_U using hloc
  let c : DiscFun.{u} → ℕ → ℝ := fun f m =>
    (1 / ((f.val m : ℝ) + 2)) *
      (Finset.range (m + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m))
        (fun k => δL f k * εL f k m)
  have hc_pos : ∀ f m, 0 < c f m := by
    intro f m
    apply mul_pos
    · positivity
    · exact (Finset.lt_inf'_iff _).mpr (fun k _ => mul_pos (hδL_pos f k) (hεL_props f k m).1)
  have hc_le : ∀ f m k, k ≤ m → c f m ≤ (1 / ((f.val m : ℝ) + 2)) * (δL f k * εL f k m) := by
    intro f m k hkm
    apply mul_le_mul_of_nonneg_left
    · exact Finset.inf'_le (fun j => δL f j * εL f j m)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm))
    · positivity
  have hW_open : IsOpen (WSet c) := isOpen_WSet c hc_pos
  let x₀ : {m : MappingCylinder pMap.{u} // cylinderProjection pMap.{u} m = b₀} :=
    ⟨Sum.inr b₀, rfl⟩
  have hW_mem : ((x₀, b₀), (0 : I)) ∈ L ⁻¹' WSet c := by
    simp only [Set.mem_preimage, hL0, h_map, ContinuousMap.coe_mk, x₀, WSet]
    trivial
  have hW_nhds : L ⁻¹' WSet c ∈ nhds ((x₀, b₀), (0 : I)) :=
    (hW_open.preimage L.continuous).mem_nhds hW_mem
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hW_nhds
  obtain ⟨A, hA, B, hB, hAB⟩ := hW_nhds
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hA
  obtain ⟨A₁, hA₁, A₂, hA₂, hA₁₂⟩ := hA
  rw [nhds_induced] at hA₁
  obtain ⟨V₀, hV₀, hV₀_sub⟩ := Filter.mem_comap.mp hA₁
  obtain ⟨V, hV_sub, hV_open, hV_mem⟩ := mem_nhds_iff.mp hV₀
  obtain ⟨O, hO_sub, hO_open, hO_mem⟩ := mem_nhds_iff.mp hA₂
  rw [Metric.mem_nhds_iff] at hB
  obtain ⟨δ₀, hδ₀, hB_ball⟩ := hB
  let δ : ℝ := min (δ₀ / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) zero_lt_one
  have hδ_le : δ ≤ 1 := min_le_right _ _
  have hη_ex : ∀ m : ℕ, ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      ∀ r : I, (r : ℝ) ≤ η → qB.{u} ⟨(m, r)⟩ ∈ O :=
    exists_le_mem_of_isOpen_b₀ hO_open hO_mem
  choose η hη_pos hη_le hη_mem using hη_ex
  let f₀ : DiscFun.{u} := ⟨fun m => Nat.ceil (1 / (δ * η m))⟩
  obtain ⟨k, hkV⟩ := exists_mPt_mem_of_isOpen hV_open hV_mem f₀
  let m : ℕ := 2 * k + 2
  have hkm : k ≤ m := by omega
  let s_val : ℝ := min δ (δL f₀ k)
  have hs_pos : 0 < s_val := lt_min hδ_pos (hδL_pos f₀ k)
  have hs_le1 : s_val ≤ 1 := le_trans (min_le_left _ _) hδ_le
  let s : I := ⟨s_val, le_of_lt hs_pos, hs_le1⟩
  let r_val : ℝ := min (η m) (εL f₀ k m)
  have hr_pos : 0 < r_val := lt_min (hη_pos m) (hεL_props f₀ k m).1
  have hr_le1 : r_val ≤ 1 := le_trans (min_le_left _ _) (hη_le m)
  let r : I := ⟨r_val, le_of_lt hr_pos, hr_le1⟩
  have hmemW : L ((xPt f₀ k, qB.{u} ⟨(m, r)⟩), s) ∈ WSet c := by
    apply hAB
    refine Set.mk_mem_prod ?_ ?_
    · refine hA₁₂ (Set.mk_mem_prod ?_ ?_)
      · exact hV₀_sub (hV_sub hkV)
      · exact hO_sub (hη_mem m r (min_le_left _ _))
    · apply hB_ball
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
        abs_of_nonneg s.2.1]
      have : (s : ℝ) ≤ δ₀ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
  have hmemU : L ((xPt f₀ k, qB.{u} ⟨(m, r)⟩), s) ∈ USet f₀ k :=
    hL_U f₀ k m r s (min_le_right _ _) (min_le_right _ _)
  obtain ⟨b', t', hLeq, ht'_lt⟩ := hmemU
  have hb'_eq : b' = qB.{u} ⟨(m, mulI s r)⟩ := by
    have h1 := hLp (xPt f₀ k, qB.{u} ⟨(m, r)⟩) s
    rw [hLeq] at h1
    simpa [cylinderProjection, pMap, H_map, H₀_qB] using h1
  have hsr_ne : mulI s r ≠ 0 := by
    intro heq
    have : (s : ℝ) * (r : ℝ) = 0 := by
      simpa [mulI_coe] using congrArg Subtype.val heq
    have hpos : 0 < (s : ℝ) * (r : ℝ) := mul_pos hs_pos hr_pos
    linarith
  rw [hLeq, hb'_eq, qB_ne_zero m (mulI s r) hsr_ne] at hmemW
  simp only [WSet] at hmemW
  rcases hmemW with hlt_c | hlt_t
  · have hc_bound := hc_le f₀ m k hkm
    have hf₀_lt : 1 / ((f₀.val m : ℝ) + 2) < δ * η m := by
      have hceil : 1 / (δ * η m) ≤ (f₀.val m : ℝ) := Nat.le_ceil _
      have hprod : 0 < δ * η m := mul_pos hδ_pos (hη_pos m)
      have hdenom : 0 < (f₀.val m : ℝ) + 2 := by positivity
      rw [div_lt_iff₀ hdenom]
      have h1 : 1 ≤ (f₀.val m : ℝ) * (δ * η m) := (div_le_iff₀ hprod).mp hceil
      nlinarith
    have hinv_le_half : 1 / ((f₀.val m : ℝ) + 2) ≤ 1 / 2 := by
      have hdenom : (0 : ℝ) < (f₀.val m : ℝ) + 2 := by positivity
      rw [one_div_le_one_div hdenom two_pos]
      have : (0 : ℝ) ≤ (f₀.val m : ℝ) := Nat.cast_nonneg _
      linarith
    have hδL1 : δL f₀ k ≤ 1 := hδL_le f₀ k
    have hεL1 : εL f₀ k m ≤ 1 := (hεL_props f₀ k m).2
    have hδL0 : 0 < δL f₀ k := hδL_pos f₀ k
    have hεL0 : 0 < εL f₀ k m := (hεL_props f₀ k m).1
    have hη0 : 0 < η m := hη_pos m
    have hη1 : η m ≤ 1 := hη_le m
    have hsr_gt : c f₀ m < (s : ℝ) * (r : ℝ) := by
      change c f₀ m < min δ (δL f₀ k) * min (η m) (εL f₀ k m)
      rcases min_cases δ (δL f₀ k) with ⟨hs_eq, _⟩ | ⟨hs_eq, _⟩ <;>
        rcases min_cases (η m) (εL f₀ k m) with ⟨hr_eq, _⟩ | ⟨hr_eq, _⟩ <;>
        rw [hs_eq, hr_eq]
      · have hinv_pos : 0 < 1 / ((f₀.val m : ℝ) + 2) := by positivity
        have hmul : δL f₀ k * εL f₀ k m ≤ 1 := mul_le_one₀ hδL1 (le_of_lt hεL0) hεL1
        have h1 : (1 / ((f₀.val m : ℝ) + 2)) * (δL f₀ k * εL f₀ k m) ≤
            1 / ((f₀.val m : ℝ) + 2) :=
          mul_le_of_le_one_right (le_of_lt hinv_pos) hmul
        linarith
      · have hinv_pos : 0 < 1 / ((f₀.val m : ℝ) + 2) := by positivity
        have h1 : (1 / ((f₀.val m : ℝ) + 2)) * (δL f₀ k * εL f₀ k m) ≤
            (1 / ((f₀.val m : ℝ) + 2)) * εL f₀ k m :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (le_of_lt hεL0) hδL1) (le_of_lt hinv_pos)
        have h2 : 1 / ((f₀.val m : ℝ) + 2) < δ := by nlinarith
        nlinarith
      · have hinv_pos : 0 < 1 / ((f₀.val m : ℝ) + 2) := by positivity
        have h1 : (1 / ((f₀.val m : ℝ) + 2)) * (δL f₀ k * εL f₀ k m) ≤
            (1 / ((f₀.val m : ℝ) + 2)) * δL f₀ k :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (le_of_lt hδL0) hεL1) (le_of_lt hinv_pos)
        have h2 : 1 / ((f₀.val m : ℝ) + 2) < η m := by nlinarith
        nlinarith
      · have hprod : 0 < δL f₀ k * εL f₀ k m := mul_pos hδL0 hεL0
        nlinarith
    rw [mulI_coe] at hlt_c
    linarith
  · have hm_eq : ((m : ℝ) + 2) = 2 * (k : ℝ) + 4 := by
      simp only [m]
      push_cast
      ring
    rw [hm_eq] at hlt_t
    linarith

end OMA.P_mo_49533

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_49533.main) := by
  intro hmain
  exact OMA.P_mo_49533.not_isHurewiczFibration_cylinderProjection
    (hmain OMA.P_mo_49533.ESpace OMA.P_mo_49533.Hedgehog OMA.P_mo_49533.pMap
      OMA.P_mo_49533.isHurewiczFibration_pMap)
