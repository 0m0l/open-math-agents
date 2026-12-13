import OMAStatements.S_mo_49289

open Set Filter Topology
open scoped unitInterval

namespace OMA.S_mo_49289_Proof

private structure UncDisc where
  val : ℕ → Bool

private instance : TopologicalSpace UncDisc := ⊥

private instance : DiscreteTopology UncDisc := ⟨rfl⟩

private instance : T2Space UncDisc := inferInstance

private lemma uncountable_uncDisc : ¬ Countable UncDisc := by
  intro h
  have h1 : Countable (ℕ → Bool) :=
    Function.Injective.countable (f := UncDisc.mk) (fun _ _ hab => congrArg UncDisc.val hab)
  have h2 : ¬ Countable (ℕ → Bool) := by
    intro hc
    obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
    let d : ℕ → Bool := fun n => !(f n n)
    obtain ⟨n, hn⟩ := hf d
    have hnn := congrFun hn n
    cases hval : f n n <;> simp [d, hval] at hnn
  exact h2 h1

private lemma compactlyGenerated_of_compact_t2 (X : Type) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : OMA.S_mo_49289.CompactlyGenerated X := by
  intro s hs
  simpa using hs X (ContinuousMap.id X)

private lemma compactlyGenerated_of_discrete (X : Type) [TopologicalSpace X]
    [DiscreteTopology X] : OMA.S_mo_49289.CompactlyGenerated X := by
  intro s _
  exact isClosed_discrete s

private def homeoDiscrete (Y X : Type) [TopologicalSpace Y] [DiscreteTopology Y]
    [TopologicalSpace X] : C(Y, X) ≃ₜ (Y → X) where
  toFun f := f
  invFun g := ⟨g, continuous_of_discreteTopology⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun y => continuous_eval_const y
  continuous_invFun := by
    rw [continuous_generateFrom_iff]
    rintro _ ⟨K, hK, U, hU, rfl⟩
    change IsOpen U at hU
    have hKfin : K.Finite := hK.finite_of_discrete
    have heq : (fun g : Y → X => (⟨g, continuous_of_discreteTopology⟩ : C(Y, X))) ⁻¹'
        {f : C(Y, X) | MapsTo f K U} = ⋂ y ∈ K, (fun g : Y → X => g y) ⁻¹' U := by
      ext g
      simp [MapsTo]
    rw [heq]
    exact hKfin.isOpen_biInter fun y _ => hU.preimage (continuous_apply y)

private def incl0 : C(Unit, I) := ContinuousMap.const Unit (0 : I)

private lemma hurewicz_incl0 : OMA.S_mo_49289.Hurewicz incl0 := by
  intro Z _ f h h0
  let p1 : I × I → I := fun p =>
    ⟨max 0 (p.1.1 - p.2.1), le_max_left _ _,
      max_le zero_le_one (by linarith [p.1.2.2, p.2.2.1])⟩
  let p2 : I × I → I := fun p =>
    ⟨max 0 (p.2.1 - p.1.1), le_max_left _ _,
      max_le zero_le_one (by linarith [p.2.2.2, p.1.2.1])⟩
  have hp1_cont : Continuous p1 :=
    Continuous.subtype_mk
      (continuous_const.max ((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd))) _
  have hp2_cont : Continuous p2 :=
    Continuous.subtype_mk
      (continuous_const.max ((continuous_subtype_val.comp continuous_snd).sub
        (continuous_subtype_val.comp continuous_fst))) _
  let Hfun : I × I → Z := fun p =>
    if p.2.1 ≤ p.1.1 then f (p1 p) else h ((), p2 p)
  have hH_cont : Continuous Hfun := by
    refine Continuous.if_le
      (f.continuous.comp hp1_cont)
      (h.continuous.comp (continuous_const.prodMk hp2_cont))
      (continuous_subtype_val.comp continuous_snd)
      (continuous_subtype_val.comp continuous_fst) ?_
    intro p hp
    have hp1_eq : p1 p = 0 := Subtype.ext (by simp [p1, hp])
    have hp2_eq : p2 p = 0 := Subtype.ext (by simp [p2, hp])
    rw [hp1_eq, hp2_eq]
    exact (h0 ()).symm
  refine ⟨⟨Hfun, hH_cont⟩, ?_, ?_⟩
  · intro x
    have hx : (0 : I).1 ≤ x.1 := x.2.1
    have hp1_eq : p1 (x, 0) = x := Subtype.ext (by
      simp only [p1, Set.Icc.coe_zero, sub_zero]
      exact max_eq_right x.2.1)
    simp only [ContinuousMap.coe_mk, Hfun, if_pos hx, hp1_eq]
  · intro a t
    cases a
    by_cases ht : t.1 ≤ (0 : I).1
    · have ht0 : t = 0 := Subtype.ext (le_antisymm ht t.2.1)
      subst ht0
      have hp1_eq : p1 (0, 0) = 0 := Subtype.ext (by simp [p1])
      simp only [ContinuousMap.coe_mk, Hfun, incl0, ContinuousMap.const_apply,
        if_pos le_rfl, hp1_eq]
      exact (h0 ()).symm
    · have hp2_eq : p2 (0, t) = t := Subtype.ext (by
        simp only [p2, Set.Icc.coe_zero, sub_zero]
        exact max_eq_right t.2.1)
      simp only [ContinuousMap.coe_mk, Hfun, incl0, ContinuousMap.const_apply,
        if_neg ht, hp2_eq]

private lemma not_hurewicz_postcomp :
    ¬ OMA.S_mo_49289.Hurewicz (OMA.S_mo_49289.postcomp (Y := UncDisc) incl0) := by
  intro hHur
  let W := C(UncDisc, I)
  let e : W ≃ₜ (UncDisc → I) := homeoDiscrete UncDisc I
  let a0 : C(UncDisc, Unit) := ContinuousMap.const UncDisc ()
  let w0 : W := OMA.S_mo_49289.postcomp (Y := UncDisc) incl0 a0
  let Zset : Set (W × I) := {p | p.2 = 0 ∨ p.1 = w0}
  let Z := ↥Zset
  let f : C(W, Z) := ⟨fun w => ⟨(w, 0), Or.inl rfl⟩,
    Continuous.subtype_mk (continuous_id.prodMk continuous_const) _⟩
  let h : C(C(UncDisc, Unit) × I, Z) := ⟨fun p => ⟨(w0, p.2), Or.inr rfl⟩,
    Continuous.subtype_mk (continuous_const.prodMk continuous_snd) _⟩
  have h0 : ∀ a : C(UncDisc, Unit), h (a, 0) = f (OMA.S_mo_49289.postcomp (Y := UncDisc) incl0 a) := by
    intro a
    have ha : a = a0 := by ext y
    subst ha
    rfl
  obtain ⟨H, hH0, hHa⟩ := hHur Z f h h0
  let r : W × I → W := fun p => (H p).1.1
  let s : W × I → I := fun p => (H p).1.2
  have hr_cont : Continuous r := continuous_fst.comp (continuous_subtype_val.comp H.continuous)
  have hs_cont : Continuous s := continuous_snd.comp (continuous_subtype_val.comp H.continuous)
  have hmem : ∀ p : W × I, s p = 0 ∨ r p = w0 := fun p => (H p).2
  let tseq : ℕ → I := fun n =>
    ⟨1 / ((n : ℝ) + 1), by positivity, by
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact (div_le_one (by positivity)).mpr hn⟩
  have htseq_pos : ∀ n : ℕ, (0 : ℝ) < (tseq n).1 := fun n => by
    change (0 : ℝ) < 1 / ((n : ℝ) + 1)
    positivity
  have hV_open : ∀ n : ℕ, IsOpen {w : W | (0 : ℝ) < (s (w, tseq n)).1} := fun n =>
    isOpen_lt continuous_const
      (continuous_subtype_val.comp (hs_cont.comp (continuous_id.prodMk continuous_const)))
  have hw0_in : ∀ n : ℕ, (0 : ℝ) < (s (w0, tseq n)).1 := by
    intro n
    have hHn : H (w0, tseq n) = h (a0, tseq n) := hHa a0 (tseq n)
    have hsn : s (w0, tseq n) = tseq n := congrArg (fun z : Z => z.1.2) hHn
    rw [hsn]
    exact htseq_pos n
  have hfin_cyl : ∀ n : ℕ, ∃ F : Finset UncDisc,
      ∀ w : W, (∀ y ∈ F, w y = 0) → (0 : ℝ) < (s (w, tseq n)).1 := by
    intro n
    let U : Set (UncDisc → I) := e.symm ⁻¹' {w : W | (0 : ℝ) < (s (w, tseq n)).1}
    have hU_open : IsOpen U := (hV_open n).preimage e.symm.continuous
    have hew0 : e w0 = fun _ => (0 : I) := rfl
    have h0_mem : (fun _ : UncDisc => (0 : I)) ∈ U := by
      change (0 : ℝ) < (s (e.symm (e w0), tseq n)).1
      simpa using hw0_in n
    have hnhds : U ∈ 𝓝 (fun _ : UncDisc => (0 : I)) := hU_open.mem_nhds h0_mem
    rw [nhds_pi, Filter.mem_pi'] at hnhds
    obtain ⟨F, t, ht_nhds, hsub⟩ := hnhds
    refine ⟨F, fun w hw => ?_⟩
    have hew_mem : e w ∈ Set.pi (F : Set UncDisc) t := by
      intro y hy
      have hwy : e w y = 0 := hw y hy
      rw [hwy]
      exact mem_of_mem_nhds (ht_nhds y)
    have hmemU := hsub hew_mem
    change (0 : ℝ) < (s (e.symm (e w), tseq n)).1 at hmemU
    simpa using hmemU
  choose F hF using hfin_cyl
  have hU_cnt : (⋃ n : ℕ, (F n : Set UncDisc)).Countable :=
    Set.countable_iUnion fun n => (F n).countable_toSet
  have hne_univ : (⋃ n : ℕ, (F n : Set UncDisc)) ≠ Set.univ := by
    intro heq
    have hcnt_univ : (Set.univ : Set UncDisc).Countable := heq ▸ hU_cnt
    have : Countable UncDisc := (Set.countable_univ_iff).mp hcnt_univ
    exact uncountable_uncDisc this
  obtain ⟨y0, hy0⟩ := Set.nonempty_compl.mpr hne_univ
  classical
  let wstar_fn : UncDisc → I := fun y => if y = y0 then 1 else 0
  let wstar : W := ⟨wstar_fn, continuous_of_discreteTopology⟩
  have hwstar_r : ∀ n : ℕ, r (wstar, tseq n) = w0 := by
    intro n
    have hzero : ∀ y ∈ F n, wstar y = 0 := by
      intro y hy
      have hne : y ≠ y0 := fun heq => hy0 (Set.mem_iUnion.mpr ⟨n, heq ▸ hy⟩)
      change wstar_fn y = 0
      simp [wstar_fn, hne]
    have hpos : (0 : ℝ) < (s (wstar, tseq n)).1 := hF n wstar hzero
    rcases hmem (wstar, tseq n) with hs0 | hr0
    · rw [hs0] at hpos
      exact absurd hpos (lt_irrefl _)
    · exact hr0
  have htseq_tendsto : Tendsto tseq atTop (𝓝 (0 : I)) := by
    rw [tendsto_subtype_rng]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hpair_tendsto : Tendsto (fun n : ℕ => (wstar, tseq n)) atTop (𝓝 (wstar, (0 : I))) :=
    tendsto_const_nhds.prodMk_nhds htseq_tendsto
  have hr_tendsto : Tendsto (fun n : ℕ => r (wstar, tseq n)) atTop (𝓝 (r (wstar, 0))) :=
    (hr_cont.tendsto (wstar, 0)).comp hpair_tendsto
  have hr_const : Tendsto (fun n : ℕ => r (wstar, tseq n)) atTop (𝓝 w0) := by
    simp_rw [hwstar_r]
    exact tendsto_const_nhds
  have hr0_eq : r (wstar, 0) = w0 := tendsto_nhds_unique hr_tendsto hr_const
  have hwstar_eq_w0 : wstar = w0 := by
    have hH0_wstar : r (wstar, 0) = wstar := congrArg (fun z : Z => z.1.1) (hH0 wstar)
    exact hH0_wstar.symm.trans hr0_eq
  have hval := congrArg (fun w : W => (w y0).1) hwstar_eq_w0
  change (wstar_fn y0 : ℝ) = (0 : ℝ) at hval
  simp [wstar_fn] at hval

private lemma main_proof :
    ¬ (∀ (A X Y : Type) [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
      [T2Space A] [T2Space X] [T2Space Y] (i : C(A, X)),
      OMA.S_mo_49289.CompactlyGenerated A →
      OMA.S_mo_49289.CompactlyGenerated X →
      OMA.S_mo_49289.CompactlyGenerated Y →
      OMA.S_mo_49289.CompactlyGenerated C(Y, A) →
      OMA.S_mo_49289.CompactlyGenerated C(Y, X) →
      OMA.S_mo_49289.Hurewicz i →
      OMA.S_mo_49289.Hurewicz (OMA.S_mo_49289.postcomp (Y := Y) i)) := by
  intro hall
  have hcgA : OMA.S_mo_49289.CompactlyGenerated Unit := compactlyGenerated_of_compact_t2 Unit
  have hcgX : OMA.S_mo_49289.CompactlyGenerated I := compactlyGenerated_of_compact_t2 I
  have hcgY : OMA.S_mo_49289.CompactlyGenerated UncDisc := compactlyGenerated_of_discrete UncDisc
  have : CompactSpace C(UncDisc, Unit) :=
    (homeoDiscrete UncDisc Unit).symm.compactSpace
  have : CompactSpace C(UncDisc, I) :=
    (homeoDiscrete UncDisc I).symm.compactSpace
  have hcgYA : OMA.S_mo_49289.CompactlyGenerated C(UncDisc, Unit) :=
    compactlyGenerated_of_compact_t2 C(UncDisc, Unit)
  have hcgYX : OMA.S_mo_49289.CompactlyGenerated C(UncDisc, I) :=
    compactlyGenerated_of_compact_t2 C(UncDisc, I)
  exact not_hurewicz_postcomp (hall Unit I UncDisc incl0 hcgA hcgX hcgY hcgYA hcgYX hurewicz_incl0)

end OMA.S_mo_49289_Proof

theorem OMA.solution : type_of% @OMA.S_mo_49289.main :=
  OMA.S_mo_49289_Proof.main_proof
