import OMAStatements.S_mo_452567

open Filter Function Set Topology unitInterval MeasureTheory intervalIntegral
open OMA.S_mo_452567

namespace OMA.S_mo_452567

@[local simp] lemma ext_val (f : I → I) (x : I) : realExtension f (x : ℝ) = (f x : ℝ) := by
  simp [realExtension, x.property]

abbrev MapPair := ContinuousMap I I × ContinuousMap I ℝ

abbrev DerivGraph : Set MapPair :=
  {F | ∀ x : I, HasDerivWithinAt (realExtension (fun z => F.1 z)) (F.2 x) I (x : ℝ)}

noncomputable def clampDeriv (g : ContinuousMap I ℝ) : ℝ → ℝ :=
  g ∘ projIcc 0 1 (by norm_num : (0 : ℝ) ≤ 1)

lemma clampDeriv_cont (g : ContinuousMap I ℝ) : Continuous (clampDeriv g) :=
  g.continuous.comp continuous_projIcc

@[local simp] lemma clampDeriv_val (g : ContinuousMap I ℝ) (x : I) :
    clampDeriv g (x : ℝ) = g x := by
  simp [clampDeriv, projIcc_of_mem _ x.property]

noncomputable def primitiveAt (g : ContinuousMap I ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, clampDeriv g y

lemma primitive_cont (x : I) : Continuous (fun g : ContinuousMap I ℝ => primitiveAt g x) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro g h
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  simp only [primitiveAt]
  rw [← integral_sub ((clampDeriv_cont g).intervalIntegrable _ _)
    ((clampDeriv_cont h).intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖g - h‖) (fun y _ => ?_)).trans ?_
  · exact ContinuousMap.norm_coe_le_norm (g - h) (projIcc 0 1 (by norm_num) y)
  · rw [sub_zero, abs_of_nonneg x.property.1]
    exact mul_le_of_le_one_right (norm_nonneg _) x.property.2

lemma derivGraph_iff (F : MapPair) : F ∈ DerivGraph ↔
    ∀ x : I, (F.1 x : ℝ) - (F.1 0 : ℝ) = primitiveAt F.2 x := by
  constructor
  · intro h x
    have hd : ∀ y ∈ I, HasDerivWithinAt (realExtension (fun z => F.1 z)) (clampDeriv F.2 y) I y := by
      intro y hy
      simpa only [← clampDeriv_val F.2 ⟨y, hy⟩] using h ⟨y, hy⟩
    have hs : Icc (0 : ℝ) (x : ℝ) ⊆ I := Icc_subset_Icc_right x.property.2
    have hz : realExtension (fun z => F.1 z) 0 = (F.1 0 : ℝ) := ext_val _ (0 : I)
    symm
    unfold primitiveAt
    simpa only [ext_val, hz] using
      (integral_eq_sub_of_hasDerivAt_of_le x.property.1
        ((HasDerivWithinAt.continuousOn hd).mono hs)
        (fun y hy => (hd y (hs (Ioo_subset_Icc_self hy))).hasDerivAt
          (Icc_mem_nhds hy.1 (hy.2.trans_le x.property.2)))
        ((clampDeriv_cont F.2).intervalIntegrable 0 (x : ℝ)))
  · intro h x
    have hp : HasDerivWithinAt (fun y => primitiveAt F.2 y + (F.1 0 : ℝ)) (F.2 x) I (x : ℝ) := by
      rw [← clampDeriv_val F.2 x]
      exact (((clampDeriv_cont F.2).integral_hasStrictDerivAt 0 (x : ℝ)).hasDerivAt.add_const
        (F.1 0 : ℝ)).hasDerivWithinAt (s := I)
    have he : EqOn (fun y => primitiveAt F.2 y + (F.1 0 : ℝ)) (realExtension (fun z => F.1 z)) I := by
      intro y hy
      have hh := h ⟨y, hy⟩
      change _ = primitiveAt F.2 y at hh
      change primitiveAt F.2 y + _ = _
      rw [← hh]
      exact (sub_add_cancel _ _).trans (ext_val (fun z => F.1 z) ⟨y, hy⟩).symm
    exact hp.congr (fun y hy => (he hy).symm) (he x.property).symm

lemma c1_baire : BaireSpace C1SelfMap := by
  have hc : IsClosed DerivGraph := by
    have he : DerivGraph = ⋂ x : I, {F : MapPair | (F.1 x : ℝ) - (F.1 0 : ℝ) = primitiveAt F.2 x} := by
      ext F
      simpa only [mem_iInter, mem_ofPred_eq] using derivGraph_iff F
    rw [he]
    refine isClosed_iInter fun x => isClosed_eq ?_ ((primitive_cont x).comp continuous_snd)
    have hev (y : I) : Continuous (fun F : MapPair => (F.1 y : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.eval_const y)
    exact (hev x).sub (hev 0)
  letI : CompleteSpace C1SelfMap := hc.isComplete.completeSpace_coe
  infer_instance

lemma contraction_repeller (T : C1SelfMap) (h : ∀ x : I, |T.1.2 x| ≤ 1 / 2) :
    repeller T = ∅ := by
  let k : NNReal := 1 / 2
  have hl : LipschitzOnWith k (realExtension (selfMap T)) I := by
    apply (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (f' := clampDeriv T.1.2)
    · intro x hx
      simpa only [← clampDeriv_val T.1.2 ⟨x, hx⟩] using T.property ⟨x, hx⟩
    · intro x hx
      rw [show clampDeriv T.1.2 x = T.1.2 ⟨x, hx⟩ from clampDeriv_val T.1.2 ⟨x, hx⟩]
      change ‖T.1.2 ⟨x, hx⟩‖ ≤ (k : ℝ)
      simpa [Real.norm_eq_abs, k] using h ⟨x, hx⟩
  have hc : ContractingWith k (selfMap T) := by
    refine ⟨by norm_num [k], LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (↑(selfMap T x) : ℝ) ↑(selfMap T y) ≤ (k : ℝ) * dist (x : ℝ) (y : ℝ)
    simpa only [ext_val] using hl.dist_le_mul (x : ℝ) x.property (y : ℝ) y.property
  let p := hc.fixedPoint
  have hp : IsFixedPt (selfMap T) p := hc.fixedPoint_isFixedPt
  have ha : attractingPoint T p := by
    refine ⟨mem_periodicPts.mpr ⟨1, by omega, hp.isPeriodicPt 1⟩, ?_⟩
    have hm : minimalPeriod (selfMap T) p = 1 := minimalPeriod_eq_one_iff_isFixedPt.mpr hp
    rw [hm, iterateDeriv, iterate_one, (T.property p).derivWithin]
    · exact (h p).trans_lt (by norm_num)
    · exact uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) _ p.property
  have hb : outsideBasins T = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    apply hx
    refine ⟨p, ha, ?_⟩
    have ho : orbitSet T p = {p} := by
      have hi (n : ℕ) : ((selfMap T)^[n]) p = p := hp.iterate n
      simp [orbitSet, hi]
    rw [ho]
    simp only [Metric.infDist_singleton]
    have ht := hc.tendsto_iterate_fixedPoint x
    change Tendsto _ _ (𝓝 p) at ht
    simpa using ht.dist (tendsto_const_nhds (x := p))
  simp [repeller, hb]

lemma empty_repeller_kernel (T : C1SelfMap) (h : repeller T = ∅) :
    ¬ hasOneDimensionalKernel T := by
  intro hk
  letI : IsEmpty (↥(repeller T)) := ⟨fun x => by simpa [h] using x.property⟩
  rcases hk with ⟨L, _, hL⟩
  letI : Subsingleton (ContinuousMap (↥(repeller T)) ℂ) := ⟨fun f g => by ext x; exact isEmptyElim x⟩
  rw [Module.finrank_zero_of_subsingleton] at hL
  exact Nat.zero_ne_one hL

lemma small_deriv_open : IsOpen {T : C1SelfMap | ‖T.1.2‖ < 1 / 2} := by
  exact (continuous_snd.comp continuous_subtype_val).norm.isOpen_preimage _ isOpen_Iio

lemma small_deriv_nonempty : {T : C1SelfMap | ‖T.1.2‖ < 1 / 2}.Nonempty := by
  refine ⟨⟨⟨ContinuousMap.const I (0 : I), 0⟩, ?_⟩, ?_⟩
  · intro x
    have hd := (hasDerivAt_const (x : ℝ) (0 : ℝ)).hasDerivWithinAt (s := I)
    apply hd.congr
    · intro y hy
      simpa using ext_val (fun _ => (0 : I)) ⟨y, hy⟩
    · simpa using ext_val (fun _ => (0 : I)) x
  · change ‖(0 : ContinuousMap I ℝ)‖ < _
    norm_num

end OMA.S_mo_452567

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_452567.main) := by
  intro h
  letI := c1_baire
  let B : Set C1SelfMap := {T | satisfiesAxiomA T ∧ hasOneDimensionalKernel T}
  have hd : Dense B := h.elim And.right dense_of_mem_residual
  obtain ⟨T, hT, hb⟩ := hd.inter_open_nonempty _ small_deriv_open small_deriv_nonempty
  have hbound (x : I) : |T.1.2 x| ≤ 1 / 2 :=
    (Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm T.1.2 x).trans (le_of_lt hT)
  exact empty_repeller_kernel T (contraction_repeller T hbound) hb.2