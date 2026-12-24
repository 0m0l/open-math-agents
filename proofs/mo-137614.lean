import OMAStatements.S_mo_137614

open Filter Metric Set Topology
open Topology.RelCWComplex
open OMA.S_mo_137614

universe u v

namespace OMA.Mo137614

private abbrev Cells (Z : Type*) [TopologicalSpace Z] [CWComplex (univ : Set Z)] :=
  Σ n, cell (univ : Set Z) n

section MetricCW

variable {Z : Type*} [MetricSpace Z] [CWComplex (univ : Set Z)]

-- adapted from `closedCell_finite_openCells` in mo-267669.lean
private theorem closedCell_finite_openCells (j : Cells Z) :
    ∃ F : Finset (Cells Z), closedCell j.1 j.2 ⊆ ⋃ k ∈ F, openCell k.1 k.2 := by
  classical
  obtain ⟨I, hI⟩ := cellFrontier_subset_finite_openCell j.1 j.2
  let F : Finset (Cells Z) := insert j ((Finset.range j.1).sigma I)
  refine ⟨F, ?_⟩
  rw [← cellFrontier_union_openCell_eq_closedCell]
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨m, hm, k, hk, hxk⟩ := by
      simpa only [empty_union, mem_iUnion, exists_prop] using hI hx
    exact mem_iUnion.2 ⟨⟨m, k⟩, mem_iUnion.2 ⟨by simp [F, hm, hk], hxk⟩⟩
  · exact mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨by simp [F], hx⟩⟩

-- adapted from `compact_meets_finite_cells` in mo-267669.lean
private theorem compact_meets_finite_cells {K : Set Z} (hK : IsCompact K) :
    {j : Cells Z | (K ∩ openCell j.1 j.2).Nonempty}.Finite := by
  classical
  let U : Set (Cells Z) := {j | (K ∩ openCell j.1 j.2).Nonempty}
  let pick (j : U) : Z := j.property.choose
  have hp (j : U) : pick j ∈ K ∩ openCell j.val.1 j.val.2 := j.property.choose_spec
  have eqCell {i j : Cells Z} {x : Z}
      (hi : x ∈ openCell i.1 i.2) (hj : x ∈ openCell j.1 j.2) : i = j := by
    by_contra h
    exact (Set.disjoint_left.mp (disjoint_openCell_of_ne h)) hi hj
  have hinj : Function.Injective pick := by
    intro i j hij
    exact Subtype.ext (eqCell (hp i).2 (hij.symm ▸ (hp j).2))
  have hclosed (A : Set U) : IsClosed (pick '' A) := by
    apply (CWComplex.closed (univ : Set Z) _ (subset_univ _)).2
    intro n i
    obtain ⟨F, hF⟩ := closedCell_finite_openCells (Z := Z) ⟨n, i⟩
    have hsub :
        pick '' A ∩ closedCell n i ⊆ pick '' (Subtype.val ⁻¹' (↑F : Set (Cells Z))) := by
      rintro x ⟨⟨j, _, rfl⟩, hx⟩
      obtain ⟨k, hk, hxk⟩ := by
        simpa only [mem_iUnion, exists_prop] using hF hx
      refine ⟨j, ?_, rfl⟩
      change j.val ∈ F
      rwa [eqCell (hp j).2 hxk]
    exact (((F.finite_toSet.preimage Subtype.val_injective.injOn).image pick).subset hsub).isClosed
  have hrange : IsClosed (range pick) := by simpa only [image_univ] using hclosed univ
  have hcompact : IsCompact (range pick) :=
    hK.of_isClosed_subset hrange (by rintro _ ⟨j, rfl⟩; exact (hp j).1)
  have hdisc : IsDiscrete (range pick) := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    rintro x ⟨j, rfl⟩
    refine ⟨(pick '' ({j}ᶜ : Set U))ᶜ, (hclosed _).isOpen_compl, ?_⟩
    ext x
    simp only [mem_inter_iff, mem_range, mem_compl_iff, mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨hx, k, rfl⟩
      by_contra h
      exact hx ⟨k, fun he => h (congrArg pick he), rfl⟩
    · rintro rfl
      exact ⟨fun ⟨k, hk, he⟩ => hk (hinj he), ⟨j, rfl⟩⟩
  have hfin : (range pick).Finite := hcompact.finite hdisc
  have : Finite (range pick) := Set.finite_coe_iff.mpr hfin
  let embed (j : U) : range pick := ⟨pick j, mem_range_self j⟩
  have : Finite U := Finite.of_injective embed (fun _ _ h => hinj (congrArg Subtype.val h))
  exact Set.finite_coe_iff.mp ‹Finite U›

private theorem exists_compact_nhds (z : Z) : ∃ K : Set Z, IsCompact K ∧ K ∈ 𝓝 z := by
  classical
  by_contra! h
  have cover (x : Z) : ∃ j : Cells Z, x ∈ openCell j.1 j.2 := by
    have hx : x ∈ (univ : Set Z) := trivial
    rw [← CWComplex.iUnion_openCell_eq_complex (C := (univ : Set Z))] at hx
    obtain ⟨n, i, hi⟩ := mem_iUnion₂.mp hx
    exact ⟨⟨n, i⟩, hi⟩
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have escape (n : ℕ) (F : Finset (Cells Z)) :
      ∃ p : Z × Cells Z, p.1 ∈ ball z (r n) ∧ p.2 ∉ F ∧
        p.1 ∈ openCell p.2.1 p.2.2 := by
    let K := ⋃ j ∈ F, closedCell j.1 j.2
    have hK : IsCompact K :=
      F.isCompact_biUnion fun _ _ => isCompact_closedCell
    have hnot : ¬ ball z (r n) ⊆ K :=
      fun hsub => h K hK (mem_of_superset (ball_mem_nhds z (hr n)) hsub)
    obtain ⟨x, hx, hxK⟩ := not_subset.mp hnot
    obtain ⟨j, hj⟩ := cover x
    refine ⟨(x, j), hx, ?_, hj⟩
    exact fun hjF => hxK (mem_iUnion₂.mpr ⟨j, hjF, openCell_subset_closedCell _ _ hj⟩)
  let pick (n : ℕ) (F : Finset (Cells Z)) := (escape n F).choose
  have hp (n : ℕ) (F : Finset (Cells Z)) := (escape n F).choose_spec
  let used : ℕ → Finset (Cells Z) :=
    Nat.rec ∅ fun n F => insert (pick n F).2 F
  let seq (n : ℕ) := (pick n (used n)).1
  let label (n : ℕ) := (pick n (used n)).2
  have hmono : Monotone used :=
    monotone_nat_of_le_succ fun n => Finset.subset_insert _ _
  have hlt {m n : ℕ} (hmn : m < n) : label m ≠ label n := by
    have hmem : label m ∈ used (m + 1) := Finset.mem_insert_self _ _
    intro he
    have hn : label n ∈ used n := he ▸ hmono (Nat.succ_le_of_lt hmn) hmem
    exact (hp n (used n)).2.1 hn
  have hinj : Function.Injective label := by
    intro m n he
    exact le_antisymm (le_of_not_gt fun hn => hlt hn he.symm)
      (le_of_not_gt fun hm => hlt hm he)
  have hlim : Tendsto seq atTop (𝓝 z) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hrad : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [(tendsto_order.mp hrad).2 ε hε] with n hn
    exact lt_trans (hp n (used n)).1 hn
  have hfinite := compact_meets_finite_cells hlim.isCompact_insert_range
  have hsub : range label ⊆
      {j : Cells Z | ((insert z (range seq)) ∩ openCell j.1 j.2).Nonempty} := by
    rintro _ ⟨n, rfl⟩
    exact ⟨seq n, mem_insert_of_mem _ (mem_range_self n), (hp n (used n)).2.2⟩
  exact (Set.infinite_range_of_injective hinj) (hfinite.subset hsub)

end MetricCW

private abbrev LiftedInterval := ULift.{u} ↑unitInterval

private def vertex (b : Bool) : LiftedInterval.{u} :=
  ULift.up (if b then 1 else 0)

private def vertexMap (b : Bool) : PartialEquiv (Fin 0 → ℝ) LiftedInterval.{u} where
  toFun := fun _ => vertex b
  invFun := fun _ => 0
  source := ball 0 1
  target := {vertex b}
  map_source' := fun _ _ => rfl
  map_target' := fun _ _ => by simp
  left_inv' := fun _ _ => Subsingleton.elim _ _
  right_inv' := fun _ hx => hx.symm

private noncomputable def edgeValue (t : Fin 1 → ℝ) : LiftedInterval.{u} :=
  ULift.up (projIcc 0 1 zero_le_one ((t 0 + 1) / 2))

private theorem edgeValue_val {t : Fin 1 → ℝ} (ht : |t 0| ≤ 1) :
    (edgeValue t : LiftedInterval.{u}).down.val = (t 0 + 1) / 2 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp ht
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩)

private theorem edge_abs (t : Fin 1 → ℝ) : ‖t‖ = |t 0| := by
  simp [Pi.norm_def]

private noncomputable def edgeInverse (y : LiftedInterval.{u}) : Fin 1 → ℝ :=
  fun _ => 2 * y.down.val - 1

private theorem edgeInverse_mem_closedBall (y : LiftedInterval.{u}) :
    edgeInverse y ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
  rw [mem_closedBall_zero_iff, edge_abs, abs_le]
  have hy := y.down.property
  exact ⟨by dsimp [edgeInverse]; linarith [hy.1], by dsimp [edgeInverse]; linarith [hy.2]⟩

private theorem edgeValue_inverse (y : LiftedInterval.{u}) :
    edgeValue (edgeInverse y) = y := by
  apply ULift.ext
  apply Subtype.ext
  have h := edgeInverse_mem_closedBall y
  rw [mem_closedBall_zero_iff, edge_abs] at h
  rw [edgeValue_val h]
  dsimp [edgeInverse]
  ring

private noncomputable def edgeMap : PartialEquiv (Fin 1 → ℝ) LiftedInterval.{u} where
  toFun := edgeValue
  invFun := edgeInverse
  source := ball 0 1
  target := {y | y.down.val ∈ Ioo (0 : ℝ) 1}
  map_source' := by
    intro t ht
    rw [mem_ball_zero_iff, edge_abs, abs_lt] at ht
    change (edgeValue t : LiftedInterval.{u}).down.val ∈ Ioo (0 : ℝ) 1
    rw [edgeValue_val (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  map_target' := by
    intro y hy
    change y.down.val ∈ Ioo (0 : ℝ) 1 at hy
    rw [mem_ball_zero_iff, edge_abs, abs_lt]
    exact ⟨by dsimp [edgeInverse]; linarith [hy.1],
      by dsimp [edgeInverse]; linarith [hy.2]⟩
  left_inv' := by
    intro t ht
    rw [mem_ball_zero_iff, edge_abs] at ht
    funext i
    rw [show i = 0 from Subsingleton.elim _ _]
    change 2 * (edgeValue t : LiftedInterval.{u}).down.val - 1 = t 0
    rw [edgeValue_val ht.le]
    ring
  right_inv' := fun y _ => edgeValue_inverse y

private def intervalCells : ℕ → Type u
  | 0 => ULift Bool
  | 1 => PUnit
  | _ + 2 => PEmpty

private noncomputable def intervalChar :
    (n : ℕ) → intervalCells.{u} n → PartialEquiv (Fin n → ℝ) LiftedInterval.{u}
  | 0, i => vertexMap i.down
  | 1, _ => edgeMap
  | _ + 2, i => i.elim

private theorem intervalCells_eventually_empty : ∀ᶠ n in atTop, IsEmpty (intervalCells.{u} n) := by
  rw [eventually_atTop]
  refine ⟨2, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact inferInstanceAs (IsEmpty PEmpty)

private theorem intervalCells_finite (n : ℕ) : Finite (intervalCells.{u} n) := by
  rcases n with _ | _ | _
  · exact inferInstanceAs (Finite (ULift Bool))
  · exact inferInstanceAs (Finite PUnit)
  · exact inferInstanceAs (Finite PEmpty)

private theorem vertex_not_interior (b : Bool) : vertex b ∉ (edgeMap.{u}).target := by
  cases b <;> simp [vertex, edgeMap]

private theorem edge_closedCell_onto (y : LiftedInterval.{u}) :
    y ∈ edgeMap '' closedBall (0 : Fin 1 → ℝ) 1 :=
  ⟨edgeInverse y, edgeInverse_mem_closedBall y, edgeValue_inverse y⟩

private noncomputable abbrev intervalCW : CWComplex (univ : Set LiftedInterval.{u}) :=
  CWComplex.mkFinite univ intervalCells intervalChar intervalCells_eventually_empty
    intervalCells_finite
    (by
      rintro (_ | _ | n) i
      · rfl
      · rfl
      · exact i.elim)
    (by
      rintro (_ | _ | n) i
      · exact continuousOn_const
      · exact (continuous_uliftUp.comp (continuous_projIcc.comp (by fun_prop))).continuousOn
      · exact i.elim)
    (by
      rintro (_ | _ | n) i
      · exact continuousOn_const
      · exact (continuous_pi fun _ =>
          (continuous_const.mul (continuous_subtype_val.comp continuous_uliftDown)).sub
            continuous_const).continuousOn
      · exact i.elim)
    (by
      have hvertex (b : Bool) :
          Disjoint ((vertexMap b : PartialEquiv _ LiftedInterval.{u}) '' ball 0 1)
            (edgeMap '' ball 0 1) := by
        refine disjoint_left.mpr ?_
        rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, he⟩
        apply vertex_not_interior b
        change edgeMap s = vertex b at he
        rw [← he]
        exact edgeMap.map_source hs
      rintro ⟨(_ | _ | n), i⟩ _ ⟨(_ | _ | m), j⟩ _ hne
      · refine disjoint_left.mpr ?_
        rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
        apply hne
        have hb : i.down = j.down := by
          change vertex j.down = (vertex i.down : LiftedInterval.{u}) at h
          cases hi : i.down <;> cases hj : j.down <;> simp_all [vertex]
        cases i
        cases j
        cases hb
        rfl
      · exact hvertex i.down
      · exact j.elim
      · exact (hvertex j.down).symm
      · exact (hne (by congr)).elim
      · exact j.elim
      · exact i.elim
      · exact i.elim
      · exact i.elim)
    (by
      rintro (_ | _ | n) i t ht
      · simp [sphere_eq_empty_of_subsingleton] at ht
      · have hnorm : |t 0| = 1 := by
          rw [mem_sphere_zero_iff_norm] at ht
          exact (edge_abs t).symm.trans ht
        have hend : ∃ b, edgeValue t = (vertex b : LiftedInterval.{u}) := by
          rcases (abs_eq zero_le_one).mp hnorm with he | he
          · refine ⟨true, ?_⟩
            apply ULift.ext
            apply Subtype.ext
            rw [edgeValue_val hnorm.le, he]
            norm_num [vertex]
          · refine ⟨false, ?_⟩
            apply ULift.ext
            apply Subtype.ext
            rw [edgeValue_val hnorm.le, he]
            norm_num [vertex]
        obtain ⟨b, hb⟩ := hend
        exact mem_iUnion₂.mpr ⟨0, zero_lt_one, mem_iUnion.mpr
          ⟨ULift.up b, ⟨0, by simp, hb.symm⟩⟩⟩
      · exact i.elim)
    (by
      apply eq_univ_of_forall
      intro y
      exact mem_iUnion₂.mpr ⟨1, PUnit.unit, edge_closedCell_onto y⟩)

private theorem intervalFinite :
    let _ := intervalCW.{u}
    RelCWComplex.Finite (univ : Set LiftedInterval.{u}) := by
  let _ := intervalCW.{u}
  exact { eventually_isEmpty_cell := intervalCells_eventually_empty
          finite_cell := intervalCells_finite }

private def intervalMap : C(LiftedInterval.{u}, LiftedInterval.{v}) :=
  ⟨fun x => ULift.up x.down, continuous_uliftUp.comp continuous_uliftDown⟩

private theorem intervalMap_cellular :
    @IsCellular _ _ _ _ _ _ intervalCW.{u} intervalCW.{v} intervalMap.{u,v} := by
  let _ := intervalCW.{u}
  let _ := intervalCW.{v}
  intro n x hx
  cases n with
  | zero =>
    have hx' : x ∈ (skeleton (univ : Set LiftedInterval.{u}) 0 : Set LiftedInterval.{u}) := hx
    obtain ⟨m, hm, i, t, ht, rfl⟩ := CWComplex.mem_skeleton_iff.mp hx'
    have hm' : m = 0 := by
      have h : (m : ℕ∞) ≤ (0 : ℕ∞) := by exact hm
      norm_cast at h
      omega
    subst m
    exact CWComplex.closedCell_subset_skeleton 0 (ULift.up i.down)
      ⟨0, by simp, rfl⟩
  | succ n =>
    have hcell : intervalMap.{u,v} x ∈ closedCell (C := (univ : Set LiftedInterval.{v}))
        1 PUnit.unit := edge_closedCell_onto _
    exact skeleton_mono (by exact_mod_cast Nat.succ_pos n)
      (closedCell_subset_skeleton 1 PUnit.unit hcell)

private abbrev PathPairs := MappingPathSpace intervalMap.{u,v}

private def constantZero : PathPairs.{u,v} :=
  ⟨(ULift.up 0, ContinuousMap.const _ (ULift.up 0)), rfl⟩

private noncomputable def ramp (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (τ : ↑unitInterval) (hτ : 0 < τ.val) : PathPairs.{u,v} := by
  let f (t : ↑unitInterval) : ℝ := a * min 1 (t.val / τ.val)
  have nonneg (t : ↑unitInterval) : 0 ≤ f t :=
    mul_nonneg ha (le_min zero_le_one (div_nonneg t.property.1 hτ.le))
  have leAmplitude (t : ↑unitInterval) : f t ≤ a := by
    exact mul_le_of_le_one_right ha (min_le_left _ _)
  have hf : Continuous f := by dsimp [f]; fun_prop
  let path : C(↑unitInterval, LiftedInterval.{v}) :=
    ⟨fun t => ULift.up ⟨f t, nonneg t, (leAmplitude t).trans ha'⟩,
      continuous_uliftUp.comp (hf.subtype_mk _)⟩
  refine ⟨(ULift.up 0, path), ?_⟩
  apply ULift.ext
  apply Subtype.ext
  change f 0 = 0
  simp [f]

/-- A compact family of paths has uniformly small variation at the initial time. -/
private theorem no_compact_nhds_constantZero :
    ¬ ∃ K : Set PathPairs.{u,v}, IsCompact K ∧ K ∈ 𝓝 constantZero.{u,v} := by
  rintro ⟨K, hK, hKn⟩
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.mp hKn
  let a := min (r / 2) (1 / 2)
  have ha : 0 < a := lt_min (by linarith) (by norm_num)
  have ha1 : a ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have har : a < r := (min_le_left _ _).trans_lt (by linarith)
  let ev (p : PathPairs.{u,v} × ↑unitInterval) : ℝ := (p.1.val.2 p.2).down.val
  let start (p : PathPairs.{u,v} × ↑unitInterval) : ℝ := (p.1.val.2 0).down.val
  have hproj : Continuous (fun p : PathPairs.{u,v} × ↑unitInterval => p.1.val.2) :=
    (continuous_snd.comp continuous_subtype_val).comp continuous_fst
  have hev : Continuous ev :=
    continuous_subtype_val.comp
      (continuous_uliftDown.comp (continuous_eval.comp (hproj.prodMk continuous_snd)))
  have hstart : Continuous start :=
    continuous_subtype_val.comp
      (continuous_uliftDown.comp ((continuous_eval_const 0).comp hproj))
  let V := {p | ev p - start p < a}
  have hV : IsOpen V := isOpen_lt (hev.sub hstart) continuous_const
  have hKV : K ×ˢ ({0} : Set ↑unitInterval) ⊆ V := by
    rintro ⟨p, τ⟩ ⟨hp, hτ⟩
    have hτ' : τ = 0 := hτ
    subst τ
    simpa [V, ev, start] using ha
  obtain ⟨U, W, _, hW, hKU, h0W, hUW⟩ :=
    generalized_tube_lemma hK isCompact_singleton hV hKV
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds (h0W (mem_singleton 0)))
  let t : ℝ := min (δ / 2) (1 / 2)
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  let τ : ↑unitInterval := ⟨t, ht.le, (min_le_right _ _).trans (by norm_num)⟩
  have hτW : τ ∈ W := hδW (by
    change |t - 0| < δ
    rw [sub_zero, abs_of_pos ht]
    exact (min_le_left _ _).trans_lt (by linarith))
  let p : PathPairs.{u,v} := ramp a ha.le ha1 τ ht
  have hpK : p ∈ K := hrK (by
    change dist p.val constantZero.{u,v}.val < r
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · change dist (ULift.up (0 : ↑unitInterval) : LiftedInterval.{u}) (ULift.up 0) < r
      simpa only [dist_self] using hr
    apply lt_of_le_of_lt _ har
    apply (ContinuousMap.dist_le ha.le).2
    intro s
    change |a * min 1 (s.val / t) - 0| ≤ a
    rw [sub_zero, abs_of_nonneg (mul_nonneg ha.le
      (le_min zero_le_one (div_nonneg s.property.1 ht.le)))]
    exact mul_le_of_le_one_right ha.le (min_le_left _ _))
  have hpVal : ev (p, τ) - start (p, τ) < a := hUW (mk_mem_prod (hKU hpK) hτW)
  change a * min 1 (t / t) - a * min 1 ((0 : ℝ) / t) < a at hpVal
  simp [div_self ht.ne'] at hpVal

private theorem interval_counterexample : ¬ (type_of% @OMA.S_mo_137614.main.{u,v}) := by
  intro claim
  let _ : CWComplex (univ : Set LiftedInterval.{u}) := intervalCW
  let _ : CWComplex (univ : Set LiftedInterval.{v}) := intervalCW
  let _ : RelCWComplex.Finite (univ : Set LiftedInterval.{u}) := intervalFinite
  let _ : RelCWComplex.Finite (univ : Set LiftedInterval.{v}) := intervalFinite
  obtain ⟨cw⟩ := claim LiftedInterval.{u} LiftedInterval.{v} intervalMap intervalMap_cellular
  let _ := cw
  exact no_compact_nhds_constantZero (exists_compact_nhds constantZero)

end OMA.Mo137614

open OMA.Mo137614 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137614.main) :=
  interval_counterexample
