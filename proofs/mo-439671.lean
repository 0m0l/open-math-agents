import OMAStatements.S_mo_439671

open OMA.S_mo_439671
open Set

namespace OMA.P_mo_439671

theorem lc_iff {B H : Type*} [TopologicalSpace B] [TopologicalSpace H]
    [DiscreteTopology H] (f : B → H) (U : Set B) :
    LocallyConstantOn f U ↔ ContinuousOn f U := by
  rw [LocallyConstantOn, IsLocallyConstant.iff_continuous,
    continuousOn_iff_continuous_restrict]
  rfl

theorem flat_frame {B H ι : Type*} [TopologicalSpace B] [Group H]
    [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]
    (E : ParallelAtlas B H ι) (b : B) :
    ∃ f : B → H, ∀ i, LocallyConstantOn (frameInChart E f i) (E.baseSet i) := by
  letI : TopologicalSpace H := ⊥
  letI : DiscreteTopology H := discreteTopology_bot H
  let Z : FiberBundleCore ι B H :=
    { baseSet := E.baseSet
      isOpen_baseSet := E.isOpen_baseSet
      indexAt := E.indexAt
      mem_baseSet_at := E.mem_baseSet_at
      coordChange := fun i j x h => E.transition i j x * h
      coordChange_self := by
        intro i x hx v
        rw [E.transition_self i x hx, one_mul]
      coordChange_comp := by
        intro i j k x hx v
        rw [← mul_assoc, E.transition_comp i j k x hx.1.1 hx.1.2 hx.2]
      continuousOn_coordChange := by
        intro i j
        have h := (lc_iff _ _).mp (E.locallyConstant_transition i j)
        exact (h.comp continuousOn_fst (fun p hp => hp.1)).mul continuousOn_snd }
  have hc : IsCoveringMap Z.proj :=
    IsFiberBundle.isCoveringMap fun x => ⟨Z.localTriv (Z.indexAt x), Z.mem_baseSet_at x⟩
  obtain ⟨F, ⟨_, hF⟩, _⟩ :=
    hc.existsUnique_continuousMap_lifts (ContinuousMap.id B) b
      (⟨b, (1 : H)⟩ : Z.TotalSpace) rfl
  have hproj (x : B) : Z.proj (F x) = x := congrFun hF x
  let f : B → H := fun x => (F x).2
  refine ⟨f, fun i => (lc_iff _ _).mpr ?_⟩
  have h := (Z.localTriv i).continuousOn_toFun.comp F.continuous.continuousOn
    (fun x hx => by
      rw [(Z.localTriv i).source_eq]
      change Z.proj (F x) ∈ E.baseSet i
      rwa [hproj x])
  refine h.snd.congr ?_
  intro x hx
  change E.transition (E.indexAt x) i x * f x =
    E.transition (E.indexAt (Z.proj (F x))) i (Z.proj (F x)) * f x
  rw [hproj x]

theorem continuous_rotate {d : ℕ} (g : SpecialOrthogonal d) :
    Continuous (rotate g) := by
  apply Continuous.subtype_mk
  exact (rotationIsometry g).continuous.comp continuous_subtype_val

theorem rotate_origin {d : ℕ} (g : SpecialOrthogonal d)
    (o : Ball d) (ho : o.val = 0) : rotate g o = o := by
  apply Subtype.ext
  change rotationIsometry g o.val = o.val
  rw [ho, map_zero]

theorem equiv {d : ℕ} {G : Subgroup (SpecialOrthogonal d)}
    {H ι : Type*} [Group H] {E : ParallelAtlas (Ball d) H ι}
    (a : InvariantAction G E) : EquivariantTrivialization a := by
  let o : Ball d := ⟨0, by simp⟩
  letI : ContractibleSpace (Ball d) := (convex_ball (0 : Ambient d) 1).contractibleSpace
    ⟨0, o.property⟩
  letI : LocallyPathConnectedSpace (Ball d) := Metric.isOpen_ball.locallyPathConnectedSpace
  obtain ⟨f, hf⟩ := flat_frame E o
  letI : TopologicalSpace H := ⊥
  letI : DiscreteTopology H := discreteTopology_bot H
  let D (g : G) (x : Ball d) : H := (f (rotate g.val x))⁻¹ * a.fiberMap g x * f x
  have hD (g : G) : IsLocallyConstant (D g) := by
    apply (IsLocallyConstant.iff_continuous _).mpr
    let U (p : ι × ι) := E.baseSet p.1 ∩ (rotate g.val) ⁻¹' E.baseSet p.2
    have hopen (p) : IsOpen (U p) :=
      (E.isOpen_baseSet _).inter ((E.isOpen_baseSet _).preimage (continuous_rotate g.val))
    have hcover : ⋃ p, U p = univ := by
      apply eq_univ_of_forall
      intro x
      exact mem_iUnion.mpr ⟨(E.indexAt x, E.indexAt (rotate g.val x)),
        E.mem_baseSet_at x, E.mem_baseSet_at _⟩
    apply continuous_of_continuousOn_iUnion_of_isOpen _ hopen hcover
    intro p
    have h1 := ((lc_iff _ _).mp (hf p.1)).mono (fun x hx => hx.1 : U p ⊆ E.baseSet p.1)
    have h2 := ((lc_iff _ _).mp (hf p.2)).comp (continuous_rotate g.val).continuousOn
      (fun x hx => hx.2 : MapsTo (rotate g.val) (U p) (E.baseSet p.2))
    have h3 := (lc_iff _ _).mp (a.preserves_connection g p.1 p.2)
    refine ((h2.inv.mul h3).mul h1).congr ?_
    intro x hx
    dsimp [D, frameInChart, actionInCharts, Function.comp_def]
    group
  have heq (g : G) (x : Ball d) : D g x = D g o :=
    (hD g).apply_eq_of_preconnectedSpace x o
  have ho (g : G) : rotate g.val o = o := rotate_origin _ o rfl
  have hDo (g : G) : D g o = (f o)⁻¹ * a.fiberMap g o * f o := by
    dsimp [D]
    rw [ho]
  let ρ : G →* H :=
    { toFun := fun g => D g o
      map_one' := by rw [hDo, a.one_fiberMap]; group
      map_mul' := by
        intro g h
        change D (g * h) o = D g o * D h o
        rw [hDo, hDo, hDo, a.mul_fiberMap, ho]
        group }
  refine ⟨ρ, f, hf, fun g x => ?_⟩
  change a.fiberMap g x * f x = f (rotate g.val x) * D g o
  rw [← heq g x]
  dsimp [D]
  group

end OMA.P_mo_439671

theorem OMA.solution : type_of% @OMA.S_mo_439671.main := by
  intro d G _
  constructor <;> intro r ι E a <;> exact OMA.P_mo_439671.equiv a
