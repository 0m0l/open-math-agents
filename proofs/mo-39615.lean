import OMAStatements.S_mo_39615

open CategoryTheory CategoryTheory.Limits Topology
open OMA.S_mo_39615

namespace OMA.Mo39615

universe u

noncomputable abbrev cylLeft {X Y : TopCat.{u}} (f : X ⟶ Y) :
    TopCat.of (X × unitInterval) ⟶ mappingCylinder f :=
  pushout.inl (intervalInclusion X 1) f

noncomputable abbrev cylRight {X Y : TopCat.{u}} (f : X ⟶ Y) :
    Y ⟶ mappingCylinder f :=
  pushout.inr (intervalInclusion X 1) f

theorem cyl_attach {X Y : TopCat.{u}} (f : X ⟶ Y) (x : X) :
    cylLeft f (x, 1) = cylRight f (f x) :=
  ConcreteCategory.congr_hom (pushout.condition (f := intervalInclusion X 1) (g := f)) x

noncomputable def cylDesc {X Y W : TopCat.{u}} {f : X ⟶ Y}
    (l : TopCat.of (X × unitInterval) ⟶ W) (r : Y ⟶ W)
    (h : ∀ x : X, l (x, 1) = r (f x)) : mappingCylinder f ⟶ W :=
  pushout.desc l r (TopCat.ext h)

theorem cylDesc_left {X Y W : TopCat.{u}} {f : X ⟶ Y}
    (l : TopCat.of (X × unitInterval) ⟶ W) (r : Y ⟶ W)
    (h : ∀ x : X, l (x, 1) = r (f x)) (x : X × unitInterval) :
    cylDesc l r h (cylLeft f x) = l x :=
  ConcreteCategory.congr_hom (pushout.inl_desc l r (TopCat.ext h)) x

theorem cylDesc_right {X Y W : TopCat.{u}} {f : X ⟶ Y}
    (l : TopCat.of (X × unitInterval) ⟶ W) (r : Y ⟶ W)
    (h : ∀ x : X, l (x, 1) = r (f x)) (y : Y) :
    cylDesc l r h (cylRight f y) = r y :=
  ConcreteCategory.congr_hom (pushout.inr_desc l r (TopCat.ext h)) y

theorem cyl_cases {X Y : TopCat.{u}} (f : X ⟶ Y) (z : mappingCylinder f) :
    (∃ x : X × unitInterval, cylLeft f x = z) ∨ ∃ y : Y, cylRight f y = z := by
  let k : TopCat.of ((X × unitInterval) ⊕ Y) ⟶ mappingCylinder f :=
    TopCat.ofHom ⟨Sum.elim (cylLeft f) (cylRight f),
      continuous_sum_dom.mpr ⟨(cylLeft f).hom.continuous, (cylRight f).hom.continuous⟩⟩
  have he : Epi k := by
    constructor
    intro W a b hab
    apply pushout.hom_ext
    · exact TopCat.ext (fun x => ConcreteCategory.congr_hom hab (Sum.inl x))
    · exact TopCat.ext (fun y => ConcreteCategory.congr_hom hab (Sum.inr y))
  obtain ⟨x | y, h⟩ := (TopCat.epi_iff_surjective k).mp he z
  · exact Or.inl ⟨x, h⟩
  · exact Or.inr ⟨y, h⟩

abbrev Branch := ULift.{u} ℕ
abbrev Fiber := Branch.{u} → ℕ
abbrev point : PUnit.{u+1} := PUnit.unit

def baseMap : TopCat.of Branch.{u} ⟶ TopCat.of PUnit.{u+1} :=
  TopCat.ofHom (ContinuousMap.const _ point)

def totalMap : TopCat.of (Branch.{u} × Fiber.{u}) ⟶ TopCat.of Fiber.{u} :=
  TopCat.ofHom ContinuousMap.snd

def domainProj : TopCat.of (Branch.{u} × Fiber.{u}) ⟶ TopCat.of Branch.{u} :=
  TopCat.ofHom ContinuousMap.fst

def bottomProj : TopCat.of Fiber.{u} ⟶ TopCat.of PUnit.{u+1} :=
  TopCat.ofHom (ContinuousMap.const _ point)

theorem pullbackSquare :
    IsPullback totalMap.{u} domainProj.{u} bottomProj.{u} baseMap.{u} := by
  let eq : totalMap.{u} ≫ bottomProj.{u} = domainProj.{u} ≫ baseMap.{u} := rfl
  refine ⟨⟨eq⟩, ⟨PullbackCone.IsLimit.mk eq (fun s =>
    TopCat.ofHom (s.snd.hom.prodMk s.fst.hom)) ?_ ?_ ?_⟩⟩
  · intro s
    exact TopCat.ext (fun _ => rfl)
  · intro s
    exact TopCat.ext (fun _ => rfl)
  · intro s m hf hg
    apply TopCat.ext
    intro x
    exact Prod.ext (ConcreteCategory.congr_hom hg x) (ConcreteCategory.congr_hom hf x)

noncomputable abbrev BaseCyl := mappingCylinder baseMap.{u}
noncomputable abbrev TotalCyl := mappingCylinder totalMap.{u}

noncomputable def vertex : BaseCyl.{u} := cylRight baseMap point

noncomputable def comparison : TotalCyl.{u} ⟶ BaseCyl.{u} :=
  mappingCylinderMap pullbackSquare.toCommSq

theorem comparison_left (n : Branch.{u}) (a : Fiber.{u}) (t : unitInterval) :
    comparison (cylLeft totalMap ((n, a), t)) = cylLeft baseMap (n, t) := by
  unfold comparison mappingCylinderMap pushout.map
  exact ConcreteCategory.congr_hom
    (pushout.inl_desc (f := intervalInclusion (TopCat.of (Branch.{u} × Fiber.{u})) 1)
      (g := totalMap) (intervalProductMap domainProj ≫ cylLeft baseMap)
      (bottomProj ≫ cylRight baseMap) _) ((n, a), t)

theorem comparison_right (a : Fiber.{u}) :
    comparison (cylRight totalMap a) = vertex := by
  unfold comparison mappingCylinderMap pushout.map vertex
  exact ConcreteCategory.congr_hom
    (pushout.inr_desc (f := intervalInclusion (TopCat.of (Branch.{u} × Fiber.{u})) 1)
      (g := totalMap) (intervalProductMap domainProj ≫ cylLeft baseMap)
      (bottomProj ≫ cylRight baseMap) _) a

theorem projection_fibration (A F : TopCat.{u}) :
    IsHurewiczFibration (TopCat.ofHom (X := A × F) (Y := A) ContinuousMap.fst) := by
  intro Z
  constructor
  intro e h sq
  let k : TopCat.of (Z × unitInterval) ⟶ TopCat.of (A × F) :=
    TopCat.ofHom (h.hom.prodMk
      (ContinuousMap.snd.comp (e.hom.comp ContinuousMap.fst)))
  refine ⟨⟨⟨k, TopCat.ext (fun z => ?_), TopCat.ext (fun _ => rfl)⟩⟩⟩
  exact Prod.ext (ConcreteCategory.congr_hom sq.w.symm z) rfl

theorem bottom_fibration : IsHurewiczFibration bottomProj.{u} := by
  intro Z
  constructor
  intro e h sq
  let k : TopCat.of (Z × unitInterval) ⟶ TopCat.of Fiber.{u} :=
    TopCat.ofHom (e.hom.comp ContinuousMap.fst)
  exact ⟨⟨⟨k, TopCat.ext (fun _ => rfl), TopCat.ext (fun _ => Subsingleton.elim _ _)⟩⟩⟩

def shrinkTime (t s : unitInterval) : unitInterval :=
  ⟨1 - (1 - (t : ℝ)) * (s : ℝ), by
    have ht : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr (unitInterval.le_one t)
    have ht' : 1 - (t : ℝ) ≤ 1 := by linarith [unitInterval.nonneg t]
    exact ⟨sub_nonneg.mpr (mul_le_one₀ ht' (unitInterval.nonneg s) (unitInterval.le_one s)),
      sub_le_self _ (mul_nonneg ht (unitInterval.nonneg s))⟩⟩

theorem shrinkTime_start (t : unitInterval) : shrinkTime t 0 = 1 :=
  Subtype.ext (by change 1 - (1 - (t : ℝ)) * 0 = 1; ring)

theorem shrinkTime_end (t : unitInterval) : shrinkTime t 1 = t :=
  Subtype.ext (by change 1 - (1 - (t : ℝ)) * 1 = t; ring)

theorem shrinkTime_vertex (s : unitInterval) : shrinkTime 1 s = 1 :=
  Subtype.ext (by change 1 - (1 - (1 : ℝ)) * ↑s = 1; ring)

-- The compact-open path space lets the contraction descend through the pushout.
noncomputable def branchPaths : TopCat.of (Branch.{u} × unitInterval) ⟶
    TopCat.of C(unitInterval, BaseCyl.{u}) :=
  TopCat.ofHom (ContinuousMap.curry
    ⟨fun x => cylLeft baseMap (x.1.1, shrinkTime x.1.2 x.2), by
      apply (cylLeft baseMap).hom.continuous.comp
      apply (continuous_fst.comp continuous_fst).prodMk
      exact (continuous_const.sub
        ((continuous_const.sub (continuous_subtype_val.comp
          (continuous_snd.comp continuous_fst))).mul
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩)

noncomputable def vertexPath : TopCat.of PUnit.{u+1} ⟶
    TopCat.of C(unitInterval, BaseCyl.{u}) :=
  TopCat.ofHom (ContinuousMap.const _ (ContinuousMap.const _ vertex))

theorem branchPaths_attach (n : Branch.{u}) :
    branchPaths (n, 1) = vertexPath (baseMap n) := by
  ext s
  change cylLeft baseMap (n, shrinkTime 1 s) = vertex
  rw [shrinkTime_vertex]
  exact cyl_attach baseMap n

noncomputable def paths : BaseCyl.{u} ⟶ TopCat.of C(unitInterval, BaseCyl.{u}) :=
  cylDesc branchPaths vertexPath branchPaths_attach

theorem paths_left (n : Branch.{u}) (t s : unitInterval) :
    paths (cylLeft baseMap (n, t)) s = cylLeft baseMap (n, shrinkTime t s) := by
  rw [paths, cylDesc_left]
  rfl

theorem paths_right (b : PUnit.{u+1}) (s : unitInterval) :
    paths (cylRight baseMap b) s = vertex := by
  rw [paths, cylDesc_right]
  rfl

theorem paths_start (z : BaseCyl.{u}) : paths z 0 = vertex := by
  rcases cyl_cases baseMap z with ⟨⟨n, t⟩, rfl⟩ | ⟨b, rfl⟩
  · rw [paths_left, shrinkTime_start]
    exact cyl_attach baseMap n
  · exact paths_right b 0

theorem paths_end (z : BaseCyl.{u}) : paths z 1 = z := by
  rcases cyl_cases baseMap z with ⟨⟨n, t⟩, rfl⟩ | ⟨b, rfl⟩
  · rw [paths_left, shrinkTime_end]
  · cases b
    exact paths_right point 1

noncomputable abbrev TestSpace := TopCat.of (Fiber.{u} × BaseCyl.{u})

noncomputable def initialMap : TestSpace.{u} ⟶ TotalCyl.{u} :=
  TopCat.ofHom ((cylRight totalMap).hom.comp ContinuousMap.fst)

noncomputable def homotopy : TopCat.of (TestSpace.{u} × unitInterval) ⟶ BaseCyl.{u} :=
  TopCat.ofHom ⟨fun x => paths x.1.2 x.2,
    (paths.hom.continuous.comp (continuous_snd.comp continuous_fst)).eval continuous_snd⟩

theorem testSquare : CommSq initialMap.{u} (intervalInclusion TestSpace.{u} 0)
    comparison.{u} homotopy.{u} :=
  ⟨TopCat.ext (fun z => (comparison_right z.1).trans (paths_start z.2).symm)⟩

noncomputable def fiberCoordinate : TotalCyl.{u} ⟶ TopCat.of Fiber.{u} :=
  cylDesc (TopCat.ofHom (ContinuousMap.snd.comp ContinuousMap.fst))
    (𝟙 _) (fun _ => rfl)

theorem fiberCoordinate_left (n : Branch.{u}) (a : Fiber.{u}) (t : unitInterval) :
    fiberCoordinate (cylLeft totalMap ((n, a), t)) = a := by
  exact cylDesc_left (f := totalMap)
    (TopCat.ofHom (ContinuousMap.snd.comp ContinuousMap.fst)) (𝟙 _) (fun _ => rfl) ((n, a), t)

theorem fiberCoordinate_right (a : Fiber.{u}) :
    fiberCoordinate (cylRight totalMap a) = a := by
  exact cylDesc_right (f := totalMap)
    (TopCat.ofHom (ContinuousMap.snd.comp ContinuousMap.fst)) (𝟙 _) (fun _ => rfl) a

-- Each natural-valued coordinate of a path in the fiber is constant.
theorem lift_fiber (L : TopCat.of (TestSpace.{u} × unitInterval) ⟶ TotalCyl.{u})
    (hL : intervalInclusion TestSpace.{u} 0 ≫ L = initialMap.{u}) (z : TestSpace.{u}) :
    fiberCoordinate (L (z, 1)) = z.1 := by
  funext n
  let v : unitInterval → ℕ := fun t => fiberCoordinate (L (z, t)) n
  have hv : Continuous v :=
    (continuous_apply n).comp (fiberCoordinate.hom.continuous.comp
      (L.hom.continuous.comp (continuous_const.prodMk continuous_id)))
  have heq : v 1 = v 0 := (isConnected_range hv).isPreconnected.subsingleton
    (Set.mem_range_self 1) (Set.mem_range_self 0)
  change v 1 = z.1 n
  rw [heq]
  change fiberCoordinate (L (z, 0)) n = z.1 n
  have hstart : L (z, 0) = cylRight totalMap z.1 := ConcreteCategory.congr_hom hL z
  rw [hstart, fiberCoordinate_right]

noncomputable def weightedDepth {X Y : TopCat.{u}} (f : X ⟶ Y) (w : C(X, ℝ)) :
    mappingCylinder f ⟶ TopCat.of (ULift.{u} ℝ) :=
  cylDesc
    (TopCat.ofHom ⟨fun x => ULift.up ((1 - (x.2 : ℝ)) * w x.1),
      continuous_uliftUp.comp ((continuous_const.sub
        (continuous_subtype_val.comp continuous_snd)).mul (w.continuous.comp continuous_fst))⟩)
    (TopCat.ofHom (ContinuousMap.const _ (ULift.up 0)))
    (fun x => by
      change ULift.up ((1 - (1 : ℝ)) * w x) = ULift.up 0
      rw [sub_self, zero_mul])

theorem weightedDepth_left {X Y : TopCat.{u}} (f : X ⟶ Y) (w : C(X, ℝ))
    (x : X) (t : unitInterval) :
    (weightedDepth f w (cylLeft f (x, t))).down = (1 - (t : ℝ)) * w x := by
  rw [weightedDepth, cylDesc_left]
  rfl

theorem weightedDepth_right {X Y : TopCat.{u}} (f : X ⟶ Y) (w : C(X, ℝ)) (y : Y) :
    (weightedDepth f w (cylRight f y)).down = 0 := by
  rw [weightedDepth, cylDesc_right]
  rfl

def branchWeight (n : Branch.{u}) : C(Branch.{u}, ℝ) :=
  ⟨fun k => if k = n then 1 else 0, continuous_of_discreteTopology⟩

theorem point_over_branch (z : TotalCyl.{u}) (n : Branch.{u}) (a : Fiber.{u})
    (t : unitInterval) (ht : (t : ℝ) < 1)
    (hb : comparison z = cylLeft baseMap (n, t))
    (ha : fiberCoordinate z = a) :
    z = cylLeft totalMap ((n, a), t) := by
  have hd := congrArg (fun x : BaseCyl.{u} => (weightedDepth baseMap (branchWeight n) x).down) hb
  rcases cyl_cases totalMap z with ⟨⟨⟨k, b⟩, s⟩, rfl⟩ | ⟨b, rfl⟩
  · rw [fiberCoordinate_left] at ha
    subst b
    change (weightedDepth baseMap (branchWeight n) (comparison (cylLeft totalMap ((k, a), s)))).down =
      (weightedDepth baseMap (branchWeight n) (cylLeft baseMap (n, t))).down at hd
    rw [comparison_left, weightedDepth_left, weightedDepth_left] at hd
    by_cases hkn : k = n
    · subst k
      simp [branchWeight] at hd
      have hst : s = t := Subtype.ext (by linarith)
      rw [hst]
    · simp [branchWeight, hkn] at hd
      linarith
  · change (weightedDepth baseMap (branchWeight n) (comparison (cylRight totalMap b))).down =
      (weightedDepth baseMap (branchWeight n) (cylLeft baseMap (n, t))).down at hd
    rw [comparison_right, vertex, weightedDepth_right, weightedDepth_left] at hd
    simp [branchWeight] at hd
    linarith

noncomputable def evaluationWeight : C(Branch.{u} × Fiber.{u}, ℝ) :=
  ⟨fun x => (x.2 x.1 : ℝ), by
    have hc : Continuous (fun x : Branch.{u} × Fiber.{u} => x.2 x.1) := by
      rw [continuous_iff_continuousAt]
      intro x
      have hn : ∀ᶠ y : Branch.{u} × Fiber.{u} in 𝓝 x, y.1 = x.1 :=
        continuous_fst.continuousAt.eventually_mem
          ((isOpen_discrete {x.1}).mem_nhds (Set.mem_singleton x.1))
      exact ((continuous_apply x.1).comp continuous_snd).continuousAt.congr
        (hn.mono (fun y hy => by
          change y.2 x.1 = y.2 y.1
          rw [hy]))
    exact (continuous_of_discreteTopology : Continuous (fun n : ℕ => (n : ℝ))).comp hc⟩

def zeroFiber : Fiber.{u} := fun _ => 0

def spike (n : ℕ) (k : ℕ) : Fiber.{u} := fun i => if i.down = n then k else 0

-- A neighborhood of the zero sequence leaves some coordinate unrestricted.
theorem spikes_in_nhds {U : Set Fiber.{u}} (hU : U ∈ 𝓝 zeroFiber.{u}) :
    ∃ n : ℕ, ∀ k : ℕ, spike n k ∈ U := by
  let tail : Filter (ℕ × ℕ) := Filter.atTop ×ˢ ⊤
  have ht : Filter.Tendsto (fun nk : ℕ × ℕ => spike nk.1 nk.2) tail (𝓝 zeroFiber.{u}) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have he : (fun nk : ℕ × ℕ => spike nk.1 nk.2 i) =ᶠ[tail] (fun _ => 0) := by
      apply Filter.mem_prod_iff.mpr
      refine ⟨{n | i.down < n}, Filter.eventually_atTop.mpr ⟨i.down + 1, ?_⟩,
        Set.univ, Filter.univ_mem, ?_⟩
      · intro n hn
        exact hn
      · intro nk hnk
        have hn : i.down < nk.1 := hnk.1
        exact if_neg hn.ne
    exact (Filter.tendsto_congr' he).mpr tendsto_const_nhds
  obtain ⟨S, hS, T, hT, hST⟩ := Filter.mem_prod_iff.mp (ht.eventually_mem hU)
  obtain ⟨n, hn⟩ := Filter.Eventually.exists hS
  have hT' : T = Set.univ := by simpa using hT
  subst T
  refine ⟨n, fun k => ?_⟩
  have hp : (n, k) ∈ S ×ˢ (Set.univ : Set ℕ) := ⟨hn, Set.mem_univ k⟩
  exact hST hp

theorem branch_in_nhds (n : Branch.{u}) {V : Set BaseCyl.{u}} (hV : V ∈ 𝓝 vertex.{u}) :
    ∃ t : unitInterval, (t : ℝ) < 1 ∧ cylLeft baseMap (n, t) ∈ V := by
  have hcont : Continuous (fun t : unitInterval => cylLeft baseMap (n, t)) :=
    (cylLeft baseMap).hom.continuous.comp (continuous_const.prodMk continuous_id)
  have he : cylLeft baseMap (n, 1) = vertex := cyl_attach baseMap n
  have hV' : V ∈ 𝓝 (cylLeft baseMap (n, 1)) := by rwa [he]
  have hpre : (fun t : unitInterval => cylLeft baseMap (n, t)) ⁻¹' V ∈ 𝓝 (1 : unitInterval) :=
    hcont.continuousAt hV'
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  obtain ⟨r, hr, hr'⟩ := exists_between (show max (0 : ℝ) (1 - ε) < 1 by
    exact max_lt (by norm_num) (by linarith))
  refine ⟨⟨r, (le_max_left 0 (1 - ε)).trans hr.le, hr'.le⟩, hr', hball ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
  change |r - 1| < ε
  rw [abs_of_neg (sub_neg.mpr hr')]
  have h := (le_max_right 0 (1 - ε)).trans_lt hr
  linarith

theorem comparison_not_fibration : ¬ IsHurewiczFibration comparison.{u} := by
  intro hf
  obtain ⟨⟨⟨L, hleft, hright⟩⟩⟩ :=
    HasLiftingProperty.sq_hasLift (self := hf TestSpace.{u}) testSquare
  let obs : TestSpace.{u} → ℝ := fun z => (weightedDepth totalMap evaluationWeight (L (z, 1))).down
  have hobs : Continuous obs :=
    continuous_uliftDown.comp ((weightedDepth totalMap evaluationWeight).hom.continuous.comp
      (L.hom.continuous.comp (continuous_id.prodMk continuous_const)))
  let bound : ℝ := obs (zeroFiber, vertex) + 1
  have hbound : obs (zeroFiber, vertex) ∈ Set.Iio bound := by
    change obs (zeroFiber, vertex) < obs (zeroFiber, vertex) + 1
    exact lt_add_of_pos_right _ zero_lt_one
  have hmem : obs ⁻¹' Set.Iio bound ∈ 𝓝 ((zeroFiber, vertex) : TestSpace.{u}) :=
    hobs.continuousAt (isOpen_Iio.mem_nhds hbound)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hmem
  obtain ⟨n, hn⟩ := spikes_in_nhds hU
  let j : Branch.{u} := ⟨n⟩
  obtain ⟨t, ht, htV⟩ := branch_in_nhds j hV
  obtain ⟨k, hk⟩ := exists_nat_gt (bound / (1 - (t : ℝ)))
  let z : TestSpace.{u} := (spike n k, cylLeft baseMap (j, t))
  have hz : obs z < bound := hUV ⟨hn k, htV⟩
  have hbase : comparison (L (z, 1)) = cylLeft baseMap (j, t) :=
    (ConcreteCategory.congr_hom hright (z, 1)).trans
      (paths_end (cylLeft baseMap (j, t)))
  have heq : L (z, 1) = cylLeft totalMap ((j, spike n k), t) :=
    point_over_branch (L (z, 1)) j (spike n k) t ht hbase
      (lift_fiber L hleft z)
  have heval : obs z = (1 - (t : ℝ)) * (k : ℝ) := by
    change (weightedDepth totalMap evaluationWeight (L (z, 1))).down = _
    rw [heq, weightedDepth_left]
    change (1 - (t : ℝ)) * (↑(if n = n then k else 0) : ℝ) = _
    rw [if_pos rfl]
  rw [heval] at hz
  have hlarge := (div_lt_iff₀ (sub_pos.mpr ht)).mp hk
  rw [mul_comm] at hlarge
  exact (not_lt_of_ge hlarge.le) hz

end OMA.Mo39615

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_39615.main) := by
  intro h
  open OMA.Mo39615 in
  exact comparison_not_fibration
    (h _ _ _ _ domainProj bottomProj totalMap baseMap pullbackSquare
      (projection_fibration (TopCat.of Branch) (TopCat.of Fiber)) bottom_fibration)
