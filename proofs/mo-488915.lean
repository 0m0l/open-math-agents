import OMAStatements.S_mo_488915

/- Crux. For all natural numbers d and n, every second-countable d-dimensional
   Hausdorff real Lie group G, every second-countable n-dimensional smooth manifold M
   with an extended metric inducing its topology, every smooth action of G on M
   such that (g, y) ↦ (g • y, y) is proper and y ↦ g • y is an isometry for every
   g in G, and every x in M, the following local product data exist.

   Write K for the stabilizer of x. There exist linear subspaces A and B of Model n
   and a continuous linear equivalence Model n ≃L[ℝ] A × B. There are open sets
   U ⊆ A and S ⊆ B containing zero, maps t : A → G and s : B → M with t 0 = 1
   and s 0 = x, and, for every k in K, a continuous linear equivalence ρ k of B.
   The map s is continuous on S and for every k in K and b in S, ρ k b belongs to S
   and s (ρ k b) = k • s b. There is an open partial homeomorphism Φ from A × B to
   M whose source contains U × S. For all a in U and b in S, Φ (a, b) = t a • s b.
   For every y in M, chartAt y ∘ Φ is differentiable on the subset of U × S
   mapped into the source of chartAt y. There is an open neighborhood V of K in G
   such that for every g in V there exist a in U and k in K with g = t a * k.

   There also exist linear subspaces E of Model d and F of Model n and an open partial
   homeomorphism c from G to E × F with 1 in its source and c 1 = 0. For every y
   in its source, y belongs to K if and only if the second coordinate of c y
   is zero. For every g in G the coordinate expression c ∘ conj g ∘ c.symm
   has an invertible strict derivative at zero.
-/

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped Manifold ContDiff Topology ENNReal
open OMA.S_mo_488915 (Model PrincipalLocus RiemannianVolumeNull)

private def orbitTypeStratum (G : Type*) {M : Type*} [Group G] [MulAction G M]
    (x : M) : Set M :=
  {y | ∃ g : G,
    MulAction.stabilizer G y = (MulAction.stabilizer G x).map (MulAut.conj g).toMonoidHom}

private theorem subgroup_map_conj_mul {G : Type*} [Group G] (H : Subgroup G) (a b : G) :
    (H.map (MulAut.conj b).toMonoidHom).map (MulAut.conj a).toMonoidHom =
      H.map (MulAut.conj (a * b)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext c
  simp [MulAut.conj_apply, mul_assoc]

private theorem subgroup_map_conj_one {G : Type*} [Group G] (H : Subgroup G) :
    H.map (MulAut.conj (1 : G)).toMonoidHom = H := by
  ext g
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  simp [MulAut.conj_apply]

private theorem stratum_eq_of_mem {G M : Type*} [Group G] [MulAction G M] {x y : M}
    (hy : y ∈ orbitTypeStratum G x) : orbitTypeStratum G y = orbitTypeStratum G x := by
  obtain ⟨g, hg⟩ := hy
  ext z
  change (∃ a : G, MulAction.stabilizer G z =
      (MulAction.stabilizer G y).map (MulAut.conj a).toMonoidHom) ↔
    (∃ a : G, MulAction.stabilizer G z =
      (MulAction.stabilizer G x).map (MulAut.conj a).toMonoidHom)
  rw [hg]
  simp only [subgroup_map_conj_mul]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a * g, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a * g⁻¹, by simpa [mul_assoc] using ha⟩

private theorem countable_orbitType_range {G M : Type*}
    [Group G] [TopologicalSpace M] [SecondCountableTopology M] [MulAction G M]
    (hLocal : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∃ g : G,
      MulAction.stabilizer G y ≤ (MulAction.stabilizer G x).map (MulAut.conj g).toMonoidHom)
    (hRigid : ∀ (x : M) (g : G),
      (MulAction.stabilizer G x).map (MulAut.conj g).toMonoidHom ≤ MulAction.stabilizer G x →
      (MulAction.stabilizer G x).map (MulAut.conj g).toMonoidHom = MulAction.stabilizer G x) :
    (range (orbitTypeStratum G (M := M))).Countable := by
  classical
  obtain ⟨B, hBc, _, hB⟩ := TopologicalSpace.exists_countable_basis M
  have hChoose (x : M) : ∃ V : B, x ∈ (V : Set M) ∧ ∀ y ∈ (V : Set M), ∃ g : G,
      MulAction.stabilizer G y ≤ (MulAction.stabilizer G x).map (MulAut.conj g).toMonoidHom := by
    obtain ⟨U, hU, hx, hIncl⟩ := hLocal x
    obtain ⟨V, hVB, hxV, hVU⟩ := hB.exists_subset_of_mem_open hx hU
    exact ⟨⟨V, hVB⟩, hxV, fun y hy ↦ hIncl y (hVU hy)⟩
  choose V hV hx using hChoose
  have hFiber {x y : M} (hxy : V x = V y) : orbitTypeStratum G x = orbitTypeStratum G y := by
    obtain ⟨g, hg⟩ := hx x y (hxy ▸ hV y)
    obtain ⟨k, hk⟩ := hx y x (hxy.symm ▸ hV x)
    have hchain :
        (MulAction.stabilizer G y).map (MulAut.conj k).toMonoidHom ≤
          (MulAction.stabilizer G x).map (MulAut.conj (k * g)).toMonoidHom := by
      rw [← subgroup_map_conj_mul]
      exact Subgroup.map_mono hg
    have hrev := Subgroup.map_mono (f := (MulAut.conj (k * g)⁻¹).toMonoidHom) (hk.trans hchain)
    rw [subgroup_map_conj_mul, inv_mul_cancel, subgroup_map_conj_one] at hrev
    have heq := congrArg (fun H : Subgroup G ↦ H.map (MulAut.conj (k * g)).toMonoidHom)
      (hRigid x (k * g)⁻¹ hrev)
    rw [subgroup_map_conj_mul, mul_inv_cancel, subgroup_map_conj_one] at heq
    have hkEq := le_antisymm hk (hchain.trans_eq heq.symm)
    exact stratum_eq_of_mem ⟨k, hkEq⟩
  let representative (b : B) : Set M :=
    if h : ∃ x, V x = b then orbitTypeStratum G h.choose else ∅
  letI : Countable B := hBc.to_subtype
  refine (countable_range representative).mono ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨V x, ?_⟩
  have h : ∃ y, V y = V x := ⟨x, rfl⟩
  simpa only [representative, dif_pos h] using hFiber h.choose_spec

private structure LocalSliceCoordinates
    {G M : Type*} [Group G] [MulAction G M] [TopologicalSpace M]
    {n : ℕ} [ChartedSpace (Model n) M] (x : M) where
  source : Set (Model n)
  target : Set M
  point : Model n → M
  translate : Model n → G
  constraints : MulAction.stabilizer G x → Model n →L[ℝ] Model n
  open_target : IsOpen target
  mem_target : x ∈ target
  image_source : point '' source = target
  differentiable_chart (a : M) : DifferentiableOn ℝ
    (chartAt (Model n) a ∘ point) (source ∩ point ⁻¹' (chartAt (Model n) a).source)
  stabilizer_iff (v : Model n) (hv : v ∈ source) (g : G) :
    g ∈ MulAction.stabilizer G ((translate v)⁻¹ • point v) ↔
      ∃ hg : g ∈ MulAction.stabilizer G x, constraints ⟨g, hg⟩ v = 0

private theorem LocalSliceCoordinates.subconjugate
    {G M : Type*} [Group G] [MulAction G M] [TopologicalSpace M]
    {n : ℕ} [ChartedSpace (Model n) M] {x : M}
    (L : LocalSliceCoordinates (n := n) (G := G) x) {y : M} (hy : y ∈ L.target) :
    ∃ g : G, MulAction.stabilizer G y ≤ (MulAction.stabilizer G x).map (MulAut.conj g).toMonoidHom := by
  rw [← L.image_source] at hy
  obtain ⟨v, hv, rfl⟩ := hy
  have hi : MulAction.stabilizer G ((L.translate v)⁻¹ • L.point v) ≤ MulAction.stabilizer G x :=
    fun g hg ↦ ((L.stabilizer_iff v hv g).1 hg).choose
  refine ⟨L.translate v, ?_⟩
  have he := MulAction.stabilizer_smul_eq_stabilizer_map_conj (L.translate v)
    ((L.translate v)⁻¹ • L.point v)
  rw [smul_inv_smul] at he
  rw [he]
  exact Subgroup.map_mono hi

private theorem LocalSliceCoordinates.stratum_chart
    {G M : Type*} [Group G] [MulAction G M] [TopologicalSpace M]
    {n : ℕ} [ChartedSpace (Model n) M] {x : M}
    (L : LocalSliceCoordinates (n := n) (G := G) x)
    (hx : x ∉ PrincipalLocus G M)
    (hRigid : ∀ g : G,
      (MulAction.stabilizer G x).map (MulAut.conj g).toMonoidHom ≤ MulAction.stabilizer G x →
      (MulAction.stabilizer G x).map (MulAut.conj g).toMonoidHom = MulAction.stabilizer G x)
    (a : M) (hxa : x ∈ (chartAt (Model n) a).source) :
    ∃ (U : Set M) (P : Submodule ℝ (Model n)) (W : Set (Model n))
      (f : Model n → Model n), IsOpen U ∧ x ∈ U ∧ P ≠ ⊤ ∧ DifferentiableOn ℝ f W ∧
      (chartAt (Model n) a) '' (U ∩ orbitTypeStratum G x) ⊆ f '' (W ∩ (P : Set (Model n))) := by
  let P : Submodule ℝ (Model n) := ⨅ k, (L.constraints k).ker
  have hP (v : Model n) : v ∈ P ↔ ∀ k, L.constraints k v = 0 := by
    simp only [P, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  have hEq (v : Model n) (hv : v ∈ L.source) :
      v ∈ P ↔ MulAction.stabilizer G ((L.translate v)⁻¹ • L.point v) =
        MulAction.stabilizer G x := by
    rw [hP]
    constructor
    · intro h
      ext g
      rw [L.stabilizer_iff v hv]
      exact ⟨fun ⟨hg, _⟩ ↦ hg, fun hg ↦ ⟨hg, h ⟨g, hg⟩⟩⟩
    · intro h k
      have hk : (k : G) ∈ MulAction.stabilizer G ((L.translate v)⁻¹ • L.point v) := by rw [h]; exact k.2
      obtain ⟨hk', hh⟩ := (L.stabilizer_iff v hv k).1 hk
      exact hh
  have hPproper : P ≠ ⊤ := by
    intro ht
    apply hx
    refine ⟨L.target, L.open_target, L.mem_target, ?_⟩
    intro y hy
    rw [← L.image_source] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    have hvP : v ∈ P := ht.ge (Submodule.mem_top)
    have he := MulAction.stabilizer_smul_eq_stabilizer_map_conj (L.translate v)
      ((L.translate v)⁻¹ • L.point v)
    rw [smul_inv_smul, (hEq v hv).1 hvP] at he
    exact ⟨L.translate v, he⟩
  let c := chartAt (Model n) a
  refine ⟨L.target ∩ c.source, P, L.source ∩ L.point ⁻¹' c.source, c ∘ L.point,
    L.open_target.inter c.open_source, ⟨L.mem_target, hxa⟩, hPproper, L.differentiable_chart a, ?_⟩
  rintro _ ⟨y, ⟨⟨hy, hyc⟩, hyT⟩, rfl⟩
  rw [← L.image_source] at hy
  obtain ⟨v, hv, rfl⟩ := hy
  refine ⟨v, ⟨⟨hv, hyc⟩, (hEq v hv).2 ?_⟩, rfl⟩
  obtain ⟨g, hg⟩ := hyT
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, hg, subgroup_map_conj_mul]
  apply hRigid
  rw [← subgroup_map_conj_mul, ← hg, ← MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  exact fun k hk ↦ ((L.stabilizer_iff v hv k).1 hk).choose

private theorem proper_action_transporters
    {G M : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace M] [MulAction G M]
    (hp : IsProperMap (fun p : G × M ↦ (p.1 • p.2, p.2))) (x : M)
    {V : Set G} (hV : IsOpen V) (hKV : (MulAction.stabilizer G x : Set G) ⊆ V) :
    ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ ∀ g : G, ∀ y ∈ W, g • y ∈ W → g ∈ V := by
  let f (p : G × M) : M × M := (p.1 • p.2, p.2)
  have hc : IsClosed (f '' (Prod.fst ⁻¹' Vᶜ)) :=
    hp.isClosedMap _ (hV.isClosed_compl.preimage continuous_fst)
  have hx : (x, x) ∈ (f '' (Prod.fst ⁻¹' Vᶜ))ᶜ := by
    rintro ⟨⟨g, y⟩, hg, he⟩
    obtain ⟨hgy, rfl⟩ := Prod.mk.inj he
    exact hg (hKV (MulAction.mem_stabilizer_iff.2 hgy))
  obtain ⟨U, T, hU, hxU, hT, hxT, hprod⟩ := mem_nhds_prod_iff'.1
    (hc.isOpen_compl.mem_nhds hx)
  refine ⟨U ∩ T, hU.inter hT, ⟨hxU, hxT⟩, ?_⟩
  intro g y hy hgy
  by_contra hg
  exact (hprod (show (g • y, y) ∈ U ×ˢ T from ⟨hgy.1, hy.2⟩))
    ⟨(g, y), hg, rfl⟩

private theorem proper_action_stabilizer_compact
    {G M : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace M] [MulAction G M]
    (hp : IsProperMap (fun p : G × M ↦ (p.1 • p.2, p.2))) (x : M) :
    IsCompact (MulAction.stabilizer G x : Set G) := by
  let f (p : G × M) : M × M := (p.1 • p.2, p.2)
  convert (hp.isCompact_preimage (K := {(x, x)}) isCompact_singleton).image continuous_fst using 1
  ext g
  constructor
  · intro hg
    exact ⟨(g, x), Set.mem_singleton_iff.2 (Prod.ext (MulAction.mem_stabilizer_iff.1 hg) rfl), rfl⟩
  · rintro ⟨⟨h, y⟩, hy, rfl⟩
    have he : f (h, y) = (x, x) := Set.mem_singleton_iff.1 hy
    obtain ⟨hhy, rfl⟩ := Prod.mk.inj he
    exact MulAction.mem_stabilizer_iff.2 hhy

private structure SliceProductData
    {G M : Type*} [Group G] [TopologicalSpace G] [EMetricSpace M] [MulAction G M]
    {n : ℕ} [ChartedSpace (Model n) M] (x : M) where
  A : Submodule ℝ (Model n)
  B : Submodule ℝ (Model n)
  split : Model n ≃L[ℝ] A × B
  representation : MulAction.stabilizer G x → B ≃L[ℝ] B
  transversal : A → G
  slice : B → M
  orbit_source : Set A
  slice_source : Set B
  open_orbit_source : IsOpen orbit_source
  open_slice_source : IsOpen slice_source
  zero_orbit_source : 0 ∈ orbit_source
  zero_slice_source : 0 ∈ slice_source
  transversal_zero : transversal 0 = 1
  slice_zero : slice 0 = x
  continuous_slice : ContinuousOn slice slice_source
  equivariant (k : MulAction.stabilizer G x) (b : B) (hb : b ∈ slice_source) :
    representation k b ∈ slice_source ∧ slice (representation k b) = (k : G) • slice b
  product_chart : OpenPartialHomeomorph (A × B) M
  product_source : orbit_source ×ˢ slice_source ⊆ product_chart.source
  product_apply (a : A) (ha : a ∈ orbit_source) (b : B) (hb : b ∈ slice_source) :
    product_chart (a, b) = transversal a • slice b
  differentiable_chart (y : M) :
    DifferentiableOn ℝ (chartAt (Model n) y ∘ product_chart)
      ((orbit_source ×ˢ slice_source) ∩ product_chart ⁻¹' (chartAt (Model n) y).source)
  transversal_covers :
    ∃ V : Set G, IsOpen V ∧ (MulAction.stabilizer G x : Set G) ⊆ V ∧
      ∀ g ∈ V, ∃ a ∈ orbit_source, ∃ k : MulAction.stabilizer G x, g = transversal a * (k : G)

private theorem slice_coordinates_of_product
    {G M : Type*} [Group G] [TopologicalSpace G] [EMetricSpace M] [MulAction G M]
    {n : ℕ} [ChartedSpace (Model n) M] (x : M)
    (hp : IsProperMap (fun p : G × M ↦ (p.1 • p.2, p.2)))
    (hi : ∀ g : G, Isometry (fun y : M ↦ g • y))
    (data : SliceProductData (G := G) (n := n) x) :
    Nonempty (LocalSliceCoordinates (G := G) (n := n) x) := by
  classical
  rcases data with ⟨A, B, e, ρ, t, s, U, S, hU, hS, hU0, hS0, ht0, hs0, hs, hρ, Φ, hΦ,
    hprod, hchart, htrans⟩
  obtain ⟨V, hV, hKV, hVprod⟩ := htrans
  obtain ⟨W, hW, hxW, htransport⟩ := proper_action_transporters hp x hV hKV
  obtain ⟨ε, hε, hεW⟩ := EMetric.mem_nhds_iff.1 (hW.mem_nhds hxW)
  let S' := S ∩ s ⁻¹' Metric.eball x ε
  have hS' : IsOpen S' := hs.isOpen_inter_preimage hS Metric.isOpen_eball
  have hS'0 : 0 ∈ S' := ⟨hS0, by simpa only [mem_preimage, hs0] using Metric.mem_eball_self hε⟩
  have hρ' (k : MulAction.stabilizer G x) {b : B} (hb : b ∈ S') : ρ k b ∈ S' := by
    obtain ⟨hkb, heq⟩ := hρ k b hb.1
    refine ⟨hkb, ?_⟩
    change edist (s (ρ k b)) x < ε
    have hkx : (k : G) • x = x := MulAction.mem_stabilizer_iff.1 k.2
    calc
      edist (s (ρ k b)) x = edist ((k : G) • s b) ((k : G) • x) := by rw [heq, hkx]
      _ = edist (s b) x := (hi k).edist_eq _ _
      _ < ε := hb.2
  have hΦ' : U ×ˢ S' ⊆ Φ.source := fun _ h ↦ hΦ ⟨h.1, h.2.1⟩
  have hstab {b : B} (hb : b ∈ S') (g : G) :
      g ∈ MulAction.stabilizer G (s b) ↔
        ∃ hg : g ∈ MulAction.stabilizer G x, ρ ⟨g, hg⟩ b = b := by
    rw [MulAction.mem_stabilizer_iff]
    constructor
    · intro hgb
      have hbW := hεW hb.2
      obtain ⟨a, ha, k, hg⟩ := hVprod g (htransport g (s b) hbW (hgb.symm ▸ hbW))
      have heq : Φ (a, ρ k b) = Φ (0, b) := by
        rw [hprod a ha _ (hρ' k hb).1, hprod 0 hU0 b hb.1, ht0, one_smul,
          (hρ k b hb.1).2, ← mul_smul, ← hg, hgb]
      have hpair := Φ.injOn (hΦ' ⟨ha, hρ' k hb⟩) (hΦ' ⟨hU0, hb⟩) heq
      have ha0 : a = 0 := congrArg Prod.fst hpair
      have hga : g = (k : G) := by simpa only [ha0, ht0, one_mul] using hg
      rw [hga]
      exact ⟨k.2, congrArg Prod.snd hpair⟩
    · rintro ⟨hg, heq⟩
      simpa only [heq] using (hρ ⟨g, hg⟩ b hb.1).2.symm
  let D (k : MulAction.stabilizer G x) : Model n →L[ℝ] Model n :=
    B.subtypeL.comp (((ρ k).toContinuousLinearMap - ContinuousLinearMap.id ℝ B).comp
      ((ContinuousLinearMap.snd ℝ A B).comp e.toContinuousLinearMap))
  have hD (k : MulAction.stabilizer G x) (v : Model n) : D k v = 0 ↔ ρ k (e v).2 = (e v).2 := by
    change ((ρ k (e v).2 - (e v).2 : B) : Model n) = 0 ↔ _
    rw [← B.coe_zero, Subtype.coe_inj, sub_eq_zero]
  refine ⟨{
    source := e ⁻¹' (U ×ˢ S')
    target := Φ '' (U ×ˢ S')
    point := Φ ∘ e
    translate := fun v ↦ t (e v).1
    constraints := D
    open_target := Φ.isOpen_image_of_subset_source (hU.prod hS') hΦ'
    mem_target := ⟨(0, 0), ⟨hU0, hS'0⟩, by rw [hprod 0 hU0 0 hS0, ht0, one_smul, hs0]⟩
    image_source := ?_
    differentiable_chart := ?_
    stabilizer_iff := ?_ }⟩
  · ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨e v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨e.symm v, by simpa using hv, by simp⟩
  · intro a
    apply (hchart a).comp e.differentiable.differentiableOn
    intro v hv
    exact ⟨⟨hv.1.1, hv.1.2.1⟩, hv.2⟩
  · intro v hv g
    have hv' : e v ∈ U ×ˢ S' := hv
    change g ∈ MulAction.stabilizer G ((t (e v).1)⁻¹ • Φ (e v)) ↔ _
    have heq : Φ (e v) = t (e v).1 • s (e v).2 := hprod _ hv'.1 _ hv'.2.1
    rw [heq, inv_smul_smul]
    exact (hstab hv'.2 g).trans (exists_congr fun hg ↦ (hD ⟨g, hg⟩ v).symm)

private theorem surjective_of_open_range_of_compact_locallyConnected
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [LocallyConnectedSpace X]
    {f : X → X} (hf : IsEmbedding f) (ho : IsOpen (range f)) :
    Function.Surjective f := by
  have hc : IsClopen (range f) := ⟨(isCompact_range hf.continuous).isClosed, ho⟩
  let F := hf.continuous.connectedComponentsMap
  have hpre (x : X) : IsPreconnected (f ⁻¹' connectedComponent (f x)) := by
    apply hf.isInducing.isPreconnected_image.1
    rw [image_preimage_eq_inter_range, inter_eq_left.2 (hc.connectedComponent_subset ⟨x, rfl⟩)]
    exact isPreconnected_connectedComponent
  have hinj : Function.Injective F := by
    intro a b hab
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    have heq : connectedComponent (f x) = connectedComponent (f y) :=
      ConnectedComponents.coe_eq_coe.1 hab
    apply ConnectedComponents.coe_eq_coe.2
    apply connectedComponent_eq
    apply (hpre x).subset_connectedComponent (show x ∈ f ⁻¹' connectedComponent (f x) from
      mem_connectedComponent)
    change f y ∈ connectedComponent (f x)
    rw [heq]
    exact mem_connectedComponent
  intro y
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective hinj (ConnectedComponents.mk y)
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
  have heq : connectedComponent (f x) = connectedComponent y :=
    ConnectedComponents.coe_eq_coe.1 ha
  apply hc.connectedComponent_subset (mem_range_self x)
  rw [heq]
  exact mem_connectedComponent

private theorem compact_subgroup_map_conj_eq_of_open
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
    (K : Subgroup G) (hK : IsCompact (K : Set G)) [LocallyConnectedSpace K]
    (g : G) (hle : K.map (MulAut.conj g).toMonoidHom ≤ K)
    (ho : IsOpen ((↑) ⁻¹' (K.map (MulAut.conj g).toMonoidHom : Set G) : Set K)) :
    K.map (MulAut.conj g).toMonoidHom = K := by
  letI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let e := (Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)
  let f : K → K := fun k ↦ ⟨e k, hle (Subgroup.mem_map.2 ⟨k, k.2, rfl⟩)⟩
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.of_comp_iff.1
    (e.isEmbedding.comp IsEmbedding.subtypeVal)
  have he : range f = ((↑) ⁻¹' (K.map (MulAut.conj g).toMonoidHom : Set G) : Set K) := by
    ext k
    constructor
    · rintro ⟨j, rfl⟩
      exact Subgroup.mem_map.2 ⟨j, j.2, rfl⟩
    · intro hk
      obtain ⟨j, hj, hjk⟩ := Subgroup.mem_map.1 hk
      exact ⟨⟨j, hj⟩, Subtype.ext hjk⟩
  have hsurj := surjective_of_open_range_of_compact_locallyConnected hf (by rw [he]; exact ho)
  refine hle.antisymm fun k hk ↦ ?_
  have hkr : (⟨k, hk⟩ : K) ∈ range f := hsurj _
  rwa [he] at hkr

private theorem locally_surjective_on_coordinate_plane
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × F → E × F} (hf0 : f 0 = 0)
    {D : (E × F) ≃L[ℝ] (E × F)} (hf : HasStrictFDerivAt f D.toContinuousLinearMap 0)
    {S : Set E} (hS : S ∈ 𝓝 0) (hS' : ∀ z ∈ S, (f (z, 0)).2 = 0) :
    ∀ᶠ u : E in 𝓝 0, ∃ z ∈ S, f (z, 0) = (u, 0) := by
  let i := ContinuousLinearMap.inl ℝ E F
  let p := ContinuousLinearMap.fst ℝ E F
  let q := ContinuousLinearMap.snd ℝ E F
  let L : E →L[ℝ] E := p.comp (D.toContinuousLinearMap.comp i)
  have hf' : HasStrictFDerivAt (fun z : E ↦ f (z, 0)) (D.toContinuousLinearMap.comp i) 0 := by
    have hfi : HasStrictFDerivAt f D.toContinuousLinearMap (i 0) := by
      rw [map_zero]
      exact hf
    exact hfi.comp (f := ⇑i) 0 i.hasStrictFDerivAt
  have hsecond : q.comp (D.toContinuousLinearMap.comp i) = 0 := by
    have hderiv := q.hasStrictFDerivAt.comp 0 hf'
    have hzero : (fun z : E ↦ q (f (z, 0))) =ᶠ[𝓝 0] (fun _ ↦ (0 : F)) :=
      Filter.eventually_of_mem hS hS'
    exact (hderiv.congr_of_eventuallyEq hzero).hasFDerivAt.unique (hasFDerivAt_const _ _)
  have hL : Function.Injective L := by
    intro a b hab
    change (i a).1 = (i b).1
    apply congrArg Prod.fst
    apply D.injective
    apply Prod.ext hab
    have H (z : E) : (D (i z)).2 = 0 :=
      DFunLike.congr_fun hsecond z
    change (D (i a)).2 = (D (i b)).2
    rw [H a, H b]
  let e : E ≃L[ℝ] E := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hL, LinearMap.surjective_of_injective hL⟩).toContinuousLinearEquiv
  have hp : HasStrictFDerivAt (fun z : E ↦ (f (z, 0)).1) e.toContinuousLinearMap 0 :=
    p.hasStrictFDerivAt.comp 0 hf'
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hmap := hp.map_nhds_eq_of_equiv
  have hfzero : (f ((0 : E), (0 : F))).1 = 0 := congrArg Prod.fst hf0
  rw [hfzero] at hmap
  change {u : E | ∃ z ∈ S, f (z, 0) = (u, 0)} ∈ 𝓝 0
  rw [← hmap]
  apply Filter.mem_map.2
  filter_upwards [hS] with z hz
  exact ⟨z, hz, Prod.ext rfl (hS' z hz)⟩

private theorem locallyConnected_of_subgroup_coordinate_plane
    {G E F : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    (K : Subgroup G) (c : OpenPartialHomeomorph G (E × F))
    (hc1 : 1 ∈ c.source) (hc0 : c 1 = 0)
    (hplane : ∀ y ∈ c.source, y ∈ K ↔ (c y).2 = 0) :
    LocallyConnectedSpace K := by
  have htarget : 0 ∈ c.target := hc0 ▸ c.map_source hc1
  have hsymm : c.symm 0 = 1 := by
    have h := c.left_inv hc1
    rwa [hc0] at h
  have hone (U : Set K) (hU : U ∈ 𝓝 1) :
      ∃ V : Set K, V ⊆ U ∧ IsOpen V ∧ (1 : K) ∈ V ∧ IsConnected V := by
    obtain ⟨U', hU'U, hU', h1U'⟩ := mem_nhds_iff.1 hU
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hU'
    let j : E → E × F := fun b ↦ (b, 0)
    have hj : Continuous j := continuous_id.prodMk continuous_const
    have hset : IsOpen (j ⁻¹' (c.target ∩ c.symm ⁻¹' W)) :=
      (c.isOpen_inter_preimage_symm hW).preimage hj
    have h0 : 0 ∈ j ⁻¹' (c.target ∩ c.symm ⁻¹' W) := ⟨htarget, by
      change c.symm 0 ∈ W
      rw [hsymm]
      exact h1U'⟩
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (hset.mem_nhds h0)
    let V : Set K := (↑) ⁻¹' (c.source ∩ c ⁻¹' (Prod.fst ⁻¹' Metric.ball 0 r))
    have hV : IsOpen V :=
      (c.isOpen_inter_preimage (Metric.isOpen_ball.preimage continuous_fst)).preimage continuous_subtype_val
    have h1V : (1 : K) ∈ V := ⟨hc1, by change (c 1).1 ∈ Metric.ball 0 r; rw [hc0]; exact Metric.mem_ball_self hr⟩
    have hcoord {y : G} (hy : y ∈ c.source) (hyK : y ∈ K) :
        j (c y).1 = c y := Prod.ext rfl ((hplane y hy).1 hyK).symm
    refine ⟨V, ?_, hV, h1V, ⟨⟨1, h1V⟩, ?_⟩⟩
    · intro y hy
      apply hU'U
      have hpre := (hsub (show (c y).1 ∈ Metric.ball 0 r from hy.2)).2
      change c.symm (j (c y).1) ∈ W at hpre
      rwa [hcoord hy.1 y.2, c.left_inv hy.1] at hpre
    · apply IsInducing.subtypeVal.isPreconnected_image.1
      have himage : Subtype.val '' V = (c.symm ∘ j) '' Metric.ball 0 r := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨(c z).1, hz.2, by rw [Function.comp_apply, hcoord hz.1 z.2, c.left_inv hz.1]⟩
        · rintro ⟨b, hb, rfl⟩
          have hT : j b ∈ c.target := (hsub hb).1
          have hS := c.map_target hT
          have hK : c.symm (j b) ∈ K := (hplane _ hS).2 (by rw [c.right_inv hT])
          refine ⟨⟨_, hK⟩, ⟨hS, ?_⟩, rfl⟩
          change (c (c.symm (j b))).1 ∈ Metric.ball 0 r
          rwa [c.right_inv hT]
      change IsPreconnected (Subtype.val '' V)
      rw [himage]
      exact (convex_ball _ _).isPreconnected.image _ (c.continuousOn_symm.comp
        hj.continuousOn fun b hb ↦ (hsub hb).1)
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.2
  intro k U hU
  let e := Homeomorph.mulLeft k
  have hU' : e ⁻¹' U ∈ 𝓝 (1 : K) := (e.continuous.tendsto' 1 k (mul_one k)) hU
  obtain ⟨V, hVU, hV, h1V, hconn⟩ := hone _ hU'
  have hkV : k ∈ e '' V := ⟨1, h1V, mul_one _⟩
  exact ⟨e '' V, image_subset_iff.2 hVU, e.isOpenMap _ hV, hkV, hconn.image _ e.continuous.continuousOn⟩

private theorem conjugate_open_of_subgroup_coordinate_plane
    {G E F : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Subgroup G) (c : OpenPartialHomeomorph G (E × F))
    (hc1 : 1 ∈ c.source) (hc0 : c 1 = 0)
    (hplane : ∀ y ∈ c.source, y ∈ K ↔ (c y).2 = 0)
    (g : G) (hg : K.map (MulAut.conj g).toMonoidHom ≤ K)
    {D : (E × F) ≃L[ℝ] (E × F)}
    (hD : HasStrictFDerivAt (⇑c ∘ MulAut.conj g ∘ c.symm) D.toContinuousLinearMap 0) :
    IsOpen ((↑) ⁻¹' (K.map (MulAut.conj g).toMonoidHom : Set G) : Set K) := by
  let C := MulAut.conj g
  let L := (K.map C.toMonoidHom).subgroupOf K
  change IsOpen (L : Set K)
  have htarget : 0 ∈ c.target := hc0 ▸ c.map_source hc1
  have hsymm : c.symm 0 = 1 := by
    have h := c.left_inv hc1
    rwa [hc0] at h
  let f := ⇑c ∘ C ∘ c.symm
  have hf0 : f 0 = 0 := by simp [f, hsymm, hc0]
  let j : E → E × F := fun b ↦ (b, 0)
  have hj : Tendsto j (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).tendsto' 0 0 rfl
  have hinv : Tendsto c.symm (𝓝 0) (𝓝 1) := by
    have h := (c.continuousAt_symm htarget).tendsto
    rwa [hsymm] at h
  have hC : Tendsto C (𝓝 1) (𝓝 1) := by
    have h : Continuous fun x : G ↦ g * x * g⁻¹ :=
      (continuous_const.mul continuous_id).mul continuous_const
    exact h.tendsto' 1 1 (by simp)
  let S : Set E := j ⁻¹' c.target ∩ (C ∘ c.symm ∘ j) ⁻¹' c.source
  have hS : S ∈ 𝓝 0 := inter_mem (hj (c.open_target.mem_nhds htarget))
    ((hC.comp (hinv.comp hj)) (c.open_source.mem_nhds hc1))
  have hs (b : E) (hb : b ∈ S) : c.symm (j b) ∈ K :=
    (hplane _ (c.map_target hb.1)).2 (by rw [c.right_inv hb.1])
  have hS' (b : E) (hb : b ∈ S) : (f (b, 0)).2 = 0 :=
    (hplane _ hb.2).1 (hg (Subgroup.mem_map.2 ⟨_, hs b hb, rfl⟩))
  have hsurj := locally_surjective_on_coordinate_plane hf0 hD hS hS'
  have hcK : Tendsto (fun k : K ↦ c k) (𝓝 1) (𝓝 0) := by
    have h : Tendsto c (𝓝 1) (𝓝 0) := by
      have h' := (c.continuousAt hc1).tendsto
      rwa [hc0] at h'
    exact h.comp (continuous_subtype_val.tendsto' 1 1 rfl)
  have hfst : Tendsto (fun k : K ↦ (c k).1) (𝓝 1) (𝓝 0) :=
    (continuous_fst.tendsto' (0 : E × F) 0 rfl).comp hcK
  apply Subgroup.isOpen_of_mem_nhds L (g := 1)
  filter_upwards [hfst.eventually hsurj, (continuous_subtype_val.tendsto' (1 : K) (1 : G) rfl)
    (c.open_source.mem_nhds hc1)] with y hy hyc
  obtain ⟨b, hb, heq⟩ := hy
  change (y : G) ∈ K.map C.toMonoidHom
  refine Subgroup.mem_map.2 ⟨c.symm (j b), hs b hb, c.injOn hb.2 hyc ?_⟩
  change f (b, 0) = c y
  exact heq.trans (Prod.ext rfl ((hplane _ hyc).1 y.2).symm)

private structure StabilizerCoordinates
    {G : Type*} [Group G] [TopologicalSpace G] (d n : ℕ) (K : Subgroup G) where
  E : Submodule ℝ (Model d)
  F : Submodule ℝ (Model n)
  chart : OpenPartialHomeomorph G (E × F)
  one_mem_source : 1 ∈ chart.source
  one_eq_zero : chart 1 = 0
  mem_iff_snd_eq_zero (y : G) (hy : y ∈ chart.source) : y ∈ K ↔ (chart y).2 = 0
  conjugation_derivative (g : G) : ∃ D : (E × F) ≃L[ℝ] (E × F),
    HasStrictFDerivAt (⇑chart ∘ MulAut.conj g ∘ chart.symm) D.toContinuousLinearMap 0

private theorem smooth_orbit_in_fixed_charts
    {d n : ℕ} {G M : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (Model d) G] [LieGroup 𝓘(ℝ, Model d) ∞ G]
    [TopologicalSpace M] [ChartedSpace (Model n) M] [MulAction G M]
    [ContMDiffSMul 𝓘(ℝ, Model d) 𝓘(ℝ, Model n) ∞ G M]
    (x : M) :
    let c := chartAt (Model d) (1 : G)
    let e := chartAt (Model n) x
    let φ : Model d → G := fun u ↦ c.symm (u + c 1)
    let f : Model d → Model n := fun u ↦ e (φ u • x) - e x
    let m : Model d × Model d → Model d := fun z ↦ c (φ z.1 * φ z.2) - c 1
    let a : Model d × Model n → Model n := fun z ↦ e (φ z.1 • e.symm (z.2 + e x)) - e x
    f 0 = 0 ∧ ContDiffAt ℝ 1 f 0 ∧ ContDiffAt ℝ 1 m 0 ∧ ContDiffAt ℝ 1 a (0, f 0) ∧
      (∀ᶠ v : Model d in 𝓝 0, m (0, v) = v) ∧
      (∀ᶠ u : Model d in 𝓝 0, m (u, 0) = u) ∧
      (∀ᶠ z : Model d × Model d in 𝓝 0, f (m z) = a (z.1, f z.2)) := by
  dsimp only
  let c := chartAt (Model d) (1 : G)
  let e := chartAt (Model n) x
  let φ : Model d → G := fun u ↦ c.symm (u + c 1)
  let f : Model d → Model n := fun u ↦ e (φ u • x) - e x
  let m : Model d × Model d → Model d := fun z ↦ c (φ z.1 * φ z.2) - c 1
  let a : Model d × Model n → Model n := fun z ↦ e (φ z.1 • e.symm (z.2 + e x)) - e x
  have hc1 : 1 ∈ c.source := mem_chart_source _ _
  have hex : x ∈ e.source := mem_chart_source _ _
  have hc0 : c 1 ∈ c.target := c.map_source hc1
  have he0 : e x ∈ e.target := e.map_source hex
  have hφ0 : φ 0 = 1 := by simp [φ, c.left_inv hc1]
  have hf0 : f 0 = 0 := by simp [f, hφ0]
  have hm : ContDiffAt ℝ 1 m 0 := by
    have h : ContMDiff (𝓘(ℝ, Model d).prod 𝓘(ℝ, Model d)) 𝓘(ℝ, Model d) 1
        (fun p : G × G ↦ p.1 * p.2) := contMDiff_mul 𝓘(ℝ, Model d) 1
    have H := (contMDiffAt_iff.1 (h ((1 : G), 1))).2
    have hrange : range (𝓘(ℝ, Model d).prod 𝓘(ℝ, Model d)) = univ :=
      Set.range_eq_univ.2 fun z ↦ ⟨z, rfl⟩
    rw [hrange, contDiffWithinAt_univ, extChartAt_prod] at H
    have H' : ContDiffAt ℝ 1
        (fun z : Model d × Model d ↦ c (c.symm z.1 * c.symm z.2)) (c 1, c 1) := by
      simpa only [one_mul, PartialEquiv.prod_coe_symm,
        PartialEquiv.prod_coe, extChartAt, OpenPartialHomeomorph.extend_coe,
        OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.comp_def, id_eq, Prod.map_apply, c] using H
    have hadd : ContDiffAt ℝ 1 (fun z : Model d × Model d ↦ (z.1 + c 1, z.2 + c 1)) 0 :=
      (contDiffAt_fst.add contDiffAt_const).prodMk (contDiffAt_snd.add contDiffAt_const)
    have H'' : ContDiffAt ℝ 1 (fun z : Model d × Model d ↦ c (c.symm z.1 * c.symm z.2))
        ((fun z : Model d × Model d ↦ (z.1 + c 1, z.2 + c 1)) 0) := by
      simpa only [Prod.fst_zero, Prod.snd_zero, zero_add] using H'
    exact (H''.comp 0 hadd).sub contDiffAt_const
  have ha : ContDiffAt ℝ 1 a (0, 0) := by
    have h : ContMDiff (𝓘(ℝ, Model d).prod 𝓘(ℝ, Model n)) 𝓘(ℝ, Model n) 1
        (fun p : G × M ↦ p.1 • p.2) := ContMDiffSMul.contMDiff_smul
    have H := (contMDiffAt_iff.1 (h ((1 : G), x))).2
    have hrange : range (𝓘(ℝ, Model d).prod 𝓘(ℝ, Model n)) = univ :=
      Set.range_eq_univ.2 fun z ↦ ⟨z, rfl⟩
    rw [hrange, contDiffWithinAt_univ, extChartAt_prod] at H
    have H' : ContDiffAt ℝ 1
        (fun z : Model d × Model n ↦ e (c.symm z.1 • e.symm z.2)) (c 1, e x) := by
      simpa only [one_smul, PartialEquiv.prod_coe_symm,
        PartialEquiv.prod_coe, extChartAt, OpenPartialHomeomorph.extend_coe,
        OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.comp_def, id_eq, Prod.map_apply, c, e] using H
    have hadd : ContDiffAt ℝ 1 (fun z : Model d × Model n ↦ (z.1 + c 1, z.2 + e x)) (0, 0) :=
      (contDiffAt_fst.add contDiffAt_const).prodMk (contDiffAt_snd.add contDiffAt_const)
    have H'' : ContDiffAt ℝ 1 (fun z : Model d × Model n ↦ e (c.symm z.1 • e.symm z.2))
        ((fun z : Model d × Model n ↦ (z.1 + c 1, z.2 + e x)) (0, 0)) := by
      simpa only [zero_add] using H'
    exact (H''.comp (0, 0) hadd).sub contDiffAt_const
  have hf : ContDiffAt ℝ 1 f 0 := by
    have hj : ContDiffAt ℝ 1 (fun u : Model d ↦ (u, (0 : Model n))) 0 :=
      contDiffAt_id.prodMk contDiffAt_const
    have H := ha.comp (f := fun u : Model d ↦ (u, (0 : Model n))) 0 hj
    change ContDiffAt ℝ 1 (fun u : Model d ↦ e (φ u • e.symm (0 + e x)) - e x) 0 at H
    simpa only [f, zero_add, e.left_inv hex] using H
  have hφ : Tendsto φ (𝓝 0) (𝓝 1) := by
    have h₁ : Tendsto (fun u : Model d ↦ u + c 1) (𝓝 0) (𝓝 (c 1)) :=
      (continuous_id.add continuous_const).tendsto' _ _ (zero_add _)
    have h₂ : Tendsto c.symm (𝓝 (c 1)) (𝓝 1) := by
      have h := (c.continuousAt_symm hc0).tendsto
      rwa [c.left_inv hc1] at h
    exact h₂.comp h₁
  have hj : ∀ᶠ u : Model d in 𝓝 0, u + c 1 ∈ c.target :=
    (continuous_id.add continuous_const).tendsto' _ _ (zero_add _) (c.open_target.mem_nhds hc0)
  have h₁ : ∀ᶠ v : Model d in 𝓝 0, m (0, v) = v := by
    filter_upwards [hj] with v hv
    change c (φ 0 * φ v) - c 1 = v
    rw [hφ0, one_mul]
    change c (c.symm (v + c 1)) - c 1 = v
    rw [c.right_inv hv, add_sub_cancel_right]
  have h₂ : ∀ᶠ u : Model d in 𝓝 0, m (u, 0) = u := by
    filter_upwards [hj] with u hu
    change c (φ u * φ 0) - c 1 = u
    rw [hφ0, mul_one]
    change c (c.symm (u + c 1)) - c 1 = u
    rw [c.right_inv hu, add_sub_cancel_right]
  have hφmul : Tendsto (fun z : Model d × Model d ↦ φ z.1 * φ z.2) (𝓝 0) (𝓝 1) := by
    letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, Model d) ∞
    have hfst : Tendsto (Prod.fst : Model d × Model d → Model d) (𝓝 0) (𝓝 0) :=
      continuous_fst.continuousAt
    have hsnd : Tendsto (Prod.snd : Model d × Model d → Model d) (𝓝 0) (𝓝 0) :=
      continuous_snd.continuousAt
    have H := (hφ.comp hfst).mul (hφ.comp hsnd)
    change Tendsto (fun z : Model d × Model d ↦ φ z.1 * φ z.2) (𝓝 0) (𝓝 ((1 : G) * 1)) at H
    rwa [mul_one] at H
  have hφact : Tendsto (fun z : Model d × Model d ↦ φ z.2 • x) (𝓝 0) (𝓝 x) := by
    have h : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, Model n) 1 (fun g : G ↦ g • x) :=
      contMDiff_id.smul contMDiff_const
    have h' := h.continuous.tendsto' (1 : G) x (one_smul _ _)
    exact h'.comp (hφ.comp continuous_snd.continuousAt)
  have h₃ : ∀ᶠ z : Model d × Model d in 𝓝 0, f (m z) = a (z.1, f z.2) := by
    filter_upwards [hφmul (c.open_source.mem_nhds hc1), hφact (e.open_source.mem_nhds hex)] with z hzM hzA
    have hφm : φ (m z) = φ z.1 * φ z.2 := by
      change c.symm ((c (φ z.1 * φ z.2) - c 1) + c 1) = _
      rw [sub_add_cancel, c.left_inv hzM]
    have hφa : e.symm (f z.2 + e x) = φ z.2 • x := by
      change e.symm ((e (φ z.2 • x) - e x) + e x) = _
      rw [sub_add_cancel, e.left_inv hzA]
    simp only [f, a, hφm, hφa, mul_smul]
  have ha' : ContDiffAt ℝ 1 a (0, f 0) := by rw [hf0]; exact ha
  exact ⟨hf0, hf, hm, ha', h₁, h₂, h₃⟩

private theorem annihilates_vertical_of_rank_le
    {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (T : E × F →L[ℝ] V) (P : V →L[ℝ] E)
    (hRank : Module.finrank ℝ (LinearMap.range T.toLinearMap) ≤ Module.finrank ℝ E)
    (hProj : P.comp T = ContinuousLinearMap.fst ℝ E F) (z : F) :
    T (0, z) = 0 := by
  let R := LinearMap.range T.toLinearMap
  let L : R →ₗ[ℝ] E := P.toLinearMap.comp R.subtype
  have hsurj : Function.Surjective L := by
    intro a
    refine ⟨⟨T (a, 0), ⟨(a, 0), rfl⟩⟩, ?_⟩
    exact DFunLike.congr_fun hProj (a, 0)
  have hdim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hdim
  change Module.finrank ℝ R ≤ Module.finrank ℝ E at hRank
  have hker : LinearMap.ker L = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  let v : R := ⟨T (0, z), ⟨(0, z), rfl⟩⟩
  have hv : v ∈ LinearMap.ker L := LinearMap.mem_ker.mpr (DFunLike.congr_fun hProj (0, z))
  rw [hker] at hv
  exact congrArg Subtype.val ((Submodule.mem_bot ℝ).mp hv)

private theorem constant_on_convex_vertical_fibers
    {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : E × F → V} {P : V →L[ℝ] E} {U : Set E} {S : Set F}
    (hU : IsOpen U) (hS : IsOpen S) (hc : Convex ℝ S)
    (hf : ∀ z ∈ U ×ˢ S, DifferentiableAt ℝ f z)
    (hP : ∀ z ∈ U ×ˢ S, P (f z) = z.1)
    (hRank : ∀ z ∈ U ×ˢ S,
      Module.finrank ℝ (LinearMap.range (fderiv ℝ f z).toLinearMap) ≤ Module.finrank ℝ E)
    {a : E} (ha : a ∈ U) {b c : F} (hb : b ∈ S) (hc' : c ∈ S) :
    f (a, b) = f (a, c) := by
  have hvert (z : F) (hz : z ∈ S) : HasFDerivAt (fun y : F ↦ f (a, y)) (0 : F →L[ℝ] V) z := by
    have hmem : (a, z) ∈ U ×ˢ S := ⟨ha, hz⟩
    let D := fderiv ℝ f (a, z)
    have hD : HasFDerivAt f D (a, z) := (hf (a, z) hmem).hasFDerivAt
    have hproj : P.comp D = ContinuousLinearMap.fst ℝ E F := by
      have heq : (fun p ↦ P (f p)) =ᶠ[𝓝 (a,z)] fun p : E × F ↦ p.1 :=
        Filter.eventually_of_mem ((hU.prod hS).mem_nhds hmem) hP
      exact ((P.hasFDerivAt.comp (a, z) hD).congr_of_eventuallyEq heq.symm).unique
        (ContinuousLinearMap.fst ℝ E F).hasFDerivAt
    have hzderiv := hD.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) a z)
    have hzD : D.comp (ContinuousLinearMap.inr ℝ E F) = 0 := by
      ext v
      exact annihilates_vertical_of_rank_le D P (hRank _ hmem) hproj v
    rw [hzD] at hzderiv
    exact hzderiv
  apply hc.is_const_of_fderivWithin_eq_zero
    (fun z hz ↦ (hvert z hz).differentiableAt.differentiableWithinAt) _ hb hc'
  intro z hz
  exact (hvert z hz).hasFDerivWithinAt.fderivWithin (hS.uniqueDiffWithinAt hz)

/- Use the orbit projection as the first coordinate and retain the vertical coordinate. -/
private theorem coordinate_plane_of_constant_rank
    {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : E × F → V} {P : V →L[ℝ] E} (hf0 : f 0 = 0)
    (hf : ContDiffAt ℝ 1 f 0)
    (hRank : ∀ᶠ z in 𝓝 0,
      Module.finrank ℝ (LinearMap.range (fderiv ℝ f z).toLinearMap) ≤ Module.finrank ℝ E)
    (hP : P.comp (fderiv ℝ f 0) = ContinuousLinearMap.fst ℝ E F) :
    ∃ e : OpenPartialHomeomorph (E × F) (E × F), ∃ U : Set E, ∃ S : Set F,
      IsOpen U ∧ IsOpen S ∧ 0 ∈ U ∧ 0 ∈ S ∧ U ×ˢ S ⊆ e.target ∧ e 0 = 0 ∧ 0 ∈ e.source ∧ ContDiffAt ℝ 1 e 0 ∧
      (∀ z ∈ e.source, e z = (P (f z), z.2)) ∧ ContDiffAt ℝ 1 e.symm 0 ∧
      HasFDerivAt (⇑e.symm) (ContinuousLinearMap.id ℝ (E × F)) 0 ∧
      (∀ a ∈ U, ∀ b ∈ S, f (e.symm (a, b)) = f (e.symm (a, 0))) ∧
      (∀ z ∈ U ×ˢ S, f (e.symm z) = 0 ↔ z.1 = 0) := by
  let ψ : E × F → E × F := fun z ↦ (P (f z), z.2)
  have hψ : ContDiffAt ℝ 1 ψ 0 :=
    (P.contDiff.contDiffAt.comp 0 hf).prodMk (ContinuousLinearMap.snd ℝ E F).contDiff.contDiffAt
  have hD : HasFDerivAt ψ (ContinuousLinearEquiv.refl ℝ (E × F)).toContinuousLinearMap 0 := by
    have h := (P.hasFDerivAt.comp 0 (hf.differentiableAt one_ne_zero).hasFDerivAt).prodMk
      (ContinuousLinearMap.snd ℝ E F).hasFDerivAt
    rw [hP] at h
    exact h
  let e := hψ.toOpenPartialHomeomorph ψ hD one_ne_zero
  have he0 : e 0 = 0 := by change (P (f 0), 0) = 0; simp [hf0]
  have hsource : 0 ∈ e.source := hψ.mem_toOpenPartialHomeomorph_source hD one_ne_zero
  have htarget : 0 ∈ e.target := he0 ▸ e.map_source hsource
  have he'0 : e.symm 0 = 0 := by
    have h := e.left_inv hsource
    rwa [he0] at h
  have he' : ContDiffAt ℝ 1 e.symm 0 := by
    have h := hψ.to_localInverse hD one_ne_zero
    change ContDiffAt ℝ 1 e.symm (e 0) at h
    rwa [he0] at h
  have he'D : HasFDerivAt (⇑e.symm) (ContinuousLinearMap.id ℝ (E × F)) 0 := by
    have h := (hψ.hasStrictFDerivAt' hD one_ne_zero).to_localInverse.hasFDerivAt
    change HasFDerivAt (⇑e.symm) _ (e 0) at h
    rwa [he0] at h
  have hinv : Tendsto e.symm (𝓝 0) (𝓝 0) := by
    have h := (e.continuousAt_symm htarget).tendsto
    rwa [he'0] at h
  have hn : ∀ᶠ z : E × F in 𝓝 0,
      z ∈ e.target ∧ ContDiffAt ℝ 1 e.symm z ∧ ContDiffAt ℝ 1 f (e.symm z) ∧
      Module.finrank ℝ (LinearMap.range (fderiv ℝ f (e.symm z)).toLinearMap) ≤ Module.finrank ℝ E := by
    filter_upwards [e.open_target.mem_nhds htarget, he'.eventually (by simp),
      hinv.eventually (hf.eventually (by simp)), hinv.eventually hRank] with z ht h₁ h₂ h₃
    exact ⟨ht, h₁, h₂, h₃⟩
  obtain ⟨U, T, hU, hU0, hT, hT0, hUT⟩ := mem_nhds_prod_iff'.1 hn
  obtain ⟨r, hr, hrT⟩ := Metric.mem_nhds_iff.1 (hT.mem_nhds hT0)
  let S : Set F := Metric.ball 0 r
  have hS0 : 0 ∈ S := Metric.mem_ball_self hr
  have hUS (z : E × F) (hz : z ∈ U ×ˢ S) := hUT (show z ∈ U ×ˢ T from ⟨hz.1, hrT hz.2⟩)
  have hpr (z : E × F) (hz : z ∈ U ×ˢ S) : P (f (e.symm z)) = z.1 :=
    congrArg Prod.fst (e.right_inv (hUS z hz).1)
  have hd (z : E × F) (hz : z ∈ U ×ˢ S) :
      HasFDerivAt (f ∘ e.symm) ((fderiv ℝ f (e.symm z)).comp (fderiv ℝ e.symm z)) z :=
    ((hUS z hz).2.2.1.differentiableAt one_ne_zero).hasFDerivAt.comp z
      ((hUS z hz).2.1.differentiableAt one_ne_zero).hasFDerivAt
  have hconst (a : E) (ha : a ∈ U) (b : F) (hb : b ∈ S) :
      f (e.symm (a, b)) = f (e.symm (a, 0)) := by
    apply constant_on_convex_vertical_fibers hU Metric.isOpen_ball (convex_ball _ _)
      (fun z hz ↦ (hd z hz).differentiableAt) hpr _ ha hb hS0
    intro z hz
    rw [(hd z hz).fderiv]
    refine le_trans (Submodule.finrank_mono ?_) (hUS z hz).2.2.2
    rintro v ⟨w, rfl⟩
    exact ⟨fderiv ℝ e.symm z w, rfl⟩
  refine ⟨e, U, S, hU, Metric.isOpen_ball, hU0, hS0, fun z hz ↦ (hUS z hz).1,
    he0, hsource, hψ, fun _ _ ↦ rfl, he', he'D, hconst, ?_⟩
  rintro ⟨a, b⟩ hz
  constructor
  · intro h
    simpa only [h, map_zero] using (hpr (a, b) hz).symm
  · intro h
    change a = 0 at h
    subst a
    rw [hconst 0 hU0 b hz.2]
    change f (e.symm 0) = 0
    rw [he'0, hf0]

/- Local multiplication expresses the derivative of the orbit map through its derivative at the identity. -/
private theorem rank_bound_of_local_orbit
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (f : E → V) (m : E × E → E) (a : E × V → V)
    (hf : ContDiffAt ℝ 1 f 0) (hm : ContDiffAt ℝ 1 m 0) (ha : ContDiffAt ℝ 1 a (0, f 0))
    (hl : ∀ᶠ v : E in 𝓝 0, m (0, v) = v)
    (hr : ∀ᶠ u : E in 𝓝 0, m (u, 0) = u)
    (hact : ∀ᶠ z : E × E in 𝓝 0, f (m z) = a (z.1, f z.2)) :
    ∀ᶠ u : E in 𝓝 0,
      Module.finrank ℝ (LinearMap.range (fderiv ℝ f u).toLinearMap) ≤
        Module.finrank ℝ (LinearMap.range (fderiv ℝ f 0).toLinearMap) := by
  let i := ContinuousLinearMap.inr ℝ E E
  let D (u : E) := (fderiv ℝ m (u, 0)).comp i
  have hD : ContinuousAt D 0 := by
    have hj : Continuous fun u : E ↦ (u, (0 : E)) := continuous_id.prodMk continuous_const
    have h : ContinuousAt (fun u : E ↦ fderiv ℝ m (u, 0)) 0 :=
      (hm.continuousAt_fderiv one_ne_zero).comp (f := fun u : E ↦ (u, (0 : E))) hj.continuousAt
    exact h.clm_comp continuousAt_const
  have hD0 : D 0 = 1 := by
    have h := (hm.differentiableAt one_ne_zero).hasFDerivAt.comp 0
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : E) 0)
    exact (h.congr_of_eventuallyEq (show (fun v : E ↦ m (0, v)) =ᶠ[𝓝 0] id from hl).symm).unique (hasFDerivAt_id 0)
  have hunits : ∀ᶠ u : E in 𝓝 0, IsUnit (D u) :=
    hD (Units.isOpen.mem_nhds (show IsUnit (D 0) by rw [hD0]; exact isUnit_one))
  obtain ⟨U, W, hU, hU0, hW, hW0, hprod⟩ := mem_nhds_prod_iff'.1 hact
  have hmu : ∀ᶠ u : E in 𝓝 0, ContDiffAt ℝ 1 m (u, 0) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually (hm.eventually (by simp))
  have hau : ∀ᶠ u : E in 𝓝 0, ContDiffAt ℝ 1 a (u, f 0) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually (ha.eventually (by simp))
  filter_upwards [hU.mem_nhds hU0, hf.eventually (by simp), hmu, hau, hunits, hr]
    with u hu hfu hmu hau hDu hm0
  have heq : (fun v : E ↦ f (m (u, v))) =ᶠ[𝓝 0] fun v ↦ a (u, f v) := by
    filter_upwards [hW.mem_nhds hW0] with v hv
    exact hprod ⟨hu, hv⟩
  have hm' : HasFDerivAt (fun v : E ↦ m (u, v)) (D u) 0 :=
    (hmu.differentiableAt one_ne_zero).hasFDerivAt.comp 0
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) u 0)
  have hl' : HasFDerivAt (f ∘ fun v : E ↦ m (u, v)) ((fderiv ℝ f u).comp (D u)) 0 := by
    have h : DifferentiableAt ℝ f (m (u, 0)) := by
      rw [hm0]
      exact hfu.differentiableAt one_ne_zero
    simpa only [hm0, Function.comp_apply] using h.hasFDerivAt.comp 0 hm'
  have ha' := (hau.differentiableAt one_ne_zero).hasFDerivAt.comp (f 0)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) u (f 0))
  have hr' := ha'.comp 0 (hf.differentiableAt one_ne_zero).hasFDerivAt
  have H := (hl'.congr_of_eventuallyEq heq.symm).unique hr'
  have hsurj : Function.Surjective (D u) := by
    obtain ⟨q, hq⟩ := hDu
    intro w
    refine ⟨(↑q⁻¹ : E →L[ℝ] E) w, ?_⟩
    rw [← hq]
    change ((↑q : E →L[ℝ] E) * (↑q⁻¹ : E →L[ℝ] E)) w = w
    simp
  have hRange := congrArg (fun L : E →L[ℝ] V ↦ LinearMap.range L.toLinearMap) H
  change LinearMap.range ((fderiv ℝ f u).toLinearMap.comp (D u).toLinearMap) =
    LinearMap.range (((fderiv ℝ a (u, f 0)).comp (ContinuousLinearMap.inr ℝ E V)).toLinearMap.comp
      (fderiv ℝ f 0).toLinearMap) at hRange
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hsurj), LinearMap.range_comp]
    at hRange
  rw [hRange]
  exact Submodule.finrank_map_le _ _

private theorem split_domain_and_project_range
    {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (D : W →L[ℝ] V) :
    let A := LinearMap.range D.toLinearMap
    let B := LinearMap.ker D.toLinearMap
    ∃ L : W ≃L[ℝ] A × B, ∃ P : V →L[ℝ] A,
      (∀ u : A, P (u : V) = u) ∧
      P.comp (D.comp L.symm.toContinuousLinearMap) = ContinuousLinearMap.fst ℝ A B := by
  let A := LinearMap.range D.toLinearMap
  let B := LinearMap.ker D.toLinearMap
  obtain ⟨C, hBC⟩ := B.exists_isCompl
  obtain ⟨H, hAH⟩ := A.exists_isCompl
  let p := D.toLinearMap.rangeRestrict
  let q := B.projectionOnto C hBC
  have hq : LinearMap.range q = ⊤ := Submodule.range_projectionOnto hBC
  have hpq : IsCompl (LinearMap.ker p) (LinearMap.ker q) := by
    dsimp only [p, q]
    rw [LinearMap.ker_rangeRestrict, Submodule.ker_projectionOnto]
    exact hBC
  let L := (LinearMap.equivProdOfSurjectiveOfIsCompl p q D.toLinearMap.range_rangeRestrict hq
    hpq).toContinuousLinearEquiv
  let P := (A.projectionOnto H hAH).toContinuousLinearMap
  refine ⟨L, P, fun u ↦ Submodule.projectionOnto_apply_left hAH u, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  have h : P (D (L.symm v)) = p (L.symm v) :=
    Submodule.projectionOnto_apply_left hAH (p (L.symm v))
  change P (D (L.symm v)) = v.1
  rw [h]
  exact congrArg Prod.fst (L.apply_symm_apply v)
private theorem chart_conjugation_contDiffAt
    {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace (Model d) G]
    [LieGroup 𝓘(ℝ, Model d) ∞ G] (g : G) :
    ContDiffAt ℝ 1 (⇑(chartAt (Model d) (1 : G)) ∘ MulAut.conj g ∘
      (chartAt (Model d) (1 : G)).symm) (chartAt (Model d) (1 : G) 1) := by
  have h : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) 1 (MulAut.conj g) := by
    change ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) 1
      ((fun z : G ↦ z * g⁻¹) ∘ fun z : G ↦ g * z)
    exact contMDiff_mul_right.comp contMDiff_mul_left
  have H := (contMDiffAt_iff.1 (h (1 : G))).2
  simp only [MulAut.conj_apply, mul_one, mul_inv_cancel,
    ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at H
  exact H

private theorem hasStrictFDerivAt_equiv_of_local_inverse
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : F → E} {x : E} {y : F}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g y)
    (hx : g y = x) (hy : f x = y)
    (hleft : g ∘ f =ᶠ[𝓝 x] id) (hright : f ∘ g =ᶠ[𝓝 y] id) :
    ∃ D : E ≃L[ℝ] F, HasStrictFDerivAt f D.toContinuousLinearMap x := by
  let D := fderiv ℝ f x
  let D' := fderiv ℝ g y
  have hf' : HasFDerivAt f D x := (hf.differentiableAt one_ne_zero).hasFDerivAt
  have hg' : HasFDerivAt g D' y := (hg.differentiableAt one_ne_zero).hasFDerivAt
  have hleft' : D'.comp D = ContinuousLinearMap.id ℝ E :=
    (((hy.symm ▸ hg' : HasFDerivAt g D' (f x)).comp x hf').congr_of_eventuallyEq
      hleft.symm).unique (hasFDerivAt_id x)
  have hright' : D.comp D' = ContinuousLinearMap.id ℝ F :=
    (((hx.symm ▸ hf' : HasFDerivAt f D (g y)).comp y hg').congr_of_eventuallyEq
      hright.symm).unique (hasFDerivAt_id y)
  let L : E ≃L[ℝ] F :=
    { toFun := D
      invFun := D'
      left_inv := fun u ↦ DFunLike.congr_fun hleft' u
      right_inv := fun u ↦ DFunLike.congr_fun hright' u
      map_add' := D.map_add
      map_smul' := D.map_smul
      continuous_toFun := D.continuous
      continuous_invFun := D'.continuous }
  exact ⟨L, hf.hasStrictFDerivAt' hf' one_ne_zero⟩

private theorem adapted_conjugation_derivative
    {d : ℕ} {G E F : Type*} [Group G] [TopologicalSpace G] [ChartedSpace (Model d) G]
    [LieGroup 𝓘(ℝ, Model d) ∞ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : OpenPartialHomeomorph G (E × F)) (hc1 : 1 ∈ c.source) (hc0 : c 1 = 0)
    (a : OpenPartialHomeomorph G (Model d)) (ha : a = chartAt (Model d) (1 : G))
    (h₁ : ContDiffAt ℝ 1 (⇑c ∘ a.symm) (a 1))
    (h₂ : ContDiffAt ℝ 1 (⇑a ∘ c.symm) 0) (g : G) :
    ∃ D : (E × F) ≃L[ℝ] (E × F),
      HasStrictFDerivAt (⇑c ∘ MulAut.conj g ∘ c.symm) D.toContinuousLinearMap 0 := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, Model d) ∞
  have ha1 : 1 ∈ a.source := by subst a; exact mem_chart_source _ _
  have hcT := c.map_source hc1
  rw [hc0] at hcT
  have hcS : c.symm 0 = 1 := by simpa only [hc0] using c.left_inv hc1
  have hcTend : Tendsto c.symm (𝓝 0) (𝓝 1) := by
    have h := (c.continuousAt_symm hcT).tendsto
    rwa [hcS] at h
  have hcg (k : G) : Tendsto (MulAut.conj k) (𝓝 (1 : G)) (𝓝 1) := by
    have h : Continuous (fun y : G ↦ k * y * k⁻¹) :=
      (continuous_const.mul continuous_id).mul continuous_const
    exact h.tendsto' _ _ (by simp)
  let f (k : G) := ⇑c ∘ MulAut.conj k ∘ c.symm
  have hzero (k : G) : f k 0 = 0 := by
    change c (MulAut.conj k (c.symm 0)) = 0
    rw [hcS, map_one, hc0]
  have hdiff (k : G) : ContDiffAt ℝ 1 (f k) 0 := by
    have hχ : ContDiffAt ℝ 1 (⇑a ∘ MulAut.conj k ∘ a.symm) (a 1) := by
      subst a
      exact chart_conjugation_contDiffAt k
    have hval (k : G) : (⇑a ∘ MulAut.conj k ∘ a.symm) (a 1) = a 1 := by
      simp [a.left_inv ha1]
    have h₁' : ContDiffAt ℝ 1 (⇑c ∘ a.symm) ((⇑a ∘ MulAut.conj k ∘ a.symm) (a 1)) := by
      rw [hval k]
      exact h₁
    have hχA := h₁'.comp (a 1) hχ
    have hχA' : ContDiffAt ℝ 1 ((⇑c ∘ a.symm) ∘ ⇑a ∘ MulAut.conj k ∘ a.symm)
        ((⇑a ∘ c.symm) (0 : E × F)) := by
      simpa only [Function.comp_apply, hcS] using hχA
    have hχB := hχA'.comp (0 : E × F) h₂
    apply hχB.congr_of_eventuallyEq
    filter_upwards [hcTend (a.open_source.mem_nhds ha1),
      ((hcg k).comp hcTend) (a.open_source.mem_nhds ha1)] with v hv hvk
    change c (MulAut.conj k (c.symm v)) =
      c (a.symm (a (MulAut.conj k (a.symm (a (c.symm v))))))
    have hv' : c.symm v ∈ a.source := hv
    have hvk' : MulAut.conj k (c.symm v) ∈ a.source := hvk
    rw [a.left_inv hv', a.left_inv hvk']
  have hleft (k : G) : f k⁻¹ ∘ f k =ᶠ[𝓝 0] id := by
    filter_upwards [c.open_target.mem_nhds hcT,
      ((hcg k).comp hcTend) (c.open_source.mem_nhds hc1)] with v hv hvk
    have H : MulAut.conj k⁻¹ (MulAut.conj k (c.symm v)) = c.symm v := by
      simp only [MulAut.conj_apply, inv_inv]
      group
    change c (MulAut.conj k⁻¹ (c.symm (c (MulAut.conj k (c.symm v))))) = v
    rw [c.left_inv (show MulAut.conj k (c.symm v) ∈ c.source from hvk), H, c.right_inv hv]
  exact hasStrictFDerivAt_equiv_of_local_inverse (hdiff g) (hdiff g⁻¹) (hzero g⁻¹) (hzero g)
    (hleft g) (by simpa only [inv_inv] using hleft g⁻¹)

private def centeredChart (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] (x : M) : OpenPartialHomeomorph M (Model n) :=
  (chartAt (Model n) x).transHomeomorph (Homeomorph.addRight (-(chartAt (Model n) x x)))

private theorem centeredChart_apply {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] (x y : M) :
    centeredChart n x y = chartAt (Model n) x y - chartAt (Model n) x x := by
  rfl

private theorem centeredChart_symm_apply {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] (x : M) (v : Model n) :
    (centeredChart n x).symm v = (chartAt (Model n) x).symm (v + chartAt (Model n) x x) := by
  change (chartAt (Model n) x).symm (v + - -(chartAt (Model n) x x)) = _
  rw [neg_neg]

private theorem centeredChart_mem_source {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] (x : M) : x ∈ (centeredChart n x).source :=
  mem_chart_source _ _

private theorem centeredChart_self {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] (x : M) : centeredChart n x x = 0 := by
  rw [centeredChart_apply, sub_self]

private structure OrbitTransversal {d n : ℕ} {G M : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (Model d) G] [TopologicalSpace M] [ChartedSpace (Model n) M]
    [MulAction G M] (x : M) where
  t : LinearMap.range (fderiv ℝ (fun u : Model d ↦
    centeredChart n x ((centeredChart d (1 : G)).symm u • x)) 0).toLinearMap → G
  one : t 0 = 1
  smooth : ContDiffAt ℝ 1 (centeredChart d (1 : G) ∘ t) 0
  continuous : ContinuousAt t 0
  tangent : HasFDerivAt (fun a ↦ centeredChart n x (t a • x))
    (Submodule.subtypeL _) 0
  covers (U : Set _) (hU : IsOpen U) (h0 : 0 ∈ U) :
    ∃ V : Set G, IsOpen V ∧ (MulAction.stabilizer G x : Set G) ⊆ V ∧
      ∀ g ∈ V, ∃ a ∈ U, ∃ k : MulAction.stabilizer G x, g = t a * (k : G)

set_option maxHeartbeats 1000000 in
/- The zero fiber is the stabilizer. Fixing the vertical coordinate gives a transversal to its right cosets. -/
private theorem orbit_normal_form
    {d n : ℕ} {G M : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (Model d) G] [LieGroup 𝓘(ℝ, Model d) ∞ G]
    [TopologicalSpace M] [ChartedSpace (Model n) M] [MulAction G M]
    [ContMDiffSMul 𝓘(ℝ, Model d) 𝓘(ℝ, Model n) ∞ G M] (x : M) :
    Nonempty (OrbitTransversal (d := d) (n := n) (G := G) x) ∧
    ∃ (E : Submodule ℝ (Model d)) (A : Submodule ℝ (Model n))
      (c : OpenPartialHomeomorph G (E × A)),
      1 ∈ c.source ∧ c 1 = 0 ∧
      (∀ y ∈ c.source, y ∈ MulAction.stabilizer G x ↔ (c y).2 = 0) ∧
      (∀ g : G, ∃ D : (E × A) ≃L[ℝ] (E × A),
        HasStrictFDerivAt (⇑c ∘ MulAut.conj g ∘ c.symm) D.toContinuousLinearMap 0) := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, Model d) ∞
  let cg := centeredChart d (1 : G)
  let cx := centeredChart n x
  let f : Model d → Model n := fun u ↦ cx (cg.symm u • x)
  have hfdata := smooth_orbit_in_fixed_charts (d := d) (n := n) (G := G) x
  dsimp only at hfdata
  simp only [← centeredChart_symm_apply, ← centeredChart_apply] at hfdata
  obtain ⟨hf0, hf, hm, ha, hl, hr, heq⟩ := hfdata
  have hf0 : f 0 = 0 := hf0
  have hf : ContDiffAt ℝ 1 f 0 := hf
  have hRank := rank_bound_of_local_orbit f _ _ hf hm ha hl hr heq
  let D := fderiv ℝ f 0
  let A := LinearMap.range D.toLinearMap
  let E := LinearMap.ker D.toLinearMap
  obtain ⟨L, P, hPA, hP⟩ := split_domain_and_project_range D
  change P.comp (D.comp L.symm.toContinuousLinearMap) = ContinuousLinearMap.fst ℝ A E at hP
  let F : A × E → Model n := f ∘ L.symm
  have hF0 : F 0 = 0 := by simp [F, hf0]
  have hF : ContDiffAt ℝ 1 F 0 :=
    (by simpa only [map_zero] using hf : ContDiffAt ℝ 1 f (L.symm 0)).comp 0
      L.symm.contDiff.contDiffAt
  have hFD (z : A × E) (hz : DifferentiableAt ℝ f (L.symm z)) :
      HasFDerivAt F ((fderiv ℝ f (L.symm z)).comp L.symm.toContinuousLinearMap) z :=
    hz.hasFDerivAt.comp z L.symm.hasFDerivAt
  have hDR : HasFDerivAt F (D.comp L.symm.toContinuousLinearMap) 0 := by
    have h0 : DifferentiableAt ℝ f (L.symm 0) := by
      rw [map_zero]; exact hf.differentiableAt one_ne_zero
    simpa only [map_zero] using hFD 0 h0
  have hFP : P.comp (fderiv ℝ F 0) = ContinuousLinearMap.fst ℝ A E := by
    rwa [hDR.fderiv]
  have hFRank : ∀ᶠ z : A × E in 𝓝 0,
      Module.finrank ℝ (LinearMap.range (fderiv ℝ F z).toLinearMap) ≤ Module.finrank ℝ A := by
    have hL : Tendsto L.symm (𝓝 0) (𝓝 0) :=
      L.symm.continuous.tendsto' _ _ L.symm.map_zero
    filter_upwards [hL.eventually hRank, hL.eventually (hf.eventually (by simp))] with z hz hz'
    change ContDiffAt ℝ 1 f (L.symm z) at hz'
    rw [(hFD z (hz'.differentiableAt one_ne_zero)).fderiv]
    refine le_trans (Submodule.finrank_mono ?_) hz
    rintro v ⟨w, rfl⟩
    exact ⟨L.symm w, rfl⟩
  letI : CompleteSpace A := FiniteDimensional.complete ℝ A
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨e, U, S, hU, hS, hU0, hS0, hUS, he0, heS0, heDiff, heval, heinv, heinvD, hfiber, hzero⟩ :=
    coordinate_plane_of_constant_rank hF0 hF hFRank hFP
  let cg' := cg.transHomeomorph L.toHomeomorph
  let b := cg'.trans e
  have hcg1 : 1 ∈ cg.source := centeredChart_mem_source _
  have hcg0 : cg 1 = 0 := centeredChart_self _
  have hex : x ∈ cx.source := centeredChart_mem_source _
  have heT : (0 : A × E) ∈ e.target := hUS ⟨hU0, hS0⟩
  have heS : e.symm (0 : A × E) = 0 := by
    simpa only [he0] using e.left_inv heS0
  have hcgS : cg.symm (0 : Model d) = 1 := by simpa only [hcg0] using cg.left_inv hcg1
  have hbS : b.symm (0 : A × E) = 1 := by
    change cg.symm (L.symm (e.symm 0)) = 1
    rw [heS, map_zero, hcgS]
  have hb0 : b 1 = 0 := by
    change e (L (cg 1)) = 0
    rw [hcg0, map_zero, he0]
  have hbT : (0 : A × E) ∈ b.target := by
    refine ⟨heT, ?_⟩
    change L.symm (e.symm 0) ∈ cg.target
    rw [heS, map_zero, ← hcg0]
    exact cg.map_source hcg1
  have hbTend : Tendsto b.symm (𝓝 0) (𝓝 1) :=
    hbS ▸ (b.continuousAt_symm hbT : Tendsto b.symm (𝓝 0) (𝓝 (b.symm 0)))
  have horbit : Continuous fun g : G ↦ g • x :=
    (show ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, Model n) 1 (fun g : G ↦ g • x) from
      contMDiff_id.smul contMDiff_const).continuous
  have hgo : ∀ᶠ z : A × E in 𝓝 0, z ∈ (U ×ˢ S) ∩ b.target ∧ b.symm z • x ∈ cx.source :=
    inter_mem (inter_mem ((hU.prod hS).mem_nhds ⟨hU0, hS0⟩) (b.open_target.mem_nhds hbT))
      (((horbit.tendsto' 1 x (one_smul _ _)).comp hbTend) (cx.open_source.mem_nhds hex))
  obtain ⟨U', S', hU', hU'0, hS', hS'0, hsub⟩ := mem_nhds_prod_iff'.1 hgo
  have hmem (a : A) (ha : a ∈ U') (u : E) (hu : u ∈ S') :=
    hsub (show (a, u) ∈ U' ×ˢ S' from ⟨ha, hu⟩)
  let t : A → G := fun a ↦ b.symm (a, 0)
  have ht0 : t 0 = 1 := hbS
  have hlocal (a : A) (ha : a ∈ U') (u : E) (hu : u ∈ S') :
      b.symm (a, u) • x = t a • x := by
    have hz := hmem a ha u hu
    have hz' := hmem a ha 0 hS'0
    exact cx.injOn hz.2 hz'.2 (hfiber a hz.1.1.1 u hz.1.1.2)
  have hcoords : (⇑cg ∘ t) =ᶠ[𝓝 0] fun a : A ↦ L.symm (e.symm (a, 0)) := by
    filter_upwards [hU'.mem_nhds hU'0] with a ha
    have h := (hmem a ha 0 hS'0).1.2.2
    change L.symm (e.symm (a, 0)) ∈ cg.target at h
    exact cg.right_inv h
  let j (a : A) : A × E := (a, 0)
  have hj0 : j 0 = 0 := rfl
  have hJ : ContDiffAt ℝ 1 j 0 := contDiffAt_id.prodMk contDiffAt_const
  have hIe : ContDiffAt ℝ 1 (e.symm ∘ j) 0 := (hj0.symm ▸ heinv).comp 0 hJ
  have htSmooth : ContDiffAt ℝ 1 (⇑cg ∘ t) 0 :=
    (L.symm.contDiff.contDiffAt.comp 0 hIe).congr_of_eventuallyEq hcoords
  have htCont : ContinuousAt t 0 := (hj0.symm ▸ b.continuousAt_symm hbT).comp hJ.continuousAt
  have hDval (a : A) : D (L.symm (a, 0)) = (a : Model n) := by
    let u : A := ⟨D (L.symm (a, 0)), LinearMap.mem_range_self _ _⟩
    have hp : P (u : Model n) = a := DFunLike.congr_fun hP (a, 0)
    have hu : P (u : Model n) = u := hPA u
    exact congrArg Subtype.val (hu.symm.trans hp)
  have htDeriv : HasFDerivAt (fun a : A ↦ cx (t a • x)) A.subtypeL 0 := by
    have hdj : HasFDerivAt j (ContinuousLinearMap.inl ℝ A E) 0 :=
      hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : A) (0 : E)
    have hde : HasFDerivAt (⇑e.symm ∘ j)
        ((ContinuousLinearMap.id ℝ (A × E)).comp (ContinuousLinearMap.inl ℝ A E)) 0 :=
      (hj0.symm ▸ heinvD).comp 0 hdj
    have hi0 : (e.symm ∘ j) 0 = 0 := heS
    have hd := (hi0.symm ▸ hDR).comp 0 hde
    change HasFDerivAt (fun a : A ↦ cx (t a • x)) _ 0 at hd
    apply hd.congr_fderiv
    apply ContinuousLinearMap.ext
    exact hDval
  constructor
  · refine ⟨⟨t, ht0, htSmooth, htCont, htDeriv, ?_⟩⟩
    intro W hW hW0
    let R := (U' ∩ W) ×ˢ S'
    have hR : IsOpen R := (hU'.inter hW).prod hS'
    have hR0 : (0 : A × E) ∈ R := ⟨⟨hU'0, hW0⟩, hS'0⟩
    let V0 := b.source ∩ b ⁻¹' R
    have hV0 : IsOpen V0 := b.isOpen_inter_preimage hR
    have hV01 : (1 : G) ∈ V0 := by rw [← hbS]; exact ⟨b.map_target hbT, by rw [mem_preimage, b.right_inv hbT]; exact hR0⟩
    let V := ⋃ k : MulAction.stabilizer G x, (Homeomorph.mulRight (k : G)) '' V0
    refine ⟨V, isOpen_iUnion fun k ↦ (Homeomorph.mulRight (k : G)).isOpenMap _ hV0,
      fun g hg ↦ mem_iUnion.2 ⟨⟨g, hg⟩, 1, hV01, one_mul g⟩, ?_⟩
    intro g hg
    obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.1 hg
    let a := (b y).1
    have hya : y • x = t a • x := by
      have hh := hlocal a hy.2.1.1 (b y).2 hy.2.2
      exact (b.left_inv hy.1) ▸ hh
    have hk : (t a)⁻¹ * y ∈ MulAction.stabilizer G x :=
      MulAction.mem_stabilizer_iff.2 (by rw [mul_smul, hya, inv_smul_smul])
    refine ⟨a, hy.2.1.2, ⟨(t a)⁻¹ * y * k, Subgroup.mul_mem _ hk k.2⟩, ?_⟩
    change y * (k : G) = t a * ((t a)⁻¹ * y * k)
    group
  · let w := (ContinuousLinearEquiv.prodComm ℝ A E).toHomeomorph
    let c := ((b.symm.restrOpen (U' ×ˢ S') (hU'.prod hS')).symm).transHomeomorph w
    have hc1 : (1 : G) ∈ c.source := by
      change (1 : G) ∈ b.source ∩ b ⁻¹' (U' ×ˢ S')
      rw [← hbS]
      exact ⟨b.map_target hbT, by rw [mem_preimage, b.right_inv hbT]; exact ⟨hU'0, hS'0⟩⟩
    have hc0 : c 1 = 0 := by change w (b 1) = 0; rw [hb0]; rfl
    refine ⟨E, A, c, hc1, hc0, ?_, ?_⟩
    · intro y hy
      have hy' : y ∈ b.source ∩ b ⁻¹' (U' ×ˢ S') := hy
      change y • x = x ↔ (b y).1 = 0
      have hh := hmem (b y).1 hy'.2.1 (b y).2 hy'.2.2
      have hcx : y • x ∈ cx.source := (b.left_inv hy'.1) ▸ hh.2
      have H := hzero (b y) hh.1.1
      change cx (b.symm (b y) • x) = 0 ↔ (b y).1 = 0 at H
      rw [b.left_inv hy'.1] at H
      rw [← H, ← centeredChart_self x]
      exact ⟨congrArg cx, cx.injOn hcx hex⟩
    · intro g
      let a := chartAt (Model d) (1 : G)
      apply adapted_conjugation_derivative c hc1 hc0 a rfl _ _ g
      · let j (z : Model d) : A × E := L (z - a 1)
        have hj : ContDiffAt ℝ 1 j (a 1) :=
          L.contDiff.contDiffAt.comp _ (contDiffAt_id.sub contDiffAt_const)
        have hh : ContDiffAt ℝ 1 e (j (a 1)) := by
          change ContDiffAt ℝ 1 e (L (a 1 - a 1))
          simpa only [sub_self, map_zero] using heDiff
        have heJ : ContDiffAt ℝ 1 (⇑e ∘ j) (a 1) := hh.comp (a 1) hj
        have hw : ContDiff ℝ 1 (ContinuousLinearEquiv.prodComm ℝ A E) :=
          (ContinuousLinearEquiv.prodComm ℝ A E).contDiff
        apply (hw.contDiffAt.comp (a 1) heJ).congr_of_eventuallyEq
        filter_upwards [a.open_target.mem_nhds (a.map_source (mem_chart_source _ _))] with z hz
        change w (e (L (a (a.symm z) - a 1))) = w (e (L (z - a 1)))
        rw [a.right_inv hz]
      · let sw := ContinuousLinearEquiv.prodComm ℝ E A
        have hsw : ContDiffAt ℝ 1 (⇑sw) (0 : E × A) := sw.contDiff.contDiffAt
        have hei : ContDiffAt ℝ 1 e.symm (sw 0) := by rw [map_zero]; exact heinv
        have hEs : ContDiffAt ℝ 1 (⇑e.symm ∘ sw) (0 : E × A) := hei.comp 0 hsw
        have hLs : ContDiffAt ℝ 1 (⇑L.symm ∘ ⇑e.symm ∘ sw) (0 : E × A) :=
          L.symm.contDiff.contDiffAt.comp 0 hEs
        have hz : ContDiffAt ℝ 1 (fun z : E × A ↦ L.symm (e.symm (sw z)) + a 1) 0 :=
          hLs.add contDiffAt_const
        apply hz.congr_of_eventuallyEq
        have hcT : 0 ∈ c.target := hc0 ▸ c.map_source hc1
        filter_upwards [c.open_target.mem_nhds hcT] with z hz
        have H : L.symm (e.symm (sw z)) ∈ cg.target := hz.1.2
        change a (cg.symm (L.symm (e.symm (sw z)))) = _
        rw [centeredChart_symm_apply]
        apply a.right_inv
        change L.symm (e.symm (sw z)) + - -(a 1) ∈ a.target at H
        simpa only [neg_neg] using H

private theorem centeredChart_contMDiffAt {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M] {x y : M}
    (hy : y ∈ (centeredChart n x).source) :
    ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) 1 (centeredChart n x) y := by
  have h : ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) 1 (chartAt (Model n) x) y :=
    contMDiffOn_chart.contMDiffAt ((chartAt (Model n) x).open_source.mem_nhds hy)
  exact (contDiffAt_id.sub contDiffAt_const).comp_contMDiffAt h

private theorem centeredChart_symm_contMDiffAt {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M] {x : M} {v : Model n}
    (hv : v ∈ (centeredChart n x).target) :
    ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) 1 (centeredChart n x).symm v := by
  let c := chartAt (Model n) x
  have hv' : v + c x ∈ c.target := by
    change v + - -(c x) ∈ c.target at hv
    simpa only [neg_neg] using hv
  have h : ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) 1 c.symm (v + c x) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hv')
  have ha : ContDiffAt ℝ 1 (fun u : Model n ↦ u + c x) v :=
    contDiffAt_id.add contDiffAt_const
  have H := h.comp v ha.contMDiffAt
  have heq : (⇑(centeredChart n x).symm : Model n → M) = c.symm ∘ (fun u ↦ u + c x) :=
    funext (centeredChart_symm_apply x)
  rw [heq]
  exact H

private theorem action_in_centered_charts
    {d n : ℕ} {G M : Type*} [Group G] [TopologicalSpace G] [ChartedSpace (Model d) G]
    [LieGroup 𝓘(ℝ, Model d) ∞ G]
    [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
    [MulAction G M] [ContMDiffSMul 𝓘(ℝ, Model d) 𝓘(ℝ, Model n) ∞ G M]
    (g : G) (x y : M) (p : Model d × Model n)
    (hg : p.1 ∈ (centeredChart d g).target) (hx : p.2 ∈ (centeredChart n x).target)
    (hy : (centeredChart d g).symm p.1 • (centeredChart n x).symm p.2 ∈ (centeredChart n y).source) :
    ContDiffAt ℝ 1 (fun q : Model d × Model n ↦ centeredChart n y
      ((centeredChart d g).symm q.1 • (centeredChart n x).symm q.2)) p := by
  have hg' := (centeredChart_symm_contMDiffAt hg).comp p
    (contDiff_fst.contDiffAt (x := p)).contMDiffAt
  have hx' := (centeredChart_symm_contMDiffAt hx).comp p
    (contDiff_snd.contDiffAt (x := p)).contMDiffAt
  have h := (centeredChart_contMDiffAt hy).comp p (hg'.smul hx')
  exact h.contDiffAt

private theorem stabilizer_chart_action
    {d n : ℕ} {G M : Type*} [Group G] [TopologicalSpace G] [ChartedSpace (Model d) G]
    [LieGroup 𝓘(ℝ, Model d) ∞ G] [EMetricSpace M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℝ, Model n) ∞ M]
    [MulAction G M] [ContMDiffSMul 𝓘(ℝ, Model d) 𝓘(ℝ, Model n) ∞ G M]
    (hi : ∀ g : G, Isometry (fun z : M ↦ g • z)) (x : M) :
    let cx := centeredChart n x
    let K := MulAction.stabilizer G x
    let act : K → Model n → Model n := fun k v ↦ cx ((k : G) • cx.symm v)
    let D : Model n × K → Model n →L[ℝ] Model n := fun p ↦ fderiv ℝ (act p.2) p.1
    ∃ W : Set (Model n), IsOpen W ∧ 0 ∈ W ∧ W ⊆ cx.target ∧
      (∀ k, MapsTo (act k) W W) ∧ (∀ k, act k 0 = 0) ∧
      (∀ k l v, v ∈ W → act (k * l) v = act k (act l v)) ∧
      (∀ v ∈ W, act 1 v = v) ∧
      ContinuousOn (fun p : Model n × K ↦ act p.2 p.1) (W ×ˢ univ) ∧
      ContinuousOn D (W ×ˢ univ) ∧ (∀ v ∈ W, ∀ k, HasFDerivAt (act k) (D (v, k)) v) := by
  dsimp only
  let cx := centeredChart n x
  let K := MulAction.stabilizer G x
  let act (k : K) (v : Model n) := cx ((k : G) • cx.symm v)
  let D (p : Model n × K) := fderiv ℝ (act p.2) p.1
  have hxs : x ∈ cx.source := centeredChart_mem_source _
  have hx0 : cx x = 0 := centeredChart_self _
  have hx'0 : cx.symm 0 = x := by simpa only [hx0] using cx.left_inv hxs
  have hfix (k : K) : (k : G) • x = x := MulAction.mem_stabilizer_iff.1 k.2
  obtain ⟨r, hr, hrx⟩ := EMetric.mem_nhds_iff.1 (cx.open_source.mem_nhds hxs)
  let W := cx '' Metric.eball x r
  have hW : IsOpen W := cx.isOpen_image_of_subset_source Metric.isOpen_eball hrx
  have hW0 : 0 ∈ W := ⟨x, Metric.mem_eball_self hr, hx0⟩
  have hWT : W ⊆ cx.target := image_subset_iff.2 fun v hv ↦ cx.map_source (hrx hv)
  have hW' {v : Model n} (hv : v ∈ W) : cx.symm v ∈ Metric.eball x r := by
    obtain ⟨z, hz, rfl⟩ := hv
    rwa [cx.left_inv (hrx hz)]
  have hsmul {v : Model n} (hv : v ∈ W) (k : K) : (k : G) • cx.symm v ∈ Metric.eball x r := by
    change edist ((k : G) • cx.symm v) x < r
    rw [← hfix k, (hi k).edist_eq]
    exact hW' hv
  have hact (k : K) : MapsTo (act k) W W := fun v hv ↦ ⟨_, hsmul hv k, rfl⟩
  have hn (k : K) : act k 0 = 0 := by simp only [act, hx'0, hfix, hx0]
  have hm (k l : K) (v : Model n) (hv : v ∈ W) : act (k * l) v = act k (act l v) := by
    change cx (((k : G) * (l : G)) • cx.symm v) =
      cx ((k : G) • cx.symm (cx ((l : G) • cx.symm v)))
    rw [cx.left_inv (hrx (hsmul hv l)), mul_smul]
  have h1 (v : Model n) (hv : v ∈ W) : act 1 v = v := by
    change cx ((1 : G) • cx.symm v) = v
    rw [one_smul, cx.right_inv (hWT hv)]
  refine ⟨W, hW, hW0, hWT, hact, hn, hm, h1, ?_, ?_, ?_⟩
  · have hpair : ContinuousOn (fun p : Model n × K ↦ ((p.2 : G), cx.symm p.1))
        (W ×ˢ univ) :=
      (continuous_subtype_val.comp continuous_snd).continuousOn.prodMk
        (cx.continuousOn_symm.comp continuous_fst.continuousOn fun p hp ↦ hWT hp.1)
    have hs : Continuous (fun p : G × M ↦ p.1 • p.2) :=
      (show ContMDiff (𝓘(ℝ, Model d).prod 𝓘(ℝ, Model n)) 𝓘(ℝ, Model n) 1
          (fun p : G × M ↦ p.1 • p.2) from ContMDiffSMul.contMDiff_smul).continuous
    exact cx.continuousOn.comp (hs.comp_continuousOn hpair) fun p hp ↦ hrx (hsmul hp.1 p.2)
  · intro p hp
    let cg := centeredChart d (p.2 : G)
    let f (q : Model d × Model n) := cx (cg.symm q.1 • cx.symm q.2)
    let q (z : Model n × K) := (cg (z.2 : G), z.1)
    let L (z : Model d × Model n) :=
      (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ (Model d) (Model n))
    have hgs : (p.2 : G) ∈ cg.source := centeredChart_mem_source _
    have huv : ContinuousAt (fun z : Model n × K ↦ (z.2 : G)) p :=
      (continuous_subtype_val.comp continuous_snd).continuousAt
    have hcg : ContinuousAt (⇑cg) (p.2 : G) := cg.continuousAt hgs
    have hq : ContinuousAt q p := (ContinuousAt.comp (f := fun z : Model n × K ↦ (z.2 : G)) hcg huv).prodMk continuous_fst.continuousAt
    have hs : ContDiffAt ℝ 1 f (q p) :=
      action_in_centered_charts (p.2 : G) x x (q p) (cg.map_source hgs) (hWT hp.1)
        (by change cg.symm (cg (p.2 : G)) • cx.symm p.1 ∈ cx.source
            rw [cg.left_inv hgs]; exact hrx (hsmul hp.1 p.2))
    have hL : ContinuousAt L (q p) := (hs.continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const
    have hsome : ∀ᶠ z in 𝓝[W ×ˢ (univ : Set K)] p, D z = L (q z) := by
      have hgs' : ContinuousAt (fun z : Model n × K ↦ (z.2 : G)) p := huv
      filter_upwards [self_mem_nhdsWithin,
        (mem_nhdsWithin_of_mem_nhds (hgs' (cg.open_source.mem_nhds hgs)))] with z hz hzG
      have hzd : ContDiffAt ℝ 1 f (q z) :=
        action_in_centered_charts (p.2 : G) x x (q z) (cg.map_source hzG) (hWT hz.1)
          (by change cg.symm (cg (z.2 : G)) • cx.symm z.1 ∈ cx.source
              rw [cg.left_inv hzG]; exact hrx (hsmul hz.1 z.2))
      have hf := (hzd.differentiableAt one_ne_zero).hasFDerivAt.comp z.1
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) (cg (z.2 : G)) z.1)
      change HasFDerivAt (fun u ↦ cx (cg.symm (cg (z.2 : G)) • cx.symm u)) (L (q z)) z.1 at hf
      rw [cg.left_inv hzG] at hf
      exact hf.fderiv
    exact (hL.comp hq).continuousWithinAt.congr_of_eventuallyEq_of_mem hsome hp
  · intro v hv k
    let cg := centeredChart d (k : G)
    have hgs : (k : G) ∈ cg.source := centeredChart_mem_source _
    have H : ContDiffAt ℝ 1 (fun q : Model d × Model n ↦ cx
        (cg.symm q.1 • cx.symm q.2)) (cg k, v) :=
      action_in_centered_charts (k : G) x x (cg k, v) (cg.map_source hgs) (hWT hv)
        (by change cg.symm (cg (k : G)) • cx.symm v ∈ cx.source
            rw [cg.left_inv hgs]; exact hrx (hsmul hv k))
    have H' := H.comp v (contDiffAt_const.prodMk contDiffAt_id :
      ContDiffAt ℝ 1 (fun u : Model n ↦ (cg k, u)) v)
    change ContDiffAt ℝ 1 (fun u ↦ cx (cg.symm (cg (k : G)) • cx.symm u)) v at H'
    rw [cg.left_inv hgs] at H'
    exact (H'.differentiableAt one_ne_zero).hasFDerivAt

private theorem continuous_fiber
    {K E V : Type*} [TopologicalSpace K] [TopologicalSpace E] [TopologicalSpace V]
    {W : Set E} {D : E × K → V} (hD : ContinuousOn D (W ×ˢ univ))
    (x : E) (hx : x ∈ W) : Continuous (fun k : K ↦ D (x, k)) :=
  continuousOn_univ.1 (hD.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun k _ ↦ ⟨hx, mem_univ _⟩))

private theorem continuousOn_compact_parameter_integral
    {K E V : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [TopologicalSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure K} [IsProbabilityMeasure μ] {W : Set E}
    {D : E × K → V} (hD : ContinuousOn D (W ×ˢ univ)) :
    ContinuousOn (fun x ↦ ∫ k, D (x, k) ∂μ) W := by
  have hi (x : E) (hx : x ∈ W) : Integrable (fun k : K ↦ D (x, k)) μ :=
    (continuous_fiber hD x hx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  intro x hx
  apply Metric.continuousWithinAt_iff'.2
  intro ε hε
  obtain ⟨U, hU, hu⟩ :=
    IsCompact.mem_uniformity_of_prod (f := fun x k ↦ D (x, k))
      (isCompact_univ : IsCompact (univ : Set K)) hD hx (Metric.dist_mem_uniformity (half_pos hε))
  filter_upwards [hU, self_mem_nhdsWithin] with y hy hyW
  rw [dist_eq_norm, ← integral_sub (hi y hyW) (hi x hx)]
  apply lt_of_le_of_lt (norm_integral_le_of_norm_le_const (C := ε / 2) ?_)
  · simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using half_lt_self hε
  · exact Eventually.of_forall fun k ↦ (by
      have H : dist (D (y, k)) (D (x, k)) < ε / 2 := hu y hy k (mem_univ k)
      rw [dist_eq_norm] at H
      exact H.le)

private theorem contDiffOn_compact_parameter_integral
    {K E V : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {μ : Measure K} [IsProbabilityMeasure μ] {W : Set E} (hW : IsOpen W)
    {F : E × K → V} {D : E × K → E →L[ℝ] V}
    (hF : ContinuousOn F (W ×ˢ univ)) (hD : ContinuousOn D (W ×ˢ univ))
    (hd : ∀ x ∈ W, ∀ k, HasFDerivAt (fun y ↦ F (y, k)) (D (x, k)) x) :
    ContDiffOn ℝ 1 (fun x ↦ ∫ k, F (x, k) ∂μ) W ∧
      ∀ x ∈ W, HasFDerivAt (fun y ↦ ∫ k, F (y, k) ∂μ) (∫ k, D (x, k) ∂μ) x := by
  have hder (x : E) (hx : x ∈ W) :
      HasFDerivAt (fun y ↦ ∫ k, F (y, k) ∂μ) (∫ k, D (x, k) ∂μ) x := by
    obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds hx)
    have hsub := (Metric.closedBall_subset_ball (half_lt_self hr) (x := x)).trans hrW
    have hcompact : IsCompact (Metric.closedBall x (r / 2) ×ˢ (univ : Set K)) :=
      (isCompact_closedBall _ _).prod isCompact_univ
    obtain ⟨C, hC⟩ := hcompact.bddAbove_image (hD.norm.mono (Set.prod_mono_left hsub))
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
      (s := Metric.closedBall x (r / 2)) (bound := fun _ ↦ C)
      (Metric.closedBall_mem_nhds _ (half_pos hr))
    · filter_upwards [hW.mem_nhds hx] with y hy
      exact ((continuous_fiber hF y hy).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).aestronglyMeasurable
    · exact (continuous_fiber hF x hx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact ((continuous_fiber hD x hx).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).aestronglyMeasurable
    · exact Eventually.of_forall fun k y hy ↦ hC (mem_image_of_mem _ ⟨hy, mem_univ k⟩)
    · exact integrable_const _
    · exact Eventually.of_forall fun k y hy ↦ hd y (hsub hy) k
  refine ⟨?_, hder⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen hW]
  refine ⟨fun x hx ↦ (hder x hx).differentiableAt.differentiableWithinAt, ?_⟩
  refine ⟨by simp, ?_⟩
  rw [contDiffOn_zero]
  apply (continuousOn_compact_parameter_integral (μ := μ) hD).congr
  intro x hx
  exact (hder x hx).fderiv

/- Average R k ∘ act k⁻¹ using left Haar probability to produce equivariant coordinates. -/
private theorem compact_group_average_chart
    {K E : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    {W : Set E} (hW : IsOpen W) (hW0 : 0 ∈ W)
    (act : K → E → E) (D : E × K → E →L[ℝ] E)
    (hWact : ∀ k, MapsTo (act k) W W)
    (hfix : ∀ k, act k 0 = 0)
    (hmul : ∀ k l x, x ∈ W → act (k * l) x = act k (act l x))
    (hone : ∀ x ∈ W, act 1 x = x)
    (hact : ContinuousOn (fun p : E × K ↦ act p.2 p.1) (W ×ˢ univ))
    (hD : ContinuousOn D (W ×ˢ univ))
    (hd : ∀ x ∈ W, ∀ k, HasFDerivAt (act k) (D (x, k)) x) :
    ∃ μ : Measure K, ∃ _ : IsProbabilityMeasure μ, ∃ _ : μ.IsMulLeftInvariant,
    ∃ (R : K → E →L[ℝ] E) (F : E → E),
      (∀ k, R k = D (0, k)) ∧ Continuous R ∧ R 1 = 1 ∧
      (∀ k l, R (k * l) = (R k).comp (R l)) ∧
      F 0 = 0 ∧ ContDiffOn ℝ 1 F W ∧ HasFDerivAt F (1 : E →L[ℝ] E) 0 ∧
      ∀ k x, x ∈ W → F (act k x) = R k (F x) := by
  let K₀ : TopologicalSpace.PositiveCompacts K := ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let μ := Measure.haarMeasure K₀
  letI : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := K₀)⟩
  let R (k : K) := D (0, k)
  have hR : Continuous R := continuousOn_univ.1 (hD.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun k _ ↦ ⟨hW0, mem_univ _⟩))
  have hRone : R 1 = 1 := by
    have he : act 1 =ᶠ[𝓝 0] id := Filter.eventually_of_mem (hW.mem_nhds hW0) hone
    exact ((hd 0 hW0 1).congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id 0)
  have hRmul (k l : K) : R (k * l) = (R k).comp (R l) := by
    have H : HasFDerivAt (act k) (R k) (act l 0) := by rw [hfix]; exact hd 0 hW0 k
    have he : act (k * l) =ᶠ[𝓝 0] act k ∘ act l :=
      Filter.eventually_of_mem (hW.mem_nhds hW0) (hmul k l)
    exact ((hd 0 hW0 (k * l)).congr_of_eventuallyEq he.symm).unique (H.comp 0 (hd 0 hW0 l))
  let J (p : E × K) := (R p.2) (act p.2⁻¹ p.1)
  let L (p : E × K) := (R p.2).comp (D (p.1, p.2⁻¹))
  have hinv : Continuous fun p : E × K ↦ (p.1, p.2⁻¹) :=
    continuous_fst.prodMk continuous_snd.inv
  have hmaps : MapsTo (fun p : E × K ↦ (p.1, p.2⁻¹)) (W ×ˢ univ) (W ×ˢ univ) :=
    fun p hp ↦ ⟨hp.1, mem_univ _⟩
  have hJ : ContinuousOn J (W ×ˢ univ) :=
    (hR.comp continuous_snd).continuousOn.clm_apply (hact.comp hinv.continuousOn hmaps)
  have hL : ContinuousOn L (W ×ˢ univ) :=
    (hR.comp continuous_snd).continuousOn.clm_comp (hD.comp hinv.continuousOn hmaps)
  have hj (x : E) (hx : x ∈ W) (k : K) : HasFDerivAt (fun y ↦ J (y, k)) (L (x, k)) x :=
    (R k).hasFDerivAt.comp x (hd x hx k⁻¹)
  obtain ⟨hF, hFd⟩ := contDiffOn_compact_parameter_integral (μ := μ) hW hJ hL hj
  let F (x : E) := ∫ k, J (x, k) ∂μ
  refine ⟨μ, inferInstance, inferInstance, R, F, fun _ ↦ rfl, hR, hRone, hRmul, ?_, hF, ?_, ?_⟩
  · simp [F, J, hfix]
  · have h := hFd 0 hW0
    change HasFDerivAt F (∫ k, L (0, k) ∂μ) 0 at h
    convert h using 1
    have hL0 (k : K) : L (0, k) = 1 := by
      change (R k).comp (R k⁻¹) = 1
      rw [← hRmul, mul_inv_cancel, hRone]
    simp [hL0]
  · intro k x hx
    have hJx : Continuous (fun l : K ↦ J (x, l)) :=
      continuousOn_univ.1 (hJ.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun l _ ↦ ⟨hx, mem_univ _⟩))
    have hInt := hJx.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
    change (∫ l, J (act k x, l) ∂μ) = R k (∫ l, J (x, l) ∂μ)
    rw [← integral_mul_left_eq_self (fun l ↦ J (act k x, l)) k,
      ← (R k).integral_comp_comm hInt]
    apply integral_congr_ae
    exact Eventually.of_forall fun l ↦ by
      change R (k * l) (act (k * l)⁻¹ (act k x)) = R k (R l (act l⁻¹ x))
      rw [← hmul _ _ _ hx, show (k * l)⁻¹ * k = l⁻¹ by group, hRmul]
      rfl

/- Average the conjugates of a projection onto A, then take the kernel. -/
private theorem invariant_complement
    {K E : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (R : K → E →L[ℝ] E) (hR : Continuous R) (h1 : R 1 = 1)
    (hmul : ∀ k l, R (k * l) = (R k).comp (R l))
    (A : Submodule ℝ E) (hA : ∀ k, MapsTo (R k) A A) :
    ∃ (B : Submodule ℝ E) (L : (A × B) ≃L[ℝ] E) (ρ : K → B ≃L[ℝ] B),
      (∀ p : A × B, L p = (p.1 : E) + (p.2 : E)) ∧
      (∀ k (b : B), (ρ k b : E) = R k b) ∧
      Continuous (fun p : K × B ↦ ρ p.1 p.2) := by
  obtain ⟨C, hAC⟩ := A.exists_isCompl
  let P := (A.projectionOnto C hAC).toContinuousLinearMap
  let P' := A.subtypeL.comp P
  have hP (a : E) (ha : a ∈ A) : P' a = a :=
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hAC ⟨a, ha⟩)
  let J (k : K) := (R k).comp (P'.comp (R k⁻¹))
  let Q : E →L[ℝ] E := ∫ k, J k ∂μ
  have hJ : Continuous J := hR.clm_comp (continuous_const.clm_comp (hR.comp continuous_inv))
  have hi : Integrable J μ :=
    hJ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hQ (v : E) : Q v = ∫ k, J k v ∂μ := ContinuousLinearMap.integral_apply hi v
  have hjA (v : E) (k : K) : J k v ∈ A := hA k (P (R k⁻¹ v)).2
  have hQA (v : E) : Q v ∈ A := by
    have h := (P'.integral_comp_comm (hi.apply_continuousLinearMap v)).symm
    have heq (k : K) : P' (J k v) = J k v := hP _ (hjA v k)
    rw [hQ]
    change (∫ k, J k v ∂μ) ∈ A
    have hh : P' (∫ k, J k v ∂μ) = ∫ k, J k v ∂μ := by simpa only [heq] using h
    rw [← hh]
    exact (P _).2
  have hQid (v : E) (hv : v ∈ A) : Q v = v := by
    have hh (k : K) : J k v = v := by
      change R k (P' (R k⁻¹ v)) = v
      rw [hP _ (hA k⁻¹ hv)]
      change ((R k).comp (R k⁻¹)) v = v
      rw [← hmul, mul_inv_cancel, h1]
      rfl
    simp [hQ, hh]
  have hQcomm (k : K) (v : E) : Q (R k v) = R k (Q v) := by
    rw [hQ, hQ, ← integral_mul_left_eq_self (fun l ↦ J l (R k v)) k,
      ← (R k).integral_comp_comm (hi.apply_continuousLinearMap v)]
    apply integral_congr_ae
    exact Eventually.of_forall fun l ↦ by
      change R (k * l) (P' (R (k * l)⁻¹ (R k v))) = R k (R l (P' (R l⁻¹ v)))
      change R (k * l) (P' (((R (k * l)⁻¹).comp (R k)) v)) = _
      rw [← hmul, show (k * l)⁻¹ * k = l⁻¹ by group, hmul]
      rfl
  let P₁ := Q.codRestrict A hQA
  let B := LinearMap.ker P₁.toLinearMap
  have hB (b : E) : b ∈ B ↔ Q b = 0 := by
    change P₁ b = 0 ↔ _
    rw [← A.coe_zero, ← Subtype.coe_inj]
    rfl
  have hBc (k : K) : MapsTo (R k) B B := by
    intro v hv
    exact (hB _).2 (by rw [hQcomm, (hB _).1 hv, map_zero])
  have hAB : IsCompl A B := LinearMap.isCompl_of_proj (fun a ↦ Subtype.ext (hQid _ a.2))
  let L := (Submodule.prodEquivOfIsCompl A B hAB).toContinuousLinearEquiv
  let V (k : K) : B →L[ℝ] B := (R k).restrict (hBc k)
  have hv (k l : K) (b : B) : V k (V l b) = V (k * l) b := by
    apply Subtype.ext
    change R k (R l b) = R (k * l) b
    rw [hmul]; rfl
  have hV1 (b : B) : V 1 b = b := by
    apply Subtype.ext
    change (R 1) b = b
    rw [h1]; rfl
  let ρ (k : K) : B ≃L[ℝ] B :=
    { toFun := V k
      invFun := V k⁻¹
      left_inv := fun b ↦ by rw [hv, inv_mul_cancel, hV1]
      right_inv := fun b ↦ by rw [hv, mul_inv_cancel, hV1]
      map_add' := (V k).map_add
      map_smul' := (V k).map_smul
      continuous_toFun := (V k).continuous
      continuous_invFun := (V k⁻¹).continuous }
  refine ⟨B, L, ρ, fun _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
  apply IsInducing.subtypeVal.continuous_iff.2
  exact (hR.comp continuous_fst).clm_apply (continuous_subtype_val.comp continuous_snd)

private theorem equivariant_slice_chart
    {n : ℕ} {G M : Type*} [Group G] [EMetricSpace M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℝ, Model n) ∞ M] [MulAction G M]
    (hi : ∀ g : G, Isometry (fun x : M ↦ g • x)) (x : M)
    (B : Submodule ℝ (Model n))
    (R : MulAction.stabilizer G x → Model n →L[ℝ] Model n)
    (ρ : MulAction.stabilizer G x → B ≃L[ℝ] B)
    (hρ : ∀ k (b : B), (ρ k b : Model n) = R k b)
    (W : Set (Model n)) (hW : IsOpen W) (hW0 : 0 ∈ W)
    (F : Model n → Model n) (hF : ContDiffOn ℝ 1 F W) (hF0 : F 0 = 0)
    (hDeriv : HasFDerivAt F (ContinuousLinearMap.id ℝ (Model n)) 0)
    (hEquiv : ∀ (k : MulAction.stabilizer G x) v, v ∈ W →
      F (centeredChart n x ((k : G) • (centeredChart n x).symm v)) = R k (F v)) :
    ∃ (S : Set B) (s : B → M), IsOpen S ∧ 0 ∈ S ∧ s 0 = x ∧
      (∀ b ∈ S, ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ, Model n) 1 s b) ∧
      HasFDerivAt (centeredChart n x ∘ s) B.subtypeL 0 ∧
      (∀ (k : MulAction.stabilizer G x) b, b ∈ S →
        ρ k b ∈ S ∧ s (ρ k b) = (k : G) • s b) := by
  let cx := centeredChart n x
  have hxs : x ∈ cx.source := centeredChart_mem_source _
  have hx0 : cx x = 0 := centeredChart_self _
  have hx'0 : cx.symm 0 = x := by simpa only [hx0] using cx.left_inv hxs
  have hFdiff : ContDiffAt ℝ 1 F 0 := hF.contDiffAt (hW.mem_nhds hW0)
  let e := hFdiff.toOpenPartialHomeomorph F (f' := ContinuousLinearEquiv.refl ℝ (Model n)) hDeriv one_ne_zero
  have hes : 0 ∈ e.source := hFdiff.mem_toOpenPartialHomeomorph_source (f' := ContinuousLinearEquiv.refl ℝ (Model n)) hDeriv one_ne_zero
  have he0 : e 0 = 0 := hF0
  have het : 0 ∈ e.target := he0 ▸ e.map_source hes
  have heinv0 : e.symm 0 = 0 := by simpa only [he0] using e.left_inv hes
  have hei : ContDiffAt ℝ 1 e.symm (0 : Model n) := by
    have h := hFdiff.to_localInverse (f' := ContinuousLinearEquiv.refl ℝ (Model n)) hDeriv one_ne_zero
    change ContDiffAt ℝ 1 e.symm (F 0) at h
    rwa [hF0] at h
  have heD : HasFDerivAt e.symm (ContinuousLinearMap.id ℝ (Model n)) (0 : Model n) := by
    have h := (hFdiff.hasStrictFDerivAt' hDeriv one_ne_zero).to_localInverse
      (f' := ContinuousLinearEquiv.refl ℝ (Model n))
    change HasStrictFDerivAt e.symm (ContinuousLinearMap.id ℝ (Model n)) (F 0) at h
    rw [hF0] at h
    exact h.hasFDerivAt
  have hsmall : ∀ᶠ v in 𝓝 (0 : Model n),
      v ∈ W ∧ v ∈ e.source ∧ ContDiffAt ℝ 1 e.symm (e v) := by
    have heT : Tendsto e (𝓝 0) (𝓝 0) := by
      have H := (e.continuousAt hes).tendsto
      rwa [he0] at H
    exact inter_mem (hW.mem_nhds hW0) (inter_mem (e.open_source.mem_nhds hes)
      (heT.eventually (hei.eventually (by simp))))
  have hcx : Tendsto cx (𝓝 x) (𝓝 0) := hx0 ▸ (cx.continuousAt hxs).tendsto
  have hnh : {y : M | y ∈ cx.source ∧ cx y ∈ W ∧ cx y ∈ e.source ∧
      ContDiffAt ℝ 1 e.symm (e (cx y))} ∈ 𝓝 x :=
    inter_mem (cx.open_source.mem_nhds hxs) (hcx.eventually hsmall)
  obtain ⟨ε, hε, hball⟩ := EMetric.mem_nhds_iff.1 hnh
  let Q := Metric.eball x ε
  let T := e '' (cx '' Q)
  have hQs : Q ⊆ cx.source := fun y hy ↦ (hball hy).1
  have hQe : cx '' Q ⊆ e.source := by rintro v ⟨y, hy, rfl⟩; exact (hball hy).2.2.1
  have hT : IsOpen T := e.isOpen_image_of_subset_source
    (cx.isOpen_image_of_subset_source Metric.isOpen_eball hQs) hQe
  have hT0 : 0 ∈ T := ⟨0, ⟨x, Metric.mem_eball_self hε, hx0⟩, he0⟩
  let S : Set B := Subtype.val ⁻¹' T
  let s (b : B) := cx.symm (e.symm b)
  have hS : IsOpen S := hT.preimage continuous_subtype_val
  have hS0 : 0 ∈ S := hT0
  have hs0 : s 0 = x := by change cx.symm (e.symm 0) = x; rw [heinv0, hx'0]
  have hRepr {b : B} (hb : b ∈ S) : ∃ y ∈ Q, e (cx y) = (b : Model n) := by
    rcases hb with ⟨v, ⟨y, hy, rfl⟩, he⟩
    exact ⟨y, hy, he⟩
  have hs_repr {b : B} {y : M} (hy : y ∈ Q)
      (he : e (cx y) = (b : Model n)) : s b = y := by
    change cx.symm (e.symm (b : Model n)) = y
    rw [← he, e.left_inv (hball hy).2.2.1, cx.left_inv (hQs hy)]
  refine ⟨S, s, hS, hS0, hs0, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨y, hy, he⟩ := hRepr hb
    have ht : e.symm (b : Model n) ∈ cx.target := by
      rw [← he, e.left_inv (hball hy).2.2.1]
      exact cx.map_source (hQs hy)
    have hd : ContDiffAt ℝ 1 e.symm (b : Model n) := he ▸ (hball hy).2.2.2
    exact (centeredChart_symm_contMDiffAt ht).comp b
      (hd.comp b B.subtypeL.contDiff.contDiffAt).contMDiffAt
  · have hd := (show HasFDerivAt e.symm (ContinuousLinearMap.id ℝ (Model n))
        (B.subtypeL 0) from by simpa only [map_zero] using heD).comp 0 B.subtypeL.hasFDerivAt
    apply (hd.congr_fderiv (ContinuousLinearMap.id_comp _)).congr_of_eventuallyEq
    filter_upwards [hS.mem_nhds hS0] with b hb
    obtain ⟨y, hy, he⟩ := hRepr hb
    change cx (s b) = e.symm (b : Model n)
    rw [hs_repr hy he, ← he, e.left_inv (hball hy).2.2.1]
  · intro k b hb
    obtain ⟨y, hy, he⟩ := hRepr hb
    have hkx : (k : G) • x = x := MulAction.mem_stabilizer_iff.1 k.2
    have hky : (k : G) • y ∈ Q := by
      change edist ((k : G) • y) x < ε
      calc
        edist ((k : G) • y) x = edist ((k : G) • y) ((k : G) • x) :=
          congrArg (edist ((k : G) • y)) hkx.symm
        _ = edist y x := (hi k).edist_eq _ _
        _ < ε := hy
    have hk : e (cx ((k : G) • y)) = (ρ k b : Model n) := by
      change F (cx ((k : G) • y)) = _
      rw [hρ, ← he]
      change F (cx ((k : G) • y)) = R k (F (cx y))
      have H := hEquiv k (cx y) (hball hy).2.1
      change F (cx ((k : G) • cx.symm (cx y))) = R k (F (cx y)) at H
      rwa [cx.left_inv (hQs hy)] at H
    exact ⟨⟨_, ⟨_, hky, rfl⟩, hk⟩, (hs_repr hky hk).trans (congrArg ((k : G) • ·)
      (hs_repr hy he).symm)⟩

private theorem orbit_tangent_invariant
    {d n : ℕ} {G M : Type*} [Group G] [TopologicalSpace G] [ChartedSpace (Model d) G]
    [LieGroup 𝓘(ℝ, Model d) ∞ G]
    [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
    [MulAction G M] [ContMDiffSMul 𝓘(ℝ, Model d) 𝓘(ℝ, Model n) ∞ G M]
    (x : M) (k : MulAction.stabilizer G x) :
    let cg := centeredChart d (1 : G)
    let cx := centeredChart n x
    let f : Model d → Model n := fun u ↦ cx (cg.symm u • x)
    let A := LinearMap.range (fderiv ℝ f 0).toLinearMap
    MapsTo (fderiv ℝ (fun v ↦ cx ((k : G) • cx.symm v)) 0) A A := by
  dsimp only
  let cg := centeredChart d (1 : G)
  let cx := centeredChart n x
  let f : Model d → Model n := fun u ↦ cx (cg.symm u • x)
  let act : Model n → Model n := fun v ↦ cx ((k : G) • cx.symm v)
  let C : Model d → Model d := fun u ↦ cg (MulAut.conj (k : G) (cg.symm u))
  have hgs : (1 : G) ∈ cg.source := centeredChart_mem_source _
  have hg0 : cg 1 = 0 := centeredChart_self _
  have hgt : 0 ∈ cg.target := hg0 ▸ cg.map_source hgs
  have hgi : cg.symm 0 = 1 := by simpa only [hg0] using cg.left_inv hgs
  have hxs : x ∈ cx.source := centeredChart_mem_source _
  have hx0 : cx x = 0 := centeredChart_self _
  have hxt : 0 ∈ cx.target := hx0 ▸ cx.map_source hxs
  have hxi : cx.symm 0 = x := by simpa only [hx0] using cx.left_inv hxs
  have hkx : (k : G) • x = x := MulAction.mem_stabilizer_iff.1 k.2
  have hkix : ((k⁻¹ : MulAction.stabilizer G x) : G) • x = x :=
    MulAction.mem_stabilizer_iff.1 (k⁻¹).2
  have hs : ContMDiffAt 𝓘(ℝ, Model d) 𝓘(ℝ, Model n) 1 (fun u ↦ cg.symm u • x) 0 :=
    (centeredChart_symm_contMDiffAt hgt).smul contMDiffAt_const
  have hs0 : cg.symm 0 • x = x := by rw [hgi, one_smul]
  have hf0 : f 0 = 0 := by change cx (cg.symm 0 • x) = 0; rwa [hs0]
  have hf : ContDiffAt ℝ 1 f 0 :=
    ((centeredChart_contMDiffAt (hs0.symm ▸ hxs)).comp 0 hs).contDiffAt
  have hk : ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model d) 1
      (fun _ : Model n ↦ (k : G)) 0 := contMDiffAt_const
  have hs' : ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) 1
      (fun v ↦ (k : G) • cx.symm v) 0 := hk.smul (centeredChart_symm_contMDiffAt hxt)
  have ha : ContDiffAt ℝ 1 act 0 :=
    ((centeredChart_contMDiffAt (show (k : G) • cx.symm 0 ∈ cx.source by rw [hxi, hkx]; exact hxs)).comp
      0 hs').contDiffAt
  have hl : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) 1 (fun g : G ↦ (k : G) * g) :=
    contMDiff_const.mul contMDiff_id
  have hr : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) 1 (fun g : G ↦ g * (k : G)⁻¹) :=
    contMDiff_id.mul contMDiff_const
  have hcj : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) 1 (MulAut.conj (k : G)) := hr.comp hl
  have hcs : ContMDiffAt 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) 1
      (MulAut.conj (k : G) ∘ cg.symm) 0 :=
    hcj.contMDiffAt.comp 0 (centeredChart_symm_contMDiffAt hgt)
  have hc0 : MulAut.conj (k : G) (cg.symm 0) = 1 := by rw [hgi, map_one]
  have hC0 : C 0 = 0 := by change cg (MulAut.conj (k : G) (cg.symm 0)) = 0; rwa [hc0]
  have hcS : MulAut.conj (k : G) (cg.symm 0) ∈ cg.source := by
    rwa [hc0]
  have hC : ContDiffAt ℝ 1 C 0 :=
    ((centeredChart_contMDiffAt hcS).comp 0 hcs).contDiffAt
  have heq : act ∘ f =ᶠ[𝓝 0] f ∘ C := by
    have hsT : Tendsto (fun u ↦ cg.symm u • x) (𝓝 0) (𝓝 x) := by
      have H := hs.continuousAt.tendsto
      change Tendsto (fun u ↦ cg.symm u • x) (𝓝 0) (𝓝 (cg.symm 0 • x)) at H
      rwa [hgi, one_smul] at H
    have hcT : Tendsto (MulAut.conj (k : G) ∘ cg.symm) (𝓝 0) (𝓝 1) :=
      hc0 ▸ hcs.continuousAt.tendsto
    filter_upwards [hsT (cx.open_source.mem_nhds hxs), hcT (cg.open_source.mem_nhds hgs)] with u hu hc
    change cx ((k : G) • cx.symm (cx (cg.symm u • x))) =
      cx (cg.symm (cg (MulAut.conj (k : G) (cg.symm u))) • x)
    have hc' : MulAut.conj (k : G) (cg.symm u) ∈ cg.source := hc
    rw [cx.left_inv hu, cg.left_inv hc', MulAut.conj_apply, mul_smul, mul_smul]
    change cx ((k : G) • cg.symm u • x) =
      cx ((k : G) • cg.symm u • (((k⁻¹ : MulAction.stabilizer G x) : G) • x))
    rw [hkix]
  have hf' := (hf.differentiableAt one_ne_zero).hasFDerivAt
  have ha' : HasFDerivAt act (fderiv ℝ act 0) (f 0) := by
    rw [hf0]; exact (ha.differentiableAt one_ne_zero).hasFDerivAt
  have hfC' : HasFDerivAt f (fderiv ℝ f 0) (C 0) := by rwa [hC0]
  have hEq := ((ha'.comp 0 hf').congr_of_eventuallyEq heq.symm).unique
    (hfC'.comp 0 (hC.differentiableAt one_ne_zero).hasFDerivAt)
  rintro v ⟨u, rfl⟩
  exact ⟨fderiv ℝ C 0 u, (DFunLike.congr_fun hEq u).symm⟩

private theorem invariant_open_shrink
    {K E : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : K → E ≃L[ℝ] E) (hρ : Continuous (fun p : K × E ↦ ρ p.1 p.2))
    (hmul : ∀ k l b, ρ k (ρ l b) = ρ (k * l) b)
    (O : Set E) (hO : IsOpen O) (hO0 : 0 ∈ O) :
    ∃ S : Set E, IsOpen S ∧ 0 ∈ S ∧ S ⊆ O ∧ ∀ k, MapsTo (ρ k) S S := by
  let S := O ∩ (Prod.snd '' ((fun p : K × E ↦ ρ p.1 p.2) ⁻¹' Oᶜ))ᶜ
  have hS : IsOpen S :=
    hO.inter (isClosedMap_snd_of_compactSpace _ (hO.isClosed_compl.preimage hρ)).isOpen_compl
  have hmem (b : E) : b ∈ S ↔ b ∈ O ∧ ∀ k, ρ k b ∈ O := by
    change b ∈ O ∧ b ∉ Prod.snd '' ((fun p : K × E ↦ ρ p.1 p.2) ⁻¹' Oᶜ) ↔ _
    simp [Set.mem_image, Prod.exists]
  refine ⟨S, hS, (hmem 0).2 ⟨hO0, fun k ↦ by simpa only [map_zero] using hO0⟩,
    fun b hb ↦ (hmem b).1 hb |>.1, ?_⟩
  intro k b hb
  have h := (hmem b).1 hb
  exact (hmem _).2 ⟨h.2 k, fun l ↦ by rw [hmul]; exact h.2 (l * k)⟩

/- The two coordinate directions differentiate to the inclusions of complementary subspaces. -/
private theorem make_slice_product
    {d n : ℕ} {G M : Type*} [Group G] [TopologicalSpace G] [ChartedSpace (Model d) G]
    [LieGroup 𝓘(ℝ, Model d) ∞ G] [EMetricSpace M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℝ, Model n) ∞ M]
    [MulAction G M] [ContMDiffSMul 𝓘(ℝ, Model d) 𝓘(ℝ, Model n) ∞ G M]
    (x : M) [CompactSpace (MulAction.stabilizer G x)]
    (A B : Submodule ℝ (Model n)) (L : (A × B) ≃L[ℝ] Model n)
    (hL : ∀ p : A × B, L p = (p.1 : Model n) + (p.2 : Model n))
    (t : A → G) (ht0 : t 0 = 1)
    (ht : ContDiffAt ℝ 1 (centeredChart d (1 : G) ∘ t) 0)
    (htc : ContinuousAt t 0)
    (hDt : HasFDerivAt (fun a ↦ centeredChart n x (t a • x)) A.subtypeL 0)
    (hcover : ∀ (U : Set A), IsOpen U → 0 ∈ U →
      ∃ V : Set G, IsOpen V ∧ (MulAction.stabilizer G x : Set G) ⊆ V ∧
        ∀ g ∈ V, ∃ a ∈ U, ∃ k : MulAction.stabilizer G x, g = t a * (k : G))
    (S : Set B) (hS : IsOpen S) (hS0 : 0 ∈ S) (s : B → M) (hs0 : s 0 = x)
    (hs : ∀ b ∈ S, ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ, Model n) 1 s b)
    (hDs : HasFDerivAt (centeredChart n x ∘ s) B.subtypeL 0)
    (ρ : MulAction.stabilizer G x → B ≃L[ℝ] B)
    (hρ : Continuous (fun p : MulAction.stabilizer G x × B ↦ ρ p.1 p.2))
    (hρmul : ∀ k l b, ρ k (ρ l b) = ρ (k * l) b)
    (hEquiv : ∀ (k : MulAction.stabilizer G x) b, b ∈ S →
      ρ k b ∈ S ∧ s (ρ k b) = (k : G) • s b) :
    Nonempty (SliceProductData (G := G) (n := n) x) := by
  let cg := centeredChart d (1 : G)
  let cx := centeredChart n x
  let p (z : A × B) : M := t z.1 • s z.2
  let f : A × B → Model n := cx ∘ p
  have hgs : (1 : G) ∈ cg.source := centeredChart_mem_source _
  have hxs : x ∈ cx.source := centeredChart_mem_source _
  have htg : t 0 ∈ cg.source := ht0.symm ▸ hgs
  have htcS : {a : A | t a ∈ cg.source} ∈ 𝓝 0 := htc (cg.open_source.mem_nhds htg)
  have htN : {a : A | t a ∈ cg.source ∧ ContDiffAt ℝ 1 (⇑cg ∘ t) a} ∈ 𝓝 0 :=
    inter_mem htcS (ht.eventually (by simp))
  obtain ⟨O, hOsub, hO, hO0⟩ := mem_nhds_iff.1 htN
  have ht_at (a : A) (ha : a ∈ O) : ContMDiffAt 𝓘(ℝ, A) 𝓘(ℝ, Model d) 1 t a := by
    obtain ⟨hsa, hda⟩ := show t a ∈ cg.source ∧ _ from hOsub ha
    have h := (centeredChart_symm_contMDiffAt (cg.map_source hsa)).comp a hda.contMDiffAt
    apply h.congr_of_eventuallyEq
    filter_upwards [hO.mem_nhds ha] with b hb
    exact (cg.left_inv (hOsub hb).1).symm
  have hp0 : p 0 = x := by change t 0 • s 0 = x; rw [ht0, hs0, one_smul]
  have hps (z : A × B)
      (hz : ContMDiffAt 𝓘(ℝ, A) 𝓘(ℝ, Model d) 1 t z.1) (hb : z.2 ∈ S) :
      ContMDiffAt 𝓘(ℝ, A × B) 𝓘(ℝ, Model n) 1 p z :=
    (hz.comp z contDiff_fst.contDiffAt.contMDiffAt).smul
      ((hs _ hb).comp z contDiff_snd.contDiffAt.contMDiffAt)
  have hp : ContMDiffAt 𝓘(ℝ, A × B) 𝓘(ℝ, Model n) 1 p 0 := hps 0 (ht_at 0 hO0) hS0
  have hf : ContDiffAt ℝ 1 f 0 :=
    ((centeredChart_contMDiffAt (hp0.symm ▸ hxs)).comp 0 hp).contDiffAt
  have hf' := (hf.differentiableAt one_ne_zero).hasFDerivAt
  let inl := ContinuousLinearMap.inl ℝ A B
  let inr := ContinuousLinearMap.inr ℝ A B
  have hDa : (fderiv ℝ f 0).comp inl = A.subtypeL := by
    have h : HasFDerivAt (f ∘ inl) ((fderiv ℝ f 0).comp inl) 0 :=
      (show HasFDerivAt f _ (inl 0) by simpa only [map_zero] using hf').comp 0 inl.hasFDerivAt
    have he : f ∘ inl = fun a ↦ cx (t a • x) := by
      funext a
      change cx (t a • s 0) = _
      rw [hs0]
    rw [he] at h
    exact h.unique hDt
  have hDb : (fderiv ℝ f 0).comp inr = B.subtypeL := by
    have h : HasFDerivAt (f ∘ inr) ((fderiv ℝ f 0).comp inr) 0 :=
      (show HasFDerivAt f _ (inr 0) by simpa only [map_zero] using hf').comp 0 inr.hasFDerivAt
    have he : f ∘ inr = ⇑cx ∘ s := by
      funext b
      change cx (t 0 • s b) = cx (s b)
      rw [ht0, one_smul]
    rw [he] at h
    exact h.unique hDs
  have hDeriv : HasFDerivAt f L.toContinuousLinearMap 0 := by
    apply hf'.congr_fderiv
    apply ContinuousLinearMap.ext
    intro z
    change fderiv ℝ f 0 z = L z
    have ha : fderiv ℝ f 0 (inl z.1) = (z.1 : Model n) := DFunLike.congr_fun hDa z.1
    have hb : fderiv ℝ f 0 (inr z.2) = (z.2 : Model n) := DFunLike.congr_fun hDb z.2
    rw [hL, ← ha, ← hb]
    rw [← map_add]
    congr 1
    rcases z with ⟨a,b⟩
    change (a, b) = (a, 0) + (0, b)
    simp
  letI : CompleteSpace (A × B) := FiniteDimensional.complete ℝ (A × B)
  let e := hf.toOpenPartialHomeomorph f hDeriv one_ne_zero
  have he0 : (0 : A × B) ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hDeriv one_ne_zero
  let Φ := e.trans cx.symm
  have hΦps : ∀ᶠ z : A × B in 𝓝 0, z ∈ e.source ∧ p z ∈ cx.source :=
    inter_mem (e.open_source.mem_nhds he0)
      (hp.continuousAt (cx.open_source.mem_nhds (hp0.symm ▸ hxs)))
  obtain ⟨U, J, hU, hU0, hJ, hJ0, hUJ⟩ := mem_nhds_prod_iff'.1 hΦps
  let U' := U ∩ O
  have hU' : IsOpen U' := hU.inter hO
  have hU'0 : 0 ∈ U' := ⟨hU0, hO0⟩
  obtain ⟨S', hS', hS'0, hS'le, hS'inv⟩ :=
    invariant_open_shrink ρ hρ hρmul (S ∩ J) (hS.inter hJ) ⟨hS0, hJ0⟩
  have hP (z : A × B) (hz : z ∈ U' ×ˢ S') : z ∈ e.source ∧ p z ∈ cx.source :=
    hUJ ⟨hz.1.1, (hS'le hz.2).2⟩
  have hΦ (z : A × B) (hz : z ∈ U' ×ˢ S') : Φ z = p z :=
    cx.left_inv (hP z hz).2
  refine ⟨⟨A, B, L.symm, ρ, t, s, U', S', hU', hS', hU'0, hS'0, ht0, hs0,
    fun b hb ↦ (hs b (hS'le hb).1).continuousAt.continuousWithinAt,
    fun k b hb ↦ ⟨hS'inv k hb, (hEquiv k b (hS'le hb).1).2⟩,
    Φ, ?_, fun a ha b hb ↦ hΦ (a,b) ⟨ha,hb⟩, ?_, hcover U' hU' hU'0⟩⟩
  · intro z hz
    exact ⟨(hP z hz).1, cx.map_source (hP z hz).2⟩
  · intro y z hz
    have hpz := hps z (ht_at z.1 hz.1.1.2) (hS'le hz.1.2).1
    have hy : p z ∈ (chartAt (Model n) y).source := hΦ z hz.1 ▸ hz.2
    have hc : ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) 1
        (chartAt (Model n) y) (p z) :=
      contMDiffOn_chart.contMDiffAt ((chartAt (Model n) y).open_source.mem_nhds hy)
    have hd := (hc.comp z hpz).contDiffAt.differentiableAt one_ne_zero
    apply (hd.congr_of_eventuallyEq _).differentiableWithinAt
    filter_upwards [(hU'.prod hS').mem_nhds hz.1] with w hw
    exact congrArg (chartAt (Model n) y) (hΦ w hw)

private theorem local_slice_product
    {d n : ℕ} (G M : Type*)
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace (Model d) G] [LieGroup 𝓘(ℝ, Model d) ∞ G]
    [EMetricSpace M] [SecondCountableTopology M]
    [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
    [MulAction G M] [ContMDiffSMul 𝓘(ℝ, Model d) 𝓘(ℝ, Model n) ∞ G M]
    (hp : IsProperMap (fun p : G × M ↦ (p.1 • p.2, p.2)))
    (hi : ∀ g : G, Isometry (fun x : M ↦ g • x)) (x : M) :
    Nonempty (SliceProductData (G := G) (n := n) x) ∧
      Nonempty (StabilizerCoordinates d n (MulAction.stabilizer G x)) := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, Model d) ∞
  let K := MulAction.stabilizer G x
  letI : CompactSpace K := isCompact_iff_compactSpace.1 (proper_action_stabilizer_compact hp x)
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  obtain ⟨⟨t⟩, E, A', c, hc1, hc0, hcK, hconj⟩ :=
    orbit_normal_form (d := d) (n := n) (G := G) x
  refine ⟨?_, ⟨⟨E, A', c, hc1, hc0, hcK, hconj⟩⟩⟩
  let cg := centeredChart d (1 : G)
  let cx := centeredChart n x
  let f : Model d → Model n := fun u ↦ cx (cg.symm u • x)
  let A := LinearMap.range (fderiv ℝ f 0).toLinearMap
  let act : K → Model n → Model n := fun k v ↦ cx ((k : G) • cx.symm v)
  let D : Model n × K → Model n →L[ℝ] Model n := fun p ↦ fderiv ℝ (act p.2) p.1
  obtain ⟨W, hW, hW0, _, hWact, hfix, hmul, hone, hact, hD, hd⟩ :=
    stabilizer_chart_action (d := d) (n := n) hi x
  obtain ⟨μ, hμp, hμl, R, F, hRdef, hR, hR1, hRmul, hF0, hF, hDF, hFE⟩ :=
    compact_group_average_chart (act := act) (D := D) hW hW0 hWact hfix hmul hone hact hD hd
  letI : IsProbabilityMeasure μ := hμp
  letI : μ.IsMulLeftInvariant := hμl
  have hA (k : K) : MapsTo (R k) A A := by
    rw [hRdef]
    exact orbit_tangent_invariant (d := d) (n := n) x k
  obtain ⟨B, L, ρ, hL, hρeq, hρ⟩ := invariant_complement μ R hR hR1 hRmul A hA
  have hρmul (k l : K) (b : B) : ρ k (ρ l b) = ρ (k * l) b := by
    apply Subtype.ext
    rw [hρeq, hρeq, hρeq, hRmul]
    rfl
  obtain ⟨S, s, hS, hS0, hs0, hs, hDs, hEquiv⟩ :=
    equivariant_slice_chart hi x B R ρ hρeq W hW hW0 F hF hF0 hDF hFE
  exact make_slice_product (d := d) (n := n) x A B L hL t.t t.one t.smooth t.continuous
    t.tangent t.covers S hS hS0 s hs0 hs hDs ρ hρ hρmul hEquiv

private theorem chart_image_null_of_local
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] {n : ℕ}
    (f : X → Model n) (s : Set X)
    (h : ∀ x ∈ s, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ volume (f '' (U ∩ s)) = 0) :
    volume (f '' s) = 0 := by
  classical
  let U (x : X) : Set X := if hx : x ∈ s then (h x hx).choose else univ
  have hU (x : X) (hx : x ∈ s) : IsOpen (U x) ∧ x ∈ U x ∧ volume (f '' (U x ∩ s)) = 0 := by
    simpa only [U, dif_pos hx] using (h x hx).choose_spec
  obtain ⟨t, hts, ht, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (fun x hx ↦ mem_nhdsWithin_of_mem_nhds ((hU x hx).1.mem_nhds (hU x hx).2.1))
  refine measure_mono_null (t := ⋃ x ∈ t, f '' (U x ∩ s)) ?_
    ((measure_biUnion_null_iff ht).2 fun x hx ↦ (hU x (hts hx)).2.2)
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨z, hz, hxU⟩ := mem_iUnion₂.mp (hcover hx)
  exact mem_iUnion₂.mpr ⟨z, hz, mem_image_of_mem f ⟨hxU, hx⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_488915.main := by
  intro d n G M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hi
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, Model d) ∞
  have hProduct (x : M) := local_slice_product (d := d) (n := n) G M hp hi x
  have hRigid (x : M) (g : G)
      (hg : (MulAction.stabilizer G x).map (MulAut.conj g).toMonoidHom ≤ MulAction.stabilizer G x) :
      (MulAction.stabilizer G x).map (MulAut.conj g).toMonoidHom = MulAction.stabilizer G x := by
    let K := MulAction.stabilizer G x
    obtain ⟨C⟩ := (hProduct x).2
    letI : LocallyConnectedSpace K := locallyConnected_of_subgroup_coordinate_plane K C.chart
      C.one_mem_source C.one_eq_zero C.mem_iff_snd_eq_zero
    obtain ⟨D, hD⟩ := C.conjugation_derivative g
    exact compact_subgroup_map_conj_eq_of_open K (proper_action_stabilizer_compact hp x) g hg
      (conjugate_open_of_subgroup_coordinate_plane K C.chart C.one_mem_source C.one_eq_zero
        C.mem_iff_snd_eq_zero g hg hD)
  have hSlice (x : M) : Nonempty (LocalSliceCoordinates (G := G) (n := n) x) := by
    obtain ⟨D⟩ := (hProduct x).1
    exact slice_coordinates_of_product x hp hi D
  have hcount := countable_orbitType_range (fun x ↦ by
    obtain ⟨L⟩ := hSlice x
    exact ⟨L.target, L.open_target, L.mem_target, fun y hy ↦ L.subconjugate hy⟩) hRigid
  intro a
  let c := chartAt (Model n) a
  let s := (PrincipalLocus G M)ᶜ ∩ c.source
  have hnull (T : Set M) (hT : T ∈ range (orbitTypeStratum G)) :
      volume (c '' (s ∩ T)) = 0 := by
    obtain ⟨z, rfl⟩ := hT
    apply chart_image_null_of_local
    rintro x ⟨⟨hx, hxc⟩, hxT⟩
    obtain ⟨L⟩ := hSlice x
    obtain ⟨U, P, W, f, hU, hxU, hP, hf, hsub⟩ := L.stratum_chart hx (hRigid x) a hxc
    rw [stratum_eq_of_mem hxT] at hsub
    refine ⟨U, hU, hxU, measure_mono_null (t := f '' (W ∩ (P : Set (Model n)))) ?_ ?_⟩
    · rintro y ⟨w, hw, rfl⟩
      exact hsub ⟨w, ⟨hw.1, hw.2.2⟩, rfl⟩
    · apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (hf.mono inter_subset_left)
      exact measure_mono_null inter_subset_right (Measure.addHaar_submodule volume P hP)
  refine measure_mono_null (t := ⋃ T ∈ range (orbitTypeStratum G), c '' (s ∩ T)) ?_
    ((measure_biUnion_null_iff hcount).2 hnull)
  rintro y ⟨x, hx, rfl⟩
  refine mem_iUnion₂.mpr ⟨orbitTypeStratum G x, mem_range_self x, mem_image_of_mem c ⟨hx, ?_⟩⟩
  refine ⟨1, ?_⟩
  simpa only [one_smul] using MulAction.stabilizer_smul_eq_stabilizer_map_conj (1 : G) x

