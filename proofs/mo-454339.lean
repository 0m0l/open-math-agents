import OMAStatements.S_mo_454339

/-!
Helper 1. Reductions for the non-homogeneity half of the disproof.
Everything in this file is proved; what is not proved is listed in helper-1.md.
-/

namespace OMA.S_mo_454339.Helper1

open Set Topology
open scoped Manifold ContDiff Pointwise commutatorElement

/-! ### Transitive actions of locally compact groups -/

section Action

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X]

/-- (a) Orbit maps are open. -/
theorem isOpenMap_orbit [SigmaCompactSpace G] [T2Space X] [BaireSpace X] (x : X) :
    IsOpenMap fun g : G => g • x :=
  isOpenMap_smul_of_sigmaCompact x

/-- (b), first half. The identity component is open. -/
theorem isOpen_identityComponent [LocallyConnectedSpace G] :
    IsOpen (Subgroup.connectedComponentOfOne G : Set G) :=
  isOpen_connectedComponent

/-- (b), second half. On a connected space every open subgroup is already transitive. -/
theorem openSubgroup_transitive [SigmaCompactSpace G] [T2Space X] [BaireSpace X]
    [PreconnectedSpace X] (U : Subgroup G) (hU : IsOpen (U : Set G)) :
    MulAction.IsPretransitive U X := by
  have hopen : ∀ y : X, IsOpen ((fun g : G => g • y) '' (U : Set G)) := fun y =>
    isOpenMap_orbit y _ hU
  refine ⟨fun x y => ?_⟩
  have hclopen : IsClopen ((fun g : G => g • x) '' (U : Set G)) := by
    refine ⟨⟨?_⟩, hopen x⟩
    rw [isOpen_iff_mem_nhds]
    intro z hz
    refine Filter.mem_of_superset ((hopen z).mem_nhds ⟨1, U.one_mem, one_smul G z⟩) ?_
    rintro _ ⟨g, hg, rfl⟩ ⟨k, hk, hkg⟩
    refine hz ⟨g⁻¹ * k, U.mul_mem (U.inv_mem hg) hk, ?_⟩
    have hkg' : k • x = g • z := hkg
    change (g⁻¹ * k) • x = z
    rw [mul_smul, hkg', inv_smul_smul]
  have huniv := hclopen.eq_univ ⟨x, 1, U.one_mem, one_smul G x⟩
  have hy : y ∈ (fun g : G => g • x) '' (U : Set G) := huniv ▸ mem_univ y
  obtain ⟨g, hg, hgy⟩ := hy
  exact ⟨⟨g, hg⟩, hgy⟩

/-- (c) The space is the coset space of a stabilizer. -/
theorem exists_homeomorph_quotient [SigmaCompactSpace G] [T2Space X] [BaireSpace X] (x : X) :
    ∃ e : (G ⧸ MulAction.stabilizer G x) ≃ₜ X, ∀ g : G, e (QuotientGroup.mk g) = g • x := by
  have hbij : Function.Bijective (MulAction.ofQuotientStabilizer G x) := by
    refine ⟨MulAction.injective_ofQuotientStabilizer G x, fun y => ?_⟩
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
    exact ⟨QuotientGroup.mk g, hg⟩
  have hcont : Continuous (MulAction.ofQuotientStabilizer G x) := by
    exact Continuous.quotient_lift (f := fun g : G => g • x)
      (continuous_id.smul continuous_const) _
  have hopen : IsOpenMap (MulAction.ofQuotientStabilizer G x) := by
    intro s hs
    have h1 : MulAction.ofQuotientStabilizer G x '' s
        = (fun g : G => g • x) '' ((QuotientGroup.mk : G → G ⧸ MulAction.stabilizer G x) ⁻¹' s) := by
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        exact ⟨g, hq, rfl⟩
      · rintro ⟨g, hg, rfl⟩
        exact ⟨QuotientGroup.mk g, hg, rfl⟩
    rw [h1]
    exact isOpenMap_orbit x _ (hs.preimage QuotientGroup.continuous_mk)
  exact ⟨(Equiv.ofBijective _ hbij).toHomeomorphOfContinuousOpen hcont hopen, fun _ => rfl⟩

end Action

/-! ### The acting Lie group may be taken connected -/

/-- An open subgroup of a Lie group is a Lie group. -/
theorem exists_lieGroup_openSubgroup {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] [LieGroup (𝓡 n) ∞ G]
    (U : Subgroup G) (hU : IsOpen (U : Set G)) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) U, LieGroup (𝓡 n) ∞ U := by
  let O : TopologicalSpace.Opens G := ⟨(U : Set G), hU⟩
  let cU : ChartedSpace (EuclideanSpace ℝ (Fin n)) U :=
    inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin n)) O)
  have hman : IsManifold (𝓡 n) ∞ U := inferInstanceAs (IsManifold (𝓡 n) ∞ O)
  have hmul : ContMDiff ((𝓡 n).prod (𝓡 n)) (𝓡 n) ∞
      (fun p : O × O => (⟨p.1.1 * p.2.1, U.mul_mem p.1.2 p.2.2⟩ : O)) :=
    (ContMDiff.subtypeVal_comp_iff O _).mp
      ((contMDiff_mul (𝓡 n) ∞).comp
        ((contMDiff_subtype_val.comp contMDiff_fst).prodMk
          (contMDiff_subtype_val.comp contMDiff_snd)))
  have hinv : ContMDiff (𝓡 n) (𝓡 n) ∞
      (fun p : O => (⟨p.1⁻¹, U.inv_mem p.2⟩ : O)) :=
    (ContMDiff.subtypeVal_comp_iff O _).mp
      ((contMDiff_inv (𝓡 n) ∞).comp contMDiff_subtype_val)
  exact ⟨cU, { toIsManifold := hman, contMDiff_mul := hmul, contMDiff_inv := hinv }⟩

/-- A homogeneous compact connected Hausdorff space is homogeneous under a connected Lie group,
and it is the coset space of a stabilizer with open orbit maps. -/
theorem LieHomogeneous.connected {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] (h : LieHomogeneous X) :
    ∃ (n : ℕ) (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : T2Space G) (_ : SecondCountableTopology G) (_ : LocallyCompactSpace G)
      (_ : ConnectedSpace G)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) G) (_ : LieGroup (𝓡 n) ∞ G)
      (_ : MulAction G X), ContinuousSMul G X ∧ MulAction.IsPretransitive G X ∧
        (∀ x : X, IsOpenMap fun g : G => g • x) ∧
        ∀ x : X, Nonempty ((G ⧸ MulAction.stabilizer G x) ≃ₜ X) := by
  obtain ⟨n, G, _, _, _, _, _, _, _, hsm, htr⟩ := h
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 n) ∞
  have : LocallyCompactSpace G :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) G
  have : LocallyConnectedSpace G :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) G
  let U : Subgroup G := Subgroup.connectedComponentOfOne G
  have hU : IsOpen (U : Set G) := isOpen_identityComponent
  obtain ⟨cU, lU⟩ := exists_lieGroup_openSubgroup (n := n) U hU
  have hconn : ConnectedSpace U := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hlc : LocallyCompactSpace U := hU.locallyCompactSpace
  have hsc : SecondCountableTopology U :=
    TopologicalSpace.Subtype.secondCountableTopology (U : Set G)
  have htrU : MulAction.IsPretransitive U X := openSubgroup_transitive U hU
  have hsmU : ContinuousSMul U X :=
    ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
  refine ⟨n, U, inferInstance, inferInstance, inferInstance, inferInstance, hsc, hlc,
    hconn, cU, lU, inferInstance, hsmU, htrU, fun x => isOpenMap_orbit x, fun x => ?_⟩
  obtain ⟨e, -⟩ := exists_homeomorph_quotient (G := U) x
  exact ⟨e⟩

/-! ### Connectedness against discreteness -/

section Conj

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- (d) In a connected group an element whose conjugates stay in a discrete subset is central. -/
theorem central_of_conj_mem_discrete [PreconnectedSpace G] (s : G) (D : Set G)
    (hD : IsDiscrete D) (h : ∀ g : G, g * s * g⁻¹ ∈ D) (g : G) : g * s = s * g := by
  have hc : Continuous fun g : G => g * s * g⁻¹ := by fun_prop
  have h1 : g * s * g⁻¹ = 1 * s * 1⁻¹ :=
    isPreconnected_univ.constant_of_mapsTo hD hc.continuousOn (fun g _ => h g)
      (mem_univ g) (mem_univ 1)
  rw [one_mul, inv_one, mul_one] at h1
  exact mul_inv_eq_iff_eq_mul.mp h1

/-- A discrete normal subgroup of a connected group is central. -/
theorem central_of_normal_discrete [PreconnectedSpace G] (N : Subgroup G) [N.Normal]
    [DiscreteTopology N] (s : G) (hs : s ∈ N) (g : G) : g * s = s * g :=
  central_of_conj_mem_discrete s (N : Set G) (isDiscrete_iff_discreteTopology.mpr inferInstance)
    (fun g => Subgroup.Normal.conj_mem inferInstance s hs g) g

/-- The good case of the crux. If the conjugates of `s` all lie in the coset `s * U` of a discrete
subgroup, no `g` can act on `s` by a nontrivial shift. -/
theorem no_shift_of_conj_mem_coset [PreconnectedSpace G] (s : G) (U : Subgroup G)
    [DiscreteTopology U] (h : ∀ g : G, s⁻¹ * (g * s * g⁻¹) ∈ U) (g : G) : g * s = s * g := by
  have hc : Continuous fun g : G => s⁻¹ * (g * s * g⁻¹) := by fun_prop
  have h1 : s⁻¹ * (g * s * g⁻¹) = s⁻¹ * (1 * s * 1⁻¹) :=
    isPreconnected_univ.constant_of_mapsTo
      (T := (U : Set G)) (isDiscrete_iff_discreteTopology.mpr inferInstance)
      hc.continuousOn (fun g _ => h g) (mem_univ g) (mem_univ 1)
  have h2 := mul_left_cancel h1
  rw [one_mul, inv_one, mul_one] at h2
  exact mul_inv_eq_iff_eq_mul.mp h2

end Conj

/-! ### Cocompact discrete subgroups -/

section Cocompact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

/-- A compact set meets a discrete subgroup in a finite set. -/
theorem finite_inter_discrete (L : Subgroup G) [DiscreteTopology L] {T : Set G}
    (hT : IsCompact T) : (T ∩ (L : Set G)).Finite := by
  have hcl : IsClosed (L : Set G) := Subgroup.isClosed_of_discrete
  have h1 : IsCompact ((fun x : L => (x : G)) ⁻¹' T) :=
    hcl.isClosedEmbedding_subtypeVal.isCompact_preimage hT
  refine (h1.finite_of_discrete.image (fun x : L => (x : G))).subset ?_
  rintro x ⟨hxT, hxL⟩
  exact ⟨⟨x, hxL⟩, hxT, rfl⟩

/-- A cocompact discrete subgroup of a connected locally compact group is finitely generated. -/
theorem fg_of_cocompact [LocallyCompactSpace G] [PreconnectedSpace G] (L : Subgroup G)
    [DiscreteTopology L] (K : Set G) (hK : IsCompact K)
    (hKL : ∀ x : G, ∃ k ∈ K, ∃ l ∈ L, x = k * l) : L.FG := by
  obtain ⟨V, hV, hKV⟩ := exists_compact_superset (hK.union (isCompact_singleton (x := (1 : G))))
  have h1V : (1 : G) ∈ interior V := hKV (Or.inr rfl)
  have hT : IsCompact (V⁻¹ * V) := hV.inv.mul hV
  have hfin := finite_inter_discrete L hT
  let M : Subgroup G := Subgroup.closure ((V⁻¹ * V) ∩ (L : Set G))
  have hML : M ≤ L := (Subgroup.closure_le L).mpr inter_subset_right
  have hgen : ∀ v ∈ V, ∀ w ∈ V, v⁻¹ * w ∈ L → v⁻¹ * w ∈ M := fun v hv w hw h =>
    Subgroup.subset_closure ⟨mul_mem_mul (inv_mem_inv.mpr hv) hw, h⟩
  have hclopen : IsClopen (interior V * (M : Set G)) := by
    refine ⟨⟨?_⟩, isOpen_interior.mul_right⟩
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨k, hk, l, hl, rfl⟩ := hKL x
    have hopen : IsOpen (interior V * ({l} : Set G)) := isOpen_interior.mul_right
    refine Filter.mem_of_superset
      (hopen.mem_nhds (mul_mem_mul (hKV (Or.inl hk)) (mem_singleton l))) ?_
    rintro _ ⟨v, hv, l', hll, rfl⟩ ⟨w, hw, m, hm, hwm⟩
    have hwm' : w * m = v * l := by
      rw [← (hll : l' = l)]
      exact hwm
    have hl' : l * m⁻¹ = v⁻¹ * w := by
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, hwm', inv_mul_cancel_left]
    have hlM : l * m⁻¹ ∈ M := by
      rw [hl']
      refine hgen v (interior_subset hv) w (interior_subset hw) ?_
      rw [← hl']
      exact L.mul_mem hl (L.inv_mem (hML hm))
    have : l ∈ M := by simpa using M.mul_mem hlM hm
    exact hx (mul_mem_mul (hKV (Or.inl hk)) this)
  have huniv := hclopen.eq_univ ⟨1 * 1, mul_mem_mul h1V M.one_mem⟩
  have hLM : L ≤ M := by
    intro l hl
    obtain ⟨v, hv, m, hm, hvm⟩ : l ∈ interior V * (M : Set G) := huniv ▸ mem_univ l
    have hvm' : v * m = l := hvm
    have hvL : v ∈ L := by
      rw [← mul_inv_eq_iff_eq_mul.mpr hvm'.symm]
      exact L.mul_mem hl (L.inv_mem (hML hm))
    have hvM : v ∈ M := by
      have h2 := hgen 1 (interior_subset h1V) v (interior_subset hv) (by simpa using hvL)
      simpa using h2
    rw [← hvm']
    exact M.mul_mem hvM hm
  have hEq : L = M := le_antisymm hLM hML
  rw [hEq, Subgroup.fg_iff]
  exact ⟨_, rfl, hfin⟩

/-- Selberg's lemma, relative to a set `Q`. If `L` is discrete and cocompact on `Q`, then the
centralizer in `L` of an element of `L` is cocompact on its centralizer in `Q`. -/
theorem centralizer_cocompact_rel (L : Subgroup G) [DiscreteTopology L] (K : Set G)
    (hK : IsCompact K) (Q : Set G) (hKL : ∀ x ∈ Q, ∃ k ∈ K, ∃ l ∈ L, x = k * l) (s : G)
    (hs : s ∈ L) :
    ∃ K' : Set G, IsCompact K' ∧ ∀ g ∈ Q, g * s = s * g →
      ∃ k ∈ K', ∃ l ∈ L, l * s = s * l ∧ g = k * l := by
  have hC : IsCompact ((fun k : G => k⁻¹ * s * k) '' K) := hK.image (by fun_prop)
  have hfin := finite_inter_discrete L hC
  let D : Set G := {d | d ∈ ((fun k : G => k⁻¹ * s * k) '' K) ∩ (L : Set G) ∧
    ∃ l ∈ L, l * s * l⁻¹ = d}
  have hDfin : D.Finite := hfin.subset fun d hd => hd.1
  have hch : ∀ d : G, ∃ l : G, d ∈ D → l ∈ L ∧ l * s * l⁻¹ = d := by
    intro d
    by_cases hd : d ∈ D
    · obtain ⟨l, hl, hld⟩ := hd.2
      exact ⟨l, fun _ => ⟨hl, hld⟩⟩
    · exact ⟨1, fun h => absurd h hd⟩
  choose c hc using hch
  refine ⟨⋃ d ∈ D, (fun k : G => k * c d) '' K,
    hDfin.isCompact_biUnion fun d _ => hK.image (by fun_prop), fun g hgQ hg => ?_⟩
  obtain ⟨k, hk, l, hl, rfl⟩ := hKL g hgQ
  have hconj : k⁻¹ * s * k = l * s * l⁻¹ := by
    have h1 : k * (l * s) = k * (k⁻¹ * s * k * l) := by
      calc k * (l * s) = k * l * s := by group
        _ = s * (k * l) := hg
        _ = k * (k⁻¹ * s * k * l) := by group
    exact (mul_inv_eq_iff_eq_mul.mpr (mul_left_cancel h1)).symm
  have hd : l * s * l⁻¹ ∈ D :=
    ⟨⟨⟨k, hk, hconj⟩, L.mul_mem (L.mul_mem hl hs) (L.inv_mem hl)⟩, l, hl, rfl⟩
  obtain ⟨hcL, hcs⟩ := hc _ hd
  refine ⟨k * c (l * s * l⁻¹), mem_biUnion hd ⟨k, hk, rfl⟩, (c (l * s * l⁻¹))⁻¹ * l,
    L.mul_mem (L.inv_mem hcL) hl, ?_, by group⟩
  generalize c (l * s * l⁻¹) = a at hcs
  have h2 : a * s = l * s * l⁻¹ * a := mul_inv_eq_iff_eq_mul.mp hcs
  calc a⁻¹ * l * s = a⁻¹ * (l * s * l⁻¹ * a) * a⁻¹ * l := by group
    _ = a⁻¹ * (a * s) * a⁻¹ * l := by rw [h2]
    _ = s * (a⁻¹ * l) := by group

/-- If a homomorphism on a cocompact discrete subgroup `L` extends continuously to `G` with
connected kernel and discrete image of `L`, then its kernel on `L` is finitely generated. -/
theorem fg_ker_of_extends [LocallyCompactSpace G] {A : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [T2Space A] (F : G →* A) (hF : Continuous F)
    [PreconnectedSpace F.ker] (L : Subgroup G) [DiscreteTopology L]
    [DiscreteTopology (L.map F)] (K : Set G) (hK : IsCompact K)
    (hKL : ∀ x : G, ∃ k ∈ K, ∃ l ∈ L, x = k * l) : (L.subgroupOf F.ker).FG := by
  have hkcl : IsClosed (F.ker : Set G) := by
    have : (F.ker : Set G) = F ⁻¹' {1} := by
      ext x
      simp [MonoidHom.mem_ker]
    rw [this]
    exact isClosed_singleton.preimage hF
  have : LocallyCompactSpace F.ker := hkcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : DiscreteTopology (L.subgroupOf F.ker) := by
    have hinj : Function.Injective
        (fun x : L.subgroupOf F.ker => (⟨((x : F.ker) : G), x.2⟩ : L)) := by
      intro x y hxy
      exact Subtype.ext (Subtype.ext (congrArg (fun z : L => (z : G)) hxy))
    have hcont : Continuous
        (fun x : L.subgroupOf F.ker => (⟨((x : F.ker) : G), x.2⟩ : L)) := by fun_prop
    exact DiscreteTopology.of_continuous_injective hcont hinj
  have hfin := finite_inter_discrete (L.map F) (hK.image hF).inv
  let D : Set A := (F '' K)⁻¹ ∩ (L.map F : Set A)
  have hch : ∀ d : A, ∃ l : G, d ∈ D → l ∈ L ∧ F l = d := by
    intro d
    by_cases hd : d ∈ D
    · obtain ⟨l, hl, hld⟩ := hd.2
      exact ⟨l, fun _ => ⟨hl, hld⟩⟩
    · exact ⟨1, fun h => absurd h hd⟩
  choose c hc using hch
  have hK' : IsCompact (⋃ d ∈ D, (fun k : G => k * c d) '' K) :=
    hfin.isCompact_biUnion fun d _ => hK.image (by fun_prop)
  refine fg_of_cocompact (G := F.ker) _ ((fun x : F.ker => (x : G)) ⁻¹' _)
    (hkcl.isClosedEmbedding_subtypeVal.isCompact_preimage hK') ?_
  rintro ⟨x, hx⟩
  obtain ⟨k, hk, l, hl, rfl⟩ := hKL x
  have hkl : F k * F l = 1 := by
    rw [← map_mul]
    exact MonoidHom.mem_ker.mp hx
  have hFl : F l = (F k)⁻¹ := (inv_eq_of_mul_eq_one_right hkl).symm
  have hd : F l ∈ D := by
    refine ⟨?_, l, hl, rfl⟩
    rw [hFl]
    exact inv_mem_inv.mpr ⟨k, hk, rfl⟩
  obtain ⟨hcL, hcF⟩ := hc _ hd
  have h1 : k * c (F l) ∈ F.ker := by
    rw [MonoidHom.mem_ker, map_mul, hcF, hkl]
  have h2 : (c (F l))⁻¹ * l ∈ F.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hcF, inv_mul_cancel]
  refine ⟨⟨k * c (F l), h1⟩, mem_biUnion hd ⟨k, hk, rfl⟩, ⟨(c (F l))⁻¹ * l, h2⟩,
    L.mul_mem (L.inv_mem hcL) hl, Subtype.ext ?_⟩
  change k * l = k * c (F l) * ((c (F l))⁻¹ * l)
  group

/-- Selberg's lemma for a commuting pair. -/
theorem centralizer_pair_cocompact (L : Subgroup G) [DiscreteTopology L] (K : Set G)
    (hK : IsCompact K) (hKL : ∀ x : G, ∃ k ∈ K, ∃ l ∈ L, x = k * l) (s u : G)
    (hs : s ∈ L) (hu : u ∈ L) (hsu : u * s = s * u) :
    ∃ K' : Set G, IsCompact K' ∧ ∀ g : G, g * s = s * g → g * u = u * g →
      ∃ k ∈ K', ∃ l ∈ L, l * s = s * l ∧ l * u = u * l ∧ g = k * l := by
  obtain ⟨K₁, hK₁, h₁⟩ := centralizer_cocompact_rel L K hK univ (fun x _ => hKL x) s hs
  let M : Subgroup G := L ⊓ Subgroup.centralizer {s}
  have hM : ∀ x : G, x ∈ M ↔ x ∈ L ∧ x * s = s * x := fun x => by
    rw [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
  have : DiscreteTopology M :=
    DiscreteTopology.of_subset (s := (L : Set G)) inferInstance (fun x hx => ((hM x).mp hx).1)
  obtain ⟨K₂, hK₂, h₂⟩ := centralizer_cocompact_rel M K₁ hK₁ {g | g * s = s * g}
    (fun x hx => by
      obtain ⟨k, hk, l, hl, hls, h⟩ := h₁ x (mem_univ x) hx
      exact ⟨k, hk, l, (hM l).mpr ⟨hl, hls⟩, h⟩) u ((hM u).mpr ⟨hu, hsu⟩)
  refine ⟨K₂, hK₂, fun g hgs hgu => ?_⟩
  obtain ⟨k, hk, l, hl, hlu, h⟩ := h₂ g hgs hgu
  exact ⟨k, hk, l, ((hM l).mp hl).1, ((hM l).mp hl).2, hlu, h⟩

/-- For a cocompact discrete subgroup `L` and a compact set `V`, the elements of `L` in the
subgroup generated by `V` lie in a finitely generated subgroup of `L`. -/
theorem exists_finite_generating (L : Subgroup G) [DiscreteTopology L] (K : Set G)
    (hK : IsCompact K) (hKL : ∀ x : G, ∃ k ∈ K, ∃ l ∈ L, x = k * l) (V : Set G)
    (hV : IsCompact V) :
    ∃ S : Set G, S.Finite ∧ S ⊆ L ∧ ∀ l ∈ L, l ∈ Subgroup.closure V → l ∈ Subgroup.closure S := by
  let W : Set G := insert 1 K
  have hW : IsCompact W := hK.insert 1
  let T : Set G := K⁻¹ * ((V ∪ V⁻¹) * W) ∪ W
  have hT : IsCompact T := (hK.inv.mul ((hV.union hV.inv).mul hW)).union hW
  refine ⟨T ∩ L, finite_inter_discrete L hT, inter_subset_right, ?_⟩
  have step : ∀ v ∈ V ∪ V⁻¹, ∀ w ∈ W, ∃ w' ∈ W, ∃ m ∈ Subgroup.closure (T ∩ (L : Set G)),
      v * w = w' * m := by
    intro v hv w hw
    obtain ⟨k, hk, l, hl, h⟩ := hKL (v * w)
    refine ⟨k, Or.inr hk, l, Subgroup.subset_closure ⟨Or.inl ?_, hl⟩, h⟩
    have h2 : l = k⁻¹ * (v * w) := by rw [h, inv_mul_cancel_left]
    rw [h2]
    exact mul_mem_mul (inv_mem_inv.mpr hk) (mul_mem_mul hv hw)
  have key : ∀ x ∈ Subgroup.closure V, ∃ w ∈ W, ∃ m ∈ Subgroup.closure (T ∩ (L : Set G)),
      x = w * m := by
    intro x hx
    induction hx using Subgroup.closure_induction_left with
    | one => exact ⟨1, Or.inl rfl, 1, one_mem _, (mul_one 1).symm⟩
    | mul_left x hx y _ ih =>
      obtain ⟨w, hw, m, hm, rfl⟩ := ih
      obtain ⟨w', hw', m', hm', h⟩ := step x (Or.inl hx) w hw
      exact ⟨w', hw', m' * m, mul_mem hm' hm, by rw [← mul_assoc, h, mul_assoc]⟩
    | inv_mul_cancel x hx y _ ih =>
      obtain ⟨w, hw, m, hm, rfl⟩ := ih
      obtain ⟨w', hw', m', hm', h⟩ := step x⁻¹ (Or.inr (inv_mem_inv.mpr hx)) w hw
      exact ⟨w', hw', m' * m, mul_mem hm' hm, by rw [← mul_assoc, h, mul_assoc]⟩
  intro l hl hlV
  obtain ⟨w, hw, m, hm, h⟩ := key l hlV
  have hmL : m ∈ L := (Subgroup.closure_le L).mpr inter_subset_right hm
  have hwL : w ∈ L := by
    rw [← mul_inv_eq_iff_eq_mul.mpr h]
    exact L.mul_mem hl (L.inv_mem hmL)
  rw [h]
  exact mul_mem (Subgroup.subset_closure ⟨Or.inr hw, hwL⟩) hm

/-- The path component of `1` lies in the subgroup generated by any neighbourhood of `1`. -/
theorem mem_closure_of_joined {V : Set G} (hV : V ∈ 𝓝 (1 : G)) {x : G} (hx : Joined 1 x) :
    x ∈ Subgroup.closure V := by
  have hopen : IsOpen (Subgroup.closure V : Set G) :=
    Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset hV Subgroup.subset_closure)
  have hclopen : IsClopen (Subgroup.closure V : Set G) :=
    ⟨Subgroup.isClosed_of_isOpen _ hopen, hopen⟩
  exact (isPreconnected_range hx.somePath.continuous).subset_isClopen hclopen
    ⟨1, ⟨0, hx.somePath.source⟩, one_mem _⟩ ⟨1, hx.somePath.target⟩

end Cocompact

/-! ### The free group end of the argument -/

/-- Kill all letters from `m` on. -/
noncomputable def cut (m : ℕ) : FreeGroup ℕ →* FreeGroup ℕ :=
  FreeGroup.lift fun i => if i < m then FreeGroup.of i else 1

theorem eventually_cut (x : FreeGroup ℕ) : ∀ᶠ m in Filter.atTop, cut m x = x := by
  induction x using FreeGroup.induction_on with
  | C1 => simp
  | of i =>
    filter_upwards [Filter.eventually_gt_atTop i] with m hm
    simp [cut, hm]
  | inv_of i ih =>
    filter_upwards [ih] with m hm
    rw [map_inv, hm]
  | mul x y hx hy =>
    filter_upwards [hx, hy] with m h1 h2
    rw [map_mul, h1, h2]

open ModularGroup in
/-- A nested commutator of powers that is nontrivial in `SL(2, ℤ)`. -/
theorem sl_commutator_ne (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    ⁅⁅T ^ k, S⁆, ⁅(S * T⁻¹ * S⁻¹) ^ l, S⁆⁆ ≠ 1 := by
  have hTk : ((T ^ k : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
      = !![1, (k : ℤ); 0, 1] := by
    rw [← zpow_natCast]
    exact coe_T_zpow k
  have hTl : (((T⁻¹) ^ l : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
      = !![1, -(l : ℤ); 0, 1] := by
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]
    exact coe_T_zpow (-l)
  have hA : ((⁅T ^ k, S⁆ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
      = !![1 + (k : ℤ) ^ 2, (k : ℤ); (k : ℤ), 1] := by
    rw [commutatorElement_def]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, hTk, coe_S,
      Matrix.adjugate_fin_two_of]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hB : ((⁅(S * T⁻¹ * S⁻¹) ^ l, S⁆ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = !![1, (l : ℤ); (l : ℤ), 1 + (l : ℤ) ^ 2] := by
    rw [conj_pow, commutatorElement_def]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, hTl, coe_S,
      Matrix.adjugate_fin_two_of]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  intro h
  rw [commutatorElement_eq_one_iff_mul_comm] at h
  have h1 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℤ =>
    (M : Matrix (Fin 2) (Fin 2) ℤ) 0 1) h
  simp only [Matrix.SpecialLinearGroup.coe_mul, hA, hB] at h1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h1
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have hl' : (0 : ℤ) < l := by exact_mod_cast hl
  nlinarith [mul_pos hk' hl', mul_pos (mul_pos hk' hl') hk', mul_pos (mul_pos hk' hl') hl']

/-- Nested commutators of powers of four different letters are nontrivial. -/
theorem free_commutator_ne (m k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    ⁅⁅FreeGroup.of m ^ k, FreeGroup.of (m + 1)⁆,
      ⁅FreeGroup.of (m + 2) ^ l, FreeGroup.of (m + 3)⁆⁆ ≠ (1 : FreeGroup ℕ) := by
  intro h
  let q : FreeGroup ℕ →* Matrix.SpecialLinearGroup (Fin 2) ℤ := FreeGroup.lift fun i =>
    if i = m then ModularGroup.T else if i = m + 2 then
      ModularGroup.S * ModularGroup.T⁻¹ * ModularGroup.S⁻¹ else ModularGroup.S
  have h1 := congrArg q h
  simp only [map_commutatorElement, map_pow, map_one] at h1
  have e0 : q (FreeGroup.of m) = ModularGroup.T := by simp [q]
  have e1 : q (FreeGroup.of (m + 1)) = ModularGroup.S := by simp [q]
  have e2 : q (FreeGroup.of (m + 2)) = ModularGroup.S * ModularGroup.T⁻¹ * ModularGroup.S⁻¹ := by
    simp [q]
  have e3 : q (FreeGroup.of (m + 3)) = ModularGroup.S := by simp [q]
  rw [e0, e1, e2, e3] at h1
  exact sl_commutator_ne k l hk hl h1

/-- A finite set of the free group of countable rank misses, in the subgroup it generates, all
nested commutators of powers of some four letters. -/
theorem exists_letters_avoiding (S : Set (FreeGroup ℕ)) (hS : S.Finite) :
    ∃ m : ℕ, ∀ k l : ℕ, 0 < k → 0 < l →
      ⁅⁅FreeGroup.of m ^ k, FreeGroup.of (m + 1)⁆,
        ⁅FreeGroup.of (m + 2) ^ l, FreeGroup.of (m + 3)⁆⁆ ∉ Subgroup.closure S := by
  obtain ⟨m, hm⟩ := (hS.eventually_all.mpr fun x _ => eventually_cut x).exists
  refine ⟨m, fun k l hk hl hmem => free_commutator_ne m k l hk hl ?_⟩
  have hfix : ∀ x ∈ Subgroup.closure S, cut m x = x := by
    intro x hx
    have : Subgroup.closure S ≤ (cut m).eqLocus (MonoidHom.id _) :=
      (Subgroup.closure_le _).mpr hm
    exact this hx
  rw [← hfix _ hmem]
  simp [map_commutatorElement, cut]

/-! ### The crux, reduced to a statement about paths -/

/-- If `s` commutes with `y`, and moves `x` only by something commuting with `x` and `y`, then `s`
commutes with the commutator of `x` and `y`. -/
theorem commute_commutator {G : Type*} [Group G] (s x y z : G) (hy : s * y = y * s)
    (hx : s * x * s⁻¹ = z * x) (hzx : z * x = x * z) (hzy : z * y = y * z) :
    s * ⁅x, y⁆ = ⁅x, y⁆ * s := by
  have h1 : s * ⁅x, y⁆ * s⁻¹ = ⁅s * x * s⁻¹, s * y * s⁻¹⁆ := conjugate_commutatorElement x y s
  have h2 : s * y * s⁻¹ = y := mul_inv_eq_iff_eq_mul.mpr hy
  have h3 : ⁅z * x, y⁆ = ⁅x, y⁆ := by
    have hzy' : z * y * z⁻¹ = y := mul_inv_eq_iff_eq_mul.mpr hzy
    calc ⁅z * x, y⁆ = z * x * y * x⁻¹ * z⁻¹ * y⁻¹ := by rw [commutatorElement_def]; group
      _ = x * (z * y * z⁻¹) * z * x⁻¹ * z⁻¹ * y⁻¹ := by rw [hzx]; group
      _ = x * y * (z * x⁻¹) * z⁻¹ * y⁻¹ := by rw [hzy']; group
      _ = x * y * (x⁻¹ * z) * z⁻¹ * y⁻¹ := by
        have : z * x⁻¹ = x⁻¹ * z := ((Commute.inv_right (show Commute z x from hzx))).eq
        rw [this]
      _ = ⁅x, y⁆ := by rw [commutatorElement_def]; group
  rw [hx, h2, h3] at h1
  exact mul_inv_eq_iff_eq_mul.mp h1

/-- The crux, with all the Lie theory isolated in `hpath`. Let `L` be a cocompact discrete subgroup
of a locally compact Hausdorff group, and `s`, `u` commuting elements of `L` whose common
centralizer in `L` maps onto a free group of infinite rank. Then it is impossible that all nested
commutators of suitable powers are joined to `1` inside the common centralizer. -/
theorem false_of_commutator_paths {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (L : Subgroup G) [DiscreteTopology L] (K : Set G) (hK : IsCompact K)
    (hKL : ∀ x : G, ∃ k ∈ K, ∃ l ∈ L, x = k * l) (s u : G) (hs : s ∈ L) (hu : u ∈ L)
    (hsu : u * s = s * u)
    (φ : (L ⊓ Subgroup.centralizer {s, u} : Subgroup G) →* FreeGroup ℕ)
    (hφ : Function.Surjective φ)
    (hpath : ∀ a b c d : (L ⊓ Subgroup.centralizer {s, u} : Subgroup G),
      ∃ k l : ℕ, 0 < k ∧ 0 < l ∧
        JoinedIn (Subgroup.centralizer {s, u} : Set G) 1 (⁅⁅a ^ k, b⁆, ⁅c ^ l, d⁆⁆ :
          (L ⊓ Subgroup.centralizer {s, u} : Subgroup G))) : False := by
  let P : Subgroup G := Subgroup.centralizer {s, u}
  have hP : ∀ x : G, x ∈ P ↔ x * s = s * x ∧ x * u = u * x := by
    intro x
    rw [Subgroup.mem_centralizer_iff]
    constructor
    · intro h
      exact ⟨(h s (Or.inl rfl)).symm, (h u (Or.inr rfl)).symm⟩
    · rintro ⟨h1, h2⟩ y (rfl | rfl)
      · exact h1.symm
      · exact h2.symm
  have hPcl : IsClosed (P : Set G) := by
    have : (P : Set G) = {x | x * s = s * x} ∩ {x | x * u = u * x} := by
      ext x
      exact hP x
    rw [this]
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_eq (by fun_prop) (by fun_prop))
  have : LocallyCompactSpace P := hPcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hdisc : DiscreteTopology (L.subgroupOf P) := by
    have hinj : Function.Injective
        (fun x : L.subgroupOf P => (⟨((x : P) : G), x.2⟩ : L)) := by
      intro x y hxy
      exact Subtype.ext (Subtype.ext (congrArg (fun z : L => (z : G)) hxy))
    have hcont : Continuous
        (fun x : L.subgroupOf P => (⟨((x : P) : G), x.2⟩ : L)) := by fun_prop
    exact DiscreteTopology.of_continuous_injective hcont hinj
  obtain ⟨K', hK', hcov⟩ := centralizer_pair_cocompact L K hK hKL s u hs hu hsu
  obtain ⟨V, hV, hV1⟩ := exists_compact_mem_nhds (1 : P)
  obtain ⟨S, hSfin, hSL, hS⟩ := exists_finite_generating (L.subgroupOf P)
    ((fun x : P => (x : G)) ⁻¹' K') (hPcl.isClosedEmbedding_subtypeVal.isCompact_preimage hK')
    (by
      rintro ⟨x, hx⟩
      obtain ⟨k, hk, l, hl, hls, hlu, h⟩ := hcov x ((hP x).mp hx).1 ((hP x).mp hx).2
      have hlP : l ∈ P := (hP l).mpr ⟨hls, hlu⟩
      have hkP : k ∈ P := by
        rw [← mul_inv_eq_iff_eq_mul.mpr h]
        exact P.mul_mem hx (P.inv_mem hlP)
      exact ⟨⟨k, hkP⟩, hk, ⟨l, hlP⟩, hl, Subtype.ext h⟩) V hV
  let j : L.subgroupOf P →* (L ⊓ P : Subgroup G) :=
    { toFun := fun x => ⟨((x : P) : G), x.2, (x : P).2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let ψ : L.subgroupOf P →* FreeGroup ℕ := φ.comp j
  have hS' : ((fun x : L.subgroupOf P => (x : P)) ⁻¹' S).Finite :=
    hSfin.preimage Subtype.val_injective.injOn
  obtain ⟨m, hm⟩ := exists_letters_avoiding _ (hS'.image ψ)
  obtain ⟨a, ha⟩ := hφ (FreeGroup.of m)
  obtain ⟨b, hb⟩ := hφ (FreeGroup.of (m + 1))
  obtain ⟨c, hc⟩ := hφ (FreeGroup.of (m + 2))
  obtain ⟨d, hd⟩ := hφ (FreeGroup.of (m + 3))
  obtain ⟨k, l, hk, hl, hjoin⟩ := hpath a b c d
  refine hm k l hk hl ?_
  set w : (L ⊓ P : Subgroup G) := ⁅⁅a ^ k, b⁆, ⁅c ^ l, d⁆⁆ with hw
  have hφw : φ w = ⁅⁅FreeGroup.of m ^ k, FreeGroup.of (m + 1)⁆,
      ⁅FreeGroup.of (m + 2) ^ l, FreeGroup.of (m + 3)⁆⁆ := by
    rw [hw]
    simp only [map_commutatorElement, map_pow, ha, hb, hc, hd]
  let w' : L.subgroupOf P := ⟨⟨(w : G), w.2.2⟩, w.2.1⟩
  have hw' : (w' : P) ∈ Subgroup.closure S := by
    refine hS _ w'.2 (mem_closure_of_joined hV1 ?_)
    exact hjoin.joined_subtype
  have hmem : w' ∈ Subgroup.closure ((fun x : L.subgroupOf P => (x : P)) ⁻¹' S) := by
    have hmap : Subgroup.closure S ≤ (Subgroup.closure
        ((fun x : L.subgroupOf P => (x : P)) ⁻¹' S)).map (L.subgroupOf P).subtype := by
      rw [Subgroup.closure_le]
      intro x hx
      exact ⟨⟨x, hSL hx⟩, Subgroup.subset_closure hx, rfl⟩
    obtain ⟨y, hy, hyw⟩ := hmap hw'
    have : y = w' := Subtype.ext hyw
    exact this ▸ hy
  rw [← hφw]
  have h2 : ψ w' ∈ (Subgroup.closure ((fun x : L.subgroupOf P => (x : P)) ⁻¹' S)).map ψ :=
    ⟨w', hmem, rfl⟩
  rw [MonoidHom.map_closure] at h2
  exact h2

/-! ### The paths, from the exponential map -/

section Paths

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- What is used of the exponential map `V → G` and the adjoint representation of a connected Lie
group. -/
structure ExpData (G V : Type*) [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] where
  exp : V → G
  Ad : G →* (V ≃ₗ[ℝ] V)
  continuous_exp : Continuous exp
  exp_neg : ∀ Y, exp (-Y) = (exp Y)⁻¹
  conj_exp : ∀ g Y, g * exp Y * g⁻¹ = exp (Ad g Y)
  generates : Subgroup.closure (range exp) = ⊤

/-- What is used of a closed connected subgroup `J`, with Lie algebra `h`, and of its normalizer,
with Lie algebra `n`. -/
structure IsotropyData (D : ExpData G V) (J : Subgroup G) (h n : Submodule ℝ V) : Prop where
  gen : J = Subgroup.closure (D.exp '' h)
  ad_h : ∀ g ∈ (Subgroup.normalizer (J : Set G)), ∀ Y ∈ h, D.Ad g Y ∈ h
  ad_n : ∀ g ∈ (Subgroup.normalizer (J : Set G)), ∀ Y ∈ n, D.Ad g Y ∈ n
  ad_J : ∀ g ∈ J, ∀ Y ∈ n, D.Ad g Y - Y ∈ h
  joined : ∀ g : G, JoinedIn ((Subgroup.normalizer (J : Set G)) : Set G) 1 g → g ∈ Subgroup.closure (D.exp '' n)
  exp_n : ∀ Y ∈ n, D.exp Y ∈ (Subgroup.normalizer (J : Set G))
  exp_add : ∀ Y ∈ n, ∀ Z ∈ h, (D.exp Y)⁻¹ * D.exp (Y + Z) ∈ J

/-- A path of automorphisms from `1` to a power of `A`, inside the algebra generated by `A`. -/
def HasPowerPath (D : ExpData G V) (A : V ≃ₗ[ℝ] V) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ φ : ℝ → (V ≃ₗ[ℝ] V), (∀ Y, Continuous fun t => φ t Y) ∧ φ 0 = 1 ∧
    φ 1 = A ^ k ∧ (∀ t Y, D.Ad (D.exp (φ t Y)) = φ t * D.Ad (D.exp Y) * (φ t)⁻¹) ∧
    ∀ t, ((φ t : V →ₗ[ℝ] V) ∈ Algebra.adjoin ℝ {(A : Module.End ℝ V)}) ∧
      (((φ t)⁻¹ : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) ∈ Algebra.adjoin ℝ {(A : Module.End ℝ V)}

/-- Endomorphisms preserving `h` and `n` and commuting with `S` on `n` modulo `h`. -/
def Good (S : V ≃ₗ[ℝ] V) (h n : Submodule ℝ V) (B : V →ₗ[ℝ] V) : Prop :=
  (∀ Y ∈ h, B Y ∈ h) ∧ (∀ Y ∈ n, B Y ∈ n) ∧ ∀ Y ∈ n, S (B Y) - B (S Y) ∈ h

theorem Good.mul {S : V ≃ₗ[ℝ] V} {h n : Submodule ℝ V} (_hSn : ∀ Y ∈ n, S Y ∈ n)
    {A B : V →ₗ[ℝ] V} (hA : Good S h n A) (hB : Good S h n B) : Good S h n (A ∘ₗ B) := by
  refine ⟨fun Y hY => hA.1 _ (hB.1 _ hY), fun Y hY => hA.2.1 _ (hB.2.1 _ hY), fun Y hY => ?_⟩
  have h1 := hA.2.2 (B Y) (hB.2.1 _ hY)
  have h2 := hA.1 _ (hB.2.2 Y hY)
  have h3 := h.add_mem h1 h2
  rw [map_sub] at h3
  simpa using h3

theorem Good.of_adjoin {S : V ≃ₗ[ℝ] V} {h n : Submodule ℝ V} (hSn : ∀ Y ∈ n, S Y ∈ n)
    {A : V →ₗ[ℝ] V} (hA : Good S h n A) {B : V →ₗ[ℝ] V}
    (hB : B ∈ Algebra.adjoin ℝ {(A : Module.End ℝ V)}) : Good S h n B := by
  induction hB using Algebra.adjoin_induction with
  | mem x hx =>
    rw [mem_singleton_iff] at hx
    rw [hx]
    exact hA
  | algebraMap r =>
    refine ⟨fun Y hY => ?_, fun Y hY => ?_, fun Y hY => ?_⟩
    · exact h.smul_mem r hY
    · exact n.smul_mem r hY
    · have : S ((algebraMap ℝ (Module.End ℝ V) r) Y) - (algebraMap ℝ (Module.End ℝ V) r) (S Y) = 0 := by
        simp [Module.algebraMap_end_apply]
      rw [this]
      exact h.zero_mem
  | add x y _ _ hx hy =>
    refine ⟨fun Y hY => h.add_mem (hx.1 _ hY) (hy.1 _ hY),
      fun Y hY => n.add_mem (hx.2.1 _ hY) (hy.2.1 _ hY), fun Y hY => ?_⟩
    have h1 := h.add_mem (hx.2.2 Y hY) (hy.2.2 Y hY)
    have h2 : S ((x + y) Y) - (x + y) (S Y) = S (x Y) - x (S Y) + (S (y Y) - y (S Y)) := by
      rw [LinearMap.add_apply, LinearMap.add_apply, map_add]
      abel
    rw [h2]
    exact h1
  | mul x y _ _ hx hy => exact Good.mul hSn hx hy

/-- Elements of the normalizer that commute with `s` modulo `J` have good adjoint maps. -/
theorem good_ad {D : ExpData G V} {J : Subgroup G} {h n : Submodule ℝ V}
    (I : IsotropyData D J h n) {s g : G} (hs : s ∈ (Subgroup.normalizer (J : Set G))) (hg : g ∈ (Subgroup.normalizer (J : Set G)))
    (hsg : (g * s)⁻¹ * (s * g) ∈ J) :
    Good (D.Ad s) h n (D.Ad g : V →ₗ[ℝ] V) := by
  refine ⟨I.ad_h g hg, I.ad_n g hg, fun Y hY => ?_⟩
  have h1 := I.ad_h g hg _ (I.ad_h s hs _ (I.ad_J _ hsg Y hY))
  have h2 : D.Ad g (D.Ad s (D.Ad ((g * s)⁻¹ * (s * g)) Y)) = D.Ad s (D.Ad g Y) := by
    simp only [← LinearEquiv.mul_apply, ← map_mul]
    congr 2
    group
  rw [map_sub, map_sub, h2] at h1
  exact h1

/-- The path that joins `1` to the commutator of `a ^ k` and `b`. -/
theorem exists_commutator_path {D : ExpData G V} {J : Subgroup G} {h n : Submodule ℝ V}
    (I : IsotropyData D J h n) (T : Set G) (hT : ∀ s ∈ T, s ∈ (Subgroup.normalizer (J : Set G))) (a b : G)
    (ha : a ∈ (Subgroup.normalizer (J : Set G))) (hb : b ∈ (Subgroup.normalizer (J : Set G)))
    (hTa : ∀ s ∈ T, (a * s)⁻¹ * (s * a) ∈ J) (hTb : ∀ s ∈ T, (b * s)⁻¹ * (s * b) ∈ J)
    (hA : HasPowerPath D (D.Ad a)) :
    ∃ k : ℕ, 0 < k ∧ ∃ c : ℝ → G, Continuous c ∧ c 0 = 1 ∧ c 1 = ⁅a ^ k, b⁆ ∧
      (∀ t, c t ∈ (Subgroup.normalizer (J : Set G))) ∧
      ∀ t, ∀ s ∈ T, ∀ Y ∈ n, D.Ad (s * c t * s⁻¹ * (c t)⁻¹) Y - Y ∈ h := by
  obtain ⟨k, hk, φ, hφc, hφ0, hφ1, hφA, hφad⟩ := hA
  have hlist : ∀ g : G, ∃ l : List V, (l.map D.exp).prod = g := by
    intro g
    have hg : g ∈ Subgroup.closure (range D.exp) := D.generates ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨Y, rfl⟩ := hx
      exact ⟨[Y], by simp⟩
    | one => exact ⟨[], rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨l, rfl⟩ := hx
      obtain ⟨l', rfl⟩ := hy
      exact ⟨l ++ l', by simp⟩
    | inv x _ hx =>
      obtain ⟨l, rfl⟩ := hx
      refine ⟨(l.map fun Y => -Y).reverse, ?_⟩
      rw [List.prod_inv_reverse, List.map_reverse, List.map_map, List.map_map]
      congr 2
      exact List.map_congr_left fun Y _ => D.exp_neg Y
  obtain ⟨l, hl⟩ := hlist b
  let e : ℝ → G := fun t => (l.map fun Y => D.exp (φ t Y)).prod
  have he : Continuous e :=
    continuous_list_prod l fun Y _ => D.continuous_exp.comp (hφc Y)
  have he0 : e 0 = b := by
    rw [← hl]
    simp [e, hφ0]
  have he1 : e 1 = a ^ k * b * (a ^ k)⁻¹ := by
    have h1 : ∀ m : List V, (m.map fun Y => D.exp (φ 1 Y)).prod
        = a ^ k * (m.map D.exp).prod * (a ^ k)⁻¹ := by
      intro m
      induction m with
      | nil => simp
      | cons Y m ih =>
        rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, hφ1, ← map_pow,
          ← D.conj_exp]
        group
    rw [← hl]
    exact h1 l
  have hAde : ∀ t, D.Ad (e t) = φ t * D.Ad b * (φ t)⁻¹ := by
    intro t
    have h1 : ∀ m : List V, D.Ad (m.map fun Y => D.exp (φ t Y)).prod
        = φ t * D.Ad (m.map D.exp).prod * (φ t)⁻¹ := by
      intro m
      induction m with
      | nil => simp
      | cons Y m ih =>
        rw [List.map_cons, List.prod_cons, map_mul, ih, List.map_cons, List.prod_cons, hφA,
          map_mul]
        group
    rw [← hl]
    exact h1 l
  have hbi : b⁻¹ ∈ (Subgroup.normalizer (J : Set G)) := (Subgroup.normalizer (J : Set G)).inv_mem hb
  -- any two-sided invariant statement about `h`, using the trivial test element `1`
  have hinv : ∀ s ∈ (Subgroup.normalizer (J : Set G)), (a * s)⁻¹ * (s * a) ∈ J → (b * s)⁻¹ * (s * b) ∈ J → ∀ t,
      Good (D.Ad s) h n (D.Ad (e t * b⁻¹) : V →ₗ[ℝ] V) ∧
      Good (D.Ad s) h n (D.Ad (e t * b⁻¹)⁻¹ : V →ₗ[ℝ] V) := by
    intro s hs hsa hsb t
    have hSn := I.ad_n s hs
    have hga := good_ad I hs ha hsa
    have hgb := good_ad I hs hb hsb
    have hsb' : (b⁻¹ * s)⁻¹ * (s * b⁻¹) ∈ J := by
      have h1 := (Subgroup.mem_normalizer_iff.mp hb _).mp (J.inv_mem hsb)
      have h2 : b * ((b * s)⁻¹ * (s * b))⁻¹ * b⁻¹ = (b⁻¹ * s)⁻¹ * (s * b⁻¹) := by group
      rwa [h2] at h1
    have hgb' := good_ad I hs hbi hsb'
    have h1 := Good.of_adjoin hSn hga (hφad t).1
    have h2 := Good.of_adjoin hSn hga (hφad t).2
    constructor
    · have h3 := Good.mul hSn (Good.mul hSn (Good.mul hSn h1 hgb) h2) hgb'
      have h4 : D.Ad (e t * b⁻¹) = φ t * D.Ad b * (φ t)⁻¹ * D.Ad b⁻¹ := by rw [map_mul, hAde]
      rw [h4]
      exact h3
    · have h3 := Good.mul hSn (Good.mul hSn (Good.mul hSn hgb h1) hgb') h2
      have h4 : D.Ad (e t * b⁻¹)⁻¹ = D.Ad b * φ t * D.Ad b⁻¹ * (φ t)⁻¹ := by
        rw [mul_inv_rev, inv_inv, map_mul, map_inv D.Ad (e t), map_inv D.Ad b, hAde]
        simp only [mul_inv_rev, inv_inv, mul_assoc]
      rw [h4]
      exact h3
  have hmemJ : ∀ g : G, (∀ Y ∈ h, D.Ad g Y ∈ h) → ∀ x ∈ J, g * x * g⁻¹ ∈ J := by
    intro g hg x hx
    have h1 : J ≤ J.comap (MulAut.conj g).toMonoidHom := by
      conv_lhs => rw [I.gen]
      rw [Subgroup.closure_le]
      rintro _ ⟨Y, hY, rfl⟩
      change g * D.exp Y * g⁻¹ ∈ J
      rw [D.conj_exp, I.gen]
      exact Subgroup.subset_closure ⟨_, hg Y hY, rfl⟩
    exact h1 hx
  have hnorm : ∀ t, e t * b⁻¹ ∈ (Subgroup.normalizer (J : Set G)) := by
    intro t
    have h1 := hinv 1 (one_mem _) (by simpa using J.one_mem) (by simpa using J.one_mem) t
    rw [Subgroup.mem_normalizer_iff]
    intro x
    refine ⟨hmemJ _ h1.1.1 x, fun hx => ?_⟩
    have h2 := hmemJ _ h1.2.1 _ hx
    have h3 : (e t * b⁻¹)⁻¹ * (e t * b⁻¹ * x * (e t * b⁻¹)⁻¹) * ((e t * b⁻¹)⁻¹)⁻¹ = x := by group
    rwa [h3] at h2
  refine ⟨k, hk, fun t => e t * b⁻¹, he.mul continuous_const, ?_, ?_, hnorm, ?_⟩
  · change e 0 * b⁻¹ = 1
    rw [he0, mul_inv_cancel]
  · change e 1 * b⁻¹ = _
    rw [he1, commutatorElement_def]
  · intro t s hs Y hY
    have hsN := hT s hs
    have hg := (hinv s hsN (hTa s hs) (hTb s hs) t).1
    set c := e t * b⁻¹ with hc
    have hcN := hnorm t
    have hX : D.Ad (c * s)⁻¹ Y ∈ n :=
      I.ad_n _ ((Subgroup.normalizer (J : Set G)).inv_mem ((Subgroup.normalizer (J : Set G)).mul_mem hcN hsN)) Y hY
    have h1 := hg.2.2 _ hX
    have h2 : D.Ad s (D.Ad c (D.Ad (c * s)⁻¹ Y)) = D.Ad (s * c * s⁻¹ * c⁻¹) Y := by
      simp only [← LinearEquiv.mul_apply, ← map_mul]
      congr 2
      group
    have h3 : D.Ad c (D.Ad s (D.Ad (c * s)⁻¹ Y)) = Y := by
      simp only [← LinearEquiv.mul_apply, ← map_mul]
      have h5 : c * (s * (c * s)⁻¹) = 1 := by group
      rw [h5, map_one]
      rfl
    have h4 : D.Ad s (D.Ad c (D.Ad (c * s)⁻¹ Y)) - D.Ad c (D.Ad s (D.Ad (c * s)⁻¹ Y)) ∈ h := h1
    rw [h2, h3] at h4
    exact h4

/-- The nested commutator is joined to `1` inside the centralizer of `T`, in the quotient of the
normalizer of `J` by `J`. -/
theorem joinedIn_nested_commutator {D : ExpData G V} {J : Subgroup G} {h n : Submodule ℝ V}
    (I : IsotropyData D J h n) (T : Set (Subgroup.normalizer (J : Set G)))
    (a b c d : Subgroup.normalizer (J : Set G))
    (hTa : ∀ s ∈ T, (a * s)⁻¹ * (s * a) ∈ J.subgroupOf (Subgroup.normalizer (J : Set G)))
    (hTb : ∀ s ∈ T, (b * s)⁻¹ * (s * b) ∈ J.subgroupOf (Subgroup.normalizer (J : Set G)))
    (hTc : ∀ s ∈ T, (c * s)⁻¹ * (s * c) ∈ J.subgroupOf (Subgroup.normalizer (J : Set G)))
    (hTd : ∀ s ∈ T, (d * s)⁻¹ * (s * d) ∈ J.subgroupOf (Subgroup.normalizer (J : Set G)))
    (hA : HasPowerPath D (D.Ad a)) (hC : HasPowerPath D (D.Ad c)) :
    ∃ k l : ℕ, 0 < k ∧ 0 < l ∧
      JoinedIn {x : Subgroup.normalizer (J : Set G) ⧸
          J.subgroupOf (Subgroup.normalizer (J : Set G)) |
          ∀ s ∈ T, (QuotientGroup.mk s) * x = x * (QuotientGroup.mk s)} 1
        (QuotientGroup.mk ⁅⁅a ^ k, b⁆, ⁅c ^ l, d⁆⁆) := by
  let N : Subgroup G := Subgroup.normalizer (J : Set G)
  let q : N →* N ⧸ J.subgroupOf N := QuotientGroup.mk' (J.subgroupOf N)
  have hq : ∀ x y : N, q x = q y ↔ (x : G)⁻¹ * (y : G) ∈ J := by
    intro x y
    exact QuotientGroup.eq
  let Tg : Set G := (fun x : N => (x : G)) '' T
  have hTg : ∀ s ∈ Tg, s ∈ N := by
    rintro _ ⟨s, -, rfl⟩
    exact s.2
  obtain ⟨k, hk, c₁, hc₁, hc₁0, hc₁1, hc₁N, hc₁T⟩ := exists_commutator_path I Tg hTg a b a.2 b.2
    (by rintro _ ⟨s, hs, rfl⟩; exact hTa s hs) (by rintro _ ⟨s, hs, rfl⟩; exact hTb s hs) hA
  obtain ⟨l, hl, c₂, hc₂, hc₂0, hc₂1, hc₂N, -⟩ := exists_commutator_path I Tg hTg c d c.2 d.2
    (by rintro _ ⟨s, hs, rfl⟩; exact hTc s hs) (by rintro _ ⟨s, hs, rfl⟩; exact hTd s hs) hC
  refine ⟨k, l, hk, hl, ?_⟩
  have hjoin : ∀ e : ℝ → G, Continuous e → e 0 = 1 → (∀ t, e t ∈ N) → ∀ t,
      e t ∈ Subgroup.closure (D.exp '' n) := by
    intro e he he0 heN t
    refine I.joined _ (JoinedIn.ofLine (f := fun r => e (r * t))
      (he.comp (continuous_id.mul continuous_const)).continuousOn (by simp [he0]) (by simp) ?_)
    rintro _ ⟨r, -, rfl⟩
    exact heN _
  let γ : ℝ → N := fun t => ⟨c₁ t, hc₁N t⟩
  have hγ : Continuous γ := hc₁.subtype_mk _
  let y : N := ⁅c ^ l, d⁆
  have hyc : (y : G) = c₂ 1 := hc₂1.symm
  have hγ0 : γ 0 = 1 := Subtype.ext hc₁0
  have hγ1 : γ 1 = ⁅a ^ k, b⁆ := Subtype.ext hc₁1
  refine JoinedIn.ofLine (f := fun t => ⁅q (γ t), q y⁆) ?_ ?_ ?_ ?_
  · have h1 : Continuous fun t => q (γ t) := QuotientGroup.continuous_mk.comp hγ
    have h2 : Continuous fun t => q (γ t) * q y * (q (γ t))⁻¹ * (q y)⁻¹ :=
      ((h1.mul continuous_const).mul h1.inv).mul continuous_const
    exact h2.continuousOn
  · change ⁅q (γ 0), q y⁆ = 1
    rw [hγ0, map_one, commutatorElement_one_left]
  · change ⁅q (γ 1), q y⁆ = q _
    rw [hγ1, ← map_commutatorElement]
  · rintro _ ⟨t, -, rfl⟩ s hs
    have hcs : ∀ x : N, (x * s)⁻¹ * (s * x) ∈ J.subgroupOf N →
        q x ∈ Subgroup.centralizer {q s} := by
      intro x hx
      rw [Subgroup.mem_centralizer_singleton_iff, ← map_mul, ← map_mul]
      exact QuotientGroup.eq.mpr hx
    have hy1 : q y ∈ Subgroup.centralizer {q s} := by
      have h1 := hcs c (hTc s hs)
      have h2 := hcs d (hTd s hs)
      have h3 : q y = q c ^ l * q d * (q c ^ l)⁻¹ * (q d)⁻¹ := by
        rw [← map_pow, ← map_mul, ← map_inv, ← map_mul, ← map_inv, ← map_mul]
        rfl
      rw [h3]
      exact mul_mem (mul_mem (mul_mem (pow_mem h1 l) h2) (inv_mem (pow_mem h1 l))) (inv_mem h2)
    let w : N := s * γ t * s⁻¹ * (γ t)⁻¹
    have hw : ∀ Y ∈ n, D.Ad (w : G) Y - Y ∈ h := hc₁T t s ⟨s, hs, rfl⟩
    have hle : Subgroup.closure (D.exp '' n) ≤
        ((Subgroup.centralizer {q w}).comap q).map N.subtype := by
      rw [Subgroup.closure_le]
      rintro _ ⟨Y, hY, rfl⟩
      refine ⟨⟨D.exp Y, I.exp_n Y hY⟩, ?_, rfl⟩
      change q _ ∈ Subgroup.centralizer {q w}
      rw [Subgroup.mem_centralizer_singleton_iff]
      have h1 := I.exp_add Y hY _ (hw Y hY)
      rw [add_sub_cancel, ← D.conj_exp] at h1
      have h2 : q ⟨D.exp Y, I.exp_n Y hY⟩ = q (w * ⟨D.exp Y, I.exp_n Y hY⟩ * w⁻¹) :=
        (hq _ _).mpr h1
      rw [map_mul, map_mul, map_inv] at h2
      exact (mul_inv_eq_iff_eq_mul.mp h2.symm).symm
    have hcomm : ∀ x : N, (x : G) ∈ Subgroup.closure (D.exp '' n) → q w * q x = q x * q w := by
      intro x hx
      obtain ⟨x', hx', hxx⟩ := hle hx
      have : x' = x := Subtype.ext hxx
      rw [this] at hx'
      exact (Subgroup.mem_centralizer_singleton_iff.mp hx').symm
    refine commute_commutator (q s) (q (γ t)) (q y) (q w)
      (Subgroup.mem_centralizer_singleton_iff.mp hy1).symm ?_
      (hcomm _ (hjoin c₁ hc₁ hc₁0 hc₁N t)) (hcomm _ (by rw [hyc]; exact hjoin c₂ hc₂ hc₂0 hc₂N 1))
    rw [← map_mul, ← map_inv, ← map_mul, ← map_mul]
    congr 1
    change s * γ t * s⁻¹ = s * γ t * s⁻¹ * (γ t)⁻¹ * γ t
    group

/-- The crux, with only standard Lie theory left as hypotheses. `J` is the isotropy group of the
action on the universal cover, `L` is the fundamental group inside `N(J)/J`. -/
theorem crux {D : ExpData G V} {J : Subgroup G} {h n : Submodule ℝ V}
    (I : IsotropyData D J h n)
    (hpow : ∀ a ∈ Subgroup.normalizer (J : Set G), HasPowerPath D (D.Ad a))
    [T2Space (Subgroup.normalizer (J : Set G) ⧸ J.subgroupOf (Subgroup.normalizer (J : Set G)))]
    [LocallyCompactSpace
      (Subgroup.normalizer (J : Set G) ⧸ J.subgroupOf (Subgroup.normalizer (J : Set G)))]
    (L : Subgroup
      (Subgroup.normalizer (J : Set G) ⧸ J.subgroupOf (Subgroup.normalizer (J : Set G))))
    [DiscreteTopology L] (K : Set _) (hK : IsCompact K)
    (hKL : ∀ x, ∃ k ∈ K, ∃ l ∈ L, x = k * l)
    (s u : Subgroup.normalizer (J : Set G) ⧸ J.subgroupOf (Subgroup.normalizer (J : Set G)))
    (hs : s ∈ L) (hu : u ∈ L) (hsu : u * s = s * u)
    (φ : (L ⊓ Subgroup.centralizer {s, u} : Subgroup _) →* FreeGroup ℕ)
    (hφ : Function.Surjective φ) : False := by
  refine false_of_commutator_paths L K hK hKL s u hs hu hsu φ hφ ?_
  rintro ⟨a, haL, ha⟩ ⟨b, hbL, hb⟩ ⟨c, hcL, hc⟩ ⟨d, hdL, hd⟩
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective s
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective d
  have key : ∀ x : Subgroup.normalizer (J : Set G),
      (QuotientGroup.mk x : _ ⧸ J.subgroupOf (Subgroup.normalizer (J : Set G))) ∈
        Subgroup.centralizer {QuotientGroup.mk s, QuotientGroup.mk u} →
      ∀ t ∈ ({s, u} : Set (Subgroup.normalizer (J : Set G))),
        (x * t)⁻¹ * (t * x) ∈ J.subgroupOf (Subgroup.normalizer (J : Set G)) := by
    intro x hx t ht
    rw [Subgroup.mem_centralizer_iff] at hx
    refine QuotientGroup.eq.mp ?_
    rcases ht with rfl | rfl
    · exact (hx _ (Or.inl rfl)).symm
    · exact (hx _ (Or.inr rfl)).symm
  obtain ⟨k, l, hk, hl, hj⟩ := joinedIn_nested_commutator I {s, u} a b c d
    (key a ha) (key b hb) (key c hc) (key d hd) (hpow a a.2) (hpow c c.2)
  refine ⟨k, l, hk, hl, hj.mono ?_⟩
  intro x hx
  change x ∈ Subgroup.centralizer _
  rw [Subgroup.mem_centralizer_iff]
  rintro y (rfl | rfl)
  · exact hx s (Or.inl rfl)
  · exact hx u (Or.inr rfl)

end Paths

/-! ### From the action to the crux -/

section Deck

variable {G X C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SigmaCompactSpace G]
  [TopologicalSpace X] [T2Space X] [BaireSpace X] [MulAction G X] [ContinuousSMul G X]
  [MulAction.IsPretransitive G X] [Group C] [MulAction C X] [SMulCommClass G C X]

/-- An element of `G` that agrees at `x` with something commuting with `G` normalizes the
stabilizer of `x`. -/
theorem mem_normalizer_stabilizer (x : X) (g : G) (c : C) (hg : g • x = c • x) :
    g ∈ Subgroup.normalizer (MulAction.stabilizer G x : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro j
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff]
  have h1 : g⁻¹ • x = c⁻¹ • x := by
    rw [inv_smul_eq_iff, smul_comm, hg, inv_smul_smul]
  rw [mul_smul, mul_smul, h1, smul_comm j, smul_comm g, inv_smul_eq_iff, ← hg]
  exact (smul_left_cancel_iff g).symm

/-- A closed subgroup has closed normalizer. -/
theorem isClosed_normalizer (J : Subgroup G) (hJ : IsClosed (J : Set G)) :
    IsClosed (Subgroup.normalizer (J : Set G) : Set G) := by
  have h1 : (Subgroup.normalizer (J : Set G) : Set G) =
      ⋂ j : J, ((fun g : G => g * j * g⁻¹) ⁻¹' J ∩ (fun g : G => g⁻¹ * j * g) ⁻¹' J) := by
    ext g
    rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff, mem_iInter]
    constructor
    · intro h j
      refine ⟨(h j).mp j.2, (h _).mpr ?_⟩
      have h2 : g * (g⁻¹ * (j : G) * g) * g⁻¹ = j := by group
      rw [h2]
      exact j.2
    · intro h j
      refine ⟨fun hj => (h ⟨j, hj⟩).1, fun hj => ?_⟩
      have h2 : g⁻¹ * (g * j * g⁻¹) * g ∈ J := (h ⟨_, hj⟩).2
      have h3 : g⁻¹ * (g * j * g⁻¹) * g = j := by group
      rwa [h3] at h2
  rw [h1]
  exact isClosed_iInter fun j => (hJ.preimage (by fun_prop)).inter (hJ.preimage (by fun_prop))

/-- A compact subset of `X` is covered by the orbit of a compact subset of `G`. -/
theorem exists_compact_lift (x : X) (A : Set X) (hA : IsCompact A) :
    ∃ K : Set G, IsCompact K ∧ ∀ y ∈ A, ∃ k ∈ K, k • x = y := by
  choose g hg using fun y : X => MulAction.exists_smul_eq G x y
  choose V hV hgV using fun y : X => exists_compact_mem_nhds (g y)
  obtain ⟨t, -, ht⟩ := hA.elim_nhds_subcover (fun y => (fun k : G => k • x) '' V y) (fun y _ => by
    have h1 := (isOpenMap_orbit (G := G) x).image_mem_nhds (hgV y)
    rwa [hg y] at h1)
  refine ⟨⋃ y ∈ t, V y, t.isCompact_biUnion fun y _ => hV y, fun y hy => ?_⟩
  obtain ⟨z, hz, k, hk, hky⟩ := mem_iUnion₂.mp (ht hy)
  exact ⟨k, mem_biUnion hz hk, hky⟩

/-- A group `C` commuting with a transitive action of `G`, free at `x`, with discrete orbit of `x`
and compact quotient, is a cocompact discrete subgroup of `N(J)/J`, for `J` the stabilizer. -/
theorem exists_deck_hom (x : X) (hfree : ∀ c : C, c • x = x → c = 1)
    (W : Set X) (hW : W ∈ 𝓝 x) (hWC : ∀ c : C, c • x ∈ W → c = 1)
    (A : Set X) (hA : IsCompact A) (hAC : ∀ y : X, ∃ c : C, ∃ z ∈ A, y = c • z) :
    ∃ E : C →* Subgroup.normalizer (MulAction.stabilizer G x : Set G) ⧸
        (MulAction.stabilizer G x).subgroupOf
          (Subgroup.normalizer (MulAction.stabilizer G x : Set G)),
      Function.Injective E ∧ DiscreteTopology E.range ∧
      ∃ K : Set _, IsCompact K ∧ ∀ z, ∃ k ∈ K, ∃ l ∈ E.range, z = k * l := by
  let J : Subgroup G := MulAction.stabilizer G x
  let N : Subgroup G := Subgroup.normalizer (J : Set G)
  let q : N →* N ⧸ J.subgroupOf N := QuotientGroup.mk' (J.subgroupOf N)
  have hq : ∀ a b : N, q a = q b ↔ (a : G) • x = (b : G) • x := by
    intro a b
    have h1 : q a = q b ↔ (a : G)⁻¹ * (b : G) ∈ J := QuotientGroup.eq
    rw [h1, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
    exact eq_comm
  choose g hg using fun c : C => MulAction.exists_smul_eq G x (c • x)
  have hgN : ∀ c, g c ∈ N := fun c => mem_normalizer_stabilizer x (g c) c (hg c)
  let E : C →* N ⧸ J.subgroupOf N := MonoidHom.mk' (fun c => q ⟨g c⁻¹, hgN c⁻¹⟩) (by
    intro a b
    rw [← map_mul, hq]
    change g (a * b)⁻¹ • x = (g a⁻¹ * g b⁻¹) • x
    rw [hg, mul_smul, hg, smul_comm, hg, smul_smul, mul_inv_rev])
  have hE : ∀ (c : C) (m : N), (m : G) • x = c⁻¹ • x → q m = E c := by
    intro c m hm
    refine (hq m ⟨g c⁻¹, hgN c⁻¹⟩).mpr ?_
    rw [hm]
    exact (hg c⁻¹).symm
  have hEinj : Function.Injective E := by
    rw [injective_iff_map_eq_one]
    intro c hc
    have h1 : q ⟨g c⁻¹, hgN c⁻¹⟩ = q 1 := by rw [map_one]; exact hc
    have h2 : g c⁻¹ • x = (1 : G) • x := (hq _ _).mp h1
    rw [hg, one_smul] at h2
    exact inv_eq_one.mp (hfree _ h2)
  have hJcl : IsClosed (J : Set G) := by
    have : (J : Set G) = (fun g : G => g • x) ⁻¹' {x} := by
      ext a
      exact MulAction.mem_stabilizer_iff
    rw [this]
    exact isClosed_singleton.preimage (by fun_prop)
  have hNcl : IsClosed (N : Set G) := isClosed_normalizer J hJcl
  refine ⟨E, hEinj, ?_, ?_⟩
  · let p : N ⧸ J.subgroupOf N → X := Quotient.lift (fun m : N => (m : G) • x) (by
      intro a b hab
      exact (hq a b).mp (Quotient.sound hab))
    have hp : Continuous p := Continuous.quotient_lift (by fun_prop) _
    apply discreteTopology_of_isOpen_singleton_one
    have h1 : ({1} : Set E.range) = (fun z : E.range => p z) ⁻¹' interior W := by
      ext ⟨z, c, rfl⟩
      constructor
      · intro hz
        have hz' : E c = 1 := congrArg Subtype.val hz
        change p (E c) ∈ interior W
        rw [hz']
        change ((1 : N) : G) • x ∈ interior W
        rw [Subgroup.coe_one, one_smul]
        exact mem_interior_iff_mem_nhds.mpr hW
      · intro hz
        have hz' : g c⁻¹ • x ∈ W := interior_subset hz
        rw [hg] at hz'
        have hc := inv_eq_one.mp (hWC _ hz')
        refine Subtype.ext ?_
        change E c = 1
        rw [hc, map_one]
    rw [h1]
    exact isOpen_interior.preimage (hp.comp continuous_subtype_val)
  · obtain ⟨K, hK, hKA⟩ := exists_compact_lift (G := G) x A hA
    refine ⟨q '' ((fun m : N => (m : G)) ⁻¹' K),
      (hNcl.isClosedEmbedding_subtypeVal.isCompact_preimage hK).image
        QuotientGroup.continuous_mk, fun z => ?_⟩
    obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨c, y, hy, hmy⟩ := hAC ((m : G) • x)
    obtain ⟨k, hk, rfl⟩ := hKA y hy
    have h1 : (m : G) • x = (k * g c) • x := by
      rw [hmy, mul_smul, hg]
      exact (smul_comm k c x).symm
    have hj : (k * g c)⁻¹ * (m : G) ∈ J := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, h1, inv_smul_smul]
    have hkN : k ∈ N := by
      have h2 : k = m * ((k * g c)⁻¹ * (m : G))⁻¹ * (g c)⁻¹ := by group
      rw [h2]
      exact N.mul_mem (N.mul_mem m.2 (N.inv_mem (Subgroup.le_normalizer hj))) (N.inv_mem (hgN c))
    refine ⟨q ⟨k, hkN⟩, ⟨⟨k, hkN⟩, hk, rfl⟩, E c⁻¹, ⟨c⁻¹, rfl⟩, ?_⟩
    rw [← hE c⁻¹ ⟨g c, hgN c⟩ (by rw [inv_inv]; exact hg c), ← map_mul]
    exact (hq m _).mpr h1

/-- The crux for an action. `G` acts transitively on `X`, commuting with a group `C` that acts
freely with discrete orbits and compact quotient, and some `s` in `C` has a centralizer mapping
onto a free group of infinite rank. This is impossible once `G` has the exponential map and the
stabilizer has the Lie algebra data. -/
theorem crux_action {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (x : X) (D : ExpData G V) (h n : Submodule ℝ V)
    (I : IsotropyData D (MulAction.stabilizer G x) h n)
    (hpow : ∀ a ∈ Subgroup.normalizer (MulAction.stabilizer G x : Set G), HasPowerPath D (D.Ad a))
    (hfree : ∀ c : C, c • x = x → c = 1)
    (W : Set X) (hW : W ∈ 𝓝 x) (hWC : ∀ c : C, c • x ∈ W → c = 1)
    (A : Set X) (hA : IsCompact A) (hAC : ∀ y : X, ∃ c : C, ∃ z ∈ A, y = c • z)
    (s : C) (φ : Subgroup.centralizer {s} →* FreeGroup ℕ) (hφ : Function.Surjective φ) :
    False := by
  obtain ⟨E, hE, hdisc, K, hK, hKL⟩ := exists_deck_hom (G := G) x hfree W hW hWC A hA hAC
  have hJcl : IsClosed (MulAction.stabilizer G x : Set G) := by
    have : (MulAction.stabilizer G x : Set G) = (fun g : G => g • x) ⁻¹' {x} := by
      ext a
      exact MulAction.mem_stabilizer_iff
    rw [this]
    exact isClosed_singleton.preimage (by fun_prop)
  have hNcl := isClosed_normalizer _ hJcl
  have : LocallyCompactSpace (Subgroup.normalizer (MulAction.stabilizer G x : Set G)) :=
    hNcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : IsClosed (((MulAction.stabilizer G x).subgroupOf
      (Subgroup.normalizer (MulAction.stabilizer G x : Set G))) :
      Set (Subgroup.normalizer (MulAction.stabilizer G x : Set G))) :=
    hJcl.preimage continuous_subtype_val
  let e : C ≃* E.range := MonoidHom.ofInjective hE
  have he : ∀ w : E.range, E (e.symm w) = w := fun w =>
    congrArg Subtype.val (e.apply_symm_apply w)
  let θ : (E.range ⊓ Subgroup.centralizer {E s, 1} : Subgroup _) →* Subgroup.centralizer {s} :=
    MonoidHom.codRestrict (e.symm.toMonoidHom.comp (Subgroup.inclusion inf_le_left)) _ (by
      rintro ⟨w, hw1, hw2⟩
      rw [Subgroup.mem_centralizer_singleton_iff]
      apply hE
      have h1 := Subgroup.mem_centralizer_iff.mp hw2 (E s) (Or.inl rfl)
      have h2 : E (e.symm ⟨w, hw1⟩) = w := he ⟨w, hw1⟩
      rw [map_mul, map_mul]
      change E (e.symm ⟨w, hw1⟩) * E s = E s * E (e.symm ⟨w, hw1⟩)
      rw [h2]
      exact h1.symm)
  refine crux I hpow E.range K hK hKL (E s) 1 ⟨s, rfl⟩ (one_mem _) (by simp) (φ.comp θ)
    (hφ.comp ?_)
  rintro ⟨c, hc⟩
  refine ⟨⟨E c, ⟨c, rfl⟩, ?_⟩, Subtype.ext ?_⟩
  · refine Subgroup.mem_centralizer_iff.mpr ?_
    rintro y (rfl | rfl)
    · rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_singleton_iff.mp hc]
    · simp
  · exact e.symm_apply_apply c

end Deck

/-! ### The free group of infinite rank inside the centralizer -/

/-- The integers acting on the free group on the integers by translating letters. -/
def shift : Multiplicative ℤ →* MulAut (FreeGroup ℤ) where
  toFun m := FreeGroup.freeGroupCongr (Equiv.addRight (Multiplicative.toAdd m))
  map_one' := by
    ext x
    induction x using FreeGroup.induction_on with
    | C1 => simp
    | of i => simp
    | inv_of i ih => simp
    | mul x y hx hy => rw [map_mul, hx, hy, map_mul]
  map_mul' a b := by
    ext x
    induction x using FreeGroup.induction_on with
    | C1 => simp
    | of i => simp [add_comm, add_left_comm]
    | inv_of i ih => simp [add_comm, add_left_comm]
    | mul x y hx hy => rw [map_mul, hx, hy, map_mul]

theorem shift_of (m : Multiplicative ℤ) (i : ℤ) :
    shift m (FreeGroup.of i) = FreeGroup.of (i + Multiplicative.toAdd m) := by
  simp [shift]

/-- The exponent sum of the letter `true` in the free group on two letters. -/
def xExp : FreeGroup Bool →* Multiplicative ℤ :=
  FreeGroup.lift fun b => if b then Multiplicative.ofAdd 1 else 1

/-- If `C` maps onto the free group on two letters and the centralizer of `s` is the kernel of the
exponent sum of one letter, then the centralizer of `s` maps onto a free group of infinite rank. -/
theorem exists_centralizer_surjection {C : Type*} [Group C] (ρ : C →* FreeGroup Bool)
    (hρ : Function.Surjective ρ) (s : C) (hs : ∀ c : C, c * s = s * c ↔ xExp (ρ c) = 1) :
    ∃ φ : Subgroup.centralizer {s} →* FreeGroup ℕ, Function.Surjective φ := by
  let r : FreeGroup Bool →* FreeGroup ℤ ⋊[shift] Multiplicative ℤ := FreeGroup.lift fun b =>
    if b then SemidirectProduct.inr (Multiplicative.ofAdd 1)
    else SemidirectProduct.inl (FreeGroup.of 0)
  have hr : ∀ g, (r g).right = xExp g := by
    have h1 : (SemidirectProduct.rightHom.comp r) = xExp := by
      ext b
      cases b <;> simp [r, xExp]
    exact fun g => DFunLike.congr_fun h1 g
  have hsurj : ∀ w : FreeGroup ℤ, ∃ g, r g = SemidirectProduct.inl w := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => exact ⟨1, by simp⟩
    | of i =>
      refine ⟨FreeGroup.of true ^ i * FreeGroup.of false * (FreeGroup.of true ^ i)⁻¹, ?_⟩
      have h1 : r (FreeGroup.of true ^ i) = SemidirectProduct.inr (Multiplicative.ofAdd i) := by
        rw [map_zpow]
        simp only [r, FreeGroup.lift_apply_of, if_true]
        rw [← map_zpow, ← ofAdd_zsmul]
        simp
      have h2 : r (FreeGroup.of false) = SemidirectProduct.inl (FreeGroup.of 0) := by simp [r]
      rw [map_mul, map_mul, map_inv, h1, h2, ← map_inv, ← SemidirectProduct.inl_aut, shift_of]
      simp
    | inv_of i ih =>
      obtain ⟨g, hg⟩ := ih
      exact ⟨g⁻¹, by rw [map_inv, hg, map_inv]⟩
    | mul x y hx hy =>
      obtain ⟨g, hg⟩ := hx
      obtain ⟨g', hg'⟩ := hy
      exact ⟨g * g', by rw [map_mul, hg, hg', map_mul]⟩
  have hker : ∀ c : Subgroup.centralizer {s}, (r (ρ c)).right = 1 := by
    intro c
    rw [hr]
    exact (hs c).mp (Subgroup.mem_centralizer_singleton_iff.mp c.2)
  let φ : Subgroup.centralizer {s} →* FreeGroup ℤ :=
    MonoidHom.mk' (fun c => (r (ρ c)).left) (by
      intro a b
      change (r (ρ (a * b))).left = _
      rw [map_mul, map_mul, SemidirectProduct.mul_left, hker a, map_one]
      rfl)
  have hφ : Function.Surjective φ := by
    intro w
    obtain ⟨g, hg⟩ := hsurj w
    obtain ⟨c, rfl⟩ := hρ g
    have hc : c ∈ Subgroup.centralizer {s} := by
      rw [Subgroup.mem_centralizer_singleton_iff, hs, ← hr, hg]
      rfl
    refine ⟨⟨c, hc⟩, ?_⟩
    change (r (ρ c)).left = w
    rw [hg]
    rfl
  let e : FreeGroup ℤ ≃* FreeGroup ℕ := FreeGroup.freeGroupCongr (Denumerable.eqv ℤ)
  exact ⟨e.toMonoidHom.comp φ, e.surjective.comp hφ⟩

/-! ### Linear algebra for the power path -/

section ExpFixed

open scoped Nat

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

theorem hasSum_exp_apply (T : W →L[ℂ] W) (w : W) :
    HasSum (fun m : ℕ => ((m !)⁻¹ : ℂ) • (T ^ m) w) (NormedSpace.exp T w) := by
  have : CompleteSpace W := FiniteDimensional.complete ℂ W
  have h1 := (ContinuousLinearMap.apply ℂ W w).hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T)
  simpa using h1

theorem exp_apply_eigenvector (T : W →L[ℂ] W) (w : W) (μ : ℂ) (h : T w = μ • w) :
    NormedSpace.exp T w = Complex.exp μ • w := by
  have hp : ∀ m : ℕ, (T ^ m) w = μ ^ m • w := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ContinuousLinearMap.mul_apply, h, map_smul, ih, smul_smul, pow_succ']
  have h1 := hasSum_exp_apply T w
  have h2 : HasSum (fun m : ℕ => ((m !)⁻¹ : ℂ) • μ ^ m) (Complex.exp μ) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) μ
  have h3 := h2.smul_const w
  refine h1.unique ?_
  convert h3 using 2 with m
  rw [hp, smul_assoc]

theorem exp_apply_of_sq (T : W →L[ℂ] W) (w : W) (h : T (T w) = 0) :
    NormedSpace.exp T w = w + T w := by
  have hp : ∀ m : ℕ, 2 ≤ m → (T ^ m) w = 0 := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [pow_add, ContinuousLinearMap.mul_apply, pow_two, ContinuousLinearMap.mul_apply, h, map_zero]
  refine (hasSum_exp_apply T w).unique ?_
  have h1 : HasSum (fun m : ℕ => ((m !)⁻¹ : ℂ) • (T ^ m) w)
      (∑ m ∈ Finset.range 2, ((m !)⁻¹ : ℂ) • (T ^ m) w) :=
    hasSum_sum_of_ne_finset_zero (by
      intro m hm
      rw [Finset.mem_range, not_lt] at hm
      rw [hp m hm, smul_zero])
  simpa [Finset.sum_range_succ] using h1

/-- If all eigenvalues of `T` have imaginary part smaller than `2π`, a fixed vector of `exp T` is
killed by `T`. Applied to the action of `X` on brackets this shows that `exp (tX)` is an
automorphism for all `t` as soon as `exp X` is. -/
theorem apply_eq_zero_of_exp_apply_eq (T : W →L[ℂ] W)
    (hT : ∀ (μ : ℂ) (w : W), w ≠ 0 → T w = μ • w → |μ.im| < 2 * Real.pi) (v : W)
    (hv : NormedSpace.exp T v = v) : T v = 0 := by
  let F : Submodule ℂ W := LinearMap.eqLocus (NormedSpace.exp T : W →L[ℂ] W).toLinearMap LinearMap.id
  have hF : ∀ w, w ∈ F ↔ NormedSpace.exp T w = w := fun w => Iff.rfl
  have hcomm : ∀ w, NormedSpace.exp T (T w) = T (NormedSpace.exp T w) := by
    intro w
    have h1 : Commute (NormedSpace.exp T) T := (Commute.refl T).exp_left
    exact congrArg (fun A : W →L[ℂ] W => A w) h1.eq
  have hinv : ∀ w ∈ F, T.toLinearMap w ∈ F := by
    intro w hw
    rw [hF] at hw ⊢
    change NormedSpace.exp T (T w) = T w
    rw [hcomm, hw]
  let f : Module.End ℂ F := T.toLinearMap.restrict hinv
  have hf : ∀ w : F, ((f w : F) : W) = T w := fun w => rfl
  have hsq : ∀ w : F, f (f w) = 0 → f w = 0 := by
    intro w hw
    have h1 : T (T w) = 0 := congrArg Subtype.val hw
    have h2 := exp_apply_of_sq T w h1
    rw [(hF w).mp w.2] at h2
    exact Subtype.ext (by rw [hf]; exact (left_eq_add.mp h2))
  have heig : ∀ μ : ℂ, μ ≠ 0 → f.maxGenEigenspace μ = ⊥ := by
    intro μ hμ
    by_contra hne
    have hev : f.HasEigenvalue μ := by
      by_contra hnot
      apply hne
      rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank]
      by_contra h2
      exact hnot (Module.End.hasEigenvalue_of_hasGenEigenvalue (k := Module.finrank ℂ F) h2)
    obtain ⟨w, hw⟩ := hev.exists_hasEigenvector
    have hw0 : (w : W) ≠ 0 := fun h => hw.2 (Subtype.ext h)
    have hw1 : T w = μ • (w : W) := congrArg Subtype.val hw.apply_eq_smul
    have h3 := exp_apply_eigenvector T w μ hw1
    rw [(hF w).mp w.2] at h3
    have h4 : Complex.exp μ = 1 := by
      have h5 : (Complex.exp μ - 1) • (w : W) = 0 := by rw [sub_smul, one_smul, ← h3, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h5).resolve_right hw0)
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h4
    have h6 := hT μ w hw0 hw1
    have h7 : μ.im = m * (2 * Real.pi) := by rw [hm]; simp
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [h7, abs_mul, abs_of_pos hpi] at h6
    have h8 : |(m : ℝ)| < 1 := by
      by_contra h9
      exact absurd h6 (not_lt.mpr (le_mul_of_one_le_left hpi.le (not_lt.mp h9)))
    have h9 : m = 0 := by
      rw [← Int.abs_lt_one_iff]
      exact_mod_cast h8
    exact hμ (by rw [hm, h9]; simp)
  have htop : f.maxGenEigenspace 0 = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top f]
    refine iSup_le fun μ => ?_
    by_cases hμ : μ = 0
    · rw [hμ]
    · rw [heig μ hμ]
      exact bot_le
  have hvF : v ∈ F := (hF v).mpr hv
  have hvtop : (⟨v, hvF⟩ : F) ∈ f.maxGenEigenspace 0 := htop ▸ Submodule.mem_top
  rw [Module.End.mem_maxGenEigenspace] at hvtop
  obtain ⟨k, hk⟩ := hvtop
  rw [zero_smul, sub_zero] at hk
  have hall : ∀ (k : ℕ) (w : F), (f ^ k) w = 0 → f w = 0 := by
    intro k
    induction k with
    | zero =>
      intro w hw
      have : w = 0 := by simpa using hw
      rw [this, map_zero]
    | succ k ih =>
      intro w hw
      rw [pow_succ, Module.End.mul_apply] at hw
      exact hsq w (ih _ hw)
  exact congrArg Subtype.val (hall k _ hk)

end ExpFixed

/-- A logarithm in a commutative Banach algebra. If the segment from `1` to `b` consists of units
then `b` is an exponential. For `b = A ^ k` in `ℝ[A]` with no eigenvalue on the negative axis this
gives the real logarithm that is a polynomial in `A`. -/
theorem exists_exp_eq_of_segment {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] (b : R) (hb : ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (1 + t • (b - 1))) :
    ∃ X : R, NormedSpace.exp X = b := by
  let v : ℝ → R := fun t => 1 + t • (b - 1)
  let c : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hc : ∀ t, c t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcc : ∀ t ∈ Icc (0 : ℝ) 1, c t = t := by
    intro t ht
    change max 0 (min 1 t) = t
    rw [min_eq_right ht.2, max_eq_right ht.1]
  let g : ℝ → R := fun t => (b - 1) * Ring.inverse (v (c t))
  have hg : Continuous g := by
    refine continuous_const.mul (continuous_iff_continuousAt.mpr fun t => ?_)
    obtain ⟨w, hw⟩ := hb _ (hc t)
    have h1 : ContinuousAt Ring.inverse (v (c t)) := by
      change ContinuousAt Ring.inverse (1 + c t • (b - 1))
      rw [← hw]
      exact NormedRing.inverse_continuousAt w
    have h2 : Continuous fun t => v (c t) := by fun_prop
    exact ContinuousAt.comp (f := fun t => v (c t)) h1 h2.continuousAt
  let X : ℝ → R := fun t => ∫ r in (0 : ℝ)..t, g r
  have hX : ∀ t, HasDerivAt X (g t) t := fun t => (hg.integral_hasStrictDerivAt 0 t).hasDerivAt
  let H : ℝ → R := fun t => NormedSpace.exp (-X t) * v t
  have hv : ∀ t, HasDerivAt v (b - 1) t := by
    intro t
    have h1 : HasDerivAt v ((1 : ℝ) • (b - 1)) t :=
      ((hasDerivAt_id t).smul_const (b - 1)).const_add (1 : R)
    rwa [one_smul] at h1
  have hH : ∀ t, HasDerivAt H (NormedSpace.exp (-X t) * (-g t) * v t
      + NormedSpace.exp (-X t) * (b - 1)) t := by
    intro t
    have h1 : HasDerivAt (fun t => NormedSpace.exp (-X t)) (NormedSpace.exp (-X t) * (-g t)) t := by
      have h2 : HasDerivAt (fun t => NormedSpace.exp (-X t))
          ((NormedSpace.exp (-X t) • (1 : R →L[ℝ] R)) (-g t)) t :=
        (hasFDerivAt_exp (𝕂 := ℝ) (x := -X t)).comp_hasDerivAt t (hX t).neg
      have h3 : (NormedSpace.exp (-X t) • (1 : R →L[ℝ] R)) (-g t)
          = NormedSpace.exp (-X t) * (-g t) := by simp
      rwa [h3] at h2
    exact h1.mul (hv t)
  have hzero : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt H 0 t := by
    intro t ht
    have h1 : g t * v t = b - 1 := by
      change (b - 1) * Ring.inverse (v (c t)) * v t = b - 1
      rw [hcc t ht, mul_assoc, Ring.inverse_mul_cancel _ (hb t ht), mul_one]
    have h2 : NormedSpace.exp (-X t) * (-g t) * v t + NormedSpace.exp (-X t) * (b - 1) = 0 := by
      rw [mul_assoc, neg_mul, h1]
      ring
    have h3 := hH t
    rwa [h2] at h3
  have hconst := constant_of_has_deriv_right_zero (f := H) (a := 0) (b := 1)
    (fun t _ => (hH t).continuousAt.continuousWithinAt)
    (fun t ht => (hzero t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  have h0 : H 0 = 1 := by simp [H, X, v]
  have h1 : NormedSpace.exp (-X 1) * b = 1 := by
    have h2 : H 1 = NormedSpace.exp (-X 1) * b := by simp [H, v]
    rw [← h2, hconst, h0]
  refine ⟨X 1, ?_⟩
  have h2 : NormedSpace.exp (X 1) * NormedSpace.exp (-X 1) = 1 := by
    have : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
    rw [← NormedSpace.exp_add, add_neg_cancel, NormedSpace.exp_zero]
  calc NormedSpace.exp (X 1) = NormedSpace.exp (X 1) * (NormedSpace.exp (-X 1) * b) := by
        rw [h1, mul_one]
    _ = b := by rw [← mul_assoc, h2, one_mul]

/-- Simultaneous recurrence: finitely many numbers on the unit circle have a common positive power
close to `1`. -/
theorem exists_pow_near_one {ι : Type*} [Fintype ι] (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (ε : ℝ) (hε : 0 < ε) : ∃ k : ℕ, 0 < k ∧ ∀ i, ‖z i ^ k - 1‖ < ε := by
  have hb : ∀ m : ℕ, (fun i => z i ^ m) ∈ Metric.closedBall (0 : ι → ℂ) 1 := by
    intro m
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [norm_pow, hz, one_pow]
  obtain ⟨a, -, ψ, hψ, hlim⟩ := (isCompact_closedBall (0 : ι → ℂ) 1).tendsto_subseq hb
  obtain ⟨m, hm⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq ε hε
  have h1 := hm (m + 1) (Nat.le_succ m)
  have hlt : ψ m < ψ (m + 1) := hψ (Nat.lt_succ_self m)
  refine ⟨ψ (m + 1) - ψ m, Nat.sub_pos_of_lt hlt, fun i => ?_⟩
  have h2 : dist (z i ^ ψ (m + 1)) (z i ^ ψ m) < ε := lt_of_le_of_lt
    (dist_le_pi_dist (fun i => z i ^ ψ (m + 1)) (fun i => z i ^ ψ m) i) h1
  have h3 : z i ^ ψ (m + 1) - z i ^ ψ m = z i ^ ψ m * (z i ^ (ψ (m + 1) - ψ m) - 1) := by
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hlt.le]
  rw [dist_eq_norm, h3, norm_mul, norm_pow, hz, one_pow, one_mul] at h2
  exact h2

/-- The form to use. `X` is the universal cover of `E`, `C` its fundamental group, `ρ` a surjection
of `C` onto the free group on two letters such that exactly the kernel of the exponent sum of one
letter commutes with `s`. -/
theorem crux_free_two {G X C V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SigmaCompactSpace G] [TopologicalSpace X] [T2Space X] [BaireSpace X]
    [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X] [Group C] [MulAction C X]
    [SMulCommClass G C X] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (x : X) (D : ExpData G V) (h n : Submodule ℝ V)
    (I : IsotropyData D (MulAction.stabilizer G x) h n)
    (hpow : ∀ a ∈ Subgroup.normalizer (MulAction.stabilizer G x : Set G), HasPowerPath D (D.Ad a))
    (hfree : ∀ c : C, c • x = x → c = 1)
    (W : Set X) (hW : W ∈ 𝓝 x) (hWC : ∀ c : C, c • x ∈ W → c = 1)
    (A : Set X) (hA : IsCompact A) (hAC : ∀ y : X, ∃ c : C, ∃ z ∈ A, y = c • z)
    (ρ : C →* FreeGroup Bool) (hρ : Function.Surjective ρ) (s : C)
    (hs : ∀ c : C, c * s = s * c ↔ xExp (ρ c) = 1) : False := by
  obtain ⟨φ, hφ⟩ := exists_centralizer_surjection ρ hρ s hs
  exact crux_action x D h n I hpow hfree W hW hWC A hA hAC s φ hφ

end OMA.S_mo_454339.Helper1

namespace OMA.S_mo_454339.H2

open Set Topology
open scoped Manifold ContDiff

noncomputable section

section Bundle

variable {S : Type} [Group S]

/-- The product `S × Circle × Circle`, carrying the twisted action of `L`. -/
def Pre (L : Subgroup S) (_f : L →* Multiplicative ℤ) : Type := S × Circle × Circle

variable (L : Subgroup S) (f : L →* Multiplicative ℤ)

/-- `g • (x, s, u) = (x g⁻¹, s, s ^ f g * u)`. -/
instance preAct : MulAction L (Pre L f) where
  smul g p := (p.1 * (g : S)⁻¹, p.2.1, p.2.1 ^ (Multiplicative.toAdd (f g)) * p.2.2)
  one_smul p := by
    show ((p.1 * ((1 : L) : S)⁻¹, p.2.1, p.2.1 ^ (Multiplicative.toAdd (f 1)) * p.2.2) :
      S × Circle × Circle) = p
    exact Prod.ext (by simp) (Prod.ext rfl (by simp))
  mul_smul g h p := by
    show ((p.1 * ((g * h : L) : S)⁻¹, p.2.1, p.2.1 ^ (Multiplicative.toAdd (f (g * h))) * p.2.2) :
      S × Circle × Circle) = (p.1 * (h : S)⁻¹ * (g : S)⁻¹, p.2.1,
        p.2.1 ^ (Multiplicative.toAdd (f g)) * (p.2.1 ^ (Multiplicative.toAdd (f h)) * p.2.2))
    simp [mul_assoc, zpow_add]

theorem pre_smul_def (g : L) (p : Pre L f) :
    g • p = ((p.1 * (g : S)⁻¹, p.2.1, p.2.1 ^ (Multiplicative.toAdd (f g)) * p.2.2) :
      S × Circle × Circle) := rfl

/-- The total space. -/
def Tot : Type := Quotient (MulAction.orbitRel L (Pre L f))

/-- The class `[x, s, u]`. -/
def mkT (p : S × Circle × Circle) : Tot L f := Quotient.mk (MulAction.orbitRel L (Pre L f)) p

theorem mkT_surjective : Function.Surjective (mkT L f) := Quotient.mk_surjective

theorem mkT_eq_iff (p q : S × Circle × Circle) :
    mkT L f p = mkT L f q ↔ ∃ g : L, p.1 = q.1 * (g : S)⁻¹ ∧ p.2.1 = q.2.1 ∧
      p.2.2 = q.2.1 ^ (Multiplicative.toAdd (f g)) * q.2.2 := by
  refine (Quotient.eq'' (s₁ := MulAction.orbitRel L (Pre L f))).trans ?_
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_, ?_, ?_⟩
    · exact (congrArg Prod.fst hg).symm
    · exact (congrArg (fun t : S × Circle × Circle => t.2.1) hg).symm
    · exact (congrArg (fun t : S × Circle × Circle => t.2.2) hg).symm
  · rintro ⟨g, h1, h2, h3⟩
    have h : p = (q.1 * (g : S)⁻¹, q.2.1, q.2.1 ^ (Multiplicative.toAdd (f g)) * q.2.2) :=
      Prod.ext h1 (Prod.ext h2 h3)
    exact ⟨g, h.symm⟩

/-- The projection `[x, s, u] ↦ ([x], s)`. -/
def proj : Tot L f → (S ⧸ L) × Circle :=
  Quotient.lift (fun p : Pre L f => ((QuotientGroup.mk p.1 : S ⧸ L), p.2.1)) (by
    rintro a b ⟨g, rfl⟩
    exact Prod.ext (QuotientGroup.mk_mul_of_mem b.1 (L.inv_mem g.2)) rfl)

theorem proj_mkT (p : S × Circle × Circle) :
    proj L f (mkT L f p) = ((QuotientGroup.mk p.1 : S ⧸ L), p.2.1) := rfl

instance totAct : MulAction Circle (Tot L f) where
  smul z := Quotient.map (fun p : Pre L f => ((p.1, p.2.1, z * p.2.2) : S × Circle × Circle)) (by
    rintro a b ⟨g, rfl⟩
    refine ⟨g, ?_⟩
    show ((b.1 * (g : S)⁻¹, b.2.1, b.2.1 ^ (Multiplicative.toAdd (f g)) * (z * b.2.2)) :
      S × Circle × Circle) = (b.1 * (g : S)⁻¹, b.2.1,
        z * (b.2.1 ^ (Multiplicative.toAdd (f g)) * b.2.2))
    rw [mul_left_comm])
  one_smul e := by
    obtain ⟨p, rfl⟩ := mkT_surjective L f e
    show mkT L f (p.1, p.2.1, 1 * p.2.2) = mkT L f p
    rw [one_mul]
  mul_smul z w e := by
    obtain ⟨p, rfl⟩ := mkT_surjective L f e
    show mkT L f (p.1, p.2.1, z * w * p.2.2) = mkT L f (p.1, p.2.1, z * (w * p.2.2))
    rw [mul_assoc]

theorem smul_mkT (z : Circle) (p : S × Circle × Circle) :
    z • mkT L f p = mkT L f (p.1, p.2.1, z * p.2.2) := rfl

variable [TopologicalSpace S]

instance : TopologicalSpace (Pre L f) := inferInstanceAs (TopologicalSpace (S × Circle × Circle))

instance [IsTopologicalGroup S] : ContinuousConstSMul L (Pre L f) where
  continuous_const_smul g := by
    show Continuous fun p : S × Circle × Circle =>
      ((p.1 * (g : S)⁻¹, p.2.1, p.2.1 ^ (Multiplicative.toAdd (f g)) * p.2.2) : S × Circle × Circle)
    exact (continuous_fst.mul continuous_const).prodMk (continuous_snd.fst.prodMk
      ((continuous_snd.fst.zpow _).mul continuous_snd.snd))

instance : TopologicalSpace (Tot L f) :=
  inferInstanceAs (TopologicalSpace (Quotient (MulAction.orbitRel L (Pre L f))))

theorem isOpenQuotientMap_mkT [IsTopologicalGroup S] : IsOpenQuotientMap (mkT L f) :=
  MulAction.isOpenQuotientMap_quotientMk (Γ := L) (T := Pre L f)

theorem continuous_proj [IsTopologicalGroup S] : Continuous (proj L f) := by
  rw [← (isOpenQuotientMap_mkT L f).continuous_comp_iff]
  exact (QuotientGroup.continuous_mk.comp continuous_fst).prodMk continuous_snd.fst

instance [IsTopologicalGroup S] : ContinuousSMul Circle (Tot L f) where
  continuous_smul := by
    rw [← (IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_mkT L f)).continuous_comp_iff]
    exact (isOpenQuotientMap_mkT L f).continuous.comp
      (continuous_snd.fst.prodMk (continuous_snd.snd.fst.prodMk
        (continuous_fst.mul continuous_snd.snd.snd)))

theorem exists_section [IsTopologicalGroup S] [DiscreteTopology L] (b : S ⧸ L) :
    ∃ V : Set (S ⧸ L), IsOpen V ∧ b ∈ V ∧ ∃ σ : V → S, IsOpenEmbedding σ ∧
      ∀ v : V, (QuotientGroup.mk (σ v) : S ⧸ L) = v := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective b
  have hL : IsDiscrete (L : Set S) := isDiscrete_iff_discreteTopology.mpr inferInstance
  obtain ⟨e, hx, he⟩ := (L.isQuotientCoveringMap hL).isCoveringMap.isLocalHomeomorph x
  refine ⟨e.target, e.open_target, ?_, fun v => e.symm v, e.symm.isOpenEmbedding_restrict,
    fun v => (congrFun he _).trans (e.right_inv v.2)⟩
  have := e.map_source hx
  rwa [← he] at this

/-- Reordering homeomorphism `(V × Circle) ≃ V × Circle` for a product set. -/
def prodUniv {X : Type} [TopologicalSpace X] (V : Set X) :
    (V ×ˢ (univ : Set Circle) : Set (X × Circle)) ≃ₜ V × Circle where
  toFun p := (⟨p.1.1, p.2.1⟩, p.1.2)
  invFun p := ⟨(p.1.1, p.2), p.1.2, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd
  continuous_invFun := (continuous_fst.subtype_val.prodMk continuous_snd).subtype_mk _

theorem isPrincipalCircleBundle_proj [IsTopologicalGroup S] [DiscreteTopology L] :
    IsPrincipalCircleBundle (proj L f) := by
  refine ⟨continuous_proj L f, inferInstance, ?_, ?_⟩
  · intro z e
    obtain ⟨p, rfl⟩ := mkT_surjective L f e
    rfl
  rintro ⟨b, s₀⟩
  obtain ⟨V, hV, hb, σ, hσ, hsec⟩ := exists_section L b
  have hq := isOpenQuotientMap_mkT L f
  refine ⟨V ×ˢ univ, hV.prod isOpen_univ, ⟨hb, trivial⟩, ?_⟩
  let j : (V ×ˢ (univ : Set Circle) : Set ((S ⧸ L) × Circle)) × Circle → S × Circle × Circle :=
    fun p => (σ (prodUniv V p.1).1, (prodUniv V p.1).2, p.2)
  have hjo : IsOpenMap j :=
    (Homeomorph.prodAssoc S Circle Circle).isOpenMap.comp
      (((hσ.isOpenMap.prodMap IsOpenMap.id).comp (prodUniv V).isOpenMap).prodMap IsOpenMap.id)
  have hjc : Continuous j :=
    (hσ.continuous.comp ((prodUniv V).continuous.fst.comp continuous_fst)).prodMk
      (((prodUniv V).continuous.snd.comp continuous_fst).prodMk continuous_snd)
  have hπ : ∀ p, proj L f (mkT L f (j p)) = p.1 := by
    intro p
    exact Prod.ext (hsec _) rfl
  let ψ : (V ×ˢ (univ : Set Circle) : Set ((S ⧸ L) × Circle)) × Circle →
      proj L f ⁻¹' (V ×ˢ univ) := fun p => ⟨mkT L f (j p), by
        rw [mem_preimage, hπ]; exact p.1.2⟩
  have hψc : Continuous ψ := (hq.continuous.comp hjc).subtype_mk _
  have hψo : IsOpenMap ψ := (hq.isOpenMap.comp hjo).subtype_mk _
  have hψi : Function.Injective ψ := by
    intro p q hpq
    have h1 : mkT L f (j p) = mkT L f (j q) := congrArg Subtype.val hpq
    have h2 : p.1 = q.1 := by
      apply Subtype.ext
      rw [← hπ p, ← hπ q, h1]
    obtain ⟨g, hg1, -, hg3⟩ := (mkT_eq_iff L f _ _).1 h1
    have h4 : (j p).1 = (j q).1 := by
      show σ (prodUniv V p.1).1 = σ (prodUniv V q.1).1
      rw [h2]
    rw [h4] at hg1
    have hg : g = 1 := by
      apply Subtype.ext
      simpa using hg1
    subst hg
    refine Prod.ext h2 ?_
    simpa [j] using hg3
  have hψs : Function.Surjective ψ := by
    rintro ⟨e, he⟩
    obtain ⟨⟨x, s, u⟩, rfl⟩ := mkT_surjective L f e
    have hx : (QuotientGroup.mk x : S ⧸ L) ∈ V := he.1
    have hg : (σ ⟨_, hx⟩)⁻¹ * x ∈ L := QuotientGroup.eq.1 (hsec ⟨_, hx⟩)
    refine ⟨(⟨(QuotientGroup.mk x, s), hx, trivial⟩,
      s ^ (Multiplicative.toAdd (f ⟨_, hg⟩)) * u), Subtype.ext ?_⟩
    refine (mkT_eq_iff L f _ _).2 ⟨⟨_, hg⟩, ?_, rfl, rfl⟩
    show σ ⟨_, hx⟩ = x * ((σ ⟨_, hx⟩)⁻¹ * x)⁻¹
    group
  let Ψ := (Equiv.ofBijective ψ ⟨hψi, hψs⟩).toHomeomorphOfContinuousOpen hψc hψo
  have hΨ : ∀ p, Ψ.symm (ψ p) = p := fun p => Ψ.symm_apply_apply p
  refine ⟨Ψ.symm, ?_, ?_⟩
  · intro e
    obtain ⟨p, rfl⟩ := hψs e
    rw [hΨ]
    exact (hπ p).symm
  · intro z e e' h
    obtain ⟨p, rfl⟩ := hψs e
    have : e' = ψ (p.1, z * p.2) := Subtype.ext h
    rw [this, hΨ, hΨ]

/-- The total space of a principal circle bundle over a Hausdorff base is Hausdorff. -/
theorem t2Space_of_bundle {B E : Type} [TopologicalSpace B] [T2Space B] [TopologicalSpace E]
    [MulAction Circle E] {π : E → B} (h : IsPrincipalCircleBundle π) : T2Space E := by
  obtain ⟨hc, -, -, ht⟩ := h
  refine ⟨fun x y hxy => ?_⟩
  by_cases hp : π x = π y
  · obtain ⟨U, hU, hx, φ, -, -⟩ := ht (π x)
    have : T2Space (π ⁻¹' U) := φ.symm.t2Space
    have hy : y ∈ π ⁻¹' U := by rw [mem_preimage, ← hp]; exact hx
    have hne : (⟨x, hx⟩ : π ⁻¹' U) ≠ ⟨y, hy⟩ := fun h => hxy (congrArg Subtype.val h)
    obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation hne
    have ho := (hU.preimage hc).isOpenMap_subtype_val
    exact ⟨_, _, ho u hu, ho v hv, ⟨_, hxu, rfl⟩, ⟨_, hyv, rfl⟩,
      (Set.disjoint_image_iff Subtype.val_injective).2 huv⟩
  · obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation hp
    exact ⟨_, _, hu.preimage hc, hv.preimage hc, hxu, hyv, huv.preimage π⟩

theorem t2Space_quotient [IsTopologicalGroup S] [T2Space S] [DiscreteTopology L] :
    T2Space (S ⧸ L) := by
  rw [t2Space_iff_of_isOpenQuotientMap (QuotientGroup.isOpenQuotientMap_mk (N := L))]
  have hL : IsClosed (L : Set S) := Subgroup.isClosed_of_discrete
  have : {q : S × S | (QuotientGroup.mk q.1 : S ⧸ L) = QuotientGroup.mk q.2} =
      (fun q : S × S => q.1⁻¹ * q.2) ⁻¹' (L : Set S) := by
    ext q
    exact QuotientGroup.eq
  rw [this]
  exact hL.preimage (continuous_fst.inv.mul continuous_snd)

theorem t2Space_tot [IsTopologicalGroup S] [T2Space S] [DiscreteTopology L] :
    T2Space (Tot L f) :=
  have := t2Space_quotient L
  t2Space_of_bundle (isPrincipalCircleBundle_proj L f)

theorem compactSpace_base [CompactSpace (S ⧸ L)] : CompactSpace ((S ⧸ L) × Circle) :=
  inferInstance

theorem connectedSpace_base [ConnectedSpace (S ⧸ L)] : ConnectedSpace ((S ⧸ L) × Circle) :=
  inferInstance

/-- `S × Circle × Circle → Tot L f` is a covering map with deck group `L`. -/
theorem isQuotientCoveringMap_mkT [IsTopologicalGroup S] [DiscreteTopology L] :
    IsQuotientCoveringMap (E := Pre L f) (mkT L f) L where
  __ := (isOpenQuotientMap_mkT L f).isQuotientMap
  continuous_const_smul := (inferInstance : ContinuousConstSMul L (Pre L f)).continuous_const_smul
  apply_eq_iff_mem_orbit := Quotient.eq'' (s₁ := MulAction.orbitRel L (Pre L f))
  disjoint e := by
    have hL : IsDiscrete (L : Set S) := isDiscrete_iff_discreteTopology.mpr inferInstance
    obtain ⟨U, hU, hd⟩ := (L.isQuotientCoveringMap hL).disjoint e.1
    refine ⟨(fun p : S × Circle × Circle => p.1) ⁻¹' U,
      continuous_fst.continuousAt.preimage_mem_nhds hU, ?_⟩
    rintro g ⟨_, ⟨p, hp, rfl⟩, hq⟩
    have h := hd ⟨MulOpposite.op (g : S)⁻¹, L.inv_mem g.2⟩ ⟨_, ⟨p.1, hp, rfl⟩, hq⟩
    have h2 : (g : S)⁻¹ = 1 := congrArg (fun t : L.op => MulOpposite.unop (t : Sᵐᵒᵖ)) h
    exact Subtype.ext (inv_eq_one.1 h2)

theorem isQuotientMap_proj [IsTopologicalGroup S] : IsQuotientMap (proj L f) :=
  IsQuotientMap.of_comp (isOpenQuotientMap_mkT L f).continuous (continuous_proj L f)
    ((QuotientGroup.isOpenQuotientMap_mk (N := L)).prodMap
      (⟨Prod.fst_surjective, continuous_fst, isOpenMap_fst⟩ :
        IsOpenQuotientMap (Prod.fst : Circle × Circle → Circle))).isQuotientMap

theorem connectedSpace_tot [IsTopologicalGroup S] [ConnectedSpace (S ⧸ L)] :
    ConnectedSpace (Tot L f) := by
  have hf : ∀ b, IsConnected (proj L f ⁻¹' {b}) := by
    rintro ⟨b, s⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective b
    have : proj L f ⁻¹' {((QuotientGroup.mk x : S ⧸ L), s)} =
        range (fun u : Circle => mkT L f (x, s, u)) := by
      ext e
      constructor
      · intro he
        obtain ⟨⟨y, t, u⟩, rfl⟩ := mkT_surjective L f e
        have h1 : (QuotientGroup.mk x : S ⧸ L) = QuotientGroup.mk y :=
          (congrArg Prod.fst he).symm
        have h2 : t = s := congrArg Prod.snd he
        subst h2
        refine ⟨t ^ (Multiplicative.toAdd (f ⟨x⁻¹ * y, QuotientGroup.eq.1 h1⟩)) * u, ?_⟩
        refine (mkT_eq_iff L f _ _).2 ⟨⟨x⁻¹ * y, QuotientGroup.eq.1 h1⟩, ?_, rfl, rfl⟩
        show x = y * (x⁻¹ * y)⁻¹
        group
      · rintro ⟨u, rfl⟩
        rfl
    rw [this]
    exact isConnected_range ((isOpenQuotientMap_mkT L f).continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  obtain ⟨x⟩ : Nonempty (Tot L f) := ⟨mkT L f (1, 1, 1)⟩
  rw [connectedSpace_iff_connectedComponent]
  refine ⟨x, ?_⟩
  rw [← (isQuotientMap_proj L f).preimage_connectedComponent hf,
    PreconnectedSpace.connectedComponent_eq_univ]
  rfl

theorem compactSpace_tot [IsTopologicalGroup S] [LocallyCompactSpace S] [CompactSpace (S ⧸ L)] :
    CompactSpace (Tot L f) := by
  have h : ∀ b : S ⧸ L, ∃ K : Set S, IsCompact K ∧ (QuotientGroup.mk '' K : Set (S ⧸ L)) ∈ 𝓝 b := by
    intro b
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective b
    obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
    exact ⟨K, hK, (QuotientGroup.isOpenQuotientMap_mk (N := L)).isOpenMap.image_mem_nhds hx⟩
  choose K hK hn using h
  obtain ⟨t, -, ht⟩ := (isCompact_univ (X := S ⧸ L)).elim_nhds_subcover _ (fun b _ => hn b)
  have hc : IsCompact (mkT L f '' ((⋃ b ∈ t, K b) ×ˢ univ)) :=
    ((t.isCompact_biUnion fun b _ => hK b).prod isCompact_univ).image
      (isOpenQuotientMap_mkT L f).continuous
  refine ⟨hc.of_isClosed_subset isClosed_univ ?_⟩
  intro e _
  obtain ⟨⟨x, s, u⟩, rfl⟩ := mkT_surjective L f e
  obtain ⟨b, hb, y, hy, hyx⟩ : ∃ b ∈ t, ∃ y ∈ K b, (QuotientGroup.mk y : S ⧸ L) =
      QuotientGroup.mk x := by
    have := ht (mem_univ (QuotientGroup.mk x))
    simp only [mem_iUnion, mem_image] at this
    obtain ⟨b, hb, y, hy, h⟩ := this
    exact ⟨b, hb, y, hy, h⟩
  refine ⟨(y, s, s ^ (Multiplicative.toAdd (f ⟨y⁻¹ * x, QuotientGroup.eq.1 hyx⟩)) * u),
    ⟨mem_biUnion hb hy, trivial⟩, ?_⟩
  refine (mkT_eq_iff L f _ _).2 ⟨⟨y⁻¹ * x, QuotientGroup.eq.1 hyx⟩, ?_, rfl, rfl⟩
  show y = x * (y⁻¹ * x)⁻¹
  group

end Bundle

section Transport

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

/-- Charts in `V` composed with a linear equivalence `V ≃ ℝⁿ`. -/
abbrev eChart (e : V ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (G : Type) [TopologicalSpace G]
    [ChartedSpace V G] : ChartedSpace (EuclideanSpace ℝ (Fin n)) G where
  atlas := (fun c : OpenPartialHomeomorph G V =>
    c.trans e.toHomeomorph.toOpenPartialHomeomorph) '' atlas V G
  chartAt x := (chartAt V x).trans e.toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source x := by simp
  chart_mem_atlas x := ⟨_, chart_mem_atlas V x, rfl⟩

theorem lieGroup_eChart (e : V ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (G : Type) [Group G]
    [TopologicalSpace G] [ChartedSpace V G] [LieGroup 𝓘(ℝ, V) ∞ G] :
    letI := eChart e G
    LieGroup (𝓡 n) ∞ G := by
  let := eChart e G
  have hM : IsManifold (𝓡 n) ∞ G := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    have h := (HasGroupoid.compatible (G := contDiffGroupoid ∞ 𝓘(ℝ, V)) hc hc')
    have h1 : ContDiffOn ℝ ∞ (c' ∘ c.symm) (c.symm.trans c').source := by
      have := (mem_groupoid_of_pregroupoid.1 h).1
      simpa [contDiffPregroupoid] using this
    have h2 : ContDiffOn ℝ ∞ (e ∘ (c' ∘ c.symm) ∘ e.symm)
        (e.symm ⁻¹' (c.symm.trans c').source) :=
      e.contDiff.comp_contDiffOn (h1.comp e.symm.contDiff.contDiffOn (fun _ hx => hx))
    refine h2.congr_mono ?_ ?_
    · intro x _
      rfl
    · intro x hx
      simpa using hx
  have h1 : ContMDiff 𝓘(ℝ, V) (𝓡 n) ∞ (id : G → G) := by
    intro x
    rw [contMDiffAt_iff_target]
    refine ⟨continuousAt_id, ?_⟩
    exact (e.contDiff.contMDiff.contMDiffAt (x := extChartAt 𝓘(ℝ, V) x x)).comp x
      (contMDiffAt_extChartAt (I := 𝓘(ℝ, V)) (n := ∞) (x := x))
  have h2 : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ (id : G → G) := by
    intro x
    rw [contMDiffAt_iff_target]
    refine ⟨continuousAt_id, ?_⟩
    have := (e.symm.contDiff.contMDiff.contMDiffAt (x := extChartAt (𝓡 n) x x)).comp x
      (contMDiffAt_extChartAt (I := 𝓡 n) (n := ∞) (x := x))
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    exact (e.symm_apply_apply _).symm
  exact
    { hM with
      contMDiff_mul := h1.comp ((contMDiff_mul 𝓘(ℝ, V) ∞).comp (h2.prodMap h2))
      contMDiff_inv := h1.comp ((contMDiff_inv 𝓘(ℝ, V) ∞).comp h2) }

/-- A Lie group modelled on any finite-dimensional real normed space may be used as the acting
group in `LieHomogeneous`. -/
theorem lieHomogeneous_of_normedSpace (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (G : Type) [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace V G] [LieGroup 𝓘(ℝ, V) ∞ G]
    (X : Type) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [MulAction.IsPretransitive G X] : LieHomogeneous X := by
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  exact ⟨Module.finrank ℝ V, G, inferInstance, inferInstance, inferInstance, inferInstance,
    eChart e G, lieGroup_eChart e G, inferInstance, inferInstance, inferInstance⟩

end Transport

section Base

/-- `S × Circle` acts on `(S ⧸ L) × Circle` factorwise. -/
abbrev baseAct {S : Type} [Group S] (L : Subgroup S) :
    MulAction (S × Circle) ((S ⧸ L) × Circle) where
  smul g p := (g.1 • p.1, g.2 * p.2)
  one_smul p := Prod.ext (one_smul S p.1) (one_mul p.2)
  mul_smul g h p := Prod.ext (mul_smul g.1 h.1 p.1) (mul_assoc g.2 h.2 p.2)

theorem lieHomogeneous_base (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {S : Type} [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
    [T2Space S] [SecondCountableTopology S] [ChartedSpace V S] [LieGroup 𝓘(ℝ, V) ∞ S]
    (L : Subgroup S) : LieHomogeneous ((S ⧸ L) × Circle) := by
  let := baseAct L
  have : ContinuousSMul (S × Circle) ((S ⧸ L) × Circle) :=
    ⟨(continuous_fst.fst.smul continuous_snd.fst).prodMk
      (continuous_fst.snd.mul continuous_snd.snd)⟩
  have : MulAction.IsPretransitive (S × Circle) ((S ⧸ L) × Circle) := by
    refine ⟨fun p q => ?_⟩
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq S p.1 q.1
    exact ⟨(g, q.2 * p.2⁻¹), Prod.ext hg (inv_mul_cancel_right q.2 p.2)⟩
  have : SecondCountableTopology Circle :=
    inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℂ) 1))
  let : ChartedSpace (V × EuclideanSpace ℝ (Fin 1)) (S × Circle) :=
    prodChartedSpace V S (EuclideanSpace ℝ (Fin 1)) Circle
  have : LieGroup 𝓘(ℝ, V × EuclideanSpace ℝ (Fin 1)) ∞ (S × Circle) := by
    rw [modelWithCornersSelf_prod]
    exact Prod.instLieGroup
  exact lieHomogeneous_of_normedSpace (V × EuclideanSpace ℝ (Fin 1)) (S × Circle) _

theorem secondCountableTopology_units (A : Type) [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] [CompleteSpace A] : SecondCountableTopology Aˣ :=
  have : ProperSpace A := FiniteDimensional.proper_real A
  (Units.isOpenEmbedding_val (R := A)).isEmbedding.secondCountableTopology

theorem t2Space_units (A : Type) [NormedRing A] [CompleteSpace A] : T2Space Aˣ :=
  (Units.isOpenEmbedding_val (R := A)).isEmbedding.t2Space

theorem lieHomogeneous_base_units (A : Type) [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] [CompleteSpace A] (L : Subgroup Aˣ) :
    LieHomogeneous ((Aˣ ⧸ L) × Circle) :=
  have := secondCountableTopology_units A
  have := t2Space_units A
  lieHomogeneous_base A L

end Base

section Assembly

/-- The claim fails as soon as one total space `Tot L f` is not homogeneous. -/
theorem refute_of_not_lieHomogeneous (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {S : Type} [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
    [T2Space S] [SecondCountableTopology S] [ChartedSpace V S] [LieGroup 𝓘(ℝ, V) ∞ S]
    (L : Subgroup S) [DiscreteTopology L] [CompactSpace (S ⧸ L)] [ConnectedSpace (S ⧸ L)]
    (f : L →* Multiplicative ℤ) (hE : ¬ LieHomogeneous (Tot L f)) :
    ¬ ∀ (B E : Type) [TopologicalSpace B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
      [TopologicalSpace E] [T2Space E] (π : E → B) [MulAction Circle E],
      IsPrincipalCircleBundle π → LieHomogeneous B → LieHomogeneous E := by
  intro h
  have := t2Space_quotient L
  have := t2Space_tot L f
  exact hE (h ((S ⧸ L) × Circle) (Tot L f) (proj L f) (isPrincipalCircleBundle_proj L f)
    (lieHomogeneous_base V L))

theorem refute_of_not_lieHomogeneous_units (A : Type) [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] [CompleteSpace A]
    (L : Subgroup Aˣ) [DiscreteTopology L] [CompactSpace (Aˣ ⧸ L)] [ConnectedSpace (Aˣ ⧸ L)]
    (f : L →* Multiplicative ℤ) (hE : ¬ LieHomogeneous (Tot L f)) :
    ¬ ∀ (B E : Type) [TopologicalSpace B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
      [TopologicalSpace E] [T2Space E] (π : E → B) [MulAction Circle E],
      IsPrincipalCircleBundle π → LieHomogeneous B → LieHomogeneous E :=
  have := secondCountableTopology_units A
  have := t2Space_units A
  refute_of_not_lieHomogeneous A L f hE

end Assembly

end

end OMA.S_mo_454339.H2

namespace OMA.S_mo_454339

open Set Topology

/-- The exponential map of a connected Lie group with Lie algebra `V`, with the first-order facts
that are used. -/
structure LieExp (G V : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  exp : V → G
  continuous_exp : Continuous exp
  exp_add_smul : ∀ (s t : ℝ) (Y : V), exp ((s + t) • Y) = exp (s • Y) * exp (t • Y)
  Ad : G →* (V ≃L[ℝ] V)
  conj_exp : ∀ g Y, g * exp Y * g⁻¹ = exp (Ad g Y)
  ad : V →L[ℝ] V →L[ℝ] V
  Ad_exp : ∀ Y, ((Ad (exp Y) : V ≃L[ℝ] V) : V →L[ℝ] V) = NormedSpace.exp (ad Y)
  injOn_exp : ∃ U ∈ 𝓝 (0 : V), InjOn exp U
  map_nhds : Filter.map exp (𝓝 0) = 𝓝 1
  mu : V × V → V
  mu_zero : mu 0 = 0
  mu_deriv : HasStrictFDerivAt mu
    (ContinuousLinearMap.fst ℝ V V + ContinuousLinearMap.snd ℝ V V) 0
  exp_mu : ∀ᶠ p : V × V in 𝓝 0, exp (mu p) = exp p.1 * exp p.2

end OMA.S_mo_454339

namespace OMA.S_mo_454339

open Set Topology

namespace H4

section local_group

variable {G V : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- One-parameter subgroup with derivative `Y` at `0` in the coordinate `L`. -/
def OPS (L : G → V) (γ : ℝ → G) (Y : V) : Prop :=
  (∀ s t, γ (s + t) = γ s * γ t) ∧ Continuous γ ∧ HasDerivAt (fun t => L (γ t)) Y 0

/-- A smooth coordinate `L` with local inverse `P` at the identity. -/
structure Loc (L : G → V) (P : V → G) : Prop where
  L1 : L 1 = 0
  P0 : P 0 = 1
  LP : ∀ᶠ x in 𝓝 (0 : V), L (P x) = x
  PL : ∀ᶠ g in 𝓝 (1 : G), P (L g) = g
  cL : ContinuousAt L 1
  cP : ∀ᶠ x in 𝓝 (0 : V), ContinuousAt P x
  sm : ContDiffAt ℝ 2 (fun p : V × V => L (P p.1 * P p.2)) 0
  sc : ∀ g, DifferentiableAt ℝ (fun x => L (g * P x * g⁻¹)) 0
  sj : ContDiffAt ℝ 2 (fun p : V × V => L (P p.1 * P p.2 * (P p.1)⁻¹)) 0
  ex : ∀ Y, ∃ γ, OPS L γ Y

variable {L : G → V} {P : V → G}

theorem OPS.zero {γ : ℝ → G} {Y : V} (h : OPS L γ Y) : γ 0 = 1 := by
  have := h.1 0 0
  simpa using this

theorem OPS.scale {γ : ℝ → G} {Y : V} (h : OPS L γ Y) (c : ℝ) :
    OPS L (fun t => γ (c * t)) (c • Y) := by
  refine ⟨fun s t => by simp only [mul_add, h.1], h.2.1.comp (by fun_prop), ?_⟩
  have h1 : HasDerivAt (fun t : ℝ => c * t) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
  have h2 : HasDerivAt (fun t => L (γ t)) Y (c * 0) := by simpa using h.2.2
  exact h2.scomp (0 : ℝ) h1

theorem OPS.pow {γ : ℝ → G} {Y : V} (h : OPS L γ Y) (n : ℕ) (t : ℝ) : γ (n * t) = γ t ^ n := by
  induction n with
  | zero => simp [h.zero]
  | succ k ih => rw [pow_succ, ← ih, ← h.1]; congr 1; push_cast; ring

theorem Loc.m_deriv (h : Loc L P) : HasStrictFDerivAt (fun p : V × V => L (P p.1 * P p.2))
    (ContinuousLinearMap.fst ℝ V V + ContinuousLinearMap.snd ℝ V V) 0 := by
  have hM := h.sm.hasStrictFDerivAt (by norm_num)
  set M := fderiv ℝ (fun p : V × V => L (P p.1 * P p.2)) 0
  have h1 : M.comp (ContinuousLinearMap.inl ℝ V V) = ContinuousLinearMap.id ℝ V := by
    have a : HasFDerivAt (fun x : V => L (P x * P 0)) (M.comp (ContinuousLinearMap.inl ℝ V V)) 0 :=
      HasFDerivAt.comp (g := fun p : V × V => L (P p.1 * P p.2)) (f := fun x : V => (x, (0 : V)))
        (0 : V) hM.hasFDerivAt (hasFDerivAt_prodMk_left (0 : V) (0 : V))
    refine a.unique ((hasFDerivAt_id (0 : V)).congr_of_eventuallyEq ?_)
    filter_upwards [h.LP] with x hx
    simp [h.P0, hx]
  have h2 : M.comp (ContinuousLinearMap.inr ℝ V V) = ContinuousLinearMap.id ℝ V := by
    have a : HasFDerivAt (fun x : V => L (P 0 * P x)) (M.comp (ContinuousLinearMap.inr ℝ V V)) 0 :=
      HasFDerivAt.comp (g := fun p : V × V => L (P p.1 * P p.2)) (f := fun x : V => ((0 : V), x))
        (0 : V) hM.hasFDerivAt (hasFDerivAt_prodMk_right (0 : V) (0 : V))
    refine a.unique ((hasFDerivAt_id (0 : V)).congr_of_eventuallyEq ?_)
    filter_upwards [h.LP] with x hx
    simp [h.P0, hx]
  have h3 : M = ContinuousLinearMap.fst ℝ V V + ContinuousLinearMap.snd ℝ V V := by
    ext x
    · simpa using (congrArg (fun T : V →L[ℝ] V => T x) h1)
    · simpa using (congrArg (fun T : V →L[ℝ] V => T x) h2)
  rw [← h3]
  exact hM

theorem Loc.ode (h : Loc L P) : ∃ F : V → V →L[ℝ] V, ContDiffAt ℝ 1 F 0 ∧
    F 0 = ContinuousLinearMap.id ℝ V ∧ ∀ᶠ g in 𝓝 (1 : G), ∀ γ Y t, OPS L γ Y → γ t = g →
      HasDerivAt (fun s => L (γ s)) (F (L g) Y) t := by
  refine ⟨fun x => (fderiv ℝ (fun p : V × V => L (P p.1 * P p.2)) (x, 0)).comp
    (ContinuousLinearMap.inr ℝ V V), ?_, ?_, ?_⟩
  · have h1 : ContDiffAt ℝ 1 (fderiv ℝ (fun p : V × V => L (P p.1 * P p.2))) ((0 : V), (0 : V)) :=
      h.sm.fderiv_right (by norm_num)
    have h2 : ContDiffAt ℝ 1 (fun x : V => fderiv ℝ (fun p : V × V => L (P p.1 * P p.2)) (x, 0)) 0 :=
      ContDiffAt.comp (0 : V) h1 (by fun_prop)
    exact h2.clm_comp contDiffAt_const
  · have := h.m_deriv.hasFDerivAt.fderiv
    rw [Prod.zero_eq_mk] at this
    simp only [this]
    ext x
    simp
  · have hd : ∀ᶠ p : V × V in 𝓝 0, DifferentiableAt ℝ (fun p : V × V => L (P p.1 * P p.2)) p := by
      filter_upwards [h.sm.eventually (by simp)] with p hp
      exact hp.differentiableAt (by norm_num)
    have hc : Filter.Tendsto (fun g : G => (L g, (0 : V))) (𝓝 1) (𝓝 (0 : V × V)) := by
      have : ContinuousAt (fun g : G => (L g, (0 : V))) 1 := h.cL.prodMk continuousAt_const
      rw [ContinuousAt, h.L1] at this; exact this
    filter_upwards [h.PL, hc.eventually hd] with g hg hdg γ Y t hγ hγt
    have h1 : HasDerivAt (fun s => L (γ (s - t))) Y t := by
      have := hγ.2.2
      rw [← sub_self t] at this
      exact this.comp_sub_const t t
    have h2 : HasDerivAt (fun s => (L g, L (γ (s - t)))) ((0 : V), Y) t :=
      (hasDerivAt_const t (L g)).prodMk h1
    have h3 : HasFDerivAt (fun p : V × V => L (P p.1 * P p.2))
        (fderiv ℝ (fun p : V × V => L (P p.1 * P p.2)) (L g, 0)) (L g, L (γ (t - t))) := by
      rw [sub_self, hγ.zero, h.L1]; exact hdg.hasFDerivAt
    have h4 := h3.comp_hasDerivAt t h2
    refine (h4.congr_of_eventuallyEq ?_)
    have h5 : Filter.Tendsto (fun s => γ (s - t)) (𝓝 t) (𝓝 1) := by
      have : Continuous (fun s => γ (s - t)) := hγ.2.1.comp (by fun_prop)
      simpa [hγ.zero] using this.tendsto t
    filter_upwards [h5.eventually h.PL] with s hs
    simp only [Function.comp, hs, hg]
    rw [← hγt, ← hγ.1]
    congr 2
    ring

theorem Loc.stay [T2Space G] [ProperSpace V] (h : Loc L P) (W : Set G) (hW : W ∈ 𝓝 (1 : G)) :
    ∃ δ > 0, ∀ γ Y, OPS L γ Y → ‖Y‖ < δ → ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ W := by
  obtain ⟨F, hF, hF0, hode⟩ := h.ode
  have hFb : ∀ᶠ g in 𝓝 (1 : G), ‖F (L g)‖ < 2 := by
    have : ContinuousAt (fun g => ‖F (L g)‖) 1 := by
      apply ContinuousAt.norm
      apply ContinuousAt.comp (g := F) _ h.cL
      rw [h.L1]; exact hF.continuousAt
    apply this.eventually_lt continuousAt_const
    rw [h.L1, hF0]
    exact lt_of_le_of_lt ContinuousLinearMap.norm_id_le (by norm_num)
  obtain ⟨Wo, hWo, hWoo, h1Wo⟩ := mem_nhds_iff.1 (Filter.inter_mem hW (hode.and (hFb.and h.PL)))
  have hP : ∀ᶠ x in 𝓝 (0 : V), ContinuousAt P x ∧ P x ∈ Wo := by
    refine h.cP.and (h.cP.self_of_nhds.eventually ?_)
    rw [h.P0]; exact hWoo.mem_nhds h1Wo
  obtain ⟨r, hr, hrb⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hP
  have hCc : IsClosed (P '' Metric.closedBall (0 : V) r) :=
    ((isCompact_closedBall (0 : V) r).image_of_continuousOn
      (fun x hx => (hrb hx).1.continuousWithinAt)).isClosed
  refine ⟨r / 2, by positivity, fun γ Y hγ hY t ht => ?_⟩
  by_contra hcon
  have hA : IsCompact (Icc (0 : ℝ) 1 ∩ γ ⁻¹' Woᶜ) :=
    isCompact_Icc.inter_right (hWoo.isClosed_compl.preimage hγ.2.1)
  obtain ⟨τ, ⟨hτ1, hτ2⟩, hτ3⟩ := hA.exists_isLeast ⟨t, ht, fun hh => hcon (hWo hh).1⟩
  have hτ0 : 0 < τ := by
    rcases hτ1.1.eq_or_lt with h0 | h0
    · exact absurd (by rw [← h0, hγ.zero]; exact h1Wo) hτ2
    · exact h0
  have hin : ∀ u ∈ Ico (0 : ℝ) τ, γ u ∈ Wo := by
    intro u hu
    by_contra hh
    exact absurd (hτ3 ⟨⟨hu.1, hu.2.le.trans hτ1.2⟩, hh⟩) (not_le.2 hu.2)
  have hC : ∀ u ∈ Ico (0 : ℝ) τ, γ u ∈ P '' Metric.closedBall (0 : V) r := by
    intro u hu
    refine ⟨L (γ u), ?_, (hWo (hin u hu)).2.2.2⟩
    have hb := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => L (γ s))
      (f' := fun s => F (L (γ s)) Y) (a := 0) (b := u) (C := r)
      (fun x hx => ((hWo (hin x ⟨hx.1, hx.2.trans_lt hu.2⟩)).2.1 γ Y x hγ rfl).hasDerivWithinAt)
      (fun x hx => by
        have h2 := (hWo (hin x ⟨hx.1, hx.2.trans hu.2⟩)).2.2.1
        calc ‖F (L (γ x)) Y‖ ≤ ‖F (L (γ x))‖ * ‖Y‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 2 * (r / 2) := by gcongr
          _ = r := by ring) u ⟨hu.1, le_rfl⟩
    rw [mem_closedBall_zero_iff]
    simp only [hγ.zero, h.L1, sub_zero] at hb
    exact hb.trans (mul_le_of_le_one_right hr.le (hu.2.le.trans hτ1.2))
  have hcl : closure (Ico (0 : ℝ) τ) ⊆ γ ⁻¹' (P '' Metric.closedBall (0 : V) r) :=
    closure_minimal hC (hCc.preimage hγ.2.1)
  rw [closure_Ico hτ0.ne] at hcl
  obtain ⟨x, hx, hxe⟩ := hcl ⟨hτ0.le, le_rfl⟩
  exact hτ2 (hxe ▸ (hrb hx).2)

theorem Loc.cmp [T2Space G] [ProperSpace V] (h : Loc L P) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ γ₁ γ₂ X Y, OPS L γ₁ X → OPS L γ₂ Y → ‖X‖ < δ → ‖Y‖ < δ →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖L (γ₁ t) - L (γ₂ t) - t • (X - Y)‖ ≤ ε * ‖X - Y‖ := by
  obtain ⟨F, hF, hF0, hode⟩ := h.ode
  obtain ⟨K, s, hs, hK⟩ := hF.exists_lipschitzOnWith
  set η := min (ε / 4) (1 / 2) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ ε / 4 := min_le_left _ _
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  have hLt : Filter.Tendsto L (𝓝 1) (𝓝 0) := by simpa [ContinuousAt, h.L1] using h.cL
  have hFb : ∀ᶠ x in 𝓝 (0 : V), ‖F x - ContinuousLinearMap.id ℝ V‖ < η := by
    have : ContinuousAt (fun x => ‖F x - ContinuousLinearMap.id ℝ V‖) 0 :=
      (hF.continuousAt.sub continuousAt_const).norm
    apply this.eventually_lt continuousAt_const
    simpa [hF0] using hη0
  obtain ⟨δ₀, hδ₀, hst⟩ := h.stay _ (hode.and ((hLt.eventually hFb).and (hLt.eventually hs)))
  refine ⟨min δ₀ (η / (K + 1)), by positivity, fun γ₁ γ₂ X Y h₁ h₂ hX hY => ?_⟩
  have H₁ := hst γ₁ X h₁ (hX.trans_le (min_le_left _ _))
  have H₂ := hst γ₂ Y h₂ (hY.trans_le (min_le_left _ _))
  have hKY : (K : ℝ) * ‖Y‖ ≤ η := by
    have h1 : ‖Y‖ ≤ η / (K + 1) := (hY.trans_le (min_le_right _ _)).le
    have h2 : (0 : ℝ) < K + 1 := by positivity
    rw [le_div_iff₀ h2] at h1
    nlinarith [norm_nonneg Y]
  have hc : ContinuousOn (fun t => ‖L (γ₁ t) - L (γ₂ t)‖) (Icc 0 1) := fun t ht =>
    (((H₁ t ht).1 γ₁ X t h₁ rfl).continuousAt.sub
      ((H₂ t ht).1 γ₂ Y t h₂ rfl).continuousAt).norm.continuousWithinAt
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by simp⟩ hc
  set S := ‖L (γ₁ t₀) - L (γ₂ t₀)‖ with hS
  have hSn : 0 ≤ S := norm_nonneg _
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ‖L (γ₁ t) - L (γ₂ t) - t • (X - Y)‖ ≤ η * ‖X - Y‖ + η * S := by
    intro t ht
    have hb := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun t => L (γ₁ t) - L (γ₂ t) - t • (X - Y))
      (f' := fun t => F (L (γ₁ t)) X - F (L (γ₂ t)) Y - (1 : ℝ) • (X - Y)) (a := 0) (b := 1)
      (C := η * ‖X - Y‖ + η * S)
      (fun x hx => ((((H₁ x hx).1 γ₁ X x h₁ rfl).sub ((H₂ x hx).1 γ₂ Y x h₂ rfl)).sub
        ((hasDerivAt_id x).smul_const (X - Y))).hasDerivWithinAt)
      (fun x hx => by
        have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
        have e : F (L (γ₁ x)) X - F (L (γ₂ x)) Y - (1 : ℝ) • (X - Y) =
            (F (L (γ₁ x)) - ContinuousLinearMap.id ℝ V) (X - Y) +
              (F (L (γ₁ x)) - F (L (γ₂ x))) Y := by
          simp only [one_smul, sub_apply, map_sub,
            ContinuousLinearMap.id_apply]
          abel
        rw [e]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          have := (H₁ x hx').2.1.le
          gcongr
        · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          have a1 := hK.norm_sub_le (H₁ x hx').2.2 (H₂ x hx').2.2
          have a2 : ‖L (γ₁ x) - L (γ₂ x)‖ ≤ S := hmax hx'
          calc _ ≤ (K * S) * ‖Y‖ := by
                gcongr
                exact a1.trans (by gcongr)
            _ = (K * ‖Y‖) * S := by ring
            _ ≤ η * S := by gcongr) t ht
    simp only [h₁.zero, h₂.zero, h.L1, sub_zero, zero_smul] at hb
    exact hb.trans (mul_le_of_le_one_right (by positivity) ht.2)
  have hS3 : S ≤ 3 * ‖X - Y‖ := by
    have h1 := key t₀ ht₀
    have h2 : S ≤ ‖L (γ₁ t₀) - L (γ₂ t₀) - t₀ • (X - Y)‖ + ‖t₀ • (X - Y)‖ := by
      simpa using norm_add_le (L (γ₁ t₀) - L (γ₂ t₀) - t₀ • (X - Y)) (t₀ • (X - Y))
    have h3 : ‖t₀ • (X - Y)‖ ≤ ‖X - Y‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht₀.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht₀.2
    nlinarith [norm_nonneg (X - Y)]
  intro t ht
  refine (key t ht).trans ?_
  nlinarith [norm_nonneg (X - Y)]

theorem exists_div_small (c δ : ℝ) (hδ : 0 < δ) : ∃ N : ℕ, 0 < N ∧ c / N < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (c / δ) 0)
  have hN0 : (0 : ℝ) < N := (le_max_right _ _).trans_lt hN
  refine ⟨N, by exact_mod_cast hN0, ?_⟩
  rw [div_lt_iff₀ hN0, mul_comm, ← div_lt_iff₀ hδ]
  exact (le_max_left _ _).trans_lt hN

theorem Loc.uniq [T2Space G] [ProperSpace V] (h : Loc L P) {γ₁ γ₂ : ℝ → G} {Y : V}
    (h₁ : OPS L γ₁ Y) (h₂ : OPS L γ₂ Y) : γ₁ = γ₂ := by
  obtain ⟨δ₁, hδ₁, H1⟩ := h.cmp 1 one_pos
  obtain ⟨δ₂, hδ₂, H2⟩ := h.stay _ h.PL
  funext t
  obtain ⟨N, hN, hNt⟩ := exists_div_small (‖t • Y‖) (min δ₁ δ₂) (by positivity)
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hn : ‖(t / N) • Y‖ < min δ₁ δ₂ := by
    rw [div_eq_inv_mul, mul_smul, norm_smul, norm_inv, Real.norm_natCast, ← div_eq_inv_mul]
    exact hNt
  have k1 := h₁.scale (t / N)
  have k2 := h₂.scale (t / N)
  have e := H1 _ _ _ _ k1 k2 (hn.trans_le (min_le_left _ _)) (hn.trans_le (min_le_left _ _)) 1
    (by simp)
  simp only [sub_self, smul_zero, sub_zero, norm_zero, mul_zero, norm_le_zero_iff, mul_one] at e
  have e1 := H2 _ _ k1 (hn.trans_le (min_le_right _ _)) 1 (by simp)
  have e2 := H2 _ _ k2 (hn.trans_le (min_le_right _ _)) 1 (by simp)
  simp only [mul_one, mem_ofPred_eq] at e1 e2
  have e3 : γ₁ (t / N) = γ₂ (t / N) := by
    rw [← e1, ← e2, sub_eq_zero.1 e]
  have : t = N * (t / N) := by field_simp
  rw [this, h₁.pow, h₂.pow, e3]

/-- The exponential map. -/
noncomputable def Loc.exp (h : Loc L P) (Y : V) : G := (h.ex Y).choose 1

theorem Loc.exp_eq [T2Space G] [ProperSpace V] (h : Loc L P) {γ : ℝ → G} {Y : V}
    (hγ : OPS L γ Y) (t : ℝ) : h.exp (t • Y) = γ t := by
  have := h.uniq (h.ex (t • Y)).choose_spec (hγ.scale t)
  rw [Loc.exp, this]; simp only [mul_one]

theorem Loc.exp_ops [T2Space G] [ProperSpace V] (h : Loc L P) (Y : V) :
    OPS L (fun t => h.exp (t • Y)) Y := by
  obtain ⟨γ, hγ⟩ := h.ex Y
  have : (fun t : ℝ => h.exp (t • Y)) = γ := funext fun t => h.exp_eq hγ t
  rwa [this]

theorem Loc.exp_zero [T2Space G] [ProperSpace V] (h : Loc L P) : h.exp 0 = 1 := by
  simpa using (h.exp_ops 0).zero

theorem Loc.exp_deriv [T2Space G] [ProperSpace V] (h : Loc L P) :
    HasStrictFDerivAt (fun Y => L (h.exp Y)) (ContinuousLinearMap.id ℝ V) 0 := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := h.cmp ε hε
  have : Metric.ball (0 : V × V) δ ∈ 𝓝 ((0 : V), (0 : V)) := Metric.ball_mem_nhds _ hδ
  filter_upwards [this] with p hp
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hp
  simpa using H _ _ _ _ (h.exp_ops p.1) (h.exp_ops p.2) hp.1 hp.2 1 (by simp)

theorem Loc.P_exp [T2Space G] [ProperSpace V] (h : Loc L P) :
    ∀ᶠ Y in 𝓝 (0 : V), P (L (h.exp Y)) = h.exp Y := by
  obtain ⟨δ₂, hδ₂, H2⟩ := h.stay _ h.PL
  filter_upwards [Metric.ball_mem_nhds (0 : V) hδ₂] with Y hY
  simpa using H2 _ _ (h.exp_ops Y) (by simpa using hY) 1 (by simp)

theorem Loc.map_P (h : Loc L P) : Filter.map P (𝓝 0) = 𝓝 1 := by
  apply le_antisymm
  · have := h.cP.self_of_nhds
    rw [ContinuousAt, h.P0] at this; exact this
  · have h1 : Filter.map L (𝓝 1) ≤ 𝓝 0 := by
      have := h.cL
      rw [ContinuousAt, h.L1] at this; exact this
    calc 𝓝 1 = Filter.map (fun g => P (L g)) (𝓝 (1 : G)) := by
          rw [Filter.map_congr (m₂ := id) h.PL, Filter.map_id]
      _ = Filter.map P (Filter.map L (𝓝 1)) := by rw [Filter.map_map]; rfl
      _ ≤ _ := Filter.map_mono h1

theorem Loc.map_exp [T2Space G] [ProperSpace V] (h : Loc L P) :
    Filter.map h.exp (𝓝 0) = 𝓝 1 := by
  have h1 : Filter.map (fun Y => L (h.exp Y)) (𝓝 0) = 𝓝 0 := by
    have := HasStrictFDerivAt.map_nhds_eq_of_equiv (f' := ContinuousLinearEquiv.refl ℝ V)
      h.exp_deriv
    simpa [h.exp_zero, h.L1] using this
  calc Filter.map h.exp (𝓝 0) = Filter.map (fun Y => P (L (h.exp Y))) (𝓝 0) :=
        Filter.map_congr (h.P_exp.mono fun Y hY => hY.symm)
    _ = Filter.map P (Filter.map (fun Y => L (h.exp Y)) (𝓝 0)) := by rw [Filter.map_map]; rfl
    _ = 𝓝 1 := by rw [h1, h.map_P]

theorem Loc.injOn [T2Space G] [ProperSpace V] (h : Loc L P) :
    ∃ U ∈ 𝓝 (0 : V), InjOn h.exp U := by
  have hd : HasStrictFDerivAt (fun Y => L (h.exp Y))
    ((ContinuousLinearEquiv.refl ℝ V : V ≃L[ℝ] V) : V →L[ℝ] V) 0 := h.exp_deriv
  refine ⟨(hd.toOpenPartialHomeomorph _).source,
    (hd.toOpenPartialHomeomorph _).open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source, ?_⟩
  intro x hx y hy hxy
  exact (hd.toOpenPartialHomeomorph _).injOn hx hy (congrArg L hxy)

theorem Loc.exp_pow [T2Space G] [ProperSpace V] (h : Loc L P) (N : ℕ) (hN : 0 < N) (Y : V) :
    h.exp Y = h.exp ((N : ℝ)⁻¹ • Y) ^ N := by
  have := (h.exp_ops Y).pow N ((N : ℝ)⁻¹)
  have h0 : (N : ℝ) ≠ 0 := by positivity
  simpa [h0] using this

theorem Loc.continuous_exp [IsTopologicalGroup G] [T2Space G] [ProperSpace V] (h : Loc L P) :
    Continuous h.exp := by
  obtain ⟨K, s, hs, hK⟩ := h.exp_deriv.exists_lipschitzOnWith
  have hE0 : Filter.Tendsto (fun Y => L (h.exp Y)) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt, h.exp_zero, h.L1] using h.exp_deriv.hasFDerivAt.continuousAt
  have hnear : ∀ᶠ Y in 𝓝 (0 : V), ContinuousAt h.exp Y := by
    filter_upwards [eventually_mem_nhds_iff.2 hs, hE0.eventually h.cP,
      h.P_exp.eventually_nhds] with Y h1 h2 h3
    have h4 : ContinuousAt (fun Y => L (h.exp Y)) Y := hK.continuousOn.continuousAt h1
    have h5 : ContinuousAt (fun Y => P (L (h.exp Y))) Y :=
      ContinuousAt.comp (g := P) (f := fun Y => L (h.exp Y)) h2 h4
    exact h5.congr h3
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  rw [continuous_iff_continuousAt]
  intro Y
  obtain ⟨N, hN, hNt⟩ := exists_div_small ‖Y‖ δ hδ
  have h1 : ContinuousAt h.exp ((N : ℝ)⁻¹ • Y) := hb _ (by
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_natCast, ← div_eq_inv_mul]; exact hNt)
  have h2 : ContinuousAt (fun Y : V => h.exp ((N : ℝ)⁻¹ • Y) ^ N) Y :=
    (ContinuousAt.comp (g := h.exp) (f := fun Y : V => (N : ℝ)⁻¹ • Y) h1 (by fun_prop)).pow N
  exact h2.congr (Filter.Eventually.of_forall fun Z => (h.exp_pow N hN Z).symm)

theorem Loc.exists_mu [IsTopologicalGroup G] [T2Space G] [ProperSpace V] (h : Loc L P) :
    ∃ mu : V × V → V, mu 0 = 0 ∧ HasStrictFDerivAt mu
      (ContinuousLinearMap.fst ℝ V V + ContinuousLinearMap.snd ℝ V V) 0 ∧
      ∀ᶠ p : V × V in 𝓝 0, h.exp (mu p) = h.exp p.1 * h.exp p.2 := by
  have hd : HasStrictFDerivAt (fun Y => L (h.exp Y))
    ((ContinuousLinearEquiv.refl ℝ V : V ≃L[ℝ] V) : V →L[ℝ] V) 0 := h.exp_deriv
  have hE : L (h.exp 0) = 0 := by rw [h.exp_zero, h.L1]
  set lg := hd.localInverse with hlg
  have hl0 : lg 0 = 0 := by
    have := hd.localInverse_apply_image
    rwa [hE] at this
  have hl : HasStrictFDerivAt lg (ContinuousLinearMap.id ℝ V) 0 := by
    have := hd.to_localInverse
    rw [hE] at this
    exact this
  have hpr : HasStrictFDerivAt (fun p : V × V => (L (h.exp p.1), L (h.exp p.2)))
      (ContinuousLinearMap.id ℝ (V × V)) 0 := by
    have a1 : HasStrictFDerivAt (fun p : V × V => L (h.exp p.1))
        (ContinuousLinearMap.fst ℝ V V) 0 :=
      HasStrictFDerivAt.comp (g := fun Y => L (h.exp Y)) (g' := ContinuousLinearMap.id ℝ V)
        (0 : V × V) h.exp_deriv
        (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (0 : V × V)))
    have a2 : HasStrictFDerivAt (fun p : V × V => L (h.exp p.2))
        (ContinuousLinearMap.snd ℝ V V) 0 :=
      HasStrictFDerivAt.comp (g := fun Y => L (h.exp Y)) (g' := ContinuousLinearMap.id ℝ V)
        (0 : V × V) h.exp_deriv
        (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := (0 : V × V)))
    exact a1.prodMk a2
  have hm : HasStrictFDerivAt (fun p : V × V => L (P (L (h.exp p.1)) * P (L (h.exp p.2))))
      (ContinuousLinearMap.fst ℝ V V + ContinuousLinearMap.snd ℝ V V) 0 := by
    have := h.m_deriv
    refine HasStrictFDerivAt.comp (g := fun p : V × V => L (P p.1 * P p.2))
      (g' := ContinuousLinearMap.fst ℝ V V + ContinuousLinearMap.snd ℝ V V) (0 : V × V) ?_ hpr
    have e : (L (h.exp (0 : V × V).1), L (h.exp (0 : V × V).2)) = (0 : V × V) :=
      Prod.ext hE hE
    rw [e]
    exact this
  have hm0 : L (P (L (h.exp (0 : V × V).1)) * P (L (h.exp (0 : V × V).2))) = 0 := by
    simp [hE, h.P0, h.L1]
  refine ⟨fun p => lg (L (P (L (h.exp p.1)) * P (L (h.exp p.2)))), ?_, ?_, ?_⟩
  · simp only [hm0, hl0]
  · refine HasStrictFDerivAt.comp (g := lg) (g' := ContinuousLinearMap.id ℝ V) (0 : V × V) ?_ hm
    rw [hm0]; exact hl
  · have t1 : Filter.Tendsto (fun p : V × V => p.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
    have t2 : Filter.Tendsto (fun p : V × V => p.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
    have t3 : Filter.Tendsto (fun p : V × V => L (P (L (h.exp p.1)) * P (L (h.exp p.2))))
        (𝓝 0) (𝓝 0) := by
      have := hm.hasFDerivAt.continuousAt
      rwa [ContinuousAt, hm0] at this
    have t4 : Filter.Tendsto (fun p : V × V => lg (L (P (L (h.exp p.1)) * P (L (h.exp p.2)))))
        (𝓝 0) (𝓝 0) := by
      have := hl.hasFDerivAt.continuousAt
      rw [ContinuousAt, hl0] at this
      exact this.comp t3
    have t5 : Filter.Tendsto (fun p : V × V => h.exp p.1 * h.exp p.2) (𝓝 0) (𝓝 1) := by
      have : Continuous (fun p : V × V => h.exp p.1 * h.exp p.2) :=
        (h.continuous_exp.comp continuous_fst).mul (h.continuous_exp.comp continuous_snd)
      simpa [h.exp_zero] using this.tendsto 0
    have r1 := hd.eventually_right_inverse
    rw [hE] at r1
    filter_upwards [t1.eventually h.P_exp, t2.eventually h.P_exp, t4.eventually h.P_exp,
      t3.eventually r1, t5.eventually h.PL] with p p1 p2 p3 p4 p5
    rw [← p3]
    simp only [hlg] at p4 ⊢
    rw [p4, p1, p2, p5]

/-- The derivative of conjugation in the coordinate. -/
noncomputable def A (L : G → V) (P : V → G) (g : G) : V →L[ℝ] V :=
  fderiv ℝ (fun x => L (g * P x * g⁻¹)) 0

theorem Loc.A_one (h : Loc L P) : A L P 1 = 1 := by
  refine HasFDerivAt.fderiv ((hasFDerivAt_id (0 : V)).congr_of_eventuallyEq ?_)
  filter_upwards [h.LP] with x hx
  simp [hx]

theorem Loc.A_mul [IsTopologicalGroup G] (h : Loc L P) (a b : G) :
    A L P (a * b) = A L P a * A L P b := by
  have hb := (h.sc b).hasFDerivAt
  have h0 : L (b * P 0 * b⁻¹) = 0 := by simp [h.P0, h.L1]
  have ha : HasFDerivAt (fun x => L (a * P x * a⁻¹)) (A L P a) (L (b * P 0 * b⁻¹)) := by
    rw [h0]; exact (h.sc a).hasFDerivAt
  refine HasFDerivAt.fderiv ((ha.comp (0 : V) hb).congr_of_eventuallyEq ?_)
  have t : Filter.Tendsto (fun x => b * P x * b⁻¹) (𝓝 0) (𝓝 1) := by
    have : ContinuousAt (fun x => b * P x * b⁻¹) 0 :=
      (continuousAt_const.mul h.cP.self_of_nhds).mul continuousAt_const
    simpa [ContinuousAt, h.P0] using this
  filter_upwards [t.eventually h.PL] with x hx
  simp only [Function.comp, hx]
  congr 1
  group

/-- The adjoint representation. -/
noncomputable def Loc.Ad [IsTopologicalGroup G] (h : Loc L P) : G →* (V ≃L[ℝ] V) :=
  (ContinuousLinearEquiv.unitsEquiv ℝ V).toMonoidHom.comp
    (MonoidHom.toHomUnits { toFun := A L P, map_one' := h.A_one, map_mul' := h.A_mul })

theorem Loc.Ad_coe [IsTopologicalGroup G] (h : Loc L P) (g : G) :
    ((h.Ad g : V ≃L[ℝ] V) : V →L[ℝ] V) = A L P g := by
  ext x
  rfl

theorem Loc.conj [IsTopologicalGroup G] [T2Space G] [ProperSpace V] (h : Loc L P) (g : G) (Y : V) :
    g * h.exp Y * g⁻¹ = h.exp (A L P g Y) := by
  have hY := h.exp_ops Y
  have hc : OPS L (fun t : ℝ => g * h.exp (t • Y) * g⁻¹) (A L P g Y) := by
    refine ⟨fun s t => ?_, (continuous_const.mul hY.2.1).mul continuous_const, ?_⟩
    · have := hY.1 s t
      simp only at this ⊢
      rw [this]; group
    · have h1 : HasFDerivAt (fun x => L (g * P x * g⁻¹)) (A L P g) (L (h.exp ((0 : ℝ) • Y))) := by
        rw [zero_smul, h.exp_zero, h.L1]; exact (h.sc g).hasFDerivAt
      refine (h1.comp_hasDerivAt (0 : ℝ) hY.2.2).congr_of_eventuallyEq ?_
      have t : Filter.Tendsto (fun t : ℝ => h.exp (t • Y)) (𝓝 0) (𝓝 1) := by
        simpa [h.exp_zero] using hY.2.1.tendsto 0
      filter_upwards [t.eventually h.PL] with s hs
      simp only [Function.comp, hs]
  simpa using (h.exp_eq hc 1).symm

theorem Loc.exists_ad [IsTopologicalGroup G] [T2Space G] [ProperSpace V] (h : Loc L P) :
    ∃ ad : V →L[ℝ] V →L[ℝ] V, HasFDerivAt (fun Y => A L P (h.exp Y)) ad 0 := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ (fun p : V × V => L (P p.1 * P p.2 * (P p.1)⁻¹)))
      ((0 : V), (0 : V)) := h.sj.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 1
      (fun x : V => fderiv ℝ (fun p : V × V => L (P p.1 * P p.2 * (P p.1)⁻¹)) (x, 0)) 0 :=
    ContDiffAt.comp (0 : V) h1 (by fun_prop)
  have h3 : ContDiffAt ℝ 1 (fun x : V => (fderiv ℝ
      (fun p : V × V => L (P p.1 * P p.2 * (P p.1)⁻¹)) (x, 0)).comp
      (ContinuousLinearMap.inr ℝ V V)) 0 := h2.clm_comp contDiffAt_const
  have hd : ∀ᶠ p : V × V in 𝓝 0,
      DifferentiableAt ℝ (fun p : V × V => L (P p.1 * P p.2 * (P p.1)⁻¹)) p := by
    filter_upwards [h.sj.eventually (by simp)] with p hp
    exact hp.differentiableAt (by norm_num)
  have hc : Filter.Tendsto (fun x : V => (x, (0 : V))) (𝓝 0) (𝓝 (0 : V × V)) :=
    (by fun_prop : Continuous (fun x : V => (x, (0 : V)))).tendsto 0
  have h4 : DifferentiableAt ℝ (fun x : V => A L P (P x)) 0 := by
    refine (h3.differentiableAt (by norm_num)).congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually hd] with x hx
    refine HasFDerivAt.fderiv ?_
    exact HasFDerivAt.comp (g := fun p : V × V => L (P p.1 * P p.2 * (P p.1)⁻¹)) (0 : V)
      hx.hasFDerivAt (hasFDerivAt_prodMk_right x (0 : V))
  have hE : L (h.exp 0) = 0 := by rw [h.exp_zero, h.L1]
  have h5 : DifferentiableAt ℝ (fun Y : V => A L P (P (L (h.exp Y)))) 0 := by
    refine DifferentiableAt.comp (g := fun x : V => A L P (P x)) (0 : V) ?_
      h.exp_deriv.hasFDerivAt.differentiableAt
    rw [hE]; exact h4
  have h6 : DifferentiableAt ℝ (fun Y : V => A L P (h.exp Y)) 0 := by
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [h.P_exp] with Y hY
    rw [hY]
  exact ⟨_, h6.hasFDerivAt⟩

theorem hom_eq_exp [CompleteSpace V] (f : ℝ → V →L[ℝ] V) (a : V →L[ℝ] V) (h1 : f 0 = 1)
    (hf : ∀ s t, f (s + t) = f s * f t) (hd : HasDerivAt f a 0) (t : ℝ) :
    f t = NormedSpace.exp (t • a) := by
  have h2 : ∀ s, HasDerivAt f (f s * a) s := by
    intro s
    have h3 : HasDerivAt (fun u => f (u - s)) a s := by
      rw [← sub_self s] at hd
      exact hd.comp_sub_const s s
    have h4 := h3.const_mul (f s)
    refine h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
    simp only [← hf]
    congr 1
    ring
  have h5 : ∀ s, HasDerivAt (fun s : ℝ => NormedSpace.exp ((-s) • a))
      (-(a * NormedSpace.exp ((-s) • a))) s := by
    intro s
    have := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) a (-s)).scomp s (hasDerivAt_neg s)
    rw [neg_smul, one_smul] at this
    exact this
  have h6 : ∀ s, HasDerivAt (fun s : ℝ => f s * NormedSpace.exp ((-s) • a)) 0 s := by
    intro s
    have := (h2 s).mul (h5 s)
    rwa [mul_neg, mul_assoc, add_neg_cancel] at this
  have h7 := is_const_of_deriv_eq_zero (fun s => (h6 s).differentiableAt)
    (fun s => (h6 s).deriv) t 0
  simp only [neg_zero, zero_smul, NormedSpace.exp_zero, h1, mul_one] at h7
  have h8 : NormedSpace.exp ((-t) • a) * NormedSpace.exp (t • a) = 1 := by
    let _ : NormedAlgebra ℚ (V →L[ℝ] V) := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℝ] V)
    rw [← NormedSpace.exp_add_of_commute ((Commute.refl a).smul_left _ |>.smul_right _)]
    simp
  calc f t = f t * (NormedSpace.exp ((-t) • a) * NormedSpace.exp (t • a)) := by rw [h8, mul_one]
    _ = _ := by rw [← mul_assoc, h7, one_mul]

theorem Loc.lieExp [IsTopologicalGroup G] [T2Space G] [ProperSpace V] (h : Loc L P) :
    Nonempty (LieExp G V) := by
  obtain ⟨mu, mu0, mud, mue⟩ := h.exists_mu
  obtain ⟨ad, had⟩ := h.exists_ad
  refine ⟨{
    exp := h.exp
    continuous_exp := h.continuous_exp
    exp_add_smul := fun s t Y => (h.exp_ops Y).1 s t
    Ad := h.Ad
    conj_exp := fun g Y => h.conj g Y
    ad := ad
    Ad_exp := fun Y => ?_
    injOn_exp := h.injOn
    map_nhds := h.map_exp
    mu := mu
    mu_zero := mu0
    mu_deriv := mud
    exp_mu := mue }⟩
  rw [h.Ad_coe]
  have hd : HasDerivAt (fun t : ℝ => A L P (h.exp (t • Y))) (ad Y) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • Y) Y 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
    have h2 : HasFDerivAt (fun Y => A L P (h.exp Y)) ad ((0 : ℝ) • Y) := by
      rw [zero_smul]; exact had
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  have := hom_eq_exp _ _ (by simp [h.exp_zero, h.A_one])
    (fun s t => by rw [← h.A_mul]; congr 1; exact (h.exp_ops Y).1 s t) hd 1
  simpa using this

end local_group

section manifold

open scoped Manifold ContDiff

variable {n : ℕ} {G : Type} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] [LieGroup (𝓡 n) ∞ G]

omit [T2Space G] in
theorem mulInvariant_mul (Y : EuclideanSpace ℝ (Fin n)) (g x : G) :
    mulInvariantVectorField (I := 𝓡 n) (G := G) Y (g * x) =
      mfderiv (𝓡 n) (𝓡 n) (g * ·) x (mulInvariantVectorField (I := 𝓡 n) (G := G) Y x) := by
  have hd : ∀ a b : G, MDifferentiableAt (𝓡 n) (𝓡 n) (fun y : G => a * y) b := fun a b =>
    (contMDiff_mul_left (I := 𝓡 n) (n := ∞) (a := a)).contMDiffAt.mdifferentiableAt (by simp)
  have e : (fun y : G => g * x * y) = (fun y => g * y) ∘ (fun y => x * y) := by
    funext y; simp [mul_assoc]
  have h1 := mfderiv_comp (I := 𝓡 n) (I' := 𝓡 n) (I'' := 𝓡 n) (1 : G) (hd g (x * 1)) (hd x 1)
  rw [← e, mul_one] at h1
  simp only [mulInvariantVectorField]
  rw [h1]
  rfl

omit [T2Space G] in
theorem translate {Y : EuclideanSpace ℝ (Fin n)} {γ : ℝ → G} {s : Set ℝ}
    (h : IsMIntegralCurveOn (I := 𝓡 n) γ (mulInvariantVectorField (I := 𝓡 n) (G := G) Y) s)
    (g : G) : IsMIntegralCurveOn (I := 𝓡 n) (fun t => g * γ t)
      (mulInvariantVectorField (I := 𝓡 n) (G := G) Y) s := by
  intro t ht
  have hd : MDifferentiableAt (𝓡 n) (𝓡 n) (fun y : G => g * y) (γ t) :=
    (contMDiff_mul_left (I := 𝓡 n) (n := ∞) (a := g)).contMDiffAt.mdifferentiableAt (by simp)
  have h1 := hd.hasMFDerivAt.comp_hasMFDerivWithinAt t (h t ht)
  refine h1.congr_mfderiv ?_
  rw [mulInvariant_mul]
  exact ContinuousLinearMap.ext fun r =>
    (mfderiv (𝓡 n) (𝓡 n) (fun y : G => g * y) (γ t)).map_smul r _

theorem exists_ops (Y : EuclideanSpace ℝ (Fin n)) :
    ∃ γ : ℝ → G, OPS (fun g => extChartAt (𝓡 n) (1 : G) g - extChartAt (𝓡 n) (1 : G) 1) γ Y := by
  have i3 : LieGroup (𝓡 n) (minSmoothness ℝ 3) G := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have hv : ContMDiff (𝓡 n) (𝓡 n).tangent 1 (fun g : G =>
      (⟨g, mulInvariantVectorField (I := 𝓡 n) (G := G) Y g⟩ : TangentBundle (𝓡 n) G)) := by
    refine (contMDiff_mulInvariantVectorField (I := 𝓡 n) (G := G) Y).of_le ?_
    rw [minSmoothness_of_isRCLikeNormedField]
    exact one_le_two
  obtain ⟨γ₀, h0, h1⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (I := 𝓡 n)
    (0 : ℝ) (hv.contMDiffAt (x := (1 : G)))
  obtain ⟨ε, hε, h2⟩ := isMIntegralCurveAt_iff'.1 h1
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at h2
  obtain ⟨γ, hγ0, hγ⟩ := exists_isMIntegralCurve_of_isMIntegralCurveOn (I := 𝓡 n) hv hε
    (fun x => ⟨fun t => x * γ₀ t, by simp [h0], translate h2 x⟩) (1 : G)
  refine ⟨γ, fun s t => ?_, hγ.continuous, ?_⟩
  · have a1 := hγ.comp_add s
    have a2 : IsMIntegralCurve (I := 𝓡 n) (fun t => γ s * γ t)
        (mulInvariantVectorField (I := 𝓡 n) (G := G) Y) := by
      rw [isMIntegralCurve_iff_isMIntegralCurveOn]
      exact translate (hγ.isMIntegralCurveOn _) (γ s)
    have a3 := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := (0 : ℝ)) hv a1 a2
      (by simp [hγ0])
    have a4 := congrFun a3 t
    simp only [Function.comp] at a4
    rw [add_comm, a4]
  · have a1 := (hγ.isMIntegralCurveAt 0).eventually_hasDerivAt.self_of_nhds
    have a2 : ∀ g : G, g = 1 →
        (mulInvariantVectorField (I := 𝓡 n) (G := G) Y g : EuclideanSpace ℝ (Fin n)) = Y := by
      rintro g rfl
      have e : (fun y : G => 1 * y) = id := by funext y; simp
      simp only [mulInvariantVectorField]
      rw [e, mfderiv_id]
      rfl
    have a3 := a1.congr_deriv ((tangentCoordChange_self (I := 𝓡 n)
      (mem_extChartAt_source (I := 𝓡 n) (γ 0))).trans (a2 _ hγ0))
    rw [hγ0] at a3
    exact a3.sub_const _

theorem exists_loc : ∃ (L : G → EuclideanSpace ℝ (Fin n)) (P : EuclideanSpace ℝ (Fin n) → G),
    Loc L P := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 n) ∞
  set φ := extChartAt (𝓡 n) (1 : G) with hφ
  have ht : φ.target ∈ 𝓝 (φ 1) := extChartAt_target_mem_nhds (I := 𝓡 n) (1 : G)
  have hsh : Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin n) => x + φ 1) (𝓝 0) (𝓝 (φ 1)) := by
    have : Continuous (fun x : EuclideanSpace ℝ (Fin n) => x + φ 1) := by fun_prop
    simpa using this.tendsto 0
  have hP0 : φ.symm (0 + φ 1) = 1 := by
    rw [zero_add]; exact extChartAt_to_inv (I := 𝓡 n) (1 : G)
  have hPs : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (fun x => φ.symm (x + φ 1)) 0 := by
    have h1 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ φ.symm (0 + φ 1) := by
      rw [zero_add]
      exact (contMDiffOn_extChartAt_symm (I := 𝓡 n) (1 : G)).contMDiffAt ht
    have h2 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (fun x : EuclideanSpace ℝ (Fin n) => x + φ 1) 0 :=
      (contDiff_id.add contDiff_const).contMDiff.contMDiffAt
    exact h1.comp (0 : EuclideanSpace ℝ (Fin n)) h2
  have hLs : ∀ g : G, g = 1 → ContMDiffAt (𝓡 n) (𝓡 n) ∞ (fun g => φ g - φ 1) g := by
    rintro g rfl
    exact (contMDiffAt_extChartAt (I := 𝓡 n) (x := (1 : G))).sub contMDiffAt_const
  have hP1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => φ.symm (p.1 + φ 1)) 0 :=
    ContMDiffAt.comp (I' := 𝓡 n) (g := fun x => φ.symm (x + φ 1))
      (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) hPs
      contDiff_fst.contMDiff.contMDiffAt
  have hP2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => φ.symm (p.2 + φ 1)) 0 :=
    ContMDiffAt.comp (I' := 𝓡 n) (g := fun x => φ.symm (x + φ 1))
      (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) hPs
      contDiff_snd.contMDiff.contMDiffAt
  refine ⟨fun g => φ g - φ 1, fun x => φ.symm (x + φ 1), ?_⟩
  refine { L1 := sub_self _, P0 := hP0, LP := ?_, PL := ?_, cL := ?_, cP := ?_, sm := ?_,
           sc := ?_, sj := ?_, ex := exists_ops }
  · filter_upwards [hsh.eventually ht] with x hx
    rw [φ.right_inv hx, add_sub_cancel_right]
  · filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 n) (1 : G)] with g hg
    rw [sub_add_cancel, φ.left_inv hg]
  · exact (hLs 1 rfl).continuousAt
  · filter_upwards [hsh.eventually (eventually_mem_nhds_iff.2 ht)] with x hx
    exact ContinuousAt.comp (g := φ.symm) (f := fun x => x + φ 1)
      ((continuousOn_extChartAt_symm (I := 𝓡 n) (1 : G)).continuousAt hx) (by fun_prop)
  · have h1 := ContMDiffAt.comp (I' := 𝓡 n)
      (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (hLs (φ.symm (0 + φ 1) * φ.symm (0 + φ 1)) (by rw [hP0, mul_one])) (hP1.mul hP2)
    exact (contMDiffAt_iff_contDiffAt.1 h1).of_le ENat.LEInfty.out
  · intro g
    have h1 := ContMDiffAt.comp (I' := 𝓡 n) (0 : EuclideanSpace ℝ (Fin n))
      (hLs (g * φ.symm (0 + φ 1) * g⁻¹) (by rw [hP0, mul_one, mul_inv_cancel]))
      (((contMDiffAt_const (c := g)).mul hPs).mul (contMDiffAt_const (c := g⁻¹)))
    exact (contMDiffAt_iff_contDiffAt.1 h1).differentiableAt (by simp)
  · have h1 := ContMDiffAt.comp (I' := 𝓡 n)
      (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (hLs (φ.symm (0 + φ 1) * φ.symm (0 + φ 1) * (φ.symm (0 + φ 1))⁻¹)
        (by rw [hP0, mul_one, inv_one, mul_one]))
      ((hP1.mul hP2).mul hP1.inv)
    exact (contMDiffAt_iff_contDiffAt.1 h1).of_le ENat.LEInfty.out

end manifold

end H4

open scoped Manifold ContDiff in
theorem exists_lieExp {n : ℕ} {G : Type} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] [LieGroup (𝓡 n) ∞ G] :
    Nonempty (LieExp G (EuclideanSpace ℝ (Fin n))) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 n) ∞
  obtain ⟨L, P, h⟩ := H4.exists_loc (n := n) (G := G)
  exact h.lieExp

end OMA.S_mo_454339

/-! Helper 5: `ExpData`, `IsotropyData` and `HasPowerPath` from `LieExp`. -/


namespace OMA.S_mo_454339.H5

open Set Topology Filter
open OMA.S_mo_454339.Helper1

section Cartan

variable {G V : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem exp_zero (D : LieExp G V) : D.exp 0 = 1 := by
  have h := D.exp_add_smul 0 0 0
  rw [smul_zero, smul_zero] at h
  exact left_eq_mul.mp h

theorem exp_neg (D : LieExp G V) (Y : V) : D.exp (-Y) = (D.exp Y)⁻¹ := by
  have h := D.exp_add_smul (-1) 1 Y
  rw [neg_add_cancel, zero_smul, exp_zero, one_smul, neg_one_smul] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem exp_nsmul (D : LieExp G V) (n : ℕ) (Y : V) : D.exp ((n : ℝ) • Y) = D.exp Y ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_smul, exp_zero, pow_zero]
  | succ n ih => rw [Nat.cast_succ, D.exp_add_smul, ih, one_smul, pow_succ]

theorem exp_zsmul (D : LieExp G V) (n : ℤ) (Y : V) : D.exp ((n : ℝ) • Y) = D.exp Y ^ n := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [Int.cast_natCast, exp_nsmul, zpow_natCast]
  · rw [Int.cast_neg, Int.cast_natCast, neg_smul, exp_neg, exp_nsmul, zpow_neg, zpow_natCast]

theorem closure_range_exp [IsTopologicalGroup G] [PreconnectedSpace G] (D : LieExp G V) :
    Subgroup.closure (range D.exp) = ⊤ := by
  have h1 : (Subgroup.closure (range D.exp) : Set G) ∈ 𝓝 (1 : G) := by
    rw [← D.map_nhds]
    exact Filter.mem_map.mpr (Filter.univ_mem' fun Y => Subgroup.subset_closure ⟨Y, rfl⟩)
  have h2 : IsOpen (Subgroup.closure (range D.exp) : Set G) := Subgroup.isOpen_of_mem_nhds _ h1
  have h3 : IsClopen (Subgroup.closure (range D.exp) : Set G) :=
    ⟨Subgroup.isClosed_of_isOpen _ h2, h2⟩
  exact SetLike.coe_injective (h3.eq_univ ⟨1, Subgroup.one_mem _⟩)

/-- Part A. -/
def _root_.OMA.S_mo_454339.LieExp.toExpData [IsTopologicalGroup G] [PreconnectedSpace G]
    (D : LieExp G V) : ExpData G V where
  exp := D.exp
  Ad :=
    { toFun := fun g => (D.Ad g).toLinearEquiv
      map_one' := by rw [map_one]; rfl
      map_mul' := fun a b => by rw [map_mul]; rfl }
  continuous_exp := D.continuous_exp
  exp_neg := exp_neg D
  conj_exp := D.conj_exp
  generates := closure_range_exp D

/-- The direction lemma, with arbitrary scales `r`. -/
theorem direction (D : LieExp G V) {K : Subgroup G} (hK : IsClosed (K : Set G)) {ι : Type*}
    {l : Filter ι} [l.NeBot] {r : ι → ℝ} {Y : ι → V} {y : V} (hr : ∀ᶠ i in l, 0 < r i)
    (hr0 : Tendsto r l (𝓝 0)) (hy : Tendsto (fun i => (r i)⁻¹ • Y i) l (𝓝 y))
    (hY : ∀ᶠ i in l, D.exp (Y i) ∈ K) (t : ℝ) : D.exp (t • y) ∈ K := by
  have h1 : Tendsto (fun i => (⌊t / r i⌋ : ℝ) * r i) l (𝓝 t) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ hr0
    filter_upwards [hr] with i hi
    have h2 := Int.floor_le (t / r i)
    have h3 := Int.lt_floor_add_one (t / r i)
    have h4 : t / r i * r i = t := div_mul_cancel₀ t hi.ne'
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  have h2 : Tendsto (fun i => D.exp ((⌊t / r i⌋ : ℝ) • Y i)) l (𝓝 (D.exp (t • y))) := by
    refine (D.continuous_exp.tendsto _).comp ((h1.smul hy).congr' ?_)
    filter_upwards [hr] with i hi
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hi.ne', mul_one]
  refine hK.mem_of_tendsto h2 ?_
  filter_upwards [hY] with i hi
  rw [exp_zsmul]
  exact K.zpow_mem hi _

theorem tendsto_zero_of_scaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    {l : Filter ι} {r : ι → ℝ} {p : ι → E} {q : E} (hr : ∀ᶠ i in l, 0 < r i)
    (hr0 : Tendsto r l (𝓝 0)) (hp : Tendsto (fun i => (r i)⁻¹ • p i) l (𝓝 q)) :
    Tendsto p l (𝓝 0) := by
  have h1 := hr0.smul hp
  rw [zero_smul] at h1
  refine h1.congr' ?_
  filter_upwards [hr] with i hi
  rw [smul_smul, mul_inv_cancel₀ hi.ne', one_smul]

/-- `mu` to first order. -/
theorem mu_lim (D : LieExp G V) {ι : Type*} {l : Filter ι} {r : ι → ℝ} {p : ι → V × V} {q : V × V}
    (hr : ∀ᶠ i in l, 0 < r i) (hr0 : Tendsto r l (𝓝 0))
    (hp : Tendsto (fun i => (r i)⁻¹ • p i) l (𝓝 q)) :
    Tendsto (fun i => (r i)⁻¹ • D.mu (p i)) l (𝓝 (q.1 + q.2)) := by
  have h2 := (D.mu_deriv.hasFDerivAt.hasFDerivWithinAt (s := univ)).lim (l := l) (d := p)
    (tendsto_zero_of_scaled hr hr0 hp) (Eventually.of_forall fun _ => mem_univ _) hp
  simpa [D.mu_zero] using h2

/-- If `exp (X i) * exp (Y i) ∈ K` and `X i / r i → X`, `Y i / r i → Y` then `X + Y ∈ Lie K`. -/
theorem direction_mul (D : LieExp G V) {K : Subgroup G} (hK : IsClosed (K : Set G)) {ι : Type*}
    {l : Filter ι} [l.NeBot] {r : ι → ℝ} {p : ι → V × V} {q : V × V}
    (hr : ∀ᶠ i in l, 0 < r i) (hr0 : Tendsto r l (𝓝 0))
    (hp : Tendsto (fun i => (r i)⁻¹ • p i) l (𝓝 q))
    (hY : ∀ᶠ i in l, D.exp (p i).1 * D.exp (p i).2 ∈ K) (t : ℝ) :
    D.exp (t • (q.1 + q.2)) ∈ K := by
  refine direction D hK hr hr0 (mu_lim D hr hr0 hp) ?_ t
  filter_upwards [hY, (tendsto_zero_of_scaled hr hr0 hp).eventually D.exp_mu] with i h1 h2
  rwa [h2]

theorem scaled_line (q : V × V) :
    Tendsto (fun t : ℝ => t⁻¹ • t • q) (𝓝[>] 0) (𝓝 q) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul]

theorem direction_line (D : LieExp G V) {K : Subgroup G} (hK : IsClosed (K : Set G)) {X Y : V}
    (h : ∀ t : ℝ, D.exp (t • X) * D.exp (t • Y) ∈ K) (t : ℝ) : D.exp (t • (X + Y)) ∈ K :=
  direction_mul D hK (l := 𝓝[>] (0 : ℝ)) (r := id) (p := fun t => t • (X, Y)) (q := (X, Y))
    self_mem_nhdsWithin (tendsto_id.mono_left nhdsWithin_le_nhds) (scaled_line _)
    (Eventually.of_forall h) t

/-- The Lie algebra of a closed subgroup. -/
def lie (D : LieExp G V) (K : Subgroup G) (hK : IsClosed (K : Set G)) : Submodule ℝ V where
  carrier := {Y | ∀ t : ℝ, D.exp (t • Y) ∈ K}
  zero_mem' := fun t => by rw [smul_zero, exp_zero]; exact K.one_mem
  add_mem' := fun {X Y} hX hY => direction_line D hK fun t => K.mul_mem (hX t) (hY t)
  smul_mem' := fun c Y hY t => by rw [smul_smul]; exact hY _

theorem mem_lie {D : LieExp G V} {K : Subgroup G} {hK : IsClosed (K : Set G)} {Y : V} :
    Y ∈ lie D K hK ↔ ∀ t : ℝ, D.exp (t • Y) ∈ K := Iff.rfl

theorem exp_mem_of_mem_lie {D : LieExp G V} {K : Subgroup G} {hK : IsClosed (K : Set G)} {Y : V}
    (hY : Y ∈ lie D K hK) : D.exp Y ∈ K := by
  have h := mem_lie.mp hY 1
  rwa [one_smul] at h

variable [FiniteDimensional ℝ V]

/-- Elements of `K` in a complement of `Lie K` stay away from `0`. -/
theorem eventually_compl (D : LieExp G V) (K : Subgroup G) (hK : IsClosed (K : Set G))
    (W : Submodule ℝ V) (hW : Disjoint (lie D K hK) W) :
    ∀ᶠ Y in 𝓝 (0 : V), Y ∈ W → D.exp Y ∈ K → Y = 0 := by
  by_contra hcon
  have hfr : ∃ᶠ Y in 𝓝 (0 : V), Y ∈ {Y : V | Y ∈ W ∧ D.exp Y ∈ K ∧ Y ≠ 0} := by
    refine (not_eventually.mp hcon).mono fun Y hY => ?_
    simp only [Set.mem_ofPred_eq]
    tauto
  have hne : (𝓝 (0 : V) ⊓ 𝓟 {Y : V | Y ∈ W ∧ D.exp Y ∈ K ∧ Y ≠ 0}).NeBot :=
    frequently_mem_iff_neBot.mp hfr
  let F : Ultrafilter V := Ultrafilter.of (𝓝 (0 : V) ⊓ 𝓟 {Y : V | Y ∈ W ∧ D.exp Y ∈ K ∧ Y ≠ 0})
  have hF : (F : Filter V) ≤ 𝓝 (0 : V) ⊓ 𝓟 {Y : V | Y ∈ W ∧ D.exp Y ∈ K ∧ Y ≠ 0} :=
    Ultrafilter.of_le _
  have hF0 : (F : Filter V) ≤ 𝓝 0 := hF.trans inf_le_left
  have hFS : ∀ᶠ Y in (F : Filter V), Y ∈ W ∧ D.exp Y ∈ K ∧ Y ≠ 0 :=
    le_principal_iff.mp (hF.trans inf_le_right)
  obtain ⟨y, hy, hle⟩ := (isCompact_sphere (0 : V) 1).ultrafilter_le_nhds
    (F.map fun Y : V => ‖Y‖⁻¹ • Y) (by
      rw [le_principal_iff]
      change ∀ᶠ Y in (F : Filter V), ‖Y‖⁻¹ • Y ∈ Metric.sphere (0 : V) 1
      filter_upwards [hFS] with Y hY
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hY.2.2)])
  have hlim : Tendsto (fun Y : V => ‖Y‖⁻¹ • Y) (F : Filter V) (𝓝 y) := hle
  have hyK : y ∈ lie D K hK := direction D hK (r := fun Y : V => ‖Y‖) (Y := fun Y : V => Y)
    (hFS.mono fun Y hY => norm_pos_iff.mpr hY.2.2)
    (by simpa using (continuous_norm.tendsto (0 : V)).mono_left hF0) hlim
    (hFS.mono fun Y hY => hY.2.1)
  have hyW : y ∈ W := W.closed_of_finiteDimensional.mem_of_tendsto hlim
    (hFS.mono fun Y hY => W.smul_mem _ hY.1)
  have h0 : y = 0 := Submodule.disjoint_def.mp hW y hyK hyW
  rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hy
  exact zero_ne_one hy

/-- Cartan: near `1`, `K` is the exponential image of its Lie algebra. -/
theorem cartan (D : LieExp G V) (K : Subgroup G) (hK : IsClosed (K : Set G)) :
    ∀ᶠ g in 𝓝 (1 : G), g ∈ K → g ∈ D.exp '' (lie D K hK) := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (lie D K hK)
  let j : (lie D K hK) × W →L[ℝ] V × V := (lie D K hK).subtypeL.prodMap W.subtypeL
  have hder : HasStrictFDerivAt (fun p => D.mu (j p))
      ((ContinuousLinearMap.fst ℝ V V + ContinuousLinearMap.snd ℝ V V).comp j) 0 := by
    have h0 : HasStrictFDerivAt D.mu
        (ContinuousLinearMap.fst ℝ V V + ContinuousLinearMap.snd ℝ V V) (j 0) := by
      rw [map_zero]; exact D.mu_deriv
    exact h0.comp 0 j.hasStrictFDerivAt
  have hsurj : ((ContinuousLinearMap.fst ℝ V V + ContinuousLinearMap.snd ℝ V V).comp j).range
      = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro v
    have hv : v ∈ (lie D K hK) ⊔ W := hW.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hv
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩
  have hmap := hder.map_nhds_eq_of_surj hsurj
  rw [map_zero, D.mu_zero] at hmap
  have hj : Tendsto j (𝓝 0) (𝓝 0) := by
    have := j.continuous.tendsto 0
    rwa [map_zero] at this
  have hj2 : Tendsto (fun p => (j p).2) (𝓝 0) (𝓝 0) := by
    have := (continuous_snd.tendsto (0 : V × V)).comp hj
    exact this
  rw [← D.map_nhds, ← hmap, Filter.map_map, Filter.eventually_map]
  filter_upwards [hj.eventually D.exp_mu, hj2.eventually (eventually_compl D K hK W hW.disjoint)]
    with p h1 h2 h3
  have h4 : D.exp (D.mu (j p)) = D.exp (j p).1 * D.exp (j p).2 := h1
  have h5 : D.exp (D.mu (j p)) ∈ K := h3
  have h6 : D.exp (j p).1 ∈ K := exp_mem_of_mem_lie p.1.2
  rw [h4] at h5
  have h7 := h2 p.2.2 ((K.mul_mem_cancel_left h6).mp h5)
  refine ⟨(j p).1, p.1.2, ?_⟩
  change D.exp (j p).1 = D.exp (D.mu (j p))
  rw [h4, h7, exp_zero, mul_one]

omit [FiniteDimensional ℝ V] in
theorem closure_exp_lie_le (D : LieExp G V) (K : Subgroup G) (hK : IsClosed (K : Set G)) :
    Subgroup.closure (D.exp '' (lie D K hK)) ≤ K := by
  rw [Subgroup.closure_le]
  rintro _ ⟨Y, hY, rfl⟩
  exact exp_mem_of_mem_lie hY

theorem isClopen_closure_exp_lie [IsTopologicalGroup G] (D : LieExp G V) (K : Subgroup G)
    (hK : IsClosed (K : Set G)) :
    IsClopen (((Subgroup.closure (D.exp '' (lie D K hK))).subgroupOf K : Subgroup K) : Set K) := by
  have h1 : (((Subgroup.closure (D.exp '' (lie D K hK))).subgroupOf K : Subgroup K) : Set K) ∈
      𝓝 (1 : K) := by
    have h2 : Tendsto (Subtype.val : K → G) (𝓝 1) (𝓝 1) := continuous_subtype_val.tendsto (1 : K)
    filter_upwards [h2.eventually (cartan D K hK)] with g hg
    exact Subgroup.subset_closure (hg g.2)
  have h2 := Subgroup.isOpen_of_mem_nhds _ h1
  exact ⟨Subgroup.isClosed_of_isOpen _ h2, h2⟩

theorem mem_closure_exp_lie_of_joinedIn [IsTopologicalGroup G] (D : LieExp G V) (K : Subgroup G)
    (hK : IsClosed (K : Set G)) (g : G) (hg : JoinedIn (K : Set G) 1 g) :
    g ∈ Subgroup.closure (D.exp '' (lie D K hK)) := by
  have h1 : Joined (1 : K) ⟨g, hg.target_mem⟩ := hg.joined_subtype
  have h2 : (⟨g, hg.target_mem⟩ : K) ∈ connectedComponent (1 : K) :=
    pathComponent_subset_component _ h1
  exact (isClopen_closure_exp_lie D K hK).connectedComponent_subset (Subgroup.one_mem _) h2

theorem eq_closure_exp_lie [IsTopologicalGroup G] (D : LieExp G V) (K : Subgroup G)
    (hK : IsClosed (K : Set G)) (hc : IsConnected (K : Set G)) :
    K = Subgroup.closure (D.exp '' (lie D K hK)) := by
  refine le_antisymm (fun g hg => ?_) (closure_exp_lie_le D K hK)
  have : ConnectedSpace K := isConnected_iff_connectedSpace.mp hc
  have h1 := (isClopen_closure_exp_lie D K hK).eq_univ ⟨1, Subgroup.one_mem _⟩
  have h2 : (⟨g, hg⟩ : K) ∈ (((Subgroup.closure (D.exp '' (lie D K hK))).subgroupOf K :
      Subgroup K) : Set K) := h1 ▸ mem_univ _
  exact h2

end Cartan

section Isotropy

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem isClosed_normalizer (J : Subgroup G) (hJ : IsClosed (J : Set G)) :
    IsClosed ((Subgroup.normalizer (J : Set G) : Subgroup G) : Set G) := by
  have h1 : ((Subgroup.normalizer (J : Set G) : Subgroup G) : Set G) =
      ⋂ h : J, {g : G | g * h * g⁻¹ ∈ J} ∩ {g : G | g⁻¹ * h * g ∈ J} := by
    ext g
    rw [mem_iInter]
    constructor
    · intro hg h
      exact ⟨(Subgroup.mem_normalizer_iff.mp hg h).mp h.2,
        (Subgroup.mem_normalizer_iff''.mp hg h).mp h.2⟩
    · intro hg
      refine Subgroup.mem_normalizer_iff.mpr fun h => ⟨fun hh => (hg ⟨h, hh⟩).1, fun hh => ?_⟩
      have h2 := (hg ⟨_, hh⟩).2
      have h3 : g⁻¹ * (g * h * g⁻¹) * g = h := by group
      have h4 : g⁻¹ * (g * h * g⁻¹) * g ∈ J := h2
      rwa [h3] at h4
  rw [h1]
  refine isClosed_iInter fun h => IsClosed.inter ?_ ?_
  · exact hJ.preimage (by fun_prop : Continuous fun g : G => g * (h : G) * g⁻¹)
  · exact hJ.preimage (by fun_prop : Continuous fun g : G => g⁻¹ * (h : G) * g)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem mul_pow_mem {J : Subgroup G} {a b : G} (ha : a ∈ Subgroup.normalizer (J : Set G))
    (hb : b ∈ J) (m : ℕ) : (a ^ m)⁻¹ * (a * b) ^ m ∈ J := by
  induction m with
  | zero => simp [J.one_mem]
  | succ m ih =>
    have h1 := (Subgroup.mem_normalizer_iff''.mp ha _).mp ih
    have h2 : (a ^ (m + 1))⁻¹ * (a * b) ^ (m + 1) = a⁻¹ * ((a ^ m)⁻¹ * (a * b) ^ m) * a * b := by
      rw [pow_succ, pow_succ]; group
    rw [h2]
    exact J.mul_mem h1 hb

theorem exp_add_mem (D : LieExp G V) {J : Subgroup G} (hJ : IsClosed (J : Set G)) {Y Z : V}
    (hY : ∀ t : ℝ, D.exp (t • Y) ∈ Subgroup.normalizer (J : Set G))
    (hZ : ∀ t : ℝ, D.exp (t • Z) ∈ J) : (D.exp Y)⁻¹ * D.exp (Y + Z) ∈ J := by
  let r : ℕ → ℝ := fun m => ((m : ℝ) + 1)⁻¹
  have hr : ∀ m, 0 < r m := fun m => by positivity
  have hr0 : Tendsto r atTop (𝓝 0) := by
    simpa [r, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hp : Tendsto (fun m => (r m)⁻¹ • r m • (Y, Z)) atTop (𝓝 (Y, Z)) := by
    refine tendsto_const_nhds.congr fun m => ?_
    rw [smul_smul, inv_mul_cancel₀ (hr m).ne', one_smul]
  have h1 := mu_lim D (Eventually.of_forall hr) hr0 hp
  have h2 : Tendsto (fun m => (D.exp Y)⁻¹ * D.exp ((r m)⁻¹ • D.mu (r m • (Y, Z)))) atTop
      (𝓝 ((D.exp Y)⁻¹ * D.exp (Y + Z))) :=
    ((D.continuous_exp.tendsto _).comp h1).const_mul _
  refine hJ.mem_of_tendsto h2 ?_
  filter_upwards [(tendsto_zero_of_scaled (Eventually.of_forall hr) hr0 hp).eventually D.exp_mu]
    with m hm
  have h3 : (r m)⁻¹ = ((m + 1 : ℕ) : ℝ) := by simp [r]
  have h4 : D.exp Y = D.exp (r m • Y) ^ (m + 1) := by
    rw [← exp_nsmul, ← h3, smul_smul, inv_mul_cancel₀ (hr m).ne', one_smul]
  rw [h3, exp_nsmul, hm, h4]
  exact mul_pow_mem (hY _) (hZ _) _

/-- Part C. -/
theorem isotropyData [PreconnectedSpace G] [FiniteDimensional ℝ V] (D : LieExp G V)
    (J : Subgroup G) (hJ : IsClosed (J : Set G)) (hc : IsConnected (J : Set G)) :
    IsotropyData D.toExpData J (lie D J hJ)
      (lie D (Subgroup.normalizer (J : Set G)) (isClosed_normalizer J hJ)) where
  gen := eq_closure_exp_lie D J hJ hc
  ad_h := fun g hg Y hY t => by
    have h1 := (Subgroup.mem_normalizer_iff.mp hg _).mp (hY t)
    rw [D.conj_exp, map_smul] at h1
    exact h1
  ad_n := fun g hg Y hY t => by
    have h1 := Subgroup.mul_mem _ (Subgroup.mul_mem _ hg (hY t)) (Subgroup.inv_mem _ hg)
    rw [D.conj_exp, map_smul] at h1
    exact h1
  ad_J := fun g hg Y hY => by
    change D.Ad g Y - Y ∈ _
    rw [sub_eq_add_neg]
    refine direction_line D hJ fun t => ?_
    rw [smul_neg, exp_neg, ← map_smul, ← D.conj_exp]
    have h1 := (Subgroup.mem_normalizer_iff.mp (hY t) _).mp (J.inv_mem hg)
    have h2 : g * D.exp (t • Y) * g⁻¹ * (D.exp (t • Y))⁻¹ =
        g * (D.exp (t • Y) * g⁻¹ * (D.exp (t • Y))⁻¹) := by group
    rw [h2]
    exact J.mul_mem hg h1
  joined := fun g hg => mem_closure_exp_lie_of_joinedIn D _ (isClosed_normalizer J hJ) g hg
  exp_n := fun Y hY => exp_mem_of_mem_lie hY
  exp_add := fun Y hY Z hZ => exp_add_mem D hJ hY hZ

end Isotropy

section Characters

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]

theorem isUnit_of_char (b : R) (h : ∀ χ : R →ₐ[ℝ] ℂ, χ b ≠ 0) : IsUnit b := by
  by_contra hb
  obtain ⟨m, hm, hbm⟩ := exists_max_ideal_of_mem_nonunits hb
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  have h1 : FiniteDimensional ℝ (R ⧸ m) := inferInstance
  have h2 : Algebra.IsAlgebraic ℝ (R ⧸ m) := inferInstance
  let χ : R →ₐ[ℝ] ℂ := (IsAlgClosed.lift : (R ⧸ m) →ₐ[ℝ] ℂ).comp (Ideal.Quotient.mkₐ ℝ m)
  refine h χ ?_
  change (IsAlgClosed.lift : (R ⧸ m) →ₐ[ℝ] ℂ) (Ideal.Quotient.mk m b) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hbm, map_zero]

theorem algHom_exp {R' : Type*} [NormedRing R'] [NormedAlgebra ℝ R'] (f : R →ₐ[ℝ] R') (x : R) :
    f (NormedSpace.exp x) = NormedSpace.exp (f x) := by
  have : CompleteSpace R := FiniteDimensional.complete ℝ R
  let _ : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  let _ : NormedAlgebra ℚ R' := NormedAlgebra.restrictScalars ℚ ℝ R'
  exact NormedSpace.map_exp f (LinearMap.continuous_of_finiteDimensional f.toLinearMap) x

theorem char_exp (χ : R →ₐ[ℝ] ℂ) (x : R) : χ (NormedSpace.exp x) = Complex.exp (χ x) := by
  rw [algHom_exp, Complex.exp_eq_exp_ℂ]

omit [FiniteDimensional ℝ R] in
/-- The logarithm along a segment of units, as a path. -/
theorem exists_path_exp_eq [CompleteSpace R] (b : R)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (1 + t • (b - 1))) :
    ∃ X : ℝ → R, Continuous X ∧ X 0 = 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, NormedSpace.exp (X t) = 1 + t • (b - 1) := by
  let v : ℝ → R := fun t => 1 + t • (b - 1)
  let c : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hc : ∀ t, c t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcc : ∀ t ∈ Icc (0 : ℝ) 1, c t = t := by
    intro t ht
    change max 0 (min 1 t) = t
    rw [min_eq_right ht.2, max_eq_right ht.1]
  let g : ℝ → R := fun t => (b - 1) * Ring.inverse (v (c t))
  have hg : Continuous g := by
    refine continuous_const.mul (continuous_iff_continuousAt.mpr fun t => ?_)
    obtain ⟨w, hw⟩ := hb _ (hc t)
    have h1 : ContinuousAt Ring.inverse (v (c t)) := by
      change ContinuousAt Ring.inverse (1 + c t • (b - 1))
      rw [← hw]
      exact NormedRing.inverse_continuousAt w
    have h2 : Continuous fun t => v (c t) := by fun_prop
    exact ContinuousAt.comp (f := fun t => v (c t)) h1 h2.continuousAt
  let X : ℝ → R := fun t => ∫ r in (0 : ℝ)..t, g r
  have hX : ∀ t, HasDerivAt X (g t) t := fun t => (hg.integral_hasStrictDerivAt 0 t).hasDerivAt
  let H : ℝ → R := fun t => NormedSpace.exp (-X t) * v t
  have hv : ∀ t, HasDerivAt v (b - 1) t := by
    intro t
    have h1 : HasDerivAt v ((1 : ℝ) • (b - 1)) t :=
      ((hasDerivAt_id t).smul_const (b - 1)).const_add (1 : R)
    rwa [one_smul] at h1
  have hH : ∀ t, HasDerivAt H (NormedSpace.exp (-X t) * (-g t) * v t
      + NormedSpace.exp (-X t) * (b - 1)) t := by
    intro t
    have h1 : HasDerivAt (fun t => NormedSpace.exp (-X t)) (NormedSpace.exp (-X t) * (-g t)) t := by
      have h2 : HasDerivAt (fun t => NormedSpace.exp (-X t))
          ((NormedSpace.exp (-X t) • (1 : R →L[ℝ] R)) (-g t)) t :=
        (hasFDerivAt_exp (𝕂 := ℝ) (x := -X t)).comp_hasDerivAt t (hX t).neg
      have h3 : (NormedSpace.exp (-X t) • (1 : R →L[ℝ] R)) (-g t)
          = NormedSpace.exp (-X t) * (-g t) := by simp
      rwa [h3] at h2
    exact h1.mul (hv t)
  have hzero : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt H 0 t := by
    intro t ht
    have h1 : g t * v t = b - 1 := by
      change (b - 1) * Ring.inverse (v (c t)) * v t = b - 1
      rw [hcc t ht, mul_assoc, Ring.inverse_mul_cancel _ (hb t ht), mul_one]
    have h2 : NormedSpace.exp (-X t) * (-g t) * v t + NormedSpace.exp (-X t) * (b - 1) = 0 := by
      rw [mul_assoc, neg_mul, h1]
      ring
    have h3 := hH t
    rwa [h2] at h3
  have hconst := constant_of_has_deriv_right_zero (f := H) (a := 0) (b := 1)
    (fun t _ => (hH t).continuousAt.continuousWithinAt)
    (fun t ht => (hzero t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
  have h0 : H 0 = 1 := by simp [H, X, v]
  refine ⟨X, continuous_iff_continuousAt.mpr fun t => (hX t).continuousAt, by simp [X],
    fun t ht => ?_⟩
  have h1 : NormedSpace.exp (-X t) * v t = 1 := by
    rw [← h0]
    exact hconst t ht
  have h2 : NormedSpace.exp (X t) * NormedSpace.exp (-X t) = 1 := by
    have : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
    rw [← NormedSpace.exp_add, add_neg_cancel, NormedSpace.exp_zero]
  calc NormedSpace.exp (X t) = NormedSpace.exp (X t) * (NormedSpace.exp (-X t) * v t) := by
        rw [h1, mul_one]
    _ = v t := by rw [← mul_assoc, h2, one_mul]

/-- A unit has a positive power with a logarithm whose eigenvalues have small imaginary part. -/
theorem exists_pow_log (a : R) (ha : IsUnit a) : ∃ k : ℕ, 0 < k ∧ ∃ X : R,
    NormedSpace.exp X = a ^ k ∧ ∀ χ : R →ₐ[ℝ] ℂ, |(χ X).im| < Real.pi / 2 := by
  have hcomp : CompleteSpace R := FiniteDimensional.complete ℝ R
  have hint : IsIntegral ℝ a := Algebra.IsIntegral.isIntegral a
  have hroot : ∀ χ : R →ₐ[ℝ] ℂ, χ a ∈ (minpoly ℝ a).rootSet ℂ := fun χ => by
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero hint, ?_⟩
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  let ι := {z : (minpoly ℝ a).rootSet ℂ // (z : ℂ) ≠ 0}
  have : Finite ι := Subtype.finite
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨k, hk, hkz⟩ := exists_pow_near_one (fun z : ι => (z.1 : ℂ) / (‖(z.1 : ℂ)‖ : ℂ))
    (fun z => by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr z.2)]) 1 one_pos
  have hre : ∀ χ : R →ₐ[ℝ] ℂ, 0 < (χ (a ^ k)).re := by
    intro χ
    have h0 : χ a ≠ 0 := (ha.map χ).ne_zero
    have h1 := hkz ⟨⟨χ a, hroot χ⟩, h0⟩
    have h1' : ‖(χ a / (‖χ a‖ : ℂ)) ^ k - 1‖ < 1 := h1
    have h2 := (Complex.abs_re_le_norm _).trans_lt h1'
    rw [Complex.sub_re, Complex.one_re, abs_lt] at h2
    have h3 : (χ a) ^ k = ((‖χ a‖ ^ k : ℝ) : ℂ) * (χ a / (‖χ a‖ : ℂ)) ^ k := by
      have h4 : (‖χ a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
      rw [Complex.ofReal_pow, ← mul_pow, mul_div_cancel₀ _ h4]
    rw [map_pow, h3, Complex.re_ofReal_mul]
    exact mul_pos (pow_pos (norm_pos_iff.mpr h0) k) (by linarith [h2.1])
  have hseg : ∀ χ : R →ₐ[ℝ] ℂ, ∀ t ∈ Icc (0 : ℝ) 1, 0 < (χ (1 + t • (a ^ k - 1))).re := by
    intro χ t ht
    have h1 := hre χ
    rw [map_add, map_one, map_smul, map_sub, map_one, Complex.add_re, Complex.one_re,
      Complex.smul_re, Complex.sub_re, Complex.one_re, smul_eq_mul]
    rcases ht.1.eq_or_lt with h2 | h2
    · rw [← h2]; norm_num
    · nlinarith [mul_pos h2 h1, ht.2]
  obtain ⟨X, hX, hX0, hXe⟩ := exists_path_exp_eq (a ^ k) fun t ht => isUnit_of_char _ fun χ h => by
    have h1 := hseg χ t ht
    rw [h, Complex.zero_re] at h1
    exact lt_irrefl _ h1
  refine ⟨k, hk, X 1, ?_, fun χ => ?_⟩
  · rw [hXe 1 ⟨zero_le_one, le_rfl⟩, one_smul, add_sub_cancel]
  · by_contra hcon
    rw [not_lt] at hcon
    have hχ : Continuous χ := LinearMap.continuous_of_finiteDimensional χ.toLinearMap
    have hf : Continuous fun t => |(χ (X t)).im| :=
      continuous_abs.comp (Complex.continuous_im.comp (hχ.comp hX))
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (zero_le_one' ℝ) hf.continuousOn
      (show Real.pi / 2 ∈ Icc _ _ from ⟨by
        simp only [hX0, map_zero, Complex.zero_im, abs_zero]
        positivity, hcon⟩)
    have h1 := hseg χ t ht
    rw [← hXe t ht, char_exp, Complex.exp_re, ← Real.cos_abs (χ (X t)).im] at h1
    have h2 : |(χ (X t)).im| = Real.pi / 2 := hft
    rw [h2, Real.cos_pi_div_two, mul_zero] at h1
    exact lt_irrefl _ h1

/-- `exp T - 1` is a multiple of `T`; the factor is a unit if no character sends `T` to a nonzero
multiple of `2πi`. -/
theorem exists_factor (T : R) : ∃ E : R, E * T = NormedSpace.exp T - 1 ∧
    ((∀ χ : R →ₐ[ℝ] ℂ, |(χ T).im| < 2 * Real.pi) → IsUnit E) := by
  have hcomp : CompleteSpace R := FiniteDimensional.complete ℝ R
  have hder : ∀ t : ℝ, HasDerivAt (fun s : ℝ => NormedSpace.exp (s • T))
      (NormedSpace.exp (t • T) * T) t := fun t => hasDerivAt_exp_smul_const T t
  have hcont : Continuous fun s : ℝ => NormedSpace.exp (s • T) :=
    continuous_iff_continuousAt.mpr fun t => (hder t).continuousAt
  have hint : IntervalIntegrable (fun s : ℝ => NormedSpace.exp (s • T)) MeasureTheory.volume 0 1 :=
    hcont.intervalIntegrable 0 1
  have h1 : (∫ s in (0 : ℝ)..1, NormedSpace.exp (s • T)) * T = NormedSpace.exp T - 1 := by
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun t _ => hder t) ((hcont.mul continuous_const).intervalIntegrable 0 1)
    rw [one_smul, zero_smul, NormedSpace.exp_zero] at h2
    rw [← h2]
    exact (((ContinuousLinearMap.mul ℝ R).flip T).intervalIntegral_comp_comm hint).symm
  refine ⟨_, h1, fun hT => isUnit_of_char _ fun χ h0 => ?_⟩
  have h2 := congrArg χ h1
  rw [map_mul, h0, zero_mul, map_sub, map_one, char_exp] at h2
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h2.symm)
  have h6 := hT χ
  have h7 : (χ T).im = m * (2 * Real.pi) := by rw [hm]; simp
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [h7, abs_mul, abs_of_pos hpi] at h6
  have h8 : |(m : ℝ)| < 1 := by
    by_contra h9
    exact absurd h6 (not_lt.mpr (le_mul_of_one_le_left hpi.le (not_lt.mp h9)))
  have h9 : m = 0 := by
    rw [← Int.abs_lt_one_iff]
    exact_mod_cast h8
  have h10 : χ T = 0 := by rw [hm, h9]; simp
  let χc : R →L[ℝ] ℂ := LinearMap.toContinuousLinearMap χ.toLinearMap
  have h11 := χc.intervalIntegral_comp_comm hint
  have h12 : ∀ s : ℝ, χc (NormedSpace.exp (s • T)) = 1 := fun s => by
    change χ (NormedSpace.exp (s • T)) = 1
    rw [char_exp, map_smul, h10, smul_zero, Complex.exp_zero]
  have h13 : χc (∫ s in (0 : ℝ)..1, NormedSpace.exp (s • T)) = 0 := h0
  rw [h13] at h11
  simp only [h12] at h11
  simp at h11

end Characters

section Fixed

variable {R S : Type*} [NormedCommRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  [NormedCommRing S] [NormedAlgebra ℝ S] [FiniteDimensional ℝ S]

theorem exp_triple (L M C : R →ₐ[ℝ] S) (X : R) :
    NormedSpace.exp (L X - M X - C X) =
      L (NormedSpace.exp X) * M (NormedSpace.exp (-X)) * C (NormedSpace.exp (-X)) := by
  have hcomp : CompleteSpace S := FiniteDimensional.complete ℝ S
  let _ : NormedAlgebra ℚ S := NormedAlgebra.restrictScalars ℚ ℝ S
  rw [algHom_exp, algHom_exp, algHom_exp, ← NormedSpace.exp_add, ← NormedSpace.exp_add, map_neg,
    map_neg, sub_eq_add_neg, sub_eq_add_neg]

/-- What `exp X` fixes is fixed by `exp (tX)`, for the action `L X - M X - C X`. -/
theorem exists_mul_eq (L M C : R →ₐ[ℝ] S) (X : R)
    (hX : ∀ χ : R →ₐ[ℝ] ℂ, |(χ X).im| < Real.pi / 2) (t : ℝ) : ∃ c : S,
    c * (L (NormedSpace.exp X) * M (NormedSpace.exp (-X)) * C (NormedSpace.exp (-X)) - 1) =
      L (NormedSpace.exp (t • X)) * M (NormedSpace.exp (-(t • X))) *
        C (NormedSpace.exp (-(t • X))) - 1 := by
  obtain ⟨E, hE, hEu⟩ := exists_factor (L X - M X - C X)
  obtain ⟨F, hF, -⟩ := exists_factor (L (t • X) - M (t • X) - C (t • X))
  obtain ⟨u, hu⟩ := hEu fun χ => by
    have h1 := hX (χ.comp L)
    have h2 := hX (χ.comp M)
    have h3 := hX (χ.comp C)
    simp only [AlgHom.comp_apply] at h1 h2 h3
    rw [map_sub, map_sub, Complex.sub_im, Complex.sub_im]
    rw [abs_lt] at h1 h2 h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, Real.pi_pos]
  rw [exp_triple] at hE hF
  refine ⟨t • (F * ((u⁻¹ : Sˣ) : S)), ?_⟩
  rw [← hE, ← hF, ← hu, map_smul, map_smul, map_smul, ← smul_sub, ← smul_sub, mul_smul_comm,
    smul_mul_assoc]
  congr 1
  calc F * ((u⁻¹ : Sˣ) : S) * (u * (L X - M X - C X))
      = F * (((u⁻¹ : Sˣ) : S) * u) * (L X - M X - C X) := by ring
    _ = F * (L X - M X - C X) := by rw [Units.inv_mul, mul_one]

/-- The same for commuting homomorphisms into an algebra that need not be commutative. -/
theorem exists_mul_eq_of_commute {Q : Type*} [NormedRing Q] [NormedAlgebra ℝ Q]
    [FiniteDimensional ℝ Q] (L M C : R →ₐ[ℝ] Q) (hLM : ∀ a b, L a * M b = M b * L a)
    (hLC : ∀ a b, L a * C b = C b * L a) (hMC : ∀ a b, M a * C b = C b * M a) (X : R)
    (hX : ∀ χ : R →ₐ[ℝ] ℂ, |(χ X).im| < Real.pi / 2) (t : ℝ) : ∃ c : Q,
    c * (L (NormedSpace.exp X) * M (NormedSpace.exp (-X)) * C (NormedSpace.exp (-X)) - 1) =
      L (NormedSpace.exp (t • X)) * M (NormedSpace.exp (-(t • X))) *
        C (NormedSpace.exp (-(t • X))) - 1 := by
  let gen : Set Q := range L ∪ range M ∪ range C
  have hself : ∀ (f : R →ₐ[ℝ] Q) (a b : R), f a * f b = f b * f a := fun f a b => by
    rw [← map_mul, mul_comm, map_mul]
  have hgen : ∀ x ∈ gen, ∀ y ∈ gen, x * y = y * x := by
    rintro x ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) y ((⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨q, rfl⟩)
    · exact hself L p q
    · exact hLM p q
    · exact hLC p q
    · exact (hLM q p).symm
    · exact hself M p q
    · exact hMC p q
    · exact (hLC q p).symm
    · exact (hMC q p).symm
    · exact hself C p q
  let S : Subalgebra ℝ Q := Algebra.adjoin ℝ gen
  have hS : ∀ a b : S, a * b = b * a := (Algebra.isMulCommutative_adjoin ℝ hgen).is_comm.comm
  let iS : NormedCommRing S := { (inferInstance : NormedRing S) with mul_comm := hS }
  obtain ⟨c, hc⟩ := exists_mul_eq
    (L.codRestrict S fun r => Algebra.subset_adjoin (Or.inl (Or.inl ⟨r, rfl⟩)))
    (M.codRestrict S fun r => Algebra.subset_adjoin (Or.inl (Or.inr ⟨r, rfl⟩)))
    (C.codRestrict S fun r => Algebra.subset_adjoin (Or.inr ⟨r, rfl⟩)) X hX t
  exact ⟨c, congrArg Subtype.val hc⟩

/-- A vector fixed at time `1` is fixed at all times. -/
theorem fixed_all {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (L M C : R →ₐ[ℝ] (W →L[ℝ] W)) (hLM : ∀ a b, L a * M b = M b * L a)
    (hLC : ∀ a b, L a * C b = C b * L a) (hMC : ∀ a b, M a * C b = C b * M a) (X : R)
    (hX : ∀ χ : R →ₐ[ℝ] ℂ, |(χ X).im| < Real.pi / 2) (w : W)
    (hw : (L (NormedSpace.exp X) * M (NormedSpace.exp (-X)) * C (NormedSpace.exp (-X))) w = w)
    (t : ℝ) : (L (NormedSpace.exp (t • X)) * M (NormedSpace.exp (-(t • X))) *
      C (NormedSpace.exp (-(t • X)))) w = w := by
  obtain ⟨c, hc⟩ := exists_mul_eq_of_commute L M C hLM hLC hMC X hX t
  have h2 := congrArg (fun B : W →L[ℝ] W => B w) hc
  change c ((L (NormedSpace.exp X) * M (NormedSpace.exp (-X)) * C (NormedSpace.exp (-X))) w - w) =
    (L (NormedSpace.exp (t • X)) * M (NormedSpace.exp (-(t • X))) *
      C (NormedSpace.exp (-(t • X)))) w - w at h2
  rw [hw, sub_self, map_zero] at h2
  exact sub_eq_zero.mp h2.symm

end Fixed

section Bracket

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R] (i : R →ₐ[ℝ] (V →L[ℝ] V))

/-- `β ↦ (Y ↦ r ∘ β Y)`. -/
noncomputable def actL : R →ₐ[ℝ] ((V →L[ℝ] V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V →L[ℝ] V)) :=
  AlgHom.ofLinearMap
    ((ContinuousLinearMap.compL ℝ V (V →L[ℝ] V) (V →L[ℝ] V)).toLinearMap ∘ₗ
      (ContinuousLinearMap.mul ℝ (V →L[ℝ] V)).toLinearMap ∘ₗ i.toLinearMap)
    (by ext β Y Z; simp) (fun a b => by ext β Y Z; simp)

theorem actL_apply (r : R) (β : V →L[ℝ] V →L[ℝ] V) (Y : V) :
    actL i r β Y = i r * β Y := rfl

/-- `β ↦ (Y ↦ β Y ∘ r)`. -/
noncomputable def actM : R →ₐ[ℝ] ((V →L[ℝ] V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V →L[ℝ] V)) :=
  AlgHom.ofLinearMap
    ((ContinuousLinearMap.compL ℝ V (V →L[ℝ] V) (V →L[ℝ] V)).toLinearMap ∘ₗ
      (ContinuousLinearMap.mul ℝ (V →L[ℝ] V)).flip.toLinearMap ∘ₗ i.toLinearMap)
    (by ext β Y Z; simp) (fun a b => by rw [mul_comm]; ext β Y Z; simp)

theorem actM_apply (r : R) (β : V →L[ℝ] V →L[ℝ] V) (Y : V) :
    actM i r β Y = β Y * i r := rfl

/-- `β ↦ (Y ↦ β (r Y))`. -/
noncomputable def actC : R →ₐ[ℝ] ((V →L[ℝ] V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V →L[ℝ] V)) :=
  AlgHom.ofLinearMap
    ((ContinuousLinearMap.compL ℝ V V (V →L[ℝ] V)).flip.toLinearMap ∘ₗ i.toLinearMap)
    (by ext β Y Z; simp) (fun a b => by rw [mul_comm]; ext β Y Z; simp)

theorem actC_apply (r : R) (β : V →L[ℝ] V →L[ℝ] V) (Y : V) :
    actC i r β Y = β (i r Y) := rfl

theorem pow_fix (ad : V → (V →L[ℝ] V)) (A : V →L[ℝ] V) (hA : ∀ Y, ad (A Y) * A = A * ad Y)
    (m : ℕ) : ∀ Y : V, ad ((A ^ m) Y) * A ^ m = A ^ m * ad Y := by
  induction m with
  | zero => intro Y; simp
  | succ m ih =>
    intro Y
    have h1 : (A ^ (m + 1)) Y = A ((A ^ m) Y) := by rw [pow_succ']; rfl
    rw [h1, pow_succ', ← mul_assoc, hA, mul_assoc, ih, mul_assoc]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ R]

omit [FiniteDimensional ℝ V] in
theorem map_exp_mul (x : R) : i (NormedSpace.exp x) * i (NormedSpace.exp (-x)) = 1 := by
  have hcR : CompleteSpace R := FiniteDimensional.complete ℝ R
  let _ : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  rw [← map_mul, ← NormedSpace.exp_add, add_neg_cancel, NormedSpace.exp_zero, map_one]

omit [FiniteDimensional ℝ V] in
theorem map_exp_mul' (x : R) : i (NormedSpace.exp (-x)) * i (NormedSpace.exp x) = 1 := by
  have := map_exp_mul i (-x)
  rwa [neg_neg] at this

omit [FiniteDimensional ℝ V] in
/-- `fix_all` for an abstract space `W` of maps `V → End V`. -/
theorem fix_abs {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (L M C : R →ₐ[ℝ] (W →L[ℝ] W)) (ev : W → V → (V →L[ℝ] V))
    (hev : ∀ β γ, (∀ Y, ev β Y = ev γ Y) → β = γ)
    (hL : ∀ r β Y, ev (L r β) Y = i r * ev β Y) (hM : ∀ r β Y, ev (M r β) Y = ev β Y * i r)
    (hC : ∀ r β Y, ev (C r β) Y = ev β (i r Y)) (w : W) (a X : R) (k : ℕ)
    (hA : ∀ Y, ev w (i a Y) * i a = i a * ev w Y) (hX : NormedSpace.exp X = a ^ k)
    (hXχ : ∀ χ : R →ₐ[ℝ] ℂ, |(χ X).im| < Real.pi / 2) (t : ℝ) (Y : V) :
    ev w (i (NormedSpace.exp (t • X)) Y) =
      i (NormedSpace.exp (t • X)) * ev w Y * i (NormedSpace.exp (-(t • X))) := by
  have hX' : i (NormedSpace.exp X) = i a ^ k := by rw [hX, map_pow]
  have hact : ∀ (p q : R) (Y : V),
      ev ((L p * M q * C q) w) Y = i p * (ev w (i q Y) * i q) := fun p q Y => by
    change ev (L p (M q (C q w))) Y = _
    rw [hL, hM, hC]
  have h1 : (L (NormedSpace.exp X) * M (NormedSpace.exp (-X)) * C (NormedSpace.exp (-X))) w = w := by
    refine hev _ _ fun Y => ?_
    have h5 : i (NormedSpace.exp X) (i (NormedSpace.exp (-X)) Y) = Y :=
      congrArg (fun B : V →L[ℝ] V => B Y) (map_exp_mul i X)
    rw [hact, hX', ← mul_assoc, ← pow_fix (ev w) (i a) hA, ← hX', mul_assoc, map_exp_mul, mul_one,
      h5]
  have h2 := fixed_all L M C
    (fun a b => ContinuousLinearMap.ext fun β => hev _ _ fun Y => by
      change ev (L a (M b β)) Y = ev (M b (L a β)) Y
      rw [hL, hM, hM, hL, mul_assoc])
    (fun a b => ContinuousLinearMap.ext fun β => hev _ _ fun Y => by
      change ev (L a (C b β)) Y = ev (C b (L a β)) Y
      rw [hL, hC, hC, hL])
    (fun a b => ContinuousLinearMap.ext fun β => hev _ _ fun Y => by
      change ev (M a (C b β)) Y = ev (C b (M a β)) Y
      rw [hM, hC, hC, hM]) X hXχ w h1 t
  have h4 := hact (NormedSpace.exp (t • X)) (NormedSpace.exp (-(t • X)))
    (i (NormedSpace.exp (t • X)) Y)
  have h5 : i (NormedSpace.exp (-(t • X))) (i (NormedSpace.exp (t • X)) Y) = Y :=
    congrArg (fun B : V →L[ℝ] V => B Y) (map_exp_mul' i (t • X))
  rw [h2, h5, ← mul_assoc] at h4
  exact h4

set_option maxHeartbeats 1000000 in
/-- If `exp X = a ^ k` preserves the bilinear map `ad`, so does every `exp (tX)`. -/
theorem fix_all (ad : V →L[ℝ] V →L[ℝ] V) (a X : R) (k : ℕ)
    (hA : ∀ Y, ad (i a Y) * i a = i a * ad Y) (hX : NormedSpace.exp X = a ^ k)
    (hXχ : ∀ χ : R →ₐ[ℝ] ℂ, |(χ X).im| < Real.pi / 2) (t : ℝ) (Y : V) :
    ad (i (NormedSpace.exp (t • X)) Y) =
      i (NormedSpace.exp (t • X)) * ad Y * i (NormedSpace.exp (-(t • X))) :=
  fix_abs i (W := V →L[ℝ] V →L[ℝ] V) (actL i) (actM i) (actC i) (fun β Y => β Y)
    (fun _ _ h => ContinuousLinearMap.ext h) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) ad a X k hA hX hXχ t Y

theorem exists_power_path_alg (ad : V →L[ℝ] V →L[ℝ] V) (a : R) (ha : IsUnit a)
    (hA : ∀ Y, ad (i a Y) * i a = i a * ad Y) : ∃ k : ℕ, 0 < k ∧ ∃ φ ψ : ℝ → R,
    Continuous (fun t => i (φ t)) ∧ i (φ 0) = 1 ∧ i (φ 1) = i a ^ k ∧
    (∀ t, i (φ t) * i (ψ t) = 1) ∧ (∀ t, i (ψ t) * i (φ t) = 1) ∧
    (∀ t Y, ad (i (φ t) Y) = i (φ t) * ad Y * i (ψ t)) := by
  obtain ⟨k, hk, X, hX, hXχ⟩ := exists_pow_log a ha
  have hcR : CompleteSpace R := FiniteDimensional.complete ℝ R
  let _ : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  refine ⟨k, hk, fun t => NormedSpace.exp (t • X), fun t => NormedSpace.exp (-(t • X)), ?_, ?_, ?_,
    fun t => map_exp_mul i _, fun t => map_exp_mul' i _,
    fun t Y => fix_all i ad a X k hA hX hXχ t Y⟩
  · exact (LinearMap.continuous_of_finiteDimensional i.toLinearMap).comp
      (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))
  · change i (NormedSpace.exp ((0 : ℝ) • X)) = 1
    rw [zero_smul, NormedSpace.exp_zero, map_one]
  · change i (NormedSpace.exp ((1 : ℝ) • X)) = i a ^ k
    rw [one_smul, hX, map_pow]

omit [FiniteDimensional ℝ R] in
/-- The power path, for a bilinear map `ad` preserved by `A`. -/
theorem exists_power_path (ad : V →L[ℝ] V →L[ℝ] V) (A : V →L[ℝ] V) (hAu : IsUnit A)
    (hA : ∀ Y, ad (A Y) * A = A * ad Y) : ∃ k : ℕ, 0 < k ∧ ∃ φ ψ : ℝ → (V →L[ℝ] V),
    Continuous φ ∧ φ 0 = 1 ∧ φ 1 = A ^ k ∧ (∀ t, φ t * ψ t = 1) ∧ (∀ t, ψ t * φ t = 1) ∧
    (∀ t Y, ad (φ t Y) = φ t * ad Y * ψ t) ∧
    ∀ t, φ t ∈ Algebra.adjoin ℝ {A} ∧ ψ t ∈ Algebra.adjoin ℝ {A} := by
  let P : Subalgebra ℝ (V →L[ℝ] V) := Algebra.adjoin ℝ {A}
  have hP : ∀ a b : P, a * b = b * a := (Algebra.isMulCommutative_adjoin ℝ (s := {A}) (by
    intro a ha b hb
    rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb])).is_comm.comm
  let iP : NormedCommRing P := { (inferInstance : NormedRing P) with mul_comm := hP }
  let a : P := ⟨A, Algebra.self_mem_adjoin_singleton ℝ A⟩
  have hau : IsUnit a := by
    have hinj : Function.Injective (LinearMap.mulLeft ℝ a) := by
      intro x y hxy
      have h1 : A * (x : V →L[ℝ] V) = A * (y : V →L[ℝ] V) := congrArg Subtype.val hxy
      exact Subtype.ext (hAu.mul_left_cancel h1)
    obtain ⟨b, hb⟩ := LinearMap.injective_iff_surjective.mp hinj 1
    exact IsUnit.of_mul_eq_one b hb
  obtain ⟨k, hk, φ, ψ, h1, h2, h3, h4, h5, h6⟩ := exists_power_path_alg P.val ad a hau hA
  exact ⟨k, hk, fun t => P.val (φ t), fun t => P.val (ψ t), h1, h2, h3, h4, h5, h6,
    fun t => ⟨(φ t).2, (ψ t).2⟩⟩

end Bracket

section PowerPath

variable {G V : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- `Ad g` preserves the bracket. -/
theorem ad_Ad (D : LieExp G V) (g : G) (Y : V) :
    D.ad (D.Ad g Y) * (D.Ad g : V →L[ℝ] V) = (D.Ad g : V →L[ℝ] V) * D.ad Y := by
  have hc : CompleteSpace V := FiniteDimensional.complete ℝ V
  have h1 : ∀ t : ℝ, NormedSpace.exp (t • D.ad (D.Ad g Y)) * (D.Ad g : V →L[ℝ] V) =
      (D.Ad g : V →L[ℝ] V) * NormedSpace.exp (t • D.ad Y) := by
    intro t
    rw [← map_smul, ← map_smul, ← map_smul, ← D.Ad_exp, ← D.Ad_exp, ← D.conj_exp]
    have h2 : D.Ad (g * D.exp (t • Y) * g⁻¹) * D.Ad g = D.Ad g * D.Ad (D.exp (t • Y)) := by
      rw [← map_mul, ← map_mul, inv_mul_cancel_right]
    exact congrArg (fun B : V ≃L[ℝ] V => (B : V →L[ℝ] V)) h2
  have h3 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (D.ad (D.Ad g Y)) 0).mul_const
    (D.Ad g : V →L[ℝ] V)
  have h4 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (D.ad Y) 0).const_mul (D.Ad g : V →L[ℝ] V)
  have h5 := h3.unique (h4.congr_of_eventuallyEq (Eventually.of_forall h1))
  simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using h5

theorem exp_conj_of_mul_eq (B P Q : V →L[ℝ] V) (h1 : P * Q = 1) (h2 : Q * P = 1) :
    NormedSpace.exp (P * B * Q) = P * NormedSpace.exp B * Q := by
  have hc : CompleteSpace V := FiniteDimensional.complete ℝ V
  let _ : NormedAlgebra ℚ (V →L[ℝ] V) := NormedAlgebra.restrictScalars ℚ ℝ _
  exact NormedSpace.exp_units_conj (⟨P, Q, h1, h2⟩ : (V →L[ℝ] V)ˣ) B

theorem Ad_exp_conj (D : LieExp G V) (P Q : V →L[ℝ] V) (h1 : P * Q = 1) (h2 : Q * P = 1) (Y : V)
    (h : D.ad (P Y) = P * D.ad Y * Q) : ((D.Ad (D.exp (P Y)) : V ≃L[ℝ] V) : V →L[ℝ] V) =
      P * ((D.Ad (D.exp Y) : V ≃L[ℝ] V) : V →L[ℝ] V) * Q := by
  rw [D.Ad_exp, D.Ad_exp, h, exp_conj_of_mul_eq _ _ _ h1 h2]

omit [FiniteDimensional ℝ V] in
theorem mem_adjoin_toLinearMap {A B : V →L[ℝ] V} (h : B ∈ Algebra.adjoin ℝ {A}) :
    (B : V →ₗ[ℝ] V) ∈ Algebra.adjoin ℝ {((A : V →ₗ[ℝ] V) : Module.End ℝ V)} := by
  let f : (V →L[ℝ] V) →ₐ[ℝ] Module.End ℝ V :=
    { ContinuousLinearMap.toLinearMapRingHom with commutes' := fun r => rfl }
  have h1 : f B ∈ (Algebra.adjoin ℝ {A}).map f := ⟨B, h, rfl⟩
  rw [AlgHom.map_adjoin, image_singleton] at h1
  exact h1

omit [FiniteDimensional ℝ V] in
theorem mem_adjoin_of_apply_eq {A B : V →L[ℝ] V} {E F : V ≃ₗ[ℝ] V} (hE : ∀ Y, E Y = B Y)
    (hF : ∀ Y, F Y = A Y) (h : B ∈ Algebra.adjoin ℝ {A}) :
    (E : V →ₗ[ℝ] V) ∈ Algebra.adjoin ℝ {(F : Module.End ℝ V)} := by
  have h1 : (E : V →ₗ[ℝ] V) = (B : V →ₗ[ℝ] V) := LinearMap.ext hE
  have h2 : (F : V →ₗ[ℝ] V) = (A : V →ₗ[ℝ] V) := LinearMap.ext hF
  rw [h1, h2]
  exact mem_adjoin_toLinearMap h

set_option maxHeartbeats 1000000 in
/-- Part D. -/
theorem hasPowerPath [IsTopologicalGroup G] [PreconnectedSpace G] (D : LieExp G V) (g : G) :
    HasPowerPath D.toExpData (D.toExpData.Ad g) := by
  have hu : IsUnit (D.Ad g : V →L[ℝ] V) := by
    refine ⟨⟨(D.Ad g : V →L[ℝ] V), ((D.Ad g).symm : V →L[ℝ] V), ?_, ?_⟩, rfl⟩
    · ext Y; simp
    · ext Y; simp
  obtain ⟨k, hk, φ, ψ, hφ, h0, h1, hφψ, hψφ, had, hmem⟩ :=
    exists_power_path D.ad (D.Ad g : V →L[ℝ] V) hu (ad_Ad D g)
  let Φ : ℝ → (V ≃ₗ[ℝ] V) := fun t => LinearEquiv.ofLinearMap (φ t : V →ₗ[ℝ] V) (ψ t : V →ₗ[ℝ] V)
    (LinearMap.ext fun Y => congrArg (fun B : V →L[ℝ] V => B Y) (hφψ t))
    (LinearMap.ext fun Y => congrArg (fun B : V →L[ℝ] V => B Y) (hψφ t))
  refine ⟨k, hk, Φ, fun Y => ?_, ?_, ?_, fun t Y => ?_, fun t => ⟨?_, ?_⟩⟩
  · exact (ContinuousLinearMap.apply ℝ V Y).continuous.comp hφ
  · ext Y
    exact congrArg (fun B : V →L[ℝ] V => B Y) h0
  · have h2 : ∀ (m : ℕ) (Y : V), ((D.Ad g : V →L[ℝ] V) ^ m) Y = ((D.toExpData.Ad g) ^ m) Y := by
      intro m
      induction m with
      | zero => intro Y; rfl
      | succ m ih =>
        intro Y
        rw [pow_succ', pow_succ']
        exact congrArg (D.Ad g) (ih Y)
    ext Y
    rw [← h2]
    exact congrArg (fun B : V →L[ℝ] V => B Y) h1
  · have h2 := Ad_exp_conj D (φ t) (ψ t) (hφψ t) (hψφ t) Y (had t Y)
    refine LinearEquiv.ext fun Z => ?_
    change D.Ad (D.exp (φ t Y)) Z = φ t (D.Ad (D.exp Y) (ψ t Z))
    exact congrArg (fun B : V →L[ℝ] V => B Z) h2
  · exact mem_adjoin_of_apply_eq (fun _ => rfl) (fun _ => rfl) (hmem t).1
  · exact mem_adjoin_of_apply_eq (fun _ => rfl) (fun _ => rfl) (hmem t).2

end PowerPath

end OMA.S_mo_454339.H5

namespace Helper3

/-- The order spanned by `1, i, j, k` with `i² = -1`, `j² = 3`, `k = ij`. -/
abbrev Q := QuaternionAlgebra ℤ (-1) 0 3

/-- The reduced norm. -/
def nm (q : Q) : ℤ := q.re ^ 2 + q.imI ^ 2 - 3 * q.imJ ^ 2 - 3 * q.imK ^ 2

lemma nm_mul (p q : Q) : nm (p * q) = nm p * nm q := by
  simp only [nm, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul]
  ring

lemma nm_star (q : Q) : nm (star q) = nm q := by
  simp only [nm, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
  ring

lemma nm_unit (u : Qˣ) : nm u = 1 ∨ nm u = -1 := by
  have h : nm (u : Q) * nm (↑u⁻¹ : Q) = 1 := by
    rw [← nm_mul, Units.mul_inv]
    simp [nm]
  exact Int.eq_one_or_neg_one_of_mul_eq_one h

/-- Units act on the order by `w ↦ u w ū`. -/
def act : Qˣ →* Equiv.Perm Q where
  toFun u :=
    { toFun := fun w => u * w * star (u : Q)
      invFun := fun w => (↑u⁻¹ : Q) * w * star (↑u⁻¹ : Q)
      left_inv := fun w => by
        have h : star (u : Q) * star (↑u⁻¹ : Q) = 1 := by rw [← star_mul, Units.inv_mul, star_one]
        calc (↑u⁻¹ : Q) * (u * w * star (u : Q)) * star (↑u⁻¹ : Q)
            = (↑u⁻¹ * u) * w * (star (u : Q) * star (↑u⁻¹ : Q)) := by simp only [mul_assoc]
          _ = w := by rw [h, Units.inv_mul, one_mul, mul_one]
      right_inv := fun w => by
        have h : star (↑u⁻¹ : Q) * star (u : Q) = 1 := by rw [← star_mul, Units.mul_inv, star_one]
        calc (u : Q) * (↑u⁻¹ * w * star (↑u⁻¹ : Q)) * star (u : Q)
            = (u * ↑u⁻¹) * w * (star (↑u⁻¹ : Q) * star (u : Q)) := by simp only [mul_assoc]
          _ = w := by rw [h, Units.mul_inv, one_mul, mul_one] }
  map_one' := by ext1 w; simp
  map_mul' u v := by ext1 w; simp [mul_assoc]

lemma act_apply (u : Qˣ) (w : Q) : act u w = u * w * star (u : Q) := rfl

lemma act_inv_act (u : Qˣ) (w : Q) : act u⁻¹ (act u w) = w := by
  rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]

lemma re_act (u : Qˣ) (w : Q) : (act u w).re = w.re * nm u := by
  simp only [act_apply, nm, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_star,
    QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
  ring

lemma nm_act (u : Qˣ) (w : Q) : nm (act u w) = nm w := by
  rw [act_apply, nm_mul, nm_mul, nm_star]
  rcases nm_unit u with h | h <;> rw [h] <;> ring

lemma imI_act (u : Qˣ) (w : Q) (hw : w.re = 0) :
    (act u w).imI = ((u : Q).re ^ 2 + (u : Q).imI ^ 2 + 3 * (u : Q).imJ ^ 2 + 3 * (u : Q).imK ^ 2)
      * w.imI + 6 * ((u : Q).re * (u : Q).imK - (u : Q).imI * (u : Q).imJ) * w.imJ
      + -6 * ((u : Q).re * (u : Q).imJ + (u : Q).imI * (u : Q).imK) * w.imK := by
  simp only [act_apply, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_star,
    QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, hw]
  ring

lemma cross_bound {a b c x y z : ℤ} (ha : 0 < a) (h : 3 * a ^ 2 = 3 + b ^ 2 + c ^ 2)
    (hw : x ^ 2 - 3 * y ^ 2 - 3 * z ^ 2 = -2)
    (hs : (0 < a * x + b * y + c * z ∧ x ≤ 0) ∨ (a * x + b * y + c * z ≤ 0 ∧ 0 < x)) :
    x ^ 2 ≤ 2 * a ^ 2 - 2 := by
  have h1 : (a * x) ^ 2 ≤ (b * y + c * z) ^ 2 := by
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := mul_nonpos_of_nonneg_of_nonpos ha.le h2
      exact sq_le_sq' (by linarith) (by linarith)
    · have := mul_pos ha h2
      rw [← neg_sq (b * y + c * z)]
      exact sq_le_sq' (by linarith) (by linarith)
  nlinarith [sq_nonneg (b * z - c * y)]

lemma sqrt3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)

/-- The regular real representation of the order. -/
noncomputable def ρ : Q →* Matrix (Fin 2) (Fin 2) ℝ where
  toFun q := !![(q.re : ℝ) + √3 * q.imJ, -(q.imI : ℝ) + √3 * q.imK;
    (q.imI : ℝ) + √3 * q.imK, (q.re : ℝ) - √3 * q.imJ]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' p q := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination (-((p.imJ : ℝ) * q.imJ + p.imK * q.imK)) * sqrt3
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination (-((p.imJ : ℝ) * q.imK - p.imK * q.imJ)) * sqrt3
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination (-((p.imK : ℝ) * q.imJ - p.imJ * q.imK)) * sqrt3
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination (-((p.imJ : ℝ) * q.imJ + p.imK * q.imK)) * sqrt3

lemma ρ_apply (q : Q) : ρ q = !![(q.re : ℝ) + √3 * q.imJ, -(q.imI : ℝ) + √3 * q.imK;
    (q.imI : ℝ) + √3 * q.imK, (q.re : ℝ) - √3 * q.imJ] := rfl

lemma det_ρ (q : Q) : (ρ q).det = (nm q : ℝ) := by
  rw [ρ_apply, Matrix.det_fin_two_of, nm]
  push_cast
  linear_combination (-((q.imJ : ℝ) ^ 2 + (q.imK : ℝ) ^ 2)) * sqrt3

/-- The group `GL₂(ℝ)`, the units of a finite-dimensional real algebra. -/
abbrev G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ

/-- Powers of the scalar matrix 2. -/
noncomputable def τ : Multiplicative ℤ →* G :=
  (Units.map (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ)).toMonoidHom).comp
    (zpowersHom ℝˣ (Units.mk0 (2 : ℝ) two_ne_zero))

lemma τ_val (m : Multiplicative ℤ) :
    (τ m : Matrix (Fin 2) (Fin 2) ℝ) = algebraMap ℝ _ ((2 : ℝ) ^ (Multiplicative.toAdd m)) := by
  change algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ)
    (((Units.mk0 (2 : ℝ) two_ne_zero) ^ (Multiplicative.toAdd m) : ℝˣ) : ℝ) = _
  rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]

lemma descent : ∀ n : ℕ, ∀ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ n →
    a ^ 2 + b ^ 2 = 3 * (c ^ 2 + d ^ 2) → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  intro n
  induction n with
  | zero =>
    intro a b c d h _
    push_cast at h
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  | succ n ih =>
    intro a b c d h hab
    have h3 : a % 3 = 0 ∧ b % 3 = 0 := by
      have h := congrArg (· % 3) hab
      rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with h1 | h1 | h1 <;>
        rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with h2 | h2 | h2 <;>
          simp [pow_two, Int.add_emod, Int.mul_emod, h1, h2] at h ⊢
    obtain ⟨a', ha⟩ := Int.dvd_of_emod_eq_zero h3.1
    obtain ⟨b', hb⟩ := Int.dvd_of_emod_eq_zero h3.2
    subst ha hb
    push_cast at h
    have h4 : c ^ 2 + d ^ 2 = 3 * (a' ^ 2 + b' ^ 2) := by linarith
    have h5 : c ^ 2 + d ^ 2 + a' ^ 2 + b' ^ 2 ≤ n := by
      have h6 : 0 ≤ a' ^ 2 + b' ^ 2 := by positivity
      have h7 : 12 * (a' ^ 2 + b' ^ 2) ≤ n + 1 := by linarith
      have h8 : c ^ 2 + d ^ 2 + a' ^ 2 + b' ^ 2 = 4 * (a' ^ 2 + b' ^ 2) := by linarith
      rw [h8]
      omega
    obtain ⟨hc, hd, ha, hb⟩ := ih c d a' b' h5 h4
    simp [ha, hb, hc, hd]

/-- The algebra is a division algebra. -/
lemma nm_ne_zero {q : Q} (hq : q ≠ 0) : nm q ≠ 0 := by
  intro h
  unfold nm at h
  have h0 : 0 ≤ q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by positivity
  obtain ⟨h1, h2, h3, h4⟩ := descent (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2).toNat
    q.re q.imI q.imJ q.imK (by rw [Int.toNat_of_nonneg h0]) (by linarith)
  exact hq (by ext <;> simp [h1, h2, h3, h4])

/-- Minkowski: a bounded matrix image contains a short nonzero element of the order. -/
lemma exists_small (g : Matrix (Fin 2) (Fin 2) ℝ) (h1 : 1 ≤ |g.det|) (h2 : |g.det| < 4) :
    ∃ q : Q, q ≠ 0 ∧ ∀ i j, |(g * ρ q) i j| < 4 := by
  set p := g 0 0 with hp
  set q := g 0 1 with hq
  set r := g 1 0 with hr
  set t := g 1 1 with ht
  let T : Matrix (Fin 4) (Fin 4) ℝ :=
    !![p, q, √3 * p, √3 * q; q, -p, -(√3 * q), √3 * p;
      r, t, √3 * r, √3 * t; t, -r, -(√3 * t), √3 * r]
  have hT : T.det = -12 * g.det ^ 2 := by
    have h : T.det = -12 * (p * t - q * r) ^ 2 := by
      simp [T, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
      linear_combination (-4 * (p * t - q * r) ^ 2) * sqrt3
    rw [h, Matrix.det_fin_two]
  have hTabs : |T.det| = 12 * |g.det| ^ 2 := by
    rw [hT, abs_mul, abs_pow]
    norm_num
  have hpos : 0 < |T.det| := by rw [hTabs]; positivity
  have hlt : |T.det| < 256 := by rw [hTabs]; nlinarith
  let S : Set (Fin 4 → ℝ) := (Matrix.toLin' T) ⁻¹' (Set.univ.pi fun _ => Set.Ioo (-4) 4)
  have hvol : MeasureTheory.volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 4)))
      * 2 ^ Module.finrank ℝ (Fin 4 → ℝ) < MeasureTheory.volume S := by
    have hd : LinearMap.det (Matrix.toLin' T) ≠ 0 := by
      rw [LinearMap.det_toLin']
      exact abs_pos.1 hpos
    rw [MeasureTheory.Measure.addHaar_preimage_linearMap _ hd, LinearMap.det_toLin',
      ZSpan.fundamentalDomain_pi_basisFun, MeasureTheory.volume_pi_pi,
      MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Ico, Real.volume_Ioo, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Module.finrank_fin_fun, sub_zero, ENNReal.ofReal_one, one_pow, one_mul]
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (abs_nonneg _),
      show (2 : ENNReal) ^ 4 = ENNReal.ofReal 16 by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ENNReal.ofReal_pow (by norm_num)]; simp,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num), abs_inv, inv_mul_eq_div,
      lt_div_iff₀ hpos]
    norm_num
    linarith
  have : Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 4)))).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 4))))
    infer_instance
  obtain ⟨x, hx0, hx⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 4)) MeasureTheory.volume)
      (s := S) (by
        intro x hx
        simp only [S, Set.mem_preimage, map_neg, Set.mem_univ_pi, Pi.neg_apply, Set.mem_Ioo]
          at hx ⊢
        exact fun i => ⟨by linarith [(hx i).2], by linarith [(hx i).1]⟩)
      ((convex_pi fun i _ => convex_Ioo _ _).linear_preimage _) hvol
  have hint : ∀ i, ∃ n : ℤ, (n : ℝ) = (x : Fin 4 → ℝ) i := by
    intro i
    obtain ⟨n, hn⟩ := (Module.Basis.mem_span_iff_repr_mem ℤ (Pi.basisFun ℝ (Fin 4)) x.1).1 x.2 i
    exact ⟨n, by simpa using hn⟩
  choose n hn using hint
  refine ⟨⟨n 0, n 1, n 2, n 3⟩, ?_, ?_⟩
  · intro h
    apply hx0
    have e := h
    rw [QuaternionAlgebra.ext_iff] at e
    obtain ⟨e0, e1, e2, e3⟩ := e
    ext i
    rw [← hn i]
    fin_cases i
    · simpa using e0
    · simpa using e1
    · simpa using e2
    · simpa using e3
  · simp only [S, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ioo] at hx
    have hx0 := hx 0
    have hx1 := hx 1
    have hx2 := hx 2
    have hx3 := hx 3
    simp [T, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, ← hn] at hx0 hx1 hx2 hx3
    intro i j
    rw [abs_lt]
    fin_cases i <;> fin_cases j
    · simp [ρ_apply, Matrix.mul_apply, Fin.sum_univ_two, ← hp, ← hq]
      constructor <;> linarith [hx0.1, hx0.2]
    · simp [ρ_apply, Matrix.mul_apply, Fin.sum_univ_two, ← hp, ← hq]
      constructor <;> linarith [hx1.1, hx1.2]
    · simp [ρ_apply, Matrix.mul_apply, Fin.sum_univ_two, ← hr, ← ht]
      constructor <;> linarith [hx2.1, hx2.2]
    · simp [ρ_apply, Matrix.mul_apply, Fin.sum_univ_two, ← hr, ← ht]
      constructor <;> linarith [hx3.1, hx3.2]

lemma star_mul_eq (q : Q) : star q * q = nm q • (1 : Q) := by
  ext <;> simp only [nm, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_star,
    QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star,
    QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
    QuaternionAlgebra.imK_smul, QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one,
    QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one, smul_eq_mul] <;> ring

lemma mul_star_eq (q : Q) : q * star q = nm q • (1 : Q) := by
  ext <;> simp only [nm, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_star,
    QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star,
    QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
    QuaternionAlgebra.imK_smul, QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one,
    QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one, smul_eq_mul] <;> ring

lemma isEmbedding_val : Topology.IsEmbedding (Units.val : G → Matrix (Fin 2) (Fin 2) ℝ) := by
  refine Units.isEmbedding_val_mk' (f := fun M => (M.det)⁻¹ • M.adjugate) ?_ ?_
  · refine ContinuousOn.smul (ContinuousOn.inv₀ (continuous_id.matrix_det).continuousOn ?_)
      (continuous_id.matrix_adjugate).continuousOn
    intro M hM
    exact ((Matrix.isUnit_iff_isUnit_det M).1 hM).ne_zero
  · intro u
    rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']

lemma isUnit_of_det {M : Matrix (Fin 2) (Fin 2) ℝ} (h : M.det ≠ 0) : ∃ g : G, (g : Matrix _ _ ℝ) = M :=
  (Matrix.isUnit_iff_isUnit_det M).2 h.isUnit

lemma isCompact_box (C : ℝ) : IsCompact {g : G |
    (∀ i j, |(g : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ C) ∧
      1 ≤ |(g : Matrix (Fin 2) (Fin 2) ℝ).det|} := by
  rw [isEmbedding_val.isCompact_iff]
  have h : (Units.val '' {g : G | (∀ i j, |(g : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ C) ∧
      1 ≤ |(g : Matrix (Fin 2) (Fin 2) ℝ).det|})
      = {M : Matrix (Fin 2) (Fin 2) ℝ | (∀ i j, |M i j| ≤ C) ∧ 1 ≤ |M.det|} := by
    ext M
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · intro hM
      obtain ⟨g, rfl⟩ := isUnit_of_det (M := M) (by
        intro h
        have := hM.2
        rw [h] at this
        norm_num at this)
      exact ⟨g, hM, rfl⟩
  rw [h]
  have hbox : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.univ.pi fun _ : Fin 2 => Set.Icc (-C) C) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hc : IsClosed {M : Matrix (Fin 2) (Fin 2) ℝ | 1 ≤ |M.det|} :=
    isClosed_le continuous_const (continuous_id.matrix_det).abs
  have h2 : {M : Matrix (Fin 2) (Fin 2) ℝ | (∀ i j, |M i j| ≤ C) ∧ 1 ≤ |M.det|}
      = (Set.univ.pi fun _ : Fin 2 => Set.univ.pi fun _ : Fin 2 => Set.Icc (-C) C) ∩
        {M : Matrix (Fin 2) (Fin 2) ℝ | 1 ≤ |M.det|} := by
    ext M
    constructor
    · intro h
      exact ⟨fun i _ j _ => abs_le.1 (h.1 i j), h.2⟩
    · intro h
      exact ⟨fun i j => abs_le.2 (h.1 i trivial j trivial), h.2⟩
  rw [h2]
  exact hbox.inter_right hc

end Helper3

namespace H6

open Helper3

/-- Ordered wall crossings. `V` is a set of oriented walls with a reversal `-`, `lam v` is the signed
height of the base point over `v`, and `M` is the set of coloured walls. Walls crossed by the same
path are nested, so they are ordered, and the ordered product of the colours is a homomorphism. -/
theorem ordered_hom {Γ V F : Type*} [Group Γ] [Group F] [InvolutiveNeg V]
    (φ : Γ →* Equiv.Perm V) (lam : V → ℤ) (M : Set V) (κ : V → F)
    (hneg : ∀ v, lam (-v) = -lam v) (hφ : ∀ g v, φ g (-v) = -φ g v)
    (hM : ∀ v ∈ M, -v ∈ M) (hMφ : ∀ g, ∀ v ∈ M, φ g v ∈ M) (h0 : ∀ v ∈ M, lam v ≠ 0)
    (hκn : ∀ v ∈ M, κ (-v) = (κ v)⁻¹) (hκ : ∀ g, ∀ v ∈ M, κ (φ g v) = κ v)
    (hD : ∀ g, ∀ v ∈ M, ∀ w ∈ M, 0 < lam v → 0 < lam w → lam (φ g v) < 0 → lam (φ g w) < 0 →
      v = w ∨ (∀ h, lam (φ h v) < lam (φ h w)) ∨ (∀ h, lam (φ h w) < lam (φ h v)))
    (hfin : ∀ g, {v | v ∈ M ∧ 0 < lam v ∧ lam (φ g v) < 0}.Finite) :
    ∃ ρ : Γ →* F, ∀ g, ∀ l : List V, l.Pairwise (fun v w => ∀ h, lam (φ h v) < lam (φ h w)) →
      (∀ v, v ∈ l ↔ v ∈ M ∧ 0 < lam v ∧ lam (φ g⁻¹ v) < 0) → ρ g = (l.map κ).prod := by
  classical
  let r : V → V → Prop := fun v w => ∀ h, lam (φ h v) < lam (φ h w)
  have : Std.Irrefl r := ⟨fun v h => lt_irrefl _ (h 1)⟩
  have : Std.Antisymm r := ⟨fun v w h h' => absurd (h 1) (lt_asymm (h' 1))⟩
  have hcomp : ∀ g k v, φ (g * k)⁻¹ v = φ k⁻¹ (φ g⁻¹ v) := fun g k v => by
    rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply]
  have hcancel : ∀ g v, φ g (φ g⁻¹ v) = v := fun g v => by
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
  have hcancel' : ∀ g v, φ g⁻¹ (φ g v) = v := fun g v => by
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
  have hone : ∀ v, φ 1 v = v := fun v => by rw [map_one, Equiv.Perm.one_apply]
  -- comparison at one point decides the order
  have ord : ∀ x y z, ∀ v ∈ M, ∀ w ∈ M, 0 < lam (φ x v) → 0 < lam (φ x w) → lam (φ y v) < 0 →
      lam (φ y w) < 0 → lam (φ z v) < lam (φ z w) → r v w := by
    intro x y z v hv w hw h1 h2 h3 h4 h5
    have e : ∀ h u, φ (h * x⁻¹) (φ x u) = φ h u := fun h u => by
      rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right]
    rcases hD (y * x⁻¹) _ (hMφ x v hv) _ (hMφ x w hw) h1 h2 (by rwa [e]) (by rwa [e]) with h | h | h
    · rw [(φ x).injective h] at h5
      exact absurd h5 (lt_irrefl _)
    · intro k
      have := h (k * x⁻¹)
      rwa [e, e] at this
    · have := h (z * x⁻¹)
      rw [e, e] at this
      exact absurd h5 (lt_asymm this)
  have hex : ∀ g, ∃ l : List V, l.Pairwise r ∧
      ∀ v, v ∈ l ↔ v ∈ M ∧ 0 < lam v ∧ lam (φ g⁻¹ v) < 0 := by
    intro g
    let s : V → V → Prop := fun v w => lam v ≤ lam w
    have : Std.Total s := ⟨fun _ _ => le_total _ _⟩
    have : IsTrans V s := ⟨fun _ _ _ => le_trans⟩
    have hp := List.perm_insertionSort s (hfin g⁻¹).toFinset.toList
    have hmem : ∀ v, v ∈ (hfin g⁻¹).toFinset.toList.insertionSort s ↔
        v ∈ M ∧ 0 < lam v ∧ lam (φ g⁻¹ v) < 0 := by
      intro v
      rw [hp.mem_iff, Finset.mem_toList, Set.Finite.mem_toFinset]
      rfl
    refine ⟨_, ?_, hmem⟩
    refine ((List.pairwise_insertionSort s _).and
      (hp.nodup_iff.2 (Finset.nodup_toList _))).imp_of_mem ?_
    rintro v w hv hw ⟨hs, hne⟩
    obtain ⟨a1, a2, a3⟩ := (hmem v).1 hv
    obtain ⟨b1, b2, b3⟩ := (hmem w).1 hw
    rcases hD g⁻¹ v a1 w b1 a2 b2 a3 b3 with h | h | h
    · exact absurd h hne
    · exact h
    · have := h 1
      rw [hone, hone] at this
      exact absurd this (not_lt.2 hs)
  choose L hL hLm using hex
  refine ⟨MonoidHom.mk' (fun g => ((L g).map κ).prod) ?_, fun g l hl hm => ?_⟩
  swap
  · rw [(List.Pairwise.eq_of_mem_iff (r := r) hl (hL g) fun v => (hm v).trans (hLm g v).symm)]
    rfl
  intro g k
  let P := (L g).filter fun v => lam (φ (g * k)⁻¹ v) < 0
  let S := (L g).filter fun v => 0 < lam (φ (g * k)⁻¹ v)
  let R := (L (g * k)).filter fun v => 0 < lam (φ g⁻¹ v)
  have mP : ∀ v, v ∈ P ↔ (v ∈ M ∧ 0 < lam v ∧ lam (φ g⁻¹ v) < 0) ∧ lam (φ (g * k)⁻¹ v) < 0 :=
    fun v => by simp only [P, List.mem_filter, hLm, decide_eq_true_eq]
  have mS : ∀ v, v ∈ S ↔ (v ∈ M ∧ 0 < lam v ∧ lam (φ g⁻¹ v) < 0) ∧ 0 < lam (φ (g * k)⁻¹ v) :=
    fun v => by simp only [S, List.mem_filter, hLm, decide_eq_true_eq]
  have mR : ∀ v, v ∈ R ↔ (v ∈ M ∧ 0 < lam v ∧ lam (φ (g * k)⁻¹ v) < 0) ∧ 0 < lam (φ g⁻¹ v) :=
    fun v => by simp only [R, List.mem_filter, hLm, decide_eq_true_eq]
  have hne : ∀ x, ∀ v ∈ M, lam (φ x v) ≠ 0 := fun x v hv => h0 _ (hMφ x v hv)
  have e1 : L g = P ++ S := by
    refine List.Pairwise.eq_of_mem_iff (r := r) (hL g)
      (List.pairwise_append.2 ⟨(hL g).filter _, (hL g).filter _, ?_⟩) ?_
    · intro p hp q hq
      rw [mP] at hp
      rw [mS] at hq
      exact ord 1 g⁻¹ (g * k)⁻¹ p hp.1.1 q hq.1.1 (by rw [hone]; exact hp.1.2.1)
        (by rw [hone]; exact hq.1.2.1) hp.1.2.2 hq.1.2.2 (hp.2.trans hq.2)
    · intro v
      rw [List.mem_append, mP, mS, hLm, ← and_or_left]
      exact ⟨fun h => ⟨h, lt_or_gt_of_ne (hne _ v h.1)⟩, fun h => h.1⟩
  have e3 : L (g * k) = P ++ R := by
    refine List.Pairwise.eq_of_mem_iff (r := r) (hL _)
      (List.pairwise_append.2 ⟨(hL g).filter _, (hL _).filter _, ?_⟩) ?_
    · intro p hp q hq
      rw [mP] at hp
      rw [mR] at hq
      exact ord 1 (g * k)⁻¹ g⁻¹ p hp.1.1 q hq.1.1 (by rw [hone]; exact hp.1.2.1)
        (by rw [hone]; exact hq.1.2.1) hp.2 hq.1.2.2 (hp.1.2.2.trans hq.2)
    · intro v
      rw [List.mem_append, mP, mR, hLm]
      constructor
      · intro h
        rcases lt_or_gt_of_ne (hne g⁻¹ v h.1) with h' | h'
        · exact Or.inl ⟨⟨h.1, h.2.1, h'⟩, h.2.2⟩
        · exact Or.inr ⟨h, h'⟩
      · rintro (h | h)
        · exact ⟨h.1.1, h.1.2.1, h.2⟩
        · exact h.1
  have e2 : (L k).map (φ g) = (S.map Neg.neg).reverse ++ R := by
    refine List.Pairwise.eq_of_mem_iff (r := r) ?_
      (List.pairwise_append.2 ⟨?_, (hL _).filter _, ?_⟩) ?_
    · refine List.pairwise_map.2 ((hL k).imp fun {v w} h x => ?_)
      have := h (x * g)
      rwa [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at this
    · refine List.pairwise_reverse.2 (List.pairwise_map.2 (((hL g).filter _).imp fun {v w} h x => ?_))
      rw [hφ, hφ, hneg, hneg]
      exact neg_lt_neg (h x)
    · intro p hp q hq
      rw [List.mem_reverse, List.mem_map] at hp
      obtain ⟨p, hp, rfl⟩ := hp
      rw [mS] at hp
      rw [mR] at hq
      refine ord g⁻¹ (g * k)⁻¹ 1 _ (hM p hp.1.1) q hq.1.1 ?_ hq.2 ?_ hq.1.2.2 ?_
      · rw [hφ, hneg]; exact neg_pos.2 hp.1.2.2
      · rw [hφ, hneg]; exact neg_lt_zero.2 hp.2
      · rw [hone, hone, hneg]; exact (neg_lt_zero.2 hp.1.2.1).trans hq.1.2.1
    · intro v
      have m1 : v ∈ (L k).map (φ g) ↔ v ∈ M ∧ 0 < lam (φ g⁻¹ v) ∧ lam (φ (g * k)⁻¹ v) < 0 := by
        rw [List.mem_map, hcomp]
        constructor
        · rintro ⟨w, hw, rfl⟩
          rw [hLm] at hw
          rw [hcancel']
          exact ⟨hMφ g w hw.1, hw.2⟩
        · intro h
          exact ⟨φ g⁻¹ v, (hLm k _).2 ⟨hMφ _ v h.1, h.2⟩, hcancel g v⟩
      have m2 : v ∈ (S.map Neg.neg).reverse ↔
          v ∈ M ∧ lam v < 0 ∧ 0 < lam (φ g⁻¹ v) ∧ lam (φ (g * k)⁻¹ v) < 0 := by
        rw [List.mem_reverse, List.mem_map]
        constructor
        · rintro ⟨w, hw, rfl⟩
          rw [mS] at hw
          rw [hφ, hφ, hneg, hneg, hneg]
          exact ⟨hM w hw.1.1, neg_lt_zero.2 hw.1.2.1, neg_pos.2 hw.1.2.2, neg_lt_zero.2 hw.2⟩
        · intro h
          refine ⟨-v, (mS _).2 ?_, neg_neg v⟩
          rw [hφ, hφ, hneg, hneg, hneg]
          exact ⟨⟨hM v h.1, neg_pos.2 h.2.1, neg_lt_zero.2 h.2.2.1⟩, neg_pos.2 h.2.2.2⟩
      rw [List.mem_append, m1, m2, mR]
      constructor
      · intro h
        rcases lt_or_gt_of_ne (h0 v h.1) with h' | h'
        · exact Or.inl ⟨h.1, h', h.2⟩
        · exact Or.inr ⟨⟨h.1, h', h.2.2⟩, h.2.1⟩
      · rintro (h | h)
        · exact ⟨h.1, h.2.2⟩
        · exact ⟨h.1.1, h.2, h.1.2.2⟩
  have c2 : ((L k).map κ).prod = (((L k).map (φ g)).map κ).prod := by
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun v hv => (hκ g v ((hLm k v).1 hv).1).symm
  have cS : (((S.map Neg.neg).reverse).map κ).prod = ((S.map κ).prod)⁻¹ := by
    rw [List.prod_inv_reverse, List.map_reverse, List.map_map, List.map_map]
    congr 2
    exact List.map_congr_left fun v hv => hκn v ((mS v).1 hv).1.1
  change ((L (g * k)).map κ).prod = ((L g).map κ).prod * ((L k).map κ).prod
  rw [c2, e2, e3, e1, List.map_append, List.map_append, List.map_append, List.prod_append,
    List.prod_append, List.prod_append, cS]
  group

/-- First colour class. -/
def cA : Q := ⟨0, 1, 4, 1⟩

/-- Second colour class. -/
def cB : Q := ⟨0, 5, 0, 5⟩

/-- Congruence modulo 8. -/
def C (c v : Q) : Prop :=
  (8 : ℤ) ∣ v.re - c.re ∧ (8 : ℤ) ∣ v.imI - c.imI ∧ (8 : ℤ) ∣ v.imJ - c.imJ ∧ (8 : ℤ) ∣ v.imK - c.imK

instance (c v : Q) : Decidable (C c v) := by unfold C; infer_instance

lemma C_iff (c v : Q) : C c v ↔ ∃ r : Q, v = c + (8 : ℤ) • r := by
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, ⟨w, hw⟩⟩
    refine ⟨⟨x, y, z, w⟩, ?_⟩
    ext <;> simp <;> omega
  · rintro ⟨r, rfl⟩
    refine ⟨⟨r.re, ?_⟩, ⟨r.imI, ?_⟩, ⟨r.imJ, ?_⟩, ⟨r.imK, ?_⟩⟩
    · change c.re + 8 * r.re - c.re = 8 * r.re
      ring
    · change c.imI + 8 * r.imI - c.imI = 8 * r.imI
      ring
    · change c.imJ + 8 * r.imJ - c.imJ = 8 * r.imJ
      ring
    · change c.imK + 8 * r.imK - c.imK = 8 * r.imK
      ring

lemma act_add (u : Qˣ) (v w : Q) : act u (v + w) = act u v + act u w := by
  simp only [act_apply, mul_add, add_mul]

lemma act_neg (u : Qˣ) (v : Q) : act u (-v) = -act u v := by
  simp only [act_apply, mul_neg, neg_mul]

lemma act_lin (u : Qˣ) (v w : Q) : act u (v + (8 : ℤ) • w) = act u v + (8 : ℤ) • act u w := by
  simp only [act_apply, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]

lemma C_act {u : Qˣ} {c v : Q} (hu : C c (act u c)) (hv : C c v) : C c (act u v) := by
  rw [C_iff] at hu hv ⊢
  obtain ⟨r, hr⟩ := hu
  obtain ⟨s, rfl⟩ := hv
  exact ⟨r + act u s, by rw [act_lin, hr, smul_add, add_assoc]⟩

lemma C_inv {u : Qˣ} {c : Q} (hu : C c (act u c)) : C c (act u⁻¹ c) := by
  rw [C_iff] at hu ⊢
  obtain ⟨r, hr⟩ := hu
  refine ⟨act u⁻¹ (-r), ?_⟩
  have h : c = act u c + (8 : ℤ) • (-r) := by rw [hr, smul_neg]; abel
  conv_lhs => rw [h]
  rw [act_lin, act_inv_act]

/-- Units of norm 1 which fix both colour classes modulo 8. -/
def Γ : Subgroup Qˣ where
  carrier := {u | nm (u : Q) = 1 ∧ C cA (act u cA) ∧ C cB (act u cB)}
  one_mem' := by
    refine ⟨by simp [nm], ?_, ?_⟩ <;> rw [map_one, Equiv.Perm.one_apply] <;> decide
  mul_mem' := by
    rintro u v ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    refine ⟨by rw [Units.val_mul, nm_mul, h1, k1, one_mul], ?_, ?_⟩
    · rw [map_mul, Equiv.Perm.mul_apply]
      exact C_act h2 k2
    · rw [map_mul, Equiv.Perm.mul_apply]
      exact C_act h3 k3
  inv_mem' := by
    rintro u ⟨h1, h2, h3⟩
    refine ⟨?_, C_inv h2, C_inv h3⟩
    have h : nm (u : Q) * nm (↑u⁻¹ : Q) = 1 := by
      rw [← nm_mul, Units.mul_inv]
      simp [nm]
    rwa [h1, one_mul] at h

lemma mem_Γ_of {u : Qˣ} (hn : nm (u : Q) = 1) {δ : Q} (h : (u : Q) = 1 + (8 : ℤ) • δ) : u ∈ Γ := by
  have key : ∀ c : Q, C c (act u c) := fun c => by
    rw [C_iff]
    refine ⟨δ * c + c * star δ + (8 : ℤ) • (δ * c * star δ), ?_⟩
    rw [act_apply, h, star_add, star_one, QuaternionAlgebra.star_smul']
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add]
    abel
  exact ⟨hn, key _, key _⟩

/-- Coloured oriented walls. -/
def M : Set Q := {v | v.re = 0 ∧ nm v = -2 ∧ (C cA v ∨ C cA (-v) ∨ C cB v ∨ C cB (-v))}

/-- The colour of an oriented wall. -/
def κ (v : Q) : FreeGroup Bool :=
  if C cA v then FreeGroup.of true else if C cA (-v) then (FreeGroup.of true)⁻¹
  else if C cB v then FreeGroup.of false else if C cB (-v) then (FreeGroup.of false)⁻¹ else 1

lemma not_C_neg {c v : Q} (hc : c = cA ∨ c = cB) (h : C c v) : ¬ C c (-v) := by
  rintro ⟨-, h2, -, -⟩
  obtain ⟨-, h1, -, -⟩ := h
  rw [QuaternionAlgebra.imI_neg] at h2
  rcases hc with rfl | rfl <;> simp only [cA, cB] at h1 h2 <;> omega

lemma κ_neg {v : Q} : κ (-v) = (κ v)⁻¹ := by
  unfold κ
  rw [neg_neg]
  by_cases h1 : C cA v
  · simp [h1, not_C_neg (Or.inl rfl) h1]
  · by_cases h2 : C cA (-v)
    · simp [h1, h2]
    · by_cases h3 : C cB v
      · simp [h1, h2, h3, not_C_neg (Or.inr rfl) h3]
      · by_cases h4 : C cB (-v) <;> simp [h1, h2, h3, h4]

lemma C_act_iff {u : Qˣ} {c v : Q} (hu : C c (act u c)) : C c (act u v) ↔ C c v := by
  refine ⟨fun h => ?_, C_act hu⟩
  have := C_act (C_inv hu) h
  rwa [act_inv_act] at this

lemma κ_act {u : Qˣ} (hu : u ∈ Γ) (v : Q) : κ (act u v) = κ v := by
  unfold κ
  simp only [← act_neg, C_act_iff hu.2.1, C_act_iff hu.2.2]

lemma M_act {u : Qˣ} (hu : u ∈ Γ) {v : Q} (hv : v ∈ M) : act u v ∈ M := by
  obtain ⟨h0, h1, h2⟩ := hv
  refine ⟨by rw [re_act, h0, zero_mul], by rw [nm_act, h1], ?_⟩
  simpa only [← act_neg, C_act_iff hu.2.1, C_act_iff hu.2.2] using h2

lemma M_neg {v : Q} (hv : v ∈ M) : -v ∈ M := by
  obtain ⟨h0, h1, h2⟩ := hv
  refine ⟨by rw [QuaternionAlgebra.re_neg, h0, neg_zero], ?_, by rw [neg_neg]; tauto⟩
  rw [← h1]
  simp only [nm, QuaternionAlgebra.re_neg, QuaternionAlgebra.imI_neg, QuaternionAlgebra.imJ_neg,
    QuaternionAlgebra.imK_neg]
  ring

lemma M_form {v : Q} (hv : v ∈ M) : ∃ s p q r : ℤ, (s = 1 ∨ s = -1) ∧
    v.imI = s + 4 * p ∧ v.imJ = 4 * q ∧ v.imK = s + 4 * r := by
  obtain ⟨-, -, h⟩ := hv
  simp only [C, cA, cB, QuaternionAlgebra.imI_neg, QuaternionAlgebra.imJ_neg,
    QuaternionAlgebra.imK_neg] at h
  have : (∃ p q r : ℤ, v.imI = 1 + 4 * p ∧ v.imJ = 4 * q ∧ v.imK = 1 + 4 * r) ∨
      (∃ p q r : ℤ, v.imI = -1 + 4 * p ∧ v.imJ = 4 * q ∧ v.imK = -1 + 4 * r) := by
    rcases h with ⟨-, h1, h2, h3⟩ | ⟨-, h1, h2, h3⟩ | ⟨-, h1, h2, h3⟩ | ⟨-, h1, h2, h3⟩
    · exact Or.inl ⟨(v.imI - 1) / 4, v.imJ / 4, (v.imK - 1) / 4, by omega, by omega, by omega⟩
    · exact Or.inr ⟨(v.imI + 1) / 4, v.imJ / 4, (v.imK + 1) / 4, by omega, by omega, by omega⟩
    · exact Or.inl ⟨(v.imI - 1) / 4, v.imJ / 4, (v.imK - 1) / 4, by omega, by omega, by omega⟩
    · exact Or.inr ⟨(v.imI + 1) / 4, v.imJ / 4, (v.imK + 1) / 4, by omega, by omega, by omega⟩
  rcases this with ⟨p, q, r, h⟩ | ⟨p, q, r, h⟩
  · exact ⟨1, p, q, r, Or.inl rfl, h⟩
  · exact ⟨-1, p, q, r, Or.inr rfl, h⟩

lemma M_eq {v : Q} (hv : v ∈ M) : v.imI ^ 2 - 3 * v.imJ ^ 2 - 3 * v.imK ^ 2 = -2 := by
  have := hv.2.1
  simp only [nm, hv.1] at this
  linarith

/-- The size of a unit. -/
def sz (u : Q) : ℤ := u.re ^ 2 + u.imI ^ 2 + 3 * u.imJ ^ 2 + 3 * u.imK ^ 2

lemma sz_pos (u : Qˣ) : 0 < sz u := by
  have h : 0 ≤ sz u := by unfold sz; positivity
  refine lt_of_le_of_ne h fun h => ?_
  have h1 := nm_unit u
  unfold sz at h
  unfold nm at h1
  have h2 : (u : Q).re ^ 2 + (u : Q).imI ^ 2 = 0 := by nlinarith [sq_nonneg (u : Q).re, sq_nonneg (u : Q).imI, sq_nonneg (u : Q).imJ, sq_nonneg (u : Q).imK]
  have h3 : 3 * (u : Q).imJ ^ 2 + 3 * (u : Q).imK ^ 2 = 0 := by linarith
  rcases h1 with h1 | h1 <;> linarith

lemma sz_eq (u : Qˣ) : 3 * sz u ^ 2 = 3
    + (6 * ((u : Q).re * (u : Q).imK - (u : Q).imI * (u : Q).imJ)) ^ 2
    + (-6 * ((u : Q).re * (u : Q).imJ + (u : Q).imI * (u : Q).imK)) ^ 2 := by
  have hn : nm (u : Q) ^ 2 = 1 := by rcases nm_unit u with h | h <;> rw [h] <;> norm_num
  unfold nm at hn
  unfold sz
  linear_combination 3 * hn

lemma cone_aux {a b c x y z : ℤ} (ha : 0 < a) (h : 3 * a ^ 2 = 3 + b ^ 2 + c ^ 2)
    (hn : 3 * y ^ 2 + 3 * z ^ 2 ≤ x ^ 2) (hx : 0 < x) : 0 < a * x + b * y + c * z := by
  by_contra hneg
  have h1 : (a * x) ^ 2 ≤ (b * y + c * z) ^ 2 := by
    have := mul_pos ha hx
    rw [← neg_sq (b * y + c * z)]
    exact sq_le_sq' (by linarith) (by linarith)
  have h2 : (b * y + c * z) ^ 2 ≤ (b ^ 2 + c ^ 2) * (y ^ 2 + z ^ 2) := by
    nlinarith [sq_nonneg (b * z - c * y)]
  have h3 : (b ^ 2 + c ^ 2) * (3 * y ^ 2 + 3 * z ^ 2) ≤ (b ^ 2 + c ^ 2) * x ^ 2 :=
    mul_le_mul_of_nonneg_left hn (by positivity)
  have h4 : 0 < x ^ 2 := by positivity
  have h5 : b ^ 2 + c ^ 2 = 3 * a ^ 2 - 3 := by linarith
  rw [h5] at h2 h3
  nlinarith

/-- Units preserve the future cone. -/
lemma cone (u : Qˣ) {n : Q} (h0 : n.re = 0) (hn : 3 * n.imJ ^ 2 + 3 * n.imK ^ 2 ≤ n.imI ^ 2)
    (hx : 0 < n.imI) : 0 < (act u n).imI := by
  rw [imI_act u n h0]
  exact cone_aux (sz_pos u) (sz_eq u) hn hx

/-- Two walls crossed by the same path are nested. -/
lemma nested (g : Qˣ) {v w : Q} (hv : v ∈ M) (hw : w ∈ M) (v0 : 0 < v.imI) (w0 : 0 < w.imI)
    (v1 : (act g v).imI < 0) (w1 : (act g w).imI < 0) :
    v = w ∨ (∀ h : Γ, (act h v).imI < (act h w).imI) ∨
      (∀ h : Γ, (act h w).imI < (act h v).imI) := by
  have ev := M_eq hv
  have ew := M_eq hw
  have hB : v.imI * w.imI - 3 * v.imJ * w.imJ - 3 * v.imK * w.imK ≤ -2 ∨
      2 ≤ v.imI * w.imI - 3 * v.imJ * w.imJ - 3 * v.imK * w.imK := by
    obtain ⟨s, p, q, r, hs, e1, e2, e3⟩ := M_form hv
    obtain ⟨s', p', q', r', hs', f1, f2, f3⟩ := M_form hw
    have : ∃ m : ℤ, v.imI * w.imI - 3 * v.imJ * w.imJ - 3 * v.imK * w.imK = 2 + 4 * m := by
      rw [e1, e2, e3, f1, f2, f3]
      rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
      · exact ⟨-1 + p' + p + 4 * p * p' - 12 * q * q' - 3 * r' - 3 * r - 12 * r * r', by ring⟩
      · exact ⟨p' - p + 4 * p * p' - 12 * q * q' - 3 * r' + 3 * r - 12 * r * r', by ring⟩
      · exact ⟨-p' + p + 4 * p * p' - 12 * q * q' + 3 * r' - 3 * r - 12 * r * r', by ring⟩
      · exact ⟨-1 - p' - p + 4 * p * p' - 12 * q * q' + 3 * r' + 3 * r - 12 * r * r', by ring⟩
    obtain ⟨m, hm⟩ := this
    omega
  have key : ∀ v w : Q, v.re = 0 → w.re = 0 → 3 * (w.imJ - v.imJ) ^ 2 + 3 * (w.imK - v.imK) ^ 2 ≤
      (w.imI - v.imI) ^ 2 → v.imI < w.imI → ∀ h : Γ, (act h v).imI < (act h w).imI := by
    intro v w h1 h2 h3 h4 h
    have := cone (h : Qˣ) (n := w + -v) (by simp [h1, h2]) (by simpa [← sub_eq_add_neg] using h3)
      (by simpa [← sub_eq_add_neg] using h4)
    rw [act_add, act_neg, QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_neg] at this
    linarith
  rcases hB with hB | hB
  · have hle : 3 * (w.imJ - v.imJ) ^ 2 + 3 * (w.imK - v.imK) ^ 2 ≤ (w.imI - v.imI) ^ 2 := by
      nlinarith
    rcases lt_trichotomy v.imI w.imI with h | h | h
    · exact Or.inr (Or.inl (key v w hv.1 hw.1 hle h))
    · left
      rw [h, sub_self] at hle
      have hJ : w.imJ - v.imJ = 0 := by nlinarith [sq_nonneg (w.imJ - v.imJ), sq_nonneg (w.imK - v.imK)]
      have hK : w.imK - v.imK = 0 := by nlinarith [sq_nonneg (w.imJ - v.imJ), sq_nonneg (w.imK - v.imK)]
      ext
      · rw [hv.1, hw.1]
      · exact h
      · linarith
      · linarith
    · exact Or.inr (Or.inr (key w v hw.1 hv.1 (by nlinarith) h))
  · exfalso
    have := cone g (n := v + w) (by simp [hv.1, hw.1])
      (by simp only [QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
            QuaternionAlgebra.imK_add]; nlinarith)
      (by rw [QuaternionAlgebra.imI_add]; linarith)
    rw [act_add, QuaternionAlgebra.imI_add] at this
    linarith

lemma crossed_bound (u : Qˣ) {v : Q} (hv : v ∈ M) (h0 : 0 < v.imI) (h1 : (act u v).imI < 0) :
    v.imI ^ 2 ≤ 2 * sz u ^ 2 - 2 := by
  rw [imI_act u v hv.1] at h1
  exact cross_bound (sz_pos u) (sz_eq u) (M_eq hv) (Or.inr ⟨h1.le, h0⟩)

lemma finite_crossed (u : Qˣ) : {v | v ∈ M ∧ 0 < v.imI ∧ (act u v).imI < 0}.Finite := by
  have hI := Set.finite_Icc (-(2 * sz u ^ 2)) (2 * sz u ^ 2)
  refine ((hI.prod (hI.prod hI)).image fun p => (⟨0, p.1, p.2.1, p.2.2⟩ : Q)).subset ?_
  rintro w ⟨hW, h0, h1⟩
  have hx := crossed_bound u hW h0 h1
  have hw2 := M_eq hW
  have key : ∀ t : ℤ, t ^ 2 ≤ 2 * sz u ^ 2 → t ∈ Set.Icc (-(2 * sz u ^ 2)) (2 * sz u ^ 2) := by
    intro t ht
    constructor <;> nlinarith [sq_nonneg (t - 1), sq_nonneg (t + 1), sq_nonneg t]
  refine ⟨(w.imI, w.imJ, w.imK), ⟨key _ (by linarith), key _ ?_, key _ ?_⟩, ?_⟩
  · nlinarith [sq_nonneg w.imK, sq_nonneg w.imJ]
  · nlinarith [sq_nonneg w.imK, sq_nonneg w.imJ]
  · ext <;> simp [hW.1]

/-- The unit `5 - 6i - 4j - 2k`. -/
def g₁ : Γ := ⟨⟨⟨5, -6, -4, -2⟩, ⟨5, 6, 4, 2⟩, by ext <;> simp, by ext <;> simp⟩,
  by decide, by decide, by decide⟩

/-- The unit `-7 - 4j`. -/
def g₂ : Γ := ⟨⟨⟨-7, 0, -4, 0⟩, ⟨-7, 0, 4, 0⟩, by ext <;> simp, by ext <;> simp⟩,
  by decide, by decide, by decide⟩

/-- A finite search: the only coloured wall crossed is `t`. -/
lemma only_wall (g : Γ) (A B D : ℤ) (t : Q) (ht : t ∈ M ∧ 0 < t.imI ∧ (act (g⁻¹ : Γ) t).imI < 0)
    (hA : sz ((g⁻¹ : Γ) : Qˣ) = A) (hA0 : 0 < A) (hA1 : A ≤ 121)
    (hB : 6 * ((((g⁻¹ : Γ) : Qˣ) : Q).re * (((g⁻¹ : Γ) : Qˣ) : Q).imK
      - (((g⁻¹ : Γ) : Qˣ) : Q).imI * (((g⁻¹ : Γ) : Qˣ) : Q).imJ) = B)
    (hD : -6 * ((((g⁻¹ : Γ) : Qˣ) : Q).re * (((g⁻¹ : Γ) : Qˣ) : Q).imJ
      + (((g⁻¹ : Γ) : Qˣ) : Q).imI * (((g⁻¹ : Γ) : Qˣ) : Q).imK) = D)
    (hdec : ∀ q ∈ Finset.Icc (-25 : ℤ) 25, ∀ z ∈ Finset.Icc (-99 : ℤ) 99,
      B * (4 * q) + D * z < 0 →
      A ^ 2 * (3 * (4 * q) ^ 2 + 3 * z ^ 2 - 2) < (B * (4 * q) + D * z) ^ 2 →
      ∀ x ∈ Finset.Icc (1 : ℤ) 171, x ^ 2 = 3 * (4 * q) ^ 2 + 3 * z ^ 2 - 2 →
        (C cA ⟨0, x, 4 * q, z⟩ ∨ C cA (-⟨0, x, 4 * q, z⟩) ∨ C cB ⟨0, x, 4 * q, z⟩ ∨
          C cB (-⟨0, x, 4 * q, z⟩)) → x = t.imI ∧ 4 * q = t.imJ ∧ z = t.imK) :
    ∀ v, v ∈ [t] ↔ v ∈ M ∧ 0 < v.imI ∧ (act (g⁻¹ : Γ) v).imI < 0 := by
  intro v
  rw [List.mem_singleton]
  refine ⟨fun h => h ▸ ht, fun ⟨hv, h0, h1⟩ => ?_⟩
  have hx := crossed_bound _ hv h0 h1
  have he := M_eq hv
  rw [imI_act _ v hv.1, hB, hD] at h1
  change sz ((g⁻¹ : Γ) : Qˣ) * _ + _ + _ < 0 at h1
  rw [hA] at h1 hx
  obtain ⟨s, p, q, r, hs, e1, e2, e3⟩ := M_form hv
  have hx' : v.imI ^ 2 ≤ 29280 := by nlinarith
  rw [e2] at h1 he
  have hAx : 0 < A * v.imI := mul_pos hA0 h0
  have h2 : B * (4 * q) + D * v.imK < 0 := by linarith
  have h3 : A ^ 2 * (3 * (4 * q) ^ 2 + 3 * v.imK ^ 2 - 2) < (B * (4 * q) + D * v.imK) ^ 2 := by
    have e : 3 * (4 * q) ^ 2 + 3 * v.imK ^ 2 - 2 = v.imI ^ 2 := by linarith
    rw [e, ← mul_pow, ← neg_sq (B * (4 * q) + D * v.imK)]
    exact pow_lt_pow_left₀ (by linarith) hAx.le two_ne_zero
  have hv' : v = ⟨0, v.imI, 4 * q, v.imK⟩ := by ext <;> simp [hv.1, e2]
  have hc := hv.2.2
  rw [hv'] at hc
  obtain ⟨t1, t2, t3⟩ := hdec q (Finset.mem_Icc.2 ⟨by nlinarith [sq_nonneg v.imK], by nlinarith [sq_nonneg v.imK]⟩)
    v.imK (Finset.mem_Icc.2 ⟨by nlinarith [sq_nonneg q], by nlinarith [sq_nonneg q]⟩) h2 h3
    v.imI (Finset.mem_Icc.2 ⟨by linarith, by nlinarith⟩) (by linarith) hc
  ext
  · rw [hv.1, ht.1.1]
  · exact t1
  · rw [e2, t2]
  · exact t3

instance (v : Q) : Decidable (v ∈ M) := by
  unfold M
  rw [Set.mem_ofPred_eq]
  infer_instance

/-- The ordered count, with the two free generators in the image. -/
theorem exists_hom : ∃ ρ : Γ →* FreeGroup Bool,
    ρ g₁ = FreeGroup.of true ∧ ρ g₂ = FreeGroup.of false := by
  obtain ⟨ρ, hρ⟩ := ordered_hom (act.comp Γ.subtype) (fun v => v.imI) M κ
    (fun v => QuaternionAlgebra.imI_neg v) (fun g v => act_neg g v) (fun v hv => M_neg hv)
    (fun g v hv => M_act g.2 hv)
    (fun v hv h => by obtain ⟨s, p, q, r, hs, e1, -, -⟩ := M_form hv; change v.imI = 0 at h; omega)
    (fun v _ => κ_neg) (fun g v _ => κ_act g.2 v)
    (fun g v hv w hw a1 a2 a3 a4 => nested g hv hw a1 a2 a3 a4) (fun g => finite_crossed g)
  refine ⟨ρ, ?_, ?_⟩
  · rw [hρ g₁ [⟨0, 17, 4, 9⟩] (List.pairwise_singleton _ _) (only_wall g₁ 121 (-84) (-192) _
      (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel))]
    rw [List.map_singleton, List.prod_singleton, κ, if_pos (by decide)]
  · rw [hρ g₂ [⟨0, 5, 0, -3⟩] (List.pairwise_singleton _ _) (only_wall g₂ 97 0 168 _
      (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel))]
    rw [List.map_singleton, List.prod_singleton, κ, if_neg (by decide), if_neg (by decide),
      if_pos (by decide)]


/-- The parametrisation `(m, u) ↦ 2 ^ m ρ(u)` of the lattice. -/
noncomputable def ψ : Multiplicative ℤ × Γ →* G :=
  τ.noncommCoprod ((Units.map ρ).comp Γ.subtype) fun m u => Units.ext <| by
    rw [Units.val_mul, Units.val_mul, τ_val]
    exact Algebra.commutes _ _

lemma ψ_val (m : Multiplicative ℤ) (u : Γ) :
    (ψ (m, u) : Matrix (Fin 2) (Fin 2) ℝ)
      = ((2 : ℝ) ^ (Multiplicative.toAdd m)) • ρ (u : Qˣ) := by
  change ((τ m * Units.map ρ (u : Qˣ) : G) : Matrix (Fin 2) (Fin 2) ℝ) = _
  rw [Units.val_mul, τ_val, Algebra.smul_def]
  rfl

lemma ψ_near_one (m : Multiplicative ℤ) (u : Γ)
    (hd : |(ψ (m, u) : Matrix (Fin 2) (Fin 2) ℝ).det - 1| < 1 / 2)
    (he : ∀ i j, |(ψ (m, u) : Matrix (Fin 2) (Fin 2) ℝ) i j
      - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| < 1 / 2) : (m, u) = 1 := by
  rw [ψ_val, Matrix.det_smul, Fintype.card_fin, det_ρ, abs_lt] at hd
  have hm : Multiplicative.toAdd m = 0 := by
    have hn : (nm (u : Qˣ) : ℝ) = 1 := by
      rcases nm_unit (u : Qˣ) with h | h
      · rw [h]; norm_num
      · rw [h] at hd
        push_cast at hd
        nlinarith [sq_nonneg ((2 : ℝ) ^ (Multiplicative.toAdd m))]
    rw [hn] at hd
    have h0 : (0 : ℝ) < (2 : ℝ) ^ (Multiplicative.toAdd m) := by positivity
    rcases lt_trichotomy (Multiplicative.toAdd m) 0 with h | h | h
    · have : (2 : ℝ) ^ (Multiplicative.toAdd m) ≤ 2 ^ (-1 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      norm_num at this
      nlinarith
    · exact h
    · have : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ (Multiplicative.toAdd m) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      norm_num at this
      nlinarith
  have he' : ∀ i j, |ρ (u : Qˣ) i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| < 1 / 2 := by
    intro i j
    have := he i j
    rwa [ψ_val, hm, zpow_zero, one_smul] at this
  have e00 := he' 0 0
  have e01 := he' 0 1
  have e10 := he' 1 0
  have e11 := he' 1 1
  simp only [ρ_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero,
    not_false_eq_true, Matrix.one_apply_ne, abs_lt] at e00 e01 e10 e11
  have h3 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
  have small : ∀ n : ℤ, -(1 / 2) < √3 * (n : ℝ) → √3 * (n : ℝ) < 1 / 2 → n = 0 := by
    intro n h1 h2
    have a1 : (-1 : ℝ) < n := by nlinarith
    have a2 : (n : ℝ) < 1 := by nlinarith
    have b1 : (-1 : ℤ) < n := by exact_mod_cast a1
    have b2 : n < 1 := by exact_mod_cast a2
    omega
  have hJ : ((u : Qˣ) : Q).imJ = 0 := small _ (by linarith [e00.1, e11.2]) (by linarith [e00.2, e11.1])
  have hK : ((u : Qˣ) : Q).imK = 0 := small _ (by linarith [e01.1, e10.1]) (by linarith [e01.2, e10.2])
  have hR : ((u : Qˣ) : Q).re = 1 := by
    have a1 : (0 : ℝ) < ((u : Qˣ) : Q).re := by linarith [e00.1, e11.1]
    have a2 : (((u : Qˣ) : Q).re : ℝ) < 2 := by linarith [e00.2, e11.2]
    have b1 : (0 : ℤ) < ((u : Qˣ) : Q).re := by exact_mod_cast a1
    have b2 : ((u : Qˣ) : Q).re < 2 := by exact_mod_cast a2
    omega
  have hI : ((u : Qˣ) : Q).imI = 0 := by
    have a1 : (-1 : ℝ) < ((u : Qˣ) : Q).imI := by linarith [e01.2, e10.1]
    have a2 : (((u : Qˣ) : Q).imI : ℝ) < 1 := by linarith [e01.1, e10.2]
    have b1 : (-1 : ℤ) < ((u : Qˣ) : Q).imI := by exact_mod_cast a1
    have b2 : ((u : Qˣ) : Q).imI < 1 := by exact_mod_cast a2
    omega
  refine Prod.ext (Multiplicative.toAdd.injective hm) (Subtype.ext (Units.ext ?_))
  ext
  · simpa using hR
  · simpa using hI
  · simpa using hJ
  · simpa using hK

lemma ψ_injective : Function.Injective ψ := by
  rw [injective_iff_map_eq_one]
  rintro ⟨m, u⟩ h
  exact ψ_near_one m u (by rw [h]; simp) (by intro i j; rw [h]; simp)

/-- The lattice: all `2 ^ m ρ(u)` with `u` in the congruence group. -/
noncomputable def L : Subgroup G := ψ.range

theorem L_discrete : DiscreteTopology L := by
  let U : Set G := {g | |(g : Matrix (Fin 2) (Fin 2) ℝ).det - 1| < 1 / 2 ∧
    ∀ i j, |(g : Matrix (Fin 2) (Fin 2) ℝ) i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| < 1 / 2}
  have hU : IsOpen U := by
    have hv : Continuous fun g : G => (g : Matrix (Fin 2) (Fin 2) ℝ) := Units.continuous_val
    simp only [U, Set.ofPred_and, Set.ofPred_forall]
    refine (isOpen_lt ((hv.matrix_det.sub continuous_const).abs) continuous_const).inter ?_
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (((hv.matrix_elem i j).sub continuous_const).abs) continuous_const
  refine discreteTopology_of_isOpen_singleton_one ?_
  have : ({1} : Set L) = Subtype.val ⁻¹' U := by
    ext ⟨g, ⟨m, u⟩, hg⟩
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    constructor
    · intro h
      have h' : g = 1 := congrArg Subtype.val h
      subst h'
      simp [U]
    · intro h
      subst hg
      have := ψ_near_one m u h.1 h.2
      exact Subtype.ext (by simp only [this, map_one]; rfl)
  rw [this]
  exact hU.preimage continuous_subtype_val

/-- Finitely many elements represent all elements of bounded nonzero norm, up to the
congruence group. -/
lemma exists_reps : ∃ F : Set Q, F.Finite ∧ (∀ β ∈ F, nm β ≠ 0) ∧
    ∀ α : Q, nm α ≠ 0 → |nm α| < 32 → ∃ β ∈ F, ∃ u : Γ, α = ((u : Qˣ) : Q) * β := by
  obtain ⟨N, hN, hdvd⟩ : ∃ N : ℕ, 0 < N ∧ ∀ m : ℤ, m ≠ 0 → |m| < 32 → m ∣ N :=
    ⟨Nat.factorial 31, Nat.factorial_pos _, fun m h0 h1 => by
      rw [← Int.natAbs_dvd, Int.natCast_dvd_natCast]
      rw [abs_lt] at h1
      exact Nat.dvd_factorial (by omega) (by omega)⟩
  have : NeZero (8 * N) := ⟨by omega⟩
  let T : Set Q := {α | nm α ≠ 0 ∧ |nm α| < 32}
  let κ : Q → ℤ × ZMod (8 * N) × ZMod (8 * N) × ZMod (8 * N) × ZMod (8 * N) :=
    fun α => (nm α, (α.re : ZMod (8 * N)), (α.imI : ZMod (8 * N)), (α.imJ : ZMod (8 * N)),
      (α.imK : ZMod (8 * N)))
  have hfin : (κ '' T).Finite := by
    refine ((Set.finite_Icc (-32 : ℤ) 32).prod (Set.finite_univ)).subset ?_
    rintro _ ⟨α, ⟨_, h⟩, rfl⟩
    rw [abs_lt] at h
    exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, trivial⟩
  have : Nonempty Q := ⟨0⟩
  refine ⟨Function.invFunOn κ T '' (κ '' T), hfin.image _, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact (Function.invFunOn_pos hc).1.1
  · intro α h0 h1
    have hc : κ α ∈ κ '' T := ⟨α, ⟨h0, h1⟩, rfl⟩
    refine ⟨_, ⟨_, hc, rfl⟩, ?_⟩
    obtain ⟨⟨hb0, hb1⟩, hb⟩ := Function.invFunOn_pos hc
    set β := Function.invFunOn κ T (κ α)
    simp only [κ, Prod.mk.injEq, ZMod.intCast_eq_intCast_iff_dvd_sub] at hb
    obtain ⟨hn, hr, hi, hj, hk⟩ := hb
    obtain ⟨c, hc⟩ := hdvd (nm β) hb0 hb1
    push_cast at hr hi hj hk
    rw [hc] at hr hi hj hk
    obtain ⟨r, hr⟩ := hr
    obtain ⟨i, hi⟩ := hi
    obtain ⟨j, hj⟩ := hj
    obtain ⟨k, hk⟩ := hk
    let γ : Q := ⟨c * r, c * i, c * j, c * k⟩
    have hα : α = β + (8 * nm β) • γ := by
      ext <;> simp [γ] <;> linarith
    let u : Q := 1 + (8 : ℤ) • (γ * star β)
    have hu : u * β = α := by
      rw [hα]
      simp only [u, add_mul, one_mul, smul_mul_assoc, mul_assoc, star_mul_eq, mul_smul_comm,
        mul_one, mul_smul]
    have hnu : nm u = 1 := by
      have h := nm_mul u β
      rw [hu, ← hn] at h
      exact mul_right_cancel₀ hb0 (by rw [one_mul]; exact h.symm)
    let v : Qˣ := ⟨u, star u, by rw [mul_star_eq, hnu, one_smul], by rw [star_mul_eq, hnu, one_smul]⟩
    exact ⟨⟨v, mem_Γ_of hnu (δ := γ * star β) rfl⟩, hu.symm⟩

lemma exists_compact : ∃ K : Set G, IsCompact K ∧ ∀ g : G, ∃ l ∈ L, g * l ∈ K := by
  obtain ⟨F, hF, hF0, hrep⟩ := exists_reps
  obtain ⟨B, hB⟩ := ((hF.prod (Set.finite_univ (α := Fin 2 × Fin 2))).image
    fun p => |ρ (star p.1) p.2.1 p.2.2|).bddAbove
  have hB' : ∀ β ∈ F, ∀ i j, |ρ (star β) i j| ≤ B := fun β hβ i j =>
    hB ⟨(β, i, j), ⟨hβ, trivial⟩, rfl⟩
  refine ⟨_, isCompact_box (8 * B), fun g => ?_⟩
  have hdet : 0 < |(g : Matrix (Fin 2) (Fin 2) ℝ).det| :=
    abs_pos.2 ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hdet (by norm_num : (1 : ℝ) < 4)
  let a : Matrix (Fin 2) (Fin 2) ℝ := ((2 : ℝ) ^ (-n)) • (g : Matrix (Fin 2) (Fin 2) ℝ)
  have hadet : |a.det| = ((4 : ℝ) ^ n)⁻¹ * |(g : Matrix (Fin 2) (Fin 2) ℝ).det| := by
    rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_of_nonneg (by positivity)]
    congr 1
    rw [zpow_neg, inv_pow, ← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul]
    norm_num
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have ha1 : 1 ≤ |a.det| := by
    rw [hadet, inv_mul_eq_div, le_div_iff₀ h4]
    linarith
  have ha2 : |a.det| < 4 := by
    rw [hadet, inv_mul_eq_div, div_lt_iff₀ h4]
    rw [zpow_add_one₀ (by norm_num)] at hn2
    linarith
  obtain ⟨q, hq0, hq⟩ := exists_small a ha1 ha2
  have hnq := nm_ne_zero hq0
  have hnq2 : |nm q| < 32 := by
    have h1 : |a.det| * |(nm q : ℝ)| < 32 := by
      rw [← abs_mul, ← det_ρ, ← Matrix.det_mul, Matrix.det_fin_two]
      have e1 := mul_lt_mul'' (hq 0 0) (hq 1 1) (abs_nonneg _) (abs_nonneg _)
      have e2 := mul_lt_mul'' (hq 0 1) (hq 1 0) (abs_nonneg _) (abs_nonneg _)
      rw [← abs_mul] at e1 e2
      refine (abs_sub _ _).trans_lt ?_
      linarith
    have h2 : |(nm q : ℝ)| < 32 := by nlinarith [abs_nonneg (nm q : ℝ)]
    exact_mod_cast h2
  obtain ⟨β, hβ, u, hu⟩ := hrep q hnq hnq2
  refine ⟨ψ (Multiplicative.ofAdd (-n), u), ⟨_, rfl⟩, ?_⟩
  have hval : ((g * ψ (Multiplicative.ofAdd (-n), u) : G) : Matrix (Fin 2) (Fin 2) ℝ)
      = a * ρ (u : Qˣ) := by
    rw [Units.val_mul, ψ_val, toAdd_ofAdd, mul_smul_comm, smul_mul_assoc]
  have hinv : ((nm β : ℤ) : ℝ) • (a * ρ (u : Qˣ)) = (a * ρ q) * ρ (star β) := by
    have hs : ρ β * ρ (star β) = ((nm β : ℤ) : ℝ) • 1 := by
      rw [← map_mul, mul_star_eq, ρ_apply]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hu, map_mul, mul_assoc, mul_assoc, hs, mul_smul_comm, mul_smul_comm, mul_one]
  have hβ1 : (1 : ℝ) ≤ |((nm β : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (hF0 β hβ)
  refine ⟨fun i j => ?_, ?_⟩
  · rw [hval]
    have h1 : ((nm β : ℤ) : ℝ) * (a * ρ (u : Qˣ)) i j
        = (a * ρ q) i 0 * ρ (star β) 0 j + (a * ρ q) i 1 * ρ (star β) 1 j :=
      (congrFun (congrFun hinv i) j).trans (Matrix.mul_apply.trans (Fin.sum_univ_two _))
    have h2 : |((nm β : ℤ) : ℝ)| * |(a * ρ (u : Qˣ)) i j| ≤ 8 * B := by
      rw [← abs_mul, h1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have e1 := mul_le_mul (hq i 0).le (hB' β hβ 0 j) (abs_nonneg _) (by norm_num)
      have e2 := mul_le_mul (hq i 1).le (hB' β hβ 1 j) (abs_nonneg _) (by norm_num)
      linarith
    nlinarith [abs_nonneg ((a * ρ (u : Qˣ)) i j)]
  · rw [hval, Matrix.det_mul, det_ρ, abs_mul]
    have : |((nm ((u : Qˣ) : Q) : ℤ) : ℝ)| = 1 := by
      rcases nm_unit (u : Qˣ) with h | h <;> rw [h] <;> norm_num
    rw [this, mul_one]
    exact ha1

theorem quotient_compact : CompactSpace (G ⧸ L) := by
  obtain ⟨K, hK, hKL⟩ := exists_compact
  refine ⟨?_⟩
  have h : (Set.univ : Set (G ⧸ L)) = (QuotientGroup.mk : G → G ⧸ L) '' K := by
    symm
    rw [Set.eq_univ_iff_forall]
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨l, hl, hgl⟩ := hKL g
    exact ⟨g * l, hgl, (QuotientGroup.eq.2 (by simpa using hl)).symm⟩
  rw [h]
  exact hK.image QuotientGroup.continuous_mk

lemma det_pos (g : L) : 0 < Matrix.det ((g : G) : Matrix (Fin 2) (Fin 2) ℝ) := by
  obtain ⟨g, ⟨m, u⟩, rfl⟩ := g
  rw [ψ_val, Matrix.det_smul, det_ρ, u.2.1]
  positivity

/-- The lattice with its homomorphism onto the free group; the scalar 2 lies in the kernel. -/
theorem exists_free_lattice' : ∃ (L : Subgroup (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
    (ρ : L →* FreeGroup Bool), DiscreteTopology L ∧
      CompactSpace ((Matrix (Fin 2) (Fin 2) ℝ)ˣ ⧸ L) ∧
      (∀ g : L, 0 < Matrix.det ((g : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      Function.Surjective ρ ∧
      ∃ z : L, ((z : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) = (2 : ℝ) • 1 ∧
        ρ z = 1 := by
  obtain ⟨f, h1, h2⟩ := exists_hom
  let F : L →* FreeGroup Bool := (f.comp (MonoidHom.snd (Multiplicative ℤ) Γ)).comp
    (MonoidHom.ofInjective ψ_injective).symm.toMonoidHom
  have hF : ∀ x, F ⟨ψ x, ⟨x, rfl⟩⟩ = f x.2 := fun x => by
    have h : (MonoidHom.ofInjective ψ_injective).symm ⟨ψ x, ⟨x, rfl⟩⟩ = x := by
      rw [MulEquiv.symm_apply_eq]
      rfl
    change f ((MonoidHom.ofInjective ψ_injective).symm ⟨ψ x, ⟨x, rfl⟩⟩).2 = _
    rw [h]
  refine ⟨L, F, L_discrete, quotient_compact, det_pos, ?_,
    ⟨ψ (Multiplicative.ofAdd 1, 1), ⟨_, rfl⟩⟩, ?_, ?_⟩
  · rw [← MonoidHom.range_eq_top, ← top_le_iff, ← FreeGroup.closure_range_of,
      Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    cases x
    · exact ⟨_, (hF (1, g₂)).trans h2⟩
    · exact ⟨_, (hF (1, g₁)).trans h1⟩
  · change (ψ (Multiplicative.ofAdd 1, 1) : Matrix (Fin 2) (Fin 2) ℝ) = _
    rw [ψ_val, toAdd_ofAdd, zpow_one]
    change (2 : ℝ) • ρ 1 = _
    rw [map_one]
  · rw [hF]
    exact map_one f

theorem exists_free_lattice : ∃ (L : Subgroup (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
    (ρ : L →* FreeGroup Bool), DiscreteTopology L ∧
      CompactSpace ((Matrix (Fin 2) (Fin 2) ℝ)ˣ ⧸ L) ∧
      (∀ g : L, 0 < Matrix.det ((g : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      Function.Surjective ρ := by
  obtain ⟨L, ρ, h1, h2, h3, h4, -⟩ := exists_free_lattice'
  exact ⟨L, ρ, h1, h2, h3, h4⟩

end H6

namespace OMA.S_mo_454339

/-- `E` has a simply connected covering by `U` with a cocompact group `C` of deck transformations,
free at `x`, a surjection `ρ` of `C` onto the free group on two letters, and an element `s` whose
centralizer is the kernel of the exponent sum of one letter. -/
def HasFreeCover (E : Type) [TopologicalSpace E] : Prop :=
  ∃ (U : Type) (_ : TopologicalSpace U) (p : U → E) (C : Subgroup (U ≃ₜ U)) (x : U) (A : Set U)
    (ρ : C →* FreeGroup Bool) (s : C),
    T2Space U ∧ SecondCountableTopology U ∧ LocallyCompactSpace U ∧ SimplyConnectedSpace U ∧
    LocallyPathConnectedSpace U ∧ IsCoveringMap p ∧ Function.Surjective p ∧
    (∀ c ∈ C, ∀ y, p (c y) = p y) ∧ (∀ c ∈ C, c x = x → c = 1) ∧
    IsCompact A ∧ (∀ y, ∃ c ∈ C, ∃ z ∈ A, y = c z) ∧ Function.Surjective ρ ∧
    ∀ c : C, c * s = s * c ↔ Helper1.xExp (ρ c) = 1

end OMA.S_mo_454339

namespace OMA.S_mo_454339.H7

open Set Topology

section Lift

variable {G H V : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [T2Space H] [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [TopologicalSpace G] in
/-- Maps from a connected space into `H` which agree at a point and after a locally injective
homomorphism are equal. -/
theorem eq_of_hom_eq (π : H →* G) {O : Set H} (hO : O ∈ 𝓝 (1 : H)) (inj : InjOn π O) {T : Type*}
    [TopologicalSpace T] [PreconnectedSpace T] {f₁ f₂ : T → H} (h₁ : Continuous f₁)
    (h₂ : Continuous f₂) (he : ∀ t, π (f₁ t) = π (f₂ t)) (a : T) (ha : f₁ a = f₂ a) (t : T) :
    f₁ t = f₂ t := by
  have hcl : IsClosed {t | f₁ t = f₂ t} := isClosed_eq h₁ h₂
  have hop : IsOpen {t | f₁ t = f₂ t} := by
    rw [isOpen_iff_mem_nhds]
    intro b hb
    have hb' : f₁ b = f₂ b := hb
    have hc : Filter.Tendsto (fun t => (f₁ t)⁻¹ * f₂ t) (𝓝 b) (𝓝 1) := by
      have h : Continuous fun t => (f₁ t)⁻¹ * f₂ t := h₁.inv.mul h₂
      simpa [hb'] using h.tendsto b
    filter_upwards [hc hO] with t ht
    have h1 : π ((f₁ t)⁻¹ * f₂ t) = π 1 := by rw [map_mul, map_inv, he, inv_mul_cancel, map_one]
    exact inv_mul_eq_one.mp (inj ht (mem_of_mem_nhds hO) h1)
  have h3 : {t | f₁ t = f₂ t} = univ := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨a, ha⟩
  exact h3.ge (mem_univ t)

/-- An exponential map lifts along a locally injective homomorphism. -/
def liftExp (D : LieExp G V) (π : H →* G) {O : Set H} (hO : O ∈ 𝓝 (1 : H))
    (inj : InjOn π O) (e : V → H) (he : Continuous e) (h0 : e 0 = 1)
    (hπe : ∀ Y, π (e Y) = D.exp Y) (hπ : Continuous π) : LieExp H V where
  exp := e
  continuous_exp := he
  exp_add_smul := fun s t Y =>
    eq_of_hom_eq π hO inj (T := ℝ × ℝ) (f₁ := fun q => e ((q.1 + q.2) • Y))
      (f₂ := fun q => e (q.1 • Y) * e (q.2 • Y)) (by fun_prop) (by fun_prop)
      (fun q => by rw [map_mul, hπe, hπe, hπe, D.exp_add_smul]) (0, 0) (by simp [h0]) (s, t)
  Ad := D.Ad.comp π
  conj_exp := fun g Y =>
    eq_of_hom_eq π hO inj (T := V) (f₁ := fun Y => g * e Y * g⁻¹)
      (f₂ := fun Y => e (D.Ad (π g) Y)) (by fun_prop)
      (he.comp (D.Ad (π g)).continuous)
      (fun Y => by rw [map_mul, map_mul, map_inv, hπe, hπe, D.conj_exp]) 0 (by simp [h0]) Y
  ad := D.ad
  Ad_exp := fun Y => by
    rw [MonoidHom.comp_apply, hπe]
    exact D.Ad_exp Y
  injOn_exp := by
    obtain ⟨U, hU, h⟩ := D.injOn_exp
    refine ⟨U, hU, fun a ha b hb hab => h ha hb ?_⟩
    rw [← hπe, ← hπe, hab]
  map_nhds := by
    refine le_antisymm (h0 ▸ he.tendsto 0) fun S hS => ?_
    have hS' : e ⁻¹' (S ∩ O) ∈ 𝓝 (0 : V) :=
      Filter.inter_mem hS (he.continuousAt.preimage_mem_nhds (h0.symm ▸ hO))
    have h1 : D.exp '' (e ⁻¹' (S ∩ O)) ∈ 𝓝 (1 : G) := D.map_nhds ▸ Filter.image_mem_map hS'
    have h2 : π ⁻¹' (D.exp '' (e ⁻¹' (S ∩ O))) ∈ 𝓝 (1 : H) :=
      hπ.continuousAt.preimage_mem_nhds ((map_one π).symm ▸ h1)
    filter_upwards [h2, hO] with q hq hqO
    obtain ⟨Y, hY, hYq⟩ := hq
    have h3 : e Y = q := inj hY.2 hqO (by rw [hπe, hYq])
    exact h3 ▸ hY.1
  mu := D.mu
  mu_zero := D.mu_zero
  mu_deriv := D.mu_deriv
  exp_mu := by
    have h1 : ContinuousAt (fun p : V × V => e (D.mu p)) 0 :=
      he.continuousAt.comp D.mu_deriv.continuousAt
    have h2 : ContinuousAt (fun p : V × V => e p.1 * e p.2) 0 := by fun_prop
    have h3 := h1.preimage_mem_nhds (t := O) (by simpa [D.mu_zero, h0] using hO)
    have h4 := h2.preimage_mem_nhds (t := O) (by simpa [h0] using hO)
    filter_upwards [D.exp_mu, h3, h4] with p hp h5 h6
    exact inj h5 h6 (by rw [map_mul, hπe, hπe, hπe, hp])

end Lift

/-- The stabilizer of a point of a simply connected homogeneous space is contained in every
relatively open normal subgroup. -/
theorem stabilizer_le {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PreconnectedSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [MulAction.IsPretransitive G X] (x : X)
    (hopen : IsOpenMap fun g : G => g • x) (J₀ : Subgroup (MulAction.stabilizer G x)) [J₀.Normal]
    (N : Set G) (hN : N ∈ 𝓝 (1 : G))
    (hNJ : ∀ g (hg : g ∈ MulAction.stabilizer G x), g ∈ N → (⟨g, hg⟩ : MulAction.stabilizer G x) ∈ J₀) :
    J₀ = ⊤ := by
  let J := MulAction.stabilizer G x
  let M : Subgroup G := J₀.map J.subtype
  have hM : ∀ g : G, g ∈ M ↔ ∃ hg : g ∈ J, (⟨g, hg⟩ : J) ∈ J₀ := by
    intro g
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hg, h⟩
      exact ⟨⟨g, hg⟩, h, rfl⟩
  have hconj : ∀ (j : J) (m : G), m ∈ M → (j : G) * m * (j : G)⁻¹ ∈ M := by
    rintro j _ ⟨y, hy, rfl⟩
    exact ⟨j * y * j⁻¹, Subgroup.Normal.conj_mem inferInstance y hy j, rfl⟩
  let aJ : MulAction J (G ⧸ M) :=
    { smul := fun j => Quotient.map' (fun g => g * (j : G)⁻¹) (by
        intro a b hab
        rw [QuotientGroup.leftRel_apply] at hab ⊢
        have := hconj j _ hab
        convert this using 1
        group)
      one_smul := by
        rintro ⟨g⟩
        exact congrArg (QuotientGroup.mk (s := M)) (by simp)
      mul_smul := by
        rintro a b ⟨g⟩
        exact congrArg (QuotientGroup.mk (s := M)) (by simp [mul_assoc]) }
  have haJ : ∀ (j : J) (g : G), (MulAction.toPermHom J (G ⧸ M) j) (QuotientGroup.mk g)
      = QuotientGroup.mk (g * (j : G)⁻¹) := fun _ _ => rfl
  let φ : J ⧸ J₀ →* Equiv.Perm (G ⧸ M) := QuotientGroup.lift J₀ (MulAction.toPermHom J (G ⧸ M)) (by
    intro m hm
    ext ⟨g⟩
    refine QuotientGroup.eq.mpr ?_
    have : (m : G) ∈ M := ⟨m, hm, rfl⟩
    simpa using this)
  let aK : MulAction (J ⧸ J₀) (G ⧸ M) := MulAction.compHom _ φ
  have haK : ∀ (j : J) (g : G), (QuotientGroup.mk j : J ⧸ J₀) • (QuotientGroup.mk g : G ⧸ M)
      = QuotientGroup.mk (g * (j : G)⁻¹) := fun _ _ => rfl
  let f : G ⧸ M → X := Quotient.lift (fun g : G => g • x) (by
    intro a b hab
    have h1 : a⁻¹ * b ∈ M := QuotientGroup.leftRel_apply.mp hab
    obtain ⟨h2, -⟩ := (hM _).mp h1
    have h3 : (a⁻¹ * b) • x = x := h2
    rw [mul_smul, inv_smul_eq_iff] at h3
    exact h3.symm)
  have hf : ∀ g : G, f (QuotientGroup.mk g) = g • x := fun _ => rfl
  have hfc : Continuous f := by
    refine Continuous.quotient_lift (f := fun g : G => g • x) ?_ _
    exact continuous_id.smul continuous_const
  have hfs : Function.Surjective f := fun y => by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
    exact ⟨QuotientGroup.mk g, hg⟩
  have hfo : IsOpenMap f := by
    intro s hs
    have h1 : f '' s = (fun g : G => g • x) '' ((QuotientGroup.mk : G → G ⧸ M) ⁻¹' s) := by
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        exact ⟨g, hq, rfl⟩
      · rintro ⟨g, hg, rfl⟩
        exact ⟨QuotientGroup.mk g, hg, rfl⟩
    rw [h1]
    exact hopen _ (hs.preimage QuotientGroup.continuous_mk)
  have hcov : IsQuotientCoveringMap f (J ⧸ J₀) :=
    { toIsQuotientMap := hfo.isQuotientMap hfc hfs
      continuous_const_smul := by
        intro k
        obtain ⟨j, rfl⟩ := QuotientGroup.mk_surjective k
        refine Continuous.quotient_lift (f := fun g : G =>
          (QuotientGroup.mk (g * (j : G)⁻¹) : G ⧸ M)) ?_ _
        exact QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const)
      apply_eq_iff_mem_orbit := by
        intro a b
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
        rw [hf, hf]
        constructor
        · intro h
          have h1 : a⁻¹ * b ∈ J := by
            change (a⁻¹ * b) • x = x
            rw [mul_smul, ← h, inv_smul_smul]
          refine ⟨QuotientGroup.mk ⟨a⁻¹ * b, h1⟩, ?_⟩
          change (QuotientGroup.mk (⟨a⁻¹ * b, h1⟩ : J) : J ⧸ J₀) • (QuotientGroup.mk b : G ⧸ M) = _
          rw [haK]
          congr 1
          simp
        · rintro ⟨k, hk⟩
          obtain ⟨j, rfl⟩ := QuotientGroup.mk_surjective k
          have h1 : f ((QuotientGroup.mk j : J ⧸ J₀) • (QuotientGroup.mk b : G ⧸ M))
              = f (QuotientGroup.mk a) := congrArg f hk
          rw [haK, hf, hf, mul_smul] at h1
          have h2 : ((j⁻¹ : J) : G) • x = x := (j⁻¹).2
          rw [← h1]
          exact congrArg (b • ·) h2
      disjoint := by
        intro a
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
        have h1 : Filter.Tendsto (fun q : G × G => (a⁻¹ * q.1)⁻¹ * (a⁻¹ * q.2)) (𝓝 (a, a))
            (𝓝 1) := by
          have : Continuous (fun q : G × G => (a⁻¹ * q.1)⁻¹ * (a⁻¹ * q.2)) := by fun_prop
          simpa using this.tendsto (a, a)
        obtain ⟨S, hS, hSS⟩ := Filter.mem_prod_same_iff.mp (nhds_prod_eq (x := a) (y := a) ▸ h1 hN)
        refine ⟨QuotientGroup.mk '' S, QuotientGroup.isOpenMap_coe.image_mem_nhds hS, fun k => ?_⟩
        obtain ⟨j, rfl⟩ := QuotientGroup.mk_surjective k
        rintro ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, ⟨c, hc, hbc⟩⟩
        have h2 : (QuotientGroup.mk c : G ⧸ M) = QuotientGroup.mk (b * (j : G)⁻¹) := hbc
        have h3 : c⁻¹ * (b * (j : G)⁻¹) ∈ M := QuotientGroup.eq.mp h2
        obtain ⟨h4, -⟩ := (hM _).mp h3
        have h5 : c⁻¹ * b ∈ J := by
          have := J.mul_mem h4 j.2
          simpa [mul_assoc] using this
        have h6 : c⁻¹ * b ∈ N := by
          have : (a⁻¹ * c)⁻¹ * (a⁻¹ * b) ∈ N := hSS (mk_mem_prod hc hb)
          convert this using 1
          group
        have h7 : c⁻¹ * b ∈ M := (hM _).mpr ⟨h5, hNJ _ h5 h6⟩
        have h8 : ((j⁻¹ : J) : G) ∈ M := by
          have := M.mul_mem (M.inv_mem h7) h3
          convert this using 1
          simp [mul_assoc]
        obtain ⟨_, h9⟩ := (hM _).mp h8
        exact (QuotientGroup.eq_one_iff j).mpr (J₀.inv_mem_iff.mp h9) }
  have cov : IsCoveringMap f := hcov.isCoveringMap
  obtain ⟨s, ⟨hs1, hs2⟩, -⟩ := cov.existsUnique_continuousMap_lifts (ContinuousMap.id X) x
    (QuotientGroup.mk 1) (by rw [hf, one_smul]; rfl)
  have hconn : PreconnectedSpace (G ⧸ M) := by
    refine ⟨?_⟩
    rw [← (QuotientGroup.mk_surjective (s := M)).range_eq]
    exact isPreconnected_range QuotientGroup.continuous_mk
  have h1 : (s ∘ f : G ⧸ M → G ⧸ M) = id := by
    refine cov.eq_of_comp_eq (s.continuous.comp hfc) continuous_id ?_ (QuotientGroup.mk 1) ?_
    · rw [← Function.comp_assoc, hs2]
      rfl
    · change s (f _) = _
      rw [hf, one_smul, hs1]
      rfl
  rw [eq_top_iff]
  rintro j -
  have h2 : f (QuotientGroup.mk (j : G)) = f (QuotientGroup.mk 1) := by
    rw [hf, hf, one_smul]
    exact j.2
  have h3 : (QuotientGroup.mk 1 : G ⧸ M) = QuotientGroup.mk (j : G) :=
    (congr_fun h1 _).symm.trans ((congrArg s h2.symm).trans (congr_fun h1 _))
  have h4 : (1 : G)⁻¹ * (j : G) ∈ M := QuotientGroup.eq.mp h3
  rw [inv_one, one_mul] at h4
  exact ((hM _).mp h4).2

/-- The isotropy group of a point of a simply connected homogeneous space of a connected Lie group
is connected. -/
theorem isConnected_stabilizer {G X V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PreconnectedSpace G] [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [MulAction.IsPretransitive G X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (D : LieExp G V) (x : X)
    (hopen : IsOpenMap fun g : G => g • x) (hJ : IsClosed (MulAction.stabilizer G x : Set G)) :
    IsConnected (MulAction.stabilizer G x : Set G) := by
  let J := MulAction.stabilizer G x
  let J₀ : Subgroup J := Subgroup.connectedComponentOfOne J
  have hn : J₀.Normal := by
    refine ⟨fun a ha j => ?_⟩
    have h1 : Continuous fun a : J => j * a * j⁻¹ := by fun_prop
    have h2 := h1.mapsTo_connectedComponent 1 ha
    rw [mul_one, mul_inv_cancel] at h2
    exact h2
  have h1 : J₀ = ⊤ := by
    refine stabilizer_le x hopen J₀ _ (H5.cartan D J hJ) ?_
    intro g hg hgN
    obtain ⟨Y, hY, rfl⟩ := hgN hg
    have h2 : Continuous fun t : ℝ => (⟨D.exp (t • Y), hY t⟩ : J) := by
      refine Continuous.subtype_mk ?_ _
      exact D.continuous_exp.comp (continuous_id.smul continuous_const)
    have h3 : IsPreconnected (range fun t : ℝ => (⟨D.exp (t • Y), hY t⟩ : J)) :=
      isPreconnected_range h2
    refine h3.subset_connectedComponent ⟨0, ?_⟩ ⟨1, ?_⟩
    · refine Subtype.ext ?_
      change D.exp ((0 : ℝ) • Y) = 1
      have := D.exp_add_smul 0 0 Y
      rw [add_zero] at this
      exact left_eq_mul.mp this
    · refine Subtype.ext ?_
      change D.exp ((1 : ℝ) • Y) = D.exp Y
      rw [one_smul]
  have h2 : connectedComponent (1 : J) = univ := congrArg (fun K : Subgroup J => (K : Set J)) h1
  have h3 : ConnectedSpace J := by
    rw [connectedSpace_iff_connectedComponent]
    exact ⟨1, h2⟩
  exact isConnected_iff_connectedSpace.mpr h3

section Cover

variable {G U E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace U] [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]

/-- Pairs of an element of `G` and a homeomorphism of `U` over it. -/
def Cov (G : Type) [Group G] [MulAction G E] (p : U → E) : Subgroup (G × (U ≃ₜ U)) where
  carrier := {q | ∀ u, p (q.2 u) = q.1 • p u}
  mul_mem' := fun {a b} ha hb u => by
    change p (a.2 (b.2 u)) = (a.1 * b.1) • p u
    rw [ha, hb, ← mul_smul]
  one_mem' := fun u => (one_smul G (p u)).symm
  inv_mem' := fun {a} ha u => by
    change p (a.2.symm u) = a.1⁻¹ • p u
    rw [eq_inv_smul_iff, ← ha, a.2.apply_symm_apply]

/-- The same group, with the topology for which evaluation at `x` is continuous. -/
def Cv (G : Type) [Group G] [MulAction G E] (p : U → E) (_x : U) : Type := Cov G p

variable {p : U → E} {x : U}

instance : Group (Cv G p x) := inferInstanceAs (Group (Cov G p))

/-- The projection to `G`. -/
def Cv.fst : Cv G p x →* G := (MonoidHom.fst G (U ≃ₜ U)).comp (Cov G p).subtype

/-- The homeomorphism. -/
def Cv.snd : Cv G p x →* (U ≃ₜ U) := (MonoidHom.snd G (U ≃ₜ U)).comp (Cov G p).subtype

instance : MulAction (Cv G p x) U where
  smul q u := Cv.snd q u
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace E] [ContinuousSMul G E] in
theorem Cv.p_smul (q : Cv G p x) (u : U) : p (q • u) = Cv.fst q • p u := q.2 u

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace E] [ContinuousSMul G E] in
theorem Cv.continuous_smul_const (q : Cv G p x) : Continuous fun u : U => q • u :=
  (Cv.snd q).continuous

/-- The coordinates. -/
def Cv.toProd (q : Cv G p x) : G × U := (Cv.fst q, q • x)

instance : TopologicalSpace (Cv G p x) := .induced Cv.toProd inferInstance

omit [IsTopologicalGroup G] [TopologicalSpace E] [ContinuousSMul G E] in
theorem Cv.isInducing : IsInducing (Cv.toProd : Cv G p x → G × U) := ⟨rfl⟩

omit [IsTopologicalGroup G] [TopologicalSpace E] [ContinuousSMul G E] in
theorem Cv.continuous_fst : Continuous (Cv.fst : Cv G p x → G) :=
  _root_.continuous_fst.comp (f := (Cv.toProd : Cv G p x → G × U)) Cv.isInducing.continuous

omit [IsTopologicalGroup G] [TopologicalSpace E] [ContinuousSMul G E] in
theorem Cv.continuous_eval : Continuous fun q : Cv G p x => q • x :=
  _root_.continuous_snd.comp (f := (Cv.toProd : Cv G p x → G × U)) Cv.isInducing.continuous

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G E] in
theorem Cv.ext_of [PreconnectedSpace U] (hp : IsCoveringMap p) {q q' : Cv G p x}
    (h : Cv.fst q = Cv.fst q') (u : U) (hu : q • u = q' • u) : q = q' := by
  refine Subtype.ext (Prod.ext h (Homeomorph.ext fun v => ?_))
  have := hp.eq_of_comp_eq q.continuous_smul_const q'.continuous_smul_const
    (funext fun v => by rw [Function.comp_apply, Function.comp_apply, q.p_smul, q'.p_smul, h]) u hu
  exact congr_fun this v

omit [IsTopologicalGroup G] in
theorem Cv.exists_of [SimplyConnectedSpace U] [LocallyPathConnectedSpace U] (hp : IsCoveringMap p)
    (g : G) (y : U) (h : p y = g • p x) : ∃ q : Cv G p x, Cv.fst q = g ∧ q • x = y := by
  have hc : ∀ g : G, Continuous fun u : U => g • p u := fun g => hp.continuous.const_smul g
  obtain ⟨a, ⟨ha1, ha2⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨_, hc g⟩ x y h
  obtain ⟨b, ⟨hb1, hb2⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨_, hc g⁻¹⟩ y x
    (by rw [ContinuousMap.coe_mk, h, inv_smul_smul])
  have ha3 : ∀ u, p (a u) = g • p u := congr_fun ha2
  have hb3 : ∀ u, p (b u) = g⁻¹ • p u := congr_fun hb2
  have h1 : (b ∘ a : U → U) = id := hp.eq_of_comp_eq (b.continuous.comp a.continuous) continuous_id
    (funext fun u => by
      change p (b (a u)) = p u
      rw [hb3, ha3, inv_smul_smul]) x (by rw [Function.comp_apply, ha1, hb1]; rfl)
  have h2 : (a ∘ b : U → U) = id := hp.eq_of_comp_eq (a.continuous.comp b.continuous) continuous_id
    (funext fun u => by
      change p (a (b u)) = p u
      rw [ha3, hb3, smul_inv_smul]) y (by rw [Function.comp_apply, hb1, ha1]; rfl)
  let H : U ≃ₜ U :=
    { toFun := a
      invFun := b
      left_inv := congr_fun h1
      right_inv := congr_fun h2
      continuous_toFun := a.continuous
      continuous_invFun := b.continuous }
  exact ⟨⟨(g, H), ha3⟩, rfl, ha1⟩

omit [IsTopologicalGroup G] in
theorem Cv.continuous_smul_right [PathConnectedSpace U] (hp : IsCoveringMap p) (u : U) :
    Continuous fun q : Cv G p x => q • u := by
  let γ := PathConnectedSpace.somePath x u
  have hF : Continuous fun z : unitInterval × Cv G p x => Cv.fst z.2 • p (γ z.1) :=
    (Cv.continuous_fst.comp _root_.continuous_snd).smul
      (hp.continuous.comp (γ.continuous.comp _root_.continuous_fst))
  have h1 : Continuous fun z : unitInterval × Cv G p x => z.2 • γ z.1 := by
    refine hp.isLocalHomeomorph.continuous_lift hp.isSeparatedMap ⟨_, hF⟩ ?_ ?_ ?_
    · exact funext fun z => z.2.p_smul _
    · simpa using Cv.continuous_eval
    · exact fun q => q.continuous_smul_const.comp γ.continuous
  have h2 : Continuous fun q : Cv G p x => q • γ 1 := h1.comp (Continuous.prodMk_right 1)
  simpa using h2

omit [IsTopologicalGroup G] in
theorem Cv.continuousSMul [PathConnectedSpace U] [LocallyPathConnectedSpace U]
    (hp : IsCoveringMap p) : ContinuousSMul (Cv G p x) U := by
  refine ⟨continuous_iff_continuousAt.mpr ?_⟩
  rintro ⟨q₀, u₀⟩
  obtain ⟨e, hy, hpe0⟩ := hp.isLocalHomeomorph (q₀ • u₀)
  have hpe : ∀ u, p u = e u := congr_fun hpe0
  have hpes : ∀ z ∈ e.target, p (e.symm z) = z := fun z hz => (hpe _).trans (e.right_inv hz)
  have hF : Continuous fun z : Cv G p x × U => Cv.fst z.1 • p z.2 :=
    (Cv.continuous_fst.comp _root_.continuous_fst).smul (hp.continuous.comp _root_.continuous_snd)
  have hF0 : Cv.fst q₀ • p u₀ ∈ e.target := by
    rw [← q₀.p_smul, hpe]
    exact e.map_source hy
  have h1 : ∀ᶠ z : Cv G p x × U in 𝓝 (q₀, u₀), Cv.fst z.1 • p z.2 ∈ e.target :=
    hF.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hF0)
  rw [nhds_prod_eq] at h1
  obtain ⟨Q, hQ, B, hB, hQB⟩ := Filter.mem_prod_iff.mp h1
  obtain ⟨B', ⟨hB', hBc⟩, hBB⟩ := (path_connected_basis u₀).mem_iff.mp hB
  have h2 : ∀ᶠ q : Cv G p x in 𝓝 q₀, q • u₀ ∈ e.source :=
    (Cv.continuous_smul_right hp u₀).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hy)
  have h3 : ContinuousAt (fun z : Cv G p x × U => e.symm (Cv.fst z.1 • p z.2)) (q₀, u₀) :=
    (e.continuousAt_symm hF0).comp (f := fun z : Cv G p x × U => Cv.fst z.1 • p z.2)
      hF.continuousAt
  refine h3.congr ?_
  rw [Filter.EventuallyEq, nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod (Filter.inter_mem hQ h2) hB']
  rintro ⟨q, b⟩ ⟨⟨hq, hq2⟩, hb⟩
  have h4 : ∀ b ∈ B', Cv.fst q • p b ∈ e.target := fun b hb => hQB (mk_mem_prod hq (hBB hb))
  refine hp.eqOn_of_comp_eqOn (s := B') (g₁ := fun b => e.symm (Cv.fst q • p b))
    (g₂ := fun b => q • b) hBc.isConnected.isPreconnected ?_
    q.continuous_smul_const.continuousOn ?_ (mem_of_mem_nhds hB') ?_ hb
  · exact e.continuousOn_symm.comp (hp.continuous.const_smul _).continuousOn h4
  · intro b hb
    change p (e.symm _) = p (q • b)
    rw [q.p_smul, hpes _ (h4 b hb)]
  · rw [← q.p_smul, hpe]
    exact e.left_inv hq2

theorem Cv.isTopologicalGroup [PathConnectedSpace U] [LocallyPathConnectedSpace U]
    (hp : IsCoveringMap p) : IsTopologicalGroup (Cv G p x) := by
  have hs : ContinuousSMul (Cv G p x) U := Cv.continuousSMul hp
  have hm : ContinuousMul (Cv G p x) := by
    refine ⟨Cv.isInducing.continuous_iff.mpr ?_⟩
    have h1 : Continuous fun z : Cv G p x × Cv G p x => (Cv.fst z.1 * Cv.fst z.2, z.1 • z.2 • x) :=
      ((Cv.continuous_fst.comp _root_.continuous_fst).mul
        (Cv.continuous_fst.comp _root_.continuous_snd)).prodMk
        (_root_.continuous_fst.smul (Cv.continuous_eval.comp _root_.continuous_snd))
    exact h1
  have hi : ContinuousInv (Cv G p x) := by
    refine ⟨Cv.isInducing.continuous_iff.mpr ?_⟩
    have h1 : Continuous fun q : Cv G p x => q⁻¹ • x := by
      refine continuous_iff_continuousAt.mpr fun q₀ => ?_
      obtain ⟨e, hy, hpe0⟩ := hp.isLocalHomeomorph (q₀⁻¹ • x)
      have hpe : ∀ u, p u = e u := congr_fun hpe0
      have hpes : ∀ z ∈ e.target, p (e.symm z) = z := fun z hz => (hpe _).trans (e.right_inv hz)
      obtain ⟨e', hy', hpe'0⟩ := hp.isLocalHomeomorph x
      have hpe' : ∀ u, p u = e' u := congr_fun hpe'0
      have hpe's : ∀ z ∈ e'.target, p (e'.symm z) = z := fun z hz => (hpe' _).trans (e'.right_inv hz)
      have hF : Continuous fun q : Cv G p x => (Cv.fst q)⁻¹ • p x :=
        Cv.continuous_fst.inv.smul continuous_const
      have hF1 : ∀ q : Cv G p x, (Cv.fst q)⁻¹ • p x = p (q⁻¹ • x) := fun q => by
        rw [(q⁻¹).p_smul, map_inv]
      have hF0 : (Cv.fst q₀)⁻¹ • p x ∈ e.target := by
        rw [hF1, hpe]
        exact e.map_source hy
      have h2 : ∀ᶠ q : Cv G p x in 𝓝 q₀, (Cv.fst q)⁻¹ • p x ∈ e.target :=
        hF.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hF0)
      have h3 : ContinuousAt (fun q : Cv G p x => e.symm ((Cv.fst q)⁻¹ • p x)) q₀ :=
        (e.continuousAt_symm hF0).comp (f := fun q : Cv G p x => (Cv.fst q)⁻¹ • p x)
          hF.continuousAt
      have h4 : e.symm ((Cv.fst q₀)⁻¹ • p x) = q₀⁻¹ • x := by
        rw [hF1, hpe]
        exact e.left_inv hy
      have h5 : ContinuousAt (fun q : Cv G p x => q • e.symm ((Cv.fst q)⁻¹ • p x)) q₀ :=
        continuousAt_id.smul h3
      have h6 : ∀ᶠ q : Cv G p x in 𝓝 q₀, q • e.symm ((Cv.fst q)⁻¹ • p x) ∈ e'.source :=
        h5.preimage_mem_nhds (e'.open_source.mem_nhds (by rw [h4, smul_inv_smul]; exact hy'))
      refine h3.congr ?_
      filter_upwards [h2, h6] with q hq hq'
      rw [eq_inv_smul_iff]
      refine e'.injOn hq' hy' ?_
      rw [← hpe', ← hpe', q.p_smul]
      rw [hpes _ hq, smul_inv_smul]
    have h2 : Continuous fun q : Cv G p x => ((Cv.fst q)⁻¹, q⁻¹ • x) :=
      Cv.continuous_fst.inv.prodMk h1
    exact h2
  exact { }

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G E] in
theorem Cv.injective_toProd [PreconnectedSpace U] (hp : IsCoveringMap p) :
    Function.Injective (Cv.toProd : Cv G p x → G × U) := fun _ _ h =>
  Cv.ext_of hp (congrArg (fun z : G × U => z.1) h) x (congrArg (fun z : G × U => z.2) h)

omit [IsTopologicalGroup G] in
theorem Cv.isClosedEmbedding [SimplyConnectedSpace U] [LocallyPathConnectedSpace U] [T2Space E]
    (hp : IsCoveringMap p) : IsClosedEmbedding (Cv.toProd : Cv G p x → G × U) := by
  refine ⟨⟨Cv.isInducing, Cv.injective_toProd hp⟩, ?_⟩
  have h1 : range (Cv.toProd : Cv G p x → G × U) = {z | p z.2 = z.1 • p x} := by
    ext ⟨g, y⟩
    constructor
    · rintro ⟨q, hq⟩
      rw [← hq]
      exact q.p_smul x
    · intro h
      obtain ⟨q, h1, h2⟩ := Cv.exists_of hp g y h
      exact ⟨q, Prod.ext h1 h2⟩
  rw [h1]
  exact isClosed_eq (hp.continuous.comp _root_.continuous_snd)
    (_root_.continuous_fst.smul continuous_const)

omit [IsTopologicalGroup G] [ContinuousSMul G E] in
theorem Cv.exists_injOn_fst [PreconnectedSpace U] (hp : IsCoveringMap p) :
    ∃ O ∈ 𝓝 (1 : Cv G p x), InjOn (Cv.fst : Cv G p x →* G) O := by
  obtain ⟨e, hy, hpe0⟩ := hp.isLocalHomeomorph x
  have hpe : ∀ u, p u = e u := congr_fun hpe0
  have hpes : ∀ z ∈ e.target, p (e.symm z) = z := fun z hz => (hpe _).trans (e.right_inv hz)
  refine ⟨{q | q • x ∈ e.source}, Cv.continuous_eval.continuousAt.preimage_mem_nhds
    (e.open_source.mem_nhds (by rw [one_smul]; exact hy)), fun a ha b hb hab => ?_⟩
  refine Cv.ext_of hp hab x (e.injOn ha hb ?_)
  rw [← hpe, ← hpe, a.p_smul, b.p_smul, hab]

omit [IsTopologicalGroup G] in
theorem Cv.isPretransitive [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    [MulAction.IsPretransitive G E] (hp : IsCoveringMap p) :
    MulAction.IsPretransitive (Cv G p x) U := by
  have h1 : ∀ y : U, ∃ q : Cv G p x, q • x = y := fun y => by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (p x) (p y)
    obtain ⟨q, -, hq⟩ := Cv.exists_of hp g y hg.symm
    exact ⟨q, hq⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨q, rfl⟩ := h1 a
  obtain ⟨q', rfl⟩ := h1 b
  exact ⟨q' * q⁻¹, by rw [mul_smul, inv_smul_smul]⟩

/-- The exponential map of the covering group. -/
theorem Cv.exists_lieExp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [SimplyConnectedSpace U] [LocallyPathConnectedSpace U] [T2Space U] [T2Space G]
    (hp : IsCoveringMap p) (D : LieExp G V) : Nonempty (LieExp (Cv G p x) V) := by
  have : IsTopologicalGroup (Cv G p x) := Cv.isTopologicalGroup hp
  have : T2Space (Cv G p x) :=
    T2Space.of_injective_continuous (Cv.injective_toProd hp) Cv.isInducing.continuous
  have h0 : D.exp 0 = 1 := by
    have := D.exp_add_smul 0 0 0
    rw [add_zero, smul_zero] at this
    exact left_eq_mul.mp this
  have hc : Continuous fun Y : V => D.exp Y • p x := D.continuous_exp.smul continuous_const
  obtain ⟨ψ, ⟨h1, h2⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨_, hc⟩ 0 x
    (by rw [ContinuousMap.coe_mk, h0, one_smul])
  choose e he1 he2 using fun Y => Cv.exists_of (G := G) (x := x) hp (D.exp Y) (ψ Y) (congr_fun h2 Y)
  obtain ⟨O, hO, inj⟩ := Cv.exists_injOn_fst (G := G) (x := x) hp
  refine ⟨liftExp D Cv.fst hO inj e ?_ ?_ he1 Cv.continuous_fst⟩
  · refine Cv.isInducing.continuous_iff.mpr ?_
    have h3 : (Cv.toProd ∘ e : V → G × U) = fun Y => (D.exp Y, ψ Y) :=
      funext fun Y => Prod.ext (he1 Y) (he2 Y)
    rw [h3]
    exact D.continuous_exp.prodMk ψ.continuous
  · refine Cv.ext_of hp ?_ x ?_
    · rw [he1, h0, map_one]
    · rw [he2, h1, one_smul]

end Cover

/-- The covering group may be taken connected. -/
theorem exists_connected_cover {n : ℕ} {G U E : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [TopologicalSpace U] [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]
    [MulAction.IsPretransitive G E] [T2Space E] [T2Space U] [SecondCountableTopology U]
    [LocallyCompactSpace U] [SimplyConnectedSpace U] [LocallyPathConnectedSpace U] {p : U → E}
    (hp : IsCoveringMap p) (D : LieExp G (EuclideanSpace ℝ (Fin n))) (x : U) :
    ∃ (P : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : MulAction P U)
      (φ : P → E → E), IsTopologicalGroup P ∧ LocallyCompactSpace P ∧ SecondCountableTopology P ∧
      ConnectedSpace P ∧ ContinuousSMul P U ∧ MulAction.IsPretransitive P U ∧
      Nonempty (LieExp P (EuclideanSpace ℝ (Fin n))) ∧
      ∀ (q : P) (u : U), p (q • u) = φ q (p u) := by
  have hg : IsTopologicalGroup (Cv G p x) := Cv.isTopologicalGroup hp
  have hs : ContinuousSMul (Cv G p x) U := Cv.continuousSMul hp
  have ht : T2Space (Cv G p x) :=
    T2Space.of_injective_continuous (Cv.injective_toProd hp) Cv.isInducing.continuous
  have hl : LocallyCompactSpace (Cv G p x) := (Cv.isClosedEmbedding hp).locallyCompactSpace
  have hsc : SecondCountableTopology (Cv G p x) := Cv.isInducing.secondCountableTopology
  have htr : MulAction.IsPretransitive (Cv G p x) U := Cv.isPretransitive hp
  obtain ⟨D'⟩ := Cv.exists_lieExp (x := x) hp D
  let P := Subgroup.connectedComponentOfOne (Cv G p x)
  have h0 : D'.exp 0 = 1 := by
    have := D'.exp_add_smul 0 0 0
    rw [add_zero, smul_zero] at this
    exact left_eq_mul.mp this
  have hr : range D'.exp ⊆ P :=
    (isPreconnected_range D'.continuous_exp).subset_connectedComponent ⟨0, h0⟩
  have hP : IsOpen (P : Set (Cv G p x)) := by
    refine Subgroup.isOpen_of_mem_nhds P (g := 1) (Filter.mem_of_superset ?_ hr)
    rw [← D'.map_nhds]
    exact Filter.range_mem_map
  have hconn : ConnectedSpace P := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hsP : ContinuousSMul P U :=
    ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
  refine ⟨P, inferInstance, inferInstance, inferInstance, fun q e => Cv.fst (q : Cv G p x) • e,
    inferInstance, hP.locallyCompactSpace, TopologicalSpace.Subtype.secondCountableTopology _,
    hconn, hsP, Helper1.openSubgroup_transitive P hP, ⟨?_⟩, fun q u => Cv.p_smul _ _⟩
  exact liftExp D' P.subtype Filter.univ_mem P.subtype_injective.injOn
    (fun Y => ⟨D'.exp Y, hr ⟨Y, rfl⟩⟩) (D'.continuous_exp.subtype_mk _) (Subtype.ext h0)
    (fun _ => rfl) continuous_subtype_val

end OMA.S_mo_454339.H7

namespace OMA.S_mo_454339

open Set Topology

theorem not_lieHomogeneous_of_hasFreeCover {E : Type} [TopologicalSpace E] [T2Space E]
    [CompactSpace E] [ConnectedSpace E] (h : HasFreeCover E) : ¬ LieHomogeneous E := by
  intro hE
  obtain ⟨U, _, p, C, x, A, ρ, s, _, _, _, _, _, hp, -, hCp, hfree, hA, hAC, hρ, hs⟩ := h
  obtain ⟨n, G, _, _, _, _, _, _, _, _, _, _, _, _, -, -⟩ := Helper1.LieHomogeneous.connected hE
  obtain ⟨D₀⟩ := exists_lieExp (n := n) (G := G)
  obtain ⟨P, _, _, _, φ, _, _, _, _, _, _, ⟨D⟩, hφ⟩ := H7.exists_connected_cover hp D₀ x
  let aC : MulAction C U :=
    { smul := fun c u => (c : U ≃ₜ U) u
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have hcomm : SMulCommClass P C U := by
    refine ⟨fun q c u => ?_⟩
    have h1 : Continuous fun q : P => q • c • u := continuous_id.smul continuous_const
    have h2 : Continuous fun q : P => c • q • u :=
      (c : U ≃ₜ U).continuous.comp (continuous_id.smul continuous_const)
    have hc : ∀ v : U, p (c • v) = p v := hCp c c.2
    refine congr_fun (hp.eq_of_comp_eq h1 h2 (funext fun q => ?_) 1 ?_) q
    · change p (q • c • u) = p (c • q • u)
      rw [hc, hφ, hφ, hc]
    · rw [one_smul, one_smul]
  have hJ : IsClosed (MulAction.stabilizer P x : Set P) :=
    isClosed_eq (continuous_id.smul continuous_const) continuous_const
  have hJc : IsConnected (MulAction.stabilizer P x : Set P) :=
    H7.isConnected_stabilizer D x (isOpenMap_smul_of_sigmaCompact x) hJ
  obtain ⟨e, hy, hpe⟩ := hp.isLocalHomeomorph x
  have hfree' : ∀ c : C, c • x = x → c = 1 := fun c hc => Subtype.ext (hfree c c.2 hc)
  refine Helper1.crux_free_two x D.toExpData _ _ (H5.isotropyData D _ hJ hJc)
    (fun a _ => H5.hasPowerPath D a) hfree' e.source (e.open_source.mem_nhds hy) (fun c hc => ?_)
    A hA (fun y => ?_) ρ hρ s hs
  · refine hfree' c (e.injOn hc hy ?_)
    rw [← hpe]
    exact hCp c c.2 x
  · obtain ⟨c, hc, z, hz, h⟩ := hAC y
    exact ⟨⟨c, hc⟩, z, hz, h⟩

end OMA.S_mo_454339

namespace OMA.S_mo_454339.H8

open Set Topology

section Covering

theorem prodMap {X Y E F : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
    [TopologicalSpace F] {f : E → X} {g : F → Y} (hf : IsCoveringMap f) (hg : IsCoveringMap g) :
    IsCoveringMap (Prod.map f g) := by
  rintro ⟨x, y⟩
  obtain ⟨hI, U, hxU, hU, hfU, H, hH⟩ := hf x
  obtain ⟨hJ, V, hyV, hV, hgV, K, hK⟩ := hg y
  have h1 : ∀ e : f ⁻¹' U, H.symm (⟨f e, e.2⟩, (H e).2) = e := fun e => by
    rw [Homeomorph.symm_apply_eq]
    exact Prod.ext (Subtype.ext (hH e).symm) rfl
  have h2 : ∀ e : g ⁻¹' V, K.symm (⟨g e, e.2⟩, (K e).2) = e := fun e => by
    rw [Homeomorph.symm_apply_eq]
    exact Prod.ext (Subtype.ext (hK e).symm) rfl
  have h3 : ∀ z, f (H.symm z) = z.1 := fun z => by rw [← hH, H.apply_symm_apply]
  have h4 : ∀ z, g (K.symm z) = z.1 := fun z => by rw [← hK, K.apply_symm_apply]
  have key : IsEvenlyCovered (Prod.map f g) (x, y) ((f ⁻¹' {x}) × (g ⁻¹' {y})) := by
    refine ⟨inferInstance, U ×ˢ V, ⟨hxU, hyV⟩, hU.prod hV, hfU.prod hgV, ?_⟩
    refine ⟨{ toFun := fun e => (⟨(f e.1.1, g e.1.2), e.2⟩,
                ((H ⟨e.1.1, e.2.1⟩).2, (K ⟨e.1.2, e.2.2⟩).2))
              invFun := fun z => ⟨((H.symm (⟨z.1.1.1, z.1.2.1⟩, z.2.1)).1,
                (K.symm (⟨z.1.1.2, z.1.2.2⟩, z.2.2)).1), ?_, ?_⟩
              left_inv := ?_
              right_inv := ?_
              continuous_toFun := ?_
              continuous_invFun := ?_ }, ?_⟩
    · exact (H.symm (⟨z.1.1.1, z.1.2.1⟩, z.2.1)).2
    · exact (K.symm (⟨z.1.1.2, z.1.2.2⟩, z.2.2)).2
    · intro e
      exact Subtype.ext (Prod.ext (congrArg Subtype.val (h1 ⟨e.1.1, e.2.1⟩))
        (congrArg Subtype.val (h2 ⟨e.1.2, e.2.2⟩)))
    · intro z
      have k1 := congrArg Prod.snd (H.apply_symm_apply (⟨z.1.1.1, z.1.2.1⟩, z.2.1))
      have k2 := congrArg Prod.snd (K.apply_symm_apply (⟨z.1.1.2, z.1.2.2⟩, z.2.2))
      exact Prod.ext (Subtype.ext (Prod.ext (h3 _) (h4 _))) (Prod.ext k1 k2)
    · have a1 : Continuous fun e : Prod.map f g ⁻¹' (U ×ˢ V) => H ⟨e.1.1, e.2.1⟩ :=
        H.continuous.comp (continuous_subtype_val.fst.subtype_mk _)
      have a2 : Continuous fun e : Prod.map f g ⁻¹' (U ×ˢ V) => K ⟨e.1.2, e.2.2⟩ :=
        K.continuous.comp (continuous_subtype_val.snd.subtype_mk _)
      exact (((hf.continuous.prodMap hg.continuous).comp continuous_subtype_val).subtype_mk _).prodMk
        (a1.snd.prodMk a2.snd)
    · refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
      · exact continuous_subtype_val.comp (H.symm.continuous.comp
          ((continuous_fst.subtype_val.fst.subtype_mk _).prodMk continuous_snd.fst))
      · exact continuous_subtype_val.comp (K.symm.continuous.comp
          ((continuous_fst.subtype_val.snd.subtype_mk _).prodMk continuous_snd.snd))
    · intro e
      rfl
  exact key.to_isEvenlyCovered_preimage

theorem simplyConnected_prod (T Y : Type) [TopologicalSpace T] [SimplyConnectedSpace T]
    [TopologicalSpace Y] [ContractibleSpace Y] : SimplyConnectedSpace (T × Y) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit Y
  exact (((ContinuousMap.HomotopyEquiv.refl T).prodCongr e).trans
    (Homeomorph.prodPUnit T).toHomotopyEquiv).simplyConnectedSpace

end Covering

section Deck

variable {U X L E : Type} [TopologicalSpace U] [TopologicalSpace X] [TopologicalSpace E] [Group L]
  [MulAction L X]

/-- Homeomorphisms act by evaluation. -/
instance homeoAct : MulAction (U ≃ₜ U) U where
  smul c y := c y
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The homeomorphisms of `U` lying over the action of an element of `L`. -/
def deck (L : Type) [Group L] [MulAction L X] (Q : U → X) : Subgroup (U ≃ₜ U) where
  carrier := {c | ∃ l : L, ∀ y, Q (c y) = l • Q y}
  one_mem' := ⟨1, fun y => (one_smul L (Q y)).symm⟩
  mul_mem' := by
    rintro c d ⟨l, hl⟩ ⟨m, hm⟩
    exact ⟨l * m, fun y => by
      show Q (c (d y)) = _
      rw [hl, hm, mul_smul]⟩
  inv_mem' := by
    rintro c ⟨l, hl⟩
    refine ⟨l⁻¹, fun y => ?_⟩
    show Q (c.symm y) = _
    rw [eq_inv_smul_iff, ← hl, c.apply_symm_apply]

variable [ContinuousConstSMul L X] [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
  {Q : U → X} (hQ : IsCoveringMap Q)

include hQ in
theorem exists_deck (l : L) (y z : U) (h : Q y = l • Q z) :
    ∃ c : U ≃ₜ U, (∀ w, Q (c w) = l • Q w) ∧ c z = y := by
  obtain ⟨F, ⟨hF, hF'⟩, -⟩ := hQ.existsUnique_continuousMap_lifts
    (⟨fun w => l • Q w, hQ.continuous.const_smul l⟩ : C(U, X)) z y h
  obtain ⟨G, ⟨hG, hG'⟩, -⟩ := hQ.existsUnique_continuousMap_lifts
    (⟨fun w => l⁻¹ • Q w, hQ.continuous.const_smul l⁻¹⟩ : C(U, X)) y z
    (show Q z = l⁻¹ • Q y by rw [h, inv_smul_smul])
  have hF2 : ∀ w, Q (F w) = l • Q w := fun w => congrFun hF' w
  have hG2 : ∀ w, Q (G w) = l⁻¹ • Q w := fun w => congrFun hG' w
  have h1 : F ∘ G = id := hQ.eq_of_comp_eq (F.continuous.comp G.continuous) continuous_id
    (funext fun w => by simp [hF2, hG2]) y (by simp [hF, hG])
  have h2 : G ∘ F = id := hQ.eq_of_comp_eq (G.continuous.comp F.continuous) continuous_id
    (funext fun w => by simp [hF2, hG2]) z (by simp [hF, hG])
  exact ⟨{ toFun := F, invFun := G, left_inv := congrFun h2, right_inv := congrFun h1,
           continuous_toFun := F.continuous, continuous_invFun := G.continuous }, hF2, hF⟩

include hQ in
theorem deck_facts (hQs : Function.Surjective Q) (m : X → E) (hm : IsQuotientCoveringMap m L) :
    IsCoveringMap (m ∘ Q) ∧ (∀ c ∈ deck L Q, ∀ y, m (Q (c y)) = m (Q y)) ∧
    (∀ c ∈ deck L Q, ∀ d ∈ deck L Q, ∀ x, c x = d x → c = d) ∧
    (∀ y z, m (Q y) = m (Q z) → ∃ c ∈ deck L Q, y = c z) ∧
    ∃ lam : deck L Q →* L, Function.Surjective lam ∧ ∀ (c : deck L Q) y, Q (c.1 y) = lam c • Q y := by
  have hfree := hm.isCancelSMul
  obtain ⟨u⟩ : Nonempty U := inferInstance
  have hcan : ∀ (a b : L) (x : X), a • x = b • x → a = b := fun a b x h =>
    IsCancelSMul.right_cancel a b x h
  have huniq : ∀ c ∈ deck L Q, ∀ d ∈ deck L Q, ∀ x, c x = d x → c = d := by
    rintro c ⟨l, hl⟩ d ⟨k, hk⟩ x hx
    have hlk : l = k := hcan l k (Q x) (by rw [← hl, ← hk, hx])
    subst hlk
    exact Homeomorph.ext (congrFun (hQ.eq_of_comp_eq c.continuous d.continuous
      (funext fun w => (hl w).trans (hk w).symm) x hx))
  have hinv : ∀ c ∈ deck L Q, ∀ y, m (Q (c y)) = m (Q y) := by
    rintro c ⟨l, hl⟩ y
    rw [hl, hm.map_smul]
  have htrans : ∀ y z, m (Q y) = m (Q z) → ∃ c ∈ deck L Q, y = c z := by
    intro y z h
    obtain ⟨l, hl⟩ := hm.apply_eq_iff_mem_orbit.1 h
    obtain ⟨c, hc, hcz⟩ := exists_deck hQ l y z hl.symm
    exact ⟨c, ⟨l, hc⟩, hcz.symm⟩
  refine ⟨?_, hinv, huniq, htrans, ?_⟩
  · have hcov : IsQuotientCoveringMap (m ∘ Q) (deck L Q) := by
      refine { toIsQuotientMap := hm.toIsQuotientMap.comp (hQ.isQuotientMap hQs)
               continuous_const_smul := fun c => c.1.continuous
               apply_eq_iff_mem_orbit := ?_
               disjoint := ?_ }
      · intro y z
        constructor
        · intro h
          obtain ⟨c, hc, h⟩ := htrans y z h
          exact ⟨⟨c, hc⟩, h.symm⟩
        · rintro ⟨c, rfl⟩
          exact hinv c.1 c.2 z
      · intro y
        obtain ⟨W, hW, hd⟩ := hm.disjoint (Q y)
        obtain ⟨e, hye, he⟩ := hQ.isLocalHomeomorph y
        refine ⟨e.source ∩ Q ⁻¹' W, Filter.inter_mem (e.open_source.mem_nhds hye)
          (hQ.continuous.continuousAt.preimage_mem_nhds hW), ?_⟩
        rintro ⟨c, l, hl⟩ ⟨_, ⟨z, hz, rfl⟩, hz'⟩
        have h1 : Q (c z) = l • Q z := hl z
        have hl1 : l = 1 := hd l ⟨Q (c z), ⟨Q z, hz.2, h1.symm⟩, hz'.2⟩
        rw [hl1, one_smul] at h1
        have h2 : c z = z := e.injOn hz'.1 hz.1 (by rw [← he]; exact h1)
        exact Subtype.ext (huniq c ⟨l, hl⟩ 1 (one_mem _) z h2)
    exact hcov.isCoveringMap
  · choose lam hlam using fun c : deck L Q => c.2
    refine ⟨{ toFun := lam, map_one' := ?_, map_mul' := ?_ }, ?_, hlam⟩
    · refine hcan _ _ (Q u) ?_
      rw [← hlam, one_smul]
      rfl
    · intro c d
      refine hcan _ _ (Q u) ?_
      rw [← hlam, mul_smul, ← hlam, ← hlam]
      rfl
    · intro l
      obtain ⟨y, hy⟩ := hQs (l • Q u)
      obtain ⟨c, hc, -⟩ := exists_deck hQ l y u hy
      exact ⟨⟨c, l, hc⟩, hcan _ _ (Q u) ((hlam _ u).symm.trans (hc u))⟩

end Deck

theorem hasFreeCover_tot {S T : Type} [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [T2Space S] [LocallyCompactSpace S]
    [TopologicalSpace T] [T2Space T] [SecondCountableTopology T] [LocallyCompactSpace T] [SimplyConnectedSpace T] [LocallyPathConnectedSpace T]
    (q : T → S) (hq : IsCoveringMap q) (hqs : Function.Surjective q)
    (L : Subgroup S) [DiscreteTopology L] [CompactSpace (S ⧸ L)]
    (ρ : L →* FreeGroup Bool) (hρ : Function.Surjective ρ) :
    HasFreeCover (H2.Tot L (Helper1.xExp.comp ρ)) := by
  let f : L →* Multiplicative ℤ := Helper1.xExp.comp ρ
  have : SimplyConnectedSpace (T × ℝ × ℝ) := simplyConnected_prod T (ℝ × ℝ)
  obtain ⟨t₀⟩ : Nonempty T := inferInstance
  let Q : T × ℝ × ℝ → H2.Pre L f := Prod.map q (Prod.map Circle.exp Circle.exp)
  have hQ : IsCoveringMap Q :=
    prodMap hq (prodMap Circle.isCoveringMap_exp Circle.isCoveringMap_exp)
  have hexp : Function.Surjective Circle.exp := Circle.isAddQuotientCoveringMap_exp.surjective
  have hQs : Function.Surjective Q := hqs.prodMap (hexp.prodMap hexp)
  have hsm : ∀ (l : L) (t : T) (a b : ℝ), l • Q (t, a, b) =
      ((q t * (l : S)⁻¹, Circle.exp a, Circle.exp a ^ (Multiplicative.toAdd (f l)) * Circle.exp b) :
        S × Circle × Circle) := fun l t a b => rfl
  obtain ⟨h1, h2, h3, h4, lam, hlam, h5⟩ :=
    deck_facts hQ hQs (H2.mkT L f) (H2.isQuotientCoveringMap_mkT L f)
  -- the central shift
  let s₀ : (T × ℝ × ℝ) ≃ₜ (T × ℝ × ℝ) :=
    (Homeomorph.refl T).prodCongr ((Homeomorph.addRight (2 * Real.pi)).prodCongr (Homeomorph.refl ℝ))
  have hs₀ : ∀ t a b, s₀ (t, a, b) = (t, a + 2 * Real.pi, b) := fun _ _ _ => rfl
  have hs : s₀ ∈ deck L Q := by
    refine ⟨1, ?_⟩
    rintro ⟨t, a, b⟩
    rw [one_smul, hs₀]
    exact Prod.ext rfl (Prod.ext (Circle.periodic_exp a) rfl)
  -- the compact set
  obtain ⟨K, hK, hKs⟩ : ∃ K : Set T, IsCompact K ∧
      ∀ t : T, ∃ t' ∈ K, (QuotientGroup.mk (q t') : S ⧸ L) = QuotientGroup.mk (q t) := by
    have hπ : IsOpenQuotientMap fun t : T => (QuotientGroup.mk (q t) : S ⧸ L) :=
      (QuotientGroup.isOpenQuotientMap_mk (N := L)).comp ⟨hqs, hq.continuous, hq.isOpenMap⟩
    have h : ∀ b : S ⧸ L, ∃ K : Set T, IsCompact K ∧
        ((fun t : T => (QuotientGroup.mk (q t) : S ⧸ L)) '' K) ∈ 𝓝 b := by
      intro b
      obtain ⟨x, rfl⟩ := hπ.surjective b
      obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
      exact ⟨K, hK, hπ.isOpenMap.image_mem_nhds hx⟩
    choose K hK hn using h
    obtain ⟨t, -, ht⟩ := (isCompact_univ (X := S ⧸ L)).elim_nhds_subcover _ (fun b _ => hn b)
    refine ⟨⋃ b ∈ t, K b, t.isCompact_biUnion fun b _ => hK b, fun x => ?_⟩
    have := ht (mem_univ (QuotientGroup.mk (q x)))
    simp only [mem_iUnion, mem_image] at this
    obtain ⟨b, hb, y, hy, h⟩ := this
    exact ⟨y, mem_biUnion hb hy, h⟩
  refine ⟨T × ℝ × ℝ, inferInstance, H2.mkT L f ∘ Q, deck L Q, (t₀, 0, 0),
    K ×ˢ (Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi), ρ.comp lam, ⟨s₀, hs⟩,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, h1,
    (H2.mkT_surjective L f).comp hQs, h2, fun c hc h => h3 c hc 1 (one_mem _) _ h,
    hK.prod (isCompact_Icc.prod isCompact_Icc), ?_, hρ.comp hlam, ?_⟩
  · rintro ⟨t, a, b⟩
    obtain ⟨t', ht', htt⟩ := hKs t
    let g : L := ⟨(q t')⁻¹ * q t, QuotientGroup.eq.1 htt⟩
    have harg : ∀ z : Circle, ∃ r ∈ Icc (-Real.pi) Real.pi, Circle.exp r = z := fun z =>
      ⟨Complex.arg z, ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, Circle.exp_arg z⟩
    obtain ⟨a', ha', haa⟩ := harg (Circle.exp a)
    obtain ⟨b', hb', hbb⟩ := harg (Circle.exp a ^ (Multiplicative.toAdd (f g)) * Circle.exp b)
    have key : H2.mkT L f (Q (t', a', b')) = H2.mkT L f (Q (t, a, b)) := by
      refine (H2.mkT_eq_iff L f _ _).2 ⟨g, ?_, haa, hbb⟩
      show q t' = q t * ((q t')⁻¹ * q t)⁻¹
      group
    obtain ⟨c, hc, h⟩ := h4 _ _ key.symm
    exact ⟨c, hc, _, ⟨ht', ha', hb'⟩, h⟩
  · intro c
    have hm : Helper1.xExp ((ρ.comp lam) c) = 1 ↔ Multiplicative.toAdd (f (lam c)) = 0 := Iff.rfl
    rw [hm]
    generalize hmm : Multiplicative.toAdd (f (lam c)) = m
    obtain ⟨t₁, k, n, h0⟩ : ∃ t₁ k n, c.1 (t₀, 0, 0) = (t₁, k, n) := ⟨_, _, _, rfl⟩
    have e0 := h5 c (t₀, 0, 0)
    rw [h0, hsm, hmm] at e0
    have e1 : q t₁ = q t₀ * ((lam c : L) : S)⁻¹ := congrArg Prod.fst e0
    have e2 : Circle.exp k = Circle.exp 0 :=
      congrArg (fun p : S × Circle × Circle => p.2.1) e0
    have e3 : Circle.exp n = Circle.exp 0 ^ m * Circle.exp 0 :=
      congrArg (fun p : S × Circle × Circle => p.2.2) e0
    have hc : (fun a : ℝ => c.1 (t₀, a, 0)) = fun a : ℝ => (t₁, a + k, m * a + n) := by
      refine hQ.eq_of_comp_eq (c.1.continuous.comp (by fun_prop)) (by fun_prop)
        (funext fun a => ?_) 0 ?_
      · show Q (c.1 (t₀, a, 0)) = Q (t₁, a + k, m * a + n)
        rw [h5 c, hsm, hmm]
        refine Prod.ext e1.symm (Prod.ext ?_ ?_)
        · show Circle.exp a = Circle.exp (a + k)
          rw [Circle.exp_add, e2, Circle.exp_zero, mul_one]
        · show Circle.exp a ^ m * Circle.exp 0 = Circle.exp (m * a + n)
          rw [Circle.exp_add, e3, Circle.exp_zero, one_zpow, ← zsmul_eq_mul, Circle.exp_zsmul,
            mul_one, mul_one, mul_one]
      · show c.1 (t₀, 0, 0) = _
        rw [h0]
        simp
    have hl : c.1 (s₀ (t₀, 0, 0)) = (t₁, 0 + 2 * Real.pi + k, m * (0 + 2 * Real.pi) + n) :=
      congrFun hc (0 + 2 * Real.pi)
    have hr : s₀ (c.1 (t₀, 0, 0)) = (t₁, k + 2 * Real.pi, n) := by rw [h0, hs₀]
    constructor
    · intro h
      have h' : c.1 (s₀ (t₀, 0, 0)) = s₀ (c.1 (t₀, 0, 0)) :=
        DFunLike.congr_fun (congrArg Subtype.val h) (t₀, 0, 0)
      rw [hl, hr] at h'
      have h'' : (m : ℝ) * (0 + 2 * Real.pi) + n = n :=
        congrArg (fun p : T × ℝ × ℝ => p.2.2) h'
      have hπ := Real.pi_pos
      have : (m : ℝ) * (2 * Real.pi) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact_mod_cast h
      · linarith
    · intro h
      refine Subtype.ext (h3 _ (c * ⟨s₀, hs⟩).2 _ (⟨s₀, hs⟩ * c).2 (t₀, 0, 0) ?_)
      show c.1 (s₀ (t₀, 0, 0)) = s₀ (c.1 (t₀, 0, 0))
      rw [hl, hr, h]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · show 0 + 2 * Real.pi + k = k + 2 * Real.pi
        ring
      · show ((0 : ℤ) : ℝ) * (0 + 2 * Real.pi) + n = n
        simp

end OMA.S_mo_454339.H8

namespace OMA.S_mo_454339.H9

open Set Topology
open scoped Manifold ContDiff

/-- Invertible real 2 by 2 matrices. -/
abbrev GG := (Matrix (Fin 2) (Fin 2) ℝ)ˣ

theorem isOpenEmbedding_val : IsOpenEmbedding (Units.val : GG → Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨Helper3.isEmbedding_val, ?_⟩
  have : range (Units.val : GG → Matrix (Fin 2) (Fin 2) ℝ) =
      {M : Matrix (Fin 2) (Fin 2) ℝ | M.det ≠ 0} := by
    ext M
    constructor
    · rintro ⟨g, rfl⟩
      exact ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
    · intro h
      exact Helper3.isUnit_of_det h
  rw [this]
  exact isOpen_ne_fun continuous_id.matrix_det continuous_const

theorem lieGroup_units (A : Type) [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
    [CompleteSpace A] : ∃ (n : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) Aˣ),
    LieGroup (𝓡 n) ∞ Aˣ := by
  let e : A ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ A)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  exact ⟨_, H2.eChart e Aˣ, H2.lieGroup_eChart e Aˣ⟩

theorem lieGroup_GG : ∃ (n : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) GG),
    LieGroup (𝓡 n) ∞ GG := by
  let i1 : NormedRing (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.linftyOpNormedRing
  let i2 : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.linftyOpNormedAlgebra
  have i3 : CompleteSpace (Matrix (Fin 2) (Fin 2) ℝ) := FiniteDimensional.complete ℝ _
  exact lieGroup_units (Matrix (Fin 2) (Fin 2) ℝ)

/-- Matrices of positive determinant. -/
def S0 : Subgroup GG where
  carrier := {g | 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det}
  mul_mem' {a b} ha hb := by
    simp only [mem_ofPred_eq, Units.val_mul, Matrix.det_mul] at *
    exact mul_pos ha hb
  one_mem' := by simp
  inv_mem' {a} ha := by
    simp only [mem_ofPred_eq] at *
    have h : (a : Matrix (Fin 2) (Fin 2) ℝ).det * ((a⁻¹ : GG) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    by_contra hn
    nlinarith [not_lt.1 hn]

theorem isOpen_S0 : IsOpen (S0 : Set GG) :=
  isOpen_lt continuous_const (Units.continuous_val.matrix_det)

theorem t2Space_GG : T2Space GG := Helper3.isEmbedding_val.t2Space

theorem locallyCompactSpace_GG : LocallyCompactSpace GG :=
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  isOpenEmbedding_val.locallyCompactSpace

theorem secondCountableTopology_GG : SecondCountableTopology GG :=
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  isOpenEmbedding_val.isEmbedding.secondCountableTopology

theorem isEmbedding_S0 :
    IsEmbedding (fun g : S0 => ((g : GG) : Matrix (Fin 2) (Fin 2) ℝ)) :=
  Helper3.isEmbedding_val.comp IsEmbedding.subtypeVal

/-- First column `v`, second column `α v + exp β J v`. -/
noncomputable def mat (p : {v : ℂ // v ≠ 0} × ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(p.1 : ℂ).re, p.2.1 * (p.1 : ℂ).re - Real.exp p.2.2 * (p.1 : ℂ).im;
    (p.1 : ℂ).im, p.2.1 * (p.1 : ℂ).im + Real.exp p.2.2 * (p.1 : ℂ).re]

theorem normSq_pos' (v : {v : ℂ // v ≠ 0}) : 0 < (v : ℂ).re ^ 2 + (v : ℂ).im ^ 2 := by
  have := Complex.normSq_pos.2 v.2
  rw [Complex.normSq_apply] at this
  nlinarith

theorem det_mat (p) : (mat p).det =
    Real.exp p.2.2 * ((p.1 : ℂ).re ^ 2 + (p.1 : ℂ).im ^ 2) := by
  rw [mat, Matrix.det_fin_two_of]
  ring

theorem det_mat_pos (p) : 0 < (mat p).det := by
  rw [det_mat]
  exact mul_pos (Real.exp_pos _) (normSq_pos' p.1)

theorem continuous_mat : Continuous mat := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [mat] <;> fun_prop

noncomputable def toS0 (p : {v : ℂ // v ≠ 0} × ℝ × ℝ) : S0 :=
  ⟨(Helper3.isUnit_of_det (det_mat_pos p).ne').choose, by
    have h := (Helper3.isUnit_of_det (det_mat_pos p).ne').choose_spec
    exact lt_of_lt_of_eq (det_mat_pos p) (congrArg Matrix.det h.symm)⟩

theorem toS0_val (p) : ((toS0 p : GG) : Matrix (Fin 2) (Fin 2) ℝ) = mat p :=
  (Helper3.isUnit_of_det (det_mat_pos p).ne').choose_spec

theorem col_ne (g : S0) : (⟨((g : GG) : Matrix (Fin 2) (Fin 2) ℝ) 0 0,
    ((g : GG) : Matrix (Fin 2) (Fin 2) ℝ) 1 0⟩ : ℂ) ≠ 0 := by
  intro h
  have h0 : ((g : GG) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 := congrArg Complex.re h
  have h1 : ((g : GG) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := congrArg Complex.im h
  have h2 : 0 < ((g : GG) : Matrix (Fin 2) (Fin 2) ℝ).det := g.2
  rw [Matrix.det_fin_two, h0, h1] at h2
  simp at h2

noncomputable def ofS0 (g : S0) : {v : ℂ // v ≠ 0} × ℝ × ℝ :=
  (⟨_, col_ne g⟩,
    (((g : GG) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * ((g : GG) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 +
      ((g : GG) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * ((g : GG) : Matrix (Fin 2) (Fin 2) ℝ) 1 1) /
      (((g : GG) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 + ((g : GG) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2),
    Real.log (((g : GG) : Matrix (Fin 2) (Fin 2) ℝ).det /
      (((g : GG) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
        ((g : GG) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2)))

theorem col_pos (g : S0) : 0 < ((g : GG) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
    ((g : GG) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 := normSq_pos' ⟨_, col_ne g⟩

theorem mat_ofS0 (g : S0) : mat (ofS0 g) = ((g : GG) : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h := col_pos g
  have hd : 0 < ((g : GG) : Matrix (Fin 2) (Fin 2) ℝ).det := g.2
  have he : Real.exp (ofS0 g).2.2 = ((g : GG) : Matrix (Fin 2) (Fin 2) ℝ).det /
      (((g : GG) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
        ((g : GG) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2) := Real.exp_log (div_pos hd h)
  rw [mat, he, Matrix.det_fin_two]
  simp only [ofS0]
  generalize ((g : GG) : Matrix (Fin 2) (Fin 2) ℝ) = M at *
  have h' := h.ne'
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

theorem ofS0_toS0 (p) : ofS0 (toS0 p) = p := by
  have h := normSq_pos' p.1
  have h' := h.ne'
  have e00 : ((toS0 p : GG) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = (p.1 : ℂ).re := by
    rw [toS0_val]; simp [mat]
  have e10 : ((toS0 p : GG) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = (p.1 : ℂ).im := by
    rw [toS0_val]; simp [mat]
  have e01 : ((toS0 p : GG) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
      p.2.1 * (p.1 : ℂ).re - Real.exp p.2.2 * (p.1 : ℂ).im := by
    rw [toS0_val]; simp [mat]
  have e11 : ((toS0 p : GG) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      p.2.1 * (p.1 : ℂ).im + Real.exp p.2.2 * (p.1 : ℂ).re := by
    rw [toS0_val]; simp [mat]
  refine Prod.ext (Subtype.ext (Complex.ext e00 e10)) (Prod.ext ?_ ?_)
  · simp only [ofS0, e00, e10, e01, e11]
    field_simp
    ring
  · simp only [ofS0, e00, e10]
    rw [toS0_val, det_mat, mul_div_assoc, div_self h', mul_one, Real.log_exp]

theorem continuous_toS0 : Continuous toS0 := by
  rw [isEmbedding_S0.continuous_iff]
  refine continuous_mat.congr fun p => (toS0_val p).symm

theorem continuous_ofS0 : Continuous ofS0 := by
  have h : ∀ i j, Continuous fun g : S0 => ((g : GG) : Matrix (Fin 2) (Fin 2) ℝ) i j :=
    fun i j => isEmbedding_S0.continuous.matrix_elem i j
  have h2 : Continuous fun g : S0 => ((g : GG) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
      ((g : GG) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 := ((h 0 0).pow 2).add ((h 1 0).pow 2)
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.prodMk ?_ ?_)
  · have : (fun g : S0 => (⟨((g : GG) : Matrix (Fin 2) (Fin 2) ℝ) 0 0,
        ((g : GG) : Matrix (Fin 2) (Fin 2) ℝ) 1 0⟩ : ℂ)) =
        fun g : S0 => Complex.equivRealProdCLM.symm (((g : GG) : Matrix (Fin 2) (Fin 2) ℝ) 0 0,
          ((g : GG) : Matrix (Fin 2) (Fin 2) ℝ) 1 0) := by
      funext g
      apply Complex.ext <;> simp
    rw [this]
    exact Complex.equivRealProdCLM.symm.continuous.comp ((h 0 0).prodMk (h 1 0))
  · exact (((h 0 0).mul (h 0 1)).add ((h 1 0).mul (h 1 1))).div h2 fun g => (col_pos g).ne'
  · exact (isEmbedding_S0.continuous.matrix_det.div h2 fun g => (col_pos g).ne').log
      fun g => (div_pos g.2 (col_pos g)).ne'

noncomputable def homeo : ({v : ℂ // v ≠ 0} × ℝ × ℝ) ≃ₜ S0 where
  toFun := toS0
  invFun := ofS0
  left_inv := ofS0_toS0
  right_inv g := Subtype.ext (Units.ext ((toS0_val _).trans (mat_ofS0 g)))
  continuous_toFun := continuous_toS0
  continuous_invFun := continuous_ofS0

theorem exists_cover : ∃ q : ℂ × ℝ × ℝ → S0, IsCoveringMap q ∧ Function.Surjective q := by
  let E : ℂ → {v : ℂ // v ≠ 0} := fun z => ⟨_, z.exp_ne_zero⟩
  have hEs : Function.Surjective E := fun z => ⟨_, Subtype.ext (Complex.exp_log z.2)⟩
  have hE : IsOpenQuotientMap E :=
    ⟨hEs, Complex.isCoveringMap_exp.continuous, Complex.isCoveringMap_exp.isOpenMap⟩
  have hP : IsOpenQuotientMap (Prod.map E (id : ℝ × ℝ → ℝ × ℝ)) := hE.prodMap IsOpenQuotientMap.id
  let K : AddSubgroup (ℂ × ℝ × ℝ) :=
    AddSubgroup.zmultiples ((2 * Real.pi * Complex.I, 0, 0) : ℂ × ℝ × ℝ)
  have hK : DiscreteTopology K := NormedSpace.discreteTopology_zmultiples _
  have hc := hP.isQuotientMap.isAddQuotientCoveringMap_of_addSubgroup K
    (isDiscrete_iff_discreteTopology.mpr hK) (by
      rintro ⟨z, a⟩ ⟨w, b⟩
      have h1 := Complex.isAddQuotientCoveringMap_exp
      simp only [Prod.map, Prod.mk.injEq, id, K, AddSubgroup.mem_zmultiples_iff, E,
        Subtype.mk.injEq]
      rw [eq_comm (a := Complex.exp z), Complex.exp_eq_exp_iff_exists_int]
      constructor
      · rintro ⟨⟨n, hn⟩, rfl⟩
        refine ⟨n, ?_⟩
        ext1
        · simp [hn]
        · simp
      · rintro ⟨n, hn⟩
        have h2 := congrArg Prod.fst hn
        have h3 := congrArg Prod.snd hn
        simp at h2 h3
        refine ⟨⟨n, ?_⟩, ?_⟩
        · rw [h2]; ring
        · exact (add_neg_eq_zero.1 h3.symm).symm)
  exact ⟨homeo ∘ Prod.map E id, hc.isCoveringMap.homeomorph_comp homeo,
    homeo.surjective.comp hP.surjective⟩

theorem connectedSpace_S0 : ConnectedSpace S0 := by
  obtain ⟨q, hq, hs⟩ := exists_cover
  exact hs.connectedSpace hq.continuous

/-- Cocompactness passes to an open subgroup that contains the lattice. -/
theorem compactSpace_subgroupOf {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (U L : Subgroup G) (hU : IsOpen (U : Set G)) (hL : L ≤ U)
    [CompactSpace (G ⧸ L)] : CompactSpace (U ⧸ L.subgroupOf U) := by
  have h : ∀ b : G ⧸ L, ∃ K : Set G, IsCompact K ∧ (QuotientGroup.mk '' K : Set (G ⧸ L)) ∈ 𝓝 b := by
    intro b
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective b
    obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
    exact ⟨K, hK, (QuotientGroup.isOpenQuotientMap_mk (N := L)).isOpenMap.image_mem_nhds hx⟩
  choose K hK hn using h
  obtain ⟨t, -, ht⟩ := (isCompact_univ (X := G ⧸ L)).elim_nhds_subcover _ (fun b _ => hn b)
  have hc := (t.isCompact_biUnion fun b _ => hK b)
  have hc' : IsCompact ((Subtype.val : U → G) ⁻¹' (⋃ b ∈ t, K b)) :=
    (U.isClosed_of_isOpen hU).isClosedEmbedding_subtypeVal.isCompact_preimage hc
  have hq := hc'.image (QuotientGroup.continuous_mk (N := L.subgroupOf U))
  refine ⟨hq.of_isClosed_subset isClosed_univ ?_⟩
  intro e _
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective e
  have := ht (mem_univ (QuotientGroup.mk (x : G)))
  simp only [mem_iUnion, mem_image] at this
  obtain ⟨b, hb, y, hy, hyx⟩ := this
  have hyx' : y⁻¹ * x ∈ L := QuotientGroup.eq.1 hyx
  have hyU : y ∈ U := by
    have := U.mul_mem x.2 (U.inv_mem (hL hyx'))
    simpa using this
  exact ⟨⟨y, hyU⟩, mem_biUnion hb hy, QuotientGroup.eq.2 hyx'⟩

theorem exists_lattice_S0 : ∃ (L : Subgroup S0) (ρ : L →* FreeGroup Bool), DiscreteTopology L ∧
    CompactSpace (S0 ⧸ L) ∧ Function.Surjective ρ := by
  obtain ⟨L, ρ, h1, h2, h3, h4⟩ := H6.exists_free_lattice
  have := locallyCompactSpace_GG
  have hL : L ≤ S0 := fun g hg => h3 ⟨g, hg⟩
  let j : L.subgroupOf S0 →* L := S0.subtype.subgroupComap L
  have hj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hji : Function.Injective j := fun a b h =>
    Subtype.ext (Subtype.ext (congrArg (fun x : L => (x : GG)) h))
  have hjs : Function.Surjective j := fun g => ⟨⟨⟨g, hL g.2⟩, g.2⟩, rfl⟩
  exact ⟨L.subgroupOf S0, ρ.comp j, DiscreteTopology.of_continuous_injective hj hji,
    compactSpace_subgroupOf S0 L isOpen_S0 hL, h4.comp hjs⟩

end OMA.S_mo_454339.H9

open OMA.S_mo_454339 Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_454339.main) := by
  obtain ⟨L, ρ, h1, h2, h4⟩ := H9.exists_lattice_S0
  obtain ⟨q, hq, hqs⟩ := H9.exists_cover
  obtain ⟨n, c, hc⟩ := H9.lieGroup_GG
  obtain ⟨c0, hc0⟩ := Helper1.exists_lieGroup_openSubgroup (n := n) H9.S0 H9.isOpen_S0
  have := H9.t2Space_GG
  have := H9.locallyCompactSpace_GG
  have := H9.secondCountableTopology_GG
  have := H9.connectedSpace_S0
  have : LocallyCompactSpace H9.S0 := H9.isOpen_S0.locallyCompactSpace
  have : SecondCountableTopology H9.S0 := IsEmbedding.subtypeVal.secondCountableTopology
  have : ConnectedSpace (H9.S0 ⧸ L) :=
    QuotientGroup.mk_surjective.connectedSpace QuotientGroup.continuous_mk
  have := H2.t2Space_tot L (Helper1.xExp.comp ρ)
  have := H2.connectedSpace_tot L (Helper1.xExp.comp ρ)
  have := H2.compactSpace_tot L (Helper1.xExp.comp ρ)
  exact H2.refute_of_not_lieHomogeneous (EuclideanSpace ℝ (Fin n)) L (Helper1.xExp.comp ρ)
    (not_lieHomogeneous_of_hasFreeCover (H8.hasFreeCover_tot q hq hqs L ρ h4))
