import OMAStatements.S_mo_74762

noncomputable section

namespace OMA.S_mo_74762

open scoped BigOperators InnerProductSpace
open Module.End
open Representation

variable {G : Type*} [Group G] [Fintype G]

private def coordinate (g : G) : RegularSpace G := EuclideanSpace.basisFun G ℝ g

private lemma left_apply (g : G) (v : RegularSpace G) (x : G) :
    regular G g v x = v (g⁻¹ * x) := rfl

private lemma right_apply (g : G) (v : RegularSpace G) (x : G) :
    rightShift g v x = v (x * g⁻¹) := rfl

private lemma left_coordinate (g x : G) : regular G g (coordinate x) = coordinate (g * x) := by
  classical
  change leftShift g (coordinate x) = coordinate (g * x)
  simp [leftShift, coordinate, EuclideanSpace.basisFun_apply, EuclideanSpace.single]

private lemma right_coordinate (g x : G) : rightShift g (coordinate x) = coordinate (x * g) := by
  classical
  simp [rightShift, coordinate, EuclideanSpace.basisFun_apply, EuclideanSpace.single]

private def Stable (W : Submodule ℝ (RegularSpace G)) : Prop :=
  ∀ g : G, ∀ x ∈ W, regular G g x ∈ W

private lemma symmetricShift_comm (g a : G) (x : RegularSpace G) :
    symmetricShift a (regular G g x) = regular G g (symmetricShift a x) := by
  ext i
  change (rightShift a (regular G g x) + rightShift a⁻¹ (regular G g x)) i =
    regular G g (rightShift a x + rightShift a⁻¹ x) i
  simp only [PiLp.add_apply, left_apply, right_apply, mul_assoc]

private lemma projection_comm {W : Submodule ℝ (RegularSpace G)} (hW : Stable W)
    (g : G) (x : RegularSpace G) :
    W.starProjection (regular G g x) = regular G g (W.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hW g _ (W.starProjection_apply_mem x)) ?_
  intro v hv
  let y := regular G g⁻¹ v
  have hy : y ∈ W := hW g⁻¹ v hv
  have hv' : leftShift g y = v := by
    change regular G g (regular G g⁻¹ v) = v
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  change ⟪leftShift g x - leftShift g (W.starProjection x), v⟫_ℝ = 0
  rw [← map_sub, ← hv', (leftShift g).inner_map_map]
  exact W.starProjection_inner_eq_zero x y hy

private lemma right_inner (a : G) (x y : RegularSpace G) :
    ⟪rightShift a x, y⟫_ℝ = ⟪x, rightShift a⁻¹ y⟫_ℝ := by
  have h : (rightShift a).symm = rightShift a⁻¹ := by
    simp [rightShift, Equiv.mulRight_symm]
  rw [← h, ← (rightShift a).inner_map_map x ((rightShift a).symm y)]
  rw [(rightShift a).apply_symm_apply]

private lemma symmetricShift_symmetric (a : G) :
    (symmetricShift a).IsSymmetric := by
  intro x y
  change ⟪rightShift a x + rightShift a⁻¹ x, y⟫_ℝ =
    ⟪x, rightShift a y + rightShift a⁻¹ y⟫_ℝ
  simp only [inner_add_left, inner_add_right, right_inner, inv_inv, add_comm]

private lemma compress_symmetric (W : Submodule ℝ (RegularSpace G)) (a : G) :
    (compress W a).IsSymmetric := by
  intro x y
  change ⟪W.starProjection (symmetricShift a x), (y : RegularSpace G)⟫_ℝ =
    ⟪(x : RegularSpace G), W.starProjection (symmetricShift a y)⟫_ℝ
  rw [W.inner_starProjection_left_eq_right (symmetricShift a x) y,
    W.starProjection_mem_subspace_eq_self y,
    ← W.inner_starProjection_left_eq_right x (symmetricShift a y),
    W.starProjection_mem_subspace_eq_self x]
  exact symmetricShift_symmetric a x y

private lemma eigenblock_stable {W : Submodule ℝ (RegularSpace G)} (hW : Stable W)
    (a : G) (c : ℝ) : Stable (eigenblock W a c) := by
  rintro g _ ⟨x, hx, rfl⟩
  refine ⟨⟨regular G g x, hW g x x.property⟩, ?_, rfl⟩
  change x ∈ eigenspace (compress W a) c at hx
  change (⟨regular G g x, hW g x x.property⟩ : W) ∈ eigenspace (compress W a) c
  rw [mem_eigenspace_iff] at hx ⊢
  apply Subtype.ext
  have hx' : W.starProjection (symmetricShift a x) = c • (x : RegularSpace G) :=
    congrArg Subtype.val hx
  change W.starProjection (symmetricShift a (regular G g x)) = c • regular G g x
  rw [symmetricShift_comm, projection_comm hW, hx', map_smul]

private lemma eigenblock_ne_bot (W : Submodule ℝ (RegularSpace G)) (a : G)
    (c : Eigenvalues (compress W a)) : eigenblock W a c.val ≠ ⊥ := by
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (hasEigenvalue_iff.mp c.property)
  intro h
  have hx' : (x : RegularSpace G) ∈ eigenblock W a c.val := ⟨x, hx, rfl⟩
  rw [h, Submodule.mem_bot] at hx'
  exact hne (Subtype.ext hx')

private lemma eigenblock_lt (W : Submodule ℝ (RegularSpace G)) (a : G) (c : ℝ)
    (ha : ¬ scalarOperator (compress W a)) : eigenblock W a c < W := by
  refine lt_of_le_of_ne (fun v hv => ?_) (fun heq => ha ⟨c, ?_⟩)
  · obtain ⟨x, _, rfl⟩ := hv
    exact x.property
  · ext1 x
    have hx : (x : RegularSpace G) ∈ eigenblock W a c := heq.symm ▸ x.property
    obtain ⟨y, hy, hyx⟩ := hx
    have : y = x := Subtype.ext hyx
    subst y
    exact mem_eigenspace_iff.mp hy

-- An equivariant operator is determined by its value on the basis vector at 1.
-- Symmetry makes the coefficients of inverse right shifts equal.
private lemma symmetric_commutant_expansion (P : Module.End ℝ (RegularSpace G))
    (hp : P.IsSymmetric)
    (hcomm : ∀ (g : G) (x : RegularSpace G), P (regular G g x) = regular G g (P x)) :
    P = ∑ a : G, ((P (coordinate 1)) a / 2) • symmetricShift a := by
  classical
  let b := EuclideanSpace.basisFun G ℝ
  let z := P (coordinate 1)
  have h_action (g : G) : P (coordinate g) = regular G g z := by
    simpa only [left_coordinate, mul_one] using hcomm g (coordinate 1)
  have h_inv (a : G) : z a⁻¹ = z a := by
    have h := hp (coordinate a) (coordinate 1)
    change ⟪P (coordinate a), b 1⟫_ℝ = ⟪b a, z⟫_ℝ at h
    simpa only [b, h_action, EuclideanSpace.inner_basisFun_real, EuclideanSpace.basisFun_inner,
      left_apply, mul_one] using h
  apply b.toBasis.ext
  intro g
  change P (coordinate g) = (∑ a : G, (z a / 2) • symmetricShift a) (coordinate g)
  rw [h_action]
  have h_basis : (∑ a : G, z a • coordinate a) = z := b.sum_repr z
  have h_sum :
      (∑ a : G, z a • coordinate (g * a⁻¹)) = ∑ a : G, z a • coordinate (g * a) := by
    exact Fintype.sum_equiv (Equiv.inv G) _ _ (fun a => by
      change z a • coordinate (g * a⁻¹) = z a⁻¹ • coordinate (g * a⁻¹)
      rw [h_inv])
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, symmetricShift, LinearMap.add_apply,
    LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, right_coordinate]
  simp_rw [div_eq_inv_mul, mul_smul]
  rw [← Finset.smul_sum]
  simp_rw [smul_add]
  rw [Finset.sum_add_distrib, h_sum]
  have h_left : (∑ a : G, z a • coordinate (g * a)) = regular G g z := by
    calc
      (∑ a : G, z a • coordinate (g * a)) =
          regular G g (∑ a : G, z a • coordinate a) := by
        simp only [map_sum, map_smul, left_coordinate]
      _ = regular G g z := congrArg (regular G g) h_basis
  rw [h_left, ← two_smul ℝ (regular G g z), smul_smul]
  norm_num

private lemma compressed_projection_scalar {W U : Submodule ℝ (RegularSpace G)}
    (hU : Stable U) (hW : finished W) (hUW : U ≤ W) :
    ∃ c : ℝ, ∀ x ∈ W, U.starProjection x = c • x := by
  classical
  have hU' := symmetric_commutant_expansion U.starProjection.toLinearMap
    U.starProjection_isSymmetric (projection_comm hU)
  choose c hc using hW
  let z := fun a : G => (U.starProjection (coordinate 1)) a / 2
  refine ⟨∑ a, z a * c a, fun x hx => ?_⟩
  have h_compress (a : G) :
      W.starProjection (symmetricShift a x) = c a • x := by
    exact congrArg Subtype.val (LinearMap.congr_fun (hc a) ⟨x, hx⟩)
  have he : U.starProjection x = ∑ a : G, z a • symmetricShift a x := by
    simpa only [ContinuousLinearMap.coe_coe, LinearMap.sum_apply, LinearMap.smul_apply]
      using LinearMap.congr_fun hU' x
  have hm : U.starProjection x ∈ W := hUW (U.starProjection_apply_mem x)
  calc
    U.starProjection x = W.starProjection (U.starProjection x) :=
      (Submodule.starProjection_eq_self_iff.mpr hm).symm
    _ = ∑ a : G, (z a * c a) • x := by rw [he, map_sum]; simp_rw [map_smul, h_compress, mul_smul]
    _ = (∑ a : G, z a * c a) • x := (Finset.sum_smul ..).symm

private lemma finished_irreducible (W : Subrepresentation (regular G))
    (hne : W.toSubmodule ≠ ⊥) (hW : finished W.toSubmodule) :
    W.toRepresentation.IsIrreducible := by
  classical
  apply isSimpleOrder_iff_isAtom_top.mpr
  obtain ⟨x, hx, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨?_, fun U hlt => ?_⟩
  · intro e
    have hmem : (⟨x, hx⟩ : W.toSubmodule) ∈
        (⊤ : Subrepresentation W.toRepresentation).toSubmodule := Submodule.mem_top
    rw [e] at hmem
    exact hxne (congrArg Subtype.val ((Submodule.mem_bot ℝ).mp hmem))
  · by_contra hbot
    let S : Submodule ℝ (RegularSpace G) := U.toSubmodule.map W.toSubmodule.subtype
    have hS : Stable S := by
      rintro g _ ⟨y, hy, rfl⟩
      exact ⟨W.toRepresentation g y, U.apply_mem_toSubmodule g hy, rfl⟩
    have hSW : S ≤ W.toSubmodule := by
      rintro _ ⟨y, _, rfl⟩
      exact y.property
    obtain ⟨c, hc⟩ := compressed_projection_scalar hS hW hSW
    have hU : U.toSubmodule ≠ ⊥ := fun h => hbot (Subrepresentation.toSubmodule_injective h)
    obtain ⟨u, hu, hune⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
    have huS : (u : RegularSpace G) ∈ S := ⟨u, hu, rfl⟩
    have hc1 : c = 1 := by
      have he := (Submodule.starProjection_eq_self_iff.mpr huS).symm.trans (hc u u.property)
      have hu0 : (u : RegularSpace G) ≠ 0 := fun h => hune (Subtype.ext h)
      exact (smul_left_injective ℝ hu0) (by simpa only [one_smul] using he.symm)
    apply hlt.ne
    apply top_unique
    intro y _
    have hy : S.starProjection y = (y : RegularSpace G) := by simpa [hc1] using hc y y.property
    obtain ⟨v, hv, hvy⟩ := Submodule.starProjection_eq_self_iff.mp hy
    have : v = y := Subtype.ext hvy
    exact this ▸ hv

private lemma leaf_properties (k : ℕ) {W Z : Submodule ℝ (RegularSpace G)}
    (hW : Stable W) (hWne : W ≠ ⊥) (hZ : Z ∈ spectralLeaves W k) :
    Stable Z ∧ Z ≠ ⊥ ∧ finished Z := by
  classical
  induction k generalizing W with
  | zero =>
      by_cases h : finished W
      · have he : Z = W := by simpa [spectralLeaves, h] using hZ
        exact he ▸ ⟨hW, hWne, h⟩
      · simp [spectralLeaves, h] at hZ
  | succ k ih =>
      by_cases h : finished W
      · have he : Z = W := by simpa [spectralLeaves, h] using hZ
        exact he ▸ ⟨hW, hWne, h⟩
      · simp only [spectralLeaves, if_neg h, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and] at hZ
        obtain ⟨a, _, c, hc⟩ := hZ
        exact ih (eigenblock_stable hW a c.val) (eigenblock_ne_bot W a c) hc

private lemma some_leaf_detects {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : RegularSpace G →ₗ[ℝ] V) (k : ℕ) {W : Submodule ℝ (RegularSpace G)}
    (hk : Module.finrank ℝ W ≤ k) (hf : ∃ x ∈ W, f x ≠ 0) :
    ∃ Z ∈ spectralLeaves W k, ∃ x ∈ Z, f x ≠ 0 := by
  classical
  induction k generalizing W with
  | zero =>
      have h : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
      obtain ⟨x, hx, hfx⟩ := hf
      simp [h] at hx
      exact (hfx (by simp [hx])).elim
  | succ k ih =>
      by_cases h : finished W
      · exact ⟨W, by simp [spectralLeaves, h], hf⟩
      · obtain ⟨a, ha⟩ : ∃ a : G, ¬ scalarOperator (compress W a) := not_forall.mp h
        have hspan : (⨆ c : Eigenvalues (compress W a), eigenspace (compress W a) c.val) = ⊤ :=
          Submodule.orthogonal_eq_bot_iff.mp
            (compress_symmetric W a).orthogonalComplement_iSup_eigenspaces_eq_bot'
        have he : ∃ c : Eigenvalues (compress W a), ∃ x ∈ eigenblock W a c.val, f x ≠ 0 := by
          by_contra hn
          push Not at hn
          have hle : (⨆ c : Eigenvalues (compress W a), eigenspace (compress W a) c.val) ≤
              (f.comp W.subtype).ker := by
            refine iSup_le fun c y hy => ?_
            exact hn c y ⟨y, hy, rfl⟩
          rw [hspan] at hle
          obtain ⟨x, hx, hfx⟩ := hf
          exact hfx (hle (Submodule.mem_top (x := (⟨x, hx⟩ : W))))
        obtain ⟨c, hc⟩ := he
        have hdim := Submodule.finrank_lt_finrank_of_lt (eigenblock_lt W a c.val ha)
        obtain ⟨Z, hZ, hdet⟩ := ih (by omega) hc
        refine ⟨Z, ?_, hdet⟩
        simp only [spectralLeaves, if_neg h, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨a, ha, c, hZ⟩

private lemma regular_top_ne_bot : (⊤ : Submodule ℝ (RegularSpace G)) ≠ ⊥ := by
  classical
  intro he
  have h : coordinate (1 : G) ∈ (⊤ : Submodule ℝ (RegularSpace G)) := Submodule.mem_top
  rw [he, Submodule.mem_bot] at h
  exact (EuclideanSpace.basisFun G ℝ).toBasis.ne_zero _ h

private lemma low_space_properties (n : ℕ) {W : Submodule ℝ (RegularSpace (Alt n))}
    (hW : W ∈ lowDimensionalSpaces n) :
    Stable W ∧ W ≠ ⊥ ∧ finished W ∧ Module.finrank ℝ W < n ^ 2 := by
  classical
  obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hW
  exact (leaf_properties _ (by intro; simp) regular_top_ne_bot hm).imp_right
    fun h => ⟨h.1, h.2, hd⟩

private def regularIntertwiner {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ρ : Representation ℝ G V) (v : V) : (regular G).IntertwiningMap ρ where
  toLinearMap := (EuclideanSpace.basisFun G ℝ).toBasis.constr ℝ (fun g => ρ g v)
  isIntertwining' g := by
    classical
    apply (EuclideanSpace.basisFun G ℝ).toBasis.ext
    intro x
    change ((EuclideanSpace.basisFun G ℝ).toBasis.constr ℝ fun a => ρ a v)
      (regular G g (coordinate x)) =
      ρ g (((EuclideanSpace.basisFun G ℝ).toBasis.constr ℝ fun a => ρ a v) (coordinate x))
    rw [left_coordinate]
    simp only [coordinate, ← OrthonormalBasis.coe_toBasis, Module.Basis.constr_basis, map_mul,
      Module.End.mul_apply]

private lemma regularIntertwiner_coordinate {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ρ : Representation ℝ G V) (v : V) (g : G) :
    regularIntertwiner ρ v (coordinate g) = ρ g v :=
  (EuclideanSpace.basisFun G ℝ).toBasis.constr_basis ℝ _ g

private def restrictIntertwiner {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ρ : Representation ℝ G V} (f : (regular G).IntertwiningMap ρ)
    (W : Subrepresentation (regular G)) : W.toRepresentation.IntertwiningMap ρ :=
  (f.toLinearMap.comp W.toSubmodule.subtype).intertwiningMap_of_isIntertwiningMap _ _
    fun g v => IntertwiningMap.isIntertwining (regular G) ρ f g v

omit [Fintype G] in
private lemma irreducible_of_equiv {V U : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup U]
    [Module ℝ U] {ρ : Representation ℝ G V} {σ : Representation ℝ G U}
    (e : ρ.Equiv σ) (hρ : ρ.IsIrreducible) : σ.IsIrreducible := by
  rw [irreducible_iff_isSimpleModule_asModule] at hρ ⊢
  let f := IntertwiningMap.equivLinearMapAsModule ρ σ e.toIntertwiningMap
  exact (LinearEquiv.ofBijective f e.toLinearEquiv.bijective).isSimpleModule_iff.mp hρ

private lemma complete_classification (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ρ : Representation ℝ (Alt n) V) (hρ : ρ.IsIrreducible)
    (hd : Module.finrank ℝ V < n ^ 2) :
    ∃ S : Subrepresentation (regular (Alt n)),
      S.toSubmodule ∈ lowDimensionalSpaces n ∧ Nonempty (S.toRepresentation.Equiv ρ) := by
  classical
  have : Nontrivial ρ.asModule :=
    (irreducible_iff_isSimpleModule_asModule ρ).mp hρ |>.nontrivial
  have : Nontrivial V := ‹Nontrivial ρ.asModule›
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let f := regularIntertwiner ρ v
  have hdet : ∃ x ∈ (⊤ : Submodule ℝ (RegularSpace (Alt n))), f.toLinearMap x ≠ 0 := by
    refine ⟨coordinate 1, Submodule.mem_top, ?_⟩
    change f (coordinate 1) ≠ 0
    simpa [f, regularIntertwiner_coordinate] using hv
  have hbudget : Module.finrank ℝ (⊤ : Submodule ℝ (RegularSpace (Alt n))) ≤
      Fintype.card (Alt n) := by
    rw [finrank_top, finrank_euclideanSpace]
  obtain ⟨W, hW, x, hx, hfx⟩ := some_leaf_detects f.toLinearMap _ hbudget hdet
  have hstable : Stable (⊤ : Submodule ℝ (RegularSpace (Alt n))) := by intro; simp
  obtain ⟨hWs, hWne, hWf⟩ := leaf_properties _ hstable regular_top_ne_bot hW
  let S : Subrepresentation (regular (Alt n)) := ⟨W, fun g {_} => hWs g _⟩
  have : S.toRepresentation.IsIrreducible := finished_irreducible S hWne hWf
  let F := restrictIntertwiner f S
  have hF : F ≠ 0 := fun hz => hfx (by
    have h := DFunLike.congr_fun hz ⟨x, hx⟩
    change f x = 0 at h
    exact h)
  let e := F.ofBijective ((IsIrreducible.bijective_or_eq_zero F).resolve_right hF)
  refine ⟨S, Finset.mem_filter.mpr ⟨hW, ?_⟩, ⟨e⟩⟩
  exact e.toLinearEquiv.finrank_eq.trans_lt hd

end OMA.S_mo_74762

open OMA.S_mo_74762 Representation

theorem OMA.solution : type_of% @OMA.S_mo_74762.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro n W hW
    obtain ⟨hWs, hWne, hWf, _⟩ := low_space_properties n hW
    let S : Subrepresentation (regular (Alt n)) := ⟨W, fun g {_} => hWs g _⟩
    exact ⟨S, rfl, finished_irreducible S hWne hWf⟩
  · intro n V _ _ _ ρ
    constructor
    · exact fun h => complete_classification n ρ h.1 h.2
    · rintro ⟨S, hS, ⟨e⟩⟩
      obtain ⟨_, hS0, hSf, hd⟩ := low_space_properties n hS
      exact ⟨irreducible_of_equiv e (finished_irreducible S hS0 hSf),
        e.toLinearEquiv.finrank_eq.symm.trans_lt hd⟩
  · intro n S T hS hT
    obtain ⟨_, hS0, hSf, _⟩ := low_space_properties n hS
    obtain ⟨_, hT0, hTf, _⟩ := low_space_properties n hT
    have : S.toRepresentation.IsIrreducible := finished_irreducible S hS0 hSf
    have : T.toRepresentation.IsIrreducible := finished_irreducible T hT0 hTf
    constructor
    · rintro ⟨e⟩
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS0
      refine ⟨e.toIntertwiningMap, fun h => hx0 ?_⟩
      have he := DFunLike.congr_fun h (⟨x, hx⟩ : S.toSubmodule)
      simpa using he
    · rintro ⟨f, hf⟩
      exact ⟨f.ofBijective ((IsIrreducible.bijective_or_eq_zero f).resolve_right hf)⟩
