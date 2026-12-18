import OMAStatements.S_mo_410058
import Mathlib

-- Credit: @bigdegenenergy
open scoped Manifold ContDiff

namespace OMA.R_mo_410058_R1

universe u v

-- The abelian case needs no fundamental group assumption. In fact the
-- original topology admits a group law, even without a manifold structure.
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] (_x : M)
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SigmaCompactSpace G] [MulAction G M] [ContinuousSMul G M]
    [MulAction.IsPretransitive G M],
    IsMulCommutative G → ∃ law : Group M, letI : Group M := law; IsTopologicalGroup M

-- Work with small models: the two countable bases give small copies of both
-- spaces. Only local Euclidean charts and continuity of the group operations
-- are required here (the topological formulation of the Lie group case).
-- The nonabelian remainder retains the finiteness assumption.
def H2 : Prop :=
  ∀ (m : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [ConnectedSpace M] [CompactSpace M] (x : M)
    (g : ℕ) (G : Type) [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace (EuclideanSpace ℝ (Fin g)) G]
    [IsTopologicalGroup G]
    [MulAction G M] [ContinuousSMul G M] [MulAction.IsPretransitive G M],
    ¬ IsMulCommutative G → Finite ↥(commutator (FundamentalGroup M x)) →
      ∃ (K : Type) (groupK : Group K) (topologyK : TopologicalSpace K),
        letI : Group K := groupK
        letI : TopologicalSpace K := topologyK
        T2Space K ∧ CompactSpace K ∧ IsTopologicalGroup K ∧
          (∃ actionK : MulAction K M,
            letI : MulAction K M := actionK
            ContinuousSMul K M ∧ MulAction.IsPretransitive K M)

lemma transport_law {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [Group B] [IsTopologicalGroup B] (e : A ≃ₜ B) :
    letI := e.toEquiv.group
    IsTopologicalGroup A := by
  letI := e.toEquiv.group
  exact { continuous_mul := e.symm.continuous.comp
            ((e.continuous.comp continuous_fst).mul (e.continuous.comp continuous_snd))
          continuous_inv := e.symm.continuous.comp e.continuous.inv }

lemma abelian_case : H1 := by
  intro M _ _ _ x G _ _ _ _ _ _ _ hc
  letI : IsMulCommutative G := hc
  let N := MulAction.stabilizer G x
  let f : G ⧸ N → M := MulAction.ofQuotientStabilizer G x
  have hf : Function.Bijective f := by
    refine ⟨MulAction.injective_ofQuotientStabilizer G x, ?_⟩
    intro y
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G x y
    exact ⟨QuotientGroup.mk a, ha⟩
  have hcont : Continuous f := by
    apply (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
    exact continuous_id.smul continuous_const
  have hopen : IsOpenMap f := by
    intro U hU
    have he : f '' U = (fun a : G => a • x) '' ((QuotientGroup.mk : G → G ⧸ N) ⁻¹' U) := by
      change f '' U = (f ∘ QuotientGroup.mk) '' _
      rw [Set.image_comp, Set.image_preimage_eq _ QuotientGroup.mk_surjective]
    rw [he]
    exact isOpenMap_smul_of_sigmaCompact x _ (hU.preimage (QuotientGroup.isQuotientMap_mk N).continuous)
  let e : (G ⧸ N) ≃ₜ M := (Equiv.ofBijective f hf).toHomeomorphOfContinuousOpen hcont hopen
  -- Transport the group structure without changing the given topology.
  exact ⟨e.symm.toEquiv.group, transport_law e.symm⟩

open TopologicalSpace in
lemma small_space (X : Type*) [TopologicalSpace X] [SecondCountableTopology X]
    [T2Space X] : Small.{0} X := by
  let f (x : X) : Set ℕ := {n | ∃ U : countableBasis X, Encodable.encode U = n ∧ x ∈ U.val}
  apply small_of_injective (f := f)
  intro x y h
  by_contra hne
  obtain ⟨U, hu, hx, hsub⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
    (show x ∈ ({y} : Set X)ᶜ from hne) isClosed_singleton.isOpen_compl
  let V : countableBasis X := ⟨U, hu⟩
  have hy : Encodable.encode V ∈ f y := h ▸ (show Encodable.encode V ∈ f x from ⟨V, rfl, hx⟩)
  obtain ⟨W, hw, hyw⟩ := hy
  have he : W = V := Encodable.encode_injective hw
  subst W
  exact hsub hyw rfl

lemma finite_derived {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) (h : Finite ↥(commutator (FundamentalGroup X x))) :
    Finite ↥(commutator (FundamentalGroup Y (e x))) := by
  let f := FundamentalGroup.map (⟨e, e.continuous⟩ : C(X,Y)) x
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    let l : Path x x := (p.map e.symm.continuous).cast (e.symm_apply_apply x).symm
      (e.symm_apply_apply x).symm
    refine ⟨Path.Homotopic.Quotient.mk l, ?_⟩
    change Path.Homotopic.Quotient.mk (l.map e.continuous) = Path.Homotopic.Quotient.mk p
    congr 1
    ext t
    exact e.apply_symm_apply (p t)
  have he : (commutator (FundamentalGroup X x)).map f = commutator (FundamentalGroup Y (e x)) := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hf, commutator_def]
  rw [← he]
  exact ((Set.toFinite (commutator (FundamentalGroup X x) : Set (FundamentalGroup X x))).image f).to_subtype

lemma transport_action {G L X Y : Type*} [Group G] [Group L]
    [TopologicalSpace G] [TopologicalSpace L] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X]
    (p : L ≃* G) (hp : Continuous p) (e : Y ≃ₜ X) :
    ∃ a : MulAction L Y, letI := a; ContinuousSMul L Y ∧ MulAction.IsPretransitive L Y := by
  letI : MulAction L Y := {
    smul := fun l y => e.symm (p l • e y)
    one_smul := by
      intro y
      change e.symm (p 1 • e y) = y
      simp
    mul_smul := by
      intro a b y
      change e.symm (p (a * b) • e y) = e.symm (p a • e (e.symm (p b • e y)))
      simp [mul_smul] }
  refine ⟨inferInstance, ⟨?_⟩, ⟨?_⟩⟩
  · exact e.symm.continuous.comp ((hp.comp continuous_fst).smul (e.continuous.comp continuous_snd))
  · intro y z
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (e y) (e z)
    refine ⟨p.symm g, ?_⟩
    change e.symm (p (p.symm g) • e y) = z
    rw [p.apply_symm_apply, hg, e.symm_apply_apply]

lemma small_case (h1 : H1) (h2 : H2) (m : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [ConnectedSpace M] [CompactSpace M] (x : M)
    (g : ℕ) (G : Type) [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace (EuclideanSpace ℝ (Fin g)) G]
    [IsTopologicalGroup G] [MulAction G M] [ContinuousSMul G M] [MulAction.IsPretransitive G M]
    (hfin : Finite ↥(commutator (FundamentalGroup M x))) :
    ∃ (K : Type) (_ : Group K) (_ : TopologicalSpace K),
      T2Space K ∧ CompactSpace K ∧ IsTopologicalGroup K ∧
      (∃ _ : MulAction K M, ContinuousSMul K M ∧ MulAction.IsPretransitive K M) := by
  by_cases hc : IsMulCommutative G
  · have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin g)) G
    obtain ⟨law, ht⟩ := h1 M x G hc
    exact ⟨M, law, inferInstance, inferInstance, inferInstance, ht,
      inferInstance, inferInstance, inferInstance⟩
  · exact h2 m M x g G hc hfin

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_410058.main := by
  intro h1 h2 m M _ _ _ _ _ _ x g G _ _ _ _ _ _ _ _ _ hfin
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 g) ∞
  have : Small.{0} M := small_space M
  have : Small.{0} G := small_space G
  let A := Shrink.{0} M
  let B := Shrink.{0} G
  letI : TopologicalSpace A := (equivShrink.{0} M).symm.topologicalSpace
  letI : TopologicalSpace B := (equivShrink.{0} G).symm.topologicalSpace
  let e : A ≃ₜ M := (equivShrink.{0} M).symm.homeomorph
  let d : B ≃ₜ G := (equivShrink.{0} G).symm.homeomorph
  have : T2Space A := e.symm.t2Space
  have : T2Space B := d.symm.t2Space
  have : SecondCountableTopology A := e.secondCountableTopology
  have : SecondCountableTopology B := d.secondCountableTopology
  have : ConnectedSpace A := e.connectedSpace_iff.mpr inferInstance
  have : CompactSpace A := e.symm.compactSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin m)) A := e.symm.chartedSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin g)) B := d.symm.chartedSpace
  letI : Group B := d.toEquiv.group
  have : IsTopologicalGroup B := transport_law d
  obtain ⟨a, ha, ht⟩ := transport_action d.toEquiv.mulEquiv d.continuous e
  obtain ⟨K, k, t, hK, hC, hT, act, hact, htrans⟩ :=
    small_case h1 h2 m A (e.symm x) g B (finite_derived e.symm x hfin)
  refine ⟨ULift K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  exact transport_action (G := K) { Equiv.ulift with map_mul' := by intros; rfl }
    continuous_uliftDown e.symm

end OMA.R_mo_410058_R1
