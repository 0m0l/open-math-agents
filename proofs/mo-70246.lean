import OMAStatements.S_mo_70246
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct Pointwise
open OMA.S_mo_70246

section x216w7

variable (A G : Type*) [CommRing A] [Group G] [MulSemiringAction G A]
variable (C : Type*) [CommRing C] [Algebra (InvariantRing A G) C]

theorem x216w7_act_tmul (g : G) (c : C) (a : A) :
    atlasAction A G C g (c ⊗ₜ a) = c ⊗ₜ (g • a) := rfl

theorem x216w7_act_one (t : AtlasRing A G C) : atlasAction A G C 1 t = t := by
  induction t using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul c a => rw [x216w7_act_tmul, one_smul]
  | add x y hx hy => rw [map_add, hx, hy]

theorem x216w7_act_mul (g h : G) (t : AtlasRing A G C) :
    atlasAction A G C (g * h) t = atlasAction A G C g (atlasAction A G C h t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c a => rw [x216w7_act_tmul, x216w7_act_tmul, x216w7_act_tmul, mul_smul]
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]

def x216w7_action : MulSemiringAction G (AtlasRing A G C) where
  smul g t := atlasAction A G C g t
  one_smul := x216w7_act_one A G C
  mul_smul := x216w7_act_mul A G C
  smul_zero g := map_zero (atlasAction A G C g)
  smul_add g := map_add (atlasAction A G C g)
  smul_one g := map_one (atlasAction A G C g)
  smul_mul g := map_mul (atlasAction A G C g)

theorem x216w7_act_alg (g : G) (c : C) :
    atlasAction A G C g (algebraMap C (AtlasRing A G C) c) = algebraMap C (AtlasRing A G C) c := by
  change atlasAction A G C g (c ⊗ₜ 1) = c ⊗ₜ 1
  rw [x216w7_act_tmul, smul_one]

theorem x216w7_smulComm :
    @SMulCommClass G C (AtlasRing A G C) (x216w7_action A G C).toSMul _ := by
  let _ := x216w7_action A G C
  constructor
  intro g c t
  change atlasAction A G C g (c • t) = c • atlasAction A G C g t
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, x216w7_act_alg]

/-- the inclusion of invariants -/
def x216w7_iota : InvariantRing A G →ₗ[InvariantRing A G] A := Algebra.linearMap _ A

/-- the difference map -/
def x216w7_delta : A →ₗ[InvariantRing A G] (G → A) :=
  LinearMap.pi (fun g => (MulSemiringAction.toAlgHom (InvariantRing A G) A g).toLinearMap -
    LinearMap.id)

theorem x216w7_exact :
    Function.Exact (x216w7_iota A G) (x216w7_delta A G) := by
  intro a
  constructor
  · intro h
    have hfix : ∀ g : G, g • a = a := by
      intro g
      have := congrFun h g
      simp only [x216w7_delta, LinearMap.pi_apply, LinearMap.sub_apply, AlgHom.toLinearMap_apply,
        MulSemiringAction.toAlgHom_apply, LinearMap.id_apply, Pi.zero_apply] at this
      exact sub_eq_zero.mp this
    exact ⟨⟨a, hfix⟩, rfl⟩
  · rintro ⟨r, rfl⟩
    funext g
    simp only [x216w7_delta, x216w7_iota, LinearMap.pi_apply, LinearMap.sub_apply,
      AlgHom.toLinearMap_apply, MulSemiringAction.toAlgHom_apply, LinearMap.id_apply,
      Pi.zero_apply, Algebra.linearMap_apply]
    exact sub_eq_zero.mpr (r.2 g)

theorem x216w7_iota_inj : Function.Injective (x216w7_iota A G) := Subtype.val_injective

theorem x216w7_lTensor_iota (x : C ⊗[InvariantRing A G] InvariantRing A G) :
    (x216w7_iota A G).lTensor C x =
      algebraMap C (AtlasRing A G C) (TensorProduct.rid (InvariantRing A G) C x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c r =>
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    change c ⊗ₜ (algebraMap (InvariantRing A G) A r) = (r • c) ⊗ₜ 1
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]

theorem x216w7_delta_tensor (t : AtlasRing A G C) (g : G) :
    TensorProduct.piRightHom (InvariantRing A G) (InvariantRing A G) C (fun _ : G => A)
      ((x216w7_delta A G).lTensor C t) g = atlasAction A G C g t - t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply, sub_zero]
  | tmul c a =>
    rw [LinearMap.lTensor_tmul, TensorProduct.piRightHom_tmul, x216w7_act_tmul]
    simp only [x216w7_delta, LinearMap.pi_apply, LinearMap.sub_apply, AlgHom.toLinearMap_apply,
      MulSemiringAction.toAlgHom_apply, LinearMap.id_apply]
    rw [TensorProduct.tmul_sub]
  | add x y hx hy =>
    rw [map_add, map_add, Pi.add_apply, hx, hy, map_add]
    abel

variable [Module.Flat (InvariantRing A G) C]

theorem x216w7_alg_inj : Function.Injective (algebraMap C (AtlasRing A G C)) := by
  intro c1 c2 h
  have hi := Module.Flat.lTensor_preserves_injective_linearMap (M := C) (x216w7_iota A G)
    (x216w7_iota_inj A G)
  have e := TensorProduct.rid (InvariantRing A G) C
  have h1 := x216w7_lTensor_iota A G C ((TensorProduct.rid (InvariantRing A G) C).symm c1)
  have h2 := x216w7_lTensor_iota A G C ((TensorProduct.rid (InvariantRing A G) C).symm c2)
  rw [LinearEquiv.apply_symm_apply] at h1 h2
  have := hi (h1.trans (h.trans h2.symm))
  simpa using congrArg (TensorProduct.rid (InvariantRing A G) C) this

theorem x216w7_invariant [Finite G] (t : AtlasRing A G C)
    (ht : ∀ g : G, atlasAction A G C g t = t) :
    ∃ c : C, algebraMap C (AtlasRing A G C) c = t := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hex := Module.Flat.lTensor_exact C (x216w7_exact A G)
  have h0 : (x216w7_delta A G).lTensor C t = 0 := by
    apply (TensorProduct.piRight (InvariantRing A G) (InvariantRing A G) C (fun _ : G => A)).injective
    rw [map_zero]
    funext g
    rw [TensorProduct.piRight_apply, x216w7_delta_tensor, ht g, sub_self]
    rfl
  obtain ⟨x, hx⟩ := (hex t).mp h0
  exact ⟨_, (x216w7_lTensor_iota A G C x).symm.trans hx⟩


theorem x216w7_isInv [Finite G] :
    @Algebra.IsInvariant C (AtlasRing A G C) G _ _ _ _ (x216w7_action A G C) := by
  let _ := x216w7_action A G C
  exact ⟨fun t ht => x216w7_invariant A G C t ht⟩

theorem x216w7_integral [Finite G] : Algebra.IsIntegral C (AtlasRing A G C) := by
  let _ := x216w7_action A G C
  have := x216w7_isInv A G C
  exact Algebra.IsInvariant.isIntegral C (AtlasRing A G C) G

theorem x216w7_surj [Finite G] :
    Function.Surjective (PrimeSpectrum.comap (atlasProjection A G C)) := by
  have := x216w7_integral A G C
  intro q
  obtain ⟨Q, -, hQ, hQq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := AtlasRing A G C)
    q.asIdeal ⊥ (by
      intro c hc
      have : algebraMap C (AtlasRing A G C) c = 0 := hc
      rw [← map_zero (algebraMap C (AtlasRing A G C))] at this
      rw [x216w7_alg_inj A G C this]
      exact q.asIdeal.zero_mem)
  exact ⟨⟨Q, hQ⟩, PrimeSpectrum.ext hQq⟩

theorem x216w7_closed [Finite G] :
    IsClosedMap (PrimeSpectrum.comap (atlasProjection A G C)) := by
  have := x216w7_integral A G C
  exact PrimeSpectrum.isClosedMap_comap_of_isIntegral _ (fun x => Algebra.IsIntegral.isIntegral x)

theorem x216w7_orbit [Finite G] (x y : PrimeSpectrum (AtlasRing A G C))
    (h : PrimeSpectrum.comap (atlasProjection A G C) x = PrimeSpectrum.comap (atlasProjection A G C) y) :
    ∃ g : G, y = PrimeSpectrum.comap (atlasAction A G C g) x := by
  let _ := x216w7_action A G C
  have := x216w7_isInv A G C
  have := x216w7_smulComm A G C
  have hxy : x.asIdeal.under C = y.asIdeal.under C := congrArg PrimeSpectrum.asIdeal h
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq C (AtlasRing A G C) G
    x.asIdeal y.asIdeal hxy
  refine ⟨g⁻¹, PrimeSpectrum.ext ?_⟩
  rw [hg, Ideal.pointwise_smul_eq_comap]
  rfl

end x216w7

theorem x216w7_bij (A G : Type*) [CommRing A] [Group G] [MulSemiringAction G A] [Finite G]
    (C : Type*) [CommRing C] [Algebra (InvariantRing A G) C] [Module.Flat (InvariantRing A G) C]
    (V : Type*) : Function.Bijective (unitOnSections A G C V) := by
  set π := PrimeSpectrum.comap (atlasProjection A G C) with hπ
  have hsurj := x216w7_surj A G C
  have hq : Topology.IsQuotientMap π :=
    (x216w7_closed A G C).isQuotientMap (PrimeSpectrum.continuous_comap _) hsurj
  constructor
  · intro s1 s2 h
    ext q
    obtain ⟨x, rfl⟩ := hsurj q
    have := congrArg (fun s : QuotientStackSections A G C V => s.1 x) h
    exact this
  · rintro ⟨s, hs⟩
    have hfib : ∀ x y, π x = π y → s x = s y := by
      intro x y hxy
      obtain ⟨g, rfl⟩ := x216w7_orbit A G C x y hxy
      exact (hs g x).symm
    let t : PrimeSpectrum C → V := fun q => s (Classical.choose (hsurj q))
    have ht : ∀ x, t (π x) = s x := fun x => hfib _ _ (Classical.choose_spec (hsurj (π x)))
    have htl : IsLocallyConstant t := by
      rw [IsLocallyConstant.iff_isOpen_fiber]
      intro v
      rw [← hq.isOpen_preimage]
      have : π ⁻¹' (t ⁻¹' {v}) = s ⁻¹' {v} := by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, ht]
      rw [this]
      exact s.isLocallyConstant.isOpen_fiber v
    refine ⟨⟨t, htl⟩, Subtype.ext ?_⟩
    ext x
    exact ht x

theorem OMA.solution : type_of% @OMA.S_mo_70246.main := by
  intro K A G _ _ _ _ _ _ _ _ _ _ _ _ C _ _ _
  exact x216w7_bij A G C _
