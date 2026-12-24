import OMAStatements.S_mo_70246

-- Credit: @pankajarm

open OMA.S_mo_70246
open scoped TensorProduct Pointwise

namespace OMA.P_mo_70246

variable {A G C : Type*} [CommRing A] [Group G] [MulSemiringAction G A]
  [CommRing C] [Algebra (InvariantRing A G) C]


def act : MulSemiringAction G (AtlasRing A G C) where
  smul g x := atlasAction A G C g x
  one_smul x := by
    change atlasAction A G C 1 x = x
    induction x using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul c a =>
      change c ⊗ₜ[InvariantRing A G] ((1 : G) • a) = c ⊗ₜ[InvariantRing A G] a
      rw [one_smul]
    | add x y hx hy => simp only [map_add, hx, hy]
  mul_smul g h x := by
    change atlasAction A G C (g * h) x = atlasAction A G C g (atlasAction A G C h x)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c a =>
      change c ⊗ₜ[InvariantRing A G] ((g * h) • a) =
        c ⊗ₜ[InvariantRing A G] (g • h • a)
      rw [mul_smul]
    | add x y hx hy => simp only [map_add, hx, hy]
  smul_zero g := map_zero _
  smul_add g x y := map_add _ _ _
  smul_one g := map_one _
  smul_mul g x y := map_mul _ _ _

theorem fixed_lifts [Finite G] [Module.Flat (InvariantRing A G) C]
    (x : AtlasRing A G C) (hx : ∀ g : G, atlasAction A G C g x = x) :
    ∃ c : C, atlasProjection A G C c = x := by
  classical
  letI := Fintype.ofFinite G
  let R := InvariantRing A G
  let f : R →ₗ[R] A := Algebra.linearMap R A
  let d : A →ₗ[R] (G → A) := LinearMap.pi fun g =>
    (MulSemiringAction.toAlgHom R A g).toLinearMap - LinearMap.id
  have hd : Function.Exact f d := by
    intro a
    change d a = 0 ↔ a ∈ Set.range f
    constructor
    · intro ha
      refine ⟨⟨a, fun g => ?_⟩, rfl⟩
      have h := congrFun ha g
      change g • a - a = 0 at h
      exact sub_eq_zero.mp h
    · rintro ⟨r, rfl⟩
      funext g
      change g • (r : A) - (r : A) = 0
      exact sub_eq_zero.mpr (r.property g)
  have ht := Module.Flat.lTensor_exact C hd
  have hz : d.lTensor C x = 0 := by
    let e := TensorProduct.piRight R C C (fun _ : G => A)
    apply e.injective
    rw [map_zero]
    funext g
    have he : ∀ y : AtlasRing A G C,
        e (d.lTensor C y) g = atlasAction A G C g y - y := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul c a =>
        change c ⊗ₜ[R] (g • a - a) = c ⊗ₜ[R] (g • a) - c ⊗ₜ[R] a
        rw [TensorProduct.tmul_sub]
      | add y z hy hz =>
        simp only [map_add, Pi.add_apply, hy, hz, sub_add_sub_comm]
    rw [he, hx, sub_self]
    rfl
  obtain ⟨y, hy⟩ := (ht x).mp hz
  refine ⟨TensorProduct.rid R C y, ?_⟩
  calc
    _ = f.lTensor C ((TensorProduct.rid R C y) ⊗ₜ[R] (1 : R)) := rfl
    _ = x := by rw [← TensorProduct.rid_symm_apply, LinearEquiv.symm_apply_apply, hy]

theorem descend [Finite G] [Module.Flat (InvariantRing A G) C] (V : Type*) :
    Function.Bijective (unitOnSections A G C V) := by
  classical
  let R := InvariantRing A G
  let B := AtlasRing A G C
  let π := atlasProjection A G C
  let p := PrimeSpectrum.comap π
  letI : Algebra.IsInvariant R A G := ⟨fun a ha => ⟨⟨a, ha⟩, rfl⟩⟩
  letI : Algebra.IsIntegral R A := Algebra.IsInvariant.isIntegral R A G
  have hi : π.IsIntegral := by
    change (algebraMap C B).IsIntegral
    exact fun b => Algebra.IsIntegral.isIntegral b
  have hinj : Function.Injective π := by
    exact Algebra.TensorProduct.includeLeft_injective (S := R)
      (B := A) Subtype.val_injective
  have hp : Function.Surjective p := hi.comap_surjective hinj
  have hq : Topology.IsQuotientMap p :=
    (PrimeSpectrum.isClosedMap_comap_of_isIntegral π hi).isQuotientMap
      (PrimeSpectrum.continuous_comap π) hp
  letI : MulSemiringAction G B := act
  letI : SMulCommClass G C B := ⟨fun g c b => by
    simp only [Algebra.smul_def]
    change atlasAction A G C g (π c * b) = π c * atlasAction A G C g b
    rw [map_mul]
    congr 1
    simp [π, atlasProjection, atlasAction, Algebra.TensorProduct.includeLeftRingHom]⟩
  letI : Algebra.IsInvariant C B G := ⟨fixed_lifts⟩
  constructor
  · intro s t h
    ext c
    obtain ⟨b, rfl⟩ := hp c
    exact congrArg (fun z : QuotientStackSections A G C V => z.val b) h
  · intro s
    have hf : ∀ x y, p x = p y → s.val x = s.val y := by
      intro x y hxy
      have hxy' : x.asIdeal.under C = y.asIdeal.under C :=
        congrArg PrimeSpectrum.asIdeal hxy
      obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq C B G
        x.asIdeal y.asIdeal hxy'
      have he : PrimeSpectrum.comap (atlasAction A G C g⁻¹) x = y := by
        apply PrimeSpectrum.ext
        rw [hg]
        ext b
        change g⁻¹ • b ∈ x.asIdeal ↔ b ∈ g • x.asIdeal
        exact Ideal.mem_pointwise_smul_iff_inv_smul_mem.symm
      simpa only [he] using (s.property g⁻¹ x).symm
    let f : PrimeSpectrum C → V := fun c => s.val ((hp c).choose)
    have hfp : ∀ x, f (p x) = s.val x := fun x => hf _ _ (hp (p x)).choose_spec
    have hloc : IsLocallyConstant f := by
      intro u
      apply hq.isCoinducing.isOpen_preimage.mp
      change IsOpen ((f ∘ p) ⁻¹' u)
      rw [show f ∘ p = s.val from funext hfp]
      exact s.val.isLocallyConstant u
    refine ⟨⟨f, hloc⟩, Subtype.ext ?_⟩
    ext x
    exact hfp x

end OMA.P_mo_70246

theorem OMA.solution : type_of% @OMA.S_mo_70246.main := by
  intro K A G _ _ _ _ _ _ _ _ _ ℓ _ _ C _ _ _
  exact OMA.P_mo_70246.descend (Padic ℓ)
