import OMAStatements.S_mo_334882

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OMA.S_mo_334882

namespace OMA.P_mo_334882

noncomputable section

universe u

variable (k : Type u) [Field k]

/-- The base and the coordinate ring of the special fiber are both dual numbers. -/
abbrev D := QuadraticAlgebra k 0 0
abbrev ε : D k := QuadraticAlgebra.omega
/-- The total space has coordinate ring obtained by adjoining t with t² = ε. -/
abbrev B := QuadraticAlgebra (D k) (ε k) 0
abbrev t : B k := QuadraticAlgebra.omega

def residue : D k →ₐ[k] k where
  toFun := QuadraticAlgebra.re
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' x y := by simp
  commutes' _ := rfl

lemma unit_of_re_ne_zero (z : D k) (hz : z.re ≠ 0) : IsUnit z := by
  apply IsUnit.of_mul_eq_one (⟨z.re⁻¹, -(z.im * z.re⁻¹ * z.re⁻¹)⟩ : D k)
  apply QuadraticAlgebra.ext
  · rw [QuadraticAlgebra.re_mul, zero_mul, zero_mul, add_zero]
    exact mul_inv_cancel₀ hz
  · rw [QuadraticAlgebra.im_mul, zero_mul, zero_mul, add_zero]
    change z.re * -(z.im * z.re⁻¹ * z.re⁻¹) + z.im * z.re⁻¹ = 0
    field_simp; ring

instance localD : IsLocalRing (D k) := by
  apply IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add
  intro x y h
  by_cases hx : x.re = 0
  · right
    apply unit_of_re_ne_zero k
    have hn := isUnit_iff_ne_zero.mp (h.map (residue k))
    change x.re + y.re ≠ 0 at hn
    simpa only [hx, zero_add] using hn
  · exact Or.inl (unit_of_re_ne_zero k _ hx)

def reduction : B k →+* D k where
  toFun z := ⟨z.re.re, z.im.re⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    apply QuadraticAlgebra.ext <;> simp

section Scaling

variable [CharZero k]

def scale : D k ≃+* D k where
  toFun z := ⟨z.re, 2 * z.im⟩
  invFun z := ⟨z.re, z.im / 2⟩
  left_inv z := by
    apply QuadraticAlgebra.ext
    · rfl
    · change 2 * z.im / 2 = z.im
      field_simp
  right_inv z := by
    apply QuadraticAlgebra.ext
    · rfl
    · change 2 * (z.im / 2) = z.im
      field_simp
  map_add' x y := by
    apply QuadraticAlgebra.ext
    · rfl
    · simp [mul_add]
  map_mul' x y := by
    apply QuadraticAlgebra.ext
    · simp
    · simp; ring

end Scaling

abbrev q := CommRingCat.ofHom (residue k).toRingHom
abbrev j := CommRingCat.ofHom (algebraMap (D k) (B k))
abbrev g := CommRingCat.ofHom (reduction k)
abbrev c := CommRingCat.ofHom (algebraMap k (D k))

lemma relation : t k * t k = algebraMap (D k) (B k) (ε k) :=
  QuadraticAlgebra.omega_mul_omega_eq_mk.trans rfl

lemma ker_reduction (z : B k) (hz : reduction k z = 0) :
    ∃ w : B k, z = algebraMap (D k) (B k) (ε k) * w := by
  have h₁ : z.re.re = 0 := congrArg QuadraticAlgebra.re hz
  have h₂ : z.im.re = 0 := congrArg QuadraticAlgebra.im hz
  refine ⟨⟨⟨z.re.im, 0⟩, ⟨z.im.im, 0⟩⟩, ?_⟩
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
    simp [h₁, h₂]

/-- The base change to the residue field kills ε in both coefficients. -/
lemma pushoutReduction : IsPushout (j k) (q k) (g k) (c k) := by
  have hw : (j k) ≫ (g k) = (q k) ≫ (c k) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    rfl
  have hg : Function.Surjective (reduction k) := fun x =>
    ⟨⟨⟨x.re, 0⟩, ⟨x.im, 0⟩⟩, by cases x; rfl⟩
  have hq : Function.Surjective (residue k) := fun x => ⟨⟨x, 0⟩, rfl⟩
  have liftCocone (s' : PushoutCocone (j k) (q k)) :
      ∃ d : CommRingCat.of (D k) ⟶ s'.pt, (g k) ≫ d = s'.inl ∧ (c k) ≫ d = s'.inr := by
    have hz : s'.inl (algebraMap (D k) (B k) (ε k)) = 0 := by
      have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s'.condition) (ε k)
      change s'.inl (algebraMap (D k) (B k) (ε k)) = s'.inr (residue k (ε k)) at h
      rw [show residue k (ε k) = 0 by rfl, map_zero] at h
      exact h
    have hk : RingHom.ker (reduction k) ≤ RingHom.ker s'.inl.hom := by
      intro z hz'
      obtain ⟨w, rfl⟩ := ker_reduction k z (RingHom.mem_ker.mp hz')
      rw [RingHom.mem_ker, map_mul]
      change s'.inl (algebraMap (D k) (B k) (ε k)) * s'.inl w = 0
      rw [hz, zero_mul]
    let d := CommRingCat.ofHom (((reduction k).liftOfSurjective hg) ⟨s'.inl.hom, hk⟩)
    have hd : (g k) ≫ d = s'.inl := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro z
      exact (reduction k).liftOfSurjective_comp_apply hg ⟨s'.inl.hom, hk⟩ z
    refine ⟨d, hd, ?_⟩
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨a, rfl⟩ := hq x
    have hh : (q k) ≫ ((c k) ≫ d) = (q k) ≫ s'.inr := by
      rw [← Category.assoc, ← hw, Category.assoc, hd, s'.condition]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hh) a
  classical
  apply IsPushout.of_isColimit' ⟨hw⟩
  refine PushoutCocone.IsColimit.mk hw (fun s' => (liftCocone s').choose)
    (fun s' => (liftCocone s').choose_spec.1) (fun s' => (liftCocone s').choose_spec.2) ?_
  intro s' m hm _
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  obtain ⟨a, rfl⟩ := hg z
  exact DFunLike.congr_fun
    (congrArg CommRingCat.Hom.hom (hm.trans (liftCocone s').choose_spec.1.symm)) a

variable [CharZero k]

abbrev s := CommRingCat.ofHom (scale k).toRingHom

abbrev scaleIso := (scale k).toCommRingCatIso

lemma pushoutScaled : IsPushout (j k) (q k) ((g k) ≫ (s k)) (c k) :=
  (pushoutReduction k).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (scaleIso k)
    (by simp) (by simp) (by rw [Iso.refl_hom, Category.id_comp]; rfl) (by
      simp only [Iso.refl_hom, Category.id_comp]
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro z
      change (⟨z, 2 * 0⟩ : D k) = ⟨z, 0⟩
      simp)

abbrev X : Over (Spec (CommRingCat.of k)) := Over.mk (Spec.map (c k))
abbrev r := Spec.map (q k)
abbrev Y : Over (Spec (CommRingCat.of (D k))) := Over.mk (Spec.map (j k))

def family : Family (r k) (X k) where
  obj := Y k
  flat := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat (D k) (B k)))
  hasMarking :=
    ⟨Spec.map (g k), isPullback_SpecMap_of_isPushout (j k) (q k) (g k) (c k) (pushoutReduction k)⟩

def first : Deformation (r k) (X k) :=
  ⟨family k, Spec.map (g k), isPullback_SpecMap_of_isPushout (j k) (q k) (g k) (c k) (pushoutReduction k)⟩

def second : Deformation (r k) (X k) :=
  ⟨family k, Spec.map ((g k) ≫ (s k)), isPullback_SpecMap_of_isPushout (j k) (q k) ((g k) ≫ (s k)) (c k) (pushoutScaled k)⟩

/-- A lift of scaling would make the coefficient of ε in the square equal to both 4 and 1. -/
lemma noLift (f : B k →+* B k) (hf : f.comp (algebraMap (D k) (B k)) = algebraMap (D k) (B k))
    (hg : (reduction k).comp f = (scale k).toRingHom.comp (reduction k)) : False := by
  have ht : reduction k (f (t k)) = scale k (reduction k (t k)) := DFunLike.congr_fun hg (t k)
  have h₁ : (f (t k)).re.re = 0 := congrArg QuadraticAlgebra.re ht
  have h₂ : (f (t k)).im.re = 2 := by
    have hh := congrArg QuadraticAlgebra.im ht
    change (f (t k)).im.re = 2 * (1 : k) at hh
    simpa only [mul_one] using hh
  have hsq : f (t k) * f (t k) = algebraMap (D k) (B k) (ε k) := by
    rw [← map_mul, relation]
    exact DFunLike.congr_fun hf (ε k)
  have h := congrArg (fun z : B k => z.re.im) hsq
  simp [h₁, h₂] at h
  norm_num at h

lemma differentMarkings : ¬ (deformationIso (r k) (X k)).r (first k) (second k) := by
  rintro ⟨e, he⟩
  have hbase : e.hom.left ≫ Spec.map (j k) = Spec.map (j k) := Over.w e.hom
  change Spec.map (g k) ≫ e.hom.left = Spec.map ((g k) ≫ (s k)) at he
  obtain ⟨F, hF⟩ := Spec.map_surjective (R := CommRingCat.of (B k))
    (S := CommRingCat.of (B k)) e.hom.left
  have hf : j k ≫ F = j k := by
    apply Spec.map_injective
    rw [Spec.map_comp, hF]
    exact hbase
  have hg : F ≫ g k = g k ≫ s k := by
    apply Spec.map_injective
    rw [Spec.map_comp F (g k), hF]
    exact he
  exact noLift k F.hom (congrArg CommRingCat.Hom.hom hf) (congrArg CommRingCat.Hom.hom hg)

lemma forget_not_injective : ¬ Function.Injective (forget (r k) (X k)) := by
  intro hinj
  have he : Quotient.mk (deformationIso (r k) (X k)) (first k) = Quotient.mk (deformationIso (r k) (X k)) (second k) :=
    hinj rfl
  exact differentMarkings k (Quotient.exact he)

instance : CharZero (ULift.{u} ℚ) :=
  (ULift.ringEquiv : ULift.{u} ℚ ≃+* ℚ).toRingHom.charZero

abbrev K := AlgebraicClosure (ULift.{u} ℚ)

instance artinianD : IsArtinianRing (D k) := IsArtinianRing.of_finite k (D k)

end

end OMA.P_mo_334882

open OMA.P_mo_334882

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334882.main) := by
  intro h
  exact forget_not_injective _ (h K (D _) (residue _) (X _)).1
