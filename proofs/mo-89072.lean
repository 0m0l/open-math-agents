import OMAStatements.S_mo_89072

namespace OMA.P_mo_89072

open OMA.S_mo_89072
open scoped TensorProduct

private inductive M : Type
  | one
  | e
  deriving DecidableEq

private instance : CommMonoid M where
  mul
    | .one, x => x
    | x, .one => x
    | .e, .e => .e
  one := .one
  mul_assoc := by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl
  one_mul := by rintro ⟨⟩ <;> rfl
  mul_one := by rintro ⟨⟩ <;> rfl
  mul_comm := by rintro ⟨⟩ ⟨⟩ <;> rfl

private inductive N : Type
  | one
  | e
  | n
  deriving DecidableEq

private instance : Monoid N where
  mul
    | .one, x => x
    | x, .one => x
    | _, _ => .e
  one := .one
  mul_assoc := by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl
  one_mul := by rintro ⟨⟩ <;> rfl
  mul_one := by rintro ⟨⟩ <;> rfl

private def f : M →* N where
  toFun
    | .one => .one
    | .e => .e
  map_one' := rfl
  map_mul' := by rintro ⟨⟩ ⟨⟩ <;> rfl

private def g : N →* M where
  toFun
    | .one => .one
    | .e => .e
    | .n => .e
  map_one' := rfl
  map_mul' := by rintro ⟨⟩ ⟨⟩ <;> rfl

private lemma gf_id (m : M) : g (f m) = m := by
  rcases m with _ | _ <;> rfl

private lemma e_mul_n (k : N) : N.e * k = N.e := by
  rcases k with _ | _ | _ <;> rfl

private lemma mapDomain_smul {A B : Type} [Monoid A] [Monoid B] (h : A →* B)
    (c : ℤ) (p : MonoidAlgebra ℤ A) :
    MonoidAlgebra.mapDomainRingHom ℤ h (c • p) = c • MonoidAlgebra.mapDomainRingHom ℤ h p :=
  _root_.map_smul (MonoidAlgebra.mapDomainAlgHom ℤ ℤ h) c p

private lemma coeff_n_e_mul (x : MonoidAlgebra ℤ N) :
    (MonoidAlgebra.single N.e (1 : ℤ) * x).coeff N.n = 0 := by
  induction x using MonoidAlgebra.induction_on with
  | of k =>
    simp only [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul, e_mul_n]
    simp [MonoidAlgebra.coeff_single]
  | add p q hp hq =>
    simp [mul_add, hp, hq]
  | smul c p hp =>
    rw [Algebra.mul_smul_comm, MonoidAlgebra.coeff_smul, Finsupp.coe_smul,
      Pi.smul_apply, hp, smul_zero]

section ModN

private noncomputable local instance (priority := high) modN :
    Module (MonoidAlgebra ℤ M) (MonoidAlgebra ℤ N) :=
  Module.compHom (MonoidAlgebra ℤ N) (MonoidAlgebra.mapDomainRingHom ℤ f)

private noncomputable def i₀ :
    MonoidAlgebra ℤ N →ₗ[MonoidAlgebra ℤ M] MonoidAlgebra ℤ M where
  toFun := MonoidAlgebra.mapDomainRingHom ℤ g
  map_add' := fun x y => map_add _ x y
  map_smul' := fun r x => by
    change MonoidAlgebra.mapDomainRingHom ℤ g
      (MonoidAlgebra.mapDomainRingHom ℤ f r * x) =
      r * MonoidAlgebra.mapDomainRingHom ℤ g x
    rw [map_mul]
    have h : MonoidAlgebra.mapDomainRingHom ℤ g
        (MonoidAlgebra.mapDomainRingHom ℤ f r) = r := by
      induction r using MonoidAlgebra.induction_on with
      | of m => simp [gf_id]
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | smul c p hp => rw [mapDomain_smul, mapDomain_smul, hp]
    rw [h]

private noncomputable def i₁ :
    MonoidAlgebra ℤ N →ₗ[MonoidAlgebra ℤ M] MonoidAlgebra ℤ M :=
  let u : MonoidAlgebra ℤ M := 1 - MonoidAlgebra.single M.e 1
  { toFun := fun x => (x.coeff N.n) • u
    map_add' := fun x y => by simp [MonoidAlgebra.coeff_add, add_smul]
    map_smul' := fun r x => by
      change ((MonoidAlgebra.mapDomainRingHom ℤ f r * x).coeff N.n) • u =
        r * ((x.coeff N.n) • u)
      induction r using MonoidAlgebra.induction_on with
      | of m =>
        simp only [MonoidAlgebra.of_apply]
        rcases m with _ | _
        · have h1 : MonoidAlgebra.single M.one (1 : ℤ) = 1 :=
            MonoidAlgebra.one_def.symm
          rw [h1, map_one, one_mul, one_mul]
        · have hf : MonoidAlgebra.mapDomainRingHom ℤ f (MonoidAlgebra.single M.e (1 : ℤ)) =
              MonoidAlgebra.single N.e 1 := by simp [f]
          rw [hf, coeff_n_e_mul, zero_smul]
          have hu : MonoidAlgebra.single M.e (1 : ℤ) * u = 0 := by
            dsimp [u]
            rw [mul_sub, mul_one, MonoidAlgebra.single_mul_single, one_mul]
            have hee : M.e * M.e = M.e := rfl
            rw [hee, sub_self]
          rw [Algebra.mul_smul_comm, hu, smul_zero]
      | add p q hp hq =>
        simp only [map_add, add_mul, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
          add_smul, hp, hq]
      | smul c p hp =>
        rw [mapDomain_smul, smul_mul_assoc, MonoidAlgebra.coeff_smul, Finsupp.coe_smul,
          Pi.smul_apply, smul_assoc, hp, smul_mul_assoc] }

private noncomputable def i :
    MonoidAlgebra ℤ N →ₗ[MonoidAlgebra ℤ M] (Fin 2 → MonoidAlgebra ℤ M) :=
  LinearMap.pi ![i₀, i₁]

private noncomputable def s :
    (Fin 2 → MonoidAlgebra ℤ M) →ₗ[MonoidAlgebra ℤ M] MonoidAlgebra ℤ N where
  toFun := fun v =>
    v 0 • (1 : MonoidAlgebra ℤ N) +
      v 1 • (MonoidAlgebra.single N.n 1 - MonoidAlgebra.single N.e 1)
  map_add' := fun v w => by
    simp only [Pi.add_apply]
    rw [add_smul, add_smul]
    abel
  map_smul' := fun r v => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [smul_add, mul_smul, mul_smul]

private lemma s_comp_i : s.comp i = LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  induction x using MonoidAlgebra.induction_on with
  | of k =>
    simp only [MonoidAlgebra.of_apply]
    change i₀ (MonoidAlgebra.single k 1) • (1 : MonoidAlgebra ℤ N) +
      i₁ (MonoidAlgebra.single k 1) • (MonoidAlgebra.single N.n 1 - MonoidAlgebra.single N.e 1) =
      MonoidAlgebra.single k 1
    rcases k with _ | _ | _
    · have hi0 : i₀ (MonoidAlgebra.single N.one 1) = 1 := by
        simp [i₀, g, show (1 : M) = M.one from rfl, MonoidAlgebra.one_def]
      have hi1 : i₁ (MonoidAlgebra.single N.one 1) = 0 := by
        simp [i₁, MonoidAlgebra.coeff_single]
      rw [hi0, hi1, one_smul, zero_smul, add_zero]
      exact MonoidAlgebra.one_def
    · have hi0 : i₀ (MonoidAlgebra.single N.e 1) = MonoidAlgebra.single M.e 1 := by
        simp [i₀, g]
      have hi1 : i₁ (MonoidAlgebra.single N.e 1) = 0 := by
        simp [i₁, MonoidAlgebra.coeff_single]
      rw [hi0, hi1, zero_smul, add_zero]
      change MonoidAlgebra.mapDomainRingHom ℤ f (MonoidAlgebra.single M.e 1) * 1 =
        MonoidAlgebra.single N.e 1
      simp [f]
    · have hi0 : i₀ (MonoidAlgebra.single N.n 1) = MonoidAlgebra.single M.e 1 := by
        simp [i₀, g]
      have hi1 : i₁ (MonoidAlgebra.single N.n 1) = 1 - MonoidAlgebra.single M.e 1 := by
        simp [i₁, MonoidAlgebra.coeff_single]
      rw [hi0, hi1]
      change MonoidAlgebra.mapDomainRingHom ℤ f (MonoidAlgebra.single M.e 1) * 1 +
        MonoidAlgebra.mapDomainRingHom ℤ f (1 - MonoidAlgebra.single M.e 1) *
          (MonoidAlgebra.single N.n 1 - MonoidAlgebra.single N.e 1) =
        MonoidAlgebra.single N.n 1
      rw [map_sub, map_one]
      have hf : MonoidAlgebra.mapDomainRingHom ℤ f (MonoidAlgebra.single M.e 1) =
          MonoidAlgebra.single N.e 1 := by simp [f]
      rw [hf, mul_one, sub_mul, one_mul, mul_sub, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, one_mul]
      have hen : N.e * N.n = N.e := rfl
      have hee : N.e * N.e = N.e := rfl
      rw [hen, hee, sub_self, sub_zero]
      abel
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
  | smul c p hp =>
    have hsmul : ∀ y : MonoidAlgebra ℤ N, c • y = (c • (1 : MonoidAlgebra ℤ M)) • y := fun y => by
      change c • y = MonoidAlgebra.mapDomainRingHom ℤ f (c • 1) * y
      rw [mapDomain_smul, map_one, smul_one_mul]
    rw [hsmul p, map_smul, map_smul, hp]

private lemma flat_N : Module.Flat (MonoidAlgebra ℤ M) (MonoidAlgebra ℤ N) := by
  have : Module.Projective (MonoidAlgebra ℤ M) (MonoidAlgebra ℤ N) :=
    Module.Projective.of_split i s s_comp_i
  exact Module.Flat.of_projective

section ModZ

private noncomputable local instance modZ : Module (MonoidAlgebra ℤ M) ℤ :=
  Module.compHom ℤ (OMA.S_mo_89072.augHom M)

private lemma tmul_mul_eq (r : MonoidAlgebra ℤ M) (x : MonoidAlgebra ℤ N) (z : ℤ) :
    (MonoidAlgebra.mapDomainRingHom ℤ f r * x) ⊗ₜ[MonoidAlgebra ℤ M] z =
      x ⊗ₜ[MonoidAlgebra ℤ M] (OMA.S_mo_89072.augHom M r * z) := by
  have h1 := LinearMap.congr_fun
    ((TensorProduct.mk (MonoidAlgebra ℤ M) (MonoidAlgebra ℤ N) ℤ).map_smul' r x) z
  have h2 := ((TensorProduct.mk (MonoidAlgebra ℤ M) (MonoidAlgebra ℤ N) ℤ) x).map_smul' r z
  exact h1.trans h2.symm

private lemma augTensorMap_tmul (x : MonoidAlgebra ℤ N) (z : ℤ) :
    OMA.S_mo_89072.augTensorMap f (x ⊗ₜ z) = OMA.S_mo_89072.augHom N x * z := by
  rw [OMA.S_mo_89072.augTensorMap, TensorProduct.lift.tmul]
  rfl

private lemma aug_bijective : Function.Bijective (OMA.S_mo_89072.augTensorMap f) := by
  rw [Function.bijective_iff_has_inverse]
  refine ⟨fun z => (1 : MonoidAlgebra ℤ N) ⊗ₜ z, ?_, ?_⟩
  · intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      dsimp only at hx hy ⊢
      rw [map_add, TensorProduct.tmul_add, hx, hy]
    | tmul x z =>
      dsimp only
      rw [augTensorMap_tmul]
      induction x using MonoidAlgebra.induction_on with
      | of k =>
        simp only [MonoidAlgebra.of_apply]
        have haug : OMA.S_mo_89072.augHom N (MonoidAlgebra.single k 1) = 1 := by
          simp [OMA.S_mo_89072.augHom]
        rw [haug, one_mul]
        let eM : MonoidAlgebra ℤ M := MonoidAlgebra.single M.e 1
        have hez : OMA.S_mo_89072.augHom M eM * z = z := by
          simp [eM, OMA.S_mo_89072.augHom]
        have he1 : MonoidAlgebra.mapDomainRingHom ℤ f eM * (1 : MonoidAlgebra ℤ N) =
            MonoidAlgebra.single N.e 1 := by
          simp [eM, f]
        have hek : MonoidAlgebra.mapDomainRingHom ℤ f eM * MonoidAlgebra.single k (1 : ℤ) =
            MonoidAlgebra.single N.e 1 := by
          simp [eM, f, MonoidAlgebra.single_mul_single, e_mul_n]
        calc
          (1 : MonoidAlgebra ℤ N) ⊗ₜ z
              = (1 : MonoidAlgebra ℤ N) ⊗ₜ (OMA.S_mo_89072.augHom M eM * z) := by rw [hez]
          _ = (MonoidAlgebra.mapDomainRingHom ℤ f eM * (1 : MonoidAlgebra ℤ N)) ⊗ₜ z :=
                (tmul_mul_eq eM _ z).symm
          _ = (MonoidAlgebra.mapDomainRingHom ℤ f eM * MonoidAlgebra.single k (1 : ℤ)) ⊗ₜ z := by
                rw [he1, hek]
          _ = MonoidAlgebra.single k (1 : ℤ) ⊗ₜ (OMA.S_mo_89072.augHom M eM * z) :=
                tmul_mul_eq eM _ z
          _ = MonoidAlgebra.single k (1 : ℤ) ⊗ₜ z := by rw [hez]
      | add p q hp hq =>
        rw [map_add, add_mul, TensorProduct.tmul_add, TensorProduct.add_tmul, hp, hq]
      | smul c p hp =>
        have haug : OMA.S_mo_89072.augHom N (c • p) * z =
            c • (OMA.S_mo_89072.augHom N p * z) := by
          rw [zsmul_eq_mul, map_mul, map_intCast, Int.cast_id, mul_assoc, zsmul_eq_mul, Int.cast_id]
        let φ : ℤ →+ MonoidAlgebra ℤ N ⊗[MonoidAlgebra ℤ M] ℤ :=
          ((TensorProduct.mk (MonoidAlgebra ℤ M) (MonoidAlgebra ℤ N) ℤ) 1).toAddMonoidHom
        let ψ : MonoidAlgebra ℤ N →+ MonoidAlgebra ℤ N ⊗[MonoidAlgebra ℤ M] ℤ :=
          ((TensorProduct.mk (MonoidAlgebra ℤ M) (MonoidAlgebra ℤ N) ℤ).flip z).toAddMonoidHom
        calc
          (1 : MonoidAlgebra ℤ N) ⊗ₜ (OMA.S_mo_89072.augHom N (c • p) * z)
              = φ (c • (OMA.S_mo_89072.augHom N p * z)) := by rw [haug]; rfl
          _ = c • φ (OMA.S_mo_89072.augHom N p * z) := map_zsmul φ c _
          _ = c • ψ p := by change c • ((1 : MonoidAlgebra ℤ N) ⊗ₜ _) = c • (p ⊗ₜ z); rw [hp]
          _ = ψ (c • p) := (map_zsmul ψ c p).symm
          _ = (c • p) ⊗ₜ z := rfl
  · intro z
    dsimp only
    rw [augTensorMap_tmul]
    simp [OMA.S_mo_89072.augHom]

end ModZ

end ModN

end OMA.P_mo_89072

theorem OMA.solution : type_of% @OMA.S_mo_89072.main := by
  refine ⟨OMA.P_mo_89072.M, OMA.P_mo_89072.N, inferInstance, inferInstance, OMA.P_mo_89072.f, ?_, ?_, ?_, ?_⟩
  · intro u
    apply Units.ext
    have h : u.val * u.inv = 1 := u.val_inv
    rcases h1 : u.val with _ | _ | _ <;> rcases h2 : u.inv with _ | _ | _ <;>
      simp only [h1, h2] at h <;> first | rfl | cases h
  · rintro ⟨⟩ ⟨⟩ h <;> first | rfl | cases h
  · intro h
    obtain ⟨x, hx⟩ := h OMA.P_mo_89072.N.n
    rcases x with _ | _ <;> cases hx
  · exact ⟨OMA.P_mo_89072.aug_bijective, OMA.P_mo_89072.flat_N⟩
