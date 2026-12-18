import OMAStatements.S_mo_282255

open CategoryTheory CategoryTheory.Limits TensorProduct SimplexCategory
open Algebra.TensorProduct
open OMA.S_mo_282255
open scoped ChangeOfRings

namespace OMA.P_mo_282255

universe u

noncomputable section

variable {A : Type u} [CommRing A] {p : ℕ} [Fact p.Prime] [CharP A p]

lemma pow_add {T : Type u} [CommRing T] [Algebra A T] (x y : T) :
    (x + y) ^ p = x ^ p + y ^ p :=
  (powerFrobenius (A := A) p T).map_add x y

omit [Fact p.Prime] in
lemma ker_nilpotent {T U : Type u} [CommRing T] [IsNoetherianRing T] [CommRing U]
    (f : T →+* U) (h : ∀ x, f x = 0 → x ^ p = 0) :
    IsNilpotent (RingHom.ker f) :=
  (Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian _)).mpr fun x hx =>
    mem_nilradical.mpr ⟨p, h x (RingHom.mem_ker.mp hx)⟩

lemma balanced {R M N : Type u} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] (r : R) (m : M) (n : N) :
    (r • m) ⊗ₜ[R] n = m ⊗ₜ[R] (r • n) :=
  smul_tmul r m n

set_option maxHeartbeats 2000000 in
lemma bijective_of_frobenius_factors [IsNoetherianRing A]
    {T C : Type u} [CommRing T] [CommRing C] [Algebra A T] [Algebra A C]
    [Algebra.Etale A T] [Algebra.Etale A C]
    (f : T →ₐ[A] C) (j : C →+* T)
    (h₁ : ∀ x, j (f x) = x ^ p) (h₂ : ∀ x, f (j x) = x ^ p) :
    Function.Bijective f := by
  let : Algebra T C := f.toRingHom.toAlgebra
  let : IsScalarTower A T C := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let : Algebra.FiniteType A C := inferInstance
  let : Algebra.FiniteType A T := inferInstance
  let : Algebra.FiniteType T C := Algebra.FiniteType.of_restrictScalars_finiteType A T C
  let : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing A C
  let : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing A T
  let D := C ⊗[T] C
  let : Algebra A D := ((algebraMap T D).comp (algebraMap A T)).toAlgebra
  let : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing C D
  let μ : D →ₐ[T] C := lmul' T
  let ι₁ : C →ₐ[T] D := includeLeft
  let ι₂ : C →ₐ[T] D := includeRight
  have hdiag (z : D) : z ^ p = ι₂ ((μ z) ^ p) := by
    induction z using TensorProduct.induction_on with
    | zero => simp [zero_pow (Fact.out : p.Prime).ne_zero]
    | tmul x y =>
      rw [show μ (x ⊗ₜ[T] y) = x * y from lmul'_apply_tmul (R := T) (S := C) x y]
      change (x ⊗ₜ[T] y) ^ p = (1 : C) ⊗ₜ[T] ((x * y) ^ p)
      rw [tmul_pow, mul_pow, ← h₂ x]
      change algebraMap T C (j x) ⊗ₜ[T] (y ^ p) =
        (1 : C) ⊗ₜ[T] (algebraMap T C (j x) * y ^ p)
      calc
        _ = ((j x) • (1 : C)) ⊗ₜ[T] (y ^ p) := by rw [Algebra.smul_def, mul_one]
        _ = (1 : C) ⊗ₜ[T] ((j x) • (y ^ p)) := balanced _ _ _
        _ = _ := by rw [Algebra.smul_def]
    | add z w hz hw =>
      rw [pow_add (A := A), map_add, pow_add (A := A), map_add, hz, hw]
  have hμ : IsNilpotent (RingHom.ker μ.toRingHom) :=
    ker_nilpotent (p := p) μ.toRingHom fun z hz => by
      rw [hdiag, show μ z = 0 from hz, zero_pow (Fact.out : p.Prime).ne_zero, map_zero]
  let : Algebra.FormallyUnramified T C := Algebra.FormallyUnramified.of_restrictScalars A T C
  have e : ι₁ = ι₂ := Algebra.FormallyUnramified.lift_unique' μ hμ _ _ (by
    exact (lmul'_comp_includeLeft (R := T)).trans (lmul'_comp_includeRight (R := T)).symm)
  let : Algebra.IsEpi T C := (Algebra.isEpi_iff_forall_one_tmul_eq T C).mpr fun z =>
    (AlgHom.congr_fun e z).symm
  let : Algebra.IsIntegral T C := ⟨fun z => IsIntegral.of_pow (Fact.out : p.Prime).pos
    (h₂ z ▸ isIntegral_algebraMap (R := T) (A := C) (x := j z))⟩
  let : Module.Finite T C := Algebra.finite_iff_isIntegral_and_finiteType.mpr
    ⟨inferInstance, inferInstance⟩
  have hsurj : Function.Surjective f := (Algebra.isEpi_iff_surjective_algebraMap_of_finite
    (R := T) (A := C)).mp inferInstance
  have hn : IsNilpotent (RingHom.ker f.toRingHom) :=
    ker_nilpotent (p := p) f.toRingHom fun z hz => by
      rw [← h₁, show f z = 0 from hz, map_zero]
  let g := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A C) f hsurj hn
  have he : f.comp g = AlgHom.id A C :=
    Algebra.FormallySmooth.comp_liftOfSurjective _ _ _ _
  have hg : g.comp f = AlgHom.id A T :=
    Algebra.FormallyUnramified.lift_unique' f hn _ _ (by
      rw [← AlgHom.comp_assoc, he, AlgHom.id_comp, AlgHom.comp_id])
  exact ⟨Function.LeftInverse.injective (fun x => AlgHom.congr_fun hg x), hsurj⟩

def frTmul {C : Type u} [CommRing C] [Algebra A C] (a : A) (b : C) :
    (ModuleCat.extendScalars (Fr (A := A) p)).obj (ModuleCat.of A C) :=
  @TensorProduct.tmul A _ A C _ _ (Module.compHom A (Fr (A := A) p)) _ a b

lemma relativeSections_tmul {C : Type u} [CommRing C] [Algebra A C] (a : A) (b : C) :
    relativeSections p C (frTmul (p := p) a b) = algebraMap A C a * b ^ p := by
  have e := congrArg (fun h : ModuleCat.of A C ⟶
      (ModuleCat.restrictScalars (Fr (A := A) p)).obj (ModuleCat.of A C) => h b)
    (((ModuleCat.extendRestrictScalarsAdj (Fr (A := A) p)).homEquiv _ _).apply_symm_apply
      (sectionsFrobenius p C))
  change (((ModuleCat.extendRestrictScalarsAdj (Fr (A := A) p)).homEquiv _ _)
      (relativeSections p C)) b = b ^ p at e
  rw [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply] at e
  change relativeSections p C (frTmul (p := p) (1 : A) b) = b ^ p at e
  have hs : a • frTmul (p := p) (1 : A) b = frTmul (p := p) a b :=
    (ModuleCat.ExtendScalars.smul_tmul (M := ModuleCat.of A C) (Fr (A := A) p) a 1 b).trans
      (congrArg (fun r : A => frTmul (p := p) r b) (mul_one a))
  rw [← hs, map_smul, e]
  exact Algebra.smul_def _ _

abbrev leftStructure (R S C : Type u) [CommRing R] [CommRing S] [CommRing C]
    [Algebra R S] [Algebra R C] : Algebra S (S ⊗[R] C) := inferInstance

lemma etale_leftStructure (R S C : Type u) [CommRing R] [CommRing S] [CommRing C]
    [Algebra R S] [Algebra R C] [Algebra.Etale R C] :
    Algebra.Etale S (S ⊗[R] C) := inferInstance

def rightInclusion (R S C : Type u) [CommRing R] [CommRing S] [CommRing C]
    [Algebra R S] [Algebra R C] : C →+* S ⊗[R] C :=
  (includeRight (R := R) (A := S) : C →ₐ[R] S ⊗[R] C).toRingHom

set_option maxHeartbeats 2000000 in
lemma relativeSections_isIso [IsNoetherianRing A] (C : Type u) [CommRing C]
    [Algebra A C] [Algebra.Etale A C] : IsIso (relativeSections (A := A) p C) := by
  have formula (a : A) (b : C) := relativeSections_tmul (p := p) a b
  let F₀ := relativeSections (A := A) p C
  let twist : Algebra A A := (Fr (A := A) p).toAlgebra
  let _ : Module A A := twist.toModule
  let T := A ⊗[A] C
  let : Algebra A T := leftStructure A A C
  let : Algebra.Etale A T := etale_leftStructure A A C
  let F : T →+ C := F₀.hom.toAddMonoidHom
  have hF (a : A) (b : C) : F (a ⊗ₜ[A] b) = algebraMap A C a * b ^ p := formula a b
  let f : T →ₐ[A] C :=
    { toRingHom :=
        { F with
          map_one' := by
            change F ((1 : A) ⊗ₜ[A] (1 : C)) = 1
            rw [hF, map_one, one_pow, one_mul]
          map_mul' := by
            intro x y
            change F (x * y) = F x * F y
            induction x using TensorProduct.induction_on with
            | zero => rw [zero_mul, map_zero, zero_mul]
            | tmul a b =>
              induction y using TensorProduct.induction_on with
              | zero => rw [mul_zero, map_zero, mul_zero]
              | tmul c d =>
                rw [tmul_mul_tmul]
                simp only [hF, map_mul, mul_pow]
                ac_rfl
              | add y z hy hz => rw [mul_add, map_add, hy, hz, map_add, mul_add]
            | add x z hx hz => rw [add_mul, map_add, hx, hz, map_add, add_mul] }
      commutes' := fun a => by
        change F (a ⊗ₜ[A] (1 : C)) = algebraMap A C a
        rw [hF, one_pow, mul_one] }
  let j : C →+* T := rightInclusion A A C
  have hf (a : A) (b : C) : f (a ⊗ₜ[A] b) = algebraMap A C a * b ^ p := hF a b
  have h₁ (z : T) : j (f z) = z ^ p := by
    induction z using TensorProduct.induction_on with
    | zero => simp [zero_pow (Fact.out : p.Prime).ne_zero]
    | tmul a b =>
      change (1 : A) ⊗ₜ[A] f (a ⊗ₜ[A] b) = (a ⊗ₜ[A] b) ^ p
      rw [hf, tmul_pow]
      have h : @SMul.smul A A twist.toSMul a 1 = a ^ p := by
        change (a ^ p) * 1 = a ^ p
        exact mul_one _
      calc
        _ = (1 : A) ⊗ₜ[A] (a • (b ^ p)) := by rw [Algebra.smul_def]
        _ = (@SMul.smul A A twist.toSMul a 1) ⊗ₜ[A] (b ^ p) :=
          (@balanced A A C _ _ _ twist.toModule (inferInstance : Module A C) a 1 (b ^ p)).symm
        _ = _ := by rw [h]
    | add z w hz hw =>
      rw [map_add, map_add, hz, hw, ← pow_add (A := A) (p := p)]
  have h₂ (z : C) : f (j z) = z ^ p := by
    change f ((1 : A) ⊗ₜ[A] z) = z ^ p
    rw [hf, map_one, one_mul]
  have h := bijective_of_frobenius_factors (p := p) f j h₁ h₂
  exact (ConcreteCategory.isIso_iff_bijective F₀).mpr h

variable {B : Type u} [CommRing B] [Algebra A B] {n : ℕ}

set_option maxHeartbeats 2000000 in
lemma cech_comm (x : Fin n → A) (i : ℕ) :
    relativeSections (A := A) p (∀ j : Fin (i + 1) → Fin n, Chart (B := B) x j) ≫
        (cech (B := B) x).d i (i + 1) =
      (ModuleCat.extendScalars (Fr (A := A) p)).map ((cech (B := B) x).d i (i + 1)) ≫
        relativeSections p (∀ j : Fin (i + 2) → Fin n, Chart (B := B) x j) := by
  let Q := cechSections (B := B) x
  let E := ModuleCat.extendScalars (Fr (A := A) p)
  change _ ≫ (AlgebraicTopology.AlternatingCofaceMapComplex.obj Q).d i (i + 1) =
    E.map ((AlgebraicTopology.AlternatingCofaceMapComplex.obj Q).d i (i + 1)) ≫ _
  let _ : PreservesBinaryBiproducts E := preservesBinaryBiproducts_of_preservesBinaryCoproducts E
  let _ : E.Additive := Functor.additive_of_preservesBinaryBiproducts E
  simp only [AlgebraicTopology.AlternatingCofaceMapComplex.obj, CochainComplex.of_d,
    AlgebraicTopology.AlternatingCofaceMapComplex.objD]
  erw [Preadditive.comp_sum, Functor.map_sum, Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  erw [Functor.map_zsmul, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  apply congrArg ((-1 : ℤ) ^ (a : ℕ) • ·)
  apply ModuleCat.ExtendScalars.hom_ext
  intro v
  let C₁ := ∀ j : Fin (i + 1) → Fin n, Chart (B := B) x j
  let C₂ := ∀ j : Fin (i + 2) → Fin n, Chart (B := B) x j
  have hmap : E.map (Q.δ a) (frTmul (p := p) (1 : A) (v : C₁)) =
      frTmul (C := C₂) (p := p) (1 : A) (Q.δ a v : C₂) := rfl
  change (Q.δ a) (relativeSections p C₁ (frTmul (p := p) (1 : A) v)) =
    relativeSections p C₂ (E.map (Q.δ a) (frTmul (p := p) (1 : A) v))
  erw [hmap, relativeSections_tmul, relativeSections_tmul]
  simp only [map_one, one_mul]
  funext j
  let v₀ : C₁ := v
  change restrictChart (B := B) x (SimplexCategory.δ a) j ((v₀ ^ p) _) =
    (restrictChart (B := B) x (SimplexCategory.δ a) j (v₀ _)) ^ p
  exact map_pow _ _ _

set_option maxHeartbeats 2000000 in
theorem cohomologyComparison [IsNoetherianRing A] (x : Fin n → A)
    (flat : (Fr (A := A) p).Flat)
    (etale : ∀ (m : ℕ) (j : Fin (m + 1) → Fin n), Algebra.Etale A (Chart (B := B) x j))
    (k : ℕ) :
    Nonempty (((ModuleCat.extendScalars (Fr (A := A) p)).obj
      ((cech (B := B) x).homology (k + 1))) ≅ (cech (B := B) x).homology (k + 1)) := by
  let E := ModuleCat.extendScalars (Fr (A := A) p)
  let K := cech (B := B) x
  let : PreservesFiniteLimits E := ModuleCat.preservesFiniteLimits_extendScalars_of_flat flat
  let e (i : ℕ) : E.obj (K.X i) ≅ K.X i := by
    let _ : ∀ j : Fin (i + 1) → Fin n, Algebra.Etale A (Chart (B := B) x j) := etale i
    have hi := relativeSections_isIso (A := A) (p := p)
      (∀ j : Fin (i + 1) → Fin n, Chart (B := B) x j)
    exact @asIso _ _ _ _ (relativeSections (A := A) p (∀ j : Fin (i + 1) → Fin n, Chart (B := B) x j)) hi
  let C := K.sc' k (k + 1) (k + 2)
  have ec : C.map E ≅ C := ShortComplex.isoMk (e k) (e (k + 1)) (e (k + 2))
    (by exact cech_comm (B := B) (p := p) x k)
    (by exact cech_comm (B := B) (p := p) x (k + 1))
  let es : K.sc (k + 1) ≅ C := K.isoSc' k (k + 1) (k + 2)
    ((ComplexShape.up ℕ).prev_eq' (i := k + 1) (j := k) rfl)
    ((ComplexShape.up ℕ).next_eq' (i := k + 1) (j := k + 2) rfl)
  let eh := (ShortComplex.homologyFunctor (ModuleCat A)).mapIso es
  exact ⟨E.mapIso eh ≪≫ (C.mapHomologyIso E).symm ≪≫
    (ShortComplex.homologyFunctor (ModuleCat A)).mapIso ec ≪≫ eh.symm⟩

end

end OMA.P_mo_282255

theorem OMA.solution : type_of% @OMA.S_mo_282255.main := by
  intros
  exact OMA.P_mo_282255.cohomologyComparison _ ‹_› ‹_› _
