import OMAStatements.S_mo_296233
import Mathlib

/-!
Solution for mo-296233: the differentials of B tensor_A C over k are the push-out.
Idea: glue the two derivations b |-> [(1 tensor d b, 0)] and c |-> [(0, 1 tensor d c)]
into a k-derivation of B tensor_A C with values in the push-out (they agree on A by
the defining relations); the induced map on differentials is inverse to the natural map.
-/

namespace OMA.P296233

open TensorProduct KaehlerDifferential

universe u

noncomputable section

variable {k A B C : Type u} [CommRing k] [CommRing A] [CommRing B]
    [CommRing C] [Algebra k A] [Algebra k B] [Algebra k C] [Algebra A B] [Algebra A C]
    [IsScalarTower k A B] [IsScalarTower k A C]

section general

variable {M : Type*} [AddCommGroup M] [Module (B ⊗[A] C) M] [Module k M]
  [IsScalarTower k (B ⊗[A] C) M]
  (dB : B →ₗ[k] M) (dC : C →ₗ[k] M)
  (hB : ∀ b b', dB (b * b') = (b ⊗ₜ[A] (1 : C)) • dB b' + (b' ⊗ₜ[A] (1 : C)) • dB b)
  (hC : ∀ c c', dC (c * c') = ((1 : B) ⊗ₜ[A] c) • dC c' + ((1 : B) ⊗ₜ[A] c') • dC c)
  (hA : ∀ a, dB (algebraMap A B a) = dC (algebraMap A C a))

/-- The biadditive map `(b, c) ↦ (1 ⊗ c) • dB b + (b ⊗ 1) • dC c`. -/
def biAdd : B →+ C →+ M :=
  AddMonoidHom.mk' (fun b => AddMonoidHom.mk'
      (fun c => ((1 : B) ⊗ₜ[A] c) • dB b + (b ⊗ₜ[A] (1 : C)) • dC c)
      (fun c c' => by simp only [tmul_add, add_smul, map_add, smul_add]; abel))
    (fun b b' => by
      ext c
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, add_tmul, add_smul, map_add,
        smul_add]
      abel)

include hB hC hA in
lemma biAdd_balanced (a : A) (b : B) (c : C) :
    biAdd (A := A) dB dC (a • b) c = biAdd (A := A) dB dC b (a • c) := by
  have e1 : ((1 : B) ⊗ₜ[A] c) * (algebraMap A B a ⊗ₜ[A] (1 : C)) = (1 : B) ⊗ₜ[A] (a • c) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, Algebra.algebraMap_eq_smul_one,
      smul_tmul]
  have e2 : (a • b) ⊗ₜ[A] (1 : C) = (b ⊗ₜ[A] (1 : C)) * ((1 : B) ⊗ₜ[A] algebraMap A C a) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, Algebra.algebraMap_eq_smul_one,
      smul_tmul]
  have e3 : ((1 : B) ⊗ₜ[A] c) * (b ⊗ₜ[A] (1 : C)) = (b ⊗ₜ[A] (1 : C)) * ((1 : B) ⊗ₜ[A] c) :=
    mul_comm _ _
  simp only [biAdd, AddMonoidHom.mk'_apply]
  rw [Algebra.smul_def a b, Algebra.smul_def a c, hB, hC, smul_add, smul_add, smul_smul,
    smul_smul, smul_smul, smul_smul, ← Algebra.smul_def, ← Algebra.smul_def, e1, e2, e3, hA]
  abel

/-- The additive map on the tensor product. -/
def dAdd : B ⊗[A] C →+ M :=
  liftAddHom (biAdd (A := A) dB dC) (biAdd_balanced dB dC hB hC hA)

lemma dAdd_tmul (b : B) (c : C) :
    dAdd dB dC hB hC hA (b ⊗ₜ[A] c) =
      ((1 : B) ⊗ₜ[A] c) • dB b + (b ⊗ₜ[A] (1 : C)) • dC c := rfl

lemma dAdd_smul (r : k) (x : B ⊗[A] C) :
    dAdd dB dC hB hC hA (r • x) = r • dAdd dB dC hB hC hA x := by
  induction x with
  | zero => simp
  | tmul b c =>
    rw [smul_tmul', dAdd_tmul, dAdd_tmul, map_smul, smul_add, smul_comm r, ← smul_tmul',
      smul_assoc]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

include hB hC in
lemma dAdd_mul (x y : B ⊗[A] C) :
    dAdd dB dC hB hC hA (x * y) =
      x • dAdd dB dC hB hC hA y + y • dAdd dB dC hB hC hA x := by
  induction x with
  | zero => simp
  | add x x' hx hx' => rw [add_mul, map_add, hx, hx', add_smul, map_add, smul_add]; abel
  | tmul b c =>
    induction y with
    | zero => simp
    | add y y' hy hy' => rw [mul_add, map_add, hy, hy', add_smul, map_add, smul_add]; abel
    | tmul b' c' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, dAdd_tmul, dAdd_tmul, dAdd_tmul, hB, hC]
      simp only [smul_add, smul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      rw [mul_comm c' c, mul_comm b' b]
      abel

/-- The derivation of `B ⊗[A] C` glued from `dB` and `dC`. -/
def glue : Derivation k (B ⊗[A] C) M :=
  Derivation.mk'
    { toFun := dAdd dB dC hB hC hA
      map_add' := map_add _
      map_smul' := dAdd_smul dB dC hB hC hA }
    (dAdd_mul dB dC hB hC hA)

lemma glue_tmul (b : B) (c : C) :
    glue dB dC hB hC hA (b ⊗ₜ[A] c) =
      ((1 : B) ⊗ₜ[A] c) • dB b + (b ⊗ₜ[A] (1 : C)) • dC c := rfl

end general

section main

open OMA.S_mo_296233

lemma ext_gen {R S' W P' : Type*} [CommRing R] [CommRing S'] [Algebra R S'] [AddCommGroup W]
    [Module R W] [AddCommGroup P'] [Module S' P'] [Module R P'] [IsScalarTower R S' P']
    (X : Set W) (hX : Submodule.span R X = ⊤) (F G : S' ⊗[R] W →ₗ[S'] P')
    (h : ∀ w ∈ X, F ((1 : S') ⊗ₜ[R] w) = G ((1 : S') ⊗ₜ[R] w)) : F = G := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s w
  have h1 : (F.restrictScalars R) ∘ₗ (TensorProduct.mk R S' W 1) =
      (G.restrictScalars R) ∘ₗ (TensorProduct.mk R S' W 1) :=
    LinearMap.ext_on hX (fun w hw => h w hw)
  have h2 : F ((1 : S') ⊗ₜ[R] w) = G ((1 : S') ⊗ₜ[R] w) := LinearMap.congr_fun h1 w
  have h3 : s ⊗ₜ[R] w = s • ((1 : S') ⊗ₜ[R] w) := by rw [smul_tmul', smul_eq_mul, mul_one]
  rw [h3, map_smul, map_smul, h2]

local instance rA : Algebra C (B ⊗[A] C) := Algebra.TensorProduct.rightAlgebra

local instance rT : IsScalarTower k C (B ⊗[A] C) :=
  ⟨fun r c s => by
    show ((1 : B) ⊗ₜ[A] (r • c)) * s = r • (((1 : B) ⊗ₜ[A] c) * s)
    rw [tmul_smul, smul_mul_assoc]⟩

variable (k A B C)

lemma smulB_one (b : B) : b • (1 : B ⊗[A] C) = b ⊗ₜ[A] (1 : C) := by
  rw [Algebra.TensorProduct.one_def, smul_tmul', smul_eq_mul, mul_one]

lemma smulC_one (c : C) : c • (1 : B ⊗[A] C) = (1 : B) ⊗ₜ[A] c := by
  rw [Algebra.smul_def, mul_one]; rfl

/-- The push-out module. -/
abbrev PO : Type u :=
  (((B ⊗[A] C) ⊗[B] Ω[B⁄k]) × ((B ⊗[A] C) ⊗[C] Ω[C⁄k])) ⧸ relations k A B C

/-- `b ↦ [(1 ⊗ d b, 0)]`. -/
def dB : B →ₗ[k] PO k A B C where
  toFun b := Submodule.Quotient.mk ((1 : B ⊗[A] C) ⊗ₜ[B] D k B b, 0)
  map_add' b b' := by
    rw [map_add, tmul_add, ← Submodule.Quotient.mk_add, Prod.mk_add_mk, add_zero]
  map_smul' r b := by
    rw [Derivation.map_smul, tmul_smul, RingHom.id_apply, ← Submodule.Quotient.mk_smul, Prod.smul_mk,
      smul_zero]

/-- `c ↦ [(0, 1 ⊗ d c)]`. -/
def dC : C →ₗ[k] PO k A B C where
  toFun c := Submodule.Quotient.mk (0, (1 : B ⊗[A] C) ⊗ₜ[C] D k C c)
  map_add' c c' := by
    rw [map_add, tmul_add, ← Submodule.Quotient.mk_add, Prod.mk_add_mk, add_zero]
  map_smul' r c := by
    rw [Derivation.map_smul, tmul_smul, RingHom.id_apply, ← Submodule.Quotient.mk_smul, Prod.smul_mk,
      smul_zero]

lemma dB_apply (b : B) : dB k A B C b =
    Submodule.Quotient.mk ((1 : B ⊗[A] C) ⊗ₜ[B] D k B b, 0) := rfl

lemma dC_apply (c : C) : dC k A B C c =
    Submodule.Quotient.mk (0, (1 : B ⊗[A] C) ⊗ₜ[C] D k C c) := rfl

lemma dB_mul (b b' : B) : dB k A B C (b * b') =
    (b ⊗ₜ[A] (1 : C)) • dB k A B C b' + (b' ⊗ₜ[A] (1 : C)) • dB k A B C b := by
  rw [dB_apply, dB_apply, dB_apply, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_add, Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk]
  simp only [smul_zero, add_zero]
  rw [smul_tmul', smul_tmul', Derivation.leibniz, tmul_add,
    ← smul_tmul, ← smul_tmul, smulB_one, smulB_one]
  simp only [smul_eq_mul, mul_one]

lemma dC_mul (c c' : C) : dC k A B C (c * c') =
    ((1 : B) ⊗ₜ[A] c) • dC k A B C c' + ((1 : B) ⊗ₜ[A] c') • dC k A B C c := by
  rw [dC_apply, dC_apply, dC_apply, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_add, Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk]
  simp only [smul_zero, add_zero]
  rw [smul_tmul', smul_tmul', Derivation.leibniz, tmul_add,
    ← smul_tmul, ← smul_tmul, smulC_one, smulC_one]
  simp only [smul_eq_mul, mul_one]

lemma dB_dC (a : A) : dB k A B C (algebraMap A B a) = dC k A B C (algebraMap A C a) := by
  rw [dB_apply, dC_apply, Submodule.Quotient.eq, Prod.mk_sub_mk, sub_zero, zero_sub]
  exact Submodule.subset_span ⟨a, rfl⟩

/-- The map from differentials of the tensor product to the push-out. -/
def psi : Ω[(B ⊗[A] C)⁄k] →ₗ[B ⊗[A] C] PO k A B C :=
  (glue (dB k A B C) (dC k A B C) (dB_mul k A B C) (dC_mul k A B C)
    (dB_dC k A B C)).liftKaehlerDifferential

lemma psi_D (b : B) (c : C) : psi k A B C (D k (B ⊗[A] C) (b ⊗ₜ[A] c)) =
    ((1 : B) ⊗ₜ[A] c) • dB k A B C b + (b ⊗ₜ[A] (1 : C)) • dC k A B C c := by
  rw [psi, Derivation.liftKaehlerDifferential_comp_D, glue_tmul]

/-- The natural map out of the first summand. -/
def phiB : ((B ⊗[A] C) ⊗[B] Ω[B⁄k]) →ₗ[B ⊗[A] C] Ω[(B ⊗[A] C)⁄k] :=
  LinearMap.liftBaseChange (B ⊗[A] C) (KaehlerDifferential.map k k B (B ⊗[A] C))

/-- The natural map out of the second summand. -/
def phiC : ((B ⊗[A] C) ⊗[C] Ω[C⁄k]) →ₗ[B ⊗[A] C] Ω[(B ⊗[A] C)⁄k] :=
  LinearMap.liftBaseChange (B ⊗[A] C) (KaehlerDifferential.map k k C (B ⊗[A] C))

lemma phiB_tmul (s : B ⊗[A] C) (b : B) :
    phiB k A B C (s ⊗ₜ[B] D k B b) = s • D k (B ⊗[A] C) (b ⊗ₜ[A] 1) := by
  rw [phiB, LinearMap.liftBaseChange_tmul, KaehlerDifferential.map_D]; rfl

lemma phiC_tmul (s : B ⊗[A] C) (c : C) :
    phiC k A B C (s ⊗ₜ[C] D k C c) = s • D k (B ⊗[A] C) (1 ⊗ₜ[A] c) := by
  rw [phiC, LinearMap.liftBaseChange_tmul, KaehlerDifferential.map_D]; rfl

/-- The natural map out of the push-out. -/
def phi : PO k A B C →ₗ[B ⊗[A] C] Ω[(B ⊗[A] C)⁄k] :=
  (relations k A B C).liftQ ((phiB k A B C).coprod (phiC k A B C)) (by
    show Submodule.span _ _ ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coprod_apply, map_neg, phiB_tmul,
      phiC_tmul, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_tmul,
      add_neg_cancel])

lemma phi_inl (s : B ⊗[A] C) (b : B) :
    phi k A B C (Submodule.Quotient.mk (s ⊗ₜ[B] D k B b, 0)) =
      s • D k (B ⊗[A] C) (b ⊗ₜ[A] 1) := by
  rw [phi, Submodule.liftQ_apply, LinearMap.coprod_apply, map_zero, add_zero, phiB_tmul]

lemma phi_inr (s : B ⊗[A] C) (c : C) :
    phi k A B C (Submodule.Quotient.mk (0, s ⊗ₜ[C] D k C c)) =
      s • D k (B ⊗[A] C) (1 ⊗ₜ[A] c) := by
  rw [phi, Submodule.liftQ_apply, LinearMap.coprod_apply, map_zero, zero_add, phiC_tmul]

lemma phi_psi : (phi k A B C) ∘ₗ (psi k A B C) = LinearMap.id := by
  apply Derivation.liftKaehlerDifferential_unique
  ext x
  induction x with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul b c =>
    show phi k A B C (psi k A B C (D k (B ⊗[A] C) (b ⊗ₜ[A] c))) = D k (B ⊗[A] C) (b ⊗ₜ[A] c)
    have h : b ⊗ₜ[A] c = (b ⊗ₜ[A] (1 : C)) * ((1 : B) ⊗ₜ[A] c) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [psi_D, map_add, map_smul, map_smul, dB_apply, dC_apply, phi_inl, phi_inr, one_smul,
      one_smul]
    conv_rhs => rw [h, Derivation.leibniz]
    abel

lemma psi_phi : (psi k A B C) ∘ₗ (phi k A B C) = LinearMap.id := by
  have hB : ((psi k A B C) ∘ₗ (phi k A B C)) ∘ₗ (relations k A B C).mkQ ∘ₗ
      LinearMap.inl (B ⊗[A] C) ((B ⊗[A] C) ⊗[B] Ω[B⁄k]) ((B ⊗[A] C) ⊗[C] Ω[C⁄k]) =
      (relations k A B C).mkQ ∘ₗ
      LinearMap.inl (B ⊗[A] C) ((B ⊗[A] C) ⊗[B] Ω[B⁄k]) ((B ⊗[A] C) ⊗[C] Ω[C⁄k]) := by
    apply ext_gen (Set.range (D k B)) (KaehlerDifferential.span_range_derivation k B)
    rintro _ ⟨b, rfl⟩
    show psi k A B C (phi k A B C (Submodule.Quotient.mk ((1 : B ⊗[A] C) ⊗ₜ[B] D k B b, 0))) =
      Submodule.Quotient.mk ((1 : B ⊗[A] C) ⊗ₜ[B] D k B b, 0)
    rw [phi_inl, one_smul, psi_D, ← Algebra.TensorProduct.one_def, one_smul, dC_apply,
      Derivation.map_one_eq_zero, tmul_zero, ← Prod.zero_eq_mk, Submodule.Quotient.mk_zero,
      smul_zero, add_zero, dB_apply]
  have hC : ((psi k A B C) ∘ₗ (phi k A B C)) ∘ₗ (relations k A B C).mkQ ∘ₗ
      LinearMap.inr (B ⊗[A] C) ((B ⊗[A] C) ⊗[B] Ω[B⁄k]) ((B ⊗[A] C) ⊗[C] Ω[C⁄k]) =
      (relations k A B C).mkQ ∘ₗ
      LinearMap.inr (B ⊗[A] C) ((B ⊗[A] C) ⊗[B] Ω[B⁄k]) ((B ⊗[A] C) ⊗[C] Ω[C⁄k]) := by
    apply ext_gen (Set.range (D k C)) (KaehlerDifferential.span_range_derivation k C)
    rintro _ ⟨c, rfl⟩
    show psi k A B C (phi k A B C (Submodule.Quotient.mk (0, (1 : B ⊗[A] C) ⊗ₜ[C] D k C c))) =
      Submodule.Quotient.mk (0, (1 : B ⊗[A] C) ⊗ₜ[C] D k C c)
    rw [phi_inr, one_smul, psi_D, ← Algebra.TensorProduct.one_def, one_smul, dB_apply,
      Derivation.map_one_eq_zero, tmul_zero, ← Prod.zero_eq_mk, Submodule.Quotient.mk_zero,
      smul_zero, zero_add, dC_apply]
  apply LinearMap.ext
  intro p
  obtain ⟨⟨x, y⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ p
  have hx := LinearMap.congr_fun hB x
  have hy := LinearMap.congr_fun hC y
  have hxy : ((x, y) : ((B ⊗[A] C) ⊗[B] Ω[B⁄k]) × ((B ⊗[A] C) ⊗[C] Ω[C⁄k])) =
      (x, 0) + (0, y) := by rw [Prod.mk_add_mk, add_zero, zero_add]
  rw [hxy, Submodule.Quotient.mk_add, map_add]
  exact congrArg₂ (· + ·) hx hy

end main

end

end OMA.P296233

theorem OMA.solution : type_of% @OMA.S_mo_296233.main := by
  intro k A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨⟨Algebra.TensorProduct.mapOfCompatibleSMul A k k B C,
    Algebra.TensorProduct.mapOfCompatibleSMul_surjective A k k B C, fun b c => rfl⟩, ?_⟩
  exact ⟨LinearEquiv.ofLinearMap (OMA.P296233.phi k A B C) (OMA.P296233.psi k A B C)
    (OMA.P296233.phi_psi k A B C) (OMA.P296233.psi_phi k A B C),
    OMA.P296233.phi_inl k A B C, OMA.P296233.phi_inr k A B C⟩
