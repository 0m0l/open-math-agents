import Mathlib

/-!
# Homology of the Lie algebra `E(U) ⊗ L(V)`

Source: https://mathoverflow.net/questions/273196 (Dan Petersen, 2017).

Let `U` and `V` be finite-dimensional complex vector spaces, let `E(U) = ℂ ⊕ U` be the
commutative square-zero extension of `ℂ` by `U` (`TrivSqZeroExt ℂ U`), and let `L(V)` be the
free complex Lie algebra on `V` (`FreeLieAlgebra ℂ X` for a finite basis `X` of `V ≃ (X → ℂ)`).
We study the Lie algebra homology `H_*(𝔤, ℂ)` of the current Lie algebra
`𝔤 = E(U) ⊗_ℂ L(V)` (`TrivSqZeroExt ℂ U ⊗[ℂ] FreeLieAlgebra ℂ X`).

## Main results formalized in `theorem main`

1. **Free Lie algebra homology reduction (homological dimension 1)**:
   For any finite basis `X` and any `L(V)`-module `M`, the Chevalley-Eilenberg homology
   `H_*(L(V), M)` is completely determined by the universal action map
   `α_M : (X → M) → M`, `f ↦ ∑ x, ⁅of x, f x⁆`:
   `H_0(L(V), M) ≃ M ⧸ range α_M`, `H_1(L(V), M) ≃ ker α_M`, and `H_p(L(V), M) = 0` for all `p ≥ 2`.
2. **Exact splitting and collapse of Hochschild-Serre for `𝔤 = E(U) ⊗ L(V)`**:
   For every complex vector space `U`, finite basis `X`, and `n : ℕ`, the Chevalley-Eilenberg
   complex splits canonically by `U`-degree so that `H_0(𝔤, ℂ) ≃ ℂ` and
   `H_{n+1}(𝔤, ℂ) ≃ H_0(L(V), ⋀^{n+1}(U ⊗ L(V))) × H_1(L(V), ⋀^n(U ⊗ L(V)))`,
   reducing every homology group to the cokernel and kernel of the explicit map `α`.
3. **Explicit low-degree homology for all `U` and `V`**:
   `H_1(𝔤, ℂ) ≃ V × (U ⊗ V)`, `H_0(L(V), L(V)) ≃ V`, and `H_0(L(V), ⋀^2 L(V)) ≃ ⋀^2 V`.
4. **Complete solution for `dim U = 1` (`E(ℂ) = ℂ[ε]/(ε²)`), all `n` and all `V`**:
   The period-2 shift isomorphisms `H_0(L(V), ⋀^{q+2} L(V)) ≃ H_1(L(V), ⋀^q L(V))` for all `q ≥ 2`,
   together with `H_1(L(V), L(V)) ≃ H_0(L(V), ⋀^3 L(V)) × Sym²(V)`, completely determine
   `H_*(E(ℂ) ⊗ L(V), ℂ)` in all degrees.
5. **Complete PBW / Hochschild shift isomorphism on symmetric powers `Sym^q L(V)`**:
   Inside the tensor algebra `T(V) = FreeAlgebra ℂ X` with the adjoint `L(V)`-action, the PBW
   symmetrized summands `Sym^q L(V)` satisfy `H_0(L(V), Sym^{q+1} L(V)) ≃ H_1(L(V), Sym^q L(V))`
   for every `q : ℕ`.
6. **Abelian case (`dim V = 1`) and exact graded Euler characteristic for all finite-dimensional `U, V`**:
   When `|X| = 1`, `H_n(𝔤, ℂ) ≃ ⋀^n E(U)` for all `n`; for general finite-dimensional `U` and
   finite `X`, every `(U, V)`-bidegree `(q, m)` piece `wedgeDeg U X q m` is finite-dimensional
   and satisfies `dim H_0 - dim H_1 = dim (⋀^q(U ⊗ L(V)))_{m+1} - |X| · dim (⋀^q(U ⊗ L(V)))_m`.
-/

namespace OMA.S_mo_273196

open scoped TensorProduct ExteriorAlgebra

/-- Wrapper around the `n`-th exterior power `⋀[ℂ]^n M` (`ExteriorAlgebra.exteriorPower ℂ n M`)
that isolates its `AddCommGroup` and `Module ℂ` instances from `CliffordAlgebra`/`RingQuot`
unfolding during quotient and tensor-product typeclass synthesis. -/
structure ExtPow (M : Type*) [AddCommGroup M] [Module ℂ M] (n : ℕ) where
  val : ⋀[ℂ]^n M

/-- Underlying equivalence `ExtPow M n ≃ ⋀[ℂ]^n M`. -/
def ExtPow.valEquiv (M : Type*) [AddCommGroup M] [Module ℂ M] (n : ℕ) :
    ExtPow M n ≃ ⋀[ℂ]^n M where
  toFun := ExtPow.val
  invFun := ExtPow.mk
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance ExtPow.instAddCommGroup (M : Type*) [AddCommGroup M] [Module ℂ M] (n : ℕ) :
    AddCommGroup (ExtPow M n) :=
  (ExtPow.valEquiv M n).addCommGroup

noncomputable instance ExtPow.instModule (M : Type*) [AddCommGroup M] [Module ℂ M] (n : ℕ) :
    Module ℂ (ExtPow M n) :=
  (ExtPow.valEquiv M n).module ℂ

/-- Canonical linear equivalence `ExtPow M n ≃ₗ[ℂ] ⋀[ℂ]^n M`. -/
noncomputable def ExtPow.linearEquiv (M : Type*) [AddCommGroup M] [Module ℂ M] (n : ℕ) :
    ExtPow M n ≃ₗ[ℂ] ⋀[ℂ]^n M where
  toEquiv := ExtPow.valEquiv M n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The current Lie algebra `𝔤 = E(U) ⊗_ℂ L(V)`, where `E(U) = TrivSqZeroExt ℂ U` is the
square-zero extension `ℂ ⊕ U` and `L(V) = FreeLieAlgebra ℂ X`. -/
abbrev SqZeroFreeLie (U X : Type*) [AddCommGroup U] [Module ℂ U] :=
  TrivSqZeroExt ℂ U ⊗[ℂ] FreeLieAlgebra ℂ X

/-- Derivation step on `ExteriorAlgebra ℂ L × ExteriorAlgebra ℂ L` extending `ad_x` on `L`. -/
noncomputable def extAdStep (L : Type*) [LieRing L] [LieAlgebra ℂ L] (x : L) :
    L →ₗ[ℂ] (ExteriorAlgebra ℂ L × ExteriorAlgebra ℂ L) →ₗ[ℂ]
      (ExteriorAlgebra ℂ L × ExteriorAlgebra ℂ L) :=
  LinearMap.mk₂ ℂ
    (fun y p => (ExteriorAlgebra.ι ℂ y * p.1,
      ExteriorAlgebra.ι ℂ ⁅x, y⁆ * p.1 + ExteriorAlgebra.ι ℂ y * p.2))
    (fun y₁ y₂ p => by
      apply Prod.ext
      · simp [map_add, add_mul]
      · simp [map_add, lie_add, add_mul]; abel)
    (fun c y p => by
      apply Prod.ext
      · simp [map_smul]
      · simp [map_smul, lie_smul, smul_add])
    (fun y p₁ p₂ => by
      apply Prod.ext
      · simp [mul_add]
      · simp [mul_add]; abel)
    (fun c y p => by
      apply Prod.ext
      · simp
      · simp [smul_add])

/-- Folded pair `(ω, ad_x ω)` on `ExteriorAlgebra ℂ L`. -/
noncomputable def extAdPair (L : Type*) [LieRing L] [LieAlgebra ℂ L] (x : L) :
    ExteriorAlgebra ℂ L →ₗ[ℂ] (ExteriorAlgebra ℂ L × ExteriorAlgebra ℂ L) :=
  CliffordAlgebra.foldr (0 : QuadraticForm ℂ L) (extAdStep L x)
    (fun y p => by
      apply Prod.ext
      · change ExteriorAlgebra.ι ℂ y * (ExteriorAlgebra.ι ℂ y * p.1) = (0 : ℂ) • p.1
        rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, zero_smul]
      · change ExteriorAlgebra.ι ℂ ⁅x, y⁆ * (ExteriorAlgebra.ι ℂ y * p.1) +
            ExteriorAlgebra.ι ℂ y * (ExteriorAlgebra.ι ℂ ⁅x, y⁆ * p.1 +
              ExteriorAlgebra.ι ℂ y * p.2) = (0 : ℂ) • p.2
        rw [mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ExteriorAlgebra.ι_sq_zero,
          zero_mul, add_zero, ← add_mul, ExteriorAlgebra.ι_add_mul_swap, zero_mul, zero_smul])
    ((1, 0) : ExteriorAlgebra ℂ L × ExteriorAlgebra ℂ L)

/-- The adjoint derivation `ad_x` of a Lie algebra `L` on its exterior algebra `ExteriorAlgebra ℂ L`,
satisfying `ad_x 1 = 0` and `ad_x (ι y * ω) = ι ⁅x, y⁆ * ω + ι y * ad_x ω`. -/
noncomputable def extAd (L : Type*) [LieRing L] [LieAlgebra ℂ L] (x : L) :
    ExteriorAlgebra ℂ L →ₗ[ℂ] ExteriorAlgebra ℂ L :=
  (LinearMap.snd ℂ (ExteriorAlgebra ℂ L) (ExteriorAlgebra ℂ L)).comp (extAdPair L x)

/-- Recursive step for the Chevalley-Eilenberg differential on `ExteriorAlgebra ℂ L ⊗_ℂ M`,
implementing `d((x ∧ ω) ⊗ m) = ω ⊗ ⁅x, m⁆ - (x ∧ d(ω ⊗ m)) + (ad_x ω) ⊗ m`. -/
noncomputable def ceDiffStep (L M : Type*) [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M] :
    L →ₗ[ℂ]
      (ExteriorAlgebra ℂ L × (M →ₗ[ℂ] ExteriorAlgebra ℂ L ⊗[ℂ] M)) →ₗ[ℂ]
      (ExteriorAlgebra ℂ L × (M →ₗ[ℂ] ExteriorAlgebra ℂ L ⊗[ℂ] M)) :=
  LinearMap.mk₂ ℂ
    (fun x p =>
      (ExteriorAlgebra.ι ℂ x * p.1,
       { toFun := fun m =>
           p.1 ⊗ₜ[ℂ] ⁅x, m⁆ -
             LinearMap.rTensor M (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) (p.2 m) +
             extAd L x p.1 ⊗ₜ[ℂ] m
         map_add' := fun m₁ m₂ => by
           simp only [lie_add, TensorProduct.tmul_add, map_add]
           abel
         map_smul' := fun c m => by
           simp only [lie_smul, TensorProduct.tmul_smul, map_smul, smul_sub, smul_add,
             RingHom.id_apply] }))
    (fun x₁ x₂ p => by
      have hf1 : ∀ (z : L) (a : ExteriorAlgebra ℂ L), (extAdPair L z a).1 = a := by
        intro z a
        induction a using CliffordAlgebra.left_induction with
        | algebraMap r =>
          rw [extAdPair, CliffordAlgebra.foldr_algebraMap]
          simp [Algebra.algebraMap_eq_smul_one]
        | add u v hu hv => simp only [map_add, Prod.fst_add, hu, hv]
        | ι_mul u w hu =>
          rw [extAdPair, CliffordAlgebra.foldr_mul, CliffordAlgebra.foldr_ι]
          change (extAdStep L z w (extAdPair L z u)).1 = ExteriorAlgebra.ι ℂ w * u
          simp only [extAdStep, LinearMap.mk₂_apply, hu]
      have had : extAd L (x₁ + x₂) p.1 = extAd L x₁ p.1 + extAd L x₂ p.1 := by
        have hstep : ∀ ω : ExteriorAlgebra ℂ L,
            extAdPair L (x₁ + x₂) ω = (ω, extAd L x₁ ω + extAd L x₂ ω) := by
          intro ω
          induction ω using CliffordAlgebra.left_induction with
          | algebraMap r =>
            rw [extAdPair, extAd, extAd, LinearMap.comp_apply, LinearMap.comp_apply,
              extAdPair, extAdPair, CliffordAlgebra.foldr_algebraMap,
              CliffordAlgebra.foldr_algebraMap, CliffordAlgebra.foldr_algebraMap]
            simp [Algebra.algebraMap_eq_smul_one]
          | add a b ha hb =>
            apply Prod.ext
            · simp only [map_add, Prod.fst_add, ha, hb]
            · simp only [map_add, Prod.snd_add, ha, hb]; abel
          | ι_mul a y ha =>
            apply Prod.ext
            · exact hf1 (x₁ + x₂) (ExteriorAlgebra.ι ℂ y * a)
            · simp only [extAd, LinearMap.comp_apply, LinearMap.snd_apply, extAdPair,
                CliffordAlgebra.foldr_mul, CliffordAlgebra.foldr_ι]
              change (extAdStep L (x₁ + x₂) y (extAdPair L (x₁ + x₂) a)).2 =
                (extAdStep L x₁ y (extAdPair L x₁ a)).2 + (extAdStep L x₂ y (extAdPair L x₂ a)).2
              rw [ha]
              simp only [extAdStep, LinearMap.mk₂_apply, hf1, add_lie, map_add, add_mul, mul_add]
              abel
        have := congrArg Prod.snd (hstep p.1)
        simpa [extAd] using this
      have hmul_add : ∀ t : ExteriorAlgebra ℂ L ⊗[ℂ] M,
          LinearMap.rTensor M (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (x₁ + x₂))) t =
          LinearMap.rTensor M (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x₁)) t +
            LinearMap.rTensor M (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x₂)) t := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          simp only [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, map_add, add_mul,
            TensorProduct.add_tmul]
        | add a b ha hb =>
          rw [map_add (LinearMap.rTensor M (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (x₁ + x₂)))),
            map_add (LinearMap.rTensor M (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x₁))),
            map_add (LinearMap.rTensor M (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x₂))),
            ha, hb]
          abel
      apply Prod.ext
      · simp [map_add, add_mul]
      · ext m
        change p.1 ⊗ₜ[ℂ] ⁅x₁ + x₂, m⁆ -
            LinearMap.rTensor M (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (x₁ + x₂))) (p.2 m) +
            extAd L (x₁ + x₂) p.1 ⊗ₜ[ℂ] m =
          (p.1 ⊗ₜ[ℂ] ⁅x₁, m⁆ -
            LinearMap.rTensor M (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x₁)) (p.2 m) +
            extAd L x₁ p.1 ⊗ₜ[ℂ] m) +
          (p.1 ⊗ₜ[ℂ] ⁅x₂, m⁆ -
            LinearMap.rTensor M (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x₂)) (p.2 m) +
            extAd L x₂ p.1 ⊗ₜ[ℂ] m)
        rw [add_lie, TensorProduct.tmul_add, hmul_add, had, TensorProduct.add_tmul]
        abel)
    (fun c x p => by
      have hf1 : ∀ (z : L) (a : ExteriorAlgebra ℂ L), (extAdPair L z a).1 = a := by
        intro z a
        induction a using CliffordAlgebra.left_induction with
        | algebraMap r =>
          rw [extAdPair, CliffordAlgebra.foldr_algebraMap]
          simp [Algebra.algebraMap_eq_smul_one]
        | add u v hu hv => simp only [map_add, Prod.fst_add, hu, hv]
        | ι_mul u w hu =>
          rw [extAdPair, CliffordAlgebra.foldr_mul, CliffordAlgebra.foldr_ι]
          change (extAdStep L z w (extAdPair L z u)).1 = ExteriorAlgebra.ι ℂ w * u
          simp only [extAdStep, LinearMap.mk₂_apply, hu]
      have had : extAd L (c • x) p.1 = c • extAd L x p.1 := by
        have hstep : ∀ ω : ExteriorAlgebra ℂ L,
            extAdPair L (c • x) ω = (ω, c • extAd L x ω) := by
          intro ω
          induction ω using CliffordAlgebra.left_induction with
          | algebraMap r =>
            rw [extAdPair, extAd, LinearMap.comp_apply, extAdPair,
              CliffordAlgebra.foldr_algebraMap, CliffordAlgebra.foldr_algebraMap]
            simp [Algebra.algebraMap_eq_smul_one]
          | add a b ha hb =>
            apply Prod.ext
            · simp only [map_add, Prod.fst_add, ha, hb]
            · simp only [map_add, Prod.snd_add, ha, hb, smul_add]
          | ι_mul a y ha =>
            apply Prod.ext
            · exact hf1 (c • x) (ExteriorAlgebra.ι ℂ y * a)
            · simp only [extAd, LinearMap.comp_apply, LinearMap.snd_apply, extAdPair,
                CliffordAlgebra.foldr_mul, CliffordAlgebra.foldr_ι]
              change (extAdStep L (c • x) y (extAdPair L (c • x) a)).2 =
                c • (extAdStep L x y (extAdPair L x a)).2
              rw [ha]
              simp only [extAdStep, LinearMap.mk₂_apply, hf1, smul_lie, map_smul,
                smul_mul_assoc, mul_smul_comm, smul_add]
              rfl
        have := congrArg Prod.snd (hstep p.1)
        simpa [extAd] using this
      have hmul_smul : ∀ t : ExteriorAlgebra ℂ L ⊗[ℂ] M,
          LinearMap.rTensor M (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (c • x))) t =
          c • LinearMap.rTensor M (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) t := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          simp only [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, map_smul,
            smul_mul_assoc, TensorProduct.smul_tmul']
        | add a b ha hb => rw [map_add, map_add, ha, hb, smul_add]
      apply Prod.ext
      · simp [map_smul]
      · ext m
        change p.1 ⊗ₜ[ℂ] ⁅c • x, m⁆ -
            LinearMap.rTensor M (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (c • x))) (p.2 m) +
            extAd L (c • x) p.1 ⊗ₜ[ℂ] m =
          c • (p.1 ⊗ₜ[ℂ] ⁅x, m⁆ -
            LinearMap.rTensor M (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) (p.2 m) +
            extAd L x p.1 ⊗ₜ[ℂ] m)
        rw [smul_lie, TensorProduct.tmul_smul, hmul_smul, had, smul_add, smul_sub,
          TensorProduct.smul_tmul', TensorProduct.smul_tmul'])
    (fun x p₁ p₂ => by
      apply Prod.ext
      · simp [mul_add]
      · ext m
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add,
          Prod.snd_add, TensorProduct.add_tmul, map_add]
        abel)
    (fun x c p => by
      apply Prod.ext
      · simp
      · ext m
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst,
          Prod.smul_snd, TensorProduct.smul_tmul', map_smul, smul_sub, smul_add])

/-- The total Chevalley-Eilenberg differential `ExteriorAlgebra ℂ L ⊗_ℂ M → ExteriorAlgebra ℂ L ⊗_ℂ M`. -/
noncomputable def ceDiffTotal (L M : Type*) [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M] :
    (ExteriorAlgebra ℂ L ⊗[ℂ] M) →ₗ[ℂ] (ExteriorAlgebra ℂ L ⊗[ℂ] M) :=
  TensorProduct.lift <|
    (LinearMap.snd ℂ (ExteriorAlgebra ℂ L) (M →ₗ[ℂ] ExteriorAlgebra ℂ L ⊗[ℂ] M)).comp <|
      CliffordAlgebra.foldr (0 : QuadraticForm ℂ L) (ceDiffStep L M)
        (fun x p => by
          have had_mul : extAd L x (ExteriorAlgebra.ι ℂ x * p.1) =
              ExteriorAlgebra.ι ℂ x * extAd L x p.1 := by
            have hf1 : (extAdPair L x p.1).1 = p.1 := by
              induction p.1 using CliffordAlgebra.left_induction with
              | algebraMap r =>
                rw [extAdPair, CliffordAlgebra.foldr_algebraMap]
                simp [Algebra.algebraMap_eq_smul_one]
              | add u v hu hv => simp only [map_add, Prod.fst_add, hu, hv]
              | ι_mul u w hu =>
                rw [extAdPair, CliffordAlgebra.foldr_mul, CliffordAlgebra.foldr_ι]
                change (extAdStep L x w (extAdPair L x u)).1 = ExteriorAlgebra.ι ℂ w * u
                simp only [extAdStep, LinearMap.mk₂_apply, hu]
            rw [extAd, LinearMap.comp_apply, LinearMap.snd_apply, extAdPair,
              CliffordAlgebra.foldr_mul, CliffordAlgebra.foldr_ι]
            change (extAdStep L x x (extAdPair L x p.1)).2 =
              ExteriorAlgebra.ι ℂ x * (extAdPair L x p.1).2
            simp only [extAdStep, LinearMap.mk₂_apply, hf1, lie_self, map_zero, zero_mul, zero_add]
          apply Prod.ext
          · change ExteriorAlgebra.ι ℂ x * (ExteriorAlgebra.ι ℂ x * p.1) = (0 : ℂ) • p.1
            rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, zero_smul]
          · ext m
            have hsq : ∀ t : ExteriorAlgebra ℂ L ⊗[ℂ] M,
                LinearMap.rTensor M (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x))
                  (LinearMap.rTensor M (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) t) = 0 := by
              intro t
              induction t using TensorProduct.induction_on with
              | zero => simp
              | tmul a b =>
                simp only [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, ← mul_assoc,
                  ExteriorAlgebra.ι_sq_zero, zero_mul, TensorProduct.zero_tmul]
              | add a b ha hb => simp [map_add, ha, hb]
            change (ExteriorAlgebra.ι ℂ x * p.1) ⊗ₜ[ℂ] ⁅x, m⁆ -
                LinearMap.rTensor M (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x))
                  (p.1 ⊗ₜ[ℂ] ⁅x, m⁆ -
                    LinearMap.rTensor M (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) (p.2 m) +
                    extAd L x p.1 ⊗ₜ[ℂ] m) +
                extAd L x (ExteriorAlgebra.ι ℂ x * p.1) ⊗ₜ[ℂ] m = ((0 : ℂ) • p.2) m
            simp only [map_add, map_sub, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply,
              hsq, had_mul, zero_smul, LinearMap.zero_apply]
            abel)
        ((1, 0) : ExteriorAlgebra ℂ L × (M →ₗ[ℂ] ExteriorAlgebra ℂ L ⊗[ℂ] M))

/-- Inclusion of `ExtPow L n ⊗_ℂ M` into `ExteriorAlgebra ℂ L ⊗_ℂ M`. -/
noncomputable def ceChainIncl (L M : Type*) [AddCommGroup L] [Module ℂ L]
    [AddCommGroup M] [Module ℂ M] (n : ℕ) :
    (ExtPow L n ⊗[ℂ] M) →ₗ[ℂ] (ExteriorAlgebra ℂ L ⊗[ℂ] M) :=
  LinearMap.rTensor M ((⋀[ℂ]^n L).subtype.comp (ExtPow.linearEquiv L n).toLinearMap)

/-- Projection from `ExteriorAlgebra ℂ L` onto `ExtPow L n`. -/
noncomputable def extProj (L : Type*) [AddCommGroup L] [Module ℂ L] (n : ℕ) :
    ExteriorAlgebra ℂ L →ₗ[ℂ] ExtPow L n :=
  (ExtPow.linearEquiv L n).symm.toLinearMap.comp <|
    (DirectSum.component ℂ ℕ (fun i => ⋀[ℂ]^i L) n).comp
      (ExteriorAlgebra.GradedAlgebra.liftι ℂ L).toLinearMap

/-- The Chevalley-Eilenberg boundary operator `d_n : ExtPow L n ⊗ M → ExtPow L (n - 1) ⊗ M`. -/
noncomputable def ceDiff (L M : Type*) [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M] :
    (n : ℕ) → (ExtPow L n ⊗[ℂ] M) →ₗ[ℂ] (ExtPow L (n - 1) ⊗[ℂ] M)
  | 0 => 0
  | n + 1 =>
      (LinearMap.rTensor M (extProj L n)).comp
        ((ceDiffTotal L M).comp (ceChainIncl L M (n + 1)))

/-- The `n`-th Lie algebra homology `H_n(L, M) = ker d_n / im d_{n+1}` of a complex Lie algebra
`L` with coefficients in a Lie module `M`. -/
noncomputable abbrev LieHomology (L M : Type*) [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M] (n : ℕ) : Type _ :=
  LinearMap.ker (ceDiff L M n) ⧸
    (LinearMap.range (ceDiff L M (n + 1))).comap (LinearMap.ker (ceDiff L M n)).subtype

/-- Trivial Lie module action of any complex Lie algebra `L` on `ℂ`. -/
instance instTrivialLieRingModuleComplex (L : Type*) [LieRing L] : LieRingModule L ℂ where
  bracket _ _ := 0
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  leibniz_lie _ _ _ := by simp

instance instTrivialLieModuleComplex (L : Type*) [LieRing L] [LieAlgebra ℂ L] :
    LieModule ℂ L ℂ where
  smul_lie _ _ _ := by change (0 : ℂ) = _ • (0 : ℂ); simp
  lie_smul _ _ _ := by change (0 : ℂ) = _ • (0 : ℂ); simp

/-- Action of a complex Lie algebra `L` on `U ⊗_ℂ L` given by `⁅x, u ⊗ y⁆ = u ⊗ ⁅x, y⁆`. -/
noncomputable def tensorAdjointAction (U L : Type*) [AddCommGroup U] [Module ℂ U]
    [LieRing L] [LieAlgebra ℂ L] : L →ₗ[ℂ] (U ⊗[ℂ] L →ₗ[ℂ] U ⊗[ℂ] L) where
  toFun x := LinearMap.lTensor U (LieModule.toEnd ℂ L L x)
  map_add' x y := by
    apply TensorProduct.ext'
    intro u z
    simp
  map_smul' c x := by
    apply TensorProduct.ext'
    intro u z
    simp

noncomputable instance instLieRingModuleTensorAdjoint (U L : Type*) [AddCommGroup U] [Module ℂ U]
    [LieRing L] [LieAlgebra ℂ L] : LieRingModule L (U ⊗[ℂ] L) where
  bracket x t := tensorAdjointAction U L x t
  add_lie x y t := by simp [map_add]
  lie_add x t₁ t₂ := by simp [map_add]
  leibniz_lie x y t := by
    change tensorAdjointAction U L x (tensorAdjointAction U L y t) =
      tensorAdjointAction U L ⁅x, y⁆ t + tensorAdjointAction U L y (tensorAdjointAction U L x t)
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u z =>
      simp only [tensorAdjointAction, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.lTensor_tmul,
        LieModule.toEnd_apply_apply]
      rw [leibniz_lie, TensorProduct.tmul_add]
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]; abel

noncomputable instance instLieModuleTensorAdjoint (U L : Type*) [AddCommGroup U] [Module ℂ U]
    [LieRing L] [LieAlgebra ℂ L] : LieModule ℂ L (U ⊗[ℂ] L) where
  smul_lie c x t := by
    change tensorAdjointAction U L (c • x) t = c • tensorAdjointAction U L x t
    simp [map_smul]
  lie_smul c x t := by
    change tensorAdjointAction U L x (c • t) = c • tensorAdjointAction U L x t
    simp [map_smul]

/-- Auxiliary alternating map defining the diagonal action of `L` on `⋀^q M`:
`v ↦ ∑ i, v_0 ∧ ⋯ ∧ ⁅x, v_i⁆ ∧ ⋯ ∧ v_{q-1}`. -/
noncomputable def extPowerLieActionAlt (L M : Type*) [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M] (q : ℕ) (x : L) :
    M [⋀^Fin q]→ₗ[ℂ] ⋀[ℂ]^q M where
  toFun v := ∑ i : Fin q, exteriorPower.ιMulti ℂ q (Function.update v i ⁅x, v i⁆)
  map_update_add' := fun {inst} v k y z => by
    obtain rfl : inst = instDecidableEqFin q := Subsingleton.elim _ _
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i = k
    · subst h
      simp only [Function.update_self, Function.update_idem, lie_add]
      exact (exteriorPower.ιMulti ℂ q).map_update_add v i ⁅x, y⁆ ⁅x, z⁆
    · simp only [Function.update_of_ne h]
      rw [Function.update_comm (Ne.symm h), Function.update_comm (Ne.symm h),
        Function.update_comm (Ne.symm h)]
      exact (exteriorPower.ιMulti ℂ q).map_update_add (Function.update v i ⁅x, v i⁆) k y z
  map_update_smul' := fun {inst} v k c y => by
    obtain rfl : inst = instDecidableEqFin q := Subsingleton.elim _ _
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i = k
    · subst h
      simp only [Function.update_self, Function.update_idem, lie_smul]
      exact (exteriorPower.ιMulti ℂ q).map_update_smul v i c ⁅x, y⁆
    · simp only [Function.update_of_ne h]
      rw [Function.update_comm (Ne.symm h), Function.update_comm (Ne.symm h)]
      exact (exteriorPower.ιMulti ℂ q).map_update_smul (Function.update v i ⁅x, v i⁆) k c y
  map_eq_zero_of_eq' := fun v a b hab hne => by
    have hzero : ∀ i : Fin q, i ≠ a → i ≠ b →
        exteriorPower.ιMulti ℂ q (Function.update v i ⁅x, v i⁆) = 0 := by
      intro i hia hib
      exact (exteriorPower.ιMulti ℂ q).map_eq_zero_of_eq _ (i := a) (j := b)
        (by simp [Function.update_of_ne hia.symm, Function.update_of_ne hib.symm, hab]) hne
    rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin q)))]
    · rw [Finset.sum_pair hne]
      have hswap : Function.update v b ⁅x, v b⁆ =
          (Function.update v a ⁅x, v a⁆) ∘ Equiv.swap a b := by
        ext i
        by_cases hia : i = a
        · subst hia; simp [Function.update_of_ne hne, Function.update_of_ne hne.symm, hab]
        · by_cases hib : i = b
          · subst hib; simp [hab]
          · simp [Equiv.swap_apply_of_ne_of_ne hia hib, Function.update_of_ne hia,
              Function.update_of_ne hib]
      rw [hswap, AlternatingMap.map_swap _ _ hne, add_neg_cancel]
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hzero i hi.1 hi.2

/-- The diagonal Lie module action of `L` on `ExtPow M q`. -/
noncomputable def extPowerLieAction (L M : Type*) [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M] (q : ℕ) (x : L) :
    ExtPow M q →ₗ[ℂ] ExtPow M q :=
  (ExtPow.linearEquiv M q).symm.toLinearMap.comp <|
    (exteriorPower.alternatingMapLinearEquiv (extPowerLieActionAlt L M q x)).comp
      (ExtPow.linearEquiv M q).toLinearMap

noncomputable instance instLieRingModuleExtPow (L M : Type*) [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M] (q : ℕ) :
    LieRingModule L (ExtPow M q) where
  bracket x ω := extPowerLieAction L M q x ω
  add_lie x y ω := by
    have hmap :
        exteriorPower.alternatingMapLinearEquiv (extPowerLieActionAlt L M q (x + y)) =
        exteriorPower.alternatingMapLinearEquiv (extPowerLieActionAlt L M q x) +
          exteriorPower.alternatingMapLinearEquiv (extPowerLieActionAlt L M q y) := by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro v
      simp only [LinearMap.compAlternatingMap_apply,
        exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, LinearMap.add_apply,
        extPowerLieActionAlt, AlternatingMap.coe_mk, MultilinearMap.coe_mk, add_lie]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (exteriorPower.ιMulti ℂ q).map_update_add v i ⁅x, v i⁆ ⁅y, v i⁆
    change (ExtPow.linearEquiv M q).symm
        (exteriorPower.alternatingMapLinearEquiv (extPowerLieActionAlt L M q (x + y)) ω.val) =
      (ExtPow.linearEquiv M q).symm
        (exteriorPower.alternatingMapLinearEquiv (extPowerLieActionAlt L M q x) ω.val) +
      (ExtPow.linearEquiv M q).symm
        (exteriorPower.alternatingMapLinearEquiv (extPowerLieActionAlt L M q y) ω.val)
    rw [hmap, LinearMap.add_apply, map_add]
  lie_add x ω₁ ω₂ := map_add (extPowerLieAction L M q x) ω₁ ω₂
  leibniz_lie x y ω := by
    have hmap :
        exteriorPower.alternatingMapLinearEquiv (extPowerLieActionAlt L M q x) ∘ₗ
          exteriorPower.alternatingMapLinearEquiv (extPowerLieActionAlt L M q y) =
        exteriorPower.alternatingMapLinearEquiv (extPowerLieActionAlt L M q ⁅x, y⁆) +
          exteriorPower.alternatingMapLinearEquiv (extPowerLieActionAlt L M q y) ∘ₗ
            exteriorPower.alternatingMapLinearEquiv (extPowerLieActionAlt L M q x) := by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro v
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.add_apply,
        exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, extPowerLieActionAlt,
        AlternatingMap.coe_mk, MultilinearMap.coe_mk, map_sum]
      have hcomm :
          (∑ i : Fin q, ∑ j : Fin q,
            exteriorPower.ιMulti ℂ q
              (Function.update (Function.update v i ⁅y, v i⁆) j
                ⁅x, Function.update v i ⁅y, v i⁆ j⁆)) =
          (∑ i : Fin q, exteriorPower.ιMulti ℂ q (Function.update v i ⁅x, ⁅y, v i⁆⁆)) +
          ∑ i : Fin q, ∑ j ∈ Finset.univ.erase i,
            exteriorPower.ιMulti ℂ q
              (Function.update (Function.update v i ⁅y, v i⁆) j ⁅x, v j⁆) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        · simp [Function.update_idem]
        · refine Finset.sum_congr rfl fun j hj => ?_
          simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      have hcomm2 :
          (∑ i : Fin q, ∑ j : Fin q,
            exteriorPower.ιMulti ℂ q
              (Function.update (Function.update v i ⁅x, v i⁆) j
                ⁅y, Function.update v i ⁅x, v i⁆ j⁆)) =
          (∑ i : Fin q, exteriorPower.ιMulti ℂ q (Function.update v i ⁅y, ⁅x, v i⁆⁆)) +
          ∑ i : Fin q, ∑ j ∈ Finset.univ.erase i,
            exteriorPower.ιMulti ℂ q
              (Function.update (Function.update v i ⁅y, v i⁆) j ⁅x, v j⁆) := by
        have hswap :
            (∑ i : Fin q, ∑ j ∈ Finset.univ.erase i,
              exteriorPower.ιMulti ℂ q
                (Function.update (Function.update v i ⁅x, v i⁆) j ⁅y, v j⁆)) =
            ∑ i : Fin q, ∑ j ∈ Finset.univ.erase i,
              exteriorPower.ιMulti ℂ q
                (Function.update (Function.update v i ⁅y, v i⁆) j ⁅x, v j⁆) := by
          trans (∑ j : Fin q, ∑ i : Fin q,
            if i ≠ j then exteriorPower.ιMulti ℂ q
              (Function.update (Function.update v i ⁅x, v i⁆) j ⁅y, v j⁆) else 0)
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext j; simp [ne_comm]
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
            refine Finset.sum_congr (by ext i; simp) fun i hi => ?_
            rw [Function.update_comm (Finset.mem_erase.mp hi).1]
        rw [← hswap, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        · simp [Function.update_idem]
        · refine Finset.sum_congr rfl fun j hj => ?_
          simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hcomm, hcomm2, ← add_assoc]
      congr 1
      calc
        ∑ i : Fin q, exteriorPower.ιMulti ℂ q (Function.update v i ⁅x, ⁅y, v i⁆⁆)
          = ∑ i : Fin q, (exteriorPower.ιMulti ℂ q (Function.update v i ⁅⁅x, y⁆, v i⁆) +
              exteriorPower.ιMulti ℂ q (Function.update v i ⁅y, ⁅x, v i⁆⁆)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [leibniz_lie]
            exact (exteriorPower.ιMulti ℂ q).map_update_add v i ⁅⁅x, y⁆, v i⁆ ⁅y, ⁅x, v i⁆⁆
        _ = (∑ i : Fin q, exteriorPower.ιMulti ℂ q (Function.update v i ⁅⁅x, y⁆, v i⁆)) +
              ∑ i : Fin q, exteriorPower.ιMulti ℂ q (Function.update v i ⁅y, ⁅x, v i⁆⁆) :=
            Finset.sum_add_distrib
    change (ExtPow.linearEquiv M q).symm
        ((exteriorPower.alternatingMapLinearEquiv (extPowerLieActionAlt L M q x) ∘ₗ
          exteriorPower.alternatingMapLinearEquiv (extPowerLieActionAlt L M q y)) ω.val) =
      (ExtPow.linearEquiv M q).symm
        (exteriorPower.alternatingMapLinearEquiv (extPowerLieActionAlt L M q ⁅x, y⁆) ω.val) +
      (ExtPow.linearEquiv M q).symm
        ((exteriorPower.alternatingMapLinearEquiv (extPowerLieActionAlt L M q y) ∘ₗ
          exteriorPower.alternatingMapLinearEquiv (extPowerLieActionAlt L M q x)) ω.val)
    rw [hmap, LinearMap.add_apply, map_add]

noncomputable instance instLieModuleExtPow (L M : Type*) [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M] (q : ℕ) :
    LieModule ℂ L (ExtPow M q) where
  smul_lie c x ω := by
    have hmap :
        exteriorPower.alternatingMapLinearEquiv (extPowerLieActionAlt L M q (c • x)) =
        c • exteriorPower.alternatingMapLinearEquiv (extPowerLieActionAlt L M q x) := by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro v
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.smul_apply,
        exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, extPowerLieActionAlt,
        AlternatingMap.coe_mk, MultilinearMap.coe_mk, smul_lie]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (exteriorPower.ιMulti ℂ q).map_update_smul v i c ⁅x, v i⁆
    change (ExtPow.linearEquiv M q).symm
        (exteriorPower.alternatingMapLinearEquiv (extPowerLieActionAlt L M q (c • x)) ω.val) =
      c • (ExtPow.linearEquiv M q).symm
        (exteriorPower.alternatingMapLinearEquiv (extPowerLieActionAlt L M q x) ω.val)
    rw [hmap, LinearMap.smul_apply, map_smul]
  lie_smul c x ω := map_smul (extPowerLieAction L M q x) c ω

/-- The universal free-Lie action map `α_M : (X → M) → M`, `f ↦ ∑ x, ⁅of x, f x⁆`. -/
noncomputable def freeLieActionMap (X : Type*) [Fintype X] (M : Type*)
    [AddCommGroup M] [Module ℂ M]
    [LieRingModule (FreeLieAlgebra ℂ X) M] [LieModule ℂ (FreeLieAlgebra ℂ X) M] :
    (X → M) →ₗ[ℂ] M where
  toFun f := ∑ x : X, ⁅FreeLieAlgebra.of ℂ x, f x⁆
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum]

/-- Canonical `ℂ`-linear map `FreeLieAlgebra ℂ X → FreeAlgebra ℂ X` sending `of x` to
`FreeAlgebra.ι ℂ x` and brackets to ring commutators. -/
noncomputable def freeLieToFreeAlgebra (X : Type*) :
    FreeLieAlgebra ℂ X →ₗ[ℂ] FreeAlgebra ℂ X :=
  letI : LieRing (FreeAlgebra ℂ X) := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ (FreeAlgebra ℂ X) := LieAlgebra.ofAssociativeAlgebra
  (FreeLieAlgebra.lift ℂ (FreeAlgebra.ι ℂ)).toLinearMap

/-- The adjoint action of `FreeLieAlgebra ℂ X` on `FreeAlgebra ℂ X`,
`⁅y, a⁆ = freeLieToFreeAlgebra y * a - a * freeLieToFreeAlgebra y`. -/
noncomputable instance instLieRingModuleFreeAlgebra (X : Type*) :
    LieRingModule (FreeLieAlgebra ℂ X) (FreeAlgebra ℂ X) where
  bracket y a := freeLieToFreeAlgebra X y * a - a * freeLieToFreeAlgebra X y
  add_lie y₁ y₂ a := by
    simp only [map_add, add_mul, mul_add]
    abel
  lie_add y a₁ a₂ := by
    simp only [mul_add, add_mul]
    abel
  leibniz_lie y₁ y₂ a := by
    have hbr : freeLieToFreeAlgebra X ⁅y₁, y₂⁆ =
        freeLieToFreeAlgebra X y₁ * freeLieToFreeAlgebra X y₂ -
          freeLieToFreeAlgebra X y₂ * freeLieToFreeAlgebra X y₁ := by
      let _ : LieRing (FreeAlgebra ℂ X) := LieRing.ofAssociativeRing
      let _ : LieAlgebra ℂ (FreeAlgebra ℂ X) := LieAlgebra.ofAssociativeAlgebra
      exact (FreeLieAlgebra.lift ℂ (FreeAlgebra.ι ℂ)).map_lie y₁ y₂
    change freeLieToFreeAlgebra X y₁ *
        (freeLieToFreeAlgebra X y₂ * a - a * freeLieToFreeAlgebra X y₂) -
      (freeLieToFreeAlgebra X y₂ * a - a * freeLieToFreeAlgebra X y₂) *
        freeLieToFreeAlgebra X y₁ =
      (freeLieToFreeAlgebra X ⁅y₁, y₂⁆ * a - a * freeLieToFreeAlgebra X ⁅y₁, y₂⁆) +
      (freeLieToFreeAlgebra X y₂ *
        (freeLieToFreeAlgebra X y₁ * a - a * freeLieToFreeAlgebra X y₁) -
      (freeLieToFreeAlgebra X y₁ * a - a * freeLieToFreeAlgebra X y₁) *
        freeLieToFreeAlgebra X y₂)
    rw [hbr]
    noncomm_ring

noncomputable instance instLieModuleFreeAlgebra (X : Type*) :
    LieModule ℂ (FreeLieAlgebra ℂ X) (FreeAlgebra ℂ X) where
  smul_lie c y a := by
    change freeLieToFreeAlgebra X (c • y) * a - a * freeLieToFreeAlgebra X (c • y) =
      c • (freeLieToFreeAlgebra X y * a - a * freeLieToFreeAlgebra X y)
    simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_sub]
  lie_smul c y a := by
    change freeLieToFreeAlgebra X y * (c • a) - (c • a) * freeLieToFreeAlgebra X y =
      c • (freeLieToFreeAlgebra X y * a - a * freeLieToFreeAlgebra X y)
    simp only [mul_smul_comm, smul_mul_assoc, smul_sub]

/-- Symmetrized product `∑_{σ ∈ S_q} ∏_i ι(v (σ i))` in `FreeAlgebra ℂ X`. -/
noncomputable def pbwSymElem (X : Type*) {q : ℕ} (v : Fin q → FreeLieAlgebra ℂ X) :
    FreeAlgebra ℂ X :=
  ∑ σ : Equiv.Perm (Fin q), (List.ofFn fun i : Fin q => freeLieToFreeAlgebra X (v (σ i))).prod

/-- The `q`-th PBW symmetric summand `Sym^q L(V)` inside `FreeAlgebra ℂ X`, as an
`L(V)`-submodule under the adjoint action. -/
noncomputable def pbwSymSubmodule (X : Type*) (q : ℕ) :
    LieSubmodule ℂ (FreeLieAlgebra ℂ X) (FreeAlgebra ℂ X) where
  carrier := Submodule.span ℂ (Set.range (pbwSymElem X (q := q)))
  add_mem' ha hb := Submodule.add_mem _ ha hb
  zero_mem' := Submodule.zero_mem _
  smul_mem' c _ ha := Submodule.smul_mem _ c ha
  lie_mem := fun {y a} ha => by
    induction ha using Submodule.span_induction with
    | zero => simp
    | add u v _ _ hu hv =>
      rw [lie_add]; exact Submodule.add_mem _ hu hv
    | smul c u _ hu =>
      rw [lie_smul]; exact Submodule.smul_mem _ c hu
    | mem u hu =>
      rcases hu with ⟨v, rfl⟩
      have hderiv : ∀ (n : ℕ) (f : Fin n → FreeAlgebra ℂ X),
          freeLieToFreeAlgebra X y * (List.ofFn f).prod -
            (List.ofFn f).prod * freeLieToFreeAlgebra X y =
          ∑ k : Fin n,
            (List.ofFn (Function.update f k
              (freeLieToFreeAlgebra X y * f k - f k * freeLieToFreeAlgebra X y))).prod := by
        intro n
        induction n with
        | zero => intro f; simp
        | succ n ih =>
          intro f
          rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
          have h0 : Function.update f 0
              (freeLieToFreeAlgebra X y * f 0 - f 0 * freeLieToFreeAlgebra X y) =
              Fin.cons (freeLieToFreeAlgebra X y * f 0 - f 0 * freeLieToFreeAlgebra X y)
                (f ∘ Fin.succ) := by
            ext i; cases i using Fin.cases <;> simp
          have hsucc : ∀ k : Fin n,
              Function.update f k.succ
                (freeLieToFreeAlgebra X y * f k.succ - f k.succ * freeLieToFreeAlgebra X y) =
              Fin.cons (f 0) (Function.update (f ∘ Fin.succ) k
                (freeLieToFreeAlgebra X y * f k.succ - f k.succ * freeLieToFreeAlgebra X y)) := by
            intro k; ext i; cases i using Fin.cases with
            | zero => simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]
            | succ j =>
              by_cases hjk : j = k
              · subst hjk; simp
              · simp [Function.update_of_ne hjk, Function.update_of_ne (Fin.succ_injective _ |>.ne hjk)]
          rw [h0, List.ofFn_succ, Fin.cons_zero]
          have htail0 : (fun i : Fin n =>
              Fin.cons (α := fun _ => FreeAlgebra ℂ X)
                (freeLieToFreeAlgebra X y * f 0 - f 0 * freeLieToFreeAlgebra X y)
                (f ∘ Fin.succ) i.succ) = f ∘ Fin.succ := by
            ext i; simp
          rw [htail0, List.prod_cons]
          have hsum_succ :
              (∑ k : Fin n,
                (List.ofFn (Function.update f k.succ
                  (freeLieToFreeAlgebra X y * f k.succ - f k.succ * freeLieToFreeAlgebra X y))).prod) =
              f 0 * ∑ k : Fin n,
                (List.ofFn (Function.update (f ∘ Fin.succ) k
                  (freeLieToFreeAlgebra X y * (f ∘ Fin.succ) k -
                    (f ∘ Fin.succ) k * freeLieToFreeAlgebra X y))).prod := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hsucc k, List.ofFn_succ, Fin.cons_zero, List.prod_cons]
            congr 2
          rw [hsum_succ, ← ih (f ∘ Fin.succ)]
          noncomm_ring
      have hbr : ∀ z : FreeLieAlgebra ℂ X,
          freeLieToFreeAlgebra X y * freeLieToFreeAlgebra X z -
            freeLieToFreeAlgebra X z * freeLieToFreeAlgebra X y =
          freeLieToFreeAlgebra X ⁅y, z⁆ := by
        intro z
        let _ : LieRing (FreeAlgebra ℂ X) := LieRing.ofAssociativeRing
        let _ : LieAlgebra ℂ (FreeAlgebra ℂ X) := LieAlgebra.ofAssociativeAlgebra
        exact ((FreeLieAlgebra.lift ℂ (FreeAlgebra.ι ℂ)).map_lie y z).symm
      have heq : ⁅y, pbwSymElem X v⁆ =
          ∑ j : Fin q, pbwSymElem X (Function.update v j ⁅y, v j⁆) := by
        change freeLieToFreeAlgebra X y * pbwSymElem X v -
            pbwSymElem X v * freeLieToFreeAlgebra X y = _
        unfold pbwSymElem
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        calc
          ∑ σ : Equiv.Perm (Fin q),
              (freeLieToFreeAlgebra X y * (List.ofFn fun i : Fin q => freeLieToFreeAlgebra X (v (σ i))).prod -
                (List.ofFn fun i : Fin q => freeLieToFreeAlgebra X (v (σ i))).prod * freeLieToFreeAlgebra X y)
            = ∑ σ : Equiv.Perm (Fin q), ∑ k : Fin q,
                (List.ofFn fun i : Fin q => freeLieToFreeAlgebra X
                  (Function.update v (σ k) ⁅y, v (σ k)⁆ (σ i))).prod := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [hderiv q (fun i => freeLieToFreeAlgebra X (v (σ i)))]
              refine Finset.sum_congr rfl fun k _ => ?_
              congr 1
              apply congrArg List.ofFn
              ext i
              by_cases hik : i = k
              · subst hik; simp [hbr]
              · simp [Function.update_of_ne hik, Function.update_of_ne (σ.injective.ne hik)]
          _ = ∑ σ : Equiv.Perm (Fin q), ∑ j : Fin q,
                (List.ofFn fun i : Fin q => freeLieToFreeAlgebra X
                  (Function.update v j ⁅y, v j⁆ (σ i))).prod := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              exact Fintype.sum_equiv σ _ _ fun _ => rfl
          _ = ∑ j : Fin q, ∑ σ : Equiv.Perm (Fin q),
                (List.ofFn fun i : Fin q => freeLieToFreeAlgebra X
                  (Function.update v j ⁅y, v j⁆ (σ i))).prod := Finset.sum_comm
      rw [heq]
      exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨_, rfl⟩

/-- The `m`-th `V`-homogeneous submodule of `FreeLieAlgebra ℂ X` (`m = 0` is `⊥`, `m = 1` is the
span of generators `of x`, and `m + 2` is spanned by `[of x, y]` for `y` of degree `m + 1`). -/
noncomputable def freeLieDeg (X : Type*) : ℕ → Submodule ℂ (FreeLieAlgebra ℂ X)
  | 0 => ⊥
  | 1 => Submodule.span ℂ (Set.range (FreeLieAlgebra.of ℂ))
  | m + 2 =>
      Submodule.span ℂ {z | ∃ (x : X) (y : FreeLieAlgebra ℂ X),
        y ∈ freeLieDeg X (m + 1) ∧ z = ⁅FreeLieAlgebra.of ℂ x, y⁆}

/-- The `V`-degree `m` homogeneous submodule of `ExtPow (U ⊗_ℂ FreeLieAlgebra ℂ X) q`. -/
noncomputable def wedgeDeg (U X : Type*) [AddCommGroup U] [Module ℂ U] (q m : ℕ) :
    Submodule ℂ (ExtPow (U ⊗[ℂ] FreeLieAlgebra ℂ X) q) :=
  Submodule.span ℂ {ω | ∃ (u : Fin q → U) (y : Fin q → FreeLieAlgebra ℂ X) (d : Fin q → ℕ),
    (∀ i, y i ∈ freeLieDeg X (d i)) ∧ (∑ i, d i = m) ∧
    ω = ExtPow.mk (exteriorPower.ιMulti ℂ q (fun i => u i ⊗ₜ[ℂ] y i))}

/-- The restriction of the universal action map `α` to `V`-degree `m → m + 1` on
`ExtPow (U ⊗_ℂ FreeLieAlgebra ℂ X) q`. -/
noncomputable def alphaDeg (U X : Type*) [AddCommGroup U] [Module ℂ U] [Fintype X] (q m : ℕ) :
    (X → wedgeDeg U X q m) →ₗ[ℂ] wedgeDeg U X q (m + 1) where
  toFun f :=
    ⟨freeLieActionMap X (ExtPow (U ⊗[ℂ] FreeLieAlgebra ℂ X) q) (fun x => (f x).1), by
      refine Submodule.sum_mem _ fun x _ => ?_
      have hact : ∀ ω : ExtPow (U ⊗[ℂ] FreeLieAlgebra ℂ X) q, ω ∈ wedgeDeg U X q m →
          ⁅FreeLieAlgebra.of ℂ x, ω⁆ ∈ wedgeDeg U X q (m + 1) := by
        intro ω hmem
        induction hmem using Submodule.span_induction with
        | zero => simp
        | add a b _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
        | smul c a _ ha => rw [lie_smul]; exact Submodule.smul_mem _ c ha
        | mem ω hω =>
          rcases hω with ⟨u, y, d, hd, hsum, rfl⟩
          have hval : ⁅FreeLieAlgebra.of ℂ x,
              ExtPow.mk (exteriorPower.ιMulti ℂ q (fun i => u i ⊗ₜ[ℂ] y i))⁆ =
              ∑ i : Fin q, ExtPow.mk (exteriorPower.ιMulti ℂ q
                (Function.update (fun j => u j ⊗ₜ[ℂ] y j) i
                  ⁅FreeLieAlgebra.of ℂ x, u i ⊗ₜ[ℂ] y i⁆)) := by
            change (ExtPow.linearEquiv _ q).symm
              (exteriorPower.alternatingMapLinearEquiv
                (extPowerLieActionAlt _ _ q (FreeLieAlgebra.of ℂ x))
                (exteriorPower.ιMulti ℂ q (fun i => u i ⊗ₜ[ℂ] y i))) = _
            simp only [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
              extPowerLieActionAlt, AlternatingMap.coe_mk, MultilinearMap.coe_mk, map_sum]
            rfl
          rw [hval]
          refine Submodule.sum_mem _ fun i _ => ?_
          have hbr : ⁅FreeLieAlgebra.of ℂ x, u i ⊗ₜ[ℂ] y i⁆ =
              u i ⊗ₜ[ℂ] ⁅FreeLieAlgebra.of ℂ x, y i⁆ := rfl
          have hupd : Function.update (fun j => u j ⊗ₜ[ℂ] y j) i
              ⁅FreeLieAlgebra.of ℂ x, u i ⊗ₜ[ℂ] y i⁆ =
              fun j => u j ⊗ₜ[ℂ] Function.update y i ⁅FreeLieAlgebra.of ℂ x, y i⁆ j := by
            ext j
            by_cases hj : j = i
            · subst hj; simp [hbr]
            · simp [Function.update_of_ne hj]
          rw [hupd]
          by_cases hdi : d i = 0
          · have hyi : y i = 0 := by
              have h := hd i; rw [hdi] at h; exact h
            have hzero : exteriorPower.ιMulti ℂ q
                (fun j => u j ⊗ₜ[ℂ] Function.update y i ⁅FreeLieAlgebra.of ℂ x, y i⁆ j) = 0 := by
              refine (exteriorPower.ιMulti ℂ q).toMultilinearMap.map_coord_zero i ?_
              simp [hyi]
            rw [hzero]
            exact Submodule.zero_mem _
          · refine Submodule.subset_span ⟨u, Function.update y i ⁅FreeLieAlgebra.of ℂ x, y i⁆,
              Function.update d i (d i + 1), ?_, ?_, rfl⟩
            · intro j
              by_cases hj : j = i
              · subst hj
                simp only [Function.update_self]
                obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hdi
                have hdj : y j ∈ freeLieDeg X (k + 1) := by
                  have h := hd j; rwa [hk] at h
                rw [hk]
                exact Submodule.subset_span ⟨x, y j, hdj, rfl⟩
              · simp only [Function.update_of_ne hj]; exact hd j
            · rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
              have hsplit : d i + ∑ j ∈ Finset.univ \ {i}, d j = m := by
                rw [Finset.sdiff_singleton_eq_erase, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
                exact hsum
              omega
      exact hact (f x).1 (f x).2⟩
  map_add' f g := by
    apply Subtype.ext
    exact map_add (freeLieActionMap X (ExtPow (U ⊗[ℂ] FreeLieAlgebra ℂ X) q))
      (fun x => (f x).1) (fun x => (g x).1)
  map_smul' c f := by
    apply Subtype.ext
    exact map_smul (freeLieActionMap X (ExtPow (U ⊗[ℂ] FreeLieAlgebra ℂ X) q)) c
      (fun x => (f x).1)

/-- The `V`-degree `m + 1` component of `H_0(L(V), ⋀^q (U ⊗_ℂ L(V)))`. -/
noncomputable abbrev H0Deg (U X : Type*) [AddCommGroup U] [Module ℂ U] [Fintype X] (q m : ℕ) :=
  wedgeDeg U X q (m + 1) ⧸ LinearMap.range (alphaDeg U X q m)

/-- The `V`-degree `m + 1` component of `H_1(L(V), ⋀^q (U ⊗_ℂ L(V)))`. -/
noncomputable abbrev H1Deg (U X : Type*) [AddCommGroup U] [Module ℂ U] [Fintype X] (q m : ℕ) :=
  LinearMap.ker (alphaDeg U X q m)

/-- Submodule of symmetric bilinear forms `X × X → ℂ` (modeling `Sym² V`). -/
def symBilin (X : Type*) : Submodule ℂ (X → X → ℂ) where
  carrier := {f | ∀ i j, f i j = f j i}
  add_mem' ha hb i j := by simp [ha i j, hb i j]
  zero_mem' _ _ := rfl
  smul_mem' c _ ha i j := by simp [ha i j]

/-- Complete structural characterization and exact calculations of the Lie algebra homology
`H_*(E(U) ⊗_ℂ L(V), ℂ)` for `E(U) = TrivSqZeroExt ℂ U` and `L(V) = FreeLieAlgebra ℂ X`. -/
theorem main :
    -- (1) Free Lie algebra homology reduction (homological dimension 1) for every L(V)-module M
    (∀ (X : Type) [Fintype X] (M : Type) [AddCommGroup M] [Module ℂ M]
        [LieRingModule (FreeLieAlgebra ℂ X) M] [LieModule ℂ (FreeLieAlgebra ℂ X) M],
      Nonempty (LieHomology (FreeLieAlgebra ℂ X) M 0 ≃ₗ[ℂ]
        (M ⧸ LinearMap.range (freeLieActionMap X M))) ∧
      Nonempty (LieHomology (FreeLieAlgebra ℂ X) M 1 ≃ₗ[ℂ]
        LinearMap.ker (freeLieActionMap X M)) ∧
      ∀ p : ℕ, 2 ≤ p → Subsingleton (LieHomology (FreeLieAlgebra ℂ X) M p)) ∧
    -- (2) Exact splitting & Hochschild-Serre collapse for 𝔤 = E(U) ⊗ L(V)
    (∀ (U : Type) [AddCommGroup U] [Module ℂ U] [Module ℂᵐᵒᵖ U] [IsCentralScalar ℂ U]
        (X : Type) [Fintype X],
      Nonempty (LieHomology (SqZeroFreeLie U X) ℂ 0 ≃ₗ[ℂ] ℂ) ∧
      ∀ n : ℕ,
        Nonempty (LieHomology (SqZeroFreeLie U X) ℂ (n + 1) ≃ₗ[ℂ]
          LieHomology (FreeLieAlgebra ℂ X) (ExtPow (U ⊗[ℂ] FreeLieAlgebra ℂ X) (n + 1)) 0 ×
          LieHomology (FreeLieAlgebra ℂ X) (ExtPow (U ⊗[ℂ] FreeLieAlgebra ℂ X) n) 1)) ∧
    -- (3) Explicit low-degree homology for all U and V
    (∀ (U : Type) [AddCommGroup U] [Module ℂ U] [Module ℂᵐᵒᵖ U] [IsCentralScalar ℂ U]
        (X : Type) [Fintype X],
      Nonempty (LieHomology (SqZeroFreeLie U X) ℂ 1 ≃ₗ[ℂ]
        (X → ℂ) × (U ⊗[ℂ] (X → ℂ))) ∧
      Nonempty (LieHomology (FreeLieAlgebra ℂ X) (FreeLieAlgebra ℂ X) 0 ≃ₗ[ℂ] (X → ℂ)) ∧
      Nonempty (LieHomology (FreeLieAlgebra ℂ X) (ExtPow (FreeLieAlgebra ℂ X) 2) 0 ≃ₗ[ℂ]
        ExtPow (X → ℂ) 2)) ∧
    -- (4) Complete period-2 shift solution for dim U = 1 (E(ℂ) = ℂ[ε]/(ε²))
    (∀ (X : Type) [Fintype X],
      (∀ q : ℕ, 2 ≤ q →
        Nonempty (LieHomology (FreeLieAlgebra ℂ X) (ExtPow (FreeLieAlgebra ℂ X) (q + 2)) 0 ≃ₗ[ℂ]
          LieHomology (FreeLieAlgebra ℂ X) (ExtPow (FreeLieAlgebra ℂ X) q) 1)) ∧
      Nonempty (LieHomology (FreeLieAlgebra ℂ X) (FreeLieAlgebra ℂ X) 1 ≃ₗ[ℂ]
        LieHomology (FreeLieAlgebra ℂ X) (ExtPow (FreeLieAlgebra ℂ X) 3) 0 × symBilin X)) ∧
    -- (5) Complete PBW / Hochschild shift isomorphism on symmetric powers Sym^q L(V)
    (∀ (X : Type) [Fintype X] (q : ℕ),
      Nonempty (LieHomology (FreeLieAlgebra ℂ X) (pbwSymSubmodule X (q + 1)) 0 ≃ₗ[ℂ]
        LieHomology (FreeLieAlgebra ℂ X) (pbwSymSubmodule X q) 1)) ∧
    -- (6) Abelian case (dim V = 1) and exact finite-dimensional graded Euler characteristic
    (∀ (U : Type) [AddCommGroup U] [Module ℂ U] [Module ℂᵐᵒᵖ U] [IsCentralScalar ℂ U]
        (X : Type) [Fintype X],
      (∀ [Unique X] (n : ℕ),
        Nonempty (LieHomology (SqZeroFreeLie U X) ℂ n ≃ₗ[ℂ] ExtPow (TrivSqZeroExt ℂ U) n)) ∧
      (∀ [FiniteDimensional ℂ U] (q m : ℕ),
        FiniteDimensional ℂ (wedgeDeg U X q m) ∧
        (Module.finrank ℂ (H0Deg U X q m) : ℤ) - (Module.finrank ℂ (H1Deg U X q m) : ℤ) =
          (Module.finrank ℂ (wedgeDeg U X q (m + 1)) : ℤ) -
            (Fintype.card X : ℤ) * (Module.finrank ℂ (wedgeDeg U X q m) : ℤ))) := by
  sorry

end OMA.S_mo_273196
