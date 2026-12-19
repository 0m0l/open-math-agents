import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Exact.Basic

/-!
# Künneth Formula for C*-Algebras: Equivalent Condition for Full Generality

Formalization of MathOverflow problem `mo-269088` (Schochet, *Topological methods
for C*-algebras II: geometric resolutions and the Künneth formula*, Pacific J. Math.
98 (1982), Remark 4.9 and Theorem 4.1).

We model a category of separable C*-algebras equipped with a nuclear tensor product,
a `ℤ/2`-graded `K`-theory functor, a natural external Künneth pairing `α(A, B)`,
six-term exact sequences for short exact sequences, and Schochet's geometric free
resolutions by bootstrap algebras.

We prove:
1. Condition `(1)` — that whenever `K_*(B)` is free and `f : A' → A''` is a
   `K_*`-isomorphism between nuclear C*-algebras, `(f ⊗ 1_B)_*` is an isomorphism —
   is equivalent to the Künneth isomorphism `α(A, B) : K_*(A) ⊗ K_*(B) ≅ K_*(A ⊗ B)`
   for all nuclear `A` (with no freeness assumption on `K_*(A)`) and all `B` with
   torsion-free `K_*(B)`.
2. Condition `(1)` further implies the full Künneth short exact sequence
   `0 → K_*(A) ⊗ K_*(B) → K_*(A ⊗ B) → Tor_1^ℤ(K_*(A), K_*(B)) → 0`
   for all nuclear `A` and arbitrary separable `B`, where `Tor_1^ℤ` is realized as
   the kernel of `1_{K_*(A)} ⊗ v_*` for any geometric free resolution
   `0 → C_B → F_B → B → 0` of `B`.
-/

namespace OMA.S_mo_269088

universe u

/-- The degree-`i` component of the `ℤ/2`-graded tensor product of two `ℤ/2`-graded
abelian groups: `(G ⊗ H)_i = (G_0 ⊗_ℤ H_i) × (G_1 ⊗_ℤ H_{i+1})`. -/
abbrev GradedTensor
    (G H : ZMod 2 → Type u)
    [∀ i, AddCommGroup (G i)] [∀ i, AddCommGroup (H i)]
    (i : ZMod 2) : Type u :=
  TensorProduct ℤ (G 0) (H i) × TensorProduct ℤ (G 1) (H (i + 1))

/-- The `ℤ`-linear map induced on `GradedTensor` by a pair of `ℤ/2`-graded `ℤ`-linear maps. -/
noncomputable def gradedTensorMap
    {G' G'' H' H'' : ZMod 2 → Type u}
    [∀ i, AddCommGroup (G' i)] [∀ i, AddCommGroup (G'' i)]
    [∀ i, AddCommGroup (H' i)] [∀ i, AddCommGroup (H'' i)]
    (f : ∀ i, G' i →ₗ[ℤ] G'' i)
    (g : ∀ i, H' i →ₗ[ℤ] H'' i)
    (i : ZMod 2) :
    GradedTensor G' H' i →ₗ[ℤ] GradedTensor G'' H'' i :=
  LinearMap.prodMap
    (TensorProduct.map (f 0) (g i))
    (TensorProduct.map (f 1) (g (i + 1)))

/-- Axiomatic framework for `K`-theory and geometric resolutions on separable C*-algebras
(Schochet 1982, Sections 2–3), prior to Theorem 4.1 and Remark 4.9. -/
structure KunnethSystem where
  /-- Objects (separable C*-algebras). -/
  Alg : Type u
  /-- Morphisms (`*`-homomorphisms). -/
  Hom : Alg → Alg → Type u
  /-- Nuclearity predicate on separable C*-algebras. -/
  IsNuclear : Alg → Prop
  /-- Bootstrap generators (e.g. direct sums of `ℂ` and `C_0(ℝ)` stabilized). -/
  InBootstrap : Alg → Prop
  /-- Bootstrap algebras are nuclear. -/
  nuclear_of_bootstrap : ∀ {F : Alg}, InBootstrap F → IsNuclear F
  /-- Minimal C*-tensor product. -/
  tensor : Alg → Alg → Alg
  /-- Left tensoring of morphisms `1_A ⊗ g`. -/
  lTensor : (A : Alg) → {B' B'' : Alg} → Hom B' B'' → Hom (tensor A B') (tensor A B'')
  /-- Right tensoring of morphisms `f ⊗ 1_B`. -/
  rTensor : {A' A'' : Alg} → Hom A' A'' → (B : Alg) → Hom (tensor A' B) (tensor A'' B)
  /-- `ℤ/2`-graded `K`-theory groups `K_0(A), K_1(A)`. -/
  K : Alg → ZMod 2 → Type u
  /-- Each `K_i(A)` is an abelian group. -/
  kGroup : ∀ (A : Alg) (i : ZMod 2), AddCommGroup (K A i)
  /-- Induced `ℤ`-linear map on `K`-theory. -/
  KMap : {A B : Alg} → Hom A B → ∀ i : ZMod 2, K A i →ₗ[ℤ] K B i
  /-- External Künneth pairing `α(A, B) : (K_*(A) ⊗ K_*(B))_i → K_i(A ⊗ B)`. -/
  alpha : (A B : Alg) → ∀ i : ZMod 2, GradedTensor (K A) (K B) i →ₗ[ℤ] K (tensor A B) i
  /-- Naturality of `α` in the first variable. -/
  alpha_natural_left :
    ∀ {A' A'' : Alg} (f : Hom A' A'') (B : Alg) (i : ZMod 2),
      (KMap (rTensor f B) i).comp (alpha A' B i) =
        (alpha A'' B i).comp (gradedTensorMap (KMap f) (fun _ => LinearMap.id) i)
  /-- Naturality of `α` in the second variable. -/
  alpha_natural_right :
    ∀ (A : Alg) {B' B'' : Alg} (g : Hom B' B'') (i : ZMod 2),
      (KMap (lTensor A g) i).comp (alpha A B' i) =
        (alpha A B'' i).comp (gradedTensorMap (fun _ => LinearMap.id) (KMap g) i)
  /-- Short exact sequences `0 → C → F → A → 0` of separable C*-algebras. -/
  IsExactSeq : {C F A : Alg} → Hom C F → Hom F A → Prop
  /-- Tensoring a short exact sequence on the left with a nuclear algebra preserves exactness. -/
  exact_lTensor :
    ∀ {A C F B : Alg} {v : Hom C F} {μ : Hom F B},
      IsNuclear A → IsExactSeq v μ → IsExactSeq (lTensor A v) (lTensor A μ)
  /-- Tensoring a short exact sequence with nuclear quotient on the right preserves exactness. -/
  exact_rTensor :
    ∀ {C F A : Alg} (B : Alg) {v : Hom C F} {μ : Hom F A},
      IsNuclear A → IsExactSeq v μ → IsExactSeq (rTensor v B) (rTensor μ B)
  /-- Six-term exact sequence in `K`-theory for every short exact sequence. -/
  sixTermExact :
    ∀ {C F A : Alg} {v : Hom C F} {μ : Hom F A},
      IsExactSeq v μ →
        ∃ δ : ∀ i : ZMod 2, K A i →ₗ[ℤ] K C (i + 1),
          ∀ i : ZMod 2,
            Function.Exact (KMap v i) (KMap μ i) ∧
            Function.Exact (KMap μ i) (δ i) ∧
            Function.Exact (δ i) (KMap v (i + 1))
  /-- Base case (Schochet Section 2): `α(F, B)` is an isomorphism for bootstrap `F`. -/
  alpha_bijective_of_bootstrap :
    ∀ {F : Alg} (B : Alg), InBootstrap F → ∀ i : ZMod 2, Function.Bijective (alpha F B i)
  /-- Geometric free resolution (Schochet Theorem 3.3): every separable C*-algebra `X`
  admits a short exact sequence `0 → C → F → X → 0` with `F` in the bootstrap class,
  `K_*(F)` and `K_*(C)` free abelian groups, `μ_*` surjective, and `C` nuclear if `X` is. -/
  free_resolution :
    ∀ (X : Alg),
      ∃ (C F : Alg) (v : Hom C F) (μ : Hom F X),
        IsExactSeq v μ ∧
        InBootstrap F ∧
        (IsNuclear X → IsNuclear C) ∧
        (∀ i : ZMod 2, Module.Free ℤ (K F i)) ∧
        (∀ i : ZMod 2, Module.Free ℤ (K C i)) ∧
        (∀ i : ZMod 2, Function.Surjective (KMap μ i))
  /-- Realization of free `K`-theory by a bootstrap algebra (Schochet Proposition 3.1):
  if `K_*(X)` is free, there is a bootstrap algebra `F` and `g : F → X` inducing
  an isomorphism on `K_*`. -/
  bootstrap_iso_of_free :
    ∀ (X : Alg),
      (∀ i : ZMod 2, Module.Free ℤ (K X i)) →
        ∃ (F : Alg) (g : Hom F X),
          InBootstrap F ∧ ∀ i : ZMod 2, Function.Bijective (KMap g i)

/-- Condition (1) of Schochet Remark 4.9 / `mo-269088`: whenever `K_*(B)` is free and
`f : A' → A''` is a `K_*`-isomorphism between nuclear C*-algebras, `(f ⊗ 1_B)_*` is
an isomorphism on `K_*`. -/
def Hypothesis1 (S : KunnethSystem.{u}) : Prop :=
  letI := S.kGroup
  ∀ (A' A'' B : S.Alg) (f : S.Hom A' A''),
    S.IsNuclear A' →
    S.IsNuclear A'' →
    (∀ i : ZMod 2, Module.Free ℤ (S.K B i)) →
    (∀ i : ZMod 2, Function.Bijective (S.KMap f i)) →
    ∀ i : ZMod 2, Function.Bijective (S.KMap (S.rTensor f B) i)

/-- The Künneth isomorphism for all nuclear `A` and all `B` with torsion-free `K_*(B)`. -/
def KunnethTorsionFree (S : KunnethSystem.{u}) : Prop :=
  letI := S.kGroup
  ∀ (A B : S.Alg),
    S.IsNuclear A →
    (∀ i : ZMod 2, Module.IsTorsionFree ℤ (S.K B i)) →
    ∀ i : ZMod 2, Function.Bijective (S.alpha A B i)

/-- The full Künneth short exact sequence (Schochet Theorem 4.1) for all nuclear `A` and
arbitrary separable `B`: for every geometric free resolution `0 → C_B → F_B → B → 0`
of `B`, there is a short exact sequence
`0 → (K_*(A) ⊗ K_*(B))_i → K_i(A ⊗ B) → ker(1_{K_*(A)} ⊗ v_*)_{i+1} → 0`. -/
def KunnethExactSeq (S : KunnethSystem.{u}) : Prop :=
  letI := S.kGroup
  ∀ (A B C_B F_B : S.Alg) (v : S.Hom C_B F_B) (μ : S.Hom F_B B),
    S.IsNuclear A →
    S.IsExactSeq v μ →
    (∀ i : ZMod 2, Module.Free ℤ (S.K F_B i)) →
    (∀ i : ZMod 2, Module.Free ℤ (S.K C_B i)) →
    (∀ i : ZMod 2, Function.Surjective (S.KMap μ i)) →
    ∃ β : ∀ i : ZMod 2,
      S.K (S.tensor A B) i →ₗ[ℤ]
        LinearMap.ker (gradedTensorMap (G' := S.K A) (G'' := S.K A)
          (fun _ => LinearMap.id) (S.KMap v) (i + 1)),
      ∀ i : ZMod 2,
        Function.Injective (S.alpha A B i) ∧
        Function.Exact (S.alpha A B i) (β i) ∧
        Function.Surjective (β i)

/-- Main theorem (`mo-269088`, Schochet 1982 Remark 4.9 & Theorem 4.1):
In any `KunnethSystem`, condition `(1)` is equivalent to the Künneth isomorphism
`α(A, B)` for all nuclear `A` and all `B` with torsion-free `K_*(B)`, and implies
the full Künneth short exact sequence for all nuclear `A` and arbitrary separable `B`. -/
theorem main :
    ∀ (S : KunnethSystem.{u}),
      (Hypothesis1 S ↔ KunnethTorsionFree S) ∧
      (Hypothesis1 S → KunnethExactSeq S) := by
  sorry

end OMA.S_mo_269088
