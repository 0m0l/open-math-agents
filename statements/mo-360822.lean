import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Data.Finset.Basic

/-!
# Parametrization of Affine Lie Algebra Intertwiners of Induced Modules

Formalization of MathOverflow problem `mo-360822` (Etingof–Frenkel–Kirillov Jr.,
*Lectures on Representation Theory and Knizhnik–Zamolodchikov Equations*,
Theorem 3.1.1).

Given a `ℕ`-graded module `M = ⨁_{n : ℕ} M_n` with finite-dimensional graded
pieces `M_n` (modeling `V_{μ, k} = ⨁_{n ≥ 0} V_{μ, k}[n]` with `M_0 = L_μ`) and
an evaluation module `V` (modeling `V(z)`), we construct from first principles:
1. The restricted dual `RestrictedDual K M = ⨁_{n : ℕ} M_n*` and the completed
   tensor product `CompletedTensor K M V = ∏_{n : ℕ} (M_n ⊗_K V)`.
2. The canonical `K`-linear maps `tensorToHomDual : M_0 ⊗_K V → Hom_K(M_0*, V)`
   and `completedTensorToHom : CompletedTensor K M V → Hom_K(RestrictedDual K M, V)`.
3. The contragredient action of `GPos` (`𝔤 ⊗ t K[t]`) on `RestrictedDual K M` and
   the diagonal action of `GPos` on `CompletedTensor K M V`, together with the
   `𝔤`-actions on all spaces.

We prove:
1. `tensorToHomDual` is a `𝔤`-equivariant `K`-linear bijection `M_0 ⊗_K V ≅ Hom_K(M_0*, V)`.
2. `completedTensorToHom` is a `𝔤`-equivariant `K`-linear bijection
   `∏_n (M_n ⊗_K V) ≅ Hom_K(⨁_n M_n*, V)`.
3. Under `completedTensorToHom`, `GPos`-invariants in `CompletedTensor K M V`
   correspond precisely to `GPos`-intertwiners `RestrictedDual K M → V`.
4. When `RestrictedDual K M` is freely generated over `GPos` by `M_0*`, every
   `𝔤`-intertwiner `g : L → M_0 ⊗_K V` extends to a unique `𝔤`-intertwiner
   `Φ : L → CompletedTensor K M V` landing in the `GPos`-invariants whose degree-`0`
   component equals `g`.
-/

namespace OMA.S_mo_360822

universe u

/-- The restricted dual `⨁_{n : ℕ} M_n*` of a `ℕ`-graded `K`-vector space. -/
abbrev RestrictedDual (K : Type u) [Field K] (M : ℕ → Type u)
    [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)] : Type u :=
  Π₀ n : ℕ, Module.Dual K (M n)

/-- The completed tensor product `∏_{n : ℕ} (M_n ⊗_K V)` with respect to the `ℕ`-gradation. -/
abbrev CompletedTensor (K : Type u) [Field K] (M : ℕ → Type u)
    [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)]
    (V : Type u) [AddCommGroup V] [Module K V] : Type u :=
  ∀ n : ℕ, TensorProduct K (M n) V

/-- Canonical `K`-linear map `W ⊗_K V → Hom_K(W*, V)`, sending `w ⊗ v ↦ (φ ↦ φ(w) • v)`. -/
noncomputable def tensorToHomDual (K : Type u) [Field K]
    (W V : Type u) [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V] :
    TensorProduct K W V →ₗ[K] (Module.Dual K W →ₗ[K] V) :=
  (dualTensorHom K (Module.Dual K W) V).comp
    (TensorProduct.map (Module.Dual.eval K W) LinearMap.id)

/-- Canonical `K`-linear map `∏_n (M_n ⊗_K V) → Hom_K(⨁_n M_n*, V)`. -/
noncomputable def completedTensorToHom (K : Type u) [Field K]
    (M : ℕ → Type u) [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)]
    (V : Type u) [AddCommGroup V] [Module K V] :
    CompletedTensor K M V →ₗ[K] (RestrictedDual K M →ₗ[K] V) :=
  (DFinsupp.lsum K (M := fun n => Module.Dual K (M n)) (N := V)).toLinearMap.comp
    (LinearMap.pi fun n => (tensorToHomDual K (M n) V).comp (LinearMap.proj n))

/-- Contragredient action of a degree-bounded operator on `RestrictedDual K M`:
for `φ ∈ M_m*`, `(a • φ)_n = -(φ ∘ actPos a n m)` summed over `n ≤ m + d`. -/
noncomputable def contragredientPosAction (K : Type u) [Field K]
    (M : ℕ → Type u) [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)]
    (actPos : ∀ n m : ℕ, M n →ₗ[K] M m) (d : ℕ) :
    RestrictedDual K M →ₗ[K] RestrictedDual K M :=
  DFinsupp.lsum K (M := fun m => Module.Dual K (M m)) (N := RestrictedDual K M) fun m =>
    ∑ n ∈ Finset.range (m + d + 1),
      (DFinsupp.lsingle n).comp
        (-(LinearMap.lcomp K K (actPos n m)))

/-- Diagonal action of a degree-bounded operator on `CompletedTensor K M V`:
the degree-`m` component of `a • F` is
`(∑_{n ≤ m + d} (actPos n m ⊗ id_V)(F_n)) + (id_{M_m} ⊗ actV)(F_m)`. -/
noncomputable def diagonalPosAction (K : Type u) [Field K]
    (M : ℕ → Type u) [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)]
    (V : Type u) [AddCommGroup V] [Module K V]
    (actPos : ∀ n m : ℕ, M n →ₗ[K] M m) (d : ℕ) (actV : V →ₗ[K] V) :
    CompletedTensor K M V →ₗ[K] CompletedTensor K M V :=
  LinearMap.pi fun m =>
    (∑ n ∈ Finset.range (m + d + 1),
      (TensorProduct.map (actPos n m) LinearMap.id).comp (LinearMap.proj n)) +
    (TensorProduct.map LinearMap.id actV).comp (LinearMap.proj m)

/-- Diagonal action of a degree-preserving operator `x` on `W ⊗_K V`. -/
noncomputable def diagonalTensorAction (K : Type u) [Field K]
    {W V : Type u} [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
    (actW : W →ₗ[K] W) (actV : V →ₗ[K] V) :
    TensorProduct K W V →ₗ[K] TensorProduct K W V :=
  TensorProduct.map actW LinearMap.id + TensorProduct.map LinearMap.id actV

/-- Contragredient action `(x • φ)(w) = -φ(x • w)` on `Module.Dual K W`. -/
def dualAction (K : Type u) [Field K]
    {W : Type u} [AddCommGroup W] [Module K W]
    (actW : W →ₗ[K] W) :
    Module.Dual K W →ₗ[K] Module.Dual K W :=
  -(LinearMap.lcomp K K actW)

/-- Standard Hom action `(x • f)(ψ) = x • f(ψ) - f(x • ψ)` on `U →ₗ[K] V`. -/
def homAction (K : Type u) [Field K]
    {U V : Type u} [AddCommMonoid U] [Module K U] [AddCommGroup V] [Module K V]
    (actU : U →ₗ[K] U) (actV : V →ₗ[K] V) :
    (U →ₗ[K] V) →ₗ[K] (U →ₗ[K] V) :=
  LinearMap.llcomp K U V V actV - LinearMap.lcomp K V actU

/-- Degreewise contragredient action on `RestrictedDual K M`. -/
noncomputable def restrictedDualAction (K : Type u) [Field K]
    (M : ℕ → Type u) [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)]
    (actM : ∀ n : ℕ, M n →ₗ[K] M n) :
    RestrictedDual K M →ₗ[K] RestrictedDual K M :=
  DFinsupp.lsum K (M := fun n => Module.Dual K (M n)) (N := RestrictedDual K M) fun n =>
    (DFinsupp.lsingle n).comp (dualAction K (actM n))

/-- Degreewise diagonal action on `CompletedTensor K M V`. -/
noncomputable def completedTensorAction (K : Type u) [Field K]
    (M : ℕ → Type u) [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)]
    (V : Type u) [AddCommGroup V] [Module K V]
    (actM : ∀ n : ℕ, M n →ₗ[K] M n) (actV : V →ₗ[K] V) :
    CompletedTensor K M V →ₗ[K] CompletedTensor K M V :=
  LinearMap.pi fun n =>
    (diagonalTensorAction K (actM n) actV).comp (LinearMap.proj n)

/-- Representation-theoretic data for EFK Theorem 3.1.1 (`mo-360822`):
`𝔤` (finite-dimensional Lie algebra), `GPos` (`𝔤 ⊗ t K[t]`), `L` (`L_λ`),
`M` (`V_{μ, k} = ⨁_n M_n` with finite-dimensional graded pieces and `M_0 = L_μ`),
and `V` (`V(z)`). -/
structure AffineIntertwinerData (K : Type u) [Field K] where
  /-- Elements of the finite-dimensional Lie algebra `𝔤`. -/
  G : Type u
  /-- Elements of the positive loop subalgebra `GPos = 𝔤 ⊗ t K[t]`. -/
  GPos : Type u
  /-- Adjoint action `[x, a] ∈ GPos` of `x ∈ 𝔤` on `a ∈ GPos`. -/
  adPos : G → GPos → GPos
  /-- Highest-weight `𝔤`-module `L_λ`. -/
  L : Type u
  /-- Abelian group structure on `L_λ`. -/
  addL : AddCommGroup L
  /-- `K`-vector space structure on `L_λ`. -/
  modL : Module K L
  /-- Action of `𝔤` on `L_λ`. -/
  actL : G → L →ₗ[K] L
  /-- Graded pieces `V_{μ, k}[n]` (with `M 0 = L_μ`). -/
  M : ℕ → Type u
  /-- Abelian group structure on each graded piece `M n`. -/
  addM : ∀ n, AddCommGroup (M n)
  /-- `K`-vector space structure on each graded piece `M n`. -/
  modM : ∀ n, Module K (M n)
  /-- Finite-dimensionality of each graded piece `M n`. -/
  finM : ∀ n, Module.Finite K (M n)
  /-- Degree-`0` action of `𝔤` on each graded piece `M n`. -/
  actG_M : G → ∀ n : ℕ, M n →ₗ[K] M n
  /-- Degree-lowering action of `GPos` on `M`. -/
  actPos_M : GPos → ∀ n m : ℕ, M n →ₗ[K] M m
  /-- Degree-shift bound for each `a ∈ GPos`. -/
  degBound : GPos → ℕ
  /-- `actPos_M a n m = 0` whenever `n > m + degBound a`. -/
  actPos_M_eq_zero : ∀ (a : GPos) (n m : ℕ), m + degBound a < n → actPos_M a n m = 0
  /-- Evaluation module `V(z)`. -/
  V : Type u
  /-- Abelian group structure on `V`. -/
  addV : AddCommGroup V
  /-- `K`-vector space structure on `V`. -/
  modV : Module K V
  /-- Action of `𝔤` on `V(z)`. -/
  actG_V : G → V →ₗ[K] V
  /-- Action of `GPos` on `V(z)`. -/
  actPos_V : GPos → V →ₗ[K] V
  /-- Compatibility of `[x, a]` on `M`: `x • (a • w) - a • (x • w) = [x, a] • w`. -/
  comm_M : ∀ (x : G) (a : GPos) (n m : ℕ) (w : M n),
    actG_M x m (actPos_M a n m w) - actPos_M a n m (actG_M x n w) =
      actPos_M (adPos x a) n m w
  /-- Compatibility of `[x, a]` on `V(z)`: `x • (a • v) - a • (x • v) = [x, a] • v`. -/
  comm_V : ∀ (x : G) (a : GPos) (v : V),
    actG_V x (actPos_V a v) - actPos_V a (actG_V x v) = actPos_V (adPos x a) v
  /-- Free generation of `V_{μ, k}*` over `GPos` by `L_μ* = M_0*`:
  restriction to degree `0` is a bijection from `GPos`-intertwiners
  `RestrictedDual K M → V(z)` to `K`-linear maps `M_0* → V`. -/
  freeGen_restrictedDual :
    letI := addM
    letI := modM
    letI := addV
    letI := modV
    Function.Bijective
      (fun (f : { f : RestrictedDual K M →ₗ[K] V //
          ∀ (a : GPos) (ψ : RestrictedDual K M),
            f (contragredientPosAction K M (actPos_M a) (degBound a) ψ) =
              actPos_V a (f ψ) }) =>
        f.1.comp (DFinsupp.lsingle (0 : ℕ)))

/-- Main theorem (`mo-360822`, Etingof–Frenkel–Kirillov Jr., Theorem 3.1.1):
In any `AffineIntertwinerData K`:
1. `tensorToHomDual : M_0 ⊗_K V → Hom_K(M_0*, V)` is a `𝔤`-equivariant bijection.
2. `completedTensorToHom : CompletedTensor K M V → Hom_K(RestrictedDual K M, V)`
   is a `𝔤`-equivariant bijection.
3. Under `completedTensorToHom`, `GPos`-invariants in `CompletedTensor K M V`
   correspond exactly to `GPos`-intertwiners `RestrictedDual K M → V`.
4. Every `𝔤`-intertwiner `g : L → M_0 ⊗_K V` extends to a unique `𝔤`-intertwiner
   `Φ : L → CompletedTensor K M V` whose image lies in the `GPos`-invariants and
   whose degree-`0` component equals `g`. -/
theorem main :
    ∀ (K : Type u) [Field K] (D : AffineIntertwinerData K),
      letI := D.addL
      letI := D.modL
      letI := D.addM
      letI := D.modM
      letI := D.addV
      letI := D.modV
      -- (1) M_0 ⊗ V ≅ Hom_K(M_0*, V) as 𝔤-modules
      (Function.Bijective (tensorToHomDual K (D.M 0) D.V) ∧
        ∀ (x : D.G) (t : TensorProduct K (D.M 0) D.V),
          tensorToHomDual K (D.M 0) D.V (diagonalTensorAction K (D.actG_M x 0) (D.actG_V x) t) =
            homAction K (dualAction K (D.actG_M x 0)) (D.actG_V x)
              (tensorToHomDual K (D.M 0) D.V t)) ∧
      -- (2) CompletedTensor K M V ≅ Hom_K(RestrictedDual K M, V) as 𝔤-modules
      (Function.Bijective (completedTensorToHom K D.M D.V) ∧
        ∀ (x : D.G) (F : CompletedTensor K D.M D.V),
          completedTensorToHom K D.M D.V
              (completedTensorAction K D.M D.V (D.actG_M x) (D.actG_V x) F) =
            homAction K (restrictedDualAction K D.M (D.actG_M x)) (D.actG_V x)
              (completedTensorToHom K D.M D.V F)) ∧
      -- (3) GPos-invariants in CompletedTensor ↔ GPos-intertwiners on RestrictedDual
      (∀ (F : CompletedTensor K D.M D.V),
        (∀ a : D.GPos,
          diagonalPosAction K D.M D.V (D.actPos_M a) (D.degBound a) (D.actPos_V a) F = 0) ↔
        (∀ (a : D.GPos) (ψ : RestrictedDual K D.M),
          completedTensorToHom K D.M D.V F
            (contragredientPosAction K D.M (D.actPos_M a) (D.degBound a) ψ) =
          D.actPos_V a (completedTensorToHom K D.M D.V F ψ))) ∧
      -- (4) EFK Theorem 3.1.1: unique parametrization of intertwiners by degree-0 component g
      (∀ (g : D.L →ₗ[K] TensorProduct K (D.M 0) D.V),
        (∀ (x : D.G) (w : D.L),
          g (D.actL x w) = diagonalTensorAction K (D.actG_M x 0) (D.actG_V x) (g w)) →
        ∃! (Φ : D.L →ₗ[K] CompletedTensor K D.M D.V),
          (∀ (x : D.G) (w : D.L),
            Φ (D.actL x w) = completedTensorAction K D.M D.V (D.actG_M x) (D.actG_V x) (Φ w)) ∧
          (∀ (a : D.GPos) (w : D.L),
            diagonalPosAction K D.M D.V (D.actPos_M a) (D.degBound a) (D.actPos_V a) (Φ w) = 0) ∧
          (∀ w : D.L, Φ w 0 = g w)) := by
  sorry

end OMA.S_mo_360822
