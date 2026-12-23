import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Module.Defs

/-!
# Dual Honda Systems (`mo-93177`)

Given a commutative ring `W` with a fixed element `p : W` and a ring automorphism
`σ : W -> W` fixing `p` (modeling the ring of Witt vectors `W(k)` with Frobenius `σ`),
a Dieudonné module `(M, F, V)` over `(W, p, σ)` is a `W`-module equipped with a
`σ`-semilinear map `F : M -> M` and a `σ⁻¹`-semilinear map `V : M -> M` satisfying
`F ∘ V = p • id` and `V ∘ F = p • id`. A Honda system `(M, L)` consists of a
`p`-torsion-free Dieudonné module `M` and a `W`-submodule `L ⊆ M` such that the natural map
`L -> M / FM` induces an isomorphism `L / pL ≅ M / FM`, i.e., `M = L + FM` and
`L ∩ FM = pL`.

The dual Honda system `(M^∨, L^⊥)` is formed by the `W`-linear dual `M^∨ = Hom_W(M, W)`
with dual Dieudonné operators `(F^∨ φ)(x) = σ(φ(V x))` and `(V^∨ φ)(x) = σ⁻¹(φ(F x))`,
together with the annihilator `L^⊥ = {φ ∈ M^∨ | φ|_L = 0}`.

This file formalizes:
1. The dual Dieudonné module structure `(F^∨, V^∨)` on `M^∨`.
2. Injectivity of `F` and `V`, and `p`-saturation `V(L) ∩ pM = p V(L)`.
3. The dual Honda intersection identity `L^⊥ ∩ F^∨(M^∨) = p L^⊥`.
4. The dual Honda generation identity `M^∨ = L^⊥ + F^∨(M^∨)` whenever `V(L)` is a
   `W`-direct summand of `M` (automatic over `W(k)` by `p`-saturation).
5. Contravariant functoriality `f ↦ f^∨` on morphisms of Honda systems.
6. Compatibility of the canonical bidual evaluation `M -> M^{∨∨}` with `F`, `V`, and `L^⊥⊥`.
-/

namespace OMA.S_mo_93177

/-- A ring automorphism `(σ, σInv)` of `W` fixing `p`. -/
def IsFrobeniusAuto {W : Type} [CommRing W] (p : W) (σ σInv : W → W) : Prop :=
  (∀ a b : W, σ (a + b) = σ a + σ b) ∧
  (∀ a b : W, σ (a * b) = σ a * σ b) ∧
  (∀ a b : W, σInv (a + b) = σInv a + σInv b) ∧
  (∀ a b : W, σInv (a * b) = σInv a * σInv b) ∧
  (∀ a : W, σ (σInv a) = a) ∧
  (∀ a : W, σInv (σ a) = a) ∧
  σ p = p

/-- A `W`-submodule of a `W`-module `M`. -/
def IsWSubmodule (W : Type) {M : Type} [CommRing W] [AddCommGroup M] [Module W M]
    (L : M → Prop) : Prop :=
  L 0 ∧
  (∀ x y : M, L x → L y → L (x + y)) ∧
  (∀ a : W, ∀ x : M, L x → L (a • x))

/-- A `W`-linear map between `W`-modules. -/
def IsWLinear (W : Type) {M N : Type} [CommRing W] [AddCommGroup M] [AddCommGroup N]
    [Module W M] [Module W N] (f : M → N) : Prop :=
  (∀ x y : M, f (x + y) = f x + f y) ∧
  (∀ a : W, ∀ x : M, f (a • x) = a • f x)

/-- A `p`-torsion-free Dieudonné module `(M, F, V)` over `(W, p, σ, σInv)`. -/
def IsDieudonneModule {W M : Type} [CommRing W] [AddCommGroup M] [Module W M]
    (p : W) (σ σInv : W → W) (F V : M → M) : Prop :=
  (∀ x y : M, F (x + y) = F x + F y) ∧
  (∀ a : W, ∀ x : M, F (a • x) = σ a • F x) ∧
  (∀ x y : M, V (x + y) = V x + V y) ∧
  (∀ a : W, ∀ x : M, V (a • x) = σInv a • V x) ∧
  (∀ x : M, F (V x) = p • x) ∧
  (∀ x : M, V (F x) = p • x) ∧
  (∀ x : M, p • x = 0 → x = 0)

/-- A Honda system `(M, L)`: a `p`-torsion-free Dieudonné module with a `W`-submodule `L`
satisfying `M = L + FM` and `L ∩ FM = pL` (i.e. `L / pL ≅ M / FM`). -/
def IsHondaSystem {W M : Type} [CommRing W] [AddCommGroup M] [Module W M]
    (p : W) (σ σInv : W → W) (F V : M → M) (L : M → Prop) : Prop :=
  IsDieudonneModule p σ σInv F V ∧
  IsWSubmodule W L ∧
  (∀ x : M, ∃ l y : M, L l ∧ x = l + F y) ∧
  (∀ l y : M, L l → l = F y → ∃ l' : M, L l' ∧ l = p • l')

/-- A morphism of Honda systems `(M₁, L₁) -> (M₂, L₂)`. -/
def IsHondaHom (W : Type) {M₁ M₂ : Type} [CommRing W] [AddCommGroup M₁] [AddCommGroup M₂]
    [Module W M₁] [Module W M₂]
    (F₁ V₁ : M₁ → M₁) (L₁ : M₁ → Prop)
    (F₂ V₂ : M₂ → M₂) (L₂ : M₂ → Prop)
    (f : M₁ → M₂) : Prop :=
  IsWLinear W f ∧
  (∀ x : M₁, f (F₁ x) = F₂ (f x)) ∧
  (∀ x : M₁, f (V₁ x) = V₂ (f x)) ∧
  (∀ l : M₁, L₁ l → L₂ (f l))

/-- Dual Frobenius operator `(F^∨ φ)(x) = σ(φ(V x))` on `M^∨ = Hom_W(M, W)`. -/
def dualF {W M : Type} (σ : W → W) (V : M → M) (φ : M → W) : M → W :=
  fun x => σ (φ (V x))

/-- Dual Verschiebung operator `(V^∨ φ)(x) = σ⁻¹(φ(F x))` on `M^∨ = Hom_W(M, W)`. -/
def dualV {W M : Type} (σInv : W → W) (F : M → M) (φ : M → W) : M → W :=
  fun x => σInv (φ (F x))

/-- Annihilator `L^⊥ = {φ ∈ M^∨ | φ|_L = 0}` defining the dual Honda submodule. -/
def dualSubmodule (W : Type) {M : Type} [CommRing W] [AddCommGroup M] [Module W M]
    (L : M → Prop) (φ : M → W) : Prop :=
  IsWLinear W φ ∧ ∀ l : M, L l → φ l = 0

/-- Transpose `f^∨ : M₂^∨ -> M₁^∨` of a morphism `f : M₁ -> M₂`. -/
def dualMap {W M₁ M₂ : Type} (f : M₁ → M₂) (φ : M₂ → W) : M₁ → W :=
  fun x => φ (f x)

/-- Canonical bidual evaluation `M -> M^{∨∨}`. -/
def evalMap {W M : Type} (x : M) : (M → W) → W :=
  fun φ => φ x

/-- Main theorem: the annihilator pair `(M^∨, L^⊥)` with `(F^∨, V^∨)` is the dual Honda
system, functorially contravariant in `(M, L)` and compatible with bidual evaluation. -/
theorem main :
    ∀ {W M : Type} [CommRing W] [AddCommGroup M] [Module W M]
      (p : W) (σ σInv : W → W) (F V : M → M) (L : M → Prop),
    IsFrobeniusAuto p σ σInv →
    IsHondaSystem p σ σInv F V L →
    -- (1) Dual Dieudonné module structure on M^∨
    ((∀ φ : M → W, IsWLinear W φ →
        IsWLinear W (dualF σ V φ) ∧
        IsWLinear W (dualV σInv F φ) ∧
        (∀ a : W, ∀ x : M, dualF σ V (fun y => a * φ y) x = σ a * dualF σ V φ x) ∧
        (∀ a : W, ∀ x : M, dualV σInv F (fun y => a * φ y) x = σInv a * dualV σInv F φ x) ∧
        (∀ x : M, dualF σ V (dualV σInv F φ) x = p * φ x) ∧
        (∀ x : M, dualV σInv F (dualF σ V φ) x = p * φ x)) ∧
     (∀ φ ψ : M → W, ∀ x : M,
        dualF σ V (fun y => φ y + ψ y) x = dualF σ V φ x + dualF σ V ψ x ∧
        dualV σInv F (fun y => φ y + ψ y) x = dualV σInv F φ x + dualV σInv F ψ x)) ∧
    -- (2) Injectivity of F and V, and p-saturation V(L) ∩ pM = p V(L)
    ((∀ x y : M, F x = F y → x = y) ∧
     (∀ x y : M, V x = V y → x = y) ∧
     (∀ l m : M, L l → V l = p • m → ∃ l' : M, L l' ∧ V l = p • V l')) ∧
    -- (3) Dual Honda intersection identity L^⊥ ∩ F^∨(M^∨) = p L^⊥
    ((∀ φ : M → W, dualSubmodule W L φ →
        ∃ ψ : M → W, IsWLinear W ψ ∧ ∀ x : M, p * φ x = dualF σ V ψ x) ∧
     (∀ ψ φ : M → W, dualSubmodule W L ψ → IsWLinear W φ →
        (∀ x : M, ψ x = dualF σ V φ x) →
        ∃ η : M → W, dualSubmodule W L η ∧ ∀ x : M, ψ x = p * η x)) ∧
    -- (4) Dual Honda generation M^∨ = L^⊥ + F^∨(M^∨) when V(L) is a W-direct summand
    (∀ π : M → M, IsWLinear W π →
      (∀ x : M, ∃ l : M, L l ∧ π x = V l) →
      (∀ l : M, L l → π (V l) = V l) →
      ∀ χ : M → W, IsWLinear W χ →
        ∃ α φ : M → W, dualSubmodule W L α ∧ IsWLinear W φ ∧
          ∀ x : M, χ x = α x + dualF σ V φ x) ∧
    -- (5) Contravariant functoriality on morphisms of Honda systems
    (∀ {M₂ : Type} [AddCommGroup M₂] [Module W M₂]
        (F₂ V₂ : M₂ → M₂) (L₂ : M₂ → Prop) (f : M → M₂),
      IsHondaHom W F V L F₂ V₂ L₂ f →
      (∀ φ : M₂ → W, IsWLinear W φ →
        IsWLinear W (dualMap f φ) ∧
        (∀ x : M, dualMap f (dualF σ V₂ φ) x = dualF σ V (dualMap f φ) x) ∧
        (∀ x : M, dualMap f (dualV σInv F₂ φ) x = dualV σInv F (dualMap f φ) x)) ∧
      (∀ φ : M₂ → W, dualSubmodule W L₂ φ → dualSubmodule W L (dualMap f φ))) ∧
    -- (6) Compatibility of canonical bidual evaluation with F, V, and L^{⊥⊥}
    ((∀ x : M, ∀ φ : M → W,
        evalMap (F x) φ = dualF σ (dualV σInv F) (evalMap x) φ ∧
        evalMap (V x) φ = dualV σInv (dualF σ V) (evalMap x) φ) ∧
     (∀ l : M, L l → ∀ φ : M → W, dualSubmodule W L φ → evalMap l φ = 0)) := by
  sorry

end OMA.S_mo_93177
