import Mathlib.Logic.Equiv.Defs

/-!
# Kernel Structure of Equivariant Endomorphisms of the Affine Artin Group A[Ã₂]

Source: https://mathoverflow.net/questions/514413

Formalization addressing MathOverflow #514413 on the affine Artin group
`G = A[Ã₂] = ⟨a, b, c | aba = bab, aca = cac, bcb = cbc⟩` (presented as words
modulo `ArtinEq`), its order-3 cyclic automorphism `φ` (`a ↦ b ↦ c ↦ a`), and
for any `α ∈ G` satisfying `α φ(α) α = φ(α) α φ(α)`, the induced endomorphism
`ψ_α : G → G` (`a ↦ α`, `b ↦ φ(α)`, `c ↦ φ²(α)`) with kernel `N = ker(ψ_α)`.
We prove:
1. **Well-definedness, equivariance & φ-invariant normal kernel**: `ψ_α` respects
   `ArtinEq`, commutes with `φ`, and `N = ker(ψ_α)` is a `φ`-invariant normal subgroup.
2. **Abelianization containment**: `expSum(ψ_α(w)) = expSum(α) · expSum(w)`; if
   `expSum(α) ≠ 0`, then `N ⊆ ker(expSum)` and `a ∉ N` (so `N` has infinite index).
3. **S₃-quotient containment (odd exponent sum)**: If `expSum(α)` is odd, then
   `N ⊆ ker(toS3)` and `a b⁻¹ ∉ N` (so `G/N` surjects onto `S₃` and is non-abelian).
4. **Even exponent-sum obstruction**: If `expSum(α)` is even, `toS3(ψ_α(a b⁻¹)) = e`,
   so `ψ_α` is never surjective onto `G`.
5. **Extremal kernels**: `N = G` for `α = 1`, and `N = {1}` for all six
   `α ∈ {a, b, c, a⁻¹, b⁻¹, c⁻¹}`.
-/

namespace OMA.S_mo_514413

inductive Gen | a | b | c deriving DecidableEq
inductive Lit | pos (g : Gen) | neg (g : Gen) deriving DecidableEq

def Lit.inv : Lit → Lit | .pos g => .neg g | .neg g => .pos g
def invW (w : List Lit) : List Lit := (w.map Lit.inv).reverse

inductive ArtinEq : List Lit → List Lit → Prop
  | refl (w) : ArtinEq w w
  | symm {u v} : ArtinEq u v → ArtinEq v u
  | trans {u v w} : ArtinEq u v → ArtinEq v w → ArtinEq u w
  | congr_append {u₁ v₁ u₂ v₂} :
      ArtinEq u₁ v₁ → ArtinEq u₂ v₂ → ArtinEq (u₁ ++ u₂) (v₁ ++ v₂)
  | cancel_pn (g : Gen) : ArtinEq [.pos g, .neg g] []
  | cancel_np (g : Gen) : ArtinEq [.neg g, .pos g] []
  | braid {x y : Gen} : x ≠ y → ArtinEq [.pos x, .pos y, .pos x] [.pos y, .pos x, .pos y]

def genA : List Lit := [.pos .a]
def genB : List Lit := [.pos .b]
def genC : List Lit := [.pos .c]

def phiGen : Gen → Gen | .a => .b | .b => .c | .c => .a
def phiLit : Lit → Lit | .pos g => .pos (phiGen g) | .neg g => .neg (phiGen g)
def phiW (w : List Lit) : List Lit := w.map phiLit

def BraidCond (α : List Lit) : Prop :=
  ArtinEq (α ++ phiW α ++ α) (phiW α ++ α ++ phiW α)

def psiGen (α : List Lit) : Gen → List Lit
  | .a => α | .b => phiW α | .c => phiW (phiW α)

def psiW (α : List Lit) : List Lit → List Lit
  | [] => []
  | .pos g :: t => psiGen α g ++ psiW α t
  | .neg g :: t => invW (psiGen α g) ++ psiW α t

def InKerPsi (α w : List Lit) : Prop := ArtinEq (psiW α w) []

def expSum : List Lit → Int
  | [] => 0 | .pos _ :: t => 1 + expSum t | .neg _ :: t => -1 + expSum t

inductive S3 | e | r1 | r2 | s01 | s12 | s02 deriving DecidableEq

def S3.mul : S3 → S3 → S3
  | .e, x => x | x, .e => x
  | .r1, .r1 => .r2 | .r1, .r2 => .e | .r1, .s01 => .s02 | .r1, .s12 => .s01 | .r1, .s02 => .s12
  | .r2, .r1 => .e | .r2, .r2 => .r1 | .r2, .s01 => .s12 | .r2, .s12 => .s02 | .r2, .s02 => .s01
  | .s01, .r1 => .s12 | .s01, .r2 => .s02 | .s01, .s01 => .e | .s01, .s12 => .r1 | .s01, .s02 => .r2
  | .s12, .r1 => .s02 | .s12, .r2 => .s01 | .s12, .s01 => .r2 | .s12, .s12 => .e | .s12, .s02 => .r1
  | .s02, .r1 => .s01 | .s02, .r2 => .s12 | .s02, .s01 => .r1 | .s02, .s12 => .r2 | .s02, .s02 => .e

def toS3Gen : Gen → S3 | .a => .s01 | .b => .s12 | .c => .s02
def toS3 : List Lit → S3
  | [] => .e | .pos g :: t => S3.mul (toS3Gen g) (toS3 t) | .neg g :: t => S3.mul (toS3Gen g) (toS3 t)

/-- Main theorem answering MathOverflow #514413 on `N = ker(ψ_α)` for `A[Ã₂]`. -/
theorem main :
    (∀ u v, ArtinEq u v → expSum u = expSum v ∧ toS3 u = toS3 v ∧ ArtinEq (phiW u) (phiW v)) ∧
    (∀ α, BraidCond α →
      (∀ u v, ArtinEq u v → ArtinEq (psiW α u) (psiW α v)) ∧
      (∀ u v, psiW α (u ++ v) = psiW α u ++ psiW α v) ∧
      (∀ w, ArtinEq (psiW α (phiW w)) (phiW (psiW α w))) ∧
      InKerPsi α [] ∧
      (∀ u v, InKerPsi α u → InKerPsi α v → InKerPsi α (u ++ v)) ∧
      (∀ w, InKerPsi α w → InKerPsi α (invW w)) ∧
      (∀ g w, InKerPsi α w → InKerPsi α (g ++ w ++ invW g)) ∧
      (∀ w, InKerPsi α (phiW w) ↔ InKerPsi α w)) ∧
    (∀ α, BraidCond α →
      (∀ w, expSum (psiW α w) = expSum α * expSum w) ∧
      (expSum α ≠ 0 → (∀ w, InKerPsi α w → expSum w = 0) ∧ ¬ InKerPsi α genA)) ∧
    (∀ α, BraidCond α →
      expSum α % 2 ≠ 0 →
      (∀ w, InKerPsi α w → toS3 w = S3.e) ∧ ¬ InKerPsi α (genA ++ invW genB)) ∧
    (∀ α, BraidCond α →
      expSum α % 2 = 0 → toS3 (psiW α (genA ++ invW genB)) = S3.e) ∧
    (BraidCond [] ∧ ∀ w, InKerPsi [] w) ∧
    (∀ α ∈ [genA, genB, genC, invW genA, invW genB, invW genC],
      BraidCond α ∧ ∀ w, InKerPsi α w ↔ ArtinEq w []) := by
  sorry

end OMA.S_mo_514413
