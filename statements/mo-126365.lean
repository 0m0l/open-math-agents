import Mathlib.Logic.Basic

/-!
# Problem mo-126365: Two ways of getting a cohomology class from an extension of a discrete group by `ℂ*`

Given a central extension `1 → C → Ḡ → G → 1` of a discrete group `G` by `C ⊆ ℂ*`
(modeled via the `m`-torsion exponential exact sequence
`0 → ℤ →[·m] ℤ →[mod m] ℤ/mℤ → 0`, where `ℤ/mℤ ≅ μ_m ⊂ ℂ*`), there are two ways
to construct a cohomology class in `H³(G, ℤ)`:

1. **Way 1 (Bockstein connecting homomorphism `β : H²(G, ℤ/mℤ) → H³(G, ℤ)`)**:
   Lift the normalized 2-cocycle `c : G × G → ℤ/mℤ` to `ℤ` and take
   `β(c) = (δ²_G c) / m ∈ Z³(G, ℤ)`. We prove `δ³_G(β(c)) = 0`, independence of
   the lift up to a 3-coboundary, and invariance under 2-coboundaries.
2. **Way 2 (Leray-Serre / Lyndon-Hochschild-Serre transgression `d₃(ι₂)`)**:
   On the explicit central extension group `Ḡ = G ×_c (ℤ/mℤ)` with multiplication
   `(g₁, z₁) · (g₂, z₂) = (g₁ g₂, (z₁ + z₂ + c(g₁, g₂)) mod m)`, we prove
   associativity and two-sided identity `(1, 0)`, and construct the explicit
   transgression 2-cochain `τ : Ḡ × Ḡ → ℤ` whose:
   - restriction to the fiber `ℤ/mℤ = {(1, z)}` equals the canonical
     fundamental 2-cocycle `κ_m(z₁, z₂) = (z₁ + z₂ - (z₁ + z₂) mod m) / m`
     representing `ι₂ ∈ H²(B(ℤ/mℤ), ℤ)`, and
   - coboundary on `Ḡ³` equals the exact pullback of Way 1:
     `(δ²_{Ḡ} τ)((g₁, z₁), (g₂, z₂), (g₃, z₃)) = β(c)(g₁, g₂, g₃)`.
   Thus the two constructions coincide in `H³(G, ℤ)` (on the nose, up to sign).
3. **Non-trivial concrete witness (`G = ℤ/2 × ℤ/2`, `m = 2`, `D₈` extension)**:
   For the `D₈` central extension of `ℤ/2 × ℤ/2` by `μ₂ ⊂ ℂ*`, the coinciding
   class `d₃(ι₂) = β(c) ∈ H³(ℤ/2 × ℤ/2, ℤ)` is non-trivial: it is not a
   3-coboundary `δ² η` for any 2-cochain `η : G × G → ℤ`.
-/

namespace OMA.S_mo_126365

/-- Group 1-coboundary `(δ¹ f)(g₁, g₂) = f(g₂) - f(g₁ g₂) + f(g₁)`. -/
def cobound1 {G : Type} (mul : G → G → G) (f : G → Int) (g₁ g₂ : G) : Int :=
  f g₂ - f (mul g₁ g₂) + f g₁

/-- Group 2-coboundary `(δ² c)(g₁, g₂, g₃) = c(g₂, g₃) - c(g₁ g₂, g₃) + c(g₁, g₂ g₃) - c(g₁, g₂)`. -/
def cobound2 {G : Type} (mul : G → G → G) (c : G → G → Int) (g₁ g₂ g₃ : G) : Int :=
  c g₂ g₃ - c (mul g₁ g₂) g₃ + c g₁ (mul g₂ g₃) - c g₁ g₂

/-- Group 3-coboundary `(δ³ ω)(g₁, g₂, g₃, g₄)`. -/
def cobound3 {G : Type} (mul : G → G → G) (ω : G → G → G → Int) (g₁ g₂ g₃ g₄ : G) : Int :=
  ω g₂ g₃ g₄ - ω (mul g₁ g₂) g₃ g₄ + ω g₁ (mul g₂ g₃) g₄ - ω g₁ g₂ (mul g₃ g₄) + ω g₁ g₂ g₃

/-- Way 1: Bockstein connecting homomorphism `β(c) = (δ²_G c) / m` in `Z³(G, ℤ)`. -/
def bockstein {G : Type} (mul : G → G → G) (m : Int) (c : G → G → Int) (g₁ g₂ g₃ : G) : Int :=
  cobound2 mul c g₁ g₂ g₃ / m

/-- Multiplication on the central extension `Ḡ = G ×_c (ℤ/mℤ)`. -/
def extMul {G : Type} (mul : G → G → G) (m : Int) (c : G → G → Int)
    (x y : G × Int) : G × Int :=
  (mul x.1 y.1, (x.2 + y.2 + c x.1 y.1) % m)

/-- Canonical fundamental 2-cocycle `κ_m ∈ Z²(ℤ/mℤ, ℤ)` of the fiber
`0 → ℤ →[·m] ℤ → ℤ/mℤ → 0`. -/
def fiberFundCocycle (m : Int) (z₁ z₂ : Int) : Int :=
  (z₁ + z₂ - (z₁ + z₂) % m) / m

/-- Explicit transgression 2-cochain `τ : Ḡ × Ḡ → ℤ` lifting `κ_m` from the fiber
`ℤ/mℤ` to the total group `Ḡ = G ×_c (ℤ/mℤ)`. -/
def transgrCochain {G : Type} (m : Int) (c : G → G → Int) (x y : G × Int) : Int :=
  (x.2 + y.2 + c x.1 y.1 - (x.2 + y.2 + c x.1 y.1) % m) / m

/-- Group multiplication on `G = ℤ/2 × ℤ/2` (`Bool × Bool` with XOR). -/
def v4Mul (x y : Bool × Bool) : Bool × Bool :=
  (xor x.1 y.1, xor x.2 y.2)

/-- Normalized 2-cocycle `c : (ℤ/2 × ℤ/2)² → ℤ/2ℤ` defining the dihedral central
extension `1 → μ₂ → D₈ → ℤ/2 × ℤ/2 → 1`. -/
def d8Cocycle (x y : Bool × Bool) : Int :=
  if x.1 && y.2 then 1 else 0

theorem main :
    -- (1) Way 1 (Bockstein `β : H²(G, ℤ/mℤ) → H³(G, ℤ)`):
    --     cocycle law `δ³(β(c)) = 0`, lift independence, and 2-coboundary invariance.
    (∀ {G : Type} (mul : G → G → G) (m : Int),
      (∀ a b c : G, mul (mul a b) c = mul a (mul b c)) →
      1 ≤ m →
      (∀ c : G → G → Int,
        (∀ g₁ g₂ g₃ : G, m ∣ cobound2 mul c g₁ g₂ g₃) →
        ∀ g₁ g₂ g₃ g₄ : G, cobound3 mul (bockstein mul m c) g₁ g₂ g₃ g₄ = 0) ∧
      (∀ c c' : G → G → Int, ∀ η : G → Int,
        (∀ g₁ g₂ g₃ : G, m ∣ cobound2 mul c g₁ g₂ g₃) →
        (∀ g₁ g₂ : G, m ∣ (c' g₁ g₂ - c g₁ g₂ - cobound1 mul η g₁ g₂)) →
        ∃ a : G → G → Int, ∀ g₁ g₂ g₃ : G,
          bockstein mul m c' g₁ g₂ g₃ - bockstein mul m c g₁ g₂ g₃ =
            cobound2 mul a g₁ g₂ g₃)) ∧
    -- (2) Way 2 (Central extension `Ḡ` & Leray-Serre transgression `d₃(ι₂)`):
    --     `Ḡ` is associative with identity `(1, 0)`, `τ` restricts to the fundamental
    --     fiber cocycle `κ_m`, and `δ²_{Ḡ} τ` equals the pullback of Way 1 (`β(c)`) on the nose!
    (∀ {G : Type} (mul : G → G → G) (one : G) (m : Int) (c : G → G → Int),
      (∀ a b d : G, mul (mul a b) d = mul a (mul b d)) →
      (∀ g : G, mul one g = g ∧ mul g one = g) →
      1 ≤ m →
      (∀ g : G, c one g = 0 ∧ c g one = 0) →
      (∀ g₁ g₂ g₃ : G, m ∣ cobound2 mul c g₁ g₂ g₃) →
      (∀ g₁ g₂ g₃ : G, ∀ z₁ z₂ z₃ : Int,
        extMul mul m c (extMul mul m c (g₁, z₁) (g₂, z₂)) (g₃, z₃) =
          extMul mul m c (g₁, z₁) (extMul mul m c (g₂, z₂) (g₃, z₃))) ∧
      (∀ g : G, ∀ z : Int, 0 ≤ z → z < m →
        extMul mul m c (one, 0) (g, z) = (g, z) ∧
        extMul mul m c (g, z) (one, 0) = (g, z)) ∧
      (∀ z₁ z₂ : Int,
        transgrCochain m c (one, z₁) (one, z₂) = fiberFundCocycle m z₁ z₂) ∧
      (∀ g₁ g₂ g₃ : G, ∀ z₁ z₂ z₃ : Int,
        0 ≤ z₁ → z₁ < m → 0 ≤ z₂ → z₂ < m → 0 ≤ z₃ → z₃ < m →
        cobound2 (extMul mul m c) (transgrCochain m c) (g₁, z₁) (g₂, z₂) (g₃, z₃) =
          bockstein mul m c g₁ g₂ g₃)) ∧
    -- (3) Non-trivial concrete witness: `D₈` central extension of `ℤ/2 × ℤ/2` by `μ₂ ⊂ ℂ*`.
    ((∀ g : Bool × Bool, d8Cocycle (false, false) g = 0 ∧ d8Cocycle g (false, false) = 0) ∧
      (∀ g₁ g₂ g₃ : Bool × Bool, (2 : Int) ∣ cobound2 v4Mul d8Cocycle g₁ g₂ g₃) ∧
      (∀ η : (Bool × Bool) → (Bool × Bool) → Int,
        ¬ (∀ g₁ g₂ g₃ : Bool × Bool,
          bockstein v4Mul 2 d8Cocycle g₁ g₂ g₃ = cobound2 v4Mul η g₁ g₂ g₃))) := by
  sorry

end OMA.S_mo_126365
