import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Hilbert symbols of ℚ as cup products, and Moore's reciprocity sequence

Source: https://mathoverflow.net/questions/263173
Credit: @pankajarm

The question. For a number field F, do the Hilbert symbols at the places of F arise from
the cup product on the motivic cohomology of Spec F, and can Moore's reciprocity sequence
  K₂(F) → ⊕ᵥ μ(Fᵥ) → μ(F) → 0
be read in that setting?

Mathlib has no motivic or étale cohomology of fields, so we formalize the concrete
mathematics that the answer to the question rests on, for F = ℚ and for the quadratic
symbol (the μ₂ part of Moore's sequence; μ(ℚ) = μ₂).

1. Motivic cup product. H¹(F, ℤ(1)) = Fˣ and the cup product into H²(F, ℤ(2)) = K₂ᴹ(F) is
   the universal Steinberg symbol. Every map out of K₂ᴹ(F) is a function on pairs of units
   that is additive in each variable and kills (a, 1 - a). We prove the identities every such
   symbol satisfies: s(a, -a) = 0, skew symmetry, s(a, a) = s(a, -1), and, for 2-torsion
   values, the vanishing of s(a, b) when a x² + b y² = 1 is solvable (the norm form criterion
   that the Hilbert symbol detects).
2. Galois cup product. Cohomology of a group G with ℤ/2 coefficients (ℤ/2 written as Bool
   under xor): degree one classes are homomorphisms G → ℤ/2, their cup product is a 2-cocycle,
   bilinear, and graded commutative in H². For the real place, G = Gal(ℂ/ℝ) of order two and
   the Kummer class of a ≠ 0 sends complex conjugation to the sign of a; the cup product of the
   Kummer classes of a and b is a coboundary exactly when the real Hilbert symbol (a, b)_∞ is 1.
3. Local symbols. At each place v of ℚ we give the classical explicit quadratic Hilbert symbol
   (a, b)_v on nonzero integers (every class of ℚˣ modulo squares has an integer representative):
   at ∞ it is -1 iff a, b < 0; at an odd prime p, with a = pᵐu, b = pⁿw and u, w prime to p,
   it is (-1)^(mn(p-1)/2) (u/p)ⁿ (w/p)ᵐ; at 2 it is (-1)^(ε(u)ε(w)) (2/w)ᵐ (2/u)ⁿ, with ε(u) = 1
   iff u ≡ 3 mod 4. We prove each symbol takes values ±1, is symmetric, bimultiplicative and
   satisfies the Steinberg relation, written for x + y = z as (xz, yz)_v = 1, since
   (x/z, y/z) differs from it by squares. So each symbol factors through K₂(ℚ).
4. Moore's sequence. Reciprocity (the composite K₂(ℚ) → ⊕ᵥ μ₂ → μ₂ is trivial): the product of
   (a, b)_v over ∞ and over all primes in any finite set containing the primes dividing 2ab is 1.
   Exactness in the middle: every element of ⊕ᵥ μ₂ with product 1, that is a sign ε at ∞ and a
   finite set S of primes where the entry is -1, with ε (-1)^|S| = 1, is the image of a finite
   product of symbols {aᵢ, bᵢ} in K₂(ℚ). Surjectivity onto μ₂(ℚ) = {±1} is evident.
-/

namespace OMA.S_mo_263173

/-- `s` satisfies the defining relations of Milnor's K₂ on the units of `F`: it is additive in
each variable and kills `(a, 1 - a)`. -/
def SteinbergLike {F A : Type} [Field F] [AddCommGroup A] (s : F → F → A) : Prop :=
  (∀ a a' b : F, a ≠ 0 → a' ≠ 0 → b ≠ 0 → s (a * a') b = s a b + s a' b) ∧
  (∀ a b b' : F, a ≠ 0 → b ≠ 0 → b' ≠ 0 → s a (b * b') = s a b + s a b') ∧
  (∀ a : F, a ≠ 0 → a ≠ 1 → s a (1 - a) = 0)

/-- A degree one class with `ℤ/2` coefficients: a homomorphism `G → ℤ/2`, with `ℤ/2` written as
`Bool` under `xor`. -/
def IsHomToTwo {G : Type} [Group G] (χ : G → Bool) : Prop :=
  ∀ g h : G, χ (g * h) = (χ g ^^ χ h)

/-- Cup product of two degree one cochains with `ℤ/2` coefficients. -/
def cup {G : Type} (χ ψ : G → Bool) : G → G → Bool :=
  fun g h => χ g && ψ h

/-- The inhomogeneous 2-cocycle condition with `ℤ/2` coefficients. -/
def IsCocycle2 {G : Type} [Group G] (ω : G → G → Bool) : Prop :=
  ∀ g h k : G, (ω h k ^^ ω (g * h) k ^^ ω g (h * k) ^^ ω g h) = false

/-- A 2-cochain with `ℤ/2` coefficients is the coboundary of a 1-cochain. -/
def IsCoboundary2 {G : Type} [Group G] (ω : G → G → Bool) : Prop :=
  ∃ η : G → Bool, ∀ g h : G, ω g h = (η g ^^ η h ^^ η (g * h))

/-- Two 2-cochains with `ℤ/2` coefficients define the same class in `H²`. -/
def SameClass {G : Type} [Group G] (ω ω' : G → G → Bool) : Prop :=
  IsCoboundary2 fun g h => ω g h ^^ ω' g h

/-- The Kummer class of `a ≠ 0` in `H¹(Gal(ℂ/ℝ), ℤ/2)`, the Galois group written as
`Multiplicative (ZMod 2)`: complex conjugation moves `√a` exactly when `a < 0`. -/
def kummerSign (a : ℤ) (σ : Multiplicative (ZMod 2)) : Bool :=
  decide (a < 0) && decide (σ ≠ 1)

/-- The places of `ℚ`: the real place and the primes (a non prime index plays no role). -/
inductive QPlace where
  | real
  | prime (p : ℕ)

/-- The exponent of `p` in `a`. -/
noncomputable def ordAt (p : ℕ) (a : ℤ) : ℕ := a.natAbs.factorization p

/-- The part of `a` prime to `p`. -/
noncomputable def unitPart (p : ℕ) (a : ℤ) : ℤ := a / (p : ℤ) ^ ordAt p a

/-- The real Hilbert symbol. -/
def symReal (a b : ℤ) : ℤ := if a < 0 ∧ b < 0 then -1 else 1

/-- The quadratic Hilbert symbol at an odd prime `p`. -/
noncomputable def symOdd (p : ℕ) [Fact p.Prime] (a b : ℤ) : ℤ :=
  (-1) ^ (ordAt p a * ordAt p b * (p / 2)) * legendreSym p (unitPart p a) ^ ordAt p b *
    legendreSym p (unitPart p b) ^ ordAt p a

/-- The quadratic Hilbert symbol at `2`. -/
noncomputable def symTwo (a b : ℤ) : ℤ :=
  (if ZMod.χ₄ (unitPart 2 a : ZMod 4) = -1 ∧ ZMod.χ₄ (unitPart 2 b : ZMod 4) = -1 then -1 else 1) *
    ZMod.χ₈ (unitPart 2 b : ZMod 8) ^ ordAt 2 a * ZMod.χ₈ (unitPart 2 a : ZMod 8) ^ ordAt 2 b

/-- The quadratic Hilbert symbol `(a, b)_v` at a place `v` of `ℚ`, on nonzero integers. -/
noncomputable def hilb : QPlace → ℤ → ℤ → ℤ
  | .real, a, b => symReal a b
  | .prime p, a, b =>
    if hp : p.Prime then
      if p = 2 then symTwo a b else haveI : Fact p.Prime := ⟨hp⟩; symOdd p a b
    else 1

theorem main :
    -- the identities of the motivic cup product `Fˣ × Fˣ → K₂ᴹ(F)`
    (∀ (F A : Type) [Field F] [AddCommGroup A] (s : F → F → A), SteinbergLike s →
      (∀ a : F, a ≠ 0 → s a (-a) = 0) ∧
      (∀ a b : F, a ≠ 0 → b ≠ 0 → s b a = -s a b) ∧
      (∀ a : F, a ≠ 0 → s a a = s a (-1)) ∧
      ((∀ t : A, t + t = 0) →
        ∀ a b x y : F, a ≠ 0 → b ≠ 0 → a * x ^ 2 + b * y ^ 2 = 1 → s a b = 0)) ∧
    -- the cup product in group cohomology with `ℤ/2` coefficients
    (∀ (G : Type) [Group G] (χ χ' ψ ψ' : G → Bool),
      IsHomToTwo χ → IsHomToTwo χ' → IsHomToTwo ψ → IsHomToTwo ψ' →
        IsCocycle2 (cup χ ψ) ∧
        cup (fun g => χ g ^^ χ' g) ψ = (fun g h => cup χ ψ g h ^^ cup χ' ψ g h) ∧
        cup χ (fun g => ψ g ^^ ψ' g) = (fun g h => cup χ ψ g h ^^ cup χ ψ' g h) ∧
        SameClass (cup χ ψ) (cup ψ χ)) ∧
    -- at the real place the Hilbert symbol is the cup product of Kummer classes
    (∀ a b : ℤ, a ≠ 0 → b ≠ 0 →
      (IsCoboundary2 (cup (kummerSign a) (kummerSign b)) ↔ hilb .real a b = 1)) ∧
    -- each local symbol is a symmetric bimultiplicative Steinberg symbol with values `±1`
    (∀ (v : QPlace) (a b : ℤ), a ≠ 0 → b ≠ 0 →
      (hilb v a b = 1 ∨ hilb v a b = -1) ∧ hilb v b a = hilb v a b) ∧
    (∀ (v : QPlace) (a a' b : ℤ), a ≠ 0 → a' ≠ 0 → b ≠ 0 →
      hilb v (a * a') b = hilb v a b * hilb v a' b) ∧
    (∀ (v : QPlace) (x y : ℤ), x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
      hilb v (x * (x + y)) (y * (x + y)) = 1) ∧
    -- reciprocity: `K₂(ℚ) → ⊕ᵥ μ₂ → μ₂` is trivial
    (∀ (a b : ℤ) (P : Finset ℕ), a ≠ 0 → b ≠ 0 →
      (∀ p : ℕ, p.Prime → p ∣ 2 * a.natAbs * b.natAbs → p ∈ P) →
      hilb .real a b * ∏ p ∈ P, hilb (.prime p) a b = 1) ∧
    -- exactness of Moore's sequence at `⊕ᵥ μ₂`
    (∀ (ε : ℤ) (S : Finset ℕ), (ε = 1 ∨ ε = -1) → (∀ p ∈ S, p.Prime) → ε * (-1) ^ S.card = 1 →
      ∃ L : List (ℤ × ℤ), (∀ q ∈ L, q.1 ≠ 0 ∧ q.2 ≠ 0) ∧
        (L.map fun q => hilb .real q.1 q.2).prod = ε ∧
        ∀ p : ℕ, p.Prime →
          (L.map fun q => hilb (.prime p) q.1 q.2).prod = if p ∈ S then -1 else 1) := by
  sorry

end OMA.S_mo_263173
