import Mathlib.Logic.Basic

namespace OMA.S_mo_134965

/-!
# MathOverflow 134965: Link-Homotopy Classes of Two-Component Links in `ℝP³`

Two-component oriented ordered links `L = (K₁, K₂) : S¹ ⊔ S¹ ↪ ℝP³` up to link-homotopy
(homotopy keeping distinct components disjoint while allowing self-crossings) decompose
into four homology-type sectors according to `([K₁], [K₂]) ∈ H₁(ℝP³; ℤ)² ≅ (ℤ/2ℤ)²`:

- **Type `(0, 0)`** (both components nullhomotopic): shrinking `K₂` to a small unknot `U`
  gives `π₁(ℝP³ \ U) ≅ ℤ * (ℤ/2ℤ) = ⟨x, t | t² = 1⟩`; passing to Milnor's reduced link
  group (killing `[x, g x g⁻¹]`) yields `G_red = (ℤ ⊕ ℤ) ⋊ (ℤ/2ℤ)`. Conjugacy classes
  of even elements in `G_red` are in exact bijection with unordered integer pairs
  `{a, b} ∈ Sym²(ℤ)`, geometrically realized as the two linking numbers
  `{lk_{S³}(K̃₁⁺, K̃₂⁺), lk_{S³}(K̃₁⁺, K̃₂⁻)}` in the universal double cover `S³ → ℝP³`.
- **Type `(1, 0)` and `(0, 1)`**: conjugacy classes of odd elements in `G_red` are in
  exact bijection with `ℤ` via the total linking sum `a + b ∈ ℤ`.
- **Type `(1, 1)`**: both components lift to single antipodal-invariant circles in `S³`;
  crossing changes in `ℝP³` lift to pairs of antipodal crossing changes in `S³`, so
  `lk_{S³}(K̃₁, K̃₂)` is always odd and classifies this sector bijectively by `2ℤ + 1`.
-/

/-- A lightweight self-contained group structure for stating the universal property
    of Milnor's reduced link group `G_red`. -/
structure SimpleGroup where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- Elements `(a, b, ε)` of Milnor's reduced link group `G_red = (ℤ ⊕ ℤ) ⋊ (ℤ/2ℤ)`
    of a nullhomotopic unknot in `ℝP³`. -/
structure GRedElem where
  a : Int
  b : Int
  parity : Bool

/-- Identity element `(0, 0, false)` of `G_red`. -/
def gredOne : GRedElem :=
  ⟨0, 0, false⟩

/-- Semidirect product multiplication in `G_red = (ℤ ⊕ ℤ) ⋊ (ℤ/2ℤ)`. -/
def gredMul (g₁ g₂ : GRedElem) : GRedElem :=
  if g₁.parity then
    ⟨g₁.a + g₂.b, g₁.b + g₂.a, !g₂.parity⟩
  else
    ⟨g₁.a + g₂.a, g₁.b + g₂.b, g₂.parity⟩

/-- Group inverse in `G_red = (ℤ ⊕ ℤ) ⋊ (ℤ/2ℤ)`. -/
def gredInv (g : GRedElem) : GRedElem :=
  if g.parity then
    ⟨-g.b, -g.a, true⟩
  else
    ⟨-g.a, -g.b, false⟩

/-- Meridian generator `x = (1, 0, false)` of the nullhomotopic unknot `U ⊂ ℝP³`. -/
def gredMeridian : GRedElem :=
  ⟨1, 0, false⟩

/-- Projective line generator `t = (0, 0, true)` of `π₁(ℝP³) ≅ ℤ/2ℤ`. -/
def gredRP1 : GRedElem :=
  ⟨0, 0, true⟩

/-- Group homomorphisms from `G_red` to an arbitrary group `H`. -/
structure GRedHom (H : SimpleGroup) where
  toFun : GRedElem → H.Carrier
  map_one : toFun gredOne = H.one
  map_mul : ∀ g₁ g₂, toFun (gredMul g₁ g₂) = H.mul (toFun g₁) (toFun g₂)

/-- Conjugacy relation in `G_red`. -/
def gredConj (g₁ g₂ : GRedElem) : Prop :=
  ∃ h : GRedElem, gredMul (gredMul h g₁) (gredInv h) = g₂

/-- Canonical sorted representative `{lo, hi}` of an unordered pair in `Sym²(ℤ)`. -/
structure Sym2Int where
  lo : Int
  hi : Int
  le : lo ≤ hi

/-- Canonical unordered pair `{a, b} ∈ Sym²(ℤ)`. -/
def mkSym2 (a b : Int) : Sym2Int :=
  if h : a ≤ b then ⟨a, b, h⟩ else ⟨b, a, by omega⟩

/-- Even elements of `G_red` (corresponding to Type `(0, 0)` links). -/
def EvenGRed : Type :=
  { g : GRedElem // g.parity = false }

/-- Odd elements of `G_red` (corresponding to Type `(1, 0)` links). -/
def OddGRed : Type :=
  { g : GRedElem // g.parity = true }

/-- Conjugacy classes of even elements in `G_red`. -/
def EvenConjClasses : Type :=
  Quot (fun x y : EvenGRed => gredConj x.1 y.1)

/-- Conjugacy classes of odd elements in `G_red`. -/
def OddConjClasses : Type :=
  Quot (fun x y : OddGRed => gredConj x.1 y.1)

/-- Unordered-pair linking invariant on even elements of `G_red`. -/
def evenPairInv (x : EvenGRed) : Sym2Int :=
  mkSym2 x.1.a x.1.b

/-- Total linking-sum invariant on odd elements of `G_red`. -/
def oddSumInv (x : OddGRed) : Int :=
  x.1.a + x.1.b

/-- Constructive bijectivity predicate. -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

/-- Complete four-sector classification of link-homotopy classes of oriented ordered
    two-component links in `ℝP³`:
    `Sym²(ℤ) ⊔ ℤ ⊔ ℤ ⊔ (2ℤ + 1)`. -/
inductive RP3LinkClass : Type
  | type00 (lk : Sym2Int) : RP3LinkClass
  | type10 (lk : Int) : RP3LinkClass
  | type01 (lk : Int) : RP3LinkClass
  | type11 (k : Int) : RP3LinkClass

/-- Orientation reversal of one component (negating all linking numbers in `S³`). -/
def reverseOrientation : RP3LinkClass → RP3LinkClass
  | .type00 p => .type00 ⟨-p.hi, -p.lo, by have := p.le; omega⟩
  | .type10 n => .type10 (-n)
  | .type01 n => .type01 (-n)
  | .type11 k => .type11 (-k - 1)

/-- Total linking number in the universal double cover `S³`. -/
def totalLinking : RP3LinkClass → Int
  | .type00 p => p.lo + p.hi
  | .type10 n => n
  | .type01 n => n
  | .type11 k => 2 * k + 1

/-- Main theorem answering MathOverflow 134965:
    (1) `G_red = (ℤ ⊕ ℤ) ⋊ (ℤ/2ℤ)` is a group satisfying `t² = 1`, Milnor's reduced
        link-homotopy relation `[x, g x g⁻¹] = 1` for all `g`, and the universal property
        of the Milnor reduced quotient of `π₁(ℝP³ \ U) ≅ ℤ * (ℤ/2ℤ)`.
    (2) Conjugacy classes of even elements in `G_red` (Type `(0, 0)`) are in constructive
        bijection with `Sym²(ℤ)`, while conjugacy classes of odd elements (Type `(1, 0)`)
        are in constructive bijection with `ℤ`.
    (3) Type `(1, 1)` links realize precisely the odd integers `2ℤ + 1` as `lk_{S³}`, and
        orientation reversal is an involution negating `totalLinking` across all four
        sectors.
    (4) In Type `(0, 0)`, the unordered pair `{a, b} ∈ Sym²(ℤ)` is strictly finer than
        the total linking sum `a + b`.
    (5) Orientation reversal has infinitely many fixed points in Type `(0, 0)` (the
        balanced pairs `{-a, a}`), whereas it acts freely on Type `(1, 1)`. -/
theorem main :
    ((∀ g₁ g₂ g₃, gredMul (gredMul g₁ g₂) g₃ = gredMul g₁ (gredMul g₂ g₃)) ∧
      (∀ g, gredMul gredOne g = g ∧ gredMul g gredOne = g) ∧
      (∀ g, gredMul (gredInv g) g = gredOne ∧ gredMul g (gredInv g) = gredOne) ∧
      gredMul gredRP1 gredRP1 = gredOne ∧
      (∀ g, gredMul gredMeridian (gredMul (gredMul g gredMeridian) (gredInv g)) =
        gredMul (gredMul (gredMul g gredMeridian) (gredInv g)) gredMeridian) ∧
      (∀ (H : SimpleGroup) (xH tH : H.Carrier),
        H.mul tH tH = H.one →
        H.mul xH (H.mul (H.mul tH xH) tH) = H.mul (H.mul (H.mul tH xH) tH) xH →
        ∃ φ : GRedHom H,
          φ.toFun gredMeridian = xH ∧ φ.toFun gredRP1 = tH ∧
          ∀ ψ : GRedHom H,
            ψ.toFun gredMeridian = xH → ψ.toFun gredRP1 = tH →
            ∀ g, ψ.toFun g = φ.toFun g)) ∧
    ((∀ x y : EvenGRed, gredConj x.1 y.1 ↔ evenPairInv x = evenPairInv y) ∧
      (∃ Φ : EvenConjClasses → Sym2Int,
        IsBijective Φ ∧ ∀ x : EvenGRed, Φ (Quot.mk _ x) = evenPairInv x) ∧
      (∀ x y : OddGRed, gredConj x.1 y.1 ↔ oddSumInv x = oddSumInv y) ∧
      (∃ Ψ : OddConjClasses → Int,
        IsBijective Ψ ∧ ∀ x : OddGRed, Ψ (Quot.mk _ x) = oddSumInv x)) ∧
    ((∀ k : Int, totalLinking (.type11 k) % 2 = 1) ∧
      (∀ m : Int, m % 2 = 1 → ∃ k : Int, totalLinking (.type11 k) = m) ∧
      (∀ c : RP3LinkClass,
        reverseOrientation (reverseOrientation c) = c ∧
        totalLinking (reverseOrientation c) = -totalLinking c)) ∧
    (∃ x y : EvenGRed, x.1.a + x.1.b = y.1.a + y.1.b ∧ ¬ gredConj x.1 y.1) ∧
    ((∀ (a : Int) (_ha : 0 ≤ a),
        reverseOrientation (.type00 ⟨-a, a, by omega⟩) = .type00 ⟨-a, a, by omega⟩) ∧
      (∀ k : Int, reverseOrientation (.type11 k) ≠ .type11 k)) := by
  sorry

end OMA.S_mo_134965
