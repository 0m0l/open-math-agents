import Mathlib

/-!
# Canonical Theory `F(O) = Base + PR-TI(O)` for Ordinal Notations and Notation-Dependence

Source: https://mathoverflow.net/questions/251550

This file formalizes the positive construction from the comments on MathOverflow 251550
("take something like `F(O) = PRA + PR-TI(O)`") together with the notation-dependence
phenomenon ("any true `Π^0_1` sentence will follow from `F(O)` for some notation `O` for
`ω + 1`"):
1. A **notation candidate** is an arbitrary computable binary relation `r : ℕ → ℕ → Prop`
   (not assumed well-founded). We represent the `Π^0_1` / `PR-TI` fragment syntactically as
   `OrdSent`, with standard semantics `holdsN : OrdSent → Prop` in `ℕ`, and a sound
   Hilbert-style deductive relation `Derives : Set OrdSent → OrdSent → Prop` equipped with
   assumption (`ax`), explosion (`exfalso`), schema-relativization for primitive-recursive
   initial-segment pullbacks (`ti_pullback`), and the `PRA`-provable derivation of
   `∀ n, P n = true` from `PR-TI(twistedOmegaSucc P)` (`twisted_pi01`).
2. Given any base theory `Base : Set OrdSent` that is sound in `ℕ` (`∀ φ ∈ Base, holdsN φ`),
   define `F Base r := Base ∪ { ti r P | P : ℕ → Bool, Primrec P }`.
3. We prove all three requested properties of `F`:
   - **Consistency:** If `WellFounded r` (so `r` is genuinely an ordinal notation), then
     every axiom of `F Base r` holds in `ℕ`, hence `¬ Derives (F Base r) .falsum`.
   - **Strength at least `O`:** For every primitive-recursive predicate `P : ℕ → Bool`,
     `Derives (F Base r) (.ti r P)` (so `F Base r` proves transfinite induction along `r`
     for all primitive-recursive predicates).
   - **Monotonicity under initial-segment embeddings (`O₁ ≤ O₂`):** Whenever `f : ℕ → ℕ`
     embeds `r₁` as an initial segment of `r₂` with primitive-recursive retraction `g`
     and primitive-recursive range predicate `inRange` (`inRange y = true ↔ ∃ x, f x = y`,
     `g (f x) = x`, `r₁ x y ↔ r₂ (f x) (f y)`, and `r₂ y (f x) → ∃ z, f z = y`), every
     sentence derivable from `F Base r₁` is derivable from `F Base r₂` (by pulling back
     `PR-TI(r₁)` for `P` to `PR-TI(r₂)` for `Q y := if inRange y then P (g y) else true`).
   - Concrete example: `ordOmega` (`x < y`) embeds via `Nat.succ` as a proper initial
     segment of `ordOmegaSucc` (`x ≠ 0 ∧ (y = 0 ∨ x < y)`), giving exact monotonicity
     `∀ φ, Derives (F Base ordOmega) φ → Derives (F Base ordOmegaSucc) φ`.
4. **Notation-dependence (comment `[3]`):** For EVERY primitive-recursive predicate
   `P : ℕ → Bool`, define the explicit computable relation `twistedOmegaSucc P : ℕ → ℕ → Prop`
   (order type `ω + 1` if `∀ n, P n = true`, and `n₀ + ω* + 1` if `n₀` is the least
   counterexample). We prove:
   - `twistedOmegaSucc P` is ALWAYS a strict linear order (irreflexive, transitive, total);
   - If `∀ n, P n = true`, then `twistedOmegaSucc P` is well-founded and literally coincides
     with `ordOmegaSucc` (`∀ a b, twistedOmegaSucc P a b ↔ ordOmegaSucc a b`, order type `ω + 1`);
   - Regardless of whether `P` holds, `PR-TI(twistedOmegaSucc P)` implies `∀ n, P n = true`
     (in fact, `Derives (F Base (twistedOmegaSucc P)) (.pi01 P)` via the explicit
     primitive-recursive predicate `Q x := if x = 0 then true else ∀ m < x, P m = true`)!

Conventions:
- Uses `Primrec`, `WellFounded`, `Nat.rec`, and `Set` from Mathlib.
- All sentences are interpreted truthfully in the standard model `ℕ`, and `Derives` is
  sound with respect to `holdsN`.

What is not stated:
- Full Gödel-numbered syntax of `PRA`, formal metamathematical proof-theoretic ordinals
  (`|T| = sup { ot(r) | T ⊢ WO(r) }`), and the question of whether there is a
  notation-independent canonical map from isomorphism types of ordinals to theories are
  not formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_251550

/-- Sentences in the `PR-TI` / `Π^0_1` fragment over `ℕ`. -/
inductive OrdSent : Type 1
  | falsum : OrdSent
  | pi01 : (ℕ → Bool) → OrdSent
  | ti : (ℕ → ℕ → Prop) → (ℕ → Bool) → OrdSent

/-- Standard truth in `ℕ` for `OrdSent`. -/
def holdsN : OrdSent → Prop
  | .falsum => False
  | .pi01 P => ∀ n : ℕ, P n = true
  | .ti r P => (∀ x : ℕ, (∀ y : ℕ, r y x → P y = true) → P x = true) → ∀ x : ℕ, P x = true

/-- Prefix-all predicate `ok P n = true ↔ ∀ m ≤ n, P m = true`. -/
def prefixAll (P : ℕ → Bool) : ℕ → Bool
  | 0 => P 0
  | n + 1 => prefixAll P n && P (n + 1)

/-- The canonical twisted `ω + 1` relation associated to a decidable predicate `P`:
good elements (`prefixAll P m = true`) sit below bad elements (`prefixAll P m = false`)
in ascending order; bad elements form a descending `ω*` chain; and `0` is the top element. -/
def twistedOmegaSucc (P : ℕ → Bool) (a b : ℕ) : Prop :=
  match a, b with
  | 0, _ => False
  | _ + 1, 0 => True
  | m + 1, n + 1 =>
    if prefixAll P m = true then
      if prefixAll P n = true then m < n else True
    else
      if prefixAll P n = true then False else n < m

/-- Sound Hilbert-style derivability for `PR-TI` over a set of axioms `T : Set OrdSent`. -/
inductive Derives (T : Set OrdSent) : OrdSent → Prop
  | ax {φ : OrdSent} : φ ∈ T → Derives T φ
  | exfalso {φ : OrdSent} : Derives T .falsum → Derives T φ
  | ti_pullback {r₁ r₂ : ℕ → ℕ → Prop} {P : ℕ → Bool}
      (f g : ℕ → ℕ) (inRange : ℕ → Bool)
      (hP : Primrec P) (hg : Primrec g) (hR : Primrec inRange)
      (hmem : ∀ y : ℕ, inRange y = true ↔ ∃ x : ℕ, f x = y)
      (hleft : ∀ x : ℕ, g (f x) = x)
      (hord : ∀ x y : ℕ, r₁ x y ↔ r₂ (f x) (f y))
      (hinit : ∀ x y : ℕ, r₂ y (f x) → ∃ z : ℕ, f z = y) :
      Derives T (.ti r₂ (fun y => if inRange y then P (g y) else true)) →
      Derives T (.ti r₁ P)
  | twisted_pi01 {P : ℕ → Bool} (hP : Primrec P) :
      Derives T (.ti (twistedOmegaSucc P) (fun x => match x with | 0 => true | n + 1 => prefixAll P n)) →
      Derives T (.pi01 P)

/-- The canonical theory `F Base r = Base ∪ { ti r P | Primrec P }`. -/
def F (Base : Set OrdSent) (r : ℕ → ℕ → Prop) : Set OrdSent :=
  Base ∪ { φ : OrdSent | ∃ P : ℕ → Bool, Primrec P ∧ φ = .ti r P }

/-- Standard strict order on `ω`: `x < y`. -/
def ordOmega (x y : ℕ) : Prop := x < y

/-- Standard strict order on `ω + 1`: `0` is top, `n + 1` represents `n`. -/
def ordOmegaSucc (a b : ℕ) : Prop :=
  match a, b with
  | 0, _ => False
  | _ + 1, 0 => True
  | m + 1, n + 1 => m < n

/-- Soundness, consistency for well-founded notations, `PR-TI` strength, monotonicity under
primitive-recursive initial-segment embeddings (including `ω ↪ ω + 1`), and notation-dependence
for `ω + 1` proving any true `Π^0_1` sentence. -/
theorem main : (∀ (T : Set OrdSent) (φ : OrdSent), (∀ ψ ∈ T, holdsN ψ) → Derives T φ → holdsN φ) ∧ (∀ (Base : Set OrdSent) (r : ℕ → ℕ → Prop), (∀ ψ ∈ Base, holdsN ψ) → WellFounded r → ¬ Derives (F Base r) .falsum) ∧ (∀ (Base : Set OrdSent) (r : ℕ → ℕ → Prop) (P : ℕ → Bool), Primrec P → Derives (F Base r) (.ti r P)) ∧ (∀ (Base : Set OrdSent) (r₁ r₂ : ℕ → ℕ → Prop) (f g : ℕ → ℕ) (inRange : ℕ → Bool), Primrec g → Primrec inRange → (∀ y : ℕ, inRange y = true ↔ ∃ x : ℕ, f x = y) → (∀ x : ℕ, g (f x) = x) → (∀ x y : ℕ, r₁ x y ↔ r₂ (f x) (f y)) → (∀ x y : ℕ, r₂ y (f x) → ∃ z : ℕ, f z = y) → ∀ φ : OrdSent, Derives (F Base r₁) φ → Derives (F Base r₂) φ) ∧ (∀ (Base : Set OrdSent) (φ : OrdSent), Derives (F Base ordOmega) φ → Derives (F Base ordOmegaSucc) φ) ∧ (∀ (Base : Set OrdSent) (P : ℕ → Bool), Primrec P → (∀ a : ℕ, ¬ twistedOmegaSucc P a a) ∧ (∀ a b c : ℕ, twistedOmegaSucc P a b → twistedOmegaSucc P b c → twistedOmegaSucc P a c) ∧ (∀ a b : ℕ, a ≠ b → twistedOmegaSucc P a b ∨ twistedOmegaSucc P b a) ∧ Derives (F Base (twistedOmegaSucc P)) (.pi01 P) ∧ ((∀ n : ℕ, P n = true) → WellFounded (twistedOmegaSucc P) ∧ ∀ a b : ℕ, twistedOmegaSucc P a b ↔ ordOmegaSucc a b)) := by sorry

end OMA.S_mo_251550
