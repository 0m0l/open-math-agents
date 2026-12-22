import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_488782

/-- An abstract well-ordered birthday system with commutative strictly monotone
    natural sum (covering both finite birthdays `Nat` and ordinals with Hessenberg sum). -/
structure BirthdayMonoid where
  O : Type
  lt : O → O → Prop
  wf : WellFounded lt
  lt_trans : ∀ {a b c}, lt a b → lt b c → lt a c
  lt_irrefl : ∀ a, ¬ lt a a
  nadd : O → O → O
  nadd_comm : ∀ a b, nadd a b = nadd b a
  nadd_assoc : ∀ a b c, nadd (nadd a b) c = nadd a (nadd b c)
  nadd_lt_left : ∀ {a b} c, lt a b → lt (nadd a c) (nadd b c)
  max : O → O → O
  le_max_left : ∀ a b, a = max a b ∨ lt a (max a b)
  le_max_right : ∀ a b, b = max a b ∨ lt b (max a b)
  max_lt : ∀ {a b c}, lt a c → lt b c → lt (max a b) c
  max_le : ∀ {a b c}, (a = c ∨ lt a c) → (b = c ∨ lt b c) →
    (max a b = c ∨ lt (max a b) c)

/-- Non-strict order associated to `M.lt`. -/
def bmLe (M : BirthdayMonoid) (a b : M.O) : Prop :=
  a = b ∨ M.lt a b

/-- Natural sum of two birthdays: `b(x) ⊕ b(y)`. -/
def pairMeasure (M : BirthdayMonoid) {α : Type} (b : α → M.O) (x y : α) : M.O :=
  M.nadd (b x) (b y)

/-- Outer measure for 4-tuples: `max(b(x), b(y)) ⊕ max(b(z), b(w))`. -/
def quadMax (M : BirthdayMonoid) {α : Type} (b : α → M.O) (x y z w : α) : M.O :=
  M.nadd (M.max (b x) (b y)) (M.max (b z) (b w))

/-- Inner measure for 4-tuples: `b(x) ⊕ b(y) ⊕ b(z) ⊕ b(w)`. -/
def quadSum (M : BirthdayMonoid) {α : Type} (b : α → M.O) (x y z w : α) : M.O :=
  M.nadd (M.nadd (b x) (b y)) (M.nadd (b z) (b w))

/-- Lexicographic order on `(quadMax, quadSum)` for the corrected mutual induction. -/
def quadLt (M : BirthdayMonoid) {α : Type} (b : α → M.O)
    (x' y' z' w' x y z w : α) : Prop :=
  M.lt (quadMax M b x' y' z' w') (quadMax M b x y z w) ∨
  (quadMax M b x' y' z' w' = quadMax M b x y z w ∧
    M.lt (quadSum M b x' y' z' w') (quadSum M b x y z w))

/-- Finite surreal sign sequences: `true` denotes `+`, `false` denotes `-`. -/
abbrev SignSeq : Type := List Bool

/-- Gonshor lexicographic order on sign sequences (`- < empty < +`). -/
def signLt : SignSeq → SignSeq → Prop
  | [], [] => False
  | [], true :: _ => True
  | [], false :: _ => False
  | false :: _, [] => True
  | true :: _, [] => False
  | false :: _, true :: _ => True
  | true :: _, false :: _ => False
  | true :: xs, true :: ys => signLt xs ys
  | false :: xs, false :: ys => signLt xs ys

/-- Prefix relation on sign sequences. -/
def IsPrefix (p s : SignSeq) : Prop :=
  ∃ r : SignSeq, p ++ r = s

/-- Gonshor left option of a sign sequence `s`: a prefix `p` with `p < s`. -/
def IsLeftOpt (p s : SignSeq) : Prop :=
  IsPrefix p s ∧ signLt p s

/-- Gonshor right option of a sign sequence `s`: a prefix `p` with `s < p`. -/
def IsRightOpt (p s : SignSeq) : Prop :=
  IsPrefix p s ∧ signLt s p

/-- Dyadic rational `(num, exp)` representing `num / 2^exp`. -/
abbrev Dyadic : Type := Int × Nat

/-- Power of 2 in `Int`. -/
def intPow2 : Nat → Int
  | 0 => 1
  | n + 1 => 2 * intPow2 n

/-- Strict order on dyadic rationals: `a.1 / 2^a.2 < b.1 / 2^b.2`. -/
def dyadicLt (a b : Dyadic) : Prop :=
  a.1 * intPow2 b.2 < b.1 * intPow2 a.2

/-- Addition of dyadic rationals. -/
def dyadicAdd (a b : Dyadic) : Dyadic :=
  (a.1 * intPow2 b.2 + b.1 * intPow2 a.2, a.2 + b.2)

/-- Negation of a dyadic rational. -/
def dyadicNeg (a : Dyadic) : Dyadic :=
  (-a.1, a.2)

/-- Subtraction of dyadic rationals. -/
def dyadicSub (a b : Dyadic) : Dyadic :=
  dyadicAdd a (dyadicNeg b)

/-- Multiplication of dyadic rationals. -/
def dyadicMul (a b : Dyadic) : Dyadic :=
  (a.1 * b.1, a.2 + b.2)

/-- Evaluation of the fractional tail after the first sign change. -/
def evalTail : SignSeq → Dyadic
  | [] => (0, 0)
  | true :: r =>
      let p := evalTail r
      (intPow2 p.2 + p.1, p.2 + 1)
  | false :: r =>
      let p := evalTail r
      (-intPow2 p.2 + p.1, p.2 + 1)

/-- Evaluation of a positive sign sequence (after the leading `true`). -/
def evalPos : SignSeq → Dyadic
  | [] => (1, 0)
  | true :: r =>
      let p := evalPos r
      (p.1 + intPow2 p.2, p.2)
  | false :: r =>
      let p := evalTail r
      (intPow2 p.2 + p.1, p.2 + 1)

/-- Evaluation of a negative sign sequence (after the leading `false`). -/
def evalNeg : SignSeq → Dyadic
  | [] => (-1, 0)
  | false :: r =>
      let p := evalNeg r
      (p.1 - intPow2 p.2, p.2)
  | true :: r =>
      let p := evalTail r
      (-intPow2 p.2 + p.1, p.2 + 1)

/-- Exact dyadic value of a finite surreal sign sequence. -/
def evalSignSeq : SignSeq → Dyadic
  | [] => (0, 0)
  | true :: r => evalPos r
  | false :: r => evalNeg r

/-- Gonshor multiplication option expression `a * b + c * d - a * d`. -/
def multOpt (a b c d : SignSeq) : Dyadic :=
  dyadicSub (dyadicAdd (dyadicMul (evalSignSeq a) (evalSignSeq b))
    (dyadicMul (evalSignSeq c) (evalSignSeq d)))
    (dyadicMul (evalSignSeq a) (evalSignSeq d))

/--
Main theorem for `mo-488782` (Making multiplication closure work on surreal numbers as sign sequences):
1. Flaw in Gonshor's literal 4-sum inequality: There exist concrete sign sequences
   `x, y, z, w` with left options `xL` of `x` and `yL` of `y` such that
   `b(xL) + b(y) + b(x) + b(yL) < b(x) + b(y) + b(z) + b(w)` is FALSE.
2. Corrected well-founded mutual induction scheme: Over ANY well-ordered birthday monoid `M`
   with natural sum `⊕` and `max`, using `pairMeasure (x, y) = b(x) ⊕ b(y)` for closure `A`
   and the lexicographic measure `(quadMax, quadSum)` for monotonicity `B` is well-founded
   and yields `(∀ x y, A x y) ∧ (∀ x y z w, B x y z w)`; moreover, all four monotonicity
   subcalls required for multiplication closure strictly decrease `quadMax` below `b(x) ⊕ b(y)`,
   all four product calls required for monotonicity satisfy `pairMeasure ≤ quadMax`, and
   replacing any argument by a strictly smaller-birthday option strictly decreases `quadLt`.
3. Concrete realization on finite sign sequences: `evalSignSeq` is strictly order-preserving
   (`signLt s t ↔ dyadicLt (evalSignSeq s) (evalSignSeq t)`), every left/right option has
   strictly smaller birthday, and both Gonshor multiplication closure (all four left-option vs.
   right-option cut inequalities) and monotonicity (`x < y ∧ z < w → yz - xz < yw - xw`) hold
   for all finite sign sequences.
-/
theorem main :
    (∃ (x y z w xL yL : SignSeq),
        IsLeftOpt xL x ∧ IsLeftOpt yL y ∧
        xL.length < x.length ∧ yL.length < y.length ∧
        ¬ (xL.length + y.length + x.length + yL.length <
            x.length + y.length + z.length + w.length)) ∧
    (∀ (M : BirthdayMonoid) (α : Type) (b : α → M.O)
        (A : α → α → Prop) (B : α → α → α → α → Prop),
        (∀ x y,
          (∀ u v, M.lt (pairMeasure M b u v) (pairMeasure M b x y) → A u v) →
          (∀ u v s t, M.lt (quadMax M b u v s t) (pairMeasure M b x y) → B u v s t) →
          A x y) →
        (∀ x y z w,
          (∀ u v, bmLe M (pairMeasure M b u v) (quadMax M b x y z w) → A u v) →
          (∀ u v s t, quadLt M b u v s t x y z w → B u v s t) →
          B x y z w) →
        (∀ x y, A x y) ∧ (∀ x y z w, B x y z w)) ∧
    (∀ (M : BirthdayMonoid) (α : Type) (b : α → M.O)
        (x y xL xR yL yR : α),
        M.lt (b xL) (b x) → M.lt (b xR) (b x) →
        M.lt (b yL) (b y) → M.lt (b yR) (b y) →
        M.lt (quadMax M b xL x yL yR) (pairMeasure M b x y) ∧
        M.lt (quadMax M b xL xR yL y) (pairMeasure M b x y) ∧
        M.lt (quadMax M b xL xR y yR) (pairMeasure M b x y) ∧
        M.lt (quadMax M b x xR yL yR) (pairMeasure M b x y)) ∧
    ((∀ s t : SignSeq, signLt s t ↔ dyadicLt (evalSignSeq s) (evalSignSeq t)) ∧
     (∀ p s : SignSeq, (IsLeftOpt p s ∨ IsRightOpt p s) → p.length < s.length) ∧
     (∀ x y xL xR yL yR : SignSeq,
        IsLeftOpt xL x → IsRightOpt xR x → IsLeftOpt yL y → IsRightOpt yR y →
        dyadicLt (multOpt xL y x yL) (multOpt xL y x yR) ∧
        dyadicLt (multOpt xL y x yL) (multOpt xR y x yL) ∧
        dyadicLt (multOpt xR y x yR) (multOpt xL y x yR) ∧
        dyadicLt (multOpt xR y x yR) (multOpt xR y x yL)) ∧
     (∀ x y z w : SignSeq, signLt x y → signLt z w →
        dyadicLt
          (dyadicSub (dyadicMul (evalSignSeq y) (evalSignSeq z))
            (dyadicMul (evalSignSeq x) (evalSignSeq z)))
          (dyadicSub (dyadicMul (evalSignSeq y) (evalSignSeq w))
            (dyadicMul (evalSignSeq x) (evalSignSeq w))))) := by
  sorry

end OMA.S_mo_488782
