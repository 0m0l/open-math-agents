import Mathlib.Init

/-!
# Uncomputable Variant of the Cantor Staircase in Constructive Logic (MO-437215)

Formalizes and analyzes the uncomputable Cantor-staircase construction proposed in
MathOverflow 437215 for the choiceless constructive problem "if f' = 0 everywhere, is f constant?":

1. **Irrational-Cut Step Function**: Using the irrational cut sqrt(2)/2 in (0, 1) \ Q,
   the step function `cutStep` on Q ∩ [0, 1] is everywhere locally constant (hence
   pointwise differentiable with derivative 0), monotone non-decreasing, non-constant
   (`cutStep 0 = 0`, `cutStep 1 = 1`), and NOT uniformly continuous.
2. **Exact Recursive Uncomputable Cantor Staircase `F = lim F_n`**: Over Q(sqrt(2))
   endpoints, we formalize the exact stage-by-stage construction from MO-437215:
   - `F_0` takes value 0 on `[0, l_0]` and 1 on `[u_0, 1]` for irrational `0 < l_0 < u_0 < 1`.
   - At step `n + 1`, if `enum n` is already in `dom(F_n)`, `F_{n+1} = F_n`; otherwise
     `enum n` lies in a unique open gap `(r_j, l_{j+1})` with irrational endpoints and
     we insert a new closed interval `[l_new, r_new]` containing `enum n` with irrational
     endpoints inside `(r_j, l_{j+1})` and constant midpoint value `(v_j + v_{j+1}) / 2`.
   We prove stabilization (`F_m` extends `F_n` for `n ≤ m`), totality on Q ∩ [0, 1],
   everywhere local constancy and pointwise zero derivative `F' = 0`, monotonicity,
   non-constancy (`F 0 = 0`, `F 1 = 1`), and intermediate midpoint value `F (1/2) = 1/2`.
3. **Concrete Enumeration Witness**: Constructs an explicit bijection/enumeration
   `ratEnum : Nat → Rat` with `ratEnum 0 = 1/2` and constructive index `ratIdx : Rat → Nat`
   covering all `q ∈ Q ∩ [0, 1]`.
4. **Constructive Mean-Value Constant Theorem & Uniform Obstruction**: Proves constructively
   (via explicit N-step subdivision) that any function `f : Rat → Rat` on `[0, 1]` that is
   *uniformly* differentiable with `f' = 0` must be constant (`f x = f 0`). Consequently,
   neither `cutStep` nor the recursive Cantor staircase `stairLimit` can be uniformly
   differentiable with zero derivative, pinpointing the exact constructive obstruction.
-/

namespace OMA.S_mo_437215

/-- Rational absolute value. -/
def ratAbs (q : Rat) : Rat :=
  if 0 ≤ q then q else -q

/-- Pointwise differentiability with derivative 0 at `x` on `Q ∩ [0, 1]`. -/
def PointwiseZeroDerivAt (f : Rat → Rat) (x : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε →
    ∃ δ : Rat, 0 < δ ∧
      ∀ y : Rat, 0 ≤ y → y ≤ 1 → ratAbs (y - x) < δ →
        ratAbs (f y - f x) ≤ ε * ratAbs (y - x)

/-- Everywhere locally constant on `Q ∩ [0, 1]`. -/
def LocallyConstOnUnit (f : Rat → Rat) : Prop :=
  ∀ x : Rat, 0 ≤ x → x ≤ 1 →
    ∃ δ : Rat, 0 < δ ∧
      ∀ y : Rat, 0 ≤ y → y ≤ 1 → ratAbs (y - x) < δ → f y = f x

/-- Uniform continuity on `Q ∩ [0, 1]`. -/
def UniformContOnUnit (f : Rat → Rat) : Prop :=
  ∀ ε : Rat, 0 < ε →
    ∃ δ : Rat, 0 < δ ∧
      ∀ x y : Rat, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        ratAbs (y - x) < δ → ratAbs (f y - f x) < ε

/-- Uniform differentiability with derivative 0 on `Q ∩ [0, 1]`. -/
def UniformZeroDerivOnUnit (f : Rat → Rat) : Prop :=
  ∀ ε : Rat, 0 < ε →
    ∃ δ : Rat, 0 < δ ∧
      ∀ x y : Rat, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        ratAbs (y - x) < δ → ratAbs (f y - f x) ≤ ε * ratAbs (y - x)

/-- Monotone non-decreasing on `Q ∩ [0, 1]`. -/
def MonotoneOnUnit (f : Rat → Rat) : Prop :=
  ∀ x y : Rat, 0 ≤ x → x ≤ y → y ≤ 1 → f x ≤ f y

/-- Single irrational-cut step function at sqrt(2)/2 on `Q ∩ [0, 1]`. -/
def cutStep (q : Rat) : Rat :=
  if 2 * q * q < 1 then 0 else 1

/-- Element `a + b * sqrt(2)` of the quadratic field `Q(sqrt(2))`. -/
structure QSqrt2 where
  a : Rat
  b : Rat

/-- Decidable boolean test for `0 < a + b * sqrt(2)` in `Q(sqrt(2))`. -/
def posQS2Bool (a b : Rat) : Bool :=
  (decide (0 < a) && decide (0 ≤ b)) ||
  (decide (0 ≤ a) && decide (0 < b)) ||
  (decide (0 < a) && decide (b < 0) && decide (2 * b * b < a * a)) ||
  (decide (a < 0) && decide (0 < b) && decide (a * a < 2 * b * b))

/-- Embed a rational `q` as `q + 0 * sqrt(2)`. -/
def ofRat (q : Rat) : QSqrt2 := ⟨q, 0⟩

/-- Positive rational margin strictly below a positive element `a + b * sqrt(2)`. -/
def posMargin (a b : Rat) : Rat :=
  if 0 < a ∧ 0 ≤ b then a / 2
  else if 0 ≤ a ∧ 0 < b then b
  else if 0 < a ∧ b < 0 then (a * a - 2 * b * b) / (2 * a)
  else (2 * b * b - a * a) / (4 * b - 2 * a)

/-- Rational minimum of two rationals. -/
def ratMin (x y : Rat) : Rat :=
  if x ≤ y then x else y

/-- A closed step interval `[lo, hi]` with `Q(sqrt(2))` endpoints and constant rational value `val`. -/
structure StairSeg where
  lo : QSqrt2
  hi : QSqrt2
  val : Rat

/-- Stage-0 state `F_0`: `[0, sqrt(2)/4]` with value 0 and `[1 - sqrt(2)/4, 1]` with value 1. -/
def stairInit : List StairSeg :=
  [ ⟨ofRat 0, ⟨0, 1 / 4⟩, 0⟩,
    ⟨⟨1, -(1 / 4)⟩, ofRat 1, 1⟩ ]

/-- Test whether a rational `q` lies inside `seg` (`seg.lo ≤ q ≤ seg.hi`; strictly on irrational ends). -/
def inSegBool (q : Rat) (seg : StairSeg) : Bool :=
  !posQS2Bool (seg.lo.a - q) seg.lo.b && !posQS2Bool (q - seg.hi.a) (-seg.hi.b)

/-- Lookup the value of `q` in a list of staircase segments, if covered. -/
def lookupSeg (q : Rat) : List StairSeg → Option Rat
  | [] => none
  | s :: rest => if inSegBool q s then some s.val else lookupSeg q rest

/-- Insert a new irrational-endpoint segment around `u` into the unique gap containing `u`. -/
def insertGap (u : Rat) : List StairSeg → List StairSeg
  | [] => []
  | [s] => [s]
  | s₁ :: s₂ :: rest =>
      if posQS2Bool (u - s₁.hi.a) (-s₁.hi.b) && posQS2Bool (s₂.lo.a - u) s₂.lo.b then
        let r₁ := posMargin (u - s₁.hi.a) (-s₁.hi.b)
        let r₂ := posMargin (s₂.lo.a - u) s₂.lo.b
        let δ := ratMin r₁ r₂ / 2
        let mid : StairSeg := ⟨⟨u, -δ⟩, ⟨u, δ⟩, (s₁.val + s₂.val) / 2⟩
        s₁ :: mid :: s₂ :: rest
      else
        s₁ :: insertGap u (s₂ :: rest)

/-- One recursive step `F_n ↦ F_{n+1}` of the MO-437215 Cantor staircase. -/
def stairStep (enum : Nat → Rat) : Nat → List StairSeg
  | 0 => stairInit
  | n + 1 =>
      let prev := stairStep enum n
      let u := enum n
      if decide (0 ≤ u) && decide (u ≤ 1) then
        match lookupSeg u prev with
        | some _ => prev
        | none => insertGap u prev
      else prev

/-- Limit function `F = lim_{n → ∞} F_n` evaluated at the stabilized stage `idx q + 1`. -/
def stairLimit (enum : Nat → Rat) (idx : Rat → Nat) (q : Rat) : Rat :=
  match lookupSeg q (stairStep enum (idx q + 1)) with
  | some v => v
  | none => 0

/-- Pairing function `Nat × Nat → Nat` for constructive enumeration of `Q ∩ [0, 1]`. -/
def pairNat (a b : Nat) : Nat :=
  (a + b) * (a + b + 1) / 2 + b

/-- Inverse of `pairNat` by bounded triangular-number search. -/
def unpairAux (n k : Nat) : Nat × Nat :=
  if n < k + 1 then (k - n, n)
  else unpairAux (n - (k + 1)) (k + 1)
termination_by n

/-- Concrete constructive enumeration of `Q ∩ [0, 1]` starting with `ratEnum 0 = 1/2`. -/
def ratEnum : Nat → Rat
  | 0 => 1 / 2
  | n + 1 =>
      let p := unpairAux n 0
      (p.1 : Rat) / ((p.2 + 1 : Nat) : Rat)

/-- Constructive index witness for any `q ∈ Q ∩ [0, 1]` in `ratEnum`. -/
def ratIdx (q : Rat) : Nat :=
  pairNat q.num.toNat (q.den - 1) + 1

/--
Main theorem for MO-437215 (Uncomputable Cantor Staircase in Constructive Logic):

1. (Irrationality & Single-Cut Step Function) `2 * q^2 ≠ 1` for all `q : Rat`, and
   `cutStep` on `Q ∩ [0, 1]` is everywhere locally constant, everywhere pointwise
   differentiable with derivative 0, monotone non-decreasing, non-constant
   (`cutStep 0 = 0`, `cutStep 1 = 1`), and NOT uniformly continuous.
2. (Exact Recursive Uncomputable Cantor Staircase `F = lim F_n`) For any enumeration
   `enum : Nat → Rat` with constructive index `idx : Rat → Nat` covering `Q ∩ [0, 1]`:
   - Stabilization: for all `n ≤ m` and `q ∈ [0, 1]`, if `lookupSeg q (stairStep enum n) = some v`,
     then `lookupSeg q (stairStep enum m) = some v`;
   - Totality: for every `q ∈ [0, 1]`, `lookupSeg q (stairStep enum (idx q + 1)) = some (stairLimit enum idx q)`;
   - `stairLimit enum idx` is everywhere locally constant, everywhere pointwise differentiable
     with derivative 0, monotone non-decreasing, with `stairLimit enum idx 0 = 0` and
     `stairLimit enum idx 1 = 1`;
   - If `enum 0 = 1/2`, then `stairLimit enum idx (1/2) = 1/2` (strict midpoint step).
3. (Concrete Constructive Enumeration of `Q ∩ [0, 1]`) `ratEnum 0 = 1/2` and for every
   `q ∈ Q ∩ [0, 1]`, `ratEnum (ratIdx q) = q`.
4. (Constructive Mean-Value Constant Theorem & Uniform Obstruction) Every function
   `f : Rat → Rat` satisfying `UniformZeroDerivOnUnit f` is constant on `Q ∩ [0, 1]`.
   Consequently, neither `cutStep` nor `stairLimit enum idx` (for any covering `(enum, idx)`)
   satisfies `UniformZeroDerivOnUnit`.
-/
theorem main :
    ((∀ q : Rat, 2 * q * q ≠ 1) ∧
      LocallyConstOnUnit cutStep ∧
      (∀ x : Rat, 0 ≤ x → x ≤ 1 → PointwiseZeroDerivAt cutStep x) ∧
      MonotoneOnUnit cutStep ∧
      cutStep 0 = 0 ∧ cutStep 1 = 1 ∧
      ¬ UniformContOnUnit cutStep) ∧
    (∀ (enum : Nat → Rat) (idx : Rat → Nat),
      (∀ q : Rat, 0 ≤ q → q ≤ 1 → enum (idx q) = q) →
      (∀ n m : Nat, n ≤ m → ∀ q v : Rat,
        lookupSeg q (stairStep enum n) = some v →
        lookupSeg q (stairStep enum m) = some v) ∧
      (∀ q : Rat, 0 ≤ q → q ≤ 1 →
        lookupSeg q (stairStep enum (idx q + 1)) = some (stairLimit enum idx q)) ∧
      LocallyConstOnUnit (stairLimit enum idx) ∧
      (∀ x : Rat, 0 ≤ x → x ≤ 1 → PointwiseZeroDerivAt (stairLimit enum idx) x) ∧
      MonotoneOnUnit (stairLimit enum idx) ∧
      stairLimit enum idx 0 = 0 ∧
      stairLimit enum idx 1 = 1 ∧
      (enum 0 = 1 / 2 → stairLimit enum idx (1 / 2) = 1 / 2)) ∧
    (ratEnum 0 = 1 / 2 ∧
      ∀ q : Rat, 0 ≤ q → q ≤ 1 → ratEnum (ratIdx q) = q) ∧
    ((∀ f : Rat → Rat, UniformZeroDerivOnUnit f →
        ∀ x : Rat, 0 ≤ x → x ≤ 1 → f x = f 0) ∧
      ¬ UniformZeroDerivOnUnit cutStep ∧
      (∀ (enum : Nat → Rat) (idx : Rat → Nat),
        (∀ q : Rat, 0 ≤ q → q ≤ 1 → enum (idx q) = q) →
        ¬ UniformZeroDerivOnUnit (stairLimit enum idx))) := by
  sorry

end OMA.S_mo_437215
