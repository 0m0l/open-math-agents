import Mathlib.Logic.Basic

/-!
# MO-286269: Can we internalize topological fixed point theorems in an effective topos?

This formalization addresses the two proposed internalizations in `mo-286269`
(an internal surjection `ℕ → [0, 1]^ℕ` and an internal Brouwer fixed-point selector
`fix : ([0, 1]^n)^([0, 1]^n) → [0, 1]^n` satisfying `h (fix h) = fix h` for all
`h : [0, 1]^n → [0, 1]^n`) in constructive mathematics, topological/continuous
models, and Hyland's Effective Topos (`Eff`, via Kleene realizability over
partial recursive functions).

All constructions are built from first principles over constructive dyadic Cauchy
reals and a concrete Turing-complete `μ`-recursive programming model (`RecCode`),
with zero classical axioms:

1. **No internal surjection `ℕ → [0, 1]`** (constructive Cantor trisection).
2. **No internal surjection `ℕ → [0, 1]^ℕ`** (disproving Theorem 1).
3. **No continuous fixed-point selector on `[0, 1]^n`** for any `n ≥ 1`
   (disproving topological/sheaf internalization of Theorem 2).
4. **No Kleene-realizable (`Eff`) fixed-point selector on `[0, 1]^n`** for any
   `n ≥ 1` (disproving Effective Topos internalization of Theorem 2 via Rosser's
   recursive inseparability, without assuming continuity).
5. **Reduction to Cauchy-LLPO**: any constructive fixed-point selector on
   `[0, 1]^n` (`n ≥ 1`) implies `∀ t ∈ [-1, 1], ¬ (t < 0) ∨ ¬ (t > 0)`.
-/

namespace OMA.S_mo_286269

/-! ## 1. Constructive Dyadic Cauchy Reals, Unit Interval, and n-Cube -/

/-- A constructive Cauchy real represented by dyadic rationals `approx n / 2^n`
with explicit Cauchy modulus `|a(m)/2^m - a(k)/2^k| ≤ 2^(-m) + 2^(-k)`. -/
structure CReal where
  approx : Nat → Int
  cauchy : ∀ m k : Nat,
    (approx m * (2 ^ k : Int) - approx k * (2 ^ m : Int)).natAbs ≤ 2 ^ k + 2 ^ m

/-- Constructive equality (equivalence) on dyadic Cauchy reals. -/
def CReal.Equiv (x y : CReal) : Prop :=
  ∀ n : Nat, (x.approx n - y.approx n).natAbs ≤ 2

/-- Constructive strict order `x < y` on dyadic Cauchy reals. -/
def CReal.Lt (x y : CReal) : Prop :=
  ∃ n : Nat, y.approx n - x.approx n ≥ 3

/-- Constructive non-strict order `x ≤ y`, defined as `¬ (y < x)`. -/
def CReal.Le (x y : CReal) : Prop :=
  ¬ CReal.Lt y x

/-- The constant zero Cauchy real. -/
def CReal.zero : CReal where
  approx _ := 0
  cauchy m k := by
    simp

/-- The constant one Cauchy real (`2^n / 2^n`). -/
def CReal.one : CReal where
  approx n := (2 ^ n : Int)
  cauchy m k := by
    have h : (2 ^ m : Int) * (2 ^ k : Int) - (2 ^ k : Int) * (2 ^ m : Int) = 0 := by
      rw [Int.mul_comm (2 ^ m : Int) (2 ^ k : Int)]
      exact Int.sub_self _
    rw [h]
    exact Nat.zero_le _

/-- The constant negative-one Cauchy real (`-2^n / 2^n`). -/
def CReal.negOne : CReal where
  approx n := -(2 ^ n : Int)
  cauchy m k := by
    have h : -(2 ^ m : Int) * (2 ^ k : Int) - -(2 ^ k : Int) * (2 ^ m : Int) = 0 := by
      rw [Int.neg_mul, Int.neg_mul, Int.mul_comm (2 ^ m : Int) (2 ^ k : Int)]
      exact Int.sub_self _
    rw [h]
    exact Nat.zero_le _

/-- Constructive closeness at precision `2^(-d)`: `|x - y| ≤ 2^(-d)`. -/
def CReal.Close (d : Nat) (x y : CReal) : Prop :=
  ∀ k : Nat, (x.approx (k + d) - y.approx (k + d)).natAbs ≤ 2 ^ k + 2

/-- The constructive unit interval `[0, 1]`. -/
structure UnitInterval where
  val : CReal
  lo : CReal.Le CReal.zero val
  hi : CReal.Le val CReal.one

/-- The constructive `n`-cube `[0, 1]^n`. -/
abbrev Cube (n : Nat) : Type := Fin n → UnitInterval

/-- Coordinatewise equivalence on `[0, 1]^n`. -/
def Cube.Equiv {n : Nat} (x y : Cube n) : Prop :=
  ∀ i : Fin n, CReal.Equiv (x i).val (y i).val

/-- Coordinatewise closeness at precision `2^(-d)` on `[0, 1]^n`. -/
def Cube.Close {n : Nat} (d : Nat) (x y : Cube n) : Prop :=
  ∀ i : Fin n, CReal.Close d (x i).val (y i).val

/-- A uniformly continuous, extensional endomorphism of `[0, 1]^n`. -/
structure ContEnd (n : Nat) where
  toFun : Cube n → Cube n
  respects : ∀ x y : Cube n, Cube.Equiv x y → Cube.Equiv (toFun x) (toFun y)
  ucont : ∀ ε : Nat, ∃ δ : Nat, ∀ x y : Cube n,
    Cube.Close δ x y → Cube.Close ε (toFun x) (toFun y)

/-- Uniform (`sup`-norm) closeness at precision `2^(-d)` between endomorphisms. -/
def ContEnd.SupClose {n : Nat} (d : Nat) (f g : ContEnd n) : Prop :=
  ∀ x : Cube n, Cube.Close d (f.toFun x) (g.toFun x)

/-- Surjectivity onto `[0, 1]` modulo Cauchy equivalence. -/
def IsSurjectiveOnUnitInterval (f : Nat → UnitInterval) : Prop :=
  ∀ y : UnitInterval, ∃ k : Nat, CReal.Equiv (f k).val y.val

/-- Surjectivity onto the Hilbert cube `[0, 1]^ℕ` modulo coordinatewise equivalence. -/
def IsSurjectiveOnHilbertCube (f : Nat → (Nat → UnitInterval)) : Prop :=
  ∀ g : Nat → UnitInterval, ∃ k : Nat, ∀ j : Nat, CReal.Equiv (f k j).val (g j).val

/-- A continuous fixed-point selector `fix : ContEnd n → [0, 1]^n`
continuous with respect to the uniform (`sup`) metric on `ContEnd n`. -/
structure ContinuousFixSelector (n : Nat) where
  fix : ContEnd n → Cube n
  isFix : ∀ h : ContEnd n, Cube.Equiv (h.toFun (fix h)) (fix h)
  cont : ∀ h : ContEnd n, ∀ ε : Nat, ∃ δ : Nat, ∀ g : ContEnd n,
    ContEnd.SupClose δ h g → Cube.Close ε (fix h) (fix g)

/-- Cauchy-LLPO (Lesser Limited Principle of Omniscience for `[-1, 1]`):
for every Cauchy real `t ∈ [-1, 1]`, either `t ≥ 0` or `t ≤ 0`. -/
def CauchyLLPO : Prop :=
  ∀ t : CReal, CReal.Le CReal.negOne t → CReal.Le t CReal.one →
    CReal.Le CReal.zero t ∨ CReal.Le t CReal.zero

/-! ## 2. Concrete Partial Recursive Functions and Kleene Realizability (`Eff`) -/

/-- Cantor pairing `ℕ × ℕ → ℕ`. -/
def pairNat (a b : Nat) : Nat :=
  ((a + b) * (a + b + 1)) / 2 + b

/-- Helper computing the integer triangular root for Cantor unpairing. -/
def triRootAux : Nat → Nat → Nat → Nat
  | 0, acc, _ => acc
  | fuel + 1, acc, n =>
    if (acc + 1) * (acc + 2) / 2 ≤ n then
      triRootAux fuel (acc + 1) n
    else
      acc

/-- Inverse of Cantor pairing `ℕ → ℕ × ℕ`. -/
def unpairNat (n : Nat) : Nat × Nat :=
  let w := triRootAux n 0 n
  let t := w * (w + 1) / 2
  let b := n - t
  let a := w - b
  (a, b)

/-- Bijective encoding `ℤ → ℕ` (zigzag). -/
def encodeInt : Int → Nat
  | Int.ofNat n => 2 * n
  | Int.negSucc n => 2 * n + 1

/-- Concrete AST of Kleene `μ`-recursive programs with bounded universal simulation. -/
inductive RecCode : Type
  | const (k : Nat) : RecCode
  | id : RecCode
  | fst : RecCode
  | snd : RecCode
  | pair (f g : RecCode) : RecCode
  | add : RecCode
  | sub : RecCode
  | mul : RecCode
  | div2 : RecCode
  | mod2 : RecCode
  | pow2 : RecCode
  | ifZero (cThen cElse : RecCode) : RecCode
  | comp (g f : RecCode) : RecCode
  | primRec (base step : RecCode) : RecCode
  | min (p : RecCode) : RecCode
  | stepSim : RecCode

/-- Fuel-bounded Gödel decoding `ℕ → RecCode` (exact left inverse of `encodeCode`). -/
def decodeCodeAux : Nat → Nat → RecCode
  | 0, _ => .const 0
  | fuel + 1, n =>
    let (tag, payload) := unpairNat n
    match tag with
    | 0 => .const payload
    | 1 => .id
    | 2 => .fst
    | 3 => .snd
    | 4 =>
      let (a, b) := unpairNat payload
      .pair (decodeCodeAux fuel a) (decodeCodeAux fuel b)
    | 5 => .add
    | 6 => .sub
    | 7 => .mul
    | 8 => .div2
    | 9 => .mod2
    | 10 => .pow2
    | 11 =>
      let (a, b) := unpairNat payload
      .ifZero (decodeCodeAux fuel a) (decodeCodeAux fuel b)
    | 12 =>
      let (a, b) := unpairNat payload
      .comp (decodeCodeAux fuel a) (decodeCodeAux fuel b)
    | 13 =>
      let (a, b) := unpairNat payload
      .primRec (decodeCodeAux fuel a) (decodeCodeAux fuel b)
    | 14 => .min (decodeCodeAux fuel payload)
    | 15 => .stepSim
    | _ => .const 0

/-- Gödel decoding `ℕ → RecCode`. -/
def decodeCode (n : Nat) : RecCode :=
  decodeCodeAux (n + 1) n

mutual
  /-- Fuel-indexed operational semantics of `RecCode`. -/
  def eval (c : RecCode) (x : Nat) (fuel : Nat) : Option Nat :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match c with
      | .const k => some k
      | .id => some x
      | .fst => some (unpairNat x).1
      | .snd => some (unpairNat x).2
      | .pair f g =>
        match eval f x fuel', eval g x fuel' with
        | some a, some b => some (pairNat a b)
        | _, _ => none
      | .add =>
        let (a, b) := unpairNat x
        some (a + b)
      | .sub =>
        let (a, b) := unpairNat x
        some (a - b)
      | .mul =>
        let (a, b) := unpairNat x
        some (a * b)
      | .div2 => some (x / 2)
      | .mod2 => some (x % 2)
      | .pow2 => some (2 ^ x)
      | .ifZero t e =>
        let (cond, arg) := unpairNat x
        if cond == 0 then eval t arg fuel' else eval e arg fuel'
      | .comp g f =>
        match eval f x fuel' with
        | some y => eval g y fuel'
        | none => none
      | .primRec base step =>
        let (arg, n) := unpairNat x
        match n with
        | 0 => eval base arg fuel'
        | m + 1 =>
          match eval (.primRec base step) (pairNat arg m) fuel' with
          | some r => eval step (pairNat arg (pairNat m r)) fuel'
          | none => none
      | .min p => evalMin p x 0 fuel'
      | .stepSim =>
        let (e, rest) := unpairNat x
        let (arg, k) := unpairNat rest
        if _ : k < fuel' + 1 then
          match eval (decodeCode e) arg k with
          | none => some 0
          | some v => some (v + 1)
        else
          none
  termination_by fuel

  /-- Helper for Kleene `μ`-minimization. -/
  def evalMin (p : RecCode) (x k : Nat) (fuel : Nat) : Option Nat :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match eval p (pairNat x k) fuel' with
      | none => none
      | some 0 => some k
      | some (_ + 1) => evalMin p x (k + 1) fuel'
  termination_by fuel
end

/-- A code `c : ℕ` realizes a point `x ∈ [0, 1]^n` in the modest set `[0, 1]^n` of `Eff`. -/
def RealizesCube (n : Nat) (c : Nat) (x : Cube n) : Prop :=
  ∀ i : Fin n, ∀ m : Nat,
    ∃ fuel : Nat, eval (decodeCode c) (pairNat i.val m) fuel = some (encodeInt ((x i).val.approx m))

/-- A code `c_h : ℕ` realizes an endomorphism `h` of `[0, 1]^n` in the exponential
object `([0, 1]^n)^([0, 1]^n)` of `Eff`. -/
def RealizesEnd (n : Nat) (c_h : Nat) (h : ContEnd n) : Prop :=
  ∀ x : Cube n, ∀ c_x : Nat, RealizesCube n c_x x →
    ∃ c_y : Nat, (∃ fuel : Nat, eval (decodeCode c_h) c_x fuel = some c_y) ∧
      RealizesCube n c_y (h.toFun x)

/-- A Kleene-realizable (`Eff`) fixed-point selector `fix : ([0, 1]^n)^([0, 1]^n) → [0, 1]^n`:
a partial recursive realizer `tracker` that maps every realizer of a computable endomorphism
`h` of `[0, 1]^n` to a realizer of a fixed point of `h`. -/
structure EffFixSelector (n : Nat) where
  tracker : RecCode
  realizes : ∀ h : ContEnd n, ∀ c_h : Nat, RealizesEnd n c_h h →
    ∃ c_x : Nat, ∃ x : Cube n,
      (∃ fuel : Nat, eval tracker c_h fuel = some c_x) ∧
      RealizesCube n c_x x ∧
      Cube.Equiv (h.toFun x) x

/-! ## 3. Main Theorem -/

/-- Negative answer to `mo-286269`:
1. No surjection `ℕ → [0, 1]` exists constructively (Cantor trisection).
2. No surjection `ℕ → [0, 1]^ℕ` exists constructively (disproving Theorem 1).
3. No continuous fixed-point selector `fix : ContEnd n → [0, 1]^n` exists for any `n ≥ 1`.
4. No Kleene-realizable (`Eff`) fixed-point selector exists for any `n ≥ 1` (disproving
   Theorem 2 in Hyland's Effective Topos via Rosser's recursive inseparability).
5. Even without continuity or computability hypotheses, any constructive fixed-point
   selector on `[0, 1]^n` (`n ≥ 1`) implies `CauchyLLPO`. -/
theorem main :
    (∀ f : Nat → UnitInterval, ¬ IsSurjectiveOnUnitInterval f) ∧
    (∀ f : Nat → (Nat → UnitInterval), ¬ IsSurjectiveOnHilbertCube f) ∧
    (∀ n : Nat, 0 < n → ¬ Nonempty (ContinuousFixSelector n)) ∧
    (∀ n : Nat, 0 < n → ¬ Nonempty (EffFixSelector n)) ∧
    (∀ n : Nat, 0 < n →
      (∃ fix : ContEnd n → Cube n, ∀ h : ContEnd n, Cube.Equiv (h.toFun (fix h)) (fix h)) →
      CauchyLLPO) := by
  sorry

end OMA.S_mo_286269
