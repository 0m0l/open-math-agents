import Mathlib.Logic.Basic

namespace OMA.S_mo_154556

/-!
# Problem mo-154556: Enumerating Simple Algebraic Groups and Their Irreducible Representations

This statement formalizes MathOverflow 154556 (enumerating simple algebraic groups and their
nontrivial irreducible representations in order of dimension, together with the complexity
stratification `N = n + ∑ m_i` by rank plus Dynkin-label sum) completely from first principles
for all nine Cartan–Killing families: `A_n` (`n ≥ 1`), `B_n` (`n ≥ 2`), `C_n` (`n ≥ 3`),
`D_n` (`n ≥ 4`), `G_2`, `F_4`, `E_6`, `E_7`, and `E_8`.

1. **Positive coroots & Weyl dimension formula**: Exact Bourbaki positive coroots `posCoroots X`
   in the simple coroot basis (`|Φ⁺| = n(n+1)/2, n², n², n(n-1), 6, 24, 36, 63, 120`), exact
   Weyl numerator `weylNum X m = ∏_{α ∈ Φ⁺} ⟨m + ρ, α^∨⟩`, and denominator
   `weylDen X = ∏_{α ∈ Φ⁺} ⟨ρ, α^∨⟩`.
2. **Positivity & strict monotonicity**: `weylDen X > 0`, `weylNum X m ≥ weylDen X`, and
   strictly increasing dominant weights strictly increase `weylNum`.
3. **Sharp minimal nontrivial dimension**: Exact lower bound `minNontrivialDim X * weylDen X ≤
   weylNum X m` for every nontrivial dominant weight `m` (`A_n: n+1`, `B_2: 4`, `B_{n≥3}: 2n+1`,
   `C_n: 2n`, `D_n: 2n`, `G_2: 7`, `F_4: 26`, `E_6: 27`, `E_7: 56`, `E_8: 248`), with attainment.
4. **OP's complexity bound**: For every Cartan type `X` and nontrivial dominant weight `m`,
   `(X.rank + weightSum m) * weylDen X ≤ weylNum X m`.
5. **Effective finite enumerations**: Existence of a sound, complete, duplicate-free, monotone
   dimension-bounded enumeration `enum : Nat → List IrrepSpec`, and a sound, complete,
   duplicate-free complexity-level enumeration `enumLevel : Nat → List IrrepSpec` capturing
   every nontrivial irreducible representation of dimension `≤ D` within levels `N ≤ D`.
-/

/-- The Cartan–Killing classification of simple algebraic groups (up to isogeny). -/
inductive CartanType : Type where
  | A (n : Nat) (hn : 1 ≤ n)
  | B (n : Nat) (hn : 2 ≤ n)
  | C (n : Nat) (hn : 3 ≤ n)
  | D (n : Nat) (hn : 4 ≤ n)
  | E6
  | E7
  | E8
  | F4
  | G2
  deriving DecidableEq

/-- Rank `n` of a simple algebraic group of Cartan type `X`. -/
def CartanType.rank : CartanType → Nat
  | .A n _ => n
  | .B n _ => n
  | .C n _ => n
  | .D n _ => n
  | .E6 => 6
  | .E7 => 7
  | .E8 => 8
  | .F4 => 4
  | .G2 => 2

/-- A positive coroot `α^∨` of a rank-`n` root system, given by its coefficients in the simple
coroot basis. -/
abbrev Coroot (n : Nat) : Type := Fin n → Nat

/-- Sum of `f` over `Fin n`. -/
def finSumNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + finSumNat (fun i => f i.succ)

/-- Product of a list of natural numbers. -/
def listProd : List Nat → Nat
  | [] => 1
  | a :: l => a * listProd l

/-- Pairing `⟨m, α^∨⟩ = ∑_i c_i m_i` of a dominant weight `m` (in fundamental weights) with a
coroot `c`. -/
def corootEval {n : Nat} (c : Coroot n) (m : Fin n → Nat) : Nat :=
  finSumNat (fun i => c i * m i)

/-- Sum of Dynkin labels `∑_i m_i`. -/
def weightSum {n : Nat} (m : Fin n → Nat) : Nat :=
  finSumNat m

/-- A dominant weight is nontrivial if at least one Dynkin label is positive. -/
def IsNontrivialWeight {n : Nat} (m : Fin n → Nat) : Prop :=
  ∃ i : Fin n, 0 < m i

/-- Positive coroots of type `A_n` (`n(n+1)/2` coroots). -/
def posCorootsA (n : Nat) : List (Coroot n) :=
  (List.range n).flatMap fun i =>
    (List.range (n - i)).map fun d =>
      fun k : Fin n => if i ≤ k.1 ∧ k.1 ≤ i + d then 1 else 0

/-- Positive coroots of type `B_n` (`n²` coroots, dual to `C_n` roots). -/
def posCorootsB (n : Nat) : List (Coroot n) :=
  ((List.range n).flatMap fun i =>
    (List.range (n - i - 1)).map fun d =>
      fun k : Fin n => if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0) ++
  ((List.range n).map fun i =>
    fun k : Fin n => if k.1 = n - 1 then 1 else if i ≤ k.1 ∧ k.1 < n - 1 then 2 else 0) ++
  ((List.range n).flatMap fun i =>
    (List.range (n - i - 1)).map fun d =>
      fun k : Fin n =>
        if k.1 = n - 1 then 1
        else if i + 1 + d ≤ k.1 ∧ k.1 < n - 1 then 2
        else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0)

/-- Positive coroots of type `C_n` (`n²` coroots, dual to `B_n` roots). -/
def posCorootsC (n : Nat) : List (Coroot n) :=
  ((List.range n).flatMap fun i =>
    (List.range (n - i - 1)).map fun d =>
      fun k : Fin n => if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0) ++
  ((List.range n).map fun i =>
    fun k : Fin n => if i ≤ k.1 then 1 else 0) ++
  ((List.range n).flatMap fun i =>
    (List.range (n - i - 1)).map fun d =>
      fun k : Fin n =>
        if i + 1 + d ≤ k.1 then 2
        else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0)

/-- Positive coroots of type `D_n` (`n(n-1)` coroots). -/
def posCorootsD (n : Nat) : List (Coroot n) :=
  ((List.range n).flatMap fun i =>
    (List.range (n - i - 1)).map fun d =>
      fun k : Fin n => if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0) ++
  ((List.range (n - 1)).map fun i =>
    fun k : Fin n => if k.1 = n - 1 then 1 else if i ≤ k.1 ∧ k.1 < n - 2 then 1 else 0) ++
  ((List.range (n - 1)).flatMap fun i =>
    (List.range (n - 2 - i)).map fun d =>
      fun k : Fin n =>
        if k.1 = n - 1 ∨ k.1 = n - 2 then 1
        else if i + 1 + d ≤ k.1 ∧ k.1 < n - 2 then 2
        else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0)

def posCorootsG2 : List (Coroot 2) :=
  ([
  [0, 1],
  [1, 0],
  [1, 1],
  [1, 2],
  [1, 3],
  [2, 3]
  ] : List (List Nat)).map (fun l k => l.getD k.1 0)

def posCorootsF4 : List (Coroot 4) :=
  ([
  [0, 0, 0, 1],
  [0, 0, 1, 0],
  [0, 1, 0, 0],
  [1, 0, 0, 0],
  [0, 0, 1, 1],
  [0, 1, 1, 0],
  [1, 1, 0, 0],
  [0, 1, 1, 1],
  [0, 2, 1, 0],
  [1, 1, 1, 0],
  [0, 2, 1, 1],
  [1, 1, 1, 1],
  [1, 2, 1, 0],
  [0, 2, 2, 1],
  [1, 2, 1, 1],
  [2, 2, 1, 0],
  [1, 2, 2, 1],
  [2, 2, 1, 1],
  [1, 3, 2, 1],
  [2, 2, 2, 1],
  [2, 3, 2, 1],
  [2, 4, 2, 1],
  [2, 4, 3, 1],
  [2, 4, 3, 2]
  ] : List (List Nat)).map (fun l k => l.getD k.1 0)

def posCorootsE6 : List (Coroot 6) :=
  ([
  [0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 1, 0],
  [0, 0, 0, 1, 0, 0],
  [0, 0, 1, 0, 0, 0],
  [0, 1, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 1],
  [0, 0, 0, 1, 1, 0],
  [0, 0, 1, 1, 0, 0],
  [0, 1, 0, 1, 0, 0],
  [1, 0, 1, 0, 0, 0],
  [0, 0, 0, 1, 1, 1],
  [0, 0, 1, 1, 1, 0],
  [0, 1, 0, 1, 1, 0],
  [0, 1, 1, 1, 0, 0],
  [1, 0, 1, 1, 0, 0],
  [0, 0, 1, 1, 1, 1],
  [0, 1, 0, 1, 1, 1],
  [0, 1, 1, 1, 1, 0],
  [1, 0, 1, 1, 1, 0],
  [1, 1, 1, 1, 0, 0],
  [0, 1, 1, 1, 1, 1],
  [0, 1, 1, 2, 1, 0],
  [1, 0, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 0],
  [0, 1, 1, 2, 1, 1],
  [1, 1, 1, 1, 1, 1],
  [1, 1, 1, 2, 1, 0],
  [0, 1, 1, 2, 2, 1],
  [1, 1, 1, 2, 1, 1],
  [1, 1, 2, 2, 1, 0],
  [1, 1, 1, 2, 2, 1],
  [1, 1, 2, 2, 1, 1],
  [1, 1, 2, 2, 2, 1],
  [1, 1, 2, 3, 2, 1],
  [1, 2, 2, 3, 2, 1]
  ] : List (List Nat)).map (fun l k => l.getD k.1 0)

def posCorootsE7 : List (Coroot 7) :=
  ([
  [0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 1, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 1],
  [0, 0, 0, 0, 1, 1, 0],
  [0, 0, 0, 1, 1, 0, 0],
  [0, 0, 1, 1, 0, 0, 0],
  [0, 1, 0, 1, 0, 0, 0],
  [1, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 1, 1],
  [0, 0, 0, 1, 1, 1, 0],
  [0, 0, 1, 1, 1, 0, 0],
  [0, 1, 0, 1, 1, 0, 0],
  [0, 1, 1, 1, 0, 0, 0],
  [1, 0, 1, 1, 0, 0, 0],
  [0, 0, 0, 1, 1, 1, 1],
  [0, 0, 1, 1, 1, 1, 0],
  [0, 1, 0, 1, 1, 1, 0],
  [0, 1, 1, 1, 1, 0, 0],
  [1, 0, 1, 1, 1, 0, 0],
  [1, 1, 1, 1, 0, 0, 0],
  [0, 0, 1, 1, 1, 1, 1],
  [0, 1, 0, 1, 1, 1, 1],
  [0, 1, 1, 1, 1, 1, 0],
  [0, 1, 1, 2, 1, 0, 0],
  [1, 0, 1, 1, 1, 1, 0],
  [1, 1, 1, 1, 1, 0, 0],
  [0, 1, 1, 1, 1, 1, 1],
  [0, 1, 1, 2, 1, 1, 0],
  [1, 0, 1, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 1, 0],
  [1, 1, 1, 2, 1, 0, 0],
  [0, 1, 1, 2, 1, 1, 1],
  [0, 1, 1, 2, 2, 1, 0],
  [1, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 2, 1, 1, 0],
  [1, 1, 2, 2, 1, 0, 0],
  [0, 1, 1, 2, 2, 1, 1],
  [1, 1, 1, 2, 1, 1, 1],
  [1, 1, 1, 2, 2, 1, 0],
  [1, 1, 2, 2, 1, 1, 0],
  [0, 1, 1, 2, 2, 2, 1],
  [1, 1, 1, 2, 2, 1, 1],
  [1, 1, 2, 2, 1, 1, 1],
  [1, 1, 2, 2, 2, 1, 0],
  [1, 1, 1, 2, 2, 2, 1],
  [1, 1, 2, 2, 2, 1, 1],
  [1, 1, 2, 3, 2, 1, 0],
  [1, 1, 2, 2, 2, 2, 1],
  [1, 1, 2, 3, 2, 1, 1],
  [1, 2, 2, 3, 2, 1, 0],
  [1, 1, 2, 3, 2, 2, 1],
  [1, 2, 2, 3, 2, 1, 1],
  [1, 1, 2, 3, 3, 2, 1],
  [1, 2, 2, 3, 2, 2, 1],
  [1, 2, 2, 3, 3, 2, 1],
  [1, 2, 2, 4, 3, 2, 1],
  [1, 2, 3, 4, 3, 2, 1],
  [2, 2, 3, 4, 3, 2, 1]
  ] : List (List Nat)).map (fun l k => l.getD k.1 0)

def posCorootsE8 : List (Coroot 8) :=
  ([
  [0, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 1],
  [0, 0, 0, 0, 0, 1, 1, 0],
  [0, 0, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 1, 1, 0, 0, 0],
  [0, 0, 1, 1, 0, 0, 0, 0],
  [0, 1, 0, 1, 0, 0, 0, 0],
  [1, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 1, 1],
  [0, 0, 0, 0, 1, 1, 1, 0],
  [0, 0, 0, 1, 1, 1, 0, 0],
  [0, 0, 1, 1, 1, 0, 0, 0],
  [0, 1, 0, 1, 1, 0, 0, 0],
  [0, 1, 1, 1, 0, 0, 0, 0],
  [1, 0, 1, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 1, 1, 1],
  [0, 0, 0, 1, 1, 1, 1, 0],
  [0, 0, 1, 1, 1, 1, 0, 0],
  [0, 1, 0, 1, 1, 1, 0, 0],
  [0, 1, 1, 1, 1, 0, 0, 0],
  [1, 0, 1, 1, 1, 0, 0, 0],
  [1, 1, 1, 1, 0, 0, 0, 0],
  [0, 0, 0, 1, 1, 1, 1, 1],
  [0, 0, 1, 1, 1, 1, 1, 0],
  [0, 1, 0, 1, 1, 1, 1, 0],
  [0, 1, 1, 1, 1, 1, 0, 0],
  [0, 1, 1, 2, 1, 0, 0, 0],
  [1, 0, 1, 1, 1, 1, 0, 0],
  [1, 1, 1, 1, 1, 0, 0, 0],
  [0, 0, 1, 1, 1, 1, 1, 1],
  [0, 1, 0, 1, 1, 1, 1, 1],
  [0, 1, 1, 1, 1, 1, 1, 0],
  [0, 1, 1, 2, 1, 1, 0, 0],
  [1, 0, 1, 1, 1, 1, 1, 0],
  [1, 1, 1, 1, 1, 1, 0, 0],
  [1, 1, 1, 2, 1, 0, 0, 0],
  [0, 1, 1, 1, 1, 1, 1, 1],
  [0, 1, 1, 2, 1, 1, 1, 0],
  [0, 1, 1, 2, 2, 1, 0, 0],
  [1, 0, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 1, 1, 0],
  [1, 1, 1, 2, 1, 1, 0, 0],
  [1, 1, 2, 2, 1, 0, 0, 0],
  [0, 1, 1, 2, 1, 1, 1, 1],
  [0, 1, 1, 2, 2, 1, 1, 0],
  [1, 1, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 2, 1, 1, 1, 0],
  [1, 1, 1, 2, 2, 1, 0, 0],
  [1, 1, 2, 2, 1, 1, 0, 0],
  [0, 1, 1, 2, 2, 1, 1, 1],
  [0, 1, 1, 2, 2, 2, 1, 0],
  [1, 1, 1, 2, 1, 1, 1, 1],
  [1, 1, 1, 2, 2, 1, 1, 0],
  [1, 1, 2, 2, 1, 1, 1, 0],
  [1, 1, 2, 2, 2, 1, 0, 0],
  [0, 1, 1, 2, 2, 2, 1, 1],
  [1, 1, 1, 2, 2, 1, 1, 1],
  [1, 1, 1, 2, 2, 2, 1, 0],
  [1, 1, 2, 2, 1, 1, 1, 1],
  [1, 1, 2, 2, 2, 1, 1, 0],
  [1, 1, 2, 3, 2, 1, 0, 0],
  [0, 1, 1, 2, 2, 2, 2, 1],
  [1, 1, 1, 2, 2, 2, 1, 1],
  [1, 1, 2, 2, 2, 1, 1, 1],
  [1, 1, 2, 2, 2, 2, 1, 0],
  [1, 1, 2, 3, 2, 1, 1, 0],
  [1, 2, 2, 3, 2, 1, 0, 0],
  [1, 1, 1, 2, 2, 2, 2, 1],
  [1, 1, 2, 2, 2, 2, 1, 1],
  [1, 1, 2, 3, 2, 1, 1, 1],
  [1, 1, 2, 3, 2, 2, 1, 0],
  [1, 2, 2, 3, 2, 1, 1, 0],
  [1, 1, 2, 2, 2, 2, 2, 1],
  [1, 1, 2, 3, 2, 2, 1, 1],
  [1, 1, 2, 3, 3, 2, 1, 0],
  [1, 2, 2, 3, 2, 1, 1, 1],
  [1, 2, 2, 3, 2, 2, 1, 0],
  [1, 1, 2, 3, 2, 2, 2, 1],
  [1, 1, 2, 3, 3, 2, 1, 1],
  [1, 2, 2, 3, 2, 2, 1, 1],
  [1, 2, 2, 3, 3, 2, 1, 0],
  [1, 1, 2, 3, 3, 2, 2, 1],
  [1, 2, 2, 3, 2, 2, 2, 1],
  [1, 2, 2, 3, 3, 2, 1, 1],
  [1, 2, 2, 4, 3, 2, 1, 0],
  [1, 1, 2, 3, 3, 3, 2, 1],
  [1, 2, 2, 3, 3, 2, 2, 1],
  [1, 2, 2, 4, 3, 2, 1, 1],
  [1, 2, 3, 4, 3, 2, 1, 0],
  [1, 2, 2, 3, 3, 3, 2, 1],
  [1, 2, 2, 4, 3, 2, 2, 1],
  [1, 2, 3, 4, 3, 2, 1, 1],
  [2, 2, 3, 4, 3, 2, 1, 0],
  [1, 2, 2, 4, 3, 3, 2, 1],
  [1, 2, 3, 4, 3, 2, 2, 1],
  [2, 2, 3, 4, 3, 2, 1, 1],
  [1, 2, 2, 4, 4, 3, 2, 1],
  [1, 2, 3, 4, 3, 3, 2, 1],
  [2, 2, 3, 4, 3, 2, 2, 1],
  [1, 2, 3, 4, 4, 3, 2, 1],
  [2, 2, 3, 4, 3, 3, 2, 1],
  [1, 2, 3, 5, 4, 3, 2, 1],
  [2, 2, 3, 4, 4, 3, 2, 1],
  [1, 3, 3, 5, 4, 3, 2, 1],
  [2, 2, 3, 5, 4, 3, 2, 1],
  [2, 2, 4, 5, 4, 3, 2, 1],
  [2, 3, 3, 5, 4, 3, 2, 1],
  [2, 3, 4, 5, 4, 3, 2, 1],
  [2, 3, 4, 6, 4, 3, 2, 1],
  [2, 3, 4, 6, 5, 3, 2, 1],
  [2, 3, 4, 6, 5, 4, 2, 1],
  [2, 3, 4, 6, 5, 4, 3, 1],
  [2, 3, 4, 6, 5, 4, 3, 2]
  ] : List (List Nat)).map (fun l k => l.getD k.1 0)

/-- Complete list of Bourbaki positive coroots for any simple Cartan type `X`. -/
def posCoroots : (X : CartanType) → List (Coroot X.rank)
  | .A n _ => posCorootsA n
  | .B n _ => posCorootsB n
  | .C n _ => posCorootsC n
  | .D n _ => posCorootsD n
  | .G2 => posCorootsG2
  | .F4 => posCorootsF4
  | .E6 => posCorootsE6
  | .E7 => posCorootsE7
  | .E8 => posCorootsE8

/-- Weyl dimension numerator `∏_{α ∈ Φ⁺} ⟨m + ρ, α^∨⟩`. -/
def weylNum (X : CartanType) (m : Fin X.rank → Nat) : Nat :=
  listProd ((posCoroots X).map fun c => corootEval c (fun i => m i + 1))

/-- Weyl dimension denominator `∏_{α ∈ Φ⁺} ⟨ρ, α^∨⟩`. -/
def weylDen (X : CartanType) : Nat :=
  listProd ((posCoroots X).map fun c => corootEval c (fun _ => 1))

/-- Exact minimal dimension of a nontrivial irreducible representation of type `X`. -/
def minNontrivialDim : CartanType → Nat
  | .A n _ => n + 1
  | .B n _ => if n = 2 then 4 else 2 * n + 1
  | .C n _ => 2 * n
  | .D n _ => 2 * n
  | .G2 => 7
  | .F4 => 26
  | .E6 => 27
  | .E7 => 56
  | .E8 => 248

/-- Specification of an irreducible representation `(X, m)` by its Cartan type and Dynkin labels. -/
structure IrrepSpec where
  cartan : CartanType
  weight : Fin cartan.rank → Nat

/-- Complexity `N = rank(X) + ∑ m_i` used in the MathOverflow 154556 stratification. -/
def IrrepSpec.complexity (r : IrrepSpec) : Nat :=
  r.cartan.rank + weightSum r.weight

theorem main :
    (∀ X : CartanType,
      0 < weylDen X ∧
      (∀ m₁ m₂ : Fin X.rank → Nat, (∀ i, m₁ i ≤ m₂ i) → weylNum X m₁ ≤ weylNum X m₂) ∧
      (∀ m₁ m₂ : Fin X.rank → Nat,
        (∀ i, m₁ i ≤ m₂ i) → (∃ i, m₁ i < m₂ i) → weylNum X m₁ < weylNum X m₂)) ∧
    (∀ X : CartanType,
      (∀ m : Fin X.rank → Nat, IsNontrivialWeight m →
        minNontrivialDim X * weylDen X ≤ weylNum X m) ∧
      (∃ m : Fin X.rank → Nat, IsNontrivialWeight m ∧
        weylNum X m = minNontrivialDim X * weylDen X)) ∧
    (∀ X : CartanType, ∀ m : Fin X.rank → Nat, IsNontrivialWeight m →
      (X.rank + weightSum m) * weylDen X ≤ weylNum X m) ∧
    (∃ enum : Nat → List IrrepSpec,
      (∀ D r, r ∈ enum D →
        IsNontrivialWeight r.weight ∧ weylNum r.cartan r.weight ≤ D * weylDen r.cartan) ∧
      (∀ D r, IsNontrivialWeight r.weight → weylNum r.cartan r.weight ≤ D * weylDen r.cartan →
        r ∈ enum D) ∧
      (∀ D, (enum D).Nodup) ∧
      (∀ D₁ D₂, D₁ ≤ D₂ → ∀ r, r ∈ enum D₁ → r ∈ enum D₂)) ∧
    (∃ enumLevel : Nat → List IrrepSpec,
      (∀ N r, r ∈ enumLevel N → IsNontrivialWeight r.weight ∧ r.complexity = N) ∧
      (∀ N r, IsNontrivialWeight r.weight → r.complexity = N → r ∈ enumLevel N) ∧
      (∀ N, (enumLevel N).Nodup) ∧
      (∀ D r, IsNontrivialWeight r.weight → weylNum r.cartan r.weight ≤ D * weylDen r.cartan →
        ∃ N ≤ D, r ∈ enumLevel N)) := by
  sorry

end OMA.S_mo_154556
