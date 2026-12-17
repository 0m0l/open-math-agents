import Mathlib

/-!
Problem: mo-187151 — Topological pressure for subshifts on a countable alphabet
Source: https://mathoverflow.net/questions/187151
LeftToSolve: https://lefttosolve.com/p/mo-187151

Let `A` be a countably infinite discrete alphabet and `X ⊆ A^ℤ` a nonempty closed shift-invariant
subshift satisfying the three conditions posed by Tom Kempton:
1. There is a countable list `F` of nonempty forbidden finite words such that `x ∈ A^ℤ` belongs to
   `X` if and only if `x` contains no word from `F`.
2. There is a countable list `T` of allowed transitions `a_{-n} ⋯ a_0 → a_1` such that `x ∈ X` if
   and only if at every position `j ∈ ℤ` some transition in `T` matches a finite suffix ending at
   `j - 1` followed by `x_j`; moreover, for each target symbol `a_1 ∈ A` there is `N(a_1) ∈ ℕ`
   bounding the history length `n ≤ N(a_1)` (i.e. prefix length `≤ N(a_1) + 1`) of every allowed
   transition to `a_1`.
3. For every pair of nonempty `X`-admissible words `u = a_1 ⋯ a_n` and `v = b_1 ⋯ b_m`, there is a
   connecting word `w = x_1 ⋯ x_k` such that every step of `w ++ v` in `u ++ w ++ v` is witnessed
   by an allowed transition in `T` whose history lies entirely within `u ++ w ++ v` (without
   needing any further history prior to `u`).

For `n ≥ 1`, let `X^n ⊇ X` (`upperShift F n`) be the shift obtained by forbidding only the first
`n` words of `F`, with Gurevich pressure `gurevichPressure φ (upperShift F n)`, and let `X_n ⊆ X`
(`lowerShift T n`) be the shift obtained by allowing only the first `n` transitions of `T`, with
topological pressure `topPressure φ (lowerShift T n)`. The post asks whether
`lim_{n → ∞} P_φ(X_n, σ) = lim_{n → ∞} P_φ(X^n, σ)` for locally Hölder continuous potentials `φ`.
Pressures are valued in `EReal` so both finite and infinite pressures are represented without
domain truncation, and `n + 1` indexes `n ≥ 1`.
-/

namespace OMA.S_mo_187151

open scoped ENNReal Topology

/-- Left shift `(σ x)_i = x_{i + 1}` on bi-infinite sequences `ℤ → A`. -/
def shift {A : Type} (x : ℤ → A) : ℤ → A :=
  fun i => x (i + 1)

/-- The finite word `x_j, x_{j+1}, …, x_{j+len-1}` of length `len` starting at `j ∈ ℤ`. -/
def wordAt {A : Type} (x : ℤ → A) (j : ℤ) (len : ℕ) : List A :=
  (List.range len).map (fun k : ℕ => x (j + (k : ℤ)))

/-- A finite word `w` occurs as a contiguous block in `x : ℤ → A`. -/
def OccursIn {A : Type} (w : List A) (x : ℤ → A) : Prop :=
  ∃ j : ℤ, wordAt x j w.length = w

/-- A transition `tr = (h, a₁)` (`h = [a_{-n}, …, a_0] ≠ []`) matches `x` at index `j ∈ ℤ`. -/
def MatchesTransAt {A : Type} (tr : List A × A) (x : ℤ → A) (j : ℤ) : Prop :=
  tr.1 ≠ [] ∧ wordAt x (j - (tr.1.length : ℤ)) tr.1.length = tr.1 ∧ x j = tr.2

/-- A finite word `w` is admissible in a subshift `Y ⊆ (ℤ → A)` if it appears at `0` in some
configuration `x ∈ Y`. -/
def IsAdmissibleWord {A : Type} (Y : Set (ℤ → A)) (w : List A) : Prop :=
  ∃ x ∈ Y, wordAt x 0 w.length = w

/-- `u ++ w ++ v` is known to be allowed from `u` onward without knowing any history prior to `u`:
every index `r` in the suffix `w ++ v` is matched by some transition in `T` whose history lies
inside `u ++ w ++ v`. -/
def IsHistoryFreeAllowed {A : Type} (T : ℕ → List A × A) (u w v : List A) : Prop :=
  let tot := u ++ w ++ v
  ∀ r : ℕ, u.length ≤ r → r < tot.length →
    ∃ m : ℕ,
      (T m).1 ≠ [] ∧
      (T m).1.length ≤ r ∧
      ((tot.drop (r - (T m).1.length)).take (T m).1.length = (T m).1) ∧
      tot[r]? = some (T m).2

/-- A closed shift-invariant subset `X ⊆ A^ℤ` satisfying conditions (1), (2), and (3) of
`mo-187151` with forbidden-word list `F` and allowed-transition list `T`. -/
def IsLocallyMarkovSubshift {A : Type} [TopologicalSpace A]
    (X : Set (ℤ → A)) (F : ℕ → List A) (T : ℕ → List A × A) : Prop :=
  X.Nonempty ∧
  IsClosed X ∧
  (∀ x : ℤ → A, x ∈ X ↔ shift x ∈ X) ∧
  ((∀ i : ℕ, F i ≠ []) ∧ ∀ x : ℤ → A, x ∈ X ↔ ∀ i : ℕ, ¬ OccursIn (F i) x) ∧
  ((∀ m : ℕ, (T m).1 ≠ []) ∧
    (∀ x : ℤ → A, x ∈ X ↔ ∀ j : ℤ, ∃ m : ℕ, MatchesTransAt (T m) x j) ∧
    (∀ a₁ : A, ∃ N : ℕ, ∀ m : ℕ, (T m).2 = a₁ → (T m).1.length ≤ N + 1)) ∧
  (∀ u v : List A, u ≠ [] → v ≠ [] → IsAdmissibleWord X u → IsAdmissibleWord X v →
    ∃ w : List A, IsHistoryFreeAllowed T u w v)

/-- Upper shift `X^n` in which only the first `n` forbidden words `F 0, …, F (n - 1)` are
forbidden. -/
def upperShift {A : Type} (F : ℕ → List A) (n : ℕ) : Set (ℤ → A) :=
  {x : ℤ → A | ∀ i < n, ¬ OccursIn (F i) x}

/-- Lower shift `X_n` obtained by allowing only the first `n` transitions `T 0, …, T (n - 1)`. -/
def lowerShift {A : Type} (T : ℕ → List A × A) (n : ℕ) : Set (ℤ → A) :=
  {x : ℤ → A | ∀ j : ℤ, ∃ m < n, MatchesTransAt (T m) x j}

/-- Standard local Hölder continuity of a potential `φ : (ℤ → A) → ℝ` on cylinder sets of radius
`k ≥ 1`. -/
def IsLocallyHolder {A : Type} (φ : (ℤ → A) → ℝ) : Prop :=
  ∃ C θ : ℝ, 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
    ∀ (k : ℕ) (x y : ℤ → A),
      1 ≤ k →
      (∀ i : ℤ, -((k : ℤ) - 1) ≤ i → i ≤ (k : ℤ) - 1 → x i = y i) →
      |φ x - φ y| ≤ C * θ ^ k

/-- Extended real logarithm `log : ℝ≥0∞ → EReal` mapping `0 ↦ ⊥` and `⊤ ↦ ⊤`. -/
noncomputable def erealLog (z : ℝ≥0∞) : EReal :=
  if z = 0 then ⊥ else if z = ⊤ then ⊤ else (Real.log z.toReal : EReal)

/-- Birkhoff sum `∑_{j=0}^{L-1} φ (σ^j x)`. -/
def birkhoffSum {A : Type} (φ : (ℤ → A) → ℝ) (L : ℕ) (x : ℤ → A) : ℝ :=
  (Finset.range L).sum (fun j => φ ((shift^[j]) x))

/-- Length-`L` cylinder partition sum of `φ` on a subshift `Y`. -/
noncomputable def partSum {A : Type} (φ : (ℤ → A) → ℝ) (Y : Set (ℤ → A)) (L : ℕ) : ℝ≥0∞ :=
  ∑' w : {w : List A // w.length = L ∧ IsAdmissibleWord Y w},
    ⨆ x : {x : ℤ → A // x ∈ Y ∧ wordAt x 0 L = w.1},
      ENNReal.ofReal (Real.exp (birkhoffSum φ L x.1))

/-- Topological pressure `P_φ(Y, σ)` of a subshift `Y`. -/
noncomputable def topPressure {A : Type} (φ : (ℤ → A) → ℝ) (Y : Set (ℤ → A)) : EReal :=
  Filter.limsup (fun L : ℕ => erealLog (partSum φ Y (L + 1)) / (((L + 1 : ℕ) : ℝ) : EReal))
    Filter.atTop

/-- Length-`L` periodic loop partition sum of `φ` at symbol `a ∈ A` on `Y`. -/
noncomputable def loopPartSum {A : Type} (φ : (ℤ → A) → ℝ) (Y : Set (ℤ → A))
    (a : A) (L : ℕ) : ℝ≥0∞ :=
  ∑' x : {x : ℤ → A // x ∈ Y ∧ (shift^[L]) x = x ∧ x 0 = a},
    ENNReal.ofReal (Real.exp (birkhoffSum φ L x.1))

/-- Gurevich pressure `P_φ(Y, σ)` of a countable shift `Y` (supremum over symbols `a` occurring in
`Y` of the exponential growth rate of `L`-periodic loop partition sums based at `a`). -/
noncomputable def gurevichPressure {A : Type} (φ : (ℤ → A) → ℝ) (Y : Set (ℤ → A)) : EReal :=
  ⨆ a : {a : A // ∃ x ∈ Y, x 0 = a},
    Filter.limsup
      (fun L : ℕ => erealLog (loopPartSum φ Y a.1 (L + 1)) / (((L + 1 : ℕ) : ℝ) : EReal))
      Filter.atTop

theorem main :
    ∀ (A : Type) [Countable A] [Infinite A] [TopologicalSpace A] [DiscreteTopology A]
      (X : Set (ℤ → A)) (F : ℕ → List A) (T : ℕ → List A × A) (φ : (ℤ → A) → ℝ),
      IsLocallyMarkovSubshift X F T →
      IsLocallyHolder φ →
      ∃ L : EReal,
        Filter.Tendsto (fun n : ℕ => topPressure φ (lowerShift T (n + 1)))
          Filter.atTop (nhds L) ∧
        Filter.Tendsto (fun n : ℕ => gurevichPressure φ (upperShift F (n + 1)))
          Filter.atTop (nhds L) := by
  sorry

end OMA.S_mo_187151
