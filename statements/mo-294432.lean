import Mathlib.Computability.RE
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Order.Minimal

/-!
# Decidability boundaries for families of quadratic Diophantine systems

Source: https://mathoverflow.net/questions/294432
Credit: @Cameron-Lyons

The question asks about the dependence on sets T of triples (p,q,n), in
particular the smallest undecidable and largest decidable sets. We take
inclusion as the order on sets, and use the promise convention. A single
total algorithm must be correct on inputs with shape in T. It need not
recognize membership in T. This allows arbitrary T as in the post.

The first two conclusions characterize both inclusion boundaries for
arbitrary T. The third gives a uniform decision criterion for every family
with a variable bound, even with unbounded equation counts. The last
conclusion gives explicit cutoffs for the singletons needed in that test.
The results are structural. They do not assert a numerical value for
the first undecidable number of variables.

Linear and quadratic mean degree at most one and two, respectively,
with constant terms allowed. Rows are ordered and may repeat. The trivial
all-zero system is assigned the answer yes. Allowing zero rows is the
usual padding convention. At fixed shape, for systems with at least one
nonzero equation, one may instead pad a nonempty block by repetition.
-/

namespace OMA.S_mo_294432

abbrev Shape := ℕ × ℕ × ℕ
abbrev Rows := List (List ℕ)
abbrev Input := ℕ × Rows × Rows

def shape (z : Input) : Shape := (z.2.1.length, z.2.2.length, z.1)

/-- Pairs of consecutive natural numbers encode a signed coefficient by
subtraction. Missing entries are zero. Every integer array occurs. -/
def coeff (n d : ℕ) (r : List ℕ) (i : Fin (n+1) × Fin (d+1)) : ℚ :=
  let j := 2 * (i.1.val * (d + 1) + i.2.val)
  (r.getD j 0 : ℚ) - (r.getD (j + 1) 0 : ℚ)

/-- The zeroth coordinate is the constant 1. The other coordinates are
the n integer unknowns, with no values past n used in either block. -/
def coord (x : ℕ → ℤ) (i : ℕ) : ℚ := if i = 0 then 1 else (x i : ℚ)

def vanishes (n d : ℕ) (L : Rows) (x : ℕ → ℤ) : Prop :=
  ∀ r ∈ L, ∑ i : Fin (n+1) × Fin (d+1),
    coeff n d r i * (coord x i.1.val * coord x i.2.val) = 0

def hasRoot (z : Input) : Prop :=
  ∃ x, vanishes z.1 0 z.2.1 x ∧ vanishes z.1 z.1 z.2.2 x

def CanDecide (T : Set Shape) : Prop :=
  ∃ f : Input → Bool, Computable f ∧ ∀ z, shape z ∈ T → (f z = true ↔ hasRoot z)

def profile (s : Shape) : Shape :=
  let m := s.2.2 + 1
  (min s.1 m, min s.2.1 (m * m), s.2.2)

theorem main :
    (∀ T : Set Shape, Minimal (fun U => ¬ CanDecide U) T ↔
      ∃ s : Shape, T = {s} ∧ ¬ CanDecide {s}) ∧
    (∀ T : Set Shape, Maximal CanDecide T ↔
      CanDecide T ∧ T = {s | CanDecide {s}}) ∧
    (∀ (T : Set Shape) (B : ℕ), (∀ s ∈ T, s.2.2 ≤ B) →
      (CanDecide T ↔ ∀ s ∈ T, CanDecide {profile s})) ∧
    (∀ s : Shape, CanDecide {s} ↔ CanDecide {profile s}) := by
  sorry

end OMA.S_mo_294432
