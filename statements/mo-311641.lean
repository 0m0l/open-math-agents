import Mathlib

/-!
# Combinatorial region-halfplane incidence structures

Source: https://mathoverflow.net/questions/311641 (Mikhail Tikhomirov)
Credit: @QYshen-0521

The source asks for the exact or asymptotic number of bipartition-preserving
isomorphism classes, and how to recognize and reconstruct such graphs.
Here the proposed answer is a finite counting formula using order data at
line crossings, together with a polynomial-size test by real feasibility.

A region is identified by its strict signs. Each nonempty intersection of
open halfplanes is convex and is one region, hence no two graph columns
coincide. Removing column labels leaves a set of bit vectors, with row
permutations as the only remaining isomorphisms.

Enumerate the distinct tables decoded from the (2n)^(n²) arrays of
ranks and direction bits. For each table use the quadratic system
below, with line coefficients and pairwise crossings as real variables.
Count a feasible table only if its index is least among its row relabellings.
The indexing can be any injective numbering. This algorithm has no graph
isomorphism test and no test for existence of regions. The characterization
also gives a recognition test on labelled input that recovers the crossing
bits uniquely and keeps the same realizing lines. All real quantifiers in
the feasibility test are existential. The signs of the two crossing lines
can be filled in four ways, so computing the set of columns from a table
takes only polynomially many bit operations. For fewer than two lines every
column is possible and the crossing table is zero.
-/

namespace OMA.S_mo_311641

abbrev Pt := ℝ × ℝ
abbrev Line := ℝ × ℝ × ℝ
abbrev Lines (n : ℕ) := Fin n → Line
abbrev Column (n : ℕ) := Fin n → Bool
abbrev Table (n : ℕ) := Fin n → Fin n → Fin n → Bool

def val (l : Line) (p : Pt) : ℝ := l.1 * p.1 + l.2.1 * p.2 + l.2.2

def signOK (s : Bool) (z : ℝ) : Prop := if s then 0 < z else z < 0

def independent {n} (L : Lines n) : Prop :=
  (∀ i, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0) ∧
  ∀ i j, i ≠ j → (L i).1 * (L j).2.1 - (L j).1 * (L i).2.1 ≠ 0

def generic {n} (L : Lines n) : Prop :=
  independent L ∧ ∀ i j k, i ≠ j → k ≠ i → k ≠ j → ∀ p,
    val (L i) p = 0 → val (L j) p = 0 → val (L k) p ≠ 0

def regions {n} (L : Lines n) : Set (Column n) :=
  {v | ∃ p : Pt, ∀ i, signOK (v i) (val (L i) p)}

def isoClass {n} (S : Set (Column n)) : Set (Set (Column n)) :=
  {R | ∃ σ : Equiv.Perm (Fin n), ∀ v, v ∈ S ↔ v ∘ σ ∈ R}

noncomputable def I (n : ℕ) : ℕ :=
  {C | ∃ L : Lines n, generic L ∧ isoClass (regions L) = C}.ncard

/-- A quadratic system with three coefficients per line and two coordinates
per ordered pair. Repeated indices carry no data. -/
def test {n} (L : Lines n) (T : Table n) : Prop :=
  independent L ∧
    (∀ i j k, i = j ∨ k = i ∨ k = j → T i j k = false) ∧
    ∀ i j, i ≠ j → ∃ p : Pt, val (L i) p = 0 ∧ val (L j) p = 0 ∧
      ∀ k, k ≠ i → k ≠ j → signOK (T i j k) (val (L k) p)

def corners {n} (T : Table n) : Set (Column n) :=
  {v | n < 2 ∨ ∃ i j, i ≠ j ∧ ∀ k, k ≠ i → k ≠ j → v k = T i j k}

def permute {n} (T : Table n) (σ : Equiv.Perm (Fin n)) : Table n :=
  fun i j k => T (σ i) (σ j) (σ k)

/-- The first component orders crossings along a line. The second
records whether that coordinate increases into the chosen halfplane. -/
abbrev Code (n : ℕ) := Fin n → Fin n → Fin n × Bool

def decode {n} (r : Code n) : Table n := fun i j k =>
  if i = j ∨ k = i ∨ k = j then false
  else if (r i k).2 then decide ((r i k).1 < (r i j).1)
  else decide ((r i j).1 < (r i k).1)

noncomputable def countTables (n : ℕ) (index : Table n → ℕ) : ℕ :=
  {T | T ∈ Set.range decode ∧ (∃ L, test L T) ∧ ∀ σ, index T ≤ index (permute T σ)}.ncard

theorem main :
    (∀ n, I n ≤ (2*n)^(n^2)) ∧
    (∀ n (index : Table n → ℕ), Function.Injective index → I n = countTables n index) ∧
    (∀ (n m : ℕ) (G : Fin m → Column n) (L : Lines n),
      (generic L ∧ Function.Injective G ∧ Set.range G = regions L) ↔
      (Function.Injective G ∧ ∃ T, test L T ∧ Set.range G = corners T)) ∧
    (∀ n (L L' : Lines n) (T T' : Table n), test L T → test L' T' →
      corners T = corners T' → T = T') := by
  sorry

end OMA.S_mo_311641

