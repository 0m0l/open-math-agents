import Mathlib

/-!
# Basis pursuit algorithms for exponentially large matrices?

Source: https://mathoverflow.net/questions/359378
Credit: @sturdy4days

The question by user1576720 (CC BY-SA) displays the ℓ₀ objective over real vectors.
There is no structural or distributional promise on the matrix. We consider worst-case
guarantees with explicit entries. Since "efficient" has no specified cost model, we give
concrete bounds in terms of both the row count m and the column count n.

* For arbitrary dimensions, test independent column sets for spanning the target in
  order of size. The first success gives an optimum by solving the small linear system.
  At n = Θ(2^m) the test count is quasipolynomial in n. No success means infeasibility.
* The entry-query obstruction uses n = 2^m. On a fixed feasible instance of optimum m,
  any set of fewer than q queried entries admits an indistinguishable feasible instance
  of optimum at most s (predicate Needs). Thus a guaranteed feasible algorithm with
  approximation ratio strictly below m/s must read at least q entries, even adaptively.
* For exact computation we exhibit a finite reduction from subset sum on 2k² items
  to m = 2k+1 rows and exactly 2^m columns, with an optimum of m−1 or m. The entries
  are positive and there is always a nonnegative optimizer, even allowing signed competitors.
  The formal claim is the reduction itself and uses no complexity hypothesis.
-/

namespace OMA.S_mo_359378
noncomputable section
open Finset Matrix
open scoped Classical

def support {V : Type} [Fintype V] (x : V → ℝ) : Finset V :=
  univ.filter fun j => x j ≠ 0

def Best {I V : Type} [Fintype V] (A : Matrix I V ℝ) (y : I → ℝ) (s : ℕ) : Prop :=
  (∃ x, A *ᵥ x = y ∧ (support x).card = s) ∧
    ∀ x, A *ᵥ x = y → s ≤ (support x).card

def tests (I V : Type) [Fintype I] [Fintype V] : Finset (Finset V) :=
  univ.filter (fun S => S.card ≤ Fintype.card I)

def passes {I V : Type} (A : Matrix I V ℝ) (y : I → ℝ) (S : Finset V) : Prop :=
  LinearIndepOn ℝ A.col (S : Set V) ∧ y ∈ Submodule.span ℝ (A.col '' (S : Set V))

def Needs {I V : Type} [Fintype V] (A : Matrix I V ℝ) (y : I → ℝ) (s q : ℕ) : Prop :=
  ∀ Q : Finset (I × V), Q.card < q → ∃ (B : Matrix I V ℝ) (x : V → ℝ),
    (∀ i j, 1 ≤ B i j ∧ B i j ≤ 3) ∧ (∀ p ∈ Q, B p.1 p.2 = A p.1 p.2) ∧
    B *ᵥ x = y ∧ (support x).card ≤ s

abbrev ProbeCols (k : ℕ) := Fin k ⊕ Fin (2^(k+1)-k)

/-- A list of 2k² nonnegative integers, arranged in 2k blocks of k items. -/
abbrev Items (k : ℕ) := Fin (2*k) → Fin k → ℕ

def SubsetYes {k : ℕ} (a : Items k) (T : ℕ) : Prop :=
  ∃ S : Fin (2*k) → Finset (Fin k), (∑ i, ∑ j ∈ S i, a i j) = T

/-- One column per block and subset, plus padding. -/
abbrev Col (k : ℕ) := (Fin (2*k) × Finset (Fin k)) ⊕ Fin (2^(2*k+1) - 2*k*2^k)

def group {k : ℕ} (o : Fin (2*k)) : Col k → Fin (2*k) :=
  Sum.elim Prod.fst (fun _ => o)

def payload {k : ℕ} (a : Items k) (T : ℕ) : Col k → ℕ :=
  Sum.elim (fun p => ∑ j ∈ p.2, a p.1 j) (fun _ => T+1)

/-- The row indexed by none carries the subset sums. Each entry is shifted by M+1. -/
def encoded {k : ℕ} (a : Items k) (T M : ℕ) (o : Fin (2*k)) :
    Matrix (Option (Fin (2*k))) (Col k) ℝ :=
  Matrix.of fun r c => (M:ℝ) + 1 + match r with
    | some i => if group o c = i then 1 else 0
    | none => (payload a T c : ℝ)

def target (k T M : ℕ) (r : Option (Fin (2*k))) : ℝ :=
  (2*(k:ℝ))*((M:ℝ)+1) + match r with
    | some _ => 1
    | none => (T:ℝ)

theorem main :
    (∀ {I V : Type} [Fintype I] [Fintype V] (A : Matrix I V ℝ) (y : I → ℝ),
    (tests I V).card ≤ (Fintype.card V + 1)^Fintype.card I ∧
    (∀ s : ℕ, (∃ x, A *ᵥ x = y ∧ (support x).card ≤ s) ↔
      ∃ S ∈ tests I V, passes A y S ∧ S.card ≤ s) ∧
    (∀ s : ℕ, Best A y s → s ≤ Fintype.card I ∧
      ∀ x, A *ᵥ x = y → (support x).card = s → LinearIndepOn ℝ A.col (support x : Set V)) ∧
    (∀ x, A *ᵥ x = y → ∃ s, Best A y s)) ∧
    (∀ (k : ℕ) (hk : 2 ≤ k),
    ∃ (A : Matrix (Option (Fin k)) (ProbeCols k) ℝ) (y : Option (Fin k) → ℝ),
      Fintype.card (ProbeCols k) = 2^(k+1) ∧
      (∀ i j, 1 ≤ A i j ∧ A i j ≤ 3) ∧ Best A y (k+1) ∧
      Needs A y 2 (k*(2^(k+1)-k)) ∧ Needs A y 1 (2^(k+1)-k)) ∧
    (∀ {k : ℕ} (a : Items k) (T M : ℕ) (o : Fin (2*k)),
    let A := encoded a T M o
    let y := target k T M
    let s := if SubsetYes a T then 2*k else 2*k+1
    Fintype.card (Col k) = 2^(2*k+1) ∧
    (∀ i j, (M:ℝ)+1 ≤ A i j) ∧ (∀ i, 0 < y i) ∧
    (∀ x, A *ᵥ x = y → ∑ j, x j = 2*(k:ℝ)) ∧ Best A y s ∧
    (∃ x, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = y ∧ (support x).card = s)) := by
  sorry

end
end OMA.S_mo_359378
