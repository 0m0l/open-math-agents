import Mathlib

/-!
# Is there any faster bracketing root-finding algorithm?

Source: https://mathoverflow.net/questions/515636
Question by Ned (CC BY-SA). Credit: @sturdy4days

The linked benchmark compares evaluation counts. The question does not specify a
probability law, cost model or accuracy. We give an exact average-cost tradeoff
under a finite prior on the location of the crossing, robust to unknown function
shape. The bounds do not predict timings on any particular collection of functions.

Normalize by translating and scaling to a bracket [0,N] with required width at most
one. Assume the initial signs are given, reversing the function if necessary and
handling a zero at the left endpoint immediately. Solvers may use exact real values.
They must maintain their guarantees of correctness and a hard evaluation cap on all
continuous bracket inputs, including multiple crossings. Only the average uses a
prior, with cell i meaning negative grid values through i and nonnegative grid
values thereafter. For probability weights, the weighted total is the mean.

The optimal achievable bound is exactly the one for ordered binary threshold trees,
where a split at k asks if i < k. The lower bound works simultaneously
for any finite family of solvers, even on strictly
increasing functions. On 2^k cells the sharp robust uniform mean
is k, and cap k leaves no room for any robust gain. With mass
1−δ on cell zero a different solver has mean at most 1+δk and cap k+1.
-/

namespace OMA.S_mo_515636

noncomputable section
open Finset
open scoped Classical

inductive Tree where
  | leaf (i : ℕ)
  | split (k : ℕ) (l r : Tree)

def Tree.idx : Tree → ℕ → ℕ
  | .leaf i, _ => i
  | .split k l r, i => if i < k then l.idx i else r.idx i

def Tree.cost : Tree → ℕ → ℕ
  | .leaf _, _ => 0
  | .split k l r, i => (if i < k then l.cost i else r.cost i) + 1

def Tree.Valid (T : Tree) (N : ℕ) : Prop := ∀ i < N, T.idx i = i

/-- Adaptive solvers with exact real values and finitely many evaluations on every
branch. A leaf returns the final bracket. -/
inductive Alg where
  | done (a b : ℝ)
  | ask (t : ℝ) (next : ℝ → Alg)

def Alg.out : Alg → (ℝ → ℝ) → ℝ × ℝ
  | .done a b, _ => (a,b)
  | .ask t next, f => (next (f t)).out f

def Alg.cost : Alg → (ℝ → ℝ) → ℕ
  | .done _ _, _ => 0
  | .ask t next, f => (next (f t)).cost f + 1

def Input (N : ℕ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Icc 0 N) ∧ f 0 < 0 ∧ 0 ≤ f N

def Solves (N : ℕ) (f : ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ N ∧ p.2 - p.1 ≤ 1 ∧ f p.1 ≤ 0 ∧ 0 ≤ f p.2

def Alg.Correct (A : Alg) (N : ℕ) : Prop :=
  ∀ f, Input N f → Solves N f (A.out f)

/-- A single sign transition on the integer grid. Inside cells the function may
oscillate. In particular every strictly increasing input belongs to a cell. -/
def Cell (N i : ℕ) (f : ℝ → ℝ) : Prop :=
  Input N f ∧ ∀ j : ℕ, j ≤ N → (0 ≤ f j ↔ i < j)

/-- A finite prior with nonnegative weights w, evaluation cap H and
weighted total B. The cap and validity must hold even outside the prior. -/
def Robust (N H : ℕ) (w : ℕ → ℝ) (B : ℝ) : Prop :=
  ∃ A : Alg, A.Correct N ∧ (∀ f, Input N f → A.cost f ≤ H) ∧
    ∀ F : ℕ → ℝ → ℝ, (∀ i < N, Cell N i (F i)) →
      (∑ i ∈ range N, w i * (A.cost (F i) : ℝ)) ≤ B

def TreeBound (N H : ℕ) (w : ℕ → ℝ) (B : ℝ) : Prop :=
  ∃ T : Tree, T.Valid N ∧ (∀ i < N, T.cost i ≤ H) ∧
    (∑ i ∈ range N, w i * (T.cost i : ℝ)) ≤ B

theorem main :
    (∀ (N H : ℕ) (w : ℕ → ℝ) (B : ℝ), 0 < N → (∀ i < N, 0 ≤ w i) →
      (Robust N H w B ↔ TreeBound N H w B)) ∧
    (∀ (N : ℕ) {J : Type} [Fintype J] (A : J → Alg), (∀ j, (A j).Correct N) →
      ∃ (T : J → Tree) (F : ℕ → ℝ → ℝ), (∀ j, (T j).Valid N) ∧
        ∀ i < N, Cell N i (F i) ∧ StrictMono (F i) ∧
          ∀ j, (A j).cost (F i) = (T j).cost i) ∧
    (∀ k : ℕ, ∃ A : Alg, A.Correct (2^k) ∧
      ∀ f, Input (2^k) f → A.cost f = k) ∧
    (∀ (k : ℕ) (A : Alg), A.Correct (2^k) →
      ∃ F : ℕ → ℝ → ℝ, (∀ i < 2^k, Cell (2^k) i (F i) ∧ StrictMono (F i)) ∧
        2^k * k ≤ ∑ i ∈ range (2^k), A.cost (F i)) ∧
    (∀ (k : ℕ) (A : Alg), A.Correct (2^k) → (∀ f, Input (2^k) f → A.cost f ≤ k) →
      ∀ i < 2^k, ∃ f, Cell (2^k) i f ∧ StrictMono f ∧ A.cost f = k) ∧
    (∀ (k : ℕ) (w : ℕ → ℝ), (∀ i < 2^k, 0 ≤ w i) → (∑ i ∈ range (2^k), w i) = 1 →
      Robust (2^k) (k+1) w (1+(1-w 0)*k)) ∧
    (∀ k : ℕ, ∃ A : Alg, A.Correct (2^k) ∧
      (∀ f, Input (2^k) f → A.cost f ≤ k+1) ∧
      (∀ f, Cell (2^k) 0 f → A.cost f = 1)) := by
  sorry

end
end OMA.S_mo_515636
