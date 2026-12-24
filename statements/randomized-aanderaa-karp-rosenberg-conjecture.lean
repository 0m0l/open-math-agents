import Mathlib

/-!
# Randomized Aanderaa–Karp–Rosenberg conjecture: Ω(n²) randomized query complexity of monotone graph properties

Source: https://arxiv.org/abs/2612.06110
Credit: @SkylerIreland

Let `f` be any nontrivial monotone graph property of `n`-vertex graphs, i.e. a Boolean function on
the `n choose 2` potential edges that is invariant under relabeling of vertices, monotone under edge
addition, and not identically `0` or `1`. The conjecture asserts that the bounded-error randomized
query complexity satisfies `R(f) = Ω(n²)`: every randomized algorithm that, by querying whether
individual edges are present, decides `f` with error probability at most `1/3` on every input,
must make `Ω(n²)` edge queries in the worst case; that is, there is an absolute constant `c > 0`
such that `R(f) ≥ c n²` for every `n ≥ 2` and every nontrivial monotone graph property `f` of
`n`-vertex graphs.

Graphs are simple graphs on `Fin n`. An algorithm that queries edges is a decision tree, and a
randomized algorithm is a probability distribution on finitely many decision trees (its random
choices). It makes at least `c n²` queries in the worst case when some tree of positive
probability makes that many queries on some input.
-/

namespace OMA.S_randomized_aanderaa_karp_rosenberg_conjecture

/-- A decision tree querying whether `u` and `v` are adjacent. -/
inductive DTree (n : ℕ) where
  | leaf (b : Bool) : DTree n
  | query (u v : Fin n) (no yes : DTree n) : DTree n

open Classical in
/-- The output of the tree on the graph `G`. -/
noncomputable def DTree.eval {n : ℕ} : DTree n → SimpleGraph (Fin n) → Bool
  | .leaf b, _ => b
  | .query u v no yes, G => if G.Adj u v then yes.eval G else no.eval G

open Classical in
/-- The number of queries the tree makes on the graph `G`. -/
noncomputable def DTree.cost {n : ℕ} : DTree n → SimpleGraph (Fin n) → ℕ
  | .leaf _, _ => 0
  | .query u v no yes, G => 1 + if G.Adj u v then yes.cost G else no.cost G

/-- `f` is a nontrivial monotone graph property. -/
def IsNontrivialMonotone {n : ℕ} (f : SimpleGraph (Fin n) → Bool) : Prop :=
  (∀ (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)), f (G.map σ.toEmbedding) = f G) ∧
    (∀ G H : SimpleGraph (Fin n), G ≤ H → f G = true → f H = true) ∧
      (∃ G, f G = true) ∧ ∃ G, f G = false

theorem main : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ f : SimpleGraph (Fin n) → Bool,
    IsNontrivialMonotone f → ∀ (k : ℕ) (w : Fin k → ℝ) (T : Fin k → DTree n),
      (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        (∀ G, ∑ i ∈ Finset.univ.filter (fun i => (T i).eval G ≠ f G), w i ≤ 1 / 3) →
          ∃ G, ∃ i, 0 < w i ∧ c * (n : ℝ) ^ 2 ≤ (T i).cost G := by
  sorry

end OMA.S_randomized_aanderaa_karp_rosenberg_conjecture
