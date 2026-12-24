import Mathlib

/-!
# A quasipolynomial bound for triangle removal

Source: https://vaclavrozhon.github.io/TCS500/
Reference: J. Fox, "A new proof of the graph removal lemma", Ann. of Math. 174 (2011), 561–579;
O. Goldreich, "Introduction to Property Testing" (https://www.wisdom.weizmann.ac.il/~oded/PDF/pt-v3.pdf).
Credit: @sbkoth

Open problem: is there a constant `C > 0` such that for every `n : ℕ`, every `ε ∈ (0, 1/2)`,
and every `n`-vertex simple graph `G` that is `ε`-far from triangle-free (every triangle-free
subgraph obtained by deleting edges requires deleting at least `ε n²` edges), `G` contains at
least `n³ · exp(-C · (log(1/ε))²)` triangles?

Conventions:
* Graphs use Mathlib's `SimpleGraph (Fin n)`.
* `FarFromTriangleFree G ε` requires every edge set `F : Finset (Sym2 (Fin n))` whose removal
  makes `G` triangle-free to satisfy `ε * n² ≤ F.card`. (Deleting at most `ε n²` vs.
  `ε * C(n, 2)` edges differs by a constant factor absorbed into `C` for `ε ∈ (0, 1/2)`,
  and by Mantel's theorem no graph is `ε`-far for `ε ≥ 1/4`.)
* `triangleCount G` counts ordered triples `(u, v, w)` with `u < v < w`, so each unordered
  triangle is counted exactly once.
* `main` states the affirmative answer; a proof of either `main` or its negation resolves the
  problem.
-/

namespace OMA.S_g_triangle_removal_quasipolynomial

open Classical in
/-- A simple graph `G` is triangle-free if no three vertices are pairwise adjacent. -/
def IsTriangleFree {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u v w : Fin n, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)

/-- `G` is `ε`-far from triangle-free if making it triangle-free requires deleting at least
`ε * n²` edges. -/
def FarFromTriangleFree {n : ℕ} (G : SimpleGraph (Fin n)) (ε : ℝ) : Prop :=
  ∀ F : Finset (Sym2 (Fin n)),
    IsTriangleFree (G.deleteEdges (F : Set (Sym2 (Fin n)))) →
    ε * (n : ℝ) ^ 2 ≤ (F.card : ℝ)

open Classical in
/-- Number of unordered triangles in `G`, counted via strictly increasing triples
`u < v < w`. -/
noncomputable def triangleCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n × Fin n)).filter (fun t =>
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
    G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2)).card

/-- Does there exist a constant `C > 0` giving a quasipolynomial triangle removal bound
`n³ · exp(-C · (log(1/ε))²)`? (A proof of either this statement or its negation resolves the
problem.) -/
theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (ε : ℝ), 0 < ε → ε < 1 / 2 →
        ∀ G : SimpleGraph (Fin n),
          FarFromTriangleFree G ε →
          (n : ℝ) ^ 3 * Real.exp (-C * (Real.log (1 / ε)) ^ 2) ≤ (triangleCount G : ℝ) := by
  sorry

end OMA.S_g_triangle_removal_quasipolynomial
