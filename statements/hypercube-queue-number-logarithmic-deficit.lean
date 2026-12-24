import Mathlib

/-!
# Logarithmic deficit in the queue number of the binary hypercube

Source: https://spupyrev.github.io/layoutproblems.html#queue-number-of-hypercubes (Open Problems
in Linear Graph Layouts, section Queue Numbers, problem Queue Number of Hypercubes; asked in
Gregor, Škrekovski and Vukašinović, Queue Layouts of Hypercubes, SIAM J. Discrete Math. 2012)

Definitions given by the source. All graphs are finite and simple. The n-dimensional hypercube
Q_n has vertex set {0,1}^n, two vertices being adjacent if and only if their binary strings
differ in exactly one coordinate. For a vertex order ≺, independent edges uv and xy nest if one
interval contains the other, for example u ≺ x ≺ y ≺ v. A k-queue layout of a graph G is a vertex
order and a partition of the edges of G into k nonnesting sets; the queue number qn(G) is the
minimum such k.

Problem (source): determine qn(Q_n). In particular, does there exist a constant c such that
qn(Q_n) ≥ n - c log n for every sufficiently large n?

The Left to Solve statement of the same question: do there exist a real constant C > 0 and an
integer N ≥ 2 such that qn(Q_n) ≥ n - C log₂ n for every n ≥ N? (Known: qn(Q_n) ≥ (1/2 - o(1)) n,
and Gregor, Škrekovski and Vukašinović give a layout of Q_n with n - ⌊log₂ n⌋ queues.)

Conventions:
- Yes/no question: `main` states the positive answer, the existence that is asked about. The
  source conjectures neither answer.
- `main` uses the Left to Solve form, which is equivalent to the source form: the base of the
  logarithm only rescales the constant, a constant c ≤ 0 can be replaced by C = 1 because
  log n ≥ 0 for n ≥ 1, and a threshold for sufficiently large n can always be raised to N ≥ 2.
  The logarithm is `Real.logb 2`, only evaluated at n ≥ 2, where it is positive.
- Q_n is `hypercube n`, a `SimpleGraph` on `Fin n → Fin 2`, with x adjacent to y iff
  `hammingDist x y = 1` (Mathlib's Hamming distance: the number of coordinates where x and y
  differ).
- The total vertex order is given by an injective numbering `f : V → ℕ`, with u ≺ v iff
  `f u < f v`; every total order of a finite vertex set arises this way.
- The partition of the edges into k classes is a map `col : G.edgeSet → Fin k` from the edge set
  to k labels. Classes may be empty, which does not change the least k.
- Nesting is strict: one class may not contain both edges a d and b c with a ≺ b ≺ c ≺ d, so the
  four endpoints are distinct, and edges sharing an endpoint never nest (this is the queue
  number, not the strict queue number).
- `queueNumber G` is the infimum (`sInf` in ℕ) of the k admitting a k-queue layout. For a finite
  graph this set contains the number of edges (one edge per class), so the infimum is attained
  and is the minimum of the source.
- The inequality is stated in ℝ, so n - C log₂ n is real subtraction.

Not stated here: the exact determination of qn(Q_n), the first sentence of the source problem.

Credit: @cenyejinxi
-/

namespace OMA.S_hypercube_queue_number_logarithmic_deficit

/-- The `n`-dimensional hypercube `Q_n`: vertex set `{0,1}^n`, written `Fin n → Fin 2`, two
binary strings being adjacent iff they differ in exactly one coordinate (Hamming distance `1`). -/
def hypercube (n : ℕ) : SimpleGraph (Fin n → Fin 2) where
  Adj x y := hammingDist x y = 1
  symm.symm x y h := (hammingDist_comm y x).trans h
  loopless.irrefl x h := by simp at h

/-- `G` has a `k`-queue layout: a total vertex order, given by an injective numbering `f`
(`u` precedes `v` iff `f u < f v`), and an assignment `col` of each edge to one of `k` classes,
such that no class contains two nested edges `a d` and `b c` with `a < b < c < d`. -/
def HasQueueLayout {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : V → ℕ, Function.Injective f ∧ ∃ col : G.edgeSet → Fin k,
    ∀ a b c d : V, ∀ (had : G.Adj a d) (hbc : G.Adj b c),
      f a < f b → f b < f c → f c < f d →
        col ⟨s(a, d), had⟩ ≠ col ⟨s(b, c), hbc⟩

/-- The queue number `qn(G)`: the least `k` such that `G` has a `k`-queue layout. -/
noncomputable def queueNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | HasQueueLayout G k}

theorem main :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      (n : ℝ) - C * Real.logb 2 n ≤ (queueNumber (hypercube n) : ℝ) := by
  sorry

end OMA.S_hypercube_queue_number_logarithmic_deficit
