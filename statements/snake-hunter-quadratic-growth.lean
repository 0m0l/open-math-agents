import Mathlib

/-!
# Does the Snake and the Hunter have quadratic value on square grids?

Source: https://mathoverflow.net/questions/244949/a-combinatorial-game-the-snake-and-the-hunter#comment603880_244949
Credit: @SkylerIreland

Do there exist a constant `c > 0` and an integer `n₀ ≥ 2` such that `s(n) ≥ c n²` for every
`n ≥ n₀`? The game on the `n × n` grid (`n ≥ 2`): vertices are the grid points, two points are
adjacent if they differ by one in exactly one coordinate and agree in the other. The snake chooses
an edge as the initial path. The hunter moves next, then the players alternate. On each turn the
mover must extend one endpoint of the current path by one edge to a point not on the path. Play
ends when neither endpoint can be extended. The snake maximizes and the hunter minimizes the final
number of edges; `s(n)` is the value under optimal play.

The path is the list of its vertices in order, its endpoints being the first and the last. The game
is finite, so `s(n) ≥ c n²` says that for some integer `k ≥ c n²` the snake has an initial edge and
a strategy after which the final path has at least `k` edges whatever the hunter does; `Forces`
is that property, defined by backward induction.
-/

namespace OMA.S_snake_hunter_quadratic_growth

/-- Two grid points are adjacent: they differ by one in exactly one coordinate. -/
def Adj {n : ℕ} (a b : Fin n × Fin n) : Prop :=
  (a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)) ∨
    (a.2 = b.2 ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val))

/-- A move extends the path `p` at one endpoint by an adjacent point not on it. -/
def Move {n : ℕ} (p q : List (Fin n × Fin n)) : Prop :=
  ∃ v, v ∉ p ∧ ((∃ h, p.head? = some h ∧ Adj h v ∧ q = v :: p) ∨
    (∃ l, p.getLast? = some l ∧ Adj l v ∧ q = p ++ [v]))

/-- From the path `p`, with the snake to move if `s` and the hunter otherwise, the snake can make
the final path have at least `k` edges. -/
inductive Forces (n k : ℕ) : List (Fin n × Fin n) → Bool → Prop
  | stop (p : List (Fin n × Fin n)) (s : Bool) :
      (∀ q, ¬ Move p q) → k + 1 ≤ p.length → Forces n k p s
  | snake (p q : List (Fin n × Fin n)) : Move p q → Forces n k q false → Forces n k p true
  | hunter (p : List (Fin n × Fin n)) :
      (∃ q, Move p q) → (∀ q, Move p q → Forces n k q true) → Forces n k p false

theorem main : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
    ∃ k : ℕ, c * (n : ℝ) ^ 2 ≤ k ∧ ∃ a b : Fin n × Fin n, Adj a b ∧ Forces n k [a, b] false := by
  sorry

end OMA.S_snake_hunter_quadratic_growth
