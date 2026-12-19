import Mathlib

/-!
# Existence of certain sequences defined by matrices which are quasi-isometric to R^d

Source: https://mathoverflow.net/questions/74046
Credit: @sebastianbachmaier

The whole post (MathOverflow 74046, read through the public API on 30 November 2026, when it had
no answer) reads:
  Given a strictly positive integer $d$ and $k$ square-matrices $A_1,\dots,A_k$ of size $d$, we
  define $S(A_1,\dots,A_k)=\lbrace n^{1/d}A_1^nA_2^n\cdots A_k^nV\ \vert\ n\in \mathbb N\rbrace$
  where $V=(1,0,0,\dots,0)^t$.
  Given $d\geq 1$ does there always exist an integer $k$ and $k$ orthogonal matrices
  $A_1,\dots,A_k$ such that $S(A_1,\dots,A_k)$ is quasi-isometric to the Euclidean space $R^d$?
  (Quasi-isometry means simply that there exists a real number $B$ such that balls of radius $B$
  centered at all points of $S(A_1,\dots,A_k)$ cover $R^d$.)
  The answer is yes for $d=1,2$ with $k=1$ (take $A_1=-1$ for $d=1$ and a rotation of angle
  $2\pi/\tau$ where $\tau=(1+\sqrt{5})/2$ or any irrational number with bounded continued
  fractions developpement for $d=2$).
  $d=3$ is the first dimension where I am not sure of the answer. ($k=1$ is clearly impossible
  for $d\geq 3$.)

What is stated: the affirmative answer for every d >= 1: there are a natural number k, real
orthogonal d × d matrices A_1, ..., A_k and a real number B such that every point x of R^d is at
Euclidean distance at most B from some point n^(1/d) A_1^n A_2^n ... A_k^n V with n a natural
number.

Reading choices:
* Quasi-isometric is taken exactly in the sense that the post defines in its parenthesis: the
  balls of radius B centered at the points of S cover R^d.
* Balls are closed and distances Euclidean: `eucDist x y` is the square root of the sum of the
  squares of the coordinate differences. Since B is existential, open balls give an equivalent
  statement.
* The product is A_1^n A_2^n ... A_k^n in this order, each matrix raised to the n-th power:
  `(List.ofFn fun j => A j ^ n).prod`, where the product of a list [a_1, ..., a_k] is
  a_1 * ... * a_k. It acts on the column vector V by `Matrix.mulVec`.
* V = (1, 0, ..., 0)^t is the vector with coordinate 1 at the index 0 and 0 elsewhere.
* n ranges over all natural numbers, 0 included; one more or one fewer point does not change
  the truth of the statement, since B is existential. The scalar n^(1/d) is the real power
  `(n : ℝ) ^ ((1 : ℝ) / d)`.
* Orthogonal matrices are the elements of `Matrix.orthogonalGroup (Fin d) ℝ` (real matrices A
  with A * Aᵀ = 1 and Aᵀ * A = 1).
* 'An integer k' is a natural number k; k = 0 is allowed (empty product, the identity), which
  never helps: then S lies on a ray.

Not known to me whether the statement is true for d >= 3; the post settles d = 1 and d = 2.
-/

namespace OMA.S_mo_74046

/-- The Euclidean distance between two points of `ℝ^d`, given by their coordinates. -/
noncomputable def eucDist {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i, (x i - y i) ^ 2)

/-- The vector `V = (1, 0, ..., 0)ᵗ` of `ℝ^d`. -/
def V (d : ℕ) : Fin d → ℝ := fun i => if i.val = 0 then 1 else 0

/-- The `n`-th point `n^(1/d) A_1^n A_2^n ⋯ A_k^n V` of the set `S(A_1, ..., A_k)`. -/
noncomputable def point {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) : Fin d → ℝ :=
  ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (List.ofFn fun j => A j ^ n).prod.mulVec (V d)

/-- For every `d ≥ 1` there are `k` and orthogonal `d × d` matrices `A_1, ..., A_k` such that,
for some real `B`, the balls of radius `B` centered at the points
`n^(1/d) A_1^n ⋯ A_k^n V`, `n ∈ ℕ`, cover `ℝ^d`. -/
theorem main :
    ∀ d : ℕ, 1 ≤ d →
      ∃ (k : ℕ) (A : Fin k → Matrix (Fin d) (Fin d) ℝ),
        (∀ j, A j ∈ Matrix.orthogonalGroup (Fin d) ℝ) ∧
        ∃ B : ℝ, ∀ x : Fin d → ℝ, ∃ n : ℕ, eucDist x (point A n) ≤ B := by
  sorry

end OMA.S_mo_74046
