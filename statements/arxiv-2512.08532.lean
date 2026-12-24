import Mathlib

/-!
# Bijection between bipartitions of n and reduced Lusztig symbols of rank n and defect 1

Source: https://arxiv.org/abs/2512.08532 ("A Lie-theoretic generalization of some Hilbert
schemes"), Example following `prop:jclasses` in the main `.tex` file.

Given a bipartition $(\lambda, \mu) \in P(2, n)$ written in nondecreasing order of positive
parts, pad the front of $\lambda$ or $\mu$ with zeros so that the resulting nondecreasing
sequences $(\lambda', \mu')$ satisfy $\ell(\lambda') = \ell(\mu') + 1$ with minimal padding
(specifically, pad $\lambda$ when $\ell(\lambda) \le \ell(\mu)$, and pad $\mu$ when
$\ell(\lambda) > \ell(\mu)$). Sending $(\lambda', \mu')$ to the pair of strictly increasing
rows $A_i = \lambda'_i + i$ ($0 \le i \le m$) and $B_j = \mu'_j + j$ ($0 \le j < m$) gives an
explicit bijection between $P(2, n)$ and reduced Lusztig symbols $(A, B)$ of rank $n$ and
defect $1$ (meaning $|A| = |B| + 1$, $A$ and $B$ strictly increasing in $\mathbb{N}$,
not both containing $0$, and $\sum A + \sum B = n + |B|^2$). In particular, for $n = 3$,
there are exactly $10$ bipartitions and $10$ reduced symbols.

Conventions: Positive nondecreasing partitions are modeled as `List ℕ` satisfying
`Pairwise (· ≤ ·)` and `∀ x ∈ xs, 0 < x`. The symbol rank equation is stated without
subtraction or division as `A.sum + B.sum = n + B.length * B.length`.

What is not stated: the geometric identification of torus-fixed points of $M_\theta(Q)$,
$0$-hearts / $0$-classes, and the correspondence with families in $\mathrm{Irr}(W)$.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2512_08532

/-- A bipartition `(lam, mu) ∈ P(2, n)`, with positive parts in nondecreasing order. -/
structure Bipartition (n : ℕ) where
  lam : List ℕ
  mu : List ℕ
  lam_sorted : lam.Pairwise (· ≤ ·)
  mu_sorted : mu.Pairwise (· ≤ ·)
  lam_pos : ∀ x ∈ lam, 0 < x
  mu_pos : ∀ x ∈ mu, 0 < x
  sum_eq : lam.sum + mu.sum = n

/-- A reduced Lusztig symbol `(A, B)` of rank `n` and defect `1`. -/
structure DefectOneSymbol (n : ℕ) where
  top : List ℕ
  bot : List ℕ
  top_sorted : top.Pairwise (· < ·)
  bot_sorted : bot.Pairwise (· < ·)
  len_eq : top.length = bot.length + 1
  reduced : ¬ (0 ∈ top ∧ 0 ∈ bot)
  rank_eq : top.sum + bot.sum = n + bot.length * bot.length

/-- Add index `i` to entry `i` of a list of natural numbers. -/
def encodeRow (xs : List ℕ) : List ℕ :=
  xs.mapIdx (fun i x => x + i)

/-- The explicit symbol map from `arxiv-2512.08532`: pad `lam` when `len(lam) ≤ len(mu)`,
else pad `mu`, then add index `i` to the `i`-th entry of each row. -/
def toSymbolRows {n : ℕ} (p : Bipartition n) : List ℕ × List ℕ :=
  if p.lam.length ≤ p.mu.length then
    (encodeRow (List.replicate (p.mu.length + 1 - p.lam.length) 0 ++ p.lam), encodeRow p.mu)
  else
    (encodeRow p.lam, encodeRow (List.replicate (p.lam.length - 1 - p.mu.length) 0 ++ p.mu))

theorem main :
    (∀ n : ℕ, ∃ f : Bipartition n → DefectOneSymbol n,
      (∀ p : Bipartition n, ((f p).top, (f p).bot) = toSymbolRows p) ∧
      Function.Bijective f) ∧
    (∃ e : Bipartition 3 ≃ Fin 10, True) ∧
    (∃ e : DefectOneSymbol 3 ≃ Fin 10, True) := by
  sorry

end OMA.S_arxiv_2512_08532
