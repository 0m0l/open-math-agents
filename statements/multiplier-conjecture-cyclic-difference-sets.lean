import Mathlib

/-!
# Hall–Ryser multiplier conjecture for cyclic difference sets

Source: https://arxiv.org/abs/2612.09665 (the Multiplier Conjecture of Section 1, in its cyclic
case: the paper refutes the abelian version with noncyclic counterexamples and states that the
conjecture remains open for cyclic groups)

Let $v > k > \lambda \ge 0$ be integers. A $(v,k,\lambda)$ difference set in the cyclic group
$\mathbb Z/v\mathbb Z$ is a $k$-element subset $D \subseteq \mathbb Z/v\mathbb Z$ such that every
nonzero residue $d$ can be written as $d = a - b$ with $a, b \in D$ in exactly $\lambda$ ways.
Its order is $n = k - \lambda$. An integer $t$ coprime to $v$ is a multiplier of $D$ if
$tD = \{td : d \in D\}$ equals a translate $D + g$ for some $g \in \mathbb Z/v\mathbb Z$.

Multiplier Conjecture, cyclic case (Hall and Ryser, 1951). If $D$ is a $(v,k,\lambda)$ difference
set in $\mathbb Z/v\mathbb Z$ and $p$ is a prime with $p \mid n$ and $p \nmid v$, then $p$ is a
multiplier of $D$.

In the paper's group ring form, $D$ is a $0/1$ element of $\mathbb Z[G]$ with
$D D^{(-1)} = n + \lambda G$, and $t$ is a multiplier when the image $D^{(t)}$ of $D$ under
$g \mapsto tg$ is a translate of $D$; for $G = \mathbb Z/v\mathbb Z$ this is the same notion.

Conventions:
- $v, k, \lambda$ are natural numbers `v k lam : ℕ` (`λ` is a Lean keyword). The range
  $v > k > \lambda \ge 0$ is the pair of hypotheses `lam < k` and `k < v`; they force $v \ge 2$,
  so `ZMod v` is the finite cyclic group $\mathbb Z/v\mathbb Z$, and every cyclic group of order
  $v$ is isomorphic to it. The paper assumes $0 < k < v$ instead; for difference sets this is the
  same range, because $k(k-1) = \lambda(v-1)$ forces $\lambda < k$.
- A subset of $\mathbb Z/v\mathbb Z$ is a `Finset (ZMod v)`. The ways of writing $d = a - b$ are
  the ordered pairs $(a, b) \in D \times D$ with $a - b = d$, the coefficient of $d$ in
  $D D^{(-1)}$.
- The order $n$ is the natural subtraction `k - lam`, exact because `lam < k`.
- A prime is `Nat.Prime p`; it is cast to an integer for `IsMultiplier`.
- `IsMultiplier D t` takes an integer `t`, requires `Int.gcd t v = 1`, and asks for some
  `g : ZMod v` such that the image of `D` under `x ↦ t * x` equals the image of `D` under
  `x ↦ x + g`. For a prime `p` with `¬ p ∣ v` the coprimality part holds automatically.

Not stated here: the general abelian Multiplier Conjecture (refuted in the paper, Theorem 2.1)
and the paper's Torsion Multiplier Conjecture 7.1.

Credit: @cenyejinxi
-/

namespace OMA.S_multiplier_conjecture_cyclic_difference_sets

/-- `D` is a `(v, k, lam)` difference set in `ZMod v`: a `k`-element subset such that every
nonzero residue `d` equals `a - b` for exactly `lam` ordered pairs `(a, b)` of elements of `D`. -/
def IsDifferenceSet (v k lam : ℕ) (D : Finset (ZMod v)) : Prop :=
  D.card = k ∧
    ∀ d : ZMod v, d ≠ 0 → ((D ×ˢ D).filter (fun ab => ab.1 - ab.2 = d)).card = lam

/-- An integer `t` coprime to `v` is a multiplier of `D` when `t D = {t d : d ∈ D}` equals a
translate `D + g` for some `g : ZMod v`. -/
def IsMultiplier {v : ℕ} (D : Finset (ZMod v)) (t : ℤ) : Prop :=
  Int.gcd t v = 1 ∧
    ∃ g : ZMod v, D.image (fun d => (t : ZMod v) * d) = D.image (fun d => d + g)

theorem main :
    ∀ (v k lam : ℕ), lam < k → k < v →
      ∀ D : Finset (ZMod v), IsDifferenceSet v k lam D →
        ∀ p : ℕ, p.Prime → p ∣ k - lam → ¬ p ∣ v → IsMultiplier D (p : ℤ) := by
  sorry

end OMA.S_multiplier_conjecture_cyclic_difference_sets
