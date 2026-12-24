import Mathlib

/-!
# Uniform extremal conjecture for $r$-wise $t$-intersecting families

Source: https://arxiv.org/abs/2612.29659 (Yulai Ma, The Erdős–Frankl conjecture on multiple
intersections in the Boolean cube, v1: the conjecture of Frankl on uniform families stated in
Section 1 between Theorems 1.1 and 1.2, citing Frankl–Tokushige Conjecture 1.1 and Frankl–Wang
Conjecture 1.2; the paper itself has no numbered conjecture)

Write $[n] = \{1, 2, \dots, n\}$ and let $\binom{[n]}{k}$ be the family of all $k$-element
subsets of $[n]$. A family $\mathcal F \subseteq \binom{[n]}{k}$ is $r$-wise $t$-intersecting if
$|F_1 \cap F_2 \cap \cdots \cap F_r| \ge t$ for every choice of $r$ members
$F_1, \dots, F_r \in \mathcal F$ (repetitions allowed). For an integer $i$ with
$0 \le i \le \min\{k - t, \lfloor (n - t)/r \rfloor\}$ and a fixed $(t + ri)$-subset
$M \subseteq [n]$ put
$\mathcal H_i(M) = \{A \in \binom{[n]}{k} : |M \setminus A| \le i\}$
(the paper writes $\mathcal B_i^{(k)}(M)$); it is $r$-wise $t$-intersecting, since $r$ of its
members together miss at most $ri$ elements of $M$.

Conjecture (Frankl, uniform $r$-wise $t$-intersection conjecture). For all integers $r \ge 3$
and $1 \le t \le k \le (r-1)n/r$, every $r$-wise $t$-intersecting family
$\mathcal F \subseteq \binom{[n]}{k}$ satisfies
$|\mathcal F| \le \max_{0 \le i \le \min\{k - t, \lfloor (n - t)/r \rfloor\}} |\mathcal H_i(M_i)|$,
where $M_i$ is any $(t + ri)$-subset of $[n]$. In the words of the paper: if
$t \le k \le (r-1)n/r$, then one of the families $\mathcal H_i(M)$ is a largest $r$-wise
$t$-intersecting family of $k$-sets.

Conventions:
- All of `r t k n` are natural numbers. The hypotheses force $n > k \ge t \ge 1$, so `k - t` and
  `n - t` do not truncate and `(n - t) / r` (floor division in ℕ) is $\lfloor (n - t)/r \rfloor$.
- The condition $k \le (r-1)n/r$ is written `r * k ≤ (r - 1) * n`, which is equivalent since
  $r > 0$; `r - 1` does not truncate since $r \ge 3$. All inequalities are non-strict, as in the
  source.
- The ground set $[n]$ is `Fin n` = {0, …, n - 1} (a relabelling). A family of $k$-sets is a
  `F : Finset (Finset (Fin n))` with `F ⊆ Finset.powersetCard k Finset.univ`.
- `IsRWiseTIntersecting n r t F`: for every map `G : Fin r → Finset (Fin n)` with all values in
  `F` (not necessarily injective, so repetitions are allowed), the set of points of `Fin n` lying
  in every `G j`, that is $G_0 \cap \cdots \cap G_{r-1}$, has at least `t` elements.
- `H n k i M` is $\mathcal H_i(M)$, the members `A` of `Finset.powersetCard k Finset.univ` with
  `(M \ A).card ≤ i`.
- $M_i$ is fixed as the initial segment `initialSegment n (t + r * i)` = {0, …, t + r i - 1} of
  `Fin n`. It has exactly $t + ri$ elements for every $i$ in the range, because
  $i \le \lfloor (n-t)/r \rfloor$ gives $t + ri \le n$. The choice is harmless, as the source
  says any $(t + ri)$-subset may be used: a permutation of `Fin n` carrying one
  $(t + ri)$-subset onto another maps $\mathcal H_i$ of the first bijectively onto
  $\mathcal H_i$ of the second, so $|\mathcal H_i(M)|$ depends only on $|M|$ (the paper gives
  $|\mathcal H_i(M)| = \sum_{j=0}^{i} \binom{t+ri}{j} \binom{n-t-ri}{k-t-ri+j}$, with
  $\binom{a}{b} = 0$ for $b < 0$ or $b > a$).
- The maximum over $0 \le i \le \min\{k - t, \lfloor (n - t)/r \rfloor\}$ is `Finset.sup` of the
  sizes over `Finset.range (min (k - t) ((n - t) / r) + 1)`; this range is nonempty and the values
  are natural numbers, so the sup is that maximum. The paper takes the maximum over
  $0 \le i \le \lfloor (k - t)/(r - 1) \rfloor$ (Theorem 1.2) or over all $i$ with
  $t + ri \le n$; the families with $t + (r-1)i > k$ are empty, so all these ranges give the same
  maximum.

Not stated here: the case $r = 2$, which the source notes follows from the Complete Intersection
Theorem of Ahlswede and Khachatrian (the problem is posed for $r \ge 3$); the characterization of
the extremal families, which belongs to the theorems of the paper, not to the conjecture.

Credit: @cenyejinxi
-/

namespace OMA.S_uniform_rwise_t_intersection_extremal

/-- A family `F` of subsets of `Fin n` is `r`-wise `t`-intersecting: any `r` members
`G 0, …, G (r - 1)` of `F`, repetitions allowed, have at least `t` common elements. -/
def IsRWiseTIntersecting (n r t : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ G : Fin r → Finset (Fin n), (∀ j, G j ∈ F) →
    t ≤ (Finset.univ.filter (fun x : Fin n => ∀ j, x ∈ G j)).card

/-- The initial segment `{0, 1, …, m - 1}` of `Fin n`; it has exactly `m` elements when
`m ≤ n`. -/
def initialSegment (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n => (x : ℕ) < m)

/-- `H n k i M` is the family of the `k`-subsets `A` of `Fin n` with `|M \ A| ≤ i`, that is,
the `k`-subsets missing at most `i` elements of `M` ($\mathcal H_i(M)$ above; the paper writes
$\mathcal B_i^{(k)}(M)$). -/
def H (n k i : ℕ) (M : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (fun A => (M \ A).card ≤ i)

theorem main :
    ∀ r t k n : ℕ, 3 ≤ r → 1 ≤ t → t ≤ k → r * k ≤ (r - 1) * n →
      ∀ F : Finset (Finset (Fin n)),
        F ⊆ Finset.powersetCard k (Finset.univ : Finset (Fin n)) →
        IsRWiseTIntersecting n r t F →
          F.card ≤ (Finset.range (min (k - t) ((n - t) / r) + 1)).sup
            (fun i => (H n k i (initialSegment n (t + r * i))).card) := by
  sorry

end OMA.S_uniform_rwise_t_intersection_extremal
