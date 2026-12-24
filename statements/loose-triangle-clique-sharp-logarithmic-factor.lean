import Mathlib

/-!
# Power-of-log saving for loose triangle versus clique Ramsey numbers

Source: https://lefttosolve.com/p/loose-triangle-clique-sharp-logarithmic-factor (the community
proposal, its Question; proposed by bigdegenenergy, text CC BY-SA 4.0)

The proposal is based on A. Basu, A. Dhawan and A. Methuku, Ramsey numbers of loose triangles
versus cliques, https://arxiv.org/abs/2611.16957 (v2, 7 December 2026), which gives the
definitions below and proves R(C_3, K_t^(r)) ≤ C_r t^(3/2) / sqrt(log log t) for all t ≥ 3 (its
Theorem 1.2), confirming Conjecture 1.1 of Kostochka, Mubayi and Verstraëte (2013),
R(C_3, K_t^(r)) = o(t^(3/2)). The power-of-log question below is the question of the proposal;
it is not a numbered conjecture of that paper.

The problem as the proposal states it. For fixed integers r ≥ 3 and t ≥ 2, let
R(C_3^(r), K_t^(r)) be the least N such that every red-blue colouring of the edges of the
complete r-uniform hypergraph K_N^(r) contains either a red copy of the r-uniform loose triangle
C_3^(r), namely three edges e_1, e_2, e_3 with |e_i ∩ e_j| = 1 for i ≠ j and
e_1 ∩ e_2 ∩ e_3 = ∅, or a blue copy of the clique K_t^(r). Kostochka, Mubayi and Verstraëte
proved R(C_3^(r), K_t^(r)) = O_r(t^(3/2)) and showed this is sharp up to a logarithmic factor; in
2026 the bound O_r(t^(3/2) / sqrt(log log t)) was proved.

Question. Is there, for every fixed r ≥ 3, a constant c = c(r) > 0 such that
R(C_3^(r), K_t^(r)) = O_r(t^(3/2) / (log t)^c)?

The same definitions in the paper: an r-graph has edges of size r, the edges of K_N^(r) are all
r-subsets of an N-set, a loose triangle is three distinct edges e, f, g with
|e ∩ f| = |f ∩ g| = |g ∩ e| = 1 and e ∩ f ∩ g = ∅, and R(F, G) is the smallest integer N such
that every red/blue colouring of the edges of K_N^(r) contains a red copy of F or a blue copy
of G.

Conventions:
- Yes/no question: `main` states the positive answer, the proposition asked about. The source
  conjectures neither answer. A disproof of `main` gives some r ≥ 3 such that, for every c > 0,
  R(C_3^(r), K_t^(r)) / (t^(3/2) / (log t)^c) is unbounded as t → ∞.
- r, t and N are natural numbers. The vertex set of K_N^(r) is `Fin N` and its edges are the
  finsets `e : Finset (Fin N)` with `e.card = r`. Mathlib has no uniform hypergraphs, copies or
  hypergraph Ramsey numbers (its `Hypergraph` is a bare vertex set and edge set), so these are
  spelled out with `Finset`, as `hypergraphRamsey` of formal-conjectures does.
- A red-blue colouring is a map `isRed : Finset (Fin N) → Bool`, `isRed e = true` meaning that e
  is red and `isRed e = false` that e is blue. Only its values at r-subsets are ever read, so
  these maps give exactly the red-blue colourings of the edges of K_N^(r).
- A red copy of C_3^(r) is three red r-subsets e₁, e₂, e₃ of `Fin N` with `(eᵢ ∩ eⱼ).card = 1`
  for the three pairs and `e₁ ∩ e₂ ∩ e₃ = ∅` (finset intersection). Such sets are automatically
  distinct, since two equal r-sets meet in r ≥ 3 vertices, and three such sets are exactly the
  images of the loose triangle (3r - 3 vertices) under an injective map of its vertices, so they
  are exactly the red copies of C_3^(r). Copies need not be induced.
- A blue copy of K_t^(r) is a finset S of `Fin N` with `S.card = t` all of whose r-subsets are
  blue.
- `Arrows r t N` says that every red-blue colouring of the edges of K_N^(r) contains a red
  C_3^(r) or a blue K_t^(r). R(C_3^(r), K_t^(r)) is the least N with `Arrows r t N`, so for a
  real X the bound R(C_3^(r), K_t^(r)) ≤ X holds iff some natural N ≤ X satisfies
  `Arrows r t N`. `main` states the bound in this form: no infimum is taken, so no junk value of
  an infimum of an empty set can occur.
- The O_r bound is taken as t → ∞ for fixed r: real constants c > 0 and C > 0 and a threshold
  t₀, all depending on r, with R(C_3^(r), K_t^(r)) ≤ C t^(3/2) / (log t)^c for every t ≥ t₀.
  A threshold can always be raised, so asking for t₀ ≥ 2 changes nothing; it keeps the natural
  logarithm `Real.log` at t ≥ 2, where it is positive. Asking for C > 0 changes nothing either:
  `Arrows r t 0` fails for t ≥ 1, so a bound that works is positive.
- t^(3/2) is the real power `(t : ℝ) ^ ((3 : ℝ) / 2)` and (log t)^c is `Real.rpow` at the
  positive base `Real.log t`. The base of the logarithm only rescales C.

Not stated here: the known bounds quoted as context (O_r(t^(3/2)) and the lower bound of order
t^(3/2) / (log t)^(3/4 + o(1)) of Kostochka, Mubayi and Verstraëte, the bound
O_r(t^(3/2) / sqrt(log log t)) of the paper), the order of magnitude of R(C_3^(r), K_t^(r)),
and the value Θ(t^(3/2) / (log t)^(3/4)) for r = 3 suggested by Mattheus, Mubayi, Nie and
Verstraëte, which the paper quotes.

Credit: @cenyejinxi
-/

namespace OMA.S_loose_triangle_clique_sharp_logarithmic_factor

/-- The red-blue colouring `isRed` of the edges of `K_N^(r)` (the `r`-subsets of `Fin N`; `e` is
red iff `isRed e = true`) contains a red copy of the `r`-uniform loose triangle `C_3^(r)`: three
red `r`-subsets that pairwise meet in exactly one vertex and have no vertex common to all three. -/
def HasRedLooseTriangle {N : ℕ} (r : ℕ) (isRed : Finset (Fin N) → Bool) : Prop :=
  ∃ e₁ e₂ e₃ : Finset (Fin N),
    e₁.card = r ∧ e₂.card = r ∧ e₃.card = r ∧
    isRed e₁ = true ∧ isRed e₂ = true ∧ isRed e₃ = true ∧
    (e₁ ∩ e₂).card = 1 ∧ (e₂ ∩ e₃).card = 1 ∧ (e₁ ∩ e₃).card = 1 ∧
    e₁ ∩ e₂ ∩ e₃ = ∅

/-- The red-blue colouring `isRed` of the edges of `K_N^(r)` contains a blue copy of the clique
`K_t^(r)`: a set `S` of `t` vertices all of whose `r`-subsets are blue. -/
def HasBlueClique {N : ℕ} (r t : ℕ) (isRed : Finset (Fin N) → Bool) : Prop :=
  ∃ S : Finset (Fin N), S.card = t ∧ ∀ e : Finset (Fin N), e ⊆ S → e.card = r → isRed e = false

/-- Every red-blue colouring of the edges of `K_N^(r)` contains a red copy of `C_3^(r)` or a blue
copy of `K_t^(r)`. The Ramsey number `R(C_3^(r), K_t^(r))` is the least such `N`. -/
def Arrows (r t N : ℕ) : Prop :=
  ∀ isRed : Finset (Fin N) → Bool, HasRedLooseTriangle r isRed ∨ HasBlueClique r t isRed

/-- For every `r ≥ 3` there are `c > 0`, `C > 0` and `t₀ ≥ 2` such that for every `t ≥ t₀`
some `N ≤ C t^(3/2) / (log t)^c` satisfies `Arrows r t N`, that is,
`R(C_3^(r), K_t^(r)) ≤ C t^(3/2) / (log t)^c`. -/
theorem main :
    ∀ r : ℕ, 3 ≤ r →
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ t₀ : ℕ, 2 ≤ t₀ ∧
        ∀ t : ℕ, t₀ ≤ t →
          ∃ N : ℕ, Arrows r t N ∧
            (N : ℝ) ≤ C * (t : ℝ) ^ ((3 : ℝ) / 2) / (Real.log (t : ℝ)) ^ c := by
  sorry

end OMA.S_loose_triangle_clique_sharp_logarithmic_factor
