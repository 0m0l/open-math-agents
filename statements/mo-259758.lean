import Mathlib

/-!
# MathOverflow 259758: Taking the inverse of the total Chern class of a subvariety

Source: https://mathoverflow.net/questions/259758

Let `V, V' ⊂ X` be smooth subvarieties of a smooth projective variety `X`. Denoting by
`i_V, i_{V'}` the inclusions, is it true that if `i_{V,*} c_k(T_V) = i_{V',*} c_k(T_{V'})`
in `CH*(X)` for all `k`, then `i_{V,*}(c(T_V)⁻¹) = i_{V',*}(c(T_{V'})⁻¹)` in `CH*(X)`?

To test this universal claim concretely over `ℂ`, we formalize smooth projective complete
intersections `V = V(F₁, …, F_c)` inside products of projective spaces
`P = ℙ^{n₀} × ⋯ × ℙ^{n_{r-1}}` (with strictly ample multi-homogeneous defining equations
and full-rank Jacobian at every complex projective point, hence smooth projective varieties
of exact codimension `c` in `P`, and connected/irreducible when `dim V ≥ 1` by the Lefschetz
hyperplane theorem), embedded into `X = ℙ^N` via a Segre–Veronese closed immersion of
positive multidegree `m`.

For any such embedded smooth complete intersection `V ↪ P ↪ ℙ^N`:
* `CH*(P) ≅ ℤ[h₀, …, h_{r-1}] / (h₀^{n₀+1}, …, h_{r-1}^{n_{r-1}+1})` (`ChowProd n`),
* `c(T_P) = ∏_j (1 + h_j)^{n_j + 1}` (`totalChernAmbient n`),
* by the adjunction exact sequence `0 → T_V → T_P|_V → ⨁_l O_V(d_l) → 0` and the Whitney
  sum formula, the total Chern class `c(T_V) ∈ CH*(V)` is the pullback `j*(totalChernTrunc ci)`
  and its inverse `c(T_V)⁻¹ ∈ CH*(V)` is `j*(totalChernInv ci)`,
* by the projection formula and `CH*(ℙ^N) ≅ ℤ[H]/(H^{N+1})` (`ChowPN N`), the proper
  pushforward `i_{V,*}(j* α)` of a class `α ∈ CH*(P)` has codimension-`q` coefficient
  `∫_P α_k · [V] · (∑_j m_j h_j)^{N - q}` for `k = q - (N - dim V) ≥ 0`, where
  `[V] = ∏_l (∑_j d_{l,j} h_j)`.

A counterexample within this subclass refutes the universal claim of MathOverflow 259758.
-/

open scoped BigOperators

namespace OMA.S_mo_259758

/-- Coordinate index type for the multihomogeneous coordinate ring of
`ℙ^{n₀} × ⋯ × ℙ^{n_{r-1}}`. -/
abbrev Coord {r : ℕ} (n : Fin r → ℕ) := Σ j : Fin r, Fin (n j + 1)

/-- A tuple of homogeneous coordinates on `ℙ^{n₀} × ⋯ × ℙ^{n_{r-1}}` is valid when
every factor coordinate vector is nonzero. -/
def IsProjPoint {r : ℕ} (n : Fin r → ℕ) (p : Coord n → ℂ) : Prop :=
  ∀ j : Fin r, ∃ k : Fin (n j + 1), p ⟨j, k⟩ ≠ 0

/-- A polynomial in `ℂ[x_{j,k}]` is multi-homogeneous of multidegree `d : Fin r → ℕ`
when every monomial in its support has total degree `d j` in factor `j`. -/
def IsMultiHomogeneous {r : ℕ} {n : Fin r → ℕ} (d : Fin r → ℕ)
    (f : MvPolynomial (Coord n) ℂ) : Prop :=
  ∀ m ∈ f.support, ∀ j : Fin r, (∑ k : Fin (n j + 1), m ⟨j, k⟩) = d j

/-- A smooth projective complete intersection `V = V(F₁, …, F_c)` of strictly ample
multi-homogeneous hypersurfaces inside `P = ℙ^{n₀} × ⋯ × ℙ^{n_{r-1}}` over `ℂ`.
By Euler's identity for multi-homogeneous polynomials, linear independence of the
`c` rows of the homogeneous Jacobian at every `p ∈ V(ℂ)` is equivalent to full row
rank `c` of the affine-chart Jacobian at every point of `V(ℂ)`. -/
structure SmoothProjCI where
  r : ℕ
  hr : 0 < r
  n : Fin r → ℕ
  hn : ∀ j : Fin r, 0 < n j
  c : ℕ
  hc : c ≤ ∑ j : Fin r, n j
  hdim_pos : 1 ≤ (∑ j : Fin r, n j) - c
  d : Fin c → Fin r → ℕ
  hd : ∀ (l : Fin c) (j : Fin r), 0 < d l j
  polys : Fin c → MvPolynomial (Coord n) ℂ
  hpoly : ∀ l : Fin c, IsMultiHomogeneous (d l) (polys l)
  nonempty : ∃ p : Coord n → ℂ, IsProjPoint n p ∧
    ∀ l : Fin c, MvPolynomial.eval p (polys l) = 0
  smooth : ∀ p : Coord n → ℂ, IsProjPoint n p →
    (∀ l : Fin c, MvPolynomial.eval p (polys l) = 0) →
    ∀ v : Fin c → ℂ,
      (∀ idx : Coord n,
        (∑ l : Fin c, v l * MvPolynomial.eval p (MvPolynomial.pderiv idx (polys l))) = 0) →
      ∀ l : Fin c, v l = 0

/-- The dimension of `V = V(F₁, …, F_c) ⊂ ℙ^{n₀} × ⋯ × ℙ^{n_{r-1}}`. -/
def SmoothProjCI.dim (ci : SmoothProjCI) : ℕ :=
  (∑ j : Fin ci.r, ci.n j) - ci.c

/-- A smooth projective complete intersection `V ⊂ P` embedded into `ℙ^N` via a
Segre–Veronese closed immersion of strictly positive multidegree `m` followed by a
linear embedding `ℙ^M ↪ ℙ^N`. -/
structure EmbeddedSmoothCI (N : ℕ) where
  ci : SmoothProjCI
  m : Fin ci.r → ℕ
  hm : ∀ j : Fin ci.r, 0 < m j
  hdim : ci.dim ≤ N
  hembed : (∏ j : Fin ci.r, (ci.n j + m j).choose (m j)) ≤ N + 1

/-- Monomial exponent multi-indices in `CH*(ℙ^{n₀} × ⋯ × ℙ^{n_{r-1}})`. -/
abbrev MultiIdx {r : ℕ} (n : Fin r → ℕ) := ∀ j : Fin r, Fin (n j + 1)

/-- The Chow ring `CH*(ℙ^{n₀} × ⋯ × ℙ^{n_{r-1}}) ≅ ℤ[h₀,…,h_{r-1}]/(h₀^{n₀+1},…)`. -/
abbrev ChowProd {r : ℕ} (n : Fin r → ℕ) := MultiIdx n → ℤ

/-- The zero element of `ChowProd n`. -/
def chowZero {r : ℕ} {n : Fin r → ℕ} : ChowProd n :=
  fun _ => 0

/-- The multiplicative identity `1 ∈ CH⁰(P)`. -/
def chowOne {r : ℕ} {n : Fin r → ℕ} : ChowProd n :=
  fun e => if ∀ j : Fin r, (e j : ℕ) = 0 then 1 else 0

/-- Addition in `ChowProd n`. -/
def chowAdd {r : ℕ} {n : Fin r → ℕ} (a b : ChowProd n) : ChowProd n :=
  fun e => a e + b e

/-- Subtraction in `ChowProd n`. -/
def chowSub {r : ℕ} {n : Fin r → ℕ} (a b : ChowProd n) : ChowProd n :=
  fun e => a e - b e

/-- Multiplication in `ChowProd n = ℤ[h₀,…,h_{r-1}]/(h₀^{n₀+1},…)`. -/
def chowMul {r : ℕ} {n : Fin r → ℕ} (a b : ChowProd n) : ChowProd n :=
  fun e => ∑ e₁ : MultiIdx n, ∑ e₂ : MultiIdx n,
    if ∀ j : Fin r, (e₁ j : ℕ) + (e₂ j : ℕ) = (e j : ℕ) then a e₁ * b e₂ else 0

/-- Natural-number powers in `ChowProd n`. -/
def chowPow {r : ℕ} {n : Fin r → ℕ} (a : ChowProd n) : ℕ → ChowProd n
  | 0 => chowOne
  | k + 1 => chowMul (chowPow a k) a

/-- Product of a list of elements in `ChowProd n`. -/
def chowProdList {r : ℕ} {n : Fin r → ℕ} : List (ChowProd n) → ChowProd n
  | [] => chowOne
  | a :: as => chowMul a (chowProdList as)

/-- Finite sum of elements in `ChowProd n` indexed by `Finset.range m`. -/
def chowSumRange {r : ℕ} {n : Fin r → ℕ} (f : ℕ → ChowProd n) : ℕ → ChowProd n
  | 0 => chowZero
  | m + 1 => chowAdd (chowSumRange f m) (f m)

/-- The codimension-1 hyperplane generator `h_j ∈ CH¹(P)` pulled back from factor `j`. -/
def chowGen {r : ℕ} {n : Fin r → ℕ} (j : Fin r) : ChowProd n :=
  fun e => if ∀ i : Fin r, (e i : ℕ) = (if i = j then 1 else 0) then 1 else 0

/-- The codimension-`k` homogeneous part of a class in `CH*(P)`. -/
def chowDegPart {r : ℕ} {n : Fin r → ℕ} (k : ℕ) (a : ChowProd n) : ChowProd n :=
  fun e => if (∑ j : Fin r, (e j : ℕ)) = k then a e else 0

/-- The divisor class `∑_j w_j h_j ∈ CH¹(P)`. -/
def divisorClass {r : ℕ} {n : Fin r → ℕ} (w : Fin r → ℕ) : ChowProd n :=
  fun e => ∑ j : Fin r, (w j : ℤ) * chowGen j e

/-- The exact multiplicative inverse of a class `a ∈ CH*(P)` with degree-0 part `1`,
computed via the finite geometric series `∑_{k=0}^{dim P} (1 - a)^k`. -/
def chowInv {r : ℕ} {n : Fin r → ℕ} (a : ChowProd n) : ChowProd n :=
  chowSumRange (fun k => chowPow (chowSub chowOne a) k) ((∑ j : Fin r, n j) + 1)

/-- The total Chern class `c(T_P) = ∏_j (1 + h_j)^{n_j + 1}` of `P`. -/
def totalChernAmbient {r : ℕ} (n : Fin r → ℕ) : ChowProd n :=
  chowProdList ((List.finRange r).map fun j =>
    chowPow (chowAdd chowOne (chowGen j)) (n j + 1))

/-- The fundamental class `[V] = ∏_l (∑_j d_{l,j} h_j) ∈ CH^c(P)`. -/
def fundClass (ci : SmoothProjCI) : ChowProd ci.n :=
  chowProdList ((List.finRange ci.c).map fun l => divisorClass (ci.d l))

/-- The adjunction formula class `c(T_P) · ∏_l (1 + D_l)⁻¹ ∈ CH*(P)` representing
`c(T_V)` upon pullback `j* : CH*(P) → CH*(V)`. -/
def totalChernAdj (ci : SmoothProjCI) : ChowProd ci.n :=
  chowMul (totalChernAmbient ci.n)
    (chowProdList ((List.finRange ci.c).map fun l =>
      chowInv (chowAdd chowOne (divisorClass (ci.d l)))))

/-- The `k`-th Chern class `c_k(T_V)` (vanishing for `k > dim V`), represented in `CH*(P)`. -/
def chernClass (ci : SmoothProjCI) (k : ℕ) : ChowProd ci.n :=
  if k ≤ ci.dim then chowDegPart k (totalChernAdj ci) else chowZero

/-- The truncated total Chern class `∑_{k=0}^{dim V} c_k(T_V)` representing `c(T_V)`. -/
def totalChernTrunc (ci : SmoothProjCI) : ChowProd ci.n :=
  chowSumRange (chernClass ci) (ci.dim + 1)

/-- The inverse total Chern class `c(T_V)⁻¹ ∈ CH*(V)` (truncated to degrees `≤ dim V`),
represented in `CH*(P)`. -/
def totalChernInv (ci : SmoothProjCI) : ChowProd ci.n :=
  chowSumRange (fun k => chowDegPart k (chowInv (totalChernTrunc ci))) (ci.dim + 1)

/-- The degree map `∫_P : CH*(P) → ℤ`, extracting the top-degree coefficient of
`h₀^{n₀} ⋯ h_{r-1}^{n_{r-1}}`. -/
def chowIntegral {r : ℕ} {n : Fin r → ℕ} (a : ChowProd n) : ℤ :=
  a (fun j => Fin.last (n j))

/-- The Chow ring `CH*(ℙ^N) ≅ ℤ[H]/(H^{N+1})`, represented by its degree coefficients. -/
abbrev ChowPN (N : ℕ) := Fin (N + 1) → ℤ

/-- The proper pushforward `i_{V,*} : CH*(V) → CH*(ℙ^N)` of a class `j* a ∈ CH*(V)`,
computed via the projection formula against `H = ∑_j m_j h_j`. -/
def pushforwardPN {N : ℕ} (E : EmbeddedSmoothCI N) (a : ChowProd E.ci.n) : ChowPN N :=
  fun q =>
    if N - E.ci.dim ≤ (q : ℕ) then
      let k := (q : ℕ) - (N - E.ci.dim)
      chowIntegral
        (chowMul (chowDegPart k a)
          (chowMul (fundClass E.ci)
            (chowPow (divisorClass E.m) (N - (q : ℕ)))))
    else 0

/-- MathOverflow 259758 (tested on embedded smooth complete intersections in products
of projective spaces): if `i_{V,*}(c_k(T_V)) = i_{V',*}(c_k(T_{V'}))` in `CH*(ℙ^N)` for
every `k`, must `i_{V,*}(c(T_V)⁻¹) = i_{V',*}(c(T_{V'})⁻¹)` in `CH*(ℙ^N)`? -/
theorem main :
    ∀ (N : ℕ) (V V' : EmbeddedSmoothCI N),
      (∀ k : ℕ, pushforwardPN V (chernClass V.ci k) =
                pushforwardPN V' (chernClass V'.ci k)) →
      pushforwardPN V (totalChernInv V.ci) =
      pushforwardPN V' (totalChernInv V'.ci) := by
  sorry

end OMA.S_mo_259758
