import Mathlib

/-!
# Length additivity and minimal coset representatives in extended affine Weyl groups

Source: https://arxiv.org/abs/2504.03341 ("Perverse sheaves on the semi-infinite flag variety
and representations of quantum groups"), Section 2 (equation `equ dominant`, Lemma `lem length`,
and the strictly dominant direction of Lemma `lem maximal elmt` in `Semi_infi.tex`).

Let $(X, Y, \mathfrak{R}, \check{\mathfrak{R}})$ be a finite reduced crystallographic root datum with a
base (simple roots) and finite Weyl group $W$ with longest element $w_0$ ($w_0(\mathfrak{R}_+) =
\mathfrak{R}_-$ and $w_0^2 = 1$). Consider the extended affine Weyl group
$W_{\mathrm{ext}} = W \ltimes Y$ with multiplication $(u_1 t_{\mu_1})(u_2 t_{\mu_2}) =
(u_1 u_2) t_{u_2^{-1}(\mu_1) + \mu_2}$ and Iwahori--Matsumoto length function
$$\ell(u t_\mu) = \sum_{\beta \in \mathfrak{R}_+}
  \begin{cases}
    |\langle \beta, \mu \rangle| & \text{if } u(\beta) \in \mathfrak{R}_+, \\
    |\langle \beta, \mu \rangle - 1| & \text{if } u(\beta) \in \mathfrak{R}_-.
  \end{cases}$$
Let $W^S_{\mathrm{ext}}$ be the set of minimal-length representatives of cosets $wW$, and let
${}^S W^S_{\mathrm{ext}} = \{w \in W_{\mathrm{ext}} \mid w \text{ is minimal in } Ww \text{ and }
vw \in W^S_{\mathrm{ext}}\text{ for all } v \in W\}$. We prove:
1. (`equ dominant`) $w = u t_\mu \in W^S_{\mathrm{ext}}$ iff for every $\beta \in \mathfrak{R}_+$,
   $\langle \beta, \mu \rangle \ge 0$ when $u(\beta) \in \mathfrak{R}_+$ and
   $\langle \beta, \mu \rangle \ge 1$ when $u(\beta) \in \mathfrak{R}_-$
   (i.e. $w^{-1}(\mathfrak{A}_{\mathrm{fund}}) \subset \mathcal{C}$).
2. (`lem length`) For all $w \in W^S_{\mathrm{ext}}$ and dominant $\lambda \in Y^+$
   ($\langle \beta, \lambda \rangle \ge 0$ for all $\beta \in \mathfrak{R}_+$),
   $\ell(w t_\lambda w_0) = \ell(w) + \ell(t_\lambda w_0)$.
3. (Sufficiency and formula in `lem maximal elmt`) If $w_0(\lambda) \in Y^{++}$
   ($\langle \beta, w_0(\lambda) \rangle \ge 1$ for all $\beta \in \mathfrak{R}_+$), then
   $w_0 t_{w_0(\lambda)} = t_\lambda w_0$ is the unique minimal-length element of $t_\lambda W$
   and belongs to ${}^S W^S_{\mathrm{ext}}$.

Conventions: The root datum is modeled directly by Mathlib's `RootPairing ι ℤ M N` with finite
index type `ι`, base `b : P.Base`, and finite Weyl group `P.weylGroup`. The coweight action is
`coweightAct g := (RootPairing.Equiv.coweightEquiv P P g.1).symm`, matching the affine action
`wt_μ · v = w(v + μ)` in the paper.

What is not stated: the perverse sheaf / representation-theoretic theorems of the paper, the
converse direction of Lemma `lem maximal elmt`, and Corollary `coro domi`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2504_03341

/-- Left action of the finite Weyl group `P.weylGroup` on the coweight lattice `N`, dual to its
action on roots in `M`. -/
noncomputable def coweightAct {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (g : P.weylGroup) : N ≃ₗ[ℤ] N :=
  (RootPairing.Equiv.coweightEquiv P P g.1).symm

/-- Multiplication on `P.weylGroup × N` realizing `W_ext = W ⋉ Y` with affine action
`(u, μ) · v = u(v + μ)`. -/
noncomputable def extMul {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (w₁ w₂ : P.weylGroup × N) : P.weylGroup × N :=
  (w₁.1 * w₂.1, coweightAct w₂.1⁻¹ w₁.2 + w₂.2)

/-- The finite set of positive roots determined by a base `b : P.Base`. -/
noncomputable def posRoots {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) : Finset ι :=
  let _ := Classical.decPred b.IsPos
  Finset.univ.filter b.IsPos

/-- Iwahori--Matsumoto length function on `W_ext = W ⋉ Y` corresponding to the anti-dominant
fundamental alcove `A_fund = {v | ∀ β ∈ R_+, -1 < ⟨β, v⟩ < 0}`. -/
noncomputable def extLen {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) (w : P.weylGroup × N) : ℕ :=
  let _ := Classical.decPred b.IsPos
  ∑ i ∈ posRoots b,
    if b.IsPos (P.weylGroupToPerm w.1 i) then
      (P.toLinearMap (P.root i) w.2).natAbs
    else
      (P.toLinearMap (P.root i) w.2 - 1).natAbs

/-- Minimal-length coset representatives `W^S_ext` for right cosets `wW`. -/
def inWS {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) (w : P.weylGroup × N) : Prop :=
  ∀ u : P.weylGroup, extLen b w ≤ extLen b (extMul w (u, 0))

/-- Double-coset representatives `^S W^S_ext`. -/
def inSWS {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) (w : P.weylGroup × N) : Prop :=
  (∀ v : P.weylGroup, extLen b w ≤ extLen b (extMul (v, 0) w)) ∧
    ∀ v : P.weylGroup, inWS b (extMul (v, 0) w)

/-- Dominant coweights `Y⁺`. -/
def isDom {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) (μ : N) : Prop :=
  ∀ i : ι, b.IsPos i → 0 ≤ P.toLinearMap (P.root i) μ

/-- Strictly dominant coweights `Y⁺⁺`. -/
def isStrictDom {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) (μ : N) : Prop :=
  ∀ i : ι, b.IsPos i → 1 ≤ P.toLinearMap (P.root i) μ

theorem main :
    ∀ (ι : Type*) [Fintype ι]
      (M N : Type*) [AddCommGroup M] [AddCommGroup N]
      (P : RootPairing ι ℤ M N) [P.IsReduced] (b : P.Base)
      (w₀ : P.weylGroup)
      (_ : ∀ i : ι, b.IsPos i → ¬ b.IsPos (P.weylGroupToPerm w₀ i))
      (_ : w₀ * w₀ = 1),
      (∀ w : P.weylGroup × N,
        inWS b w ↔
          ∀ i : ι, b.IsPos i →
            (b.IsPos (P.weylGroupToPerm w.1 i) → 0 ≤ P.toLinearMap (P.root i) w.2) ∧
            (¬ b.IsPos (P.weylGroupToPerm w.1 i) → 1 ≤ P.toLinearMap (P.root i) w.2)) ∧
      (∀ w : P.weylGroup × N, inWS b w → ∀ μ : N, isDom b μ →
        extLen b (extMul (extMul w (1, μ)) (w₀, 0)) =
          extLen b w + extLen b (extMul (1, μ) (w₀, 0))) ∧
      (∀ μ : N, isStrictDom b (coweightAct w₀ μ) →
        extMul (w₀, 0) (1, coweightAct w₀ μ) = extMul (1, μ) (w₀, 0) ∧
        (∀ v : P.weylGroup,
          extLen b (extMul (1, μ) (w₀, 0)) ≤ extLen b (extMul (1, μ) (v, 0)) ∧
          (extLen b (extMul (1, μ) (v, 0)) = extLen b (extMul (1, μ) (w₀, 0)) →
            P.weylGroupToPerm v = P.weylGroupToPerm w₀)) ∧
        inSWS b (extMul (w₀, 0) (1, coweightAct w₀ μ))) := by
  sorry

end OMA.S_arxiv_2504_03341
