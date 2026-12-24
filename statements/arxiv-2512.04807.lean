import Mathlib

/-!
# Cut-point additivity of effective resistance on finite weighted graphs

Source: https://arxiv.org/abs/2512.04807, Lemma `le:reff_cut_point` in Section `subsec:dirichlet_resistance`
(Jason Miller and Yizheng Yuan, "Existence and uniqueness of the canonical Brownian motion in non-simple
conformal loop ensemble gaskets").
Credit: @yhay81

Let `V₁` and `V₂` be finite sets meeting in a single cut point `z`. Given symmetric nonnegative
conductances `w₁` on `V₁` and `w₂` on `V₂` (vanishing on the diagonal) whose induced graphs are
connected, glue them into `w` on `V₁ ∪ V₂` by setting `w(x,y) = w₁(x,y)` on `V₁ × V₁`,
`w(x,y) = w₂(x,y)` on `V₂ × V₂`, and `0` otherwise. Then the effective resistance `R` of `(V₁ ∪ V₂, w)`
agrees with `R₁` on `V₁`, with `R₂` on `V₂`, and satisfies `R(x,y) = R₁(x,z) + R₂(z,y)` for
`x ∈ V₁`, `y ∈ V₂` (and symmetrically for `x ∈ V₂`, `y ∈ V₁`).

Effective resistance is defined as in the source by
`R(x,y) = (inf { (1/2) ∑_{u,v ∈ V} w(u,v) (f(u) - f(v))^2 | f(x) = 1, f(y) = 0 })⁻¹` for `x ≠ y`,
and `R(x,x) = 0`. Since the source proves the minimum is attained on a connected finite network,
using `sInf` matches the source's `min`.

Not stated here: the paper's main conjecture (that CLE_κ Brownian motion is the scaling limit of
simple random walk on 2D statistical mechanics models converging to CLE_κ) and its resistance-form
construction results.
-/

namespace OMA.S_arxiv_2512_04807

/-- Valid edge conductances on a finite set `V`: symmetric, nonnegative, and zero on the diagonal. -/
def IsConductance {α : Type*} (V : Finset α) (w : α → α → ℝ) : Prop :=
  (∀ x ∈ V, ∀ y ∈ V, 0 ≤ w x y) ∧
  (∀ x ∈ V, ∀ y ∈ V, w x y = w y x) ∧
  (∀ x ∈ V, w x x = 0)

/-- The positive-conductance subgraph on `V` is connected. -/
def IsConnected {α : Type*} (V : Finset α) (w : α → α → ℝ) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, Relation.ReflTransGen (fun u v => u ∈ V ∧ v ∈ V ∧ 0 < w u v) x y

/-- Discrete Dirichlet energy on `(V, w)`. -/
noncomputable def dirichletEnergy {α : Type*} (V : Finset α) (w : α → α → ℝ) (f : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u ∈ V, ∑ v ∈ V, w u v * (f u - f v) ^ 2

/-- Effective resistance between `x` and `y` in the finite weighted graph `(V, w)`. -/
noncomputable def effRes {α : Type*} (V : Finset α) (w : α → α → ℝ) (x y : α) : ℝ :=
  by
    classical
    exact if x = y then 0 else (sInf {E : ℝ | ∃ f : α → ℝ, f x = 1 ∧ f y = 0 ∧ E = dirichletEnergy V w f})⁻¹

/-- Glued conductance function along a single cut point. -/
noncomputable def glueConductance {α : Type*} (V₁ V₂ : Finset α) (w₁ w₂ : α → α → ℝ)
    (x y : α) : ℝ :=
  by
    classical
    exact if x ∈ V₁ ∧ y ∈ V₁ then w₁ x y else if x ∈ V₂ ∧ y ∈ V₂ then w₂ x y else 0

/-- Cut-point additivity of effective resistance on finite electrical networks (Lemma `le:reff_cut_point`). -/
theorem main :
    ∀ {α : Type*} [DecidableEq α] (V₁ V₂ : Finset α) (z : α) (w₁ w₂ : α → α → ℝ),
      V₁ ∩ V₂ = {z} →
      IsConductance V₁ w₁ → IsConnected V₁ w₁ →
      IsConductance V₂ w₂ → IsConnected V₂ w₂ →
      ∀ x ∈ V₁ ∪ V₂, ∀ y ∈ V₁ ∪ V₂,
        effRes (V₁ ∪ V₂) (glueConductance V₁ V₂ w₁ w₂) x y =
          if x ∈ V₁ ∧ y ∈ V₁ then effRes V₁ w₁ x y
          else if x ∈ V₂ ∧ y ∈ V₂ then effRes V₂ w₂ x y
          else if x ∈ V₁ ∧ y ∈ V₂ then effRes V₁ w₁ x z + effRes V₂ w₂ z y
          else effRes V₁ w₁ y z + effRes V₂ w₂ z x := by
  sorry

end OMA.S_arxiv_2512_04807
