import Mathlib

/-!
# Geometric sets determined by chains (for integration and Stokes' theorem) (property 2 for cubical 1-chains in ℝ³)

Source: https://mathoverflow.net/questions/412675 (Bence Racskó, 28 December 2021)
Credit: @sobrien032

“I wish to know whether the conditions 1-4. I have outlined above are sufficient for the purposes
I have outlined in the text.”

Scope: narrower than the question. main states only that conditions 1–4, with every coefficient 1, imply the up-to-sign equality in property 2 for smooth cubical 1-chains in ℝ³ with connected support and smooth 1-forms; it leaves out other dimensions and manifolds, orientation uniqueness, boundary closure and the search for replacement conditions.

`main` states the affirmative implication: equal supports give equal or opposite integrals.

The proposed conditions, as posted:

1. A $k$-chain $\sigma=\sum_{i=1}^N n_i\sigma_i$ should not have any nontrivial multiplicities, i.e. $n_i=1$ or maybe $n_i=\pm 1$.
2. Each chain element $\sigma_i$ should be an embedding (or maybe an injective immersion) when restricted to the interior $\mathrm{int}(I^k)$.
3. Each pair of chain element $\sigma_i,\sigma_j$ should be nonintersecting on the interiors of the unit cubes, i.e. $\sigma_i(\mathrm{int}(I^k))\cap\sigma_j(\mathrm{int}(I^k))=\varnothing$. They can be intersecting on the boundaries.
4. If $\sigma_i$ and $\sigma_j$ are a pair of chain elements that intersect, i.e. $\sigma_i(I^k)\cap\sigma_j(I^k)\neq\varnothing$, then their intersections should be faces with opposite orientations. In other words there exists an $(l,\alpha)$ and a $(r,\beta)$ such that $\partial^{(l,\alpha)}\sigma_i(I^{k-1})=\partial^{(r,\beta)}\sigma_j(I^{k-1})$ and $(-1)^{l+\alpha}=-(-1)^{r+\beta}$ and the two chain elements do not intersect anywhere else.

Conventions:
* A cell is a continuous map on the unit interval. Smoothness means agreement with a real
  coordinate extension smooth on an open neighborhood of the interval. A chain enumerates a
  finite list of distinct cells and their integer coefficients, with support the union of the
  closed images. The ordering of the enumeration has no effect on support or integration.
* Condition 1 uses its strict option: every coefficient is 1. Condition 2 uses smooth embedding:
  a topological embedding on the open interval with nonzero derivative there. The continuous
  path extension agrees with the cell throughout that open interval.
* In dimension one each face image is a singleton and the coordinate index is 1. Condition 4
  uses the posted existential choice of endpoints on each intersecting pair of distinct cells,
  the displayed signs, and equality of the whole intersection with the chosen face image.
* Property 1 speaks of only two possibilities for the orientation, which presumes a connected
  support, so `main` assumes that the common support is connected.
  The condition concerns image points and allows two faces of one cell to have the same image.
* A smooth 1-form in these global coordinates is a smooth field of real continuous linear
  functionals. The cell integral uses Mathlib's curve integral and the chain integral uses the
  integer-weighted sum. The two allowed signs give a disjunction for each form. This equality
  is necessary for the orientation-dependent assertion in property 2. The orientation rule
  for choosing the sign and the extension to continuous forms are outside the stated claim.
* The request for references and exposition is omitted because it is a request for sources
  and explanation.
-/

namespace OMA.S_mo_412675

open Set
open scoped ContDiff

abbrev Space := ℝ × ℝ × ℝ

abbrev Cell := C(unitInterval, Space)

abbrev Interior := Ioo (0 : ℝ) 1

abbrev OneForm := Space → (Space →L[ℝ] ℝ)

structure Chain where
  size : ℕ
  cell : Fin size → Cell
  coefficient : Fin size → ℤ
  distinct : Function.Injective cell

def asPath (c : Cell) : Path (c 0) (c 1) :=
  ⟨c, rfl, rfl⟩

def smoothCell (c : Cell) : Prop :=
  ∃ (f : ℝ → Space) (U : Set ℝ), IsOpen U ∧ Icc 0 1 ⊆ U ∧
    ContDiffOn ℝ ∞ f U ∧ ∀ t : unitInterval, f (t : ℝ) = c t

def interiorParam (c : Cell) (t : Interior) : Space :=
  c ⟨t, Ioo_subset_Icc_self t.property⟩

def embeddedInside (c : Cell) : Prop :=
  Topology.IsEmbedding (interiorParam c) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, deriv (asPath c).extend t ≠ 0

def facePoint (c : Cell) (α : Fin 2) : Space :=
  if α = 0 then c 0 else c 1

def faceSign (α : Fin 2) : ℤ :=
  (-1) ^ (1 + (α : ℕ))

def oppositeFaces (a b : Cell) : Prop :=
  (range a ∩ range b).Nonempty →
    ∃ α β : Fin 2, facePoint a α = facePoint b β ∧
      range a ∩ range b = {facePoint a α} ∧ faceSign α = -faceSign β

def admissible (s : Chain) : Prop :=
  (∀ i, s.coefficient i = 1) ∧
  (∀ i, smoothCell (s.cell i) ∧ embeddedInside (s.cell i)) ∧
  ∀ i j, i ≠ j →
    Disjoint (range (interiorParam (s.cell i))) (range (interiorParam (s.cell j))) ∧
      oppositeFaces (s.cell i) (s.cell j)

def support (s : Chain) : Set Space :=
  ⋃ i, range (s.cell i)

noncomputable def chainIntegral (w : OneForm) (s : Chain) : ℝ :=
  ∑ i, (s.coefficient i : ℝ) * curveIntegral w (asPath (s.cell i))

/-- Conditions 1–4 imply the up-to-sign equality in property 2 in the stated case. -/
theorem main : ∀ (s t : Chain) (w : OneForm), admissible s → admissible t →
    support s = support t → IsConnected (support s) → ContDiff ℝ ∞ w →
    chainIntegral w s = chainIntegral w t ∨ chainIntegral w s = -chainIntegral w t := by
  sorry

end OMA.S_mo_412675
