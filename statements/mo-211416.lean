import Mathlib

/-!
# The geometric step in limited-angle Radon injectivity

Source: https://mathoverflow.net/questions/211416
Paper: https://sites.math.washington.edu/~gunther/publications/Papers/magneticlocal15.pdf
(Lemma 5.2 and Section 6).

After translation, rotation and regularization, write `q` for the smooth compactly
supported extension of the scalar potential difference. The axis through the
observation point is `ℝ ∙ e`, where `e` is a unit vector. A hyperplane through
this axis strictly separates the support from the axis, as in the choice of direction
in Section 3. The vector `a` below is its outward normal.

An affine plane belongs to the data family when its tangent bundle comes within
`δ` of `(0, e)`: it passes near the origin and has a tangent vector near `e`.
In a linear three-dimensional slice `H` containing the axis, write a plane as
`inner ℝ u x = s` with unit normal `u : H` and signed offset `s`. Squared distance
to its tangent bundle is `s^2 + (inner ℝ u e)^2`, since the two orthogonal
projections are onto the affine plane and its direction space, respectively.
In particular, every plane containing the axis belongs to the family.

The question asks why the conormal disjointness obtained from microlocal Helgason
and Holmgren implies that the restriction to the slice vanishes, and why this kills
the full potential. The first implication below takes that disjointness as its
analytic input. The second uses the measured plane integrals and takes the unweighted
Boman–Quinto one-sided support theorem as its analytic input. It proves that the
same vanishing follows from that theorem using the available data.

Boman–Quinto reference: https://bpb-us-e1.wpmucdn.com/sites.tufts.edu/dist/e/6333/files/2021/01/supp.pdf
(Theorem 2.1 with unit weight).
-/

namespace OMA.S_mo_211416

open Set Filter
open scoped Topology InnerProductSpace ContDiff

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def InFamily {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E) (δ : ℝ) (u : E) (s : ℝ) : Prop :=
  ‖u‖ = 1 ∧ s ^ 2 + (inner ℝ u e) ^ 2 < δ ^ 2

/-- The exterior conormal set of a closed set, with covectors identified with vectors. -/
def ExteriorNormal {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (x v : E) : Prop :=
  x ∈ K ∧ v ≠ 0 ∧
    ∃ g : E → ℝ, ContDiff ℝ 2 g ∧ HasFDerivAt g (innerSL ℝ v) x ∧
      ∀ᶠ y in 𝓝[K] x, g y ≤ g x

/-- Disjointness of the plane conormal and the support normal set. The exterior
normal set suffices here because the plane conormal contains both signs. -/
def NoNormalContact {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (u : E) (s : ℝ) : Prop :=
  ∀ x : E, inner ℝ u x = s → ∀ c : ℝ, ¬ ExteriorNormal K x (c • u)

/-- The unweighted plane integral for unit `u`. Orthonormal coordinates on the
direction space give the induced Euclidean measure on the affine plane. -/
noncomputable def radon {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (q : E → ℂ) (u : E) (s : ℝ) : ℂ :=
  let V := (ℝ ∙ u)ᗮ
  ∫ y : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)),
    q (s • u + ↑((stdOrthonormalBasis ℝ V).repr.symm y))

/-- The unweighted instance of Boman–Quinto Theorem 2.1 for this potential.
A ball around `u` restricted to the unit sphere gives the neighborhood of normals. -/
def OneSidedSupport {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (q : E → ℂ) : Prop :=
  ∀ (u : E) (b : ℝ), ‖u‖ = 1 →
    (∃ ε > 0, ∀ (v : E) (s : ℝ), ‖v‖ = 1 → ‖v - u‖ < ε → b < s →
      radon q v s = 0) →
    ∀ x : E, b < inner ℝ u x → q x = 0

def Slice {n : ℕ} (q : Space n → ℂ) (H : Submodule ℝ (Space n)) : H → ℂ :=
  fun x => q x

theorem main : ∀ (n : ℕ) (hn : 3 ≤ n) (e : Space n) (he : ‖e‖ = 1)
    (q : Space n → ℂ) (hsmooth : ContDiff ℝ ∞ q) (hq : HasCompactSupport q)
    (a : Space n) (ha : inner ℝ a e = 0)
    (hsep : ∀ x ∈ tsupport q, inner ℝ a x < 0)
    (δ : ℝ) (hδ : 0 < δ),
    ((∀ (H : Submodule ℝ (Space n)) (hH : Module.finrank ℝ H = 3) (heH : e ∈ H)
        (u : H) (s : ℝ), InFamily ⟨e, heH⟩ δ u s →
          NoNormalContact (tsupport (Slice q H)) u s) → q = 0) ∧
    ((∀ (H : Submodule ℝ (Space n)) (hH : Module.finrank ℝ H = 3) (heH : e ∈ H)
        (u : H) (s : ℝ), InFamily ⟨e, heH⟩ δ u s → radon (Slice q H) u s = 0) →
      (∀ (H : Submodule ℝ (Space n)), Module.finrank ℝ H = 3 → e ∈ H →
        OneSidedSupport (Slice q H)) → q = 0) := by sorry

end OMA.S_mo_211416
