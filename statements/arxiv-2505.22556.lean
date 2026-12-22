import Mathlib

/-!
# The inversion on a pseudo-Euclidean space expands the quadratic form

Source: https://arxiv.org/abs/2505.22556, Lemma 2 and Corollary 1 (Brandon G. Barreto-Rosa,
Jean-Philippe Burelle, Anton Lukyanenko and Martha Richey, "Products of exact dynamical systems
and Lorentzian continued fractions")

Let ℝ^{p,q} = ℝ^p × ℝ^q carry the indefinite form ⟨(x₁, x₂), (y₁, y₂)⟩ = x₁ · y₁ - x₂ · y₂ and
the quadratic form Q(x) = ⟨x, x⟩. Fix an orthogonal map O in O(p, q) and put ι(x) = O(x) / Q(x)
for x off the null cone Q = 0. Then for x, y off the null cone:

* Q(ι x) = Q(x)⁻¹ (Lemma 2, first identity);
* Q(x - y) = Q(x) Q(y) Q(ι x - ι y) (Lemma 2, second identity);
* if |Q(x)| < 1 and |Q(y)| < 1 then |Q(ι x - ι y)| > |Q(x - y)| (Corollary 1).

Modelling notes. ℝ^{p,q} is `(Fin p → ℝ) × (Fin q → ℝ)`. The map O is an ℝ-linear map preserving
Q, which is what membership in O(p, q) provides (invertibility is not needed). The inversion is
only used at points with Q ≠ 0; the paper's condition O² = id (making ι an involution) is not used
by these results and is not assumed. In Corollary 1 the points x, y of the paper's set
B_Q = {|Q| < 1} must lie off the null cone for ι to be defined, and the strict inequality needs
Q(x - y) ≠ 0 (otherwise both sides vanish, by the second identity); this hypothesis, implicit in
the paper, is stated explicitly. These are results proved in the paper; the paper's questions
about exactness of products of dynamical systems are not what is stated here.
-/

namespace OMA.S_arxiv_2505_22556

/-- The indefinite bilinear form of signature (p, q) on ℝ^p × ℝ^q. -/
noncomputable def form {p q : ℕ} (x y : (Fin p → ℝ) × (Fin q → ℝ)) : ℝ :=
  (∑ i, x.1 i * y.1 i) - ∑ j, x.2 j * y.2 j

/-- The quadratic form Q(x) = ⟨x, x⟩. -/
noncomputable def Q {p q : ℕ} (x : (Fin p → ℝ) × (Fin q → ℝ)) : ℝ :=
  form x x

/-- The inversion ι(x) = O(x) / Q(x) attached to a linear map O. -/
noncomputable def inversion {p q : ℕ}
    (O : ((Fin p → ℝ) × (Fin q → ℝ)) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)))
    (x : (Fin p → ℝ) × (Fin q → ℝ)) : (Fin p → ℝ) × (Fin q → ℝ) :=
  (Q x)⁻¹ • O x

theorem main : ∀ (p q : ℕ)
    (O : ((Fin p → ℝ) × (Fin q → ℝ)) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))),
    (∀ x, Q (O x) = Q x) →
    ∀ x y : (Fin p → ℝ) × (Fin q → ℝ), Q x ≠ 0 → Q y ≠ 0 →
      Q (inversion O x) = (Q x)⁻¹ ∧
      Q (x - y) = Q x * Q y * Q (inversion O x - inversion O y) ∧
      (|Q x| < 1 → |Q y| < 1 → Q (x - y) ≠ 0 →
        |Q (x - y)| < |Q (inversion O x - inversion O y)|) := by
  sorry

end OMA.S_arxiv_2505_22556
