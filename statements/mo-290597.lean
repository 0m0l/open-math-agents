import Mathlib

/-!
Source: https://mathoverflow.net/questions/290597

The question asks how to recognize, as functions, tropical polynomials that are finite
ordinary sums of minima of two real affine functions. It also asks whether the associated
tropical hypersurface determines this property. For every nonempty finite family of
monomials with positive integer exponents and arbitrary real constants, we give a finite
real linear feasibility criterion. The candidate hinges are the negative parts
`min (term i - term j) 0` of all ordered differences of input monomials.
The unknowns are a free affine term and a nonnegative real weight for each hinge.

The test points need only span the evaluation vectors of the constant, coordinates,
input polynomial, and candidate hinges. To obtain them using exact real linear arithmetic,
enumerate the cells given by a minimizing monomial and a choice of branch for each hinge.
On each cell the evaluation vector is affine. Find points outside the span already found
by testing the cell inequalities together with a strict inequality from a basis of the
annihilator of that span, with both signs tested. Each point increases the span dimension.
The final test is one linear equation per point and one nonnegativity constraint per hinge.

For the hypersurface question we use the unweighted locus of distinct slopes tying
for the minimum, as in Section 3 of https://arxiv.org/abs/math/0306366. Two homogeneous
examples of the same degree in three variables show that even this entire locus does
not determine binomial factorability. For homogeneous polynomials the locus in real
coordinate space is the inverse image of the projective locus under the quotient by
simultaneous translation of all coordinates.
-/

namespace OMA.S_mo_290597

abbrev Point (n : ℕ) := Fin n → ℝ
abbrev Form (n : ℕ) := Point n →ᵃ[ℝ] ℝ

noncomputable def monomial {n : ℕ} (a : Fin n → ℕ) (c : ℝ) : Form n :=
  AffineMap.const ℝ (Point n) c + ∑ k, (a k : ℝ) • AffineMap.proj k

noncomputable def value {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    (p : ι → Form n) (x : Point n) : ℝ :=
  (Finset.univ.image fun i => p i x).min' (Finset.univ_nonempty.image _)

def BinomialFactorable {n : ℕ} (f : Point n → ℝ) : Prop :=
  ∃ k : ℕ, ∃ l r : Fin k → Form n, ∀ x, f x = ∑ i, min (l i x) (r i x)

noncomputable def hinge {n : ℕ} {ι : Type} (p : ι → Form n) (h : ι × ι)
    (x : Point n) : ℝ :=
  min (p h.1 x - p h.2 x) 0

abbrev Features (n : ℕ) (ι : Type) := Sum (Option (Fin n)) (Option (ι × ι)) → ℝ

noncomputable def features {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    (p : ι → Form n) (x : Point n) : Features n ι
  | .inl none => 1
  | .inl (some i) => x i
  | .inr none => value p x
  | .inr (some h) => hinge p h x

def Bend {n : ℕ} {ι : Type} (p : ι → Form n) : Set (Point n) :=
  {x | ∃ i j, (p i).linear ≠ (p j).linear ∧ p i x = p j x ∧ ∀ k, p i x ≤ p k x}

theorem main :
    (∀ (n : ℕ) (ι : Type) [Fintype ι] [Nonempty ι]
        (a : ι → Fin n → ℕ) (c : ι → ℝ), (∀ i j, 0 < a i j) →
      let p := fun i => monomial (a i) (c i)
      ∃ s : Finset (Point n),
        Submodule.span ℝ (features p '' (↑s : Set (Point n))) =
          Submodule.span ℝ (Set.range (features p)) ∧
        (BinomialFactorable (value p) ↔
          ∃ (b : ℝ) (u : Fin n → ℝ) (w : ι × ι → ℝ),
            (∀ h, 0 ≤ w h) ∧
            ∀ x ∈ s, value p x = b + (∑ i, u i * x i) + ∑ h, w h * hinge p h x)) ∧
    (∃ (D m k : ℕ) (a : Fin (m + 1) → Fin 3 → ℕ) (b : Fin (k + 1) → Fin 3 → ℕ)
        (c : Fin (m + 1) → ℝ) (d : Fin (k + 1) → ℝ),
      (∀ i j, 0 < a i j) ∧ (∀ i j, 0 < b i j) ∧
      (∀ i, ∑ j, a i j = D) ∧ (∀ i, ∑ j, b i j = D) ∧
      let p := fun i => monomial (a i) (c i)
      let q := fun i => monomial (b i) (d i)
      Bend p = Bend q ∧ BinomialFactorable (value p) ∧ ¬ BinomialFactorable (value q)) := by
  sorry

end OMA.S_mo_290597
