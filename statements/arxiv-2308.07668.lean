import Mathlib

/-!
# Colourings of pairs as metrics, and two colourings of Sierpiński

Source: https://arxiv.org/abs/2308.07668, Lemma 20, Theorem 29 and Theorem 30 (Piotr Koszmider,
"On Ramsey-type properties of the distance in nonseparable spheres")

The paper turns colourings of pairs into metrics and then into subsets of spheres. Three of its
auxiliary results are stated here together.

* Lemma 20. For any colouring c of the two-element subsets of a cardinal κ with values in [0, 1],
  the function d_c with d_c(α, α) = 0 and d_c(α, β) = 1 + c({α, β}) for α ≠ β is a metric on κ
  bounded by 2.
* Theorem 29 (Sierpiński). There is a colouring of the two-element subsets of 2^ω with two colours
  that has no uncountable monochromatic set.
* Theorem 30 (Sierpiński). There is a colouring of the two-element subsets of 2^(2^ω) with values
  in [0, 1] that has no monochromatic three-element set.

Modelling notes. A cardinal κ is modelled by an arbitrary type X, and the cardinals 2^ω and
2^(2^ω) by an arbitrary type of cardinality continuum, respectively 2 to the continuum. A colouring
of the two-element subsets of X is a function on `Sym2 X`; its values on the diagonal are never
used. As in the paper, a set S is monochromatic when the image of its set of two-element subsets
under c is a singleton. The main results of the paper on spheres of Banach spaces, and its open
questions, are not what is stated here.
-/

namespace OMA.S_arxiv_2308_07668

/-- The two-element subsets of S, as unordered pairs. -/
def pairs {X : Type*} (S : Set X) : Set (Sym2 X) :=
  {p | ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ p = s(a, b)}

/-- S is monochromatic for c: the image under c of the two-element subsets of S is a singleton. -/
def IsMonochromatic {X Y : Type*} (c : Sym2 X → Y) (S : Set X) : Prop :=
  ∃ y, c '' pairs S = {y}

open Classical in
/-- The function d_c: zero on the diagonal, and 1 + c({x, y}) for x ≠ y. -/
noncomputable def dC {X : Type*} (c : Sym2 X → ℝ) (x y : X) : ℝ :=
  if x = y then 0 else 1 + c s(x, y)

theorem main :
    (∀ (X : Type*) (c : Sym2 X → ℝ), (∀ p, c p ∈ Set.Icc (0 : ℝ) 1) →
      (∃ m : MetricSpace X, ∀ x y, m.dist x y = dC c x y) ∧ ∀ x y, dC c x y ≤ 2) ∧
    (∀ X : Type, Cardinal.mk X = Cardinal.continuum →
      ∃ c : Sym2 X → Bool, ∀ S : Set X, IsMonochromatic c S → S.Countable) ∧
    (∀ X : Type, Cardinal.mk X = 2 ^ Cardinal.continuum →
      ∃ c : Sym2 X → ℝ, (∀ p, c p ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ S : Set X, S.ncard = 3 → ¬ IsMonochromatic c S) := by
  sorry

end OMA.S_arxiv_2308_07668
