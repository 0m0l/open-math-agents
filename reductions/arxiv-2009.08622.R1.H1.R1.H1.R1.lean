import OMAReductions.R_arxiv_2009_08622_R1_H1_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Two-descent reduction of weak Mordell-Weil over `ℚ(T)` for the curves `y² = x³ + A x + B`.
Let `g = X³ + A X + B` over `K = ℚ(T)` and `L = K[θ]/(g)` (an etale algebra when the
discriminant is nonzero).  The Kummer map sends an affine point `(x, y)` with `y ≠ 0`
to the class of `x - θ` in `L` modulo squares.
H1: Kummer injectivity: two such points with the same class differ by an element of `2 E(K)`.
H2: finite image: finitely many affine points with `y ≠ 0` represent every class
that occurs.
The two-torsion points (`y = 0`) are roots of `g`, so there are finitely many of them;
together with the point at infinity they finish the proof.
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1

open Polynomial
open OMA.S_arxiv_2009_08622

open Classical in
/-- Kummer injectivity for the two-descent map `(x, y) ↦ x - θ` into `L` modulo squares. -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    ∀ (x₁ y₁ : RatFunc ℚ) (h₁ : (genericCurve P).Nonsingular x₁ y₁)
      (x₂ y₂ : RatFunc ℚ) (h₂ : (genericCurve P).Nonsingular x₂ y₂),
      y₁ ≠ 0 → y₂ ≠ 0 →
      (∃ w : AdjoinRoot g,
        AdjoinRoot.of g x₁ - AdjoinRoot.root g = (AdjoinRoot.of g x₂ - AdjoinRoot.root g) * w ^ 2) →
      ∃ r : (genericCurve P).Point,
        (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ : (genericCurve P).Point) =
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ + 2 • r

/-- Finite image of the two-descent map: finitely many affine points with `y ≠ 0`
represent every square class `x - θ` that occurs. -/
def H2 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    ∃ F : Finset (RatFunc ℚ × RatFunc ℚ),
      (∀ z ∈ F, z.2 ≠ 0 ∧ (genericCurve P).Nonsingular z.1 z.2) ∧
      ∀ (x y : RatFunc ℚ), (genericCurve P).Nonsingular x y → y ≠ 0 →
        ∃ z ∈ F, ∃ w : AdjoinRoot g,
          AdjoinRoot.of g x - AdjoinRoot.root g = (AdjoinRoot.of g z.1 - AdjoinRoot.root g) * w ^ 2

theorem cubic_ne_zero (a b : RatFunc ℚ) : (X ^ 3 + C a * X + C b : (RatFunc ℚ)[X]) ≠ 0 := by
  intro h
  have := congrArg (fun p => Polynomial.coeff p 3) h
  simp at this

theorem root_of_y_zero (P : Model) (x : RatFunc ℚ) (h : (genericCurve P).Nonsingular x 0) :
    x ∈ (X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ : (RatFunc ℚ)[X]).roots := by
  rw [Polynomial.mem_roots (cubic_ne_zero _ _), Polynomial.IsRoot.def]
  have he := (WeierstrassCurve.Affine.equation_iff x 0).mp h.1
  have ha1 : (genericCurve P).a₁ = 0 := rfl
  have ha2 : (genericCurve P).a₂ = 0 := rfl
  have ha3 : (genericCurve P).a₃ = 0 := rfl
  rw [ha1, ha2, ha3] at he
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  linear_combination -he

open Classical in
theorem main : H1 → H2 → OMA.R_arxiv_2009_08622_R1_H1_R1.H1 := by
  intro h1 h2 P hP
  obtain ⟨F, hF, hcov⟩ := h2 P hP
  set g : (RatFunc ℚ)[X] := X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ with hg
  let mk : RatFunc ℚ × RatFunc ℚ → (genericCurve P).Point := fun z =>
    if h : (genericCurve P).Nonsingular z.1 z.2 then
      WeierstrassCurve.Affine.Point.some z.1 z.2 h else 0
  refine ⟨F.image mk ∪ (g.roots.toFinset.image (fun t => mk (t, 0))) ∪ {0}, ?_⟩
  intro p
  cases p with
  | zero =>
    refine ⟨0, by simp, 0, ?_⟩
    show (0 : (genericCurve P).Point) = 0 + 2 • 0
    simp
  | some x y h =>
    by_cases hy : y = 0
    · subst hy
      refine ⟨mk (x, 0), ?_, 0, ?_⟩
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        apply Finset.mem_image_of_mem
        rw [Multiset.mem_toFinset]
        exact root_of_y_zero P x h
      · simp only [mk, dif_pos h]
        rw [nsmul_zero, add_zero]
    · obtain ⟨z, hz, w, hw⟩ := hcov x y h hy
      obtain ⟨hz2, hzn⟩ := hF z hz
      obtain ⟨r, hr⟩ := h1 P hP x y h z.1 z.2 hzn hy hz2 ⟨w, hw⟩
      refine ⟨mk z, ?_, r, ?_⟩
      · apply Finset.mem_union_left
        apply Finset.mem_union_left
        exact Finset.mem_image_of_mem _ hz
      · simp only [mk, dif_pos hzn]
        exact hr

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1
