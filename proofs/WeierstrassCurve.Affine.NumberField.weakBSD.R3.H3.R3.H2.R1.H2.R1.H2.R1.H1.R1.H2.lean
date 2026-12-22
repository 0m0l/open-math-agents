import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @GearoidDC
-- Reduction by @theopavlove. Coordinate injection adapted from @byenow,
-- proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H1.R1.H2.R1.H1.lean (#153368).
-- Duplication identities from the @theopavlove assembly
-- proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R3.H1.lean,
-- (c) Michael Stoll and Mathlib contributors, Apache-2.0.
-- A nonzero point killed by three doubles to its negative. Equality of the
-- x-coordinates gives a quartic, and each root admits only finitely many y.

namespace WeierstrassCurve.Affine.ThreeFinite
open Polynomial
open scoped Classical
variable {R F : Type*} [CommRing R] [Field F] {W' : Affine R} {W : Affine F} [DecidableEq F]

lemma den_duplication_eq {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = (2 * y + W'.a₁ * x + W'.a₃) ^ 2 := by
  have Heq := (W'.equation_iff x y).mp h
  simp only [b₂, b₄, b₆]
  linear_combination -4 * Heq


lemma den_duplication_eq_zero_iff [IsReduced R] {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = 0 ↔ y = W'.negY x y := by
  rw [den_duplication_eq h, sq_eq_zero_iff, negY]
  grind only


lemma addX_self_of_Y_ne {x y : F} (h : W.Equation x y) (hn : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) =
      (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
  have aux {a b c : F} (h : a ≠ 0) : a ^ 2 * (b * (c / a)) = a * b * c := by field
  have hn' := (den_duplication_eq_zero_iff h).not.mpr hn
  refine mul_left_cancel₀ hn' ?_
  have hn'' : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    rw [den_duplication_eq h] at hn'
    grind
  rw [mul_div_cancel₀ _ hn', addX, sub_sub, sub_sub, mul_sub, mul_add]
  simp only [slope, ↓reduceIte, hn]
  rw [negY, show y - (-y - W.a₁ * x - W.a₃) = 2 * y + W.a₁ * x + W.a₃ by ring, div_pow]
  nth_rewrite 1 2 [den_duplication_eq h]
  rw [mul_div_cancel₀ _ <| pow_ne_zero 2 hn'', aux hn'', b₂, b₄, b₆, b₈]
  linear_combination -W.a₁ ^ 2 * (W.equation_iff x y).mp h



lemma quartic {x y : F} (h : W.Nonsingular x y) (hp : (3 : ℕ) • Point.some x y h = 0) :
    3*x^4 + W.b₂*x^3 + 3*W.b₄*x^2 + 3*W.b₆*x + W.b₈ = 0 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, add_smul, one_smul, two_smul] at hp
  have hn : y ≠ W.negY x y := by
    intro he
    rw [Point.add_of_Y_eq rfl he, zero_add] at hp
    exact Point.some_ne_zero h hp
  have hd := eq_neg_of_add_eq_zero_left hp
  rw [Point.add_self_of_Y_ne hn, Point.neg_some] at hd
  have hx := (Point.some.inj hd).1
  rw [addX_self_of_Y_ne h.1 hn] at hx
  have he := (div_eq_iff ((den_duplication_eq_zero_iff h.1).not.mpr hn)).mp hx
  linear_combination -he

lemma finite_three (E : Affine F) [CharZero F] :
    Finite {P : E.Point // (3 : ℕ) • P = 0} := by
  let q : F[X] := C 3 * X^4 + C E.b₂ * X^3 + C (3*E.b₄) * X^2 + C (3*E.b₆) * X + C E.b₈
  have hq : q ≠ 0 := by
    intro hz
    have hc : q.coeff 4 = 3 := by
      simp only [q, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    rw [hz, coeff_zero] at hc
    norm_num at hc
  let Xset : Finset F := q.roots.toFinset
  let Ypoly (x : F) : F[X] :=
    X ^ 2 + C (E.a₁ * x + E.a₃) * X -
      C (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆)
  have hYpoly_ne (x : F) : Ypoly x ≠ 0 := by
    intro h0
    have hcoeff2 : (Ypoly x).coeff 2 = 1 := by
      simp only [Ypoly, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    rw [h0, coeff_zero] at hcoeff2
    exact zero_ne_one hcoeff2
  let coordMap : {P : E.Point // (3 : ℕ) • P = 0} →
      Option (Σ x : Xset, (Ypoly x.1).roots.toFinset) := fun ⟨P, hP⟩ ↦
    match P with
    | 0 => none
    | Point.some x y h =>
      have hx : x ∈ Xset := by
        simp only [Xset, Multiset.mem_toFinset, Polynomial.mem_roots hq, IsRoot.def,
          q, eval_add, eval_mul, eval_pow, eval_C, eval_X]
        exact quartic h hP
      have hy : y ∈ (Ypoly x).roots.toFinset := by
        have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
        simp only [Multiset.mem_toFinset, Polynomial.mem_roots (hYpoly_ne x), IsRoot.def,
          Ypoly, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
        linear_combination heq
      some ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  have hinj : Function.Injective coordMap := by
    rintro ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ hEq
    apply Subtype.ext
    cases P₁ with
    | zero =>
      cases P₂ with
      | zero => rfl
      | some x₂ y₂ h₂ => simp [coordMap] at hEq
    | some x₁ y₁ h₁ =>
      cases P₂ with
      | zero => simp [coordMap] at hEq
      | some x₂ y₂ h₂ =>
        simp only [coordMap, Option.some.injEq, Sigma.mk.injEq, Subtype.mk.injEq] at hEq
        obtain ⟨rfl, hy_heq⟩ := hEq
        have hy_eq : y₁ = y₂ := by
          have := eq_of_heq hy_heq
          exact congrArg Subtype.val this
        subst hy_eq
        rfl
  exact Finite.of_injective coordMap hinj

end WeierstrassCurve.Affine.ThreeFinite

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro K _ _ _ E _
  exact WeierstrassCurve.Affine.ThreeFinite.finite_three (E.baseChange (AlgebraicClosure K))
