import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H1_R1
import Mathlib

/-!
# Proof of `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H3.R1.H1.R1.H2`

Constructs the naive logarithmic Weil height `h : E.Point → ℝ` on an elliptic curve `E` over a
number field `K` (`h 0 = 0`, `h (some x y _) = Height.logHeight₁ x`), and proves all four
Mordell–Weil descent axioms:
1. Nonnegativity (`Height.zero_le_logHeight₁`).
2. Northcott finiteness (`Height.finite_setOfPred_logHeight₁_le` + at most 2 values of `y` per `x`).
3. Approximate parallelogram law `|h (P + Q) + h (P - Q) - 2 * h P - 2 * h Q| ≤ C`, derived from
   `WeierstrassCurve.abs_logHeight_addSubMap_sub_two_mul_logHeight_le`, the projective identity
   `(addSubMap E).eval (P.sym2x Q) = c • (P + Q).sym2x (P - Q)`, and the placewise comparison
   `|logHeight (P.sym2x Q) - (h P + h Q)| ≤ totalWeight K * log 2`.
4. Duplication (`Q = P`) and translation (`h (P - Q) ≤ h (P + Q) + h (P - Q)`) bounds follow
   immediately from the approximate parallelogram law and nonnegativity.
-/

namespace WeakBSD_WeilHeight

open WeierstrassCurve WeierstrassCurve.Affine Height

section Algebra

variable {K : Type*} [Field K] [DecidableEq K] (E : WeierstrassCurve.Affine K) [E.IsElliptic]

private lemma eval_addSubMap_vec (s t u : K) :
    (fun i => (E.addSubMap i).eval ![s, t, u]) =
      ![s ^ 2 - E.b₄ * s * u - E.b₆ * t * u - E.b₈ * u ^ 2,
        2 * t * s + E.b₂ * s * u + E.b₄ * t * u + E.b₆ * u ^ 2,
        t ^ 2 - 4 * s * u] := by
  ext i
  fin_cases i <;>
    simp [WeierstrassCurve.addSubMap, MvPolynomial.eval_X, MvPolynomial.eval_C]

private lemma addSubMap_sym2x_eq_smul (P Q : E.Point) :
    ∃ c : K, c ≠ 0 ∧
      (fun i => (E.addSubMap i).eval (P.sym2x Q)) = c • (P + Q).sym2x (P - Q) := by
  cases P with
  | zero =>
    cases Q with
    | zero =>
      refine ⟨1, one_ne_zero, ?_⟩
      change (fun i => (E.addSubMap i).eval ((0 : E.Point).sym2x 0)) =
        (1 : K) • ((0 : E.Point) + 0).sym2x (0 - 0)
      rw [zero_add, sub_zero, Affine.Point.sym2x_zero_zero, eval_addSubMap_vec]
      ext i; fin_cases i <;> simp
    | some x y h =>
      refine ⟨1, one_ne_zero, ?_⟩
      change (fun i => (E.addSubMap i).eval ((0 : E.Point).sym2x (.some x y h))) =
        (1 : K) • ((0 : E.Point) + .some x y h).sym2x (0 - .some x y h)
      rw [zero_add, zero_sub, Affine.Point.sym2x_zero_some, Affine.Point.sym2x_neg_right,
        Affine.Point.sym2x_some_some, eval_addSubMap_vec]
      ext i; fin_cases i <;> simp <;> ring
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      refine ⟨1, one_ne_zero, ?_⟩
      change (fun i => (E.addSubMap i).eval ((.some x₁ y₁ h₁ : E.Point).sym2x 0)) =
        (1 : K) • ((.some x₁ y₁ h₁ : E.Point) + 0).sym2x (.some x₁ y₁ h₁ - 0)
      rw [add_zero, sub_zero, Affine.Point.sym2x_some_zero, Affine.Point.sym2x_some_some,
        eval_addSubMap_vec]
      ext i; fin_cases i <;> simp <;> ring
    | some x₂ y₂ h₂ =>
      have hEq1 : y₁ ^ 2 + E.a₁ * x₁ * y₁ + E.a₃ * y₁ -
          (x₁ ^ 3 + E.a₂ * x₁ ^ 2 + E.a₄ * x₁ + E.a₆) = 0 := by
        have h := (E.equation_iff x₁ y₁).mp h₁.1
        linear_combination h
      have hEq2 : y₂ ^ 2 + E.a₁ * x₂ * y₂ + E.a₃ * y₂ -
          (x₂ ^ 3 + E.a₂ * x₂ ^ 2 + E.a₄ * x₂ + E.a₆) = 0 := by
        have h := (E.equation_iff x₂ y₂).mp h₂.1
        linear_combination h
      by_cases hx : x₁ = x₂
      · subst hx
        have hself : ∀ (R : E.Point), R = .some x₁ y₁ h₁ →
            ∃ c : K, c ≠ 0 ∧
              (fun i => (E.addSubMap i).eval (R.sym2x R)) = c • (R + R).sym2x 0 := by
          intro R hR
          subst hR
          rw [Affine.Point.sym2x_some_some, eval_addSubMap_vec]
          set d : K := 2 * y₁ + E.a₁ * x₁ + E.a₃
          have hD1 : 2 * (x₁ + x₁) * (x₁ * x₁) + E.b₂ * (x₁ * x₁) * 1 +
              E.b₄ * (x₁ + x₁) * 1 + E.b₆ * 1 ^ 2 = d ^ 2 := by
            simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, d]
            linear_combination -4 * hEq1
          have hD2 : (x₁ + x₁) ^ 2 - 4 * (x₁ * x₁) * 1 = 0 := by ring
          by_cases hd : y₁ = E.negY x₁ y₁
          · have hd0 : d = 0 := by
              simp only [WeierstrassCurve.Affine.negY] at hd
              dsimp only [d]
              linear_combination hd
            have h2R : (Affine.Point.some x₁ y₁ h₁ : E.Point) + .some x₁ y₁ h₁ = 0 :=
              Affine.Point.add_of_Y_eq rfl hd
            rw [h2R, Affine.Point.sym2x_zero_zero]
            have hne := E.addSubMap_ne_zero (Affine.Point.sym2x_ne_zero (.some x₁ y₁ h₁) (.some x₁ y₁ h₁))
            rw [Affine.Point.sym2x_some_some, eval_addSubMap_vec] at hne
            set c0 : K := (x₁ * x₁) ^ 2 - E.b₄ * (x₁ * x₁) * 1 -
              E.b₆ * (x₁ + x₁) * 1 - E.b₈ * 1 ^ 2
            have hc0 : c0 ≠ 0 := by
              intro h0
              apply hne
              ext i
              fin_cases i
              · simpa [c0] using h0
              · simpa [hd0] using hD1
              · simpa using hD2
            refine ⟨c0, hc0, ?_⟩
            ext i
            fin_cases i
            · simp [c0]
            · simpa [hd0] using hD1
            · simpa using hD2
          · have hd_ne : d ≠ 0 := by
              intro h0
              apply hd
              simp only [WeierstrassCurve.Affine.negY]
              dsimp only [d] at h0
              linear_combination h0
            have h2R : (Affine.Point.some x₁ y₁ h₁ : E.Point) + .some x₁ y₁ h₁ =
                .some (E.addX x₁ x₁ (E.slope x₁ x₁ y₁ y₁))
                  (E.addY x₁ x₁ y₁ (E.slope x₁ x₁ y₁ y₁))
                  (E.nonsingular_add h₁ h₁ (fun hxy => hd hxy.2)) :=
              Affine.Point.add_self_of_Y_ne hd
            rw [h2R, Affine.Point.sym2x_some_zero]
            refine ⟨d ^ 2, pow_ne_zero 2 hd_ne, ?_⟩
            have hslope : E.slope x₁ x₁ y₁ y₁ =
                (3 * x₁ ^ 2 + 2 * E.a₂ * x₁ + E.a₄ - E.a₁ * y₁) / d := by
              rw [E.slope_of_Y_ne rfl hd]
              simp only [WeierstrassCurve.Affine.negY, d]
              congr 1 <;> ring
            have hx2 : d ^ 2 * E.addX x₁ x₁ (E.slope x₁ x₁ y₁ y₁) =
                (x₁ * x₁) ^ 2 - E.b₄ * (x₁ * x₁) * 1 - E.b₆ * (x₁ + x₁) * 1 - E.b₈ * 1 ^ 2 := by
              rw [WeierstrassCurve.Affine.addX, hslope]
              have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd_ne
              field_simp [hd_ne, hd2]
              simp only [WeierstrassCurve.b₈, WeierstrassCurve.b₆, WeierstrassCurve.b₄, d]
              linear_combination -(E.a₁ ^ 2 + 4 * E.a₂ + 8 * x₁) * hEq1
            ext i
            fin_cases i
            · simpa using hx2.symm
            · simpa using hD1
            · simpa using hD2
        by_cases hy : y₁ = E.negY x₁ y₂
        · have hQneg : (Affine.Point.some x₁ y₂ h₂ : E.Point) = -.some x₁ y₁ h₁ := by
            have h12 : y₂ = E.negY x₁ y₁ := by
              simp only [WeierstrassCurve.Affine.negY] at hy ⊢
              linear_combination hy
            rw [Affine.Point.neg_some]
            simp only [Affine.Point.some.injEq, true_and]
            exact h12
          rw [hQneg, Affine.Point.sym2x_neg_right, add_neg_cancel, sub_neg_eq_add,
            Affine.Point.sym2x_comm 0]
          exact hself (.some x₁ y₁ h₁) rfl
        · have hy12 : y₁ = y₂ := E.Y_eq_of_Y_ne h₁.1 h₂.1 rfl hy
          subst hy12
          rw [sub_self]
          exact hself (.some x₁ y₁ h₁) rfl
      · have hdx_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        have hadd : (Affine.Point.some x₁ y₁ h₁ : E.Point) + .some x₂ y₂ h₂ =
            .some (E.addX x₁ x₂ (E.slope x₁ x₂ y₁ y₂))
              (E.addY x₁ x₂ y₁ (E.slope x₁ x₂ y₁ y₂))
              (E.nonsingular_add h₁ h₂ (fun hxy => hx hxy.1)) :=
          Affine.Point.add_of_X_ne hx
        have hneg2 : -(Affine.Point.some x₂ y₂ h₂ : E.Point) =
            .some x₂ (E.negY x₂ y₂) ((E.nonsingular_neg x₂ y₂).mpr h₂) := Affine.Point.neg_some h₂
        have hsub : (Affine.Point.some x₁ y₁ h₁ : E.Point) - .some x₂ y₂ h₂ =
            .some (E.addX x₁ x₂ (E.slope x₁ x₂ y₁ (E.negY x₂ y₂)))
              (E.addY x₁ x₂ y₁ (E.slope x₁ x₂ y₁ (E.negY x₂ y₂)))
              (E.nonsingular_add h₁ ((E.nonsingular_neg x₂ y₂).mpr h₂) (fun hxy => hx hxy.1)) := by
          rw [sub_eq_add_neg, hneg2]
          exact Affine.Point.add_of_X_ne hx
        rw [hadd, hsub, Affine.Point.sym2x_some_some, Affine.Point.sym2x_some_some,
          eval_addSubMap_vec]
        set dx : K := x₁ - x₂
        have hdx2_ne : dx ^ 2 ≠ 0 := pow_ne_zero 2 hdx_ne
        refine ⟨dx ^ 2, hdx2_ne, ?_⟩
        set y₂n : K := E.negY x₂ y₂
        have hlp : E.slope x₁ x₂ y₁ y₂ = (y₁ - y₂) / dx := E.slope_of_X_ne hx
        have hlm : E.slope x₁ x₂ y₁ y₂n = (y₁ - y₂n) / dx := E.slope_of_X_ne hx
        set xp := E.addX x₁ x₂ (E.slope x₁ x₂ y₁ y₂)
        set xm := E.addX x₁ x₂ (E.slope x₁ x₂ y₁ y₂n)
        have hxp_eq : dx ^ 2 * xp =
            (y₁ - y₂) ^ 2 + E.a₁ * (y₁ - y₂) * dx - (E.a₂ + x₁ + x₂) * dx ^ 2 := by
          dsimp only [xp]
          rw [WeierstrassCurve.Affine.addX, hlp]
          field_simp [hdx_ne, hdx2_ne]
          ring
        have hxm_eq : dx ^ 2 * xm =
            (y₁ - y₂n) ^ 2 + E.a₁ * (y₁ - y₂n) * dx - (E.a₂ + x₁ + x₂) * dx ^ 2 := by
          dsimp only [xm]
          rw [WeierstrassCurve.Affine.addX, hlm]
          field_simp [hdx_ne, hdx2_ne]
          ring
        have hcoord1 : dx ^ 2 * (xp + xm) =
            2 * (x₁ + x₂) * (x₁ * x₂) + E.b₂ * (x₁ * x₂) * 1 +
              E.b₄ * (x₁ + x₂) * 1 + E.b₆ * 1 ^ 2 := by
          rw [mul_add, hxp_eq, hxm_eq]
          simp only [y₂n, WeierstrassCurve.Affine.negY, dx, WeierstrassCurve.b₂,
            WeierstrassCurve.b₄, WeierstrassCurve.b₆]
          linear_combination 2 * hEq1 + 2 * hEq2
        have hcoord0 : dx ^ 2 * (xp * xm) =
            (x₁ * x₂) ^ 2 - E.b₄ * (x₁ * x₂) * 1 - E.b₆ * (x₁ + x₂) * 1 - E.b₈ * 1 ^ 2 := by
          apply mul_left_cancel₀ hdx2_ne
          have hmul : dx ^ 2 * (dx ^ 2 * (xp * xm)) = (dx ^ 2 * xp) * (dx ^ 2 * xm) := by ring
          rw [hmul, hxp_eq, hxm_eq]
          simp only [y₂n, WeierstrassCurve.Affine.negY, dx, WeierstrassCurve.b₄,
            WeierstrassCurve.b₆, WeierstrassCurve.b₈]
          linear_combination
            (E.a₁ ^ 2 * x₁ * x₂ - E.a₁ ^ 2 * x₂ ^ 2 + E.a₁ * E.a₃ * x₁ - E.a₁ * E.a₃ * x₂ +
              E.a₁ * x₁ * y₁ - 2 * E.a₁ * x₂ * y₂ - E.a₂ * x₁ ^ 2 + 4 * E.a₂ * x₁ * x₂ -
              2 * E.a₂ * x₂ ^ 2 + E.a₃ * y₁ - 2 * E.a₃ * y₂ + E.a₄ * x₁ + E.a₆ - x₁ ^ 3 +
              2 * x₁ ^ 2 * x₂ + 2 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3 + y₁ ^ 2 - 2 * y₂ ^ 2) * hEq1 +
            (-E.a₁ ^ 2 * x₁ ^ 2 + E.a₁ ^ 2 * x₁ * x₂ - E.a₁ * E.a₃ * x₁ + E.a₁ * E.a₃ * x₂ +
              E.a₁ * x₂ * y₂ - 4 * E.a₂ * x₁ ^ 2 + 4 * E.a₂ * x₁ * x₂ - E.a₂ * x₂ ^ 2 +
              E.a₃ * y₂ - 2 * E.a₄ * x₁ + E.a₄ * x₂ - E.a₆ - 4 * x₁ ^ 3 + 2 * x₁ ^ 2 * x₂ +
              2 * x₁ * x₂ ^ 2 - x₂ ^ 3 + y₂ ^ 2) * hEq2
        ext i
        fin_cases i
        · simpa using hcoord0.symm
        · simpa using hcoord1.symm
        · simp [dx]; ring

end Algebra

section PlacewiseHeight

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

private lemma iSup_fin3_vec (a b c : ℝ) :
    (⨆ i : Fin 3, ![a, b, c] i) = max a (max b c) := by
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  · refine max_le ?_ (max_le ?_ ?_)
    · exact le_ciSup (f := ![a, b, c]) (Set.finite_range _).bddAbove (0 : Fin 3)
    · exact le_ciSup (f := ![a, b, c]) (Set.finite_range _).bddAbove (1 : Fin 3)
    · exact le_ciSup (f := ![a, b, c]) (Set.finite_range _).bddAbove (2 : Fin 3)

private lemma iSup_sym2_nonarch (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) (x y : K) :
    (⨆ i : Fin 3, v (![x * y, x + y, 1] i)) = max (v x) 1 * max (v y) 1 := by
  have hvec : (fun i : Fin 3 => v (![x * y, x + y, 1] i)) = ![v (x * y), v (x + y), 1] := by
    ext i; fin_cases i <;> simp
  rw [hvec, iSup_fin3_vec]
  have hx0 : 0 ≤ v x := v.nonneg x
  have hy0 : 0 ≤ v y := v.nonneg y
  have h1 : 1 ≤ max (v x) 1 := le_max_right _ _
  have h2 : 1 ≤ max (v y) 1 := le_max_right _ _
  apply le_antisymm
  · refine max_le ?_ (max_le ?_ ?_)
    · rw [map_mul]
      exact mul_le_mul (le_max_left _ _) (le_max_left _ _) hy0 (le_trans zero_le_one h1)
    · refine (hv x y).trans (max_le ?_ ?_)
      · calc v x ≤ max (v x) 1 := le_max_left _ _
          _ = max (v x) 1 * 1 := (mul_one _).symm
          _ ≤ max (v x) 1 * max (v y) 1 := mul_le_mul_of_nonneg_left h2 (le_trans zero_le_one h1)
      · calc v y ≤ max (v y) 1 := le_max_left _ _
          _ = 1 * max (v y) 1 := (one_mul _).symm
          _ ≤ max (v x) 1 * max (v y) 1 := mul_le_mul_of_nonneg_right h1 (le_trans zero_le_one h2)
    · exact one_le_mul_of_one_le_of_one_le h1 h2
  · rcases le_or_gt (v x) 1 with hx | hx <;> rcases le_or_gt (v y) 1 with hy | hy
    · rw [max_eq_right hx, max_eq_right hy, one_mul]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    · rw [max_eq_right hx, max_eq_left hy.le, one_mul]
      have hxy : v y ≤ v (x + y) := by
        have htri : v y ≤ max (v (x + y)) (v x) := by
          have h := hv (x + y) (-x)
          simpa [add_neg_cancel_left, map_neg_eq_map] using h
        rcases max_cases (v (x + y)) (v x) with ⟨heq, _⟩ | ⟨heq, _⟩
        · linarith
        · linarith
      exact le_trans hxy (le_trans (le_max_left _ _) (le_max_right _ _))
    · rw [max_eq_left hx.le, max_eq_right hy, mul_one]
      have hxy : v x ≤ v (x + y) := by
        have htri : v x ≤ max (v (x + y)) (v y) := by
          have h := hv (x + y) (-y)
          simpa [add_neg_cancel_right, map_neg_eq_map] using h
        rcases max_cases (v (x + y)) (v y) with ⟨heq, _⟩ | ⟨heq, _⟩
        · linarith
        · linarith
      exact le_trans hxy (le_trans (le_max_left _ _) (le_max_right _ _))
    · rw [max_eq_left hx.le, max_eq_left hy.le, ← map_mul]
      exact le_max_left _ _

private lemma iSup_sym2_arch_bounds (v : AbsoluteValue K ℝ) (x y : K) :
    (1 / 2 : ℝ) * (max (v x) 1 * max (v y) 1) ≤ (⨆ i : Fin 3, v (![x * y, x + y, 1] i)) ∧
      (⨆ i : Fin 3, v (![x * y, x + y, 1] i)) ≤ 2 * (max (v x) 1 * max (v y) 1) := by
  have hvec : (fun i : Fin 3 => v (![x * y, x + y, 1] i)) = ![v (x * y), v (x + y), 1] := by
    ext i; fin_cases i <;> simp
  rw [hvec, iSup_fin3_vec]
  have hx0 : 0 ≤ v x := v.nonneg x
  have hy0 : 0 ≤ v y := v.nonneg y
  have h1 : 1 ≤ max (v x) 1 := le_max_right _ _
  have h2 : 1 ≤ max (v y) 1 := le_max_right _ _
  constructor
  · rcases le_or_gt (v x) 1 with hx | hx <;> rcases le_or_gt (v y) 1 with hy | hy
    · rw [max_eq_right hx, max_eq_right hy, one_mul]
      have : (1 / 2 : ℝ) * 1 ≤ 1 := by norm_num
      exact le_trans this (le_trans (le_max_right _ _) (le_max_right _ _))
    · rw [max_eq_right hx, max_eq_left hy.le, one_mul]
      by_cases hx2 : (1 / 2 : ℝ) ≤ v x
      · have : (1 / 2 : ℝ) * v y ≤ v (x * y) := by
          rw [map_mul]; nlinarith
        exact le_trans this (le_max_left _ _)
      · have htri : v y ≤ v (x + y) + v x := by
          have h := v.add_le (x + y) (-x)
          simpa [add_neg_cancel_left, map_neg_eq_map] using h
        have : (1 / 2 : ℝ) * v y ≤ v (x + y) := by nlinarith
        exact le_trans this (le_trans (le_max_left _ _) (le_max_right _ _))
    · rw [max_eq_left hx.le, max_eq_right hy, mul_one]
      by_cases hy2 : (1 / 2 : ℝ) ≤ v y
      · have : (1 / 2 : ℝ) * v x ≤ v (x * y) := by
          rw [map_mul]; nlinarith
        exact le_trans this (le_max_left _ _)
      · have htri : v x ≤ v (x + y) + v y := by
          have h := v.add_le (x + y) (-y)
          simpa [add_neg_cancel_right, map_neg_eq_map] using h
        have : (1 / 2 : ℝ) * v x ≤ v (x + y) := by nlinarith
        exact le_trans this (le_trans (le_max_left _ _) (le_max_right _ _))
    · rw [max_eq_left hx.le, max_eq_left hy.le]
      have : (1 / 2 : ℝ) * (v x * v y) ≤ v (x * y) := by
        rw [map_mul]; nlinarith
      exact le_trans this (le_max_left _ _)
  · refine max_le ?_ (max_le ?_ ?_)
    · rw [map_mul]
      have hm : v x * v y ≤ max (v x) 1 * max (v y) 1 :=
        mul_le_mul (le_max_left _ _) (le_max_left _ _) hy0 (le_trans zero_le_one h1)
      nlinarith
    · have htri : v (x + y) ≤ v x + v y := v.add_le x y
      have ha : v x ≤ max (v x) 1 := le_max_left _ _
      have hb : v y ≤ max (v y) 1 := le_max_left _ _
      nlinarith
    · nlinarith

private lemma abs_logHeight_sym2_pair (x y : K) :
    |logHeight ![x * y, x + y, 1] - (logHeight₁ x + logHeight₁ y)| ≤
      (totalWeight K : ℝ) * Real.log 2 := by
  have hne : (![x * y, x + y, 1] : Fin 3 → K) ≠ 0 := by
    intro h0
    have h2 := congrFun h0 2
    simp at h2
  have hmul_eq : mulHeight ![x * y, x + y, 1] =
      (AdmissibleAbsValues.archAbsVal.map fun v => ⨆ i : Fin 3, v (![x * y, x + y, 1] i)).prod *
        ∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal, ⨆ i : Fin 3, v.1 (![x * y, x + y, 1] i) :=
    mulHeight_eq hne
  have hx_eq : mulHeight₁ x =
      (AdmissibleAbsValues.archAbsVal.map fun v => max (v x) 1).prod *
        ∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal, max (v.1 x) 1 := mulHeight₁_eq x
  have hy_eq : mulHeight₁ y =
      (AdmissibleAbsValues.archAbsVal.map fun v => max (v y) 1).prod *
        ∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal, max (v.1 y) 1 := mulHeight₁_eq y
  have hnonarch :
      (∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal, ⨆ i : Fin 3, v.1 (![x * y, x + y, 1] i)) =
        (∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal, max (v.1 x) 1) *
          (∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal, max (v.1 y) 1) := by
    have hpt : (fun v : AdmissibleAbsValues.nonarchAbsVal =>
        ⨆ i : Fin 3, v.1 (![x * y, x + y, 1] i)) =
        fun v => max (v.1 x) 1 * max (v.1 y) 1 := by
      ext v
      exact iSup_sym2_nonarch v.1 (AdmissibleAbsValues.isNonarchimedean v.1 v.2) x y
    rw [hpt]
    have hsup : ∀ z : K, (fun v : AdmissibleAbsValues.nonarchAbsVal => max (v.1 z) 1).HasFiniteMulSupport := by
      intro z
      rcases eq_or_ne z 0 with rfl | hz
      · simp [Function.HasFiniteMulSupport]
      · fun_prop
    exact finprod_mul_distrib (hsup x) (hsup y)
  have harch_lo : (1 / 2 : ℝ) ^ totalWeight K *
      ((AdmissibleAbsValues.archAbsVal.map fun v => max (v x) 1).prod *
        (AdmissibleAbsValues.archAbsVal.map fun v => max (v y) 1).prod) ≤
      (AdmissibleAbsValues.archAbsVal.map fun v => ⨆ i : Fin 3, v (![x * y, x + y, 1] i)).prod := by
    rw [← Multiset.prod_map_mul]
    have hconst : (1 / 2 : ℝ) ^ totalWeight K =
        ((AdmissibleAbsValues.archAbsVal (K := K)).map fun _ => (1 / 2 : ℝ)).prod := by
      simp [totalWeight]
    rw [hconst, ← Multiset.prod_map_mul]
    exact Multiset.prod_map_le_prod_map₀ _ _
      (fun v _ => mul_nonneg (by positivity)
        (mul_nonneg (le_trans zero_le_one (le_max_right _ _))
          (le_trans zero_le_one (le_max_right _ _))))
      (fun v _ => (iSup_sym2_arch_bounds v x y).1)
  have harch_hi :
      (AdmissibleAbsValues.archAbsVal.map fun v => ⨆ i : Fin 3, v (![x * y, x + y, 1] i)).prod ≤
      (2 : ℝ) ^ totalWeight K *
        ((AdmissibleAbsValues.archAbsVal.map fun v => max (v x) 1).prod *
          (AdmissibleAbsValues.archAbsVal.map fun v => max (v y) 1).prod) := by
    rw [← Multiset.prod_map_mul]
    have hconst : (2 : ℝ) ^ totalWeight K =
        ((AdmissibleAbsValues.archAbsVal (K := K)).map fun _ => (2 : ℝ)).prod := by
      simp [totalWeight]
    rw [hconst, ← Multiset.prod_map_mul]
    exact Multiset.prod_map_le_prod_map₀ _ _
      (fun v _ => le_trans (mul_nonneg (by positivity)
        (mul_nonneg (le_trans zero_le_one (le_max_right _ _))
          (le_trans zero_le_one (le_max_right _ _)))) (iSup_sym2_arch_bounds v x y).1)
      (fun v _ => (iSup_sym2_arch_bounds v x y).2)
  have hna_nonneg : 0 ≤ (∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal, max (v.1 x) 1) *
      (∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal, max (v.1 y) 1) := by
    exact mul_nonneg (finprod_nonneg fun v => le_trans zero_le_one (le_max_right _ _))
      (finprod_nonneg fun v => le_trans zero_le_one (le_max_right _ _))
  have hlo : (1 / 2 : ℝ) ^ totalWeight K * (mulHeight₁ x * mulHeight₁ y) ≤
      mulHeight ![x * y, x + y, 1] := by
    rw [hmul_eq, hnonarch, hx_eq, hy_eq]
    have hrearr :
        (1 / 2 : ℝ) ^ totalWeight K *
          ((AdmissibleAbsValues.archAbsVal.map fun v => max (v x) 1).prod *
            (∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal, max (v.1 x) 1) *
            ((AdmissibleAbsValues.archAbsVal.map fun v => max (v y) 1).prod *
              (∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal, max (v.1 y) 1))) =
        ((1 / 2 : ℝ) ^ totalWeight K *
          ((AdmissibleAbsValues.archAbsVal.map fun v => max (v x) 1).prod *
            (AdmissibleAbsValues.archAbsVal.map fun v => max (v y) 1).prod)) *
          ((∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal, max (v.1 x) 1) *
            (∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal, max (v.1 y) 1)) := by ring
    rw [hrearr]
    exact mul_le_mul_of_nonneg_right harch_lo hna_nonneg
  have hhi : mulHeight ![x * y, x + y, 1] ≤
      (2 : ℝ) ^ totalWeight K * (mulHeight₁ x * mulHeight₁ y) := by
    rw [hmul_eq, hnonarch, hx_eq, hy_eq]
    have hrearr :
        (2 : ℝ) ^ totalWeight K *
          ((AdmissibleAbsValues.archAbsVal.map fun v => max (v x) 1).prod *
            (∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal, max (v.1 x) 1) *
            ((AdmissibleAbsValues.archAbsVal.map fun v => max (v y) 1).prod *
              (∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal, max (v.1 y) 1))) =
        ((2 : ℝ) ^ totalWeight K *
          ((AdmissibleAbsValues.archAbsVal.map fun v => max (v x) 1).prod *
            (AdmissibleAbsValues.archAbsVal.map fun v => max (v y) 1).prod)) *
          ((∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal, max (v.1 x) 1) *
            (∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal, max (v.1 y) 1)) := by ring
    rw [hrearr]
    exact mul_le_mul_of_nonneg_right harch_hi hna_nonneg
  have hmx_pos : 0 < mulHeight₁ x := lt_of_le_of_ne (mulHeight₁_nonneg x) (mulHeight₁_ne_zero x).symm
  have hmy_pos : 0 < mulHeight₁ y := lt_of_le_of_ne (mulHeight₁_nonneg y) (mulHeight₁_ne_zero y).symm
  have hmxy_pos : 0 < mulHeight ![x * y, x + y, 1] :=
    lt_of_le_of_ne (by positivity) (mulHeight_ne_zero _).symm
  have hlog_lo := Real.log_le_log (by positivity) hlo
  have hlog_hi := Real.log_le_log hmxy_pos hhi
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hmx_pos.ne' hmy_pos.ne',
    Real.log_pow, one_div, Real.log_inv] at hlog_lo
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hmx_pos.ne' hmy_pos.ne',
    Real.log_pow] at hlog_hi
  rw [logHeight_eq_log_mulHeight, logHeight₁_eq_log_mulHeight₁, logHeight₁_eq_log_mulHeight₁]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private noncomputable def naiveH {E : WeierstrassCurve.Affine K} : E.Point → ℝ
  | 0 => 0
  | .some x _ _ => logHeight₁ x

private lemma abs_logHeight_sym2x_sub_add_le {E : WeierstrassCurve.Affine K} (P Q : E.Point) :
    |logHeight (P.sym2x Q) - (naiveH P + naiveH Q)| ≤ (totalWeight K : ℝ) * Real.log 2 := by
  have hw_nonneg : 0 ≤ (totalWeight K : ℝ) * Real.log 2 := by positivity
  cases P with
  | zero =>
    cases Q with
    | zero =>
      change |logHeight ((0 : E.Point).sym2x 0) - (0 + 0)| ≤ _
      rw [Affine.Point.sym2x_zero_zero, logHeight_cons_cons_cons_zero, logHeight_cons_cons_zero,
        logHeight_eq_zero_of_subsingleton]
      simpa using hw_nonneg
    | some x y h =>
      change |logHeight ((0 : E.Point).sym2x (.some x y h)) - (0 + logHeight₁ x)| ≤ _
      rw [Affine.Point.sym2x_zero_some, logHeight_cons_cons_cons_zero, ← logHeight₁_eq_logHeight]
      simpa using hw_nonneg
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change |logHeight ((.some x₁ y₁ h₁ : E.Point).sym2x 0) - (logHeight₁ x₁ + 0)| ≤ _
      rw [Affine.Point.sym2x_some_zero, logHeight_cons_cons_cons_zero, ← logHeight₁_eq_logHeight]
      simpa using hw_nonneg
    | some x₂ y₂ h₂ =>
      change |logHeight ((.some x₁ y₁ h₁ : E.Point).sym2x (.some x₂ y₂ h₂)) -
        (logHeight₁ x₁ + logHeight₁ x₂)| ≤ _
      rw [Affine.Point.sym2x_some_some]
      exact abs_logHeight_sym2_pair x₁ x₂

end PlacewiseHeight

private theorem target_proof :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H1_R1.H2 := by
  intro K _ _ _ E _
  refine ⟨naiveH, ?_, ?_, ?_, ?_⟩
  · intro P
    cases P with
    | zero => exact le_rfl
    | some x _ _ => exact zero_le_logHeight₁ x
  · intro B
    classical
    have hfinX : {x : K | logHeight₁ x ≤ B}.Finite :=
      NumberField.finite_setOfPred_logHeight₁_le K B
    have hfinY : ∀ x : K, {y : K | E.Equation x y}.Finite := by
      intro x
      let p : Polynomial K :=
        Polynomial.X ^ 2 + Polynomial.C (E.a₁ * x + E.a₃) * Polynomial.X -
          Polynomial.C (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆)
      have hp_ne : p ≠ 0 := by
        intro h0
        have h2 : p.coeff 2 = 1 := by
          simp only [p, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
            Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
          norm_num
        rw [h0, Polynomial.coeff_zero] at h2
        exact zero_ne_one h2
      refine (p.roots.toFinset.finite_toSet).subset fun y hy => ?_
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot]
      simp only [p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
      have heq := (E.equation_iff x y).mp hy
      linear_combination heq
    have hfinU : (insert (0 : E.Point) (⋃ x ∈ {x : K | logHeight₁ x ≤ B},
        (fun y => if h : E.Nonsingular x y then .some x y h else 0) ''
          {y : K | E.Equation x y})).Finite :=
      (hfinX.biUnion fun x _ => (hfinY x).image _).insert 0
    refine hfinU.subset fun P hP => ?_
    cases P with
    | zero =>
      exact Set.mem_insert _ _
    | some x y h =>
      refine Set.mem_insert_of_mem _ (Set.mem_biUnion hP ?_)
      refine ⟨y, h.1, ?_⟩
      simp [h]
  · obtain ⟨C, hC⟩ := E.abs_logHeight_addSubMap_sub_two_mul_logHeight_le
    let W0 : ℝ := (totalWeight K : ℝ) * Real.log 2
    refine ⟨C + 3 * W0, fun P => ?_⟩
    obtain ⟨c, hc, hmap⟩ := addSubMap_sym2x_eq_smul E P P
    have h1 := hC (P.sym2x P)
    rw [hmap, logHeight_smul_eq_logHeight _ hc, sub_self, ← two_nsmul] at h1
    have h2 := abs_logHeight_sym2x_sub_add_le (E := E) P P
    have h3 := abs_logHeight_sym2x_sub_add_le (E := E) ((2 : ℕ) • P) 0
    have h0 : naiveH (0 : E.Point) = 0 := rfl
    rw [h0, add_zero] at h3
    rw [abs_sub_le_iff] at h1 h2 h3
    linarith
  · obtain ⟨C, hC⟩ := E.abs_logHeight_addSubMap_sub_two_mul_logHeight_le
    let W0 : ℝ := (totalWeight K : ℝ) * Real.log 2
    intro Q
    refine ⟨2 * naiveH Q + C + 3 * W0, fun P => ?_⟩
    obtain ⟨c, hc, hmap⟩ := addSubMap_sym2x_eq_smul E P Q
    have h1 := hC (P.sym2x Q)
    rw [hmap, logHeight_smul_eq_logHeight _ hc] at h1
    have h2 := abs_logHeight_sym2x_sub_add_le (E := E) P Q
    have h3 := abs_logHeight_sym2x_sub_add_le (E := E) (P + Q) (P - Q)
    have hnn : 0 ≤ naiveH (P + Q) := by
      cases P + Q with
      | zero => exact le_rfl
      | some x _ _ => exact zero_le_logHeight₁ x
    rw [abs_sub_le_iff] at h1 h2 h3
    linarith

end WeakBSD_WeilHeight

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H1_R1.H2 :=
  WeakBSD_WeilHeight.target_proof
