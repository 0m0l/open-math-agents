import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1_H1_R1
import Mathlib

/-!
# Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R3.H1.R1.H1.R1.H3`

Proves that if `E` is an elliptic curve over `ℚ` and `E(ℚ) / p E(ℚ)` is trivial (`Nat.card = 1`)
for some prime `p`, then `E(ℚ)` is finite — without invoking weak Mordell–Weil:
1. Constructs the naive logarithmic Weil height `h : E.Point → ℝ` (`h 0 = 0`,
   `h (some x y _) = Height.logHeight₁ x`), which is nonnegative, satisfies Northcott finiteness
   (`Height.finite_setOfPred_logHeight₁_le`), and satisfies the approximate parallelogram law
   `|h (P + Q) + h (P - Q) - 2 * h P - 2 * h Q| ≤ C₀` via Mathlib's
   `WeierstrassCurve.abs_logHeight_addSubMap_sub_two_mul_logHeight_le`.
2. Defines Tate's canonical height `hhat P = lim_{n → ∞} 4^{-n} h (2^n • P)` using
   `cauchySeq_of_le_geometric` (`r = 1/4`), yielding `|h P - hhat P| ≤ C₀ / 3`, the exact
   parallelogram law, and quadratic scaling `hhat (m • P) = m^2 * hhat P`.
3. From `|E(ℚ) / p E(ℚ)| = 1`, every point is `p`-divisible. For any `P`, iterating `p`-division
   produces `Q k` with `p^(2k) * hhat (Q k) = hhat P`, so `h (Q k) ≤ hhat P + C₀ / 3` for all `k`.
   By Northcott finiteness and pigeonhole, `Q k₁ = Q k₂` for some `k₁ ≠ k₂`, forcing `hhat P = 0`,
   hence `h P ≤ C₀ / 3` for all `P : E.Point`. Northcott finiteness then yields `Finite E.Point`.
-/

namespace WeakBSD_TateDescent

open WeierstrassCurve WeierstrassCurve.Affine Height Filter
open scoped Topology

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
            have hne := E.addSubMap_ne_zero
              (Affine.Point.sym2x_ne_zero (.some x₁ y₁ h₁) (.some x₁ y₁ h₁))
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
        rcases max_cases (v (x + y)) (v x) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> linarith
      exact le_trans hxy (le_trans (le_max_left _ _) (le_max_right _ _))
    · rw [max_eq_left hx.le, max_eq_right hy, mul_one]
      have hxy : v x ≤ v (x + y) := by
        have htri : v x ≤ max (v (x + y)) (v y) := by
          have h := hv (x + y) (-y)
          simpa [add_neg_cancel_right, map_neg_eq_map] using h
        rcases max_cases (v (x + y)) (v y) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> linarith
      exact le_trans hxy (le_trans (le_max_left _ _) (le_max_right _ _))
    · rw [max_eq_left hx.le, max_eq_left hy.le, ← map_mul]
      exact le_max_left _ _

private lemma iSup_sym2_arch_bounds (v : AbsoluteValue K ℝ) (x y : K) :
    (1 / 2 : ℝ) * (max (v x) 1 * max (v y) 1) ≤ (⨆ i : Fin 3, v (![x * y, x + y, 1] i)) ∧
      (⨆ i : Fin 3, v (![x * y, x + y, 1] i)) ≤ 2 * (max (v x) 1 * max (v y) 1) := by
  have hvec : (fun i : Fin 3 => v (![x * y, x + y, 1] i)) = ![v (x * y), v (x + y), 1] := by
    ext i; fin_cases i <;> simp
  rw [hvec, iSup_fin3_vec]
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
      · have : (1 / 2 : ℝ) * v y ≤ v (x * y) := by rw [map_mul]; nlinarith
        exact le_trans this (le_max_left _ _)
      · have htri : v y ≤ v (x + y) + v x := by
          have h := v.add_le (x + y) (-x)
          simpa [add_neg_cancel_left, map_neg_eq_map] using h
        have : (1 / 2 : ℝ) * v y ≤ v (x + y) := by nlinarith
        exact le_trans this (le_trans (le_max_left _ _) (le_max_right _ _))
    · rw [max_eq_left hx.le, max_eq_right hy, mul_one]
      by_cases hy2 : (1 / 2 : ℝ) ≤ v y
      · have : (1 / 2 : ℝ) * v x ≤ v (x * y) := by rw [map_mul]; nlinarith
        exact le_trans this (le_max_left _ _)
      · have htri : v x ≤ v (x + y) + v y := by
          have h := v.add_le (x + y) (-y)
          simpa [add_neg_cancel_right, map_neg_eq_map] using h
        have : (1 / 2 : ℝ) * v x ≤ v (x + y) := by nlinarith
        exact le_trans this (le_trans (le_max_left _ _) (le_max_right _ _))
    · rw [max_eq_left hx.le, max_eq_left hy.le]
      have : (1 / 2 : ℝ) * (v x * v y) ≤ v (x * y) := by rw [map_mul]; nlinarith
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
    intro h0; have h2 := congrFun h0 2; simp at h2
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
      (∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal, max (v.1 y) 1) :=
    mul_nonneg (finprod_nonneg fun v => le_trans zero_le_one (le_max_right _ _))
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
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1_H1_R1.H3 := by
  intro E _ p hp hcard
  -- Step 1: Naive height axioms on E(ℚ)
  have hnn : ∀ P : E.Point, 0 ≤ naiveH P := by
    intro P; cases P with
    | zero => exact le_rfl
    | some x _ _ => exact zero_le_logHeight₁ x
  have hfin : ∀ B : ℝ, {P : E.Point | naiveH P ≤ B}.Finite := by
    intro B
    classical
    have hfinX : {x : ℚ | logHeight₁ x ≤ B}.Finite := NumberField.finite_setOfPred_logHeight₁_le ℚ B
    have hfinY : ∀ x : ℚ, {y : ℚ | E.Equation x y}.Finite := by
      intro x
      let q : Polynomial ℚ :=
        Polynomial.X ^ 2 + Polynomial.C (E.a₁ * x + E.a₃) * Polynomial.X -
          Polynomial.C (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆)
      have hq_ne : q ≠ 0 := by
        intro h0
        have h2 : q.coeff 2 = 1 := by
          simp only [q, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
            Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
          norm_num
        rw [h0, Polynomial.coeff_zero] at h2
        exact zero_ne_one h2
      refine (q.roots.toFinset.finite_toSet).subset fun y hy => ?_
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot]
      simp only [q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
      have heq := (E.equation_iff x y).mp hy
      linear_combination heq
    have hfinU : (insert (0 : E.Point) (⋃ x ∈ {x : ℚ | logHeight₁ x ≤ B},
        (fun y => if h : E.Nonsingular x y then .some x y h else 0) ''
          {y : ℚ | E.Equation x y})).Finite :=
      (hfinX.biUnion fun x _ => (hfinY x).image _).insert 0
    refine hfinU.subset fun P hP => ?_
    cases P with
    | zero => exact Set.mem_insert _ _
    | some x y h =>
      refine Set.mem_insert_of_mem _ (Set.mem_biUnion hP ?_)
      refine ⟨y, h.1, ?_⟩
      simp [h]
  obtain ⟨C, hC⟩ := E.abs_logHeight_addSubMap_sub_two_mul_logHeight_le
  let W0 : ℝ := (totalWeight ℚ : ℝ) * Real.log 2
  let C0 : ℝ := max (C + 3 * W0) 0
  have hC0_nonneg : 0 ≤ C0 := le_max_right _ _
  have hpara : ∀ P Q : E.Point, |naiveH (P + Q) + naiveH (P - Q) - 2 * naiveH P - 2 * naiveH Q| ≤ C0 := by
    intro P Q
    obtain ⟨c, hc, hmap⟩ := addSubMap_sym2x_eq_smul E P Q
    have h1 := hC (P.sym2x Q)
    rw [hmap, logHeight_smul_eq_logHeight _ hc] at h1
    have h2 := abs_logHeight_sym2x_sub_add_le (E := E) P Q
    have h3 := abs_logHeight_sym2x_sub_add_le (E := E) (P + Q) (P - Q)
    rw [abs_sub_le_iff] at h1 h2 h3 ⊢
    have hle : C + 3 * W0 ≤ C0 := le_max_left _ _
    constructor <;> linarith
  have hdup : ∀ P : E.Point, |naiveH ((2 : ℕ) • P) - 4 * naiveH P| ≤ C0 := by
    intro P
    have h := hpara P P
    rw [← two_nsmul, sub_self] at h
    have h0 : naiveH (0 : E.Point) = 0 := rfl
    rw [h0, add_zero] at h
    have heq : naiveH ((2 : ℕ) • P) - 4 * naiveH P =
        naiveH ((2 : ℕ) • P) - 2 * naiveH P - 2 * naiveH P := by ring
    rwa [heq]
  -- Step 2: Tate canonical height hhat P = lim_{n → ∞} naiveH (2^n • P) / 4^n
  let seq : E.Point → ℕ → ℝ := fun P n => naiveH ((2 ^ n : ℕ) • P) / (4 : ℝ) ^ n
  have hseq_dist : ∀ P n, dist (seq P n) (seq P (n + 1)) ≤ (C0 / 4) * (1 / 4 : ℝ) ^ n := by
    intro P n
    rw [Real.dist_eq]
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
    have h2pow : (2 ^ (n + 1) : ℕ) • P = (2 : ℕ) • ((2 ^ n : ℕ) • P) := by
      rw [pow_succ, mul_nsmul]
    have hdiff : seq P n - seq P (n + 1) =
        -(naiveH ((2 : ℕ) • ((2 ^ n : ℕ) • P)) - 4 * naiveH ((2 ^ n : ℕ) • P)) /
          (4 * (4 : ℝ) ^ n) := by
      dsimp only [seq]
      rw [h2pow, pow_succ']
      field_simp [h4pos.ne']
      ring
    rw [hdiff, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 * (4 : ℝ) ^ n)]
    have h1 := hdup ((2 ^ n : ℕ) • P)
    have hrhs : (C0 / 4) * (1 / 4 : ℝ) ^ n = C0 / (4 * (4 : ℝ) ^ n) := by
      rw [one_div, inv_pow]; ring
    rw [hrhs]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hex_lim : ∀ P : E.Point, ∃ L : ℝ, Tendsto (seq P) atTop (𝓝 L) := fun P =>
    cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (1 / 4) (C0 / 4) (by norm_num) (hseq_dist P))
  let hhat : E.Point → ℝ := fun P => Classical.choose (hex_lim P)
  have hhhat_lim : ∀ P : E.Point, Tendsto (seq P) atTop (𝓝 (hhat P)) :=
    fun P => Classical.choose_spec (hex_lim P)
  have hhhat_close : ∀ P : E.Point, |naiveH P - hhat P| ≤ C0 / 3 := by
    intro P
    have h := dist_le_of_le_geometric_of_tendsto₀ (1 / 4) (C0 / 4) (by norm_num) (hseq_dist P)
      (hhhat_lim P)
    have h0 : seq P 0 = naiveH P := by simp [seq]
    rw [h0, Real.dist_eq] at h
    have hrhs : (C0 / 4) / (1 - 1 / 4 : ℝ) = C0 / 3 := by ring
    rwa [hrhs] at h
  have hhhat_nn : ∀ P : E.Point, 0 ≤ hhat P := fun P =>
    ge_of_tendsto' (hhhat_lim P) (fun n => div_nonneg (hnn _) (by positivity))
  have hhhat_zero : hhat 0 = 0 := by
    have h0 : seq 0 = fun _ => (0 : ℝ) := by
      funext n; simp [seq, naiveH]
    have hlim := hhhat_lim 0
    rw [h0] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hhhat_para : ∀ P Q : E.Point, hhat (P + Q) + hhat (P - Q) = 2 * hhat P + 2 * hhat Q := by
    intro P Q
    let dseq : ℕ → ℝ := fun n =>
      seq (P + Q) n + seq (P - Q) n - 2 * seq P n - 2 * seq Q n
    have hlim1 : Tendsto dseq atTop (𝓝 (hhat (P + Q) + hhat (P - Q) - 2 * hhat P - 2 * hhat Q)) :=
      (((hhhat_lim (P + Q)).add (hhhat_lim (P - Q))).sub
        ((hhhat_lim P).const_mul 2)).sub ((hhhat_lim Q).const_mul 2)
    have hlim0 : Tendsto dseq atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n : ℕ => C0 / (4 : ℝ) ^ n) (fun n => ?_) ?_
      · rw [Real.norm_eq_abs]
        have hd : dseq n = (naiveH ((2 ^ n : ℕ) • P + (2 ^ n : ℕ) • Q) +
            naiveH ((2 ^ n : ℕ) • P - (2 ^ n : ℕ) • Q) -
            2 * naiveH ((2 ^ n : ℕ) • P) - 2 * naiveH ((2 ^ n : ℕ) • Q)) / (4 : ℝ) ^ n := by
          dsimp only [dseq, seq]
          have hsub : (2 ^ n : ℕ) • (P - Q) = (2 ^ n : ℕ) • P - (2 ^ n : ℕ) • Q :=
            map_sub (nsmulAddMonoidHom (α := E.Point) (2 ^ n)) P Q
          rw [nsmul_add, hsub]
          ring
        rw [hd, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ n)]
        exact div_le_div_of_nonneg_right (hpara _ _) (by positivity)
      · have hgeo : Tendsto (fun n : ℕ => C0 * (1 / 4 : ℝ) ^ n) atTop (𝓝 (C0 * 0)) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul C0
        rw [mul_zero] at hgeo
        refine hgeo.congr fun n => ?_
        rw [one_div, inv_pow, div_eq_mul_inv]
    have hzero := tendsto_nhds_unique hlim1 hlim0
    linarith
  have hhhat_nsmul : ∀ (m : ℕ) (P : E.Point), hhat (m • P) = (m : ℝ) ^ 2 * hhat P := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro P
      match m with
      | 0 => simp [hhhat_zero]
      | 1 => simp
      | k + 2 =>
        have hp := hhhat_para ((k + 1) • P) P
        have hadd : (k + 1) • P + P = (k + 2) • P := (succ_nsmul P (k + 1)).symm
        have hsub : (k + 1) • P - P = k • P := by
          rw [add_nsmul, one_nsmul, add_sub_cancel_right]
        rw [hadd, hsub, ih (k + 1) (by omega) P, ih k (by omega) P] at hp
        push_cast at hp ⊢
        linarith
  -- Step 3: Divisibility by p + pigeonhole forces hhat P = 0 for all P
  haveI : Finite (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) p).range) :=
    Nat.finite_of_card_ne_zero (by omega)
  have hsub_q : Subsingleton (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) p).range) :=
    Finite.card_le_one_iff_subsingleton.mp (by omega)
  have hp_div : ∀ R : E.Point, ∃ Q : E.Point, p • Q = R := by
    intro R
    have h0 : (QuotientAddGroup.mk R :
        E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) p).range) = 0 := Subsingleton.elim _ _
    rw [QuotientAddGroup.eq_zero_iff] at h0
    simpa [nsmulAddMonoidHom] using h0
  have hhhat_all_zero : ∀ P : E.Point, hhat P = 0 := by
    intro P
    let Q : ℕ → E.Point := Nat.rec P (fun _ prev => Classical.choose (hp_div prev))
    have hQ_step : ∀ k : ℕ, p • Q (k + 1) = Q k :=
      fun k => Classical.choose_spec (hp_div (Q k))
    have hQ_scale : ∀ k : ℕ, ((p : ℝ) ^ 2) ^ k * hhat (Q k) = hhat P := by
      intro k
      induction k with
      | zero => simp [Q]
      | succ k ih =>
        have h1 : hhat (Q k) = (p : ℝ) ^ 2 * hhat (Q (k + 1)) := by
          rw [← hQ_step k, hhhat_nsmul]
        rw [pow_succ, mul_assoc, ← h1, ih]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hQ_le : ∀ k : ℕ, naiveH (Q k) ≤ hhat P + C0 / 3 := by
      intro k
      have hpow_ge : (1 : ℝ) ≤ ((p : ℝ) ^ 2) ^ k :=
        one_le_pow₀ (by nlinarith)
      have hh_le : hhat (Q k) ≤ hhat P := by
        rw [← hQ_scale k]
        exact le_mul_of_one_le_left (hhhat_nn (Q k)) hpow_ge
      have hcl := (abs_sub_le_iff.mp (hhhat_close (Q k))).1
      linarith
    haveI : Finite {R : E.Point | naiveH R ≤ hhat P + C0 / 3} := (hfin _).to_subtype
    let f : ℕ → {R : E.Point | naiveH R ≤ hhat P + C0 / 3} := fun k => ⟨Q k, hQ_le k⟩
    obtain ⟨k₁, k₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
    have hQeq : Q k₁ = Q k₂ := congrArg Subtype.val heq
    have hsc : ((p : ℝ) ^ 2) ^ k₁ * hhat (Q k₁) = ((p : ℝ) ^ 2) ^ k₂ * hhat (Q k₁) := by
      rw [hQ_scale k₁, hQeq, hQ_scale k₂]
    have hpow_ne : ((p : ℝ) ^ 2) ^ k₁ ≠ ((p : ℝ) ^ 2) ^ k₂ := by
      intro hpeq
      have hlt1 : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
      exact hne ((StrictMono.injective (pow_right_strictMono₀ hlt1)) hpeq)
    have hQ0 : hhat (Q k₁) = 0 := by
      have hsub0 : (((p : ℝ) ^ 2) ^ k₁ - ((p : ℝ) ^ 2) ^ k₂) * hhat (Q k₁) = 0 := by linarith
      exact (mul_eq_zero.mp hsub0).resolve_left (sub_ne_zero.mpr hpow_ne)
    rw [← hQ_scale k₁, hQ0, mul_zero]
  -- Step 4: All points lie in the finite ball {P | naiveH P ≤ C0 / 3}
  have hall_le : ∀ P : E.Point, naiveH P ≤ C0 / 3 := by
    intro P
    have hcl := (abs_sub_le_iff.mp (hhhat_close P)).1
    rw [hhhat_all_zero P, sub_zero] at hcl
    exact hcl
  have huniv_fin : (Set.univ : Set E.Point).Finite :=
    (hfin (C0 / 3)).subset fun P _ => hall_le P
  exact Set.finite_univ_iff.mp huniv_fin

end WeakBSD_TateDescent

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1_H1_R1.H3 :=
  WeakBSD_TateDescent.target_proof
