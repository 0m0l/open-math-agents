import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__02062_le_density_rank_zero_R1
import Mathlib

/-!
Height-only proof that if multiplication by 5 is surjective on E(ℚ), then E.rank = 0.
-/

namespace OMA_Height

open WeierstrassCurve WeierstrassCurve.Affine Height Height.AdmissibleAbsValues
open NumberField

section Heights

variable {K : Type*} [Field K]

lemma quad_root_le (v : AbsoluteValue K ℝ) {c : ℝ} (hc1 : 1 ≤ c)
    (htri : ∀ x y : K, v (x - y) ≤ c * max (v x) (v y))
    {r s t u : K} (hr : r ^ 2 = t * r - s * u) :
    v r ≤ c * max (max (v s) (v t)) (v u) := by
  set M := max (max (v s) (v t)) (v u)
  have hM0 : 0 ≤ M := le_trans (v.nonneg u) (le_max_right _ _)
  have hvs : v s ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hvt : v t ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hvu : v u ≤ M := le_max_right _ _
  by_contra hlt
  push Not at hlt
  have hsq : v r ^ 2 ≤ max (c * (M * v r)) (c * M ^ 2) := by
    rw [← mul_max_of_nonneg _ _ (by linarith : 0 ≤ c)]
    calc v r ^ 2 = v (r ^ 2) := (map_pow v r 2).symm
      _ = v (t * r - s * u) := by rw [hr]
      _ ≤ c * max (v (t * r)) (v (s * u)) := htri _ _
      _ = c * max (v t * v r) (v s * v u) := by rw [map_mul, map_mul]
      _ ≤ c * max (M * v r) (M * M) := mul_le_mul_of_nonneg_left
          (max_le_max (mul_le_mul_of_nonneg_right hvt (v.nonneg r))
            (mul_le_mul hvs hvu (v.nonneg u) hM0)) (by linarith)
      _ = c * max (M * v r) (M ^ 2) := by ring_nf
  have hcM : 0 ≤ c * M := by nlinarith
  rcases le_max_iff.mp hsq with h1 | h2 <;> nlinarith

lemma iSup_fin3_eq (f : Fin 3 → ℝ) :
    ⨆ i, f i = max (max (f 0) (f 1)) (f 2) :=
  le_antisymm (ciSup_le fun i ↦ by
      fin_cases i
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_max_right _ _)
    (max_le (max_le (Finite.le_ciSup_of_le 0 le_rfl) (Finite.le_ciSup_of_le 1 le_rfl))
      (Finite.le_ciSup_of_le 2 le_rfl))

lemma iSup_sym2x_le_gen (v : AbsoluteValue K ℝ) {c : ℝ} (hc1 : 1 ≤ c)
    (hadd : ∀ x y : K, v (x + y) ≤ c * max (v x) (v y))
    {W : Affine K} (P Q : W.Point) :
    (⨆ i, v ((P.sym2x Q) i)) ≤ c * ⨆ a : Fin 2 × Fin 2, v (P.xRep a.1 * Q.xRep a.2) := by
  have hle : ∀ a : Fin 2 × Fin 2,
      v (P.xRep a.1 * Q.xRep a.2) ≤ ⨆ b : Fin 2 × Fin 2, v (P.xRep b.1 * Q.xRep b.2) :=
    fun a ↦ Finite.le_ciSup_of_le a le_rfl
  refine ciSup_le fun i ↦ ?_
  fin_cases i
  · change v (P.xRep 0 * Q.xRep 0) ≤ _
    exact le_trans (hle (0, 0)) (le_mul_of_one_le_left (le_trans (v.nonneg _) (hle (0, 0))) hc1)
  · change v (P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0) ≤ _
    exact (hadd _ _).trans (mul_le_mul_of_nonneg_left (max_le (hle (0, 1)) (hle (1, 0))) (by linarith))
  · change v (P.xRep 1 * Q.xRep 1) ≤ _
    exact le_trans (hle (1, 1)) (le_mul_of_one_le_left (le_trans (v.nonneg _) (hle (1, 1))) hc1)

lemma iSup_prod_le_sym2x_gen (v : AbsoluteValue K ℝ) {c : ℝ} (hc1 : 1 ≤ c)
    (hsub : ∀ x y : K, v (x - y) ≤ c * max (v x) (v y))
    {W : Affine K} (P Q : W.Point) :
    (⨆ a : Fin 2 × Fin 2, v (P.xRep a.1 * Q.xRep a.2)) ≤ c * ⨆ i, v ((P.sym2x Q) i) := by
  rw [iSup_fin3_eq]
  set M := max (max (v ((P.sym2x Q) 0)) (v ((P.sym2x Q) 1))) (v ((P.sym2x Q) 2))
  have hM0 : 0 ≤ M := le_trans (v.nonneg _) (le_max_right _ _)
  refine ciSup_le fun ⟨i, j⟩ ↦ ?_
  fin_cases i <;> fin_cases j <;> dsimp only
  · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_mul_of_one_le_left hM0 hc1)
  · exact quad_root_le v hc1 hsub (by change (P.xRep 0 * Q.xRep 1) ^ 2 =
      (P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0) * (P.xRep 0 * Q.xRep 1) -
      (P.xRep 0 * Q.xRep 0) * (P.xRep 1 * Q.xRep 1); ring)
  · exact quad_root_le v hc1 hsub (by change (P.xRep 1 * Q.xRep 0) ^ 2 =
      (P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0) * (P.xRep 1 * Q.xRep 0) -
      (P.xRep 0 * Q.xRep 0) * (P.xRep 1 * Q.xRep 1); ring)
  · exact le_trans (le_max_right _ _) (le_mul_of_one_le_left hM0 hc1)

lemma addSubMap_eval_eq (W : WeierstrassCurve K) (s t u : K) :
    (fun i ↦ (addSubMap W i).eval ![s, t, u]) =
      ![s ^ 2 - W.b₄ * s * u - W.b₆ * t * u - W.b₈ * u ^ 2,
        2 * t * s + W.b₂ * s * u + W.b₄ * t * u + W.b₆ * u ^ 2,
        t ^ 2 - 4 * s * u] := by
  ext i; fin_cases i <;> simp [addSubMap, MvPolynomial.eval_X, MvPolynomial.eval_C]

lemma vec3_eq_smul {a b c d e f s : K} (h0 : a = s * d) (h1 : b = s * e) (h2 : c = s * f) :
    (![a, b, c] : Fin 3 → K) = s • ![d, e, f] := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma addSubMap_sym2x [DecidableEq K] [CharZero K] (W : Affine K) [W.IsElliptic] (P Q : W.Point) :
    ∃ c : K, c ≠ 0 ∧ (fun i ↦ (addSubMap W i).eval (P.sym2x Q)) = c • (P + Q).sym2x (P - Q) := by
  cases P with
  | zero =>
    cases Q with
    | zero =>
      refine ⟨1, one_ne_zero, ?_⟩
      change (fun i ↦ (addSubMap W i).eval ((0 : W.Point).sym2x 0)) =
        (1 : K) • ((0 : W.Point) + 0).sym2x (0 - 0)
      rw [Point.sym2x_zero_zero, addSubMap_eval_eq, add_zero, sub_zero, Point.sym2x_zero_zero]
      exact vec3_eq_smul (by ring) (by ring) (by ring)
    | some x y h =>
      refine ⟨1, one_ne_zero, ?_⟩
      change (fun i ↦ (addSubMap W i).eval ((0 : W.Point).sym2x (Point.some x y h))) =
        (1 : K) • ((0 : W.Point) + Point.some x y h).sym2x (0 - Point.some x y h)
      rw [Point.sym2x_zero_some, addSubMap_eval_eq, zero_add, zero_sub, Point.sym2x_neg_right,
        Point.sym2x_some_some]
      exact vec3_eq_smul (by ring) (by ring) (by ring)
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      refine ⟨1, one_ne_zero, ?_⟩
      change (fun i ↦ (addSubMap W i).eval ((Point.some x₁ y₁ h₁).sym2x 0)) =
        (1 : K) • (Point.some x₁ y₁ h₁ + 0).sym2x (Point.some x₁ y₁ h₁ - 0)
      rw [Point.sym2x_some_zero, addSubMap_eval_eq, add_zero, sub_zero, Point.sym2x_some_some]
      exact vec3_eq_smul (by ring) (by ring) (by ring)
    | some x₂ y₂ h₂ =>
      have hEq1 := (W.equation_iff x₁ y₁).mp h₁.1
      have hEq2 := (W.equation_iff x₂ y₂).mp h₂.1
      by_cases hx : x₁ = x₂
      · subst hx
        have hy_or : y₁ = y₂ ∨ y₁ = W.negY x₁ y₂ := by
          have hfac : (y₁ - y₂) * (y₁ - W.negY x₁ y₂) = 0 := by
            simp only [negY]; linear_combination hEq1 - hEq2
          exact (mul_eq_zero.mp hfac).imp sub_eq_zero.mp sub_eq_zero.mp
        have hself : ∀ (y : K) (h : W.Nonsingular x₁ y),
            ∃ c : K, c ≠ 0 ∧
              (fun i ↦ (addSubMap W i).eval ((Point.some x₁ y h).sym2x (Point.some x₁ y h))) =
                c • ((Point.some x₁ y h) + (Point.some x₁ y h)).sym2x ((Point.some x₁ y h) - (Point.some x₁ y h)) := by
          intro y h
          have hEq := (W.equation_iff x₁ y).mp h.1
          rw [sub_self, Point.sym2x_some_some, addSubMap_eval_eq]
          have hF2 : (x₁ + x₁) ^ 2 - 4 * (x₁ * x₁) * 1 = 0 := by ring
          have hF1 : 2 * (x₁ + x₁) * (x₁ * x₁) + W.b₂ * (x₁ * x₁) * 1 + W.b₄ * (x₁ + x₁) * 1 + W.b₆ * 1 ^ 2 =
              (y - W.negY x₁ y) ^ 2 := by
            simp only [b₂, b₄, b₆, negY]; linear_combination -4 * hEq
          by_cases hy : y = W.negY x₁ y
          · rw [Point.add_of_Y_eq rfl hy, Point.sym2x_zero_zero]
            have hne := addSubMap_ne_zero W ((Point.some x₁ y h).sym2x_ne_zero (Point.some x₁ y h))
            rw [Point.sym2x_some_some, addSubMap_eval_eq] at hne
            have hF1' : 2 * (x₁ + x₁) * (x₁ * x₁) + W.b₂ * (x₁ * x₁) * 1 + W.b₄ * (x₁ + x₁) * 1 + W.b₆ * 1 ^ 2 = 0 := by
              rw [hF1, sub_eq_zero.mpr hy, zero_pow two_ne_zero]
            have hF0 : (x₁ * x₁) ^ 2 - W.b₄ * (x₁ * x₁) * 1 - W.b₆ * (x₁ + x₁) * 1 - W.b₈ * 1 ^ 2 ≠ 0 := by
              intro h0; apply hne; ext i; fin_cases i
              · exact h0
              · exact hF1'
              · exact hF2
            exact ⟨_, hF0, vec3_eq_smul (by ring) (by rw [hF1']; ring) (by rw [hF2]; ring)⟩
          · rw [Point.add_of_Y_ne hy, Point.sym2x_some_zero]
            set ψ := y - W.negY x₁ y
            have hψ : ψ = 2 * y + W.a₁ * x₁ + W.a₃ := by simp only [ψ, negY]; ring
            have hψne : ψ ≠ 0 := sub_ne_zero.mpr hy
            refine ⟨ψ ^ 2, pow_ne_zero 2 hψne, vec3_eq_smul ?_ (by rw [hF1]; ring) (by rw [hF2]; ring)⟩
            rw [slope_of_Y_ne rfl hy]; simp only [addX]
            have hmul : ψ ^ 2 * (((3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y) / ψ) ^ 2 +
                W.a₁ * ((3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y) / ψ) - W.a₂ - x₁ - x₁) =
                (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y) ^ 2 +
                W.a₁ * ψ * (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y) - (W.a₂ + 2 * x₁) * ψ ^ 2 := by
              field_simp [hψne]; ring
            rw [hmul, hψ]; simp only [b₄, b₆, b₈]; linear_combination (W.a₁ ^ 2 + 4 * W.a₂ + 8 * x₁) * hEq
        rcases hy_or with rfl | hyneg
        · exact hself y₁ h₁
        · have hQ : Point.some x₁ y₂ h₂ = -Point.some x₁ y₁ h₁ := by
            rw [Point.neg_some]; congr 1; simp only [negY] at hyneg ⊢; linear_combination hyneg
          rw [hQ, Point.sym2x_neg_right, sub_neg_eq_add, add_neg_cancel]
          nth_rw 2 [Point.sym2x_comm]
          simpa only [sub_self] using hself y₁ h₁
      · have hxy1 : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂) := fun h ↦ hx h.1
        have hxy2 : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ (W.negY x₂ y₂)) := fun h ↦ hx h.1
        have hsubPt : Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂ =
            Point.some x₁ y₁ h₁ + (-Point.some x₂ y₂ h₂) := sub_eq_add_neg _ _
        rw [Point.sym2x_some_some, addSubMap_eval_eq, Point.add_some hxy1,
          hsubPt, Point.neg_some, Point.add_some hxy2, Point.sym2x_some_some]
        have hxne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        set xp := W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂)
        set xm := W.addX x₁ x₂ (W.slope x₁ x₂ y₁ (W.negY x₂ y₂))
        have hsum : 2 * (x₁ + x₂) * (x₁ * x₂) + W.b₂ * (x₁ * x₂) * 1 + W.b₄ * (x₁ + x₂) * 1 + W.b₆ * 1 ^ 2 =
            (x₁ - x₂) ^ 2 * (xp + xm) := by
          dsimp only [xp, xm]; rw [slope_of_X_ne hx, slope_of_X_ne hx]
          simp only [addX, negY, b₂, b₄, b₆]; field_simp [hxne]; linear_combination -2 * hEq1 - 2 * hEq2
        have hdiff : (x₁ - x₂) ^ 2 * (xp - xm) =
            -(2 * y₁ + W.a₁ * x₁ + W.a₃) * (2 * y₂ + W.a₁ * x₂ + W.a₃) := by
          dsimp only [xp, xm]; rw [slope_of_X_ne hx, slope_of_X_ne hx]
          simp only [addX, negY]; field_simp [hxne]; ring
        have hψ1 : (2 * y₁ + W.a₁ * x₁ + W.a₃) ^ 2 = 4 * x₁ ^ 3 + W.b₂ * x₁ ^ 2 + 2 * W.b₄ * x₁ + W.b₆ := by
          simp only [b₂, b₄, b₆]; linear_combination 4 * hEq1
        have hψ2 : (2 * y₂ + W.a₁ * x₂ + W.a₃) ^ 2 = 4 * x₂ ^ 3 + W.b₂ * x₂ ^ 2 + 2 * W.b₄ * x₂ + W.b₆ := by
          simp only [b₂, b₄, b₆]; linear_combination 4 * hEq2
        have hprod : (x₁ * x₂) ^ 2 - W.b₄ * (x₁ * x₂) * 1 - W.b₆ * (x₁ + x₂) * 1 - W.b₈ * 1 ^ 2 =
            (x₁ - x₂) ^ 2 * (xp * xm) := by
          apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : K) ≠ 0) (pow_ne_zero 2 hxne))
          have hquad : 4 * (x₁ - x₂) ^ 2 * ((x₁ - x₂) ^ 2 * (xp * xm)) =
              ((x₁ - x₂) ^ 2 * (xp + xm)) ^ 2 - ((x₁ - x₂) ^ 2 * (xp - xm)) ^ 2 := by ring
          rw [hquad, ← hsum, hdiff,
            show (-(2 * y₁ + W.a₁ * x₁ + W.a₃) * (2 * y₂ + W.a₁ * x₂ + W.a₃)) ^ 2 =
              (2 * y₁ + W.a₁ * x₁ + W.a₃) ^ 2 * (2 * y₂ + W.a₁ * x₂ + W.a₃) ^ 2 by ring,
            hψ1, hψ2]
          simp only [b₂, b₄, b₆, b₈]; ring
        exact ⟨(x₁ - x₂) ^ 2, pow_ne_zero 2 hxne, vec3_eq_smul hprod hsum (by ring)⟩

variable [AdmissibleAbsValues K]

noncomputable def hPt {W : Affine K} (P : W.Point) : ℝ := logHeight P.xRep

lemma hPt_zero (W : Affine K) : hPt (0 : W.Point) = 0 := by
  simp only [hPt, Point.xRep_zero]
  rw [show (![1, 0] : Fin 2 → K) = ![0, 1] ∘ Equiv.swap 0 1 by ext i; fin_cases i <;> simp,
    logHeight_comp_equiv, ← logHeight₁_eq_logHeight, logHeight₁_zero]

lemma mulHeight_le_two_pow_mul {ι ι' : Type*} [Finite ι] [Finite ι']
    {x : ι → K} (hx : x ≠ 0) {y : ι' → K} (hy : y ≠ 0)
    (harch : ∀ v ∈ archAbsVal (K := K), (⨆ i, v (x i)) ≤ 2 * ⨆ j, v (y j))
    (hnonarch : ∀ v : nonarchAbsVal (K := K), (⨆ i, v.val (x i)) ≤ ⨆ j, v.val (y j)) :
    mulHeight x ≤ (2 : ℝ) ^ totalWeight K * mulHeight y := by
  rw [mulHeight_eq hx, mulHeight_eq hy, ← mul_assoc]
  gcongr
  · exact finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _
  · exact mul_nonneg (by positivity) (Multiset.prod_map_nonneg fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _)
  · rw [← Multiset.prod_replicate, totalWeight, ← Multiset.map_const', ← Multiset.prod_map_mul]
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _) harch
  · exact finprod_le_finprod (by fun_prop) (fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _) (by fun_prop) hnonarch

lemma abs_logHeight_sym2x_sub {W : Affine K} (P Q : W.Point) :
    |logHeight (P.sym2x Q) - (hPt P + hPt Q)| ≤ totalWeight K * Real.log 2 := by
  let z : Fin 2 × Fin 2 → K := fun a ↦ P.xRep a.1 * Q.xRep a.2
  have hz : z ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp P.xRep_ne_zero
    obtain ⟨j, hj⟩ := Function.ne_iff.mp Q.xRep_ne_zero
    exact Function.ne_iff.mpr ⟨(i, j), mul_ne_zero hi hj⟩
  have h2a : ∀ v : AbsoluteValue K ℝ, ∀ x y : K, v (x + y) ≤ 2 * max (v x) (v y) := fun v x y ↦
    (v.add_le x y).trans (by linarith [le_max_left (v x) (v y), le_max_right (v x) (v y)])
  have h2s : ∀ v : AbsoluteValue K ℝ, ∀ x y : K, v (x - y) ≤ 2 * max (v x) (v y) := fun v x y ↦ by
    rw [sub_eq_add_neg]; simpa [v.map_neg] using h2a v x (-y)
  have h1s : ∀ {v : AbsoluteValue K ℝ}, IsNonarchimedean v → ∀ x y : K, v (x - y) ≤ 1 * max (v x) (v y) :=
    fun {v} hv x y ↦ by rw [one_mul, sub_eq_add_neg]; simpa [v.map_neg] using hv x (-y)
  have h1 : mulHeight (P.sym2x Q) ≤ (2 : ℝ) ^ totalWeight K * mulHeight z :=
    mulHeight_le_two_pow_mul (P.sym2x_ne_zero Q) hz
      (fun v _ ↦ iSup_sym2x_le_gen v (by norm_num) (h2a v) P Q)
      (fun v ↦ by simpa only [one_mul] using iSup_sym2x_le_gen v.val le_rfl (fun x y ↦ by rw [one_mul]; exact isNonarchimedean _ v.prop x y) P Q)
  have h2 : mulHeight z ≤ (2 : ℝ) ^ totalWeight K * mulHeight (P.sym2x Q) :=
    mulHeight_le_two_pow_mul hz (P.sym2x_ne_zero Q)
      (fun v _ ↦ iSup_prod_le_sym2x_gen v (by norm_num) (h2s v) P Q)
      (fun v ↦ by simpa only [one_mul] using iSup_prod_le_sym2x_gen v.val le_rfl (h1s (isNonarchimedean _ v.prop)) P Q)
  have hlog : ∀ {a b : ℝ}, 0 < a → 0 < b → a ≤ (2 : ℝ) ^ totalWeight K * b →
      Real.log a ≤ totalWeight K * Real.log 2 + Real.log b := fun {a b} ha hb hle ↦ by
    calc Real.log a ≤ Real.log ((2 : ℝ) ^ totalWeight K * b) := Real.log_le_log ha hle
      _ = totalWeight K * Real.log 2 + Real.log b := by rw [Real.log_mul (by positivity) hb.ne', Real.log_pow]
  have hlogz : logHeight z = hPt P + hPt Q := logHeight_fun_mul_eq P.xRep_ne_zero Q.xRep_ne_zero
  rw [← hlogz, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, abs_le]
  constructor <;> linarith [hlog (mulHeight_pos (P.sym2x Q)) (mulHeight_pos z) h1,
    hlog (mulHeight_pos z) (mulHeight_pos (P.sym2x Q)) h2]

theorem approx_parallelogram [DecidableEq K] [CharZero K] (W : Affine K) [W.IsElliptic] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P Q : W.Point, |hPt (P + Q) + hPt (P - Q) - 2 * hPt P - 2 * hPt Q| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := abs_logHeight_addSubMap_sub_two_mul_logHeight_le W
  set C₁ : ℝ := totalWeight K * Real.log 2
  refine ⟨max 0 (C₀ + 3 * C₁), le_max_left _ _, fun P Q ↦ ?_⟩
  obtain ⟨c, hc, hmap⟩ := addSubMap_sym2x W P Q
  have ha := hC₀ (P.sym2x Q)
  rw [hmap, logHeight_smul_eq_logHeight _ hc] at ha
  have hb := abs_logHeight_sym2x_sub P Q
  have hc' := abs_logHeight_sym2x_sub (P + Q) (P - Q)
  rw [abs_le] at ha hb hc' ⊢
  refine ⟨?_, ?_⟩ <;> linarith [le_max_right (0 : ℝ) (C₀ + 3 * C₁)]

end Heights

section NorthcottAndDescent

lemma finite_points_of_xRep_image {K : Type*} [Field K] (W : Affine K) {T : Set W.Point}
    (hImg : (Point.xRep '' T).Finite) : T.Finite := by
  refine (hImg.biUnion (t := fun v ↦ {P : W.Point | P.xRep = v}) fun v _ ↦ ?_).subset
    fun P hP ↦ Set.mem_biUnion ⟨P, hP, rfl⟩ rfl
  by_cases hne : ({P : W.Point | P.xRep = v}).Nonempty
  · obtain ⟨P₀, hP₀v⟩ := hne
    refine (Set.Finite.insert P₀ (Set.finite_singleton (-P₀))).subset fun P hPv ↦ ?_
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using
      Point.eq_or_eq_neg_of_xRep_eq_xRep (hPv.trans hP₀v.symm)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty

lemma northcott_hPt {K : Type*} [Field K] [NumberField K] (W : Affine K) (B : ℝ) :
    {P : W.Point | hPt P ≤ B}.Finite :=
  finite_points_of_xRep_image W <|
    ((Set.finite_singleton (![1, 0] : Fin 2 → K)).union
      ((NumberField.finite_setOfPred_logHeight₁_le K B).image (fun x ↦ ![x, 1]))).subset <| by
      rintro _ ⟨P, hP, rfl⟩
      cases P with
      | zero => exact Or.inl rfl
      | some x y h =>
        exact Or.inr ⟨x, by simpa only [Set.mem_ofPred_eq, hPt, Point.xRep_some, logHeight₁_eq_logHeight] using hP,
          Point.xRep_some h⟩


lemma hPt_le_pow_five (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (Q : E.Point), hPt Q ≤ hPt ((5 ^ n : ℕ) • Q) / 25 ^ n + 9 * C / 24 := by
  obtain ⟨C, hC0, hpar⟩ := approx_parallelogram E
  have h2 : ∀ Q : E.Point, 4 * hPt Q ≤ hPt ((2 : ℕ) • Q) + C := fun Q ↦ by
    have h1 := (abs_le.mp (hpar Q Q)).1
    rw [sub_self, hPt_zero, add_zero, ← two_nsmul] at h1; linarith
  have h3 : ∀ Q : E.Point, 9 * hPt Q ≤ hPt ((3 : ℕ) • Q) + 3 * C := fun Q ↦ by
    have h1 := (abs_le.mp (hpar ((2 : ℕ) • Q) Q)).1
    have ha : (2 : ℕ) • Q + Q = (3 : ℕ) • Q := by rw [← succ_nsmul]
    have hs : (2 : ℕ) • Q - Q = Q := by rw [two_nsmul, add_sub_cancel_right]
    rw [ha, hs] at h1; linarith [h2 Q]
  have h5 : ∀ Q : E.Point, 25 * hPt Q ≤ hPt ((5 : ℕ) • Q) + 9 * C := fun Q ↦ by
    have h1 := (abs_le.mp (hpar ((3 : ℕ) • Q) ((2 : ℕ) • Q))).1
    have ha : (3 : ℕ) • Q + (2 : ℕ) • Q = (5 : ℕ) • Q := by rw [← add_nsmul]
    have hs : (3 : ℕ) • Q - (2 : ℕ) • Q = Q := by
      rw [show (3 : ℕ) • Q = (2 : ℕ) • Q + Q by rw [← succ_nsmul], add_sub_cancel_left]
    rw [ha, hs] at h1; linarith [h2 Q, h3 Q]
  refine ⟨C, hC0, fun n ↦ ?_⟩
  induction n with
  | zero => intro Q; simp only [pow_zero, one_nsmul, div_one]; linarith
  | succ n ih =>
    intro Q
    have h1 := h5 Q
    have h2' := ih ((5 : ℕ) • Q)
    rw [← mul_smul, ← pow_succ] at h2'
    have hpow : (25 : ℝ) ^ (n + 1) = 25 * 25 ^ n := by ring
    rw [hpow, ← div_div, div_right_comm]
    linarith

lemma torsion_of_five_surj (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (hsurj : Function.Surjective (fun P : E.Point ↦ (5 : ℕ) • P)) (P : E.Point) :
    ∃ k : ℕ, 0 < k ∧ k • P = 0 := by
  classical
  have hdiv : ∀ n : ℕ, ∃ Q : E.Point, (5 ^ n : ℕ) • Q = P := fun n ↦ by
    induction n with
    | zero => exact ⟨P, one_nsmul P⟩
    | succ n ih =>
      obtain ⟨Q, hQ⟩ := ih
      obtain ⟨R, hR⟩ := hsurj Q
      exact ⟨R, by dsimp only at hR; rw [pow_succ, mul_smul, hR, hQ]⟩
  obtain ⟨C, _, hind⟩ := hPt_le_pow_five E
  let Q : ℕ → E.Point := fun n ↦ (hdiv n).choose
  have hQ : ∀ n : ℕ, (5 ^ n : ℕ) • Q n = P := fun n ↦ (hdiv n).choose_spec
  let S : Set E.Point := {R : E.Point | hPt R ≤ hPt P + 9 * C / 24}
  have hSfin : S.Finite := northcott_hPt E (hPt P + 9 * C / 24)
  have hmem : ∀ n : ℕ, Q n ∈ S := fun n ↦ by
    change hPt (Q n) ≤ hPt P + 9 * C / 24
    have h1 := hind n (Q n); rw [hQ n] at h1
    have hle : hPt P / 25 ^ n ≤ hPt P :=
      div_le_self (logHeight_nonneg _) (one_le_pow₀ (by norm_num))
    linarith
  have : Finite S := hSfin.to_subtype
  obtain ⟨n, m, hnm, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (⟨Q k, hmem k⟩ : S))
  wlog hlt : n < m generalizing n m
  · exact this m n hnm.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hnm.symm)
  have hQeq : Q n = Q m := congrArg Subtype.val heq
  have hPeq : (5 ^ (m - n) : ℕ) • P = P := by
    calc (5 ^ (m - n) : ℕ) • P
        = (5 ^ (m - n) : ℕ) • ((5 ^ n : ℕ) • Q n) := by rw [hQ n]
      _ = (5 ^ (m - n) * 5 ^ n : ℕ) • Q n := by rw [mul_smul]
      _ = (5 ^ m : ℕ) • Q m := by rw [← pow_add, Nat.sub_add_cancel hlt.le, hQeq]
      _ = P := hQ m
  have hpos : 0 < 5 ^ (m - n) - 1 := by
    have h1 : 1 ≤ m - n := Nat.sub_pos_of_lt hlt
    have h2 : 5 ≤ 5 ^ (m - n) := by
      calc 5 = 5 ^ 1 := (pow_one 5).symm
        _ ≤ 5 ^ (m - n) := Nat.pow_le_pow_right (by norm_num) h1
    omega
  refine ⟨5 ^ (m - n) - 1, hpos, ?_⟩
  have hadd : (5 ^ (m - n) - 1 : ℕ) • P + P = P := by
    rw [← succ_nsmul, Nat.sub_add_cancel (by omega : 1 ≤ 5 ^ (m - n))]; exact hPeq
  exact add_right_cancel (hadd.trans (zero_add P).symm)

end NorthcottAndDescent

end OMA_Height

namespace OMA_FiveDiv

theorem rank_zero_of_five_surj
    (E : EllipticCurveRank.RatEllipticCurve)
    (hsurj : Function.Surjective (fun P : E.toWeierstrass.Point => (5 : ℕ) • P)) :
    E.rank = 0 := by
  have htors : ∀ P : E.toWeierstrass.Point, ∃ k : ℕ, 0 < k ∧ (k : ℤ) • P = 0 := fun P ↦ by
    obtain ⟨k, hk, h0⟩ := OMA_Height.torsion_of_five_surj E.toWeierstrass hsurj P
    exact ⟨k, hk, by simpa using h0⟩
  have hrank : Module.rank ℤ E.toWeierstrass.Point = 0 := by
    rw [Module.rank_def]
    refine le_antisymm (ciSup_le fun ⟨s, hs⟩ ↦ ?_) zero_le
    have hempty : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      obtain ⟨k, hk, h0⟩ := htors x
      have hli := (linearIndependent_iff'.mp hs) {⟨x, hx⟩} (fun _ ↦ (k : ℤ)) (by simpa using h0) ⟨x, hx⟩ (by simp)
      omega
    simp [hempty]
  exact Module.finrank_eq_zero_of_rank_eq_zero hrank

end OMA_FiveDiv

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve__02062_le_density_rank_zero_R1.H2 :=
  fun E h => OMA_FiveDiv.rank_zero_of_five_surj E h
