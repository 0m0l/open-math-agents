import OMAReductions.R_mo_264127_R1_H2_R1_H3_R1
import Mathlib
/-!
Verified reduction of `OMA.R_mo_264127_R1_H2_R1.H3` (Parts 1 & 2, complete):
- Part 1 (Dual sum): Constructs the explicit `α ≥ 0` using joint concavity of `srR`,
  antitonicity of `srHY` in `y` via `y_eff = min y ys'`, exact `2*h - cw` cancellation,
  and completing the square on `-2 δ_r^2 + a_r u_r - λ δ_r w_r`.
- Part 2 (Primal reduction): Eliminates `P1`, `B1`, and `c` via union bound,
  `gap2_BStar_le_XB`, supermodular `srR` bound on `μW - μ0`, and the uniform Mlin bound
  `(2*x0 - d) / (x0 * (x0 + d - 1)) ≤ 1 / (2 * (d - 1))`.
- Reduces `OMA.R_mo_264127_R1_H2_R1.H3` completely to the purely rational algebraic
  predicate `H3Alg` (no `Fin`, no `∑`, no `∏`, no `a/du/w`, no `c`).
-/
open scoped BigOperators
namespace OMA.MO264127R1H2R1H3
private noncomputable def srR (A e : ℝ) : ℝ :=
  if A + e = 0 then 0 else A * e * (A ^ 2 + 3 * A * e + e ^ 2) / (A + e) ^ 3
private noncomputable def dRdA (A e : ℝ) : ℝ :=
  e ^ 3 * (4 * A + e) / (A + e) ^ 4
private noncomputable def dRde (A e : ℝ) : ℝ :=
  A ^ 3 * (4 * e + A) / (A + e) ^ 4
private noncomputable def feR (A e : ℝ) : ℝ :=
  e ^ 2 * (6 * A ^ 2 + 4 * A * e + e ^ 2) / (A + e) ^ 4
private noncomputable def srHY (ys a0 ae : ℝ) : ℝ :=
  let A := 5 * a0 / (5 + ys)
  let β := 16 * ys / (16 * ys + 1)
  (1 - β) * min A ae + β * srR A ae
private noncomputable def srHDef (d k a1 a0 ae : ℕ) : ℝ :=
  if a1 ≤ d - k then min (a0 : ℝ) ae else
    let ys := ((a1 : ℝ) - ↑(d - k)) / (↑(d - 2) * ↑(d - k))
    let A := 5 * (a0 : ℝ) / (5 + ys); let β := 16 * ys / (16 * ys + 1)
    let R := if A + ae = 0 then 0 else A * ae * (A ^ 2 + 3 * A * ae + (ae : ℝ) ^ 2) / (A + ae) ^ 3
    (1 - β) * min A ae + β * R
private noncomputable def thDef (d k a1 a0 ae : ℕ) : ℝ :=
  if k ≤ d - 2 then (((a1 : ℝ) + srHDef d k a1 a0 ae) / ↑(d - k) - k) / ↑(d - 1 - k) else 0
private noncomputable def xVDef (d k : ℕ) (θ : ℝ) : ℝ :=
  (k : ℝ) + θ * ((d : ℝ) - 1 - k)
private lemma dRde_add_feR {A e : ℝ} (hpos : 0 < A + e) :
    dRde A e + feR A e = 1 := by
  unfold dRde feR
  have hne : A + e ≠ 0 := ne_of_gt hpos
  field_simp [hne]
  ring
private lemma euler_srR {A e : ℝ} (hpos : 0 < A + e) :
    A * dRdA A e + e * dRde A e = srR A e := by
  unfold dRdA dRde srR
  rw [if_neg (ne_of_gt hpos)]
  have hne : A + e ≠ 0 := ne_of_gt hpos
  field_simp [hne]
  ring
private lemma srR_le_min' {A e : ℝ} (hA : 0 ≤ A) (he : 0 ≤ e) : srR A e ≤ min A e := by
  unfold srR
  split_ifs with h
  · exact le_min hA he
  · have hpos : 0 < A + e := lt_of_le_of_ne (add_nonneg hA he) (Ne.symm h)
    have hpow : 0 < (A + e) ^ 3 := pow_pos hpos 3
    refine le_min ?_ ?_
    · rw [div_le_iff₀ hpow]
      have hid : A * (A + e) ^ 3 - A * e * (A ^ 2 + 3 * A * e + e ^ 2) = A ^ 3 * (A + 2 * e) := by ring
      have hnn : 0 ≤ A ^ 3 * (A + 2 * e) := by positivity
      linarith
    · rw [div_le_iff₀ hpow]
      have hid : e * (A + e) ^ 3 - A * e * (A ^ 2 + 3 * A * e + e ^ 2) = e ^ 3 * (e + 2 * A) := by ring
      have hnn : 0 ≤ e ^ 3 * (e + 2 * A) := by positivity
      linarith
private lemma srR_mono_left' {A₁ A₂ e : ℝ} (hA1 : 0 ≤ A₁) (hA : A₁ ≤ A₂) (he : 0 ≤ e) :
    srR A₁ e ≤ srR A₂ e := by
  by_cases he0 : e = 0
  · subst he0; unfold srR; split_ifs <;> simp
  have he_pos : 0 < e := lt_of_le_of_ne he (Ne.symm he0)
  have hp1 : 0 < A₁ + e := by linarith
  have hp2 : 0 < A₂ + e := by linarith
  unfold srR
  rw [if_neg (ne_of_gt hp1), if_neg (ne_of_gt hp2)]
  rw [div_le_div_iff₀ (pow_pos hp1 3) (pow_pos hp2 3)]
  set δ : ℝ := A₂ - A₁
  have hδ : 0 ≤ δ := sub_nonneg.mpr hA
  have hA2 : A₂ = A₁ + δ := by dsimp only [δ]; ring
  have hdiff : A₂ * e * (A₂ ^ 2 + 3 * A₂ * e + e ^ 2) * (A₁ + e) ^ 3 -
      A₁ * e * (A₁ ^ 2 + 3 * A₁ * e + e ^ 2) * (A₂ + e) ^ 3 =
      e ^ 3 * δ * ((4 * A₁ + e) * (A₁ + e) ^ 2 + (2 * A₁ + e) * (3 * (A₁ + e) * δ + δ ^ 2)) := by
    rw [hA2]; ring
  have hnn : 0 ≤ e ^ 3 * δ * ((4 * A₁ + e) * (A₁ + e) ^ 2 + (2 * A₁ + e) * (3 * (A₁ + e) * δ + δ ^ 2)) := by
    positivity
  linarith
private lemma srR_concave {A e A' e' : ℝ} (hA : 0 < A) (he : 0 < e)
    (hA' : 0 ≤ A') (he' : 0 ≤ e') :
    srR A' e' ≤ A' * dRdA A e + e' * dRde A e := by
  have hpos : 0 < A + e := by linarith
  unfold srR dRdA dRde
  split_ifs with h0
  · positivity
  · have hpos' : 0 < A' + e' := lt_of_le_of_ne (add_nonneg hA' he') (Ne.symm h0)
    have hden : 0 < (A + e) ^ 4 * (A' + e') ^ 3 := by positivity
    rw [← sub_nonneg]
    have hrew : A' * (e ^ 3 * (4 * A + e) / (A + e) ^ 4) +
        e' * (A ^ 3 * (4 * e + A) / (A + e) ^ 4) -
        A' * e' * (A' ^ 2 + 3 * A' * e' + e' ^ 2) / (A' + e') ^ 3 =
        (A * e' - A' * e) ^ 2 *
          (2 * A ^ 2 * A' * e' + A ^ 2 * e' ^ 2 + 4 * A * A' ^ 2 * e +
            10 * A * A' * e * e' + 4 * A * e * e' ^ 2 + A' ^ 2 * e ^ 2 + 2 * A' * e ^ 2 * e') /
          ((A + e) ^ 4 * (A' + e') ^ 3) := by
      field_simp [ne_of_gt hpos, ne_of_gt hpos']
      ring
    rw [hrew]
    positivity
private lemma srR_sub_le_tangent {A e A' e' : ℝ} (hA : 0 < A) (he : 0 < e)
    (hA' : 0 ≤ A') (he' : 0 ≤ e') :
    srR A' e' - srR A e ≤ (A' - A) * dRdA A e + (e' - e) * dRde A e := by
  have h1 := srR_concave hA he hA' he'
  have h2 := euler_srR (by linarith : 0 < A + e)
  linarith
private lemma dRdA_anti_A {A₁ A₂ e : ℝ} (hA1 : 0 < A₁) (hA : A₁ ≤ A₂) (he : 0 < e) :
    dRdA A₂ e ≤ dRdA A₁ e := by
  unfold dRdA
  have hp1 : 0 < A₁ + e := by linarith
  have hp2 : 0 < A₂ + e := by linarith
  rw [div_le_div_iff₀ (pow_pos hp2 4) (pow_pos hp1 4)]
  set δ : ℝ := A₂ - A₁
  have hδ : 0 ≤ δ := sub_nonneg.mpr hA
  have hA2 : A₂ = A₁ + δ := by dsimp only [δ]; ring
  have hid : e ^ 3 * (4 * A₁ + e) * (A₂ + e) ^ 4 - e ^ 3 * (4 * A₂ + e) * (A₁ + e) ^ 4 =
      e ^ 3 * δ * (12 * A₁ * (A₁ + e) ^ 3 +
        (4 * A₁ + e) * (6 * (A₁ + e) ^ 2 * δ + 4 * (A₁ + e) * δ ^ 2 + δ ^ 3)) := by
    rw [hA2]; ring
  have hnn : 0 ≤ e ^ 3 * δ * (12 * A₁ * (A₁ + e) ^ 3 +
      (4 * A₁ + e) * (6 * (A₁ + e) ^ 2 * δ + 4 * (A₁ + e) * δ ^ 2 + δ ^ 3)) := by
    positivity
  linarith
private lemma dRde_mono_A {A₁ A₂ e : ℝ} (hA1 : 0 < A₁) (hA : A₁ ≤ A₂) (he : 0 < e) :
    dRde A₁ e ≤ dRde A₂ e := by
  unfold dRde
  have hp1 : 0 < A₁ + e := by linarith
  have hp2 : 0 < A₂ + e := by linarith
  rw [div_le_div_iff₀ (pow_pos hp1 4) (pow_pos hp2 4)]
  set δ : ℝ := A₂ - A₁
  have hδ : 0 ≤ δ := sub_nonneg.mpr hA
  have hA2 : A₂ = A₁ + δ := by dsimp only [δ]; ring
  have hid : A₂ ^ 3 * (4 * e + A₂) * (A₁ + e) ^ 4 - A₁ ^ 3 * (4 * e + A₁) * (A₂ + e) ^ 4 =
      12 * A₁ * δ ^ 2 * e ^ 5 + 20 * A₁ * δ ^ 3 * e ^ 4 + 4 * A₁ * δ ^ 4 * e ^ 3 +
      12 * A₁ ^ 2 * δ * e ^ 5 + 54 * A₁ ^ 2 * δ ^ 2 * e ^ 4 + 40 * A₁ ^ 2 * δ ^ 3 * e ^ 3 +
      6 * A₁ ^ 2 * δ ^ 4 * e ^ 2 + 36 * A₁ ^ 3 * δ * e ^ 4 + 72 * A₁ ^ 3 * δ ^ 2 * e ^ 3 +
      24 * A₁ ^ 3 * δ ^ 3 * e ^ 2 + 36 * A₁ ^ 4 * δ * e ^ 3 + 30 * A₁ ^ 4 * δ ^ 2 * e ^ 2 +
      12 * A₁ ^ 5 * δ * e ^ 2 + 4 * δ ^ 3 * e ^ 5 + δ ^ 4 * e ^ 4 := by
    rw [hA2]; ring
  have hnn : 0 ≤ 12 * A₁ * δ ^ 2 * e ^ 5 + 20 * A₁ * δ ^ 3 * e ^ 4 + 4 * A₁ * δ ^ 4 * e ^ 3 +
      12 * A₁ ^ 2 * δ * e ^ 5 + 54 * A₁ ^ 2 * δ ^ 2 * e ^ 4 + 40 * A₁ ^ 2 * δ ^ 3 * e ^ 3 +
      6 * A₁ ^ 2 * δ ^ 4 * e ^ 2 + 36 * A₁ ^ 3 * δ * e ^ 4 + 72 * A₁ ^ 3 * δ ^ 2 * e ^ 3 +
      24 * A₁ ^ 3 * δ ^ 3 * e ^ 2 + 36 * A₁ ^ 4 * δ * e ^ 3 + 30 * A₁ ^ 4 * δ ^ 2 * e ^ 2 +
      12 * A₁ ^ 5 * δ * e ^ 2 + 4 * δ ^ 3 * e ^ 5 + δ ^ 4 * e ^ 4 := by
    positivity
  linarith
private lemma srR_supermodular_step {A e A' e' : ℝ} (hA : 0 < A) (he : 0 < e)
    (hAA' : A ≤ A') (he'0 : 0 ≤ e') (he'e : e' ≤ e) :
    srR A' e' - srR A e ≤ min (e - srR A e) ((A' - A) * dRdA A e) - (e - e') * dRde A e := by
  have hA' : 0 < A' := lt_of_lt_of_le hA hAA'
  have hstep1 : srR A' e' - srR A' e ≤ -(e - e') * dRde A e := by
    have ht := srR_sub_le_tangent hA' he (le_of_lt hA') he'0
    have hmon := dRde_mono_A hA hAA' he
    have hsub : 0 ≤ e - e' := sub_nonneg.mpr he'e
    nlinarith
  have hstep2 : srR A' e - srR A e ≤ min (e - srR A e) ((A' - A) * dRdA A e) := by
    refine le_min ?_ ?_
    · have hle := le_trans (srR_le_min' (le_of_lt hA') (le_of_lt he)) (min_le_right A' e)
      linarith
    · have ht := srR_sub_le_tangent hA he (le_of_lt hA') (le_of_lt he)
      linarith
  linarith
private lemma srHY_antitone {y₁ y₂ a0 ae : ℝ} (hy1 : 0 ≤ y₁) (hy : y₁ ≤ y₂)
    (ha0 : 0 ≤ a0) (hae : 0 ≤ ae) :
    srHY y₂ a0 ae ≤ srHY y₁ a0 ae := by
  unfold srHY
  set A₁ := 5 * a0 / (5 + y₁)
  set A₂ := 5 * a0 / (5 + y₂)
  set β₁ := 16 * y₁ / (16 * y₁ + 1)
  set β₂ := 16 * y₂ / (16 * y₂ + 1)
  have hA2_nn : 0 ≤ A₂ := by dsimp only [A₂]; exact div_nonneg (by linarith) (by linarith)
  have hA_le : A₂ ≤ A₁ := by
    dsimp only [A₁, A₂]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have hβ1_nn : 0 ≤ β₁ := by dsimp only [β₁]; exact div_nonneg (by linarith) (by linarith)
  have hβ1_le1 : β₁ ≤ 1 := by
    dsimp only [β₁]; rw [div_le_one (by linarith)]; linarith
  have hβ2_nn : 0 ≤ β₂ := by dsimp only [β₂]; exact div_nonneg (by linarith) (by linarith)
  have hβ2_le1 : β₂ ≤ 1 := by
    dsimp only [β₂]; rw [div_le_one (by linarith)]; linarith
  have hβ_le : β₁ ≤ β₂ := by
    dsimp only [β₁, β₂]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hmin_le : min A₂ ae ≤ min A₁ ae := min_le_min_right ae hA_le
  have hR_le : srR A₂ ae ≤ srR A₁ ae := srR_mono_left' hA2_nn hA_le hae
  have hR_min : srR A₂ ae ≤ min A₂ ae := srR_le_min' hA2_nn hae
  have hstep1 : (1 - β₂) * min A₂ ae + β₂ * srR A₂ ae ≤ (1 - β₁) * min A₂ ae + β₁ * srR A₂ ae := by
    nlinarith
  have hstep2 : (1 - β₁) * min A₂ ae + β₁ * srR A₂ ae ≤ (1 - β₁) * min A₁ ae + β₁ * srR A₁ ae := by
    nlinarith
  exact le_trans hstep1 hstep2
private lemma srHDef_eq_srHY {d k a1 a0 ae : ℕ} (hd3 : 3 ≤ d) (hk : k < d) :
    srHDef d k a1 a0 ae =
      srHY (max 0 (((a1 : ℝ) - ↑(d - k)) / (↑(d - 2) * ↑(d - k)))) (a0 : ℝ) (ae : ℝ) := by
  unfold srHDef srHY
  split_ifs with h1
  · have hden : 0 < ((d - 2 : ℕ) : ℝ) * ((d - k : ℕ) : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    have hnum : (a1 : ℝ) - ((d - k : ℕ) : ℝ) ≤ 0 := by
      have : (a1 : ℝ) ≤ ((d - k : ℕ) : ℝ) := Nat.cast_le.mpr h1
      linarith
    have hmax : max 0 (((a1 : ℝ) - ((d - k : ℕ) : ℝ)) / (((d - 2 : ℕ) : ℝ) * ((d - k : ℕ) : ℝ))) = 0 :=
      max_eq_left (div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hden))
    rw [hmax]
    norm_num
  · have hden : 0 < ((d - 2 : ℕ) : ℝ) * ((d - k : ℕ) : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    have hnum : 0 ≤ (a1 : ℝ) - ((d - k : ℕ) : ℝ) := by
      have : ((d - k : ℕ) : ℝ) < (a1 : ℝ) := Nat.cast_lt.mpr (by omega)
      linarith
    have hmax : max 0 (((a1 : ℝ) - ((d - k : ℕ) : ℝ)) / (((d - 2 : ℕ) : ℝ) * ((d - k : ℕ) : ℝ))) =
        ((a1 : ℝ) - ((d - k : ℕ) : ℝ)) / (((d - 2 : ℕ) : ℝ) * ((d - k : ℕ) : ℝ)) :=
      max_eq_right (div_nonneg hnum (le_of_lt hden))
    rw [hmax]
    rfl
private lemma srHY_w_step_H3 {y y_eff r0 e w : ℝ}
    (hy0 : 0 ≤ y_eff) (hye : y_eff ≤ y) (he : 0 < e) (hw0 : 0 ≤ w) (hwe : w ≤ e)
    (hH3 : (5 + y) * e ≤ 5 * r0) :
    let A0 := 5 * r0 / (5 + y)
    let β0 := 16 * y / (16 * y + 1)
    let cw := 2 - β0 * (feR A0 e + dRdA A0 e)
    srHY y_eff (r0 + w) (e - w) - srHY y_eff r0 e - w ≤ -cw * w := by
  intro A0 β0 cw
  have hy_nn : 0 ≤ y := le_trans hy0 hye
  have hr0_pos : 0 < r0 := by nlinarith
  have hA0_ge_e : e ≤ A0 := by
    dsimp only [A0]; rw [le_div_iff₀ (by linarith)]; linarith
  have hA0_pos : 0 < A0 := lt_of_lt_of_le he hA0_ge_e
  set A_eff := 5 * r0 / (5 + y_eff)
  set c_eff := 5 / (5 + y_eff)
  set β_eff := 16 * y_eff / (16 * y_eff + 1)
  have hA_ge : A0 ≤ A_eff := by
    dsimp only [A0, A_eff]
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have hA_eff_pos : 0 < A_eff := lt_of_lt_of_le hA0_pos hA_ge
  have hc_le1 : c_eff ≤ 1 := by
    dsimp only [c_eff]; rw [div_le_one (by linarith)]; linarith
  have hc_nn : 0 ≤ c_eff := by dsimp only [c_eff]; positivity
  have hβ_le : β_eff ≤ β0 := by
    dsimp only [β_eff, β0]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hβ_eff_nn : 0 ≤ β_eff := by dsimp only [β_eff]; positivity
  have hβ_eff_le1 : β_eff ≤ 1 := by
    dsimp only [β_eff]; rw [div_le_one (by linarith)]; linarith
  have hA_shift : 5 * (r0 + w) / (5 + y_eff) = A_eff + c_eff * w := by
    dsimp only [A_eff, c_eff]; ring
  have hmin1 : min A_eff e = e := min_eq_right (le_trans hA0_ge_e hA_ge)
  have hmin2 : min (A_eff + c_eff * w) (e - w) = e - w := by
    apply min_eq_right
    have : 0 ≤ c_eff * w := mul_nonneg hc_nn hw0
    linarith [le_trans hA0_ge_e hA_ge]
  have hR_step : srR (A_eff + c_eff * w) (e - w) - srR A_eff e ≤
      (dRdA A0 e - dRde A0 e) * w := by
    have ht := srR_sub_le_tangent (A' := A_eff + c_eff * w) (e' := e - w)
      hA_eff_pos he (by positivity) (by linarith)
    have h1 : dRdA A_eff e ≤ dRdA A0 e := dRdA_anti_A hA0_pos hA_ge he
    have h2 : dRde A0 e ≤ dRde A_eff e := dRde_mono_A hA0_pos hA_ge he
    have h3 : 0 ≤ dRdA A0 e := by unfold dRdA; positivity
    have h4 : c_eff * dRdA A_eff e ≤ dRdA A0 e := by
      have hc1 : c_eff * dRdA A_eff e ≤ 1 * dRdA A_eff e :=
        mul_le_mul_of_nonneg_right hc_le1 (by unfold dRdA; positivity)
      linarith
    have hsub : (A_eff + c_eff * w - A_eff) * dRdA A_eff e + (e - w - e) * dRde A_eff e =
        (c_eff * dRdA A_eff e - dRde A_eff e) * w := by ring
    rw [hsub] at ht
    have hcoeff : c_eff * dRdA A_eff e - dRde A_eff e ≤ dRdA A0 e - dRde A0 e := by linarith
    exact le_trans ht (mul_le_mul_of_nonneg_right hcoeff hw0)
  have hfe_eq : 1 - dRde A0 e = feR A0 e := by
    have := dRde_add_feR (by linarith : 0 < A0 + e)
    linarith
  have hnonneg_sum : 0 ≤ feR A0 e + dRdA A0 e := by unfold feR dRdA; positivity
  have hsr : srHY y_eff (r0 + w) (e - w) - srHY y_eff r0 e - w =
      (1 - β_eff) * (-2 * w) + β_eff * (srR (A_eff + c_eff * w) (e - w) - srR A_eff e - w) := by
    unfold srHY
    dsimp only
    rw [hA_shift, hmin1, hmin2]
    ring
  rw [hsr]
  have hstep_β : (1 - β_eff) * (-2 * w) + β_eff * (srR (A_eff + c_eff * w) (e - w) - srR A_eff e - w) ≤
      (1 - β_eff) * (-2 * w) + β_eff * ((dRdA A0 e - dRde A0 e - 1) * w) := by
    have hsub : srR (A_eff + c_eff * w) (e - w) - srR A_eff e - w ≤
        (dRdA A0 e - dRde A0 e - 1) * w := by linarith
    nlinarith
  have hrew : (1 - β_eff) * (-2 * w) + β_eff * ((dRdA A0 e - dRde A0 e - 1) * w) =
      -(2 - β_eff * (feR A0 e + dRdA A0 e)) * w := by
    rw [← hfe_eq]; ring
  rw [hrew] at hstep_β
  have hmono_cw : -(2 - β_eff * (feR A0 e + dRdA A0 e)) * w ≤ -cw * w := by
    dsimp only [cw]
    nlinarith [mul_le_mul_of_nonneg_right hβ_le hnonneg_sum]
  exact le_trans hstep_β hmono_cw
private lemma srHY_lip_y_H3 {y y_lo y_eff r0 e : ℝ}
    (hlo0 : 0 ≤ y_lo) (hlo_eff : y_lo ≤ y_eff) (heff_y : y_eff ≤ y)
    (he : 0 < e) (hH3 : (5 + y) * e ≤ 5 * r0) :
    let A0 := 5 * r0 / (5 + y)
    let L_y := A0 * dRdA A0 e / 5 + 16 * (e - srR A0 e) / ((16 * y + 1) * (16 * y_lo + 1))
    srHY y_eff r0 e - srHY y r0 e ≤ L_y * (y - y_eff) := by
  intro A0 L_y
  have hy_nn : 0 ≤ y := le_trans hlo0 (le_trans hlo_eff heff_y)
  have hyeff_nn : 0 ≤ y_eff := le_trans hlo0 hlo_eff
  have hA0_ge_e : e ≤ A0 := by
    dsimp only [A0]; rw [le_div_iff₀ (by linarith)]; linarith
  have hA0_pos : 0 < A0 := lt_of_lt_of_le he hA0_ge_e
  set A_eff := 5 * r0 / (5 + y_eff)
  set β0 := 16 * y / (16 * y + 1)
  set β_eff := 16 * y_eff / (16 * y_eff + 1)
  have hA_ge : A0 ≤ A_eff := by
    dsimp only [A0, A_eff]
    exact div_le_div_of_nonneg_left (by nlinarith) (by linarith) (by linarith)
  have hA_eff_nn : 0 ≤ A_eff := le_trans (le_of_lt hA0_pos) hA_ge
  have hmin0 : min A0 e = e := min_eq_right hA0_ge_e
  have hmin_eff : min A_eff e = e := min_eq_right (le_trans hA0_ge_e hA_ge)
  have hβ_eff_nn : 0 ≤ β_eff := by dsimp only [β_eff]; positivity
  have hβ_eff_le1 : β_eff ≤ 1 := by
    dsimp only [β_eff]; rw [div_le_one (by linarith)]; linarith
  have hdecomp : srHY y_eff r0 e - srHY y r0 e =
      β_eff * (srR A_eff e - srR A0 e) + (β0 - β_eff) * (e - srR A0 e) := by
    unfold srHY; dsimp only
    rw [hmin0, hmin_eff]; ring
  rw [hdecomp]
  have hA_diff : A_eff - A0 = A0 * (y - y_eff) / (5 + y_eff) := by
    dsimp only [A_eff, A0]
    field_simp [ne_of_gt (by linarith : 0 < 5 + y), ne_of_gt (by linarith : 0 < 5 + y_eff)]
    ring
  have hR_diff : srR A_eff e - srR A0 e ≤ (A0 * dRdA A0 e / 5) * (y - y_eff) := by
    have ht := srR_sub_le_tangent (A' := A_eff) (e' := e) hA0_pos he hA_eff_nn (le_of_lt he)
    have h1 : srR A_eff e - srR A0 e ≤ (A_eff - A0) * dRdA A0 e := by linarith
    rw [hA_diff] at h1
    have hdiv : A0 * (y - y_eff) / (5 + y_eff) ≤ A0 * (y - y_eff) / 5 :=
      div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hA0_pos) (by linarith)) (by norm_num) (by linarith)
    have hd_nn : 0 ≤ dRdA A0 e := by unfold dRdA; positivity
    have h2 : A0 * (y - y_eff) / (5 + y_eff) * dRdA A0 e ≤ A0 * (y - y_eff) / 5 * dRdA A0 e :=
      mul_le_mul_of_nonneg_right hdiv hd_nn
    linarith
  have hR_diff_nn : 0 ≤ srR A_eff e - srR A0 e := sub_nonneg.mpr (srR_mono_left' (le_of_lt hA0_pos) hA_ge (le_of_lt he))
  have hterm1 : β_eff * (srR A_eff e - srR A0 e) ≤ (A0 * dRdA A0 e / 5) * (y - y_eff) :=
    le_trans (mul_le_of_le_one_left hR_diff_nn hβ_eff_le1) hR_diff
  have hβ_diff : β0 - β_eff = 16 * (y - y_eff) / ((16 * y + 1) * (16 * y_eff + 1)) := by
    dsimp only [β0, β_eff]
    field_simp [ne_of_gt (by linarith : 0 < 16 * y + 1), ne_of_gt (by linarith : 0 < 16 * y_eff + 1)]
    ring
  have hβ_le : β0 - β_eff ≤ 16 * (y - y_eff) / ((16 * y + 1) * (16 * y_lo + 1)) := by
    rw [hβ_diff]
    exact div_le_div_of_nonneg_left (by linarith) (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have heR_nn : 0 ≤ e - srR A0 e := by
    have := le_trans (srR_le_min' (le_of_lt hA0_pos) (le_of_lt he)) (min_le_right A0 e)
    linarith
  have hterm2 : (β0 - β_eff) * (e - srR A0 e) ≤
      (16 * (e - srR A0 e) / ((16 * y + 1) * (16 * y_lo + 1))) * (y - y_eff) := by
    have hmul := mul_le_mul_of_nonneg_right hβ_le heR_nn
    linarith [show 16 * (y - y_eff) / ((16 * y + 1) * (16 * y_lo + 1)) * (e - srR A0 e) =
      16 * (e - srR A0 e) / ((16 * y + 1) * (16 * y_lo + 1)) * (y - y_eff) by ring]
  dsimp only [L_y]
  linarith
/-- Explicit dual-sum upper bound `α` for H3. -/
private noncomputable def alphaH3 (d m r1 r0 e : ℕ) : ℝ :=
  let b : ℝ := ↑(d - m)
  let b1 : ℝ := ↑(d - m - 1)
  let b2 : ℝ := ↑(d - m - 2)
  let D : ℝ := ↑(d - 2)
  let y : ℝ := ((r1 : ℝ) - b) / (D * b)
  let A0 : ℝ := 5 * (r0 : ℝ) / (5 + y)
  let β0 : ℝ := 16 * y / (16 * y + 1)
  let H0 : ℝ := srHY y (r0 : ℝ) (e : ℝ)
  let y_lo : ℝ := max 0 ((b * y - 1) / b1)
  let L_y : ℝ := A0 * dRdA A0 (e : ℝ) / 5 + 16 * ((e : ℝ) - srR A0 (e : ℝ)) / ((16 * y + 1) * (16 * y_lo + 1))
  let M0 : ℝ := (e : ℝ) - H0
  let M0t : ℝ := min M0 (L_y * (y - y_lo))
  let K : ℝ := L_y / (D * b1)
  let abar : ℝ := (r1 : ℝ) / b
  let B_term : ℝ := if K < 2 then min (abar * M0t) ((abar * K) ^ 2 / (4 * (2 - K))) else abar * M0t
  let cw : ℝ := 2 - β0 * (feR A0 (e : ℝ) + dRdA A0 (e : ℝ))
  let lam : ℝ := min cw (4 * abar / ↑(d - 1))
  let saving : ℝ := (lam * abar - lam ^ 2 * ↑(d - 1) / 8) * (e : ℝ)
  max 0 ((2 * H0 * abar + b * B_term - saving) / (b1 * b2))
private lemma dual_H_step_H3 (d m r1 r0 e ar dur wr : ℕ) (hd : 8 ≤ d) (hmd : m + 3 ≤ d)
    (hr1 : d - m < r1) (he : 1 ≤ e) (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hH3 : (5 + ((r1 : ℝ) - ↑(d - m)) / (↑(d - 2) * ↑(d - m))) * (e : ℝ) ≤ 5 * (r0 : ℝ))
    (har_le_r1 : ar ≤ r1) (hwr_le_e : wr ≤ e) (har_le_dm1 : ar ≤ d - 1) :
    let b : ℝ := ↑(d - m)
    let b1 : ℝ := ↑(d - m - 1)
    let D : ℝ := ↑(d - 2)
    let y : ℝ := ((r1 : ℝ) - b) / (D * b)
    let A0 : ℝ := 5 * (r0 : ℝ) / (5 + y)
    let β0 : ℝ := 16 * y / (16 * y + 1)
    let H0 : ℝ := srHY y (r0 : ℝ) (e : ℝ)
    let y_lo : ℝ := max 0 ((b * y - 1) / b1)
    let L_y : ℝ := A0 * dRdA A0 (e : ℝ) / 5 + 16 * ((e : ℝ) - srR A0 (e : ℝ)) / ((16 * y + 1) * (16 * y_lo + 1))
    let M0 : ℝ := (e : ℝ) - H0
    let M0t : ℝ := min M0 (L_y * (y - y_lo))
    let K : ℝ := L_y / (D * b1)
    let abar : ℝ := (r1 : ℝ) / b
    let cw : ℝ := 2 - β0 * (feR A0 (e : ℝ) + dRdA A0 (e : ℝ))
    let lam : ℝ := min cw (4 * abar / ↑(d - 1))
    let δ : ℝ := (ar : ℝ) - abar
    let u : ℝ := if δ ≤ 0 then 0 else min M0t (K * δ)
    srHDef d (m + 1) (r1 - ar + dur) (r0 + wr) (e - wr) - H0 - (wr : ℝ) ≤ u - lam * (wr : ℝ) := by
  dsimp only
  set b : ℝ := ↑(d - m)
  set b1 : ℝ := ↑(d - m - 1)
  set D : ℝ := ↑(d - 2)
  have hb_pos : 0 < b := Nat.cast_pos.mpr (by omega)
  have hb1_pos : 0 < b1 := Nat.cast_pos.mpr (by omega)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (by omega)
  have hb1_eq : b1 = b - 1 := by
    dsimp only [b1, b]; rw [Nat.cast_sub (by omega : 1 ≤ d - m)]; simp
  have hdm1_D : ((d - 1 : ℕ) : ℝ) = D + 1 := by
    dsimp only [D]; have hn : d - 1 = d - 2 + 1 := by omega
    exact_mod_cast hn
  have hb_dm1 : ((d - (m + 1) : ℕ) : ℝ) = b1 := by
    dsimp only [b1]; exact congrArg Nat.cast (by omega)
  set y : ℝ := ((r1 : ℝ) - b) / (D * b)
  set A0 : ℝ := 5 * (r0 : ℝ) / (5 + y)
  set β0 : ℝ := 16 * y / (16 * y + 1)
  set H0 : ℝ := srHY y (r0 : ℝ) (e : ℝ)
  set y_lo : ℝ := max 0 ((b * y - 1) / b1)
  set L_y : ℝ := A0 * dRdA A0 (e : ℝ) / 5 + 16 * ((e : ℝ) - srR A0 (e : ℝ)) / ((16 * y + 1) * (16 * y_lo + 1))
  set M0 : ℝ := (e : ℝ) - H0
  set M0t : ℝ := min M0 (L_y * (y - y_lo))
  set K : ℝ := L_y / (D * b1)
  set abar : ℝ := (r1 : ℝ) / b
  set cw : ℝ := 2 - β0 * (feR A0 (e : ℝ) + dRdA A0 (e : ℝ))
  set lam : ℝ := min cw (4 * abar / ↑(d - 1))
  set δ : ℝ := (ar : ℝ) - abar
  set u : ℝ := if δ ≤ 0 then 0 else min M0t (K * δ)
  have hy_pos : 0 < y := by
    dsimp only [y]
    have hlt : b < (r1 : ℝ) := by dsimp only [b]; exact_mod_cast hr1
    exact div_pos (by linarith) (mul_pos hD_pos hb_pos)
  have hy_lt1 : y < 1 := by
    dsimp only [y]
    rw [div_lt_one (mul_pos hD_pos hb_pos)]
    have h1 : (r1 : ℝ) + (e : ℝ) ≤ ((d - 1 : ℕ) : ℝ) * b := by
      have : ((r1 + e : ℕ) : ℝ) ≤ (((d - 1) * (d - m) : ℕ) : ℝ) := Nat.cast_le.mpr hr1e
      push_cast at this; dsimp only [b]; linarith
    have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
    rw [hdm1_D] at h1
    nlinarith
  have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA0_ge_e : (e : ℝ) ≤ A0 := by
    dsimp only [A0]; rw [le_div_iff₀ (by linarith)]; linarith
  have hA0_pos : 0 < A0 := lt_of_lt_of_le he_pos hA0_ge_e
  have hylo_le_y : y_lo ≤ y := by
    dsimp only [y_lo]
    refine max_le (le_of_lt hy_pos) ?_
    rw [div_le_iff₀ hb1_pos]; nlinarith [hb1_eq]
  have hylo_nn : 0 ≤ y_lo := le_max_left _ _
  have hLy_nn : 0 ≤ L_y := by
    dsimp only [L_y]
    have heR : 0 ≤ (e : ℝ) - srR A0 (e : ℝ) := by
      have := le_trans (srR_le_min' (le_of_lt hA0_pos) (le_of_lt he_pos)) (min_le_right A0 (e : ℝ))
      linarith
    have hdA : 0 ≤ dRdA A0 (e : ℝ) := by unfold dRdA; positivity
    positivity
  have hlam_le_cw : lam ≤ cw := min_le_left _ _
  have har_le_D1 : (ar : ℝ) ≤ D + 1 := by
    have hcast : (ar : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr har_le_dm1
    linarith [hdm1_D]
  rw [srHDef_eq_srHY (by omega) (by omega), hb_dm1]
  set ys' : ℝ := max 0 ((((r1 - ar + dur : ℕ) : ℝ) - b1) / (D * b1))
  set y_eff : ℝ := min y ys'
  have hy_eff_le_ys' : y_eff ≤ ys' := min_le_right _ _
  have hy_eff_le_y : y_eff ≤ y := min_le_left _ _
  have hy_eff_nn : 0 ≤ y_eff := le_min (le_of_lt hy_pos) (le_max_left _ _)
  have hys'_ge_lin : y - δ / (D * b1) ≤ ys' := by
    refine le_trans ?_ (le_max_right 0 _)
    have ha1'_ge : (r1 : ℝ) - (ar : ℝ) ≤ ((r1 - ar + dur : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub har_le_r1]; linarith [Nat.cast_nonneg (α := ℝ) dur]
    have hnum : ((r1 : ℝ) - (ar : ℝ) - b1) / (D * b1) = y - δ / (D * b1) := by
      dsimp only [y, δ, abar]
      field_simp [ne_of_gt hD_pos, ne_of_gt hb_pos, ne_of_gt hb1_pos]
      rw [hb1_eq]; ring
    rw [← hnum]
    exact div_le_div_of_nonneg_right (by linarith) (mul_nonneg (le_of_lt hD_pos) (le_of_lt hb1_pos))
  have hys'_ge_ylo : y_lo ≤ ys' := by
    dsimp only [y_lo]
    refine max_le (le_max_left _ _) ?_
    have h1 : (b * y - 1) / b1 ≤ y - δ / (D * b1) := by
      have hrew : (y - δ / (D * b1)) - (b * y - 1) / b1 = ((D + 1) - (ar : ℝ)) / (D * b1) := by
        dsimp only [y, δ, abar]
        field_simp [ne_of_gt hD_pos, ne_of_gt hb_pos, ne_of_gt hb1_pos]
        rw [hb1_eq]; ring
      have hnn : 0 ≤ ((D + 1) - (ar : ℝ)) / (D * b1) :=
        div_nonneg (sub_nonneg.mpr har_le_D1) (mul_nonneg (le_of_lt hD_pos) (le_of_lt hb1_pos))
      exact sub_nonneg.mp (hrew ▸ hnn)
    exact le_trans h1 hys'_ge_lin
  have hyeff_ge_ylo : y_lo ≤ y_eff := le_min hylo_le_y hys'_ge_ylo
  have hcast_r0w : ((r0 + wr : ℕ) : ℝ) = (r0 : ℝ) + (wr : ℝ) := by push_cast; rfl
  have hcast_ew : ((e - wr : ℕ) : ℝ) = (e : ℝ) - (wr : ℝ) := Nat.cast_sub hwr_le_e
  rw [hcast_r0w, hcast_ew]
  have hanti : srHY ys' ((r0 : ℝ) + (wr : ℝ)) ((e : ℝ) - (wr : ℝ)) ≤
      srHY y_eff ((r0 : ℝ) + (wr : ℝ)) ((e : ℝ) - (wr : ℝ)) :=
    srHY_antitone hy_eff_nn hy_eff_le_ys'
      (add_nonneg (Nat.cast_nonneg r0) (Nat.cast_nonneg wr))
      (sub_nonneg.mpr (Nat.cast_le.mpr hwr_le_e))
  have hw_step : srHY y_eff ((r0 : ℝ) + (wr : ℝ)) ((e : ℝ) - (wr : ℝ)) - srHY y_eff (r0 : ℝ) (e : ℝ) - (wr : ℝ) ≤
      -lam * (wr : ℝ) := by
    have h1 := srHY_w_step_H3 hy_eff_nn hy_eff_le_y he_pos (Nat.cast_nonneg wr)
      (Nat.cast_le.mpr hwr_le_e) hH3
    dsimp only at h1
    have h2 : -cw * (wr : ℝ) ≤ -lam * (wr : ℝ) :=
      mul_le_mul_of_nonneg_right (neg_le_neg hlam_le_cw) (Nat.cast_nonneg wr)
    exact le_trans h1 h2
  have hy_step : srHY y_eff (r0 : ℝ) (e : ℝ) - H0 ≤ u := by
    dsimp only [u]
    split_ifs with hδ
    · have hys'_ge_y : y ≤ ys' := by
        have hle : δ / (D * b1) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hδ (mul_nonneg (le_of_lt hD_pos) (le_of_lt hb1_pos))
        linarith [hys'_ge_lin]
      have hyeff_eq : y_eff = y := min_eq_left hys'_ge_y
      rw [hyeff_eq]; dsimp only [H0]; linarith
    · push Not at hδ
      have hlip := srHY_lip_y_H3 hylo_nn hyeff_ge_ylo hy_eff_le_y he_pos hH3
      dsimp only at hlip
      have hM0_cap : srHY y_eff (r0 : ℝ) (e : ℝ) - H0 ≤ M0 := by
        dsimp only [M0, srHY]
        have hA_eff_ge : (e : ℝ) ≤ 5 * (r0 : ℝ) / (5 + y_eff) := by
          rw [le_div_iff₀ (by linarith), mul_comm]
          have h5 : (5 + y_eff) * (e : ℝ) ≤ (5 + y) * (e : ℝ) :=
            mul_le_mul_of_nonneg_right (add_le_add (le_refl (5 : ℝ)) hy_eff_le_y) (le_of_lt he_pos)
          exact le_trans h5 hH3
        have hmin_e : min (5 * (r0 : ℝ) / (5 + y_eff)) (e : ℝ) = (e : ℝ) := min_eq_right hA_eff_ge
        have hR_le : srR (5 * (r0 : ℝ) / (5 + y_eff)) (e : ℝ) ≤ (e : ℝ) :=
          le_trans (srR_le_min' (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg r0)) (by linarith)) (le_of_lt he_pos))
            (min_le_right _ _)
        have hβ_nn : 0 ≤ 16 * y_eff / (16 * y_eff + 1) :=
          div_nonneg (by linarith) (by linarith)
        rw [hmin_e]
        have hle1 : (1 - 16 * y_eff / (16 * y_eff + 1)) * (e : ℝ) +
            16 * y_eff / (16 * y_eff + 1) * srR (5 * (r0 : ℝ) / (5 + y_eff)) (e : ℝ) ≤ (e : ℝ) :=
          calc (1 - 16 * y_eff / (16 * y_eff + 1)) * (e : ℝ) +
                16 * y_eff / (16 * y_eff + 1) * srR (5 * (r0 : ℝ) / (5 + y_eff)) (e : ℝ)
              ≤ (1 - 16 * y_eff / (16 * y_eff + 1)) * (e : ℝ) +
                16 * y_eff / (16 * y_eff + 1) * (e : ℝ) :=
                add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hR_le hβ_nn)
            _ = (e : ℝ) := by ring
        exact sub_le_sub_right hle1 H0
      have hdiff_le1 : y - y_eff ≤ y - y_lo := sub_le_sub_left hyeff_ge_ylo y
      have hdiff_le2 : y - y_eff ≤ δ / (D * b1) := by
        have hpos : 0 ≤ δ / (D * b1) :=
          div_nonneg (le_of_lt hδ) (mul_nonneg (le_of_lt hD_pos) (le_of_lt hb1_pos))
        have hmin : y - δ / (D * b1) ≤ y_eff := le_min (sub_le_self y hpos) hys'_ge_lin
        exact sub_le_iff_le_add.mpr (by linarith [hmin])
      refine le_min (le_min hM0_cap (le_trans hlip (mul_le_mul_of_nonneg_left hdiff_le1 hLy_nn))) ?_
      have hK_eq : L_y * (δ / (D * b1)) = K * δ := by dsimp only [K]; ring
      rw [← hK_eq]
      exact le_trans hlip (mul_le_mul_of_nonneg_left hdiff_le2 hLy_nn)
  have hsum1 : srHY ys' ((r0 : ℝ) + (wr : ℝ)) ((e : ℝ) - (wr : ℝ)) - srHY y_eff (r0 : ℝ) (e : ℝ) - (wr : ℝ) ≤
      -lam * (wr : ℝ) := le_trans (sub_le_sub_right (sub_le_sub_right hanti _) _) hw_step
  have hcomb : (srHY ys' ((r0 : ℝ) + (wr : ℝ)) ((e : ℝ) - (wr : ℝ)) - srHY y_eff (r0 : ℝ) (e : ℝ) - (wr : ℝ)) +
      (srHY y_eff (r0 : ℝ) (e : ℝ) - H0) ≤ (-lam * (wr : ℝ)) + u := add_le_add hsum1 hy_step
  have hidL : srHY ys' ((r0 : ℝ) + (wr : ℝ)) ((e : ℝ) - (wr : ℝ)) - H0 - (wr : ℝ) =
      (srHY ys' ((r0 : ℝ) + (wr : ℝ)) ((e : ℝ) - (wr : ℝ)) - srHY y_eff (r0 : ℝ) (e : ℝ) - (wr : ℝ)) +
      (srHY y_eff (r0 : ℝ) (e : ℝ) - H0) := by ring
  have hidR : u - lam * (wr : ℝ) = (-lam * (wr : ℝ)) + u := by ring
  rw [hidL, hidR]; exact hcomb
private lemma dual_quad_bound_H3 {n : ℕ} (a w : Fin n → ℝ)
    (b abar M0t K lam dm1 e : ℝ)
    (hcard : (Finset.univ : Finset (Fin n)).card = n)
    (hb : (n : ℝ) = b)
    (ha_nn : ∀ r, 0 ≤ a r) (hw_nn : ∀ r, 0 ≤ w r) (hw_le : ∀ r, w r ≤ dm1)
    (ha_sum : ∑ r, a r = b * abar) (hw_sum : ∑ r, w r = e)
    (hM0t_nn : 0 ≤ M0t) (hlam_nn : 0 ≤ lam) :
    ∑ r : Fin n, (-2 * (a r - abar) ^ 2 +
      a r * (if a r - abar ≤ 0 then 0 else min M0t (K * (a r - abar))) -
      lam * a r * w r) ≤
    b * (if K < 2 then min (abar * M0t) ((abar * K) ^ 2 / (4 * (2 - K))) else abar * M0t) -
      (lam * abar - lam ^ 2 * dm1 / 8) * e := by
  have hsum_const : ∀ c : ℝ, ∑ _r : Fin n, c = b * c := by
    intro c; rw [Finset.sum_const, hcard, nsmul_eq_mul, hb]
  have hsum_w_sq : ∑ r : Fin n, w r ^ 2 ≤ dm1 * e := by
    have h1 : ∀ r : Fin n, w r ^ 2 ≤ dm1 * w r := fun r => by
      calc w r ^ 2 = w r * w r := sq _
        _ ≤ dm1 * w r := mul_le_mul_of_nonneg_right (hw_le r) (hw_nn r)
    calc ∑ r, w r ^ 2 ≤ ∑ r, dm1 * w r := Finset.sum_le_sum fun r _ => h1 r
      _ = dm1 * ∑ r, w r := by rw [← Finset.mul_sum]
      _ = dm1 * e := by rw [hw_sum]
  have hbound_unif : ∑ r : Fin n,
      (-2 * (a r - abar) ^ 2 +
        a r * (if a r - abar ≤ 0 then 0 else min M0t (K * (a r - abar))) -
        lam * a r * w r) ≤ b * (abar * M0t) - (lam * abar - lam ^ 2 * dm1 / 8) * e := by
    have hterm : ∀ r : Fin n,
        -2 * (a r - abar) ^ 2 +
          a r * (if a r - abar ≤ 0 then 0 else min M0t (K * (a r - abar))) -
          lam * a r * w r ≤
        a r * M0t - lam * abar * w r + lam ^ 2 * w r ^ 2 / 8 := by
      intro r
      have hu_le : (if a r - abar ≤ 0 then 0 else min M0t (K * (a r - abar))) ≤ M0t := by
        split_ifs
        · exact hM0t_nn
        · exact min_le_left _ _
      have hmu := mul_le_mul_of_nonneg_left hu_le (ha_nn r)
      have hsq : 0 ≤ (4 * (a r - abar) + lam * w r) ^ 2 / 8 :=
        div_nonneg (sq_nonneg _) (by norm_num)
      have hid : (a r * M0t - lam * abar * w r + lam ^ 2 * w r ^ 2 / 8) -
          (-2 * (a r - abar) ^ 2 +
            a r * (if a r - abar ≤ 0 then 0 else min M0t (K * (a r - abar))) -
            lam * a r * w r) =
          (a r * M0t - a r * (if a r - abar ≤ 0 then 0 else min M0t (K * (a r - abar)))) +
          (4 * (a r - abar) + lam * w r) ^ 2 / 8 := by ring
      exact sub_nonneg.mp (hid ▸ add_nonneg (sub_nonneg.mpr hmu) hsq)
    calc ∑ r, (-2 * (a r - abar) ^ 2 +
            a r * (if a r - abar ≤ 0 then 0 else min M0t (K * (a r - abar))) -
            lam * a r * w r)
        ≤ ∑ r, (a r * M0t - lam * abar * w r + lam ^ 2 * w r ^ 2 / 8) :=
          Finset.sum_le_sum fun r _ => hterm r
      _ = (∑ r, a r) * M0t - lam * abar * (∑ r, w r) + lam ^ 2 / 8 * (∑ r, w r ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
            have hlast : ∑ r : Fin n, lam ^ 2 * w r ^ 2 / 8 = lam ^ 2 / 8 * ∑ r : Fin n, w r ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            rw [hlast]
      _ ≤ b * (abar * M0t) - (lam * abar - lam ^ 2 * dm1 / 8) * e := by
            rw [ha_sum, hw_sum]
            have hmul_w := mul_le_mul_of_nonneg_left hsum_w_sq (div_nonneg (sq_nonneg lam) (by norm_num : (0 : ℝ) ≤ 8))
            have hid : (b * (abar * M0t) - (lam * abar - lam ^ 2 * dm1 / 8) * e) -
                (b * abar * M0t - lam * abar * e + lam ^ 2 / 8 * ∑ r : Fin n, w r ^ 2) =
                lam ^ 2 / 8 * (dm1 * e) - lam ^ 2 / 8 * ∑ r : Fin n, w r ^ 2 := by ring
            exact sub_nonneg.mp (hid ▸ sub_nonneg.mpr hmul_w)
  split_ifs with hK
  · have h2K : 0 < 2 - K := sub_pos.mpr hK
    have hbound_K : ∑ r : Fin n,
        (-2 * (a r - abar) ^ 2 +
          a r * (if a r - abar ≤ 0 then 0 else min M0t (K * (a r - abar))) -
          lam * a r * w r) ≤ b * ((abar * K) ^ 2 / (4 * (2 - K))) - (lam * abar - lam ^ 2 * dm1 / 8) * e := by
      have hterm : ∀ r : Fin n,
          -2 * (a r - abar) ^ 2 +
            a r * (if a r - abar ≤ 0 then 0 else min M0t (K * (a r - abar))) -
            lam * a r * w r ≤
          (abar * K) ^ 2 / (4 * (2 - K)) - lam * abar * w r + lam ^ 2 * w r ^ 2 / 8 := by
        intro r
        set δ : ℝ := a r - abar
        have ha_eq : a r = abar + δ := by dsimp only [δ]; ring
        split_ifs with hδ
        · have hsq : 0 ≤ (4 * δ + lam * w r) ^ 2 / 8 := div_nonneg (sq_nonneg _) (by norm_num)
          have hpos_B : 0 ≤ (abar * K) ^ 2 / (4 * (2 - K)) := div_nonneg (sq_nonneg _) (by linarith)
          rw [ha_eq]
          have hid : ((abar * K) ^ 2 / (4 * (2 - K)) - lam * abar * w r + lam ^ 2 * w r ^ 2 / 8) -
              (-2 * δ ^ 2 + (abar + δ) * 0 - lam * (abar + δ) * w r) =
              (abar * K) ^ 2 / (4 * (2 - K)) + (4 * δ + lam * w r) ^ 2 / 8 := by ring
          exact sub_nonneg.mp (hid ▸ add_nonneg hpos_B hsq)
        · push Not at hδ
          have hu_le : min M0t (K * δ) ≤ K * δ := min_le_right _ _
          have hlamδw : 0 ≤ lam * δ * w r := mul_nonneg (mul_nonneg hlam_nn (le_of_lt hδ)) (hw_nn r)
          have hquad : -2 * δ ^ 2 + (abar + δ) * (K * δ) ≤ (abar * K) ^ 2 / (4 * (2 - K)) := by
            rw [le_div_iff₀ (mul_pos (by norm_num) h2K)]
            have hid : (abar * K) ^ 2 - (-2 * δ ^ 2 + (abar + δ) * (K * δ)) * (4 * (2 - K)) =
                (2 * (2 - K) * δ - abar * K) ^ 2 := by ring
            exact sub_nonneg.mp (hid ▸ sq_nonneg _)
          have hlw_nn : 0 ≤ lam ^ 2 * w r ^ 2 / 8 :=
            div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
          have hmul_u := mul_le_mul_of_nonneg_left hu_le (ha_nn r)
          rw [ha_eq] at hmul_u ⊢
          have hid : ((abar * K) ^ 2 / (4 * (2 - K)) - lam * abar * w r + lam ^ 2 * w r ^ 2 / 8) -
              (-2 * δ ^ 2 + (abar + δ) * min M0t (K * δ) - lam * (abar + δ) * w r) =
              ((abar * K) ^ 2 / (4 * (2 - K)) - (-2 * δ ^ 2 + (abar + δ) * (K * δ))) +
              ((abar + δ) * (K * δ) - (abar + δ) * min M0t (K * δ)) +
              lam * δ * w r + lam ^ 2 * w r ^ 2 / 8 := by ring
          exact sub_nonneg.mp (hid ▸ add_nonneg (add_nonneg (add_nonneg (sub_nonneg.mpr hquad) (sub_nonneg.mpr hmul_u)) hlamδw) hlw_nn)
      calc ∑ r, (-2 * (a r - abar) ^ 2 +
              a r * (if a r - abar ≤ 0 then 0 else min M0t (K * (a r - abar))) -
              lam * a r * w r)
          ≤ ∑ r, ((abar * K) ^ 2 / (4 * (2 - K)) - lam * abar * w r + lam ^ 2 * w r ^ 2 / 8) :=
            Finset.sum_le_sum fun r _ => hterm r
        _ = b * ((abar * K) ^ 2 / (4 * (2 - K))) - lam * abar * (∑ r, w r) + lam ^ 2 / 8 * (∑ r, w r ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_const, ← Finset.mul_sum]
              have hlast : ∑ r : Fin n, lam ^ 2 * w r ^ 2 / 8 = lam ^ 2 / 8 * ∑ r : Fin n, w r ^ 2 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
              rw [hlast]
        _ ≤ b * ((abar * K) ^ 2 / (4 * (2 - K))) - (lam * abar - lam ^ 2 * dm1 / 8) * e := by
              rw [hw_sum]
              have hmul_w := mul_le_mul_of_nonneg_left hsum_w_sq (div_nonneg (sq_nonneg lam) (by norm_num : (0 : ℝ) ≤ 8))
              have hid : (b * ((abar * K) ^ 2 / (4 * (2 - K))) - (lam * abar - lam ^ 2 * dm1 / 8) * e) -
                  (b * ((abar * K) ^ 2 / (4 * (2 - K))) - lam * abar * e + lam ^ 2 / 8 * ∑ r : Fin n, w r ^ 2) =
                  lam ^ 2 / 8 * (dm1 * e) - lam ^ 2 / 8 * ∑ r : Fin n, w r ^ 2 := by ring
              exact sub_nonneg.mp (hid ▸ sub_nonneg.mpr hmul_w)
    rcases le_total (abar * M0t) ((abar * K) ^ 2 / (4 * (2 - K))) with h | h
    · rw [min_eq_left h]; exact hbound_unif
    · rw [min_eq_right h]; exact hbound_K
  · exact hbound_unif
private lemma dual_sum_H3 (d m r1 r0 e : ℕ) (hd : 8 ≤ d) (_hm : 1 ≤ m) (hmd : m + 3 ≤ d)
    (hr1 : d - m < r1) (hr0 : 1 ≤ r0) (he : 1 ≤ e) (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hH3 : (5 + ((r1 : ℝ) - ↑(d - m)) / (↑(d - 2) * ↑(d - m))) * (e : ℝ) ≤ 5 * (r0 : ℝ)) :
    ∀ (a du w : Fin (d - m) → ℕ), (∑ r, a r = r1) → (∑ r, w r = e) →
      (∀ r, a r + du r + w r ≤ d - 1 ∧ du r ≤ d - m - 1 ∧ r1 - a r + du r + (e - w r) ≤ (d - 1) * (d - m - 1)) →
      -alphaH3 d m r1 r0 e ≤
        ∑ r, (a r : ℝ) * (thDef d m r1 r0 e - thDef d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r)) := by
  intro a du w ha_sum hw_sum hvec
  set b : ℝ := ↑(d - m)
  set b1 : ℝ := ↑(d - m - 1)
  set b2 : ℝ := ↑(d - m - 2)
  set D : ℝ := ↑(d - 2)
  have hb_pos : 0 < b := Nat.cast_pos.mpr (by omega)
  have hb1_pos : 0 < b1 := Nat.cast_pos.mpr (by omega)
  have hb2_pos : 0 < b2 := Nat.cast_pos.mpr (by omega)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (by omega)
  have hb1_eq : b1 = b - 1 := by
    dsimp only [b1, b]; rw [Nat.cast_sub (by omega : 1 ≤ d - m)]; simp
  have hb2_eq : b2 = b - 2 := by
    dsimp only [b2, b]; rw [Nat.cast_sub (by omega : 2 ≤ d - m)]; simp
  have hdm1_eq : ((d - 1 : ℕ) : ℝ) = (m : ℝ) + b1 := by
    dsimp only [b1]; have hn : d - 1 = m + (d - m - 1) := by omega
    exact_mod_cast hn
  have hdm1_D : ((d - 1 : ℕ) : ℝ) = D + 1 := by
    dsimp only [D]; have hn : d - 1 = d - 2 + 1 := by omega
    exact_mod_cast hn
  have hb_dm1 : ((d - (m + 1) : ℕ) : ℝ) = b1 := by
    dsimp only [b1]; exact congrArg Nat.cast (by omega)
  have hb_dm2 : ((d - 1 - (m + 1) : ℕ) : ℝ) = b2 := by
    dsimp only [b2]; exact congrArg Nat.cast (by omega)
  have hb_dm1' : ((d - 1 - m : ℕ) : ℝ) = b1 := by
    dsimp only [b1]; exact congrArg Nat.cast (by omega)
  set y : ℝ := ((r1 : ℝ) - b) / (D * b)
  set A0 : ℝ := 5 * (r0 : ℝ) / (5 + y)
  set β0 : ℝ := 16 * y / (16 * y + 1)
  set H0 : ℝ := srHY y (r0 : ℝ) (e : ℝ)
  set y_lo : ℝ := max 0 ((b * y - 1) / b1)
  set L_y : ℝ := A0 * dRdA A0 (e : ℝ) / 5 + 16 * ((e : ℝ) - srR A0 (e : ℝ)) / ((16 * y + 1) * (16 * y_lo + 1))
  set M0 : ℝ := (e : ℝ) - H0
  set M0t : ℝ := min M0 (L_y * (y - y_lo))
  set K : ℝ := L_y / (D * b1)
  set abar : ℝ := (r1 : ℝ) / b
  set B_term : ℝ := if K < 2 then min (abar * M0t) ((abar * K) ^ 2 / (4 * (2 - K))) else abar * M0t
  set cw : ℝ := 2 - β0 * (feR A0 (e : ℝ) + dRdA A0 (e : ℝ))
  set lam : ℝ := min cw (4 * abar / ↑(d - 1))
  set saving : ℝ := (lam * abar - lam ^ 2 * ↑(d - 1) / 8) * (e : ℝ)
  have hy_pos : 0 < y := by
    dsimp only [y]
    have hlt : b < (r1 : ℝ) := by dsimp only [b]; exact_mod_cast hr1
    exact div_pos (by linarith) (mul_pos hD_pos hb_pos)
  have hy_lt1 : y < 1 := by
    dsimp only [y]
    rw [div_lt_one (mul_pos hD_pos hb_pos)]
    have h1 : (r1 : ℝ) + (e : ℝ) ≤ ((d - 1 : ℕ) : ℝ) * b := by
      have : ((r1 + e : ℕ) : ℝ) ≤ (((d - 1) * (d - m) : ℕ) : ℝ) := Nat.cast_le.mpr hr1e
      push_cast at this; dsimp only [b]; linarith
    have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
    rw [hdm1_D] at h1
    nlinarith
  have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA0_ge_e : (e : ℝ) ≤ A0 := by
    dsimp only [A0]; rw [le_div_iff₀ (by linarith)]; linarith
  have hA0_pos : 0 < A0 := lt_of_lt_of_le he_pos hA0_ge_e
  have hylo_le_y : y_lo ≤ y := by
    dsimp only [y_lo]
    refine max_le (le_of_lt hy_pos) ?_
    rw [div_le_iff₀ hb1_pos]; nlinarith [hb1_eq]
  have hylo_nn : 0 ≤ y_lo := le_max_left _ _
  have hLy_nn : 0 ≤ L_y := by
    dsimp only [L_y]
    have heR : 0 ≤ (e : ℝ) - srR A0 (e : ℝ) := by
      have := le_trans (srR_le_min' (le_of_lt hA0_pos) (le_of_lt he_pos)) (min_le_right A0 (e : ℝ))
      linarith
    have hdA : 0 ≤ dRdA A0 (e : ℝ) := by unfold dRdA; positivity
    positivity
  have hK_nn : 0 ≤ K := div_nonneg hLy_nn (mul_nonneg (le_of_lt hD_pos) (le_of_lt hb1_pos))
  have hM0_nn : 0 ≤ M0 := by
    dsimp only [M0, H0, srHY]
    have hmin : min A0 (e : ℝ) = (e : ℝ) := min_eq_right hA0_ge_e
    rw [hmin]
    have hβ_nn : 0 ≤ β0 := by dsimp only [β0]; positivity
    have hRle : srR A0 (e : ℝ) ≤ (e : ℝ) :=
      le_trans (srR_le_min' (le_of_lt hA0_pos) (le_of_lt he_pos)) (min_le_right _ _)
    nlinarith
  have hM0t_nn : 0 ≤ M0t := le_min hM0_nn (mul_nonneg hLy_nn (sub_nonneg.mpr hylo_le_y))
  have habar_pos : 0 < abar := by
    have hlt : b < (r1 : ℝ) := by dsimp only [b]; exact_mod_cast hr1
    dsimp only [abar]
    exact div_pos (by linarith) hb_pos
  have hcw_ge1 : 1 ≤ cw := by
    dsimp only [cw]
    have hβ1 : β0 ≤ 1 := by dsimp only [β0]; rw [div_le_one (by linarith)]; linarith
    have hβ0 : 0 ≤ β0 := by dsimp only [β0]; positivity
    have hfe_fA : feR A0 (e : ℝ) + dRdA A0 (e : ℝ) ≤ 1 := by
      unfold feR dRdA
      have hp : 0 < A0 + (e : ℝ) := by linarith
      rw [← add_div, div_le_one (pow_pos hp 4)]
      set u : ℝ := A0 - (e : ℝ)
      have hu : 0 ≤ u := sub_nonneg.mpr hA0_ge_e
      have hA : A0 = (e : ℝ) + u := by dsimp only [u]; ring
      have hid : (A0 + (e : ℝ)) ^ 4 - ((e : ℝ) ^ 2 * (6 * A0 ^ 2 + 4 * A0 * (e : ℝ) + (e : ℝ) ^ 2) +
          (e : ℝ) ^ 3 * (4 * A0 + (e : ℝ))) =
          u * (12 * (e : ℝ) ^ 3 + 18 * (e : ℝ) ^ 2 * u + 8 * (e : ℝ) * u ^ 2 + u ^ 3) := by
        rw [hA]; ring
      have hnn : 0 ≤ u * (12 * (e : ℝ) ^ 3 + 18 * (e : ℝ) ^ 2 * u + 8 * (e : ℝ) * u ^ 2 + u ^ 3) := by
        positivity
      linarith
    nlinarith
  have hlam_nn : 0 ≤ lam := by
    dsimp only [lam]; exact le_min (by linarith) (div_nonneg (by linarith) (Nat.cast_nonneg _))
  have hlam_le_cw : lam ≤ cw := min_le_left _ _
  have hH0_eq : srHDef d m r1 r0 e = H0 := by
    rw [srHDef_eq_srHY (by omega) (by omega)]
    have hmax : max 0 (((r1 : ℝ) - b) / (D * b)) = y := max_eq_right (le_of_lt hy_pos)
    dsimp only [H0, b, D] at hmax ⊢
    rw [hmax]
  suffices hS : ∑ r : Fin (d - m), (a r : ℝ) *
      (thDef d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) - thDef d m r1 r0 e) ≤
      (2 * H0 * abar + b * B_term - saving) / (b1 * b2) by
    have hneg : ∑ r : Fin (d - m), (a r : ℝ) *
        (thDef d m r1 r0 e - thDef d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r)) =
        -(∑ r : Fin (d - m), (a r : ℝ) *
          (thDef d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) - thDef d m r1 r0 e)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hneg]
    have hle : (2 * H0 * abar + b * B_term - saving) / (b1 * b2) ≤ alphaH3 d m r1 r0 e :=
      le_max_right _ _
    linarith
  have hcoord : ∀ r : Fin (d - m),
      b * b1 * b2 * (thDef d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) - thDef d m r1 r0 e) ≤
        2 * ((r1 : ℝ) - b * (a r : ℝ)) + 2 * H0 +
          b * (srHDef d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) - H0 - (w r : ℝ)) := by
    intro r
    have ha_le_r1 : a r ≤ r1 := by
      rw [← ha_sum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    have hdu_le : (du r : ℝ) ≤ (m : ℝ) + b1 - (a r : ℝ) - (w r : ℝ) := by
      have h1 : a r + du r + w r ≤ d - 1 := (hvec r).1
      have h2 : ((a r + du r + w r : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr h1
      push_cast at h2; linarith [hdm1_eq]
    have ha1'_cast : ((r1 - a r + du r : ℕ) : ℝ) = (r1 : ℝ) - (a r : ℝ) + (du r : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub ha_le_r1]
    unfold thDef
    rw [if_pos (by omega : m + 1 ≤ d - 2), if_pos (by omega : m ≤ d - 2),
        hb_dm1, hb_dm2, hb_dm1', hH0_eq, ha1'_cast]
    have hrew : b * b1 * b2 *
        ((((r1 : ℝ) - (a r : ℝ) + (du r : ℝ) +
          srHDef d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r)) / b1 - ((m + 1 : ℕ) : ℝ)) / b2 -
          (((r1 : ℝ) + H0) / b - (m : ℝ)) / b1) =
        b * ((r1 : ℝ) - (a r : ℝ) + (du r : ℝ) +
          srHDef d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) - ((m : ℝ) + 1) * b1) -
        b2 * ((r1 : ℝ) + H0 - (m : ℝ) * b) := by
      push_cast
      field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos, ne_of_gt hb2_pos]
    rw [hrew]
    have hmul_du : b * (du r : ℝ) ≤ b * ((m : ℝ) + b1 - (a r : ℝ) - (w r : ℝ)) :=
      mul_le_mul_of_nonneg_left hdu_le (le_of_lt hb_pos)
    have hident :
        b * ((r1 : ℝ) - (a r : ℝ) + ((m : ℝ) + b1 - (a r : ℝ) - (w r : ℝ)) +
          srHDef d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) - ((m : ℝ) + 1) * b1) -
        b2 * ((r1 : ℝ) + H0 - (m : ℝ) * b) =
        2 * ((r1 : ℝ) - b * (a r : ℝ)) + 2 * H0 +
          b * (srHDef d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) - H0 - (w r : ℝ)) := by
      rw [hb1_eq, hb2_eq]; ring
    linarith
  have hH_step : ∀ r : Fin (d - m),
      let δ : ℝ := (a r : ℝ) - abar
      let u : ℝ := if δ ≤ 0 then 0 else min M0t (K * δ)
      srHDef d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) - H0 - (w r : ℝ) ≤
        u - lam * (w r : ℝ) := by
    intro r
    have ha_le_r1 : a r ≤ r1 := by
      rw [← ha_sum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    have hw_le_e : w r ≤ e := by
      rw [← hw_sum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    have ha_le_dm1 : a r ≤ d - 1 := by have := (hvec r).1; omega
    exact dual_H_step_H3 d m r1 r0 e (a r) (du r) (w r) hd hmd hr1 he hr1e hH3 ha_le_r1 hw_le_e ha_le_dm1
  have hsum_a : ∑ r : Fin (d - m), (a r : ℝ) = (r1 : ℝ) := by exact_mod_cast ha_sum
  have hsum_w : ∑ r : Fin (d - m), (w r : ℝ) = (e : ℝ) := by exact_mod_cast hw_sum
  have hcard : (Finset.univ : Finset (Fin (d - m))).card = d - m := by simp
  have hsum_const : ∀ c : ℝ, ∑ _r : Fin (d - m), c = b * c := by
    intro c; rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hsum_δ : ∑ r : Fin (d - m), ((a r : ℝ) - abar) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_a, hsum_const]
    dsimp only [abar]; field_simp [ne_of_gt hb_pos]; ring
  have hsum_quad : ∑ r : Fin (d - m), (a r : ℝ) * (2 * ((r1 : ℝ) - b * (a r : ℝ))) =
      b * ∑ r : Fin (d - m), (-2 * ((a r : ℝ) - abar) ^ 2) := by
    rw [Finset.mul_sum]
    have h1 : ∀ r : Fin (d - m), (a r : ℝ) * (2 * ((r1 : ℝ) - b * (a r : ℝ))) =
        b * (-2 * ((a r : ℝ) - abar) ^ 2) + (-2 * (r1 : ℝ)) * ((a r : ℝ) - abar) := by
      intro r
      have hr1_eq : (r1 : ℝ) = b * abar := by dsimp only [abar]; field_simp [ne_of_gt hb_pos]
      rw [hr1_eq]; ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib]
    have hzero : ∑ r : Fin (d - m), (-2 * (r1 : ℝ)) * ((a r : ℝ) - abar) = 0 := by
      rw [← Finset.mul_sum, hsum_δ, mul_zero]
    rw [hzero, add_zero, ← Finset.mul_sum]
  have hmain_sum : b * b1 * b2 *
      ∑ r : Fin (d - m), (a r : ℝ) *
        (thDef d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) - thDef d m r1 r0 e) ≤
      b * (2 * H0 * abar) +
      b * ∑ r : Fin (d - m),
        (-2 * ((a r : ℝ) - abar) ^ 2 +
          (a r : ℝ) * (if (a r : ℝ) - abar ≤ 0 then 0 else min M0t (K * ((a r : ℝ) - abar))) -
          lam * (a r : ℝ) * (w r : ℝ)) := by
    rw [Finset.mul_sum]
    have hterm : ∀ r : Fin (d - m),
        b * b1 * b2 * ((a r : ℝ) *
          (thDef d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) - thDef d m r1 r0 e)) ≤
        (a r : ℝ) * (2 * ((r1 : ℝ) - b * (a r : ℝ))) +
        (a r : ℝ) * (2 * H0) +
        b * ((a r : ℝ) * (if (a r : ℝ) - abar ≤ 0 then 0 else min M0t (K * ((a r : ℝ) - abar))) -
          lam * (a r : ℝ) * (w r : ℝ)) := by
      intro r
      have hc := hcoord r
      have hh := hH_step r
      dsimp only at hh
      have ha_nn : (0 : ℝ) ≤ (a r : ℝ) := Nat.cast_nonneg _
      have hmul1 : (a r : ℝ) * (b * b1 * b2 * (thDef d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) - thDef d m r1 r0 e)) ≤
          (a r : ℝ) * (2 * ((r1 : ℝ) - b * (a r : ℝ)) + 2 * H0 +
            b * (srHDef d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) - H0 - (w r : ℝ))) :=
        mul_le_mul_of_nonneg_left hc ha_nn
      have hmul2 : (a r : ℝ) * (b * (srHDef d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) - H0 - (w r : ℝ))) ≤
          (a r : ℝ) * (b * ((if (a r : ℝ) - abar ≤ 0 then 0 else min M0t (K * ((a r : ℝ) - abar))) - lam * (w r : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (le_of_lt hb_pos)) ha_nn
      linarith
    calc ∑ r, b * b1 * b2 * ((a r : ℝ) * (thDef d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) - thDef d m r1 r0 e))
        ≤ ∑ r, ((a r : ℝ) * (2 * ((r1 : ℝ) - b * (a r : ℝ))) + (a r : ℝ) * (2 * H0) +
            b * ((a r : ℝ) * (if (a r : ℝ) - abar ≤ 0 then 0 else min M0t (K * ((a r : ℝ) - abar))) -
              lam * (a r : ℝ) * (w r : ℝ))) := Finset.sum_le_sum fun r _ => hterm r
      _ = (∑ r, (a r : ℝ) * (2 * ((r1 : ℝ) - b * (a r : ℝ)))) +
          (∑ r, (a r : ℝ) * (2 * H0)) +
          b * ∑ r, ((a r : ℝ) * (if (a r : ℝ) - abar ≤ 0 then 0 else min M0t (K * ((a r : ℝ) - abar))) -
            lam * (a r : ℝ) * (w r : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = b * (2 * H0 * abar) +
          b * ∑ r, (-2 * ((a r : ℝ) - abar) ^ 2 +
            (a r : ℝ) * (if (a r : ℝ) - abar ≤ 0 then 0 else min M0t (K * ((a r : ℝ) - abar))) -
            lam * (a r : ℝ) * (w r : ℝ)) := by
            rw [hsum_quad, ← Finset.sum_mul, hsum_a]
            have hr1_eq : (r1 : ℝ) = b * abar := by dsimp only [abar]; field_simp [ne_of_gt hb_pos]
            have hS : (∑ r : Fin (d - m), -2 * ((a r : ℝ) - abar) ^ 2) +
                (∑ r : Fin (d - m), ((a r : ℝ) * (if (a r : ℝ) - abar ≤ 0 then 0 else min M0t (K * ((a r : ℝ) - abar))) -
                  lam * (a r : ℝ) * (w r : ℝ))) =
                ∑ r : Fin (d - m), (-2 * ((a r : ℝ) - abar) ^ 2 +
                  (a r : ℝ) * (if (a r : ℝ) - abar ≤ 0 then 0 else min M0t (K * ((a r : ℝ) - abar))) -
                  lam * (a r : ℝ) * (w r : ℝ)) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun _ _ => by ring
            rw [hr1_eq, ← hS]; ring
  have hbound_B : ∑ r : Fin (d - m),
      (-2 * ((a r : ℝ) - abar) ^ 2 +
        (a r : ℝ) * (if (a r : ℝ) - abar ≤ 0 then 0 else min M0t (K * ((a r : ℝ) - abar))) -
        lam * (a r : ℝ) * (w r : ℝ)) ≤ b * B_term - saving := by
    have hr1_eq : (r1 : ℝ) = b * abar := by dsimp only [abar]; field_simp [ne_of_gt hb_pos]
    exact dual_quad_bound_H3 (fun r => (a r : ℝ)) (fun r => (w r : ℝ))
      b abar M0t K lam ((d - 1 : ℕ) : ℝ) (e : ℝ) hcard rfl
      (fun r => Nat.cast_nonneg _) (fun r => Nat.cast_nonneg _)
      (fun r => Nat.cast_le.mpr (by have := (hvec r).1; omega))
      (hsum_a.trans hr1_eq) hsum_w hM0t_nn hlam_nn
  rw [le_div_iff₀ (mul_pos hb1_pos hb2_pos)]
  have hcomb : b * (b1 * b2 *
      ∑ r : Fin (d - m), (a r : ℝ) *
        (thDef d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) - thDef d m r1 r0 e)) ≤
      b * (2 * H0 * abar + b * B_term - saving) := by
    have hmul := mul_le_mul_of_nonneg_left hbound_B (le_of_lt hb_pos)
    have hstep := le_trans hmain_sum (add_le_add (le_refl (b * (2 * H0 * abar))) hmul)
    have hidL : b * b1 * b2 *
        ∑ r : Fin (d - m), (a r : ℝ) *
          (thDef d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) - thDef d m r1 r0 e) =
        b * (b1 * b2 *
          ∑ r : Fin (d - m), (a r : ℝ) *
            (thDef d (m + 1) (r1 - a r + du r) (r0 + w r) (e - w r) - thDef d m r1 r0 e)) := by ring
    have hidR : b * (2 * H0 * abar) + b * (b * B_term - saving) = b * (2 * H0 * abar + b * B_term - saving) := by ring
    rw [← hidL, ← hidR]; exact hstep
  have hdiv := le_of_mul_le_mul_left hcomb hb_pos
  rw [mul_comm] at hdiv
  exact hdiv
private lemma one_sub_prod_le_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∏ i ∈ s, (1 - f i) ≤ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a t)
    have hfa1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a t)
    have hprod_le1 : ∏ i ∈ t, (1 - f i) ≤ 1 :=
      Finset.prod_le_one (fun i hi => sub_nonneg.mpr (hf1 i (Finset.mem_insert_of_mem hi)))
        (fun i hi => by linarith [hf0 i (Finset.mem_insert_of_mem hi)])
    have hih := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
    nlinarith
private lemma one_sub_P1_le (d m : ℕ) (θ0 θW : ℝ) (hm3 : m + 3 ≤ d)
    (hθ0_le1 : θ0 ≤ 1) (hx0_gt1 : 1 < xVDef d m θ0) :
    let B1 := ∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xVDef d j θ0 * (xVDef d j θ0 - 1))
    let P1 := ∏ j ∈ Finset.Ico (m + 1) (d - 1),
      xVDef d j (max θ0 θW) * (xVDef d j θ0 - 1) / (xVDef d j θ0 * (xVDef d j (max θ0 θW) - 1))
    1 - P1 ≤ max 0 (θW - θ0) * B1 := by
  intro B1 P1
  set Δ : ℝ := max 0 (θW - θ0)
  have hΔ_nn : 0 ≤ Δ := le_max_left _ _
  have hmx : max θ0 θW = θ0 + Δ := by
    dsimp only [Δ]; rcases le_total θW θ0 with h | h
    · rw [max_eq_left h, max_eq_left (by linarith)]; ring
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
  have hxj_gt1 : ∀ j ∈ Finset.Ico (m + 1) (d - 1), 1 < xVDef d j θ0 := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have hdiff : xVDef d j θ0 - xVDef d m θ0 = ((j : ℝ) - (m : ℝ)) * (1 - θ0) := by
      unfold xVDef; ring
    have hjm : (0 : ℝ) ≤ (j : ℝ) - (m : ℝ) := by
      have : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega); linarith
    nlinarith
  have hfac_eq : ∀ j ∈ Finset.Ico (m + 1) (d - 1),
      xVDef d j (max θ0 θW) * (xVDef d j θ0 - 1) / (xVDef d j θ0 * (xVDef d j (max θ0 θW) - 1)) =
      1 - ((d - 1 - j : ℕ) : ℝ) * Δ / (xVDef d j θ0 * (xVDef d j (max θ0 θW) - 1)) := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have hxj0 : 1 < xVDef d j θ0 := hxj_gt1 j (Finset.mem_Ico.mpr hj)
    have hxjm : xVDef d j (max θ0 θW) = xVDef d j θ0 + ((d - 1 - j : ℕ) : ℝ) * Δ := by
      rw [hmx]; unfold xVDef
      have hcast : (d : ℝ) - 1 - (j : ℝ) = ((d - 1 - j : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      rw [hcast]; ring
    have hxj_m_gt1 : 1 < xVDef d j (max θ0 θW) := by
      rw [hxjm]; have : 0 ≤ ((d - 1 - j : ℕ) : ℝ) * Δ := by positivity
      linarith
    rw [hxjm]
    field_simp [ne_of_gt (by linarith : 0 < xVDef d j θ0),
      ne_of_gt (by linarith : 0 < xVDef d j θ0 + ((d - 1 - j : ℕ) : ℝ) * Δ - 1)]
    ring
  have hP1_rew : P1 = ∏ j ∈ Finset.Ico (m + 1) (d - 1),
      (1 - ((d - 1 - j : ℕ) : ℝ) * Δ / (xVDef d j θ0 * (xVDef d j (max θ0 θW) - 1))) :=
    Finset.prod_congr rfl hfac_eq
  rw [hP1_rew]
  have hf0 : ∀ j ∈ Finset.Ico (m + 1) (d - 1),
      0 ≤ ((d - 1 - j : ℕ) : ℝ) * Δ / (xVDef d j θ0 * (xVDef d j (max θ0 θW) - 1)) := by
    intro j hj
    have hxj0 := hxj_gt1 j hj
    have hxjm : xVDef d j θ0 ≤ xVDef d j (max θ0 θW) := by
      rw [hmx]; unfold xVDef
      simp only [Finset.mem_Ico] at hj
      have h1 : (0 : ℝ) ≤ (d : ℝ) - 1 - (j : ℝ) := by
        have : (j : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ d)
        linarith
      nlinarith
    have hxj0_pos : 0 < xVDef d j θ0 := by linarith
    have hxjm_sub : 0 < xVDef d j (max θ0 θW) - 1 := by linarith
    positivity
  have hf1 : ∀ j ∈ Finset.Ico (m + 1) (d - 1),
      ((d - 1 - j : ℕ) : ℝ) * Δ / (xVDef d j θ0 * (xVDef d j (max θ0 θW) - 1)) ≤ 1 := by
    intro j hj
    have hxj0 := hxj_gt1 j hj
    simp only [Finset.mem_Ico] at hj
    have hxjm : xVDef d j (max θ0 θW) = xVDef d j θ0 + ((d - 1 - j : ℕ) : ℝ) * Δ := by
      rw [hmx]; unfold xVDef
      have hcast : (d : ℝ) - 1 - (j : ℝ) = ((d - 1 - j : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      rw [hcast]; ring
    have hden_pos : 0 < xVDef d j θ0 * (xVDef d j (max θ0 θW) - 1) := by
      rw [hxjm]
      have hnn : 0 ≤ ((d - 1 - j : ℕ) : ℝ) * Δ := by positivity
      have h1 : 0 < xVDef d j θ0 := by linarith
      have h2 : 0 < xVDef d j θ0 + ((d - 1 - j : ℕ) : ℝ) * Δ - 1 := by linarith
      exact mul_pos h1 h2
    rw [div_le_one hden_pos, hxjm]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (d - 1 - j)) hΔ_nn]
  refine le_trans (one_sub_prod_le_sum _ _ hf0 hf1) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hxj0 := hxj_gt1 j hj
  simp only [Finset.mem_Ico] at hj
  have hxjm : xVDef d j θ0 ≤ xVDef d j (max θ0 θW) := by
    rw [hmx]; unfold xVDef
    have h1 : (0 : ℝ) ≤ (d : ℝ) - 1 - (j : ℝ) := by
      have : (j : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ d)
      linarith
    nlinarith
  have hrew : Δ * (((d - 1 - j : ℕ) : ℝ) / (xVDef d j θ0 * (xVDef d j θ0 - 1))) =
      ((d - 1 - j : ℕ) : ℝ) * Δ / (xVDef d j θ0 * (xVDef d j θ0 - 1)) := by ring
  rw [hrew]
  exact div_le_div_of_nonneg_left (by positivity)
    (mul_pos (by linarith) (by linarith))
    (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
private lemma mlin_excess_bound {D x0 : ℝ} (hD : 0 < D) (hx0_pos : 0 < x0) (hx0_le : x0 ≤ D + 1) :
    max 0 (2 * x0 - (D + 2)) / (x0 * (x0 + D + 1)) ≤ 1 / (2 * (D + 1)) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, max_mul_of_nonneg _ _ (by positivity)]
  refine max_le (by rw [zero_mul]; positivity) ?_
  have h1 : x0 * (x0 + D + 1) - (2 * x0 - (D + 2)) * (2 * (D + 1)) =
      (D + 1 - x0) * (2 * (D + 1) - x0) + 2 * (D + 1) := by ring
  have h2 : 0 ≤ (D + 1 - x0) * (2 * (D + 1) - x0) + 2 * (D + 1) := by
    have ha : 0 ≤ D + 1 - x0 := by linarith
    have hb : 0 ≤ 2 * (D + 1) - x0 := by linarith
    nlinarith
  linarith
private lemma dmu_bound_H3 (d m r1 r0 e c : ℕ) (hd : 8 ≤ d) (_hm : 1 ≤ m) (hmd : m + 3 ≤ d)
    (hr1 : d - m < r1) (hr0 : 1 ≤ r0) (he : 1 ≤ e) (_hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hc1 : c ≤ d - m) (_hc2 : c ≤ d - 1) (hc3 : c ≤ e)
    (hH3 : (5 + ((r1 : ℝ) - ↑(d - m)) / (↑(d - 2) * ↑(d - m))) * (e : ℝ) ≤ 5 * (r0 : ℝ)) :
    let b : ℝ := ↑(d - m)
    let D : ℝ := ↑(d - 2)
    let y : ℝ := ((r1 : ℝ) - b) / (D * b)
    let A0 : ℝ := 5 * (r0 : ℝ) / (5 + y)
    let β0 : ℝ := 16 * y / (16 * y + 1)
    let H0 : ℝ := srHDef d m r1 r0 e
    let HW : ℝ := srHDef d m (r1 + c) (r0 + d - 2 - c) (e - c)
    let U : ℝ := b * feR A0 (e : ℝ) + max 0 (D - b) * dRdA A0 (e : ℝ)
    max 0 ((c : ℝ) + HW - H0) ≤ min ((e : ℝ) - H0) (β0 * U) := by
  intro b D y A0 β0 H0 HW U
  have hb_pos : 0 < b := Nat.cast_pos.mpr (by omega)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (by omega)
  have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy_pos : 0 < y := by
    dsimp only [y]
    have hlt : b < (r1 : ℝ) := by dsimp only [b]; exact_mod_cast hr1
    exact div_pos (by linarith) (mul_pos hD_pos hb_pos)
  have hA0_ge_e : (e : ℝ) ≤ A0 := by
    dsimp only [A0]; rw [le_div_iff₀ (by linarith)]; linarith
  have hA0_pos : 0 < A0 := lt_of_lt_of_le he_pos hA0_ge_e
  have hH0_eq : H0 = srHY y (r0 : ℝ) (e : ℝ) := by
    dsimp only [H0]
    rw [srHDef_eq_srHY (by omega) (by omega)]
    have hmax : max 0 (((r1 : ℝ) - b) / (D * b)) = y := max_eq_right (le_of_lt hy_pos)
    dsimp only [b, D] at hmax ⊢
    rw [hmax]
  have hH0_le_e : H0 ≤ (e : ℝ) := by
    rw [hH0_eq]; unfold srHY; dsimp only
    rw [min_eq_right hA0_ge_e]
    have hβ_nn : 0 ≤ β0 := by dsimp only [β0]; positivity
    have hRle : srR A0 (e : ℝ) ≤ (e : ℝ) :=
      le_trans (srR_le_min' (le_of_lt hA0_pos) (le_of_lt he_pos)) (min_le_right _ _)
    nlinarith
  have hU_nn : 0 ≤ U := by dsimp only [U, feR, dRdA]; positivity
  have hβ0_nn : 0 ≤ β0 := by dsimp only [β0]; positivity
  have hβ0_le1 : β0 ≤ 1 := by dsimp only [β0]; rw [div_le_one (by linarith)]; linarith
  have hHW_le_ec : HW ≤ ((e - c : ℕ) : ℝ) := by
    dsimp only [HW]
    rw [srHDef_eq_srHY (by omega) (by omega)]
    unfold srHY; dsimp only
    set ysW := max 0 ((((r1 + c : ℕ) : ℝ) - ↑(d - m)) / (↑(d - 2) * ↑(d - m)))
    set AW := 5 * ((r0 + d - 2 - c : ℕ) : ℝ) / (5 + ysW)
    set βW := 16 * ysW / (16 * ysW + 1)
    have hysW_nn : 0 ≤ ysW := le_max_left _ _
    have hAW_nn : 0 ≤ AW := by dsimp only [AW]; positivity
    have hβW_nn : 0 ≤ βW := by dsimp only [βW]; positivity
    have hβW_le1 : βW ≤ 1 := by dsimp only [βW]; rw [div_le_one (by linarith)]; linarith
    have h1 : min AW ((e - c : ℕ) : ℝ) ≤ ((e - c : ℕ) : ℝ) := min_le_right _ _
    have h2 : srR AW ((e - c : ℕ) : ℝ) ≤ ((e - c : ℕ) : ℝ) :=
      le_trans (srR_le_min' hAW_nn (Nat.cast_nonneg _)) (min_le_right _ _)
    nlinarith
  have hbound1 : (c : ℝ) + HW - H0 ≤ (e : ℝ) - H0 := by
    have hcast : ((e - c : ℕ) : ℝ) = (e : ℝ) - (c : ℝ) := Nat.cast_sub hc3
    linarith
  have hbound2 : (c : ℝ) + HW - H0 ≤ β0 * U := by
    set dr0_nat : ℕ := d - 2 - c
    have hr0W_le : r0 + d - 2 - c ≤ r0 + dr0_nat := by dsimp only [dr0_nat]; omega
    have hysW_ge : y ≤ max 0 ((((r1 + c : ℕ) : ℝ) - b) / (D * b)) := by
      refine le_trans ?_ (le_max_right 0 _)
      dsimp only [y]
      have : (r1 : ℝ) ≤ ((r1 + c : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) c]
      exact div_le_div_of_nonneg_right (by linarith) (mul_nonneg (le_of_lt hD_pos) (le_of_lt hb_pos))
    have hHW_le1 : HW ≤ srHY y ((r0 + dr0_nat : ℕ) : ℝ) ((e - c : ℕ) : ℝ) := by
      dsimp only [HW]
      rw [srHDef_eq_srHY (by omega) (by omega)]
      have h1 := srHY_antitone (a0 := ((r0 + d - 2 - c : ℕ) : ℝ)) (ae := ((e - c : ℕ) : ℝ))
        (le_of_lt hy_pos) hysW_ge (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      unfold srHY at h1 ⊢; dsimp only at h1 ⊢
      have hA_le : 5 * ((r0 + d - 2 - c : ℕ) : ℝ) / (5 + y) ≤ 5 * ((r0 + dr0_nat : ℕ) : ℝ) / (5 + y) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr0W_le) (by norm_num)) (by linarith)
      have hmin_le := min_le_min_right ((e - c : ℕ) : ℝ) hA_le
      have hR_le := srR_mono_left' (e := ((e - c : ℕ) : ℝ)) (by positivity) hA_le (Nat.cast_nonneg _)
      have h2 : (1 - β0) * min (5 * ((r0 + d - 2 - c : ℕ) : ℝ) / (5 + y)) ((e - c : ℕ) : ℝ) +
          β0 * srR (5 * ((r0 + d - 2 - c : ℕ) : ℝ) / (5 + y)) ((e - c : ℕ) : ℝ) ≤
          (1 - β0) * min (5 * ((r0 + dr0_nat : ℕ) : ℝ) / (5 + y)) ((e - c : ℕ) : ℝ) +
          β0 * srR (5 * ((r0 + dr0_nat : ℕ) : ℝ) / (5 + y)) ((e - c : ℕ) : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hmin_le (sub_nonneg.mpr hβ0_le1))
          (mul_le_mul_of_nonneg_left hR_le hβ0_nn)
      exact le_trans h1 h2
    have hcast_ec : ((e - c : ℕ) : ℝ) = (e : ℝ) - (c : ℝ) := Nat.cast_sub hc3
    have hcast_r0d : 5 * ((r0 + dr0_nat : ℕ) : ℝ) / (5 + y) = A0 + (5 / (5 + y)) * (dr0_nat : ℝ) := by
      dsimp only [A0]; push_cast; ring
    have hA'_ge : A0 ≤ A0 + (5 / (5 + y)) * (dr0_nat : ℝ) := by
      have : 0 ≤ (5 / (5 + y)) * (dr0_nat : ℝ) := by positivity
      linarith
    have hmin_W : min (A0 + (5 / (5 + y)) * (dr0_nat : ℝ)) ((e : ℝ) - (c : ℝ)) = (e : ℝ) - (c : ℝ) := by
      apply min_eq_right; linarith [Nat.cast_nonneg (α := ℝ) c]
    have hmin_0 : min A0 (e : ℝ) = (e : ℝ) := min_eq_right hA0_ge_e
    have hR_step := srR_sub_le_tangent (A' := A0 + (5 / (5 + y)) * (dr0_nat : ℝ)) (e' := (e : ℝ) - (c : ℝ))
      hA0_pos he_pos (by linarith) (by linarith [Nat.cast_le (α := ℝ).mpr hc3])
    have hfe_eq : 1 - dRde A0 (e : ℝ) = feR A0 (e : ℝ) := by
      have := dRde_add_feR (by linarith : 0 < A0 + (e : ℝ)); linarith
    have hc0_le1 : 5 / (5 + y) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hdiff_srHY : (c : ℝ) + srHY y ((r0 + dr0_nat : ℕ) : ℝ) ((e - c : ℕ) : ℝ) - H0 ≤
        β0 * ((c : ℝ) * feR A0 (e : ℝ) + (dr0_nat : ℝ) * dRdA A0 (e : ℝ)) := by
      rw [hH0_eq]; unfold srHY; dsimp only
      rw [hcast_ec, hcast_r0d, hmin_W, hmin_0]
      have hR_step2 : srR (A0 + 5 / (5 + y) * (dr0_nat : ℝ)) ((e : ℝ) - (c : ℝ)) - srR A0 (e : ℝ) ≤
          (dr0_nat : ℝ) * dRdA A0 (e : ℝ) - (c : ℝ) * dRde A0 (e : ℝ) := by
        have hdA_nn : 0 ≤ dRdA A0 (e : ℝ) := by unfold dRdA; positivity
        have hmul : 5 / (5 + y) * (dr0_nat : ℝ) * dRdA A0 (e : ℝ) ≤ (dr0_nat : ℝ) * dRdA A0 (e : ℝ) := by
          have h1 : 5 / (5 + y) * (dr0_nat : ℝ) ≤ 1 * (dr0_nat : ℝ) :=
            mul_le_mul_of_nonneg_right hc0_le1 (Nat.cast_nonneg _)
          have h2 := mul_le_mul_of_nonneg_right h1 hdA_nn
          linarith
        linarith
      have hrew : (c : ℝ) + ((1 - β0) * ((e : ℝ) - (c : ℝ)) + β0 * srR (A0 + 5 / (5 + y) * (dr0_nat : ℝ)) ((e : ℝ) - (c : ℝ))) -
          ((1 - β0) * (e : ℝ) + β0 * srR A0 (e : ℝ)) =
          β0 * ((c : ℝ) + (srR (A0 + 5 / (5 + y) * (dr0_nat : ℝ)) ((e : ℝ) - (c : ℝ)) - srR A0 (e : ℝ))) := by ring
      rw [hrew]
      have hinner : (c : ℝ) + (srR (A0 + 5 / (5 + y) * (dr0_nat : ℝ)) ((e : ℝ) - (c : ℝ)) - srR A0 (e : ℝ)) ≤
          (c : ℝ) * feR A0 (e : ℝ) + (dr0_nat : ℝ) * dRdA A0 (e : ℝ) := by
        rw [← hfe_eq]; linarith
      exact mul_le_mul_of_nonneg_left hinner hβ0_nn
    have hfe_ge_fA : dRdA A0 (e : ℝ) ≤ feR A0 (e : ℝ) := by
      unfold dRdA feR
      have hp : 0 < (A0 + (e : ℝ)) ^ 4 := by positivity
      rw [div_le_div_iff_of_pos_right hp]
      have hid : (e : ℝ) ^ 2 * (6 * A0 ^ 2 + 4 * A0 * (e : ℝ) + (e : ℝ) ^ 2) -
          (e : ℝ) ^ 3 * (4 * A0 + (e : ℝ)) = 6 * A0 ^ 2 * (e : ℝ) ^ 2 := by ring
      have hnn : 0 ≤ 6 * A0 ^ 2 * (e : ℝ) ^ 2 := by positivity
      linarith
    have hcd_le_U : (c : ℝ) * feR A0 (e : ℝ) + (dr0_nat : ℝ) * dRdA A0 (e : ℝ) ≤ U := by
      dsimp only [U]
      have hc_le_b : (c : ℝ) ≤ b := by dsimp only [b]; exact_mod_cast hc1
      have hsum_cd : (c : ℝ) + (dr0_nat : ℝ) ≤ max b D := by
        by_cases hcd : c ≤ d - 2
        · have h1 : c + dr0_nat = d - 2 := by dsimp only [dr0_nat]; omega
          have h2 : (c : ℝ) + (dr0_nat : ℝ) = D := by dsimp only [D]; exact_mod_cast h1
          rw [h2]; exact le_max_right _ _
        · have h1 : dr0_nat = 0 := by dsimp only [dr0_nat]; omega
          rw [h1, Nat.cast_zero, add_zero]
          exact le_trans hc_le_b (le_max_left _ _)
      have hmax_eq : b + max 0 (D - b) = max b D := by
        rcases le_total D b with h | h
        · rw [max_eq_left (sub_nonpos.mpr h), max_eq_left h]; ring
        · rw [max_eq_right (sub_nonneg.mpr h), max_eq_right h]; ring
      have hdA_nn : 0 ≤ dRdA A0 (e : ℝ) := by unfold dRdA; positivity
      have hprod1 : 0 ≤ (b - (c : ℝ)) * (feR A0 (e : ℝ) - dRdA A0 (e : ℝ)) :=
        mul_nonneg (sub_nonneg.mpr hc_le_b) (sub_nonneg.mpr hfe_ge_fA)
      have hprod2 : ((c : ℝ) + (dr0_nat : ℝ)) * dRdA A0 (e : ℝ) ≤ (b + max 0 (D - b)) * dRdA A0 (e : ℝ) := by
        rw [hmax_eq]; exact mul_le_mul_of_nonneg_right hsum_cd hdA_nn
      have hdiff_id : (b * feR A0 (e : ℝ) + max 0 (D - b) * dRdA A0 (e : ℝ)) -
          ((c : ℝ) * feR A0 (e : ℝ) + (dr0_nat : ℝ) * dRdA A0 (e : ℝ)) =
          (b - (c : ℝ)) * (feR A0 (e : ℝ) - dRdA A0 (e : ℝ)) +
          ((b + max 0 (D - b)) * dRdA A0 (e : ℝ) - ((c : ℝ) + (dr0_nat : ℝ)) * dRdA A0 (e : ℝ)) := by ring
      exact sub_nonneg.mp (hdiff_id ▸ add_nonneg hprod1 (sub_nonneg.mpr hprod2))
    have hfinal1 : (c : ℝ) + HW - H0 ≤ (c : ℝ) + srHY y ((r0 + dr0_nat : ℕ) : ℝ) ((e - c : ℕ) : ℝ) - H0 :=
      sub_le_sub_right (add_le_add (le_refl (c : ℝ)) hHW_le1) H0
    exact le_trans hfinal1 (le_trans hdiff_srHY (mul_le_mul_of_nonneg_left hcd_le_U hβ0_nn))
  have hU_nn : 0 ≤ U := by
    dsimp only [U]
    have hfe_nn : 0 ≤ feR A0 (e : ℝ) := by unfold feR; positivity
    have hdA_nn : 0 ≤ dRdA A0 (e : ℝ) := by unfold dRdA; positivity
    exact add_nonneg (mul_nonneg (le_of_lt hb_pos) hfe_nn) (mul_nonneg (le_max_left _ _) hdA_nn)
  exact max_le (le_min (sub_nonneg.mpr hH0_le_e) (mul_nonneg hβ0_nn hU_nn)) (le_min hbound1 hbound2)
private lemma B1_nonneg (d m : ℕ) (θ0 : ℝ) (hθ0 : θ0 ≤ 1) (hx0 : 1 < xVDef d m θ0) :
    0 ≤ ∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xVDef d j θ0 * (xVDef d j θ0 - 1)) := by
  refine Finset.sum_nonneg fun j hj => ?_
  simp only [Finset.mem_Ico] at hj
  have hxj : 1 < xVDef d j θ0 := by
    have hd' : xVDef d j θ0 - xVDef d m θ0 = ((j : ℝ) - (m : ℝ)) * (1 - θ0) := by unfold xVDef; ring
    have hjm : (0 : ℝ) ≤ (j : ℝ) - (m : ℝ) := by
      have : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega); linarith
    nlinarith
  positivity
private lemma one_sub_P1_nonneg (d m : ℕ) (θ0 θW : ℝ) (hθ0 : θ0 ≤ 1) (hx0 : 1 < xVDef d m θ0) :
    0 ≤ 1 - ∏ j ∈ Finset.Ico (m + 1) (d - 1),
      xVDef d j (max θ0 θW) * (xVDef d j θ0 - 1) / (xVDef d j θ0 * (xVDef d j (max θ0 θW) - 1)) := by
  rw [sub_nonneg]
  refine Finset.prod_le_one (fun j hj => ?_) (fun j hj => ?_)
  · simp only [Finset.mem_Ico] at hj
    have hxj0 : 1 < xVDef d j θ0 := by
      have hd' : xVDef d j θ0 - xVDef d m θ0 = ((j : ℝ) - (m : ℝ)) * (1 - θ0) := by unfold xVDef; ring
      have hjm : (0 : ℝ) ≤ (j : ℝ) - (m : ℝ) := by
        have : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega); linarith
      nlinarith
    have hxjm : xVDef d j θ0 ≤ xVDef d j (max θ0 θW) := by
      unfold xVDef
      have h1 : (0 : ℝ) ≤ (d : ℝ) - 1 - (j : ℝ) := by
        have hj1 : (j : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ d)
        linarith
      nlinarith [le_max_left θ0 θW]
    have hxjm1 : 1 < xVDef d j (max θ0 θW) := lt_of_lt_of_le hxj0 hxjm
    have h0 : 0 < xVDef d j θ0 - 1 := sub_pos.mpr hxj0
    have h1' : 0 < xVDef d j (max θ0 θW) - 1 := sub_pos.mpr hxjm1
    positivity
  · simp only [Finset.mem_Ico] at hj
    have hxj0 : 1 < xVDef d j θ0 := by
      have hd' : xVDef d j θ0 - xVDef d m θ0 = ((j : ℝ) - (m : ℝ)) * (1 - θ0) := by unfold xVDef; ring
      have hjm : (0 : ℝ) ≤ (j : ℝ) - (m : ℝ) := by
        have : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega); linarith
      nlinarith
    have hxjm : xVDef d j θ0 ≤ xVDef d j (max θ0 θW) := by
      unfold xVDef
      have h1 : (0 : ℝ) ≤ (d : ℝ) - 1 - (j : ℝ) := by
        have hj1 : (j : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ d)
        linarith
      nlinarith [le_max_left θ0 θW]
    have hxjm1 : 1 < xVDef d j (max θ0 θW) := lt_of_lt_of_le hxj0 hxjm
    have h1' : 0 < xVDef d j (max θ0 θW) - 1 := sub_pos.mpr hxjm1
    rw [div_le_one (by positivity)]; nlinarith
private lemma alg_cancel_B1 (u b b1 x XB : ℝ) (hb : b ≠ 0) (hb1 : b1 ≠ 0) (hx : x ≠ 0) :
    (u / (b * b1)) * (b1 * XB / x) = u * XB / (b * x) := by
  field_simp
private lemma div_sub_div_eq (u m b b1 : ℝ) (hb : b ≠ 0) (hb1 : b1 ≠ 0) :
    (u / b - m) / b1 = (u - m * b) / (b * b1) := by
  field_simp
private lemma alg_cancel_Mlin (e1 e2 b1 b2 D x : ℝ) (hD : D ≠ 0) (hx : x ≠ 0) (hxD : x + (D + 1) ≠ 0) :
    (e1 + e2) * (b1 * ((D + 1) * b2 / (D * (x + (D + 1)))) / x) =
      (e1 / (x * (x + (D + 1))) + e2 / (x * (x + (D + 1)))) * (b1 * b2 * (D + 1) / D) := by
  field_simp
private lemma H3_primal_combine (d m r1 r0 : ℕ) (hmd : m + 3 ≤ d)
    (b b1 b2 D H0 θ0 θW dmu_cap α : ℝ)
    (hb_pos : 0 < b) (hb1_pos : 0 < b1) (_hb2_pos : 0 < b2) (hD_pos : 0 < D)
    (hb1_val : ((d - m - 1 : ℕ) : ℝ) = b1) (hb2_val : ((d - m - 2 : ℕ) : ℝ) = b2)
    (hD_val : ((d - 2 : ℕ) : ℝ) = D) (hdm1_D : ((d - 1 : ℕ) : ℝ) = D + 1)
    (hb2_eq : b2 = b - 2)
    (hμ0_eq : b * xVDef d m θ0 = (r1 : ℝ) + H0)
    (hx1_eq : xVDef d (m + 1) θ0 = (b2 * xVDef d m θ0 + (D + 1)) / b1)
    (hx2_eq : xVDef d (m + 2) θ0 = ((b2 - 1) * xVDef d m θ0 + 2 * (D + 1)) / b1)
    (hH0_nn : 0 ≤ H0) (hH0_le_r0 : H0 ≤ (r0 : ℝ))
    (hx0_gt1 : 1 < xVDef d m θ0) (_hx0_le : xVDef d m θ0 ≤ D + 1) (hθ0_le1 : θ0 ≤ 1)
    (hB1_le : (∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xVDef d j θ0 * (xVDef d j θ0 - 1))) ≤
        b1 * ((D + 1) * b2 / (D * (xVDef d m θ0 + (D + 1)))) / xVDef d m θ0)
    (hdmu_bound : max 0 (b * xVDef d m θW - b * xVDef d m θ0) ≤ dmu_cap)
    (hΔθ_eq : max 0 (θW - θ0) = max 0 (b * xVDef d m θW - b * xVDef d m θ0) / (b * b1))
    (hα_nn : 0 ≤ α)
    (hP1_A : α *
        ((max 0 (2 * xVDef d m θ0 - (D + 2)) / (xVDef d m θ0 * (xVDef d m θ0 + (D + 1))) +
            dmu_cap / (xVDef d m θ0 * (xVDef d m θ0 + (D + 1)))) * (b1 * b2 * (D + 1) / D) +
          b1 * b2 / ((b2 * xVDef d m θ0 + (D + 1)) / b1) +
        (1 - 1 / ((b2 * xVDef d m θ0 + (D + 1)) / b1)) *
          (↑(d - m - 3) * (D + 1) * (((b2 - 1) * xVDef d m θ0 + 2 * (D + 1)) / b1) /
            (D * ((b2 * xVDef d m θ0 + (D + 1)) / b1 + (D + 1))) *
            (b1 * b2 / ((b2 * xVDef d m θ0 + (D + 1)) / b1)))) ≤
        H0 * b - ((r0 : ℝ) - H0) * dmu_cap / (xVDef d m θ0 - 1) -
          (r0 : ℝ) * ((r1 : ℝ) + H0 + dmu_cap) *
            (dmu_cap * ((D + 1) * b2 / (D * (xVDef d m θ0 + (D + 1)))) / ((r1 : ℝ) + H0)))
    (hP2_A : α *
        ((max 0 (2 * xVDef d m θ0 - (D + 2)) / (xVDef d m θ0 * (xVDef d m θ0 + (D + 1))) +
            dmu_cap / (xVDef d m θ0 * (xVDef d m θ0 + (D + 1)))) * (b1 * b2 * (D + 1) / D) +
          b1 * b2 / ((b2 * xVDef d m θ0 + (D + 1)) / b1) +
        ↑(d - m - 3) * (D + 1) * (((b2 - 1) * xVDef d m θ0 + 2 * (D + 1)) / b1) /
          (D * ((b2 * xVDef d m θ0 + (D + 1)) / b1 + (D + 1))) *
          (b1 * b2 / ((b2 * xVDef d m θ0 + (D + 1)) / b1))) ≤
        H0 + (H0 * b - ((r0 : ℝ) - H0) * dmu_cap / (xVDef d m θ0 - 1) -
          (r0 : ℝ) * ((r1 : ℝ) + H0 + dmu_cap) *
            (dmu_cap * ((D + 1) * b2 / (D * (xVDef d m θ0 + (D + 1)))) / ((r1 : ℝ) + H0)))) :
    α *
        (max 0 (max (b * xVDef d m θ0) (b * xVDef d m θW) - ↑(d - (m + 1)) * xVDef d (m + 1) θ0 - 1) *
          (∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xVDef d j θ0 * (xVDef d j θ0 - 1))) +
          (↑(d - (m + 1)) : ℝ) * ↑(d - 1 - (m + 1)) / xVDef d (m + 1) θ0 +
        (1 - 1 / xVDef d (m + 1) θ0) *
          (↑(d - m - 3) * ↑(d - 1) * xVDef d (m + 2) θ0 / (↑(d - 2) * (xVDef d (m + 1) θ0 + ↑(d - 1))) *
            ((↑(d - (m + 1)) : ℝ) * ↑(d - 1 - (m + 1)) / xVDef d (m + 1) θ0))) ≤
        H0 * b - ((r0 : ℝ) - H0) * max 0 (b * xVDef d m θW - b * xVDef d m θ0) / (xVDef d m θ0 - 1) -
          (r0 : ℝ) * max (b * xVDef d m θ0) (b * xVDef d m θW) *
            (1 - ∏ j ∈ Finset.Ico (m + 1) (d - 1),
              xVDef d j (max θ0 θW) * (xVDef d j θ0 - 1) / (xVDef d j θ0 * (xVDef d j (max θ0 θW) - 1))) ∧
    α *
        (max 0 (max (b * xVDef d m θ0) (b * xVDef d m θW) - ↑(d - (m + 1)) * xVDef d (m + 1) θ0 - 1) *
          (∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xVDef d j θ0 * (xVDef d j θ0 - 1))) +
          (↑(d - (m + 1)) : ℝ) * ↑(d - 1 - (m + 1)) / xVDef d (m + 1) θ0 +
        ↑(d - m - 3) * ↑(d - 1) * xVDef d (m + 2) θ0 / (↑(d - 2) * (xVDef d (m + 1) θ0 + ↑(d - 1))) *
            ((↑(d - (m + 1)) : ℝ) * ↑(d - 1 - (m + 1)) / xVDef d (m + 1) θ0)) ≤
        H0 + (H0 * b - ((r0 : ℝ) - H0) * max 0 (b * xVDef d m θW - b * xVDef d m θ0) / (xVDef d m θ0 - 1) -
          (r0 : ℝ) * max (b * xVDef d m θ0) (b * xVDef d m θW) *
            (1 - ∏ j ∈ Finset.Ico (m + 1) (d - 1),
              xVDef d j (max θ0 θW) * (xVDef d j θ0 - 1) / (xVDef d j θ0 * (xVDef d j (max θ0 θW) - 1)))) := by
  have hP1 := one_sub_P1_le d m θ0 θW hmd hθ0_le1 hx0_gt1
  dsimp only at hP1
  have hB1_nn := B1_nonneg d m θ0 hθ0_le1 hx0_gt1
  have hdmu_nn : 0 ≤ dmu_cap := le_trans (le_max_left _ _) hdmu_bound
  have h1mP1 : 1 - (∏ j ∈ Finset.Ico (m + 1) (d - 1),
      xVDef d j (max θ0 θW) * (xVDef d j θ0 - 1) / (xVDef d j θ0 * (xVDef d j (max θ0 θW) - 1))) ≤
      dmu_cap * ((D + 1) * b2 / (D * (xVDef d m θ0 + (D + 1)))) / (b * xVDef d m θ0) := by
    have h1 : max 0 (θW - θ0) * (∑ j ∈ Finset.Ico (m + 1) (d - 1),
        ↑(d - 1 - j) / (xVDef d j θ0 * (xVDef d j θ0 - 1))) ≤
        (dmu_cap / (b * b1)) * (b1 * ((D + 1) * b2 / (D * (xVDef d m θ0 + (D + 1)))) / xVDef d m θ0) := by
      rw [hΔθ_eq]
      exact mul_le_mul (div_le_div_of_nonneg_right hdmu_bound (mul_nonneg (le_of_lt hb_pos) (le_of_lt hb1_pos)))
        hB1_le hB1_nn (div_nonneg hdmu_nn (mul_nonneg (le_of_lt hb_pos) (le_of_lt hb1_pos)))
    have hrew := alg_cancel_B1 dmu_cap b b1 (xVDef d m θ0) ((D + 1) * b2 / (D * (xVDef d m θ0 + (D + 1))))
      (ne_of_gt hb_pos) (ne_of_gt hb1_pos) (ne_of_gt (lt_trans zero_lt_one hx0_gt1))
    exact le_trans hP1 (hrew ▸ h1)
  have hmax_μ : max (b * xVDef d m θ0) (b * xVDef d m θW) ≤ (r1 : ℝ) + H0 + dmu_cap := by
    rw [hμ0_eq]
    refine max_le (le_add_of_nonneg_right hdmu_nn) ?_
    have h2 : b * xVDef d m θW - b * xVDef d m θ0 ≤ dmu_cap :=
      le_trans (le_max_right _ _) hdmu_bound
    linarith [hμ0_eq]
  have hQ0_ge :
      H0 * b - ((r0 : ℝ) - H0) * dmu_cap / (xVDef d m θ0 - 1) -
        (r0 : ℝ) * ((r1 : ℝ) + H0 + dmu_cap) *
          (dmu_cap * ((D + 1) * b2 / (D * (xVDef d m θ0 + (D + 1)))) / ((r1 : ℝ) + H0)) ≤
      H0 * b - ((r0 : ℝ) - H0) * max 0 (b * xVDef d m θW - b * xVDef d m θ0) / (xVDef d m θ0 - 1) -
        (r0 : ℝ) * max (b * xVDef d m θ0) (b * xVDef d m θW) *
          (1 - ∏ j ∈ Finset.Ico (m + 1) (d - 1),
            xVDef d j (max θ0 θW) * (xVDef d j θ0 - 1) / (xVDef d j θ0 * (xVDef d j (max θ0 θW) - 1))) := by
    have ht2 : ((r0 : ℝ) - H0) * max 0 (b * xVDef d m θW - b * xVDef d m θ0) / (xVDef d m θ0 - 1) ≤
        ((r0 : ℝ) - H0) * dmu_cap / (xVDef d m θ0 - 1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdmu_bound (sub_nonneg.mpr hH0_le_r0))
        (le_of_lt (sub_pos.mpr hx0_gt1))
    have h1mP1_nn := one_sub_P1_nonneg d m θ0 θW hθ0_le1 hx0_gt1
    rw [hμ0_eq] at h1mP1
    have hμ_ub_nn : 0 ≤ (r1 : ℝ) + H0 + dmu_cap :=
      add_nonneg (add_nonneg (Nat.cast_nonneg r1) hH0_nn) hdmu_nn
    have ht3 : (r0 : ℝ) * max (b * xVDef d m θ0) (b * xVDef d m θW) *
        (1 - ∏ j ∈ Finset.Ico (m + 1) (d - 1),
          xVDef d j (max θ0 θW) * (xVDef d j θ0 - 1) / (xVDef d j θ0 * (xVDef d j (max θ0 θW) - 1))) ≤
        (r0 : ℝ) * ((r1 : ℝ) + H0 + dmu_cap) *
          (dmu_cap * ((D + 1) * b2 / (D * (xVDef d m θ0 + (D + 1)))) / ((r1 : ℝ) + H0)) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hmax_μ h1mP1 h1mP1_nn hμ_ub_nn) (Nat.cast_nonneg r0)
    exact sub_le_sub (sub_le_sub_left ht2 (H0 * b)) ht3
  have hdm1_eq' : ((d - (m + 1) : ℕ) : ℝ) = b1 := by rw [← hb1_val]; congr 1
  have hdm2_eq' : ((d - 1 - (m + 1) : ℕ) : ℝ) = b2 := by rw [← hb2_val]; congr 1; omega
  have hMlin_le :
      max 0 (max (b * xVDef d m θ0) (b * xVDef d m θW) - ↑(d - (m + 1)) * xVDef d (m + 1) θ0 - 1) *
        (∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xVDef d j θ0 * (xVDef d j θ0 - 1))) +
        (↑(d - (m + 1)) : ℝ) * ↑(d - 1 - (m + 1)) / xVDef d (m + 1) θ0 ≤
      (max 0 (2 * xVDef d m θ0 - (D + 2)) / (xVDef d m θ0 * (xVDef d m θ0 + (D + 1))) +
          dmu_cap / (xVDef d m θ0 * (xVDef d m θ0 + (D + 1)))) * (b1 * b2 * (D + 1) / D) +
        b1 * b2 / xVDef d (m + 1) θ0 := by
    rw [hdm1_eq', hdm2_eq']
    have hdiff_x : b * xVDef d m θ0 - b1 * xVDef d (m + 1) θ0 - 1 = 2 * xVDef d m θ0 - (D + 2) := by
      rw [hx1_eq, mul_div_cancel₀ _ (ne_of_gt hb1_pos), hb2_eq]; ring
    have hmax_le : max 0 (max (b * xVDef d m θ0) (b * xVDef d m θW) - b1 * xVDef d (m + 1) θ0 - 1) ≤
        max 0 (2 * xVDef d m θ0 - (D + 2)) + dmu_cap := by
      have h1 : max (b * xVDef d m θ0) (b * xVDef d m θW) ≤ b * xVDef d m θ0 + dmu_cap := by
        rw [hμ0_eq] at hmax_μ ⊢; exact hmax_μ
      have h2 : max (b * xVDef d m θ0) (b * xVDef d m θW) - b1 * xVDef d (m + 1) θ0 - 1 ≤
          (2 * xVDef d m θ0 - (D + 2)) + dmu_cap := by
        have hs := sub_le_sub_right (sub_le_sub_right h1 (b1 * xVDef d (m + 1) θ0)) 1
        have hid : b * xVDef d m θ0 + dmu_cap - b1 * xVDef d (m + 1) θ0 - 1 =
            (b * xVDef d m θ0 - b1 * xVDef d (m + 1) θ0 - 1) + dmu_cap := by ring
        rw [hid, hdiff_x] at hs
        exact hs
      exact max_le (add_nonneg (le_max_left _ _) hdmu_nn)
        (le_trans h2 (add_le_add (le_max_right _ _) (le_refl dmu_cap)))
    have hmax_nn' : 0 ≤ max 0 (2 * xVDef d m θ0 - (D + 2)) + dmu_cap :=
      add_nonneg (le_max_left _ _) hdmu_nn
    have hmul := mul_le_mul hmax_le hB1_le hB1_nn hmax_nn'
    have hxD_pos : 0 < xVDef d m θ0 + (D + 1) :=
      add_pos (lt_trans zero_lt_one hx0_gt1) (add_pos hD_pos zero_lt_one)
    have hrew := alg_cancel_Mlin (max 0 (2 * xVDef d m θ0 - (D + 2))) dmu_cap b1 b2 D (xVDef d m θ0)
      (ne_of_gt hD_pos) (ne_of_gt (lt_trans zero_lt_one hx0_gt1)) (ne_of_gt hxD_pos)
    rw [hrew] at hmul
    exact add_le_add hmul (le_refl _)
  have hMc_eq :
      ((d - m - 3 : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) * xVDef d (m + 2) θ0 /
          (((d - 2 : ℕ) : ℝ) * (xVDef d (m + 1) θ0 + ((d - 1 : ℕ) : ℝ))) *
          (((d - (m + 1) : ℕ) : ℝ) * ((d - 1 - (m + 1) : ℕ) : ℝ) / xVDef d (m + 1) θ0) =
      ((d - m - 3 : ℕ) : ℝ) * (D + 1) * (((b2 - 1) * xVDef d m θ0 + 2 * (D + 1)) / b1) /
          (D * ((b2 * xVDef d m θ0 + (D + 1)) / b1 + (D + 1))) *
          (b1 * b2 / ((b2 * xVDef d m θ0 + (D + 1)) / b1)) := by
    rw [hD_val, hdm1_D, hdm1_eq', hdm2_eq', hx1_eq, hx2_eq]
  rw [hMc_eq]
  rw [hx1_eq] at hMlin_le ⊢
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_left (add_le_add hMlin_le (le_refl _)) hα_nn) (le_trans hP1_A hQ0_ge)
  · exact le_trans (mul_le_mul_of_nonneg_left (add_le_add hMlin_le (le_refl _)) hα_nn) (le_trans hP2_A (add_le_add (le_refl H0) hQ0_ge))
/-- Purely rational algebraic goal remaining for `H3` (zero `Fin`, zero `∑`, zero `∏`, zero `c`). -/
private def H3Alg : Prop :=
  ∀ d m r1 r0 e : ℕ, 8 ≤ d → 1 ≤ m → m + 3 ≤ d → d - m < r1 → 1 ≤ r0 → 1 ≤ e →
  r1 + e ≤ (d - 1) * (d - m) →
  let b : ℝ := ↑(d - m)
  let b1 : ℝ := ↑(d - m - 1)
  let b2 : ℝ := ↑(d - m - 2)
  let D : ℝ := ↑(d - 2)
  let y : ℝ := ((r1 : ℝ) - b) / (D * b)
  (5 + y) * (e : ℝ) ≤ 5 * (r0 : ℝ) →
  let A0 : ℝ := 5 * (r0 : ℝ) / (5 + y)
  let β0 : ℝ := 16 * y / (16 * y + 1)
  let H0 : ℝ := srHY y (r0 : ℝ) (e : ℝ)
  let μ0 : ℝ := (r1 : ℝ) + H0
  let x0 : ℝ := μ0 / b
  let x1 : ℝ := (b2 * x0 + (D + 1)) / b1
  let x2 : ℝ := ((b2 - 1) * x0 + 2 * (D + 1)) / b1
  let C1 : ℝ := b1 * b2
  let XB : ℝ := (D + 1) * b2 / (D * (x0 + (D + 1)))
  let U : ℝ := b * feR A0 (e : ℝ) + max 0 (D - b) * dRdA A0 (e : ℝ)
  let dmu : ℝ := min ((e : ℝ) - H0) (β0 * U)
  let Q0_lb : ℝ := H0 * b - ((r0 : ℝ) - H0) * dmu / (x0 - 1) - (r0 : ℝ) * (μ0 + dmu) * (dmu * XB / μ0)
  let Mlin_ub : ℝ := (max 0 (2 * x0 - (D + 2)) / (x0 * (x0 + (D + 1))) + dmu / (x0 * (x0 + (D + 1)))) * (C1 * (D + 1) / D) + C1 / x1
  let Mc_ub : ℝ := ↑(d - m - 3) * (D + 1) * x2 / (D * (x1 + (D + 1))) * (C1 / x1)
  let α : ℝ := alphaH3 d m r1 r0 e
  α * (Mlin_ub + (1 - 1 / x1) * Mc_ub) ≤ Q0_lb ∧ α * (Mlin_ub + Mc_ub) ≤ H0 + Q0_lb
private lemma H3_base_facts (d m r1 r0 e : ℕ) (hd : 8 ≤ d) (hm : 1 ≤ m) (hmd : m + 3 ≤ d)
    (hr1 : d - m < r1) (_hr0 : 1 ≤ r0) (_he : 1 ≤ e) (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hH3 : (5 + ((r1 : ℝ) - ↑(d - m)) / (↑(d - 2) * ↑(d - m))) * (e : ℝ) ≤ 5 * (r0 : ℝ)) :
    let b : ℝ := ↑(d - m)
    let b1 : ℝ := ↑(d - m - 1)
    let b2 : ℝ := ↑(d - m - 2)
    let D : ℝ := ↑(d - 2)
    let y : ℝ := ((r1 : ℝ) - b) / (D * b)
    let H0 : ℝ := srHDef d m r1 r0 e
    let θ0 : ℝ := thDef d m r1 r0 e
    H0 = srHY y (r0 : ℝ) (e : ℝ) ∧
    b * xVDef d m θ0 = (r1 : ℝ) + H0 ∧
    xVDef d m θ0 = ((r1 : ℝ) + H0) / b ∧
    xVDef d (m + 1) θ0 = (b2 * xVDef d m θ0 + (D + 1)) / b1 ∧
    xVDef d (m + 2) θ0 = ((b2 - 1) * xVDef d m θ0 + 2 * (D + 1)) / b1 ∧
    0 ≤ H0 ∧ H0 ≤ (r0 : ℝ) ∧
    1 < xVDef d m θ0 ∧ xVDef d m θ0 ≤ D + 1 ∧ θ0 ≤ 1 ∧
    (∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xVDef d j θ0 * (xVDef d j θ0 - 1))) ≤
      b1 * ((D + 1) * b2 / (D * (xVDef d m θ0 + (D + 1)))) / xVDef d m θ0 := by
  dsimp only
  set b : ℝ := ↑(d - m)
  set b1 : ℝ := ↑(d - m - 1)
  set b2 : ℝ := ↑(d - m - 2)
  set D : ℝ := ↑(d - 2)
  have hb_pos : 0 < b := Nat.cast_pos.mpr (by omega)
  have hb1_pos : 0 < b1 := Nat.cast_pos.mpr (by omega)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (by omega)
  have hb1_eq : b1 = b - 1 := by
    dsimp only [b1, b]; rw [Nat.cast_sub (by omega : 1 ≤ d - m)]; simp
  have hb2_eq : b2 = b - 2 := by
    dsimp only [b2, b]; rw [Nat.cast_sub (by omega : 2 ≤ d - m)]; simp
  have hdm1_D : ((d - 1 : ℕ) : ℝ) = D + 1 := by
    dsimp only [D]; have hn : d - 1 = d - 2 + 1 := by omega
    exact_mod_cast hn
  have hdm1_sub : (d : ℝ) - 1 = D + 1 := by
    rw [← hdm1_D, Nat.cast_sub (by omega : 1 ≤ d)]; simp
  have hm_b : (m : ℝ) + b = D + 2 := by
    dsimp only [b, D]; have hn : m + (d - m) = d - 2 + 2 := by omega
    exact_mod_cast hn
  set y : ℝ := ((r1 : ℝ) - b) / (D * b)
  have hy_pos : 0 < y := by
    dsimp only [y]
    have hlt : b < (r1 : ℝ) := by dsimp only [b]; exact_mod_cast hr1
    exact div_pos (by linarith) (mul_pos hD_pos hb_pos)
  set H0 : ℝ := srHDef d m r1 r0 e
  have hH0_eq : H0 = srHY y (r0 : ℝ) (e : ℝ) := by
    dsimp only [H0]
    rw [srHDef_eq_srHY (by omega) (by omega)]
    have hmax : max 0 (((r1 : ℝ) - b) / (D * b)) = y := max_eq_right (le_of_lt hy_pos)
    dsimp only [b, D] at hmax ⊢
    rw [hmax]
  set θ0 : ℝ := thDef d m r1 r0 e
  have hμ0_eq : b * xVDef d m θ0 = (r1 : ℝ) + H0 := by
    dsimp only [θ0, thDef, xVDef]
    rw [if_pos (by omega : m ≤ d - 2)]
    have hsub1 : (d : ℝ) - 1 - (m : ℝ) = ((d - 1 - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    have hne1 : ((d - 1 - m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hsub1, div_mul_cancel₀ _ hne1]
    have : (m : ℝ) + (((r1 : ℝ) + H0) / b - (m : ℝ)) = ((r1 : ℝ) + H0) / b := by ring
    rw [this, mul_div_cancel₀ _ (ne_of_gt hb_pos)]
  have hx0_eq : xVDef d m θ0 = ((r1 : ℝ) + H0) / b := by
    rw [eq_div_iff (ne_of_gt hb_pos)]; linarith [hμ0_eq]
  have hx1_eq : xVDef d (m + 1) θ0 = (b2 * xVDef d m θ0 + (D + 1)) / b1 := by
    have hθ0_alt : θ0 = (xVDef d m θ0 - (m : ℝ)) / b1 := by
      rw [hx0_eq]; dsimp only [θ0, thDef]
      rw [if_pos (by omega : m ≤ d - 2)]
      have : d - 1 - m = d - m - 1 := by omega
      rw [this]
    conv_lhs => unfold xVDef; rw [hθ0_alt, hdm1_sub]
    push_cast
    field_simp [ne_of_gt hb1_pos]
    have hm_eq : (m : ℝ) = D + 2 - b := by linarith [hm_b]
    rw [hb1_eq, hb2_eq, hm_eq]; ring
  have hx2_eq : xVDef d (m + 2) θ0 = ((b2 - 1) * xVDef d m θ0 + 2 * (D + 1)) / b1 := by
    have hθ0_alt : θ0 = (xVDef d m θ0 - (m : ℝ)) / b1 := by
      rw [hx0_eq]; dsimp only [θ0, thDef]
      rw [if_pos (by omega : m ≤ d - 2)]
      have : d - 1 - m = d - m - 1 := by omega
      rw [this]
    conv_lhs => unfold xVDef; rw [hθ0_alt, hdm1_sub]
    push_cast
    field_simp [ne_of_gt hb1_pos]
    have hm_eq : (m : ℝ) = D + 2 - b := by linarith [hm_b]
    rw [hb1_eq, hb2_eq, hm_eq]; ring
  have hH0_nn : 0 ≤ H0 := by
    rw [hH0_eq]; unfold srHY; dsimp only
    have hA0_pos : 0 < 5 * (r0 : ℝ) / (5 + y) := by positivity
    have hβ_nn : 0 ≤ 16 * y / (16 * y + 1) := by positivity
    have hβ_le1 : 16 * y / (16 * y + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hR_nn : 0 ≤ srR (5 * (r0 : ℝ) / (5 + y)) (e : ℝ) := by unfold srR; split_ifs <;> positivity
    have hmin_nn : 0 ≤ min (5 * (r0 : ℝ) / (5 + y)) (e : ℝ) := le_min (le_of_lt hA0_pos) (Nat.cast_nonneg _)
    nlinarith
  have hH0_le_e : H0 ≤ (e : ℝ) := by
    rw [hH0_eq]; unfold srHY; dsimp only
    have hA0_ge : (e : ℝ) ≤ 5 * (r0 : ℝ) / (5 + y) := by rw [le_div_iff₀ (by linarith)]; linarith
    rw [min_eq_right hA0_ge]
    have hβ_nn : 0 ≤ 16 * y / (16 * y + 1) := div_nonneg (by linarith) (by linarith)
    have hA0_nn : 0 ≤ 5 * (r0 : ℝ) / (5 + y) :=
      div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg r0)) (by linarith)
    have hR_le : srR (5 * (r0 : ℝ) / (5 + y)) (e : ℝ) ≤ (e : ℝ) :=
      le_trans (srR_le_min' hA0_nn (Nat.cast_nonneg e)) (min_le_right _ _)
    calc (1 - 16 * y / (16 * y + 1)) * (e : ℝ) + 16 * y / (16 * y + 1) * srR (5 * (r0 : ℝ) / (5 + y)) (e : ℝ)
        ≤ (1 - 16 * y / (16 * y + 1)) * (e : ℝ) + 16 * y / (16 * y + 1) * (e : ℝ) :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hR_le hβ_nn)
      _ = (e : ℝ) := by ring
  have hH0_le_r0 : H0 ≤ (r0 : ℝ) := by
    have : (5 : ℝ) * (e : ℝ) ≤ (5 + y) * (e : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) e]
    linarith
  have hx0_gt1 : 1 < xVDef d m θ0 := by
    rw [hx0_eq, one_lt_div hb_pos]
    have : b < (r1 : ℝ) := by dsimp only [b]; exact_mod_cast hr1
    linarith
  have hx0_le : xVDef d m θ0 ≤ D + 1 := by
    rw [hx0_eq, div_le_iff₀ hb_pos]
    have h1 : ((r1 + e : ℕ) : ℝ) ≤ (((d - 1) * (d - m) : ℕ) : ℝ) := Nat.cast_le.mpr hr1e
    push_cast at h1; rw [hdm1_D] at h1; dsimp only [b] at h1 ⊢; linarith
  have hθ0_le1 : θ0 ≤ 1 := by
    dsimp only [θ0, thDef]; rw [if_pos (by omega : m ≤ d - 2)]
    have h1 : d - 1 - m = d - m - 1 := by omega
    rw [h1, div_le_one hb1_pos]
    rw [← hx0_eq]; linarith [hb1_eq, hm_b]
  have hB1_le : (∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xVDef d j θ0 * (xVDef d j θ0 - 1))) ≤
      b1 * ((D + 1) * b2 / (D * (xVDef d m θ0 + (D + 1)))) / xVDef d m θ0 := by
    have hB := OMA.R_mo_264127_R1_H2_R1.gap2_BStar_le_XB (d := d) (m := m) (θ := θ0)
      (by omega) hm hmd hθ0_le1 hx0_gt1
    have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB (le_of_lt hb1_pos))
      (le_of_lt (lt_trans zero_lt_one hx0_gt1))
    have hL : b1 * (xVDef d m θ0 * (∑ j ∈ Finset.Ico (m + 1) (d - 1),
        ↑(d - 1 - j) / (xVDef d j θ0 * (xVDef d j θ0 - 1))) / b1) / xVDef d m θ0 =
        ∑ j ∈ Finset.Ico (m + 1) (d - 1), ↑(d - 1 - j) / (xVDef d j θ0 * (xVDef d j θ0 - 1)) := by
      field_simp [ne_of_gt hb1_pos, ne_of_gt (lt_trans zero_lt_one hx0_gt1)]
    have hR : b1 * (((d - 1 : ℕ) : ℝ) * b2 / (D * (xVDef d m θ0 + ((d - 1 : ℕ) : ℝ)))) / xVDef d m θ0 =
        b1 * ((D + 1) * b2 / (D * (xVDef d m θ0 + (D + 1)))) / xVDef d m θ0 := by
      rw [hdm1_D]
    rw [← hL, ← hR]
    exact hmul
  exact ⟨hH0_eq, hμ0_eq, hx0_eq, hx1_eq, hx2_eq, hH0_nn, hH0_le_r0, hx0_gt1, hx0_le, hθ0_le1, hB1_le⟩
/-- Complete complete reduction of `OMA.R_mo_264127_R1_H2_R1.H3` to `H3Alg`. -/
private theorem H3_of_alg (halg : H3Alg) : OMA.R_mo_264127_R1_H2_R1.H3 := by
  unfold OMA.R_mo_264127_R1_H2_R1.H3
  intro d m r1 r0 e hd hm hmd hr1 hr0 he hr1e
  dsimp only
  intro hH3
  refine ⟨alphaH3 d m r1 r0 e, le_max_left _ _, ?_, ?_⟩
  · intro a du w ha_sum hw_sum hvec
    exact dual_sum_H3 d m r1 r0 e hd hm hmd hr1 hr0 he hr1e hH3 a du w ha_sum hw_sum hvec
  · intro c ⟨hc1, hc2, hc3⟩
    set b : ℝ := ↑(d - m)
    set b1 : ℝ := ↑(d - m - 1)
    set b2 : ℝ := ↑(d - m - 2)
    set D : ℝ := ↑(d - 2)
    have hb_pos : 0 < b := Nat.cast_pos.mpr (by omega)
    have hb1_pos : 0 < b1 := Nat.cast_pos.mpr (by omega)
    have hb2_pos : 0 < b2 := Nat.cast_pos.mpr (by omega)
    have hD_pos : 0 < D := Nat.cast_pos.mpr (by omega)
    have hb2_eq : b2 = b - 2 := by
      dsimp only [b2, b]; rw [Nat.cast_sub (by omega : 2 ≤ d - m)]; simp
    have hdm1_D : ((d - 1 : ℕ) : ℝ) = D + 1 := by
      dsimp only [D]; have hn : d - 1 = d - 2 + 1 := by omega
      exact_mod_cast hn
    set y : ℝ := ((r1 : ℝ) - b) / (D * b)
    set H0 : ℝ := srHDef d m r1 r0 e
    set θ0 : ℝ := thDef d m r1 r0 e
    set θW : ℝ := thDef d m (r1 + c) (r0 + d - 2 - c) (e - c)
    set HW : ℝ := srHDef d m (r1 + c) (r0 + d - 2 - c) (e - c)
    obtain ⟨hH0_eq, hμ0_eq, hx0_eq, hx1_eq, hx2_eq, hH0_nn, hH0_le_r0, hx0_gt1, hx0_le, hθ0_le1, hB1_le⟩ :=
      H3_base_facts d m r1 r0 e hd hm hmd hr1 hr0 he hr1e hH3
    have hμW_eq : b * xVDef d m θW = ((r1 + c : ℕ) : ℝ) + HW := by
      dsimp only [θW, thDef, xVDef, HW]
      rw [if_pos (by omega : m ≤ d - 2)]
      have hsub1 : (d : ℝ) - 1 - (m : ℝ) = ((d - 1 - m : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      have hne1 : ((d - 1 - m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hsub1, div_mul_cancel₀ _ hne1]
      have : (m : ℝ) + ((((r1 + c : ℕ) : ℝ) + srHDef d m (r1 + c) (r0 + d - 2 - c) (e - c)) / b - (m : ℝ)) =
          (((r1 + c : ℕ) : ℝ) + srHDef d m (r1 + c) (r0 + d - 2 - c) (e - c)) / b := by ring
      rw [this, mul_div_cancel₀ _ (ne_of_gt hb_pos)]
    have hdmu_eq : b * xVDef d m θW - b * xVDef d m θ0 = (c : ℝ) + HW - H0 := by
      rw [hμW_eq, hμ0_eq]; push_cast; ring
    have hdmu_le := dmu_bound_H3 d m r1 r0 e c hd hm hmd hr1 hr0 he hr1e hc1 hc2 hc3 hH3
    dsimp only at hdmu_le
    have hdmu_bound : max 0 (b * xVDef d m θW - b * xVDef d m θ0) ≤
        min ((e : ℝ) - H0)
          (16 * y / (16 * y + 1) * (b * feR (5 * (r0 : ℝ) / (5 + y)) (e : ℝ) +
            max 0 (D - b) * dRdA (5 * (r0 : ℝ) / (5 + y)) (e : ℝ))) := by
      rw [hdmu_eq]; exact hdmu_le
    have hΔθ_eq : max 0 (θW - θ0) = max 0 (b * xVDef d m θW - b * xVDef d m θ0) / (b * b1) := by
      have hdiff : θW - θ0 = (b * xVDef d m θW - b * xVDef d m θ0) / (b * b1) := by
        have h1 : θ0 = (b * xVDef d m θ0 - (m : ℝ) * b) / (b * b1) := by
          rw [hμ0_eq]; dsimp only [θ0, thDef, H0]
          rw [if_pos (by omega : m ≤ d - 2)]
          have hsub : d - 1 - m = d - m - 1 := by omega
          rw [hsub]
          exact div_sub_div_eq ((r1 : ℝ) + srHDef d m r1 r0 e) (m : ℝ) b b1 (ne_of_gt hb_pos) (ne_of_gt hb1_pos)
        have h2 : θW = (b * xVDef d m θW - (m : ℝ) * b) / (b * b1) := by
          rw [hμW_eq]; dsimp only [θW, thDef, HW]
          rw [if_pos (by omega : m ≤ d - 2)]
          have hsub : d - 1 - m = d - m - 1 := by omega
          rw [hsub]
          exact div_sub_div_eq (((r1 + c : ℕ) : ℝ) + srHDef d m (r1 + c) (r0 + d - 2 - c) (e - c))
            (m : ℝ) b b1 (ne_of_gt hb_pos) (ne_of_gt hb1_pos)
        conv_lhs => rw [h2, h1]
        rw [← sub_div, sub_sub_sub_cancel_right]
      rw [hdiff]
      rcases le_total (b * xVDef d m θW - b * xVDef d m θ0) 0 with h | h
      · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg h (mul_nonneg (le_of_lt hb_pos) (le_of_lt hb1_pos))),
            max_eq_left h, zero_div]
      · rw [max_eq_right (div_nonneg h (mul_nonneg (le_of_lt hb_pos) (le_of_lt hb1_pos))), max_eq_right h]
    have hα_nn : 0 ≤ alphaH3 d m r1 r0 e := le_max_left _ _
    have hA := halg d m r1 r0 e hd hm hmd hr1 hr0 he hr1e hH3
    dsimp only at hA
    have hP1_A := hA.1
    have hP2_A := hA.2
    rw [← hH0_eq, ← hx0_eq] at hP1_A hP2_A
    exact H3_primal_combine d m r1 r0 hmd b b1 b2 D H0 θ0 θW
      (min ((e : ℝ) - H0)
        (16 * y / (16 * y + 1) * (b * feR (5 * (r0 : ℝ) / (5 + y)) (e : ℝ) +
          max 0 (D - b) * dRdA (5 * (r0 : ℝ) / (5 + y)) (e : ℝ))))
      (alphaH3 d m r1 r0 e)
      hb_pos hb1_pos hb2_pos hD_pos rfl rfl rfl hdm1_D hb2_eq hμ0_eq hx1_eq hx2_eq
      hH0_nn hH0_le_r0 hx0_gt1 hx0_le hθ0_le1 hB1_le hdmu_bound hΔθ_eq hα_nn hP1_A hP2_A
/-! ### Layer A: Fixed-point arithmetic primitives and rounding lemmas -/
private inductive BTree
  | e | a | b
  | w (l r : BTree) | s (l r : BTree) | y (l r : BTree) | q (l r : BTree)
private inductive ZRow4
  | mk (one omR zomR feR zfeR dA zdA : Nat)
private inductive ZRow6
  | mk (one omR zomR feR zfeR dA zdA p2z sqa sqb sqc : Nat)
private inductive ZTable
  | mk (omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar : Nat)
       (rows4 : List ZRow4) (rows6 : List ZRow6)
private def S : Nat := 65536
private def WMAX : Nat := 21846
private def INV7 : Nat := 9363
private def TCUT : Nat := 120149
private def letN (v : Nat) (k : Nat → Bool) : Bool :=
  match v with | 0 => k 0 | n + 1 => k (Nat.add n 1)
private def letNN (v : Nat) (k : Nat → Nat) : Nat :=
  match v with | 0 => k 0 | n + 1 => k (Nat.add n 1)
private def letB (v : Bool) (k : Bool → Bool) : Bool :=
  match v with | true => k true | false => k false
private def nmin (a b : Nat) : Nat := match Nat.ble a b with | true => a | false => b
private def nmax (a b : Nat) : Nat := match Nat.ble a b with | true => b | false => a
private def nlt (a b : Nat) : Bool := Nat.ble (Nat.add a 1) b
private def ngt (a b : Nat) : Bool := Nat.ble (Nat.add b 1) a
private def band (a b : Bool) : Bool := match a with | true => b | false => false
private def fmulLo (a b : Nat) : Nat := Nat.div (Nat.mul a b) S
private def fmulHi (a b : Nat) : Nat := Nat.div (Nat.add (Nat.mul a b) 65535) S
private def fdivLo (a b : Nat) : Nat := Nat.div (Nat.mul a S) b
private def fdivHi (a b : Nat) : Nat := Nat.div (Nat.sub (Nat.add (Nat.mul a S) b) 1) b
private noncomputable def toR (n : Nat) : ℝ := (n : ℝ) / (65536 : ℝ)
private lemma letN_eq (v : Nat) (k : Nat → Bool) : letN v k = k v := by
  cases v <;> rfl
private lemma letNN_eq (v : Nat) (k : Nat → Nat) : letNN v k = k v := by
  cases v <;> rfl
private lemma ble_false_iff (a b : Nat) : Nat.ble a b = false ↔ b < a := by
  rw [Bool.eq_false_iff]; simp [Nat.ble_eq]
private lemma nmin_eq (a b : Nat) : nmin a b = min a b := by
  unfold nmin; cases h : Nat.ble a b
  · exact (Nat.min_eq_right (Nat.le_of_lt ((ble_false_iff a b).mp h))).symm
  · exact (Nat.min_eq_left (Nat.ble_eq.mp h)).symm
private lemma nmax_eq (a b : Nat) : nmax a b = max a b := by
  unfold nmax; cases h : Nat.ble a b
  · exact (Nat.max_eq_left (Nat.le_of_lt ((ble_false_iff a b).mp h))).symm
  · exact (Nat.max_eq_right (Nat.ble_eq.mp h)).symm
private lemma nmin_le_left (a b : Nat) : nmin a b ≤ a := by rw [nmin_eq]; exact Nat.min_le_left a b
private lemma nmin_le_right (a b : Nat) : nmin a b ≤ b := by rw [nmin_eq]; exact Nat.min_le_right a b
private lemma le_nmax_left (a b : Nat) : a ≤ nmax a b := by rw [nmax_eq]; exact Nat.le_max_left a b
private lemma le_nmax_right (a b : Nat) : b ≤ nmax a b := by rw [nmax_eq]; exact Nat.le_max_right a b
private lemma nlt_iff (a b : Nat) : nlt a b = true ↔ a < b := by
  unfold nlt; rw [Nat.ble_eq]; change a + 1 ≤ b ↔ a < b; omega
private lemma ngt_iff (a b : Nat) : ngt a b = true ↔ b < a := by
  unfold ngt; rw [Nat.ble_eq]; change b + 1 ≤ a ↔ b < a; omega
private lemma band_eq_true (a b : Bool) : band a b = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> simp [band]
private lemma toR_zero : toR 0 = 0 := by simp [toR]
private lemma toR_S : toR S = 1 := by norm_num [toR, S]
private lemma toR_nonneg (n : Nat) : 0 ≤ toR n := by unfold toR; positivity
private lemma toR_pos {n : Nat} (h : 0 < n) : 0 < toR n := by
  unfold toR; exact div_pos (Nat.cast_pos.mpr h) (by norm_num)
private lemma toR_mono {a b : Nat} (h : a ≤ b) : toR a ≤ toR b := by
  unfold toR; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)
private lemma toR_add (a b : Nat) : toR (Nat.add a b) = toR a + toR b := by
  unfold toR; change ((a + b : ℕ) : ℝ) / 65536 = _; push_cast; ring
private lemma toR_mul_nat (k a : Nat) : toR (Nat.mul k a) = (k : ℝ) * toR a := by
  unfold toR; change ((k * a : ℕ) : ℝ) / 65536 = _; push_cast; ring
private lemma toR_sub_eq {a b : Nat} (h : b ≤ a) : toR (Nat.sub a b) = toR a - toR b := by
  unfold toR; change ((a - b : ℕ) : ℝ) / 65536 = _; rw [Nat.cast_sub h]; ring
private lemma toR_sub_ge (a b : Nat) : toR a - toR b ≤ toR (Nat.sub a b) := by
  rcases le_or_gt b a with h | h
  · rw [toR_sub_eq h]
  · have h0 : Nat.sub a b = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt h)
    rw [h0, toR_zero]
    have hlt : toR a ≤ toR b := toR_mono (Nat.le_of_lt h)
    linarith
private lemma toR_sub_eq_max (a b : Nat) : toR (Nat.sub a b) = max 0 (toR a - toR b) := by
  rcases le_or_gt b a with h | h
  · rw [toR_sub_eq h, max_eq_right (sub_nonneg.mpr (toR_mono h))]
  · have h0 : Nat.sub a b = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt h)
    rw [h0, toR_zero, max_eq_left (sub_nonpos.mpr (toR_mono (Nat.le_of_lt h)))]
private lemma toR_nmin (a b : Nat) : toR (nmin a b) = min (toR a) (toR b) := by
  rw [nmin_eq]
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (toR_mono h)]
  · rw [min_eq_right h, min_eq_right (toR_mono h)]
private lemma toR_nmax (a b : Nat) : toR (nmax a b) = max (toR a) (toR b) := by
  rw [nmax_eq]
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (toR_mono h)]
  · rw [max_eq_left h, max_eq_left (toR_mono h)]
private lemma nat_div_le_real (a b : Nat) (hb : 0 < b) : ((Nat.div a b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  have h : (a / b) * b ≤ a := Nat.div_mul_le_self a b
  exact_mod_cast h
private lemma real_le_nat_div_ceil (a b : Nat) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((Nat.div (Nat.sub (Nat.add a b) 1) b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have h : a ≤ ((a + b - 1) / b) * b := by
    have hdm := Nat.div_add_mod (a + b - 1) b
    have hmod : (a + b - 1) % b ≤ b - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hb)
    have hmul : b * ((a + b - 1) / b) = ((a + b - 1) / b) * b := Nat.mul_comm _ _
    omega
  exact_mod_cast h
private lemma toR_fmulLo_le (a b : Nat) : toR (fmulLo a b) ≤ toR a * toR b := by
  unfold toR fmulLo S
  have h := nat_div_le_real (a * b) 65536 (by norm_num)
  have h1 : ((Nat.div (Nat.mul a b) 65536 : ℕ) : ℝ) / 65536 ≤ ((a * b : ℕ) : ℝ) / 65536 / 65536 :=
    div_le_div_of_nonneg_right h (by norm_num)
  push_cast at h1
  linarith [show (a : ℝ) * (b : ℝ) / 65536 / 65536 = (a : ℝ) / 65536 * ((b : ℝ) / 65536) by ring]
private lemma toR_le_fmulHi (a b : Nat) : toR a * toR b ≤ toR (fmulHi a b) := by
  unfold toR fmulHi S
  have h := real_le_nat_div_ceil (a * b) 65536 (by norm_num)
  have heq : Nat.sub (Nat.add (a * b) 65536) 1 = Nat.add (Nat.mul a b) 65535 := by
    change a * b + 65536 - 1 = a * b + 65535; omega
  rw [heq] at h
  have h1 : ((a * b : ℕ) : ℝ) / 65536 / 65536 ≤ ((Nat.div (Nat.add (Nat.mul a b) 65535) 65536 : ℕ) : ℝ) / 65536 :=
    div_le_div_of_nonneg_right h (by norm_num)
  push_cast at h1
  linarith [show (a : ℝ) * (b : ℝ) / 65536 / 65536 = (a : ℝ) / 65536 * ((b : ℝ) / 65536) by ring]
private lemma toR_fdivLo_le (a b : Nat) : toR (fdivLo a b) ≤ toR a / toR b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · unfold toR fdivLo; change ((a * S / 0 : ℕ) : ℝ) / 65536 ≤ _; simp
  · unfold toR fdivLo S
    have h := nat_div_le_real (a * 65536) b hb
    have h1 : ((Nat.div (Nat.mul a 65536) b : ℕ) : ℝ) / 65536 ≤ ((a * 65536 : ℕ) : ℝ) / (b : ℝ) / 65536 :=
      div_le_div_of_nonneg_right h (by norm_num)
    have h2 : ((a * 65536 : ℕ) : ℝ) / (b : ℝ) / 65536 = (a : ℝ) / 65536 / ((b : ℝ) / 65536) := by
      push_cast; field_simp [show (b : ℝ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hb]
    linarith
private lemma toR_le_fdivHi (a b : Nat) (hb : 0 < b) : toR a / toR b ≤ toR (fdivHi a b) := by
  unfold toR fdivHi S
  have h := real_le_nat_div_ceil (a * 65536) b hb
  have h1 : ((a * 65536 : ℕ) : ℝ) / (b : ℝ) / 65536 ≤
      ((Nat.div (Nat.sub (Nat.add (Nat.mul a 65536) b) 1) b : ℕ) : ℝ) / 65536 :=
    div_le_div_of_nonneg_right h (by norm_num)
  have h2 : ((a * 65536 : ℕ) : ℝ) / (b : ℝ) / 65536 = (a : ℝ) / 65536 / ((b : ℝ) / 65536) := by
    push_cast; field_simp [show (b : ℝ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hb]
  linarith
private lemma fmulLo_sound {x y : ℝ} {a b : Nat} (hx : toR a ≤ x) (hy : toR b ≤ y) :
    toR (fmulLo a b) ≤ x * y :=
  le_trans (toR_fmulLo_le a b)
    (mul_le_mul hx hy (toR_nonneg b) (le_trans (toR_nonneg a) hx))
private lemma fmulHi_sound {x y : ℝ} {a b : Nat}
    (hx0 : 0 ≤ x) (hx : x ≤ toR a) (hy0 : 0 ≤ y) (hy : y ≤ toR b) :
    x * y ≤ toR (fmulHi a b) :=
  le_trans (mul_le_mul hx hy hy0 (le_trans hx0 hx)) (toR_le_fmulHi a b)
private lemma fdivLo_sound {x y : ℝ} {a b : Nat}
    (hx : toR a ≤ x) (hy0 : 0 < y) (hy : y ≤ toR b) :
    toR (fdivLo a b) ≤ x / y := by
  exact le_trans (toR_fdivLo_le a b)
    (le_trans (div_le_div_of_nonneg_left (toR_nonneg a) hy0 hy)
      (div_le_div_of_nonneg_right hx (le_of_lt hy0)))
private lemma fdivHi_sound {x y : ℝ} {a b : Nat}
    (hx0 : 0 ≤ x) (hx : x ≤ toR a) (hy : toR b ≤ y) (hb : 0 < b) :
    x / y ≤ toR (fdivHi a b) := by
  have hb0 : 0 < toR b := toR_pos hb
  exact le_trans
    (le_trans (div_le_div_of_nonneg_right hx (le_of_lt (lt_of_lt_of_le hb0 hy)))
      (div_le_div_of_nonneg_left (le_trans hx0 hx) hb0 hy))
    (toR_le_fdivHi a b hb)
private lemma toR_div_ceil_const {x : ℝ} {a c : Nat} (hc : 0 < c) (hx : x ≤ toR a) :
    x / (c : ℝ) ≤ toR (Nat.div (Nat.add a (Nat.sub c 1)) c) := by
  have h1 := real_le_nat_div_ceil a c hc
  have heq : Nat.sub (Nat.add a c) 1 = Nat.add a (Nat.sub c 1) := by
    change a + c - 1 = a + (c - 1); omega
  rw [heq] at h1
  unfold toR at hx ⊢
  have h2 : x / (c : ℝ) ≤ (a : ℝ) / 65536 / (c : ℝ) :=
    div_le_div_of_nonneg_right hx (Nat.cast_nonneg c)
  have h3 : (a : ℝ) / 65536 / (c : ℝ) = (a : ℝ) / (c : ℝ) / 65536 := by ring
  have h4 : (a : ℝ) / (c : ℝ) / 65536 ≤ ((Nat.div (Nat.add a (Nat.sub c 1)) c : ℕ) : ℝ) / 65536 :=
    div_le_div_of_nonneg_right h1 (by norm_num)
  linarith
/-! ### Layer B: Continuous algebraic and monotonicity lemmas -/
private noncomputable def omR_z (z : ℝ) : ℝ := (2 * z + 1) / (z + 1) ^ 3
private noncomputable def feR_z (z : ℝ) : ℝ := (6 * z ^ 2 + 4 * z + 1) / (z + 1) ^ 4
private noncomputable def dRdA_z (z : ℝ) : ℝ := (4 * z + 1) / (z + 1) ^ 4
private lemma omR_z_nonneg {z : ℝ} (hz : 1 ≤ z) : 0 ≤ omR_z z := by unfold omR_z; positivity
private lemma feR_z_nonneg {z : ℝ} (hz : 1 ≤ z) : 0 ≤ feR_z z := by unfold feR_z; positivity
private lemma dRdA_z_nonneg {z : ℝ} (hz : 1 ≤ z) : 0 ≤ dRdA_z z := by unfold dRdA_z; positivity
private lemma feR_eq_feR_z {z e : ℝ} (he : 0 < e) (hz : 1 ≤ z) : feR (z * e) e = feR_z z := by
  unfold feR feR_z
  have hene : e ≠ 0 := ne_of_gt he
  have hz1 : z + 1 ≠ 0 := by linarith
  have hze : z * e + e ≠ 0 := by nlinarith
  field_simp [hene, hz1, hze]
private lemma dRdA_eq_dRdA_z {z e : ℝ} (he : 0 < e) (hz : 1 ≤ z) : dRdA (z * e) e = dRdA_z z := by
  unfold dRdA dRdA_z
  have hene : e ≠ 0 := ne_of_gt he
  have hz1 : z + 1 ≠ 0 := by linarith
  have hze : z * e + e ≠ 0 := by nlinarith
  field_simp [hene, hz1, hze]
private lemma e_sub_srR_div_e {z e : ℝ} (he : 0 < e) (hz : 1 ≤ z) :
    (e - srR (z * e) e) / e = omR_z z := by
  unfold srR omR_z
  have hze : z * e + e ≠ 0 := by nlinarith
  rw [if_neg hze]
  have hene : e ≠ 0 := ne_of_gt he
  have hz1 : z + 1 ≠ 0 := by linarith
  field_simp [hene, hz1, hze]
  ring
private lemma srHY_div_e {y r0 e : ℝ} (hy : 0 < y) (he : 0 < e) (hH3 : (5 + y) * e ≤ 5 * r0) :
    let A0 := 5 * r0 / (5 + y)
    let z := A0 / e
    let β0 := 16 * y / (16 * y + 1)
    srHY y r0 e / e = 1 - β0 * omR_z z := by
  dsimp only
  set A0 := 5 * r0 / (5 + y)
  set z := A0 / e
  set β0 := 16 * y / (16 * y + 1)
  have hA0_ge : e ≤ A0 := by
    dsimp only [A0]; rw [le_div_iff₀ (by linarith)]; linarith
  have hz : 1 ≤ z := by dsimp only [z]; rw [one_le_div he]; exact hA0_ge
  have hA0_eq : A0 = z * e := by dsimp only [z]; rw [div_mul_cancel₀ _ (ne_of_gt he)]
  unfold srHY
  dsimp only
  change ((1 - β0) * min A0 e + β0 * srR A0 e) / e = 1 - β0 * omR_z z
  rw [min_eq_right hA0_ge, hA0_eq]
  have hsub := e_sub_srR_div_e he hz
  have hene : e ≠ 0 := ne_of_gt he
  have hsr : srR (z * e) e / e = 1 - omR_z z := by
    have : (e - srR (z * e) e) / e = 1 - srR (z * e) e / e := by field_simp [hene]
    linarith
  have hrew : ((1 - β0) * e + β0 * srR (z * e) e) / e = (1 - β0) + β0 * (srR (z * e) e / e) := by
    field_simp [hene]
  rw [hrew, hsr]; ring
private lemma feR_add_dRdA_eq (z : ℝ) (hz : 1 ≤ z) :
    feR_z z + dRdA_z z = (6 * z + 2) / (z + 1) ^ 3 := by
  unfold feR_z dRdA_z
  have hz1 : z + 1 ≠ 0 := by linarith
  field_simp [hz1]; ring
private lemma feR_add_dRdA_sub_two_omR (z : ℝ) (hz : 1 ≤ z) :
    feR_z z + dRdA_z z - 2 * omR_z z = 2 * z / (z + 1) ^ 3 := by
  rw [feR_add_dRdA_eq z hz]; unfold omR_z
  have hz1 : z + 1 ≠ 0 := by linarith
  field_simp [hz1]; ring
private lemma omR_z_le_3_8 {z : ℝ} (hz : 1 ≤ z) : omR_z z ≤ 3 / 8 := by
  unfold omR_z
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  set u := z - 1
  have hu : 0 ≤ u := by linarith
  have hze : z = 1 + u := by linarith
  rw [hze]
  have hid : 3 * (1 + u + 1) ^ 3 - (2 * (1 + u) + 1) * 8 = 20 * u + 18 * u ^ 2 + 3 * u ^ 3 := by ring
  nlinarith [sq_nonneg u, pow_nonneg hu 3]
private lemma omR_z_anti {z1 z2 : ℝ} (hz1 : 1 ≤ z1) (h : z1 ≤ z2) : omR_z z2 ≤ omR_z z1 := by
  unfold omR_z
  have hp1 : 0 < (z1 + 1) ^ 3 := pow_pos (by linarith) 3
  have hp2 : 0 < (z2 + 1) ^ 3 := pow_pos (by linarith) 3
  rw [div_le_div_iff₀ hp2 hp1]
  set d := z2 - z1
  have hd : 0 ≤ d := by linarith
  have hz2 : z2 = z1 + d := by linarith
  rw [hz2]
  have hid : (2 * z1 + 1) * (z1 + d + 1) ^ 3 - (2 * (z1 + d) + 1) * (z1 + 1) ^ 3 =
      d * ((4 * z1 + 1) * (z1 + 1) ^ 2 + (2 * z1 + 1) * (3 * (z1 + 1) * d + d ^ 2)) := by ring
  have hnn : 0 ≤ d * ((4 * z1 + 1) * (z1 + 1) ^ 2 + (2 * z1 + 1) * (3 * (z1 + 1) * d + d ^ 2)) := by positivity
  linarith
private lemma feR_z_anti {z1 z2 : ℝ} (hz1 : 1 ≤ z1) (h : z1 ≤ z2) : feR_z z2 ≤ feR_z z1 := by
  unfold feR_z
  have hp1 : 0 < (z1 + 1) ^ 4 := pow_pos (by linarith) 4
  have hp2 : 0 < (z2 + 1) ^ 4 := pow_pos (by linarith) 4
  rw [div_le_div_iff₀ hp2 hp1]
  set d := z2 - z1
  have hd : 0 ≤ d := by linarith
  have hz2 : z2 = z1 + d := by linarith
  rw [hz2]
  have hid : (6 * z1 ^ 2 + 4 * z1 + 1) * (z1 + d + 1) ^ 4 -
      (6 * (z1 + d) ^ 2 + 4 * (z1 + d) + 1) * (z1 + 1) ^ 4 =
      d * (12 * z1 ^ 5 + 36 * z1 ^ 4 + 36 * z1 ^ 3 + 12 * z1 ^ 2 +
        d * (30 * z1 ^ 4 + 72 * z1 ^ 3 + 54 * z1 ^ 2 + 12 * z1) +
        d ^ 2 * (24 * z1 ^ 3 + 40 * z1 ^ 2 + 20 * z1 + 4) +
        d ^ 3 * (6 * z1 ^ 2 + 4 * z1 + 1)) := by ring
  have hnn : 0 ≤ d * (12 * z1 ^ 5 + 36 * z1 ^ 4 + 36 * z1 ^ 3 + 12 * z1 ^ 2 +
        d * (30 * z1 ^ 4 + 72 * z1 ^ 3 + 54 * z1 ^ 2 + 12 * z1) +
        d ^ 2 * (24 * z1 ^ 3 + 40 * z1 ^ 2 + 20 * z1 + 4) +
        d ^ 3 * (6 * z1 ^ 2 + 4 * z1 + 1)) := by positivity
  linarith
private lemma dRdA_z_anti {z1 z2 : ℝ} (hz1 : 1 ≤ z1) (h : z1 ≤ z2) : dRdA_z z2 ≤ dRdA_z z1 := by
  unfold dRdA_z
  have hp1 : 0 < (z1 + 1) ^ 4 := pow_pos (by linarith) 4
  have hp2 : 0 < (z2 + 1) ^ 4 := pow_pos (by linarith) 4
  rw [div_le_div_iff₀ hp2 hp1]
  set d := z2 - z1
  have hd : 0 ≤ d := by linarith
  have hz2 : z2 = z1 + d := by linarith
  rw [hz2]
  have hid : (4 * z1 + 1) * (z1 + d + 1) ^ 4 - (4 * (z1 + d) + 1) * (z1 + 1) ^ 4 =
      d * (12 * z1 * (z1 + 1) ^ 3 + (4 * z1 + 1) * (6 * (z1 + 1) ^ 2 * d + 4 * (z1 + 1) * d ^ 2 + d ^ 3)) := by ring
  have hnn : 0 ≤ d * (12 * z1 * (z1 + 1) ^ 3 + (4 * z1 + 1) * (6 * (z1 + 1) ^ 2 * d + 4 * (z1 + 1) * d ^ 2 + d ^ 3)) := by positivity
  linarith
private lemma zdRdA_z_anti {z1 z2 : ℝ} (hz1 : 1 ≤ z1) (h : z1 ≤ z2) :
    z2 * dRdA_z z2 ≤ z1 * dRdA_z z1 := by
  unfold dRdA_z
  have hp1 : 0 < (z1 + 1) ^ 4 := pow_pos (by linarith) 4
  have hp2 : 0 < (z2 + 1) ^ 4 := pow_pos (by linarith) 4
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hp2 hp1]
  set r := z1 - 1
  set d := z2 - z1
  have hr : 0 ≤ r := by linarith
  have hd : 0 ≤ d := by linarith
  have hz1e : z1 = 1 + r := by linarith
  have hz2e : z2 = 1 + r + d := by linarith
  rw [hz1e, hz2e]
  have hid : (1 + r) * (4 * (1 + r) + 1) * (1 + r + d + 1) ^ 4 -
      (1 + r + d) * (4 * (1 + r + d) + 1) * (1 + r + 1) ^ 4 =
      d * (16 + 112 * r + 208 * r ^ 2 + 164 * r ^ 3 + 59 * r ^ 4 + 8 * r ^ 5 +
        d * (56 + 208 * r + 246 * r ^ 2 + 118 * r ^ 3 + 20 * r ^ 4) +
        d ^ 2 * (40 + 92 * r + 68 * r ^ 2 + 16 * r ^ 3) +
        d ^ 3 * (5 + 9 * r + 4 * r ^ 2)) := by ring
  have hnn : 0 ≤ d * (16 + 112 * r + 208 * r ^ 2 + 164 * r ^ 3 + 59 * r ^ 4 + 8 * r ^ 5 +
        d * (56 + 208 * r + 246 * r ^ 2 + 118 * r ^ 3 + 20 * r ^ 4) +
        d ^ 2 * (40 + 92 * r + 68 * r ^ 2 + 16 * r ^ 3) +
        d ^ 3 * (5 + 9 * r + 4 * r ^ 2)) := by positivity
  linarith
private lemma feR_z_ge_dRdA_z {z : ℝ} (hz : 1 ≤ z) : dRdA_z z ≤ feR_z z := by
  unfold dRdA_z feR_z
  have hp : 0 < (z + 1) ^ 4 := pow_pos (by linarith) 4
  rw [div_le_div_iff₀ hp hp]
  have hid : (6 * z ^ 2 + 4 * z + 1) * (z + 1) ^ 4 - (4 * z + 1) * (z + 1) ^ 4 =
      6 * z ^ 2 * (z + 1) ^ 4 := by ring
  have hnn : 0 ≤ 6 * z ^ 2 * (z + 1) ^ 4 := by positivity
  linarith
private lemma xb_mono_bD {lam lam_hi z : ℝ} (hlam : lam ≤ lam_hi) (hz : 1 ≤ z) :
    lam * (z * feR_z z) + max 0 (1 - lam) * (z * dRdA_z z) ≤
      lam_hi * (z * feR_z z) + max 0 (1 - lam_hi) * (z * dRdA_z z) := by
  have hfg : z * dRdA_z z ≤ z * feR_z z :=
    mul_le_mul_of_nonneg_left (feR_z_ge_dRdA_z hz) (by linarith)
  have hf_nn : 0 ≤ z * feR_z z := mul_nonneg (by linarith) (feR_z_nonneg hz)
  rcases le_total lam 1 with h1 | h1
  · rw [max_eq_right (sub_nonneg.mpr h1)]
    rcases le_total lam_hi 1 with h2 | h2
    · rw [max_eq_right (sub_nonneg.mpr h2)]
      nlinarith
    · rw [max_eq_left (sub_nonpos.mpr h2), zero_mul, add_zero]
      nlinarith
  · rw [max_eq_left (sub_nonpos.mpr h1), max_eq_left (sub_nonpos.mpr (le_trans h1 hlam)), zero_mul, add_zero, add_zero]
    exact mul_le_mul_of_nonneg_right hlam hf_nn
private lemma mlin_ex_mono {X1 X2 uL u : ℝ} (huL : 0 ≤ uL) (hu : uL ≤ u)
    (hX1 : 0 < X1) (hX : X1 ≤ X2) (hX2 : X2 ≤ 1 + uL) :
    max 0 (2 * X1 - (1 + 2 * u)) / (X1 * (X1 + 1 + u)) ≤
      max 0 (2 * X2 - (1 + 2 * uL)) / (X2 * (X2 + 1 + uL)) := by
  have hX2_pos : 0 < X2 := lt_of_lt_of_le hX1 hX
  have hu_nn : 0 ≤ u := le_trans huL hu
  have hden1 : 0 < X1 * (X1 + 1 + u) := mul_pos hX1 (by linarith)
  have hden1L : 0 < X1 * (X1 + 1 + uL) := mul_pos hX1 (by linarith)
  have hden2L : 0 < X2 * (X2 + 1 + uL) := mul_pos hX2_pos (by linarith)
  have hstep1 : max 0 (2 * X1 - (1 + 2 * u)) / (X1 * (X1 + 1 + u)) ≤
      max 0 (2 * X1 - (1 + 2 * uL)) / (X1 * (X1 + 1 + uL)) := by
    have hnum : max 0 (2 * X1 - (1 + 2 * u)) ≤ max 0 (2 * X1 - (1 + 2 * uL)) :=
      max_le_max (le_refl 0) (by linarith)
    have hden : X1 * (X1 + 1 + uL) ≤ X1 * (X1 + 1 + u) := by nlinarith
    exact le_trans (div_le_div_of_nonneg_right hnum (le_of_lt hden1))
      (div_le_div_of_nonneg_left (le_max_left _ _) hden1L hden)
  refine le_trans hstep1 ?_
  rcases le_total (2 * X1 - (1 + 2 * uL)) 0 with hle | hge
  · rw [max_eq_left hle, zero_div]
    exact div_nonneg (le_max_left _ _) (le_of_lt hden2L)
  · rw [max_eq_right hge, max_eq_right (by linarith : 0 ≤ 2 * X2 - (1 + 2 * uL))]
    rw [div_le_div_iff₀ hden1L hden2L]
    have hid : (2 * X2 - (1 + 2 * uL)) * (X1 * (X1 + 1 + uL)) -
        (2 * X1 - (1 + 2 * uL)) * (X2 * (X2 + 1 + uL)) =
        (X2 - X1) * ((1 + 2 * uL) * (X1 + X2 + 1 + uL) - 2 * X1 * X2) := by ring
    have h1 : X1 * X2 ≤ (1 + uL) * X2 := mul_le_mul_of_nonneg_right (le_trans hX hX2) (le_of_lt hX2_pos)
    have h2 : X1 * X2 ≤ (1 + uL) * X1 := by
      rw [mul_comm (1 + uL) X1]; exact mul_le_mul_of_nonneg_left hX2 (le_of_lt hX1)
    have hpos : 0 ≤ (1 + 2 * uL) * (X1 + X2 + 1 + uL) - 2 * X1 * X2 := by nlinarith
    have hprod : 0 ≤ (X2 - X1) * ((1 + 2 * uL) * (X1 + X2 + 1 + uL) - 2 * X1 * X2) :=
      mul_nonneg (sub_nonneg.mpr hX) hpos
    linarith
private lemma rat_inc_y {y yR c uR d : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ yR)
    (hc : 0 ≤ c) (hd : 0 < d) (hcd : c * uR ≤ d) :
    (y + uR) / (c * y + d) ≤ (yR + uR) / (c * yR + d) := by
  have hd1 : 0 < c * y + d := by nlinarith
  have hd2 : 0 < c * yR + d := by nlinarith
  rw [div_le_div_iff₀ hd1 hd2]
  have hid : (yR + uR) * (c * y + d) - (y + uR) * (c * yR + d) = (yR - y) * (d - c * uR) := by ring
  nlinarith
private lemma f1_term3_anti {D a b : ℝ} (hD : 0 < D) (ha : 2 ≤ a) (hab : a ≤ b) :
    (b - 1) / (b ^ 2 * (b + (D + 1))) ≤ (a - 1) / (a ^ 2 * (a + (D + 1))) := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hda : 0 < a ^ 2 * (a + (D + 1)) := mul_pos (sq_pos_of_pos ha_pos) (by linarith)
  have hdb : 0 < b ^ 2 * (b + (D + 1)) := mul_pos (sq_pos_of_pos hb_pos) (by linarith)
  rw [div_le_div_iff₀ hdb hda]
  have hr : 0 ≤ a - 2 := by linarith
  have hδ : 0 ≤ b - a := by linarith
  have hD1 : 0 ≤ D + 1 := by linarith
  have ha1 : 0 ≤ a - 1 := by linarith
  have hid2 : (a - 1) * b ^ 2 * (b + (D + 1)) - (b - 1) * a ^ 2 * (a + (D + 1)) =
      (b - a) * ((D + 1) * (2 * (a - 2) + (a - 2) ^ 2 + (a - 1) * (b - a)) +
        a ^ 2 * (1 + 2 * (a - 2)) + 3 * (a - 1) * a * (b - a) + (a - 1) * (b - a) ^ 2) := by ring
  have hnn : 0 ≤ (b - a) * ((D + 1) * (2 * (a - 2) + (a - 2) ^ 2 + (a - 1) * (b - a)) +
        a ^ 2 * (1 + 2 * (a - 2)) + 3 * (a - 1) * a * (b - a) + (a - 1) * (b - a) ^ 2) := by positivity
  linarith
private lemma f1_antitone {b D xa xb : ℝ} (hb : 3 ≤ b) (hbD : b ≤ D + 1)
    (hxa : 1 < xa) (hxb : xa ≤ xb) :
    let b1 := b - 1
    let b2 := b - 2
    let b3 := b - 3
    let x1a := (b2 * xa + (D + 1)) / b1
    let x2a := ((b2 - 1) * xa + 2 * (D + 1)) / b1
    let x1b := (b2 * xb + (D + 1)) / b1
    let x2b := ((b2 - 1) * xb + 2 * (D + 1)) / b1
    1 / x1b + (1 - 1 / x1b) * (b3 * (D + 1) * x2b / (D * (x1b + (D + 1))) * (1 / x1b)) ≤
      1 / x1a + (1 - 1 / x1a) * (b3 * (D + 1) * x2a / (D * (x1a + (D + 1))) * (1 / x1a)) := by
  dsimp only
  set b1 := b - 1
  set b2 := b - 2
  set b3 := b - 3
  set x1a := (b2 * xa + (D + 1)) / b1
  set x2a := ((b2 - 1) * xa + 2 * (D + 1)) / b1
  set x1b := (b2 * xb + (D + 1)) / b1
  set x2b := ((b2 - 1) * xb + 2 * (D + 1)) / b1
  have hb1_pos : 0 < b1 := by linarith
  have hb2_pos : 0 < b2 := by linarith
  have hb3_nn : 0 ≤ b3 := by linarith
  have hD_pos : 0 < D := by linarith
  have hM_pos : 0 < D + 1 := by linarith
  have hx1a_ge2 : 2 ≤ x1a := by
    dsimp only [x1a]; rw [le_div_iff₀ hb1_pos]; nlinarith
  have hx1_le : x1a ≤ x1b := by
    dsimp only [x1a, x1b]; exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hb1_pos)
  have hx1a_pos : 0 < x1a := by linarith
  have hx1b_pos : 0 < x1b := by linarith
  set C1 := b3 * (b2 - 1) * (D + 1) / (D * b2)
  set C2 := b3 * (b2 + 1) * (D + 1) ^ 2 / (D * b1 * b2)
  have hdecomp : ∀ x : ℝ, 2 ≤ x →
      let x0 := (b1 * x - (D + 1)) / b2
      let x2 := ((b2 - 1) * x0 + 2 * (D + 1)) / b1
      1 / x + (1 - 1 / x) * (b3 * (D + 1) * x2 / (D * (x + (D + 1))) * (1 / x)) =
        (1 + C1) / (x + (D + 1)) + (D + 1 - C1) / (x * (x + (D + 1))) +
          C2 * ((x - 1) / (x ^ 2 * (x + (D + 1)))) := by
    intro x hx
    dsimp only [C1, C2]
    have hx0 : x ≠ 0 := by linarith
    have hxM : x + (D + 1) ≠ 0 := by linarith
    have hDne : D ≠ 0 := ne_of_gt hD_pos
    have hb1ne : b1 ≠ 0 := ne_of_gt hb1_pos
    have hb2ne : b2 ≠ 0 := ne_of_gt hb2_pos
    field_simp [hx0, hxM, hDne, hb1ne, hb2ne]
    have h1 : b1 = b - 1 := rfl
    have h2 : b2 = b - 2 := rfl
    have h3 : b3 = b - 3 := rfl
    rw [h1, h2, h3]; ring
  have hx0a_eq : (b1 * x1a - (D + 1)) / b2 = xa := by
    have hb1ne : b1 ≠ 0 := ne_of_gt hb1_pos
    have hb2ne : b2 ≠ 0 := ne_of_gt hb2_pos
    have hx1a_def : b1 * x1a = b2 * xa + (D + 1) := mul_div_cancel₀ _ hb1ne
    rw [hx1a_def]; field_simp [hb2ne]; ring
  have hx0b_eq : (b1 * x1b - (D + 1)) / b2 = xb := by
    have hb1ne : b1 ≠ 0 := ne_of_gt hb1_pos
    have hb2ne : b2 ≠ 0 := ne_of_gt hb2_pos
    have hx1b_def : b1 * x1b = b2 * xb + (D + 1) := mul_div_cancel₀ _ hb1ne
    rw [hx1b_def]; field_simp [hb2ne]; ring
  have hA := hdecomp x1a hx1a_ge2; dsimp only at hA; rw [hx0a_eq] at hA
  have hB := hdecomp x1b (le_trans hx1a_ge2 hx1_le); dsimp only at hB; rw [hx0b_eq] at hB
  rw [hA, hB]
  have hC1_nn : 0 ≤ C1 := by
    dsimp only [C1]; have : 0 ≤ b2 - 1 := by linarith
    positivity
  have hC1_le : C1 ≤ D + 1 := by
    dsimp only [C1]; rw [div_le_iff₀ (mul_pos hD_pos hb2_pos)]
    have h1 : b3 ≤ D := by linarith
    have h2 : b2 - 1 ≤ b2 := by linarith
    have h3 : b3 * (b2 - 1) ≤ D * b2 := by nlinarith
    nlinarith
  have hC2_nn : 0 ≤ C2 := by dsimp only [C2]; positivity
  have ht1 : (1 + C1) / (x1b + (D + 1)) ≤ (1 + C1) / (x1a + (D + 1)) :=
    div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have ht2 : (D + 1 - C1) / (x1b * (x1b + (D + 1))) ≤ (D + 1 - C1) / (x1a * (x1a + (D + 1))) :=
    div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
  have ht3 : (x1b - 1) / (x1b ^ 2 * (x1b + (D + 1))) ≤ (x1a - 1) / (x1a ^ 2 * (x1a + (D + 1))) :=
    f1_term3_anti hD_pos hx1a_ge2 hx1_le
  have ht3' : C2 * ((x1b - 1) / (x1b ^ 2 * (x1b + (D + 1)))) ≤
      C2 * ((x1a - 1) / (x1a ^ 2 * (x1a + (D + 1)))) :=
    mul_le_mul_of_nonneg_left ht3 hC2_nn
  linarith
private lemma f2_antitone {b D xa xb : ℝ} (hb : 3 ≤ b) (hbD : b ≤ D + 1)
    (hxa : 1 < xa) (hxb : xa ≤ xb) :
    let b1 := b - 1
    let b2 := b - 2
    let b3 := b - 3
    let x1a := (b2 * xa + (D + 1)) / b1
    let x2a := ((b2 - 1) * xa + 2 * (D + 1)) / b1
    let x1b := (b2 * xb + (D + 1)) / b1
    let x2b := ((b2 - 1) * xb + 2 * (D + 1)) / b1
    1 / x1b + b3 * (D + 1) * x2b / (D * (x1b + (D + 1))) * (1 / x1b) ≤
      1 / x1a + b3 * (D + 1) * x2a / (D * (x1a + (D + 1))) * (1 / x1a) := by
  dsimp only
  set b1 := b - 1
  set b2 := b - 2
  set b3 := b - 3
  set x1a := (b2 * xa + (D + 1)) / b1
  set x2a := ((b2 - 1) * xa + 2 * (D + 1)) / b1
  set x1b := (b2 * xb + (D + 1)) / b1
  set x2b := ((b2 - 1) * xb + 2 * (D + 1)) / b1
  have hb1_pos : 0 < b1 := by linarith
  have hb2_pos : 0 < b2 := by linarith
  have hb3_nn : 0 ≤ b3 := by linarith
  have hD_pos : 0 < D := by linarith
  have hx1a_pos : 0 < x1a := by dsimp only [x1a]; positivity
  have hx1_le : x1a ≤ x1b := by
    dsimp only [x1a, x1b]; exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hb1_pos)
  have hx1b_pos : 0 < x1b := lt_of_lt_of_le hx1a_pos hx1_le
  have h1 : 1 / x1b ≤ 1 / x1a := div_le_div_of_nonneg_left zero_le_one hx1a_pos hx1_le
  have hx2_ratio : x2b / x1b ≤ x2a / x1a := by
    rw [div_le_div_iff₀ hx1b_pos hx1a_pos]
    dsimp only [x1a, x2a, x1b, x2b]
    rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff_of_pos_right (by positivity)]
    have hid : ((b2 - 1) * xa + 2 * (D + 1)) * (b2 * xb + (D + 1)) -
        ((b2 - 1) * xb + 2 * (D + 1)) * (b2 * xa + (D + 1)) =
        (xb - xa) * (b2 + 1) * (D + 1) := by ring
    have hnn : 0 ≤ (xb - xa) * (b2 + 1) * (D + 1) := by
      have : 0 ≤ xb - xa := by linarith
      positivity
    linarith
  have hden : 1 / (x1b + (D + 1)) ≤ 1 / (x1a + (D + 1)) :=
    div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
  have hx2b_nn : 0 ≤ x2b / x1b := by
    dsimp only [x2b]
    have : 0 ≤ b2 - 1 := by linarith
    have : 0 ≤ xb := by linarith
    have : 0 ≤ D + 1 := by linarith
    positivity
  have hrew : ∀ x1 x2 : ℝ, b3 * (D + 1) * x2 / (D * (x1 + (D + 1))) * (1 / x1) =
      (b3 * (D + 1) / D) * ((x2 / x1) * (1 / (x1 + (D + 1)))) := fun x1 x2 => by
    rw [div_eq_mul_inv, mul_inv]; ring
  rw [hrew x1b x2b, hrew x1a x2a]
  have hprod : (x2b / x1b) * (1 / (x1b + (D + 1))) ≤ (x2a / x1a) * (1 / (x1a + (D + 1))) :=
    mul_le_mul hx2_ratio hden (by positivity) (le_trans hx2b_nn hx2_ratio)
  have h2 := mul_le_mul_of_nonneg_left hprod (show 0 ≤ b3 * (D + 1) / D by positivity)
  linarith
private lemma saving_ge_cw {cw abar dm1 e : ℝ} (hdm1 : 0 < dm1) (he : 0 ≤ e) :
    let lam := min cw (4 * abar / dm1)
    (cw * abar - cw ^ 2 * dm1 / 8) * e ≤ (lam * abar - lam ^ 2 * dm1 / 8) * e := by
  dsimp only
  refine mul_le_mul_of_nonneg_right ?_ he
  rcases le_total cw (4 * abar / dm1) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have hne : dm1 ≠ 0 := ne_of_gt hdm1
    have hid : (4 * abar / dm1 * abar - (4 * abar / dm1) ^ 2 * dm1 / 8) -
        (cw * abar - cw ^ 2 * dm1 / 8) =
        dm1 / 8 * (cw - 4 * abar / dm1) ^ 2 := by field_simp [hne]; ring
    have hnn : 0 ≤ dm1 / 8 * (cw - 4 * abar / dm1) ^ 2 := by positivity
    linarith
private lemma concave_quad_beta {A B C βL β βR : ℝ} (hC : 0 ≤ C)
    (hL : βL ≤ β) (hR : β ≤ βR)
    (h1 : 0 ≤ A - B * βL - C * βL ^ 2) (h2 : 0 ≤ A - B * βR - C * βR ^ 2) :
    0 ≤ A - B * β - C * β ^ 2 := by
  rcases eq_or_lt_of_le (le_trans hL hR) with heq | hlt
  · have hβ : β = βL := le_antisymm (heq ▸ hR) hL
    rw [hβ]; exact h1
  · have hd : 0 < βR - βL := sub_pos.mpr hlt
    have hne : βR - βL ≠ 0 := ne_of_gt hd
    have hid : A - B * β - C * β ^ 2 =
        ((βR - β) * (A - B * βL - C * βL ^ 2) + (β - βL) * (A - B * βR - C * βR ^ 2)) / (βR - βL) +
          C * (βR - β) * (β - βL) := by field_simp [hne]; ring
    rw [hid]
    have h1' : 0 ≤ βR - β := by linarith
    have h2' : 0 ≤ β - βL := by linarith
    positivity
/-! ### Layer C: Polynomial checks (`checkL1`, `checkL2`) and `ZTableValid` -/
private def checkL1Loop (isE : Bool) (sh betaL betaR bL2 bR2 shL shR BL BR BbBa BrD qz qc qfz qfc qdz qdc : Nat) :
    List ZRow6 → Bool
  | [] => true
  | (.mk one omR zomR feR zfeR dA zdA p2z sqa sqb sqc) :: rest =>
    letN (match isE with | true => Nat.mul qz zomR | false => Nat.add (Nat.mul qfz zfeR) (Nat.mul qdz zdA)) fun subP =>
    letN (match isE with | true => Nat.mul qc omR | false => Nat.add (Nat.mul qfc feR) (Nat.mul qdc dA)) fun addP =>
    letN (Nat.add (Nat.mul sh one) addP) fun rhs =>
    letN (Nat.mul BbBa one) fun bBaOne =>
    letN (Nat.sub (Nat.add (Nat.mul S sqa) (Nat.mul bL2 sqc)) (Nat.mul betaL sqb)) fun cwL =>
    letN (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul shL omR) subP) (Nat.mul BL p2z)) (fmulHi BrD cwL)) bBaOne) fun lhsL =>
    match Nat.ble lhsL rhs with
    | false => false
    | true =>
      letN (Nat.sub (Nat.add (Nat.mul S sqa) (Nat.mul bR2 sqc)) (Nat.mul betaR sqb)) fun cwR =>
      letN (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul shR omR) subP) (Nat.mul BR p2z)) (fmulHi BrD cwR)) bBaOne) fun lhsR =>
      match Nat.ble lhsR rhs with
      | false => false
      | true => checkL1Loop isE sh betaL betaR bL2 bR2 shL shR BL BR BbBa BrD qz qc qfz qfc qdz qdc rest
private def checkL1 (isE : Bool) (hadd betaL betaR B BrD bBa qz qc qfz qfc qdz qdc : Nat) (rows6 : List ZRow6) : Bool :=
  letN (Nat.add S hadd) fun sh =>
  letN (fmulHi betaL betaL) fun bL2 =>
  letN (fmulHi betaR betaR) fun bR2 =>
  letN (fmulHi sh betaL) fun shL =>
  letN (fmulHi sh betaR) fun shR =>
  letN (fmulHi B betaL) fun BL =>
  letN (fmulHi B betaR) fun BR =>
  letN (fmulHi B bBa) fun BbBa =>
  checkL1Loop isE sh betaL betaR bL2 bR2 shL shR BL BR BbBa BrD qz qc qfz qfc qdz qdc rows6
private def checkL2Loop (isE posOm : Bool) (sh omCoeff B2aBaN qz qc qfz qfc qdz qdc : Nat) :
    List ZRow4 → Bool
  | [] => true
  | (.mk one omR zomR feR zfeR dA zdA) :: rest =>
    letN (match isE with | true => Nat.mul qz zomR | false => Nat.add (Nat.mul qfz zfeR) (Nat.mul qdz zdA)) fun subP =>
    letN (match isE with | true => Nat.mul qc omR | false => Nat.add (Nat.mul qfc feR) (Nat.mul qdc dA)) fun addP =>
    letN (Nat.add (Nat.mul B2aBaN one) subP) fun lhsBase =>
    let ok :=
      match posOm with
      | true => Nat.ble lhsBase (Nat.add (Nat.add (Nat.mul sh one) (Nat.mul omCoeff omR)) addP)
      | false => Nat.ble (Nat.add (Nat.mul omCoeff omR) lhsBase) (Nat.add (Nat.mul sh one) addP)
    match ok with
    | false => false
    | true => checkL2Loop isE posOm sh omCoeff B2aBaN qz qc qfz qfc qdz qdc rest
private def checkL2 (isE : Bool) (hadd betaL betaR B aDlo bBa qz qc qfz qfc qdz qdc : Nat) (rows4 : List ZRow4) : Bool :=
  letN (Nat.add S hadd) fun sh =>
  letN (fmulHi B (Nat.add (Nat.mul 2 (Nat.sub S aDlo)) bBa)) fun B2aBaN =>
  letN (Nat.mul 2 B) fun twoB =>
  match Nat.ble sh twoB with
  | true =>
    letN (fmulLo (Nat.sub twoB sh) betaL) fun omC =>
    checkL2Loop isE true sh omC B2aBaN qz qc qfz qfc qdz qdc rows4
  | false =>
    letN (fmulHi (Nat.sub sh twoB) betaR) fun omC =>
    checkL2Loop isE false sh omC B2aBaN qz qc qfz qfc qdz qdc rows4
private noncomputable def dotL4 (ws : List ℝ) (rs : List ZRow4) (f : ZRow4 → Nat) : ℝ :=
  match ws, rs with
  | w :: ws', r :: rs' => w * (f r : ℝ) + dotL4 ws' rs' f
  | _, _ => 0
private noncomputable def dotL6 (ws : List ℝ) (rs : List ZRow6) (f : ZRow6 → Nat) : ℝ :=
  match ws, rs with
  | w :: ws', r :: rs' => w * (f r : ℝ) + dotL6 ws' rs' f
  | _, _ => 0
private def ZTableValid (zt : ZTable) (zL : ℝ) (zR? : Option ℝ) : Prop :=
  match zt with
  | .mk omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar rows4 rows6 =>
    1 ≤ zL ∧
    (∀ zR, zR? = some zR → zL < zR) ∧
    omR_z zL ≤ toR omR_hi ∧
    toR omR_lo ≤ omR_z zL ∧
    toR omR_hi_lo ≤ (match zR? with | none => 0 | some zR => omR_z zR) ∧
    feR_z zL ≤ toR feR_hi ∧
    dRdA_z zL ≤ toR dRdA_hi ∧
    feR_z zL + dRdA_z zL ≤ toR sum_hi ∧
    zL * dRdA_z zL / 5 ≤ toR zdA5_hi ∧
    TCUT ≤ tstar ∧
    ∀ z : ℝ, zL ≤ z → (∀ zR, zR? = some zR → z ≤ zR) →
      (∃ ws : List ℝ, ws.length = rows4.length ∧ (∀ w ∈ ws, 0 ≤ w) ∧
        dotL4 ws rows4 (fun | .mk one _ _ _ _ _ _ => one) = (z + 1) ^ 4 ∧
        dotL4 ws rows4 (fun | .mk _ omR _ _ _ _ _ => omR) = (2 * z + 1) * (z + 1) ∧
        dotL4 ws rows4 (fun | .mk _ _ zomR _ _ _ _ => zomR) = z * (2 * z + 1) * (z + 1) ∧
        dotL4 ws rows4 (fun | .mk _ _ _ feR _ _ _ => feR) = 6 * z ^ 2 + 4 * z + 1 ∧
        dotL4 ws rows4 (fun | .mk _ _ _ _ zfeR _ _ => zfeR) = z * (6 * z ^ 2 + 4 * z + 1) ∧
        dotL4 ws rows4 (fun | .mk _ _ _ _ _ dA _ => dA) = 4 * z + 1 ∧
        dotL4 ws rows4 (fun | .mk _ _ _ _ _ _ zdA => zdA) = z * (4 * z + 1)) ∧
      (∃ ws : List ℝ, ws.length = rows6.length ∧ (∀ w ∈ ws, 0 ≤ w) ∧
        dotL6 ws rows6 (fun | .mk one _ _ _ _ _ _ _ _ _ _ => one) = (z + 1) ^ 6 ∧
        dotL6 ws rows6 (fun | .mk _ omR _ _ _ _ _ _ _ _ _ => omR) = (2 * z + 1) * (z + 1) ^ 3 ∧
        dotL6 ws rows6 (fun | .mk _ _ zomR _ _ _ _ _ _ _ _ => zomR) = z * (2 * z + 1) * (z + 1) ^ 3 ∧
        dotL6 ws rows6 (fun | .mk _ _ _ feR _ _ _ _ _ _ _ => feR) = (6 * z ^ 2 + 4 * z + 1) * (z + 1) ^ 2 ∧
        dotL6 ws rows6 (fun | .mk _ _ _ _ zfeR _ _ _ _ _ _ => zfeR) = z * (6 * z ^ 2 + 4 * z + 1) * (z + 1) ^ 2 ∧
        dotL6 ws rows6 (fun | .mk _ _ _ _ _ dA _ _ _ _ _ => dA) = (4 * z + 1) * (z + 1) ^ 2 ∧
        dotL6 ws rows6 (fun | .mk _ _ _ _ _ _ zdA _ _ _ _ => zdA) = z * (4 * z + 1) * (z + 1) ^ 2 ∧
        dotL6 ws rows6 (fun | .mk _ _ _ _ _ _ _ p2z _ _ _ => p2z) = 2 * z * (z + 1) ^ 3 ∧
        dotL6 ws rows6 (fun | .mk _ _ _ _ _ _ _ _ sqa _ _ => sqa) = 4 * (z + 1) ^ 6 ∧
        dotL6 ws rows6 (fun | .mk _ _ _ _ _ _ _ _ _ sqb _ => sqb) = 4 * (z + 1) ^ 3 * (6 * z + 2) ∧
        dotL6 ws rows6 (fun | .mk _ _ _ _ _ _ _ _ _ _ sqc => sqc) = (6 * z + 2) ^ 2)
private lemma toR_mul_right (a b : Nat) : toR (Nat.mul a b) = toR a * (b : ℝ) := by
  have hc : Nat.mul a b = Nat.mul b a := Nat.mul_comm a b
  rw [hc, toR_mul_nat, mul_comm]
private lemma checkL1Pt_sound (sh B BrD bBa bv one omR p2z sqa sqb sqc subP addP : Nat)
    (hle : Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (fmulHi sh bv) omR) subP)
        (Nat.mul (fmulHi B bv) p2z))
        (fmulHi BrD (Nat.sub (Nat.add (Nat.mul S sqa) (Nat.mul (fmulHi bv bv) sqc)) (Nat.mul bv sqb))))
        (Nat.mul (fmulHi B bBa) one) ≤
      Nat.add (Nat.mul sh one) addP) :
    0 ≤ (toR sh * (one : ℝ) + toR addP - toR subP - toR B * toR bBa * (one : ℝ) - toR BrD * (sqa : ℝ)) -
        (toR sh * (omR : ℝ) + toR B * (p2z : ℝ) - toR BrD * (sqb : ℝ)) * toR bv -
        (toR BrD * (sqc : ℝ)) * (toR bv) ^ 2 := by
  have hr := toR_mono hle
  simp only [toR_add, toR_mul_right] at hr
  have h1 : toR sh * toR bv * (omR : ℝ) ≤ toR (fmulHi sh bv) * (omR : ℝ) :=
    mul_le_mul_of_nonneg_right (toR_le_fmulHi _ _) (Nat.cast_nonneg _)
  have h2 : toR B * toR bv * (p2z : ℝ) ≤ toR (fmulHi B bv) * (p2z : ℝ) :=
    mul_le_mul_of_nonneg_right (toR_le_fmulHi _ _) (Nat.cast_nonneg _)
  have h3 : toR B * toR bBa * (one : ℝ) ≤ toR (fmulHi B bBa) * (one : ℝ) :=
    mul_le_mul_of_nonneg_right (toR_le_fmulHi _ _) (Nat.cast_nonneg _)
  have h4 : (sqa : ℝ) - toR bv * (sqb : ℝ) + (toR bv) ^ 2 * (sqc : ℝ) ≤
      toR (Nat.sub (Nat.add (Nat.mul S sqa) (Nat.mul (fmulHi bv bv) sqc)) (Nat.mul bv sqb)) := by
    have hsq : (toR bv) ^ 2 * (sqc : ℝ) ≤ toR (fmulHi bv bv) * (sqc : ℝ) := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (toR_le_fmulHi _ _) (Nat.cast_nonneg _)
    have hg := toR_sub_ge (Nat.add (Nat.mul S sqa) (Nat.mul (fmulHi bv bv) sqc)) (Nat.mul bv sqb)
    rw [toR_add, toR_mul_right, toR_mul_right, toR_mul_right, toR_S, one_mul] at hg
    linarith
  have h5 : toR BrD * ((sqa : ℝ) - toR bv * (sqb : ℝ) + (toR bv) ^ 2 * (sqc : ℝ)) ≤
      toR (fmulHi BrD (Nat.sub (Nat.add (Nat.mul S sqa) (Nat.mul (fmulHi bv bv) sqc)) (Nat.mul bv sqb))) :=
    le_trans (mul_le_mul_of_nonneg_left h4 (toR_nonneg BrD)) (toR_le_fmulHi _ _)
  linarith
private lemma toR_subP_eq (isE : Bool) (qz zomR qfz zfeR qdz zdA : Nat) :
    toR (match isE with | true => Nat.mul qz zomR | false => Nat.add (Nat.mul qfz zfeR) (Nat.mul qdz zdA)) =
      if isE then toR qz * (zomR : ℝ) else toR qfz * (zfeR : ℝ) + toR qdz * (zdA : ℝ) := by
  cases isE
  · dsimp only; rw [toR_add, toR_mul_right, toR_mul_right]; rfl
  · dsimp only; rw [toR_mul_right]; rfl
private lemma toR_addP_eq (isE : Bool) (qc omR qfc feR qdc dA : Nat) :
    toR (match isE with | true => Nat.mul qc omR | false => Nat.add (Nat.mul qfc feR) (Nat.mul qdc dA)) =
      if isE then toR qc * (omR : ℝ) else toR qfc * (feR : ℝ) + toR qdc * (dA : ℝ) := by
  cases isE
  · dsimp only; rw [toR_add, toR_mul_right, toR_mul_right]; rfl
  · dsimp only; rw [toR_mul_right]; rfl
private lemma checkL1Loop_sound (isE : Bool) (hadd betaL betaR B BrD bBa qz qc qfz qfc qdz qdc : Nat)
    (β : ℝ) (hβL : toR betaL ≤ β) (hβR : β ≤ toR betaR)
    (ws : List ℝ) (rs : List ZRow6) (hlen : ws.length = rs.length) (hws : ∀ w ∈ ws, 0 ≤ w)
    (hok : checkL1Loop isE (Nat.add S hadd) betaL betaR
      (fmulHi betaL betaL) (fmulHi betaR betaR)
      (fmulHi (Nat.add S hadd) betaL) (fmulHi (Nat.add S hadd) betaR)
      (fmulHi B betaL) (fmulHi B betaR) (fmulHi B bBa) BrD qz qc qfz qfc qdz qdc rs = true) :
    let shR := toR (Nat.add S hadd)
    let subDot := if isE then toR qz * dotL6 ws rs (fun | .mk _ _ zomR _ _ _ _ _ _ _ _ => zomR)
      else toR qfz * dotL6 ws rs (fun | .mk _ _ _ _ zfeR _ _ _ _ _ _ => zfeR) +
           toR qdz * dotL6 ws rs (fun | .mk _ _ _ _ _ _ zdA _ _ _ _ => zdA)
    let addDot := if isE then toR qc * dotL6 ws rs (fun | .mk _ omR _ _ _ _ _ _ _ _ _ => omR)
      else toR qfc * dotL6 ws rs (fun | .mk _ _ _ feR _ _ _ _ _ _ _ => feR) +
           toR qdc * dotL6 ws rs (fun | .mk _ _ _ _ _ dA _ _ _ _ _ => dA)
    shR * β * dotL6 ws rs (fun | .mk _ omR _ _ _ _ _ _ _ _ _ => omR) + subDot +
      toR B * β * dotL6 ws rs (fun | .mk _ _ _ _ _ _ _ p2z _ _ _ => p2z) +
      toR BrD * (dotL6 ws rs (fun | .mk _ _ _ _ _ _ _ _ sqa _ _ => sqa) -
                 β * dotL6 ws rs (fun | .mk _ _ _ _ _ _ _ _ _ sqb _ => sqb) +
                 β ^ 2 * dotL6 ws rs (fun | .mk _ _ _ _ _ _ _ _ _ _ sqc => sqc)) +
      toR B * toR bBa * dotL6 ws rs (fun | .mk one _ _ _ _ _ _ _ _ _ _ => one) ≤
      shR * dotL6 ws rs (fun | .mk one _ _ _ _ _ _ _ _ _ _ => one) + addDot := by
  induction ws generalizing rs with
  | nil =>
    cases rs with
    | nil => dsimp [dotL6]; split_ifs <;> linarith
    | cons _ _ => simp at hlen
  | cons w ws' ih =>
    cases rs with
    | nil => simp at hlen
    | cons r rs' =>
      cases r with
      | mk one omR zomR feR zfeR dA zdA p2z sqa sqb sqc =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        have hw0 : 0 ≤ w := hws w (by simp)
        have hws' : ∀ u ∈ ws', 0 ≤ u := fun u hu => hws u (by simp [hu])
        unfold checkL1Loop at hok
        simp only [letN_eq] at hok
        split at hok
        · contradiction
        · rename_i hbleL
          split at hok
          · contradiction
          · rename_i hbleR
            have hih := ih rs' hlen hws' hok
            have hptL := checkL1Pt_sound (Nat.add S hadd) B BrD bBa betaL one omR p2z sqa sqb sqc _ _ (Nat.ble_eq.mp hbleL)
            have hptR := checkL1Pt_sound (Nat.add S hadd) B BrD bBa betaR one omR p2z sqa sqb sqc _ _ (Nat.ble_eq.mp hbleR)
            have hquad := concave_quad_beta
              (show 0 ≤ toR BrD * (sqc : ℝ) by exact mul_nonneg (toR_nonneg BrD) (Nat.cast_nonneg sqc))
              hβL hβR hptL hptR
            rw [toR_subP_eq, toR_addP_eq] at hquad
            have hrow_w := mul_nonneg hw0 hquad
            dsimp only [dotL6] at hih ⊢
            cases isE
            · simp only [Bool.false_eq_true, ↓reduceIte] at hih hrow_w ⊢; linarith
            · simp only [↓reduceIte] at hih hrow_w ⊢; linarith
private lemma checkL1_sound {zt : ZTable} {zL z : ℝ} {zR? : Option ℝ}
    (hzt : ZTableValid zt zL zR?) (hzL : zL ≤ z) (hzR : ∀ zR, zR? = some zR → z ≤ zR)
    (isE : Bool) (hadd betaL betaR B BrD bBa qz qc qfz qfc qdz qdc : Nat)
    (β : ℝ) (hβL : toR betaL ≤ β) (hβR : β ≤ toR betaR)
    (hok : checkL1 isE hadd betaL betaR B BrD bBa qz qc qfz qfc qdz qdc
      (match zt with | .mk _ _ _ _ _ _ _ _ _ rows6 => rows6) = true) :
    let shR := 1 + toR hadd
    let subR := if isE then toR qz * (z * omR_z z) else toR qfz * (z * feR_z z) + toR qdz * (z * dRdA_z z)
    let addR := if isE then toR qc * omR_z z else toR qfc * feR_z z + toR qdc * dRdA_z z
    shR * β * omR_z z + subR + toR B * β * (2 * z / (z + 1) ^ 3) +
      toR BrD * (2 - β * (feR_z z + dRdA_z z)) ^ 2 + toR B * toR bBa ≤ shR + addR := by
  cases zt with
  | mk omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar rows4 rows6 =>
    dsimp only at hok
    unfold checkL1 at hok
    simp only [letN_eq] at hok
    obtain ⟨hz1, _, _, _, _, _, _, _, _, _, hpoly⟩ := hzt
    have hz : 1 ≤ z := le_trans hz1 hzL
    obtain ⟨_, ws, hlen, hws, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hpoly z hzL hzR
    have hloop := checkL1Loop_sound isE hadd betaL betaR B BrD bBa qz qc qfz qfc qdz qdc β hβL hβR ws rows6 hlen hws hok
    dsimp only at hloop
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] at hloop
    have hsh : toR (Nat.add S hadd) = 1 + toR hadd := by rw [toR_add, toR_S]
    rw [hsh] at hloop
    have hzp : 0 < (z + 1) ^ 6 := pow_pos (by linarith) 6
    have hzne : z + 1 ≠ 0 := by linarith
    have hcw : 4 * (z + 1) ^ 6 - β * (4 * (z + 1) ^ 3 * (6 * z + 2)) + β ^ 2 * (6 * z + 2) ^ 2 =
        (z + 1) ^ 6 * (2 - β * (feR_z z + dRdA_z z)) ^ 2 := by
      rw [feR_add_dRdA_eq z hz]; field_simp [hzne]; ring
    rw [hcw] at hloop
    apply le_of_mul_le_mul_left _ hzp
    cases isE
    · simp only [Bool.false_eq_true, ↓reduceIte] at hloop ⊢
      have hL : (z + 1) ^ 6 * ((1 + toR hadd) * β * omR_z z +
          (toR qfz * (z * feR_z z) + toR qdz * (z * dRdA_z z)) +
          toR B * β * (2 * z / (z + 1) ^ 3) +
          toR BrD * (2 - β * (feR_z z + dRdA_z z)) ^ 2 + toR B * toR bBa) =
          (1 + toR hadd) * β * ((2 * z + 1) * (z + 1) ^ 3) +
          (toR qfz * (z * (6 * z ^ 2 + 4 * z + 1) * (z + 1) ^ 2) +
           toR qdz * (z * (4 * z + 1) * (z + 1) ^ 2)) +
          toR B * β * (2 * z * (z + 1) ^ 3) +
          toR BrD * ((z + 1) ^ 6 * (2 - β * (feR_z z + dRdA_z z)) ^ 2) +
          toR B * toR bBa * (z + 1) ^ 6 := by
        unfold omR_z feR_z dRdA_z; field_simp [hzne]
      have hR : (z + 1) ^ 6 * ((1 + toR hadd) + (toR qfc * feR_z z + toR qdc * dRdA_z z)) =
          (1 + toR hadd) * (z + 1) ^ 6 +
          (toR qfc * ((6 * z ^ 2 + 4 * z + 1) * (z + 1) ^ 2) +
           toR qdc * ((4 * z + 1) * (z + 1) ^ 2)) := by
        unfold feR_z dRdA_z; field_simp [hzne]
      linarith
    · simp only [↓reduceIte] at hloop ⊢
      have hL : (z + 1) ^ 6 * ((1 + toR hadd) * β * omR_z z +
          toR qz * (z * omR_z z) +
          toR B * β * (2 * z / (z + 1) ^ 3) +
          toR BrD * (2 - β * (feR_z z + dRdA_z z)) ^ 2 + toR B * toR bBa) =
          (1 + toR hadd) * β * ((2 * z + 1) * (z + 1) ^ 3) +
          toR qz * (z * (2 * z + 1) * (z + 1) ^ 3) +
          toR B * β * (2 * z * (z + 1) ^ 3) +
          toR BrD * ((z + 1) ^ 6 * (2 - β * (feR_z z + dRdA_z z)) ^ 2) +
          toR B * toR bBa * (z + 1) ^ 6 := by
        unfold omR_z; field_simp [hzne]
      have hR : (z + 1) ^ 6 * ((1 + toR hadd) + toR qc * omR_z z) =
          (1 + toR hadd) * (z + 1) ^ 6 + toR qc * ((2 * z + 1) * (z + 1) ^ 3) := by
        unfold omR_z; field_simp [hzne]
      linarith
private lemma checkL2Loop_sound (isE posOm : Bool) (sh omCoeff B2aBaN qz qc qfz qfc qdz qdc : Nat)
    (ws : List ℝ) (rs : List ZRow4) (hlen : ws.length = rs.length) (hws : ∀ w ∈ ws, 0 ≤ w)
    (hok : checkL2Loop isE posOm sh omCoeff B2aBaN qz qc qfz qfc qdz qdc rs = true) :
    let subDot := if isE then toR qz * dotL4 ws rs (fun | .mk _ _ zomR _ _ _ _ => zomR)
      else toR qfz * dotL4 ws rs (fun | .mk _ _ _ _ zfeR _ _ => zfeR) +
           toR qdz * dotL4 ws rs (fun | .mk _ _ _ _ _ _ zdA => zdA)
    let addDot := if isE then toR qc * dotL4 ws rs (fun | .mk _ omR _ _ _ _ _ => omR)
      else toR qfc * dotL4 ws rs (fun | .mk _ _ _ feR _ _ _ => feR) +
           toR qdc * dotL4 ws rs (fun | .mk _ _ _ _ _ dA _ => dA)
    if posOm then
      toR B2aBaN * dotL4 ws rs (fun | .mk one _ _ _ _ _ _ => one) + subDot ≤
        toR sh * dotL4 ws rs (fun | .mk one _ _ _ _ _ _ => one) +
        toR omCoeff * dotL4 ws rs (fun | .mk _ omR _ _ _ _ _ => omR) + addDot
    else
      toR omCoeff * dotL4 ws rs (fun | .mk _ omR _ _ _ _ _ => omR) +
        toR B2aBaN * dotL4 ws rs (fun | .mk one _ _ _ _ _ _ => one) + subDot ≤
        toR sh * dotL4 ws rs (fun | .mk one _ _ _ _ _ _ => one) + addDot := by
  induction ws generalizing rs with
  | nil =>
    cases rs with
    | nil => dsimp [dotL4]; cases posOm <;> cases isE <;> simp
    | cons _ _ => simp at hlen
  | cons w ws' ih =>
    cases rs with
    | nil => simp at hlen
    | cons r rs' =>
      cases r with
      | mk one omR zomR feR zfeR dA zdA =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        have hw0 : 0 ≤ w := hws w (by simp)
        have hws' : ∀ u ∈ ws', 0 ≤ u := fun u hu => hws u (by simp [hu])
        unfold checkL2Loop at hok
        simp only [letN_eq] at hok
        cases posOm
        · dsimp only at hok
          split at hok
          · contradiction
          · rename_i hble
            have hih := ih rs' hlen hws' hok
            have hr := toR_mono (Nat.ble_eq.mp hble)
            simp only [toR_add, toR_mul_right] at hr
            rw [toR_subP_eq, toR_addP_eq] at hr
            have hw_hr := mul_nonneg hw0 (sub_nonneg.mpr hr)
            dsimp only [dotL4] at hih ⊢
            cases isE
            · simp only [Bool.false_eq_true, ↓reduceIte] at hw_hr hih ⊢; linarith
            · simp only [Bool.false_eq_true, ↓reduceIte] at hw_hr hih ⊢; linarith
        · dsimp only at hok
          split at hok
          · contradiction
          · rename_i hble
            have hih := ih rs' hlen hws' hok
            have hr := toR_mono (Nat.ble_eq.mp hble)
            simp only [toR_add, toR_mul_right] at hr
            rw [toR_subP_eq, toR_addP_eq] at hr
            have hw_hr := mul_nonneg hw0 (sub_nonneg.mpr hr)
            dsimp only [dotL4] at hih ⊢
            cases isE
            · simp only [Bool.false_eq_true, ↓reduceIte] at hw_hr hih ⊢; linarith
            · simp only [↓reduceIte] at hw_hr hih ⊢; linarith
private lemma checkL2_sound {zt : ZTable} {zL z : ℝ} {zR? : Option ℝ}
    (hzt : ZTableValid zt zL zR?) (hzL : zL ≤ z) (hzR : ∀ zR, zR? = some zR → z ≤ zR)
    (isE : Bool) (hadd betaL betaR B aDlo bBa qz qc qfz qfc qdz qdc : Nat)
    (β : ℝ) (hβL : toR betaL ≤ β) (hβR : β ≤ toR betaR) (haDlo : aDlo ≤ S)
    (hok : checkL2 isE hadd betaL betaR B aDlo bBa qz qc qfz qfc qdz qdc
      (match zt with | .mk _ _ _ _ _ _ _ _ rows4 _ => rows4) = true) :
    let shR := 1 + toR hadd
    let subR := if isE then toR qz * (z * omR_z z) else toR qfz * (z * feR_z z) + toR qdz * (z * dRdA_z z)
    let addR := if isE then toR qc * omR_z z else toR qfc * feR_z z + toR qdc * dRdA_z z
    toR B * (2 * (1 - β * omR_z z) - 2 * toR aDlo + toR bBa) ≤
      shR * (1 - β * omR_z z) - subR + addR := by
  cases zt with
  | mk omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar rows4 rows6 =>
    dsimp only at hok
    unfold checkL2 at hok
    simp only [letN_eq] at hok
    obtain ⟨hz1, _, _, _, _, _, _, _, _, _, hpoly⟩ := hzt
    have hz : 1 ≤ z := le_trans hz1 hzL
    obtain ⟨⟨ws, hlen, hws, h1, h2, h3, h4, h5, h6, h7⟩, _⟩ := hpoly z hzL hzR
    have hzp : 0 < (z + 1) ^ 4 := pow_pos (by linarith) 4
    have hzne : z + 1 ≠ 0 := by linarith
    have hsh : toR (Nat.add S hadd) = 1 + toR hadd := by rw [toR_add, toR_S]
    have hB2a : toR B * (2 * (1 - toR aDlo) + toR bBa) ≤
        toR (fmulHi B (Nat.add (Nat.mul 2 (Nat.sub S aDlo)) bBa)) := by
      have harg : toR (Nat.add (Nat.mul 2 (Nat.sub S aDlo)) bBa) = 2 * (1 - toR aDlo) + toR bBa := by
        rw [toR_add, toR_mul_nat, toR_sub_eq haDlo, toR_S]; norm_num
      rw [← harg]; exact toR_le_fmulHi _ _
    have hom_nn : 0 ≤ omR_z z := omR_z_nonneg hz
    split at hok
    · rename_i hble
      have hle_nat : Nat.add S hadd ≤ Nat.mul 2 B := Nat.ble_eq.mp hble
      have hloop := checkL2Loop_sound isE true (Nat.add S hadd)
        (fmulLo (Nat.sub (Nat.mul 2 B) (Nat.add S hadd)) betaL)
        (fmulHi B (Nat.add (Nat.mul 2 (Nat.sub S aDlo)) bBa)) qz qc qfz qfc qdz qdc ws rows4 hlen hws hok
      dsimp only at hloop
      rw [h1, h2, h3, h4, h5, h6, h7, hsh] at hloop
      have homC : toR (fmulLo (Nat.sub (Nat.mul 2 B) (Nat.add S hadd)) betaL) ≤
          (2 * toR B - (1 + toR hadd)) * β := by
        have hsub : toR (Nat.sub (Nat.mul 2 B) (Nat.add S hadd)) = 2 * toR B - (1 + toR hadd) := by
          rw [toR_sub_eq hle_nat, toR_mul_nat, hsh]; norm_num
        rw [← hsub]; exact fmulLo_sound (le_refl _) hβL
      have hdiv : toR (fmulHi B (Nat.add (Nat.mul 2 (Nat.sub S aDlo)) bBa)) +
          (if isE then toR qz * (z * omR_z z) else toR qfz * (z * feR_z z) + toR qdz * (z * dRdA_z z)) ≤
          (1 + toR hadd) +
          toR (fmulLo (Nat.sub (Nat.mul 2 B) (Nat.add S hadd)) betaL) * omR_z z +
          (if isE then toR qc * omR_z z else toR qfc * feR_z z + toR qdc * dRdA_z z) := by
        apply le_of_mul_le_mul_left _ hzp
        cases isE
        · simp only [Bool.false_eq_true, ↓reduceIte] at hloop ⊢
          have hL : (z + 1) ^ 4 * (toR (fmulHi B (Nat.add (Nat.mul 2 (Nat.sub S aDlo)) bBa)) +
              (toR qfz * (z * feR_z z) + toR qdz * (z * dRdA_z z))) =
              toR (fmulHi B (Nat.add (Nat.mul 2 (Nat.sub S aDlo)) bBa)) * (z + 1) ^ 4 +
              (toR qfz * (z * (6 * z ^ 2 + 4 * z + 1)) + toR qdz * (z * (4 * z + 1))) := by
            unfold feR_z dRdA_z; field_simp [hzne]
          have hR : (z + 1) ^ 4 * ((1 + toR hadd) +
              toR (fmulLo (Nat.sub (Nat.mul 2 B) (Nat.add S hadd)) betaL) * omR_z z +
              (toR qfc * feR_z z + toR qdc * dRdA_z z)) = (1 + toR hadd) * (z + 1) ^ 4 +
              toR (fmulLo (Nat.sub (Nat.mul 2 B) (Nat.add S hadd)) betaL) * ((2 * z + 1) * (z + 1)) +
              (toR qfc * (6 * z ^ 2 + 4 * z + 1) + toR qdc * (4 * z + 1)) := by
            unfold omR_z feR_z dRdA_z; field_simp [hzne]
          linarith
        · simp only [↓reduceIte] at hloop ⊢
          have hL : (z + 1) ^ 4 * (toR (fmulHi B (Nat.add (Nat.mul 2 (Nat.sub S aDlo)) bBa)) +
              toR qz * (z * omR_z z)) = toR (fmulHi B (Nat.add (Nat.mul 2 (Nat.sub S aDlo)) bBa)) * (z + 1) ^ 4 +
              toR qz * (z * (2 * z + 1) * (z + 1)) := by
            unfold omR_z; field_simp [hzne]
          have hR : (z + 1) ^ 4 * ((1 + toR hadd) +
              toR (fmulLo (Nat.sub (Nat.mul 2 B) (Nat.add S hadd)) betaL) * omR_z z +
              toR qc * omR_z z) = (1 + toR hadd) * (z + 1) ^ 4 +
              toR (fmulLo (Nat.sub (Nat.mul 2 B) (Nat.add S hadd)) betaL) * ((2 * z + 1) * (z + 1)) +
              toR qc * ((2 * z + 1) * (z + 1)) := by
            unfold omR_z; field_simp [hzne]
          linarith
      have hmul_om := mul_le_mul_of_nonneg_right homC hom_nn
      linarith
    · rename_i hble
      have hlt_nat : Nat.mul 2 B < Nat.add S hadd := (ble_false_iff _ _).mp hble
      have hloop := checkL2Loop_sound isE false (Nat.add S hadd)
        (fmulHi (Nat.sub (Nat.add S hadd) (Nat.mul 2 B)) betaR)
        (fmulHi B (Nat.add (Nat.mul 2 (Nat.sub S aDlo)) bBa)) qz qc qfz qfc qdz qdc ws rows4 hlen hws hok
      dsimp only at hloop
      rw [h1, h2, h3, h4, h5, h6, h7, hsh] at hloop
      have homC : ((1 + toR hadd) - 2 * toR B) * β ≤
          toR (fmulHi (Nat.sub (Nat.add S hadd) (Nat.mul 2 B)) betaR) := by
        have hsub : toR (Nat.sub (Nat.add S hadd) (Nat.mul 2 B)) = (1 + toR hadd) - 2 * toR B := by
          rw [toR_sub_eq (Nat.le_of_lt hlt_nat), toR_mul_nat, hsh]; norm_num
        have hβ_nn : 0 ≤ β := le_trans (toR_nonneg betaL) hβL
        rw [← hsub]; exact fmulHi_sound (toR_nonneg _) (le_refl _) hβ_nn hβR
      have hdiv : toR (fmulHi (Nat.sub (Nat.add S hadd) (Nat.mul 2 B)) betaR) * omR_z z +
          toR (fmulHi B (Nat.add (Nat.mul 2 (Nat.sub S aDlo)) bBa)) +
          (if isE then toR qz * (z * omR_z z) else toR qfz * (z * feR_z z) + toR qdz * (z * dRdA_z z)) ≤
          (1 + toR hadd) +
          (if isE then toR qc * omR_z z else toR qfc * feR_z z + toR qdc * dRdA_z z) := by
        apply le_of_mul_le_mul_left _ hzp
        cases isE
        · simp only [Bool.false_eq_true, ↓reduceIte] at hloop ⊢
          have hL : (z + 1) ^ 4 * (toR (fmulHi (Nat.sub (Nat.add S hadd) (Nat.mul 2 B)) betaR) * omR_z z +
              toR (fmulHi B (Nat.add (Nat.mul 2 (Nat.sub S aDlo)) bBa)) +
              (toR qfz * (z * feR_z z) + toR qdz * (z * dRdA_z z))) =
              toR (fmulHi (Nat.sub (Nat.add S hadd) (Nat.mul 2 B)) betaR) * ((2 * z + 1) * (z + 1)) +
              toR (fmulHi B (Nat.add (Nat.mul 2 (Nat.sub S aDlo)) bBa)) * (z + 1) ^ 4 +
              (toR qfz * (z * (6 * z ^ 2 + 4 * z + 1)) + toR qdz * (z * (4 * z + 1))) := by
            unfold omR_z feR_z dRdA_z; field_simp [hzne]
          have hR : (z + 1) ^ 4 * ((1 + toR hadd) + (toR qfc * feR_z z + toR qdc * dRdA_z z)) =
              (1 + toR hadd) * (z + 1) ^ 4 +
              (toR qfc * (6 * z ^ 2 + 4 * z + 1) + toR qdc * (4 * z + 1)) := by
            unfold feR_z dRdA_z; field_simp [hzne]
          linarith
        · simp only [Bool.false_eq_true, ↓reduceIte] at hloop ⊢
          have hL : (z + 1) ^ 4 * (toR (fmulHi (Nat.sub (Nat.add S hadd) (Nat.mul 2 B)) betaR) * omR_z z +
              toR (fmulHi B (Nat.add (Nat.mul 2 (Nat.sub S aDlo)) bBa)) +
              toR qz * (z * omR_z z)) =
              toR (fmulHi (Nat.sub (Nat.add S hadd) (Nat.mul 2 B)) betaR) * ((2 * z + 1) * (z + 1)) +
              toR (fmulHi B (Nat.add (Nat.mul 2 (Nat.sub S aDlo)) bBa)) * (z + 1) ^ 4 +
              toR qz * (z * (2 * z + 1) * (z + 1)) := by
            unfold omR_z; field_simp [hzne]
          have hR : (z + 1) ^ 4 * ((1 + toR hadd) + toR qc * omR_z z) =
              (1 + toR hadd) * (z + 1) ^ 4 + toR qc * ((2 * z + 1) * (z + 1)) := by
            unfold omR_z; field_simp [hzne]
          linarith
      have hmul_om := mul_le_mul_of_nonneg_right homC hom_nn
      linarith
/-! ### The 6 Concrete ZTables and their `ZTableValid` Proofs -/
private def ztAll : ZTable := .mk 24576 24576 0 45056 20480 65536 4096 120149
  [.mk 16 6 6 11 11 5 5, .mk 32 7 13 16 27 4 9, .mk 24 2 9 6 22 0 4, .mk 8 0 2 0 6 0 0, .mk 1 0 0 0 0 0 0]
  [.mk 64 24 24 44 44 20 20 16 256 256 64, .mk 192 52 76 108 152 36 56 40 768 576 96, .mk 240 42 94 99 207 21 57 36 960 480 36, .mk 160 15 57 40 139 4 25 14 640 176 0, .mk 60 2 17 6 46 0 4 2 240 24 0, .mk 12 0 2 0 6 0 0 0 48 0 0, .mk 1 0 0 0 0 0 0 0 4 0 0]
private def zt0 : ZTable := .mk 24576 24576 21477 45056 20480 65536 4096 120149
  [.mk 20736 7776 7776 14256 14256 6480 6480, .mk 89856 32616 33912 60480 62856 26784 27864, .mk 146016 51264 55404 96120 103824 41472 44856, .mk 105456 35784 40188 67824 76140 28512 32040, .mk 28561 9360 10920 17928 20916 7344 8568]
  [.mk 2985984 1119744 1119744 2052864 2052864 933120 933120 746496 11943936 11943936 2985984, .mk 19408896 7122816 7309440 13156992 13499136 5878656 6034176 4790016 77635584 76142592 18662400, .mk 52565760 18872352 19872864 35120304 36970992 15423696 16247952 12799296 210263040 202176000 48568896, .mk 75928320 26659368 28804248 49977216 53979912 21571488 23317848 18229968 303713280 286194816 67371264, .mk 61691760 21176064 23474412 39987000 44313840 16962048 18810936 14596920 246767040 227796192 52534656, .mk 26733096 8967816 10198812 17055792 19393452 7109856 8087976 6230016 106932384 96662592 21835008, .mk 4826809 1581840 1845480 3029832 3534804 1241136 1447992 1107288 19307236 17083872 3779136]
private def zt1 : ZTable := .mk 21478 21477 18915 41138 16852 57990 3933 125526
  [.mk 28561 9360 10920 17928 20916 7344 8568, .mk 123032 39096 47172 75600 91188 30240 36504, .mk 198744 61200 76356 119448 148968 46656 58248, .mk 142688 42552 54888 83808 108072 31968 41256, .mk 38416 11088 14784 22032 29376 8208 10944]
  [.mk 4826809 1581840 1845480 3029832 3534804 1241136 1447992 1107288 19307236 17083872 3779136, .mk 31188612 10014264 11946948 19302192 23024196 7783776 9287928 7057440 124754448 108343872 23514624, .mk 83969340 26408304 32215092 51219000 62467560 20331648 24810696 18734040 335877360 286202592 60932736, .mk 120571360 37130904 46315368 72460224 90361368 28312416 35329320 26510832 482285440 403090560 84167424, .mk 97384560 29358000 37443504 57641328 73500480 22168080 28283328 21093408 389538240 319237632 65365056, .mk 41950272 12376224 16139424 24446016 31874976 9253440 12069792 8947008 167801088 134797824 27060480, .mk 7529536 2173248 2897664 4318272 5757696 1608768 2145024 1580544 30118144 23708160 4665600]
private def zt2 : ZTable := .mk 18916 18915 16777 37586 14003 51589 3734 130220
  [.mk 38416 11088 14784 22032 29376 8208 10944, .mk 164640 46152 63384 92448 126936 33696 46296, .mk 264600 72000 101844 145368 205560 51840 73368, .mk 189000 49896 72684 101520 147852 35424 51624, .mk 50625 12960 19440 26568 39852 9072 13608]
  [.mk 7529536 2173248 2897664 4318272 5757696 1608768 2145024 1580544 30118144 23708160 4665600, .mk 48404160 13702752 18632544 27373248 37217376 10051776 13670496 10019520 193616640 149700096 28926720, .mk 129654000 35990640 49909104 72277488 100212480 26159760 36286848 26455968 518616000 393748992 74696256, .mk 185220000 50403816 71281944 101753280 143874792 36297504 51349464 37243152 740880000 552203136 102829824, .mk 148837500 39696480 57252420 80553528 116159832 28320192 40857048 29480760 595350000 435494880 79595136, .mk 63787500 16669800 24518700 34000560 50004540 11780640 17330760 12441600 255150000 183124800 32845824, .mk 11390625 2916000 4374000 5977800 8966700 2041200 3061800 2187000 45562500 32076000 5645376]
private def zt3 : ZTable := .mk 16778 16777 12136 34394 11745 46138 3524 134348
  [.mk 625 160 240 328 492 112 168, .mk 3000 712 1148 1488 2396 480 776, .mk 5400 1184 2052 2520 4360 768 1336, .mk 4320 872 1624 1888 3512 544 1016, .mk 1296 240 480 528 1056 144 288]
  [.mk 15625 4000 6000 8200 12300 2800 4200 3000 62500 44000 7744, .mk 112500 27400 43100 56880 89420 18720 29480 20800 450000 302400 50688, .mk 337500 78080 128820 164088 270472 52032 86008 59960 1350000 864480 137856, .mk 540000 118472 205048 251968 435656 76960 133496 91984 2160000 1315712 199424, .mk 486000 100944 183312 217200 394080 63888 116256 79200 1944000 1124352 161856, .mk 233280 45792 87264 99648 189792 28224 53856 36288 933120 511488 69888, .mk 46656 8640 17280 19008 38016 5184 10368 6912 186624 96768 12544]
private def zt4 : ZTable := .mk 12137 12136 0 26700 7282 33982 2913 144179
  [.mk 81 15 30 33 66 9 18, .mk 108 11 37 28 89 4 17, .mk 54 2 15 6 40 0 4, .mk 12 0 2 0 6 0 0, .mk 1 0 0 0 0 0 0]
  [.mk 729 135 270 297 594 81 162 108 2916 1512 196, .mk 1458 189 513 450 1197 90 261 162 5832 2160 168, .mk 1215 99 387 255 960 33 156 90 4860 1152 36, .mk 540 23 145 64 383 4 41 22 2160 272 0, .mk 135 2 27 6 76 0 4 2 540 24 0, .mk 18 0 2 0 6 0 0 0 72 0 0, .mk 1 0 0 0 0 0 0 0 4 0 0]
private lemma ztAll_valid : ZTableValid ztAll 1 none := by
  unfold ZTableValid ztAll
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_⟩
  · intro _ h; cases h
  · norm_num [omR_z, toR]
  · norm_num [omR_z, toR]
  · norm_num [toR]
  · norm_num [feR_z, toR]
  · norm_num [dRdA_z, toR]
  · norm_num [feR_z, dRdA_z, toR]
  · norm_num [dRdA_z, toR]
  · intro z hzL _
    set u : ℝ := z - 1
    have hu : 0 ≤ u := sub_nonneg.mpr hzL
    constructor
    · refine ⟨[1, u, u ^ 2, u ^ 3, u ^ 4], rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl <;> positivity
      all_goals (dsimp only [dotL4, u]; ring)
    · refine ⟨[1, u, u ^ 2, u ^ 3, u ^ 4, u ^ 5, u ^ 6], rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> positivity
      all_goals (dsimp only [dotL6, u]; ring)
private lemma zt0_valid : ZTableValid zt0 1 (some (7 / 6)) := by
  unfold ZTableValid zt0
  refine ⟨by norm_num, fun zR h => by cases h; norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_⟩
  · norm_num [omR_z, toR]
  · norm_num [omR_z, toR]
  · norm_num [omR_z, toR]
  · norm_num [feR_z, toR]
  · norm_num [dRdA_z, toR]
  · norm_num [feR_z, dRdA_z, toR]
  · norm_num [dRdA_z, toR]
  · intro z hzL hzR
    have hzR' : z ≤ 7 / 6 := hzR (7 / 6) rfl
    set a : ℝ := 7 / 6 - z
    set b : ℝ := z - 1
    have ha : 0 ≤ a := sub_nonneg.mpr hzR'
    have hb : 0 ≤ b := sub_nonneg.mpr hzL
    constructor
    · refine ⟨[a ^ 4, a ^ 3 * b, a ^ 2 * b ^ 2, a * b ^ 3, b ^ 4], rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl <;> positivity
      all_goals (dsimp only [dotL4, a, b]; ring)
    · refine ⟨[a ^ 6, a ^ 5 * b, a ^ 4 * b ^ 2, a ^ 3 * b ^ 3, a ^ 2 * b ^ 4, a * b ^ 5, b ^ 6],
        rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> positivity
      all_goals (dsimp only [dotL6, a, b]; ring)
private lemma zt1_valid : ZTableValid zt1 (7 / 6) (some (4 / 3)) := by
  unfold ZTableValid zt1
  refine ⟨by norm_num, fun zR h => by cases h; norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_⟩
  · norm_num [omR_z, toR]
  · norm_num [omR_z, toR]
  · norm_num [omR_z, toR]
  · norm_num [feR_z, toR]
  · norm_num [dRdA_z, toR]
  · norm_num [feR_z, dRdA_z, toR]
  · norm_num [dRdA_z, toR]
  · intro z hzL hzR
    have hzR' : z ≤ 4 / 3 := hzR (4 / 3) rfl
    set a : ℝ := 4 / 3 - z
    set b : ℝ := z - 7 / 6
    have ha : 0 ≤ a := sub_nonneg.mpr hzR'
    have hb : 0 ≤ b := sub_nonneg.mpr hzL
    constructor
    · refine ⟨[a ^ 4, a ^ 3 * b, a ^ 2 * b ^ 2, a * b ^ 3, b ^ 4], rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl <;> positivity
      all_goals (dsimp only [dotL4, a, b]; ring)
    · refine ⟨[a ^ 6, a ^ 5 * b, a ^ 4 * b ^ 2, a ^ 3 * b ^ 3, a ^ 2 * b ^ 4, a * b ^ 5, b ^ 6],
        rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> positivity
      all_goals (dsimp only [dotL6, a, b]; ring)
private lemma zt2_valid : ZTableValid zt2 (4 / 3) (some (3 / 2)) := by
  unfold ZTableValid zt2
  refine ⟨by norm_num, fun zR h => by cases h; norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_⟩
  · norm_num [omR_z, toR]
  · norm_num [omR_z, toR]
  · norm_num [omR_z, toR]
  · norm_num [feR_z, toR]
  · norm_num [dRdA_z, toR]
  · norm_num [feR_z, dRdA_z, toR]
  · norm_num [dRdA_z, toR]
  · intro z hzL hzR
    have hzR' : z ≤ 3 / 2 := hzR (3 / 2) rfl
    set a : ℝ := 3 / 2 - z
    set b : ℝ := z - 4 / 3
    have ha : 0 ≤ a := sub_nonneg.mpr hzR'
    have hb : 0 ≤ b := sub_nonneg.mpr hzL
    constructor
    · refine ⟨[a ^ 4, a ^ 3 * b, a ^ 2 * b ^ 2, a * b ^ 3, b ^ 4], rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl <;> positivity
      all_goals (dsimp only [dotL4, a, b]; ring)
    · refine ⟨[a ^ 6, a ^ 5 * b, a ^ 4 * b ^ 2, a ^ 3 * b ^ 3, a ^ 2 * b ^ 4, a * b ^ 5, b ^ 6],
        rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> positivity
      all_goals (dsimp only [dotL6, a, b]; ring)
private lemma zt3_valid : ZTableValid zt3 (3 / 2) (some 2) := by
  unfold ZTableValid zt3
  refine ⟨by norm_num, fun zR h => by cases h; norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_⟩
  · norm_num [omR_z, toR]
  · norm_num [omR_z, toR]
  · norm_num [omR_z, toR]
  · norm_num [feR_z, toR]
  · norm_num [dRdA_z, toR]
  · norm_num [feR_z, dRdA_z, toR]
  · norm_num [dRdA_z, toR]
  · intro z hzL hzR
    have hzR' : z ≤ 2 := hzR 2 rfl
    set a : ℝ := 2 - z
    set b : ℝ := z - 3 / 2
    have ha : 0 ≤ a := sub_nonneg.mpr hzR'
    have hb : 0 ≤ b := sub_nonneg.mpr hzL
    constructor
    · refine ⟨[a ^ 4, a ^ 3 * b, a ^ 2 * b ^ 2, a * b ^ 3, b ^ 4], rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl <;> positivity
      all_goals (dsimp only [dotL4, a, b]; ring)
    · refine ⟨[a ^ 6, a ^ 5 * b, a ^ 4 * b ^ 2, a ^ 3 * b ^ 3, a ^ 2 * b ^ 4, a * b ^ 5, b ^ 6],
        rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> positivity
      all_goals (dsimp only [dotL6, a, b]; ring)
private lemma zt4_valid : ZTableValid zt4 2 none := by
  unfold ZTableValid zt4
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_⟩
  · intro _ h; cases h
  · norm_num [omR_z, toR]
  · norm_num [omR_z, toR]
  · norm_num [toR]
  · norm_num [feR_z, toR]
  · norm_num [dRdA_z, toR]
  · norm_num [feR_z, dRdA_z, toR]
  · norm_num [dRdA_z, toR]
  · intro z hzL _
    set u : ℝ := z - 2
    have hu : 0 ≤ u := sub_nonneg.mpr hzL
    constructor
    · refine ⟨[1, u, u ^ 2, u ^ 3, u ^ 4], rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl <;> positivity
      all_goals (dsimp only [dotL4, u]; ring)
    · refine ⟨[1, u, u ^ 2, u ^ 3, u ^ 4, u ^ 5, u ^ 6], rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> positivity
      all_goals (dsimp only [dotL6, u]; ring)
/-! ### Layer D: Box checker, H3Ctx, and full soundness proof -/
private def checkEmpty (tstar mode wL wR sL sR yL yR qL qR : Nat) : Bool :=
  match wR with
  | 0 => true
  | _ =>
    match sR with
    | 0 => true
    | _ =>
      match yR with
      | 0 => true
      | _ =>
        match ngt (Nat.mul 7 (Nat.mul wL sL)) (Nat.mul S S) with
        | true => true
        | false =>
          letN (fmulLo wL sL) fun pL =>
          letN (nmin INV7 (fmulHi wR sR)) fun pR =>
          match ngt pL pR with
          | true => true
          | false =>
            letN (fdivLo pL (Nat.sub S pL)) fun uL =>
            match mode with
            | 0 =>
              letN (fmulLo qL TCUT) fun tL_abs =>
              ngt (fmulLo tL_abs uL) (Nat.sub S yL)
            | 1 =>
              letN (Nat.add TCUT (fmulLo qL (Nat.sub tstar TCUT))) fun tL_abs =>
              ngt (fmulLo tL_abs uL) (Nat.sub S yL)
            | _ =>
              nlt (fmulHi qR (Nat.sub S yL)) (fmulLo tstar uL)
private def checkLeafCore (omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar : Nat)
    (rows4 : List ZRow4) (rows6 : List ZRow6) (mode : Nat) (isL2 : Bool)
    (wL wR sL sR yL yR qL qR pL pR : Nat) : Bool :=
  letN (fdivLo pL (Nat.sub S pL)) fun uL =>
  letN (fdivHi pR (Nat.sub S pR)) fun uR =>
  letB (match mode with | 0 => true | 1 => true | _ => false) fun isE =>
  letN (match mode with
    | 0 => fmulLo qL TCUT
    | 1 => Nat.add TCUT (fmulLo qL (Nat.sub tstar TCUT))
    | _ => tstar) fun tL_abs =>
  letN (match mode with
    | 0 => fmulHi qR TCUT
    | 1 => Nat.add TCUT (fmulHi qR (Nat.sub tstar TCUT))
    | _ => 0) fun t_hi_abs =>
  letN (match mode with | 0 => 0 | 1 => 0 | _ => qL) fun tL_frac =>
  letN (match mode with | 0 => 0 | 1 => 0 | _ => qR) fun t_hi_frac =>
  letN (fdivLo (Nat.mul 16 yL) (Nat.add (Nat.mul 16 yL) S)) fun betaL =>
  letN (fdivHi (Nat.mul 16 yR) (Nat.add (Nat.mul 16 yR) S)) fun betaR =>
  letN (Nat.sub S (fmulHi omR_hi betaR)) fun h0m_lo =>
  letN (Nat.sub S (fmulLo omR_lo betaL)) fun h0m_hi =>
  letN (Nat.sub S (fmulLo omR_hi_lo betaL)) fun h0_actual_hi =>
  letN (fdivLo sL (Nat.sub S pL)) fun bD_lo =>
  letN (fdivHi sR (Nat.sub S pR)) fun bD_hi =>
  letN (fmulHi (Nat.sub S (Nat.mul 2 wL)) bD_hi) fun b2D_hi =>
  letN (Nat.sub S (Nat.mul 3 wL)) fun b3_b_hi =>
  letN (Nat.sub S wR) fun b1_b_lo =>
  letN (Nat.sub S wL) fun b1_b_hi =>
  letN (fdivLo (Nat.sub S (Nat.mul 2 wR)) b1_b_lo) fun b2_b1_lo =>
  letN (fdivHi (Nat.sub S (Nat.mul 2 wL)) b1_b_hi) fun b2_b1_hi =>
  letN (fdivLo wL b1_b_hi) fun inv_b1_lo =>
  letN (fdivHi wR b1_b_lo) fun inv_b1_hi =>
  letN (fmulHi wR (Nat.sub S bD_lo)) fun rhou_a =>
  letN (match sL with | 0 => 0 | _ => fdivHi (Nat.sub S (Nat.add pL sL)) sL) fun rho_hi =>
  letN (match sL with | 0 => rhou_a | _ => nmin rhou_a (fmulHi uR rho_hi)) fun rhou_hi =>
  letN (fmulLo tL_frac h0m_lo) fun tfh =>
  letN (Nat.add yL (fmulLo uL (Nat.add S (fmulLo tL_abs h0m_lo)))) fun x0D_lo_a =>
  letN (Nat.add (Nat.add uL tfh) (fmulLo (Nat.sub S tfh) yL)) fun x0D_lo_b =>
  letB (band (match isE with | true => false | false => true) (ngt x0D_lo_b x0D_lo_a)) fun use_b =>
  letN (match use_b with | true => x0D_lo_b | false => x0D_lo_a) fun x0D_lo =>
  letN (match use_b with
    | true =>
      letNN (fmulHi tL_frac h0m_hi) fun tfh_hi =>
      nmin (Nat.add S uR) (Nat.add (Nat.add uR tfh_hi) (fmulHi (Nat.sub S tfh_hi) yR))
    | false =>
      nmin (Nat.add S uR) (Nat.add yR (fmulHi uR (Nat.add S (fmulHi tL_abs h0m_hi))))) fun x0evalD_hi =>
  letN (match uR with
    | 0 => Nat.add S (fmulLo tL_abs h0m_lo)
    | _ => nmax (Nat.add (Nat.add S (fdivLo yL uR)) (fmulLo tL_abs h0m_lo)) (fdivLo x0D_lo uR)) fun x0_lo_abs =>
  letN (match uR with
    | 0 => fmulLo tL_abs h0m_lo
    | _ => nmax (Nat.add (fdivLo yL uR) (fmulLo tL_abs h0m_lo))
                (fdivLo (Nat.add tfh (fmulLo (Nat.sub S tfh) yL)) uR)) fun x0m1_lo_abs =>
  letN (match isE with
    | true => nmin (Nat.sub S yL) (fmulHi t_hi_abs uR)
    | false => fmulHi t_hi_frac (Nat.sub S yL)) fun tD_hi =>
  letN (match isE with
    | true => nmin (Nat.add S uR) (Nat.add (Nat.add yR uR) (fmulHi tD_hi h0_actual_hi))
    | false =>
      letNN (fmulHi t_hi_frac h0_actual_hi) fun th_hi =>
      nmin (Nat.add S uR) (Nat.add (Nat.add uR th_hi) (fmulHi (Nat.sub S th_hi) yR))) fun x0D_hi =>
  letN (fdivHi S (Nat.mul 2 (Nat.add S uL))) fun dm_fb =>
  letN (match Nat.ble (Nat.mul 2 x0D_hi) (Nat.add S (Nat.mul 2 uL)) with
    | true => 0
    | false =>
      match Nat.ble x0D_hi (Nat.add S uL) with
      | false => dm_fb
      | true =>
        letNN (fmulLo x0D_hi (Nat.add x0D_hi (Nat.add S uL))) fun den_ml =>
        match den_ml with
        | 0 => dm_fb
        | _ => nmin dm_fb (fdivHi (Nat.sub (Nat.mul 2 x0D_hi) (Nat.add S (Nat.mul 2 uL))) den_ml)) fun D_mlin_ex =>
  letN (Nat.add yR uR) fun abD_hi =>
  letN (fdivLo (Nat.add yL uL) (Nat.add S uL)) fun aD_lo =>
  letN (fdivHi (Nat.add yR uR) (Nat.add S uR)) fun aD_hi =>
  letN (fdivHi (Nat.mul 16 uR) (Nat.add (Nat.mul 16 yL) S)) fun b0_base =>
  letN (match x0m1_lo_abs with | 0 => b0_base | _ => nmin b0_base (fdivHi betaR x0m1_lo_abs)) fun b0_x0m1 =>
  letN (fdivHi (Nat.mul 16 rhou_a) (Nat.add (Nat.mul 16 yL) S)) fun rhob0_base =>
  letN (match sL with | 0 => rhob0_base | _ => nmin rhob0_base (fmulHi rho_hi b0_x0m1)) fun rhob0_x0m1 =>
  letN (nmin b0_base (fdivHi betaR x0_lo_abs)) fun b0_x0 =>
  letN (match sL with | 0 => rhob0_base | _ => nmin rhob0_base (fmulHi rho_hi b0_x0)) fun rhob0_x0 =>
  letN (Nat.add (fmulHi feR_hi b0_x0) (fmulHi dRdA_hi rhob0_x0)) fun dmu_x0_U =>
  letN (fmulHi betaR (Nat.add (fmulHi uR feR_hi) (fmulHi rhou_hi dRdA_hi))) fun dmuD_U =>
  letN (match isE with | true => nmin (fmulHi t_hi_abs (fmulHi omR_hi b0_x0)) dmu_x0_U | false => dmu_x0_U) fun dmu_x0_hi =>
  letN (match isE with | true => nmin (fmulHi t_hi_abs (fmulHi uR (fmulHi betaR omR_hi))) dmuD_U | false => dmuD_U) fun dmuD_hi =>
  letN (Nat.add x0D_lo (Nat.add S uL)) fun x0pS =>
  letN (fdivHi (fmulHi (Nat.add S uR) b2D_hi) x0pS) fun XB_hi =>
  letN (fdivHi (fmulHi (fmulHi (Nat.sub S (Nat.mul 2 wL)) (Nat.add S uR)) (Nat.sub S bD_hi)) x0pS) fun rhoXB_hi =>
  letN (Nat.add (fmulLo b2_b1_lo x0D_lo) (fmulLo inv_b1_lo (Nat.add S uL))) fun x1D_lo =>
  letN (Nat.add (fmulHi b2_b1_hi x0evalD_hi) (fmulHi inv_b1_hi (Nat.add S uR))) fun x1D_hi =>
  letN (match use_b with
    | true =>
      letNN (fmulLo b2_b1_lo (Nat.sub S tfh)) fun cB_y =>
      letNN (Nat.add (Nat.add (fmulLo b2_b1_lo (Nat.add uL tfh)) (fmulLo inv_b1_lo (Nat.add S uL))) (Nat.add S uL)) fun dB_y =>
      Nat.add (fmulLo cB_y yR) dB_y
    | false =>
      letNN (Nat.add (Nat.add (fmulLo b2_b1_lo (fmulLo uL (Nat.add S (fmulLo tL_abs h0m_lo)))) (fmulLo inv_b1_lo (Nat.add S uL))) (Nat.add S uL)) fun dA_y =>
      Nat.add (fmulLo b2_b1_lo yR) dA_y) fun den_Mc =>
  letN (fdivHi abD_hi (nmax (Nat.add x1D_lo (Nat.add S uL)) den_Mc)) fun y_over_x1pD =>
  letN (fdivLo (Nat.sub S (Nat.mul 2 wR)) wR) fun b2_min =>
  letN (Nat.add (fmulLo b2_min x0D_lo) (Nat.add S uL)) fun b1x1D_lo =>
  letN (fdivLo b1x1D_lo b1_b_hi) fun bx1D_lo =>
  letN (match use_b with
    | true => fdivHi abD_hi bx1D_lo
    | false =>
      letNN (Nat.add (fmulLo b2_min (Nat.add abD_hi (fmulLo uL (fmulLo tL_abs h0m_lo)))) (Nat.add S uL)) fun b1x1D_ab =>
      letNN (fdivLo b1x1D_ab b1_b_hi) fun bx1D_ab =>
      nmin (fdivHi abD_hi bx1D_lo) (fdivHi abD_hi bx1D_ab)) fun M_t3 =>
  letN (Nat.add S (fdivHi (Nat.sub (Nat.add S uR) x0D_lo) b1x1D_lo)) fun x2_x1_hi =>
  letN (Nat.sub S (match x1D_hi with | 0 => 0 | _ => fdivLo uL x1D_hi)) fun one_m_invx1_hi =>
  letN (fmulLo b1_b_lo bD_lo) fun b1D_lo =>
  letN (nmin (fmulHi one_m_invx1_hi x2_x1_hi)
             (Nat.add S (fdivHi (Nat.sub (Nat.add S uR) (Nat.add x0D_lo b1D_lo)) b1x1D_lo))) fun f_ineq1_hi =>
  letN (fmulHi wR (fmulHi D_mlin_ex (Nat.add S uR))) fun DM_t1 =>
  letN (fmulHi abD_hi DM_t1) fun M_t1 =>
  letN (match x0D_lo with | 0 => S | _ => nmin S (fdivHi abD_hi x0D_lo)) fun ab_x0 =>
  letN (fmulHi (fdivHi dmuD_hi x0pS) (Nat.add S uR)) fun dmu_q =>
  letN (fmulHi ab_x0 dmu_q) fun M_t2 =>
  letN (fmulHi (fmulHi b3_b_hi (Nat.add S uR)) y_over_x1pD) fun Mc_base_hi =>
  letN (Nat.add (Nat.add (Nat.add M_t1 M_t2) M_t3) (fmulHi Mc_base_hi f_ineq1_hi)) fun B1 =>
  letN (Nat.add (Nat.add (Nat.add M_t1 M_t2) M_t3) (fmulHi Mc_base_hi x2_x1_hi)) fun B2 =>
  letN (fdivLo (Nat.sub yL wR) b1_b_lo) fun y_lo_lb =>
  letN (Nat.add zdA5_hi (fdivHi (Nat.mul 16 omR_hi)
          (fmulLo (Nat.add (Nat.mul 16 yL) S) (Nat.add (Nat.mul 16 y_lo_lb) S)))) fun ell_hi =>
  letN (fdivHi (Nat.sub S yL) b1_b_lo) fun b_ydiff_base =>
  letN (match wL with
    | 0 => fmulHi ell_hi b_ydiff_base
    | _ =>
      letNN (fdivHi yR wL) fun by_hi =>
      letNN (nmin by_hi b_ydiff_base) fun b_ydiff_hi =>
      nmin (fmulHi by_hi (fmulHi (fdivHi (Nat.mul 16 S) (Nat.add (Nat.mul 16 yL) S)) omR_hi))
           (fmulHi ell_hi b_ydiff_hi)) fun bBa_lin =>
  letN (fdivHi (fmulHi tD_hi ell_hi) b1_b_lo) fun K_hi =>
  letN (match nlt K_hi (Nat.mul 2 S) with
    | false => bBa_lin
    | true =>
      letNN (Nat.mul 4 (fmulLo (fmulLo b1_b_lo b1_b_lo) (Nat.sub (Nat.mul 2 S) K_hi))) fun qden =>
      match qden with
      | 0 => bBa_lin
      | _ => nmin bBa_lin (fdivHi (fmulHi abD_hi (fmulHi tD_hi (fmulHi ell_hi ell_hi))) qden)) fun bBa_ub =>
  letN (Nat.div (Nat.add (Nat.add (Nat.mul 5 S) yR) 4) 5) fun five_p_y =>
  letN (match isE with | true => fmulHi t_hi_abs b0_x0m1 | false => 0) fun c1b =>
  letN (match isE with | true => fmulHi t_hi_abs (fmulHi (Nat.add S dmu_x0_hi) (fmulHi XB_hi betaR)) | false => 0) fun c2b =>
  letN (match isE with | true => fmulHi five_p_y (Nat.add c1b c2b) | false => 0) fun qz =>
  letN (match isE with | true => fmulLo h0m_lo c1b | false => 0) fun qc =>
  letN (match isE with | true => 0 | false => fmulHi five_p_y (Nat.add b0_x0m1 (fmulHi (Nat.add S dmu_x0_hi) (fmulHi XB_hi betaR)))) fun qfz =>
  letN (match isE with | true => 0 | false => fmulLo h0m_lo b0_x0m1) fun qfc =>
  letN (match isE with | true => 0 | false => fmulHi five_p_y (Nat.add rhob0_x0m1 (fmulHi (Nat.add S dmu_x0_hi) (fmulHi rhoXB_hi betaR)))) fun qdz =>
  letN (match isE with | true => 0 | false => fmulLo h0m_lo rhob0_x0m1) fun qdc =>
  match isL2 with
  | true =>
    letN (Nat.sub (Nat.mul 2 S) (fmulHi betaR sum_hi)) fun cw_lo =>
    match Nat.ble (Nat.mul 4 aD_hi) cw_lo with
    | false => false
    | true =>
      match checkL2 isE 0 betaL betaR B1 aD_lo bBa_ub qz qc qfz qfc qdz qdc rows4 with
      | false => false
      | true => checkL2 isE wL betaL betaR B2 aD_lo bBa_ub qz qc qfz qfc qdz qdc rows4
  | false =>
    letN (fdivHi S bx1D_lo) fun DM_t3 =>
    letN (fmulHi (fdivHi dmu_x0_hi x0pS) (Nat.add S uR)) fun DM_t2_base =>
    letN (match x0D_lo with | 0 => DM_t2_base | _ => nmin DM_t2_base (fdivHi dmu_q x0D_lo)) fun DM_t2 =>
    letN (fdivHi (fmulHi b3_b_hi (Nat.add S uR)) (Nat.add x1D_lo (Nat.add S uL))) fun DMc_base_hi =>
    letN (Nat.add (Nat.add (Nat.add DM_t1 DM_t2) DM_t3) (fmulHi DMc_base_hi f_ineq1_hi)) fun DM1 =>
    letN (Nat.add (Nat.add (Nat.add DM_t1 DM_t2) DM_t3) (fmulHi DMc_base_hi x2_x1_hi)) fun DM2 =>
    letN (Nat.div (Nat.add (fmulHi (Nat.add S uR) DM1) 7) 8) fun BrD1_dm =>
    letN (Nat.div (Nat.add (fmulHi (Nat.add S uR) DM2) 7) 8) fun BrD2_dm =>
    letN (match aD_lo with | 0 => 0 | _ => fdivHi S (Nat.mul 8 aD_lo)) fun rD_hi =>
    letN (match aD_lo with | 0 => BrD1_dm | _ => nmin (fmulHi B1 rD_hi) BrD1_dm) fun BrD1 =>
    letN (match aD_lo with | 0 => BrD2_dm | _ => nmin (fmulHi B2 rD_hi) BrD2_dm) fun BrD2 =>
    match checkL1 isE 0 betaL betaR B1 BrD1 bBa_ub qz qc qfz qfc qdz qdc rows6 with
    | false => false
    | true => checkL1 isE wL betaL betaR B2 BrD2 bBa_ub qz qc qfz qfc qdz qdc rows6
private def checkLeaf (omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar : Nat)
    (rows4 : List ZRow4) (rows6 : List ZRow6) (mode : Nat) (isL2 : Bool)
    (wL wR sL sR yL yR qL qR : Nat) : Bool :=
  match wR with
  | 0 => false
  | _ =>
    match sR with
    | 0 => false
    | _ =>
      match yR with
      | 0 => false
      | _ =>
        letN (fmulLo wL sL) fun pL =>
        letN (nmin INV7 (fmulHi wR sR)) fun pR =>
        match ngt pL pR with
        | true => false
        | false =>
          checkLeafCore omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar rows4 rows6 mode isL2 wL wR sL sR yL yR qL qR pL pR
private def checkTreeAux (omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar : Nat)
    (rows4 : List ZRow4) (rows6 : List ZRow6) (mode : Nat) :
    BTree → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | .e, wL, wR, sL, sR, yL, yR, qL, qR => checkEmpty tstar mode wL wR sL sR yL yR qL qR
  | .a, wL, wR, sL, sR, yL, yR, qL, qR =>
      checkLeaf omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar rows4 rows6 mode false wL wR sL sR yL yR qL qR
  | .b, wL, wR, sL, sR, yL, yR, qL, qR =>
      checkLeaf omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar rows4 rows6 mode true wL wR sL sR yL yR qL qR
  | .w l r, wL, wR, sL, sR, yL, yR, qL, qR =>
      letN (Nat.div (Nat.add wL wR) 2) fun m =>
      match checkTreeAux omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar rows4 rows6 mode l wL m sL sR yL yR qL qR with
      | false => false
      | true => checkTreeAux omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar rows4 rows6 mode r m wR sL sR yL yR qL qR
  | .s l r, wL, wR, sL, sR, yL, yR, qL, qR =>
      letN (Nat.div (Nat.add sL sR) 2) fun m =>
      match checkTreeAux omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar rows4 rows6 mode l wL wR sL m yL yR qL qR with
      | false => false
      | true => checkTreeAux omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar rows4 rows6 mode r wL wR m sR yL yR qL qR
  | .y l r, wL, wR, sL, sR, yL, yR, qL, qR =>
      letN (Nat.div (Nat.add yL yR) 2) fun m =>
      match checkTreeAux omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar rows4 rows6 mode l wL wR sL sR yL m qL qR with
      | false => false
      | true => checkTreeAux omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar rows4 rows6 mode r wL wR sL sR m yR qL qR
  | .q l r, wL, wR, sL, sR, yL, yR, qL, qR =>
      letN (Nat.div (Nat.add qL qR) 2) fun m =>
      match checkTreeAux omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar rows4 rows6 mode l wL wR sL sR yL yR qL m with
      | false => false
      | true => checkTreeAux omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar rows4 rows6 mode r wL wR sL sR yL yR m qR
private def checkTree (zt : ZTable) (mode : Nat) (tr : BTree) : Bool :=
  match zt with
  | .mk omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar rows4 rows6 =>
      checkTreeAux omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar rows4 rows6 mode tr 0 WMAX 0 S 0 S 0 S
/-! ### H3Ctx: Continuous Context and Basic Identities -/
private structure H3Ctx where
  d : ℕ
  m : ℕ
  r1 : ℕ
  r0 : ℕ
  e : ℕ
  hd : 8 ≤ d
  hm : 1 ≤ m
  hmd : m + 3 ≤ d
  hr1 : d - m < r1
  hr0 : 1 ≤ r0
  he : 1 ≤ e
  hr1e : r1 + e ≤ (d - 1) * (d - m)
  hH3 : (5 + ((r1 : ℝ) - ↑(d - m)) / (↑(d - 2) * ↑(d - m))) * (e : ℝ) ≤ 5 * (r0 : ℝ)
private noncomputable def H3Ctx.b (c : H3Ctx) : ℝ := ↑(c.d - c.m)
private noncomputable def H3Ctx.b1 (c : H3Ctx) : ℝ := ↑(c.d - c.m - 1)
private noncomputable def H3Ctx.b2 (c : H3Ctx) : ℝ := ↑(c.d - c.m - 2)
private noncomputable def H3Ctx.b3 (c : H3Ctx) : ℝ := ↑(c.d - c.m - 3)
private noncomputable def H3Ctx.D (c : H3Ctx) : ℝ := ↑(c.d - 2)
private noncomputable def H3Ctx.y (c : H3Ctx) : ℝ := ((c.r1 : ℝ) - c.b) / (c.D * c.b)
private noncomputable def H3Ctx.A0 (c : H3Ctx) : ℝ := 5 * (c.r0 : ℝ) / (5 + c.y)
private noncomputable def H3Ctx.β0 (c : H3Ctx) : ℝ := 16 * c.y / (16 * c.y + 1)
private noncomputable def H3Ctx.H0 (c : H3Ctx) : ℝ := srHY c.y (c.r0 : ℝ) (c.e : ℝ)
private noncomputable def H3Ctx.μ0 (c : H3Ctx) : ℝ := (c.r1 : ℝ) + c.H0
private noncomputable def H3Ctx.x0 (c : H3Ctx) : ℝ := c.μ0 / c.b
private noncomputable def H3Ctx.x1 (c : H3Ctx) : ℝ := (c.b2 * c.x0 + (c.D + 1)) / c.b1
private noncomputable def H3Ctx.x2 (c : H3Ctx) : ℝ := ((c.b2 - 1) * c.x0 + 2 * (c.D + 1)) / c.b1
private noncomputable def H3Ctx.C1 (c : H3Ctx) : ℝ := c.b1 * c.b2
private noncomputable def H3Ctx.XB (c : H3Ctx) : ℝ := (c.D + 1) * c.b2 / (c.D * (c.x0 + (c.D + 1)))
private noncomputable def H3Ctx.U (c : H3Ctx) : ℝ := c.b * feR c.A0 (c.e : ℝ) + max 0 (c.D - c.b) * dRdA c.A0 (c.e : ℝ)
private noncomputable def H3Ctx.dmu (c : H3Ctx) : ℝ := min ((c.e : ℝ) - c.H0) (c.β0 * c.U)
private noncomputable def H3Ctx.Q0_lb (c : H3Ctx) : ℝ :=
  c.H0 * c.b - ((c.r0 : ℝ) - c.H0) * c.dmu / (c.x0 - 1) - (c.r0 : ℝ) * (c.μ0 + c.dmu) * (c.dmu * c.XB / c.μ0)
private noncomputable def H3Ctx.Mlin_ub (c : H3Ctx) : ℝ :=
  (max 0 (2 * c.x0 - (c.D + 2)) / (c.x0 * (c.x0 + (c.D + 1))) + c.dmu / (c.x0 * (c.x0 + (c.D + 1)))) * (c.C1 * (c.D + 1) / c.D) + c.C1 / c.x1
private noncomputable def H3Ctx.Mc_ub (c : H3Ctx) : ℝ :=
  c.b3 * (c.D + 1) * c.x2 / (c.D * (c.x1 + (c.D + 1))) * (c.C1 / c.x1)
private noncomputable def H3Ctx.α (c : H3Ctx) : ℝ := alphaH3 c.d c.m c.r1 c.r0 c.e
private noncomputable def H3Ctx.w (c : H3Ctx) : ℝ := 1 / c.b
private noncomputable def H3Ctx.s (c : H3Ctx) : ℝ := c.b / (c.D + 1)
private noncomputable def H3Ctx.p (c : H3Ctx) : ℝ := 1 / (c.D + 1)
private noncomputable def H3Ctx.u (c : H3Ctx) : ℝ := 1 / c.D
private noncomputable def H3Ctx.t (c : H3Ctx) : ℝ := (c.e : ℝ) / c.b
private noncomputable def H3Ctx.z (c : H3Ctx) : ℝ := c.A0 / (c.e : ℝ)
private noncomputable def H3Ctx.h0 (c : H3Ctx) : ℝ := 1 - c.β0 * omR_z c.z
private noncomputable def H3Ctx.ρ (c : H3Ctx) : ℝ := max 0 (c.D - c.b) / c.b
private noncomputable def H3Ctx.abar (c : H3Ctx) : ℝ := (c.r1 : ℝ) / c.b
private noncomputable def H3Ctx.aD (c : H3Ctx) : ℝ := c.abar / (c.D + 1)
private noncomputable def H3Ctx.cw (c : H3Ctx) : ℝ := 2 - c.β0 * (feR_z c.z + dRdA_z c.z)
private noncomputable def H3Ctx.y_lo (c : H3Ctx) : ℝ := max 0 ((c.b * c.y - 1) / c.b1)
private noncomputable def H3Ctx.L_y (c : H3Ctx) : ℝ :=
  c.A0 * dRdA c.A0 (c.e : ℝ) / 5 + 16 * ((c.e : ℝ) - srR c.A0 (c.e : ℝ)) / ((16 * c.y + 1) * (16 * c.y_lo + 1))
private noncomputable def H3Ctx.M0t (c : H3Ctx) : ℝ := min ((c.e : ℝ) - c.H0) (c.L_y * (c.y - c.y_lo))
private noncomputable def H3Ctx.K (c : H3Ctx) : ℝ := c.L_y / (c.D * c.b1)
private noncomputable def H3Ctx.B_term (c : H3Ctx) : ℝ :=
  if c.K < 2 then min (c.abar * c.M0t) ((c.abar * c.K) ^ 2 / (4 * (2 - c.K))) else c.abar * c.M0t
private noncomputable def H3Ctx.saving (c : H3Ctx) : ℝ :=
  let lam := min c.cw (4 * c.abar / (c.D + 1))
  (lam * c.abar - lam ^ 2 * (c.D + 1) / 8) * (c.e : ℝ)
private def H3Ctx.Goal (c : H3Ctx) : Prop :=
  c.α * (c.Mlin_ub + (1 - 1 / c.x1) * c.Mc_ub) ≤ c.Q0_lb ∧
  c.α * (c.Mlin_ub + c.Mc_ub) ≤ c.H0 + c.Q0_lb
private lemma H3Ctx.hb_ge3 (c : H3Ctx) : 3 ≤ c.b := by
  unfold H3Ctx.b; have := c.hmd; exact_mod_cast (show 3 ≤ c.d - c.m by omega)
private lemma H3Ctx.hD_ge6 (c : H3Ctx) : 6 ≤ c.D := by
  unfold H3Ctx.D; have := c.hd; exact_mod_cast (show 6 ≤ c.d - 2 by omega)
private lemma H3Ctx.hb_le (c : H3Ctx) : c.b ≤ c.D + 1 := by
  unfold H3Ctx.b H3Ctx.D
  have h1 : c.d - c.m ≤ (c.d - 2) + 1 := by have := c.hd; have := c.hm; omega
  exact_mod_cast h1
private lemma H3Ctx.hb1_eq (c : H3Ctx) : c.b1 = c.b - 1 := by
  unfold H3Ctx.b1 H3Ctx.b
  have h1 : 1 ≤ c.d - c.m := by have := c.hmd; omega
  rw [Nat.cast_sub h1]; norm_num
private lemma H3Ctx.hb2_eq (c : H3Ctx) : c.b2 = c.b - 2 := by
  unfold H3Ctx.b2 H3Ctx.b
  have h1 : 2 ≤ c.d - c.m := by have := c.hmd; omega
  rw [Nat.cast_sub h1]; norm_num
private lemma H3Ctx.hb3_eq (c : H3Ctx) : c.b3 = c.b - 3 := by
  unfold H3Ctx.b3 H3Ctx.b
  have h1 : 3 ≤ c.d - c.m := by have := c.hmd; omega
  rw [Nat.cast_sub h1]; norm_num
private lemma H3Ctx.hdm1_eq (c : H3Ctx) : ((c.d - 1 : ℕ) : ℝ) = c.D + 1 := by
  unfold H3Ctx.D
  have h1 : c.d - 1 = (c.d - 2) + 1 := by have := c.hd; omega
  rw [h1]; push_cast; ring
private lemma H3Ctx.hb_pos (c : H3Ctx) : 0 < c.b := by linarith [c.hb_ge3]
private lemma H3Ctx.hb1_pos (c : H3Ctx) : 0 < c.b1 := by linarith [c.hb1_eq, c.hb_ge3]
private lemma H3Ctx.hb2_pos (c : H3Ctx) : 0 < c.b2 := by linarith [c.hb2_eq, c.hb_ge3]
private lemma H3Ctx.hb3_nn (c : H3Ctx) : 0 ≤ c.b3 := by linarith [c.hb3_eq, c.hb_ge3]
private lemma H3Ctx.hD_pos (c : H3Ctx) : 0 < c.D := by linarith [c.hD_ge6]
private lemma H3Ctx.he_pos (c : H3Ctx) : (0 : ℝ) < c.e := Nat.cast_pos.mpr (by have := c.he; omega)
private lemma H3Ctx.hr0_pos (c : H3Ctx) : (0 : ℝ) < c.r0 := Nat.cast_pos.mpr (by have := c.hr0; omega)
private lemma H3Ctx.hr1e_real (c : H3Ctx) : (c.r1 : ℝ) + (c.e : ℝ) ≤ (c.D + 1) * c.b := by
  have h : ((c.r1 + c.e : ℕ) : ℝ) ≤ (((c.d - 1) * (c.d - c.m) : ℕ) : ℝ) := Nat.cast_le.mpr c.hr1e
  push_cast at h
  rw [c.hdm1_eq] at h
  exact h
private lemma H3Ctx.hy_pos (c : H3Ctx) : 0 < c.y := by
  unfold H3Ctx.y H3Ctx.b
  have h1 : ((c.d - c.m : ℕ) : ℝ) < (c.r1 : ℝ) := Nat.cast_lt.mpr c.hr1
  exact div_pos (by linarith) (mul_pos c.hD_pos c.hb_pos)
private lemma H3Ctx.htu_le (c : H3Ctx) : c.t * c.u ≤ 1 - c.y := by
  unfold H3Ctx.t H3Ctx.u H3Ctx.y
  have hDb : 0 < c.D * c.b := mul_pos c.hD_pos c.hb_pos
  have h1 : (c.e : ℝ) / c.b * (1 / c.D) = (c.e : ℝ) / (c.D * c.b) := by ring
  rw [h1, le_sub_iff_add_le, ← add_div, div_le_one hDb]
  linarith [c.hr1e_real]
private lemma H3Ctx.ht_pos (c : H3Ctx) : 0 < c.t := div_pos c.he_pos c.hb_pos
private lemma H3Ctx.hu_pos (c : H3Ctx) : 0 < c.u := div_pos zero_lt_one c.hD_pos
private lemma H3Ctx.hw_pos (c : H3Ctx) : 0 < c.w := div_pos zero_lt_one c.hb_pos
private lemma H3Ctx.hs_pos (c : H3Ctx) : 0 < c.s := div_pos c.hb_pos (by linarith [c.hD_pos])
private lemma H3Ctx.hp_pos (c : H3Ctx) : 0 < c.p := div_pos zero_lt_one (by linarith [c.hD_pos])
private lemma H3Ctx.hy_lt1 (c : H3Ctx) : c.y < 1 := by
  have h := mul_pos c.ht_pos c.hu_pos; linarith [c.htu_le]
private lemma H3Ctx.hw_le (c : H3Ctx) : c.w ≤ 1 / 3 := by
  unfold H3Ctx.w; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) c.hb_ge3
private lemma H3Ctx.hs_le (c : H3Ctx) : c.s ≤ 1 := by
  unfold H3Ctx.s; rw [div_le_one (by linarith [c.hD_pos])]; exact c.hb_le
private lemma H3Ctx.hp_eq (c : H3Ctx) : c.w * c.s = c.p := by
  unfold H3Ctx.w H3Ctx.s H3Ctx.p
  have hbne : c.b ≠ 0 := ne_of_gt c.hb_pos
  field_simp [hbne]
private lemma H3Ctx.hp_le (c : H3Ctx) : c.p ≤ 1 / 7 := by
  unfold H3Ctx.p; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith [c.hD_ge6])
private lemma H3Ctx.hu_eq (c : H3Ctx) : c.u = c.p / (1 - c.p) := by
  unfold H3Ctx.u H3Ctx.p
  have hDne : c.D ≠ 0 := ne_of_gt c.hD_pos
  have hD1ne : c.D + 1 ≠ 0 := by linarith [c.hD_pos]
  field_simp [hDne, hD1ne]; ring
private lemma H3Ctx.hbD_eq (c : H3Ctx) : c.b / c.D = c.s / (1 - c.p) := by
  unfold H3Ctx.s H3Ctx.p
  have hDne : c.D ≠ 0 := ne_of_gt c.hD_pos
  have hD1ne : c.D + 1 ≠ 0 := by linarith [c.hD_pos]
  field_simp [hDne, hD1ne]; ring
private lemma H3Ctx.hz_ge1 (c : H3Ctx) : 1 ≤ c.z := by
  unfold H3Ctx.z H3Ctx.A0
  rw [one_le_div c.he_pos, le_div_iff₀ (by linarith [c.hy_pos])]
  have h := c.hH3
  change (5 + c.y) * (c.e : ℝ) ≤ 5 * (c.r0 : ℝ) at h
  linarith
private lemma H3Ctx.hA0_eq (c : H3Ctx) : c.A0 = c.z * (c.e : ℝ) := by
  unfold H3Ctx.z; rw [div_mul_cancel₀ _ (ne_of_gt c.he_pos)]
private lemma H3Ctx.hr0_div_e (c : H3Ctx) : (c.r0 : ℝ) / (c.e : ℝ) = (5 + c.y) / 5 * c.z := by
  unfold H3Ctx.z H3Ctx.A0
  have hene : (c.e : ℝ) ≠ 0 := ne_of_gt c.he_pos
  have h5y : 5 + c.y ≠ 0 := by linarith [c.hy_pos]
  field_simp [hene, h5y]
private lemma H3Ctx.hH0_eq (c : H3Ctx) : c.H0 = (c.e : ℝ) * c.h0 := by
  unfold H3Ctx.H0 H3Ctx.h0
  have h := srHY_div_e c.hy_pos c.he_pos (show (5 + c.y) * (c.e : ℝ) ≤ 5 * (c.r0 : ℝ) from c.hH3)
  dsimp only at h
  change srHY c.y (c.r0 : ℝ) (c.e : ℝ) / (c.e : ℝ) = 1 - c.β0 * omR_z c.z at h
  rw [div_eq_iff (ne_of_gt c.he_pos)] at h
  linarith
private lemma H3Ctx.hβ0_pos (c : H3Ctx) : 0 < c.β0 := by
  unfold H3Ctx.β0; exact div_pos (by linarith [c.hy_pos]) (by linarith [c.hy_pos])
private lemma H3Ctx.hβ0_lt1 (c : H3Ctx) : c.β0 < 1 := by
  unfold H3Ctx.β0; rw [div_lt_one (by linarith [c.hy_pos])]; linarith
private lemma H3Ctx.hh0_pos (c : H3Ctx) : 0 < c.h0 := by
  unfold H3Ctx.h0
  have h1 : c.β0 * omR_z c.z ≤ 1 * (3 / 8) :=
    mul_le_mul (le_of_lt c.hβ0_lt1) (omR_z_le_3_8 c.hz_ge1) (omR_z_nonneg c.hz_ge1) zero_le_one
  linarith
private lemma H3Ctx.hh0_le1 (c : H3Ctx) : c.h0 ≤ 1 := by
  unfold H3Ctx.h0
  have h1 : 0 ≤ c.β0 * omR_z c.z := mul_nonneg (le_of_lt c.hβ0_pos) (omR_z_nonneg c.hz_ge1)
  linarith
private lemma H3Ctx.hfeR_eq (c : H3Ctx) : feR c.A0 (c.e : ℝ) = feR_z c.z := by
  rw [c.hA0_eq]; exact feR_eq_feR_z c.he_pos c.hz_ge1
private lemma H3Ctx.hdRdA_eq (c : H3Ctx) : dRdA c.A0 (c.e : ℝ) = dRdA_z c.z := by
  rw [c.hA0_eq]; exact dRdA_eq_dRdA_z c.he_pos c.hz_ge1
private lemma H3Ctx.habar_eq (c : H3Ctx) : c.abar = c.D * c.y + 1 := by
  unfold H3Ctx.abar H3Ctx.y
  have hbne : c.b ≠ 0 := ne_of_gt c.hb_pos
  have hDne : c.D ≠ 0 := ne_of_gt c.hD_pos
  field_simp [hbne, hDne]; ring
private lemma H3Ctx.habar_pos (c : H3Ctx) : 0 < c.abar := by
  rw [c.habar_eq]; nlinarith [c.hD_pos, c.hy_pos]
private lemma H3Ctx.habar_div_D (c : H3Ctx) : c.abar / c.D = c.y + c.u := by
  rw [c.habar_eq]; unfold H3Ctx.u
  have hDne : c.D ≠ 0 := ne_of_gt c.hD_pos
  field_simp [hDne]
private lemma H3Ctx.haD_eq (c : H3Ctx) : c.aD = (c.y + c.u) / (1 + c.u) := by
  unfold H3Ctx.aD
  rw [c.habar_eq]; unfold H3Ctx.u
  have hDne : c.D ≠ 0 := ne_of_gt c.hD_pos
  have hD1ne : c.D + 1 ≠ 0 := by linarith [c.hD_pos]
  field_simp [hDne, hD1ne]
private lemma H3Ctx.hx0_eq (c : H3Ctx) : c.x0 = 1 + c.D * c.y + c.t * c.h0 := by
  unfold H3Ctx.x0 H3Ctx.μ0 H3Ctx.t
  rw [c.hH0_eq, add_div, show (c.r1 : ℝ) / c.b = c.abar from rfl, c.habar_eq]
  ring
private lemma H3Ctx.hx0_gt1 (c : H3Ctx) : 1 < c.x0 := by
  rw [c.hx0_eq]; nlinarith [c.hD_pos, c.hy_pos, c.ht_pos, c.hh0_pos]
private lemma H3Ctx.hx0_le (c : H3Ctx) : c.x0 ≤ c.D + 1 := by
  rw [c.hx0_eq]
  have htD : c.t ≤ c.D * (1 - c.y) := by
    have h := c.htu_le; unfold H3Ctx.u at h
    rw [show c.t * (1 / c.D) = c.t / c.D by ring, div_le_iff₀ c.hD_pos] at h
    linarith
  have hth : c.t * c.h0 ≤ c.t := mul_le_of_le_one_right (le_of_lt c.ht_pos) c.hh0_le1
  linarith
private lemma H3Ctx.hρ_eq (c : H3Ctx) : c.ρ = max 0 ((1 - c.p - c.s) / c.s) := by
  unfold H3Ctx.ρ H3Ctx.p H3Ctx.s
  have hbne : c.b ≠ 0 := ne_of_gt c.hb_pos
  have hD1ne : c.D + 1 ≠ 0 := by linarith [c.hD_pos]
  have hrew : (1 - 1 / (c.D + 1) - c.b / (c.D + 1)) / (c.b / (c.D + 1)) = (c.D - c.b) / c.b := by
    field_simp [hbne, hD1ne]; ring
  rw [hrew]
  rcases le_total c.D c.b with h | h
  · rw [max_eq_left (by linarith), zero_div, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt c.hb_pos))]
  · rw [max_eq_right (by linarith), max_eq_right (div_nonneg (by linarith) (le_of_lt c.hb_pos))]
private lemma H3Ctx.hρu_eq (c : H3Ctx) : c.ρ * c.u = c.w * max 0 (1 - c.b / c.D) := by
  unfold H3Ctx.ρ H3Ctx.u H3Ctx.w
  have hDne : c.D ≠ 0 := ne_of_gt c.hD_pos
  have h1 : max 0 (c.D - c.b) / c.b * (1 / c.D) = 1 / c.b * (max 0 (c.D - c.b) / c.D) := by ring
  rw [h1]
  congr 1
  have hsub : (c.D - c.b) / c.D = 1 - c.b / c.D := by rw [sub_div, div_self hDne]
  rcases le_total c.D c.b with h | h
  · rw [max_eq_left (by linarith), zero_div, ← hsub, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt c.hD_pos))]
  · rw [max_eq_right (by linarith), ← hsub, max_eq_right (div_nonneg (by linarith) (le_of_lt c.hD_pos))]
private lemma H3Ctx.hα_eq (c : H3Ctx) :
    c.α = max 0 ((2 * c.H0 * c.abar + c.b * c.B_term - c.saving) / (c.b1 * c.b2)) := by
  have hcw : c.cw = 2 - c.β0 * (feR c.A0 (c.e : ℝ) + dRdA c.A0 (c.e : ℝ)) := by
    unfold H3Ctx.cw; rw [c.hfeR_eq, c.hdRdA_eq]
  unfold H3Ctx.α alphaH3 H3Ctx.saving
  rw [hcw, ← c.hdm1_eq]
  rfl
/-! ### `InBox` and `checkEmpty_sound` -/
private def InBox (tstar mode wL wR sL sR yL yR qL qR : Nat) (c : H3Ctx) : Prop :=
  wL ≤ wR ∧ wR ≤ WMAX ∧ sL ≤ sR ∧ sR ≤ S ∧ yL ≤ yR ∧ yR ≤ S ∧ qL ≤ qR ∧ qR ≤ S ∧
  toR wL ≤ c.w ∧ c.w ≤ toR wR ∧
  toR sL ≤ c.s ∧ c.s ≤ toR sR ∧
  toR yL ≤ c.y ∧ c.y ≤ toR yR ∧
  ∃ q : ℝ, toR qL ≤ q ∧ q ≤ toR qR ∧
    match mode with
    | 0 => c.t = q * toR TCUT
    | 1 => c.t = toR TCUT + q * toR (Nat.sub tstar TCUT)
    | _ => toR tstar ≤ c.t ∧ c.t * c.u = q * (1 - c.y)
private lemma InBox.hwR_pos {tstar mode wL wR sL sR yL yR qL qR : Nat} {c : H3Ctx}
    (hb : InBox tstar mode wL wR sL sR yL yR qL qR c) : 0 < wR := by
  have h : (0 : ℝ) < toR wR := lt_of_lt_of_le c.hw_pos hb.2.2.2.2.2.2.2.2.2.1
  unfold toR at h; exact (Nat.cast_pos (α := ℝ)).mp (by linarith)
private lemma InBox.hsR_pos {tstar mode wL wR sL sR yL yR qL qR : Nat} {c : H3Ctx}
    (hb : InBox tstar mode wL wR sL sR yL yR qL qR c) : 0 < sR := by
  have h : (0 : ℝ) < toR sR := lt_of_lt_of_le c.hs_pos hb.2.2.2.2.2.2.2.2.2.2.2.1
  unfold toR at h; exact (Nat.cast_pos (α := ℝ)).mp (by linarith)
private lemma InBox.hyR_pos {tstar mode wL wR sL sR yL yR qL qR : Nat} {c : H3Ctx}
    (hb : InBox tstar mode wL wR sL sR yL yR qL qR c) : 0 < yR := by
  have h : (0 : ℝ) < toR yR := lt_of_lt_of_le c.hy_pos hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold toR at h; exact (Nat.cast_pos (α := ℝ)).mp (by linarith)
private lemma InBox.hp_bounds {tstar mode wL wR sL sR yL yR qL qR : Nat} {c : H3Ctx}
    (hb : InBox tstar mode wL wR sL sR yL yR qL qR c) :
    let pL := fmulLo wL sL
    let pR := nmin INV7 (fmulHi wR sR)
    toR pL ≤ c.p ∧ c.p ≤ toR pR ∧ pL ≤ pR ∧ pR ≤ INV7 ∧
    toR (fdivLo pL (Nat.sub S pL)) ≤ c.u ∧ c.u ≤ toR (fdivHi pR (Nat.sub S pR)) := by
  obtain ⟨_, _, _, _, _, _, _, _, hwL, hwR, hsL, hsR, _, _, _⟩ := hb
  dsimp only
  have hpL : toR (fmulLo wL sL) ≤ c.p := by
    rw [← c.hp_eq]; exact fmulLo_sound hwL hsL
  have hpR : c.p ≤ toR (nmin INV7 (fmulHi wR sR)) := by
    rw [toR_nmin]; refine le_min ?_ ?_
    · exact le_trans c.hp_le (by norm_num [toR, INV7])
    · rw [← c.hp_eq]; exact fmulHi_sound (le_of_lt c.hw_pos) hwR (le_of_lt c.hs_pos) hsR
  have hpLR : fmulLo wL sL ≤ nmin INV7 (fmulHi wR sR) := by
    have h1 := le_trans hpL hpR
    unfold toR at h1
    exact (Nat.cast_le (α := ℝ)).mp (by linarith)
  have hpR_le : nmin INV7 (fmulHi wR sR) ≤ INV7 := nmin_le_left _ _
  have hIS : INV7 < S := by decide
  have hSpL_le : fmulLo wL sL ≤ S := by omega
  have hSpR_lt : nmin INV7 (fmulHi wR sR) < S := by omega
  have huL : toR (fdivLo (fmulLo wL sL) (Nat.sub S (fmulLo wL sL))) ≤ c.u := by
    rw [c.hu_eq]
    have h1 : 1 - c.p ≤ toR (Nat.sub S (fmulLo wL sL)) := by
      rw [toR_sub_eq hSpL_le, toR_S]; linarith
    exact fdivLo_sound hpL (by linarith [c.hp_le]) h1
  have huR : c.u ≤ toR (fdivHi (nmin INV7 (fmulHi wR sR)) (Nat.sub S (nmin INV7 (fmulHi wR sR)))) := by
    rw [c.hu_eq]
    have h1 : toR (Nat.sub S (nmin INV7 (fmulHi wR sR))) ≤ 1 - c.p := by
      rw [toR_sub_eq (Nat.le_of_lt hSpR_lt), toR_S]; linarith
    exact fdivHi_sound (le_of_lt c.hp_pos) hpR h1 (by change 0 < S - _; omega)
  exact ⟨hpL, hpR, hpLR, hpR_le, huL, huR⟩
private lemma match_nat_pos {α : Type*} (n : Nat) (a : α) (f : Nat → α) :
    (match n + 1 with | 0 => a | k => f k) = f (n + 1) := rfl
private lemma checkEmpty_sound {tstar mode wL wR sL sR yL yR qL qR : Nat} {c : H3Ctx}
    (hb : InBox tstar mode wL wR sL sR yL yR qL qR c)
    (hok : checkEmpty tstar mode wL wR sL sR yL yR qL qR = true) : False := by
  have hwR_pos := hb.hwR_pos
  have hsR_pos := hb.hsR_pos
  have hyR_pos := hb.hyR_pos
  obtain ⟨hpL, hpR, hpLR, _, huL, _⟩ := hb.hp_bounds
  obtain ⟨_, _, _, _, hyLR, hyRS, _, _, hwL, _, hsL, _, hyL, _, q, hqL, hqR, hmode⟩ := hb
  unfold checkEmpty at hok
  cases wR with
  | zero => omega
  | succ wR' =>
    cases sR with
    | zero => omega
    | succ sR' =>
      cases yR with
      | zero => omega
      | succ yR' =>
        rw [match_nat_pos, match_nat_pos, match_nat_pos] at hok
        split at hok
        · rename_i hgt
          have h7 : Nat.mul S S < Nat.mul 7 (Nat.mul wL sL) := (ngt_iff _ _).mp hgt
          have h7r : (1 : ℝ) / 7 < toR wL * toR sL := by
            have h7' : ((S * S : ℕ) : ℝ) < ((7 * (wL * sL) : ℕ) : ℝ) := Nat.cast_lt.mpr h7
            push_cast at h7'
            have hS : (S : ℝ) = 65536 := by norm_num [S]
            rw [hS] at h7'
            unfold toR; linarith
          have hle : toR wL * toR sL ≤ c.p := by
            rw [← c.hp_eq]; exact mul_le_mul hwL hsL (toR_nonneg sL) (le_of_lt c.hw_pos)
          linarith [c.hp_le]
        · simp only [letN_eq] at hok
          split at hok
          · rename_i hgt
            have : nmin INV7 (fmulHi (wR' + 1) (sR' + 1)) < fmulLo wL sL := (ngt_iff _ _).mp hgt
            omega
          · have h1my : 1 - c.y ≤ toR (Nat.sub S yL) := by
              rw [toR_sub_eq (le_trans hyLR hyRS), toR_S]; linarith
            cases mode with
            | zero =>
              have hgt : Nat.sub S yL < fmulLo (fmulLo qL TCUT) (fdivLo (fmulLo wL sL) (Nat.sub S (fmulLo wL sL))) :=
                (ngt_iff _ _).mp hok
              have hgtR : toR (Nat.sub S yL) < toR (fmulLo (fmulLo qL TCUT) (fdivLo (fmulLo wL sL) (Nat.sub S (fmulLo wL sL)))) := by
                unfold toR; exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hgt) (by norm_num)
              have htL : toR (fmulLo qL TCUT) ≤ c.t := by rw [hmode]; exact fmulLo_sound hqL (le_refl _)
              have hprod : toR (fmulLo (fmulLo qL TCUT) (fdivLo (fmulLo wL sL) (Nat.sub S (fmulLo wL sL)))) ≤ c.t * c.u :=
                fmulLo_sound htL huL
              linarith [c.htu_le]
            | succ m1 =>
              cases m1 with
              | zero =>
                have hgt : Nat.sub S yL < fmulLo (Nat.add TCUT (fmulLo qL (Nat.sub tstar TCUT)))
                    (fdivLo (fmulLo wL sL) (Nat.sub S (fmulLo wL sL))) := (ngt_iff _ _).mp hok
                have hgtR : toR (Nat.sub S yL) < toR (fmulLo (Nat.add TCUT (fmulLo qL (Nat.sub tstar TCUT)))
                    (fdivLo (fmulLo wL sL) (Nat.sub S (fmulLo wL sL)))) := by
                  unfold toR; exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hgt) (by norm_num)
                have htL : toR (Nat.add TCUT (fmulLo qL (Nat.sub tstar TCUT))) ≤ c.t := by
                  rw [toR_add, hmode]; linarith [fmulLo_sound hqL (le_refl (toR (Nat.sub tstar TCUT)))]
                have hprod : toR (fmulLo (Nat.add TCUT (fmulLo qL (Nat.sub tstar TCUT)))
                    (fdivLo (fmulLo wL sL) (Nat.sub S (fmulLo wL sL)))) ≤ c.t * c.u := fmulLo_sound htL huL
                linarith [c.htu_le]
              | succ _ =>
                have hlt : fmulHi qR (Nat.sub S yL) < fmulLo tstar (fdivLo (fmulLo wL sL) (Nat.sub S (fmulLo wL sL))) :=
                  (nlt_iff _ _).mp hok
                have hltR : toR (fmulHi qR (Nat.sub S yL)) <
                    toR (fmulLo tstar (fdivLo (fmulLo wL sL) (Nat.sub S (fmulLo wL sL)))) := by
                  unfold toR; exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) (by norm_num)
                have hlo : toR (fmulLo tstar (fdivLo (fmulLo wL sL) (Nat.sub S (fmulLo wL sL)))) ≤ c.t * c.u :=
                  fmulLo_sound hmode.1 huL
                have hhi : c.t * c.u ≤ toR (fmulHi qR (Nat.sub S yL)) := by
                  rw [hmode.2]
                  exact fmulHi_sound (le_trans (toR_nonneg qL) hqL) hqR (by linarith [c.hy_lt1]) h1my
                linarith
/-! ### Modular Soundness Helpers for `checkLeaf_sound` -/
private lemma beta_mono {y1 y2 : ℝ} (hy1 : 0 ≤ y1) (h : y1 ≤ y2) :
    16 * y1 / (16 * y1 + 1) ≤ 16 * y2 / (16 * y2 + 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
private lemma letN_bind {v : Nat} {k : Nat → Bool} (h : letN v k = true) :
    ∃ x : Nat, x = v ∧ k x = true :=
  ⟨v, rfl, by rwa [letN_eq] at h⟩
private lemma letB_bind {v : Bool} {k : Bool → Bool} (h : letB v k = true) :
    ∃ x : Bool, x = v ∧ k x = true :=
  ⟨v, rfl, by cases v <;> exact h⟩
private lemma aD_mono {y1 y2 u1 u2 : ℝ} (_hy1 : 0 ≤ y1) (hy : y1 ≤ y2) (hy2 : y2 ≤ 1)
    (hu1 : 0 ≤ u1) (hu : u1 ≤ u2) :
    (y1 + u1) / (1 + u1) ≤ (y2 + u2) / (1 + u2) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hid : (y2 + u2) * (1 + u1) - (y1 + u1) * (1 + u2) =
      (y2 - y1) * (1 + u1) + (u2 - u1) * (1 - y1) := by ring
  nlinarith
private lemma b2_b1_anti {w1 w2 : ℝ} (h : w1 ≤ w2) (hw2 : w2 < 1) :
    (1 - 2 * w2) / (1 - w2) ≤ (1 - 2 * w1) / (1 - w1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
private lemma inv_b1_mono {w1 w2 : ℝ} (h : w1 ≤ w2) (hw2 : w2 < 1) :
    w1 / (1 - w1) ≤ w2 / (1 - w2) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
private lemma fmulLo_le_S {a b : Nat} (ha : a ≤ S) (hb : b ≤ S) : fmulLo a b ≤ S := by
  unfold fmulLo S at *
  change (a * b) / 65536 ≤ 65536
  exact Nat.div_le_of_le_mul (by nlinarith)
private lemma fmulHi_le_S {a b : Nat} (ha : a ≤ S) (hb : b ≤ S) : fmulHi a b ≤ S := by
  unfold fmulHi S at *
  change (a * b + 65535) / 65536 ≤ 65536
  exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by nlinarith))
private lemma uR_le_S {pR : Nat} (hp : pR ≤ INV7) : fdivHi pR (Nat.sub S pR) ≤ S := by
  unfold fdivHi INV7 S at *
  change (pR * 65536 + (65536 - pR) - 1) / (65536 - pR) ≤ 65536
  have hlt : pR * 65536 + (65536 - pR) - 1 < (65536 - pR) * 65537 := by omega
  exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)
private lemma b2_b1_lo_le_S {wR : Nat} (hw : wR ≤ WMAX) :
    fdivLo (Nat.sub S (Nat.mul 2 wR)) (Nat.sub S wR) ≤ S := by
  unfold fdivLo WMAX S at *
  change ((65536 - 2 * wR) * 65536) / (65536 - wR) ≤ 65536
  have hle : (65536 - 2 * wR) * 65536 ≤ (65536 - wR) * 65536 := by omega
  exact Nat.div_le_of_le_mul hle
private lemma aD_lo_le_S {yL uL : Nat} (hy : yL ≤ S) :
    fdivLo (Nat.add yL uL) (Nat.add S uL) ≤ S := by
  unfold fdivLo S at *
  change ((yL + uL) * 65536) / (65536 + uL) ≤ 65536
  exact Nat.div_le_of_le_mul (by nlinarith)
private lemma bx1D_lo_pos {b1x1D wL : Nat} (hb : S ≤ b1x1D) (hw : wL ≤ WMAX) :
    0 < fdivLo b1x1D (Nat.sub S wL) := by
  unfold fdivLo WMAX S at *
  change 0 < (b1x1D * 65536) / (65536 - wL)
  exact Nat.div_pos (by omega) (by omega)
private lemma H3Ctx.M_norm_ident (c : H3Ctx) (cm : ℝ) :
    (c.abar / (c.b * c.C1)) * (c.Mlin_ub + cm * c.Mc_ub) =
      (c.abar / c.D) * (c.w * (c.D * max 0 (2 * c.x0 - (c.D + 2)) / (c.x0 * (c.x0 + (c.D + 1)))) * (1 + c.u)) +
      (c.abar / c.x0) * ((c.dmu / (c.b * c.D)) / (c.x0 / c.D + (1 + c.u)) * (1 + c.u)) +
      (c.abar / c.b) * (1 / c.x1 + cm * (c.b3 * (c.D + 1) * c.x2 / (c.D * (c.x1 + (c.D + 1))) * (1 / c.x1))) := by
  unfold H3Ctx.Mlin_ub H3Ctx.Mc_ub H3Ctx.C1 H3Ctx.w H3Ctx.u
  have hbne : c.b ≠ 0 := ne_of_gt c.hb_pos
  have hb1ne : c.b1 ≠ 0 := ne_of_gt c.hb1_pos
  have hb2ne : c.b2 ≠ 0 := ne_of_gt c.hb2_pos
  have hDne : c.D ≠ 0 := ne_of_gt c.hD_pos
  have hx0ne : c.x0 ≠ 0 := by linarith [c.hx0_gt1]
  have hx0Dne : c.x0 + (c.D + 1) ≠ 0 := by linarith [c.hx0_gt1, c.hD_pos]
  have hx1_pos : 0 < c.x1 := by
    unfold H3Ctx.x1; exact div_pos (by nlinarith [c.hb2_pos, c.hx0_gt1, c.hD_pos]) c.hb1_pos
  have hx1ne : c.x1 ≠ 0 := ne_of_gt hx1_pos
  have hx1Dne : c.x1 + (c.D + 1) ≠ 0 := by linarith [c.hD_pos]
  have h1 : c.x0 / c.D + (1 + 1 / c.D) = (c.x0 + (c.D + 1)) / c.D := by field_simp [hDne]
  rw [h1]
  field_simp [hbne, hb1ne, hb2ne, hDne, hx0ne, hx0Dne, hx1ne, hx1Dne]
  ring
private lemma H3Ctx.DM_norm_ident (c : H3Ctx) (cm : ℝ) :
    (c.D / c.abar) * ((c.abar / (c.b * c.C1)) * (c.Mlin_ub + cm * c.Mc_ub)) =
      c.w * (c.D * max 0 (2 * c.x0 - (c.D + 2)) / (c.x0 * (c.x0 + (c.D + 1)))) * (1 + c.u) +
      (c.dmu / c.μ0) / (c.x0 / c.D + (1 + c.u)) * (1 + c.u) +
      1 / (c.b * c.x1 / c.D) +
      cm * ((c.b3 / c.b) * (1 + c.u) / (c.x1 / c.D + (1 + c.u)) * (c.x2 / c.x1)) := by
  rw [c.M_norm_ident cm]
  have habne : c.abar ≠ 0 := ne_of_gt c.habar_pos
  have hbne : c.b ≠ 0 := ne_of_gt c.hb_pos
  have hDne : c.D ≠ 0 := ne_of_gt c.hD_pos
  have hx0ne : c.x0 ≠ 0 := by linarith [c.hx0_gt1]
  have hμ0 : c.μ0 = c.b * c.x0 := by unfold H3Ctx.x0; rw [mul_div_cancel₀ _ hbne]
  have h1 : c.x1 / c.D + (1 + c.u) = (c.x1 + (c.D + 1)) / c.D := by unfold H3Ctx.u; field_simp [hDne]
  have hx1_pos : 0 < c.x1 := by
    unfold H3Ctx.x1; exact div_pos (by nlinarith [c.hb2_pos, c.hx0_gt1, c.hD_pos]) c.hb1_pos
  have hx1ne : c.x1 ≠ 0 := ne_of_gt hx1_pos
  have hx1Dne : c.x1 + (c.D + 1) ≠ 0 := by linarith [c.hD_pos]
  rw [hμ0, h1]
  unfold H3Ctx.u
  field_simp [habne, hbne, hDne, hx0ne, hx1ne, hx1Dne]
  ring
private lemma H3Ctx.dmu_div_mu0_eq (c : H3Ctx) :
    (c.dmu / c.μ0) / (c.x0 / c.D + (1 + c.u)) * (1 + c.u) =
      ((c.dmu / (c.b * c.D)) / (c.x0 / c.D + (1 + c.u)) * (1 + c.u)) / (c.x0 / c.D) := by
  have hbne : c.b ≠ 0 := ne_of_gt c.hb_pos
  have hDne : c.D ≠ 0 := ne_of_gt c.hD_pos
  have hx0ne : c.x0 ≠ 0 := by linarith [c.hx0_gt1]
  have hμ0 : c.μ0 = c.b * c.x0 := by unfold H3Ctx.x0; rw [mul_div_cancel₀ _ hbne]
  rw [hμ0]; field_simp [hbne, hDne, hx0ne]
private lemma H3Ctx.Q0_div_eb (c : H3Ctx) :
    c.Q0_lb / ((c.e : ℝ) * c.b) =
      c.h0 - ((c.r0 : ℝ) / (c.e : ℝ) - c.h0) * ((c.dmu / c.b) / (c.x0 - 1)) -
        ((c.r0 : ℝ) / (c.e : ℝ)) * (1 + c.dmu / c.μ0) * ((c.dmu / c.b) * c.XB) := by
  unfold H3Ctx.Q0_lb
  have hbne : c.b ≠ 0 := ne_of_gt c.hb_pos
  have hene : (c.e : ℝ) ≠ 0 := ne_of_gt c.he_pos
  have hμ0_pos : 0 < c.μ0 := by
    have : c.μ0 = c.b * c.x0 := by unfold H3Ctx.x0; rw [mul_div_cancel₀ _ hbne]
    rw [this]; exact mul_pos c.hb_pos (by linarith [c.hx0_gt1])
  have hμ0ne : c.μ0 ≠ 0 := ne_of_gt hμ0_pos
  have hx01ne : c.x0 - 1 ≠ 0 := by linarith [c.hx0_gt1]
  rw [c.hH0_eq]
  field_simp [hbne, hene, hμ0ne, hx01ne]
private lemma H3Ctx.H0_add_Q0_div_eb (c : H3Ctx) :
    (c.H0 + c.Q0_lb) / ((c.e : ℝ) * c.b) = c.w * c.h0 + c.Q0_lb / ((c.e : ℝ) * c.b) := by
  rw [add_div, c.hH0_eq]
  unfold H3Ctx.w
  have hene : (c.e : ℝ) ≠ 0 := ne_of_gt c.he_pos
  have hbne : c.b ≠ 0 := ne_of_gt c.hb_pos
  field_simp [hene, hbne]
private lemma H3Ctx.dmu_nonneg (c : H3Ctx) : 0 ≤ c.dmu := by
  unfold H3Ctx.dmu
  refine le_min ?_ ?_
  · rw [c.hH0_eq]; nlinarith [c.he_pos, c.hh0_le1]
  · unfold H3Ctx.U; rw [c.hfeR_eq, c.hdRdA_eq]
    have := c.hβ0_pos; have := c.hb_pos; have := feR_z_nonneg c.hz_ge1; have := dRdA_z_nonneg c.hz_ge1
    positivity
private lemma H3Ctx.dmu_le_e_sub_H0 (c : H3Ctx) : c.dmu / c.b ≤ c.t * c.β0 * omR_z c.z := by
  have h1 : c.dmu ≤ (c.e : ℝ) - c.H0 := min_le_left _ _
  have h2 : ((c.e : ℝ) - c.H0) / c.b = c.t * c.β0 * omR_z c.z := by
    rw [c.hH0_eq]; unfold H3Ctx.h0 H3Ctx.t; ring
  rw [← h2]; exact div_le_div_of_nonneg_right h1 (le_of_lt c.hb_pos)
private lemma H3Ctx.dmu_le_U (c : H3Ctx) :
    c.dmu / c.b ≤ c.β0 * (feR_z c.z + c.ρ * dRdA_z c.z) := by
  have h1 : c.dmu ≤ c.β0 * c.U := min_le_right _ _
  have h2 : c.β0 * c.U / c.b = c.β0 * (feR_z c.z + c.ρ * dRdA_z c.z) := by
    unfold H3Ctx.U H3Ctx.ρ
    rw [c.hfeR_eq, c.hdRdA_eq]
    have hbne : c.b ≠ 0 := ne_of_gt c.hb_pos
    field_simp [hbne]
  rw [← h2]; exact div_le_div_of_nonneg_right h1 (le_of_lt c.hb_pos)
private lemma H3Ctx.finish_L1 (c : H3Ctx) (cm haddR B BrD bBa : ℝ)
    (_hcm : 0 ≤ cm) (hB_nn : 0 ≤ B) (hBrD_nn : 0 ≤ BrD) (hbBa_nn : 0 ≤ bBa)
    (hM : (c.abar / (c.b * c.C1)) * (c.Mlin_ub + cm * c.Mc_ub) ≤ B)
    (hM_nn : 0 ≤ (c.abar / (c.b * c.C1)) * (c.Mlin_ub + cm * c.Mc_ub))
    (hBrD : (c.abar / (c.b * c.C1)) * (c.Mlin_ub + cm * c.Mc_ub) / (8 * c.aD) ≤ BrD)
    (hbBa : (c.b / c.abar) * (c.B_term / (c.e : ℝ)) ≤ bBa)
    (hQ0 : B * c.β0 * (2 * c.z / (c.z + 1) ^ 3) + BrD * (2 - c.β0 * (feR_z c.z + dRdA_z c.z)) ^ 2 + B * bBa ≤
      (haddR * c.H0 + c.Q0_lb) / ((c.e : ℝ) * c.b)) :
    c.α * (c.Mlin_ub + cm * c.Mc_ub) ≤ haddR * c.H0 + c.Q0_lb := by
  have heb_pos : 0 < (c.e : ℝ) * c.b := mul_pos c.he_pos c.hb_pos
  have hC1_pos : 0 < c.C1 := mul_pos c.hb1_pos c.hb2_pos
  have hsave : (c.cw * c.abar - c.cw ^ 2 * (c.D + 1) / 8) * (c.e : ℝ) ≤ c.saving :=
    saving_ge_cw (by linarith [c.hD_pos]) (le_of_lt c.he_pos)
  set Mi := (c.abar / (c.b * c.C1)) * (c.Mlin_ub + cm * c.Mc_ub)
  have hα_prod : c.α * (c.Mlin_ub + cm * c.Mc_ub) =
      ((c.e : ℝ) * c.b) * (max 0 (2 * c.h0 + (c.b / c.abar) * (c.B_term / (c.e : ℝ)) -
        c.saving / ((c.e : ℝ) * c.abar)) * Mi) := by
    rw [c.hα_eq]
    have hfac : 0 < (c.e : ℝ) * c.abar / c.C1 := div_pos (mul_pos c.he_pos c.habar_pos) hC1_pos
    have hnum : (2 * c.H0 * c.abar + c.b * c.B_term - c.saving) / (c.b1 * c.b2) =
        ((c.e : ℝ) * c.abar / c.C1) * (2 * c.h0 + (c.b / c.abar) * (c.B_term / (c.e : ℝ)) -
          c.saving / ((c.e : ℝ) * c.abar)) := by
      rw [c.hH0_eq]; unfold H3Ctx.C1
      have hene : (c.e : ℝ) ≠ 0 := ne_of_gt c.he_pos
      have habne : c.abar ≠ 0 := ne_of_gt c.habar_pos
      have hC1ne : c.b1 * c.b2 ≠ 0 := ne_of_gt hC1_pos
      field_simp [hene, habne, hC1ne]
    have hmax : max 0 ((c.e : ℝ) * c.abar / c.C1 * (2 * c.h0 + (c.b / c.abar) * (c.B_term / (c.e : ℝ)) -
        c.saving / ((c.e : ℝ) * c.abar))) =
        ((c.e : ℝ) * c.abar / c.C1) * max 0 (2 * c.h0 + (c.b / c.abar) * (c.B_term / (c.e : ℝ)) -
        c.saving / ((c.e : ℝ) * c.abar)) := by
      rw [mul_max_of_nonneg _ _ (le_of_lt hfac), mul_zero]
    rw [hnum, hmax]
    dsimp only [Mi]
    have hbne : c.b ≠ 0 := ne_of_gt c.hb_pos
    field_simp [hbne]
  rw [hα_prod, ← le_div_iff₀' heb_pos]
  refine le_trans ?_ hQ0
  set UB := B * c.β0 * (2 * c.z / (c.z + 1) ^ 3) + BrD * (2 - c.β0 * (feR_z c.z + dRdA_z c.z)) ^ 2 + B * bBa
  have hUB_nn : 0 ≤ UB := by
    dsimp only [UB]
    have := c.hβ0_pos; have := c.hz_ge1; positivity
  rcases le_total (2 * c.h0 + (c.b / c.abar) * (c.B_term / (c.e : ℝ)) - c.saving / ((c.e : ℝ) * c.abar)) 0 with hneg | hpos
  · rw [max_eq_left hneg, zero_mul]; exact hUB_nn
  · rw [max_eq_right hpos]
    have hsave_div : c.cw - c.cw ^ 2 / (8 * c.aD) ≤ c.saving / ((c.e : ℝ) * c.abar) := by
      have hden : 0 < (c.e : ℝ) * c.abar := mul_pos c.he_pos c.habar_pos
      rw [le_div_iff₀ hden]
      unfold H3Ctx.aD
      have habne : c.abar ≠ 0 := ne_of_gt c.habar_pos
      have hrew : (c.cw - c.cw ^ 2 / (8 * (c.abar / (c.D + 1)))) * ((c.e : ℝ) * c.abar) =
          (c.cw * c.abar - c.cw ^ 2 * (c.D + 1) / 8) * (c.e : ℝ) := by field_simp [habne]
      rw [hrew]; exact hsave
    have h2hcw : 2 * c.h0 - c.cw = c.β0 * (2 * c.z / (c.z + 1) ^ 3) := by
      unfold H3Ctx.h0 H3Ctx.cw
      rw [← feR_add_dRdA_sub_two_omR c.z c.hz_ge1]; ring
    have hfac_le : 2 * c.h0 + (c.b / c.abar) * (c.B_term / (c.e : ℝ)) - c.saving / ((c.e : ℝ) * c.abar) ≤
        c.β0 * (2 * c.z / (c.z + 1) ^ 3) + c.cw ^ 2 / (8 * c.aD) + bBa := by linarith
    have h1 := mul_le_mul_of_nonneg_right hfac_le hM_nn
    have ht1 : c.β0 * (2 * c.z / (c.z + 1) ^ 3) * Mi ≤ B * c.β0 * (2 * c.z / (c.z + 1) ^ 3) := by
      have hnn : 0 ≤ c.β0 * (2 * c.z / (c.z + 1) ^ 3) := by have := c.hβ0_pos; have := c.hz_ge1; positivity
      nlinarith
    have ht2 : c.cw ^ 2 / (8 * c.aD) * Mi ≤ BrD * (2 - c.β0 * (feR_z c.z + dRdA_z c.z)) ^ 2 := by
      have hrew : c.cw ^ 2 / (8 * c.aD) * Mi = (Mi / (8 * c.aD)) * c.cw ^ 2 := by ring
      rw [hrew]; unfold H3Ctx.cw
      exact mul_le_mul_of_nonneg_right hBrD (sq_nonneg _)
    have ht3 : bBa * Mi ≤ B * bBa := by nlinarith
    linarith
private lemma H3Ctx.finish_L2 (c : H3Ctx) (cm haddR B aDlo bBa : ℝ)
    (_hB_nn : 0 ≤ B) (hbBa_nn : 0 ≤ bBa)
    (haDlo : aDlo ≤ c.aD) (h4aD : 4 * c.aD ≤ c.cw)
    (hM : (c.abar / (c.b * c.C1)) * (c.Mlin_ub + cm * c.Mc_ub) ≤ B)
    (hM_nn : 0 ≤ (c.abar / (c.b * c.C1)) * (c.Mlin_ub + cm * c.Mc_ub))
    (hbBa : (c.b / c.abar) * (c.B_term / (c.e : ℝ)) ≤ bBa)
    (hQ0 : B * (2 * (1 - c.β0 * omR_z c.z) - 2 * aDlo + bBa) ≤
      (haddR * c.H0 + c.Q0_lb) / ((c.e : ℝ) * c.b)) :
    c.α * (c.Mlin_ub + cm * c.Mc_ub) ≤ haddR * c.H0 + c.Q0_lb := by
  have heb_pos : 0 < (c.e : ℝ) * c.b := mul_pos c.he_pos c.hb_pos
  have hC1_pos : 0 < c.C1 := mul_pos c.hb1_pos c.hb2_pos
  set Mi := (c.abar / (c.b * c.C1)) * (c.Mlin_ub + cm * c.Mc_ub)
  have hα_prod : c.α * (c.Mlin_ub + cm * c.Mc_ub) =
      ((c.e : ℝ) * c.b) * (max 0 (2 * c.h0 + (c.b / c.abar) * (c.B_term / (c.e : ℝ)) -
        c.saving / ((c.e : ℝ) * c.abar)) * Mi) := by
    rw [c.hα_eq]
    have hfac : 0 < (c.e : ℝ) * c.abar / c.C1 := div_pos (mul_pos c.he_pos c.habar_pos) hC1_pos
    have hnum : (2 * c.H0 * c.abar + c.b * c.B_term - c.saving) / (c.b1 * c.b2) =
        ((c.e : ℝ) * c.abar / c.C1) * (2 * c.h0 + (c.b / c.abar) * (c.B_term / (c.e : ℝ)) -
          c.saving / ((c.e : ℝ) * c.abar)) := by
      rw [c.hH0_eq]; unfold H3Ctx.C1
      have hene : (c.e : ℝ) ≠ 0 := ne_of_gt c.he_pos
      have habne : c.abar ≠ 0 := ne_of_gt c.habar_pos
      have hC1ne : c.b1 * c.b2 ≠ 0 := ne_of_gt hC1_pos
      field_simp [hene, habne, hC1ne]
    have hmax : max 0 ((c.e : ℝ) * c.abar / c.C1 * (2 * c.h0 + (c.b / c.abar) * (c.B_term / (c.e : ℝ)) -
        c.saving / ((c.e : ℝ) * c.abar))) =
        ((c.e : ℝ) * c.abar / c.C1) * max 0 (2 * c.h0 + (c.b / c.abar) * (c.B_term / (c.e : ℝ)) -
        c.saving / ((c.e : ℝ) * c.abar)) := by
      rw [mul_max_of_nonneg _ _ (le_of_lt hfac), mul_zero]
    rw [hnum, hmax]
    dsimp only [Mi]
    have hbne : c.b ≠ 0 := ne_of_gt c.hb_pos
    field_simp [hbne]
  rw [hα_prod, ← le_div_iff₀' heb_pos]
  refine le_trans ?_ hQ0
  have hsave_eq : c.saving / ((c.e : ℝ) * c.abar) = 2 * c.aD := by
    unfold H3Ctx.saving
    have hmin : min c.cw (4 * c.abar / (c.D + 1)) = 4 * c.aD := by
      have : 4 * c.abar / (c.D + 1) = 4 * c.aD := by unfold H3Ctx.aD; ring
      rw [this, min_eq_right h4aD]
    dsimp only; rw [hmin]
    unfold H3Ctx.aD
    have hene : (c.e : ℝ) ≠ 0 := ne_of_gt c.he_pos
    have habne : c.abar ≠ 0 := ne_of_gt c.habar_pos
    have hD1ne : c.D + 1 ≠ 0 := by linarith [c.hD_pos]
    field_simp [hene, habne, hD1ne]; ring
  have hcw_le2 : c.cw ≤ 2 := by
    unfold H3Ctx.cw
    have : 0 ≤ c.β0 * (feR_z c.z + dRdA_z c.z) :=
      mul_nonneg (le_of_lt c.hβ0_pos) (add_nonneg (feR_z_nonneg c.hz_ge1) (dRdA_z_nonneg c.hz_ge1))
    linarith
  have haD_le_half : c.aD ≤ 1 / 2 := by linarith
  have hh0_gt_half : 1 / 2 < 1 - c.β0 * omR_z c.z := by
    have h1 : c.β0 * omR_z c.z ≤ 1 * (3 / 8) :=
      mul_le_mul (le_of_lt c.hβ0_lt1) (omR_z_le_3_8 c.hz_ge1) (omR_z_nonneg c.hz_ge1) zero_le_one
    linarith
  have hpos_rhs : 0 ≤ 2 * (1 - c.β0 * omR_z c.z) - 2 * aDlo + bBa := by linarith
  have hfac_le : max 0 (2 * c.h0 + (c.b / c.abar) * (c.B_term / (c.e : ℝ)) - c.saving / ((c.e : ℝ) * c.abar)) ≤
      2 * (1 - c.β0 * omR_z c.z) - 2 * aDlo + bBa := by
    rw [hsave_eq]; unfold H3Ctx.h0
    exact max_le hpos_rhs (by linarith)
  have h1 := mul_le_mul hfac_le hM hM_nn hpos_rhs
  linarith
private lemma D_mlin_ex_sound {c : H3Ctx} {uL x0D_hi dm_fb D_mlin_ex : Nat}
    (huL : toR uL ≤ c.u) (hx0D : c.x0 / c.D ≤ toR x0D_hi)
    (hfb_def : dm_fb = fdivHi S (Nat.mul 2 (Nat.add S uL)))
    (hD_def : D_mlin_ex =
      match Nat.ble (Nat.mul 2 x0D_hi) (Nat.add S (Nat.mul 2 uL)) with
      | true => 0
      | false =>
        match Nat.ble x0D_hi (Nat.add S uL) with
        | false => dm_fb
        | true =>
          letNN (fmulLo x0D_hi (Nat.add x0D_hi (Nat.add S uL))) fun den_ml =>
          match den_ml with
          | 0 => dm_fb
          | _ => nmin dm_fb (fdivHi (Nat.sub (Nat.mul 2 x0D_hi) (Nat.add S (Nat.mul 2 uL))) den_ml)) :
    c.D * max 0 (2 * c.x0 - (c.D + 2)) / (c.x0 * (c.x0 + (c.D + 1))) ≤ toR D_mlin_ex := by
  set X := c.x0 / c.D
  have hD_pos : 0 < c.D := c.hD_pos
  have hDne : c.D ≠ 0 := ne_of_gt hD_pos
  have hX_pos : 0 < X := div_pos (by linarith [c.hx0_gt1]) hD_pos
  have hrew : c.D * max 0 (2 * c.x0 - (c.D + 2)) / (c.x0 * (c.x0 + (c.D + 1))) =
      max 0 (2 * X - (1 + 2 * c.u)) / (X * (X + 1 + c.u)) := by
    have h1 : 2 * c.x0 - (c.D + 2) = c.D * (2 * X - (1 + 2 * c.u)) := by
      dsimp only [X]; unfold H3Ctx.u; field_simp [hDne]
    have hmax : max 0 (c.D * (2 * X - (1 + 2 * c.u))) = c.D * max 0 (2 * X - (1 + 2 * c.u)) := by
      rw [mul_max_of_nonneg _ _ (le_of_lt hD_pos), mul_zero]
    rw [h1, hmax]
    have hX1 : X + 1 + c.u = (c.x0 + (c.D + 1)) / c.D := by
      dsimp only [X]; unfold H3Ctx.u; field_simp [hDne]; ring
    rw [hX1]; dsimp only [X]
    have hx0ne : c.x0 ≠ 0 := by linarith [c.hx0_gt1]
    have hx0Dne : c.x0 + (c.D + 1) ≠ 0 := by linarith [c.hx0_gt1, hD_pos]
    field_simp [hDne, hx0ne, hx0Dne]
  rw [hrew]
  have hfb : max 0 (2 * X - (1 + 2 * c.u)) / (X * (X + 1 + c.u)) ≤ toR dm_fb := by
    rw [← hrew, hfb_def]
    have hmb := mlin_excess_bound hD_pos (by linarith [c.hx0_gt1]) c.hx0_le
    have h1 : c.D * max 0 (2 * c.x0 - (c.D + 2)) / (c.x0 * (c.x0 + (c.D + 1))) ≤ c.D / (2 * (c.D + 1)) := by
      have hassoc : c.D * max 0 (2 * c.x0 - (c.D + 2)) / (c.x0 * (c.x0 + (c.D + 1))) =
          c.D * (max 0 (2 * c.x0 - (c.D + 2)) / (c.x0 * (c.x0 + c.D + 1))) := by ring
      rw [hassoc]
      have hmul := mul_le_mul_of_nonneg_left hmb (le_of_lt hD_pos)
      linarith [show c.D * (1 / (2 * (c.D + 1))) = c.D / (2 * (c.D + 1)) by ring]
    have h2 : c.D / (2 * (c.D + 1)) = 1 / (2 * (1 + c.u)) := by
      unfold H3Ctx.u; have hD1ne : c.D + 1 ≠ 0 := by linarith
      field_simp [hDne, hD1ne]
    refine le_trans h1 ?_
    rw [h2]
    have hden_le : toR (Nat.mul 2 (Nat.add S uL)) ≤ 2 * (1 + c.u) := by
      rw [toR_mul_nat, toR_add, toR_S]; push_cast; linarith
    have hden_pos : 0 < Nat.mul 2 (Nat.add S uL) := by change 0 < 2 * (65536 + uL); omega
    exact fdivHi_sound zero_le_one (by rw [toR_S]) hden_le hden_pos
  rw [hD_def]
  cases hble1 : Nat.ble (Nat.mul 2 x0D_hi) (Nat.add S (Nat.mul 2 uL))
  · cases hble2 : Nat.ble x0D_hi (Nat.add S uL)
    · exact hfb
    · dsimp only
      rw [letNN_eq]
      generalize hden : fmulLo x0D_hi (Nat.add x0D_hi (Nat.add S uL)) = den_ml
      cases den_ml with
      | zero => exact hfb
      | succ d' =>
        rw [match_nat_pos, toR_nmin]; refine le_min hfb ?_
        have hx2_le : toR x0D_hi ≤ 1 + toR uL := by
          have := toR_mono (Nat.ble_eq.mp hble2); rwa [toR_add, toR_S] at this
        have hmono := mlin_ex_mono (toR_nonneg uL) huL hX_pos hx0D hx2_le
        refine le_trans hmono ?_
        have hlt : Nat.add S (Nat.mul 2 uL) < Nat.mul 2 x0D_hi := (ble_false_iff _ _).mp hble1
        have hsub : 2 * toR x0D_hi - (1 + 2 * toR uL) = toR (Nat.sub (Nat.mul 2 x0D_hi) (Nat.add S (Nat.mul 2 uL))) := by
          rw [toR_sub_eq (Nat.le_of_lt hlt), toR_mul_nat, toR_add, toR_S, toR_mul_nat]; push_cast; ring
        have hnum_nn : 0 ≤ 2 * toR x0D_hi - (1 + 2 * toR uL) := by rw [hsub]; exact toR_nonneg _
        rw [max_eq_right hnum_nn, hsub]
        have hden_le : toR (d' + 1) ≤ toR x0D_hi * (toR x0D_hi + 1 + toR uL) := by
          rw [← hden]
          have hadd : toR (Nat.add x0D_hi (Nat.add S uL)) = toR x0D_hi + 1 + toR uL := by
            rw [toR_add, toR_add, toR_S]; ring
          rw [← hadd]; exact toR_fmulLo_le _ _
        exact fdivHi_sound (toR_nonneg _) (le_refl _) hden_le (Nat.succ_pos d')
  · have hle : 2 * toR x0D_hi ≤ 1 + 2 * toR uL := by
      have := toR_mono (Nat.ble_eq.mp hble1)
      rw [toR_mul_nat, toR_add, toR_S, toR_mul_nat] at this; push_cast at this; linarith
    have hnonpos : 2 * X - (1 + 2 * c.u) ≤ 0 := by linarith
    rw [max_eq_left hnonpos, zero_div, toR_zero]
private lemma XB_combo_sound {c : H3Ctx} {wL uL uR bD_hi b2D_hi x0D_lo x0pS XB_hi rhoXB_hi : Nat}
    (hwL : toR wL ≤ c.w) (hwLS : Nat.mul 2 wL ≤ S)
    (huL : toR uL ≤ c.u) (huR : c.u ≤ toR uR)
    (hbD_hi : c.b / c.D ≤ toR bD_hi)
    (hb2D_hi : b2D_hi = fmulHi (Nat.sub S (Nat.mul 2 wL)) bD_hi)
    (hx0D : toR x0D_lo ≤ c.x0 / c.D)
    (hx0pS : x0pS = Nat.add x0D_lo (Nat.add S uL))
    (hXB_def : XB_hi = fdivHi (fmulHi (Nat.add S uR) b2D_hi) x0pS)
    (hrhoXB_def : rhoXB_hi = fdivHi (fmulHi (fmulHi (Nat.sub S (Nat.mul 2 wL)) (Nat.add S uR)) (Nat.sub S bD_hi)) x0pS) :
    c.XB ≤ toR XB_hi ∧
    c.XB * (c.z * feR_z c.z) + c.ρ * c.XB * (c.z * dRdA_z c.z) ≤
      toR XB_hi * (c.z * feR_z c.z) + toR rhoXB_hi * (c.z * dRdA_z c.z) := by
  have hx0pS_pos : 0 < x0pS := by rw [hx0pS]; change 0 < x0D_lo + (65536 + uL); omega
  have hden_le : toR x0pS ≤ c.x0 / c.D + (1 + c.u) := by
    rw [hx0pS, toR_add, toR_add, toR_S]; linarith
  have hden_pos : 0 < c.x0 / c.D + (1 + c.u) := lt_of_lt_of_le (toR_pos hx0pS_pos) hden_le
  have h1m2w : c.b2 / c.b ≤ toR (Nat.sub S (Nat.mul 2 wL)) := by
    rw [c.hb2_eq, sub_div, div_self (ne_of_gt c.hb_pos), toR_sub_eq hwLS, toR_S, toR_mul_nat]
    have : 2 / c.b = 2 * c.w := by unfold H3Ctx.w; ring
    push_cast; linarith
  have h1m2w_nn : 0 ≤ c.b2 / c.b := div_nonneg (le_of_lt c.hb2_pos) (le_of_lt c.hb_pos)
  have h1pu : 1 + c.u ≤ toR (Nat.add S uR) := by rw [toR_add, toR_S]; linarith
  have hXB_eq : c.XB = ((1 + c.u) * (c.b2 / c.b) / (c.x0 / c.D + (1 + c.u))) * (c.b / c.D) := by
    unfold H3Ctx.XB H3Ctx.u
    have hbne : c.b ≠ 0 := ne_of_gt c.hb_pos
    have hDne : c.D ≠ 0 := ne_of_gt c.hD_pos
    have hx0Dne : c.x0 + (c.D + 1) ≠ 0 := by linarith [c.hx0_gt1, c.hD_pos]
    have h1 : c.x0 / c.D + (1 + 1 / c.D) = (c.x0 + (c.D + 1)) / c.D := by field_simp [hDne]
    rw [h1]; field_simp [hbne, hDne, hx0Dne]
  have hρXB_eq : c.ρ * c.XB = ((1 + c.u) * (c.b2 / c.b) / (c.x0 / c.D + (1 + c.u))) * max 0 (1 - c.b / c.D) := by
    rw [hXB_eq]; unfold H3Ctx.ρ
    have hbne : c.b ≠ 0 := ne_of_gt c.hb_pos
    have hDne : c.D ≠ 0 := ne_of_gt c.hD_pos
    have h1 : max 0 (c.D - c.b) / c.b * (c.b / c.D) = max 0 (c.D - c.b) / c.D := by field_simp [hbne, hDne]
    have h2 : max 0 (c.D - c.b) / c.D = max 0 (1 - c.b / c.D) := by
      have hsub : (c.D - c.b) / c.D = 1 - c.b / c.D := by rw [sub_div, div_self hDne]
      rcases le_total c.D c.b with h | h
      · rw [max_eq_left (by linarith), zero_div, ← hsub, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt c.hD_pos))]
      · rw [max_eq_right (by linarith), ← hsub, max_eq_right (div_nonneg (by linarith) (le_of_lt c.hD_pos))]
    calc c.ρ * (((1 + c.u) * (c.b2 / c.b) / (c.x0 / c.D + (1 + c.u))) * (c.b / c.D))
        = ((1 + c.u) * (c.b2 / c.b) / (c.x0 / c.D + (1 + c.u))) * (max 0 (c.D - c.b) / c.b * (c.b / c.D)) := by unfold H3Ctx.ρ; ring
      _ = ((1 + c.u) * (c.b2 / c.b) / (c.x0 / c.D + (1 + c.u))) * max 0 (1 - c.b / c.D) := by rw [h1, h2]
  have hfac_le : (1 + c.u) * (c.b2 / c.b) / (c.x0 / c.D + (1 + c.u)) ≤
      toR (Nat.add S uR) * toR (Nat.sub S (Nat.mul 2 wL)) / toR x0pS := by
    have hnum : (1 + c.u) * (c.b2 / c.b) ≤ toR (Nat.add S uR) * toR (Nat.sub S (Nat.mul 2 wL)) :=
      mul_le_mul h1pu h1m2w h1m2w_nn (by linarith [c.hu_pos])
    exact le_trans (div_le_div_of_nonneg_right hnum (le_of_lt hden_pos))
      (div_le_div_of_nonneg_left (mul_nonneg (toR_nonneg _) (toR_nonneg _)) (toR_pos hx0pS_pos) hden_le)
  have hXB_hi : toR (Nat.add S uR) * toR (Nat.sub S (Nat.mul 2 wL)) / toR x0pS * toR bD_hi ≤ toR XB_hi := by
    rw [hXB_def, hb2D_hi]
    have h1 : toR (Nat.add S uR) * toR (Nat.sub S (Nat.mul 2 wL)) / toR x0pS * toR bD_hi =
        (toR (Nat.add S uR) * (toR (Nat.sub S (Nat.mul 2 wL)) * toR bD_hi)) / toR x0pS := by ring
    rw [h1]
    have hnum : toR (Nat.add S uR) * (toR (Nat.sub S (Nat.mul 2 wL)) * toR bD_hi) ≤
        toR (fmulHi (Nat.add S uR) (fmulHi (Nat.sub S (Nat.mul 2 wL)) bD_hi)) :=
      fmulHi_sound (toR_nonneg _) (le_refl _) (mul_nonneg (toR_nonneg _) (toR_nonneg _)) (toR_le_fmulHi _ _)
    exact fdivHi_sound (mul_nonneg (toR_nonneg _) (mul_nonneg (toR_nonneg _) (toR_nonneg _))) hnum (le_refl _) hx0pS_pos
  have hrhoXB_hi : toR (Nat.add S uR) * toR (Nat.sub S (Nat.mul 2 wL)) / toR x0pS * max 0 (1 - toR bD_hi) ≤ toR rhoXB_hi := by
    rw [hrhoXB_def]
    have hmax : max 0 (1 - toR bD_hi) = toR (Nat.sub S bD_hi) := by rw [toR_sub_eq_max, toR_S]
    rw [hmax]
    have h1 : toR (Nat.add S uR) * toR (Nat.sub S (Nat.mul 2 wL)) / toR x0pS * toR (Nat.sub S bD_hi) =
        ((toR (Nat.sub S (Nat.mul 2 wL)) * toR (Nat.add S uR)) * toR (Nat.sub S bD_hi)) / toR x0pS := by ring
    rw [h1]
    have hnum : (toR (Nat.sub S (Nat.mul 2 wL)) * toR (Nat.add S uR)) * toR (Nat.sub S bD_hi) ≤
        toR (fmulHi (fmulHi (Nat.sub S (Nat.mul 2 wL)) (Nat.add S uR)) (Nat.sub S bD_hi)) :=
      fmulHi_sound (mul_nonneg (toR_nonneg _) (toR_nonneg _)) (toR_le_fmulHi _ _) (toR_nonneg _) (le_refl _)
    exact fdivHi_sound (mul_nonneg (mul_nonneg (toR_nonneg _) (toR_nonneg _)) (toR_nonneg _)) hnum (le_refl _) hx0pS_pos
  constructor
  · rw [hXB_eq]
    have hfac_nn : 0 ≤ (1 + c.u) * (c.b2 / c.b) / (c.x0 / c.D + (1 + c.u)) := by
      have := c.hu_pos; positivity
    exact le_trans (mul_le_mul hfac_le hbD_hi (div_nonneg (le_of_lt c.hb_pos) (le_of_lt c.hD_pos))
      (le_trans hfac_nn hfac_le)) hXB_hi
  · rw [hρXB_eq, hXB_eq]
    set F := (1 + c.u) * (c.b2 / c.b) / (c.x0 / c.D + (1 + c.u))
    set Fhi := toR (Nat.add S uR) * toR (Nat.sub S (Nat.mul 2 wL)) / toR x0pS
    have hF_nn : 0 ≤ F := by dsimp only [F]; have := c.hu_pos; positivity
    have hFhi_nn : 0 ≤ Fhi := le_trans hF_nn hfac_le
    have hmono := xb_mono_bD hbD_hi c.hz_ge1
    have hsum_nn : 0 ≤ toR bD_hi * (c.z * feR_z c.z) + max 0 (1 - toR bD_hi) * (c.z * dRdA_z c.z) := by
      have := c.hz_ge1; have := feR_z_nonneg c.hz_ge1; have := dRdA_z_nonneg c.hz_ge1; have := toR_nonneg bD_hi
      positivity
    have h1 : F * (c.b / c.D) * (c.z * feR_z c.z) + F * max 0 (1 - c.b / c.D) * (c.z * dRdA_z c.z) =
        F * (c.b / c.D * (c.z * feR_z c.z) + max 0 (1 - c.b / c.D) * (c.z * dRdA_z c.z)) := by ring
    rw [h1]
    have h2 := mul_le_mul hfac_le hmono
      (by have := c.hz_ge1; have := feR_z_nonneg c.hz_ge1; have := dRdA_z_nonneg c.hz_ge1
          have := div_nonneg (le_of_lt c.hb_pos) (le_of_lt c.hD_pos); positivity) hFhi_nn
    have h3 : Fhi * (toR bD_hi * (c.z * feR_z c.z) + max 0 (1 - toR bD_hi) * (c.z * dRdA_z c.z)) =
        (Fhi * toR bD_hi) * (c.z * feR_z c.z) + (Fhi * max 0 (1 - toR bD_hi)) * (c.z * dRdA_z c.z) := by ring
    have h4 := mul_le_mul_of_nonneg_right hXB_hi (mul_nonneg (show 0 ≤ c.z by linarith [c.hz_ge1]) (feR_z_nonneg c.hz_ge1))
    have h5 := mul_le_mul_of_nonneg_right hrhoXB_hi (mul_nonneg (show 0 ≤ c.z by linarith [c.hz_ge1]) (dRdA_z_nonneg c.hz_ge1))
    linarith
private lemma bBa_ub_sound {c : H3Ctx}
    {omR_hi zdA5_hi wL wR yL yR b1_b_lo tD_hi abD_hi y_lo_lb ell_hi b_ydiff_base bBa_lin K_hi bBa_ub : Nat} {zL : ℝ}
    (hz1 : 1 ≤ zL) (hzL : zL ≤ c.z) (homR : omR_z zL ≤ toR omR_hi) (hzdA5 : zL * dRdA_z zL / 5 ≤ toR zdA5_hi)
    (hwR_le : wR ≤ WMAX) (hyLR : yL ≤ yR) (hyRS : yR ≤ S)
    (hwL : toR wL ≤ c.w) (hwR : c.w ≤ toR wR) (hyL : toR yL ≤ c.y) (hyR : c.y ≤ toR yR)
    (hb1_def : b1_b_lo = Nat.sub S wR)
    (htD : c.t * c.u ≤ toR tD_hi) (habD : c.abar / c.D ≤ toR abD_hi)
    (hy_lo_def : y_lo_lb = fdivLo (Nat.sub yL wR) b1_b_lo)
    (hell_def : ell_hi = Nat.add zdA5_hi (fdivHi (Nat.mul 16 omR_hi)
      (fmulLo (Nat.add (Nat.mul 16 yL) S) (Nat.add (Nat.mul 16 y_lo_lb) S))))
    (hby_def : b_ydiff_base = fdivHi (Nat.sub S yL) b1_b_lo)
    (hlin0 : wL = 0 → bBa_lin = fmulHi ell_hi b_ydiff_base)
    (hlinS : ∀ wL', wL = wL' + 1 → bBa_lin =
      letNN (fdivHi yR (wL' + 1)) fun by_hi =>
      letNN (nmin by_hi b_ydiff_base) fun b_ydiff_hi =>
      nmin (fmulHi by_hi (fmulHi (fdivHi (Nat.mul 16 S) (Nat.add (Nat.mul 16 yL) S)) omR_hi))
           (fmulHi ell_hi b_ydiff_hi))
    (hK_def : K_hi = fdivHi (fmulHi tD_hi ell_hi) b1_b_lo)
    (hbBa_def : bBa_ub = match (generalizing := false) nlt K_hi (Nat.mul 2 S) with
      | false => bBa_lin
      | true =>
        letNN (Nat.mul 4 (fmulLo (fmulLo b1_b_lo b1_b_lo) (Nat.sub (Nat.mul 2 S) K_hi))) fun qden =>
        match qden with
        | 0 => bBa_lin
        | _ => nmin bBa_lin (fdivHi (fmulHi abD_hi (fmulHi tD_hi (fmulHi ell_hi ell_hi))) qden)) :
    (c.b / c.abar) * (c.B_term / (c.e : ℝ)) ≤ toR bBa_ub := by
  have hb1_pos_nat : 0 < b1_b_lo := by rw [hb1_def]; unfold S WMAX at *; change 0 < 65536 - wR; omega
  have hwRS : wR ≤ S := by unfold S WMAX at *; omega
  have hb1_le : toR b1_b_lo ≤ c.b1 / c.b := by
    rw [hb1_def, c.hb1_eq, sub_div, div_self (ne_of_gt c.hb_pos), toR_sub_eq hwRS, toR_S]
    change 1 - toR wR ≤ 1 - c.w; linarith
  have hy_lo_lb_le : toR y_lo_lb ≤ c.y_lo := by
    rw [hy_lo_def]; unfold H3Ctx.y_lo
    rcases le_or_gt yL wR with hle | hlt
    · have h0 : Nat.sub yL wR = 0 := Nat.sub_eq_zero_of_le hle
      rw [h0]; unfold fdivLo; change toR (0 * S / b1_b_lo) ≤ _; simp [toR_zero]
    · refine le_trans ?_ (le_max_right _ _)
      have hrew : (c.b * c.y - 1) / c.b1 = (c.y - c.w) / (c.b1 / c.b) := by
        unfold H3Ctx.w; have hbne : c.b ≠ 0 := ne_of_gt c.hb_pos; have hb1ne : c.b1 ≠ 0 := ne_of_gt c.hb1_pos
        field_simp [hbne, hb1ne]
      rw [hrew]
      have hdec : (toR yL - toR wR) / (1 - toR wR) ≤ (c.y - c.w) / (c.b1 / c.b) := by
        have h1mw : c.b1 / c.b = 1 - c.w := by
          rw [c.hb1_eq, sub_div, div_self (ne_of_gt c.hb_pos)]; rfl
        have h1mwR : 0 < 1 - toR wR := by
          have := toR_pos hb1_pos_nat; rwa [hb1_def, toR_sub_eq hwRS, toR_S] at this
        rw [h1mw, div_le_div_iff₀ h1mwR (by linarith [c.hw_le])]
        have hyL1 : toR yL ≤ 1 := by have := toR_mono (le_trans hyLR hyRS); rwa [toR_S] at this
        have hid : (c.y - c.w) * (1 - toR wR) - (toR yL - toR wR) * (1 - c.w) =
            (c.y - toR yL) * (1 - toR wR) + (toR wR - c.w) * (1 - toR yL) := by ring
        nlinarith
      refine le_trans ?_ hdec
      have hnum' : toR (Nat.sub yL wR) = toR yL - toR wR := toR_sub_eq (Nat.le_of_lt hlt)
      have hden' : toR b1_b_lo = 1 - toR wR := by rw [hb1_def, toR_sub_eq hwRS, toR_S]
      rw [← hnum', ← hden']; exact toR_fdivLo_le _ _
  have hLy_eq : c.L_y / (c.e : ℝ) =
      c.z * dRdA_z c.z / 5 + 16 * omR_z c.z / ((16 * c.y + 1) * (16 * c.y_lo + 1)) := by
    unfold H3Ctx.L_y
    rw [c.hA0_eq, dRdA_eq_dRdA_z c.he_pos c.hz_ge1]
    have hsr := e_sub_srR_div_e c.he_pos c.hz_ge1
    have hene : (c.e : ℝ) ≠ 0 := ne_of_gt c.he_pos
    have hy_lo_nn : 0 ≤ c.y_lo := le_max_left _ _
    have hdne : (16 * c.y + 1) * (16 * c.y_lo + 1) ≠ 0 := ne_of_gt (mul_pos (by linarith [c.hy_pos]) (by linarith))
    have h1 : (c.e : ℝ) - srR (c.z * (c.e : ℝ)) (c.e : ℝ) = (c.e : ℝ) * omR_z c.z := by
      rw [div_eq_iff hene] at hsr; linarith
    rw [h1]; field_simp [hene, hdne]
  have hell : c.L_y / (c.e : ℝ) ≤ toR ell_hi := by
    rw [hLy_eq, hell_def, toR_add]
    have ht1 : c.z * dRdA_z c.z / 5 ≤ toR zdA5_hi :=
      le_trans (div_le_div_of_nonneg_right (zdRdA_z_anti hz1 hzL) (by norm_num)) hzdA5
    have ht2 : 16 * omR_z c.z / ((16 * c.y + 1) * (16 * c.y_lo + 1)) ≤
        toR (fdivHi (Nat.mul 16 omR_hi) (fmulLo (Nat.add (Nat.mul 16 yL) S) (Nat.add (Nat.mul 16 y_lo_lb) S))) := by
      have hnum : 16 * omR_z c.z ≤ toR (Nat.mul 16 omR_hi) := by
        rw [toR_mul_nat]; push_cast; linarith [omR_z_anti hz1 hzL]
      have hden_le : toR (fmulLo (Nat.add (Nat.mul 16 yL) S) (Nat.add (Nat.mul 16 y_lo_lb) S)) ≤
          (16 * c.y + 1) * (16 * c.y_lo + 1) := by
        have ha : toR (Nat.add (Nat.mul 16 yL) S) ≤ 16 * c.y + 1 := by
          rw [toR_add, toR_mul_nat, toR_S]; push_cast; linarith
        have hb : toR (Nat.add (Nat.mul 16 y_lo_lb) S) ≤ 16 * c.y_lo + 1 := by
          rw [toR_add, toR_mul_nat, toR_S]; push_cast; linarith
        exact fmulLo_sound ha hb
      have hden_pos : 0 < fmulLo (Nat.add (Nat.mul 16 yL) S) (Nat.add (Nat.mul 16 y_lo_lb) S) := by
        unfold fmulLo S; change 0 < ((16 * yL + 65536) * (16 * y_lo_lb + 65536)) / 65536
        have hge : 65536 * 65536 ≤ (16 * yL + 65536) * (16 * y_lo_lb + 65536) :=
          Nat.mul_le_mul (Nat.le_add_left 65536 _) (Nat.le_add_left 65536 _)
        exact Nat.div_pos (le_trans (by decide) hge) (by norm_num)
      exact fdivHi_sound (mul_nonneg (by norm_num) (omR_z_nonneg c.hz_ge1)) hnum hden_le hden_pos
    linarith
  have hLy_nn : 0 ≤ c.L_y / (c.e : ℝ) := by
    rw [hLy_eq]
    have hy_lo_nn : 0 ≤ c.y_lo := le_max_left _ _
    exact add_nonneg
      (div_nonneg (mul_nonneg (by linarith [c.hz_ge1]) (dRdA_z_nonneg c.hz_ge1)) (by norm_num))
      (div_nonneg (mul_nonneg (by norm_num) (omR_z_nonneg c.hz_ge1))
        (mul_nonneg (by linarith [c.hy_pos]) (by linarith)))
  have hB_le_M0t : (c.b / c.abar) * (c.B_term / (c.e : ℝ)) ≤ c.b * (c.M0t / (c.e : ℝ)) := by
    have hle : c.B_term ≤ c.abar * c.M0t := by
      unfold H3Ctx.B_term; split_ifs
      · exact min_le_left _ _
      · exact le_refl _
    have h1 : (c.b / c.abar) * (c.B_term / (c.e : ℝ)) ≤ (c.b / c.abar) * ((c.abar * c.M0t) / (c.e : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle (le_of_lt c.he_pos))
        (div_nonneg (le_of_lt c.hb_pos) (le_of_lt c.habar_pos))
    have h2 : (c.b / c.abar) * ((c.abar * c.M0t) / (c.e : ℝ)) = c.b * (c.M0t / (c.e : ℝ)) := by
      have habne : c.abar ≠ 0 := ne_of_gt c.habar_pos; field_simp [habne]
    linarith
  have hydiff_nn : 0 ≤ c.y - c.y_lo := by
    unfold H3Ctx.y_lo; rw [sub_nonneg]; refine max_le (le_of_lt c.hy_pos) ?_
    rw [div_le_iff₀ c.hb1_pos, c.hb1_eq]; nlinarith [c.hy_lt1]
  have hb_ydiff_base : c.b * (c.y - c.y_lo) ≤ toR b_ydiff_base := by
    rw [hby_def]
    have h1 : c.y - c.y_lo ≤ (1 - c.y) / c.b1 := by
      have hge : (c.b * c.y - 1) / c.b1 ≤ c.y_lo := le_max_right _ _
      have hsub : c.y - (c.b * c.y - 1) / c.b1 = (1 - c.y) / c.b1 := by
        have hb1ne : c.b1 ≠ 0 := ne_of_gt c.hb1_pos; rw [c.hb1_eq] at hb1ne ⊢
        field_simp [hb1ne]; ring
      linarith
    have h2 : c.b * (c.y - c.y_lo) ≤ (1 - c.y) / (c.b1 / c.b) := by
      have hrew : c.b * ((1 - c.y) / c.b1) = (1 - c.y) / (c.b1 / c.b) := by
        have hbne : c.b ≠ 0 := ne_of_gt c.hb_pos; have hb1ne : c.b1 ≠ 0 := ne_of_gt c.hb1_pos
        field_simp [hbne, hb1ne]
      rw [← hrew]; exact mul_le_mul_of_nonneg_left h1 (le_of_lt c.hb_pos)
    refine le_trans h2 ?_
    have hnum : 1 - c.y ≤ toR (Nat.sub S yL) := by rw [toR_sub_eq (le_trans hyLR hyRS), toR_S]; linarith
    exact fdivHi_sound (by linarith [c.hy_lt1]) hnum hb1_le hb1_pos_nat
  have hM0t_lin : c.b * (c.M0t / (c.e : ℝ)) ≤ (c.L_y / (c.e : ℝ)) * (c.b * (c.y - c.y_lo)) := by
    have h1 : c.M0t ≤ c.L_y * (c.y - c.y_lo) := min_le_right _ _
    have h2 : c.b * (c.M0t / (c.e : ℝ)) ≤ c.b * ((c.L_y * (c.y - c.y_lo)) / (c.e : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (le_of_lt c.he_pos)) (le_of_lt c.hb_pos)
    linarith [show c.b * ((c.L_y * (c.y - c.y_lo)) / (c.e : ℝ)) = (c.L_y / (c.e : ℝ)) * (c.b * (c.y - c.y_lo)) by ring]
  have hlin : (c.b / c.abar) * (c.B_term / (c.e : ℝ)) ≤ toR bBa_lin := by
    refine le_trans hB_le_M0t ?_
    cases wL with
    | zero =>
      rw [hlin0 rfl]
      exact le_trans hM0t_lin (fmulHi_sound hLy_nn hell (mul_nonneg (le_of_lt c.hb_pos) hydiff_nn) hb_ydiff_base)
    | succ wL' =>
      rw [hlinS wL' rfl]; simp only [letNN_eq, toR_nmin]
      have hby : c.b * c.y ≤ toR (fdivHi yR (wL' + 1)) := by
        have hrew : c.b * c.y = c.y / c.w := by unfold H3Ctx.w; rw [one_div, div_inv_eq_mul, mul_comm]
        rw [hrew]; exact fdivHi_sound (le_of_lt c.hy_pos) hyR hwL (Nat.succ_pos wL')
      refine le_min ?_ ?_
      · have hM0 : c.M0t / (c.e : ℝ) ≤ c.β0 * omR_z c.z := by
          have h1 : c.M0t ≤ (c.e : ℝ) - c.H0 := min_le_left _ _
          have h2 : ((c.e : ℝ) - c.H0) / (c.e : ℝ) = c.β0 * omR_z c.z := by
            rw [c.hH0_eq]; unfold H3Ctx.h0; have hene : (c.e : ℝ) ≠ 0 := ne_of_gt c.he_pos
            field_simp [hene]; ring
          rw [← h2]; exact div_le_div_of_nonneg_right h1 (le_of_lt c.he_pos)
        have h3 : c.b * (c.M0t / (c.e : ℝ)) ≤ (c.b * c.y) * (16 / (16 * c.y + 1) * omR_z c.z) := by
          have hmul := mul_le_mul_of_nonneg_left hM0 (le_of_lt c.hb_pos)
          have hrew : c.b * (c.β0 * omR_z c.z) = (c.b * c.y) * (16 / (16 * c.y + 1) * omR_z c.z) := by
            unfold H3Ctx.β0; ring
          linarith
        refine le_trans h3 ?_
        have h16 : 16 / (16 * c.y + 1) ≤ toR (fdivHi (Nat.mul 16 S) (Nat.add (Nat.mul 16 yL) S)) := by
          have hnum : (16 : ℝ) ≤ toR (Nat.mul 16 S) := by rw [toR_mul_nat, toR_S]; norm_num
          have hden : toR (Nat.add (Nat.mul 16 yL) S) ≤ 16 * c.y + 1 := by
            rw [toR_add, toR_mul_nat, toR_S]; push_cast; linarith
          exact fdivHi_sound (by norm_num) hnum hden (by change 0 < 16 * yL + 65536; omega)
        have h16om : 16 / (16 * c.y + 1) * omR_z c.z ≤
            toR (fmulHi (fdivHi (Nat.mul 16 S) (Nat.add (Nat.mul 16 yL) S)) omR_hi) :=
          fmulHi_sound (div_nonneg (by norm_num) (by linarith [c.hy_pos])) h16 (omR_z_nonneg c.hz_ge1)
            (le_trans (omR_z_anti hz1 hzL) homR)
        exact fmulHi_sound (mul_nonneg (le_of_lt c.hb_pos) (le_of_lt c.hy_pos)) hby
          (mul_nonneg (div_nonneg (by norm_num) (by linarith [c.hy_pos])) (omR_z_nonneg c.hz_ge1)) h16om
      · refine le_trans hM0t_lin ?_
        have hbd : c.b * (c.y - c.y_lo) ≤ toR (nmin (fdivHi yR (wL' + 1)) b_ydiff_base) := by
          rw [toR_nmin]; refine le_min ?_ hb_ydiff_base
          have : 0 ≤ c.y_lo := le_max_left _ _
          have : c.b * (c.y - c.y_lo) ≤ c.b * c.y := by nlinarith [c.hb_pos]
          linarith
        exact fmulHi_sound hLy_nn hell (mul_nonneg (le_of_lt c.hb_pos) hydiff_nn) hbd
  rw [hbBa_def]
  cases hnlt : nlt K_hi (Nat.mul 2 S)
  · exact hlin
  · dsimp only; rw [letNN_eq]
    generalize hqd : Nat.mul 4 (fmulLo (fmulLo b1_b_lo b1_b_lo) (Nat.sub (Nat.mul 2 S) K_hi)) = qden
    cases qden with
    | zero => exact hlin
    | succ q' =>
      rw [match_nat_pos, toR_nmin]; refine le_min hlin ?_
      have hK_eq : c.K = (c.t * c.u) * (c.L_y / (c.e : ℝ)) / (c.b1 / c.b) := by
        unfold H3Ctx.K H3Ctx.t H3Ctx.u
        have hbne : c.b ≠ 0 := ne_of_gt c.hb_pos
        have hb1ne : c.b1 ≠ 0 := ne_of_gt c.hb1_pos
        have hDne : c.D ≠ 0 := ne_of_gt c.hD_pos
        have hene : (c.e : ℝ) ≠ 0 := ne_of_gt c.he_pos
        field_simp [hbne, hb1ne, hDne, hene]
      have hK_le : c.K ≤ toR K_hi := by
        rw [hK_eq, hK_def]
        have hnum : (c.t * c.u) * (c.L_y / (c.e : ℝ)) ≤ toR (fmulHi tD_hi ell_hi) :=
          fmulHi_sound (mul_nonneg (le_of_lt c.ht_pos) (le_of_lt c.hu_pos)) htD hLy_nn hell
        exact fdivHi_sound (mul_nonneg (mul_nonneg (le_of_lt c.ht_pos) (le_of_lt c.hu_pos)) hLy_nn)
          hnum hb1_le hb1_pos_nat
      have hK_lt2_nat : K_hi < Nat.mul 2 S := (nlt_iff _ _).mp hnlt
      have hK_lt2 : c.K < 2 := by
        have h1 : toR K_hi < 2 := by
          have hlt : toR K_hi < toR (Nat.mul 2 S) := by
            unfold toR; exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hK_lt2_nat) (by norm_num)
          rw [toR_mul_nat, toR_S] at hlt; norm_num at hlt; exact hlt
        linarith
      have hBq : (c.b / c.abar) * (c.B_term / (c.e : ℝ)) ≤
          ((c.abar / c.D) * ((c.t * c.u) * (c.L_y / (c.e : ℝ)) ^ 2)) / (4 * ((c.b1 / c.b) ^ 2 * (2 - c.K))) := by
        have hle : c.B_term ≤ (c.abar * c.K) ^ 2 / (4 * (2 - c.K)) := by
          unfold H3Ctx.B_term; rw [if_pos hK_lt2]; exact min_le_right _ _
        have h1 : (c.b / c.abar) * (c.B_term / (c.e : ℝ)) ≤
            (c.b / c.abar) * (((c.abar * c.K) ^ 2 / (4 * (2 - c.K))) / (c.e : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle (le_of_lt c.he_pos))
            (div_nonneg (le_of_lt c.hb_pos) (le_of_lt c.habar_pos))
        have h2 : (c.b / c.abar) * (((c.abar * c.K) ^ 2 / (4 * (2 - c.K))) / (c.e : ℝ)) =
            ((c.abar / c.D) * ((c.t * c.u) * (c.L_y / (c.e : ℝ)) ^ 2)) / (4 * ((c.b1 / c.b) ^ 2 * (2 - c.K))) := by
          unfold H3Ctx.K H3Ctx.t H3Ctx.u
          have hbne : c.b ≠ 0 := ne_of_gt c.hb_pos
          have hb1ne : c.b1 ≠ 0 := ne_of_gt c.hb1_pos
          have hDne : c.D ≠ 0 := ne_of_gt c.hD_pos
          have hene : (c.e : ℝ) ≠ 0 := ne_of_gt c.he_pos
          have habne : c.abar ≠ 0 := ne_of_gt c.habar_pos
          have h2Kne : 2 - c.L_y / (c.D * c.b1) ≠ 0 := by unfold H3Ctx.K at hK_lt2; linarith
          field_simp [hbne, hb1ne, hDne, hene, habne, h2Kne]
        linarith
      refine le_trans hBq ?_
      have hnum : (c.abar / c.D) * ((c.t * c.u) * (c.L_y / (c.e : ℝ)) ^ 2) ≤
          toR (fmulHi abD_hi (fmulHi tD_hi (fmulHi ell_hi ell_hi))) := by
        have hsq : (c.L_y / (c.e : ℝ)) ^ 2 ≤ toR (fmulHi ell_hi ell_hi) := by
          rw [sq]; exact fmulHi_sound hLy_nn hell hLy_nn hell
        have htl : (c.t * c.u) * (c.L_y / (c.e : ℝ)) ^ 2 ≤ toR (fmulHi tD_hi (fmulHi ell_hi ell_hi)) :=
          fmulHi_sound (mul_nonneg (le_of_lt c.ht_pos) (le_of_lt c.hu_pos)) htD (sq_nonneg _) hsq
        exact fmulHi_sound (div_nonneg (le_of_lt c.habar_pos) (le_of_lt c.hD_pos)) habD
          (mul_nonneg (mul_nonneg (le_of_lt c.ht_pos) (le_of_lt c.hu_pos)) (sq_nonneg _)) htl
      have hden : toR (q' + 1) ≤ 4 * ((c.b1 / c.b) ^ 2 * (2 - c.K)) := by
        rw [← hqd, toR_mul_nat]; push_cast
        have hsq : toR (fmulLo b1_b_lo b1_b_lo) ≤ (c.b1 / c.b) ^ 2 := by
          rw [sq]; exact fmulLo_sound hb1_le hb1_le
        have h2K : toR (Nat.sub (Nat.mul 2 S) K_hi) ≤ 2 - c.K := by
          rw [toR_sub_eq (Nat.le_of_lt hK_lt2_nat), toR_mul_nat, toR_S]; push_cast; linarith
        have hprod := fmulLo_sound hsq h2K
        linarith
      exact fdivHi_sound (mul_nonneg (div_nonneg (le_of_lt c.habar_pos) (le_of_lt c.hD_pos))
        (mul_nonneg (mul_nonneg (le_of_lt c.ht_pos) (le_of_lt c.hu_pos)) (sq_nonneg _)))
        hnum hden (Nat.succ_pos q')
private lemma Q0_bounds_sound {c : H3Ctx} {isE : Bool}
    {wL yR t_hi_abs h0m_lo b0_x0m1 rhob0_x0m1 dmu_x0_hi XB_hi rhoXB_hi betaR
     five_p_y c1b c2b qz qc qfz qfc qdz qdc : Nat}
    (hwL : toR wL ≤ c.w) (hyR : c.y ≤ toR yR)
    (ht_hi : isE = true → c.t ≤ toR t_hi_abs)
    (hh0m : toR h0m_lo ≤ c.h0)
    (hb0m1 : c.β0 / (c.x0 - 1) ≤ toR b0_x0m1)
    (hrhob0m1 : c.ρ * (c.β0 / (c.x0 - 1)) ≤ toR rhob0_x0m1)
    (hdmu_x0 : c.dmu / c.μ0 ≤ toR dmu_x0_hi)
    (hXB : c.XB ≤ toR XB_hi)
    (hXB_combo : c.XB * (c.z * feR_z c.z) + c.ρ * c.XB * (c.z * dRdA_z c.z) ≤
      toR XB_hi * (c.z * feR_z c.z) + toR rhoXB_hi * (c.z * dRdA_z c.z))
    (hbetaR : c.β0 ≤ toR betaR)
    (h5py_def : five_p_y = Nat.div (Nat.add (Nat.add (Nat.mul 5 S) yR) 4) 5)
    (ht_defs : isE = true → c1b = fmulHi t_hi_abs b0_x0m1 ∧
      c2b = fmulHi t_hi_abs (fmulHi (Nat.add S dmu_x0_hi) (fmulHi XB_hi betaR)) ∧
      qz = fmulHi five_p_y (Nat.add c1b c2b) ∧ qc = fmulLo h0m_lo c1b)
    (hf_defs : isE = false →
      qfz = fmulHi five_p_y (Nat.add b0_x0m1 (fmulHi (Nat.add S dmu_x0_hi) (fmulHi XB_hi betaR))) ∧
      qfc = fmulLo h0m_lo b0_x0m1 ∧
      qdz = fmulHi five_p_y (Nat.add rhob0_x0m1 (fmulHi (Nat.add S dmu_x0_hi) (fmulHi rhoXB_hi betaR))) ∧
      qdc = fmulLo h0m_lo rhob0_x0m1) :
    let subR := if isE then toR qz * (c.z * omR_z c.z) else toR qfz * (c.z * feR_z c.z) + toR qdz * (c.z * dRdA_z c.z)
    let addR := if isE then toR qc * omR_z c.z else toR qfc * feR_z c.z + toR qdc * dRdA_z c.z
    c.h0 - subR + addR ≤ c.Q0_lb / ((c.e : ℝ) * c.b) ∧
    (1 + toR wL) * c.h0 - subR + addR ≤ (c.H0 + c.Q0_lb) / ((c.e : ℝ) * c.b) := by
  dsimp only
  have h5py : (5 + c.y) / 5 ≤ toR five_p_y := by
    rw [h5py_def]
    have hnum : 5 + c.y ≤ toR (Nat.add (Nat.mul 5 S) yR) := by
      rw [toR_add, toR_mul_nat, toR_S]; push_cast; linarith
    exact toR_div_ceil_const (c := 5) (by norm_num) hnum
  have hr0_ge_h0 : 0 ≤ (c.r0 : ℝ) / (c.e : ℝ) - c.h0 := by
    rw [c.hr0_div_e]
    have h1 : 1 ≤ (5 + c.y) / 5 := by linarith [c.hy_pos]
    have h2 : 1 ≤ (5 + c.y) / 5 * c.z := by nlinarith [c.hz_ge1]
    linarith [c.hh0_le1]
  have h1pdmu : 1 + c.dmu / c.μ0 ≤ toR (Nat.add S dmu_x0_hi) := by rw [toR_add, toR_S]; linarith
  have h1pdmu_nn : 0 ≤ 1 + c.dmu / c.μ0 := by
    have hμ0_pos : 0 < c.μ0 := by
      have : c.μ0 = c.b * c.x0 := by unfold H3Ctx.x0; rw [mul_div_cancel₀ _ (ne_of_gt c.hb_pos)]
      rw [this]; exact mul_pos c.hb_pos (by linarith [c.hx0_gt1])
    exact add_nonneg zero_le_one (div_nonneg c.dmu_nonneg (le_of_lt hμ0_pos))
  have hXB_nn : 0 ≤ c.XB := by
    unfold H3Ctx.XB
    exact div_nonneg (mul_nonneg (by linarith [c.hD_pos]) (le_of_lt c.hb2_pos))
      (mul_nonneg (le_of_lt c.hD_pos) (by linarith [c.hx0_gt1, c.hD_pos]))
  have hz_nn : 0 ≤ c.z := by linarith [c.hz_ge1]
  have h1 : c.h0 - (if isE then toR qz * (c.z * omR_z c.z) else toR qfz * (c.z * feR_z c.z) + toR qdz * (c.z * dRdA_z c.z)) +
      (if isE then toR qc * omR_z c.z else toR qfc * feR_z c.z + toR qdc * dRdA_z c.z) ≤ c.Q0_lb / ((c.e : ℝ) * c.b) := by
    rw [c.Q0_div_eb, c.hr0_div_e]
    cases isE
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hqfz_def, hqfc_def, hqdz_def, hqdc_def⟩ := hf_defs rfl
      rw [hqfz_def, hqfc_def, hqdz_def, hqdc_def]
      have hX1 : (c.dmu / c.b) / (c.x0 - 1) ≤ toR b0_x0m1 * feR_z c.z + toR rhob0_x0m1 * dRdA_z c.z := by
        have ha := div_le_div_of_nonneg_right c.dmu_le_U (by linarith [c.hx0_gt1] : 0 ≤ c.x0 - 1)
        have h2 : c.β0 * (feR_z c.z + c.ρ * dRdA_z c.z) / (c.x0 - 1) =
            (c.β0 / (c.x0 - 1)) * feR_z c.z + (c.ρ * (c.β0 / (c.x0 - 1))) * dRdA_z c.z := by ring
        have h3 := mul_le_mul_of_nonneg_right hb0m1 (feR_z_nonneg c.hz_ge1)
        have h4 := mul_le_mul_of_nonneg_right hrhob0m1 (dRdA_z_nonneg c.hz_ge1)
        linarith
      have ht1 := mul_le_mul_of_nonneg_left hX1 (show 0 ≤ (5 + c.y) / 5 * c.z - c.h0 by rwa [c.hr0_div_e] at hr0_ge_h0)
      have hadd1 : toR (fmulLo h0m_lo b0_x0m1) * feR_z c.z + toR (fmulLo h0m_lo rhob0_x0m1) * dRdA_z c.z ≤
          c.h0 * (toR b0_x0m1 * feR_z c.z + toR rhob0_x0m1 * dRdA_z c.z) := by
        have ha := mul_le_mul_of_nonneg_right (fmulLo_sound hh0m (le_refl (toR b0_x0m1))) (feR_z_nonneg c.hz_ge1)
        have hb := mul_le_mul_of_nonneg_right (fmulLo_sound hh0m (le_refl (toR rhob0_x0m1))) (dRdA_z_nonneg c.hz_ge1)
        linarith only [ha, hb]
      have hX2 : (1 + c.dmu / c.μ0) * ((c.dmu / c.b) * c.XB) * c.z ≤
          toR (fmulHi (Nat.add S dmu_x0_hi) (fmulHi XB_hi betaR)) * (c.z * feR_z c.z) +
          toR (fmulHi (Nat.add S dmu_x0_hi) (fmulHi rhoXB_hi betaR)) * (c.z * dRdA_z c.z) := by
        have ha1 : (c.dmu / c.b) * c.XB * c.z ≤ c.β0 * (c.XB * (c.z * feR_z c.z) + c.ρ * c.XB * (c.z * dRdA_z c.z)) := by
          have := mul_le_mul_of_nonneg_right c.dmu_le_U (mul_nonneg hXB_nn hz_nn); linarith
        have h2 := mul_le_mul_of_nonneg_left hXB_combo (le_of_lt c.hβ0_pos)
        have h3 := mul_le_mul_of_nonneg_left (le_trans ha1 h2) h1pdmu_nn
        have ha : (1 + c.dmu / c.μ0) * (toR XB_hi * c.β0) ≤
            toR (fmulHi (Nat.add S dmu_x0_hi) (fmulHi XB_hi betaR)) :=
          fmulHi_sound h1pdmu_nn h1pdmu (mul_nonneg (toR_nonneg _) (le_of_lt c.hβ0_pos))
            (fmulHi_sound (toR_nonneg _) (le_refl _) (le_of_lt c.hβ0_pos) hbetaR)
        have hb : (1 + c.dmu / c.μ0) * (toR rhoXB_hi * c.β0) ≤
            toR (fmulHi (Nat.add S dmu_x0_hi) (fmulHi rhoXB_hi betaR)) :=
          fmulHi_sound h1pdmu_nn h1pdmu (mul_nonneg (toR_nonneg _) (le_of_lt c.hβ0_pos))
            (fmulHi_sound (toR_nonneg _) (le_refl _) (le_of_lt c.hβ0_pos) hbetaR)
        have ha' := mul_le_mul_of_nonneg_right ha (mul_nonneg hz_nn (feR_z_nonneg c.hz_ge1))
        have hb' := mul_le_mul_of_nonneg_right hb (mul_nonneg hz_nn (dRdA_z_nonneg c.hz_ge1))
        linarith
      have hsub_f : (5 + c.y) / 5 * (toR b0_x0m1 + toR (fmulHi (Nat.add S dmu_x0_hi) (fmulHi XB_hi betaR))) ≤
          toR (fmulHi five_p_y (Nat.add b0_x0m1 (fmulHi (Nat.add S dmu_x0_hi) (fmulHi XB_hi betaR)))) := by
        rw [← toR_add]; exact fmulHi_sound (by linarith only [c.hy_pos]) h5py (toR_nonneg _) (le_refl _)
      have hsub_d : (5 + c.y) / 5 * (toR rhob0_x0m1 + toR (fmulHi (Nat.add S dmu_x0_hi) (fmulHi rhoXB_hi betaR))) ≤
          toR (fmulHi five_p_y (Nat.add rhob0_x0m1 (fmulHi (Nat.add S dmu_x0_hi) (fmulHi rhoXB_hi betaR)))) := by
        rw [← toR_add]; exact fmulHi_sound (by linarith only [c.hy_pos]) h5py (toR_nonneg _) (le_refl _)
      have hsub_f' := mul_le_mul_of_nonneg_right hsub_f (mul_nonneg hz_nn (feR_z_nonneg c.hz_ge1))
      have hsub_d' := mul_le_mul_of_nonneg_right hsub_d (mul_nonneg hz_nn (dRdA_z_nonneg c.hz_ge1))
      have hX2' := mul_le_mul_of_nonneg_left hX2 (show 0 ≤ (5 + c.y) / 5 by linarith only [c.hy_pos])
      have h_alg1 : ((5 + c.y) / 5 * c.z - c.h0) * (toR b0_x0m1 * feR_z c.z + toR rhob0_x0m1 * dRdA_z c.z) =
          (5 + c.y) / 5 * toR b0_x0m1 * (c.z * feR_z c.z) + (5 + c.y) / 5 * toR rhob0_x0m1 * (c.z * dRdA_z c.z) -
          c.h0 * (toR b0_x0m1 * feR_z c.z + toR rhob0_x0m1 * dRdA_z c.z) := by ring
      have h_alg2 : (5 + c.y) / 5 * c.z * (1 + c.dmu / c.μ0) * (c.dmu / c.b * c.XB) =
          (5 + c.y) / 5 * ((1 + c.dmu / c.μ0) * (c.dmu / c.b * c.XB) * c.z) := by ring
      have h_alg3 : (5 + c.y) / 5 * (toR (fmulHi (Nat.add S dmu_x0_hi) (fmulHi XB_hi betaR)) * (c.z * feR_z c.z) +
            toR (fmulHi (Nat.add S dmu_x0_hi) (fmulHi rhoXB_hi betaR)) * (c.z * dRdA_z c.z)) +
          (5 + c.y) / 5 * toR b0_x0m1 * (c.z * feR_z c.z) + (5 + c.y) / 5 * toR rhob0_x0m1 * (c.z * dRdA_z c.z) =
          (5 + c.y) / 5 * (toR b0_x0m1 + toR (fmulHi (Nat.add S dmu_x0_hi) (fmulHi XB_hi betaR))) * (c.z * feR_z c.z) +
          (5 + c.y) / 5 * (toR rhob0_x0m1 + toR (fmulHi (Nat.add S dmu_x0_hi) (fmulHi rhoXB_hi betaR))) * (c.z * dRdA_z c.z) := by ring
      linarith only [ht1, hadd1, hX2', hsub_f', hsub_d', h_alg1, h_alg2, h_alg3]
    · simp only [↓reduceIte]
      obtain ⟨hc1b_def, hc2b_def, hqz_def, hqc_def⟩ := ht_defs rfl
      rw [hqz_def, hqc_def, hc1b_def, hc2b_def]
      have htR := ht_hi rfl
      have hX1 : (c.dmu / c.b) / (c.x0 - 1) ≤ toR (fmulHi t_hi_abs b0_x0m1) * omR_z c.z := by
        have ha := div_le_div_of_nonneg_right c.dmu_le_e_sub_H0 (by linarith only [c.hx0_gt1] : 0 ≤ c.x0 - 1)
        have h2 : c.t * c.β0 * omR_z c.z / (c.x0 - 1) = (c.t * (c.β0 / (c.x0 - 1))) * omR_z c.z := by ring
        have h3 : c.t * (c.β0 / (c.x0 - 1)) ≤ toR (fmulHi t_hi_abs b0_x0m1) :=
          fmulHi_sound (le_of_lt c.ht_pos) htR (div_nonneg (le_of_lt c.hβ0_pos) (by linarith only [c.hx0_gt1])) hb0m1
        have h4 := mul_le_mul_of_nonneg_right h3 (omR_z_nonneg c.hz_ge1)
        linarith only [ha, h2, h4]
      have ht1 := mul_le_mul_of_nonneg_left hX1 (show 0 ≤ (5 + c.y) / 5 * c.z - c.h0 by rwa [c.hr0_div_e] at hr0_ge_h0)
      have hadd1 : toR (fmulLo h0m_lo (fmulHi t_hi_abs b0_x0m1)) * omR_z c.z ≤
          c.h0 * (toR (fmulHi t_hi_abs b0_x0m1) * omR_z c.z) := by
        have ha := mul_le_mul_of_nonneg_right (fmulLo_sound hh0m (le_refl (toR (fmulHi t_hi_abs b0_x0m1)))) (omR_z_nonneg c.hz_ge1)
        linarith only [ha]
      have hX2 : (1 + c.dmu / c.μ0) * ((c.dmu / c.b) * c.XB) * c.z ≤
          toR (fmulHi t_hi_abs (fmulHi (Nat.add S dmu_x0_hi) (fmulHi XB_hi betaR))) * (c.z * omR_z c.z) := by
        have ha1 : (c.dmu / c.b) * c.XB ≤ (c.t * (c.XB * c.β0)) * omR_z c.z := by
          have := mul_le_mul_of_nonneg_right c.dmu_le_e_sub_H0 hXB_nn; linarith
        have h2 : (1 + c.dmu / c.μ0) * (c.XB * c.β0) ≤
            toR (fmulHi (Nat.add S dmu_x0_hi) (fmulHi XB_hi betaR)) :=
          fmulHi_sound h1pdmu_nn h1pdmu (mul_nonneg hXB_nn (le_of_lt c.hβ0_pos))
            (fmulHi_sound hXB_nn hXB (le_of_lt c.hβ0_pos) hbetaR)
        have h3 : c.t * ((1 + c.dmu / c.μ0) * (c.XB * c.β0)) ≤
            toR (fmulHi t_hi_abs (fmulHi (Nat.add S dmu_x0_hi) (fmulHi XB_hi betaR))) :=
          fmulHi_sound (le_of_lt c.ht_pos) htR (mul_nonneg h1pdmu_nn (mul_nonneg hXB_nn (le_of_lt c.hβ0_pos))) h2
        have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hz_nn (omR_z_nonneg c.hz_ge1))
        have h1' := mul_le_mul_of_nonneg_left ha1 h1pdmu_nn
        have h1'' := mul_le_mul_of_nonneg_right h1' hz_nn
        linarith
      have hsub : (5 + c.y) / 5 * (toR (fmulHi t_hi_abs b0_x0m1) +
          toR (fmulHi t_hi_abs (fmulHi (Nat.add S dmu_x0_hi) (fmulHi XB_hi betaR)))) ≤
          toR (fmulHi five_p_y (Nat.add (fmulHi t_hi_abs b0_x0m1)
            (fmulHi t_hi_abs (fmulHi (Nat.add S dmu_x0_hi) (fmulHi XB_hi betaR))))) := by
        rw [← toR_add]; exact fmulHi_sound (by linarith only [c.hy_pos]) h5py (toR_nonneg _) (le_refl _)
      have hsub' := mul_le_mul_of_nonneg_right hsub (mul_nonneg hz_nn (omR_z_nonneg c.hz_ge1))
      have hX2' := mul_le_mul_of_nonneg_left hX2 (show 0 ≤ (5 + c.y) / 5 by linarith only [c.hy_pos])
      have h_alg1 : ((5 + c.y) / 5 * c.z - c.h0) * (toR (fmulHi t_hi_abs b0_x0m1) * omR_z c.z) =
          (5 + c.y) / 5 * toR (fmulHi t_hi_abs b0_x0m1) * (c.z * omR_z c.z) -
          c.h0 * (toR (fmulHi t_hi_abs b0_x0m1) * omR_z c.z) := by ring
      have h_alg2 : (5 + c.y) / 5 * c.z * (1 + c.dmu / c.μ0) * (c.dmu / c.b * c.XB) =
          (5 + c.y) / 5 * ((1 + c.dmu / c.μ0) * (c.dmu / c.b * c.XB) * c.z) := by ring
      have h_alg3 : (5 + c.y) / 5 * (toR (fmulHi t_hi_abs (fmulHi (Nat.add S dmu_x0_hi) (fmulHi XB_hi betaR))) * (c.z * omR_z c.z)) +
          (5 + c.y) / 5 * toR (fmulHi t_hi_abs b0_x0m1) * (c.z * omR_z c.z) =
          (5 + c.y) / 5 * (toR (fmulHi t_hi_abs b0_x0m1) +
            toR (fmulHi t_hi_abs (fmulHi (Nat.add S dmu_x0_hi) (fmulHi XB_hi betaR)))) * (c.z * omR_z c.z) := by ring
      linarith only [ht1, hadd1, hX2', hsub', h_alg1, h_alg2, h_alg3]
  refine ⟨h1, ?_⟩
  rw [c.H0_add_Q0_div_eb]
  have hw := mul_le_mul_of_nonneg_right hwL (le_of_lt c.hh0_pos)
  linarith
private lemma x1e_bounds_sound {c : H3Ctx} {x0_eval h0_min tf : ℝ} {use_b : Bool}
    {wL wR yR uL uR tL_abs h0m_lo bD_lo b1_b_lo b1_b_hi b2_b1_lo b2_b1_hi inv_b1_lo inv_b1_hi
     tfh x0D_lo x0evalD_hi abD_hi
     x1D_lo x1D_hi den_Mc y_over_x1pD b2_min b1x1D_lo bx1D_lo M_t3 x2_x1_hi one_m_invx1_hi b1D_lo f_ineq1_hi : Nat}
    (hx0e_gt1 : 1 < x0_eval) (hx0e_le : x0_eval ≤ c.x0)
    (hx0e_b : use_b = true → x0_eval / c.D = c.u + c.y + tf * (1 - c.y) ∧ toR tfh ≤ tf ∧ tfh ≤ S)
    (hx0e_a : use_b = false → x0_eval / c.D = c.y + c.u * (1 + toR tL_abs * h0_min) ∧ toR h0m_lo ≤ h0_min)
    (hwLR : wL ≤ wR) (hwR_pos : 0 < wR) (hwR_le : wR ≤ WMAX)
    (hwR : c.w ≤ toR wR) (hyR : c.y ≤ toR yR)
    (huL : toR uL ≤ c.u) (huR : c.u ≤ toR uR) (huR_S : uR ≤ S)
    (hbD_lo : toR bD_lo ≤ c.b / c.D)
    (hb1_b_lo_le : toR b1_b_lo ≤ c.b1 / c.b) (hb1_b_hi_def : b1_b_hi = Nat.sub S wL) (hb1_b_hi_ge : c.b1 / c.b ≤ toR b1_b_hi)
    (hb2_b1_lo_le : toR b2_b1_lo ≤ c.b2 / c.b1) (hb2_b1_lo_S : b2_b1_lo ≤ S) (hb2_b1_hi_ge : c.b2 / c.b1 ≤ toR b2_b1_hi)
    (hinv_b1_lo_le : toR inv_b1_lo ≤ 1 / c.b1) (hinv_b1_hi_ge : 1 / c.b1 ≤ toR inv_b1_hi)
    (hx0D_lo : toR x0D_lo ≤ x0_eval / c.D) (hx0evalD_hi : x0_eval / c.D ≤ toR x0evalD_hi)
    (habD_hi_def : abD_hi = Nat.add yR uR)
    (hx1D_lo_def : x1D_lo = Nat.add (fmulLo b2_b1_lo x0D_lo) (fmulLo inv_b1_lo (Nat.add S uL)))
    (hx1D_hi_def : x1D_hi = Nat.add (fmulHi b2_b1_hi x0evalD_hi) (fmulHi inv_b1_hi (Nat.add S uR)))
    (hden_b : use_b = true → den_Mc =
      letNN (fmulLo b2_b1_lo (Nat.sub S tfh)) fun cB_y =>
      letNN (Nat.add (Nat.add (fmulLo b2_b1_lo (Nat.add uL tfh)) (fmulLo inv_b1_lo (Nat.add S uL))) (Nat.add S uL)) fun dB_y =>
      Nat.add (fmulLo cB_y yR) dB_y)
    (hden_a : use_b = false → den_Mc =
      letNN (Nat.add (Nat.add (fmulLo b2_b1_lo (fmulLo uL (Nat.add S (fmulLo tL_abs h0m_lo)))) (fmulLo inv_b1_lo (Nat.add S uL))) (Nat.add S uL)) fun dA_y =>
      Nat.add (fmulLo b2_b1_lo yR) dA_y)
    (hyx1_def : y_over_x1pD = fdivHi abD_hi (nmax (Nat.add x1D_lo (Nat.add S uL)) den_Mc))
    (hb2min_def : b2_min = fdivLo (Nat.sub S (Nat.mul 2 wR)) wR)
    (hb1x1_def : b1x1D_lo = Nat.add (fmulLo b2_min x0D_lo) (Nat.add S uL))
    (hbx1_def : bx1D_lo = fdivLo b1x1D_lo b1_b_hi)
    (hMt3_b : use_b = true → M_t3 = fdivHi abD_hi bx1D_lo)
    (hMt3_a : use_b = false → M_t3 =
      letNN (Nat.add (fmulLo b2_min (Nat.add abD_hi (fmulLo uL (fmulLo tL_abs h0m_lo)))) (Nat.add S uL)) fun b1x1D_ab =>
      letNN (fdivLo b1x1D_ab b1_b_hi) fun bx1D_ab =>
      nmin (fdivHi abD_hi bx1D_lo) (fdivHi abD_hi bx1D_ab))
    (hx2x1_def : x2_x1_hi = Nat.add S (fdivHi (Nat.sub (Nat.add S uR) x0D_lo) b1x1D_lo))
    (h1mx1_0 : x1D_hi = 0 → one_m_invx1_hi = S)
    (h1mx1_pos : 0 < x1D_hi → one_m_invx1_hi = Nat.sub S (fdivLo uL x1D_hi))
    (hb1D_def : b1D_lo = fmulLo b1_b_lo bD_lo)
    (hf1_def : f_ineq1_hi = nmin (fmulHi one_m_invx1_hi x2_x1_hi)
      (Nat.add S (fdivHi (Nat.sub (Nat.add S uR) (Nat.add x0D_lo b1D_lo)) b1x1D_lo))) :
    let x1e := (c.b2 * x0_eval + (c.D + 1)) / c.b1
    let x2e := ((c.b2 - 1) * x0_eval + 2 * (c.D + 1)) / c.b1
    toR x1D_lo ≤ x1e / c.D ∧
    (c.abar / c.D) / (x1e / c.D + (1 + c.u)) ≤ toR y_over_x1pD ∧
    0 < bx1D_lo ∧ toR bx1D_lo ≤ c.b * x1e / c.D ∧
    (c.abar / c.b) / x1e ≤ toR M_t3 ∧
    x2e / x1e ≤ toR x2_x1_hi ∧
    (1 - 1 / x1e) * (x2e / x1e) ≤ toR f_ineq1_hi := by
  dsimp only
  set x1e := (c.b2 * x0_eval + (c.D + 1)) / c.b1
  set x2e := ((c.b2 - 1) * x0_eval + 2 * (c.D + 1)) / c.b1
  have hDne : c.D ≠ 0 := ne_of_gt c.hD_pos
  have hbne : c.b ≠ 0 := ne_of_gt c.hb_pos
  have hb1ne : c.b1 ≠ 0 := ne_of_gt c.hb1_pos
  have hx0e_pos : 0 < x0_eval := by linarith only [hx0e_gt1]
  have hx1e_ge2 : 2 ≤ x1e := by
    dsimp only [x1e]; rw [le_div_iff₀ c.hb1_pos]; nlinarith only [c.hb1_eq, c.hb2_eq, c.hb_le, c.hb2_pos, hx0e_gt1]
  have hx1e_pos : 0 < x1e := by linarith only [hx1e_ge2]
  have hx1e_div_D : x1e / c.D = (c.b2 / c.b1) * (x0_eval / c.D) + (1 / c.b1) * (1 + c.u) := by
    dsimp only [x1e]; unfold H3Ctx.u; field_simp [hDne, hb1ne]
  have hx1D_lo_le : toR x1D_lo ≤ x1e / c.D := by
    rw [hx1D_lo_def, toR_add, hx1e_div_D]
    have h1 := fmulLo_sound hb2_b1_lo_le hx0D_lo
    have h2 := fmulLo_sound hinv_b1_lo_le (show toR (Nat.add S uL) ≤ 1 + c.u by rw [toR_add, toR_S]; linarith only [huL])
    linarith only [h1, h2]
  have hx1D_hi_ge : x1e / c.D ≤ toR x1D_hi := by
    rw [hx1D_hi_def, toR_add, hx1e_div_D]
    have h1 := fmulHi_sound (div_nonneg (le_of_lt c.hb2_pos) (le_of_lt c.hb1_pos)) hb2_b1_hi_ge
      (div_nonneg (le_of_lt hx0e_pos) (le_of_lt c.hD_pos)) hx0evalD_hi
    have h2 := fmulHi_sound (div_nonneg zero_le_one (le_of_lt c.hb1_pos)) hinv_b1_hi_ge
      (by linarith only [c.hu_pos]) (show 1 + c.u ≤ toR (Nat.add S uR) by rw [toR_add, toR_S]; linarith only [huR])
    linarith only [h1, h2]
  have habD_le : c.abar / c.D ≤ toR abD_hi := by
    rw [c.habar_div_D, habD_hi_def, toR_add]; linarith only [hyR, huR]
  have habD_eq : toR abD_hi = toR yR + toR uR := by rw [habD_hi_def, toR_add]
  have hyx1_le : (c.abar / c.D) / (x1e / c.D + (1 + c.u)) ≤ toR y_over_x1pD := by
    rw [hyx1_def]
    set d1 := Nat.add x1D_lo (Nat.add S uL)
    have hd1_pos : 0 < d1 := by dsimp only [d1]; change 0 < x1D_lo + (65536 + uL); omega
    have hbound1 : (c.abar / c.D) / (x1e / c.D + (1 + c.u)) ≤ toR (fdivHi abD_hi d1) := by
      have hden : toR d1 ≤ x1e / c.D + (1 + c.u) := by
        dsimp only [d1]; rw [toR_add, toR_add, toR_S]; linarith only [hx1D_lo_le, huL]
      exact fdivHi_sound (div_nonneg (le_of_lt c.habar_pos) (le_of_lt c.hD_pos)) habD_le hden hd1_pos
    have hbound2 : (c.abar / c.D) / (x1e / c.D + (1 + c.u)) ≤ toR (fdivHi abD_hi den_Mc) := by
      have huR1 : toR uR ≤ 1 := by have := toR_mono huR_S; rwa [toR_S] at this
      cases use_b
      · have hda := hden_a rfl; simp only [letNN_eq] at hda
        obtain ⟨hx0a, hh0m⟩ := hx0e_a rfl
        set dA_y := Nat.add (Nat.add (fmulLo b2_b1_lo (fmulLo uL (Nat.add S (fmulLo tL_abs h0m_lo)))) (fmulLo inv_b1_lo (Nat.add S uL))) (Nat.add S uL)
        have hdA_ge1 : 1 ≤ toR dA_y := by
          have h : S ≤ dA_y := by dsimp only [dA_y]; change 65536 ≤ (_ + _) + (65536 + uL); omega
          have := toR_mono h; rwa [toR_S] at this
        have hden_pos : 0 < den_Mc := by rw [hda]; change 0 < _ + ((_ + _) + (65536 + uL)); omega
        have hden_le : toR b2_b1_lo * c.y + toR dA_y ≤ x1e / c.D + (1 + c.u) := by
          rw [hx1e_div_D, hx0a]
          have h1 : toR b2_b1_lo * (c.y + c.u * (1 + toR tL_abs * h0_min)) ≤
              (c.b2 / c.b1) * (c.y + c.u * (1 + toR tL_abs * h0_min)) := by
            have hh0_nn : 0 ≤ h0_min := le_trans (toR_nonneg h0m_lo) hh0m
            have : 0 ≤ c.y + c.u * (1 + toR tL_abs * h0_min) :=
              add_nonneg (le_of_lt c.hy_pos) (mul_nonneg (le_of_lt c.hu_pos) (add_nonneg zero_le_one (mul_nonneg (toR_nonneg _) hh0_nn)))
            exact mul_le_mul_of_nonneg_right hb2_b1_lo_le this
          have h2 : toR (fmulLo b2_b1_lo (fmulLo uL (Nat.add S (fmulLo tL_abs h0m_lo)))) ≤
              toR b2_b1_lo * (c.u * (1 + toR tL_abs * h0_min)) := by
            have ht1 : toR (Nat.add S (fmulLo tL_abs h0m_lo)) ≤ 1 + toR tL_abs * h0_min := by
              rw [toR_add, toR_S]; linarith only [fmulLo_sound (le_refl (toR tL_abs)) hh0m]
            exact fmulLo_sound (le_refl _) (fmulLo_sound huL ht1)
          have h3 : toR (fmulLo inv_b1_lo (Nat.add S uL)) ≤ (1 / c.b1) * (1 + c.u) :=
            fmulLo_sound hinv_b1_lo_le (by rw [toR_add, toR_S]; linarith only [huL])
          have h_dist : toR b2_b1_lo * (c.y + c.u * (1 + toR tL_abs * h0_min)) =
              toR b2_b1_lo * c.y + toR b2_b1_lo * (c.u * (1 + toR tL_abs * h0_min)) := by ring
          dsimp only [dA_y]; rw [toR_add, toR_add, toR_add, toR_S]; linarith only [h1, h2, h3, huL, h_dist]
        have hstep1 : (c.abar / c.D) / (x1e / c.D + (1 + c.u)) ≤ (c.y + toR uR) / (toR b2_b1_lo * c.y + toR dA_y) := by
          rw [c.habar_div_D]
          have hd_pos : 0 < toR b2_b1_lo * c.y + toR dA_y :=
            add_pos_of_nonneg_of_pos (mul_nonneg (toR_nonneg b2_b1_lo) (le_of_lt c.hy_pos)) (by linarith only [hdA_ge1])
          exact le_trans (div_le_div_of_nonneg_left (by linarith only [c.hy_pos, c.hu_pos]) hd_pos hden_le)
            (div_le_div_of_nonneg_right (by linarith only [huR]) (le_of_lt hd_pos))
        have hcd : toR b2_b1_lo * toR uR ≤ toR dA_y := by
          have hb1 : toR b2_b1_lo ≤ 1 := by have := toR_mono hb2_b1_lo_S; rwa [toR_S] at this
          exact le_trans (mul_le_of_le_one_left (toR_nonneg uR) hb1) (le_trans huR1 hdA_ge1)
        have hstep2 := rat_inc_y (le_of_lt c.hy_pos) hyR (toR_nonneg b2_b1_lo) (by linarith only [hdA_ge1]) hcd
        have hstep3 : (toR yR + toR uR) / (toR b2_b1_lo * toR yR + toR dA_y) ≤ toR (fdivHi abD_hi den_Mc) := by
          have hden2 : toR den_Mc ≤ toR b2_b1_lo * toR yR + toR dA_y := by
            rw [hda, toR_add]; linarith only [toR_fmulLo_le b2_b1_lo yR]
          exact fdivHi_sound (add_nonneg (toR_nonneg yR) (toR_nonneg uR)) (by rw [habD_eq]) hden2 hden_pos
        exact le_trans hstep1 (le_trans hstep2 hstep3)
      · have hdb := hden_b rfl; simp only [letNN_eq] at hdb
        obtain ⟨hx0b, htfh_le, htfh_S⟩ := hx0e_b rfl
        set cB_y := fmulLo b2_b1_lo (Nat.sub S tfh)
        set dB_y := Nat.add (Nat.add (fmulLo b2_b1_lo (Nat.add uL tfh)) (fmulLo inv_b1_lo (Nat.add S uL))) (Nat.add S uL)
        have hdB_ge1 : 1 ≤ toR dB_y := by
          have h : S ≤ dB_y := by dsimp only [dB_y]; change 65536 ≤ (_ + _) + (65536 + uL); omega
          have := toR_mono h; rwa [toR_S] at this
        have hden_pos : 0 < den_Mc := by rw [hdb]; change 0 < _ + ((_ + _) + (65536 + uL)); omega
        have hden_le : toR cB_y * c.y + toR dB_y ≤ x1e / c.D + (1 + c.u) := by
          rw [hx1e_div_D, hx0b]
          have h1my : 0 ≤ 1 - c.y := by linarith only [c.hy_lt1]
          have hx0_ge : (1 - toR tfh) * c.y + (c.u + toR tfh) ≤ c.u + c.y + tf * (1 - c.y) := by
            have := mul_le_mul_of_nonneg_right htfh_le h1my
            linarith only [this]
          have hx0_nn : 0 ≤ (1 - toR tfh) * c.y + (c.u + toR tfh) := by
            have htf1 : toR tfh ≤ 1 := by have := toR_mono htfh_S; rwa [toR_S] at this
            exact add_nonneg (mul_nonneg (by linarith only [htf1]) (le_of_lt c.hy_pos))
              (add_nonneg (le_of_lt c.hu_pos) (toR_nonneg tfh))
          have h1 : toR b2_b1_lo * ((1 - toR tfh) * c.y + (c.u + toR tfh)) ≤
              (c.b2 / c.b1) * (c.u + c.y + tf * (1 - c.y)) :=
            mul_le_mul hb2_b1_lo_le hx0_ge hx0_nn (div_nonneg (le_of_lt c.hb2_pos) (le_of_lt c.hb1_pos))
          have h2 : toR cB_y ≤ toR b2_b1_lo * (1 - toR tfh) := by
            dsimp only [cB_y]
            have : toR (Nat.sub S tfh) = 1 - toR tfh := by rw [toR_sub_eq htfh_S, toR_S]
            rw [← this]; exact toR_fmulLo_le _ _
          have h3 : toR (fmulLo b2_b1_lo (Nat.add uL tfh)) ≤ toR b2_b1_lo * (c.u + toR tfh) :=
            fmulLo_sound (le_refl _) (by rw [toR_add]; linarith only [huL])
          have h4 : toR (fmulLo inv_b1_lo (Nat.add S uL)) ≤ (1 / c.b1) * (1 + c.u) :=
            fmulLo_sound hinv_b1_lo_le (by rw [toR_add, toR_S]; linarith only [huL])
          have h2y := mul_le_mul_of_nonneg_right h2 (le_of_lt c.hy_pos)
          have h_dist : toR b2_b1_lo * ((1 - toR tfh) * c.y + (c.u + toR tfh)) =
              toR b2_b1_lo * (1 - toR tfh) * c.y + toR b2_b1_lo * (c.u + toR tfh) := by ring
          dsimp only [dB_y]; rw [toR_add, toR_add, toR_add, toR_S]; linarith only [h1, h2y, h3, h4, huL, h_dist]
        have hstep1 : (c.abar / c.D) / (x1e / c.D + (1 + c.u)) ≤ (c.y + toR uR) / (toR cB_y * c.y + toR dB_y) := by
          rw [c.habar_div_D]
          have hd_pos : 0 < toR cB_y * c.y + toR dB_y :=
            add_pos_of_nonneg_of_pos (mul_nonneg (toR_nonneg cB_y) (le_of_lt c.hy_pos)) (by linarith only [hdB_ge1])
          exact le_trans (div_le_div_of_nonneg_left (by linarith only [c.hy_pos, c.hu_pos]) hd_pos hden_le)
            (div_le_div_of_nonneg_right (by linarith only [huR]) (le_of_lt hd_pos))
        have hcd : toR cB_y * toR uR ≤ toR dB_y := by
          have hc1 : cB_y ≤ S := fmulLo_le_S hb2_b1_lo_S (Nat.sub_le S tfh)
          have hc1R : toR cB_y ≤ 1 := by have := toR_mono hc1; rwa [toR_S] at this
          exact le_trans (mul_le_of_le_one_left (toR_nonneg uR) hc1R) (le_trans huR1 hdB_ge1)
        have hstep2 := rat_inc_y (le_of_lt c.hy_pos) hyR (toR_nonneg cB_y) (by linarith only [hdB_ge1]) hcd
        have hstep3 : (toR yR + toR uR) / (toR cB_y * toR yR + toR dB_y) ≤ toR (fdivHi abD_hi den_Mc) := by
          have hden2 : toR den_Mc ≤ toR cB_y * toR yR + toR dB_y := by
            rw [hdb, toR_add]; linarith only [toR_fmulLo_le cB_y yR]
          exact fdivHi_sound (add_nonneg (toR_nonneg yR) (toR_nonneg uR)) (by rw [habD_eq]) hden2 hden_pos
        exact le_trans hstep1 (le_trans hstep2 hstep3)
    rcases le_total d1 den_Mc with h | h
    · rw [nmax_eq, Nat.max_eq_right h]; exact hbound2
    · rw [nmax_eq, Nat.max_eq_left h]; exact hbound1
  have hb2_min_le : toR b2_min ≤ c.b2 := by
    rw [hb2min_def]
    have h2wS : Nat.mul 2 wR ≤ S := by unfold S WMAX at *; change 2 * wR ≤ 65536; omega
    have hnum : toR (Nat.sub S (Nat.mul 2 wR)) ≤ 1 - 2 * c.w := by
      rw [toR_sub_eq h2wS, toR_S, toR_mul_nat]; push_cast; linarith only [hwR]
    have hrew : (1 - 2 * c.w) / c.w = c.b2 := by
      rw [c.hb2_eq]; unfold H3Ctx.w; field_simp [hbne]
    rw [← hrew]; exact fdivLo_sound hnum c.hw_pos hwR
  have hb1x1_eq : c.b1 * x1e / c.D = c.b2 * (x0_eval / c.D) + (1 + c.u) := by
    dsimp only [x1e]; unfold H3Ctx.u; field_simp [hb1ne, hDne]
  have hb1x1_ge : toR b1x1D_lo ≤ c.b1 * x1e / c.D := by
    rw [hb1x1_def, toR_add, toR_add, toR_S, hb1x1_eq]
    linarith only [fmulLo_sound hb2_min_le hx0D_lo, huL]
  have hb1x1_geS : S ≤ b1x1D_lo := by rw [hb1x1_def]; change 65536 ≤ _ + (65536 + uL); omega
  have hbx1_pos : 0 < bx1D_lo := by
    rw [hbx1_def, hb1_b_hi_def]; exact bx1D_lo_pos hb1x1_geS (le_trans hwLR hwR_le)
  have hbx1_ge : toR bx1D_lo ≤ c.b * x1e / c.D := by
    rw [hbx1_def]
    have hrew : c.b * x1e / c.D = (c.b1 * x1e / c.D) / (c.b1 / c.b) := by field_simp [hbne, hb1ne, hDne]
    rw [hrew]
    exact fdivLo_sound hb1x1_ge (div_pos c.hb1_pos c.hb_pos) hb1_b_hi_ge
  have hMt3_base : (c.abar / c.b) / x1e ≤ toR (fdivHi abD_hi bx1D_lo) := by
    have hrew : (c.abar / c.b) / x1e = (c.abar / c.D) / (c.b * x1e / c.D) := by field_simp [hbne, hDne]
    rw [hrew]
    exact fdivHi_sound (div_nonneg (le_of_lt c.habar_pos) (le_of_lt c.hD_pos)) habD_le hbx1_ge hbx1_pos
  have hMt3_le : (c.abar / c.b) / x1e ≤ toR M_t3 := by
    cases use_b
    · rw [hMt3_a rfl]; simp only [letNN_eq, toR_nmin]; refine le_min hMt3_base ?_
      obtain ⟨hx0a, hh0m⟩ := hx0e_a rfl
      set b1x1D_ab := Nat.add (fmulLo b2_min (Nat.add abD_hi (fmulLo uL (fmulLo tL_abs h0m_lo)))) (Nat.add S uL)
      set bx1D_ab := fdivLo b1x1D_ab b1_b_hi
      have hbx1ab_pos : 0 < bx1D_ab := by
        dsimp only [bx1D_ab]; rw [hb1_b_hi_def]
        exact bx1D_lo_pos (by dsimp only [b1x1D_ab]; change 65536 ≤ _ + (65536 + uL); omega) (le_trans hwLR hwR_le)
      have hrew : (c.abar / c.b) / x1e = (c.b1 / c.b) * ((c.abar / c.D) / (c.b1 * x1e / c.D)) := by
        field_simp [hbne, hb1ne, hDne]
      rw [hrew]
      have hd_eq : x0_eval / c.D = c.abar / c.D + c.u * (toR tL_abs * h0_min) := by
        rw [hx0a, c.habar_div_D]; ring
      set d_ab := toR b2_min * toR (fmulLo uL (fmulLo tL_abs h0m_lo)) + (1 + toR uL)
      have hd_pos : 0 < d_ab := by
        dsimp only [d_ab]
        linarith only [mul_nonneg (toR_nonneg b2_min) (toR_nonneg (fmulLo uL (fmulLo tL_abs h0m_lo))), toR_nonneg uL]
      have hden_le : toR b2_min * (c.abar / c.D) + d_ab ≤ c.b1 * x1e / c.D := by
        rw [hb1x1_eq, hd_eq]
        have hh0_nn : 0 ≤ h0_min := le_trans (toR_nonneg h0m_lo) hh0m
        have h1 : toR b2_min * (c.abar / c.D + c.u * (toR tL_abs * h0_min)) ≤
            c.b2 * (c.abar / c.D + c.u * (toR tL_abs * h0_min)) :=
          mul_le_mul_of_nonneg_right hb2_min_le (add_nonneg (div_nonneg (le_of_lt c.habar_pos) (le_of_lt c.hD_pos))
            (mul_nonneg (le_of_lt c.hu_pos) (mul_nonneg (toR_nonneg _) hh0_nn)))
        have h2 : toR (fmulLo uL (fmulLo tL_abs h0m_lo)) ≤ c.u * (toR tL_abs * h0_min) :=
          fmulLo_sound huL (fmulLo_sound (le_refl _) hh0m)
        have h2' := mul_le_mul_of_nonneg_left h2 (toR_nonneg b2_min)
        have h_dist : toR b2_min * (c.abar / c.D + c.u * (toR tL_abs * h0_min)) =
            toR b2_min * (c.abar / c.D) + toR b2_min * (c.u * (toR tL_abs * h0_min)) := by ring
        dsimp only [d_ab]; linarith only [h1, h2', huL, h_dist]
      have hrat1 : (c.abar / c.D) / (c.b1 * x1e / c.D) ≤ (c.abar / c.D) / (toR b2_min * (c.abar / c.D) + d_ab) :=
        div_le_div_of_nonneg_left (div_nonneg (le_of_lt c.habar_pos) (le_of_lt c.hD_pos))
          (add_pos_of_nonneg_of_pos (mul_nonneg (toR_nonneg b2_min) (div_nonneg (le_of_lt c.habar_pos) (le_of_lt c.hD_pos))) hd_pos) hden_le
      have hrat2 : (c.abar / c.D) / (toR b2_min * (c.abar / c.D) + d_ab) ≤
          toR abD_hi / (toR b2_min * toR abD_hi + d_ab) := by
        have := rat_inc_y (uR := 0) (div_nonneg (le_of_lt c.habar_pos) (le_of_lt c.hD_pos)) habD_le
          (toR_nonneg b2_min) hd_pos (by linarith only [hd_pos])
        simpa only [add_zero] using this
      have hb1ab_le : toR b1x1D_ab ≤ toR b2_min * toR abD_hi + d_ab := by
        dsimp only [b1x1D_ab, d_ab]; rw [toR_add, toR_add, toR_S]
        have h1 := toR_fmulLo_le b2_min (Nat.add abD_hi (fmulLo uL (fmulLo tL_abs h0m_lo)))
        rw [toR_add, mul_add] at h1; linarith only [h1]
      have hb1ab_pos : 0 < toR b1x1D_ab := by
        dsimp only [b1x1D_ab]; rw [toR_add, toR_add, toR_S]
        linarith only [toR_nonneg (fmulLo b2_min (Nat.add abD_hi (fmulLo uL (fmulLo tL_abs h0m_lo)))), toR_nonneg uL]
      have hrat3 : toR abD_hi / (toR b2_min * toR abD_hi + d_ab) ≤ toR abD_hi / toR b1x1D_ab :=
        div_le_div_of_nonneg_left (toR_nonneg abD_hi) hb1ab_pos hb1ab_le
      have hstep : (c.b1 / c.b) * ((c.abar / c.D) / (c.b1 * x1e / c.D)) ≤ toR b1_b_hi * (toR abD_hi / toR b1x1D_ab) :=
        mul_le_mul hb1_b_hi_ge (le_trans hrat1 (le_trans hrat2 hrat3))
          (div_nonneg (div_nonneg (le_of_lt c.habar_pos) (le_of_lt c.hD_pos))
            (div_nonneg (mul_nonneg (le_of_lt c.hb1_pos) (le_of_lt hx1e_pos)) (le_of_lt c.hD_pos)))
          (le_trans (div_nonneg (le_of_lt c.hb1_pos) (le_of_lt c.hb_pos)) hb1_b_hi_ge)
      have hb1hi_pos : 0 < toR b1_b_hi := lt_of_lt_of_le (div_pos c.hb1_pos c.hb_pos) hb1_b_hi_ge
      have hrew2 : toR b1_b_hi * (toR abD_hi / toR b1x1D_ab) = toR abD_hi / (toR b1x1D_ab / toR b1_b_hi) := by
        field_simp [ne_of_gt hb1hi_pos, ne_of_gt hb1ab_pos]
      refine le_trans hstep ?_
      rw [hrew2]
      exact fdivHi_sound (toR_nonneg abD_hi) (le_refl _) (toR_fdivLo_le b1x1D_ab b1_b_hi) hbx1ab_pos
    · rw [hMt3_b rfl]; exact hMt3_base
  have hx0e_leD : x0_eval ≤ c.D + 1 := le_trans hx0e_le c.hx0_le
  have hx2x1_eq : x2e / x1e = 1 + (1 + c.u - x0_eval / c.D) / (c.b1 * x1e / c.D) := by
    dsimp only [x1e, x2e]; unfold H3Ctx.u
    have hnum_pos : 0 < c.b2 * x0_eval + (c.D + 1) := by nlinarith only [c.hb2_pos, hx0e_pos, c.hD_pos]
    field_simp [hb1ne, hDne, ne_of_gt hnum_pos]; ring
  have hx2x1_le : x2e / x1e ≤ toR x2_x1_hi := by
    rw [hx2x1_eq, hx2x1_def, toR_add, toR_S]
    have hnum_nn : 0 ≤ 1 + c.u - x0_eval / c.D := by
      have h1 : x0_eval / c.D ≤ (c.D + 1) / c.D := div_le_div_of_nonneg_right hx0e_leD (le_of_lt c.hD_pos)
      have h2 : (c.D + 1) / c.D = 1 + c.u := by unfold H3Ctx.u; field_simp [hDne]
      linarith only [h1, h2]
    have hnum_le : 1 + c.u - x0_eval / c.D ≤ toR (Nat.sub (Nat.add S uR) x0D_lo) := by
      have h1 : 1 + c.u - x0_eval / c.D ≤ toR (Nat.add S uR) - toR x0D_lo := by rw [toR_add, toR_S]; linarith only [huR, hx0D_lo]
      exact le_trans h1 (toR_sub_ge _ _)
    have hdiv := fdivHi_sound hnum_nn hnum_le hb1x1_ge (lt_of_lt_of_le (by decide : 0 < S) hb1x1_geS)
    linarith only [hdiv]
  have hf1_le : (1 - 1 / x1e) * (x2e / x1e) ≤ toR f_ineq1_hi := by
    rw [hf1_def, toR_nmin]; refine le_min ?_ ?_
    · have h1m : 1 - 1 / x1e ≤ toR one_m_invx1_hi := by
        rcases Nat.eq_zero_or_pos x1D_hi with h0 | hpos
        · rw [h1mx1_0 h0, toR_S]; linarith only [div_pos zero_lt_one hx1e_pos]
        · rw [h1mx1_pos hpos]
          have hinv : toR (fdivLo uL x1D_hi) ≤ 1 / x1e := by
            have hrew : 1 / x1e = c.u / (x1e / c.D) := by unfold H3Ctx.u; field_simp [hDne, ne_of_gt hx1e_pos]
            rw [hrew]; exact fdivLo_sound huL (div_pos hx1e_pos c.hD_pos) hx1D_hi_ge
          have hle : 1 - 1 / x1e ≤ toR S - toR (fdivLo uL x1D_hi) := by rw [toR_S]; linarith only [hinv]
          exact le_trans hle (toR_sub_ge _ _)
      have h1m_nn : 0 ≤ 1 - 1 / x1e := by
        have : 1 / x1e ≤ 1 := by rw [div_le_one hx1e_pos]; linarith only [hx1e_ge2]
        linarith only [this]
      have hx2x1_nn : 0 ≤ x2e / x1e := by
        dsimp only [x2e]
        have hb2m : 0 ≤ c.b2 - 1 := by linarith only [c.hb2_eq, c.hb_ge3]
        exact div_nonneg (div_nonneg (by nlinarith only [hb2m, hx0e_pos, c.hD_pos]) (le_of_lt c.hb1_pos)) (le_of_lt hx1e_pos)
      exact fmulHi_sound h1m_nn h1m hx2x1_nn hx2x1_le
    · rw [toR_add, toR_S]
      have hident : (1 - 1 / x1e) * (x2e / x1e) =
          1 + (1 + c.u - x0_eval / c.D - c.b1 / c.D) / (c.b1 * x1e / c.D) -
            (c.D + 1 - x0_eval) / (c.b1 * x1e ^ 2) := by
        rw [hx2x1_eq]
        have hrew : (1 + c.u - x0_eval / c.D) / (c.b1 * x1e / c.D) = (c.D + 1 - x0_eval) / (c.b1 * x1e) := by
          unfold H3Ctx.u; field_simp [hb1ne, hDne, ne_of_gt hx1e_pos]
        rw [hrew]
        unfold H3Ctx.u; field_simp [hb1ne, hDne, ne_of_gt hx1e_pos]; ring
      have hsub_nn : 0 ≤ (c.D + 1 - x0_eval) / (c.b1 * x1e ^ 2) :=
        div_nonneg (by linarith only [hx0e_leD]) (mul_nonneg (le_of_lt c.hb1_pos) (sq_nonneg x1e))
      have hb1D_le : toR b1D_lo ≤ c.b1 / c.D := by
        rw [hb1D_def]
        have hrew : c.b1 / c.D = (c.b1 / c.b) * (c.b / c.D) := by field_simp [hbne, hDne]
        rw [hrew]; exact fmulLo_sound hb1_b_lo_le hbD_lo
      rcases le_total (1 + c.u - x0_eval / c.D - c.b1 / c.D) 0 with hneg | hpos
      · have hd_nonpos : (1 + c.u - x0_eval / c.D - c.b1 / c.D) / (c.b1 * x1e / c.D) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hneg (div_nonneg (mul_nonneg (le_of_lt c.hb1_pos) (le_of_lt hx1e_pos)) (le_of_lt c.hD_pos))
        have htn := toR_nonneg (fdivHi (Nat.sub (Nat.add S uR) (Nat.add x0D_lo b1D_lo)) b1x1D_lo)
        linarith only [hident, hsub_nn, hd_nonpos, htn]
      · have hnum_le : 1 + c.u - x0_eval / c.D - c.b1 / c.D ≤
            toR (Nat.sub (Nat.add S uR) (Nat.add x0D_lo b1D_lo)) := by
          have h1 : 1 + c.u - x0_eval / c.D - c.b1 / c.D ≤ toR (Nat.add S uR) - toR (Nat.add x0D_lo b1D_lo) := by
            rw [toR_add, toR_S, toR_add]; linarith only [huR, hx0D_lo, hb1D_le]
          exact le_trans h1 (toR_sub_ge _ _)
        have hdiv := fdivHi_sound hpos hnum_le hb1x1_ge (lt_of_lt_of_le (by decide : 0 < S) hb1x1_geS)
        linarith only [hident, hsub_nn, hdiv]
  exact ⟨hx1D_lo_le, hyx1_le, hbx1_pos, hbx1_ge, hMt3_le, hx2x1_le, hf1_le⟩
private lemma B_bounds_sound {c : H3Ctx} {x0_eval : ℝ}
    {wR uL uR b3_b_hi x0D_lo x0pS D_mlin_ex abD_hi dmuD_hi y_over_x1pD M_t3 x2_x1_hi f_ineq1_hi
     DM_t1 M_t1 ab_x0 dmu_q M_t2 Mc_base_hi B1 B2 : Nat}
    (hx0e_gt1 : 1 < x0_eval) (hx0e_le : x0_eval ≤ c.x0)
    (hwR : c.w ≤ toR wR) (huL : toR uL ≤ c.u) (huR : c.u ≤ toR uR)
    (hb3 : c.b3 / c.b ≤ toR b3_b_hi)
    (hx0D_lo : toR x0D_lo ≤ c.x0 / c.D)
    (hx0pS : x0pS = Nat.add x0D_lo (Nat.add S uL))
    (hDml : c.D * max 0 (2 * c.x0 - (c.D + 2)) / (c.x0 * (c.x0 + (c.D + 1))) ≤ toR D_mlin_ex)
    (habD : c.abar / c.D ≤ toR abD_hi)
    (hdmuD : c.dmu / (c.b * c.D) ≤ toR dmuD_hi)
    (hyx1 : (c.abar / c.D) / (((c.b2 * x0_eval + (c.D + 1)) / c.b1) / c.D + (1 + c.u)) ≤ toR y_over_x1pD)
    (hMt3 : (c.abar / c.b) / ((c.b2 * x0_eval + (c.D + 1)) / c.b1) ≤ toR M_t3)
    (hx2x1 : (((c.b2 - 1) * x0_eval + 2 * (c.D + 1)) / c.b1) / ((c.b2 * x0_eval + (c.D + 1)) / c.b1) ≤ toR x2_x1_hi)
    (hf1 : (1 - 1 / ((c.b2 * x0_eval + (c.D + 1)) / c.b1)) *
      ((((c.b2 - 1) * x0_eval + 2 * (c.D + 1)) / c.b1) / ((c.b2 * x0_eval + (c.D + 1)) / c.b1)) ≤ toR f_ineq1_hi)
    (hDMt1_def : DM_t1 = fmulHi wR (fmulHi D_mlin_ex (Nat.add S uR)))
    (hMt1_def : M_t1 = fmulHi abD_hi DM_t1)
    (habx0_0 : x0D_lo = 0 → ab_x0 = S)
    (habx0_pos : 0 < x0D_lo → ab_x0 = nmin S (fdivHi abD_hi x0D_lo))
    (hdmuq_def : dmu_q = fmulHi (fdivHi dmuD_hi x0pS) (Nat.add S uR))
    (hMt2_def : M_t2 = fmulHi ab_x0 dmu_q)
    (hMc_def : Mc_base_hi = fmulHi (fmulHi b3_b_hi (Nat.add S uR)) y_over_x1pD)
    (hB1_def : B1 = Nat.add (Nat.add (Nat.add M_t1 M_t2) M_t3) (fmulHi Mc_base_hi f_ineq1_hi))
    (hB2_def : B2 = Nat.add (Nat.add (Nat.add M_t1 M_t2) M_t3) (fmulHi Mc_base_hi x2_x1_hi)) :
    0 ≤ (c.abar / (c.b * c.C1)) * (c.Mlin_ub + (1 - 1 / c.x1) * c.Mc_ub) ∧
    (c.abar / (c.b * c.C1)) * (c.Mlin_ub + (1 - 1 / c.x1) * c.Mc_ub) ≤ toR B1 ∧
    0 ≤ (c.abar / (c.b * c.C1)) * (c.Mlin_ub + 1 * c.Mc_ub) ∧
    (c.abar / (c.b * c.C1)) * (c.Mlin_ub + 1 * c.Mc_ub) ≤ toR B2 ∧
    c.w * (c.D * max 0 (2 * c.x0 - (c.D + 2)) / (c.x0 * (c.x0 + (c.D + 1)))) * (1 + c.u) ≤ toR DM_t1 ∧
    (c.dmu / (c.b * c.D)) / (c.x0 / c.D + (1 + c.u)) * (1 + c.u) ≤ toR dmu_q := by
  set x1e := (c.b2 * x0_eval + (c.D + 1)) / c.b1
  set x2e := ((c.b2 - 1) * x0_eval + 2 * (c.D + 1)) / c.b1
  have hDne : c.D ≠ 0 := ne_of_gt c.hD_pos
  have hbne : c.b ≠ 0 := ne_of_gt c.hb_pos
  have h1pu : 1 + c.u ≤ toR (Nat.add S uR) := by rw [toR_add, toR_S]; linarith only [huR]
  have h1pu_pos : 0 < 1 + c.u := by linarith only [c.hu_pos]
  have hx1e_ge2 : 2 ≤ x1e := by
    dsimp only [x1e]; rw [le_div_iff₀ c.hb1_pos]; nlinarith only [c.hb1_eq, c.hb2_eq, c.hb_le, c.hb2_pos, hx0e_gt1]
  have hx1e_pos : 0 < x1e := by linarith only [hx1e_ge2]
  have hx2e_nn : 0 ≤ x2e := by
    dsimp only [x2e]; have hb2m : 0 ≤ c.b2 - 1 := by linarith only [c.hb2_eq, c.hb_ge3]
    exact div_nonneg (by nlinarith only [hb2m, hx0e_gt1, c.hD_pos]) (le_of_lt c.hb1_pos)
  have hx1_ge2 : 2 ≤ c.x1 := by
    unfold H3Ctx.x1; rw [le_div_iff₀ c.hb1_pos]; nlinarith only [c.hb1_eq, c.hb2_eq, c.hb_le, c.hb2_pos, c.hx0_gt1]
  have hx1_pos : 0 < c.x1 := by linarith only [hx1_ge2]
  have hx2_nn : 0 ≤ c.x2 := by
    unfold H3Ctx.x2; have hb2m : 0 ≤ c.b2 - 1 := by linarith only [c.hb2_eq, c.hb_ge3]
    exact div_nonneg (by nlinarith only [hb2m, c.hx0_gt1, c.hD_pos]) (le_of_lt c.hb1_pos)
  have hDml_nn : 0 ≤ c.D * max 0 (2 * c.x0 - (c.D + 2)) / (c.x0 * (c.x0 + (c.D + 1))) :=
    div_nonneg (mul_nonneg (le_of_lt c.hD_pos) (le_max_left _ _))
      (mul_nonneg (by linarith only [c.hx0_gt1]) (by linarith only [c.hx0_gt1, c.hD_pos]))
  have hDMt1 : c.w * (c.D * max 0 (2 * c.x0 - (c.D + 2)) / (c.x0 * (c.x0 + (c.D + 1)))) * (1 + c.u) ≤ toR DM_t1 := by
    rw [hDMt1_def, mul_assoc]
    exact fmulHi_sound (le_of_lt c.hw_pos) hwR (mul_nonneg hDml_nn (le_of_lt h1pu_pos))
      (fmulHi_sound hDml_nn hDml (le_of_lt h1pu_pos) h1pu)
  have hMt1 : (c.abar / c.D) * (c.w * (c.D * max 0 (2 * c.x0 - (c.D + 2)) / (c.x0 * (c.x0 + (c.D + 1)))) * (1 + c.u)) ≤ toR M_t1 := by
    rw [hMt1_def]
    exact fmulHi_sound (div_nonneg (le_of_lt c.habar_pos) (le_of_lt c.hD_pos)) habD
      (mul_nonneg (mul_nonneg (le_of_lt c.hw_pos) hDml_nn) (le_of_lt h1pu_pos)) hDMt1
  have hx0pS_pos : 0 < x0pS := by rw [hx0pS]; change 0 < x0D_lo + (65536 + uL); omega
  have hx0pS_le : toR x0pS ≤ c.x0 / c.D + (1 + c.u) := by rw [hx0pS, toR_add, toR_add, toR_S]; linarith only [hx0D_lo, huL]
  have hdmu_q : (c.dmu / (c.b * c.D)) / (c.x0 / c.D + (1 + c.u)) * (1 + c.u) ≤ toR dmu_q := by
    rw [hdmuq_def]
    have hdiv : (c.dmu / (c.b * c.D)) / (c.x0 / c.D + (1 + c.u)) ≤ toR (fdivHi dmuD_hi x0pS) :=
      fdivHi_sound (div_nonneg c.dmu_nonneg (mul_nonneg (le_of_lt c.hb_pos) (le_of_lt c.hD_pos))) hdmuD hx0pS_le hx0pS_pos
    exact fmulHi_sound (div_nonneg (div_nonneg c.dmu_nonneg (mul_nonneg (le_of_lt c.hb_pos) (le_of_lt c.hD_pos)))
      (le_of_lt (lt_of_lt_of_le (toR_pos hx0pS_pos) hx0pS_le))) hdiv (le_of_lt h1pu_pos) h1pu
  have habx0_le : c.abar / c.x0 ≤ toR ab_x0 := by
    have hle1 : c.abar / c.x0 ≤ 1 := by
      rw [div_le_one (by linarith only [c.hx0_gt1]), c.hx0_eq, c.habar_eq]
      nlinarith only [c.ht_pos, c.hh0_pos]
    rcases Nat.eq_zero_or_pos x0D_lo with h0 | hpos
    · rw [habx0_0 h0, toR_S]; exact hle1
    · rw [habx0_pos hpos, toR_nmin]; refine le_min (by rw [toR_S]; exact hle1) ?_
      have hrew : c.abar / c.x0 = (c.abar / c.D) / (c.x0 / c.D) := by field_simp [hDne]
      rw [hrew]; exact fdivHi_sound (div_nonneg (le_of_lt c.habar_pos) (le_of_lt c.hD_pos)) habD hx0D_lo hpos
  have hMt2 : (c.abar / c.x0) * ((c.dmu / (c.b * c.D)) / (c.x0 / c.D + (1 + c.u)) * (1 + c.u)) ≤ toR M_t2 := by
    rw [hMt2_def]
    exact fmulHi_sound (div_nonneg (le_of_lt c.habar_pos) (by linarith only [c.hx0_gt1])) habx0_le
      (mul_nonneg (div_nonneg (div_nonneg c.dmu_nonneg (mul_nonneg (le_of_lt c.hb_pos) (le_of_lt c.hD_pos)))
        (add_nonneg (div_nonneg (by linarith only [c.hx0_gt1]) (le_of_lt c.hD_pos)) (le_of_lt h1pu_pos))) (le_of_lt h1pu_pos)) hdmu_q
  have hMc_rew : (c.abar / c.b) * (c.b3 * (c.D + 1) * x2e / (c.D * (x1e + (c.D + 1))) * (1 / x1e)) =
      ((c.b3 / c.b) * (1 + c.u) * ((c.abar / c.D) / (x1e / c.D + (1 + c.u)))) * (x2e / x1e) := by
    have h1 : x1e / c.D + (1 + c.u) = (x1e + (c.D + 1)) / c.D := by unfold H3Ctx.u; field_simp [hDne]
    rw [h1]; unfold H3Ctx.u
    field_simp [hbne, hDne, ne_of_gt hx1e_pos, show x1e + (c.D + 1) ≠ 0 by linarith only [hx1e_pos, c.hD_pos]]
  have hyx_nn : 0 ≤ (c.abar / c.D) / (x1e / c.D + (1 + c.u)) :=
    div_nonneg (div_nonneg (le_of_lt c.habar_pos) (le_of_lt c.hD_pos))
      (add_nonneg (div_nonneg (le_of_lt hx1e_pos) (le_of_lt c.hD_pos)) (le_of_lt h1pu_pos))
  have hMc_base : (c.b3 / c.b) * (1 + c.u) * ((c.abar / c.D) / (x1e / c.D + (1 + c.u))) ≤ toR Mc_base_hi := by
    rw [hMc_def]
    have h1 : (c.b3 / c.b) * (1 + c.u) ≤ toR (fmulHi b3_b_hi (Nat.add S uR)) :=
      fmulHi_sound (div_nonneg c.hb3_nn (le_of_lt c.hb_pos)) hb3 (le_of_lt h1pu_pos) h1pu
    exact fmulHi_sound (mul_nonneg (div_nonneg c.hb3_nn (le_of_lt c.hb_pos)) (le_of_lt h1pu_pos)) h1 hyx_nn hyx1
  have hMc_base_nn : 0 ≤ (c.b3 / c.b) * (1 + c.u) * ((c.abar / c.D) / (x1e / c.D + (1 + c.u))) :=
    mul_nonneg (mul_nonneg (div_nonneg c.hb3_nn (le_of_lt c.hb_pos)) (le_of_lt h1pu_pos)) hyx_nn
  have ht1_nn : 0 ≤ (c.abar / c.D) * (c.w * (c.D * max 0 (2 * c.x0 - (c.D + 2)) / (c.x0 * (c.x0 + (c.D + 1)))) * (1 + c.u)) :=
    mul_nonneg (div_nonneg (le_of_lt c.habar_pos) (le_of_lt c.hD_pos)) (mul_nonneg (mul_nonneg (le_of_lt c.hw_pos) hDml_nn) (le_of_lt h1pu_pos))
  have ht2_nn : 0 ≤ (c.abar / c.x0) * ((c.dmu / (c.b * c.D)) / (c.x0 / c.D + (1 + c.u)) * (1 + c.u)) :=
    mul_nonneg (div_nonneg (le_of_lt c.habar_pos) (by linarith only [c.hx0_gt1]))
      (mul_nonneg (div_nonneg (div_nonneg c.dmu_nonneg (mul_nonneg (le_of_lt c.hb_pos) (le_of_lt c.hD_pos)))
        (add_nonneg (div_nonneg (by linarith only [c.hx0_gt1]) (le_of_lt c.hD_pos)) (le_of_lt h1pu_pos))) (le_of_lt h1pu_pos))
  have hM1_nn : 0 ≤ (c.abar / (c.b * c.C1)) * (c.Mlin_ub + (1 - 1 / c.x1) * c.Mc_ub) := by
    rw [c.M_norm_ident (1 - 1 / c.x1)]
    have h1 : 0 ≤ 1 - 1 / c.x1 := by
      have hdiv1 : 1 / c.x1 ≤ 1 := by rw [div_le_one hx1_pos]; linarith only [hx1_ge2]
      linarith only [hdiv1]
    have ht3 : 0 ≤ (c.abar / c.b) * (1 / c.x1 + (1 - 1 / c.x1) * (c.b3 * (c.D + 1) * c.x2 / (c.D * (c.x1 + (c.D + 1))) * (1 / c.x1))) :=
      mul_nonneg (div_nonneg (le_of_lt c.habar_pos) (le_of_lt c.hb_pos))
        (add_nonneg (div_nonneg zero_le_one (le_of_lt hx1_pos))
          (mul_nonneg h1 (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg c.hb3_nn (by linarith only [c.hD_pos])) hx2_nn)
            (mul_nonneg (le_of_lt c.hD_pos) (by linarith only [hx1_pos, c.hD_pos]))) (div_nonneg zero_le_one (le_of_lt hx1_pos)))))
    linarith only [ht1_nn, ht2_nn, ht3]
  have hM2_nn : 0 ≤ (c.abar / (c.b * c.C1)) * (c.Mlin_ub + 1 * c.Mc_ub) := by
    rw [c.M_norm_ident 1]
    have ht3 : 0 ≤ (c.abar / c.b) * (1 / c.x1 + 1 * (c.b3 * (c.D + 1) * c.x2 / (c.D * (c.x1 + (c.D + 1))) * (1 / c.x1))) :=
      mul_nonneg (div_nonneg (le_of_lt c.habar_pos) (le_of_lt c.hb_pos))
        (add_nonneg (div_nonneg zero_le_one (le_of_lt hx1_pos))
          (mul_nonneg zero_le_one (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg c.hb3_nn (by linarith only [c.hD_pos])) hx2_nn)
            (mul_nonneg (le_of_lt c.hD_pos) (by linarith only [hx1_pos, c.hD_pos]))) (div_nonneg zero_le_one (le_of_lt hx1_pos)))))
    linarith only [ht1_nn, ht2_nn, ht3]
  have hx1_def : (c.b2 * c.x0 + (c.D + 1)) / c.b1 = c.x1 := rfl
  have hx2_def : ((c.b2 - 1) * c.x0 + 2 * (c.D + 1)) / c.b1 = c.x2 := rfl
  have hx1e_def : (c.b2 * x0_eval + (c.D + 1)) / c.b1 = x1e := rfl
  have hx2e_def : ((c.b2 - 1) * x0_eval + 2 * (c.D + 1)) / c.b1 = x2e := rfl
  have hB1 : (c.abar / (c.b * c.C1)) * (c.Mlin_ub + (1 - 1 / c.x1) * c.Mc_ub) ≤ toR B1 := by
    rw [c.M_norm_ident (1 - 1 / c.x1), hB1_def, toR_add, toR_add, toR_add]
    have hf := f1_antitone c.hb_ge3 c.hb_le hx0e_gt1 hx0e_le
    dsimp only at hf
    rw [← c.hb1_eq, ← c.hb2_eq, ← c.hb3_eq, hx1_def, hx2_def, hx1e_def, hx2e_def] at hf
    have hstep := mul_le_mul_of_nonneg_left hf (div_nonneg (le_of_lt c.habar_pos) (le_of_lt c.hb_pos))
    have hsplit : (c.abar / c.b) * (1 / x1e + (1 - 1 / x1e) * (c.b3 * (c.D + 1) * x2e / (c.D * (x1e + (c.D + 1))) * (1 / x1e))) =
        (c.abar / c.b) / x1e + ((c.b3 / c.b) * (1 + c.u) * ((c.abar / c.D) / (x1e / c.D + (1 + c.u)))) * ((1 - 1 / x1e) * (x2e / x1e)) := by
      have h1 : (c.abar / c.b) * (1 / x1e) = (c.abar / c.b) / x1e := by ring
      have h2 : (c.abar / c.b) * ((1 - 1 / x1e) * (c.b3 * (c.D + 1) * x2e / (c.D * (x1e + (c.D + 1))) * (1 / x1e))) =
          (1 - 1 / x1e) * ((c.abar / c.b) * (c.b3 * (c.D + 1) * x2e / (c.D * (x1e + (c.D + 1))) * (1 / x1e))) := by ring
      rw [mul_add, h1, h2, hMc_rew]; ring
    have hf1_nn : 0 ≤ (1 - 1 / x1e) * (x2e / x1e) := by
      have : 1 / x1e ≤ 1 := by rw [div_le_one hx1e_pos]; linarith only [hx1e_ge2]
      exact mul_nonneg (by linarith only [this]) (div_nonneg hx2e_nn (le_of_lt hx1e_pos))
    have h4 := fmulHi_sound hMc_base_nn hMc_base hf1_nn hf1
    linarith only [hMt1, hMt2, hMt3, hstep, hsplit, h4]
  have hB2 : (c.abar / (c.b * c.C1)) * (c.Mlin_ub + 1 * c.Mc_ub) ≤ toR B2 := by
    rw [c.M_norm_ident 1, hB2_def, toR_add, toR_add, toR_add]
    have hf := f2_antitone c.hb_ge3 c.hb_le hx0e_gt1 hx0e_le
    dsimp only at hf
    rw [← c.hb1_eq, ← c.hb2_eq, ← c.hb3_eq, hx1_def, hx2_def, hx1e_def, hx2e_def] at hf
    have hstep := mul_le_mul_of_nonneg_left hf (div_nonneg (le_of_lt c.habar_pos) (le_of_lt c.hb_pos))
    have hsplit : (c.abar / c.b) * (1 / x1e + c.b3 * (c.D + 1) * x2e / (c.D * (x1e + (c.D + 1))) * (1 / x1e)) =
        (c.abar / c.b) / x1e + ((c.b3 / c.b) * (1 + c.u) * ((c.abar / c.D) / (x1e / c.D + (1 + c.u)))) * (x2e / x1e) := by
      rw [mul_add, hMc_rew]; ring
    have h4 := fmulHi_sound hMc_base_nn hMc_base (div_nonneg hx2e_nn (le_of_lt hx1e_pos)) hx2x1
    simp only [one_mul]
    linarith only [hMt1, hMt2, hMt3, hstep, hsplit, h4]
  exact ⟨hM1_nn, hB1, hM2_nn, hB2, hDMt1, hdmu_q⟩
private lemma BrD_bounds_sound {c : H3Ctx} {x0_eval : ℝ}
    {uL uR b3_b_hi x0D_lo x0pS x1D_lo bx1D_lo aD_lo dmu_x0_hi dmu_q DM_t1 f_ineq1_hi x2_x1_hi B1 B2
     DM_t3 DM_t2_base DM_t2 DMc_base_hi DM1 DM2 BrD1_dm BrD2_dm rD_hi BrD1 BrD2 : Nat}
    (hx0e_gt1 : 1 < x0_eval) (hx0e_le : x0_eval ≤ c.x0)
    (huL : toR uL ≤ c.u) (huR : c.u ≤ toR uR)
    (hb3 : c.b3 / c.b ≤ toR b3_b_hi)
    (hx0D_lo : toR x0D_lo ≤ c.x0 / c.D)
    (hx0pS : x0pS = Nat.add x0D_lo (Nat.add S uL))
    (hx1D_lo : toR x1D_lo ≤ ((c.b2 * x0_eval + (c.D + 1)) / c.b1) / c.D)
    (hbx1_pos : 0 < bx1D_lo) (hbx1_le : toR bx1D_lo ≤ c.b * ((c.b2 * x0_eval + (c.D + 1)) / c.b1) / c.D)
    (haD_lo : toR aD_lo ≤ c.aD)
    (hdmu_x0 : c.dmu / c.μ0 ≤ toR dmu_x0_hi)
    (hdmu_q : (c.dmu / (c.b * c.D)) / (c.x0 / c.D + (1 + c.u)) * (1 + c.u) ≤ toR dmu_q)
    (hDMt1 : c.w * (c.D * max 0 (2 * c.x0 - (c.D + 2)) / (c.x0 * (c.x0 + (c.D + 1)))) * (1 + c.u) ≤ toR DM_t1)
    (hf1 : (1 - 1 / ((c.b2 * x0_eval + (c.D + 1)) / c.b1)) *
      ((((c.b2 - 1) * x0_eval + 2 * (c.D + 1)) / c.b1) / ((c.b2 * x0_eval + (c.D + 1)) / c.b1)) ≤ toR f_ineq1_hi)
    (hx2x1 : (((c.b2 - 1) * x0_eval + 2 * (c.D + 1)) / c.b1) / ((c.b2 * x0_eval + (c.D + 1)) / c.b1) ≤ toR x2_x1_hi)
    (hM1 : (c.abar / (c.b * c.C1)) * (c.Mlin_ub + (1 - 1 / c.x1) * c.Mc_ub) ≤ toR B1)
    (hM2 : (c.abar / (c.b * c.C1)) * (c.Mlin_ub + 1 * c.Mc_ub) ≤ toR B2)
    (hDMt3_def : DM_t3 = fdivHi S bx1D_lo)
    (hDMt2b_def : DM_t2_base = fmulHi (fdivHi dmu_x0_hi x0pS) (Nat.add S uR))
    (hDMt2_0 : x0D_lo = 0 → DM_t2 = DM_t2_base)
    (hDMt2_pos : 0 < x0D_lo → DM_t2 = nmin DM_t2_base (fdivHi dmu_q x0D_lo))
    (hDMc_def : DMc_base_hi = fdivHi (fmulHi b3_b_hi (Nat.add S uR)) (Nat.add x1D_lo (Nat.add S uL)))
    (hDM1_def : DM1 = Nat.add (Nat.add (Nat.add DM_t1 DM_t2) DM_t3) (fmulHi DMc_base_hi f_ineq1_hi))
    (hDM2_def : DM2 = Nat.add (Nat.add (Nat.add DM_t1 DM_t2) DM_t3) (fmulHi DMc_base_hi x2_x1_hi))
    (hBrD1_dm_def : BrD1_dm = Nat.div (Nat.add (fmulHi (Nat.add S uR) DM1) 7) 8)
    (hBrD2_dm_def : BrD2_dm = Nat.div (Nat.add (fmulHi (Nat.add S uR) DM2) 7) 8)
    (hrD_pos : 0 < aD_lo → rD_hi = fdivHi S (Nat.mul 8 aD_lo))
    (hBrD1_0 : aD_lo = 0 → BrD1 = BrD1_dm)
    (hBrD1_pos : 0 < aD_lo → BrD1 = nmin (fmulHi B1 rD_hi) BrD1_dm)
    (hBrD2_0 : aD_lo = 0 → BrD2 = BrD2_dm)
    (hBrD2_pos : 0 < aD_lo → BrD2 = nmin (fmulHi B2 rD_hi) BrD2_dm) :
    (c.abar / (c.b * c.C1)) * (c.Mlin_ub + (1 - 1 / c.x1) * c.Mc_ub) / (8 * c.aD) ≤ toR BrD1 ∧
    (c.abar / (c.b * c.C1)) * (c.Mlin_ub + 1 * c.Mc_ub) / (8 * c.aD) ≤ toR BrD2 := by
  set x1e := (c.b2 * x0_eval + (c.D + 1)) / c.b1
  set x2e := ((c.b2 - 1) * x0_eval + 2 * (c.D + 1)) / c.b1
  have hDne : c.D ≠ 0 := ne_of_gt c.hD_pos
  have hbne : c.b ≠ 0 := ne_of_gt c.hb_pos
  have h1pu : 1 + c.u ≤ toR (Nat.add S uR) := by rw [toR_add, toR_S]; linarith
  have hx0pS_pos : 0 < x0pS := by rw [hx0pS]; change 0 < x0D_lo + (65536 + uL); omega
  have hx0pS_le : toR x0pS ≤ c.x0 / c.D + (1 + c.u) := by rw [hx0pS, toR_add, toR_add, toR_S]; linarith
  have hDMt2_base : (c.dmu / c.μ0) / (c.x0 / c.D + (1 + c.u)) * (1 + c.u) ≤ toR DM_t2_base := by
    rw [hDMt2b_def]
    have hμ0_pos : 0 < c.μ0 := by
      have : c.μ0 = c.b * c.x0 := by unfold H3Ctx.x0; rw [mul_div_cancel₀ _ hbne]
      rw [this]; exact mul_pos c.hb_pos (by linarith [c.hx0_gt1])
    have hdiv := fdivHi_sound (div_nonneg c.dmu_nonneg (le_of_lt hμ0_pos)) hdmu_x0 hx0pS_le hx0pS_pos
    exact fmulHi_sound (div_nonneg (div_nonneg c.dmu_nonneg (le_of_lt hμ0_pos))
      (le_of_lt (lt_of_lt_of_le (toR_pos hx0pS_pos) hx0pS_le))) hdiv (by linarith [c.hu_pos]) h1pu
  have hDMt2 : (c.dmu / c.μ0) / (c.x0 / c.D + (1 + c.u)) * (1 + c.u) ≤ toR DM_t2 := by
    rcases Nat.eq_zero_or_pos x0D_lo with h0 | hpos
    · rw [hDMt2_0 h0]; exact hDMt2_base
    · rw [hDMt2_pos hpos, toR_nmin]; refine le_min hDMt2_base ?_
      rw [c.dmu_div_mu0_eq]
      have hnum_nn : 0 ≤ (c.dmu / (c.b * c.D)) / (c.x0 / c.D + (1 + c.u)) * (1 + c.u) :=
        mul_nonneg (div_nonneg (div_nonneg c.dmu_nonneg (mul_nonneg (le_of_lt c.hb_pos) (le_of_lt c.hD_pos)))
          (le_of_lt (lt_of_lt_of_le (toR_pos hx0pS_pos) hx0pS_le))) (by linarith [c.hu_pos])
      exact fdivHi_sound hnum_nn hdmu_q hx0D_lo hpos
  have hDMt3 : 1 / (c.b * x1e / c.D) ≤ toR DM_t3 := by
    rw [hDMt3_def]; exact fdivHi_sound zero_le_one (by rw [toR_S]) hbx1_le hbx1_pos
  have hDMc : (c.b3 / c.b) * (1 + c.u) / (x1e / c.D + (1 + c.u)) ≤ toR DMc_base_hi := by
    rw [hDMc_def]
    have hnum := fmulHi_sound (div_nonneg c.hb3_nn (le_of_lt c.hb_pos)) hb3 (by linarith [c.hu_pos]) h1pu
    have hden_le : toR (Nat.add x1D_lo (Nat.add S uL)) ≤ x1e / c.D + (1 + c.u) := by
      rw [toR_add, toR_add, toR_S]; linarith
    have hden_pos : 0 < Nat.add x1D_lo (Nat.add S uL) := by change 0 < x1D_lo + (65536 + uL); omega
    exact fdivHi_sound (mul_nonneg (div_nonneg c.hb3_nn (le_of_lt c.hb_pos)) (by linarith [c.hu_pos])) hnum hden_le hden_pos
  have hx1e_ge2 : 2 ≤ x1e := by
    dsimp only [x1e]; rw [le_div_iff₀ c.hb1_pos]; nlinarith only [c.hb1_eq, c.hb2_eq, c.hb_le, c.hb2_pos, hx0e_gt1]
  have hx1e_pos : 0 < x1e := by linarith only [hx1e_ge2]
  have hx2e_nn : 0 ≤ x2e := by
    dsimp only [x2e]; have hb2m : 0 ≤ c.b2 - 1 := by linarith only [c.hb2_eq, c.hb_ge3]
    exact div_nonneg (by nlinarith only [hb2m, hx0e_gt1, c.hD_pos]) (le_of_lt c.hb1_pos)
  have hDMc_nn : 0 ≤ (c.b3 / c.b) * (1 + c.u) / (x1e / c.D + (1 + c.u)) :=
    div_nonneg (mul_nonneg (div_nonneg c.hb3_nn (le_of_lt c.hb_pos)) (by linarith only [c.hu_pos]))
      (add_nonneg (div_nonneg (le_of_lt hx1e_pos) (le_of_lt c.hD_pos)) (by linarith only [c.hu_pos]))
  have hx1_ge2 : 2 ≤ c.x1 := by
    unfold H3Ctx.x1; rw [le_div_iff₀ c.hb1_pos]; nlinarith only [c.hb1_eq, c.hb2_eq, c.hb_le, c.hb2_pos, c.hx0_gt1]
  have hx1_pos : 0 < c.x1 := by linarith only [hx1_ge2]
  have hDM_split : ∀ cm : ℝ,
      (c.D / c.b) * (1 / c.x1 + cm * (c.b3 * (c.D + 1) * c.x2 / (c.D * (c.x1 + (c.D + 1))) * (1 / c.x1))) =
        1 / (c.b * c.x1 / c.D) + cm * ((c.b3 / c.b) * (1 + c.u) / (c.x1 / c.D + (1 + c.u)) * (c.x2 / c.x1)) := by
    intro cm
    have h1 : c.x1 / c.D + (1 + c.u) = (c.x1 + (c.D + 1)) / c.D := by unfold H3Ctx.u; field_simp [hDne]
    rw [h1]; unfold H3Ctx.u
    field_simp [hbne, hDne, ne_of_gt hx1_pos, show c.x1 + (c.D + 1) ≠ 0 by linarith only [hx1_pos, c.hD_pos]]
  have hDM_split_e : ∀ cm : ℝ,
      (c.D / c.b) * (1 / x1e + cm * (c.b3 * (c.D + 1) * x2e / (c.D * (x1e + (c.D + 1))) * (1 / x1e))) =
        1 / (c.b * x1e / c.D) + cm * ((c.b3 / c.b) * (1 + c.u) / (x1e / c.D + (1 + c.u)) * (x2e / x1e)) := by
    intro cm
    have h1 : x1e / c.D + (1 + c.u) = (x1e + (c.D + 1)) / c.D := by unfold H3Ctx.u; field_simp [hDne]
    rw [h1]; unfold H3Ctx.u
    field_simp [hbne, hDne, ne_of_gt hx1e_pos, show x1e + (c.D + 1) ≠ 0 by linarith only [hx1e_pos, c.hD_pos]]
  have hx1_def : (c.b2 * c.x0 + (c.D + 1)) / c.b1 = c.x1 := rfl
  have hx2_def : ((c.b2 - 1) * c.x0 + 2 * (c.D + 1)) / c.b1 = c.x2 := rfl
  have hx1e_def : (c.b2 * x0_eval + (c.D + 1)) / c.b1 = x1e := rfl
  have hx2e_def : ((c.b2 - 1) * x0_eval + 2 * (c.D + 1)) / c.b1 = x2e := rfl
  have hDM1 : (c.D / c.abar) * ((c.abar / (c.b * c.C1)) * (c.Mlin_ub + (1 - 1 / c.x1) * c.Mc_ub)) ≤ toR DM1 := by
    rw [c.DM_norm_ident (1 - 1 / c.x1), hDM1_def, toR_add, toR_add, toR_add]
    have hf := f1_antitone c.hb_ge3 c.hb_le hx0e_gt1 hx0e_le
    dsimp only at hf; rw [← c.hb1_eq, ← c.hb2_eq, ← c.hb3_eq, hx1_def, hx2_def, hx1e_def, hx2e_def] at hf
    have hstep := mul_le_mul_of_nonneg_left hf (div_nonneg (le_of_lt c.hD_pos) (le_of_lt c.hb_pos))
    rw [hDM_split (1 - 1 / c.x1), hDM_split_e (1 - 1 / x1e)] at hstep
    have hf1_nn : 0 ≤ (1 - 1 / x1e) * (x2e / x1e) := by
      have : 1 / x1e ≤ 1 := by rw [div_le_one hx1e_pos]; linarith only [hx1e_ge2]
      exact mul_nonneg (by linarith only [this]) (div_nonneg hx2e_nn (le_of_lt hx1e_pos))
    have h4 := fmulHi_sound hDMc_nn hDMc hf1_nn hf1
    have hrew : (1 - 1 / x1e) * ((c.b3 / c.b) * (1 + c.u) / (x1e / c.D + (1 + c.u)) * (x2e / x1e)) =
        ((c.b3 / c.b) * (1 + c.u) / (x1e / c.D + (1 + c.u))) * ((1 - 1 / x1e) * (x2e / x1e)) := by ring
    linarith only [hDMt1, hDMt2, hDMt3, hstep, h4, hrew]
  have hDM2 : (c.D / c.abar) * ((c.abar / (c.b * c.C1)) * (c.Mlin_ub + 1 * c.Mc_ub)) ≤ toR DM2 := by
    rw [c.DM_norm_ident 1, hDM2_def, toR_add, toR_add, toR_add]
    have hf := f2_antitone c.hb_ge3 c.hb_le hx0e_gt1 hx0e_le
    dsimp only at hf; rw [← c.hb1_eq, ← c.hb2_eq, ← c.hb3_eq, hx1_def, hx2_def, hx1e_def, hx2e_def] at hf
    have hstep := mul_le_mul_of_nonneg_left hf (div_nonneg (le_of_lt c.hD_pos) (le_of_lt c.hb_pos))
    have hstep' : (c.D / c.b) * (1 / c.x1 + 1 * (c.b3 * (c.D + 1) * c.x2 / (c.D * (c.x1 + (c.D + 1))) * (1 / c.x1))) ≤
        (c.D / c.b) * (1 / x1e + 1 * (c.b3 * (c.D + 1) * x2e / (c.D * (x1e + (c.D + 1))) * (1 / x1e))) := by
      simpa only [one_mul] using hstep
    rw [hDM_split 1, hDM_split_e 1] at hstep'
    have h4 := fmulHi_sound hDMc_nn hDMc (div_nonneg hx2e_nn (le_of_lt hx1e_pos)) hx2x1
    simp only [one_mul] at hstep' ⊢
    linarith only [hDMt1, hDMt2, hDMt3, hstep', h4]
  have hdiv_rew : ∀ M : ℝ, M / (8 * c.aD) = ((1 + c.u) * ((c.D / c.abar) * M)) / 8 := by
    intro M; unfold H3Ctx.aD H3Ctx.u
    have habne : c.abar ≠ 0 := ne_of_gt c.habar_pos
    have hD1ne : c.D + 1 ≠ 0 := by linarith [c.hD_pos]
    field_simp [hDne, habne, hD1ne]
  have hBrD_helper : ∀ (M : ℝ) (B DM BrD_dm BrD : Nat),
      0 ≤ M → M ≤ toR B → (c.D / c.abar) * M ≤ toR DM →
      BrD_dm = Nat.div (Nat.add (fmulHi (Nat.add S uR) DM) 7) 8 →
      (aD_lo = 0 → BrD = BrD_dm) →
      (0 < aD_lo → BrD = nmin (fmulHi B rD_hi) BrD_dm) →
      M / (8 * c.aD) ≤ toR BrD := by
    intro M B DM BrD_dm BrD hM_nn hMB hMDM hdm h0 hpos
    have hdm_le : M / (8 * c.aD) ≤ toR BrD_dm := by
      rw [hdiv_rew M, hdm]
      have hprod : (1 + c.u) * ((c.D / c.abar) * M) ≤ toR (fmulHi (Nat.add S uR) DM) :=
        fmulHi_sound (by linarith [c.hu_pos]) h1pu
          (mul_nonneg (div_nonneg (le_of_lt c.hD_pos) (le_of_lt c.habar_pos)) hM_nn) hMDM
      exact toR_div_ceil_const (c := 8) (by norm_num) hprod
    rcases Nat.eq_zero_or_pos aD_lo with ha0 | hapos
    · rw [h0 ha0]; exact hdm_le
    · rw [hpos hapos, toR_nmin]; refine le_min ?_ hdm_le
      have hrD : 1 / (8 * c.aD) ≤ toR rD_hi := by
        rw [hrD_pos hapos]
        have hden : toR (Nat.mul 8 aD_lo) ≤ 8 * c.aD := by rw [toR_mul_nat]; push_cast; linarith
        exact fdivHi_sound zero_le_one (by rw [toR_S]) hden (by change 0 < 8 * aD_lo; omega)
      have haD_pos : 0 < c.aD := div_pos c.habar_pos (by linarith [c.hD_pos])
      rw [show M / (8 * c.aD) = M * (1 / (8 * c.aD)) by ring]
      exact fmulHi_sound hM_nn hMB (div_nonneg zero_le_one (by linarith)) hrD
  have hC1 : 0 < c.C1 := mul_pos c.hb1_pos c.hb2_pos
  have hx2_nn : 0 ≤ c.x2 := by
    unfold H3Ctx.x2; have hb2m : 0 ≤ c.b2 - 1 := by linarith only [c.hb2_eq, c.hb_ge3]
    exact div_nonneg (by nlinarith only [hb2m, c.hx0_gt1, c.hD_pos]) (le_of_lt c.hb1_pos)
  have hMlin_nn : 0 ≤ c.Mlin_ub := by
    unfold H3Ctx.Mlin_ub
    have ht1 : 0 ≤ max 0 (2 * c.x0 - (c.D + 2)) / (c.x0 * (c.x0 + (c.D + 1))) :=
      div_nonneg (le_max_left _ _) (mul_nonneg (by linarith only [c.hx0_gt1]) (by linarith only [c.hx0_gt1, c.hD_pos]))
    have ht2 : 0 ≤ c.dmu / (c.x0 * (c.x0 + (c.D + 1))) :=
      div_nonneg c.dmu_nonneg (mul_nonneg (by linarith only [c.hx0_gt1]) (by linarith only [c.hx0_gt1, c.hD_pos]))
    exact add_nonneg (mul_nonneg (add_nonneg ht1 ht2) (div_nonneg (mul_nonneg (le_of_lt hC1) (by linarith only [c.hD_pos])) (le_of_lt c.hD_pos)))
      (div_nonneg (le_of_lt hC1) (le_of_lt hx1_pos))
  have hMc_nn : 0 ≤ c.Mc_ub := by
    unfold H3Ctx.Mc_ub
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg c.hb3_nn (by linarith only [c.hD_pos])) hx2_nn)
      (mul_nonneg (le_of_lt c.hD_pos) (by linarith only [hx1_pos, c.hD_pos]))) (div_nonneg (le_of_lt hC1) (le_of_lt hx1_pos))
  have hM1_nn : 0 ≤ (c.abar / (c.b * c.C1)) * (c.Mlin_ub + (1 - 1 / c.x1) * c.Mc_ub) := by
    have h1m : 0 ≤ 1 - 1 / c.x1 := by
      have hdiv1 : 1 / c.x1 ≤ 1 := by rw [div_le_one hx1_pos]; linarith only [hx1_ge2]
      linarith only [hdiv1]
    exact mul_nonneg (div_nonneg (le_of_lt c.habar_pos) (mul_nonneg (le_of_lt c.hb_pos) (le_of_lt hC1)))
      (add_nonneg hMlin_nn (mul_nonneg h1m hMc_nn))
  have hM2_nn : 0 ≤ (c.abar / (c.b * c.C1)) * (c.Mlin_ub + 1 * c.Mc_ub) :=
    mul_nonneg (div_nonneg (le_of_lt c.habar_pos) (mul_nonneg (le_of_lt c.hb_pos) (le_of_lt hC1)))
      (add_nonneg hMlin_nn (mul_nonneg zero_le_one hMc_nn))
  exact ⟨hBrD_helper _ B1 DM1 BrD1_dm BrD1 hM1_nn hM1 hDM1 hBrD1_dm_def hBrD1_0 hBrD1_pos,
         hBrD_helper _ B2 DM2 BrD2_dm BrD2 hM2_nn hM2 hDM2 hBrD2_dm_def hBrD2_0 hBrD2_pos⟩
set_option maxHeartbeats 2000000 in
private lemma checkLeafCore_sound
    {omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar : Nat}
    {rows4 : List ZRow4} {rows6 : List ZRow6} {zL : ℝ} {zR? : Option ℝ}
    {mode : Nat} {isL2 : Bool} {wL wR sL sR yL yR qL qR pL pR : Nat} {c : H3Ctx}
    (hzt : ZTableValid (.mk omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar rows4 rows6) zL zR?)
    (hzL : zL ≤ c.z) (hzR : ∀ zR, zR? = some zR → c.z ≤ zR)
    (hb : InBox tstar mode wL wR sL sR yL yR qL qR c)
    (hpL_def : pL = fmulLo wL sL) (hpR_def : pR = nmin INV7 (fmulHi wR sR))
    (hok : checkLeafCore omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar
      rows4 rows6 mode isL2 wL wR sL sR yL yR qL qR pL pR = true) :
    c.Goal := by
  have hwR_pos := hb.hwR_pos
  obtain ⟨hpL_le, hpR_ge, hpLR, hpR_le, huL_orig, huR_orig⟩ := hb.hp_bounds
  rw [← hpL_def] at hpL_le hpLR huL_orig
  rw [← hpR_def] at hpR_ge hpLR hpR_le huR_orig
  obtain ⟨hwLR, hwR_le, hsLR, hsRS, hyLR, hyRS, hqLR, hqRS, hwL, hwR, hsL, hsR, hyL, hyR, q, hqL, hqR, hmode⟩ := hb
  have ⟨hz1, h_u1, homR_hi, homR_lo, homR_hi_lo, hfeR_hi, hdRdA_hi, hsum_hi, hzdA5_hi, h_u2, h_u3⟩ := hzt
  clear h_u1 h_u2 h_u3
  unfold checkLeafCore at hok
  replace hok := letN_bind hok; obtain ⟨uL, huL_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨uR, huR_def, hok⟩ := hok
  replace hok := letB_bind hok; obtain ⟨isE, hisE_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨tL_abs, htL_abs_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨t_hi_abs, ht_hi_abs_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨tL_frac, htL_frac_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨t_hi_frac, ht_hi_frac_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨betaL, hbetaL_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨betaR, hbetaR_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨h0m_lo, hh0m_lo_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨h0m_hi, hh0m_hi_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨h0_actual_hi, hh0_act_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨bD_lo, hbD_lo_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨bD_hi, hbD_hi_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨b2D_hi, hb2D_hi_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨b3_b_hi, hb3_b_hi_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨b1_b_lo, hb1_b_lo_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨b1_b_hi, hb1_b_hi_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨b2_b1_lo, hb2_b1_lo_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨b2_b1_hi, hb2_b1_hi_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨inv_b1_lo, hinv_b1_lo_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨inv_b1_hi, hinv_b1_hi_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨rhou_a, hrhou_a_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨rho_hi, hrho_hi_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨rhou_hi, hrhou_hi_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨tfh, htfh_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨x0D_lo_a, hx0D_lo_a_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨x0D_lo_b, hx0D_lo_b_def, hok⟩ := hok
  replace hok := letB_bind hok; obtain ⟨use_b, huse_b_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨x0D_lo, hx0D_lo_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨x0evalD_hi, hx0evalD_hi_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨x0_lo_abs, hx0_lo_abs_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨x0m1_lo_abs, hx0m1_lo_abs_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨tD_hi, htD_hi_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨x0D_hi, hx0D_hi_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨dm_fb, hdm_fb_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨D_mlin_ex, hD_mlin_ex_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨abD_hi, habD_hi_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨aD_lo, haD_lo_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨aD_hi, haD_hi_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨b0_base, hb0_base_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨b0_x0m1, hb0_x0m1_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨rhob0_base, hrhob0_base_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨rhob0_x0m1, hrhob0_x0m1_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨b0_x0, hb0_x0_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨rhob0_x0, hrhob0_x0_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨dmu_x0_U, hdmu_x0_U_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨dmuD_U, hdmuD_U_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨dmu_x0_hi, hdmu_x0_hi_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨dmuD_hi, hdmuD_hi_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨x0pS, hx0pS_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨XB_hi, hXB_hi_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨rhoXB_hi, hrhoXB_hi_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨x1D_lo, hx1D_lo_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨x1D_hi, hx1D_hi_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨den_Mc, hden_Mc_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨y_over_x1pD, hy_over_x1pD_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨b2_min, hb2_min_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨b1x1D_lo, hb1x1D_lo_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨bx1D_lo, hbx1D_lo_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨M_t3, hM_t3_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨x2_x1_hi, hx2_x1_hi_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨one_m_invx1_hi, hone_m_invx1_hi_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨b1D_lo, hb1D_lo_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨f_ineq1_hi, hf_ineq1_hi_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨DM_t1, hDM_t1_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨M_t1, hM_t1_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨ab_x0, hab_x0_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨dmu_q, hdmu_q_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨M_t2, hM_t2_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨Mc_base_hi, hMc_base_hi_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨B1, hB1_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨B2, hB2_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨y_lo_lb, hy_lo_lb_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨ell_hi, hell_hi_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨b_ydiff_base, hb_ydiff_base_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨bBa_lin, hbBa_lin_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨K_hi, hK_hi_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨bBa_ub, hbBa_ub_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨five_p_y, hfive_p_y_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨c1b, hc1b_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨c2b, hc2b_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨qz, hqz_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨qc, hqc_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨qfz, hqfz_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨qfc, hqfc_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨qdz, hqdz_def, hok⟩ := hok
  replace hok := letN_bind hok; obtain ⟨qdc, hqdc_def, hok⟩ := hok
  have huL : toR uL ≤ c.u := by rw [huL_def]; exact huL_orig
  have huR : c.u ≤ toR uR := by rw [huR_def]; exact huR_orig
  have huR_S : uR ≤ S := by rw [huR_def]; exact uR_le_S hpR_le
  have ht_bounds : toR tL_abs ≤ c.t ∧ (isE = true → c.t ≤ toR t_hi_abs) ∧
      toR tL_frac * (1 - c.y) ≤ c.t * c.u ∧
      (isE = false → c.t * c.u ≤ toR t_hi_frac * (1 - c.y) ∧ t_hi_frac ≤ S) ∧
      tL_frac ≤ S := by
    cases mode with
    | zero =>
      rw [htL_abs_def, ht_hi_abs_def, htL_frac_def, ht_hi_frac_def]
      refine ⟨(by change toR (fmulLo qL TCUT) ≤ c.t; rw [hmode]; exact fmulLo_sound hqL (le_refl _)),
              (fun _ => by change c.t ≤ toR (fmulHi qR TCUT); rw [hmode]; exact fmulHi_sound (le_trans (toR_nonneg _) hqL) hqR (toR_nonneg _) (le_refl _)),
              (by change toR 0 * (1 - c.y) ≤ c.t * c.u; rw [toR_zero, zero_mul]; exact mul_nonneg (le_of_lt c.ht_pos) (le_of_lt c.hu_pos)),
              (fun hf => by rw [hisE_def] at hf; cases hf),
              Nat.zero_le S⟩
    | succ m1 =>
      cases m1 with
      | zero =>
        rw [htL_abs_def, ht_hi_abs_def, htL_frac_def, ht_hi_frac_def]
        refine ⟨(by change toR (Nat.add TCUT (fmulLo qL (Nat.sub tstar TCUT))) ≤ c.t; rw [toR_add, hmode]; linarith only [fmulLo_sound hqL (le_refl (toR (Nat.sub tstar TCUT)))]),
                (fun _ => by change c.t ≤ toR (Nat.add TCUT (fmulHi qR (Nat.sub tstar TCUT))); rw [toR_add, hmode]; linarith only [fmulHi_sound (le_trans (toR_nonneg _) hqL) hqR (toR_nonneg _) (le_refl (toR (Nat.sub tstar TCUT)))]),
                (by change toR 0 * (1 - c.y) ≤ c.t * c.u; rw [toR_zero, zero_mul]; exact mul_nonneg (le_of_lt c.ht_pos) (le_of_lt c.hu_pos)),
                (fun hf => by rw [hisE_def] at hf; cases hf),
                Nat.zero_le S⟩
      | succ _ =>
        rw [htL_abs_def, htL_frac_def, ht_hi_frac_def]
        refine ⟨hmode.1, (fun ht => by rw [hisE_def] at ht; cases ht),
                (by change toR qL * (1 - c.y) ≤ c.t * c.u; rw [hmode.2]; exact mul_le_mul_of_nonneg_right hqL (by linarith only [c.hy_lt1])),
                (fun _ => ⟨(by change c.t * c.u ≤ toR qR * (1 - c.y); rw [hmode.2]; exact mul_le_mul_of_nonneg_right hqR (by linarith only [c.hy_lt1])), hqRS⟩),
                le_trans hqLR hqRS⟩
  obtain ⟨htL_abs_le, ht_hi_abs_ge, htL_frac_le, ht_hi_frac_ge, htL_frac_S⟩ := ht_bounds
  have hbetaL : toR betaL ≤ c.β0 := by
    rw [hbetaL_def]; unfold H3Ctx.β0
    refine le_trans ?_ (beta_mono (toR_nonneg yL) hyL)
    have hnum : toR (Nat.mul 16 yL) = 16 * toR yL := by rw [toR_mul_nat]; norm_num
    have hden : toR (Nat.add (Nat.mul 16 yL) S) = 16 * toR yL + 1 := by rw [toR_add, toR_mul_nat, toR_S]; norm_num
    rw [← hden, ← hnum]; exact toR_fdivLo_le _ _
  have hbetaR : c.β0 ≤ toR betaR := by
    rw [hbetaR_def]; unfold H3Ctx.β0
    refine le_trans (beta_mono (le_of_lt c.hy_pos) hyR) ?_
    have hnum : toR (Nat.mul 16 yR) = 16 * toR yR := by rw [toR_mul_nat]; norm_num
    have hden : toR (Nat.add (Nat.mul 16 yR) S) = 16 * toR yR + 1 := by rw [toR_add, toR_mul_nat, toR_S]; norm_num
    rw [← hden, ← hnum]; exact toR_le_fdivHi _ _ (by change 0 < 16 * yR + 65536; omega)
  set h0_min := 1 - c.β0 * omR_z zL
  have hh0_min_pos : 0 < h0_min := by
    dsimp only [h0_min]
    have hmul := mul_le_mul (le_of_lt c.hβ0_lt1) (omR_z_le_3_8 hz1) (omR_z_nonneg hz1) zero_le_one
    linarith only [hmul]
  have hh0_min_le : h0_min ≤ c.h0 := by
    dsimp only [h0_min]; unfold H3Ctx.h0
    have hmul := mul_le_mul_of_nonneg_left (omR_z_anti hz1 hzL) (le_of_lt c.hβ0_pos)
    linarith only [hmul]
  have hh0m_lo : toR h0m_lo ≤ h0_min := by
    rw [hh0m_lo_def]; dsimp only [h0_min]
    rcases le_or_gt (fmulHi omR_hi betaR) S with hle | hgt
    · rw [toR_sub_eq hle, toR_S]
      have h1 : c.β0 * omR_z zL ≤ toR (fmulHi omR_hi betaR) := by
        rw [mul_comm]; exact fmulHi_sound (omR_z_nonneg hz1) homR_hi (le_of_lt c.hβ0_pos) hbetaR
      linarith only [h1]
    · have h0 : Nat.sub S (fmulHi omR_hi betaR) = 0 := by change S - fmulHi omR_hi betaR = 0; omega
      rw [h0, toR_zero]; exact le_of_lt hh0_min_pos
  have hh0m_hi : h0_min ≤ toR h0m_hi := by
    rw [hh0m_hi_def]; dsimp only [h0_min]
    have h1 : toR (fmulLo omR_lo betaL) ≤ c.β0 * omR_z zL := by
      rw [mul_comm]; exact fmulLo_sound homR_lo hbetaL
    have h2 : 1 - c.β0 * omR_z zL ≤ toR S - toR (fmulLo omR_lo betaL) := by rw [toR_S]; linarith only [h1]
    exact le_trans h2 (toR_sub_ge _ _)
  have hh0m_hi_S : h0m_hi ≤ S := by rw [hh0m_hi_def]; exact Nat.sub_le S _
  have hh0_act : c.h0 ≤ toR h0_actual_hi := by
    rw [hh0_act_def]; unfold H3Ctx.h0
    have hom_le : toR omR_hi_lo ≤ omR_z c.z := by
      cases zR? with
      | none => exact le_trans homR_hi_lo (omR_z_nonneg c.hz_ge1)
      | some zR => exact le_trans homR_hi_lo (omR_z_anti c.hz_ge1 (hzR zR rfl))
    have h1 : toR (fmulLo omR_hi_lo betaL) ≤ c.β0 * omR_z c.z := by
      rw [mul_comm]; exact fmulLo_sound hom_le hbetaL
    have h2 : 1 - c.β0 * omR_z c.z ≤ toR S - toR (fmulLo omR_hi_lo betaL) := by rw [toR_S]; linarith only [h1]
    exact le_trans h2 (toR_sub_ge _ _)
  have hh0_act_S : h0_actual_hi ≤ S := by rw [hh0_act_def]; exact Nat.sub_le S _
  have hIS : INV7 < S := by decide
  have hbD_lo : toR bD_lo ≤ c.b / c.D := by
    rw [hbD_lo_def, c.hbD_eq]
    have hden : 1 - c.p ≤ toR (Nat.sub S pL) := by rw [toR_sub_eq (by omega), toR_S]; linarith
    exact fdivLo_sound hsL (by linarith [c.hp_le]) hden
  have hbD_hi : c.b / c.D ≤ toR bD_hi := by
    rw [hbD_hi_def, c.hbD_eq]
    have hden : toR (Nat.sub S pR) ≤ 1 - c.p := by rw [toR_sub_eq (by omega), toR_S]; linarith
    exact fdivHi_sound (le_of_lt c.hs_pos) hsR hden (by change 0 < S - pR; omega)
  have h2wL_S : Nat.mul 2 wL ≤ S := by unfold S WMAX at *; change 2 * wL ≤ 65536; omega
  have h2wR_S : Nat.mul 2 wR ≤ S := by unfold S WMAX at *; change 2 * wR ≤ 65536; omega
  have hwR_S : wR ≤ S := by unfold S WMAX at *; omega
  have hwL_S : wL ≤ S := le_trans hwLR hwR_S
  have hb3_b_hi : c.b3 / c.b ≤ toR b3_b_hi := by
    rw [hb3_b_hi_def, c.hb3_eq, sub_div, div_self (ne_of_gt c.hb_pos)]
    have h1 : 1 - 3 / c.b ≤ toR S - toR (Nat.mul 3 wL) := by
      rw [toR_S, toR_mul_nat]; push_cast; unfold H3Ctx.w at hwL; linarith [show 3 / c.b = 3 * (1 / c.b) by ring]
    exact le_trans h1 (toR_sub_ge _ _)
  have hb1_b_lo : toR b1_b_lo ≤ c.b1 / c.b := by
    rw [hb1_b_lo_def, c.hb1_eq, sub_div, div_self (ne_of_gt c.hb_pos), toR_sub_eq hwR_S, toR_S]
    change 1 - toR wR ≤ 1 - c.w; linarith
  have hb1_b_hi : c.b1 / c.b ≤ toR b1_b_hi := by
    rw [hb1_b_hi_def, c.hb1_eq, sub_div, div_self (ne_of_gt c.hb_pos), toR_sub_eq hwL_S, toR_S]
    change 1 - c.w ≤ 1 - toR wL; linarith
  have hwR_lt1 : toR wR < 1 := by
    have : wR < S := by unfold S WMAX at *; omega
    have hlt : toR wR < toR S := by unfold toR; exact div_lt_div_of_pos_right (Nat.cast_lt.mpr this) (by norm_num)
    rwa [toR_S] at hlt
  have hb2_b1_lo : toR b2_b1_lo ≤ c.b2 / c.b1 := by
    rw [hb2_b1_lo_def]
    have hrew : c.b2 / c.b1 = (1 - 2 * c.w) / (1 - c.w) := by
      rw [c.hb2_eq, c.hb1_eq]; unfold H3Ctx.w
      have hbne : c.b ≠ 0 := ne_of_gt c.hb_pos; have hb1ne : c.b - 1 ≠ 0 := by linarith [c.hb_ge3]
      field_simp [hbne, hb1ne]
    rw [hrew]
    refine le_trans ?_ (b2_b1_anti hwR hwR_lt1)
    have hnum : toR (Nat.sub S (Nat.mul 2 wR)) = 1 - 2 * toR wR := by
      rw [toR_sub_eq h2wR_S, toR_S, toR_mul_nat]; push_cast; ring
    have hden : toR b1_b_lo = 1 - toR wR := by rw [hb1_b_lo_def, toR_sub_eq hwR_S, toR_S]
    rw [← hnum, ← hden]; exact toR_fdivLo_le _ _
  have hb2_b1_lo_S : b2_b1_lo ≤ S := by rw [hb2_b1_lo_def, hb1_b_lo_def]; exact b2_b1_lo_le_S hwR_le
  have hb2_b1_hi : c.b2 / c.b1 ≤ toR b2_b1_hi := by
    rw [hb2_b1_hi_def]
    have hrew : c.b2 / c.b1 = (1 - 2 * c.w) / (1 - c.w) := by
      rw [c.hb2_eq, c.hb1_eq]; unfold H3Ctx.w
      have hbne : c.b ≠ 0 := ne_of_gt c.hb_pos; have hb1ne : c.b - 1 ≠ 0 := by linarith [c.hb_ge3]
      field_simp [hbne, hb1ne]
    rw [hrew]
    refine le_trans (b2_b1_anti hwL (by linarith [c.hw_le])) ?_
    have hnum : toR (Nat.sub S (Nat.mul 2 wL)) = 1 - 2 * toR wL := by
      rw [toR_sub_eq h2wL_S, toR_S, toR_mul_nat]; push_cast; ring
    have hden : toR b1_b_hi = 1 - toR wL := by rw [hb1_b_hi_def, toR_sub_eq hwL_S, toR_S]
    rw [← hnum, ← hden]; exact toR_le_fdivHi _ _ (by rw [hb1_b_hi_def]; unfold S WMAX at *; change 0 < 65536 - wL; omega)
  have hinv_b1_lo : toR inv_b1_lo ≤ 1 / c.b1 := by
    rw [hinv_b1_lo_def]
    have hrew : 1 / c.b1 = c.w / (1 - c.w) := by
      rw [c.hb1_eq]; unfold H3Ctx.w
      have hbne : c.b ≠ 0 := ne_of_gt c.hb_pos; have hb1ne : c.b - 1 ≠ 0 := by linarith [c.hb_ge3]
      field_simp [hbne, hb1ne]
    rw [hrew]; refine le_trans ?_ (inv_b1_mono hwL (by linarith [c.hw_le]))
    have hden : toR b1_b_hi = 1 - toR wL := by rw [hb1_b_hi_def, toR_sub_eq hwL_S, toR_S]
    rw [← hden]; exact toR_fdivLo_le _ _
  have hinv_b1_hi : 1 / c.b1 ≤ toR inv_b1_hi := by
    rw [hinv_b1_hi_def]
    have hrew : 1 / c.b1 = c.w / (1 - c.w) := by
      rw [c.hb1_eq]; unfold H3Ctx.w
      have hbne : c.b ≠ 0 := ne_of_gt c.hb_pos; have hb1ne : c.b - 1 ≠ 0 := by linarith [c.hb_ge3]
      field_simp [hbne, hb1ne]
    rw [hrew]; refine le_trans (inv_b1_mono hwR hwR_lt1) ?_
    have hden : toR b1_b_lo = 1 - toR wR := by rw [hb1_b_lo_def, toR_sub_eq hwR_S, toR_S]
    rw [← hden]; exact toR_le_fdivHi _ _ (by rw [hb1_b_lo_def]; unfold S WMAX at *; change 0 < 65536 - wR; omega)
  have hrhou_a : c.ρ * c.u ≤ toR rhou_a := by
    rw [hrhou_a_def, c.hρu_eq]
    have hmax : max 0 (1 - c.b / c.D) ≤ toR (Nat.sub S bD_lo) := by
      rw [toR_sub_eq_max, toR_S]; exact max_le_max (le_refl 0) (by linarith)
    exact fmulHi_sound (le_of_lt c.hw_pos) hwR (le_max_left _ _) hmax
  have hrho_hi_pos : 0 < sL → c.ρ ≤ toR rho_hi := by
    intro hsL_pos
    rw [hrho_hi_def, c.hρ_eq]
    cases sL with
    | zero => omega
    | succ sL' =>
      rw [match_nat_pos]
      rcases le_total (1 - c.p - c.s) 0 with hneg | hpos
      · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hneg (le_of_lt c.hs_pos))]; exact toR_nonneg _
      · rw [max_eq_right (div_nonneg hpos (le_of_lt c.hs_pos))]
        have hnum : 1 - c.p - c.s ≤ toR (Nat.sub S (Nat.add pL (sL' + 1))) := by
          have h1 : 1 - c.p - c.s ≤ toR S - toR (Nat.add pL (sL' + 1)) := by rw [toR_S, toR_add]; linarith
          exact le_trans h1 (toR_sub_ge _ _)
        exact fdivHi_sound hpos hnum hsL (Nat.succ_pos sL')
  have hrhou_hi : c.ρ * c.u ≤ toR rhou_hi := by
    rw [hrhou_hi_def]
    cases sL with
    | zero => exact hrhou_a
    | succ sL' =>
      rw [match_nat_pos, toR_nmin]; refine le_min hrhou_a ?_
      rw [mul_comm]
      exact fmulHi_sound (le_of_lt c.hu_pos) huR (div_nonneg (le_max_left _ _) (le_of_lt c.hb_pos))
        (hrho_hi_pos (Nat.succ_pos sL'))
  set tf : ℝ := toR tL_frac * h0_min
  have htfh_le : toR tfh ≤ tf := by rw [htfh_def]; exact fmulLo_sound (le_refl _) hh0m_lo
  have htfh_S : tfh ≤ S := by
    rw [htfh_def]; exact fmulLo_le_S htL_frac_S (by rw [hh0m_lo_def]; exact Nat.sub_le S _)
  set x0_eval : ℝ := if use_b then 1 + c.D * c.y + c.D * (toR tL_frac * (1 - c.y)) * h0_min
                      else 1 + c.D * c.y + toR tL_abs * h0_min
  have hx0e_gt1 : 1 < x0_eval := by
    dsimp only [x0_eval]; cases use_b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have := mul_pos c.hD_pos c.hy_pos; have := mul_nonneg (toR_nonneg tL_abs) (le_of_lt hh0_min_pos); linarith
    · simp only [↓reduceIte]
      have h1 := mul_pos c.hD_pos c.hy_pos
      have h2 := mul_nonneg (mul_nonneg (le_of_lt c.hD_pos) (mul_nonneg (toR_nonneg tL_frac) (show 0 ≤ 1 - c.y by linarith only [c.hy_lt1]))) (le_of_lt hh0_min_pos)
      linarith only [h1, h2]
  have hx0e_le : x0_eval ≤ c.x0 := by
    dsimp only [x0_eval]; rw [c.hx0_eq]; cases use_b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 := mul_le_mul htL_abs_le hh0_min_le (le_of_lt hh0_min_pos) (le_of_lt c.ht_pos)
      linarith only [h1]
    · simp only [↓reduceIte]
      have hDt : c.D * (toR tL_frac * (1 - c.y)) ≤ c.t := by
        have h1 := mul_le_mul_of_nonneg_left htL_frac_le (le_of_lt c.hD_pos)
        have h2 : c.D * (c.t * c.u) = c.t := by unfold H3Ctx.u; field_simp [ne_of_gt c.hD_pos]
        linarith only [h1, h2]
      have h1 := mul_le_mul hDt hh0_min_le (le_of_lt hh0_min_pos) (le_of_lt c.ht_pos)
      linarith only [h1]
  have hx0e_b : use_b = true → x0_eval / c.D = c.u + c.y + tf * (1 - c.y) ∧ toR tfh ≤ tf ∧ tfh ≤ S := by
    intro hb'; refine ⟨?_, htfh_le, htfh_S⟩
    dsimp only [x0_eval, tf]; rw [hb']; simp only [↓reduceIte]
    unfold H3Ctx.u; field_simp [ne_of_gt c.hD_pos]
  have hx0e_a : use_b = false → x0_eval / c.D = c.y + c.u * (1 + toR tL_abs * h0_min) ∧ toR h0m_lo ≤ h0_min := by
    intro ha'; refine ⟨?_, hh0m_lo⟩
    dsimp only [x0_eval]; rw [ha']; simp only [Bool.false_eq_true, ↓reduceIte]
    unfold H3Ctx.u; field_simp [ne_of_gt c.hD_pos]; ring
  have hx0D_lo_a_le : toR x0D_lo_a ≤ c.y + c.u * (1 + toR tL_abs * h0_min) := by
    rw [hx0D_lo_a_def, toR_add]
    have h1 : toR (Nat.add S (fmulLo tL_abs h0m_lo)) ≤ 1 + toR tL_abs * h0_min := by
      rw [toR_add, toR_S]; linarith [fmulLo_sound (le_refl (toR tL_abs)) hh0m_lo]
    linarith [fmulLo_sound huL h1]
  have hx0D_lo_b_le : toR x0D_lo_b ≤ c.u + c.y + tf * (1 - c.y) := by
    rw [hx0D_lo_b_def, toR_add, toR_add]
    have h1 : toR (fmulLo (Nat.sub S tfh) yL) ≤ (1 - toR tfh) * c.y :=
      fmulLo_sound (by rw [toR_sub_eq htfh_S, toR_S]) hyL
    have h2 : toR tfh * (1 - c.y) ≤ tf * (1 - c.y) := mul_le_mul_of_nonneg_right htfh_le (by linarith only [c.hy_lt1])
    have h_alg : toR tfh + (1 - toR tfh) * c.y = c.y + toR tfh * (1 - c.y) := by ring
    linarith only [huL, h1, h2, h_alg]
  have hx0D_lo : toR x0D_lo ≤ x0_eval / c.D := by
    rw [hx0D_lo_def]; cases hub : use_b
    · rw [(hx0e_a hub).1]; exact hx0D_lo_a_le
    · rw [(hx0e_b hub).1]; exact hx0D_lo_b_le
  have hx0D_lo_x0 : toR x0D_lo ≤ c.x0 / c.D :=
    le_trans hx0D_lo (div_le_div_of_nonneg_right hx0e_le (le_of_lt c.hD_pos))
  have hx0evalD_hi : x0_eval / c.D ≤ toR x0evalD_hi := by
    have hle1u : x0_eval / c.D ≤ toR (Nat.add S uR) := by
      have h1 : x0_eval / c.D ≤ (c.D + 1) / c.D := div_le_div_of_nonneg_right (le_trans hx0e_le c.hx0_le) (le_of_lt c.hD_pos)
      have h2 : (c.D + 1) / c.D = 1 + c.u := by unfold H3Ctx.u; field_simp [ne_of_gt c.hD_pos]
      rw [toR_add, toR_S]; linarith
    rw [hx0evalD_hi_def]; cases hub : use_b
    · rw [toR_nmin]; refine le_min hle1u ?_
      rw [(hx0e_a hub).1, toR_add]
      have h1 : 1 + toR tL_abs * h0_min ≤ toR (Nat.add S (fmulHi tL_abs h0m_hi)) := by
        rw [toR_add, toR_S]
        linarith only [fmulHi_sound (toR_nonneg tL_abs) (le_refl _) (le_of_lt hh0_min_pos) hh0m_hi]
      have h1_nn : 0 ≤ 1 + toR tL_abs * h0_min := add_nonneg zero_le_one (mul_nonneg (toR_nonneg tL_abs) (le_of_lt hh0_min_pos))
      linarith only [hyR, fmulHi_sound (le_of_lt c.hu_pos) huR h1_nn h1]
    · simp only [letNN_eq, toR_nmin]; refine le_min hle1u ?_
      rw [(hx0e_b hub).1, toR_add, toR_add]
      set tfh_hi := fmulHi tL_frac h0m_hi
      have htf_le : tf ≤ toR tfh_hi := fmulHi_sound (toR_nonneg tL_frac) (le_refl _) (le_of_lt hh0_min_pos) hh0m_hi
      have htf_S : tfh_hi ≤ S := fmulHi_le_S htL_frac_S hh0m_hi_S
      have h1 : tf * (1 - c.y) ≤ toR tfh_hi * (1 - c.y) := mul_le_mul_of_nonneg_right htf_le (by linarith only [c.hy_lt1])
      have h2 : (1 - toR tfh_hi) * c.y ≤ toR (fmulHi (Nat.sub S tfh_hi) yR) := by
        have hsub : 1 - toR tfh_hi = toR (Nat.sub S tfh_hi) := by rw [toR_sub_eq htf_S, toR_S]
        rw [hsub]; exact fmulHi_sound (toR_nonneg _) (le_refl _) (le_of_lt c.hy_pos) hyR
      have h_alg : c.y + toR tfh_hi * (1 - c.y) = toR tfh_hi + (1 - toR tfh_hi) * c.y := by ring
      linarith only [huR, h1, h2, h_alg]
  have hx0_lo_abs_geS : S ≤ x0_lo_abs := by
    rw [hx0_lo_abs_def]; cases uR with
    | zero => change 65536 ≤ 65536 + _; omega
    | succ uR' =>
      rw [match_nat_pos]
      have hle := le_nmax_left (Nat.add (Nat.add S (fdivLo yL (uR' + 1))) (fmulLo tL_abs h0m_lo)) (fdivLo x0D_lo (uR' + 1))
      exact le_trans (Nat.le_add_right S _) (le_trans (Nat.le_add_right _ _) hle)
  have hx0_lo_abs : toR x0_lo_abs ≤ c.x0 := by
    rw [hx0_lo_abs_def]; cases hu0 : uR with
    | zero =>
      change toR (Nat.add S (fmulLo tL_abs h0m_lo)) ≤ c.x0
      rw [toR_add, toR_S, c.hx0_eq]
      have h1 : toR (fmulLo tL_abs h0m_lo) ≤ c.t * c.h0 := fmulLo_sound htL_abs_le (le_trans hh0m_lo hh0_min_le)
      have h2 : 0 ≤ c.D * c.y := mul_nonneg (le_of_lt c.hD_pos) (le_of_lt c.hy_pos)
      linarith only [h1, h2]
    | succ uR' =>
      rw [match_nat_pos, toR_nmax]; refine max_le ?_ ?_
      · rw [toR_add, toR_add, toR_S, c.hx0_eq]
        have h1 : toR (fdivLo yL (uR' + 1)) ≤ c.D * c.y := by
          have hrew : c.D * c.y = c.y / c.u := by unfold H3Ctx.u; rw [one_div, div_inv_eq_mul, mul_comm]
          rw [hrew]; exact fdivLo_sound hyL c.hu_pos (by rwa [hu0] at huR)
        have h2 : toR (fmulLo tL_abs h0m_lo) ≤ c.t * c.h0 := fmulLo_sound htL_abs_le (le_trans hh0m_lo hh0_min_le)
        linarith only [h1, h2]
      · have hrew : c.x0 = (c.x0 / c.D) / c.u := by unfold H3Ctx.u; rw [one_div, div_inv_eq_mul, div_mul_cancel₀ _ (ne_of_gt c.hD_pos)]
        rw [hrew]; exact fdivLo_sound hx0D_lo_x0 c.hu_pos (by rwa [hu0] at huR)
  have hx0m1_lo_abs : toR x0m1_lo_abs ≤ c.x0 - 1 := by
    rw [hx0m1_lo_abs_def]; cases hu0 : uR with
    | zero =>
      change toR (fmulLo tL_abs h0m_lo) ≤ c.x0 - 1
      rw [c.hx0_eq]
      have h1 : toR (fmulLo tL_abs h0m_lo) ≤ c.t * c.h0 := fmulLo_sound htL_abs_le (le_trans hh0m_lo hh0_min_le)
      have h2 : 0 ≤ c.D * c.y := mul_nonneg (le_of_lt c.hD_pos) (le_of_lt c.hy_pos)
      linarith only [h1, h2]
    | succ uR' =>
      rw [match_nat_pos, toR_nmax]; refine max_le ?_ ?_
      · rw [toR_add, c.hx0_eq]
        have h1 : toR (fdivLo yL (uR' + 1)) ≤ c.D * c.y := by
          have hrew : c.D * c.y = c.y / c.u := by unfold H3Ctx.u; rw [one_div, div_inv_eq_mul, mul_comm]
          rw [hrew]; exact fdivLo_sound hyL c.hu_pos (by rwa [hu0] at huR)
        have h2 : toR (fmulLo tL_abs h0m_lo) ≤ c.t * c.h0 := fmulLo_sound htL_abs_le (le_trans hh0m_lo hh0_min_le)
        linarith only [h1, h2]
      · have hrew : c.x0 - 1 = (c.y + c.t * c.u * c.h0) / c.u := by
          rw [c.hx0_eq]; unfold H3Ctx.u; field_simp [ne_of_gt c.hD_pos]; ring
        rw [hrew]
        have hnum : toR (Nat.add tfh (fmulLo (Nat.sub S tfh) yL)) ≤ c.y + c.t * c.u * c.h0 := by
          rw [toR_add]
          have h1 : toR (fmulLo (Nat.sub S tfh) yL) ≤ (1 - toR tfh) * c.y :=
            fmulLo_sound (by rw [toR_sub_eq htfh_S, toR_S]) hyL
          have h2 : toR tfh * (1 - c.y) ≤ tf * (1 - c.y) := mul_le_mul_of_nonneg_right htfh_le (by linarith only [c.hy_lt1])
          have h3 : tf * (1 - c.y) ≤ c.t * c.u * c.h0 := by
            dsimp only [tf]
            have h4 : toR tL_frac * (1 - c.y) * h0_min ≤ c.t * c.u * c.h0 :=
              mul_le_mul htL_frac_le hh0_min_le (le_of_lt hh0_min_pos) (mul_nonneg (le_of_lt c.ht_pos) (le_of_lt c.hu_pos))
            have h_alg : toR tL_frac * h0_min * (1 - c.y) = toR tL_frac * (1 - c.y) * h0_min := by ring
            linarith only [h4, h_alg]
          have h_alg : toR tfh + (1 - toR tfh) * c.y = c.y + toR tfh * (1 - c.y) := by ring
          linarith only [h1, h2, h3, h_alg]
        exact fdivLo_sound hnum c.hu_pos (by rwa [hu0] at huR)
  have htD_hi : c.t * c.u ≤ toR tD_hi := by
    rw [htD_hi_def]; cases hE : isE
    · obtain ⟨htu, _⟩ := ht_hi_frac_ge hE
      have h1my : 1 - c.y ≤ toR (Nat.sub S yL) := by rw [toR_sub_eq (le_trans hyLR hyRS), toR_S]; linarith
      exact le_trans htu (fmulHi_sound (toR_nonneg _) (le_refl _) (by linarith [c.hy_lt1]) h1my)
    · rw [toR_nmin]; refine le_min ?_ ?_
      · have h1my : 1 - c.y ≤ toR (Nat.sub S yL) := by rw [toR_sub_eq (le_trans hyLR hyRS), toR_S]; linarith
        linarith [c.htu_le]
      · exact fmulHi_sound (le_of_lt c.ht_pos) (ht_hi_abs_ge hE) (le_of_lt c.hu_pos) huR
  have hx0D_hi : c.x0 / c.D ≤ toR x0D_hi := by
    have hle1u : c.x0 / c.D ≤ toR (Nat.add S uR) := by
      have h1 : c.x0 / c.D ≤ (c.D + 1) / c.D := div_le_div_of_nonneg_right c.hx0_le (le_of_lt c.hD_pos)
      have h2 : (c.D + 1) / c.D = 1 + c.u := by unfold H3Ctx.u; field_simp [ne_of_gt c.hD_pos]
      rw [toR_add, toR_S]; linarith
    have hx0_div : c.x0 / c.D = c.y + c.u + (c.t * c.u) * c.h0 := by
      rw [c.hx0_eq]; unfold H3Ctx.u; field_simp [ne_of_gt c.hD_pos]; ring
    rw [hx0D_hi_def]; cases hE : isE
    · simp only [letNN_eq, toR_nmin]; refine le_min hle1u ?_
      obtain ⟨htu, htS⟩ := ht_hi_frac_ge hE
      set th_hi := fmulHi t_hi_frac h0_actual_hi
      have hth_S : th_hi ≤ S := fmulHi_le_S htS hh0_act_S
      rw [hx0_div, toR_add, toR_add]
      have h1 : (c.t * c.u) * c.h0 ≤ (toR t_hi_frac * toR h0_actual_hi) * (1 - c.y) := by
        have hm := mul_le_mul htu hh0_act (le_of_lt c.hh0_pos) (mul_nonneg (toR_nonneg _) (by linarith only [c.hy_lt1]))
        have h_alg : toR t_hi_frac * (1 - c.y) * toR h0_actual_hi = toR t_hi_frac * toR h0_actual_hi * (1 - c.y) := by ring
        linarith only [hm, h_alg]
      have h2 : (toR t_hi_frac * toR h0_actual_hi) * (1 - c.y) ≤ toR th_hi * (1 - c.y) :=
        mul_le_mul_of_nonneg_right (toR_le_fmulHi _ _) (by linarith only [c.hy_lt1])
      have h3 : (1 - toR th_hi) * c.y ≤ toR (fmulHi (Nat.sub S th_hi) yR) := by
        have hsub : 1 - toR th_hi = toR (Nat.sub S th_hi) := by rw [toR_sub_eq hth_S, toR_S]
        rw [hsub]; exact fmulHi_sound (toR_nonneg _) (le_refl _) (le_of_lt c.hy_pos) hyR
      have h_alg : c.y + toR th_hi * (1 - c.y) = toR th_hi + (1 - toR th_hi) * c.y := by ring
      linarith only [huR, h1, h2, h3, h_alg]
    · rw [toR_nmin]; refine le_min hle1u ?_
      rw [hx0_div, toR_add, toR_add]
      have h1 := fmulHi_sound (mul_nonneg (le_of_lt c.ht_pos) (le_of_lt c.hu_pos)) htD_hi (le_of_lt c.hh0_pos) hh0_act
      linarith
  have hD_mlin_ex := D_mlin_ex_sound huL hx0D_hi hdm_fb_def hD_mlin_ex_def
  have habD_hi : c.abar / c.D ≤ toR abD_hi := by rw [c.habar_div_D, habD_hi_def, toR_add]; linarith
  have haD_lo : toR aD_lo ≤ c.aD := by
    rw [haD_lo_def, c.haD_eq]
    refine le_trans ?_ (aD_mono (toR_nonneg yL) hyL (le_of_lt c.hy_lt1) (toR_nonneg uL) huL)
    have hnum : toR (Nat.add yL uL) = toR yL + toR uL := toR_add _ _
    have hden : toR (Nat.add S uL) = 1 + toR uL := by rw [toR_add, toR_S]
    rw [← hnum, ← hden]; exact toR_fdivLo_le _ _
  have haD_lo_S : aD_lo ≤ S := by rw [haD_lo_def]; exact aD_lo_le_S (le_trans hyLR hyRS)
  have haD_hi : c.aD ≤ toR aD_hi := by
    rw [haD_hi_def, c.haD_eq]
    have hyR1 : toR yR ≤ 1 := by have := toR_mono hyRS; rwa [toR_S] at this
    refine le_trans (aD_mono (le_of_lt c.hy_pos) hyR hyR1 (le_of_lt c.hu_pos) huR) ?_
    have hnum : toR (Nat.add yR uR) = toR yR + toR uR := toR_add _ _
    have hden : toR (Nat.add S uR) = 1 + toR uR := by rw [toR_add, toR_S]
    rw [← hnum, ← hden]; exact toR_le_fdivHi _ _ (by change 0 < 65536 + uR; omega)
  have hx0m1_ge_Dy : c.D * c.y ≤ c.x0 - 1 := by
    rw [c.hx0_eq]; have := mul_nonneg (le_of_lt c.ht_pos) (le_of_lt c.hh0_pos); linarith only [this]
  have hb0_base : c.β0 / (c.x0 - 1) ≤ toR b0_base := by
    rw [hb0_base_def]
    have h1 : c.β0 / (c.x0 - 1) ≤ 16 * c.u / (16 * c.y + 1) := by
      have hle := div_le_div_of_nonneg_left (le_of_lt c.hβ0_pos) (mul_pos c.hD_pos c.hy_pos) hx0m1_ge_Dy
      have hrew : c.β0 / (c.D * c.y) = 16 * c.u / (16 * c.y + 1) := by
        unfold H3Ctx.β0 H3Ctx.u
        have hyne : c.y ≠ 0 := ne_of_gt c.hy_pos; have hDne : c.D ≠ 0 := ne_of_gt c.hD_pos
        field_simp [hyne, hDne]
      linarith
    refine le_trans h1 ?_
    have hnum : 16 * c.u ≤ toR (Nat.mul 16 uR) := by rw [toR_mul_nat]; push_cast; linarith
    have hden : toR (Nat.add (Nat.mul 16 yL) S) ≤ 16 * c.y + 1 := by rw [toR_add, toR_mul_nat, toR_S]; push_cast; linarith
    exact fdivHi_sound (by linarith [c.hu_pos]) hnum hden (by change 0 < 16 * yL + 65536; omega)
  have hb0_x0m1 : c.β0 / (c.x0 - 1) ≤ toR b0_x0m1 := by
    rw [hb0_x0m1_def]; cases hx0 : x0m1_lo_abs with
    | zero => exact hb0_base
    | succ x' =>
      rw [match_nat_pos, toR_nmin]; refine le_min hb0_base ?_
      exact fdivHi_sound (le_of_lt c.hβ0_pos) hbetaR (by rwa [hx0] at hx0m1_lo_abs) (Nat.succ_pos x')
  have hrhob0_base : c.ρ * (c.β0 / (c.x0 - 1)) ≤ toR rhob0_base := by
    rw [hrhob0_base_def]
    have h1 : c.ρ * (c.β0 / (c.x0 - 1)) ≤ 16 * (c.ρ * c.u) / (16 * c.y + 1) := by
      have hle := div_le_div_of_nonneg_left (le_of_lt c.hβ0_pos) (mul_pos c.hD_pos c.hy_pos) hx0m1_ge_Dy
      have hrew : c.β0 / (c.D * c.y) = 16 * c.u / (16 * c.y + 1) := by
        unfold H3Ctx.β0 H3Ctx.u
        have hyne : c.y ≠ 0 := ne_of_gt c.hy_pos; have hDne : c.D ≠ 0 := ne_of_gt c.hD_pos
        field_simp [hyne, hDne]
      have hρ_nn : 0 ≤ c.ρ := div_nonneg (le_max_left _ _) (le_of_lt c.hb_pos)
      have hmul := mul_le_mul_of_nonneg_left (show c.β0 / (c.x0 - 1) ≤ 16 * c.u / (16 * c.y + 1) by linarith) hρ_nn
      linarith [show c.ρ * (16 * c.u / (16 * c.y + 1)) = 16 * (c.ρ * c.u) / (16 * c.y + 1) by ring]
    refine le_trans h1 ?_
    have hnum : 16 * (c.ρ * c.u) ≤ toR (Nat.mul 16 rhou_a) := by rw [toR_mul_nat]; push_cast; linarith
    have hden : toR (Nat.add (Nat.mul 16 yL) S) ≤ 16 * c.y + 1 := by rw [toR_add, toR_mul_nat, toR_S]; push_cast; linarith
    have hρu_nn : 0 ≤ c.ρ * c.u := mul_nonneg (div_nonneg (le_max_left _ _) (le_of_lt c.hb_pos)) (le_of_lt c.hu_pos)
    exact fdivHi_sound (by linarith) hnum hden (by change 0 < 16 * yL + 65536; omega)
  have hrhob0_x0m1 : c.ρ * (c.β0 / (c.x0 - 1)) ≤ toR rhob0_x0m1 := by
    rw [hrhob0_x0m1_def]; cases hs0 : sL with
    | zero => exact hrhob0_base
    | succ s' =>
      rw [match_nat_pos, toR_nmin]; refine le_min hrhob0_base ?_
      exact fmulHi_sound (div_nonneg (le_max_left _ _) (le_of_lt c.hb_pos))
        (hrho_hi_pos (by omega)) (div_nonneg (le_of_lt c.hβ0_pos) (by linarith [c.hx0_gt1])) hb0_x0m1
  have hb0_x0 : c.β0 / c.x0 ≤ toR b0_x0 := by
    rw [hb0_x0_def, toR_nmin]; refine le_min ?_ ?_
    · exact le_trans (div_le_div_of_nonneg_left (le_of_lt c.hβ0_pos) (by linarith [c.hx0_gt1]) (by linarith)) hb0_base
    · exact fdivHi_sound (le_of_lt c.hβ0_pos) hbetaR hx0_lo_abs (by omega)
  have hrhob0_x0 : c.ρ * (c.β0 / c.x0) ≤ toR rhob0_x0 := by
    have hbase : c.ρ * (c.β0 / c.x0) ≤ toR rhob0_base :=
      le_trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (le_of_lt c.hβ0_pos) (by linarith [c.hx0_gt1]) (by linarith))
        (div_nonneg (le_max_left _ _) (le_of_lt c.hb_pos))) hrhob0_base
    rw [hrhob0_x0_def]; cases hs0 : sL with
    | zero => exact hbase
    | succ s' =>
      rw [match_nat_pos, toR_nmin]; refine le_min hbase ?_
      exact fmulHi_sound (div_nonneg (le_max_left _ _) (le_of_lt c.hb_pos))
        (hrho_hi_pos (by omega)) (div_nonneg (le_of_lt c.hβ0_pos) (by linarith [c.hx0_gt1])) hb0_x0
  have hdmu_x0_U : c.dmu / c.μ0 ≤ toR dmu_x0_U := by
    have hμ0 : c.μ0 = c.b * c.x0 := by unfold H3Ctx.x0; rw [mul_div_cancel₀ _ (ne_of_gt c.hb_pos)]
    have h1 : c.dmu / c.μ0 = (c.dmu / c.b) / c.x0 := by rw [hμ0, div_div]
    rw [h1, hdmu_x0_U_def, toR_add]
    have h2 := div_le_div_of_nonneg_right c.dmu_le_U (show 0 ≤ c.x0 by linarith [c.hx0_gt1])
    have hrew : c.β0 * (feR_z c.z + c.ρ * dRdA_z c.z) / c.x0 =
        feR_z c.z * (c.β0 / c.x0) + dRdA_z c.z * (c.ρ * (c.β0 / c.x0)) := by ring
    have hρ_nn : 0 ≤ c.ρ := div_nonneg (le_max_left _ _) (le_of_lt c.hb_pos)
    have ha := fmulHi_sound (feR_z_nonneg c.hz_ge1) (le_trans (feR_z_anti hz1 hzL) hfeR_hi)
      (div_nonneg (le_of_lt c.hβ0_pos) (by linarith only [c.hx0_gt1])) hb0_x0
    have hb' := fmulHi_sound (dRdA_z_nonneg c.hz_ge1) (le_trans (dRdA_z_anti hz1 hzL) hdRdA_hi)
      (mul_nonneg hρ_nn (div_nonneg (le_of_lt c.hβ0_pos) (by linarith only [c.hx0_gt1]))) hrhob0_x0
    linarith only [h2, hrew, ha, hb']
  have hdmuD_U : c.dmu / (c.b * c.D) ≤ toR dmuD_U := by
    have h1 : c.dmu / (c.b * c.D) = (c.dmu / c.b) * c.u := by unfold H3Ctx.u; ring
    rw [h1, hdmuD_U_def]
    have h2 := mul_le_mul_of_nonneg_right c.dmu_le_U (le_of_lt c.hu_pos)
    have hrew : c.β0 * (feR_z c.z + c.ρ * dRdA_z c.z) * c.u =
        c.β0 * (c.u * feR_z c.z + (c.ρ * c.u) * dRdA_z c.z) := by ring
    have hρ_nn : 0 ≤ c.ρ := div_nonneg (le_max_left _ _) (le_of_lt c.hb_pos)
    have ha := fmulHi_sound (le_of_lt c.hu_pos) huR (feR_z_nonneg c.hz_ge1) (le_trans (feR_z_anti hz1 hzL) hfeR_hi)
    have hb' := fmulHi_sound (mul_nonneg hρ_nn (le_of_lt c.hu_pos)) hrhou_hi
      (dRdA_z_nonneg c.hz_ge1) (le_trans (dRdA_z_anti hz1 hzL) hdRdA_hi)
    have hsum : c.u * feR_z c.z + (c.ρ * c.u) * dRdA_z c.z ≤ toR (Nat.add (fmulHi uR feR_hi) (fmulHi rhou_hi dRdA_hi)) := by
      rw [toR_add]; linarith only [ha, hb']
    have hsum_nn : 0 ≤ c.u * feR_z c.z + (c.ρ * c.u) * dRdA_z c.z :=
      add_nonneg (mul_nonneg (le_of_lt c.hu_pos) (feR_z_nonneg c.hz_ge1))
        (mul_nonneg (mul_nonneg hρ_nn (le_of_lt c.hu_pos)) (dRdA_z_nonneg c.hz_ge1))
    have hprod := fmulHi_sound (le_of_lt c.hβ0_pos) hbetaR hsum_nn hsum
    linarith only [h2, hrew, hprod]
  have hdmu_x0_hi : c.dmu / c.μ0 ≤ toR dmu_x0_hi := by
    rw [hdmu_x0_hi_def]; cases hE : isE
    · exact hdmu_x0_U
    · rw [toR_nmin]; refine le_min ?_ hdmu_x0_U
      have hμ0 : c.μ0 = c.b * c.x0 := by unfold H3Ctx.x0; rw [mul_div_cancel₀ _ (ne_of_gt c.hb_pos)]
      have h1 : c.dmu / c.μ0 = (c.dmu / c.b) / c.x0 := by rw [hμ0, div_div]
      have h2 := div_le_div_of_nonneg_right c.dmu_le_e_sub_H0 (show 0 ≤ c.x0 by linarith [c.hx0_gt1])
      have hrew : c.t * c.β0 * omR_z c.z / c.x0 = c.t * (omR_z c.z * (c.β0 / c.x0)) := by ring
      have h3 := fmulHi_sound (omR_z_nonneg c.hz_ge1) (le_trans (omR_z_anti hz1 hzL) homR_hi)
        (div_nonneg (le_of_lt c.hβ0_pos) (by linarith [c.hx0_gt1])) hb0_x0
      have h4 := fmulHi_sound (le_of_lt c.ht_pos) (ht_hi_abs_ge hE)
        (mul_nonneg (omR_z_nonneg c.hz_ge1) (div_nonneg (le_of_lt c.hβ0_pos) (by linarith [c.hx0_gt1]))) h3
      linarith
  have hdmuD_hi : c.dmu / (c.b * c.D) ≤ toR dmuD_hi := by
    rw [hdmuD_hi_def]; cases hE : isE
    · exact hdmuD_U
    · rw [toR_nmin]; refine le_min ?_ hdmuD_U
      have h1 : c.dmu / (c.b * c.D) = (c.dmu / c.b) * c.u := by unfold H3Ctx.u; ring
      have h2 := mul_le_mul_of_nonneg_right c.dmu_le_e_sub_H0 (le_of_lt c.hu_pos)
      have hrew : c.t * c.β0 * omR_z c.z * c.u = c.t * (c.u * (c.β0 * omR_z c.z)) := by ring
      have h3 := fmulHi_sound (le_of_lt c.hβ0_pos) hbetaR (omR_z_nonneg c.hz_ge1) (le_trans (omR_z_anti hz1 hzL) homR_hi)
      have h4 := fmulHi_sound (le_of_lt c.hu_pos) huR (mul_nonneg (le_of_lt c.hβ0_pos) (omR_z_nonneg c.hz_ge1)) h3
      have h5 := fmulHi_sound (le_of_lt c.ht_pos) (ht_hi_abs_ge hE)
        (mul_nonneg (le_of_lt c.hu_pos) (mul_nonneg (le_of_lt c.hβ0_pos) (omR_z_nonneg c.hz_ge1))) h4
      linarith
  obtain ⟨hXB_hi, hXB_combo⟩ := XB_combo_sound hwL h2wL_S huL huR hbD_hi hb2D_hi_def hx0D_lo_x0 hx0pS_def hXB_hi_def hrhoXB_hi_def
  obtain ⟨hx1D_lo, hy_over_x1pD, hbx1_pos, hbx1_ge, hMt3, hx2_x1_hi, hf_ineq1_hi⟩ :=
    x1e_bounds_sound (M_t3 := M_t3) hx0e_gt1 hx0e_le hx0e_b hx0e_a hwLR hwR_pos hwR_le hwR hyR huL huR huR_S hbD_lo
      hb1_b_lo hb1_b_hi_def hb1_b_hi hb2_b1_lo hb2_b1_lo_S hb2_b1_hi hinv_b1_lo hinv_b1_hi
      hx0D_lo hx0evalD_hi habD_hi_def hx1D_lo_def hx1D_hi_def
      (fun h => by rw [hden_Mc_def, h]) (fun h => by rw [hden_Mc_def, h])
      hy_over_x1pD_def hb2_min_def hb1x1D_lo_def hbx1D_lo_def
      (fun h => by rw [hM_t3_def, h]) (fun h => by rw [hM_t3_def, h])
      hx2_x1_hi_def
      (fun h => by rw [hone_m_invx1_hi_def, h]; exact Nat.sub_zero S)
      (fun h => by rw [hone_m_invx1_hi_def]; cases x1D_hi with | zero => omega | succ n => rw [match_nat_pos])
      hb1D_lo_def hf_ineq1_hi_def
  obtain ⟨hM1_nn, hB1, hM2_nn, hB2, hDM_t1, hdmu_q⟩ :=
    B_bounds_sound (ab_x0 := ab_x0) hx0e_gt1 hx0e_le hwR huL huR hb3_b_hi hx0D_lo_x0 hx0pS_def hD_mlin_ex habD_hi hdmuD_hi
      hy_over_x1pD hMt3 hx2_x1_hi hf_ineq1_hi hDM_t1_def hM_t1_def
      (fun h => by rw [hab_x0_def, h]; rfl)
      (fun h => by rw [hab_x0_def]; cases x0D_lo with | zero => omega | succ n => rw [match_nat_pos])
      hdmu_q_def hM_t2_def hMc_base_hi_def hB1_def hB2_def
  have hbBa_ub := bBa_ub_sound (bBa_lin := bBa_lin) hz1 hzL homR_hi hzdA5_hi hwR_le hyLR hyRS hwL hwR hyL hyR hb1_b_lo_def
    htD_hi habD_hi hy_lo_lb_def hell_hi_def hb_ydiff_base_def
    (fun h => by rw [hbBa_lin_def, h]; rfl)
    (fun wL' h => by rw [hbBa_lin_def, h, match_nat_pos])
    hK_hi_def hbBa_ub_def
  obtain ⟨hQ0_1, hQ0_2⟩ := Q0_bounds_sound (c1b := c1b) (c2b := c2b) (qz := qz) (qc := qc)
    (qfz := qfz) (qfc := qfc) (qdz := qdz) (qdc := qdc)
    hwL hyR ht_hi_abs_ge (le_trans hh0m_lo hh0_min_le)
    hb0_x0m1 hrhob0_x0m1 hdmu_x0_hi hXB_hi hXB_combo hbetaR hfive_p_y_def
    (fun h => ⟨by rw [hc1b_def, h], by rw [hc2b_def, h], by rw [hqz_def, h], by rw [hqc_def, h]⟩)
    (fun h => ⟨by rw [hqfz_def, h], by rw [hqfc_def, h], by rw [hqdz_def, h], by rw [hqdc_def, h]⟩)
  cases isL2
  · -- L1 branch (`isL2 = false`)
    dsimp only at hok
    replace hok := letN_bind hok; obtain ⟨DM_t3, hDM_t3_def, hok⟩ := hok
    replace hok := letN_bind hok; obtain ⟨DM_t2_base, hDM_t2_base_def, hok⟩ := hok
    replace hok := letN_bind hok; obtain ⟨DM_t2, hDM_t2_def, hok⟩ := hok
    replace hok := letN_bind hok; obtain ⟨DMc_base_hi, hDMc_base_hi_def, hok⟩ := hok
    replace hok := letN_bind hok; obtain ⟨DM1, hDM1_def, hok⟩ := hok
    replace hok := letN_bind hok; obtain ⟨DM2, hDM2_def, hok⟩ := hok
    replace hok := letN_bind hok; obtain ⟨BrD1_dm, hBrD1_dm_def, hok⟩ := hok
    replace hok := letN_bind hok; obtain ⟨BrD2_dm, hBrD2_dm_def, hok⟩ := hok
    replace hok := letN_bind hok; obtain ⟨rD_hi, hrD_hi_def, hok⟩ := hok
    replace hok := letN_bind hok; obtain ⟨BrD1, hBrD1_def, hok⟩ := hok
    replace hok := letN_bind hok; obtain ⟨BrD2, hBrD2_def, hok⟩ := hok
    split at hok
    · contradiction
    · rename_i hok1
      obtain ⟨hBrD1, hBrD2⟩ := BrD_bounds_sound (DM_t2 := DM_t2) (rD_hi := rD_hi) (BrD1 := BrD1) (BrD2 := BrD2)
        hx0e_gt1 hx0e_le huL huR hb3_b_hi hx0D_lo_x0 hx0pS_def
        hx1D_lo hbx1_pos hbx1_ge haD_lo hdmu_x0_hi hdmu_q hDM_t1 hf_ineq1_hi hx2_x1_hi hB1 hB2
        hDM_t3_def hDM_t2_base_def
        (fun h => by rw [hDM_t2_def, h]; rfl)
        (fun h => by rw [hDM_t2_def]; cases x0D_lo with | zero => omega | succ n => rw [match_nat_pos])
        hDMc_base_hi_def hDM1_def hDM2_def hBrD1_dm_def hBrD2_dm_def
        (fun h => by rw [hrD_hi_def]; cases aD_lo with | zero => omega | succ n => rw [match_nat_pos])
        (fun h => by rw [hBrD1_def, h]; rfl)
        (fun h => by rw [hBrD1_def]; cases aD_lo with | zero => omega | succ n => rw [match_nat_pos])
        (fun h => by rw [hBrD2_def, h]; rfl)
        (fun h => by rw [hBrD2_def]; cases aD_lo with | zero => omega | succ n => rw [match_nat_pos])
      have hL1_1 := checkL1_sound hzt hzL hzR isE 0 betaL betaR B1 BrD1 bBa_ub qz qc qfz qfc qdz qdc c.β0 hbetaL hbetaR hok1
      have hL1_2 := checkL1_sound hzt hzL hzR isE wL betaL betaR B2 BrD2 bBa_ub qz qc qfz qfc qdz qdc c.β0 hbetaL hbetaR hok
      dsimp only at hL1_1 hL1_2
      rw [toR_zero, add_zero] at hL1_1
      have h1m_nn : 0 ≤ 1 - 1 / c.x1 := by
        have hx1 : 2 ≤ c.x1 := by unfold H3Ctx.x1; rw [le_div_iff₀ c.hb1_pos]; nlinarith only [c.hb1_eq, c.hb2_eq, c.hb_le, c.hb2_pos, c.hx0_gt1]
        have hdiv1 : 1 / c.x1 ≤ 1 := by rw [div_le_one (by linarith only [hx1])]; linarith only [hx1]
        linarith only [hdiv1]
      have hgoal1 := c.finish_L1 (1 - 1 / c.x1) 0 (toR B1) (toR BrD1) (toR bBa_ub) h1m_nn (toR_nonneg _) (toR_nonneg _) (toR_nonneg _)
        hB1 hM1_nn hBrD1 hbBa_ub (by rw [zero_mul, zero_add]; unfold H3Ctx.h0 at hQ0_1; linarith)
      have hgoal2 := c.finish_L1 1 1 (toR B2) (toR BrD2) (toR bBa_ub) zero_le_one (toR_nonneg _) (toR_nonneg _) (toR_nonneg _)
        hB2 hM2_nn hBrD2 hbBa_ub (by rw [one_mul]; unfold H3Ctx.h0 at hQ0_2; linarith)
      rw [zero_mul, zero_add] at hgoal1
      rw [one_mul, one_mul] at hgoal2
      exact ⟨hgoal1, hgoal2⟩
  · -- L2 branch (`isL2 = true`)
    dsimp only at hok
    replace hok := letN_bind hok; obtain ⟨cw_lo, hcw_lo_def, hok⟩ := hok
    split at hok
    · contradiction
    · rename_i h4ble
      split at hok
      · contradiction
      · rename_i hok1
        have h4aD : 4 * c.aD ≤ c.cw := by
          have hle_nat : Nat.mul 4 aD_hi ≤ cw_lo := Nat.ble_eq.mp h4ble
          have hleR := toR_mono hle_nat
          rw [toR_mul_nat] at hleR; push_cast at hleR
          have hcw_le : toR cw_lo ≤ c.cw := by
            rw [hcw_lo_def]
            rcases le_or_gt (fmulHi betaR sum_hi) (Nat.mul 2 S) with hle | hgt
            · rw [toR_sub_eq hle, toR_mul_nat, toR_S]; push_cast
              unfold H3Ctx.cw
              have hsum_le : feR_z c.z + dRdA_z c.z ≤ toR sum_hi :=
                le_trans (add_le_add (feR_z_anti hz1 hzL) (dRdA_z_anti hz1 hzL)) hsum_hi
              have hprod := fmulHi_sound (le_of_lt c.hβ0_pos) hbetaR
                (add_nonneg (feR_z_nonneg c.hz_ge1) (dRdA_z_nonneg c.hz_ge1)) hsum_le
              linarith
            · have h0 : Nat.sub (Nat.mul 2 S) (fmulHi betaR sum_hi) = 0 := by
                change 2 * S < _ at hgt; change 2 * S - fmulHi betaR sum_hi = 0; omega
              rw [hcw_lo_def, h0, toR_zero] at hleR
              rw [h0, toR_zero]
              have haD_pos : 0 < c.aD := div_pos c.habar_pos (by linarith only [c.hD_pos])
              linarith only [hleR, haD_hi, haD_pos]
          linarith
        have hL2_1 := checkL2_sound hzt hzL hzR isE 0 betaL betaR B1 aD_lo bBa_ub qz qc qfz qfc qdz qdc c.β0 hbetaL hbetaR haD_lo_S hok1
        have hL2_2 := checkL2_sound hzt hzL hzR isE wL betaL betaR B2 aD_lo bBa_ub qz qc qfz qfc qdz qdc c.β0 hbetaL hbetaR haD_lo_S hok
        dsimp only at hL2_1 hL2_2
        rw [toR_zero, add_zero] at hL2_1
        have hgoal1 := c.finish_L2 (1 - 1 / c.x1) 0 (toR B1) (toR aD_lo) (toR bBa_ub) (toR_nonneg _) (toR_nonneg _)
          haD_lo h4aD hB1 hM1_nn hbBa_ub (by rw [zero_mul, zero_add]; unfold H3Ctx.h0 at hQ0_1; linarith)
        have hgoal2 := c.finish_L2 1 1 (toR B2) (toR aD_lo) (toR bBa_ub) (toR_nonneg _) (toR_nonneg _)
          haD_lo h4aD hB2 hM2_nn hbBa_ub (by rw [one_mul]; unfold H3Ctx.h0 at hQ0_2; linarith)
        rw [zero_mul, zero_add] at hgoal1
        rw [one_mul, one_mul] at hgoal2
        exact ⟨hgoal1, hgoal2⟩
private lemma checkLeaf_sound
    {omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar : Nat}
    {rows4 : List ZRow4} {rows6 : List ZRow6} {zL : ℝ} {zR? : Option ℝ}
    {mode : Nat} {isL2 : Bool} {wL wR sL sR yL yR qL qR : Nat} {c : H3Ctx}
    (hzt : ZTableValid (.mk omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar rows4 rows6) zL zR?)
    (hzL : zL ≤ c.z) (hzR : ∀ zR, zR? = some zR → c.z ≤ zR)
    (hb : InBox tstar mode wL wR sL sR yL yR qL qR c)
    (hok : checkLeaf omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar
      rows4 rows6 mode isL2 wL wR sL sR yL yR qL qR = true) :
    c.Goal := by
  have hwR_pos := hb.hwR_pos
  have hsR_pos := hb.hsR_pos
  have hyR_pos := hb.hyR_pos
  unfold checkLeaf at hok
  cases wR with
  | zero => omega
  | succ wR' =>
    cases sR with
    | zero => omega
    | succ sR' =>
      cases yR with
      | zero => omega
      | succ yR' =>
        rw [match_nat_pos, match_nat_pos, match_nat_pos] at hok
        obtain ⟨pL, hpL_def, hok⟩ := letN_bind hok
        obtain ⟨pR, hpR_def, hok⟩ := letN_bind hok
        split at hok
        · contradiction
        · exact checkLeafCore_sound hzt hzL hzR hb hpL_def hpR_def hok
private lemma checkTreeAux_sound
    {omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar : Nat}
    {rows4 : List ZRow4} {rows6 : List ZRow6} {zL : ℝ} {zR? : Option ℝ}
    {mode : Nat} (tr : BTree) {wL wR sL sR yL yR qL qR : Nat} {c : H3Ctx}
    (hzt : ZTableValid (.mk omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar rows4 rows6) zL zR?)
    (hzL : zL ≤ c.z) (hzR : ∀ zR, zR? = some zR → c.z ≤ zR)
    (hb : InBox tstar mode wL wR sL sR yL yR qL qR c)
    (hok : checkTreeAux omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar
      rows4 rows6 mode tr wL wR sL sR yL yR qL qR = true) :
    c.Goal := by
  induction tr generalizing wL wR sL sR yL yR qL qR with
  | e => exact False.elim (checkEmpty_sound hb hok)
  | a => exact checkLeaf_sound hzt hzL hzR hb hok
  | b => exact checkLeaf_sound hzt hzL hzR hb hok
  | w l r ihl ihr =>
    unfold checkTreeAux at hok
    obtain ⟨m, hm_def, hok⟩ := letN_bind hok
    split at hok
    · contradiction
    · rename_i hokl
      obtain ⟨hwLR, hwR_le, hsLR, hsRS, hyLR, hyRS, hqLR, hqRS, hwL, hwR, hsL, hsR, hyL, hyR, hq⟩ := hb
      have hwm1 : wL ≤ m := by rw [hm_def]; change wL ≤ (wL + wR) / 2; omega
      have hwm2 : m ≤ wR := by rw [hm_def]; change (wL + wR) / 2 ≤ wR; omega
      rcases le_total c.w (toR m) with hle | hge
      · exact ihl ⟨hwm1, le_trans hwm2 hwR_le, hsLR, hsRS, hyLR, hyRS, hqLR, hqRS, hwL, hle, hsL, hsR, hyL, hyR, hq⟩ hokl
      · exact ihr ⟨hwm2, hwR_le, hsLR, hsRS, hyLR, hyRS, hqLR, hqRS, hge, hwR, hsL, hsR, hyL, hyR, hq⟩ hok
  | s l r ihl ihr =>
    unfold checkTreeAux at hok
    obtain ⟨m, hm_def, hok⟩ := letN_bind hok
    split at hok
    · contradiction
    · rename_i hokl
      obtain ⟨hwLR, hwR_le, hsLR, hsRS, hyLR, hyRS, hqLR, hqRS, hwL, hwR, hsL, hsR, hyL, hyR, hq⟩ := hb
      have hsm1 : sL ≤ m := by rw [hm_def]; change sL ≤ (sL + sR) / 2; omega
      have hsm2 : m ≤ sR := by rw [hm_def]; change (sL + sR) / 2 ≤ sR; omega
      rcases le_total c.s (toR m) with hle | hge
      · exact ihl ⟨hwLR, hwR_le, hsm1, le_trans hsm2 hsRS, hyLR, hyRS, hqLR, hqRS, hwL, hwR, hsL, hle, hyL, hyR, hq⟩ hokl
      · exact ihr ⟨hwLR, hwR_le, hsm2, hsRS, hyLR, hyRS, hqLR, hqRS, hwL, hwR, hge, hsR, hyL, hyR, hq⟩ hok
  | y l r ihl ihr =>
    unfold checkTreeAux at hok
    obtain ⟨m, hm_def, hok⟩ := letN_bind hok
    split at hok
    · contradiction
    · rename_i hokl
      obtain ⟨hwLR, hwR_le, hsLR, hsRS, hyLR, hyRS, hqLR, hqRS, hwL, hwR, hsL, hsR, hyL, hyR, hq⟩ := hb
      have hym1 : yL ≤ m := by rw [hm_def]; change yL ≤ (yL + yR) / 2; omega
      have hym2 : m ≤ yR := by rw [hm_def]; change (yL + yR) / 2 ≤ yR; omega
      rcases le_total c.y (toR m) with hle | hge
      · exact ihl ⟨hwLR, hwR_le, hsLR, hsRS, hym1, le_trans hym2 hyRS, hqLR, hqRS, hwL, hwR, hsL, hsR, hyL, hle, hq⟩ hokl
      · exact ihr ⟨hwLR, hwR_le, hsLR, hsRS, hym2, hyRS, hqLR, hqRS, hwL, hwR, hsL, hsR, hge, hyR, hq⟩ hok
  | q l r ihl ihr =>
    unfold checkTreeAux at hok
    obtain ⟨m, hm_def, hok⟩ := letN_bind hok
    split at hok
    · contradiction
    · rename_i hokl
      obtain ⟨hwLR, hwR_le, hsLR, hsRS, hyLR, hyRS, hqLR, hqRS, hwL, hwR, hsL, hsR, hyL, hyR, qv, hqL, hqR, hmode⟩ := hb
      have hqm1 : qL ≤ m := by rw [hm_def]; change qL ≤ (qL + qR) / 2; omega
      have hqm2 : m ≤ qR := by rw [hm_def]; change (qL + qR) / 2 ≤ qR; omega
      rcases le_total qv (toR m) with hle | hge
      · exact ihl ⟨hwLR, hwR_le, hsLR, hsRS, hyLR, hyRS, hqm1, le_trans hqm2 hqRS, hwL, hwR, hsL, hsR, hyL, hyR, qv, hqL, hle, hmode⟩ hokl
      · exact ihr ⟨hwLR, hwR_le, hsLR, hsRS, hyLR, hyRS, hqm2, hqRS, hwL, hwR, hsL, hsR, hyL, hyR, qv, hge, hqR, hmode⟩ hok
private lemma checkTree_sound {zt : ZTable} {zL : ℝ} {zR? : Option ℝ} {mode : Nat} {tr : BTree} {c : H3Ctx}
    (hzt : ZTableValid zt zL zR?) (hzL : zL ≤ c.z) (hzR : ∀ zR, zR? = some zR → c.z ≤ zR)
    (htmode : match zt with
      | .mk _ _ _ _ _ _ _ tstar _ _ =>
        match mode with
        | 0 => c.t ≤ toR TCUT
        | 1 => TCUT < tstar ∧ toR TCUT ≤ c.t ∧ c.t ≤ toR tstar
        | _ => toR tstar ≤ c.t)
    (hok : checkTree zt mode tr = true) :
    c.Goal := by
  cases zt with
  | mk omR_hi omR_lo omR_hi_lo feR_hi dRdA_hi sum_hi zdA5_hi tstar rows4 rows6 =>
    dsimp only at htmode
    unfold checkTree at hok
    have hw_in : toR 0 ≤ c.w ∧ c.w ≤ toR WMAX :=
      ⟨by rw [toR_zero]; exact le_of_lt c.hw_pos, le_trans c.hw_le (by norm_num [toR, WMAX])⟩
    have hs_in : toR 0 ≤ c.s ∧ c.s ≤ toR S :=
      ⟨by rw [toR_zero]; exact le_of_lt c.hs_pos, by rw [toR_S]; exact c.hs_le⟩
    have hy_in : toR 0 ≤ c.y ∧ c.y ≤ toR S :=
      ⟨by rw [toR_zero]; exact le_of_lt c.hy_pos, by rw [toR_S]; exact le_of_lt c.hy_lt1⟩
    have hq_ex : ∃ q : ℝ, toR 0 ≤ q ∧ q ≤ toR S ∧
        match (generalizing := false) mode with
        | 0 => c.t = q * toR TCUT
        | 1 => c.t = toR TCUT + q * toR (Nat.sub tstar TCUT)
        | _ => toR tstar ≤ c.t ∧ c.t * c.u = q * (1 - c.y) := by
      cases mode with
      | zero =>
        have hTC_pos : (0 : ℝ) < toR TCUT := toR_pos (by decide)
        refine ⟨c.t / toR TCUT, (by rw [toR_zero]; exact div_nonneg (le_of_lt c.ht_pos) (le_of_lt hTC_pos)),
                (by rw [toR_S, div_le_one hTC_pos]; exact htmode),
                (by change c.t = _; rw [div_mul_cancel₀ _ (ne_of_gt hTC_pos)])⟩
      | succ m1 =>
        cases m1 with
        | zero =>
          obtain ⟨hlt, hlo, hhi⟩ := htmode
          have hspan_pos : (0 : ℝ) < toR (Nat.sub tstar TCUT) := toR_pos (by change 0 < tstar - TCUT; omega)
          have hspan_eq : toR (Nat.sub tstar TCUT) = toR tstar - toR TCUT := toR_sub_eq (Nat.le_of_lt hlt)
          refine ⟨(c.t - toR TCUT) / toR (Nat.sub tstar TCUT),
                  (by rw [toR_zero]; exact div_nonneg (by linarith only [hlo]) (le_of_lt hspan_pos)),
                  (by rw [toR_S, div_le_one hspan_pos, hspan_eq]; linarith only [hhi]),
                  (by change c.t = _; rw [div_mul_cancel₀ _ (ne_of_gt hspan_pos)]; ring)⟩
        | succ _ =>
          have h1my_pos : 0 < 1 - c.y := by linarith only [c.hy_lt1]
          refine ⟨c.t * c.u / (1 - c.y),
                  (by rw [toR_zero]; exact div_nonneg (mul_nonneg (le_of_lt c.ht_pos) (le_of_lt c.hu_pos)) (le_of_lt h1my_pos)),
                  (by rw [toR_S, div_le_one h1my_pos]; exact c.htu_le),
                  ⟨htmode, (by rw [div_mul_cancel₀ _ (ne_of_gt h1my_pos)])⟩⟩
    have hb : InBox tstar mode 0 WMAX 0 S 0 S 0 S c :=
      ⟨Nat.zero_le _, le_refl _, Nat.zero_le _, le_refl _, Nat.zero_le _, le_refl _, Nat.zero_le _, le_refl _,
       hw_in.1, hw_in.2, hs_in.1, hs_in.2, hy_in.1, hy_in.2, hq_ex⟩
    exact checkTreeAux_sound tr hzt hzL hzR hb hok
/-! ### Layer E: Verified Certificate Trees and Master Assembly for `H3Alg` -/
section
open BTree
private def k0 : BTree := y b b
private def k1 : BTree := s b b
private def k2 : BTree := w b k1
private def k3 : BTree := w b b
private def k4 : BTree := q b k3
private def k5 : BTree := s b k4
private def k6 : BTree := s b k3
private def k7 : BTree := w b k3
private def k8 : BTree := s b k7
private def k9 : BTree := y b k3
private def k10 : BTree := s b k9
private def k11 : BTree := w k9 k10
private def k12 : BTree := q b k9
private def k13 : BTree := s b k12
private def k14 : BTree := w k0 k9
private def k15 : BTree := s b (q b k7)
private def k16 : BTree := w b a
private def k17 : BTree := w a a
private def k18 : BTree := y b a
private def k19 : BTree := y k3 k3
private def k20 : BTree := q b k19
private def k21 : BTree := s b k20
private def k22 : BTree := s a (q a (y k3 k16))
private def k23 : BTree := y k3 k6
private def k24 : BTree := q b k6
private def k25 : BTree := w k6 k6
private def k26 : BTree := w k10 k10
private def k27 : BTree := s b k24
private def k28 : BTree := s b k6
private def k29 : BTree := y k6 k28
private def k30 : BTree := s b k17
private def k31 : BTree := s a k17
private def k32 : BTree := q b k17
private def k33 : BTree := s a k32
private def k34 : BTree := q b k31
private def k35 : BTree := w a k17
private def k36 : BTree := w k3 a
private def k37 : BTree := s b k36
private def k38 : BTree := q a k31
private def k39 : BTree := s a k38
private def k40 : BTree := s a k34
private def k41 : BTree := w (q b (w (s a (q b (y (w (s b (q b k29)) (s b (q b (y k28 (s b k5))))) (s a (q a (w (s a (q a (y k6 (w a k16)))) (s a (q a (y k30 k31))))))))) (s k16 (q a (y (w (s b (q b (y (s b k8) (s b (q b k5))))) (s b (q b (y k27 (s b (q b k33)))))) (w (s b (q b (y (s b k34) (s b k33)))) (s a (q b (y (s b k34) (s b k34)))))))))) (q a (s (s b k35) (w (q a (y (w (s a (q b (y (s b (q b k8)) (s b (q b k33))))) (s a (q a (y (s b (q b k37)) (s b (q b (s a (w k16 a)))))))) (w (s a (q a (y (s b k34) k39))) (s a (q a (y k40 k39)))))) (q k17 (y (s k32 (w (q a (y (s b (q b k30)) k40)) (q a (y (s b k34) k40)))) (s k17 (w (q a (y k40 k39)) (q a (y k40 k39)))))))))
private def k43 : BTree := y a a
private def k44 : BTree := w k43 k43
private def k45 : BTree := s a k44
private def k46 : BTree := y k17 k17
private def k47 : BTree := q a k46
private def k48 : BTree := s a k47
private def k49 : BTree := w k48 k48
private def k50 : BTree := q a k49
private def k51 : BTree := s a k50
private def k52 : BTree := w k17 k43
private def k53 : BTree := w k17 k17
private def k54 : BTree := s a k53
private def k55 : BTree := y k17 a
private def k56 : BTree := w k43 k55
private def k57 : BTree := q a k53
private def k58 : BTree := s a k57
private def k59 : BTree := y k3 a
private def k60 : BTree := w k31 k31
private def k61 : BTree := y k55 k17
private def k62 : BTree := s a (q a k61)
private def k63 : BTree := s a k55
private def k64 : BTree := s a k63
private def k65 : BTree := s a (q a k63)
private def k66 : BTree := q a k44
private def k67 : BTree := q a (s a k66)
private def k68 : BTree := q a k17
private def k69 : BTree := s a k68
private def k70 : BTree := s a k69
private def k71 : BTree := y k35 k17
private def k72 : BTree := y k31 k17
private def k73 : BTree := s a (q a k72)
private def k74 : BTree := q a k55
private def k75 : BTree := s a k74
private def k76 : BTree := s a k43
private def k77 : BTree := s a (q a k76)
private def k79 : BTree := s a k46
private def k80 : BTree := w k55 k55
private def k81 : BTree := s a k80
private def k82 : BTree := y k58 k17
private def k83 : BTree := w k55 k63
private def k84 : BTree := s a k35
private def k85 : BTree := s a k31
private def k86 : BTree := s a (q a (y k58 k85))
private def k87 : BTree := y k35 a
private def k89 : BTree := q b k1
private def k90 : BTree := w k3 k3
private def k91 : BTree := s b k90
private def k92 : BTree := w k3 k0
private def k93 : BTree := q b b
private def k94 : BTree := q b k4
private def k95 : BTree := y b k1
private def k96 : BTree := w k3 b
private def k97 : BTree := w k6 k1
private def k98 : BTree := q b k0
private def k99 : BTree := y (q b k5) (q b k27)
private def k100 : BTree := y k5 (s b k32)
private def k101 : BTree := w k17 a
private def k102 : BTree := q a k101
private def k103 : BTree := s a k102
private def k104 : BTree := q a k43
private def k105 : BTree := s a k104
private def k106 : BTree := w (s (y (q b k10) (q a k30)) (y (y (q k7 (w (s k0 (y k24 (q b k5))) (s k9 (y k24 (q b k25))))) (q k6 (w (s k98 (w k99 k99)) (s k12 (w k99 (q k3 k100)))))) (q k31 (w (y (s k32 (w (q a (y (s b k34) k40)) (q a (y k40 (s a (q b k101)))))) (s k17 (w (q a (y k40 k103)) (q a (y k103 k69))))) (y (s k32 (w (q a (y k33 k33)) (q a (s k17 k47)))) (s k17 (w (q a k48) (q a k77)))))))) (s (y (y k24 k24) k38) (y (q (y k8 (s b k16)) (y (w (s k4 (y k24 (q b k25))) (s k98 (y (q b k8) (q b k25)))) (w (s (q b k18) (q k17 (w k100 k100))) (s k32 (q k17 (w k100 (y (s b (q b a)) (s b (q b a))))))))) (q k31 (w (y (s k32 (q k17 (w (s k17 (q a k76)) (s k17 (q a k76))))) (s k17 (q a (w k77 k39)))) (s k74 (y (q k17 (w (s k17 k74) k105)) (q a (w k105 k105))))))))
private def k107 : BTree := y k6 k6
private def k108 : BTree := s b a
private def k109 : BTree := w a b
private def k110 : BTree := q b k109
private def k111 : BTree := y k30 k30
private def k112 : BTree := w k31 a
private def k113 : BTree := w k101 a
private def k114 : BTree := s a a
private def k115 : BTree := w k114 a
private def k117 : BTree := s a k76
private def k118 : BTree := y k55 a
private def k119 : BTree := w k63 k63
private def k120 : BTree := s a (q a k119)
private def k121 : BTree := y k31 a
private def k122 : BTree := w a e
private def k123 : BTree := s a k122
private def k124 : BTree := s a k101
private def k126 : BTree := y k85 k31
private def k127 : BTree := w k1 b
private def k128 : BTree := s k3 b
private def k129 : BTree := w k128 b
private def k130 : BTree := s b k96
private def k131 : BTree := w b e
private def k132 : BTree := s b k0
private def k133 : BTree := s b k132
private def k134 : BTree := s k3 k9
private def k135 : BTree := s b k109
private def k136 : BTree := s k17 k55
private def k137 : BTree := s (y k122 a) e
private def k138 : BTree := y (y (y (q (q (y k98 k127) (y k129 (y k127 k127))) (y (y k128 (s (w k7 b) (w k93 b))) (y (s k130 (w (q b (w k9 b)) b)) (w (s k6 (q k3 k129)) (s (s b k93) k131))))) (q (y (q k127 (s k96 k3)) (s k130 k4)) (y (w (s k28 (q (s k0 b) (s (w k6 b) (w k0 e)))) (s k27 (q b k131))) (s (w k28 k133) (w (q k129 (s (w k134 k3) (s (w k0 e) e))) (q b k131)))))) (s (w (q k30 (s k3 (w (y k6 k17) k69))) (q k114 (s a (y (q a k6) k31)))) (q (w (q a (s k17 a)) a) (w (y (q (s (w k135 b) (q b k122)) (s (w (s k36 (y k110 k110)) (s k109 a)) (s (w (y k4 k110) e) e))) (s (q k101 (s k101 (w k74 a))) (s (q a (w k74 e)) e))) (s k104 e))))) (s (w (s a (q a (w k17 k55))) (s a (q a k121))) (q k101 (w (s (w (y (q a k136) (s a (q a a))) (y k68 a)) (w (s (q a (y k104 k17)) e) e)) k137)))
private def k139 : BTree := y b k6
private def k140 : BTree := s b k19
private def k141 : BTree := w k140 k140
private def k142 : BTree := w k0 k0
private def k143 : BTree := s b k142
private def k144 : BTree := y k3 k7
private def k145 : BTree := s a (y k6 k30)
private def k146 : BTree := w k9 k9
private def k147 : BTree := s b k146
private def k148 : BTree := s b k26
private def k149 : BTree := s b k31
private def k150 : BTree := w k79 k79
private def k151 : BTree := s b (s a k19)
private def k152 : BTree := s a k54
private def k153 : BTree := y k31 k31
private def k154 : BTree := s a k153
private def k155 : BTree := s a k58
private def k156 : BTree := y k101 k17
private def k157 : BTree := s a k79
private def k158 : BTree := w k157 k157
private def k159 : BTree := s a k124
private def k160 : BTree := y k152 k85
private def k161 : BTree := w k55 k43
private def k162 : BTree := s a k45
private def k163 : BTree := y k3 k17
private def k164 : BTree := s a k163
private def k165 : BTree := w k117 k85
private def k166 : BTree := s a k72
private def k167 : BTree := w k166 k166
private def k168 : BTree := w k43 k17
private def k169 : BTree := s a k168
private def k170 : BTree := s a k119
private def k172 : BTree := s a (y k54 k17)
private def k173 : BTree := y (s a (y (w k172 k172) k81)) (s a k81)
private def k175 : BTree := y k1 k6
private def k176 : BTree := w (s k7 (w k23 k23)) (s k9 (y k1 (w k6 b)))
private def k177 : BTree := s b k54
private def k178 : BTree := w k17 k109
private def k179 : BTree := w k31 k17
private def k180 : BTree := w k179 a
private def k181 : BTree := w k76 k76
private def k182 : BTree := s a k181
private def k183 : BTree := s a k126
private def k184 : BTree := w k101 k17
private def k185 : BTree := w k31 k114
private def k186 : BTree := w k185 a
private def k187 : BTree := s a (y k31 e)
private def k189 : BTree := w (y k115 k17) a
private def k190 : BTree := w (s k43 e) e
private def k191 : BTree := w (s b k11) (s b (w (s b k139) (s b k23)))
private def k192 : BTree := s b (q b k142)
private def k193 : BTree := s b (q b k91)
private def k194 : BTree := w k132 k132
private def k195 : BTree := s b k194
private def k196 : BTree := w k29 k29
private def k197 : BTree := w (y (s b (w (s b (w k9 (s b k144))) (s b (w (y k3 (s b k92)) (y k9 k147))))) (s b (w (s b (w (y k7 (s b (w k0 k10))) (y k147 (s b (w k140 (s b (y k3 k8))))))) (s a (w (y (s b (w k10 k140)) (s b (w (s b (y k6 (s b (q b k90)))) (y (s b k15) k192)))) (y (s b (w (s b k144) (s b k23))) (s b (w (y (s b (s b (q b k90))) (s b (w k9 k132))) (y k193 k195))))))))) (s k0 (w (y (y (s b (w k8 k10)) (s b (w k147 k148))) (s k3 (w (y (s b k196) (s a (w (y k193 k195) (y k193 (s b (q a (s a k90))))))) (y (s b k196) (s a (w (y (s b (s b (q b k90))) (s b (s a (q b k90)))) (y (s b k5) (s b (s a (q b k36)))))))))) (s (s a k18) (y (w (y k10 k195) (y k10 k147)) (w (y (s b (w k29 (s a k23))) (s a (w (s a (y k37 k37)) k145))) (y (s b (w k140 (s b (q a k9)))) (s a (w (s a (y k36 k101)) (s a k105)))))))))
private def k198 : BTree := s a k59
private def k199 : BTree := y k132 k30
private def k200 : BTree := s a (w (y k170 k155) (y k170 k155))
private def k201 : BTree := w (y (s a (w (y (s a (w (y (q a (s b (w k16 k17))) (q a k177)) (y (s b (w k0 k18)) (s b k66)))) (s a (w (s a k71) (s a (y k58 k35))))) (y (s a (w (y (s b (w (s a k9) (s a k20))) (s b (q a (w k59 k198)))) (y (s a (w (s a (q a k19)) k22)) (s a (w (s a (q a (y k16 k17))) k48))))) (s a (w (s a (y (s a (q a k52)) k58)) (y (s a (q a k80)) k155)))))) (s a (w (s a (y k49 k54)) (s a (y (w k79 (s a k71)) (s a k56)))))) (y (w (s a (y (y (s b (w (s a (w (q a k164) (q a (y k9 k30)))) (s a (w (q a (y k9 k30)) (q a k199))))) (s b (w (s a k49) (s a k49)))) k200)) (s a (y (y (s b (w (s a (w (q a k199) (q a k199))) (w (s b (q a k199)) (s b (q a k111))))) (s a (w (s a k49) (s a k49)))) k200))) (s a (w (s a (y k167 k81)) (y (s a k167) (s a k81)))))
private def k202 : BTree := w k63 k76
private def k203 : BTree := w (y (y (s a (w (y (s a (w (s a (y (q a k54) (q a k54))) (s a (y (q a k54) (s a (q b k53)))))) (s a (w (s a (w k48 k75)) (s a (w k75 k105))))) (y (s a (w (s a (y (s a (q b (w k109 k3))) (s a (q b k101)))) (s a (y k33 k33)))) (s a (w k170 k182))))) (s a (w (s a (w (y (s a k202) k155) (y (s a (q a k45)) (s a k103)))) (s a (w (y (s a (q a k54)) k70) (y k155 k85)))))) (s a (w (y (s a (w k166 (s a k156))) (s a k81)) (y (s a k150) k162)))) (y (s k17 (w (y (y (s a (w (s a (y (s a k36) k31)) (s a k111))) (s a (w (s a (q a k79)) (s a k75)))) (s a (w (y (s a k103) k85) (s a (y k124 k101))))) (y (y (s a (w (s a (q a k198)) k70)) (s a (w k70 k117))) (s a (w k166 (s a k61)))))) (s a (w (y (s a (w k65 k64)) k162) (y (s a (w k117 k63)) k152))))
private def k204 : BTree := s b k10
private def k205 : BTree := y (s k101 (y k186 k186)) (s k101 (y k186 k180))
private def k206 : BTree := s a (y k17 e)
private def k208 : BTree := s k3 k3
private def k209 : BTree := s (w k43 e) e
private def k210 : BTree := s k122 e
private def k211 : BTree := s b (q b k146)
private def k212 : BTree := w k10 k132
private def k213 : BTree := w (y (s b (w (s b (w k9 (s b k144))) (y (s b (w k3 k9)) (s b (w (s b k92) k147))))) (s b (w (s b (w (y k7 (s b (w k9 k21))) (y k147 (s b (w k21 (s b (y k3 k15))))))) (w (s b (y (s b (w k10 k21)) (s b (w (y (s b k8) k193) (y (s b k15) k192))))) (s b (y (s b (w (s b k23) k29)) (s b (w (y (s b (q b k15)) k211) (y (s b (q b (s b (q b k90)))) k211))))))))) (s k0 (w (y (y k148 (s b (w k147 k148))) (s k3 (w (y (s b k196) (s a (w (y (s b (q b (s b (q b k96)))) k211) (y (s b (q b k5)) k211)))) (y (s b k196) (s a (w (y (s b (q b k130)) k193) (y (s b k5) (s b (q b k5))))))))) (s k163 (y (w (y k10 (s b k212)) (y k10 k195)) (w (y (s k3 k196) (s a (w (y (s b k5) (s b (s a k4))) (y k28 (s b k5))))) (y (s b (w k13 k13)) (s a (w (s a (q a k163)) (s a (q a (s a k18)))))))))))
private def k214 : BTree := s a k0
private def k215 : BTree := s b (s a k9)
private def k217 : BTree := w (y (w (s a (y (y (s a (w (w (s a (q a (y k132 (s b k59)))) (s a (q a k199))) (w (s a (q a k199)) (s a (q a k111))))) (s a (w (s a (q a (w k48 k75))) k120))) (s a (w (y (s a (q a k80)) (s a (s a (q a k102)))) (y (s a (q a k169)) k70))))) (s a (y (y (s a (w (y (s b (q b (s a (q a k90)))) (s b (q b (s a (q a k36))))) (s a (y (q b (s b k68)) k33)))) (s a (w (s a (q a (w (s a (y k109 a)) k76))) (s a (q a (w k76 k55)))))) (s a (w (y (s a (q a k58)) k70) (y (s a (s a (q a k68))) k85)))))) (s a (w (y (s a k49) k162) (y (s a (w k65 k75)) k155)))) (y (s k17 (w (y (y (s a (w (s a (q a k111)) (s a (q a (y k36 k17))))) (s a (w (s a (q a k58)) (s a (q a k198))))) (s a (w (y k70 k85) (s a (y k124 k101))))) (y (y (s a (w (s a (q a k105)) (s a k33))) (s a (w k70 (s a (s a (y k16 a)))))) (s a k49)))) (s a (w (y (s a (w k64 k63)) k155) (y k170 (s a k39)))))
private def k219 : BTree := y k64 k31
private def k220 : BTree := w (w (y (s b (w k147 (s b (w (s b k144) (y k7 k13))))) (s b (w (s b (w (s b (y k3 (q b k90))) (y k193 (s b k11)))) (w (s b (y k192 (s b (w k13 (s b (q b k20)))))) (s b (y (s b k11) (s b (w k21 k21)))))))) (s k0 (w (y (y (s b k91) (s b (w k27 k27))) (s k3 (w (y k148 (s b (w k21 (s b (q b k12))))) (y k148 (s b (w (s b (q b k12)) k13)))))) (y (s k3 (w (y k6 k27) (y k6 k204))) (s k3 (w (y k148 (s b (w k13 (s b k98)))) (y k195 (s b (w (s b k98) k10))))))))) (s (s k3 k90) (w (s (w k19 k214) (w (y k196 (w (y (s b k25) (s b (q a k37))) (s k17 (y k5 (s a k4))))) (y (w k29 (s k3 (y k3 k96))) (w (s k17 (y k6 k37)) (s a (y k6 k135)))))) (s (w k214 k31) (y (s k90 (y k12 (w (q a k96) b))) (s k178 (y (w (w k6 k109) b) (w (w k6 k17) b)))))))
private def k221 : BTree := s b (q b (q a k142))
private def k222 : BTree := w (s a (w (y (s a (w (y (s a (w (q a (y k0 (q b k91))) (q a (y k10 (s b (q b (w k16 k0))))))) (s a (w (q a k79) (s a (q a k71))))) (y (w (s b (y (s b (q b k20)) (s b (q b (q a k19))))) (s b (y k21 k221))) (s a (w (s a (q a k82)) (s a (q a k82))))))) (s a (w (s a (w k55 (y k43 a))) (s a k82)))) (y (w (s a (y (w (s b (y k21 k192)) (s b (y k21 k221))) (s a (w (s a (q a k82)) (s a (q a (y k69 k17))))))) (s a (y (w (s a (y k21 k221)) (s a (y (q b k140) (s a (q b (q a k54)))))) (s a (w k73 k73))))) (s a (w (s a k82) (s a (y k58 k35))))))) (s k17 (w (y (s k17 (w (y (w (s a (y (q b k140) (s b (q b (s a (q b k53)))))) (s a (y (s a k20) (s b (q b k198))))) (s a (w k48 k75))) (y (w (s a (y (s b (q b (q a k214))) (s b k34))) (s a (y (s b (q b k214)) (s b (q b k101))))) (s a (w k75 k75))))) (s a (w (s a (y k58 k31)) (s a k82)))) (y (s k17 (w (y (w (s a (y (s b (q b k30)) (s b k32))) (s a (y (s b (q b k18)) (s b k32)))) (s a (w k75 k63))) (y (s k17 (w (q a k79) (q a k198))) k170))) (s a (w (s a (y k103 k17)) (s a (y k69 k17)))))))
private def k223 : BTree := w k118 k118
private def k224 : BTree := q k12 b
private def k225 : BTree := q k93 b
private def k226 : BTree := q k94 b
private def k227 : BTree := q k6 b
private def k228 : BTree := q k89 b
private def k229 : BTree := y k3 b
private def k230 : BTree := q b k229
private def k231 : BTree := q k3 b
private def k232 : BTree := q k0 b
private def k233 : BTree := q k10 b
private def k234 : BTree := q (w k10 k204) b
private def k235 : BTree := s b (q k11 b)
private def k236 : BTree := q k19 b
private def k237 : BTree := s b (q (w (s b (q k23 b)) (s b k29)) b)
private def k238 : BTree := q e k90
private def k239 : BTree := y k28 k147
private def k240 : BTree := q e k19
private def k241 : BTree := q e (w (s b k18) k30)
private def k242 : BTree := q e k53
private def k243 : BTree := s a (q k242 b)
private def k244 : BTree := q k242 a
private def k245 : BTree := s a k244
private def k246 : BTree := q k101 a
private def k247 : BTree := s a k246
private def k248 : BTree := w (y (q (s (q k107 b) (w (y k10 (q (s k3 (w k23 k23)) b)) (y (q k204 b) (s k9 (q (w k175 k175) b))))) a) (s (q (q (w k214 k76) a) b) (q (w (y (s (s a k3) (q (w k239 k239) a)) (s k31 (w (q (y (s a k26) (s a (w (s b (s a (q (q e k240) a))) k151))) b) (q (y (s a k26) (s a (w k151 k151))) a)))) (y (s k31 (w (q k239 b) (q (y k28 (s b (q e (q k146 a)))) a))) (s k31 (w (q (y (s a k26) (s a (w (s b k76) (s b k76)))) a) (q (y (s a (q e (w k10 (s b k18)))) (s a (q e (w (s b (s a k18)) (s b (y a k3)))))) a))))) a))) (s (q (y (y k6 (q k208 b)) (s k35 (q k44 a))) a) (y (q (y (w (s k3 (q k146 b)) (s k3 k233)) (w (s k9 (w (q (q e k175) b) (q (q e k175) b))) (s k9 (w (q (q e k175) a) k175)))) a) (w (q (s (q (y (s a k3) k31) a) (y (w (q (q e k239) a) (y k28 (s b (s a (q k238 b))))) (w (y (s a (q k241 b)) (s a (q (q e (w (s b k43) (s b k43))) a))) (s k17 (q (q e (y k54 k54)) a))))) a) (q (s (y (s a k3) k31) (y (w (s k17 (q (q e (y k6 k37)) a)) (s k17 (y k6 k30))) (w (s k17 (y k243 k245)) (s k17 (y (s a (q k17 b)) k247))))) a))))
private def k250 : BTree := q k46 a
private def k251 : BTree := s a k250
private def k252 : BTree := q k53 a
private def k253 : BTree := s a k252
private def k254 : BTree := s a (q k44 a)
private def k255 : BTree := s a k253
private def k256 : BTree := s a (q k56 a)
private def k257 : BTree := q e k46
private def k258 : BTree := q k257 a
private def k259 : BTree := s a k258
private def k260 : BTree := s a k259
private def k261 : BTree := q k240 b
private def k262 : BTree := q k55 a
private def k263 : BTree := s a k262
private def k264 : BTree := q k80 a
private def k265 : BTree := s a k264
private def k266 : BTree := y (q (w (s k17 (y (q (w (s a (y (s b (q (w k18 k30) b)) (s a (q (w k17 k31) a)))) (s a (y (s a (q (w k30 k149) a)) (s a (q (w k31 k198) a))))) a) (q (w (s a (w (s a k251) (s a k251))) (s a (w k260 k260))) a))) (s k114 (y (w (s a (q (y (s a (w (s b k76) (s b (s a k261)))) (s a (w k85 k117))) a)) (s a (q (y (s a (w (s b (s a (q k240 a))) (s b (s a (q (q e k240) a))))) (s a (w k64 (s a k263)))) a))) (w (s a (q (w k157 k183) a)) (s a (q (w k183 k183) a)))))) a) (w (s a (q (w (s a (q (y (s a (w k76 k63)) k256) a)) (y (s a (q (s a (w k63 k259)) a)) (s a k265))) a)) (q (s a (w (y (s a (q (s a (w k259 k79)) a)) (s a (s a (q k181 a)))) (y (s a (q k158 a)) (s a (s a (q (w k76 k63) a)))))) a))
private def k267 : BTree := s a (q k160 a)
private def k268 : BTree := w k251 k251
private def k270 : BTree := q k119 a
private def k271 : BTree := s a k270
private def k272 : BTree := s a (q e k250)
private def k273 : BTree := q k72 a
private def k274 : BTree := q (q e k181) a
private def k275 : BTree := q k43 a
private def k276 : BTree := s a k275
private def k277 : BTree := w (y (q (y (s k31 (w (q (y (s a (w (s b (s a (q (q e (q e (y k3 k16))) a))) (s a k164))) (s a k158)) a) (q (y (s a (w (s a k164) (s a (s a (q e (q (q k59 a) a)))))) (s a (w k64 k117))) a))) (w (s a (q (y (s a (w k85 k85)) (s a (w k31 k63))) a)) (s a (q (y (s a (w k85 k85)) (s a (s a (w k55 k17)))) a)))) a) (q (w (y (s a (q (s a k150) a)) (s a k271)) (s k43 (y (q (s a (w k272 k272)) a) (s a (q (q e k119) a))))) a)) (y (q (s k273 (y (w (q (y (s a (q e (w k117 k117))) (s a (q e k165))) a) (s k17 (q (q e (y (w k85 k85) (w k85 k63))) a))) (w (s k17 (q (q e (y (w k85 k63) k54)) a)) (s k17 (q (q e (y k45 k54)) a))))) a) (q (s k63 (w (y (s k17 (q (q e (w k251 k79)) a)) (s a k274)) (y (s k17 (w k259 k259)) (s a (w k276 k276))))) a))
private def k278 : BTree := q k17 a
private def k279 : BTree := s a k242
private def k280 : BTree := q k279 a
private def k281 : BTree := s a k280
private def k282 : BTree := s a k245
private def k283 : BTree := s a k278
private def k284 : BTree := s a k283
private def k285 : BTree := s a (q e k168)
private def k286 : BTree := q e k242
private def k287 : BTree := q k286 a
private def k288 : BTree := s a k287
private def k289 : BTree := q k31 a
private def k291 : BTree := s a k289
private def k293 : BTree := q k4 b
private def k294 : BTree := q k3 k3
private def k295 : BTree := q k294 b
private def k296 : BTree := q k229 b
private def k297 : BTree := y b k93
private def k298 : BTree := q k19 a
private def k299 : BTree := w k121 k121
private def k300 : BTree := q k98 b
private def k301 : BTree := q b k93
private def k302 : BTree := s b k229
private def k303 : BTree := y b k96
private def k304 : BTree := w k300 k300
private def k305 : BTree := q k301 b
private def k306 : BTree := y (w (s (y k3 k293) (w (y k10 (s k225 (y k293 k226))) (y k10 (w (s k139 k224) (s k139 k224))))) (s (w k139 k139) (w (y k10 (s k225 (w k224 k224))) (y k10 (s k225 (w k224 (q (q k3 k9) b))))))) (w (s (q (y k0 b) k19) (y (q (q b (y (w b k5) b)) (w k302 (s k3 (y k6 (w k3 k132))))) (q b (q b (w b k229))))) (s (y (w (s k93 k293) (s k96 k293)) (q b (s b (w b k0)))) (y (w (s (w (q k98 k3) k300) (w (y (w k300 (q k230 b)) (q b (s b (q k9 b)))) (y (s k225 (q k230 b)) (q k3 (s b k303))))) (s k304 (w (y (s k225 k305) (q k93 k10)) (y (s k225 k305) (q k4 k10))))) (q (q b k2) (w (s (y k7 k3) (y (w (y (s b (w b k229)) k93) (s k7 (w k293 k300))) (q b k2))) (s (w k10 k23) (w (y (w (s k3 k224) (s k3 k224)) (s k293 (y (w k305 k226) k4))) (y (s k96 (w (q (q k0 k3) b) (q (y k3 k93) b))) (s (w k293 k296) (w (y k226 (q k93 k6)) (y k226 (q k94 k6))))))))))))
private def k307 : BTree := s k293 (y k225 k226)
private def k308 : BTree := s k225 (y k225 k305)
private def k309 : BTree := y (w (w (s k304 (w (y k226 (q k94 k130)) (y k226 (s k293 (w k305 (q (q b k89) b)))))) (s (w k228 k228) (s (w k226 k226) (y (q (q b k294) b) (w (w k226 k226) (q (q b k89) b)))))) (s (w (w k228 k228) (q k24 b)) (y (q (q b k96) b) (w (s k305 k305) k225)))) (q (w (q k16 (w k132 (s b (y k4 b)))) (q b (w (q b (y k6 b)) (q b (y k128 b))))) (w (w (s (w k139 k10) (w (y (s k3 (w (q (y k3 k93) b) (q (s b k297) b))) (s k293 (w (y k305 (s k225 k304)) (y (q (q b k231) b) (s k225 k304))))) (y (s k3 (w k233 k233)) (s k293 (w (y k293 (s k225 k226)) k307))))) (s k212 (w (s (y k3 k293) (y (q k26 b) (w (s k293 (y k225 k305)) k308))) (s (y k3 k293) (y (q (y b (s b k231)) b) (s k295 (y k225 (q (q b (w k96 b)) b)))))))) (s (w k25 k134) (y (w (q k127 b) b) (w (s (q k97 b) (q (w (y k1 k93) k131) b)) (s b e))))))
private def k311 : BTree := s (w (y (w (s (q k9 b) (y k3 k36)) (s k19 (y k229 k3))) (w (s k59 (w k43 k114)) (s k114 k46))) (y (s (w k19 k19) (w (y k6 k3) (y k109 k17))) (s k53 k179))) (w (w (y (y (s k90 (w k23 (y k3 k96))) (s (w k6 k17) (w (w (s a k9) k10) k212))) (s (w (y k6 k31) k46) (w (y (w (s k17 (y k36 k135)) (s a (y k109 k101))) (w (s k17 (y k31 k124)) (s k17 k153))) (y (w k164 (s a (s a k18))) (w (s a (y k101 k31)) (s a (s a (y a k17)))))))) (y (y (s (w k3 k1) (w k19 (y k7 k3))) (s (w k109 k3) (w (s k3 (w k0 k17)) (s a (y a k3))))) (s (y k53 k53) (w (y (s k17 (w (y a k3) k43)) (s k17 (q e (q (w k31 k43) a)))) (q e (y k253 (s k17 k44))))))) (y (y (s (w (w k1 k3) (s a k3)) (q e (q (w (w k6 k108) a) k112))) (s (w k17 (s a k3)) (q e (w (w k31 (s a k109)) k114)))) (s (w k46 k257) (q e (y (w (w k124 k31) k17) (s k101 k180))))))
private def k312 : BTree := s k17 k101
private def k313 : BTree := w (s (q (y k230 b) (y k6 (w (y k6 k4) (s k3 k297)))) (y (w (q (q b (y (q b k302) b)) (s k9 (y k6 (w (q (s b k297) b) k233)))) (s (y k293 k4) (y (w (q (q b k98) k3) (q (q b k89) k3)) (q b (w k233 k233))))) (q b (w (y (s k293 (w (s k293 (y k293 k304)) k307)) (q (q b k302) (s k6 (y (w (s b k296) (s b k130)) (w k93 (s k3 (y (w b k6) k93))))))) (s (y k293 (q k4 k6)) (y (w k307 k308) (q (q b (y (q b (w b k132)) b)) (w (s k9 (y k6 (w k296 k233))) (s k9 (y k6 (w k233 (s b (y b k231))))))))))))) (s (y (w (s k297 k293) k300) (q b (w (s b k139) (s b k303)))) (y (s (w (y k293 k4) (y k293 (q k0 k3))) (y (q (q b (q b (w k9 b))) k96) (q k4 (w (q k212 b) k95)))) (q k3 (s (w (y k293 k304) (y k10 (w k300 k228))) (y (w (w k308 (s k225 k224)) (q (s (w k93 k9) (y k3 k93)) b)) (w (w (s (y k293 k4) (y (w k226 (q k230 b)) (q b (q (w k10 k6) b)))) (s (y k293 k4) (y (q (q b k98) k3) (q k3 (q k97 b))))) (s (w (y k225 k93) k300) (y k305 (q k93 k127)))))))))
private def k315 : BTree := y (s (w (w (s k297 (y k6 k4)) (s k297 (y k6 k93))) (s k146 (y k293 (w k231 k232)))) (w (y (s (w (w k300 k226) k228) (w (y k305 (q k94 k1)) (s k225 e))) (q k4 (s (w k26 k139) (w (s (y (w k132 b) (w (s k231 k293) (y b k231))) (w (s (y k0 k293) e) e)) (s (y b k131) e))))) (s (y (w k95 b) (q k4 k3)) e))) (q k230 (s (w (w (q k229 (s k3 (y k3 k229))) (s (y b k0) (q (y k0 b) (y k3 k229)))) (s k146 (w (y k6 k24) (y k3 k89)))) (w (y (s (w (q (y k7 b) (w (s b k297) (s b k303))) (s (w k93 k9) (y (w k231 b) (q b k96)))) (q (y k230 b) (w (s (y (w (s k3 k303) k3) (w (q (y k7 b) (s k3 (y k3 k96))) (s k297 k297))) (w (s (y (y b k127) (q k229 (y b (w k9 b)))) e) e)) (s (y b (w k3 e)) e)))) (q b (s (w (q b (y (w k302 k10) b)) (q b (y (s k3 k127) k7))) (y (w (q b (s (y (q b (w k7 b)) (w b k7)) (w (y (w b k131) b) e))) (q b (s (w k3 e) e))) (w b (w k3 e)))))) (s (y (w k232 b) (q b (w (q k3 k9) b))) e))))
private def k317 : BTree := s a (s a (q e k275))
private def k318 : BTree := q k63 a
private def k319 : BTree := s a k318
private def k320 : BTree := w k114 k17
private def k321 : BTree := w (y (y (w (s (q (y k114 k17) a) (q (y (w (s k17 (y k124 k124)) k154) (w (s a (y k124 k124)) k154)) a)) (s k250 (q (y (w k154 (s a (y k101 k101))) (w k154 k317)) a))) (w (s k31 (q (w (y k154 k162) (y k154 (s a k272))) a)) (s k31 (w (q (y (s a k272) k317) a) (q (q e (y (s a k276) k64)) a))))) (w (s k262 (y (w (q (y (s a (s a (q e k246))) k85) a) (q (y (s a k85) k85) a)) (w k259 k319))) (s k262 (y (w (q (s a (q e k153)) a) (q (s a (q e (y k31 k101))) a)) (w k319 (s a (q k76 a))))))) (y (y (s (q (w k31 k55) a) (w (y (q (w k117 k117) a) (q (q e (w k284 k117)) a)) (y (q (q e (s k17 (w k31 k43))) a) (q (q e (w k85 k76)) a)))) (s (q k320 a) (w (y (q (q e k165) a) (w k291 k291)) (y (w k291 k276) (w k263 k283))))) (s k80 (w (y (w (y k291 k85) (y k247 k85)) (w k64 k64)) (y (w k259 (s a (y k278 k101))) (w k117 k117)))))
private def k324 : BTree := y (y (s (s k128 k3) k3) (s (s (s k295 (q k231 b)) (w (q (s k93 k4) b) (q k208 b))) (y (w (s k1 b) b) (w (s (q (q b k208) b) k3) k93)))) (s (s (y (s (w k225 k293) (q (q k128 k229) b)) (q (s (q k7 b) (w k231 k231)) (s k90 k96))) (w (y (s k300 (w (q (y k1 b) b) k296)) (q (s k231 k90) (w k134 k10))) (s (y k300 (q k4 k3)) (y (w (q k9 b) (q k9 b)) (q k301 (q k90 a)))))) (y (y (w (s (s k226 (q (w k94 b) k3)) (s (q k9 b) e)) (q (s k9 e) b)) (q (w (s (q b (q k3 k1)) k3) (s (w k229 b) e)) (w (s (s k3 k96) (w (s k0 e) b)) (s k3 e)))) (q (w (s (s (q a k294) (w k16 b)) k229) (s (s k229 b) e)) (w (s (s (w (w k139 k139) (w k139 k139)) (w (w (y k130 k300) (y k6 k228)) (y (y b k231) k300))) (s (y (w k293 b) (w (y k293 (q k4 k3)) k225)) e)) (s (y (w (y b k128) b) (w (q k110 b) k231)) e)))))
private def k325 : BTree := s (w (s (q (y k1 b) (s k19 (y b k16))) (q (y k5 k16) (w (y k130 (q b k302)) (s (y b k0) (y k3 k229))))) (s (s (y k1 k4) (y k6 k4)) (s (y (w k93 k6) (q b k36)) (w (q (y k4 b) (y k3 k110)) (y (q k110 a) k24))))) (y (w (q (q (s k114 k3) (w (s (s b k16) k229) (s (y k108 b) k0))) (s (s (w (w k297 k95) (w k9 k6)) (w (w (y k6 k24) (y k6 (q k6 k6))) (y k127 (w (s k3 (y b k109)) k18)))) (s (w (y (w (y k128 k293) k0) (q k229 (w (y k128 (q k3 k128)) (s a e)))) (y b (w k0 e))) e))) (s (y (w (s (q k4 a) k225) k225) (q k4 (w (s k17 b) a))) e)) (q (w (s (q k17 k17) (q a k3)) (s (q b a) e)) (w (y (s (q (w a k3) (s (w (w a k3) k36) (w (q a (w k229 k229)) (q k16 k127)))) (s (q a (w (q b (y (w (y k128 b) b) k3)) (w k122 e))) e)) (w (s (s b k16) k4) (s (q b (s a k3)) (q b k131)))) (s (w (q k229 (y k128 (y (q b k96) a))) (s (y k109 (q b a)) e)) e))))
private def k326 : BTree := y k114 a
private def k328 : BTree := y (y (y (s (s k128 b) b) (s (s (s (q (y k3 k231) b) k95) (q k128 b)) b)) (y (s (s (s (w k295 (q k231 b)) k295) (s (w k293 (q k1 b)) (q (w k9 b) k3))) (w (q (s b e) b) e)) (s (s (s (q (q k6 k1) k3) (s k295 k293)) (s (w (q k301 k3) k226) (q (q b (w k4 k0)) (w k36 b)))) (w (s (s k294 e) e) e)))) (q (s (s (s (y (w (y k1 k3) (q k1 k3)) k178) (w (y (s k229 k0) k114) (y (q k128 k1) k114))) (y (s (w (s k17 k109) (y k109 a)) (y k96 k109)) (s k320 k101))) (w (s (y k109 a) e) e)) (y (y (s (s (s k90 k90) (s (w k293 k36) (w (w k293 (s a k109)) k9))) (w (s (q k4 a) e) e)) (s (s (s (w k4 k1) (w (q b a) k1)) (s (w k294 (q k35 a)) (w (q k35 k178) (q k4 a)))) (w (s (s (q k3 (w k109 b)) e) e) e))) (q (w (s (s k108 k31) (s a e)) (s (s k108 (s k17 k17)) e)) (y (s (s (s k90 k90) (s (w k229 k17) (w k57 k101))) (w (s k74 e) e)) (w (s k85 k17) (s (s k108 (q a k114)) e))))))
private def k329 : BTree := q k90 b
private def k330 : BTree := s b k329
private def k331 : BTree := s b k236
private def k332 : BTree := s b (q (y k3 k8) b)
private def k333 : BTree := s b (q k92 b)
private def k334 : BTree := s b (q k146 b)
private def k335 : BTree := s b k261
private def k336 : BTree := s b k335
private def k337 : BTree := w k336 k336
private def k338 : BTree := s b k140
private def k339 : BTree := w k338 k338
private def k340 : BTree := s b (q (q e k146) b)
private def k341 : BTree := q (s b k238) b
private def k342 : BTree := w (y (q (s (q k107 b) (w (y k10 (q (s k3 (w k10 k23)) b)) (y (s b k233) (s k9 (q (w k23 k175) b))))) b) (s (q (q (w k132 (s a k18)) a) b) (q (w (y (s k6 (w (q k239 b) (q k239 b))) (s k31 (w (q (y (w k204 k204) k339) b) (q (y (s k3 k26) (w k338 (s b (s b (q e k236))))) a)))) (y (s k6 (w (q k239 b) (q (y k28 (s b (q e k146))) a))) (s k31 (w (q (y (s k3 (q e k26)) (s k3 (q e (w k331 k331)))) a) (y (q (s b (q e k26)) b) (q (s a (q e (w k331 k215))) b)))))) a))) (s (q (y k107 (s k17 (q (w k18 k18) a))) a) (y (q (y (w (s k3 k233) (s k3 (q k130 b))) (w (s k9 (w (q (q e k175) b) k233)) (s k9 (w k175 k10)))) a) (w (q (s (q (y k6 k31) a) (y (w (y k28 k340) (y k28 (s b k341))) (w (s k43 (q (q e (y k194 (w (s b k214) k149))) a)) (s k18 (y (q (q e (w k132 k30)) b) (q k241 b)))))) b) (q (s (y k6 (s a k109)) (y (w (s k0 (y k6 (s b (q k238 b)))) (s k109 (y k9 k130))) (w (s k17 (y (q (s a k238) b) (q (s a k286) a))) (s k17 (y (s a (q k36 b)) (s a (q (w k109 a) a))))))) a))))
private def k344 : BTree := s a (q (y k253 k17) a)
private def k345 : BTree := s b (q (q e k142) b)
private def k346 : BTree := s a (q e k252)
private def k347 : BTree := w (s k17 (y (q (w (s a (y (s a (q k141 b)) (s a (q (w k177 k143) a)))) (s a (y k337 (s a (w k345 (s b (q (q e (w k18 k18)) b))))))) a) (q (w (s a (w (s a (q (y k177 k84) a)) (s a (q (y (s b k346) k85) a)))) (s a (w (s a (y (s b (s a (q (q e k252) b))) (s a k84))) (s a (y k282 k282))))) a))) (s k17 (y (w (q (s a (y (w k336 (s b (s b (q (q e k144) a)))) (w (s b (s b (q (q e k44) b))) (s b (s a (q (q e (w k59 k59)) a)))))) a) (q (s k17 (y (w (s b (s a k23)) (s b (s a k23))) (w (s b (s a (w k59 k59))) (s b (s a (w k59 k59)))))) a)) (w (s a (q (w (s a (y (s a (q (q e k44) a)) k282)) (s a (y (s a (q (q e k44) a)) (s a k288)))) a)) (s a (q (w (s a (y k45 (s a k288))) (s a (y k45 k152))) a)))))
private def k349 : BTree := y (s a (q k268 a)) (s a (q (w k17 k55) a))
private def k350 : BTree := w (q (y (y (w (s k17 (q (y (w (s b (s a k107)) (s b (s a k107))) (s a (w (s a (w k59 k59)) k79))) a)) (s k17 (q (y (w (s b (s a (y k6 k36))) (s b (s a (q e (q (y k96 k17) b))))) (s a (w k79 (s a (q e (q k46 b)))))) a))) (w (s a (q (w (s a (y k152 k152)) (s a (y k152 k64))) a)) (s a (q (w (s a (y (s a (s a (q e (q k252 a)))) k85)) (s a (q e (y k255 k85)))) a)))) (w (s k17 (y (q (w (s a (s a k61)) k157) a) k271)) (s k114 (y (q (s a (q e k268)) a) (s a (q (q e k202) a)))))) a) (y (q (s k273 (y (w (y (q (s a (q e (w (s b (q k163 b)) (s b (q (y k3 k109) b))))) b) (s a (q (q e (w (s a (s a (q k163 a))) (s a (s a (q k163 a))))) a))) (s k43 (q (q e (y (w (s b (s a k236)) (s b k198)) (w (s a k198) k85))) a))) (w (s k17 (q (q e (w (y k64 k85) (y k117 k124))) a)) (s k17 (y (q (q e (w k85 k63)) a) k280))))) a) (q (s k31 (w (y (s k17 (q (q e k150) a)) (s a k274)) (y (s k17 (w k259 k263)) k170))) a))
private def k353 : BTree := q (s (w (w (y (s k9 k19) (s k17 (w k43 k114))) (y (s (q k0 a) k19) (s k17 k53))) (s (y (w k18 k18) k53) (y (w k19 k19) (w k59 k17)))) (w (w (y (y (s k231 (w k130 k6)) (s (w k1 k3) (w k26 (s k3 k142)))) (s (w k107 k46) (w (y (w (s k3 (y k96 k6)) (s k3 k23)) (w (s k17 (y k30 (s a (w k109 a)))) (s k17 (y k135 k30)))) (y (w k164 (s a (s a k18))) (w (s a (y k101 k101)) k117))))) (y (s (y k90 k90) (y k25 (w (s k3 (w k0 k3)) (s a k36)))) (s (w k46 k31) (w (y (s k3 (q e (q (w k18 k17) a))) (s k17 (q e (q k44 a)))) (q e (y k247 k169)))))) (y (y (s (w k96 k3) (w (q e (w k6 k108)) a)) (s k178 (q e (w (w k135 k108) k109)))) (s (w k46 k31) (q e (y (w (w k31 k108) a) (w (w k124 k31) a))))))) (q (w (y (s k16 (w k16 (s a k229))) (s a (w k17 k31))) (y (s (s a k16) (y (q (w k17 b) (s a k3)) k97)) (s k17 k312))) (w (y (w a (y (y k15 b) a)) k30) (y (s (y (w (y k4 b) (y k4 b)) k3) (y (q (w k16 k3) (w (w (y k302 b) (y (q b (y k6 b)) b)) (y (s k96 k98) a))) (w b k109))) k31)))
private def k354 : BTree := w (w (y (w (y (s k250 (q (y (w (s k17 (y k124 k124)) k154) (w k154 k154)) a)) (s k31 (q (w (y k157 (s a (s a (q e k278)))) (y (s a (s a (q e k262))) k159)) a))) (y (s k289 (q (y (w (s a (y k101 k101)) (s a (s a (q e k278)))) (w k317 k117)) a)) (s k31 (w (q (y k64 k85) a) (q (q e (y k85 k85)) a))))) (w (s k55 (y (w (q (s a (q e k273)) a) (q (s a (q e k72)) a)) (w k64 k63))) (s k55 (y (w k259 k319) k119)))) (y (s (y (q k185 a) k252) (y (w (y (q (q e k165) a) (q (q e (w k85 k85)) a)) (y (q k285 a) k280)) (w (w (q (q e k126) a) (q (s a (q e (y k43 k17))) a)) (w (q (s a k257) a) (y k283 k124))))) (s k80 (w (y (w (s a (q k76 a)) k263) (s a k161)) (y (w k64 k117) k169))))) (y (s (w (y k244 k246) (y k278 k114)) (y (y (w (w (q k124 a) k283) k114) (s k113 (w (w k246 k278) a))) (s (w k53 k17) (y (w (w k246 k278) a) (w (w k278 k278) a))))) (s (w (w k43 k114) k55) (y (w (w k119 k79) k114) (w (w k85 k76) k17))))
private def k357 : BTree := q (w (s (s (s (y k142 (q k3 a)) (w (y k236 k17) (y k208 k17))) (s (w (y k208 k114) (y k208 k17)) (w (y k208 k17) (y (s k3 a) k17)))) (y (s (y (w (s k3 k109) a) (w (s k3 k109) a)) (s (w k109 e) e)) (s (w (s k101 k55) k114) (s (w k17 e) e)))) (s (s (s (y (w k229 k229) k36) (w (y k208 k17) (y k128 k109))) (y (s k320 k59) (s k101 k17))) (s k43 e))) (w (s (s (y (y (w k4 k4) (q k3 k1)) k35) (q (y (w k108 (s a k16)) k31) (y (w (y k6 a) (y k6 (s b k16))) k35))) (y (q (w (q (s k114 k109) (s k59 k109)) (s (y k109 a) e)) (y (w (s (q (y k7 b) (s k3 (w k0 b))) (s (q k3 (w k0 b)) e)) (s (w k9 b) e)) (w (s (q a k3) k109) (s k4 e)))) (q (s k112 (w (s a e) e)) (w (s k17 k17) (s a e))))) (y (y (s (s k208 (s k90 (w (q k16 b) a))) (w (s k231 e) e)) (q (w (s (s a k1) b) (s (s k16 k17) e)) (s (s k208 (s k3 k96)) (w (s a e) e)))) (w (q (s (s a k114) a) (s (s k16 k31) k17)) (s (s (s k16 k108) (q k17 k55)) e))))
private def k359 : BTree := s b (q (w k3 k8) b)
private def k360 : BTree := s b (s b k231)
private def k361 : BTree := w (y (q (s (q k144 b) (w (y k10 (q (s k3 k26) b)) (y k10 (s k3 (q k26 b))))) b) (s (q (q k194 a) b) (q (w (y (s k6 (w (q (y k28 k143) b) (q (y k28 (s b k91)) b))) (w (q (s k3 (y k195 k339)) a) (s k108 (q (y k195 (w k338 (s b (s b (q e k236))))) b)))) (y (s k6 (w (q (y k28 (s b (s b (q e k329)))) b) (q (q e (y k10 (s b k330))) b))) (s k30 (w (q (y (s b (q e k194)) (s b (q e k26))) a) (y (s b (q (q e k25) b)) (q (s b (q e k212)) b)))))) a))) (s (q (y k107 (s k17 (q (w k0 k108) a))) b) (y (q (w (y (s b k130) (s k3 k26)) (y k28 (s k3 k212))) b) (w (q (s (q k107 a) (y (w (y k10 k360) k29) (w (s k0 (q (q e (y k146 k194)) a)) (s k17 (y k341 (q (s a k238) b)))))) b) (q (s k107 (y (w k29 (s k3 k23)) (w (s k17 (y (s b (q k96 b)) (s a (q k36 b)))) (s k17 (y k130 k37))))) a))))
private def k363 : BTree := w (q (y (s k17 (w (q (y (s b (y (s b (q (w k10 k140) b)) (w (s b k331) (s b (s b (q (q e k298) b)))))) (s b (w (s a (q (y k143 (s b k84)) a)) (s a (q (y (s b (q e (q k142 a))) (s b k346)) a))))) a) (q (y (s a (y k337 k337)) (s a (w (s a (y k345 (s b k243))) (s a (y k345 (s b k243)))))) a))) (s a (w (s a (q (y (w (s a k251) k260) k81) a)) (q (s a (y (w k260 k260) k170)) a)))) a) (q (s k55 (y (y (w (q (s a (w (y k336 k336) (y k336 (s b (s b (q k240 a)))))) b) (q (s k3 (w (y k338 k338) (y k338 k338))) a)) (w (s a (q (w (s a (y (s b (q (q e k142) a)) (s b k245))) (s a (y (s b (q (q e (w k18 k43)) a)) (s a k288)))) a)) (s a (q (w (s a (y (s b k44) (s a k288))) (s a (y k177 k159))) a)))) (w (y (s a (q k158 a)) (s a (s a (q k181 a)))) (y (s a (q k158 a)) (s a (s a (q (w k76 k55) a))))))) a)
private def k364 : BTree := s a (q (y k152 k31) a)
private def k366 : BTree := w (q (y (y (w (s k17 (q (w (y k338 k338) (y k338 (s b k143))) a)) (s k17 (q (w (y (s b (s b (q e (q k298 b)))) (s b (s b (q e (q (q k142 a) b))))) (s a (q e (y k331 (s b (s a (q k53 b))))))) a))) (w (s a (q (w (s a (y k177 k85)) (s a (y (s b (s a (q e (q k252 b)))) k85))) a)) (s a (q (w (s a (q e (q (y (s b k198) k124) a))) (s a (q e (y k149 k31)))) a)))) (w (s k17 (y (q (s a (w k79 k272)) a) k265)) (s k17 (y (q (s a (q e (w k251 k63))) a) k281)))) a) (q (y (s (q (y k135 k17) a) (w (y (s k59 (q (q e (y (w k331 k215) (w (s b (s a k236)) (s b k76)))) a)) (s k17 (q (q e (w (y k149 k31) (s a k156))) a))) (y (s k17 (q (q e (y (w (s b k214) (s b k30)) (w k149 (s b k43)))) a)) (s k17 (q (q e k150) a))))) (s k31 (w (y (s a (q (q e k119) a)) k281) (y (s a k274) k281)))) a)
private def k368 : BTree := q (s (w (w (y (s k0 k19) (s k17 k244)) (s (y k0 k17) (y k19 (s a k109)))) (s (y (w k0 k17) (w k109 a)) (y (w k9 k114) k53))) (w (w (y (s (y k3 k90) (y k146 (w k194 (w k132 k6)))) (s (w (y k6 k108) (y k109 k17)) (w (y (w (s k3 (y k3 k96)) (s a k19)) (w (s k3 (y k6 k135)) (s a (y k36 (w k109 a))))) (y (w (s b k214) k10) k165)))) (y (s (y k3 k96) (y k146 (w k134 k6))) (s (w k31 k43) (w (y (s k3 (q e (q k178 b))) (q e (s k3 k252))) (q e (y (s a (w k109 a)) k124)))))) (y (s (w k19 k43) (q e (y (w (w k9 k3) b) (w k97 a)))) (q e (s (w k320 k114) (y (w (w k135 k108) a) k186)))))) (q (w (y (s a (w k3 (w a k108))) (s a (w k17 k30))) (y (s k16 (y (q k114 a) k101)) (s k16 k312))) (y (w (w b (y k16 b)) (y (s a k36) k6)) (w k35 k114)))
private def k371 : BTree := s (s (s k1 b) k3) b
private def k372 : BTree := y (y (y (w k371 (s (s (s k0 b) b) b)) (w (s (s (s (q k231 b) k303) (w (q k9 b) k1)) (y k127 (w (q k128 b) b))) (s (s (s (q (q k1 b) b) k3) k128) b))) (y (w (s (s (q (s k3 k128) k1) (q (w k1 k1) k6)) (q (y k129 (s k96 b)) (w (s k95 k9) k3))) (s (s (s (q k231 b) k295) (s k231 k231)) k93)) (q (w (s (s (s k3 k231) k208) (s k129 k131)) (s (s (s k3 k1) k128) b)) (w (s (s k208 (w k93 k6)) (q (w (q k1 (s a b)) k229) (w (s k6 k3) b))) (s (s k128 (s k3 k96)) k131))))) (q (s (s (w (s (y k329 k3) (w (y k229 k3) (y k128 k3))) (s (y k90 k3) (w (y k1 k3) (y k1 a)))) (w (s (w (y k231 k17) (y k1 k3)) (w (y k36 k17) (y k109 a))) (y (s k36 k109) (s k17 a)))) (w (s (y (y (w (s k3 a) b) (w (s k3 a) b)) (w (s k17 k17) a)) k209) (y k131 a))) (w (s (s (y (w k1 (y k1 b)) k16) (q (w k43 k31) (y (w k108 k229) k16))) (q (y (s (w (s a k3) k109) (w (s a e) e)) (s k115 k210)) (y (w (y (w k128 (s k17 b)) k109) (y (s k3 e) a)) k115))) (y (q (w (s (s k16 k108) k3) (s (s k1 k114) e)) (s (s k208 (s k109 (w k109 b))) (w (s a e) e))) (s (s (s a k3) (q k114 k17)) (w k17 e)))))
private def k374 : BTree := w (q (y (s a (w (q (y (s b (y (s b (q (w k9 k132) b)) (s b (q (w k10 (s b (q e k236))) b)))) (s b (w (s a (q (y k140 k149) a)) (s a (q (q e (y (s b k298) (s b (s a (q k90 a))))) a))))) a) (q (y (s b (y k148 k337)) (s b (w (s a (y k335 (s b (s a (q (q e (w k3 k16)) b))))) (s a (y k335 (s b k243)))))) a))) (s a (w (s a (q (y (s a (w k251 k259)) k265) a)) (s a (q (y (s a (w k259 k259)) k81) a))))) a) (q (s k55 (y (w (y (q (s a (y (s b (w k10 k133)) (w k336 k338))) b) (s a (q (w (s a (y k335 (s b k124))) (s a (y (s b (q (q e k240) a)) k149))) b))) (y (q (s k3 (y (s b (w k133 k133)) k339)) a) (s a (q (w (s a (y k140 k149)) (s a (y k151 k149))) b)))) (w (s a (q (y (s a k150) k152) a)) (s k17 (q (y k170 k152) a))))) a)
private def k376 : BTree := w (q (y (w (y (s k3 (q (y (s b (w k133 k10)) k339) b)) (s a (q (w (s a (y k151 (s b k101))) (s a (y (s b (s a (q e (q k236 b)))) k30))) a))) (s k59 (y (q (y (s b (q e k26)) (s b (q e (w k133 k133)))) a) (q (w (s a (q e (q (y k133 k30) a))) (s a (q e (y (s b k30) k30)))) a)))) (w (s k17 (y (q k170 a) (s a (q k346 a)))) (s k17 (y (s a (q (q e k202) a)) k281)))) a) (q (y (s (q (w k59 k59) a) (w (y (y (q (s b (q e k194)) b) (q (s b (q e k212)) b)) (s k17 (q (q e (w (s a (y k36 k17)) k79)) a))) (y (s k18 (q (q e (y (w k132 k6) k194)) a)) (s k17 (q (q e (w k79 (s a (y k109 a)))) a))))) (s k55 (w (y (s a (q (q e k80) a)) k284) (y k281 k284)))) a)
private def k378 : BTree := w (s (y (w (q k134 b) (q k134 b)) (q (w (s k3 (w k108 k17)) (s k3 (s a k3))) a)) (w (y (y (q (w k10 k28) b) (q (w (s k3 (w k132 k6)) (s k3 k25)) b)) (w (q (s (y k96 k6) (y (w (s k3 k19) k140) (w (s k3 k107) (s k3 (y k96 k6))))) a) (q (s k163 (y k26 (w (s a (q e (q k214 b))) (s b k214)))) a))) (q (y (s (y k3 k96) (y (w k6 k9) (w k130 k6))) (s (w k19 k31) (q e (w (y (s k3 (q (w k0 k3) b)) (s k3 (w k30 k18))) (y (s k3 k90) k54))))) (y (q (w a k1) b) k30)))) (s (q (s (y k90 k36) (y (w k9 k108) k53)) (y k231 k16)) (q (y (s (w k19 k9) (q e (y (w k90 b) (w k97 b)))) (q e (s (w k320 k59) (y (w (w k135 k108) a) (w (w k31 k108) a))))) (y (q (y k96 k101) k0) (q k312 a))))
private def k380 : BTree := y (y (y (w k371 (s (s (s k9 b) b) b)) (w (s (s (s k232 k9) (q (w k1 k1) b)) (w (s k95 b) k3)) (s (s (s (q k231 b) k3) k128) b))) (q (w (s (s (s k236 k19) (w k208 k208)) (y (s k96 b) (s k127 b))) (s (s (s (y k7 k3) k19) (y k128 k128)) k131)) (w (s (s k208 (w k9 k6)) (y (w k228 b) (q k127 k129))) (y (s (s k1 k3) b) (s (s k1 k127) k131))))) (w (q (s (s (y (s k231 k90) k25) (s (w k19 k59) (w k19 k59))) (s (y (y k129 (w (s k3 a) b)) (w (s k109 k109) a)) k209)) (s (s (y k108 a) (q (w k17 k108) (y k16 a))) (q (y (s (w k17 b) (w k109 e)) (s k101 k210)) (w (y (s a b) k17) (y k109 b))))) (q (s (s (s (y k96 k3) (w k59 k229)) (s k320 k59)) (y k131 a)) (y (q (s (s k1 k101) k131) (s (s (s k3 a) k101) k0)) (s (s k17 k278) k122))))
private def k381 : BTree := w (s a (q (w (y (s a (q (y (w (s b (q (y k0 k330) b)) (s a (q (y k10 (s b (w k16 k0))) a))) (s a (w k254 (s a (q k71 a))))) a)) (s a (q (s a (w k55 (y k43 a))) a))) (y (y (s b (q (w (s a (y k331 k331)) (s a (y k331 (s b (q k142 b))))) b)) (s b (q (s a (w (s a (q (y k54 k17) a)) (y (s b (s a (q k53 b))) k17))) a))) (s a (s a (q k223 a))))) a)) (s k17 (y (q (w (y (s b (q (w (s a (y k331 (s b (q k142 a)))) (s a (y k140 k143))) a)) (s a (q (s a (w (y k149 k17) k166)) a))) (s k43 (y (w (q (s a (y k140 k143)) a) (q (s a (y k140 k177)) a)) (w (s a (q k79 a)) (s a k251))))) a) (s a (q (w (y k265 k31) (y (s a (q k54 a)) k31)) a))))
private def k383 : BTree := y (y (y (y k303 (q (w k1 k1) k90)) (w (y (s k7 k231) (s k6 (q k97 b))) (q (s k6 (y b k128)) (y k93 k1)))) (s (w (q (y k25 k25) a) (s k298 (w (q k18 b) k59))) (w (w (y (q (w k175 k134) b) (w (q (s k0 (y k6 k130)) b) (q (s k108 k107) b))) (y (y k227 (q (s k3 k238) b)) (s (q k36 b) (w (q (q e k107) b) (q (s a k18) b))))) (y (s (w k231 (q a b)) (q (w k240 b) k96)) (s k184 (y (w (q k96 a) b) (w (q k96 a) b))))))) (s (w (w (q k136 a) (q k136 a)) (w (q k326 a) k326)) (w (w (y (w (q (s k55 (y (w k76 (s a (y a b))) k31)) a) (s k55 (q (q e (y k60 k31)) a))) (w k319 k64)) (y (s (q k320 a) (w (q (q e (y k31 k101)) a) (y k124 k101))) (s k17 k80))) (y (s (w k55 k17) (y k186 k113)) (s k17 (w k168 a)))))
private def chkSub (zt : ZTable) (mode : Nat) (tr : BTree) (wL wR sL sR yL yR qL qR : Nat) : Bool :=
  match zt with
  | .mk x1 x2 x3 x4 x5 x6 x7 x8 r4 r6 => checkTreeAux x1 x2 x3 x4 x5 x6 x7 x8 r4 r6 mode tr wL wR sL sR yL yR qL qR
private abbrev PChk (zt : ZTable) (mode : Nat) (tr : BTree) (wL wR sL sR yL yR qL qR : Nat) : Type :=
  PLift (chkSub zt mode tr wL wR sL sR yL yR qL qR = true)
private lemma cw {zt mode l r wL wM wR sL sR yL yR qL qR}
    (hl : chkSub zt mode l wL wM sL sR yL yR qL qR = true)
    (hr : chkSub zt mode r wM wR sL sR yL yR qL qR = true)
    (hm : Nat.div (Nat.add wL wR) 2 = wM := by rfl) :
    chkSub zt mode (.w l r) wL wR sL sR yL yR qL qR = true := by
  subst hm; cases zt; dsimp only [chkSub, checkTreeAux] at hl hr ⊢; rw [letN_eq, hl]; exact hr
private lemma cs {zt mode l r wL wR sL sM sR yL yR qL qR}
    (hl : chkSub zt mode l wL wR sL sM yL yR qL qR = true)
    (hr : chkSub zt mode r wL wR sM sR yL yR qL qR = true)
    (hm : Nat.div (Nat.add sL sR) 2 = sM := by rfl) :
    chkSub zt mode (.s l r) wL wR sL sR yL yR qL qR = true := by
  subst hm; cases zt; dsimp only [chkSub, checkTreeAux] at hl hr ⊢; rw [letN_eq, hl]; exact hr
private lemma cy {zt mode l r wL wR sL sR yL yM yR qL qR}
    (hl : chkSub zt mode l wL wR sL sR yL yM qL qR = true)
    (hr : chkSub zt mode r wL wR sL sR yM yR qL qR = true)
    (hm : Nat.div (Nat.add yL yR) 2 = yM := by rfl) :
    chkSub zt mode (.y l r) wL wR sL sR yL yR qL qR = true := by
  subst hm; cases zt; dsimp only [chkSub, checkTreeAux] at hl hr ⊢; rw [letN_eq, hl]; exact hr
private lemma cq {zt mode l r wL wR sL sR yL yR qL qM qR}
    (hl : chkSub zt mode l wL wR sL sR yL yR qL qM = true)
    (hr : chkSub zt mode r wL wR sL sR yL yR qM qR = true)
    (hm : Nat.div (Nat.add qL qR) 2 = qM := by rfl) :
    chkSub zt mode (.q l r) wL wR sL sR yL yR qL qR = true := by
  subst hm; cases zt; dsimp only [chkSub, checkTreeAux] at hl hr ⊢; rw [letN_eq, hl]; exact hr
private lemma chkSub_to_checkTree {zt mode tr}
    (h : chkSub zt mode tr 0 21846 0 65536 0 65536 0 65536 = true) :
    checkTree zt mode tr = true := by
  cases zt; exact h
private def sc0 : BTree := y (q (w b (s b (w b k0))) (y (y b k2) (s b (w k3 k5)))) (y (q (w b k6) (s b (w (w b k7) (w (q b k8) (s b (q b (y b k7))))))) (w (q b (s b (w k3 (q b k8)))) (s b (q k3 (w (q b (s b k11)) (s k3 (q b (w k10 k13))))))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc0 : PChk ztAll 0 sc0 0 5461 0 65536 0 8192 0 65536 := ⟨by decide +kernel⟩
private def sc1 : BTree := y (q b (s b (w (q b (s b k14)) (y (q b (s b (w k3 k10))) (s b (q b (w k15 (s b (q b k14))))))))) (q b (s b (w (q b (s b (w (q b (s b (y k3 k16))) (s a (q a (y k15 (s a (q a (w k3 k17))))))))) (w (s b (q b (y (s b (q b k14)) (s b (q b (w (s b (q b k18)) (s b (q b (s a (q a k9)))))))))) (s b (q b (y (s b (q b (w k10 k21))) (s b (q b (w k21 k22))))))))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc1 : PChk ztAll 0 sc1 0 2730 0 65536 8192 16384 0 65536 := ⟨by decide +kernel⟩
private def sc2 : BTree := y (s k3 (w (q b (y (s b (q b (w k13 (s b (q b k23))))) (w (s b (q b (s b (q b (y k6 k15))))) (s b (q b (y (s b (q b k15)) (s b (q b (w k6 k5))))))))) (q b (y (s k7 (q k3 (w (y k5 (s b (q b k8))) (s k3 (y k24 (q b k5)))))) (s k7 (w (q b (y (s b (q b k25)) (s b (q b (w k5 k13))))) (q b (s k4 (y (q b k26) (w (q b k27) (q b k27))))))))))) (s k3 k41)
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc2 : PChk ztAll 0 sc2 2730 5461 0 65536 8192 16384 0 65536 := ⟨by decide +kernel⟩
private def sc3 : BTree := q a (s a (w (y (q a (s a (w (y (q a k45) (q a k45)) (y k51 k51)))) (q a (s a (w (q a (s a (y (q a (s a k52)) (q a k54)))) (s a (q a (y (s a (q a k56)) k58))))))) (y (s a (q a (w (y (s a (q a (w k48 (s a (q a (y k31 k55)))))) k51) (y (s a (q a (y (w (s a (s a (q a k59))) (s a (q a k58))) (s a (q a k60))))) (s a (q a (w k48 k62))))))) (s a (q a (w (s a (q a (y (w k64 k65) (s a k66)))) (y k51 (s a k67))))))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc3 : PChk ztAll 0 sc3 0 2730 0 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc4 : BTree := s a (q a (w (y (y (s a (q a (w (y k51 (s a (q a (w k70 (s a (s a (q a k35))))))) (y (s a (q a (w (s a (q a k71)) k73))) (s a (q a (w (s a k75) (s a k75)))))))) (s a (q a (w (s a (q a (w k73 k62))) (s a (q a (w k62 k48))))))) (s a (q a (w (y k51 (s a k67)) (y k51 (s a k67)))))) (y (s k55 (y (q a (w (y (s a (q a (w k73 k73))) (s a (q a (w (s a k75) k65)))) (y (s a (q a (w k73 k48))) (s a (q a (w k65 k39)))))) (q a (w k51 k51)))) (s a (q a (w (y (s a (q a (w k48 k77))) (s a k67)) (y (s a (q a (w k77 k77))) (s a k67))))))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc4 : PChk ztAll 0 sc4 2730 5461 0 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc5 : BTree := w (q a (s a (w (y (q a (s a (y (w (q a k79) (s a (q a (y (s a (q a k35)) k17)))) (q a k81)))) (q a (q a (s a k81)))) (y (s a (q a (y (w (s a (q a k82)) (s a (q a (y k58 k31)))) (s a (q a (w k63 k75)))))) (s a (q a k83)))))) (s a (q a (y (w (s a (q a (y (w (s a (q a (y k58 k31))) (s a (q a (y k58 k84)))) (s a (w (s a (q a k74)) (s a (q a k47))))))) (s a (y (q a (w k86 k86)) (q a (w (s a (s a (q a k47))) (s a (s a (q a k47)))))))) (s a (w (q a (w (s a k87) k75)) (q a (w k62 k62)))))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc5 : PChk ztAll 0 sc5 0 5461 0 65536 32768 65536 0 65536 := ⟨by decide +kernel⟩
private def sc6 : BTree := y (y (q (q k6 k6) (s k3 (w k10 (y b k89)))) (q (q k6 k91) (s k6 (w (q k6 (s b k92)) (y (s k3 k4) (s k93 k94)))))) (q (s k3 (w (q b k8) (q b (s k3 k0)))) (s (s b k92) (w (y (w (s k3 (q b k10)) (s k93 (q k3 (s k3 (q b k7))))) (w (s k4 (q k3 (w (s k3 k12) (s k3 k12)))) (s k4 (q k6 (s k4 (w (q b (y b k7)) (q k3 k23))))))) (y (s (q k3 k6) (q k95 (y (s k3 k93) (s k3 (q b k96))))) (s (w k24 k24) (q (q b k96) (s (w k4 (q b k96)) (q (w k9 b) (y (w k96 b) (w k97 b))))))))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc6 : PChk ztAll 0 sc6 5461 10923 0 65536 0 8192 0 65536 := ⟨by decide +kernel⟩
private def sc7 : BTree := w (s b (q b k59)) (s b (q a (y k6 k17)))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc7 : PChk ztAll 0 sc7 5461 10923 0 32768 8192 16384 0 65536 := ⟨by decide +kernel⟩
private def sc8 : BTree := w (q a k60) (q a (s k17 k59))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc8 : PChk ztAll 0 sc8 5461 10923 32768 65536 8192 16384 0 32768 := ⟨by decide +kernel⟩
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc9 : PChk ztAll 0 k106 5461 8192 32768 65536 8192 16384 32768 65536 := ⟨by decide +kernel⟩
private def sc10 : BTree := s (w (q k59 (y k107 k31)) (q k55 (y (s k3 k104) k31))) (y (q (y (q k3 (w k6 b)) k102) (y (s (w (w k98 k98) (q k3 (w k108 k109))) (q (w (w k9 k108) a) (y (s k96 (w (w k4 k93) b)) (w (w k25 (s k3 k110)) k110)))) (s (w (w k32 k32) k38) (q (w k53 a) (w (w (w k111 k111) (y (s k3 k110) (s a k110))) (y k110 (s k109 a))))))) (q (q a k112) (s (w (w k74 k74) (w k74 k104)) (y (q k113 (w (w (w k105 k105) (s k17 k47)) (q a k115))) (q k101 (w (w (w k105 k69) (s k17 k102)) (q a k114)))))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc10 : PChk ztAll 0 sc10 8192 10923 32768 65536 8192 16384 32768 65536 := ⟨by decide +kernel⟩
private def sc11 : BTree := s a (q a k35)
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc11 : PChk ztAll 0 sc11 5461 10923 0 32768 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc12 : BTree := q k35 (w (y (s k55 (w (y (q a (y (s k17 (q a (w (s a (q a k105)) k65))) (s a (q a (w k39 k39))))) (q a (s k17 (q a (w k48 (y k69 k84)))))) (y (q a (y (s k17 (q a (w k77 k39))) (s a (q a (w k39 k39))))) (q a (s k17 (q a (w (y k69 k63) (y k69 k63)))))))) (s a (q a (w (y (s a (q a (w k75 k117))) (s a k67)) (y (s a (q a (w k117 k117))) (s a k67)))))) (s (q a k118) (y (q k63 (w (y (s k55 (y (q a (w k39 k39)) (q a (w k75 k105)))) (s k17 (w (q a (y k69 k63)) (q a k48)))) (y (s k55 (y (q a (w k105 k105)) (q a (w k105 k69)))) (s k17 (w (q a k48) (q a k48)))))) (w (q a (y (s a (q a (w k117 k63))) (s a (q a k58)))) (q a (y k120 (s a (q a k39))))))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc12 : PChk ztAll 0 sc12 5461 8192 32768 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc13 : BTree := q k114 (s (w (q a k121) (q a k63)) (y (q (q a (w k55 a)) (y (s (w k38 k102) (q (w k53 a) (y (w (w (w k105 k69) (s k17 k102)) k123) (w (w (w k69 k69) k103) k123)))) (s (w k68 k68) (y (q k101 (w (w k39 k103) k114)) (w (w (q a k103) (q a k124)) (q a k114)))))) (q k55 (y (s k53 (w (w (q a k119) (q a (y k124 k31))) (q a k123))) (s k102 (w (w (q a k39) (q a k63)) (q a k114)))))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc13 : PChk ztAll 0 sc13 8192 10923 32768 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc14 : BTree := w (s a (y (q a (w (y (s a (q a (w k86 (s a (q a (y k39 k31)))))) (s a (q a (w (s a (q a k75)) (s a (q a k75)))))) (s k17 (y (q a (w (s a (q a (y k39 k31))) (s a (q a k126)))) (q a (w (s a (q a k48)) (s a (q a k75)))))))) (q a (w (s a (q a (w (s a (q a (y k55 e))) (s a (q a (y k55 e)))))) (s a (q a (w (s a (y k63 e)) (y k64 e)))))))) (s k17 (q a (y (s k63 (y (q k17 (s k53 (y (w (q a (w k85 k76)) k123) (w (q a k60) k114)))) (q a (s k68 (y (w (q a k60) k17) (q a (w k124 a))))))) (s k17 (q a (y (s k17 (w (q a (y k101 e)) k114)) e))))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc14 : PChk ztAll 0 sc14 5461 10923 0 65536 32768 65536 0 65536 := ⟨by decide +kernel⟩
private def sc15 : BTree := y k138 (s (w k55 k31) (w (q a (y (s (w k55 a) (s (w k55 e) e)) (s k101 (s (w k17 e) e)))) k137))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc15 : PChk ztAll 0 sc15 10923 21846 0 65536 0 65536 0 65536 := ⟨by decide +kernel⟩
private def sc16 : BTree := y (y (s b (w k3 k7)) (w (s b (w k9 (y b k7))) (s b (w (s b (y b k7)) (s b k139))))) (w (s b (w (y (s b k11) (s b (w (s a (y k7 (w k3 k9))) (y (s b (w k3 k9)) (s b k141))))) (y (s b (w (y k3 (s b k91)) (y k7 k143))) (s a (w (y (s b k11) (s b (w (s b k144) (s b (y k3 k30))))) (y (s b k141) (s b (w k145 k145)))))))) (s k0 (w (y (y (s b (w k9 k8)) (s b (w k147 k147))) (s a (w (y (s b k141) (s b (w k145 k145))) (y (s b k141) (s b (w k145 (s a (y k36 k17)))))))) (y (s k3 (y k26 (w k147 k147))) (s k3 (w (y (s b k141) (s b (w k79 (s a (s a k19))))) (y k148 (s b (w (s b k76) k149)))))))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc16 : PChk zt1 1 sc16 0 5461 0 65536 0 16384 0 65536 := ⟨by decide +kernel⟩
private def sc17 : BTree := s a (w (y (s a (w (y (s a (w k79 (s a (y k35 k35)))) (s a k150)) (y (s a (w (y k151 k152) (y (s b (y k16 k17)) (s a (s a k52))))) (s a (w (s a (y k84 k17)) (s a (y k54 k31))))))) (s a (w (s a (y k83 k54)) (s a (y k150 k45))))) (y (s a (w (y (s a (y (w (s b (y (w a k3) k17)) (s a (y k30 k31))) (w k45 (s a k56)))) (s a (w (s a (y k54 (s a (q a k35)))) (s a (y k54 k58))))) (y (s a (y (w k154 k154) (w k81 k81))) (s a (w (y k152 k155) (y k152 (s a k103))))))) (s a (w (s a (y k150 (s a k56))) (s a (y k150 k81))))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc17 : PChk zt1 1 sc17 0 2730 0 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc18 : BTree := s a (w (y (y (s a (w (s a (y (w k154 (s a k111)) (w k81 (s a k156)))) (s a (y (w (s a (y k30 k101)) k79) k158)))) (s a (w (s a (w (y k152 k159) k160)) (s a (w (s a (y k58 k31)) (s a (y k63 k31))))))) (s a (w (y (s a k150) (s a (s a k161))) (y (s a k150) k162)))) (y (s k17 (y (w (s a (y (w (s a k164) (s a k164)) (w (s a k75) k117))) (s a (y k165 (s a (w k31 k43))))) (w (s a k167) (s a (y k169 k54))))) (s a (w (y (s a (w k79 k117)) k162) (y k170 (s a k169))))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc18 : PChk zt1 1 sc18 2730 5461 0 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc19 : BTree := w (s a (w (y (s a (w (s a (y k46 k17)) (y k172 k55))) k162) k173)) (s a (w k173 (y (s a (y (w (s a (y k85 k17)) (s a (y k124 k17))) k81)) (s a k81))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc19 : PChk zt1 1 sc19 0 5461 0 65536 32768 65536 0 65536 := ⟨by decide +kernel⟩
private def sc20 : BTree := s (y (y k175 (s b (w k16 k17))) k31) (y (y (y (y (w k0 k1) k97) k176) (w (w (s k76 (y (y (w k10 k6) (w k147 (s b k37))) (w (y (s b (w (s b k18) k132)) (s b (w (s b k43) (s b k43)))) (y k177 k177)))) (s k76 (y (y k25 (w k28 k28)) (w k154 (s a (y k135 k31)))))) (s k80 (y (y (s k3 (w k36 b)) (s k109 (w k178 b))) (s k53 (y (w k53 a) k180)))))) (w (w (y (s k17 (y (w (s a (y k169 k54)) (s a (y k54 k124))) (w (s a (y k54 k85)) (s a (y k124 k31))))) (s a (w (y k182 k152) (y k162 (s a k85))))) (s k55 (y (y (w k154 k154) (w k154 k157)) (w (s a (y k169 k124)) k183)))) (s k80 (y (y (s k101 (y k180 k180)) (s k101 (y k180 (w k184 a)))) (y (s k17 (w (w k124 k31) a)) (s k17 k186))))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc20 : PChk zt1 1 sc20 5461 10923 0 65536 0 32768 0 65536 := ⟨by decide +kernel⟩
private def sc21 : BTree := s k17 (w (w (y (s a (y k167 k81)) (s a k187)) (y (s a (y (w k157 k64) k81)) (s a (y k85 e)))) (y (s k17 (y (s k101 (y (w k184 a) k112)) (s k17 (w k161 a)))) (s a (y (y k112 e) e))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc21 : PChk zt1 1 sc21 5461 10923 0 65536 32768 65536 0 65536 := ⟨by decide +kernel⟩
private def sc22 : BTree := y (y (y (y (y (s k6 b) (y (s k96 k3) (w k128 k128))) (s k37 (w (y k128 k128) b))) (s (w k30 k108) (s (w (y (w k108 b) k101) a) (w (s (y k131 a) e) e)))) (s k60 (s k189 (w k190 e)))) (s k124 (w (y (s k55 (s k43 e)) (s k17 e)) (s a e)))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc22 : PChk zt1 1 sc22 10923 21846 0 65536 0 65536 0 65536 := ⟨by decide +kernel⟩
private def sc23 : BTree := y (y k147 k191) k197
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc23 : PChk zt2 1 sc23 0 5461 0 65536 0 16384 0 65536 := ⟨by decide +kernel⟩
private def sc24 : BTree := s a k201
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc24 : PChk zt2 1 sc24 0 2730 0 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc25 : BTree := s a k203
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc25 : PChk zt2 1 sc25 2730 5461 0 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc26 : BTree := s a (w (w (y (s a (w (s a (y k44 k17)) (s a (y (y k84 k17) k17)))) k152) (y (s a (y (w (s a k82) (s a k82)) k54)) k162)) (w (y (s a (y (w (s a (y k103 k17)) (s a (y k85 k17))) k81)) k162) (y (s a (y k167 k81)) k162)))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc26 : PChk zt2 1 sc26 0 5461 0 65536 32768 65536 0 65536 := ⟨by decide +kernel⟩
private def sc27 : BTree := s (y (y k175 (s a (w k16 k17))) k31) (y (y (y (y (w k3 k1) k97) k176) (w (w (s k198 (y (y (w k10 k130) (w k147 k204)) (w (y k148 (s a (w (s b k76) k149))) (y (s b (w k132 k30)) (s b k169))))) (s k76 (y (y k25 (w k28 k28)) (w (s k17 (y (s a (w k109 a)) k124)) (s a k111))))) (s k80 (y (s (w k18 k109) (y (w k36 b) (w (w k108 k109) b))) (s k53 (y (w (w k6 k17) b) k180)))))) (w (w (s k55 (y (y (w (s a (y (w k117 k198) (s a (w k31 k43)))) (s a (y k54 k54))) (w (s a k150) (s a (y k85 k124)))) (w (y (s a k202) k152) (y k162 (s a k85))))) (s k55 (y (y (w (s a (y k124 k124)) k154) (w k154 k157)) (w (s a (y k169 k31)) k183)))) (s k80 (y k205 (s k53 (y (w (w k124 k31) a) k186))))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc27 : PChk zt2 1 sc27 5461 10923 0 65536 0 32768 0 65536 := ⟨by decide +kernel⟩
private def sc28 : BTree := s k17 (w (w (y (s a (y (w k157 k64) (s a k161))) (s a k206)) (y (s a (y (w k64 k64) k54)) k187)) (y (s k17 (y (s k17 (y (w k124 a) k113)) (s k17 (w k53 a)))) (s a (y k112 e))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc28 : PChk zt2 1 sc28 5461 10923 0 65536 32768 65536 0 65536 := ⟨by decide +kernel⟩
private def sc29 : BTree := y (y (y (y (y (s k6 b) (w k208 (s k1 b))) (s k130 (w (s k9 k131) b))) (s (w k30 k108) (s (w (w (y k108 k17) a) a) k190))) (s k185 (s k189 (w k209 e)))) (s k124 (w (s k118 (y k210 e)) k122))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc29 : PChk zt2 1 sc29 10923 21846 0 65536 0 65536 0 65536 := ⟨by decide +kernel⟩
private def sc30 : BTree := y (w k147 (s k3 (y k2 k97))) (w k191 (s k6 (w (s k7 (w k23 k23)) (s k6 (y k1 (w k6 b))))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc30 : PChk zt3 1 sc30 0 10923 0 65536 0 8192 0 65536 := ⟨by decide +kernel⟩
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc31 : PChk zt3 1 k213 0 5461 0 65536 8192 16384 0 65536 := ⟨by decide +kernel⟩
private def sc32 : BTree := s (s k3 (w k16 k17)) (w (s (w (y k0 k17) k198) (w (y (y k26 (w k147 k204)) (w (y (s b (w (s b k98) k10)) (s a (w k40 (s b (q b k43))))) (y (s b (w (s b k18) k132)) (s b (w (s b k59) (s b k43)))))) (y (y k91 (w k28 k28)) (w (s k17 (y (s a (q a k109)) k69)) (s a (y k30 k31)))))) (s (w k214 k55) (y (s (w k18 k109) (y (w k96 b) (w (w k108 k109) b))) (s k53 (y (w (w k6 k17) b) (w (w k30 k108) a))))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc32 : PChk zt3 1 sc32 5461 10923 0 65536 8192 16384 0 65536 := ⟨by decide +kernel⟩
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc33 : PChk zt3 1 a 0 2730 0 32768 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc34 : BTree := y (s a (w (y (s a (w (y (q b k143) (q a (s b k52))) (y (s b (q a k14)) (s b (q a (w k59 (s a (q a k19)))))))) (s a (w (s a (y (q a k54) k17)) (s a (y k66 (s a (q a k57))))))) (y (w (s b (y (s b (y (s b (q b (q b k7))) (q b k91))) (s a (q a (w (s a (q a k19)) k22))))) (s a (y (s a (y (q b k92) (q b (w k9 k132)))) (s a (q a (w k48 k79)))))) (s a (w (s a (y (q a k80) (s a (q a k57)))) (y k120 k155)))))) (s a (w (s a (w (y k48 k17) (y k48 k17))) (s a (y k49 k58))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc34 : PChk zt3 1 sc34 0 1365 32768 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc35 : BTree := y (w (s a (y (w (s a (y (y (s b (q b k14)) (s b (q b k26))) (s a (w (s a (q b (y (w a k3) k17))) (q b k166))))) (s a (y (y (s b (q b k194)) (s b (q b (w k133 k215)))) (s a (w (q a k166) (q a k166)))))) (s a (w (y k120 k155) (y k120 k155))))) (s a (y (w (s a (y (w (s b (q a (y k132 (s b k214)))) (s b (q a (y k10 (s b k214))))) (s a (w (q a k166) (q a k79))))) (s a (y (w (s b (q a (y k132 (s b k30)))) (s a (q a (y k132 (s b k30))))) (s a (w (q a k48) (q a k48)))))) (s a (w (y k120 (s a (s a (q a k57)))) (y (s a (q a k202)) (s a (s a (q a k57))))))))) (s a (w (s a (y k49 k45)) (s a (y k49 k45))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc35 : PChk zt3 1 sc35 1365 2730 32768 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc36 : BTree := s a k217
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc36 : PChk zt3 1 sc36 2730 5461 0 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc37 : BTree := s k31 (w (w (s k55 (y (y (w (s k17 (y (w (s a k198) k149) k58)) (s a (y k103 k103))) (w (s a (w k75 k75)) (s a (w k117 k63)))) (w (y (s a (s a k161)) (s a k85)) (s a (y k58 k31))))) (s k55 (y (y (w (s a (y k85 k124)) k154) (w k182 (s a k39))) (w (s a (y k103 k31)) k183)))) (s k80 (y k205 (s k53 (y (w k60 a) k180)))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc37 : PChk zt3 1 sc37 5461 10923 0 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc38 : BTree := w (s a (w (w (s a (y (w (s a (y k45 k17)) (s a (y k45 k17))) k55)) (y (s a (w (s a (y k80 k17)) (s a (y k80 k17)))) k63)) (w (y (s a (w (y k166 k55) (y k157 k55))) k64) (y (s a (w (y k157 k55) (y k64 k55))) k64)))) (s k17 (w (w (y (s a (w k219 k219)) (s a k206)) (y (s a (y (s a k202) k85)) k187)) (y (s k17 (y (s k17 (w k161 a)) (s k17 k113))) (s a (y (s a (w k17 e)) e)))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc38 : PChk zt3 1 sc38 0 10923 0 65536 32768 65536 0 65536 := ⟨by decide +kernel⟩
private def sc39 : BTree := y (y (y (y (y (s k6 b) (s k6 k3)) (s k130 (w (w (s k1 b) b) b))) (s (s k3 (w k36 a)) (s (w (w (y k108 k17) a) b) k190))) (s k185 (s k189 (w k209 e)))) (s k124 (w (s k55 (y k210 e)) k122))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc39 : PChk zt3 1 sc39 10923 21846 0 65536 0 65536 0 65536 := ⟨by decide +kernel⟩
private def sc40 : BTree := y (y (w k147 (s k3 k97)) (w (w (s b k11) (s b (w (s b (y b k7)) (s b k139)))) (s k6 (w (s k3 (w k139 k139)) (s k3 (y b k127)))))) k220
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc40 : PChk zt4 1 sc40 0 10923 0 65536 0 16384 0 65536 := ⟨by decide +kernel⟩
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc41 : PChk zt4 1 k222 0 5461 0 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc42 : BTree := s k31 (w (w (s k55 (y (w (y (s a (y k33 k33)) (s a (q a k54))) (y (s a (y (s a k110) k31)) k70)) k167)) (s k55 (y (w (y (s a (y k31 k30)) k70) (y k39 k85)) (w k75 k64)))) (s k80 (y (y (s k101 (y (w k102 b) (w k102 a))) (s k17 k186)) (s k101 (y (w k102 a) k113)))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc42 : PChk zt4 1 sc42 5461 10923 0 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc43 : BTree := w (s a (w (w (s a (y (w k55 k87) k17)) (s a (y k223 k17))) (w (s a (y k223 k17)) (s a (y (w (y k124 a) k63) k17))))) (s k17 (w (w (s a (y k119 k17)) (s a (y k119 k17))) (s k17 (y (y (s k17 k113) k124) k123))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc43 : PChk zt4 1 sc43 0 10923 0 65536 32768 65536 0 65536 := ⟨by decide +kernel⟩
private def sc44 : BTree := y (y (y (y (y k128 (s k96 k3)) (s k130 (w (s k9 b) b))) (s (s k3 (w k36 a)) (w (s (w (s k3 k18) a) (s k43 e)) a))) (s k185 (s (w (w k76 a) a) (w k137 e)))) (s k31 (w (s k55 (s (y k122 e) e)) a))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc44 : PChk zt4 1 sc44 10923 21846 0 65536 0 65536 0 65536 := ⟨by decide +kernel⟩
private def sc45 : BTree := y (y (w k224 (s (y b k225) (w (y b k225) k139))) (w (y k226 (q k227 k3)) (s (s k228 (q k230 b)) (w (y (q k230 b) (q k93 k3)) (s (y k225 k231) (w (y k225 k231) (y (y b k225) k232))))))) (q (y (q (w (s b (w b k7)) (s k6 k25)) (w b (s b (w b k6)))) (w (s b (w k3 k8)) (s k8 (w (s k3 (q (w k1 k6) b)) (s k6 (w k6 k132)))))) (y (w k93 (s k6 (w (y k132 k93) (y (s k3 (w k95 k233)) (s k7 (y (w k3 (s b k225)) k4)))))) (w b (q k6 (w b (s b (y k4 b)))))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc45 : PChk zt0 2 sc45 0 5461 0 65536 0 8192 0 65536 := ⟨by decide +kernel⟩
private def sc46 : BTree := y (y (q (w (w b k10) (s b k234)) b) (w (s b (s b (q (q (w k3 k8) b) b))) (s b (q (w k235 (s b k234)) b)))) (w (s b (q (w (s b (q (y k7 (s a (q (w k3 k9) b))) b)) (q (y (s b (w k9 k204)) (s b (w (s b (s a k236)) (s b (q (y k6 (s b k8)) a))))) a)) b)) (s k108 (q (w (y k237 (s b (q (w (s b (y (s b k8) (s b (q k14 b)))) (s a (y (s b (q k142 b)) (s b (q k194 b))))) b))) (s k30 (y (q (w (s b (y k6 (s b (s b (q k238 b))))) (s k3 (y k28 k143))) a) (w (q (s a (y (s b (w k9 k132)) (s a (w k10 k215)))) b) (q (s k16 (y (s a k194) (s a (w k215 k215)))) a))))) a)))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc46 : PChk zt0 2 sc46 0 2730 0 65536 8192 16384 0 65536 := ⟨by decide +kernel⟩
private def sc47 : BTree := y (q (s k0 (q (y k7 k7) a)) b) (q (s k3 (q (w k16 k6) a)) b)
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc47 : PChk zt0 2 sc47 2730 5461 0 32768 8192 16384 0 65536 := ⟨by decide +kernel⟩
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc48 : PChk zt0 2 k248 2730 5461 32768 65536 8192 16384 0 65536 := ⟨by decide +kernel⟩
private def sc49 : BTree := w (s a (q (w (y (s a (q (w k251 (s a (q (y k253 k253) a))) a)) (s a (q (w k251 (s a (q (y k84 k35) a))) a))) (y (s a (q (w (s a (y (s a (q (y k16 k17) b)) k254)) (y (s b (q (y (s b (s a k90)) (s b (s a (w a k16)))) a)) (s a (s a (q (w k76 k63) a))))) a)) (s a (q (w (s a (y (s a (q k52 a)) k255)) (s a (y k256 (s a (q k52 a))))) a)))) a)) (s k114 k266)
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc49 : PChk zt0 2 sc49 0 2730 0 65536 16384 24576 0 65536 := ⟨by decide +kernel⟩
private def sc50 : BTree := w (s a (w (s a (q (y (s a (q (w k63 k251) a)) (s a (q k52 a))) a)) (s a (q (y (q (s a (w k79 (y (s a k84) k31))) a) (s a (q k83 a))) a)))) (s a (w (s a (q (y (w (s a (q (y k255 k84) a)) k267) (s a k268)) a)) (s k17 (q (y (w k267 (s a (y (s a (q k54 a)) (s a (s a (q k35 a)))))) (s a k268)) a))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc50 : PChk zt0 2 sc50 0 2730 0 65536 24576 32768 0 65536 := ⟨by decide +kernel⟩
private def sc51 : BTree := s k55 (q (y (w k17 k31) k17) a)
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc51 : PChk zt0 2 sc51 2730 5461 0 32768 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc52 : BTree := y (s (q (y (q k54 a) k31) a) k277) (s k84 (w (y (q (w (s a (y (s a (q k54 a)) (s a (s a (q (q e k278) a))))) (s a (y k281 k282))) a) (q (w (s a k166) (s a k166)) a)) (y (q (s k17 (w (y k281 (s a k247)) (y k182 k284))) a) (q (s k17 k167) a))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc52 : PChk zt0 2 sc52 2730 4095 32768 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc53 : BTree := s (y (q (s k55 (y k252 k17)) a) k63) (y (y (w (q (s k273 (y (w (s k17 (y k274 (q k285 a))) (s k17 (y k280 k280))) (w (s k17 (y k280 k245)) (s k17 (y k245 k245))))) a) (s k273 (q (y (w (s k17 (y k245 k288)) (s k17 (y k247 k247))) (w (s k17 (y k288 k247)) (s k17 (y k54 k54)))) a))) (w (q (s k31 (w (y (s a (w k259 k263)) (s a (w k276 k63))) (y (s a (y k247 k283)) k170))) a) (s k289 (q (w (y (s a (y k283 k54)) k182) (y (s a (y k85 k124)) k182)) a)))) (w (y (s k55 (q (w (y k162 k152) (y k162 k152)) a)) (s k17 (q k167 a))) (s k250 (y (q (w (y (s a k169) (s a k85)) k160) a) (w (s a k273) (s a (q (q e k156) a)))))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc53 : PChk zt0 2 sc53 4095 5461 32768 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc54 : BTree := w (y (w (s a (y (s a (w (s a (q k71 a)) (q (s a (y k253 k17)) a))) (s a k83))) (s a (y (w (s a (q (y k81 k85) a)) (s a (y k271 k255))) (s a (w k64 k64))))) (s a (w k81 (s a k83)))) (s k87 (y (w (y (w (s a (y k271 k255)) (s a (y k271 k255))) (s a (w (s a k263) k162))) (s k55 (y (w (s k17 (y (q k81 a) k291)) (s k17 (y k119 k291))) (w k162 k162)))) (w k170 (s k17 k119))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc54 : PChk zt0 2 sc54 0 5461 0 65536 32768 65536 0 65536 := ⟨by decide +kernel⟩
private def sc55 : BTree := y (y (y (y (s k9 k9) (s (w k293 k295) (w k226 (q (q b k231) b)))) (q (s (q (y k208 (w k1 k6)) (y k1 k3)) (y (q (w k1 k1) (w b k4)) (w (q k208 b) (s k6 k231)))) (s (y (w k1 k3) (w k208 (s k3 k96))) (w (y (w k9 k3) (w k93 (s k9 k296))) (y k6 (w (s k9 k232) (s k3 k297))))))) (q (s (y (w (q (y k1 k1) b) (s k229 k298)) (w k6 (q (s k3 k16) a))) (w (y (s k236 (y k7 k3)) (s k17 (q (w k16 k17) a))) (s (y (y k231 k7) k278) (y (w (q k114 a) (q k108 a)) k53)))) (q (y (s k229 (w k3 k59)) (s a k16)) (y (s (s (y k7 b) (y k7 b)) (w (y (y k7 b) b) (y (w (s b k93) k134) k6))) k16)))) (s k299 (w (y (q k60 a) k35) (s k118 (y k252 k17))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc55 : PChk zt0 2 sc55 5461 10923 0 32768 0 32768 0 65536 := ⟨by decide +kernel⟩
private def sc56 : BTree := y (w (y b k293) k95) (w (w (s k300 (y k293 (w k228 (q (y k4 b) b)))) (s k226 (y k293 (w k226 k226)))) (s (w (q (q b k297) b) (q (q b k297) b)) (y (q (y b k128) b) (q (q b (q k3 (w k6 b))) k96))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc56 : PChk zt0 2 sc56 5461 10923 32768 65536 0 4096 0 65536 := ⟨by decide +kernel⟩
private def sc57 : BTree := w (y (s (q k7 k231) (w (y k4 k6) (y k301 k6))) (s (w (q k1 b) k208) (w (s k9 k144) (s k9 k146)))) (s (y (s k94 (q b (q k3 k229))) (s k90 k90)) (y (y (q b (q k3 (w k229 k229))) (y (q b k294) (s k3 k96))) (y (s k96 k96) (s k36 (w k96 b)))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc57 : PChk zt0 2 sc57 5461 10923 32768 65536 4096 8192 0 32768 := ⟨by decide +kernel⟩
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc58 : PChk zt0 2 k306 5461 8192 32768 65536 4096 8192 32768 65536 := ⟨by decide +kernel⟩
private def sc59 : BTree := s (w (w k139 k132) k134) (y (w k26 (y b k128)) (w (w (s k139 (w (q (q k0 k9) b) (q (y k6 k4) b))) (s k139 (q (y k130 k4) b))) (s (q k97 b) (q (y k3 k231) b))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc59 : PChk zt0 2 sc59 8192 10923 32768 65536 4096 6144 32768 65536 := ⟨by decide +kernel⟩
private def sc60 : BTree := s (w (w (s (y k3 k93) (y k293 k4)) (s k232 (y k225 k4))) (s (w k232 k232) (w (y k225 (q k1 k3)) (y k225 (q k4 k3))))) k309
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc60 : PChk zt0 2 sc60 8192 10923 32768 65536 6144 8192 32768 65536 := ⟨by decide +kernel⟩
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc61 : PChk zt0 2 k311 5461 10923 32768 65536 8192 16384 0 32768 := ⟨by decide +kernel⟩
private def sc62 : BTree := y (w (s k229 (y (w b (y k2 a)) (w a k16))) (s (y (q k16 (w b k16)) (w b k16)) (y (q (y (w k16 b) (w k16 b)) (w k302 (y k109 b))) (w (s b k16) (s k16 k109))))) (w (s a (w k35 k31)) (s k17 (y k312 k312)))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc62 : PChk zt0 2 sc62 5461 10923 32768 65536 8192 16384 32768 49152 := ⟨by decide +kernel⟩
private def sc63 : BTree := y (y (w b (y (s (q b k2) (w b (y (q k5 (s k3 (w k4 (s k3 (y (w k3 k302) k93))))) b))) a)) k16) k31
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc63 : PChk zt0 2 sc63 5461 8192 32768 65536 8192 16384 49152 65536 := ⟨by decide +kernel⟩
private def sc64 : BTree := y (w (y (s k4 (w k4 (q k229 k3))) (q b (w b k302))) (w (s (y k3 k93) (y k25 (q b k25))) (s k297 (y k130 (q b k130))))) (w b (q a (y (s b (w b k16)) b)))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc64 : PChk zt0 2 sc64 8192 10923 32768 49152 8192 12288 49152 65536 := ⟨by decide +kernel⟩
private def sc65 : BTree := y (q (s k229 (q b (y (q b (y (w b k8) b)) b))) (s (w k229 k10) (w (y (s k8 (w (y (s b (q k14 b)) (s b k232)) (y (s b k227) (y (s b k293) (s k3 k293))))) (q b (s b (y k7 b)))) (y (s k6 (w (y k204 (s k6 (w (q k24 b) (q (q k0 k6) b)))) (s k9 (y k6 (w (q (s k3 k297) b) (q (s k3 k297) b)))))) (s (y k8 k93) (y (w (s k293 (y (w k93 (y k293 k93)) k93)) (s k293 (w (y k226 k89) (s k293 (y k293 (w k293 k300)))))) (q b (w b (s b (y k231 b)))))))))) (q b k16)
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc65 : PChk zt0 2 sc65 8192 8874 49152 65536 8192 10240 49152 65536 := ⟨by decide +kernel⟩
private def sc66 : BTree := y (w (q (y k4 b) k134) (s k297 (y k232 k4))) (q b (y (q b k8) b))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc66 : PChk zt0 2 sc66 8874 9557 49152 57344 8192 10240 49152 65536 := ⟨by decide +kernel⟩
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc67 : PChk zt0 2 k313 8874 9557 57344 65536 8192 9216 49152 65536 := ⟨by decide +kernel⟩
private def sc68 : BTree := q k3 (q (y (q b (y k8 b)) b) (y (w (y (s k2 (w b (s (y k7 b) (y (w k301 (y (s k3 (w k93 k293)) k24)) b)))) b) (s (w (y k6 b) (s k3 (y b k4))) (y (s (w k26 k26) (w (w (y (s k293 (w (s k232 (y k225 k93)) (s k225 k224))) (q b (y (s b (w b k6)) b))) (s (y k130 (w k225 k293)) (y (w (s (y b k231) k224) (q (q b (s b k1)) b)) (w (y (s k225 (w k93 k300)) k94) (s k304 (y k300 (q b k132))))))) (s (w (w (y k3 k293) (y k3 k293)) (y k1 k228)) (y (q (w (q k0 k3) b) b) (w (s (y k293 k231) (y k225 k231)) (s k225 e)))))) (w (q b (s b (y (w b k4) b))) (q (y k6 b) (s (w k229 k10) (y (s (w k19 k95) (w (y (s k96 (w k0 b)) k93) (s k0 e))) (w b (q b (y k128 b)))))))))) b))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc68 : PChk zt0 2 sc68 8874 9557 57344 65536 9216 10240 49152 65536 := ⟨by decide +kernel⟩
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc69 : PChk zt0 2 k315 9557 10923 49152 65536 8192 10240 49152 65536 := ⟨by decide +kernel⟩
private def sc70 : BTree := w k16 (y (q a (w (y k24 b) (q b (y (q a (s k6 k3)) b)))) a)
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc70 : PChk zt0 2 sc70 8192 10923 49152 65536 10240 12288 49152 65536 := ⟨by decide +kernel⟩
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc71 : PChk zt0 2 k31 8192 10923 32768 65536 12288 16384 49152 65536 := ⟨by decide +kernel⟩
private def sc72 : BTree := w (w (y (q (s k55 (y k53 k17)) a) k63) (y (s k55 (q k156 a)) k63)) (s (y (q (w k43 k114) a) k17) (y (w k250 k262) k184))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc72 : PChk zt0 2 sc72 5461 10923 32768 49152 16384 32768 0 65536 := ⟨by decide +kernel⟩
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc73 : PChk zt0 2 k321 5461 8192 49152 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc74 : BTree := y (s (w (y (q (q e k320) a) k244) (y k289 k31)) (y (y (w (w k280 (q k76 a)) k123) (s (w k278 a) (w (w k244 k275) k122))) (y (s k113 (w (w k244 k246) a)) (s k101 (w (w (w k278 k278) (q k43 k17)) a))))) (s (w k80 k46) (y (w (w (w (s a (y k278 k17)) (s a k156)) (s k17 (y k101 k101))) k112) (w (w k119 (s a k156)) k123)))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc74 : PChk zt0 2 sc74 8192 10923 49152 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc75 : BTree := s (w k136 k136) (w (y (w (s k87 (y (w (s k17 (y k119 k85)) (s k17 (y k81 k85))) (w k157 k64))) (s k63 (y (w (s k17 (y k45 k85)) (s k17 (y k45 k31))) (w k64 k64)))) (w (s k17 (w k206 (y k63 e))) (s k17 (y (s a (q e k184)) e)))) (s (y (w k76 k31) k31) (y (s (w k156 k55) (y (y (w (w k54 k63) k114) (w (q e k60) a)) (q e (y k186 k112)))) (y (y (q e (q e (s k17 (w k17 e)))) e) e))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc75 : PChk zt0 2 sc75 5461 10923 0 65536 32768 65536 0 65536 := ⟨by decide +kernel⟩
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc76 : PChk zt0 2 k324 10923 16384 0 65536 0 8192 0 65536 := ⟨by decide +kernel⟩
private def sc77 : BTree := q (s (s (y (s (w k232 (q k229 a)) (w k107 (s k229 k0))) (w (s k17 k278) (s k108 k278))) (s (w (y (y k231 (s k3 a)) (s k3 k17)) (y (s k0 k0) k114)) (w (y (w k59 k59) k53) (y (y k17 k109) k114)))) (y (s (y (w (s k36 k96) k43) (w (s k17 k96) k109)) k190) (s (w (s k53 (w k55 a)) (s k43 a)) k209))) (y k325 (s (s (q k35 (w a k114)) (q (w k114 k31) (w k31 (s k17 k87)))) (w (q (s k136 (y (s a e) a)) (s (y (w k114 k114) a) (y k101 a))) (s (q k278 (y k74 a)) e))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc77 : PChk zt0 2 sc77 10923 16384 0 65536 8192 16384 0 65536 := ⟨by decide +kernel⟩
private def sc78 : BTree := s (s (q (w k121 (y (s k17 k17) a)) (y (w a k278) a)) (w (s k118 (y k262 k17)) (y (s (y k278 a) (y (w a (q a a)) a)) k114))) (w (s (y (s k161 k156) k136) (s k61 e)) (s (y (w (y (q a a) a) (y k68 a)) k17) e))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc78 : PChk zt0 2 sc78 10923 16384 0 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc79 : BTree := s (s k55 (w k326 k326)) (s (y (y k112 k115) k115) (y k209 e))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc79 : PChk zt0 2 sc79 10923 16384 0 65536 32768 65536 0 65536 := ⟨by decide +kernel⟩
private def sc80 : BTree := y (y k328 (w (q (s (s (y (s k17 k17) a) (s k326 k55)) (y (s a e) a)) (y (s (s k326 (s k55 (y (q a a) a))) (y (s k17 e) a)) (s k31 a))) (s (s (y (q k31 k121) k17) (y (s (q k17 (y (q a a) a)) (y (q a (q a a)) a)) k17)) e))) (s (s k55 (y k115 k17)) (y (s a e) e))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc80 : PChk zt0 2 sc80 16384 21846 0 65536 0 65536 0 65536 := ⟨by decide +kernel⟩
private def sc81 : BTree := y (y (w k300 (s (y b k225) k293)) (q (q (s k7 (w k3 k7)) (w b (s b (y k0 b)))) (s k6 (w b (w k3 k9))))) (q (y (w (s b (w b k7)) (s k6 (w k10 k134))) (w (s b (w k3 k330)) (s k6 (w (s k3 (q (w k1 k1) b)) (s k1 k25))))) (y (w k0 (s k1 (w k229 (y (s b (w b k7)) k4)))) (w b (s b (y k93 b)))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc81 : PChk zt1 2 sc81 0 5461 0 65536 0 8192 0 65536 := ⟨by decide +kernel⟩
private def sc82 : BTree := y (y (q (s b (w (w b k2) (q (w k28 k204) b))) b) (w (s b (s b (q (q (w k3 k330) b) b))) (s b (q (w (s b (q (w k139 k10) b)) (s b (q (w (s b (y b k7)) k204) b))) b)))) (w (s b (q (w (s b (q (y k8 (w k9 k331)) b)) (q (y (s b (w k10 (s b k233))) (s b (w k332 (s b (y (s b k8) k333))))) a)) b)) (s k1 (q (w (y (s b (q (w k332 (s b (y k6 (s b k8)))) b)) (s b (q (w (s b (y k333 k235)) (y (s b k334) (s b (w k204 k336)))) b))) (s k132 (y (q (w (s b (y k8 (s b (q (q e k92) b)))) (s k3 (y k28 (s b k14)))) b) (w (q (s k3 (y (s b (w k132 k10)) k337)) b) (q (s k16 (y (w k204 k204) k339)) a))))) a)))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc82 : PChk zt1 2 sc82 0 2730 0 65536 8192 16384 0 65536 := ⟨by decide +kernel⟩
private def sc83 : BTree := q (y (s k3 (q k144 b)) (s k3 (q (w k3 k108) a))) a
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc83 : PChk zt1 2 sc83 2730 5461 0 32768 8192 16384 0 65536 := ⟨by decide +kernel⟩
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc84 : PChk zt1 2 k342 2730 5461 32768 65536 8192 16384 0 65536 := ⟨by decide +kernel⟩
private def sc85 : BTree := s a (q (w (y (s a (q (w (s a (q (y (s a (q (w k16 k0) a)) k253) a)) (s a (y (q (w k9 k215) b) (s a (q (w k43 k198) a))))) a)) (s a (q (w k344 (s a (q (y (s a k52) k255) a))) a))) (y (s a (q (w (y (s b (q (w (s b (y k3 k16)) (s a (y k0 (w a k3)))) a)) (s a (q (w (s a (s a (q (y k16 k17) a))) k157) a))) (y (s b (y k235 (s b (q (w (s b (w a k3)) (s b (s a (w k3 k16)))) b)))) (s a (w (s a (q (y k30 k35) a)) (s a (q (y k149 k31) a)))))) a)) (s a (q (w (s a (y (s a (q k83 a)) (s a (q k52 a)))) (s a (y (s a (q k150 a)) k265))) a)))) a)
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc85 : PChk zt1 2 sc85 0 1365 0 65536 16384 24576 0 65536 := ⟨by decide +kernel⟩
private def sc86 : BTree := s k17 (y (q k347 a) (w (s a (q (w (s a (q (y (w (s a k251) k260) (s a k83)) a)) (y (s a (q (w k260 k260) a)) (s a k271))) a)) (s a (q (w (y (s a (q (w (s a (s a k71)) (s a k166)) a)) (s a k271)) (y (s a (q (w (s a k166) (s a k166)) a)) (s a k271))) a))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc86 : PChk zt1 2 sc86 1365 2730 0 65536 16384 24576 0 65536 := ⟨by decide +kernel⟩
private def sc87 : BTree := s a (w (q (w (s a k349) (s a (y (q (s a (w (y (s a k84) k35) (y k255 k31))) a) (s a (q k83 a))))) a) (w (s a (q (y (w (s a (q (y k282 k84) a)) k267) (s a (w k319 k319))) a)) (s k17 (q (y (w k267 (s a (y (s a (q k54 a)) k284))) (s a (w k319 k319))) a))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc87 : PChk zt1 2 sc87 0 2730 0 65536 24576 32768 0 65536 := ⟨by decide +kernel⟩
private def sc88 : BTree := q (s k17 (w k55 k326)) a
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc88 : PChk zt1 2 sc88 2730 5461 0 32768 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc89 : BTree := s (q (y (s a (q k35 a)) k31) a) k350
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc89 : PChk zt1 2 sc89 2730 4095 32768 65536 16384 24576 0 65536 := ⟨by decide +kernel⟩
private def sc90 : BTree := s k31 (w (y (q (w (s a (y (s a (q k346 a)) k284)) (s a (y k281 k284))) a) (s a (q (w k319 k79) a))) (y (q (s k17 (w (y k282 k159) (y k282 k85))) a) (q (s a (w k79 k64)) a)))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc90 : PChk zt1 2 sc90 2730 4095 32768 65536 24576 32768 0 65536 := ⟨by decide +kernel⟩
private def sc91 : BTree := s (y (q (s k55 (y k289 k17)) a) k31) (y (w (y (q (s (q (q e k72) a) (y (w (s k17 (y (q (q e (w (s b k76) k149)) b) (q (q e (w k85 k76)) a))) (s k17 (y (q k285 a) k280))) (w (s k17 (y k280 k280)) (s k17 (y k245 k288))))) a) (q (s k31 (w (y (s a (w k263 k263)) (s a k202)) (y (s a (w k276 k276)) k182))) a)) (y (q (s k72 (y (w (s k17 (y (q (s a k286) a) k288)) (s k17 (y k247 k54))) (w (s k17 (y k247 k54)) (s a (y k54 k124))))) a) (s k31 (q (w (y k170 k162) (y k154 k152)) a)))) (w (y (q (s k17 (w k160 k160)) a) (s a (q (w k64 k64) a))) (s k55 (y (q (w k183 k166) a) k270))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc91 : PChk zt1 2 sc91 4095 5461 32768 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc92 : BTree := w (y (s a (w (w (s a (q (y k256 k35) a)) (s a (y k344 k55))) (y (s a (w k344 (q k160 a))) k170))) (s a (w (s a k56) k81))) (s k87 (w (y (y (w (s a (y k255 k85)) (s a (y k255 k85))) k170) (s a (w k55 k118))) (y (s k55 (y (w (s k17 (y k253 k31)) (s k17 (y k245 k31))) (w k64 k63))) (s a (w k63 k206)))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc92 : PChk zt1 2 sc92 0 5461 0 65536 32768 65536 0 65536 := ⟨by decide +kernel⟩
private def sc93 : BTree := y (y (y (y (s k9 k96) (s (w k293 k295) (w k293 k293))) (q (s (y k227 (q (w k3 k1) b)) (y (w k6 (q k1 b)) (w (q k1 b) k208))) (s (y k90 k89) (w (y k3 k4) (y k3 k294))))) (q (s (y (w k227 (s k3 k232)) k25) (w (y (s (q k7 b) (q (w k3 k1) a)) (s k16 k278)) (s (y k236 k17) (y k19 (w k16 a))))) (q (s k229 (y k16 k3)) (s (y (y k2 b) b) (y (y (w b (w b k0)) a) b))))) (s (w k31 k121) (w (q k299 a) (s k55 (y k246 a))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc93 : PChk zt1 2 sc93 5461 10923 0 32768 0 32768 0 65536 := ⟨by decide +kernel⟩
private def sc94 : BTree := y (y (w (y b k293) k128) (w (w (s k296 (w k296 k296)) (s k296 (w k296 k232))) (s (w (q k9 b) (y b (q k1 b))) (y (q k128 b) (q k94 k128))))) (q (w (y (s (w k3 k1) (w k6 k208)) (s k25 (w (s k3 k142) (s k3 (w k0 k3))))) (s (y k208 k208) (y (y k96 k127) (s k90 (w k238 b))))) (w (y (w (s k297 (w (y k6 k93) (y k6 (q k1 k3)))) (s k9 (w (y k6 k300) (y k6 (s k3 k293))))) (q (q k6 k8) (w (y (s b k8) k3) (s k132 (y k26 (q k3 (w k6 k28))))))) (y (s k25 (y (s k3 (w k96 b)) (s (w k225 k231) (w (w k293 k225) k303)))) (q (s (q k3 k229) (w (q k3 k229) k230)) (s k25 (w (w (s k9 (y k96 k12)) (s k9 (y k3 (q k3 k96)))) (y k128 (s k96 (w k95 b)))))))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc94 : PChk zt1 2 sc94 5461 10923 32768 65536 0 8192 0 65536 := ⟨by decide +kernel⟩
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc95 : PChk zt1 2 k353 5461 10923 32768 65536 8192 16384 0 65536 := ⟨by decide +kernel⟩
private def sc96 : BTree := w (w (y (q (s k55 k72) a) k31) (y (q (s k43 k46) a) k31)) (s (w k118 k326) (w (y k262 k17) k61))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc96 : PChk zt1 2 sc96 5461 10923 32768 49152 16384 32768 0 65536 := ⟨by decide +kernel⟩
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc97 : PChk zt1 2 k354 5461 10923 49152 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc98 : BTree := s k119 (w (w (y (s k55 (w (y (s k17 (y k291 k31)) k63) (y k183 k63))) (s a (y k85 e))) (s k118 (y (y (w k183 k154) (s a (q e k80))) (y k206 e)))) (s k299 (y (s k80 (y (y (w k60 a) (w k242 a)) (w (q e (w k55 k114)) a))) (y (y (w k123 a) e) e))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc98 : PChk zt1 2 sc98 5461 10923 0 65536 32768 65536 0 65536 := ⟨by decide +kernel⟩
private def sc99 : BTree := y (y (w (s (s k128 k3) k3) (s (s (s k0 b) b) b)) (w (s (s (s (q k231 b) k225) (w k293 (q k1 b))) (y k129 (w (s (q k128 b) b) k3))) (s (s (s (q (s k3 k0) b) k128) (q k128 b)) b))) (y (w (s (s (q (q k208 k1) k1) (w (q k208 k3) (s k232 k296))) (q (w (y (s k128 b) (s k1 b)) (s k0 e)) (w (s (s k3 k303) k303) (s k3 e)))) (s (s (s k295 k295) (s (q (q b k96) b) (q k9 b))) (q k131 b))) (q (w (s (s (s k7 (q k128 b)) (s k90 k90)) (s (w k208 k3) (y b k131))) (q (s (s (s k3 k1) k128) e) (s (s k6 (s k3 k109)) k131))) (w (s (s k208 (w k25 k6)) (w (s (s k146 (w (w k232 k232) k297)) (s (y (w k297 b) k4) e)) (s (q (q k3 k0) b) e))) (s (s k208 (s k3 k96)) (w (s b e) e)))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc99 : PChk zt1 2 sc99 10923 21846 0 65536 0 8192 0 65536 := ⟨by decide +kernel⟩
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc100 : PChk zt1 2 k357 10923 21846 0 65536 8192 16384 0 65536 := ⟨by decide +kernel⟩
private def sc101 : BTree := w (s (s (q k299 k55) (w (s k55 k118) (s (y k278 a) (y (y (q a a) a) a)))) (w (s (s (y k246 k17) (y k156 k17)) (s k61 e)) (s (y k118 a) e))) (q (s (s (w k121 k326) (y (s k101 k43) (s k17 a))) (y (s a e) a)) (y (s (s (w k17 k114) (s k53 (q k17 k17))) (w (s k17 e) e)) (s k31 k122)))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc101 : PChk zt1 2 sc101 10923 21846 0 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc102 : BTree := s (w (s k55 (w k55 k31)) (s k101 (y (s k17 a) a))) (s (w (y (w (s k17 k43) a) k101) k122) (w (y k137 e) e))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc102 : PChk zt1 2 sc102 10923 21846 0 65536 32768 65536 0 65536 := ⟨by decide +kernel⟩
private def sc103 : BTree := y (y (w k293 (s k139 (y b k293))) (q (y (q k6 k6) (w k6 k8)) (w b k8))) (q (y (w (w b k8) (s k1 k25)) (w k359 (s k6 (w (s b k227) (s k3 k25))))) (q (w b k302) (w b (s k1 (y k7 b)))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc103 : PChk zt2 2 sc103 0 5461 0 65536 0 8192 0 65536 := ⟨by decide +kernel⟩
private def sc104 : BTree := y (y (s b (q (w (w b k2) k234) b)) (q (w (s b (s b (q (w k3 k330) b))) (s b (w (s b (s b (q k14 b))) (s b k234)))) b)) (w (s b (q (w (s b (q (y k8 (w k9 (s b k331))) b)) (q (y (s b (w k10 k204)) (s b (w k332 (s b (y k8 k333))))) a)) b)) (s k1 (q (w (y k237 (s b (q (w (s b (y k330 k334)) (s b (y (s b (q (q e k14) b)) k148))) b))) (s k9 (y (q (w (s b (y k6 (s b k8))) (s b (y k6 (s b k91)))) b) (w (q (y (s b k147) (s b (w k204 k336))) b) (q (s k3 (y k195 (w (s b (s b (q (q e k240) b))) k338))) b))))) b)))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc104 : PChk zt2 2 sc104 0 2730 0 65536 8192 16384 0 65536 := ⟨by decide +kernel⟩
private def sc105 : BTree := s (q (y (s k3 (q (w k3 k1) b)) (s k3 (q (w k3 k1) b))) a) k361
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc105 : PChk zt2 2 sc105 2730 5461 0 65536 8192 16384 0 65536 := ⟨by decide +kernel⟩
private def sc106 : BTree := s a (q (w (y (s b (q (w (s a (q (y (s a (q k142 a)) (s a (q (w k17 k59) a))) a)) (s a (y (q (y k7 k330) b) (q (w (s b (s a k298)) (s b (s a (q (y k3 k16) a)))) b)))) a)) (s a (q (w (s a (q (y k253 k35) a)) (s a (q (y (s a k56) k54) a))) a))) (y (s a (q (w (y (s b (q (y (s b k92) (s b (w k0 k132))) a)) (s b (q (w (s b (y (w a k3) k17)) (s a (y k149 k35))) a))) (y (s b (y k235 (s b (q k141 b)))) (s b (w (s a (q (y (s b (s a k90)) (s b k35)) b)) (s a (q (y k177 k149) a)))))) a)) (s a (q (w (s a (y (s a (q (w k63 k79) a)) k254)) (s a (y (s a (q k150 a)) k265))) a)))) a)
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc106 : PChk zt2 2 sc106 0 1365 0 65536 16384 24576 0 65536 := ⟨by decide +kernel⟩
private def sc107 : BTree := s k17 k363
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc107 : PChk zt2 2 sc107 1365 2730 0 65536 16384 24576 0 65536 := ⟨by decide +kernel⟩
private def sc108 : BTree := s a (w (q (w (s a k349) (s a (y (s a (q (w (s a (q (y k84 k17) a)) (y k255 k31)) a)) k265))) a) (w (s a (q (y (w (s a (q (y k282 k31) a)) k364) k271) a)) (s a (q (y (w k364 k364) k170) a))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc108 : PChk zt2 2 sc108 0 2730 0 65536 24576 32768 0 65536 := ⟨by decide +kernel⟩
private def sc109 : BTree := q (s k17 k87) a
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc109 : PChk zt2 2 sc109 2730 5461 0 32768 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc110 : BTree := y (s (q (w (y k108 a) k63) a) k366) (s k55 (w (q (y (w (s a (y (s a (s a (q (q e k278) a))) k85)) (s a (y k284 k124))) k170) a) (y (q (s k17 (w (s a (y k283 k17)) (s a (y k124 k17)))) a) k271)))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc110 : PChk zt2 2 sc110 2730 4095 32768 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc111 : BTree := s (q (y (s k17 k161) k31) a) (y (w (y (q (s k258 (y (w (s k17 (y (q k241 b) k280)) (s k17 (y (q (s a (q e k178)) a) (s a (q (q e (q e k178)) a))))) (w (s k17 (w k263 k263)) (s a (y k283 k283))))) a) (q (s k55 (w (y k170 (s a k247)) (y k182 k152))) a)) (y (q (s k46 (y (w (s k17 (y (s a (q k36 a)) k283)) (s k17 (y (s a k36) k31))) (w (s a (y k124 k31)) k154))) a) (q (s k55 (w (y k162 k159) k160)) a))) (w (y (q (s k17 k167) a) (s a (q (s a k161) a))) (s k55 (y (q (w (s a k156) (s a (q e k318))) a) (q k285 a)))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc111 : PChk zt2 2 sc111 4095 5461 32768 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc112 : BTree := w (y (s a (w (w (s a (q (y k256 k17) a)) (s a (q (y (s a (y k253 k17)) k35) a))) (y (s a (w k265 k265)) (s a k83)))) (s a (w (s a k52) (s a k56)))) (s k55 (w (y (y (s a (w k265 (s a (q (y k124 k17) a)))) (s a k81)) k162) (y (s k43 (w (y (s a (y k85 k17)) k63) (y k166 k124))) (s a (s a (w k43 (y a e)))))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc112 : PChk zt2 2 sc112 0 5461 0 65536 32768 65536 0 65536 := ⟨by decide +kernel⟩
private def sc113 : BTree := y (y (y (s (y k9 (q (q k1 b) k3)) (y k96 (w k231 k293))) (q (s (y k6 (q k2 b)) (w (q k208 b) (s k0 k9))) (s (y k3 k4) (w (y k3 k93) (y k3 k93))))) (q (s (y (w k6 k227) (w k1 k6)) (w (y (s k0 k329) (s k3 k17)) (s (y k227 k3) (y k90 k17)))) (q (s k16 k35) (s k16 k229)))) (s (q k60 a) (w (q (w k326 k326) a) (s k55 k55)))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc113 : PChk zt2 2 sc113 5461 10923 0 32768 0 32768 0 65536 := ⟨by decide +kernel⟩
private def sc114 : BTree := y (y (y (w k139 k1) (w (q k107 k10) (s k300 (y k231 k231)))) (q (w (s (y k7 (w k1 k1)) (w (y k6 (s k3 k90)) (y k6 k134))) (s (y k6 k208) (y k127 (s k3 k95)))) (w (y (w (q (y k1 b) k6) (s k3 (w k297 k232))) (q k8 (w (y k4 b) (s k3 (y k4 b))))) (y (s (w k3 k1) (y (w k6 b) (q k4 k96))) (q (s k3 k294) (s k90 (q k229 (w k19 k1)))))))) k368
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc114 : PChk zt2 2 sc114 5461 10923 32768 65536 0 16384 0 65536 := ⟨by decide +kernel⟩
private def sc115 : BTree := s (w (w (y (q (s k17 k46) a) k31) (s (y k43 a) (q k61 a))) (s k80 (w k61 k118))) (w (w (y (w (y (s k289 (q (y (w (s a (y k30 k31)) (s a k164)) (w k157 k64)) a)) (s k31 (q (w (y k159 k85) k126) a))) (s k273 (y (q (y k165 (w k85 k85)) a) (q (q e (w (s a k61) k79)) a)))) (w (s k55 (y (q (w k64 k63) a) k245)) (s k55 (y (w k64 k63) k291)))) (y (s (q (y k320 k101) a) (w (y (q (q e (y (s k17 k168) k54)) a) (w (q k117 a) k263)) (y (y (q k124 a) (q k124 a)) (w k276 k276)))) (s k244 (w (y k119 k85) (y k45 k31))))) (y (s (w (y k246 k101) k72) (y (y (w (w k283 k31) k17) (s k101 (w (w k278 k17) a))) (s k113 (w (w k161 k46) a)))) (s (w k53 k55) (y (w (w k54 k76) k17) k186))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc115 : PChk zt2 2 sc115 5461 10923 32768 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc116 : BTree := s k119 (w (w (y (s k55 (w (y k166 k31) k219)) k187) (s k118 (y (w k219 (s k17 (y k63 k17))) k206))) (s (w k326 k326) (y (s k161 (y (y k112 k113) k113)) (y (w k123 a) e))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc116 : PChk zt2 2 sc116 5461 10923 0 65536 32768 65536 0 65536 := ⟨by decide +kernel⟩
private def sc117 : BTree := y (y k372 (w (s (s (w k121 (y (q k114 a) a)) (w (s k55 k55) (s k121 (y k278 a)))) (w (s (s (y k101 a) k61) (s (y k43 a) e)) (s k118 e))) (s (s (w (y (q k114 a) a) (y (q k114 a) a)) (y (s k320 k115) (s k17 a))) (s (y (w k17 e) a) e)))) (s (w (s k17 (w k55 k31)) k136) (s (w (y k112 k17) k122) (w (y k210 e) e)))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc117 : PChk zt2 2 sc117 10923 21846 0 65536 0 65536 0 65536 := ⟨by decide +kernel⟩
private def sc118 : BTree := y (y (w k225 (s k95 (y b k231))) (q (s k9 (w k3 k6)) (w b k8))) (q (y (w (w b k8) (s k1 k25)) (w k359 (s k6 (w k28 (s k3 (w k1 k6)))))) (w b (q k6 k302)))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc118 : PChk zt3 2 sc118 0 5461 0 65536 0 8192 0 65536 := ⟨by decide +kernel⟩
private def sc119 : BTree := y (y (s b (q (w (w b k2) (s b (q (w k7 k8) b))) b)) (s b (q (w k359 (w (s b (s b (q (q k142 b) b))) (s b (q k147 b)))) b))) (y (w (s b (q (q (w (s b (w b k0)) (s b (w k9 k204))) b) b)) (s b (q (w (s b (q (w k204 (s b k23)) b)) (s b (q (w (s b k29) (s b k29)) b))) b))) (w (s b (q (w (s b (q (s b (q (w k9 k140) b)) b)) (s b (q (w (s b (q k144 b)) (s b (q (y k6 (s b k8)) b))) b))) b)) (s b (q (w (s b (q (w (s b (y k28 k333)) (s b (y (s b (s b (q k238 b))) k340))) b)) (s b (w (s b (q (y (s b k92) (s b (w k9 k132))) b)) (q (y (s b k143) (s b k195)) b)))) b))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc119 : PChk zt3 2 sc119 0 2730 0 65536 8192 16384 0 65536 := ⟨by decide +kernel⟩
private def sc120 : BTree := s (q (y (s b (q k2 b)) (s b k227)) b) (w (y (q (s (q k144 b) (w (y k10 (q (s k3 k11) b)) (y k10 (s k3 (q k26 b))))) b) (s (q (q k107 b) b) (q (w (y (s k3 (q k196 b)) (w (s k3 (q (y k143 k195) b)) (s k3 (q (y k143 k195) b)))) (y (s k9 (w (q k29 b) (q (q e k29) b))) (s k6 (w (y (s b (q (s b (q e k329)) b)) (s b (q (q e k25) b))) (y (s b k341) (s b (q (q e (w k6 k9)) b))))))) b))) (s (q (y (q k134 b) (s k3 k298)) b) (y (q (y k26 (w (s k3 k26) (s k3 k194))) b) (w (q (y (s k9 k196) (s k6 (w (y k360 (s b k341)) (y k360 (s b (q (s b (q e k238)) b)))))) b) (q (s (y k9 k6) (y (w k29 (y k6 k130)) (w (y k28 k360) (s k3 (y k6 k130))))) b)))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc120 : PChk zt3 2 sc120 2730 5461 0 65536 8192 16384 0 65536 := ⟨by decide +kernel⟩
private def sc121 : BTree := s a (q (w (y (s b (q (w (s a (q (y k19 (s a (q (w k18 k59) a))) a)) (s a (y (q (y k7 k330) b) (q (w (s b (s a k298)) (s b (s a k298))) b)))) b)) (s a (q (w (s a (q (y k253 k35) a)) (s a (q (y (s a (w k43 (y k16 a))) k255) a))) a))) (y (s a (q (w (y (s b (q (y k91 (s b k92)) b)) (s b (q (w (s b (y k0 k17)) (s b k199)) a))) (y (s b (y k333 k235)) (s b (w (s a (q (y k133 (s b (w a k3))) b)) (s a (q (y k140 k149) a)))))) a)) (s a (q (w (s a (y (s a (q (w (s a (y k16 a)) k63) a)) k253)) (s a (y (s a (q k150 a)) k254))) a)))) a)
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc121 : PChk zt3 2 sc121 0 1365 0 65536 16384 24576 0 65536 := ⟨by decide +kernel⟩
private def sc122 : BTree := s k17 k374
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc122 : PChk zt3 2 sc122 1365 2730 0 65536 16384 24576 0 65536 := ⟨by decide +kernel⟩
private def sc123 : BTree := s a (w (q (w (s a (q (w (s a (y (q k79 a) k17)) (s a (y k251 k17))) a)) (s a (y (s a (q (w k251 k166) a)) k265))) a) (w (s a (q (y (s a (q k167 a)) k265) a)) (s a (q (y (w (s a (s a k273)) (s a (s a k273))) k81) a))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc123 : PChk zt3 2 sc123 0 2730 0 65536 24576 32768 0 65536 := ⟨by decide +kernel⟩
private def sc124 : BTree := q (s a k87) a
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc124 : PChk zt3 2 sc124 2730 5461 0 32768 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc125 : BTree := s (q (y (w (y k108 a) (y k108 a)) k17) a) (y k376 (w (q (y (w k260 k260) (s a k169)) a) (q (y (s k17 (w k166 k79)) k152) a)))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc125 : PChk zt3 2 sc125 2730 4095 32768 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc126 : BTree := s (q (y (s k17 k44) k35) a) (y (w (y (q (s (q k198 a) (w (y (s k17 (y (q (q e k25) b) (q (s a k238) b))) (s k17 (w (s a (q k59 a)) k276))) (y (s k17 (y (q (s b (q e k238)) a) (q (s b (q e k238)) a))) (s k17 (w k276 k63))))) a) (q (s k101 (w (y (s a (w k76 k275)) k247) (y k81 k85))) a)) (y (q (s (y k36 k17) (w (y (s k17 (y k25 (s a k90))) (s a (w k198 k76))) (y (s k109 (y k91 k37)) (s a (w k76 k55))))) a) (q (s k17 (w k160 (y k159 k31))) a))) (w (s k55 (q (y (w k79 k63) k54) a)) (s k55 (y k270 k247))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc126 : PChk zt3 2 sc126 4095 5461 32768 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc127 : BTree := w (y (s a (w (w (s a (q (y k254 k17) a)) (s a (q (y k256 k17) a))) (y (s a (w k265 k265)) k255))) (s a k83)) (s k55 (w (y (y (s a (w k265 k319)) k152) k64) (y (s k17 (w k219 k219)) k64)))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc127 : PChk zt3 2 sc127 0 5461 0 65536 32768 65536 0 65536 := ⟨by decide +kernel⟩
private def sc128 : BTree := y (y (y (s (y k128 k227) (y k3 (q k7 b))) (q (s (y k6 k2) (w (q k208 b) k208)) (s k229 k14))) (s (y (q (w k229 k6) b) (q (w k3 k6) b)) (w (q (y (s k3 k7) (s k3 k16)) a) (q (s k19 (y k90 k3)) k108)))) (s (q (w k114 k31) a) (w (q (w k55 k31) a) (q k136 a)))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc128 : PChk zt3 2 sc128 5461 10923 0 32768 0 32768 0 65536 := ⟨by decide +kernel⟩
private def sc129 : BTree := y (y (y (w k139 k1) (q (w k208 (s k3 k0)) k25)) (q (w (s k146 (w (y k3 k134) k23)) (s (s k9 k9) (y k128 k134))) (w (q k107 (y k91 k229)) (q (y (s k3 k229) (s b k1)) (y k10 k194))))) k378
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc129 : PChk zt3 2 sc129 5461 10923 32768 65536 0 16384 0 65536 := ⟨by decide +kernel⟩
private def sc130 : BTree := s (w (w (q (y k136 k114) a) (s k55 k118)) (s (q (y k101 a) a) k223)) (w (w (y (w (s k273 (y (q (w (y (s a (y k6 k135)) (s a (s a (q e k262)))) (y (s a (y k6 (w k109 a))) k159)) a) (q (w k126 k272) a))) (s k273 (y (q (y (w (s a k198) k85) (q e (w k85 k63))) a) (q (q e (w k263 k63)) a)))) (w (s k43 (y k274 k85)) (s k17 (y k280 k31)))) (y (s (q (y k179 k101) a) (w (y (q (q e (y (w (s b k59) k31) k54)) a) (w k263 k276)) (y (y (q k85 a) (q k124 a)) k119))) (s k262 (w (y k291 k31) k126)))) (y (s (w (y k246 k17) k72) (y (w (w (y k283 k283) (s k17 k275)) (q k114 a)) (w (w (s k17 k44) k63) k114))) (s k184 (y (w k60 a) (w k184 a)))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc130 : PChk zt3 2 sc130 5461 10923 32768 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc131 : BTree := s k60 (w (w (y (s k17 (w k219 k219)) k187) (s k55 (y (w (s k17 k61) (s k17 k118)) k206))) (s k80 (y (s k53 (q e (y (w (w k55 k114) a) k101))) k210)))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc131 : PChk zt3 2 sc131 5461 10923 0 65536 32768 65536 0 65536 := ⟨by decide +kernel⟩
private def sc132 : BTree := y (y k380 (s (w (s (w k31 k121) (w (s k55 k55) (s k55 k55))) (s (w k121 k326) (s (y k101 a) (y k101 a)))) (w (w (s (s k55 k118) (s (y k43 a) e)) (s (y k101 a) e)) (y k210 a)))) (s (w (s k17 k53) k312) (s k189 (w (y k210 e) e)))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc132 : PChk zt3 2 sc132 10923 21846 0 65536 0 65536 0 65536 := ⟨by decide +kernel⟩
private def sc133 : BTree := q (y (y (y k6 (w k9 k6)) (w k235 (s k6 (w k134 (s k3 (y b k7)))))) (y (w (y (s b (w k7 k330)) (s b (w k330 (s b (q (w k6 k8) b))))) (s k6 (w (s k9 (w (q (y k6 k10) b) k29)) (s k6 (w (y k6 k10) k29))))) (w (y (s b (w (s b (q (w k3 k330) b)) (w (s b k333) (s b k334)))) (s b (w (s b (q (w k330 k334) b)) (w (s b (s b (q k26 b))) (s b (q k148 b)))))) (s k6 (w (s k6 (w (y k334 (w (s b (s b (q k9 b))) (s b (s b (q k9 b))))) (y k340 (s k3 k26)))) (s k6 (w (y k147 (s k3 k194)) (y k28 (s b k25))))))))) (y (y (w b k132) k6) (s a (w k3 (s b k35))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc133 : PChk zt4 2 sc133 0 5461 0 65536 0 16384 0 65536 := ⟨by decide +kernel⟩
private def sc134 : BTree := w k381 (s k63 (w (s (q (y k198 k17) a) (y (q (w (y (w (s k17 (q (y k140 k149) a)) (s k17 (q (q e (y (s b k214) (s b k101))) a))) (w (s a k263) (s a k263))) (y (s k101 (w (y (s b (q k135 b)) (s b (q k17 b))) (y (s b k232) k30))) k170)) a) (q (w (y k282 k31) (s a (y k124 k17))) a))) (s k273 (y (w (q (y (s k17 (w (y (s b (q k109 b)) k30) k199)) k182) a) (q (y (s k17 (w (s a (y k109 a)) k198)) k152) a)) (w (s a k273) (s a k273))))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc134 : PChk zt4 2 sc134 0 5461 0 65536 16384 32768 0 65536 := ⟨by decide +kernel⟩
private def sc135 : BTree := w (s a (w (y (s a (q (w k55 k118) a)) k17) (y (s a k223) k17))) (s k17 (w (y (s a (w k118 k121)) k31) (y (s a k299) k31)))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc135 : PChk zt4 2 sc135 0 5461 0 65536 32768 65536 0 65536 := ⟨by decide +kernel⟩
private def sc136 : BTree := s (y (y (y (y (s (y k3 k231) (y k3 k231)) (s (q k227 b) (q (w k1 k1) b))) (s (q (y k227 k7) b) (w (q k107 b) (q (s k0 k19) b)))) (s k87 (w k87 k326))) k31) (y k383 (w (w (s k43 (y k299 k17)) (s k43 (y k181 k17))) (s k55 (y (s k17 (w k55 a)) (s a e)))))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc136 : PChk zt4 2 sc136 5461 10923 0 65536 0 65536 0 65536 := ⟨by decide +kernel⟩
private def sc137 : BTree := y (y (y (y (y (s (s (s (s k0 b) b) k3) b) (w (s (s (q k1 b) k231) k93) k371)) (q (s (s (w k208 k208) (w k208 k128)) (w (s k9 b) b)) (w (s (s k1 k229) (y k93 k128)) (y (s k128 b) (s k208 b))))) (w (s (s (y (q k208 b) (q (w k1 k1) b)) (s (q (w k0 k17) a) (w k232 (q k109 a)))) (s (q (y k129 (w k114 b)) (w k43 a)) (w (s k59 e) e))) (s (s (s (q k229 a) (q k208 a)) (q (s k109 a) k278)) (w k229 e)))) (s (s (w (y k289 a) k121) (w (w k326 k326) (s k17 k17))) (w (s (w k136 k43) k190) k210))) (s k60 (s (w k55 a) (w (y k122 e) e)))
set_option maxRecDepth 2000 in set_option maxHeartbeats 4000000 in private def cc137 : PChk zt4 2 sc137 10923 21846 0 65536 0 65536 0 65536 := ⟨by decide +kernel⟩
private lemma cert_zall_0 : checkTree ztAll 0 (w (w (y (y (y sc0 (w sc1 sc2)) (w sc3 sc4)) sc5) (y (y (y sc6 (s sc7 (q sc8 (w k106 sc10)))) (s sc11 (w sc12 sc13))) sc14)) sc15) = true :=
  chkSub_to_checkTree (cw (cw (cy (cy (cy cc0.down (cw cc1.down cc2.down)) (cw cc3.down cc4.down)) cc5.down) (cy (cy (cy cc6.down (cs cc7.down (cq cc8.down (cw cc9.down cc10.down)))) (cs cc11.down (cw cc12.down cc13.down))) cc14.down)) cc15.down)
private lemma cert_z1_1 : checkTree zt1 1 (w (w (y (y sc16 (w sc17 sc18)) sc19) (y sc20 sc21)) sc22) = true :=
  chkSub_to_checkTree (cw (cw (cy (cy cc16.down (cw cc17.down cc18.down)) cc19.down) (cy cc20.down cc21.down)) cc22.down)
private lemma cert_z2_1 : checkTree zt2 1 (w (w (y (y sc23 (w sc24 sc25)) sc26) (y sc27 sc28)) sc29) = true :=
  chkSub_to_checkTree (cw (cw (cy (cy cc23.down (cw cc24.down cc25.down)) cc26.down) (cy cc27.down cc28.down)) cc29.down)
private lemma cert_z3_1 : checkTree zt3 1 (w (y (y (y sc30 (w k213 sc32)) (w (w (s a (w sc34 sc35)) sc36) sc37)) sc38) sc39) = true :=
  chkSub_to_checkTree (cw (cy (cy (cy cc30.down (cw cc31.down cc32.down)) (cw (cw (cs cc33.down (cw cc34.down cc35.down)) cc36.down) cc37.down)) cc38.down) cc39.down)
private lemma cert_z4_1 : checkTree zt4 1 (w (y (y sc40 (w k222 sc42)) sc43) sc44) = true :=
  chkSub_to_checkTree (cw (cy (cy cc40.down (cw cc41.down cc42.down)) cc43.down) cc44.down)
private lemma cert_z0_2 : checkTree zt0 2 (w (w (y (y (y sc45 (w sc46 (s sc47 k248))) (w (y sc49 sc50) (s sc51 (w sc52 sc53)))) sc54) (y (s sc55 (y (y (y sc56 (q sc57 (w k306 (y sc59 sc60)))) (q k311 (q sc62 (w sc63 (y (s sc64 (y (w (w sc65 (s sc66 (y k313 sc68))) k315) sc70)) k31))))) (s sc72 (w k321 sc74)))) sc75)) (w (y (y (y k324 sc77) sc78) sc79) sc80)) = true :=
  chkSub_to_checkTree (cw (cw (cy (cy (cy cc45.down (cw cc46.down (cs cc47.down cc48.down))) (cw (cy cc49.down cc50.down) (cs cc51.down (cw cc52.down cc53.down)))) cc54.down) (cy (cs cc55.down (cy (cy (cy cc56.down (cq cc57.down (cw cc58.down (cy cc59.down cc60.down)))) (cq cc61.down (cq cc62.down (cw cc63.down (cy (cs cc64.down (cy (cw (cw cc65.down (cs cc66.down (cy cc67.down cc68.down))) cc69.down) cc70.down)) cc71.down))))) (cs cc72.down (cw cc73.down cc74.down)))) cc75.down)) (cw (cy (cy (cy cc76.down cc77.down) cc78.down) cc79.down) cc80.down))
private lemma cert_z1_2 : checkTree zt1 2 (w (w (y (y (y sc81 (w sc82 (s sc83 k342))) (w (y (w sc85 sc86) sc87) (s sc88 (w (y sc89 sc90) sc91)))) sc92) (y (s sc93 (y (y sc94 k353) (s sc96 k354))) sc98)) (y (y (y sc99 k357) sc101) sc102)) = true :=
  chkSub_to_checkTree (cw (cw (cy (cy (cy cc81.down (cw cc82.down (cs cc83.down cc84.down))) (cw (cy (cw cc85.down cc86.down) cc87.down) (cs cc88.down (cw (cy cc89.down cc90.down) cc91.down)))) cc92.down) (cy (cs cc93.down (cy (cy cc94.down cc95.down) (cs cc96.down cc97.down))) cc98.down)) (cy (cy (cy cc99.down cc100.down) cc101.down) cc102.down))
private lemma cert_z2_2 : checkTree zt2 2 (w (w (y (y (y sc103 (w sc104 sc105)) (w (y (w sc106 sc107) sc108) (s sc109 (w sc110 sc111)))) sc112) (y (s sc113 (y sc114 sc115)) sc116)) sc117) = true :=
  chkSub_to_checkTree (cw (cw (cy (cy (cy cc103.down (cw cc104.down cc105.down)) (cw (cy (cw cc106.down cc107.down) cc108.down) (cs cc109.down (cw cc110.down cc111.down)))) cc112.down) (cy (cs cc113.down (cy cc114.down cc115.down)) cc116.down)) cc117.down)
private lemma cert_z3_2 : checkTree zt3 2 (w (w (y (y (y sc118 (w sc119 sc120)) (w (y (w sc121 sc122) sc123) (s sc124 (w sc125 sc126)))) sc127) (y (s sc128 (y sc129 sc130)) sc131)) sc132) = true :=
  chkSub_to_checkTree (cw (cw (cy (cy (cy cc118.down (cw cc119.down cc120.down)) (cw (cy (cw cc121.down cc122.down) cc123.down) (cs cc124.down (cw cc125.down cc126.down)))) cc127.down) (cy (cs cc128.down (cy cc129.down cc130.down)) cc131.down)) cc132.down)
private lemma cert_z4_2 : checkTree zt4 2 (w (w (y (y sc133 sc134) sc135) sc136) sc137) = true :=
  chkSub_to_checkTree (cw (cw (cy (cy cc133.down cc134.down) cc135.down) cc136.down) cc137.down)
end
private lemma H3Alg_proof : H3Alg := by
  unfold H3Alg
  intro d m r1 r0 e hd hm hmd hr1 hr0 he hr1e
  dsimp only
  intro hH3
  let c : H3Ctx := ⟨d, m, r1, r0, e, hd, hm, hmd, hr1, hr0, he, hr1e, hH3⟩
  change c.Goal
  rcases le_or_gt c.t (toR TCUT) with ht0 | ht0
  · exact checkTree_sound ztAll_valid c.hz_ge1 (fun _ h => by cases h) ht0 cert_zall_0
  · rcases le_or_gt c.z (7 / 6) with hz0 | hz0
    · exact checkTree_sound zt0_valid c.hz_ge1 (fun zR h => by injection h with h'; rw [← h']; exact hz0)
        (le_of_lt ht0) cert_z0_2
    · rcases le_or_gt c.z (4 / 3) with hz1 | hz1
      · rcases le_or_gt c.t (toR 125526) with ht1 | ht1
        · exact checkTree_sound zt1_valid (le_of_lt hz0) (fun zR h => by injection h with h'; rw [← h']; exact hz1)
            (show TCUT < 125526 ∧ toR TCUT ≤ c.t ∧ c.t ≤ toR 125526 from ⟨by decide, le_of_lt ht0, ht1⟩) cert_z1_1
        · exact checkTree_sound zt1_valid (le_of_lt hz0) (fun zR h => by injection h with h'; rw [← h']; exact hz1)
            (le_of_lt ht1) cert_z1_2
      · rcases le_or_gt c.z (3 / 2) with hz2 | hz2
        · rcases le_or_gt c.t (toR 130220) with ht2 | ht2
          · exact checkTree_sound zt2_valid (le_of_lt hz1) (fun zR h => by injection h with h'; rw [← h']; exact hz2)
              (show TCUT < 130220 ∧ toR TCUT ≤ c.t ∧ c.t ≤ toR 130220 from ⟨by decide, le_of_lt ht0, ht2⟩) cert_z2_1
          · exact checkTree_sound zt2_valid (le_of_lt hz1) (fun zR h => by injection h with h'; rw [← h']; exact hz2)
              (le_of_lt ht2) cert_z2_2
        · rcases le_or_gt c.z 2 with hz3 | hz3
          · rcases le_or_gt c.t (toR 134348) with ht3 | ht3
            · exact checkTree_sound zt3_valid (le_of_lt hz2) (fun zR h => by injection h with h'; rw [← h']; exact hz3)
                (show TCUT < 134348 ∧ toR TCUT ≤ c.t ∧ c.t ≤ toR 134348 from ⟨by decide, le_of_lt ht0, ht3⟩) cert_z3_1
            · exact checkTree_sound zt3_valid (le_of_lt hz2) (fun zR h => by injection h with h'; rw [← h']; exact hz3)
                (le_of_lt ht3) cert_z3_2
          · rcases le_or_gt c.t (toR 144179) with ht4 | ht4
            · exact checkTree_sound zt4_valid (le_of_lt hz3) (fun _ h => by cases h)
                (show TCUT < 144179 ∧ toR TCUT ≤ c.t ∧ c.t ≤ toR 144179 from ⟨by decide, le_of_lt ht0, ht4⟩) cert_z4_1
            · exact checkTree_sound zt4_valid (le_of_lt hz3) (fun _ h => by cases h)
                (le_of_lt ht4) cert_z4_2
private lemma srH_nonneg_r1 (d k a1 a0 ae : ℕ) (hd : 8 ≤ d) (hk : k + 2 ≤ d) :
    0 ≤ (let v := ((a1 : ℝ) - (d - k : ℕ)) / ((d - 2 : ℕ) * (d - k : ℕ))
      let A := 5 * (a0 : ℝ) / (5 + v)
      let f := 16 * v / (16 * v + 1)
      if a1 ≤ d - k then min (a0 : ℝ) ae else
        (1 - f) * min A ae + f * (if A + ae = 0 then 0 else A * ae * (A ^ 2 + 3 * A * ae + (ae : ℝ) ^ 2) / (A + ae) ^ 3)) := by
  dsimp only
  by_cases hle : a1 ≤ d - k
  · rw [if_pos hle]; exact le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · rw [if_neg hle]
    set v : ℝ := ((a1 : ℝ) - (d - k : ℕ)) / ((d - 2 : ℕ) * (d - k : ℕ))
    set A : ℝ := 5 * (a0 : ℝ) / (5 + v)
    set f : ℝ := 16 * v / (16 * v + 1)
    have hdk : (0 : ℝ) < (d - k : ℕ) := Nat.cast_pos.mpr (by omega)
    have hd2 : (0 : ℝ) < (d - 2 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hv : 0 ≤ v := by
      dsimp only [v]
      apply div_nonneg
      · have : d - k < a1 := by omega
        have : ((d - k : ℕ) : ℝ) < (a1 : ℝ) := Nat.cast_lt.mpr this
        linarith
      · positivity
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    have hf0 : 0 ≤ f := by dsimp only [f]; positivity
    have hf1 : f ≤ 1 := by dsimp only [f]; rw [div_le_one (by positivity)]; linarith
    have hmin : 0 ≤ min A (ae : ℝ) := le_min hA (Nat.cast_nonneg _)
    have hR : 0 ≤ (if A + (ae : ℝ) = 0 then 0 else A * (ae : ℝ) * (A ^ 2 + 3 * A * (ae : ℝ) + (ae : ℝ) ^ 2) / (A + (ae : ℝ)) ^ 3) := by
      split_ifs
      · exact le_rfl
      · positivity
    nlinarith
private lemma H3R1_of_H3 (h3 : OMA.R_mo_264127_R1_H2_R1.H3) :
    OMA.R_mo_264127_R1_H2_R1_H3_R1.H1 ∧ OMA.R_mo_264127_R1_H2_R1_H3_R1.H2 := by
  classical
  have key : ∀ (d m r s e : ℕ) (hd : 8 ≤ d) (hm : 1 ≤ m) (hdim : m + 3 ≤ d) (hr : d - m < r)
      (hs : 1 ≤ s) (he : 1 ≤ e) (hcap : r + e ≤ (d - 1) * (d - m)),
      let b := d - m
      let H := fun (k i j l : ℕ) =>
        let v := ((i : ℝ) - (d - k : ℕ)) / ((d - 2 : ℕ) * (d - k : ℕ))
        let A := 5 * j / (5 + v)
        let f := 16 * v / (16 * v + 1)
        if i ≤ d - k then min (j : ℝ) l else
          (1 - f) * min A l + f * (if A + l = 0 then 0 else A * l * (A ^ 2 + 3 * A * l + (l : ℝ) ^ 2) / (A + l) ^ 3)
      let th := fun (k i j l : ℕ) => if k ≤ d - 2 then (((i : ℝ) + H k i j l) / (d - k : ℕ) - k) / (d - 1 - k : ℕ) else 0
      let x := fun (k : ℕ) (u : ℝ) => k + u * ((d : ℝ) - 1 - k)
      let v := th m r s e
      (5 + ((r : ℝ) - b) / ((d - 2 : ℕ) * b)) * e ≤ 5 * s →
      let D := ((Finset.range d ×ˢ Finset.range b) ×ˢ Finset.range d).filter fun ((i, j), l) =>
        i + j + l ≤ d - 1 ∧ r - i + j + (e - l) ≤ (d - 1) * (b - 1)
      let best : Finset ℝ → Finset ℝ := fun (S : Finset ℝ) => if h : S.Nonempty then {S.max' h} else ∅
      let table := Nat.rec (motive := fun _ => ℕ → ℕ → Finset ℝ)
        (fun R E => if R = 0 ∧ E = 0 then {0} else ∅)
        (fun _ prev R E => best ((D.filter fun ((i, _), l) => i ≤ R ∧ l ≤ E).biUnion fun ((i, j), l) =>
          (prev (R - i) (E - l)).image fun u => i * (th (m + 1) (r - i + j) (s + l) (e - l) - v) + u)) b r e
      ∀ c : ℕ, c ≤ b → c ≤ d - 1 → c ≤ e →
      let W := th m (r + c) (s + d - 2 - c) (e - c)
      let h := H m r s e
      let p := b * x m v
      let q := b * x m W
      let z := x (m + 1) v
      let C := ((d - (m + 1) : ℕ) : ℝ) * (d - 1 - (m + 1) : ℕ)
      let J := Finset.Ico (m + 1) (d - 1)
      let B := ∑ j ∈ J, (d - 1 - j : ℕ) / (x j v * (x j v - 1))
      let P := ∏ j ∈ J, x j (max v W) * (x j v - 1) / (x j v * (x j (max v W) - 1))
      let Q := h * b - (s - h) * max 0 (q - p) / (x m v - 1) - s * max p q * (1 - P)
      let M := max 0 (max p q - (d - (m + 1) : ℕ) * z - 1) * B + C / z
      let K := ((d - m - 3 : ℕ) : ℝ) * (d - 1 : ℕ) * x (m + 2) v / ((d - 2 : ℕ) * (z + (d - 1 : ℕ))) * (C / z)
      let S := insert 0 table
      S.max' (Finset.insert_nonempty _ _) * (M + (1 - 1 / z) * K) ≤ Q ∧
      S.max' (Finset.insert_nonempty _ _) * (M + K) ≤ h + Q := by
    intro d m r s e hd hm hdim hr hs he hcap b H th x v hbudget D best table c hc1 hc2 hc3 W h p q z C J B P Q M K S
    obtain ⟨α, hα0, hsum, hbound⟩ := h3 d m r s e hd hm hdim hr hs he hcap hbudget
    have htab_le : ∀ u ∈ table, u ≤ α := by
      let tab : ℕ → ℕ → ℕ → Finset ℝ := Nat.rec (motive := fun _ => ℕ → ℕ → Finset ℝ)
        (fun R E => if R = 0 ∧ E = 0 then {0} else ∅)
        (fun _ prev R E => best ((D.filter fun ((i, _), l) => i ≤ R ∧ l ≤ E).biUnion fun ((i, j), l) =>
          (prev (R - i) (E - l)).image fun u => i * (th (m + 1) (r - i + j) (s + l) (e - l) - v) + u))
      let score (pt : (ℕ × ℕ) × ℕ) : ℝ := (pt.1.1 : ℝ) * (th (m + 1) (r - pt.1.1 + pt.1.2) (s + pt.2) (e - pt.2) - v)
      have hiff := OMA.R_mo_264127_R1_H2_R1_H3_R1.optimal_iff D (fun pt => pt.1.1) (fun pt => pt.2) score best tab
        OMA.R_mo_264127_R1_H2_R1_H3_R1.largest_le (fun _ _ => rfl) (fun _ _ _ => rfl) b r e α
      apply hiff.mpr
      intro fp hfp hA hW
      have hvec : ∀ k : Fin (d - m),
          (fp k).1.1 + (fp k).1.2 + (fp k).2 ≤ d - 1 ∧
          (fp k).1.2 ≤ d - m - 1 ∧
          r - (fp k).1.1 + (fp k).1.2 + (e - (fp k).2) ≤ (d - 1) * (d - m - 1) := by
        intro k
        have hk := hfp k
        simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_range, b] at hk
        exact ⟨hk.2.1, by omega, hk.2.2⟩
      have hs1 := hsum (fun k => (fp k).1.1) (fun k => (fp k).1.2) (fun k => (fp k).2) hA hW hvec
      have hflip : (∑ k, score (fp k)) = -(∑ k, ((fp k).1.1 : ℝ) * (v - th (m + 1) (r - (fp k).1.1 + (fp k).1.2) (s + (fp k).2) (e - (fp k).2))) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro k _
        dsimp only [score]
        ring
      have hsame : (∑ k, ((fp k).1.1 : ℝ) * (v - th (m + 1) (r - (fp k).1.1 + (fp k).1.2) (s + (fp k).2) (e - (fp k).2))) =
          ∑ k, ((fp k).1.1 : ℝ) * ((if m ≤ d - 2 then (((r : ℝ) + H m r s e) / ↑(d - m) - m) / ↑(d - 1 - m) else 0) -
            (if m + 1 ≤ d - 2 then (((↑(r - (fp k).1.1 + (fp k).1.2) : ℝ) + H (m + 1) (r - (fp k).1.1 + (fp k).1.2) (s + (fp k).2) (e - (fp k).2)) / ↑(d - (m + 1)) - ↑(m + 1)) / ↑(d - 1 - (m + 1)) else 0)) := rfl
      linarith
    have hS_le : S.max' (Finset.insert_nonempty _ _) ≤ α := by
      apply Finset.max'_le
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hα0
      · exact htab_le u hu'
    have hh_nn : 0 ≤ h := srH_nonneg_r1 d m r s e hd (by omega)
    have hxm_gt1 : 1 < x m v := by
      have hsub1 : (d : ℝ) - 1 - (m : ℝ) = ((d - 1 - m : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      have hne1 : ((d - 1 - m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hb_pos : (0 : ℝ) < (d - m : ℕ) := Nat.cast_pos.mpr (by omega)
      have hx_eq : x m v = ((r : ℝ) + h) / (d - m : ℕ) := by
        dsimp only [x, v, th, h]
        rw [if_pos (by omega : m ≤ d - 2), hsub1, div_mul_cancel₀ _ hne1]
        ring
      rw [hx_eq, one_lt_div hb_pos]
      have hdm_lt : ((d - m : ℕ) : ℝ) < (r : ℝ) := Nat.cast_lt.mpr hr
      linarith
    have hxj_gt1 : ∀ j : ℕ, m ≤ j → j ≤ d - 1 → 1 < x j v := by
      intro j hmj hjd
      have hsubm : (d : ℝ) - 1 - (m : ℝ) = ((d - 1 - m : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      have hposm : (0 : ℝ) < (d : ℝ) - 1 - (m : ℝ) := by rw [hsubm]; exact Nat.cast_pos.mpr (by omega)
      have hlin : ((d : ℝ) - 1 - (m : ℝ)) * x j v =
          ((d : ℝ) - 1 - (j : ℝ)) * x m v + ((j : ℝ) - (m : ℝ)) * ((d : ℝ) - 1) := by
        dsimp only [x]; ring
      have h1 : (0 : ℝ) ≤ (d : ℝ) - 1 - (j : ℝ) := by
        have : (j : ℝ) ≤ (d : ℝ) - 1 := by
          have : (j : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hjd
          rw [Nat.cast_sub (by omega)] at this; simpa using this
        linarith
      have h2 : (0 : ℝ) ≤ (j : ℝ) - (m : ℝ) := by
        have : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hmj
        linarith
      have hd_gt2 : (2 : ℝ) < (d : ℝ) - 1 := by
        have : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hsum_gt : (d : ℝ) - 1 - (m : ℝ) < ((d : ℝ) - 1 - (j : ℝ)) * x m v + ((j : ℝ) - (m : ℝ)) * ((d : ℝ) - 1) := by
        rcases eq_or_lt_of_le h1 with h10 | h1p
        · have h2p : (0 : ℝ) < (j : ℝ) - (m : ℝ) := by linarith
          nlinarith
        · nlinarith
      nlinarith
    have hz_gt1 : 1 < z := hxj_gt1 (m + 1) (by omega) (by omega)
    have hxm2_gt1 : 1 < x (m + 2) v := hxj_gt1 (m + 2) (by omega) (by omega)
    have hB_nn : 0 ≤ B := by
      apply Finset.sum_nonneg
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hj1 : 1 < x j v := hxj_gt1 j (by omega) (by omega)
      have hden : 0 < x j v * (x j v - 1) := by nlinarith
      exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hden)
    have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
    have hM_nn : 0 ≤ M := by
      dsimp only [M]
      have h1 : 0 ≤ max 0 (max p q - ↑(d - (m + 1)) * z - 1) * B := mul_nonneg (le_max_left _ _) hB_nn
      have h2 : 0 ≤ C / z := div_nonneg hC_nn (by linarith)
      linarith
    have hK_nn : 0 ≤ K := by
      dsimp only [K]
      have hnum : 0 ≤ ((d - m - 3 : ℕ) : ℝ) * (d - 1 : ℕ) * x (m + 2) v := by
        have : 0 ≤ x (m + 2) v := by linarith
        positivity
      have hden : 0 ≤ ((d - 2 : ℕ) : ℝ) * (z + (d - 1 : ℕ)) := by
        have : 0 ≤ z + (d - 1 : ℕ) := by linarith [Nat.cast_nonneg (α := ℝ) (d - 1)]
        positivity
      exact mul_nonneg (div_nonneg hnum hden) (div_nonneg hC_nn (by linarith))
    have h1z_nn : 0 ≤ 1 - 1 / z := by
      have : 1 / z ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have hbnd := hbound c ⟨hc1, hc2, hc3⟩
    exact ⟨(mul_le_mul_of_nonneg_right hS_le (by nlinarith)).trans hbnd.1,
           (mul_le_mul_of_nonneg_right hS_le (by linarith)).trans hbnd.2⟩
  exact ⟨fun d m r s e hd hm hdim hr hs he hcap hbudget c hc1 hc2 hc3 =>
      (key d m r s e hd hm hdim hr hs he hcap hbudget c hc1 hc2 hc3).1,
    fun d m r s e hd hm hdim hr hs he hcap hbudget c hc1 hc2 hc3 =>
      (key d m r s e hd hm hdim hr hs he hcap hbudget c hc1 hc2 hc3).2⟩
end OMA.MO264127R1H2R1H3
theorem OMA.solution : OMA.R_mo_264127_R1_H2_R1_H3_R1.H2 :=
  (OMA.MO264127R1H2R1H3.H3R1_of_H3 (OMA.MO264127R1H2R1H3.H3_of_alg OMA.MO264127R1H2R1H3.H3Alg_proof)).2
