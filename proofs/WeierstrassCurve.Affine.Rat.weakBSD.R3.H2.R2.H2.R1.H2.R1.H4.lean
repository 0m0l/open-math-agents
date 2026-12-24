import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1
import Mathlib

/-! Quartic-to-infinitude proof by @theopavlove on the shared Left to Solve board.
Reproduced from notes #632660, #632670, #632685, and #632712, in a condensed form: the two
parity cases share one point `(n a / b, n^2 w / b^2)` with `a` odd and `b` even, and the
doubling orbit is mapped into the nonsingular affine points instead of all affine points. -/

namespace BSDQuarticInfinite8

open WeierstrassCurve WeierstrassCurve.Affine
open scoped WithZero

abbrev curve (m : ℚ) : Affine ℚ := ⟨0, 0, 0, -m^2, 0⟩

lemma eqn {m x y : ℚ} : (curve m).Equation x y ↔ y^2 = x^3 - m^2*x := by
  simp [curve, Affine.equation_iff, sub_eq_add_neg, mul_comm]

private noncomputable abbrev V := Rat.padicValuation 2

private lemma even_val {a : ℤ} (ha : (2 : ℤ) ∣ a) : V (a : ℚ) < 1 :=
  Int.padicValuation_lt_one_iff.mpr ha

noncomputable def xval {m : ℚ} : (curve m).Point → ℤᵐ⁰
  | .zero => 0
  | .some x _ _ => V x

lemma doubling_strict {m : ℚ} (P : (curve m).Point)
    (h : V m < xval P) : xval P < xval (P+P) := by
  cases P with
  | zero => simp [xval] at h
  | some x y nonsing =>
    change V m < V x at h
    have hvx : 0 < V x := zero_le.trans_lt h
    have he : y^2 = x^3-m^2*x := eqn.mp nonsing.1
    have h2 : V (m^2) < V (x^2) := by simpa using pow_lt_pow_left₀ h zero_le two_ne_zero
    have hyv : V (y^2) = V x ^ 3 := by
      rw [he, show x^3-m^2*x = x*(x^2-m^2) by ring, map_mul, V.map_sub_eq_of_lt_left h2, map_pow,
        ← pow_succ']
    have hy : y ≠ 0 := by
      rintro rfl
      exact (pow_pos hvx 3).ne (by simpa using hyv)
    have hn : y ≠ (curve m).negY x y := by simpa [Affine.negY, self_eq_neg] using hy
    rw [Point.add_self_of_Y_ne hn]
    show V x < V _
    have hd : (curve m).addX x x ((curve m).slope x x y y) = (x^2+m^2)^2/(4*y^2) := by
      rw [Affine.slope_of_Y_ne rfl hn]
      simp [Affine.addX, Affine.negY]
      field_simp
      linear_combination -32*x*he
    rw [hd, map_div₀, map_pow, V.map_add_eq_of_lt_left h2, map_mul, hyv, map_pow]
    calc
      V x < V x / V 4 := (lt_div_iff₀ (V.pos_iff.mpr (by norm_num))).mpr
        (mul_lt_of_lt_one_right hvx (by simpa using even_val (a := 4) (by decide)))
      _ = (V x ^ 2)^2 / (V 4 * V x ^ 3) := by
        rw [← mul_div_mul_right _ _ (pow_ne_zero 3 hvx.ne'), ← pow_succ', ← pow_mul]

theorem main : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1.H4 := by
  intro n hn r s w hs hr hodd h hf
  have hm : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  have : (curve n).IsElliptic := ⟨by simp [isUnit_iff_ne_zero, Δ, b₂, b₄, b₆, b₈, hm]⟩
  obtain ⟨a, b, hb0, ha, hb, hab⟩ : ∃ a b : ℤ, b ≠ 0 ∧ ¬ 2 ∣ a ∧ 2 ∣ b ∧
      a*b*(a-b)*(a+b) = n*w^2 := by
    obtain ⟨k, hk⟩ := hodd
    by_cases h2 : 2 ∣ s
    · exact ⟨r, s, by omega, by omega, h2, h⟩
    · exact ⟨-s, r, by omega, by omega, by omega, by linear_combination h⟩
  have hQ : (a:ℚ)*b*(a-b)*(a+b) = n*(w:ℚ)^2 := by exact_mod_cast hab
  have he : ((n:ℚ)^2 * w / b^2)^2 = (n * a / b)^3 - (n:ℚ)^2 * (n * a / b) := by
    field_simp
    linear_combination -hQ
  let Q : ℕ → (curve n).Point := Nat.rec (Point.mk (eqn.mpr he)) (fun _ Q ↦ Q + Q)
  have ha (k : ℕ) : V n < xval (Q k) := by
    induction k with
    | zero =>
      change V n < V (n * a / b)
      rw [map_div₀, map_mul, show V a = 1 from Int.padicValuation_eq_one_iff.mpr ha, mul_one]
      exact (lt_div_iff₀ (V.pos_iff.mpr (by exact_mod_cast hb0))).mpr
        (mul_lt_of_lt_one_right (V.pos_iff.mpr hm) (even_val hb))
    | succ k ih => exact ih.trans (doubling_strict _ ih)
  have : Finite {xy : ℚ × ℚ // (curve n).Nonsingular xy.1 xy.2} :=
    (hf.subset fun p hp => eqn.mp hp.1).to_subtype
  have := Finite.of_equiv (Option _) (nonsingularPointEquiv (curve n)).symm
  exact (Finite.of_injective Q
    (strictMono_nat_of_lt_succ (f := xval ∘ Q) fun k ↦ doubling_strict _ (ha k)).injective.of_comp).false

end BSDQuarticInfinite8

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1.H4 :=
  BSDQuarticInfinite8.main
