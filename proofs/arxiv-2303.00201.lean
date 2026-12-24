import OMAStatements.S_arxiv_2303_00201
import Mathlib
namespace ARXIV2303_00201
open Finset OMA.S_arxiv_2303_00201
open Real (sqrt sin cos pi arcsin)
def dotC (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im
def normSqC (u : ℂ) : ℝ := u.re ^ 2 + u.im ^ 2
lemma normSqC_eq_sq_norm (u : ℂ) : normSqC u = ‖u‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  unfold normSqC; ring
lemma dotC_comm (u v : ℂ) : dotC u v = dotC v u := by unfold dotC; ring
lemma dotC_self (u : ℂ) : dotC u u = ‖u‖ ^ 2 := by rw [← normSqC_eq_sq_norm]; unfold dotC normSqC; ring
lemma dotC_add_left (u v w : ℂ) : dotC (u + v) w = dotC u w + dotC v w := by
  simp only [dotC, Complex.add_re, Complex.add_im]; ring
lemma dotC_add_right (u v w : ℂ) : dotC u (v + w) = dotC u v + dotC u w := by
  simp only [dotC, Complex.add_re, Complex.add_im]; ring
lemma dotC_sub_left (u v w : ℂ) : dotC (u - v) w = dotC u w - dotC v w := by
  simp only [dotC, Complex.sub_re, Complex.sub_im]; ring
lemma dotC_sub_right (u v w : ℂ) : dotC u (v - w) = dotC u v - dotC u w := by
  simp only [dotC, Complex.sub_re, Complex.sub_im]; ring
lemma dotC_smul_left (c : ℝ) (u v : ℂ) : dotC (c • u) v = c * dotC u v := by
  simp only [dotC, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring
lemma dotC_smul_right (c : ℝ) (u v : ℂ) : dotC u (c • v) = c * dotC u v := by
  rw [dotC_comm, dotC_smul_left, dotC_comm]
lemma dotC_I_left (u v : ℂ) : dotC (Complex.I * u) v = cross u v := by
  simp only [dotC, cross, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
lemma dotC_mul_both (a u v : ℂ) : dotC (a * u) (a * v) = ‖a‖ ^ 2 * dotC u v := by
  rw [← normSqC_eq_sq_norm]
  simp only [dotC, normSqC, Complex.mul_re, Complex.mul_im]; ring
lemma cross_mul_both (a u v : ℂ) : cross (a * u) (a * v) = ‖a‖ ^ 2 * cross u v := by
  rw [← normSqC_eq_sq_norm]
  simp only [cross, normSqC, Complex.mul_re, Complex.mul_im]; ring
lemma cross_conj_both (u v : ℂ) : cross (star u) (star v) = -cross u v := by
  simp only [cross, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
lemma cross_anticomm (u v : ℂ) : cross v u = -cross u v := by unfold cross; ring
lemma cross_self (u : ℂ) : cross u u = 0 := by unfold cross; ring
lemma cross_add_left (u v w : ℂ) : cross (u + v) w = cross u w + cross v w := by
  simp only [cross, Complex.add_re, Complex.add_im]; ring
lemma cross_add_right (u v w : ℂ) : cross u (v + w) = cross u v + cross u w := by
  simp only [cross, Complex.add_re, Complex.add_im]; ring
lemma cross_smul_left (c : ℝ) (u v : ℂ) : cross (c • u) v = c * cross u v := by
  simp only [cross, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring
lemma cross_smul_right (c : ℝ) (u v : ℂ) : cross u (c • v) = c * cross u v := by
  rw [cross_anticomm, cross_smul_left, cross_anticomm]; ring
lemma dotC_sq_add_cross_sq (u v : ℂ) :
    dotC u v ^ 2 + cross u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [← normSqC_eq_sq_norm, ← normSqC_eq_sq_norm]
  unfold dotC cross normSqC; ring
lemma norm_sub_sq_eq (u v : ℂ) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * dotC u v := by
  rw [← normSqC_eq_sq_norm, ← normSqC_eq_sq_norm, ← normSqC_eq_sq_norm]
  simp only [normSqC, dotC, Complex.sub_re, Complex.sub_im]; ring
lemma eq_of_cube_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 3 = b ^ 3) : a = b := by
  have hfac : (a - b) * (a ^ 2 + a * b + b ^ 2) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h0
  · linarith
  · nlinarith [sq_nonneg (a - b)]
lemma lt_of_cube_lt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 3 < b ^ 3) : a < b := by
  by_contra hge; push Not at hge
  have : 0 ≤ (a - b) * (a ^ 2 + a * b + b ^ 2) := mul_nonneg (by linarith) (by positivity)
  linarith
lemma fin4_eq_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide
def eFst : Fin 6 → Fin 4 := ![0, 1, 2, 0, 0, 1]
def eSnd : Fin 6 → Fin 4 := ![1, 2, 3, 3, 2, 3]
lemma eFst_ne_eSnd (e : Fin 6) : eFst e ≠ eSnd e := by fin_cases e <;> decide
lemma sum_edges_eq_half_sum_offdiag {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (f : Fin 4 → Fin 4 → M) (hsym : ∀ i j, f i j = f j i) :
    (2 : ℝ) • ∑ e : Fin 6, f (eFst e) (eSnd e) =
      ∑ i : Fin 4, ∑ j ∈ univ.erase i, f i j := by
  have hL : ∑ e : Fin 6, f (eFst e) (eSnd e) =
      f 0 1 + f 1 2 + f 2 3 + f 0 3 + f 0 2 + f 1 3 := by
    rw [Fin.sum_univ_six]; rfl
  have hR : ∑ i : Fin 4, ∑ j ∈ univ.erase i, f i j =
      (f 0 1 + f 0 2 + f 0 3) + (f 1 0 + f 1 2 + f 1 3) +
      (f 2 0 + f 2 1 + f 2 3) + (f 3 0 + f 3 1 + f 3 2) := by
    rw [Fin.sum_univ_four]
    have e0 : (univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    have e1 : (univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
    have e2 : (univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
    have e3 : (univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
    rw [e0, e1, e2, e3]
    simp [Finset.sum_insert, Finset.sum_singleton, add_assoc]
  rw [hL, hR, hsym 1 0, hsym 2 0, hsym 2 1, hsym 3 0, hsym 3 1, hsym 3 2, two_smul]
  abel
noncomputable def triArea (p q r : ℂ) : ℝ := (1 / 2) * cross (q - p) (r - p)
noncomputable def area (q : Fin 4 → ℂ) : Fin 4 → ℝ
  | 0 => triArea (q 1) (q 2) (q 3)
  | 1 => -triArea (q 0) (q 2) (q 3)
  | 2 => triArea (q 0) (q 1) (q 3)
  | 3 => -triArea (q 0) (q 1) (q 2)
@[simp] lemma area_zero (q : Fin 4 → ℂ) : area q 0 = triArea (q 1) (q 2) (q 3) := rfl
@[simp] lemma area_one (q : Fin 4 → ℂ) : area q 1 = -triArea (q 0) (q 2) (q 3) := rfl
@[simp] lemma area_two (q : Fin 4 → ℂ) : area q 2 = triArea (q 0) (q 1) (q 3) := rfl
@[simp] lemma area_three (q : Fin 4 → ℂ) : area q 3 = -triArea (q 0) (q 1) (q 2) := rfl
lemma area_sum_zero (q : Fin 4 → ℂ) : ∑ i : Fin 4, area q i = 0 := by
  rw [Fin.sum_univ_four]
  simp only [area_zero, area_one, area_two, area_three, triArea, cross,
    Complex.sub_re, Complex.sub_im]
  ring
lemma area_weighted_sum_zero (q : Fin 4 → ℂ) : ∑ i : Fin 4, area q i • q i = 0 := by
  rw [Fin.sum_univ_four]
  apply Complex.ext
  · simp only [Complex.zero_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      area_zero, area_one, area_two, area_three, triArea, cross, Complex.sub_re, Complex.sub_im]
    ring
  · simp only [Complex.zero_im, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      area_zero, area_one, area_two, area_three, triArea, cross, Complex.sub_re, Complex.sub_im]
    ring
lemma convexInOrder_iff_areas (q : Fin 4 → ℂ) :
    ConvexInOrder q ↔ 0 < area q 0 ∧ area q 1 < 0 ∧ 0 < area q 2 ∧ area q 3 < 0 := by
  have h0 : cross (q 1 - q 0) (q 2 - q 0) = -2 * area q 3 := by
    simp only [area_three, triArea]; ring
  have h1 : cross (q 2 - q 1) (q 3 - q 1) = 2 * area q 0 := by
    simp only [area_zero, triArea]; ring
  have h2 : cross (q 3 - q 2) (q 0 - q 2) = -2 * area q 1 := by
    simp only [area_one, triArea, cross, Complex.sub_re, Complex.sub_im]; ring
  have h3 : cross (q 0 - q 3) (q 1 - q 3) = 2 * area q 2 := by
    simp only [area_two, triArea, cross, Complex.sub_re, Complex.sub_im]; ring
  unfold ConvexInOrder
  constructor
  · intro h
    have c0 := h 0; have c1 := h 1; have c2 := h 2; have c3 := h 3
    change 0 < cross (q 1 - q 0) (q 2 - q 0) at c0
    change 0 < cross (q 2 - q 1) (q 3 - q 1) at c1
    change 0 < cross (q 3 - q 2) (q 0 - q 2) at c2
    change 0 < cross (q 0 - q 3) (q 1 - q 3) at c3
    rw [h0] at c0; rw [h1] at c1; rw [h2] at c2; rw [h3] at c3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨a0, a1, a2, a3⟩ i
    fin_cases i
    · change 0 < cross (q 1 - q 0) (q 2 - q 0); rw [h0]; linarith
    · change 0 < cross (q 2 - q 1) (q 3 - q 1); rw [h1]; linarith
    · change 0 < cross (q 3 - q 2) (q 0 - q 2); rw [h2]; linarith
    · change 0 < cross (q 0 - q 3) (q 1 - q 3); rw [h3]; linarith
lemma area_sim (q : Fin 4 → ℂ) (a b : ℂ) (i : Fin 4) :
    area (fun k => a * q k + b) i = ‖a‖ ^ 2 * area q i := by
  have htri : ∀ p r s : ℂ, triArea (a * p + b) (a * r + b) (a * s + b) =
      ‖a‖ ^ 2 * triArea p r s := fun p r s => by
    unfold triArea
    have h1 : a * r + b - (a * p + b) = a * (r - p) := by ring
    have h2 : a * s + b - (a * p + b) = a * (s - p) := by ring
    rw [h1, h2, cross_mul_both]; ring
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
    simp only [area_zero, area_one, area_two, area_three, htri, mul_neg]
lemma area_conj (q : Fin 4 → ℂ) (i : Fin 4) :
    area (fun k => star (q k)) i = -area q i := by
  have htri : ∀ p r s : ℂ, triArea (star p) (star r) (star s) = -triArea p r s := fun p r s => by
    unfold triArea
    rw [← star_sub, ← star_sub, cross_conj_both]; ring
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
    simp only [area_zero, area_one, area_two, area_three, htri, neg_neg]
lemma convexInOrder_sim {q : Fin 4 → ℂ} (a b : ℂ) (ha : a ≠ 0) :
    ConvexInOrder (fun k => a * q k + b) ↔ ConvexInOrder q := by
  rw [convexInOrder_iff_areas, convexInOrder_iff_areas]
  simp only [area_sim]
  have hp : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  constructor <;> rintro ⟨h0, h1, h2, h3⟩
  · exact ⟨pos_of_mul_pos_right h0 hp.le, neg_of_mul_neg_right h1 hp.le,
      pos_of_mul_pos_right h2 hp.le, neg_of_mul_neg_right h3 hp.le⟩
  · exact ⟨mul_pos hp h0, mul_neg_of_pos_of_neg hp h1,
      mul_pos hp h2, mul_neg_of_pos_of_neg hp h3⟩
lemma areas_ne_zero_injective {q : Fin 4 → ℂ} (h : ∀ i : Fin 4, area q i ≠ 0) :
    Function.Injective q := by
  intro i j hij
  by_contra hne
  have hzero : ∀ k : Fin 4, k ≠ i → k ≠ j → area q k = 0 := by
    intro k hki hkj
    rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq_cases j with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq_cases k with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hne
      | exact absurd rfl hki
      | exact absurd rfl hkj
      | (simp only [area_zero, area_one, area_two, area_three, triArea, cross,
          Complex.sub_re, Complex.sub_im]; rw [hij]; ring)
  have hex : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j
    all_goals first | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ |
      exact ⟨2, by decide, by decide⟩
  rcases hex with ⟨k, hki, hkj⟩
  exact h k (hzero k hki hkj)
lemma convexInOrder_injective {q : Fin 4 → ℂ} (hq : ConvexInOrder q) :
    Function.Injective q := by
  rw [convexInOrder_iff_areas] at hq
  refine areas_ne_zero_injective fun i => ?_
  fin_cases i
  · exact ne_of_gt hq.1
  · exact ne_of_lt hq.2.1
  · exact ne_of_gt hq.2.2.1
  · exact ne_of_lt hq.2.2.2
noncomputable def diagCross (q : Fin 4 → ℂ) : ℂ :=
  (area q 0 + area q 2)⁻¹ • (area q 0 • q 0 + area q 2 • q 2)
lemma diagCross_eq_other (q : Fin 4 → ℂ) :
    diagCross q = ((-area q 1) + (-area q 3))⁻¹ • ((-area q 1) • q 1 + (-area q 3) • q 3) := by
  unfold diagCross
  have hsum : area q 0 + area q 2 = (-area q 1) + (-area q 3) := by
    have h := area_sum_zero q; rw [Fin.sum_univ_four] at h; linarith
  have hw : area q 0 • q 0 + area q 2 • q 2 = (-area q 1) • q 1 + (-area q 3) • q 3 := by
    have h := area_weighted_sum_zero q
    rw [Fin.sum_univ_four] at h
    apply Complex.ext
    · have hr := congrArg Complex.re h
      simp only [Complex.add_re, Complex.zero_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hr ⊢
      linarith
    · have hi := congrArg Complex.im h
      simp only [Complex.add_im, Complex.zero_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hi ⊢
      linarith
  rw [hsum, hw]
lemma convex_diag_sum_gt_side_sum {q : Fin 4 → ℂ} (hq : ConvexInOrder q) :
    ‖q 2 - q 0‖ + ‖q 3 - q 1‖ > ‖q 1 - q 0‖ + ‖q 3 - q 2‖ := by
  rw [convexInOrder_iff_areas] at hq
  rcases hq with ⟨h0, h1, h2, h3⟩
  set O := diagCross q
  set S := area q 0 + area q 2
  have hS : 0 < S := by positivity
  have hS' : (-area q 1) + (-area q 3) = S := by
    have h := area_sum_zero q; rw [Fin.sum_univ_four] at h; linarith
  have hO0 : q 0 - O = (area q 2 / S) • (q 0 - q 2) := by
    dsimp only [O, diagCross]
    have hS0 : S ≠ 0 := ne_of_gt hS
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      field_simp; dsimp only [S]; ring
    · simp only [Complex.sub_im, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      field_simp; dsimp only [S]; ring
  have hO2 : O - q 2 = (area q 0 / S) • (q 0 - q 2) := by
    dsimp only [O, diagCross]
    have hS0 : S ≠ 0 := ne_of_gt hS
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      field_simp; dsimp only [S]; ring
    · simp only [Complex.sub_im, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      field_simp; dsimp only [S]; ring
  have h1p : 0 < -area q 1 := by linarith
  have h3p : 0 < -area q 3 := by linarith
  have hO1 : q 1 - O = ((-area q 3) / S) • (q 1 - q 3) := by
    dsimp only [O]; rw [diagCross_eq_other, hS']
    have hS0 : S ≠ 0 := ne_of_gt hS
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      field_simp; rw [← hS']; ring
    · simp only [Complex.sub_im, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      field_simp; rw [← hS']; ring
  have hO3 : O - q 3 = ((-area q 1) / S) • (q 1 - q 3) := by
    dsimp only [O]; rw [diagCross_eq_other, hS']
    have hS0 : S ≠ 0 := ne_of_gt hS
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      field_simp; rw [← hS']; ring
    · simp only [Complex.sub_im, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      field_simp; rw [← hS']; ring
  have hd02 : ‖q 0 - O‖ + ‖O - q 2‖ = ‖q 2 - q 0‖ := by
    rw [hO0, hO2, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), ← add_mul, ← add_div, add_comm, div_self (ne_of_gt hS),
      one_mul, norm_sub_rev]
  have hd13 : ‖q 1 - O‖ + ‖O - q 3‖ = ‖q 3 - q 1‖ := by
    rw [hO1, hO3, norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg h3p.le hS.le),
      Real.norm_of_nonneg (div_nonneg h1p.le hS.le), ← add_mul, ← add_div, add_comm, hS',
      div_self (ne_of_gt hS), one_mul, norm_sub_rev]
  have htri1 : ‖q 1 - q 0‖ < ‖q 0 - O‖ + ‖q 1 - O‖ := by
    have hcr : cross (q 0 - O) (q 1 - O) ≠ 0 := by
      rw [hO0, hO1, cross_smul_left, cross_smul_right]
      have hc : cross (q 0 - q 2) (q 1 - q 3) = 2 * S := by
        dsimp only [S]
        simp only [area_zero, area_two, triArea, cross, Complex.sub_re, Complex.sub_im]
        ring
      rw [hc]
      have : 0 < (area q 2 / S) * ((-area q 3) / S) * (2 * S) := by positivity
      linarith
    have hsq : ‖q 1 - q 0‖ ^ 2 < (‖q 0 - O‖ + ‖q 1 - O‖) ^ 2 := by
      have hsub : q 1 - q 0 = (q 1 - O) - (q 0 - O) := by ring
      rw [hsub, norm_sub_sq_eq, dotC_comm (q 1 - O) (q 0 - O)]
      have hcs : dotC (q 0 - O) (q 1 - O) ^ 2 < ‖q 0 - O‖ ^ 2 * ‖q 1 - O‖ ^ 2 := by
        have hid := dotC_sq_add_cross_sq (q 0 - O) (q 1 - O)
        have hpos : 0 < cross (q 0 - O) (q 1 - O) ^ 2 := sq_pos_of_ne_zero hcr
        linarith
      have hdot : -dotC (q 0 - O) (q 1 - O) < ‖q 0 - O‖ * ‖q 1 - O‖ := by
        nlinarith [sq_nonneg (dotC (q 0 - O) (q 1 - O) + ‖q 0 - O‖ * ‖q 1 - O‖),
          mul_nonneg (norm_nonneg (q 0 - O)) (norm_nonneg (q 1 - O))]
      nlinarith
    nlinarith [norm_nonneg (q 1 - q 0), norm_nonneg (q 0 - O), norm_nonneg (q 1 - O)]
  have htri2 : ‖q 3 - q 2‖ ≤ ‖O - q 2‖ + ‖O - q 3‖ := by
    calc ‖q 3 - q 2‖ = ‖(O - q 2) - (O - q 3)‖ := by congr 1; ring
      _ ≤ ‖O - q 2‖ + ‖O - q 3‖ := norm_sub_le _ _
  linarith
def totMass (m : Fin 4 → ℝ) : ℝ := ∑ i : Fin 4, m i
noncomputable def sEdge (q : Fin 4 → ℂ) (i j : Fin 4) : ℝ := (‖q j - q i‖ ^ 3)⁻¹
noncomputable def potU (m : Fin 4 → ℝ) (q : Fin 4 → ℂ) : ℝ :=
  ∑ e : Fin 6, m (eFst e) * m (eSnd e) / ‖q (eSnd e) - q (eFst e)‖
noncomputable def momI (m : Fin 4 → ℝ) (q : Fin 4 → ℂ) : ℝ :=
  ∑ i : Fin 4, m i * ‖q i - centreOfMass m q‖ ^ 2
noncomputable def lam' (m : Fin 4 → ℝ) (q : Fin 4 → ℂ) : ℝ :=
  potU m q / (totMass m * momI m q)
lemma sEdge_symm (q : Fin 4 → ℂ) (i j : Fin 4) : sEdge q i j = sEdge q j i := by
  unfold sEdge; rw [norm_sub_rev]
lemma totMass_pos {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) : 0 < totMass m := by
  unfold totMass; rw [Fin.sum_univ_four]; linarith [hm 0, hm 1, hm 2, hm 3]
lemma momI_eq_pairSum (m : Fin 4 → ℝ) (hm : ∀ i, 0 < m i) (q : Fin 4 → ℂ) :
    momI m q = (totMass m)⁻¹ *
      ∑ e : Fin 6, m (eFst e) * m (eSnd e) * ‖q (eSnd e) - q (eFst e)‖ ^ 2 := by
  have hM : totMass m ≠ 0 := ne_of_gt (totMass_pos hm)
  have hpair := sum_edges_eq_half_sum_offdiag
    (fun i j => m i * m j * ‖q j - q i‖ ^ 2)
    (fun i j => by rw [norm_sub_rev]; ring)
  have hsum : ∑ i : Fin 4, ∑ j : Fin 4, m i * m j * ‖q j - q i‖ ^ 2 =
      ∑ i : Fin 4, ∑ j ∈ univ.erase i, m i * m j * ‖q j - q i‖ ^ 2 := by
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (mem_univ i), sub_self, norm_zero, zero_pow (by norm_num),
      mul_zero, zero_add]
  have hexp : ∑ i : Fin 4, ∑ j : Fin 4, m i * m j * ‖q j - q i‖ ^ 2 =
      2 * totMass m * momI m q := by
    set c := centreOfMass m q
    have hc : ∑ i : Fin 4, m i • (q i - c) = 0 := by
      simp only [smul_sub, sum_sub_distrib, ← sum_smul]
      dsimp only [c, centreOfMass]
      have hM' : ∑ k : Fin 4, m k ≠ 0 := hM
      rw [smul_smul, mul_inv_cancel₀ hM', one_smul, sub_self]
    have hcr : ∑ i : Fin 4, m i * (q i - c).re = 0 := by
      have := congrArg Complex.re hc
      simpa only [Complex.re_sum, Complex.zero_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using this
    have hci : ∑ i : Fin 4, m i * (q i - c).im = 0 := by
      have := congrArg Complex.im hc
      simpa only [Complex.im_sum, Complex.zero_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using this
    have hterm : ∀ i j : Fin 4, m i * m j * ‖q j - q i‖ ^ 2 =
        m i * (m j * ‖q j - c‖ ^ 2) + (m i * ‖q i - c‖ ^ 2) * m j -
        2 * (m i * (q i - c).re) * (m j * (q j - c).re) -
        2 * (m i * (q i - c).im) * (m j * (q j - c).im) := fun i j => by
      have hsub : q j - q i = (q j - c) - (q i - c) := by ring
      rw [hsub, ← normSqC_eq_sq_norm, ← normSqC_eq_sq_norm, ← normSqC_eq_sq_norm]
      simp only [normSqC, Complex.sub_re, Complex.sub_im]; ring
    simp_rw [hterm, sum_sub_distrib, sum_add_distrib,
      ← mul_sum, ← sum_mul, hcr, hci]
    unfold totMass momI; ring
  rw [smul_eq_mul] at hpair
  rw [← hsum, hexp] at hpair
  field_simp at hpair ⊢
  linarith
lemma momI_pos {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ} (hinj : Function.Injective q) :
    0 < momI m q := by
  rw [momI_eq_pairSum m hm q]
  refine mul_pos (inv_pos.mpr (totMass_pos hm)) ?_
  rw [Fin.sum_univ_six]
  have hpos : ∀ e : Fin 6, 0 < m (eFst e) * m (eSnd e) * ‖q (eSnd e) - q (eFst e)‖ ^ 2 := fun e => by
    have hne : q (eSnd e) - q (eFst e) ≠ 0 := sub_ne_zero.mpr fun h =>
      eFst_ne_eSnd e (hinj h).symm
    exact mul_pos (mul_pos (hm _) (hm _)) (sq_pos_of_pos (norm_pos_iff.mpr hne))
  linarith [hpos 0, hpos 1, hpos 2, hpos 3, hpos 4, hpos 5]
lemma potU_pos {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ} (hinj : Function.Injective q) :
    0 < potU m q := by
  unfold potU
  rw [Fin.sum_univ_six]
  have hpos : ∀ e : Fin 6, 0 < m (eFst e) * m (eSnd e) / ‖q (eSnd e) - q (eFst e)‖ := fun e => by
    have hne : q (eSnd e) - q (eFst e) ≠ 0 := sub_ne_zero.mpr fun h =>
      eFst_ne_eSnd e (hinj h).symm
    exact div_pos (mul_pos (hm _) (hm _)) (norm_pos_iff.mpr hne)
  linarith [hpos 0, hpos 1, hpos 2, hpos 3, hpos 4, hpos 5]
lemma lam'_pos {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ} (hinj : Function.Injective q) :
    0 < lam' m q :=
  div_pos (potU_pos hm hinj) (mul_pos (totMass_pos hm) (momI_pos hm hinj))
lemma centreOfMass_diff (m : Fin 4 → ℝ) (q : Fin 4 → ℂ) (hm : ∀ i, 0 < m i) (i : Fin 4) :
    q i - centreOfMass m q =
      -(totMass m)⁻¹ • ∑ j ∈ univ.erase i, m j • (q j - q i) := by
  have hM : totMass m ≠ 0 := ne_of_gt (totMass_pos hm)
  have h1 : ∑ j ∈ univ.erase i, m j • (q j - q i) =
      ∑ j : Fin 4, m j • (q j - q i) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ i), sub_self, smul_zero, zero_add]
  rw [h1]
  simp only [smul_sub, sum_sub_distrib, ← sum_smul]
  unfold centreOfMass totMass at hM ⊢
  rw [neg_smul, neg_smul, smul_smul, inv_mul_cancel₀ hM, one_smul]
  abel
lemma cc_multiplier_eq {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hinj : Function.Injective q) {l : ℝ}
    (hcc : ∀ i : Fin 4, ∑ j ∈ univ.erase i, (m j / ‖q j - q i‖ ^ 3) • (q j - q i) =
      l • (q i - centreOfMass m q)) :
    l = -(potU m q / momI m q) := by
  have hsum : ∑ i : Fin 4, dotC (q i - centreOfMass m q)
      (m i • ∑ j ∈ univ.erase i, (m j / ‖q j - q i‖ ^ 3) • (q j - q i)) =
      l * momI m q := by
    have h1 : ∀ i : Fin 4, dotC (q i - centreOfMass m q)
        (m i • ∑ j ∈ univ.erase i, (m j / ‖q j - q i‖ ^ 3) • (q j - q i)) =
        l * (m i * ‖q i - centreOfMass m q‖ ^ 2) := fun i => by
      rw [hcc i, smul_comm, dotC_smul_right, dotC_smul_right, dotC_self]
    simp_rw [h1, ← mul_sum]; rfl
  have hsum2 : ∑ i : Fin 4, dotC (q i - centreOfMass m q)
      (m i • ∑ j ∈ univ.erase i, (m j / ‖q j - q i‖ ^ 3) • (q j - q i)) =
      -potU m q := by
    have hsplit : ∀ i : Fin 4,
        dotC (q i - centreOfMass m q)
          (m i • ∑ j ∈ univ.erase i, (m j / ‖q j - q i‖ ^ 3) • (q j - q i)) =
        ∑ j ∈ univ.erase i, (m i * m j / ‖q j - q i‖ ^ 3) *
          dotC (q i - centreOfMass m q) (q j - q i) := fun i => by
      rw [smul_sum]
      have hdot : ∀ (s : Finset (Fin 4)) (f : Fin 4 → ℂ) (u : ℂ),
          dotC u (∑ j ∈ s, f j) = ∑ j ∈ s, dotC u (f j) := by
        intro s f u; induction s using Finset.induction_on with
        | empty => simp [dotC]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dotC_add_right, ih]
      rw [hdot]
      refine sum_congr rfl fun j _ => ?_
      rw [smul_smul, dotC_smul_right]; ring
    simp_rw [hsplit]
    have hpair := sum_edges_eq_half_sum_offdiag
      (fun i j => (m i * m j / ‖q j - q i‖ ^ 3) *
        (dotC (q i - centreOfMass m q) (q j - q i) + dotC (q j - centreOfMass m q) (q i - q j)))
      (fun i j => by rw [norm_sub_rev]; ring)
    have hR : ∑ i : Fin 4, ∑ j ∈ univ.erase i,
        (m i * m j / ‖q j - q i‖ ^ 3) *
          (dotC (q i - centreOfMass m q) (q j - q i) +
            dotC (q j - centreOfMass m q) (q i - q j)) =
        2 * ∑ i : Fin 4, ∑ j ∈ univ.erase i,
          (m i * m j / ‖q j - q i‖ ^ 3) * dotC (q i - centreOfMass m q) (q j - q i) := by
      have hswap : ∑ i : Fin 4, ∑ j ∈ univ.erase i,
          (m i * m j / ‖q j - q i‖ ^ 3) * dotC (q j - centreOfMass m q) (q i - q j) =
          ∑ i : Fin 4, ∑ j ∈ univ.erase i,
            (m i * m j / ‖q j - q i‖ ^ 3) * dotC (q i - centreOfMass m q) (q j - q i) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [mem_sigma, mem_univ, mem_erase, true_and, and_true] at hp ⊢
          exact hp.symm
        · intro p1 _ p2 _ h
          have h1 := congrArg Sigma.fst h; have h2 := congrArg Sigma.snd h
          exact Sigma.ext h2 (heq_of_eq h1)
        · intro p hp
          simp only [mem_sigma, mem_univ, mem_erase, true_and, and_true] at hp
          exact ⟨⟨p.2, p.1⟩, by simp [hp.symm], rfl⟩
        · intro p _; dsimp only; rw [norm_sub_rev]; ring
      simp_rw [mul_add, sum_add_distrib, hswap]; ring
    have hL : ∑ e : Fin 6, (m (eFst e) * m (eSnd e) / ‖q (eSnd e) - q (eFst e)‖ ^ 3) *
        (dotC (q (eFst e) - centreOfMass m q) (q (eSnd e) - q (eFst e)) +
          dotC (q (eSnd e) - centreOfMass m q) (q (eFst e) - q (eSnd e))) = -potU m q := by
      unfold potU
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun e _ => ?_
      have hne : ‖q (eSnd e) - q (eFst e)‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h =>
        eFst_ne_eSnd e (hinj h).symm)
      have hd : dotC (q (eFst e) - centreOfMass m q) (q (eSnd e) - q (eFst e)) +
          dotC (q (eSnd e) - centreOfMass m q) (q (eFst e) - q (eSnd e)) =
          -‖q (eSnd e) - q (eFst e)‖ ^ 2 := by
        rw [← dotC_self]; unfold dotC
        simp only [Complex.sub_re, Complex.sub_im]; ring
      rw [hd]; field_simp
    rw [hL, hR, smul_eq_mul] at hpair
    linarith
  have hI : momI m q ≠ 0 := ne_of_gt (momI_pos hm hinj)
  field_simp; linarith
lemma cc_equil {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (i : Fin 4) :
    ∑ j ∈ univ.erase i, (m i * m j * (sEdge q i j - lam' m q)) • (q j - q i) = 0 := by
  rcases hcc with ⟨hinj, l, hl⟩
  have hleq := cc_multiplier_eq hm hinj hl
  have hi := hl i
  rw [hleq, centreOfMass_diff m q hm i, smul_smul] at hi
  have hcoeff : -(potU m q / momI m q) * -(totMass m)⁻¹ = lam' m q := by
    unfold lam'; field_simp
  rw [hcoeff, smul_sum] at hi
  have hdiff : ∑ j ∈ univ.erase i, ((m j / ‖q j - q i‖ ^ 3) • (q j - q i) -
      lam' m q • (m j • (q j - q i))) = 0 := by
    rw [sum_sub_distrib, hi, sub_self]
  have hmul := congrArg (m i • ·) hdiff
  rw [smul_zero, smul_sum] at hmul
  rw [← hmul]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_smul, ← sub_smul, smul_smul]
  congr 1; unfold sEdge; ring
lemma cc_of_equil {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hinj : Function.Injective q) {lp : ℝ}
    (heq : ∀ i : Fin 4, ∑ j ∈ univ.erase i, (m j * (sEdge q i j - lp)) • (q j - q i) = 0) :
    IsCentralConfiguration m q := by
  refine ⟨hinj, -(totMass m * lp), fun i => ?_⟩
  rw [centreOfMass_diff m q hm i, smul_smul]
  have hM : totMass m ≠ 0 := ne_of_gt (totMass_pos hm)
  have hc : -(totMass m * lp) * -(totMass m)⁻¹ = lp := by field_simp
  rw [hc, smul_sum]
  have h0 := heq i
  have hsplit : ∑ j ∈ univ.erase i, (m j * (sEdge q i j - lp)) • (q j - q i) =
      ∑ j ∈ univ.erase i, (m j / ‖q j - q i‖ ^ 3) • (q j - q i) -
      ∑ j ∈ univ.erase i, lp • (m j • (q j - q i)) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [smul_smul, ← sub_smul]
    congr 1; unfold sEdge; ring
  rw [hsplit, sub_eq_zero] at h0
  exact h0
lemma cc_sim {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ} (a b : ℂ) (ha : a ≠ 0) :
    IsCentralConfiguration m (fun i => a * q i + b) ↔ IsCentralConfiguration m q := by
  have hfwd : ∀ (q₀ : Fin 4 → ℂ) (a₀ b₀ : ℂ), a₀ ≠ 0 →
      IsCentralConfiguration m q₀ → IsCentralConfiguration m (fun i => a₀ * q₀ i + b₀) := by
    intro q₀ a₀ b₀ ha₀ hcc
    have hinj' : Function.Injective (fun i => a₀ * q₀ i + b₀) := fun i j h =>
      hcc.1 (mul_left_cancel₀ ha₀ (add_right_cancel h))
    refine cc_of_equil hm hinj' (lp := lam' m q₀ / ‖a₀‖ ^ 3) fun i => ?_
    have heq := cc_equil hm hcc i
    have hmi : m i ≠ 0 := ne_of_gt (hm i)
    have h0 : ∑ j ∈ univ.erase i, (m j * (sEdge q₀ i j - lam' m q₀)) • (q₀ j - q₀ i) = 0 := by
      have hpull : ∑ j ∈ univ.erase i, (m i * m j * (sEdge q₀ i j - lam' m q₀)) • (q₀ j - q₀ i) =
          m i • ∑ j ∈ univ.erase i, (m j * (sEdge q₀ i j - lam' m q₀)) • (q₀ j - q₀ i) := by
        rw [smul_sum]
        refine sum_congr rfl fun j _ => by rw [smul_smul]; congr 1; ring
      rw [hpull] at heq
      exact (smul_eq_zero.mp heq).resolve_left hmi
    have ha3 : ‖a₀‖ ^ 3 ≠ 0 := pow_ne_zero 3 (norm_ne_zero_iff.mpr ha₀)
    have hmul := congrArg ((a₀ / ((‖a₀‖ ^ 3 : ℝ) : ℂ)) * ·) h0
    rw [mul_zero, mul_sum] at hmul
    rw [← hmul]
    refine sum_congr rfl fun j _ => ?_
    have hsub : a₀ * q₀ j + b₀ - (a₀ * q₀ i + b₀) = a₀ * (q₀ j - q₀ i) := by ring
    have hs : sEdge (fun k => a₀ * q₀ k + b₀) i j = sEdge q₀ i j / ‖a₀‖ ^ 3 := by
      unfold sEdge
      rw [hsub, norm_mul, mul_pow, mul_inv, div_eq_mul_inv]; ring
    rw [hs, hsub]
    simp only [Complex.real_smul]
    push_cast; field_simp
  constructor
  · intro h
    have hinv := hfwd (fun i => a * q i + b) a⁻¹ (-a⁻¹ * b) (inv_ne_zero ha) h
    have heq : (fun i => a⁻¹ * (a * q i + b) + -a⁻¹ * b) = q := by
      funext i; field_simp; ring
    rwa [heq] at hinv
  · exact hfwd q a b ha
lemma cc_conj {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ} :
    IsCentralConfiguration m (fun i => star (q i)) ↔ IsCentralConfiguration m q := by
  have hfwd : ∀ q₀ : Fin 4 → ℂ, IsCentralConfiguration m q₀ →
      IsCentralConfiguration m (fun i => star (q₀ i)) := by
    intro q₀ hcc
    have hinj' : Function.Injective (fun i => star (q₀ i)) := fun i j h =>
      hcc.1 (star_injective h)
    refine cc_of_equil hm hinj' (lp := lam' m q₀) fun i => ?_
    have heq := cc_equil hm hcc i
    have h0 : ∑ j ∈ univ.erase i, (m j * (sEdge q₀ i j - lam' m q₀)) • (q₀ j - q₀ i) = 0 := by
      have hpull : ∑ j ∈ univ.erase i, (m i * m j * (sEdge q₀ i j - lam' m q₀)) • (q₀ j - q₀ i) =
          m i • ∑ j ∈ univ.erase i, (m j * (sEdge q₀ i j - lam' m q₀)) • (q₀ j - q₀ i) := by
        rw [smul_sum]
        refine sum_congr rfl fun j _ => by rw [smul_smul]; congr 1; ring
      rw [hpull] at heq
      exact (smul_eq_zero.mp heq).resolve_left (ne_of_gt (hm i))
    have hstar := congrArg star h0
    rw [star_zero, star_sum] at hstar
    rw [← hstar]
    refine sum_congr rfl fun j _ => ?_
    have hs : sEdge (fun k => star (q₀ k)) i j = sEdge q₀ i j := by
      unfold sEdge; rw [← star_sub, norm_star]
    rw [hs]
    simp only [Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal, star_sub]
  constructor
  · intro h
    have h2 := hfwd _ h
    simpa only [star_star] using h2
  · exact hfwd q
lemma cc_comp_equiv {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ} (σ : Fin 4 ≃ Fin 4) :
    IsCentralConfiguration (m ∘ σ) (q ∘ σ) ↔ IsCentralConfiguration m q := by
  have hfwd : ∀ (m₀ : Fin 4 → ℝ) (q₀ : Fin 4 → ℂ) (τ : Fin 4 ≃ Fin 4),
      (∀ i, 0 < m₀ i) → IsCentralConfiguration m₀ q₀ →
      IsCentralConfiguration (m₀ ∘ τ) (q₀ ∘ τ) := by
    intro m₀ q₀ τ hm₀ hcc
    have hinj' : Function.Injective (q₀ ∘ τ) := hcc.1.comp τ.injective
    refine cc_of_equil (fun i => hm₀ (τ i)) hinj' (lp := lam' m₀ q₀) fun i => ?_
    have heq := cc_equil hm₀ hcc (τ i)
    have h0 : ∑ j ∈ univ.erase (τ i), (m₀ j * (sEdge q₀ (τ i) j - lam' m₀ q₀)) • (q₀ j - q₀ (τ i)) = 0 := by
      have hpull : ∑ j ∈ univ.erase (τ i),
          (m₀ (τ i) * m₀ j * (sEdge q₀ (τ i) j - lam' m₀ q₀)) • (q₀ j - q₀ (τ i)) =
          m₀ (τ i) • ∑ j ∈ univ.erase (τ i),
            (m₀ j * (sEdge q₀ (τ i) j - lam' m₀ q₀)) • (q₀ j - q₀ (τ i)) := by
        rw [smul_sum]
        refine sum_congr rfl fun j _ => by rw [smul_smul]; congr 1; ring
      rw [hpull] at heq
      exact (smul_eq_zero.mp heq).resolve_left (ne_of_gt (hm₀ (τ i)))
    rw [← h0]
    refine Finset.sum_bij (fun j _ => τ j) ?_ ?_ ?_ ?_
    · intro j hj
      exact mem_erase.mpr ⟨fun h => (mem_erase.mp hj).1 (τ.injective h), mem_univ _⟩
    · intro j1 _ j2 _ h; exact τ.injective h
    · intro j hj
      refine ⟨τ.symm j, mem_erase.mpr ⟨fun h => (mem_erase.mp hj).1 ?_, mem_univ _⟩, τ.apply_symm_apply j⟩
      rw [← τ.apply_symm_apply j, h]
    · intro j _; rfl
  constructor
  · intro h
    have h2 := hfwd (m ∘ σ) (q ∘ σ) σ.symm (fun i => hm (σ i)) h
    have hm2 : (m ∘ σ) ∘ σ.symm = m := funext fun i => by simp
    have hq2 : (q ∘ σ) ∘ σ.symm = q := funext fun i => by simp
    rwa [hm2, hq2] at h2
  · exact hfwd m q σ hm
lemma selfStress_unique {q : Fin 4 → ℂ} (hA : ∀ i : Fin 4, area q i ≠ 0)
    (ω : Fin 4 → Fin 4 → ℝ) (hsym : ∀ i j, ω i j = ω j i)
    (heq : ∀ i : Fin 4, ∑ j ∈ univ.erase i, ω i j • (q j - q i) = 0) :
    ∃ σ : ℝ, ∀ i j : Fin 4, i ≠ j → ω i j = σ * area q i * area q j := by
  let σ : ℝ := ω 0 1 / (area q 0 * area q 1)
  refine ⟨σ, ?_⟩
  let δ : Fin 4 → Fin 4 → ℝ := fun i j => ω i j - σ * area q i * area q j
  have hδsym : ∀ i j, δ i j = δ j i := fun i j => by dsimp only [δ]; rw [hsym i j]; ring
  have hδ01 : δ 0 1 = 0 := by
    dsimp only [δ, σ]
    have hA0 := hA 0; have hA1 := hA 1
    field_simp; ring
  have hδeq : ∀ i : Fin 4, ∑ j ∈ univ.erase i, δ i j • (q j - q i) = 0 := by
    intro i
    have hAeq : ∑ j ∈ univ.erase i, (area q i * area q j) • (q j - q i) = 0 := by
      have h1 : ∑ j ∈ univ.erase i, (area q i * area q j) • (q j - q i) =
          ∑ j : Fin 4, (area q i * area q j) • (q j - q i) := by
        rw [← Finset.add_sum_erase _ _ (mem_univ i), sub_self, smul_zero, zero_add]
      rw [h1]
      have h2 : ∑ j : Fin 4, (area q i * area q j) • (q j - q i) =
          area q i • (∑ j : Fin 4, area q j • q j - (∑ j : Fin 4, area q j) • q i) := by
        rw [smul_sub, smul_sum, sum_smul, smul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun j _ => by rw [smul_sub, smul_smul, smul_smul]
      rw [h2, area_weighted_sum_zero, area_sum_zero, zero_smul, sub_self, smul_zero]
    have hsub : ∑ j ∈ univ.erase i, δ i j • (q j - q i) =
        ∑ j ∈ univ.erase i, ω i j • (q j - q i) -
        σ • ∑ j ∈ univ.erase i, (area q i * area q j) • (q j - q i) := by
      rw [smul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => by
        dsimp only [δ]; rw [sub_smul, smul_smul]; congr 2; ring
    rw [hsub, heq i, hAeq, smul_zero, sub_self]
  have hlin : ∀ {a b : ℝ} {u v : ℂ}, cross u v ≠ 0 → a • u + b • v = 0 → a = 0 ∧ b = 0 := by
    intro a b u v hcr h0
    have h1 := congrArg (fun z => cross z v) h0
    rw [cross_add_left, cross_smul_left, cross_smul_left, cross_self, mul_zero, add_zero,
      show cross 0 v = 0 by simp [cross]] at h1
    have ha : a = 0 := (mul_eq_zero.mp h1).resolve_right hcr
    have h2 := congrArg (fun z => cross u z) h0
    rw [cross_add_right, cross_smul_right, cross_smul_right, cross_self, mul_zero, zero_add,
      show cross u 0 = 0 by simp [cross]] at h2
    have hb : b = 0 := (mul_eq_zero.mp h2).resolve_right hcr
    exact ⟨ha, hb⟩
  have h0_eq : δ 0 2 • (q 2 - q 0) + δ 0 3 • (q 3 - q 0) = 0 := by
    have h := hδeq 0
    have e0 : (univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    rw [e0] at h
    simp only [Finset.sum_insert, mem_insert, mem_singleton, Fin.isValue, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton, hδ01, zero_smul, zero_add] at h
    exact h
  have hcr1 : cross (q 2 - q 0) (q 3 - q 0) ≠ 0 := by
    intro hc; apply hA 1; simp only [area_one, triArea, hc, mul_zero, neg_zero]
  have ⟨hδ02, hδ03⟩ := hlin hcr1 h0_eq
  have h1_eq : δ 1 2 • (q 2 - q 1) + δ 1 3 • (q 3 - q 1) = 0 := by
    have h := hδeq 1
    have e1 : (univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
    rw [e1] at h
    simp only [Finset.sum_insert, mem_insert, mem_singleton, Fin.isValue, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton, hδsym 1 0, hδ01, zero_smul, zero_add] at h
    exact h
  have hcr0 : cross (q 2 - q 1) (q 3 - q 1) ≠ 0 := by
    intro hc; apply hA 0; simp only [area_zero, triArea, hc, mul_zero]
  have ⟨hδ12, hδ13⟩ := hlin hcr0 h1_eq
  have hδ23 : δ 2 3 = 0 := by
    have h := hδeq 2
    have e2 : (univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
    rw [e2] at h
    simp only [Finset.sum_insert, mem_insert, mem_singleton, Fin.isValue, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton, hδsym 2 0, hδsym 2 1,
      hδ02, hδ12, zero_smul, zero_add] at h
    have hne : q 3 - q 2 ≠ 0 := sub_ne_zero.mpr fun he =>
      absurd (areas_ne_zero_injective hA he) (by decide)
    exact (smul_eq_zero.mp h).resolve_right hne
  intro i j hij
  have hδij : δ i j = 0 := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact hδ01 | exact hδ02 | exact hδ03 | exact hδ12 | exact hδ13 | exact hδ23
      | (rw [hδsym]; first | exact hδ01 | exact hδ02 | exact hδ03 | exact hδ12 | exact hδ13 | exact hδ23)
  exact sub_eq_zero.mp hδij
lemma cc_no_three_collinear {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hne : ∃ i : Fin 4, area q i ≠ 0) :
    ∀ i : Fin 4, area q i ≠ 0 := by
  by_contra hall
  push Not at hall
  rcases hall with ⟨k, hk⟩
  have hcase : ∀ (m₀ : Fin 4 → ℝ) (q₀ : Fin 4 → ℂ), (∀ i, 0 < m₀ i) →
      IsCentralConfiguration m₀ q₀ → area q₀ 3 = 0 → (∃ i, area q₀ i ≠ 0) → False := by
    intro m₀ q₀ hm₀ hcc₀ ha3 hne₀
    have hcr012 : cross (q₀ 1 - q₀ 0) (q₀ 2 - q₀ 0) = 0 := by
      simp only [area_three, triArea] at ha3; linarith
    have hq01 : q₀ 1 - q₀ 0 ≠ 0 := sub_ne_zero.mpr fun h =>
      absurd (hcc₀.1 h) (by decide)
    let n : ℂ := Complex.I * (q₀ 1 - q₀ 0)
    have hn01 : dotC n (q₀ 1 - q₀ 0) = 0 := by dsimp only [n]; rw [dotC_I_left, cross_self]
    have hn02 : dotC n (q₀ 2 - q₀ 0) = 0 := by dsimp only [n]; rw [dotC_I_left, hcr012]
    have hn12 : dotC n (q₀ 2 - q₀ 1) = 0 := by
      have h : q₀ 2 - q₀ 1 = (q₀ 2 - q₀ 0) - (q₀ 1 - q₀ 0) := by ring
      rw [h, dotC_sub_right, hn02, hn01, sub_self]
    have hcollin_t : ∃ t : ℝ, q₀ 2 - q₀ 0 = t • (q₀ 1 - q₀ 0) := by
      refine ⟨dotC (q₀ 1 - q₀ 0) (q₀ 2 - q₀ 0) / ‖q₀ 1 - q₀ 0‖ ^ 2, ?_⟩
      have hnorm : ‖q₀ 1 - q₀ 0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hq01)
      rw [← normSqC_eq_sq_norm] at hnorm ⊢
      unfold normSqC at hnorm
      have hc : (q₀ 1 - q₀ 0).re * (q₀ 2 - q₀ 0).im - (q₀ 1 - q₀ 0).im * (q₀ 2 - q₀ 0).re = 0 := hcr012
      apply Complex.ext
      · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, dotC, normSqC]
        field_simp [hnorm]; linear_combination -(q₀ 1 - q₀ 0).im * hc
      · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, dotC, normSqC]
        field_simp [hnorm]; linear_combination (q₀ 1 - q₀ 0).re * hc
    have hn3 : dotC n (q₀ 3 - q₀ 0) ≠ 0 := by
      intro hz
      have hcr013 : cross (q₀ 1 - q₀ 0) (q₀ 3 - q₀ 0) = 0 := by
        rw [← dotC_I_left]; exact hz
      rcases hne₀ with ⟨i, hi⟩
      apply hi
      have hcr023 : cross (q₀ 2 - q₀ 0) (q₀ 3 - q₀ 0) = 0 := by
        rcases hcollin_t with ⟨t, ht⟩
        rw [ht, cross_smul_left, hcr013, mul_zero]
      have hcr123 : cross (q₀ 2 - q₀ 1) (q₀ 3 - q₀ 1) = 0 := by
        have : cross (q₀ 2 - q₀ 1) (q₀ 3 - q₀ 1) =
            cross (q₀ 2 - q₀ 0) (q₀ 3 - q₀ 0) - cross (q₀ 1 - q₀ 0) (q₀ 3 - q₀ 0) +
            cross (q₀ 1 - q₀ 0) (q₀ 2 - q₀ 0) := by
          simp only [cross, Complex.sub_re, Complex.sub_im]; ring
        rw [this, hcr023, hcr013, hcr012]; ring
      fin_cases i
      · simp [area_zero, triArea, hcr123]
      · simp [area_one, triArea, hcr023]
      · simp [area_two, triArea, hcr013]
      · exact ha3
    have hn31 : dotC n (q₀ 3 - q₀ 1) = dotC n (q₀ 3 - q₀ 0) := by
      have : q₀ 3 - q₀ 1 = (q₀ 3 - q₀ 0) - (q₀ 1 - q₀ 0) := by ring
      rw [this, dotC_sub_right, hn01, sub_zero]
    have hn32 : dotC n (q₀ 3 - q₀ 2) = dotC n (q₀ 3 - q₀ 0) := by
      have : q₀ 3 - q₀ 2 = (q₀ 3 - q₀ 0) - (q₀ 2 - q₀ 0) := by ring
      rw [this, dotC_sub_right, hn02, sub_zero]
    have hdot_sum : ∀ (s : Finset (Fin 4)) (f : Fin 4 → ℂ),
        dotC n (∑ j ∈ s, f j) = ∑ j ∈ s, dotC n (f j) := by
      intro s f; induction s using Finset.induction_on with
      | empty => simp [dotC]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dotC_add_right, ih]
    have hdot_neg : ∀ a b : ℂ, dotC n (a - b) = -dotC n (b - a) := fun a b => by
      simp only [dotC, Complex.sub_re, Complex.sub_im]; ring
    have hs_eq : ∀ i : Fin 4, i ≠ 3 → sEdge q₀ i 3 = lam' m₀ q₀ := by
      intro i hi3
      have heq := congrArg (dotC n) (cc_equil hm₀ hcc₀ i)
      rw [hdot_sum, show dotC n 0 = 0 by simp [dotC]] at heq
      have honly : ∑ j ∈ univ.erase i, dotC n
          ((m₀ i * m₀ j * (sEdge q₀ i j - lam' m₀ q₀)) • (q₀ j - q₀ i)) =
          m₀ i * m₀ 3 * (sEdge q₀ i 3 - lam' m₀ q₀) * dotC n (q₀ 3 - q₀ 0) := by
        rw [Finset.sum_eq_single 3]
        · rw [dotC_smul_right]
          rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
          · rfl
          · rw [hn31]
          · rw [hn32]
          · exact absurd rfl hi3
        · intro j hj hj3
          rw [dotC_smul_right]
          have hjne : j ≠ i := (mem_erase.mp hj).1
          have hdz : dotC n (q₀ j - q₀ i) = 0 := by
            rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
            rcases fin4_eq_cases j with rfl | rfl | rfl | rfl
            all_goals first
              | exact absurd rfl hjne | exact absurd rfl hi3 | exact absurd rfl hj3
              | exact hn01 | exact hn02 | exact hn12
              | (rw [hdot_neg]; first | rw [hn01]; ring | rw [hn02]; ring | rw [hn12]; ring)
          rw [hdz, mul_zero]
        · intro h3; exact absurd (mem_erase.mpr ⟨hi3.symm, mem_univ 3⟩) h3
      rw [honly] at heq
      have hfac : m₀ i * m₀ 3 ≠ 0 := mul_ne_zero (ne_of_gt (hm₀ i)) (ne_of_gt (hm₀ 3))
      have h0 : sEdge q₀ i 3 - lam' m₀ q₀ = 0 :=
        ((mul_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hn3)).resolve_left hfac)
      exact sub_eq_zero.mp h0
    have hr01 : ‖q₀ 3 - q₀ 0‖ = ‖q₀ 3 - q₀ 1‖ := by
      have h := (hs_eq 0 (by decide)).trans (hs_eq 1 (by decide)).symm
      unfold sEdge at h
      exact eq_of_cube_eq (norm_nonneg _) (norm_nonneg _) (inv_injective h)
    have hr02 : ‖q₀ 3 - q₀ 0‖ = ‖q₀ 3 - q₀ 2‖ := by
      have h := (hs_eq 0 (by decide)).trans (hs_eq 2 (by decide)).symm
      unfold sEdge at h
      exact eq_of_cube_eq (norm_nonneg _) (norm_nonneg _) (inv_injective h)
    rcases hcollin_t with ⟨t, ht⟩
    have ht0 : t ≠ 0 := fun h0 => by
      rw [h0, zero_smul, sub_eq_zero] at ht
      exact absurd (hcc₀.1 ht) (by decide)
    have ht1 : t ≠ 1 := fun h1 => by
      rw [h1, one_smul] at ht
      have heq : q₀ 2 = q₀ 1 := by linear_combination ht
      exact absurd (hcc₀.1 heq) (by decide)
    have heq1 : ‖q₀ 3 - q₀ 1‖ ^ 2 = ‖q₀ 3 - q₀ 0‖ ^ 2 := by rw [hr01]
    have heq2 : ‖q₀ 3 - q₀ 2‖ ^ 2 = ‖q₀ 3 - q₀ 0‖ ^ 2 := by rw [hr02]
    have hexp1 : ‖q₀ 3 - q₀ 1‖ ^ 2 - ‖q₀ 3 - q₀ 0‖ ^ 2 =
        ‖q₀ 1 - q₀ 0‖ ^ 2 - 2 * dotC (q₀ 3 - q₀ 0) (q₀ 1 - q₀ 0) := by
      have : q₀ 3 - q₀ 1 = (q₀ 3 - q₀ 0) - (q₀ 1 - q₀ 0) := by ring
      rw [this, norm_sub_sq_eq]; ring
    have hexp2 : ‖q₀ 3 - q₀ 2‖ ^ 2 - ‖q₀ 3 - q₀ 0‖ ^ 2 =
        t ^ 2 * ‖q₀ 1 - q₀ 0‖ ^ 2 - 2 * t * dotC (q₀ 3 - q₀ 0) (q₀ 1 - q₀ 0) := by
      have : q₀ 3 - q₀ 2 = (q₀ 3 - q₀ 0) - t • (q₀ 1 - q₀ 0) := by linear_combination -ht
      rw [this, norm_sub_sq_eq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, dotC_smul_right]
      ring
    have hpos : 0 < ‖q₀ 1 - q₀ 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hq01)
    have hq1 : ‖q₀ 1 - q₀ 0‖ ^ 2 - 2 * dotC (q₀ 3 - q₀ 0) (q₀ 1 - q₀ 0) = 0 := by linarith
    have hq2 : t ^ 2 * ‖q₀ 1 - q₀ 0‖ ^ 2 - 2 * t * dotC (q₀ 3 - q₀ 0) (q₀ 1 - q₀ 0) = 0 := by
      linarith
    have hquad : t * (t - 1) * ‖q₀ 1 - q₀ 0‖ ^ 2 = 0 := by linear_combination hq2 - t * hq1
    rcases mul_eq_zero.mp hquad with h | h
    · rcases mul_eq_zero.mp h with h0 | h1
      · exact ht0 h0
      · exact ht1 (sub_eq_zero.mp h1)
    · exact ne_of_gt hpos h
  by_cases hk3 : k = 3
  · subst hk3; exact hcase m q hm hcc hk hne
  let τ : Fin 4 ≃ Fin 4 := Equiv.swap k 3
  have hcc' : IsCentralConfiguration (m ∘ τ) (q ∘ τ) := (cc_comp_equiv hm τ).mpr hcc
  have harea_swap : ∀ i : Fin 4, area (q ∘ τ) i = -area q (τ i) := by
    intro i
    rcases fin4_eq_cases k with rfl | rfl | rfl | rfl
    · rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
        (simp only [τ, Function.comp_apply, Equiv.swap_apply_def, Fin.isValue, Fin.reduceEq,
          ite_true, ite_false, area_zero, area_one, area_two, area_three, triArea, cross,
          Complex.sub_re, Complex.sub_im]; ring)
    · rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
        (simp only [τ, Function.comp_apply, Equiv.swap_apply_def, Fin.isValue, Fin.reduceEq,
          ite_true, ite_false, area_zero, area_one, area_two, area_three, triArea, cross,
          Complex.sub_re, Complex.sub_im]; ring)
    · rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
        (simp only [τ, Function.comp_apply, Equiv.swap_apply_def, Fin.isValue, Fin.reduceEq,
          ite_true, ite_false, area_zero, area_one, area_two, area_three, triArea, cross,
          Complex.sub_re, Complex.sub_im] <;> ring)
    · exact absurd rfl hk3
  have ha3' : area (q ∘ τ) 3 = 0 := by
    rw [harea_swap 3]; simp [τ, hk]
  have hne' : ∃ i : Fin 4, area (q ∘ τ) i ≠ 0 := by
    rcases hne with ⟨j, hj⟩
    refine ⟨τ.symm j, ?_⟩
    rw [harea_swap (τ.symm j), τ.apply_symm_apply]
    exact neg_ne_zero.mpr hj
  exact hcase (m ∘ τ) (q ∘ τ) (fun i => hm (τ i)) hcc' ha3' hne'
lemma dziobek_convex {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q) :
    ∃ σ : ℝ, σ < 0 ∧ ∀ i j : Fin 4, i ≠ j →
      m i * m j * (sEdge q i j - lam' m q) = σ * area q i * area q j := by
  have hA : ∀ i : Fin 4, area q i ≠ 0 := by
    have ha := (convexInOrder_iff_areas q).mp hq
    intro i; fin_cases i
    · exact ne_of_gt ha.1
    · exact ne_of_lt ha.2.1
    · exact ne_of_gt ha.2.2.1
    · exact ne_of_lt ha.2.2.2
  have ⟨σ, hσ⟩ := selfStress_unique hA
    (fun i j => m i * m j * (sEdge q i j - lam' m q))
    (fun i j => by rw [sEdge_symm]; ring)
    (cc_equil hm hcc)
  refine ⟨σ, ?_, hσ⟩
  by_contra hge
  push Not at hge
  have ha := (convexInOrder_iff_areas q).mp hq
  have hdiag_le : ∀ (i j : Fin 4), (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) →
      lam' m q ≤ sEdge q i j := by
    intro i j hij
    have hpos : 0 ≤ σ * area q i * area q j := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mul_nonneg (mul_nonneg hge ha.1.le) ha.2.2.1.le
      · have : 0 < area q 1 * area q 3 := mul_pos_of_neg_of_neg ha.2.1 ha.2.2.2
        linarith [mul_nonneg hge this.le]
    have hne : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have h1 := hσ i j hne
    have hmi : 0 < m i * m j := mul_pos (hm i) (hm j)
    nlinarith
  have hside_le : ∀ (i j : Fin 4), (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) →
      sEdge q i j ≤ lam' m q := by
    intro i j hij
    have hneg : σ * area q i * area q j ≤ 0 := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have : area q 0 * area q 1 < 0 := mul_neg_of_pos_of_neg ha.1 ha.2.1
        nlinarith
      · have : area q 2 * area q 3 < 0 := mul_neg_of_pos_of_neg ha.2.2.1 ha.2.2.2
        nlinarith
    have hne : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have h1 := hσ i j hne
    have hmi : 0 < m i * m j := mul_pos (hm i) (hm j)
    nlinarith
  have hle_of_s : ∀ {i j k l : Fin 4}, i ≠ j → k ≠ l → sEdge q i j ≤ sEdge q k l →
      ‖q l - q k‖ ≤ ‖q j - q i‖ := by
    intro i j k l hij hkl hs
    have h1 : 0 < ‖q j - q i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hij (hcc.1 h).symm)
    have h2 : 0 < ‖q l - q k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hkl (hcc.1 h).symm)
    unfold sEdge at hs
    have hcube : ‖q l - q k‖ ^ 3 ≤ ‖q j - q i‖ ^ 3 :=
      (inv_le_inv₀ (pow_pos h1 3) (pow_pos h2 3)).mp hs
    by_contra hgt; push Not at hgt
    have := lt_of_cube_lt h1.le h2.le
    have h3 : ‖q j - q i‖ ^ 3 < ‖q l - q k‖ ^ 3 := by
      have : 0 < (‖q l - q k‖ - ‖q j - q i‖) *
          (‖q l - q k‖ ^ 2 + ‖q l - q k‖ * ‖q j - q i‖ + ‖q j - q i‖ ^ 2) :=
        mul_pos (by linarith) (by positivity)
      linarith
    linarith
  have h1 : ‖q 2 - q 0‖ ≤ ‖q 1 - q 0‖ :=
    hle_of_s (by decide) (by decide) ((hside_le 0 1 (Or.inl ⟨rfl, rfl⟩)).trans (hdiag_le 0 2 (Or.inl ⟨rfl, rfl⟩)))
  have h2 : ‖q 3 - q 1‖ ≤ ‖q 3 - q 2‖ :=
    hle_of_s (by decide) (by decide) ((hside_le 2 3 (Or.inr ⟨rfl, rfl⟩)).trans (hdiag_le 1 3 (Or.inr ⟨rfl, rfl⟩)))
  linarith [convex_diag_sum_gt_side_sum hq]
lemma convex_cc_signs {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q) :
    (∀ e : Fin 6, e.val < 4 → lam' m q < sEdge q (eFst e) (eSnd e)) ∧
    (∀ e : Fin 6, 4 ≤ e.val → sEdge q (eFst e) (eSnd e) < lam' m q) := by
  rcases dziobek_convex hm hcc hq with ⟨σ, hσ, hdz⟩
  have ha := (convexInOrder_iff_areas q).mp hq
  constructor
  · intro e he
    have h1 := hdz (eFst e) (eSnd e) (eFst_ne_eSnd e)
    have hmpos : 0 < m (eFst e) * m (eSnd e) := mul_pos (hm _) (hm _)
    have hprod : 0 < σ * area q (eFst e) * area q (eSnd e) := by
      fin_cases e
      · change 0 < σ * area q 0 * area q 1
        have : area q 0 * area q 1 < 0 := mul_neg_of_pos_of_neg ha.1 ha.2.1; nlinarith
      · change 0 < σ * area q 1 * area q 2
        have : area q 1 * area q 2 < 0 := mul_neg_of_neg_of_pos ha.2.1 ha.2.2.1; nlinarith
      · change 0 < σ * area q 2 * area q 3
        have : area q 2 * area q 3 < 0 := mul_neg_of_pos_of_neg ha.2.2.1 ha.2.2.2; nlinarith
      · change 0 < σ * area q 0 * area q 3
        have : area q 0 * area q 3 < 0 := mul_neg_of_pos_of_neg ha.1 ha.2.2.2; nlinarith
      · simp at he
      · simp at he
    nlinarith
  · intro e he
    have h1 := hdz (eFst e) (eSnd e) (eFst_ne_eSnd e)
    have hmpos : 0 < m (eFst e) * m (eSnd e) := mul_pos (hm _) (hm _)
    have hprod : σ * area q (eFst e) * area q (eSnd e) < 0 := by
      fin_cases e
      · simp at he
      · simp at he
      · simp at he
      · simp at he
      · change σ * area q 0 * area q 2 < 0
        have : 0 < area q 0 * area q 2 := mul_pos ha.1 ha.2.2.1; nlinarith
      · change σ * area q 1 * area q 3 < 0
        have : 0 < area q 1 * area q 3 := mul_pos_of_neg_of_neg ha.2.1 ha.2.2.2
        nlinarith
    nlinarith
lemma convex_cc_side_lt_diag {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q)
    (es ed : Fin 6) (hes : es.val < 4) (hed : 4 ≤ ed.val) :
    ‖q (eSnd es) - q (eFst es)‖ < ‖q (eSnd ed) - q (eFst ed)‖ := by
  have hsg := convex_cc_signs hm hcc hq
  have hs : sEdge q (eFst ed) (eSnd ed) < sEdge q (eFst es) (eSnd es) :=
    (hsg.2 ed hed).trans (hsg.1 es hes)
  have h1 : 0 < ‖q (eSnd es) - q (eFst es)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h =>
    eFst_ne_eSnd es (hcc.1 h).symm)
  have h2 : 0 < ‖q (eSnd ed) - q (eFst ed)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h =>
    eFst_ne_eSnd ed (hcc.1 h).symm)
  unfold sEdge at hs
  exact lt_of_cube_lt h1.le h2.le ((inv_lt_inv₀ (pow_pos h2 3) (pow_pos h1 3)).mp hs)
def stdSquare : Fin 4 → ℂ := ![0, 1, 1 + Complex.I, Complex.I]
lemma stdSquare_convexInOrder : ConvexInOrder stdSquare := by
  rw [convexInOrder_iff_areas]
  simp only [area_zero, area_one, area_two, area_three, triArea, cross, stdSquare,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Complex.sub_re, Complex.sub_im, Complex.zero_re,
    Complex.zero_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  norm_num
lemma stdSquare_isCC : IsCentralConfiguration (fun _ => 1) stdSquare := by
  have hinj : Function.Injective stdSquare := convexInOrder_injective stdSquare_convexInOrder
  refine cc_of_equil (fun _ => one_pos) hinj (lp := (1 + (sqrt 2 ^ 3)⁻¹) / 2) fun i => ?_
  have h01 : ‖stdSquare 1 - stdSquare 0‖ = 1 := by simp [stdSquare]
  have h12 : ‖stdSquare 2 - stdSquare 1‖ = 1 := by simp [stdSquare]
  have h23 : ‖stdSquare 3 - stdSquare 2‖ = 1 := by simp [stdSquare]
  have h03 : ‖stdSquare 3 - stdSquare 0‖ = 1 := by simp [stdSquare]
  have h02 : ‖stdSquare 2 - stdSquare 0‖ = sqrt 2 := by
    rw [show stdSquare 2 - stdSquare 0 = 1 + Complex.I by simp [stdSquare]]
    rw [Complex.norm_def, Complex.normSq_apply]; simp; norm_num
  have h13 : ‖stdSquare 3 - stdSquare 1‖ = sqrt 2 := by
    rw [show stdSquare 3 - stdSquare 1 = -1 + Complex.I by simp [stdSquare]; ring]
    rw [Complex.norm_def, Complex.normSq_apply]; simp; norm_num
  have hs01 : sEdge stdSquare 0 1 = 1 := by simp [sEdge, h01]
  have hs12 : sEdge stdSquare 1 2 = 1 := by simp [sEdge, h12]
  have hs23 : sEdge stdSquare 2 3 = 1 := by simp [sEdge, h23]
  have hs03 : sEdge stdSquare 0 3 = 1 := by simp [sEdge, h03]
  have hs02 : sEdge stdSquare 0 2 = (sqrt 2 ^ 3)⁻¹ := by simp [sEdge, h02]
  have hs13 : sEdge stdSquare 1 3 = (sqrt 2 ^ 3)⁻¹ := by simp [sEdge, h13]
  have e0 : (univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
  have e1 : (univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
  have e2 : (univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
  have e3 : (univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
  · rw [e0]; simp only [Finset.sum_insert, mem_insert, mem_singleton, Fin.isValue, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton, one_mul, hs01, hs02, hs03]
    apply Complex.ext <;> simp [stdSquare, Complex.real_smul] <;> ring
  · rw [e1]; simp only [Finset.sum_insert, mem_insert, mem_singleton, Fin.isValue, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton, one_mul, sEdge_symm stdSquare 1 0,
      hs01, hs12, hs13]
    apply Complex.ext <;> simp [stdSquare, Complex.real_smul] <;> ring
  · rw [e2]; simp only [Finset.sum_insert, mem_insert, mem_singleton, Fin.isValue, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton, one_mul, sEdge_symm stdSquare 2 0,
      sEdge_symm stdSquare 2 1, hs02, hs12, hs23]
    apply Complex.ext <;> simp [stdSquare, Complex.real_smul] <;> ring
  · rw [e3]; simp only [Finset.sum_insert, mem_insert, mem_singleton, Fin.isValue, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton, one_mul, sEdge_symm stdSquare 3 0,
      sEdge_symm stdSquare 3 1, sEdge_symm stdSquare 3 2, hs03, hs13, hs23]
    apply Complex.ext <;> simp [stdSquare, Complex.real_smul] <;> ring
private lemma afs_core_ineq {u s : ℝ} (hu0 : 0 < u) (hu1 : u < 1 / 2)
    (hs0 : 0 < s) (hs1 : s < u * (2 - u)) :
    2 * u - 1 < u * (sqrt (u ^ 2 + s) ^ 3)⁻¹ -
      (1 - u) * (sqrt ((1 - u) ^ 2 + s) ^ 3)⁻¹ := by
  let g : ℝ → ℝ := fun t =>
    u * (u ^ 2 + t) ^ (-(3 / 2 : ℝ)) - (1 - u) * ((1 - u) ^ 2 + t) ^ (-(3 / 2 : ℝ))
  have hsq : ∀ {x : ℝ}, 0 < x → (sqrt x ^ 3)⁻¹ = x ^ (-(3 / 2 : ℝ)) := by
    intro x hx
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_neg hx.le]
    norm_num
  have hderiv : ∀ t ∈ Set.Icc s (u * (2 - u)),
      HasDerivAt g (-(3 / 2 : ℝ) * (u * (u ^ 2 + t) ^ (-(5 / 2 : ℝ)) -
        (1 - u) * ((1 - u) ^ 2 + t) ^ (-(5 / 2 : ℝ)))) t := by
    intro t ht
    have h1 : 0 < u ^ 2 + t := by nlinarith [ht.1]
    have h2 : 0 < (1 - u) ^ 2 + t := by nlinarith [ht.1]
    have hd1 := ((hasDerivAt_id t).const_add (u ^ 2)).rpow_const (p := -(3 / 2 : ℝ))
      (Or.inl (ne_of_gt h1))
    have hd2 := ((hasDerivAt_id t).const_add ((1 - u) ^ 2)).rpow_const (p := -(3 / 2 : ℝ))
      (Or.inl (ne_of_gt h2))
    have hcomb := (hd1.const_mul u).sub (hd2.const_mul (1 - u))
    have hderiv_eq :
        u * (1 * -(3 / 2 : ℝ) * (u ^ 2 + t) ^ (-(3 / 2 : ℝ) - 1)) -
        (1 - u) * (1 * -(3 / 2 : ℝ) * ((1 - u) ^ 2 + t) ^ (-(3 / 2 : ℝ) - 1)) =
        -(3 / 2 : ℝ) * (u * (u ^ 2 + t) ^ (-(5 / 2 : ℝ)) -
          (1 - u) * ((1 - u) ^ 2 + t) ^ (-(5 / 2 : ℝ))) := by
      have h52 : -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) := by norm_num
      rw [h52]; ring
    exact hcomb.congr_deriv hderiv_eq
  have hderiv_neg : ∀ t ∈ Set.Icc s (u * (2 - u)),
      -(3 / 2 : ℝ) * (u * (u ^ 2 + t) ^ (-(5 / 2 : ℝ)) -
        (1 - u) * ((1 - u) ^ 2 + t) ^ (-(5 / 2 : ℝ))) < 0 := by
    intro t ht
    have h1 : 0 < u ^ 2 + t := by nlinarith [ht.1]
    have h2 : 0 < (1 - u) ^ 2 + t := by nlinarith [ht.1]
    have hratio : 1 / (2 * u) ≤ ((1 - u) ^ 2 + t) / (u ^ 2 + t) := by
      rw [div_le_div_iff₀ (by positivity) h1]
      nlinarith [ht.2]
    have hpoly : 32 * u ^ 3 * (1 - u) ^ 2 < 1 := by
      have hid : 32 * u ^ 3 * (1 - u) ^ 2 = (2 * u) * (4 * u * (1 - u)) ^ 2 := by ring
      have h4 : 4 * u * (1 - u) < 1 := by nlinarith [sq_pos_of_pos (show 0 < 1 - 2 * u by linarith)]
      have h4pos : 0 < 4 * u * (1 - u) := by nlinarith
      have h4sq : (4 * u * (1 - u)) ^ 2 < 1 := by nlinarith
      rw [hid]; nlinarith
    have hpow5 : ((1 - u) / u) ^ 2 < (((1 - u) ^ 2 + t) / (u ^ 2 + t)) ^ 5 := by
      have h5 : ((1 - u) / u) ^ 2 < (1 / (2 * u)) ^ 5 := by
        rw [div_pow, div_pow, one_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
        have heq : (1 - u) ^ 2 * (2 * u) ^ 5 = (32 * u ^ 3 * (1 - u) ^ 2) * u ^ 2 := by ring
        rw [heq]; nlinarith [sq_pos_of_pos hu0]
      exact h5.trans_le (pow_le_pow_left₀ (by positivity) hratio 5)
    have hsq5 : ∀ {x : ℝ}, 0 < x → x ^ (-(5 / 2 : ℝ)) = (sqrt x ^ 5)⁻¹ := fun hx => by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_neg hx.le]
      norm_num
    have hcmp : (1 - u) * ((1 - u) ^ 2 + t) ^ (-(5 / 2 : ℝ)) < u * (u ^ 2 + t) ^ (-(5 / 2 : ℝ)) := by
      rw [hsq5 h1, hsq5 h2]
      have hs1p : 0 < sqrt (u ^ 2 + t) ^ 5 := pow_pos (Real.sqrt_pos.mpr h1) 5
      have hs2p : 0 < sqrt ((1 - u) ^ 2 + t) ^ 5 := pow_pos (Real.sqrt_pos.mpr h2) 5
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_lt_div_iff₀ hs2p hs1p]
      have hsq_lt : ((1 - u) * sqrt (u ^ 2 + t) ^ 5) ^ 2 <
          (u * sqrt ((1 - u) ^ 2 + t) ^ 5) ^ 2 := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 5 2, pow_mul, pow_mul,
          Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]
        rw [div_pow, div_pow, div_lt_div_iff₀ (sq_pos_of_pos hu0) (pow_pos h1 5)] at hpow5
        linarith
      nlinarith [mul_pos (show 0 < 1 - u by linarith) hs1p, mul_pos hu0 hs2p]
    linarith
  have hanti : g (u * (2 - u)) < g s := by
    have hmvt := exists_hasDerivAt_eq_slope g _ hs1
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩)
    rcases hmvt with ⟨c, hc, hce⟩
    have hneg := hderiv_neg c ⟨hc.1.le, hc.2.le⟩
    rw [hce, div_lt_iff₀ (sub_pos.mpr hs1), zero_mul, sub_lt_zero] at hneg
    exact hneg
  have hend : 2 * u - 1 < g (u * (2 - u)) := by
    dsimp only [g]
    have ha : u ^ 2 + u * (2 - u) = 2 * u := by ring
    have hb : (1 - u) ^ 2 + u * (2 - u) = 1 := by ring
    rw [ha, hb, Real.one_rpow, mul_one]
    have hgt1 : 1 < (2 * u) ^ (-(3 / 2 : ℝ)) := by
      have h2u : 2 * u < 1 := by linarith
      rw [Real.rpow_neg (by positivity), one_lt_inv₀ (Real.rpow_pos_of_pos (by positivity) _)]
      exact Real.rpow_lt_one (by positivity) h2u (by norm_num)
    nlinarith
  have hgs : g s = u * (sqrt (u ^ 2 + s) ^ 3)⁻¹ -
      (1 - u) * (sqrt ((1 - u) ^ 2 + s) ^ 3)⁻¹ := by
    dsimp only [g]
    rw [hsq (by nlinarith : 0 < u ^ 2 + s), hsq (by nlinarith : 0 < (1 - u) ^ 2 + s)]
  linarith
lemma equal_opposite_mass_areas_eq {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q) (hm02 : m 0 = m 2) :
    area q 0 = area q 2 := by
  have hnot_gt : ∀ (m₀ : Fin 4 → ℝ) (q₀ : Fin 4 → ℂ), (∀ i, 0 < m₀ i) →
      IsCentralConfiguration m₀ q₀ → ConvexInOrder q₀ → m₀ 0 = m₀ 2 →
      area q₀ 2 < area q₀ 0 → False := by
    intro m₀ q₀ hm₀ hcc₀ hq₀ hm02₀ hlt
    have hq02 : q₀ 2 - q₀ 0 ≠ 0 := sub_ne_zero.mpr fun h =>
      absurd (hcc₀.1 h) (by decide)
    let a : ℂ := (q₀ 2 - q₀ 0)⁻¹
    let b : ℂ := -a * diagCross q₀
    let p : Fin 4 → ℂ := fun k => a * q₀ k + b
    have ha_ne : a ≠ 0 := inv_ne_zero hq02
    have hcc_p : IsCentralConfiguration m₀ p := (cc_sim hm₀ a b ha_ne).mpr hcc₀
    have hq_p : ConvexInOrder p := (convexInOrder_sim a b ha_ne).mpr hq₀
    have hAp : ∀ i, area p i = ‖a‖ ^ 2 * area q₀ i := fun i => area_sim q₀ a b i
    have hapos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha_ne)
    have hAp_signs := (convexInOrder_iff_areas p).mp hq_p
    have hlt_p : area p 2 < area p 0 := by rw [hAp 2, hAp 0]; nlinarith
    have hSp : 0 < area p 0 + area p 2 := by linarith [hAp_signs.1, hAp_signs.2.2.1]
    set u : ℝ := area p 2 / (area p 0 + area p 2)
    have hu0 : 0 < u := div_pos hAp_signs.2.2.1 hSp
    have hu1 : u < 1 / 2 := by
      dsimp only [u]; rw [div_lt_div_iff₀ hSp (by norm_num : (0 : ℝ) < 2)]; linarith
    have hp02 : p 2 - p 0 = 1 := by
      dsimp only [p, a, b]; field_simp; ring
    have hO_p : diagCross p = 0 := by
      unfold diagCross
      have hsumA : area p 0 + area p 2 = ‖a‖ ^ 2 * (area q₀ 0 + area q₀ 2) := by
        rw [hAp 0, hAp 2]; ring
      have hneS : area q₀ 0 + area q₀ 2 ≠ 0 := by
        have := (convexInOrder_iff_areas q₀).mp hq₀; linarith [this.1, this.2.2.1]
      have ha2 : ‖a‖ ^ 2 ≠ 0 := ne_of_gt hapos
      rw [hsumA, hAp 0, hAp 2]
      dsimp only [p, b, diagCross]
      simp only [Complex.real_smul]
      push_cast
      have hneS_c : ((area q₀ 0 : ℂ) + (area q₀ 2 : ℂ)) ≠ 0 := by exact_mod_cast hneS
      have ha2_c : ((‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha2
      field_simp [hneS_c, ha2_c]
      ring
    have hp0 : p 0 = (-u : ℂ) := by
      have h0 : area p 0 • p 0 + area p 2 • p 2 = 0 := by
        have h := hO_p; unfold diagCross at h
        exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero (ne_of_gt hSp))
      have hp2 : p 2 = p 0 + 1 := by linear_combination hp02
      rw [hp2] at h0
      have hS0 : area p 0 + area p 2 ≠ 0 := ne_of_gt hSp
      apply Complex.ext
      · have hr := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.zero_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re,
          Complex.neg_re] at hr ⊢
        dsimp only [u]; field_simp at hr ⊢; linarith
      · have hi := congrArg Complex.im h0
        simp only [Complex.add_im, Complex.zero_im, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.one_im,
          Complex.neg_im] at hi ⊢
        nlinarith
    have hp2 : p 2 = ((1 - u : ℝ) : ℂ) := by
      have : p 2 = p 0 + 1 := by linear_combination hp02
      rw [this, hp0]; push_cast; ring
    have h13_bal : (-area p 1) • p 1 + (-area p 3) • p 3 = 0 := by
      have h := hO_p; rw [diagCross_eq_other] at h
      have hS' : (-area p 1) + (-area p 3) ≠ 0 := by linarith [hAp_signs.2.1, hAp_signs.2.2.2]
      exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero hS')
    have h13_re : (-area p 1) * (p 1).re + (-area p 3) * (p 3).re = 0 := by
      have hr := congrArg Complex.re h13_bal
      simpa only [Complex.add_re, Complex.zero_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hr
    have hex_j : ∃ j : Fin 4, (j = 1 ∨ j = 3) ∧ (p j).re ≤ 0 := by
      by_cases h1 : (p 1).re ≤ 0
      · exact ⟨1, Or.inl rfl, h1⟩
      · push Not at h1
        refine ⟨3, Or.inr rfl, ?_⟩
        nlinarith [hAp_signs.2.1, hAp_signs.2.2.2]
    rcases hex_j with ⟨j, hj13, hjre⟩
    rcases dziobek_convex hm₀ hcc_p hq_p with ⟨σ, hσ, hdz⟩
    have h0j_ne : (0 : Fin 4) ≠ j := by rcases hj13 with rfl | rfl <;> decide
    have h2j_ne : (2 : Fin 4) ≠ j := by rcases hj13 with rfl | rfl <;> decide
    have hd0j := hdz 0 j h0j_ne
    have hd2j := hdz 2 j h2j_ne
    have hdz_comb : (1 - u) * (sEdge p 2 j - lam' m₀ p) = u * (sEdge p 0 j - lam' m₀ p) := by
      have hmj : m₀ 0 * m₀ j ≠ 0 := mul_ne_zero (ne_of_gt (hm₀ 0)) (ne_of_gt (hm₀ j))
      have hAj : area p j ≠ 0 := by
        rcases hj13 with rfl | rfl
        · exact ne_of_lt hAp_signs.2.1
        · exact ne_of_lt hAp_signs.2.2.2
      have h1 : area p 2 * (m₀ 0 * m₀ j * (sEdge p 0 j - lam' m₀ p)) =
          area p 0 * (m₀ 2 * m₀ j * (sEdge p 2 j - lam' m₀ p)) := by
        rw [hd0j, hd2j]; ring
      rw [← hm02₀] at h1
      have h2 : area p 2 * (sEdge p 0 j - lam' m₀ p) = area p 0 * (sEdge p 2 j - lam' m₀ p) := by
        have h3 : (m₀ 0 * m₀ j) * (area p 2 * (sEdge p 0 j - lam' m₀ p) -
            area p 0 * (sEdge p 2 j - lam' m₀ p)) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hmj)
      have h1u : 1 - u = area p 0 / (area p 0 + area p 2) := by
        dsimp only [u]; field_simp [ne_of_gt hSp]; ring
      rw [h1u]; dsimp only [u]; field_simp [ne_of_gt hSp]; linarith
    have hs02_eq : sEdge p 0 2 = 1 := by unfold sEdge; rw [hp02, norm_one]; norm_num
    have hlam_gt : 1 < lam' m₀ p := by
      have hsg := (convex_cc_signs hm₀ hcc_p hq_p).2 4 (by decide)
      change sEdge p 0 2 < lam' m₀ p at hsg
      rwa [hs02_eq] at hsg
    have hdz_ineq : u * sEdge p 0 j - (1 - u) * sEdge p 2 j < 2 * u - 1 := by
      nlinarith
    have hside2j : ‖p j - p 2‖ < 1 := by
      have h1 : ‖p 2 - p 0‖ = 1 := by rw [hp02, norm_one]
      rcases hj13 with rfl | rfl
      · have := convex_cc_side_lt_diag hm₀ hcc_p hq_p 1 4 (by decide) (by decide)
        change ‖p 2 - p 1‖ < ‖p 2 - p 0‖ at this
        rw [norm_sub_rev, h1] at this; exact this
      · have := convex_cc_side_lt_diag hm₀ hcc_p hq_p 2 4 (by decide) (by decide)
        change ‖p 3 - p 2‖ < ‖p 2 - p 0‖ at this
        rwa [h1] at this
    set x : ℝ := -(p j).re
    set y : ℝ := (p j).im
    have hx0 : 0 ≤ x := by dsimp only [x]; linarith
    have hy_ne : y ≠ 0 := by
      intro hy0
      have hcr : cross (p 2 - p 0) (p j - p 0) = 0 := by
        rw [hp02, hp0]; unfold cross
        simp only [Complex.one_re, Complex.one_im, Complex.sub_re, Complex.sub_im,
          Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
        dsimp only [y] at hy0; linarith
      rcases hj13 with rfl | rfl
      · have hA3 := hAp_signs.2.2.2
        have : cross (p 2 - p 0) (p 1 - p 0) = 2 * area p 3 := by
          simp only [area_three, triArea, cross, Complex.sub_re, Complex.sub_im]; ring
        linarith
      · have hA1 := hAp_signs.2.1
        have : cross (p 2 - p 0) (p 3 - p 0) = -2 * area p 1 := by
          simp only [area_one, triArea, cross, Complex.sub_re, Complex.sub_im]; ring
        linarith
    have hs0 : 0 < y ^ 2 := sq_pos_of_ne_zero hy_ne
    have hnorm2j_sq : ‖p j - p 2‖ ^ 2 = ((1 - u) + x) ^ 2 + y ^ 2 := by
      rw [← normSqC_eq_sq_norm, hp2]
      simp only [normSqC, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        sub_zero]
      dsimp only [x, y]; ring
    have hnorm0j_sq : ‖p j - p 0‖ ^ 2 = (u - x) ^ 2 + y ^ 2 := by
      rw [← normSqC_eq_sq_norm, hp0]
      simp only [normSqC, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, neg_zero, sub_zero]
      dsimp only [x, y]; ring
    have hlt1_sq : ((1 - u) + x) ^ 2 + y ^ 2 < 1 := by
      rw [← hnorm2j_sq]; nlinarith only [hside2j, norm_nonneg (p j - p 2)]
    have hxu : x < u := by nlinarith only [hu0, hu1, hx0, hs0, hlt1_sq]
    have hs1 : y ^ 2 < u * (2 - u) := by nlinarith only [hu0, hu1, hx0, hlt1_sq]
    have ha_le : ‖p j - p 0‖ ≤ sqrt (u ^ 2 + y ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (by rw [hnorm0j_sq]; nlinarith only [hu0, hx0, hxu])
    have hb_ge : sqrt ((1 - u) ^ 2 + y ^ 2) ≤ ‖p j - p 2‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (by rw [hnorm2j_sq]; nlinarith only [hu1, hx0])
    have ha_pos : 0 < ‖p j - p 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h =>
      h0j_ne (hcc_p.1 h).symm)
    have hsq_b_pos : 0 < sqrt ((1 - u) ^ 2 + y ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith only [hs0, sq_nonneg (1 - u)])
    have hs0j_ge : (sqrt (u ^ 2 + y ^ 2) ^ 3)⁻¹ ≤ sEdge p 0 j := by
      unfold sEdge
      exact inv_anti₀ (pow_pos ha_pos 3) (pow_le_pow_left₀ ha_pos.le ha_le 3)
    have hs2j_le : sEdge p 2 j ≤ (sqrt ((1 - u) ^ 2 + y ^ 2) ^ 3)⁻¹ := by
      unfold sEdge
      exact inv_anti₀ (pow_pos hsq_b_pos 3) (pow_le_pow_left₀ hsq_b_pos.le hb_ge 3)
    have hcore := afs_core_ineq hu0 hu1 hs0 hs1
    nlinarith only [hu0, hu1, hdz_ineq, hs0j_ge, hs2j_le, hcore]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  ·
    let τ : Fin 4 ≃ Fin 4 := Equiv.swap 0 2
    let q' : Fin 4 → ℂ := fun k => star (q (τ k))
    have hm' : m ∘ τ = m := by
      funext i; rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
        simp [τ, hm02, Equiv.swap_apply_def]
    have hcc' : IsCentralConfiguration m q' := by
      have h1 := (cc_comp_equiv hm τ).mpr hcc
      rw [hm'] at h1
      exact (cc_conj hm).mpr h1
    have hA' : ∀ i, area q' i = area q (τ i) := by
      intro i
      dsimp only [q']
      rw [area_conj]
      rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
        (simp only [τ, Equiv.swap_apply_def, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
           area_zero, area_one, area_two, area_three, triArea, cross,
           Complex.sub_re, Complex.sub_im]; ring)
    have hq' : ConvexInOrder q' := by
      rw [convexInOrder_iff_areas] at hq ⊢
      rw [hA' 0, hA' 1, hA' 2, hA' 3]
      simp only [τ, Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_def,
        Fin.isValue, Fin.reduceEq, ite_false]
      exact ⟨hq.2.2.1, hq.2.1, hq.1, hq.2.2.2⟩
    have hgt' : area q' 2 < area q' 0 := by
      rw [hA' 2, hA' 0]; simp only [τ, Equiv.swap_apply_left, Equiv.swap_apply_right]; exact hlt
    exact hnot_gt m q' hm hcc' hq' hm02 hgt'
  · exact hnot_gt m q hm hcc hq hm02 hgt
lemma equal_mass_convex_cc_equiv_square {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration (fun _ => 1) q) (hq : ConvexInOrder q) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ i : Fin 4, q i = a * stdSquare i + b := by
  have hm : ∀ i : Fin 4, 0 < (1 : ℝ) := fun _ => one_pos
  have hA02 : area q 0 = area q 2 := equal_opposite_mass_areas_eq hm hcc hq rfl
  let cyc : Fin 4 ≃ Fin 4 := Equiv.addRight (1 : Fin 4)
  have hA13 : area q 1 = area q 3 := by
    let q' : Fin 4 → ℂ := fun k => q (cyc k)
    have hcc' : IsCentralConfiguration (fun _ => 1) q' :=
      (cc_comp_equiv hm cyc).mpr hcc
    have hA' : ∀ i, area q' i = -area q (cyc i) := by
      intro i
      dsimp only [q']
      have h01 : (0 + 1 : Fin 4) = 1 := rfl
      have h11 : (1 + 1 : Fin 4) = 2 := rfl
      have h21 : (2 + 1 : Fin 4) = 3 := rfl
      have h31 : (3 + 1 : Fin 4) = 0 := rfl
      rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
        (simp only [cyc, Equiv.coe_addRight, h01, h11, h21, h31,
           area_zero, area_one, area_two, area_three,
           triArea, cross, Complex.sub_re, Complex.sub_im] <;> ring)
    have hq' : ConvexInOrder q' := by
      rw [convexInOrder_iff_areas] at hq ⊢
      rw [hA' 0, hA' 1, hA' 2, hA' 3]
      change 0 < -area q 1 ∧ -area q 2 < 0 ∧ 0 < -area q 3 ∧ -area q 0 < 0
      exact ⟨by linarith [hq.2.1], by linarith [hq.2.2.1], by linarith [hq.2.2.2], by linarith [hq.1]⟩
    have h02' := equal_opposite_mass_areas_eq hm hcc' hq' rfl
    rw [hA' 0, hA' 2] at h02'
    change -area q 1 = -area q 3 at h02'
    linarith
  have ha := (convexInOrder_iff_areas q).mp hq
  have hsum := area_sum_zero q
  rw [Fin.sum_univ_four] at hsum
  have hA1 : area q 1 = -area q 0 := by linarith
  have hA3 : area q 3 = -area q 0 := by linarith
  rcases dziobek_convex hm hcc hq with ⟨σ, hσ, hdz⟩
  have hnorm_eq : ∀ {i j k l : Fin 4}, i ≠ j → k ≠ l →
      area q i * area q j = area q k * area q l → ‖q j - q i‖ = ‖q l - q k‖ := by
    intro i j k l hij hkl hAeq
    have h1 := hdz i j hij
    have h2 := hdz k l hkl
    have hs : sEdge q i j = sEdge q k l := by
      simp only [one_mul] at h1 h2; nlinarith
    unfold sEdge at hs
    exact eq_of_cube_eq (norm_nonneg _) (norm_nonneg _) (inv_injective hs)
  have hs01_12 : ‖q 1 - q 0‖ = ‖q 2 - q 1‖ :=
    hnorm_eq (by decide) (by decide) (by rw [hA02, hA1]; ring)
  have hs01_23 : ‖q 1 - q 0‖ = ‖q 3 - q 2‖ :=
    hnorm_eq (by decide) (by decide) (by rw [hA02, hA1, hA3])
  have hs01_03 : ‖q 1 - q 0‖ = ‖q 3 - q 0‖ :=
    hnorm_eq (by decide) (by decide) (by rw [hA1, hA3])
  have hd02_13 : ‖q 2 - q 0‖ = ‖q 3 - q 1‖ :=
    hnorm_eq (by decide) (by decide) (by rw [← hA02, hA1, hA3]; ring)
  have ha_ne : q 1 - q 0 ≠ 0 := sub_ne_zero.mpr fun h =>
    absurd (hcc.1 h) (by decide)
  refine ⟨q 1 - q 0, q 0, ha_ne, ?_⟩
  let invA : ℂ := (q 1 - q 0)⁻¹
  let p : Fin 4 → ℂ := fun k => invA * q k + (-invA * q 0)
  have hp0 : p 0 = 0 := by dsimp only [p]; ring
  have hp1 : p 1 = 1 := by
    dsimp only [p, invA]; rw [show (q 1 - q 0)⁻¹ * q 1 + -(q 1 - q 0)⁻¹ * q 0 =
      (q 1 - q 0)⁻¹ * (q 1 - q 0) by ring, inv_mul_cancel₀ ha_ne]
  have hnorm_p : ∀ i j : Fin 4, ‖p j - p i‖ = ‖q 1 - q 0‖⁻¹ * ‖q j - q i‖ := fun i j => by
    dsimp only [p, invA]
    rw [show (q 1 - q 0)⁻¹ * q j + -(q 1 - q 0)⁻¹ * q 0 -
      ((q 1 - q 0)⁻¹ * q i + -(q 1 - q 0)⁻¹ * q 0) = (q 1 - q 0)⁻¹ * (q j - q i) by ring,
      norm_mul, norm_inv]
  have hp12 : ‖p 2 - 1‖ = 1 := by
    rw [← hp1, hnorm_p, ← hs01_12, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha_ne)]
  have hp03 : ‖p 3‖ = 1 := by
    have : p 3 = p 3 - p 0 := by rw [hp0, sub_zero]
    rw [this, hnorm_p, ← hs01_03, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha_ne)]
  have hp23 : ‖p 3 - p 2‖ = 1 := by
    rw [hnorm_p, ← hs01_23, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha_ne)]
  have hpd : ‖p 2‖ = ‖p 3 - 1‖ := by
    have h1 : p 2 = p 2 - p 0 := by rw [hp0, sub_zero]
    rw [h1, ← hp1, hnorm_p, hnorm_p, hd02_13]
  have hp_conv : ConvexInOrder p := (convexInOrder_sim invA (-invA * q 0) (inv_ne_zero ha_ne)).mpr hq
  have hp_par : p 2 = 1 + p 3 := by
    have hw := area_weighted_sum_zero p
    rw [Fin.sum_univ_four] at hw
    have hAp := fun i => area_sim q invA (-invA * q 0) i
    rw [hAp 0, hAp 1, hAp 2, hAp 3, hA02, hA1, hA3, hp0, hp1] at hw
    have hcoeff_pos : 0 < ‖invA‖ ^ 2 * area q 0 :=
      mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (inv_ne_zero ha_ne))) ha.1
    apply Complex.ext
    · have hr := congrArg Complex.re hw
      simp only [Complex.add_re, Complex.zero_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re] at hr ⊢
      rw [← hA02] at hr
      nlinarith only [hr, hcoeff_pos]
    · have hi := congrArg Complex.im hw
      simp only [Complex.add_im, Complex.zero_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.one_im] at hi ⊢
      rw [← hA02] at hi
      nlinarith only [hi, hcoeff_pos]
  have hp3_re : (p 3).re = 0 := by
    have hsq : ‖p 2‖ ^ 2 = ‖p 3 - 1‖ ^ 2 := by rw [hpd]
    rw [hp_par, ← normSqC_eq_sq_norm, ← normSqC_eq_sq_norm] at hsq
    simp only [normSqC, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im] at hsq
    linarith
  have hp3_im : (p 3).im = 1 := by
    have hsq : ‖p 3‖ ^ 2 = 1 := by rw [hp03]; norm_num
    rw [← normSqC_eq_sq_norm] at hsq
    unfold normSqC at hsq
    rw [hp3_re] at hsq
    have hpos_im : 0 < (p 3).im := by
      have ha3 := ((convexInOrder_iff_areas p).mp hp_conv).2.2.1
      simp only [area_two, triArea, cross, hp0, hp1, sub_zero,
        Complex.one_re, Complex.one_im] at ha3
      linarith
    nlinarith
  have hp3 : p 3 = Complex.I := Complex.ext (by simp [hp3_re]) (by simp [hp3_im])
  have hp2 : p 2 = 1 + Complex.I := by rw [hp_par, hp3]
  intro i
  have hrec : q i = (q 1 - q 0) * p i + q 0 := by
    dsimp only [p, invA]
    have : (q 1 - q 0) * ((q 1 - q 0)⁻¹ * q i + -(q 1 - q 0)⁻¹ * q 0) + q 0 =
        ((q 1 - q 0) * (q 1 - q 0)⁻¹) * (q i - q 0) + q 0 := by ring
    rw [this, mul_inv_cancel₀ ha_ne, one_mul]; ring
  rw [hrec]
  fin_cases i <;> simp [stdSquare, hp0, hp1, hp2, hp3]
lemma fin6_eq_cases (e : Fin 6) :
    e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 := by
  fin_cases e <;> decide
noncomputable def rEdge (q : Fin 4 → ℂ) (e : Fin 6) : ℝ :=
  ‖q (eSnd e) - q (eFst e)‖
noncomputable def REdge (q : Fin 4 → ℂ) (e : Fin 6) : ℝ :=
  rEdge q e ^ 2
def nEdge (q : Fin 4 → ℂ) (e : Fin 6) : ℂ :=
  q (eFst e) + q (eSnd e)
noncomputable def tauEdge (q : Fin 4 → ℂ) (e : Fin 6) : ℝ :=
  area q (eFst e) * area q (eSnd e) * rEdge q e
noncomputable def drEdge (q : Fin 4 → ℂ) (e : Fin 6) (v : Fin 4 → ℂ) : ℝ :=
  dotC (q (eSnd e) - q (eFst e)) (v (eSnd e) - v (eFst e)) / rEdge q e
noncomputable def kappaEdge (m : Fin 4 → ℝ) (q : Fin 4 → ℂ) (e : Fin 6) : ℝ :=
  3 * m (eFst e) * m (eSnd e) * sEdge q (eFst e) (eSnd e)
noncomputable def omegaEdge (m : Fin 4 → ℝ) (q : Fin 4 → ℂ) (e : Fin 6) : ℝ :=
  m (eFst e) * m (eSnd e) * (sEdge q (eFst e) (eSnd e) - lam' m q)
noncomputable def dWeight (q : Fin 4 → ℂ) (t : ℝ) (e : Fin 6) : ℝ :=
  (1 / 3) * (t * rEdge q e ^ 3 - 1) * area q (eFst e) * area q (eSnd e) * REdge q e
noncomputable def quadK (m : Fin 4 → ℝ) (q : Fin 4 → ℂ) (v : Fin 4 → ℂ) : ℝ :=
  ∑ e : Fin 6, kappaEdge m q e * drEdge q e v ^ 2
noncomputable def quadQ (m : Fin 4 → ℝ) (q : Fin 4 → ℂ) (v : Fin 4 → ℂ) : ℝ :=
  quadK m q v - ∑ e : Fin 6, omegaEdge m q e * ‖v (eSnd e) - v (eFst e)‖ ^ 2
noncomputable def quadQB (m : Fin 4 → ℝ) (q : Fin 4 → ℂ) (u v : Fin 4 → ℂ) : ℝ :=
  ∑ e : Fin 6, (kappaEdge m q e * drEdge q e u * drEdge q e v -
    omegaEdge m q e * dotC (u (eSnd e) - u (eFst e)) (v (eSnd e) - v (eFst e)))
noncomputable def vecL (q : Fin 4 → ℂ) (v : Fin 4 → ℂ) : ℂ :=
  ∑ i : Fin 4, area q i • v i
lemma rEdge_pos_of_inj {q : Fin 4 → ℂ} (hinj : Function.Injective q) (e : Fin 6) :
    0 < rEdge q e :=
  norm_pos_iff.mpr (sub_ne_zero.mpr fun h => eFst_ne_eSnd e (hinj h).symm)
lemma rEdge_ne_zero_of_inj {q : Fin 4 → ℂ} (hinj : Function.Injective q) (e : Fin 6) :
    rEdge q e ≠ 0 :=
  ne_of_gt (rEdge_pos_of_inj hinj e)
lemma kappaEdge_pos {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hinj : Function.Injective q) (e : Fin 6) : 0 < kappaEdge m q e := by
  unfold kappaEdge sEdge
  have hr : 0 < ‖q (eSnd e) - q (eFst e)‖ := rEdge_pos_of_inj hinj e
  have hm1 := hm (eFst e); have hm2 := hm (eSnd e)
  positivity
lemma quadK_nonneg {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hinj : Function.Injective q) (v : Fin 4 → ℂ) : 0 ≤ quadK m q v := by
  unfold quadK
  exact Finset.sum_nonneg fun e _ => mul_nonneg (kappaEdge_pos hm hinj e).le (sq_nonneg _)
lemma quadQB_self (m : Fin 4 → ℝ) (q v : Fin 4 → ℂ) : quadQB m q v v = quadQ m q v := by
  unfold quadQB quadQ quadK
  rw [sum_sub_distrib]
  congr 1
  · refine sum_congr rfl fun e _ => by ring
  · refine sum_congr rfl fun e _ => by rw [dotC_self]
lemma quadQB_symm (m : Fin 4 → ℝ) (q u v : Fin 4 → ℂ) : quadQB m q u v = quadQB m q v u := by
  unfold quadQB
  refine sum_congr rfl fun e _ => by rw [dotC_comm]; ring
lemma drEdge_add (q : Fin 4 → ℂ) (e : Fin 6) (u v : Fin 4 → ℂ) :
    drEdge q e (fun i => u i + v i) = drEdge q e u + drEdge q e v := by
  unfold drEdge
  have h : u (eSnd e) + v (eSnd e) - (u (eFst e) + v (eFst e)) =
      (u (eSnd e) - u (eFst e)) + (v (eSnd e) - v (eFst e)) := by ring
  rw [h, dotC_add_right, add_div]
lemma drEdge_sub (q : Fin 4 → ℂ) (e : Fin 6) (u v : Fin 4 → ℂ) :
    drEdge q e (fun i => u i - v i) = drEdge q e u - drEdge q e v := by
  unfold drEdge
  have h : u (eSnd e) - v (eSnd e) - (u (eFst e) - v (eFst e)) =
      (u (eSnd e) - u (eFst e)) - (v (eSnd e) - v (eFst e)) := by ring
  rw [h, dotC_sub_right, sub_div]
lemma drEdge_smul (q : Fin 4 → ℂ) (e : Fin 6) (c : ℝ) (v : Fin 4 → ℂ) :
    drEdge q e (fun i => c • v i) = c * drEdge q e v := by
  unfold drEdge
  rw [← smul_sub, dotC_smul_right, mul_div_assoc]
lemma quadQB_sub_left (m : Fin 4 → ℝ) (q u₁ u₂ v : Fin 4 → ℂ) :
    quadQB m q (fun i => u₁ i - u₂ i) v = quadQB m q u₁ v - quadQB m q u₂ v := by
  unfold quadQB
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [drEdge_sub]
  have h : u₁ (eSnd e) - u₂ (eSnd e) - (u₁ (eFst e) - u₂ (eFst e)) =
      (u₁ (eSnd e) - u₁ (eFst e)) - (u₂ (eSnd e) - u₂ (eFst e)) := by ring
  rw [h, dotC_sub_left]; ring
lemma quadQB_sub_right (m : Fin 4 → ℝ) (q u v₁ v₂ : Fin 4 → ℂ) :
    quadQB m q u (fun i => v₁ i - v₂ i) = quadQB m q u v₁ - quadQB m q u v₂ := by
  rw [quadQB_symm, quadQB_sub_left, quadQB_symm, quadQB_symm m q v₂ u]
lemma quadQB_smul_left (m : Fin 4 → ℝ) (q : Fin 4 → ℂ) (c : ℝ) (u v : Fin 4 → ℂ) :
    quadQB m q (fun i => c • u i) v = c * quadQB m q u v := by
  unfold quadQB
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [drEdge_smul, ← smul_sub, dotC_smul_left]; ring
lemma quadQB_smul_right (m : Fin 4 → ℝ) (q : Fin 4 → ℂ) (c : ℝ) (u v : Fin 4 → ℂ) :
    quadQB m q u (fun i => c • v i) = c * quadQB m q u v := by
  rw [quadQB_symm, quadQB_smul_left, quadQB_symm]
lemma sum_area_edge_norm_sq (q v : Fin 4 → ℂ) :
    ∑ e : Fin 6, area q (eFst e) * area q (eSnd e) * ‖v (eSnd e) - v (eFst e)‖ ^ 2 =
      -‖vecL q v‖ ^ 2 := by
  have hsumA := area_sum_zero q
  rw [Fin.sum_univ_four] at hsumA
  have hL : ∑ e : Fin 6, area q (eFst e) * area q (eSnd e) * ‖v (eSnd e) - v (eFst e)‖ ^ 2 =
      area q 0 * area q 1 * ‖v 1 - v 0‖ ^ 2 + area q 1 * area q 2 * ‖v 2 - v 1‖ ^ 2 +
      area q 2 * area q 3 * ‖v 3 - v 2‖ ^ 2 + area q 0 * area q 3 * ‖v 3 - v 0‖ ^ 2 +
      area q 0 * area q 2 * ‖v 2 - v 0‖ ^ 2 + area q 1 * area q 3 * ‖v 3 - v 1‖ ^ 2 := by
    rw [Fin.sum_univ_six]; rfl
  rw [hL, ← normSqC_eq_sq_norm]
  unfold vecL
  rw [Fin.sum_univ_four]
  simp only [← normSqC_eq_sq_norm, normSqC, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination
    (area q 0 * ((v 0).re ^ 2 + (v 0).im ^ 2) +
     area q 1 * ((v 1).re ^ 2 + (v 1).im ^ 2) +
     area q 2 * ((v 2).re ^ 2 + (v 2).im ^ 2) +
     area q 3 * ((v 3).re ^ 2 + (v 3).im ^ 2)) * hsumA
lemma quadQ_eq_K_add_sigma_Lsq {m : Fin 4 → ℝ} {q : Fin 4 → ℂ} {σ : ℝ}
    (hdz : ∀ i j : Fin 4, i ≠ j →
      m i * m j * (sEdge q i j - lam' m q) = σ * area q i * area q j)
    (v : Fin 4 → ℂ) :
    quadQ m q v = quadK m q v + σ * ‖vecL q v‖ ^ 2 := by
  unfold quadQ
  have hsum : ∑ e : Fin 6, omegaEdge m q e * ‖v (eSnd e) - v (eFst e)‖ ^ 2 =
      σ * ∑ e : Fin 6, area q (eFst e) * area q (eSnd e) * ‖v (eSnd e) - v (eFst e)‖ ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    unfold omegaEdge
    rw [hdz (eFst e) (eSnd e) (eFst_ne_eSnd e)]; ring
  rw [hsum, sum_area_edge_norm_sq]; ring
noncomputable def m2_00 (q : Fin 4 → ℂ) : ℝ := ∑ i : Fin 4, area q i * (q i).re ^ 2
noncomputable def m2_01 (q : Fin 4 → ℂ) : ℝ := ∑ i : Fin 4, area q i * (q i).re * (q i).im
noncomputable def m2_11 (q : Fin 4 → ℂ) : ℝ := ∑ i : Fin 4, area q i * (q i).im ^ 2
noncomputable def trM2 (q : Fin 4 → ℂ) : ℝ := m2_00 q + m2_11 q
noncomputable def detM2 (q : Fin 4 → ℂ) : ℝ := m2_00 q * m2_11 q - m2_01 q ^ 2
noncomputable def mulM2 (q : Fin 4 → ℂ) (z : ℂ) : ℂ :=
  ⟨m2_00 q * z.re + m2_01 q * z.im, m2_01 q * z.re + m2_11 q * z.im⟩
noncomputable def invM2 (q : Fin 4 → ℂ) (z : ℂ) : ℂ :=
  (detM2 q)⁻¹ • ⟨m2_11 q * z.re - m2_01 q * z.im, -m2_01 q * z.re + m2_00 q * z.im⟩
lemma trM2_eq_sum_norm_sq (q : Fin 4 → ℂ) :
    trM2 q = ∑ i : Fin 4, area q i * ‖q i‖ ^ 2 := by
  unfold trM2 m2_00 m2_11
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← normSqC_eq_sq_norm]; unfold normSqC; ring
lemma mulM2_eq_sum (q : Fin 4 → ℂ) (z : ℂ) :
    mulM2 q z = ∑ i : Fin 4, (area q i * dotC (q i) z) • q i := by
  apply Complex.ext
  · simp only [mulM2, m2_00, m2_01, Complex.re_sum, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, dotC,
      sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => by ring
  · simp only [mulM2, m2_01, m2_11, Complex.im_sum, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, dotC,
      sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => by ring
lemma mulM2_add (q : Fin 4 → ℂ) (u v : ℂ) : mulM2 q (u + v) = mulM2 q u + mulM2 q v := by
  apply Complex.ext <;> simp only [mulM2, Complex.add_re, Complex.add_im] <;> ring
lemma mulM2_sub (q : Fin 4 → ℂ) (u v : ℂ) : mulM2 q (u - v) = mulM2 q u - mulM2 q v := by
  apply Complex.ext <;> simp only [mulM2, Complex.sub_re, Complex.sub_im] <;> ring
lemma mulM2_neg (q : Fin 4 → ℂ) (u : ℂ) : mulM2 q (-u) = -mulM2 q u := by
  apply Complex.ext <;> simp only [mulM2, Complex.neg_re, Complex.neg_im] <;> ring
lemma mulM2_smul (q : Fin 4 → ℂ) (c : ℝ) (u : ℂ) : mulM2 q (c • u) = c • mulM2 q u := by
  apply Complex.ext
  · simp only [mulM2, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
  · simp only [mulM2, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
lemma dotC_mulM2_comm (q : Fin 4 → ℂ) (u v : ℂ) : dotC (mulM2 q u) v = dotC u (mulM2 q v) := by
  simp only [dotC, mulM2]; ring
lemma invM2_add (q : Fin 4 → ℂ) (u v : ℂ) : invM2 q (u + v) = invM2 q u + invM2 q v := by
  unfold invM2; rw [← smul_add]; congr 1
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im] <;> ring
lemma invM2_sub (q : Fin 4 → ℂ) (u v : ℂ) : invM2 q (u - v) = invM2 q u - invM2 q v := by
  unfold invM2; rw [← smul_sub]; congr 1
  apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im] <;> ring
lemma invM2_neg (q : Fin 4 → ℂ) (u : ℂ) : invM2 q (-u) = -invM2 q u := by
  unfold invM2; rw [← smul_neg]; congr 1
  apply Complex.ext <;> simp only [Complex.neg_re, Complex.neg_im] <;> ring
lemma invM2_smul (q : Fin 4 → ℂ) (c : ℝ) (u : ℂ) : invM2 q (c • u) = c • invM2 q u := by
  unfold invM2; rw [smul_comm]; congr 1
  apply Complex.ext
  · simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
  · simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
lemma invM2_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : Fin 4 → ℂ) (f : ι → ℂ) :
    invM2 q (∑ k ∈ s, f k) = ∑ k ∈ s, invM2 q (f k) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, invM2]
    apply Complex.ext <;> simp [Complex.real_smul]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, invM2_add, ih]
lemma mulM2_invM2 {q : Fin 4 → ℂ} (hdet : detM2 q ≠ 0) (z : ℂ) :
    mulM2 q (invM2 q z) = z := by
  apply Complex.ext
  · simp only [mulM2, invM2, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    unfold detM2 at hdet ⊢
    field_simp [hdet]; ring
  · simp only [mulM2, invM2, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    unfold detM2 at hdet ⊢
    field_simp [hdet]; ring
lemma invM2_mulM2 {q : Fin 4 → ℂ} (hdet : detM2 q ≠ 0) (z : ℂ) :
    invM2 q (mulM2 q z) = z := by
  apply Complex.ext
  · simp only [mulM2, invM2, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    unfold detM2 at hdet ⊢
    field_simp [hdet]; ring
  · simp only [mulM2, invM2, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    unfold detM2 at hdet ⊢
    field_simp [hdet]; ring
lemma area_translate (q : Fin 4 → ℂ) (b : ℂ) (i : Fin 4) :
    area (fun k => q k + b) i = area q i := by
  have h := area_sim q 1 b i
  simp only [one_mul, norm_one, one_pow] at h
  exact h
lemma m2_00_translate (q : Fin 4 → ℂ) (b : ℂ) : m2_00 (fun k => q k + b) = m2_00 q := by
  unfold m2_00
  have hs := area_sum_zero q
  have hre : ∑ i : Fin 4, area q i * (q i).re = 0 := by
    have := congrArg Complex.re (area_weighted_sum_zero q)
    simpa only [Complex.zero_re, Complex.re_sum, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using this
  have hexp : ∑ i : Fin 4, area (fun k => q k + b) i * (q i + b).re ^ 2 =
      ∑ i : Fin 4, area q i * (q i).re ^ 2 +
      2 * b.re * (∑ i : Fin 4, area q i * (q i).re) +
      b.re ^ 2 * (∑ i : Fin 4, area q i) := by
    simp_rw [area_translate, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => by simp only [Complex.add_re]; ring
  rw [hexp, hre, hs]; ring
lemma m2_01_translate (q : Fin 4 → ℂ) (b : ℂ) : m2_01 (fun k => q k + b) = m2_01 q := by
  unfold m2_01
  have hs := area_sum_zero q
  have hre : ∑ i : Fin 4, area q i * (q i).re = 0 := by
    have := congrArg Complex.re (area_weighted_sum_zero q)
    simpa only [Complex.zero_re, Complex.re_sum, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using this
  have him : ∑ i : Fin 4, area q i * (q i).im = 0 := by
    have := congrArg Complex.im (area_weighted_sum_zero q)
    simpa only [Complex.zero_im, Complex.im_sum, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using this
  have hexp : ∑ i : Fin 4, area (fun k => q k + b) i * (q i + b).re * (q i + b).im =
      ∑ i : Fin 4, area q i * (q i).re * (q i).im +
      b.im * (∑ i : Fin 4, area q i * (q i).re) +
      b.re * (∑ i : Fin 4, area q i * (q i).im) +
      (b.re * b.im) * (∑ i : Fin 4, area q i) := by
    simp_rw [area_translate, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => by simp only [Complex.add_re, Complex.add_im]; ring
  rw [hexp, hre, him, hs]; ring
lemma m2_11_translate (q : Fin 4 → ℂ) (b : ℂ) : m2_11 (fun k => q k + b) = m2_11 q := by
  unfold m2_11
  have hs := area_sum_zero q
  have him : ∑ i : Fin 4, area q i * (q i).im = 0 := by
    have := congrArg Complex.im (area_weighted_sum_zero q)
    simpa only [Complex.zero_im, Complex.im_sum, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using this
  have hexp : ∑ i : Fin 4, area (fun k => q k + b) i * (q i + b).im ^ 2 =
      ∑ i : Fin 4, area q i * (q i).im ^ 2 +
      2 * b.im * (∑ i : Fin 4, area q i * (q i).im) +
      b.im ^ 2 * (∑ i : Fin 4, area q i) := by
    simp_rw [area_translate, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => by simp only [Complex.add_im]; ring
  rw [hexp, him, hs]; ring
lemma detM2_translate (q : Fin 4 → ℂ) (b : ℂ) : detM2 (fun k => q k + b) = detM2 q := by
  unfold detM2; rw [m2_00_translate, m2_01_translate, m2_11_translate]
lemma trM2_translate (q : Fin 4 → ℂ) (b : ℂ) : trM2 (fun k => q k + b) = trM2 q := by
  unfold trM2; rw [m2_00_translate, m2_11_translate]
lemma mulM2_translate (q : Fin 4 → ℂ) (b z : ℂ) : mulM2 (fun k => q k + b) z = mulM2 q z := by
  unfold mulM2; rw [m2_00_translate, m2_01_translate, m2_11_translate]
lemma invM2_translate (q : Fin 4 → ℂ) (b z : ℂ) : invM2 (fun k => q k + b) z = invM2 q z := by
  unfold invM2; rw [detM2_translate, m2_00_translate, m2_01_translate, m2_11_translate]
lemma detM2_eq (q : Fin 4 → ℂ) :
    detM2 q = -4 * area q 0 * area q 1 * area q 2 * area q 3 := by
  let p : Fin 4 → ℂ := fun k => q k + (-q 0)
  have hdet : detM2 q = detM2 p := (detM2_translate q (-q 0)).symm
  have hAp : ∀ i, area p i = area q i := fun i => area_translate q (-q 0) i
  rw [hdet, ← hAp 0, ← hAp 1, ← hAp 2, ← hAp 3]
  have hp0 : p 0 = 0 := by dsimp only [p]; ring
  have hcb : detM2 p =
      area p 1 * area p 2 * cross (p 1) (p 2) ^ 2 +
      area p 1 * area p 3 * cross (p 1) (p 3) ^ 2 +
      area p 2 * area p 3 * cross (p 2) (p 3) ^ 2 := by
    unfold detM2 m2_00 m2_01 m2_11 cross
    rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, hp0]
    simp only [Complex.zero_re, Complex.zero_im]
    ring
  have hc12 : cross (p 1) (p 2) = -2 * area p 3 := by
    simp only [area_three, triArea, hp0, sub_zero]; ring
  have hc13 : cross (p 1) (p 3) = 2 * area p 2 := by
    simp only [area_two, triArea, hp0, sub_zero]; ring
  have hc23 : cross (p 2) (p 3) = -2 * area p 1 := by
    simp only [area_one, triArea, hp0, sub_zero]; ring
  have hsum := area_sum_zero p
  rw [Fin.sum_univ_four] at hsum
  rw [hcb, hc12, hc13, hc23]
  linear_combination 4 * area p 1 * area p 2 * area p 3 * hsum
lemma detM2_neg_of_convex {q : Fin 4 → ℂ} (hq : ConvexInOrder q) : detM2 q < 0 := by
  rw [detM2_eq]
  have ha := (convexInOrder_iff_areas q).mp hq
  have h02 : 0 < area q 0 * area q 2 := mul_pos ha.1 ha.2.2.1
  have h13 : 0 < area q 1 * area q 3 := mul_pos_of_neg_of_neg ha.2.1 ha.2.2.2
  have hprod : 0 < (area q 0 * area q 2) * (area q 1 * area q 3) := mul_pos h02 h13
  linarith
lemma detM2_ne_zero_of_convex {q : Fin 4 → ℂ} (hq : ConvexInOrder q) : detM2 q ≠ 0 :=
  ne_of_lt (detM2_neg_of_convex hq)
lemma tau_mul_dr {q : Fin 4 → ℂ} {e : Fin 6} (hr : rEdge q e ≠ 0) (v : Fin 4 → ℂ) :
    tauEdge q e * drEdge q e v =
      area q (eFst e) * area q (eSnd e) * dotC (q (eSnd e) - q (eFst e)) (v (eSnd e) - v (eFst e)) := by
  unfold tauEdge drEdge
  field_simp [hr]
lemma sum_tau_dr_eq_zero {q : Fin 4 → ℂ} (hr : ∀ e : Fin 6, rEdge q e ≠ 0) (v : Fin 4 → ℂ) :
    ∑ e : Fin 6, tauEdge q e * drEdge q e v = 0 := by
  have hrew : ∀ e : Fin 6, tauEdge q e * drEdge q e v =
      area q (eFst e) * area q (eSnd e) *
        dotC (q (eSnd e) - q (eFst e)) (v (eSnd e) - v (eFst e)) := fun e => tau_mul_dr (hr e) v
  simp_rw [hrew]
  have hpair := sum_edges_eq_half_sum_offdiag
    (fun i j => area q i * area q j * dotC (q j - q i) (v j - v i))
    (fun i j => by
      have : dotC (q i - q j) (v i - v j) = dotC (q j - q i) (v j - v i) := by
        simp only [dotC, Complex.sub_re, Complex.sub_im]; ring
      rw [this]; ring)
  rw [smul_eq_mul] at hpair
  have hall : ∑ i : Fin 4, ∑ j ∈ univ.erase i, area q i * area q j * dotC (q j - q i) (v j - v i) =
      ∑ i : Fin 4, ∑ j : Fin 4, area q i * area q j * dotC (q j - q i) (v j - v i) := by
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (mem_univ i), sub_self, sub_self,
      show dotC 0 0 = 0 by simp [dotC], mul_zero, zero_add]
  rw [hall] at hpair
  have h0 : ∑ i : Fin 4, ∑ j : Fin 4, area q i * area q j * dotC (q j - q i) (v j - v i) = 0 := by
    have hre : ∑ i : Fin 4, area q i * (q i).re = 0 := by
      have := congrArg Complex.re (area_weighted_sum_zero q)
      simpa only [Complex.zero_re, Complex.re_sum, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using this
    have him : ∑ i : Fin 4, area q i * (q i).im = 0 := by
      have := congrArg Complex.im (area_weighted_sum_zero q)
      simpa only [Complex.zero_im, Complex.im_sum, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using this
    have hs := area_sum_zero q
    have hexp : ∀ i j : Fin 4, area q i * area q j * dotC (q j - q i) (v j - v i) =
        area q i * (area q j * dotC (q j) (v j)) +
        (area q i * dotC (q i) (v i)) * area q j -
        (area q i * (q i).re) * (area q j * (v j).re) -
        (area q i * (q i).im) * (area q j * (v j).im) -
        (area q i * (v i).re) * (area q j * (q j).re) -
        (area q i * (v i).im) * (area q j * (q j).im) := fun i j => by
      simp only [dotC, Complex.sub_re, Complex.sub_im]; ring
    simp_rw [hexp, sum_sub_distrib, sum_add_distrib, ← mul_sum,
      ← sum_mul, hs, hre, him]
    ring
  linarith
lemma sum_tau_dr_nEdge_eq {q : Fin 4 → ℂ} (hr : ∀ e : Fin 6, rEdge q e ≠ 0) (v : Fin 4 → ℂ) :
    ∑ e : Fin 6, (tauEdge q e * drEdge q e v) • nEdge q e = -mulM2 q (vecL q v) := by
  have hrew : ∀ e : Fin 6, (tauEdge q e * drEdge q e v) • nEdge q e =
      (area q (eFst e) * area q (eSnd e) *
        dotC (q (eSnd e) - q (eFst e)) (v (eSnd e) - v (eFst e))) • (q (eFst e) + q (eSnd e)) :=
    fun e => by rw [tau_mul_dr (hr e) v]; rfl
  simp_rw [hrew]
  have hpair := sum_edges_eq_half_sum_offdiag
    (fun i j => (area q i * area q j * dotC (q j - q i) (v j - v i)) • (q i + q j))
    (fun i j => by
      have : dotC (q i - q j) (v i - v j) = dotC (q j - q i) (v j - v i) := by
        simp only [dotC, Complex.sub_re, Complex.sub_im]; ring
      rw [this, add_comm (q j) (q i)]; congr 1; ring)
  have hall : ∑ i : Fin 4, ∑ j ∈ univ.erase i,
      (area q i * area q j * dotC (q j - q i) (v j - v i)) • (q i + q j) =
      ∑ i : Fin 4, ∑ j : Fin 4,
      (area q i * area q j * dotC (q j - q i) (v j - v i)) • (q i + q j) := by
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (mem_univ i), sub_self, sub_self,
      show dotC 0 0 = 0 by simp [dotC], mul_zero, zero_smul, zero_add]
  rw [hall] at hpair
  have hre : ∑ i : Fin 4, area q i * (q i).re = 0 := by
    have := congrArg Complex.re (area_weighted_sum_zero q)
    simpa only [Complex.zero_re, Complex.re_sum, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using this
  have him : ∑ i : Fin 4, area q i * (q i).im = 0 := by
    have := congrArg Complex.im (area_weighted_sum_zero q)
    simpa only [Complex.zero_im, Complex.im_sum, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using this
  have hs := area_sum_zero q
  have h2 : ∑ i : Fin 4, ∑ j : Fin 4,
      (area q i * area q j * dotC (q j - q i) (v j - v i)) • (q i + q j) =
      (2 : ℝ) • (-mulM2 q (vecL q v)) := by
    apply Complex.ext
    · have hLre : (vecL q v).re = ∑ j : Fin 4, area q j * (v j).re := by
        simp only [vecL, Complex.re_sum, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hLim : (vecL q v).im = ∑ j : Fin 4, area q j * (v j).im := by
        simp only [vecL, Complex.im_sum, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      simp only [Complex.re_sum, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.neg_re, mulM2, hLre, hLim]
      have hexp : ∀ i j : Fin 4,
          area q i * area q j * dotC (q j - q i) (v j - v i) * (q i + q j).re =
          (area q i * (q i).re) * (area q j * dotC (q j) (v j)) +
          area q i * (area q j * dotC (q j) (v j) * (q j).re) +
          (area q i * dotC (q i) (v i) * (q i).re) * area q j +
          (area q i * dotC (q i) (v i)) * (area q j * (q j).re) -
          (area q i * (q i).re ^ 2) * (area q j * (v j).re) -
          (area q i * (q i).re * (q i).im) * (area q j * (v j).im) -
          (area q i * (q i).re) * (area q j * (v j).re * (q j).re) -
          (area q i * (q i).im) * (area q j * (v j).im * (q j).re) -
          (area q i * (v i).re * (q i).re) * (area q j * (q j).re) -
          (area q i * (v i).im * (q i).re) * (area q j * (q j).im) -
          (area q i * (v i).re) * (area q j * (q j).re ^ 2) -
          (area q i * (v i).im) * (area q j * (q j).re * (q j).im) := fun i j => by
        simp only [dotC, Complex.add_re, Complex.sub_re, Complex.sub_im]; ring
      simp_rw [hexp, sum_sub_distrib, sum_add_distrib, ← mul_sum,
        ← sum_mul, hs, hre, him]
      unfold m2_00 m2_01; ring
    · have hLre : (vecL q v).re = ∑ j : Fin 4, area q j * (v j).re := by
        simp only [vecL, Complex.re_sum, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hLim : (vecL q v).im = ∑ j : Fin 4, area q j * (v j).im := by
        simp only [vecL, Complex.im_sum, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      simp only [Complex.im_sum, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.neg_im, mulM2, hLre, hLim]
      have hexp : ∀ i j : Fin 4,
          area q i * area q j * dotC (q j - q i) (v j - v i) * (q i + q j).im =
          (area q i * (q i).im) * (area q j * dotC (q j) (v j)) +
          area q i * (area q j * dotC (q j) (v j) * (q j).im) +
          (area q i * dotC (q i) (v i) * (q i).im) * area q j +
          (area q i * dotC (q i) (v i)) * (area q j * (q j).im) -
          (area q i * (q i).re * (q i).im) * (area q j * (v j).re) -
          (area q i * (q i).im ^ 2) * (area q j * (v j).im) -
          (area q i * (q i).re) * (area q j * (v j).re * (q j).im) -
          (area q i * (q i).im) * (area q j * (v j).im * (q j).im) -
          (area q i * (v i).re * (q i).im) * (area q j * (q j).re) -
          (area q i * (v i).im * (q i).im) * (area q j * (q j).im) -
          (area q i * (v i).re) * (area q j * (q j).re * (q j).im) -
          (area q i * (v i).im) * (area q j * (q j).im ^ 2) := fun i j => by
        simp only [dotC, Complex.add_im, Complex.sub_re, Complex.sub_im]; ring
      simp_rw [hexp, sum_sub_distrib, sum_add_distrib, ← mul_sum,
        ← sum_mul, hs, hre, him]
      unfold m2_01 m2_11; ring
  rw [h2] at hpair
  exact smul_right_injective ℂ (by norm_num : (2 : ℝ) ≠ 0) hpair
noncomputable def boundB (q : Fin 4 → ℂ) (y : ℂ) (t : ℝ) : ℝ :=
  ∑ e : Fin 6, dWeight q t e * ‖invM2 q (nEdge q e - y)‖ ^ 2
lemma dWeight_eq_neg_sigma_tau_sq_div_kappa {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin 4 → ℂ} (hinj : Function.Injective q) {σ : ℝ}
    (hdz : ∀ i j : Fin 4, i ≠ j →
      m i * m j * (sEdge q i j - lam' m q) = σ * area q i * area q j) (e : Fin 6) :
    (-σ) * (tauEdge q e ^ 2 / kappaEdge m q e) = dWeight q (lam' m q) e := by
  have hr : rEdge q e ≠ 0 := rEdge_ne_zero_of_inj hinj e
  have hmi : m (eFst e) ≠ 0 := ne_of_gt (hm _)
  have hmj : m (eSnd e) ≠ 0 := ne_of_gt (hm _)
  have hd := hdz (eFst e) (eSnd e) (eFst_ne_eSnd e)
  unfold sEdge at hd
  unfold tauEdge kappaEdge dWeight REdge sEdge
  change m (eFst e) * m (eSnd e) * ((rEdge q e ^ 3)⁻¹ - lam' m q) =
    σ * area q (eFst e) * area q (eSnd e) at hd
  have hmul : (-σ) * (area q (eFst e) * area q (eSnd e) * rEdge q e) ^ 2 =
      m (eFst e) * m (eSnd e) * (lam' m q - (rEdge q e ^ 3)⁻¹) *
        area q (eFst e) * area q (eSnd e) * rEdge q e ^ 2 := by
    linear_combination area q (eFst e) * area q (eSnd e) * rEdge q e ^ 2 * hd
  rw [mul_div_assoc', hmul]
  change (m (eFst e) * m (eSnd e) * (lam' m q - (rEdge q e ^ 3)⁻¹) *
      area q (eFst e) * area q (eSnd e) * rEdge q e ^ 2) /
      (3 * m (eFst e) * m (eSnd e) * (rEdge q e ^ 3)⁻¹) = _
  field_simp [hr, hmi, hmj]
theorem quadQ_ge_one_sub_boundB_mul_K {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q) (y : ℂ) (v : Fin 4 → ℂ) :
    (1 - boundB q y (lam' m q)) * quadK m q v ≤ quadQ m q v := by
  rcases dziobek_convex hm hcc hq with ⟨σ, hσ, hdz⟩
  have hdet : detM2 q ≠ 0 := detM2_ne_zero_of_convex hq
  have hr : ∀ e : Fin 6, rEdge q e ≠ 0 := fun e => rEdge_ne_zero_of_inj hcc.1 e
  have hL_rep : vecL q v =
      ∑ e : Fin 6, (tauEdge q e * drEdge q e v) • invM2 q (y - nEdge q e) := by
    have h1 : mulM2 q (vecL q v) =
        ∑ e : Fin 6, (tauEdge q e * drEdge q e v) • (y - nEdge q e) := by
      simp_rw [smul_sub, sum_sub_distrib, ← sum_smul,
        sum_tau_dr_eq_zero hr v, zero_smul, sum_tau_dr_nEdge_eq hr v]
      ring
    have h2 := congrArg (invM2 q) h1
    rw [invM2_mulM2 hdet, invM2_sum] at h2
    rw [h2]
    refine sum_congr rfl fun e _ => invM2_smul q _ _
  have hre_sq : (vecL q v).re ^ 2 ≤
      (∑ e : Fin 6, (tauEdge q e ^ 2 / kappaEdge m q e) * (invM2 q (nEdge q e - y)).re ^ 2) *
        quadK m q v := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 6))
      (fun e => (tauEdge q e / sqrt (kappaEdge m q e)) * (invM2 q (y - nEdge q e)).re)
      (fun e => sqrt (kappaEdge m q e) * drEdge q e v)
    have hL : (∑ e : Fin 6,
        ((tauEdge q e / sqrt (kappaEdge m q e)) * (invM2 q (y - nEdge q e)).re) *
          (sqrt (kappaEdge m q e) * drEdge q e v)) = (vecL q v).re := by
      rw [hL_rep, Complex.re_sum]
      refine sum_congr rfl fun e _ => ?_
      have hkp : 0 < kappaEdge m q e := kappaEdge_pos hm hcc.1 e
      have hsq : sqrt (kappaEdge m q e) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hkp)
      simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      field_simp [hsq]
    have hR1 : ∑ e : Fin 6,
        ((tauEdge q e / sqrt (kappaEdge m q e)) * (invM2 q (y - nEdge q e)).re) ^ 2 =
        ∑ e : Fin 6, (tauEdge q e ^ 2 / kappaEdge m q e) * (invM2 q (nEdge q e - y)).re ^ 2 := by
      refine sum_congr rfl fun e _ => ?_
      have hkp : 0 < kappaEdge m q e := kappaEdge_pos hm hcc.1 e
      have hneg : invM2 q (y - nEdge q e) = -invM2 q (nEdge q e - y) := by
        rw [← invM2_neg]; congr 1; ring
      rw [hneg, mul_pow, div_pow, Real.sq_sqrt hkp.le, Complex.neg_re, neg_sq]
    have hR2 : ∑ e : Fin 6, (sqrt (kappaEdge m q e) * drEdge q e v) ^ 2 = quadK m q v := by
      unfold quadK
      refine sum_congr rfl fun e _ => ?_
      have hkp : 0 < kappaEdge m q e := kappaEdge_pos hm hcc.1 e
      rw [mul_pow, Real.sq_sqrt hkp.le]
    rwa [hL, hR1, hR2] at hcs
  have him_sq : (vecL q v).im ^ 2 ≤
      (∑ e : Fin 6, (tauEdge q e ^ 2 / kappaEdge m q e) * (invM2 q (nEdge q e - y)).im ^ 2) *
        quadK m q v := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 6))
      (fun e => (tauEdge q e / sqrt (kappaEdge m q e)) * (invM2 q (y - nEdge q e)).im)
      (fun e => sqrt (kappaEdge m q e) * drEdge q e v)
    have hL : (∑ e : Fin 6,
        ((tauEdge q e / sqrt (kappaEdge m q e)) * (invM2 q (y - nEdge q e)).im) *
          (sqrt (kappaEdge m q e) * drEdge q e v)) = (vecL q v).im := by
      rw [hL_rep, Complex.im_sum]
      refine sum_congr rfl fun e _ => ?_
      have hkp : 0 < kappaEdge m q e := kappaEdge_pos hm hcc.1 e
      have hsq : sqrt (kappaEdge m q e) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hkp)
      simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      field_simp [hsq]
    have hR1 : ∑ e : Fin 6,
        ((tauEdge q e / sqrt (kappaEdge m q e)) * (invM2 q (y - nEdge q e)).im) ^ 2 =
        ∑ e : Fin 6, (tauEdge q e ^ 2 / kappaEdge m q e) * (invM2 q (nEdge q e - y)).im ^ 2 := by
      refine sum_congr rfl fun e _ => ?_
      have hkp : 0 < kappaEdge m q e := kappaEdge_pos hm hcc.1 e
      have hneg : invM2 q (y - nEdge q e) = -invM2 q (nEdge q e - y) := by
        rw [← invM2_neg]; congr 1; ring
      rw [hneg, mul_pow, div_pow, Real.sq_sqrt hkp.le, Complex.neg_im, neg_sq]
    have hR2 : ∑ e : Fin 6, (sqrt (kappaEdge m q e) * drEdge q e v) ^ 2 = quadK m q v := by
      unfold quadK
      refine sum_congr rfl fun e _ => ?_
      have hkp : 0 < kappaEdge m q e := kappaEdge_pos hm hcc.1 e
      rw [mul_pow, Real.sq_sqrt hkp.le]
    rwa [hL, hR1, hR2] at hcs
  have hnorm_le : ‖vecL q v‖ ^ 2 ≤
      (∑ e : Fin 6, (tauEdge q e ^ 2 / kappaEdge m q e) * ‖invM2 q (nEdge q e - y)‖ ^ 2) *
        quadK m q v := by
    rw [← normSqC_eq_sq_norm]; unfold normSqC
    have hadd : (vecL q v).re ^ 2 + (vecL q v).im ^ 2 ≤
        (∑ e : Fin 6, (tauEdge q e ^ 2 / kappaEdge m q e) * (invM2 q (nEdge q e - y)).re ^ 2 +
         ∑ e : Fin 6, (tauEdge q e ^ 2 / kappaEdge m q e) * (invM2 q (nEdge q e - y)).im ^ 2) *
          quadK m q v := by linarith
    refine hadd.trans_eq ?_
    congr 1
    rw [← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [← normSqC_eq_sq_norm]; unfold normSqC; ring
  have hB : (-σ) * (∑ e : Fin 6, (tauEdge q e ^ 2 / kappaEdge m q e) * ‖invM2 q (nEdge q e - y)‖ ^ 2) =
      boundB q y (lam' m q) := by
    unfold boundB
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [← mul_assoc, dWeight_eq_neg_sigma_tau_sq_div_kappa hm hcc.1 hdz e]
  have hmul : (-σ) * ‖vecL q v‖ ^ 2 ≤ boundB q y (lam' m q) * quadK m q v := by
    rw [← hB, mul_assoc]
    exact mul_le_mul_of_nonneg_left hnorm_le (by linarith)
  rw [quadQ_eq_K_add_sigma_Lsq hdz v]
  linarith
lemma quadK_eq_zero_iff {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hA : ∀ i : Fin 4, area q i ≠ 0) (v : Fin 4 → ℂ) :
    quadK m q v = 0 ↔ ∃ (a : ℝ) (b : ℂ), ∀ i : Fin 4, v i = (a • Complex.I) * q i + b := by
  have hinj : Function.Injective q := areas_ne_zero_injective hA
  constructor
  · intro hK
    have hdr0 : ∀ e : Fin 6, drEdge q e v = 0 := by
      have hall : ∀ e ∈ (univ : Finset (Fin 6)), kappaEdge m q e * drEdge q e v ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun e _ =>
          mul_nonneg (kappaEdge_pos hm hinj e).le (sq_nonneg _)).mp hK
      intro e
      have h0 := hall e (mem_univ e)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left (ne_of_gt (kappaEdge_pos hm hinj e)))
    have hdot0 : ∀ e : Fin 6, dotC (q (eSnd e) - q (eFst e)) (v (eSnd e) - v (eFst e)) = 0 := by
      intro e
      have h := hdr0 e; unfold drEdge at h
      exact (div_eq_zero_iff.mp h).resolve_right (rEdge_ne_zero_of_inj hinj e)
    let v' : Fin 4 → ℂ := fun i => v i - v 0
    have hv'0 : v' 0 = 0 := by dsimp only [v']; ring
    have hv'dot : ∀ e : Fin 6, dotC (q (eSnd e) - q (eFst e)) (v' (eSnd e) - v' (eFst e)) = 0 := by
      intro e
      have h : v' (eSnd e) - v' (eFst e) = v (eSnd e) - v (eFst e) := by dsimp only [v']; ring
      rw [h]; exact hdot0 e
    have hq01 : q 1 - q 0 ≠ 0 := sub_ne_zero.mpr fun h => absurd (hinj h) (by decide)
    let a : ℝ := cross (q 1 - q 0) (v' 1) / ‖q 1 - q 0‖ ^ 2
    let w : Fin 4 → ℂ := fun i => v' i - (a • Complex.I) * (q i - q 0)
    have hw0 : w 0 = 0 := by dsimp only [w]; rw [hv'0]; ring
    have hw1 : w 1 = 0 := by
      set u : ℂ := q 1 - q 0
      have hd01 : dotC u (v' 1) = 0 := by
        have h := hv'dot 0
        change dotC u (v' 1 - v' 0) = 0 at h
        rwa [hv'0, sub_zero] at h
      have hnorm : u.re ^ 2 + u.im ^ 2 ≠ 0 := by
        have h : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hq01)
        rwa [← normSqC_eq_sq_norm] at h
      have hsub : w 1 = v' 1 - ((cross u (v' 1) / (u.re ^ 2 + u.im ^ 2)) • Complex.I) * u := by
        dsimp only [w, a, u]; rw [← normSqC_eq_sq_norm]; rfl
      rw [hsub]
      apply Complex.ext
      · simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
          Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          zero_mul, mul_zero, mul_one, sub_zero, add_zero, cross]
        unfold dotC at hd01
        field_simp [hnorm]; linear_combination u.re * hd01
      · simp only [Complex.zero_im, Complex.sub_im, Complex.mul_im, Complex.mul_re,
          Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          zero_mul, mul_zero, mul_one, sub_zero, add_zero, cross]
        unfold dotC at hd01
        field_simp [hnorm]; linear_combination u.im * hd01
    have hwdot : ∀ e : Fin 6, dotC (q (eSnd e) - q (eFst e)) (w (eSnd e) - w (eFst e)) = 0 := by
      intro e
      have hsub : w (eSnd e) - w (eFst e) =
          (v' (eSnd e) - v' (eFst e)) - (a • Complex.I) * (q (eSnd e) - q (eFst e)) := by
        dsimp only [w]; ring
      rw [hsub, dotC_sub_right, hv'dot e, zero_sub]
      have hrot : dotC (q (eSnd e) - q (eFst e)) ((a • Complex.I) * (q (eSnd e) - q (eFst e))) = 0 := by
        simp only [dotC, Complex.real_smul, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      rw [hrot, neg_zero]
    have horth : ∀ {u₁ u₂ z : ℂ}, cross u₁ u₂ ≠ 0 → dotC u₁ z = 0 → dotC u₂ z = 0 → z = 0 := by
      intro u₁ u₂ z hcr h1 h2
      unfold cross at hcr; unfold dotC at h1 h2
      apply Complex.ext
      · have : (u₁.re * u₂.im - u₁.im * u₂.re) * z.re = 0 := by linear_combination u₂.im * h1 - u₁.im * h2
        exact (mul_eq_zero.mp this).resolve_left hcr
      · have : (u₁.re * u₂.im - u₁.im * u₂.re) * z.im = 0 := by linear_combination -u₂.re * h1 + u₁.re * h2
        exact (mul_eq_zero.mp this).resolve_left hcr
    have hw2 : w 2 = 0 := by
      have hd02 : dotC (q 2 - q 0) (w 2) = 0 := by
        have h := hwdot 4; change dotC (q 2 - q 0) (w 2 - w 0) = 0 at h; rwa [hw0, sub_zero] at h
      have hd12 : dotC (q 2 - q 1) (w 2) = 0 := by
        have h := hwdot 1; change dotC (q 2 - q 1) (w 2 - w 1) = 0 at h; rwa [hw1, sub_zero] at h
      have hcr : cross (q 2 - q 0) (q 2 - q 1) ≠ 0 := by
        have hc : cross (q 2 - q 0) (q 2 - q 1) = -2 * area q 3 := by
          simp only [area_three, triArea, cross, Complex.sub_re, Complex.sub_im]; ring
        rw [hc]; exact mul_ne_zero (by norm_num) (hA 3)
      exact horth hcr hd02 hd12
    have hw3 : w 3 = 0 := by
      have hd03 : dotC (q 3 - q 0) (w 3) = 0 := by
        have h := hwdot 3; change dotC (q 3 - q 0) (w 3 - w 0) = 0 at h; rwa [hw0, sub_zero] at h
      have hd13 : dotC (q 3 - q 1) (w 3) = 0 := by
        have h := hwdot 5; change dotC (q 3 - q 1) (w 3 - w 1) = 0 at h; rwa [hw1, sub_zero] at h
      have hcr : cross (q 3 - q 0) (q 3 - q 1) ≠ 0 := by
        have hc : cross (q 3 - q 0) (q 3 - q 1) = 2 * area q 2 := by
          simp only [area_two, triArea, cross, Complex.sub_re, Complex.sub_im]; ring
        rw [hc]; exact mul_ne_zero (by norm_num) (hA 2)
      exact horth hcr hd03 hd13
    refine ⟨a, v 0 - (a • Complex.I) * q 0, fun i => ?_⟩
    have hwi : w i = 0 := by
      rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
      · exact hw0
      · exact hw1
      · exact hw2
      · exact hw3
    dsimp only [w, v'] at hwi
    linear_combination hwi
  · rintro ⟨a, b, hv⟩
    unfold quadK
    refine Finset.sum_eq_zero fun e _ => ?_
    have hdr : drEdge q e v = 0 := by
      unfold drEdge
      have hsub : v (eSnd e) - v (eFst e) = (a • Complex.I) * (q (eSnd e) - q (eFst e)) := by
        rw [hv, hv]; ring
      rw [hsub]
      have h0 : dotC (q (eSnd e) - q (eFst e)) ((a • Complex.I) * (q (eSnd e) - q (eFst e))) = 0 := by
        simp only [dotC, Complex.real_smul, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      rw [h0, zero_div]
    rw [hdr, zero_pow (by norm_num), mul_zero]
lemma quadQB_scale_left {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (v : Fin 4 → ℂ) :
    quadQB m q (fun i => q i - centreOfMass m q) v =
      3 * (potU m q / momI m q) * ∑ i : Fin 4, m i * dotC (q i - centreOfMass m q) (v i) := by
  have hr : ∀ e : Fin 6, rEdge q e ≠ 0 := fun e => rEdge_ne_zero_of_inj hcc.1 e
  have hterm : ∀ e : Fin 6,
      kappaEdge m q e * drEdge q e (fun i => q i - centreOfMass m q) * drEdge q e v -
        omegaEdge m q e *
          dotC ((q (eSnd e) - centreOfMass m q) - (q (eFst e) - centreOfMass m q))
            (v (eSnd e) - v (eFst e)) =
      2 * omegaEdge m q e * dotC (q (eSnd e) - q (eFst e)) (v (eSnd e) - v (eFst e)) +
      3 * lam' m q * (m (eFst e) * m (eSnd e) * dotC (q (eSnd e) - q (eFst e)) (v (eSnd e) - v (eFst e))) := by
    intro e
    have hsub : (q (eSnd e) - centreOfMass m q) - (q (eFst e) - centreOfMass m q) =
        q (eSnd e) - q (eFst e) := by ring
    have hdr_q : drEdge q e (fun i => q i - centreOfMass m q) = rEdge q e := by
      unfold drEdge
      rw [hsub, dotC_self]
      change rEdge q e ^ 2 / rEdge q e = rEdge q e
      field_simp [hr e]
    rw [hsub, hdr_q]
    unfold kappaEdge omegaEdge drEdge
    have hre : rEdge q e ≠ 0 := hr e
    field_simp [hre]; ring
  unfold quadQB
  simp_rw [hterm, sum_add_distrib, ← mul_sum]
  have hsum_om : ∑ e : Fin 6,
      omegaEdge m q e * dotC (q (eSnd e) - q (eFst e)) (v (eSnd e) - v (eFst e)) = 0 := by
    have hpair := sum_edges_eq_half_sum_offdiag
      (fun i j => m i * m j * (sEdge q i j - lam' m q) * dotC (q j - q i) (v j - v i))
      (fun i j => by
        rw [sEdge_symm]
        have : dotC (q i - q j) (v i - v j) = dotC (q j - q i) (v j - v i) := by
          simp only [dotC, Complex.sub_re, Complex.sub_im]; ring
        rw [this]; ring)
    rw [smul_eq_mul] at hpair
    have hdot_sum : ∀ (u : ℂ) (s : Finset (Fin 4)) (f : Fin 4 → ℂ),
        dotC (∑ j ∈ s, f j) u = ∑ j ∈ s, dotC (f j) u := by
      intro u s f; induction s using Finset.induction_on with
      | empty => simp [dotC]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dotC_add_left, ih]
    have hsplit : ∑ i : Fin 4, ∑ j ∈ univ.erase i,
        m i * m j * (sEdge q i j - lam' m q) * dotC (q j - q i) (v j - v i) =
        ∑ i : Fin 4, ∑ j ∈ univ.erase i,
          m i * m j * (sEdge q i j - lam' m q) * dotC (q j - q i) (v j) -
        ∑ i : Fin 4, ∑ j ∈ univ.erase i,
          m i * m j * (sEdge q i j - lam' m q) * dotC (q j - q i) (v i) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ => by rw [dotC_sub_right]; ring
    have hzero2 : ∑ i : Fin 4, ∑ j ∈ univ.erase i,
        m i * m j * (sEdge q i j - lam' m q) * dotC (q j - q i) (v i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have h := congrArg (fun z => dotC z (v i)) (cc_equil hm hcc i)
      rw [hdot_sum, show dotC 0 (v i) = 0 by simp [dotC]] at h
      rw [← h]
      refine sum_congr rfl fun j _ => by rw [dotC_smul_left]
    have hzero1 : ∑ i : Fin 4, ∑ j ∈ univ.erase i,
        m i * m j * (sEdge q i j - lam' m q) * dotC (q j - q i) (v j) = 0 := by
      have hswap : ∑ i : Fin 4, ∑ j ∈ univ.erase i,
          m i * m j * (sEdge q i j - lam' m q) * dotC (q j - q i) (v j) =
          -∑ i : Fin 4, ∑ j ∈ univ.erase i,
            m i * m j * (sEdge q i j - lam' m q) * dotC (q j - q i) (v i) := by
        rw [Finset.sum_sigma', Finset.sum_sigma', ← sum_neg_distrib]
        refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [mem_sigma, mem_univ, mem_erase, true_and, and_true] at hp ⊢
          exact hp.symm
        · intro p1 _ p2 _ h
          exact Sigma.ext (congrArg Sigma.snd h) (heq_of_eq (congrArg Sigma.fst h))
        · intro p hp
          simp only [mem_sigma, mem_univ, mem_erase, true_and, and_true] at hp
          exact ⟨⟨p.2, p.1⟩, by simp [hp.symm], rfl⟩
        · intro p _
          dsimp only
          rw [sEdge_symm]
          have : dotC (q p.1 - q p.2) (v p.2) = -dotC (q p.2 - q p.1) (v p.2) := by
            simp only [dotC, Complex.sub_re, Complex.sub_im]; ring
          rw [this]; ring
      rw [hswap, hzero2, neg_zero]
    rw [hsplit, hzero1, hzero2, sub_self] at hpair
    have heq : ∑ e : Fin 6, omegaEdge m q e * dotC (q (eSnd e) - q (eFst e)) (v (eSnd e) - v (eFst e)) =
        ∑ e : Fin 6, m (eFst e) * m (eSnd e) * (sEdge q (eFst e) (eSnd e) - lam' m q) *
          dotC (q (eSnd e) - q (eFst e)) (v (eSnd e) - v (eFst e)) := rfl
    linarith
  have hsum_m : ∑ e : Fin 6,
      m (eFst e) * m (eSnd e) * dotC (q (eSnd e) - q (eFst e)) (v (eSnd e) - v (eFst e)) =
      totMass m * ∑ i : Fin 4, m i * dotC (q i - centreOfMass m q) (v i) := by
    have hpair := sum_edges_eq_half_sum_offdiag
      (fun i j => m i * m j * dotC (q j - q i) (v j - v i))
      (fun i j => by
        have : dotC (q i - q j) (v i - v j) = dotC (q j - q i) (v j - v i) := by
          simp only [dotC, Complex.sub_re, Complex.sub_im]; ring
        rw [this]; ring)
    rw [smul_eq_mul] at hpair
    have hall : ∑ i : Fin 4, ∑ j ∈ univ.erase i, m i * m j * dotC (q j - q i) (v j - v i) =
        ∑ i : Fin 4, ∑ j : Fin 4, m i * m j * dotC (q j - q i) (v j - v i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (mem_univ i), sub_self, sub_self,
        show dotC 0 0 = 0 by simp [dotC], mul_zero, zero_add]
    rw [hall] at hpair
    have hc_re : ∑ j : Fin 4, m j * (q j).re = totMass m * (centreOfMass m q).re := by
      have hM : totMass m ≠ 0 := ne_of_gt (totMass_pos hm)
      unfold centreOfMass totMass at hM ⊢
      simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.re_sum]
      field_simp [hM]
    have hc_im : ∑ j : Fin 4, m j * (q j).im = totMass m * (centreOfMass m q).im := by
      have hM : totMass m ≠ 0 := ne_of_gt (totMass_pos hm)
      unfold centreOfMass totMass at hM ⊢
      simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.im_sum]
      field_simp [hM]
    have hexp : ∑ i : Fin 4, ∑ j : Fin 4, m i * m j * dotC (q j - q i) (v j - v i) =
        2 * totMass m * ∑ i : Fin 4, m i * dotC (q i - centreOfMass m q) (v i) := by
      have h1 : ∀ i j : Fin 4, m i * m j * dotC (q j - q i) (v j - v i) =
          m i * (m j * dotC (q j) (v j)) + (m i * dotC (q i) (v i)) * m j -
          (m i * (q i).re) * (m j * (v j).re) - (m i * (q i).im) * (m j * (v j).im) -
          (m i * (v i).re) * (m j * (q j).re) - (m i * (v i).im) * (m j * (q j).im) := fun i j => by
        simp only [dotC, Complex.sub_re, Complex.sub_im]; ring
      simp_rw [h1, sum_sub_distrib, sum_add_distrib, ← mul_sum,
        ← sum_mul, hc_re, hc_im]
      have hM : ∑ i : Fin 4, m i = totMass m := rfl
      rw [hM]
      have h2 : ∑ i : Fin 4, m i * dotC (q i - centreOfMass m q) (v i) =
          ∑ i : Fin 4, m i * dotC (q i) (v i) -
          (centreOfMass m q).re * ∑ i : Fin 4, m i * (v i).re -
          (centreOfMass m q).im * ∑ i : Fin 4, m i * (v i).im := by
        simp_rw [mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ => by
          simp only [dotC, Complex.sub_re, Complex.sub_im]; ring
      rw [h2]; ring
    linarith
  have hM : totMass m ≠ 0 := ne_of_gt (totMass_pos hm)
  have hsum_om2 : ∑ e : Fin 6,
      2 * omegaEdge m q e * dotC (q (eSnd e) - q (eFst e)) (v (eSnd e) - v (eFst e)) = 0 := by
    have : ∑ e : Fin 6,
        2 * omegaEdge m q e * dotC (q (eSnd e) - q (eFst e)) (v (eSnd e) - v (eFst e)) =
        2 * ∑ e : Fin 6,
          omegaEdge m q e * dotC (q (eSnd e) - q (eFst e)) (v (eSnd e) - v (eFst e)) := by
      rw [mul_sum]; refine sum_congr rfl fun e _ => by ring
    rw [this, hsum_om, mul_zero]
  rw [hsum_om2, zero_add, hsum_m]
  unfold lam'; field_simp [hM]
lemma quadQ_scale_self {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) :
    quadQ m q (fun i => q i - centreOfMass m q) = 3 * potU m q := by
  rw [← quadQB_self, quadQB_scale_left hm hcc]
  have hI : momI m q ≠ 0 := ne_of_gt (momI_pos hm hcc.1)
  have hsum : ∑ i : Fin 4, m i * dotC (q i - centreOfMass m q) (q i - centreOfMass m q) = momI m q := by
    unfold momI
    refine sum_congr rfl fun i _ => by rw [dotC_self]
  rw [hsum]; field_simp [hI]
theorem quadQ_proj_pos_of_boundB_lt_one {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q)
    (hB : ∃ y : ℂ, boundB q y (lam' m q) < 1)
    {v : Fin 4 → ℂ} (hv0 : v 0 = 0) (hv1 : v 1 = 0) (hvne : v ≠ 0) :
    0 < quadQ m q v -
      (3 * potU m q / momI m q ^ 2) *
        (∑ i : Fin 4, m i * dotC (q i - centreOfMass m q) (v i)) ^ 2 := by
  rcases hB with ⟨y, hy⟩
  set c := centreOfMass m q
  set I := momI m q
  set U := potU m q
  have hI : 0 < I := momI_pos hm hcc.1
  set α : ℝ := (∑ i : Fin 4, m i * dotC (q i - c) (v i)) / I
  let w : Fin 4 → ℂ := fun i => v i - α • (q i - c)
  have hQw : quadQ m q w =
      quadQ m q v - (3 * U / I ^ 2) * (∑ i : Fin 4, m i * dotC (q i - c) (v i)) ^ 2 := by
    rw [← quadQB_self]
    dsimp only [w]
    rw [quadQB_sub_left, quadQB_sub_right, quadQB_sub_right, quadQB_smul_left, quadQB_smul_right,
      quadQB_smul_left, quadQB_smul_right, quadQB_symm m q v (fun i => q i - c),
      quadQB_self, quadQB_self, quadQB_scale_left hm hcc, quadQ_scale_self hm hcc]
    have hI0 : I ≠ 0 := ne_of_gt hI
    dsimp only [α, U, I, c]
    field_simp [hI0]; ring
  rw [← hQw]
  have hA : ∀ i : Fin 4, area q i ≠ 0 := by
    have ha := (convexInOrder_iff_areas q).mp hq
    intro i; rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
    · exact ne_of_gt ha.1
    · exact ne_of_lt ha.2.1
    · exact ne_of_gt ha.2.2.1
    · exact ne_of_lt ha.2.2.2
  have hKpos : 0 < quadK m q w := by
    have hKge := quadK_nonneg hm hcc.1 w
    refine lt_of_le_of_ne hKge fun h0 => hvne ?_
    have ⟨a, b, hw⟩ := (quadK_eq_zero_iff hm hA w).mp h0.symm
    have hvi : ∀ i : Fin 4, v i = ((α : ℂ) + (a • Complex.I)) * q i + (b - α • c) := by
      intro i
      have h := hw i; dsimp only [w] at h
      have : v i = (a • Complex.I) * q i + b + α • (q i - c) := by linear_combination h
      rw [this]; simp only [smul_sub, Complex.real_smul]; ring
    have hdiff : ((α : ℂ) + (a • Complex.I)) * (q 1 - q 0) = 0 := by
      have h0' := hvi 0; have h1' := hvi 1
      rw [hv0] at h0'; rw [hv1] at h1'
      linear_combination -h1' + h0'
    have hq01 : q 1 - q 0 ≠ 0 := sub_ne_zero.mpr fun h => absurd (hcc.1 h) (by decide)
    have hcoeff : ((α : ℂ) + (a • Complex.I)) = 0 := (mul_eq_zero.mp hdiff).resolve_right hq01
    have hb : b - α • c = 0 := by
      have h0' := hvi 0; rw [hv0, hcoeff, zero_mul, zero_add] at h0'; exact h0'.symm
    funext i
    rw [hvi i, hcoeff, zero_mul, zero_add, hb]; rfl
  have hge := quadQ_ge_one_sub_boundB_mul_K hm hcc hq y w
  have hpos : 0 < (1 - boundB q y (lam' m q)) * quadK m q w := mul_pos (by linarith) hKpos
  linarith
noncomputable def B0 (q : Fin 4 → ℂ) : ℝ :=
  (1 / 3) * (4 - trM2 q ^ 2 / detM2 q)
noncomputable def WWeight (q : Fin 4 → ℂ) (t : ℝ) : ℝ :=
  ∑ e : Fin 6, dWeight q t e
lemma sum_area_re_zero (q : Fin 4 → ℂ) : ∑ i : Fin 4, area q i * (q i).re = 0 := by
  have := congrArg Complex.re (area_weighted_sum_zero q)
  simpa only [Complex.zero_re, Complex.re_sum, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using this
lemma sum_area_im_zero (q : Fin 4 → ℂ) : ∑ i : Fin 4, area q i * (q i).im = 0 := by
  have := congrArg Complex.im (area_weighted_sum_zero q)
  simpa only [Complex.zero_im, Complex.im_sum, Complex.real_smul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using this
lemma sum_area_dist_sq (q : Fin 4 → ℂ) (i : Fin 4) :
    ∑ j : Fin 4, area q j * ‖q j - q i‖ ^ 2 = trM2 q := by
  have h1 : ∀ j : Fin 4, area q j * ‖q j - q i‖ ^ 2 =
      area q j * ‖q j‖ ^ 2 + ‖q i‖ ^ 2 * area q j -
      2 * (q i).re * (area q j * (q j).re) - 2 * (q i).im * (area q j * (q j).im) := fun j => by
    rw [norm_sub_sq_eq]; unfold dotC; ring
  simp_rw [h1, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    area_sum_zero, sum_area_re_zero, sum_area_im_zero, ← trM2_eq_sum_norm_sq]
  ring
lemma sum_area_REdge_eq_zero (q : Fin 4 → ℂ) :
    ∑ e : Fin 6, area q (eFst e) * area q (eSnd e) * REdge q e = 0 := by
  have hpair := sum_edges_eq_half_sum_offdiag
    (fun i j => area q i * area q j * ‖q j - q i‖ ^ 2)
    (fun i j => by rw [norm_sub_rev]; ring)
  rw [smul_eq_mul] at hpair
  have hall : ∑ i : Fin 4, ∑ j ∈ univ.erase i, area q i * area q j * ‖q j - q i‖ ^ 2 =
      ∑ i : Fin 4, ∑ j : Fin 4, area q i * area q j * ‖q j - q i‖ ^ 2 := by
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (mem_univ i), sub_self, norm_zero, zero_pow (by norm_num),
      mul_zero, zero_add]
  rw [hall] at hpair
  have h0 : ∑ i : Fin 4, ∑ j : Fin 4, area q i * area q j * ‖q j - q i‖ ^ 2 = 0 := by
    have hpull : ∀ i : Fin 4, ∑ j : Fin 4, area q i * area q j * ‖q j - q i‖ ^ 2 =
        area q i * trM2 q := fun i => by
      rw [← sum_area_dist_sq q i, mul_sum]
      refine sum_congr rfl fun j _ => by ring
    simp_rw [hpull, ← sum_mul, area_sum_zero, zero_mul]
  change 2 * ∑ e : Fin 6, area q (eFst e) * area q (eSnd e) * REdge q e = _ at hpair
  linarith
lemma sum_area_REdge_nEdge_eq_zero (q : Fin 4 → ℂ) :
    ∑ e : Fin 6, (area q (eFst e) * area q (eSnd e) * REdge q e) • nEdge q e = 0 := by
  have hpair := sum_edges_eq_half_sum_offdiag
    (fun i j => (area q i * area q j * ‖q j - q i‖ ^ 2) • (q i + q j))
    (fun i j => by rw [norm_sub_rev, add_comm (q j) (q i)]; congr 1; ring)
  have hall : ∑ i : Fin 4, ∑ j ∈ univ.erase i,
      (area q i * area q j * ‖q j - q i‖ ^ 2) • (q i + q j) =
      ∑ i : Fin 4, ∑ j : Fin 4,
      (area q i * area q j * ‖q j - q i‖ ^ 2) • (q i + q j) := by
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (mem_univ i), sub_self, norm_zero, zero_pow (by norm_num),
      mul_zero, zero_smul, zero_add]
  rw [hall] at hpair
  have h0 : ∑ i : Fin 4, ∑ j : Fin 4,
      (area q i * area q j * ‖q j - q i‖ ^ 2) • (q i + q j) = 0 := by
    have hsplit : ∀ i j : Fin 4,
        (area q i * area q j * ‖q j - q i‖ ^ 2) • (q i + q j) =
        (area q j * ‖q j - q i‖ ^ 2) • (area q i • q i) +
        (area q i * ‖q i - q j‖ ^ 2) • (area q j • q j) := fun i j => by
      rw [smul_add, smul_smul, smul_smul, norm_sub_rev]; congr 2 <;> ring
    simp_rw [hsplit, sum_add_distrib]
    have hA : ∑ i : Fin 4, ∑ j : Fin 4, (area q j * ‖q j - q i‖ ^ 2) • (area q i • q i) = 0 := by
      have hi : ∀ i : Fin 4, ∑ j : Fin 4, (area q j * ‖q j - q i‖ ^ 2) • (area q i • q i) =
          trM2 q • (area q i • q i) := fun i => by
        rw [← sum_smul, sum_area_dist_sq]
      simp_rw [hi, ← smul_sum, area_weighted_sum_zero, smul_zero]
    have hB : ∑ i : Fin 4, ∑ j : Fin 4, (area q i * ‖q i - q j‖ ^ 2) • (area q j • q j) = 0 := by
      rw [Finset.sum_comm]
      exact hA
    rw [hA, hB, add_zero]
  rw [h0] at hpair
  exact (smul_eq_zero.mp hpair).resolve_left (by norm_num : (2 : ℝ) ≠ 0)
private lemma sum_area_REdge_nEdge_quad (q : Fin 4 → ℂ) :
    (∑ e : Fin 6, area q (eFst e) * area q (eSnd e) * REdge q e * (nEdge q e).re ^ 2 =
      trM2 q * m2_00 q - 2 * (m2_00 q ^ 2 + m2_01 q ^ 2)) ∧
    (∑ e : Fin 6, area q (eFst e) * area q (eSnd e) * REdge q e * ((nEdge q e).re * (nEdge q e).im) =
      trM2 q * m2_01 q - 2 * (m2_00 q * m2_01 q + m2_01 q * m2_11 q)) ∧
    (∑ e : Fin 6, area q (eFst e) * area q (eSnd e) * REdge q e * (nEdge q e).im ^ 2 =
      trM2 q * m2_11 q - 2 * (m2_01 q ^ 2 + m2_11 q ^ 2)) := by
  have hre := sum_area_re_zero q
  have him := sum_area_im_zero q
  have h00 : ∑ i : Fin 4, area q i * (q i).re ^ 2 = m2_00 q := rfl
  have h01 : ∑ i : Fin 4, area q i * (q i).re * (q i).im = m2_01 q := rfl
  have h11 : ∑ i : Fin 4, area q i * (q i).im ^ 2 = m2_11 q := rfl
  have hgen : ∀ (a b : Fin 4 → ℝ),
      (∑ i, area q i * a i = 0) → (∑ i, area q i * b i = 0) →
      ∑ e : Fin 6, area q (eFst e) * area q (eSnd e) * REdge q e *
        ((a (eFst e) + a (eSnd e)) * (b (eFst e) + b (eSnd e))) =
      trM2 q * (∑ i, area q i * a i * b i) -
      2 * ((∑ i, area q i * a i * (q i).re) * (∑ j, area q j * b j * (q j).re) +
           (∑ i, area q i * a i * (q i).im) * (∑ j, area q j * b j * (q j).im)) := by
    intro a b ha hb
    have hpair := sum_edges_eq_half_sum_offdiag
      (fun i j => area q i * area q j * ‖q j - q i‖ ^ 2 * ((a i + a j) * (b i + b j)))
      (fun i j => by rw [norm_sub_rev]; ring)
    rw [smul_eq_mul] at hpair
    have hall : ∑ i : Fin 4, ∑ j ∈ univ.erase i,
        area q i * area q j * ‖q j - q i‖ ^ 2 * ((a i + a j) * (b i + b j)) =
        ∑ i : Fin 4, ∑ j : Fin 4,
        area q i * area q j * ‖q j - q i‖ ^ 2 * ((a i + a j) * (b i + b j)) := by
      refine sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (mem_univ i), sub_self, norm_zero, zero_pow (by norm_num),
        mul_zero, zero_mul, zero_add]
    rw [hall] at hpair
    have hsplit : ∀ i j : Fin 4,
        area q i * area q j * ‖q j - q i‖ ^ 2 * ((a i + a j) * (b i + b j)) =
        (area q i * a i * b i) * (area q j * ‖q j - q i‖ ^ 2) +
        (area q j * a j * b j) * (area q i * ‖q i - q j‖ ^ 2) +
        area q i * area q j * ‖q j - q i‖ ^ 2 * (a i * b j + a j * b i) := fun i j => by
      rw [norm_sub_rev]; ring
    have hsplit_eq : ∑ i : Fin 4, ∑ j : Fin 4,
        area q i * area q j * ‖q j - q i‖ ^ 2 * ((a i + a j) * (b i + b j)) =
        (∑ i : Fin 4, ∑ j : Fin 4, (area q i * a i * b i) * (area q j * ‖q j - q i‖ ^ 2)) +
        (∑ i : Fin 4, ∑ j : Fin 4, (area q j * a j * b j) * (area q i * ‖q i - q j‖ ^ 2)) +
        (∑ i : Fin 4, ∑ j : Fin 4, area q i * area q j * ‖q j - q i‖ ^ 2 * (a i * b j + a j * b i)) := by
      simp_rw [hsplit, sum_add_distrib]
    have hT1 : ∑ i : Fin 4, ∑ j : Fin 4, (area q i * a i * b i) * (area q j * ‖q j - q i‖ ^ 2) =
        trM2 q * ∑ i : Fin 4, area q i * a i * b i := by
      have hi : ∀ i, ∑ j : Fin 4, (area q i * a i * b i) * (area q j * ‖q j - q i‖ ^ 2) =
          (area q i * a i * b i) * trM2 q := fun i => by
        rw [← mul_sum, sum_area_dist_sq]
      simp_rw [hi, ← sum_mul]; ring
    have hT2 : ∑ i : Fin 4, ∑ j : Fin 4, (area q j * a j * b j) * (area q i * ‖q i - q j‖ ^ 2) =
        trM2 q * ∑ i : Fin 4, area q i * a i * b i := by
      rw [Finset.sum_comm]; exact hT1
    have hcross : ∀ (f g : Fin 4 → ℝ), (∑ i, area q i * f i = 0) → (∑ i, area q i * g i = 0) →
        ∑ i : Fin 4, ∑ j : Fin 4, area q i * area q j * ‖q j - q i‖ ^ 2 * (f i * g j) =
        -2 * ((∑ i, area q i * f i * (q i).re) * (∑ j, area q j * g j * (q j).re) +
              (∑ i, area q i * f i * (q i).im) * (∑ j, area q j * g j * (q j).im)) := by
      intro f g hf hg
      have hexp : ∀ i j : Fin 4, area q i * area q j * ‖q j - q i‖ ^ 2 * (f i * g j) =
          (area q i * f i * ‖q i‖ ^ 2) * (area q j * g j) +
          (area q i * f i) * (area q j * g j * ‖q j‖ ^ 2) -
          2 * ((area q i * f i * (q i).re) * (area q j * g j * (q j).re)) -
          2 * ((area q i * f i * (q i).im) * (area q j * g j * (q j).im)) := fun i j => by
        rw [norm_sub_sq_eq]; unfold dotC; ring
      simp_rw [hexp, sum_sub_distrib, sum_add_distrib, ← mul_sum,
        ← sum_mul, hf, hg]
      ring
    have hT3 : ∑ i : Fin 4, ∑ j : Fin 4,
        area q i * area q j * ‖q j - q i‖ ^ 2 * (a i * b j + a j * b i) =
        -4 * ((∑ i, area q i * a i * (q i).re) * (∑ j, area q j * b j * (q j).re) +
              (∑ i, area q i * a i * (q i).im) * (∑ j, area q j * b j * (q j).im)) := by
      have hs : ∀ i j : Fin 4, area q i * area q j * ‖q j - q i‖ ^ 2 * (a i * b j + a j * b i) =
          area q i * area q j * ‖q j - q i‖ ^ 2 * (a i * b j) +
          area q j * area q i * ‖q i - q j‖ ^ 2 * (b i * a j) := fun i j => by
        rw [norm_sub_rev]; ring
      simp_rw [hs, sum_add_distrib]
      have h1 := hcross a b ha hb
      have h2 : ∑ i : Fin 4, ∑ j : Fin 4, area q j * area q i * ‖q i - q j‖ ^ 2 * (b i * a j) =
          ∑ i : Fin 4, ∑ j : Fin 4, area q i * area q j * ‖q j - q i‖ ^ 2 * (a i * b j) := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      rw [h2, h1]; ring
    have hR : ∑ i : Fin 4, ∑ j : Fin 4,
        area q i * area q j * ‖q j - q i‖ ^ 2 * ((a i + a j) * (b i + b j)) =
        2 * (trM2 q * (∑ i, area q i * a i * b i) -
          2 * ((∑ i, area q i * a i * (q i).re) * (∑ j, area q j * b j * (q j).re) +
               (∑ i, area q i * a i * (q i).im) * (∑ j, area q j * b j * (q j).im))) := by
      simp_rw [hsplit, sum_add_distrib]
      rw [hT1, hT2, hT3]; ring
    rw [hR] at hpair
    change 2 * ∑ e : Fin 6, area q (eFst e) * area q (eSnd e) * REdge q e *
      ((a (eFst e) + a (eSnd e)) * (b (eFst e) + b (eSnd e))) = _ at hpair
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have h := hgen (fun i => (q i).re) (fun i => (q i).re) hre hre
    have hsq : ∀ e : Fin 6, (nEdge q e).re ^ 2 = ((q (eFst e)).re + (q (eSnd e)).re) *
        ((q (eFst e)).re + (q (eSnd e)).re) := fun e => by
      simp only [nEdge, Complex.add_re]; ring
    simp_rw [hsq]; rw [h]
    have h1 : ∑ i : Fin 4, area q i * (q i).re * (q i).re = m2_00 q := by
      unfold m2_00; refine sum_congr rfl fun i _ => by ring
    rw [h1, h01]; ring
  · have h := hgen (fun i => (q i).re) (fun i => (q i).im) hre him
    have hsq : ∀ e : Fin 6, (nEdge q e).re * (nEdge q e).im =
        ((q (eFst e)).re + (q (eSnd e)).re) * ((q (eFst e)).im + (q (eSnd e)).im) := fun e => by
      simp only [nEdge, Complex.add_re, Complex.add_im]
    simp_rw [hsq]; rw [h]
    have h1 : ∑ i : Fin 4, area q i * (q i).re * (q i).re = m2_00 q := by
      unfold m2_00; refine sum_congr rfl fun i _ => by ring
    have h2 : ∑ i : Fin 4, area q i * (q i).im * (q i).re = m2_01 q := by
      unfold m2_01; refine sum_congr rfl fun i _ => by ring
    have h3 : ∑ i : Fin 4, area q i * (q i).im * (q i).im = m2_11 q := by
      unfold m2_11; refine sum_congr rfl fun i _ => by ring
    rw [h01, h1, h2, h3]
  · have h := hgen (fun i => (q i).im) (fun i => (q i).im) him him
    have hsq : ∀ e : Fin 6, (nEdge q e).im ^ 2 = ((q (eFst e)).im + (q (eSnd e)).im) *
        ((q (eFst e)).im + (q (eSnd e)).im) := fun e => by
      simp only [nEdge, Complex.add_im]; ring
    simp_rw [hsq]; rw [h]
    have h2 : ∑ i : Fin 4, area q i * (q i).im * (q i).re = m2_01 q := by
      unfold m2_01; refine sum_congr rfl fun i _ => by ring
    have h3 : ∑ i : Fin 4, area q i * (q i).im * (q i).im = m2_11 q := by
      unfold m2_11; refine sum_congr rfl fun i _ => by ring
    rw [h2, h3]; ring
lemma boundB_zero {q : Fin 4 → ℂ} (hdet : detM2 q ≠ 0) (y : ℂ) :
    boundB q y 0 = B0 q := by
  unfold boundB dWeight
  have h1 : ∀ e : Fin 6,
      (1 / 3) * (0 * rEdge q e ^ 3 - 1) * area q (eFst e) * area q (eSnd e) * REdge q e *
        ‖invM2 q (nEdge q e - y)‖ ^ 2 =
      -(1 / 3) * (area q (eFst e) * area q (eSnd e) * REdge q e * ‖invM2 q (nEdge q e)‖ ^ 2 -
        2 * (area q (eFst e) * area q (eSnd e) * REdge q e) * dotC (invM2 q (nEdge q e)) (invM2 q y) +
        (area q (eFst e) * area q (eSnd e) * REdge q e) * ‖invM2 q y‖ ^ 2) := fun e => by
    rw [invM2_sub, norm_sub_sq_eq]; ring
  simp_rw [h1, ← mul_sum, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, sum_area_REdge_eq_zero, zero_mul, add_zero]
  have hlin : ∑ e : Fin 6, 2 * (area q (eFst e) * area q (eSnd e) * REdge q e) *
      dotC (invM2 q (nEdge q e)) (invM2 q y) = 0 := by
    have hdot_sum : ∀ (s : Finset (Fin 6)) (f : Fin 6 → ℂ) (u : ℂ),
        dotC (∑ e ∈ s, f e) u = ∑ e ∈ s, dotC (f e) u := by
      intro s f u; induction s using Finset.induction_on with
      | empty => simp [dotC]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dotC_add_left, ih]
    have hinv0 : ∑ e : Fin 6, (area q (eFst e) * area q (eSnd e) * REdge q e) •
        invM2 q (nEdge q e) = 0 := by
      have h := congrArg (invM2 q) (sum_area_REdge_nEdge_eq_zero q)
      rw [invM2_sum, show invM2 q 0 = 0 by
        unfold invM2; apply Complex.ext <;> simp [Complex.real_smul]] at h
      rw [← h]
      exact sum_congr rfl fun e _ => (invM2_smul q _ _).symm
    have h2 := congrArg (fun z => 2 * dotC z (invM2 q y)) hinv0
    rw [hdot_sum, show dotC 0 (invM2 q y) = 0 by simp [dotC], mul_zero, mul_sum] at h2
    rw [← h2]
    refine sum_congr rfl fun e _ => by rw [dotC_smul_left]; ring
  rw [hlin, sub_zero]
  have hinv_norm : ∀ z : ℂ, ‖invM2 q z‖ ^ 2 =
      (detM2 q)⁻¹ ^ 2 * ((m2_11 q ^ 2 + m2_01 q ^ 2) * z.re ^ 2 -
        2 * m2_01 q * (m2_00 q + m2_11 q) * (z.re * z.im) +
        (m2_00 q ^ 2 + m2_01 q ^ 2) * z.im ^ 2) := fun z => by
    rw [← normSqC_eq_sq_norm]
    simp only [invM2, normSqC, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  simp_rw [hinv_norm]
  have hq := sum_area_REdge_nEdge_quad q
  have hsplit : ∑ e : Fin 6, area q (eFst e) * area q (eSnd e) * REdge q e *
      ((detM2 q)⁻¹ ^ 2 * ((m2_11 q ^ 2 + m2_01 q ^ 2) * (nEdge q e).re ^ 2 -
        2 * m2_01 q * (m2_00 q + m2_11 q) * ((nEdge q e).re * (nEdge q e).im) +
        (m2_00 q ^ 2 + m2_01 q ^ 2) * (nEdge q e).im ^ 2)) =
      (detM2 q)⁻¹ ^ 2 * ((m2_11 q ^ 2 + m2_01 q ^ 2) *
        (∑ e : Fin 6, area q (eFst e) * area q (eSnd e) * REdge q e * (nEdge q e).re ^ 2) -
        2 * m2_01 q * (m2_00 q + m2_11 q) *
        (∑ e : Fin 6, area q (eFst e) * area q (eSnd e) * REdge q e * ((nEdge q e).re * (nEdge q e).im)) +
        (m2_00 q ^ 2 + m2_01 q ^ 2) *
        (∑ e : Fin 6, area q (eFst e) * area q (eSnd e) * REdge q e * (nEdge q e).im ^ 2)) := by
    simp_rw [mul_sum]
    rw [← sum_sub_distrib, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun e _ => by ring
  rw [hsplit, hq.1, hq.2.1, hq.2.2]
  unfold detM2 at hdet
  unfold B0 trM2 detM2
  field_simp [hdet]; ring
lemma B0_ge_four_thirds {q : Fin 4 → ℂ} (hq : ConvexInOrder q) : 4 / 3 ≤ B0 q := by
  unfold B0
  have hdet : detM2 q < 0 := detM2_neg_of_convex hq
  have hnonpos : trM2 q ^ 2 / detM2 q ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hdet.le
  linarith
lemma boundB_affine (q : Fin 4 → ℂ) (y : ℂ) (t : ℝ) :
    boundB q y t = boundB q y 0 +
      t * ∑ e : Fin 6, (1 / 3) * rEdge q e ^ 3 * area q (eFst e) * area q (eSnd e) * REdge q e *
        ‖invM2 q (nEdge q e - y)‖ ^ 2 := by
  unfold boundB dWeight
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => by ring
lemma boundB_affine_ratio {q : Fin 4 → ℂ} (hdet : detM2 q ≠ 0) (y : ℂ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) :
    boundB q y t₂ = boundB q y t₁ + (t₂ / t₁ - 1) * (boundB q y t₁ - B0 q) := by
  rw [boundB_affine q y t₂, boundB_affine q y t₁, boundB_zero hdet y]
  field_simp [ht₁]; ring
lemma WWeight_eq (q : Fin 4 → ℂ) (t : ℝ) :
    WWeight q t = (t / 3) * ∑ e : Fin 6, area q (eFst e) * area q (eSnd e) * rEdge q e ^ 5 := by
  unfold WWeight dWeight REdge
  have h1 : ∀ e : Fin 6,
      (1 / 3) * (t * rEdge q e ^ 3 - 1) * area q (eFst e) * area q (eSnd e) * rEdge q e ^ 2 =
      (t / 3) * (area q (eFst e) * area q (eSnd e) * rEdge q e ^ 5) -
      (1 / 3) * (area q (eFst e) * area q (eSnd e) * REdge q e) := fun e => by
    unfold REdge; ring
  simp_rw [h1, sum_sub_distrib, ← mul_sum, sum_area_REdge_eq_zero, mul_zero, sub_zero]
lemma boundB_segment (q : Fin 4 → ℂ) (y₀ y₁ : ℂ) (θ t : ℝ) :
    boundB q ((1 - θ) • y₀ + θ • y₁) t =
      (1 - θ) * boundB q y₀ t + θ * boundB q y₁ t -
      θ * (1 - θ) * WWeight q t * ‖invM2 q (y₁ - y₀)‖ ^ 2 := by
  unfold boundB WWeight
  have hpt : ∀ e : Fin 6,
      ‖invM2 q (nEdge q e - ((1 - θ) • y₀ + θ • y₁))‖ ^ 2 =
      (1 - θ) * ‖invM2 q (nEdge q e - y₀)‖ ^ 2 + θ * ‖invM2 q (nEdge q e - y₁)‖ ^ 2 -
      θ * (1 - θ) * ‖invM2 q (y₁ - y₀)‖ ^ 2 := fun e => by
    set u := invM2 q (nEdge q e - y₀)
    set v := invM2 q (nEdge q e - y₁)
    have hdiff : invM2 q (nEdge q e - ((1 - θ) • y₀ + θ • y₁)) = (1 - θ) • u + θ • v := by
      dsimp only [u, v]
      rw [← invM2_smul, ← invM2_smul, ← invM2_add]
      congr 1; simp only [smul_sub, sub_smul, one_smul]; abel
    have hsub : invM2 q (y₁ - y₀) = u - v := by
      dsimp only [u, v]; rw [← invM2_sub]; congr 1; ring
    rw [hdiff, hsub, ← normSqC_eq_sq_norm, ← normSqC_eq_sq_norm, ← normSqC_eq_sq_norm,
      ← normSqC_eq_sq_norm]
    simp only [normSqC, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    ring
  have hdist : ∀ e : Fin 6, dWeight q t e * ‖invM2 q (nEdge q e - ((1 - θ) • y₀ + θ • y₁))‖ ^ 2 =
      dWeight q t e * ((1 - θ) * ‖invM2 q (nEdge q e - y₀)‖ ^ 2) +
      dWeight q t e * (θ * ‖invM2 q (nEdge q e - y₁)‖ ^ 2) -
      dWeight q t e * (θ * (1 - θ) * ‖invM2 q (y₁ - y₀)‖ ^ 2) := fun e => by
    rw [hpt e]; ring
  simp_rw [hdist]
  rw [sum_sub_distrib, sum_add_distrib]
  have h1 : ∑ e : Fin 6, dWeight q t e * ((1 - θ) * ‖invM2 q (nEdge q e - y₀)‖ ^ 2) =
      (1 - θ) * ∑ e : Fin 6, dWeight q t e * ‖invM2 q (nEdge q e - y₀)‖ ^ 2 := by
    rw [mul_sum]; refine sum_congr rfl fun e _ => by ring
  have h2 : ∑ e : Fin 6, dWeight q t e * (θ * ‖invM2 q (nEdge q e - y₁)‖ ^ 2) =
      θ * ∑ e : Fin 6, dWeight q t e * ‖invM2 q (nEdge q e - y₁)‖ ^ 2 := by
    rw [mul_sum]; refine sum_congr rfl fun e _ => by ring
  have h3 : ∑ e : Fin 6, dWeight q t e * (θ * (1 - θ) * ‖invM2 q (y₁ - y₀)‖ ^ 2) =
      (∑ e : Fin 6, dWeight q t e) * (θ * (1 - θ) * ‖invM2 q (y₁ - y₀)‖ ^ 2) := by
    rw [sum_mul]
  rw [h1, h2, h3]; ring
lemma boundB_decrease {q : Fin 4 → ℂ} (hq : ConvexInOrder q) (y : ℂ) {t₀ t : ℝ}
    (ht₀ : 0 < t₀) (hle : t₀ ≤ t) (hB : boundB q y t₀ < 4 / 3) :
    boundB q y t ≤ boundB q y t₀ := by
  have hdet : detM2 q ≠ 0 := detM2_ne_zero_of_convex hq
  rw [boundB_affine_ratio hdet y (ne_of_gt ht₀)]
  have hB0 : 4 / 3 ≤ B0 q := B0_ge_four_thirds hq
  have hrat : 0 ≤ t / t₀ - 1 := by rw [sub_nonneg, one_le_div ht₀]; exact hle
  nlinarith
lemma sum_area_REdge_sq (q : Fin 4 → ℂ) :
    ∑ e : Fin 6, area q (eFst e) * area q (eSnd e) * REdge q e ^ 2 =
      3 * trM2 q ^ 2 - 4 * detM2 q := by
  have hpair := sum_edges_eq_half_sum_offdiag
    (fun i j => area q i * area q j * (‖q j - q i‖ ^ 2) ^ 2)
    (fun i j => by rw [norm_sub_rev]; ring)
  rw [smul_eq_mul] at hpair
  have hall : ∑ i : Fin 4, ∑ j ∈ univ.erase i, area q i * area q j * (‖q j - q i‖ ^ 2) ^ 2 =
      ∑ i : Fin 4, ∑ j : Fin 4, area q i * area q j * (‖q j - q i‖ ^ 2) ^ 2 := by
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (mem_univ i), sub_self, norm_zero, zero_pow (by norm_num),
      zero_pow (by norm_num), mul_zero, zero_add]
  rw [hall] at hpair
  have hs := area_sum_zero q
  have hre := sum_area_re_zero q
  have him := sum_area_im_zero q
  have h00 : ∑ i : Fin 4, area q i * (q i).re ^ 2 = m2_00 q := rfl
  have h01 : ∑ i : Fin 4, area q i * (q i).re * (q i).im = m2_01 q := rfl
  have h11 : ∑ i : Fin 4, area q i * (q i).im ^ 2 = m2_11 q := rfl
  have htr : ∑ i : Fin 4, area q i * ‖q i‖ ^ 2 = trM2 q := (trM2_eq_sum_norm_sq q).symm
  have hexp : ∀ i j : Fin 4, area q i * area q j * (‖q j - q i‖ ^ 2) ^ 2 =
      (area q i * (‖q i‖ ^ 2) ^ 2) * area q j +
      area q i * (area q j * (‖q j‖ ^ 2) ^ 2) +
      2 * ((area q i * ‖q i‖ ^ 2) * (area q j * ‖q j‖ ^ 2)) -
      4 * ((area q i * ‖q i‖ ^ 2 * (q i).re) * (area q j * (q j).re)) -
      4 * ((area q i * ‖q i‖ ^ 2 * (q i).im) * (area q j * (q j).im)) -
      4 * ((area q i * (q i).re) * (area q j * ‖q j‖ ^ 2 * (q j).re)) -
      4 * ((area q i * (q i).im) * (area q j * ‖q j‖ ^ 2 * (q j).im)) +
      4 * ((area q i * (q i).re ^ 2) * (area q j * (q j).re ^ 2)) +
      4 * ((area q i * (q i).im ^ 2) * (area q j * (q j).im ^ 2)) +
      8 * ((area q i * (q i).re * (q i).im) * (area q j * (q j).re * (q j).im)) := fun i j => by
    rw [norm_sub_sq_eq]; unfold dotC; ring
  have hR : ∑ i : Fin 4, ∑ j : Fin 4, area q i * area q j * (‖q j - q i‖ ^ 2) ^ 2 =
      2 * (3 * trM2 q ^ 2 - 4 * detM2 q) := by
    simp only [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      ← sum_mul, hs, hre, him, htr, h00, h01, h11]
    unfold trM2 detM2; ring
  rw [hR] at hpair
  change 2 * ∑ e : Fin 6, area q (eFst e) * area q (eSnd e) * REdge q e ^ 2 = _ at hpair
  linarith
noncomputable def cotR (x : ℝ) : ℝ := cos x / sin x
noncomputable def cscSq (x : ℝ) : ℝ := (sin x ^ 2)⁻¹
noncomputable def angBetween (u v : ℂ) : ℝ :=
  Real.arccos (dotC u v / (‖u‖ * ‖v‖))
lemma norm_pos_of_cross_pos {u v : ℂ} (h : 0 < cross u v) : 0 < ‖u‖ ∧ 0 < ‖v‖ := by
  constructor
  · exact norm_pos_iff.mpr fun hu => by rw [hu] at h; simp [cross] at h
  · exact norm_pos_iff.mpr fun hv => by rw [hv] at h; simp [cross] at h
lemma abs_dot_div_lt_one {u v : ℂ} (h : 0 < cross u v) :
    -1 < dotC u v / (‖u‖ * ‖v‖) ∧ dotC u v / (‖u‖ * ‖v‖) < 1 := by
  have ⟨hu, hv⟩ := norm_pos_of_cross_pos h
  have hp : 0 < ‖u‖ * ‖v‖ := mul_pos hu hv
  have hsq : dotC u v ^ 2 < (‖u‖ * ‖v‖) ^ 2 := by
    have hid := dotC_sq_add_cross_sq u v
    have hc : 0 < cross u v ^ 2 := sq_pos_of_pos h
    nlinarith
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> nlinarith [sq_nonneg (dotC u v + ‖u‖ * ‖v‖), sq_nonneg (dotC u v - ‖u‖ * ‖v‖)]
lemma angBetween_pos {u v : ℂ} (h : 0 < cross u v) : 0 < angBetween u v := by
  unfold angBetween
  rw [Real.arccos_pos]
  exact (abs_dot_div_lt_one h).2
lemma angBetween_lt_pi {u v : ℂ} (h : 0 < cross u v) : angBetween u v < pi := by
  unfold angBetween
  rw [Real.arccos_lt_pi]
  exact (abs_dot_div_lt_one h).1
lemma cos_angBetween {u v : ℂ} (h : 0 < cross u v) :
    cos (angBetween u v) = dotC u v / (‖u‖ * ‖v‖) := by
  unfold angBetween
  have hb := abs_dot_div_lt_one h
  exact Real.cos_arccos hb.1.le hb.2.le
lemma sin_angBetween {u v : ℂ} (h : 0 < cross u v) :
    sin (angBetween u v) = cross u v / (‖u‖ * ‖v‖) := by
  unfold angBetween
  rw [Real.sin_arccos]
  have ⟨hu, hv⟩ := norm_pos_of_cross_pos h
  have hp : 0 < ‖u‖ * ‖v‖ := mul_pos hu hv
  have h1 : 1 - (dotC u v / (‖u‖ * ‖v‖)) ^ 2 = (cross u v / (‖u‖ * ‖v‖)) ^ 2 := by
    have hid := dotC_sq_add_cross_sq u v
    field_simp [ne_of_gt hp]; linarith
  rw [h1, Real.sqrt_sq (div_nonneg h.le hp.le)]
lemma sin_angBetween_pos {u v : ℂ} (h : 0 < cross u v) : 0 < sin (angBetween u v) := by
  rw [sin_angBetween h]
  have ⟨hu, hv⟩ := norm_pos_of_cross_pos h
  exact div_pos h (mul_pos hu hv)
lemma cotR_angBetween {u v : ℂ} (h : 0 < cross u v) :
    cotR (angBetween u v) = dotC u v / cross u v := by
  unfold cotR
  rw [cos_angBetween h, sin_angBetween h]
  have ⟨hu, hv⟩ := norm_pos_of_cross_pos h
  have hp : ‖u‖ * ‖v‖ ≠ 0 := ne_of_gt (mul_pos hu hv)
  have hc : cross u v ≠ 0 := ne_of_gt h
  field_simp [hp, hc]
lemma angBetween_smul_left {c : ℝ} (hc : 0 < c) {u v : ℂ} :
    angBetween (c • u) v = angBetween u v := by
  unfold angBetween
  rw [dotC_smul_left, norm_smul, Real.norm_of_nonneg hc.le]
  congr 1; field_simp [ne_of_gt hc]
lemma angBetween_smul_right {c : ℝ} (hc : 0 < c) {u v : ℂ} :
    angBetween u (c • v) = angBetween u v := by
  unfold angBetween
  rw [dotC_smul_right, norm_smul, Real.norm_of_nonneg hc.le]
  congr 1; field_simp [ne_of_gt hc]
lemma exp_angBetween {u v : ℂ} (h : 0 < cross u v) :
    Complex.exp ((angBetween u v : ℂ) * Complex.I) * (‖u‖⁻¹ • u) = ‖v‖⁻¹ • v := by
  have ⟨hu, hv⟩ := norm_pos_of_cross_pos h
  have hu0 : ‖u‖ ≠ 0 := ne_of_gt hu
  have hv0 : ‖v‖ ≠ 0 := ne_of_gt hv
  have hu2 : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := normSqC_eq_sq_norm u
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    cos_angBetween h, sin_angBetween h]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.real_smul, zero_mul, mul_zero,
      mul_one, sub_zero, add_zero, dotC, cross]
    field_simp [hu0, hv0]
    linear_combination v.re * hu2
  · simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.real_smul, zero_mul, mul_zero,
      mul_one, sub_zero, add_zero, dotC, cross]
    field_simp [hu0, hv0]
    linear_combination v.im * hu2
lemma exp_mul_I_eq_one_iff_exists_int (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) = 1 ↔ ∃ k : ℤ, θ = k * (2 * pi) := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have h1 : (θ : ℂ) = (n : ℂ) * (2 * pi) := by
      have : ((θ : ℂ) - (n : ℂ) * (2 * pi)) * Complex.I = 0 := by linear_combination hn
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hI)
    exact_mod_cast h1
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast; ring
lemma angBetween_add {u v w : ℂ} (huv : 0 < cross u v) (hvw : 0 < cross v w)
    (huw : 0 < cross u w) :
    angBetween u v + angBetween v w = angBetween u w := by
  have e1 := exp_angBetween huv
  have e2 := exp_angBetween hvw
  have e3 := exp_angBetween huw
  have hu_ne : (‖u‖⁻¹ • u) ≠ 0 := by
    have hu := (norm_pos_of_cross_pos huv).1
    exact smul_ne_zero (inv_ne_zero (ne_of_gt hu)) (norm_pos_iff.mp hu)
  have hexp : Complex.exp (((angBetween u v + angBetween v w - angBetween u w : ℝ) : ℂ) * Complex.I) = 1 := by
    have hprod : Complex.exp (((angBetween u v + angBetween v w : ℝ) : ℂ) * Complex.I) * (‖u‖⁻¹ • u) =
        Complex.exp ((angBetween u w : ℂ) * Complex.I) * (‖u‖⁻¹ • u) := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc, mul_left_comm, e1, e2, e3]
    have hEq := mul_right_cancel₀ hu_ne hprod
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hEq, div_self (Complex.exp_ne_zero _)]
  rcases (exp_mul_I_eq_one_iff_exists_int _).mp hexp with ⟨k, hk⟩
  have h1 := angBetween_pos huv; have h2 := angBetween_lt_pi huv
  have h3 := angBetween_pos hvw; have h4 := angBetween_lt_pi hvw
  have h5 := angBetween_pos huw; have h6 := angBetween_lt_pi huw
  have hpi : 0 < pi := Real.pi_pos
  have hk_gt : (-1 : ℤ) < k := by
    have : (-1 : ℝ) * (2 * pi) < (k : ℝ) * (2 * pi) := by linarith
    have : (-1 : ℝ) < (k : ℝ) := lt_of_mul_lt_mul_right this (by positivity)
    exact_mod_cast this
  have hk_lt : k < (1 : ℤ) := by
    have : (k : ℝ) * (2 * pi) < (1 : ℝ) * (2 * pi) := by linarith
    have : (k : ℝ) < (1 : ℝ) := lt_of_mul_lt_mul_right this (by positivity)
    exact_mod_cast this
  have hk0 : k = 0 := by omega
  rw [hk0] at hk; simp at hk; linarith
lemma triangle_angle_sum {A B C : ℂ} (h : 0 < cross (B - A) (C - A)) :
    angBetween (B - A) (C - A) + angBetween (C - B) (A - B) + angBetween (A - C) (B - C) =
      pi := by
  have hB : 0 < cross (C - B) (A - B) := by
    have : cross (C - B) (A - B) = cross (B - A) (C - A) := by
      simp only [cross, Complex.sub_re, Complex.sub_im]; ring
    rwa [this]
  have hC : 0 < cross (A - C) (B - C) := by
    have : cross (A - C) (B - C) = cross (B - A) (C - A) := by
      simp only [cross, Complex.sub_re, Complex.sub_im]; ring
    rwa [this]
  set θA := angBetween (B - A) (C - A)
  set θB := angBetween (C - B) (A - B)
  set θC := angBetween (A - C) (B - C)
  let e1 : ℂ := ‖B - A‖⁻¹ • (B - A)
  let e2 : ℂ := ‖C - B‖⁻¹ • (C - B)
  let e3 : ℂ := ‖A - C‖⁻¹ • (A - C)
  have hflip : ∀ z : ℂ, ‖-z‖⁻¹ • (-z) = -(‖z‖⁻¹ • z) := fun z => by
    rw [norm_neg, smul_neg]
  have step1 : Complex.exp (((pi - θB : ℝ) : ℂ) * Complex.I) * e1 = e2 := by
    have h1 := exp_angBetween hB
    have hAB : ‖A - B‖⁻¹ • (A - B) = -e1 := by
      have : A - B = -(B - A) := by ring
      rw [this, hflip]
    rw [hAB] at h1
    have hpi : Complex.exp ((pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hpi]
    have hnz : Complex.exp ((θB : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    calc (-1 / Complex.exp ((θB : ℂ) * Complex.I)) * e1
        = (Complex.exp ((θB : ℂ) * Complex.I))⁻¹ * (-e1) := by ring
      _ = (Complex.exp ((θB : ℂ) * Complex.I))⁻¹ *
            (Complex.exp ((θB : ℂ) * Complex.I) * e2) := by rw [← h1]
      _ = e2 := by rw [← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
  have step2 : Complex.exp (((pi - θC : ℝ) : ℂ) * Complex.I) * e2 = e3 := by
    have h1 := exp_angBetween hC
    have hBC : ‖B - C‖⁻¹ • (B - C) = -e2 := by
      have : B - C = -(C - B) := by ring
      rw [this, hflip]
    rw [hBC] at h1
    have hpi : Complex.exp ((pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hpi]
    have hnz : Complex.exp ((θC : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    calc (-1 / Complex.exp ((θC : ℂ) * Complex.I)) * e2
        = (Complex.exp ((θC : ℂ) * Complex.I))⁻¹ * (-e2) := by ring
      _ = (Complex.exp ((θC : ℂ) * Complex.I))⁻¹ *
            (Complex.exp ((θC : ℂ) * Complex.I) * e3) := by rw [← h1]
      _ = e3 := by rw [← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
  have step3 : Complex.exp (((pi - θA : ℝ) : ℂ) * Complex.I) * e3 = e1 := by
    have h1 := exp_angBetween h
    have hCA : ‖C - A‖⁻¹ • (C - A) = -e3 := by
      have : C - A = -(A - C) := by ring
      rw [this, hflip]
    rw [hCA] at h1
    have hpi : Complex.exp ((pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hpi]
    have hnz : Complex.exp ((θA : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    calc (-1 / Complex.exp ((θA : ℂ) * Complex.I)) * e3
        = (Complex.exp ((θA : ℂ) * Complex.I))⁻¹ * (-e3) := by ring
      _ = (Complex.exp ((θA : ℂ) * Complex.I))⁻¹ *
            (Complex.exp ((θA : ℂ) * Complex.I) * e1) := by rw [← h1]
      _ = e1 := by rw [← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
  have he1_ne : e1 ≠ 0 := by
    have hu := (norm_pos_of_cross_pos h).1
    exact smul_ne_zero (inv_ne_zero (ne_of_gt hu)) (norm_pos_iff.mp hu)
  have hcyc : Complex.exp (((3 * pi - (θA + θB + θC) : ℝ) : ℂ) * Complex.I) = 1 := by
    have hprod : Complex.exp (((3 * pi - (θA + θB + θC) : ℝ) : ℂ) * Complex.I) * e1 = 1 * e1 := by
      have hsum : ((3 * pi - (θA + θB + θC) : ℝ) : ℂ) * Complex.I =
          ((pi - θA : ℝ) : ℂ) * Complex.I +
          ((pi - θB : ℝ) : ℂ) * Complex.I +
          ((pi - θC : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hsum, Complex.exp_add, Complex.exp_add, mul_assoc, mul_assoc,
        show Complex.exp (((pi - θC : ℝ) : ℂ) * Complex.I) * e1 =
            Complex.exp (((pi - θC : ℝ) : ℂ) * Complex.I) * e1 from rfl]
      calc Complex.exp (((pi - θA : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (((pi - θB : ℝ) : ℂ) * Complex.I) *
              (Complex.exp (((pi - θC : ℝ) : ℂ) * Complex.I) * e1))
          = Complex.exp (((pi - θA : ℝ) : ℂ) * Complex.I) *
              (Complex.exp (((pi - θC : ℝ) : ℂ) * Complex.I) *
                (Complex.exp (((pi - θB : ℝ) : ℂ) * Complex.I) * e1)) := by ring
        _ = Complex.exp (((pi - θA : ℝ) : ℂ) * Complex.I) *
              (Complex.exp (((pi - θC : ℝ) : ℂ) * Complex.I) * e2) := by rw [step1]
        _ = Complex.exp (((pi - θA : ℝ) : ℂ) * Complex.I) * e3 := by rw [step2]
        _ = e1 := step3
        _ = 1 * e1 := (one_mul _).symm
    exact mul_right_cancel₀ he1_ne hprod
  rcases (exp_mul_I_eq_one_iff_exists_int _).mp hcyc with ⟨k, hk⟩
  have hA1 := angBetween_pos h; have hA2 := angBetween_lt_pi h
  have hB1 := angBetween_pos hB; have hB2 := angBetween_lt_pi hB
  have hC1 := angBetween_pos hC; have hC2 := angBetween_lt_pi hC
  have hpi : 0 < pi := Real.pi_pos
  have hk_gt : (0 : ℤ) < k := by
    have : (0 : ℝ) < (k : ℝ) * (2 * pi) := by linarith
    have : (0 : ℝ) < (k : ℝ) := pos_of_mul_pos_left this (by positivity)
    exact_mod_cast this
  have hk_lt : k < (2 : ℤ) := by
    have : (k : ℝ) * (2 * pi) < (2 : ℝ) * (2 * pi) := by linarith
    have : (k : ℝ) < (2 : ℝ) := lt_of_mul_lt_mul_right this (by positivity)
    exact_mod_cast this
  have hk1 : k = 1 := by omega
  rw [hk1] at hk; norm_num at hk; linarith
noncomputable def rO (q : Fin 4 → ℂ) (l : Fin 4) : ℝ :=
  ‖q l - diagCross q‖
noncomputable def psi (q : Fin 4 → ℂ) : ℝ :=
  (rO q 0 * rO q 2) / (rO q 1 * rO q 3)
noncomputable def gamma (q : Fin 4 → ℂ) : ℝ :=
  angBetween (q 0 - diagCross q) (q 1 - diagCross q)
noncomputable def angV (q : Fin 4 → ℂ) (l : Fin 4) : ℝ :=
  angBetween (q (l + 1) - q l) (q (l - 1) - q l)
noncomputable def a13 (q : Fin 4 → ℂ) : ℝ :=
  (1 / 2) * (cotR (angV q 0) - cotR (angV q 2))
noncomputable def a24 (q : Fin 4 → ℂ) : ℝ :=
  (1 / 2) * (cotR (angV q 1) - cotR (angV q 3))
lemma diagCross_vecs {q : Fin 4 → ℂ} (hq : ConvexInOrder q) :
    let S := area q 0 + area q 2
    q 0 - diagCross q = (area q 2 / S) • (q 0 - q 2) ∧
    q 2 - diagCross q = -(area q 0 / S) • (q 0 - q 2) ∧
    q 1 - diagCross q = ((-area q 3) / S) • (q 1 - q 3) ∧
    q 3 - diagCross q = -((-area q 1) / S) • (q 1 - q 3) := by
  have ha := (convexInOrder_iff_areas q).mp hq
  set S := area q 0 + area q 2
  have hS : 0 < S := by linarith [ha.1, ha.2.2.1]
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hS' : (-area q 1) + (-area q 3) = S := by
    have h := area_sum_zero q; rw [Fin.sum_univ_four] at h; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold diagCross
    dsimp only [S] at hS0 ⊢
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      field_simp [hS0]; ring
    · simp only [Complex.sub_im, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      field_simp [hS0]; ring
  · unfold diagCross
    dsimp only [S] at hS0 ⊢
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      field_simp [hS0]; ring
    · simp only [Complex.sub_im, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      field_simp [hS0]; ring
  · rw [diagCross_eq_other, hS']
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      field_simp [hS0]; rw [← hS']; ring
    · simp only [Complex.sub_im, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      field_simp [hS0]; rw [← hS']; ring
  · rw [diagCross_eq_other, hS']
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      field_simp [hS0]; rw [← hS']; ring
    · simp only [Complex.sub_im, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      field_simp [hS0]; rw [← hS']; ring
lemma rO_formulas {q : Fin 4 → ℂ} (hq : ConvexInOrder q) :
    let S := area q 0 + area q 2
    rO q 0 = (area q 2 / S) * rEdge q 4 ∧
    rO q 2 = (area q 0 / S) * rEdge q 4 ∧
    rO q 1 = ((-area q 3) / S) * rEdge q 5 ∧
    rO q 3 = ((-area q 1) / S) * rEdge q 5 := by
  have ha := (convexInOrder_iff_areas q).mp hq
  have hv := diagCross_vecs hq
  set S := area q 0 + area q 2
  have hS : 0 < S := by linarith [ha.1, ha.2.2.1]
  have h1p : 0 < -area q 1 := by linarith [ha.2.1]
  have h3p : 0 < -area q 3 := by linarith [ha.2.2.2]
  unfold rO rEdge
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hv.1, norm_smul, Real.norm_of_nonneg (div_nonneg ha.2.2.1.le hS.le), norm_sub_rev]; rfl
  · rw [hv.2.1, neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg ha.1.le hS.le),
      norm_sub_rev]; rfl
  · rw [hv.2.2.1, norm_smul, Real.norm_of_nonneg (div_nonneg h3p.le hS.le), norm_sub_rev]; rfl
  · rw [hv.2.2.2, neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg h1p.le hS.le),
      norm_sub_rev]; rfl
lemma rO_pos {q : Fin 4 → ℂ} (hq : ConvexInOrder q) (l : Fin 4) : 0 < rO q l := by
  have hf := rO_formulas hq
  have ha := (convexInOrder_iff_areas q).mp hq
  have hinj := convexInOrder_injective hq
  have hS : 0 < area q 0 + area q 2 := by linarith [ha.1, ha.2.2.1]
  have hr4 : 0 < rEdge q 4 := rEdge_pos_of_inj hinj 4
  have hr5 : 0 < rEdge q 5 := rEdge_pos_of_inj hinj 5
  have h1p : 0 < -area q 1 := by linarith [ha.2.1]
  have h3p : 0 < -area q 3 := by linarith [ha.2.2.2]
  rcases fin4_eq_cases l with rfl | rfl | rfl | rfl
  · rw [hf.1]; exact mul_pos (div_pos ha.2.2.1 hS) hr4
  · rw [hf.2.2.1]; exact mul_pos (div_pos h3p hS) hr5
  · rw [hf.2.1]; exact mul_pos (div_pos ha.1 hS) hr4
  · rw [hf.2.2.2]; exact mul_pos (div_pos h1p hS) hr5
lemma rO_sum_02 {q : Fin 4 → ℂ} (hq : ConvexInOrder q) : rO q 0 + rO q 2 = rEdge q 4 := by
  have hf := rO_formulas hq
  have ha := (convexInOrder_iff_areas q).mp hq
  have hS : area q 0 + area q 2 ≠ 0 := ne_of_gt (by linarith [ha.1, ha.2.2.1])
  rw [hf.1, hf.2.1]; field_simp [hS]; ring
lemma rO_sum_13 {q : Fin 4 → ℂ} (hq : ConvexInOrder q) : rO q 1 + rO q 3 = rEdge q 5 := by
  have hf := rO_formulas hq
  have ha := (convexInOrder_iff_areas q).mp hq
  have hS : area q 0 + area q 2 ≠ 0 := ne_of_gt (by linarith [ha.1, ha.2.2.1])
  have hS' : (-area q 1) + (-area q 3) = area q 0 + area q 2 := by
    have h := area_sum_zero q; rw [Fin.sum_univ_four] at h; linarith
  rw [hf.2.2.1, hf.2.2.2]; field_simp [hS]; linear_combination rEdge q 5 * hS'
lemma psi_pos {q : Fin 4 → ℂ} (hq : ConvexInOrder q) : 0 < psi q :=
  div_pos (mul_pos (rO_pos hq 0) (rO_pos hq 2)) (mul_pos (rO_pos hq 1) (rO_pos hq 3))
lemma cross_O0_O1_pos {q : Fin 4 → ℂ} (hq : ConvexInOrder q) :
    0 < cross (q 0 - diagCross q) (q 1 - diagCross q) := by
  have hv := diagCross_vecs hq
  have ha := (convexInOrder_iff_areas q).mp hq
  set S := area q 0 + area q 2
  have hS : 0 < S := by linarith [ha.1, ha.2.2.1]
  have h2p : 0 < area q 2 := ha.2.2.1
  have h3p : 0 < -area q 3 := by linarith [ha.2.2.2]
  rw [hv.1, hv.2.2.1, cross_smul_left, cross_smul_right]
  have hc : cross (q 0 - q 2) (q 1 - q 3) = 2 * S := by
    dsimp only [S]
    simp only [area_zero, area_two, triArea, cross, Complex.sub_re, Complex.sub_im]; ring
  rw [hc]
  positivity
lemma gamma_pos {q : Fin 4 → ℂ} (hq : ConvexInOrder q) : 0 < gamma q :=
  angBetween_pos (cross_O0_O1_pos hq)
lemma gamma_lt_pi {q : Fin 4 → ℂ} (hq : ConvexInOrder q) : gamma q < pi :=
  angBetween_lt_pi (cross_O0_O1_pos hq)
lemma sin_gamma_pos {q : Fin 4 → ℂ} (hq : ConvexInOrder q) : 0 < sin (gamma q) :=
  sin_angBetween_pos (cross_O0_O1_pos hq)
lemma cross_vertex_pos {q : Fin 4 → ℂ} (hq : ConvexInOrder q) (l : Fin 4) :
    0 < cross (q (l + 1) - q l) (q (l - 1) - q l) := by
  have ha := (convexInOrder_iff_areas q).mp hq
  rcases fin4_eq_cases l with rfl | rfl | rfl | rfl
  · have h : cross (q (0 + 1) - q 0) (q (0 - 1) - q 0) = 2 * area q 2 := by
      change cross (q 1 - q 0) (q 3 - q 0) = 2 * area q 2
      simp only [area_two, triArea]; ring
    rw [h]; linarith [ha.2.2.1]
  · have h : cross (q (1 + 1) - q 1) (q (1 - 1) - q 1) = -2 * area q 3 := by
      change cross (q 2 - q 1) (q 0 - q 1) = -2 * area q 3
      simp only [area_three, triArea, cross, Complex.sub_re, Complex.sub_im]; ring
    rw [h]; linarith [ha.2.2.2]
  · have h : cross (q (2 + 1) - q 2) (q (2 - 1) - q 2) = 2 * area q 0 := by
      change cross (q 3 - q 2) (q 1 - q 2) = 2 * area q 0
      simp only [area_zero, triArea, cross, Complex.sub_re, Complex.sub_im]; ring
    rw [h]; linarith [ha.1]
  · have h : cross (q (3 + 1) - q 3) (q (3 - 1) - q 3) = -2 * area q 1 := by
      change cross (q 0 - q 3) (q 2 - q 3) = -2 * area q 1
      simp only [area_one, triArea, cross, Complex.sub_re, Complex.sub_im]; ring
    rw [h]; linarith [ha.2.1]
lemma angV_pos {q : Fin 4 → ℂ} (hq : ConvexInOrder q) (l : Fin 4) : 0 < angV q l :=
  angBetween_pos (cross_vertex_pos hq l)
lemma angV_lt_pi {q : Fin 4 → ℂ} (hq : ConvexInOrder q) (l : Fin 4) : angV q l < pi :=
  angBetween_lt_pi (cross_vertex_pos hq l)
lemma sin_angV_pos {q : Fin 4 → ℂ} (hq : ConvexInOrder q) (l : Fin 4) :
    0 < sin (angV q l) :=
  sin_angBetween_pos (cross_vertex_pos hq l)
lemma quad_angle_sum {q : Fin 4 → ℂ} (hq : ConvexInOrder q) :
    angV q 0 + angV q 1 + angV q 2 + angV q 3 = 2 * pi := by
  have ha := (convexInOrder_iff_areas q).mp hq
  have hcr012 : 0 < cross (q 1 - q 0) (q 2 - q 0) := by
    have : cross (q 1 - q 0) (q 2 - q 0) = -2 * area q 3 := by simp only [area_three, triArea]; ring
    linarith [ha.2.2.2]
  have hcr023 : 0 < cross (q 2 - q 0) (q 3 - q 0) := by
    have : cross (q 2 - q 0) (q 3 - q 0) = -2 * area q 1 := by simp only [area_one, triArea]; ring
    linarith [ha.2.1]
  have hcr013 : 0 < cross (q 1 - q 0) (q 3 - q 0) := cross_vertex_pos hq 0
  have hcr230 : 0 < cross (q 3 - q 2) (q 0 - q 2) := by
    have : cross (q 3 - q 2) (q 0 - q 2) = -2 * area q 1 := by
      simp only [area_one, triArea, cross, Complex.sub_re, Complex.sub_im]; ring
    linarith [ha.2.1]
  have hcr201 : 0 < cross (q 0 - q 2) (q 1 - q 2) := by
    have : cross (q 0 - q 2) (q 1 - q 2) = -2 * area q 3 := by
      simp only [area_three, triArea, cross, Complex.sub_re, Complex.sub_im]; ring
    linarith [ha.2.2.2]
  have hcr231 : 0 < cross (q 3 - q 2) (q 1 - q 2) := cross_vertex_pos hq 2
  have hsplit0 : angBetween (q 1 - q 0) (q 2 - q 0) + angBetween (q 2 - q 0) (q 3 - q 0) =
      angV q 0 := angBetween_add hcr012 hcr023 hcr013
  have hsplit2 : angBetween (q 3 - q 2) (q 0 - q 2) + angBetween (q 0 - q 2) (q 1 - q 2) =
      angV q 2 := angBetween_add hcr230 hcr201 hcr231
  have ht1 := triangle_angle_sum hcr012
  have ht2 := triangle_angle_sum hcr023
  change angBetween (q 1 - q 0) (q 2 - q 0) + angV q 1 + angBetween (q 0 - q 2) (q 1 - q 2) =
    pi at ht1
  change angBetween (q 2 - q 0) (q 3 - q 0) + angBetween (q 3 - q 2) (q 0 - q 2) + angV q 3 =
    pi at ht2
  linarith
lemma area_eq_diag_rO_sin_gamma {q : Fin 4 → ℂ} (hq : ConvexInOrder q) :
    area q 0 = (1 / 2) * rEdge q 5 * rO q 2 * sin (gamma q) ∧
    -area q 1 = (1 / 2) * rEdge q 4 * rO q 3 * sin (gamma q) ∧
    area q 2 = (1 / 2) * rEdge q 5 * rO q 0 * sin (gamma q) ∧
    -area q 3 = (1 / 2) * rEdge q 4 * rO q 1 * sin (gamma q) := by
  have hv := diagCross_vecs hq
  have hf := rO_formulas hq
  have ha := (convexInOrder_iff_areas q).mp hq
  set S := area q 0 + area q 2
  have hS : 0 < S := by linarith [ha.1, ha.2.2.1]
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hsin : sin (gamma q) = 2 * S / (rEdge q 4 * rEdge q 5) := by
    unfold gamma
    rw [sin_angBetween (cross_O0_O1_pos hq)]
    change cross (q 0 - diagCross q) (q 1 - diagCross q) / (rO q 0 * rO q 1) = _
    rw [hv.1, hv.2.2.1, cross_smul_left, cross_smul_right, hf.1, hf.2.2.1]
    have hc : cross (q 0 - q 2) (q 1 - q 3) = 2 * S := by
      dsimp only [S]
      simp only [area_zero, area_two, triArea, cross, Complex.sub_re, Complex.sub_im]; ring
    rw [hc]
    have h2 : area q 2 ≠ 0 := ne_of_gt ha.2.2.1
    have h3 : area q 3 ≠ 0 := ne_of_lt ha.2.2.2
    have hr4 : rEdge q 4 ≠ 0 := rEdge_ne_zero_of_inj (convexInOrder_injective hq) 4
    have hr5 : rEdge q 5 ≠ 0 := rEdge_ne_zero_of_inj (convexInOrder_injective hq) 5
    dsimp only [S] at hS0 ⊢
    field_simp [hS0, h2, h3, hr4, hr5]
  have hr4 : rEdge q 4 ≠ 0 := rEdge_ne_zero_of_inj (convexInOrder_injective hq) 4
  have hr5 : rEdge q 5 ≠ 0 := rEdge_ne_zero_of_inj (convexInOrder_injective hq) 5
  rw [hsin, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2]
  dsimp only [S] at hS0 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hS0, hr4, hr5]
lemma sin_angV_eq {q : Fin 4 → ℂ} (hq : ConvexInOrder q) :
    sin (angV q 0) = 2 * area q 2 / (rEdge q 0 * rEdge q 3) ∧
    sin (angV q 1) = 2 * (-area q 3) / (rEdge q 0 * rEdge q 1) ∧
    sin (angV q 2) = 2 * area q 0 / (rEdge q 1 * rEdge q 2) ∧
    sin (angV q 3) = 2 * (-area q 1) / (rEdge q 2 * rEdge q 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold angV; rw [sin_angBetween (cross_vertex_pos hq 0)]
    change cross (q 1 - q 0) (q 3 - q 0) / (‖q 1 - q 0‖ * ‖q 3 - q 0‖) = _
    have hc : cross (q 1 - q 0) (q 3 - q 0) = 2 * area q 2 := by simp only [area_two, triArea]; ring
    rw [hc]; rfl
  · unfold angV; rw [sin_angBetween (cross_vertex_pos hq 1)]
    change cross (q 2 - q 1) (q 0 - q 1) / (‖q 2 - q 1‖ * ‖q 0 - q 1‖) = _
    have hc : cross (q 2 - q 1) (q 0 - q 1) = 2 * (-area q 3) := by
      simp only [area_three, triArea, cross, Complex.sub_re, Complex.sub_im]; ring
    rw [hc, norm_sub_rev (q 0) (q 1), mul_comm ‖q 2 - q 1‖]; rfl
  · unfold angV; rw [sin_angBetween (cross_vertex_pos hq 2)]
    change cross (q 3 - q 2) (q 1 - q 2) / (‖q 3 - q 2‖ * ‖q 1 - q 2‖) = _
    have hc : cross (q 3 - q 2) (q 1 - q 2) = 2 * area q 0 := by
      simp only [area_zero, triArea, cross, Complex.sub_re, Complex.sub_im]; ring
    rw [hc, norm_sub_rev (q 1) (q 2), mul_comm ‖q 3 - q 2‖]; rfl
  · unfold angV; rw [sin_angBetween (cross_vertex_pos hq 3)]
    change cross (q 0 - q 3) (q 2 - q 3) / (‖q 0 - q 3‖ * ‖q 2 - q 3‖) = _
    have hc : cross (q 0 - q 3) (q 2 - q 3) = 2 * (-area q 1) := by
      simp only [area_one, triArea, cross, Complex.sub_re, Complex.sub_im]; ring
    rw [hc, norm_sub_rev (q 0) (q 3), norm_sub_rev (q 2) (q 3), mul_comm ‖q 3 - q 0‖]; rfl
lemma side_law_of_cosines {q : Fin 4 → ℂ} (hq : ConvexInOrder q) :
    REdge q 0 = rO q 0 ^ 2 + rO q 1 ^ 2 - 2 * rO q 0 * rO q 1 * cos (gamma q) ∧
    REdge q 1 = rO q 1 ^ 2 + rO q 2 ^ 2 + 2 * rO q 1 * rO q 2 * cos (gamma q) ∧
    REdge q 2 = rO q 2 ^ 2 + rO q 3 ^ 2 - 2 * rO q 2 * rO q 3 * cos (gamma q) ∧
    REdge q 3 = rO q 0 ^ 2 + rO q 3 ^ 2 + 2 * rO q 0 * rO q 3 * cos (gamma q) := by
  have hv := diagCross_vecs hq
  have hf := rO_formulas hq
  have ha := (convexInOrder_iff_areas q).mp hq
  have hO0 : 0 < rO q 0 := rO_pos hq 0
  have hO1 : 0 < rO q 1 := rO_pos hq 1
  have hcos : dotC (q 0 - diagCross q) (q 1 - diagCross q) = rO q 0 * rO q 1 * cos (gamma q) := by
    unfold gamma; rw [cos_angBetween (cross_O0_O1_pos hq)]
    change _ = rO q 0 * rO q 1 * (dotC (q 0 - diagCross q) (q 1 - diagCross q) / (rO q 0 * rO q 1))
    field_simp [ne_of_gt hO0, ne_of_gt hO1]
  have hO2_vec : q 2 - diagCross q = (-(rO q 2 / rO q 0)) • (q 0 - diagCross q) := by
    have hS : area q 0 + area q 2 ≠ 0 := ne_of_gt (by linarith [ha.1, ha.2.2.1])
    have hr4 : rEdge q 4 ≠ 0 := rEdge_ne_zero_of_inj (convexInOrder_injective hq) 4
    have h2 : area q 2 ≠ 0 := ne_of_gt ha.2.2.1
    rw [hv.1, hv.2.1, hf.1, hf.2.1, smul_smul]
    congr 1; field_simp [hS, hr4, h2]
  have hO3_vec : q 3 - diagCross q = (-(rO q 3 / rO q 1)) • (q 1 - diagCross q) := by
    have hS : area q 0 + area q 2 ≠ 0 := ne_of_gt (by linarith [ha.1, ha.2.2.1])
    have hr5 : rEdge q 5 ≠ 0 := rEdge_ne_zero_of_inj (convexInOrder_injective hq) 5
    have h3p : area q 3 ≠ 0 := ne_of_lt ha.2.2.2
    rw [hv.2.2.1, hv.2.2.2, hf.2.2.1, hf.2.2.2, smul_smul]
    congr 1; field_simp [hS, hr5, h3p]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold REdge rEdge
    have hsub : q (eSnd 0) - q (eFst 0) = (q 1 - diagCross q) - (q 0 - diagCross q) := by
      change q 1 - q 0 = _; ring
    rw [hsub, norm_sub_sq_eq, dotC_comm, hcos]; unfold rO; ring
  · unfold REdge rEdge
    have hsub : q (eSnd 1) - q (eFst 1) = (q 2 - diagCross q) - (q 1 - diagCross q) := by
      change q 2 - q 1 = _; ring
    rw [hsub, norm_sub_sq_eq]
    have hd : dotC (q 2 - diagCross q) (q 1 - diagCross q) =
        -(rO q 2 * rO q 1 * cos (gamma q)) := by
      rw [hO2_vec, dotC_smul_left, hcos]; field_simp [ne_of_gt hO0]
    rw [hd]; unfold rO; ring
  · unfold REdge rEdge
    have hsub : q (eSnd 2) - q (eFst 2) = (q 3 - diagCross q) - (q 2 - diagCross q) := by
      change q 3 - q 2 = _; ring
    rw [hsub, norm_sub_sq_eq]
    have hd : dotC (q 3 - diagCross q) (q 2 - diagCross q) =
        rO q 3 * rO q 2 * cos (gamma q) := by
      rw [hO3_vec, hO2_vec, dotC_smul_left, dotC_smul_right, dotC_comm, hcos]
      field_simp [ne_of_gt hO0, ne_of_gt hO1]
    rw [hd]; unfold rO; ring
  · unfold REdge rEdge
    have hsub : q (eSnd 3) - q (eFst 3) = (q 3 - diagCross q) - (q 0 - diagCross q) := by
      change q 3 - q 0 = _; ring
    rw [hsub, norm_sub_sq_eq]
    have hd : dotC (q 3 - diagCross q) (q 0 - diagCross q) =
        -(rO q 0 * rO q 3 * cos (gamma q)) := by
      rw [hO3_vec, dotC_smul_left, dotC_comm, hcos]
      field_simp [ne_of_gt hO1]
    rw [hd]; unfold rO; ring
lemma stewart_ids {q : Fin 4 → ℂ} (hq : ConvexInOrder q) :
    rO q 2 * REdge q 0 + rO q 0 * REdge q 1 = rEdge q 4 * (rO q 1 ^ 2 + rO q 0 * rO q 2) ∧
    rO q 2 * REdge q 3 + rO q 0 * REdge q 2 = rEdge q 4 * (rO q 3 ^ 2 + rO q 0 * rO q 2) ∧
    rO q 3 * REdge q 0 + rO q 1 * REdge q 3 = rEdge q 5 * (rO q 0 ^ 2 + rO q 1 * rO q 3) ∧
    rO q 3 * REdge q 1 + rO q 1 * REdge q 2 = rEdge q 5 * (rO q 2 ^ 2 + rO q 1 * rO q 3) := by
  have hl := side_law_of_cosines hq
  have hs02 := rO_sum_02 hq
  have hs13 := rO_sum_13 hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hl.1, hl.2.1, ← hs02]; ring
  · rw [hl.2.2.2, hl.2.2.1, ← hs02]; ring
  · rw [hl.1, hl.2.2.2, ← hs13]; ring
  · rw [hl.2.1, hl.2.2.1, ← hs13]; ring
lemma stewart_lt_diag_sq {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q) :
    rO q 1 ^ 2 + rO q 0 * rO q 2 < REdge q 5 ∧
    rO q 3 ^ 2 + rO q 0 * rO q 2 < REdge q 5 ∧
    rO q 0 ^ 2 + rO q 1 * rO q 3 < REdge q 4 ∧
    rO q 2 ^ 2 + rO q 1 * rO q 3 < REdge q 4 := by
  have hst := stewart_ids hq
  have hs02 := rO_sum_02 hq
  have hs13 := rO_sum_13 hq
  have hO0 := rO_pos hq 0; have hO1 := rO_pos hq 1
  have hO2 := rO_pos hq 2; have hO3 := rO_pos hq 3
  have hR_lt : ∀ (es ed : Fin 6), es.val < 4 → 4 ≤ ed.val → REdge q es < REdge q ed := fun es ed h1 h2 => by
    have h := convex_cc_side_lt_diag hm hcc hq es ed h1 h2
    unfold REdge rEdge
    nlinarith [norm_nonneg (q (eSnd es) - q (eFst es)), norm_nonneg (q (eSnd ed) - q (eFst ed))]
  have h05 := hR_lt 0 5 (by decide) (by decide)
  have h15 := hR_lt 1 5 (by decide) (by decide)
  have h25 := hR_lt 2 5 (by decide) (by decide)
  have h35 := hR_lt 3 5 (by decide) (by decide)
  have h04 := hR_lt 0 4 (by decide) (by decide)
  have h14 := hR_lt 1 4 (by decide) (by decide)
  have h24 := hR_lt 2 4 (by decide) (by decide)
  have h34 := hR_lt 3 4 (by decide) (by decide)
  have hr4 := rEdge_pos_of_inj hcc.1 4
  have hr5 := rEdge_pos_of_inj hcc.1 5
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : rEdge q 4 * (rO q 1 ^ 2 + rO q 0 * rO q 2) < rEdge q 4 * REdge q 5 := by
      rw [← hst.1, ← hs02]; nlinarith [h05, h15]
    nlinarith
  · have : rEdge q 4 * (rO q 3 ^ 2 + rO q 0 * rO q 2) < rEdge q 4 * REdge q 5 := by
      rw [← hst.2.1, ← hs02]; nlinarith [h35, h25]
    nlinarith
  · have : rEdge q 5 * (rO q 0 ^ 2 + rO q 1 * rO q 3) < rEdge q 5 * REdge q 4 := by
      rw [← hst.2.2.1, ← hs13]; nlinarith [h04, h34]
    nlinarith
  · have : rEdge q 5 * (rO q 2 ^ 2 + rO q 1 * rO q 3) < rEdge q 5 * REdge q 4 := by
      rw [← hst.2.2.2, ← hs13]; nlinarith [h14, h24]
    nlinarith
lemma psi_bounds {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q) :
    1 / 3 < psi q ∧ psi q < 3 := by
  have hlt := stewart_lt_diag_sq hm hcc hq
  have hs02 := rO_sum_02 hq
  have hs13 := rO_sum_13 hq
  have hO0 := rO_pos hq 0; have hO1 := rO_pos hq 1
  have hO2 := rO_pos hq 2; have hO3 := rO_pos hq 3
  have hR4 : REdge q 4 = (rO q 0 + rO q 2) ^ 2 := by unfold REdge; rw [hs02]
  have hR5 : REdge q 5 = (rO q 1 + rO q 3) ^ 2 := by unfold REdge; rw [hs13]
  have h1 : rO q 0 * rO q 2 < rO q 3 * (rO q 3 + 2 * rO q 1) := by linarith [hlt.1, hR5]
  have h2 : rO q 0 * rO q 2 < rO q 1 * (rO q 1 + 2 * rO q 3) := by linarith [hlt.2.1, hR5]
  have h3 : rO q 1 * rO q 3 < rO q 2 * (rO q 2 + 2 * rO q 0) := by linarith [hlt.2.2.1, hR4]
  have h4 : rO q 1 * rO q 3 < rO q 0 * (rO q 0 + 2 * rO q 2) := by linarith [hlt.2.2.2, hR4]
  unfold psi
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) (mul_pos hO1 hO3)]
    rcases le_total (rO q 0) (rO q 2) with hle | hle <;> nlinarith
  · rw [div_lt_iff₀ (mul_pos hO1 hO3)]
    rcases le_total (rO q 1) (rO q 3) with hle | hle <;> nlinarith
lemma angV_gt_pi_div_three {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q) (l : Fin 4) :
    pi / 3 < angV q l := by
  have hcos_lt : ∀ {u v : ℂ}, 0 < cross u v → ‖u‖ < ‖v - u‖ → ‖v‖ < ‖v - u‖ →
      pi / 3 < angBetween u v := by
    intro u v hcr hu hv
    have ⟨hup, hvp⟩ := norm_pos_of_cross_pos hcr
    have hlaw : 2 * dotC u v = ‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖v - u‖ ^ 2 := by
      have h := norm_sub_sq_eq v u; rw [dotC_comm] at h; linarith
    have hdot : dotC u v / (‖u‖ * ‖v‖) < 1 / 2 := by
      rw [div_lt_div_iff₀ (mul_pos hup hvp) (by norm_num)]
      rcases le_total ‖u‖ ‖v‖ with hle | hle <;> nlinarith
    have hcos : cos (angBetween u v) < cos (pi / 3) := by
      rw [cos_angBetween hcr, Real.cos_pi_div_three]; exact hdot
    have h1 := angBetween_pos hcr; have h2 := angBetween_lt_pi hcr
    by_contra hle; push Not at hle
    have := Real.strictAntiOn_cos.antitoneOn ⟨h1.le, h2.le⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hle
    linarith
  have hsd := convex_cc_side_lt_diag hm hcc hq
  rcases fin4_eq_cases l with rfl | rfl | rfl | rfl
  · refine hcos_lt (cross_vertex_pos hq 0) ?_ ?_
    · change ‖q 1 - q 0‖ < ‖(q 3 - q 0) - (q 1 - q 0)‖
      rw [show (q 3 - q 0) - (q 1 - q 0) = q 3 - q 1 by ring]
      exact hsd 0 5 (by decide) (by decide)
    · change ‖q 3 - q 0‖ < ‖(q 3 - q 0) - (q 1 - q 0)‖
      rw [show (q 3 - q 0) - (q 1 - q 0) = q 3 - q 1 by ring]
      exact hsd 3 5 (by decide) (by decide)
  · refine hcos_lt (cross_vertex_pos hq 1) ?_ ?_
    · change ‖q 2 - q 1‖ < ‖(q 0 - q 1) - (q 2 - q 1)‖
      rw [show (q 0 - q 1) - (q 2 - q 1) = -(q 2 - q 0) by ring, norm_neg]
      exact hsd 1 4 (by decide) (by decide)
    · change ‖q 0 - q 1‖ < ‖(q 0 - q 1) - (q 2 - q 1)‖
      rw [show (q 0 - q 1) - (q 2 - q 1) = -(q 2 - q 0) by ring, norm_neg, norm_sub_rev]
      exact hsd 0 4 (by decide) (by decide)
  · refine hcos_lt (cross_vertex_pos hq 2) ?_ ?_
    · change ‖q 3 - q 2‖ < ‖(q 1 - q 2) - (q 3 - q 2)‖
      rw [show (q 1 - q 2) - (q 3 - q 2) = -(q 3 - q 1) by ring, norm_neg]
      exact hsd 2 5 (by decide) (by decide)
    · change ‖q 1 - q 2‖ < ‖(q 1 - q 2) - (q 3 - q 2)‖
      rw [show (q 1 - q 2) - (q 3 - q 2) = -(q 3 - q 1) by ring, norm_neg, norm_sub_rev]
      exact hsd 1 5 (by decide) (by decide)
  · refine hcos_lt (cross_vertex_pos hq 3) ?_ ?_
    · change ‖q 0 - q 3‖ < ‖(q 2 - q 3) - (q 0 - q 3)‖
      rw [show (q 2 - q 3) - (q 0 - q 3) = q 2 - q 0 by ring, norm_sub_rev]
      exact hsd 3 4 (by decide) (by decide)
    · change ‖q 2 - q 3‖ < ‖(q 2 - q 3) - (q 0 - q 3)‖
      rw [show (q 2 - q 3) - (q 0 - q 3) = q 2 - q 0 by ring, norm_sub_rev]
      exact hsd 2 4 (by decide) (by decide)
lemma cotR_angV_formulas {q : Fin 4 → ℂ} (hq : ConvexInOrder q) :
    cotR (angV q 0) = (rO q 0 - rO q 1 * rO q 3 / rO q 0 - (rO q 1 - rO q 3) * cos (gamma q)) /
      (rEdge q 5 * sin (gamma q)) ∧
    cotR (angV q 2) = (rO q 2 - rO q 1 * rO q 3 / rO q 2 + (rO q 1 - rO q 3) * cos (gamma q)) /
      (rEdge q 5 * sin (gamma q)) ∧
    cotR (angV q 1) = (rO q 1 - rO q 0 * rO q 2 / rO q 1 - (rO q 0 - rO q 2) * cos (gamma q)) /
      (rEdge q 4 * sin (gamma q)) ∧
    cotR (angV q 3) = (rO q 3 - rO q 0 * rO q 2 / rO q 3 + (rO q 0 - rO q 2) * cos (gamma q)) /
      (rEdge q 4 * sin (gamma q)) := by
  have hl := side_law_of_cosines hq
  have har := area_eq_diag_rO_sin_gamma hq
  have hs02 := rO_sum_02 hq
  have hs13 := rO_sum_13 hq
  have hR4 : REdge q 4 = (rO q 0 + rO q 2) ^ 2 := by unfold REdge; rw [hs02]
  have hR5 : REdge q 5 = (rO q 1 + rO q 3) ^ 2 := by unfold REdge; rw [hs13]
  have hO0 : rO q 0 ≠ 0 := ne_of_gt (rO_pos hq 0)
  have hO1 : rO q 1 ≠ 0 := ne_of_gt (rO_pos hq 1)
  have hO2 : rO q 2 ≠ 0 := ne_of_gt (rO_pos hq 2)
  have hO3 : rO q 3 ≠ 0 := ne_of_gt (rO_pos hq 3)
  have hr4 : rEdge q 4 ≠ 0 := rEdge_ne_zero_of_inj (convexInOrder_injective hq) 4
  have hr5 : rEdge q 5 ≠ 0 := rEdge_ne_zero_of_inj (convexInOrder_injective hq) 5
  have hsg : sin (gamma q) ≠ 0 := ne_of_gt (sin_gamma_pos hq)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold angV; rw [cotR_angBetween (cross_vertex_pos hq 0)]
    change dotC (q 1 - q 0) (q 3 - q 0) / cross (q 1 - q 0) (q 3 - q 0) = _
    have hdot : 2 * dotC (q 1 - q 0) (q 3 - q 0) = REdge q 0 + REdge q 3 - REdge q 5 := by
      have h := norm_sub_sq_eq (q 3 - q 0) (q 1 - q 0)
      rw [show (q 3 - q 0) - (q 1 - q 0) = q 3 - q 1 by ring, dotC_comm] at h
      unfold REdge rEdge; change _ = ‖q 1 - q 0‖ ^ 2 + ‖q 3 - q 0‖ ^ 2 - ‖q 3 - q 1‖ ^ 2; linarith
    have hcr : cross (q 1 - q 0) (q 3 - q 0) = 2 * area q 2 := by simp only [area_two, triArea]; ring
    rw [hcr, har.2.2.1]
    have hnum : dotC (q 1 - q 0) (q 3 - q 0) =
        rO q 0 ^ 2 - rO q 1 * rO q 3 - rO q 0 * (rO q 1 - rO q 3) * cos (gamma q) := by
      linarith [hdot, hl.1, hl.2.2.2, hR5]
    rw [hnum]; field_simp [hO0, hr5, hsg]
  · unfold angV; rw [cotR_angBetween (cross_vertex_pos hq 2)]
    change dotC (q 3 - q 2) (q 1 - q 2) / cross (q 3 - q 2) (q 1 - q 2) = _
    have hdot : 2 * dotC (q 3 - q 2) (q 1 - q 2) = REdge q 2 + REdge q 1 - REdge q 5 := by
      have h := norm_sub_sq_eq (q 3 - q 2) (q 1 - q 2)
      rw [show (q 3 - q 2) - (q 1 - q 2) = q 3 - q 1 by ring, norm_sub_rev (q 1) (q 2)] at h
      unfold REdge rEdge; change _ = ‖q 3 - q 2‖ ^ 2 + ‖q 2 - q 1‖ ^ 2 - ‖q 3 - q 1‖ ^ 2; linarith
    have hcr : cross (q 3 - q 2) (q 1 - q 2) = 2 * area q 0 := by
      simp only [area_zero, triArea, cross, Complex.sub_re, Complex.sub_im]; ring
    rw [hcr, har.1]
    have hnum : dotC (q 3 - q 2) (q 1 - q 2) =
        rO q 2 ^ 2 - rO q 1 * rO q 3 + rO q 2 * (rO q 1 - rO q 3) * cos (gamma q) := by
      linarith [hdot, hl.2.1, hl.2.2.1, hR5]
    rw [hnum]; field_simp [hO2, hr5, hsg]
  · unfold angV; rw [cotR_angBetween (cross_vertex_pos hq 1)]
    change dotC (q 2 - q 1) (q 0 - q 1) / cross (q 2 - q 1) (q 0 - q 1) = _
    have hdot : 2 * dotC (q 2 - q 1) (q 0 - q 1) = REdge q 1 + REdge q 0 - REdge q 4 := by
      have h := norm_sub_sq_eq (q 2 - q 1) (q 0 - q 1)
      rw [show (q 2 - q 1) - (q 0 - q 1) = q 2 - q 0 by ring, norm_sub_rev (q 0) (q 1)] at h
      unfold REdge rEdge; change _ = ‖q 2 - q 1‖ ^ 2 + ‖q 1 - q 0‖ ^ 2 - ‖q 2 - q 0‖ ^ 2; linarith
    have hcr : cross (q 2 - q 1) (q 0 - q 1) = 2 * (-area q 3) := by
      simp only [area_three, triArea, cross, Complex.sub_re, Complex.sub_im]; ring
    rw [hcr, har.2.2.2]
    have hnum : dotC (q 2 - q 1) (q 0 - q 1) =
        rO q 1 ^ 2 - rO q 0 * rO q 2 - rO q 1 * (rO q 0 - rO q 2) * cos (gamma q) := by
      linarith [hdot, hl.1, hl.2.1, hR4]
    rw [hnum]; field_simp [hO1, hr4, hsg]
  · unfold angV; rw [cotR_angBetween (cross_vertex_pos hq 3)]
    change dotC (q 0 - q 3) (q 2 - q 3) / cross (q 0 - q 3) (q 2 - q 3) = _
    have hdot : 2 * dotC (q 0 - q 3) (q 2 - q 3) = REdge q 3 + REdge q 2 - REdge q 4 := by
      have h := norm_sub_sq_eq (q 2 - q 3) (q 0 - q 3)
      rw [show (q 2 - q 3) - (q 0 - q 3) = q 2 - q 0 by ring, dotC_comm,
        norm_sub_rev (q 0) (q 3), norm_sub_rev (q 2) (q 3)] at h
      unfold REdge rEdge; change _ = ‖q 3 - q 0‖ ^ 2 + ‖q 3 - q 2‖ ^ 2 - ‖q 2 - q 0‖ ^ 2; linarith
    have hcr : cross (q 0 - q 3) (q 2 - q 3) = 2 * (-area q 1) := by
      simp only [area_one, triArea, cross, Complex.sub_re, Complex.sub_im]; ring
    rw [hcr, har.2.1]
    have hnum : dotC (q 0 - q 3) (q 2 - q 3) =
        rO q 3 ^ 2 - rO q 0 * rO q 2 + rO q 3 * (rO q 0 - rO q 2) * cos (gamma q) := by
      linarith [hdot, hl.2.2.1, hl.2.2.2, hR4]
    rw [hnum]; field_simp [hO3, hr4, hsg]
lemma cotR_sums_and_diffs {q : Fin 4 → ℂ} (hq : ConvexInOrder q) :
    cotR (angV q 0) + cotR (angV q 2) = rEdge q 4 * (1 - 1 / psi q) / (rEdge q 5 * sin (gamma q)) ∧
    cotR (angV q 1) + cotR (angV q 3) = -(rEdge q 5 * (psi q - 1)) / (rEdge q 4 * sin (gamma q)) ∧
    2 * rEdge q 5 * sin (gamma q) * a13 q =
      (1 + 1 / psi q) * (rO q 0 - rO q 2) - 2 * cos (gamma q) * (rO q 1 - rO q 3) ∧
    2 * rEdge q 4 * sin (gamma q) * a24 q =
      (1 + psi q) * (rO q 1 - rO q 3) - 2 * cos (gamma q) * (rO q 0 - rO q 2) := by
  have hc := cotR_angV_formulas hq
  have hs02 := rO_sum_02 hq
  have hs13 := rO_sum_13 hq
  have hO0 : rO q 0 ≠ 0 := ne_of_gt (rO_pos hq 0)
  have hO1 : rO q 1 ≠ 0 := ne_of_gt (rO_pos hq 1)
  have hO2 : rO q 2 ≠ 0 := ne_of_gt (rO_pos hq 2)
  have hO3 : rO q 3 ≠ 0 := ne_of_gt (rO_pos hq 3)
  have hr4 : rEdge q 4 ≠ 0 := rEdge_ne_zero_of_inj (convexInOrder_injective hq) 4
  have hr5 : rEdge q 5 ≠ 0 := rEdge_ne_zero_of_inj (convexInOrder_injective hq) 5
  have hsg : sin (gamma q) ≠ 0 := ne_of_gt (sin_gamma_pos hq)
  unfold psi a13 a24
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc.1, hc.2.1, ← hs02]; field_simp [hO0, hO1, hO2, hO3, hr5, hsg]; ring
  · rw [hc.2.2.1, hc.2.2.2, ← hs13]; field_simp [hO0, hO1, hO2, hO3, hr4, hsg]; ring
  · rw [hc.1, hc.2.1]; field_simp [hO0, hO1, hO2, hO3, hr5, hsg]; ring
  · rw [hc.2.2.1, hc.2.2.2]; field_simp [hO0, hO1, hO2, hO3, hr4, hsg]; ring
lemma sides_gt_two_diag_cos_v0 {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q) (_hα : angV q 0 ≤ pi / 2) :
    2 * rEdge q 5 * cos (angV q 0) < rEdge q 0 ∧
    2 * rEdge q 5 * cos (angV q 0) < rEdge q 3 := by
  have ha0 : pi / 3 < angV q 0 := angV_gt_pi_div_three hm hcc hq 0
  have hcos_lt : cos (angV q 0) < 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨(angV_pos hq 0).le, (angV_lt_pi hq 0).le⟩ ha0
  have hlaw : rEdge q 5 ^ 2 = rEdge q 0 ^ 2 + rEdge q 3 ^ 2 -
      2 * rEdge q 0 * rEdge q 3 * cos (angV q 0) := by
    have h := norm_sub_sq_eq (q 3 - q 0) (q 1 - q 0)
    rw [show (q 3 - q 0) - (q 1 - q 0) = q 3 - q 1 by ring, dotC_comm] at h
    have hc := cos_angBetween (cross_vertex_pos hq 0)
    change cos (angV q 0) = dotC (q 1 - q 0) (q 3 - q 0) / (rEdge q 0 * rEdge q 3) at hc
    have h0 := rEdge_pos_of_inj hcc.1 0; have h3 := rEdge_pos_of_inj hcc.1 3
    have hdot : dotC (q 1 - q 0) (q 3 - q 0) = rEdge q 0 * rEdge q 3 * cos (angV q 0) := by
      rw [hc]; field_simp [ne_of_gt h0, ne_of_gt h3]
    change rEdge q 5 ^ 2 = rEdge q 3 ^ 2 + rEdge q 0 ^ 2 - 2 * dotC (q 1 - q 0) (q 3 - q 0) at h
    linarith
  have h05 : rEdge q 0 < rEdge q 5 := convex_cc_side_lt_diag hm hcc hq 0 5 (by decide) (by decide)
  have h35 : rEdge q 3 < rEdge q 5 := convex_cc_side_lt_diag hm hcc hq 3 5 (by decide) (by decide)
  have h0p := rEdge_pos_of_inj hcc.1 0
  have h3p := rEdge_pos_of_inj hcc.1 3
  have h5p := rEdge_pos_of_inj hcc.1 5
  have hcos_ge : 0 ≤ cos (angV q 0) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [angV_pos hq 0, Real.pi_pos], _hα⟩
  have hcore : ∀ {a b c x : ℝ}, 0 < a → 0 < b → 0 < c → a < c → b < c → 0 ≤ x → x < 1 / 2 →
      c ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b * x → 2 * c * x < a := by
    intro a b c x ha hb hc hac hbc hx0 hx1 heq
    have hid : (b - a * x) ^ 2 = (c - a * x) ^ 2 + a * (2 * c * x - a) := by
      linear_combination -heq
    have hlt1 : b - a * x < c - a * x := by linarith
    have hlt2 : -(c - a * x) < b - a * x := by nlinarith
    have hsq : (b - a * x) ^ 2 < (c - a * x) ^ 2 := by nlinarith
    nlinarith
  exact ⟨hcore h0p h3p h5p h05 h35 hcos_ge hcos_lt hlaw,
    hcore h3p h0p h5p h35 h05 hcos_ge hcos_lt (by linarith)⟩
lemma one_add_cos_gamma_gt {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q)
    (hlo : pi / 2 ≤ angV q 0 + angV q 1) (hhi : angV q 0 + angV q 1 ≤ pi) :
    2 * sin (angV q 0 + angV q 1) ^ 2 < 1 + cos (gamma q) := by
  have ha := (convexInOrder_iff_areas q).mp hq
  have hcr012 : 0 < cross (q 1 - q 0) (q 2 - q 0) := by
    have : cross (q 1 - q 0) (q 2 - q 0) = -2 * area q 3 := by simp only [area_three, triArea]; ring
    linarith [ha.2.2.2]
  have hcr023 : 0 < cross (q 2 - q 0) (q 3 - q 0) := by
    have : cross (q 2 - q 0) (q 3 - q 0) = -2 * area q 1 := by simp only [area_one, triArea]; ring
    linarith [ha.2.1]
  have hcr013 : 0 < cross (q 1 - q 0) (q 3 - q 0) := cross_vertex_pos hq 0
  set φ0 := angBetween (q 2 - q 0) (q 3 - q 0)
  set φ2 := angBetween (q 0 - q 2) (q 1 - q 2)
  set φ3 := angBetween (q 0 - q 3) (q 1 - q 3)
  have hsplit0 : angBetween (q 1 - q 0) (q 2 - q 0) + φ0 = angV q 0 :=
    angBetween_add hcr012 hcr023 hcr013
  have ht012 := triangle_angle_sum hcr012
  change angBetween (q 1 - q 0) (q 2 - q 0) + angV q 1 + φ2 = pi at ht012
  have hv := diagCross_vecs hq
  have hS : 0 < area q 0 + area q 2 := by linarith [ha.1, ha.2.2.1]
  have h1p : 0 < -area q 1 := by linarith [ha.2.1]
  have h3p : 0 < -area q 3 := by linarith [ha.2.2.2]
  have hcrO30 : 0 < cross (q 3 - diagCross q) (q 0 - diagCross q) := by
    have hO3 : q 3 - diagCross q = (-((-area q 1) / (-area q 3))) • (q 1 - diagCross q) := by
      have h3nz : area q 3 ≠ 0 := ne_of_lt ha.2.2.2
      rw [hv.2.2.1, hv.2.2.2, smul_smul]
      congr 1; field_simp [ne_of_gt hS, h3nz]
    rw [hO3, cross_smul_left, cross_anticomm]
    have hmul : -((-area q 1) / (-area q 3)) * -cross (q 0 - diagCross q) (q 1 - diagCross q) =
        ((-area q 1) / (-area q 3)) * cross (q 0 - diagCross q) (q 1 - diagCross q) := by ring
    rw [hmul]
    exact mul_pos (div_pos h1p h3p) (cross_O0_O1_pos hq)
  have htO30 := triangle_angle_sum hcrO30
  have hang_O30 : angBetween (q 3 - diagCross q) (q 0 - diagCross q) = pi - gamma q := by
    have hO3 : q 3 - diagCross q = ((-area q 1) / (-area q 3)) • (-(q 1 - diagCross q)) := by
      have h3nz : area q 3 ≠ 0 := ne_of_lt ha.2.2.2
      rw [hv.2.2.1, hv.2.2.2, smul_neg, smul_smul, neg_smul]
      congr 2; field_simp [ne_of_gt hS, h3nz]
    rw [hO3, angBetween_smul_left (div_pos h1p h3p)]
    unfold gamma; unfold angBetween
    have hneg : dotC (-(q 1 - diagCross q)) (q 0 - diagCross q) /
        (‖-(q 1 - diagCross q)‖ * ‖q 0 - diagCross q‖) =
        -(dotC (q 0 - diagCross q) (q 1 - diagCross q) /
          (‖q 0 - diagCross q‖ * ‖q 1 - diagCross q‖)) := by
      rw [norm_neg, mul_comm ‖q 1 - diagCross q‖,
        show dotC (-(q 1 - diagCross q)) (q 0 - diagCross q) =
          -dotC (q 0 - diagCross q) (q 1 - diagCross q) by
          simp only [dotC, Complex.neg_re, Complex.neg_im]; ring, neg_div]
    rw [hneg, Real.arccos_neg]
  have hang_q0 : angBetween (diagCross q - q 0) (q 3 - q 0) = φ0 := by
    have h : diagCross q - q 0 = (area q 2 / (area q 0 + area q 2)) • (q 2 - q 0) := by
      have h1 := hv.1
      have : diagCross q - q 0 = -(q 0 - diagCross q) := by ring
      rw [this, h1, ← smul_neg, neg_sub]
    rw [h, angBetween_smul_left (div_pos ha.2.2.1 hS)]
  have hang_q3 : angBetween (q 0 - q 3) (diagCross q - q 3) = φ3 := by
    have h : diagCross q - q 3 = ((-area q 1) / (area q 0 + area q 2)) • (q 1 - q 3) := by
      have h1 := hv.2.2.2
      have : diagCross q - q 3 = -(q 3 - diagCross q) := by ring
      rw [this, h1, neg_smul, neg_neg]
    rw [h, angBetween_smul_right (div_pos h1p hS)]
  have hgamma_eq : gamma q = φ0 + φ3 := by
    rw [hang_O30, hang_q3, hang_q0] at htO30; linarith
  have hangle_lt : ∀ {u v : ℂ}, 0 < cross u v → ‖u‖ < ‖v - u‖ → ‖v‖ < ‖v - u‖ →
      angBetween (-v) (u - v) < angBetween u v := by
    intro u v hcr hu hv
    have hcr' : 0 < cross (-v) (u - v) := by
      have : cross (-v) (u - v) = cross u v := by
        simp only [cross, Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im]; ring
      rwa [this]
    have ⟨hup, hvp⟩ := norm_pos_of_cross_pos hcr
    have hcp : 0 < ‖v - u‖ := by linarith
    have hcos1 : cos (angBetween u v) = (‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖v - u‖ ^ 2) / (2 * ‖u‖ * ‖v‖) := by
      rw [cos_angBetween hcr]
      have h := norm_sub_sq_eq v u; rw [dotC_comm] at h
      field_simp [ne_of_gt hup, ne_of_gt hvp]; linarith
    have hcos2 : cos (angBetween (-v) (u - v)) =
        (‖v‖ ^ 2 + ‖v - u‖ ^ 2 - ‖u‖ ^ 2) / (2 * ‖v‖ * ‖v - u‖) := by
      rw [cos_angBetween hcr', norm_neg, norm_sub_rev u v]
      have h : 2 * dotC (-v) (u - v) = ‖v‖ ^ 2 + ‖v - u‖ ^ 2 - ‖u‖ ^ 2 := by
        have h1 := norm_sub_sq_eq u v
        have h2 : dotC (-v) (u - v) = ‖v‖ ^ 2 - dotC u v := by
          rw [← dotC_self]; simp only [dotC, Complex.neg_re, Complex.neg_im, Complex.sub_re,
            Complex.sub_im]; ring
        rw [norm_sub_rev] at h1; linarith
      field_simp [ne_of_gt hvp, ne_of_gt hcp]; linarith
    have hgt : cos (angBetween u v) < cos (angBetween (-v) (u - v)) := by
      rw [hcos1, hcos2, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hfac : (‖v‖ ^ 2 + ‖v - u‖ ^ 2 - ‖u‖ ^ 2) * (2 * ‖u‖ * ‖v‖) -
          (‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖v - u‖ ^ 2) * (2 * ‖v‖ * ‖v - u‖) =
          2 * ‖v‖ * (‖v - u‖ - ‖u‖) * ((‖v - u‖ + ‖u‖) ^ 2 - ‖v‖ ^ 2) := by ring
      have hpos : 0 < 2 * ‖v‖ * (‖v - u‖ - ‖u‖) * ((‖v - u‖ + ‖u‖) ^ 2 - ‖v‖ ^ 2) := by
        have h1 : 0 < ‖v - u‖ - ‖u‖ := by linarith
        have h2 : 0 < (‖v - u‖ + ‖u‖) ^ 2 - ‖v‖ ^ 2 := by nlinarith
        positivity
      linarith
    by_contra hge; push Not at hge
    have := Real.strictAntiOn_cos.antitoneOn ⟨(angBetween_pos hcr).le, (angBetween_lt_pi hcr).le⟩
      ⟨(angBetween_pos hcr').le, (angBetween_lt_pi hcr').le⟩ hge
    linarith
  have hsd := convex_cc_side_lt_diag hm hcc hq
  have hφ3_lt : φ3 < angV q 0 := by
    have h := hangle_lt (cross_vertex_pos hq 0)
      (by change ‖q 1 - q 0‖ < ‖(q 3 - q 0) - (q 1 - q 0)‖
          rw [show (q 3 - q 0) - (q 1 - q 0) = q 3 - q 1 by ring]
          exact hsd 0 5 (by decide) (by decide))
      (by change ‖q 3 - q 0‖ < ‖(q 3 - q 0) - (q 1 - q 0)‖
          rw [show (q 3 - q 0) - (q 1 - q 0) = q 3 - q 1 by ring]
          exact hsd 3 5 (by decide) (by decide))
    have heq : φ3 = angBetween (-(q (0 - 1) - q 0)) ((q (0 + 1) - q 0) - (q (0 - 1) - q 0)) := by
      unfold φ3; congr 1
      · change q 0 - q 3 = -(q 3 - q 0); ring
      · change q 1 - q 3 = (q 1 - q 0) - (q 3 - q 0); ring
    rw [heq]; exact h
  have hφ2_lt : φ2 < angV q 1 := by
    have hcr_swap : 0 < cross (q 2 - q 1) (q 0 - q 1) := cross_vertex_pos hq 1
    have hcr2 : 0 < cross (q 0 - q 2) (q 1 - q 2) := by
      have : cross (q 0 - q 2) (q 1 - q 2) = cross (q 2 - q 1) (q 0 - q 1) := by
        simp only [cross, Complex.sub_re, Complex.sub_im]; ring
      rwa [this]
    have hup := (norm_pos_of_cross_pos hcr_swap).1
    have hvp := (norm_pos_of_cross_pos hcr_swap).2
    have hcp : 0 < ‖q 2 - q 0‖ := rEdge_pos_of_inj hcc.1 4
    have hcos1 : cos (angV q 1) = (‖q 2 - q 1‖ ^ 2 + ‖q 0 - q 1‖ ^ 2 - ‖q 2 - q 0‖ ^ 2) /
        (2 * ‖q 2 - q 1‖ * ‖q 0 - q 1‖) := by
      change cos (angBetween (q 2 - q 1) (q 0 - q 1)) = _
      rw [cos_angBetween hcr_swap]
      have h := norm_sub_sq_eq (q 2 - q 1) (q 0 - q 1)
      rw [show (q 2 - q 1) - (q 0 - q 1) = q 2 - q 0 by ring] at h
      field_simp [ne_of_gt hup, ne_of_gt hvp]; linarith
    have hcos2 : cos φ2 = (‖q 2 - q 1‖ ^ 2 + ‖q 2 - q 0‖ ^ 2 - ‖q 0 - q 1‖ ^ 2) /
        (2 * ‖q 2 - q 1‖ * ‖q 2 - q 0‖) := by
      unfold φ2; rw [cos_angBetween hcr2, norm_sub_rev (q 0) (q 2), norm_sub_rev (q 1) (q 2)]
      have h := norm_sub_sq_eq (q 0 - q 2) (q 1 - q 2)
      rw [show (q 0 - q 2) - (q 1 - q 2) = q 0 - q 1 by ring, norm_sub_rev (q 0) (q 2),
        norm_sub_rev (q 1) (q 2)] at h
      field_simp [ne_of_gt hup, ne_of_gt hcp]; linarith
    have hgt : cos (angV q 1) < cos φ2 := by
      rw [hcos1, hcos2, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hu0 : ‖q 2 - q 1‖ < ‖q 2 - q 0‖ := hsd 1 4 (by decide) (by decide)
      have hv0 : ‖q 0 - q 1‖ < ‖q 2 - q 0‖ := by rw [norm_sub_rev]; exact hsd 0 4 (by decide) (by decide)
      have hfac : (‖q 2 - q 1‖ ^ 2 + ‖q 2 - q 0‖ ^ 2 - ‖q 0 - q 1‖ ^ 2) * (2 * ‖q 2 - q 1‖ * ‖q 0 - q 1‖) -
          (‖q 2 - q 1‖ ^ 2 + ‖q 0 - q 1‖ ^ 2 - ‖q 2 - q 0‖ ^ 2) * (2 * ‖q 2 - q 1‖ * ‖q 2 - q 0‖) =
          2 * ‖q 2 - q 1‖ * (‖q 2 - q 0‖ - ‖q 0 - q 1‖) *
            ((‖q 2 - q 0‖ + ‖q 0 - q 1‖) ^ 2 - ‖q 2 - q 1‖ ^ 2) := by ring
      have hpos : 0 < 2 * ‖q 2 - q 1‖ * (‖q 2 - q 0‖ - ‖q 0 - q 1‖) *
          ((‖q 2 - q 0‖ + ‖q 0 - q 1‖) ^ 2 - ‖q 2 - q 1‖ ^ 2) := by
        have h1 : 0 < ‖q 2 - q 0‖ - ‖q 0 - q 1‖ := by linarith
        have h2 : 0 < (‖q 2 - q 0‖ + ‖q 0 - q 1‖) ^ 2 - ‖q 2 - q 1‖ ^ 2 := by nlinarith
        positivity
      linarith
    by_contra hge; push Not at hge
    have := Real.strictAntiOn_cos.antitoneOn ⟨(angV_pos hq 1).le, (angV_lt_pi hq 1).le⟩
      ⟨(angBetween_pos hcr2).le, (angBetween_lt_pi hcr2).le⟩ hge
    linarith
  have hgam_lt : gamma q < 2 * (angV q 0 + angV q 1) - pi := by linarith
  have hcos_gt : cos (2 * (angV q 0 + angV q 1) - pi) < cos (gamma q) :=
    Real.strictAntiOn_cos ⟨(gamma_pos hq).le, (gamma_lt_pi hq).le⟩
      ⟨by linarith, by linarith⟩ hgam_lt
  have htrig : cos (2 * (angV q 0 + angV q 1) - pi) =
      2 * sin (angV q 0 + angV q 1) ^ 2 - 1 := by
    rw [Real.cos_sub_pi, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (angV q 0 + angV q 1)]
  linarith
lemma invM2_sub_norm {q : Fin 4 → ℂ} (hA : ∀ k : Fin 4, area q k ≠ 0)
    {i j o l : Fin 4} (hij : i ≠ j) (hio : i ≠ o) (hil : i ≠ l)
    (hjo : j ≠ o) (hjl : j ≠ l) (hol : o ≠ l) :
    ‖invM2 q (q i - q j)‖ = ‖q l - q o‖ / (2 * |area q i * area q j|) := by
  have hdet : detM2 q ≠ 0 := by
    rw [detM2_eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hA 0)) (hA 1)) (hA 2)) (hA 3)
  let u : ℂ := Complex.I * (q o - q l)
  let x : Fin 4 → ℝ := fun p => cross (q o - q l) (q p - q l)
  have hdot : ∀ p : Fin 4, dotC (q p - q l) u = x p := fun p => by
    dsimp only [u, x]; rw [dotC_comm, dotC_I_left]
  have hM2u : mulM2 q u = ∑ p : Fin 4, (area q p * x p) • q p := by
    rw [mulM2_eq_sum]
    have hshift : ∑ p : Fin 4, (area q p * dotC (q p) u) • q p =
        ∑ p : Fin 4, (area q p * dotC (q p - q l) u) • q p := by
      have h0 : ∑ p : Fin 4, (area q p * dotC (q l) u) • q p = 0 := by
        have hpull : ∑ p : Fin 4, (area q p * dotC (q l) u) • q p =
            dotC (q l) u • ∑ p : Fin 4, area q p • q p := by
          rw [smul_sum]; refine sum_congr rfl fun p _ => by rw [smul_smul]; ring_nf
        rw [hpull, area_weighted_sum_zero, smul_zero]
      rw [← sub_zero (∑ p : Fin 4, (area q p * dotC (q p) u) • q p), ← h0,
        ← sum_sub_distrib]
      refine sum_congr rfl fun p _ => by rw [dotC_sub_left, mul_sub, sub_smul]
    rw [hshift]
    refine sum_congr rfl fun p _ => by rw [hdot p]
  have hxo : x o = 0 := by dsimp only [x]; exact cross_self _
  have hxl : x l = 0 := by dsimp only [x]; simp [cross]
  have hsum_ax : ∑ p : Fin 4, area q p * x p = 0 := by
    have hcr_sum : ∀ (s : Finset (Fin 4)) (f : Fin 4 → ℂ),
        cross (q o - q l) (∑ p ∈ s, f p) = ∑ p ∈ s, cross (q o - q l) (f p) := by
      intro s f; induction s using Finset.induction_on with
      | empty => simp [cross]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cross_add_right, ih]
    have hw : ∑ p : Fin 4, area q p • (q p - q l) = 0 := by
      simp_rw [smul_sub, sum_sub_distrib, ← sum_smul, area_weighted_sum_zero,
        area_sum_zero, zero_smul, sub_self]
    have h := congrArg (cross (q o - q l)) hw
    rw [hcr_sum, show cross (q o - q l) 0 = 0 by simp [cross]] at h
    rw [← h]
    refine sum_congr rfl fun p _ => by rw [cross_smul_right]
  have huniv : (univ : Finset (Fin 4)) = {i, j, o, l} := by
    have hcard : ({i, j, o, l} : Finset (Fin 4)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hio, hil]),
        Finset.card_insert_of_notMem (by simp [hjo, hjl]),
        Finset.card_insert_of_notMem (by simp [hol]), Finset.card_singleton]
    exact (Finset.eq_univ_of_card _ (by simpa using hcard)).symm
  have hax_eq : area q j * x j = -(area q i * x i) := by
    rw [huniv, Finset.sum_insert (by simp [hij, hio, hil]),
      Finset.sum_insert (by simp [hjo, hjl]),
      Finset.sum_insert (by simp [hol]), Finset.sum_singleton, hxo, hxl] at hsum_ax
    linarith
  have hM2u' : mulM2 q u = (area q i * x i) • (q i - q j) := by
    rw [hM2u, huniv, Finset.sum_insert (by simp [hij, hio, hil]),
      Finset.sum_insert (by simp [hjo, hjl]),
      Finset.sum_insert (by simp [hol]), Finset.sum_singleton, hxo, hxl,
      mul_zero, mul_zero, zero_smul, zero_smul, add_zero, add_zero, hax_eq, neg_smul,
      ← sub_eq_add_neg, ← smul_sub]
  have hxi_abs : |x i| = 2 * |area q j| := by
    have hperm : ∀ a b c : ℂ, |cross (b - a) (c - a)| = |cross (c - a) (b - a)| ∧
        |cross (b - a) (c - a)| = |cross (c - b) (a - b)| := fun a b c => by
      constructor
      · rw [cross_anticomm, abs_neg]
      · congr 1; simp only [cross, Complex.sub_re, Complex.sub_im]; ring
    have h3 : ∀ (a b c : Fin 4) (s : Fin 4), a ≠ b → a ≠ c → b ≠ c →
        s ≠ a → s ≠ b → s ≠ c → |cross (q b - q a) (q c - q a)| = 2 * |area q s| := by
      intro a b c s hab hac hbc hsa hsb hsc
      have hset : ({a, b, c} : Finset (Fin 4)) = univ.erase s := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro k hk
          simp only [mem_insert, mem_singleton] at hk
          refine mem_erase.mpr ⟨?_, mem_univ k⟩
          rcases hk with rfl | rfl | rfl <;> [exact hsa.symm; exact hsb.symm; exact hsc.symm]
        · rw [Finset.card_erase_of_mem (mem_univ s), Finset.card_univ, Fintype.card_fin,
            Finset.card_insert_of_notMem (by simp [hab, hac]),
            Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
      have htri_eq : ∀ p₁ p₂ p₃ : Fin 4, ({p₁, p₂, p₃} : Finset (Fin 4)) = {a, b, c} →
          |cross (q b - q a) (q c - q a)| = |cross (q p₂ - q p₁) (q p₃ - q p₁)| := by
        intro p₁ p₂ p₃ heq
        have h1 : p₁ ∈ ({a, b, c} : Finset (Fin 4)) := heq ▸ by simp
        have h2 : p₂ ∈ ({a, b, c} : Finset (Fin 4)) := heq ▸ by simp
        have h3' : p₃ ∈ ({a, b, c} : Finset (Fin 4)) := heq ▸ by simp
        have ha_mem : a ∈ ({p₁, p₂, p₃} : Finset (Fin 4)) := heq.symm ▸ by simp
        have hb_mem : b ∈ ({p₁, p₂, p₃} : Finset (Fin 4)) := heq.symm ▸ by simp
        have hc_mem : c ∈ ({p₁, p₂, p₃} : Finset (Fin 4)) := heq.symm ▸ by simp
        have hcard3 : ({p₁, p₂, p₃} : Finset (Fin 4)).card = 3 := by
          rw [heq, Finset.card_insert_of_notMem (by simp [hab, hac]),
            Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
        have hp12 : p₁ ≠ p₂ := fun h => by
          rw [h] at hcard3
          have : ({p₂, p₂, p₃} : Finset (Fin 4)).card ≤ 2 := by
            rw [Finset.insert_idem]; exact Finset.card_le_two
          omega
        have hp13 : p₁ ≠ p₃ := fun h => by
          rw [h] at hcard3
          have heq2 : ({p₃, p₂, p₃} : Finset (Fin 4)) = {p₂, p₃} := by ext k; simp
          have : ({p₃, p₂, p₃} : Finset (Fin 4)).card ≤ 2 := by rw [heq2]; exact Finset.card_le_two
          omega
        have hp23 : p₂ ≠ p₃ := fun h => by
          rw [h] at hcard3
          have heq2 : ({p₁, p₃, p₃} : Finset (Fin 4)) = {p₁, p₃} := by ext k; simp
          have : ({p₁, p₃, p₃} : Finset (Fin 4)).card ≤ 2 := by rw [heq2]; exact Finset.card_le_two
          omega
        simp only [mem_insert, mem_singleton] at h1 h2 h3'
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> rcases h3' with rfl | rfl | rfl <;>
          first | exact absurd rfl hp12 | exact absurd rfl hp13 | exact absurd rfl hp23 |
            rfl |
            exact (hperm _ _ _).1 |
            exact (hperm _ _ _).2 |
            (rw [(hperm _ _ _).2]; exact (hperm _ _ _).1) |
            (rw [(hperm _ _ _).1]; exact (hperm _ _ _).2) |
            (rw [(hperm _ _ _).2]; exact (hperm _ _ _).2)
      rcases fin4_eq_cases s with rfl | rfl | rfl | rfl
      · have h0 : ({1, 2, 3} : Finset (Fin 4)) = {a, b, c} := by rw [hset]; decide
        rw [htri_eq 1 2 3 h0, area_zero, triArea, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
      · have h1 : ({0, 2, 3} : Finset (Fin 4)) = {a, b, c} := by rw [hset]; decide
        rw [htri_eq 0 2 3 h1, area_one, abs_neg, triArea, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
      · have h2 : ({0, 1, 3} : Finset (Fin 4)) = {a, b, c} := by rw [hset]; decide
        rw [htri_eq 0 1 3 h2, area_two, triArea, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
      · have h3' : ({0, 1, 2} : Finset (Fin 4)) = {a, b, c} := by rw [hset]; decide
        rw [htri_eq 0 1 2 h3', area_three, abs_neg, triArea, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    exact h3 l o i j hol.symm hil.symm hio.symm hjl hjo hij.symm
  have haxi_ne : area q i * x i ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp h0 with hi | hxi
    · exact hA i hi
    · rw [hxi, abs_zero] at hxi_abs
      exact hA j (abs_eq_zero.mp (by linarith))
  have hinv : invM2 q (q i - q j) = (area q i * x i)⁻¹ • u := by
    have h1 := congrArg (invM2 q) hM2u'
    rw [invM2_mulM2 hdet, invM2_smul] at h1
    have h2 := congrArg ((area q i * x i)⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ haxi_ne, one_smul] at h2
    exact h2.symm
  rw [hinv, norm_smul, Real.norm_eq_abs, abs_inv, abs_mul, hxi_abs]
  have hu_norm : ‖u‖ = ‖q l - q o‖ := by
    dsimp only [u]; rw [norm_mul, Complex.norm_I, one_mul, norm_sub_rev]
  rw [hu_norm, abs_mul, div_eq_inv_mul]
  congr 1; field_simp
noncomputable def hFun (x : ℝ) : ℝ := 1 - x * sqrt x
noncomputable def gFun (x : ℝ) : ℝ := sqrt x + (1 + sqrt x)⁻¹
noncomputable def gDeriv (x : ℝ) : ℝ := (2 + sqrt x) / (2 * (1 + sqrt x) ^ 2)
noncomputable def V0Fun (r : ℝ) : ℝ := (4 / 3) * hFun ((1 + r) / 4)
noncomputable def VStarFun (ψ : ℝ) : ℝ :=
  V0Fun (1 / ψ) + (1 / 12) * gDeriv ((1 + 1 / ψ) / 4) * (1 - 1 / ψ) * (5 - 1 / ψ)
noncomputable def psiStar : ℝ := 4 * ((7 / 16 : ℝ) ^ (2 / 3 : ℝ)) - 1
noncomputable def V1_val (q : Fin 4 → ℂ) : ℝ :=
  (area q 0 / 3) * (hFun (REdge q 0 / REdge q 5) / (-area q 1) +
    hFun (REdge q 3 / REdge q 5) / (-area q 3))
noncomputable def V3_val (q : Fin 4 → ℂ) : ℝ :=
  (area q 2 / 3) * (hFun (REdge q 1 / REdge q 5) / (-area q 1) +
    hFun (REdge q 2 / REdge q 5) / (-area q 3))
noncomputable def V2_val (q : Fin 4 → ℂ) : ℝ :=
  ((-area q 1) / 3) * (hFun (REdge q 0 / REdge q 4) / area q 0 +
    hFun (REdge q 1 / REdge q 4) / area q 2)
noncomputable def V4_val (q : Fin 4 → ℂ) : ℝ :=
  ((-area q 3) / 3) * (hFun (REdge q 3 / REdge q 4) / area q 0 +
    hFun (REdge q 2 / REdge q 4) / area q 2)
noncomputable def V13_val (q : Fin 4 → ℂ) : ℝ :=
  (rEdge q 5 / 3) * (hFun ((rO q 1 ^ 2 + rO q 0 * rO q 2) / REdge q 5) / rO q 3 +
    hFun ((rO q 3 ^ 2 + rO q 0 * rO q 2) / REdge q 5) / rO q 1)
noncomputable def V24_val (q : Fin 4 → ℂ) : ℝ :=
  (rEdge q 4 / 3) * (hFun ((rO q 0 ^ 2 + rO q 1 * rO q 3) / REdge q 4) / rO q 2 +
    hFun ((rO q 2 ^ 2 + rO q 1 * rO q 3) / REdge q 4) / rO q 0)
lemma hFun_pos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : 0 < hFun x := by
  unfold hFun
  have hs : sqrt x < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith
  nlinarith [Real.sqrt_nonneg x]
lemma hFun_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ hFun x := by
  unfold hFun
  have hs : sqrt x ≤ 1 := by
    rw [Real.sqrt_le_left zero_le_one]; linarith
  nlinarith [Real.sqrt_nonneg x]
lemma hFun_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : hFun y ≤ hFun x := by
  unfold hFun
  have hs : sqrt x ≤ sqrt y := Real.sqrt_le_sqrt hxy
  nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]
lemma hFun_ratio_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    hFun (a ^ 2 / b ^ 2) = 1 - (b ^ 3)⁻¹ * a ^ 3 := by
  unfold hFun
  rw [← div_pow, Real.sqrt_sq (div_nonneg ha hb.le)]
  field_simp [ne_of_gt hb]
lemma hFun_concave {a b w₁ w₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₁ + w₂ = 1) :
    w₁ * hFun a + w₂ * hFun b ≤ hFun (w₁ * a + w₂ * b) := by
  unfold hFun
  set u := sqrt a
  set v := sqrt b
  have hu : 0 ≤ u := Real.sqrt_nonneg a
  have hv : 0 ≤ v := Real.sqrt_nonneg b
  have ha' : a = u ^ 2 := (Real.sq_sqrt ha).symm
  have hb' : b = v ^ 2 := (Real.sq_sqrt hb).symm
  set S1 := w₁ * u + w₂ * v
  set S2 := w₁ * u ^ 2 + w₂ * v ^ 2
  set S3 := w₁ * u ^ 3 + w₂ * v ^ 3
  have hS1 : 0 ≤ S1 := by positivity
  have hS2 : 0 ≤ S2 := by positivity
  have hS3 : 0 ≤ S3 := by positivity
  have hcs1 : S2 ^ 2 ≤ S1 * S3 := by
    have : S1 * S3 - S2 ^ 2 = w₁ * w₂ * u * v * (u - v) ^ 2 := by dsimp only [S1, S2, S3]; ring
    have : 0 ≤ w₁ * w₂ * u * v * (u - v) ^ 2 := by positivity
    linarith
  have hcs2 : S1 ^ 2 ≤ S2 := by
    have : S2 - S1 ^ 2 = w₁ * w₂ * (u - v) ^ 2 := by
      dsimp only [S1, S2]; linear_combination -(w₁ * u ^ 2 + w₂ * v ^ 2) * hsum
    have : 0 ≤ w₁ * w₂ * (u - v) ^ 2 := by positivity
    linarith
  have hpow : S2 ^ 3 ≤ S3 ^ 2 := by
    by_cases h0 : S2 = 0
    · rw [h0]; norm_num; positivity
    · have hS2p : 0 < S2 := lt_of_le_of_ne hS2 (Ne.symm h0)
      have h4 : S2 ^ 4 ≤ S2 * S3 ^ 2 := by
        calc S2 ^ 4 = (S2 ^ 2) ^ 2 := by ring
          _ ≤ (S1 * S3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
          _ = S1 ^ 2 * S3 ^ 2 := by ring
          _ ≤ S2 * S3 ^ 2 := mul_le_mul_of_nonneg_right hcs2 (sq_nonneg _)
      nlinarith
  have hle : S2 * sqrt S2 ≤ S3 := by
    have hsq : (S2 * sqrt S2) ^ 2 = S2 ^ 3 := by
      rw [mul_pow, Real.sq_sqrt hS2]; ring
    nlinarith [mul_nonneg hS2 (Real.sqrt_nonneg S2)]
  have hwa : w₁ * a + w₂ * b = S2 := by rw [ha', hb']
  have hwb : w₁ * (1 - a * u) + w₂ * (1 - b * v) = 1 - S3 := by
    rw [ha', hb']; dsimp only [S3]; linear_combination hsum
  rw [hwa, hwb]; linarith
lemma hFun_eq_mul_gFun {x : ℝ} (hx : 0 ≤ x) : hFun x = (1 - x) * gFun x := by
  unfold hFun gFun
  set s := sqrt x
  have hs : 0 ≤ s := Real.sqrt_nonneg x
  have hx' : x = s ^ 2 := (Real.sq_sqrt hx).symm
  have h1s : 1 + s ≠ 0 := by linarith
  rw [hx']; field_simp [h1s]; ring
lemma gFun_le_tangent {x x₀ : ℝ} (hx : 0 ≤ x) (hx₀ : 0 < x₀) :
    gFun x ≤ gFun x₀ + gDeriv x₀ * (x - x₀) := by
  unfold gFun gDeriv
  set s := sqrt x
  set s₀ := sqrt x₀
  have hs : 0 ≤ s := Real.sqrt_nonneg x
  have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr hx₀
  have hx' : x = s ^ 2 := (Real.sq_sqrt hx).symm
  have hx₀' : x₀ = s₀ ^ 2 := (Real.sq_sqrt hx₀.le).symm
  have h1s : 0 < 1 + s := by linarith
  have h1s₀ : 0 < 1 + s₀ := by linarith
  have hdiff : (s₀ + (1 + s₀)⁻¹) + (2 + s₀) / (2 * (1 + s₀) ^ 2) * (s ^ 2 - s₀ ^ 2) -
      (s + (1 + s)⁻¹) =
      (s - s₀) ^ 2 * (s₀ + 2 * s + s * s₀) / (2 * (1 + s₀) ^ 2 * (1 + s)) := by
    field_simp [ne_of_gt h1s, ne_of_gt h1s₀]; ring
  rw [hx', hx₀']
  have hnonneg : 0 ≤ (s - s₀) ^ 2 * (s₀ + 2 * s + s * s₀) / (2 * (1 + s₀) ^ 2 * (1 + s)) := by
    positivity
  linarith
lemma V0Fun_anti {r₁ r₂ : ℝ} (hr₁ : -1 ≤ r₁) (hle : r₁ ≤ r₂) : V0Fun r₂ ≤ V0Fun r₁ := by
  unfold V0Fun
  have h := hFun_anti (x := (1 + r₁) / 4) (y := (1 + r₂) / 4) (by linarith) (by linarith)
  linarith
lemma V0Fun_one : V0Fun 1 = (4 - sqrt 2) / 3 := by
  unfold V0Fun hFun
  have h1 : (1 + (1 : ℝ)) / 4 = 1 / 2 := by norm_num
  rw [h1]
  have hsq : sqrt (1 / 2 : ℝ) = sqrt 2 / 2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    have h2 : sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [h2]; rw [Real.sq_sqrt (by norm_num)]
  rw [hsq]; ring
lemma V0Fun_psiStar : V0Fun psiStar = 3 / 4 := by
  unfold V0Fun hFun psiStar
  have hval : (1 + (4 * ((7 / 16 : ℝ) ^ (2 / 3 : ℝ)) - 1)) / 4 = (7 / 16 : ℝ) ^ (2 / 3 : ℝ) := by ring
  rw [hval]
  have hpos : (0 : ℝ) < 7 / 16 := by norm_num
  have hmul : (7 / 16 : ℝ) ^ (2 / 3 : ℝ) * sqrt ((7 / 16 : ℝ) ^ (2 / 3 : ℝ)) = 7 / 16 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
    norm_num
  rw [hmul]; norm_num
lemma boundB_n02 {q : Fin 4 → ℂ} (hq : ConvexInOrder q) (t : ℝ) :
    boundB q (nEdge q 4) t =
      (1 / 3) * ((area q 0 / (-area q 1)) * (1 - t * rEdge q 0 ^ 3) * cscSq (angV q 0) +
        (area q 0 / (-area q 3)) * (1 - t * rEdge q 3 ^ 3) * cscSq (angV q 0) +
        (area q 2 / (-area q 1)) * (1 - t * rEdge q 1 ^ 3) * cscSq (angV q 2) +
        (area q 2 / (-area q 3)) * (1 - t * rEdge q 2 ^ 3) * cscSq (angV q 2)) +
      dWeight q t 5 * ‖invM2 q (nEdge q 5 - nEdge q 4)‖ ^ 2 := by
  have ha := (convexInOrder_iff_areas q).mp hq
  have hA : ∀ k : Fin 4, area q k ≠ 0 := fun k => by
    rcases fin4_eq_cases k with rfl | rfl | rfl | rfl
    · exact ne_of_gt ha.1
    · exact ne_of_lt ha.2.1
    · exact ne_of_gt ha.2.2.1
    · exact ne_of_lt ha.2.2.2
  have hsin := sin_angV_eq hq
  have hinj := convexInOrder_injective hq
  have hr : ∀ e : Fin 6, rEdge q e ≠ 0 := fun e => rEdge_ne_zero_of_inj hinj e
  have h1p : 0 < -area q 1 := by linarith [ha.2.1]
  have h3p : 0 < -area q 3 := by linarith [ha.2.2.2]
  have h0_inv : ‖invM2 q (nEdge q 0 - nEdge q 4)‖ = rEdge q 3 / (2 * ((-area q 1) * area q 2)) := by
    have hs : nEdge q 0 - nEdge q 4 = q 1 - q 2 := by unfold nEdge; change (q 0 + q 1) - (q 0 + q 2) = _; ring
    rw [hs, invM2_sub_norm hA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (o := 0) (l := 3)]
    rw [abs_mul, abs_of_neg ha.2.1, abs_of_pos ha.2.2.1]; rfl
  have h1_inv : ‖invM2 q (nEdge q 1 - nEdge q 4)‖ = rEdge q 2 / (2 * ((-area q 1) * area q 0)) := by
    have hs : nEdge q 1 - nEdge q 4 = q 1 - q 0 := by unfold nEdge; change (q 1 + q 2) - (q 0 + q 2) = _; ring
    rw [hs, invM2_sub_norm hA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (o := 2) (l := 3)]
    rw [abs_mul, abs_of_neg ha.2.1, abs_of_pos ha.1]; rfl
  have h2_inv : ‖invM2 q (nEdge q 2 - nEdge q 4)‖ = rEdge q 1 / (2 * ((-area q 3) * area q 0)) := by
    have hs : nEdge q 2 - nEdge q 4 = q 3 - q 0 := by unfold nEdge; change (q 2 + q 3) - (q 0 + q 2) = _; ring
    rw [hs, invM2_sub_norm hA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (o := 1) (l := 2)]
    rw [abs_mul, abs_of_neg ha.2.2.2, abs_of_pos ha.1]; rfl
  have h3_inv : ‖invM2 q (nEdge q 3 - nEdge q 4)‖ = rEdge q 0 / (2 * ((-area q 3) * area q 2)) := by
    have hs : nEdge q 3 - nEdge q 4 = q 3 - q 2 := by unfold nEdge; change (q 0 + q 3) - (q 0 + q 2) = _; ring
    rw [hs, invM2_sub_norm hA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (o := 0) (l := 1)]
    rw [abs_mul, abs_of_neg ha.2.2.2, abs_of_pos ha.2.2.1]; rfl
  have h4_inv : ‖invM2 q (nEdge q 4 - nEdge q 4)‖ = 0 := by
    rw [sub_self, show invM2 q 0 = 0 by unfold invM2; apply Complex.ext <;> simp [Complex.real_smul],
      norm_zero]
  unfold boundB
  rw [Fin.sum_univ_six, h0_inv, h1_inv, h2_inv, h3_inv, h4_inv]
  unfold dWeight REdge cscSq
  rw [hsin.1, hsin.2.2.1]
  have hA0 := hA 0; have hA1 := hA 1; have hA2 := hA 2; have hA3 := hA 3
  have hr0 := hr 0; have hr1 := hr 1; have hr2 := hr 2; have hr3 := hr 3
  have hf5 : eFst 5 = 1 := rfl
  have hs5 : eSnd 5 = 3 := rfl
  rw [hf5, hs5]
  change (1 / 3) * (t * rEdge q 0 ^ 3 - 1) * area q 0 * area q 1 * rEdge q 0 ^ 2 *
      (rEdge q 3 / (2 * (-area q 1 * area q 2))) ^ 2 +
    (1 / 3) * (t * rEdge q 1 ^ 3 - 1) * area q 1 * area q 2 * rEdge q 1 ^ 2 *
      (rEdge q 2 / (2 * (-area q 1 * area q 0))) ^ 2 +
    (1 / 3) * (t * rEdge q 2 ^ 3 - 1) * area q 2 * area q 3 * rEdge q 2 ^ 2 *
      (rEdge q 1 / (2 * (-area q 3 * area q 0))) ^ 2 +
    (1 / 3) * (t * rEdge q 3 ^ 3 - 1) * area q 0 * area q 3 * rEdge q 3 ^ 2 *
      (rEdge q 0 / (2 * (-area q 3 * area q 2))) ^ 2 +
    (1 / 3) * (t * rEdge q 4 ^ 3 - 1) * area q 0 * area q 2 * rEdge q 4 ^ 2 * 0 ^ 2 +
    (1 / 3) * (t * rEdge q 5 ^ 3 - 1) * area q 1 * area q 3 * rEdge q 5 ^ 2 *
      ‖invM2 q (nEdge q 5 - nEdge q 4)‖ ^ 2 = _
  field_simp [hA0, hA1, hA2, hA3, hr0, hr1, hr2, hr3]
  ring
lemma boundB_n13 {q : Fin 4 → ℂ} (hq : ConvexInOrder q) (t : ℝ) :
    boundB q (nEdge q 5) t =
      (1 / 3) * (((-area q 1) / area q 0) * (1 - t * rEdge q 0 ^ 3) * cscSq (angV q 1) +
        ((-area q 1) / area q 2) * (1 - t * rEdge q 1 ^ 3) * cscSq (angV q 1) +
        ((-area q 3) / area q 0) * (1 - t * rEdge q 3 ^ 3) * cscSq (angV q 3) +
        ((-area q 3) / area q 2) * (1 - t * rEdge q 2 ^ 3) * cscSq (angV q 3)) +
      dWeight q t 4 * ‖invM2 q (nEdge q 4 - nEdge q 5)‖ ^ 2 := by
  have ha := (convexInOrder_iff_areas q).mp hq
  have hA : ∀ k : Fin 4, area q k ≠ 0 := fun k => by
    rcases fin4_eq_cases k with rfl | rfl | rfl | rfl
    · exact ne_of_gt ha.1
    · exact ne_of_lt ha.2.1
    · exact ne_of_gt ha.2.2.1
    · exact ne_of_lt ha.2.2.2
  have hsin := sin_angV_eq hq
  have hinj := convexInOrder_injective hq
  have hr : ∀ e : Fin 6, rEdge q e ≠ 0 := fun e => rEdge_ne_zero_of_inj hinj e
  have h0_inv : ‖invM2 q (nEdge q 0 - nEdge q 5)‖ = rEdge q 1 / (2 * (area q 0 * (-area q 3))) := by
    have hs : nEdge q 0 - nEdge q 5 = q 0 - q 3 := by unfold nEdge; change (q 0 + q 1) - (q 1 + q 3) = _; ring
    rw [hs, invM2_sub_norm hA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (o := 1) (l := 2)]
    rw [abs_mul, abs_of_pos ha.1, abs_of_neg ha.2.2.2]; rfl
  have h1_inv : ‖invM2 q (nEdge q 1 - nEdge q 5)‖ = rEdge q 0 / (2 * (area q 2 * (-area q 3))) := by
    have hs : nEdge q 1 - nEdge q 5 = q 2 - q 3 := by unfold nEdge; change (q 1 + q 2) - (q 1 + q 3) = _; ring
    rw [hs, invM2_sub_norm hA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (o := 0) (l := 1)]
    rw [abs_mul, abs_of_pos ha.2.2.1, abs_of_neg ha.2.2.2]; rfl
  have h2_inv : ‖invM2 q (nEdge q 2 - nEdge q 5)‖ = rEdge q 3 / (2 * (area q 2 * (-area q 1))) := by
    have hs : nEdge q 2 - nEdge q 5 = q 2 - q 1 := by unfold nEdge; change (q 2 + q 3) - (q 1 + q 3) = _; ring
    rw [hs, invM2_sub_norm hA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (o := 0) (l := 3)]
    rw [abs_mul, abs_of_pos ha.2.2.1, abs_of_neg ha.2.1]; rfl
  have h3_inv : ‖invM2 q (nEdge q 3 - nEdge q 5)‖ = rEdge q 2 / (2 * (area q 0 * (-area q 1))) := by
    have hs : nEdge q 3 - nEdge q 5 = q 0 - q 1 := by unfold nEdge; change (q 0 + q 3) - (q 1 + q 3) = _; ring
    rw [hs, invM2_sub_norm hA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (o := 2) (l := 3)]
    rw [abs_mul, abs_of_pos ha.1, abs_of_neg ha.2.1]; rfl
  have h5_inv : ‖invM2 q (nEdge q 5 - nEdge q 5)‖ = 0 := by
    rw [sub_self, show invM2 q 0 = 0 by unfold invM2; apply Complex.ext <;> simp [Complex.real_smul],
      norm_zero]
  unfold boundB
  rw [Fin.sum_univ_six, h0_inv, h1_inv, h2_inv, h3_inv, h5_inv]
  unfold dWeight REdge cscSq
  rw [hsin.2.1, hsin.2.2.2]
  have hA0 := hA 0; have hA1 := hA 1; have hA2 := hA 2; have hA3 := hA 3
  have hr0 := hr 0; have hr1 := hr 1; have hr2 := hr 2; have hr3 := hr 3
  have hf4 : eFst 4 = 0 := rfl
  have hs4 : eSnd 4 = 2 := rfl
  rw [hf4, hs4]
  change (1 / 3) * (t * rEdge q 0 ^ 3 - 1) * area q 0 * area q 1 * rEdge q 0 ^ 2 *
      (rEdge q 1 / (2 * (area q 0 * -area q 3))) ^ 2 +
    (1 / 3) * (t * rEdge q 1 ^ 3 - 1) * area q 1 * area q 2 * rEdge q 1 ^ 2 *
      (rEdge q 0 / (2 * (area q 2 * -area q 3))) ^ 2 +
    (1 / 3) * (t * rEdge q 2 ^ 3 - 1) * area q 2 * area q 3 * rEdge q 2 ^ 2 *
      (rEdge q 3 / (2 * (area q 2 * -area q 1))) ^ 2 +
    (1 / 3) * (t * rEdge q 3 ^ 3 - 1) * area q 0 * area q 3 * rEdge q 3 ^ 2 *
      (rEdge q 2 / (2 * (area q 0 * -area q 1))) ^ 2 +
    (1 / 3) * (t * rEdge q 4 ^ 3 - 1) * area q 0 * area q 2 * rEdge q 4 ^ 2 *
      ‖invM2 q (nEdge q 4 - nEdge q 5)‖ ^ 2 +
    (1 / 3) * (t * rEdge q 5 ^ 3 - 1) * area q 1 * area q 3 * rEdge q 5 ^ 2 * 0 ^ 2 = _
  field_simp [hA0, hA1, hA2, hA3, hr0, hr1, hr2, hr3]
  ring
private lemma hN_js_ineq {r η : ℝ} (hr0 : 0 < r) (hr3 : r < 3)
    (hη1 : -1 < η) (hη2 : η < 1)
    (hx_p : ((1 + η) ^ 2 + r * (1 - η ^ 2)) / 4 ≤ 1)
    (hx_m : ((1 - η) ^ 2 + r * (1 - η ^ 2)) / 4 ≤ 1) :
    (2 / 3) * (hFun (((1 + η) ^ 2 + r * (1 - η ^ 2)) / 4) / (1 - η) +
      hFun (((1 - η) ^ 2 + r * (1 - η ^ 2)) / 4) / (1 + η)) ≤
      V0Fun r - (1 / 12) * gDeriv ((1 + r) / 4) * (r - 1) * (5 - r) * η ^ 2 := by
  set x₀ := (1 + r) / 4
  set xp := ((1 + η) ^ 2 + r * (1 - η ^ 2)) / 4
  set xm := ((1 - η) ^ 2 + r * (1 - η ^ 2)) / 4
  have hx₀ : 0 < x₀ := by dsimp only [x₀]; linarith
  have hxp0 : 0 ≤ xp := by
    dsimp only [xp]; have : 0 ≤ 1 - η ^ 2 := by nlinarith
    nlinarith [sq_nonneg (1 + η)]
  have hxm0 : 0 ≤ xm := by
    dsimp only [xm]; have : 0 ≤ 1 - η ^ 2 := by nlinarith
    nlinarith [sq_nonneg (1 - η)]
  have hgp := gFun_le_tangent hxp0 hx₀
  have hgm := gFun_le_tangent hxm0 hx₀
  have hhp : hFun xp ≤ (1 - xp) * (gFun x₀ + gDeriv x₀ * (xp - x₀)) := by
    rw [hFun_eq_mul_gFun hxp0]; exact mul_le_mul_of_nonneg_left hgp (by linarith)
  have hhm : hFun xm ≤ (1 - xm) * (gFun x₀ + gDeriv x₀ * (xm - x₀)) := by
    rw [hFun_eq_mul_gFun hxm0]; exact mul_le_mul_of_nonneg_left hgm (by linarith)
  have h1mp : 0 < 1 - η := by linarith
  have h1pp : 0 < 1 + η := by linarith
  have hfp : (1 - xp) / (1 - η) = ((3 - r) + (1 - r) * η) / 4 := by
    dsimp only [xp]; field_simp [ne_of_gt h1mp]; ring
  have hfm : (1 - xm) / (1 + η) = ((3 - r) - (1 - r) * η) / 4 := by
    dsimp only [xm]; field_simp [ne_of_gt h1pp]; ring
  have hstep : (2 / 3) * (hFun xp / (1 - η) + hFun xm / (1 + η)) ≤
      (2 / 3) * (((3 - r) + (1 - r) * η) / 4 * (gFun x₀ + gDeriv x₀ * (xp - x₀)) +
        ((3 - r) - (1 - r) * η) / 4 * (gFun x₀ + gDeriv x₀ * (xm - x₀))) := by
    have h1 : hFun xp / (1 - η) ≤ ((3 - r) + (1 - r) * η) / 4 * (gFun x₀ + gDeriv x₀ * (xp - x₀)) := by
      rw [← hfp, div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hhp h1mp.le
    have h2 : hFun xm / (1 + η) ≤ ((3 - r) - (1 - r) * η) / 4 * (gFun x₀ + gDeriv x₀ * (xm - x₀)) := by
      rw [← hfm, div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hhm h1pp.le
    linarith
  refine hstep.trans_eq ?_
  unfold V0Fun
  rw [hFun_eq_mul_gFun hx₀.le]
  dsimp only [xp, xm, x₀]; ring
lemma jensen_ends {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q) :
    boundB q (nEdge q 4) (rEdge q 5 ^ 3)⁻¹ = V1_val q * cscSq (angV q 0) + V3_val q * cscSq (angV q 2) ∧
    boundB q (nEdge q 5) (rEdge q 4 ^ 3)⁻¹ = V2_val q * cscSq (angV q 1) + V4_val q * cscSq (angV q 3) ∧
    0 < V1_val q ∧ 0 < V3_val q ∧ 0 < V2_val q ∧ 0 < V4_val q ∧
    V1_val q + V3_val q ≤ V13_val q ∧ V2_val q + V4_val q ≤ V24_val q := by
  have ha := (convexInOrder_iff_areas q).mp hq
  have hr4 := rEdge_pos_of_inj hcc.1 4
  have hr5 := rEdge_pos_of_inj hcc.1 5
  have hsd := convex_cc_side_lt_diag hm hcc hq
  have hR_lt : ∀ (es ed : Fin 6), es.val < 4 → 4 ≤ ed.val → REdge q es / REdge q ed < 1 := fun es ed h1 h2 => by
    unfold REdge
    rw [div_lt_one (sq_pos_of_pos (rEdge_pos_of_inj hcc.1 ed))]
    have := hsd es ed h1 h2
    unfold rEdge; nlinarith [norm_nonneg (q (eSnd es) - q (eFst es))]
  have h1m : ∀ (es ed : Fin 6), 1 - (rEdge q ed ^ 3)⁻¹ * rEdge q es ^ 3 = hFun (REdge q es / REdge q ed) := fun es ed => by
    unfold REdge
    exact (hFun_ratio_sq (rEdge_pos_of_inj hcc.1 es).le (rEdge_pos_of_inj hcc.1 ed)).symm
  have hB02 : boundB q (nEdge q 4) (rEdge q 5 ^ 3)⁻¹ =
      V1_val q * cscSq (angV q 0) + V3_val q * cscSq (angV q 2) := by
    rw [boundB_n02 hq]
    have hd5 : dWeight q (rEdge q 5 ^ 3)⁻¹ 5 = 0 := by
      unfold dWeight; rw [inv_mul_cancel₀ (pow_ne_zero 3 (ne_of_gt hr5))]; ring
    rw [hd5, zero_mul, add_zero, h1m 0 5, h1m 3 5, h1m 1 5, h1m 2 5]
    unfold V1_val V3_val; ring
  have hB13 : boundB q (nEdge q 5) (rEdge q 4 ^ 3)⁻¹ =
      V2_val q * cscSq (angV q 1) + V4_val q * cscSq (angV q 3) := by
    rw [boundB_n13 hq]
    have hd4 : dWeight q (rEdge q 4 ^ 3)⁻¹ 4 = 0 := by
      unfold dWeight; rw [inv_mul_cancel₀ (pow_ne_zero 3 (ne_of_gt hr4))]; ring
    rw [hd4, zero_mul, add_zero, h1m 0 4, h1m 1 4, h1m 3 4, h1m 2 4]
    unfold V2_val V4_val; ring
  have h1p : 0 < -area q 1 := by linarith [ha.2.1]
  have h3p : 0 < -area q 3 := by linarith [ha.2.2.2]
  have hV1 : 0 < V1_val q := by
    unfold V1_val
    have hp0 := hFun_pos (div_nonneg (sq_nonneg _) (sq_nonneg _)) (hR_lt 0 5 (by decide) (by decide))
    have hp3 := hFun_pos (div_nonneg (sq_nonneg _) (sq_nonneg _)) (hR_lt 3 5 (by decide) (by decide))
    have h0 := ha.1; positivity
  have hV3 : 0 < V3_val q := by
    unfold V3_val
    have hp1 := hFun_pos (div_nonneg (sq_nonneg _) (sq_nonneg _)) (hR_lt 1 5 (by decide) (by decide))
    have hp2 := hFun_pos (div_nonneg (sq_nonneg _) (sq_nonneg _)) (hR_lt 2 5 (by decide) (by decide))
    have h2 := ha.2.2.1; positivity
  have hV2 : 0 < V2_val q := by
    unfold V2_val
    have hp0 := hFun_pos (div_nonneg (sq_nonneg _) (sq_nonneg _)) (hR_lt 0 4 (by decide) (by decide))
    have hp1 := hFun_pos (div_nonneg (sq_nonneg _) (sq_nonneg _)) (hR_lt 1 4 (by decide) (by decide))
    have h0 := ha.1; have h2 := ha.2.2.1; positivity
  have hV4 : 0 < V4_val q := by
    unfold V4_val
    have hp3 := hFun_pos (div_nonneg (sq_nonneg _) (sq_nonneg _)) (hR_lt 3 4 (by decide) (by decide))
    have hp2 := hFun_pos (div_nonneg (sq_nonneg _) (sq_nonneg _)) (hR_lt 2 4 (by decide) (by decide))
    have h0 := ha.1; have h2 := ha.2.2.1; positivity
  have har := area_eq_diag_rO_sin_gamma hq
  have hst := stewart_ids hq
  have hs02 := rO_sum_02 hq
  have hs13 := rO_sum_13 hq
  have hO0 := rO_pos hq 0; have hO1 := rO_pos hq 1
  have hO2 := rO_pos hq 2; have hO3 := rO_pos hq 3
  have hsg := sin_gamma_pos hq
  have hV13 : V1_val q + V3_val q ≤ V13_val q := by
    have hrew : V1_val q + V3_val q =
        (rEdge q 5 / 3) *
          (((rO q 2 / rEdge q 4) * hFun (REdge q 0 / REdge q 5) +
            (rO q 0 / rEdge q 4) * hFun (REdge q 1 / REdge q 5)) / rO q 3 +
           ((rO q 2 / rEdge q 4) * hFun (REdge q 3 / REdge q 5) +
            (rO q 0 / rEdge q 4) * hFun (REdge q 2 / REdge q 5)) / rO q 1) := by
      unfold V1_val V3_val
      rw [har.1, har.2.1, har.2.2.1, har.2.2.2]
      field_simp [ne_of_gt hr4, ne_of_gt hr5, ne_of_gt hO1, ne_of_gt hO3, ne_of_gt hsg]; ring
    have hwsum : rO q 2 / rEdge q 4 + rO q 0 / rEdge q 4 = 1 := by
      rw [← add_div, add_comm, hs02, div_self (ne_of_gt hr4)]
    have hj1 := hFun_concave (a := REdge q 0 / REdge q 5) (b := REdge q 1 / REdge q 5)
      (by unfold REdge; positivity) (by unfold REdge; positivity)
      (div_nonneg hO2.le hr4.le) (div_nonneg hO0.le hr4.le) hwsum
    have hj2 := hFun_concave (a := REdge q 3 / REdge q 5) (b := REdge q 2 / REdge q 5)
      (by unfold REdge; positivity) (by unfold REdge; positivity)
      (div_nonneg hO2.le hr4.le) (div_nonneg hO0.le hr4.le) hwsum
    have harg1 : rO q 2 / rEdge q 4 * (REdge q 0 / REdge q 5) +
        rO q 0 / rEdge q 4 * (REdge q 1 / REdge q 5) =
        (rO q 1 ^ 2 + rO q 0 * rO q 2) / REdge q 5 := by
      have hR5 : REdge q 5 ≠ 0 := ne_of_gt (sq_pos_of_pos hr5)
      field_simp [ne_of_gt hr4, hR5]; linear_combination hst.1
    have harg2 : rO q 2 / rEdge q 4 * (REdge q 3 / REdge q 5) +
        rO q 0 / rEdge q 4 * (REdge q 2 / REdge q 5) =
        (rO q 3 ^ 2 + rO q 0 * rO q 2) / REdge q 5 := by
      have hR5 : REdge q 5 ≠ 0 := ne_of_gt (sq_pos_of_pos hr5)
      field_simp [ne_of_gt hr4, hR5]; linear_combination hst.2.1
    rw [harg1] at hj1; rw [harg2] at hj2
    rw [hrew]; unfold V13_val
    have h1 := div_le_div_of_nonneg_right hj1 hO3.le
    have h2 := div_le_div_of_nonneg_right hj2 hO1.le
    nlinarith only [h1, h2, hr5]
  have hV24 : V2_val q + V4_val q ≤ V24_val q := by
    have hrew : V2_val q + V4_val q =
        (rEdge q 4 / 3) *
          (((rO q 3 / rEdge q 5) * hFun (REdge q 0 / REdge q 4) +
            (rO q 1 / rEdge q 5) * hFun (REdge q 3 / REdge q 4)) / rO q 2 +
           ((rO q 3 / rEdge q 5) * hFun (REdge q 1 / REdge q 4) +
            (rO q 1 / rEdge q 5) * hFun (REdge q 2 / REdge q 4)) / rO q 0) := by
      unfold V2_val V4_val
      rw [har.1, har.2.1, har.2.2.1, har.2.2.2]
      field_simp [ne_of_gt hr4, ne_of_gt hr5, ne_of_gt hO0, ne_of_gt hO2, ne_of_gt hsg]; ring
    have hwsum : rO q 3 / rEdge q 5 + rO q 1 / rEdge q 5 = 1 := by
      rw [← add_div, add_comm, hs13, div_self (ne_of_gt hr5)]
    have hj1 := hFun_concave (a := REdge q 0 / REdge q 4) (b := REdge q 3 / REdge q 4)
      (by unfold REdge; positivity) (by unfold REdge; positivity)
      (div_nonneg hO3.le hr5.le) (div_nonneg hO1.le hr5.le) hwsum
    have hj2 := hFun_concave (a := REdge q 1 / REdge q 4) (b := REdge q 2 / REdge q 4)
      (by unfold REdge; positivity) (by unfold REdge; positivity)
      (div_nonneg hO3.le hr5.le) (div_nonneg hO1.le hr5.le) hwsum
    have harg1 : rO q 3 / rEdge q 5 * (REdge q 0 / REdge q 4) +
        rO q 1 / rEdge q 5 * (REdge q 3 / REdge q 4) =
        (rO q 0 ^ 2 + rO q 1 * rO q 3) / REdge q 4 := by
      have hR4 : REdge q 4 ≠ 0 := ne_of_gt (sq_pos_of_pos hr4)
      field_simp [ne_of_gt hr5, hR4]; linear_combination hst.2.2.1
    have harg2 : rO q 3 / rEdge q 5 * (REdge q 1 / REdge q 4) +
        rO q 1 / rEdge q 5 * (REdge q 2 / REdge q 4) =
        (rO q 2 ^ 2 + rO q 1 * rO q 3) / REdge q 4 := by
      have hR4 : REdge q 4 ≠ 0 := ne_of_gt (sq_pos_of_pos hr4)
      field_simp [ne_of_gt hr5, hR4]; linear_combination hst.2.2.2
    rw [harg1] at hj1; rw [harg2] at hj2
    rw [hrew]; unfold V24_val
    have h1 := div_le_div_of_nonneg_right hj1 hO2.le
    have h2 := div_le_div_of_nonneg_right hj2 hO0.le
    nlinarith only [h1, h2, hr4]
  exact ⟨hB02, hB13, hV1, hV3, hV2, hV4, hV13, hV24⟩
lemma V13_V24_psi_bounds {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q) (hpsi : 1 ≤ psi q) :
    V13_val q ≤ V0Fun (psi q) ∧ V24_val q ≤ VStarFun (psi q) := by
  have hpb := psi_bounds hm hcc hq
  have hlt := stewart_lt_diag_sq hm hcc hq
  have hs02 := rO_sum_02 hq
  have hs13 := rO_sum_13 hq
  have hO0 := rO_pos hq 0; have hO1 := rO_pos hq 1
  have hO2 := rO_pos hq 2; have hO3 := rO_pos hq 3
  have hr4 := rEdge_pos_of_inj hcc.1 4
  have hr5 := rEdge_pos_of_inj hcc.1 5
  constructor
  · set η := (rO q 1 - rO q 3) / rEdge q 5
    have hη1 : -1 < η := by dsimp only [η]; rw [lt_div_iff₀ hr5]; linarith
    have hη2 : η < 1 := by dsimp only [η]; rw [div_lt_iff₀ hr5]; linarith
    have hrO1 : rO q 1 = (1 / 2) * rEdge q 5 * (1 + η) := by dsimp only [η]; field_simp [ne_of_gt hr5]; linarith
    have hrO3 : rO q 3 = (1 / 2) * rEdge q 5 * (1 - η) := by dsimp only [η]; field_simp [ne_of_gt hr5]; linarith
    have hprod : rO q 0 * rO q 2 = psi q * (rO q 1 * rO q 3) := by
      unfold psi; field_simp [ne_of_gt hO1, ne_of_gt hO3]
    have hxp : (rO q 1 ^ 2 + rO q 0 * rO q 2) / REdge q 5 =
        ((1 + η) ^ 2 + psi q * (1 - η ^ 2)) / 4 := by
      unfold REdge; rw [hprod, hrO1, hrO3]; field_simp [ne_of_gt hr5]; ring
    have hxm : (rO q 3 ^ 2 + rO q 0 * rO q 2) / REdge q 5 =
        ((1 - η) ^ 2 + psi q * (1 - η ^ 2)) / 4 := by
      unfold REdge; rw [hprod, hrO1, hrO3]; field_simp [ne_of_gt hr5]; ring
    have hjs := hN_js_ineq (by linarith) hpb.2 hη1 hη2
      (by rw [← hxp]; exact (div_le_one (sq_pos_of_pos hr5)).mpr hlt.1.le)
      (by rw [← hxm]; exact (div_le_one (sq_pos_of_pos hr5)).mpr hlt.2.1.le)
    have hV : V13_val q = (2 / 3) * (hFun (((1 + η) ^ 2 + psi q * (1 - η ^ 2)) / 4) / (1 - η) +
        hFun (((1 - η) ^ 2 + psi q * (1 - η ^ 2)) / 4) / (1 + η)) := by
      unfold V13_val; rw [hxp, hxm, hrO1, hrO3]
      field_simp [ne_of_gt hr5, show 1 - η ≠ 0 by linarith, show 1 + η ≠ 0 by linarith]
    rw [hV]
    have hgd : 0 ≤ gDeriv ((1 + psi q) / 4) := by
      unfold gDeriv; positivity
    have hsub : 0 ≤ (1 / 12) * gDeriv ((1 + psi q) / 4) * (psi q - 1) * (5 - psi q) * η ^ 2 := by
      have : 0 ≤ psi q - 1 := by linarith
      have : 0 ≤ 5 - psi q := by linarith [hpb.2]
      positivity
    linarith
  · set η := (rO q 0 - rO q 2) / rEdge q 4
    have hη1 : -1 < η := by dsimp only [η]; rw [lt_div_iff₀ hr4]; linarith
    have hη2 : η < 1 := by dsimp only [η]; rw [div_lt_iff₀ hr4]; linarith
    have hrO0 : rO q 0 = (1 / 2) * rEdge q 4 * (1 + η) := by dsimp only [η]; field_simp [ne_of_gt hr4]; linarith
    have hrO2 : rO q 2 = (1 / 2) * rEdge q 4 * (1 - η) := by dsimp only [η]; field_simp [ne_of_gt hr4]; linarith
    have hprod : rO q 1 * rO q 3 = (1 / psi q) * (rO q 0 * rO q 2) := by
      unfold psi; field_simp [ne_of_gt hO0, ne_of_gt hO1, ne_of_gt hO2, ne_of_gt hO3]
    have hxp : (rO q 0 ^ 2 + rO q 1 * rO q 3) / REdge q 4 =
        ((1 + η) ^ 2 + (1 / psi q) * (1 - η ^ 2)) / 4 := by
      unfold REdge; rw [hprod, hrO0, hrO2]; field_simp [ne_of_gt hr4]; ring
    have hxm : (rO q 2 ^ 2 + rO q 1 * rO q 3) / REdge q 4 =
        ((1 - η) ^ 2 + (1 / psi q) * (1 - η ^ 2)) / 4 := by
      unfold REdge; rw [hprod, hrO0, hrO2]; field_simp [ne_of_gt hr4]; ring
    have hinv0 : 0 < 1 / psi q := by positivity
    have hinv1 : 1 / psi q ≤ 1 := by rw [div_le_one (by linarith)]; exact hpsi
    have hjs := hN_js_ineq hinv0 (by linarith) hη1 hη2
      (by rw [← hxp]; exact (div_le_one (sq_pos_of_pos hr4)).mpr hlt.2.2.1.le)
      (by rw [← hxm]; exact (div_le_one (sq_pos_of_pos hr4)).mpr hlt.2.2.2.le)
    have hV : V24_val q = (2 / 3) * (hFun (((1 + η) ^ 2 + (1 / psi q) * (1 - η ^ 2)) / 4) / (1 - η) +
        hFun (((1 - η) ^ 2 + (1 / psi q) * (1 - η ^ 2)) / 4) / (1 + η)) := by
      unfold V24_val; rw [hxp, hxm, hrO0, hrO2]
      field_simp [ne_of_gt hr4, show 1 - η ≠ 0 by linarith, show 1 + η ≠ 0 by linarith]
    rw [hV]; unfold VStarFun
    have hgd : 0 ≤ gDeriv ((1 + 1 / psi q) / 4) := by unfold gDeriv; positivity
    have hηsq : η ^ 2 ≤ 1 := by nlinarith
    have hfac : 0 ≤ gDeriv ((1 + 1 / psi q) / 4) * (1 - 1 / psi q) * (5 - 1 / psi q) := by
      have : 0 ≤ 1 - 1 / psi q := by linarith
      have : 0 ≤ 5 - 1 / psi q := by linarith
      positivity
    nlinarith
def FrameCond (q : Fin 4 → ℂ) : Prop :=
  1 ≤ psi q ∧ 0 ≤ a13 q ∧ 0 ≤ a24 q
lemma lam'_comp_equiv {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hinj : Function.Injective q) (σ : Fin 4 ≃ Fin 4) :
    lam' (m ∘ σ) (q ∘ σ) = lam' m q := by
  have hM : totMass (m ∘ σ) = totMass m := by
    unfold totMass; exact Equiv.sum_comp σ m
  have hU : potU (m ∘ σ) (q ∘ σ) = potU m q := by
    have h1 := sum_edges_eq_half_sum_offdiag
      (fun i j => m (σ i) * m (σ j) / ‖q (σ j) - q (σ i)‖)
      (fun i j => by rw [norm_sub_rev]; ring)
    have h2 := sum_edges_eq_half_sum_offdiag
      (fun i j => m i * m j / ‖q j - q i‖)
      (fun i j => by rw [norm_sub_rev]; ring)
    rw [smul_eq_mul] at h1 h2
    have hbij : ∑ i : Fin 4, ∑ j ∈ univ.erase i, m (σ i) * m (σ j) / ‖q (σ j) - q (σ i)‖ =
        ∑ i : Fin 4, ∑ j ∈ univ.erase i, m i * m j / ‖q j - q i‖ := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨σ p.1, σ p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [mem_sigma, mem_univ, mem_erase, true_and, and_true] at hp ⊢
        exact fun h => hp (σ.injective h)
      · intro p1 _ p2 _ h
        exact Sigma.ext (σ.injective (congrArg Sigma.fst h))
          (heq_of_eq (σ.injective (congrArg Sigma.snd h)))
      · intro p hp
        simp only [mem_sigma, mem_univ, mem_erase, true_and, and_true] at hp
        refine ⟨⟨σ.symm p.1, σ.symm p.2⟩, ?_, by simp⟩
        simp only [mem_sigma, mem_univ, mem_erase, true_and, and_true]
        exact fun h => hp (by rw [← σ.apply_symm_apply p.1, ← σ.apply_symm_apply p.2, h])
      · intro p _; rfl
    change ∑ e : Fin 6, m (σ (eFst e)) * m (σ (eSnd e)) / ‖q (σ (eSnd e)) - q (σ (eFst e))‖ =
      ∑ e : Fin 6, m (eFst e) * m (eSnd e) / ‖q (eSnd e) - q (eFst e)‖
    linarith
  have hI : momI (m ∘ σ) (q ∘ σ) = momI m q := by
    rw [momI_eq_pairSum (m ∘ σ) (fun i => hm (σ i)) (q ∘ σ), momI_eq_pairSum m hm q, hM]
    congr 1
    have h1 := sum_edges_eq_half_sum_offdiag
      (fun i j => m (σ i) * m (σ j) * ‖q (σ j) - q (σ i)‖ ^ 2)
      (fun i j => by rw [norm_sub_rev]; ring)
    have h2 := sum_edges_eq_half_sum_offdiag
      (fun i j => m i * m j * ‖q j - q i‖ ^ 2)
      (fun i j => by rw [norm_sub_rev]; ring)
    rw [smul_eq_mul] at h1 h2
    have hbij : ∑ i : Fin 4, ∑ j ∈ univ.erase i, m (σ i) * m (σ j) * ‖q (σ j) - q (σ i)‖ ^ 2 =
        ∑ i : Fin 4, ∑ j ∈ univ.erase i, m i * m j * ‖q j - q i‖ ^ 2 := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨σ p.1, σ p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [mem_sigma, mem_univ, mem_erase, true_and, and_true] at hp ⊢
        exact fun h => hp (σ.injective h)
      · intro p1 _ p2 _ h
        exact Sigma.ext (σ.injective (congrArg Sigma.fst h))
          (heq_of_eq (σ.injective (congrArg Sigma.snd h)))
      · intro p hp
        simp only [mem_sigma, mem_univ, mem_erase, true_and, and_true] at hp
        refine ⟨⟨σ.symm p.1, σ.symm p.2⟩, ?_, by simp⟩
        simp only [mem_sigma, mem_univ, mem_erase, true_and, and_true]
        exact fun h => hp (by rw [← σ.apply_symm_apply p.1, ← σ.apply_symm_apply p.2, h])
      · intro p _; rfl
    change ∑ e : Fin 6, m (σ (eFst e)) * m (σ (eSnd e)) * ‖q (σ (eSnd e)) - q (σ (eFst e))‖ ^ 2 =
      ∑ e : Fin 6, m (eFst e) * m (eSnd e) * ‖q (eSnd e) - q (eFst e)‖ ^ 2
    linarith
  have _ := hinj
  unfold lam'; rw [hU, hM, hI]
lemma lam'_conj {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) (q : Fin 4 → ℂ) :
    lam' m (fun i => star (q i)) = lam' m q := by
  have hU : potU m (fun i => star (q i)) = potU m q := by
    unfold potU; refine sum_congr rfl fun e _ => by rw [← star_sub, norm_star]
  have hI : momI m (fun i => star (q i)) = momI m q := by
    rw [momI_eq_pairSum m hm, momI_eq_pairSum m hm]
    congr 1; refine sum_congr rfl fun e _ => by rw [← star_sub, norm_star]
  unfold lam'; rw [hU, hI]
private lemma boundB_cyc (q : Fin 4 → ℂ) (y : ℂ) (t : ℝ) :
    boundB (fun k => q (k + 1)) y t = boundB q y t := by
  let q' : Fin 4 → ℂ := fun k => q (k + 1)
  have hA' : ∀ i : Fin 4, area q' i = -area q (i + 1) := by
    intro i
    have h01 : (0 + 1 : Fin 4) = 1 := rfl; have h11 : (1 + 1 : Fin 4) = 2 := rfl
    have h21 : (2 + 1 : Fin 4) = 3 := rfl; have h31 : (3 + 1 : Fin 4) = 0 := rfl
    rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
      (dsimp only [q']; simp only [h01, h11, h21, h31, area_zero, area_one, area_two, area_three,
        triArea, cross, Complex.sub_re, Complex.sub_im] <;> ring)
  have hm00 : m2_00 q' = -m2_00 q := by
    unfold m2_00; rw [Fin.sum_univ_four, Fin.sum_univ_four, hA' 0, hA' 1, hA' 2, hA' 3]
    dsimp only [q']; change -area q 1 * (q 1).re ^ 2 + -area q 2 * (q 2).re ^ 2 +
      -area q 3 * (q 3).re ^ 2 + -area q 0 * (q 0).re ^ 2 = _; ring
  have hm01 : m2_01 q' = -m2_01 q := by
    unfold m2_01; rw [Fin.sum_univ_four, Fin.sum_univ_four, hA' 0, hA' 1, hA' 2, hA' 3]
    dsimp only [q']; change -area q 1 * (q 1).re * (q 1).im + -area q 2 * (q 2).re * (q 2).im +
      -area q 3 * (q 3).re * (q 3).im + -area q 0 * (q 0).re * (q 0).im = _; ring
  have hm11 : m2_11 q' = -m2_11 q := by
    unfold m2_11; rw [Fin.sum_univ_four, Fin.sum_univ_four, hA' 0, hA' 1, hA' 2, hA' 3]
    dsimp only [q']; change -area q 1 * (q 1).im ^ 2 + -area q 2 * (q 2).im ^ 2 +
      -area q 3 * (q 3).im ^ 2 + -area q 0 * (q 0).im ^ 2 = _; ring
  have hinv_n : ∀ z : ℂ, ‖invM2 q' z‖ ^ 2 = ‖invM2 q z‖ ^ 2 := fun z => by
    have hdet : detM2 q' = detM2 q := by unfold detM2; rw [hm00, hm01, hm11]; ring
    have heq : invM2 q' z = -invM2 q z := by
      unfold invM2; rw [hdet, hm00, hm01, hm11, ← smul_neg]
      congr 1; apply Complex.ext <;> simp <;> ring
    rw [heq, norm_neg]
  change boundB q' y t = boundB q y t
  unfold boundB dWeight REdge rEdge nEdge
  rw [Fin.sum_univ_six, Fin.sum_univ_six]
  simp only [hinv_n]
  change (1 / 3) * (t * ‖q 2 - q 1‖ ^ 3 - 1) * area q' 0 * area q' 1 * ‖q 2 - q 1‖ ^ 2 *
      ‖invM2 q (q 1 + q 2 - y)‖ ^ 2 +
    (1 / 3) * (t * ‖q 3 - q 2‖ ^ 3 - 1) * area q' 1 * area q' 2 * ‖q 3 - q 2‖ ^ 2 *
      ‖invM2 q (q 2 + q 3 - y)‖ ^ 2 +
    (1 / 3) * (t * ‖q 0 - q 3‖ ^ 3 - 1) * area q' 2 * area q' 3 * ‖q 0 - q 3‖ ^ 2 *
      ‖invM2 q (q 3 + q 0 - y)‖ ^ 2 +
    (1 / 3) * (t * ‖q 0 - q 1‖ ^ 3 - 1) * area q' 0 * area q' 3 * ‖q 0 - q 1‖ ^ 2 *
      ‖invM2 q (q 1 + q 0 - y)‖ ^ 2 +
    (1 / 3) * (t * ‖q 3 - q 1‖ ^ 3 - 1) * area q' 0 * area q' 2 * ‖q 3 - q 1‖ ^ 2 *
      ‖invM2 q (q 1 + q 3 - y)‖ ^ 2 +
    (1 / 3) * (t * ‖q 0 - q 2‖ ^ 3 - 1) * area q' 1 * area q' 3 * ‖q 0 - q 2‖ ^ 2 *
      ‖invM2 q (q 2 + q 0 - y)‖ ^ 2 =
    (1 / 3) * (t * ‖q 1 - q 0‖ ^ 3 - 1) * area q 0 * area q 1 * ‖q 1 - q 0‖ ^ 2 *
      ‖invM2 q (q 0 + q 1 - y)‖ ^ 2 +
    (1 / 3) * (t * ‖q 2 - q 1‖ ^ 3 - 1) * area q 1 * area q 2 * ‖q 2 - q 1‖ ^ 2 *
      ‖invM2 q (q 1 + q 2 - y)‖ ^ 2 +
    (1 / 3) * (t * ‖q 3 - q 2‖ ^ 3 - 1) * area q 2 * area q 3 * ‖q 3 - q 2‖ ^ 2 *
      ‖invM2 q (q 2 + q 3 - y)‖ ^ 2 +
    (1 / 3) * (t * ‖q 3 - q 0‖ ^ 3 - 1) * area q 0 * area q 3 * ‖q 3 - q 0‖ ^ 2 *
      ‖invM2 q (q 0 + q 3 - y)‖ ^ 2 +
    (1 / 3) * (t * ‖q 2 - q 0‖ ^ 3 - 1) * area q 0 * area q 2 * ‖q 2 - q 0‖ ^ 2 *
      ‖invM2 q (q 0 + q 2 - y)‖ ^ 2 +
    (1 / 3) * (t * ‖q 3 - q 1‖ ^ 3 - 1) * area q 1 * area q 3 * ‖q 3 - q 1‖ ^ 2 *
      ‖invM2 q (q 1 + q 3 - y)‖ ^ 2
  rw [hA' 0, hA' 1, hA' 2, hA' 3, norm_sub_rev (q 0) (q 3), norm_sub_rev (q 0) (q 1),
    norm_sub_rev (q 0) (q 2), add_comm (q 3) (q 0), add_comm (q 1) (q 0), add_comm (q 2) (q 0)]
  have h01 : (0 + 1 : Fin 4) = 1 := rfl; have h11 : (1 + 1 : Fin 4) = 2 := rfl
  have h21 : (2 + 1 : Fin 4) = 3 := rfl; have h31 : (3 + 1 : Fin 4) = 0 := rfl
  simp only [h01, h11, h21, h31]
  ring
private lemma boundB_swap_conj (q : Fin 4 → ℂ) (τ : Fin 4 ≃ Fin 4) (y : ℂ) (t : ℝ)
    (hτ : τ = Equiv.swap 0 2 ∨ τ = Equiv.swap 1 3) :
    boundB (fun k => star (q (τ k))) (star y) t = boundB q y t := by
  let q' : Fin 4 → ℂ := fun k => star (q (τ k))
  have hA' : ∀ i : Fin 4, area q' i = area q (τ i) := by
    intro i; dsimp only [q']; rw [area_conj]
    rcases hτ with rfl | rfl <;>
    rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
      (simp only [Equiv.swap_apply_def, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
        area_zero, area_one, area_two, area_three, triArea, cross,
        Complex.sub_re, Complex.sub_im]; ring)
  have hre : ∀ z : ℂ, (star z).re = z.re := fun z => Complex.conj_re z
  have him : ∀ z : ℂ, (star z).im = -z.im := fun z => Complex.conj_im z
  have hm00 : m2_00 q' = m2_00 q := by
    unfold m2_00
    have h1 : ∀ i, area q' i * (q' i).re ^ 2 = area q (τ i) * (q (τ i)).re ^ 2 := fun i => by
      rw [hA' i]; dsimp only [q']; rw [hre]
    simp_rw [h1]; exact Equiv.sum_comp τ (fun i => area q i * (q i).re ^ 2)
  have hm01 : m2_01 q' = -m2_01 q := by
    unfold m2_01
    have h1 : ∀ i, area q' i * (q' i).re * (q' i).im = -(area q (τ i) * (q (τ i)).re * (q (τ i)).im) :=
      fun i => by rw [hA' i]; dsimp only [q']; rw [hre, him]; ring
    simp_rw [h1, sum_neg_distrib]
    congr 1; exact Equiv.sum_comp τ (fun i => area q i * (q i).re * (q i).im)
  have hm11 : m2_11 q' = m2_11 q := by
    unfold m2_11
    have h1 : ∀ i, area q' i * (q' i).im ^ 2 = area q (τ i) * (q (τ i)).im ^ 2 := fun i => by
      rw [hA' i]; dsimp only [q']; rw [him]; ring
    simp_rw [h1]; exact Equiv.sum_comp τ (fun i => area q i * (q i).im ^ 2)
  have hinv_n : ∀ z : ℂ, ‖invM2 q' (star z)‖ ^ 2 = ‖invM2 q z‖ ^ 2 := fun z => by
    have hdet : detM2 q' = detM2 q := by unfold detM2; rw [hm00, hm01, hm11]; ring
    have heq : invM2 q' (star z) = star (invM2 q z) := by
      unfold invM2; rw [hdet, hm00, hm01, hm11]
      apply Complex.ext
      · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, hre, him]; ring
      · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, hre, him]; ring
    rw [heq, norm_star]
  have hpair := sum_edges_eq_half_sum_offdiag
    (fun i j => (1 / 3) * (t * ‖q' j - q' i‖ ^ 3 - 1) * area q' i * area q' j *
      ‖q' j - q' i‖ ^ 2 * ‖invM2 q' (q' i + q' j - star y)‖ ^ 2)
    (fun i j => by rw [norm_sub_rev, add_comm (q' j) (q' i)]; ring)
  have hpair2 := sum_edges_eq_half_sum_offdiag
    (fun i j => (1 / 3) * (t * ‖q j - q i‖ ^ 3 - 1) * area q i * area q j *
      ‖q j - q i‖ ^ 2 * ‖invM2 q (q i + q j - y)‖ ^ 2)
    (fun i j => by rw [norm_sub_rev, add_comm (q j) (q i)]; ring)
  rw [smul_eq_mul] at hpair hpair2
  have hbij : ∑ i : Fin 4, ∑ j ∈ univ.erase i,
      (1 / 3) * (t * ‖q' j - q' i‖ ^ 3 - 1) * area q' i * area q' j *
        ‖q' j - q' i‖ ^ 2 * ‖invM2 q' (q' i + q' j - star y)‖ ^ 2 =
      ∑ i : Fin 4, ∑ j ∈ univ.erase i,
      (1 / 3) * (t * ‖q j - q i‖ ^ 3 - 1) * area q i * area q j *
        ‖q j - q i‖ ^ 2 * ‖invM2 q (q i + q j - y)‖ ^ 2 := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨τ p.1, τ p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_sigma, mem_univ, mem_erase, true_and, and_true] at hp ⊢
      exact fun h => hp (τ.injective h)
    · intro p1 _ p2 _ h
      exact Sigma.ext (τ.injective (congrArg Sigma.fst h))
        (heq_of_eq (τ.injective (congrArg Sigma.snd h)))
    · intro p hp
      simp only [mem_sigma, mem_univ, mem_erase, true_and, and_true] at hp
      refine ⟨⟨τ.symm p.1, τ.symm p.2⟩, ?_, by simp⟩
      simp only [mem_sigma, mem_univ, mem_erase, true_and, and_true]
      exact fun h => hp (by rw [← τ.apply_symm_apply p.1, ← τ.apply_symm_apply p.2, h])
    · intro p _
      dsimp only [q']
      rw [hA' p.1, hA' p.2, ← star_sub, norm_star, ← star_add, ← star_sub, hinv_n]
  change 2 * boundB q' (star y) t = _ at hpair
  change 2 * boundB q y t = _ at hpair2
  linarith
lemma reduce_to_frame
    (hframe : ∀ (m : Fin 4 → ℝ) (q : Fin 4 → ℂ), (∀ i, 0 < m i) →
      IsCentralConfiguration m q → ConvexInOrder q → FrameCond q →
      ∃ y : ℂ, boundB q y (lam' m q) < 1) :
    ∀ (m : Fin 4 → ℝ) (q : Fin 4 → ℂ), (∀ i, 0 < m i) →
      IsCentralConfiguration m q → ConvexInOrder q →
      ∃ y : ℂ, boundB q y (lam' m q) < 1 := by
  have hstep3 : ∀ (m : Fin 4 → ℝ) (q : Fin 4 → ℂ), (∀ i, 0 < m i) →
      IsCentralConfiguration m q → ConvexInOrder q → 1 ≤ psi q → 0 ≤ a13 q →
      ∃ y : ℂ, boundB q y (lam' m q) < 1 := by
    intro m q hm hcc hq hpsi ha13
    by_cases ha24 : 0 ≤ a24 q
    · exact hframe m q hm hcc hq ⟨hpsi, ha13, ha24⟩
    · push Not at ha24
      let τ : Fin 4 ≃ Fin 4 := Equiv.swap 1 3
      let m' : Fin 4 → ℝ := m ∘ τ
      let q' : Fin 4 → ℂ := fun k => star (q (τ k))
      have hm' : ∀ i, 0 < m' i := fun i => hm (τ i)
      have hcc' : IsCentralConfiguration m' q' := (cc_conj hm').mpr ((cc_comp_equiv hm τ).mpr hcc)
      have hA' : ∀ i, area q' i = area q (τ i) := by
        intro i; dsimp only [q']; rw [area_conj]
        rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
          (simp only [τ, Equiv.swap_apply_def, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
            area_zero, area_one, area_two, area_three, triArea, cross,
            Complex.sub_re, Complex.sub_im]; ring)
      have hq' : ConvexInOrder q' := by
        rw [convexInOrder_iff_areas] at hq ⊢
        rw [hA' 0, hA' 1, hA' 2, hA' 3]
        simp only [τ, Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_def,
          Fin.isValue, Fin.reduceEq, ite_false]
        exact ⟨hq.1, hq.2.2.2, hq.2.2.1, hq.2.1⟩
      have hO' : diagCross q' = star (diagCross q) := by
        unfold diagCross
        rw [hA' 0, hA' 2]
        have hτ0 : τ 0 = 0 := by decide
        have hτ2 : τ 2 = 2 := by decide
        dsimp only [q']; rw [hτ0, hτ2]
        simp only [Complex.real_smul, star_mul', star_add, Complex.star_def, Complex.conj_ofReal]
      have hrO' : ∀ i, rO q' i = rO q (τ i) := fun i => by
        unfold rO; rw [hO']; dsimp only [q']; rw [← star_sub, norm_star]
      have hpsi' : psi q' = psi q := by
        unfold psi; rw [hrO' 0, hrO' 1, hrO' 2, hrO' 3]
        change (rO q 0 * rO q 2) / (rO q 3 * rO q 1) = _; ring
      have hang_conj : ∀ u v : ℂ, angBetween (star u) (star v) = angBetween v u := fun u v => by
        unfold angBetween
        rw [norm_star, norm_star, mul_comm ‖v‖ ‖u‖,
          show dotC (star u) (star v) = dotC v u by
            simp only [dotC, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring]
      have hang_eq : ∀ (a b c : ℂ), angBetween (star b - star a) (star c - star a) =
          angBetween (c - a) (b - a) := fun a b c => by
        rw [← star_sub, ← star_sub, hang_conj]
      have hα0 : angV q' 0 = angV q 0 := by
        unfold angV; dsimp only [q']; change angBetween (star (q 3) - star (q 0)) (star (q 1) - star (q 0)) = _
        rw [hang_eq]; rfl
      have hα2 : angV q' 2 = angV q 2 := by
        unfold angV; dsimp only [q']; change angBetween (star (q 1) - star (q 2)) (star (q 3) - star (q 2)) = _
        rw [hang_eq]; rfl
      have hα1 : angV q' 1 = angV q 3 := by
        unfold angV; dsimp only [q']; change angBetween (star (q 2) - star (q 3)) (star (q 0) - star (q 3)) = _
        rw [hang_eq]; rfl
      have hα3 : angV q' 3 = angV q 1 := by
        unfold angV; dsimp only [q']; change angBetween (star (q 0) - star (q 1)) (star (q 2) - star (q 1)) = _
        rw [hang_eq]; rfl
      have ha13' : a13 q' = a13 q := by unfold a13; rw [hα0, hα2]
      have ha24' : a24 q' = -a24 q := by unfold a24; rw [hα1, hα3]; ring
      obtain ⟨y', hy'⟩ := hframe m' q' hm' hcc' hq' ⟨by linarith, by linarith, by linarith⟩
      refine ⟨star y', ?_⟩
      have hlam' : lam' m' q' = lam' m q :=
        (lam'_conj hm' (q ∘ τ)).trans (lam'_comp_equiv hm hcc.1 τ)
      rw [← hlam', ← boundB_swap_conj q τ (star y') (lam' m' q') (Or.inr rfl), star_star]
      exact hy'
  have hstep2 : ∀ (m : Fin 4 → ℝ) (q : Fin 4 → ℂ), (∀ i, 0 < m i) →
      IsCentralConfiguration m q → ConvexInOrder q → 1 ≤ psi q →
      ∃ y : ℂ, boundB q y (lam' m q) < 1 := by
    intro m q hm hcc hq hpsi
    by_cases ha13 : 0 ≤ a13 q
    · exact hstep3 m q hm hcc hq hpsi ha13
    · push Not at ha13
      let τ : Fin 4 ≃ Fin 4 := Equiv.swap 0 2
      let m' : Fin 4 → ℝ := m ∘ τ
      let q' : Fin 4 → ℂ := fun k => star (q (τ k))
      have hm' : ∀ i, 0 < m' i := fun i => hm (τ i)
      have hcc' : IsCentralConfiguration m' q' := (cc_conj hm').mpr ((cc_comp_equiv hm τ).mpr hcc)
      have hA' : ∀ i, area q' i = area q (τ i) := by
        intro i; dsimp only [q']; rw [area_conj]
        rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
          (simp only [τ, Equiv.swap_apply_def, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
            area_zero, area_one, area_two, area_three, triArea, cross,
            Complex.sub_re, Complex.sub_im]; ring)
      have hq' : ConvexInOrder q' := by
        rw [convexInOrder_iff_areas] at hq ⊢
        rw [hA' 0, hA' 1, hA' 2, hA' 3]
        simp only [τ, Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_def,
          Fin.isValue, Fin.reduceEq, ite_false]
        exact ⟨hq.2.2.1, hq.2.1, hq.1, hq.2.2.2⟩
      have hO' : diagCross q' = star (diagCross q) := by
        unfold diagCross
        rw [hA' 0, hA' 2]
        have hτ0 : τ 0 = 2 := by decide
        have hτ2 : τ 2 = 0 := by decide
        dsimp only [q']; rw [hτ0, hτ2, add_comm (area q 2), add_comm (area q 2 • star (q 2))]
        simp only [Complex.real_smul, star_mul', star_add, Complex.star_def, Complex.conj_ofReal]
      have hrO' : ∀ i, rO q' i = rO q (τ i) := fun i => by
        unfold rO; rw [hO']; dsimp only [q']; rw [← star_sub, norm_star]
      have hpsi' : psi q' = psi q := by
        unfold psi; rw [hrO' 0, hrO' 1, hrO' 2, hrO' 3]
        change (rO q 2 * rO q 0) / (rO q 1 * rO q 3) = _; ring
      have hang_conj : ∀ u v : ℂ, angBetween (star u) (star v) = angBetween v u := fun u v => by
        unfold angBetween
        rw [norm_star, norm_star, mul_comm ‖v‖ ‖u‖,
          show dotC (star u) (star v) = dotC v u by
            simp only [dotC, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring]
      have hang_eq : ∀ (a b c : ℂ), angBetween (star b - star a) (star c - star a) =
          angBetween (c - a) (b - a) := fun a b c => by
        rw [← star_sub, ← star_sub, hang_conj]
      have hα0 : angV q' 0 = angV q 2 := by
        unfold angV; dsimp only [q']; change angBetween (star (q 1) - star (q 2)) (star (q 3) - star (q 2)) = _
        rw [hang_eq]; rfl
      have hα2 : angV q' 2 = angV q 0 := by
        unfold angV; dsimp only [q']; change angBetween (star (q 3) - star (q 0)) (star (q 1) - star (q 0)) = _
        rw [hang_eq]; rfl
      have ha13' : a13 q' = -a13 q := by unfold a13; rw [hα0, hα2]; ring
      obtain ⟨y', hy'⟩ := hstep3 m' q' hm' hcc' hq' (by linarith) (by linarith)
      refine ⟨star y', ?_⟩
      have hlam' : lam' m' q' = lam' m q :=
        (lam'_conj hm' (q ∘ τ)).trans (lam'_comp_equiv hm hcc.1 τ)
      rw [← hlam', ← boundB_swap_conj q τ (star y') (lam' m' q') (Or.inl rfl), star_star]
      exact hy'
  intro m q hm hcc hq
  by_cases hpsi : 1 ≤ psi q
  · exact hstep2 m q hm hcc hq hpsi
  · push Not at hpsi
    let cyc : Fin 4 ≃ Fin 4 := Equiv.addRight (1 : Fin 4)
    let m' : Fin 4 → ℝ := m ∘ cyc
    let q' : Fin 4 → ℂ := q ∘ cyc
    have hm' : ∀ i, 0 < m' i := fun i => hm (cyc i)
    have hcc' : IsCentralConfiguration m' q' := (cc_comp_equiv hm cyc).mpr hcc
    have hA' : ∀ i, area q' i = -area q (i + 1) := by
      intro i
      have h01 : (0 + 1 : Fin 4) = 1 := rfl; have h11 : (1 + 1 : Fin 4) = 2 := rfl
      have h21 : (2 + 1 : Fin 4) = 3 := rfl; have h31 : (3 + 1 : Fin 4) = 0 := rfl
      rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
        (simp only [q', cyc, Function.comp_apply, Equiv.coe_addRight, h01, h11, h21, h31,
          area_zero, area_one, area_two, area_three,
          triArea, cross, Complex.sub_re, Complex.sub_im]; try ring)
    have hq' : ConvexInOrder q' := by
      rw [convexInOrder_iff_areas] at hq ⊢
      rw [hA' 0, hA' 1, hA' 2, hA' 3]
      change 0 < -area q 1 ∧ -area q 2 < 0 ∧ 0 < -area q 3 ∧ -area q 0 < 0
      exact ⟨by linarith [hq.2.1], by linarith [hq.2.2.1], by linarith [hq.2.2.2], by linarith [hq.1]⟩
    have hO' : diagCross q' = diagCross q := by
      rw [diagCross_eq_other q]
      unfold diagCross; rw [hA' 0, hA' 2]; rfl
    have hrO' : ∀ i, rO q' i = rO q (i + 1) := fun i => by unfold rO; rw [hO']; rfl
    have hpsi' : psi q' = (psi q)⁻¹ := by
      unfold psi; rw [hrO' 0, hrO' 1, hrO' 2, hrO' 3]
      change (rO q 1 * rO q 3) / (rO q 2 * rO q 0) = _
      rw [inv_div]; ring
    have hpsi_ge : 1 ≤ psi q' := by
      rw [hpsi', one_le_inv₀ (psi_pos hq)]; exact hpsi.le
    obtain ⟨y', hy'⟩ := hstep2 m' q' hm' hcc' hq' hpsi_ge
    refine ⟨y', ?_⟩
    have hlam' : lam' m' q' = lam' m q := lam'_comp_equiv hm hcc.1 cyc
    rw [← hlam', ← boundB_cyc q y' (lam' m' q')]
    exact hy'
noncomputable def rCirc (q : Fin 4 → ℂ) : ℝ := min (rEdge q 4) (rEdge q 5)
noncomputable def tCirc (q : Fin 4 → ℂ) : ℝ := (rCirc q ^ 3)⁻¹
noncomputable def B13p_val (q : Fin 4 → ℂ) : ℝ :=
  V13_val q * cscSq (angV q 2) + V1_val q * (cscSq (angV q 0) - cscSq (angV q 2))
noncomputable def B13_val (q : Fin 4 → ℂ) : ℝ := V13_val q * cscSq (angV q 0)
noncomputable def B24_val (q : Fin 4 → ℂ) : ℝ := V24_val q * cscSq (angV q 3)
noncomputable def B13hatp_val (q : Fin 4 → ℂ) : ℝ :=
  B13p_val q + (rEdge q 5 ^ 3 / rCirc q ^ 3 - 1) * (B13p_val q - B0 q)
noncomputable def B24hat_val (q : Fin 4 → ℂ) : ℝ :=
  B24_val q + (rEdge q 4 ^ 3 / rCirc q ^ 3 - 1) * (B24_val q - B0 q)
noncomputable def gainE (q : Fin 4 → ℂ) : ℝ :=
  WWeight q (tCirc q) * ‖invM2 q (nEdge q 5 - nEdge q 4)‖ ^ 2
lemma cscSq_eq_one_add_cotR_sq {x : ℝ} (hs : sin x ≠ 0) :
    cscSq x = 1 + cotR x ^ 2 := by
  unfold cscSq cotR
  have hid := Real.sin_sq_add_cos_sq x
  field_simp [hs]; linarith
lemma rCirc_pos {q : Fin 4 → ℂ} (hinj : Function.Injective q) : 0 < rCirc q :=
  lt_min (rEdge_pos_of_inj hinj 4) (rEdge_pos_of_inj hinj 5)
lemma tCirc_pos {q : Fin 4 → ℂ} (hinj : Function.Injective q) : 0 < tCirc q :=
  inv_pos.mpr (pow_pos (rCirc_pos hinj) 3)
lemma tCirc_lt_lam' {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q) :
    tCirc q < lam' m q := by
  have hsg := (convex_cc_signs hm hcc hq).2
  have h4 := hsg 4 (by decide); have h5 := hsg 5 (by decide)
  unfold sEdge at h4 h5
  change (rEdge q 4 ^ 3)⁻¹ < lam' m q at h4
  change (rEdge q 5 ^ 3)⁻¹ < lam' m q at h5
  unfold tCirc rCirc
  rcases min_cases (rEdge q 4) (rEdge q 5) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> rw [heq]
  · exact h4
  · exact h5
lemma ends_bounds {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q) (hf : FrameCond q) :
    angV q 0 ≤ pi / 2 ∧ pi / 2 ≤ angV q 3 ∧
    cscSq (angV q 2) ≤ cscSq (angV q 0) ∧ cscSq (angV q 1) ≤ cscSq (angV q 3) ∧
    boundB q (nEdge q 4) (tCirc q) ≤ B13hatp_val q ∧
    boundB q (nEdge q 5) (tCirc q) ≤ B24hat_val q ∧
    B13hatp_val q ≤ B13p_val q ∧ B13p_val q ≤ B13_val q ∧
    B13_val q < (4 / 3) * V0Fun (psi q) ∧ (4 / 3) * V0Fun (psi q) < 4 / 3 := by
  have hcot := cotR_sums_and_diffs hq
  have hr4 := rEdge_pos_of_inj hcc.1 4
  have hr5 := rEdge_pos_of_inj hcc.1 5
  have hsg := sin_gamma_pos hq
  have hp_ge : 0 ≤ (1 / 2) * (cotR (angV q 0) + cotR (angV q 2)) := by
    rw [hcot.1]
    have h1 : 0 ≤ 1 - 1 / psi q := by
      rw [sub_nonneg, div_le_one (by linarith [hf.1])]; exact hf.1
    positivity
  have hp'_le : (1 / 2) * (cotR (angV q 1) + cotR (angV q 3)) ≤ 0 := by
    rw [hcot.2.1]
    have h1 : 0 ≤ psi q - 1 := by linarith [hf.1]
    have h2 : 0 ≤ rEdge q 5 * (psi q - 1) / (rEdge q 4 * sin (gamma q)) := by positivity
    rw [neg_div]; linarith
  have hcot0_ge : |cotR (angV q 2)| ≤ cotR (angV q 0) := by
    have ha13 := hf.2.1; unfold a13 at ha13
    rw [abs_le]; constructor <;> linarith
  have hcot3_ge : |cotR (angV q 1)| ≤ -cotR (angV q 3) := by
    have ha24 := hf.2.2; unfold a24 at ha24
    rw [abs_le]; constructor <;> linarith
  have hcot0_nonneg : 0 ≤ cotR (angV q 0) := (abs_nonneg _).trans hcot0_ge
  have hcot3_nonpos : cotR (angV q 3) ≤ 0 := by linarith [abs_nonneg (cotR (angV q 1))]
  have hα0_le : angV q 0 ≤ pi / 2 := by
    have hcos : 0 ≤ cos (angV q 0) := by
      unfold cotR at hcot0_nonneg
      exact ((div_nonneg_iff.mp hcot0_nonneg).resolve_right
        (fun h => by linarith [h.2, sin_angV_pos hq 0])).1
    by_contra hgt; push Not at hgt
    have := Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨(angV_pos hq 0).le, (angV_lt_pi hq 0).le⟩ hgt
    rw [Real.cos_pi_div_two] at this; linarith
  have hα3_ge : pi / 2 ≤ angV q 3 := by
    have hcos : cos (angV q 3) ≤ 0 := by
      unfold cotR at hcot3_nonpos
      exact ((div_nonpos_iff.mp hcot3_nonpos).resolve_left
        (fun h => by linarith [h.2, sin_angV_pos hq 3])).1
    by_contra hlt; push Not at hlt
    have := Real.strictAntiOn_cos ⟨(angV_pos hq 3).le, (angV_lt_pi hq 3).le⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt
    rw [Real.cos_pi_div_two] at this; linarith
  have hcsc02 : cscSq (angV q 2) ≤ cscSq (angV q 0) := by
    rw [cscSq_eq_one_add_cotR_sq (ne_of_gt (sin_angV_pos hq 2)),
      cscSq_eq_one_add_cotR_sq (ne_of_gt (sin_angV_pos hq 0))]
    nlinarith only [hcot0_ge, sq_abs (cotR (angV q 2)), abs_nonneg (cotR (angV q 2))]
  have hcsc13 : cscSq (angV q 1) ≤ cscSq (angV q 3) := by
    rw [cscSq_eq_one_add_cotR_sq (ne_of_gt (sin_angV_pos hq 1)),
      cscSq_eq_one_add_cotR_sq (ne_of_gt (sin_angV_pos hq 3))]
    nlinarith only [hcot3_ge, sq_abs (cotR (angV q 1)), abs_nonneg (cotR (angV q 1))]
  have hj := jensen_ends hm hcc hq
  have hv := V13_V24_psi_bounds hm hcc hq hf.1
  have hB13_base : boundB q (nEdge q 4) (rEdge q 5 ^ 3)⁻¹ ≤ B13p_val q := by
    rw [hj.1]; unfold B13p_val
    have hcsc2_pos : 0 < cscSq (angV q 2) := inv_pos.mpr (sq_pos_of_pos (sin_angV_pos hq 2))
    nlinarith only [hj.2.2.2.2.2.2.1, hcsc2_pos]
  have hB13p_le : B13p_val q ≤ B13_val q := by
    unfold B13p_val B13_val
    have hV1_le : V1_val q ≤ V13_val q := by linarith [hj.2.2.2.1, hj.2.2.2.2.2.2.1]
    nlinarith only [hV1_le, hcsc02]
  have hB24_base : boundB q (nEdge q 5) (rEdge q 4 ^ 3)⁻¹ ≤ B24_val q := by
    rw [hj.2.1]; unfold B24_val
    have hcsc3_pos : 0 < cscSq (angV q 3) := inv_pos.mpr (sq_pos_of_pos (sin_angV_pos hq 3))
    nlinarith only [hj.2.2.2.2.1, hj.2.2.2.2.2.2.2, hcsc13, hcsc3_pos]
  have hdet : detM2 q ≠ 0 := detM2_ne_zero_of_convex hq
  have hrc := rCirc_pos hcc.1
  have hrat5 : 1 ≤ rEdge q 5 ^ 3 / rCirc q ^ 3 := by
    rw [one_le_div (pow_pos hrc 3)]
    exact pow_le_pow_left₀ hrc.le (min_le_right _ _) 3
  have hrat4 : 1 ≤ rEdge q 4 ^ 3 / rCirc q ^ 3 := by
    rw [one_le_div (pow_pos hrc 3)]
    exact pow_le_pow_left₀ hrc.le (min_le_left _ _) 3
  have hB02_t : boundB q (nEdge q 4) (tCirc q) ≤ B13hatp_val q := by
    rw [boundB_affine_ratio hdet (nEdge q 4) (inv_ne_zero (pow_ne_zero 3 (ne_of_gt hr5)))]
    have hr : tCirc q / (rEdge q 5 ^ 3)⁻¹ = rEdge q 5 ^ 3 / rCirc q ^ 3 := by
      unfold tCirc; field_simp [ne_of_gt hrc, ne_of_gt hr5]
    rw [hr]; unfold B13hatp_val; nlinarith only [hB13_base, hrat5]
  have hB13_t : boundB q (nEdge q 5) (tCirc q) ≤ B24hat_val q := by
    rw [boundB_affine_ratio hdet (nEdge q 5) (inv_ne_zero (pow_ne_zero 3 (ne_of_gt hr4)))]
    have hr : tCirc q / (rEdge q 4 ^ 3)⁻¹ = rEdge q 4 ^ 3 / rCirc q ^ 3 := by
      unfold tCirc; field_simp [ne_of_gt hrc, ne_of_gt hr4]
    rw [hr]; unfold B24hat_val; nlinarith only [hB24_base, hrat4]
  have hsin0_gt : sqrt 3 / 2 < sin (angV q 0) := by
    rw [← Real.sin_pi_div_three]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [angV_pos hq 0, Real.pi_pos], hα0_le⟩ (angV_gt_pi_div_three hm hcc hq 0)
  have hcsc0_lt : cscSq (angV q 0) < 4 / 3 := by
    unfold cscSq
    have hsq : 3 / 4 < sin (angV q 0) ^ 2 := by
      have h34 : (sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith only [hsin0_gt, h34, Real.sqrt_nonneg 3, sin_angV_pos hq 0]
    have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 3 / 4) hsq
    norm_num at hinv; exact hinv
  have hV13_pos : 0 < V13_val q := by linarith [hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.2.2.1]
  have hB13_lt : B13_val q < (4 / 3) * V0Fun (psi q) := by
    unfold B13_val; nlinarith only [hV13_pos, hcsc0_lt, hv.1]
  have hV0_lt1 : V0Fun (psi q) < 1 := by
    have h1 : V0Fun (psi q) ≤ V0Fun 1 := V0Fun_anti (by norm_num) hf.1
    rw [V0Fun_one] at h1
    have hsq2 : 1 < sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    linarith
  have hB13hatp_le : B13hatp_val q ≤ B13p_val q := by
    unfold B13hatp_val
    have hB0 := B0_ge_four_thirds hq
    nlinarith only [hB0, hB13p_le, hB13_lt, hV0_lt1, hrat5]
  exact ⟨hα0_le, hα3_ge, hcsc02, hcsc13, hB02_t, hB13_t, hB13hatp_le, hB13p_le, hB13_lt, by linarith⟩
lemma gainE_ge {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q) (hf : FrameCond q) :
    (2 / 3) * (1 + cos (gamma q)) * (a13 q + a24 q) ^ 2 ≤ gainE q := by
  have ha := (convexInOrder_iff_areas q).mp hq
  have hrc := rCirc_pos hcc.1
  have hr4 := rEdge_pos_of_inj hcc.1 4
  have hr5 := rEdge_pos_of_inj hcc.1 5
  have hsd := convex_cc_side_lt_diag hm hcc hq
  have hW_ge : (3 * trM2 q ^ 2 - 4 * detM2 q) / (3 * rCirc q ^ 2) ≤ WWeight q (tCirc q) := by
    rw [WWeight_eq]
    have hsum_ge : rCirc q * (3 * trM2 q ^ 2 - 4 * detM2 q) ≤
        ∑ e : Fin 6, area q (eFst e) * area q (eSnd e) * rEdge q e ^ 5 := by
      rw [← sum_area_REdge_sq q, mul_sum]
      have hdiff : ∑ e : Fin 6, area q (eFst e) * area q (eSnd e) * rEdge q e ^ 5 -
          ∑ e : Fin 6, rCirc q * (area q (eFst e) * area q (eSnd e) * REdge q e ^ 2) =
          ∑ e : Fin 6, area q (eFst e) * area q (eSnd e) * REdge q e ^ 2 * (rEdge q e - rCirc q) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun e _ => by unfold REdge; ring
      have hnonneg : 0 ≤ ∑ e : Fin 6,
          area q (eFst e) * area q (eSnd e) * REdge q e ^ 2 * (rEdge q e - rCirc q) := by
        refine Finset.sum_nonneg fun e _ => ?_
        rcases fin6_eq_cases e with rfl | rfl | rfl | rfl | rfl | rfl
        · have hA : area q 0 * area q 1 < 0 := mul_neg_of_pos_of_neg ha.1 ha.2.1
          have hlt : rEdge q 0 < rCirc q := lt_min (hsd 0 4 (by decide) (by decide)) (hsd 0 5 (by decide) (by decide))
          change 0 ≤ area q 0 * area q 1 * REdge q 0 ^ 2 * (rEdge q 0 - rCirc q)
          rw [show area q 0 * area q 1 * REdge q 0 ^ 2 * (rEdge q 0 - rCirc q) =
            (area q 0 * area q 1 * (rEdge q 0 - rCirc q)) * REdge q 0 ^ 2 by ring]
          exact mul_nonneg (by nlinarith only [hA, hlt]) (sq_nonneg _)
        · have hA : area q 1 * area q 2 < 0 := mul_neg_of_neg_of_pos ha.2.1 ha.2.2.1
          have hlt : rEdge q 1 < rCirc q := lt_min (hsd 1 4 (by decide) (by decide)) (hsd 1 5 (by decide) (by decide))
          change 0 ≤ area q 1 * area q 2 * REdge q 1 ^ 2 * (rEdge q 1 - rCirc q)
          rw [show area q 1 * area q 2 * REdge q 1 ^ 2 * (rEdge q 1 - rCirc q) =
            (area q 1 * area q 2 * (rEdge q 1 - rCirc q)) * REdge q 1 ^ 2 by ring]
          exact mul_nonneg (by nlinarith only [hA, hlt]) (sq_nonneg _)
        · have hA : area q 2 * area q 3 < 0 := mul_neg_of_pos_of_neg ha.2.2.1 ha.2.2.2
          have hlt : rEdge q 2 < rCirc q := lt_min (hsd 2 4 (by decide) (by decide)) (hsd 2 5 (by decide) (by decide))
          change 0 ≤ area q 2 * area q 3 * REdge q 2 ^ 2 * (rEdge q 2 - rCirc q)
          rw [show area q 2 * area q 3 * REdge q 2 ^ 2 * (rEdge q 2 - rCirc q) =
            (area q 2 * area q 3 * (rEdge q 2 - rCirc q)) * REdge q 2 ^ 2 by ring]
          exact mul_nonneg (by nlinarith only [hA, hlt]) (sq_nonneg _)
        · have hA : area q 0 * area q 3 < 0 := mul_neg_of_pos_of_neg ha.1 ha.2.2.2
          have hlt : rEdge q 3 < rCirc q := lt_min (hsd 3 4 (by decide) (by decide)) (hsd 3 5 (by decide) (by decide))
          change 0 ≤ area q 0 * area q 3 * REdge q 3 ^ 2 * (rEdge q 3 - rCirc q)
          rw [show area q 0 * area q 3 * REdge q 3 ^ 2 * (rEdge q 3 - rCirc q) =
            (area q 0 * area q 3 * (rEdge q 3 - rCirc q)) * REdge q 3 ^ 2 by ring]
          exact mul_nonneg (by nlinarith only [hA, hlt]) (sq_nonneg _)
        · have hA : 0 < area q 0 * area q 2 := mul_pos ha.1 ha.2.2.1
          have hge : rCirc q ≤ rEdge q 4 := min_le_left _ _
          change 0 ≤ area q 0 * area q 2 * REdge q 4 ^ 2 * (rEdge q 4 - rCirc q)
          rw [show area q 0 * area q 2 * REdge q 4 ^ 2 * (rEdge q 4 - rCirc q) =
            (area q 0 * area q 2 * (rEdge q 4 - rCirc q)) * REdge q 4 ^ 2 by ring]
          exact mul_nonneg (by nlinarith only [hA, hge]) (sq_nonneg _)
        · have hA : 0 < area q 1 * area q 3 := mul_pos_of_neg_of_neg ha.2.1 ha.2.2.2
          have hge : rCirc q ≤ rEdge q 5 := min_le_right _ _
          change 0 ≤ area q 1 * area q 3 * REdge q 5 ^ 2 * (rEdge q 5 - rCirc q)
          rw [show area q 1 * area q 3 * REdge q 5 ^ 2 * (rEdge q 5 - rCirc q) =
            (area q 1 * area q 3 * (rEdge q 5 - rCirc q)) * REdge q 5 ^ 2 by ring]
          exact mul_nonneg (by nlinarith only [hA, hge]) (sq_nonneg _)
      linarith
    have ht : tCirc q / 3 = (3 * rCirc q ^ 3)⁻¹ := by unfold tCirc; field_simp [ne_of_gt hrc]
    rw [ht, div_eq_mul_inv]
    have h1 := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr (show 0 ≤ 3 * rCirc q ^ 3 by positivity))
    refine le_trans ?_ h1
    have hrc0 : rCirc q ≠ 0 := ne_of_gt hrc
    field_simp [hrc0]; linarith
  let p : Fin 4 → ℂ := fun k => q k + (-diagCross q)
  have hO0 := rO_pos hq 0; have hO1 := rO_pos hq 1
  have hO2 := rO_pos hq 2; have hO3 := rO_pos hq 3
  have hs02 := rO_sum_02 hq; have hs13 := rO_sum_13 hq
  have hsg := sin_gamma_pos hq
  have har := area_eq_diag_rO_sin_gamma hq
  set u0 : ℂ := (rO q 0)⁻¹ • p 0
  set u1 : ℂ := (rO q 1)⁻¹ • p 1
  have hu0_norm : ‖u0‖ = 1 := by
    dsimp only [u0, p]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hO0.le)]
    change (rO q 0)⁻¹ * ‖q 0 + -diagCross q‖ = 1
    rw [show q 0 + -diagCross q = q 0 - diagCross q by ring]
    exact inv_mul_cancel₀ (ne_of_gt hO0)
  have hu1_norm : ‖u1‖ = 1 := by
    dsimp only [u1, p]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hO1.le)]
    change (rO q 1)⁻¹ * ‖q 1 + -diagCross q‖ = 1
    rw [show q 1 + -diagCross q = q 1 - diagCross q by ring]
    exact inv_mul_cancel₀ (ne_of_gt hO1)
  have hu_dot : dotC u0 u1 = cos (gamma q) := by
    dsimp only [u0, u1, p]
    rw [dotC_smul_left, dotC_smul_right]
    have hc := cos_angBetween (cross_O0_O1_pos hq)
    change cos (gamma q) = dotC (q 0 - diagCross q) (q 1 - diagCross q) / (rO q 0 * rO q 1) at hc
    rw [hc, show q 0 + -diagCross q = q 0 - diagCross q by ring,
      show q 1 + -diagCross q = q 1 - diagCross q by ring]
    field_simp [ne_of_gt hO0, ne_of_gt hO1]
  have hp_vecs : p 0 = rO q 0 • u0 ∧ p 2 = (-rO q 2) • u0 ∧
      p 1 = rO q 1 • u1 ∧ p 3 = (-rO q 3) • u1 := by
    have hv := diagCross_vecs hq; have hf := rO_formulas hq
    have hS : area q 0 + area q 2 ≠ 0 := ne_of_gt (by linarith [ha.1, ha.2.2.1])
    have h2 : area q 2 ≠ 0 := ne_of_gt ha.2.2.1
    have h3nz : area q 3 ≠ 0 := ne_of_lt ha.2.2.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [u0]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hO0), one_smul]
    · dsimp only [u0, p]
      rw [smul_smul, show q 2 + -diagCross q = q 2 - diagCross q by ring,
        show q 0 + -diagCross q = q 0 - diagCross q by ring, hv.1, hv.2.1, hf.1, hf.2.1,
        smul_smul]
      congr 1; field_simp [hS, ne_of_gt hr4, h2]
    · dsimp only [u1]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hO1), one_smul]
    · dsimp only [u1, p]
      rw [smul_smul, show q 3 + -diagCross q = q 3 - diagCross q by ring,
        show q 1 + -diagCross q = q 1 - diagCross q by ring, hv.2.2.1, hv.2.2.2, hf.2.2.1, hf.2.2.2,
        smul_smul]
      congr 1; field_simp [hS, ne_of_gt hr5, h3nz]
  set ζ : ℝ := (1 / 2) * rEdge q 4 * rEdge q 5 * sin (gamma q)
  have hζ : 0 < ζ := by positivity
  have htr : trM2 q = ζ * (rO q 0 * rO q 2 - rO q 1 * rO q 3) := by
    rw [← trM2_translate q (-diagCross q), trM2_eq_sum_norm_sq]
    change ∑ i : Fin 4, area p i * ‖p i‖ ^ 2 = _
    rw [Fin.sum_univ_four]
    have hAp : ∀ i, area p i = area q i := fun i => area_translate q (-diagCross q) i
    rw [hAp 0, hAp 1, hAp 2, hAp 3, hp_vecs.1, hp_vecs.2.1, hp_vecs.2.2.1, hp_vecs.2.2.2]
    simp only [norm_smul, hu0_norm, hu1_norm, mul_one, Real.norm_eq_abs, sq_abs, neg_sq]
    have hA1 : area q 1 = -((1 / 2) * rEdge q 4 * rO q 3 * sin (gamma q)) := by linarith [har.2.1]
    have hA3 : area q 3 = -((1 / 2) * rEdge q 4 * rO q 1 * sin (gamma q)) := by linarith [har.2.2.2]
    rw [har.1, hA1, har.2.2.1, hA3]
    dsimp only [ζ]; linear_combination
      (1 / 2) * rEdge q 5 * sin (gamma q) * rO q 0 * rO q 2 * hs02 -
      (1 / 2) * rEdge q 4 * sin (gamma q) * rO q 1 * rO q 3 * hs13
  have hdet_eq : detM2 q = -(ζ ^ 2 * rO q 0 * rO q 1 * rO q 2 * rO q 3 * sin (gamma q) ^ 2) := by
    rw [detM2_eq]
    have hA1 : area q 1 = -((1 / 2) * rEdge q 4 * rO q 3 * sin (gamma q)) := by linarith [har.2.1]
    have hA3 : area q 3 = -((1 / 2) * rEdge q 4 * rO q 1 * sin (gamma q)) := by linarith [har.2.2.2]
    rw [har.1, hA1, har.2.2.1, hA3]; dsimp only [ζ]; ring
  have hM2_act : ∀ z : ℂ, mulM2 q z =
      (ζ * rO q 0 * rO q 2 * dotC u0 z) • u0 - (ζ * rO q 1 * rO q 3 * dotC u1 z) • u1 := by
    intro z
    rw [← mulM2_translate q (-diagCross q) z, mulM2_eq_sum]
    change ∑ i : Fin 4, (area p i * dotC (p i) z) • p i = _
    rw [Fin.sum_univ_four]
    have hAp : ∀ i, area p i = area q i := fun i => area_translate q (-diagCross q) i
    rw [hAp 0, hAp 1, hAp 2, hAp 3, hp_vecs.1, hp_vecs.2.1, hp_vecs.2.2.1, hp_vecs.2.2.2]
    simp only [dotC_smul_left, smul_smul]
    have hA1 : area q 1 = -((1 / 2) * rEdge q 4 * rO q 3 * sin (gamma q)) := by linarith [har.2.1]
    have hA3 : area q 3 = -((1 / 2) * rEdge q 4 * rO q 1 * sin (gamma q)) := by linarith [har.2.2.2]
    rw [har.1, hA1, har.2.2.1, hA3]
    have hc0 : (1 / 2) * rEdge q 5 * rO q 2 * sin (gamma q) * (rO q 0 * dotC u0 z) * rO q 0 +
        (1 / 2) * rEdge q 5 * rO q 0 * sin (gamma q) * (-rO q 2 * dotC u0 z) * -rO q 2 =
        ζ * rO q 0 * rO q 2 * dotC u0 z := by
      dsimp only [ζ]; linear_combination
        (1 / 2) * rEdge q 5 * sin (gamma q) * rO q 0 * rO q 2 * dotC u0 z * hs02
    have hc1 : -((1 / 2) * rEdge q 4 * rO q 3 * sin (gamma q)) * (rO q 1 * dotC u1 z) * rO q 1 +
        -((1 / 2) * rEdge q 4 * rO q 1 * sin (gamma q)) * (-rO q 3 * dotC u1 z) * -rO q 3 =
        -(ζ * rO q 1 * rO q 3 * dotC u1 z) := by
      dsimp only [ζ]; linear_combination
        -(1 / 2) * rEdge q 4 * sin (gamma q) * rO q 1 * rO q 3 * dotC u1 z * hs13
    calc ((1 / 2) * rEdge q 5 * rO q 2 * sin (gamma q) * (rO q 0 * dotC u0 z) * rO q 0) • u0 +
          (-((1 / 2) * rEdge q 4 * rO q 3 * sin (gamma q)) * (rO q 1 * dotC u1 z) * rO q 1) • u1 +
          ((1 / 2) * rEdge q 5 * rO q 0 * sin (gamma q) * (-rO q 2 * dotC u0 z) * -rO q 2) • u0 +
          (-((1 / 2) * rEdge q 4 * rO q 1 * sin (gamma q)) * (-rO q 3 * dotC u1 z) * -rO q 3) • u1
        = ((1 / 2) * rEdge q 5 * rO q 2 * sin (gamma q) * (rO q 0 * dotC u0 z) * rO q 0 +
            (1 / 2) * rEdge q 5 * rO q 0 * sin (gamma q) * (-rO q 2 * dotC u0 z) * -rO q 2) • u0 +
          (-((1 / 2) * rEdge q 4 * rO q 3 * sin (gamma q)) * (rO q 1 * dotC u1 z) * rO q 1 +
            -((1 / 2) * rEdge q 4 * rO q 1 * sin (gamma q)) * (-rO q 3 * dotC u1 z) * -rO q 3) • u1 := by
          rw [add_smul, add_smul]; abel
      _ = (ζ * rO q 0 * rO q 2 * dotC u0 z) • u0 - (ζ * rO q 1 * rO q 3 * dotC u1 z) • u1 := by
          rw [hc0, hc1, neg_smul, sub_eq_add_neg]
  set X1 := (rO q 0 - rO q 2) / (rO q 0 * rO q 2)
  set X2 := (rO q 1 - rO q 3) / (rO q 1 * rO q 3)
  let v_sol : ℂ := (ζ * sin (gamma q) ^ 2)⁻¹ •
    ((-X1) • (u0 - cos (gamma q) • u1) + (-X2) • (u1 - cos (gamma q) • u0))
  have hsc : sin (gamma q) ^ 2 + cos (gamma q) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hdot_u0 : dotC u0 v_sol = -(X1 / ζ) := by
    dsimp only [v_sol]
    simp only [dotC_smul_right, dotC_add_right, dotC_sub_right, dotC_self, hu0_norm, hu_dot]
    have hgen : ∀ a b : ℝ, (ζ * sin (gamma q) ^ 2)⁻¹ *
        (-a * (1 ^ 2 - cos (gamma q) * cos (gamma q)) +
          -b * (cos (gamma q) - cos (gamma q) * 1 ^ 2)) = -(a / ζ) := fun a b => by
      field_simp [ne_of_gt hζ, ne_of_gt hsg]; linear_combination a * hsc
    exact hgen X1 X2
  have hdot_u1 : dotC u1 v_sol = -(X2 / ζ) := by
    dsimp only [v_sol]
    simp only [dotC_smul_right, dotC_add_right, dotC_sub_right, dotC_self, hu1_norm, dotC_comm u1 u0, hu_dot]
    have hgen : ∀ a b : ℝ, (ζ * sin (gamma q) ^ 2)⁻¹ *
        (-a * (cos (gamma q) - cos (gamma q) * 1 ^ 2) +
          -b * (1 ^ 2 - cos (gamma q) * cos (gamma q))) = -(b / ζ) := fun a b => by
      field_simp [ne_of_gt hζ, ne_of_gt hsg]; linear_combination b * hsc
    exact hgen X1 X2
  have hM2_v : mulM2 q v_sol = nEdge q 5 - nEdge q 4 := by
    rw [hM2_act v_sol, hdot_u0, hdot_u1]
    have hn : nEdge q 5 - nEdge q 4 = (rO q 1 - rO q 3) • u1 - (rO q 0 - rO q 2) • u0 := by
      have : nEdge q 5 - nEdge q 4 = (p 1 + p 3) - (p 0 + p 2) := by
        unfold nEdge; dsimp only [p]; change (q 1 + q 3) - (q 0 + q 2) = _; ring
      rw [this, hp_vecs.1, hp_vecs.2.1, hp_vecs.2.2.1, hp_vecs.2.2.2, neg_smul, neg_smul]
      simp only [sub_smul]; abel
    rw [hn]
    have hc0 : ζ * rO q 0 * rO q 2 * -(X1 / ζ) = -(rO q 0 - rO q 2) := by
      dsimp only [X1]; field_simp [ne_of_gt hζ, ne_of_gt hO0, ne_of_gt hO2]
    have hc1 : ζ * rO q 1 * rO q 3 * -(X2 / ζ) = -(rO q 1 - rO q 3) := by
      dsimp only [X2]; field_simp [ne_of_gt hζ, ne_of_gt hO1, ne_of_gt hO3]
    rw [hc0, hc1, neg_smul, neg_smul]; abel
  have hinv_norm_sq : ‖invM2 q (nEdge q 5 - nEdge q 4)‖ ^ 2 =
      (X1 ^ 2 - 2 * X1 * X2 * cos (gamma q) + X2 ^ 2) / (ζ ^ 2 * sin (gamma q) ^ 2) := by
    rw [← hM2_v, invM2_mulM2 (detM2_ne_zero_of_convex hq)]
    dsimp only [v_sol]
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), ← dotC_self]
    have hdot_w2 : dotC ((-X1) • (u0 - cos (gamma q) • u1) + (-X2) • (u1 - cos (gamma q) • u0))
        ((-X1) • (u0 - cos (gamma q) • u1) + (-X2) • (u1 - cos (gamma q) • u0)) =
        (1 - cos (gamma q) ^ 2) * (X1 ^ 2 - 2 * X1 * X2 * cos (gamma q) + X2 ^ 2) := by
      simp only [dotC_add_left, dotC_add_right, dotC_smul_left, dotC_smul_right,
        dotC_sub_left, dotC_sub_right]
      simp only [dotC_self, hu0_norm, hu1_norm, dotC_comm u1 u0, hu_dot]
      ring
    rw [hdot_w2, show 1 - cos (gamma q) ^ 2 = sin (gamma q) ^ 2 by linarith]
    field_simp [ne_of_gt hζ, ne_of_gt hsg]
  set z1 := 2 * rEdge q 5 * sin (gamma q) * a13 q
  set z2 := 2 * rEdge q 4 * sin (gamma q) * a24 q
  have hcot := cotR_sums_and_diffs hq
  have hz1 : z1 = (rO q 0 * rO q 2 + rO q 1 * rO q 3) * X1 -
      2 * (rO q 1 * rO q 3) * X2 * cos (gamma q) := by
    dsimp only [z1, X1, X2]; rw [hcot.2.2.1]; unfold psi
    field_simp [ne_of_gt hO0, ne_of_gt hO1, ne_of_gt hO2, ne_of_gt hO3]
  have hz2 : z2 = (rO q 0 * rO q 2 + rO q 1 * rO q 3) * X2 -
      2 * (rO q 0 * rO q 2) * X1 * cos (gamma q) := by
    dsimp only [z2, X1, X2]; rw [hcot.2.2.2]; unfold psi
    field_simp [ne_of_gt hO0, ne_of_gt hO1, ne_of_gt hO2, ne_of_gt hO3]; ring
  have hz_id : z1 ^ 2 + 2 * z1 * z2 * cos (gamma q) + z2 ^ 2 =
      ((rO q 0 * rO q 2 - rO q 1 * rO q 3) ^ 2 +
        4 * rO q 0 * rO q 1 * rO q 2 * rO q 3 * sin (gamma q) ^ 2) *
      (X1 ^ 2 - 2 * X1 * X2 * cos (gamma q) + X2 ^ 2) := by
    rw [hz1, hz2]
    linear_combination
      -4 * rO q 0 * rO q 1 * rO q 2 * rO q 3 *
        (X1 ^ 2 - 2 * X1 * X2 * cos (gamma q) + X2 ^ 2) * hsc
  have htrdet : 3 * trM2 q ^ 2 - 4 * detM2 q =
      ζ ^ 2 * (3 * (rO q 0 * rO q 2 - rO q 1 * rO q 3) ^ 2 +
        4 * rO q 0 * rO q 1 * rO q 2 * rO q 3 * sin (gamma q) ^ 2) := by
    rw [htr, hdet_eq]; ring
  have hE1 : (4 / 3) * ((rEdge q 5 * a13 q) ^ 2 +
      2 * (rEdge q 5 * a13 q) * (rEdge q 4 * a24 q) * cos (gamma q) +
      (rEdge q 4 * a24 q) ^ 2) / rCirc q ^ 2 ≤ gainE q := by
    unfold gainE
    have hmul := mul_le_mul_of_nonneg_right hW_ge (sq_nonneg ‖invM2 q (nEdge q 5 - nEdge q 4)‖)
    refine le_trans ?_ hmul
    rw [hinv_norm_sq, htrdet]
    set P := (rO q 0 * rO q 2 - rO q 1 * rO q 3) ^ 2
    set Q := 4 * rO q 0 * rO q 1 * rO q 2 * rO q 3 * sin (gamma q) ^ 2
    have hP : 0 ≤ P := sq_nonneg _
    have hQ : 0 < Q := by positivity
    have hX : 0 ≤ X1 ^ 2 - 2 * X1 * X2 * cos (gamma q) + X2 ^ 2 := by
      have hcos : cos (gamma q) ^ 2 ≤ 1 := by nlinarith only [hsc, sq_nonneg (sin (gamma q))]
      have h1 : X1 ^ 2 - 2 * X1 * X2 * cos (gamma q) + X2 ^ 2 =
          (X1 - X2 * cos (gamma q)) ^ 2 + X2 ^ 2 * (1 - cos (gamma q) ^ 2) := by ring
      rw [h1]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (by linarith only [hcos]))
    have hnum_ge : (P + Q) * (X1 ^ 2 - 2 * X1 * X2 * cos (gamma q) + X2 ^ 2) ≤
        (3 * P + Q) * (X1 ^ 2 - 2 * X1 * X2 * cos (gamma q) + X2 ^ 2) := by
      nlinarith only [hP, hX]
    have hzs : z1 ^ 2 + 2 * z1 * z2 * cos (gamma q) + z2 ^ 2 =
        4 * sin (gamma q) ^ 2 * ((rEdge q 5 * a13 q) ^ 2 +
          2 * (rEdge q 5 * a13 q) * (rEdge q 4 * a24 q) * cos (gamma q) +
          (rEdge q 4 * a24 q) ^ 2) := by dsimp only [z1, z2]; ring
    have hrew : ζ ^ 2 * (3 * P + Q) / (3 * rCirc q ^ 2) *
        ((X1 ^ 2 - 2 * X1 * X2 * cos (gamma q) + X2 ^ 2) / (ζ ^ 2 * sin (gamma q) ^ 2)) =
        ((3 * P + Q) * (X1 ^ 2 - 2 * X1 * X2 * cos (gamma q) + X2 ^ 2)) /
          (3 * rCirc q ^ 2 * sin (gamma q) ^ 2) := by
      field_simp [ne_of_gt hζ, ne_of_gt hrc, ne_of_gt hsg]
    rw [hrew]
    have hlhs : (4 / 3) * ((rEdge q 5 * a13 q) ^ 2 +
          2 * (rEdge q 5 * a13 q) * (rEdge q 4 * a24 q) * cos (gamma q) +
          (rEdge q 4 * a24 q) ^ 2) / rCirc q ^ 2 =
        ((P + Q) * (X1 ^ 2 - 2 * X1 * X2 * cos (gamma q) + X2 ^ 2)) /
          (3 * rCirc q ^ 2 * sin (gamma q) ^ 2) := by
      rw [← hz_id, hzs]; field_simp [ne_of_gt hrc, ne_of_gt hsg]
    rw [hlhs]
    exact div_le_div_of_nonneg_right hnum_ge (by positivity)
  refine le_trans ?_ hE1
  set ξ1 := rEdge q 5 * a13 q
  set ξ2 := rEdge q 4 * a24 q
  have h1 : (1 / 2) * (1 + cos (gamma q)) * (ξ1 + ξ2) ^ 2 ≤
      ξ1 ^ 2 + 2 * ξ1 * ξ2 * cos (gamma q) + ξ2 ^ 2 := by
    have hid : ξ1 ^ 2 + 2 * ξ1 * ξ2 * cos (gamma q) + ξ2 ^ 2 -
        (1 / 2) * (1 + cos (gamma q)) * (ξ1 + ξ2) ^ 2 =
        (1 / 2) * (1 - cos (gamma q)) * (ξ1 - ξ2) ^ 2 := by ring
    have hcos_le : cos (gamma q) ≤ 1 := Real.cos_le_one _
    have hnn : 0 ≤ (1 / 2) * (1 - cos (gamma q)) * (ξ1 - ξ2) ^ 2 :=
      mul_nonneg (by linarith only [hcos_le]) (sq_nonneg _)
    linarith only [hid, hnn]
  have hξ_ge : rCirc q * (a13 q + a24 q) ≤ ξ1 + ξ2 := by
    dsimp only [ξ1, ξ2]
    have h4 : rCirc q ≤ rEdge q 4 := min_le_left _ _
    have h5 : rCirc q ≤ rEdge q 5 := min_le_right _ _
    nlinarith only [h4, h5, hf.2.1, hf.2.2]
  have hcos_ge : 0 ≤ 1 + cos (gamma q) := by linarith [Real.neg_one_le_cos (gamma q)]
  have hsq_ge : (rCirc q * (a13 q + a24 q)) ^ 2 ≤ (ξ1 + ξ2) ^ 2 := by
    have hnn : 0 ≤ rCirc q * (a13 q + a24 q) := mul_nonneg hrc.le (by linarith only [hf.2.1, hf.2.2])
    nlinarith only [hξ_ge, hnn]
  have hcomb : (1 / 2) * (1 + cos (gamma q)) * (rCirc q * (a13 q + a24 q)) ^ 2 ≤
      ξ1 ^ 2 + 2 * ξ1 * ξ2 * cos (gamma q) + ξ2 ^ 2 := by
    nlinarith only [h1, hcos_ge, hsq_ge]
  rw [le_div_iff₀ (sq_pos_of_pos hrc)]
  have hmul_eq : (2 / 3) * (1 + cos (gamma q)) * (a13 q + a24 q) ^ 2 * rCirc q ^ 2 =
      (4 / 3) * ((1 / 2) * (1 + cos (gamma q)) * (rCirc q * (a13 q + a24 q)) ^ 2) := by ring
  linarith only [hcomb, hmul_eq]
lemma sqrt_gainE_gt {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q) (hf : FrameCond q)
    (hsum_lt : angV q 0 + angV q 1 < pi) :
    (1 / sqrt 3) * sin (angV q 0 + angV q 1) ^ 2 *
      ((sin (angV q 0) * sin (angV q 1))⁻¹ +
       (sin (angV q 2) * sin (angV q 3))⁻¹) < sqrt (gainE q) := by
  have ha0 := angV_gt_pi_div_three hm hcc hq 0
  have ha1 := angV_gt_pi_div_three hm hcc hq 1
  have hgam := one_add_cos_gamma_gt hm hcc hq (by linarith) hsum_lt.le
  have hqsum := quad_angle_sum hq
  have hsin0 := sin_angV_pos hq 0; have hsin1 := sin_angV_pos hq 1
  have hsin2 := sin_angV_pos hq 2; have hsin3 := sin_angV_pos hq 3
  have hsin01 : 0 < sin (angV q 0 + angV q 1) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hsum_lt
  have ha_id : a13 q + a24 q =
      (1 / 2) * sin (angV q 0 + angV q 1) *
        ((sin (angV q 0) * sin (angV q 1))⁻¹ +
         (sin (angV q 2) * sin (angV q 3))⁻¹) := by
    have hcot_add : ∀ {x y : ℝ}, sin x ≠ 0 → sin y ≠ 0 →
        cotR x + cotR y = sin (x + y) / (sin x * sin y) := fun hx hy => by
      unfold cotR; rw [Real.sin_add]; field_simp [hx, hy]; ring
    have hsin23 : sin (angV q 2 + angV q 3) = -sin (angV q 0 + angV q 1) := by
      have : angV q 2 + angV q 3 = 2 * pi - (angV q 0 + angV q 1) := by linarith
      rw [this, Real.sin_two_pi_sub]
    unfold a13 a24
    have h1 := hcot_add (ne_of_gt hsin0) (ne_of_gt hsin1)
    have h2 := hcot_add (ne_of_gt hsin2) (ne_of_gt hsin3)
    rw [hsin23] at h2
    have h3 : (1 / 2) * (cotR (angV q 0) - cotR (angV q 2)) +
        (1 / 2) * (cotR (angV q 1) - cotR (angV q 3)) =
        (1 / 2) * ((cotR (angV q 0) + cotR (angV q 1)) - (cotR (angV q 2) + cotR (angV q 3))) := by ring
    rw [h3, h1, h2]
    field_simp [ne_of_gt hsin0, ne_of_gt hsin1, ne_of_gt hsin2, ne_of_gt hsin3]; ring
  have ha_pos : 0 < a13 q + a24 q := by rw [ha_id]; positivity
  have hE_gt : (4 / 3) * sin (angV q 0 + angV q 1) ^ 2 * (a13 q + a24 q) ^ 2 < gainE q := by
    have hE := gainE_ge hm hcc hq hf
    have hpos : 0 < (a13 q + a24 q) ^ 2 := sq_pos_of_pos ha_pos
    nlinarith
  have hL_nonneg : 0 ≤ (1 / sqrt 3) * sin (angV q 0 + angV q 1) ^ 2 *
      ((sin (angV q 0) * sin (angV q 1))⁻¹ +
       (sin (angV q 2) * sin (angV q 3))⁻¹) := by positivity
  rw [Real.lt_sqrt hL_nonneg]
  have hsq : ((1 / sqrt 3) * sin (angV q 0 + angV q 1) ^ 2 *
      ((sin (angV q 0) * sin (angV q 1))⁻¹ +
       (sin (angV q 2) * sin (angV q 3))⁻¹)) ^ 2 =
      (4 / 3) * sin (angV q 0 + angV q 1) ^ 2 * (a13 q + a24 q) ^ 2 := by
    rw [ha_id, mul_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; ring
  rwa [hsq]
lemma hN_test {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q) (hf : FrameCond q)
    (hcase : B13hatp_val q < 1 ∨ B24hat_val q < 1 ∨
      (1 ≤ B13hatp_val q ∧ 1 ≤ B24hat_val q ∧
        sqrt (B13hatp_val q - 1) + sqrt (B24hat_val q - 1) < sqrt (gainE q))) :
    ∃ y : ℂ, boundB q y (lam' m q) < 1 := by
  have he := ends_bounds hm hcc hq hf
  have ht0 := tCirc_pos hcc.1
  have htle := (tCirc_lt_lam' hm hcc hq).le
  have hseg : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      boundB q ((1 - θ) • nEdge q 4 + θ • nEdge q 5) (tCirc q) ≤
        (1 - θ) * B13hatp_val q + θ * B24hat_val q - θ * (1 - θ) * gainE q := by
    intro θ hθ0 hθ1
    rw [boundB_segment]
    unfold gainE
    nlinarith [he.2.2.2.2.1, he.2.2.2.2.2.1]
  have hfinish : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      (1 - θ) * B13hatp_val q + θ * B24hat_val q - θ * (1 - θ) * gainE q < 1 →
      ∃ y : ℂ, boundB q y (lam' m q) < 1 := by
    intro θ hθ0 hθ1 hlt
    let y := (1 - θ) • nEdge q 4 + θ • nEdge q 5
    have hBy : boundB q y (tCirc q) < 1 := lt_of_le_of_lt (hseg θ hθ0 hθ1) hlt
    exact ⟨y, lt_of_le_of_lt (boundB_decrease hq y ht0 htle (by linarith)) hBy⟩
  rcases hcase with h1 | h2 | ⟨h1, h2, h3⟩
  · exact hfinish 0 le_rfl zero_le_one (by linarith)
  · exact hfinish 1 zero_le_one le_rfl (by linarith)
  · set p1 := sqrt (B13hatp_val q - 1)
    set p2 := sqrt (B24hat_val q - 1)
    have hp1 : 0 ≤ p1 := Real.sqrt_nonneg _
    have hp2 : 0 ≤ p2 := Real.sqrt_nonneg _
    have hE_pos : 0 < gainE q := by
      have : 0 ≤ p1 + p2 := add_nonneg hp1 hp2
      have hsq : 0 < sqrt (gainE q) := lt_of_le_of_lt this h3
      exact Real.sqrt_pos.mp hsq
    have hdiff : (p1 + p2) ^ 2 < gainE q := by
      rw [← Real.sq_sqrt hE_pos.le]; nlinarith
    set δ : ℝ := (gainE q - (p1 + p2) ^ 2) / (4 * (p1 + p2 + 1))
    have hδ : 0 < δ := div_pos (by linarith) (by linarith)
    set θ : ℝ := (p1 + δ) / (p1 + p2 + 2 * δ)
    have hden : 0 < p1 + p2 + 2 * δ := by linarith
    have hθ0 : 0 < θ := div_pos (by linarith) hden
    have h1θ : 0 < 1 - θ := by
      have : 1 - θ = (p2 + δ) / (p1 + p2 + 2 * δ) := by dsimp only [θ]; field_simp [ne_of_gt hden]; ring
      rw [this]; exact div_pos (by linarith) hden
    refine hfinish θ hθ0.le (by linarith) ?_
    have hB1 : B13hatp_val q - 1 = p1 ^ 2 := (Real.sq_sqrt (by linarith)).symm
    have hB2 : B24hat_val q - 1 = p2 ^ 2 := (Real.sq_sqrt (by linarith)).symm
    have hident : (1 - θ) * B13hatp_val q + θ * B24hat_val q - θ * (1 - θ) * gainE q - 1 =
        θ * (1 - θ) * (p1 ^ 2 / θ + p2 ^ 2 / (1 - θ) - gainE q) := by
      have hB1' : B13hatp_val q = 1 + p1 ^ 2 := by linarith
      have hB2' : B24hat_val q = 1 + p2 ^ 2 := by linarith
      rw [hB1', hB2']
      field_simp [ne_of_gt hθ0, ne_of_gt h1θ]; ring
    have hbound1 : p1 ^ 2 / θ ≤ p1 * (p1 + p2 + 2 * δ) := by
      dsimp only [θ]; rw [div_div_eq_mul_div, div_le_iff₀ (by linarith : 0 < p1 + δ)]
      have hdiff1 : p1 * (p1 + p2 + 2 * δ) * (p1 + δ) - p1 ^ 2 * (p1 + p2 + 2 * δ) =
          p1 * δ * (p1 + p2 + 2 * δ) := by ring
      have hnn1 : 0 ≤ p1 * δ * (p1 + p2 + 2 * δ) := by positivity
      linarith
    have hbound2 : p2 ^ 2 / (1 - θ) ≤ p2 * (p1 + p2 + 2 * δ) := by
      have : 1 - θ = (p2 + δ) / (p1 + p2 + 2 * δ) := by dsimp only [θ]; field_simp [ne_of_gt hden]; ring
      rw [this, div_div_eq_mul_div, div_le_iff₀ (by linarith : 0 < p2 + δ)]
      have hdiff2 : p2 * (p1 + p2 + 2 * δ) * (p2 + δ) - p2 ^ 2 * (p1 + p2 + 2 * δ) =
          p2 * δ * (p1 + p2 + 2 * δ) := by ring
      have hnn2 : 0 ≤ p2 * δ * (p1 + p2 + 2 * δ) := by positivity
      linarith
    have hneg : (p1 + p2) * (p1 + p2 + 2 * δ) < gainE q := by
      have : 2 * δ * (p1 + p2) < gainE q - (p1 + p2) ^ 2 := by
        dsimp only [δ]
        have hpos1 : 0 < 4 * (p1 + p2 + 1) := by linarith
        rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ hpos1]
        nlinarith only [hp1, hp2, hdiff]
      linarith
    have hprod_neg : θ * (1 - θ) * (p1 ^ 2 / θ + p2 ^ 2 / (1 - θ) - gainE q) < 0 := by
      have h1' : p1 ^ 2 / θ + p2 ^ 2 / (1 - θ) - gainE q < 0 := by linarith
      have h2' : 0 < θ * (1 - θ) := mul_pos hθ0 h1θ
      nlinarith
    linarith
lemma hN_large {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q) (hf : FrameCond q)
    (hge : psiStar ≤ psi q) : B13hatp_val q < 1 := by
  have he := ends_bounds hm hcc hq hf
  have h1 : V0Fun (psi q) ≤ V0Fun psiStar := by
    have hpsiStar_ge : -1 ≤ psiStar := by
      unfold psiStar; have : (0 : ℝ) ≤ (7 / 16 : ℝ) ^ (2 / 3 : ℝ) := by positivity
      linarith
    exact V0Fun_anti hpsiStar_ge hge
  rw [V0Fun_psiStar] at h1
  linarith [he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2.1]
def HardCond (q : Fin 4 → ℂ) : Prop :=
  1 ≤ psi q ∧ psi q < psiStar ∧ 0 ≤ a13 q ∧ 0 ≤ a24 q ∧
  1 ≤ B13hatp_val q ∧ 1 ≤ B24hat_val q
lemma HardCond.frame {q : Fin 4 → ℂ} (h : HardCond q) : FrameCond q :=
  ⟨h.1, h.2.2.1, h.2.2.2.1⟩
noncomputable def V13p (q : Fin 4 → ℂ) : ℝ :=
  V0Fun (psi q) + V1_val q * (sin (angV q 2) ^ 2 / sin (angV q 0) ^ 2 - 1)
noncomputable def V24p (q : Fin 4 → ℂ) : ℝ :=
  VStarFun (psi q) + (rEdge q 4 ^ 3 / rCirc q ^ 3 - 1) *
    max 0 (VStarFun (psi q) - (4 / 3) * sin (angV q 3) ^ 2)
noncomputable def Vbar (q : Fin 4 → ℂ) : ℝ := (1 / 2) * (V13p q + V24p q)
noncomputable def kVal (q : Fin 4 → ℂ) : ℝ := -cos (angV q 0 + angV q 1)
noncomputable def chiVal (q : Fin 4 → ℂ) : ℝ := cos ((pi - angV q 2) - (pi - angV q 3))
noncomputable def zStar : ℝ := sqrt (1 - V0Fun 1)
lemma num_sqrt2 : (1.4142135 : ℝ) < sqrt 2 ∧ sqrt 2 < (1.4142136 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num
lemma num_V0_one : (0.8619288 : ℝ) < V0Fun 1 ∧ V0Fun 1 < (0.8619289 : ℝ) := by
  rw [V0Fun_one]; have h := num_sqrt2; constructor <;> linarith
lemma num_psiStar : (1.3052 : ℝ) < psiStar ∧ psiStar < (1.30524 : ℝ) := by
  unfold psiStar
  set c := (7 / 16 : ℝ) ^ (2 / 3 : ℝ)
  have hc0 : 0 ≤ c := by dsimp only [c]; positivity
  have hc3 : c ^ 3 = 49 / 256 := by
    dsimp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 7 / 16)]
    norm_num
  have hlo : (0.5763 : ℝ) < c :=
    lt_of_cube_lt (by norm_num) hc0 (by rw [hc3]; norm_num)
  have hhi : c < (0.57631 : ℝ) :=
    lt_of_cube_lt hc0 (by norm_num) (by rw [hc3]; norm_num)
  constructor <;> linarith
lemma num_sqrt3 : (1.7320508 : ℝ) ≤ sqrt 3 := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
lemma gDeriv_anti {x₁ x₂ : ℝ} (_hx₁ : 0 ≤ x₁) (hle : x₁ ≤ x₂) : gDeriv x₂ ≤ gDeriv x₁ := by
  unfold gDeriv
  set s₁ := sqrt x₁
  set s₂ := sqrt x₂
  have hs₁ : 0 ≤ s₁ := Real.sqrt_nonneg x₁
  have hs₂ : 0 ≤ s₂ := Real.sqrt_nonneg x₂
  have hs : s₁ ≤ s₂ := Real.sqrt_le_sqrt hle
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hid : (2 + s₁) * (2 * (1 + s₂) ^ 2) - (2 + s₂) * (2 * (1 + s₁) ^ 2) =
      2 * (s₂ - s₁) * (3 + 2 * s₁ + 2 * s₂ + s₁ * s₂) := by ring
  have hpos : 0 ≤ 2 * (s₂ - s₁) * (3 + 2 * s₁ + 2 * s₂ + s₁ * s₂) := by
    have : 0 ≤ s₂ - s₁ := by linarith
    positivity
  linarith
lemma num_gDeriv_psiStar : gDeriv ((1 + 1 / psiStar) / 4) < (0.4811 : ℝ) := by
  have hp := num_psiStar
  have hrad : (0.6644 : ℝ) < sqrt ((1 + 1 / psiStar) / 4) := by
    rw [Real.lt_sqrt (by norm_num)]
    have h1 : 1 / (1.30524 : ℝ) < 1 / psiStar := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    linarith
  have hle : gDeriv ((1 + 1 / psiStar) / 4) ≤ gDeriv (0.6644 ^ 2) := by
    refine gDeriv_anti (by norm_num) ?_
    have hps0 : 0 < psiStar := by linarith [hp.1]
    have : (0.6644 : ℝ) ^ 2 < sqrt ((1 + 1 / psiStar) / 4) ^ 2 := by nlinarith
    rw [Real.sq_sqrt (by positivity)] at this; exact this.le
  refine lt_of_le_of_lt hle ?_
  unfold gDeriv
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.6644)]
  norm_num
lemma num_zStar : (0.37157 : ℝ) < zStar ∧ zStar < (0.37158 : ℝ) := by
  unfold zStar
  have hv := num_V0_one
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; linarith
  · rw [Real.sqrt_lt' (by norm_num)]; linarith
lemma VStarFun_mono {ψ₁ ψ₂ : ℝ} (h1 : 1 ≤ ψ₁) (hle : ψ₁ ≤ ψ₂) :
    VStarFun ψ₁ ≤ VStarFun ψ₂ := by
  unfold VStarFun
  set r₁ := 1 / ψ₁
  set r₂ := 1 / ψ₂
  have hψ₂_pos : 0 < ψ₂ := by linarith
  have hr₂_pos : 0 < r₂ := by dsimp only [r₂]; positivity
  have hr_le : r₂ ≤ r₁ := by
    dsimp only [r₁, r₂]; rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have hr₁_le1 : r₁ ≤ 1 := by dsimp only [r₁]; rw [div_le_one (by linarith)]; exact h1
  have hV0 : V0Fun r₁ ≤ V0Fun r₂ := V0Fun_anti (by linarith) hr_le
  have hgd : gDeriv ((1 + r₁) / 4) ≤ gDeriv ((1 + r₂) / 4) := gDeriv_anti (by linarith) (by linarith)
  have hgd_pos : 0 ≤ gDeriv ((1 + r₁) / 4) := by unfold gDeriv; positivity
  have hpoly : (1 - r₁) * (5 - r₁) ≤ (1 - r₂) * (5 - r₂) := by nlinarith
  have hpoly_nn : 0 ≤ (1 - r₁) * (5 - r₁) := by nlinarith
  nlinarith
lemma num_VStar_psiStar : VStarFun psiStar ≤ (0.98201 : ℝ) := by
  unfold VStarFun V0Fun hFun
  have hp := num_psiStar
  have hgd := num_gDeriv_psiStar
  have hrad : (0.6644 : ℝ) < sqrt ((1 + 1 / psiStar) / 4) := by
    rw [Real.lt_sqrt (by norm_num)]
    have : 1 / (1.30524 : ℝ) < 1 / psiStar := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    linarith
  have hcub : (0.6644 : ℝ) ^ 3 ≤ ((1 + 1 / psiStar) / 4) * sqrt ((1 + 1 / psiStar) / 4) := by
    have hps0 : 0 < psiStar := by linarith [hp.1]
    have hsq : (0.6644 : ℝ) ^ 2 ≤ (1 + 1 / psiStar) / 4 := by
      have : (0.6644 : ℝ) ^ 2 < sqrt ((1 + 1 / psiStar) / 4) ^ 2 := by nlinarith
      rw [Real.sq_sqrt (by positivity)] at this; exact this.le
    nlinarith
  have hr_ge : 1 / (1.30524 : ℝ) < 1 / psiStar := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hr_le : 1 / psiStar ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hpoly : (1 - 1 / psiStar) * (5 - 1 / psiStar) ≤
      (1 - 1 / (1.30524 : ℝ)) * (5 - 1 / (1.30524 : ℝ)) := by nlinarith
  have hpoly_nn : 0 ≤ (1 - 1 / psiStar) * (5 - 1 / psiStar) := by nlinarith
  have hgd_nn : 0 ≤ gDeriv ((1 + 1 / psiStar) / 4) := by unfold gDeriv; positivity
  nlinarith
lemma hN_eff {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q) (hh : HardCond q) :
    B13hatp_val q ≤ V13p q * cscSq (angV q 2) ∧
    B24hat_val q ≤ V24p q * cscSq (angV q 3) ∧
    sin (angV q 0) ^ 2 ≤ V0Fun (psi q) ∧
    sin (angV q 2) ^ 2 ≤ V13p q ∧
    sin (angV q 3) ^ 2 ≤ V24p q := by
  have he := ends_bounds hm hcc hq hh.frame
  have hv := V13_V24_psi_bounds hm hcc hq hh.1
  have hsin0 := sin_angV_pos hq 0
  have hsin2 := sin_angV_pos hq 2
  have hsin3 := sin_angV_pos hq 3
  have hcsc2 : 0 < cscSq (angV q 2) := inv_pos.mpr (sq_pos_of_pos hsin2)
  have hcsc3 : 0 < cscSq (angV q 3) := inv_pos.mpr (sq_pos_of_pos hsin3)
  have hB13 : B13hatp_val q ≤ V13p q * cscSq (angV q 2) := by
    have h1 : B13hatp_val q ≤ B13p_val q := he.2.2.2.2.2.2.1
    have h2 : B13p_val q ≤ V0Fun (psi q) * cscSq (angV q 2) +
        V1_val q * (cscSq (angV q 0) - cscSq (angV q 2)) := by
      unfold B13p_val; nlinarith [hv.1]
    have h3 : V0Fun (psi q) * cscSq (angV q 2) +
        V1_val q * (cscSq (angV q 0) - cscSq (angV q 2)) = V13p q * cscSq (angV q 2) := by
      unfold V13p cscSq
      field_simp [ne_of_gt hsin0, ne_of_gt hsin2]
    linarith
  have hB24 : B24hat_val q ≤ V24p q * cscSq (angV q 3) := by
    have hrc := rCirc_pos hcc.1
    have hrat : 0 ≤ rEdge q 4 ^ 3 / rCirc q ^ 3 - 1 := by
      rw [sub_nonneg, one_le_div (pow_pos hrc 3)]
      exact pow_le_pow_left₀ hrc.le (min_le_left _ _) 3
    have hB0 := B0_ge_four_thirds hq
    have hB24_le : B24_val q ≤ VStarFun (psi q) * cscSq (angV q 3) := by
      unfold B24_val; nlinarith [hv.2]
    have h1 : B24hat_val q ≤ VStarFun (psi q) * cscSq (angV q 3) +
        (rEdge q 4 ^ 3 / rCirc q ^ 3 - 1) * (VStarFun (psi q) * cscSq (angV q 3) - 4 / 3) := by
      unfold B24hat_val; nlinarith
    have h2 : VStarFun (psi q) * cscSq (angV q 3) - 4 / 3 =
        (VStarFun (psi q) - (4 / 3) * sin (angV q 3) ^ 2) * cscSq (angV q 3) := by
      unfold cscSq; field_simp [ne_of_gt hsin3]
    rw [h2] at h1
    have h3 : VStarFun (psi q) - (4 / 3) * sin (angV q 3) ^ 2 ≤
        max 0 (VStarFun (psi q) - (4 / 3) * sin (angV q 3) ^ 2) := le_max_right _ _
    unfold V24p
    have h4 : (rEdge q 4 ^ 3 / rCirc q ^ 3 - 1) *
          ((VStarFun (psi q) - (4 / 3) * sin (angV q 3) ^ 2) * cscSq (angV q 3)) ≤
        (rEdge q 4 ^ 3 / rCirc q ^ 3 - 1) *
          (max 0 (VStarFun (psi q) - (4 / 3) * sin (angV q 3) ^ 2) * cscSq (angV q 3)) := by
      have : 0 ≤ (rEdge q 4 ^ 3 / rCirc q ^ 3 - 1) * cscSq (angV q 3) := mul_nonneg hrat hcsc3.le
      nlinarith
    linarith
  have hsin0_le : sin (angV q 0) ^ 2 ≤ V0Fun (psi q) := by
    have h1 : 1 ≤ V0Fun (psi q) * cscSq (angV q 0) := by
      have hB : B13_val q ≤ V0Fun (psi q) * cscSq (angV q 0) := by
        unfold B13_val
        have hcsc0 : 0 < cscSq (angV q 0) := inv_pos.mpr (sq_pos_of_pos hsin0)
        nlinarith [hv.1]
      linarith [hh.2.2.2.2.1, he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.1]
    unfold cscSq at h1
    have hsp : 0 < sin (angV q 0) ^ 2 := sq_pos_of_pos hsin0
    have := mul_le_mul_of_nonneg_right h1 hsp.le
    rw [one_mul, mul_assoc, inv_mul_cancel₀ (ne_of_gt hsp), mul_one] at this
    exact this
  have hsin2_le : sin (angV q 2) ^ 2 ≤ V13p q := by
    have h1 : 1 ≤ V13p q * cscSq (angV q 2) := le_trans hh.2.2.2.2.1 hB13
    unfold cscSq at h1
    have hsp : 0 < sin (angV q 2) ^ 2 := sq_pos_of_pos hsin2
    have := mul_le_mul_of_nonneg_right h1 hsp.le
    rw [one_mul, mul_assoc, inv_mul_cancel₀ (ne_of_gt hsp), mul_one] at this
    exact this
  have hsin3_le : sin (angV q 3) ^ 2 ≤ V24p q := by
    have h1 : 1 ≤ V24p q * cscSq (angV q 3) := le_trans hh.2.2.2.2.2 hB24
    unfold cscSq at h1
    have hsp : 0 < sin (angV q 3) ^ 2 := sq_pos_of_pos hsin3
    have := mul_le_mul_of_nonneg_right h1 hsp.le
    rw [one_mul, mul_assoc, inv_mul_cancel₀ (ne_of_gt hsp), mul_one] at this
    exact this
  exact ⟨hB13, hB24, hsin0_le, hsin2_le, hsin3_le⟩
private lemma HFun_anti {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hle : z₁ ≤ z₂) (hz₂ : z₂ ≤ 1 / 2) :
    (1 + 2 * z₂ + 4 * z₂ ^ 2) / (12 * z₂ ^ 2 * sqrt (1 - z₂ ^ 2)) ≤
      (1 + 2 * z₁ + 4 * z₁ ^ 2) / (12 * z₁ ^ 2 * sqrt (1 - z₁ ^ 2)) := by
  by_cases heq : z₁ = z₂
  · rw [heq]
  have hlt : z₁ < z₂ := lt_of_le_of_ne hle heq
  let H : ℝ → ℝ := fun z => (1 + 2 * z + 4 * z ^ 2) / (12 * z ^ 2 * sqrt (1 - z ^ 2))
  have hderiv : ∀ z ∈ Set.Icc z₁ z₂,
      HasDerivAt H ((z ^ 2 * (1 + 2 * z + 4 * z ^ 2) - 2 * (1 + z) ^ 2 * (1 - z)) /
        (12 * z ^ 3 * (1 - z ^ 2) * sqrt (1 - z ^ 2))) z := by
    intro z hz
    have hz0 : 0 < z := lt_of_lt_of_le hz₁ hz.1
    have h1z : 0 < 1 - z ^ 2 := by nlinarith [hz.2]
    have hsq0 : 0 < sqrt (1 - z ^ 2) := Real.sqrt_pos.mpr h1z
    have hd_num : HasDerivAt (fun t => 1 + 2 * t + 4 * t ^ 2) (2 + 8 * z) z := by
      have h1 := ((hasDerivAt_id z).const_mul 2).const_add 1
      have h2 := ((hasDerivAt_pow 2 z).const_mul 4)
      exact (h1.add h2).congr_deriv (by ring)
    have hd_sq : HasDerivAt (fun t => sqrt (1 - t ^ 2))
        ((-2 * z) / (2 * sqrt (1 - z ^ 2))) z := by
      have hinner : HasDerivAt (fun t => 1 - t ^ 2) (-2 * z) z := by
        have := (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_pow 2 z)
        exact this.congr_deriv (by ring)
      exact (hinner.sqrt (ne_of_gt h1z)).congr_deriv (by field_simp [ne_of_gt hsq0])
    have hd_den : HasDerivAt (fun t => 12 * t ^ 2 * sqrt (1 - t ^ 2))
        (24 * z * sqrt (1 - z ^ 2) + 12 * z ^ 2 * ((-2 * z) / (2 * sqrt (1 - z ^ 2)))) z := by
      have h1 : HasDerivAt (fun t => 12 * t ^ 2) (24 * z) z :=
        ((hasDerivAt_pow 2 z).const_mul 12).congr_deriv (by ring)
      exact h1.mul hd_sq
    have hden_ne : 12 * z ^ 2 * sqrt (1 - z ^ 2) ≠ 0 := ne_of_gt (by positivity)
    have hq := hd_num.div hd_den hden_ne
    refine hq.congr_deriv ?_
    have hsq2 : sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt h1z.le
    field_simp [ne_of_gt hz0, ne_of_gt h1z, ne_of_gt hsq0]
    rw [hsq2]; ring
  have hmvt := exists_hasDerivAt_eq_slope H _ hlt
    (fun z hz => (hderiv z hz).continuousAt.continuousWithinAt)
    (fun z hz => hderiv z ⟨hz.1.le, hz.2.le⟩)
  rcases hmvt with ⟨c, hc, hce⟩
  have hc0 : 0 < c := lt_trans hz₁ hc.1
  have hc_le : c ≤ 1 / 2 := hc.2.le.trans hz₂
  have h1c : 0 < 1 - c ^ 2 := by nlinarith
  have hden : 0 < 12 * c ^ 3 * (1 - c ^ 2) * sqrt (1 - c ^ 2) := by positivity
  have hnum : c ^ 2 * (1 + 2 * c + 4 * c ^ 2) - 2 * (1 + c) ^ 2 * (1 - c) < 0 := by
    have h1 : 1 ≤ (1 + c) ^ 2 := by nlinarith
    have h2 : 1 / 2 ≤ 1 - c := by linarith
    have h3 : c ^ 2 ≤ 1 / 4 := by nlinarith
    have h4 : 1 + 2 * c + 4 * c ^ 2 ≤ 3 := by nlinarith
    nlinarith
  have hneg : (H z₂ - H z₁) / (z₂ - z₁) < 0 := by
    rw [← hce]; exact div_neg_of_neg_of_pos hnum hden
  rw [div_lt_iff₀ (sub_pos.mpr hlt), zero_mul, sub_lt_zero] at hneg
  exact hneg.le
lemma num_V0_add_VStar {ψ : ℝ} (hψ1 : 1 ≤ ψ) (hψ2 : ψ < psiStar) :
    V0Fun ψ + VStarFun ψ ≤ 2 * V0Fun 1 + 0.0166 := by
  have hconv : ∀ x : ℝ, 0 ≤ x →
      1 / (2 * sqrt 2) + (3 / (2 * sqrt 2)) * (x - 1 / 2) ≤ x * sqrt x := by
    intro x hx
    set s := sqrt x
    have hs : 0 ≤ s := Real.sqrt_nonneg x
    have hx' : x = s ^ 2 := (Real.sq_sqrt hx).symm
    have hsq2 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
    have h2 : sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : sqrt 2 ^ 3 = 2 * sqrt 2 := by rw [pow_succ, h2]
    rw [hx', ← sub_nonneg]
    have hfac : 4 * sqrt 2 *
        (s ^ 2 * s - (1 / (2 * sqrt 2) + (3 / (2 * sqrt 2)) * (s ^ 2 - 1 / 2))) =
        (sqrt 2 * s - 1) ^ 2 * (2 * sqrt 2 * s + 1) := by
      field_simp [ne_of_gt hsq2]
      ring_nf
      rw [h2, h3]; ring
    have hpos : 0 ≤ (sqrt 2 * s - 1) ^ 2 * (2 * sqrt 2 * s + 1) := by positivity
    nlinarith only [hfac, hpos, hsq2]
  have hV0_sum : V0Fun ψ + V0Fun (1 / ψ) ≤
      2 * V0Fun 1 - (ψ - 1) ^ 2 / (2 * sqrt 2 * ψ) := by
    have h1 := hconv ((1 + ψ) / 4) (by linarith only [hψ1])
    have h2 := hconv ((1 + 1 / ψ) / 4)
      (div_nonneg (add_nonneg zero_le_one (div_nonneg zero_le_one (by linarith only [hψ1]))) (by norm_num))
    rw [V0Fun_one]
    unfold V0Fun hFun
    have hsq2 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
    have h2eq : sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hcomb : (1 + ψ) / 4 - 1 / 2 + ((1 + 1 / ψ) / 4 - 1 / 2) =
        (ψ - 1) ^ 2 / (4 * ψ) := by field_simp [show ψ ≠ 0 by linarith only [hψ1]]; ring
    have hsum_ineq : 2 / (2 * sqrt 2) + (3 / (2 * sqrt 2)) * ((ψ - 1) ^ 2 / (4 * ψ)) ≤
        ((1 + ψ) / 4) * sqrt ((1 + ψ) / 4) +
        ((1 + 1 / ψ) / 4) * sqrt ((1 + 1 / ψ) / 4) := by
      have hdist : 1 / (2 * sqrt 2) + 3 / (2 * sqrt 2) * ((1 + ψ) / 4 - 1 / 2) +
          (1 / (2 * sqrt 2) + 3 / (2 * sqrt 2) * ((1 + 1 / ψ) / 4 - 1 / 2)) =
          2 / (2 * sqrt 2) + (3 / (2 * sqrt 2)) *
            ((1 + ψ) / 4 - 1 / 2 + ((1 + 1 / ψ) / 4 - 1 / 2)) := by ring
      rw [hcomb] at hdist; linarith only [h1, h2, hdist]
    have hid : 2 * ((4 - sqrt 2) / 3) - (ψ - 1) ^ 2 / (2 * sqrt 2 * ψ) =
        (4 / 3) * (2 - (2 / (2 * sqrt 2) + (3 / (2 * sqrt 2)) * ((ψ - 1) ^ 2 / (4 * ψ)))) := by
      field_simp [ne_of_gt hsq2, show ψ ≠ 0 by linarith only [hψ1]]
      ring_nf; rw [h2eq]; ring
    linarith only [hsum_ineq, hid]
  have hgd_le : gDeriv ((1 + 1 / ψ) / 4) < 0.4811 := by
    have h1 : gDeriv ((1 + 1 / ψ) / 4) ≤ gDeriv ((1 + 1 / psiStar) / 4) := by
      have hps0 : 0 < psiStar := by linarith only [num_psiStar.1]
      refine gDeriv_anti (by positivity) ?_
      have hinv : 1 / psiStar ≤ 1 / ψ := by
        rw [div_le_div_iff₀ hps0 (by linarith only [hψ1])]; linarith only [hψ2]
      linarith only [hinv]
    exact lt_of_le_of_lt h1 num_gDeriv_psiStar
  set p := ψ - 1
  have hp0 : 0 ≤ p := by dsimp only [p]; linarith only [hψ1]
  have h1p : 0 < 1 + p := by dsimp only [p]; linarith only [hψ1]
  have hterm : (1 - 1 / ψ) * (5 - 1 / ψ) ≤ p * (4 + p) / (1 + p) := by
    have hpsi_eq : ψ = 1 + p := by dsimp only [p]; ring
    rw [hpsi_eq, le_div_iff₀ h1p]
    have hdiff : p * (4 + p) - (1 - 1 / (1 + p)) * (5 - 1 / (1 + p)) * (1 + p) =
        p ^ 3 / (1 + p) := by field_simp [ne_of_gt h1p]; ring
    have hnn : 0 ≤ p ^ 3 / (1 + p) := by positivity
    linarith only [hdiff, hnn]
  have hgd_nn : 0 ≤ gDeriv ((1 + 1 / ψ) / 4) := by unfold gDeriv; positivity
  have hpoly_nn : 0 ≤ (1 - 1 / ψ) * (5 - 1 / ψ) := by
    have h1ψ : 1 / ψ ≤ 1 := by rw [div_le_one (by linarith only [hψ1])]; exact hψ1
    nlinarith only [h1ψ]
  have hstep1 : V0Fun ψ + VStarFun ψ - 2 * V0Fun 1 ≤
      (p / (1 + p)) * (0.4811 / 3 - (1 / (2 * sqrt 2) - 0.4811 / 12) * p) := by
    unfold VStarFun
    have h1 : (1 / 12) * gDeriv ((1 + 1 / ψ) / 4) * (1 - 1 / ψ) * (5 - 1 / ψ) ≤
        (1 / 12) * 0.4811 * (p * (4 + p) / (1 + p)) := by
      calc (1 / 12) * gDeriv ((1 + 1 / ψ) / 4) * (1 - 1 / ψ) * (5 - 1 / ψ)
          = (1 / 12) * gDeriv ((1 + 1 / ψ) / 4) * ((1 - 1 / ψ) * (5 - 1 / ψ)) := by ring
        _ ≤ (1 / 12) * 0.4811 * (p * (4 + p) / (1 + p)) := by nlinarith only [hgd_le, hgd_nn, hterm, hpoly_nn]
    have h2 : p ^ 2 / (2 * sqrt 2 * (1 + p)) = (ψ - 1) ^ 2 / (2 * sqrt 2 * ψ) := by
      dsimp only [p]; ring_nf
    have h3 : (p / (1 + p)) * (0.4811 / 3 - (1 / (2 * sqrt 2) - 0.4811 / 12) * p) =
        (1 / 12) * 0.4811 * (p * (4 + p) / (1 + p)) - p ^ 2 / (2 * sqrt 2 * (1 + p)) := by
      have hsq2 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
      field_simp [ne_of_gt h1p, hsq2]; ring
    linarith only [hV0_sum, h1, h2, h3]
  have hc_ge : (0.31346 : ℝ) ≤ 1 / (2 * sqrt 2) - 0.4811 / 12 := by
    have hsq2 := num_sqrt2.2
    have h1 : 1 / (2 * (1.4142136 : ℝ)) ≤ 1 / (2 * sqrt 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [hsq2]
    linarith only [h1]
  have hquad : 0 ≤ (0.31346 : ℝ) * p ^ 2 + (0.0166 - 0.4811 / 3) * p + 0.0166 := by
    nlinarith only [sq_nonneg (p - (0.4811 / 3 - 0.0166) / (2 * 0.31346))]
  have hstep2 : (p / (1 + p)) * (0.4811 / 3 - (1 / (2 * sqrt 2) - 0.4811 / 12) * p) ≤ 0.0166 := by
    have hle1 : (p / (1 + p)) * (0.4811 / 3 - (1 / (2 * sqrt 2) - 0.4811 / 12) * p) ≤
        (p / (1 + p)) * (0.4811 / 3 - 0.31346 * p) := by
      have hnn : 0 ≤ p / (1 + p) := div_nonneg hp0 h1p.le
      have hinner : 0.4811 / 3 - (1 / (2 * sqrt 2) - 0.4811 / 12) * p ≤ 0.4811 / 3 - 0.31346 * p := by
        nlinarith only [hc_ge, hp0]
      exact mul_le_mul_of_nonneg_left hinner hnn
    refine hle1.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ h1p]; linarith only [hquad]
  linarith only [hstep1, hstep2]
lemma num_hconst :
    2 * psiStar * sqrt (2 / (1 + 8 * zStar ^ 3)) *
      ((1 + 2 * zStar + 4 * zStar ^ 2) / (12 * zStar ^ 2 * sqrt (1 - zStar ^ 2))) ≤ 4.64 := by
  have hzs := num_zStar
  have hzs0 : 0 < zStar := by linarith only [hzs.1]
  have hps := num_psiStar.2
  have hsq1 : sqrt (2 / (1 + 8 * zStar ^ 3)) ≤ 1.190812 := by
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by positivity)]
    have hzc : (0.37157 : ℝ) ^ 3 ≤ zStar ^ 3 := pow_le_pow_left₀ (by norm_num) hzs.1.le 3
    linarith only [hzc]
  have hsq2 : (0.9284 : ℝ) ≤ sqrt (1 - zStar ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by nlinarith only [hzs.1, hzs.2])]; nlinarith only [hzs.1, hzs.2]
  have hH_ub : (1 + 2 * zStar + 4 * zStar ^ 2) / (12 * zStar ^ 2 * sqrt (1 - zStar ^ 2)) ≤
      (1 + 2 * 0.37158 + 4 * 0.37158 ^ 2) / (12 * 0.37157 ^ 2 * 0.9284) := by
    have hnum_le : 1 + 2 * zStar + 4 * zStar ^ 2 ≤ 1 + 2 * 0.37158 + 4 * 0.37158 ^ 2 := by
      nlinarith only [hzs.1, hzs.2]
    have hden_ge : 12 * 0.37157 ^ 2 * 0.9284 ≤ 12 * zStar ^ 2 * sqrt (1 - zStar ^ 2) := by
      have hz2 : (0.37157 : ℝ) ^ 2 ≤ zStar ^ 2 := by nlinarith only [hzs.1, hzs.2]
      nlinarith only [hz2, hsq2]
    exact div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
  have hprod_le : 2 * psiStar * sqrt (2 / (1 + 8 * zStar ^ 3)) *
      ((1 + 2 * zStar + 4 * zStar ^ 2) / (12 * zStar ^ 2 * sqrt (1 - zStar ^ 2))) ≤
      2 * 1.30524 * 1.190812 *
        ((1 + 2 * 0.37158 + 4 * 0.37158 ^ 2) / (12 * 0.37157 ^ 2 * 0.9284)) := by
    have hA : 2 * psiStar * sqrt (2 / (1 + 8 * zStar ^ 3)) ≤ 2 * 1.30524 * 1.190812 := by
      have hsq1_nn : 0 ≤ sqrt (2 / (1 + 8 * zStar ^ 3)) := Real.sqrt_nonneg _
      nlinarith only [num_psiStar.1, hps, hsq1, hsq1_nn]
    have hB : 0 ≤ (1 + 2 * zStar + 4 * zStar ^ 2) / (12 * zStar ^ 2 * sqrt (1 - zStar ^ 2)) := by
      have : 0 < sqrt (1 - zStar ^ 2) := by linarith only [hsq2]
      positivity
    nlinarith only [hA, hB, hH_ub]
  refine hprod_le.trans ?_; norm_num
lemma hN_two {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q) (hh : HardCond q) :
    let z := cos (angV q 0)
    zStar ≤ z ∧ z < 1 / 2 ∧
    REdge q 5 * (1 + 8 * z ^ 3) < 2 * REdge q 4 ∧
    V0Fun (psi q) + VStarFun (psi q) ≤ 2 * V0Fun 1 + 0.0166 ∧
    V13p q ≤ V0Fun (psi q) + 0.035 := by
  have he := ends_bounds hm hcc hq hh.frame
  have heff := hN_eff hm hcc hq hh
  set z := cos (angV q 0)
  have hα0_gt := angV_gt_pi_div_three hm hcc hq 0
  have hα0_le := he.1
  have hz_lt : z < 1 / 2 := by
    dsimp only [z]; rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨(angV_pos hq 0).le, (angV_lt_pi hq 0).le⟩ hα0_gt
  have hz_ge0 : 0 ≤ z :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [angV_pos hq 0, Real.pi_pos], hα0_le⟩
  have hsc0 : sin (angV q 0) ^ 2 + z ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hz_ge : zStar ≤ z := by
    unfold zStar
    rw [Real.sqrt_le_left hz_ge0]
    have hV0_le : V0Fun (psi q) ≤ V0Fun 1 := V0Fun_anti (by norm_num) hh.1
    linarith [heff.2.2.1]
  have hpart_a : REdge q 5 * (1 + 8 * z ^ 3) < 2 * REdge q 4 := by
    have hsides := sides_gt_two_diag_cos_v0 hm hcc hq hα0_le
    have hsd := convex_cc_side_lt_diag hm hcc hq
    have hr0_lt : rEdge q 0 < rEdge q 4 := hsd 0 4 (by decide) (by decide)
    have hr3_lt : rEdge q 3 < rEdge q 4 := hsd 3 4 (by decide) (by decide)
    have hlaw : REdge q 5 = REdge q 0 + REdge q 3 - 2 * rEdge q 0 * rEdge q 3 * z := by
      have h := norm_sub_sq_eq (q 3 - q 0) (q 1 - q 0)
      rw [show (q 3 - q 0) - (q 1 - q 0) = q 3 - q 1 by ring, dotC_comm] at h
      have hc := cos_angBetween (cross_vertex_pos hq 0)
      change z = dotC (q 1 - q 0) (q 3 - q 0) / (rEdge q 0 * rEdge q 3) at hc
      have h0p := rEdge_pos_of_inj hcc.1 0; have h3p := rEdge_pos_of_inj hcc.1 3
      have hdot : dotC (q 1 - q 0) (q 3 - q 0) = rEdge q 0 * rEdge q 3 * z := by
        rw [hc]; field_simp [ne_of_gt h0p, ne_of_gt h3p]
      unfold REdge rEdge at hdot ⊢
      change dotC (q 1 - q 0) (q 3 - q 0) = ‖q 1 - q 0‖ * ‖q 3 - q 0‖ * z at hdot
      change ‖q 3 - q 1‖ ^ 2 = ‖q 3 - q 0‖ ^ 2 + ‖q 1 - q 0‖ ^ 2 -
        2 * dotC (q 1 - q 0) (q 3 - q 0) at h
      change ‖q 3 - q 1‖ ^ 2 = ‖q 1 - q 0‖ ^ 2 + ‖q 3 - q 0‖ ^ 2 -
        2 * ‖q 1 - q 0‖ * ‖q 3 - q 0‖ * z
      linarith only [h, hdot]
    have hR0_lt : REdge q 0 < REdge q 4 := by
      unfold REdge; nlinarith [rEdge_pos_of_inj hcc.1 0]
    have hR3_lt : REdge q 3 < REdge q 4 := by
      unfold REdge; nlinarith [rEdge_pos_of_inj hcc.1 3]
    have hprod : 4 * REdge q 5 * z ^ 2 ≤ rEdge q 0 * rEdge q 3 := by
      unfold REdge
      have h5p := rEdge_pos_of_inj hcc.1 5
      have h1 := mul_lt_mul'' hsides.1 hsides.2 (by positivity) (by positivity)
      linarith only [h1]
    nlinarith only [hlaw, hR0_lt, hR3_lt, hprod, hz_ge0]
  have hpart_b : V0Fun (psi q) + VStarFun (psi q) ≤ 2 * V0Fun 1 + 0.0166 :=
    num_V0_add_VStar hh.1 hh.2.1
  have hpart_c : V13p q ≤ V0Fun (psi q) + 0.035 := by
    set ε1 := V13p q - V0Fun (psi q)
    have hε1_def : ε1 = V1_val q * (sin (angV q 2) ^ 2 / sin (angV q 0) ^ 2 - 1) := by
      dsimp only [ε1]; unfold V13p; ring
    have hV1_lt : V1_val q < 4.64 * (1 / 2 - z) := by
      have hsides := sides_gt_two_diag_cos_v0 hm hcc hq hα0_le
      have har := area_eq_diag_rO_sin_gamma hq
      have hO0 := rO_pos hq 0; have hO1 := rO_pos hq 1
      have hO2 := rO_pos hq 2; have hO3 := rO_pos hq 3
      have hr4 := rEdge_pos_of_inj hcc.1 4; have hr5 := rEdge_pos_of_inj hcc.1 5
      have hsg := sin_gamma_pos hq; have hsin0 := sin_angV_pos hq 0
      have hV1_rew : V1_val q = (rEdge q 5 * rO q 2 / (3 * rEdge q 4 * rO q 1 * rO q 3)) *
          (rO q 1 * hFun (REdge q 0 / REdge q 5) + rO q 3 * hFun (REdge q 3 / REdge q 5)) := by
        unfold V1_val; rw [har.1, har.2.1, har.2.2.2]
        field_simp [ne_of_gt hr4, ne_of_gt hr5, ne_of_gt hO1, ne_of_gt hO3, ne_of_gt hsg]
      have hh0_lt : hFun (REdge q 0 / REdge q 5) < 1 - 8 * z ^ 3 := by
        unfold REdge; rw [hFun_ratio_sq (rEdge_pos_of_inj hcc.1 0).le hr5]
        have h1 : (2 * z) ^ 3 < (rEdge q 0 / rEdge q 5) ^ 3 :=
          pow_lt_pow_left₀ (by rw [lt_div_iff₀ hr5]; linarith only [hsides.1])
            (by linarith only [hz_ge, num_zStar.1]) (by norm_num)
        have h2 : (rEdge q 5 ^ 3)⁻¹ * rEdge q 0 ^ 3 = (rEdge q 0 / rEdge q 5) ^ 3 := by
          field_simp [ne_of_gt hr5]
        rw [h2]; linarith only [h1]
      have hh3_lt : hFun (REdge q 3 / REdge q 5) < 1 - 8 * z ^ 3 := by
        unfold REdge; rw [hFun_ratio_sq (rEdge_pos_of_inj hcc.1 3).le hr5]
        have h1 : (2 * z) ^ 3 < (rEdge q 3 / rEdge q 5) ^ 3 :=
          pow_lt_pow_left₀ (by rw [lt_div_iff₀ hr5]; linarith only [hsides.2])
            (by linarith only [hz_ge, num_zStar.1]) (by norm_num)
        have h2 : (rEdge q 5 ^ 3)⁻¹ * rEdge q 3 ^ 3 = (rEdge q 3 / rEdge q 5) ^ 3 := by
          field_simp [ne_of_gt hr5]
        rw [h2]; linarith only [h1]
      have hV1_b1 : V1_val q < (psi q * REdge q 5 / (3 * rEdge q 4 * rO q 0)) * (1 - 8 * z ^ 3) := by
        rw [hV1_rew]
        have h1 : rO q 1 * hFun (REdge q 0 / REdge q 5) + rO q 3 * hFun (REdge q 3 / REdge q 5) <
            rEdge q 5 * (1 - 8 * z ^ 3) := by
          rw [← rO_sum_13 hq]; nlinarith only [hh0_lt, hh3_lt, hO1, hO3]
        have hfac : rEdge q 5 * rO q 2 / (3 * rEdge q 4 * rO q 1 * rO q 3) * rEdge q 5 =
            psi q * REdge q 5 / (3 * rEdge q 4 * rO q 0) := by
          unfold psi REdge; field_simp [ne_of_gt hO0, ne_of_gt hO1, ne_of_gt hO3, ne_of_gt hr4]
        have hpos : 0 < rEdge q 5 * rO q 2 / (3 * rEdge q 4 * rO q 1 * rO q 3) := by positivity
        have h2 := mul_lt_mul_of_pos_left h1 hpos
        rw [← mul_assoc, hfac] at h2; exact h2
      have hrO0_gt : 4 * rEdge q 5 * z ^ 2 * sin (angV q 0) < rO q 0 := by
        have hsin0_eq := (sin_angV_eq hq).1
        have hA2_eq := har.2.2.1
        have hsin_le1 : sin (gamma q) ≤ 1 := Real.sin_le_one _
        have hprod : rEdge q 0 * rEdge q 3 * sin (angV q 0) = rEdge q 5 * rO q 0 * sin (gamma q) := by
          rw [hsin0_eq, hA2_eq]
          field_simp [ne_of_gt (rEdge_pos_of_inj hcc.1 0), ne_of_gt (rEdge_pos_of_inj hcc.1 3)]
        have hle : rEdge q 0 * rEdge q 3 * sin (angV q 0) ≤ rEdge q 5 * rO q 0 := by
          have hr5O0 : 0 < rEdge q 5 * rO q 0 := mul_pos hr5 hO0
          nlinarith only [hprod, hsin_le1, hr5O0]
        have hgt : 4 * rEdge q 5 ^ 2 * z ^ 2 * sin (angV q 0) <
            rEdge q 0 * rEdge q 3 * sin (angV q 0) := by
          have hmul_s : 4 * rEdge q 5 ^ 2 * z ^ 2 < rEdge q 0 * rEdge q 3 := by
            have hz0 : 0 < z := lt_of_lt_of_le (by linarith only [num_zStar.1]) hz_ge
            have hs1 : 2 * rEdge q 5 * z < rEdge q 0 := hsides.1
            have hs2 : 2 * rEdge q 5 * z < rEdge q 3 := hsides.2
            have hnn : 0 ≤ 2 * rEdge q 5 * z := by positivity
            have hpr := mul_lt_mul'' hs1 hs2 hnn hnn
            have heq : (2 * rEdge q 5 * z) * (2 * rEdge q 5 * z) = 4 * rEdge q 5 ^ 2 * z ^ 2 := by ring
            linarith only [hpr, heq]
          nlinarith only [hmul_s, hsin0]
        nlinarith only [hle, hgt, hr5]
      have hrat_lt : rEdge q 5 / rEdge q 4 < sqrt (2 / (1 + 8 * z ^ 3)) := by
        rw [Real.lt_sqrt (div_nonneg hr5.le hr4.le), div_pow, lt_div_iff₀ (by positivity)]
        unfold REdge at hpart_a
        rw [div_mul_eq_mul_div, div_lt_iff₀ (sq_pos_of_pos hr4)]; linarith only [hpart_a]
      have hz_pos : 0 < z := lt_of_lt_of_le (by linarith only [num_zStar.1]) hz_ge
      have hsin0_sq : sin (angV q 0) = sqrt (1 - z ^ 2) := by
        rw [← Real.sqrt_sq hsin0.le]; congr 1; linarith only [hsc0]
      have hV1_b2 : V1_val q <
          2 * psiStar * sqrt (2 / (1 + 8 * z ^ 3)) *
            ((1 + 2 * z + 4 * z ^ 2) / (12 * z ^ 2 * sqrt (1 - z ^ 2))) * (1 / 2 - z) := by
        have h1m8 : 1 - 8 * z ^ 3 = 2 * (1 / 2 - z) * (1 + 2 * z + 4 * z ^ 2) := by ring
        have hpos1 : 0 < 1 - 8 * z ^ 3 := by
          rw [h1m8]
          have h12z : 0 < 1 / 2 - z := by linarith only [hz_lt]
          positivity
        have hdiv_lt : (psi q * REdge q 5 / (3 * rEdge q 4 * rO q 0)) * (1 - 8 * z ^ 3) <
            (psi q * (rEdge q 5 / rEdge q 4) / (12 * z ^ 2 * sin (angV q 0))) * (1 - 8 * z ^ 3) := by
          refine mul_lt_mul_of_pos_right ?_ hpos1
          unfold REdge
          have hden1 : 0 < 3 * rEdge q 4 * rO q 0 := by positivity
          have hden2 : 0 < 12 * z ^ 2 * sin (angV q 0) := by positivity
          rw [div_lt_div_iff₀ hden1 hden2]
          have hsimp : psi q * (rEdge q 5 / rEdge q 4) * (3 * rEdge q 4 * rO q 0) =
              3 * psi q * rEdge q 5 * rO q 0 := by field_simp [ne_of_gt hr4]
          rw [hsimp]
          have hψ0 : 0 < psi q := by linarith only [hh.1]
          have h3p : 0 < 3 * psi q * rEdge q 5 := by positivity
          nlinarith only [hrO0_gt, h3p]
        have h2 : (psi q * (rEdge q 5 / rEdge q 4) / (12 * z ^ 2 * sin (angV q 0))) * (1 - 8 * z ^ 3) <
            (psiStar * sqrt (2 / (1 + 8 * z ^ 3)) / (12 * z ^ 2 * sin (angV q 0))) * (1 - 8 * z ^ 3) := by
          refine mul_lt_mul_of_pos_right ?_ hpos1
          refine div_lt_div_of_pos_right ?_ (by positivity)
          have hψp : 0 < psi q := by linarith only [hh.1]
          calc psi q * (rEdge q 5 / rEdge q 4)
              < psi q * sqrt (2 / (1 + 8 * z ^ 3)) := mul_lt_mul_of_pos_left hrat_lt hψp
            _ < psiStar * sqrt (2 / (1 + 8 * z ^ 3)) :=
                mul_lt_mul_of_pos_right hh.2.1 (Real.sqrt_pos.mpr (by positivity))
        have h3 : (psiStar * sqrt (2 / (1 + 8 * z ^ 3)) / (12 * z ^ 2 * sin (angV q 0))) *
            (1 - 8 * z ^ 3) =
            2 * psiStar * sqrt (2 / (1 + 8 * z ^ 3)) *
              ((1 + 2 * z + 4 * z ^ 2) / (12 * z ^ 2 * sqrt (1 - z ^ 2))) * (1 / 2 - z) := by
          rw [h1m8, hsin0_sq]; ring
        linarith only [hV1_b1, hdiv_lt, h2, h3]
      have hH_le := HFun_anti (by linarith only [num_zStar.1]) hz_ge hz_lt.le
      have hsq_le : sqrt (2 / (1 + 8 * z ^ 3)) ≤ sqrt (2 / (1 + 8 * zStar ^ 3)) := by
        have hzs0 : 0 < zStar := by linarith only [num_zStar.1]
        refine Real.sqrt_le_sqrt ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hzc : zStar ^ 3 ≤ z ^ 3 := pow_le_pow_left₀ hzs0.le hz_ge 3
        linarith only [hzc]
      have hconst := num_hconst
      have hcomb : 2 * psiStar * sqrt (2 / (1 + 8 * z ^ 3)) *
          ((1 + 2 * z + 4 * z ^ 2) / (12 * z ^ 2 * sqrt (1 - z ^ 2))) ≤ 4.64 := by
        have hps0 : 0 < psiStar := by linarith only [num_psiStar.1]
        have hA : 2 * psiStar * sqrt (2 / (1 + 8 * z ^ 3)) ≤
            2 * psiStar * sqrt (2 / (1 + 8 * zStar ^ 3)) := by nlinarith only [hps0, hsq_le]
        have hB : 0 ≤ (1 + 2 * z + 4 * z ^ 2) / (12 * z ^ 2 * sqrt (1 - z ^ 2)) := by
          have : 0 < sqrt (1 - z ^ 2) := Real.sqrt_pos.mpr (by nlinarith only [hz_pos, hz_lt])
          positivity
        have hA0 : 0 ≤ 2 * psiStar * sqrt (2 / (1 + 8 * z ^ 3)) :=
          mul_nonneg (by linarith only [hps0]) (Real.sqrt_nonneg _)
        nlinarith only [hA, hA0, hH_le, hB, hconst]
      have h12z : 0 < 1 / 2 - z := by linarith only [hz_lt]
      nlinarith only [hV1_b2, hcomb, h12z]
    have hV1_pos : 0 < V1_val q := (jensen_ends hm hcc hq).2.2.1
    have hsin0_pos : 0 < sin (angV q 0) ^ 2 := sq_pos_of_pos (sin_angV_pos hq 0)
    have hε1_ineq : ε1 * (sin (angV q 0) ^ 2 - V1_val q) ≤
        V1_val q * (V0Fun (psi q) - sin (angV q 0) ^ 2) := by
      have h1 : ε1 ≤ V1_val q * ((V0Fun (psi q) + ε1 - sin (angV q 0) ^ 2) / sin (angV q 0) ^ 2) := by
        have hε_eq : V0Fun (psi q) + ε1 = V13p q := by dsimp only [ε1]; ring
        rw [hε_eq]
        rw [hε1_def]
        have h2 : sin (angV q 2) ^ 2 / sin (angV q 0) ^ 2 - 1 =
            (sin (angV q 2) ^ 2 - sin (angV q 0) ^ 2) / sin (angV q 0) ^ 2 := by
          rw [sub_div, div_self (ne_of_gt hsin0_pos)]
        rw [h2]
        refine mul_le_mul_of_nonneg_left ?_ hV1_pos.le
        exact div_le_div_of_nonneg_right (by linarith only [heff.2.2.2.1]) hsin0_pos.le
      rw [mul_div_assoc', le_div_iff₀ hsin0_pos] at h1
      linarith
    have hden_gt : 0 < 1 - z ^ 2 - 4.64 * (1 / 2 - z) := by
      have hzs := num_zStar
      have hinc : 1 - zStar ^ 2 - 4.64 * (1 / 2 - zStar) ≤ 1 - z ^ 2 - 4.64 * (1 / 2 - z) := by
        have hid : (1 - z ^ 2 - 4.64 * (1 / 2 - z)) - (1 - zStar ^ 2 - 4.64 * (1 / 2 - zStar)) =
            (z - zStar) * (4.64 - z - zStar) := by ring
        nlinarith only [hid, hz_ge, hz_lt, hzs.2]
      have hval : (0.266 : ℝ) ≤ 1 - 0.37158 ^ 2 - 4.64 * (1 / 2 - 0.37157) := by norm_num
      nlinarith only [hinc, hval, hzs.1, hzs.2]
    have hden2 : 0 < sin (angV q 0) ^ 2 - V1_val q := by linarith [hsc0, hV1_lt, hden_gt]
    have hdiff_V : 0 ≤ V0Fun (psi q) - sin (angV q 0) ^ 2 := by linarith [heff.2.2.1]
    have hdiff_le : V0Fun (psi q) - sin (angV q 0) ^ 2 ≤ (z - 0.37157) * 0.87158 := by
      have hV0_le : V0Fun (psi q) ≤ V0Fun 1 := V0Fun_anti (by norm_num) hh.1
      have hzs2 : zStar ^ 2 = 1 - V0Fun 1 := Real.sq_sqrt (by linarith [num_V0_one.2])
      have h1 : V0Fun (psi q) - sin (angV q 0) ^ 2 ≤ z ^ 2 - zStar ^ 2 := by linarith [hsc0]
      have h2 : z ^ 2 - zStar ^ 2 = (z - zStar) * (z + zStar) := by ring
      have hzs := num_zStar
      nlinarith only [h1, h2, hzs.1, hzs.2, hz_ge, hz_lt]
    have hε1_le : ε1 ≤ 0.035 := by
      have hq7 : 0 ≤ 0.035 * (1 - z ^ 2 - 4.64 * (1 / 2 - z)) -
          4.64 * 0.87158 * (1 / 2 - z) * (z - 0.37157) := by
        set A : ℝ := 4.64 * 0.87158 - 0.035
        set B : ℝ := 0.035 * 4.64 - 4.64 * 0.87158 * 0.87157
        set C : ℝ := 0.035 * (1 - 2.32) + 4.64 * 0.87158 * 0.37157 / 2
        have hexp : 0.035 * (1 - z ^ 2 - 4.64 * (1 / 2 - z)) -
            4.64 * 0.87158 * (1 / 2 - z) * (z - 0.37157) = A * z ^ 2 + B * z + C := by
          dsimp only [A, B, C]; ring
        rw [hexp]
        have hA : 0 < A := by dsimp only [A]; norm_num
        have hdisc : B ^ 2 < 4 * A * C := by dsimp only [A, B, C]; norm_num
        nlinarith only [sq_nonneg (2 * A * z + B), hA, hdisc]
      have hV1_le : V1_val q * (V0Fun (psi q) - sin (angV q 0) ^ 2) ≤
          4.64 * (1 / 2 - z) * ((z - 0.37157) * 0.87158) := by
        have h1 : 0 ≤ (z - 0.37157) * 0.87158 := by linarith only [num_zStar.1, hz_ge]
        have h12z : 0 < 1 / 2 - z := by linarith only [hz_lt]
        nlinarith only [hV1_lt, hV1_pos, hdiff_V, hdiff_le, h1, h12z]
      have hε_nn : 0 ≤ ε1 := by
        rw [hε1_def]
        have hcsc := he.2.2.1; unfold cscSq at hcsc
        have hsin2 := sin_angV_pos hq 2
        have hle_sin : sin (angV q 0) ^ 2 ≤ sin (angV q 2) ^ 2 :=
          (inv_le_inv₀ (sq_pos_of_pos hsin2) hsin0_pos).mp hcsc
        have : 0 ≤ sin (angV q 2) ^ 2 / sin (angV q 0) ^ 2 - 1 := by
          rw [sub_nonneg, one_le_div hsin0_pos]; exact hle_sin
        exact mul_nonneg hV1_pos.le this
      have hmul1 : ε1 * (1 - z ^ 2 - 4.64 * (1 / 2 - z)) ≤
          ε1 * (sin (angV q 0) ^ 2 - V1_val q) := by nlinarith only [hsc0, hV1_lt, hε_nn]
      have hprod_eq : 4.64 * (1 / 2 - z) * ((z - 0.37157) * 0.87158) =
          4.64 * 0.87158 * (1 / 2 - z) * (z - 0.37157) := by ring
      nlinarith only [hε1_ineq, hV1_le, hq7, hmul1, hden_gt, hprod_eq]
    linarith
  exact ⟨hz_ge, hz_lt, hpart_a, hpart_b, hpart_c⟩
lemma num_sin_alpha_delta :
    sqrt (V0Fun 1 + 0.035) <
      sin (arcsin (sqrt (V0Fun 1)) + arcsin (sqrt 0.14996)) := by
  rw [Real.sin_add]
  have hs1 : sin (arcsin (sqrt (V0Fun 1))) = sqrt (V0Fun 1) :=
    Real.sin_arcsin (by linarith only [Real.sqrt_nonneg (V0Fun 1)])
      (by rw [Real.sqrt_le_left zero_le_one]; linarith only [num_V0_one.2])
  have hc1 : cos (arcsin (sqrt (V0Fun 1))) = sqrt (1 - V0Fun 1) := by
    rw [Real.cos_arcsin, Real.sq_sqrt (by linarith only [num_V0_one.1])]
  have hs2 : sin (arcsin (sqrt 0.14996)) = sqrt 0.14996 :=
    Real.sin_arcsin (by linarith only [Real.sqrt_nonneg 0.14996])
      (by rw [Real.sqrt_le_left zero_le_one]; norm_num)
  have hc2 : cos (arcsin (sqrt 0.14996)) = sqrt (1 - 0.14996) := by
    rw [Real.cos_arcsin, Real.sq_sqrt (by norm_num)]
  rw [hs1, hc1, hs2, hc2, ← Real.sqrt_mul (by linarith only [num_V0_one.1]),
    ← Real.sqrt_mul (by linarith only [num_V0_one.2])]
  have hv1 := num_V0_one
  have hb1 : (0.85596 : ℝ) ≤ sqrt (V0Fun 1 * (1 - 0.14996)) := by
    rw [Real.le_sqrt (by norm_num) (by nlinarith only [hv1.1])]; nlinarith only [hv1.1]
  have hb2 : (0.14389 : ℝ) ≤ sqrt ((1 - V0Fun 1) * 0.14996) := by
    rw [Real.le_sqrt (by norm_num) (by nlinarith only [hv1.2])]; nlinarith only [hv1.2]
  have hb3 : sqrt (V0Fun 1 + 0.035) ≤ 0.94707 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith only [hv1.2]
  linarith only [hb1, hb2, hb3]
lemma hN_angles_main {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q) (hh : HardCond q) :
    pi / 2 < angV q 2 ∧ pi / 2 < angV q 3 ∧
    2 * pi / 3 < angV q 0 + angV q 1 ∧ angV q 0 + angV q 1 < pi ∧
    pi / 3 < pi - angV q 2 ∧ 0 ≤ pi - angV q 0 - angV q 2 := by
  have he := ends_bounds hm hcc hq hh.frame
  have heff := hN_eff hm hcc hq hh
  have htwo := hN_two hm hcc hq hh
  have hcot := cotR_sums_and_diffs hq
  have ha0 := angV_gt_pi_div_three hm hcc hq 0
  have ha1 := angV_gt_pi_div_three hm hcc hq 1
  have ha2 := angV_gt_pi_div_three hm hcc hq 2
  have ha3 := angV_gt_pi_div_three hm hcc hq 3
  have hsin0 := sin_angV_pos hq 0; have hsin1 := sin_angV_pos hq 1
  have hsin2 := sin_angV_pos hq 2; have hsin3 := sin_angV_pos hq 3
  have hr4 := rEdge_pos_of_inj hcc.1 4; have hr5 := rEdge_pos_of_inj hcc.1 5
  have hsg := sin_gamma_pos hq
  have hα3_gt : pi / 2 < angV q 3 := by
    refine lt_of_le_of_ne he.2.1 fun heq => ?_
    have hcot3 : cotR (angV q 3) = 0 := by unfold cotR; rw [← heq, Real.cos_pi_div_two, zero_div]
    have hsum13 : cotR (angV q 1) + cotR (angV q 3) ≤ 0 := by
      rw [hcot.2.1, neg_div]
      have : 0 ≤ rEdge q 5 * (psi q - 1) / (rEdge q 4 * sin (gamma q)) := by
        have : 0 ≤ psi q - 1 := by linarith [hh.1]
        positivity
      linarith
    have ha24 := hh.2.2.2.1; unfold a24 at ha24
    have hcot1 : cotR (angV q 1) = 0 := by linarith
    have hpsi1 : psi q = 1 := by
      have h0 := hcot.2.1; rw [hcot1, hcot3, add_zero, neg_div] at h0
      have hden : rEdge q 4 * sin (gamma q) ≠ 0 := ne_of_gt (mul_pos hr4 hsg)
      have hnum : rEdge q 5 * (psi q - 1) = 0 := by
        have := (div_eq_zero_iff.mp (neg_eq_zero.mp h0.symm)).resolve_right hden; exact this
      exact sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left (ne_of_gt hr5))
    have hV24p : V24p q = V0Fun 1 := by
      unfold V24p VStarFun; rw [hpsi1, div_one, sub_self, mul_zero, zero_mul, add_zero,
        ← heq, Real.sin_pi_div_two, one_pow, mul_one]
      have hlt1 : V0Fun 1 - 4 / 3 ≤ 0 := by linarith [num_V0_one.2]
      rw [max_eq_left hlt1, mul_zero, add_zero]
    have hcontra := heff.2.2.2.2
    rw [hV24p, ← heq, Real.sin_pi_div_two, one_pow] at hcontra
    linarith [num_V0_one.2]
  set δ := pi - angV q 0 - angV q 2
  have hsin_sum : sin (angV q 0 + angV q 2) =
      sin (angV q 0) * sin (angV q 2) * (cotR (angV q 0) + cotR (angV q 2)) := by
    unfold cotR; rw [Real.sin_add]; field_simp [ne_of_gt hsin0, ne_of_gt hsin2]; ring
  have hsin_δ_eq : sin δ =
      sin (angV q 0) * sin (angV q 2) * (rEdge q 4 * (1 - 1 / psi q) / (rEdge q 5 * sin (gamma q))) := by
    have : δ = pi - (angV q 0 + angV q 2) := by dsimp only [δ]; ring
    rw [this, Real.sin_pi_sub, hsin_sum, hcot.1]
  have hδ_ge : 0 ≤ δ := by
    have hnn : 0 ≤ sin (angV q 0 + angV q 2) := by
      rw [hsin_sum, hcot.1]
      have : 0 ≤ 1 - 1 / psi q := by rw [sub_nonneg, div_le_one (by linarith [hh.1])]; exact hh.1
      positivity
    by_contra hlt; push Not at hlt
    have hgt : pi < angV q 0 + angV q 2 := by linarith
    have hlt2 : angV q 0 + angV q 2 < 2 * pi := by linarith [angV_lt_pi hq 0, angV_lt_pi hq 2]
    have hneg : sin (angV q 0 + angV q 2) < 0 := by
      have : sin (angV q 0 + angV q 2) = -sin (angV q 0 + angV q 2 - pi) := by
        rw [Real.sin_sub_pi]; ring
      rw [this]
      have hsp := Real.sin_pos_of_pos_of_lt_pi (x := angV q 0 + angV q 2 - pi) (by linarith) (by linarith)
      linarith
    linarith
  have hδ_lt : δ < pi / 3 := by dsimp only [δ]; linarith
  have hsin_δ_eq2 : sin δ =
      sin (angV q 1) * sin (angV q 3) * (rEdge q 5 * (psi q - 1) / (rEdge q 4 * sin (gamma q))) := by
    have hqsum := quad_angle_sum hq
    have h13 : angV q 1 + angV q 3 = pi + δ := by dsimp only [δ]; linarith
    have hsin13 : sin (angV q 1 + angV q 3) = -sin δ := by
      rw [h13, Real.sin_add, Real.sin_pi, Real.cos_pi]; ring
    have hexp : sin (angV q 1 + angV q 3) =
        sin (angV q 1) * sin (angV q 3) * (cotR (angV q 1) + cotR (angV q 3)) := by
      unfold cotR; rw [Real.sin_add]; field_simp [ne_of_gt hsin1, ne_of_gt hsin3]; ring
    rw [hcot.2.1, neg_div] at hexp; linarith
  have hsin_δ_sq : sin δ ^ 2 ≤ (psi q - 1) ^ 2 / (psi q * sin (gamma q) ^ 2) := by
    have hmul : sin δ ^ 2 =
        (sin (angV q 0) * sin (angV q 1) * sin (angV q 2) * sin (angV q 3)) *
        ((psi q - 1) ^ 2 / (psi q * sin (gamma q) ^ 2)) := by
      have h1 := congrArg₂ (· * ·) hsin_δ_eq hsin_δ_eq2
      have hψ0 : psi q ≠ 0 := by linarith [hh.1]
      calc sin δ ^ 2 = sin δ * sin δ := sq _
        _ = _ := h1
        _ = _ := by field_simp [ne_of_gt hr4, ne_of_gt hr5, ne_of_gt hsg, hψ0]
    rw [hmul]
    have hprod_le : sin (angV q 0) * sin (angV q 1) * sin (angV q 2) * sin (angV q 3) ≤ 1 := by
      have h0 := Real.sin_le_one (angV q 0); have h1 := Real.sin_le_one (angV q 1)
      have h2 := Real.sin_le_one (angV q 2); have h3 := Real.sin_le_one (angV q 3)
      have ha : sin (angV q 0) * sin (angV q 1) ≤ 1 := by nlinarith only [h0, h1, hsin0, hsin1]
      have hb : sin (angV q 2) * sin (angV q 3) ≤ 1 := by nlinarith only [h2, h3, hsin2, hsin3]
      have hap : 0 ≤ sin (angV q 0) * sin (angV q 1) := mul_nonneg hsin0.le hsin1.le
      have hbp : 0 ≤ sin (angV q 2) * sin (angV q 3) := mul_nonneg hsin2.le hsin3.le
      nlinarith only [ha, hb, hap, hbp]
    have hnn : 0 ≤ (psi q - 1) ^ 2 / (psi q * sin (gamma q) ^ 2) := by
      have : 0 < psi q := by linarith [hh.1]
      positivity
    nlinarith only [hprod_le, hnn]
  have hsg_gt : sin (2 * angV q 0) < sin (gamma q) := by
    have ha := (convexInOrder_iff_areas q).mp hq
    have hcr012 : 0 < cross (q 1 - q 0) (q 2 - q 0) := by
      have : cross (q 1 - q 0) (q 2 - q 0) = -2 * area q 3 := by simp only [area_three, triArea]; ring
      linarith [ha.2.2.2]
    have hcr023 : 0 < cross (q 2 - q 0) (q 3 - q 0) := by
      have : cross (q 2 - q 0) (q 3 - q 0) = -2 * area q 1 := by simp only [area_one, triArea]; ring
      linarith [ha.2.1]
    set φ1 := angBetween (q 1 - q 0) (q 2 - q 0)
    set φ2 := angBetween (q 2 - q 0) (q 3 - q 0)
    have hsplit : φ1 + φ2 = angV q 0 := angBetween_add hcr012 hcr023 (cross_vertex_pos hq 0)
    have hφ1p : 0 < φ1 := angBetween_pos hcr012
    have hφ2p : 0 < φ2 := angBetween_pos hcr023
    have hcos1 : 0 ≤ cos φ1 := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [he.1]⟩
    have hcos2 : 0 ≤ cos φ2 := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [he.1]⟩
    have hsin1p : 0 < sin φ1 := sin_angBetween_pos hcr012
    have hsin2p : 0 < sin φ2 := sin_angBetween_pos hcr023
    have hsubadd : sin (angV q 0) ≤ sin φ1 + sin φ2 := by
      rw [← hsplit, Real.sin_add]
      nlinarith only [hsin1p, hsin2p, Real.cos_le_one φ1, Real.cos_le_one φ2]
    have harea_id : rEdge q 5 * sin (gamma q) =
        rEdge q 0 * sin φ1 + rEdge q 3 * sin φ2 := by
      have har := area_eq_diag_rO_sin_gamma hq
      have hsumA := area_sum_zero q; rw [Fin.sum_univ_four] at hsumA
      have hA3_eq : -area q 3 = (1 / 2) * rEdge q 0 * rEdge q 4 * sin φ1 := by
        rw [sin_angBetween hcr012]
        have hcr : cross (q 1 - q 0) (q 2 - q 0) = 2 * (-area q 3) := by
          simp only [area_three, triArea]; ring
        have h0 : ‖q 1 - q 0‖ ≠ 0 := rEdge_ne_zero_of_inj hcc.1 0
        have h4 : ‖q 2 - q 0‖ ≠ 0 := rEdge_ne_zero_of_inj hcc.1 4
        rw [hcr]; change _ = (1 / 2) * ‖q 1 - q 0‖ * ‖q 2 - q 0‖ *
          (2 * -area q 3 / (‖q 1 - q 0‖ * ‖q 2 - q 0‖))
        field_simp [h0, h4]
      have hA1_eq : -area q 1 = (1 / 2) * rEdge q 3 * rEdge q 4 * sin φ2 := by
        rw [sin_angBetween hcr023]
        have hcr : cross (q 2 - q 0) (q 3 - q 0) = 2 * (-area q 1) := by
          simp only [area_one, triArea]; ring
        have h3 : ‖q 3 - q 0‖ ≠ 0 := rEdge_ne_zero_of_inj hcc.1 3
        have h4 : ‖q 2 - q 0‖ ≠ 0 := rEdge_ne_zero_of_inj hcc.1 4
        rw [hcr]; change _ = (1 / 2) * ‖q 3 - q 0‖ * ‖q 2 - q 0‖ *
          (2 * -area q 1 / (‖q 2 - q 0‖ * ‖q 3 - q 0‖))
        field_simp [h3, h4]
      have hLHS : area q 0 + area q 2 = (1 / 2) * rEdge q 4 * rEdge q 5 * sin (gamma q) := by
        rw [har.1, har.2.2.1]; linear_combination (1 / 2) * rEdge q 5 * sin (gamma q) * rO_sum_02 hq
      have heq : (1 / 2) * rEdge q 4 * rEdge q 5 * sin (gamma q) =
          (1 / 2) * rEdge q 4 * (rEdge q 0 * sin φ1 + rEdge q 3 * sin φ2) := by
        linarith only [hsumA, hA3_eq, hA1_eq, hLHS]
      nlinarith only [heq, hr4]
    have hsides := sides_gt_two_diag_cos_v0 hm hcc hq he.1
    have hgt : 2 * rEdge q 5 * cos (angV q 0) * sin (angV q 0) <
        rEdge q 5 * sin (gamma q) := by
      rw [harea_id]
      have h1 : 2 * rEdge q 5 * cos (angV q 0) * (sin φ1 + sin φ2) <
          rEdge q 0 * sin φ1 + rEdge q 3 * sin φ2 := by
        nlinarith only [hsides.1, hsides.2, hsin1p, hsin2p]
      have hcos0 : 0 ≤ cos (angV q 0) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [angV_pos hq 0, Real.pi_pos], he.1⟩
      have h2 : 0 ≤ 2 * rEdge q 5 * cos (angV q 0) := by positivity
      nlinarith only [h1, h2, hsubadd]
    rw [Real.sin_two_mul]; nlinarith only [hgt, hr5]
  have hsin2α_ge : 4 * V0Fun 1 * (1 - V0Fun 1) ≤ sin (2 * angV q 0) ^ 2 := by
    rw [Real.sin_two_mul, mul_pow, mul_pow]
    have hsc0 : cos (angV q 0) ^ 2 = 1 - sin (angV q 0) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (angV q 0)]
    rw [hsc0]
    have hs_le : sin (angV q 0) ^ 2 ≤ V0Fun 1 :=
      heff.2.2.1.trans (V0Fun_anti (by norm_num) hh.1)
    have hs_ge : 3 / 4 < sin (angV q 0) ^ 2 := by
      have h1 : sqrt 3 / 2 < sin (angV q 0) := by
        rw [← Real.sin_pi_div_three]
        exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [angV_pos hq 0, Real.pi_pos], he.1⟩ ha0
      have hsq3 : (sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith only [h1, hsq3, Real.sqrt_nonneg 3]
    have hid : sin (angV q 0) ^ 2 * (1 - sin (angV q 0) ^ 2) - V0Fun 1 * (1 - V0Fun 1) =
        (V0Fun 1 - sin (angV q 0) ^ 2) * (sin (angV q 0) ^ 2 + V0Fun 1 - 1) := by ring
    nlinarith only [hid, hs_le, hs_ge, num_V0_one.1]
  have hsin_δ_lt : sin δ ^ 2 < 0.14996 := by
    have hsin2α_pos : 0 < sin (2 * angV q 0) := by
      rw [Real.sin_two_mul]
      have hcos0 : 0 < cos (angV q 0) := lt_of_lt_of_le (by linarith [num_zStar.1]) htwo.1
      positivity
    have hsg_sq : 4 * V0Fun 1 * (1 - V0Fun 1) < sin (gamma q) ^ 2 := by
      nlinarith only [hsg_gt, hsin2α_ge, hsin2α_pos]
    have hψ_inc : (psi q - 1) ^ 2 / psi q ≤ (psiStar - 1) ^ 2 / psiStar := by
      rw [div_le_div_iff₀ (by linarith [hh.1]) (by linarith [num_psiStar.1])]
      have hid : (psiStar - 1) ^ 2 * psi q - (psi q - 1) ^ 2 * psiStar =
          (psiStar - psi q) * (psi q * psiStar - 1) := by ring
      have : 0 ≤ (psiStar - psi q) * (psi q * psiStar - 1) := by
        have h1 : 0 ≤ psiStar - psi q := by linarith [hh.2.1]
        have h2 : 0 ≤ psi q * psiStar - 1 := by nlinarith only [hh.1, num_psiStar.1]
        positivity
      linarith
    have hstep1 : sin δ ^ 2 < (psiStar - 1) ^ 2 / (psiStar * (4 * V0Fun 1 * (1 - V0Fun 1))) := by
      have hposV : 0 < 4 * V0Fun 1 * (1 - V0Fun 1) := by nlinarith only [num_V0_one.1, num_V0_one.2]
      have h1 : (psi q - 1) ^ 2 / (psi q * sin (gamma q) ^ 2) =
          ((psi q - 1) ^ 2 / psi q) / sin (gamma q) ^ 2 := by rw [div_div]
      have h2 : (psiStar - 1) ^ 2 / (psiStar * (4 * V0Fun 1 * (1 - V0Fun 1))) =
          ((psiStar - 1) ^ 2 / psiStar) / (4 * V0Fun 1 * (1 - V0Fun 1)) := by rw [div_div]
      have h3 : ((psi q - 1) ^ 2 / psi q) / sin (gamma q) ^ 2 <
          ((psiStar - 1) ^ 2 / psiStar) / (4 * V0Fun 1 * (1 - V0Fun 1)) := by
        have hpos_num : 0 < (psiStar - 1) ^ 2 / psiStar := by
          have : 0 < psiStar - 1 := by linarith only [num_psiStar.1]
          have : 0 < psiStar := by linarith only [num_psiStar.1]
          positivity
        calc ((psi q - 1) ^ 2 / psi q) / sin (gamma q) ^ 2
            ≤ ((psiStar - 1) ^ 2 / psiStar) / sin (gamma q) ^ 2 :=
              div_le_div_of_nonneg_right hψ_inc (sq_nonneg _)
          _ < ((psiStar - 1) ^ 2 / psiStar) / (4 * V0Fun 1 * (1 - V0Fun 1)) :=
              div_lt_div_of_pos_left hpos_num hposV hsg_sq
      linarith only [hsin_δ_sq, h1, h2, h3]
    refine lt_of_lt_of_le hstep1 ?_
    have hps := num_psiStar; have hv1 := num_V0_one
    have hnum_le : (psiStar - 1) ^ 2 / psiStar ≤ (1.30524 - 1) ^ 2 / 1.30524 := by
      rw [div_le_div_iff₀ (by linarith only [hps.1]) (by norm_num)]
      have hid : (1.30524 - 1) ^ 2 * psiStar - (psiStar - 1) ^ 2 * 1.30524 =
          (1.30524 - psiStar) * (1.30524 * psiStar - 1) := by ring
      have hnn : 0 ≤ (1.30524 - psiStar) * (1.30524 * psiStar - 1) := by nlinarith only [hps.1, hps.2]
      linarith only [hid, hnn]
    have hden_ge : 4 * (0.8619289 : ℝ) * (1 - 0.8619289) ≤ 4 * V0Fun 1 * (1 - V0Fun 1) := by
      nlinarith only [hv1.1, hv1.2]
    have hrew : (psiStar - 1) ^ 2 / (psiStar * (4 * V0Fun 1 * (1 - V0Fun 1))) =
        ((psiStar - 1) ^ 2 / psiStar) / (4 * V0Fun 1 * (1 - V0Fun 1)) := by rw [div_div]
    rw [hrew]
    calc ((psiStar - 1) ^ 2 / psiStar) / (4 * V0Fun 1 * (1 - V0Fun 1))
        ≤ ((1.30524 - 1) ^ 2 / 1.30524) / (4 * 0.8619289 * (1 - 0.8619289)) :=
          div_le_div₀ (by norm_num) hnum_le (by norm_num) hden_ge
      _ ≤ 0.14996 := by norm_num
  have hα2_gt : pi / 2 < angV q 2 := by
    by_contra hle; push Not at hle
    have hsin2_eq : sin (angV q 2) = sin (angV q 0 + δ) := by
      have : angV q 2 = pi - (angV q 0 + δ) := by dsimp only [δ]; ring
      rw [this, Real.sin_pi_sub]
    have hsin_α0_le : sin (angV q 0) ^ 2 ≤ V0Fun 1 :=
      heff.2.2.1.trans (V0Fun_anti (by norm_num) hh.1)
    have hsum_ge : pi / 2 ≤ angV q 0 + δ := by dsimp only [δ]; linarith only [hle]
    set αStar := arcsin (sqrt (V0Fun 1))
    set δHat := arcsin (sqrt 0.14996)
    have hαStar_lt : αStar < pi / 2 := by
      unfold αStar; rw [Real.arcsin_lt_pi_div_two]
      rw [Real.sqrt_lt' one_pos]; linarith only [num_V0_one.2]
    have hδHat_lt : δHat < pi / 2 := by
      unfold δHat; rw [Real.arcsin_lt_pi_div_two]
      rw [Real.sqrt_lt' one_pos]; norm_num
    have hsin_star : sin αStar = sqrt (V0Fun 1) :=
      Real.sin_arcsin (by linarith only [Real.sqrt_nonneg (V0Fun 1)])
        (by rw [Real.sqrt_le_left zero_le_one]; linarith only [num_V0_one.2])
    have hsin_hat : sin δHat = sqrt 0.14996 :=
      Real.sin_arcsin (by linarith only [Real.sqrt_nonneg 0.14996])
        (by rw [Real.sqrt_le_left zero_le_one]; norm_num)
    have hαStar_nn : 0 ≤ αStar := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)
    have hδHat_nn : 0 ≤ δHat := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)
    have hα0_le_star : angV q 0 ≤ αStar := by
      have hs1 : sin (angV q 0) ≤ sqrt (V0Fun 1) := by
        rw [← Real.sqrt_sq hsin0.le]; exact Real.sqrt_le_sqrt hsin_α0_le
      by_contra hgt; push Not at hgt
      have h1 := Real.strictMonoOn_sin ⟨by linarith only [hαStar_nn, Real.pi_pos], hαStar_lt.le⟩
        ⟨by linarith only [angV_pos hq 0, Real.pi_pos], he.1⟩ hgt
      linarith only [h1, hs1, hsin_star]
    have hδ_lt_hat : δ < δHat := by
      have hsin_δ_nn : 0 ≤ sin δ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hδ_ge (by linarith only [hδ_lt, Real.pi_pos])
      have hs1 : sin δ < sqrt 0.14996 := by
        rw [← Real.sqrt_sq hsin_δ_nn]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hsin_δ_lt
      by_contra hge; push Not at hge
      have h1 := Real.strictMonoOn_sin.monotoneOn ⟨by linarith only [hδHat_nn, Real.pi_pos], hδHat_lt.le⟩
        ⟨by linarith only [hδ_ge, Real.pi_pos], by linarith only [hδ_lt, Real.pi_pos]⟩ hge
      linarith only [h1, hs1, hsin_hat]
    have hsin_ge : sin (αStar + δHat) ≤ sin (angV q 0 + δ) := by
      have h1 : pi - (αStar + δHat) ≤ pi - (angV q 0 + δ) := by linarith only [hα0_le_star, hδ_lt_hat]
      rw [← Real.sin_pi_sub (αStar + δHat), ← Real.sin_pi_sub (angV q 0 + δ)]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith only [hαStar_lt, hδHat_lt, Real.pi_pos],
          by linarith only [hsum_ge, hα0_le_star, hδ_lt_hat]⟩
        ⟨by linarith only [hαStar_lt, hδHat_lt, hα0_le_star, hδ_lt_hat, Real.pi_pos],
          by linarith only [hsum_ge]⟩ h1
    have hval_gt : sqrt (V0Fun 1 + 0.035) < sin (αStar + δHat) := num_sin_alpha_delta
    have hcontra : sin (angV q 2) ^ 2 ≤ V0Fun 1 + 0.035 := by
      have h1 := heff.2.2.2.1; have h2 := htwo.2.2.2.2
      have h3 := V0Fun_anti (by norm_num) hh.1
      linarith only [h1, h2, h3]
    have hsq_gt : V0Fun 1 + 0.035 < sin (angV q 2) ^ 2 := by
      rw [hsin2_eq]
      have hgt_sq : sqrt (V0Fun 1 + 0.035) < sin (angV q 0 + δ) := lt_of_lt_of_le hval_gt hsin_ge
      have hnn : 0 ≤ sqrt (V0Fun 1 + 0.035) := Real.sqrt_nonneg _
      have hsq : sqrt (V0Fun 1 + 0.035) ^ 2 = V0Fun 1 + 0.035 :=
        Real.sq_sqrt (by linarith only [num_V0_one.1])
      nlinarith only [hgt_sq, hnn, hsq]
    linarith only [hcontra, hsq_gt]
  have hqsum := quad_angle_sum hq
  have h01_lo : 2 * pi / 3 < angV q 0 + angV q 1 := by linarith only [ha0, ha1]
  have h01_hi : angV q 0 + angV q 1 < pi := by linarith only [hqsum, hα2_gt, hα3_gt]
  have hbar2_gt : pi / 3 < pi - angV q 2 := by dsimp only [δ] at hδ_ge; linarith only [hδ_ge, ha0]
  exact ⟨hα2_gt, hα3_gt, h01_lo, h01_hi, hbar2_gt, hδ_ge⟩
lemma hN_angles {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q) (hh : HardCond q) :
    pi / 2 < angV q 2 ∧ pi / 2 < angV q 3 ∧
    2 * pi / 3 < angV q 0 + angV q 1 ∧ angV q 0 + angV q 1 < pi ∧
    pi / 3 < pi - angV q 2 ∧
    ((4 / 3) * sin (angV q 3) ^ 2 < VStarFun (psi q) →
      pi - angV q 3 < pi / 3 ∧
      rEdge q 4 ^ 3 / rCirc q ^ 3 ≤ psi q * sqrt (psi q)) := by
  have ⟨hα2_gt, hα3_gt, h01_lo, h01_hi, hbar2_gt, hδ_ge⟩ := hN_angles_main hm hcc hq hh
  have he := ends_bounds hm hcc hq hh.frame
  have hqsum := quad_angle_sum hq
  have hsin1 := sin_angV_pos hq 1; have hsin3 := sin_angV_pos hq 3
  have hr4 := rEdge_pos_of_inj hcc.1 4; have hr5 := rEdge_pos_of_inj hcc.1 5
  have hsg := sin_gamma_pos hq
  set δ := pi - angV q 0 - angV q 2
  refine ⟨hα2_gt, hα3_gt, h01_lo, h01_hi, hbar2_gt, ?_⟩
  intro hbig
  have hVs_le : VStarFun (psi q) ≤ 0.98201 :=
    (VStarFun_mono hh.1 hh.2.1.le).trans num_VStar_psiStar
  have hsin3_sq : sin (pi - angV q 3) ^ 2 < 3 / 4 := by
    rw [Real.sin_pi_sub]; linarith only [hbig, hVs_le]
  have hbar3_pos : 0 < pi - angV q 3 := by linarith only [angV_lt_pi hq 3]
  have hbar3_lt_half : pi - angV q 3 < pi / 2 := by linarith only [hα3_gt]
  have hbar3_lt : pi - angV q 3 < pi / 3 := by
    by_contra hge; push Not at hge
    have h1 := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
      ⟨by linarith only [hbar3_pos, Real.pi_pos], hbar3_lt_half.le⟩ hge
    rw [Real.sin_pi_div_three] at h1
    have hsq3 : (sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [h1, hsq3, hsin3_sq, Real.sqrt_nonneg 3]
  refine ⟨hbar3_lt, ?_⟩
  have hrat_sin : sin (angV q 0) * sin (angV q 2) /
      (sin (angV q 1) * sin (angV q 3)) = psi q * REdge q 5 / REdge q 4 := by
    have hs := sin_angV_eq hq; have har := area_eq_diag_rO_sin_gamma hq
    rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, har.1, har.2.1, har.2.2.1, har.2.2.2]
    unfold psi REdge
    have hr0 := rEdge_ne_zero_of_inj hcc.1 0; have hr1 := rEdge_ne_zero_of_inj hcc.1 1
    have hr2 := rEdge_ne_zero_of_inj hcc.1 2; have hr3 := rEdge_ne_zero_of_inj hcc.1 3
    have hO0 := ne_of_gt (rO_pos hq 0); have hO1 := ne_of_gt (rO_pos hq 1)
    have hO2 := ne_of_gt (rO_pos hq 2); have hO3 := ne_of_gt (rO_pos hq 3)
    field_simp [hr0, hr1, hr2, hr3, ne_of_gt hr4, ne_of_gt hr5, ne_of_gt hsg, hO0, hO1, hO2, hO3]
    try ring
  have hprod_le : sin (angV q 1) * sin (angV q 3) ≤
      sin (angV q 0) * sin (angV q 2) := by
    have h1 : 2 * (sin (angV q 0) * sin (angV q 2)) =
        cos δ - cos (angV q 0 + (pi - angV q 2)) := by
      have : sin (angV q 2) = sin (pi - angV q 2) := (Real.sin_pi_sub _).symm
      rw [this, show δ = (pi - angV q 2) - angV q 0 by dsimp only [δ]; ring,
        Real.cos_sub, Real.cos_add]; ring
    have h2 : 2 * (sin (angV q 1) * sin (angV q 3)) =
        cos δ - cos (angV q 1 + (pi - angV q 3)) := by
      have : sin (angV q 3) = sin (pi - angV q 3) := (Real.sin_pi_sub _).symm
      rw [this, show δ = angV q 1 - (pi - angV q 3) by dsimp only [δ]; linarith,
        Real.cos_sub, Real.cos_add]; ring
    have ha0 := angV_gt_pi_div_three hm hcc hq 0
    have hlt_sum : angV q 1 + (pi - angV q 3) < angV q 0 + (pi - angV q 2) := by
      linarith only [ha0, hbar3_lt, hqsum]
    have hcos_lt : cos (angV q 0 + (pi - angV q 2)) <
        cos (angV q 1 + (pi - angV q 3)) :=
      Real.strictAntiOn_cos ⟨by linarith only [angV_pos hq 1, hbar3_pos], by linarith only [angV_lt_pi hq 1, hbar3_lt, h01_hi, ha0]⟩
        ⟨by linarith only [angV_pos hq 0, hbar2_gt, Real.pi_pos], by linarith only [he.1, hα2_gt]⟩ hlt_sum
    linarith only [h1, h2, hcos_lt]
  have hR4_le : REdge q 4 ≤ psi q * REdge q 5 := by
    have h1 : 1 ≤ psi q * REdge q 5 / REdge q 4 := by
      rw [← hrat_sin, one_le_div (mul_pos hsin1 hsin3)]; exact hprod_le
    unfold REdge at h1 ⊢
    rwa [one_le_div (sq_pos_of_pos hr4)] at h1
  have hr4_cube : rEdge q 4 ^ 3 / rCirc q ^ 3 ≤ psi q * sqrt (psi q) := by
    unfold rCirc
    rcases min_cases (rEdge q 4) (rEdge q 5) with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq, div_self (pow_ne_zero 3 (ne_of_gt hr4))]
      have h1 : 1 ≤ sqrt (psi q) := by rw [Real.le_sqrt zero_le_one (by linarith [hh.1])]; linarith [hh.1]
      nlinarith only [h1, hh.1]
    · rw [heq]
      have hsq_le : (rEdge q 4 ^ 3 / rEdge q 5 ^ 3) ^ 2 ≤ (psi q * sqrt (psi q)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith [hh.1]), div_pow, ← pow_mul, ← pow_mul,
          div_le_iff₀ (pow_pos hr5 6)]
        have h1 : (rEdge q 4 ^ 2) ^ 3 ≤ (psi q * rEdge q 5 ^ 2) ^ 3 :=
          pow_le_pow_left₀ (sq_nonneg _) hR4_le 3
        ring_nf at h1 ⊢; linarith only [h1]
      have hL : 0 ≤ rEdge q 4 ^ 3 / rEdge q 5 ^ 3 := by positivity
      have hR : 0 ≤ psi q * sqrt (psi q) := mul_nonneg (by linarith only [hh.1]) (Real.sqrt_nonneg _)
      nlinarith only [hsq_le, hL, hR]
  exact hr4_cube
lemma hN_V24p {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q) (hh : HardCond q) :
    V24p q ≤ VStarFun (psi q) + 0.034 := by
  have heff := hN_eff hm hcc hq hh
  have htwo := hN_two hm hcc hq hh
  have hang := hN_angles hm hcc hq hh
  by_cases hle : VStarFun (psi q) ≤ (4 / 3) * sin (angV q 3) ^ 2
  · unfold V24p; rw [max_eq_left (by linarith), mul_zero, add_zero]; linarith
  · push Not at hle
    have ⟨hbar3_lt, hcube_le⟩ := hang.2.2.2.2.2 hle
    set x := V0Fun (psi q)
    set X := x + 0.035
    have hx_gt : 3 / 4 < x := by
      dsimp only [x]; rw [← V0Fun_psiStar]
      unfold V0Fun hFun
      have h1 : (1 + psi q) / 4 < (1 + psiStar) / 4 := by linarith [hh.2.1]
      have h2 : sqrt ((1 + psi q) / 4) < sqrt ((1 + psiStar) / 4) :=
        Real.sqrt_lt_sqrt (by linarith [hh.1]) h1
      have h3 : 0 ≤ (1 + psi q) / 4 := by linarith [hh.1]
      have h4 : 0 ≤ sqrt ((1 + psi q) / 4) := Real.sqrt_nonneg _
      nlinarith only [h1, h2, h3, h4]
    have hx_le : x ≤ V0Fun 1 := V0Fun_anti (by norm_num) hh.1
    have hX_lt1 : X < 1 := by dsimp only [X]; linarith [num_V0_one.2]
    have hX_gt : 0.785 < X := by dsimp only [X]; linarith
    set θX := arcsin (sqrt X)
    have hθX_pos : 0 < θX := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr (by linarith))
    have hθX_lt : θX < pi / 2 := by
      unfold θX; rw [Real.arcsin_lt_pi_div_two, Real.sqrt_lt' one_pos]; linarith
    have hsin_θX : sin θX = sqrt X :=
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg X])
        (by rw [Real.sqrt_le_left zero_le_one]; linarith)
    have hcos_θX : cos θX = sqrt (1 - X) := by
      rw [Real.cos_arcsin, Real.sq_sqrt (by linarith)]
    have hbar2_le : pi - angV q 2 ≤ θX := by
      have h1 : sin (pi - angV q 2) ^ 2 ≤ X := by
        rw [Real.sin_pi_sub]; linarith [heff.2.2.2.1, htwo.2.2.2.2]
      have h2 : sin (pi - angV q 2) ≤ sqrt X := by
        have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := pi - angV q 2)
          (by linarith [angV_lt_pi hq 2]) (by linarith [hang.1])
        rw [← Real.sqrt_sq hnn]; exact Real.sqrt_le_sqrt h1
      by_contra hgt; push Not at hgt
      have := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hθX_lt.le⟩
        ⟨by linarith [angV_lt_pi hq 2, Real.pi_pos], by linarith [hang.1]⟩ hgt
      linarith
    have hbar3_gt : 2 * pi / 3 - θX < pi - angV q 3 := by
      have hqsum := quad_angle_sum hq; linarith [hang.2.2.1]
    have hsin3_gt : 3 / 4 - X / 2 + (sqrt 3 / 2) * sqrt (X * (1 - X)) <
        sin (angV q 3) ^ 2 := by
      have hmono : sin (2 * pi / 3 - θX) < sin (pi - angV q 3) :=
        Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [angV_lt_pi hq 3, Real.pi_pos], by linarith [hang.2.1]⟩ hbar3_gt
      have hnn : 0 ≤ sin (2 * pi / 3 - θX) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hsq : sin (2 * pi / 3 - θX) ^ 2 < sin (angV q 3) ^ 2 := by
        rw [← Real.sin_pi_sub (angV q 3)]; nlinarith only [hmono, hnn]
      have htrig : sin (2 * pi / 3 - θX) ^ 2 =
          3 / 4 - X / 2 + (sqrt 3 / 2) * sqrt (X * (1 - X)) := by
        rw [Real.sin_sub]
        have hs : sin (2 * pi / 3) = sqrt 3 / 2 := by
          rw [show 2 * pi / 3 = pi - pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
        have hc : cos (2 * pi / 3) = -1 / 2 := by
          rw [show 2 * pi / 3 = pi - pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
        rw [hs, hc, hsin_θX, hcos_θX]
        have h1 : (sqrt 3 / 2 * sqrt (1 - X) - (-1 / 2) * sqrt X) ^ 2 =
            (3 / 4) * sqrt (1 - X) ^ 2 + (1 / 4) * sqrt X ^ 2 +
            (sqrt 3 / 2) * (sqrt X * sqrt (1 - X)) := by
          have h3 : sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          linear_combination (1 / 4) * sqrt (1 - X) ^ 2 * h3
        rw [h1, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), ← Real.sqrt_mul (by linarith)]
        ring
      linarith
    let b : ℝ → ℝ := fun t =>
      2 * V0Fun 1 + 0.0166 - t -
        (4 / 3) * (3 / 4 - (t + 0.035) / 2 + (sqrt 3 / 2) * sqrt ((t + 0.035) * (1 - (t + 0.035))))
    have hb_mono : ∀ t₁ t₂ : ℝ, 3 / 4 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ V0Fun 1 → b t₁ ≤ b t₂ := by
      intro t₁ t₂ ht₁ hle12 ht₂
      by_cases heq : t₁ = t₂
      · rw [heq]
      have hlt12 : t₁ < t₂ := lt_of_le_of_ne hle12 heq
      have hderiv : ∀ t ∈ Set.Icc t₁ t₂,
          HasDerivAt b (-1 / 3 + (2 * (t + 0.035) - 1) /
            (sqrt 3 * sqrt ((t + 0.035) * (1 - (t + 0.035))))) t := by
        intro t ht
        have hT_lo : 0.785 ≤ t + 0.035 := by linarith [ht.1]
        have hT_hi : t + 0.035 < 0.9 := by linarith [ht.2, num_V0_one.2]
        have hprod : 0 < (t + 0.035) * (1 - (t + 0.035)) := by nlinarith only [hT_lo, hT_hi]
        have hinner : HasDerivAt (fun s => (s + 0.035) * (1 - (s + 0.035)))
            (1 - 2 * (t + 0.035)) t := by
          have h1 : HasDerivAt (fun s : ℝ => s + 0.035) 1 t := (hasDerivAt_id t).add_const 0.035
          have h2 : HasDerivAt (fun s : ℝ => 1 - (s + 0.035)) (-1) t :=
            ((hasDerivAt_const t (1 : ℝ)).sub h1).congr_deriv (by ring)
          exact (h1.mul h2).congr_deriv (by ring)
        have hsq := hinner.sqrt (ne_of_gt hprod)
        have hlin : HasDerivAt (fun s => 2 * V0Fun 1 + 0.0166 - s - (4 / 3) * (3 / 4 - (s + 0.035) / 2))
            (-1 / 3) t := by
          have h1 := (hasDerivAt_const t (2 * V0Fun 1 + 0.0166)).sub (hasDerivAt_id t)
          have h2 := ((hasDerivAt_const t (3 / 4 : ℝ)).sub (((hasDerivAt_id t).add_const 0.035).div_const 2)).const_mul (4 / 3)
          exact (h1.sub h2).congr_deriv (by ring)
        have hcomb := hlin.sub (hsq.const_mul ((4 / 3) * (sqrt 3 / 2)))
        have hfun_eq : (fun s => 2 * V0Fun 1 + 0.0166 - s - (4 / 3) * (3 / 4 - (s + 0.035) / 2) -
            (4 / 3) * (sqrt 3 / 2) * sqrt ((s + 0.035) * (1 - (s + 0.035)))) = b := by
          funext s; dsimp only [b]; ring
        have hcomb' : HasDerivAt b
            (-1 / 3 - (4 / 3) * (sqrt 3 / 2) *
              ((1 - 2 * (t + 0.035)) / (2 * sqrt ((t + 0.035) * (1 - (t + 0.035)))))) t := by
          rwa [← hfun_eq]
        refine hcomb'.congr_deriv ?_
        have hsq3 : sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        have h3 : sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hsqp : sqrt ((t + 0.035) * (1 - (t + 0.035))) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hprod)
        field_simp [hsq3, hsqp]
        ring_nf; rw [h3]; ring
      have hmvt := exists_hasDerivAt_eq_slope b _ hlt12
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩)
      rcases hmvt with ⟨c, hc, hce⟩
      have hT_lo : 0.785 ≤ c + 0.035 := by linarith [hc.1]
      have hT_hi : c + 0.035 < 0.9 := by linarith [hc.2, num_V0_one.2]
      have hprod : 0 < (c + 0.035) * (1 - (c + 0.035)) := by nlinarith only [hT_lo, hT_hi]
      have hpos_d : 0 < -1 / 3 + (2 * (c + 0.035) - 1) /
          (sqrt 3 * sqrt ((c + 0.035) * (1 - (c + 0.035)))) := by
        have hden : 0 < sqrt 3 * sqrt ((c + 0.035) * (1 - (c + 0.035))) :=
          mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr hprod)
        have hlt_sq : (sqrt 3 * sqrt ((c + 0.035) * (1 - (c + 0.035)))) ^ 2 <
            (3 * (2 * (c + 0.035) - 1)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hprod.le]
          nlinarith only [hT_lo, hT_hi]
        have hlt' : sqrt 3 * sqrt ((c + 0.035) * (1 - (c + 0.035))) <
            3 * (2 * (c + 0.035) - 1) := by nlinarith only [hlt_sq, hden, hT_lo]
        have hgt_div : 1 / 3 < (2 * (c + 0.035) - 1) /
            (sqrt 3 * sqrt ((c + 0.035) * (1 - (c + 0.035)))) := by
          rw [lt_div_iff₀ hden]; linarith only [hlt']
        linarith only [hgt_div]
      rw [hce, div_pos_iff_of_pos_right (sub_pos.mpr hlt12)] at hpos_d
      linarith only [hpos_d]
    have hbx_gt : VStarFun (psi q) - (4 / 3) * sin (angV q 3) ^ 2 ≤ b x := by
      dsimp only [b]; dsimp only [X] at hsin3_gt; linarith only [htwo.2.2.2.1, hsin3_gt]
    have hdiff_le : V24p q - VStarFun (psi q) ≤ (psi q * sqrt (psi q) - 1) * b x := by
      unfold V24p; rw [max_eq_right (by linarith only [hle])]
      have hrc := rCirc_pos hcc.1
      have h1 : 0 ≤ rEdge q 4 ^ 3 / rCirc q ^ 3 - 1 := by
        rw [sub_nonneg, one_le_div (pow_pos hrc 3)]; exact pow_le_pow_left₀ hrc.le (min_le_left _ _) 3
      have h2 : 0 ≤ VStarFun (psi q) - (4 / 3) * sin (angV q 3) ^ 2 := by linarith only [hle]
      have h3 : 0 ≤ psi q * sqrt (psi q) - 1 := by linarith only [h1, hcube_le]
      nlinarith only [h1, h2, h3, hbx_gt, hcube_le]
    have hsq3 := num_sqrt3
    have hv1 := num_V0_one.2
    have hprod_le : (psi q * sqrt (psi q) - 1) * b x ≤ 0.034 := by
      by_cases hx45 : x ≤ 4 / 5
      · have hb_le : b x ≤ b (4 / 5) := hb_mono x (4 / 5) hx_gt.le hx45 (by linarith [num_V0_one.1])
        have hb_num : b (4 / 5) ≤ 2 * 0.8619289 + 0.0166 - 0.8 -
            (4 / 3) * (0.3325 + 0.8660254 * 0.37118) := by
          dsimp only [b]
          have hsq_p : (0.37118 : ℝ) ≤ sqrt ((4 / 5 + 0.035) * (1 - (4 / 5 + 0.035))) := by
            rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          nlinarith only [hsq_p, hsq3, hv1]
        have hp_le : psi q * sqrt (psi q) ≤ 1.30524 * 1.14249 := by
          have h1 : psi q ≤ 1.30524 := hh.2.1.le.trans num_psiStar.2.le
          have h2 : sqrt (psi q) ≤ 1.14249 := by
            rw [Real.sqrt_le_left (by norm_num)]; linarith only [h1]
          nlinarith only [h1, h2, hh.1, Real.sqrt_nonneg (psi q)]
        have hb_nn : 0 ≤ b x := by linarith only [hbx_gt, hle]
        have hp_nn : 0 ≤ psi q * sqrt (psi q) - 1 := by
          have hsq1 : 1 ≤ sqrt (psi q) := by
            rw [Real.le_sqrt zero_le_one (by linarith only [hh.1])]; linarith only [hh.1]
          nlinarith only [hsq1, hh.1]
        have hfin : ((1.30524 : ℝ) * 1.14249 - 1) * (2 * 0.8619289 + 0.0166 - 0.8 -
            (4 / 3) * (0.3325 + 0.8660254 * 0.37118)) ≤ 0.034 := by norm_num
        nlinarith only [hb_le, hb_num, hp_le, hb_nn, hp_nn, hfin]
      · push Not at hx45
        have hb_le : b x ≤ b (V0Fun 1) := hb_mono x (V0Fun 1) hx_gt.le hx_le le_rfl
        have hb_num : b (V0Fun 1) ≤ 0.8619289 + 0.0166 -
            (4 / 3) * (0.75 - 0.8969289 / 2 + 0.8660254 * 0.30405) := by
          dsimp only [b]
          have hsq_p : (0.30405 : ℝ) ≤ sqrt ((V0Fun 1 + 0.035) * (1 - (V0Fun 1 + 0.035))) := by
            rw [Real.le_sqrt (by norm_num) (by nlinarith only [num_V0_one.1, num_V0_one.2])]
            nlinarith only [num_V0_one.1, num_V0_one.2]
          nlinarith only [hsq_p, hsq3, hv1]
        have hpsi_le : psi q ≤ 4 * 0.542885 - 1 := by
          have h1 : (4 / 5 : ℝ) ≤ V0Fun (psi q) := hx45.le
          unfold V0Fun hFun at h1
          have h2 : ((1 + psi q) / 4) * sqrt ((1 + psi q) / 4) ≤ 2 / 5 := by linarith only [h1]
          have h3 : ((1 + psi q) / 4) ^ 3 ≤ 4 / 25 := by
            have hsq : (((1 + psi q) / 4) * sqrt ((1 + psi q) / 4)) ^ 2 = ((1 + psi q) / 4) ^ 3 := by
              rw [mul_pow, Real.sq_sqrt (by linarith only [hh.1])]; ring
            have hnn1 : 0 ≤ ((1 + psi q) / 4) * sqrt ((1 + psi q) / 4) :=
              mul_nonneg (by linarith only [hh.1]) (Real.sqrt_nonneg _)
            nlinarith only [h2, hsq, hnn1]
          have h4 : (1 + psi q) / 4 ≤ 0.542885 := by
            by_contra hgt; push Not at hgt
            have hcube : (0.542885 : ℝ) ^ 3 < ((1 + psi q) / 4) ^ 3 :=
              pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
            have hnum : (4 / 25 : ℝ) ≤ 0.542885 ^ 3 := by norm_num
            linarith only [h3, hcube, hnum]
          linarith only [h4]
        have hp_le : psi q * sqrt (psi q) ≤ (4 * 0.542885 - 1) * 1.082378 := by
          have h2 : sqrt (psi q) ≤ 1.082378 := by
            rw [Real.sqrt_le_left (by norm_num)]; linarith only [hpsi_le]
          nlinarith only [hpsi_le, h2, hh.1, Real.sqrt_nonneg (psi q)]
        have hb_nn : 0 ≤ b x := by linarith only [hbx_gt, hle]
        have hp_nn : 0 ≤ psi q * sqrt (psi q) - 1 := by
          have hsq1 : 1 ≤ sqrt (psi q) := by
            rw [Real.le_sqrt zero_le_one (by linarith only [hh.1])]; linarith only [hh.1]
          nlinarith only [hsq1, hh.1]
        have hfin : ((4 * (0.542885 : ℝ) - 1) * 1.082378 - 1) *
            (0.8619289 + 0.0166 - (4 / 3) * (0.75 - 0.8969289 / 2 + 0.8660254 * 0.30405)) ≤ 0.034 := by
          norm_num
        nlinarith only [hb_le, hb_num, hp_le, hb_nn, hp_nn, hfin]
    linarith only [hdiff_le, hprod_le]
lemma hN_const {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q) (hh : HardCond q) :
    V24p q ≤ VStarFun (psi q) + 0.034 ∧ Vbar q ≤ 0.905 ∧ 0.92 ≤ chiVal q := by
  have heff := hN_eff hm hcc hq hh
  have htwo := hN_two hm hcc hq hh
  have hang := hN_angles hm hcc hq hh
  have hV24p_le := hN_V24p hm hcc hq hh
  have hVbar_le : Vbar q ≤ 0.905 := by
    unfold Vbar; linarith only [htwo.2.2.2.1, htwo.2.2.2.2, hV24p_le, num_V0_one.2]
  have hchi_ge : 0.92 ≤ chiVal q := by
    unfold chiVal
    set a3 := pi - angV q 2
    set a4 := pi - angV q 3
    have ha3_gt : pi / 3 < a3 := hang.2.2.2.2.1
    have ha3_lt : a3 < pi / 2 := by dsimp only [a3]; linarith only [hang.1]
    have ha4_pos : 0 < a4 := by dsimp only [a4]; linarith only [angV_lt_pi hq 3]
    have ha4_lt : a4 < pi / 2 := by dsimp only [a4]; linarith only [hang.2.1]
    have hqsum := quad_angle_sum hq
    have hsum_gt : 2 * pi / 3 < a3 + a4 := by dsimp only [a3, a4]; linarith only [hang.2.2.1, hqsum]
    by_cases hcmp : a4 ≤ a3
    · have hV13p_gt : 3 / 4 < V13p q := by
        have h1 : sin a3 ^ 2 ≤ V13p q := by rw [Real.sin_pi_sub]; exact heff.2.2.2.1
        have h2 : sqrt 3 / 2 < sin a3 := by
          rw [← Real.sin_pi_div_three]
          exact Real.strictMonoOn_sin ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
            ⟨by linarith only [ha3_gt, Real.pi_pos], ha3_lt.le⟩ ha3_gt
        have hsq3 : (sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith only [h1, h2, hsq3, Real.sqrt_nonneg 3]
      have hV13p_le : V13p q ≤ V0Fun 1 + 0.035 := by
        linarith only [htwo.2.2.2.2, V0Fun_anti (by norm_num) hh.1]
      have hV13p_lt1 : V13p q < 1 := by linarith only [hV13p_le, num_V0_one.2]
      set θ' := arcsin (sqrt (V13p q))
      have hθ'_lt : θ' < pi / 2 := by
        unfold θ'; rw [Real.arcsin_lt_pi_div_two, Real.sqrt_lt' one_pos]; linarith only [hV13p_lt1]
      have hθ'_nn : 0 ≤ θ' := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)
      have hsin_θ' : sin θ' = sqrt (V13p q) :=
        Real.sin_arcsin (by linarith only [Real.sqrt_nonneg (V13p q)])
          (by rw [Real.sqrt_le_left zero_le_one]; linarith only [hV13p_lt1])
      have hθ'_gt : pi / 3 < θ' := by
        have hs : sqrt 3 / 2 < sqrt (V13p q) := by
          rw [Real.lt_sqrt (by positivity)]; rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith only [hV13p_gt]
        by_contra hle; push Not at hle
        have h1 := Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith only [hθ'_nn, Real.pi_pos], hθ'_lt.le⟩
          ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩ hle
        rw [Real.sin_pi_div_three] at h1; linarith only [h1, hs, hsin_θ']
      have ha3_le : a3 ≤ θ' := by
        have hs : sin a3 ≤ sqrt (V13p q) := by
          have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := a3)
            (by linarith only [ha3_gt, Real.pi_pos]) (by linarith only [ha3_lt, Real.pi_pos])
          rw [← Real.sqrt_sq hnn]; exact Real.sqrt_le_sqrt (by rw [Real.sin_pi_sub]; exact heff.2.2.2.1)
        by_contra hgt; push Not at hgt
        have h1 := Real.strictMonoOn_sin ⟨by linarith only [hθ'_nn, Real.pi_pos], hθ'_lt.le⟩
          ⟨by linarith only [ha3_gt, Real.pi_pos], ha3_lt.le⟩ hgt
        linarith only [h1, hs, hsin_θ']
      have hdiff_lt : a3 - a4 < 2 * θ' - 2 * pi / 3 := by linarith only [ha3_le, hsum_gt]
      have hcos_gt : cos (2 * θ' - 2 * pi / 3) < cos (a3 - a4) :=
        Real.strictAntiOn_cos ⟨by linarith only [hcmp], by linarith only [ha3_lt, ha4_pos, Real.pi_pos]⟩
          ⟨by linarith only [hθ'_gt], by linarith only [hθ'_lt, Real.pi_pos]⟩ hdiff_lt
      have htrig : cos (2 * θ' - 2 * pi / 3) =
          V13p q - 1 / 2 + sqrt (3 * V13p q * (1 - V13p q)) := by
        rw [Real.cos_sub]
        have hs : sin (2 * pi / 3) = sqrt 3 / 2 := by
          rw [show 2 * pi / 3 = pi - pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
        have hc : cos (2 * pi / 3) = -1 / 2 := by
          rw [show 2 * pi / 3 = pi - pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
        have hcos_θ' : cos θ' = sqrt (1 - V13p q) := by
          rw [Real.cos_arcsin, Real.sq_sqrt (by linarith only [hV13p_gt])]
        rw [hs, hc, Real.cos_two_mul', Real.sin_two_mul, hsin_θ', hcos_θ',
          Real.sq_sqrt (by linarith only [hV13p_lt1]), Real.sq_sqrt (by linarith only [hV13p_gt])]
        have hmul_sq : sqrt (V13p q) * sqrt (1 - V13p q) * sqrt 3 =
            sqrt (3 * V13p q * (1 - V13p q)) := by
          rw [← Real.sqrt_mul (by linarith only [hV13p_gt]),
            ← Real.sqrt_mul (by nlinarith only [hV13p_gt, hV13p_lt1])]
          congr 1; ring
        linear_combination hmul_sq
      have hu_le : V13p q ≤ 8969289 / 10000000 := by linarith only [hV13p_le, num_V0_one.2]
      have hdec : (8969289 / 10000000 : ℝ) - 1 / 2 + sqrt (3 * (8969289 / 10000000) * (1 - 8969289 / 10000000)) ≤
          V13p q - 1 / 2 + sqrt (3 * V13p q * (1 - V13p q)) := by
        have hsu : sqrt (3 * V13p q * (1 - V13p q)) < 3 / 4 := by
          rw [Real.sqrt_lt' (by norm_num)]; nlinarith only [hV13p_gt, hV13p_lt1]
        have hsu0 : sqrt (3 * (8969289 / 10000000 : ℝ) * (1 - 8969289 / 10000000)) < 3 / 4 := by
          rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have hden : 0 < sqrt (3 * V13p q * (1 - V13p q)) +
            sqrt (3 * (8969289 / 10000000 : ℝ) * (1 - 8969289 / 10000000)) := by
          have : 0 < 3 * V13p q * (1 - V13p q) := by nlinarith only [hV13p_gt, hV13p_lt1]
          have : 0 < 3 * (8969289 / 10000000 : ℝ) * (1 - 8969289 / 10000000) := by norm_num
          positivity
        have hconj : (sqrt (3 * V13p q * (1 - V13p q)) -
              sqrt (3 * (8969289 / 10000000 : ℝ) * (1 - 8969289 / 10000000))) *
            (sqrt (3 * V13p q * (1 - V13p q)) +
              sqrt (3 * (8969289 / 10000000 : ℝ) * (1 - 8969289 / 10000000))) =
            3 * (8969289 / 10000000 - V13p q) * (V13p q + 8969289 / 10000000 - 1) := by
          have h1 : sqrt (3 * V13p q * (1 - V13p q)) ^ 2 = 3 * V13p q * (1 - V13p q) :=
            Real.sq_sqrt (by nlinarith only [hV13p_gt, hV13p_lt1])
          have h2 : sqrt (3 * (8969289 / 10000000 : ℝ) * (1 - 8969289 / 10000000)) ^ 2 =
              3 * (8969289 / 10000000) * (1 - 8969289 / 10000000) := Real.sq_sqrt (by norm_num)
          linear_combination h1 - h2
        have hinner : sqrt (3 * V13p q * (1 - V13p q)) +
            sqrt (3 * (8969289 / 10000000 : ℝ) * (1 - 8969289 / 10000000)) ≤
            3 * (V13p q + 8969289 / 10000000 - 1) := by
          linarith only [hsu, hsu0, hV13p_gt]
        have hu_diff : 0 ≤ (8969289 / 10000000 : ℝ) - V13p q := by linarith only [hu_le]
        have hnum : ((8969289 / 10000000 : ℝ) - V13p q) *
            (sqrt (3 * V13p q * (1 - V13p q)) +
              sqrt (3 * (8969289 / 10000000 : ℝ) * (1 - 8969289 / 10000000))) ≤
            (sqrt (3 * V13p q * (1 - V13p q)) -
              sqrt (3 * (8969289 / 10000000 : ℝ) * (1 - 8969289 / 10000000))) *
            (sqrt (3 * V13p q * (1 - V13p q)) +
              sqrt (3 * (8969289 / 10000000 : ℝ) * (1 - 8969289 / 10000000))) := by
          rw [hconj]
          have h1 := mul_le_mul_of_nonneg_left hinner hu_diff
          have h2 : ((8969289 / 10000000 : ℝ) - V13p q) * (3 * (V13p q + 8969289 / 10000000 - 1)) =
              3 * (8969289 / 10000000 - V13p q) * (V13p q + 8969289 / 10000000 - 1) := by ring
          linarith only [h1, h2]
        have hle_diff : (8969289 / 10000000 : ℝ) - V13p q ≤
            sqrt (3 * V13p q * (1 - V13p q)) -
              sqrt (3 * (8969289 / 10000000 : ℝ) * (1 - 8969289 / 10000000)) :=
          le_of_mul_le_mul_right hnum hden
        linarith only [hle_diff]
      have hnum12 : (0.92 : ℝ) ≤ (8969289 / 10000000 : ℝ) - 1 / 2 +
          sqrt (3 * (8969289 / 10000000) * (1 - 8969289 / 10000000)) := by
        have hnum_s : (526632 / 1000000 : ℝ) ≤ sqrt (3 * (8969289 / 10000000) * (1 - 8969289 / 10000000)) := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        linarith only [hnum_s]
      linarith only [hcos_gt, htrig, hdec, hnum12]
    · push Not at hcmp
      have hVs_ge : 3 / 4 < VStarFun (psi q) := by
        have h1 : V0Fun 1 ≤ VStarFun (psi q) := by
          have hm := VStarFun_mono le_rfl hh.1
          have h1_eq : VStarFun 1 = V0Fun 1 := by unfold VStarFun; simp
          linarith only [hm, h1_eq]
        linarith only [h1, num_V0_one.1]
      have hVs_le : VStarFun (psi q) ≤ 98201 / 100000 :=
        (VStarFun_mono hh.1 hh.2.1.le).trans (by linarith only [num_VStar_psiStar])
      have hsin4_le : sin a4 ^ 2 ≤ VStarFun (psi q) := by
        rw [Real.sin_pi_sub]
        by_cases hcase : VStarFun (psi q) ≤ (4 / 3) * sin (angV q 3) ^ 2
        · have hV24p : V24p q = VStarFun (psi q) := by
            unfold V24p; rw [max_eq_left (by linarith only [hcase]), mul_zero, add_zero]
          linarith only [hV24p, heff.2.2.2.2]
        · push Not at hcase; linarith only [hcase, sq_nonneg (sin (angV q 3))]
      set θs := arcsin (sqrt (VStarFun (psi q)))
      have hθs_lt : θs < pi / 2 := by
        unfold θs; rw [Real.arcsin_lt_pi_div_two, Real.sqrt_lt' one_pos]; linarith only [hVs_le]
      have hθs_nn : 0 ≤ θs := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)
      have hsin_θs : sin θs = sqrt (VStarFun (psi q)) :=
        Real.sin_arcsin (by linarith only [Real.sqrt_nonneg (VStarFun (psi q))])
          (by rw [Real.sqrt_le_left zero_le_one]; linarith only [hVs_le])
      have ha4_le : a4 ≤ θs := by
        have hs : sin a4 ≤ sqrt (VStarFun (psi q)) := by
          have hnn := Real.sin_nonneg_of_nonneg_of_le_pi ha4_pos.le (by linarith only [ha4_lt, Real.pi_pos])
          rw [← Real.sqrt_sq hnn]; exact Real.sqrt_le_sqrt hsin4_le
        by_contra hgt; push Not at hgt
        have h1 := Real.strictMonoOn_sin ⟨by linarith only [hθs_nn, Real.pi_pos], hθs_lt.le⟩
          ⟨by linarith only [ha4_pos, Real.pi_pos], ha4_lt.le⟩ hgt
        linarith only [h1, hs, hsin_θs]
      have hdiff_lt : a4 - a3 < θs - pi / 3 := by linarith only [ha4_le, ha3_gt]
      have hcos_gt : cos (θs - pi / 3) < cos (a3 - a4) := by
        rw [← Real.cos_neg (a3 - a4), neg_sub]
        exact Real.strictAntiOn_cos ⟨by linarith only [hcmp], by linarith only [ha4_lt, ha3_gt, Real.pi_pos]⟩
          ⟨by linarith only [hcmp, hdiff_lt], by linarith only [hθs_lt, Real.pi_pos]⟩ hdiff_lt
      have htrig : cos (θs - pi / 3) =
          (1 / 2) * sqrt (1 - VStarFun (psi q)) + (sqrt 3 / 2) * sqrt (VStarFun (psi q)) := by
        rw [Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
        have hcos_θs : cos θs = sqrt (1 - VStarFun (psi q)) := by
          rw [Real.cos_arcsin, Real.sq_sqrt (by linarith only [hVs_ge])]
        rw [hsin_θs, hcos_θs]; ring
      have hdec : (1 / 2) * sqrt (1 - 98201 / 100000) + (sqrt 3 / 2) * sqrt (98201 / 100000) ≤
          (1 / 2) * sqrt (1 - VStarFun (psi q)) + (sqrt 3 / 2) * sqrt (VStarFun (psi q)) := by
        have h1 : sqrt (1 - VStarFun (psi q)) < 1 / 2 := by
          rw [Real.sqrt_lt' (by norm_num)]; linarith only [hVs_ge]
        have h2 : sqrt (1 - (98201 / 100000 : ℝ)) < 1 / 2 := by
          rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have h3 : sqrt 3 / 2 < sqrt (VStarFun (psi q)) := by
          rw [Real.lt_sqrt (by positivity), div_pow, Real.sq_sqrt (by norm_num)]; linarith only [hVs_ge]
        have h4 : sqrt 3 / 2 < sqrt (98201 / 100000 : ℝ) := by
          rw [Real.lt_sqrt (by positivity), div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        have hc1 : (sqrt (1 - VStarFun (psi q)) - sqrt (1 - 98201 / 100000)) *
            (sqrt (1 - VStarFun (psi q)) + sqrt (1 - 98201 / 100000)) =
            98201 / 100000 - VStarFun (psi q) := by
          have ha : sqrt (1 - VStarFun (psi q)) ^ 2 = 1 - VStarFun (psi q) :=
            Real.sq_sqrt (by linarith only [hVs_le])
          have hb : sqrt (1 - (98201 / 100000 : ℝ)) ^ 2 = 1 - 98201 / 100000 :=
            Real.sq_sqrt (by norm_num)
          linear_combination ha - hb
        have hc2 : (sqrt (98201 / 100000) - sqrt (VStarFun (psi q))) *
            (sqrt (98201 / 100000) + sqrt (VStarFun (psi q))) =
            98201 / 100000 - VStarFun (psi q) := by
          have ha : sqrt (98201 / 100000 : ℝ) ^ 2 = 98201 / 100000 := Real.sq_sqrt (by norm_num)
          have hb : sqrt (VStarFun (psi q)) ^ 2 = VStarFun (psi q) :=
            Real.sq_sqrt (by linarith only [hVs_ge])
          linear_combination ha - hb
        have hA : (1 / 2) * (98201 / 100000 - VStarFun (psi q)) ≤
            (1 / 2) * (sqrt (1 - VStarFun (psi q)) - sqrt (1 - 98201 / 100000)) := by
          have hnn : 0 ≤ sqrt (1 - VStarFun (psi q)) - sqrt (1 - 98201 / 100000) := by
            have hs := Real.sqrt_le_sqrt (show (1 : ℝ) - 98201 / 100000 ≤ 1 - VStarFun (psi q) by linarith only [hVs_le])
            linarith only [hs]
          have hsum : sqrt (1 - VStarFun (psi q)) + sqrt (1 - 98201 / 100000) ≤ 1 := by
            linarith only [h1, h2]
          have hmul := mul_le_mul_of_nonneg_left hsum hnn
          rw [hc1, mul_one] at hmul
          linarith only [hmul]
        have hB : (sqrt 3 / 2) * (sqrt (98201 / 100000) - sqrt (VStarFun (psi q))) ≤
            (1 / 2) * (98201 / 100000 - VStarFun (psi q)) := by
          have hnn : 0 ≤ sqrt (98201 / 100000) - sqrt (VStarFun (psi q)) := by
            have hs := Real.sqrt_le_sqrt (show VStarFun (psi q) ≤ 98201 / 100000 by linarith only [hVs_le])
            linarith only [hs]
          have hsum : sqrt 3 ≤ sqrt (98201 / 100000) + sqrt (VStarFun (psi q)) := by
            linarith only [h3, h4]
          have hmul := mul_le_mul_of_nonneg_left hsum hnn
          rw [hc2] at hmul
          have hmul' : (sqrt 3 / 2) * (sqrt (98201 / 100000) - sqrt (VStarFun (psi q))) =
              (1 / 2) * ((sqrt (98201 / 100000) - sqrt (VStarFun (psi q))) * sqrt 3) := by ring
          linarith only [hmul, hmul']
        linarith only [hA, hB]
      have hnum12 : (0.92 : ℝ) ≤ (1 / 2) * sqrt (1 - 98201 / 100000) +
          (sqrt 3 / 2) * sqrt (98201 / 100000) := by
        have ha : (13412 / 100000 : ℝ) ≤ sqrt (1 - 98201 / 100000) := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have hb : (99096 / 100000 : ℝ) ≤ sqrt (98201 / 100000) := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have hc := num_sqrt3
        nlinarith only [ha, hb, hc]
      linarith only [hcos_gt, htrig, hdec, hnum12]
  exact ⟨hV24p_le, hVbar_le, hchi_ge⟩
lemma hN_hard_iii {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q) (hh : HardCond q) :
    sqrt (B13hatp_val q - 1) + sqrt (B24hat_val q - 1) < sqrt (gainE q) := by
  have heff := hN_eff hm hcc hq hh
  have hang := hN_angles hm hcc hq hh
  have hcon := hN_const hm hcc hq hh
  have hsin0 := sin_angV_pos hq 0; have hsin1 := sin_angV_pos hq 1
  have hsin2 := sin_angV_pos hq 2; have hsin3 := sin_angV_pos hq 3
  set k := kVal q
  set χ := chiVal q
  have hk_gt : 1 / 2 < k := by
    unfold k kVal
    have hcos_lt : cos (angV q 0 + angV q 1) < -1 / 2 := by
      have : cos (2 * pi / 3) = -1 / 2 := by
        rw [show 2 * pi / 3 = pi - pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
      rw [← this]
      exact Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], hang.2.2.2.1.le⟩ hang.2.2.1
    linarith
  have hk_lt : k < 1 := by
    unfold k kVal
    have hcos_gt : -1 < cos (angV q 0 + angV q 1) := by
      rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], hang.2.2.2.1.le⟩
        ⟨Real.pi_pos.le, le_rfl⟩ hang.2.2.2.1
    linarith
  have hχ_ge : 0.92 ≤ χ := hcon.2.2
  have hχ_le : χ ≤ 1 := Real.cos_le_one _
  have hVb_le : Vbar q ≤ 0.905 := hcon.2.1
  have hAI : (1 + k * χ) * (2 * Vbar q - 1 - k * χ) <
      (1 / 3) * (1 - k) ^ 2 * (1 + 2 * k + χ) ^ 2 := by
    have hL_le : (1 + k * χ) * (2 * Vbar q - 1 - k * χ) ≤
        (1 + 0.92 * k) * (0.81 - 0.92 * k) := by
      have h1 : (1 + k * χ) * (2 * Vbar q - 1 - k * χ) ≤
          (1 + k * χ) * (0.81 - k * χ) := by
        have hkχ : 0 < 1 + k * χ := by nlinarith only [hk_gt, hχ_ge]
        nlinarith only [hkχ, hVb_le]
      have h2 : (1 + k * χ) * (0.81 - k * χ) ≤ (1 + 0.92 * k) * (0.81 - 0.92 * k) := by
        have hid : (1 + 0.92 * k) * (0.81 - 0.92 * k) - (1 + k * χ) * (0.81 - k * χ) =
            k * (χ - 0.92) * (k * χ + 0.92 * k + 0.19) := by ring
        have h1' : 0 ≤ k * (χ - 0.92) := mul_nonneg (by linarith only [hk_gt]) (by linarith only [hχ_ge])
        have h2' : 0 ≤ k * χ + 0.92 * k + 0.19 := by nlinarith only [hk_gt, hχ_ge]
        have hnn : 0 ≤ k * (χ - 0.92) * (k * χ + 0.92 * k + 0.19) := mul_nonneg h1' h2'
        linarith only [hid, hnn]
      linarith only [h1, h2]
    have hR_ge : (1 / 3) * (1 - k) ^ 2 * (1.92 + 2 * k) ^ 2 ≤
        (1 / 3) * (1 - k) ^ 2 * (1 + 2 * k + χ) ^ 2 := by
      have hsq : (1.92 + 2 * k) ^ 2 ≤ (1 + 2 * k + χ) ^ 2 := by nlinarith only [hk_gt, hχ_ge]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have hF_pos : 0 < ((1 - k) * (1.92 + 2 * k)) ^ 2 - 3 * (1 + 0.92 * k) * (0.81 - 0.92 * k) := by
      have hid : ((1 - k) * (1.92 + 2 * k)) ^ 2 - 3 * (1 + 0.92 * k) * (0.81 - 0.92 * k) =
          (2730393 / 25000000 + (273 / 31250) * (k - 79 / 100)) +
          (k - 79 / 100) ^ 2 * (4 * k ^ 2 + 6 * k + 4623 / 2500) := by ring
      rw [hid]
      have hT : 0 < 2730393 / 25000000 + (273 / 31250) * (k - 79 / 100) := by linarith only [hk_gt]
      have hQ : 0 ≤ (k - 79 / 100) ^ 2 * (4 * k ^ 2 + 6 * k + 4623 / 2500) := by
        have hpoly : 0 ≤ 4 * k ^ 2 + 6 * k + 4623 / 2500 := by nlinarith only [hk_gt]
        exact mul_nonneg (sq_nonneg _) hpoly
      linarith only [hT, hQ]
    have hsq_eq : ((1 - k) * (1.92 + 2 * k)) ^ 2 = (1 - k) ^ 2 * (1.92 + 2 * k) ^ 2 := by ring
    linarith only [hL_le, hR_ge, hF_pos, hsq_eq]
  set Y := sin (angV q 2) ^ 2 + sin (angV q 3) ^ 2
  have hqsum := quad_angle_sum hq
  have hY_eq : Y = 1 + k * χ := by
    dsimp only [Y, k, kVal, χ, chiVal]
    set a3 := pi - angV q 2
    set a4 := pi - angV q 3
    have hsum : a3 + a4 = angV q 0 + angV q 1 := by dsimp only [a3, a4]; linarith only [hqsum]
    have hs2 : sin (angV q 2) = sin a3 := (Real.sin_pi_sub _).symm
    have hs3 : sin (angV q 3) = sin a4 := (Real.sin_pi_sub _).symm
    have htrig_id : ∀ x y : ℝ, sin x ^ 2 + sin y ^ 2 =
        1 + (-cos (x + y)) * cos (x - y) := fun x y => by
      rw [Real.cos_add, Real.cos_sub]
      have h1 := Real.sin_sq_add_cos_sq x; have h2 := Real.sin_sq_add_cos_sq y
      nlinarith only [h1, h2]
    rw [hs2, hs3, ← hsum]
    exact htrig_id a3 a4
  have hLHS : sqrt (B13hatp_val q - 1) + sqrt (B24hat_val q - 1) ≤
      sqrt (Y * (2 * Vbar q - Y)) / (sin (angV q 2) * sin (angV q 3)) := by
    have h1 : sqrt (B13hatp_val q - 1) ≤ sqrt (V13p q - sin (angV q 2) ^ 2) / sin (angV q 2) := by
      calc sqrt (B13hatp_val q - 1)
          ≤ sqrt ((V13p q - sin (angV q 2) ^ 2) / sin (angV q 2) ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            have hle1 := heff.1; unfold cscSq at hle1
            rw [sub_div, div_self (pow_ne_zero 2 (ne_of_gt hsin2))]
            linarith [show V13p q * (sin (angV q 2) ^ 2)⁻¹ = V13p q / sin (angV q 2) ^ 2 by ring]
        _ = sqrt (V13p q - sin (angV q 2) ^ 2) / sin (angV q 2) := by
            rw [Real.sqrt_div (by linarith [heff.2.2.2.1]), Real.sqrt_sq hsin2.le]
    have h2 : sqrt (B24hat_val q - 1) ≤ sqrt (V24p q - sin (angV q 3) ^ 2) / sin (angV q 3) := by
      calc sqrt (B24hat_val q - 1)
          ≤ sqrt ((V24p q - sin (angV q 3) ^ 2) / sin (angV q 3) ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            have hle2 := heff.2.1; unfold cscSq at hle2
            rw [sub_div, div_self (pow_ne_zero 2 (ne_of_gt hsin3))]
            linarith [show V24p q * (sin (angV q 3) ^ 2)⁻¹ = V24p q / sin (angV q 3) ^ 2 by ring]
        _ = sqrt (V24p q - sin (angV q 3) ^ 2) / sin (angV q 3) := by
            rw [Real.sqrt_div (by linarith [heff.2.2.2.2]), Real.sqrt_sq hsin3.le]
    have hZ : sin (angV q 2) * sqrt (V24p q - sin (angV q 3) ^ 2) +
        sin (angV q 3) * sqrt (V13p q - sin (angV q 2) ^ 2) ≤
        sqrt (Y * (2 * Vbar q - Y)) := by
      have hnn : 0 ≤ sin (angV q 2) * sqrt (V24p q - sin (angV q 3) ^ 2) +
          sin (angV q 3) * sqrt (V13p q - sin (angV q 2) ^ 2) := by positivity
      have hY_nn : 0 ≤ Y * (2 * Vbar q - Y) :=
        mul_nonneg (by dsimp only [Y]; positivity) (by unfold Vbar; dsimp only [Y]; linarith [heff.2.2.2.1, heff.2.2.2.2])
      rw [Real.le_sqrt hnn hY_nn]
      have hsq : (sin (angV q 2) * sqrt (V24p q - sin (angV q 3) ^ 2) +
          sin (angV q 3) * sqrt (V13p q - sin (angV q 2) ^ 2)) ^ 2 ≤
          Y * (2 * Vbar q - Y) := by
        have hcs := sq_nonneg (sin (angV q 2) * sqrt (V13p q - sin (angV q 2) ^ 2) -
          sin (angV q 3) * sqrt (V24p q - sin (angV q 3) ^ 2))
        have hs1 : sqrt (V13p q - sin (angV q 2) ^ 2) ^ 2 = V13p q - sin (angV q 2) ^ 2 :=
          Real.sq_sqrt (by linarith [heff.2.2.2.1])
        have hs2 : sqrt (V24p q - sin (angV q 3) ^ 2) ^ 2 = V24p q - sin (angV q 3) ^ 2 :=
          Real.sq_sqrt (by linarith [heff.2.2.2.2])
        unfold Vbar; dsimp only [Y]
        nlinarith only [hs1, hs2, hcs]
      exact hsq
    have hsum_div : sqrt (V13p q - sin (angV q 2) ^ 2) / sin (angV q 2) +
        sqrt (V24p q - sin (angV q 3) ^ 2) / sin (angV q 3) =
        (sin (angV q 2) * sqrt (V24p q - sin (angV q 3) ^ 2) +
          sin (angV q 3) * sqrt (V13p q - sin (angV q 2) ^ 2)) /
          (sin (angV q 2) * sin (angV q 3)) := by
      field_simp [ne_of_gt hsin2, ne_of_gt hsin3]; ring
    calc sqrt (B13hatp_val q - 1) + sqrt (B24hat_val q - 1)
        ≤ _ := add_le_add h1 h2
      _ = _ := hsum_div
      _ ≤ _ := div_le_div_of_nonneg_right hZ (mul_pos hsin2 hsin3).le
  have hRHS : (1 - k) * (1 + 2 * k + χ) / (sqrt 3 * (sin (angV q 2) * sin (angV q 3))) <
      sqrt (gainE q) := by
    have hE := sqrt_gainE_gt hm hcc hq hh.frame hang.2.2.2.1
    refine lt_of_le_of_lt ?_ hE
    have hsin01_sq : sin (angV q 0 + angV q 1) ^ 2 = 1 - k ^ 2 := by
      dsimp only [k, kVal]; linarith [Real.sin_sq_add_cos_sq (angV q 0 + angV q 1)]
    have h2s23 : 2 * (sin (angV q 2) * sin (angV q 3)) = χ + k := by
      dsimp only [χ, chiVal, k, kVal]
      set a3 := pi - angV q 2; set a4 := pi - angV q 3
      have hsum : a3 + a4 = angV q 0 + angV q 1 := by dsimp only [a3, a4]; linarith
      rw [← hsum, ← Real.sin_pi_sub (angV q 2), ← Real.sin_pi_sub (angV q 3),
        Real.cos_sub, Real.cos_add]; ring
    have h2s01 : 2 * (sin (angV q 0) * sin (angV q 1)) ≤ 1 + k := by
      have hid : 2 * (sin (angV q 0) * sin (angV q 1)) =
          cos (angV q 0 - angV q 1) + k := by
        dsimp only [k, kVal]; rw [Real.cos_sub, Real.cos_add]; ring
      linarith [Real.cos_le_one (angV q 0 - angV q 1)]
    have hN : (χ + k) / (1 + k) ≤
        (sin (angV q 2) * sin (angV q 3)) / (sin (angV q 0) * sin (angV q 1)) := by
      rw [div_le_div_iff₀ (by linarith only [hk_gt]) (mul_pos hsin0 hsin1)]
      have hpos_χk : 0 < χ + k := by linarith only [hχ_ge, hk_gt]
      have hmul : (χ + k) * (2 * (sin (angV q 0) * sin (angV q 1))) ≤
          (χ + k) * (1 + k) := mul_le_mul_of_nonneg_left h2s01 hpos_χk.le
      have hmul' : (χ + k) * (2 * (sin (angV q 0) * sin (angV q 1))) =
          2 * ((χ + k) * (sin (angV q 0) * sin (angV q 1))) := by ring
      have h2s23' : (2 * (sin (angV q 2) * sin (angV q 3))) * (1 + k) =
          2 * (sin (angV q 2) * sin (angV q 3) * (1 + k)) := by ring
      rw [h2s23] at h2s23'
      linarith only [hmul, hmul', h2s23']
    have hrew : (1 / sqrt 3) * sin (angV q 0 + angV q 1) ^ 2 *
        ((sin (angV q 0) * sin (angV q 1))⁻¹ +
         (sin (angV q 2) * sin (angV q 3))⁻¹) =
        (1 - k ^ 2) * (1 + (sin (angV q 2) * sin (angV q 3)) /
          (sin (angV q 0) * sin (angV q 1))) /
          (sqrt 3 * (sin (angV q 2) * sin (angV q 3))) := by
      rw [hsin01_sq]
      field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)),
        ne_of_gt hsin0, ne_of_gt hsin1, ne_of_gt hsin2, ne_of_gt hsin3]; ring
    rw [hrew]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1k2 : 1 - k ^ 2 = (1 - k) * (1 + k) := by ring
    have h1 : (1 - k) * (1 + 2 * k + χ) = (1 - k ^ 2) * (1 + (χ + k) / (1 + k)) := by
      rw [h1k2]; field_simp [show 1 + k ≠ 0 by linarith only [hk_gt]]; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (by linarith only [hN]) (by nlinarith only [hk_gt, hk_lt])
  have hmid : sqrt (Y * (2 * Vbar q - Y)) / (sin (angV q 2) * sin (angV q 3)) ≤
      (1 - k) * (1 + 2 * k + χ) / (sqrt 3 * (sin (angV q 2) * sin (angV q 3))) := by
    have hsq3 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)
    have h1 : sqrt (Y * (2 * Vbar q - Y)) ≤ (1 - k) * (1 + 2 * k + χ) / sqrt 3 := by
      have hnum_nn : 0 ≤ (1 - k) * (1 + 2 * k + χ) := mul_nonneg (by linarith only [hk_lt]) (by linarith only [hk_gt, hχ_ge])
      rw [Real.sqrt_le_left (div_nonneg hnum_nn hsq3.le), div_pow, Real.sq_sqrt (by norm_num),
        mul_pow, hY_eq]
      linarith only [hAI]
    have h2 := div_le_div_of_nonneg_right h1 (mul_pos hsin2 hsin3).le
    rwa [div_div] at h2
  linarith only [hLHS, hmid, hRHS]
theorem exists_center_boundB_lt_one {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q) :
    ∃ y : ℂ, boundB q y (lam' m q) < 1 := by
  refine reduce_to_frame ?_ m q hm hcc hq
  intro m₀ q₀ hm₀ hcc₀ hq₀ hf₀
  by_cases hpsi : psiStar ≤ psi q₀
  · exact hN_test hm₀ hcc₀ hq₀ hf₀ (Or.inl (hN_large hm₀ hcc₀ hq₀ hf₀ hpsi))
  · push Not at hpsi
    by_cases h1 : B13hatp_val q₀ < 1
    · exact hN_test hm₀ hcc₀ hq₀ hf₀ (Or.inl h1)
    · by_cases h2 : B24hat_val q₀ < 1
      · exact hN_test hm₀ hcc₀ hq₀ hf₀ (Or.inr (Or.inl h2))
      · push Not at h1 h2
        have hh : HardCond q₀ := ⟨hf₀.1, hpsi, hf₀.2.1, hf₀.2.2, h1, h2⟩
        exact hN_test hm₀ hcc₀ hq₀ hf₀ (Or.inr (Or.inr ⟨h1, h2, hN_hard_iii hm₀ hcc₀ hq₀ hh⟩))
theorem convex_cc_quadQ_nonneg {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q) (v : Fin 4 → ℂ) :
    0 ≤ quadQ m q v := by
  obtain ⟨y, hy⟩ := exists_center_boundB_lt_one hm hcc hq
  have hge := quadQ_ge_one_sub_boundB_mul_K hm hcc hq y v
  have hK := quadK_nonneg hm hcc.1 v
  nlinarith only [hy, hge, hK]
theorem convex_cc_quadQ_proj_pos {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hcc : IsCentralConfiguration m q) (hq : ConvexInOrder q)
    {v : Fin 4 → ℂ} (hv0 : v 0 = 0) (hv1 : v 1 = 0) (hvne : v ≠ 0) :
    0 < quadQ m q v -
      (3 * potU m q / momI m q ^ 2) *
        (∑ i : Fin 4, m i * dotC (q i - centreOfMass m q) (v i)) ^ 2 :=
  quadQ_proj_pos_of_boundB_lt_one hm hcc hq (exists_center_boundB_lt_one hm hcc hq) hv0 hv1 hvne
open Filter Topology
def embed (u : Fin 4 → ℝ) : Fin 4 → ℂ
  | 0 => 0
  | 1 => 1
  | 2 => ⟨u 0, u 1⟩
  | 3 => ⟨u 2, u 3⟩
@[simp] lemma embed_zero (u : Fin 4 → ℝ) : embed u 0 = 0 := rfl
@[simp] lemma embed_one (u : Fin 4 → ℝ) : embed u 1 = 1 := rfl
@[simp] lemma embed_two (u : Fin 4 → ℝ) : embed u 2 = ⟨u 0, u 1⟩ := rfl
@[simp] lemma embed_three (u : Fin 4 → ℝ) : embed u 3 = ⟨u 2, u 3⟩ := rfl
def embedLin (h : Fin 4 → ℝ) : Fin 4 → ℂ
  | 0 => 0
  | 1 => 0
  | 2 => ⟨h 0, h 1⟩
  | 3 => ⟨h 2, h 3⟩
@[simp] lemma embedLin_zero (h : Fin 4 → ℝ) : embedLin h 0 = 0 := rfl
@[simp] lemma embedLin_one (h : Fin 4 → ℝ) : embedLin h 1 = 0 := rfl
@[simp] lemma embedLin_two (h : Fin 4 → ℝ) : embedLin h 2 = ⟨h 0, h 1⟩ := rfl
@[simp] lemma embedLin_three (h : Fin 4 → ℝ) : embedLin h 3 = ⟨h 2, h 3⟩ := rfl
lemma embed_add_smul (u h : Fin 4 → ℝ) (t : ℝ) (i : Fin 4) :
    embed (u + t • h) i = embed u i + t • embedLin h i := by
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
    apply Complex.ext <;>
    simp [embed, embedLin, Complex.real_smul]
lemma embedLin_eq_zero_iff (h : Fin 4 → ℝ) : embedLin h = 0 ↔ h = 0 := by
  constructor
  · intro hz
    funext k
    have h2 := congrFun hz 2
    have h3 := congrFun hz 3
    rcases fin4_eq_cases k with rfl | rfl | rfl | rfl
    · exact congrArg Complex.re h2
    · exact congrArg Complex.im h2
    · exact congrArg Complex.re h3
    · exact congrArg Complex.im h3
  · rintro rfl
    funext i
    rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
      apply Complex.ext <;> simp [embedLin]
lemma embed_injective : Function.Injective embed := by
  intro u₁ u₂ h
  funext k
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  rcases fin4_eq_cases k with rfl | rfl | rfl | rfl
  · exact congrArg Complex.re h2
  · exact congrArg Complex.im h2
  · exact congrArg Complex.re h3
  · exact congrArg Complex.im h3
lemma continuous_embed_apply (i : Fin 4) : Continuous (fun u : Fin 4 → ℝ => embed u i) := by
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
  · exact continuous_const
  · exact continuous_const
  · exact Complex.continuous_ofReal.comp (continuous_apply 0) |>.add
      ((Complex.continuous_ofReal.comp (continuous_apply 1)).mul
        (continuous_const : Continuous fun _ : Fin 4 → ℝ => Complex.I)) |>.congr fun u => by
        apply Complex.ext <;> simp [embed]
  · exact Complex.continuous_ofReal.comp (continuous_apply 2) |>.add
      ((Complex.continuous_ofReal.comp (continuous_apply 3)).mul
        (continuous_const : Continuous fun _ : Fin 4 → ℝ => Complex.I)) |>.congr fun u => by
        apply Complex.ext <;> simp [embed]
def Ω : Set (Fin 4 → ℝ) := {u | ConvexInOrder (embed u)}
def M : Set (Fin 4 → ℝ) := {m | ∀ i, 0 < m i}
lemma isOpen_Ω : IsOpen Ω := by
  have heq : Ω = ⋂ i : Fin 4,
      {u : Fin 4 → ℝ | 0 < cross (embed u (i + 1) - embed u i) (embed u (i + 2) - embed u i)} := by
    ext u; simp [Ω, ConvexInOrder]
  rw [heq]
  refine isOpen_iInter_of_finite fun i => ?_
  refine isOpen_lt continuous_const ?_
  have h1 : Continuous (fun u : Fin 4 → ℝ => embed u (i + 1) - embed u i) :=
    (continuous_embed_apply (i + 1)).sub (continuous_embed_apply i)
  have h2 : Continuous (fun u : Fin 4 → ℝ => embed u (i + 2) - embed u i) :=
    (continuous_embed_apply (i + 2)).sub (continuous_embed_apply i)
  unfold cross
  exact ((Complex.continuous_re.comp h1).mul (Complex.continuous_im.comp h2)).sub
    ((Complex.continuous_im.comp h1).mul (Complex.continuous_re.comp h2))
lemma isOpen_M : IsOpen M := by
  have heq : M = ⋂ i : Fin 4, {m : Fin 4 → ℝ | 0 < m i} := by ext m; simp [M]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
lemma isConnected_M : IsConnected M := by
  have hconv : Convex ℝ M := by
    intro m₁ hm₁ m₂ hm₂ a b ha hb hab i
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hm₁ i; have h2 := hm₂ i
    rcases lt_or_eq_of_le ha with hap | rfl
    · nlinarith
    · have hbp : 0 < b := by linarith
      nlinarith
  exact hconv.isConnected ⟨fun _ => 1, fun _ => one_pos⟩
lemma exists_unique_embed_of_convex {q : Fin 4 → ℂ} (hq : ConvexInOrder q) :
    ∃! u : Fin 4 → ℝ, u ∈ Ω ∧ ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * embed u i + b := by
  have hq01 : q 1 - q 0 ≠ 0 := sub_ne_zero.mpr fun h =>
    absurd (convexInOrder_injective hq h) (by decide)
  let a : ℂ := q 1 - q 0
  let p : Fin 4 → ℂ := fun i => a⁻¹ * q i + (-a⁻¹ * q 0)
  let u₀ : Fin 4 → ℝ := fun k =>
    match k with
    | 0 => (p 2).re
    | 1 => (p 2).im
    | 2 => (p 3).re
    | 3 => (p 3).im
  have hp_eq : embed u₀ = p := by
    funext i
    rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
    · simp only [embed_zero, p]; ring
    · simp only [embed_one, p, a]
      rw [show (q 1 - q 0)⁻¹ * q 1 + -(q 1 - q 0)⁻¹ * q 0 =
        (q 1 - q 0)⁻¹ * (q 1 - q 0) by ring, inv_mul_cancel₀ hq01]
    · apply Complex.ext <;> rfl
    · apply Complex.ext <;> rfl
  have hu₀_mem : u₀ ∈ Ω := by
    change ConvexInOrder (embed u₀)
    rw [hp_eq]
    exact (convexInOrder_sim a⁻¹ (-a⁻¹ * q 0) (inv_ne_zero hq01)).mpr hq
  have hrec : ∀ i : Fin 4, q i = a * embed u₀ i + q 0 := by
    intro i; rw [hp_eq]; dsimp only [p, a]
    rw [show (q 1 - q 0) * ((q 1 - q 0)⁻¹ * q i + -(q 1 - q 0)⁻¹ * q 0) + q 0 =
      ((q 1 - q 0) * (q 1 - q 0)⁻¹) * (q i - q 0) + q 0 by ring, mul_inv_cancel₀ hq01, one_mul]
    ring
  refine ⟨u₀, ⟨hu₀_mem, a, q 0, hq01, hrec⟩, ?_⟩
  rintro u ⟨_, a', b', ha', hq'⟩
  have hb' : b' = q 0 := by have h0 := hq' 0; simp at h0; exact h0.symm
  have ha'_eq : a' = a := by
    have h1 := hq' 1; simp [hb'] at h1; dsimp only [a]; linear_combination -h1
  have hem : embed u = embed u₀ := by
    funext i
    have h1 := hq' i; have h2 := hrec i
    rw [ha'_eq, hb'] at h1
    have hmul : a * embed u i = a * embed u₀ i := by linear_combination -h1 + h2
    exact mul_left_cancel₀ hq01 hmul
  exact embed_injective hem
lemma normSqC_mul_sqrt_eq_norm_cube (z : ℂ) :
    normSqC z * sqrt (normSqC z) = ‖z‖ ^ 3 := by
  rw [normSqC_eq_sq_norm, Real.sqrt_sq (norm_nonneg z)]; ring
noncomputable def forceVec (m : Fin 4 → ℝ) (q : Fin 4 → ℂ) (i : Fin 4) : ℂ :=
  ∑ j ∈ univ.erase i,
    (m i * m j / (normSqC (q j - q i) * sqrt (normSqC (q j - q i)))) • (q j - q i) +
    (m i * (potU m q / momI m q)) • (q i - centreOfMass m q)
noncomputable def ccMap (u m : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => (forceVec m (embed u) 2).re
  | 1 => (forceVec m (embed u) 2).im
  | 2 => (forceVec m (embed u) 3).re
  | 3 => (forceVec m (embed u) 3).im
lemma forceVec_sum_zero {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) (q : Fin 4 → ℂ) :
    ∑ i : Fin 4, forceVec m q i = 0 := by
  unfold forceVec
  rw [sum_add_distrib]
  have h1 : ∑ i : Fin 4, ∑ j ∈ univ.erase i,
      (m i * m j / (normSqC (q j - q i) * sqrt (normSqC (q j - q i)))) • (q j - q i) = 0 := by
    have hswap : ∑ i : Fin 4, ∑ j ∈ univ.erase i,
        (m i * m j / (normSqC (q j - q i) * sqrt (normSqC (q j - q i)))) • (q j - q i) =
        -(∑ i : Fin 4, ∑ j ∈ univ.erase i,
          (m i * m j / (normSqC (q j - q i) * sqrt (normSqC (q j - q i)))) • (q j - q i)) := by
      rw [Finset.sum_sigma', ← sum_neg_distrib]
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp; simp only [mem_sigma, mem_univ, mem_erase, true_and, and_true] at hp ⊢; exact hp.symm
      · intro p1 _ p2 _ h; exact Sigma.ext (congrArg Sigma.snd h) (heq_of_eq (congrArg Sigma.fst h))
      · intro p hp
        simp only [mem_sigma, mem_univ, mem_erase, true_and, and_true] at hp
        exact ⟨⟨p.2, p.1⟩, by simp [hp.symm], rfl⟩
      · intro p _
        dsimp only
        rw [normSqC_mul_sqrt_eq_norm_cube, normSqC_mul_sqrt_eq_norm_cube, norm_sub_rev (q p.2) (q p.1),
          mul_comm (m p.2) (m p.1), ← smul_neg, neg_sub]
    apply Complex.ext
    · have hr := congrArg Complex.re hswap; rw [Complex.neg_re] at hr; simp only [Complex.zero_re]; linarith only [hr]
    · have hi := congrArg Complex.im hswap; rw [Complex.neg_im] at hi; simp only [Complex.zero_im]; linarith only [hi]
  have h2 : ∑ i : Fin 4, (m i * (potU m q / momI m q)) • (q i - centreOfMass m q) = 0 := by
    have hpull : ∑ i : Fin 4, (m i * (potU m q / momI m q)) • (q i - centreOfMass m q) =
        (potU m q / momI m q) • ∑ i : Fin 4, m i • (q i - centreOfMass m q) := by
      rw [smul_sum]
      refine sum_congr rfl fun i _ => by rw [smul_smul]; congr 1; ring
    rw [hpull]
    have hcm : ∑ i : Fin 4, m i • (q i - centreOfMass m q) = 0 := by
      simp_rw [smul_sub, sum_sub_distrib, ← sum_smul]
      unfold centreOfMass
      have hM : ∑ k : Fin 4, m k ≠ 0 := ne_of_gt (totMass_pos hm)
      rw [smul_smul, mul_inv_cancel₀ hM, one_smul, sub_self]
    rw [hcm, smul_zero]
  rw [h1, h2, add_zero]
lemma forceVec_torque_zero {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) (q : Fin 4 → ℂ) :
    ∑ i : Fin 4, cross (q i) (forceVec m q i) = 0 := by
  have hcross_sum : ∀ (s : Finset (Fin 4)) (f : Fin 4 → ℂ) (u : ℂ),
      cross u (∑ j ∈ s, f j) = ∑ j ∈ s, cross u (f j) := by
    intro s f u; induction s using Finset.induction_on with
    | empty => simp [cross]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cross_add_right, ih]
  unfold forceVec
  simp_rw [cross_add_right, sum_add_distrib, hcross_sum, cross_smul_right]
  have h1 : ∑ i : Fin 4, ∑ j ∈ univ.erase i,
      (m i * m j / (normSqC (q j - q i) * sqrt (normSqC (q j - q i)))) *
        cross (q i) (q j - q i) = 0 := by
    have hswap : ∑ i : Fin 4, ∑ j ∈ univ.erase i,
        (m i * m j / (normSqC (q j - q i) * sqrt (normSqC (q j - q i)))) *
          cross (q i) (q j - q i) =
        -(∑ i : Fin 4, ∑ j ∈ univ.erase i,
          (m i * m j / (normSqC (q j - q i) * sqrt (normSqC (q j - q i)))) *
            cross (q i) (q j - q i)) := by
      rw [Finset.sum_sigma', ← sum_neg_distrib]
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp; simp only [mem_sigma, mem_univ, mem_erase, true_and, and_true] at hp ⊢; exact hp.symm
      · intro p1 _ p2 _ h; exact Sigma.ext (congrArg Sigma.snd h) (heq_of_eq (congrArg Sigma.fst h))
      · intro p hp
        simp only [mem_sigma, mem_univ, mem_erase, true_and, and_true] at hp
        exact ⟨⟨p.2, p.1⟩, by simp [hp.symm], rfl⟩
      · intro p _
        dsimp only
        rw [normSqC_mul_sqrt_eq_norm_cube, normSqC_mul_sqrt_eq_norm_cube, norm_sub_rev (q p.2) (q p.1),
          mul_comm (m p.2) (m p.1)]
        have hcr : cross (q p.2) (q p.1 - q p.2) = -cross (q p.1) (q p.2 - q p.1) := by
          simp only [cross, Complex.sub_re, Complex.sub_im]; ring
        rw [hcr]; ring
    linarith
  have h2 : ∑ i : Fin 4, (m i * (potU m q / momI m q)) * cross (q i) (q i - centreOfMass m q) = 0 := by
    have hrew : ∀ i : Fin 4, (m i * (potU m q / momI m q)) * cross (q i) (q i - centreOfMass m q) =
        -(potU m q / momI m q) * cross (m i • q i) (centreOfMass m q) := fun i => by
      rw [cross_smul_left]
      have : cross (q i) (q i - centreOfMass m q) = -cross (q i) (centreOfMass m q) := by
        simp only [cross, Complex.sub_re, Complex.sub_im]; ring
      rw [this]; ring
    simp_rw [hrew, ← mul_sum]
    have hsum_cr : ∑ i : Fin 4, cross (m i • q i) (centreOfMass m q) =
        cross (∑ i : Fin 4, m i • q i) (centreOfMass m q) := by
      have h : ∀ (s : Finset (Fin 4)) (f : Fin 4 → ℂ) (u : ℂ),
          ∑ j ∈ s, cross (f j) u = cross (∑ j ∈ s, f j) u := by
        intro s f u; induction s using Finset.induction_on with
        | empty => simp [cross]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cross_add_left, ih]
      exact h univ _ _
    rw [hsum_cr]
    have hcm : ∑ i : Fin 4, m i • q i = totMass m • centreOfMass m q := by
      unfold centreOfMass totMass
      have hM : ∑ k : Fin 4, m k ≠ 0 := ne_of_gt (totMass_pos hm)
      rw [smul_smul, mul_inv_cancel₀ hM, one_smul]
    rw [hcm, cross_smul_left, cross_self, mul_zero, mul_zero]
  rw [h1, h2, add_zero]
lemma forceVec_virial_zero {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 4 → ℂ}
    (hinj : Function.Injective q) :
    ∑ i : Fin 4, dotC (q i) (forceVec m q i) = 0 := by
  have hdot_sum : ∀ (s : Finset (Fin 4)) (f : Fin 4 → ℂ) (u : ℂ),
      dotC u (∑ j ∈ s, f j) = ∑ j ∈ s, dotC u (f j) := by
    intro s f u; induction s using Finset.induction_on with
    | empty => simp [dotC]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dotC_add_right, ih]
  unfold forceVec
  simp_rw [dotC_add_right, sum_add_distrib, hdot_sum, dotC_smul_right,
    normSqC_mul_sqrt_eq_norm_cube]
  have h1 : ∑ i : Fin 4, ∑ j ∈ univ.erase i,
      (m i * m j / ‖q j - q i‖ ^ 3) * dotC (q i) (q j - q i) = -potU m q := by
    have hpair := sum_edges_eq_half_sum_offdiag
      (fun i j => m i * m j / ‖q j - q i‖)
      (fun i j => by rw [norm_sub_rev]; ring)
    rw [smul_eq_mul] at hpair
    have hsym : 2 * ∑ i : Fin 4, ∑ j ∈ univ.erase i,
        (m i * m j / ‖q j - q i‖ ^ 3) * dotC (q i) (q j - q i) =
        -(∑ i : Fin 4, ∑ j ∈ univ.erase i, m i * m j / ‖q j - q i‖) := by
      have hswap : ∑ i : Fin 4, ∑ j ∈ univ.erase i,
          (m i * m j / ‖q j - q i‖ ^ 3) * dotC (q i) (q j - q i) =
          ∑ i : Fin 4, ∑ j ∈ univ.erase i,
            (m i * m j / ‖q j - q i‖ ^ 3) * dotC (q j) (q i - q j) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp; simp only [mem_sigma, mem_univ, mem_erase, true_and, and_true] at hp ⊢; exact hp.symm
        · intro p1 _ p2 _ h; exact Sigma.ext (congrArg Sigma.snd h) (heq_of_eq (congrArg Sigma.fst h))
        · intro p hp
          simp only [mem_sigma, mem_univ, mem_erase, true_and, and_true] at hp
          exact ⟨⟨p.2, p.1⟩, by simp [hp.symm], rfl⟩
        · intro p _
          dsimp only; rw [norm_sub_rev (q p.2) (q p.1), mul_comm (m p.2) (m p.1)]
      have hadd : 2 * ∑ i : Fin 4, ∑ j ∈ univ.erase i,
          (m i * m j / ‖q j - q i‖ ^ 3) * dotC (q i) (q j - q i) =
          ∑ i : Fin 4, ∑ j ∈ univ.erase i,
            (m i * m j / ‖q j - q i‖ ^ 3) * (dotC (q i) (q j - q i) + dotC (q j) (q i - q j)) := by
        rw [two_mul]
        nth_rw 2 [hswap]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j _ => by ring
      rw [hadd, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := (mem_erase.mp hj).1.symm
      have hr : ‖q j - q i‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hij (hinj h).symm)
      have hd : dotC (q i) (q j - q i) + dotC (q j) (q i - q j) = -‖q j - q i‖ ^ 2 := by
        rw [← normSqC_eq_sq_norm]
        simp only [dotC, normSqC, Complex.sub_re, Complex.sub_im]; ring
      rw [hd]; field_simp [hr]
    have hpot : 2 * potU m q = ∑ i : Fin 4, ∑ j ∈ univ.erase i, m i * m j / ‖q j - q i‖ := hpair
    linarith only [hsym, hpot]
  have h2 : ∑ i : Fin 4, (m i * (potU m q / momI m q)) * dotC (q i) (q i - centreOfMass m q) =
      potU m q := by
    have hpull : ∑ i : Fin 4, (m i * (potU m q / momI m q)) * dotC (q i) (q i - centreOfMass m q) =
        (potU m q / momI m q) * ∑ i : Fin 4, m i * dotC (q i) (q i - centreOfMass m q) := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
    rw [hpull]
    have hI_eq : ∑ i : Fin 4, m i * dotC (q i) (q i - centreOfMass m q) = momI m q := by
      unfold momI
      have hdiff : ∑ i : Fin 4, m i * dotC (q i) (q i - centreOfMass m q) -
          ∑ i : Fin 4, m i * ‖q i - centreOfMass m q‖ ^ 2 =
          dotC (centreOfMass m q) (∑ i : Fin 4, m i • (q i - centreOfMass m q)) := by
        rw [hdot_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [dotC_smul_right, ← dotC_self]
        simp only [dotC, Complex.sub_re, Complex.sub_im]; ring
      have hcm : ∑ i : Fin 4, m i • (q i - centreOfMass m q) = 0 := by
        simp_rw [smul_sub, sum_sub_distrib, ← sum_smul]
        unfold centreOfMass
        have hM : ∑ k : Fin 4, m k ≠ 0 := ne_of_gt (totMass_pos hm)
        rw [smul_smul, mul_inv_cancel₀ hM, one_smul, sub_self]
      rw [hcm, show dotC (centreOfMass m q) 0 = 0 by simp [dotC]] at hdiff
      linarith
    rw [hI_eq, div_mul_cancel₀ _ (ne_of_gt (momI_pos hm hinj))]
  rw [h1, h2, neg_add_cancel]
lemma ccMap_eq_zero_iff {u m : Fin 4 → ℝ} (hu : u ∈ Ω) (hm : m ∈ M) :
    ccMap u m = 0 ↔ IsCentralConfiguration m (embed u) := by
  have hinj : Function.Injective (embed u) := convexInOrder_injective hu
  constructor
  · intro hz
    have h2 : forceVec m (embed u) 2 = 0 :=
      Complex.ext (congrFun hz 0) (congrFun hz 1)
    have h3 : forceVec m (embed u) 3 = 0 :=
      Complex.ext (congrFun hz 2) (congrFun hz 3)
    have htor := forceVec_torque_zero hm (embed u)
    rw [Fin.sum_univ_four, embed_zero, embed_one, h2, h3] at htor
    have h1_im : (forceVec m (embed u) 1).im = 0 := by
      simp only [cross, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
        zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add] at htor
      exact htor
    have hvir := forceVec_virial_zero hm hinj
    rw [Fin.sum_univ_four, embed_zero, embed_one, h2, h3] at hvir
    have h1_re : (forceVec m (embed u) 1).re = 0 := by
      simp only [dotC, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
        zero_mul, one_mul, mul_zero, add_zero, zero_add] at hvir
      exact hvir
    have h1 : forceVec m (embed u) 1 = 0 := Complex.ext h1_re h1_im
    have hsum := forceVec_sum_zero hm (embed u)
    rw [Fin.sum_univ_four, h1, h2, h3, add_zero, add_zero, add_zero] at hsum
    have hall : ∀ i : Fin 4, forceVec m (embed u) i = 0 := fun i => by
      rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
      · exact hsum
      · exact h1
      · exact h2
      · exact h3
    refine ⟨hinj, -(potU m (embed u) / momI m (embed u)), fun i => ?_⟩
    have hi := hall i
    unfold forceVec at hi
    simp_rw [normSqC_mul_sqrt_eq_norm_cube] at hi
    have hpull : ∑ j ∈ univ.erase i, (m i * m j / ‖embed u j - embed u i‖ ^ 3) • (embed u j - embed u i) =
        m i • ∑ j ∈ univ.erase i, (m j / ‖embed u j - embed u i‖ ^ 3) • (embed u j - embed u i) := by
      rw [smul_sum]
      refine sum_congr rfl fun j _ => by rw [smul_smul]; congr 1; ring
    rw [hpull, mul_smul, ← smul_add] at hi
    have h0 := (smul_eq_zero.mp hi).resolve_left (ne_of_gt (hm i))
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
  · intro hcc
    rcases hcc with ⟨hinj', l, heq⟩
    have hl := cc_multiplier_eq hm hinj' heq
    have hall : ∀ i : Fin 4, forceVec m (embed u) i = 0 := by
      intro i
      unfold forceVec
      simp_rw [normSqC_mul_sqrt_eq_norm_cube]
      have hpull : ∑ j ∈ univ.erase i, (m i * m j / ‖embed u j - embed u i‖ ^ 3) • (embed u j - embed u i) =
          m i • ∑ j ∈ univ.erase i, (m j / ‖embed u j - embed u i‖ ^ 3) • (embed u j - embed u i) := by
        rw [smul_sum]
        refine sum_congr rfl fun j _ => by rw [smul_smul]; congr 1; ring
      rw [hpull, heq i, hl, smul_smul, ← add_smul]
      have : m i * -(potU m (embed u) / momI m (embed u)) + m i * (potU m (embed u) / momI m (embed u)) = 0 := by
        ring
      rw [this, zero_smul]
    funext k
    rcases fin4_eq_cases k with rfl | rfl | rfl | rfl <;>
      simp [ccMap, hall 2, hall 3]
lemma contDiffAt_embed_re (i : Fin 4) (p₀ : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    ContDiffAt ℝ 1 (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (embed p.1 i).re) p₀ := by
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact (contDiff_apply ℝ ℝ 0).contDiffAt.comp p₀ contDiffAt_fst
  · exact (contDiff_apply ℝ ℝ 2).contDiffAt.comp p₀ contDiffAt_fst
lemma contDiffAt_embed_im (i : Fin 4) (p₀ : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    ContDiffAt ℝ 1 (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (embed p.1 i).im) p₀ := by
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact (contDiff_apply ℝ ℝ 1).contDiffAt.comp p₀ contDiffAt_fst
  · exact (contDiff_apply ℝ ℝ 3).contDiffAt.comp p₀ contDiffAt_fst
lemma contDiffAt_mass (i : Fin 4) (p₀ : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    ContDiffAt ℝ 1 (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => p.2 i) p₀ :=
  (contDiff_apply ℝ ℝ i).contDiffAt.comp p₀ contDiffAt_snd
lemma contDiffAt_normSqC_diff {u₀ m₀ : Fin 4 → ℝ} (i j : Fin 4) :
    ContDiffAt ℝ 1 (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => normSqC (embed p.1 j - embed p.1 i)) (u₀, m₀) := by
  have hre := (contDiffAt_embed_re j (u₀, m₀)).sub (contDiffAt_embed_re i (u₀, m₀))
  have him := (contDiffAt_embed_im j (u₀, m₀)).sub (contDiffAt_embed_im i (u₀, m₀))
  exact (hre.pow 2).add (him.pow 2)
lemma contDiffAt_ccMap {u₀ m₀ : Fin 4 → ℝ} (hu₀ : u₀ ∈ Ω) (hm₀ : m₀ ∈ M) :
    ContDiffAt ℝ 1 (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => ccMap p.1 p.2) (u₀, m₀) := by
  have hinj : Function.Injective (embed u₀) := convexInOrder_injective hu₀
  have hnsq_ne : ∀ i j : Fin 4, i ≠ j → normSqC (embed u₀ j - embed u₀ i) ≠ 0 := by
    intro i j hij
    rw [normSqC_eq_sq_norm]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hij (hinj h).symm))
  have hsqrt_cd : ∀ i j : Fin 4, i ≠ j →
      ContDiffAt ℝ 1 (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
        sqrt (normSqC (embed p.1 j - embed p.1 i))) (u₀, m₀) := fun i j hij =>
    (contDiffAt_normSqC_diff i j).sqrt (hnsq_ne i j hij)
  have htot_cd : ContDiffAt ℝ 1 (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => totMass p.2) (u₀, m₀) :=
    ContDiffAt.sum fun i _ => contDiffAt_mass i (u₀, m₀)
  have htot_ne : totMass m₀ ≠ 0 := ne_of_gt (totMass_pos hm₀)
  have hcm_re_cd : ContDiffAt ℝ 1
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (centreOfMass p.2 (embed p.1)).re) (u₀, m₀) := by
    have heq : (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (centreOfMass p.2 (embed p.1)).re) =
        fun p => (∑ k : Fin 4, p.2 k * (embed p.1 k).re) / totMass p.2 := by
      funext p; unfold centreOfMass totMass
      simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.re_sum, div_eq_inv_mul]
    rw [heq]
    exact (ContDiffAt.sum fun k _ => (contDiffAt_mass k _).mul (contDiffAt_embed_re k _)).div
      htot_cd htot_ne
  have hcm_im_cd : ContDiffAt ℝ 1
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (centreOfMass p.2 (embed p.1)).im) (u₀, m₀) := by
    have heq : (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (centreOfMass p.2 (embed p.1)).im) =
        fun p => (∑ k : Fin 4, p.2 k * (embed p.1 k).im) / totMass p.2 := by
      funext p; unfold centreOfMass totMass
      simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.im_sum, div_eq_inv_mul]
    rw [heq]
    exact (ContDiffAt.sum fun k _ => (contDiffAt_mass k _).mul (contDiffAt_embed_im k _)).div
      htot_cd htot_ne
  have hU_cd : ContDiffAt ℝ 1 (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => potU p.2 (embed p.1)) (u₀, m₀) := by
    have heq : (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => potU p.2 (embed p.1)) =
        fun p => ∑ e : Fin 6, p.2 (eFst e) * p.2 (eSnd e) /
          sqrt (normSqC (embed p.1 (eSnd e) - embed p.1 (eFst e))) := by
      funext p; unfold potU
      refine sum_congr rfl fun e _ => ?_
      rw [normSqC_eq_sq_norm, Real.sqrt_sq (norm_nonneg _)]
    rw [heq]
    refine ContDiffAt.sum fun e _ => ?_
    refine ((contDiffAt_mass (eFst e) _).mul (contDiffAt_mass (eSnd e) _)).div
      (hsqrt_cd (eFst e) (eSnd e) (eFst_ne_eSnd e)) ?_
    exact ne_of_gt (Real.sqrt_pos.mpr (by rw [normSqC_eq_sq_norm]; exact sq_pos_of_pos (rEdge_pos_of_inj hinj e)))
  have hI_cd : ContDiffAt ℝ 1 (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => momI p.2 (embed p.1)) (u₀, m₀) := by
    have heq : (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => momI p.2 (embed p.1)) =
        fun p => ∑ i : Fin 4, p.2 i * (((embed p.1 i).re - (centreOfMass p.2 (embed p.1)).re) ^ 2 +
          ((embed p.1 i).im - (centreOfMass p.2 (embed p.1)).im) ^ 2) := by
      funext p; unfold momI
      refine sum_congr rfl fun i _ => ?_
      rw [← normSqC_eq_sq_norm]; rfl
    rw [heq]
    refine ContDiffAt.sum fun i _ => (contDiffAt_mass i _).mul ?_
    exact (((contDiffAt_embed_re i _).sub hcm_re_cd).pow 2).add
      (((contDiffAt_embed_im i _).sub hcm_im_cd).pow 2)
  have hlam_cd : ContDiffAt ℝ 1
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => potU p.2 (embed p.1) / momI p.2 (embed p.1)) (u₀, m₀) :=
    hU_cd.div hI_cd (ne_of_gt (momI_pos hm₀ hinj))
  have hF_re : ∀ i : Fin 4, ContDiffAt ℝ 1
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (forceVec p.2 (embed p.1) i).re) (u₀, m₀) := by
    intro i
    have heq : (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (forceVec p.2 (embed p.1) i).re) =
        fun p => ∑ j ∈ univ.erase i,
          (p.2 i * p.2 j / (normSqC (embed p.1 j - embed p.1 i) *
            sqrt (normSqC (embed p.1 j - embed p.1 i)))) *
            ((embed p.1 j).re - (embed p.1 i).re) +
          (p.2 i * (potU p.2 (embed p.1) / momI p.2 (embed p.1))) *
            ((embed p.1 i).re - (centreOfMass p.2 (embed p.1)).re) := by
      funext p; unfold forceVec
      simp only [Complex.add_re, Complex.re_sum, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
    rw [heq]
    refine ContDiffAt.add ?_ ?_
    · refine ContDiffAt.sum fun j hj => ?_
      have hij : i ≠ j := (mem_erase.mp hj).1.symm
      have hden_ne : normSqC (embed u₀ j - embed u₀ i) *
          sqrt (normSqC (embed u₀ j - embed u₀ i)) ≠ 0 := by
        rw [normSqC_mul_sqrt_eq_norm_cube]
        exact pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hij (hinj h).symm))
      exact (((contDiffAt_mass i _).mul (contDiffAt_mass j _)).div
        ((contDiffAt_normSqC_diff i j).mul (hsqrt_cd i j hij)) hden_ne).mul
        ((contDiffAt_embed_re j _).sub (contDiffAt_embed_re i _))
    · exact ((contDiffAt_mass i _).mul hlam_cd).mul ((contDiffAt_embed_re i _).sub hcm_re_cd)
  have hF_im : ∀ i : Fin 4, ContDiffAt ℝ 1
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (forceVec p.2 (embed p.1) i).im) (u₀, m₀) := by
    intro i
    have heq : (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => (forceVec p.2 (embed p.1) i).im) =
        fun p => ∑ j ∈ univ.erase i,
          (p.2 i * p.2 j / (normSqC (embed p.1 j - embed p.1 i) *
            sqrt (normSqC (embed p.1 j - embed p.1 i)))) *
            ((embed p.1 j).im - (embed p.1 i).im) +
          (p.2 i * (potU p.2 (embed p.1) / momI p.2 (embed p.1))) *
            ((embed p.1 i).im - (centreOfMass p.2 (embed p.1)).im) := by
      funext p; unfold forceVec
      simp only [Complex.add_im, Complex.im_sum, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.sub_im]
    rw [heq]
    refine ContDiffAt.add ?_ ?_
    · refine ContDiffAt.sum fun j hj => ?_
      have hij : i ≠ j := (mem_erase.mp hj).1.symm
      have hden_ne : normSqC (embed u₀ j - embed u₀ i) *
          sqrt (normSqC (embed u₀ j - embed u₀ i)) ≠ 0 := by
        rw [normSqC_mul_sqrt_eq_norm_cube]
        exact pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hij (hinj h).symm))
      exact (((contDiffAt_mass i _).mul (contDiffAt_mass j _)).div
        ((contDiffAt_normSqC_diff i j).mul (hsqrt_cd i j hij)) hden_ne).mul
        ((contDiffAt_embed_im j _).sub (contDiffAt_embed_im i _))
    · exact ((contDiffAt_mass i _).mul hlam_cd).mul ((contDiffAt_embed_im i _).sub hcm_im_cd)
  rw [contDiffAt_pi]
  intro k
  rcases fin4_eq_cases k with rfl | rfl | rfl | rfl
  · exact hF_re 2
  · exact hF_im 2
  · exact hF_re 3
  · exact hF_im 3
lemma ccMap_dirDeriv_pairing {u₀ m₀ : Fin 4 → ℝ} (hu₀ : u₀ ∈ Ω) (hm₀ : m₀ ∈ M)
    (h0 : ccMap u₀ m₀ = 0) (h : Fin 4 → ℝ) :
    ∃ d : Fin 4 → ℝ,
      HasDerivAt (fun t : ℝ => ccMap (u₀ + t • h) m₀) d 0 ∧
      ∑ k : Fin 4, h k * d k =
        quadQ m₀ (embed u₀) (embedLin h) -
          (3 * potU m₀ (embed u₀) / momI m₀ (embed u₀) ^ 2) *
            (∑ i : Fin 4, m₀ i * dotC (embed u₀ i - centreOfMass m₀ (embed u₀)) (embedLin h i)) ^ 2 := by
  have hcc : IsCentralConfiguration m₀ (embed u₀) := (ccMap_eq_zero_iff hu₀ hm₀).mp h0
  set q := embed u₀
  set v := embedLin h
  set c := centreOfMass m₀ q
  set cv := centreOfMass m₀ v
  set U := potU m₀ q
  set I := momI m₀ q
  set S_mv := ∑ k : Fin 4, m₀ k * dotC (q k - c) (v k)
  have hinj : Function.Injective q := hcc.1
  have hI_pos : 0 < I := momI_pos hm₀ hinj
  have hI_ne : I ≠ 0 := ne_of_gt hI_pos
  have hM_ne : totMass m₀ ≠ 0 := ne_of_gt (totMass_pos hm₀)
  have hq_re : ∀ i : Fin 4, HasDerivAt (fun t : ℝ => (embed (u₀ + t • h) i).re) (v i).re 0 := fun i => by
    have heq : (fun t : ℝ => (embed (u₀ + t • h) i).re) = fun t => (q i).re + t * (v i).re := by
      funext t; rw [embed_add_smul]; simp [Complex.real_smul, q, v]
    rw [heq]
    exact ((hasDerivAt_const (0 : ℝ) (q i).re).add ((hasDerivAt_id (0 : ℝ)).mul_const (v i).re)).congr_deriv (by ring)
  have hq_im : ∀ i : Fin 4, HasDerivAt (fun t : ℝ => (embed (u₀ + t • h) i).im) (v i).im 0 := fun i => by
    have heq : (fun t : ℝ => (embed (u₀ + t • h) i).im) = fun t => (q i).im + t * (v i).im := by
      funext t; rw [embed_add_smul]; simp [Complex.real_smul, q, v]
    rw [heq]
    exact ((hasDerivAt_const (0 : ℝ) (q i).im).add ((hasDerivAt_id (0 : ℝ)).mul_const (v i).im)).congr_deriv (by ring)
  have hcm_re : HasDerivAt (fun t : ℝ => (centreOfMass m₀ (embed (u₀ + t • h))).re) cv.re 0 := by
    have heq : (fun t : ℝ => (centreOfMass m₀ (embed (u₀ + t • h))).re) =
        fun t => c.re + t * cv.re := by
      funext t; unfold c cv centreOfMass
      simp only [embed_add_smul, smul_add, sum_add_distrib, Complex.add_re,
        Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.re_sum]
      have hpull : ∑ x : Fin 4, m₀ x * (t * (embedLin h x).re) = t * ∑ x : Fin 4, m₀ x * (embedLin h x).re := by
        rw [mul_sum]; refine sum_congr rfl fun x _ => by ring
      rw [hpull]; dsimp only [q, v]; ring
    rw [heq]
    exact ((hasDerivAt_const (0 : ℝ) c.re).add ((hasDerivAt_id (0 : ℝ)).mul_const cv.re)).congr_deriv (by ring)
  have hcm_im : HasDerivAt (fun t : ℝ => (centreOfMass m₀ (embed (u₀ + t • h))).im) cv.im 0 := by
    have heq : (fun t : ℝ => (centreOfMass m₀ (embed (u₀ + t • h))).im) =
        fun t => c.im + t * cv.im := by
      funext t; unfold c cv centreOfMass
      simp only [embed_add_smul, smul_add, sum_add_distrib, Complex.add_im,
        Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.im_sum]
      have hpull : ∑ x : Fin 4, m₀ x * (t * (embedLin h x).im) = t * ∑ x : Fin 4, m₀ x * (embedLin h x).im := by
        rw [mul_sum]; refine sum_congr rfl fun x _ => by ring
      rw [hpull]; dsimp only [q, v]; ring
    rw [heq]
    exact ((hasDerivAt_const (0 : ℝ) c.im).add ((hasDerivAt_id (0 : ℝ)).mul_const cv.im)).congr_deriv (by ring)
  have hnsq_d : ∀ i j : Fin 4,
      HasDerivAt (fun t : ℝ => normSqC (embed (u₀ + t • h) j - embed (u₀ + t • h) i))
        (2 * dotC (q j - q i) (v j - v i)) 0 := by
    intro i j
    have heq : (fun t : ℝ => normSqC (embed (u₀ + t • h) j - embed (u₀ + t • h) i)) =
        fun t => normSqC (q j - q i) + 2 * t * dotC (q j - q i) (v j - v i) +
          t ^ 2 * normSqC (v j - v i) := by
      funext t
      simp only [embed_add_smul, normSqC, dotC, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, q, v]
      ring
    rw [heq]
    have h1 := ((hasDerivAt_const (0 : ℝ) (normSqC (q j - q i))).add
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (dotC (q j - q i) (v j - v i)))).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (normSqC (v j - v i)))
    exact h1.congr_deriv (by simp only [id_eq]; ring)
  have hsqrt_d : ∀ i j : Fin 4, i ≠ j →
      HasDerivAt (fun t : ℝ => sqrt (normSqC (embed (u₀ + t • h) j - embed (u₀ + t • h) i)))
        (dotC (q j - q i) (v j - v i) / ‖q j - q i‖) 0 := by
    intro i j hij
    have hr_pos : 0 < ‖q j - q i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hij (hinj h).symm)
    have hnsq_pos : normSqC (embed (u₀ + (0 : ℝ) • h) j - embed (u₀ + (0 : ℝ) • h) i) ≠ 0 := by
      rw [zero_smul, add_zero, normSqC_eq_sq_norm]; exact pow_ne_zero 2 (ne_of_gt hr_pos)
    have hs := (hnsq_d i j).sqrt hnsq_pos
    refine hs.congr_deriv ?_
    rw [zero_smul, add_zero, normSqC_eq_sq_norm, Real.sqrt_sq hr_pos.le]
    field_simp [ne_of_gt hr_pos]
  have hinv_cube_d : ∀ i j : Fin 4, i ≠ j →
      HasDerivAt (fun t : ℝ => (normSqC (embed (u₀ + t • h) j - embed (u₀ + t • h) i) *
        sqrt (normSqC (embed (u₀ + t • h) j - embed (u₀ + t • h) i)))⁻¹)
        (-3 * dotC (q j - q i) (v j - v i) / ‖q j - q i‖ ^ 5) 0 := by
    intro i j hij
    have hr_pos : 0 < ‖q j - q i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hij (hinj h).symm)
    have hprod := (hnsq_d i j).mul (hsqrt_d i j hij)
    have hval : normSqC (embed (u₀ + (0 : ℝ) • h) j - embed (u₀ + (0 : ℝ) • h) i) *
        sqrt (normSqC (embed (u₀ + (0 : ℝ) • h) j - embed (u₀ + (0 : ℝ) • h) i)) ≠ 0 := by
      rw [zero_smul, add_zero, normSqC_mul_sqrt_eq_norm_cube]; exact pow_ne_zero 3 (ne_of_gt hr_pos)
    refine (hprod.inv hval).congr_deriv ?_
    dsimp only [Pi.mul_apply]
    rw [zero_smul, add_zero]
    change -(2 * dotC (q j - q i) (v j - v i) * sqrt (normSqC (q j - q i)) +
        normSqC (q j - q i) * (dotC (q j - q i) (v j - v i) / ‖q j - q i‖)) /
      (normSqC (q j - q i) * sqrt (normSqC (q j - q i))) ^ 2 =
      -3 * dotC (q j - q i) (v j - v i) / ‖q j - q i‖ ^ 5
    rw [normSqC_mul_sqrt_eq_norm_cube, normSqC_eq_sq_norm, Real.sqrt_sq hr_pos.le]
    field_simp [ne_of_gt hr_pos]; ring
  have hU_d : HasDerivAt (fun t : ℝ => potU m₀ (embed (u₀ + t • h))) (-(U / I) * S_mv) 0 := by
    have heq : (fun t : ℝ => potU m₀ (embed (u₀ + t • h))) =
        fun t => ∑ e : Fin 6, (m₀ (eFst e) * m₀ (eSnd e)) *
          (sqrt (normSqC (embed (u₀ + t • h) (eSnd e) - embed (u₀ + t • h) (eFst e))))⁻¹ := by
      funext t; unfold potU
      refine sum_congr rfl fun e _ => ?_
      rw [normSqC_eq_sq_norm, Real.sqrt_sq (norm_nonneg _), div_eq_mul_inv]
    rw [heq]
    have hsum_d : HasDerivAt (fun t : ℝ => ∑ e : Fin 6, (m₀ (eFst e) * m₀ (eSnd e)) *
        (sqrt (normSqC (embed (u₀ + t • h) (eSnd e) - embed (u₀ + t • h) (eFst e))))⁻¹)
        (∑ e : Fin 6, -(m₀ (eFst e) * m₀ (eSnd e) / ‖q (eSnd e) - q (eFst e)‖ ^ 3) *
          dotC (q (eSnd e) - q (eFst e)) (v (eSnd e) - v (eFst e))) 0 := by
      refine HasDerivAt.fun_sum fun e _ => ?_
      have hr_pos : 0 < ‖q (eSnd e) - q (eFst e)‖ := rEdge_pos_of_inj hinj e
      have hs0 : sqrt (normSqC (embed (u₀ + (0 : ℝ) • h) (eSnd e) -
          embed (u₀ + (0 : ℝ) • h) (eFst e))) ≠ 0 := by
        rw [zero_smul, add_zero, normSqC_eq_sq_norm, Real.sqrt_sq hr_pos.le]; exact ne_of_gt hr_pos
      have hd := ((hsqrt_d (eFst e) (eSnd e) (eFst_ne_eSnd e)).inv hs0).const_mul (m₀ (eFst e) * m₀ (eSnd e))
      refine hd.congr_deriv ?_
      rw [zero_smul, add_zero, normSqC_eq_sq_norm, Real.sqrt_sq hr_pos.le]
      field_simp [ne_of_gt hr_pos]
    refine hsum_d.congr_deriv ?_
    have hpair := sum_edges_eq_half_sum_offdiag
      (fun i j => (m₀ i * m₀ j / ‖q j - q i‖ ^ 3) * dotC (q j - q i) (v j - v i))
      (fun i j => by
        rw [norm_sub_rev]
        have : dotC (q i - q j) (v i - v j) = dotC (q j - q i) (v j - v i) := by
          simp only [dotC, Complex.sub_re, Complex.sub_im]; ring
        rw [this]; ring)
    rw [smul_eq_mul] at hpair
    have hcc_eq : ∑ i : Fin 4, ∑ j ∈ univ.erase i,
        (m₀ i * m₀ j / ‖q j - q i‖ ^ 3) * dotC (q j - q i) (v i) = -(U / I) * S_mv := by
      rcases hcc with ⟨hinj', l, heq_cc⟩
      have hl := cc_multiplier_eq hm₀ hinj' heq_cc
      have hdot_sum : ∀ (s : Finset (Fin 4)) (f : Fin 4 → ℂ) (u : ℂ),
          dotC (∑ j ∈ s, f j) u = ∑ j ∈ s, dotC (f j) u := by
        intro s f u; induction s using Finset.induction_on with
        | empty => simp [dotC]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dotC_add_left, ih]
      have hterm : ∀ i : Fin 4, ∑ j ∈ univ.erase i,
          (m₀ i * m₀ j / ‖q j - q i‖ ^ 3) * dotC (q j - q i) (v i) =
          -(U / I) * (m₀ i * dotC (q i - c) (v i)) := by
        intro i
        have hi := congrArg (fun z => m₀ i * dotC z (v i)) (heq_cc i)
        rw [hdot_sum, mul_sum, hl, dotC_smul_left] at hi
        rw [show -(U / I) * (m₀ i * dotC (q i - c) (v i)) =
          m₀ i * (-(potU m₀ q / momI m₀ q) * dotC (q i - centreOfMass m₀ q) (v i)) by
            dsimp only [U, I, c]; ring, ← hi]
        refine sum_congr rfl fun j _ => by rw [dotC_smul_left]; ring
      simp_rw [hterm, ← mul_sum]; rfl
    have hsplit : ∑ i : Fin 4, ∑ j ∈ univ.erase i,
        (m₀ i * m₀ j / ‖q j - q i‖ ^ 3) * dotC (q j - q i) (v j - v i) =
        -2 * ∑ i : Fin 4, ∑ j ∈ univ.erase i,
          (m₀ i * m₀ j / ‖q j - q i‖ ^ 3) * dotC (q j - q i) (v i) := by
      have h1 : ∀ i j : Fin 4, (m₀ i * m₀ j / ‖q j - q i‖ ^ 3) * dotC (q j - q i) (v j - v i) =
          (m₀ i * m₀ j / ‖q j - q i‖ ^ 3) * dotC (q j - q i) (v j) -
          (m₀ i * m₀ j / ‖q j - q i‖ ^ 3) * dotC (q j - q i) (v i) := fun i j => by
        rw [dotC_sub_right]; ring
      simp_rw [h1, sum_sub_distrib]
      have hswap : ∑ i : Fin 4, ∑ j ∈ univ.erase i,
          (m₀ i * m₀ j / ‖q j - q i‖ ^ 3) * dotC (q j - q i) (v j) =
          -∑ i : Fin 4, ∑ j ∈ univ.erase i,
            (m₀ i * m₀ j / ‖q j - q i‖ ^ 3) * dotC (q j - q i) (v i) := by
        rw [Finset.sum_sigma', Finset.sum_sigma', ← sum_neg_distrib]
        refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp; simp only [mem_sigma, mem_univ, mem_erase, true_and, and_true] at hp ⊢; exact hp.symm
        · intro p1 _ p2 _ h; exact Sigma.ext (congrArg Sigma.snd h) (heq_of_eq (congrArg Sigma.fst h))
        · intro p hp
          simp only [mem_sigma, mem_univ, mem_erase, true_and, and_true] at hp
          exact ⟨⟨p.2, p.1⟩, by simp [hp.symm], rfl⟩
        · intro p _
          dsimp only; rw [norm_sub_rev (q p.2) (q p.1), mul_comm (m₀ p.2) (m₀ p.1)]
          have : dotC (q p.1 - q p.2) (v p.2) = -dotC (q p.2 - q p.1) (v p.2) := by
            simp only [dotC, Complex.sub_re, Complex.sub_im]; ring
          rw [this]; ring
      rw [hswap]; ring
    have hneg_sum : ∑ e : Fin 6, -(m₀ (eFst e) * m₀ (eSnd e) / ‖q (eSnd e) - q (eFst e)‖ ^ 3) *
        dotC (q (eSnd e) - q (eFst e)) (v (eSnd e) - v (eFst e)) =
        -∑ e : Fin 6, (m₀ (eFst e) * m₀ (eSnd e) / ‖q (eSnd e) - q (eFst e)‖ ^ 3) *
          dotC (q (eSnd e) - q (eFst e)) (v (eSnd e) - v (eFst e)) := by
      rw [← sum_neg_distrib]; refine sum_congr rfl fun e _ => by ring
    rw [hneg_sum]; linarith
  have hI_d : HasDerivAt (fun t : ℝ => momI m₀ (embed (u₀ + t • h))) (2 * S_mv) 0 := by
    have heq : (fun t : ℝ => momI m₀ (embed (u₀ + t • h))) =
        fun t => I + 2 * t * S_mv + t ^ 2 * momI m₀ v := by
      funext t; unfold I momI S_mv
      have hsub : ∀ i : Fin 4, embed (u₀ + t • h) i - centreOfMass m₀ (embed (u₀ + t • h)) =
          (q i - c) + t • (v i - cv) := fun i => by
        rw [embed_add_smul]
        have hcm : centreOfMass m₀ (embed (u₀ + t • h)) = c + t • cv := by
          unfold c cv centreOfMass
          simp_rw [embed_add_smul, smul_add, sum_add_distrib, smul_add]
          congr 1
          simp_rw [smul_comm (m₀ _) t]
          rw [← smul_sum, smul_comm]
        rw [hcm]; simp only [smul_sub]; ring
      have hterm : ∀ i : Fin 4, m₀ i * ‖embed (u₀ + t • h) i - centreOfMass m₀ (embed (u₀ + t • h))‖ ^ 2 =
          m₀ i * ‖q i - c‖ ^ 2 + 2 * t * (m₀ i * dotC (q i - c) (v i - cv)) +
          t ^ 2 * (m₀ i * ‖v i - cv‖ ^ 2) := fun i => by
        rw [hsub i, ← normSqC_eq_sq_norm, ← normSqC_eq_sq_norm, ← normSqC_eq_sq_norm]
        simp only [normSqC, dotC, Complex.add_re, Complex.add_im, Complex.real_smul,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, add_zero]
        ring
      simp_rw [hterm, sum_add_distrib, ← mul_sum]
      have hcv0 : ∑ i : Fin 4, m₀ i * dotC (q i - c) (v i - cv) = ∑ i : Fin 4, m₀ i * dotC (q i - c) (v i) := by
        have h1 : ∀ i : Fin 4, m₀ i * dotC (q i - c) (v i - cv) =
            m₀ i * dotC (q i - c) (v i) - dotC (m₀ i • (q i - c)) cv := fun i => by
          rw [dotC_sub_right, dotC_smul_left]; ring
        simp_rw [h1, sum_sub_distrib]
        have hdot_sum : ∀ (s : Finset (Fin 4)) (f : Fin 4 → ℂ) (u : ℂ),
            ∑ j ∈ s, dotC (f j) u = dotC (∑ j ∈ s, f j) u := by
          intro s f u; induction s using Finset.induction_on with
          | empty => simp [dotC]
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dotC_add_left, ih]
        rw [hdot_sum]
        have hcm0 : ∑ i : Fin 4, m₀ i • (q i - c) = 0 := by
          simp_rw [smul_sub, sum_sub_distrib, ← sum_smul]
          unfold c centreOfMass
          have hM : ∑ k : Fin 4, m₀ k ≠ 0 := hM_ne
          rw [smul_smul, mul_inv_cancel₀ hM, one_smul, sub_self]
        rw [hcm0, show dotC 0 cv = 0 by simp [dotC], sub_zero]
      rw [hcv0]
    rw [heq]
    have h1 := ((hasDerivAt_const (0 : ℝ) I).add (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const S_mv)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (momI m₀ v))
    exact h1.congr_deriv (by simp only [id_eq]; ring)
  have hlam_d : HasDerivAt (fun t : ℝ => potU m₀ (embed (u₀ + t • h)) / momI m₀ (embed (u₀ + t • h)))
      (-(3 * U / I ^ 2) * S_mv) 0 := by
    have hdiv := hU_d.div hI_d (by rw [zero_smul, add_zero]; exact hI_ne)
    refine hdiv.congr_deriv ?_
    rw [zero_smul, add_zero]
    change (-(U / I) * S_mv * I - U * (2 * S_mv)) / I ^ 2 = -(3 * U / I ^ 2) * S_mv
    field_simp [hI_ne]; ring
  let dForce : Fin 4 → ℂ := fun i =>
    ∑ j ∈ univ.erase i, (m₀ i * m₀ j) •
      ((1 / ‖q j - q i‖ ^ 3) • (v j - v i) -
        (3 * dotC (q j - q i) (v j - v i) / ‖q j - q i‖ ^ 5) • (q j - q i)) +
    (m₀ i * (U / I)) • (v i - cv) -
    (m₀ i * ((3 * U / I ^ 2) * S_mv)) • (q i - c)
  have hdForce_re : ∀ i : Fin 4,
      HasDerivAt (fun t : ℝ => (forceVec m₀ (embed (u₀ + t • h)) i).re) (dForce i).re 0 := by
    intro i
    have heq : (fun t : ℝ => (forceVec m₀ (embed (u₀ + t • h)) i).re) =
        fun t => ∑ j ∈ univ.erase i, (m₀ i * m₀ j) *
          ((normSqC (embed (u₀ + t • h) j - embed (u₀ + t • h) i) *
            sqrt (normSqC (embed (u₀ + t • h) j - embed (u₀ + t • h) i)))⁻¹ *
            ((embed (u₀ + t • h) j).re - (embed (u₀ + t • h) i).re)) +
          m₀ i * ((potU m₀ (embed (u₀ + t • h)) / momI m₀ (embed (u₀ + t • h))) *
            ((embed (u₀ + t • h) i).re - (centreOfMass m₀ (embed (u₀ + t • h))).re)) := by
      funext t; unfold forceVec
      simp only [Complex.add_re, Complex.re_sum, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
      congr 1
      · refine sum_congr rfl fun j _ => by ring
      · ring
    rw [heq]
    have hsum_d : HasDerivAt (fun (t : ℝ) => ∑ j ∈ univ.erase i, (m₀ i * m₀ j) *
        ((normSqC (embed (u₀ + t • h) j - embed (u₀ + t • h) i) *
          sqrt (normSqC (embed (u₀ + t • h) j - embed (u₀ + t • h) i)))⁻¹ *
          ((embed (u₀ + t • h) j).re - (embed (u₀ + t • h) i).re)))
        (∑ j ∈ univ.erase i, (m₀ i * m₀ j) *
          ((1 / ‖q j - q i‖ ^ 3) * ((v j).re - (v i).re) -
            (3 * dotC (q j - q i) (v j - v i) / ‖q j - q i‖ ^ 5) * ((q j).re - (q i).re))) 0 := by
      refine HasDerivAt.fun_sum fun j hj => ?_
      have hij : i ≠ j := (mem_erase.mp hj).1.symm
      have hd := ((hinv_cube_d i j hij).mul ((hq_re j).sub (hq_re i))).const_mul (m₀ i * m₀ j)
      refine hd.congr_deriv ?_
      dsimp only [Pi.sub_apply]
      rw [zero_smul, add_zero, normSqC_mul_sqrt_eq_norm_cube]; dsimp only [q]; ring
    have hsec_d : HasDerivAt (fun (t : ℝ) => m₀ i *
        ((potU m₀ (embed (u₀ + t • h)) / momI m₀ (embed (u₀ + t • h))) *
          ((embed (u₀ + t • h) i).re - (centreOfMass m₀ (embed (u₀ + t • h))).re)))
        ((m₀ i * (U / I)) * ((v i).re - cv.re) - (m₀ i * ((3 * U / I ^ 2) * S_mv)) * ((q i).re - c.re)) 0 := by
      have hd := (hlam_d.mul ((hq_re i).sub hcm_re)).const_mul (m₀ i)
      refine hd.congr_deriv ?_
      dsimp only [Pi.sub_apply]
      rw [zero_smul, add_zero]; dsimp only [q, c, U, I]; ring
    refine (hsum_d.add hsec_d).congr_deriv ?_
    dsimp only [dForce]
    simp only [Complex.sub_re, Complex.add_re, Complex.re_sum, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
  have hdForce_im : ∀ i : Fin 4,
      HasDerivAt (fun t : ℝ => (forceVec m₀ (embed (u₀ + t • h)) i).im) (dForce i).im 0 := by
    intro i
    have heq : (fun t : ℝ => (forceVec m₀ (embed (u₀ + t • h)) i).im) =
        fun t => ∑ j ∈ univ.erase i, (m₀ i * m₀ j) *
          ((normSqC (embed (u₀ + t • h) j - embed (u₀ + t • h) i) *
            sqrt (normSqC (embed (u₀ + t • h) j - embed (u₀ + t • h) i)))⁻¹ *
            ((embed (u₀ + t • h) j).im - (embed (u₀ + t • h) i).im)) +
          m₀ i * ((potU m₀ (embed (u₀ + t • h)) / momI m₀ (embed (u₀ + t • h))) *
            ((embed (u₀ + t • h) i).im - (centreOfMass m₀ (embed (u₀ + t • h))).im)) := by
      funext t; unfold forceVec
      simp only [Complex.add_im, Complex.im_sum, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.sub_im]
      congr 1
      · refine sum_congr rfl fun j _ => by ring
      · ring
    rw [heq]
    have hsum_d : HasDerivAt (fun (t : ℝ) => ∑ j ∈ univ.erase i, (m₀ i * m₀ j) *
        ((normSqC (embed (u₀ + t • h) j - embed (u₀ + t • h) i) *
          sqrt (normSqC (embed (u₀ + t • h) j - embed (u₀ + t • h) i)))⁻¹ *
          ((embed (u₀ + t • h) j).im - (embed (u₀ + t • h) i).im)))
        (∑ j ∈ univ.erase i, (m₀ i * m₀ j) *
          ((1 / ‖q j - q i‖ ^ 3) * ((v j).im - (v i).im) -
            (3 * dotC (q j - q i) (v j - v i) / ‖q j - q i‖ ^ 5) * ((q j).im - (q i).im))) 0 := by
      refine HasDerivAt.fun_sum fun j hj => ?_
      have hij : i ≠ j := (mem_erase.mp hj).1.symm
      have hd := ((hinv_cube_d i j hij).mul ((hq_im j).sub (hq_im i))).const_mul (m₀ i * m₀ j)
      refine hd.congr_deriv ?_
      dsimp only [Pi.sub_apply]
      rw [zero_smul, add_zero, normSqC_mul_sqrt_eq_norm_cube]; dsimp only [q]; ring
    have hsec_d : HasDerivAt (fun (t : ℝ) => m₀ i *
        ((potU m₀ (embed (u₀ + t • h)) / momI m₀ (embed (u₀ + t • h))) *
          ((embed (u₀ + t • h) i).im - (centreOfMass m₀ (embed (u₀ + t • h))).im)))
        ((m₀ i * (U / I)) * ((v i).im - cv.im) - (m₀ i * ((3 * U / I ^ 2) * S_mv)) * ((q i).im - c.im)) 0 := by
      have hd := (hlam_d.mul ((hq_im i).sub hcm_im)).const_mul (m₀ i)
      refine hd.congr_deriv ?_
      dsimp only [Pi.sub_apply]
      rw [zero_smul, add_zero]; dsimp only [q, c, U, I]; ring
    refine (hsum_d.add hsec_d).congr_deriv ?_
    dsimp only [dForce]
    simp only [Complex.sub_im, Complex.add_im, Complex.im_sum, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; ring
  let d : Fin 4 → ℝ := fun k =>
    match k with
    | 0 => (dForce 2).re
    | 1 => (dForce 2).im
    | 2 => (dForce 3).re
    | 3 => (dForce 3).im
  refine ⟨d, ?_, ?_⟩
  · rw [hasDerivAt_pi]
    intro k
    rcases fin4_eq_cases k with rfl | rfl | rfl | rfl
    · exact hdForce_re 2
    · exact hdForce_im 2
    · exact hdForce_re 3
    · exact hdForce_im 3
  ·
    have hpair_v : ∑ k : Fin 4, h k * d k = ∑ i : Fin 4, dotC (v i) (dForce i) := by
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [d, v, embedLin_zero, embedLin_one, embedLin_two, embedLin_three, dotC,
        Complex.zero_re, Complex.zero_im, zero_mul, add_zero, zero_add]
      ring
    rw [hpair_v]
    have hdot_sum : ∀ (s : Finset (Fin 4)) (f : Fin 4 → ℂ) (u : ℂ),
        dotC u (∑ j ∈ s, f j) = ∑ j ∈ s, dotC u (f j) := by
      intro s f u; induction s using Finset.induction_on with
      | empty => simp [dotC]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dotC_add_right, ih]
    have hexp : ∑ i : Fin 4, dotC (v i) (dForce i) =
        (∑ i : Fin 4, ∑ j ∈ univ.erase i,
          (m₀ i * m₀ j) * ((1 / ‖q j - q i‖ ^ 3) * dotC (v i) (v j - v i) -
            (3 * dotC (q j - q i) (v j - v i) / ‖q j - q i‖ ^ 5) * dotC (v i) (q j - q i))) +
        (U / I) * (∑ i : Fin 4, m₀ i * dotC (v i) (v i - cv)) -
        (3 * U / I ^ 2) * S_mv ^ 2 := by
      have hterm : ∀ i : Fin 4, dotC (v i) (dForce i) =
          (∑ j ∈ univ.erase i, (m₀ i * m₀ j) * ((1 / ‖q j - q i‖ ^ 3) * dotC (v i) (v j - v i) -
            (3 * dotC (q j - q i) (v j - v i) / ‖q j - q i‖ ^ 5) * dotC (v i) (q j - q i))) +
          (U / I) * (m₀ i * dotC (v i) (v i - cv)) -
          ((3 * U / I ^ 2) * S_mv) * (m₀ i * dotC (q i - c) (v i)) := fun i => by
        dsimp only [dForce]
        rw [dotC_sub_right, dotC_add_right, hdot_sum, dotC_smul_right, dotC_smul_right, dotC_comm (v i) (q i - c)]
        congr 1
        · congr 1
          · refine sum_congr rfl fun j _ => by
              rw [dotC_smul_right, dotC_sub_right, dotC_smul_right, dotC_smul_right]
          · ring
        · ring
      simp_rw [hterm, sum_sub_distrib, sum_add_distrib, ← mul_sum]
      ring
    rw [hexp]
    have hA : ∑ i : Fin 4, ∑ j ∈ univ.erase i,
        (m₀ i * m₀ j) * ((1 / ‖q j - q i‖ ^ 3) * dotC (v i) (v j - v i) -
          (3 * dotC (q j - q i) (v j - v i) / ‖q j - q i‖ ^ 5) * dotC (v i) (q j - q i)) =
        quadK m₀ q v - ∑ e : Fin 6, m₀ (eFst e) * m₀ (eSnd e) * sEdge q (eFst e) (eSnd e) *
          ‖v (eSnd e) - v (eFst e)‖ ^ 2 := by
      have hsym : 2 * ∑ i : Fin 4, ∑ j ∈ univ.erase i,
          (m₀ i * m₀ j) * ((1 / ‖q j - q i‖ ^ 3) * dotC (v i) (v j - v i) -
            (3 * dotC (q j - q i) (v j - v i) / ‖q j - q i‖ ^ 5) * dotC (v i) (q j - q i)) =
          ∑ i : Fin 4, ∑ j ∈ univ.erase i,
            (m₀ i * m₀ j) * (3 * dotC (q j - q i) (v j - v i) ^ 2 / ‖q j - q i‖ ^ 5 -
              ‖v j - v i‖ ^ 2 / ‖q j - q i‖ ^ 3) := by
        have hswap : ∑ i : Fin 4, ∑ j ∈ univ.erase i,
            (m₀ i * m₀ j) * ((1 / ‖q j - q i‖ ^ 3) * dotC (v i) (v j - v i) -
              (3 * dotC (q j - q i) (v j - v i) / ‖q j - q i‖ ^ 5) * dotC (v i) (q j - q i)) =
            ∑ i : Fin 4, ∑ j ∈ univ.erase i,
              (m₀ i * m₀ j) * (-(1 / ‖q j - q i‖ ^ 3) * dotC (v j) (v j - v i) +
                (3 * dotC (q j - q i) (v j - v i) / ‖q j - q i‖ ^ 5) * dotC (v j) (q j - q i)) := by
          rw [Finset.sum_sigma', Finset.sum_sigma']
          refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
          · intro p hp; simp only [mem_sigma, mem_univ, mem_erase, true_and, and_true] at hp ⊢; exact hp.symm
          · intro p1 _ p2 _ h; exact Sigma.ext (congrArg Sigma.snd h) (heq_of_eq (congrArg Sigma.fst h))
          · intro p hp
            simp only [mem_sigma, mem_univ, mem_erase, true_and, and_true] at hp
            exact ⟨⟨p.2, p.1⟩, by simp [hp.symm], rfl⟩
          · intro p _
            dsimp only; rw [norm_sub_rev (q p.2) (q p.1), mul_comm (m₀ p.2) (m₀ p.1)]
            have hd1 : dotC (v p.1) (v p.2 - v p.1) = -dotC (v p.1) (v p.1 - v p.2) := by
              simp only [dotC, Complex.sub_re, Complex.sub_im]; ring
            have hd2 : dotC (q p.2 - q p.1) (v p.2 - v p.1) = dotC (q p.1 - q p.2) (v p.1 - v p.2) := by
              simp only [dotC, Complex.sub_re, Complex.sub_im]; ring
            have hd3 : dotC (v p.1) (q p.2 - q p.1) = -dotC (v p.1) (q p.1 - q p.2) := by
              simp only [dotC, Complex.sub_re, Complex.sub_im]; ring
            rw [hd1, hd2, hd3]; ring
        rw [two_mul]
        nth_rw 2 [hswap]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        have hv2 : dotC (v j) (v j - v i) - dotC (v i) (v j - v i) = ‖v j - v i‖ ^ 2 := by
          rw [← normSqC_eq_sq_norm]; simp only [dotC, normSqC, Complex.sub_re, Complex.sub_im]; ring
        have hqv : dotC (v j) (q j - q i) - dotC (v i) (q j - q i) = dotC (q j - q i) (v j - v i) := by
          simp only [dotC, Complex.sub_re, Complex.sub_im]; ring
        linear_combination (m₀ i * m₀ j) * (3 * dotC (q j - q i) (v j - v i) / ‖q j - q i‖ ^ 5) * hqv -
          (m₀ i * m₀ j / ‖q j - q i‖ ^ 3) * hv2
      have hpair := sum_edges_eq_half_sum_offdiag
        (fun i j => (m₀ i * m₀ j) * (3 * dotC (q j - q i) (v j - v i) ^ 2 / ‖q j - q i‖ ^ 5 -
          ‖v j - v i‖ ^ 2 / ‖q j - q i‖ ^ 3))
        (fun i j => by
          rw [norm_sub_rev (q i) (q j), norm_sub_rev (v i) (v j)]
          have : dotC (q i - q j) (v i - v j) = dotC (q j - q i) (v j - v i) := by
            simp only [dotC, Complex.sub_re, Complex.sub_im]; ring
          rw [this]; ring)
      rw [smul_eq_mul] at hpair
      have hedge : ∑ e : Fin 6, (m₀ (eFst e) * m₀ (eSnd e)) *
          (3 * dotC (q (eSnd e) - q (eFst e)) (v (eSnd e) - v (eFst e)) ^ 2 / ‖q (eSnd e) - q (eFst e)‖ ^ 5 -
            ‖v (eSnd e) - v (eFst e)‖ ^ 2 / ‖q (eSnd e) - q (eFst e)‖ ^ 3) =
          quadK m₀ q v - ∑ e : Fin 6, m₀ (eFst e) * m₀ (eSnd e) * sEdge q (eFst e) (eSnd e) *
            ‖v (eSnd e) - v (eFst e)‖ ^ 2 := by
        unfold quadK kappaEdge drEdge sEdge rEdge
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun e _ => ?_
        have hr : ‖q (eSnd e) - q (eFst e)‖ ≠ 0 := rEdge_ne_zero_of_inj hinj e
        field_simp [hr]
      linarith
    have hB : (U / I) * (∑ i : Fin 4, m₀ i * dotC (v i) (v i - cv)) =
        ∑ e : Fin 6, m₀ (eFst e) * m₀ (eSnd e) * lam' m₀ q * ‖v (eSnd e) - v (eFst e)‖ ^ 2 := by
      have hlag : ∑ e : Fin 6, m₀ (eFst e) * m₀ (eSnd e) * ‖v (eSnd e) - v (eFst e)‖ ^ 2 =
          totMass m₀ * ∑ i : Fin 4, m₀ i * dotC (v i) (v i - cv) := by
        have hpair := sum_edges_eq_half_sum_offdiag
          (fun i j => m₀ i * m₀ j * ‖v j - v i‖ ^ 2)
          (fun i j => by rw [norm_sub_rev]; ring)
        rw [smul_eq_mul] at hpair
        have hall : ∑ i : Fin 4, ∑ j ∈ univ.erase i, m₀ i * m₀ j * ‖v j - v i‖ ^ 2 =
            ∑ i : Fin 4, ∑ j : Fin 4, m₀ i * m₀ j * ‖v j - v i‖ ^ 2 := by
          refine sum_congr rfl fun i _ => ?_
          rw [← Finset.add_sum_erase _ _ (mem_univ i), sub_self, norm_zero, zero_pow (by norm_num),
            mul_zero, zero_add]
        rw [hall] at hpair
        have hcv_re : ∑ j : Fin 4, m₀ j * (v j).re = totMass m₀ * cv.re := by
          have hM : ∑ k : Fin 4, m₀ k ≠ 0 := hM_ne
          unfold cv centreOfMass totMass
          simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, Complex.re_sum]; field_simp [hM]
        have hcv_im : ∑ j : Fin 4, m₀ j * (v j).im = totMass m₀ * cv.im := by
          have hM : ∑ k : Fin 4, m₀ k ≠ 0 := hM_ne
          unfold cv centreOfMass totMass
          simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero, Complex.im_sum]; field_simp [hM]
        have hexp2 : ∑ i : Fin 4, ∑ j : Fin 4, m₀ i * m₀ j * ‖v j - v i‖ ^ 2 =
            2 * totMass m₀ * ∑ i : Fin 4, m₀ i * dotC (v i) (v i - cv) := by
          have h1 : ∀ i j : Fin 4, m₀ i * m₀ j * ‖v j - v i‖ ^ 2 =
              (m₀ i * ‖v i‖ ^ 2) * m₀ j + m₀ i * (m₀ j * ‖v j‖ ^ 2) -
              2 * ((m₀ i * (v i).re) * (m₀ j * (v j).re)) -
              2 * ((m₀ i * (v i).im) * (m₀ j * (v j).im)) := fun i j => by
            rw [norm_sub_sq_eq]; unfold dotC; ring
          simp only [h1, sum_sub_distrib, sum_add_distrib,
            ← mul_sum, ← sum_mul, hcv_re, hcv_im]
          have hM : ∑ i : Fin 4, m₀ i = totMass m₀ := rfl
          rw [hM]
          have h2 : ∑ i : Fin 4, m₀ i * dotC (v i) (v i - cv) =
              ∑ i : Fin 4, m₀ i * ‖v i‖ ^ 2 - cv.re * (totMass m₀ * cv.re) - cv.im * (totMass m₀ * cv.im) := by
            rw [← hcv_re, ← hcv_im]
            have h3 : ∀ i : Fin 4, m₀ i * dotC (v i) (v i - cv) =
                m₀ i * ‖v i‖ ^ 2 - cv.re * (m₀ i * (v i).re) - cv.im * (m₀ i * (v i).im) := fun i => by
              rw [← normSqC_eq_sq_norm]; simp only [dotC, normSqC, Complex.sub_re, Complex.sub_im]; ring
            simp_rw [h3, sum_sub_distrib, ← mul_sum]
          rw [h2]; ring
        linarith
      have hpull : ∑ e : Fin 6, m₀ (eFst e) * m₀ (eSnd e) * lam' m₀ q * ‖v (eSnd e) - v (eFst e)‖ ^ 2 =
          lam' m₀ q * ∑ e : Fin 6, m₀ (eFst e) * m₀ (eSnd e) * ‖v (eSnd e) - v (eFst e)‖ ^ 2 := by
        rw [mul_sum]; refine sum_congr rfl fun e _ => by ring
      rw [hpull, hlag]; unfold lam'; dsimp only [U, I]; field_simp [hM_ne]
    rw [hA, hB]
    have hQ : quadQ m₀ q v = quadK m₀ q v -
        ∑ e : Fin 6, m₀ (eFst e) * m₀ (eSnd e) * sEdge q (eFst e) (eSnd e) * ‖v (eSnd e) - v (eFst e)‖ ^ 2 +
        ∑ e : Fin 6, m₀ (eFst e) * m₀ (eSnd e) * lam' m₀ q * ‖v (eSnd e) - v (eFst e)‖ ^ 2 := by
      unfold quadQ omegaEdge
      have hsub : ∑ e : Fin 6, m₀ (eFst e) * m₀ (eSnd e) * (sEdge q (eFst e) (eSnd e) - lam' m₀ q) *
          ‖v (eSnd e) - v (eFst e)‖ ^ 2 =
          ∑ e : Fin 6, m₀ (eFst e) * m₀ (eSnd e) * sEdge q (eFst e) (eSnd e) * ‖v (eSnd e) - v (eFst e)‖ ^ 2 -
          ∑ e : Fin 6, m₀ (eFst e) * m₀ (eSnd e) * lam' m₀ q * ‖v (eSnd e) - v (eFst e)‖ ^ 2 := by
        rw [← sum_sub_distrib]; refine sum_congr rfl fun e _ => by ring
      linarith
    linarith
lemma local_unique_solution {u₀ m₀ : Fin 4 → ℝ} (hu₀ : u₀ ∈ Ω) (hm₀ : m₀ ∈ M)
    (h0 : ccMap u₀ m₀ = 0) {W : Set (Fin 4 → ℝ)} (hW_open : IsOpen W) (hu₀_W : u₀ ∈ W) :
    ∃ (U V : Set (Fin 4 → ℝ)), IsOpen U ∧ IsOpen V ∧ u₀ ∈ U ∧ U ⊆ W ∩ Ω ∧ m₀ ∈ V ∧ V ⊆ M ∧
      ∀ m ∈ V, ∃! u ∈ U, ccMap u m = 0 := by
  let F : (Fin 4 → ℝ) × (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun p => ccMap p.1 p.2
  let Φ : (Fin 4 → ℝ) × (Fin 4 → ℝ) → (Fin 4 → ℝ) × (Fin 4 → ℝ) := fun p => (F p, p.2)
  have hF_cd : ContDiffAt ℝ 1 F (u₀, m₀) := contDiffAt_ccMap hu₀ hm₀
  have hF_strict : HasStrictFDerivAt F (fderiv ℝ F (u₀, m₀)) (u₀, m₀) :=
    hF_cd.hasStrictFDerivAt (by norm_num)
  let A : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    (fderiv ℝ F (u₀, m₀)).comp (ContinuousLinearMap.inl ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))
  let B : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    (fderiv ℝ F (u₀, m₀)).comp (ContinuousLinearMap.inr ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))
  have hA_inj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro h hAh
    by_contra hh
    obtain ⟨d, hd_deriv, hd_pair⟩ := ccMap_dirDeriv_pairing hu₀ hm₀ h0 h
    have hcurve : HasDerivAt (fun t : ℝ => (u₀ + t • h, m₀)) (h, (0 : Fin 4 → ℝ)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => u₀ + t • h) h 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const h).const_add u₀).congr_deriv (one_smul ℝ h)
      exact h1.prodMk (hasDerivAt_const (0 : ℝ) m₀)
    have hF_at : HasFDerivAt F (fderiv ℝ F (u₀, m₀)) (u₀ + (0 : ℝ) • h, m₀) := by
      rw [zero_smul, add_zero]; exact hF_strict.hasFDerivAt
    have hcomp_all := hF_at.comp_hasDerivAt 0 hcurve
    have hd_eq : d = A h := by
      funext k
      have hk1 : HasDerivAt (fun t : ℝ => ccMap (u₀ + t • h) m₀ k) (d k) 0 :=
        (hasDerivAt_pi.mp hd_deriv) k
      have hk2 : HasDerivAt (fun t : ℝ => F (u₀ + t • h, m₀) k) ((A h) k) 0 := by
        have hcomp_k := (ContinuousLinearMap.proj (R := ℝ) k).hasFDerivAt.comp_hasDerivAt 0 hcomp_all
        have hval : (ContinuousLinearMap.proj (R := ℝ) k) ((fderiv ℝ F (u₀, m₀)) (h, (0 : Fin 4 → ℝ))) = (A h) k := by
          simp [A, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
        rw [hval] at hcomp_k
        exact hcomp_k
      exact hk1.unique hk2
    rw [hd_eq, hAh] at hd_pair
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hd_pair
    have hcc : IsCentralConfiguration m₀ (embed u₀) := (ccMap_eq_zero_iff hu₀ hm₀).mp h0
    have hvne : embedLin h ≠ 0 := mt (embedLin_eq_zero_iff h).mp hh
    have hpos := convex_cc_quadQ_proj_pos hm₀ hcc hu₀ (embedLin_zero h) (embedLin_one h) hvne
    linarith
  let eA_lin : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) := LinearEquiv.ofInjectiveEndo A.toLinearMap hA_inj
  let eA : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ) := eA_lin.toContinuousLinearEquiv
  have heA_apply : ∀ h, eA h = A h := fun _ => rfl
  let eL_lin : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) ≃ₗ[ℝ] ((Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
    { toFun := fun p => (eA p.1 + B p.2, p.2)
      invFun := fun q => (eA.symm (q.1 - B q.2), q.2)
      left_inv := fun ⟨h, k⟩ => by simp
      right_inv := fun ⟨y, k⟩ => by simp
      map_add' := fun ⟨h₁, k₁⟩ ⟨h₂, k₂⟩ => by simp [add_assoc, add_left_comm, add_comm]
      map_smul' := fun c ⟨h, k⟩ => by simp }
  let eL : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) ≃L[ℝ] ((Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
    eL_lin.toContinuousLinearEquiv
  have hΦ_strict : HasStrictFDerivAt Φ (eL : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) →L[ℝ] ((Fin 4 → ℝ) × (Fin 4 → ℝ)))
      (u₀, m₀) := by
    have h1 := hF_strict.prodMk (hasStrictFDerivAt_snd (p := (u₀, m₀)))
    have hder : (eL : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) →L[ℝ] ((Fin 4 → ℝ) × (Fin 4 → ℝ))) =
        (fderiv ℝ F (u₀, m₀)).prod (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)) := by
      apply ContinuousLinearMap.ext
      rintro ⟨h, k⟩
      apply Prod.ext
      · change eA h + B k = (fderiv ℝ F (u₀, m₀)) (h, k)
        rw [heA_apply]
        change (fderiv ℝ F (u₀, m₀)) (h, (0 : Fin 4 → ℝ)) + (fderiv ℝ F (u₀, m₀)) ((0 : Fin 4 → ℝ), k) =
          (fderiv ℝ F (u₀, m₀)) (h, k)
        rw [← map_add]
        exact congrArg (fderiv ℝ F (u₀, m₀)) (Prod.ext (add_zero h) (zero_add k))
      · rfl
    rw [hder]
    exact h1
  let e := hΦ_strict.toOpenPartialHomeomorph Φ
  have hmem_src : (u₀, m₀) ∈ e.source := hΦ_strict.mem_toOpenPartialHomeomorph_source
  have hmem_tgt : ((0 : Fin 4 → ℝ), m₀) ∈ e.target := by
    have h := e.map_source hmem_src
    have hΦ0 : e (u₀, m₀) = ((0 : Fin 4 → ℝ), m₀) := by
      change Φ (u₀, m₀) = _; simp [Φ, F, h0]
    rwa [hΦ0] at h
  have hprod_open : IsOpen (e.source ∩ ((W ∩ Ω) ×ˢ M)) :=
    e.open_source.inter ((hW_open.inter isOpen_Ω).prod isOpen_M)
  have hmem_prod : (u₀, m₀) ∈ e.source ∩ ((W ∩ Ω) ×ˢ M) := ⟨hmem_src, ⟨hu₀_W, hu₀⟩, hm₀⟩
  rcases isOpen_prod_iff.mp hprod_open u₀ m₀ hmem_prod with ⟨U, V₁, hU_open, hV₁_open, hu₀_U, hm₀_V₁, hUV₁⟩
  let g : (Fin 4 → ℝ) → (Fin 4 → ℝ) × (Fin 4 → ℝ) := fun m => ((0 : Fin 4 → ℝ), m)
  have hg_cont : Continuous g := continuous_const.prodMk continuous_id
  have hV₂_open : IsOpen (g ⁻¹' e.target) := e.open_target.preimage hg_cont
  have hsymm_cont : ContinuousOn (fun m => e.symm (g m)) (g ⁻¹' e.target) :=
    e.continuousOn_symm.comp hg_cont.continuousOn (Set.mapsTo_preimage g e.target)
  have hV_open_pre : IsOpen ((g ⁻¹' e.target) ∩ (fun m => e.symm (g m)) ⁻¹' (U ×ˢ V₁)) :=
    hsymm_cont.isOpen_inter_preimage hV₂_open (hU_open.prod hV₁_open)
  let V : Set (Fin 4 → ℝ) := V₁ ∩ ((g ⁻¹' e.target) ∩ (fun m => e.symm (g m)) ⁻¹' (U ×ˢ V₁))
  have hm₀_symm : e.symm (g m₀) = (u₀, m₀) := by
    have hΦ0 : e (u₀, m₀) = g m₀ := by change Φ (u₀, m₀) = _; simp [Φ, F, g, h0]
    rw [← hΦ0, e.left_inv hmem_src]
  have hV_open : IsOpen V := hV₁_open.inter hV_open_pre
  have hm₀_V : m₀ ∈ V :=
    ⟨hm₀_V₁, hmem_tgt, by change e.symm (g m₀) ∈ U ×ˢ V₁; rw [hm₀_symm]; exact ⟨hu₀_U, hm₀_V₁⟩⟩
  have hU_sub : U ⊆ W ∩ Ω := fun u hu => (hUV₁ (Set.mk_mem_prod hu hm₀_V₁)).2.1
  have hV_sub : V ⊆ M := fun m hm => (hUV₁ (Set.mk_mem_prod hu₀_U hm.1)).2.2
  refine ⟨U, V, hU_open, hV_open, hu₀_U, hU_sub, hm₀_V, hV_sub, ?_⟩
  intro m hm
  have hgm_tgt : g m ∈ e.target := hm.2.1
  have hsymm_mem : e.symm (g m) ∈ U ×ˢ V₁ := hm.2.2
  have hright : Φ (e.symm (g m)) = g m := e.right_inv hgm_tgt
  have h2_eq : (e.symm (g m)).2 = m := congrArg Prod.snd hright
  have h1_eq : ccMap (e.symm (g m)).1 m = 0 := by
    have := congrArg Prod.fst hright
    dsimp only [Φ, F, g] at this
    rwa [h2_eq] at this
  refine ⟨(e.symm (g m)).1, ⟨hsymm_mem.1, h1_eq⟩, ?_⟩
  rintro u ⟨hu_U, hu_0⟩
  have hum_src : (u, m) ∈ e.source := (hUV₁ ⟨hu_U, hm.1⟩).1
  have hsymm_src : e.symm (g m) ∈ e.source := e.map_target hgm_tgt
  have he_eq : e (u, m) = e (e.symm (g m)) := by
    rw [e.right_inv hgm_tgt]; change Φ (u, m) = g m; simp [Φ, F, g, hu_0]
  exact congrArg Prod.fst (e.injOn hum_src hsymm_src he_eq)
lemma shub_limit {mSeq : ℕ → Fin 4 → ℝ} {m : Fin 4 → ℝ}
    (hmSeq : ∀ n i, 0 < mSeq n i) (hm : ∀ i, 0 < m i)
    (hm_lim : Tendsto mSeq atTop (𝓝 m))
    {qSeq : ℕ → Fin 4 → ℂ} {q : Fin 4 → ℂ}
    (hccSeq : ∀ n, IsCentralConfiguration (mSeq n) (qSeq n))
    (hcmSeq : ∀ n, centreOfMass (mSeq n) (qSeq n) = 0)
    (hISeq : ∀ n, momI (mSeq n) (qSeq n) = 1)
    (hq_lim : Tendsto qSeq atTop (𝓝 q)) :
    Function.Injective q ∧ IsCentralConfiguration m q := by
  have hm_i : ∀ i, Tendsto (fun n => mSeq n i) atTop (𝓝 (m i)) := fun i =>
    (continuous_apply i).continuousAt.tendsto.comp hm_lim
  have hq_i : ∀ i, Tendsto (fun n => qSeq n i) atTop (𝓝 (q i)) := fun i =>
    (continuous_apply i).continuousAt.tendsto.comp hq_lim
  have htot_lim : Tendsto (fun n => totMass (mSeq n)) atTop (𝓝 (totMass m)) :=
    tendsto_finsetSum univ fun i _ => hm_i i
  have hcm_lim : centreOfMass m q = 0 := by
    have ht : Tendsto (fun n => centreOfMass (mSeq n) (qSeq n)) atTop (𝓝 (centreOfMass m q)) := by
      unfold centreOfMass
      refine (htot_lim.inv₀ (ne_of_gt (totMass_pos hm))).smul ?_
      exact tendsto_finsetSum univ fun i _ => (hm_i i).smul (hq_i i)
    exact tendsto_nhds_unique ht (by simp only [hcmSeq]; exact tendsto_const_nhds)
  have hI_lim : momI m q = 1 := by
    have ht : Tendsto (fun n => momI (mSeq n) (qSeq n)) atTop (𝓝 (momI m q)) := by
      unfold momI
      refine tendsto_finsetSum univ fun i _ => (hm_i i).mul ?_
      have hsub : Tendsto (fun n => qSeq n i - centreOfMass (mSeq n) (qSeq n)) atTop
          (𝓝 (q i - centreOfMass m q)) := by
        rw [hcm_lim]; simp_rw [hcmSeq, sub_zero]; exact hq_i i
      exact (hsub.norm).pow 2
    exact tendsto_nhds_unique ht (by simp only [hISeq]; exact tendsto_const_nhds)
  have hinj : Function.Injective q := by
    by_contra hnot
    simp only [Function.Injective, not_forall] at hnot
    rcases hnot with ⟨i₀, j₀, hq_eq, hij₀⟩
    have hU_top : Tendsto (fun n => potU (mSeq n) (qSeq n)) atTop atTop := by
      have hdist0 : Tendsto (fun n => ‖qSeq n j₀ - qSeq n i₀‖) atTop (𝓝 0) := by
        simpa [hq_eq] using ((hq_i j₀).sub (hq_i i₀)).norm
      have hnum : Tendsto (fun n => mSeq n i₀ * mSeq n j₀) atTop (𝓝 (m i₀ * m j₀)) :=
        (hm_i i₀).mul (hm_i j₀)
      have hterm_top : Tendsto (fun n => mSeq n i₀ * mSeq n j₀ / ‖qSeq n j₀ - qSeq n i₀‖) atTop atTop := by
        refine Tendsto.pos_mul_atTop (mul_pos (hm i₀) (hm j₀)) hnum ?_
        exact Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdist0
          (Eventually.of_forall fun n => norm_pos_iff.mpr (sub_ne_zero.mpr fun h =>
            hij₀ ((hccSeq n).1 h).symm)))
      refine tendsto_atTop_mono (fun n => ?_) hterm_top
      have hex_e : ∃ e : Fin 6, (eFst e = i₀ ∧ eSnd e = j₀) ∨ (eFst e = j₀ ∧ eSnd e = i₀) := by
        fin_cases i₀ <;> fin_cases j₀
        · exact absurd rfl hij₀
        · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨4, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨3, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
        · exact absurd rfl hij₀
        · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨5, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨4, Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨1, Or.inr ⟨rfl, rfl⟩⟩
        · exact absurd rfl hij₀
        · exact ⟨2, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨3, Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨5, Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨2, Or.inr ⟨rfl, rfl⟩⟩
        · exact absurd rfl hij₀
      rcases hex_e with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hle : mSeq n (eFst e) * mSeq n (eSnd e) / ‖qSeq n (eSnd e) - qSeq n (eFst e)‖ ≤
            potU (mSeq n) (qSeq n) :=
          Finset.single_le_sum (f := fun e' => mSeq n (eFst e') * mSeq n (eSnd e') /
            ‖qSeq n (eSnd e') - qSeq n (eFst e')‖)
            (fun e' _ => div_nonneg (mul_nonneg (hmSeq n _).le (hmSeq n _).le) (norm_nonneg _)) (mem_univ e)
        rwa [h1, h2] at hle
      · have hle : mSeq n (eFst e) * mSeq n (eSnd e) / ‖qSeq n (eSnd e) - qSeq n (eFst e)‖ ≤
            potU (mSeq n) (qSeq n) :=
          Finset.single_le_sum (f := fun e' => mSeq n (eFst e') * mSeq n (eSnd e') /
            ‖qSeq n (eSnd e') - qSeq n (eFst e')‖)
            (fun e' _ => div_nonneg (mul_nonneg (hmSeq n _).le (hmSeq n _).le) (norm_nonneg _)) (mem_univ e)
        rw [h1, h2, mul_comm (mSeq n j₀), norm_sub_rev] at hle
        exact hle
    have hq_zero : ∀ k : Fin 4, q k = 0 := by
      intro k
      let Γ : Finset (Fin 4) := univ.filter fun i => q i = q k
      have hk_mem : k ∈ Γ := mem_filter.mpr ⟨mem_univ k, rfl⟩
      have hcluster_eq : ∀ n,
          (∑ i ∈ Γ, ∑ j ∈ univ \ Γ,
            (mSeq n i * mSeq n j / ‖qSeq n j - qSeq n i‖ ^ 3) • (qSeq n j - qSeq n i)) =
          -(potU (mSeq n) (qSeq n)) • (∑ i ∈ Γ, mSeq n i • qSeq n i) := by
        intro n
        rcases hccSeq n with ⟨hinj_n, l, heq_n⟩
        have hl := cc_multiplier_eq (hmSeq n) hinj_n heq_n
        have hsum_i : ∑ i ∈ Γ, ∑ j ∈ univ.erase i,
            (mSeq n i * mSeq n j / ‖qSeq n j - qSeq n i‖ ^ 3) • (qSeq n j - qSeq n i) =
            -(potU (mSeq n) (qSeq n)) • ∑ i ∈ Γ, mSeq n i • qSeq n i := by
          rw [smul_sum]
          refine sum_congr rfl fun i _ => ?_
          have hi := congrArg (fun z => mSeq n i • z) (heq_n i)
          rw [smul_sum, hl, hISeq n, div_one, hcmSeq n, sub_zero] at hi
          have hL : ∑ j ∈ univ.erase i, (mSeq n i * mSeq n j / ‖qSeq n j - qSeq n i‖ ^ 3) • (qSeq n j - qSeq n i) =
              ∑ j ∈ univ.erase i, mSeq n i • ((mSeq n j / ‖qSeq n j - qSeq n i‖ ^ 3) • (qSeq n j - qSeq n i)) :=
            sum_congr rfl fun j _ => by rw [smul_smul]; congr 1; ring
          rw [hL, hi, smul_smul, smul_smul]; congr 1; ring
        have hsplit : ∀ i ∈ Γ,
            ∑ j ∈ univ.erase i, (mSeq n i * mSeq n j / ‖qSeq n j - qSeq n i‖ ^ 3) • (qSeq n j - qSeq n i) =
            (∑ j ∈ Γ.erase i, (mSeq n i * mSeq n j / ‖qSeq n j - qSeq n i‖ ^ 3) • (qSeq n j - qSeq n i)) +
            (∑ j ∈ univ \ Γ, (mSeq n i * mSeq n j / ‖qSeq n j - qSeq n i‖ ^ 3) • (qSeq n j - qSeq n i)) := by
          intro i hi
          have hdisj : Disjoint (Γ.erase i) (univ \ Γ) :=
            Finset.disjoint_left.mpr fun j hj1 hj2 => (mem_sdiff.mp hj2).2 (mem_of_mem_erase hj1)
          have hunion : Γ.erase i ∪ (univ \ Γ) = univ.erase i := by
            ext j; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and, and_true]
            by_cases hj : j ∈ Γ
            · simp [hj]
            · simp only [hj, and_false, false_or, not_false_eq_true, true_iff]
              rintro rfl; exact hj hi
          rw [← Finset.sum_union hdisj, hunion]
        rw [sum_congr rfl hsplit, sum_add_distrib] at hsum_i
        have hint : ∑ i ∈ Γ, ∑ j ∈ Γ.erase i,
            (mSeq n i * mSeq n j / ‖qSeq n j - qSeq n i‖ ^ 3) • (qSeq n j - qSeq n i) = 0 := by
          have hswap : ∑ i ∈ Γ, ∑ j ∈ Γ.erase i,
              (mSeq n i * mSeq n j / ‖qSeq n j - qSeq n i‖ ^ 3) • (qSeq n j - qSeq n i) =
              -(∑ i ∈ Γ, ∑ j ∈ Γ.erase i,
                (mSeq n i * mSeq n j / ‖qSeq n j - qSeq n i‖ ^ 3) • (qSeq n j - qSeq n i)) := by
            rw [Finset.sum_sigma', ← sum_neg_distrib]
            refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
            · intro p hp
              simp only [mem_sigma, mem_erase] at hp ⊢
              exact ⟨hp.2.2, hp.2.1.symm, hp.1⟩
            · intro p1 _ p2 _ h; exact Sigma.ext (congrArg Sigma.snd h) (heq_of_eq (congrArg Sigma.fst h))
            · intro p hp
              simp only [mem_sigma, mem_erase] at hp
              exact ⟨⟨p.2, p.1⟩, by simp [hp.1, hp.2.1.symm, hp.2.2], rfl⟩
            · intro p _
              dsimp only; rw [norm_sub_rev (qSeq n p.2) (qSeq n p.1), mul_comm (mSeq n p.2) (mSeq n p.1),
                ← smul_neg, neg_sub]
          apply Complex.ext
          · have hr := congrArg Complex.re hswap; rw [Complex.neg_re] at hr; simp only [Complex.zero_re]; linarith only [hr]
          · have hi := congrArg Complex.im hswap; rw [Complex.neg_im] at hi; simp only [Complex.zero_im]; linarith only [hi]
        rw [hint, zero_add] at hsum_i
        exact hsum_i
      have hext_lim : Tendsto (fun n => ∑ i ∈ Γ, ∑ j ∈ univ \ Γ,
          (mSeq n i * mSeq n j / ‖qSeq n j - qSeq n i‖ ^ 3) • (qSeq n j - qSeq n i))
          atTop (𝓝 (∑ i ∈ Γ, ∑ j ∈ univ \ Γ,
            (m i * m j / ‖q j - q i‖ ^ 3) • (q j - q i))) := by
        refine tendsto_finsetSum Γ fun i hi => tendsto_finsetSum (univ \ Γ) fun j hj => ?_
        have hqi : q i = q k := (mem_filter.mp hi).2
        have hqj : q j ≠ q k := fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ j, h⟩)
        have hdiff_ne : ‖q j - q i‖ ^ 3 ≠ 0 :=
          pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (by rw [hqi]; exact hqj)))
        exact (((hm_i i).mul (hm_i j)).div ((((hq_i j).sub (hq_i i)).norm).pow 3) hdiff_ne).smul
          ((hq_i j).sub (hq_i i))
      have hinvU : Tendsto (fun n => -(potU (mSeq n) (qSeq n))⁻¹) atTop (𝓝 (0 : ℝ)) := by
        simpa using (tendsto_inv_atTop_zero.comp hU_top).neg
      have hsum_zero : Tendsto (fun n => ∑ i ∈ Γ, mSeq n i • qSeq n i) atTop (𝓝 0) := by
        have hprod := hinvU.smul hext_lim
        rw [zero_smul] at hprod
        refine hprod.congr' ?_
        filter_upwards [hU_top.eventually_gt_atTop 0] with n hUn
        rw [hcluster_eq n, smul_smul]
        have : -(potU (mSeq n) (qSeq n))⁻¹ * -(potU (mSeq n) (qSeq n)) = 1 := by
          field_simp [ne_of_gt hUn]
        rw [this, one_smul]
      have hsum_lim : Tendsto (fun n => ∑ i ∈ Γ, mSeq n i • qSeq n i) atTop
          (𝓝 ((∑ i ∈ Γ, m i) • q k)) := by
        have h1 : Tendsto (fun n => ∑ i ∈ Γ, mSeq n i • qSeq n i) atTop (𝓝 (∑ i ∈ Γ, m i • q i)) :=
          tendsto_finsetSum Γ fun i _ => (hm_i i).smul (hq_i i)
        have heq : ∑ i ∈ Γ, m i • q i = (∑ i ∈ Γ, m i) • q k := by
          rw [sum_smul]
          refine sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
        rwa [heq] at h1
      have heq0 : (∑ i ∈ Γ, m i) • q k = 0 := tendsto_nhds_unique hsum_lim hsum_zero
      have hmass_pos : 0 < ∑ i ∈ Γ, m i :=
        Finset.sum_pos (fun i _ => hm i) ⟨k, hk_mem⟩
      exact (smul_eq_zero.mp heq0).resolve_left (ne_of_gt hmass_pos)
    have hI0 : momI m q = 0 := by
      unfold momI
      simp [hq_zero, hcm_lim]
    linarith
  refine ⟨hinj, hinj, -(potU m q), fun i => ?_⟩
  have hU_lim : Tendsto (fun n => potU (mSeq n) (qSeq n)) atTop (𝓝 (potU m q)) := by
    unfold potU
    refine tendsto_finsetSum univ fun e _ => ?_
    have hr : ‖q (eSnd e) - q (eFst e)‖ ≠ 0 := rEdge_ne_zero_of_inj hinj e
    exact ((hm_i (eFst e)).mul (hm_i (eSnd e))).div (((hq_i (eSnd e)).sub (hq_i (eFst e))).norm) hr
  have hLHS : Tendsto (fun n => ∑ j ∈ univ.erase i,
      (mSeq n j / ‖qSeq n j - qSeq n i‖ ^ 3) • (qSeq n j - qSeq n i)) atTop
      (𝓝 (∑ j ∈ univ.erase i, (m j / ‖q j - q i‖ ^ 3) • (q j - q i))) := by
    refine tendsto_finsetSum (univ.erase i) fun j hj => ?_
    have hr : ‖q j - q i‖ ^ 3 ≠ 0 :=
      pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => (mem_erase.mp hj).1 (hinj h)))
    exact ((hm_i j).div ((((hq_i j).sub (hq_i i)).norm).pow 3) hr).smul ((hq_i j).sub (hq_i i))
  have hRHS : Tendsto (fun n => (-(potU (mSeq n) (qSeq n))) • (qSeq n i - centreOfMass (mSeq n) (qSeq n)))
      atTop (𝓝 ((-(potU m q)) • (q i - centreOfMass m q))) := by
    rw [hcm_lim]; simp_rw [hcmSeq, sub_zero]
    exact hU_lim.neg.smul (hq_i i)
  have heq_n : ∀ n, ∑ j ∈ univ.erase i,
      (mSeq n j / ‖qSeq n j - qSeq n i‖ ^ 3) • (qSeq n j - qSeq n i) =
      (-(potU (mSeq n) (qSeq n))) • (qSeq n i - centreOfMass (mSeq n) (qSeq n)) := by
    intro n
    rcases hccSeq n with ⟨hinj_n, l, heq⟩
    have hl := cc_multiplier_eq (hmSeq n) hinj_n heq
    rw [heq i, hl, hISeq n, div_one]
  exact tendsto_nhds_unique hLHS (hRHS.congr fun n => (heq_n n).symm)
lemma collinear_limit_false {mSeq : ℕ → Fin 4 → ℝ} {m : Fin 4 → ℝ}
    (hmSeq : ∀ n i, 0 < mSeq n i) (hm : ∀ i, 0 < m i)
    (hm_lim : Tendsto mSeq atTop (𝓝 m))
    {qSeq : ℕ → Fin 4 → ℂ} {q : Fin 4 → ℂ}
    (hccSeq : ∀ n, IsCentralConfiguration (mSeq n) (qSeq n))
    (hconvSeq : ∀ n, ConvexInOrder (qSeq n))
    (hcc : IsCentralConfiguration m q)
    (hq_lim : Tendsto qSeq atTop (𝓝 q))
    (hcol : ∀ i : Fin 4, area q i = 0) : False := by
  have hm_i : ∀ i, Tendsto (fun n => mSeq n i) atTop (𝓝 (m i)) := fun i =>
    (continuous_apply i).continuousAt.tendsto.comp hm_lim
  have hq_i : ∀ i, Tendsto (fun n => qSeq n i) atTop (𝓝 (q i)) := fun i =>
    (continuous_apply i).continuousAt.tendsto.comp hq_lim
  have hq01 : q 1 - q 0 ≠ 0 := sub_ne_zero.mpr fun h => absurd (hcc.1 h) (by decide)
  let u : ℂ := (‖q 1 - q 0‖)⁻¹ • (q 1 - q 0)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hq01),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq01)]
  have hcol_line : ∀ i : Fin 4, q i - q 0 = (dotC (q i - q 0) u) • u := by
    intro i
    have hcr : cross u (q i - q 0) = 0 := by
      dsimp only [u]; rw [cross_smul_left]
      have hcr0 : cross (q 1 - q 0) (q i - q 0) = 0 := by
        rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
        · simp [cross]
        · exact cross_self _
        · have h3 := hcol 3; simp only [area_three, triArea] at h3; linarith
        · have h2 := hcol 2; simp only [area_two, triArea] at h2; linarith
      rw [hcr0, mul_zero]
    have hu2 : normSqC u = 1 := by rw [normSqC_eq_sq_norm, hu_norm, one_pow]
    unfold normSqC at hu2
    apply Complex.ext
    · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, dotC]
      unfold cross at hcr
      linear_combination -(q i - q 0).re * hu2 - u.im * hcr
    · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, dotC]
      unfold cross at hcr
      linear_combination -(q i - q 0).im * hu2 + u.re * hcr
  have hcol_diff : ∀ i j : Fin 4, q j - q i = (dotC (q j - q i) u) • u := fun i j => by
    have h1 : q j - q i = (q j - q 0) - (q i - q 0) := by ring
    calc q j - q i = (q j - q 0) - (q i - q 0) := h1
      _ = (dotC (q j - q 0) u) • u - (dotC (q i - q 0) u) • u := congrArg₂ (· - ·) (hcol_line j) (hcol_line i)
      _ = (dotC (q j - q 0) u - dotC (q i - q 0) u) • u := (sub_smul _ _ _).symm
      _ = (dotC ((q j - q 0) - (q i - q 0)) u) • u := by rw [← dotC_sub_left]
      _ = (dotC (q j - q i) u) • u := by rw [← h1]
  obtain ⟨k, _, hk_max⟩ := Finset.exists_max_image univ (fun i => dotC (q i) u) ⟨0, mem_univ 0⟩
  let r : Fin 4 → ℝ := fun j => ‖q k - q j‖
  have hqk_sub : ∀ j ∈ univ.erase k, q k - q j = r j • u := by
    intro j hj
    have hjk : j ≠ k := (mem_erase.mp hj).1
    have hd_nn : 0 ≤ dotC (q k - q j) u := by
      rw [dotC_sub_left]; linarith [hk_max j (mem_univ j)]
    have hdiff := hcol_diff j k
    have hr_eq : r j = dotC (q k - q j) u := by
      dsimp only [r]
      rw [show ‖q k - q j‖ = ‖dotC (q k - q j) u • u‖ from congrArg norm hdiff,
        norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg hd_nn]
    rw [hr_eq]; exact hdiff
  have hr_pos : ∀ j ∈ univ.erase k, 0 < r j := fun j hj =>
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h => (mem_erase.mp hj).1 (hcc.1 h).symm)
  let v : Fin 4 → ℂ := fun i => if i = k then Complex.I * u else 0
  have hperp : dotC u (Complex.I * u) = 0 := by rw [dotC_comm, dotC_I_left, cross_self]
  have hK0 : quadK m q v = 0 := by
    unfold quadK
    refine Finset.sum_eq_zero fun e _ => ?_
    have hdr : drEdge q e v = 0 := by
      unfold drEdge
      have hdv : ∃ c : ℝ, v (eSnd e) - v (eFst e) = c • (Complex.I * u) := by
        dsimp only [v]
        split_ifs
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · exact ⟨-1, by simp⟩
        · exact ⟨0, by simp⟩
      rcases hdv with ⟨c, hc⟩
      have hd0 : dotC (q (eSnd e) - q (eFst e)) (v (eSnd e) - v (eFst e)) = 0 := by
        set a := dotC (q (eSnd e) - q (eFst e)) u
        have hc1 : q (eSnd e) - q (eFst e) = a • u := hcol_diff (eFst e) (eSnd e)
        rw [hc1, hc, dotC_smul_left, dotC_smul_right, hperp, mul_zero, mul_zero]
      rw [hd0, zero_div]
    rw [hdr, zero_pow (by norm_num), mul_zero]
  have hQ_eq : quadQ m q v = -m k * ∑ j ∈ univ.erase k, m j * (sEdge q k j - lam' m q) := by
    unfold quadQ
    rw [hK0, zero_sub]
    have hsum_e : ∑ e : Fin 6, omegaEdge m q e * ‖v (eSnd e) - v (eFst e)‖ ^ 2 =
        m k * ∑ j ∈ univ.erase k, m j * (sEdge q k j - lam' m q) := by
      have hpair := sum_edges_eq_half_sum_offdiag
        (fun i j => m i * m j * (sEdge q i j - lam' m q) * ‖v j - v i‖ ^ 2)
        (fun i j => by rw [sEdge_symm, norm_sub_rev]; ring)
      rw [smul_eq_mul] at hpair
      have hv_norm : ∀ i j : Fin 4, i ≠ j →
          ‖v j - v i‖ ^ 2 = if i = k ∨ j = k then 1 else 0 := by
        intro i j hij
        dsimp only [v]
        by_cases hik : i = k
        · subst hik
          have hjk : j ≠ i := hij.symm
          simp [hjk, hu_norm]
        · by_cases hjk : j = k
          · subst hjk
            simp [hik, hu_norm]
          · simp [hik, hjk]
      have hdouble : ∑ i : Fin 4, ∑ j ∈ univ.erase i,
          m i * m j * (sEdge q i j - lam' m q) * ‖v j - v i‖ ^ 2 =
          2 * (m k * ∑ j ∈ univ.erase k, m j * (sEdge q k j - lam' m q)) := by
        have hsplit : ∑ i : Fin 4, ∑ j ∈ univ.erase i,
            m i * m j * (sEdge q i j - lam' m q) * ‖v j - v i‖ ^ 2 =
            (∑ j ∈ univ.erase k, m k * m j * (sEdge q k j - lam' m q) * ‖v j - v k‖ ^ 2) +
            ∑ i ∈ univ.erase k, ∑ j ∈ univ.erase i,
              m i * m j * (sEdge q i j - lam' m q) * ‖v j - v i‖ ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (mem_univ k)]
        rw [hsplit]
        have hpart1 : ∑ j ∈ univ.erase k, m k * m j * (sEdge q k j - lam' m q) * ‖v j - v k‖ ^ 2 =
            m k * ∑ j ∈ univ.erase k, m j * (sEdge q k j - lam' m q) := by
          rw [mul_sum]
          refine sum_congr rfl fun j hj => ?_
          rw [hv_norm k j (mem_erase.mp hj).1.symm, if_pos (Or.inl rfl)]; ring
        have hpart2 : ∑ i ∈ univ.erase k, ∑ j ∈ univ.erase i,
            m i * m j * (sEdge q i j - lam' m q) * ‖v j - v i‖ ^ 2 =
            m k * ∑ j ∈ univ.erase k, m j * (sEdge q k j - lam' m q) := by
          have hinner : ∀ i ∈ univ.erase k, ∑ j ∈ univ.erase i,
              m i * m j * (sEdge q i j - lam' m q) * ‖v j - v i‖ ^ 2 =
              m i * m k * (sEdge q i k - lam' m q) := by
            intro i hi
            have hik : i ≠ k := (mem_erase.mp hi).1
            rw [← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hik.symm, mem_univ k⟩)]
            have h0 : ∑ j ∈ (univ.erase i).erase k,
                m i * m j * (sEdge q i j - lam' m q) * ‖v j - v i‖ ^ 2 = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              have hjk : j ≠ k := (mem_erase.mp hj).1
              have hji : j ≠ i := (mem_erase.mp (mem_of_mem_erase hj)).1
              rw [hv_norm i j hji.symm, if_neg (by tauto), mul_zero]
            rw [h0, add_zero, hv_norm i k hik, if_pos (Or.inr rfl), mul_one]
          rw [sum_congr rfl hinner, mul_sum]
          refine sum_congr rfl fun i _ => by rw [sEdge_symm]; ring
        rw [hpart1, hpart2]; ring
      change 2 * ∑ e : Fin 6, omegaEdge m q e * ‖v (eSnd e) - v (eFst e)‖ ^ 2 = _ at hpair
      linarith
    rw [hsum_e]; ring
  have hequil_k : ∑ j ∈ univ.erase k, m j * (sEdge q k j - lam' m q) * r j = 0 := by
    have hk := cc_equil hm hcc k
    have hdot := congrArg (fun z => dotC z u) hk
    have hdot_sum : ∀ (s : Finset (Fin 4)) (f : Fin 4 → ℂ),
        dotC (∑ j ∈ s, f j) u = ∑ j ∈ s, dotC (f j) u := by
      intro s f; induction s using Finset.induction_on with
      | empty => simp [dotC]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dotC_add_left, ih]
    rw [hdot_sum, show dotC 0 u = 0 by simp [dotC]] at hdot
    have hrew : ∑ j ∈ univ.erase k, dotC ((m k * m j * (sEdge q k j - lam' m q)) • (q j - q k)) u =
        -(m k) * ∑ j ∈ univ.erase k, m j * (sEdge q k j - lam' m q) * r j := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hqj : q j - q k = -(r j • u) := by rw [← hqk_sub j hj]; ring
      rw [hqj, dotC_smul_left, show dotC (-(r j • u)) u = -(r j * dotC u u) by
        rw [← neg_smul, dotC_smul_left]; ring, dotC_self, hu_norm, one_pow, mul_one]
      ring
    rw [hrew] at hdot
    exact (mul_eq_zero.mp hdot).resolve_left (by linarith [hm k])
  have hQ_neg : quadQ m q v < 0 := by
    have hsum_r_pos : 0 < ∑ j ∈ univ.erase k, m j * r j :=
      Finset.sum_pos (fun j hj => mul_pos (hm j) (hr_pos j hj))
        (by
          have : (univ.erase k).card = 3 := by rw [Finset.card_erase_of_mem (mem_univ k), Finset.card_univ, Fintype.card_fin]
          exact Finset.card_pos.mp (by omega))
    have hprod_eq : (∑ j ∈ univ.erase k, m j * r j) *
        (∑ j ∈ univ.erase k, m j * (sEdge q k j - lam' m q)) =
        (1 / 2) * ∑ i ∈ univ.erase k, ∑ j ∈ univ.erase k,
          m i * m j * (r j - r i) * (sEdge q k i - sEdge q k j) := by
      have hlam_sum : (∑ j ∈ univ.erase k, m j * r j) * lam' m q =
          ∑ j ∈ univ.erase k, m j * sEdge q k j * r j := by
        have h1 : ∑ j ∈ univ.erase k, m j * (sEdge q k j - lam' m q) * r j =
            (∑ j ∈ univ.erase k, m j * sEdge q k j * r j) -
            (∑ j ∈ univ.erase k, m j * r j) * lam' m q := by
          rw [sum_mul, ← sum_sub_distrib]
          refine sum_congr rfl fun j _ => by ring
        linarith
      have hL : (∑ j ∈ univ.erase k, m j * r j) * (∑ j ∈ univ.erase k, m j * (sEdge q k j - lam' m q)) =
          (∑ j ∈ univ.erase k, m j * r j) * (∑ i ∈ univ.erase k, m i * sEdge q k i) -
          (∑ i ∈ univ.erase k, m i * sEdge q k i * r i) * (∑ j ∈ univ.erase k, m j) := by
        have h2 : ∑ j ∈ univ.erase k, m j * (sEdge q k j - lam' m q) =
            (∑ j ∈ univ.erase k, m j * sEdge q k j) - (∑ j ∈ univ.erase k, m j) * lam' m q := by
          rw [sum_mul, ← sum_sub_distrib]
          refine sum_congr rfl fun j _ => by ring
        rw [h2]; linear_combination -(∑ j ∈ univ.erase k, m j) * hlam_sum
      rw [hL]
      have hR : ∑ i ∈ univ.erase k, ∑ j ∈ univ.erase k,
          m i * m j * (r j - r i) * (sEdge q k i - sEdge q k j) =
          2 * ((∑ j ∈ univ.erase k, m j * r j) * (∑ i ∈ univ.erase k, m i * sEdge q k i) -
            (∑ i ∈ univ.erase k, m i * sEdge q k i * r i) * (∑ j ∈ univ.erase k, m j)) := by
        have h1 : ∀ i j : Fin 4, m i * m j * (r j - r i) * (sEdge q k i - sEdge q k j) =
            (m i * sEdge q k i) * (m j * r j) + (m i * r i) * (m j * sEdge q k j) -
            (m i * sEdge q k i * r i) * m j - m i * (m j * sEdge q k j * r j) := fun i j => by ring
        simp_rw [h1, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
        ring
      linarith
    have hterm_nn : ∀ i ∈ univ.erase k, ∀ j ∈ univ.erase k,
        0 ≤ m i * m j * (r j - r i) * (sEdge q k i - sEdge q k j) := by
      intro i hi j hj
      have hri := hr_pos i hi; have hrj := hr_pos j hj
      have hs : ∀ a : Fin 4, sEdge q k a = (r a ^ 3)⁻¹ := fun a => by
        unfold sEdge; dsimp only [r]; rw [norm_sub_rev]
      rw [hs i, hs j]
      have hfac : (r j - r i) * ((r i ^ 3)⁻¹ - (r j ^ 3)⁻¹) =
          (r j - r i) ^ 2 * (r j ^ 2 + r j * r i + r i ^ 2) / (r i ^ 3 * r j ^ 3) := by
        field_simp [ne_of_gt hri, ne_of_gt hrj]; ring
      rw [mul_assoc, hfac]
      exact mul_nonneg (mul_nonneg (hm i).le (hm j).le) (by positivity)
    have hcard : 2 ≤ (univ.erase k).card := by
      rw [Finset.card_erase_of_mem (mem_univ k), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (univ.erase k).card)
    have hterm_pos : 0 < m a * m b * (r b - r a) * (sEdge q k a - sEdge q k b) := by
      have hra := hr_pos a ha; have hrb := hr_pos b hb
      have hrne : r a ≠ r b := by
        intro heq
        have h1 := hqk_sub a ha; have h2 := hqk_sub b hb
        rw [heq] at h1
        have hqab : q a = q b := by linear_combination -h1 + h2
        exact hab (hcc.1 hqab)
      have hs : ∀ x : Fin 4, sEdge q k x = (r x ^ 3)⁻¹ := fun x => by
        unfold sEdge; dsimp only [r]; rw [norm_sub_rev]
      rw [hs a, hs b]
      have hfac : (r b - r a) * ((r a ^ 3)⁻¹ - (r b ^ 3)⁻¹) =
          (r b - r a) ^ 2 * (r b ^ 2 + r b * r a + r a ^ 2) / (r a ^ 3 * r b ^ 3) := by
        field_simp [ne_of_gt hra, ne_of_gt hrb]; ring
      rw [mul_assoc, hfac]
      have hsq_pos : 0 < (r b - r a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hrne.symm)
      have hpoly : 0 < r b ^ 2 + r b * r a + r a ^ 2 := by positivity
      exact mul_pos (mul_pos (hm a) (hm b)) (div_pos (mul_pos hsq_pos hpoly) (by positivity))
    have hsum_pos : 0 < ∑ i ∈ univ.erase k, ∑ j ∈ univ.erase k,
        m i * m j * (r j - r i) * (sEdge q k i - sEdge q k j) := by
      refine lt_of_lt_of_le hterm_pos ?_
      refine le_trans (Finset.single_le_sum (fun j hj => hterm_nn a ha j hj) hb) ?_
      exact Finset.single_le_sum (fun i hi => Finset.sum_nonneg fun j hj => hterm_nn i hi j hj) ha
    have hsum_gt : 0 < ∑ j ∈ univ.erase k, m j * (sEdge q k j - lam' m q) := by nlinarith
    rw [hQ_eq]; nlinarith [hm k]
  have hQ_lim : Tendsto (fun n => quadQ (mSeq n) (qSeq n) v) atTop (𝓝 (quadQ m q v)) := by
    have htot_lim : Tendsto (fun n => totMass (mSeq n)) atTop (𝓝 (totMass m)) :=
      tendsto_finsetSum univ fun i _ => hm_i i
    have hcm_lim : Tendsto (fun n => centreOfMass (mSeq n) (qSeq n)) atTop (𝓝 (centreOfMass m q)) := by
      unfold centreOfMass
      exact (htot_lim.inv₀ (ne_of_gt (totMass_pos hm))).smul
        (tendsto_finsetSum univ fun i _ => (hm_i i).smul (hq_i i))
    have hU_lim : Tendsto (fun n => potU (mSeq n) (qSeq n)) atTop (𝓝 (potU m q)) := by
      unfold potU
      exact tendsto_finsetSum univ fun e _ =>
        ((hm_i (eFst e)).mul (hm_i (eSnd e))).div
          (((hq_i (eSnd e)).sub (hq_i (eFst e))).norm) (rEdge_ne_zero_of_inj hcc.1 e)
    have hI_lim : Tendsto (fun n => momI (mSeq n) (qSeq n)) atTop (𝓝 (momI m q)) := by
      unfold momI
      exact tendsto_finsetSum univ fun i _ =>
        (hm_i i).mul ((((hq_i i).sub hcm_lim).norm).pow 2)
    have hlam'_lim : Tendsto (fun n => lam' (mSeq n) (qSeq n)) atTop (𝓝 (lam' m q)) :=
      hU_lim.div (htot_lim.mul hI_lim) (ne_of_gt (mul_pos (totMass_pos hm) (momI_pos hm hcc.1)))
    have hsEdge_lim : ∀ e : Fin 6, Tendsto (fun n => sEdge (qSeq n) (eFst e) (eSnd e))
        atTop (𝓝 (sEdge q (eFst e) (eSnd e))) := fun e => by
      unfold sEdge
      exact ((((hq_i (eSnd e)).sub (hq_i (eFst e))).norm).pow 3).inv₀
        (pow_ne_zero 3 (rEdge_ne_zero_of_inj hcc.1 e))
    have hdr_lim : ∀ e : Fin 6, Tendsto (fun n => drEdge (qSeq n) e v) atTop (𝓝 (drEdge q e v)) := fun e => by
      unfold drEdge rEdge dotC
      have hdiff := (hq_i (eSnd e)).sub (hq_i (eFst e))
      have hnum : Tendsto (fun n => (qSeq n (eSnd e) - qSeq n (eFst e)).re * (v (eSnd e) - v (eFst e)).re +
          (qSeq n (eSnd e) - qSeq n (eFst e)).im * (v (eSnd e) - v (eFst e)).im) atTop
          (𝓝 ((q (eSnd e) - q (eFst e)).re * (v (eSnd e) - v (eFst e)).re +
            (q (eSnd e) - q (eFst e)).im * (v (eSnd e) - v (eFst e)).im)) :=
        ((Complex.continuous_re.continuousAt.tendsto.comp hdiff).mul tendsto_const_nhds).add
          ((Complex.continuous_im.continuousAt.tendsto.comp hdiff).mul tendsto_const_nhds)
      exact hnum.div hdiff.norm (rEdge_ne_zero_of_inj hcc.1 e)
    unfold quadQ quadK kappaEdge omegaEdge
    refine (tendsto_finsetSum univ fun e _ => ?_).sub (tendsto_finsetSum univ fun e _ => ?_)
    · exact (((tendsto_const_nhds.mul (hm_i (eFst e))).mul (hm_i (eSnd e))).mul (hsEdge_lim e)).mul
        ((hdr_lim e).pow 2)
    · exact (((hm_i (eFst e)).mul (hm_i (eSnd e))).mul ((hsEdge_lim e).sub hlam'_lim)).mul tendsto_const_nhds
  have hQ_nn : 0 ≤ quadQ m q v :=
    ge_of_tendsto hQ_lim (Eventually.of_forall fun n =>
      convex_cc_quadQ_nonneg (hmSeq n) (hccSeq n) (hconvSeq n) v)
  linarith
lemma proper_seq {mSeq uSeq : ℕ → Fin 4 → ℝ} {m : Fin 4 → ℝ}
    (hmSeq : ∀ n, mSeq n ∈ M) (hm : m ∈ M)
    (hm_lim : Tendsto mSeq atTop (𝓝 m))
    (huSeq : ∀ n, uSeq n ∈ Ω) (h0Seq : ∀ n, ccMap (uSeq n) (mSeq n) = 0) :
    ∃ (u : Fin 4 → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ u ∈ Ω ∧ ccMap u m = 0 ∧
      Tendsto (uSeq ∘ φ) atTop (𝓝 u) := by
  let s : ℕ → ℝ := fun n => (sqrt (momI (mSeq n) (embed (uSeq n))))⁻¹
  let qSeq : ℕ → Fin 4 → ℂ := fun n i =>
    (s n : ℂ) * (embed (uSeq n) i - centreOfMass (mSeq n) (embed (uSeq n)))
  have hs_pos : ∀ n, 0 < s n := fun n =>
    inv_pos.mpr (Real.sqrt_pos.mpr (momI_pos (hmSeq n) (convexInOrder_injective (huSeq n))))
  have hq_sim : ∀ n i, qSeq n i = (s n : ℂ) * embed (uSeq n) i +
      (-(s n : ℂ) * centreOfMass (mSeq n) (embed (uSeq n))) := fun n i => by
    dsimp only [qSeq]; ring
  have hccSeq : ∀ n, IsCentralConfiguration (mSeq n) (qSeq n) := fun n => by
    have hcc0 := (ccMap_eq_zero_iff (huSeq n) (hmSeq n)).mp (h0Seq n)
    have ha : (s n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hs_pos n))
    have hfe : qSeq n = fun i => (s n : ℂ) * embed (uSeq n) i +
        (-(s n : ℂ) * centreOfMass (mSeq n) (embed (uSeq n))) := funext (hq_sim n)
    rw [hfe]
    exact (cc_sim (hmSeq n) (s n : ℂ) (-(s n : ℂ) * centreOfMass (mSeq n) (embed (uSeq n))) ha).mpr hcc0
  have hconvSeq : ∀ n, ConvexInOrder (qSeq n) := fun n => by
    have ha : (s n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hs_pos n))
    have hfe : qSeq n = fun i => (s n : ℂ) * embed (uSeq n) i +
        (-(s n : ℂ) * centreOfMass (mSeq n) (embed (uSeq n))) := funext (hq_sim n)
    rw [hfe]
    exact (convexInOrder_sim (s n : ℂ) (-(s n : ℂ) * centreOfMass (mSeq n) (embed (uSeq n))) ha).mpr (huSeq n)
  have hcmSeq : ∀ n, centreOfMass (mSeq n) (qSeq n) = 0 := fun n => by
    unfold centreOfMass
    have hsum : ∑ k : Fin 4, mSeq n k • qSeq n k = 0 := by
      have hpull : ∑ k : Fin 4, mSeq n k • qSeq n k =
          (s n : ℂ) * ∑ k : Fin 4, mSeq n k • (embed (uSeq n) k - centreOfMass (mSeq n) (embed (uSeq n))) := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => by dsimp only [qSeq]; simp [Complex.real_smul]; ring
      rw [hpull]
      have h0 : ∑ k : Fin 4, mSeq n k • (embed (uSeq n) k - centreOfMass (mSeq n) (embed (uSeq n))) = 0 := by
        simp_rw [smul_sub, sum_sub_distrib, ← sum_smul]
        unfold centreOfMass
        have hMn : ∑ k : Fin 4, mSeq n k ≠ 0 := ne_of_gt (totMass_pos (hmSeq n))
        rw [smul_smul, mul_inv_cancel₀ hMn, one_smul, sub_self]
      rw [h0, mul_zero]
    rw [hsum, smul_zero]
  have hISeq : ∀ n, momI (mSeq n) (qSeq n) = 1 := fun n => by
    unfold momI; rw [hcmSeq n]
    have hI_pos := momI_pos (hmSeq n) (convexInOrder_injective (huSeq n))
    have hterm : ∀ i : Fin 4, mSeq n i * ‖qSeq n i - 0‖ ^ 2 =
        s n ^ 2 * (mSeq n i * ‖embed (uSeq n) i - centreOfMass (mSeq n) (embed (uSeq n))‖ ^ 2) := fun i => by
      dsimp only [qSeq]
      rw [sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs_pos n).le]; ring
    simp_rw [hterm, ← mul_sum]
    change s n ^ 2 * momI (mSeq n) (embed (uSeq n)) = 1
    dsimp only [s]
    rw [inv_pow, Real.sq_sqrt hI_pos.le, inv_mul_cancel₀ (ne_of_gt hI_pos)]
  have hm_i : ∀ i, Tendsto (fun n => mSeq n i) atTop (𝓝 (m i)) := fun i =>
    (continuous_apply i).continuousAt.tendsto.comp hm_lim
  have hlow : ∀ i : Fin 4, ∃ N : ℕ, ∀ n ≥ N, m i / 2 ≤ mSeq n i := fun i => by
    have h := (hm_i i).eventually (Ici_mem_nhds (by linarith [hm i] : m i / 2 < m i))
    rcases eventually_atTop.mp h with ⟨N, hN⟩
    exact ⟨N, hN⟩
  choose N_of hN_of using hlow
  let N₀ : ℕ := Finset.sup univ N_of
  let μ : ℝ := min (min (m 0 / 2) (m 1 / 2)) (min (m 2 / 2) (m 3 / 2))
  have hμ_pos : 0 < μ := by
    dsimp only [μ]
    have := hm 0; have := hm 1; have := hm 2; have := hm 3
    positivity
  have hμ_le : ∀ n ≥ N₀, ∀ i : Fin 4, μ ≤ mSeq n i := by
    intro n hn i
    have hle : N_of i ≤ N₀ := Finset.le_sup (f := N_of) (mem_univ i)
    have h1 := hN_of i n (le_trans hle hn)
    have h2 : μ ≤ m i / 2 := by
      dsimp only [μ]
      rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let R : ℝ := sqrt μ⁻¹
  have hmem_ball : ∀ n, qSeq (n + N₀) ∈ Metric.closedBall (0 : Fin 4 → ℂ) R := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    have hsingle : mSeq (n + N₀) i * ‖qSeq (n + N₀) i‖ ^ 2 ≤ 1 := by
      have h1 := Finset.single_le_sum (f := fun j => mSeq (n + N₀) j * ‖qSeq (n + N₀) j - 0‖ ^ 2)
        (fun j _ => mul_nonneg (hmSeq (n + N₀) j).le (sq_nonneg _)) (mem_univ i)
      have h2 := hISeq (n + N₀); unfold momI at h2; rw [hcmSeq (n + N₀)] at h2
      simpa [sub_zero] using h1.trans_eq h2
    have hmi := hμ_le (n + N₀) (Nat.le_add_left N₀ n) i
    have hsq : ‖qSeq (n + N₀) i‖ ^ 2 ≤ μ⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hμ_pos]; nlinarith only [hsingle, hmi, sq_nonneg ‖qSeq (n + N₀) i‖]
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  obtain ⟨q, _, ψ, hψ_mono, hq_sub⟩ := (isCompact_closedBall (0 : Fin 4 → ℂ) R).tendsto_subseq hmem_ball
  let φ : ℕ → ℕ := fun k => ψ k + N₀
  have hφ_mono : StrictMono φ := fun a b hab => Nat.add_lt_add_right (hψ_mono hab) N₀
  have hm_sub : Tendsto (mSeq ∘ φ) atTop (𝓝 m) := hm_lim.comp hφ_mono.tendsto_atTop
  have hq_sub' : Tendsto (qSeq ∘ φ) atTop (𝓝 q) := hq_sub
  obtain ⟨hq_inj, hq_cc⟩ := shub_limit (fun k => hmSeq (φ k)) hm hm_sub
    (fun k => hccSeq (φ k)) (fun k => hcmSeq (φ k)) (fun k => hISeq (φ k)) hq_sub'
  have hnot_col : ∃ i : Fin 4, area q i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact collinear_limit_false (fun k => hmSeq (φ k)) hm hm_sub
      (fun k => hccSeq (φ k)) (fun k => hconvSeq (φ k)) hq_cc hq_sub' hall
  have hA_ne : ∀ i : Fin 4, area q i ≠ 0 := cc_no_three_collinear hm hq_cc hnot_col
  have hq_i : ∀ i, Tendsto (fun k => qSeq (φ k) i) atTop (𝓝 (q i)) := fun i =>
    (continuous_apply i).continuousAt.tendsto.comp hq_sub'
  have harea_lim : ∀ i : Fin 4, Tendsto (fun k => area (qSeq (φ k)) i) atTop (𝓝 (area q i)) := by
    intro i
    have htri : ∀ a b c : Fin 4, Tendsto (fun k => triArea (qSeq (φ k) a) (qSeq (φ k) b) (qSeq (φ k) c))
        atTop (𝓝 (triArea (q a) (q b) (q c))) := fun a b c => by
      unfold triArea cross
      have h1 := (hq_i b).sub (hq_i a)
      have h2 := (hq_i c).sub (hq_i a)
      exact tendsto_const_nhds.mul
        (((Complex.continuous_re.continuousAt.tendsto.comp h1).mul
            (Complex.continuous_im.continuousAt.tendsto.comp h2)).sub
          ((Complex.continuous_im.continuousAt.tendsto.comp h1).mul
            (Complex.continuous_re.continuousAt.tendsto.comp h2)))
    rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
    · simpa only [area_zero] using htri 1 2 3
    · simpa only [area_one] using (htri 0 2 3).neg
    · simpa only [area_two] using htri 0 1 3
    · simpa only [area_three] using (htri 0 1 2).neg
  have hq_conv : ConvexInOrder q := by
    rw [convexInOrder_iff_areas]
    have h0 : 0 ≤ area q 0 := ge_of_tendsto (harea_lim 0) (Eventually.of_forall fun k =>
      ((convexInOrder_iff_areas _).mp (hconvSeq (φ k))).1.le)
    have h1 : area q 1 ≤ 0 := le_of_tendsto (harea_lim 1) (Eventually.of_forall fun k =>
      ((convexInOrder_iff_areas _).mp (hconvSeq (φ k))).2.1.le)
    have h2 : 0 ≤ area q 2 := ge_of_tendsto (harea_lim 2) (Eventually.of_forall fun k =>
      ((convexInOrder_iff_areas _).mp (hconvSeq (φ k))).2.2.1.le)
    have h3 : area q 3 ≤ 0 := le_of_tendsto (harea_lim 3) (Eventually.of_forall fun k =>
      ((convexInOrder_iff_areas _).mp (hconvSeq (φ k))).2.2.2.le)
    exact ⟨lt_of_le_of_ne h0 (hA_ne 0).symm, lt_of_le_of_ne h1 (hA_ne 1),
      lt_of_le_of_ne h2 (hA_ne 2).symm, lt_of_le_of_ne h3 (hA_ne 3)⟩
  have hq01 : q 1 - q 0 ≠ 0 := sub_ne_zero.mpr fun h => absurd (hq_inj h) (by decide)
  let p : Fin 4 → ℂ := fun i => (q 1 - q 0)⁻¹ * (q i - q 0)
  let u : Fin 4 → ℝ := fun k =>
    match k with
    | 0 => (p 2).re
    | 1 => (p 2).im
    | 2 => (p 3).re
    | 3 => (p 3).im
  have hp_eq : embed u = p := by
    funext i
    rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
    · simp [p]
    · simp [p, inv_mul_cancel₀ hq01]
    · apply Complex.ext <;> rfl
    · apply Complex.ext <;> rfl
  have hp_sim : ∀ i, p i = (q 1 - q 0)⁻¹ * q i + (-(q 1 - q 0)⁻¹ * q 0) := fun i => by dsimp only [p]; ring
  have hu_mem : u ∈ Ω := by
    change ConvexInOrder (embed u); rw [hp_eq, funext hp_sim]
    exact (convexInOrder_sim (q 1 - q 0)⁻¹ (-(q 1 - q 0)⁻¹ * q 0) (inv_ne_zero hq01)).mpr hq_conv
  have hu_cc : IsCentralConfiguration m (embed u) := by
    rw [hp_eq, funext hp_sim]
    exact (cc_sim hm (q 1 - q 0)⁻¹ (-(q 1 - q 0)⁻¹ * q 0) (inv_ne_zero hq01)).mpr hq_cc
  have hu_0 : ccMap u m = 0 := (ccMap_eq_zero_iff hu_mem hm).mpr hu_cc
  have hrec : ∀ n i, embed (uSeq n) i = (qSeq n 1 - qSeq n 0)⁻¹ * (qSeq n i - qSeq n 0) := by
    intro n i
    have ha : (s n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hs_pos n))
    have hdiff1 : qSeq n 1 - qSeq n 0 = (s n : ℂ) := by
      dsimp only [qSeq]; simp only [embed_one, embed_zero]; ring
    have hdiffi : qSeq n i - qSeq n 0 = (s n : ℂ) * embed (uSeq n) i := by
      dsimp only [qSeq]; simp only [embed_zero]; ring
    rw [hdiff1, hdiffi, inv_mul_cancel_left₀ ha]
  have hp_lim : ∀ i : Fin 4, Tendsto (fun k => embed (uSeq (φ k)) i) atTop (𝓝 (p i)) := fun i => by
    simp_rw [hrec (φ _) i]
    exact (((hq_i 1).sub (hq_i 0)).inv₀ hq01).mul ((hq_i i).sub (hq_i 0))
  have hu_lim : Tendsto (uSeq ∘ φ) atTop (𝓝 u) := by
    rw [tendsto_pi_nhds]
    intro k
    rcases fin4_eq_cases k with rfl | rfl | rfl | rfl
    · exact Complex.continuous_re.continuousAt.tendsto.comp (hp_lim 2)
    · exact Complex.continuous_im.continuousAt.tendsto.comp (hp_lim 2)
    · exact Complex.continuous_re.continuousAt.tendsto.comp (hp_lim 3)
    · exact Complex.continuous_im.continuousAt.tendsto.comp (hp_lim 3)
  exact ⟨u, φ, hφ_mono, hu_mem, hu_0, hu_lim⟩
def fiber (m : Fin 4 → ℝ) : Set (Fin 4 → ℝ) := {u ∈ Ω | ccMap u m = 0}
lemma fiber_finite {m : Fin 4 → ℝ} (hm : m ∈ M) : (fiber m).Finite := by
  by_contra hinf
  have hinf' : (fiber m).Infinite := hinf
  let emb := Set.Infinite.natEmbedding (fiber m) hinf'
  let uSeq : ℕ → Fin 4 → ℝ := fun n => (emb n).1
  have hu_mem : ∀ n, uSeq n ∈ fiber m := fun n => (emb n).2
  have hu_inj : Function.Injective uSeq := fun a b h => emb.injective (Subtype.ext h)
  obtain ⟨u, φ, hφ_mono, hu_Ω, hu_0, hu_lim⟩ :=
    proper_seq (fun _ => hm) hm tendsto_const_nhds (fun n => (hu_mem n).1) (fun n => (hu_mem n).2)
  obtain ⟨U, V, hU_open, _, hu_U, _, hm_V, _, huniq⟩ :=
    local_unique_solution hu_Ω hm hu_0 isOpen_univ (Set.mem_univ u)
  rcases eventually_atTop.mp (hu_lim.eventually (hU_open.mem_nhds hu_U)) with ⟨N, hN⟩
  have h1 := hN N le_rfl
  have h2 := hN (N + 1) (Nat.le_succ N)
  obtain ⟨w, _, hw_uniq⟩ := huniq m hm_V
  have heq1 : uSeq (φ N) = w := hw_uniq _ ⟨h1, (hu_mem (φ N)).2⟩
  have heq2 : uSeq (φ (N + 1)) = w := hw_uniq _ ⟨h2, (hu_mem (φ (N + 1))).2⟩
  have hphi_eq : φ N = φ (N + 1) := hu_inj (heq1.trans heq2.symm)
  exact (Nat.lt_succ_self N).ne (hφ_mono.injective hphi_eq)
lemma fiber_card_locally_const {m₀ : Fin 4 → ℝ} (hm₀ : m₀ ∈ M) :
    ∃ V : Set (Fin 4 → ℝ), IsOpen V ∧ m₀ ∈ V ∧ V ⊆ M ∧
      ∀ m ∈ V, (fiber m).ncard = (fiber m₀).ncard := by
  have hfin : (fiber m₀).Finite := fiber_finite hm₀
  let F₀ : Finset (Fin 4 → ℝ) := hfin.toFinset
  have hF₀_coe : (F₀ : Set (Fin 4 → ℝ)) = fiber m₀ := hfin.coe_toFinset
  have hsep : ∀ x ∈ F₀, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ F₀, y ≠ x → r ≤ dist x y / 2 := by
    intro x hx
    let S := F₀.erase x
    by_cases hS : S.Nonempty
    · obtain ⟨y, hy, hy_min⟩ := Finset.exists_min_image S (fun y => dist x y) hS
      have hne : y ≠ x := (mem_erase.mp hy).1
      refine ⟨dist x y / 2, div_pos (dist_pos.mpr hne.symm) two_pos, fun z hz hzx => ?_⟩
      have hzS : z ∈ S := mem_erase.mpr ⟨hzx, hz⟩
      linarith [hy_min z hzS]
    · refine ⟨1, one_pos, fun z hz hzx => ?_⟩
      exact absurd ⟨z, mem_erase.mpr ⟨hzx, hz⟩⟩ hS
  have hloc : ∀ x : F₀, ∃ U V : Set (Fin 4 → ℝ),
      IsOpen U ∧ IsOpen V ∧ (x : Fin 4 → ℝ) ∈ U ∧ U ⊆ Ω ∧
      (∀ y : F₀, y ≠ x → Disjoint U (Metric.ball (y : Fin 4 → ℝ) (Classical.choose (hsep y y.2)))) ∧
      U ⊆ Metric.ball (x : Fin 4 → ℝ) (Classical.choose (hsep x x.2)) ∧
      m₀ ∈ V ∧ V ⊆ M ∧ ∀ m ∈ V, ∃! u ∈ U, ccMap u m = 0 := by
    intro x
    have hx_mem : (x : Fin 4 → ℝ) ∈ fiber m₀ := hF₀_coe ▸ x.2
    let r := Classical.choose (hsep x x.2)
    have hr_pos : 0 < r := (Classical.choose_spec (hsep x x.2)).1
    obtain ⟨U, V, hU_open, hV_open, hx_U, hU_sub, hm₀_V, hV_sub, huniq⟩ :=
      local_unique_solution hx_mem.1 hm₀ hx_mem.2 Metric.isOpen_ball (Metric.mem_ball_self hr_pos)
    refine ⟨U, V, hU_open, hV_open, hx_U, fun u hu => (hU_sub hu).2, ?_, fun u hu => (hU_sub hu).1,
      hm₀_V, hV_sub, huniq⟩
    intro y hyx
    refine Set.disjoint_left.mpr fun u huU huy => ?_
    have hux : dist u x < r := (hU_sub huU).1
    have hrx : r ≤ dist (x : Fin 4 → ℝ) y / 2 :=
      (Classical.choose_spec (hsep x x.2)).2 y y.2 (Subtype.coe_ne_coe.mpr hyx)
    have hry : Classical.choose (hsep y y.2) ≤ dist (y : Fin 4 → ℝ) x / 2 :=
      (Classical.choose_spec (hsep y y.2)).2 x x.2 (Subtype.coe_ne_coe.mpr hyx.symm)
    have htri := dist_triangle (x : Fin 4 → ℝ) u (y : Fin 4 → ℝ)
    rw [dist_comm (x : Fin 4 → ℝ) u] at htri
    rw [dist_comm (y : Fin 4 → ℝ) x] at hry
    have huy' : dist u (y : Fin 4 → ℝ) < Classical.choose (hsep y y.2) := huy
    linarith
  choose U_of V_of hU_open hV_open hx_U hU_Ω _ hU_ball hm₀_V hV_M huniq_of using hloc
  have hU_disj : ∀ x y : F₀, x ≠ y → Disjoint (U_of x) (U_of y) := by
    intro x y hxy
    refine Set.disjoint_left.mpr fun u hux huy => ?_
    have h1 : dist u (x : Fin 4 → ℝ) < Classical.choose (hsep x x.2) := hU_ball x hux
    have h2 : dist u (y : Fin 4 → ℝ) < Classical.choose (hsep y y.2) := hU_ball y huy
    have hrx : Classical.choose (hsep x x.2) ≤ dist (x : Fin 4 → ℝ) y / 2 :=
      (Classical.choose_spec (hsep x x.2)).2 y y.2 (Subtype.coe_ne_coe.mpr hxy.symm)
    have hry : Classical.choose (hsep y y.2) ≤ dist (y : Fin 4 → ℝ) x / 2 :=
      (Classical.choose_spec (hsep y y.2)).2 x x.2 (Subtype.coe_ne_coe.mpr hxy)
    have htri := dist_triangle (x : Fin 4 → ℝ) u (y : Fin 4 → ℝ)
    rw [dist_comm (x : Fin 4 → ℝ) u] at htri
    rw [dist_comm (y : Fin 4 → ℝ) x] at hry
    linarith
  let V_all : Set (Fin 4 → ℝ) := M ∩ ⋂ x : F₀, V_of x
  have hV_all_open : IsOpen V_all := isOpen_M.inter (isOpen_iInter_of_finite hV_open)
  have hm₀_Vall : m₀ ∈ V_all := ⟨hm₀, Set.mem_iInter.mpr hm₀_V⟩
  have hex_good : ∃ δ : ℝ, 0 < δ ∧ Metric.ball m₀ δ ⊆ V_all ∧
      ∀ m ∈ Metric.ball m₀ δ, fiber m ⊆ ⋃ x : F₀, U_of x := by
    obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.isOpen_iff.mp hV_all_open m₀ hm₀_Vall
    by_contra hno
    push Not at hno
    have hex_n : ∀ n : ℕ, ∃ m ∈ Metric.ball m₀ (min δ₀ (1 / ((n : ℝ) + 1))),
        ∃ u ∈ fiber m, u ∉ ⋃ x : F₀, U_of x := by
      intro n
      have hd_pos : 0 < min δ₀ (1 / ((n : ℝ) + 1)) := lt_min hδ₀ (by positivity)
      have hsub : Metric.ball m₀ (min δ₀ (1 / ((n : ℝ) + 1))) ⊆ V_all :=
        (Metric.ball_subset_ball (min_le_left _ _)).trans hball₀
      obtain ⟨m, hm_b, hnot_sub⟩ := hno _ hd_pos hsub
      obtain ⟨u, hu_fib, hu_not⟩ := Set.not_subset.mp hnot_sub
      exact ⟨m, hm_b, u, hu_fib, hu_not⟩
    choose mSeq hmSeq_b uSeq huSeq_fib huSeq_not using hex_n
    have hmSeq_M : ∀ n, mSeq n ∈ M := fun n =>
      (hball₀ (Metric.ball_subset_ball (min_le_left _ _) (hmSeq_b n))).1
    have hmSeq_lim : Tendsto mSeq atTop (𝓝 m₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn => ?_⟩
      have h1 : dist (mSeq n) m₀ < 1 / ((n : ℝ) + 1) :=
        lt_of_lt_of_le (hmSeq_b n) (min_le_right _ _)
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      linarith
    obtain ⟨u, φ, _, hu_Ω, hu_0, hu_lim⟩ :=
      proper_seq hmSeq_M hm₀ hmSeq_lim (fun n => (huSeq_fib n).1) (fun n => (huSeq_fib n).2)
    have hu_F₀ : u ∈ F₀ := by rw [← Finset.mem_coe, hF₀_coe]; exact ⟨hu_Ω, hu_0⟩
    let x₀ : F₀ := ⟨u, hu_F₀⟩
    rcases eventually_atTop.mp (hu_lim.eventually ((hU_open x₀).mem_nhds (hx_U x₀))) with ⟨N, hN⟩
    exact huSeq_not (φ N) (Set.mem_iUnion.mpr ⟨x₀, hN N le_rfl⟩)
  obtain ⟨δ, hδ, hball_sub, hball_cov⟩ := hex_good
  refine ⟨Metric.ball m₀ δ, Metric.isOpen_ball, Metric.mem_ball_self hδ,
    fun m hm => (hball_sub hm).1, ?_⟩
  intro m hm
  have hm_V : ∀ x : F₀, m ∈ V_of x := fun x => Set.mem_iInter.mp (hball_sub hm).2 x
  have hbij : ∀ x : F₀, ∃! u ∈ U_of x, ccMap u m = 0 := fun x => huniq_of x m (hm_V x)
  choose g hg_mem hg_uniq using hbij
  have hg_img : fiber m = Set.range g := by
    ext u
    constructor
    · intro hu
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hball_cov m hm hu)
      exact ⟨x, (hg_uniq x u ⟨hx, hu.2⟩).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨hU_Ω x (hg_mem x).1, (hg_mem x).2⟩
  have hg_inj : Function.Injective g := by
    intro x y hxy
    by_contra hne
    exact Set.disjoint_left.mp (hU_disj x y hne) (hg_mem x).1 (hxy ▸ (hg_mem y).1)
  rw [hg_img, Set.ncard_range_of_injective hg_inj, Nat.card_eq_fintype_card, Fintype.card_coe,
    ← hF₀_coe, Set.ncard_coe_finset]
lemma fiber_card_equal_mass : (fiber (fun _ => 1)).ncard = 1 := by
  let uSq : Fin 4 → ℝ := fun k =>
    match k with
    | 0 => 1
    | 1 => 1
    | 2 => 0
    | 3 => 1
  have hsq_eq : embed uSq = stdSquare := by
    funext i
    rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
      apply Complex.ext <;> simp [embed, uSq, stdSquare]
  have hfib_eq : fiber (fun _ => 1) = {uSq} := by
    ext u
    constructor
    · intro ⟨hu_Ω, hu_0⟩
      have hcc : IsCentralConfiguration (fun _ => 1) (embed u) :=
        (ccMap_eq_zero_iff hu_Ω (fun _ => one_pos)).mp hu_0
      obtain ⟨a, b, ha, heq⟩ := equal_mass_convex_cc_equiv_square hcc hu_Ω
      have hb : b = 0 := by have h0 := heq 0; simp [stdSquare] at h0; exact h0.symm
      have ha1 : a = 1 := by have h1 := heq 1; simp [stdSquare, hb] at h1; exact h1.symm
      have hem : embed u = embed uSq := by
        funext i; rw [heq i, ha1, hb, hsq_eq]; ring
      exact Set.mem_singleton_iff.mpr (embed_injective hem)
    · rintro rfl
      have hΩ : uSq ∈ Ω := by change ConvexInOrder (embed uSq); rw [hsq_eq]; exact stdSquare_convexInOrder
      have hcc : IsCentralConfiguration (fun _ => 1) (embed uSq) := by rw [hsq_eq]; exact stdSquare_isCC
      exact ⟨hΩ, (ccMap_eq_zero_iff hΩ (fun _ => one_pos)).mpr hcc⟩
  rw [hfib_eq, Set.ncard_singleton]
theorem fiber_card_eq_one {m : Fin 4 → ℝ} (hm : m ∈ M) : (fiber m).ncard = 1 := by
  let U₁ : Set (Fin 4 → ℝ) := {m ∈ M | (fiber m).ncard = 1}
  let U₂ : Set (Fin 4 → ℝ) := {m ∈ M | (fiber m).ncard ≠ 1}
  have hU₁_open : IsOpen U₁ := by
    rw [isOpen_iff_forall_mem_open]
    intro m₀ ⟨hm₀, hcard⟩
    obtain ⟨V, hV_open, hm₀_V, hV_M, hV_eq⟩ := fiber_card_locally_const hm₀
    exact ⟨V, fun m hm => ⟨hV_M hm, (hV_eq m hm).trans hcard⟩, hV_open, hm₀_V⟩
  have hU₂_open : IsOpen U₂ := by
    rw [isOpen_iff_forall_mem_open]
    intro m₀ ⟨hm₀, hcard⟩
    obtain ⟨V, hV_open, hm₀_V, hV_M, hV_eq⟩ := fiber_card_locally_const hm₀
    exact ⟨V, fun m hm => ⟨hV_M hm, fun h => hcard ((hV_eq m hm).symm.trans h)⟩, hV_open, hm₀_V⟩
  have hcov : M ⊆ U₁ ∪ U₂ := fun m' hm' => by
    by_cases h : (fiber m').ncard = 1
    · exact Or.inl ⟨hm', h⟩
    · exact Or.inr ⟨hm', h⟩
  have hne₁ : (M ∩ U₁).Nonempty := ⟨fun _ => 1, fun _ => one_pos, fun _ => one_pos, fiber_card_equal_mass⟩
  by_contra hne
  have hne₂ : (M ∩ U₂).Nonempty := ⟨m, hm, hm, hne⟩
  have hdisj : (M ∩ (U₁ ∩ U₂)).Nonempty :=
    isConnected_M.isPreconnected U₁ U₂ hU₁_open hU₂_open hcov hne₁ hne₂
  rcases hdisj with ⟨m', _, ⟨_, h1⟩, ⟨_, h2⟩⟩
  exact h2 h1
theorem main_proof :
    ∀ m : Fin 4 → ℝ, (∀ i, 0 < m i) →
      ∃ q, IsCentralConfiguration m q ∧ ConvexInOrder q ∧
        ∀ q', IsCentralConfiguration m q' → ConvexInOrder q' →
          ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q' i = a * q i + b := by
  intro m hm
  have hcard : (fiber m).ncard = 1 := fiber_card_eq_one hm
  obtain ⟨u, hfib_eq⟩ := Set.ncard_eq_one.mp hcard
  have hu_mem : u ∈ fiber m := hfib_eq.symm ▸ Set.mem_singleton u
  have hu_cc : IsCentralConfiguration m (embed u) := (ccMap_eq_zero_iff hu_mem.1 hm).mp hu_mem.2
  refine ⟨embed u, hu_cc, hu_mem.1, ?_⟩
  intro q' hcc' hq'
  obtain ⟨u', ⟨hu'_Ω, a, b, ha, hq'_eq⟩, _⟩ := exists_unique_embed_of_convex hq'
  have hu'_cc : IsCentralConfiguration m (embed u') :=
    (cc_sim hm a b ha).mp (by simpa only [← hq'_eq] using hcc')
  have hu'_mem : u' ∈ fiber m := ⟨hu'_Ω, (ccMap_eq_zero_iff hu'_Ω hm).mpr hu'_cc⟩
  have hu'_eq : u' = u := Set.mem_singleton_iff.mp (hfib_eq ▸ hu'_mem)
  rw [hu'_eq] at hq'_eq
  exact ⟨a, b, ha, hq'_eq⟩
end ARXIV2303_00201
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_00201.main :=
  ARXIV2303_00201.main_proof
