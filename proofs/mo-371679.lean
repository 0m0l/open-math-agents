import OMAStatements.S_mo_371679
import Mathlib
-- Credit: @pankajarm

open Set Real Filter Function
open scoped Topology ContDiff

namespace X289w3B
open OMA.S_mo_371679

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma window_nn (t : ℝ) : 0 ≤ window t := window.nonneg
lemma window_le (t : ℝ) : window t ≤ 1 := window.le_one
lemma belt_nn (t : ℝ) : 0 ≤ belt t := belt.nonneg
lemma belt_le (t : ℝ) : belt t ≤ 1 := belt.le_one

lemma window_zero {t : ℝ} (ht : t ≤ 1/4 ∨ 3/4 ≤ t) : window t = 0 := by
  apply window.zero_of_le_dist
  show (1/4 : ℝ) ≤ dist t (1/2)
  rw [Real.dist_eq]
  rcases ht with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

lemma window_one {t : ℝ} (h1 : 3/8 ≤ t) (h2 : t ≤ 5/8) : window t = 1 := by
  apply window.one_of_mem_closedBall
  show dist t (1/2) ≤ (1/8 : ℝ)
  rw [Real.dist_eq, abs_le]; constructor <;> linarith

lemma belt_one {t : ℝ} (h1 : 1/8 ≤ t) (h2 : t ≤ 7/8) : belt t = 1 := by
  apply belt.one_of_mem_closedBall
  show dist t (1/2) ≤ (3/8 : ℝ)
  rw [Real.dist_eq, abs_le]; constructor <;> linarith

lemma R_nonneg {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : 0 ≤ R r := by
  unfold R
  apply div_nonneg _ pi_pos.le
  apply sin_nonneg_of_nonneg_of_le_pi (by positivity)
  nlinarith [pi_pos]

lemma R_lower {r : ℝ} (h0 : 13/64 ≤ r) (h1 : r ≤ 51/64) : 1/8 ≤ R r := by
  unfold R
  rw [le_div_iff₀ pi_pos]
  have hpi := pi_lt_d2
  have hpi0 := pi_pos
  rcases le_total r (1/2) with h | h
  · have := mul_le_sin (x := π * r) (by positivity) (by nlinarith)
    have e : 2 / π * (π * r) = 2 * r := by field_simp
    rw [e] at this
    nlinarith
  · have := mul_le_sin (x := π * (1 - r)) (by nlinarith) (by nlinarith)
    have e : 2 / π * (π * (1 - r)) = 2 * (1 - r) := by field_simp
    rw [e] at this
    have e2 : sin (π * (1 - r)) = sin (π * r) := by
      rw [mul_sub, mul_one, sin_pi_sub]
    rw [e2] at this
    nlinarith

lemma R_zero : R 0 = 0 := by simp [R]
lemma R_one : R 1 = 0 := by simp [R]

lemma lapse_le {h : E → ℝ} (hs : ∀ z, |h z| ≤ 1/16) (q : Spatial E) (u : ℝ) :
    lapse h q u ≤ 17/16 := by
  unfold lapse
  have h1 := window_nn u; have h2 := window_le u
  have h3 := belt_nn (rad q u); have h4 := belt_le (rad q u)
  have h5 := abs_le.mp (hs (dir q u))
  have : window u * belt (rad q u) * h (dir q u) ≤ 1/16 := by
    have hw : 0 ≤ window u * belt (rad q u) := mul_nonneg h1 h3
    have hw1 : window u * belt (rad q u) ≤ 1 := by nlinarith
    nlinarith
  linarith

lemma lapse_le_pos {h : E → ℝ} (q : Spatial E) (u : ℝ) :
    lapse h q u ≤ 1 + max (h (dir q u)) 0 := by
  unfold lapse
  have h1 := window_nn u; have h2 := window_le u
  have h3 := belt_nn (rad q u); have h4 := belt_le (rad q u)
  have hw : 0 ≤ window u * belt (rad q u) := mul_nonneg h1 h3
  have hw1 : window u * belt (rad q u) ≤ 1 := by nlinarith
  have := le_max_left (h (dir q u)) 0
  have := le_max_right (h (dir q u)) 0
  nlinarith

lemma alg1 {x y c K : ℝ} (hc : 0 ≤ c) (hK : c ≤ K) (hK0 : 0 < K) (h : x^2 + y^2 ≤ c^2) :
    x ≤ c - y^2 / (2 * K) := by
  have hy : y^2 ≤ c^2 := by nlinarith [sq_nonneg x]
  have e1 : y^2 / (2 * K) ≤ c / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  by_contra hx
  push Not at hx
  set v := c - y^2 / (2 * K) with hv
  have hv0 : 0 ≤ v := by linarith
  have hx2 : v^2 < x^2 := by nlinarith
  have e2 : v^2 = c^2 - c * y^2 / K + (y^2 / (2*K))^2 := by
    rw [hv]; field_simp; ring
  have e3 : c * y^2 / K ≤ y^2 := by
    rw [div_le_iff₀ hK0]; nlinarith [sq_nonneg y]
  nlinarith [sq_nonneg (y^2 / (2*K))]


lemma sumlemma (m : ℕ) (hm : 1 ≤ m) (γ δ η₀ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1/512)
    (x y d : ℕ → ℝ) (hy : ∀ k, 0 ≤ y k) (hd0 : ∀ k, 0 ≤ d k)
    (hd : ∀ k < 2 * m, d k ≤ 2 * ∑ j ∈ Finset.range (2 * m), y j)
    (hx : ∀ k < 2 * m, x k ≤ ((1 + γ * (d k + 17/2 * (1 / (4 * m)))^2 -
      (if k = m then η₀ else 0)) - δ) * (1 / (4 * m)) - m / 64 * (y k)^2) :
    ∑ k ∈ Finset.range (2 * m), x k ≤ (1 - δ) / 2 + 1 / m^2 - η₀ / (4 * m) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  set D : ℝ := 1 / (4 * m) with hD
  have hD0 : 0 < D := by positivity
  have hDm : D * (4 * m) = 1 := by rw [hD]; field_simp
  set Y := ∑ j ∈ Finset.range (2 * m), y j with hY
  set Sy := ∑ j ∈ Finset.range (2 * m), (y j)^2 with hSy
  have hCS : Y^2 ≤ 2 * m * Sy := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.range (2 * m)) (f := y)
    simpa using this
  have hSy0 : 0 ≤ Sy := Finset.sum_nonneg (fun j _ => sq_nonneg (y j))
  have hY0 : 0 ≤ Y := Finset.sum_nonneg (fun j _ => hy j)
  have h1 : ∑ k ∈ Finset.range (2 * m), x k ≤ ∑ k ∈ Finset.range (2 * m),
      ((1 - δ) * D + 2 * γ * D * (d k)^2 + γ * D * (2 * (17/2 * D)^2) -
        (if k = m then η₀ else 0) * D - m / 64 * (y k)^2) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hxk := hx k hk'
    have hsq : (d k + 17/2 * D)^2 ≤ 2 * (d k)^2 + 2 * (17/2 * D)^2 := by
      nlinarith [sq_nonneg (d k - 17/2 * D)]
    have : γ * D * (d k + 17/2 * D)^2 ≤ γ * D * (2 * (d k)^2 + 2 * (17/2 * D)^2) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have e0 : ((1 + γ * (d k + 17/2 * D)^2 - (if k = m then η₀ else 0)) - δ) * D =
      (1 - δ) * D + γ * D * (d k + 17/2 * D)^2 - (if k = m then η₀ else 0) * D := by ring
    rw [e0] at hxk
    linarith
  have h2 : ∀ k ∈ Finset.range (2 * m), (d k)^2 ≤ 4 * Y^2 := by
    intro k hk
    have := hd k (Finset.mem_range.mp hk)
    nlinarith [hd0 k]
  have h3 : ∑ k ∈ Finset.range (2 * m), (d k)^2 ≤ 2 * m * (4 * Y^2) := by
    calc ∑ k ∈ Finset.range (2 * m), (d k)^2 ≤ ∑ k ∈ Finset.range (2 * m), 4 * Y^2 :=
          Finset.sum_le_sum h2
      _ = 2 * m * (4 * Y^2) := by simp
  have hite : ∑ k ∈ Finset.range (2 * m), (if k = m then η₀ else 0) * D = η₀ * D := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; simp [hb]
    · intro hm'; exfalso; exact hm' (Finset.mem_range.mpr (by omega))
  have e : ∑ k ∈ Finset.range (2 * m),
      ((1 - δ) * D + 2 * γ * D * (d k)^2 + γ * D * (2 * (17/2 * D)^2) -
        (if k = m then η₀ else 0) * D - m / 64 * (y k)^2) =
      2 * m * ((1 - δ) * D) + 2 * γ * D * (∑ k ∈ Finset.range (2 * m), (d k)^2)
        + 2 * m * (γ * D * (2 * (17/2 * D)^2)) - η₀ * D - m / 64 * Sy := by
    have hE : ∑ k ∈ Finset.range (2 * m), (m:ℝ) / 64 * (y k)^2 = m / 64 * Sy := by
      rw [hSy, Finset.mul_sum]
    have hB : ∑ k ∈ Finset.range (2 * m), 2 * γ * D * (d k)^2 =
        2 * γ * D * ∑ k ∈ Finset.range (2 * m), (d k)^2 := by
      rw [Finset.mul_sum]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, hite, hE, hB, Finset.sum_const,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  rw [e] at h1
  have h4 : 2 * γ * D * (∑ k ∈ Finset.range (2 * m), (d k)^2) ≤ m / 64 * Sy := by
    calc 2 * γ * D * (∑ k ∈ Finset.range (2 * m), (d k)^2)
        ≤ 2 * γ * D * (2 * m * (4 * Y^2)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ 2 * γ * D * (2 * m * (4 * (2 * m * Sy))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
      _ = 8 * γ * (D * (4 * m)) * m * Sy := by ring
      _ ≤ m / 64 * Sy := by rw [hDm]; nlinarith [mul_nonneg hm0.le hSy0]
  have h5 : 2 * m * (γ * D * (2 * (17/2 * D)^2)) ≤ 1 / m^2 := by
    have e5 : 2 * m * (γ * D * (2 * (17/2 * D)^2)) = γ * (289 / 64) * (D * (4 * m)) ^ 3 / m^2 := by
      field_simp; ring
    rw [e5, hDm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have e6 : 2 * m * ((1 - δ) * D) = (1 - δ) / 2 := by
    have : 2 * m * ((1 - δ) * D) = (1 - δ) * (D * (4 * m)) / 2 := by ring
    rw [this, hDm]; ring
  have e7 : η₀ * D = η₀ / (4 * m) := by rw [hD]; ring
  linarith


lemma tele0 (x : ℕ → E) (k : ℕ) :
    ‖x k - x 0‖ ≤ ∑ j ∈ Finset.range k, ‖x (j+1) - x j‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have := norm_add_le (x (k+1) - x k) (x k - x 0)
    rw [show x (k+1) - x k + (x k - x 0) = x (k+1) - x 0 by abel] at this
    linarith

lemma tele {x : ℕ → E} {n k : ℕ} (hk : k ≤ n) :
    ‖x k - x 0‖ ≤ ∑ j ∈ Finset.range n, ‖x (j+1) - x j‖ :=
  (tele0 x k).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
    (fun _ _ _ => norm_nonneg _))

section adm
variable {h : E → ℝ} {δ : ℝ} {q : Spatial E}

lemma adm_R_nn (hq : Admissible h δ q) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : 0 ≤ R (rad q u) := by
  obtain ⟨-, -, -, hrng, -⟩ := hq
  obtain ⟨⟨h0, h1⟩, -⟩ := hrng u hu
  exact R_nonneg h0 h1

lemma adm_rad_lip (hs : ∀ z, |h z| ≤ 1/16) (hq : Admissible h δ q) {s t : ℝ} (hs0 : 0 ≤ s)
    (hst : s ≤ t) (ht1 : t ≤ 1) :
    δ ≤ 17/16 ∧ |rad q t - rad q s| ≤ (17/16 - δ) * (t - s) := by
  have hq' := hq
  obtain ⟨hδ, -, -, -, hch⟩ := hq
  obtain ⟨hL, hc⟩ := hch s t hs0 hst ht1 0 (17/16) le_rfl (fun u hu =>
    ⟨adm_R_nn hq' ⟨by linarith [hu.1], by linarith [hu.2]⟩, lapse_le hs q u⟩)
  refine ⟨hL, abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ‖dir q t - dir q s‖]) ?_⟩
  nlinarith

lemma adm_outer (hq : Admissible h δ q) {s t : ℝ} (hs0 : 0 ≤ s)
    (hst : s ≤ t) (ht1 : t ≤ 1) (hw : t ≤ 1/4 ∨ 3/4 ≤ s) :
    rad q t - rad q s ≤ (1 - δ) * (t - s) := by
  have hq' := hq
  obtain ⟨hδ, -, -, -, hch⟩ := hq
  obtain ⟨hL, hc⟩ := hch s t hs0 hst ht1 0 1 le_rfl (fun u hu => by
    refine ⟨adm_R_nn hq' ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
    unfold lapse
    rw [window_zero (by rcases hw with h | h; left; linarith [hu.2]; right; linarith [hu.1])]
    simp)
  have := abs_le_of_sq_le_sq (a := rad q t - rad q s) (b := (1 - δ) * (t - s))
    (by nlinarith [sq_nonneg ‖dir q t - dir q s‖]) (by nlinarith)
  exact (abs_le.mp this).2

lemma adm_rad_range (hs : ∀ z, |h z| ≤ 1/16) (hq : Admissible h δ q) {u : ℝ}
    (h1 : 1/4 ≤ u) (h2 : u ≤ 3/4) : 13/64 ≤ rad q u ∧ rad q u ≤ 51/64 := by
  have hq' := hq
  obtain ⟨hδ, hr0, hr1, -, -⟩ := hq
  obtain ⟨_, a1⟩ := adm_rad_lip hs hq' (s := 0) (t := u) le_rfl (by linarith) (by linarith)
  obtain ⟨_, a2⟩ := adm_rad_lip hs hq' (s := u) (t := 1) (by linarith) (by linarith) le_rfl
  rw [hr0] at a1; rw [hr1] at a2
  have b1 := (abs_le.mp a1).2
  have b2 := (abs_le.mp a2).2
  constructor <;> nlinarith

lemma adm_dir_unit (hs : ∀ z, |h z| ≤ 1/16) (hq : Admissible h δ q) {u : ℝ}
    (h1 : 1/4 ≤ u) (h2 : u ≤ 3/4) : ‖dir q u‖ = 1 := by
  have hq' := hq
  obtain ⟨hδ, hr0, hr1, hrng, -⟩ := hq
  obtain ⟨a1, a2⟩ := adm_rad_range hs hq' h1 h2
  have hR := R_lower a1 a2
  have hrow := (hrng u ⟨by linarith, by linarith⟩).2
  unfold dir
  rw [norm_smul, hrow, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith)]
  exact inv_mul_cancel₀ (by linarith)

lemma adm_dir_lip (hs : ∀ z, |h z| ≤ 1/16) (hq : Admissible h δ q) {s t : ℝ} (hs0 : 1/4 ≤ s)
    (hst : s ≤ t) (ht1 : t ≤ 3/4) :
    ‖dir q t - dir q s‖ ≤ 17/2 * (t - s) := by
  have hq' := hq
  obtain ⟨hδ, -, -, -, hch⟩ := hq
  obtain ⟨hL, hc⟩ := hch s t (by linarith) hst (by linarith) (1/8) (17/16) (by norm_num)
    (fun u hu => ⟨R_lower (adm_rad_range hs hq' (by linarith [hu.1]) (by linarith [hu.2])).1
      (adm_rad_range hs hq' (by linarith [hu.1]) (by linarith [hu.2])).2, lapse_le hs q u⟩)
  have hy := norm_nonneg (dir q t - dir q s)
  have g0 : 0 ≤ (17/16 - δ) * (t - s) := mul_nonneg (by linarith) (by linarith)
  have g1 : (17/16 - δ) * (t - s) ≤ 17/16 * (t - s) := by nlinarith
  have g2 := pow_le_pow_left₀ g0 g1 2
  have : (1/8 * ‖dir q t - dir q s‖)^2 ≤ (17/16 * (t - s))^2 := by
    nlinarith [sq_nonneg (rad q t - rad q s)]
  have := abs_le_of_sq_le_sq this (by nlinarith)
  rw [abs_of_nonneg (by positivity)] at this
  linarith

lemma adm_piece (hs : ∀ z, |h z| ≤ 1/16) (hq : Admissible h δ q) {s t L : ℝ} (hs0 : 1/4 ≤ s)
    (hst : s < t) (ht1 : t ≤ 3/4) (hL2 : L ≤ 2) (hlap : ∀ u ∈ Icc s t, lapse h q u ≤ L) :
    rad q t - rad q s ≤ (L - δ) * (t - s) - ‖dir q t - dir q s‖^2 / (256 * (t - s)) := by
  have hq' := hq
  obtain ⟨hδ, -, -, -, hch⟩ := hq
  obtain ⟨hL, hc⟩ := hch s t (by linarith) hst.le (by linarith) (1/8) L (by norm_num)
    (fun u hu => ⟨R_lower (adm_rad_range hs hq' (by linarith [hu.1]) (by linarith [hu.2])).1
      (adm_rad_range hs hq' (by linarith [hu.1]) (by linarith [hu.2])).2, hlap u hu⟩)
  have := alg1 (x := rad q t - rad q s) (y := 1/8 * ‖dir q t - dir q s‖)
    (c := (L - δ) * (t - s)) (K := 2 * (t - s)) (by nlinarith) (by nlinarith) (by linarith)
    (by nlinarith)
  have e : (1/8 * ‖dir q t - dir q s‖)^2 / (2 * (2 * (t - s))) =
      ‖dir q t - dir q s‖^2 / (256 * (t - s)) := by
    field_simp; ring
  linarith


theorem key (hs : ∀ z, |h z| ≤ 1/16) (hq : Admissible h δ q) (C : Set E) (hC : mid q ∈ C)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1/512)
    (hhC : ∀ z : E, ‖z‖ = 1 → h z ≤ γ * Metric.infDist z C ^ 2)
    (η₀ ρ : ℝ) (hη : 0 ≤ η₀)
    (hloss : η₀ = 0 ∨ ∀ z, dist z (mid q) < ρ → h z ≤ -η₀)
    (m : ℕ) (hm : 2 ≤ m) (hmρ : 17/2 * (1 / (4 * m)) < ρ) :
    δ + η₀ / (4 * m) ≤ 1 / m^2 := by
  have hq' := hq
  obtain ⟨hδ, hr0, hr1, -, -⟩ := hq
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  set D : ℝ := 1 / (4 * m) with hD
  have hD0 : 0 < D := by positivity
  have hD8 : D ≤ 1/8 := by
    rw [hD, div_le_iff₀ (by positivity)]; linarith
  have hDm : D * m = 1/4 := by rw [hD]; field_simp
  let t : ℕ → ℝ := fun k => 1/4 + k * D
  have ht0 : t 0 = 1/4 := by simp [t]
  have htm : t m = 1/2 := by show 1/4 + (m:ℝ) * D = 1/2; linarith
  have ht2m : t (2 * m) = 3/4 := by
    show 1/4 + ((2 * m : ℕ):ℝ) * D = 3/4; push_cast; linarith
  have htlo : ∀ k, 1/4 ≤ t k := fun k => by
    show 1/4 ≤ 1/4 + (k:ℝ) * D; have : (0:ℝ) ≤ k * D := by positivity
    linarith
  have hthi : ∀ k ≤ 2 * m, t k ≤ 3/4 := fun k hk => by
    show 1/4 + (k:ℝ) * D ≤ 3/4
    have : (k:ℝ) ≤ 2 * m := by exact_mod_cast hk
    nlinarith
  have htsucc : ∀ k, t (k+1) = t k + D := fun k => by
    show 1/4 + ((k+1 : ℕ):ℝ) * D = 1/4 + (k:ℝ) * D + D; push_cast; ring
  have hmid : mid q = dir q (t m) := by rw [htm]; rfl
  -- unit and bounds
  have hunit : ∀ u, 1/4 ≤ u → u ≤ 3/4 → ‖dir q u‖ = 1 := fun u h1 h2 =>
    adm_dir_unit hs hq' h1 h2
  have hmidunit : ‖mid q‖ = 1 := by rw [hmid]; exact hunit _ (htlo m) (hthi m (by omega))
  let d : ℕ → ℝ := fun k => Metric.infDist (dir q (t k)) C
  let y : ℕ → ℝ := fun k => ‖dir q (t (k+1)) - dir q (t k)‖
  let x : ℕ → ℝ := fun k => rad q (t (k+1)) - rad q (t k)
  have hdle2 : ∀ k ≤ 2 * m, d k ≤ 2 := fun k hk => by
    have := Metric.infDist_le_dist_of_mem (x := dir q (t k)) hC
    rw [dist_eq_norm] at this
    have := norm_sub_le (dir q (t k)) (mid q)
    rw [hunit _ (htlo k) (hthi k hk), hmidunit] at this
    linarith
  have hsum := sumlemma m (by omega) γ δ η₀ hγ0 hγ x y d (fun k => norm_nonneg _)
    (fun k => Metric.infDist_nonneg) ?hd ?hx
  · have e : ∑ k ∈ Finset.range (2 * m), x k = rad q (3/4) - rad q (1/4) := by
      rw [Finset.sum_range_sub (fun k => rad q (t k)), ht2m, ht0]
    rw [e] at hsum
    have o1 := adm_outer hq' (s := 0) (t := 1/4) le_rfl (by norm_num) (by norm_num) (Or.inl le_rfl)
    have o2 := adm_outer hq' (s := 3/4) (t := 1) (by norm_num) (by norm_num) le_rfl (Or.inr le_rfl)
    rw [hr0] at o1; rw [hr1] at o2
    linarith
  · intro k hk
    have h1 : d k ≤ dist (dir q (t k)) (mid q) := Metric.infDist_le_dist_of_mem hC
    rw [hmid, dist_eq_norm] at h1
    have a1 := tele (x := fun j => dir q (t j)) (n := 2 * m) (k := k) hk.le
    have a2 := tele (x := fun j => dir q (t j)) (n := 2 * m) (k := m) (by omega)
    have a3 := norm_sub_le (dir q (t k) - dir q (t 0)) (dir q (t m) - dir q (t 0))
    rw [show dir q (t k) - dir q (t 0) - (dir q (t m) - dir q (t 0)) =
      dir q (t k) - dir q (t m) by abel] at a3
    linarith
  · intro k hk
    have hk1 : t (k+1) ≤ 3/4 := hthi (k+1) (by omega)
    have hlapk : ∀ u ∈ Icc (t k) (t (k+1)),
        lapse h q u ≤ (1 + γ * (d k + 17/2 * D)^2 - (if k = m then η₀ else 0)) := by
      intro u hu
      have hu1 : 1/4 ≤ u := le_trans (htlo k) hu.1
      have hu2 : u ≤ 3/4 := le_trans hu.2 hk1
      have hdist : ‖dir q u - dir q (t k)‖ ≤ 17/2 * D := by
        have := adm_dir_lip hs hq' (htlo k) hu.1 hu2
        have : u - t k ≤ D := by rw [htsucc] at hu; linarith [hu.2]
        nlinarith
      have hgen : lapse h q u ≤ 1 + γ * (d k + 17/2 * D)^2 := by
        have l1 := lapse_le_pos (h := h) q u
        have l2 := hhC (dir q u) (hunit u hu1 hu2)
        have l3 : Metric.infDist (dir q u) C ≤ d k + 17/2 * D := by
          have := Metric.infDist_le_infDist_add_dist (x := dir q u) (y := dir q (t k)) (s := C)
          rw [dist_eq_norm] at this
          simp only [d]; linarith
        have l4 : Metric.infDist (dir q u) C ^ 2 ≤ (d k + 17/2 * D)^2 :=
          pow_le_pow_left₀ Metric.infDist_nonneg l3 2
        have l5 : max (h (dir q u)) 0 ≤ γ * (d k + 17/2 * D)^2 := by
          apply max_le
          · nlinarith
          · positivity
        linarith
      by_cases hkm : k = m
      · rw [if_pos hkm]
        rcases hloss with h0 | hl
        · rw [h0]; linarith
        · subst hkm
          have hw : window u = 1 := window_one (by rw [htm] at hu; linarith [hu.1])
            (by rw [htsucc, htm] at hu; linarith [hu.2])
          have hr := adm_rad_range hs hq' hu1 hu2
          have hb : belt (rad q u) = 1 := belt_one (by linarith [hr.1]) (by linarith [hr.2])
          have hz : dist (dir q u) (mid q) < ρ := by
            rw [hmid, dist_eq_norm]; linarith
          have := hl _ hz
          unfold lapse
          rw [hw, hb]
          nlinarith [sq_nonneg (d k + 17/2 * D)]
      · rw [if_neg hkm]; linarith
    have hL2 : 1 + γ * (d k + 17/2 * D)^2 - (if k = m then η₀ else 0) ≤ 2 := by
      have hite : 0 ≤ (if k = m then η₀ else 0) := by split_ifs <;> linarith
      have := hdle2 k hk.le
      have hd0 : 0 ≤ d k := Metric.infDist_nonneg
      have : (d k + 17/2 * D)^2 ≤ 16 := by nlinarith
      nlinarith
    have := adm_piece hs hq' (htlo k) (by rw [htsucc]; linarith) hk1 hL2 hlapk
    rw [htsucc] at this
    have e : ‖dir q (t k + D) - dir q (t k)‖ ^ 2 / (256 * (t k + D - t k)) =
        m / 64 * ‖dir q (t k + D) - dir q (t k)‖ ^ 2 := by
      rw [show t k + D - t k = D by ring, hD]; field_simp; ring
    rw [e, show t k + D - t k = D by ring] at this
    show rad q (t (k+1)) - rad q (t k) ≤
      ((1 + γ * (d k + 17 / 2 * D) ^ 2 - (if k = m then η₀ else 0)) - δ) * D -
        m / 64 * ‖dir q (t (k+1)) - dir q (t k)‖ ^ 2
    rw [htsucc]
    linarith


theorem cor_chron (hs : ∀ z, |h z| ≤ 1/16) (hq : Admissible h δ q) (hδ : 0 < δ) (C : Set E)
    (hC : mid q ∈ C) (hhC : ∀ z : E, ‖z‖ = 1 → h z ≤ 1/512 * Metric.infDist z C ^ 2) :
    False := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  set m := n + 3 with hmdef
  have hm : 2 ≤ m := by omega
  have hmr : (m:ℝ) = n + 3 := by rw [hmdef]; push_cast; ring
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have := key hs hq C hC (1/512) (by norm_num) le_rfl hhC 0 1 le_rfl (Or.inl rfl) m hm
    (by
      rw [hmr]
      have : (1:ℝ) / (4 * (n + 3)) ≤ 1/12 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith)
  rw [zero_div, add_zero, hmr] at this
  have h1 : 1 / δ < n + 3 := by linarith
  rw [div_lt_iff₀ hδ] at h1
  have h2 : 1 / ((n:ℝ) + 3)^2 < δ := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  linarith

theorem cor_causal (hs : ∀ z, |h z| ≤ 1/16) (hq : Admissible h δ q) (C : Set E)
    (hC : mid q ∈ C) (hhC : ∀ z : E, ‖z‖ = 1 → h z ≤ 1/512 * Metric.infDist z C ^ 2)
    (ρ η : ℝ) (hρ : 0 < ρ) (hη : 0 < η) (hl : ∀ z, dist z (mid q) < ρ → h z ≤ -η) :
    False := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / η + 17 / (8 * ρ))
  set m := n + 3 with hmdef
  have hm : 2 ≤ m := by omega
  have hmr : (m:ℝ) = n + 3 := by rw [hmdef]; push_cast; ring
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have a1 : 0 ≤ 4 / η := by positivity
  have a2 : 0 ≤ 17 / (8 * ρ) := by positivity
  have h1 : 4 / η < n + 3 := by linarith
  have h2 : 17 / (8 * ρ) < n + 3 := by linarith
  rw [div_lt_iff₀ hη] at h1
  rw [div_lt_iff₀ (by positivity)] at h2
  have := key hs hq C hC (1/512) (by norm_num) le_rfl hhC η ρ hη.le (Or.inr hl) m hm
    (by rw [hmr, mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith)
  rw [hmr] at this
  have hδ : 0 ≤ δ := hq.1
  have h3 : 1 / ((n:ℝ) + 3)^2 < η / (4 * (n + 3)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  linarith

end adm


lemma lipbound [FiniteDimensional ℝ E] (g : E → ℝ) (hg : ContDiff ℝ 1 g)
    (hg1 : ∀ z, |g z| ≤ 1) (U : Set E) (hgU : ∀ z, z ∉ U → g z = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : E, ‖z‖ = 1 → Uᶜ.Nonempty → |g z| ≤ M * Metric.infDist z Uᶜ := by
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0:E) 2).exists_bound_of_continuousOn
    ((hg.continuous_fderiv one_ne_zero).continuousOn)
  set M := max M1 1 with hM
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨M, hM0.le, ?_⟩
  intro z hz hne
  set d := Metric.infDist z Uᶜ with hd
  have hd0 : 0 ≤ d := Metric.infDist_nonneg
  by_cases hd1 : 1 ≤ d
  · calc |g z| ≤ 1 := hg1 z
      _ ≤ M * d := by nlinarith [le_max_right M1 1]
  push Not at hd1
  apply le_of_forall_pos_le_add
  intro ε hε
  set ε' := min (ε / M) ((1 - d)/2) with hε'def
  have hε' : 0 < ε' := lt_min (by positivity) (by linarith)
  have hε'1 : ε' ≤ ε / M := min_le_left _ _
  have hε'2 : ε' ≤ (1 - d)/2 := min_le_right _ _
  obtain ⟨w, hw, hzw⟩ := (Metric.infDist_lt_iff hne).mp (show d < d + ε' by linarith)
  have hgw : g w = 0 := hgU w hw
  have hzball : z ∈ Metric.closedBall (0:E) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right, hz]; norm_num
  have hwball : w ∈ Metric.closedBall (0:E) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have := norm_le_norm_add_norm_sub' w z
    rw [dist_eq_norm] at hzw
    have e : ‖w - z‖ = ‖z - w‖ := norm_sub_rev w z
    linarith
  have := (convex_closedBall (0:E) 2).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g) (C := M)
    (fun x _ => (hg.differentiable one_ne_zero) x) (fun x hx => (hM1 x hx).trans (le_max_left _ _))
    hwball hzball
  rw [hgw, sub_zero, Real.norm_eq_abs] at this
  rw [dist_eq_norm] at hzw
  have h2 : M * ε' ≤ ε := by
    calc M * ε' ≤ M * (ε / M) := mul_le_mul_of_nonneg_left hε'1 hM0.le
      _ = ε := by field_simp
  nlinarith

theorem fexists [FiniteDimensional ℝ E] (U K : Set E) (hU : IsOpen U) (hK : IsClosed K) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ (∀ z, |f z| ≤ 1/16) ∧
      (∀ z : E, ‖z‖ = 1 → Uᶜ.Nonempty → f z ≤ 1/512 * Metric.infDist z Uᶜ ^ 2) ∧
      (∀ z ∈ K, 0 ≤ f z) ∧ (∀ z ∈ U, z ∈ K → 0 < f z) ∧ (∀ z, z ∉ K → z ∉ U → f z < 0) := by
  obtain ⟨g, hgs, hgd, hgr⟩ := hU.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨k, hks, hkd, hkr⟩ := hK.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have hg01 : ∀ z, 0 ≤ g z ∧ g z ≤ 1 := fun z => hgr ⟨z, rfl⟩
  have hk01 : ∀ z, 0 ≤ k z ∧ k z ≤ 1 := fun z => hkr ⟨z, rfl⟩
  have hgU : ∀ z, z ∉ U → g z = 0 := fun z hz => by
    rw [← hgs] at hz; exact Function.notMem_support.mp hz
  have hgU' : ∀ z, z ∈ U → g z ≠ 0 := fun z hz => by
    rw [← hgs] at hz; exact hz
  have hkK : ∀ z, z ∈ K → k z = 0 := fun z hz => by
    have : z ∉ Kᶜ := fun h => h hz
    rw [← hks] at this; exact Function.notMem_support.mp this
  have hkK' : ∀ z, z ∉ K → k z ≠ 0 := fun z hz => by
    have : z ∈ Kᶜ := hz
    rw [← hks] at this; exact this
  obtain ⟨M, hM0, hM⟩ := lipbound g (hgd.of_le (by exact_mod_cast le_top))
    (fun z => by rw [abs_le]; constructor <;> linarith [hg01 z]) U hgU
  set c : ℝ := 1 / (16 + 512 * M^2) with hc
  have hc0 : 0 < c := by positivity
  have hc16 : c ≤ 1/16 := by
    rw [hc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hcM : c * M^2 ≤ 1/512 := by
    rw [hc, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨fun z => c * (g z ^ 2 - k z ^ 2), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.mul ((hgd.pow 2).sub (hkd.pow 2))
  · intro z
    have := hg01 z; have := hk01 z
    rw [abs_le]; constructor <;> nlinarith
  · intro z hz hne
    have h1 := hM z hz hne
    rw [abs_of_nonneg (hg01 z).1] at h1
    have h2 : g z ^ 2 ≤ (M * Metric.infDist z Uᶜ)^2 :=
      pow_le_pow_left₀ (hg01 z).1 h1 2
    have := hk01 z
    have h3 : c * (g z ^ 2 - k z ^ 2) ≤ c * (M * Metric.infDist z Uᶜ)^2 := by
      apply mul_le_mul_of_nonneg_left _ hc0.le; nlinarith
    have h4 : c * (M * Metric.infDist z Uᶜ)^2 = (c * M^2) * Metric.infDist z Uᶜ ^ 2 := by ring
    have h5 : (c * M^2) * Metric.infDist z Uᶜ ^ 2 ≤ 1/512 * Metric.infDist z Uᶜ ^ 2 :=
      mul_le_mul_of_nonneg_right hcM (sq_nonneg _)
    linarith
  · intro z hz
    simp only [hkK z hz]
    apply mul_nonneg hc0.le
    nlinarith [sq_nonneg (g z)]
  · intro z hz hzK
    simp only [hkK z hzK]
    have := hgU' z hz
    have : 0 < g z ^ 2 := by positivity
    nlinarith
  · intro z hzK hzU
    simp only [hgU z hzU]
    have := hkK' z hzK
    have : 0 < k z ^ 2 := by positivity
    nlinarith


noncomputable def clampf (t : ℝ) : ℝ := max (3/8) (min t (5/8))
noncomputable def psi (t : ℝ) : ℝ := 4 * (clampf t - 3/8) - t
noncomputable def rr (κp t : ℝ) : ℝ := t + κp * psi t

lemma clamp_range (t : ℝ) : 3/8 ≤ clampf t ∧ clampf t ≤ 5/8 := by
  simp only [clampf, min_def, max_def]; split_ifs <;> constructor <;> linarith

lemma clamp_mono {s t : ℝ} (h : s ≤ t) : clampf s ≤ clampf t ∧ clampf t - clampf s ≤ t - s := by
  simp only [clampf, min_def, max_def]; split_ifs <;> constructor <;> linarith

lemma clamp_lo {t : ℝ} (h : t ≤ 3/8) : clampf t = 3/8 := by
  simp only [clampf, min_def, max_def]; split_ifs <;> linarith

lemma clamp_hi {t : ℝ} (h : 5/8 ≤ t) : clampf t = 5/8 := by
  simp only [clampf, min_def, max_def]; split_ifs <;> linarith

lemma clamp_le {t : ℝ} (h : 3/8 ≤ t) : clampf t ≤ t := by
  simp only [clampf, min_def, max_def]; split_ifs <;> linarith

lemma rr_diff (κp s t : ℝ) :
    rr κp t - rr κp s = (1 - κp) * (t - s) + 4 * κp * (clampf t - clampf s) := by
  unfold rr psi; ring

lemma rr_zero (κp : ℝ) : rr κp 0 = 0 := by
  unfold rr psi; rw [clamp_lo (by norm_num)]; ring

lemma rr_one (κp : ℝ) : rr κp 1 = 1 := by
  unfold rr psi; rw [clamp_hi (by norm_num)]; ring

lemma rr_near {κp t : ℝ} (h0 : 0 ≤ κp) (h1 : κp ≤ 1/64) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |rr κp t - t| ≤ 1/64 := by
  unfold rr psi
  have := clamp_range t
  have hp : |4 * (clampf t - 3/8) - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  rw [show t + κp * (4 * (clampf t - 3 / 8) - t) - t = κp * (4 * (clampf t - 3 / 8) - t) by ring,
    abs_mul, abs_of_nonneg h0]
  nlinarith [abs_nonneg (4 * (clampf t - 3/8) - t)]

lemma rr_cont (κp : ℝ) : Continuous (rr κp) := by
  unfold rr psi clampf; fun_prop

lemma R_pos {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : 0 < R r := by
  unfold R
  apply div_pos _ pi_pos
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  nlinarith [pi_pos]

lemma send_adm (h : E → ℝ) (a : ℝ) (ha0 : 0 < a) (z : E) (hz : ‖z‖ = 1) (P : ℝ)
    (hP0 : 0 ≤ P) (hP : a / 4 * P ≤ 1/64) (hhz : h z = a * P) (q : Spatial E)
    (hrad : ∀ t ∈ Icc (0:ℝ) 1, rad q t = rr (a / 4 * P) t)
    (hrow : ∀ t ∈ Icc (0:ℝ) 1, row q t = R (rad q t) • z) :
    Admissible h (a / 4 * P) q ∧ mid q = z := by
  set κp := a / 4 * P with hκp
  have hκ0 : 0 ≤ κp := by positivity
  have hdirz : ∀ t ∈ Icc (0:ℝ) 1, R (rad q t) ≠ 0 → dir q t = z := by
    intro t ht hR
    unfold dir; rw [hrow t ht, smul_smul, inv_mul_cancel₀ hR, one_smul]
  have hmono : ∀ s t, s ≤ t → rr κp s ≤ rr κp t := by
    intro s t hst
    have := rr_diff κp s t
    have := (clamp_mono hst).1
    nlinarith
  have hint : ∀ t, 0 < t → t < 1 → 0 < rr κp t ∧ rr κp t < 1 := by
    intro t h0 h1
    have a1 := rr_diff κp 0 t
    have a2 := rr_diff κp t 1
    rw [rr_zero] at a1; rw [rr_one] at a2
    have b1 := (clamp_mono h0.le).1
    have b2 := (clamp_mono h1.le).1
    constructor <;> nlinarith
  have hrange : ∀ t ∈ Icc (0:ℝ) 1, rad q t ∈ Icc (0:ℝ) 1 := by
    intro t ht
    rw [hrad t ht]
    have := hmono 0 t ht.1; have := hmono t 1 ht.2
    rw [rr_zero] at *; rw [rr_one] at *
    exact ⟨by linarith, by linarith⟩
  have hlap1 : ∀ u ∈ Icc (0:ℝ) 1, 1 ≤ lapse h q u := by
    intro u hu
    unfold lapse
    by_cases hw : window u = 0
    · rw [hw]; simp
    · have hu1 : 1/4 < u := by
        by_contra hc; push Not at hc; exact hw (window_zero (Or.inl hc))
      have hu2 : u < 3/4 := by
        by_contra hc; push Not at hc; exact hw (window_zero (Or.inr hc))
      have hr := hint u (by linarith) (by linarith)
      rw [← hrad u hu] at hr
      rw [hdirz u hu (R_pos hr.1 hr.2).ne', hhz]
      have := window_nn u; have := belt_nn (rad q u)
      have : 0 ≤ window u * belt (rad q u) * (a * P) := by positivity
      linarith
  have hlapmid : ∀ u, 3/8 ≤ u → u ≤ 5/8 → lapse h q u = 1 + a * P := by
    intro u h1 h2
    have hu : u ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    have hr := hint u (by linarith) (by linarith)
    have hn := rr_near hκ0 hP hu.1 hu.2
    rw [abs_le] at hn
    rw [← hrad u hu] at hr hn
    unfold lapse
    rw [hdirz u hu (R_pos hr.1 hr.2).ne', hhz, window_one h1 h2,
      belt_one (by linarith) (by linarith)]
    ring
  refine ⟨⟨hκ0, by rw [hrad 0 ⟨le_rfl, zero_le_one⟩, rr_zero],
    by rw [hrad 1 ⟨zero_le_one, le_rfl⟩, rr_one], ?_, ?_⟩, ?_⟩
  · intro t ht
    refine ⟨hrange t ht, ?_⟩
    rw [hrow t ht, norm_smul, hz, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (R_nonneg (hrange t ht).1 (hrange t ht).2)]
  · intro s t hs hst ht b L hb hbL
    have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs, by linarith⟩
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨by linarith, ht⟩
    have hL1 : 1 ≤ L := le_trans (hlap1 s hs') (hbL s ⟨le_rfl, hst⟩).2
    refine ⟨by linarith, ?_⟩
    have hdz : b ^ 2 * ‖dir q t - dir q s‖ ^ 2 = 0 := by
      rcases eq_or_lt_of_le hb with hb0 | hb0
      · rw [← hb0]; ring
      · have e1 := hdirz s hs' (by have := (hbL s ⟨le_rfl, hst⟩).1; linarith)
        have e2 := hdirz t ht' (by have := (hbL t ⟨hst, le_rfl⟩).1; linarith)
        rw [e1, e2, sub_self, norm_zero]; ring
    rw [hdz, add_zero, hrad t ht', hrad s hs', rr_diff]
    have hcm := clamp_mono hst
    have hΔ0 : 0 ≤ (1 - κp) * (t - s) + 4 * κp * (clampf t - clampf s) := by
      have : 0 ≤ (1 - κp) * (t - s) := mul_nonneg (by linarith) (by linarith)
      have : 0 ≤ 4 * κp * (clampf t - clampf s) := mul_nonneg (by positivity) (by linarith)
      linarith
    have hΔ : (1 - κp) * (t - s) + 4 * κp * (clampf t - clampf s) ≤ (L - κp) * (t - s) := by
      by_cases hl : clampf t - clampf s ≤ 0
      · have : 4 * κp * (clampf t - clampf s) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hl
        nlinarith
      · push Not at hl
        have hs58 : s < 5/8 := by
          by_contra hc; push Not at hc
          rw [clamp_hi hc, clamp_hi (by linarith)] at hl; linarith
        have ht38 : 3/8 < t := by
          by_contra hc; push Not at hc
          rw [clamp_lo hc, clamp_lo (by linarith)] at hl; linarith
        set u := max s (3/8) with hu
        have hu1 : s ≤ u := le_max_left _ _
        have hu2 : 3/8 ≤ u := le_max_right _ _
        have hu3 : u ≤ t := max_le hst ht38.le
        have hu4 : u ≤ 5/8 := max_le hs58.le (by norm_num)
        have hLu := (hbL u ⟨hu1, hu3⟩).2
        rw [hlapmid u hu2 hu4] at hLu
        have e4 : 4 * κp = a * P := by rw [hκp]; ring
        rw [e4]
        have : a * P * (clampf t - clampf s) ≤ a * P * (t - s) :=
          mul_le_mul_of_nonneg_left hcm.2 (by positivity)
        nlinarith
    exact pow_le_pow_left₀ hΔ0 hΔ 2
  · show dir q (1/2) = z
    have hm : (1/2 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hr := hint (1/2) (by norm_num) (by norm_num)
    rw [← hrad _ hm] at hr
    exact hdirz _ hm (R_pos hr.1 hr.2).ne'

theorem split_gen {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (B : Set Y)
    (s : X → Y) (hs : Continuous s) (m : Y → X) (hm : ContinuousOn m B)
    (hsA : ∀ x ∈ A, s x ∈ B) (hmB : ∀ y ∈ B, m y ∈ A) (hms : ∀ x ∈ A, m (s x) = x) :
    ∀ z : A, ∃ q : B, ∃ i : FundamentalGroup A z →* FundamentalGroup B q,
      ∃ r : FundamentalGroup B q →* FundamentalGroup A z, Function.LeftInverse r i := by
  intro z
  let S : C(A, B) := ⟨fun x => ⟨s x.1, hsA x.1 x.2⟩, by fun_prop⟩
  let M : C(B, A) := ⟨fun y => ⟨m y.1, hmB y.1 y.2⟩,
    (hm.domRestrict).subtype_mk _⟩
  have e : M (S z) = z := Subtype.ext (hms z.1 z.2)
  refine ⟨S z, FundamentalGroup.map S z, FundamentalGroup.mapOfEq M e, ?_⟩
  intro p
  rw [FundamentalGroup.mapOfEq_apply]
  induction p using Quotient.inductionOn with
  | h γ =>
    have h1 : (Path.Homotopic.Quotient.map ((FundamentalGroup.map S z) ⟦γ⟧) M).cast e.symm e.symm =
        ⟦((γ.map S.continuous).map M.continuous).cast e.symm e.symm⟧ := rfl
    rw [h1]
    congr 1
    ext t
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply]
    exact hms _ (γ t).2

lemma adm_zero {h : E → ℝ} {δ : ℝ} {q : Spatial E} (hq : Admissible h δ q) : Admissible h 0 q := by
  obtain ⟨hδ, h0, h1, hr, hch⟩ := hq
  refine ⟨le_rfl, h0, h1, hr, ?_⟩
  intro s t hs hst ht b L hb hbL
  obtain ⟨hL, hc⟩ := hch s t hs hst ht b L hb hbL
  refine ⟨by linarith, ?_⟩
  have g0 : 0 ≤ (L - δ) * (t - s) := mul_nonneg (by linarith) (by linarith)
  have g1 : (L - δ) * (t - s) ≤ (L - 0) * (t - s) := by nlinarith
  have := pow_le_pow_left₀ g0 g1 2
  linarith

noncomputable def sendC (κ : ℝ) (p : E → ℝ) (hp : Continuous p) : C(E × Clock, ℝ × E) :=
  ⟨fun x => (rr (κ * p x.1) (x.2 : ℝ), R (rr (κ * p x.1) (x.2 : ℝ)) • x.1), by
    unfold rr psi clampf R; fun_prop⟩

lemma mid_cont {h : E → ℝ} (hs : ∀ z, |h z| ≤ 1/16) : ContinuousOn mid (Causal h) := by
  have hev : Continuous (fun q : Spatial E => q (projIcc 0 1 zero_le_one (1/2))) :=
    continuous_eval_const _
  have e : (mid : Spatial E → E) = fun q => (R (q (projIcc 0 1 zero_le_one (1/2))).1)⁻¹ •
      (q (projIcc 0 1 zero_le_one (1/2))).2 := rfl
  rw [e]
  apply ContinuousOn.smul
  · apply ContinuousOn.inv₀
    · have : Continuous R := by unfold R; fun_prop
      exact (this.comp (continuous_fst.comp hev)).continuousOn
    · intro q hq
      have := (adm_rad_range hs hq (u := 1/2) (by norm_num) (by norm_num))
      have := R_lower this.1 this.2
      have e2 : R (q (projIcc 0 1 zero_le_one (1/2))).1 = R (rad q (1/2)) := rfl
      rw [e2]; linarith
  · exact (continuous_snd.comp hev).continuousOn

theorem realizes_of [FiniteDimensional ℝ E] (U K : Set E) (hUK : ∀ z ∈ U, ‖z‖ = 1 → z ∈ K)
    (f : E → ℝ) (hfs : ContDiff ℝ ∞ f) (hf16 : ∀ z, |f z| ≤ 1/16)
    (hfU : ∀ z : E, ‖z‖ = 1 → Uᶜ.Nonempty → f z ≤ 1/512 * Metric.infDist z Uᶜ ^ 2)
    (hfK : ∀ z ∈ K, 0 ≤ f z) (hfUK : ∀ z ∈ U, z ∈ K → 0 < f z)
    (hfneg : ∀ z, z ∉ K → z ∉ U → f z < 0)
    (a : ℝ) (ha : a ∈ Ioc (0:ℝ) 1) : Realizes U K (fun z => a * f z) := by
  obtain ⟨ha0, ha1⟩ := ha
  set h : E → ℝ := fun z => a * f z with hh
  have hs : ∀ z, |h z| ≤ 1/16 := by
    intro z
    simp only [hh, abs_mul, abs_of_pos ha0]
    nlinarith [hf16 z, abs_nonneg (f z)]
  have hhC : ∀ z : E, ‖z‖ = 1 → Uᶜ.Nonempty → h z ≤ 1/512 * Metric.infDist z Uᶜ ^ 2 := by
    intro z hz hne
    have := hfU z hz hne
    simp only [hh]
    rcases le_total 0 (f z) with h0 | h0
    · nlinarith
    · have : a * f z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha0.le h0
      have : 0 ≤ 1/512 * Metric.infDist z Uᶜ ^ 2 := by positivity
      linarith
  have hsub : Chronological h ⊆ Causal h := fun q ⟨δ, _, hq⟩ => adm_zero hq
  have hcaus : ∀ q ∈ Causal h, ‖mid q‖ = 1 ∧ mid q ∈ K := by
    intro q hq
    have hunit : ‖mid q‖ = 1 := adm_dir_unit hs hq (by norm_num) (by norm_num)
    refine ⟨hunit, ?_⟩
    by_contra hK
    have hU : mid q ∉ U := fun hU => hK (hUK _ hU hunit)
    have hneg := hfneg _ hK hU
    have hcont : Continuous f := hfs.continuous
    obtain ⟨ρ, hρ, hρf⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (f (mid q) / 2 * (-1))
      (by linarith)
    refine cor_causal hs hq Uᶜ hU (fun z hz => hhC z hz ⟨_, hU⟩) ρ (-(a * f (mid q)) / 2) hρ
      (by nlinarith) ?_
    intro z hz
    have := hρf hz
    rw [Real.dist_eq, abs_lt] at this
    simp only [hh]
    nlinarith
  have hchr : ∀ q ∈ Chronological h, mid q ∈ U := by
    rintro q ⟨δ, hδ, hq⟩
    by_contra hU
    exact cor_chron hs hq hδ Uᶜ hU (fun z hz => hhC z hz ⟨_, hU⟩)
  refine ⟨⟨contDiff_const.mul hfs, hs⟩, hsub, mid_cont hs, hcaus, hchr, ?_⟩
  have hp : Continuous (fun z => max (f z) 0) := hfs.continuous.max continuous_const
  refine ⟨fun z => (sendC (a/4) _ hp).curry z, (sendC (a/4) _ hp).curry.continuous, ?_⟩
  intro z hz hzK
  have hP0 : 0 ≤ max (f z) 0 := le_max_right _ _
  have hPf : max (f z) 0 = f z := max_eq_left (hfK z hzK)
  have hadm := send_adm h a ha0 z hz (max (f z) 0) hP0
    (by have := hf16 z; rw [abs_le] at this; rw [hPf]; nlinarith)
    (by simp only [hh, hPf]) ((sendC (a/4) _ hp).curry z)
    (fun t ht => by
      unfold rad; rw [projIcc_of_mem zero_le_one ht]; rfl)
    (fun t ht => by
      unfold row rad; rw [projIcc_of_mem zero_le_one ht]; rfl)
  refine ⟨adm_zero hadm.1, hadm.2, fun hzU => ⟨_, ?_, hadm.1⟩⟩
  have := hfUK z hzU hzK
  rw [hPf]; positivity

end X289w3B

open X289w3B OMA.S_mo_371679 in
theorem X289w3B_sol : type_of% @OMA.S_mo_371679.main := by
  intro E _ _ _ _
  have hsplit : ∀ (U K : Set E) (h : E → ℝ), (∀ z ∈ U, ‖z‖ = 1 → z ∈ K) → Realizes U K h →
      SplitPiOne (Directions U) (Chronological h) ∧ SplitPiOne (Directions K) (Causal h) := by
    intro U K h hUK hR
    obtain ⟨-, hsub, hmc, hcaus, hchr, send, hsc, hsend⟩ := hR
    constructor
    · exact split_gen _ _ send hsc mid (hmc.mono hsub)
        (fun z hz => (hsend z hz.2 (hUK z hz.1 hz.2)).2.2 hz.1)
        (fun q hq => ⟨hchr q hq, (hcaus q (hsub hq)).1⟩)
        (fun z hz => (hsend z hz.2 (hUK z hz.1 hz.2)).2.1)
    · exact split_gen _ _ send hsc mid hmc
        (fun z hz => (hsend z hz.2 hz.1).1)
        (fun q hq => ⟨(hcaus q hq).2, (hcaus q hq).1⟩)
        (fun z hz => (hsend z hz.2 hz.1).2.1)
  constructor
  · intro U K hU hK hUK
    obtain ⟨f, hfs, hf16, hfU, hfK, hfUK, hfneg⟩ := fexists U K hU hK
    refine ⟨f, fun a ha => ?_⟩
    have hR := realizes_of U K hUK f hfs hf16 hfU hfK hfUK hfneg a ha
    exact ⟨hR, hsplit U K _ hUK hR⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    set e : E := ‖v‖⁻¹ • v with he
    have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have he1 : ‖e‖ = 1 := by
      rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0.ne']
    have hee : inner ℝ e e = (1:ℝ) := by
      rw [real_inner_self_eq_norm_sq, he1]; norm_num
    set U0 : Set E := {z | 1/2 < inner ℝ z e} with hU0
    set K0 : Set E := {z | 1/2 ≤ inner ℝ z e} ∪ {-e} with hK0
    have hU0o : IsOpen U0 := isOpen_lt continuous_const (continuous_id.inner continuous_const)
    have hK0c : IsClosed K0 :=
      (isClosed_le continuous_const (continuous_id.inner continuous_const)).union isClosed_singleton
    have hUK : ∀ z ∈ U0, ‖z‖ = 1 → z ∈ K0 := fun z hz _ => Or.inl (show (1/2:ℝ) ≤ inner ℝ z e from le_of_lt hz)
    obtain ⟨f, hfs, hf16, hfU, hfK, hfUK, hfneg⟩ := fexists U0 K0 hU0o hK0c
    refine ⟨f, fun a ha => ?_⟩
    have hR := realizes_of U0 K0 hUK f hfs hf16 hfU hfK hfUK hfneg a ha
    refine ⟨hR.1, ?_⟩
    obtain ⟨-, hsub, hmc, hcaus, hchr, send, hsc, hsend⟩ := hR
    have heU : e ∈ U0 := by show 1/2 < inner ℝ e e; rw [hee]; norm_num
    have hme1 : ‖-e‖ = 1 := by rw [norm_neg, he1]
    have hmeK : -e ∈ K0 := Or.inr rfl
    refine ⟨⟨send e, (hsend e he1 (hUK e heU he1)).2.2 heU⟩, send (-e),
      (hsend (-e) hme1 hmeK).1, ?_⟩
    intro p hp hj
    let γ := hj.somePath
    have hγ : ∀ t, γ t ∈ Causal (fun z => a * f z) := fun t => hj.somePath_mem t
    have hcomp : Continuous (fun t => mid (γ t)) :=
      hmc.comp_continuous γ.continuous hγ
    have hφ : Continuous (fun t => inner ℝ (mid (γ t)) e) := hcomp.inner continuous_const
    have h0 : inner ℝ (mid (γ 0)) e = (-1 : ℝ) := by
      rw [γ.source, (hsend (-e) hme1 hmeK).2.1, inner_neg_left, hee]
    have h1 : (1/2 : ℝ) < inner ℝ (mid (γ 1)) e := by
      rw [γ.target]; exact hchr p hp
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hφ (show (0:ℝ) ∈ Icc _ _ by
      rw [h0]; constructor <;> linarith)
    rcases (hcaus _ (hγ t)).2 with hk | hk
    · have : (1/2 : ℝ) ≤ inner ℝ (mid (γ t)) e := hk
      simp only at ht; linarith
    · have hk' : mid (γ t) = -e := hk
      simp only at ht
      rw [hk', inner_neg_left, hee] at ht; norm_num at ht

theorem OMA.solution : type_of% @OMA.S_mo_371679.main := X289w3B_sol
