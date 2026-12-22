import OMAStatements.S_arxiv_2502_13411
import Mathlib

/-!
# Two-step reduction for arXiv:2502.13411 (Chemotaxis with indirect signal production)

Splits `OMA.S_arxiv_2502_13411.main` (existence of a radially symmetric positive classical grow-up
solution with concentration weight `m > 8 * π` on a two-dimensional disk) at a single explicit,
smooth, Neumann-compatible, concentrated radial initial triple `(u₀, u₀, w₀)` of total mass `20 * π`
on the unit disk `B_1`:

- `H1`: Global positive radial classical existence for `(u₀, u₀, w₀)` on `B_1`
  (Proposition 2.1 of Soga / Theorem 1.1 of Laurençot 2019 plus parabolic Schauder regularity
  and the strong maximum principle).
- `H2`: Conditional barrier blow-up and full-mass concentration (`m = 20 * π > 8 * π`, `f = 0`,
  `t_n = n + 1`) for every positive radial classical solution starting from `(u₀, u₀, w₀)`.
-/

namespace OMA.R_arxiv_2502_13411_R1

open Filter MeasureTheory Metric Set Topology
open OMA.S_arxiv_2502_13411

noncomputable section

private lemma valid_initial_data :
    let d : ℝ := 1 / 1000000000000
    let k : ℝ := 20 * d / (1 + d) ^ 2
    let u₀ : R2 → ℝ := fun x =>
      20 * (1 + d) * d / (‖x‖ ^ 2 + d) ^ 2 + k * (1 - 4 * ‖x‖ ^ 2 + 3 * (‖x‖ ^ 2) ^ 2)
    let w₀ : R2 → ℝ := fun x =>
      11 + 5 * (‖x‖ ^ 2 - (1 + d) * Real.log (‖x‖ ^ 2 + d)) + k * (1 - ‖x‖ ^ 2) ^ 3 / 12
    IsValidRadialInitialData 1 u₀ u₀ w₀ := by
  intro d k u₀ w₀
  have hd : 0 < d := by dsimp only [d]; norm_num
  have hk : 0 < k := by dsimp only [k, d]; norm_num
  have hnorm_sq : ContDiff ℝ ⊤ (fun x : R2 => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have hdenom : ∀ x : R2, ‖x‖ ^ 2 + d ≠ 0 :=
    fun x => (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) hd).ne'
  have hu_smooth : ContDiff ℝ ⊤ u₀ := by
    have hb : ContDiff ℝ ⊤ (fun x : R2 => 20 * (1 + d) * d / (‖x‖ ^ 2 + d) ^ 2) :=
      contDiff_const.div ((hnorm_sq.add contDiff_const).pow 2)
        (fun x => pow_ne_zero 2 (hdenom x))
    have hc : ContDiff ℝ ⊤ (fun x : R2 => k * (1 - 4 * ‖x‖ ^ 2 + 3 * (‖x‖ ^ 2) ^ 2)) :=
      contDiff_const.mul ((contDiff_const.sub (contDiff_const.mul hnorm_sq)).add
        (contDiff_const.mul (hnorm_sq.pow 2)))
    exact hb.add hc
  have hw_smooth : ContDiff ℝ ⊤ w₀ := by
    have hl : ContDiff ℝ ⊤ (fun x : R2 => Real.log (‖x‖ ^ 2 + d)) :=
      (hnorm_sq.add (contDiff_const (c := d))).log hdenom
    have ha : ContDiff ℝ ⊤ (fun x : R2 => 11 + 5 * (‖x‖ ^ 2 - (1 + d) * Real.log (‖x‖ ^ 2 + d))) :=
      contDiff_const.add (contDiff_const.mul (hnorm_sq.sub (contDiff_const.mul hl)))
    have hb : ContDiff ℝ ⊤ (fun x : R2 => k * (1 - ‖x‖ ^ 2) ^ 3 / 12) :=
      (contDiff_const.mul ((contDiff_const.sub hnorm_sq).pow 3)).div_const 12
    exact ha.add hb
  have hrad_u : IsRadial 1 u₀ := fun x _ y _ hxy => by simp only [u₀, hxy]
  have hrad_w : IsRadial 1 w₀ := fun x _ y _ hxy => by simp only [w₀, hxy]
  have hu_pos : ∀ x ∈ disk 1, 0 < u₀ x := by
    intro x hx
    have hlt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    set q : ℝ := ‖x‖ ^ 2
    have hq0 : 0 ≤ q := sq_nonneg ‖x‖
    have hq1 : q ≤ 1 := by nlinarith [norm_nonneg x]
    have hp : 0 < q + d := add_pos_of_nonneg_of_pos hq0 hd
    have hsq : (q + d) ^ 2 ≤ (1 + d) ^ 2 := by
      nlinarith [sq_le_sq' (by linarith : -(1 + d) ≤ q + d) (show q + d ≤ 1 + d by linarith)]
    have hbase : k ≤ 20 * (1 + d) * d / (q + d) ^ 2 := by
      dsimp only [k]
      calc 20 * d / (1 + d) ^ 2
          ≤ 20 * d / (q + d) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hp) hsq
        _ ≤ 20 * (1 + d) * d / (q + d) ^ 2 :=
            (div_le_div_iff_of_pos_right (sq_pos_of_pos hp)).mpr (by nlinarith [sq_nonneg d])
    dsimp only [u₀]
    change 0 < 20 * (1 + d) * d / (q + d) ^ 2 + k * (1 - 4 * q + 3 * q ^ 2)
    nlinarith only [hbase, hk, mul_nonneg hk.le (sq_nonneg (3 * q - 2))]
  have hw_nonneg : ∀ x ∈ disk 1, 0 ≤ w₀ x := by
    intro x hx
    have hlt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have hq1 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    have hq_sub : 0 ≤ 1 - ‖x‖ ^ 2 := by linarith
    have hl := Real.log_le_sub_one_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) hd)
    have hlog_le : Real.log (‖x‖ ^ 2 + d) ≤ 1 := by
      dsimp only [d] at hl ⊢
      linarith
    have hb := mul_le_mul_of_nonneg_left hlog_le (show 0 ≤ 1 + d by linarith)
    have hmain : 0 ≤ 11 + 5 * (‖x‖ ^ 2 - (1 + d) * Real.log (‖x‖ ^ 2 + d)) := by
      dsimp only [d] at hb ⊢
      nlinarith [sq_nonneg ‖x‖]
    have hpert : 0 ≤ k * (1 - ‖x‖ ^ 2) ^ 3 / 12 := by positivity
    exact add_nonneg hmain hpert
  refine ⟨hrad_u, hrad_u, hrad_w,
    hu_smooth.continuous.continuousOn,
    fun x hx => (hu_pos x hx).le,
    ⟨0, by simp [disk], (hu_pos 0 (by simp [disk])).ne'⟩,
    (hu_smooth.of_le le_top).contDiffOn,
    fun x hx => (hu_pos x hx).le,
    (hw_smooth.of_le le_top).contDiffOn,
    hw_nonneg⟩

def H1 : Prop :=
  let d : ℝ := 1 / 1000000000000
  let k : ℝ := 20 * d / (1 + d) ^ 2
  let u₀ : R2 → ℝ := fun x =>
    20 * (1 + d) * d / (‖x‖ ^ 2 + d) ^ 2 + k * (1 - 4 * ‖x‖ ^ 2 + 3 * (‖x‖ ^ 2) ^ 2)
  let w₀ : R2 → ℝ := fun x =>
    11 + 5 * (‖x‖ ^ 2 - (1 + d) * Real.log (‖x‖ ^ 2 + d)) + k * (1 - ‖x‖ ^ 2) ^ 3 / 12
  ∃ u v w : R2 → ℝ → ℝ, IsRadialClassicalSolution 1 u₀ u₀ w₀ u v w

def H2 : Prop :=
  let d : ℝ := 1 / 1000000000000
  let k : ℝ := 20 * d / (1 + d) ^ 2
  let u₀ : R2 → ℝ := fun x =>
    20 * (1 + d) * d / (‖x‖ ^ 2 + d) ^ 2 + k * (1 - 4 * ‖x‖ ^ 2 + 3 * (‖x‖ ^ 2) ^ 2)
  let w₀ : R2 → ℝ := fun x =>
    11 + 5 * (‖x‖ ^ 2 - (1 + d) * Real.log (‖x‖ ^ 2 + d)) + k * (1 - ‖x‖ ^ 2) ^ 3 / 12
  ∀ u v w : R2 → ℝ → ℝ, IsRadialClassicalSolution 1 u₀ u₀ w₀ u v w →
    IsGrowUp 1 u ∧
    WeakStarConcentratesAtOrigin 1 u (fun n : ℕ => (n : ℝ) + 1) (20 * Real.pi) (fun _ => 0)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2502_13411.main := by
  intro h1 h2
  let d : ℝ := 1 / 1000000000000
  let k : ℝ := 20 * d / (1 + d) ^ 2
  let u₀ : R2 → ℝ := fun x =>
    20 * (1 + d) * d / (‖x‖ ^ 2 + d) ^ 2 + k * (1 - 4 * ‖x‖ ^ 2 + 3 * (‖x‖ ^ 2) ^ 2)
  let w₀ : R2 → ℝ := fun x =>
    11 + 5 * (‖x‖ ^ 2 - (1 + d) * Real.log (‖x‖ ^ 2 + d)) + k * (1 - ‖x‖ ^ 2) ^ 3 / 12
  obtain ⟨u, v, w, hsol⟩ := h1
  obtain ⟨hgrow, hweak⟩ := h2 u v w hsol
  have ht_pos : ∀ n : ℕ, 0 < (n : ℝ) + 1 := fun n => by positivity
  have ht_top : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  exact ⟨1, by norm_num, u₀, u₀, w₀, u, v, w, valid_initial_data, hsol, hgrow,
    (fun n : ℕ => (n : ℝ) + 1), 20 * Real.pi, (fun _ => 0),
    ht_pos, ht_top, by linarith [Real.pi_pos],
    integrable_zero _ _ _, continuousOn_const, fun _ _ => le_rfl, hweak⟩

end

end OMA.R_arxiv_2502_13411_R1
