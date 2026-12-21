import OMAStatements.S_mo_24049
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_24049.main := by
  intro Ω _ μ _ X Y swap neg β hswap_mp hneg_mp hswap hneg hβ u hint a
  have hu_symm : ∀ z : ℝ, u z + u (-z) = (1 - β) * z ^ 2 := by
    intro z
    dsimp only [u]
    split_ifs with h1 h2
    · linarith
    · ring
    · ring
    · have hz : z = 0 := by linarith
      subst hz
      ring
  let Z : ℝ → Ω → ℝ := fun c w => c * X w + (1 - c) * Y w
  have hZ_neg : ∀ c w, Z c (neg w) = -Z c w := by
    intro c w
    dsimp only [Z]
    rw [(hneg w).1, (hneg w).2]
    ring
  have hZ_half : ∀ w, Z (1 / 2) w = (Z a w + Z a (swap w)) / 2 := by
    intro w
    dsimp only [Z]
    rw [(hswap w).1, (hswap w).2]
    ring
  have h_int_u : ∀ c, Integrable (fun w => u (Z c w)) μ := fun c => hint c
  have h_int_uneg : ∀ c, Integrable (fun w => u (Z c (neg w))) μ := by
    intro c
    exact (hneg_mp.integrable_comp_emb neg.measurableEmbedding).2 (h_int_u c)
  have h_eq_int : ∀ c, (2 : ℝ) * ∫ w, u (Z c w) ∂μ = ∫ w, (1 - β) * Z c w ^ 2 ∂μ := by
    intro c
    have h1 : ∫ w, u (Z c (neg w)) ∂μ = ∫ w, u (Z c w) ∂μ :=
      hneg_mp.integral_comp neg.measurableEmbedding (fun w => u (Z c w))
    have h2 : (fun w => u (Z c w) + u (Z c (neg w))) = fun w => (1 - β) * Z c w ^ 2 := by
      ext w
      rw [hZ_neg c w, hu_symm]
    calc
      (2 : ℝ) * ∫ w, u (Z c w) ∂μ
          = (∫ w, u (Z c w) ∂μ) + ∫ w, u (Z c w) ∂μ := by ring
      _ = (∫ w, u (Z c w) ∂μ) + ∫ w, u (Z c (neg w)) ∂μ := by rw [h1]
      _ = ∫ w, (u (Z c w) + u (Z c (neg w))) ∂μ := (integral_add (h_int_u c) (h_int_uneg c)).symm
      _ = ∫ w, (1 - β) * Z c w ^ 2 ∂μ := by rw [h2]
  have h_int_sq : ∀ c, Integrable (fun w => (1 - β) * Z c w ^ 2) μ := by
    intro c
    have h2 : (fun w => (1 - β) * Z c w ^ 2) = fun w => u (Z c w) + u (Z c (neg w)) := by
      ext w
      rw [hZ_neg c w, hu_symm]
    rw [h2]
    exact (h_int_u c).add (h_int_uneg c)
  have h_int_sq_swap : Integrable (fun w => (1 - β) * Z a (swap w) ^ 2) μ :=
    (hswap_mp.integrable_comp_emb swap.measurableEmbedding).2 (h_int_sq a)
  have h_lhs_int : Integrable (fun w => ((1 - β) * Z a w ^ 2 + (1 - β) * Z a (swap w) ^ 2) / 2) μ :=
    ((h_int_sq a).add h_int_sq_swap).div_const 2
  have h_pt : ∀ w, ((1 - β) * Z a w ^ 2 + (1 - β) * Z a (swap w) ^ 2) / 2 ≤
      (1 - β) * Z (1 / 2) w ^ 2 := by
    intro w
    rw [hZ_half w]
    nlinarith [sq_nonneg (Z a w - Z a (swap w))]
  have h_le : ∫ w, ((1 - β) * Z a w ^ 2 + (1 - β) * Z a (swap w) ^ 2) / 2 ∂μ ≤
      ∫ w, (1 - β) * Z (1 / 2) w ^ 2 ∂μ :=
    integral_mono h_lhs_int (h_int_sq (1 / 2)) h_pt
  have h_swap_int : ∫ w, (1 - β) * Z a (swap w) ^ 2 ∂μ = ∫ w, (1 - β) * Z a w ^ 2 ∂μ :=
    hswap_mp.integral_comp swap.measurableEmbedding (fun w => (1 - β) * Z a w ^ 2)
  have h_lhs_eq : ∫ w, ((1 - β) * Z a w ^ 2 + (1 - β) * Z a (swap w) ^ 2) / 2 ∂μ =
      ∫ w, (1 - β) * Z a w ^ 2 ∂μ := by
    rw [integral_div, integral_add (h_int_sq a) h_int_sq_swap, h_swap_int]
    ring
  rw [h_lhs_eq, ← h_eq_int a, ← h_eq_int (1 / 2)] at h_le
  dsimp only [Z] at h_le
  linarith
