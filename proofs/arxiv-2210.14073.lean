import OMAStatements.S_arxiv_2210_14073
import Mathlib

open Filter Topology

namespace AX221014073

theorem pt (b m : ℝ) (hb : 1 < b) (hm : 1 ≤ m) :
    (1 / (b - 1)) * (m ^ (1 - b) - (m + 1) ^ (1 - b)) ≤ 1 / m ^ b ∧
      1 / (m + 1) ^ b ≤ (1 / (b - 1)) * (m ^ (1 - b) - (m + 1) ^ (1 - b)) := by
  have h0 : (0:ℝ) ∉ Set.uIcc m (m + 1) := fun h => by
    rcases Set.mem_uIcc.mp h with h | h <;> linarith [h.1, h.2]
  have hI : ∫ x in m..(m + 1), x ^ (-b) = (1 / (b - 1)) * (m ^ (1 - b) - (m + 1) ^ (1 - b)) := by
    rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), show -b + 1 = 1 - b by ring]
    have h1 : (1 - b) ≠ 0 := by intro h; linarith
    have h2 : (b - 1) ≠ 0 := by intro h; linarith
    field_simp
    ring
  have hint : IntervalIntegrable (fun x : ℝ => x ^ (-b)) MeasureTheory.volume m (m + 1) :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr h0)
  have hup : ∫ x in m..(m + 1), x ^ (-b) ≤ ∫ x in m..(m + 1), m ^ (-b) :=
    intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const
      (fun x hx => Real.rpow_le_rpow_of_nonpos (by linarith) hx.1 (by linarith))
  have hlo : ∫ x in m..(m + 1), (m + 1) ^ (-b) ≤ ∫ x in m..(m + 1), x ^ (-b) :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint
      (fun x hx => Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hx.2 (by linarith))
  rw [intervalIntegral.integral_const, hI] at hup hlo
  simp only [add_sub_cancel_left, one_smul] at hup hlo
  rw [Real.rpow_neg (by linarith)] at hup
  rw [Real.rpow_neg (by linarith)] at hlo
  constructor
  · simpa only [one_div] using hup
  · simpa only [one_div] using hlo

theorem pt2 (b m : ℝ) (hb : 0 < b) (hm : 1 ≤ m) : 1 / m ^ b ≤ 2 ^ b * (1 / (m + 1) ^ b) := by
  have h1 : (m + 1) ^ b ≤ (2 * m) ^ b := Real.rpow_le_rpow (by linarith) (by linarith) hb.le
  rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
  have hmb : 0 < m ^ b := Real.rpow_pos_of_pos (by linarith) b
  have hm1b : 0 < (m + 1) ^ b := Real.rpow_pos_of_pos (by linarith) b
  rw [div_le_iff₀ hmb, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hm1b]
  linarith

end AX221014073

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14073.main := by
  intro b hb
  have hb1 : 0 < b - 1 := by linarith
  refine ⟨2 ^ b / (b - 1), by positivity, fun k => ?_⟩
  dsimp only
  have hm : ∀ j : ℕ, (((j + k + 1 : ℕ) : ℝ)) = (j:ℝ) + k + 1 := fun j => by push_cast; ring
  have hm1 : ∀ j : ℕ, (((j + 1 + k + 1 : ℕ) : ℝ)) = (((j + k + 1 : ℕ) : ℝ)) + 1 := fun j => by
    push_cast; ring
  have hge : ∀ j : ℕ, (1:ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := fun j => by
    rw [hm j]
    have := (Nat.cast_nonneg j : (0:ℝ) ≤ j)
    have := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    linarith
  set G : ℕ → ℝ := fun j => (((j + k + 1 : ℕ) : ℝ)) ^ (1 - b) with hG
  have hG0 : G 0 = ((k:ℝ) + 1) ^ (1 - b) := by
    simp only [hG, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add]
  have hGstep : ∀ j, G (j + 1) = (((j + k + 1 : ℕ) : ℝ) + 1) ^ (1 - b) := fun j => by
    simp only [hG]; rw [hm1 j]
  have hsumm : Summable (fun j : ℕ => 1 / (((j + k + 1 : ℕ) : ℝ) ^ b)) := by
    have h := (summable_nat_add_iff (k + 1)).mpr (Real.summable_one_div_nat_rpow.mpr hb)
    refine h.congr (fun j => ?_)
    first | rfl | simp [Nat.add_assoc]
  have hF : ∀ j : ℕ, 0 ≤ 1 / (((j + k + 1 : ℕ) : ℝ) ^ b) := fun j => by positivity
  have htel : ∀ N, ∑ j ∈ Finset.range N, (G j - G (j + 1)) = G 0 - G N :=
    fun N => Finset.sum_range_sub' G N
  have hpt := fun j => AX221014073.pt b _ hb (hge j)
  rw [← hG0]
  constructor
  · have h1 : Tendsto (fun N : ℕ => (((N + k + 1 : ℕ) : ℝ))) atTop atTop :=
      tendsto_atTop_mono (fun N => by
        rw [hm N]; have := (Nat.cast_nonneg k : (0:ℝ) ≤ k); linarith) tendsto_natCast_atTop_atTop
    have h2 := (tendsto_rpow_neg_atTop hb1).comp h1
    have h3 : Tendsto G atTop (𝓝 0) := by
      refine h2.congr (fun N => ?_)
      simp only [Function.comp, hG]
      congr 1
      ring
    have hlim := (h3.const_sub (G 0)).const_mul (1 / (b - 1))
    rw [sub_zero] at hlim
    refine le_of_tendsto' hlim (fun N => ?_)
    calc (1 / (b - 1)) * (G 0 - G N)
        = ∑ j ∈ Finset.range N, (1 / (b - 1)) * (G j - G (j + 1)) := by
          rw [← Finset.mul_sum, htel]
      _ ≤ ∑ j ∈ Finset.range N, 1 / (((j + k + 1 : ℕ) : ℝ) ^ b) :=
          Finset.sum_le_sum (fun j _ => by rw [hGstep]; exact (hpt j).1)
      _ ≤ _ := hsumm.sum_le_tsum _ (fun j _ => hF j)
  · refine Real.tsum_le_of_sum_range_le hF (fun N => ?_)
    have hGN : 0 ≤ G N := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hc : 0 < 2 ^ b / (b - 1) := by positivity
    calc ∑ j ∈ Finset.range N, 1 / (((j + k + 1 : ℕ) : ℝ) ^ b)
        ≤ ∑ j ∈ Finset.range N, (2 ^ b / (b - 1)) * (G j - G (j + 1)) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [hGstep]
          have e := AX221014073.pt2 b _ (by linarith) (hge j)
          have f := (hpt j).2
          have h2b : 0 < (2:ℝ) ^ b := by positivity
          calc 1 / (((j + k + 1 : ℕ) : ℝ) ^ b) ≤ 2 ^ b * (1 / ((((j + k + 1 : ℕ) : ℝ) + 1) ^ b)) := e
            _ ≤ 2 ^ b * ((1 / (b - 1)) * ((((j + k + 1 : ℕ) : ℝ)) ^ (1 - b) -
                ((((j + k + 1 : ℕ) : ℝ)) + 1) ^ (1 - b))) := by gcongr
            _ = _ := by simp only [hG]; ring
      _ = (2 ^ b / (b - 1)) * (G 0 - G N) := by rw [← Finset.mul_sum, htel]
      _ ≤ (2 ^ b / (b - 1)) * G 0 := by nlinarith
