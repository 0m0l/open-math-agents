import OMAReductions.R_mo_264127_R1_H2_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic


noncomputable def xVal (d k : ℕ) (θ : ℝ) : ℝ := (k : ℝ) + θ * ((d : ℝ) - 1 - (k : ℝ))
noncomputable def muRate (d k : ℕ) (θ : ℝ) : ℝ := ((d - k : ℕ) : ℝ) * xVal d k θ
noncomputable def BStar (d k : ℕ) (θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico k (d - 1), ((d - 1 - j : ℕ) : ℝ) / (xVal d j θ * (xVal d j θ - 1))

lemma xVal_mono_k {d m0 k : ℕ} {θ : ℝ} (hm0k : m0 ≤ k) (hθ1 : θ ≤ 1) :
    xVal d m0 θ ≤ xVal d k θ := by
  unfold xVal; have hmk : (m0 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hm0k; nlinarith

lemma BStar_nonneg {d m0 k : ℕ} {θ : ℝ} (hmk : m0 ≤ k) (hθ1 : θ ≤ 1) (hbase : 1 < xVal d m0 θ) :
    0 ≤ BStar d k θ := by
  unfold BStar
  refine Finset.sum_nonneg fun j hj => ?_
  have hxj : 1 < xVal d j θ := lt_of_lt_of_le hbase (xVal_mono_k (le_trans hmk (Finset.mem_Ico.mp hj).1) hθ1)
  exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (by linarith))

noncomputable def shiftRatYs (d m r1 : ℕ) : ℝ :=
  max 0 (((r1 : ℝ) - ((d - m : ℕ) : ℝ)) / (((d - 2 : ℕ) : ℝ) * ((d - m : ℕ) : ℝ)))

noncomputable def shiftRatR (A e : ℝ) : ℝ :=
  if A + e = 0 then 0 else A * e * (A ^ 2 + 3 * A * e + e ^ 2) / (A + e) ^ 3

noncomputable def shiftRatH (d m r1 r0 e : ℕ) : ℝ :=
  if r1 ≤ d - m then min (r0 : ℝ) (e : ℝ)
  else
    let ys := shiftRatYs d m r1
    let A := 5 * (r0 : ℝ) / (5 + 2 * ys)
    let beta := 20 * ys / (20 * ys + 1)
    (1 - beta) * min A (e : ℝ) + beta * shiftRatR A (e : ℝ)

noncomputable def thetaShiftRat (d m r1 r0 e : ℕ) : ℝ :=
  if m ≤ d - 2 then
    (((r1 : ℝ) + shiftRatH d m r1 r0 e) / ((d - m : ℕ) : ℝ) - (m : ℝ)) / ((d - 1 - m : ℕ) : ℝ)
  else 0

lemma gap1H0_eq {d m r1 r0 e : ℕ} (hr1 : r1 ≤ d - m) :
    shiftRatH d m r1 r0 e = ((min r0 e : ℕ) : ℝ) := by
  unfold shiftRatH; rw [if_pos hr1, Nat.cast_min]

lemma xVal_thetaShiftRat {d m r1 r0 e : ℕ} (hm : m + 2 ≤ d) :
    xVal d m (thetaShiftRat d m r1 r0 e) = ((r1 : ℝ) + shiftRatH d m r1 r0 e) / ((d - m : ℕ) : ℝ) := by
  have hbm_ne : ((d - m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbm1_ne : ((d - 1 - m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : (d : ℝ) - 1 - (m : ℝ) = ((d - 1 - m : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  unfold xVal thetaShiftRat
  rw [if_pos (by omega), hcast, div_mul_cancel₀ _ hbm1_ne]
  ring

lemma thetaShiftRat_le_one {d m r1 r0 e : ℕ} (hm : m + 2 ≤ d) (hr1e : r1 + e ≤ (d - 1) * (d - m)) :
    thetaShiftRat d m r1 r0 e ≤ 1 := by
  unfold thetaShiftRat; rw [if_pos (by omega)]
  have hb_pos : (0 : ℝ) < ((d - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb1_pos : (0 : ℝ) < ((d - 1 - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_one hb1_pos]
  have hH : shiftRatH d m r1 r0 e ≤ (e : ℝ) := by
    unfold shiftRatH; split_ifs
    · exact min_le_right _ _
    · have hys : 0 ≤ shiftRatYs d m r1 := le_max_left _ _
      have hA : 0 ≤ 5 * (r0 : ℝ) / (5 + 2 * shiftRatYs d m r1) := div_nonneg (by positivity) (by linarith)
      have hb0 : 0 ≤ 20 * shiftRatYs d m r1 / (20 * shiftRatYs d m r1 + 1) := div_nonneg (by linarith) (by linarith)
      have hb1 : 20 * shiftRatYs d m r1 / (20 * shiftRatYs d m r1 + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hR : shiftRatR (5 * (r0 : ℝ) / (5 + 2 * shiftRatYs d m r1)) (e : ℝ) ≤ (e : ℝ) := by
        unfold shiftRatR; split_ifs with hz
        · exact Nat.cast_nonneg _
        · have hpos : 0 < 5 * (r0 : ℝ) / (5 + 2 * shiftRatYs d m r1) + (e : ℝ) :=
            lt_of_le_of_ne (add_nonneg hA (Nat.cast_nonneg _)) (Ne.symm hz)
          rw [div_le_iff₀ (pow_pos hpos 3)]
          have he : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg _
          nlinarith [pow_nonneg he 3, mul_nonneg (pow_nonneg he 3) (by linarith : 0 ≤ (e : ℝ) + 2 * (5 * (r0 : ℝ) / (5 + 2 * shiftRatYs d m r1)))]
      nlinarith [min_le_right (5 * (r0 : ℝ) / (5 + 2 * shiftRatYs d m r1)) (e : ℝ)]
  have hdiv : ((r1 : ℝ) + shiftRatH d m r1 r0 e) / ((d - m : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hb_pos]
    have hcast : ((r1 + e : ℕ) : ℝ) ≤ (((d - 1) * (d - m) : ℕ) : ℝ) := Nat.cast_le.mpr hr1e
    push_cast at hcast; linarith
  have hsub : ((d - 1 : ℕ) : ℝ) = (m : ℝ) + ((d - 1 - m : ℕ) : ℝ) := by
    have h : d - 1 = m + (d - 1 - m) := by omega
    exact_mod_cast h
  linarith

noncomputable def gap1Theta0 (d m r1 r0 e : ℕ) : ℝ := thetaShiftRat d m r1 r0 e
noncomputable def gap1ThetaW (d m r1 r0 e : ℕ) : ℝ :=
  min 1 (gap1Theta0 d m r1 r0 e + ((d - 2 : ℕ) : ℝ) / (((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ)))
noncomputable def gap1AlphaM (d m : ℕ) : ℝ :=
  2 / (((d - m - 1 : ℕ) : ℝ) * ((d - m - 2 : ℕ) : ℝ))
noncomputable def gap1Gam (d m r1 r0 e : ℕ) : ℝ :=
  ((r1 : ℝ) / ((d - m : ℕ) : ℝ)) * gap1AlphaM d m *
    xVal d (m + 1) (gap1Theta0 d m r1 r0 e) * BStar d (m + 1) (gap1Theta0 d m r1 r0 e)
noncomputable def gap1S (d m k : ℕ) : ℝ := ((d - k - 1 : ℕ) : ℝ) / ((d - m - 1 : ℕ) : ℝ)
noncomputable def gap1F (s : ℝ) : ℝ := 1 - (3 / 10 : ℝ) * s - (7 / 10 : ℝ) * s ^ 3
noncomputable def gap1C (d m r1 r0 e k : ℕ) : ℝ :=
  gap1Gam d m r1 r0 e + (9 / 10 - gap1Gam d m r1 r0 e) * gap1F (gap1S d m k)
noncomputable def rRate (d k : ℕ) (θ : ℝ) : ℝ := ((d - k : ℕ) : ℝ) * (xVal d k θ - 1) - ((d : ℝ) - 2)
noncomputable def qRate (d k : ℕ) (θ : ℝ) : ℝ := ((d - k - 1 : ℕ) : ℝ) * xVal d k θ
noncomputable def gap1Eta (d m r1 r0 e k : ℕ) : ℝ :=
  muRate d k (gap1ThetaW d m r1 r0 e) - muRate d (k + 1) (gap1Theta0 d m r1 r0 e)
noncomputable def gap1M (d m r1 r0 e k : ℕ) : ℝ :=
  muRate d (k + 1) (gap1Theta0 d m r1 r0 e) * gap1C d m r1 r0 e (k + 1) -
    gap1C d m r1 r0 e k * muRate d (k + 2) (gap1Theta0 d m r1 r0 e)
noncomputable def gap1AlphaLB (d m k : ℕ) : ℝ := 1 - 3 * ((d - k - 3 : ℕ) : ℝ) / ((d - m : ℕ) : ℝ) ^ 2
noncomputable def gap1Lam (d m r1 r0 e k : ℕ) : ℝ :=
  min ((gap1Eta d m r1 r0 e k / xVal d k (gap1ThetaW d m r1 r0 e)) * gap1AlphaLB d m k)
    (gap1M d m r1 r0 e k / xVal d (k + 2) (gap1Theta0 d m r1 r0 e))
noncomputable def gap1Zub (d m r1 r0 e k : ℕ) : ℝ :=
  if gap1Eta d m r1 r0 e k ≤ xVal d k (gap1ThetaW d m r1 r0 e) then 1
  else (xVal d k (gap1ThetaW d m r1 r0 e) / (xVal d k (gap1ThetaW d m r1 r0 e) - 1)) *
    (xVal d (k + 1) (gap1ThetaW d m r1 r0 e) / (xVal d (k + 1) (gap1ThetaW d m r1 r0 e) - 1))
noncomputable def gap1TrueAlg (d m r1 r0 e k : ℕ) : ℝ :=
  (1 - gap1Eta d m r1 r0 e k / xVal d k (gap1ThetaW d m r1 r0 e)) * gap1Zub d m r1 r0 e k +
    gap1Lam d m r1 r0 e k - gap1C d m r1 r0 e k

lemma gap1F_one : gap1F 1 = 0 := by unfold gap1F; norm_num

lemma gap1F_nonneg_le_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 ≤ gap1F s ∧ gap1F s ≤ 1 := by
  unfold gap1F; have hs3 : s ^ 3 ≤ 1 := by nlinarith [show s ^ 2 ≤ 1 by nlinarith]
  exact ⟨by linarith [pow_nonneg hs0 3], by linarith [pow_nonneg hs0 3]⟩

lemma gap1F_antitoneOn : AntitoneOn gap1F (Set.Icc 0 1) := by
  intro x hx y hy hxy
  unfold gap1F
  have hdiff : y ^ 3 - x ^ 3 = (y - x) * (y ^ 2 + y * x + x ^ 2) := by ring
  have hnn : 0 ≤ (y - x) * (y ^ 2 + y * x + x ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hxy) (by nlinarith [hx.1, hy.1])
  linarith

lemma gap1S_mem {d m k : ℕ} (hm3 : m + 3 ≤ d) (hmk : m ≤ k) (_hk : k ≤ d - 2) :
    gap1S d m k ∈ Set.Icc (0 : ℝ) 1 := by
  unfold gap1S
  have hden : (0 : ℝ) < ((d - m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hden), (div_le_one hden).mpr (Nat.cast_le.mpr (by omega))⟩

lemma gap1C_bounds {d m r1 r0 e k : ℕ} (hm3 : m + 3 ≤ d) (hmk : m ≤ k) (hk : k ≤ d - 2)
    (_hgam0 : 0 ≤ gap1Gam d m r1 r0 e) (hgam9 : gap1Gam d m r1 r0 e ≤ 9 / 10) :
    gap1Gam d m r1 r0 e ≤ gap1C d m r1 r0 e k ∧ gap1C d m r1 r0 e k ≤ 9 / 10 := by
  have hs := gap1S_mem hm3 hmk hk
  have hf := gap1F_nonneg_le_one hs.1 hs.2
  unfold gap1C
  constructor <;> nlinarith

lemma gap1C_mono_k {d m r1 r0 e k : ℕ} (hm3 : m + 3 ≤ d) (hmk : m ≤ k) (hk : k + 1 ≤ d - 2)
    (hgam9 : gap1Gam d m r1 r0 e ≤ 9 / 10) :
    gap1C d m r1 r0 e k ≤ gap1C d m r1 r0 e (k + 1) := by
  unfold gap1C
  have hs1 := gap1S_mem hm3 hmk (by omega)
  have hs2 := gap1S_mem hm3 (by omega) hk
  have hs_le : gap1S d m (k + 1) ≤ gap1S d m k := by
    unfold gap1S; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)
  have hf_le := gap1F_antitoneOn hs2 hs1 hs_le
  nlinarith

lemma gap1Theta0_le_one {d m r1 r0 e : ℕ} (hm3 : m + 3 ≤ d) (hr1e : r1 + e ≤ (d - 1) * (d - m)) :
    gap1Theta0 d m r1 r0 e ≤ 1 := thetaShiftRat_le_one (by omega) hr1e

lemma gap1Theta0_le_thetaW {d m r1 r0 e : ℕ} (hm3 : m + 3 ≤ d) (hr1e : r1 + e ≤ (d - 1) * (d - m)) :
    gap1Theta0 d m r1 r0 e ≤ gap1ThetaW d m r1 r0 e := by
  unfold gap1ThetaW
  exact le_min (gap1Theta0_le_one hm3 hr1e) (by linarith [show (0 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) / (((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ)) by positivity])

lemma gap1ThetaW_le_one (d m r1 r0 e : ℕ) : gap1ThetaW d m r1 r0 e ≤ 1 := min_le_left _ _

lemma gap1Theta0_base_nonneg {d m r1 r0 e : ℕ} (hm3 : m + 3 ≤ d) :
    0 ≤ xVal d m (gap1Theta0 d m r1 r0 e) := by
  rw [gap1Theta0, xVal_thetaShiftRat (by omega)]
  have hH : 0 ≤ shiftRatH d m r1 r0 e := by
    unfold shiftRatH; split_ifs
    · exact le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · have hys : 0 ≤ shiftRatYs d m r1 := le_max_left _ _
      have hA : 0 ≤ 5 * (r0 : ℝ) / (5 + 2 * shiftRatYs d m r1) := div_nonneg (by positivity) (by linarith)
      have hb0 : 0 ≤ 20 * shiftRatYs d m r1 / (20 * shiftRatYs d m r1 + 1) := div_nonneg (by linarith) (by linarith)
      have hb1 : 20 * shiftRatYs d m r1 / (20 * shiftRatYs d m r1 + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hR : 0 ≤ shiftRatR (5 * (r0 : ℝ) / (5 + 2 * shiftRatYs d m r1)) (e : ℝ) := by
        unfold shiftRatR; split_ifs <;> positivity
      exact add_nonneg (mul_nonneg (by linarith) (le_min hA (Nat.cast_nonneg _))) (mul_nonneg hb0 hR)
  exact div_nonneg (add_nonneg (Nat.cast_nonneg _) hH) (Nat.cast_nonneg _)

lemma gap1ThetaW_base_ge_one {d m r1 r0 e : ℕ} (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d)
    (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e) (_hr1e : r1 + e ≤ (d - 1) * (d - m)) :
    1 ≤ xVal d m (gap1ThetaW d m r1 r0 e) := by
  have hb_pos : (0 : ℝ) < ((d - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb1_pos : (0 : ℝ) < ((d - m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast_d1 : (d : ℝ) - 1 - (m : ℝ) = ((d - m - 1 : ℕ) : ℝ) := by
    have h : d - 1 - m = d - m - 1 := by omega
    rw [← h, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  unfold gap1ThetaW
  rcases le_total 1 (gap1Theta0 d m r1 r0 e + ((d - 2 : ℕ) : ℝ) / (((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ))) with hle | hle
  · rw [min_eq_left hle]
    unfold xVal
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega : 2 ≤ d)
    linarith
  · rw [min_eq_right hle]
    have hx_eq : xVal d m (gap1Theta0 d m r1 r0 e + ((d - 2 : ℕ) : ℝ) / (((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ))) =
        xVal d m (gap1Theta0 d m r1 r0 e) + ((d - 2 : ℕ) : ℝ) / ((d - m : ℕ) : ℝ) := by
      unfold xVal; rw [hcast_d1]; field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]; ring
    rw [hx_eq, gap1Theta0, xVal_thetaShiftRat (by omega), gap1H0_eq hr1, ← add_div, one_le_div hb_pos]
    have hnat : d - m ≤ r1 + min r0 e + (d - 2) := by omega
    exact_mod_cast hnat

lemma gap1_x1_formula {d m r1 r0 e : ℕ} (hm3 : m + 3 ≤ d) (hr1 : r1 ≤ d - m) :
    ((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ) * xVal d (m + 1) (gap1Theta0 d m r1 r0 e) =
      ((d - m - 2 : ℕ) : ℝ) * ((r1 : ℝ) + ((min r0 e : ℕ) : ℝ)) + ((d - m : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) := by
  have hb_ne : ((d - m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb1_ne : ((d - m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : d - 1 - m = d - m - 1 := by omega
  have h2 : (d : ℝ) - 1 - ((m + 1 : ℕ) : ℝ) = ((d - m - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have h3 : ((d - 1 : ℕ) : ℝ) = (m : ℝ) + ((d - m - 1 : ℕ) : ℝ) := by
    have h : d - 1 = m + (d - m - 1) := by omega
    exact_mod_cast h
  have h4 : ((d - m - 1 : ℕ) : ℝ) = ((d - m - 2 : ℕ) : ℝ) + 1 := by
    have h : d - m - 1 = d - m - 2 + 1 := by omega
    exact_mod_cast h
  unfold xVal gap1Theta0 thetaShiftRat
  rw [if_pos (by omega), gap1H0_eq hr1, h1, h2]
  field_simp [hb_ne, hb1_ne]
  rw [h3, h4]; push_cast; ring

lemma gap1_u0_gt_five_thirds {d m r1 r0 e : ℕ} (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d)
    (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e) (hgt : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e) :
    (5 / 3 : ℝ) < xVal d (m + 1) (gap1Theta0 d m r1 r0 e) := by
  have hb_pos : (0 : ℝ) < ((d - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb1_pos : (0 : ℝ) < ((d - m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod_pos : 0 < ((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ) := mul_pos hb_pos hb1_pos
  suffices h : (5 / 3 : ℝ) * (((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ)) <
      ((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ) * xVal d (m + 1) (gap1Theta0 d m r1 r0 e) by nlinarith
  rw [gap1_x1_formula hm3 hr1]
  have h3cast : (d : ℝ) + ((d - m : ℕ) : ℝ) + 1 ≤ 3 * ((r1 : ℝ) + ((min r0 e : ℕ) : ℝ)) := by
    exact_mod_cast (by omega : d + (d - m) + 1 ≤ 3 * (r1 + min r0 e))
  have hd1 : ((d - m : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  have hb3 : (3 : ℝ) ≤ ((d - m : ℕ) : ℝ) := Nat.cast_le.mpr (by omega : 3 ≤ d - m)
  have hb1 : ((d - m - 1 : ℕ) : ℝ) = ((d - m : ℕ) : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hb2 : ((d - m - 2 : ℕ) : ℝ) = ((d - m : ℕ) : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
  have hd_ge : 2 * ((d - m : ℕ) : ℝ) + 2 ≤ (d : ℝ) + ((d - m : ℕ) : ℝ) + 1 := by
    have : ((d - m : ℕ) : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : d - m + 1 ≤ d)
    linarith
  have hmul1 : ((d - m - 2 : ℕ) : ℝ) * (2 * ((d - m : ℕ) : ℝ) + 2) ≤
      3 * (((d - m - 2 : ℕ) : ℝ) * ((r1 : ℝ) + ((min r0 e : ℕ) : ℝ))) := by
    linarith [mul_le_mul_of_nonneg_left (le_trans hd_ge h3cast) (Nat.cast_nonneg (α := ℝ) (d - m - 2))]
  have hmul2 : ((d - m : ℕ) : ℝ) * ((d - m : ℕ) : ℝ) ≤ ((d - m : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hd1 (le_of_lt hb_pos)
  rw [hb2] at hmul1; rw [hb1, hb2]; nlinarith

lemma gap1Gam_nonneg {d m r1 r0 e : ℕ} (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d)
    (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e) (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hgt : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e) :
    0 ≤ gap1Gam d m r1 r0 e := by
  have hu0 := gap1_u0_gt_five_thirds hm1 hm3 hr1 hr0 he hgt
  unfold gap1Gam gap1AlphaM
  have hB := BStar_nonneg (k := m + 1) (m0 := m + 1) le_rfl (gap1Theta0_le_one hm3 hr1e) (by linarith)
  have h1 : (0 : ℝ) ≤ (r1 : ℝ) / ((d - m : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h2 : (0 : ℝ) ≤ 2 / (((d - m - 1 : ℕ) : ℝ) * ((d - m - 2 : ℕ) : ℝ)) := by positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) (by linarith)) hB

private lemma sum_Ico_sub_eq {d m : ℕ} (hm3 : m + 3 ≤ d) :
    2 * (∑ j ∈ Finset.Ico (m + 1) (d - 1), ((d - 1 - j : ℕ) : ℝ)) =
      ((d - m - 1 : ℕ) : ℝ) * ((d - m - 2 : ℕ) : ℝ) := by
  have hnat : 2 * (∑ j ∈ Finset.Ico (m + 1) (d - 1), (d - 1 - j)) = (d - m - 1) * (d - m - 2) := by
    have hbij : ∑ j ∈ Finset.Ico (m + 1) (d - 1), (d - 1 - j) =
        ∑ i ∈ Finset.range (d - m - 2), (i + 1) := by
      refine Finset.sum_bij (fun j _ => d - 2 - j)
        (fun j hj => by simp only [Finset.mem_range]; have := Finset.mem_Ico.mp hj; omega)
        (fun j₁ h₁ j₂ h₂ h => by have := Finset.mem_Ico.mp h₁; have := Finset.mem_Ico.mp h₂; omega)
        (fun i hi => ⟨d - 2 - i, Finset.mem_Ico.mpr ⟨by have := Finset.mem_range.mp hi; omega, by have := Finset.mem_range.mp hi; omega⟩, by have := Finset.mem_range.mp hi; omega⟩)
        (fun j hj => by have := Finset.mem_Ico.mp hj; omega)
    rw [hbij, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, mul_add]
    have htri := Finset.sum_range_id_mul_two (d - m - 2)
    have hmul : (d - m - 2) * (d - m - 2 - 1) + 2 * (d - m - 2) = (d - m - 1) * (d - m - 2) := by
      have h1 : d - m - 1 = (d - m - 2 - 1) + 2 := by omega
      rw [h1]; ring
    linarith
  exact_mod_cast hnat

lemma gap1Gam_le_tr_div_u0_sub_one {d m r1 r0 e : ℕ}
    (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d) (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e)
    (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hgt : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e) :
    gap1Gam d m r1 r0 e ≤
      ((r1 : ℝ) / ((d - m : ℕ) : ℝ)) / (xVal d (m + 1) (gap1Theta0 d m r1 r0 e) - 1) := by
  let θ₀ := gap1Theta0 d m r1 r0 e
  have hθ0_le1 : θ₀ ≤ 1 := gap1Theta0_le_one hm3 hr1e
  have hu0 : 1 < xVal d (m + 1) θ₀ := by linarith [gap1_u0_gt_five_thirds hm1 hm3 hr1 hr0 he hgt]
  have hB_le : BStar d (m + 1) θ₀ ≤
      (((d - m - 1 : ℕ) : ℝ) * ((d - m - 2 : ℕ) : ℝ) / 2) / (xVal d (m + 1) θ₀ * (xVal d (m + 1) θ₀ - 1)) := by
    unfold BStar
    have hpt : ∀ j ∈ Finset.Ico (m + 1) (d - 1),
        ((d - 1 - j : ℕ) : ℝ) / (xVal d j θ₀ * (xVal d j θ₀ - 1)) ≤
        ((d - 1 - j : ℕ) : ℝ) / (xVal d (m + 1) θ₀ * (xVal d (m + 1) θ₀ - 1)) := by
      intro j hj
      have hj1 : m + 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hxj : xVal d (m + 1) θ₀ ≤ xVal d j θ₀ := xVal_mono_k hj1 hθ0_le1
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (by linarith) (by linarith))
        (mul_le_mul hxj (by linarith) (by linarith) (by linarith))
    have hsum := Finset.sum_le_sum hpt
    rw [← Finset.sum_div] at hsum
    have htri := sum_Ico_sub_eq hm3
    have htri' : ∑ j ∈ Finset.Ico (m + 1) (d - 1), ((d - 1 - j : ℕ) : ℝ) =
        ((d - m - 1 : ℕ) : ℝ) * ((d - m - 2 : ℕ) : ℝ) / 2 := by linarith
    rwa [htri'] at hsum
  unfold gap1Gam gap1AlphaM
  have hcoef : 0 ≤ ((r1 : ℝ) / ((d - m : ℕ) : ℝ)) * (2 / (((d - m - 1 : ℕ) : ℝ) * ((d - m - 2 : ℕ) : ℝ))) *
      xVal d (m + 1) θ₀ := by
    have hb_pos : (0 : ℝ) < ((d - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb1_pos : (0 : ℝ) < ((d - m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb2_pos : (0 : ℝ) < ((d - m - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  refine le_trans (mul_le_mul_of_nonneg_left hB_le hcoef) (le_of_eq ?_)
  dsimp only [θ₀] at hu0 ⊢
  have hb1_ne : ((d - m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb2_ne : ((d - m - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu0_ne : xVal d (m + 1) (gap1Theta0 d m r1 r0 e) ≠ 0 := by linarith
  have hu1_ne : xVal d (m + 1) (gap1Theta0 d m r1 r0 e) - 1 ≠ 0 := by linarith
  field_simp [hb1_ne, hb2_ne, hu0_ne, hu1_ne]

lemma qRate_sub_rRate {d k : ℕ} (hk : k + 1 ≤ d) (θ : ℝ) :
    qRate d k θ - rRate d k θ = ((d - k - 1 : ℕ) : ℝ) * (2 - θ) := by
  unfold qRate rRate xVal
  have hb_k : ((d - k : ℕ) : ℝ) = ((d - k - 1 : ℕ) : ℝ) + 1 := by
    have h : d - k = d - k - 1 + 1 := by omega
    exact_mod_cast h
  have hcast : (d : ℝ) - 1 - (k : ℝ) = ((d - k - 1 : ℕ) : ℝ) := by
    have h : d - 1 - k = d - k - 1 := by omega
    rw [← h, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have hd_eq : (d : ℝ) = (k : ℝ) + ((d - k - 1 : ℕ) : ℝ) + 1 := by linarith
  rw [hb_k, hcast, hd_eq]; ring

lemma rRate_factor {d k : ℕ} (hk : k + 1 ≤ d) (θ : ℝ) :
    rRate d k θ = ((d - k - 1 : ℕ) : ℝ) * (((d : ℝ) - 2) - ((d - k : ℕ) : ℝ) * (1 - θ)) := by
  unfold rRate xVal
  have hb_k : ((d - k : ℕ) : ℝ) = ((d - k - 1 : ℕ) : ℝ) + 1 := by
    have h : d - k = d - k - 1 + 1 := by omega
    exact_mod_cast h
  have hcast : (d : ℝ) - 1 - (k : ℝ) = ((d - k - 1 : ℕ) : ℝ) := by
    have h : d - 1 - k = d - k - 1 := by omega
    rw [← h, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have hk_eq : (k : ℝ) = (d : ℝ) - 1 - ((d - k - 1 : ℕ) : ℝ) := by linarith
  rw [hb_k, hcast, hk_eq]; ring

theorem rRate_pos_theta0 {d m r1 r0 e j : ℕ}
    (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d) (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e)
    (hr1e : r1 + e ≤ (d - 1) * (d - m)) (hgt : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e)
    (hj1 : m + 2 ≤ j) (hj2 : j ≤ d - 2) :
    0 < rRate d j (gap1Theta0 d m r1 r0 e) := by
  let b : ℕ := d - m; let θ₀ := gap1Theta0 d m r1 r0 e
  have hb4 : 4 ≤ b := by omega
  have hθ0_le1 : θ₀ ≤ 1 := gap1Theta0_le_one hm3 hr1e
  rw [rRate_factor (by omega)]
  refine mul_pos (Nat.cast_pos.mpr (by omega)) ?_
  have hbj_le : ((d - j : ℕ) : ℝ) ≤ ((b - 2 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  suffices hend : ((b - 2 : ℕ) : ℝ) * (1 - θ₀) < (d : ℝ) - 2 by
    linarith [mul_le_mul_of_nonneg_right hbj_le (sub_nonneg.mpr hθ0_le1)]
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod_pos : 0 < 3 * (b : ℝ) * ((b - 1 : ℕ) : ℝ) := by positivity
  suffices hscaled : 3 * (b : ℝ) * ((b - 1 : ℕ) : ℝ) * (((b - 2 : ℕ) : ℝ) * (1 - θ₀)) <
      3 * (b : ℝ) * ((b - 1 : ℕ) : ℝ) * ((d : ℝ) - 2) by nlinarith
  have h1_sub : (b : ℝ) * ((b - 1 : ℕ) : ℝ) * (1 - θ₀) =
      (b : ℝ) * ((d - 1 : ℕ) : ℝ) - ((r1 : ℝ) + ((min r0 e : ℕ) : ℝ)) := by
    dsimp only [θ₀]; unfold gap1Theta0 thetaShiftRat
    rw [if_pos (by omega), gap1H0_eq hr1]
    have hdm1 : d - 1 - m = b - 1 := by omega
    have hd1 : ((d - 1 : ℕ) : ℝ) = (m : ℝ) + ((b - 1 : ℕ) : ℝ) := by
      have h : d - 1 = m + (b - 1) := by omega
      exact_mod_cast h
    rw [hdm1]
    change (b : ℝ) * ((b - 1 : ℕ) : ℝ) * (1 - (((r1 : ℝ) + ((min r0 e : ℕ) : ℝ)) / (b : ℝ) - (m : ℝ)) / ((b - 1 : ℕ) : ℝ)) = _
    field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]; rw [hd1]; ring
  have h3sum : (d : ℝ) + (b : ℝ) + 1 ≤ 3 * ((r1 : ℝ) + ((min r0 e : ℕ) : ℝ)) := by
    exact_mod_cast (by omega : d + b + 1 ≤ 3 * (r1 + min r0 e))
  have hlhs : 3 * (b : ℝ) * ((b - 1 : ℕ) : ℝ) * (((b - 2 : ℕ) : ℝ) * (1 - θ₀)) =
      ((b - 2 : ℕ) : ℝ) * (3 * (b : ℝ) * ((d - 1 : ℕ) : ℝ) - 3 * ((r1 : ℝ) + ((min r0 e : ℕ) : ℝ))) := by
    linear_combination 3 * ((b - 2 : ℕ) : ℝ) * h1_sub
  rw [hlhs]
  have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hb1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hb2 : ((b - 2 : ℕ) : ℝ) = (b : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
  have hb4r : (4 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb4
  have hdb : (b : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ d)
  have hstep : ((b - 2 : ℕ) : ℝ) * (3 * (b : ℝ) * ((d - 1 : ℕ) : ℝ) - 3 * ((r1 : ℝ) + ((min r0 e : ℕ) : ℝ))) ≤
      ((b - 2 : ℕ) : ℝ) * (3 * (b : ℝ) * ((d - 1 : ℕ) : ℝ) - ((d : ℝ) + (b : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  suffices hstrict : ((b - 2 : ℕ) : ℝ) * (3 * (b : ℝ) * ((d - 1 : ℕ) : ℝ) - ((d : ℝ) + (b : ℝ) + 1)) <
      3 * (b : ℝ) * ((b - 1 : ℕ) : ℝ) * ((d : ℝ) - 2) by linarith
  rw [hd1, hb1, hb2]
  have h1 : (4 * (b : ℝ) - 2) * ((b : ℝ) + 1) ≤ (4 * (b : ℝ) - 2) * (d : ℝ) := mul_le_mul_of_nonneg_left hdb (by linarith)
  have h2 : 2 * (b : ℝ) ^ 2 + (b : ℝ) + 2 < (4 * (b : ℝ) - 2) * ((b : ℝ) + 1) := by nlinarith
  linarith [show 3 * (b : ℝ) * ((b : ℝ) - 1) * ((d : ℝ) - 2) - ((b : ℝ) - 2) * (3 * (b : ℝ) * ((d : ℝ) - 1) - ((d : ℝ) + (b : ℝ) + 1)) =
      (4 * (b : ℝ) - 2) * (d : ℝ) - (2 * (b : ℝ) ^ 2 + (b : ℝ) + 2) by ring]

lemma gap1Gam_le_half {d m r1 r0 e : ℕ} (hd8 : 8 ≤ d) (hr1 : r1 ≤ d - m) (hm3 : m + 3 ≤ d)
    (hub : gap1Gam d m r1 r0 e ≤ 2 * (1 + (r1 : ℝ) / ((d - m : ℕ) : ℝ)) / (d : ℝ)) :
    gap1Gam d m r1 r0 e ≤ 1 / 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd8r : (8 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd8
  have htr_le1 : (r1 : ℝ) / ((d - m : ℕ) : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr hr1)
  have h1 : 2 * (1 + (r1 : ℝ) / ((d - m : ℕ) : ℝ)) / (d : ℝ) ≤ 4 / (d : ℝ) := div_le_div_of_nonneg_right (by linarith) (le_of_lt hd_pos)
  have h2 : 4 / (d : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hd_pos (by norm_num)]; linarith
  linarith

section PolyCert
abbrev UPoly (α : Type) := List α
section UPolyOps
variable {α : Type} (isZero : α → Bool) (zero : α) (add : α → α → α) (neg : α → α) (mul : α → α → α)
def uCons (a : α) (p : UPoly α) : UPoly α :=
  match p with
  | [] => if isZero a then [] else [a]
  | _ => a :: p
def uAdd : UPoly α → UPoly α → UPoly α
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => uCons isZero (add a b) (uAdd p q)
def uAddRaw : UPoly α → UPoly α → UPoly α
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => add a b :: uAddRaw p q
def uNeg (p : UPoly α) : UPoly α := p.map neg
def uSub (p q : UPoly α) : UPoly α := uAdd isZero add p (uNeg neg q)
def uScale (c : α) (p : UPoly α) : UPoly α :=
  if isZero c then [] else p.map (mul c)
def uMul : UPoly α → UPoly α → UPoly α
  | [], _ => []
  | a :: p, q =>
    let rest := uMul p q
    let shifted := match rest with | [] => [] | _ => zero :: rest
    uAdd isZero add (uScale isZero mul a q) shifted
def uMul1PlusXRaw (p : UPoly α) : UPoly α :=
  uAddRaw add p (zero :: p)
def uAddLast (c : α) : UPoly α → UPoly α
  | [] => [c]
  | [x] => [add x c]
  | x :: xs => x :: uAddLast c xs
def uBernGo (acc : UPoly α) : UPoly α → UPoly α
  | [] => acc
  | c :: cs => uBernGo (uAddLast add c (uMul1PlusXRaw zero add acc)) cs
def uBern : UPoly α → UPoly α
  | [] => []
  | c :: cs => uBernGo zero add [c] cs
def uEval (f : α → ℝ) : UPoly α → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => f a + x * uEval f p x
end UPolyOps
section UPolyProofs
variable {α : Type} {isZero : α → Bool} {zero : α} {add : α → α → α} {neg : α → α} {mul : α → α → α}
variable {f : α → ℝ}
lemma uEval_uCons (h0 : ∀ a, isZero a = true → f a = 0) (a : α) (p : UPoly α) (x : ℝ) :
    uEval f (uCons isZero a p) x = f a + x * uEval f p x := by
  cases p with
  | nil =>
    simp only [uCons, uEval, mul_zero, add_zero]
    split
    · next h => simp [uEval, h0 a h]
    · simp [uEval]
  | cons b q => simp [uCons, uEval]
lemma uEval_uAdd (h0 : ∀ a, isZero a = true → f a = 0)
    (hadd : ∀ a b, f (add a b) = f a + f b) :
    ∀ (p q : UPoly α) (x : ℝ), uEval f (uAdd isZero add p q) x = uEval f p x + uEval f q x
  | [], q, x => by simp [uAdd, uEval]
  | a :: p, [], x => by simp [uAdd, uEval]
  | a :: p, b :: q, x => by
    simp only [uAdd, uEval_uCons h0, hadd, uEval_uAdd h0 hadd p q x, uEval]
    ring
lemma uEval_uAddRaw (hadd : ∀ a b, f (add a b) = f a + f b) :
    ∀ (p q : UPoly α) (x : ℝ), uEval f (uAddRaw add p q) x = uEval f p x + uEval f q x
  | [], q, x => by simp [uAddRaw, uEval]
  | a :: p, [], x => by simp [uAddRaw, uEval]
  | a :: p, b :: q, x => by
    simp only [uAddRaw, uEval, hadd, uEval_uAddRaw hadd p q x]
    ring
lemma uEval_uNeg (hneg : ∀ a, f (neg a) = -f a) :
    ∀ (p : UPoly α) (x : ℝ), uEval f (uNeg neg p) x = -uEval f p x
  | [], x => by simp [uNeg, uEval]
  | a :: p, x => by
    have ih := uEval_uNeg hneg p x
    unfold uNeg at ih ⊢
    simp only [List.map_cons, uEval, hneg, ih]
    ring
lemma uEval_uSub (h0 : ∀ a, isZero a = true → f a = 0)
    (hadd : ∀ a b, f (add a b) = f a + f b) (hneg : ∀ a, f (neg a) = -f a)
    (p q : UPoly α) (x : ℝ) :
    uEval f (uSub isZero add neg p q) x = uEval f p x - uEval f q x := by
  rw [uSub, uEval_uAdd h0 hadd, uEval_uNeg hneg]; ring
lemma uEval_map_mul (hmul : ∀ a b, f (mul a b) = f a * f b) (c : α) :
    ∀ (p : UPoly α) (x : ℝ), uEval f (p.map (mul c)) x = f c * uEval f p x
  | [], x => by simp [uEval]
  | a :: p, x => by
    simp only [List.map_cons, uEval, hmul, uEval_map_mul hmul c p x]
    ring
lemma uEval_uScale (h0 : ∀ a, isZero a = true → f a = 0)
    (hmul : ∀ a b, f (mul a b) = f a * f b) (c : α) (p : UPoly α) (x : ℝ) :
    uEval f (uScale isZero mul c p) x = f c * uEval f p x := by
  unfold uScale
  split
  · next h => simp [uEval, h0 c h]
  · exact uEval_map_mul hmul c p x
lemma uEval_uMul (h0 : ∀ a, isZero a = true → f a = 0) (hz : f zero = 0)
    (hadd : ∀ a b, f (add a b) = f a + f b) (hmul : ∀ a b, f (mul a b) = f a * f b) :
    ∀ (p q : UPoly α) (x : ℝ), uEval f (uMul isZero zero add mul p q) x = uEval f p x * uEval f q x
  | [], q, x => by simp [uMul, uEval]
  | a :: p, q, x => by
    simp only [uMul, uEval_uAdd h0 hadd, uEval_uScale h0 hmul]
    have hsh : uEval f (match uMul isZero zero add mul p q with | [] => [] | _ => zero :: uMul isZero zero add mul p q) x =
        x * uEval f (uMul isZero zero add mul p q) x := by
      cases hr : uMul isZero zero add mul p q with
      | nil => simp [uEval]
      | cons b r => simp [uEval, hz]
    rw [hsh, uEval_uMul h0 hz hadd hmul p q x, uEval]
    ring
lemma uEval_nonneg_of_all :
    ∀ (p : UPoly α) (x : ℝ), (∀ a ∈ p, 0 ≤ f a) → 0 ≤ x → 0 ≤ uEval f p x
  | [], _, _, _ => by simp [uEval]
  | a :: p, x, hall, hx => by
    simp only [uEval]
    have ha : 0 ≤ f a := hall a (List.mem_cons_self ..)
    have hp : 0 ≤ uEval f p x :=
      uEval_nonneg_of_all p x (fun b hb => hall b (List.mem_cons_of_mem _ hb)) hx
    exact add_nonneg ha (mul_nonneg hx hp)
private lemma uAddRaw_shift_length :
    ∀ (p : UPoly α) (x : α), (uAddRaw add p (x :: p)).length = p.length + 1
  | [], _ => rfl
  | a :: p, _ => by
    simp only [uAddRaw, List.length_cons]
    exact congrArg (· + 1) (uAddRaw_shift_length p a)
private lemma uAddRaw_shift_ne_nil (p : UPoly α) (x : α) : uAddRaw add p (x :: p) ≠ [] := by
  intro h; have := uAddRaw_shift_length (add := add) p x; rw [h] at this; simp at this
private lemma uAddRaw_shift_getLast :
    ∀ (p : UPoly α) (x : α),
      (uAddRaw add p (x :: p)).getLast (uAddRaw_shift_ne_nil p x) = (x :: p).getLast (List.cons_ne_nil _ _)
  | [], _ => rfl
  | a :: p, x => by
    have hne := uAddRaw_shift_ne_nil (add := add) p a
    have h1 : (uAddRaw add (a :: p) (x :: a :: p)).getLast (uAddRaw_shift_ne_nil (a :: p) x) =
        (uAddRaw add p (a :: p)).getLast hne := by
      simp only [uAddRaw]
      exact List.getLast_cons hne
    rw [h1, uAddRaw_shift_getLast p a]
    exact (List.getLast_cons (List.cons_ne_nil a p)).symm
private lemma uAddLast_length (c : α) :
    ∀ (p : UPoly α), p ≠ [] → (uAddLast add c p).length = p.length
  | [], h => absurd rfl h
  | [_], _ => rfl
  | _ :: b :: p, _ => by
    simp only [uAddLast, List.length_cons]
    exact congrArg (· + 1) (uAddLast_length c (b :: p) (List.cons_ne_nil _ _))
private lemma uAddLast_ne_nil (c : α) (p : UPoly α) : uAddLast add c p ≠ [] := by
  cases p with
  | nil => simp [uAddLast]
  | cons a t => cases t <;> simp [uAddLast]
private lemma uAddLast_getLast (c : α) :
    ∀ (p : UPoly α) (h : p ≠ []),
      (uAddLast add c p).getLast (uAddLast_ne_nil c p) = add (p.getLast h) c
  | [], h => absurd rfl h
  | [_], _ => rfl
  | _ :: b :: p, _ => by
    simp only [uAddLast]
    have hne : uAddLast add c (b :: p) ≠ [] := uAddLast_ne_nil c (b :: p)
    rw [List.getLast_cons hne, uAddLast_getLast c (b :: p) (List.cons_ne_nil _ _)]
    rfl
private lemma uEval_uAddLast (hadd : ∀ a b, f (add a b) = f a + f b) (c : α) :
    ∀ (p : UPoly α) (_h : p ≠ []) (s : ℝ),
      uEval f (uAddLast add c p) s = uEval f p s + s ^ (p.length - 1) * f c
  | [], h, _ => absurd rfl h
  | [a], _, s => by simp [uAddLast, uEval, hadd]
  | a :: b :: p, _, s => by
    have ih := uEval_uAddLast hadd c (b :: p) (List.cons_ne_nil _ _) s
    simp only [uAddLast, uEval, List.length_cons] at ih ⊢
    rw [ih]
    simp only [Nat.add_sub_cancel, pow_succ']
    ring
private lemma uEval_uMul1PlusXRaw (hz : f zero = 0)
    (hadd : ∀ a b, f (add a b) = f a + f b) (p : UPoly α) (s : ℝ) :
    uEval f (uMul1PlusXRaw zero add p) s = (1 + s) * uEval f p s := by
  unfold uMul1PlusXRaw
  rw [uEval_uAddRaw hadd, uEval, hz, zero_add]
  ring
private lemma uBernGo_ne_nil :
    ∀ (cs acc : UPoly α), acc ≠ [] → uBernGo zero add acc cs ≠ []
  | [], _, h => h
  | c :: cs, _, _ => uBernGo_ne_nil cs _ (uAddLast_ne_nil c _)
private lemma uBernGo_getLast (hadd : ∀ a b, f (add a b) = f a + f b) :
    ∀ (cs acc : UPoly α) (hacc : acc ≠ []),
      f ((uBernGo zero add acc cs).getLast (uBernGo_ne_nil cs acc hacc)) =
        f (acc.getLast hacc) + uEval f cs 1
  | [], acc, _ => by simp [uBernGo, uEval]
  | c :: cs, acc, hacc => by
    simp only [uBernGo, uEval, one_mul]
    let acc' := uAddLast add c (uMul1PlusXRaw zero add acc)
    have hne' : acc' ≠ [] := uAddLast_ne_nil c _
    have hih := uBernGo_getLast hadd cs acc' hne'
    have hlast' : acc'.getLast hne' = add (acc.getLast hacc) c := by
      dsimp only [acc', uMul1PlusXRaw]
      rw [uAddLast_getLast c _ (uAddRaw_shift_ne_nil acc zero)]
      rw [uAddRaw_shift_getLast acc zero, List.getLast_cons hacc]
    rw [hih, hlast', hadd]
    ring
private lemma uEval_uBernGo (hz : f zero = 0) (hadd : ∀ a b, f (add a b) = f a + f b) :
    ∀ (cs acc : UPoly α), acc ≠ [] → ∀ (x : ℝ), x < 1 →
      (1 - x) ^ (acc.length - 1 + cs.length) * uEval f (uBernGo zero add acc cs) (x / (1 - x)) =
        (1 - x) ^ (acc.length - 1) * uEval f acc (x / (1 - x)) + x ^ acc.length * uEval f cs x
  | [], acc, _, x, _ => by simp [uBernGo, uEval]
  | c :: cs, acc, hacc, x, hx1 => by
    simp only [uBernGo, uEval, List.length_cons]
    let acc' := uAddLast add c (uMul1PlusXRaw zero add acc)
    have hlen_m : (uMul1PlusXRaw zero add acc).length = acc.length + 1 :=
      uAddRaw_shift_length (add := add) acc zero
    have hmul_ne : uMul1PlusXRaw zero add acc ≠ [] := uAddRaw_shift_ne_nil acc zero
    have hlen' : acc'.length = acc.length + 1 := by
      dsimp only [acc']; rw [uAddLast_length c _ hmul_ne, hlen_m]
    have hne' : acc' ≠ [] := uAddLast_ne_nil c _
    have hih := uEval_uBernGo hz hadd cs acc' hne' x hx1
    have h1x_ne : 1 - x ≠ 0 := by linarith
    have hexp : acc'.length - 1 + cs.length = acc.length - 1 + (cs.length + 1) := by
      have hpos : 1 ≤ acc.length := List.length_pos_of_ne_nil hacc
      omega
    rw [← hexp, hih, hlen', Nat.add_sub_cancel]
    have heval' : uEval f acc' (x / (1 - x)) =
        (1 + x / (1 - x)) * uEval f acc (x / (1 - x)) + (x / (1 - x)) ^ acc.length * f c := by
      dsimp only [acc']
      rw [uEval_uAddLast hadd c _ hmul_ne, uEval_uMul1PlusXRaw hz hadd, hlen_m, Nat.add_sub_cancel]
    rw [heval']
    have h1s : (1 - x) * (1 + x / (1 - x)) = 1 := by field_simp [h1x_ne]; ring
    have hxs : (1 - x) ^ acc.length * (x / (1 - x)) ^ acc.length = x ^ acc.length := by
      rw [← mul_pow, mul_div_cancel₀ _ h1x_ne]
    have hpos : 1 ≤ acc.length := List.length_pos_of_ne_nil hacc
    have hpow : (1 - x) ^ acc.length = (1 - x) ^ (acc.length - 1) * (1 - x) := by
      conv_lhs => rw [show acc.length = acc.length - 1 + 1 by omega, pow_succ]
    calc (1 - x) ^ acc.length * ((1 + x / (1 - x)) * uEval f acc (x / (1 - x)) +
            (x / (1 - x)) ^ acc.length * f c) + x ^ (acc.length + 1) * uEval f cs x
        = (1 - x) ^ (acc.length - 1) * ((1 - x) * (1 + x / (1 - x))) * uEval f acc (x / (1 - x)) +
            ((1 - x) ^ acc.length * (x / (1 - x)) ^ acc.length) * f c +
            x ^ acc.length * x * uEval f cs x := by rw [hpow, pow_succ]; ring
      _ = (1 - x) ^ (acc.length - 1) * uEval f acc (x / (1 - x)) +
            x ^ acc.length * (f c + x * uEval f cs x) := by rw [h1s, hxs]; ring
theorem uEval_nonneg_of_bern (hz : f zero = 0) (hadd : ∀ a b, f (add a b) = f a + f b)
    (p : UPoly α) (hall : ∀ b ∈ uBern zero add p, 0 ≤ f b) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ uEval f p x := by
  cases p with
  | nil => simp [uEval]
  | cons c cs =>
    rcases lt_or_eq_of_le hx1 with hlt | rfl
    · have h1x_pos : 0 < 1 - x := by linarith
      have hs_nn : 0 ≤ x / (1 - x) := div_nonneg hx0 (le_of_lt h1x_pos)
      have hbern_nn : 0 ≤ uEval f (uBern zero add (c :: cs)) (x / (1 - x)) :=
        uEval_nonneg_of_all _ _ hall hs_nn
      have hid := uEval_uBernGo hz hadd cs [c] (List.cons_ne_nil _ _) x hlt
      simp only [List.length_singleton, Nat.sub_self, zero_add, pow_zero, one_mul, pow_one,
        uEval, mul_zero, add_zero] at hid
      have hmul_nn : 0 ≤ (1 - x) ^ cs.length * uEval f (uBern zero add (c :: cs)) (x / (1 - x)) :=
        mul_nonneg (pow_nonneg (le_of_lt h1x_pos) _) hbern_nn
      unfold uBern at hmul_nn
      simp only [uEval]; linarith
    · have hne := uBernGo_ne_nil (zero := zero) (add := add) cs [c] (List.cons_ne_nil _ _)
      have hlast := uBernGo_getLast (zero := zero) (add := add) (f := f) hadd cs [c] (List.cons_ne_nil _ _)
      simp only [List.getLast_singleton] at hlast
      have hmem : (uBernGo zero add [c] cs).getLast hne ∈ uBern zero add (c :: cs) :=
        List.getLast_mem hne
      have hnn := hall _ hmem
      simp only [uEval, one_mul]; linarith
end UPolyProofs
abbrev P1 := UPoly ℤ
abbrev P2 := UPoly P1
abbrev P3 := UPoly P2
abbrev P4 := UPoly P3
def z0 (x : ℤ) : Bool := x == 0
def l0 {α : Type} (p : List α) : Bool := p.isEmpty
def p1Add := uAdd z0 (· + · : ℤ → ℤ → ℤ)
def p1Neg := uNeg (- · : ℤ → ℤ)
def p1Sub := uSub z0 (· + · : ℤ → ℤ → ℤ) (- · : ℤ → ℤ)
def p1Scale := uScale z0 (· * · : ℤ → ℤ → ℤ)
def p1Mul := uMul z0 (0 : ℤ) (· + ·) (· * ·)
def p1Bern := uBern (0 : ℤ) (· + ·)
def p2Add := uAdd l0 p1Add
def p2Neg := uNeg p1Neg
def p2Sub := uSub l0 p1Add p1Neg
def p2Scale := uScale l0 p1Mul
def p2Mul := uMul l0 ([] : P1) p1Add p1Mul
def p2Bern := uBern ([] : P1) p1Add
def p3Add := uAdd l0 p2Add
def p3Neg := uNeg p2Neg
def p3Sub := uSub l0 p2Add p2Neg
def p3Scale := uScale l0 p2Mul
def p3Mul := uMul l0 ([] : P2) p2Add p2Mul
def p3Bern := uBern ([] : P2) p2Add
def p4Add := uAdd l0 p3Add
def p4Neg := uNeg p3Neg
def p4Sub := uSub l0 p3Add p3Neg
def p4Scale := uScale l0 p3Mul
def p4Mul := uMul l0 ([] : P3) p3Add p3Mul
def p4Bern := uBern ([] : P3) p3Add
instance : Add P1 := ⟨p1Add⟩
instance : Neg P1 := ⟨p1Neg⟩
instance : Sub P1 := ⟨p1Sub⟩
instance : Mul P1 := ⟨p1Mul⟩
instance : Add P2 := ⟨p2Add⟩
instance : Neg P2 := ⟨p2Neg⟩
instance : Sub P2 := ⟨p2Sub⟩
instance : Mul P2 := ⟨p2Mul⟩
instance : Add P3 := ⟨p3Add⟩
instance : Neg P3 := ⟨p3Neg⟩
instance : Sub P3 := ⟨p3Sub⟩
instance : Mul P3 := ⟨p3Mul⟩
instance : Add P4 := ⟨p4Add⟩
instance : Neg P4 := ⟨p4Neg⟩
instance : Sub P4 := ⟨p4Sub⟩
instance : Mul P4 := ⟨p4Mul⟩
def c1 (n : ℤ) : P1 := if n == 0 then [] else [n]
def x1 : P1 := [0, 1]
def c2 (n : ℤ) : P2 := if n == 0 then [] else [[n]]
def x2 : P2 := [[0, 1]]
def y2 : P2 := [[], [1]]
def c3 (n : ℤ) : P3 := if n == 0 then [] else [[[n]]]
def v3 : P3 := [[[0, 1]]]
def w3 : P3 := [[[], [1]]]
def q3 : P3 := [[], [[1]]]
def lift4 (a : P3) : P4 := if a.isEmpty then [] else [a]
def lin4 (a b : P3) : P4 := uCons l0 a (lift4 b)
def c4 (n : ℤ) : P4 := lift4 (c3 n)
def t4 : P4 := lin4 [] (c3 1)
def eval1 (p : P1) (x : ℝ) : ℝ := uEval (fun z : ℤ => (z : ℝ)) p x
def eval2 (p : P2) (y x : ℝ) : ℝ := uEval (fun q => eval1 q x) p y
def eval3 (p : P3) (z y x : ℝ) : ℝ := uEval (fun q => eval2 q y x) p z
def eval4 (p : P4) (t z y x : ℝ) : ℝ := uEval (fun q => eval3 q z y x) p t
def p1Nonneg (p : P1) : Bool := p.all (· ≥ 0)
def p2Nonneg (p : P2) : Bool := p.all p1Nonneg
def p3Nonneg (p : P3) : Bool := p.all p2Nonneg
def p4Nonneg (p : P4) : Bool := p.all p3Nonneg
private lemma z0_eq_zero (a : ℤ) (h : z0 a = true) : (a : ℝ) = 0 := by
  simp only [z0, beq_iff_eq] at h; simp [h]
private lemma l0_eval1 (a : P1) (x : ℝ) (h : l0 a = true) : eval1 a x = 0 := by
  cases a with | nil => rfl | cons _ _ => simp [l0] at h
private lemma l0_eval2 (a : P2) (y x : ℝ) (h : l0 a = true) : eval2 a y x = 0 := by
  cases a with | nil => rfl | cons _ _ => simp [l0] at h
private lemma l0_eval3 (a : P3) (z y x : ℝ) (h : l0 a = true) : eval3 a z y x = 0 := by
  cases a with | nil => rfl | cons _ _ => simp [l0] at h
@[simp] lemma eval1_nil (x : ℝ) : eval1 [] x = 0 := rfl
@[simp] lemma eval1_add (p q : P1) (x : ℝ) : eval1 (p + q) x = eval1 p x + eval1 q x :=
  uEval_uAdd z0_eq_zero (fun a b => by push_cast; rfl) p q x
@[simp] lemma eval1_neg (p : P1) (x : ℝ) : eval1 (-p) x = -eval1 p x :=
  uEval_uNeg (fun a => by push_cast; rfl) p x
@[simp] lemma eval1_sub (p q : P1) (x : ℝ) : eval1 (p - q) x = eval1 p x - eval1 q x :=
  uEval_uSub z0_eq_zero (fun a b => by push_cast; rfl) (fun a => by push_cast; rfl) p q x
@[simp] lemma eval1_scale (c : ℤ) (p : P1) (x : ℝ) : eval1 (p1Scale c p) x = (c : ℝ) * eval1 p x :=
  uEval_uScale z0_eq_zero (fun a b => by push_cast; rfl) c p x
@[simp] lemma eval1_mul (p q : P1) (x : ℝ) : eval1 (p * q) x = eval1 p x * eval1 q x :=
  uEval_uMul z0_eq_zero (by simp) (fun a b => by push_cast; rfl) (fun a b => by push_cast; rfl) p q x
@[simp] lemma eval1_c1 (n : ℤ) (x : ℝ) : eval1 (c1 n) x = (n : ℝ) := by
  unfold c1; split
  · next h => simp only [beq_iff_eq] at h; simp [eval1, uEval, h]
  · simp [eval1, uEval]
@[simp] lemma eval1_x1 (x : ℝ) : eval1 x1 x = x := by simp [x1, eval1, uEval]
@[simp] lemma eval2_nil (y x : ℝ) : eval2 [] y x = 0 := rfl
@[simp] lemma eval2_add (p q : P2) (y x : ℝ) : eval2 (p + q) y x = eval2 p y x + eval2 q y x :=
  uEval_uAdd (fun a h => l0_eval1 a x h) (fun a b => eval1_add a b x) p q y
@[simp] lemma eval2_neg (p : P2) (y x : ℝ) : eval2 (-p) y x = -eval2 p y x :=
  uEval_uNeg (fun a => eval1_neg a x) p y
@[simp] lemma eval2_sub (p q : P2) (y x : ℝ) : eval2 (p - q) y x = eval2 p y x - eval2 q y x :=
  uEval_uSub (fun a h => l0_eval1 a x h) (fun a b => eval1_add a b x) (fun a => eval1_neg a x) p q y
@[simp] lemma eval2_scale (c : P1) (p : P2) (y x : ℝ) : eval2 (p2Scale c p) y x = eval1 c x * eval2 p y x :=
  uEval_uScale (fun a h => l0_eval1 a x h) (fun a b => eval1_mul a b x) c p y
@[simp] lemma eval2_mul (p q : P2) (y x : ℝ) : eval2 (p * q) y x = eval2 p y x * eval2 q y x :=
  uEval_uMul (fun a h => l0_eval1 a x h) rfl (fun a b => eval1_add a b x) (fun a b => eval1_mul a b x) p q y
@[simp] lemma eval2_c2 (n : ℤ) (y x : ℝ) : eval2 (c2 n) y x = (n : ℝ) := by
  unfold c2; split
  · next h => simp only [beq_iff_eq] at h; simp [eval2, uEval, h]
  · simp [eval2, eval1, uEval]
@[simp] lemma eval2_x2 (y x : ℝ) : eval2 x2 y x = x := by simp [x2, eval2, eval1, uEval]
@[simp] lemma eval2_y2 (y x : ℝ) : eval2 y2 y x = y := by simp [y2, eval2, eval1, uEval]
@[simp] lemma eval3_nil (z y x : ℝ) : eval3 [] z y x = 0 := rfl
@[simp] lemma eval3_add (p q : P3) (z y x : ℝ) : eval3 (p + q) z y x = eval3 p z y x + eval3 q z y x :=
  uEval_uAdd (fun a h => l0_eval2 a y x h) (fun a b => eval2_add a b y x) p q z
@[simp] lemma eval3_neg (p : P3) (z y x : ℝ) : eval3 (-p) z y x = -eval3 p z y x :=
  uEval_uNeg (fun a => eval2_neg a y x) p z
@[simp] lemma eval3_sub (p q : P3) (z y x : ℝ) : eval3 (p - q) z y x = eval3 p z y x - eval3 q z y x :=
  uEval_uSub (fun a h => l0_eval2 a y x h) (fun a b => eval2_add a b y x) (fun a => eval2_neg a y x) p q z
@[simp] lemma eval3_scale (c : P2) (p : P3) (z y x : ℝ) : eval3 (p3Scale c p) z y x = eval2 c y x * eval3 p z y x :=
  uEval_uScale (fun a h => l0_eval2 a y x h) (fun a b => eval2_mul a b y x) c p z
@[simp] lemma eval3_mul (p q : P3) (z y x : ℝ) : eval3 (p * q) z y x = eval3 p z y x * eval3 q z y x :=
  uEval_uMul (fun a h => l0_eval2 a y x h) rfl (fun a b => eval2_add a b y x) (fun a b => eval2_mul a b y x) p q z
@[simp] lemma eval3_c3 (n : ℤ) (z y x : ℝ) : eval3 (c3 n) z y x = (n : ℝ) := by
  unfold c3; split
  · next h => simp only [beq_iff_eq] at h; simp [eval3, uEval, h]
  · simp [eval3, eval2, eval1, uEval]
@[simp] lemma eval3_v3 (z y x : ℝ) : eval3 v3 z y x = x := by simp [v3, eval3, eval2, eval1, uEval]
@[simp] lemma eval3_w3 (z y x : ℝ) : eval3 w3 z y x = y := by simp [w3, eval3, eval2, eval1, uEval]
@[simp] lemma eval3_q3 (z y x : ℝ) : eval3 q3 z y x = z := by simp [q3, eval3, eval2, eval1, uEval]
@[simp] lemma eval4_nil (t z y x : ℝ) : eval4 [] t z y x = 0 := rfl
@[simp] lemma eval4_add (p q : P4) (t z y x : ℝ) : eval4 (p + q) t z y x = eval4 p t z y x + eval4 q t z y x :=
  uEval_uAdd (fun a h => l0_eval3 a z y x h) (fun a b => eval3_add a b z y x) p q t
@[simp] lemma eval4_neg (p : P4) (t z y x : ℝ) : eval4 (-p) t z y x = -eval4 p t z y x :=
  uEval_uNeg (fun a => eval3_neg a z y x) p t
@[simp] lemma eval4_sub (p q : P4) (t z y x : ℝ) : eval4 (p - q) t z y x = eval4 p t z y x - eval4 q t z y x :=
  uEval_uSub (fun a h => l0_eval3 a z y x h) (fun a b => eval3_add a b z y x) (fun a => eval3_neg a z y x) p q t
@[simp] lemma eval4_scale (c : P3) (p : P4) (t z y x : ℝ) : eval4 (p4Scale c p) t z y x = eval3 c z y x * eval4 p t z y x :=
  uEval_uScale (fun a h => l0_eval3 a z y x h) (fun a b => eval3_mul a b z y x) c p t
@[simp] lemma eval4_mul (p q : P4) (t z y x : ℝ) : eval4 (p * q) t z y x = eval4 p t z y x * eval4 q t z y x :=
  uEval_uMul (fun a h => l0_eval3 a z y x h) rfl (fun a b => eval3_add a b z y x) (fun a b => eval3_mul a b z y x) p q t
@[simp] lemma eval4_lift4 (a : P3) (t z y x : ℝ) : eval4 (lift4 a) t z y x = eval3 a z y x := by
  unfold lift4; split
  · next h => exact (l0_eval3 a z y x h).symm
  · simp [eval4, uEval]
@[simp] lemma eval4_lin4 (a b : P3) (t z y x : ℝ) : eval4 (lin4 a b) t z y x = eval3 a z y x + t * eval3 b z y x := by
  unfold lin4
  rw [eval4, uEval_uCons (fun u hu => l0_eval3 u z y x hu)]
  exact congrArg (eval3 a z y x + t * ·) (eval4_lift4 b t z y x)
@[simp] lemma eval4_c4 (n : ℤ) (t z y x : ℝ) : eval4 (c4 n) t z y x = (n : ℝ) := by simp [c4]
@[simp] lemma eval4_t4 (t z y x : ℝ) : eval4 t4 t z y x = t := by simp [t4]
theorem p1_eval_nonneg {p : P1} (h : p1Nonneg p = true) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ eval1 p x := by
  refine uEval_nonneg_of_all p x (fun a ha => ?_) hx
  have h1 : (a ≥ 0) := by
    have := List.all_eq_true.mp h a ha
    simpa using this
  exact_mod_cast h1
theorem p1_eval_bern_nonneg {p : P1} (h : p1Nonneg (p1Bern p) = true) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ eval1 p x := by
  refine uEval_nonneg_of_bern (zero := (0 : ℤ)) (add := (· + ·)) (by simp)
    (fun a b => by push_cast; rfl) p (fun a ha => ?_) hx0 hx1
  have h1 : (a ≥ 0) := by
    have := List.all_eq_true.mp h a ha
    simpa using this
  exact_mod_cast h1
theorem p2_eval_nonneg {p : P2} (h : p2Nonneg p = true) {y x : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x) :
    0 ≤ eval2 p y x :=
  uEval_nonneg_of_all p y (fun a ha => p1_eval_nonneg (List.all_eq_true.mp h a ha) hx) hy
theorem p2_eval_bernY_nonneg {p : P2} (h : p2Nonneg (p2Bern p) = true) {y x : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hx : 0 ≤ x) :
    0 ≤ eval2 p y x :=
  uEval_nonneg_of_bern (zero := ([] : P1)) (add := p1Add) rfl (fun a b => eval1_add a b x) p
    (fun a ha => p1_eval_nonneg (List.all_eq_true.mp h a ha) hx) hy0 hy1
theorem p2_eval_bernYX_nonneg {p : P2} (h : p2Nonneg ((p2Bern p).map p1Bern) = true) {y x : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ eval2 p y x :=
  uEval_nonneg_of_bern (zero := ([] : P1)) (add := p1Add) rfl (fun a b => eval1_add a b x) p (fun a ha =>
    p1_eval_bern_nonneg (List.all_eq_true.mp h (p1Bern a) (List.mem_map_of_mem ha)) hx0 hx1) hy0 hy1
theorem p3_eval_nonneg {p : P3} (h : p3Nonneg p = true) {z y x : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) (hx : 0 ≤ x) :
    0 ≤ eval3 p z y x :=
  uEval_nonneg_of_all p z (fun a ha => p2_eval_nonneg (List.all_eq_true.mp h a ha) hy hx) hz
theorem p3_eval_bernZ_nonneg {p : P3} (h : p3Nonneg (p3Bern p) = true) {z y x : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hy : 0 ≤ y) (hx : 0 ≤ x) :
    0 ≤ eval3 p z y x :=
  uEval_nonneg_of_bern (zero := ([] : P2)) (add := p2Add) rfl (fun a b => eval2_add a b y x) p
    (fun a ha => p2_eval_nonneg (List.all_eq_true.mp h a ha) hy hx) hz0 hz1
theorem p3_eval_bernZY_nonneg {p : P3} (h : p3Nonneg ((p3Bern p).map p2Bern) = true) {z y x : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hx : 0 ≤ x) :
    0 ≤ eval3 p z y x :=
  uEval_nonneg_of_bern (zero := ([] : P2)) (add := p2Add) rfl (fun a b => eval2_add a b y x) p (fun a ha =>
    p2_eval_bernY_nonneg (List.all_eq_true.mp h (p2Bern a) (List.mem_map_of_mem ha)) hy0 hy1 hx) hz0 hz1
theorem p4_eval_bernT_nonneg {p : P4} (h : p4Nonneg (p4Bern p) = true) {t z y x : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hz : 0 ≤ z) (hy : 0 ≤ y) (hx : 0 ≤ x) :
    0 ≤ eval4 p t z y x :=
  uEval_nonneg_of_bern (zero := ([] : P3)) (add := p3Add) rfl (fun a b => eval3_add a b z y x) p
    (fun a ha => p3_eval_nonneg (List.all_eq_true.mp h a ha) hz hy hx) ht0 ht1
theorem p4_eval_bernTZ_nonneg {p : P4} (h : p4Nonneg ((p4Bern p).map p3Bern) = true) {t z y x : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hy : 0 ≤ y) (hx : 0 ≤ x) :
    0 ≤ eval4 p t z y x :=
  uEval_nonneg_of_bern (zero := ([] : P3)) (add := p3Add) rfl (fun a b => eval3_add a b z y x) p (fun a ha =>
    p3_eval_bernZ_nonneg (List.all_eq_true.mp h (p3Bern a) (List.mem_map_of_mem ha)) hz0 hz1 hy hx) ht0 ht1
theorem p4_eval_bernTZY_nonneg {p : P4} (h : p4Nonneg ((p4Bern p).map (fun q => (p3Bern q).map p2Bern)) = true)
    {t z y x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hx : 0 ≤ x) :
    0 ≤ eval4 p t z y x :=
  uEval_nonneg_of_bern (zero := ([] : P3)) (add := p3Add) rfl (fun a b => eval3_add a b z y x) p (fun a ha =>
    p3_eval_bernZY_nonneg (List.all_eq_true.mp h ((p3Bern a).map p2Bern) (List.mem_map_of_mem ha))
      hz0 hz1 hy0 hy1 hx) ht0 ht1
lemma exists_tau_of_Icc {a b y : ℝ} (ha : a ≤ y) (hb : y ≤ b) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ y = a + τ * (b - a) := by
  by_cases h : a = b
  · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  · have hlt : 0 < b - a := by
      have : a ≤ b := le_trans ha hb
      exact sub_pos.mpr (lt_of_le_of_ne this h)
    refine ⟨(y - a) / (b - a), div_nonneg (by linarith) (le_of_lt hlt), (div_le_one hlt).mpr (by linarith), ?_⟩
    field_simp [ne_of_gt hlt]; ring
inductive E1 : Type
  | c : ℤ → E1
  | x : E1
  | add : E1 → E1 → E1
  | neg : E1 → E1
  | sub : E1 → E1 → E1
  | mul : E1 → E1 → E1
instance : Add E1 := ⟨E1.add⟩
instance : Neg E1 := ⟨E1.neg⟩
instance : Sub E1 := ⟨E1.sub⟩
instance : Mul E1 := ⟨E1.mul⟩
def E1.eval (x : ℝ) : E1 → ℝ
  | .c n => (n : ℝ)
  | .x => x
  | .add a b => a.eval x + b.eval x
  | .neg a => -a.eval x
  | .sub a b => a.eval x - b.eval x
  | .mul a b => a.eval x * b.eval x
@[simp] lemma E1.eval_c (n : ℤ) (x : ℝ) : (E1.c n).eval x = (n : ℝ) := rfl
@[simp] lemma E1.eval_x (x : ℝ) : E1.x.eval x = x := rfl
@[simp] lemma E1.eval_add (a b : E1) (x : ℝ) : (a + b).eval x = a.eval x + b.eval x := rfl
@[simp] lemma E1.eval_neg (a : E1) (x : ℝ) : (-a).eval x = -a.eval x := rfl
@[simp] lemma E1.eval_sub (a b : E1) (x : ℝ) : (a - b).eval x = a.eval x - b.eval x := rfl
@[simp] lemma E1.eval_mul (a b : E1) (x : ℝ) : (a * b).eval x = a.eval x * b.eval x := rfl
def E1.compile : E1 → P1
  | .c n => c1 n
  | .x => x1
  | .add a b => a.compile + b.compile
  | .neg a => -a.compile
  | .sub a b => a.compile - b.compile
  | .mul a b => a.compile * b.compile
lemma E1.eval_compile (e : E1) (x : ℝ) : eval1 e.compile x = e.eval x := by
  induction e with
  | c n => simp [E1.compile, E1.eval]
  | x => simp [E1.compile, E1.eval]
  | add a b iha ihb => simp [E1.compile, E1.eval, iha, ihb]
  | neg a iha => simp [E1.compile, E1.eval, iha]
  | sub a b iha ihb => simp [E1.compile, E1.eval, iha, ihb]
  | mul a b iha ihb => simp [E1.compile, E1.eval, iha, ihb]
theorem E1.eval_bern_nonneg {e : E1} (h : p1Nonneg (p1Bern e.compile) = true)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ e.eval x := by
  rw [← E1.eval_compile]; exact p1_eval_bern_nonneg h hx0 hx1
inductive E3 : Type
  | c : ℤ → E3
  | v : E3
  | w : E3
  | q : E3
  | add : E3 → E3 → E3
  | neg : E3 → E3
  | sub : E3 → E3 → E3
  | mul : E3 → E3 → E3
instance : Add E3 := ⟨E3.add⟩
instance : Neg E3 := ⟨E3.neg⟩
instance : Sub E3 := ⟨E3.sub⟩
instance : Mul E3 := ⟨E3.mul⟩
def E3.eval (z y x : ℝ) : E3 → ℝ
  | .c n => (n : ℝ)
  | .v => x
  | .w => y
  | .q => z
  | .add a b => a.eval z y x + b.eval z y x
  | .neg a => -a.eval z y x
  | .sub a b => a.eval z y x - b.eval z y x
  | .mul a b => a.eval z y x * b.eval z y x
@[simp] lemma E3.eval_c (n : ℤ) (z y x : ℝ) : (E3.c n).eval z y x = (n : ℝ) := rfl
@[simp] lemma E3.eval_v (z y x : ℝ) : E3.v.eval z y x = x := rfl
@[simp] lemma E3.eval_w (z y x : ℝ) : E3.w.eval z y x = y := rfl
@[simp] lemma E3.eval_q (z y x : ℝ) : E3.q.eval z y x = z := rfl
@[simp] lemma E3.eval_add (a b : E3) (z y x : ℝ) : (a + b).eval z y x = a.eval z y x + b.eval z y x := rfl
@[simp] lemma E3.eval_neg (a : E3) (z y x : ℝ) : (-a).eval z y x = -a.eval z y x := rfl
@[simp] lemma E3.eval_sub (a b : E3) (z y x : ℝ) : (a - b).eval z y x = a.eval z y x - b.eval z y x := rfl
@[simp] lemma E3.eval_mul (a b : E3) (z y x : ℝ) : (a * b).eval z y x = a.eval z y x * b.eval z y x := rfl
def E3.compile : E3 → P3
  | .c n => c3 n
  | .v => v3
  | .w => w3
  | .q => q3
  | .add a b => a.compile + b.compile
  | .neg a => -a.compile
  | .sub a b => a.compile - b.compile
  | .mul a b => a.compile * b.compile
lemma E3.eval_compile (e : E3) (z y x : ℝ) : eval3 e.compile z y x = e.eval z y x := by
  induction e with
  | c n => simp [E3.compile, E3.eval]
  | v => simp [E3.compile, E3.eval]
  | w => simp [E3.compile, E3.eval]
  | q => simp [E3.compile, E3.eval]
  | add a b iha ihb => simp [E3.compile, E3.eval, iha, ihb]
  | neg a iha => simp [E3.compile, E3.eval, iha]
  | sub a b iha ihb => simp [E3.compile, E3.eval, iha, ihb]
  | mul a b iha ihb => simp [E3.compile, E3.eval, iha, ihb]
theorem E3.eval_nonneg {e : E3} (h : p3Nonneg e.compile = true)
    {z y x : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) (hx : 0 ≤ x) : 0 ≤ e.eval z y x := by
  rw [← E3.eval_compile]; exact p3_eval_nonneg h hz hy hx
theorem E3.eval_bernZ_nonneg {e : E3} (h : p3Nonneg (p3Bern e.compile) = true)
    {z y x : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hy : 0 ≤ y) (hx : 0 ≤ x) : 0 ≤ e.eval z y x := by
  rw [← E3.eval_compile]; exact p3_eval_bernZ_nonneg h hz0 hz1 hy hx
theorem E3.eval_bernZY_nonneg {e : E3} (h : p3Nonneg ((p3Bern e.compile).map p2Bern) = true)
    {z y x : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hx : 0 ≤ x) :
    0 ≤ e.eval z y x := by
  rw [← E3.eval_compile]; exact p3_eval_bernZY_nonneg h hz0 hz1 hy0 hy1 hx
inductive E4 : Type
  | lift : E3 → E4
  | lin : E3 → E3 → E4
  | t : E4
  | add : E4 → E4 → E4
  | neg : E4 → E4
  | sub : E4 → E4 → E4
  | mul : E4 → E4 → E4
  | scale : E3 → E4 → E4
instance : Add E4 := ⟨E4.add⟩
instance : Neg E4 := ⟨E4.neg⟩
instance : Sub E4 := ⟨E4.sub⟩
instance : Mul E4 := ⟨E4.mul⟩
def E4.eval (t z y x : ℝ) : E4 → ℝ
  | .lift a => a.eval z y x
  | .lin a b => a.eval z y x + t * b.eval z y x
  | .t => t
  | .add a b => a.eval t z y x + b.eval t z y x
  | .neg a => -a.eval t z y x
  | .sub a b => a.eval t z y x - b.eval t z y x
  | .mul a b => a.eval t z y x * b.eval t z y x
  | .scale c a => c.eval z y x * a.eval t z y x
@[simp] lemma E4.eval_lift (a : E3) (t z y x : ℝ) : (E4.lift a).eval t z y x = a.eval z y x := rfl
@[simp] lemma E4.eval_lin (a b : E3) (t z y x : ℝ) : (E4.lin a b).eval t z y x = a.eval z y x + t * b.eval z y x := rfl
@[simp] lemma E4.eval_t (t z y x : ℝ) : E4.t.eval t z y x = t := rfl
@[simp] lemma E4.eval_add (a b : E4) (t z y x : ℝ) : (a + b).eval t z y x = a.eval t z y x + b.eval t z y x := rfl
@[simp] lemma E4.eval_neg (a : E4) (t z y x : ℝ) : (-a).eval t z y x = -a.eval t z y x := rfl
@[simp] lemma E4.eval_sub (a b : E4) (t z y x : ℝ) : (a - b).eval t z y x = a.eval t z y x - b.eval t z y x := rfl
@[simp] lemma E4.eval_mul (a b : E4) (t z y x : ℝ) : (a * b).eval t z y x = a.eval t z y x * b.eval t z y x := rfl
@[simp] lemma E4.eval_scale (c : E3) (a : E4) (t z y x : ℝ) : (E4.scale c a).eval t z y x = c.eval z y x * a.eval t z y x := rfl
def E4.compile : E4 → P4
  | .lift a => lift4 a.compile
  | .lin a b => lin4 a.compile b.compile
  | .t => t4
  | .add a b => a.compile + b.compile
  | .neg a => -a.compile
  | .sub a b => a.compile - b.compile
  | .mul a b => a.compile * b.compile
  | .scale c a => p4Scale c.compile a.compile
lemma E4.eval_compile (e : E4) (t z y x : ℝ) : eval4 e.compile t z y x = e.eval t z y x := by
  induction e with
  | lift a => simp [E4.compile, E4.eval, E3.eval_compile]
  | lin a b => simp [E4.compile, E4.eval, E3.eval_compile]
  | t => simp [E4.compile, E4.eval]
  | add a b iha ihb => simp [E4.compile, E4.eval, iha, ihb]
  | neg a iha => simp [E4.compile, E4.eval, iha]
  | sub a b iha ihb => simp [E4.compile, E4.eval, iha, ihb]
  | mul a b iha ihb => simp [E4.compile, E4.eval, iha, ihb]
  | scale c a iha => simp [E4.compile, E4.eval, E3.eval_compile, iha]
theorem E4.eval_bernT_nonneg {e : E4} (h : p4Nonneg (p4Bern e.compile) = true)
    {t z y x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hz : 0 ≤ z) (hy : 0 ≤ y) (hx : 0 ≤ x) :
    0 ≤ e.eval t z y x := by
  rw [← E4.eval_compile]; exact p4_eval_bernT_nonneg h ht0 ht1 hz hy hx
theorem E4.eval_bernTZ_nonneg {e : E4} (h : p4Nonneg ((p4Bern e.compile).map p3Bern) = true)
    {t z y x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hy : 0 ≤ y) (hx : 0 ≤ x) :
    0 ≤ e.eval t z y x := by
  rw [← E4.eval_compile]; exact p4_eval_bernTZ_nonneg h ht0 ht1 hz0 hz1 hy hx
theorem E4.eval_bernTZY_nonneg {e : E4}
    (h : p4Nonneg ((p4Bern e.compile).map (fun q => (p3Bern q).map p2Bern)) = true)
    {t z y x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hx : 0 ≤ x) :
    0 ≤ e.eval t z y x := by
  rw [← E4.eval_compile]; exact p4_eval_bernTZY_nonneg h ht0 ht1 hz0 hz1 hy0 hy1 hx
lemma xVal_eq_sub_one_sub {d k : ℕ} (hk : k + 1 ≤ d) (θ : ℝ) :
    xVal d k θ = ((d : ℝ) - 1) - ((d - k - 1 : ℕ) : ℝ) * (1 - θ) := by
  unfold xVal
  have h1 : ((d - k - 1 : ℕ) : ℝ) = (d : ℝ) - 1 - (k : ℝ) := by
    have hnat : d - k - 1 = d - 1 - k := by omega
    rw [hnat, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [h1]; ring
end PolyCert
section A3Case2
private def a3GammaQExpr : E3 :=
  let bj := .add .v (.c 4)
  let b := .add (.add .v .w) (.c 4)
  let D := .add (.sub b (.c 1)) .q
  let C2s := .sub (.mul (.mul b (.sub b (.c 1))) (.add D (.c 1))) (.mul (.sub bj (.c 3)) D)
  .sub (.mul (.mul (.c 3) D) C2s) (.mul (.mul (.mul b b) D) (.sub (.add bj D) (.c 2)))
private def a3DiscExpr : E3 :=
  let bj := .add .v (.c 4)
  let b := .add (.add .v .w) (.c 4)
  let D := .add (.sub b (.c 1)) .q
  let alphaT := .add (.mul (.mul (.c 3) bj) (.sub bj (.c 3))) (.mul (.c 2) (.mul b b))
  let C2s := .sub (.mul (.mul b (.sub b (.c 1))) (.add D (.c 1))) (.mul (.sub bj (.c 3)) D)
  let betaT := .sub
    (.mul (.c 3) (.add (.mul bj C2s) (.mul (.mul (.mul (.sub bj (.c 3)) b) (.sub b (.c 1))) D)))
    (.mul (.mul (.c 2) (.mul b b)) (.add (.mul b (.sub b (.c 1))) D))
  let gammaT := .sub (.mul (.mul (.c 3) D) C2s) (.mul (.mul (.mul b b) D) (.sub (.add bj D) (.c 2)))
  .sub (.mul (.mul (.mul (.mul (.c 4) b) (.sub b (.c 1))) alphaT) gammaT) (.mul betaT betaT)
private theorem a3GammaQ_cert : p3Nonneg a3GammaQExpr.compile = true := by decide
private theorem a3Disc_cert : p3Nonneg a3DiscExpr.compile = true := by decide
theorem gap1_A3_case2 :
    ∀ d m r1 r0 e j, 8 ≤ d → 1 ≤ m → m + 3 ≤ d → r1 ≤ d - m → 1 ≤ r0 → 1 ≤ e →
      r1 + e ≤ (d - 1) * (d - m) → m + 2 * (d - m) - 2 < 3 * r1 + min r0 e →
      m ≤ j → j + 4 ≤ d →
      rRate d (j + 2) (gap1Theta0 d m r1 r0 e) < rRate d j (gap1ThetaW d m r1 r0 e) →
      1 - 3 / ((d - m : ℕ) : ℝ) ^ 2 ≤
        (qRate d j (gap1ThetaW d m r1 r0 e) / rRate d j (gap1ThetaW d m r1 r0 e)) /
        (qRate d (j + 2) (gap1Theta0 d m r1 r0 e) / rRate d (j + 2) (gap1Theta0 d m r1 r0 e)) := by
  intro d m r1 r0 e j hd8 hm1 hm3 hr1 hr0 he hr1e hgt hmj hj4 hlt
  let θ₀ := gap1Theta0 d m r1 r0 e
  let θW := gap1ThetaW d m r1 r0 e
  let b : ℝ := ((d - m : ℕ) : ℝ)
  let bj : ℝ := ((d - j : ℕ) : ℝ)
  let D : ℝ := (d : ℝ) - 2
  let τ : ℝ := 1 - θW
  let δ : ℝ := θW - θ₀
  let δmax : ℝ := D / (b * (b - 1))
  have hb_ge4 : (4 : ℝ) ≤ b := Nat.cast_le.mpr (by omega : 4 ≤ d - m)
  have hbj_ge4 : (4 : ℝ) ≤ bj := Nat.cast_le.mpr (by omega : 4 ≤ d - j)
  have hbj_le_b : bj ≤ b := Nat.cast_le.mpr (by omega : d - j ≤ d - m)
  have hb_pos : 0 < b := by linarith only [hb_ge4]
  have hb1_pos : 0 < b - 1 := by linarith only [hb_ge4]
  have hD_pos : 0 < D := by
    have hd8r : (8 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd8
    dsimp only [D]; linarith only [hd8r]
  have hθ0_le1 : θ₀ ≤ 1 := gap1Theta0_le_one hm3 hr1e
  have hθW_le1 : θW ≤ 1 := gap1ThetaW_le_one d m r1 r0 e
  have hθ0_le_W : θ₀ ≤ θW := gap1Theta0_le_thetaW hm3 hr1e
  have hτ_nn : 0 ≤ τ := sub_nonneg.mpr hθW_le1
  have hδ_nn : 0 ≤ δ := sub_nonneg.mpr hθ0_le_W
  have hδmax_eq : ((d - 2 : ℕ) : ℝ) / (((d - m : ℕ) : ℝ) * ((d - m - 1 : ℕ) : ℝ)) = δmax := by
    dsimp only [δmax, D, b]
    have hd2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ d)]; norm_num
    have hb1 : ((d - m - 1 : ℕ) : ℝ) = ((d - m : ℕ) : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ d - m)]; norm_num
    rw [hd2, hb1]
  have hθW_def : θW = min 1 (θ₀ + δmax) := by
    dsimp only [θW, θ₀]; unfold gap1ThetaW; rw [hδmax_eq]
  have hδ_le : δ ≤ δmax := by
    dsimp only [δ]; rw [hθW_def]
    have hm := min_le_right 1 (θ₀ + δmax)
    linarith only [hm]
  have hr2_pos : 0 < rRate d (j + 2) θ₀ :=
    rRate_pos_theta0 hm1 hm3 hr1 hr0 he hr1e hgt (by omega) (by omega)
  have hrW_pos : 0 < rRate d j θW := lt_trans hr2_pos hlt
  have hq2_pos : 0 < qRate d (j + 2) θ₀ := by
    have hsub := qRate_sub_rRate (d := d) (k := j + 2) (by omega) θ₀
    have hpos : 0 < ((d - (j + 2) - 1 : ℕ) : ℝ) * (2 - θ₀) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith only [hθ0_le1])
    linarith only [hsub, hr2_pos, hpos]
  have hM2_pos : 0 < qRate d (j + 2) θ₀ / rRate d (j + 2) θ₀ := div_pos hq2_pos hr2_pos
  have hcast_j1 : ((d - j - 1 : ℕ) : ℝ) = bj - 1 := by
    dsimp only [bj]; rw [Nat.cast_sub (by omega : 1 ≤ d - j)]; norm_num
  have hcast_j2 : ((d - (j + 2) : ℕ) : ℝ) = bj - 2 := by
    dsimp only [bj]; have : d - (j + 2) = d - j - 2 := by omega
    rw [this, Nat.cast_sub (by omega : 2 ≤ d - j)]; norm_num
  have hcast_j3 : ((d - (j + 2) - 1 : ℕ) : ℝ) = bj - 3 := by
    dsimp only [bj]; have : d - (j + 2) - 1 = d - j - 3 := by omega
    rw [this, Nat.cast_sub (by omega : 3 ≤ d - j)]; norm_num
  have hxjW : xVal d j θW = D + 1 - (bj - 1) * τ := by
    rw [xVal_eq_sub_one_sub (by omega), hcast_j1]; dsimp only [D, τ]; ring
  have hxj2 : xVal d (j + 2) θ₀ = D + 1 - (bj - 3) * (τ + δ) := by
    rw [xVal_eq_sub_one_sub (by omega), hcast_j3]; dsimp only [D, τ, δ]; ring
  have hrW_eq : rRate d j θW = (bj - 1) * (D - bj * τ) := by
    unfold rRate; rw [hxjW]; dsimp only [bj, D]; ring
  have hqW_eq : qRate d j θW = (bj - 1) * (D + 1 - (bj - 1) * τ) := by
    unfold qRate; rw [hcast_j1, hxjW]
  have hr2_eq : rRate d (j + 2) θ₀ = (bj - 3) * (D - (bj - 2) * (τ + δ)) := by
    unfold rRate; rw [hcast_j2, hxj2]; dsimp only [D]; ring
  have hq2_eq : qRate d (j + 2) θ₀ = (bj - 3) * (D + 1 - (bj - 3) * (τ + δ)) := by
    unfold qRate; rw [hcast_j3, hxj2]
  have hnum_id : qRate d (j + 2) θ₀ * rRate d j θW - qRate d j θW * rRate d (j + 2) θ₀ =
      (bj - 1) * (bj - 3) * (δ * (bj + D - 2) - 2 * τ * (1 + δ + τ)) := by
    rw [hq2_eq, hrW_eq, hqW_eq, hr2_eq]; ring
  have hden_id : qRate d (j + 2) θ₀ * rRate d j θW =
      (bj - 1) * (bj - 3) * ((D - bj * τ) * (D + 1 - (bj - 3) * (τ + δ))) := by
    rw [hq2_eq, hrW_eq]; ring
  suffices hQ : 0 ≤ (3 / b ^ 2) * ((D - bj * τ) * (D + 1 - (bj - 3) * (τ + δ))) -
      (δ * (bj + D - 2) - 2 * τ * (1 + δ + τ)) by
    have hfac_pos : 0 < (bj - 1) * (bj - 3) :=
      mul_pos (by linarith only [hbj_ge4]) (by linarith only [hbj_ge4])
    have hQ_mul : qRate d (j + 2) θ₀ * rRate d j θW - qRate d j θW * rRate d (j + 2) θ₀ ≤
        (3 / b ^ 2) * (qRate d (j + 2) θ₀ * rRate d j θW) := by
      rw [hnum_id, hden_id]
      have h1 := mul_le_mul_of_nonneg_left hQ (le_of_lt hfac_pos)
      linarith only [h1]
    rw [le_div_iff₀ hM2_pos]
    have hgoal : (1 - 3 / b ^ 2) * (qRate d (j + 2) θ₀ * rRate d j θW) ≤
        qRate d j θW * rRate d (j + 2) θ₀ := by linarith only [hQ_mul]
    have hstep : (1 - 3 / b ^ 2) * (qRate d (j + 2) θ₀ / rRate d (j + 2) θ₀) * rRate d j θW ≤
        qRate d j θW := by
      have hrew : (1 - 3 / b ^ 2) * (qRate d (j + 2) θ₀ / rRate d (j + 2) θ₀) * rRate d j θW =
          ((1 - 3 / b ^ 2) * (qRate d (j + 2) θ₀ * rRate d j θW)) / rRate d (j + 2) θ₀ := by
        field_simp [ne_of_gt hr2_pos]
      rw [hrew, div_le_iff₀ hr2_pos]; exact hgoal
    exact (le_div_iff₀ hrW_pos).mpr hstep
  let v : ℝ := bj - 4
  let w : ℝ := b - bj
  let q : ℝ := ((m - 1 : ℕ) : ℝ)
  have hv_nn : 0 ≤ v := by dsimp only [v]; linarith only [hbj_ge4]
  have hw_nn : 0 ≤ w := by dsimp only [w]; linarith only [hbj_le_b]
  have hq_nn : 0 ≤ q := Nat.cast_nonneg _
  have hbj_v : bj = v + 4 := by dsimp only [v]; ring
  have hb_vw : b = v + w + 4 := by dsimp only [v, w]; ring
  have hD_vwq : D = b - 1 + q := by
    dsimp only [D, b, q]
    have hnat : d - 2 = (d - m - 1) + (m - 1) := by omega
    have hcast : ((d - 2 : ℕ) : ℝ) = ((d - m - 1 : ℕ) : ℝ) + ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    have hd2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ d)]; norm_num
    have hb1 : ((d - m - 1 : ℕ) : ℝ) = ((d - m : ℕ) : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ d - m)]; norm_num
    linarith only [hcast, hd2, hb1]
  have hgammaQ_nn : 0 ≤ (3 / b ^ 2) * (D * (D + 1 - (bj - 3) * δmax)) - δmax * (bj + D - 2) := by
    have hcert := E3.eval_nonneg a3GammaQ_cert hq_nn hw_nn hv_nn
    have heval : a3GammaQExpr.eval q w v =
        b ^ 3 * (b - 1) * ((3 / b ^ 2) * (D * (D + 1 - (bj - 3) * δmax)) - δmax * (bj + D - 2)) := by
      simp only [a3GammaQExpr, E3.eval, Int.cast_ofNat, Int.cast_one]
      rw [← hbj_v, ← hb_vw, ← hD_vwq]
      dsimp only [δmax]
      field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]
    rw [heval] at hcert
    exact nonneg_of_mul_nonneg_right hcert (by positivity)
  rcases le_total 1 (θ₀ + δmax) with hcap | hcap
  · have hθW_eq1 : θW = 1 := by rw [hθW_def]; exact min_eq_left hcap
    have hτ0 : τ = 0 := by dsimp only [τ]; linarith only [hθW_eq1]
    rw [hτ0]
    have hdiff : ((3 / b ^ 2) * ((D - bj * 0) * (D + 1 - (bj - 3) * (0 + δ))) -
          (δ * (bj + D - 2) - 2 * 0 * (1 + δ + 0))) -
        ((3 / b ^ 2) * (D * (D + 1 - (bj - 3) * δmax)) - δmax * (bj + D - 2)) =
        (δmax - δ) * ((3 / b ^ 2) * D * (bj - 3) + (bj + D - 2)) := by ring
    have hslope_nn : 0 ≤ (3 / b ^ 2) * D * (bj - 3) + (bj + D - 2) := by
      have h1 : 0 ≤ (3 / b ^ 2) * D * (bj - 3) := by
        have : 0 ≤ bj - 3 := by linarith only [hbj_ge4]
        positivity
      linarith only [h1, hbj_ge4, hD_pos]
    have hmul_nn : 0 ≤ (δmax - δ) * ((3 / b ^ 2) * D * (bj - 3) + (bj + D - 2)) :=
      mul_nonneg (sub_nonneg.mpr hδ_le) hslope_nn
    linarith only [hdiff, hmul_nn, hgammaQ_nn]
  · have hδ_eq : δ = δmax := by dsimp only [δ]; rw [hθW_def, min_eq_right hcap]; ring
    rw [hδ_eq]
    let α : ℝ := (3 / b ^ 2) * bj * (bj - 3) + 2
    let C2 : ℝ := D + 1 - (bj - 3) * δmax
    let β : ℝ := (3 / b ^ 2) * (bj * C2 + (bj - 3) * D) - 2 * (1 + δmax)
    let γQ : ℝ := (3 / b ^ 2) * (D * C2) - δmax * (bj + D - 2)
    have hα_pos : 0 < α := by
      dsimp only [α]
      have h1 : 0 ≤ (3 / b ^ 2) * bj * (bj - 3) := by
        have h3 : 0 ≤ bj - 3 := by linarith only [hbj_ge4]
        positivity
      linarith only [h1]
    have hquad_id : (3 / b ^ 2) * ((D - bj * τ) * (D + 1 - (bj - 3) * (τ + δmax))) -
        (δmax * (bj + D - 2) - 2 * τ * (1 + δmax + τ)) =
        α * τ ^ 2 - β * τ + γQ := by
      dsimp only [α, β, γQ, C2]; ring
    rw [hquad_id]
    have hdisc_nn : 0 ≤ 4 * α * γQ - β ^ 2 := by
      have hcert := E3.eval_nonneg a3Disc_cert hq_nn hw_nn hv_nn
      have heval : a3DiscExpr.eval q w v = b ^ 6 * (b - 1) ^ 2 * (4 * α * γQ - β ^ 2) := by
        simp only [a3DiscExpr, E3.eval, Int.cast_ofNat, Int.cast_one]
        rw [← hbj_v, ← hb_vw, ← hD_vwq]
        dsimp only [α, β, γQ, C2, δmax]
        field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]
      rw [heval] at hcert
      exact nonneg_of_mul_nonneg_right hcert (by positivity)
    have hsq : 0 ≤ (2 * α * τ - β) ^ 2 + (4 * α * γQ - β ^ 2) := add_nonneg (sq_nonneg _) hdisc_nn
    have h4α : 4 * α * (α * τ ^ 2 - β * τ + γQ) = (2 * α * τ - β) ^ 2 + (4 * α * γQ - β ^ 2) := by ring
    exact nonneg_of_mul_nonneg_right (h4α.symm ▸ hsq) (by linarith only [hα_pos])
end A3Case2
section A2LargeS
private def a2MlowExpr : E4 :=
  let b : E3 := .add (.add .v (.mul (.c 2) .w)) (.c 4)
  let j : E3 := .add (.add .v .w) (.c 2)
  let n : E3 := .sub b (.c 1)
  let d : E3 := .add (.add b (.c 1)) .q
  let n2 : E3 := .mul n n
  let n3 : E3 := .mul n2 n
  let F1 : E3 := .sub (.sub (.mul (.c 10) n3) (.mul (.mul (.c 3) j) n2)) (.mul (.c 7) (.mul (.mul j j) j))
  let jp1 : E3 := .add j (.c 1)
  let F0 : E3 := .sub (.sub (.mul (.c 10) n3) (.mul (.mul (.c 3) jp1) n2)) (.mul (.c 7) (.mul (.mul jp1 jp1) jp1))
  let mu1 : E4 := .lin (.mul (.mul jp1 (.sub n j)) (.sub d (.c 1))) (.mul jp1 j)
  let mu2 : E4 := .lin (.mul (.mul j (.sub n (.sub j (.c 1)))) (.sub d (.c 1))) (.mul j (.sub j (.c 1)))
  let c1 : E4 := .lin (.add (.mul (.c 200) n3) (.mul (.sub (.mul (.c 9) d) (.c 20)) F1))
    (.sub (.mul (.c 200) n3) (.mul (.c 20) F1))
  let c0 : E4 := .lin (.add (.mul (.c 200) n3) (.mul (.sub (.mul (.c 9) d) (.c 20)) F0))
    (.sub (.mul (.c 200) n3) (.mul (.c 20) F0))
  .sub (.mul mu1 c1) (.mul c0 mu2)
private theorem a2Mlow_cert : p4Nonneg (p4Bern a2MlowExpr.compile) = true := by decide
theorem gap1_A2_largeS :
    ∀ d m r1 r0 e k, 8 ≤ d → 1 ≤ m → m + 3 ≤ d → r1 ≤ d - m → 1 ≤ r0 → 1 ≤ e →
      r1 + e ≤ (d - 1) * (d - m) → m + 2 * (d - m) - 2 < 3 * r1 + min r0 e →
      m ≤ k → k ≤ d - 3 →
      gap1Gam d m r1 r0 e ≤ 2 * (1 + (r1 : ℝ) / ((d - m : ℕ) : ℝ)) / (d : ℝ) →
      muRate d (k + 1) (gap1Theta0 d m r1 r0 e) < muRate d (k + 2) (gap1Theta0 d m r1 r0 e) →
      0 < gap1M d m r1 r0 e k := by
  intro d m r1 r0 e k hd8 hm1 hm3 hr1 hr0 he hr1e _hgt hmk hk3 hgam_ub hmu_lt
  let θ₀ := gap1Theta0 d m r1 r0 e
  let b : ℕ := d - m
  let j : ℕ := d - k - 2
  let n : ℕ := b - 1
  let tr : ℝ := (r1 : ℝ) / (b : ℝ)
  let x0 : ℝ := xVal d m θ₀
  let gamUb : ℝ := 2 * (1 + tr) / (d : ℝ)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have htr_nn : 0 ≤ tr := div_nonneg (Nat.cast_nonneg _) (le_of_lt hb_pos)
  have htr_le1 : tr ≤ 1 := (div_le_one hb_pos).mpr (Nat.cast_le.mpr hr1)
  have hx0_eq : x0 = ((r1 : ℝ) + ((min r0 e : ℕ) : ℝ)) / (b : ℝ) := by
    dsimp only [x0, θ₀, gap1Theta0, b]
    rw [xVal_thetaShiftRat (by omega), gap1H0_eq hr1]
  have htr_lt_x0 : tr < x0 := by
    rw [hx0_eq]; dsimp only [tr]
    have hH0 : (0 : ℝ) < ((min r0 e : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [add_div]; linarith [div_pos hH0 hb_pos]
  have hx0_nn : 0 ≤ x0 := le_trans htr_nn (le_of_lt htr_lt_x0)
  have ht0_eq : 1 - θ₀ = ((d : ℝ) - 1 - x0) / (n : ℝ) := by
    have h1 : x0 = (d : ℝ) - 1 - (n : ℝ) * (1 - θ₀) := by
      dsimp only [x0, n, b]
      rw [xVal_eq_sub_one_sub (by omega)]
    field_simp [ne_of_gt hn_pos]; linarith
  have hcast_k1 : ((d - (k + 1) : ℕ) : ℝ) = (j : ℝ) + 1 := by
    dsimp only [j]; have h : d - (k + 1) = d - k - 2 + 1 := by omega
    exact_mod_cast h
  have hcast_k2 : ((d - (k + 2) : ℕ) : ℝ) = (j : ℝ) := by
    dsimp only [j]; congr 1
  have hcast_k1m1 : ((d - (k + 1) - 1 : ℕ) : ℝ) = (j : ℝ) := rfl
  have hcast_k2m1 : ((d - (k + 2) - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    dsimp only [j]; have h : d - (k + 2) - 1 = d - k - 2 - 1 := by omega
    rw [h, Nat.cast_sub (by omega : 1 ≤ d - k - 2)]; norm_num
  have hmu1_eq : muRate d (k + 1) θ₀ =
      ((j : ℝ) + 1) * (((n : ℝ) - (j : ℝ)) * ((d : ℝ) - 1) + (j : ℝ) * x0) / (n : ℝ) := by
    unfold muRate; rw [hcast_k1, xVal_eq_sub_one_sub (by omega), hcast_k1m1, ht0_eq]
    field_simp [ne_of_gt hn_pos]; ring
  have hmu2_eq : muRate d (k + 2) θ₀ =
      (j : ℝ) * (((n : ℝ) - ((j : ℝ) - 1)) * ((d : ℝ) - 1) + ((j : ℝ) - 1) * x0) / (n : ℝ) := by
    unfold muRate; rw [hcast_k2, xVal_eq_sub_one_sub (by omega), hcast_k2m1, ht0_eq]
    field_simp [ne_of_gt hn_pos]; ring
  have hmu_diff : muRate d (k + 1) θ₀ - muRate d (k + 2) θ₀ =
      (((n : ℝ) - 2 * (j : ℝ)) * ((d : ℝ) - 1) + 2 * (j : ℝ) * x0) / (n : ℝ) := by
    rw [hmu1_eq, hmu2_eq]; field_simp [ne_of_gt hn_pos]; ring
  have h2j_ge_b : b ≤ 2 * j := by
    have hneg : ((n : ℝ) - 2 * (j : ℝ)) * ((d : ℝ) - 1) + 2 * (j : ℝ) * x0 < 0 := by
      have h1 : muRate d (k + 1) θ₀ - muRate d (k + 2) θ₀ < 0 := sub_neg.mpr hmu_lt
      rw [hmu_diff, div_lt_iff₀ hn_pos] at h1
      linarith
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (8 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd8; linarith
    have h2jx_nn : 0 ≤ 2 * (j : ℝ) * x0 := by positivity
    have hnj : (n : ℝ) < 2 * (j : ℝ) := by nlinarith
    have hnat : n < 2 * j := by exact_mod_cast hnj
    omega
  have hb4 : 4 ≤ b := by omega
  have hj2 : 2 ≤ j := by omega
  let s1 : ℝ := gap1S d m (k + 1)
  let s0 : ℝ := gap1S d m k
  have hs1_mem := gap1S_mem hm3 (by omega : m ≤ k + 1) (by omega : k + 1 ≤ d - 2)
  have hs0_mem := gap1S_mem hm3 hmk (by omega : k ≤ d - 2)
  have hs1_lt_s0 : s1 < s0 := by
    dsimp only [s1, s0]; unfold gap1S
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hf0_lt_f1 : gap1F s0 < gap1F s1 := by
    unfold gap1F
    have hdiff : s0 ^ 3 - s1 ^ 3 = (s0 - s1) * (s0 ^ 2 + s0 * s1 + s1 ^ 2) := by ring
    have hpos : 0 < (s0 - s1) * (s0 ^ 2 + s0 * s1 + s1 ^ 2) := by
      have h1 : 0 < s0 - s1 := sub_pos.mpr hs1_lt_s0
      have h2 : 0 < s0 ^ 2 + s0 * s1 + s1 ^ 2 := by nlinarith [hs1_mem.1, hs0_mem.1]
      exact mul_pos h1 h2
    linarith
  have hmu1_pos : 0 < muRate d (k + 1) θ₀ := by
    rw [hmu1_eq]
    have hnj_pos : (0 : ℝ) < (n : ℝ) - (j : ℝ) := by
      have : (j : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega); linarith
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (8 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd8; linarith
    have hnum_pos : 0 < ((n : ℝ) - (j : ℝ)) * ((d : ℝ) - 1) + (j : ℝ) * x0 := by positivity
    positivity
  have hderiv_gam : muRate d (k + 1) θ₀ * (1 - gap1F s1) - muRate d (k + 2) θ₀ * (1 - gap1F s0) < 0 := by
    have hf1_le1 := (gap1F_nonneg_le_one hs1_mem.1 hs1_mem.2).2
    have h1 : muRate d (k + 1) θ₀ * (1 - gap1F s1) ≤ muRate d (k + 2) θ₀ * (1 - gap1F s1) :=
      mul_le_mul_of_nonneg_right (le_of_lt hmu_lt) (by linarith)
    have h2 : muRate d (k + 2) θ₀ * (1 - gap1F s1) < muRate d (k + 2) θ₀ * (1 - gap1F s0) :=
      mul_lt_mul_of_pos_left (by linarith) (lt_trans hmu1_pos hmu_lt)
    linarith
  let c1Ub : ℝ := gamUb + (9 / 10 - gamUb) * gap1F s1
  let c0Ub : ℝ := gamUb + (9 / 10 - gamUb) * gap1F s0
  have hM_ge_ub : muRate d (k + 1) θ₀ * c1Ub - c0Ub * muRate d (k + 2) θ₀ ≤ gap1M d m r1 r0 e k := by
    unfold gap1M gap1C
    dsimp only [θ₀, c1Ub, c0Ub, s1, s0]
    have hid : (muRate d (k + 1) θ₀ * (gap1Gam d m r1 r0 e + (9 / 10 - gap1Gam d m r1 r0 e) * gap1F s1) -
          (gap1Gam d m r1 r0 e + (9 / 10 - gap1Gam d m r1 r0 e) * gap1F s0) * muRate d (k + 2) θ₀) -
        (muRate d (k + 1) θ₀ * (gamUb + (9 / 10 - gamUb) * gap1F s1) -
          (gamUb + (9 / 10 - gamUb) * gap1F s0) * muRate d (k + 2) θ₀) =
        (gamUb - gap1Gam d m r1 r0 e) *
          (muRate d (k + 2) θ₀ * (1 - gap1F s0) - muRate d (k + 1) θ₀ * (1 - gap1F s1)) := by ring
    have hnn : 0 ≤ (gamUb - gap1Gam d m r1 r0 e) *
        (muRate d (k + 2) θ₀ * (1 - gap1F s0) - muRate d (k + 1) θ₀ * (1 - gap1F s1)) :=
      mul_nonneg (sub_nonneg.mpr hgam_ub) (by linarith)
    dsimp only [θ₀, s1, s0] at hid hnn ⊢
    linarith only [hid, hnn]
  let mu1Tr : ℝ := ((j : ℝ) + 1) * (((n : ℝ) - (j : ℝ)) * ((d : ℝ) - 1) + (j : ℝ) * tr) / (n : ℝ)
  let mu2Tr : ℝ := (j : ℝ) * (((n : ℝ) - ((j : ℝ) - 1)) * ((d : ℝ) - 1) + ((j : ℝ) - 1) * tr) / (n : ℝ)
  have hgamUb_le_half : gamUb ≤ 1 / 2 := by
    dsimp only [gamUb]
    have hd8r : (8 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd8
    rw [div_le_div_iff₀ hd_pos (by norm_num)]; linarith
  have hc1_pos : 0 < c1Ub := by
    dsimp only [c1Ub]
    have hg_pos : 0 < gamUb := by dsimp only [gamUb]; positivity
    have hf1_nn := (gap1F_nonneg_le_one hs1_mem.1 hs1_mem.2).1
    have hmul : 0 ≤ (9 / 10 - gamUb) * gap1F s1 := mul_nonneg (by linarith only [hgamUb_le_half]) hf1_nn
    linarith only [hg_pos, hmul]
  have hc0_le_c1 : c0Ub ≤ c1Ub := by
    dsimp only [c0Ub, c1Ub]
    have hmul : (9 / 10 - gamUb) * gap1F s0 ≤ (9 / 10 - gamUb) * gap1F s1 :=
      mul_le_mul_of_nonneg_left (le_of_lt hf0_lt_f1) (by linarith only [hgamUb_le_half])
    linarith only [hmul]
  have hM_gt_tr : mu1Tr * c1Ub - c0Ub * mu2Tr < muRate d (k + 1) θ₀ * c1Ub - c0Ub * muRate d (k + 2) θ₀ := by
    rw [hmu1_eq, hmu2_eq]
    have hdiff : (((j : ℝ) + 1) * (((n : ℝ) - (j : ℝ)) * ((d : ℝ) - 1) + (j : ℝ) * x0) / (n : ℝ) * c1Ub -
          c0Ub * ((j : ℝ) * (((n : ℝ) - ((j : ℝ) - 1)) * ((d : ℝ) - 1) + ((j : ℝ) - 1) * x0) / (n : ℝ))) -
        (mu1Tr * c1Ub - c0Ub * mu2Tr) =
        (x0 - tr) * ((j : ℝ) / (n : ℝ)) * (((j : ℝ) + 1) * c1Ub - ((j : ℝ) - 1) * c0Ub) := by
      dsimp only [mu1Tr, mu2Tr]; field_simp [ne_of_gt hn_pos]; ring
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcoef_pos : 0 < ((j : ℝ) + 1) * c1Ub - ((j : ℝ) - 1) * c0Ub := by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
      have h1 : ((j : ℝ) - 1) * c0Ub ≤ ((j : ℝ) - 1) * c1Ub :=
        mul_le_mul_of_nonneg_left hc0_le_c1 (by linarith only [hj1])
      linarith only [h1, hc1_pos]
    have hpos : 0 < (x0 - tr) * ((j : ℝ) / (n : ℝ)) * (((j : ℝ) + 1) * c1Ub - ((j : ℝ) - 1) * c0Ub) :=
      mul_pos (mul_pos (sub_pos.mpr htr_lt_x0) (div_pos hj_pos hn_pos)) hcoef_pos
    linarith only [hdiff, hpos]
  suffices hM_tr_nn : 0 ≤ mu1Tr * c1Ub - c0Ub * mu2Tr by linarith only [hM_ge_ub, hM_gt_tr, hM_tr_nn]
  let pv : ℝ := ((2 * j - b : ℕ) : ℝ)
  let uv : ℝ := ((b - 2 - j : ℕ) : ℝ)
  let tm : ℝ := ((m - 1 : ℕ) : ℝ)
  have hp_nn : 0 ≤ pv := Nat.cast_nonneg _
  have hu_nn : 0 ≤ uv := Nat.cast_nonneg _
  have htm_nn : 0 ≤ tm := Nat.cast_nonneg _
  have hb_eq : (b : ℝ) = pv + 2 * uv + 4 := by
    dsimp only [pv, uv]; have h : b = (2 * j - b) + 2 * (b - 2 - j) + 4 := by omega
    exact_mod_cast h
  have hj_eq : (j : ℝ) = pv + uv + 2 := by
    dsimp only [pv, uv]; have h : j = (2 * j - b) + (b - 2 - j) + 2 := by omega
    exact_mod_cast h
  have hn_eq : (n : ℝ) = (b : ℝ) - 1 := by
    dsimp only [n]; rw [Nat.cast_sub (by omega : 1 ≤ b)]; norm_num
  have hd_eq : (d : ℝ) = (b : ℝ) + 1 + tm := by
    dsimp only [b, tm]; have h : d = (d - m) + 1 + (m - 1) := by omega
    exact_mod_cast h
  have hs1_eq : s1 = (j : ℝ) / (n : ℝ) := by
    dsimp only [s1, j, n, b]; unfold gap1S; rfl
  have hs0_eq : s0 = ((j : ℝ) + 1) / (n : ℝ) := by
    dsimp only [s0, j, n, b]; unfold gap1S
    have h : ((d - k - 1 : ℕ) : ℝ) = ((d - k - 2 : ℕ) : ℝ) + 1 := by
      have hn : d - k - 1 = d - k - 2 + 1 := by omega
      exact_mod_cast hn
    rw [h]
  have hcert := E4.eval_bernT_nonneg a2Mlow_cert htr_nn htr_le1 htm_nn hu_nn hp_nn
  have heval : a2MlowExpr.eval tr tm uv pv = 100 * (d : ℝ) * (n : ℝ) ^ 4 * (mu1Tr * c1Ub - c0Ub * mu2Tr) := by
    simp only [a2MlowExpr, E4.eval, E3.eval, Int.cast_ofNat, Int.cast_one]
    rw [← hb_eq, ← hj_eq, ← hn_eq, ← hd_eq]
    dsimp only [mu1Tr, mu2Tr, c1Ub, c0Ub, gamUb]
    rw [hs1_eq, hs0_eq]; unfold gap1F
    field_simp [ne_of_gt hd_pos, ne_of_gt hn_pos]; ring
  rw [heval] at hcert
  exact nonneg_of_mul_nonneg_right hcert (by positivity)
end A2LargeS
section A1CauchySchwarz
noncomputable def gap1CSG (d b : ℕ) (u0 : ℝ) : ℝ :=
  let s := ((d : ℝ) - 1 - u0) / ((b - 2 : ℕ) : ℝ)
  let cp := max 0 ((s - 1) / 2)
  let a1 := u0 - 1 + s - cp
  let amid := a1 + ((d : ℝ) - 1 - u0) / 2
  (2 / ((b - 1 : ℕ) : ℝ)) * (1 / (u0 - 1) + u0 * ((b - 3 : ℕ) : ℝ) / (2 * a1 * amid))
private lemma sum_Ico_telescope (f : ℕ → ℝ) (a : ℕ) :
    ∀ b : ℕ, a ≤ b → ∑ i ∈ Finset.Ico a b, (f i - f (i + 1)) = f a - f b := by
  intro b hab
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ k ih =>
    by_cases hka : a = k + 1
    · subst hka; simp
    · have hak : a ≤ k := by omega
      have hsplit : Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : k ∉ Finset.Ico a k := by simp
      rw [hsplit, Finset.sum_insert hnot, ih hak]; ring
private lemma sum_Ico_sbp (f : ℕ → ℝ) :
    ∀ N : ℕ, 2 ≤ N →
      ∑ i ∈ Finset.Ico 1 N, ((N - i : ℕ) : ℝ) * (f i - f (i + 1)) =
        ((N - 1 : ℕ) : ℝ) * f 1 - ∑ i ∈ Finset.Ico 2 (N + 1), f i := by
  intro N hN
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk
      have h1 : Finset.Ico 1 2 = {1} := by decide
      have h2 : Finset.Ico 2 3 = {2} := by decide
      rw [h1, h2]; simp
    · have hk2 : 2 ≤ k := by omega
      have hsplit : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hk_not : k ∉ Finset.Ico 1 k := by simp
      rw [hsplit, Finset.sum_insert hk_not]
      have hterm : ∀ i ∈ Finset.Ico 1 k,
          ((k + 1 - i : ℕ) : ℝ) * (f i - f (i + 1)) =
            ((k - i : ℕ) : ℝ) * (f i - f (i + 1)) + (f i - f (i + 1)) := by
        intro i hi
        have hi1 := (Finset.mem_Ico.mp hi).1
        have hik := (Finset.mem_Ico.mp hi).2
        have hnat : k + 1 - i = (k - i) + 1 := by omega
        have hcast : ((k + 1 - i : ℕ) : ℝ) = ((k - i : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
        rw [hcast]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ih hk2]
      have htele : ∑ i ∈ Finset.Ico 1 k, (f i - f (i + 1)) = f 1 - f k :=
        sum_Ico_telescope f 1 k (by omega)
      have hsplit2 : Finset.Ico 2 (k + 2) = insert (k + 1) (Finset.Ico 2 (k + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hk1_not : k + 1 ∉ Finset.Ico 2 (k + 1) := by simp
      rw [hsplit2, Finset.sum_insert hk1_not]
      have hkk : ((k + 1 - k : ℕ) : ℝ) = 1 := by norm_num
      have hk1 : ((k + 1 - 1 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
        have h : k + 1 - 1 = k - 1 + 1 := by omega
        exact_mod_cast h
      rw [hkk, hk1, htele]; ring
private lemma sum_Ico_two_id :
    ∀ N : ℕ, 2 ≤ N →
      2 * (∑ i ∈ Finset.Ico 2 (N + 1), (i : ℝ)) = ((N - 1 : ℕ) : ℝ) * ((N : ℝ) + 2) := by
  intro N hN
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk
      have h2 : Finset.Ico 2 3 = {2} := by decide
      rw [h2]; norm_num
    · have hk2 : 2 ≤ k := by omega
      have hsplit : Finset.Ico 2 (k + 2) = insert (k + 1) (Finset.Ico 2 (k + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Ico 2 (k + 1) := by simp
      rw [hsplit, Finset.sum_insert hnot, mul_add, ih hk2]
      have hk1 : ((k + 1 - 1 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
        have h : k + 1 - 1 = k - 1 + 1 := by omega
        exact_mod_cast h
      have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
      rw [hk1, hkm1]; push_cast; ring
private lemma card_sq_le_sum_mul_sum_inv {ι : Type*} (S : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ S, 0 < g i) :
    ((S.card : ℕ) : ℝ) ^ 2 ≤ (∑ i ∈ S, g i) * (∑ i ∈ S, (g i)⁻¹) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (g i)) (fun i => (Real.sqrt (g i))⁻¹)
  have hlhs : ∑ i ∈ S, Real.sqrt (g i) * (Real.sqrt (g i))⁻¹ = ((S.card : ℕ) : ℝ) := by
    calc ∑ i ∈ S, Real.sqrt (g i) * (Real.sqrt (g i))⁻¹
        = ∑ _i ∈ S, (1 : ℝ) := Finset.sum_congr rfl (fun i hi =>
            mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hg i hi))))
      _ = ((S.card : ℕ) : ℝ) := by simp
  have hr1 : ∑ i ∈ S, Real.sqrt (g i) ^ 2 = ∑ i ∈ S, g i :=
    Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (le_of_lt (hg i hi)))
  have hr2 : ∑ i ∈ S, (Real.sqrt (g i))⁻¹ ^ 2 = ∑ i ∈ S, (g i)⁻¹ :=
    Finset.sum_congr rfl (fun i hi => by rw [inv_pow, Real.sq_sqrt (le_of_lt (hg i hi))])
  rw [hlhs, hr1, hr2] at hcs
  exact hcs
theorem gap1Gam_le_CS {d m r1 r0 e : ℕ}
    (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d) (hb4 : 4 ≤ d - m)
    (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e)
    (_hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hgt : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e)
    (hθ_lt : gap1Theta0 d m r1 r0 e < 1) :
    gap1Gam d m r1 r0 e ≤
      ((r1 : ℝ) / ((d - m : ℕ) : ℝ)) * gap1CSG d (d - m) (xVal d (m + 1) (gap1Theta0 d m r1 r0 e)) := by
  let θ₀ := gap1Theta0 d m r1 r0 e
  let b : ℕ := d - m
  let N : ℕ := b - 2
  let u0 : ℝ := xVal d (m + 1) θ₀
  let s : ℝ := 1 - θ₀
  let cp : ℝ := max 0 ((s - 1) / 2)
  let a1 : ℝ := u0 - 1 + s - cp
  let amid : ℝ := a1 + ((d : ℝ) - 1 - u0) / 2
  have hN2 : 2 ≤ N := by dsimp only [N, b]; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < s := sub_pos.mpr hθ_lt
  have hu0_gt : (5 / 3 : ℝ) < u0 := gap1_u0_gt_five_thirds hm1 hm3 hr1 hr0 he hgt
  have hu0_gt1 : 1 < u0 := by linarith only [hu0_gt]
  have hu0_pos : 0 < u0 := by linarith only [hu0_gt]
  have hs_eq : s = ((d : ℝ) - 1 - u0) / (N : ℝ) := by
    have h1 : u0 = ((d : ℝ) - 1) - (N : ℝ) * s := by
      dsimp only [u0, s, N, b]
      rw [xVal_eq_sub_one_sub (by omega)]
      have hnat : d - (m + 1) - 1 = d - m - 2 := by omega
      rw [hnat]
    field_simp [ne_of_gt hN_pos]; linarith only [h1]
  have hNs_eq : (N : ℝ) * s = (d : ℝ) - 1 - u0 := by
    rw [hs_eq]; exact mul_div_cancel₀ _ (ne_of_gt hN_pos)
  have hcp_nn : 0 ≤ cp := le_max_left _ _
  have hs_sub_cp_pos : 0 < s - cp := by
    dsimp only [cp]
    rcases le_total 0 ((s - 1) / 2) with h | h
    · rw [max_eq_right h]; linarith only [hs_pos]
    · rw [max_eq_left h]; linarith only [hs_pos]
  have h1_sub_s_2cp : 0 ≤ 1 - s + 2 * cp := by
    dsimp only [cp]
    rcases le_total 0 ((s - 1) / 2) with h | h
    · rw [max_eq_right h]; linarith only [h]
    · rw [max_eq_left h]; linarith only [h]
  have ha1_pos : 0 < a1 := by dsimp only [a1]; linarith only [hu0_gt1, hs_sub_cp_pos]
  have hamid_pos : 0 < amid := by
    dsimp only [amid]; rw [← hNs_eq]
    have h1 : 0 < (N : ℝ) * s / 2 := by positivity
    linarith only [ha1_pos, h1]
  have hB_reindex : BStar d (m + 1) θ₀ =
      ∑ i ∈ Finset.range N, ((N - i : ℕ) : ℝ) / ((u0 + (i : ℝ) * s) * (u0 + (i : ℝ) * s - 1)) := by
    unfold BStar
    refine Finset.sum_bij (fun j _ => j - (m + 1))
      (fun j hj => by simp only [Finset.mem_range]; have := Finset.mem_Ico.mp hj; dsimp only [N, b]; omega)
      (fun j₁ h₁ j₂ h₂ h => by have := Finset.mem_Ico.mp h₁; have := Finset.mem_Ico.mp h₂; omega)
      (fun i hi => ⟨m + 1 + i, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hi; dsimp only [N, b] at *; omega⟩, by omega⟩)
      (fun j hj => ?_)
    have hj1 := (Finset.mem_Ico.mp hj).1
    have hj2 := (Finset.mem_Ico.mp hj).2
    have hnum : d - 1 - j = N - (j - (m + 1)) := by dsimp only [N, b]; omega
    have hx : xVal d j θ₀ = u0 + ((j - (m + 1) : ℕ) : ℝ) * s := by
      rw [xVal_eq_sub_one_sub (by omega)]
      have h1 : u0 = ((d : ℝ) - 1) - (N : ℝ) * s := by linarith only [hNs_eq]
      have h2 : ((d - j - 1 : ℕ) : ℝ) = (N : ℝ) - ((j - (m + 1) : ℕ) : ℝ) := by
        have hnat : d - j - 1 + (j - (m + 1)) = N := by dsimp only [N, b]; omega
        have hcast : ((d - j - 1 : ℕ) : ℝ) + ((j - (m + 1) : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hnat
        linarith only [hcast]
      rw [h1, h2]; dsimp only [s]; ring
    rw [hnum, hx]
  have hrange_split : Finset.range N = insert 0 (Finset.Ico 1 N) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have h0_not : 0 ∉ Finset.Ico 1 N := by simp
  let invV : ℕ → ℝ := fun i => (u0 - 1 + (i : ℝ) * s - cp)⁻¹
  have hvi_pos : ∀ i : ℕ, 1 ≤ i → 0 < u0 - 1 + (i : ℝ) * s - cp := by
    intro i hi
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have hmul : s ≤ (i : ℝ) * s := by nlinarith only [hi1, hs_pos]
    linarith only [ha1_pos, hmul]
  have hpt_le : ∀ i ∈ Finset.Ico 1 N,
      ((N - i : ℕ) : ℝ) / ((u0 + (i : ℝ) * s) * (u0 + (i : ℝ) * s - 1)) ≤
        (1 / s) * (((N - i : ℕ) : ℝ) * (invV i - invV (i + 1))) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    let vi : ℝ := u0 - 1 + (i : ℝ) * s
    have hvi_gt0 : 0 < vi := by
      have : 0 < (i : ℝ) * s := mul_pos (Nat.cast_pos.mpr (by omega)) hs_pos
      dsimp only [vi]; linarith only [hu0_gt1, this]
    have hvp1 : 0 < vi - cp := hvi_pos i hi1
    have hvp2 : 0 < vi + s - cp := by linarith only [hvp1, hs_pos]
    have hden_ge : (vi - cp) * (vi + s - cp) ≤ vi * (vi + 1) := by
      have hid : vi * (vi + 1) - (vi - cp) * (vi + s - cp) =
          vi * (1 - s + 2 * cp) + cp * (s - cp) := by ring
      have h1 : 0 ≤ vi * (1 - s + 2 * cp) := mul_nonneg (le_of_lt hvi_gt0) h1_sub_s_2cp
      have h2 : 0 ≤ cp * (s - cp) := mul_nonneg hcp_nn (le_of_lt hs_sub_cp_pos)
      linarith only [hid, h1, h2]
    have hinv_diff : invV i - invV (i + 1) = s / ((vi - cp) * (vi + s - cp)) := by
      dsimp only [invV]
      have h1 : u0 - 1 + (i : ℝ) * s - cp = vi - cp := rfl
      have h2 : u0 - 1 + ((i + 1 : ℕ) : ℝ) * s - cp = vi + s - cp := by
        dsimp only [vi]; push_cast; ring
      rw [h1, h2]
      field_simp [ne_of_gt hvp1, ne_of_gt hvp2]; ring
    have h1_le : 1 / ((u0 + (i : ℝ) * s) * (u0 + (i : ℝ) * s - 1)) ≤
        (1 / s) * (invV i - invV (i + 1)) := by
      rw [hinv_diff]
      have hsimp : (1 / s) * (s / ((vi - cp) * (vi + s - cp))) = 1 / ((vi - cp) * (vi + s - cp)) := by
        field_simp [ne_of_gt hs_pos]
      rw [hsimp]
      have heq_den : (u0 + (i : ℝ) * s) * (u0 + (i : ℝ) * s - 1) = vi * (vi + 1) := by
        dsimp only [vi]; ring
      rw [heq_den]
      exact div_le_div_of_nonneg_left zero_le_one (mul_pos hvp1 hvp2) hden_ge
    have hmul := mul_le_mul_of_nonneg_left h1_le (Nat.cast_nonneg (α := ℝ) (N - i))
    have hl : ((N - i : ℕ) : ℝ) * (1 / ((u0 + (i : ℝ) * s) * (u0 + (i : ℝ) * s - 1))) =
        ((N - i : ℕ) : ℝ) / ((u0 + (i : ℝ) * s) * (u0 + (i : ℝ) * s - 1)) := by ring
    have hr : ((N - i : ℕ) : ℝ) * ((1 / s) * (invV i - invV (i + 1))) =
        (1 / s) * (((N - i : ℕ) : ℝ) * (invV i - invV (i + 1))) := by ring
    linarith only [hmul, hl, hr]
  have hsum_le : ∑ i ∈ Finset.Ico 1 N, ((N - i : ℕ) : ℝ) / ((u0 + (i : ℝ) * s) * (u0 + (i : ℝ) * s - 1)) ≤
      (1 / s) * (((N - 1 : ℕ) : ℝ) * invV 1 - ∑ i ∈ Finset.Ico 2 (N + 1), invV i) := by
    calc ∑ i ∈ Finset.Ico 1 N, ((N - i : ℕ) : ℝ) / ((u0 + (i : ℝ) * s) * (u0 + (i : ℝ) * s - 1))
        ≤ ∑ i ∈ Finset.Ico 1 N, (1 / s) * (((N - i : ℕ) : ℝ) * (invV i - invV (i + 1))) :=
          Finset.sum_le_sum hpt_le
      _ = (1 / s) * ∑ i ∈ Finset.Ico 1 N, ((N - i : ℕ) : ℝ) * (invV i - invV (i + 1)) := by
          rw [← Finset.mul_sum]
      _ = (1 / s) * (((N - 1 : ℕ) : ℝ) * invV 1 - ∑ i ∈ Finset.Ico 2 (N + 1), invV i) := by
          rw [sum_Ico_sbp invV N hN2]
  have hcs_sum : ((N - 1 : ℕ) : ℝ) / amid ≤ ∑ i ∈ Finset.Ico 2 (N + 1), invV i := by
    let g : ℕ → ℝ := fun i => u0 - 1 + (i : ℝ) * s - cp
    have hg_pos : ∀ i ∈ Finset.Ico 2 (N + 1), 0 < g i :=
      fun i hi => hvi_pos i (by have := (Finset.mem_Ico.mp hi).1; omega)
    have hcs := card_sq_le_sum_mul_sum_inv (Finset.Ico 2 (N + 1)) g hg_pos
    have hcard : (Finset.Ico 2 (N + 1)).card = N - 1 := by simp
    have hsum_g : ∑ i ∈ Finset.Ico 2 (N + 1), g i = ((N - 1 : ℕ) : ℝ) * amid := by
      have hsplit_g : ∑ i ∈ Finset.Ico 2 (N + 1), g i =
          ∑ i ∈ Finset.Ico 2 (N + 1), (u0 - 1 - cp) + s * ∑ i ∈ Finset.Ico 2 (N + 1), (i : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_); dsimp only [g]; ring
      rw [hsplit_g, Finset.sum_const, hcard, nsmul_eq_mul]
      have hid := sum_Ico_two_id N hN2
      have hsum_i : ∑ i ∈ Finset.Ico 2 (N + 1), (i : ℝ) = ((N - 1 : ℕ) : ℝ) * ((N : ℝ) + 2) / 2 := by
        linarith only [hid]
      rw [hsum_i]; dsimp only [amid, a1]; rw [← hNs_eq]; ring
    rw [hcard, hsum_g] at hcs
    have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hinv_eq : ∑ i ∈ Finset.Ico 2 (N + 1), (g i)⁻¹ = ∑ i ∈ Finset.Ico 2 (N + 1), invV i := rfl
    rw [hinv_eq] at hcs
    rw [div_le_iff₀ hamid_pos]
    have hmul : ((N - 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ) ≤
        ((N - 1 : ℕ) : ℝ) * (amid * ∑ i ∈ Finset.Ico 2 (N + 1), invV i) := by
      linarith only [hcs, show ((N - 1 : ℕ) : ℝ) ^ 2 = ((N - 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ) by ring,
        show ((N - 1 : ℕ) : ℝ) * amid * ∑ i ∈ Finset.Ico 2 (N + 1), invV i =
          ((N - 1 : ℕ) : ℝ) * (amid * ∑ i ∈ Finset.Ico 2 (N + 1), invV i) by ring]
    have := le_of_mul_le_mul_left hmul hNm1_pos
    linarith only [this]
  have hinvV1 : invV 1 = a1⁻¹ := by dsimp only [invV, a1]; simp
  have hB_bound : BStar d (m + 1) θ₀ ≤
      (N : ℝ) / (u0 * (u0 - 1)) + ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) / (2 * a1 * amid) := by
    rw [hB_reindex, hrange_split, Finset.sum_insert h0_not]
    have h0_term : ((N - 0 : ℕ) : ℝ) / ((u0 + ((0 : ℕ) : ℝ) * s) * (u0 + ((0 : ℕ) : ℝ) * s - 1)) =
        (N : ℝ) / (u0 * (u0 - 1)) := by simp
    rw [h0_term]
    have hdiff_le : (1 / s) * (((N - 1 : ℕ) : ℝ) * invV 1 - ∑ i ∈ Finset.Ico 2 (N + 1), invV i) ≤
        ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) / (2 * a1 * amid) := by
      have h1 : ((N - 1 : ℕ) : ℝ) * invV 1 - ∑ i ∈ Finset.Ico 2 (N + 1), invV i ≤
          ((N - 1 : ℕ) : ℝ) / a1 - ((N - 1 : ℕ) : ℝ) / amid := by
        rw [hinvV1, div_eq_mul_inv]; linarith only [hcs_sum]
      have h2 : (1 / s) * (((N - 1 : ℕ) : ℝ) / a1 - ((N - 1 : ℕ) : ℝ) / amid) =
          ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) / (2 * a1 * amid) := by
        have hmid_diff : amid - a1 = (N : ℝ) * s / 2 := by dsimp only [amid]; rw [← hNs_eq]; ring
        have hnum : ((N - 1 : ℕ) : ℝ) / a1 - ((N - 1 : ℕ) : ℝ) / amid =
            ((N - 1 : ℕ) : ℝ) * (amid - a1) / (a1 * amid) := by
          field_simp [ne_of_gt ha1_pos, ne_of_gt hamid_pos]
        rw [hnum, hmid_diff]; field_simp [ne_of_gt hs_pos, ne_of_gt ha1_pos, ne_of_gt hamid_pos]
      have h3 := mul_le_mul_of_nonneg_left h1 (le_of_lt (div_pos zero_lt_one hs_pos))
      linarith only [h3, h2]
    linarith only [hsum_le, hdiff_le]
  unfold gap1Gam gap1AlphaM gap1CSG
  dsimp only [θ₀, b, N, u0, s, cp, a1, amid] at hB_bound hs_eq hN_pos hb_pos hb1_pos hu0_pos hu0_gt1 ha1_pos hamid_pos ⊢
  have hcoef_nn : 0 ≤ (r1 : ℝ) / ((d - m : ℕ) : ℝ) *
      (2 / (((d - m - 1 : ℕ) : ℝ) * ((d - m - 2 : ℕ) : ℝ))) * xVal d (m + 1) (gap1Theta0 d m r1 r0 e) := by
    positivity
  refine le_trans (mul_le_mul_of_nonneg_left hB_bound hcoef_nn) (le_of_eq ?_)
  have hN_ne : ((d - m - 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hb1_ne : ((d - m - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hb1_pos
  have hu0_ne : xVal d (m + 1) (gap1Theta0 d m r1 r0 e) ≠ 0 := ne_of_gt hu0_pos
  have hu1_ne : xVal d (m + 1) (gap1Theta0 d m r1 r0 e) - 1 ≠ 0 := by linarith only [hu0_gt1]
  have hN1_eq : ((d - m - 2 - 1 : ℕ) : ℝ) = ((d - m - 3 : ℕ) : ℝ) := by congr 1
  rw [hN1_eq, ← hs_eq]
  field_simp [hN_ne, hb1_ne, hu0_ne, hu1_ne, ne_of_gt ha1_pos, ne_of_gt hamid_pos]
noncomputable def gap1CSGBox (d b : ℕ) (ta tb : ℝ) : ℝ :=
  let u0a := (d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * ta
  let u0b := (d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * tb
  let cpb := max 0 ((tb - 1) / 2)
  let a1b := u0b - 1 + tb - cpb
  let amidb := a1b + ((b - 2 : ℕ) : ℝ) * tb / 2
  (2 / ((b - 1 : ℕ) : ℝ)) * (1 / (u0b - 1) + u0a * ((b - 3 : ℕ) : ℝ) / (2 * a1b * amidb))
lemma gap1CSG_le_box {d b : ℕ} (hb4 : 4 ≤ b) {ta t0 tb : ℝ}
    (hta : ta ≤ t0) (htb : t0 ≤ tb)
    (hu0b : 1 < (d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * tb)
    (ha1b : 0 < (d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * tb - 1 + tb - max 0 ((tb - 1) / 2))
    (hamidb : 0 < (d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * tb - 1 + tb - max 0 ((tb - 1) / 2) +
      ((b - 2 : ℕ) : ℝ) * tb / 2) :
    gap1CSG d b ((d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * t0) ≤ gap1CSGBox d b ta tb := by
  have hb2_pos : (0 : ℝ) < ((b - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb3_nn : (0 : ℝ) ≤ ((b - 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hb4_nn : (0 : ℝ) ≤ ((b - 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hs_eq : ((d : ℝ) - 1 - ((d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * t0)) / ((b - 2 : ℕ) : ℝ) = t0 := by
    field_simp [ne_of_gt hb2_pos]; ring
  unfold gap1CSG gap1CSGBox
  rw [hs_eq]
  have hu0_le : (d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * t0 ≤ (d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * ta := by
    have := mul_le_mul_of_nonneg_left hta (le_of_lt hb2_pos); linarith only [this]
  have hu0_ge : (d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * tb ≤ (d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * t0 := by
    have := mul_le_mul_of_nonneg_left htb (le_of_lt hb2_pos); linarith only [this]
  have hu0_nn : 0 ≤ (d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * t0 := by linarith only [hu0b, hu0_ge]
  have hcp_le : max 0 ((t0 - 1) / 2) - max 0 ((tb - 1) / 2) ≤ (tb - t0) / 2 := by
    rcases le_total 0 ((t0 - 1) / 2) with h1 | h1
    · rw [max_eq_right h1, max_eq_right (by linarith only [h1, htb])]; linarith only [htb]
    · rw [max_eq_left h1]
      have : 0 ≤ max 0 ((tb - 1) / 2) := le_max_left _ _
      linarith only [this, htb]
  have hcp_mono : max 0 ((t0 - 1) / 2) ≤ max 0 ((tb - 1) / 2) :=
    max_le_max le_rfl (by linarith only [htb])
  have hsub_b3 : ((b - 2 : ℕ) : ℝ) - 1 = ((b - 3 : ℕ) : ℝ) := by
    have h : b - 2 = b - 3 + 1 := by omega
    have hc : ((b - 2 : ℕ) : ℝ) = ((b - 3 : ℕ) : ℝ) + 1 := by exact_mod_cast h
    linarith only [hc]
  have hsub_b4 : ((b - 2 : ℕ) : ℝ) - 2 = ((b - 4 : ℕ) : ℝ) := by
    have h : b - 2 = b - 4 + 2 := by omega
    have hc : ((b - 2 : ℕ) : ℝ) = ((b - 4 : ℕ) : ℝ) + 2 := by exact_mod_cast h
    linarith only [hc]
  have ha1_ge : (d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * tb - 1 + tb - max 0 ((tb - 1) / 2) ≤
      (d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * t0 - 1 + t0 - max 0 ((t0 - 1) / 2) := by
    have h1 : (((b - 2 : ℕ) : ℝ) - 1) * (tb - t0) ≥ 0 :=
      mul_nonneg (by linarith only [hsub_b3, hb3_nn]) (sub_nonneg.mpr htb)
    linarith only [h1, hcp_mono]
  have hamid_ge : (d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * tb - 1 + tb - max 0 ((tb - 1) / 2) +
        ((b - 2 : ℕ) : ℝ) * tb / 2 ≤
      (d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * t0 - 1 + t0 - max 0 ((t0 - 1) / 2) +
        ((d : ℝ) - 1 - ((d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * t0)) / 2 := by
    have h1 : (((b - 2 : ℕ) : ℝ) - 2) * (tb - t0) / 2 ≥ 0 :=
      div_nonneg (mul_nonneg (by linarith only [hsub_b4, hb4_nn]) (sub_nonneg.mpr htb)) (by norm_num)
    linarith only [h1, hcp_mono]
  have h1_term : 1 / ((d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * t0 - 1) ≤
      1 / ((d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * tb - 1) :=
    div_le_div_of_nonneg_left zero_le_one (by linarith only [hu0b]) (by linarith only [hu0_ge])
  have h2_term : ((d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * t0) * ((b - 3 : ℕ) : ℝ) /
        (2 * ((d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * t0 - 1 + t0 - max 0 ((t0 - 1) / 2)) *
          ((d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * t0 - 1 + t0 - max 0 ((t0 - 1) / 2) +
            ((d : ℝ) - 1 - ((d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * t0)) / 2)) ≤
      ((d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * ta) * ((b - 3 : ℕ) : ℝ) /
        (2 * ((d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * tb - 1 + tb - max 0 ((tb - 1) / 2)) *
          ((d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * tb - 1 + tb - max 0 ((tb - 1) / 2) +
            ((b - 2 : ℕ) : ℝ) * tb / 2)) := by
    have hnum_le := mul_le_mul_of_nonneg_right hu0_le hb3_nn
    have ha1_t0_pos : 0 < (d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * t0 - 1 + t0 - max 0 ((t0 - 1) / 2) := by
      linarith only [ha1b, ha1_ge]
    have hden_ge : 2 * ((d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * tb - 1 + tb - max 0 ((tb - 1) / 2)) *
          ((d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * tb - 1 + tb - max 0 ((tb - 1) / 2) + ((b - 2 : ℕ) : ℝ) * tb / 2) ≤
        2 * ((d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * t0 - 1 + t0 - max 0 ((t0 - 1) / 2)) *
          ((d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * t0 - 1 + t0 - max 0 ((t0 - 1) / 2) +
            ((d : ℝ) - 1 - ((d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * t0)) / 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha1_ge (by norm_num)) hamid_ge
        (le_of_lt hamidb) (by linarith only [ha1_t0_pos])
    have hu0a_nn : 0 ≤ (d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * ta := by linarith only [hu0_nn, hu0_le]
    exact div_le_div₀ (mul_nonneg hu0a_nn hb3_nn) hnum_le (by positivity) hden_ge
  exact mul_le_mul_of_nonneg_left (add_le_add h1_term h2_term) (by positivity)
end A1CauchySchwarz
section A1Certificates
private def a1NumLe1E3 (dv bv u0v : E3) : E3 :=
  let Sv := dv - .c 1 - u0v
  let A1 := (bv - .c 2) * (u0v - .c 1) + Sv
  let A2 := (bv - .c 2) * (u0v + dv - .c 3) + .c 2 * Sv
  .c 4 * (bv - .c 1) * (u0v - .c 1) * A1 * A2 -
    .c 2 * dv * (A1 * A2 + u0v * (bv - .c 3) * (bv - .c 2) * (bv - .c 2) * (u0v - .c 1))
private def a1NumGt1E3 (dv bv U0v : E3) : E3 :=
  let bm1 := bv - .c 1
  let bm2 := bv - .c 2
  let A1 := (.c 2 * bv - .c 5) * U0v + bm1 * (dv - bv + .c 1)
  let A2 := A1 + bm2 * (bm1 * (dv - .c 1) - U0v)
  .c 4 * (U0v - bm1) * A1 * A2 -
    dv * (.c 2 * A1 * A2 + .c 4 * bm2 * bm2 * (bv - .c 3) * U0v * (U0v - bm1))
private def a1NumGt1E4 (dv bv U0v : E4) : E4 :=
  let bm1 := bv - .lift (.c 1)
  let bm2 := bv - .lift (.c 2)
  let A1 := (.lift (.c 2) * bv - .lift (.c 5)) * U0v + bm1 * (dv - bv + .lift (.c 1))
  let A2 := A1 + bm2 * (bm1 * (dv - .lift (.c 1)) - U0v)
  .lift (.c 4) * (U0v - bm1) * A1 * A2 -
    dv * (.lift (.c 2) * A1 * A2 + .lift (.c 4) * bm2 * bm2 * (bv - .lift (.c 3)) * U0v * (U0v - bm1))
private def r2ALe1Expr : E3 :=
  let dv : E3 := .v + .c 17
  let u4 : E3 := .c 20 + (.v + .c 1) * .q
  let b4 : E3 := (.c 4 * dv + .c 4 - u4) * (.c 1 - .w) + .c 4 * (dv - .c 1) * .w
  let S4 := .c 4 * (dv - .c 1) - u4
  let A1s := (b4 - .c 8) * (u4 - .c 4) + .c 4 * S4
  let A2s := (b4 - .c 8) * (u4 + .c 4 * dv - .c 12) + .c 8 * S4
  .c 4 * (b4 - .c 4) * (u4 - .c 4) * A1s * A2s -
    .c 2 * dv * (.c 16 * A1s * A2s + .c 4 * u4 * (b4 - .c 12) * (b4 - .c 8) * (b4 - .c 8) * (u4 - .c 4))
private def r2AGt1Expr : E3 :=
  let dv : E3 := .v + .c 17
  let u20 : E3 := .c 100 + .c 5 * (.v + .c 1) * .q
  let b20 : E3 := (.c 4 * dv + .c 16) * (.c 1 - .w) + (.c 20 * dv + .c 20 - u20) * .w
  let bm1 := b20 - .c 20
  let bm2 := b20 - .c 40
  let bm3 := b20 - .c 60
  let U0s := bm1 * u20
  let A1s := (.c 2 * b20 - .c 100) * U0s + .c 20 * bm1 * (.c 20 * dv - b20 + .c 20)
  let A2s := A1s + bm2 * (.c 20 * bm1 * (dv - .c 1) - U0s)
  .c 4 * (U0s - .c 20 * bm1) * A1s * A2s -
    dv * (.c 800 * A1s * A2s + .c 80 * bm2 * bm2 * bm3 * U0s * (U0s - .c 20 * bm1))
private def r2BExpr : E3 :=
  let bv : E3 := .v + .c 5
  let dv : E3 := .c 5 * bv - .c 4 + .w
  let bm1 := bv - .c 1
  let bm2 := bv - .c 2
  let U4 := .c 4 * (dv - .c 1) * (.c 1 - .q) + bm1 * (dv + .c 4) * .q
  let A1s := (.c 2 * bv - .c 5) * U4 + .c 4 * bm1 * (dv - bv + .c 1)
  let A2s := A1s + bm2 * (.c 4 * bm1 * (dv - .c 1) - U4)
  .c 4 * (U4 - .c 4 * bm1) * A1s * A2s -
    dv * (.c 8 * A1s * A2s + .c 16 * bm2 * bm2 * (bv - .c 3) * U4 * (U4 - .c 4 * bm1))
private def r3aGe16Expr (mInt : ℤ) : E3 :=
  let dv : E3 := .v + .c 16
  let bv : E3 := dv - .c mInt
  let u0v : E3 := .c (mInt + 1) * (.c 1 - .q) + .c 5 * .q
  a1NumLe1E3 dv bv u0v
private def r3aLe15Expr (mInt dloInt : ℤ) : E3 :=
  let dv : E3 := .c dloInt * (.c 1 - .w) + .c 15 * .w
  let bv : E3 := dv - .c mInt
  let u4 : E3 := .c (4 * (mInt + 1)) * (.c 1 - .q) + (dv + .c 4) * .q
  let S4 := .c 4 * (dv - .c 1) - u4
  let A1s := (bv - .c 2) * (u4 - .c 4) + S4
  let A2s := (bv - .c 2) * (u4 + .c 4 * dv - .c 12) + .c 2 * S4
  .c 4 * (bv - .c 1) * (u4 - .c 4) * A1s * A2s -
    .c 2 * dv * (.c 4 * A1s * A2s + .c 4 * u4 * (bv - .c 3) * (bv - .c 2) * (bv - .c 2) * (u4 - .c 4))
private def r3bM2Expr : E3 :=
  let bv : E3 := .v + .c 6
  let dv : E3 := bv + .c 2
  let U0v : E3 := (.c 2 * bv - .c 1) * (.c 1 - .q) + .c 3 * (bv - .c 1) * .q
  a1NumGt1E3 dv bv U0v
private def r3bM3Expr : E3 :=
  let bv : E3 := .v + .c 9
  let dv : E3 := bv + .c 3
  let U0v : E3 := (.c 2 * bv) * (.c 1 - .q) + .c 4 * (bv - .c 1) * .q
  a1NumGt1E3 dv bv U0v
private def r3bM4Ge12Expr : E3 :=
  let bv : E3 := .v + .c 12
  let mv : E3 := .c 4 * (.c 1 - .w) + (.c 3 * bv - .c 2) * .w
  let dv : E3 := bv + mv
  let U0v : E3 := (mv + .c 2 * bv - .c 3) * (.c 1 - .q) + .c 5 * (bv - .c 1) * .q
  a1NumGt1E3 dv bv U0v
private def r3bM4MidExpr : E4 :=
  let bv : E3 := .c 5 + .c 6 * .w
  let mv : E3 := (.c 16 - bv) * (.c 1 - .q) + (.c 3 * bv - .c 2) * .q
  let dv : E3 := bv + mv
  let U0lo : E3 := mv + .c 2 * bv - .c 3
  let U0hi : E3 := .c 5 * (bv - .c 1)
  let U0v : E4 := .lin U0lo (U0hi - U0lo)
  a1NumGt1E4 (.lift dv) (.lift bv) U0v
private def r3bFinExpr (d m : ℕ) : E1 :=
  let b : ℤ := (d - m : ℕ)
  let bm1 : ℤ := b - 1
  let bm2 : ℤ := b - 2
  let bm3 : ℤ := b - 3
  let hi4 : ℤ := min (4 * (m + 1 : ℕ)) (min 20 (d + 4 : ℕ))
  let lo4 : ℤ := 4 * ((m : ℤ) + 2 * b - 3)
  let W : E1 := .c lo4 + .c (hi4 * bm1 - lo4) * .x
  let Wm : E1 := W - .c (4 * bm1)
  let A1 : E1 := .c (2 * b - 5) * W + .c (4 * bm1 * ((m : ℤ) + 1))
  let A2 : E1 := A1 + .c bm2 * (.c (4 * bm1 * ((d : ℤ) - 1)) - W)
  .c 4 * Wm * A1 * A2 - .c (d : ℤ) * (.c 8 * A1 * A2 + .c (16 * bm2 * bm2 * bm3) * W * Wm)
private def r3bFinPairs : List (ℕ × ℕ) :=
  (List.range 8).flatMap fun di =>
    let d := di + 8
    (List.range (d - 5)).filterMap fun mi =>
      let m := mi + 2
      let b := d - m
      let hi4 := min (4 * (m + 1)) (min 20 (d + 4))
      let lo4 := 4 * (m + 2 * b - 3)
      if lo4 < hi4 * (b - 1) then some (d, m) else none
private theorem r3bFin_cert :
    r3bFinPairs.all (fun p => p1Nonneg (p1Bern (r3bFinExpr p.1 p.2).compile)) = true := by decide
private def r3cNumE3 (dv bv Xv : E3) : E3 :=
  let mv := dv - bv
  let bm1 := bv - .c 1
  let bm2 := bv - .c 2
  let U0s := .c 3 * bv * (dv - .c 1) + bm2 * Xv
  let A1s := (.c 2 * bv - .c 5) * U0s + .c 3 * bv * bm1 * (mv + .c 1)
  let A2s := A1s + bm2 * (.c 3 * bv * bm1 * (dv - .c 1) - U0s)
  .c 2 * (.c 3 * bv + Xv) * (U0s - .c 3 * bv * bm1) * A1s * A2s -
    dv * Xv * (.c 6 * bv * A1s * A2s + .c 12 * bv * bm2 * bm2 * (bv - .c 3) * U0s * (U0s - .c 3 * bv * bm1))
private def r3cSmallExpr (mInt bLo : ℤ) : E3 :=
  let bv : E3 := .v + .c bLo
  let dv : E3 := bv + .c mInt
  let Xv : E3 := (dv + bv - .c 1) * (.c 1 - .q) + .c 3 * bv * .q
  r3cNumE3 dv bv Xv
private def r3cGe4Expr : E4 :=
  let mv : E3 := .w + .c 4
  let bv : E3 := .w + .v + .c 4
  let dv : E3 := bv + mv
  let bm1 : E3 := bv - .c 1
  let bm2 : E3 := bv - .c 2
  let Xlo : E3 := dv + bv - .c 1
  let Xhi : E3 := .c 3 * bv
  let Xv : E4 := .lin Xlo (Xhi - Xlo)
  let U0s : E4 := .lift (.c 3 * bv * (dv - .c 1)) + .scale bm2 Xv
  let A1s : E4 := .scale (.c 2 * bv - .c 5) U0s + .lift (.c 3 * bv * bm1 * (mv + .c 1))
  let A2s : E4 := A1s + .scale bm2 (.lift (.c 3 * bv * bm1 * (dv - .c 1)) - U0s)
  let U0m : E4 := U0s - .lift (.c 3 * bv * bm1)
  .lift (.c 2) * (.lift (.c 3 * bv) + Xv) * U0m * A1s * A2s -
    .scale dv (Xv * (.scale (.c 6 * bv) (A1s * A2s) +
      .scale (.c 12 * bv * bm2 * bm2 * (bv - .c 3)) (U0s * U0m)))
private theorem r2ALe1_cert : p3Nonneg ((p3Bern r2ALe1Expr.compile).map p2Bern) = true := by decide
private theorem r2AGt1_cert : p3Nonneg ((p3Bern r2AGt1Expr.compile).map p2Bern) = true := by decide
private theorem r2B_cert : p3Nonneg (p3Bern r2BExpr.compile) = true := by decide
private theorem r3aGe16_1_cert : p3Nonneg (p3Bern (r3aGe16Expr 1).compile) = true := by decide
private theorem r3aGe16_2_cert : p3Nonneg (p3Bern (r3aGe16Expr 2).compile) = true := by decide
private theorem r3aGe16_3_cert : p3Nonneg (p3Bern (r3aGe16Expr 3).compile) = true := by decide
private theorem r3aLe15_1_cert : p3Nonneg ((p3Bern (r3aLe15Expr 1 8).compile).map p2Bern) = true := by decide
private theorem r3aLe15_2_cert : p3Nonneg ((p3Bern (r3aLe15Expr 2 9).compile).map p2Bern) = true := by decide
private theorem r3aLe15_3_cert : p3Nonneg ((p3Bern (r3aLe15Expr 3 13).compile).map p2Bern) = true := by decide
private theorem r3bM2_cert : p3Nonneg (p3Bern r3bM2Expr.compile) = true := by decide
private theorem r3bM3_cert : p3Nonneg (p3Bern r3bM3Expr.compile) = true := by decide
private theorem r3bM4Ge12_cert : p3Nonneg ((p3Bern r3bM4Ge12Expr.compile).map p2Bern) = true := by decide
private theorem r3bM4Mid_cert :
    p4Nonneg ((p4Bern r3bM4MidExpr.compile).map (fun q => (p3Bern q).map p2Bern)) = true := by decide
private theorem r3cSmall_1_cert : p3Nonneg (p3Bern (r3cSmallExpr 1 7).compile) = true := by decide
private theorem r3cSmall_2_cert : p3Nonneg (p3Bern (r3cSmallExpr 2 6).compile) = true := by decide
private theorem r3cSmall_3_cert : p3Nonneg (p3Bern (r3cSmallExpr 3 5).compile) = true := by decide
private theorem r3cGe4_cert : p4Nonneg (p4Bern r3cGe4Expr.compile) = true := by decide
private lemma tr_mul_G_le_of_G_le_4div {d : ℕ} (hd : 0 < d) {tr G : ℝ}
    (htr0 : 0 ≤ tr) (htr1 : tr ≤ 1) (hG : G ≤ 4 / (d : ℝ)) :
    tr * G ≤ 2 * (1 + tr) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 : tr * G ≤ tr * (4 / (d : ℝ)) := mul_le_mul_of_nonneg_left hG htr0
  have h2 : tr * (4 / (d : ℝ)) ≤ 2 * (1 + tr) / (d : ℝ) := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hd_pos]; linarith only [htr1]
  linarith only [h1, h2]
private lemma tr_mul_G_le_of_x0_endpoint {d : ℕ} (hd : 0 < d) {tr x0 G : ℝ}
    (htr0 : 0 ≤ tr) (htr_le : tr ≤ x0) (hx0_pos : 0 < x0) (hG_end : x0 * G ≤ 2 * (1 + x0) / (d : ℝ)) :
    tr * G ≤ 2 * (1 + tr) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 : x0 * (2 * (1 + tr) / (d : ℝ) - tr * G) =
      (x0 - tr) * (2 / (d : ℝ)) + tr * (2 * (1 + x0) / (d : ℝ) - x0 * G) := by ring
  have hnn : 0 ≤ (x0 - tr) * (2 / (d : ℝ)) + tr * (2 * (1 + x0) / (d : ℝ) - x0 * G) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr htr_le) (by positivity))
      (mul_nonneg htr0 (sub_nonneg.mpr hG_end))
  have h2 := nonneg_of_mul_nonneg_right (h1.symm ▸ hnn) hx0_pos
  linarith only [h2]
private lemma gap1CSG_le_4div_of_s_le1 {d b : ℕ} (hb4 : 4 ≤ b) (hd : 0 < d) {u0 : ℝ}
    (hu0 : 1 < u0) (hs0 : 0 ≤ (d : ℝ) - 1 - u0)
    (hs1 : (d : ℝ) - 1 - u0 ≤ ((b - 2 : ℕ) : ℝ))
    (hnum : 0 ≤ 4 * (((b : ℝ) - 1) * (u0 - 1)) *
        (((b : ℝ) - 2) * (u0 - 1) + ((d : ℝ) - 1 - u0)) *
        (((b : ℝ) - 2) * (u0 + (d : ℝ) - 3) + 2 * ((d : ℝ) - 1 - u0)) -
      2 * (d : ℝ) * ((((b : ℝ) - 2) * (u0 - 1) + ((d : ℝ) - 1 - u0)) *
          (((b : ℝ) - 2) * (u0 + (d : ℝ) - 3) + 2 * ((d : ℝ) - 1 - u0)) +
        u0 * ((b : ℝ) - 3) * ((b : ℝ) - 2) ^ 2 * (u0 - 1))) :
    gap1CSG d b u0 ≤ 4 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hb1_eq : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ b)]; norm_num
  have hb2_eq : ((b - 2 : ℕ) : ℝ) = (b : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ b)]; norm_num
  have hb3_eq : ((b - 3 : ℕ) : ℝ) = (b : ℝ) - 3 := by rw [Nat.cast_sub (by omega : 3 ≤ b)]; norm_num
  have hb4r : (4 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb4
  have hb1_pos : 0 < (b : ℝ) - 1 := by linarith only [hb4r]
  have hb2_pos : 0 < (b : ℝ) - 2 := by linarith only [hb4r]
  have hs_le1 : ((d : ℝ) - 1 - u0) / ((b - 2 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one (by rw [hb2_eq]; exact hb2_pos)).mpr hs1
  unfold gap1CSG; dsimp only
  rw [max_eq_left (by linarith only [hs_le1] : (((d : ℝ) - 1 - u0) / ((b - 2 : ℕ) : ℝ) - 1) / 2 ≤ 0)]
  rw [hb1_eq, hb2_eq, hb3_eq]
  set S : ℝ := (d : ℝ) - 1 - u0
  set A1 : ℝ := ((b : ℝ) - 2) * (u0 - 1) + S
  set A2 : ℝ := ((b : ℝ) - 2) * (u0 + (d : ℝ) - 3) + 2 * S
  have hA1_pos : 0 < A1 := by
    dsimp only [A1]; have : 0 < ((b : ℝ) - 2) * (u0 - 1) := mul_pos hb2_pos (by linarith only [hu0])
    linarith only [this, hs0]
  have hA2_pos : 0 < A2 := by
    dsimp only [A2]
    have h1 : u0 + (d : ℝ) - 3 = 2 * (u0 - 1) + S := by dsimp only [S]; ring
    rw [h1]
    have h2 : 0 < ((b : ℝ) - 2) * (2 * (u0 - 1) + S) := mul_pos hb2_pos (by linarith only [hu0, hs0])
    linarith only [h2, hs0]
  have ha1_eq : u0 - 1 + S / ((b : ℝ) - 2) - 0 = A1 / ((b : ℝ) - 2) := by
    dsimp only [A1]; field_simp [ne_of_gt hb2_pos]; ring
  have hamid_eq : u0 - 1 + S / ((b : ℝ) - 2) - 0 + S / 2 = A2 / (2 * ((b : ℝ) - 2)) := by
    dsimp only [A2, S]; field_simp [ne_of_gt hb2_pos]; ring
  rw [hamid_eq, ha1_eq]
  have hdiff : 4 / (d : ℝ) - (2 / ((b : ℝ) - 1)) * (1 / (u0 - 1) + u0 * ((b : ℝ) - 3) /
        (2 * (A1 / ((b : ℝ) - 2)) * (A2 / (2 * ((b : ℝ) - 2))))) =
      (4 * (((b : ℝ) - 1) * (u0 - 1)) * A1 * A2 -
        2 * (d : ℝ) * (A1 * A2 + u0 * ((b : ℝ) - 3) * ((b : ℝ) - 2) ^ 2 * (u0 - 1))) /
      ((d : ℝ) * ((b : ℝ) - 1) * (u0 - 1) * A1 * A2) := by
    field_simp [ne_of_gt hd_pos, ne_of_gt hb1_pos, ne_of_gt hb2_pos, ne_of_gt hA1_pos, ne_of_gt hA2_pos,
      show u0 - 1 ≠ 0 by linarith only [hu0]]
  have hden_pos : 0 < (d : ℝ) * ((b : ℝ) - 1) * (u0 - 1) * A1 * A2 := by
    have : 0 < u0 - 1 := by linarith only [hu0]
    positivity
  have hnn : 0 ≤ 4 / (d : ℝ) - (2 / ((b : ℝ) - 1)) * (1 / (u0 - 1) + u0 * ((b : ℝ) - 3) /
        (2 * (A1 / ((b : ℝ) - 2)) * (A2 / (2 * ((b : ℝ) - 2))))) := by
    rw [hdiff]; exact div_nonneg hnum (le_of_lt hden_pos)
  linarith only [hnn]
private lemma gap1CSG_eq_of_s_ge1 {d b : ℕ} (hb4 : 4 ≤ b) {u0 : ℝ}
    (hu0 : 1 < u0) (hs1 : ((b - 2 : ℕ) : ℝ) ≤ (d : ℝ) - 1 - u0) :
    let U0 : ℝ := ((b : ℝ) - 1) * u0
    let A1 : ℝ := (2 * (b : ℝ) - 5) * U0 + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1)
    let A2 : ℝ := A1 + ((b : ℝ) - 2) * (((b : ℝ) - 1) * ((d : ℝ) - 1) - U0)
    gap1CSG d b u0 =
      2 / (U0 - ((b : ℝ) - 1)) + 4 * ((b : ℝ) - 2) ^ 2 * ((b : ℝ) - 3) * U0 / (A1 * A2) ∧
      0 < A1 ∧ 0 < A2 := by
  have hb1_eq : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ b)]; norm_num
  have hb2_eq : ((b - 2 : ℕ) : ℝ) = (b : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ b)]; norm_num
  have hb3_eq : ((b - 3 : ℕ) : ℝ) = (b : ℝ) - 3 := by rw [Nat.cast_sub (by omega : 3 ≤ b)]; norm_num
  have hb4r : (4 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb4
  have hb1_pos : 0 < (b : ℝ) - 1 := by linarith only [hb4r]
  have hb2_pos : 0 < (b : ℝ) - 2 := by linarith only [hb4r]
  have hs_ge1 : 1 ≤ ((d : ℝ) - 1 - u0) / ((b - 2 : ℕ) : ℝ) :=
    (one_le_div (by rw [hb2_eq]; exact hb2_pos)).mpr hs1
  dsimp only
  set U0 : ℝ := ((b : ℝ) - 1) * u0
  set A1 : ℝ := (2 * (b : ℝ) - 5) * U0 + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1)
  set A2 : ℝ := A1 + ((b : ℝ) - 2) * (((b : ℝ) - 1) * ((d : ℝ) - 1) - U0)
  have hS_pos : 0 < (d : ℝ) - 1 - u0 := by rw [hb2_eq] at hs1; linarith only [hs1, hb2_pos]
  have hA1_eq : A1 = 2 * ((b : ℝ) - 1) * ((b : ℝ) - 2) *
      (u0 - 1 + ((d : ℝ) - 1 - u0) / ((b : ℝ) - 2) - (((d : ℝ) - 1 - u0) / ((b : ℝ) - 2) - 1) / 2) := by
    dsimp only [A1, U0]; field_simp [ne_of_gt hb2_pos]; ring
  have hA2_eq : A2 = 2 * ((b : ℝ) - 1) * ((b : ℝ) - 2) *
      (u0 - 1 + ((d : ℝ) - 1 - u0) / ((b : ℝ) - 2) - (((d : ℝ) - 1 - u0) / ((b : ℝ) - 2) - 1) / 2 +
        ((d : ℝ) - 1 - u0) / 2) := by
    dsimp only [A2, A1, U0]; field_simp [ne_of_gt hb2_pos]; ring
  have ha1_pos : 0 < u0 - 1 + ((d : ℝ) - 1 - u0) / ((b : ℝ) - 2) -
      (((d : ℝ) - 1 - u0) / ((b : ℝ) - 2) - 1) / 2 := by
    have : 0 < ((d : ℝ) - 1 - u0) / ((b : ℝ) - 2) := div_pos hS_pos hb2_pos
    linarith only [hu0, this]
  have hA1_pos : 0 < A1 := by rw [hA1_eq]; positivity
  have hA2_pos : 0 < A2 := by rw [hA2_eq]; positivity
  refine ⟨?_, hA1_pos, hA2_pos⟩
  unfold gap1CSG; dsimp only
  rw [max_eq_right (by linarith only [hs_ge1] : 0 ≤ (((d : ℝ) - 1 - u0) / ((b - 2 : ℕ) : ℝ) - 1) / 2)]
  rw [hb1_eq, hb2_eq, hb3_eq]
  have ha1_div : u0 - 1 + ((d : ℝ) - 1 - u0) / ((b : ℝ) - 2) -
      (((d : ℝ) - 1 - u0) / ((b : ℝ) - 2) - 1) / 2 = A1 / (2 * ((b : ℝ) - 1) * ((b : ℝ) - 2)) := by
    rw [hA1_eq]; field_simp [ne_of_gt hb1_pos, ne_of_gt hb2_pos]
  have ha2_div : u0 - 1 + ((d : ℝ) - 1 - u0) / ((b : ℝ) - 2) -
      (((d : ℝ) - 1 - u0) / ((b : ℝ) - 2) - 1) / 2 + ((d : ℝ) - 1 - u0) / 2 =
      A2 / (2 * ((b : ℝ) - 1) * ((b : ℝ) - 2)) := by
    rw [hA2_eq]; field_simp [ne_of_gt hb1_pos, ne_of_gt hb2_pos]
  rw [ha2_div, ha1_div]
  have hU0m : U0 - ((b : ℝ) - 1) = ((b : ℝ) - 1) * (u0 - 1) := by dsimp only [U0]; ring
  rw [hU0m]
  have hu1_ne : u0 - 1 ≠ 0 := by linarith only [hu0]
  dsimp only [U0]
  field_simp [ne_of_gt hb1_pos, ne_of_gt hb2_pos, ne_of_gt hA1_pos, ne_of_gt hA2_pos, hu1_ne]
  ring
private lemma gap1CSG_le_4div_of_s_ge1 {d b : ℕ} (hb4 : 4 ≤ b) (hd : 0 < d) {u0 : ℝ}
    (hu0 : 1 < u0) (hs1 : ((b - 2 : ℕ) : ℝ) ≤ (d : ℝ) - 1 - u0)
    (hnum : let U0 : ℝ := ((b : ℝ) - 1) * u0
      let A1 : ℝ := (2 * (b : ℝ) - 5) * U0 + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1)
      let A2 : ℝ := A1 + ((b : ℝ) - 2) * (((b : ℝ) - 1) * ((d : ℝ) - 1) - U0)
      0 ≤ 4 * (U0 - ((b : ℝ) - 1)) * A1 * A2 -
        (d : ℝ) * (2 * A1 * A2 + 4 * ((b : ℝ) - 2) ^ 2 * ((b : ℝ) - 3) * U0 * (U0 - ((b : ℝ) - 1)))) :
    gap1CSG d b u0 ≤ 4 / (d : ℝ) := by
  obtain ⟨hG_eq, hA1_pos, hA2_pos⟩ := gap1CSG_eq_of_s_ge1 hb4 hu0 hs1
  rw [hG_eq]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hb4r : (4 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb4
  set U0 : ℝ := ((b : ℝ) - 1) * u0
  set A1 : ℝ := (2 * (b : ℝ) - 5) * U0 + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1)
  set A2 : ℝ := A1 + ((b : ℝ) - 2) * (((b : ℝ) - 1) * ((d : ℝ) - 1) - U0)
  have hUm_pos : 0 < U0 - ((b : ℝ) - 1) := by
    have : U0 - ((b : ℝ) - 1) = ((b : ℝ) - 1) * (u0 - 1) := by dsimp only [U0]; ring
    rw [this]; exact mul_pos (by linarith only [hb4r]) (by linarith only [hu0])
  have hdiff : 4 / (d : ℝ) - (2 / (U0 - ((b : ℝ) - 1)) +
        4 * ((b : ℝ) - 2) ^ 2 * ((b : ℝ) - 3) * U0 / (A1 * A2)) =
      (4 * (U0 - ((b : ℝ) - 1)) * A1 * A2 -
        (d : ℝ) * (2 * A1 * A2 + 4 * ((b : ℝ) - 2) ^ 2 * ((b : ℝ) - 3) * U0 * (U0 - ((b : ℝ) - 1)))) /
      ((d : ℝ) * (U0 - ((b : ℝ) - 1)) * A1 * A2) := by
    field_simp [ne_of_gt hd_pos, ne_of_gt hUm_pos, ne_of_gt hA1_pos, ne_of_gt hA2_pos]
  have hnn : 0 ≤ 4 / (d : ℝ) - (2 / (U0 - ((b : ℝ) - 1)) +
        4 * ((b : ℝ) - 2) ^ 2 * ((b : ℝ) - 3) * U0 / (A1 * A2)) := by
    rw [hdiff]; exact div_nonneg hnum (by positivity)
  linarith only [hnn]
private lemma r2ALe1Expr_eval (q w v : ℝ) :
    r2ALe1Expr.eval q w v =
      let dv : ℝ := v + 17
      let u4 : ℝ := 20 + (v + 1) * q
      let b4 : ℝ := (4 * dv + 4 - u4) * (1 - w) + 4 * (dv - 1) * w
      let S4 : ℝ := 4 * (dv - 1) - u4
      let A1s : ℝ := (b4 - 8) * (u4 - 4) + 4 * S4
      let A2s : ℝ := (b4 - 8) * (u4 + 4 * dv - 12) + 8 * S4
      4 * (b4 - 4) * (u4 - 4) * A1s * A2s -
        2 * dv * (16 * A1s * A2s + 4 * u4 * (b4 - 12) * (b4 - 8) * (b4 - 8) * (u4 - 4)) := by
  dsimp only [r2ALe1Expr]
  simp only [E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_v, E3.eval_w, E3.eval_q,
    Int.cast_ofNat, Int.cast_one]
private lemma r2AGt1Expr_eval (q w v : ℝ) :
    r2AGt1Expr.eval q w v =
      let dv : ℝ := v + 17
      let u20 : ℝ := 100 + 5 * (v + 1) * q
      let b20 : ℝ := (4 * dv + 16) * (1 - w) + (20 * dv + 20 - u20) * w
      let bm1 : ℝ := b20 - 20
      let bm2 : ℝ := b20 - 40
      let bm3 : ℝ := b20 - 60
      let U0s : ℝ := bm1 * u20
      let A1s : ℝ := (2 * b20 - 100) * U0s + 20 * bm1 * (20 * dv - b20 + 20)
      let A2s : ℝ := A1s + bm2 * (20 * bm1 * (dv - 1) - U0s)
      4 * (U0s - 20 * bm1) * A1s * A2s -
        dv * (800 * A1s * A2s + 80 * bm2 * bm2 * bm3 * U0s * (U0s - 20 * bm1)) := by
  dsimp only [r2AGt1Expr]
  simp only [E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_v, E3.eval_w, E3.eval_q,
    Int.cast_ofNat, Int.cast_one]
private lemma gap1_A1_range2 {d b : ℕ} (hd8 : 8 ≤ d) (hb4 : 4 ≤ b) (hb_le : b ≤ d - 1)
    {u0 : ℝ} (hu5 : 5 ≤ u0) (hu0_lt : u0 < (d : ℝ) / 4 + 1)
    (hU0_ge : (d : ℝ) - 1 ≤ ((b : ℝ) - 1) * u0) :
    gap1CSG d b u0 ≤ 4 / (d : ℝ) := by
  have hb4r : (4 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb4
  have hd8r : (8 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd8
  have hu0_gt1 : 1 < u0 := by linarith only [hu5]
  have hS_nn : 0 ≤ (d : ℝ) - 1 - u0 := by linarith only [hu0_lt, hd8r]
  have hb2_eq : ((b - 2 : ℕ) : ℝ) = (b : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ b)]; norm_num
  have hd17 : 17 ≤ d := by
    have : (16 : ℝ) < (d : ℝ) := by linarith only [hu5, hu0_lt]
    have hnat : 16 < d := by exact_mod_cast this
    omega
  have hb5 : 5 ≤ b := by
    by_contra hlt5
    have hb4e : b = 4 := by omega
    have hbr : (b : ℝ) = 4 := by exact_mod_cast hb4e
    have hd17r : (17 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd17
    nlinarith only [hU0_ge, hbr, hu0_lt, hd17r]
  by_cases h2B : 5 * (b - 1) ≤ d - 1
  · have hs1 : ((b - 2 : ℕ) : ℝ) ≤ (d : ℝ) - 1 - u0 := by
      rw [hb2_eq]
      have h2Br : 5 * ((b : ℝ) - 1) ≤ (d : ℝ) - 1 := by
        have h2 : ((5 * (b - 1) : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr h2B
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_sub (by omega : 1 ≤ d)] at h2
        norm_num at h2; linarith only [h2]
      linarith only [h2Br, hu0_lt, hb4r]
    refine gap1CSG_le_4div_of_s_ge1 hb4 (by omega) hu0_gt1 hs1 ?_
    have hU_hi : ((b : ℝ) - 1) * u0 ≤ ((b : ℝ) - 1) * ((d : ℝ) / 4 + 1) :=
      mul_le_mul_of_nonneg_left (le_of_lt hu0_lt) (by linarith only [hb4r])
    obtain ⟨q, hq0, hq1, hq_eq⟩ := exists_tau_of_Icc hU0_ge hU_hi
    let v : ℝ := ((b - 5 : ℕ) : ℝ)
    let w : ℝ := ((d - 1 - 5 * (b - 1) : ℕ) : ℝ)
    have hb_v : (b : ℝ) = v + 5 := by
      dsimp only [v]; have h : b = b - 5 + 5 := by omega
      exact_mod_cast h
    have hd_vw : (d : ℝ) = 5 * (b : ℝ) - 4 + w := by
      dsimp only [w]; have h : d + 4 = 5 * b + (d - 1 - 5 * (b - 1)) := by omega
      have hc : (d : ℝ) + 4 = 5 * (b : ℝ) + ((d - 1 - 5 * (b - 1) : ℕ) : ℝ) := by exact_mod_cast h
      linarith only [hc]
    have hcert := E3.eval_bernZ_nonneg r2B_cert hq0 hq1 (Nat.cast_nonneg (d - 1 - 5 * (b - 1))) (Nat.cast_nonneg (b - 5))
    have heval : r2BExpr.eval q w v = 64 * (4 * (((b : ℝ) - 1) * u0 - ((b : ℝ) - 1)) *
        ((2 * (b : ℝ) - 5) * (((b : ℝ) - 1) * u0) + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1)) *
        ((2 * (b : ℝ) - 5) * (((b : ℝ) - 1) * u0) + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1) +
          ((b : ℝ) - 2) * (((b : ℝ) - 1) * ((d : ℝ) - 1) - ((b : ℝ) - 1) * u0)) -
      (d : ℝ) * (2 * ((2 * (b : ℝ) - 5) * (((b : ℝ) - 1) * u0) + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1)) *
          ((2 * (b : ℝ) - 5) * (((b : ℝ) - 1) * u0) + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1) +
            ((b : ℝ) - 2) * (((b : ℝ) - 1) * ((d : ℝ) - 1) - ((b : ℝ) - 1) * u0)) +
        4 * ((b : ℝ) - 2) ^ 2 * ((b : ℝ) - 3) * (((b : ℝ) - 1) * u0) * (((b : ℝ) - 1) * u0 - ((b : ℝ) - 1)))) := by
      simp only [r2BExpr, E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_v, E3.eval_w, E3.eval_q,
        Int.cast_ofNat, Int.cast_one]
      rw [← hb_v, ← hd_vw, hq_eq]; ring
    rw [heval] at hcert; linarith only [hcert]
  · have h2Ar : ((d : ℝ) - 1) / 5 + 1 ≤ (b : ℝ) := by
      have hnat : d - 1 < 5 * (b - 1) := by omega
      have hcast : (d : ℝ) - 1 < 5 * ((b : ℝ) - 1) := by
        have hc : ((d - 1 : ℕ) : ℝ) < ((5 * (b - 1) : ℕ) : ℝ) := Nat.cast_lt.mpr hnat
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_sub (by omega : 1 ≤ d)] at hc
        norm_num at hc; linarith only [hc]
      linarith only [hcast]
    have hb_le_dm1 : (b : ℝ) ≤ (d : ℝ) - 1 := by
      have hc : (b : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hb_le
      rw [Nat.cast_sub (by omega : 1 ≤ d)] at hc; norm_num at hc; linarith only [hc]
    obtain ⟨q, hq0, hq1, hq_eq⟩ := exists_tau_of_Icc hu5 (le_of_lt hu0_lt)
    let v : ℝ := ((d - 17 : ℕ) : ℝ)
    have hd_v : (d : ℝ) = v + 17 := by
      dsimp only [v]; have h : d = d - 17 + 17 := by omega
      exact_mod_cast h
    have hu4_eq : 20 + (v + 1) * q = 4 * u0 := by rw [hq_eq, hd_v]; ring
    by_cases hs_le : (d : ℝ) - 1 - u0 ≤ ((b - 2 : ℕ) : ℝ)
    · refine gap1CSG_le_4div_of_s_le1 hb4 (by omega) hu0_gt1 hS_nn hs_le ?_
      have hb_lo : (d : ℝ) + 1 - u0 ≤ (b : ℝ) := by rw [hb2_eq] at hs_le; linarith only [hs_le]
      obtain ⟨w, hw0, hw1, hw_eq⟩ := exists_tau_of_Icc hb_lo hb_le_dm1
      have hcert := E3.eval_bernZY_nonneg r2ALe1_cert hq0 hq1 hw0 hw1 (Nat.cast_nonneg (d - 17))
      rw [r2ALe1Expr_eval] at hcert
      dsimp only at hcert
      have hb4_eq : (4 * (v + 17) + 4 - (20 + (v + 1) * q)) * (1 - w) + 4 * (v + 17 - 1) * w = 4 * (b : ℝ) := by
        rw [hu4_eq, ← hd_v, hw_eq]; ring
      rw [hu4_eq, ← hd_v] at hcert
      have hb4_eq' : (4 * (d : ℝ) + 4 - 4 * u0) * (1 - w) + 4 * ((d : ℝ) - 1) * w = 4 * (b : ℝ) := by
        rw [hw_eq]; ring
      rw [hb4_eq'] at hcert
      have hid : 4 * (4 * (b : ℝ) - 4) * (4 * u0 - 4) * ((4 * (b : ℝ) - 8) * (4 * u0 - 4) + 4 * (4 * ((d : ℝ) - 1) - 4 * u0)) *
          ((4 * (b : ℝ) - 8) * (4 * u0 + 4 * (d : ℝ) - 12) + 8 * (4 * ((d : ℝ) - 1) - 4 * u0)) -
        2 * (d : ℝ) * (16 * ((4 * (b : ℝ) - 8) * (4 * u0 - 4) + 4 * (4 * ((d : ℝ) - 1) - 4 * u0)) *
            ((4 * (b : ℝ) - 8) * (4 * u0 + 4 * (d : ℝ) - 12) + 8 * (4 * ((d : ℝ) - 1) - 4 * u0)) +
          4 * (4 * u0) * (4 * (b : ℝ) - 12) * (4 * (b : ℝ) - 8) * (4 * (b : ℝ) - 8) * (4 * u0 - 4)) =
        4096 * (4 * (((b : ℝ) - 1) * (u0 - 1)) *
          (((b : ℝ) - 2) * (u0 - 1) + ((d : ℝ) - 1 - u0)) *
          (((b : ℝ) - 2) * (u0 + (d : ℝ) - 3) + 2 * ((d : ℝ) - 1 - u0)) -
        2 * (d : ℝ) * ((((b : ℝ) - 2) * (u0 - 1) + ((d : ℝ) - 1 - u0)) *
            (((b : ℝ) - 2) * (u0 + (d : ℝ) - 3) + 2 * ((d : ℝ) - 1 - u0)) +
          u0 * ((b : ℝ) - 3) * ((b : ℝ) - 2) ^ 2 * (u0 - 1))) := by ring
      linarith only [hcert, hid]
    · have hs1 : ((b - 2 : ℕ) : ℝ) ≤ (d : ℝ) - 1 - u0 := le_of_lt (not_le.mp hs_le)
      refine gap1CSG_le_4div_of_s_ge1 hb4 (by omega) hu0_gt1 hs1 ?_
      have hb_hi : (b : ℝ) ≤ (d : ℝ) + 1 - u0 := by rw [hb2_eq] at hs1; linarith only [hs1]
      obtain ⟨w, hw0, hw1, hw_eq⟩ := exists_tau_of_Icc h2Ar hb_hi
      have hcert := E3.eval_bernZY_nonneg r2AGt1_cert hq0 hq1 hw0 hw1 (Nat.cast_nonneg (d - 17))
      rw [r2AGt1Expr_eval] at hcert
      dsimp only at hcert
      have hu20_eq : 100 + 5 * (v + 1) * q = 20 * u0 := by linarith only [hu4_eq]
      rw [hu20_eq, ← hd_v] at hcert
      have hb20_eq : (4 * (d : ℝ) + 16) * (1 - w) + (20 * (d : ℝ) + 20 - 20 * u0) * w = 20 * (b : ℝ) := by
        rw [hw_eq]; ring
      rw [hb20_eq] at hcert
      set U0 : ℝ := ((b : ℝ) - 1) * u0
      set A1 : ℝ := (2 * (b : ℝ) - 5) * U0 + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1)
      set A2 : ℝ := A1 + ((b : ℝ) - 2) * (((b : ℝ) - 1) * ((d : ℝ) - 1) - U0)
      have hU0s : (20 * (b : ℝ) - 20) * (20 * u0) = 400 * U0 := by dsimp only [U0]; ring
      have hA1s : (2 * (20 * (b : ℝ)) - 100) * (400 * U0) + 20 * (20 * (b : ℝ) - 20) * (20 * (d : ℝ) - 20 * (b : ℝ) + 20) =
          8000 * A1 := by dsimp only [A1]; ring
      have hA2s : 8000 * A1 + (20 * (b : ℝ) - 40) * (20 * (20 * (b : ℝ) - 20) * ((d : ℝ) - 1) - 400 * U0) =
          8000 * A2 := by dsimp only [A2]; ring
      rw [hU0s, hA1s, hA2s] at hcert
      have hid : 4 * (400 * U0 - 20 * (20 * (b : ℝ) - 20)) * (8000 * A1) * (8000 * A2) -
          (d : ℝ) * (800 * (8000 * A1) * (8000 * A2) +
            80 * (20 * (b : ℝ) - 40) * (20 * (b : ℝ) - 40) * (20 * (b : ℝ) - 60) * (400 * U0) *
              (400 * U0 - 20 * (20 * (b : ℝ) - 20))) =
        25600000000 * (4 * (U0 - ((b : ℝ) - 1)) * A1 * A2 -
          (d : ℝ) * (2 * A1 * A2 + 4 * ((b : ℝ) - 2) ^ 2 * ((b : ℝ) - 3) * U0 * (U0 - ((b : ℝ) - 1)))) := by ring
      linarith only [hcert, hid]
private lemma gap1_A1_r3a {d m : ℕ} (hd8 : 8 ≤ d) (hm1 : 1 ≤ m) (hb4 : 4 ≤ d - m)
    {u0 : ℝ} (hu0_gt1 : 1 < u0) (hu0_lt5 : u0 < 5) (hu0_lt : u0 < (d : ℝ) / 4 + 1)
    (hs_le : (d : ℝ) - 1 - u0 ≤ ((d - m - 2 : ℕ) : ℝ)) :
    gap1CSG d (d - m) u0 ≤ 4 / (d : ℝ) := by
  let b : ℕ := d - m
  have hd8r : (8 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd8
  have hS_nn : 0 ≤ (d : ℝ) - 1 - u0 := by linarith only [hu0_lt, hd8r]
  have hb2_eq : ((b - 2 : ℕ) : ℝ) = (b : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ b)]; norm_num
  have hdm_eq : (d : ℝ) = (b : ℝ) + (m : ℝ) := by
    have h : d = b + m := by dsimp only [b]; omega
    exact_mod_cast h
  refine gap1CSG_le_4div_of_s_le1 hb4 (by omega) hu0_gt1 hS_nn hs_le ?_
  have hm1_le_u0 : (m : ℝ) + 1 ≤ u0 := by rw [hb2_eq] at hs_le; linarith only [hs_le, hdm_eq]
  have hm_le3 : m ≤ 3 := by
    have : (m : ℝ) < 4 := by linarith only [hm1_le_u0, hu0_lt5]
    have hnat : m < 4 := by exact_mod_cast this
    omega
  have h4m_lt_d : 4 * m < d := by
    have : (4 * (m : ℝ)) < (d : ℝ) := by linarith only [hm1_le_u0, hu0_lt]
    exact_mod_cast this
  by_cases hd16 : 16 ≤ d
  · obtain ⟨q, hq0, hq1, hq_eq⟩ := exists_tau_of_Icc hm1_le_u0 (le_of_lt hu0_lt5)
    let v : ℝ := ((d - 16 : ℕ) : ℝ)
    have hd_v : (d : ℝ) = v + 16 := by
      dsimp only [v]; have h : d = d - 16 + 16 := by omega
      exact_mod_cast h
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · have hcert := E3.eval_bernZ_nonneg r3aGe16_1_cert hq0 hq1 le_rfl (Nat.cast_nonneg (d - 16))
      have hb_eq : (b : ℝ) = (d : ℝ) - 1 := by norm_num at hdm_eq; linarith only [hdm_eq]
      have heval : (r3aGe16Expr 1).eval q 0 v = 4 * (((b : ℝ) - 1) * (u0 - 1)) *
          (((b : ℝ) - 2) * (u0 - 1) + ((d : ℝ) - 1 - u0)) *
          (((b : ℝ) - 2) * (u0 + (d : ℝ) - 3) + 2 * ((d : ℝ) - 1 - u0)) -
        2 * (d : ℝ) * ((((b : ℝ) - 2) * (u0 - 1) + ((d : ℝ) - 1 - u0)) *
            (((b : ℝ) - 2) * (u0 + (d : ℝ) - 3) + 2 * ((d : ℝ) - 1 - u0)) +
          u0 * ((b : ℝ) - 3) * ((b : ℝ) - 2) ^ 2 * (u0 - 1)) := by
        simp only [r3aGe16Expr, a1NumLe1E3, E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_v, E3.eval_q,
          Int.cast_ofNat, Int.cast_one]
        rw [hq_eq, hb_eq, ← hd_v]; norm_num; ring
      linarith only [hcert, heval]
    · have hcert := E3.eval_bernZ_nonneg r3aGe16_2_cert hq0 hq1 le_rfl (Nat.cast_nonneg (d - 16))
      have hb_eq : (b : ℝ) = (d : ℝ) - 2 := by norm_num at hdm_eq; linarith only [hdm_eq]
      have heval : (r3aGe16Expr 2).eval q 0 v = 4 * (((b : ℝ) - 1) * (u0 - 1)) *
          (((b : ℝ) - 2) * (u0 - 1) + ((d : ℝ) - 1 - u0)) *
          (((b : ℝ) - 2) * (u0 + (d : ℝ) - 3) + 2 * ((d : ℝ) - 1 - u0)) -
        2 * (d : ℝ) * ((((b : ℝ) - 2) * (u0 - 1) + ((d : ℝ) - 1 - u0)) *
            (((b : ℝ) - 2) * (u0 + (d : ℝ) - 3) + 2 * ((d : ℝ) - 1 - u0)) +
          u0 * ((b : ℝ) - 3) * ((b : ℝ) - 2) ^ 2 * (u0 - 1)) := by
        simp only [r3aGe16Expr, a1NumLe1E3, E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_v, E3.eval_q,
          Int.cast_ofNat, Int.cast_one]
        rw [hq_eq, hb_eq, ← hd_v]; norm_num; ring
      linarith only [hcert, heval]
    · have hcert := E3.eval_bernZ_nonneg r3aGe16_3_cert hq0 hq1 le_rfl (Nat.cast_nonneg (d - 16))
      have hb_eq : (b : ℝ) = (d : ℝ) - 3 := by norm_num at hdm_eq; linarith only [hdm_eq]
      have heval : (r3aGe16Expr 3).eval q 0 v = 4 * (((b : ℝ) - 1) * (u0 - 1)) *
          (((b : ℝ) - 2) * (u0 - 1) + ((d : ℝ) - 1 - u0)) *
          (((b : ℝ) - 2) * (u0 + (d : ℝ) - 3) + 2 * ((d : ℝ) - 1 - u0)) -
        2 * (d : ℝ) * ((((b : ℝ) - 2) * (u0 - 1) + ((d : ℝ) - 1 - u0)) *
            (((b : ℝ) - 2) * (u0 + (d : ℝ) - 3) + 2 * ((d : ℝ) - 1 - u0)) +
          u0 * ((b : ℝ) - 3) * ((b : ℝ) - 2) ^ 2 * (u0 - 1)) := by
        simp only [r3aGe16Expr, a1NumLe1E3, E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_v, E3.eval_q,
          Int.cast_ofNat, Int.cast_one]
        rw [hq_eq, hb_eq, ← hd_v]; norm_num; ring
      linarith only [hcert, heval]
  · have hd15 : (d : ℝ) ≤ 15 := Nat.cast_le.mpr (by omega : d ≤ 15)
    obtain ⟨q, hq0, hq1, hq_eq⟩ := exists_tau_of_Icc hm1_le_u0 (le_of_lt hu0_lt)
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · obtain ⟨w, hw0, hw1, hw_eq⟩ := exists_tau_of_Icc hd8r hd15
      have hcert := E3.eval_bernZY_nonneg r3aLe15_1_cert hq0 hq1 hw0 hw1 le_rfl
      have hb_eq : (b : ℝ) = (d : ℝ) - 1 := by norm_num at hdm_eq; linarith only [hdm_eq]
      have heval : (r3aLe15Expr 1 8).eval q w 0 = 64 * (4 * (((b : ℝ) - 1) * (u0 - 1)) *
          (((b : ℝ) - 2) * (u0 - 1) + ((d : ℝ) - 1 - u0)) *
          (((b : ℝ) - 2) * (u0 + (d : ℝ) - 3) + 2 * ((d : ℝ) - 1 - u0)) -
        2 * (d : ℝ) * ((((b : ℝ) - 2) * (u0 - 1) + ((d : ℝ) - 1 - u0)) *
            (((b : ℝ) - 2) * (u0 + (d : ℝ) - 3) + 2 * ((d : ℝ) - 1 - u0)) +
          u0 * ((b : ℝ) - 3) * ((b : ℝ) - 2) ^ 2 * (u0 - 1))) := by
        simp only [r3aLe15Expr, E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_w, E3.eval_q,
          Int.cast_ofNat, Int.cast_one]
        rw [hq_eq, hb_eq, hw_eq]; norm_num; ring
      linarith only [hcert, heval]
    · have hd9r : (9 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega : 9 ≤ d)
      obtain ⟨w, hw0, hw1, hw_eq⟩ := exists_tau_of_Icc hd9r hd15
      have hcert := E3.eval_bernZY_nonneg r3aLe15_2_cert hq0 hq1 hw0 hw1 le_rfl
      have hb_eq : (b : ℝ) = (d : ℝ) - 2 := by norm_num at hdm_eq; linarith only [hdm_eq]
      have heval : (r3aLe15Expr 2 9).eval q w 0 = 64 * (4 * (((b : ℝ) - 1) * (u0 - 1)) *
          (((b : ℝ) - 2) * (u0 - 1) + ((d : ℝ) - 1 - u0)) *
          (((b : ℝ) - 2) * (u0 + (d : ℝ) - 3) + 2 * ((d : ℝ) - 1 - u0)) -
        2 * (d : ℝ) * ((((b : ℝ) - 2) * (u0 - 1) + ((d : ℝ) - 1 - u0)) *
            (((b : ℝ) - 2) * (u0 + (d : ℝ) - 3) + 2 * ((d : ℝ) - 1 - u0)) +
          u0 * ((b : ℝ) - 3) * ((b : ℝ) - 2) ^ 2 * (u0 - 1))) := by
        simp only [r3aLe15Expr, E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_w, E3.eval_q,
          Int.cast_ofNat, Int.cast_one]
        rw [hq_eq, hb_eq, hw_eq]; norm_num; ring
      linarith only [hcert, heval]
    · have hd13r : (13 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega : 13 ≤ d)
      obtain ⟨w, hw0, hw1, hw_eq⟩ := exists_tau_of_Icc hd13r hd15
      have hcert := E3.eval_bernZY_nonneg r3aLe15_3_cert hq0 hq1 hw0 hw1 le_rfl
      have hb_eq : (b : ℝ) = (d : ℝ) - 3 := by norm_num at hdm_eq; linarith only [hdm_eq]
      have heval : (r3aLe15Expr 3 13).eval q w 0 = 64 * (4 * (((b : ℝ) - 1) * (u0 - 1)) *
          (((b : ℝ) - 2) * (u0 - 1) + ((d : ℝ) - 1 - u0)) *
          (((b : ℝ) - 2) * (u0 + (d : ℝ) - 3) + 2 * ((d : ℝ) - 1 - u0)) -
        2 * (d : ℝ) * ((((b : ℝ) - 2) * (u0 - 1) + ((d : ℝ) - 1 - u0)) *
            (((b : ℝ) - 2) * (u0 + (d : ℝ) - 3) + 2 * ((d : ℝ) - 1 - u0)) +
          u0 * ((b : ℝ) - 3) * ((b : ℝ) - 2) ^ 2 * (u0 - 1))) := by
        simp only [r3aLe15Expr, E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_w, E3.eval_q,
          Int.cast_ofNat, Int.cast_one]
        rw [hq_eq, hb_eq, hw_eq]; norm_num; ring
      linarith only [hcert, heval]
private lemma gap1_A1_r3b {d m : ℕ} (hd8 : 8 ≤ d) (hm1 : 1 ≤ m) (hb4 : 4 ≤ d - m)
    {u0 : ℝ} (hu0_gt1 : 1 < u0) (hu0_lt5 : u0 < 5) (hu0_lt : u0 < (d : ℝ) / 4 + 1)
    (hs1 : ((d - m - 2 : ℕ) : ℝ) ≤ (d : ℝ) - 1 - u0) (hu0_lt_m1 : u0 < (m : ℝ) + 1)
    (hU0_lo : (m : ℝ) + 2 * ((d - m : ℕ) : ℝ) - 3 ≤ (((d - m : ℕ) : ℝ) - 1) * u0) :
    gap1CSG d (d - m) u0 ≤ 4 / (d : ℝ) := by
  let b : ℕ := d - m
  have hb4r : (4 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb4
  have hdm_eq : (d : ℝ) = (b : ℝ) + (m : ℝ) := by
    have h : d = b + m := by dsimp only [b]; omega
    exact_mod_cast h
  refine gap1CSG_le_4div_of_s_ge1 hb4 (by omega) hu0_gt1 hs1 ?_
  have hU0_hi_m1 : ((b : ℝ) - 1) * u0 < ((b : ℝ) - 1) * ((m : ℝ) + 1) :=
    mul_lt_mul_of_pos_left hu0_lt_m1 (by linarith only [hb4r])
  have hU0_hi_5 : ((b : ℝ) - 1) * u0 < ((b : ℝ) - 1) * 5 :=
    mul_lt_mul_of_pos_left hu0_lt5 (by linarith only [hb4r])
  have hm2 : 2 ≤ m := by
    by_contra hm1e
    have hmeq : m = 1 := by omega
    have hmr : (m : ℝ) = 1 := by exact_mod_cast hmeq
    rw [hmr] at hU0_lo hU0_hi_m1; linarith only [hU0_lo, hU0_hi_m1]
  by_cases hd16 : 16 ≤ d
  · by_cases hm2e : m = 2
    · have hb6 : 6 ≤ b := by dsimp only [b]; omega
      have hmr : (m : ℝ) = 2 := by exact_mod_cast hm2e
      rw [hmr] at hU0_lo hU0_hi_m1
      obtain ⟨q, hq0, hq1, hq_eq⟩ := exists_tau_of_Icc
        (show 2 * (b : ℝ) - 1 ≤ ((b : ℝ) - 1) * u0 by linarith only [hU0_lo])
        (show ((b : ℝ) - 1) * u0 ≤ 3 * ((b : ℝ) - 1) by linarith only [hU0_hi_m1])
      let v : ℝ := ((b - 6 : ℕ) : ℝ)
      have hb_v : (b : ℝ) = v + 6 := by
        dsimp only [v]; have h : b = b - 6 + 6 := by omega
        exact_mod_cast h
      have hcert := E3.eval_bernZ_nonneg r3bM2_cert hq0 hq1 le_rfl (Nat.cast_nonneg (b - 6))
      have heval : r3bM2Expr.eval q 0 v = 4 * (((b : ℝ) - 1) * u0 - ((b : ℝ) - 1)) *
          ((2 * (b : ℝ) - 5) * (((b : ℝ) - 1) * u0) + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1)) *
          ((2 * (b : ℝ) - 5) * (((b : ℝ) - 1) * u0) + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1) +
            ((b : ℝ) - 2) * (((b : ℝ) - 1) * ((d : ℝ) - 1) - ((b : ℝ) - 1) * u0)) -
        (d : ℝ) * (2 * ((2 * (b : ℝ) - 5) * (((b : ℝ) - 1) * u0) + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1)) *
            ((2 * (b : ℝ) - 5) * (((b : ℝ) - 1) * u0) + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1) +
              ((b : ℝ) - 2) * (((b : ℝ) - 1) * ((d : ℝ) - 1) - ((b : ℝ) - 1) * u0)) +
          4 * ((b : ℝ) - 2) ^ 2 * ((b : ℝ) - 3) * (((b : ℝ) - 1) * u0) * (((b : ℝ) - 1) * u0 - ((b : ℝ) - 1))) := by
        simp only [r3bM2Expr, a1NumGt1E3, E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_v, E3.eval_q,
          Int.cast_ofNat, Int.cast_one]
        rw [hq_eq, hdm_eq, hmr, ← hb_v]; ring
      linarith only [hcert, heval]
    · by_cases hm3e : m = 3
      · have hb9 : 9 ≤ b := by dsimp only [b]; omega
        have hmr : (m : ℝ) = 3 := by exact_mod_cast hm3e
        rw [hmr] at hU0_lo hU0_hi_m1
        obtain ⟨q, hq0, hq1, hq_eq⟩ := exists_tau_of_Icc
          (show 2 * (b : ℝ) ≤ ((b : ℝ) - 1) * u0 by linarith only [hU0_lo])
          (show ((b : ℝ) - 1) * u0 ≤ 4 * ((b : ℝ) - 1) by linarith only [hU0_hi_m1])
        let v : ℝ := ((b - 9 : ℕ) : ℝ)
        have hb_v : (b : ℝ) = v + 9 := by
          dsimp only [v]; have h : b = b - 9 + 9 := by omega
          exact_mod_cast h
        have hcert := E3.eval_bernZ_nonneg r3bM3_cert hq0 hq1 le_rfl (Nat.cast_nonneg (b - 9))
        have heval : r3bM3Expr.eval q 0 v = 4 * (((b : ℝ) - 1) * u0 - ((b : ℝ) - 1)) *
            ((2 * (b : ℝ) - 5) * (((b : ℝ) - 1) * u0) + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1)) *
            ((2 * (b : ℝ) - 5) * (((b : ℝ) - 1) * u0) + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1) +
              ((b : ℝ) - 2) * (((b : ℝ) - 1) * ((d : ℝ) - 1) - ((b : ℝ) - 1) * u0)) -
          (d : ℝ) * (2 * ((2 * (b : ℝ) - 5) * (((b : ℝ) - 1) * u0) + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1)) *
              ((2 * (b : ℝ) - 5) * (((b : ℝ) - 1) * u0) + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1) +
                ((b : ℝ) - 2) * (((b : ℝ) - 1) * ((d : ℝ) - 1) - ((b : ℝ) - 1) * u0)) +
            4 * ((b : ℝ) - 2) ^ 2 * ((b : ℝ) - 3) * (((b : ℝ) - 1) * u0) * (((b : ℝ) - 1) * u0 - ((b : ℝ) - 1))) := by
          simp only [r3bM3Expr, a1NumGt1E3, E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_v, E3.eval_q,
            Int.cast_ofNat, Int.cast_one]
          rw [hq_eq, hdm_eq, hmr, ← hb_v]; ring
        linarith only [hcert, heval]
      · have hm4 : 4 ≤ m := by omega
        have hm_le_3b : (m : ℝ) ≤ 3 * (b : ℝ) - 2 := by linarith only [hU0_lo, hU0_hi_5]
        obtain ⟨q, hq0, hq1, hq_eq⟩ := exists_tau_of_Icc hU0_lo (le_of_lt hU0_hi_5)
        by_cases hb12 : 12 ≤ b
        · obtain ⟨w, hw0, hw1, hw_eq⟩ := exists_tau_of_Icc (Nat.cast_le.mpr hm4 : (4 : ℝ) ≤ (m : ℝ)) hm_le_3b
          let v : ℝ := ((b - 12 : ℕ) : ℝ)
          have hb_v : (b : ℝ) = v + 12 := by
            dsimp only [v]; have h : b = b - 12 + 12 := by omega
            exact_mod_cast h
          have hcert := E3.eval_bernZY_nonneg r3bM4Ge12_cert hq0 hq1 hw0 hw1 (Nat.cast_nonneg (b - 12))
          have heval : r3bM4Ge12Expr.eval q w v = 4 * (((b : ℝ) - 1) * u0 - ((b : ℝ) - 1)) *
              ((2 * (b : ℝ) - 5) * (((b : ℝ) - 1) * u0) + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1)) *
              ((2 * (b : ℝ) - 5) * (((b : ℝ) - 1) * u0) + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1) +
                ((b : ℝ) - 2) * (((b : ℝ) - 1) * ((d : ℝ) - 1) - ((b : ℝ) - 1) * u0)) -
            (d : ℝ) * (2 * ((2 * (b : ℝ) - 5) * (((b : ℝ) - 1) * u0) + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1)) *
                ((2 * (b : ℝ) - 5) * (((b : ℝ) - 1) * u0) + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1) +
                  ((b : ℝ) - 2) * (((b : ℝ) - 1) * ((d : ℝ) - 1) - ((b : ℝ) - 1) * u0)) +
              4 * ((b : ℝ) - 2) ^ 2 * ((b : ℝ) - 3) * (((b : ℝ) - 1) * u0) * (((b : ℝ) - 1) * u0 - ((b : ℝ) - 1))) := by
            simp only [r3bM4Ge12Expr, a1NumGt1E3, E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_v, E3.eval_w, E3.eval_q,
              Int.cast_ofNat, Int.cast_one]
            rw [hq_eq, hdm_eq, hw_eq, ← hb_v]; ring
          linarith only [hcert, heval]
        · have hb5 : 5 ≤ b := by
            have h1 : (16 : ℝ) - (b : ℝ) ≤ (m : ℝ) := by
              have : (16 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd16; linarith only [this, hdm_eq]
            have h2 : (4 : ℝ) < (b : ℝ) := by linarith only [h1, hm_le_3b]
            have hnat : 4 < b := by exact_mod_cast h2
            omega
          have hb11 : b ≤ 11 := by omega
          obtain ⟨w, hw0, hw1, hw_eq⟩ := exists_tau_of_Icc
            (Nat.cast_le.mpr hb5 : (5 : ℝ) ≤ (b : ℝ)) (Nat.cast_le.mpr hb11 : (b : ℝ) ≤ 11)
          have hm_lo : 16 - (b : ℝ) ≤ (m : ℝ) := by
            have : (16 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd16; linarith only [this, hdm_eq]
          obtain ⟨zm, hzm0, hzm1, hzm_eq⟩ := exists_tau_of_Icc hm_lo hm_le_3b
          have hcert := E4.eval_bernTZY_nonneg r3bM4Mid_cert hq0 hq1 hzm0 hzm1 hw0 hw1 le_rfl
          have heval : r3bM4MidExpr.eval q zm w 0 = 4 * (((b : ℝ) - 1) * u0 - ((b : ℝ) - 1)) *
              ((2 * (b : ℝ) - 5) * (((b : ℝ) - 1) * u0) + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1)) *
              ((2 * (b : ℝ) - 5) * (((b : ℝ) - 1) * u0) + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1) +
                ((b : ℝ) - 2) * (((b : ℝ) - 1) * ((d : ℝ) - 1) - ((b : ℝ) - 1) * u0)) -
            (d : ℝ) * (2 * ((2 * (b : ℝ) - 5) * (((b : ℝ) - 1) * u0) + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1)) *
                ((2 * (b : ℝ) - 5) * (((b : ℝ) - 1) * u0) + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1) +
                  ((b : ℝ) - 2) * (((b : ℝ) - 1) * ((d : ℝ) - 1) - ((b : ℝ) - 1) * u0)) +
              4 * ((b : ℝ) - 2) ^ 2 * ((b : ℝ) - 3) * (((b : ℝ) - 1) * u0) * (((b : ℝ) - 1) * u0 - ((b : ℝ) - 1))) := by
            simp only [r3bM4MidExpr, a1NumGt1E4, E4.eval_lift, E4.eval_lin, E4.eval_add, E4.eval_sub, E4.eval_mul,
              E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_w, E3.eval_q, Int.cast_ofNat, Int.cast_one]
            rw [hq_eq, hdm_eq, hzm_eq, hw_eq]; ring
          linarith only [hcert, heval]
  ·
    have hd15 : d ≤ 15 := by omega
    let hi4 : ℕ := min (4 * (m + 1)) (min 20 (d + 4))
    let lo4 : ℕ := 4 * (m + 2 * b - 3)
    have hhi4_cast : (hi4 : ℝ) = min (4 * ((m : ℝ) + 1)) (min 20 ((d : ℝ) + 4)) := by
      dsimp only [hi4]; simp only [Nat.cast_min, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    have hlo4_cast : (lo4 : ℝ) = 4 * ((m : ℝ) + 2 * (b : ℝ) - 3) := by
      dsimp only [lo4]
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ m + 2 * b), Nat.cast_add, Nat.cast_mul]
      norm_num
    have hhi4_le : 4 * (((b : ℝ) - 1) * u0) < (hi4 : ℝ) * ((b : ℝ) - 1) := by
      rw [hhi4_cast]
      have hlt_min : 4 * u0 < min (4 * ((m : ℝ) + 1)) (min 20 ((d : ℝ) + 4)) :=
        lt_min (by linarith only [hu0_lt_m1]) (lt_min (by linarith only [hu0_lt5]) (by linarith only [hu0_lt]))
      have hmul := mul_lt_mul_of_pos_right hlt_min (by linarith only [hb4r] : 0 < (b : ℝ) - 1)
      linarith only [hmul]
    have hlo4_le : (lo4 : ℝ) ≤ 4 * (((b : ℝ) - 1) * u0) := by rw [hlo4_cast]; linarith only [hU0_lo]
    have hlo_lt_hi : lo4 < hi4 * (b - 1) := by
      have hrhs : ((hi4 * (b - 1) : ℕ) : ℝ) = (hi4 : ℝ) * ((b : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ b)]; norm_num
      have hlt_r : (lo4 : ℝ) < ((hi4 * (b - 1) : ℕ) : ℝ) := by rw [hrhs]; linarith only [hlo4_le, hhi4_le]
      exact_mod_cast hlt_r
    have hmem : (d, m) ∈ r3bFinPairs := by
      unfold r3bFinPairs
      rw [List.mem_flatMap]
      refine ⟨d - 8, List.mem_range.mpr (by omega), ?_⟩
      rw [List.mem_filterMap]
      refine ⟨m - 2, List.mem_range.mpr (by omega), ?_⟩
      have hd_eq : d - 8 + 8 = d := by omega
      have hm_eq : m - 2 + 2 = m := by omega
      simp only [hd_eq, hm_eq]
      dsimp only [lo4, hi4, b] at hlo_lt_hi
      rw [if_pos hlo_lt_hi]
    have hok : p1Nonneg (p1Bern (r3bFinExpr d m).compile) = true :=
      List.all_eq_true.mp r3bFin_cert (d, m) hmem
    obtain ⟨τ, hτ0, hτ1, hτ_eq⟩ := exists_tau_of_Icc hlo4_le (le_of_lt hhi4_le)
    have hcert := E1.eval_bern_nonneg hok hτ0 hτ1
    have heval : (r3bFinExpr d m).eval τ = 64 * (4 * (((b : ℝ) - 1) * u0 - ((b : ℝ) - 1)) *
        ((2 * (b : ℝ) - 5) * (((b : ℝ) - 1) * u0) + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1)) *
        ((2 * (b : ℝ) - 5) * (((b : ℝ) - 1) * u0) + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1) +
          ((b : ℝ) - 2) * (((b : ℝ) - 1) * ((d : ℝ) - 1) - ((b : ℝ) - 1) * u0)) -
      (d : ℝ) * (2 * ((2 * (b : ℝ) - 5) * (((b : ℝ) - 1) * u0) + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1)) *
          ((2 * (b : ℝ) - 5) * (((b : ℝ) - 1) * u0) + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1) +
            ((b : ℝ) - 2) * (((b : ℝ) - 1) * ((d : ℝ) - 1) - ((b : ℝ) - 1) * u0)) +
        4 * ((b : ℝ) - 2) ^ 2 * ((b : ℝ) - 3) * (((b : ℝ) - 1) * u0) * (((b : ℝ) - 1) * u0 - ((b : ℝ) - 1)))) := by
      simp only [r3bFinExpr, E1.eval_add, E1.eval_sub, E1.eval_mul, E1.eval_c, E1.eval_x]
      push_cast
      have hb_def : ((d - m : ℕ) : ℝ) = (b : ℝ) := rfl
      rw [hb_def]
      have hW_eq : 4 * ((m : ℝ) + 2 * (b : ℝ) - 3) +
          ((min (4 * ((m : ℝ) + 1)) (min 20 ((d : ℝ) + 4))) * ((b : ℝ) - 1) -
            4 * ((m : ℝ) + 2 * (b : ℝ) - 3)) * τ = 4 * (((b : ℝ) - 1) * u0) := by
        rw [← hhi4_cast, ← hlo4_cast]; linarith only [hτ_eq]
      have hbm : (m : ℝ) = (d : ℝ) - (b : ℝ) := by linarith only [hdm_eq]
      rw [hW_eq, hbm]; ring
    linarith only [hcert, heval]
private lemma gap1_A1_r3c {d m : ℕ} (hd8 : 8 ≤ d) (hm1 : 1 ≤ m) (hb4 : 4 ≤ d - m) (hm_le_b : m ≤ d - m)
    {u0 x0 : ℝ} (hu0_gt1 : 1 < u0) (hx0_lt1 : x0 < 1)
    (hs1 : ((d - m - 2 : ℕ) : ℝ) ≤ (d : ℝ) - 1 - u0)
    (hU0_rel : (((d - m : ℕ) : ℝ) - 1) * u0 = ((d : ℝ) - 1) + (((d - m : ℕ) : ℝ) - 2) * x0)
    (hX_lo : (d : ℝ) + ((d - m : ℕ) : ℝ) - 1 ≤ 3 * ((d - m : ℕ) : ℝ) * x0) :
    x0 * gap1CSG d (d - m) u0 ≤ 2 * (1 + x0) / (d : ℝ) := by
  let b : ℕ := d - m
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb4r : (4 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb4
  have hdm_eq : (d : ℝ) = (b : ℝ) + (m : ℝ) := by
    have h : d = b + m := by dsimp only [b]; omega
    exact_mod_cast h
  obtain ⟨hG_eq, hA1_pos, hA2_pos⟩ := gap1CSG_eq_of_s_ge1 hb4 hu0_gt1 hs1
  rw [hG_eq]
  let X : ℝ := 3 * (b : ℝ) * x0
  have hX_hi : X ≤ 3 * (b : ℝ) := by dsimp only [X]; nlinarith only [hx0_lt1, hb_pos]
  obtain ⟨q, hq0, hq1, hq_eq⟩ := exists_tau_of_Icc (show (d : ℝ) + (b : ℝ) - 1 ≤ X from hX_lo) hX_hi
  set U0 : ℝ := ((b : ℝ) - 1) * u0
  set A1 : ℝ := (2 * (b : ℝ) - 5) * U0 + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1)
  set A2 : ℝ := A1 + ((b : ℝ) - 2) * (((b : ℝ) - 1) * ((d : ℝ) - 1) - U0)
  have hUm_pos : 0 < U0 - ((b : ℝ) - 1) := by
    have : U0 - ((b : ℝ) - 1) = ((b : ℝ) - 1) * (u0 - 1) := by dsimp only [U0]; ring
    rw [this]; exact mul_pos (by linarith only [hb4r]) (by linarith only [hu0_gt1])
  set U0s : ℝ := 3 * (b : ℝ) * U0
  set A1s : ℝ := 3 * (b : ℝ) * A1
  set A2s : ℝ := 3 * (b : ℝ) * A2
  suffices hnum_r3c : 0 ≤ 2 * (3 * (b : ℝ) + X) * (U0s - 3 * (b : ℝ) * ((b : ℝ) - 1)) * A1s * A2s -
      (d : ℝ) * X * (6 * (b : ℝ) * A1s * A2s + 12 * (b : ℝ) * ((b : ℝ) - 2) ^ 2 * ((b : ℝ) - 3) * U0s *
        (U0s - 3 * (b : ℝ) * ((b : ℝ) - 1))) by
    have hdiff : 2 * (1 + x0) / (d : ℝ) - x0 * (2 / (U0 - ((b : ℝ) - 1)) +
          4 * ((b : ℝ) - 2) ^ 2 * ((b : ℝ) - 3) * U0 / (A1 * A2)) =
        (2 * (3 * (b : ℝ) + X) * (U0s - 3 * (b : ℝ) * ((b : ℝ) - 1)) * A1s * A2s -
          (d : ℝ) * X * (6 * (b : ℝ) * A1s * A2s + 12 * (b : ℝ) * ((b : ℝ) - 2) ^ 2 * ((b : ℝ) - 3) * U0s *
            (U0s - 3 * (b : ℝ) * ((b : ℝ) - 1)))) /
        (81 * (b : ℝ) ^ 4 * (d : ℝ) * (U0 - ((b : ℝ) - 1)) * A1 * A2) := by
      dsimp only [X, U0s, A1s, A2s]
      field_simp [ne_of_gt hb_pos, ne_of_gt hd_pos, ne_of_gt hUm_pos, ne_of_gt hA1_pos, ne_of_gt hA2_pos]
      ring
    have hnn : 0 ≤ 2 * (1 + x0) / (d : ℝ) - x0 * (2 / (U0 - ((b : ℝ) - 1)) +
          4 * ((b : ℝ) - 2) ^ 2 * ((b : ℝ) - 3) * U0 / (A1 * A2)) := by
      rw [hdiff]; exact div_nonneg hnum_r3c (by positivity)
    linarith only [hnn]
  have hU0s_eq : U0s = 3 * (b : ℝ) * ((d : ℝ) - 1) + ((b : ℝ) - 2) * X := by
    have h1 : U0s = 3 * (b : ℝ) * U0 := rfl
    rw [h1, hU0_rel]; dsimp only [X, b]; ring
  have hA1s_eq : A1s = (2 * (b : ℝ) - 5) * U0s + 3 * (b : ℝ) * ((b : ℝ) - 1) * ((m : ℝ) + 1) := by
    have h1 : A1s = 3 * (b : ℝ) * ((2 * (b : ℝ) - 5) * U0 + ((b : ℝ) - 1) * ((d : ℝ) - (b : ℝ) + 1)) := rfl
    have h2 : U0s = 3 * (b : ℝ) * U0 := rfl
    rw [h1, h2, hdm_eq]; ring
  have hA2s_eq : A2s = A1s + ((b : ℝ) - 2) * (3 * (b : ℝ) * ((b : ℝ) - 1) * ((d : ℝ) - 1) - U0s) := by
    have h1 : A2s = 3 * (b : ℝ) * (A1 + ((b : ℝ) - 2) * (((b : ℝ) - 1) * ((d : ℝ) - 1) - U0)) := rfl
    have h2 : A1s = 3 * (b : ℝ) * A1 := rfl
    have h3 : U0s = 3 * (b : ℝ) * U0 := rfl
    rw [h1, h2, h3]; ring
  by_cases hm4 : 4 ≤ m
  · let w : ℝ := ((m - 4 : ℕ) : ℝ)
    let v : ℝ := ((b - m : ℕ) : ℝ)
    have hm_w : (m : ℝ) = w + 4 := by
      dsimp only [w]; have h : m = m - 4 + 4 := by omega
      exact_mod_cast h
    have hb_wv : (b : ℝ) = w + v + 4 := by
      dsimp only [w, v]; have h : b = (m - 4) + (b - m) + 4 := by omega
      exact_mod_cast h
    have hcert := E4.eval_bernT_nonneg r3cGe4_cert hq0 hq1 le_rfl (Nat.cast_nonneg (m - 4)) (Nat.cast_nonneg (b - m))
    have heval : r3cGe4Expr.eval q 0 w v =
        2 * (3 * (b : ℝ) + X) * (U0s - 3 * (b : ℝ) * ((b : ℝ) - 1)) * A1s * A2s -
        (d : ℝ) * X * (6 * (b : ℝ) * A1s * A2s + 12 * (b : ℝ) * ((b : ℝ) - 2) ^ 2 * ((b : ℝ) - 3) * U0s *
          (U0s - 3 * (b : ℝ) * ((b : ℝ) - 1))) := by
      simp only [r3cGe4Expr, E4.eval_lift, E4.eval_lin, E4.eval_add, E4.eval_sub, E4.eval_mul, E4.eval_scale,
        E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_v, E3.eval_w, Int.cast_ofNat, Int.cast_one]
      rw [hA2s_eq, hA1s_eq, hU0s_eq, hq_eq, hdm_eq, ← hm_w, ← hb_wv]; ring
    linarith only [hcert, heval]
  · have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · have hb7 : 7 ≤ b := by dsimp only [b]; omega
      let v : ℝ := ((b - 7 : ℕ) : ℝ)
      have hb_v : (b : ℝ) = v + 7 := by
        dsimp only [v]; have h : b = b - 7 + 7 := by omega
        exact_mod_cast h
      have hcert := E3.eval_bernZ_nonneg r3cSmall_1_cert hq0 hq1 le_rfl (Nat.cast_nonneg (b - 7))
      have heval : (r3cSmallExpr 1 7).eval q 0 v =
          2 * (3 * (b : ℝ) + X) * (U0s - 3 * (b : ℝ) * ((b : ℝ) - 1)) * A1s * A2s -
          (d : ℝ) * X * (6 * (b : ℝ) * A1s * A2s + 12 * (b : ℝ) * ((b : ℝ) - 2) ^ 2 * ((b : ℝ) - 3) * U0s *
            (U0s - 3 * (b : ℝ) * ((b : ℝ) - 1))) := by
        simp only [r3cSmallExpr, r3cNumE3, E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_v, E3.eval_q,
          Int.cast_ofNat, Int.cast_one]
        rw [hA2s_eq, hA1s_eq, hU0s_eq, hq_eq, hdm_eq, ← hb_v]; norm_num; ring
      linarith only [hcert, heval]
    · have hb6 : 6 ≤ b := by dsimp only [b]; omega
      let v : ℝ := ((b - 6 : ℕ) : ℝ)
      have hb_v : (b : ℝ) = v + 6 := by
        dsimp only [v]; have h : b = b - 6 + 6 := by omega
        exact_mod_cast h
      have hcert := E3.eval_bernZ_nonneg r3cSmall_2_cert hq0 hq1 le_rfl (Nat.cast_nonneg (b - 6))
      have heval : (r3cSmallExpr 2 6).eval q 0 v =
          2 * (3 * (b : ℝ) + X) * (U0s - 3 * (b : ℝ) * ((b : ℝ) - 1)) * A1s * A2s -
          (d : ℝ) * X * (6 * (b : ℝ) * A1s * A2s + 12 * (b : ℝ) * ((b : ℝ) - 2) ^ 2 * ((b : ℝ) - 3) * U0s *
            (U0s - 3 * (b : ℝ) * ((b : ℝ) - 1))) := by
        simp only [r3cSmallExpr, r3cNumE3, E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_v, E3.eval_q,
          Int.cast_ofNat, Int.cast_one]
        rw [hA2s_eq, hA1s_eq, hU0s_eq, hq_eq, hdm_eq, ← hb_v]; norm_num; ring
      linarith only [hcert, heval]
    · have hb5 : 5 ≤ b := by dsimp only [b]; omega
      let v : ℝ := ((b - 5 : ℕ) : ℝ)
      have hb_v : (b : ℝ) = v + 5 := by
        dsimp only [v]; have h : b = b - 5 + 5 := by omega
        exact_mod_cast h
      have hcert := E3.eval_bernZ_nonneg r3cSmall_3_cert hq0 hq1 le_rfl (Nat.cast_nonneg (b - 5))
      have heval : (r3cSmallExpr 3 5).eval q 0 v =
          2 * (3 * (b : ℝ) + X) * (U0s - 3 * (b : ℝ) * ((b : ℝ) - 1)) * A1s * A2s -
          (d : ℝ) * X * (6 * (b : ℝ) * A1s * A2s + 12 * (b : ℝ) * ((b : ℝ) - 2) ^ 2 * ((b : ℝ) - 3) * U0s *
            (U0s - 3 * (b : ℝ) * ((b : ℝ) - 1))) := by
        simp only [r3cSmallExpr, r3cNumE3, E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_v, E3.eval_q,
          Int.cast_ofNat, Int.cast_one]
        rw [hA2s_eq, hA1s_eq, hU0s_eq, hq_eq, hdm_eq, ← hb_v]; norm_num; ring
      linarith only [hcert, heval]
theorem gap1_A1_small_u0 :
    ∀ d m r1 r0 e, 8 ≤ d → 1 ≤ m → m + 3 ≤ d → r1 ≤ d - m → 1 ≤ r0 → 1 ≤ e →
      r1 + e ≤ (d - 1) * (d - m) → m + 2 * (d - m) - 2 < 3 * r1 + min r0 e →
      4 ≤ d - m → xVal d (m + 1) (gap1Theta0 d m r1 r0 e) < (d : ℝ) / 4 + 1 →
      gap1Gam d m r1 r0 e ≤ 2 * (1 + (r1 : ℝ) / ((d - m : ℕ) : ℝ)) / (d : ℝ) := by
  intro d m r1 r0 e hd8 hm1 hm3 hr1 hr0 he hr1e hgt hb4 hu0_lt
  let θ₀ := gap1Theta0 d m r1 r0 e
  let b : ℕ := d - m
  let u0 : ℝ := xVal d (m + 1) θ₀
  let x0 : ℝ := xVal d m θ₀
  let tr : ℝ := (r1 : ℝ) / (b : ℝ)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb4r : (4 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb4
  have hd8r : (8 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd8
  have htr_nn : 0 ≤ tr := div_nonneg (Nat.cast_nonneg _) (le_of_lt hb_pos)
  have htr_le1 : tr ≤ 1 := (div_le_one hb_pos).mpr (Nat.cast_le.mpr hr1)
  have hu0_gt : (5 / 3 : ℝ) < u0 := gap1_u0_gt_five_thirds hm1 hm3 hr1 hr0 he hgt
  have hu0_gt1 : 1 < u0 := by linarith only [hu0_gt]
  have hx0_eq : x0 = ((r1 : ℝ) + ((min r0 e : ℕ) : ℝ)) / (b : ℝ) := by
    dsimp only [x0, θ₀, gap1Theta0, b]; rw [xVal_thetaShiftRat (by omega), gap1H0_eq hr1]
  have hx0_nn : 0 ≤ x0 := by rw [hx0_eq]; positivity
  have htr_le_x0 : tr ≤ x0 := by
    rw [hx0_eq]; dsimp only [tr]; rw [add_div]
    linarith only [div_nonneg (Nat.cast_nonneg (α := ℝ) (min r0 e)) (le_of_lt hb_pos)]
  have hx0_pos : 0 < x0 := by
    rw [hx0_eq]
    have hH0 : (0 : ℝ) < ((min r0 e : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_pos (by linarith only [Nat.cast_nonneg (α := ℝ) r1, hH0]) hb_pos
  have hU0_rel : ((b : ℝ) - 1) * u0 = ((d : ℝ) - 1) + ((b : ℝ) - 2) * x0 := by
    have hf := gap1_x1_formula (r0 := r0) (e := e) hm3 hr1
    have hb1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ b)]; norm_num
    have hb2 : ((b - 2 : ℕ) : ℝ) = (b : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ b)]; norm_num
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ d)]; norm_num
    have hmul : (b : ℝ) * (((b : ℝ) - 1) * u0) = (b : ℝ) * (((d : ℝ) - 1) + ((b : ℝ) - 2) * x0) := by
      dsimp only [u0, θ₀]; rw [hx0_eq]; field_simp [ne_of_gt hb_pos]
      dsimp only [b] at hf hb1 hb2 ⊢; rw [hb1, hb2, hd1] at hf; linarith only [hf]
    exact mul_left_cancel₀ (ne_of_gt hb_pos) hmul
  have hθ_lt : θ₀ < 1 := by
    by_contra hge
    have h1 : θ₀ = 1 := le_antisymm (gap1Theta0_le_one hm3 hr1e) (not_lt.mp hge)
    have hu1 : u0 = (d : ℝ) - 1 := by dsimp only [u0]; rw [xVal_eq_sub_one_sub (by omega), h1]; ring
    linarith only [hu0_lt, hu1, hd8r]
  have hCS := gap1Gam_le_CS hm1 hm3 hb4 hr1 hr0 he hr1e hgt hθ_lt
  have hdm_eq : (d : ℝ) = (b : ℝ) + (m : ℝ) := by
    have h : d = b + m := by dsimp only [b]; omega
    exact_mod_cast h
  have hb2_eq : ((b - 2 : ℕ) : ℝ) = (b : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ b)]; norm_num
  by_cases hu5 : 5 ≤ u0
  · have hU0_ge : (d : ℝ) - 1 ≤ ((b : ℝ) - 1) * u0 := by
      have : 0 ≤ ((b : ℝ) - 2) * x0 := mul_nonneg (by linarith only [hb4r]) hx0_nn
      linarith only [hU0_rel, this]
    exact le_trans hCS (tr_mul_G_le_of_G_le_4div (by omega) htr_nn htr_le1
      (gap1_A1_range2 hd8 hb4 (by omega) hu5 hu0_lt hU0_ge))
  · have hu0_lt5 : u0 < 5 := lt_of_not_ge hu5
    by_cases hs_le : (d : ℝ) - 1 - u0 ≤ ((b - 2 : ℕ) : ℝ)
    · exact le_trans hCS (tr_mul_G_le_of_G_le_4div (by omega) htr_nn htr_le1
        (gap1_A1_r3a hd8 hm1 hb4 hu0_gt1 hu0_lt5 hu0_lt hs_le))
    · have hs1 : ((b - 2 : ℕ) : ℝ) ≤ (d : ℝ) - 1 - u0 := le_of_lt (not_le.mp hs_le)
      have hu0_lt_m1 : u0 < (m : ℝ) + 1 := by
        have hlt := not_le.mp hs_le; rw [hb2_eq] at hlt; linarith only [hlt, hdm_eq]
      by_cases hx0_ge1 : 1 ≤ x0
      · have hU0_lo : (m : ℝ) + 2 * (b : ℝ) - 3 ≤ ((b : ℝ) - 1) * u0 := by
          have : ((b : ℝ) - 2) * 1 ≤ ((b : ℝ) - 2) * x0 :=
            mul_le_mul_of_nonneg_left hx0_ge1 (by linarith only [hb4r])
          linarith only [hU0_rel, hdm_eq, this]
        exact le_trans hCS (tr_mul_G_le_of_G_le_4div (by omega) htr_nn htr_le1
          (gap1_A1_r3b hd8 hm1 hb4 hu0_gt1 hu0_lt5 hu0_lt hs1 hu0_lt_m1 hU0_lo))
      · have hx0_lt1 : x0 < 1 := lt_of_not_ge hx0_ge1
        have h3sum : d + b - 1 ≤ 3 * (r1 + min r0 e) := by omega
        have hm_le_b : m ≤ b := by
          have h1 : r1 + min r0 e < b := by
            have : ((r1 + min r0 e : ℕ) : ℝ) < (b : ℝ) := by
              rw [hx0_eq, div_lt_one hb_pos] at hx0_lt1; exact_mod_cast hx0_lt1
            exact_mod_cast this
          omega
        have hX_lo : (d : ℝ) + (b : ℝ) - 1 ≤ 3 * (b : ℝ) * x0 := by
          have h1 : 3 * (b : ℝ) * x0 = 3 * ((r1 : ℝ) + ((min r0 e : ℕ) : ℝ)) := by
            rw [hx0_eq]; field_simp [ne_of_gt hb_pos]
          rw [h1]
          have hc : ((d + b - 1 : ℕ) : ℝ) ≤ ((3 * (r1 + min r0 e) : ℕ) : ℝ) := Nat.cast_le.mpr h3sum
          rw [Nat.cast_sub (by omega : 1 ≤ d + b), Nat.cast_add, Nat.cast_mul, Nat.cast_add] at hc
          simp only [Nat.cast_one, Nat.cast_ofNat] at hc; linarith only [hc]
        exact le_trans hCS (tr_mul_G_le_of_x0_endpoint (by omega) htr_nn htr_le_x0 hx0_pos
          (gap1_A1_r3c hd8 hm1 hb4 hm_le_b hu0_gt1 hx0_lt1 hs1 hU0_rel hX_lo))
end A1Certificates

private lemma gap1Theta0_eq_inline (d m r1 r0 e : ℕ) (hd8 : 8 ≤ d) (hm3 : m + 3 ≤ d) (hr1 : r1 ≤ d - m) :
    (((r1 : ℝ) + ↑(min r0 e)) / ↑(d - m) - m) / ↑(d - m - 1) = gap1Theta0 d m r1 r0 e := by
  unfold gap1Theta0 thetaShiftRat shiftRatH
  rw [if_pos (by omega : m ≤ d - 2), if_pos hr1]
  have h1 : d - 1 - m = d - m - 1 := by omega
  rw [h1]; push_cast; rfl

theorem OMA.solution : OMA.R_mo_264127_R1_H2_R1.H1 := by
  intro d m r1 r0 e hd8 hm1 hm3 hr1 hr0 he hr1e hgt
  dsimp only
  rw [gap1Theta0_eq_inline d m r1 r0 e hd8 hm3 hr1]
  refine ⟨fun hb4 hu0 => ?_, fun k hmk hk3 hgam hmu => ?_, fun j hmj hj4 hrr => ?_⟩
  · exact gap1_A1_small_u0 d m r1 r0 e hd8 hm1 hm3 hr1 hr0 he hr1e hgt hb4 hu0
  · exact gap1_A2_largeS d m r1 r0 e k hd8 hm1 hm3 hr1 hr0 he hr1e hgt hmk hk3 hgam hmu
  · have hr_eq : ∀ k θ, ((d - k : ℕ) : ℝ) * (xVal d k θ - 1) - ((d - 2 : ℕ) : ℝ) = rRate d k θ := by
      intro k θ; unfold rRate; rw [Nat.cast_sub (by omega : 2 ≤ d)]; simp
    have hrr' : rRate d (j + 2) (gap1Theta0 d m r1 r0 e) < rRate d j (gap1ThetaW d m r1 r0 e) := by
      rw [← hr_eq (j + 2) (gap1Theta0 d m r1 r0 e), ← hr_eq j (gap1ThetaW d m r1 r0 e)]
      exact hrr
    have hres := gap1_A3_case2 d m r1 r0 e j hd8 hm1 hm3 hr1 hr0 he hr1e hgt hmj hj4 hrr'
    rw [← hr_eq j (gap1ThetaW d m r1 r0 e), ← hr_eq (j + 2) (gap1Theta0 d m r1 r0 e)] at hres
    exact hres
