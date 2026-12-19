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
section A4Setup
noncomputable def gap1Cof (b bk : ℕ) (g : ℝ) : ℝ :=
  g + (9 / 10 - g) * gap1F (((bk - 1 : ℕ) : ℝ) / ((b - 1 : ℕ) : ℝ))
noncomputable def gap1DeltaAct (d b : ℕ) (t0 : ℝ) : ℝ :=
  min t0 (((d : ℝ) - 2) / ((b : ℝ) * ((b : ℝ) - 1)))
noncomputable def gap1XkW (d b bk : ℕ) (t0 : ℝ) : ℝ :=
  ((d : ℝ) - 1) - ((bk - 1 : ℕ) : ℝ) * (t0 - gap1DeltaAct d b t0)
noncomputable def gap1Xk1W (d b bk : ℕ) (t0 : ℝ) : ℝ :=
  ((d : ℝ) - 1) - ((bk - 2 : ℕ) : ℝ) * (t0 - gap1DeltaAct d b t0)
noncomputable def gap1Xk20 (d bk : ℕ) (t0 : ℝ) : ℝ :=
  ((d : ℝ) - 1) - ((bk - 3 : ℕ) : ℝ) * t0
noncomputable def gap1PVal (d b bk : ℕ) (t0 : ℝ) : ℝ :=
  1 - ((bk - 1 : ℕ) : ℝ) * (t0 - ((bk - 1 : ℕ) : ℝ) * gap1DeltaAct d b t0) / gap1XkW d b bk t0
noncomputable def gap1ZubOf (d b bk : ℕ) (t0 : ℝ) : ℝ :=
  if t0 < ((bk - 1 : ℕ) : ℝ) * gap1DeltaAct d b t0 then
    (gap1XkW d b bk t0 / (gap1XkW d b bk t0 - 1)) *
      (gap1Xk1W d b bk t0 / (gap1Xk1W d b bk t0 - 1))
  else 1
noncomputable def gap1Br1 (d b bk : ℕ) (t0 g : ℝ) : ℝ :=
  let p := gap1PVal d b bk t0
  let α := 1 - 3 * ((bk - 3 : ℕ) : ℝ) / (b : ℝ) ^ 2
  (1 - p) * gap1ZubOf d b bk t0 + p * α - gap1Cof b bk g
noncomputable def gap1Br2Norm (d b bk : ℕ) (t0 g : ℝ) : ℝ :=
  (gap1Cof b (bk - 1) g - gap1Cof b bk g) +
    ((t0 - ((bk - 1 : ℕ) : ℝ) * gap1DeltaAct d b t0) / gap1XkW d b bk t0) * gap1ZubOf d b bk t0 -
    (t0 / gap1Xk20 d bk t0) * gap1Cof b (bk - 1) g
lemma gap1Br1_antitone_g {d b bk : ℕ} (hb3 : 3 ≤ b) (hbk : 3 ≤ bk) (hbk_le : bk ≤ b)
    {t0 g1 g2 : ℝ} (hg : g1 ≤ g2) :
    gap1Br1 d b bk t0 g2 ≤ gap1Br1 d b bk t0 g1 := by
  unfold gap1Br1 gap1Cof
  have hs0 : 0 ≤ ((bk - 1 : ℕ) : ℝ) / ((b - 1 : ℕ) : ℝ) := by positivity
  have hs1 : ((bk - 1 : ℕ) : ℝ) / ((b - 1 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr (by omega))
  have hf := gap1F_nonneg_le_one hs0 hs1
  have h1 : (g2 - g1) * (1 - gap1F (((bk - 1 : ℕ) : ℝ) / ((b - 1 : ℕ) : ℝ))) ≥ 0 :=
    mul_nonneg (sub_nonneg.mpr hg) (by linarith only [hf.2])
  linarith only [h1]
lemma gap1Br2Norm_antitone_g {d b bk : ℕ} (hb3 : 3 ≤ b) (hbk : 3 ≤ bk) (hbk_le : bk ≤ b)
    {t0 g1 g2 : ℝ} (ht0 : 0 ≤ t0) (hx2 : 0 < gap1Xk20 d bk t0) (hg : g1 ≤ g2) :
    gap1Br2Norm d b bk t0 g2 ≤ gap1Br2Norm d b bk t0 g1 := by
  unfold gap1Br2Norm gap1Cof
  set s0 : ℝ := ((bk - 1 : ℕ) : ℝ) / ((b - 1 : ℕ) : ℝ)
  set s1 : ℝ := ((bk - 1 - 1 : ℕ) : ℝ) / ((b - 1 : ℕ) : ℝ)
  have hs1_mem : s1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr (by omega))⟩
  have hs0_mem : s0 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr (by omega))⟩
  have hs_le : s1 ≤ s0 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)
  have hf_le : gap1F s0 ≤ gap1F s1 := gap1F_antitoneOn hs1_mem hs0_mem hs_le
  have hf1_le1 : gap1F s1 ≤ 1 := (gap1F_nonneg_le_one hs1_mem.1 hs1_mem.2).2
  have hdiff : ((g1 + (9 / 10 - g1) * gap1F s1 - (g1 + (9 / 10 - g1) * gap1F s0)) -
        (t0 / gap1Xk20 d bk t0) * (g1 + (9 / 10 - g1) * gap1F s1)) -
      ((g2 + (9 / 10 - g2) * gap1F s1 - (g2 + (9 / 10 - g2) * gap1F s0)) -
        (t0 / gap1Xk20 d bk t0) * (g2 + (9 / 10 - g2) * gap1F s1)) =
      (g2 - g1) * ((gap1F s1 - gap1F s0) + (t0 / gap1Xk20 d bk t0) * (1 - gap1F s1)) := by ring
  have hcoef : 0 ≤ (gap1F s1 - gap1F s0) + (t0 / gap1Xk20 d bk t0) * (1 - gap1F s1) :=
    add_nonneg (sub_nonneg.mpr hf_le) (mul_nonneg (div_nonneg ht0 (le_of_lt hx2)) (by linarith only [hf1_le1]))
  have hnn := mul_nonneg (sub_nonneg.mpr hg) hcoef
  linarith only [hdiff, hnn]
lemma gap1TrueAlg_eq_min_Br1_Br2 {d m r1 r0 e k : ℕ}
    (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d) (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e)
    (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hgt : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e)
    (hmk : m ≤ k) (hk3 : k ≤ d - 3) :
    let b := d - m
    let bk := d - k
    let t0 := 1 - gap1Theta0 d m r1 r0 e
    let g := gap1Gam d m r1 r0 e
    gap1TrueAlg d m r1 r0 e k = min (gap1Br1 d b bk t0 g) (((bk - 1 : ℕ) : ℝ) * gap1Br2Norm d b bk t0 g) ∧
    (gap1Eta d m r1 r0 e k ≤ xVal d k (gap1ThetaW d m r1 r0 e) ↔
      ((bk - 1 : ℕ) : ℝ) * gap1DeltaAct d b t0 ≤ t0) ∧
    0 ≤ t0 ∧ 0 < gap1XkW d b bk t0 ∧ 0 < gap1Xk20 d bk t0 ∧
    (gap1M d m r1 r0 e k / xVal d (k + 2) (gap1Theta0 d m r1 r0 e) ≤
        (gap1Eta d m r1 r0 e k / xVal d k (gap1ThetaW d m r1 r0 e)) * gap1AlphaLB d m k →
      gap1TrueAlg d m r1 r0 e k = ((bk - 1 : ℕ) : ℝ) * gap1Br2Norm d b bk t0 g) := by
  let θ₀ := gap1Theta0 d m r1 r0 e
  let θW := gap1ThetaW d m r1 r0 e
  let b : ℕ := d - m
  let bk : ℕ := d - k
  let t0 : ℝ := 1 - θ₀
  let g : ℝ := gap1Gam d m r1 r0 e
  have hθ0_le1 : θ₀ ≤ 1 := gap1Theta0_le_one hm3 hr1e
  have ht0_nn : 0 ≤ t0 := sub_nonneg.mpr hθ0_le1
  have hδ_eq : θW - θ₀ = gap1DeltaAct d b t0 := by
    dsimp only [θW, θ₀, gap1DeltaAct, t0, b]
    unfold gap1ThetaW
    have hd2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ d)]; norm_num
    have hb1 : ((d - m - 1 : ℕ) : ℝ) = ((d - m : ℕ) : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ d - m)]; norm_num
    rw [hd2, hb1, ← min_sub_sub_right]
    congr 1; ring
  have h1mW : 1 - θW = t0 - gap1DeltaAct d b t0 := by linarith only [hδ_eq]
  have hxkW_eq : xVal d k θW = gap1XkW d b bk t0 := by
    rw [xVal_eq_sub_one_sub (by omega), h1mW]; rfl
  have hxk1W_eq : xVal d (k + 1) θW = gap1Xk1W d b bk t0 := by
    rw [xVal_eq_sub_one_sub (by omega), h1mW]; unfold gap1Xk1W
    have h : d - (k + 1) - 1 = bk - 2 := by dsimp only [bk]; omega
    rw [h]
  have hxk20_eq : xVal d (k + 2) θ₀ = gap1Xk20 d bk t0 := by
    rw [xVal_eq_sub_one_sub (by omega)]; unfold gap1Xk20
    have h : d - (k + 2) - 1 = bk - 3 := by dsimp only [bk]; omega
    rw [h]
  have hxk10_eq : xVal d (k + 1) θ₀ = gap1Xk20 d bk t0 - t0 := by
    rw [xVal_eq_sub_one_sub (by omega)]; unfold gap1Xk20
    have h : ((d - (k + 1) - 1 : ℕ) : ℝ) = ((bk - 3 : ℕ) : ℝ) + 1 := by
      have hn : d - (k + 1) - 1 = bk - 3 + 1 := by dsimp only [bk]; omega
      exact_mod_cast hn
    rw [h]; dsimp only [t0]; ring
  have hxkW_pos : 0 < gap1XkW d b bk t0 := by
    rw [← hxkW_eq]
    have h1 := le_trans (gap1ThetaW_base_ge_one hm1 hm3 hr1 hr0 he hr1e)
      (xVal_mono_k hmk (gap1ThetaW_le_one d m r1 r0 e))
    linarith only [h1]
  have hxk20_pos : 0 < gap1Xk20 d bk t0 := by
    rw [← hxk20_eq]
    have hu0 := gap1_u0_gt_five_thirds hm1 hm3 hr1 hr0 he hgt
    have h1 := le_trans (le_of_lt hu0) (xVal_mono_k (by omega : m + 1 ≤ k + 2) hθ0_le1)
    linarith only [h1]
  have hη_sub : xVal d k θW - gap1Eta d m r1 r0 e k =
      ((bk - 1 : ℕ) : ℝ) * (t0 - ((bk - 1 : ℕ) : ℝ) * gap1DeltaAct d b t0) := by
    unfold gap1Eta muRate
    rw [hxkW_eq, hxk10_eq]
    have hbk_eq : ((d - k : ℕ) : ℝ) = ((bk - 1 : ℕ) : ℝ) + 1 := by
      have h : d - k = bk - 1 + 1 := by dsimp only [bk]; omega
      exact_mod_cast h
    have hbk1_eq : ((d - (k + 1) : ℕ) : ℝ) = ((bk - 1 : ℕ) : ℝ) := by
      have h : d - (k + 1) = bk - 1 := by dsimp only [bk]; omega
      exact_mod_cast h
    have hbk3_eq : ((bk - 3 : ℕ) : ℝ) + 2 = ((bk - 1 : ℕ) : ℝ) := by
      have h : bk - 3 + 2 = bk - 1 := by dsimp only [bk]; omega
      exact_mod_cast h
    rw [hbk_eq, hbk1_eq]; unfold gap1XkW gap1Xk20
    have h1 : ((bk - 3 : ℕ) : ℝ) = ((bk - 1 : ℕ) : ℝ) - 2 := by linarith only [hbk3_eq]
    rw [h1]; ring
  have hbk1_pos : (0 : ℝ) < ((bk - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by dsimp only [bk]; omega)
  have hp_iff : gap1Eta d m r1 r0 e k ≤ xVal d k θW ↔ ((bk - 1 : ℕ) : ℝ) * gap1DeltaAct d b t0 ≤ t0 := by
    constructor
    · intro hle
      have hnn : 0 ≤ ((bk - 1 : ℕ) : ℝ) * (t0 - ((bk - 1 : ℕ) : ℝ) * gap1DeltaAct d b t0) := by
        linarith only [hη_sub, hle]
      have hsub := nonneg_of_mul_nonneg_right hnn hbk1_pos
      linarith only [hsub]
    · intro hle
      have hnn : 0 ≤ ((bk - 1 : ℕ) : ℝ) * (t0 - ((bk - 1 : ℕ) : ℝ) * gap1DeltaAct d b t0) :=
        mul_nonneg (le_of_lt hbk1_pos) (sub_nonneg.mpr hle)
      linarith only [hη_sub, hnn]
  have hp_eq : gap1Eta d m r1 r0 e k / xVal d k θW = gap1PVal d b bk t0 := by
    unfold gap1PVal; rw [← hxkW_eq]
    field_simp [ne_of_gt (hxkW_eq.symm ▸ hxkW_pos)]
    linarith only [hη_sub]
  have h1mp_eq : 1 - gap1Eta d m r1 r0 e k / xVal d k θW =
      ((bk - 1 : ℕ) : ℝ) * (t0 - ((bk - 1 : ℕ) : ℝ) * gap1DeltaAct d b t0) / gap1XkW d b bk t0 := by
    rw [hp_eq]; unfold gap1PVal; ring
  have hZub_eq : gap1Zub d m r1 r0 e k = gap1ZubOf d b bk t0 := by
    unfold gap1Zub gap1ZubOf
    by_cases hle : gap1Eta d m r1 r0 e k ≤ xVal d k θW
    · have hle' := hp_iff.mp hle
      rw [if_pos hle, if_neg (not_lt.mpr hle')]
    · have hlt' : t0 < ((bk - 1 : ℕ) : ℝ) * gap1DeltaAct d b t0 := lt_of_not_ge (fun h => hle (hp_iff.mpr h))
      rw [if_neg hle, if_pos hlt', hxkW_eq, hxk1W_eq]
  have hc_eq : gap1C d m r1 r0 e k = gap1Cof b bk g := by
    unfold gap1C gap1S gap1Cof; rfl
  have hc1_eq : gap1C d m r1 r0 e (k + 1) = gap1Cof b (bk - 1) g := by
    unfold gap1C gap1S gap1Cof
    have h : d - (k + 1) - 1 = bk - 1 - 1 := by dsimp only [bk]; omega
    rw [h]
  have hM_eq : gap1M d m r1 r0 e k / xVal d (k + 2) θ₀ - gap1C d m r1 r0 e k =
      ((bk - 1 : ℕ) : ℝ) * ((gap1Cof b (bk - 1) g - gap1Cof b bk g) -
        (t0 / gap1Xk20 d bk t0) * gap1Cof b (bk - 1) g) := by
    unfold gap1M muRate
    rw [hxk10_eq, hxk20_eq, hc_eq, hc1_eq]
    have h1 : ((d - (k + 1) : ℕ) : ℝ) = ((bk - 1 : ℕ) : ℝ) := by
      have h : d - (k + 1) = bk - 1 := by dsimp only [bk]; omega
      exact_mod_cast h
    have h2 : ((d - (k + 2) : ℕ) : ℝ) = ((bk - 1 : ℕ) : ℝ) - 1 := by
      have h : d - (k + 2) + 1 = bk - 1 := by dsimp only [bk]; omega
      have hc : ((d - (k + 2) : ℕ) : ℝ) + 1 = ((bk - 1 : ℕ) : ℝ) := by exact_mod_cast h
      linarith only [hc]
    rw [h1, h2]
    field_simp [ne_of_gt hxk20_pos]; ring
  have hbr2_eq : (1 - gap1Eta d m r1 r0 e k / xVal d k θW) * gap1Zub d m r1 r0 e k +
      gap1M d m r1 r0 e k / xVal d (k + 2) θ₀ - gap1C d m r1 r0 e k =
      ((bk - 1 : ℕ) : ℝ) * gap1Br2Norm d b bk t0 g := by
    unfold gap1Br2Norm
    rw [show (1 - gap1Eta d m r1 r0 e k / xVal d k θW) * gap1Zub d m r1 r0 e k +
        gap1M d m r1 r0 e k / xVal d (k + 2) θ₀ - gap1C d m r1 r0 e k =
        (1 - gap1Eta d m r1 r0 e k / xVal d k θW) * gap1Zub d m r1 r0 e k +
        (gap1M d m r1 r0 e k / xVal d (k + 2) θ₀ - gap1C d m r1 r0 e k) by ring]
    rw [h1mp_eq, hZub_eq, hM_eq]; ring
  refine ⟨?_, hp_iff, ht0_nn, hxkW_pos, hxk20_pos, ?_⟩
  · unfold gap1TrueAlg gap1Lam
    rw [add_min, ← min_sub_sub_right]
    refine congrArg₂ min ?_ hbr2_eq
    unfold gap1Br1; rw [hp_eq, hZub_eq, hc_eq]; unfold gap1AlphaLB; rfl
  · intro hle
    unfold gap1TrueAlg gap1Lam
    rw [min_eq_right hle]
    exact hbr2_eq
end A4Setup
section A4Kd3
private def kd3Br1RegIE3 (bv dv : E3) : E3 :=
  let bm1 := bv - .c 1
  let bm1_2 := bm1 * bm1
  let bm1_3 := bm1_2 * bm1
  let oneMCk := .c 10 * dv * bm1_3 + (.c 9 * dv - .c 40) * (.c 6 * bm1_2 + .c 56)
  oneMCk * bv * (dv - .c 1) * (dv - .c 2) - .c 200 * dv * bm1_2 * (.c 2 * dv - .c 3)
private def kd3Br1RegIIE4 (bv dv : E3) : E4 :=
  let bm1 := bv - .c 1
  let bm1_2 := bm1 * bm1
  let bm1_3 := bm1_2 * bm1
  let B1 := bv * bm1
  let dm1 := dv - .c 1
  let dm2 := dv - .c 2
  let oneMCk := .c 10 * dv * bm1_3 + (.c 9 * dv - .c 40) * (.c 6 * bm1_2 + .c 56)
  let X0 : E4 := .lin (B1 * dm1) (- (.c 2 * dm2))
  let X0m : E4 := .lin (B1 * dm2) (- (.c 2 * dm2))
  let X1m : E4 := .lin (B1 * dm2) (- dm2)
  let X01 : E4 := .lin (B1 * (.c 2 * dm1 - .c 1)) (- (.c 3 * dm2))
  let oneMT : E4 := .lin (.c 1) (.c (-1))
  .scale oneMCk (X0 * (X0m * X1m)) -
    .scale (.c 200 * dv * bm1_3 * dm2 * B1) (oneMT * X01)
private def kd3Br2Gt1RegIE3 (bv dv : E3) : E3 :=
  let bm1 := bv - .c 1
  let bm1_2 := bm1 * bm1
  let bm1_3 := bm1_2 * bm1
  let B1 := bv * bm1
  let cdiff := (.c 9 * dv - .c 20) * (.c 3 * bm1_2 + .c 49)
  let c1 := .c 200 * bm1_3 + (.c 9 * dv - .c 20) * (.c 10 * bm1_3 - .c 3 * bm1_2 - .c 7)
  cdiff * B1 * (dv - .c 1) * (dv - .c 2) - .c 100 * dv * bm1_3 * (dv - .c 1) * (dv - .c 1) -
    c1 * (dv - .c 2) * (dv - .c 2)
private def kd3Br2Gt1RegIIE4 (bv dv : E3) : E4 :=
  let bm1 := bv - .c 1
  let bm1_2 := bm1 * bm1
  let bm1_3 := bm1_2 * bm1
  let B1 := bv * bm1
  let dm1 := dv - .c 1
  let dm2 := dv - .c 2
  let cdiff := (.c 9 * dv - .c 20) * (.c 3 * bm1_2 + .c 49)
  let c1 := .c 200 * bm1_3 + (.c 9 * dv - .c 20) * (.c 10 * bm1_3 - .c 3 * bm1_2 - .c 7)
  let X0m : E4 := .lin (B1 * dm2) (- (.c 2 * dm2))
  let X1 : E4 := .lin (B1 * dm1) (- dm2)
  let X1m : E4 := .lin (B1 * dm2) (- dm2)
  let onePT : E4 := .lin (.c 1) (.c 1)
  let oneMT : E4 := .lin (.c 1) (.c (-1))
  (.lift (cdiff * B1 * dm1) - .scale (c1 * dm2) onePT) * (X0m * X1m) -
    .scale (.c 100 * dv * bm1_3 * B1 * dm1 * dm2) (oneMT * X1)
private def kd3Br2Le1PieceE4 (bv dv : E3) (kLo gNum : ℤ) (kHiOpt : Option ℤ) : E4 :=
  let bm1 := bv - .c 1
  let bm1_2 := bm1 * bm1
  let bm1_3 := bm1_2 * bm1
  let B1 := bv * bm1
  let dm1 := dv - .c 1
  let dm2 := dv - .c 2
  let cdiff := (.c 9 * dv - .c (10 * gNum)) * (.c 3 * bm1_2 + .c 49)
  let c1 := .c (100 * gNum) * bm1_3 + (.c 9 * dv - .c (10 * gNum)) * (.c 10 * bm1_3 - .c 3 * bm1_2 - .c 7)
  let tLo := .c kLo * dm2
  let tHi := match kHiOpt with | some kHi => .c kHi * dm2 | none => bv * dm1
  let T0 : E4 := .lin tLo (tHi - tLo)
  let Td : E4 := T0 - .lift (.c 2 * dm2)
  let Xw3 : E4 := .lift (B1 * dm1 + .c 2 * dm2) - .scale (.c 2) T0
  (.lift (cdiff * B1 * dm1) - .scale c1 T0) * Xw3 + .scale (.c 100 * dv * bm1_3 * B1 * dm1) Td
private theorem kd3_br1_regI_ge7 : p3Nonneg (kd3Br1RegIE3 (.v + .c 7) (.v + .c 8 + .q)).compile = true := by decide
private theorem kd3_br1_regI_small :
    ([3, 4, 5, 6] : List ℤ).all (fun b => p3Nonneg (kd3Br1RegIE3 (.c b) (.q + .c 8)).compile) = true := by decide
private theorem kd3_br1_regII_ge7 :
    p4Nonneg (p4Bern (kd3Br1RegIIE4 (.v + .c 7) (.v + .c 8 + .q)).compile) = true := by decide
private theorem kd3_br1_regII_small :
    ([3, 4, 5, 6] : List ℤ).all (fun b => p4Nonneg (p4Bern (kd3Br1RegIIE4 (.c b) (.q + .c 8)).compile)) = true := by decide
private theorem kd3_br2_gt1_regI_ge7 : p3Nonneg (kd3Br2Gt1RegIE3 (.v + .c 7) (.v + .c 8 + .q)).compile = true := by decide
private theorem kd3_br2_gt1_regI_small :
    ([3, 4, 5, 6] : List ℤ).all (fun b => p3Nonneg (kd3Br2Gt1RegIE3 (.c b) (.q + .c 8)).compile) = true := by decide
private theorem kd3_br2_gt1_regII_ge7 :
    p4Nonneg (p4Bern (kd3Br2Gt1RegIIE4 (.v + .c 7) (.v + .c 8 + .q)).compile) = true := by decide
private theorem kd3_br2_gt1_regII_small :
    ([3, 4, 5, 6] : List ℤ).all (fun b => p4Nonneg (p4Bern (kd3Br2Gt1RegIIE4 (.c b) (.q + .c 8)).compile)) = true := by decide
private theorem kd3_br2_le1_ge7_a :
    p4Nonneg (p4Bern (kd3Br2Le1PieceE4 (.v + .c 7) (.v + .c 8 + .q) 2 3 (some 4)).compile) = true := by decide
private theorem kd3_br2_le1_ge7_b :
    p4Nonneg (p4Bern (kd3Br2Le1PieceE4 (.v + .c 7) (.v + .c 8 + .q) 4 4 none).compile) = true := by decide
private theorem kd3_br2_le1_b6_a :
    p4Nonneg (p4Bern (kd3Br2Le1PieceE4 (.c 6) (.q + .c 8) 2 3 (some 4)).compile) = true := by decide
private theorem kd3_br2_le1_b6_b :
    p4Nonneg (p4Bern (kd3Br2Le1PieceE4 (.c 6) (.q + .c 8) 4 4 none).compile) = true := by decide
private theorem kd3_br2_le1_b345_a :
    ([3, 4, 5] : List ℤ).all (fun b => p4Nonneg (p4Bern (kd3Br2Le1PieceE4 (.c b) (.q + .c 8) 2 3 (some 3)).compile)) = true := by decide
private theorem kd3_br2_le1_b345_b :
    ([3, 4, 5] : List ℤ).all (fun b => p4Nonneg (p4Bern (kd3Br2Le1PieceE4 (.c b) (.q + .c 8) 3 4 none).compile)) = true := by decide
private lemma kd3_br1_regI_pos {d b : ℕ} (hd8 : 8 ≤ d) (hb3 : 3 ≤ b) (hb_le : b ≤ d - 1) :
    let bm1 : ℝ := (b : ℝ) - 1
    let oneMCk : ℝ := 10 * (d : ℝ) * bm1 ^ 3 + (9 * (d : ℝ) - 40) * (6 * bm1 ^ 2 + 56)
    0 ≤ oneMCk * (b : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) - 200 * (d : ℝ) * bm1 ^ 2 * (2 * (d : ℝ) - 3) := by
  by_cases hb7 : 7 ≤ b
  · let v : ℝ := ((b - 7 : ℕ) : ℝ)
    let q : ℝ := ((d - b - 1 : ℕ) : ℝ)
    have hb_v : (b : ℝ) = v + 7 := by
      dsimp only [v]; have h : b = b - 7 + 7 := by omega
      exact_mod_cast h
    have hd_vq : (d : ℝ) = v + 8 + q := by
      dsimp only [v, q]; have h : d = (b - 7) + 8 + (d - b - 1) := by omega
      exact_mod_cast h
    have hcert := E3.eval_nonneg kd3_br1_regI_ge7 (Nat.cast_nonneg (d - b - 1)) le_rfl (Nat.cast_nonneg (b - 7))
    simp only [kd3Br1RegIE3, E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_v, E3.eval_q,
      Int.cast_ofNat, Int.cast_one] at hcert
    rw [← hb_v, ← hd_vq] at hcert; dsimp only; linarith only [hcert, show ((b : ℝ) - 1) ^ 3 = ((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1) by ring, show ((b : ℝ) - 1) ^ 2 = ((b : ℝ) - 1) * ((b : ℝ) - 1) by ring]
  · let q : ℝ := ((d - 8 : ℕ) : ℝ)
    have hd_q : (d : ℝ) = q + 8 := by
      dsimp only [q]; have h : d = d - 8 + 8 := by omega
      exact_mod_cast h
    have hmem : (b : ℤ) ∈ ([3, 4, 5, 6] : List ℤ) := by
      have : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp
    have hok := List.all_eq_true.mp kd3_br1_regI_small (b : ℤ) hmem
    have hcert := E3.eval_nonneg hok (Nat.cast_nonneg (d - 8)) le_rfl le_rfl
    simp only [kd3Br1RegIE3, E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_q,
      Int.cast_ofNat, Int.cast_one, Int.cast_natCast] at hcert
    rw [← hd_q] at hcert; dsimp only
    linarith only [hcert, show ((b : ℝ) - 1) ^ 3 = ((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1) by ring,
      show ((b : ℝ) - 1) ^ 2 = ((b : ℝ) - 1) * ((b : ℝ) - 1) by ring]
private lemma kd3_br1_regII_pos {d b : ℕ} (hd8 : 8 ≤ d) (hb3 : 3 ≤ b) (hb_le : b ≤ d - 1)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    let bm1 : ℝ := (b : ℝ) - 1
    let B1 : ℝ := (b : ℝ) * bm1
    let dm1 : ℝ := (d : ℝ) - 1
    let dm2 : ℝ := (d : ℝ) - 2
    let oneMCk : ℝ := 10 * (d : ℝ) * bm1 ^ 3 + (9 * (d : ℝ) - 40) * (6 * bm1 ^ 2 + 56)
    let X0 : ℝ := B1 * dm1 - 2 * dm2 * τ
    let X0m : ℝ := B1 * dm2 - 2 * dm2 * τ
    let X1m : ℝ := B1 * dm2 - dm2 * τ
    let X01 : ℝ := B1 * (2 * dm1 - 1) - 3 * dm2 * τ
    0 ≤ oneMCk * (X0 * (X0m * X1m)) - 200 * (d : ℝ) * bm1 ^ 3 * dm2 * B1 * ((1 - τ) * X01) := by
  by_cases hb7 : 7 ≤ b
  · let v : ℝ := ((b - 7 : ℕ) : ℝ)
    let q : ℝ := ((d - b - 1 : ℕ) : ℝ)
    have hb_v : (b : ℝ) = v + 7 := by
      dsimp only [v]; have h : b = b - 7 + 7 := by omega
      exact_mod_cast h
    have hd_vq : (d : ℝ) = v + 8 + q := by
      dsimp only [v, q]; have h : d = (b - 7) + 8 + (d - b - 1) := by omega
      exact_mod_cast h
    have hcert := E4.eval_bernT_nonneg kd3_br1_regII_ge7 hτ0 hτ1 (Nat.cast_nonneg (d - b - 1)) le_rfl (Nat.cast_nonneg (b - 7))
    simp only [kd3Br1RegIIE4, E4.eval_lin, E4.eval_sub, E4.eval_mul, E4.eval_scale,
      E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_neg, E3.eval_c, E3.eval_v, E3.eval_q,
      Int.cast_ofNat, Int.cast_one, Int.cast_neg] at hcert
    rw [← hb_v, ← hd_vq] at hcert; dsimp only
    have hid : (10 * (d : ℝ) * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1)) +
        (9 * (d : ℝ) - 40) * (6 * (((b : ℝ) - 1) * ((b : ℝ) - 1)) + 56)) *
      (((b : ℝ) * ((b : ℝ) - 1) * ((d : ℝ) - 1) + τ * -(2 * ((d : ℝ) - 2))) *
        (((b : ℝ) * ((b : ℝ) - 1) * ((d : ℝ) - 2) + τ * -(2 * ((d : ℝ) - 2))) *
          ((b : ℝ) * ((b : ℝ) - 1) * ((d : ℝ) - 2) + τ * -((d : ℝ) - 2)))) -
      200 * (d : ℝ) * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1)) * ((d : ℝ) - 2) * ((b : ℝ) * ((b : ℝ) - 1)) *
        ((1 + τ * -1) * ((b : ℝ) * ((b : ℝ) - 1) * (2 * ((d : ℝ) - 1) - 1) + τ * -(3 * ((d : ℝ) - 2)))) =
      (10 * (d : ℝ) * ((b : ℝ) - 1) ^ 3 + (9 * (d : ℝ) - 40) * (6 * ((b : ℝ) - 1) ^ 2 + 56)) *
      (((b : ℝ) * ((b : ℝ) - 1) * ((d : ℝ) - 1) - 2 * ((d : ℝ) - 2) * τ) *
        (((b : ℝ) * ((b : ℝ) - 1) * ((d : ℝ) - 2) - 2 * ((d : ℝ) - 2) * τ) *
          ((b : ℝ) * ((b : ℝ) - 1) * ((d : ℝ) - 2) - ((d : ℝ) - 2) * τ))) -
      200 * (d : ℝ) * ((b : ℝ) - 1) ^ 3 * ((d : ℝ) - 2) * ((b : ℝ) * ((b : ℝ) - 1)) *
        ((1 - τ) * ((b : ℝ) * ((b : ℝ) - 1) * (2 * ((d : ℝ) - 1) - 1) - 3 * ((d : ℝ) - 2) * τ)) := by ring
    linarith only [hcert, hid]
  · let q : ℝ := ((d - 8 : ℕ) : ℝ)
    have hd_q : (d : ℝ) = q + 8 := by
      dsimp only [q]; have h : d = d - 8 + 8 := by omega
      exact_mod_cast h
    have hmem : (b : ℤ) ∈ ([3, 4, 5, 6] : List ℤ) := by
      have : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp
    have hok := List.all_eq_true.mp kd3_br1_regII_small (b : ℤ) hmem
    have hcert := E4.eval_bernT_nonneg hok hτ0 hτ1 (Nat.cast_nonneg (d - 8)) le_rfl le_rfl
    simp only [kd3Br1RegIIE4, E4.eval_lin, E4.eval_sub, E4.eval_mul, E4.eval_scale,
      E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_neg, E3.eval_c, E3.eval_q,
      Int.cast_ofNat, Int.cast_one, Int.cast_neg, Int.cast_natCast] at hcert
    rw [← hd_q] at hcert; dsimp only
    have hid : (10 * (d : ℝ) * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1)) +
        (9 * (d : ℝ) - 40) * (6 * (((b : ℝ) - 1) * ((b : ℝ) - 1)) + 56)) *
      (((b : ℝ) * ((b : ℝ) - 1) * ((d : ℝ) - 1) + τ * -(2 * ((d : ℝ) - 2))) *
        (((b : ℝ) * ((b : ℝ) - 1) * ((d : ℝ) - 2) + τ * -(2 * ((d : ℝ) - 2))) *
          ((b : ℝ) * ((b : ℝ) - 1) * ((d : ℝ) - 2) + τ * -((d : ℝ) - 2)))) -
      200 * (d : ℝ) * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1)) * ((d : ℝ) - 2) * ((b : ℝ) * ((b : ℝ) - 1)) *
        ((1 + τ * -1) * ((b : ℝ) * ((b : ℝ) - 1) * (2 * ((d : ℝ) - 1) - 1) + τ * -(3 * ((d : ℝ) - 2)))) =
      (10 * (d : ℝ) * ((b : ℝ) - 1) ^ 3 + (9 * (d : ℝ) - 40) * (6 * ((b : ℝ) - 1) ^ 2 + 56)) *
      (((b : ℝ) * ((b : ℝ) - 1) * ((d : ℝ) - 1) - 2 * ((d : ℝ) - 2) * τ) *
        (((b : ℝ) * ((b : ℝ) - 1) * ((d : ℝ) - 2) - 2 * ((d : ℝ) - 2) * τ) *
          ((b : ℝ) * ((b : ℝ) - 1) * ((d : ℝ) - 2) - ((d : ℝ) - 2) * τ))) -
      200 * (d : ℝ) * ((b : ℝ) - 1) ^ 3 * ((d : ℝ) - 2) * ((b : ℝ) * ((b : ℝ) - 1)) *
        ((1 - τ) * ((b : ℝ) * ((b : ℝ) - 1) * (2 * ((d : ℝ) - 1) - 1) - 3 * ((d : ℝ) - 2) * τ)) := by ring
    linarith only [hcert, hid]
private lemma kd3_br2_gt1_regI_pos {d b : ℕ} (hd8 : 8 ≤ d) (hb3 : 3 ≤ b) (hb_le : b ≤ d - 1) :
    let bm1 : ℝ := (b : ℝ) - 1
    let B1 : ℝ := (b : ℝ) * bm1
    let cdiff : ℝ := (9 * (d : ℝ) - 20) * (3 * bm1 ^ 2 + 49)
    let c1 : ℝ := 200 * bm1 ^ 3 + (9 * (d : ℝ) - 20) * (10 * bm1 ^ 3 - 3 * bm1 ^ 2 - 7)
    0 ≤ cdiff * B1 * ((d : ℝ) - 1) * ((d : ℝ) - 2) - 100 * (d : ℝ) * bm1 ^ 3 * ((d : ℝ) - 1) ^ 2 -
      c1 * ((d : ℝ) - 2) ^ 2 := by
  by_cases hb7 : 7 ≤ b
  · let v : ℝ := ((b - 7 : ℕ) : ℝ)
    let q : ℝ := ((d - b - 1 : ℕ) : ℝ)
    have hb_v : (b : ℝ) = v + 7 := by
      dsimp only [v]; have h : b = b - 7 + 7 := by omega
      exact_mod_cast h
    have hd_vq : (d : ℝ) = v + 8 + q := by
      dsimp only [v, q]; have h : d = (b - 7) + 8 + (d - b - 1) := by omega
      exact_mod_cast h
    have hcert := E3.eval_nonneg kd3_br2_gt1_regI_ge7 (Nat.cast_nonneg (d - b - 1)) le_rfl (Nat.cast_nonneg (b - 7))
    simp only [kd3Br2Gt1RegIE3, E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_v, E3.eval_q,
      Int.cast_ofNat, Int.cast_one] at hcert
    rw [← hb_v, ← hd_vq] at hcert; dsimp only
    have hid : (9 * (d : ℝ) - 20) * (3 * (((b : ℝ) - 1) * ((b : ℝ) - 1)) + 49) * ((b : ℝ) * ((b : ℝ) - 1)) *
        ((d : ℝ) - 1) * ((d : ℝ) - 2) -
      100 * (d : ℝ) * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1)) * ((d : ℝ) - 1) * ((d : ℝ) - 1) -
      (200 * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1)) +
        (9 * (d : ℝ) - 20) * (10 * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1)) -
          3 * (((b : ℝ) - 1) * ((b : ℝ) - 1)) - 7)) * ((d : ℝ) - 2) * ((d : ℝ) - 2) =
      (9 * (d : ℝ) - 20) * (3 * ((b : ℝ) - 1) ^ 2 + 49) * ((b : ℝ) * ((b : ℝ) - 1)) * ((d : ℝ) - 1) * ((d : ℝ) - 2) -
      100 * (d : ℝ) * ((b : ℝ) - 1) ^ 3 * ((d : ℝ) - 1) ^ 2 -
      (200 * ((b : ℝ) - 1) ^ 3 + (9 * (d : ℝ) - 20) * (10 * ((b : ℝ) - 1) ^ 3 - 3 * ((b : ℝ) - 1) ^ 2 - 7)) *
        ((d : ℝ) - 2) ^ 2 := by ring
    linarith only [hcert, hid]
  · let q : ℝ := ((d - 8 : ℕ) : ℝ)
    have hd_q : (d : ℝ) = q + 8 := by
      dsimp only [q]; have h : d = d - 8 + 8 := by omega
      exact_mod_cast h
    have hmem : (b : ℤ) ∈ ([3, 4, 5, 6] : List ℤ) := by
      have : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp
    have hok := List.all_eq_true.mp kd3_br2_gt1_regI_small (b : ℤ) hmem
    have hcert := E3.eval_nonneg hok (Nat.cast_nonneg (d - 8)) le_rfl le_rfl
    simp only [kd3Br2Gt1RegIE3, E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_q,
      Int.cast_ofNat, Int.cast_one, Int.cast_natCast] at hcert
    rw [← hd_q] at hcert; dsimp only
    have hid : (9 * (d : ℝ) - 20) * (3 * (((b : ℝ) - 1) * ((b : ℝ) - 1)) + 49) * ((b : ℝ) * ((b : ℝ) - 1)) *
        ((d : ℝ) - 1) * ((d : ℝ) - 2) -
      100 * (d : ℝ) * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1)) * ((d : ℝ) - 1) * ((d : ℝ) - 1) -
      (200 * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1)) +
        (9 * (d : ℝ) - 20) * (10 * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1)) -
          3 * (((b : ℝ) - 1) * ((b : ℝ) - 1)) - 7)) * ((d : ℝ) - 2) * ((d : ℝ) - 2) =
      (9 * (d : ℝ) - 20) * (3 * ((b : ℝ) - 1) ^ 2 + 49) * ((b : ℝ) * ((b : ℝ) - 1)) * ((d : ℝ) - 1) * ((d : ℝ) - 2) -
      100 * (d : ℝ) * ((b : ℝ) - 1) ^ 3 * ((d : ℝ) - 1) ^ 2 -
      (200 * ((b : ℝ) - 1) ^ 3 + (9 * (d : ℝ) - 20) * (10 * ((b : ℝ) - 1) ^ 3 - 3 * ((b : ℝ) - 1) ^ 2 - 7)) *
        ((d : ℝ) - 2) ^ 2 := by ring
    linarith only [hcert, hid]
private lemma kd3_br2_gt1_regII_pos {d b : ℕ} (hd8 : 8 ≤ d) (hb3 : 3 ≤ b) (hb_le : b ≤ d - 1)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    let bm1 : ℝ := (b : ℝ) - 1
    let B1 : ℝ := (b : ℝ) * bm1
    let dm1 : ℝ := (d : ℝ) - 1
    let dm2 : ℝ := (d : ℝ) - 2
    let cdiff : ℝ := (9 * (d : ℝ) - 20) * (3 * bm1 ^ 2 + 49)
    let c1 : ℝ := 200 * bm1 ^ 3 + (9 * (d : ℝ) - 20) * (10 * bm1 ^ 3 - 3 * bm1 ^ 2 - 7)
    let X0m : ℝ := B1 * dm2 - 2 * dm2 * τ
    let X1 : ℝ := B1 * dm1 - dm2 * τ
    let X1m : ℝ := B1 * dm2 - dm2 * τ
    0 ≤ (cdiff * B1 * dm1 - c1 * dm2 * (1 + τ)) * (X0m * X1m) -
      100 * (d : ℝ) * bm1 ^ 3 * B1 * dm1 * dm2 * ((1 - τ) * X1) := by
  by_cases hb7 : 7 ≤ b
  · let v : ℝ := ((b - 7 : ℕ) : ℝ)
    let q : ℝ := ((d - b - 1 : ℕ) : ℝ)
    have hb_v : (b : ℝ) = v + 7 := by
      dsimp only [v]; have h : b = b - 7 + 7 := by omega
      exact_mod_cast h
    have hd_vq : (d : ℝ) = v + 8 + q := by
      dsimp only [v, q]; have h : d = (b - 7) + 8 + (d - b - 1) := by omega
      exact_mod_cast h
    have hcert := E4.eval_bernT_nonneg kd3_br2_gt1_regII_ge7 hτ0 hτ1 (Nat.cast_nonneg (d - b - 1)) le_rfl (Nat.cast_nonneg (b - 7))
    simp only [kd3Br2Gt1RegIIE4, E4.eval_lift, E4.eval_lin, E4.eval_sub, E4.eval_mul, E4.eval_scale,
      E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_neg, E3.eval_c, E3.eval_v, E3.eval_q,
      Int.cast_ofNat, Int.cast_one, Int.cast_neg] at hcert
    rw [← hb_v, ← hd_vq] at hcert; dsimp only
    have hid : ((9 * (d : ℝ) - 20) * (3 * (((b : ℝ) - 1) * ((b : ℝ) - 1)) + 49) * ((b : ℝ) * ((b : ℝ) - 1)) * ((d : ℝ) - 1) -
        (200 * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1)) +
          (9 * (d : ℝ) - 20) * (10 * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1)) -
            3 * (((b : ℝ) - 1) * ((b : ℝ) - 1)) - 7)) * ((d : ℝ) - 2) * (1 + τ * 1)) *
      (((b : ℝ) * ((b : ℝ) - 1) * ((d : ℝ) - 2) + τ * -(2 * ((d : ℝ) - 2))) *
        ((b : ℝ) * ((b : ℝ) - 1) * ((d : ℝ) - 2) + τ * -((d : ℝ) - 2))) -
      100 * (d : ℝ) * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1)) * ((b : ℝ) * ((b : ℝ) - 1)) * ((d : ℝ) - 1) * ((d : ℝ) - 2) *
        ((1 + τ * -1) * ((b : ℝ) * ((b : ℝ) - 1) * ((d : ℝ) - 1) + τ * -((d : ℝ) - 2))) =
      ((9 * (d : ℝ) - 20) * (3 * ((b : ℝ) - 1) ^ 2 + 49) * ((b : ℝ) * ((b : ℝ) - 1)) * ((d : ℝ) - 1) -
        (200 * ((b : ℝ) - 1) ^ 3 + (9 * (d : ℝ) - 20) * (10 * ((b : ℝ) - 1) ^ 3 - 3 * ((b : ℝ) - 1) ^ 2 - 7)) *
          ((d : ℝ) - 2) * (1 + τ)) *
      (((b : ℝ) * ((b : ℝ) - 1) * ((d : ℝ) - 2) - 2 * ((d : ℝ) - 2) * τ) *
        ((b : ℝ) * ((b : ℝ) - 1) * ((d : ℝ) - 2) - ((d : ℝ) - 2) * τ)) -
      100 * (d : ℝ) * ((b : ℝ) - 1) ^ 3 * ((b : ℝ) * ((b : ℝ) - 1)) * ((d : ℝ) - 1) * ((d : ℝ) - 2) *
        ((1 - τ) * ((b : ℝ) * ((b : ℝ) - 1) * ((d : ℝ) - 1) - ((d : ℝ) - 2) * τ)) := by ring
    linarith only [hcert, hid]
  · let q : ℝ := ((d - 8 : ℕ) : ℝ)
    have hd_q : (d : ℝ) = q + 8 := by
      dsimp only [q]; have h : d = d - 8 + 8 := by omega
      exact_mod_cast h
    have hmem : (b : ℤ) ∈ ([3, 4, 5, 6] : List ℤ) := by
      have : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp
    have hok := List.all_eq_true.mp kd3_br2_gt1_regII_small (b : ℤ) hmem
    have hcert := E4.eval_bernT_nonneg hok hτ0 hτ1 (Nat.cast_nonneg (d - 8)) le_rfl le_rfl
    simp only [kd3Br2Gt1RegIIE4, E4.eval_lift, E4.eval_lin, E4.eval_sub, E4.eval_mul, E4.eval_scale,
      E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_neg, E3.eval_c, E3.eval_q,
      Int.cast_ofNat, Int.cast_one, Int.cast_neg, Int.cast_natCast] at hcert
    rw [← hd_q] at hcert; dsimp only
    have hid : ((9 * (d : ℝ) - 20) * (3 * (((b : ℝ) - 1) * ((b : ℝ) - 1)) + 49) * ((b : ℝ) * ((b : ℝ) - 1)) * ((d : ℝ) - 1) -
        (200 * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1)) +
          (9 * (d : ℝ) - 20) * (10 * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1)) -
            3 * (((b : ℝ) - 1) * ((b : ℝ) - 1)) - 7)) * ((d : ℝ) - 2) * (1 + τ * 1)) *
      (((b : ℝ) * ((b : ℝ) - 1) * ((d : ℝ) - 2) + τ * -(2 * ((d : ℝ) - 2))) *
        ((b : ℝ) * ((b : ℝ) - 1) * ((d : ℝ) - 2) + τ * -((d : ℝ) - 2))) -
      100 * (d : ℝ) * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1)) * ((b : ℝ) * ((b : ℝ) - 1)) * ((d : ℝ) - 1) * ((d : ℝ) - 2) *
        ((1 + τ * -1) * ((b : ℝ) * ((b : ℝ) - 1) * ((d : ℝ) - 1) + τ * -((d : ℝ) - 2))) =
      ((9 * (d : ℝ) - 20) * (3 * ((b : ℝ) - 1) ^ 2 + 49) * ((b : ℝ) * ((b : ℝ) - 1)) * ((d : ℝ) - 1) -
        (200 * ((b : ℝ) - 1) ^ 3 + (9 * (d : ℝ) - 20) * (10 * ((b : ℝ) - 1) ^ 3 - 3 * ((b : ℝ) - 1) ^ 2 - 7)) *
          ((d : ℝ) - 2) * (1 + τ)) *
      (((b : ℝ) * ((b : ℝ) - 1) * ((d : ℝ) - 2) - 2 * ((d : ℝ) - 2) * τ) *
        ((b : ℝ) * ((b : ℝ) - 1) * ((d : ℝ) - 2) - ((d : ℝ) - 2) * τ)) -
      100 * (d : ℝ) * ((b : ℝ) - 1) ^ 3 * ((b : ℝ) * ((b : ℝ) - 1)) * ((d : ℝ) - 1) * ((d : ℝ) - 2) *
        ((1 - τ) * ((b : ℝ) * ((b : ℝ) - 1) * ((d : ℝ) - 1) - ((d : ℝ) - 2) * τ)) := by ring
    linarith only [hcert, hid]
private lemma kd3_br2_le1_of_poly {d b : ℕ} (hd8 : 8 ≤ d) (hb3 : 3 ≤ b) {t0 gNum : ℝ}
    (hδ_le : ((d : ℝ) - 2) / ((b : ℝ) * ((b : ℝ) - 1)) ≤ t0)
    (h2δ_le : 2 * (((d : ℝ) - 2) / ((b : ℝ) * ((b : ℝ) - 1))) ≤ t0)
    (hxw3_pos : 0 < gap1XkW d b 3 t0)
    (hnum : let bm1 : ℝ := (b : ℝ) - 1
      let B1 : ℝ := (b : ℝ) * bm1
      let dm1 : ℝ := (d : ℝ) - 1
      let dm2 : ℝ := (d : ℝ) - 2
      let cdiff : ℝ := (9 * (d : ℝ) - 10 * gNum) * (3 * bm1 ^ 2 + 49)
      let c1 : ℝ := 100 * gNum * bm1 ^ 3 + (9 * (d : ℝ) - 10 * gNum) * (10 * bm1 ^ 3 - 3 * bm1 ^ 2 - 7)
      let T0 : ℝ := B1 * t0
      0 ≤ (cdiff * B1 * dm1 - c1 * T0) * (B1 * dm1 + 2 * dm2 - 2 * T0) +
        100 * (d : ℝ) * bm1 ^ 3 * B1 * dm1 * (T0 - 2 * dm2)) :
    0 ≤ gap1Br2Norm d b 3 t0 (gNum / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb3r : (3 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb3
  have hd8r : (8 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd8
  have hb1_pos : 0 < (b : ℝ) - 1 := by linarith only [hb3r]
  have hB1_pos : 0 < (b : ℝ) * ((b : ℝ) - 1) := by positivity
  have hdm1_pos : 0 < (d : ℝ) - 1 := by linarith only [hd8r]
  have hδ_act : gap1DeltaAct d b t0 = ((d : ℝ) - 2) / ((b : ℝ) * ((b : ℝ) - 1)) :=
    min_eq_right hδ_le
  have hZub1 : gap1ZubOf d b 3 t0 = 1 := by
    unfold gap1ZubOf; rw [hδ_act, if_neg (by norm_num; linarith only [h2δ_le])]
  have hx2_eq : gap1Xk20 d 3 t0 = (d : ℝ) - 1 := by unfold gap1Xk20; simp
  have hxw3_eq : gap1XkW d b 3 t0 =
      ((b : ℝ) * ((b : ℝ) - 1) * ((d : ℝ) - 1) + 2 * ((d : ℝ) - 2) - 2 * ((b : ℝ) * ((b : ℝ) - 1) * t0)) /
      ((b : ℝ) * ((b : ℝ) - 1)) := by
    unfold gap1XkW; rw [hδ_act]; norm_num; field_simp [ne_of_gt hB1_pos]; ring
  have hbm1_cast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ b)]; norm_num
  unfold gap1Br2Norm gap1Cof gap1F
  rw [hZub1, hx2_eq, hδ_act, hxw3_eq, hbm1_cast]
  have h3m1 : ((3 - 1 : ℕ) : ℝ) = 2 := by norm_num
  have h3m2 : ((3 - 1 - 1 : ℕ) : ℝ) = 1 := by norm_num
  rw [h3m2, h3m1]
  set bm1 : ℝ := (b : ℝ) - 1
  set B1 : ℝ := (b : ℝ) * bm1
  set dm1 : ℝ := (d : ℝ) - 1
  set dm2 : ℝ := (d : ℝ) - 2
  set T0 : ℝ := B1 * t0
  set Xw3s : ℝ := B1 * dm1 + 2 * dm2 - 2 * T0
  have hXw3s_pos : 0 < Xw3s := by
    dsimp only [Xw3s]
    rw [hxw3_eq, div_pos_iff_of_pos_right hB1_pos] at hxw3_pos
    exact hxw3_pos
  have heq : ((gNum / (d : ℝ) + (9 / 10 - gNum / (d : ℝ)) * (1 - 3 / 10 * (1 / bm1) - 7 / 10 * (1 / bm1) ^ 3) -
          (gNum / (d : ℝ) + (9 / 10 - gNum / (d : ℝ)) * (1 - 3 / 10 * (2 / bm1) - 7 / 10 * (2 / bm1) ^ 3))) +
        (t0 - 2 * (dm2 / B1)) / (Xw3s / B1) * 1 -
        t0 / dm1 * (gNum / (d : ℝ) + (9 / 10 - gNum / (d : ℝ)) * (1 - 3 / 10 * (1 / bm1) - 7 / 10 * (1 / bm1) ^ 3))) =
      (((9 * (d : ℝ) - 10 * gNum) * (3 * bm1 ^ 2 + 49) * B1 * dm1 -
          (100 * gNum * bm1 ^ 3 + (9 * (d : ℝ) - 10 * gNum) * (10 * bm1 ^ 3 - 3 * bm1 ^ 2 - 7)) * T0) *
        Xw3s +
        100 * (d : ℝ) * bm1 ^ 3 * B1 * dm1 * (T0 - 2 * dm2)) /
      (100 * (d : ℝ) * bm1 ^ 3 * B1 * dm1 * Xw3s) := by
    field_simp [ne_of_gt hd_pos, ne_of_gt hb1_pos, ne_of_gt hB1_pos, ne_of_gt hdm1_pos, ne_of_gt hXw3s_pos]
    dsimp only [T0]; ring
  rw [heq]
  exact div_nonneg hnum (by positivity)
theorem gap1_A4_kd3 {d m r1 r0 e : ℕ}
    (hd8 : 8 ≤ d) (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d)
    (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e)
    (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hgt : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e)
    (hgam_ub : gap1Gam d m r1 r0 e ≤ 2 * (1 + (r1 : ℝ) / ((d - m : ℕ) : ℝ)) / (d : ℝ)) :
    0 ≤ gap1TrueAlg d m r1 r0 e (d - 3) := by
  let b : ℕ := d - m
  let θ₀ := gap1Theta0 d m r1 r0 e
  let t0 : ℝ := 1 - θ₀
  let g : ℝ := gap1Gam d m r1 r0 e
  have hb3 : 3 ≤ b := by dsimp only [b]; omega
  have hb_le : b ≤ d - 1 := by dsimp only [b]; omega
  have hbk_eq : d - (d - 3) = 3 := by omega
  have hbridge := gap1TrueAlg_eq_min_Br1_Br2 hm1 hm3 hr1 hr0 he hr1e hgt (by omega : m ≤ d - 3) le_rfl
  dsimp only at hbridge
  rw [hbk_eq] at hbridge
  obtain ⟨hTA_eq, _, ht0_nn, hxw3_pos, hx2_pos, _⟩ := hbridge
  rw [hTA_eq]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd8r : (8 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd8
  have hb3r : (3 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb3
  have hb1_pos : 0 < (b : ℝ) - 1 := by linarith only [hb3r]
  have hB1_pos : 0 < (b : ℝ) * ((b : ℝ) - 1) := by positivity
  have hdm1_pos : 0 < (d : ℝ) - 1 := by linarith only [hd8r]
  have hdm2_pos : 0 < (d : ℝ) - 2 := by linarith only [hd8r]
  let δmax : ℝ := ((d : ℝ) - 2) / ((b : ℝ) * ((b : ℝ) - 1))
  have hδmax_pos : 0 < δmax := div_pos hdm2_pos hB1_pos
  have hgam_4d : g ≤ 4 / (d : ℝ) := by
    have htr1 : (r1 : ℝ) / (b : ℝ) ≤ 1 := (div_le_one (by linarith only [hb3r])).mpr (Nat.cast_le.mpr hr1)
    have h1 : 2 * (1 + (r1 : ℝ) / (b : ℝ)) / (d : ℝ) ≤ 4 / (d : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [htr1]) (le_of_lt hd_pos)
    linarith only [hgam_ub, h1]
  have hgam_u0 : g ≤ 1 / (xVal d (m + 1) θ₀ - 1) := by
    have h1 := gap1Gam_le_tr_div_u0_sub_one hm1 hm3 hr1 hr0 he hr1e hgt
    have htr1 : (r1 : ℝ) / (b : ℝ) ≤ 1 := (div_le_one (by linarith only [hb3r])).mpr (Nat.cast_le.mpr hr1)
    have hu0 := gap1_u0_gt_five_thirds hm1 hm3 hr1 hr0 he hgt
    exact le_trans h1 (div_le_div_of_nonneg_right htr1 (by linarith only [hu0]))
  have hu0_t0 : xVal d (m + 1) θ₀ - 1 = ((d : ℝ) - 2) - ((b : ℝ) - 2) * t0 := by
    rw [xVal_eq_sub_one_sub (by omega)]
    have h1 : ((d - (m + 1) - 1 : ℕ) : ℝ) = (b : ℝ) - 2 := by
      have hn : d - (m + 1) - 1 = b - 2 := by dsimp only [b]; omega
      rw [hn, Nat.cast_sub (by omega : 2 ≤ b)]; norm_num
    rw [h1]; dsimp only [t0]; ring
  have ht0_ub : t0 ≤ ((d : ℝ) - 1) / ((b : ℝ) - 1) := by
    have hbase := gap1Theta0_base_nonneg (r1 := r1) (r0 := r0) (e := e) hm3
    rw [xVal_eq_sub_one_sub (by omega)] at hbase
    have h1 : ((d - m - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
      dsimp only [b]; rw [Nat.cast_sub (by omega : 1 ≤ d - m)]; norm_num
    rw [h1] at hbase
    rw [le_div_iff₀ hb1_pos]; dsimp only [t0]; linarith only [hbase]
  have hbm1_cast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ b)]; norm_num
  refine le_min ?_ ?_
  ·
    by_cases hp : 2 * δmax ≤ t0
    ·
      have hδ_act : gap1DeltaAct d b t0 = δmax := min_eq_right (by linarith only [hp, hδmax_pos])
      have hZub1 : gap1ZubOf d b 3 t0 = 1 := by
        unfold gap1ZubOf; rw [hδ_act, if_neg (by norm_num; linarith only [hp])]
      unfold gap1Br1; rw [hZub1]; norm_num
      have h4d_half : 4 / (d : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hd_pos (by norm_num)]; linarith only [hd8r]
      have hck_le : gap1Cof b 3 g ≤ 9 / 10 := by
        have h := (gap1C_bounds (k := d - 3) hm3 (by omega) (by omega)
          (gap1Gam_nonneg hm1 hm3 hr1 hr0 he hr1e hgt) (by linarith only [hgam_4d, h4d_half])).2
        unfold gap1C gap1S at h; unfold gap1Cof
        rw [show d - (d - 3) - 1 = 2 by omega] at h; exact h
      linarith only [hck_le]
    ·
      have hlt2 : t0 < 2 * δmax := lt_of_not_ge hp
      refine le_trans ?_ (gap1Br1_antitone_g hb3 le_rfl hb3 hgam_4d)
      by_cases hreg1 : t0 ≤ δmax
      ·
        have hδ_act : gap1DeltaAct d b t0 = t0 := min_eq_left hreg1
        have hlt_p : t0 < 2 * gap1DeltaAct d b t0 ∨ t0 = 0 := by
          rw [hδ_act]; rcases eq_or_lt_of_le ht0_nn with h0 | hpos
          · exact Or.inr h0.symm
          · exact Or.inl (by linarith only [hpos])
        rcases hlt_p with hlt_p | ht0_0
        · have hxw3 : gap1XkW d b 3 t0 = (d : ℝ) - 1 := by unfold gap1XkW; rw [hδ_act]; ring
          have hxw2 : gap1Xk1W d b 3 t0 = (d : ℝ) - 1 := by unfold gap1Xk1W; rw [hδ_act]; ring
          have hZub : gap1ZubOf d b 3 t0 = ((d : ℝ) - 1) ^ 2 / ((d : ℝ) - 2) ^ 2 := by
            unfold gap1ZubOf; norm_num; rw [if_pos hlt_p, hxw3, hxw2, show (d : ℝ) - 1 - 1 = (d : ℝ) - 2 by ring,
              div_mul_div_comm, sq, sq]
          have hbr1_eq : gap1Br1 d b 3 t0 (4 / (d : ℝ)) =
              (1 - gap1Cof b 3 (4 / (d : ℝ))) - (2 * t0 / ((d : ℝ) - 1)) * (((d : ℝ) - 1) ^ 2 / ((d : ℝ) - 2) ^ 2 - 1) := by
            unfold gap1Br1 gap1PVal; rw [hZub, hxw3, hδ_act]; norm_num; ring
          change 0 ≤ gap1Br1 d b 3 t0 (4 / (d : ℝ))
          rw [hbr1_eq]
          have hZub_ge1 : 0 ≤ ((d : ℝ) - 1) ^ 2 / ((d : ℝ) - 2) ^ 2 - 1 := by
            have : ((d : ℝ) - 1) ^ 2 / ((d : ℝ) - 2) ^ 2 - 1 = (2 * (d : ℝ) - 3) / ((d : ℝ) - 2) ^ 2 := by
              field_simp [ne_of_gt hdm2_pos]; ring
            have h2d3 : 0 ≤ 2 * (d : ℝ) - 3 := by linarith only [hd8r]
            rw [this]; positivity
          have hmono : (2 * t0 / ((d : ℝ) - 1)) * (((d : ℝ) - 1) ^ 2 / ((d : ℝ) - 2) ^ 2 - 1) ≤
              (2 * δmax / ((d : ℝ) - 1)) * (((d : ℝ) - 1) ^ 2 / ((d : ℝ) - 2) ^ 2 - 1) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [hreg1]) (le_of_lt hdm1_pos)) hZub_ge1
          suffices hend : 0 ≤ (1 - gap1Cof b 3 (4 / (d : ℝ))) -
              (2 * δmax / ((d : ℝ) - 1)) * (((d : ℝ) - 1) ^ 2 / ((d : ℝ) - 2) ^ 2 - 1) by linarith only [hmono, hend]
          have hpos_num := kd3_br1_regI_pos hd8 hb3 hb_le
          dsimp only at hpos_num
          unfold gap1Cof gap1F; rw [hbm1_cast, show ((3 - 1 : ℕ) : ℝ) = 2 by norm_num]
          have hrew : (1 - (4 / (d : ℝ) + (9 / 10 - 4 / (d : ℝ)) * (1 - 3 / 10 * (2 / ((b : ℝ) - 1)) -
                7 / 10 * (2 / ((b : ℝ) - 1)) ^ 3)) -
              2 * δmax / ((d : ℝ) - 1) * (((d : ℝ) - 1) ^ 2 / ((d : ℝ) - 2) ^ 2 - 1)) =
            ((10 * (d : ℝ) * ((b : ℝ) - 1) ^ 3 + (9 * (d : ℝ) - 40) * (6 * ((b : ℝ) - 1) ^ 2 + 56)) *
              (b : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) -
              200 * (d : ℝ) * ((b : ℝ) - 1) ^ 2 * (2 * (d : ℝ) - 3)) /
            (100 * (d : ℝ) * (b : ℝ) * ((b : ℝ) - 1) ^ 3 * ((d : ℝ) - 1) * ((d : ℝ) - 2)) := by
            dsimp only [δmax]
            field_simp [ne_of_gt hd_pos, ne_of_gt hb1_pos, ne_of_gt hB1_pos, ne_of_gt hdm1_pos, ne_of_gt hdm2_pos]
            ring
          rw [hrew]; exact div_nonneg hpos_num (by positivity)
        ·
          change 0 ≤ gap1Br1 d b 3 t0 (4 / (d : ℝ))
          have h0d : gap1DeltaAct d b 0 = 0 := min_eq_left (le_of_lt hδmax_pos)
          rw [ht0_0]; unfold gap1Br1 gap1PVal; rw [h0d]
          simp only [mul_zero, sub_self, zero_div, sub_zero, one_mul, zero_mul, zero_add]
          unfold gap1Cof gap1F; rw [hbm1_cast]; norm_num
          have hs_mem : (2 : ℝ) / ((b : ℝ) - 1) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one hb1_pos).mpr (by linarith only [hb3r])⟩
          have hf := gap1F_nonneg_le_one hs_mem.1 hs_mem.2
          unfold gap1F at hf
          have h4d : 4 / (d : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hd_pos (by norm_num)]; linarith only [hd8r]
          nlinarith only [hf.1, hf.2, h4d]
      ·
        have hδ_le : δmax ≤ t0 := le_of_lt (not_le.mp hreg1)
        have hδ_act : gap1DeltaAct d b t0 = δmax := min_eq_right hδ_le
        obtain ⟨τ, hτ0, hτ1, hτ_eq⟩ := exists_tau_of_Icc hδ_le (le_of_lt hlt2)
        have ht0_τ : t0 = δmax * (1 + τ) := by linarith only [hτ_eq]
        have hlt_p : t0 < 2 * gap1DeltaAct d b t0 := by rw [hδ_act]; exact hlt2
        have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith only [hb3r]
        set bm1 : ℝ := (b : ℝ) - 1
        set B1 : ℝ := (b : ℝ) * bm1
        set dm1 : ℝ := (d : ℝ) - 1
        set dm2 : ℝ := (d : ℝ) - 2
        set X0 : ℝ := B1 * dm1 - 2 * dm2 * τ
        set X0m : ℝ := B1 * dm2 - 2 * dm2 * τ
        set X1m : ℝ := B1 * dm2 - dm2 * τ
        have hB1_ge6 : (6 : ℝ) ≤ B1 := by dsimp only [B1, bm1]; nlinarith only [hb3r]
        have hX0m_pos : 0 < X0m := by dsimp only [X0m]; nlinarith only [hB1_ge6, hdm2_pos, hτ1]
        have hX1m_pos : 0 < X1m := by dsimp only [X1m]; nlinarith only [hB1_ge6, hdm2_pos, hτ1]
        have hX0_pos : 0 < X0 := by dsimp only [X0, X0m, dm1, dm2]; linarith only [hX0m_pos, hB1_pos]
        have hxw3_eq : gap1XkW d b 3 t0 = X0 / B1 := by
          unfold gap1XkW; rw [hδ_act, ht0_τ]; norm_num
          have hbm1_ne : (b : ℝ) - 1 ≠ 0 := by linarith only [hb3r]
          dsimp only [X0, δmax, B1, bm1, dm1, dm2]; field_simp [ne_of_gt hb_pos, hbm1_ne]; ring
        have hxw2_eq : gap1Xk1W d b 3 t0 = (B1 * dm1 - dm2 * τ) / B1 := by
          unfold gap1Xk1W; rw [hδ_act, ht0_τ]; norm_num
          have hbm1_ne : (b : ℝ) - 1 ≠ 0 := by linarith only [hb3r]
          dsimp only [δmax, B1, bm1, dm1, dm2]; field_simp [ne_of_gt hb_pos, hbm1_ne]; ring
        have hpos_num := kd3_br1_regII_pos hd8 hb3 hb_le hτ0 hτ1
        dsimp only at hpos_num
        change 0 ≤ gap1Br1 d b 3 t0 (4 / (d : ℝ))
        unfold gap1Br1 gap1PVal gap1ZubOf gap1Cof gap1F
        rw [show ((3 - 1 : ℕ) : ℝ) = 2 by norm_num, show ((3 - 3 : ℕ) : ℝ) = 0 by norm_num]
        rw [if_pos hlt_p, hxw3_eq, hxw2_eq, hδ_act, ht0_τ, hbm1_cast]
        have hrew : (1 - (1 - 2 * (δmax * (1 + τ) - 2 * δmax) / (X0 / B1))) *
              ((X0 / B1 / (X0 / B1 - 1)) * ((B1 * dm1 - dm2 * τ) / B1 / ((B1 * dm1 - dm2 * τ) / B1 - 1))) +
            (1 - 2 * (δmax * (1 + τ) - 2 * δmax) / (X0 / B1)) * (1 - 3 * 0 / (b : ℝ) ^ 2) -
            (4 / (d : ℝ) + (9 / 10 - 4 / (d : ℝ)) * (1 - 3 / 10 * (2 / bm1) - 7 / 10 * (2 / bm1) ^ 3)) =
          ((10 * (d : ℝ) * bm1 ^ 3 + (9 * (d : ℝ) - 40) * (6 * bm1 ^ 2 + 56)) * (X0 * (X0m * X1m)) -
            200 * (d : ℝ) * bm1 ^ 3 * dm2 * B1 * ((1 - τ) * (B1 * (2 * dm1 - 1) - 3 * dm2 * τ))) /
          (100 * (d : ℝ) * bm1 ^ 3 * X0 * X0m * X1m) := by
          have hX0_sub : X0 / B1 - 1 = X0m / B1 := by
            dsimp only [X0, X0m, dm1, dm2]; field_simp [ne_of_gt hB1_pos]; ring
          have hX1_sub : (B1 * dm1 - dm2 * τ) / B1 - 1 = X1m / B1 := by
            dsimp only [X1m, dm1, dm2]; field_simp [ne_of_gt hB1_pos]; ring
          rw [hX0_sub, hX1_sub]
          have hδ_s : δmax * (1 + τ) - 2 * δmax = -(dm2 * (1 - τ) / B1) := by
            dsimp only [δmax, B1, bm1, dm2]; field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]; ring
          have hX1_eq : B1 * dm1 - dm2 * τ = X1m + B1 := by dsimp only [X1m, dm1, dm2]; ring
          have hX0_eq : X0 = X0m + B1 := by dsimp only [X0, X0m, dm1, dm2]; ring
          have hX01 : X0 * (X1m + B1) - X0m * X1m = B1 * (B1 * (2 * dm1 - 1) - 3 * dm2 * τ) := by
            dsimp only [X0, X0m, X1m, dm1, dm2]; ring
          rw [hδ_s, hX1_eq]
          field_simp [ne_of_gt hd_pos, ne_of_gt hb_pos, ne_of_gt hb1_pos, ne_of_gt hB1_pos,
            ne_of_gt hX0_pos, ne_of_gt hX0m_pos, ne_of_gt hX1m_pos]
          linear_combination -(200 * (d : ℝ) * bm1 ^ 3 * dm2 * (1 - τ) * X0 * B1 * hX01)
        rw [hrew]; exact div_nonneg hpos_num (by positivity)
  ·
    refine mul_nonneg (by norm_num) ?_
    by_cases hp : 2 * δmax ≤ t0
    ·
      have hδ_le : δmax ≤ t0 := by linarith only [hp, hδmax_pos]
      by_cases hb6 : 6 ≤ b
      ·
        by_cases h4 : t0 ≤ 4 * δmax
        ·
          have hgam_3d : g ≤ 3 / (d : ℝ) := by
            refine le_trans hgam_u0 ?_
            rw [hu0_t0]
            have hb6r : (6 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb6
            have hfrac : 4 * ((b : ℝ) - 2) / ((b : ℝ) * ((b : ℝ) - 1)) ≤ 8 / 15 := by
              rw [div_le_div_iff₀ hB1_pos (by norm_num)]
              have : 8 * (b : ℝ) * ((b : ℝ) - 1) - 15 * (4 * ((b : ℝ) - 2)) =
                  8 * ((b : ℝ) - 6) ^ 2 + 28 * ((b : ℝ) - 6) + 0 := by ring
              nlinarith only [this, hb6r]
            have hu_lb : (7 / 15 : ℝ) * ((d : ℝ) - 2) ≤ ((d : ℝ) - 2) - ((b : ℝ) - 2) * t0 := by
              have h1 : ((b : ℝ) - 2) * t0 ≤ ((b : ℝ) - 2) * (4 * δmax) :=
                mul_le_mul_of_nonneg_left h4 (by linarith only [hb3r])
              have h2 : ((b : ℝ) - 2) * (4 * δmax) =
                  (4 * ((b : ℝ) - 2) / ((b : ℝ) * ((b : ℝ) - 1))) * ((d : ℝ) - 2) := by
                dsimp only [δmax]; ring
              have h3 : (4 * ((b : ℝ) - 2) / ((b : ℝ) * ((b : ℝ) - 1))) * ((d : ℝ) - 2) ≤ (8 / 15 : ℝ) * ((d : ℝ) - 2) :=
                mul_le_mul_of_nonneg_right hfrac (le_of_lt hdm2_pos)
              linarith only [h1, h2, h3]
            have hu_pos : 0 < (7 / 15 : ℝ) * ((d : ℝ) - 2) := by positivity
            refine le_trans (div_le_div_of_nonneg_left zero_le_one hu_pos hu_lb) ?_
            rw [div_le_div_iff₀ hu_pos hd_pos]; linarith only [hd8r]
          refine le_trans ?_ (gap1Br2Norm_antitone_g hb3 le_rfl hb3 ht0_nn hx2_pos hgam_3d)
          refine kd3_br2_le1_of_poly hd8 hb3 hδ_le hp hxw3_pos ?_
          obtain ⟨τ, hτ0, hτ1, hτ_eq⟩ := exists_tau_of_Icc hp h4
          have hT0_eq : (b : ℝ) * ((b : ℝ) - 1) * t0 = 2 * ((d : ℝ) - 2) + τ * (4 * ((d : ℝ) - 2) - 2 * ((d : ℝ) - 2)) := by
            rw [hτ_eq]; dsimp only [δmax]; field_simp [ne_of_gt hB1_pos]
          by_cases hb7 : 7 ≤ b
          · let v : ℝ := ((b - 7 : ℕ) : ℝ); let q : ℝ := ((d - b - 1 : ℕ) : ℝ)
            have hb_v : (b : ℝ) = v + 7 := by
              dsimp only [v]; have h : b = b - 7 + 7 := by omega
              exact_mod_cast h
            have hd_vq : (d : ℝ) = v + 8 + q := by
              dsimp only [v, q]; have h : d = (b - 7) + 8 + (d - b - 1) := by omega
              exact_mod_cast h
            have hcert := E4.eval_bernT_nonneg kd3_br2_le1_ge7_a hτ0 hτ1 (Nat.cast_nonneg (d - b - 1)) le_rfl (Nat.cast_nonneg (b - 7))
            simp only [kd3Br2Le1PieceE4, E4.eval_lift, E4.eval_lin, E4.eval_add, E4.eval_sub, E4.eval_mul, E4.eval_scale,
              E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_v, E3.eval_q, Int.cast_ofNat, Int.cast_one] at hcert
            rw [← hb_v, ← hd_vq] at hcert; dsimp only; rw [hT0_eq]
            convert hcert using 1; ring
          · have hb6e : b = 6 := by omega
            have hbr : (b : ℝ) = 6 := by exact_mod_cast hb6e
            let q : ℝ := ((d - 8 : ℕ) : ℝ)
            have hd_q : (d : ℝ) = q + 8 := by
              dsimp only [q]; have h : d = d - 8 + 8 := by omega
              exact_mod_cast h
            have hcert := E4.eval_bernT_nonneg kd3_br2_le1_b6_a hτ0 hτ1 (Nat.cast_nonneg (d - 8)) le_rfl le_rfl
            simp only [kd3Br2Le1PieceE4, E4.eval_lift, E4.eval_lin, E4.eval_add, E4.eval_sub, E4.eval_mul, E4.eval_scale,
              E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_q, Int.cast_ofNat, Int.cast_one] at hcert
            rw [← hd_q] at hcert; dsimp only; rw [hT0_eq, hbr]
            convert hcert using 1; ring
        ·
          have h4_le : 4 * δmax ≤ t0 := le_of_lt (not_le.mp h4)
          refine le_trans ?_ (gap1Br2Norm_antitone_g hb3 le_rfl hb3 ht0_nn hx2_pos hgam_4d)
          refine kd3_br2_le1_of_poly hd8 hb3 hδ_le hp hxw3_pos ?_
          obtain ⟨τ, hτ0, hτ1, hτ_eq⟩ := exists_tau_of_Icc h4_le ht0_ub
          have hT0_eq : (b : ℝ) * ((b : ℝ) - 1) * t0 =
              4 * ((d : ℝ) - 2) + τ * ((b : ℝ) * ((d : ℝ) - 1) - 4 * ((d : ℝ) - 2)) := by
            rw [hτ_eq]; dsimp only [δmax]; field_simp [ne_of_gt hB1_pos]
          by_cases hb7 : 7 ≤ b
          · let v : ℝ := ((b - 7 : ℕ) : ℝ); let q : ℝ := ((d - b - 1 : ℕ) : ℝ)
            have hb_v : (b : ℝ) = v + 7 := by
              dsimp only [v]; have h : b = b - 7 + 7 := by omega
              exact_mod_cast h
            have hd_vq : (d : ℝ) = v + 8 + q := by
              dsimp only [v, q]; have h : d = (b - 7) + 8 + (d - b - 1) := by omega
              exact_mod_cast h
            have hcert := E4.eval_bernT_nonneg kd3_br2_le1_ge7_b hτ0 hτ1 (Nat.cast_nonneg (d - b - 1)) le_rfl (Nat.cast_nonneg (b - 7))
            simp only [kd3Br2Le1PieceE4, E4.eval_lift, E4.eval_lin, E4.eval_add, E4.eval_sub, E4.eval_mul, E4.eval_scale,
              E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_v, E3.eval_q, Int.cast_ofNat, Int.cast_one] at hcert
            rw [← hb_v, ← hd_vq] at hcert; dsimp only; rw [hT0_eq]
            convert hcert using 1; ring
          · have hb6e : b = 6 := by omega
            have hbr : (b : ℝ) = 6 := by exact_mod_cast hb6e
            let q : ℝ := ((d - 8 : ℕ) : ℝ)
            have hd_q : (d : ℝ) = q + 8 := by
              dsimp only [q]; have h : d = d - 8 + 8 := by omega
              exact_mod_cast h
            have hcert := E4.eval_bernT_nonneg kd3_br2_le1_b6_b hτ0 hτ1 (Nat.cast_nonneg (d - 8)) le_rfl le_rfl
            simp only [kd3Br2Le1PieceE4, E4.eval_lift, E4.eval_lin, E4.eval_add, E4.eval_sub, E4.eval_mul, E4.eval_scale,
              E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_q, Int.cast_ofNat, Int.cast_one] at hcert
            rw [← hd_q] at hcert; dsimp only; rw [hT0_eq, hbr]
            convert hcert using 1; ring
      ·
        have hb345 : b = 3 ∨ b = 4 ∨ b = 5 := by omega
        have hmem : (b : ℤ) ∈ ([3, 4, 5] : List ℤ) := by
          rcases hb345 with h | h | h <;> simp [h]
        let q : ℝ := ((d - 8 : ℕ) : ℝ)
        have hd_q : (d : ℝ) = q + 8 := by
          dsimp only [q]; have h : d = d - 8 + 8 := by omega
          exact_mod_cast h
        by_cases h3 : t0 ≤ 3 * δmax
        ·
          have hgam_3d : g ≤ 3 / (d : ℝ) := by
            refine le_trans hgam_u0 ?_
            rw [hu0_t0]
            have hfrac : 3 * ((b : ℝ) - 2) / ((b : ℝ) * ((b : ℝ) - 1)) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ hB1_pos (by norm_num)]
              rcases hb345 with h | h | h
              · rw [show (b : ℝ) = 3 by exact_mod_cast h]; norm_num
              · rw [show (b : ℝ) = 4 by exact_mod_cast h]; norm_num
              · rw [show (b : ℝ) = 5 by exact_mod_cast h]; norm_num
            have hu_lb : (1 / 2 : ℝ) * ((d : ℝ) - 2) ≤ ((d : ℝ) - 2) - ((b : ℝ) - 2) * t0 := by
              have h1 : ((b : ℝ) - 2) * t0 ≤ ((b : ℝ) - 2) * (3 * δmax) :=
                mul_le_mul_of_nonneg_left h3 (by linarith only [hb3r])
              have h2 : ((b : ℝ) - 2) * (3 * δmax) =
                  (3 * ((b : ℝ) - 2) / ((b : ℝ) * ((b : ℝ) - 1))) * ((d : ℝ) - 2) := by dsimp only [δmax]; ring
              have h3' := mul_le_mul_of_nonneg_right hfrac (le_of_lt hdm2_pos)
              linarith only [h1, h2, h3']
            have hu_pos : 0 < (1 / 2 : ℝ) * ((d : ℝ) - 2) := by positivity
            refine le_trans (div_le_div_of_nonneg_left zero_le_one hu_pos hu_lb) ?_
            rw [div_le_div_iff₀ hu_pos hd_pos]; linarith only [hd8r]
          refine le_trans ?_ (gap1Br2Norm_antitone_g hb3 le_rfl hb3 ht0_nn hx2_pos hgam_3d)
          refine kd3_br2_le1_of_poly hd8 hb3 hδ_le hp hxw3_pos ?_
          obtain ⟨τ, hτ0, hτ1, hτ_eq⟩ := exists_tau_of_Icc hp h3
          have hT0_eq : (b : ℝ) * ((b : ℝ) - 1) * t0 = 2 * ((d : ℝ) - 2) + τ * (3 * ((d : ℝ) - 2) - 2 * ((d : ℝ) - 2)) := by
            rw [hτ_eq]; dsimp only [δmax]; field_simp [ne_of_gt hB1_pos]
          have hok := List.all_eq_true.mp kd3_br2_le1_b345_a (b : ℤ) hmem
          have hcert := E4.eval_bernT_nonneg hok hτ0 hτ1 (Nat.cast_nonneg (d - 8)) le_rfl le_rfl
          simp only [kd3Br2Le1PieceE4, E4.eval_lift, E4.eval_lin, E4.eval_add, E4.eval_sub, E4.eval_mul, E4.eval_scale,
            E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_q, Int.cast_ofNat, Int.cast_one, Int.cast_natCast] at hcert
          rw [← hd_q] at hcert; dsimp only; rw [hT0_eq]
          convert hcert using 1; ring
        ·
          have h3_le : 3 * δmax ≤ t0 := le_of_lt (not_le.mp h3)
          refine le_trans ?_ (gap1Br2Norm_antitone_g hb3 le_rfl hb3 ht0_nn hx2_pos hgam_4d)
          refine kd3_br2_le1_of_poly hd8 hb3 hδ_le hp hxw3_pos ?_
          obtain ⟨τ, hτ0, hτ1, hτ_eq⟩ := exists_tau_of_Icc h3_le ht0_ub
          have hT0_eq : (b : ℝ) * ((b : ℝ) - 1) * t0 =
              3 * ((d : ℝ) - 2) + τ * ((b : ℝ) * ((d : ℝ) - 1) - 3 * ((d : ℝ) - 2)) := by
            rw [hτ_eq]; dsimp only [δmax]; field_simp [ne_of_gt hB1_pos]
          have hok := List.all_eq_true.mp kd3_br2_le1_b345_b (b : ℤ) hmem
          have hcert := E4.eval_bernT_nonneg hok hτ0 hτ1 (Nat.cast_nonneg (d - 8)) le_rfl le_rfl
          simp only [kd3Br2Le1PieceE4, E4.eval_lift, E4.eval_lin, E4.eval_add, E4.eval_sub, E4.eval_mul, E4.eval_scale,
            E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_q, Int.cast_ofNat, Int.cast_one, Int.cast_natCast] at hcert
          rw [← hd_q] at hcert; dsimp only; rw [hT0_eq]
          convert hcert using 1; ring
    ·
      have hlt2 : t0 < 2 * δmax := lt_of_not_ge hp
      have hgam_2d : g ≤ 2 / (d : ℝ) := by
        refine le_trans hgam_u0 ?_
        rw [hu0_t0]
        have hfrac : 2 * ((b : ℝ) - 2) / ((b : ℝ) * ((b : ℝ) - 1)) ≤ 1 / 3 := by
          rw [div_le_div_iff₀ hB1_pos (by norm_num)]
          have : (b : ℝ) * ((b : ℝ) - 1) - 6 * ((b : ℝ) - 2) = ((b : ℝ) - 3) * ((b : ℝ) - 4) := by ring
          by_cases hb4' : 4 ≤ b
          · have hb4r : (4 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb4'
            nlinarith only [this, hb4r]
          · have hb3e : b = 3 := by omega
            have hbr : (b : ℝ) = 3 := by exact_mod_cast hb3e
            rw [hbr]; norm_num
        have hu_lb : (2 / 3 : ℝ) * ((d : ℝ) - 2) ≤ ((d : ℝ) - 2) - ((b : ℝ) - 2) * t0 := by
          have h1 : ((b : ℝ) - 2) * t0 ≤ ((b : ℝ) - 2) * (2 * δmax) :=
            mul_le_mul_of_nonneg_left (le_of_lt hlt2) (by linarith only [hb3r])
          have h2 : ((b : ℝ) - 2) * (2 * δmax) =
              (2 * ((b : ℝ) - 2) / ((b : ℝ) * ((b : ℝ) - 1))) * ((d : ℝ) - 2) := by dsimp only [δmax]; ring
          have h3 := mul_le_mul_of_nonneg_right hfrac (le_of_lt hdm2_pos)
          linarith only [h1, h2, h3]
        have hu_pos : 0 < (2 / 3 : ℝ) * ((d : ℝ) - 2) := by positivity
        refine le_trans (div_le_div_of_nonneg_left zero_le_one hu_pos hu_lb) ?_
        rw [div_le_div_iff₀ hu_pos hd_pos]; linarith only [hd8r]
      refine le_trans ?_ (gap1Br2Norm_antitone_g hb3 le_rfl hb3 ht0_nn hx2_pos hgam_2d)
      by_cases hreg1 : t0 ≤ δmax
      ·
        have hδ_act : gap1DeltaAct d b t0 = t0 := min_eq_left hreg1
        have hxw3 : gap1XkW d b 3 t0 = (d : ℝ) - 1 := by unfold gap1XkW; rw [hδ_act]; ring
        have hxw2 : gap1Xk1W d b 3 t0 = (d : ℝ) - 1 := by unfold gap1Xk1W; rw [hδ_act]; ring
        have hx2_eq : gap1Xk20 d 3 t0 = (d : ℝ) - 1 := by unfold gap1Xk20; simp
        have hterm_ge : - (δmax * (((d : ℝ) - 1) / ((d : ℝ) - 2) ^ 2)) ≤
            ((t0 - 2 * gap1DeltaAct d b t0) / gap1XkW d b 3 t0) * gap1ZubOf d b 3 t0 := by
          rw [hxw3, hδ_act]
          rcases eq_or_lt_of_le ht0_nn with h0 | hpos
          · have ht0_0 : t0 = 0 := h0.symm
            rw [ht0_0]; simp; positivity
          · have hlt_p : t0 < 2 * t0 := by linarith only [hpos]
            unfold gap1ZubOf; norm_num; rw [if_pos (by rw [hδ_act]; exact hlt_p), hxw3, hxw2]
            have heq : (t0 - 2 * t0) / ((d : ℝ) - 1) * (((d : ℝ) - 1) / ((d : ℝ) - 1 - 1) * (((d : ℝ) - 1) / ((d : ℝ) - 1 - 1))) =
                -(t0 * (((d : ℝ) - 1) / ((d : ℝ) - 2) ^ 2)) := by
              rw [show (d : ℝ) - 1 - 1 = (d : ℝ) - 2 by ring]
              field_simp [ne_of_gt hdm1_pos, ne_of_gt hdm2_pos]; ring
            rw [heq]
            have hmul := mul_le_mul_of_nonneg_right hreg1 (by positivity : 0 ≤ ((d : ℝ) - 1) / ((d : ℝ) - 2) ^ 2)
            linarith only [hmul]
        have hc1_nn : 0 ≤ gap1Cof b 2 (2 / (d : ℝ)) := by
          unfold gap1Cof
          have hs_mem : (1 : ℝ) / ((b : ℝ) - 1) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one hb1_pos).mpr (by linarith only [hb3r])⟩
          have hf := (gap1F_nonneg_le_one hs_mem.1 hs_mem.2).1
          have h2d : 2 / (d : ℝ) ≤ 9 / 10 := by rw [div_le_div_iff₀ hd_pos (by norm_num)]; linarith only [hd8r]
          have h2d0 : 0 ≤ 2 / (d : ℝ) := by positivity
          rw [hbm1_cast, show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num]; nlinarith only [hf, h2d, h2d0]
        have hterm2_ge : - (δmax / ((d : ℝ) - 1)) * gap1Cof b 2 (2 / (d : ℝ)) ≤
            - (t0 / gap1Xk20 d 3 t0) * gap1Cof b 2 (2 / (d : ℝ)) := by
          rw [hx2_eq]
          have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hreg1 (le_of_lt hdm1_pos)) hc1_nn
          linarith only [this]
        have hpos_num := kd3_br2_gt1_regI_pos hd8 hb3 hb_le
        dsimp only at hpos_num
        change 0 ≤ gap1Br2Norm d b 3 t0 (2 / (d : ℝ))
        unfold gap1Br2Norm
        suffices hend : 0 ≤ (gap1Cof b 2 (2 / (d : ℝ)) - gap1Cof b 3 (2 / (d : ℝ))) -
            δmax * (((d : ℝ) - 1) / ((d : ℝ) - 2) ^ 2) - (δmax / ((d : ℝ) - 1)) * gap1Cof b 2 (2 / (d : ℝ)) by
          rw [show ((3 - 1 : ℕ) : ℝ) = 2 by norm_num, show (3 - 1 : ℕ) = 2 by omega]
          linarith only [hterm_ge, hterm2_ge, hend]
        unfold gap1Cof gap1F; rw [hbm1_cast, show ((3 - 1 : ℕ) : ℝ) = 2 by norm_num, show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num]
        set bm1 : ℝ := (b : ℝ) - 1
        set B1 : ℝ := (b : ℝ) * bm1
        have hrew : ((2 / (d : ℝ) + (9 / 10 - 2 / (d : ℝ)) * (1 - 3 / 10 * (1 / bm1) - 7 / 10 * (1 / bm1) ^ 3) -
              (2 / (d : ℝ) + (9 / 10 - 2 / (d : ℝ)) * (1 - 3 / 10 * (2 / bm1) - 7 / 10 * (2 / bm1) ^ 3))) -
            δmax * (((d : ℝ) - 1) / ((d : ℝ) - 2) ^ 2) -
            δmax / ((d : ℝ) - 1) * (2 / (d : ℝ) + (9 / 10 - 2 / (d : ℝ)) * (1 - 3 / 10 * (1 / bm1) - 7 / 10 * (1 / bm1) ^ 3))) =
          ((9 * (d : ℝ) - 20) * (3 * bm1 ^ 2 + 49) * B1 * ((d : ℝ) - 1) * ((d : ℝ) - 2) -
            100 * (d : ℝ) * bm1 ^ 3 * ((d : ℝ) - 1) ^ 2 -
            (200 * bm1 ^ 3 + (9 * (d : ℝ) - 20) * (10 * bm1 ^ 3 - 3 * bm1 ^ 2 - 7)) * ((d : ℝ) - 2) ^ 2) /
          (100 * (d : ℝ) * bm1 ^ 3 * B1 * ((d : ℝ) - 1) * ((d : ℝ) - 2)) := by
          have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith only [hb3r]
          have hbm1_ne : (b : ℝ) - 1 ≠ 0 := by linarith only [hb3r]
          dsimp only [δmax, B1, bm1]
          field_simp [ne_of_gt hd_pos, ne_of_gt hb_pos, hbm1_ne, ne_of_gt hdm1_pos, ne_of_gt hdm2_pos]
          ring
        rw [hrew]; exact div_nonneg hpos_num (by positivity)
      ·
        have hδ_le : δmax ≤ t0 := le_of_lt (not_le.mp hreg1)
        have hδ_act : gap1DeltaAct d b t0 = δmax := min_eq_right hδ_le
        obtain ⟨τ, hτ0, hτ1, hτ_eq⟩ := exists_tau_of_Icc hδ_le (le_of_lt hlt2)
        have ht0_τ : t0 = δmax * (1 + τ) := by linarith only [hτ_eq]
        have hlt_p : t0 < 2 * gap1DeltaAct d b t0 := by rw [hδ_act]; exact hlt2
        have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith only [hb3r]
        have hbm1_ne : (b : ℝ) - 1 ≠ 0 := by linarith only [hb3r]
        set bm1 : ℝ := (b : ℝ) - 1
        set B1 : ℝ := (b : ℝ) * bm1
        set dm1 : ℝ := (d : ℝ) - 1
        set dm2 : ℝ := (d : ℝ) - 2
        set X0 : ℝ := B1 * dm1 - 2 * dm2 * τ
        set X0m : ℝ := B1 * dm2 - 2 * dm2 * τ
        set X1 : ℝ := B1 * dm1 - dm2 * τ
        set X1m : ℝ := B1 * dm2 - dm2 * τ
        have hB1_ge6 : (6 : ℝ) ≤ B1 := by dsimp only [B1, bm1]; nlinarith only [hb3r]
        have hX0m_pos : 0 < X0m := by dsimp only [X0m]; nlinarith only [hB1_ge6, hdm2_pos, hτ1]
        have hX1m_pos : 0 < X1m := by dsimp only [X1m]; nlinarith only [hB1_ge6, hdm2_pos, hτ1]
        have hX0_pos : 0 < X0 := by dsimp only [X0, X0m, dm1, dm2]; linarith only [hX0m_pos, hB1_pos]
        have hδ_eq : δmax = dm2 / B1 := rfl
        have hxw3_eq : gap1XkW d b 3 t0 = X0 / B1 := by
          unfold gap1XkW; rw [hδ_act, ht0_τ, hδ_eq]; norm_num
          field_simp [ne_of_gt hB1_pos]; dsimp only [X0, dm1, dm2]; ring
        have hxw2_eq : gap1Xk1W d b 3 t0 = X1 / B1 := by
          unfold gap1Xk1W; rw [hδ_act, ht0_τ, hδ_eq]; norm_num
          field_simp [ne_of_gt hB1_pos]; dsimp only [X1, dm1, dm2]; ring
        have hx2_eq : gap1Xk20 d 3 t0 = dm1 := by unfold gap1Xk20; simp [dm1]
        have hpos_num := kd3_br2_gt1_regII_pos hd8 hb3 hb_le hτ0 hτ1
        dsimp only at hpos_num
        change 0 ≤ gap1Br2Norm d b 3 t0 (2 / (d : ℝ))
        unfold gap1Br2Norm gap1ZubOf gap1Cof gap1F
        rw [show ((3 - 1 : ℕ) : ℝ) = 2 by norm_num, show ((3 - 1 - 1 : ℕ) : ℝ) = 1 by norm_num]
        rw [if_pos hlt_p, hxw3_eq, hxw2_eq, hx2_eq, hδ_act, ht0_τ, hbm1_cast]
        have hX0_sub : X0 / B1 - 1 = X0m / B1 := by
          dsimp only [X0, X0m, dm1, dm2]; field_simp [ne_of_gt hB1_pos]; ring
        have hX1_sub : X1 / B1 - 1 = X1m / B1 := by
          dsimp only [X1, X1m, dm1, dm2]; field_simp [ne_of_gt hB1_pos]; ring
        rw [hX0_sub, hX1_sub, hδ_eq]
        have hstep1 : 2 / (d : ℝ) + (9 / 10 - 2 / (d : ℝ)) * (1 - 3 / 10 * (1 / bm1) - 7 / 10 * (1 / bm1) ^ 3) -
            (2 / (d : ℝ) + (9 / 10 - 2 / (d : ℝ)) * (1 - 3 / 10 * (2 / bm1) - 7 / 10 * (2 / bm1) ^ 3)) =
            (9 * (d : ℝ) - 20) * (3 * bm1 ^ 2 + 49) / (100 * (d : ℝ) * bm1 ^ 3) := by
          field_simp [ne_of_gt hd_pos, ne_of_gt hb1_pos]; ring
        have hstep2 : 2 / (d : ℝ) + (9 / 10 - 2 / (d : ℝ)) * (1 - 3 / 10 * (1 / bm1) - 7 / 10 * (1 / bm1) ^ 3) =
            (200 * bm1 ^ 3 + (9 * (d : ℝ) - 20) * (10 * bm1 ^ 3 - 3 * bm1 ^ 2 - 7)) / (100 * (d : ℝ) * bm1 ^ 3) := by
          field_simp [ne_of_gt hd_pos, ne_of_gt hb1_pos]; ring
        have hstep3 : (dm2 / B1 * (1 + τ) - 2 * (dm2 / B1)) / (X0 / B1) *
              (X0 / B1 / (X0m / B1) * (X1 / B1 / (X1m / B1))) =
            -(dm2 * ((1 - τ) * X1) / (X0m * X1m)) := by
          field_simp [ne_of_gt hB1_pos, ne_of_gt hX0_pos, ne_of_gt hX0m_pos, ne_of_gt hX1m_pos]; ring
        rw [hstep1, hstep2, hstep3]
        have hrew : (9 * (d : ℝ) - 20) * (3 * bm1 ^ 2 + 49) / (100 * (d : ℝ) * bm1 ^ 3) +
              -(dm2 * ((1 - τ) * X1) / (X0m * X1m)) -
              dm2 / B1 * (1 + τ) / dm1 *
                ((200 * bm1 ^ 3 + (9 * (d : ℝ) - 20) * (10 * bm1 ^ 3 - 3 * bm1 ^ 2 - 7)) / (100 * (d : ℝ) * bm1 ^ 3)) =
            (((9 * (d : ℝ) - 20) * (3 * bm1 ^ 2 + 49) * B1 * dm1 -
                (200 * bm1 ^ 3 + (9 * (d : ℝ) - 20) * (10 * bm1 ^ 3 - 3 * bm1 ^ 2 - 7)) * dm2 * (1 + τ)) * (X0m * X1m) -
              100 * (d : ℝ) * bm1 ^ 3 * B1 * dm1 * dm2 * ((1 - τ) * X1)) /
            (100 * (d : ℝ) * bm1 ^ 3 * B1 * dm1 * X0m * X1m) := by
          field_simp [ne_of_gt hd_pos, ne_of_gt hb1_pos, ne_of_gt hB1_pos, ne_of_gt hdm1_pos,
            ne_of_gt hX0m_pos, ne_of_gt hX1m_pos]
          ring
        rw [hrew]; exact div_nonneg hpos_num (by positivity)
end A4Kd3
section A4Gam3d
private def gam3dC0E4 (dv bv : E3) (Tlo Thi : E3) : E4 :=
  let Tv : E4 := .lin Tlo (Thi - Tlo)
  let u0m1 : E4 := .lift (bv * (dv - .c 2)) - .scale (bv - .c 2) Tv
  let u0s : E4 := .lift (bv * (dv - .c 1)) - .scale (bv - .c 2) Tv
  let a1 : E4 := .lift (bv * (dv - .c 2)) - .scale (bv - .c 3) Tv
  let a2 : E4 := .lift (.c 2 * bv * (dv - .c 2)) - .scale (bv - .c 4) Tv
  .scale (.c 3 * (bv - .c 1)) (u0m1 * (a1 * a2)) -
    .scale (.c 2 * dv * bv) (a1 * a2 + .scale (bv - .c 3) (u0s * u0m1))
private def gam3dC1E4 (dv bv : E3) (Tlo Thi : E3) : E4 :=
  let Tv : E4 := .lin Tlo (Thi - Tlo)
  let u0m1 : E4 := .lift (bv * (dv - .c 2)) - .scale (bv - .c 2) Tv
  let u0s : E4 := .lift (bv * (dv - .c 1)) - .scale (bv - .c 2) Tv
  let a1 : E4 := .lift (bv * (.c 2 * dv - .c 3)) - .scale (.c 2 * bv - .c 5) Tv
  let a2 : E4 := .lift (bv * (.c 2 * dv - .c 3)) - .scale (bv - .c 3) Tv
  .scale (.c 3 * (bv - .c 1)) (u0m1 * (a1 * a2)) -
    .scale (.c 2 * dv * bv) (a1 * a2 + .scale (.c 2 * (bv - .c 3)) (u0s * u0m1))
private theorem gam3d_m1_cert :
    p4Nonneg (p4Bern (gam3dC0E4 (.v + .c 8) (.v + .c 7) (.c 0) (.v + .c 6)).compile) = true := by decide
private theorem gam3d_m2_cert :
    p4Nonneg (p4Bern (gam3dC0E4 (.v + .c 8) (.v + .c 6) (.c 0) (.v + .c 6)).compile) = true := by decide
private theorem gam3d_m3_le1_cert :
    p4Nonneg (p4Bern (gam3dC0E4 (.v + .c 8) (.v + .c 5) (.c 0) (.v + .c 5)).compile) = true := by decide
private theorem gam3d_m3_ge1_cert :
    p4Nonneg (p4Bern (gam3dC1E4 (.v + .c 8) (.v + .c 5) (.v + .c 5) (.v + .c 6)).compile) = true := by decide
private theorem gam3d_mge4_le1_cert :
    p4Nonneg (p4Bern (gam3dC0E4 (.v + .w + .c 8) (.v + .c 4) (.c 0) (.v + .c 4)).compile) = true := by decide
private theorem gam3d_mge4_ge1_cert :
    p4Nonneg (p4Bern (gam3dC1E4 (.v + .w + .c 8) (.v + .c 4) (.v + .c 4) (.v + .w + .c 6)).compile) = true := by decide
theorem gap1_A4_gam_le_3div {d m r1 r0 e : ℕ}
    (hd8 : 8 ≤ d) (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d) (hb4 : 4 ≤ d - m)
    (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e)
    (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hgt : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e)
    (ht0_le : 1 - gap1Theta0 d m r1 r0 e ≤ ((d : ℝ) - 2) / ((d - m : ℕ) : ℝ)) :
    gap1Gam d m r1 r0 e ≤ 3 / (d : ℝ) := by
  let b : ℕ := d - m
  let θ₀ := gap1Theta0 d m r1 r0 e
  let t0 : ℝ := 1 - θ₀
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd8r : (8 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd8
  have hb4r : (4 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb4
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith only [hb4r]
  have hb1_pos : 0 < (b : ℝ) - 1 := by linarith only [hb4r]
  have hb2_pos : 0 < (b : ℝ) - 2 := by linarith only [hb4r]
  have hθ0_le1 : θ₀ ≤ 1 := gap1Theta0_le_one hm3 hr1e
  have ht0_nn : 0 ≤ t0 := sub_nonneg.mpr hθ0_le1
  by_cases hθ1 : θ₀ = 1
  · have h1 := gap1Gam_le_tr_div_u0_sub_one hm1 hm3 hr1 hr0 he hr1e hgt
    have htr1 : (r1 : ℝ) / (b : ℝ) ≤ 1 := (div_le_one hb_pos).mpr (Nat.cast_le.mpr hr1)
    have hu0 : xVal d (m + 1) θ₀ = (d : ℝ) - 1 := by rw [xVal_eq_sub_one_sub (by omega), hθ1]; ring
    have hdm2 : 0 < (d : ℝ) - 2 := by linarith only [hd8r]
    have h2 : ((r1 : ℝ) / (b : ℝ)) / (xVal d (m + 1) θ₀ - 1) ≤ 1 / ((d : ℝ) - 2) := by
      rw [hu0, show (d : ℝ) - 1 - 1 = (d : ℝ) - 2 by ring]
      exact div_le_div_of_nonneg_right htr1 (le_of_lt hdm2)
    have h3 : 1 / ((d : ℝ) - 2) ≤ 3 / (d : ℝ) := by rw [div_le_div_iff₀ hdm2 hd_pos]; linarith only [hd8r]
    dsimp only [θ₀, b] at h2; linarith only [h1, h2, h3]
  · have hθ_lt : θ₀ < 1 := lt_of_le_of_ne hθ0_le1 hθ1
    have hCS := gap1Gam_le_CS hm1 hm3 hb4 hr1 hr0 he hr1e hgt hθ_lt
    have htr1 : (r1 : ℝ) / (b : ℝ) ≤ 1 := (div_le_one hb_pos).mpr (Nat.cast_le.mpr hr1)
    have htr_nn : 0 ≤ (r1 : ℝ) / (b : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hb_pos)
    suffices hG : gap1CSG d b (xVal d (m + 1) θ₀) ≤ 3 / (d : ℝ) by
      have hG_nn : 0 ≤ gap1CSG d b (xVal d (m + 1) θ₀) := by
        have hg_nn := gap1Gam_nonneg hm1 hm3 hr1 hr0 he hr1e hgt
        by_cases hr10 : r1 = 0
        · rw [hr10] at hCS; simp at hCS
          unfold gap1CSG; dsimp only
          have hu0 := gap1_u0_gt_five_thirds hm1 hm3 hr1 hr0 he hgt
          have hs_eq : ((d : ℝ) - 1 - xVal d (m + 1) θ₀) / ((b - 2 : ℕ) : ℝ) = t0 := by
            rw [xVal_eq_sub_one_sub (by omega)]
            have h : d - (m + 1) - 1 = b - 2 := by dsimp only [b]; omega
            rw [h]; field_simp [ne_of_gt (Nat.cast_pos.mpr (by omega : 0 < b - 2) : (0 : ℝ) < ((b - 2 : ℕ) : ℝ))]
            dsimp only [t0]; ring
          have hs_pos : 0 < t0 := sub_pos.mpr hθ_lt
          have hsub_pos : 0 < t0 - max 0 ((t0 - 1) / 2) := by
            rcases le_total 0 ((t0 - 1) / 2) with h | h
            · rw [max_eq_right h]; linarith only [hs_pos]
            · rw [max_eq_left h]; linarith only [hs_pos]
          rw [hs_eq]
          have h1 : 0 < xVal d (m + 1) θ₀ - 1 + t0 - max 0 ((t0 - 1) / 2) := by linarith only [hu0, hsub_pos]
          have h2 : 0 ≤ (d : ℝ) - 1 - xVal d (m + 1) θ₀ := by
            have := congrArg (· * ((b - 2 : ℕ) : ℝ)) hs_eq
            have hne : ((b - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [div_mul_cancel₀ _ hne] at this; rw [this]; positivity
          have hu0_pos : 0 < xVal d (m + 1) θ₀ := by linarith only [hu0]
          have hu01_pos : 0 < xVal d (m + 1) θ₀ - 1 := by linarith only [hu0]
          positivity
        · have htr_pos : 0 < (r1 : ℝ) / (b : ℝ) := div_pos (Nat.cast_pos.mpr (by omega)) hb_pos
          exact nonneg_of_mul_nonneg_right (le_trans hg_nn hCS) htr_pos
      have h1 := mul_le_mul_of_nonneg_left hG htr_nn
      have h2 := mul_le_mul_of_nonneg_right htr1 (by positivity : 0 ≤ 3 / (d : ℝ))
      linarith only [hCS, h1, h2]
    let T : ℝ := (b : ℝ) * t0
    have hT_nn : 0 ≤ T := mul_nonneg (le_of_lt hb_pos) ht0_nn
    have hT_le : T ≤ (d : ℝ) - 2 := by dsimp only [T]; rwa [← le_div_iff₀' hb_pos]
    have hu0_eq : xVal d (m + 1) θ₀ = ((d : ℝ) - 1) - ((b : ℝ) - 2) * t0 := by
      rw [xVal_eq_sub_one_sub (by omega)]
      have h : ((d - (m + 1) - 1 : ℕ) : ℝ) = (b : ℝ) - 2 := by
        have hn : d - (m + 1) - 1 = b - 2 := by dsimp only [b]; omega
        rw [hn, Nat.cast_sub (by omega : 2 ≤ b)]; norm_num
      rw [h]
    have hu0_gt1 : 1 < xVal d (m + 1) θ₀ := by linarith only [gap1_u0_gt_five_thirds hm1 hm3 hr1 hr0 he hgt]
    have hs_eq : ((d : ℝ) - 1 - xVal d (m + 1) θ₀) / ((b - 2 : ℕ) : ℝ) = t0 := by
      rw [hu0_eq]
      have h : ((b - 2 : ℕ) : ℝ) = (b : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ b)]; norm_num
      rw [h]; field_simp [ne_of_gt hb2_pos]; ring
    have hb1_eq : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ b)]; norm_num
    have hb2_eq : ((b - 2 : ℕ) : ℝ) = (b : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ b)]; norm_num
    have hb3_eq : ((b - 3 : ℕ) : ℝ) = (b : ℝ) - 3 := by rw [Nat.cast_sub (by omega : 3 ≤ b)]; norm_num
    have hcrit_c0 : t0 ≤ 1 →
        0 ≤ 3 * ((b : ℝ) - 1) * (((b : ℝ) * ((d : ℝ) - 2) - ((b : ℝ) - 2) * T) *
              (((b : ℝ) * ((d : ℝ) - 2) - ((b : ℝ) - 3) * T) * (2 * (b : ℝ) * ((d : ℝ) - 2) - ((b : ℝ) - 4) * T))) -
            2 * (d : ℝ) * (b : ℝ) * ((((b : ℝ) * ((d : ℝ) - 2) - ((b : ℝ) - 3) * T) * (2 * (b : ℝ) * ((d : ℝ) - 2) - ((b : ℝ) - 4) * T)) +
              ((b : ℝ) - 3) * (((b : ℝ) * ((d : ℝ) - 1) - ((b : ℝ) - 2) * T) * ((b : ℝ) * ((d : ℝ) - 2) - ((b : ℝ) - 2) * T))) →
        gap1CSG d b (xVal d (m + 1) θ₀) ≤ 3 / (d : ℝ) := by
      intro ht1 hnum
      unfold gap1CSG; dsimp only; rw [hs_eq, max_eq_left (by linarith only [ht1]), hu0_eq, hb1_eq, hb3_eq]
      set u0m1 := (b : ℝ) * ((d : ℝ) - 2) - ((b : ℝ) - 2) * T
      set a1 := (b : ℝ) * ((d : ℝ) - 2) - ((b : ℝ) - 3) * T
      set a2 := 2 * (b : ℝ) * ((d : ℝ) - 2) - ((b : ℝ) - 4) * T
      have hu0m1_pos : 0 < u0m1 := by
        have : u0m1 = (b : ℝ) * (xVal d (m + 1) θ₀ - 1) := by dsimp only [u0m1, T]; rw [hu0_eq]; ring
        rw [this]; exact mul_pos hb_pos (by linarith only [hu0_gt1])
      have ha1_pos : 0 < a1 := by dsimp only [a1, u0m1]; linarith only [hu0m1_pos, hT_nn]
      have ha2_pos : 0 < a2 := by
        dsimp only [a2, a1]
        have hdm2_pos : 0 < (d : ℝ) - 2 := by linarith only [hd8r]
        have : 0 ≤ (b : ℝ) * ((d : ℝ) - 2) := by positivity
        nlinarith only [ha1_pos, hT_nn, this, hb4r]
      have hdiff : 3 / (d : ℝ) - 2 / ((b : ℝ) - 1) * (1 / ((d : ℝ) - 1 - ((b : ℝ) - 2) * t0 - 1) +
            ((d : ℝ) - 1 - ((b : ℝ) - 2) * t0) * ((b : ℝ) - 3) /
            (2 * ((d : ℝ) - 1 - ((b : ℝ) - 2) * t0 - 1 + t0 - 0) *
              ((d : ℝ) - 1 - ((b : ℝ) - 2) * t0 - 1 + t0 - 0 + ((d : ℝ) - 1 - ((d : ℝ) - 1 - ((b : ℝ) - 2) * t0)) / 2))) =
          (3 * ((b : ℝ) - 1) * (u0m1 * (a1 * a2)) -
            2 * (d : ℝ) * (b : ℝ) * (a1 * a2 + ((b : ℝ) - 3) * (((b : ℝ) * ((d : ℝ) - 1) - ((b : ℝ) - 2) * T) * u0m1))) /
          ((d : ℝ) * ((b : ℝ) - 1) * u0m1 * a1 * a2) := by
        have h1 : (d : ℝ) - 1 - ((b : ℝ) - 2) * t0 - 1 = u0m1 / (b : ℝ) := by
          dsimp only [u0m1, T]; field_simp [ne_of_gt hb_pos]; ring
        have h2 : (d : ℝ) - 1 - ((b : ℝ) - 2) * t0 - 1 + t0 - 0 = a1 / (b : ℝ) := by
          dsimp only [a1, T]; field_simp [ne_of_gt hb_pos]; ring
        have h3 : (d : ℝ) - 1 - ((b : ℝ) - 2) * t0 - 1 + t0 - 0 +
            ((d : ℝ) - 1 - ((d : ℝ) - 1 - ((b : ℝ) - 2) * t0)) / 2 = a2 / (2 * (b : ℝ)) := by
          dsimp only [a2, T]; field_simp [ne_of_gt hb_pos]; ring
        have h4 : (d : ℝ) - 1 - ((b : ℝ) - 2) * t0 = ((b : ℝ) * ((d : ℝ) - 1) - ((b : ℝ) - 2) * T) / (b : ℝ) := by
          dsimp only [T]; field_simp [ne_of_gt hb_pos]
        rw [h3, h2, h1, h4]
        field_simp [ne_of_gt hd_pos, ne_of_gt hb_pos, ne_of_gt hb1_pos, ne_of_gt hu0m1_pos, ne_of_gt ha1_pos, ne_of_gt ha2_pos]
      have hnn : 0 ≤ 3 / (d : ℝ) - 2 / ((b : ℝ) - 1) * (1 / ((d : ℝ) - 1 - ((b : ℝ) - 2) * t0 - 1) +
            ((d : ℝ) - 1 - ((b : ℝ) - 2) * t0) * ((b : ℝ) - 3) /
            (2 * ((d : ℝ) - 1 - ((b : ℝ) - 2) * t0 - 1 + t0 - 0) *
              ((d : ℝ) - 1 - ((b : ℝ) - 2) * t0 - 1 + t0 - 0 + ((d : ℝ) - 1 - ((d : ℝ) - 1 - ((b : ℝ) - 2) * t0)) / 2))) := by
        rw [hdiff]; exact div_nonneg hnum (by positivity)
      linarith only [hnn]
    have hcrit_c1 : 1 ≤ t0 →
        0 ≤ 3 * ((b : ℝ) - 1) * (((b : ℝ) * ((d : ℝ) - 2) - ((b : ℝ) - 2) * T) *
              (((b : ℝ) * (2 * (d : ℝ) - 3) - (2 * (b : ℝ) - 5) * T) * ((b : ℝ) * (2 * (d : ℝ) - 3) - ((b : ℝ) - 3) * T))) -
            2 * (d : ℝ) * (b : ℝ) * ((((b : ℝ) * (2 * (d : ℝ) - 3) - (2 * (b : ℝ) - 5) * T) * ((b : ℝ) * (2 * (d : ℝ) - 3) - ((b : ℝ) - 3) * T)) +
              2 * ((b : ℝ) - 3) * (((b : ℝ) * ((d : ℝ) - 1) - ((b : ℝ) - 2) * T) * ((b : ℝ) * ((d : ℝ) - 2) - ((b : ℝ) - 2) * T))) →
        gap1CSG d b (xVal d (m + 1) θ₀) ≤ 3 / (d : ℝ) := by
      intro ht1 hnum
      unfold gap1CSG; dsimp only; rw [hs_eq, max_eq_right (by linarith only [ht1]), hu0_eq, hb1_eq, hb3_eq]
      set u0m1 := (b : ℝ) * ((d : ℝ) - 2) - ((b : ℝ) - 2) * T
      set a1 := (b : ℝ) * (2 * (d : ℝ) - 3) - (2 * (b : ℝ) - 5) * T
      set a2 := (b : ℝ) * (2 * (d : ℝ) - 3) - ((b : ℝ) - 3) * T
      have hu0m1_pos : 0 < u0m1 := by
        have : u0m1 = (b : ℝ) * (xVal d (m + 1) θ₀ - 1) := by dsimp only [u0m1, T]; rw [hu0_eq]; ring
        rw [this]; exact mul_pos hb_pos (by linarith only [hu0_gt1])
      have ha1_pos : 0 < a1 := by
        have : a1 = 2 * u0m1 + (b : ℝ) + T := by dsimp only [a1, u0m1]; ring
        linarith only [this, hu0m1_pos, hb_pos, hT_nn]
      have ha2_pos : 0 < a2 := by
        have : a2 = a1 + ((b : ℝ) - 2) * T := by dsimp only [a2, a1]; ring
        have : 0 ≤ ((b : ℝ) - 2) * T := mul_nonneg (by linarith only [hb4r]) hT_nn
        linarith only [‹a2 = a1 + ((b : ℝ) - 2) * T›, ha1_pos, this]
      have hdiff : 3 / (d : ℝ) - 2 / ((b : ℝ) - 1) * (1 / ((d : ℝ) - 1 - ((b : ℝ) - 2) * t0 - 1) +
            ((d : ℝ) - 1 - ((b : ℝ) - 2) * t0) * ((b : ℝ) - 3) /
            (2 * ((d : ℝ) - 1 - ((b : ℝ) - 2) * t0 - 1 + t0 - (t0 - 1) / 2) *
              ((d : ℝ) - 1 - ((b : ℝ) - 2) * t0 - 1 + t0 - (t0 - 1) / 2 +
                ((d : ℝ) - 1 - ((d : ℝ) - 1 - ((b : ℝ) - 2) * t0)) / 2))) =
          (3 * ((b : ℝ) - 1) * (u0m1 * (a1 * a2)) -
            2 * (d : ℝ) * (b : ℝ) * (a1 * a2 + 2 * ((b : ℝ) - 3) * (((b : ℝ) * ((d : ℝ) - 1) - ((b : ℝ) - 2) * T) * u0m1))) /
          ((d : ℝ) * ((b : ℝ) - 1) * u0m1 * a1 * a2) := by
        have h1 : (d : ℝ) - 1 - ((b : ℝ) - 2) * t0 - 1 = u0m1 / (b : ℝ) := by
          dsimp only [u0m1, T]; field_simp [ne_of_gt hb_pos]; ring
        have h2 : (d : ℝ) - 1 - ((b : ℝ) - 2) * t0 - 1 + t0 - (t0 - 1) / 2 = a1 / (2 * (b : ℝ)) := by
          dsimp only [a1, T]; field_simp [ne_of_gt hb_pos]; ring
        have h3 : (d : ℝ) - 1 - ((b : ℝ) - 2) * t0 - 1 + t0 - (t0 - 1) / 2 +
            ((d : ℝ) - 1 - ((d : ℝ) - 1 - ((b : ℝ) - 2) * t0)) / 2 = a2 / (2 * (b : ℝ)) := by
          dsimp only [a2, T]; field_simp [ne_of_gt hb_pos]; ring
        have h4 : (d : ℝ) - 1 - ((b : ℝ) - 2) * t0 = ((b : ℝ) * ((d : ℝ) - 1) - ((b : ℝ) - 2) * T) / (b : ℝ) := by
          dsimp only [T]; field_simp [ne_of_gt hb_pos]
        rw [h3, h2, h1, h4]
        field_simp [ne_of_gt hd_pos, ne_of_gt hb_pos, ne_of_gt hb1_pos, ne_of_gt hu0m1_pos, ne_of_gt ha1_pos, ne_of_gt ha2_pos]
      have hnn : 0 ≤ 3 / (d : ℝ) - 2 / ((b : ℝ) - 1) * (1 / ((d : ℝ) - 1 - ((b : ℝ) - 2) * t0 - 1) +
            ((d : ℝ) - 1 - ((b : ℝ) - 2) * t0) * ((b : ℝ) - 3) /
            (2 * ((d : ℝ) - 1 - ((b : ℝ) - 2) * t0 - 1 + t0 - (t0 - 1) / 2) *
              ((d : ℝ) - 1 - ((b : ℝ) - 2) * t0 - 1 + t0 - (t0 - 1) / 2 +
                ((d : ℝ) - 1 - ((d : ℝ) - 1 - ((b : ℝ) - 2) * t0)) / 2))) := by
        rw [hdiff]; exact div_nonneg hnum (by positivity)
      linarith only [hnn]
    have heval_c0 : ∀ (ed eb eLo eHi : E3) (τ z y x : ℝ),
        ed.eval z y x = (d : ℝ) → eb.eval z y x = (b : ℝ) →
        eLo.eval z y x + τ * (eHi.eval z y x - eLo.eval z y x) = T →
        (gam3dC0E4 ed eb eLo eHi).eval τ z y x =
          3 * ((b : ℝ) - 1) * (((b : ℝ) * ((d : ℝ) - 2) - ((b : ℝ) - 2) * T) *
            (((b : ℝ) * ((d : ℝ) - 2) - ((b : ℝ) - 3) * T) * (2 * (b : ℝ) * ((d : ℝ) - 2) - ((b : ℝ) - 4) * T))) -
          2 * (d : ℝ) * (b : ℝ) * ((((b : ℝ) * ((d : ℝ) - 2) - ((b : ℝ) - 3) * T) * (2 * (b : ℝ) * ((d : ℝ) - 2) - ((b : ℝ) - 4) * T)) +
            ((b : ℝ) - 3) * (((b : ℝ) * ((d : ℝ) - 1) - ((b : ℝ) - 2) * T) * ((b : ℝ) * ((d : ℝ) - 2) - ((b : ℝ) - 2) * T))) := by
      intro ed eb eLo eHi τ z y x h1 h2 hT
      simp only [gam3dC0E4, E4.eval_lift, E4.eval_lin, E4.eval_add, E4.eval_sub, E4.eval_mul, E4.eval_scale,
        E3.eval_sub, E3.eval_mul, E3.eval_c, Int.cast_ofNat, Int.cast_one, h1, h2, hT]
    have heval_c1 : ∀ (ed eb eLo eHi : E3) (τ z y x : ℝ),
        ed.eval z y x = (d : ℝ) → eb.eval z y x = (b : ℝ) →
        eLo.eval z y x + τ * (eHi.eval z y x - eLo.eval z y x) = T →
        (gam3dC1E4 ed eb eLo eHi).eval τ z y x =
          3 * ((b : ℝ) - 1) * (((b : ℝ) * ((d : ℝ) - 2) - ((b : ℝ) - 2) * T) *
            (((b : ℝ) * (2 * (d : ℝ) - 3) - (2 * (b : ℝ) - 5) * T) * ((b : ℝ) * (2 * (d : ℝ) - 3) - ((b : ℝ) - 3) * T))) -
          2 * (d : ℝ) * (b : ℝ) * ((((b : ℝ) * (2 * (d : ℝ) - 3) - (2 * (b : ℝ) - 5) * T) * ((b : ℝ) * (2 * (d : ℝ) - 3) - ((b : ℝ) - 3) * T)) +
            2 * ((b : ℝ) - 3) * (((b : ℝ) * ((d : ℝ) - 1) - ((b : ℝ) - 2) * T) * ((b : ℝ) * ((d : ℝ) - 2) - ((b : ℝ) - 2) * T))) := by
      intro ed eb eLo eHi τ z y x h1 h2 hT
      simp only [gam3dC1E4, E4.eval_lift, E4.eval_lin, E4.eval_add, E4.eval_sub, E4.eval_mul, E4.eval_scale,
        E3.eval_sub, E3.eval_mul, E3.eval_c, Int.cast_ofNat, Int.cast_one, h1, h2, hT]
    by_cases hm4 : 4 ≤ m
    · let v : ℝ := ((b - 4 : ℕ) : ℝ); let w : ℝ := ((m - 4 : ℕ) : ℝ)
      have hb_v : (b : ℝ) = v + 4 := by
        dsimp only [v]; have h : b = b - 4 + 4 := by omega
        exact_mod_cast h
      have hd_vw : (d : ℝ) = v + w + 8 := by
        dsimp only [v, w, b]; have h : d = (d - m - 4) + (m - 4) + 8 := by omega
        exact_mod_cast h
      by_cases ht1 : t0 ≤ 1
      · refine hcrit_c0 ht1 ?_
        have hT_le_b : T ≤ (b : ℝ) := by dsimp only [T]; nlinarith only [ht1, hb_pos]
        obtain ⟨τ, hτ0, hτ1, hτ_eq⟩ := exists_tau_of_Icc hT_nn hT_le_b
        have hcert := E4.eval_bernT_nonneg gam3d_mge4_le1_cert hτ0 hτ1 le_rfl (Nat.cast_nonneg (m - 4)) (Nat.cast_nonneg (b - 4))
        rwa [heval_c0 _ _ _ _ τ 0 w v (by simp [hd_vw]) (by simp [hb_v])
          (by simp only [E3.eval_add, E3.eval_c, E3.eval_v, Int.cast_ofNat, Int.cast_zero]; rw [hτ_eq, hb_v])] at hcert
      · have ht1' : 1 ≤ t0 := le_of_lt (not_le.mp ht1)
        refine hcrit_c1 ht1' ?_
        have hT_ge_b : (b : ℝ) ≤ T := by dsimp only [T]; nlinarith only [ht1', hb_pos]
        obtain ⟨τ, hτ0, hτ1, hτ_eq⟩ := exists_tau_of_Icc hT_ge_b hT_le
        have hcert := E4.eval_bernT_nonneg gam3d_mge4_ge1_cert hτ0 hτ1 le_rfl (Nat.cast_nonneg (m - 4)) (Nat.cast_nonneg (b - 4))
        rwa [heval_c1 _ _ _ _ τ 0 w v (by simp [hd_vw]) (by simp [hb_v])
          (by simp only [E3.eval_add, E3.eval_c, E3.eval_v, E3.eval_w, Int.cast_ofNat]; rw [hτ_eq, hb_v, hd_vw]; ring)] at hcert
    · have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm_cases with rfl | rfl | rfl
      ·
        have hb7 : 7 ≤ b := by dsimp only [b]; omega
        let v : ℝ := ((b - 7 : ℕ) : ℝ)
        have hb_v : (b : ℝ) = v + 7 := by
          dsimp only [v]; have h : b = b - 7 + 7 := by omega
          exact_mod_cast h
        have hd_v : (d : ℝ) = v + 8 := by
          dsimp only [v, b]; have h : d = (d - 1 - 7) + 8 := by omega
          exact_mod_cast h
        have ht1 : t0 ≤ 1 := by
          have : ((d : ℝ) - 2) / (b : ℝ) ≤ 1 := (div_le_one hb_pos).mpr (by linarith only [hb_v, hd_v])
          linarith only [ht0_le, this]
        refine hcrit_c0 ht1 ?_
        obtain ⟨τ, hτ0, hτ1, hτ_eq⟩ := exists_tau_of_Icc hT_nn hT_le
        have hcert := E4.eval_bernT_nonneg gam3d_m1_cert hτ0 hτ1 le_rfl le_rfl (Nat.cast_nonneg (b - 7))
        rwa [heval_c0 _ _ _ _ τ 0 0 v (by simp [hd_v]) (by simp [hb_v])
          (by simp only [E3.eval_add, E3.eval_c, E3.eval_v, Int.cast_ofNat, Int.cast_zero]; rw [hτ_eq, hd_v]; ring)] at hcert
      ·
        have hb6 : 6 ≤ b := by dsimp only [b]; omega
        let v : ℝ := ((b - 6 : ℕ) : ℝ)
        have hb_v : (b : ℝ) = v + 6 := by
          dsimp only [v]; have h : b = b - 6 + 6 := by omega
          exact_mod_cast h
        have hd_v : (d : ℝ) = v + 8 := by
          dsimp only [v, b]; have h : d = (d - 2 - 6) + 8 := by omega
          exact_mod_cast h
        have ht1 : t0 ≤ 1 := by
          have : ((d : ℝ) - 2) / (b : ℝ) ≤ 1 := (div_le_one hb_pos).mpr (by linarith only [hb_v, hd_v])
          linarith only [ht0_le, this]
        refine hcrit_c0 ht1 ?_
        obtain ⟨τ, hτ0, hτ1, hτ_eq⟩ := exists_tau_of_Icc hT_nn hT_le
        have hcert := E4.eval_bernT_nonneg gam3d_m2_cert hτ0 hτ1 le_rfl le_rfl (Nat.cast_nonneg (b - 6))
        rwa [heval_c0 _ _ _ _ τ 0 0 v (by simp [hd_v]) (by simp [hb_v])
          (by simp only [E3.eval_add, E3.eval_c, E3.eval_v, Int.cast_ofNat, Int.cast_zero]; rw [hτ_eq, hd_v]; ring)] at hcert
      ·
        have hb5 : 5 ≤ b := by dsimp only [b]; omega
        let v : ℝ := ((b - 5 : ℕ) : ℝ)
        have hb_v : (b : ℝ) = v + 5 := by
          dsimp only [v]; have h : b = b - 5 + 5 := by omega
          exact_mod_cast h
        have hd_v : (d : ℝ) = v + 8 := by
          dsimp only [v, b]; have h : d = (d - 3 - 5) + 8 := by omega
          exact_mod_cast h
        by_cases ht1 : t0 ≤ 1
        · refine hcrit_c0 ht1 ?_
          have hT_le_b : T ≤ (b : ℝ) := by dsimp only [T]; nlinarith only [ht1, hb_pos]
          obtain ⟨τ, hτ0, hτ1, hτ_eq⟩ := exists_tau_of_Icc hT_nn hT_le_b
          have hcert := E4.eval_bernT_nonneg gam3d_m3_le1_cert hτ0 hτ1 le_rfl le_rfl (Nat.cast_nonneg (b - 5))
          rwa [heval_c0 _ _ _ _ τ 0 0 v (by simp [hd_v]) (by simp [hb_v])
            (by simp only [E3.eval_add, E3.eval_c, E3.eval_v, Int.cast_ofNat, Int.cast_zero]; rw [hτ_eq, hb_v])] at hcert
        · have ht1' : 1 ≤ t0 := le_of_lt (not_le.mp ht1)
          refine hcrit_c1 ht1' ?_
          have hT_ge_b : (b : ℝ) ≤ T := by dsimp only [T]; nlinarith only [ht1', hb_pos]
          obtain ⟨τ, hτ0, hτ1, hτ_eq⟩ := exists_tau_of_Icc hT_ge_b hT_le
          have hcert := E4.eval_bernT_nonneg gam3d_m3_ge1_cert hτ0 hτ1 le_rfl le_rfl (Nat.cast_nonneg (b - 5))
          rwa [heval_c1 _ _ _ _ τ 0 0 v (by simp [hd_v]) (by simp [hb_v])
            (by simp only [E3.eval_add, E3.eval_c, E3.eval_v, Int.cast_ofNat]; rw [hτ_eq, hb_v, hd_v]; ring)] at hcert
end A4Gam3d
section A4Br1
private def alphaMinusCk3dE3 (dv bv bkv : E3) : E3 :=
  let bm1 := bv - .c 1
  let bm1_2 := bm1 * bm1
  let bm1_3 := bm1_2 * bm1
  let bkm1 := bkv - .c 1
  (.c 10 * dv * bv * bv - .c 300 * dv * (bkv - .c 3)) * bm1_3 +
    (.c 9 * dv - .c 30) * bv * bv * (.c 3 * bkm1 * bm1_2 + .c 7 * bkm1 * bkm1 * bkm1)
private def br1RegIE3 (dv bv bkv : E3) : E3 :=
  let bm1 := bv - .c 1
  alphaMinusCk3dE3 dv bv bkv * bv * (dv - .c 1) * (dv - .c 2) -
    .c 100 * dv * bm1 * bm1 * (bkv - .c 1) * (bkv - .c 2) *
      (bv * bv * (.c 2 * dv - .c 3) + .c 3 * (bkv - .c 3) * (dv - .c 2) * (dv - .c 2))
private def br1RegIIE4 (dv bv bkv : E3) : E4 :=
  let bm1 := bv - .c 1
  let B1 := bv * bm1
  let bm1_3 := bm1 * bm1 * bm1
  let bkm1 := bkv - .c 1
  let bkm2 := bkv - .c 2
  let dm1 := dv - .c 1
  let dm2 := dv - .c 2
  let s0 := bkm1 * bkm2 * dm2
  let s1 := bkm2 * bkm2 * dm2
  let amck := alphaMinusCk3dE3 dv bv bkv
  let X0 : E4 := .lin (B1 * dm1) (- s0)
  let X0m : E4 := .lin (B1 * dm2) (- s0)
  let X1m : E4 := .lin (B1 * dm2) (- s1)
  let X01 : E4 := .lin (B1 * (.c 2 * dm1 - .c 1)) (- (s0 + s1))
  let oneMT : E4 := .lin (.c 1) (.c (-1))
  .scale amck (X0 * (X0m * X1m)) -
    .scale (.c 100 * dv * bm1_3 * s0) (oneMT * (.scale (bv * bv * B1) X01 + .scale (.c 3 * (bkv - .c 3)) (X0m * X1m)))
private def br1RegIID8HalfE1 (tLo2 tHi2 : ℤ) : E1 :=
  let t2 : E1 := .c tLo2 + .c (tHi2 - tLo2) * .x
  let X0 : E1 := .c 588 - .c 180 * t2
  let X0m : E1 := .c 504 - .c 180 * t2
  let X1m : E1 := .c 504 - .c 150 * t2
  let X01 : E1 := .c 1092 - .c 330 * t2
  let oneMT : E1 := .c 2 - t2
  .c (2 * 3218400) * (X0 * (X0m * X1m)) -
    .c (100 * 8 * 216 * 180) * (oneMT * (.c (49 * 42 * 4) * X01 + .c 24 * (X0m * X1m)))
private theorem br1_regI_bkge7 :
    p3Nonneg (br1RegIE3 (.v + .w + .c 8 + .q) (.v + .w + .c 7) (.v + .c 7)).compile = true := by decide
private theorem br1_regI_bge7 :
    ([4, 5, 6] : List ℤ).all (fun bk => p3Nonneg (br1RegIE3 (.w + .c 8 + .q) (.w + .c 7) (.c bk)).compile) = true := by decide
private def pairs4To6 : List (ℤ × ℤ) := [(4, 4), (5, 4), (5, 5), (6, 4), (6, 5), (6, 6)]
private theorem br1_regI_small :
    pairs4To6.all (fun p => p3Nonneg (br1RegIE3 (.q + .c 8) (.c p.1) (.c p.2)).compile) = true := by decide
set_option maxHeartbeats 400000 in
private theorem br1_regII_ge8 :
    p4Nonneg (p4Bern (br1RegIIE4 (.v + .w + .c 9 + .q) (.v + .w + .c 8) (.v + .c 8)).compile) = true := by decide
private theorem br1_regII_bge8 :
    ([4, 5, 6, 7] : List ℤ).all (fun bk =>
      p4Nonneg (p4Bern (br1RegIIE4 (.w + .c 9 + .q) (.w + .c 8) (.c bk)).compile)) = true := by decide
private def pairs4To7 : List (ℤ × ℤ) :=
  [(4, 4), (5, 4), (5, 5), (6, 4), (6, 5), (6, 6), (7, 4), (7, 5), (7, 6), (7, 7)]
private theorem br1_regII_dge9_small :
    pairs4To7.all (fun p => p4Nonneg (p4Bern (br1RegIIE4 (.q + .c 9) (.c p.1) (.c p.2)).compile)) = true := by decide
private def pairs4To7No77 : List (ℤ × ℤ) :=
  [(4, 4), (5, 4), (5, 5), (6, 4), (6, 5), (6, 6), (7, 4), (7, 5), (7, 6)]
private theorem br1_regII_d8_most :
    pairs4To7No77.all (fun p => p4Nonneg (p4Bern (br1RegIIE4 (.c 8) (.c p.1) (.c p.2)).compile)) = true := by decide
private theorem br1_regII_d8_77_lo : p1Nonneg (p1Bern (br1RegIID8HalfE1 0 1).compile) = true := by decide
private theorem br1_regII_d8_77_hi : p1Nonneg (p1Bern (br1RegIID8HalfE1 1 2).compile) = true := by decide
private lemma br1_regI_pos {d b bk : ℕ} (hd8 : 8 ≤ d) (hbk4 : 4 ≤ bk) (hbk_le : bk ≤ b) (hb_le : b ≤ d - 1) :
    0 ≤ (br1RegIE3 (.q) (.w) (.v)).eval (d : ℝ) (b : ℝ) (bk : ℝ) := by
  have heval_eq : ∀ (e1 e2 e3 : E3) (z y x : ℝ),
      e1.eval z y x = (d : ℝ) → e2.eval z y x = (b : ℝ) → e3.eval z y x = (bk : ℝ) →
      (br1RegIE3 e1 e2 e3).eval z y x = (br1RegIE3 .q .w .v).eval (d : ℝ) (b : ℝ) (bk : ℝ) := by
    intro e1 e2 e3 z y x h1 h2 h3
    simp only [br1RegIE3, alphaMinusCk3dE3, E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_v, E3.eval_w, E3.eval_q,
      h1, h2, h3]
  by_cases hbk7 : 7 ≤ bk
  · let v : ℝ := ((bk - 7 : ℕ) : ℝ); let w : ℝ := ((b - bk : ℕ) : ℝ); let q : ℝ := ((d - b - 1 : ℕ) : ℝ)
    have hcert := E3.eval_nonneg br1_regI_bkge7 (Nat.cast_nonneg (d - b - 1)) (Nat.cast_nonneg (b - bk)) (Nat.cast_nonneg (bk - 7))
    have h1 : (E3.v + E3.w + E3.c 8 + E3.q).eval q w v = (d : ℝ) := by
      simp only [E3.eval_add, E3.eval_c, E3.eval_v, E3.eval_w, E3.eval_q, Int.cast_ofNat]
      dsimp only [v, w, q]; have h : (bk - 7) + (b - bk) + 8 + (d - b - 1) = d := by omega
      exact_mod_cast h
    have h2 : (E3.v + E3.w + E3.c 7).eval q w v = (b : ℝ) := by
      simp only [E3.eval_add, E3.eval_c, E3.eval_v, E3.eval_w, Int.cast_ofNat]
      dsimp only [v, w]; have h : (bk - 7) + (b - bk) + 7 = b := by omega
      exact_mod_cast h
    have h3 : (E3.v + E3.c 7).eval q w v = (bk : ℝ) := by
      simp only [E3.eval_add, E3.eval_c, E3.eval_v, Int.cast_ofNat]
      dsimp only [v]; have h : (bk - 7) + 7 = bk := by omega
      exact_mod_cast h
    rwa [heval_eq _ _ _ q w v h1 h2 h3] at hcert
  · by_cases hb7 : 7 ≤ b
    · have hmem : (bk : ℤ) ∈ ([4, 5, 6] : List ℤ) := by
        have : bk = 4 ∨ bk = 5 ∨ bk = 6 := by omega
        rcases this with rfl | rfl | rfl <;> simp
      have hok := List.all_eq_true.mp br1_regI_bge7 (bk : ℤ) hmem
      let w : ℝ := ((b - 7 : ℕ) : ℝ); let q : ℝ := ((d - b - 1 : ℕ) : ℝ)
      have hcert := E3.eval_nonneg hok (Nat.cast_nonneg (d - b - 1)) (Nat.cast_nonneg (b - 7)) le_rfl
      have h1 : (E3.w + E3.c 8 + E3.q).eval q w 0 = (d : ℝ) := by
        simp only [E3.eval_add, E3.eval_c, E3.eval_w, E3.eval_q, Int.cast_ofNat]
        dsimp only [w, q]; have h : (b - 7) + 8 + (d - b - 1) = d := by omega
        exact_mod_cast h
      have h2 : (E3.w + E3.c 7).eval q w 0 = (b : ℝ) := by
        simp only [E3.eval_add, E3.eval_c, E3.eval_w, Int.cast_ofNat]
        dsimp only [w]; have h : (b - 7) + 7 = b := by omega
        exact_mod_cast h
      have h3 : (E3.c (bk : ℤ)).eval q w 0 = (bk : ℝ) := by simp
      rwa [heval_eq _ _ _ q w 0 h1 h2 h3] at hcert
    · have hmem : ((b : ℤ), (bk : ℤ)) ∈ pairs4To6 := by
        unfold pairs4To6
        have : (b = 4 ∧ bk = 4) ∨ (b = 5 ∧ bk = 4) ∨ (b = 5 ∧ bk = 5) ∨
            (b = 6 ∧ bk = 4) ∨ (b = 6 ∧ bk = 5) ∨ (b = 6 ∧ bk = 6) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have hok := List.all_eq_true.mp br1_regI_small ((b : ℤ), (bk : ℤ)) hmem
      let q : ℝ := ((d - 8 : ℕ) : ℝ)
      have hcert := E3.eval_nonneg hok (Nat.cast_nonneg (d - 8)) le_rfl le_rfl
      have h1 : (E3.q + E3.c 8).eval q 0 0 = (d : ℝ) := by
        simp only [E3.eval_add, E3.eval_c, E3.eval_q, Int.cast_ofNat]
        dsimp only [q]; have h : (d - 8) + 8 = d := by omega
        exact_mod_cast h
      rwa [heval_eq _ _ _ q 0 0 h1 (by simp) (by simp)] at hcert
private lemma br1_regII_pos {d b bk : ℕ} (hd8 : 8 ≤ d) (hbk4 : 4 ≤ bk) (hbk_le : bk ≤ b) (hb_le : b ≤ d - 1)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    0 ≤ (br1RegIIE4 .q .w .v).eval τ (d : ℝ) (b : ℝ) (bk : ℝ) := by
  have heval_eq : ∀ (e1 e2 e3 : E3) (z y x : ℝ),
      e1.eval z y x = (d : ℝ) → e2.eval z y x = (b : ℝ) → e3.eval z y x = (bk : ℝ) →
      (br1RegIIE4 e1 e2 e3).eval τ z y x = (br1RegIIE4 .q .w .v).eval τ (d : ℝ) (b : ℝ) (bk : ℝ) := by
    intro e1 e2 e3 z y x h1 h2 h3
    simp only [br1RegIIE4, alphaMinusCk3dE3, E4.eval_lin, E4.eval_sub, E4.eval_add, E4.eval_mul, E4.eval_scale,
      E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_neg, E3.eval_c, E3.eval_v, E3.eval_w, E3.eval_q,
      h1, h2, h3]
  by_cases hd9 : 9 ≤ d
  · by_cases hbk8 : 8 ≤ bk
    · let v : ℝ := ((bk - 8 : ℕ) : ℝ); let w : ℝ := ((b - bk : ℕ) : ℝ); let q : ℝ := ((d - b - 1 : ℕ) : ℝ)
      have hcert := E4.eval_bernT_nonneg br1_regII_ge8 hτ0 hτ1
        (Nat.cast_nonneg (d - b - 1)) (Nat.cast_nonneg (b - bk)) (Nat.cast_nonneg (bk - 8))
      have h1 : (E3.v + E3.w + E3.c 9 + E3.q).eval q w v = (d : ℝ) := by
        simp only [E3.eval_add, E3.eval_c, E3.eval_v, E3.eval_w, E3.eval_q, Int.cast_ofNat]
        dsimp only [v, w, q]; have h : (bk - 8) + (b - bk) + 9 + (d - b - 1) = d := by omega
        exact_mod_cast h
      have h2 : (E3.v + E3.w + E3.c 8).eval q w v = (b : ℝ) := by
        simp only [E3.eval_add, E3.eval_c, E3.eval_v, E3.eval_w, Int.cast_ofNat]
        dsimp only [v, w]; have h : (bk - 8) + (b - bk) + 8 = b := by omega
        exact_mod_cast h
      have h3 : (E3.v + E3.c 8).eval q w v = (bk : ℝ) := by
        simp only [E3.eval_add, E3.eval_c, E3.eval_v, Int.cast_ofNat]
        dsimp only [v]; have h : (bk - 8) + 8 = bk := by omega
        exact_mod_cast h
      rwa [heval_eq _ _ _ q w v h1 h2 h3] at hcert
    · by_cases hb8 : 8 ≤ b
      · have hmem : (bk : ℤ) ∈ ([4, 5, 6, 7] : List ℤ) := by
          have : bk = 4 ∨ bk = 5 ∨ bk = 6 ∨ bk = 7 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> simp
        have hok := List.all_eq_true.mp br1_regII_bge8 (bk : ℤ) hmem
        let w : ℝ := ((b - 8 : ℕ) : ℝ); let q : ℝ := ((d - b - 1 : ℕ) : ℝ)
        have hcert := E4.eval_bernT_nonneg hok hτ0 hτ1 (Nat.cast_nonneg (d - b - 1)) (Nat.cast_nonneg (b - 8)) le_rfl
        have h1 : (E3.w + E3.c 9 + E3.q).eval q w 0 = (d : ℝ) := by
          simp only [E3.eval_add, E3.eval_c, E3.eval_w, E3.eval_q, Int.cast_ofNat]
          dsimp only [w, q]; have h : (b - 8) + 9 + (d - b - 1) = d := by omega
          exact_mod_cast h
        have h2 : (E3.w + E3.c 8).eval q w 0 = (b : ℝ) := by
          simp only [E3.eval_add, E3.eval_c, E3.eval_w, Int.cast_ofNat]
          dsimp only [w]; have h : (b - 8) + 8 = b := by omega
          exact_mod_cast h
        rwa [heval_eq _ _ _ q w 0 h1 h2 (by simp)] at hcert
      · have hmem : ((b : ℤ), (bk : ℤ)) ∈ pairs4To7 := by
          unfold pairs4To7
          have : (b = 4 ∧ bk = 4) ∨ (b = 5 ∧ bk = 4) ∨ (b = 5 ∧ bk = 5) ∨
              (b = 6 ∧ bk = 4) ∨ (b = 6 ∧ bk = 5) ∨ (b = 6 ∧ bk = 6) ∨
              (b = 7 ∧ bk = 4) ∨ (b = 7 ∧ bk = 5) ∨ (b = 7 ∧ bk = 6) ∨ (b = 7 ∧ bk = 7) := by omega
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        have hok := List.all_eq_true.mp br1_regII_dge9_small ((b : ℤ), (bk : ℤ)) hmem
        let q : ℝ := ((d - 9 : ℕ) : ℝ)
        have hcert := E4.eval_bernT_nonneg hok hτ0 hτ1 (Nat.cast_nonneg (d - 9)) le_rfl le_rfl
        have h1 : (E3.q + E3.c 9).eval q 0 0 = (d : ℝ) := by
          simp only [E3.eval_add, E3.eval_c, E3.eval_q, Int.cast_ofNat]
          dsimp only [q]; have h : (d - 9) + 9 = d := by omega
          exact_mod_cast h
        rwa [heval_eq _ _ _ q 0 0 h1 (by simp) (by simp)] at hcert
  ·
    have hd8e : d = 8 := by omega
    subst hd8e
    by_cases h77 : b = 7 ∧ bk = 7
    · obtain ⟨rfl, rfl⟩ := h77
      by_cases hhalf : τ ≤ 1 / 2
      · have hcert := E1.eval_bern_nonneg br1_regII_d8_77_lo (show 0 ≤ 2 * τ by linarith only [hτ0]) (by linarith only [hhalf])
        simp only [br1RegIID8HalfE1, E1.eval_add, E1.eval_sub, E1.eval_mul, E1.eval_c, E1.eval_x,
          Int.cast_ofNat, Int.cast_zero] at hcert
        simp only [br1RegIIE4, alphaMinusCk3dE3, E4.eval_lin, E4.eval_sub, E4.eval_add, E4.eval_mul, E4.eval_scale,
          E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_neg, E3.eval_c, E3.eval_v, E3.eval_w, E3.eval_q,
          Int.cast_ofNat, Int.cast_one, Int.cast_neg]
        norm_num at hcert ⊢
        linarith only [hcert, show (2 * (3218400 : ℝ) * ((588 - 180 * (2 * τ)) * ((504 - 180 * (2 * τ)) * (504 - 150 * (2 * τ)))) -
            31104000 * ((2 - 2 * τ) * (8232 * (1092 - 330 * (2 * τ)) + 24 * ((504 - 180 * (2 * τ)) * (504 - 150 * (2 * τ)))))) =
          16 * (((10 * 8 * 7 * 7 - 300 * 8 * (7 - 3)) * ((7 - 1) * (7 - 1) * (7 - 1)) +
              (9 * 8 - 30) * 7 * 7 * (3 * (7 - 1) * ((7 - 1) * (7 - 1)) + 7 * (7 - 1) * (7 - 1) * (7 - 1))) *
            ((7 * (7 - 1) * (8 - 1) + τ * -((7 - 1) * (7 - 2) * (8 - 2))) *
              ((7 * (7 - 1) * (8 - 2) + τ * -((7 - 1) * (7 - 2) * (8 - 2))) *
                (7 * (7 - 1) * (8 - 2) + τ * -((7 - 2) * (7 - 2) * (8 - 2))))) -
            100 * 8 * ((7 - 1) * (7 - 1) * (7 - 1)) * ((7 - 1) * (7 - 2) * (8 - 2)) *
              ((1 + τ * -1) * (7 * 7 * (7 * (7 - 1)) *
                  (7 * (7 - 1) * (2 * (8 - 1) - 1) + τ * -((7 - 1) * (7 - 2) * (8 - 2) + (7 - 2) * (7 - 2) * (8 - 2))) +
                3 * (7 - 3) * ((7 * (7 - 1) * (8 - 2) + τ * -((7 - 1) * (7 - 2) * (8 - 2))) *
                  (7 * (7 - 1) * (8 - 2) + τ * -((7 - 2) * (7 - 2) * (8 - 2))))))) by ring]
      · have hcert := E1.eval_bern_nonneg br1_regII_d8_77_hi (by linarith only [hhalf] : 0 ≤ 2 * τ - 1) (by linarith only [hτ1])
        simp only [br1RegIID8HalfE1, E1.eval_add, E1.eval_sub, E1.eval_mul, E1.eval_c, E1.eval_x,
          Int.cast_ofNat, Int.cast_one] at hcert
        simp only [br1RegIIE4, alphaMinusCk3dE3, E4.eval_lin, E4.eval_sub, E4.eval_add, E4.eval_mul, E4.eval_scale,
          E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_neg, E3.eval_c, E3.eval_v, E3.eval_w, E3.eval_q,
          Int.cast_ofNat, Int.cast_one, Int.cast_neg]
        norm_num at hcert ⊢
        linarith only [hcert, show (2 * (3218400 : ℝ) * ((588 - 180 * (1 + (2 * τ - 1))) * ((504 - 180 * (1 + (2 * τ - 1))) * (504 - 150 * (1 + (2 * τ - 1))))) -
            31104000 * ((2 - (1 + (2 * τ - 1))) * (8232 * (1092 - 330 * (1 + (2 * τ - 1))) + 24 * ((504 - 180 * (1 + (2 * τ - 1))) * (504 - 150 * (1 + (2 * τ - 1))))))) =
          16 * (((10 * 8 * 7 * 7 - 300 * 8 * (7 - 3)) * ((7 - 1) * (7 - 1) * (7 - 1)) +
              (9 * 8 - 30) * 7 * 7 * (3 * (7 - 1) * ((7 - 1) * (7 - 1)) + 7 * (7 - 1) * (7 - 1) * (7 - 1))) *
            ((7 * (7 - 1) * (8 - 1) + τ * -((7 - 1) * (7 - 2) * (8 - 2))) *
              ((7 * (7 - 1) * (8 - 2) + τ * -((7 - 1) * (7 - 2) * (8 - 2))) *
                (7 * (7 - 1) * (8 - 2) + τ * -((7 - 2) * (7 - 2) * (8 - 2))))) -
            100 * 8 * ((7 - 1) * (7 - 1) * (7 - 1)) * ((7 - 1) * (7 - 2) * (8 - 2)) *
              ((1 + τ * -1) * (7 * 7 * (7 * (7 - 1)) *
                  (7 * (7 - 1) * (2 * (8 - 1) - 1) + τ * -((7 - 1) * (7 - 2) * (8 - 2) + (7 - 2) * (7 - 2) * (8 - 2))) +
                3 * (7 - 3) * ((7 * (7 - 1) * (8 - 2) + τ * -((7 - 1) * (7 - 2) * (8 - 2))) *
                  (7 * (7 - 1) * (8 - 2) + τ * -((7 - 2) * (7 - 2) * (8 - 2))))))) by ring]
    · have hmem : ((b : ℤ), (bk : ℤ)) ∈ pairs4To7No77 := by
        unfold pairs4To7No77
        have : (b = 4 ∧ bk = 4) ∨ (b = 5 ∧ bk = 4) ∨ (b = 5 ∧ bk = 5) ∨
            (b = 6 ∧ bk = 4) ∨ (b = 6 ∧ bk = 5) ∨ (b = 6 ∧ bk = 6) ∨
            (b = 7 ∧ bk = 4) ∨ (b = 7 ∧ bk = 5) ∨ (b = 7 ∧ bk = 6) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have hok := List.all_eq_true.mp br1_regII_d8_most ((b : ℤ), (bk : ℤ)) hmem
      have hcert := E4.eval_bernT_nonneg hok hτ0 hτ1 le_rfl le_rfl le_rfl
      rwa [heval_eq _ _ _ 0 0 0 (by simp) (by simp) (by simp)] at hcert
theorem gap1_A4_Br1_pGT1 {d b bk : ℕ} (hd8 : 8 ≤ d) (hbk4 : 4 ≤ bk) (hbk_le : bk ≤ b) (hb_le : b ≤ d - 1)
    {t0 : ℝ} (ht0_nn : 0 ≤ t0) (ht0_lt : t0 < ((bk - 1 : ℕ) : ℝ) * (((d : ℝ) - 2) / ((b : ℝ) * ((b : ℝ) - 1)))) :
    0 ≤ gap1Br1 d b bk t0 (3 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd8r : (8 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd8
  have hbk4r : (4 : ℝ) ≤ (bk : ℝ) := Nat.cast_le.mpr hbk4
  have hb_ge_bk : (bk : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hbk_le
  have hb4r : (4 : ℝ) ≤ (b : ℝ) := by linarith only [hbk4r, hb_ge_bk]
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith only [hb4r]
  have hb1_pos : 0 < (b : ℝ) - 1 := by linarith only [hb4r]
  have hB1_pos : 0 < (b : ℝ) * ((b : ℝ) - 1) := by positivity
  have hdm1_pos : 0 < (d : ℝ) - 1 := by linarith only [hd8r]
  have hdm2_pos : 0 < (d : ℝ) - 2 := by linarith only [hd8r]
  let δmax : ℝ := ((d : ℝ) - 2) / ((b : ℝ) * ((b : ℝ) - 1))
  have hδmax_pos : 0 < δmax := div_pos hdm2_pos hB1_pos
  have hbm1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ b)]; norm_num
  have hbkm1 : ((bk - 1 : ℕ) : ℝ) = (bk : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ bk)]; norm_num
  have hbkm2 : ((bk - 2 : ℕ) : ℝ) = (bk : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ bk)]; norm_num
  have hbkm3 : ((bk - 3 : ℕ) : ℝ) = (bk : ℝ) - 3 := by rw [Nat.cast_sub (by omega : 3 ≤ bk)]; norm_num
  by_cases hreg1 : t0 ≤ δmax
  ·
    have hδ_act : gap1DeltaAct d b t0 = t0 := min_eq_left hreg1
    have hxw0 : gap1XkW d b bk t0 = (d : ℝ) - 1 := by unfold gap1XkW; rw [hδ_act]; ring
    have hxw1 : gap1Xk1W d b bk t0 = (d : ℝ) - 1 := by unfold gap1Xk1W; rw [hδ_act]; ring
    have hZub_le : gap1ZubOf d b bk t0 ≤ ((d : ℝ) - 1) ^ 2 / ((d : ℝ) - 2) ^ 2 := by
      unfold gap1ZubOf
      by_cases h : t0 < ((bk - 1 : ℕ) : ℝ) * gap1DeltaAct d b t0
      · rw [if_pos h, hxw0, hxw1, show (d : ℝ) - 1 - 1 = (d : ℝ) - 2 by ring, div_mul_div_comm, sq, sq]
      · rw [if_neg h]; rw [one_le_div (pow_pos hdm2_pos 2)]; nlinarith only [hdm2_pos]
    have hp_ge1 : 1 ≤ gap1PVal d b bk t0 := by
      unfold gap1PVal; rw [hδ_act, hxw0, hbkm1]
      have h1 : 1 - ((bk : ℝ) - 1) * (t0 - ((bk : ℝ) - 1) * t0) / ((d : ℝ) - 1) =
          1 + ((bk : ℝ) - 1) * (((bk : ℝ) - 2) * t0) / ((d : ℝ) - 1) := by ring
      rw [h1]
      have hnn : 0 ≤ ((bk : ℝ) - 1) * (((bk : ℝ) - 2) * t0) / ((d : ℝ) - 1) := by
        have : 0 ≤ (bk : ℝ) - 1 := by linarith only [hbk4r]
        have : 0 ≤ (bk : ℝ) - 2 := by linarith only [hbk4r]
        positivity
      linarith only [hnn]
    have hpm1_le : gap1PVal d b bk t0 - 1 ≤ ((bk : ℝ) - 1) * ((bk : ℝ) - 2) * δmax / ((d : ℝ) - 1) := by
      unfold gap1PVal; rw [hδ_act, hxw0, hbkm1]
      have h1 : 1 - ((bk : ℝ) - 1) * (t0 - ((bk : ℝ) - 1) * t0) / ((d : ℝ) - 1) - 1 =
          ((bk : ℝ) - 1) * ((bk : ℝ) - 2) * t0 / ((d : ℝ) - 1) := by ring
      rw [h1]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hreg1 (mul_nonneg (by linarith only [hbk4r]) (by linarith only [hbk4r])))
        (le_of_lt hdm1_pos)
    have hZub_ge_α : 0 ≤ ((d : ℝ) - 1) ^ 2 / ((d : ℝ) - 2) ^ 2 - (1 - 3 * ((bk : ℝ) - 3) / (b : ℝ) ^ 2) := by
      have h1 : 1 ≤ ((d : ℝ) - 1) ^ 2 / ((d : ℝ) - 2) ^ 2 := by
        rw [one_le_div (pow_pos hdm2_pos 2)]; nlinarith only [hdm2_pos]
      have h2 : 0 ≤ 3 * ((bk : ℝ) - 3) / (b : ℝ) ^ 2 := by
        have : 0 ≤ (bk : ℝ) - 3 := by linarith only [hbk4r]
        positivity
      linarith only [h1, h2]
    have hbr1_ge : (1 - 3 * ((bk : ℝ) - 3) / (b : ℝ) ^ 2 - gap1Cof b bk (3 / (d : ℝ))) -
        (((bk : ℝ) - 1) * ((bk : ℝ) - 2) * δmax / ((d : ℝ) - 1)) *
          (((d : ℝ) - 1) ^ 2 / ((d : ℝ) - 2) ^ 2 - (1 - 3 * ((bk : ℝ) - 3) / (b : ℝ) ^ 2)) ≤
        gap1Br1 d b bk t0 (3 / (d : ℝ)) := by
      unfold gap1Br1; rw [hbkm3]
      have h1 : (1 - gap1PVal d b bk t0) * (((d : ℝ) - 1) ^ 2 / ((d : ℝ) - 2) ^ 2) ≤
          (1 - gap1PVal d b bk t0) * gap1ZubOf d b bk t0 :=
        mul_le_mul_of_nonpos_left hZub_le (by linarith only [hp_ge1])
      have h2 : (gap1PVal d b bk t0 - 1) * (((d : ℝ) - 1) ^ 2 / ((d : ℝ) - 2) ^ 2 - (1 - 3 * ((bk : ℝ) - 3) / (b : ℝ) ^ 2)) ≤
          (((bk : ℝ) - 1) * ((bk : ℝ) - 2) * δmax / ((d : ℝ) - 1)) *
            (((d : ℝ) - 1) ^ 2 / ((d : ℝ) - 2) ^ 2 - (1 - 3 * ((bk : ℝ) - 3) / (b : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hpm1_le hZub_ge_α
      linarith only [h1, h2]
    refine le_trans ?_ hbr1_ge
    have hpos_num := br1_regI_pos hd8 hbk4 hbk_le hb_le
    simp only [br1RegIE3, alphaMinusCk3dE3, E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c,
      E3.eval_v, E3.eval_w, E3.eval_q, Int.cast_ofNat, Int.cast_one] at hpos_num
    unfold gap1Cof gap1F; rw [hbm1, hbkm1]
    have hrew : (1 - 3 * ((bk : ℝ) - 3) / (b : ℝ) ^ 2 -
          (3 / (d : ℝ) + (9 / 10 - 3 / (d : ℝ)) * (1 - 3 / 10 * (((bk : ℝ) - 1) / ((b : ℝ) - 1)) -
            7 / 10 * (((bk : ℝ) - 1) / ((b : ℝ) - 1)) ^ 3)) -
          ((bk : ℝ) - 1) * ((bk : ℝ) - 2) * δmax / ((d : ℝ) - 1) *
            (((d : ℝ) - 1) ^ 2 / ((d : ℝ) - 2) ^ 2 - (1 - 3 * ((bk : ℝ) - 3) / (b : ℝ) ^ 2))) =
        (((10 * (d : ℝ) * (b : ℝ) * (b : ℝ) - 300 * (d : ℝ) * ((bk : ℝ) - 3)) * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1)) +
          (9 * (d : ℝ) - 30) * (b : ℝ) * (b : ℝ) * (3 * ((bk : ℝ) - 1) * (((b : ℝ) - 1) * ((b : ℝ) - 1)) +
            7 * ((bk : ℝ) - 1) * ((bk : ℝ) - 1) * ((bk : ℝ) - 1))) * (b : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) -
          100 * (d : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 1) * ((bk : ℝ) - 1) * ((bk : ℝ) - 2) *
            ((b : ℝ) * (b : ℝ) * (2 * (d : ℝ) - 3) + 3 * ((bk : ℝ) - 3) * ((d : ℝ) - 2) * ((d : ℝ) - 2))) /
        (100 * (d : ℝ) * (b : ℝ) ^ 3 * ((b : ℝ) - 1) ^ 3 * ((d : ℝ) - 1) * ((d : ℝ) - 2)) := by
      dsimp only [δmax]
      field_simp [ne_of_gt hd_pos, ne_of_gt hb_pos, ne_of_gt hb1_pos, ne_of_gt hdm1_pos, ne_of_gt hdm2_pos]
      ring
    rw [hrew]; exact div_nonneg hpos_num (by positivity)
  ·
    have hδ_le : δmax ≤ t0 := le_of_lt (not_le.mp hreg1)
    have hδ_act : gap1DeltaAct d b t0 = δmax := min_eq_right hδ_le
    have hlt_p : t0 < ((bk - 1 : ℕ) : ℝ) * gap1DeltaAct d b t0 := by rw [hδ_act]; exact ht0_lt
    obtain ⟨τ, hτ0, hτ1, hτ_eq⟩ := exists_tau_of_Icc hδ_le (le_of_lt ht0_lt)
    have ht0_τ : t0 = δmax * (1 + ((bk : ℝ) - 2) * τ) := by rw [hτ_eq, hbkm1]; ring
    set bm1 : ℝ := (b : ℝ) - 1
    set B1 : ℝ := (b : ℝ) * bm1
    set dm1 : ℝ := (d : ℝ) - 1
    set dm2 : ℝ := (d : ℝ) - 2
    set s0 : ℝ := ((bk : ℝ) - 1) * ((bk : ℝ) - 2) * dm2
    set s1 : ℝ := ((bk : ℝ) - 2) * ((bk : ℝ) - 2) * dm2
    set X0 : ℝ := B1 * dm1 - s0 * τ
    set X0m : ℝ := B1 * dm2 - s0 * τ
    set X1 : ℝ := B1 * dm1 - s1 * τ
    set X1m : ℝ := B1 * dm2 - s1 * τ
    have hs0_lt : s0 < B1 * dm2 := by
      dsimp only [s0, B1, bm1]
      have h1 : ((bk : ℝ) - 1) * ((bk : ℝ) - 2) < (b : ℝ) * ((b : ℝ) - 1) := by
        nlinarith only [hb_ge_bk, hbk4r]
      exact mul_lt_mul_of_pos_right h1 hdm2_pos
    have hs1_le : s1 ≤ s0 := by
      dsimp only [s0, s1]
      have : ((bk : ℝ) - 2) * ((bk : ℝ) - 2) ≤ ((bk : ℝ) - 1) * ((bk : ℝ) - 2) := by nlinarith only [hbk4r]
      exact mul_le_mul_of_nonneg_right this (le_of_lt hdm2_pos)
    have hs0_nn : 0 ≤ s0 := by
      dsimp only [s0]
      have : 0 ≤ (bk : ℝ) - 1 := by linarith only [hbk4r]
      have : 0 ≤ (bk : ℝ) - 2 := by linarith only [hbk4r]
      positivity
    have hX0m_pos : 0 < X0m := by dsimp only [X0m]; nlinarith only [hs0_lt, hs0_nn, hτ1]
    have hX1m_pos : 0 < X1m := by dsimp only [X1m, X0m]; nlinarith only [hX0m_pos, hs1_le, hτ0]
    have hX0_pos : 0 < X0 := by dsimp only [X0, X0m, dm1, dm2]; linarith only [hX0m_pos, hB1_pos]
    have hbm1_ne : (b : ℝ) - 1 ≠ 0 := by linarith only [hb4r]
    have hxw0_eq : gap1XkW d b bk t0 = X0 / B1 := by
      unfold gap1XkW; rw [hδ_act, ht0_τ, hbkm1]
      dsimp only [X0, s0, δmax, B1, bm1, dm1, dm2]; field_simp [ne_of_gt hb_pos, hbm1_ne]; ring
    have hxw1_eq : gap1Xk1W d b bk t0 = X1 / B1 := by
      unfold gap1Xk1W; rw [hδ_act, ht0_τ, hbkm2]
      dsimp only [X1, s1, δmax, B1, bm1, dm1, dm2]; field_simp [ne_of_gt hb_pos, hbm1_ne]; ring
    have hpos_num := br1_regII_pos hd8 hbk4 hbk_le hb_le hτ0 hτ1
    simp only [br1RegIIE4, alphaMinusCk3dE3, E4.eval_lin, E4.eval_sub, E4.eval_add, E4.eval_mul, E4.eval_scale,
      E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_neg, E3.eval_c, E3.eval_v, E3.eval_w, E3.eval_q,
      Int.cast_ofNat, Int.cast_one, Int.cast_neg] at hpos_num
    unfold gap1Br1 gap1PVal gap1ZubOf gap1Cof gap1F
    rw [if_pos hlt_p, hxw0_eq, hxw1_eq, hδ_act, ht0_τ, hbm1, hbkm1, hbkm3]
    have hX0_sub : X0 / B1 - 1 = X0m / B1 := by dsimp only [X0, X0m, dm1, dm2]; field_simp [ne_of_gt hB1_pos]; ring
    have hX1_sub : X1 / B1 - 1 = X1m / B1 := by dsimp only [X1, X1m, dm1, dm2]; field_simp [ne_of_gt hB1_pos]; ring
    rw [hX0_sub, hX1_sub]
    have hstep1 : (1 - (1 - ((bk : ℝ) - 1) * (δmax * (1 + ((bk : ℝ) - 2) * τ) - ((bk : ℝ) - 1) * δmax) / (X0 / B1))) *
          (X0 / B1 / (X0m / B1) * (X1 / B1 / (X1m / B1))) +
        (1 - ((bk : ℝ) - 1) * (δmax * (1 + ((bk : ℝ) - 2) * τ) - ((bk : ℝ) - 1) * δmax) / (X0 / B1)) *
          (1 - 3 * ((bk : ℝ) - 3) / (b : ℝ) ^ 2) -
        (3 / (d : ℝ) + (9 / 10 - 3 / (d : ℝ)) * (1 - 3 / 10 * (((bk : ℝ) - 1) / bm1) - 7 / 10 * (((bk : ℝ) - 1) / bm1) ^ 3)) =
      (1 - 3 * ((bk : ℝ) - 3) / (b : ℝ) ^ 2 -
        (3 / (d : ℝ) + (9 / 10 - 3 / (d : ℝ)) * (1 - 3 / 10 * (((bk : ℝ) - 1) / bm1) - 7 / 10 * (((bk : ℝ) - 1) / bm1) ^ 3))) -
      (s0 * (1 - τ) / X0) * ((X0 * X1 - X0m * X1m) / (X0m * X1m) + 3 * ((bk : ℝ) - 3) / (b : ℝ) ^ 2) := by
      have hδ_s0 : ((bk : ℝ) - 1) * (δmax * (1 + ((bk : ℝ) - 2) * τ) - ((bk : ℝ) - 1) * δmax) =
          -(s0 * (1 - τ) / B1) := by
        dsimp only [s0, δmax, B1, bm1, dm2]; field_simp [ne_of_gt hb_pos, hbm1_ne]; ring
      rw [hδ_s0]
      field_simp [ne_of_gt hB1_pos, ne_of_gt hX0_pos, ne_of_gt hX0m_pos, ne_of_gt hX1m_pos]
      ring
    have hstep2 : 1 - 3 * ((bk : ℝ) - 3) / (b : ℝ) ^ 2 -
        (3 / (d : ℝ) + (9 / 10 - 3 / (d : ℝ)) * (1 - 3 / 10 * (((bk : ℝ) - 1) / bm1) - 7 / 10 * (((bk : ℝ) - 1) / bm1) ^ 3)) =
      ((10 * (d : ℝ) * (b : ℝ) * (b : ℝ) - 300 * (d : ℝ) * ((bk : ℝ) - 3)) * (bm1 * bm1 * bm1) +
        (9 * (d : ℝ) - 30) * (b : ℝ) * (b : ℝ) * (3 * ((bk : ℝ) - 1) * (bm1 * bm1) +
          7 * ((bk : ℝ) - 1) * ((bk : ℝ) - 1) * ((bk : ℝ) - 1))) /
      (100 * (d : ℝ) * (b : ℝ) ^ 2 * bm1 ^ 3) := by
      field_simp [ne_of_gt hd_pos, ne_of_gt hb_pos, ne_of_gt hb1_pos]; ring
    have hX01_eq : X0 * X1 - X0m * X1m = B1 * (B1 * (2 * dm1 - 1) + τ * -(s0 + s1)) := by
      dsimp only [X0, X0m, X1, X1m, dm1, dm2]; ring
    have hX0_e : X0 = B1 * dm1 + τ * -s0 := by dsimp only [X0]; ring
    have hX0m_e : X0m = B1 * dm2 + τ * -s0 := by dsimp only [X0m]; ring
    have hX1m_e : X1m = B1 * dm2 + τ * -s1 := by dsimp only [X1m]; ring
    rw [hstep1, hstep2, hX01_eq]
    have hrew :
        (((10 * (d : ℝ) * (b : ℝ) * (b : ℝ) - 300 * (d : ℝ) * ((bk : ℝ) - 3)) * (bm1 * bm1 * bm1) +
          (9 * (d : ℝ) - 30) * (b : ℝ) * (b : ℝ) * (3 * ((bk : ℝ) - 1) * (bm1 * bm1) +
            7 * ((bk : ℝ) - 1) * ((bk : ℝ) - 1) * ((bk : ℝ) - 1))) /
          (100 * (d : ℝ) * (b : ℝ) ^ 2 * bm1 ^ 3) -
        s0 * (1 - τ) / X0 * (B1 * (B1 * (2 * dm1 - 1) + τ * -(s0 + s1)) / (X0m * X1m) + 3 * ((bk : ℝ) - 3) / (b : ℝ) ^ 2)) =
      (((10 * (d : ℝ) * (b : ℝ) * (b : ℝ) - 300 * (d : ℝ) * ((bk : ℝ) - 3)) * (bm1 * bm1 * bm1) +
        (9 * (d : ℝ) - 30) * (b : ℝ) * (b : ℝ) * (3 * ((bk : ℝ) - 1) * (bm1 * bm1) +
          7 * ((bk : ℝ) - 1) * ((bk : ℝ) - 1) * ((bk : ℝ) - 1))) *
        (X0 * (X0m * X1m)) -
        100 * (d : ℝ) * (bm1 * bm1 * bm1) * s0 *
          ((1 + τ * -1) * ((b : ℝ) * (b : ℝ) * B1 * (B1 * (2 * dm1 - 1) + τ * -(s0 + s1)) +
            3 * ((bk : ℝ) - 3) * (X0m * X1m)))) /
      (100 * (d : ℝ) * (b : ℝ) ^ 2 * bm1 ^ 3 * X0 * X0m * X1m) := by
      field_simp [ne_of_gt hd_pos, ne_of_gt hb_pos, ne_of_gt hb1_pos, ne_of_gt hX0_pos, ne_of_gt hX0m_pos, ne_of_gt hX1m_pos]
      ring
    rw [hrew]
    refine div_nonneg ?_ (by positivity)
    rw [hX0_e, hX0m_e, hX1m_e]
    exact hpos_num
end A4Br1
section A4ActiveBound
lemma gap1_t0_le_tRight_small3b {d m r1 r0 e : ℕ}
    (hm3 : m + 3 ≤ d) (hr1 : r1 ≤ d - m)
    (hgt : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e)
    (h3b : 3 * (d - m) ≤ d) :
    ((d - m : ℕ) : ℝ) * (((d - m : ℕ) : ℝ) - 1) * (1 - gap1Theta0 d m r1 r0 e) ≤
      ((d - m : ℕ) : ℝ) * (d : ℝ) - (d : ℝ) + 1 := by
  let b : ℕ := d - m
  have hx0_eq : xVal d m (gap1Theta0 d m r1 r0 e) =
      ((r1 : ℝ) + ((min r0 e : ℕ) : ℝ)) / (b : ℝ) := by
    rw [gap1Theta0, xVal_thetaShiftRat (by omega), gap1H0_eq hr1]
  have hx0_t0 : xVal d m (gap1Theta0 d m r1 r0 e) =
      ((d : ℝ) - 1) - ((b : ℝ) - 1) * (1 - gap1Theta0 d m r1 r0 e) := by
    rw [xVal_eq_sub_one_sub (by omega)]
    have h1 : ((d - m - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
      dsimp only [b]; rw [Nat.cast_sub (by omega : 1 ≤ d - m)]; norm_num
    rw [h1]
  have hnat : d - b - 1 ≤ r1 + min r0 e := by dsimp only [b]; omega
  have hcast : ((d - b - 1 : ℕ) : ℝ) ≤ (r1 : ℝ) + ((min r0 e : ℕ) : ℝ) := by exact_mod_cast hnat
  have hd_sub : ((d - b - 1 : ℕ) : ℝ) = (d : ℝ) - (b : ℝ) - 1 := by
    rw [Nat.cast_sub (by dsimp only [b]; omega), Nat.cast_sub (by dsimp only [b]; omega)]; norm_num
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by dsimp only [b]; omega)
  have hmul : (b : ℝ) * xVal d m (gap1Theta0 d m r1 r0 e) = (r1 : ℝ) + ((min r0 e : ℕ) : ℝ) := by
    rw [hx0_eq]; field_simp [ne_of_gt hb_pos]
  rw [hx0_t0] at hmul
  linarith only [hmul, hcast, hd_sub]
lemma gap1_t0_le_tRight_large3b {d m r1 r0 e : ℕ}
    (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d) (hr1 : r1 ≤ d - m)
    (hgt : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e) :
    3 * ((d - m : ℕ) : ℝ) * (((d - m : ℕ) : ℝ) - 1) * (1 - gap1Theta0 d m r1 r0 e) ≤
      3 * ((d - m : ℕ) : ℝ) * (d : ℝ) - (d : ℝ) - 4 * ((d - m : ℕ) : ℝ) + 1 := by
  let b : ℕ := d - m
  have hx0_eq : xVal d m (gap1Theta0 d m r1 r0 e) =
      ((r1 : ℝ) + ((min r0 e : ℕ) : ℝ)) / (b : ℝ) := by
    rw [gap1Theta0, xVal_thetaShiftRat (by omega), gap1H0_eq hr1]
  have hx0_t0 : xVal d m (gap1Theta0 d m r1 r0 e) =
      ((d : ℝ) - 1) - ((b : ℝ) - 1) * (1 - gap1Theta0 d m r1 r0 e) := by
    rw [xVal_eq_sub_one_sub (by omega)]
    have h1 : ((d - m - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
      dsimp only [b]; rw [Nat.cast_sub (by omega : 1 ≤ d - m)]; norm_num
    rw [h1]
  have hnat : d + b - 1 ≤ 3 * (r1 + min r0 e) := by dsimp only [b]; omega
  have hcast : ((d + b - 1 : ℕ) : ℝ) ≤ 3 * ((r1 : ℝ) + ((min r0 e : ℕ) : ℝ)) := by exact_mod_cast hnat
  have hdb : ((d + b - 1 : ℕ) : ℝ) = (d : ℝ) + (b : ℝ) - 1 := by
    rw [Nat.cast_sub (by dsimp only [b]; omega), Nat.cast_add]; norm_num
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by dsimp only [b]; omega)
  have hmul : (b : ℝ) * xVal d m (gap1Theta0 d m r1 r0 e) = (r1 : ℝ) + ((min r0 e : ℕ) : ℝ) := by
    rw [hx0_eq]; field_simp [ne_of_gt hb_pos]
  rw [hx0_t0] at hmul
  linarith only [hmul, hcast, hdb]
lemma gap1_tr_le_x0 {d m r1 r0 e : ℕ} (hm3 : m + 3 ≤ d) (hr1 : r1 ≤ d - m) :
    (r1 : ℝ) / ((d - m : ℕ) : ℝ) ≤ xVal d m (gap1Theta0 d m r1 r0 e) := by
  rw [gap1Theta0, xVal_thetaShiftRat (by omega), gap1H0_eq hr1]
  exact div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) (min r0 e)])
    (Nat.cast_nonneg _)
end A4ActiveBound
section A4Br2Generic
private def cdiffE3 (dv bv bkv : E3) (gNum : ℤ) : E3 :=
  let bm1 := bv - .c 1
  (.c 9 * dv - .c (10 * gNum)) * (.c 3 * bm1 * bm1 + .c 7 * (.c 3 * bkv * bkv - .c 9 * bkv + .c 7))
private def ck1E3 (dv bv bkv : E3) (gNum : ℤ) : E3 :=
  let bm1 := bv - .c 1
  let bm1_2 := bm1 * bm1
  let bm1_3 := bm1_2 * bm1
  let bkm2 := bkv - .c 2
  .c (100 * gNum) * bm1_3 +
    (.c 9 * dv - .c (10 * gNum)) * (.c 10 * bm1_3 - .c 3 * bkm2 * bm1_2 - .c 7 * bkm2 * bkm2 * bkm2)
private def br2Gt1RegIE3 (dv bv bkv : E3) : E3 :=
  let bm1 := bv - .c 1
  let bm1_3 := bm1 * bm1 * bm1
  let B1 := bv * bm1
  let dm1 := dv - .c 1
  let dm2 := dv - .c 2
  let X2 := B1 * dm1 - (bkv - .c 3) * dm2
  (cdiffE3 dv bv bkv 3 * X2 - ck1E3 dv bv bkv 3 * dm2) * B1 * dm2 -
    .c 100 * dv * bm1_3 * (bkv - .c 2) * dm1 * X2
private def br2Gt1RegIIE4 (dv bv bkv : E3) : E4 :=
  let bm1 := bv - .c 1
  let bm1_3 := bm1 * bm1 * bm1
  let B1 := bv * bm1
  let dm1 := dv - .c 1
  let dm2 := dv - .c 2
  let bkm1 := bkv - .c 1
  let bkm2 := bkv - .c 2
  let bkm3 := bkv - .c 3
  let T0 : E4 := .lin dm2 (bkm2 * dm2)
  let X0m : E4 := .lin (B1 * dm2) (- (bkm1 * bkm2 * dm2))
  let X1 : E4 := .lin (B1 * dm1) (- (bkm2 * bkm2 * dm2))
  let X1m : E4 := .lin (B1 * dm2) (- (bkm2 * bkm2 * dm2))
  let X2 : E4 := .lift (B1 * dm1) - .scale bkm3 T0
  let oneMT : E4 := .lin (.c 1) (.c (-1))
  (.scale (cdiffE3 dv bv bkv 3) X2 - .scale (ck1E3 dv bv bkv 3) T0) * (X0m * X1m) -
    .scale (.c 100 * dv * bm1_3 * bkm2 * dm2) (oneMT * (X1 * X2))
private def br2Le1E4 (dv bv bkv Tlo Thi : E3) (mult : ℤ) : E4 :=
  let bm1 := bv - .c 1
  let bm1_3 := bm1 * bm1 * bm1
  let B1 := bv * bm1
  let dm1 := dv - .c 1
  let dm2 := dv - .c 2
  let bkm1 := bkv - .c 1
  let bkm3 := bkv - .c 3
  let Ds := .c mult * dm2
  let T : E4 := .lin Tlo (Thi - Tlo)
  let X0 : E4 := .lift (.c mult * B1 * dm1 + bkm1 * Ds) - .scale bkm1 T
  let X2 : E4 := .lift (.c mult * B1 * dm1) - .scale bkm3 T
  (.scale (cdiffE3 dv bv bkv 4) X2 - .scale (ck1E3 dv bv bkv 4) T) * X0 +
    .scale (.c 100 * dv * bm1_3) ((T - .lift (bkm1 * Ds)) * X2)
private theorem br2_gt1_regI_bkge12 :
    p3Nonneg (br2Gt1RegIE3 (.v + .w + .c 13 + .q) (.v + .w + .c 12) (.v + .c 12)).compile = true := by decide
private theorem br2_gt1_regII_bkge12 :
    p4Nonneg (p4Bern (br2Gt1RegIIE4 (.v + .w + .c 13 + .q) (.v + .w + .c 12) (.v + .c 12)).compile) = true := by decide
private theorem br2_gt1_regI_bge12 :
    ([4, 5, 6, 7, 8, 9, 10, 11] : List ℤ).all (fun bk =>
      p3Nonneg (br2Gt1RegIE3 (.w + .c 13 + .q) (.w + .c 12) (.c bk)).compile) = true := by decide
private theorem br2_gt1_regII_bge12 :
    ([4, 5, 6, 7, 8, 9, 10, 11] : List ℤ).all (fun bk =>
      p4Nonneg (p4Bern (br2Gt1RegIIE4 (.w + .c 13 + .q) (.w + .c 12) (.c bk)).compile)) = true := by decide
private def pairs4To11A : List (ℤ × ℤ) :=
  [(4, 4), (5, 4), (5, 5), (6, 4), (6, 5), (6, 6), (7, 4), (7, 5), (7, 6), (7, 7),
   (8, 4), (8, 5), (8, 6), (8, 7), (8, 8), (9, 4), (9, 5), (9, 6)]
private def pairs4To11B : List (ℤ × ℤ) :=
  [(9, 7), (9, 8), (9, 9), (10, 4), (10, 5), (10, 6), (10, 7), (10, 8), (10, 9), (10, 10),
   (11, 4), (11, 5), (11, 6), (11, 7), (11, 8), (11, 9), (11, 10), (11, 11)]
private theorem br2_gt1_regI_smallA :
    pairs4To11A.all (fun p => p3Nonneg (br2Gt1RegIE3 (.q + .c 13) (.c p.1) (.c p.2)).compile) = true := by decide
private theorem br2_gt1_regI_smallB :
    pairs4To11B.all (fun p => p3Nonneg (br2Gt1RegIE3 (.q + .c 13) (.c p.1) (.c p.2)).compile) = true := by decide
private theorem br2_gt1_regII_smallA :
    pairs4To11A.all (fun p => p4Nonneg (p4Bern (br2Gt1RegIIE4 (.q + .c 13) (.c p.1) (.c p.2)).compile)) = true := by decide
private theorem br2_gt1_regII_smallB :
    pairs4To11B.all (fun p => p4Nonneg (p4Bern (br2Gt1RegIIE4 (.q + .c 13) (.c p.1) (.c p.2)).compile)) = true := by decide
private theorem br2_le1_3ble :
    let bkv := E3.v + .c 4
    let bv := bkv + .w
    let dv := .c 3 * bv + .q
    p4Nonneg (p4Bern (br2Le1E4 dv bv bkv ((bkv - .c 1) * (dv - .c 2)) (bv * dv - dv + .c 1) 1).compile) = true := by decide
private theorem br2_le1_3bgt_bkge11 :
    let bkv := E3.v + .c 11
    let bv := bkv + .w
    let dv := (bv + .c 1) + (.c 2 * bv - .c 2) * .q
    p4Nonneg ((p4Bern (br2Le1E4 dv bv bkv (.c 3 * (bkv - .c 1) * (dv - .c 2)) (.c 3 * bv * dv - dv - .c 4 * bv + .c 1) 3).compile).map p3Bern) = true := by decide
private theorem br2_le1_3bgt_bge11 :
    ([4, 5, 6, 7, 8, 9, 10] : List ℤ).all (fun bk =>
      let bkv := E3.c bk
      let bv := E3.w + .c 11
      let dv := (bv + .c 1) + (.c 2 * bv - .c 2) * .q
      p4Nonneg ((p4Bern (br2Le1E4 dv bv bkv (.c 3 * (bkv - .c 1) * (dv - .c 2)) (.c 3 * bv * dv - dv - .c 4 * bv + .c 1) 3).compile).map p3Bern)) = true := by decide
private def pairs4To9A : List (ℤ × ℤ) :=
  [(4, 4), (5, 4), (5, 5), (6, 4), (6, 5), (6, 6), (7, 4), (7, 5), (7, 6), (7, 7),
   (8, 4), (8, 5), (8, 6), (8, 7)]
private def pairs4To9B : List (ℤ × ℤ) :=
  [(8, 8), (9, 4), (9, 5), (9, 6), (9, 7), (9, 8), (9, 9)]
private theorem br2_le1_3bgt_smallA :
    pairs4To9A.all (fun p =>
      let bv := E3.c p.1
      let bkv := E3.c p.2
      let dLo : ℤ := 11
      let dHi : ℤ := 3 * p.1 - 1
      let dv := E3.c dLo + E3.c (dHi - dLo) * .q
      p4Nonneg ((p4Bern (br2Le1E4 dv bv bkv (.c 3 * (bkv - .c 1) * (dv - .c 2)) (.c 3 * bv * dv - dv - .c 4 * bv + .c 1) 3).compile).map p3Bern)) = true := by decide
private theorem br2_le1_3bgt_smallB :
    pairs4To9B.all (fun p =>
      let bv := E3.c p.1
      let bkv := E3.c p.2
      let dLo : ℤ := 11
      let dHi : ℤ := 3 * p.1 - 1
      let dv := E3.c dLo + E3.c (dHi - dLo) * .q
      p4Nonneg ((p4Bern (br2Le1E4 dv bv bkv (.c 3 * (bkv - .c 1) * (dv - .c 2)) (.c 3 * bv * dv - dv - .c 4 * bv + .c 1) 3).compile).map p3Bern)) = true := by decide
private theorem br2_le1_3bgt_b10_ge12 :
    ([4, 5, 6, 7, 8, 9, 10] : List ℤ).all (fun bk =>
      let bv := E3.c 10
      let bkv := E3.c bk
      let dv := E3.c 12 + E3.c 17 * .q
      p4Nonneg ((p4Bern (br2Le1E4 dv bv bkv (.c 3 * (bkv - .c 1) * (dv - .c 2)) (.c 3 * bv * dv - dv - .c 4 * bv + .c 1) 3).compile).map p3Bern)) = true := by decide
private theorem br2_le1_3bgt_b10_d11 :
    ([4, 5, 6, 7, 8, 9, 10] : List ℤ).all (fun bk =>
      let bv := E3.c 10
      let bkv := E3.c bk
      let dv := E3.c 11
      p4Nonneg (p4Bern (br2Le1E4 dv bv bkv (.c 3 * (bkv - .c 1) * (dv - .c 2)) (.c 3 * bv * dv - dv - .c 4 * bv + .c 1) 3).compile)) = true := by decide
private lemma br2_gt1_regI_pos {d b bk : ℕ} (hd13 : 13 ≤ d) (hbk4 : 4 ≤ bk) (hbk_le : bk ≤ b) (hb_le : b ≤ d - 1) :
    0 ≤ (br2Gt1RegIE3 .q .w .v).eval (d : ℝ) (b : ℝ) (bk : ℝ) := by
  have heval_eq : ∀ (e1 e2 e3 : E3) (z y x : ℝ),
      e1.eval z y x = (d : ℝ) → e2.eval z y x = (b : ℝ) → e3.eval z y x = (bk : ℝ) →
      (br2Gt1RegIE3 e1 e2 e3).eval z y x = (br2Gt1RegIE3 .q .w .v).eval (d : ℝ) (b : ℝ) (bk : ℝ) := by
    intro e1 e2 e3 z y x h1 h2 h3
    simp only [br2Gt1RegIE3, cdiffE3, ck1E3, E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c,
      E3.eval_v, E3.eval_w, E3.eval_q, h1, h2, h3]
  by_cases hbk12 : 12 ≤ bk
  · let v : ℝ := ((bk - 12 : ℕ) : ℝ); let w : ℝ := ((b - bk : ℕ) : ℝ); let q : ℝ := ((d - b - 1 : ℕ) : ℝ)
    have hcert := E3.eval_nonneg br2_gt1_regI_bkge12 (Nat.cast_nonneg (d - b - 1)) (Nat.cast_nonneg (b - bk)) (Nat.cast_nonneg (bk - 12))
    have h1 : (E3.v + E3.w + E3.c 13 + E3.q).eval q w v = (d : ℝ) := by
      simp only [E3.eval_add, E3.eval_c, E3.eval_v, E3.eval_w, E3.eval_q, Int.cast_ofNat]
      dsimp only [v, w, q]; have h : (bk - 12) + (b - bk) + 13 + (d - b - 1) = d := by omega
      exact_mod_cast h
    have h2 : (E3.v + E3.w + E3.c 12).eval q w v = (b : ℝ) := by
      simp only [E3.eval_add, E3.eval_c, E3.eval_v, E3.eval_w, Int.cast_ofNat]
      dsimp only [v, w]; have h : (bk - 12) + (b - bk) + 12 = b := by omega
      exact_mod_cast h
    have h3 : (E3.v + E3.c 12).eval q w v = (bk : ℝ) := by
      simp only [E3.eval_add, E3.eval_c, E3.eval_v, Int.cast_ofNat]
      dsimp only [v]; have h : (bk - 12) + 12 = bk := by omega
      exact_mod_cast h
    rwa [heval_eq _ _ _ q w v h1 h2 h3] at hcert
  · by_cases hb12 : 12 ≤ b
    · have hmem : (bk : ℤ) ∈ ([4, 5, 6, 7, 8, 9, 10, 11] : List ℤ) := by
        have : bk = 4 ∨ bk = 5 ∨ bk = 6 ∨ bk = 7 ∨ bk = 8 ∨ bk = 9 ∨ bk = 10 ∨ bk = 11 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have hok := List.all_eq_true.mp br2_gt1_regI_bge12 (bk : ℤ) hmem
      let w : ℝ := ((b - 12 : ℕ) : ℝ); let q : ℝ := ((d - b - 1 : ℕ) : ℝ)
      have hcert := E3.eval_nonneg hok (Nat.cast_nonneg (d - b - 1)) (Nat.cast_nonneg (b - 12)) le_rfl
      have h1 : (E3.w + E3.c 13 + E3.q).eval q w 0 = (d : ℝ) := by
        simp only [E3.eval_add, E3.eval_c, E3.eval_w, E3.eval_q, Int.cast_ofNat]
        dsimp only [w, q]; have h : (b - 12) + 13 + (d - b - 1) = d := by omega
        exact_mod_cast h
      have h2 : (E3.w + E3.c 12).eval q w 0 = (b : ℝ) := by
        simp only [E3.eval_add, E3.eval_c, E3.eval_w, Int.cast_ofNat]
        dsimp only [w]; have h : (b - 12) + 12 = b := by omega
        exact_mod_cast h
      rwa [heval_eq _ _ _ q w 0 h1 h2 (by simp)] at hcert
    · let q : ℝ := ((d - 13 : ℕ) : ℝ)
      have h1 : (E3.q + E3.c 13).eval q 0 0 = (d : ℝ) := by
        simp only [E3.eval_add, E3.eval_c, E3.eval_q, Int.cast_ofNat]
        dsimp only [q]; have h : (d - 13) + 13 = d := by omega
        exact_mod_cast h
      have hok : p3Nonneg (br2Gt1RegIE3 (.q + .c 13) (.c (b : ℤ)) (.c (bk : ℤ))).compile = true := by
        by_cases hA : ((b : ℤ), (bk : ℤ)) ∈ pairs4To11A
        · exact List.all_eq_true.mp br2_gt1_regI_smallA ((b : ℤ), (bk : ℤ)) hA
        · have hB : ((b : ℤ), (bk : ℤ)) ∈ pairs4To11B := by
            unfold pairs4To11A at hA; unfold pairs4To11B
            have hcases : (b = 4 ∧ bk = 4) ∨ (b = 5 ∧ (bk = 4 ∨ bk = 5)) ∨
                (b = 6 ∧ (bk = 4 ∨ bk = 5 ∨ bk = 6)) ∨
                (b = 7 ∧ (bk = 4 ∨ bk = 5 ∨ bk = 6 ∨ bk = 7)) ∨
                (b = 8 ∧ (bk = 4 ∨ bk = 5 ∨ bk = 6 ∨ bk = 7 ∨ bk = 8)) ∨
                (b = 9 ∧ (bk = 4 ∨ bk = 5 ∨ bk = 6 ∨ bk = 7 ∨ bk = 8 ∨ bk = 9)) ∨
                (b = 10 ∧ (bk = 4 ∨ bk = 5 ∨ bk = 6 ∨ bk = 7 ∨ bk = 8 ∨ bk = 9 ∨ bk = 10)) ∨
                (b = 11 ∧ (bk = 4 ∨ bk = 5 ∨ bk = 6 ∨ bk = 7 ∨ bk = 8 ∨ bk = 9 ∨ bk = 10 ∨ bk = 11)) := by omega
            rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
              ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl | rfl⟩ |
              ⟨rfl, rfl | rfl | rfl | rfl | rfl | rfl⟩ |
              ⟨rfl, rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ |
              ⟨rfl, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ <;> simp_all
          exact List.all_eq_true.mp br2_gt1_regI_smallB ((b : ℤ), (bk : ℤ)) hB
      have hcert := E3.eval_nonneg hok (Nat.cast_nonneg (d - 13)) le_rfl le_rfl
      rwa [heval_eq _ _ _ q 0 0 h1 (by simp) (by simp)] at hcert
private lemma br2_gt1_regII_pos {d b bk : ℕ} (hd13 : 13 ≤ d) (hbk4 : 4 ≤ bk) (hbk_le : bk ≤ b) (hb_le : b ≤ d - 1)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    0 ≤ (br2Gt1RegIIE4 .q .w .v).eval τ (d : ℝ) (b : ℝ) (bk : ℝ) := by
  have heval_eq : ∀ (e1 e2 e3 : E3) (z y x : ℝ),
      e1.eval z y x = (d : ℝ) → e2.eval z y x = (b : ℝ) → e3.eval z y x = (bk : ℝ) →
      (br2Gt1RegIIE4 e1 e2 e3).eval τ z y x = (br2Gt1RegIIE4 .q .w .v).eval τ (d : ℝ) (b : ℝ) (bk : ℝ) := by
    intro e1 e2 e3 z y x h1 h2 h3
    simp only [br2Gt1RegIIE4, cdiffE3, ck1E3, E4.eval_lift, E4.eval_lin, E4.eval_sub, E4.eval_mul, E4.eval_scale,
      E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_neg, E3.eval_c, E3.eval_v, E3.eval_w, E3.eval_q, h1, h2, h3]
  by_cases hbk12 : 12 ≤ bk
  · let v : ℝ := ((bk - 12 : ℕ) : ℝ); let w : ℝ := ((b - bk : ℕ) : ℝ); let q : ℝ := ((d - b - 1 : ℕ) : ℝ)
    have hcert := E4.eval_bernT_nonneg br2_gt1_regII_bkge12 hτ0 hτ1
      (Nat.cast_nonneg (d - b - 1)) (Nat.cast_nonneg (b - bk)) (Nat.cast_nonneg (bk - 12))
    have h1 : (E3.v + E3.w + E3.c 13 + E3.q).eval q w v = (d : ℝ) := by
      simp only [E3.eval_add, E3.eval_c, E3.eval_v, E3.eval_w, E3.eval_q, Int.cast_ofNat]
      dsimp only [v, w, q]; have h : (bk - 12) + (b - bk) + 13 + (d - b - 1) = d := by omega
      exact_mod_cast h
    have h2 : (E3.v + E3.w + E3.c 12).eval q w v = (b : ℝ) := by
      simp only [E3.eval_add, E3.eval_c, E3.eval_v, E3.eval_w, Int.cast_ofNat]
      dsimp only [v, w]; have h : (bk - 12) + (b - bk) + 12 = b := by omega
      exact_mod_cast h
    have h3 : (E3.v + E3.c 12).eval q w v = (bk : ℝ) := by
      simp only [E3.eval_add, E3.eval_c, E3.eval_v, Int.cast_ofNat]
      dsimp only [v]; have h : (bk - 12) + 12 = bk := by omega
      exact_mod_cast h
    rwa [heval_eq _ _ _ q w v h1 h2 h3] at hcert
  · by_cases hb12 : 12 ≤ b
    · have hmem : (bk : ℤ) ∈ ([4, 5, 6, 7, 8, 9, 10, 11] : List ℤ) := by
        have : bk = 4 ∨ bk = 5 ∨ bk = 6 ∨ bk = 7 ∨ bk = 8 ∨ bk = 9 ∨ bk = 10 ∨ bk = 11 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have hok := List.all_eq_true.mp br2_gt1_regII_bge12 (bk : ℤ) hmem
      let w : ℝ := ((b - 12 : ℕ) : ℝ); let q : ℝ := ((d - b - 1 : ℕ) : ℝ)
      have hcert := E4.eval_bernT_nonneg hok hτ0 hτ1 (Nat.cast_nonneg (d - b - 1)) (Nat.cast_nonneg (b - 12)) le_rfl
      have h1 : (E3.w + E3.c 13 + E3.q).eval q w 0 = (d : ℝ) := by
        simp only [E3.eval_add, E3.eval_c, E3.eval_w, E3.eval_q, Int.cast_ofNat]
        dsimp only [w, q]; have h : (b - 12) + 13 + (d - b - 1) = d := by omega
        exact_mod_cast h
      have h2 : (E3.w + E3.c 12).eval q w 0 = (b : ℝ) := by
        simp only [E3.eval_add, E3.eval_c, E3.eval_w, Int.cast_ofNat]
        dsimp only [w]; have h : (b - 12) + 12 = b := by omega
        exact_mod_cast h
      rwa [heval_eq _ _ _ q w 0 h1 h2 (by simp)] at hcert
    · let q : ℝ := ((d - 13 : ℕ) : ℝ)
      have h1 : (E3.q + E3.c 13).eval q 0 0 = (d : ℝ) := by
        simp only [E3.eval_add, E3.eval_c, E3.eval_q, Int.cast_ofNat]
        dsimp only [q]; have h : (d - 13) + 13 = d := by omega
        exact_mod_cast h
      have hok : p4Nonneg (p4Bern (br2Gt1RegIIE4 (.q + .c 13) (.c (b : ℤ)) (.c (bk : ℤ))).compile) = true := by
        by_cases hA : ((b : ℤ), (bk : ℤ)) ∈ pairs4To11A
        · exact List.all_eq_true.mp br2_gt1_regII_smallA ((b : ℤ), (bk : ℤ)) hA
        · have hB : ((b : ℤ), (bk : ℤ)) ∈ pairs4To11B := by
            unfold pairs4To11A at hA; unfold pairs4To11B
            have hcases : (b = 4 ∧ bk = 4) ∨ (b = 5 ∧ (bk = 4 ∨ bk = 5)) ∨
                (b = 6 ∧ (bk = 4 ∨ bk = 5 ∨ bk = 6)) ∨
                (b = 7 ∧ (bk = 4 ∨ bk = 5 ∨ bk = 6 ∨ bk = 7)) ∨
                (b = 8 ∧ (bk = 4 ∨ bk = 5 ∨ bk = 6 ∨ bk = 7 ∨ bk = 8)) ∨
                (b = 9 ∧ (bk = 4 ∨ bk = 5 ∨ bk = 6 ∨ bk = 7 ∨ bk = 8 ∨ bk = 9)) ∨
                (b = 10 ∧ (bk = 4 ∨ bk = 5 ∨ bk = 6 ∨ bk = 7 ∨ bk = 8 ∨ bk = 9 ∨ bk = 10)) ∨
                (b = 11 ∧ (bk = 4 ∨ bk = 5 ∨ bk = 6 ∨ bk = 7 ∨ bk = 8 ∨ bk = 9 ∨ bk = 10 ∨ bk = 11)) := by omega
            rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
              ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl | rfl⟩ |
              ⟨rfl, rfl | rfl | rfl | rfl | rfl | rfl⟩ |
              ⟨rfl, rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ |
              ⟨rfl, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ <;> simp_all
          exact List.all_eq_true.mp br2_gt1_regII_smallB ((b : ℤ), (bk : ℤ)) hB
      have hcert := E4.eval_bernT_nonneg hok hτ0 hτ1 (Nat.cast_nonneg (d - 13)) le_rfl le_rfl
      rwa [heval_eq _ _ _ q 0 0 h1 (by simp) (by simp)] at hcert
theorem gap1_A4_Br2_pGT1_ge13 {d b bk : ℕ} (hd13 : 13 ≤ d) (hbk4 : 4 ≤ bk) (hbk_le : bk ≤ b) (hb_le : b ≤ d - 1)
    {t0 : ℝ} (ht0_nn : 0 ≤ t0) (ht0_lt : t0 < ((bk - 1 : ℕ) : ℝ) * (((d : ℝ) - 2) / ((b : ℝ) * ((b : ℝ) - 1)))) :
    0 ≤ gap1Br2Norm d b bk t0 (3 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd13r : (13 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd13
  have hbk4r : (4 : ℝ) ≤ (bk : ℝ) := Nat.cast_le.mpr hbk4
  have hb_ge_bk : (bk : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hbk_le
  have hb4r : (4 : ℝ) ≤ (b : ℝ) := by linarith only [hbk4r, hb_ge_bk]
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith only [hb4r]
  have hb1_pos : 0 < (b : ℝ) - 1 := by linarith only [hb4r]
  have hB1_pos : 0 < (b : ℝ) * ((b : ℝ) - 1) := by positivity
  have hdm1_pos : 0 < (d : ℝ) - 1 := by linarith only [hd13r]
  have hdm2_pos : 0 < (d : ℝ) - 2 := by linarith only [hd13r]
  let δmax : ℝ := ((d : ℝ) - 2) / ((b : ℝ) * ((b : ℝ) - 1))
  have hδmax_pos : 0 < δmax := div_pos hdm2_pos hB1_pos
  have hbm1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ b)]; norm_num
  have hbkm1 : ((bk - 1 : ℕ) : ℝ) = (bk : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ bk)]; norm_num
  have hbkm2 : ((bk - 2 : ℕ) : ℝ) = (bk : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ bk)]; norm_num
  have hbkm3 : ((bk - 3 : ℕ) : ℝ) = (bk : ℝ) - 3 := by rw [Nat.cast_sub (by omega : 3 ≤ bk)]; norm_num
  have hcdiff_eq : gap1Cof b (bk - 1) (3 / (d : ℝ)) - gap1Cof b bk (3 / (d : ℝ)) =
      (9 * (d : ℝ) - 30) * (3 * ((b : ℝ) - 1) * ((b : ℝ) - 1) + 7 * (3 * (bk : ℝ) * (bk : ℝ) - 9 * (bk : ℝ) + 7)) /
      (100 * (d : ℝ) * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1))) := by
    unfold gap1Cof gap1F
    have hbk2 : ((bk - 1 - 1 : ℕ) : ℝ) = (bk : ℝ) - 2 := by
      have h : bk - 1 - 1 = bk - 2 := by omega
      rw [h, hbkm2]
    rw [hbm1, hbkm1, hbk2]; field_simp [ne_of_gt hd_pos, ne_of_gt hb1_pos]; ring
  have hck1_eq : gap1Cof b (bk - 1) (3 / (d : ℝ)) =
      (300 * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1)) +
        (9 * (d : ℝ) - 30) * (10 * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1)) -
          3 * ((bk : ℝ) - 2) * (((b : ℝ) - 1) * ((b : ℝ) - 1)) -
          7 * ((bk : ℝ) - 2) * ((bk : ℝ) - 2) * ((bk : ℝ) - 2))) /
      (100 * (d : ℝ) * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1))) := by
    unfold gap1Cof gap1F
    have hbk2 : ((bk - 1 - 1 : ℕ) : ℝ) = (bk : ℝ) - 2 := by
      have h : bk - 1 - 1 = bk - 2 := by omega
      rw [h, hbkm2]
    rw [hbm1, hbk2]; field_simp [ne_of_gt hd_pos, ne_of_gt hb1_pos]; ring
  by_cases hreg1 : t0 ≤ δmax
  ·
    have hδ_act : gap1DeltaAct d b t0 = t0 := min_eq_left hreg1
    have hxw0 : gap1XkW d b bk t0 = (d : ℝ) - 1 := by unfold gap1XkW; rw [hδ_act]; ring
    have hxw1 : gap1Xk1W d b bk t0 = (d : ℝ) - 1 := by unfold gap1Xk1W; rw [hδ_act]; ring
    have hterm1 : - (((bk : ℝ) - 2) * δmax * (((d : ℝ) - 1) / ((d : ℝ) - 2) ^ 2)) ≤
        ((t0 - ((bk - 1 : ℕ) : ℝ) * gap1DeltaAct d b t0) / gap1XkW d b bk t0) * gap1ZubOf d b bk t0 := by
      rw [hδ_act, hxw0, hbkm1]
      rcases eq_or_lt_of_le ht0_nn with h0 | hpos
      · rw [← h0]; simp
        have : 0 ≤ (bk : ℝ) - 2 := by linarith only [hbk4r]
        positivity
      · have hlt_p : t0 < ((bk - 1 : ℕ) : ℝ) * gap1DeltaAct d b t0 := by
          rw [hδ_act, hbkm1]; nlinarith only [hbk4r, hpos]
        unfold gap1ZubOf; rw [if_pos hlt_p, hxw0, hxw1, show (d : ℝ) - 1 - 1 = (d : ℝ) - 2 by ring]
        have heq : (t0 - ((bk : ℝ) - 1) * t0) / ((d : ℝ) - 1) * (((d : ℝ) - 1) / ((d : ℝ) - 2) * (((d : ℝ) - 1) / ((d : ℝ) - 2))) =
            -(((bk : ℝ) - 2) * t0 * (((d : ℝ) - 1) / ((d : ℝ) - 2) ^ 2)) := by
          field_simp [ne_of_gt hdm1_pos, ne_of_gt hdm2_pos]; ring
        rw [heq]
        have h1 : ((bk : ℝ) - 2) * t0 ≤ ((bk : ℝ) - 2) * δmax :=
          mul_le_mul_of_nonneg_left hreg1 (by linarith only [hbk4r])
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ((d : ℝ) - 1) / ((d : ℝ) - 2) ^ 2)
        linarith only [h2]
    set B1 : ℝ := (b : ℝ) * ((b : ℝ) - 1)
    set X2 : ℝ := B1 * ((d : ℝ) - 1) - ((bk : ℝ) - 3) * ((d : ℝ) - 2)
    have hX2_pos : 0 < X2 := by
      dsimp only [X2, B1]
      have h1 : (bk : ℝ) - 3 < (b : ℝ) * ((b : ℝ) - 1) := by nlinarith only [hb_ge_bk, hbk4r]
      nlinarith only [h1, hdm1_pos, hdm2_pos, hB1_pos]
    have hx2_ge : X2 / B1 ≤ gap1Xk20 d bk t0 := by
      unfold gap1Xk20; rw [hbkm3]
      have h1 : ((bk : ℝ) - 3) * t0 ≤ ((bk : ℝ) - 3) * δmax :=
        mul_le_mul_of_nonneg_left hreg1 (by linarith only [hbk4r])
      have h2 : X2 / B1 = ((d : ℝ) - 1) - ((bk : ℝ) - 3) * δmax := by
        dsimp only [X2, δmax, B1]; field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]
      linarith only [h1, h2]
    have hck1_nn : 0 ≤ gap1Cof b (bk - 1) (3 / (d : ℝ)) := by
      unfold gap1Cof
      have hs0 : 0 ≤ ((bk - 1 - 1 : ℕ) : ℝ) / ((b - 1 : ℕ) : ℝ) := by positivity
      have hs1 : ((bk - 1 - 1 : ℕ) : ℝ) / ((b - 1 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr (by omega))
      have hf := (gap1F_nonneg_le_one hs0 hs1).1
      have h3d : 3 / (d : ℝ) ≤ 9 / 10 := by rw [div_le_div_iff₀ hd_pos (by norm_num)]; linarith only [hd13r]
      have h3d0 : 0 ≤ 3 / (d : ℝ) := by positivity
      nlinarith only [hf, h3d, h3d0]
    have hterm2 : - (δmax / (X2 / B1)) * gap1Cof b (bk - 1) (3 / (d : ℝ)) ≤
        - (t0 / gap1Xk20 d bk t0) * gap1Cof b (bk - 1) (3 / (d : ℝ)) := by
      have hdiv : t0 / gap1Xk20 d bk t0 ≤ δmax / (X2 / B1) :=
        div_le_div₀ (le_of_lt hδmax_pos) hreg1 (div_pos hX2_pos hB1_pos) hx2_ge
      have := mul_le_mul_of_nonneg_right hdiv hck1_nn
      linarith only [this]
    have hpos_num := br2_gt1_regI_pos hd13 hbk4 hbk_le hb_le
    simp only [br2Gt1RegIE3, cdiffE3, ck1E3, E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c,
      E3.eval_v, E3.eval_w, E3.eval_q, Int.cast_ofNat, Int.cast_one] at hpos_num
    unfold gap1Br2Norm
    suffices hend : 0 ≤ (gap1Cof b (bk - 1) (3 / (d : ℝ)) - gap1Cof b bk (3 / (d : ℝ))) -
        ((bk : ℝ) - 2) * δmax * (((d : ℝ) - 1) / ((d : ℝ) - 2) ^ 2) -
        (δmax / (X2 / B1)) * gap1Cof b (bk - 1) (3 / (d : ℝ)) by
      linarith only [hterm1, hterm2, hend]
    rw [hcdiff_eq, hck1_eq]
    have hδ_eq : δmax = ((d : ℝ) - 2) / B1 := rfl
    rw [hδ_eq]
    have hrew :
        (9 * (d : ℝ) - 30) * (3 * ((b : ℝ) - 1) * ((b : ℝ) - 1) + 7 * (3 * (bk : ℝ) * (bk : ℝ) - 9 * (bk : ℝ) + 7)) /
          (100 * (d : ℝ) * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1))) -
        ((bk : ℝ) - 2) * (((d : ℝ) - 2) / B1) * (((d : ℝ) - 1) / ((d : ℝ) - 2) ^ 2) -
        (((d : ℝ) - 2) / B1 / (X2 / B1)) *
          ((300 * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1)) +
            (9 * (d : ℝ) - 30) * (10 * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1)) -
              3 * ((bk : ℝ) - 2) * (((b : ℝ) - 1) * ((b : ℝ) - 1)) -
              7 * ((bk : ℝ) - 2) * ((bk : ℝ) - 2) * ((bk : ℝ) - 2))) /
            (100 * (d : ℝ) * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1)))) =
        (((9 * (d : ℝ) - 30) * (3 * ((b : ℝ) - 1) * ((b : ℝ) - 1) + 7 * (3 * (bk : ℝ) * (bk : ℝ) - 9 * (bk : ℝ) + 7)) * X2 -
            (300 * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1)) +
              (9 * (d : ℝ) - 30) * (10 * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1)) -
                3 * ((bk : ℝ) - 2) * (((b : ℝ) - 1) * ((b : ℝ) - 1)) -
                7 * ((bk : ℝ) - 2) * ((bk : ℝ) - 2) * ((bk : ℝ) - 2))) * ((d : ℝ) - 2)) * B1 * ((d : ℝ) - 2) -
          100 * (d : ℝ) * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1)) * ((bk : ℝ) - 2) * ((d : ℝ) - 1) * X2) /
        (100 * (d : ℝ) * ((b : ℝ) - 1) ^ 3 * B1 * ((d : ℝ) - 2) * X2) := by
      field_simp [ne_of_gt hd_pos, ne_of_gt hb1_pos, ne_of_gt hB1_pos, ne_of_gt hdm2_pos, ne_of_gt hX2_pos]
      ring
    rw [hrew]; exact div_nonneg hpos_num (by positivity)
  ·
    have hδ_le : δmax ≤ t0 := le_of_lt (not_le.mp hreg1)
    have hδ_act : gap1DeltaAct d b t0 = δmax := min_eq_right hδ_le
    have hlt_p : t0 < ((bk - 1 : ℕ) : ℝ) * gap1DeltaAct d b t0 := by rw [hδ_act]; exact ht0_lt
    obtain ⟨τ, hτ0, hτ1, hτ_eq⟩ := exists_tau_of_Icc hδ_le (le_of_lt ht0_lt)
    have ht0_τ : t0 = δmax * (1 + ((bk : ℝ) - 2) * τ) := by rw [hτ_eq, hbkm1]; ring
    set bm1 : ℝ := (b : ℝ) - 1
    set B1 : ℝ := (b : ℝ) * bm1
    set dm1 : ℝ := (d : ℝ) - 1
    set dm2 : ℝ := (d : ℝ) - 2
    set T0 : ℝ := dm2 + τ * (((bk : ℝ) - 2) * dm2)
    set X0 : ℝ := B1 * dm1 - ((bk : ℝ) - 1) * ((bk : ℝ) - 2) * dm2 * τ
    set X0m : ℝ := B1 * dm2 + τ * -(((bk : ℝ) - 1) * ((bk : ℝ) - 2) * dm2)
    set X1 : ℝ := B1 * dm1 + τ * -(((bk : ℝ) - 2) * ((bk : ℝ) - 2) * dm2)
    set X1m : ℝ := B1 * dm2 + τ * -(((bk : ℝ) - 2) * ((bk : ℝ) - 2) * dm2)
    set X2 : ℝ := B1 * dm1 - ((bk : ℝ) - 3) * T0
    have hs0_lt : ((bk : ℝ) - 1) * ((bk : ℝ) - 2) * dm2 < B1 * dm2 := by
      dsimp only [B1, bm1]
      exact mul_lt_mul_of_pos_right (by nlinarith only [hb_ge_bk, hbk4r]) hdm2_pos
    have hs0_nn : 0 ≤ ((bk : ℝ) - 1) * ((bk : ℝ) - 2) * dm2 := by
      have : 0 ≤ (bk : ℝ) - 1 := by linarith only [hbk4r]
      have : 0 ≤ (bk : ℝ) - 2 := by linarith only [hbk4r]
      positivity
    have hX0m_pos : 0 < X0m := by dsimp only [X0m]; nlinarith only [hs0_lt, hs0_nn, hτ1]
    have hX1m_pos : 0 < X1m := by
      dsimp only [X1m, X0m]
      have : ((bk : ℝ) - 2) * ((bk : ℝ) - 2) * dm2 ≤ ((bk : ℝ) - 1) * ((bk : ℝ) - 2) * dm2 :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hbk4r]) (le_of_lt hdm2_pos)
      nlinarith only [hX0m_pos, this, hτ0]
    have hX0_pos : 0 < X0 := by dsimp only [X0, X0m, dm1, dm2]; linarith only [hX0m_pos, hB1_pos]
    have hX2_pos : 0 < X2 := by
      dsimp only [X2, T0]
      have hT0_le : dm2 + τ * (((bk : ℝ) - 2) * dm2) ≤ ((bk : ℝ) - 1) * dm2 := by
        have : 0 ≤ ((bk : ℝ) - 2) * dm2 := mul_nonneg (by linarith only [hbk4r]) (le_of_lt hdm2_pos)
        nlinarith only [this, hτ1]
      have h1 : ((bk : ℝ) - 3) * (dm2 + τ * (((bk : ℝ) - 2) * dm2)) ≤ ((bk : ℝ) - 3) * (((bk : ℝ) - 1) * dm2) :=
        mul_le_mul_of_nonneg_left hT0_le (by linarith only [hbk4r])
      have h2 : ((bk : ℝ) - 3) * ((bk : ℝ) - 1) < B1 := by dsimp only [B1, bm1]; nlinarith only [hb_ge_bk, hbk4r]
      have h3 := mul_lt_mul_of_pos_right h2 hdm2_pos
      dsimp only [dm1, dm2]; linarith only [h1, h3, hB1_pos]
    have hδ_eq : δmax = dm2 / B1 := rfl
    have ht0_T0 : t0 = T0 / B1 := by
      rw [ht0_τ, hδ_eq]; dsimp only [T0]; field_simp [ne_of_gt hB1_pos]
    have hxw0_eq : gap1XkW d b bk t0 = X0 / B1 := by
      unfold gap1XkW; rw [hδ_act, ht0_τ, hδ_eq, hbkm1]
      field_simp [ne_of_gt hB1_pos]; dsimp only [X0, dm1, dm2]; ring
    have hxw1_eq : gap1Xk1W d b bk t0 = X1 / B1 := by
      unfold gap1Xk1W; rw [hδ_act, ht0_τ, hδ_eq, hbkm2]
      field_simp [ne_of_gt hB1_pos]; dsimp only [X1, dm1, dm2]; ring
    have hx2_eq : gap1Xk20 d bk t0 = X2 / B1 := by
      unfold gap1Xk20; rw [ht0_T0, hbkm3]; dsimp only [X2, dm1]; field_simp [ne_of_gt hB1_pos]
    have hX0_sub : X0 / B1 - 1 = X0m / B1 := by dsimp only [X0, X0m, dm1, dm2]; field_simp [ne_of_gt hB1_pos]; ring
    have hX1_sub : X1 / B1 - 1 = X1m / B1 := by dsimp only [X1, X1m, dm1, dm2]; field_simp [ne_of_gt hB1_pos]; ring
    have hpos_num := br2_gt1_regII_pos hd13 hbk4 hbk_le hb_le hτ0 hτ1
    simp only [br2Gt1RegIIE4, cdiffE3, ck1E3, E4.eval_lift, E4.eval_lin, E4.eval_sub, E4.eval_mul, E4.eval_scale,
      E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_neg, E3.eval_c, E3.eval_v, E3.eval_w, E3.eval_q,
      Int.cast_ofNat, Int.cast_one, Int.cast_neg] at hpos_num
    unfold gap1Br2Norm gap1ZubOf
    rw [if_pos hlt_p, hxw0_eq, hxw1_eq, hx2_eq, hδ_act, hX0_sub, hX1_sub, hcdiff_eq, hck1_eq, ht0_T0, hδ_eq, hbkm1]
    have hstep : (T0 / B1 - ((bk : ℝ) - 1) * (dm2 / B1)) / (X0 / B1) *
          (X0 / B1 / (X0m / B1) * (X1 / B1 / (X1m / B1))) =
        -(((bk : ℝ) - 2) * dm2 * ((1 + τ * -1) * X1) / (X0m * X1m)) := by
      have hTsub : T0 - ((bk : ℝ) - 1) * dm2 = -(((bk : ℝ) - 2) * dm2 * (1 + τ * -1)) := by
        dsimp only [T0]; ring
      field_simp [ne_of_gt hB1_pos, ne_of_gt hX0_pos, ne_of_gt hX0m_pos, ne_of_gt hX1m_pos]
      linear_combination X1 * hTsub
    rw [hstep]
    have hrew :
        (9 * (d : ℝ) - 30) * (3 * bm1 * bm1 + 7 * (3 * (bk : ℝ) * (bk : ℝ) - 9 * (bk : ℝ) + 7)) /
          (100 * (d : ℝ) * (bm1 * bm1 * bm1)) +
        -(((bk : ℝ) - 2) * dm2 * ((1 + τ * -1) * X1) / (X0m * X1m)) -
        T0 / B1 / (X2 / B1) *
          ((300 * (bm1 * bm1 * bm1) +
            (9 * (d : ℝ) - 30) * (10 * (bm1 * bm1 * bm1) - 3 * ((bk : ℝ) - 2) * (bm1 * bm1) -
              7 * ((bk : ℝ) - 2) * ((bk : ℝ) - 2) * ((bk : ℝ) - 2))) /
            (100 * (d : ℝ) * (bm1 * bm1 * bm1))) =
        (((9 * (d : ℝ) - 30) * (3 * bm1 * bm1 + 7 * (3 * (bk : ℝ) * (bk : ℝ) - 9 * (bk : ℝ) + 7)) * X2 -
            (300 * (bm1 * bm1 * bm1) +
              (9 * (d : ℝ) - 30) * (10 * (bm1 * bm1 * bm1) - 3 * ((bk : ℝ) - 2) * (bm1 * bm1) -
                7 * ((bk : ℝ) - 2) * ((bk : ℝ) - 2) * ((bk : ℝ) - 2))) * T0) * (X0m * X1m) -
          100 * (d : ℝ) * (bm1 * bm1 * bm1) * ((bk : ℝ) - 2) * dm2 * ((1 + τ * -1) * (X1 * X2))) /
        (100 * (d : ℝ) * bm1 ^ 3 * X2 * X0m * X1m) := by
      field_simp [ne_of_gt hd_pos, ne_of_gt hb1_pos, ne_of_gt hB1_pos, ne_of_gt hX2_pos, ne_of_gt hX0m_pos, ne_of_gt hX1m_pos]
      ring
    rw [hrew]; exact div_nonneg hpos_num (by positivity)
private lemma br2_le1_of_poly {d b bk : ℕ} (hd11 : 11 ≤ d) (hbk4 : 4 ≤ bk) (hbk_le : bk ≤ b)
    {t0 : ℝ} (hδ_le : ((d : ℝ) - 2) / ((b : ℝ) * ((b : ℝ) - 1)) ≤ t0)
    (hp_le : ((bk - 1 : ℕ) : ℝ) * (((d : ℝ) - 2) / ((b : ℝ) * ((b : ℝ) - 1))) ≤ t0)
    (hxw0_pos : 0 < gap1XkW d b bk t0) (hx2_pos : 0 < gap1Xk20 d bk t0)
    {mult : ℝ} (hmult_pos : 0 < mult)
    (hnum :
      let bm1 : ℝ := (b : ℝ) - 1
      let bm1_3 : ℝ := bm1 * bm1 * bm1
      let B1 : ℝ := (b : ℝ) * bm1
      let dm1 : ℝ := (d : ℝ) - 1
      let dm2 : ℝ := (d : ℝ) - 2
      let bkm1 : ℝ := (bk : ℝ) - 1
      let bkm2 : ℝ := (bk : ℝ) - 2
      let bkm3 : ℝ := (bk : ℝ) - 3
      let Ds : ℝ := mult * dm2
      let T : ℝ := mult * B1 * t0
      let X0 : ℝ := mult * B1 * dm1 + bkm1 * Ds - bkm1 * T
      let X2 : ℝ := mult * B1 * dm1 - bkm3 * T
      let cdiff := (9 * (d : ℝ) - 40) * (3 * bm1 * bm1 + 7 * (3 * (bk : ℝ) * (bk : ℝ) - 9 * (bk : ℝ) + 7))
      let ck1 := 400 * bm1_3 + (9 * (d : ℝ) - 40) * (10 * bm1_3 - 3 * bkm2 * (bm1 * bm1) - 7 * bkm2 * bkm2 * bkm2)
      0 ≤ (cdiff * X2 - ck1 * T) * X0 + 100 * (d : ℝ) * bm1_3 * ((T - bkm1 * Ds) * X2)) :
    0 ≤ gap1Br2Norm d b bk t0 (4 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb4 : 4 ≤ b := by omega
  have hb4r : (4 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb4
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith only [hb4r]
  have hb1_pos : 0 < (b : ℝ) - 1 := by linarith only [hb4r]
  have hB1_pos : 0 < (b : ℝ) * ((b : ℝ) - 1) := by positivity
  have hbm1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ b)]; norm_num
  have hbkm1 : ((bk - 1 : ℕ) : ℝ) = (bk : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ bk)]; norm_num
  have hbkm2 : ((bk - 2 : ℕ) : ℝ) = (bk : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ bk)]; norm_num
  have hbkm3 : ((bk - 3 : ℕ) : ℝ) = (bk : ℝ) - 3 := by rw [Nat.cast_sub (by omega : 3 ≤ bk)]; norm_num
  have hδ_act : gap1DeltaAct d b t0 = ((d : ℝ) - 2) / ((b : ℝ) * ((b : ℝ) - 1)) := min_eq_right hδ_le
  have hZub1 : gap1ZubOf d b bk t0 = 1 := by
    unfold gap1ZubOf; rw [hδ_act, if_neg (not_lt.mpr hp_le)]
  set bm1 : ℝ := (b : ℝ) - 1
  set B1 : ℝ := (b : ℝ) * bm1
  set dm1 : ℝ := (d : ℝ) - 1
  set dm2 : ℝ := (d : ℝ) - 2
  set Ds : ℝ := mult * dm2
  set T : ℝ := mult * B1 * t0
  set X0 : ℝ := mult * B1 * dm1 + ((bk : ℝ) - 1) * Ds - ((bk : ℝ) - 1) * T
  set X2 : ℝ := mult * B1 * dm1 - ((bk : ℝ) - 3) * T
  have hmB1_pos : 0 < mult * B1 := mul_pos hmult_pos hB1_pos
  have hxw0_eq : gap1XkW d b bk t0 = X0 / (mult * B1) := by
    unfold gap1XkW; rw [hδ_act, hbkm1]; dsimp only [X0, Ds, T, B1, dm1, dm2]
    field_simp [ne_of_gt hmult_pos, ne_of_gt hb_pos, ne_of_gt hb1_pos]; dsimp only [bm1]; ring
  have hx2_eq : gap1Xk20 d bk t0 = X2 / (mult * B1) := by
    unfold gap1Xk20; rw [hbkm3]; dsimp only [X2, T, B1, dm1]
    field_simp [ne_of_gt hmult_pos, ne_of_gt hb_pos, ne_of_gt hb1_pos]
  have hX0_pos : 0 < X0 := by rw [hxw0_eq, div_pos_iff_of_pos_right hmB1_pos] at hxw0_pos; exact hxw0_pos
  have hX2_pos : 0 < X2 := by rw [hx2_eq, div_pos_iff_of_pos_right hmB1_pos] at hx2_pos; exact hx2_pos
  have hcdiff_eq : gap1Cof b (bk - 1) (4 / (d : ℝ)) - gap1Cof b bk (4 / (d : ℝ)) =
      (9 * (d : ℝ) - 40) * (3 * bm1 * bm1 + 7 * (3 * (bk : ℝ) * (bk : ℝ) - 9 * (bk : ℝ) + 7)) /
      (100 * (d : ℝ) * (bm1 * bm1 * bm1)) := by
    unfold gap1Cof gap1F
    have hbk2 : ((bk - 1 - 1 : ℕ) : ℝ) = (bk : ℝ) - 2 := by
      have h : bk - 1 - 1 = bk - 2 := by omega
      rw [h, hbkm2]
    rw [hbm1, hbkm1, hbk2]; field_simp [ne_of_gt hd_pos, ne_of_gt hb1_pos]; ring
  have hck1_eq : gap1Cof b (bk - 1) (4 / (d : ℝ)) =
      (400 * (bm1 * bm1 * bm1) +
        (9 * (d : ℝ) - 40) * (10 * (bm1 * bm1 * bm1) - 3 * ((bk : ℝ) - 2) * (bm1 * bm1) -
          7 * ((bk : ℝ) - 2) * ((bk : ℝ) - 2) * ((bk : ℝ) - 2))) /
      (100 * (d : ℝ) * (bm1 * bm1 * bm1)) := by
    unfold gap1Cof gap1F
    have hbk2 : ((bk - 1 - 1 : ℕ) : ℝ) = (bk : ℝ) - 2 := by
      have h : bk - 1 - 1 = bk - 2 := by omega
      rw [h, hbkm2]
    rw [hbm1, hbk2]; field_simp [ne_of_gt hd_pos, ne_of_gt hb1_pos]; ring
  have ht0_T : t0 = T / (mult * B1) := by dsimp only [T]; field_simp [ne_of_gt hmB1_pos]
  have hδ_D : dm2 / B1 = Ds / (mult * B1) := by dsimp only [Ds]; field_simp [ne_of_gt hmult_pos, ne_of_gt hB1_pos]
  unfold gap1Br2Norm
  rw [hZub1, mul_one, hxw0_eq, hx2_eq, hδ_act, hcdiff_eq, hck1_eq, hbkm1, show ((d : ℝ) - 2) / ((b : ℝ) * ((b : ℝ) - 1)) = dm2 / B1 by rfl, ht0_T, hδ_D]
  have hrew :
      (9 * (d : ℝ) - 40) * (3 * bm1 * bm1 + 7 * (3 * (bk : ℝ) * (bk : ℝ) - 9 * (bk : ℝ) + 7)) /
        (100 * (d : ℝ) * (bm1 * bm1 * bm1)) +
      (T / (mult * B1) - ((bk : ℝ) - 1) * (Ds / (mult * B1))) / (X0 / (mult * B1)) -
      T / (mult * B1) / (X2 / (mult * B1)) *
        ((400 * (bm1 * bm1 * bm1) +
          (9 * (d : ℝ) - 40) * (10 * (bm1 * bm1 * bm1) - 3 * ((bk : ℝ) - 2) * (bm1 * bm1) -
            7 * ((bk : ℝ) - 2) * ((bk : ℝ) - 2) * ((bk : ℝ) - 2))) /
          (100 * (d : ℝ) * (bm1 * bm1 * bm1))) =
      (((9 * (d : ℝ) - 40) * (3 * bm1 * bm1 + 7 * (3 * (bk : ℝ) * (bk : ℝ) - 9 * (bk : ℝ) + 7)) * X2 -
          (400 * (bm1 * bm1 * bm1) +
            (9 * (d : ℝ) - 40) * (10 * (bm1 * bm1 * bm1) - 3 * ((bk : ℝ) - 2) * (bm1 * bm1) -
              7 * ((bk : ℝ) - 2) * ((bk : ℝ) - 2) * ((bk : ℝ) - 2))) * T) * X0 +
        100 * (d : ℝ) * (bm1 * bm1 * bm1) * ((T - ((bk : ℝ) - 1) * Ds) * X2)) /
      (100 * (d : ℝ) * bm1 ^ 3 * X0 * X2) := by
    field_simp [ne_of_gt hd_pos, ne_of_gt hb1_pos, ne_of_gt hmB1_pos, ne_of_gt hX0_pos, ne_of_gt hX2_pos]
    ring
  rw [hrew]; exact div_nonneg hnum (by positivity)
theorem gap1_A4_Br2_pLE1_ge11 {d m r1 r0 e k : ℕ}
    (hd11 : 11 ≤ d) (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d)
    (hr1 : r1 ≤ d - m) (hgt : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e)
    (hmk : m ≤ k) (hk4 : k ≤ d - 4)
    (hp_le : ((d - k - 1 : ℕ) : ℝ) * (((d : ℝ) - 2) / (((d - m : ℕ) : ℝ) * (((d - m : ℕ) : ℝ) - 1))) ≤
      1 - gap1Theta0 d m r1 r0 e)
    (hxw0_pos : 0 < gap1XkW d (d - m) (d - k) (1 - gap1Theta0 d m r1 r0 e))
    (hx2_pos : 0 < gap1Xk20 d (d - k) (1 - gap1Theta0 d m r1 r0 e)) :
    0 ≤ gap1Br2Norm d (d - m) (d - k) (1 - gap1Theta0 d m r1 r0 e) (4 / (d : ℝ)) := by
  let b : ℕ := d - m
  let bk : ℕ := d - k
  let t0 : ℝ := 1 - gap1Theta0 d m r1 r0 e
  have hbk4 : 4 ≤ bk := by dsimp only [bk]; omega
  have hbk_le : bk ≤ b := by dsimp only [b, bk]; omega
  have hb_le : b ≤ d - 1 := by dsimp only [b]; omega
  have hbk4r : (4 : ℝ) ≤ (bk : ℝ) := Nat.cast_le.mpr hbk4
  have hb4 : 4 ≤ b := by dsimp only [b]; omega
  have hb4r : (4 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb4
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith only [hb4r]
  have hb1_pos : 0 < (b : ℝ) - 1 := by linarith only [hb4r]
  have hdm2_pos : 0 < (d : ℝ) - 2 := by have : (11 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd11; linarith only [this]
  have hB1_pos : 0 < (b : ℝ) * ((b : ℝ) - 1) := mul_pos hb_pos hb1_pos
  have hδmax_pos : 0 < ((d : ℝ) - 2) / ((b : ℝ) * ((b : ℝ) - 1)) := div_pos hdm2_pos hB1_pos
  have hbkm1 : ((bk - 1 : ℕ) : ℝ) = (bk : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ bk)]; norm_num
  have hδ_le : ((d : ℝ) - 2) / ((b : ℝ) * ((b : ℝ) - 1)) ≤ t0 := by
    dsimp only [t0, b] at hp_le ⊢
    have h1 : 1 * (((d : ℝ) - 2) / ((b : ℝ) * ((b : ℝ) - 1))) ≤ ((bk - 1 : ℕ) : ℝ) * (((d : ℝ) - 2) / ((b : ℝ) * ((b : ℝ) - 1))) :=
      mul_le_mul_of_nonneg_right (by rw [hbkm1]; linarith only [hbk4r]) (le_of_lt hδmax_pos)
    linarith only [h1, hp_le]
  have heval_le1 : ∀ (mult : ℤ) (ed eb ebk eLo eHi : E3) (τ z y x : ℝ),
      ed.eval z y x = (d : ℝ) → eb.eval z y x = (b : ℝ) → ebk.eval z y x = (bk : ℝ) →
      eLo.eval z y x + τ * (eHi.eval z y x - eLo.eval z y x) = (mult : ℝ) * ((b : ℝ) * ((b : ℝ) - 1)) * t0 →
      (br2Le1E4 ed eb ebk eLo eHi mult).eval τ z y x =
        (((9 * (d : ℝ) - 40) * (3 * ((b : ℝ) - 1) * ((b : ℝ) - 1) + 7 * (3 * (bk : ℝ) * (bk : ℝ) - 9 * (bk : ℝ) + 7)) *
            ((mult : ℝ) * ((b : ℝ) * ((b : ℝ) - 1)) * ((d : ℝ) - 1) - ((bk : ℝ) - 3) * ((mult : ℝ) * ((b : ℝ) * ((b : ℝ) - 1)) * t0)) -
          (400 * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1)) +
            (9 * (d : ℝ) - 40) * (10 * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1)) -
              3 * ((bk : ℝ) - 2) * (((b : ℝ) - 1) * ((b : ℝ) - 1)) -
              7 * ((bk : ℝ) - 2) * ((bk : ℝ) - 2) * ((bk : ℝ) - 2))) *
            ((mult : ℝ) * ((b : ℝ) * ((b : ℝ) - 1)) * t0)) *
          ((mult : ℝ) * ((b : ℝ) * ((b : ℝ) - 1)) * ((d : ℝ) - 1) + ((bk : ℝ) - 1) * ((mult : ℝ) * ((d : ℝ) - 2)) -
            ((bk : ℝ) - 1) * ((mult : ℝ) * ((b : ℝ) * ((b : ℝ) - 1)) * t0)) +
        100 * (d : ℝ) * (((b : ℝ) - 1) * ((b : ℝ) - 1) * ((b : ℝ) - 1)) *
          ((((mult : ℝ) * ((b : ℝ) * ((b : ℝ) - 1)) * t0) - ((bk : ℝ) - 1) * ((mult : ℝ) * ((d : ℝ) - 2))) *
            ((mult : ℝ) * ((b : ℝ) * ((b : ℝ) - 1)) * ((d : ℝ) - 1) - ((bk : ℝ) - 3) * ((mult : ℝ) * ((b : ℝ) * ((b : ℝ) - 1)) * t0)))) := by
    intro mult ed eb ebk eLo eHi τ z y x h1 h2 h3 hT
    simp only [br2Le1E4, cdiffE3, ck1E3, E4.eval_lift, E4.eval_lin, E4.eval_add, E4.eval_sub, E4.eval_mul, E4.eval_scale,
      E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, Int.cast_mul, Int.cast_ofNat, Int.cast_one, h1, h2, h3, hT]
    ring
  by_cases h3b : 3 * b ≤ d
  ·
    refine br2_le1_of_poly hd11 hbk4 hbk_le hδ_le hp_le hxw0_pos hx2_pos zero_lt_one ?_
    have hT_lo : ((bk : ℝ) - 1) * ((d : ℝ) - 2) ≤ (b : ℝ) * ((b : ℝ) - 1) * t0 := by
      have h1 := mul_le_mul_of_nonneg_left hp_le (le_of_lt hB1_pos)
      rw [hbkm1] at h1
      have h2 : (b : ℝ) * ((b : ℝ) - 1) * (((bk : ℝ) - 1) * (((d : ℝ) - 2) / ((b : ℝ) * ((b : ℝ) - 1)))) =
          ((bk : ℝ) - 1) * ((d : ℝ) - 2) := by field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]
      linarith only [h1, h2]
    have hT_hi : (b : ℝ) * ((b : ℝ) - 1) * t0 ≤ (b : ℝ) * (d : ℝ) - (d : ℝ) + 1 :=
      gap1_t0_le_tRight_small3b hm3 hr1 hgt h3b
    obtain ⟨τ, hτ0, hτ1, hτ_eq⟩ := exists_tau_of_Icc hT_lo hT_hi
    let v : ℝ := ((bk - 4 : ℕ) : ℝ); let w : ℝ := ((b - bk : ℕ) : ℝ); let q : ℝ := ((d - 3 * b : ℕ) : ℝ)
    have hbk_v : (bk : ℝ) = v + 4 := by
      dsimp only [v]; have h : bk = bk - 4 + 4 := by omega
      exact_mod_cast h
    have hb_vw : (b : ℝ) = v + 4 + w := by
      dsimp only [v, w]; have h : b = (bk - 4) + 4 + (b - bk) := by omega
      exact_mod_cast h
    have hd_vwq : (d : ℝ) = 3 * (v + 4 + w) + q := by
      dsimp only [v, w, q]; have h : d = 3 * ((bk - 4) + 4 + (b - bk)) + (d - 3 * b) := by omega
      exact_mod_cast h
    have hcert := E4.eval_bernT_nonneg br2_le1_3ble hτ0 hτ1 (Nat.cast_nonneg (d - 3 * b)) (Nat.cast_nonneg (b - bk)) (Nat.cast_nonneg (bk - 4))
    have h1 : (E3.c 3 * (E3.v + E3.c 4 + E3.w) + E3.q).eval q w v = (d : ℝ) := by
      simp only [E3.eval_add, E3.eval_mul, E3.eval_c, E3.eval_v, E3.eval_w, E3.eval_q, Int.cast_ofNat]; linarith only [hd_vwq]
    have h2 : (E3.v + E3.c 4 + E3.w).eval q w v = (b : ℝ) := by
      simp only [E3.eval_add, E3.eval_c, E3.eval_v, E3.eval_w, Int.cast_ofNat]; linarith only [hb_vw]
    have h3 : (E3.v + E3.c 4).eval q w v = (bk : ℝ) := by
      simp only [E3.eval_add, E3.eval_c, E3.eval_v, Int.cast_ofNat]; linarith only [hbk_v]
    have hT : ((E3.v + E3.c 4 - E3.c 1) * (E3.c 3 * (E3.v + E3.c 4 + E3.w) + E3.q - E3.c 2)).eval q w v +
        τ * (((E3.v + E3.c 4 + E3.w) * (E3.c 3 * (E3.v + E3.c 4 + E3.w) + E3.q) -
          (E3.c 3 * (E3.v + E3.c 4 + E3.w) + E3.q) + E3.c 1).eval q w v -
          ((E3.v + E3.c 4 - E3.c 1) * (E3.c 3 * (E3.v + E3.c 4 + E3.w) + E3.q - E3.c 2)).eval q w v) =
        ((1 : ℤ) : ℝ) * ((b : ℝ) * ((b : ℝ) - 1)) * t0 := by
      simp only [E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_v, E3.eval_w, E3.eval_q, Int.cast_ofNat, Int.cast_one]
      rw [← hd_vwq, ← hb_vw, ← hbk_v, one_mul, hτ_eq]
    have hev := heval_le1 1 _ _ _ _ _ τ q w v h1 h2 h3 hT
    rw [hev] at hcert; dsimp only; norm_num at hcert ⊢; exact hcert
  ·
    have hd_lt_3b : d ≤ 3 * b - 1 := by omega
    refine br2_le1_of_poly hd11 hbk4 hbk_le hδ_le hp_le hxw0_pos hx2_pos (by norm_num : (0 : ℝ) < 3) ?_
    have hT_lo : 3 * ((bk : ℝ) - 1) * ((d : ℝ) - 2) ≤ 3 * ((b : ℝ) * ((b : ℝ) - 1)) * t0 := by
      have h1 := mul_le_mul_of_nonneg_left hp_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (le_of_lt hB1_pos))
      rw [hbkm1] at h1
      have h2 : 3 * ((b : ℝ) * ((b : ℝ) - 1)) * (((bk : ℝ) - 1) * (((d : ℝ) - 2) / ((b : ℝ) * ((b : ℝ) - 1)))) =
          3 * ((bk : ℝ) - 1) * ((d : ℝ) - 2) := by field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]
      linarith only [h1, h2]
    have hT_hi : 3 * ((b : ℝ) * ((b : ℝ) - 1)) * t0 ≤ 3 * (b : ℝ) * (d : ℝ) - (d : ℝ) - 4 * (b : ℝ) + 1 := by
      have h1 := gap1_t0_le_tRight_large3b hm1 hm3 hr1 hgt
      dsimp only [b, t0] at h1 ⊢; linarith only [h1]
    obtain ⟨τ, hτ0, hτ1, hτ_eq⟩ := exists_tau_of_Icc hT_lo hT_hi
    have hT_of_eval : ∀ (ed eb ebk : E3) (z y x : ℝ),
        ed.eval z y x = (d : ℝ) → eb.eval z y x = (b : ℝ) → ebk.eval z y x = (bk : ℝ) →
        (E3.c 3 * (ebk - E3.c 1) * (ed - E3.c 2)).eval z y x +
          τ * ((E3.c 3 * eb * ed - ed - E3.c 4 * eb + E3.c 1).eval z y x -
            (E3.c 3 * (ebk - E3.c 1) * (ed - E3.c 2)).eval z y x) =
          ((3 : ℤ) : ℝ) * ((b : ℝ) * ((b : ℝ) - 1)) * t0 := by
      intro ed eb ebk z y x h1 h2 h3
      simp only [E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, Int.cast_ofNat, Int.cast_one, h1, h2, h3]
      rw [hτ_eq]
    by_cases hbk11 : 11 ≤ bk
    · have hd_lo : (b : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (show b + 1 ≤ d by omega)
      have hd_hi : (d : ℝ) ≤ 3 * (b : ℝ) - 1 := by
        have h : d + 1 ≤ 3 * b := by omega
        have hc : (d : ℝ) + 1 ≤ 3 * (b : ℝ) := by exact_mod_cast h
        linarith only [hc]
      obtain ⟨σ, hσ0, hσ1, hσ_eq⟩ := exists_tau_of_Icc hd_lo hd_hi
      let v : ℝ := ((bk - 11 : ℕ) : ℝ); let w : ℝ := ((b - bk : ℕ) : ℝ)
      have hbk_v : (bk : ℝ) = v + 11 := by
        dsimp only [v]; have h : bk = bk - 11 + 11 := by omega
        exact_mod_cast h
      have hb_vw : (b : ℝ) = v + 11 + w := by
        dsimp only [v, w]; have h : b = (bk - 11) + 11 + (b - bk) := by omega
        exact_mod_cast h
      have hcert := E4.eval_bernTZ_nonneg br2_le1_3bgt_bkge11 hτ0 hτ1 hσ0 hσ1 (Nat.cast_nonneg (b - bk)) (Nat.cast_nonneg (bk - 11))
      have h1 : ((E3.v + E3.c 11 + E3.w + E3.c 1) + (E3.c 2 * (E3.v + E3.c 11 + E3.w) - E3.c 2) * E3.q).eval σ w v = (d : ℝ) := by
        simp only [E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_v, E3.eval_w, E3.eval_q, Int.cast_ofNat, Int.cast_one]
        rw [← hb_vw, hσ_eq]; ring
      have h2 : (E3.v + E3.c 11 + E3.w).eval σ w v = (b : ℝ) := by
        simp only [E3.eval_add, E3.eval_c, E3.eval_v, E3.eval_w, Int.cast_ofNat]; linarith only [hb_vw]
      have h3 : (E3.v + E3.c 11).eval σ w v = (bk : ℝ) := by
        simp only [E3.eval_add, E3.eval_c, E3.eval_v, Int.cast_ofNat]; linarith only [hbk_v]
      have hev := heval_le1 3 _ _ _ _ _ τ σ w v h1 h2 h3 (hT_of_eval _ _ _ σ w v h1 h2 h3)
      rw [hev] at hcert; dsimp only; norm_num at hcert ⊢; exact hcert
    · by_cases hb11 : 11 ≤ b
      · have hmem : (bk : ℤ) ∈ ([4, 5, 6, 7, 8, 9, 10] : List ℤ) := by
          have : bk = 4 ∨ bk = 5 ∨ bk = 6 ∨ bk = 7 ∨ bk = 8 ∨ bk = 9 ∨ bk = 10 := by omega
          rcases this with h | h | h | h | h | h | h <;> simp [h]
        have hok := List.all_eq_true.mp br2_le1_3bgt_bge11 (bk : ℤ) hmem
        have hd_lo : (b : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (show b + 1 ≤ d by omega)
        have hd_hi : (d : ℝ) ≤ 3 * (b : ℝ) - 1 := by
          have h : d + 1 ≤ 3 * b := by omega
          have hc : (d : ℝ) + 1 ≤ 3 * (b : ℝ) := by exact_mod_cast h
          linarith only [hc]
        obtain ⟨σ, hσ0, hσ1, hσ_eq⟩ := exists_tau_of_Icc hd_lo hd_hi
        let w : ℝ := ((b - 11 : ℕ) : ℝ)
        have hb_w : (b : ℝ) = w + 11 := by
          dsimp only [w]; have h : b = b - 11 + 11 := by omega
          exact_mod_cast h
        have hcert := E4.eval_bernTZ_nonneg hok hτ0 hτ1 hσ0 hσ1 (Nat.cast_nonneg (b - 11)) le_rfl
        have h1 : ((E3.w + E3.c 11 + E3.c 1) + (E3.c 2 * (E3.w + E3.c 11) - E3.c 2) * E3.q).eval σ w 0 = (d : ℝ) := by
          simp only [E3.eval_add, E3.eval_sub, E3.eval_mul, E3.eval_c, E3.eval_w, E3.eval_q, Int.cast_ofNat, Int.cast_one]
          rw [← hb_w, hσ_eq]; ring
        have h2 : (E3.w + E3.c 11).eval σ w 0 = (b : ℝ) := by
          simp only [E3.eval_add, E3.eval_c, E3.eval_w, Int.cast_ofNat]; linarith only [hb_w]
        have h3 : (E3.c (bk : ℤ)).eval σ w 0 = (bk : ℝ) := by simp
        have hev := heval_le1 3 _ _ _ _ _ τ σ w 0 h1 h2 h3 (hT_of_eval _ _ _ σ w 0 h1 h2 h3)
        rw [hev] at hcert; dsimp only; norm_num at hcert ⊢; exact hcert
      · by_cases hb10 : b = 10
        · have hmem : (bk : ℤ) ∈ ([4, 5, 6, 7, 8, 9, 10] : List ℤ) := by
            have : bk = 4 ∨ bk = 5 ∨ bk = 6 ∨ bk = 7 ∨ bk = 8 ∨ bk = 9 ∨ bk = 10 := by omega
            rcases this with h | h | h | h | h | h | h <;> simp [h]
          have hb_r : (b : ℝ) = 10 := by exact_mod_cast hb10
          by_cases hd12 : 12 ≤ d
          · have hok := List.all_eq_true.mp br2_le1_3bgt_b10_ge12 (bk : ℤ) hmem
            have hd_lo : (12 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd12
            have hd_hi : (d : ℝ) ≤ 29 := by exact_mod_cast (show d ≤ 29 by omega)
            obtain ⟨σ, hσ0, hσ1, hσ_eq⟩ := exists_tau_of_Icc hd_lo hd_hi
            have hcert := E4.eval_bernTZ_nonneg hok hτ0 hτ1 hσ0 hσ1 le_rfl le_rfl
            have h1 : (E3.c 12 + E3.c 17 * E3.q).eval σ 0 0 = (d : ℝ) := by
              simp only [E3.eval_add, E3.eval_mul, E3.eval_c, E3.eval_q, Int.cast_ofNat]; linarith only [hσ_eq]
            have h2 : (E3.c 10).eval σ 0 0 = (b : ℝ) := by simp [hb_r]
            have h3 : (E3.c (bk : ℤ)).eval σ 0 0 = (bk : ℝ) := by simp
            have hev := heval_le1 3 _ _ _ _ _ τ σ 0 0 h1 h2 h3 (hT_of_eval _ _ _ σ 0 0 h1 h2 h3)
            rw [hev] at hcert; dsimp only; norm_num at hcert ⊢; exact hcert
          · have hd11e : d = 11 := by omega
            have hd_r : (d : ℝ) = 11 := by exact_mod_cast hd11e
            have hok := List.all_eq_true.mp br2_le1_3bgt_b10_d11 (bk : ℤ) hmem
            have hcert := E4.eval_bernT_nonneg hok hτ0 hτ1 le_rfl le_rfl le_rfl
            have h1 : (E3.c 11).eval 0 0 0 = (d : ℝ) := by simp [hd_r]
            have h2 : (E3.c 10).eval 0 0 0 = (b : ℝ) := by simp [hb_r]
            have h3 : (E3.c (bk : ℤ)).eval 0 0 0 = (bk : ℝ) := by simp
            have hev := heval_le1 3 _ _ _ _ _ τ 0 0 0 h1 h2 h3 (hT_of_eval _ _ _ 0 0 0 h1 h2 h3)
            rw [hev] at hcert; dsimp only; norm_num at hcert ⊢; exact hcert
        ·
          have hd_lo : (11 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd11
          have hd_hi : (d : ℝ) ≤ 3 * (b : ℝ) - 1 := by
            have h : d + 1 ≤ 3 * b := by omega
            have hc : (d : ℝ) + 1 ≤ 3 * (b : ℝ) := by exact_mod_cast h
            linarith only [hc]
          obtain ⟨σ, hσ0, hσ1, hσ_eq⟩ := exists_tau_of_Icc hd_lo hd_hi
          have hok : p4Nonneg ((p4Bern (br2Le1E4 (E3.c 11 + E3.c (3 * (b : ℤ) - 1 - 11) * E3.q) (.c (b : ℤ)) (.c (bk : ℤ))
              (.c 3 * (.c (bk : ℤ) - .c 1) * (E3.c 11 + E3.c (3 * (b : ℤ) - 1 - 11) * E3.q - .c 2))
              (.c 3 * .c (b : ℤ) * (E3.c 11 + E3.c (3 * (b : ℤ) - 1 - 11) * E3.q) -
                (E3.c 11 + E3.c (3 * (b : ℤ) - 1 - 11) * E3.q) - .c 4 * .c (b : ℤ) + .c 1) 3).compile).map p3Bern) = true := by
            have hAB : ∀ x y : ℕ, 4 ≤ y → y ≤ x → x ≤ 9 →
                ((x : ℤ), (y : ℤ)) ∈ pairs4To9A ∨ ((x : ℤ), (y : ℤ)) ∈ pairs4To9B := by
              intro x y hy hyx hx
              have hx' : x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 := by omega
              rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl <;>
                (have hy' : y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 := by omega) <;>
                rcases hy' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pairs4To9A, pairs4To9B] <;> omega
            rcases hAB b bk hbk4 hbk_le (by omega) with hA | hB
            · exact List.all_eq_true.mp br2_le1_3bgt_smallA ((b : ℤ), (bk : ℤ)) hA
            · exact List.all_eq_true.mp br2_le1_3bgt_smallB ((b : ℤ), (bk : ℤ)) hB
          have hcert := E4.eval_bernTZ_nonneg hok hτ0 hτ1 hσ0 hσ1 le_rfl le_rfl
          have h1 : (E3.c 11 + E3.c (3 * (b : ℤ) - 1 - 11) * E3.q).eval σ 0 0 = (d : ℝ) := by
            simp only [E3.eval_add, E3.eval_mul, E3.eval_c, E3.eval_q, Int.cast_sub, Int.cast_mul,
              Int.cast_ofNat, Int.cast_one, Int.cast_natCast]
            linarith only [hσ_eq]
          have h2 : (E3.c (b : ℤ)).eval σ 0 0 = (b : ℝ) := by simp
          have h3 : (E3.c (bk : ℤ)).eval σ 0 0 = (bk : ℝ) := by simp
          have hev := heval_le1 3 _ _ _ _ _ τ σ 0 0 h1 h2 h3 (hT_of_eval _ _ _ σ 0 0 h1 h2 h3)
          rw [hev] at hcert; dsimp only; norm_num at hcert ⊢; exact hcert
end A4Br2Generic
section A4Br2Finite
private def checkA4G (d b a c D gNum : ℤ) (src : ℕ) (isLe1 : Bool) : Bool :=
  let Ua := D * (d - 1) - (b - 2) * a
  let Ub1 := D * (d - 2) - (b - 2) * c
  let X0a := D * (d - 1) - (b - 1) * a
  let trN := if isLe1 then min D X0a else D
  if 0 ≤ trN && 0 < Ub1 then
    if src == 0 then
      (if isLe1 then 4000 else 3000) ≤ gNum * d
    else if src == 1 then
      1000 * trN ≤ gNum * Ub1
    else if src == 2 then
      if c ≤ D then
        let A1 := D * (d - 2) - (b - 3) * c
        let A2 := 2 * D * (d - 2) - (b - 4) * c
        0 < A1 && 0 < A2 && 2000 * trN * (A1 * A2 + (b - 3) * Ua * Ub1) ≤ gNum * (b - 1) * Ub1 * A1 * A2
      else
        let A1 := D * (2 * d - 3) - (2 * b - 5) * c
        let A2 := D * (2 * d - 3) - (b - 3) * c
        0 < A1 && 0 < A2 && 2000 * trN * (A1 * A2 + 2 * (b - 3) * Ua * Ub1) ≤ gNum * (b - 1) * Ub1 * A1 * A2
    else false
  else false
private def a4FinPolyE1 (d b bk : ℤ) (kind : ℕ) (a c D gNum : ℤ) : E1 :=
  let bm1 := b - 1
  let B1 := b * bm1
  let Sc := 10000 * bm1 * bm1 * bm1
  let cdiffS := (900 - gNum) * (3 * bm1 * bm1 + 7 * (3 * bk * bk - 9 * bk + 7))
  let ck1S := 10 * gNum * bm1 * bm1 * bm1 +
    (900 - gNum) * (10 * bm1 * bm1 * bm1 - 3 * (bk - 2) * bm1 * bm1 - 7 * (bk - 2) * (bk - 2) * (bk - 2))
  let T : E1 := .c a + .c (c - a) * .x
  let X2 : E1 := .c (D * (d - 1)) - .c (bk - 3) * T
  if kind == 0 then
    (.c cdiffS * X2 - .c ck1S * T) * .c (D * (d - 2) * (d - 2)) -
      .c (Sc * (bk - 2) * (d - 1)) * (T * X2)
  else if kind == 1 then
    let BD := B1 * D
    let ds := D * (d - 2)
    let Ts : E1 := .c B1 * T
    let Tm : E1 := Ts - .c ds
    let X0m : E1 := .c (BD * (d - 2)) - .c (bk - 1) * Tm
    let X1 : E1 := .c (BD * (d - 1)) - .c (bk - 2) * Tm
    let X1m : E1 := .c (BD * (d - 2)) - .c (bk - 2) * Tm
    (.c cdiffS * X2 - .c ck1S * T) * (X0m * X1m) + .c Sc * ((Ts - .c ((bk - 1) * ds)) * (X1 * X2))
  else
    let BD := B1 * D
    let ds := D * (d - 2)
    let Ts : E1 := .c B1 * T
    let Tm : E1 := Ts - .c ds
    let X0 : E1 := .c (BD * (d - 1)) - .c (bk - 1) * Tm
    (.c cdiffS * X2 - .c ck1S * T) * X0 + .c Sc * ((Ts - .c ((bk - 1) * ds)) * X2)
private def checkA4Intv (d b bk : ℤ) (kind : ℕ) (a c D gNum : ℤ) (src : ℕ) (isLe1 : Bool) : Bool :=
  let B1 := b * (b - 1)
  let BD := B1 * D
  let ds := D * (d - 2)
  let baseOk := 0 < D && 0 ≤ a && a ≤ c && gNum < 900 &&
    (bk - 3) * c < D * (d - 1) && checkA4G d b a c D gNum src isLe1
  let kindOk :=
    if kind == 0 then
      (isLe1 == false) && c * B1 ≤ ds
    else if kind == 1 then
      (isLe1 == false) && ds ≤ a * B1 && c * B1 ≤ (bk - 1) * ds &&
        (bk - 1) * (B1 * c - ds) < BD * (d - 2) &&
        (bk - 2) * (B1 * c - ds) < BD * (d - 2)
    else if kind == 2 then
      isLe1 && (bk - 1) * ds ≤ a * B1 &&
        (bk - 1) * (B1 * c - ds) < BD * (d - 1)
    else false
  baseOk && kindOk && p1Nonneg (p1Bern (a4FinPolyE1 d b bk kind a c D gNum).compile)
private def checkA4ChainAux (d b bk : ℤ) (curNum curDen hiNum hiDen : ℤ) (isLe1 : Bool) :
    List (ℕ × ℤ × ℤ × ℤ × ℤ × ℕ) → Bool
  | [] => hiNum * curDen ≤ curNum * hiDen
  | (kind, a, c, D, gNum, src) :: rest =>
      a * curDen ≤ curNum * D &&
      checkA4Intv d b bk kind a c D gNum src isLe1 &&
      checkA4ChainAux d b bk c D hiNum hiDen isLe1 rest
private def checkA4Chain (d b bk : ℤ) (loNum loDen hiNum hiDen : ℤ) (isLe1 : Bool)
    (ch : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℕ)) : Bool :=
  match ch with
  | [] => hiNum * loDen < loNum * hiDen
  | _ => checkA4ChainAux d b bk loNum loDen hiNum hiDen isLe1 ch
private def checkA4Gt1Row (d : ℤ) (row : ℤ × ℤ × List (ℕ × ℤ × ℤ × ℤ × ℤ × ℕ)) : Bool :=
  let (b, bk, ch) := row
  let (rNum, rDen) := if 3 * b ≤ d then (b * d - d + 1, b * (b - 1)) else (3 * b * d - d - 4 * b + 1, 3 * b * (b - 1))
  let (pNum, pDen) := ((bk - 1) * (d - 2), b * (b - 1))
  let (hiNum, hiDen) := if rNum * pDen ≤ pNum * rDen then (rNum, rDen) else (pNum, pDen)
  checkA4Chain d b bk 0 1 hiNum hiDen false ch
private def checkA4Le1Row (d : ℤ) (row : ℤ × ℤ × List (ℤ × ℤ × ℤ × ℤ × ℕ)) : Bool :=
  let (b, bk, ch) := row
  let (loNum, loDen) := ((bk - 1) * (d - 2), b * (b - 1))
  let (hiNum, hiDen) := if 3 * b ≤ d then (b * d - d + 1, b * (b - 1)) else (3 * b * d - d - 4 * b + 1, 3 * b * (b - 1))
  checkA4Chain d b bk loNum loDen hiNum hiDen true (ch.map fun (a, c, D, g, s) => (2, a, c, D, g, s))
private def checkA4Gt1Table (d : ℕ) (tbl : List (ℤ × ℤ × List (ℕ × ℤ × ℤ × ℤ × ℤ × ℕ))) : Bool :=
  (List.range' 4 (d - 4)).all fun b =>
    (List.range' 4 (b - 3)).all fun bk =>
      match tbl.find? (fun r => r.1 == (b : ℤ) && r.2.1 == (bk : ℤ)) with
      | some r => checkA4Gt1Row (d : ℤ) r
      | none => false
private def checkA4Le1Table (d : ℕ) (tbl : List (ℤ × ℤ × List (ℤ × ℤ × ℤ × ℤ × ℕ))) : Bool :=
  (List.range' 4 (d - 4)).all fun b =>
    (List.range' 4 (b - 3)).all fun bk =>
      match tbl.find? (fun r => r.1 == (b : ℤ) && r.2.1 == (bk : ℤ)) with
      | some r => checkA4Le1Row (d : ℤ) r
      | none => false
private def a4Gt1TableD8 : List (ℤ × ℤ × List (ℕ × ℤ × ℤ × ℤ × ℤ × ℕ)) := [
  (4, 4, [(0, 0, 1, 2, 200, 1), (1, 1, 3, 2, 305, 2)]),
  (5, 4, [(0, 0, 3, 10, 197, 1), (1, 3, 9, 10, 283, 2)]),
  (5, 5, [(0, 0, 3, 10, 197, 1), (1, 3, 12, 10, 373, 2)]),
  (6, 4, [(0, 0, 1, 5, 193, 1), (1, 1, 3, 5, 276, 2)]),
  (6, 5, [(0, 0, 1, 5, 193, 1), (1, 1, 4, 5, 342, 2)]),
  (6, 6, [(0, 0, 1, 5, 193, 1), (1, 1, 5, 5, 375, 0)]),
  (7, 4, [(0, 0, 1, 7, 190, 1), (1, 1, 2, 7, 219, 1), (1, 2, 3, 7, 249, 2)]),
  (7, 5, [(0, 0, 1, 7, 190, 1), (1, 2, 5, 14, 238, 1), (1, 5, 8, 14, 289, 2)]),
  (7, 6, [(0, 0, 1, 7, 190, 1), (1, 1, 3, 7, 260, 1), (1, 3, 5, 7, 347, 2)]),
  (7, 7, [(0, 0, 1, 7, 190, 1), (1, 2, 7, 14, 286, 1), (1, 7, 12, 14, 375, 0)]),
]
private def a4Gt1TableD9 : List (ℤ × ℤ × List (ℕ × ℤ × ℤ × ℤ × ℤ × ℕ)) := [
  (4, 4, [(0, 0, 7, 12, 172, 1), (1, 7, 21, 12, 262, 2)]),
  (5, 4, [(0, 0, 7, 20, 169, 1), (1, 7, 21, 20, 241, 2)]),
  (5, 5, [(0, 0, 7, 20, 169, 1), (1, 7, 28, 20, 321, 2)]),
  (6, 4, [(0, 0, 7, 30, 165, 1), (1, 7, 21, 30, 233, 2)]),
  (6, 5, [(0, 0, 7, 30, 165, 1), (1, 7, 28, 30, 289, 2)]),
  (6, 6, [(0, 0, 7, 30, 165, 1), (1, 7, 35, 30, 334, 0)]),
  (7, 4, [(0, 0, 1, 6, 163, 1), (1, 1, 3, 6, 223, 1)]),
  (7, 5, [(0, 0, 1, 6, 163, 1), (1, 1, 4, 6, 273, 1)]),
  (7, 6, [(0, 0, 1, 6, 163, 1), (1, 1, 5, 6, 334, 0)]),
  (7, 7, [(0, 0, 1, 6, 163, 1), (1, 1, 6, 6, 334, 0)]),
  (8, 4, [(0, 0, 1, 8, 160, 1), (1, 1, 3, 8, 211, 1)]),
  (8, 5, [(0, 0, 1, 8, 160, 1), (1, 1, 4, 8, 250, 1)]),
  (8, 6, [(0, 0, 1, 8, 160, 1), (1, 1, 5, 8, 308, 1)]),
  (8, 7, [(0, 0, 1, 8, 160, 1), (1, 1, 6, 8, 334, 0)]),
  (8, 8, [(0, 0, 1, 8, 160, 1), (1, 1, 7, 8, 334, 0)]),
]
private def a4Gt1TableD10 : List (ℤ × ℤ × List (ℕ × ℤ × ℤ × ℤ × ℤ × ℕ)) := [
  (4, 4, [(0, 0, 2, 3, 150, 1), (1, 2, 6, 3, 229, 2)]),
  (5, 4, [(0, 0, 2, 5, 148, 1), (1, 2, 6, 5, 211, 2)]),
  (5, 5, [(0, 0, 2, 5, 148, 1), (1, 2, 8, 5, 282, 2)]),
  (6, 4, [(0, 0, 4, 15, 145, 1), (1, 4, 12, 15, 202, 2)]),
  (6, 5, [(0, 0, 4, 15, 145, 1), (1, 4, 16, 15, 252, 2)]),
  (6, 6, [(0, 0, 4, 15, 145, 1), (1, 4, 20, 15, 300, 0)]),
  (7, 4, [(0, 0, 4, 21, 142, 1), (1, 4, 12, 21, 195, 1)]),
  (7, 5, [(0, 0, 4, 21, 142, 1), (1, 4, 16, 21, 238, 2)]),
  (7, 6, [(0, 0, 4, 21, 142, 1), (1, 4, 20, 21, 298, 2)]),
  (7, 7, [(0, 0, 4, 21, 142, 1), (1, 4, 24, 21, 300, 0)]),
  (8, 4, [(0, 0, 1, 7, 140, 1), (1, 1, 3, 7, 185, 1)]),
  (8, 5, [(0, 0, 1, 7, 140, 1), (1, 1, 4, 7, 219, 1)]),
  (8, 6, [(0, 0, 1, 7, 140, 1), (1, 1, 5, 7, 270, 1)]),
  (8, 7, [(0, 0, 1, 7, 140, 1), (1, 1, 6, 7, 300, 0)]),
  (8, 8, [(0, 0, 1, 7, 140, 1), (1, 1, 7, 7, 300, 0)]),
  (9, 4, [(0, 0, 1, 9, 139, 1), (1, 1, 3, 9, 177, 1)]),
  (9, 5, [(0, 0, 1, 9, 139, 1), (1, 1, 4, 9, 205, 1)]),
  (9, 6, [(0, 0, 1, 9, 139, 1), (1, 1, 5, 9, 244, 1)]),
  (9, 7, [(0, 0, 1, 9, 139, 1), (1, 1, 6, 9, 300, 0)]),
  (9, 8, [(0, 0, 1, 9, 139, 1), (1, 1, 7, 9, 300, 0)]),
  (9, 9, [(0, 0, 1, 9, 139, 1), (1, 1, 8, 9, 300, 0)]),
]
private def a4Gt1TableD11 : List (ℤ × ℤ × List (ℕ × ℤ × ℤ × ℤ × ℤ × ℕ)) := [
  (4, 4, [(0, 0, 3, 4, 134, 1), (1, 3, 9, 4, 204, 2)]),
  (5, 4, [(0, 0, 9, 20, 131, 1), (1, 9, 27, 20, 188, 2)]),
  (5, 5, [(0, 0, 9, 20, 131, 1), (1, 9, 36, 20, 252, 2)]),
  (6, 4, [(0, 0, 3, 10, 129, 1), (1, 3, 9, 10, 178, 2)]),
  (6, 5, [(0, 0, 3, 10, 129, 1), (1, 3, 12, 10, 225, 2)]),
  (6, 6, [(0, 0, 3, 10, 129, 1), (1, 3, 15, 10, 273, 0)]),
  (7, 4, [(0, 0, 3, 14, 127, 1), (1, 3, 9, 14, 173, 1)]),
  (7, 5, [(0, 0, 3, 14, 127, 1), (1, 3, 12, 14, 210, 2)]),
  (7, 6, [(0, 0, 3, 14, 127, 1), (1, 3, 15, 14, 265, 2)]),
  (7, 7, [(0, 0, 3, 14, 127, 1), (1, 3, 18, 14, 273, 0)]),
  (8, 4, [(0, 0, 9, 56, 125, 1), (1, 9, 27, 56, 164, 1)]),
  (8, 5, [(0, 0, 9, 56, 125, 1), (1, 9, 36, 56, 195, 1)]),
  (8, 6, [(0, 0, 9, 56, 125, 1), (1, 9, 45, 56, 240, 1)]),
  (8, 7, [(0, 0, 9, 56, 125, 1), (1, 9, 54, 56, 273, 0)]),
  (8, 8, [(0, 0, 9, 56, 125, 1), (1, 9, 63, 56, 273, 0)]),
  (9, 4, [(0, 0, 1, 8, 124, 1), (1, 1, 3, 8, 157, 1)]),
  (9, 5, [(0, 0, 1, 8, 124, 1), (1, 1, 4, 8, 182, 1)]),
  (9, 6, [(0, 0, 1, 8, 124, 1), (1, 1, 5, 8, 217, 1)]),
  (9, 7, [(0, 0, 1, 8, 124, 1), (1, 1, 6, 8, 267, 1)]),
  (9, 8, [(0, 0, 1, 8, 124, 1), (1, 1, 7, 8, 273, 0)]),
  (9, 9, [(0, 0, 1, 8, 124, 1), (1, 1, 8, 8, 273, 0)]),
  (10, 4, [(0, 0, 1, 10, 122, 1), (1, 1, 3, 10, 152, 1)]),
  (10, 5, [(0, 0, 1, 10, 122, 1), (1, 1, 4, 10, 173, 1)]),
  (10, 6, [(0, 0, 1, 10, 122, 1), (1, 1, 5, 10, 200, 1)]),
  (10, 7, [(0, 0, 1, 10, 122, 1), (1, 1, 6, 10, 239, 1)]),
  (10, 8, [(0, 0, 1, 10, 122, 1), (1, 1, 7, 10, 273, 0)]),
  (10, 9, [(0, 0, 1, 10, 122, 1), (1, 1, 8, 10, 273, 0)]),
  (10, 10, [(0, 0, 1, 10, 122, 1), (1, 1, 9, 10, 273, 0)]),
]
private def a4Gt1TableD12 : List (ℤ × ℤ × List (ℕ × ℤ × ℤ × ℤ × ℤ × ℕ)) := [
  (4, 4, [(0, 0, 5, 6, 120, 1), (1, 5, 15, 6, 184, 2)]),
  (5, 4, [(0, 0, 1, 2, 118, 1), (1, 1, 3, 2, 170, 2)]),
  (5, 5, [(0, 0, 1, 2, 118, 1), (1, 1, 4, 2, 227, 2)]),
  (6, 4, [(0, 0, 1, 3, 116, 1), (1, 1, 3, 3, 159, 2)]),
  (6, 5, [(0, 0, 1, 3, 116, 1), (1, 1, 4, 3, 203, 2)]),
  (6, 6, [(0, 0, 1, 3, 116, 1), (1, 1, 5, 3, 250, 0)]),
  (7, 4, [(0, 0, 5, 21, 114, 1), (1, 5, 15, 21, 155, 2)]),
  (7, 5, [(0, 0, 5, 21, 114, 1), (1, 5, 20, 21, 187, 2)]),
  (7, 6, [(0, 0, 5, 21, 114, 1), (1, 5, 25, 21, 239, 2)]),
  (7, 7, [(0, 0, 5, 21, 114, 1), (1, 5, 30, 21, 250, 0)]),
  (8, 4, [(0, 0, 5, 28, 112, 1), (1, 5, 15, 28, 148, 1)]),
  (8, 5, [(0, 0, 5, 28, 112, 1), (1, 5, 20, 28, 175, 1)]),
  (8, 6, [(0, 0, 5, 28, 112, 1), (1, 5, 25, 28, 216, 1)]),
  (8, 7, [(0, 0, 5, 28, 112, 1), (1, 5, 30, 28, 250, 0)]),
  (8, 8, [(0, 0, 5, 28, 112, 1), (1, 5, 35, 28, 250, 0)]),
  (9, 4, [(0, 0, 5, 36, 111, 1), (1, 5, 15, 36, 142, 1)]),
  (9, 5, [(0, 0, 5, 36, 111, 1), (1, 5, 20, 36, 164, 1)]),
  (9, 6, [(0, 0, 5, 36, 111, 1), (1, 5, 25, 36, 195, 1)]),
  (9, 7, [(0, 0, 5, 36, 111, 1), (1, 5, 30, 36, 240, 1)]),
  (9, 8, [(0, 0, 5, 36, 111, 1), (1, 5, 35, 36, 250, 0)]),
  (9, 9, [(0, 0, 5, 36, 111, 1), (1, 5, 40, 36, 250, 0)]),
  (10, 4, [(0, 0, 1, 9, 110, 1), (1, 1, 3, 9, 137, 1)]),
  (10, 5, [(0, 0, 1, 9, 110, 1), (1, 1, 4, 9, 156, 1)]),
  (10, 6, [(0, 0, 1, 9, 110, 1), (1, 1, 5, 9, 180, 1)]),
  (10, 7, [(0, 0, 1, 9, 110, 1), (1, 1, 6, 9, 215, 1)]),
  (10, 8, [(0, 0, 1, 9, 110, 1), (1, 1, 7, 9, 250, 0)]),
  (10, 9, [(0, 0, 1, 9, 110, 1), (1, 1, 8, 9, 250, 0)]),
  (10, 10, [(0, 0, 1, 9, 110, 1), (1, 1, 9, 9, 250, 0)]),
  (11, 4, [(0, 0, 1, 11, 109, 1), (1, 1, 3, 11, 133, 1)]),
  (11, 5, [(0, 0, 1, 11, 109, 1), (1, 1, 4, 11, 149, 1)]),
  (11, 6, [(0, 0, 1, 11, 109, 1), (1, 1, 5, 11, 170, 1)]),
  (11, 7, [(0, 0, 1, 11, 109, 1), (1, 1, 6, 11, 197, 1)]),
  (11, 8, [(0, 0, 1, 11, 109, 1), (1, 1, 7, 11, 235, 1)]),
  (11, 9, [(0, 0, 1, 11, 109, 1), (1, 1, 8, 11, 250, 0)]),
  (11, 10, [(0, 0, 1, 11, 109, 1), (1, 1, 9, 11, 250, 0)]),
  (11, 11, [(0, 0, 1, 11, 109, 1), (1, 1, 10, 11, 250, 0)]),
]
private def a4Le1TableD8 : List (ℤ × ℤ × List (ℤ × ℤ × ℤ × ℤ × ℕ)) := [
  (4, 4, [(54, 73, 36, 414, 2)]),
  (5, 4, [(36, 49, 40, 334, 2), (49, 62, 40, 499, 2)]),
  (5, 5, [(24, 31, 20, 500, 0)]),
  (6, 4, [(108, 167, 180, 344, 2), (167, 226, 180, 500, 0)]),
  (6, 5, [(144, 185, 180, 371, 2), (185, 226, 180, 500, 0)]),
  (6, 6, [(180, 203, 180, 416, 2), (203, 226, 180, 500, 0)]),
  (7, 4, [(108, 187, 252, 365, 2), (187, 266, 252, 500, 0)]),
  (7, 5, [(144, 205, 252, 383, 2), (205, 266, 252, 500, 0)]),
  (7, 6, [(180, 223, 252, 411, 2), (223, 266, 252, 500, 0)]),
  (7, 7, [(216, 241, 252, 456, 2), (964, 989, 1008, 462, 2), (1978, 2003, 2016, 476, 2), (2003, 2028, 2016, 497, 2), (507, 532, 504, 500, 0)]),
]
private def a4Le1TableD9 : List (ℤ × ℤ × List (ℤ × ℤ × ℤ × ℤ × ℕ)) := [
  (4, 4, [(21, 28, 12, 345, 2)]),
  (5, 4, [(63, 107, 60, 443, 2)]),
  (5, 5, [(84, 107, 60, 413, 2)]),
  (6, 4, [(126, 193, 180, 289, 2), (193, 260, 180, 445, 0)]),
  (6, 5, [(42, 65, 45, 445, 0)]),
  (6, 6, [(21, 26, 18, 445, 0)]),
  (7, 4, [(7, 12, 14, 303, 2), (12, 17, 14, 445, 0)]),
  (7, 5, [(56, 79, 84, 317, 2), (79, 102, 84, 445, 0)]),
  (7, 6, [(35, 51, 42, 445, 0)]),
  (7, 7, [(14, 17, 14, 445, 0)]),
  (8, 4, [(126, 239, 336, 319, 2), (239, 352, 336, 445, 0)]),
  (8, 5, [(42, 65, 84, 331, 2), (65, 88, 84, 445, 0)]),
  (8, 6, [(210, 281, 336, 347, 2), (281, 352, 336, 445, 0)]),
  (8, 7, [(63, 88, 84, 445, 0)]),
  (8, 8, [(294, 323, 336, 409, 2), (323, 352, 336, 445, 0)]),
]
private def a4Le1TableD10 : List (ℤ × ℤ × List (ℤ × ℤ × ℤ × ℤ × ℕ)) := [
  (4, 4, [(72, 95, 36, 297, 2)]),
  (5, 4, [(72, 121, 60, 377, 2)]),
  (5, 5, [(96, 121, 60, 351, 2)]),
  (6, 4, [(24, 49, 30, 400, 0)]),
  (6, 5, [(32, 49, 30, 400, 0)]),
  (6, 6, [(40, 49, 30, 400, 0)]),
  (7, 4, [(144, 245, 252, 259, 2), (245, 346, 252, 400, 0)]),
  (7, 5, [(96, 173, 126, 400, 0)]),
  (7, 6, [(120, 173, 126, 400, 0)]),
  (7, 7, [(144, 173, 126, 400, 0)]),
  (8, 4, [(144, 271, 336, 272, 2), (271, 398, 336, 400, 0)]),
  (8, 5, [(96, 199, 168, 400, 0)]),
  (8, 6, [(120, 199, 168, 400, 0)]),
  (8, 7, [(144, 199, 168, 400, 0)]),
  (8, 8, [(168, 199, 168, 400, 0)]),
  (9, 4, [(16, 33, 48, 284, 2), (33, 50, 48, 400, 0)]),
  (9, 5, [(64, 107, 144, 293, 2), (107, 150, 144, 400, 0)]),
  (9, 6, [(40, 75, 72, 400, 0)]),
  (9, 7, [(16, 25, 24, 400, 0)]),
  (9, 8, [(56, 75, 72, 400, 0)]),
  (9, 9, [(64, 75, 72, 400, 0)]),
]
private theorem a4_gt1_d8_cert : checkA4Gt1Table 8 a4Gt1TableD8 = true := by decide
private theorem a4_gt1_d9_cert : checkA4Gt1Table 9 a4Gt1TableD9 = true := by decide
private theorem a4_gt1_d10_cert : checkA4Gt1Table 10 a4Gt1TableD10 = true := by decide
private theorem a4_gt1_d11_cert : checkA4Gt1Table 11 a4Gt1TableD11 = true := by decide
private theorem a4_gt1_d12_cert : checkA4Gt1Table 12 a4Gt1TableD12 = true := by decide
private theorem a4_le1_d8_cert : checkA4Le1Table 8 a4Le1TableD8 = true := by decide
private theorem a4_le1_d9_cert : checkA4Le1Table 9 a4Le1TableD9 = true := by decide
private theorem a4_le1_d10_cert : checkA4Le1Table 10 a4Le1TableD10 = true := by decide
private lemma gap1Gam_le_CS_all {d m r1 r0 e : ℕ}
    (hd8 : 8 ≤ d) (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d) (hb4 : 4 ≤ d - m)
    (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e)
    (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hgt : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e) :
    gap1Gam d m r1 r0 e ≤ ((r1 : ℝ) / ((d - m : ℕ) : ℝ)) *
      gap1CSG d (d - m) (xVal d (m + 1) (gap1Theta0 d m r1 r0 e)) := by
  have hθ0_le1 : gap1Theta0 d m r1 r0 e ≤ 1 := gap1Theta0_le_one hm3 hr1e
  by_cases hθ1 : gap1Theta0 d m r1 r0 e = 1
  · have hu0 : xVal d (m + 1) (gap1Theta0 d m r1 r0 e) = (d : ℝ) - 1 := by
      rw [xVal_eq_sub_one_sub (by omega), hθ1]; ring
    have h1 := gap1Gam_le_tr_div_u0_sub_one hm1 hm3 hr1 hr0 he hr1e hgt
    rw [hu0] at h1 ⊢
    have hdm2_pos : 0 < (d : ℝ) - 2 := by have : (8 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd8; linarith only [this]
    have hb4r : (4 : ℝ) ≤ ((d - m : ℕ) : ℝ) := Nat.cast_le.mpr hb4
    have hbm1 : ((d - m - 1 : ℕ) : ℝ) = ((d - m : ℕ) : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ d - m)]; norm_num
    have hbm3 : ((d - m - 3 : ℕ) : ℝ) = ((d - m : ℕ) : ℝ) - 3 := by rw [Nat.cast_sub (by omega : 3 ≤ d - m)]; norm_num
    have hb1_pos : 0 < ((d - m : ℕ) : ℝ) - 1 := by linarith only [hb4r]
    have hle_cs : 1 / ((d : ℝ) - 2) ≤ gap1CSG d (d - m) ((d : ℝ) - 1) := by
      unfold gap1CSG; dsimp only
      rw [sub_self, zero_div, show (0 - 1 : ℝ) / 2 = -(1 / 2) by norm_num,
        max_eq_left (by norm_num : -(1 / 2 : ℝ) ≤ 0), hbm1, hbm3]
      have hdiff : 2 / (((d - m : ℕ) : ℝ) - 1) * (1 / ((d : ℝ) - 1 - 1) +
            ((d : ℝ) - 1) * (((d - m : ℕ) : ℝ) - 3) /
            (2 * ((d : ℝ) - 1 - 1 + 0 - 0) * ((d : ℝ) - 1 - 1 + 0 - 0 + 0 / 2))) - 1 / ((d : ℝ) - 2) =
          (((d - m : ℕ) : ℝ) - 3) / ((((d - m : ℕ) : ℝ) - 1) * ((d : ℝ) - 2) ^ 2) := by
        rw [show (d : ℝ) - 1 - 1 = (d : ℝ) - 2 by ring]
        field_simp [ne_of_gt hb1_pos, ne_of_gt hdm2_pos]; ring
      have hnn : 0 ≤ (((d - m : ℕ) : ℝ) - 3) / ((((d - m : ℕ) : ℝ) - 1) * ((d : ℝ) - 2) ^ 2) := by
        have : 0 ≤ ((d - m : ℕ) : ℝ) - 3 := by linarith only [hb4r]
        positivity
      linarith only [hdiff, hnn]
    have htr_nn : 0 ≤ (r1 : ℝ) / ((d - m : ℕ) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hle_cs htr_nn
    rw [show (d : ℝ) - 1 - 1 = (d : ℝ) - 2 by ring] at h1
    have hdiv : ((r1 : ℝ) / ((d - m : ℕ) : ℝ)) / ((d : ℝ) - 2) =
        ((r1 : ℝ) / ((d - m : ℕ) : ℝ)) * (1 / ((d : ℝ) - 2)) := by ring
    linarith only [h1, hdiv, hmul]
  · exact gap1Gam_le_CS hm1 hm3 hb4 hr1 hr0 he hr1e hgt (lt_of_le_of_ne hθ0_le1 hθ1)
private lemma gap1Gam_le_of_checkA4G {d m r1 r0 e : ℕ}
    (hd8 : 8 ≤ d) (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d) (hb4 : 4 ≤ d - m)
    (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e)
    (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hgt : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e)
    (hgam_ub : gap1Gam d m r1 r0 e ≤ 2 * (1 + (r1 : ℝ) / ((d - m : ℕ) : ℝ)) / (d : ℝ))
    {a c D gNum : ℤ} {src : ℕ} {isLe1 : Bool}
    (hD_pos : (0 : ℤ) < D)
    (hta : (a : ℝ) / (D : ℝ) ≤ 1 - gap1Theta0 d m r1 r0 e)
    (htc : 1 - gap1Theta0 d m r1 r0 e ≤ (c : ℝ) / (D : ℝ))
    (hgam3 : isLe1 = false → gap1Gam d m r1 r0 e ≤ 3 / (d : ℝ))
    (hok : checkA4G (d : ℤ) ((d - m : ℕ) : ℤ) a c D gNum src isLe1 = true) :
    gap1Gam d m r1 r0 e ≤ (gNum : ℝ) / 1000 := by
  let b : ℕ := d - m
  let θ₀ := gap1Theta0 d m r1 r0 e
  let t0 : ℝ := 1 - θ₀
  have hDr_pos : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by dsimp only [b]; omega)
  have hb4r : (4 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb4
  have hb1_pos : 0 < (b : ℝ) - 1 := by linarith only [hb4r]
  have hb2_pos : 0 < (b : ℝ) - 2 := by linarith only [hb4r]
  have hbm1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by dsimp only [b]; omega)]; norm_num
  have hbm2 : ((b - 2 : ℕ) : ℝ) = (b : ℝ) - 2 := by rw [Nat.cast_sub (by dsimp only [b]; omega)]; norm_num
  have hbm3 : ((b - 3 : ℕ) : ℝ) = (b : ℝ) - 3 := by rw [Nat.cast_sub (by dsimp only [b]; omega)]; norm_num
  unfold checkA4G at hok; dsimp only at hok
  set Ua : ℤ := D * ((d : ℤ) - 1) - ((b : ℤ) - 2) * a
  set Ub1 : ℤ := D * ((d : ℤ) - 2) - ((b : ℤ) - 2) * c
  set X0a : ℤ := D * ((d : ℤ) - 1) - ((b : ℤ) - 1) * a
  set trN : ℤ := if isLe1 then min D X0a else D
  have hcond : (0 ≤ trN && 0 < Ub1) = true := by
    by_contra h; rw [Bool.not_eq_true] at h; simp [h] at hok
  rw [if_pos hcond] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨htrN_nn_z, hUb1_pos_z⟩ := hcond
  have htrN_nn : (0 : ℝ) ≤ (trN : ℝ) := by exact_mod_cast htrN_nn_z
  have hUb1_pos : (0 : ℝ) < (Ub1 : ℝ) := Int.cast_pos.mpr hUb1_pos_z
  have htr_le : (r1 : ℝ) / (b : ℝ) ≤ (trN : ℝ) / (D : ℝ) := by
    have htr1 : (r1 : ℝ) / (b : ℝ) ≤ 1 := (div_le_one hb_pos).mpr (Nat.cast_le.mpr hr1)
    cases isLe1
    · dsimp only [trN]; simp [ne_of_gt hDr_pos, htr1]
    · dsimp only [trN]; simp only [ite_true]
      have hx0_le : xVal d m θ₀ ≤ (X0a : ℝ) / (D : ℝ) := by
        rw [xVal_eq_sub_one_sub (by omega)]
        have h1 : ((d - m - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := hbm1
        rw [h1]
        have h2 : (X0a : ℝ) / (D : ℝ) = ((d : ℝ) - 1) - ((b : ℝ) - 1) * ((a : ℝ) / (D : ℝ)) := by
          dsimp only [X0a]; push_cast; field_simp [ne_of_gt hDr_pos]
        have h3 := mul_le_mul_of_nonneg_left hta (le_of_lt hb1_pos)
        linarith only [h2, h3]
      have htr_x0 : (r1 : ℝ) / (b : ℝ) ≤ (X0a : ℝ) / (D : ℝ) := le_trans (gap1_tr_le_x0 hm3 hr1) hx0_le
      have hmin : ((min D X0a : ℤ) : ℝ) / (D : ℝ) = min 1 ((X0a : ℝ) / (D : ℝ)) := by
        rw [Int.cast_min, ← min_div_div_right (le_of_lt hDr_pos), div_self (ne_of_gt hDr_pos)]
      rw [hmin]; exact le_min htr1 htr_x0
  have hu0_eq : xVal d (m + 1) θ₀ = ((d : ℝ) - 1) - ((b - 2 : ℕ) : ℝ) * t0 := by
    rw [xVal_eq_sub_one_sub (by omega)]
    have h : d - (m + 1) - 1 = b - 2 := by dsimp only [b]; omega
    rw [h]
  have hu0b1_eq : (d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * ((c : ℝ) / (D : ℝ)) - 1 = (Ub1 : ℝ) / (D : ℝ) := by
    rw [hbm2]; dsimp only [Ub1]; push_cast; field_simp [ne_of_gt hDr_pos]; ring
  have hu0a_eq : (d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * ((a : ℝ) / (D : ℝ)) = (Ua : ℝ) / (D : ℝ) := by
    rw [hbm2]; dsimp only [Ua]; push_cast; field_simp [ne_of_gt hDr_pos]
  have hu0m1_ge : (Ub1 : ℝ) / (D : ℝ) ≤ xVal d (m + 1) θ₀ - 1 := by
    rw [hu0_eq, ← hu0b1_eq, hbm2]
    have := mul_le_mul_of_nonneg_left htc (le_of_lt hb2_pos)
    linarith only [this]
  by_cases hsrc0 : src = 0
  · subst hsrc0
    simp only [beq_self_eq_true, ite_true, decide_eq_true_eq] at hok
    cases isLe1
    · simp only [Bool.false_eq_true, ite_false] at hok
      have hcast : (3000 : ℝ) ≤ (gNum : ℝ) * (d : ℝ) := by exact_mod_cast hok
      have h3d : 3 / (d : ℝ) ≤ (gNum : ℝ) / 1000 := by
        rw [div_le_div_iff₀ hd_pos (by norm_num)]; linarith only [hcast]
      exact le_trans (hgam3 rfl) h3d
    · simp only [ite_true] at hok
      have hcast : (4000 : ℝ) ≤ (gNum : ℝ) * (d : ℝ) := by exact_mod_cast hok
      have htr1 : (r1 : ℝ) / (b : ℝ) ≤ 1 := (div_le_one hb_pos).mpr (Nat.cast_le.mpr hr1)
      have h4d : gap1Gam d m r1 r0 e ≤ 4 / (d : ℝ) :=
        le_trans hgam_ub (div_le_div_of_nonneg_right (by linarith only [htr1]) (le_of_lt hd_pos))
      have h4d_g : 4 / (d : ℝ) ≤ (gNum : ℝ) / 1000 := by
        rw [div_le_div_iff₀ hd_pos (by norm_num)]; linarith only [hcast]
      exact le_trans h4d h4d_g
  · by_cases hsrc1 : src = 1
    · subst hsrc1
      simp only [show (1 == 0) = false by decide, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true, decide_eq_true_eq] at hok
      have hcast : 1000 * (trN : ℝ) ≤ (gNum : ℝ) * (Ub1 : ℝ) := by exact_mod_cast hok
      have h1 := gap1Gam_le_tr_div_u0_sub_one hm1 hm3 hr1 hr0 he hr1e hgt
      have h2 : ((r1 : ℝ) / (b : ℝ)) / (xVal d (m + 1) θ₀ - 1) ≤ ((trN : ℝ) / (D : ℝ)) / ((Ub1 : ℝ) / (D : ℝ)) :=
        div_le_div₀ (div_nonneg htrN_nn (le_of_lt hDr_pos)) htr_le (div_pos hUb1_pos hDr_pos) hu0m1_ge
      have h3 : ((trN : ℝ) / (D : ℝ)) / ((Ub1 : ℝ) / (D : ℝ)) ≤ (gNum : ℝ) / 1000 := by
        rw [div_div_div_cancel_right₀ (ne_of_gt hDr_pos), div_le_div_iff₀ hUb1_pos (by norm_num)]
        linarith only [hcast]
      dsimp only [θ₀, b] at h2; linarith only [h1, h2, h3]
    · by_cases hsrc2 : src = 2
      · subst hsrc2
        simp only [show (2 == 0) = false by decide, show (2 == 1) = false by decide, beq_self_eq_true,
          Bool.false_eq_true, ite_false, ite_true] at hok
        have hCS := gap1Gam_le_CS_all hd8 hm1 hm3 hb4 hr1 hr0 he hr1e hgt
        rw [hu0_eq] at hCS
        have hUa_pos : (0 : ℝ) < (Ua : ℝ) := by
          have : (Ub1 : ℝ) / (D : ℝ) < (Ua : ℝ) / (D : ℝ) := by
            rw [← hu0a_eq, ← hu0b1_eq, hbm2]
            have h1' : (a : ℝ) / (D : ℝ) ≤ (c : ℝ) / (D : ℝ) := le_trans hta htc
            have := mul_le_mul_of_nonneg_left h1' (le_of_lt hb2_pos)
            linarith only [this]
          exact (div_pos_iff_of_pos_right hDr_pos).mp (lt_trans (div_pos hUb1_pos hDr_pos) this)
        have hu0b_gt1 : 1 < (d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * ((c : ℝ) / (D : ℝ)) := by
          have : 0 < (Ub1 : ℝ) / (D : ℝ) := div_pos hUb1_pos hDr_pos
          linarith only [hu0b1_eq, this]
        by_cases hcD : c ≤ D
        · rw [if_pos hcD] at hok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          obtain ⟨⟨hA1_z, hA2_z⟩, hineq_z⟩ := hok
          set A1 : ℤ := D * ((d : ℤ) - 2) - ((b : ℤ) - 3) * c
          set A2 : ℤ := 2 * D * ((d : ℤ) - 2) - ((b : ℤ) - 4) * c
          have hA1_pos : (0 : ℝ) < (A1 : ℝ) := Int.cast_pos.mpr hA1_z
          have hA2_pos : (0 : ℝ) < (A2 : ℝ) := Int.cast_pos.mpr hA2_z
          have hc_le1 : (c : ℝ) / (D : ℝ) ≤ 1 := (div_le_one hDr_pos).mpr (Int.cast_le.mpr hcD)
          have hmax0 : max 0 (((c : ℝ) / (D : ℝ) - 1) / 2) = 0 := max_eq_left (by linarith only [hc_le1])
          have ha1_eq : (d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * ((c : ℝ) / (D : ℝ)) - 1 + (c : ℝ) / (D : ℝ) -
              max 0 (((c : ℝ) / (D : ℝ) - 1) / 2) = (A1 : ℝ) / (D : ℝ) := by
            rw [hmax0, hbm2]; dsimp only [A1]; push_cast; field_simp [ne_of_gt hDr_pos]; ring
          have hamid_eq : (d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * ((c : ℝ) / (D : ℝ)) - 1 + (c : ℝ) / (D : ℝ) -
              max 0 (((c : ℝ) / (D : ℝ) - 1) / 2) + ((b - 2 : ℕ) : ℝ) * ((c : ℝ) / (D : ℝ)) / 2 =
              (A2 : ℝ) / (2 * (D : ℝ)) := by
            rw [hmax0, hbm2]; dsimp only [A2]; push_cast; field_simp [ne_of_gt hDr_pos]; ring
          have hbox := gap1CSG_le_box hb4 hta htc hu0b_gt1 (by rw [ha1_eq]; exact div_pos hA1_pos hDr_pos)
            (by rw [hamid_eq]; exact div_pos hA2_pos (by positivity))
          have hbox_eq : gap1CSGBox d b ((a : ℝ) / (D : ℝ)) ((c : ℝ) / (D : ℝ)) =
              2 * (D : ℝ) * ((A1 : ℝ) * (A2 : ℝ) + ((b : ℝ) - 3) * (Ua : ℝ) * (Ub1 : ℝ)) /
              (((b : ℝ) - 1) * (Ub1 : ℝ) * (A1 : ℝ) * (A2 : ℝ)) := by
            unfold gap1CSGBox; dsimp only
            rw [hamid_eq, ha1_eq, hu0a_eq, hu0b1_eq, hbm1, hbm3]
            field_simp [ne_of_gt hDr_pos, ne_of_gt hb1_pos, ne_of_gt hUb1_pos, ne_of_gt hA1_pos, ne_of_gt hA2_pos]
          have hbox_nn : 0 ≤ gap1CSGBox d b ((a : ℝ) / (D : ℝ)) ((c : ℝ) / (D : ℝ)) := by
            rw [hbox_eq]; have : 0 ≤ (b : ℝ) - 3 := by linarith only [hb4r]
            positivity
          have hineq : 2000 * (trN : ℝ) * ((A1 : ℝ) * (A2 : ℝ) + ((b : ℝ) - 3) * (Ua : ℝ) * (Ub1 : ℝ)) ≤
              (gNum : ℝ) * ((b : ℝ) - 1) * (Ub1 : ℝ) * (A1 : ℝ) * (A2 : ℝ) := by exact_mod_cast hineq_z
          have hprod_le : ((trN : ℝ) / (D : ℝ)) * gap1CSGBox d b ((a : ℝ) / (D : ℝ)) ((c : ℝ) / (D : ℝ)) ≤ (gNum : ℝ) / 1000 := by
            rw [hbox_eq]
            have h1 : (trN : ℝ) / (D : ℝ) * (2 * (D : ℝ) * ((A1 : ℝ) * (A2 : ℝ) + ((b : ℝ) - 3) * (Ua : ℝ) * (Ub1 : ℝ)) /
                (((b : ℝ) - 1) * (Ub1 : ℝ) * (A1 : ℝ) * (A2 : ℝ))) =
                2 * (trN : ℝ) * ((A1 : ℝ) * (A2 : ℝ) + ((b : ℝ) - 3) * (Ua : ℝ) * (Ub1 : ℝ)) /
                (((b : ℝ) - 1) * (Ub1 : ℝ) * (A1 : ℝ) * (A2 : ℝ)) := by
              field_simp [ne_of_gt hDr_pos, ne_of_gt hb1_pos, ne_of_gt hUb1_pos, ne_of_gt hA1_pos, ne_of_gt hA2_pos]
            rw [h1, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hineq]
          have htr_nn : 0 ≤ (r1 : ℝ) / (b : ℝ) := by positivity
          have h1 := mul_le_mul_of_nonneg_left hbox htr_nn
          have h2 := mul_le_mul_of_nonneg_right htr_le hbox_nn
          dsimp only [b, t0] at h1 h2 hprod_le ⊢; linarith only [hCS, h1, h2, hprod_le]
        · rw [if_neg hcD] at hok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          obtain ⟨⟨hA1_z, hA2_z⟩, hineq_z⟩ := hok
          set A1 : ℤ := D * (2 * (d : ℤ) - 3) - (2 * (b : ℤ) - 5) * c
          set A2 : ℤ := D * (2 * (d : ℤ) - 3) - ((b : ℤ) - 3) * c
          have hA1_pos : (0 : ℝ) < (A1 : ℝ) := Int.cast_pos.mpr hA1_z
          have hA2_pos : (0 : ℝ) < (A2 : ℝ) := Int.cast_pos.mpr hA2_z
          have hc_ge1 : 1 ≤ (c : ℝ) / (D : ℝ) := (one_le_div hDr_pos).mpr (le_of_lt (Int.cast_lt.mpr (lt_of_not_ge hcD)))
          have hmax1 : max 0 (((c : ℝ) / (D : ℝ) - 1) / 2) = ((c : ℝ) / (D : ℝ) - 1) / 2 := max_eq_right (by linarith only [hc_ge1])
          have ha1_eq : (d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * ((c : ℝ) / (D : ℝ)) - 1 + (c : ℝ) / (D : ℝ) -
              max 0 (((c : ℝ) / (D : ℝ) - 1) / 2) = (A1 : ℝ) / (2 * (D : ℝ)) := by
            rw [hmax1, hbm2]; dsimp only [A1]; push_cast; field_simp [ne_of_gt hDr_pos]; ring
          have hamid_eq : (d : ℝ) - 1 - ((b - 2 : ℕ) : ℝ) * ((c : ℝ) / (D : ℝ)) - 1 + (c : ℝ) / (D : ℝ) -
              max 0 (((c : ℝ) / (D : ℝ) - 1) / 2) + ((b - 2 : ℕ) : ℝ) * ((c : ℝ) / (D : ℝ)) / 2 =
              (A2 : ℝ) / (2 * (D : ℝ)) := by
            rw [hmax1, hbm2]; dsimp only [A2]; push_cast; field_simp [ne_of_gt hDr_pos]; ring
          have hbox := gap1CSG_le_box hb4 hta htc hu0b_gt1 (by rw [ha1_eq]; exact div_pos hA1_pos (by positivity))
            (by rw [hamid_eq]; exact div_pos hA2_pos (by positivity))
          have hbox_eq : gap1CSGBox d b ((a : ℝ) / (D : ℝ)) ((c : ℝ) / (D : ℝ)) =
              2 * (D : ℝ) * ((A1 : ℝ) * (A2 : ℝ) + 2 * ((b : ℝ) - 3) * (Ua : ℝ) * (Ub1 : ℝ)) /
              (((b : ℝ) - 1) * (Ub1 : ℝ) * (A1 : ℝ) * (A2 : ℝ)) := by
            unfold gap1CSGBox; dsimp only
            rw [hamid_eq, ha1_eq, hu0a_eq, hu0b1_eq, hbm1, hbm3]
            field_simp [ne_of_gt hDr_pos, ne_of_gt hb1_pos, ne_of_gt hUb1_pos, ne_of_gt hA1_pos, ne_of_gt hA2_pos]
          have hbox_nn : 0 ≤ gap1CSGBox d b ((a : ℝ) / (D : ℝ)) ((c : ℝ) / (D : ℝ)) := by
            rw [hbox_eq]; have : 0 ≤ (b : ℝ) - 3 := by linarith only [hb4r]
            positivity
          have hineq : 2000 * (trN : ℝ) * ((A1 : ℝ) * (A2 : ℝ) + 2 * ((b : ℝ) - 3) * (Ua : ℝ) * (Ub1 : ℝ)) ≤
              (gNum : ℝ) * ((b : ℝ) - 1) * (Ub1 : ℝ) * (A1 : ℝ) * (A2 : ℝ) := by exact_mod_cast hineq_z
          have hprod_le : ((trN : ℝ) / (D : ℝ)) * gap1CSGBox d b ((a : ℝ) / (D : ℝ)) ((c : ℝ) / (D : ℝ)) ≤ (gNum : ℝ) / 1000 := by
            rw [hbox_eq]
            have h1 : (trN : ℝ) / (D : ℝ) * (2 * (D : ℝ) * ((A1 : ℝ) * (A2 : ℝ) + 2 * ((b : ℝ) - 3) * (Ua : ℝ) * (Ub1 : ℝ)) /
                (((b : ℝ) - 1) * (Ub1 : ℝ) * (A1 : ℝ) * (A2 : ℝ))) =
                2 * (trN : ℝ) * ((A1 : ℝ) * (A2 : ℝ) + 2 * ((b : ℝ) - 3) * (Ua : ℝ) * (Ub1 : ℝ)) /
                (((b : ℝ) - 1) * (Ub1 : ℝ) * (A1 : ℝ) * (A2 : ℝ)) := by
              field_simp [ne_of_gt hDr_pos, ne_of_gt hb1_pos, ne_of_gt hUb1_pos, ne_of_gt hA1_pos, ne_of_gt hA2_pos]
            rw [h1, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hineq]
          have htr_nn : 0 ≤ (r1 : ℝ) / (b : ℝ) := by positivity
          have h1 := mul_le_mul_of_nonneg_left hbox htr_nn
          have h2 := mul_le_mul_of_nonneg_right htr_le hbox_nn
          dsimp only [b, t0] at h1 h2 hprod_le ⊢; linarith only [hCS, h1, h2, hprod_le]
      · simp [hsrc0, hsrc1, hsrc2] at hok
private lemma br2_intv_k1 {d b bk : ℕ} {a c D gNum : ℤ} {t0 : ℝ}
    (hbk4 : 4 ≤ bk) (hb4 : 4 ≤ b) (hD_z : (0 : ℤ) < D) (hac_z : a ≤ c)
    (hX2_z : ((bk : ℤ) - 3) * c < D * ((d : ℤ) - 1))
    (hta : (a : ℝ) / (D : ℝ) ≤ t0) (htc : t0 ≤ (c : ℝ) / (D : ℝ))
    (hδa_z : D * ((d : ℤ) - 2) ≤ a * ((b : ℤ) * ((b : ℤ) - 1)))
    (hc_lt_z : c * ((b : ℤ) * ((b : ℤ) - 1)) ≤ ((bk : ℤ) - 1) * (D * ((d : ℤ) - 2)))
    (hX0m_z : ((bk : ℤ) - 1) * ((b : ℤ) * ((b : ℤ) - 1) * c - D * ((d : ℤ) - 2)) <
      (b : ℤ) * ((b : ℤ) - 1) * D * ((d : ℤ) - 2))
    (hX1m_z : ((bk : ℤ) - 2) * ((b : ℤ) * ((b : ℤ) - 1) * c - D * ((d : ℤ) - 2)) <
      (b : ℤ) * ((b : ℤ) - 1) * D * ((d : ℤ) - 2))
    (hbern_ok : p1Nonneg (p1Bern (a4FinPolyE1 (d : ℤ) (b : ℤ) (bk : ℤ) 1 a c D gNum).compile) = true) :
    0 ≤ gap1Br2Norm d b bk t0 ((gNum : ℝ) / 1000) := by
  have hDr_pos : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD_z
  have hbk4r : (4 : ℝ) ≤ (bk : ℝ) := Nat.cast_le.mpr hbk4
  have hb4r : (4 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb4
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith only [hb4r]
  have hb1_pos : 0 < (b : ℝ) - 1 := by linarith only [hb4r]
  have hB1_pos : 0 < (b : ℝ) * ((b : ℝ) - 1) := mul_pos hb_pos hb1_pos
  have hbm1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ b)]; norm_num
  have hbkm1 : ((bk - 1 : ℕ) : ℝ) = (bk : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ bk)]; norm_num
  have hbkm2 : ((bk - 2 : ℕ) : ℝ) = (bk : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ bk)]; norm_num
  have hbkm3 : ((bk - 3 : ℕ) : ℝ) = (bk : ℝ) - 3 := by rw [Nat.cast_sub (by omega : 3 ≤ bk)]; norm_num
  obtain ⟨x, hx0, hx1, hx_eq⟩ := exists_tau_of_Icc hta htc
  have hpoly := E1.eval_bern_nonneg hbern_ok hx0 hx1
  set bm1 : ℝ := (b : ℝ) - 1
  set B1 : ℝ := (b : ℝ) * bm1
  set Sc : ℝ := 10000 * bm1 * bm1 * bm1
  set cdiffS : ℝ := (900 - (gNum : ℝ)) * (3 * bm1 * bm1 + 7 * (3 * (bk : ℝ) * (bk : ℝ) - 9 * (bk : ℝ) + 7))
  set ck1S : ℝ := 10 * (gNum : ℝ) * bm1 * bm1 * bm1 +
    (900 - (gNum : ℝ)) * (10 * bm1 * bm1 * bm1 - 3 * ((bk : ℝ) - 2) * bm1 * bm1 - 7 * ((bk : ℝ) - 2) * ((bk : ℝ) - 2) * ((bk : ℝ) - 2))
  set T : ℝ := (a : ℝ) + ((c : ℝ) - (a : ℝ)) * x
  set X2 : ℝ := (D : ℝ) * ((d : ℝ) - 1) - ((bk : ℝ) - 3) * T
  have hT_eq : t0 = T / (D : ℝ) := by rw [hx_eq]; dsimp only [T]; field_simp [ne_of_gt hDr_pos]
  have hT_le_c : T ≤ (c : ℝ) := by
    dsimp only [T]; have : (a : ℝ) ≤ (c : ℝ) := Int.cast_le.mpr hac_z; nlinarith only [this, hx1]
  have hX2_pos : 0 < X2 := by
    have hc_lt : ((bk : ℝ) - 3) * (c : ℝ) < (D : ℝ) * ((d : ℝ) - 1) := by exact_mod_cast hX2_z
    have hmul := mul_le_mul_of_nonneg_left hT_le_c (by linarith only [hbk4r] : 0 ≤ (bk : ℝ) - 3)
    dsimp only [X2]; linarith only [hc_lt, hmul]
  have hx2_eq : gap1Xk20 d bk t0 = X2 / (D : ℝ) := by
    unfold gap1Xk20; rw [hT_eq, hbkm3]; dsimp only [X2]; field_simp [ne_of_gt hDr_pos]
  have hcdiff_eq : gap1Cof b (bk - 1) ((gNum : ℝ) / 1000) - gap1Cof b bk ((gNum : ℝ) / 1000) = cdiffS / Sc := by
    unfold gap1Cof gap1F
    have hbk2 : ((bk - 1 - 1 : ℕ) : ℝ) = (bk : ℝ) - 2 := by
      have h : bk - 1 - 1 = bk - 2 := by omega
      rw [h, hbkm2]
    rw [hbm1, hbkm1, hbk2]; dsimp only [cdiffS, Sc]; field_simp [ne_of_gt hb1_pos]; dsimp only [bm1]; ring
  have hck1_eq : gap1Cof b (bk - 1) ((gNum : ℝ) / 1000) = ck1S / Sc := by
    unfold gap1Cof gap1F
    have hbk2 : ((bk - 1 - 1 : ℕ) : ℝ) = (bk : ℝ) - 2 := by
      have h : bk - 1 - 1 = bk - 2 := by omega
      rw [h, hbkm2]
    rw [hbm1, hbk2]; dsimp only [ck1S, Sc]; field_simp [ne_of_gt hb1_pos]; dsimp only [bm1]; ring
  have hSc_pos : 0 < Sc := by dsimp only [Sc]; positivity
  have hδ_le_a : ((d : ℝ) - 2) / B1 ≤ (a : ℝ) / (D : ℝ) := by
    have h1 : (D : ℝ) * ((d : ℝ) - 2) ≤ (a : ℝ) * B1 := by dsimp only [B1, bm1]; exact_mod_cast hδa_z
    rw [div_le_div_iff₀ hB1_pos hDr_pos]; linarith only [h1]
  have hδ_le_t0 : ((d : ℝ) - 2) / B1 ≤ t0 := le_trans hδ_le_a hta
  have hδ_act : gap1DeltaAct d b t0 = ((d : ℝ) - 2) / B1 := min_eq_right hδ_le_t0
  have hc_le_p : (c : ℝ) / (D : ℝ) ≤ ((bk : ℝ) - 1) * (((d : ℝ) - 2) / B1) := by
    have h1 : (c : ℝ) * B1 ≤ ((bk : ℝ) - 1) * ((D : ℝ) * ((d : ℝ) - 2)) := by dsimp only [B1, bm1]; exact_mod_cast hc_lt_z
    rw [div_le_iff₀ hDr_pos]
    have h2 : ((bk : ℝ) - 1) * (((d : ℝ) - 2) / B1) * (D : ℝ) = ((bk : ℝ) - 1) * ((D : ℝ) * ((d : ℝ) - 2)) / B1 := by ring
    rw [h2, le_div_iff₀ hB1_pos]; linarith only [h1]
  have ht0_le_p : t0 ≤ ((bk : ℝ) - 1) * (((d : ℝ) - 2) / B1) := le_trans htc hc_le_p
  set BD : ℝ := B1 * (D : ℝ)
  set ds : ℝ := (D : ℝ) * ((d : ℝ) - 2)
  set Ts : ℝ := B1 * T
  set Tm : ℝ := Ts - ds
  set X0 : ℝ := BD * ((d : ℝ) - 1) - ((bk : ℝ) - 1) * Tm
  set X0m : ℝ := BD * ((d : ℝ) - 2) - ((bk : ℝ) - 1) * Tm
  set X1 : ℝ := BD * ((d : ℝ) - 1) - ((bk : ℝ) - 2) * Tm
  set X1m : ℝ := BD * ((d : ℝ) - 2) - ((bk : ℝ) - 2) * Tm
  have hBD_pos : 0 < BD := mul_pos hB1_pos hDr_pos
  have hX0m_pos : 0 < X0m := by
    have h1 : ((bk : ℝ) - 1) * (B1 * (c : ℝ) - ds) < BD * ((d : ℝ) - 2) := by
      dsimp only [BD, B1, bm1, ds]; exact_mod_cast hX0m_z
    have h2 : Tm ≤ B1 * (c : ℝ) - ds := by dsimp only [Tm, Ts]; nlinarith only [hB1_pos, hT_le_c]
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith only [hbk4r] : 0 ≤ (bk : ℝ) - 1)
    dsimp only [X0m]; linarith only [h1, h3]
  have hX1m_pos : 0 < X1m := by
    have h1 : ((bk : ℝ) - 2) * (B1 * (c : ℝ) - ds) < BD * ((d : ℝ) - 2) := by
      dsimp only [BD, B1, bm1, ds]; exact_mod_cast hX1m_z
    have h2 : Tm ≤ B1 * (c : ℝ) - ds := by dsimp only [Tm, Ts]; nlinarith only [hB1_pos, hT_le_c]
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith only [hbk4r] : 0 ≤ (bk : ℝ) - 2)
    dsimp only [X1m]; linarith only [h1, h3]
  have hX0_pos : 0 < X0 := by dsimp only [X0, X0m]; linarith only [hX0m_pos, hBD_pos]
  have hX1_pos : 0 < X1 := by dsimp only [X1, X1m]; linarith only [hX1m_pos, hBD_pos]
  have hxw0_eq : gap1XkW d b bk t0 = X0 / BD := by
    unfold gap1XkW; rw [hδ_act, hT_eq, hbkm1]; dsimp only [X0, Tm, Ts, ds, BD]
    field_simp [ne_of_gt hB1_pos, ne_of_gt hDr_pos]
  have hxw1_eq : gap1Xk1W d b bk t0 = X1 / BD := by
    unfold gap1Xk1W; rw [hδ_act, hT_eq, hbkm2]; dsimp only [X1, Tm, Ts, ds, BD]
    field_simp [ne_of_gt hB1_pos, ne_of_gt hDr_pos]
  have hX0_sub : X0 / BD - 1 = X0m / BD := by dsimp only [X0, X0m]; field_simp [ne_of_gt hBD_pos]; ring
  have hX1_sub : X1 / BD - 1 = X1m / BD := by dsimp only [X1, X1m]; field_simp [ne_of_gt hBD_pos]; ring
  have hZub_le : gap1ZubOf d b bk t0 ≤ (X0 / X0m) * (X1 / X1m) := by
    unfold gap1ZubOf; rw [hxw0_eq, hxw1_eq, hX0_sub, hX1_sub]
    have hrat : X0 / BD / (X0m / BD) * (X1 / BD / (X1m / BD)) = (X0 / X0m) * (X1 / X1m) := by
      field_simp [ne_of_gt hBD_pos, ne_of_gt hX0m_pos, ne_of_gt hX1m_pos]
    rw [hrat]
    split_ifs
    · exact le_rfl
    · have h1 : 1 ≤ X0 / X0m := (one_le_div hX0m_pos).mpr (by dsimp only [X0, X0m]; linarith only [hBD_pos])
      have h2 : 1 ≤ X1 / X1m := (one_le_div hX1m_pos).mpr (by dsimp only [X1, X1m]; linarith only [hBD_pos])
      nlinarith only [h1, h2]
  have hterm1 : (Ts - ((bk : ℝ) - 1) * ds) * X1 / (X0m * X1m) ≤
      ((t0 - ((bk - 1 : ℕ) : ℝ) * gap1DeltaAct d b t0) / gap1XkW d b bk t0) * gap1ZubOf d b bk t0 := by
    rw [hδ_act, hxw0_eq, hbkm1]
    have hnp : (t0 - ((bk : ℝ) - 1) * (((d : ℝ) - 2) / B1)) / (X0 / BD) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith only [ht0_le_p]) (le_of_lt (div_pos hX0_pos hBD_pos))
    have hmul := mul_le_mul_of_nonpos_left hZub_le hnp
    have heq : (t0 - ((bk : ℝ) - 1) * (((d : ℝ) - 2) / B1)) / (X0 / BD) * ((X0 / X0m) * (X1 / X1m)) =
        (Ts - ((bk : ℝ) - 1) * ds) * X1 / (X0m * X1m) := by
      rw [hT_eq]; dsimp only [Ts, ds, BD]
      field_simp [ne_of_gt hB1_pos, ne_of_gt hDr_pos, ne_of_gt hX0_pos, ne_of_gt hX0m_pos, ne_of_gt hX1m_pos]
    linarith only [hmul, heq]
  unfold a4FinPolyE1 at hpoly
  simp only [show (1 == 0) = false by decide, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true,
    E1.eval_add, E1.eval_sub, E1.eval_mul, E1.eval_c, E1.eval_x,
    Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one, Int.cast_natCast] at hpoly
  unfold gap1Br2Norm
  suffices hend : 0 ≤ (gap1Cof b (bk - 1) ((gNum : ℝ) / 1000) - gap1Cof b bk ((gNum : ℝ) / 1000)) +
      (Ts - ((bk : ℝ) - 1) * ds) * X1 / (X0m * X1m) -
      (t0 / gap1Xk20 d bk t0) * gap1Cof b (bk - 1) ((gNum : ℝ) / 1000) by
    linarith only [hterm1, hend]
  rw [hcdiff_eq, hck1_eq, hx2_eq, hT_eq]
  have hrew : cdiffS / Sc + (Ts - ((bk : ℝ) - 1) * ds) * X1 / (X0m * X1m) -
        (T / (D : ℝ) / (X2 / (D : ℝ))) * (ck1S / Sc) =
      ((cdiffS * X2 - ck1S * T) * (X0m * X1m) + Sc * ((Ts - ((bk : ℝ) - 1) * ds) * (X1 * X2))) /
      (Sc * X2 * X0m * X1m) := by
    field_simp [ne_of_gt hSc_pos, ne_of_gt hDr_pos, ne_of_gt hX2_pos, ne_of_gt hX0m_pos, ne_of_gt hX1m_pos]; ring
  rw [hrew]
  refine div_nonneg ?_ (le_of_lt (mul_pos (mul_pos (mul_pos hSc_pos hX2_pos) hX0m_pos) hX1m_pos))
  exact hpoly
private lemma br2_intv_k2 {d b bk : ℕ} {a c D gNum : ℤ} {t0 : ℝ}
    (hd8 : 8 ≤ d) (hbk4 : 4 ≤ bk) (hb4 : 4 ≤ b) (hD_z : (0 : ℤ) < D) (hac_z : a ≤ c)
    (hX2_z : ((bk : ℤ) - 3) * c < D * ((d : ℤ) - 1))
    (hta : (a : ℝ) / (D : ℝ) ≤ t0) (htc : t0 ≤ (c : ℝ) / (D : ℝ))
    (hp_a_z : ((bk : ℤ) - 1) * (D * ((d : ℤ) - 2)) ≤ a * ((b : ℤ) * ((b : ℤ) - 1)))
    (hX0_z : ((bk : ℤ) - 1) * ((b : ℤ) * ((b : ℤ) - 1) * c - D * ((d : ℤ) - 2)) <
      (b : ℤ) * ((b : ℤ) - 1) * D * ((d : ℤ) - 1))
    (hbern_ok : p1Nonneg (p1Bern (a4FinPolyE1 (d : ℤ) (b : ℤ) (bk : ℤ) 2 a c D gNum).compile) = true) :
    0 ≤ gap1Br2Norm d b bk t0 ((gNum : ℝ) / 1000) := by
  have hDr_pos : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD_z
  have hd8r : (8 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd8
  have hbk4r : (4 : ℝ) ≤ (bk : ℝ) := Nat.cast_le.mpr hbk4
  have hb4r : (4 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb4
  have hdm2_pos : 0 < (d : ℝ) - 2 := by linarith only [hd8r]
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith only [hb4r]
  have hb1_pos : 0 < (b : ℝ) - 1 := by linarith only [hb4r]
  have hB1_pos : 0 < (b : ℝ) * ((b : ℝ) - 1) := mul_pos hb_pos hb1_pos
  have hbm1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ b)]; norm_num
  have hbkm1 : ((bk - 1 : ℕ) : ℝ) = (bk : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ bk)]; norm_num
  have hbkm2 : ((bk - 2 : ℕ) : ℝ) = (bk : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ bk)]; norm_num
  have hbkm3 : ((bk - 3 : ℕ) : ℝ) = (bk : ℝ) - 3 := by rw [Nat.cast_sub (by omega : 3 ≤ bk)]; norm_num
  obtain ⟨x, hx0, hx1, hx_eq⟩ := exists_tau_of_Icc hta htc
  have hpoly := E1.eval_bern_nonneg hbern_ok hx0 hx1
  set bm1 : ℝ := (b : ℝ) - 1
  set B1 : ℝ := (b : ℝ) * bm1
  set Sc : ℝ := 10000 * bm1 * bm1 * bm1
  set cdiffS : ℝ := (900 - (gNum : ℝ)) * (3 * bm1 * bm1 + 7 * (3 * (bk : ℝ) * (bk : ℝ) - 9 * (bk : ℝ) + 7))
  set ck1S : ℝ := 10 * (gNum : ℝ) * bm1 * bm1 * bm1 +
    (900 - (gNum : ℝ)) * (10 * bm1 * bm1 * bm1 - 3 * ((bk : ℝ) - 2) * bm1 * bm1 - 7 * ((bk : ℝ) - 2) * ((bk : ℝ) - 2) * ((bk : ℝ) - 2))
  set T : ℝ := (a : ℝ) + ((c : ℝ) - (a : ℝ)) * x
  set X2 : ℝ := (D : ℝ) * ((d : ℝ) - 1) - ((bk : ℝ) - 3) * T
  have hT_eq : t0 = T / (D : ℝ) := by rw [hx_eq]; dsimp only [T]; field_simp [ne_of_gt hDr_pos]
  have hT_le_c : T ≤ (c : ℝ) := by
    dsimp only [T]; have : (a : ℝ) ≤ (c : ℝ) := Int.cast_le.mpr hac_z; nlinarith only [this, hx1]
  have hX2_pos : 0 < X2 := by
    have hc_lt : ((bk : ℝ) - 3) * (c : ℝ) < (D : ℝ) * ((d : ℝ) - 1) := by exact_mod_cast hX2_z
    have hmul := mul_le_mul_of_nonneg_left hT_le_c (by linarith only [hbk4r] : 0 ≤ (bk : ℝ) - 3)
    dsimp only [X2]; linarith only [hc_lt, hmul]
  have hx2_eq : gap1Xk20 d bk t0 = X2 / (D : ℝ) := by
    unfold gap1Xk20; rw [hT_eq, hbkm3]; dsimp only [X2]; field_simp [ne_of_gt hDr_pos]
  have hcdiff_eq : gap1Cof b (bk - 1) ((gNum : ℝ) / 1000) - gap1Cof b bk ((gNum : ℝ) / 1000) = cdiffS / Sc := by
    unfold gap1Cof gap1F
    have hbk2 : ((bk - 1 - 1 : ℕ) : ℝ) = (bk : ℝ) - 2 := by
      have h : bk - 1 - 1 = bk - 2 := by omega
      rw [h, hbkm2]
    rw [hbm1, hbkm1, hbk2]; dsimp only [cdiffS, Sc]; field_simp [ne_of_gt hb1_pos]; dsimp only [bm1]; ring
  have hck1_eq : gap1Cof b (bk - 1) ((gNum : ℝ) / 1000) = ck1S / Sc := by
    unfold gap1Cof gap1F
    have hbk2 : ((bk - 1 - 1 : ℕ) : ℝ) = (bk : ℝ) - 2 := by
      have h : bk - 1 - 1 = bk - 2 := by omega
      rw [h, hbkm2]
    rw [hbm1, hbk2]; dsimp only [ck1S, Sc]; field_simp [ne_of_gt hb1_pos]; dsimp only [bm1]; ring
  have hSc_pos : 0 < Sc := by dsimp only [Sc]; positivity
  have hp_le_a : ((bk : ℝ) - 1) * (((d : ℝ) - 2) / B1) ≤ (a : ℝ) / (D : ℝ) := by
    have h1 : ((bk : ℝ) - 1) * ((D : ℝ) * ((d : ℝ) - 2)) ≤ (a : ℝ) * B1 := by dsimp only [B1, bm1]; exact_mod_cast hp_a_z
    rw [le_div_iff₀ hDr_pos]
    have h2 : ((bk : ℝ) - 1) * (((d : ℝ) - 2) / B1) * (D : ℝ) = ((bk : ℝ) - 1) * ((D : ℝ) * ((d : ℝ) - 2)) / B1 := by ring
    rw [h2, div_le_iff₀ hB1_pos]; linarith only [h1]
  have hp_le_t0 : ((bk : ℝ) - 1) * (((d : ℝ) - 2) / B1) ≤ t0 := le_trans hp_le_a hta
  have hδ_le_t0 : ((d : ℝ) - 2) / B1 ≤ t0 := by
    have h1 : 1 * (((d : ℝ) - 2) / B1) ≤ ((bk : ℝ) - 1) * (((d : ℝ) - 2) / B1) :=
      mul_le_mul_of_nonneg_right (by linarith only [hbk4r]) (div_nonneg (le_of_lt hdm2_pos) (le_of_lt hB1_pos))
    linarith only [h1, hp_le_t0]
  have hδ_act : gap1DeltaAct d b t0 = ((d : ℝ) - 2) / B1 := min_eq_right hδ_le_t0
  have hZub1 : gap1ZubOf d b bk t0 = 1 := by
    unfold gap1ZubOf; rw [hδ_act, hbkm1, if_neg (not_lt.mpr hp_le_t0)]
  set BD : ℝ := B1 * (D : ℝ)
  set ds : ℝ := (D : ℝ) * ((d : ℝ) - 2)
  set Ts : ℝ := B1 * T
  set Tm : ℝ := Ts - ds
  set X0 : ℝ := BD * ((d : ℝ) - 1) - ((bk : ℝ) - 1) * Tm
  have hBD_pos : 0 < BD := mul_pos hB1_pos hDr_pos
  have hX0_pos : 0 < X0 := by
    have h1 : ((bk : ℝ) - 1) * (B1 * (c : ℝ) - ds) < BD * ((d : ℝ) - 1) := by
      dsimp only [BD, B1, bm1, ds]; exact_mod_cast hX0_z
    have h2 : Tm ≤ B1 * (c : ℝ) - ds := by dsimp only [Tm, Ts]; nlinarith only [hB1_pos, hT_le_c]
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith only [hbk4r] : 0 ≤ (bk : ℝ) - 1)
    dsimp only [X0]; linarith only [h1, h3]
  have hxw0_eq : gap1XkW d b bk t0 = X0 / BD := by
    unfold gap1XkW; rw [hδ_act, hT_eq, hbkm1]; dsimp only [X0, Tm, Ts, ds, BD]
    field_simp [ne_of_gt hB1_pos, ne_of_gt hDr_pos]
  unfold a4FinPolyE1 at hpoly
  simp only [show (2 == 0) = false by decide, show (2 == 1) = false by decide, Bool.false_eq_true, ite_false,
    E1.eval_add, E1.eval_sub, E1.eval_mul, E1.eval_c, E1.eval_x,
    Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one, Int.cast_natCast] at hpoly
  unfold gap1Br2Norm
  rw [hZub1, mul_one, hδ_act, hxw0_eq, hx2_eq, hcdiff_eq, hck1_eq, hT_eq, hbkm1]
  have hterm : (T / (D : ℝ) - ((bk : ℝ) - 1) * (((d : ℝ) - 2) / B1)) / (X0 / BD) =
      (Ts - ((bk : ℝ) - 1) * ds) / X0 := by
    dsimp only [Ts, ds, BD]; field_simp [ne_of_gt hB1_pos, ne_of_gt hDr_pos, ne_of_gt hX0_pos]
  rw [hterm]
  have hrew : cdiffS / Sc + (Ts - ((bk : ℝ) - 1) * ds) / X0 - (T / (D : ℝ) / (X2 / (D : ℝ))) * (ck1S / Sc) =
      ((cdiffS * X2 - ck1S * T) * X0 + Sc * ((Ts - ((bk : ℝ) - 1) * ds) * X2)) / (Sc * X2 * X0) := by
    field_simp [ne_of_gt hSc_pos, ne_of_gt hDr_pos, ne_of_gt hX2_pos, ne_of_gt hX0_pos]; ring
  rw [hrew]
  refine div_nonneg ?_ (le_of_lt (mul_pos (mul_pos hSc_pos hX2_pos) hX0_pos))
  exact hpoly
private lemma gap1Br2Norm_nonneg_of_checkA4Intv {d m r1 r0 e k : ℕ}
    (hd8 : 8 ≤ d) (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d) (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e)
    (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hgt : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e)
    (hmk : m ≤ k) (hk4 : k ≤ d - 4)
    (hgam_ub : gap1Gam d m r1 r0 e ≤ 2 * (1 + (r1 : ℝ) / ((d - m : ℕ) : ℝ)) / (d : ℝ))
    (hx2_pos : 0 < gap1Xk20 d (d - k) (1 - gap1Theta0 d m r1 r0 e))
    {kind : ℕ} {a c D gNum : ℤ} {src : ℕ} {isLe1 : Bool}
    (hta : (a : ℝ) / (D : ℝ) ≤ 1 - gap1Theta0 d m r1 r0 e)
    (htc : 1 - gap1Theta0 d m r1 r0 e ≤ (c : ℝ) / (D : ℝ))
    (hgam3 : isLe1 = false → gap1Gam d m r1 r0 e ≤ 3 / (d : ℝ))
    (hok : checkA4Intv (d : ℤ) ((d - m : ℕ) : ℤ) ((d - k : ℕ) : ℤ) kind a c D gNum src isLe1 = true) :
    0 ≤ gap1Br2Norm d (d - m) (d - k) (1 - gap1Theta0 d m r1 r0 e) (gap1Gam d m r1 r0 e) := by
  let b : ℕ := d - m
  let bk : ℕ := d - k
  let t0 : ℝ := 1 - gap1Theta0 d m r1 r0 e
  have hbk4 : 4 ≤ bk := by dsimp only [bk]; omega
  have hbk_le : bk ≤ b := by dsimp only [b, bk]; omega
  have hb4 : 4 ≤ b := by omega
  have hd8r : (8 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd8
  have hbk4r : (4 : ℝ) ≤ (bk : ℝ) := Nat.cast_le.mpr hbk4
  have hb4r : (4 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb4
  have hdm1_pos : 0 < (d : ℝ) - 1 := by linarith only [hd8r]
  have hdm2_pos : 0 < (d : ℝ) - 2 := by linarith only [hd8r]
  have hb1_pos : 0 < (b : ℝ) - 1 := by linarith only [hb4r]
  have hB1_pos : 0 < (b : ℝ) * ((b : ℝ) - 1) := by positivity
  have hbm1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ b)]; norm_num
  have hbkm1 : ((bk - 1 : ℕ) : ℝ) = (bk : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ bk)]; norm_num
  have hbkm2 : ((bk - 2 : ℕ) : ℝ) = (bk : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ bk)]; norm_num
  have hbkm3 : ((bk - 3 : ℕ) : ℝ) = (bk : ℝ) - 3 := by rw [Nat.cast_sub (by omega : 3 ≤ bk)]; norm_num
  unfold checkA4Intv at hok; dsimp only at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hD_z, ha_z⟩, hac_z⟩, hg9_z⟩, hX2_z⟩, hG_ok⟩, hkind_ok⟩, hbern_ok⟩ := hok
  simp only [decide_eq_true_eq] at hD_z ha_z hac_z hg9_z hX2_z
  have hDr_pos : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD_z
  have ha_nn : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_z
  have ht0_nn : 0 ≤ t0 := le_trans (div_nonneg ha_nn (le_of_lt hDr_pos)) hta
  have hg_le : gap1Gam d m r1 r0 e ≤ (gNum : ℝ) / 1000 :=
    gap1Gam_le_of_checkA4G hd8 hm1 hm3 hb4 hr1 hr0 he hr1e hgt hgam_ub hD_z hta htc hgam3 hG_ok
  refine le_trans ?_ (gap1Br2Norm_antitone_g (by omega) (by omega) hbk_le ht0_nn hx2_pos hg_le)
  obtain ⟨x, hx0, hx1, hx_eq⟩ := exists_tau_of_Icc hta htc
  have hpoly := E1.eval_bern_nonneg hbern_ok hx0 hx1
  set bm1 : ℝ := (b : ℝ) - 1
  set B1 : ℝ := (b : ℝ) * bm1
  set Sc : ℝ := 10000 * bm1 * bm1 * bm1
  set cdiffS : ℝ := (900 - (gNum : ℝ)) * (3 * bm1 * bm1 + 7 * (3 * (bk : ℝ) * (bk : ℝ) - 9 * (bk : ℝ) + 7))
  set ck1S : ℝ := 10 * (gNum : ℝ) * bm1 * bm1 * bm1 +
    (900 - (gNum : ℝ)) * (10 * bm1 * bm1 * bm1 - 3 * ((bk : ℝ) - 2) * bm1 * bm1 - 7 * ((bk : ℝ) - 2) * ((bk : ℝ) - 2) * ((bk : ℝ) - 2))
  set T : ℝ := (a : ℝ) + ((c : ℝ) - (a : ℝ)) * x
  set X2 : ℝ := (D : ℝ) * ((d : ℝ) - 1) - ((bk : ℝ) - 3) * T
  have hT_eq : t0 = T / (D : ℝ) := by
    dsimp only [t0]; rw [hx_eq]; dsimp only [T]; field_simp [ne_of_gt hDr_pos]
  have hT_le_c : T ≤ (c : ℝ) := by
    dsimp only [T]; have : (a : ℝ) ≤ (c : ℝ) := Int.cast_le.mpr hac_z; nlinarith only [this, hx1]
  have hX2_pos : 0 < X2 := by
    have hc_lt : ((bk : ℝ) - 3) * (c : ℝ) < (D : ℝ) * ((d : ℝ) - 1) := by exact_mod_cast hX2_z
    have hmul := mul_le_mul_of_nonneg_left hT_le_c (by linarith only [hbk4r] : 0 ≤ (bk : ℝ) - 3)
    dsimp only [X2]; linarith only [hc_lt, hmul]
  have hx2_eq : gap1Xk20 d bk t0 = X2 / (D : ℝ) := by
    unfold gap1Xk20; rw [hT_eq, hbkm3]; dsimp only [X2]; field_simp [ne_of_gt hDr_pos]
  have hcdiff_eq : gap1Cof b (bk - 1) ((gNum : ℝ) / 1000) - gap1Cof b bk ((gNum : ℝ) / 1000) = cdiffS / Sc := by
    unfold gap1Cof gap1F
    have hbk2 : ((bk - 1 - 1 : ℕ) : ℝ) = (bk : ℝ) - 2 := by
      have h : bk - 1 - 1 = bk - 2 := by omega
      rw [h, hbkm2]
    rw [hbm1, hbkm1, hbk2]; dsimp only [cdiffS, Sc]; field_simp [ne_of_gt hb1_pos]; dsimp only [bm1]; ring
  have hck1_eq : gap1Cof b (bk - 1) ((gNum : ℝ) / 1000) = ck1S / Sc := by
    unfold gap1Cof gap1F
    have hbk2 : ((bk - 1 - 1 : ℕ) : ℝ) = (bk : ℝ) - 2 := by
      have h : bk - 1 - 1 = bk - 2 := by omega
      rw [h, hbkm2]
    rw [hbm1, hbk2]; dsimp only [ck1S, Sc]; field_simp [ne_of_gt hb1_pos]; dsimp only [bm1]; ring
  have hSc_pos : 0 < Sc := by dsimp only [Sc]; positivity
  by_cases hk0 : kind = 0
  · subst hk0
    simp only [beq_self_eq_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hkind_ok
    have hcδ : (c : ℝ) / (D : ℝ) ≤ ((d : ℝ) - 2) / B1 := by
      have h1 : (c : ℝ) * B1 ≤ (D : ℝ) * ((d : ℝ) - 2) := by dsimp only [B1, bm1]; exact_mod_cast hkind_ok.2
      rw [div_le_div_iff₀ hDr_pos hB1_pos]; linarith only [h1]
    have ht0_le_δ : t0 ≤ ((d : ℝ) - 2) / B1 := le_trans htc hcδ
    have hδ_act : gap1DeltaAct d b t0 = t0 := min_eq_left ht0_le_δ
    have hxw0 : gap1XkW d b bk t0 = (d : ℝ) - 1 := by unfold gap1XkW; rw [hδ_act]; ring
    have hxw1 : gap1Xk1W d b bk t0 = (d : ℝ) - 1 := by unfold gap1Xk1W; rw [hδ_act]; ring
    have hZub_le : gap1ZubOf d b bk t0 ≤ ((d : ℝ) - 1) ^ 2 / ((d : ℝ) - 2) ^ 2 := by
      unfold gap1ZubOf
      by_cases hlt : t0 < ((bk - 1 : ℕ) : ℝ) * gap1DeltaAct d b t0
      · rw [if_pos hlt, hxw0, hxw1, show (d : ℝ) - 1 - 1 = (d : ℝ) - 2 by ring, div_mul_div_comm, sq, sq]
      · rw [if_neg hlt, one_le_div (pow_pos hdm2_pos 2)]; nlinarith only [hdm2_pos]
    have hterm1 : -(((bk : ℝ) - 2) * t0 * (((d : ℝ) - 1) / ((d : ℝ) - 2) ^ 2)) ≤
        ((t0 - ((bk - 1 : ℕ) : ℝ) * gap1DeltaAct d b t0) / gap1XkW d b bk t0) * gap1ZubOf d b bk t0 := by
      rw [hδ_act, hxw0, hbkm1]
      have hnp : (t0 - ((bk : ℝ) - 1) * t0) / ((d : ℝ) - 1) ≤ 0 := by
        have : t0 - ((bk : ℝ) - 1) * t0 = -(((bk : ℝ) - 2) * t0) := by ring
        rw [this]; have : 0 ≤ (bk : ℝ) - 2 := by linarith only [hbk4r]
        have : 0 ≤ ((bk : ℝ) - 2) * t0 := mul_nonneg this ht0_nn
        exact div_nonpos_of_nonpos_of_nonneg (by linarith only [this]) (le_of_lt hdm1_pos)
      have hmul := mul_le_mul_of_nonpos_left hZub_le hnp
      have heq : (t0 - ((bk : ℝ) - 1) * t0) / ((d : ℝ) - 1) * (((d : ℝ) - 1) ^ 2 / ((d : ℝ) - 2) ^ 2) =
          -(((bk : ℝ) - 2) * t0 * (((d : ℝ) - 1) / ((d : ℝ) - 2) ^ 2)) := by
        field_simp [ne_of_gt hdm1_pos, ne_of_gt hdm2_pos]; ring
      linarith only [hmul, heq]
    unfold a4FinPolyE1 at hpoly
    simp only [beq_self_eq_true, ite_true, E1.eval_add, E1.eval_sub, E1.eval_mul, E1.eval_c, E1.eval_x,
      Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one, Int.cast_natCast] at hpoly
    unfold gap1Br2Norm
    suffices hend : 0 ≤ (gap1Cof b (bk - 1) ((gNum : ℝ) / 1000) - gap1Cof b bk ((gNum : ℝ) / 1000)) -
        ((bk : ℝ) - 2) * t0 * (((d : ℝ) - 1) / ((d : ℝ) - 2) ^ 2) -
        (t0 / gap1Xk20 d bk t0) * gap1Cof b (bk - 1) ((gNum : ℝ) / 1000) by
      linarith only [hterm1, hend]
    rw [hcdiff_eq, hck1_eq, hx2_eq, hT_eq]
    have hrew : cdiffS / Sc - ((bk : ℝ) - 2) * (T / (D : ℝ)) * (((d : ℝ) - 1) / ((d : ℝ) - 2) ^ 2) -
          (T / (D : ℝ) / (X2 / (D : ℝ))) * (ck1S / Sc) =
        ((cdiffS * X2 - ck1S * T) * ((D : ℝ) * ((d : ℝ) - 2) * ((d : ℝ) - 2)) -
          Sc * ((bk : ℝ) - 2) * ((d : ℝ) - 1) * (T * X2)) /
        (Sc * (D : ℝ) * ((d : ℝ) - 2) ^ 2 * X2) := by
      field_simp [ne_of_gt hSc_pos, ne_of_gt hDr_pos, ne_of_gt hdm2_pos, ne_of_gt hX2_pos]; ring
    rw [hrew]; refine div_nonneg ?_ (by positivity)
    dsimp only [cdiffS, ck1S, Sc, bm1, X2, T] at hpoly ⊢; linarith only [hpoly]
  · by_cases hk1 : kind = 1
    · subst hk1
      simp only [show (1 == 0) = false by decide, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true,
        Bool.and_eq_true, decide_eq_true_eq] at hkind_ok
      obtain ⟨⟨⟨⟨_, hδa_z⟩, hc_lt_z⟩, hX0m_z⟩, hX1m_z⟩ := hkind_ok
      exact br2_intv_k1 hbk4 hb4 hD_z hac_z hX2_z hta htc hδa_z hc_lt_z hX0m_z hX1m_z hbern_ok
    · by_cases hk2 : kind = 2
      · subst hk2
        simp only [show (2 == 0) = false by decide, show (2 == 1) = false by decide, beq_self_eq_true,
          Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hkind_ok
        obtain ⟨⟨_, hp_a_z⟩, hX0_z⟩ := hkind_ok
        exact br2_intv_k2 hd8 hbk4 hb4 hD_z hac_z hX2_z hta htc hp_a_z hX0_z hbern_ok
      · simp [hk0, hk1, hk2] at hkind_ok
private lemma gap1Br2Norm_nonneg_of_chainAux {d m r1 r0 e k : ℕ}
    (hd8 : 8 ≤ d) (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d) (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e)
    (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hgt : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e)
    (hmk : m ≤ k) (hk4 : k ≤ d - 4)
    (hgam_ub : gap1Gam d m r1 r0 e ≤ 2 * (1 + (r1 : ℝ) / ((d - m : ℕ) : ℝ)) / (d : ℝ))
    (hx2_pos : 0 < gap1Xk20 d (d - k) (1 - gap1Theta0 d m r1 r0 e))
    {hiNum hiDen : ℤ} {isLe1 : Bool}
    (hhiDen_pos : (0 : ℤ) < hiDen)
    (ht_hi : 1 - gap1Theta0 d m r1 r0 e ≤ (hiNum : ℝ) / (hiDen : ℝ))
    (hgam3 : isLe1 = false → gap1Gam d m r1 r0 e ≤ 3 / (d : ℝ)) :
    ∀ (ch : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℕ)) (curNum curDen : ℤ),
      (0 : ℤ) < curDen →
      (curNum : ℝ) / (curDen : ℝ) ≤ 1 - gap1Theta0 d m r1 r0 e →
      checkA4ChainAux (d : ℤ) ((d - m : ℕ) : ℤ) ((d - k : ℕ) : ℤ) curNum curDen hiNum hiDen isLe1 ch = true →
      (ch = [] → False) →
      0 ≤ gap1Br2Norm d (d - m) (d - k) (1 - gap1Theta0 d m r1 r0 e) (gap1Gam d m r1 r0 e) := by
  intro ch
  induction ch with
  | nil => intro _ _ _ _ _ hne; exact False.elim (hne rfl)
  | cons hd tl ih =>
    intro curNum curDen hcurDen_pos hcur_le hok _
    rcases hd with ⟨kind, a, c, D, gNum, src⟩
    unfold checkA4ChainAux at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨ha_cur, hintv_ok⟩, hrest_ok⟩ := hok
    have hD_pos : (0 : ℤ) < D := by
      unfold checkA4Intv at hintv_ok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hintv_ok
      exact hintv_ok.1.1.1.1.1.1.1
    have hDr_pos : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD_pos
    have hcurDen_r : (0 : ℝ) < (curDen : ℝ) := Int.cast_pos.mpr hcurDen_pos
    have ha_le_t0 : (a : ℝ) / (D : ℝ) ≤ 1 - gap1Theta0 d m r1 r0 e := by
      have h1 : (a : ℝ) / (D : ℝ) ≤ (curNum : ℝ) / (curDen : ℝ) := by
        rw [div_le_div_iff₀ hDr_pos hcurDen_r]; exact_mod_cast ha_cur
      exact le_trans h1 hcur_le
    by_cases htc : 1 - gap1Theta0 d m r1 r0 e ≤ (c : ℝ) / (D : ℝ)
    · exact gap1Br2Norm_nonneg_of_checkA4Intv hd8 hm1 hm3 hr1 hr0 he hr1e hgt hmk hk4 hgam_ub hx2_pos
        ha_le_t0 htc hgam3 hintv_ok
    · have hc_le_t0 : (c : ℝ) / (D : ℝ) ≤ 1 - gap1Theta0 d m r1 r0 e := le_of_lt (not_le.mp htc)
      cases tl with
      | nil =>
        unfold checkA4ChainAux at hrest_ok; simp only [decide_eq_true_eq] at hrest_ok
        have hhi_le_c : (hiNum : ℝ) / (hiDen : ℝ) ≤ (c : ℝ) / (D : ℝ) := by
          rw [div_le_div_iff₀ (Int.cast_pos.mpr hhiDen_pos) hDr_pos]; exact_mod_cast hrest_ok
        exact absurd (le_trans ht_hi hhi_le_c) htc
      | cons nxt rest =>
        exact ih c D hD_pos hc_le_t0 hrest_ok (by simp)
private lemma gap1Br2Norm_nonneg_of_chain {d m r1 r0 e k : ℕ}
    (hd8 : 8 ≤ d) (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d) (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e)
    (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hgt : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e)
    (hmk : m ≤ k) (hk4 : k ≤ d - 4)
    (hgam_ub : gap1Gam d m r1 r0 e ≤ 2 * (1 + (r1 : ℝ) / ((d - m : ℕ) : ℝ)) / (d : ℝ))
    (hx2_pos : 0 < gap1Xk20 d (d - k) (1 - gap1Theta0 d m r1 r0 e))
    {loNum loDen hiNum hiDen : ℤ} {isLe1 : Bool}
    (hloDen_pos : (0 : ℤ) < loDen) (hhiDen_pos : (0 : ℤ) < hiDen)
    (ht_lo : (loNum : ℝ) / (loDen : ℝ) ≤ 1 - gap1Theta0 d m r1 r0 e)
    (ht_hi : 1 - gap1Theta0 d m r1 r0 e ≤ (hiNum : ℝ) / (hiDen : ℝ))
    (hgam3 : isLe1 = false → gap1Gam d m r1 r0 e ≤ 3 / (d : ℝ))
    {ch : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℕ)}
    (hok : checkA4Chain (d : ℤ) ((d - m : ℕ) : ℤ) ((d - k : ℕ) : ℤ) loNum loDen hiNum hiDen isLe1 ch = true) :
    0 ≤ gap1Br2Norm d (d - m) (d - k) (1 - gap1Theta0 d m r1 r0 e) (gap1Gam d m r1 r0 e) := by
  cases ch with
  | nil =>
    unfold checkA4Chain at hok; simp only [decide_eq_true_eq] at hok
    have hlt : (hiNum : ℝ) / (hiDen : ℝ) < (loNum : ℝ) / (loDen : ℝ) := by
      rw [div_lt_div_iff₀ (Int.cast_pos.mpr hhiDen_pos) (Int.cast_pos.mpr hloDen_pos)]; exact_mod_cast hok
    linarith only [ht_lo, ht_hi, hlt]
  | cons hd tl =>
    unfold checkA4Chain at hok
    exact gap1Br2Norm_nonneg_of_chainAux hd8 hm1 hm3 hr1 hr0 he hr1e hgt hmk hk4 hgam_ub hx2_pos
      hhiDen_pos ht_hi hgam3 (hd :: tl) loNum loDen hloDen_pos ht_lo hok (by simp)
private lemma checkA4Gt1Table_sound {d b bk : ℕ} {tbl : List (ℤ × ℤ × List (ℕ × ℤ × ℤ × ℤ × ℤ × ℕ))}
    (hbk4 : 4 ≤ bk) (hbk_le : bk ≤ b) (hb_lt : b < d)
    (htbl : checkA4Gt1Table d tbl = true) :
    ∃ ch, checkA4Gt1Row (d : ℤ) ((b : ℤ), (bk : ℤ), ch) = true := by
  unfold checkA4Gt1Table at htbl
  have hb_mem : b ∈ List.range' 4 (d - 4) := List.mem_range'.mpr ⟨b - 4, by omega, by omega⟩
  have h1 := List.all_eq_true.mp htbl b hb_mem
  have hbk_mem : bk ∈ List.range' 4 (b - 3) := List.mem_range'.mpr ⟨bk - 4, by omega, by omega⟩
  have h2 := List.all_eq_true.mp h1 bk hbk_mem
  cases hf : tbl.find? (fun r => r.1 == (b : ℤ) && r.2.1 == (bk : ℤ)) with
  | none => rw [hf] at h2; simp at h2
  | some r =>
    rw [hf] at h2
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rcases r with ⟨r1, r2, ch⟩
    dsimp only at hp
    rw [hp.1, hp.2] at h2
    exact ⟨ch, h2⟩
private lemma checkA4Le1Table_sound {d b bk : ℕ} {tbl : List (ℤ × ℤ × List (ℤ × ℤ × ℤ × ℤ × ℕ))}
    (hbk4 : 4 ≤ bk) (hbk_le : bk ≤ b) (hb_lt : b < d)
    (htbl : checkA4Le1Table d tbl = true) :
    ∃ ch, checkA4Le1Row (d : ℤ) ((b : ℤ), (bk : ℤ), ch) = true := by
  unfold checkA4Le1Table at htbl
  have hb_mem : b ∈ List.range' 4 (d - 4) := List.mem_range'.mpr ⟨b - 4, by omega, by omega⟩
  have h1 := List.all_eq_true.mp htbl b hb_mem
  have hbk_mem : bk ∈ List.range' 4 (b - 3) := List.mem_range'.mpr ⟨bk - 4, by omega, by omega⟩
  have h2 := List.all_eq_true.mp h1 bk hbk_mem
  cases hf : tbl.find? (fun r => r.1 == (b : ℤ) && r.2.1 == (bk : ℤ)) with
  | none => rw [hf] at h2; simp at h2
  | some r =>
    rw [hf] at h2
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rcases r with ⟨r1, r2, ch⟩
    dsimp only at hp
    rw [hp.1, hp.2] at h2
    exact ⟨ch, h2⟩
theorem gap1_A4_Br2_pGT1_le12 {d m r1 r0 e k : ℕ}
    (hd8 : 8 ≤ d) (hd12 : d ≤ 12) (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d)
    (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e)
    (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hgt : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e)
    (hmk : m ≤ k) (hk4 : k ≤ d - 4)
    (hgam_ub : gap1Gam d m r1 r0 e ≤ 2 * (1 + (r1 : ℝ) / ((d - m : ℕ) : ℝ)) / (d : ℝ))
    (hgam3 : gap1Gam d m r1 r0 e ≤ 3 / (d : ℝ))
    (ht0_nn : 0 ≤ 1 - gap1Theta0 d m r1 r0 e)
    (ht0_lt : 1 - gap1Theta0 d m r1 r0 e <
      ((d - k - 1 : ℕ) : ℝ) * (((d : ℝ) - 2) / (((d - m : ℕ) : ℝ) * (((d - m : ℕ) : ℝ) - 1))))
    (hx2_pos : 0 < gap1Xk20 d (d - k) (1 - gap1Theta0 d m r1 r0 e)) :
    0 ≤ gap1Br2Norm d (d - m) (d - k) (1 - gap1Theta0 d m r1 r0 e) (gap1Gam d m r1 r0 e) := by
  let b : ℕ := d - m
  let bk : ℕ := d - k
  have hbk4 : 4 ≤ bk := by dsimp only [bk]; omega
  have hbk_le : bk ≤ b := by dsimp only [b, bk]; omega
  have hb_lt : b < d := by dsimp only [b]; omega
  have hrow : ∃ ch, checkA4Gt1Row (d : ℤ) ((b : ℤ), (bk : ℤ), ch) = true := by
    have hd_cases : d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 := by omega
    rcases hd_cases with rfl | rfl | rfl | rfl | rfl
    · exact checkA4Gt1Table_sound hbk4 hbk_le hb_lt a4_gt1_d8_cert
    · exact checkA4Gt1Table_sound hbk4 hbk_le hb_lt a4_gt1_d9_cert
    · exact checkA4Gt1Table_sound hbk4 hbk_le hb_lt a4_gt1_d10_cert
    · exact checkA4Gt1Table_sound hbk4 hbk_le hb_lt a4_gt1_d11_cert
    · exact checkA4Gt1Table_sound hbk4 hbk_le hb_lt a4_gt1_d12_cert
  obtain ⟨ch, hch⟩ := hrow
  unfold checkA4Gt1Row at hch; dsimp only at hch
  have hB1_z : (0 : ℤ) < (b : ℤ) * ((b : ℤ) - 1) := by
    have : (4 : ℤ) ≤ (b : ℤ) := by exact_mod_cast (show 4 ≤ b by omega)
    nlinarith only [this]
  have ht0_0 : ((0 : ℤ) : ℝ) / ((1 : ℤ) : ℝ) ≤ 1 - gap1Theta0 d m r1 r0 e := by
    rw [Int.cast_zero, zero_div]; exact ht0_nn
  have ht_p : 1 - gap1Theta0 d m r1 r0 e ≤ ((((bk : ℤ) - 1) * ((d : ℤ) - 2) : ℤ) : ℝ) / (((b : ℤ) * ((b : ℤ) - 1) : ℤ) : ℝ) := by
    have hbkm1 : ((d - k - 1 : ℕ) : ℝ) = (bk : ℝ) - 1 := by
      dsimp only [bk]; rw [Nat.cast_sub (by omega : 1 ≤ d - k)]; norm_num
    have hpeq : ((((bk : ℤ) - 1) * ((d : ℤ) - 2) : ℤ) : ℝ) / (((b : ℤ) * ((b : ℤ) - 1) : ℤ) : ℝ) =
        ((d - k - 1 : ℕ) : ℝ) * (((d : ℝ) - 2) / (((d - m : ℕ) : ℝ) * (((d - m : ℕ) : ℝ) - 1))) := by
      rw [hbkm1]; push_cast; ring
    rw [hpeq]; exact le_of_lt ht0_lt
  by_cases h3b : 3 * (b : ℤ) ≤ (d : ℤ)
  · simp only [h3b, ite_true] at hch
    have h3bn : 3 * (d - m) ≤ d := by exact_mod_cast h3b
    have ht_r : 1 - gap1Theta0 d m r1 r0 e ≤ (((b : ℤ) * (d : ℤ) - (d : ℤ) + 1 : ℤ) : ℝ) / (((b : ℤ) * ((b : ℤ) - 1) : ℤ) : ℝ) := by
      have h1 := gap1_t0_le_tRight_small3b hm3 hr1 hgt h3bn
      rw [le_div_iff₀ (Int.cast_pos.mpr hB1_z)]; push_cast; linarith only [h1]
    split_ifs at hch with hmin
    · exact gap1Br2Norm_nonneg_of_chain hd8 hm1 hm3 hr1 hr0 he hr1e hgt hmk hk4 hgam_ub hx2_pos
        (by norm_num) hB1_z ht0_0 ht_r (fun _ => hgam3) hch
    · exact gap1Br2Norm_nonneg_of_chain hd8 hm1 hm3 hr1 hr0 he hr1e hgt hmk hk4 hgam_ub hx2_pos
        (by norm_num) hB1_z ht0_0 ht_p (fun _ => hgam3) hch
  · simp only [h3b, ite_false] at hch
    have h3B1_z : (0 : ℤ) < 3 * (b : ℤ) * ((b : ℤ) - 1) := by linarith only [hB1_z]
    have ht_r : 1 - gap1Theta0 d m r1 r0 e ≤ ((3 * (b : ℤ) * (d : ℤ) - (d : ℤ) - 4 * (b : ℤ) + 1 : ℤ) : ℝ) / ((3 * (b : ℤ) * ((b : ℤ) - 1) : ℤ) : ℝ) := by
      have h1 := gap1_t0_le_tRight_large3b hm1 hm3 hr1 hgt
      rw [le_div_iff₀ (Int.cast_pos.mpr h3B1_z)]; push_cast; linarith only [h1]
    split_ifs at hch with hmin
    · exact gap1Br2Norm_nonneg_of_chain hd8 hm1 hm3 hr1 hr0 he hr1e hgt hmk hk4 hgam_ub hx2_pos
        (by norm_num) h3B1_z ht0_0 ht_r (fun _ => hgam3) hch
    · exact gap1Br2Norm_nonneg_of_chain hd8 hm1 hm3 hr1 hr0 he hr1e hgt hmk hk4 hgam_ub hx2_pos
        (by norm_num) hB1_z ht0_0 ht_p (fun _ => hgam3) hch
theorem gap1_A4_Br2_pLE1_le10 {d m r1 r0 e k : ℕ}
    (hd8 : 8 ≤ d) (hd10 : d ≤ 10) (hm1 : 1 ≤ m) (hm3 : m + 3 ≤ d)
    (hr1 : r1 ≤ d - m) (hr0 : 1 ≤ r0) (he : 1 ≤ e)
    (hr1e : r1 + e ≤ (d - 1) * (d - m))
    (hgt : m + 2 * (d - m) - 2 < 3 * r1 + min r0 e)
    (hmk : m ≤ k) (hk4 : k ≤ d - 4)
    (hgam_ub : gap1Gam d m r1 r0 e ≤ 2 * (1 + (r1 : ℝ) / ((d - m : ℕ) : ℝ)) / (d : ℝ))
    (hp_le : ((d - k - 1 : ℕ) : ℝ) * (((d : ℝ) - 2) / (((d - m : ℕ) : ℝ) * (((d - m : ℕ) : ℝ) - 1))) ≤
      1 - gap1Theta0 d m r1 r0 e)
    (hx2_pos : 0 < gap1Xk20 d (d - k) (1 - gap1Theta0 d m r1 r0 e)) :
    0 ≤ gap1Br2Norm d (d - m) (d - k) (1 - gap1Theta0 d m r1 r0 e) (gap1Gam d m r1 r0 e) := by
  let b : ℕ := d - m
  let bk : ℕ := d - k
  have hbk4 : 4 ≤ bk := by dsimp only [bk]; omega
  have hbk_le : bk ≤ b := by dsimp only [b, bk]; omega
  have hb_lt : b < d := by dsimp only [b]; omega
  have hrow : ∃ ch, checkA4Le1Row (d : ℤ) ((b : ℤ), (bk : ℤ), ch) = true := by
    have hd_cases : d = 8 ∨ d = 9 ∨ d = 10 := by omega
    rcases hd_cases with rfl | rfl | rfl
    · exact checkA4Le1Table_sound hbk4 hbk_le hb_lt a4_le1_d8_cert
    · exact checkA4Le1Table_sound hbk4 hbk_le hb_lt a4_le1_d9_cert
    · exact checkA4Le1Table_sound hbk4 hbk_le hb_lt a4_le1_d10_cert
  obtain ⟨ch, hch⟩ := hrow
  unfold checkA4Le1Row at hch; dsimp only at hch
  have hB1_z : (0 : ℤ) < (b : ℤ) * ((b : ℤ) - 1) := by
    have : (4 : ℤ) ≤ (b : ℤ) := by exact_mod_cast (show 4 ≤ b by omega)
    nlinarith only [this]
  have ht_lo : ((((bk : ℤ) - 1) * ((d : ℤ) - 2) : ℤ) : ℝ) / (((b : ℤ) * ((b : ℤ) - 1) : ℤ) : ℝ) ≤
      1 - gap1Theta0 d m r1 r0 e := by
    have hbkm1 : ((d - k - 1 : ℕ) : ℝ) = (bk : ℝ) - 1 := by
      dsimp only [bk]; rw [Nat.cast_sub (by omega : 1 ≤ d - k)]; norm_num
    have hloeq : ((((bk : ℤ) - 1) * ((d : ℤ) - 2) : ℤ) : ℝ) / (((b : ℤ) * ((b : ℤ) - 1) : ℤ) : ℝ) =
        ((d - k - 1 : ℕ) : ℝ) * (((d : ℝ) - 2) / (((d - m : ℕ) : ℝ) * (((d - m : ℕ) : ℝ) - 1))) := by
      rw [hbkm1]; push_cast; ring
    rw [hloeq]; exact hp_le
  by_cases h3b : 3 * (b : ℤ) ≤ (d : ℤ)
  · simp only [h3b, ite_true] at hch
    have h3bn : 3 * (d - m) ≤ d := by exact_mod_cast h3b
    have ht_hi : 1 - gap1Theta0 d m r1 r0 e ≤ (((b : ℤ) * (d : ℤ) - (d : ℤ) + 1 : ℤ) : ℝ) / (((b : ℤ) * ((b : ℤ) - 1) : ℤ) : ℝ) := by
      have h1 := gap1_t0_le_tRight_small3b hm3 hr1 hgt h3bn
      rw [le_div_iff₀ (Int.cast_pos.mpr hB1_z)]; push_cast; linarith only [h1]
    exact gap1Br2Norm_nonneg_of_chain hd8 hm1 hm3 hr1 hr0 he hr1e hgt hmk hk4 hgam_ub hx2_pos
      hB1_z hB1_z ht_lo ht_hi (fun h => absurd h (by decide)) hch
  · simp only [h3b, ite_false] at hch
    have h3B1_z : (0 : ℤ) < 3 * (b : ℤ) * ((b : ℤ) - 1) := by linarith only [hB1_z]
    have ht_hi : 1 - gap1Theta0 d m r1 r0 e ≤ ((3 * (b : ℤ) * (d : ℤ) - (d : ℤ) - 4 * (b : ℤ) + 1 : ℤ) : ℝ) / ((3 * (b : ℤ) * ((b : ℤ) - 1) : ℤ) : ℝ) := by
      have h1 := gap1_t0_le_tRight_large3b hm1 hm3 hr1 hgt
      rw [le_div_iff₀ (Int.cast_pos.mpr h3B1_z)]; push_cast; linarith only [h1]
    exact gap1Br2Norm_nonneg_of_chain hd8 hm1 hm3 hr1 hr0 he hr1e hgt hmk hk4 hgam_ub hx2_pos
      hB1_z h3B1_z ht_lo ht_hi (fun h => absurd h (by decide)) hch
end A4Br2Finite
section A4Final
theorem gap1_A4_hard :
    ∀ d m r1 r0 e k, 8 ≤ d → 1 ≤ m → m + 3 ≤ d → r1 ≤ d - m → 1 ≤ r0 → 1 ≤ e →
      r1 + e ≤ (d - 1) * (d - m) → m + 2 * (d - m) - 2 < 3 * r1 + min r0 e →
      m ≤ k → k ≤ d - 3 →
      gap1Gam d m r1 r0 e ≤ 2 * (1 + (r1 : ℝ) / ((d - m : ℕ) : ℝ)) / (d : ℝ) →
      0 < gap1M d m r1 r0 e k →
      0 < gap1Eta d m r1 r0 e k →
      ¬ (gap1Eta d m r1 r0 e k ≤ xVal d k (gap1ThetaW d m r1 r0 e) ∧
          ((gap1Eta d m r1 r0 e k / xVal d k (gap1ThetaW d m r1 r0 e)) * gap1AlphaLB d m k ≤
            gap1M d m r1 r0 e k / xVal d (k + 2) (gap1Theta0 d m r1 r0 e) ∨
           gap1C d m r1 r0 e k ≤ 1 - gap1Eta d m r1 r0 e k / xVal d k (gap1ThetaW d m r1 r0 e))) →
      0 ≤ gap1TrueAlg d m r1 r0 e k := by
  intro d m r1 r0 e k hd8 hm1 hm3 hr1 hr0 he hr1e hgt hmk hk3 hgam_ub _hM_pos _heta_pos hnontriv
  by_cases hkd3 : k = d - 3
  · rw [hkd3]; exact gap1_A4_kd3 hd8 hm1 hm3 hr1 hr0 he hr1e hgt hgam_ub
  · have hk4 : k ≤ d - 4 := by omega
    let b : ℕ := d - m
    let bk : ℕ := d - k
    let t0 : ℝ := 1 - gap1Theta0 d m r1 r0 e
    let g : ℝ := gap1Gam d m r1 r0 e
    have hbk4 : 4 ≤ bk := by dsimp only [bk]; omega
    have hbk_le : bk ≤ b := by dsimp only [b, bk]; omega
    have hb4 : 4 ≤ b := by omega
    have hb_le : b ≤ d - 1 := by dsimp only [b]; omega
    have hbridge := gap1TrueAlg_eq_min_Br1_Br2 hm1 hm3 hr1 hr0 he hr1e hgt hmk hk3
    dsimp only at hbridge
    obtain ⟨hTA_eq, hp_iff, ht0_nn, hxw0_pos, hx2_pos, hBr2_of_le⟩ := hbridge
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb4r : (4 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb4
    have hbk4r : (4 : ℝ) ≤ (bk : ℝ) := Nat.cast_le.mpr hbk4
    have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith only [hb4r]
    have hb1_pos : 0 < (b : ℝ) - 1 := by linarith only [hb4r]
    have hdm2_pos : 0 < (d : ℝ) - 2 := by have : (8 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd8; linarith only [this]
    have hB1_pos : 0 < (b : ℝ) * ((b : ℝ) - 1) := mul_pos hb_pos hb1_pos
    let δmax : ℝ := ((d : ℝ) - 2) / ((b : ℝ) * ((b : ℝ) - 1))
    by_cases hp : gap1Eta d m r1 r0 e k ≤ xVal d k (gap1ThetaW d m r1 r0 e)
    ·
      have hlt : gap1M d m r1 r0 e k / xVal d (k + 2) (gap1Theta0 d m r1 r0 e) <
          (gap1Eta d m r1 r0 e k / xVal d k (gap1ThetaW d m r1 r0 e)) * gap1AlphaLB d m k := by
        by_contra hle
        exact hnontriv ⟨hp, Or.inl (not_lt.mp hle)⟩
      rw [hBr2_of_le (le_of_lt hlt)]
      refine mul_nonneg (Nat.cast_nonneg _) ?_
      have hp_t0 : ((bk - 1 : ℕ) : ℝ) * gap1DeltaAct d b t0 ≤ t0 := hp_iff.mp hp
      rcases eq_or_lt_of_le ht0_nn with ht0_0 | ht0_pos
      ·
        have ht0z : t0 = 0 := ht0_0.symm
        have h0d : gap1DeltaAct d b 0 = 0 := min_eq_left (div_nonneg (le_of_lt hdm2_pos) (le_of_lt hB1_pos))
        change 0 ≤ gap1Br2Norm d b bk t0 g
        rw [ht0z]; unfold gap1Br2Norm; rw [h0d]; simp only [mul_zero, sub_self, zero_div, zero_mul, add_zero, sub_zero]
        have hgam_half : g ≤ 1 / 2 := gap1Gam_le_half hd8 hr1 hm3 hgam_ub
        have hc_mono := gap1C_mono_k (r1 := r1) (r0 := r0) (e := e) hm3 hmk (by omega : k + 1 ≤ d - 2) (by linarith only [hgam_half])
        unfold gap1C gap1S at hc_mono; unfold gap1Cof
        have h1 : d - (k + 1) - 1 = bk - 1 - 1 := by dsimp only [bk]; omega
        rw [h1] at hc_mono; linarith only [hc_mono]
      ·
        have hδ_le_t0 : δmax ≤ t0 := by
          by_contra hlt
          have hlt' : t0 < δmax := lt_of_not_ge hlt
          have hact : gap1DeltaAct d b t0 = t0 := min_eq_left (le_of_lt hlt')
          rw [hact] at hp_t0
          have hbkm1 : ((bk - 1 : ℕ) : ℝ) = (bk : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ bk)]; norm_num
          rw [hbkm1] at hp_t0; nlinarith only [hp_t0, hbk4r, ht0_pos]
        have hact : gap1DeltaAct d b t0 = δmax := min_eq_right hδ_le_t0
        rw [hact] at hp_t0
        by_cases hd11 : 11 ≤ d
        · have hgam_4d : g ≤ 4 / (d : ℝ) := by
            have htr1 : (r1 : ℝ) / (b : ℝ) ≤ 1 := (div_le_one hb_pos).mpr (Nat.cast_le.mpr hr1)
            exact le_trans hgam_ub (div_le_div_of_nonneg_right (by linarith only [htr1]) (le_of_lt hd_pos))
          refine le_trans ?_ (gap1Br2Norm_antitone_g (by omega) (by omega) hbk_le ht0_nn hx2_pos hgam_4d)
          exact gap1_A4_Br2_pLE1_ge11 hd11 hm1 hm3 hr1 hgt hmk hk4 hp_t0 hxw0_pos hx2_pos
        · exact gap1_A4_Br2_pLE1_le10 hd8 (by omega) hm1 hm3 hr1 hr0 he hr1e hgt hmk hk4 hgam_ub hp_t0 hx2_pos
    ·
      have ht0_lt_act : t0 < ((bk - 1 : ℕ) : ℝ) * gap1DeltaAct d b t0 := lt_of_not_ge (fun h => hp (hp_iff.mpr h))
      have ht0_lt_p : t0 < ((bk - 1 : ℕ) : ℝ) * δmax :=
        lt_of_lt_of_le ht0_lt_act (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _))
      have ht0_le_d2b : t0 ≤ ((d : ℝ) - 2) / (b : ℝ) := by
        have hbkm1 : ((bk - 1 : ℕ) : ℝ) ≤ (b : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ bk), Nat.cast_one]
          have : (bk : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hbk_le; linarith only [this]
        have h1 : ((bk - 1 : ℕ) : ℝ) * δmax ≤ ((b : ℝ) - 1) * δmax :=
          mul_le_mul_of_nonneg_right hbkm1 (div_nonneg (le_of_lt hdm2_pos) (le_of_lt hB1_pos))
        have h2 : ((b : ℝ) - 1) * δmax = ((d : ℝ) - 2) / (b : ℝ) := by
          dsimp only [δmax]; field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos]
        linarith only [ht0_lt_p, h1, h2]
      have hgam3 : g ≤ 3 / (d : ℝ) :=
        gap1_A4_gam_le_3div hd8 hm1 hm3 hb4 hr1 hr0 he hr1e hgt ht0_le_d2b
      rw [hTA_eq]
      refine le_min ?_ ?_
      · exact le_trans (gap1_A4_Br1_pGT1 hd8 hbk4 hbk_le hb_le ht0_nn ht0_lt_p)
          (gap1Br1_antitone_g (by omega) (by omega) hbk_le hgam3)
      · refine mul_nonneg (Nat.cast_nonneg _) ?_
        by_cases hd13 : 13 ≤ d
        · exact le_trans (gap1_A4_Br2_pGT1_ge13 hd13 hbk4 hbk_le hb_le ht0_nn ht0_lt_p)
            (gap1Br2Norm_antitone_g (by omega) (by omega) hbk_le ht0_nn hx2_pos hgam3)
        · exact gap1_A4_Br2_pGT1_le12 hd8 (by omega) hm1 hm3 hr1 hr0 he hr1e hgt hmk hk4 hgam_ub hgam3 ht0_nn ht0_lt_p hx2_pos

private lemma gap1Theta0_eq_inline (d m r1 r0 e : ℕ) (hd8 : 8 ≤ d) (hm3 : m + 3 ≤ d) (hr1 : r1 ≤ d - m) :
    (((r1 : ℝ) + ↑(min r0 e)) / ↑(d - m) - m) / ↑(d - m - 1) = gap1Theta0 d m r1 r0 e := by
  unfold gap1Theta0 thetaShiftRat shiftRatH
  rw [if_pos (by omega : m ≤ d - 2), if_pos hr1]
  have h1 : d - 1 - m = d - m - 1 := by omega
  rw [h1]; push_cast; rfl

theorem OMA.solution : OMA.R_mo_264127_R1_H2_R1.H2 := by
  intro d m r1 r0 e k hd8 hm1 hm3 hr1 hr0 he hr1e hgt hmk hk3
  dsimp only
  rw [gap1Theta0_eq_inline d m r1 r0 e hd8 hm3 hr1]
  intro hgam hM hη hnt
  exact gap1_A4_hard d m r1 r0 e k hd8 hm1 hm3 hr1 hr0 he hr1e hgt hmk hk3 hgam hM hη hnt
