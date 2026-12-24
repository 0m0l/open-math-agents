import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Short-interval fourth moment from the canonical window length

The fourth moment of zeta over an interval of length H in the range
T^(2/3) to T follows from the bound on windows of the canonical length
a^(2/3) starting at each large height a: cover the interval by about
H / T^(2/3) consecutive windows of length T^(2/3), each starting below 2T.
Long intervals of length at least T^(7/8) are taken directly from the
Heath-Brown range.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

open Complex MeasureTheory

/-- Iwaniec (1980) at the canonical window length: the fourth moment of zeta
on the critical line over the window from a to a + a^(2/3). -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ a : ℝ, T₀ ≤ a →
    ∫ t in a..(a + a ^ (2 / 3 : ℝ)), (‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4)
      ≤ C * a ^ (2 / 3 : ℝ) * a ^ η

/-- Heath-Brown (1979) range: the fourth moment over intervals of length at
least T^(7/8), a consequence of the asymptotic with error T^(7/8+ε). -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
    ∀ H : ℝ, T ^ (7 / 8 : ℝ) ≤ H → H ≤ T →
    ∫ t in T..(T + H), (‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4) ≤ C * H * T ^ η

section

private noncomputable def F (t : ℝ) : ℝ := ‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4

private theorem continuous_F : Continuous F := by
  have hz : Continuous (fun t : ℝ => riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hn : (1 / 2 : ℂ) + I * (t : ℂ) ≠ 1 := by
      intro h
      have hr := congrArg Complex.re h
      norm_num [Complex.add_re, Complex.mul_re] at hr
    exact ContinuousAt.comp (g := riemannZeta)
      (f := fun u : ℝ => (1 / 2 : ℂ) + I * (u : ℂ))
      (differentiableAt_riemannZeta hn).continuousAt (by fun_prop)
  exact hz.norm.pow 4

private theorem F_nonneg (t : ℝ) : 0 ≤ F t := by
  unfold F
  positivity

private theorem F_int (a b : ℝ) : IntervalIntegrable F volume a b :=
  continuous_F.intervalIntegrable a b

private theorem cover (T L K : ℝ) (n : ℕ)
    (step : ∀ j : ℕ, j < n → ∫ t in (T + j * L)..(T + (j + 1) * L), F t ≤ K) :
    ∀ m : ℕ, m ≤ n → ∫ t in T..(T + m * L), F t ≤ m * K := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have h1 := ih (Nat.le_of_succ_le hm)
    have h2 := step m hm
    rw [← intervalIntegral.integral_add_adjacent_intervals (F_int T (T + m * L))
      (F_int (T + m * L) (T + ((m + 1 : ℕ) : ℝ) * L))]
    push_cast at h2 ⊢
    have e : ((m : ℝ) + 1) * K = m * K + K := by ring
    rw [e]
    linarith

theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 η hη
  obtain ⟨C₁, hC₁, T₁, hT₁, b1⟩ := h1 η hη
  obtain ⟨C₂, hC₂, T₂, hT₂, b2⟩ := h2 η hη
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C₁ * 2 * (2 : ℝ) ^ η := ⟨_, rfl⟩
  have hKpos : 0 < K := by rw [hK]; positivity
  refine ⟨C₂ + 2 * K, by linarith, max T₁ T₂, le_trans hT₁ (le_max_left _ _), ?_⟩
  intro T hT H hHlo hHhi
  have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  have hT2 : T₂ ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hHpos : 0 < H := lt_of_lt_of_le (Real.rpow_pos_of_pos hT0 _) hHlo
  have hTη : 0 < T ^ η := Real.rpow_pos_of_pos hT0 _
  change ∫ t in T..(T + H), F t ≤ (C₂ + 2 * K) * H * T ^ η
  by_cases hlong : T ^ (7 / 8 : ℝ) ≤ H
  · have hb := b2 T hT2 H hlong hHhi
    change ∫ t in T..(T + H), F t ≤ C₂ * H * T ^ η at hb
    have hK2 : 0 ≤ 2 * K * H * T ^ η :=
      mul_nonneg (mul_nonneg (by linarith) hHpos.le) hTη.le
    have e : (C₂ + 2 * K) * H * T ^ η = C₂ * H * T ^ η + 2 * K * H * T ^ η := by ring
    rw [e]
    linarith
  · obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = T ^ (2 / 3 : ℝ) := ⟨_, rfl⟩
    have hL : 0 < L := by rw [hLdef]; exact Real.rpow_pos_of_pos hT0 _
    have hLH : L ≤ H := by rw [hLdef]; exact hHlo
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈H / L⌉₊ := ⟨_, rfl⟩
    have step : ∀ j : ℕ, j < n →
        ∫ t in (T + j * L)..(T + (j + 1) * L), F t ≤ K * L * T ^ η := by
      intro j hj
      have hjL : (j : ℝ) * L < H := by
        have h0 : (j : ℝ) < H / L := Nat.lt_ceil.mp (hn ▸ hj)
        rwa [lt_div_iff₀ hL] at h0
      obtain ⟨a, ha⟩ : ∃ a : ℝ, a = T + j * L := ⟨_, rfl⟩
      have hj0 : 0 ≤ (j : ℝ) * L := mul_nonneg (Nat.cast_nonneg j) hL.le
      have haT : T ≤ a := by rw [ha]; linarith
      have ha2 : a ≤ 2 * T := by rw [ha]; linarith
      have hLa : L ≤ a ^ (2 / 3 : ℝ) := by
        rw [hLdef]; exact Real.rpow_le_rpow hT0.le haT (by norm_num)
      have hend : T + (j + 1) * L = a + L := by rw [ha]; ring
      rw [hend, ← ha]
      have hmono : ∫ t in a..(a + L), F t ≤ ∫ t in a..(a + a ^ (2 / 3 : ℝ)), F t := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (F_int a (a + L))
          (F_int (a + L) (a + a ^ (2 / 3 : ℝ)))]
        have h0 : 0 ≤ ∫ t in (a + L)..(a + a ^ (2 / 3 : ℝ)), F t :=
          intervalIntegral.integral_nonneg (by linarith) (fun u _ => F_nonneg u)
        linarith
      have hb := b1 a (le_trans hT1 haT)
      change ∫ t in a..(a + a ^ (2 / 3 : ℝ)), F t ≤ C₁ * a ^ (2 / 3 : ℝ) * a ^ η at hb
      have hA : a ^ (2 / 3 : ℝ) ≤ 2 * L := by
        have e1 : a ^ (2 / 3 : ℝ) ≤ (2 * T) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (by linarith) ha2 (by norm_num)
        have e2 : (2 * T) ^ (2 / 3 : ℝ) = (2 : ℝ) ^ (2 / 3 : ℝ) * T ^ (2 / 3 : ℝ) :=
          Real.mul_rpow (by norm_num) hT0.le
        have e3 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
              (by norm_num : (2 / 3 : ℝ) ≤ 1)
        rw [e2, ← hLdef] at e1
        nlinarith
      have hB : a ^ η ≤ (2 : ℝ) ^ η * T ^ η := by
        rw [← Real.mul_rpow (by norm_num) hT0.le]
        exact Real.rpow_le_rpow (by linarith) ha2 hη.le
      have haη : 0 ≤ a ^ η := Real.rpow_nonneg (by linarith) _
      calc ∫ t in a..(a + L), F t ≤ C₁ * a ^ (2 / 3 : ℝ) * a ^ η := hmono.trans hb
        _ ≤ C₁ * (2 * L) * ((2 : ℝ) ^ η * T ^ η) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA hC₁.le) hB haη
            (mul_nonneg hC₁.le (by linarith))
        _ = K * L * T ^ η := by rw [hK]; ring
    have hcov := cover T L (K * L * T ^ η) n step n le_rfl
    have hnH : H ≤ n * L := by
      have h0 : H / L ≤ (n : ℝ) := hn ▸ Nat.le_ceil (H / L)
      rwa [div_le_iff₀ hL] at h0
    have hn2 : (n : ℝ) * L ≤ 2 * H := by
      have h1' : (n : ℝ) < H / L + 1 := hn ▸ Nat.ceil_lt_add_one (div_nonneg hHpos.le hL.le)
      have h2' : 1 ≤ H / L := by rw [le_div_iff₀ hL]; linarith
      have h3' : (n : ℝ) ≤ 2 * (H / L) := by linarith
      calc (n : ℝ) * L ≤ 2 * (H / L) * L := mul_le_mul_of_nonneg_right h3' hL.le
        _ = 2 * H := by rw [mul_assoc, div_mul_cancel₀ H hL.ne']
    have hsub : ∫ t in T..(T + H), F t ≤ ∫ t in T..(T + n * L), F t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (F_int T (T + H))
        (F_int (T + H) (T + n * L))]
      have h0 : 0 ≤ ∫ t in (T + H)..(T + n * L), F t :=
        intervalIntegral.integral_nonneg (by linarith) (fun u _ => F_nonneg u)
      linarith
    have hfin : (n : ℝ) * (K * L * T ^ η) ≤ 2 * K * H * T ^ η := by
      have h0 := mul_le_mul_of_nonneg_right hn2 (mul_nonneg hKpos.le hTη.le)
      have e : (n : ℝ) * (K * L * T ^ η) = (n : ℝ) * L * (K * T ^ η) := by ring
      have e' : 2 * K * H * T ^ η = 2 * H * (K * T ^ η) := by ring
      rw [e, e']
      exact h0
    have hC2 : 0 ≤ C₂ * H * T ^ η := mul_nonneg (mul_nonneg hC₂.le hHpos.le) hTη.le
    have e : (C₂ + 2 * K) * H * T ^ η = C₂ * H * T ^ η + 2 * K * H * T ^ η := by ring
    rw [e]
    linarith

end

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
