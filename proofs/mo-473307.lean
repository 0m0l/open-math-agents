import OMAStatements.S_mo_473307

open OMA.S_mo_473307
open Set Filter Topology
open scoped ContDiff

namespace OMA.P_mo_473307

def freq (k : ℕ) : ℕ := 2 ^ (k + 2).factorial

noncomputable def amp (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ k

lemma freq_pos (k : ℕ) : 0 < freq k := by
  unfold freq
  positivity

lemma freq_pos_real (k : ℕ) : (0 : ℝ) < (freq k : ℝ) := by
  exact_mod_cast freq_pos k

lemma factorial_ge_two (k : ℕ) : 2 ≤ (k + 2).factorial := by
  have h : 2 ≤ k + 2 := by omega
  calc
    2 = Nat.factorial 2 := by decide
    _ ≤ (k + 2).factorial := Nat.factorial_le h

lemma freq_ge_four (k : ℕ) : 4 ≤ freq k := by
  unfold freq
  calc
    4 = 2 ^ 2 := by decide
    _ ≤ 2 ^ (k + 2).factorial := Nat.pow_le_pow_right (by decide) (factorial_ge_two k)

lemma freq_succ (k : ℕ) : freq (k + 1) = freq k ^ (k + 3) := by
  unfold freq
  have hfac : (k + 1 + 2).factorial = (k + 2).factorial * (k + 3) := by
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, Nat.factorial_succ, mul_comm]
  rw [hfac, pow_mul]

lemma freq_mono : Monotone freq := by
  intro j k hjk
  unfold freq
  exact Nat.pow_le_pow_right (by decide) (Nat.factorial_le (by omega))

lemma freq_dvd_of_le {j k : ℕ} (hjk : j ≤ k) : freq j ∣ freq k := by
  unfold freq
  exact pow_dvd_pow 2 (Nat.factorial_le (by omega))

lemma four_mul_freq_dvd_of_lt {m k : ℕ} (hmk : m < k) : 4 * freq m ∣ freq k := by
  unfold freq
  have h1 : 4 * 2 ^ (m + 2).factorial = 2 ^ (2 + (m + 2).factorial) := by
    rw [pow_add]
    ring
  rw [h1]
  apply pow_dvd_pow 2
  have h2 : (m + 3).factorial ≤ (k + 2).factorial := Nat.factorial_le (by omega)
  have h3 : (m + 3).factorial = (m + 3) * (m + 2).factorial := by
    rw [show m + 3 = (m + 2) + 1 by omega, Nat.factorial_succ]
  have h4 : 2 ≤ (m + 2).factorial := factorial_ge_two m
  nlinarith

lemma two_mul_freq_le_succ (k : ℕ) : 2 * freq k ≤ freq (k + 1) := by
  have hdvd : 4 * freq k ∣ freq (k + 1) := four_mul_freq_dvd_of_lt (Nat.lt_succ_self k)
  have hle : 4 * freq k ≤ freq (k + 1) := Nat.le_of_dvd (freq_pos (k + 1)) hdvd
  omega

lemma two_pow_mul_freq_le (k j : ℕ) : 2 ^ j * freq k ≤ freq (k + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      2 ^ (j + 1) * freq k = 2 * (2 ^ j * freq k) := by ring
      _ ≤ 2 * freq (k + j) := Nat.mul_le_mul_left 2 ih
      _ ≤ freq (k + j + 1) := two_mul_freq_le_succ (k + j)
      _ = freq (k + (j + 1)) := by ring_nf

lemma two_pow_le_freq (k : ℕ) : 2 ^ k ≤ freq k := by
  unfold freq
  apply Nat.pow_le_pow_right (by decide)
  have h1 : k ≤ k + 2 := by omega
  have h2 : k + 2 ≤ (k + 2).factorial := Nat.self_le_factorial (k + 2)
  omega

lemma summable_amp : Summable amp := by
  exact summable_geometric_of_lt_one (by positivity) (by norm_num)

lemma amp_pos (k : ℕ) : 0 < amp k := by
  unfold amp
  positivity

lemma amp_le_one (k : ℕ) : amp k ≤ 1 := by
  unfold amp
  exact pow_le_one₀ (by positivity) (by norm_num)

noncomputable def alphaTerm (j : ℕ) : ℝ := ((freq j : ℝ))⁻¹

lemma summable_alphaTerm : Summable alphaTerm := by
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) summable_amp
  · unfold alphaTerm
    positivity
  · unfold alphaTerm amp
    rw [inv_pow]
    have h : (2 : ℝ) ^ j ≤ (freq j : ℝ) := by exact_mod_cast two_pow_le_freq j
    exact inv_anti₀ (by positivity) h

noncomputable def alpha : ℝ := ∑' j, alphaTerm j

noncomputable def tail (k : ℕ) : ℝ := ∑' j, (freq k : ℝ) / (freq (k + 1 + j) : ℝ)

lemma summable_tail (k : ℕ) : Summable (fun j => (freq k : ℝ) / (freq (k + 1 + j) : ℝ)) := by
  have h1 : Summable (fun j => alphaTerm (j + (k + 1))) :=
    (summable_nat_add_iff (k + 1)).2 summable_alphaTerm
  have h2 : Summable (fun j => (freq k : ℝ) * alphaTerm (j + (k + 1))) := h1.mul_left _
  refine h2.congr fun j => ?_
  unfold alphaTerm
  rw [div_eq_mul_inv, show j + (k + 1) = k + 1 + j by omega]

lemma freq_mul_alpha_eq (k : ℕ) :
    (freq k : ℝ) * alpha =
      ((∑ j ∈ Finset.range (k + 1), freq k / freq j : ℕ) : ℝ) + tail k := by
  unfold alpha tail
  rw [← summable_alphaTerm.sum_add_tsum_nat_add (k + 1), mul_add, Finset.mul_sum, ← tsum_mul_left]
  congr 1
  · push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hdvd : freq j ∣ freq k := freq_dvd_of_le hjk
    unfold alphaTerm
    rw [Nat.cast_div hdvd (ne_of_gt (freq_pos_real j)), div_eq_mul_inv]
  · refine tsum_congr fun j => ?_
    unfold alphaTerm
    rw [div_eq_mul_inv, show j + (k + 1) = k + 1 + j by omega]

lemma tail_pos (k : ℕ) : 0 < tail k := by
  unfold tail
  have h0 : (0 : ℝ) < (freq k : ℝ) / (freq (k + 1 + 0) : ℝ) := by
    exact div_pos (freq_pos_real k) (freq_pos_real (k + 1 + 0))
  have hle : (freq k : ℝ) / (freq (k + 1 + 0) : ℝ) ≤
      ∑' j, (freq k : ℝ) / (freq (k + 1 + j) : ℝ) :=
    (summable_tail k).le_tsum 0 (fun j _ => div_nonneg (le_of_lt (freq_pos_real k))
      (le_of_lt (freq_pos_real (k + 1 + j))))
  linarith

lemma tail_le (k : ℕ) : tail k ≤ 2 * (freq k : ℝ) / (freq (k + 1) : ℝ) := by
  unfold tail
  have hterm : ∀ j, (freq k : ℝ) / (freq (k + 1 + j) : ℝ) ≤
      ((freq k : ℝ) / (freq (k + 1) : ℝ)) * (2 : ℝ)⁻¹ ^ j := by
    intro j
    have hnat : 2 ^ j * freq (k + 1) ≤ freq (k + 1 + j) := two_pow_mul_freq_le (k + 1) j
    have hreal : (2 : ℝ) ^ j * (freq (k + 1) : ℝ) ≤ (freq (k + 1 + j) : ℝ) := by
      exact_mod_cast hnat
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ j * (freq (k + 1) : ℝ) := by
      have := freq_pos_real (k + 1)
      positivity
    calc
      (freq k : ℝ) / (freq (k + 1 + j) : ℝ)
          ≤ (freq k : ℝ) / ((2 : ℝ) ^ j * (freq (k + 1) : ℝ)) := by
            exact div_le_div_of_nonneg_left (le_of_lt (freq_pos_real k)) hpos1 hreal
      _ = ((freq k : ℝ) / (freq (k + 1) : ℝ)) * (2 : ℝ)⁻¹ ^ j := by
            rw [inv_pow]
            have h1 : (freq (k + 1) : ℝ) ≠ 0 := ne_of_gt (freq_pos_real (k + 1))
            have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
            field_simp [h1, h2]
  have hsum_rhs : Summable (fun j => ((freq k : ℝ) / (freq (k + 1) : ℝ)) * (2 : ℝ)⁻¹ ^ j) :=
    summable_amp.mul_left _
  have hgeo : ∑' j : ℕ, (2 : ℝ)⁻¹ ^ j = 2 := by
    rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    norm_num
  calc
    ∑' j, (freq k : ℝ) / (freq (k + 1 + j) : ℝ)
        ≤ ∑' j, ((freq k : ℝ) / (freq (k + 1) : ℝ)) * (2 : ℝ)⁻¹ ^ j :=
          (summable_tail k).tsum_le_tsum hterm hsum_rhs
    _ = ((freq k : ℝ) / (freq (k + 1) : ℝ)) * ∑' j, (2 : ℝ)⁻¹ ^ j := tsum_mul_left
    _ = ((freq k : ℝ) / (freq (k + 1) : ℝ)) * 2 := by rw [hgeo]
    _ = 2 * (freq k : ℝ) / (freq (k + 1) : ℝ) := by ring

lemma irrational_alpha : Irrational alpha := by
  rintro ⟨q, hq⟩
  set d : ℕ := q.den
  have hd_pos : 0 < d := q.pos
  have hd_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hmul : (d : ℝ) * alpha = (q.num : ℝ) := by
    rw [← hq, Rat.cast_def]
    dsimp [d]
    field_simp [ne_of_gt hd_real]
  set M : ℕ := ∑ j ∈ Finset.range (d + 1), freq d / freq j
  have h1 : (d : ℝ) * ((freq d : ℝ) * alpha) = (d : ℝ) * (M : ℝ) + (d : ℝ) * tail d := by
    rw [freq_mul_alpha_eq d, mul_add]
  have h2 : (d : ℝ) * ((freq d : ℝ) * alpha) = ((q.num * (freq d : ℤ) : ℤ) : ℝ) := by
    push_cast
    calc
      (d : ℝ) * ((freq d : ℝ) * alpha) = (freq d : ℝ) * ((d : ℝ) * alpha) := by ring
      _ = (freq d : ℝ) * (q.num : ℝ) := by rw [hmul]
      _ = (q.num : ℝ) * (freq d : ℝ) := by ring
  have h3 : (d : ℝ) * tail d = ((q.num * (freq d : ℤ) - (d : ℤ) * (M : ℤ) : ℤ) : ℝ) := by
    push_cast at h2 ⊢
    linarith
  set z : ℤ := q.num * (freq d : ℤ) - (d : ℤ) * (M : ℤ)
  have hz_pos : (0 : ℝ) < (z : ℝ) := by
    rw [← h3]
    exact mul_pos hd_real (tail_pos d)
  have hz_lt_one : (z : ℝ) < 1 := by
    rw [← h3]
    have htle : tail d ≤ 2 * (freq d : ℝ) / (freq (d + 1) : ℝ) := tail_le d
    have hsucc : (freq (d + 1) : ℝ) = (freq d : ℝ) ^ (d + 3) := by exact_mod_cast freq_succ d
    have hbound : 2 * (d : ℝ) * (freq d : ℝ) < (freq (d + 1) : ℝ) := by
      rw [hsucc, show d + 3 = (d + 2) + 1 by omega, pow_succ]
      have hfd_pos : (0 : ℝ) < (freq d : ℝ) := freq_pos_real d
      have hfd_ge : (4 : ℝ) ≤ (freq d : ℝ) := by exact_mod_cast freq_ge_four d
      have hpow : (2 : ℝ) * (d : ℝ) < (4 : ℝ) ^ (d + 2) := by
        have hnat : 2 * d < 4 ^ (d + 2) := by
          have h2d : d < 2 ^ d := Nat.lt_two_pow_self
          have h4d : 2 ^ d ≤ 4 ^ d := Nat.pow_le_pow_left (by decide) d
          calc
            2 * d < 2 * 4 ^ d := by omega
            _ ≤ 16 * 4 ^ d := by omega
            _ = 4 ^ (d + 2) := by ring
        exact_mod_cast hnat
      have hpow2 : (4 : ℝ) ^ (d + 2) ≤ (freq d : ℝ) ^ (d + 2) :=
        pow_le_pow_left₀ (by positivity) hfd_ge (d + 2)
      nlinarith
    calc
      (d : ℝ) * tail d ≤ (d : ℝ) * (2 * (freq d : ℝ) / (freq (d + 1) : ℝ)) :=
        mul_le_mul_of_nonneg_left htle (le_of_lt hd_real)
      _ = (2 * (d : ℝ) * (freq d : ℝ)) / (freq (d + 1) : ℝ) := by ring
      _ < 1 := (div_lt_one (freq_pos_real (d + 1))).2 hbound
  have hz1 : (0 : ℤ) < z := by exact_mod_cast hz_pos
  have hz2 : z < 1 := by exact_mod_cast hz_lt_one
  omega

noncomputable def fTerm (k : ℕ) (x : ℝ) : ℝ :=
  amp k * Real.cos (2 * Real.pi * (freq k : ℝ) * x)

noncomputable def f (x : ℝ) : ℝ := ∑' k, fTerm k x

lemma norm_fTerm_le (k : ℕ) (x : ℝ) : ‖fTerm k x‖ ≤ amp k := by
  unfold fTerm
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (amp_pos k)]
  calc
    amp k * |Real.cos (2 * Real.pi * (freq k : ℝ) * x)|
        ≤ amp k * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (le_of_lt (amp_pos k))
    _ = amp k := mul_one _

lemma summable_fTerm (x : ℝ) : Summable (fun k => fTerm k x) :=
  Summable.of_norm_bounded summable_amp (fun k => norm_fTerm_le k x)

lemma continuous_f : Continuous f := by
  unfold f
  refine continuous_tsum (fun k => ?_) summable_amp (fun k x => norm_fTerm_le k x)
  unfold fTerm
  fun_prop

lemma periodic_fTerm (k : ℕ) : Function.Periodic (fTerm k) 1 := by
  intro x
  unfold fTerm
  have harg : 2 * Real.pi * (freq k : ℝ) * (x + 1) =
      2 * Real.pi * (freq k : ℝ) * x + (freq k : ℕ) * (2 * Real.pi) := by ring
  rw [harg, Real.cos_add_nat_mul_two_pi]

lemma periodic_f : Function.Periodic f 1 := by
  intro x
  unfold f
  refine tsum_congr fun k => periodic_fTerm k x

lemma seven_mul_le_two_mul_two_pow {m : ℕ} (hm : 4 ≤ m) : 7 * m ≤ 2 * 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h2m : 16 ≤ 2 ^ m := by
      calc
        16 = 2 ^ 4 := by decide
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    calc
      7 * (m + 1) = 7 * m + 7 := by ring
      _ ≤ 2 * 2 ^ m + 2 * 2 ^ m := by omega
      _ = 2 * 2 ^ (m + 1) := by ring

lemma f_not_lip (x₀ C ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ C * δ < |f (x₀ + δ) - f x₀| := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt C
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / ε)
  set m : ℕ := max 4 (max N₁ N₂)
  have hm4 : 4 ≤ m := le_max_left _ _
  have hmN₁ : N₁ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hmN₂ : N₂ ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hC_lt : C < (2 : ℝ) ^ m := by
    have h1 : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
    have h2 : (N₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmN₁
    linarith
  have hinv_lt : 1 / (2 * (freq m : ℝ)) < ε := by
    have h1 : (N₂ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmN₂
    have h2 : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
    have h3 : (2 : ℝ) ^ m ≤ (freq m : ℝ) := by exact_mod_cast two_pow_le_freq m
    have h4 : 1 / ε < 2 * (freq m : ℝ) := by linarith
    have hpos : (0 : ℝ) < 2 * (freq m : ℝ) := by
      have := freq_pos_real m
      positivity
    rw [div_lt_iff₀ hpos]
    rw [div_lt_iff₀ hε] at h4
    linarith
  set θ : ℝ := 2 * Real.pi * (freq m : ℝ) * x₀
  have hchoice : ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
      (∀ k, m < k → fTerm k (x₀ + δ) - fTerm k x₀ = 0) ∧
      amp m * (freq m : ℝ) * δ ≤ |fTerm m (x₀ + δ) - fTerm m x₀| := by
    by_cases hcos : (1 : ℝ) / 2 ≤ |Real.cos θ|
    · refine ⟨1 / (2 * (freq m : ℝ)), ?_, hinv_lt, ?_, ?_⟩
      · have := freq_pos_real m
        positivity
      · intro k hmk
        unfold fTerm
        have hdvd4 : 4 * freq m ∣ freq k := four_mul_freq_dvd_of_lt hmk
        have hdvd2 : 2 * freq m ∣ freq k := dvd_trans (⟨2, by ring⟩ : 2 * freq m ∣ 4 * freq m) hdvd4
        obtain ⟨q, hq⟩ := hdvd2
        have harg : 2 * Real.pi * (freq k : ℝ) * (x₀ + 1 / (2 * (freq m : ℝ))) =
            2 * Real.pi * (freq k : ℝ) * x₀ + (q : ℕ) * (2 * Real.pi) := by
          have hqR : (freq k : ℝ) = 2 * (freq m : ℝ) * (q : ℝ) := by
            exact_mod_cast hq
          have hfm : (freq m : ℝ) ≠ 0 := ne_of_gt (freq_pos_real m)
          rw [mul_add, hqR]
          field_simp [hfm]
        rw [harg, Real.cos_add_nat_mul_two_pi, sub_self]
      · unfold fTerm
        have hfm : (freq m : ℝ) ≠ 0 := ne_of_gt (freq_pos_real m)
        have harg : 2 * Real.pi * (freq m : ℝ) * (x₀ + 1 / (2 * (freq m : ℝ))) = θ + Real.pi := by
          dsimp [θ]
          field_simp [hfm]
        rw [harg, Real.cos_add_pi]
        have hsub : amp m * (-Real.cos θ) - amp m * Real.cos θ = -(2 * amp m * Real.cos θ) := by
          ring
        rw [hsub, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (amp_pos m)]
        have hsimp : amp m * (freq m : ℝ) * (1 / (2 * (freq m : ℝ))) = amp m / 2 := by
          field_simp [hfm]
        rw [hsimp]
        have hamp : 0 < amp m := amp_pos m
        nlinarith
    · push_neg at hcos
      refine ⟨1 / (4 * (freq m : ℝ)), ?_, ?_, ?_, ?_⟩
      · have := freq_pos_real m
        positivity
      · have hle : 1 / (4 * (freq m : ℝ)) ≤ 1 / (2 * (freq m : ℝ)) := by
          have := freq_pos_real m
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      · intro k hmk
        unfold fTerm
        obtain ⟨q, hq⟩ := four_mul_freq_dvd_of_lt hmk
        have harg : 2 * Real.pi * (freq k : ℝ) * (x₀ + 1 / (4 * (freq m : ℝ))) =
            2 * Real.pi * (freq k : ℝ) * x₀ + (q : ℕ) * (2 * Real.pi) := by
          have hqR : (freq k : ℝ) = 4 * (freq m : ℝ) * (q : ℝ) := by
            exact_mod_cast hq
          have hfm : (freq m : ℝ) ≠ 0 := ne_of_gt (freq_pos_real m)
          rw [mul_add, hqR]
          field_simp [hfm]
        rw [harg, Real.cos_add_nat_mul_two_pi, sub_self]
      · unfold fTerm
        have hfm : (freq m : ℝ) ≠ 0 := ne_of_gt (freq_pos_real m)
        have harg : 2 * Real.pi * (freq m : ℝ) * (x₀ + 1 / (4 * (freq m : ℝ))) =
            θ + Real.pi / 2 := by
          dsimp [θ]
          field_simp [hfm]
          ring
        rw [harg, Real.cos_add_pi_div_two]
        have hsub : amp m * (-Real.sin θ) - amp m * Real.cos θ =
            -(amp m * (Real.sin θ + Real.cos θ)) := by ring
        rw [hsub, abs_neg, abs_mul, abs_of_pos (amp_pos m)]
        have hsin2 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
        have hcos2 : Real.cos θ ^ 2 < 1 / 4 := by
          have h1 : |Real.cos θ| ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (Real.cos θ)]
          rw [sq_abs] at h1
          linarith
        have hsin_gt : (3 : ℝ) / 4 < |Real.sin θ| := by
          have hsq : ((3 : ℝ) / 4) ^ 2 < |Real.sin θ| ^ 2 := by
            rw [sq_abs]
            linarith
          nlinarith [abs_nonneg (Real.sin θ)]
        have hsum_ge : (1 : ℝ) / 4 ≤ |Real.sin θ + Real.cos θ| := by
          have htri : |Real.sin θ| - |Real.cos θ| ≤ |Real.sin θ + Real.cos θ| := by
            have := abs_add_le (Real.sin θ + Real.cos θ) (-Real.cos θ)
            simp only [add_neg_cancel_right, abs_neg] at this
            linarith
          linarith
        have hsimp : amp m * (freq m : ℝ) * (1 / (4 * (freq m : ℝ))) = amp m * (1 / 4) := by
          field_simp [hfm]
        rw [hsimp]
        exact mul_le_mul_of_nonneg_left hsum_ge (le_of_lt (amp_pos m))
  obtain ⟨δ, hδ_pos, hδ_lt, htail_zero, hmain⟩ := hchoice
  refine ⟨δ, hδ_pos, hδ_lt, ?_⟩
  have hdiff : f (x₀ + δ) - f x₀ =
      (∑ k ∈ Finset.range m, (fTerm k (x₀ + δ) - fTerm k x₀)) +
      (fTerm m (x₀ + δ) - fTerm m x₀) := by
    unfold f
    rw [← (summable_fTerm (x₀ + δ)).tsum_sub (summable_fTerm x₀)]
    rw [tsum_eq_sum (s := Finset.range (m + 1))]
    · rw [Finset.sum_range_succ]
    · intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      exact htail_zero k (Nat.lt_of_succ_le hk)
  have hhead_le : |∑ k ∈ Finset.range m, (fTerm k (x₀ + δ) - fTerm k x₀)| ≤
      7 * (m : ℝ) * (freq (m - 1) : ℝ) * δ := by
    have hterm_le : ∀ k ∈ Finset.range m,
        |fTerm k (x₀ + δ) - fTerm k x₀| ≤ 7 * (freq (m - 1) : ℝ) * δ := by
      intro k hk
      have hkm : k ≤ m - 1 := by
        have := Finset.mem_range.1 hk
        omega
      unfold fTerm
      rw [← mul_sub, abs_mul, abs_of_pos (amp_pos k)]
      have hcos_lip : |Real.cos (2 * Real.pi * (freq k : ℝ) * (x₀ + δ)) -
          Real.cos (2 * Real.pi * (freq k : ℝ) * x₀)| ≤ 2 * Real.pi * (freq k : ℝ) * δ := by
        calc
          |Real.cos (2 * Real.pi * (freq k : ℝ) * (x₀ + δ)) -
              Real.cos (2 * Real.pi * (freq k : ℝ) * x₀)|
              ≤ |2 * Real.pi * (freq k : ℝ) * (x₀ + δ) - 2 * Real.pi * (freq k : ℝ) * x₀| :=
                Real.abs_cos_sub_cos_le _ _
          _ = |2 * Real.pi * (freq k : ℝ) * δ| := by ring_nf
          _ = 2 * Real.pi * (freq k : ℝ) * δ := by
                apply abs_of_pos
                have := Real.pi_pos
                have := freq_pos_real k
                positivity
      have hpi : 2 * Real.pi < 7 := by linarith [Real.pi_lt_d2]
      have hfk_le : (freq k : ℝ) ≤ (freq (m - 1) : ℝ) := by exact_mod_cast freq_mono hkm
      calc
        amp k * |Real.cos (2 * Real.pi * (freq k : ℝ) * (x₀ + δ)) -
            Real.cos (2 * Real.pi * (freq k : ℝ) * x₀)|
            ≤ 1 * (2 * Real.pi * (freq k : ℝ) * δ) :=
              mul_le_mul (amp_le_one k) hcos_lip (abs_nonneg _) (by positivity)
        _ = 2 * Real.pi * (freq k : ℝ) * δ := one_mul _
        _ ≤ 7 * (freq (m - 1) : ℝ) * δ := by
              have hfk_pos := freq_pos_real k
              have h1 : 2 * Real.pi * (freq k : ℝ) ≤ 7 * (freq (m - 1) : ℝ) := by nlinarith
              exact mul_le_mul_of_nonneg_right h1 (le_of_lt hδ_pos)
    calc
      |∑ k ∈ Finset.range m, (fTerm k (x₀ + δ) - fTerm k x₀)|
          ≤ ∑ k ∈ Finset.range m, |fTerm k (x₀ + δ) - fTerm k x₀| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range m, (7 * (freq (m - 1) : ℝ) * δ) := Finset.sum_le_sum hterm_le
      _ = 7 * (m : ℝ) * (freq (m - 1) : ℝ) * δ := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
  have hdom : (2 : ℝ) ^ m ≤ amp m * (freq m : ℝ) - 7 * (m : ℝ) * (freq (m - 1) : ℝ) := by
    have hm_eq : m = (m - 1) + 1 := by omega
    have hsucc : (freq m : ℝ) = (freq (m - 1) : ℝ) ^ (m + 2) := by
      conv_lhs => rw [hm_eq]
      rw [freq_succ (m - 1), show m - 1 + 3 = m + 2 by omega]
      push_cast
      rfl
    have hfm1_ge : (4 : ℝ) ≤ (freq (m - 1) : ℝ) := by exact_mod_cast freq_ge_four (m - 1)
    have hpow_ge : (4 : ℝ) ^ (m + 1) ≤ (freq (m - 1) : ℝ) ^ (m + 1) :=
      pow_le_pow_left₀ (by positivity) hfm1_ge (m + 1)
    have hamp_mul : (4 : ℝ) * (2 : ℝ) ^ m * (freq (m - 1) : ℝ) ≤ amp m * (freq m : ℝ) := by
      rw [hsucc, pow_succ]
      unfold amp
      have h4eq : (2 : ℝ)⁻¹ ^ m * (4 : ℝ) ^ (m + 1) = 4 * (2 : ℝ) ^ m := by
        calc
          (2 : ℝ)⁻¹ ^ m * (4 : ℝ) ^ (m + 1)
              = (2 : ℝ)⁻¹ ^ m * ((2 * 2 : ℝ) ^ m * 4) := by rw [pow_succ]; norm_num
          _ = ((2 : ℝ)⁻¹ * 2) ^ m * (4 * (2 : ℝ) ^ m) := by rw [mul_pow, mul_pow]; ring
          _ = 4 * (2 : ℝ) ^ m := by norm_num
      have hfm1_pos : (0 : ℝ) < (freq (m - 1) : ℝ) := freq_pos_real (m - 1)
      have hmul : (2 : ℝ)⁻¹ ^ m * (4 : ℝ) ^ (m + 1) * (freq (m - 1) : ℝ) ≤
          (2 : ℝ)⁻¹ ^ m * (freq (m - 1) : ℝ) ^ (m + 1) * (freq (m - 1) : ℝ) := by
        gcongr
      rw [h4eq, mul_assoc ((2 : ℝ)⁻¹ ^ m)] at hmul
      exact hmul
    have h7m : 7 * (m : ℝ) ≤ 2 * (2 : ℝ) ^ m := by exact_mod_cast seven_mul_le_two_mul_two_pow hm4
    have hfm1_ge1 : (1 : ℝ) ≤ (freq (m - 1) : ℝ) := by linarith
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    nlinarith
  have hrev : |fTerm m (x₀ + δ) - fTerm m x₀| -
      |∑ k ∈ Finset.range m, (fTerm k (x₀ + δ) - fTerm k x₀)| ≤ |f (x₀ + δ) - f x₀| := by
    rw [hdiff]
    set A : ℝ := ∑ k ∈ Finset.range m, (fTerm k (x₀ + δ) - fTerm k x₀)
    set B : ℝ := fTerm m (x₀ + δ) - fTerm m x₀
    have := abs_add_le (A + B) (-A)
    have heq : A + B + -A = B := by ring
    rw [heq, abs_neg] at this
    linarith
  nlinarith

noncomputable def gTerm (k : ℕ) (x : ℝ) : ℝ := fTerm k (x + alpha) - fTerm k x

noncomputable def g (x : ℝ) : ℝ := f (x + alpha) - f x

lemma g_eq_tsum (x : ℝ) : g x = ∑' k, gTerm k x := by
  unfold g gTerm f
  rw [← (summable_fTerm (x + alpha)).tsum_sub (summable_fTerm x)]

lemma gTerm_eq (k : ℕ) (x : ℝ) :
    gTerm k x = amp k * Real.cos (2 * Real.pi * (freq k : ℝ) * x + 2 * Real.pi * tail k) -
      amp k * Real.cos (2 * Real.pi * (freq k : ℝ) * x) := by
  unfold gTerm fTerm
  congr 1
  congr 1
  set M : ℕ := ∑ j ∈ Finset.range (k + 1), freq k / freq j
  have hmul : (freq k : ℝ) * alpha = (M : ℝ) + tail k := freq_mul_alpha_eq k
  have harg : 2 * Real.pi * (freq k : ℝ) * (x + alpha) =
      (2 * Real.pi * (freq k : ℝ) * x + 2 * Real.pi * tail k) + (M : ℕ) * (2 * Real.pi) := by
    calc
      2 * Real.pi * (freq k : ℝ) * (x + alpha)
          = 2 * Real.pi * (freq k : ℝ) * x + 2 * Real.pi * ((freq k : ℝ) * alpha) := by ring
      _ = 2 * Real.pi * (freq k : ℝ) * x + 2 * Real.pi * ((M : ℝ) + tail k) := by rw [hmul]
      _ = (2 * Real.pi * (freq k : ℝ) * x + 2 * Real.pi * tail k) + (M : ℕ) * (2 * Real.pi) := by
          ring
  rw [harg, Real.cos_add_nat_mul_two_pi]

lemma iteratedDeriv_cos_affine (m : ℕ) (w c : ℝ) :
    iteratedDeriv m (fun x : ℝ => Real.cos (w * x + c)) =
      fun x : ℝ => w ^ m * Real.cos (w * x + c + (m : ℝ) * (Real.pi / 2)) := by
  induction m with
  | zero =>
    ext x
    simp [iteratedDeriv_zero]
  | succ m ih =>
    ext x
    rw [iteratedDeriv_succ, ih]
    have hd : HasDerivAt (fun y : ℝ => w ^ m * Real.cos (w * y + c + (m : ℝ) * (Real.pi / 2)))
        (w ^ m * (-Real.sin (w * x + c + (m : ℝ) * (Real.pi / 2)) * w)) x := by
      have h1 : HasDerivAt (fun y : ℝ => w * y + c + (m : ℝ) * (Real.pi / 2)) w x := by
        simpa using ((hasDerivAt_id x).const_mul w).add_const (c + (m : ℝ) * (Real.pi / 2))
      have h2 := h1.cos
      exact h2.const_mul (w ^ m)
    rw [hd.deriv]
    have hcos : Real.cos (w * x + c + ((m + 1 : ℕ) : ℝ) * (Real.pi / 2)) =
        -Real.sin (w * x + c + (m : ℝ) * (Real.pi / 2)) := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, Real.cos_add_pi_div_two]
    rw [hcos, pow_succ]
    ring

lemma contDiff_gTerm (k : ℕ) : ContDiff ℝ ∞ (gTerm k) := by
  unfold gTerm fTerm
  fun_prop

lemma norm_iteratedFDeriv_gTerm_le (m k : ℕ) (hmk : m ≤ k) (x : ℝ) :
    ‖iteratedFDeriv ℝ m (gTerm k) x‖ ≤ (2 * (2 * Real.pi) ^ (m + 1)) * amp k := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  set w : ℝ := 2 * Real.pi * (freq k : ℝ)
  set c : ℝ := 2 * Real.pi * tail k
  have hfun : gTerm k = (fun y => amp k * Real.cos (w * y + c)) -
      (fun y => amp k * Real.cos (w * y + 0)) := by
    ext y
    simp only [Pi.sub_apply, add_zero]
    exact gTerm_eq k y
  have hcd1 : ContDiff ℝ m (fun y : ℝ => amp k * Real.cos (w * y + c)) := by fun_prop
  have hcd2 : ContDiff ℝ m (fun y : ℝ => amp k * Real.cos (w * y + 0)) := by fun_prop
  have hiter : iteratedDeriv m (gTerm k) x =
      amp k * w ^ m * (Real.cos (w * x + c + (m : ℝ) * (Real.pi / 2)) -
        Real.cos (w * x + 0 + (m : ℝ) * (Real.pi / 2))) := by
    rw [hfun, iteratedDeriv_sub hcd1.contDiffAt hcd2.contDiffAt]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    rw [iteratedDeriv_cos_affine m w c, iteratedDeriv_cos_affine m w 0]
    ring
  rw [hiter, abs_mul, abs_mul, abs_of_pos (amp_pos k)]
  have hw_pos : 0 < w := by
    dsimp [w]
    have := Real.pi_pos
    have := freq_pos_real k
    positivity
  rw [abs_of_pos (pow_pos hw_pos m)]
  have hlip : |Real.cos (w * x + c + (m : ℝ) * (Real.pi / 2)) -
      Real.cos (w * x + 0 + (m : ℝ) * (Real.pi / 2))| ≤ c := by
    calc
      |Real.cos (w * x + c + (m : ℝ) * (Real.pi / 2)) -
          Real.cos (w * x + 0 + (m : ℝ) * (Real.pi / 2))|
          ≤ |(w * x + c + (m : ℝ) * (Real.pi / 2)) - (w * x + 0 + (m : ℝ) * (Real.pi / 2))| :=
            Real.abs_cos_sub_cos_le _ _
      _ = |c| := by ring_nf
      _ = c := abs_of_pos (mul_pos (by positivity) (tail_pos k))
  have htail : c ≤ 2 * Real.pi * (2 * (freq k : ℝ) / (freq (k + 1) : ℝ)) := by
    dsimp [c]
    exact mul_le_mul_of_nonneg_left (tail_le k) (by positivity)
  have hratio : (freq k : ℝ) ^ m * (freq k : ℝ) / (freq (k + 1) : ℝ) ≤ 1 := by
    have hsucc : (freq (k + 1) : ℝ) = (freq k : ℝ) ^ (k + 3) := by exact_mod_cast freq_succ k
    rw [hsucc, ← pow_succ]
    refine (div_le_one (pow_pos (freq_pos_real k) (k + 3))).2 ?_
    have hfk1 : (1 : ℝ) ≤ (freq k : ℝ) := by
      have := freq_ge_four k
      have : (4 : ℝ) ≤ (freq k : ℝ) := by exact_mod_cast this
      linarith
    exact pow_le_pow_right₀ hfk1 (by omega)
  have hamp_w_nonneg : 0 ≤ amp k * w ^ m :=
    mul_nonneg (le_of_lt (amp_pos k)) (pow_nonneg (le_of_lt hw_pos) m)
  calc
    amp k * w ^ m * |Real.cos (w * x + c + (m : ℝ) * (Real.pi / 2)) -
        Real.cos (w * x + 0 + (m : ℝ) * (Real.pi / 2))|
        ≤ amp k * w ^ m * c := mul_le_mul_of_nonneg_left hlip hamp_w_nonneg
    _ ≤ amp k * w ^ m * (2 * Real.pi * (2 * (freq k : ℝ) / (freq (k + 1) : ℝ))) :=
        mul_le_mul_of_nonneg_left htail hamp_w_nonneg
    _ = (2 * (2 * Real.pi) ^ (m + 1)) * amp k *
        ((freq k : ℝ) ^ m * (freq k : ℝ) / (freq (k + 1) : ℝ)) := by
        dsimp [w]
        rw [mul_pow, pow_succ]
        ring
    _ ≤ (2 * (2 * Real.pi) ^ (m + 1)) * amp k * 1 := by
        refine mul_le_mul_of_nonneg_left hratio ?_
        have := Real.pi_pos
        have := amp_pos k
        positivity
    _ = (2 * (2 * Real.pi) ^ (m + 1)) * amp k := mul_one _

lemma contDiff_g : ContDiff ℝ ∞ g := by
  have hg : g = fun x => ∑' k, gTerm k x := funext g_eq_tsum
  rw [hg]
  refine contDiff_tsum_of_eventually (v := fun m k => (2 * (2 * Real.pi) ^ (m + 1)) * amp k)
    contDiff_gTerm (fun m _ => summable_amp.mul_left _) ?_
  intro m _
  rw [Filter.eventually_cofinite]
  refine (Set.finite_lt_nat m).subset ?_
  intro k hk
  simp only [Set.mem_setOf_eq] at hk
  by_contra hnot
  simp only [Set.mem_setOf_eq, not_lt] at hnot
  exact hk (fun x => norm_iteratedFDeriv_gTerm_le m k hnot x)

lemma periodic_g : Function.Periodic g 1 := by
  intro x
  unfold g
  rw [show x + 1 + alpha = (x + alpha) + 1 by ring, periodic_f (x + alpha), periodic_f x]

noncomputable def fBar : Base → ℝ := periodic_f.lift

noncomputable def gBar : Base → ℝ := periodic_g.lift

lemma fBar_coe (x : ℝ) : fBar (x : Base) = f x :=
  Function.Periodic.lift_coe periodic_f x

lemma gBar_coe (x : ℝ) : gBar (x : Base) = g x :=
  Function.Periodic.lift_coe periodic_g x

lemma continuous_fBar : Continuous fBar := by
  exact continuous_coinduced_dom.mpr continuous_f

lemma continuous_gBar : Continuous gBar := by
  exact continuous_coinduced_dom.mpr contDiff_g.continuous

noncomputable def H : Cylinder ≃ₜ Cylinder where
  toFun p := (p.1, p.2 + fBar p.1)
  invFun p := (p.1, p.2 - fBar p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add (continuous_fBar.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (continuous_fBar.comp continuous_fst))

noncomputable def F : Cylinder ≃ₜ Cylinder where
  toFun p := (p.1 + (alpha : Base), p.2 + gBar p.1)
  invFun p := (p.1 - (alpha : Base), p.2 - gBar (p.1 - (alpha : Base)))
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := (continuous_fst.add continuous_const).prodMk
    (continuous_snd.add (continuous_gBar.comp continuous_fst))
  continuous_invFun := (continuous_fst.sub continuous_const).prodMk
    (continuous_snd.sub (continuous_gBar.comp (continuous_fst.sub continuous_const)))

lemma smoothLift_F : SmoothLift F := by
  refine ⟨fun z => (z.1 + alpha, z.2 + g z.1), ?_, ?_⟩
  · exact (contDiff_fst.add contDiff_const).prodMk
      (contDiff_snd.add (contDiff_g.comp contDiff_fst))
  · intro z
    ext
    · simp [cover, F, QuotientAddGroup.mk_add]
    · simp [cover, F, gBar_coe]

lemma smoothLift_F_symm : SmoothLift F.symm := by
  refine ⟨fun z => (z.1 - alpha, z.2 - g (z.1 - alpha)), ?_, ?_⟩
  · exact (contDiff_fst.sub contDiff_const).prodMk
      (contDiff_snd.sub (contDiff_g.comp (contDiff_fst.sub contDiff_const)))
  · intro z
    ext
    · simp [cover, F, QuotientAddGroup.mk_sub]
    · simp [cover, F, ← QuotientAddGroup.mk_sub, gBar_coe]

lemma F_H_eq (z : Cylinder) : F (H z) = H (z.1 + (alpha : Base), z.2) := by
  rcases z with ⟨b, y⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective b
  ext
  · simp [F, H]
  · change y + fBar (x : Base) + gBar (x : Base) = y + fBar ((x : Base) + (alpha : Base))
    rw [← QuotientAddGroup.mk_add, fBar_coe, gBar_coe, fBar_coe]
    unfold g
    ring

lemma F_iterate_H (n : ℕ) (z : Cylinder) :
    F^[n] (H z) = H (z.1 + n • (alpha : Base), z.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, F_H_eq]
    congr 1
    ext
    · rw [add_assoc, succ_nsmul']
      abel
    · rfl

lemma denseRange_nsmul_alpha : DenseRange (fun n : ℕ => n • (alpha : Base)) := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  have hdense_z : DenseRange (fun z : ℤ => z • (alpha : Base)) := by
    rw [AddCircle.denseRange_zsmul_coe_iff]
    simpa using irrational_alpha
  set S : Set Base := closure (range (fun n : ℕ => n • (alpha : Base)))
  have hcomp : IsCompact (univ : Set Base) := isCompact_univ
  obtain ⟨x, -, φ, hφ_mono, hφ_tendsto⟩ :=
    hcomp.tendsto_subseq (x := fun n : ℕ => n • (alpha : Base)) (fun _ => mem_univ _)
  have hneg_mem : -(alpha : Base) ∈ S := by
    have htend : Tendsto (fun k => (φ (k + 1) - φ k - 1) • (alpha : Base)) atTop
        (𝓝 (-(alpha : Base))) := by
      have heq : (fun k => (φ (k + 1) - φ k - 1) • (alpha : Base)) =
          fun k => φ (k + 1) • (alpha : Base) - φ k • (alpha : Base) - (alpha : Base) := by
        ext k
        have hlt : φ k < φ (k + 1) := hφ_mono (Nat.lt_succ_self k)
        have hadd : (φ (k + 1) - φ k - 1) + φ k + 1 = φ (k + 1) := by omega
        have h1 : ((φ (k + 1) - φ k - 1) + φ k + 1) • (alpha : Base) =
            φ (k + 1) • (alpha : Base) := by rw [hadd]
        simp only [add_nsmul, one_nsmul] at h1
        rw [← h1]
        abel
      rw [heq]
      have hshift : Tendsto (fun k => φ (k + 1) • (alpha : Base)) atTop (𝓝 x) :=
        hφ_tendsto.comp (tendsto_add_atTop_nat 1)
      have hlim := (hshift.sub hφ_tendsto).sub (tendsto_const_nhds (x := (alpha : Base)))
      simpa [sub_self, zero_sub] using hlim
    exact mem_closure_of_tendsto htend (Eventually.of_forall fun k => ⟨φ (k + 1) - φ k - 1, rfl⟩)
  have hS_add : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S := by
    intro a ha b hb
    have hmem : (a, b) ∈ S ×ˢ S := ⟨ha, hb⟩
    rw [← closure_prod_eq] at hmem
    have hcont : Continuous (fun p : Base × Base => p.1 + p.2) := continuous_add
    have himg : a + b ∈ closure ((fun p : Base × Base => p.1 + p.2) ''
        (range (fun n : ℕ => n • (alpha : Base)) ×ˢ range (fun n : ℕ => n • (alpha : Base)))) :=
      image_closure_subset_closure_image hcont ⟨(a, b), hmem, rfl⟩
    refine closure_mono ?_ himg
    rintro _ ⟨⟨_, _⟩, ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩, rfl⟩
    exact ⟨m + n, add_nsmul (alpha : Base) m n⟩
  have hS_zero : (0 : Base) ∈ S := subset_closure ⟨0, by simp⟩
  have hS_neg_nsmul : ∀ n : ℕ, n • (-(alpha : Base)) ∈ S := by
    intro n
    induction n with
    | zero => simpa using hS_zero
    | succ n ih =>
      rw [succ_nsmul]
      exact hS_add _ ih _ hneg_mem
  have hsub : range (fun z : ℤ => z • (alpha : Base)) ⊆ S := by
    rintro _ ⟨z, rfl⟩
    cases z with
    | ofNat n =>
      exact subset_closure ⟨n, by simp⟩
    | negSucc n =>
      change Int.negSucc n • (alpha : Base) ∈ S
      have : Int.negSucc n • (alpha : Base) = (n + 1) • (-(alpha : Base)) := by
        rw [negSucc_zsmul, smul_neg]
      rw [this]
      exact hS_neg_nsmul (n + 1)
  have huniv : (univ : Set Base) ⊆ S := by
    rw [← hdense_z.closure_eq]
    exact closure_minimal hsub isClosed_closure
  rw [DenseRange, Dense]
  intro y
  exact huniv (mem_univ y)

lemma orbit_closure_eq (p : Cylinder) :
    closure (range (fun n : ℕ => F^[n] p)) = H '' (univ ×ˢ {(H.symm p).2}) := by
  have hrange : range (fun n : ℕ => F^[n] p) =
      H '' (range (fun n : ℕ => (H.symm p).1 + n • (alpha : Base)) ×ˢ {(H.symm p).2}) := by
    ext q
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨((H.symm p).1 + n • (alpha : Base), (H.symm p).2), ⟨⟨n, rfl⟩, rfl⟩, ?_⟩
      have := F_iterate_H n (H.symm p)
      simpa using this.symm
    · rintro ⟨⟨x, y⟩, ⟨⟨n, rfl⟩, rfl⟩, rfl⟩
      refine ⟨n, ?_⟩
      have := F_iterate_H n (H.symm p)
      simpa using this
  rw [hrange, ← H.image_closure, closure_prod_eq, isClosed_singleton.closure_eq]
  have hdense_shift : DenseRange (fun n : ℕ => (H.symm p).1 + n • (alpha : Base)) :=
    ((Homeomorph.addLeft (H.symm p).1).surjective.denseRange).comp
      denseRange_nsmul_alpha (Homeomorph.addLeft _).continuous
  rw [hdense_shift.closure_eq]

lemma noSmoothArc_leaf (y₀ : ℝ) : NoSmoothArc (H '' (univ ×ˢ {y₀})) := by
  intro a b γ hγ hmap
  set x : ℝ → ℝ := fun t => (γ t).1
  set y : ℝ → ℝ := fun t => (γ t).2
  have hx_cd : ContDiffOn ℝ 1 x (Ioo a b) := contDiffOn_fst.comp hγ (mapsTo_univ _ _)
  have hy_cd : ContDiffOn ℝ 1 y (Ioo a b) := contDiffOn_snd.comp hγ (mapsTo_univ _ _)
  have hrel : ∀ t ∈ Ioo a b, y t = y₀ + f (x t) := by
    intro t ht
    obtain ⟨⟨z, y'⟩, ⟨_, hy'⟩, hEq⟩ := hmap ht
    simp only [mem_singleton_iff] at hy'
    rw [hy'] at hEq
    have h1 : z = (x t : Base) := congrArg Prod.fst hEq
    have h2 : y₀ + fBar z = y t := congrArg Prod.snd hEq
    rw [h1, fBar_coe] at h2
    exact h2.symm
  have hx_const : ∀ t ∈ Ioo a b, ∀ u ∈ Ioo a b, x t = x u := by
    by_contra hnot
    push_neg at hnot
    obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := hnot
    have hx_diff : DifferentiableOn ℝ x (Ioo a b) := hx_cd.differentiableOn (by norm_num)
    have hderiv_ne : ∃ t₀ ∈ Ioo a b, deriv x t₀ ≠ 0 := by
      by_contra hall
      push_neg at hall
      have := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hx_diff hall ht₁ ht₂
      exact hne this
    obtain ⟨t₀, ht₀, hd_ne⟩ := hderiv_ne
    set d : ℝ := deriv x t₀
    set e : ℝ := deriv y t₀
    have hx_at : HasDerivAt x d t₀ :=
      (hx_diff.differentiableAt (isOpen_Ioo.mem_nhds ht₀)).hasDerivAt
    have hy_at : HasDerivAt y e t₀ :=
      ((hy_cd.differentiableOn (by norm_num)).differentiableAt
        (isOpen_Ioo.mem_nhds ht₀)).hasDerivAt
    have hnhds_Ioo : Ioo a b ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀
    have hnhds_x : ∀ᶠ t in 𝓝 t₀, |x t - x t₀ - d * (t - t₀)| ≤ (|d| / 2) * |t - t₀| := by
      have hlo := hx_at.isLittleO.bound (show (0 : ℝ) < |d| / 2 by positivity)
      refine hlo.mono fun t ht => ?_
      simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using ht
    have hnhds_y : ∀ᶠ t in 𝓝 t₀, |y t - y t₀ - e * (t - t₀)| ≤ 1 * |t - t₀| := by
      have hlo := hy_at.isLittleO.bound (show (0 : ℝ) < 1 by norm_num)
      refine hlo.mono fun t ht => ?_
      simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using ht
    have hnhds := Filter.inter_mem hnhds_Ioo (Filter.inter_mem hnhds_x hnhds_y)
    rw [Metric.mem_nhds_iff] at hnhds
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := hnhds
    set r : ℝ := r₀ / 2
    have hr_pos : 0 < r := by positivity
    have hball : ∀ t ∈ Icc (t₀ - r) (t₀ + r),
        t ∈ Ioo a b ∧ |x t - x t₀ - d * (t - t₀)| ≤ (|d| / 2) * |t - t₀| ∧
        |y t - y t₀ - e * (t - t₀)| ≤ |t - t₀| := by
      intro t ht
      have hdist : dist t t₀ < r₀ := by
        rw [Real.dist_eq, abs_lt]
        have hr_eq : r = r₀ / 2 := rfl
        constructor <;> linarith [ht.1, ht.2, hr_eq]
      have h := hr₀ hdist
      exact ⟨h.1, h.2.1, by simpa using h.2.2⟩
    set ε : ℝ := (|d| / 2) * r
    have hε_pos : 0 < ε := by positivity
    set C : ℝ := 2 * (|e| + 1) / |d|
    obtain ⟨δ, hδ_pos, hδ_lt, hδ_gt⟩ := f_not_lip (x t₀) C ε hε_pos
    have hex_t : ∃ t ∈ Icc (t₀ - r) (t₀ + r), x t = x t₀ + δ := by
      have hcont : ContinuousOn x (Icc (t₀ - r) (t₀ + r)) :=
        hx_cd.continuousOn.mono fun t ht => (hball t ht).1
      by_cases hd_pos : 0 < d
      · have hright : x t₀ + ε ≤ x (t₀ + r) := by
          have hb := (hball (t₀ + r) ⟨by linarith, by linarith⟩).2.1
          have hsub : t₀ + r - t₀ = r := by ring
          rw [hsub, abs_of_pos hr_pos, abs_of_pos hd_pos] at hb
          have hle := (abs_le.1 hb).1
          dsimp [ε]
          rw [abs_of_pos hd_pos]
          linarith
        have hmem : x t₀ + δ ∈ Icc (x t₀) (x (t₀ + r)) := ⟨by linarith, by linarith⟩
        obtain ⟨t, ht_mem, hxt⟩ := intermediate_value_Icc (by linarith : t₀ ≤ t₀ + r)
          (hcont.mono (Icc_subset_Icc (by linarith) le_rfl)) hmem
        exact ⟨t, ⟨by linarith [ht_mem.1], ht_mem.2⟩, hxt⟩
      · have hd_neg : d < 0 := lt_of_le_of_ne (not_lt.1 hd_pos) hd_ne
        have hleft : x t₀ + ε ≤ x (t₀ - r) := by
          have hb := (hball (t₀ - r) ⟨by linarith, by linarith⟩).2.1
          have hsub : t₀ - r - t₀ = -r := by ring
          rw [hsub, abs_neg, abs_of_pos hr_pos, abs_of_neg hd_neg] at hb
          have hle := (abs_le.1 hb).1
          dsimp [ε]
          rw [abs_of_neg hd_neg]
          linarith
        have hmem : x t₀ + δ ∈ Icc (x t₀) (x (t₀ - r)) := ⟨by linarith, by linarith⟩
        obtain ⟨t, ht_mem, hxt⟩ := intermediate_value_Icc' (by linarith : t₀ - r ≤ t₀)
          (hcont.mono (Icc_subset_Icc le_rfl (by linarith))) hmem
        exact ⟨t, ⟨ht_mem.1, by linarith [ht_mem.2]⟩, hxt⟩
    obtain ⟨t, ht_mem, hxt⟩ := hex_t
    obtain ⟨ht_Ioo, hbx, hby⟩ := hball t ht_mem
    have hlower : (|d| / 2) * |t - t₀| ≤ δ := by
      have h1 : |d| * |t - t₀| - |x t - x t₀| ≤ |x t - x t₀ - d * (t - t₀)| := by
        have := abs_add_le (x t - x t₀ - d * (t - t₀)) (-(x t - x t₀))
        have heq : x t - x t₀ - d * (t - t₀) + -(x t - x t₀) = -(d * (t - t₀)) := by ring
        rw [heq, abs_neg, abs_neg, abs_mul] at this
        linarith
      have h2 : |x t - x t₀| = δ := by
        rw [hxt, add_sub_cancel_left, abs_of_pos hδ_pos]
      linarith
    have hupper : |y t - y t₀| ≤ (|e| + 1) * |t - t₀| := by
      have h1 : |y t - y t₀| - |e| * |t - t₀| ≤ |y t - y t₀ - e * (t - t₀)| := by
        have := abs_add_le (y t - y t₀ - e * (t - t₀)) (e * (t - t₀))
        simp only [sub_add_cancel, abs_mul] at this
        linarith
      linarith
    have hfy : |f (x t₀ + δ) - f (x t₀)| = |y t - y t₀| := by
      rw [← hxt, hrel t ht_Ioo, hrel t₀ ht₀]
      ring_nf
    have hbound : |f (x t₀ + δ) - f (x t₀)| ≤ C * δ := by
      rw [hfy]
      have hd_abs_pos : 0 < |d| := abs_pos.2 hd_ne
      have hdt : |t - t₀| ≤ 2 * δ / |d| := by
        rw [le_div_iff₀ hd_abs_pos]
        linarith
      calc
        |y t - y t₀| ≤ (|e| + 1) * |t - t₀| := hupper
        _ ≤ (|e| + 1) * (2 * δ / |d|) := mul_le_mul_of_nonneg_left hdt (by positivity)
        _ = C * δ := by
            dsimp [C]
            ring
    linarith
  intro t ht u hu
  ext
  · exact hx_const t ht u hu
  · change y t = y u
    rw [hrel t ht, hrel u hu, hx_const t ht u hu]

end OMA.P_mo_473307

theorem OMA.solution : type_of% @OMA.S_mo_473307.main := by
  refine ⟨OMA.P_mo_473307.F, OMA.P_mo_473307.H,
    OMA.P_mo_473307.smoothLift_F, OMA.P_mo_473307.smoothLift_F_symm, ?_⟩
  intro p
  refine ⟨fun n => OMA.P_mo_473307.F^[n] p, ?_, ?_, ?_⟩
  · exact ⟨rfl, fun n => (Function.iterate_succ_apply' OMA.P_mo_473307.F n p).symm⟩
  · exact OMA.P_mo_473307.orbit_closure_eq p
  · rw [OMA.P_mo_473307.orbit_closure_eq p]
    exact OMA.P_mo_473307.noSmoothArc_leaf (OMA.P_mo_473307.H.symm p).2
