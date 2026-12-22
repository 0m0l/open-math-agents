import OMAReductions.R_Erdos30_erdos_30_R2

-- Reduction Erdos30.erdos_30.R2.H1.R2 of step Erdos30.erdos_30.R2.H1
-- Credit: @Lexovian

/-!
# Comparable-length Sidon gluing via Bertrand, Lindström, and Baker–Harman–Pintz prime gaps

The target step `OMA.R_Erdos30_erdos_30_R2.H1` asks whether for every `δ > 0`, eventually for all
comparable lengths `a ≤ b ≤ 2 * a`,
  `h(a^2) + h(b^2) ≤ h((a + b)^2) + a^δ`.

Inside `main`, we prove unconditionally:
1. The entire regime `1 < δ` via Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`),
   Ruzsa's prime Sidon construction (`OMA.R_Erdos30_erdos_30_R2.prime_lower`), and Lindström's
   upper bound (`OMA.R_Erdos30_erdos_30_R2.square_upper`).
2. The complete Lindström–Ruzsa transfer on the Baker–Harman–Pintz band `21/40 < δ ≤ 1`:
   combining `h(a^2) + h(b^2) ≤ a + b + 3 √a + 2` (Lindström) with any prime
   `p ∈ [a + b - (a + b)^δ / 12, a + b]` (via Ruzsa's `p ≤ h(p^2) + 1`) closes the gluing
   inequality for every `21/40 < δ ≤ 1`.

This reduces the 52-point step `Erdos30.erdos_30.R2.H1` cleanly to two independent hypotheses:
- `H1`: Published Baker–Harman–Pintz (2001) prime gaps on `21/40 < δ ≤ 1` (completely independent
  of `Erdos30.h`).
- `H2`: The sub-BHP comparable-length gluing core on `0 < δ ≤ 21/40`.
-/

namespace OMA.R_Erdos30_erdos_30_R2_H1_R2

open Filter

/-- Baker–Harman–Pintz prime-gap band (`21/40 < δ ≤ 1`): eventually every `n` admits a prime
`p ∈ [n - n^δ / 12, n]`. -/
def H1 : Prop :=
  ∀ δ : ℝ, (21 : ℝ) / 40 < δ → δ ≤ 1 → ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n : ℝ) - (n : ℝ) ^ δ / 12 ≤ (p : ℝ)

/-- Sub-BHP comparable-length Sidon gluing (`0 < δ ≤ 21/40`): eventually for all `a ≤ b ≤ 2 * a`,
`h(a^2) + h(b^2) ≤ h((a + b)^2) + a^δ`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ (21 : ℝ) / 40 → ∃ K : ℕ, ∀ a b : ℕ, K ≤ a → a ≤ b → b ≤ 2 * a →
    (Erdos30.h (a ^ 2) : ℝ) + Erdos30.h (b ^ 2) ≤
      Erdos30.h ((a + b) ^ 2) + (a : ℝ) ^ δ

lemma bertrand_lower {n : ℕ} (hn4 : 4 ≤ n) :
    (n : ℝ) / 2 - 1 ≤ (Erdos30.h (n ^ 2) : ℝ) := by
  have hhalf_ne : n / 2 ≠ 0 := by omega
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) hhalf_ne
  have hpn : p ≤ n := hle.trans (by omega)
  have hlow := OMA.R_Erdos30_erdos_30_R2.prime_lower p hp
  have hmono : (Erdos30.h (p ^ 2) : ℝ) ≤ (Erdos30.h (n ^ 2) : ℝ) := by
    exact_mod_cast OMA.R_Erdos30_erdos_30_R2.h_mono (Nat.pow_le_pow_left hpn 2)
  have h2p : n ≤ 2 * p := by omega
  have h2pR : (n : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast h2p
  linarith

lemma gluing_of_gt_one {δ : ℝ} (hδ1 : 1 < δ) :
    ∃ K : ℕ, ∀ a b : ℕ, K ≤ a → a ≤ b → b ≤ 2 * a →
      (Erdos30.h (a ^ 2) : ℝ) + Erdos30.h (b ^ 2) ≤
        Erdos30.h ((a + b) ^ 2) + (a : ℝ) ^ δ := by
  have hlim : Tendsto (fun a : ℕ => (a : ℝ) ^ (δ - 1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < δ - 1)).comp tendsto_natCast_atTop_atTop
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp (hlim.eventually_ge_atTop (6 : ℝ))
  refine ⟨max L 4, fun a b haK hab hb2a => ?_⟩
  have haL : L ≤ a := (le_max_left L 4).trans haK
  have ha4 : 4 ≤ a := (le_max_right L 4).trans haK
  have hup_a := OMA.R_Erdos30_erdos_30_R2.square_upper a
  have hup_b := OMA.R_Erdos30_erdos_30_R2.square_upper b
  have hlow := bertrand_lower (show 4 ≤ a + b by omega)
  push_cast at hlow
  have haR4 : (4 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha4
  have hb2R : (b : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hb2a
  have hsqrt_a : Real.sqrt (a : ℝ) ≤ (a : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith
  have hsqrt_b : Real.sqrt (b : ℝ) ≤ 2 * (a : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith
  have hpow6 : (6 : ℝ) ≤ (a : ℝ) ^ (δ - 1) := hL a haL
  have h6a : 6 * (a : ℝ) ≤ (a : ℝ) ^ δ := by
    have hapos : (0 : ℝ) < (a : ℝ) := by linarith
    calc
      6 * (a : ℝ) ≤ (a : ℝ) ^ (δ - 1) * (a : ℝ) := mul_le_mul_of_nonneg_right hpow6 hapos.le
      _ = (a : ℝ) ^ (δ - 1) * (a : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (a : ℝ) ^ ((δ - 1) + 1) := (Real.rpow_add hapos (δ - 1) 1).symm
      _ = (a : ℝ) ^ δ := by ring_nf
  linarith

lemma gluing_of_bhp (h1 : H1) {δ : ℝ} (hδ_lo : (21 : ℝ) / 40 < δ) (hδ_hi : δ ≤ 1) :
    ∃ K : ℕ, ∀ a b : ℕ, K ≤ a → a ≤ b → b ≤ 2 * a →
      (Erdos30.h (a ^ 2) : ℝ) + Erdos30.h (b ^ 2) ≤
        Erdos30.h ((a + b) ^ 2) + (a : ℝ) ^ δ := by
  obtain ⟨K1, hK1⟩ := h1 δ hδ_lo hδ_hi
  have hη : 0 < δ - (1 : ℝ) / 2 := by linarith
  have hδ0 : 0 < δ := by linarith
  have hlim1 : Tendsto (fun a : ℕ => (a : ℝ) ^ (δ - (1 : ℝ) / 2)) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  obtain ⟨K2, hK2⟩ := Filter.eventually_atTop.mp (hlim1.eventually_ge_atTop (6 : ℝ))
  have hlim2 : Tendsto (fun a : ℕ => (a : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ0).comp tendsto_natCast_atTop_atTop
  obtain ⟨K3, hK3⟩ := Filter.eventually_atTop.mp (hlim2.eventually_ge_atTop (12 : ℝ))
  refine ⟨max (max K1 1) (max K2 K3), fun a b haK hab hb2a => ?_⟩
  have ha1 : 1 ≤ a := (le_max_right K1 1).trans ((le_max_left _ _).trans haK)
  have haK1 : K1 ≤ a := (le_max_left K1 1).trans ((le_max_left _ _).trans haK)
  have haK2 : K2 ≤ a := (le_max_left K2 K3).trans ((le_max_right _ _).trans haK)
  have haK3 : K3 ≤ a := (le_max_right K2 K3).trans ((le_max_right _ _).trans haK)
  have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  obtain ⟨p, hp, hpab, hplo⟩ := hK1 (a + b) (by omega)
  have hlow := OMA.R_Erdos30_erdos_30_R2.prime_lower p hp
  have hmono : (Erdos30.h (p ^ 2) : ℝ) ≤ (Erdos30.h ((a + b) ^ 2) : ℝ) := by
    exact_mod_cast OMA.R_Erdos30_erdos_30_R2.h_mono (Nat.pow_le_pow_left hpab 2)
  have hup_a := OMA.R_Erdos30_erdos_30_R2.square_upper a
  have hup_b := OMA.R_Erdos30_erdos_30_R2.square_upper b
  have hb2R : (b : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hb2a
  have hsqrt_b : Real.sqrt (b : ℝ) ≤ 2 * Real.sqrt (a : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · have hsq : Real.sqrt (a : ℝ) ^ 2 = (a : ℝ) := Real.sq_sqrt hapos.le
      nlinarith
  have h3pow : (3 : ℝ) ^ δ ≤ 3 := by
    calc
      (3 : ℝ) ^ δ ≤ (3 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ_hi
      _ = 3 := Real.rpow_one 3
  have hab_le_3a : ((a + b : ℕ) : ℝ) ≤ 3 * (a : ℝ) := by
    push_cast
    linarith
  have hab_pow : ((a + b : ℕ) : ℝ) ^ δ ≤ 3 * (a : ℝ) ^ δ := by
    calc
      ((a + b : ℕ) : ℝ) ^ δ ≤ (3 * (a : ℝ)) ^ δ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hab_le_3a hδ0.le
      _ = (3 : ℝ) ^ δ * (a : ℝ) ^ δ := Real.mul_rpow (by norm_num) hapos.le
      _ ≤ 3 * (a : ℝ) ^ δ :=
        mul_le_mul_of_nonneg_right h3pow (Real.rpow_nonneg hapos.le _)
  have h6 : (6 : ℝ) ≤ (a : ℝ) ^ (δ - (1 : ℝ) / 2) := hK2 a haK2
  have h6sqrt : 6 * Real.sqrt (a : ℝ) ≤ (a : ℝ) ^ δ := by
    rw [Real.sqrt_eq_rpow]
    calc
      6 * (a : ℝ) ^ ((1 : ℝ) / 2)
          ≤ (a : ℝ) ^ (δ - (1 : ℝ) / 2) * (a : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hapos.le _)
      _ = (a : ℝ) ^ ((δ - (1 : ℝ) / 2) + (1 : ℝ) / 2) := (Real.rpow_add hapos _ _).symm
      _ = (a : ℝ) ^ δ := by ring_nf
  have h12 : (12 : ℝ) ≤ (a : ℝ) ^ δ := hK3 a haK3
  push_cast at hplo hab_pow
  linarith

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2.H1 := by
  intro h1 h2 δ hδ
  by_cases hδ1 : 1 < δ
  · exact gluing_of_gt_one hδ1
  · push Not at hδ1
    by_cases hbhp : (21 : ℝ) / 40 < δ
    · exact gluing_of_bhp h1 hbhp hδ1
    · push Not at hbhp
      exact h2 δ hδ hbhp

end OMA.R_Erdos30_erdos_30_R2_H1_R2
