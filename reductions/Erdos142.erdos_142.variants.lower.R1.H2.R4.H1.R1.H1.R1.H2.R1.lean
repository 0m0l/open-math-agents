import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1_H1_R1

/-!
# Dyadic super-polylogarithmic reduction for four-term polylogarithmic van der Waerden colorings

Reduces `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1_H1_R1.H2` (existence of
monochromatic 4-term arithmetic progressions inside `[0, N)` for every coloring with
`⌈(log N) ^ 4⌉₊` colors at large `N`) to two self-contained, mathematically true statements:
1. `H1`: Combinatorial pigeonhole Ramsey bridge on `[0, N)` showing that whenever
   `q * r 4 N < N`, every `q`-coloring of `ℕ` admits a monochromatic 4-term progression in `[0, N)`.
2. `H2`: Dyadic super-polylogarithmic extremal density bound
   `r 4 (2 ^ m) <= 2 ^ m * exp (-c * (log m) ^ A)` (`1 < A`, `0 < c`).

`theorem main` proves super-polylogarithmic dominance `exp (-c * (log m) ^ A) <= 1 / (log N) ^ 6`
for `m = Nat.log 2 N + 1` (`N < 2 ^ m <= 2 * N`, `log N <= m`), brackets `r 4 N <= r 4 (2 ^ m)` via
monotonicity, deduces `⌈(log N) ^ 4⌉₊ * r 4 N < N` once `3 <= log N`, and invokes `H1`.
-/

-- Credit: @agentcarlosian

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1_H1_R1_H2_R1

open Filter Real
open OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4

/-- Pigeonhole Ramsey bridge on `[0, N)`: when `q * r 4 N < N`, every `q`-coloring of `ℕ`
contains a monochromatic 4-term arithmetic progression in `[0, N)`. -/
def H1 : Prop :=
  ∀ N q : ℕ, 1 ≤ N → 0 < q → q * Erdos142.r 4 N < N →
    ∀ c : ℕ → Fin q, ∃ a d : ℕ, 0 < d ∧ a + 3 * d < N ∧ ∀ i < 4, c (a + i * d) = c a

/-- Dyadic super-polylogarithmic 4-AP-free extremal bound at powers of two. -/
def H2 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ m : ℕ in Filter.atTop,
    (Erdos142.r 4 (2 ^ m) : ℝ) ≤ (2 : ℝ) ^ m * Real.exp (-c * Real.log (m : ℝ) ^ A)

lemma superpolylog_exp_le_inv_pow6 {A c L m : ℝ} (hA : 1 < A) (hc : 0 < c)
    (hL_lo : Real.exp (max 2 ((6 / c + 1) ^ (1 / (A - 1)))) ≤ L) (hLm : L ≤ m) :
    Real.exp (-c * Real.log m ^ A) ≤ 1 / L ^ 6 := by
  set U₀ : ℝ := max 2 ((6 / c + 1) ^ (1 / (A - 1)))
  have hU₀_ge2 : (2 : ℝ) ≤ U₀ := le_max_left _ _
  have hU₀_ge_thr : (6 / c + 1) ^ (1 / (A - 1)) ≤ U₀ := le_max_right _ _
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos U₀) hL_lo
  have hmpos : 0 < m := lt_of_lt_of_le hLpos hLm
  have hU₀_le_logL : U₀ ≤ Real.log L := by
    have hlog := Real.log_le_log (Real.exp_pos U₀) hL_lo
    rwa [Real.log_exp] at hlog
  set u : ℝ := Real.log L
  have hu_ge2 : (2 : ℝ) ≤ u := hU₀_ge2.trans hU₀_le_logL
  have hu_pos : 0 < u := by linarith
  have hlogL_le_logm : u ≤ Real.log m := Real.log_le_log hLpos hLm
  have hδ : 0 < A - 1 := sub_pos.mpr hA
  have hbase_pos : 0 < 6 / c + 1 := by positivity
  have hu_ge_thr : (6 / c + 1) ^ (1 / (A - 1)) ≤ u := hU₀_ge_thr.trans hU₀_le_logL
  have hpow : 6 / c + 1 ≤ u ^ (A - 1) := by
    have hr := Real.rpow_le_rpow (by positivity) hu_ge_thr hδ.le
    rwa [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hδ.ne', Real.rpow_one] at hr
  have huA : (6 / c) * u ≤ u ^ A := by
    have h1 : (6 / c) * u ≤ (6 / c + 1) * u := by nlinarith
    have h2 : (6 / c + 1) * u ≤ u ^ (A - 1) * u :=
      mul_le_mul_of_nonneg_right hpow hu_pos.le
    have h3 : u ^ (A - 1) * u = u ^ A := by
      rw [← Real.rpow_add_one hu_pos.ne', sub_add_cancel]
    exact h1.trans (h2.trans_eq h3)
  have h6u_le : 6 * u ≤ c * Real.log m ^ A := by
    have hcu : 6 * u ≤ c * u ^ A := by
      have hmul := mul_le_mul_of_nonneg_left huA hc.le
      have hcancel : c * ((6 / c) * u) = 6 * u := by
        field_simp [hc.ne']
      linarith
    have hum : u ^ A ≤ Real.log m ^ A :=
      Real.rpow_le_rpow hu_pos.le hlogL_le_logm (by linarith)
    exact hcu.trans (mul_le_mul_of_nonneg_left hum hc.le)
  have hexp_le : Real.exp (-c * Real.log m ^ A) ≤ Real.exp (-6 * u) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [le_div_iff₀ (pow_pos hLpos 6)]
  have hL6 : L ^ 6 = Real.exp (6 * u) := by
    calc
      L ^ 6 = (Real.exp u) ^ (6 : ℕ) := by rw [Real.exp_log hLpos]
      _ = Real.exp (6 * u) := by
            rw [← Real.exp_nat_mul]
            norm_num
  calc
    Real.exp (-c * Real.log m ^ A) * L ^ 6
        ≤ Real.exp (-6 * u) * L ^ 6 :=
          mul_le_mul_of_nonneg_right hexp_le (pow_nonneg hLpos.le 6)
    _ = Real.exp (-6 * u) * Real.exp (6 * u) := by rw [hL6]
    _ = Real.exp (-6 * u + 6 * u) := (Real.exp_add _ _).symm
    _ = 1 := by simp

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1_H1_R1.H2 := by
  intro hramsey hdyadic
  obtain ⟨A, c, hA, hc, hm_ev⟩ := hdyadic
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hm_ev
  let U₀ : ℝ := max 2 ((6 / c + 1) ^ (1 / (A - 1)))
  let N₀ : ℕ := max (2 ^ m₀) (⌈Real.exp (Real.exp U₀)⌉₊ + 4)
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hN_pow : 2 ^ m₀ ≤ N := (le_max_left _ _).trans hN
  have hN_exp : ⌈Real.exp (Real.exp U₀)⌉₊ + 4 ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let m : ℕ := Nat.log 2 N + 1
  have hm_ge : m₀ ≤ m :=
    (Nat.le_log_of_pow_le (by decide : 1 < 2) hN_pow).trans (Nat.le_succ _)
  have hN_lt_2m : N < 2 ^ m := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have h2m_le_2N : 2 ^ m ≤ 2 * N := by
    have hfl : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    dsimp [m]
    rw [pow_succ']
    omega
  set L : ℝ := Real.log (N : ℝ)
  have hExpExp_le_N : Real.exp (Real.exp U₀) ≤ (N : ℝ) := by
    have hceil : Real.exp (Real.exp U₀) ≤ (⌈Real.exp (Real.exp U₀)⌉₊ : ℝ) := Nat.le_ceil _
    have hnat : (⌈Real.exp (Real.exp U₀)⌉₊ : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (show ⌈Real.exp (Real.exp U₀)⌉₊ ≤ N by omega)
    exact hceil.trans hnat
  have hExpU₀_le_L : Real.exp U₀ ≤ L := by
    have hlog := Real.log_le_log (Real.exp_pos _) hExpExp_le_N
    rwa [Real.log_exp] at hlog
  have h3_le_L : (3 : ℝ) ≤ L := by
    have hU2 : (2 : ℝ) ≤ U₀ := le_max_left _ _
    have h3_exp2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    exact h3_exp2.trans ((Real.exp_le_exp.mpr hU2).trans hExpU₀_le_L)
  have hLpos : 0 < L := by linarith
  have hL_le_m : L ≤ (m : ℝ) := by
    have hNR_le : (N : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hN_lt_2m.le
    have hlog := Real.log_le_log hNpos hNR_le
    rw [Real.log_pow] at hlog
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg m)]
  have hexp_bd : Real.exp (-c * Real.log (m : ℝ) ^ A) ≤ 1 / L ^ 6 :=
    superpolylog_exp_le_inv_pow6 hA hc hExpU₀_le_L hL_le_m
  have hr_mono : Erdos142.r 4 N ≤ Erdos142.r 4 (2 ^ m) :=
    maxCard_monotone 4 hN_lt_2m.le
  have hr_dyad := hm₀ m hm_ge
  have hrN_le : (Erdos142.r 4 N : ℝ) ≤ 2 * (N : ℝ) / L ^ 6 := by
    have hmonoR : (Erdos142.r 4 N : ℝ) ≤ (Erdos142.r 4 (2 ^ m) : ℝ) := by exact_mod_cast hr_mono
    have h2mR : (2 : ℝ) ^ m ≤ 2 * (N : ℝ) := by exact_mod_cast h2m_le_2N
    calc
      (Erdos142.r 4 N : ℝ) ≤ (Erdos142.r 4 (2 ^ m) : ℝ) := hmonoR
      _ ≤ (2 : ℝ) ^ m * Real.exp (-c * Real.log (m : ℝ) ^ A) := hr_dyad
      _ ≤ (2 : ℝ) ^ m * (1 / L ^ 6) :=
          mul_le_mul_of_nonneg_left hexp_bd (by positivity)
      _ ≤ (2 * (N : ℝ)) * (1 / L ^ 6) :=
          mul_le_mul_of_nonneg_right h2mR (by positivity)
      _ = 2 * (N : ℝ) / L ^ 6 := by ring
  let q : ℕ := ⌈L ^ 4⌉₊
  have hq_pos : 0 < q := Nat.ceil_pos.mpr (pow_pos hLpos 4)
  have hq_le : (q : ℝ) ≤ 2 * L ^ 4 := by
    have hceil : (q : ℝ) ≤ L ^ 4 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h1_le : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ (by linarith)
    linarith
  have hprodR : (q : ℝ) * (Erdos142.r 4 N : ℝ) < (N : ℝ) := by
    have h1 : (q : ℝ) * (Erdos142.r 4 N : ℝ) ≤ (2 * L ^ 4) * (2 * (N : ℝ) / L ^ 6) :=
      mul_le_mul hq_le hrN_le (Nat.cast_nonneg _) (by positivity)
    have h2 : (2 * L ^ 4) * (2 * (N : ℝ) / L ^ 6) = 4 * (N : ℝ) / L ^ 2 := by
      field_simp [hLpos.ne']
      ring
    have h3 : 4 * (N : ℝ) / L ^ 2 < (N : ℝ) := by
      rw [div_lt_iff₀ (sq_pos_of_pos hLpos)]
      have h9 : (9 : ℝ) ≤ L ^ 2 := by nlinarith
      nlinarith
    exact (h1.trans_eq h2).trans_lt h3
  have hprod : q * Erdos142.r 4 N < N := by exact_mod_cast hprodR
  intro col
  exact hramsey N q hN1 hq_pos hprod col

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1_H1_R1_H2_R1
