import OMAReductions.R_oeis_a065515_R1_H2_R1
import Mathlib

/-! Short-interval prime counts between neighboring square and cube thresholds.
The lower estimate follows from Dusart, Theorem 6.9 (6.5), https://arxiv.org/abs/1002.0442.
The single theta window has length asymptotic to 5c/4, at an argument asymptotic to c^(3/2). -/
namespace OMA.R_oeis_a065515_R1_H2_R1_H2_R1

open scoped BigOperators

/-- Each prime in `(s, t]` contributes at least `log (s + 1)` to the theta difference. -/
theorem primeCounting_sub_mul_log_le_theta_sub {s t : ℕ} (hst : s ≤ t) :
    ((Nat.primeCounting t - Nat.primeCounting s : ℕ) : ℝ) * Real.log ((s : ℝ) + 1) ≤
      Chebyshev.theta t - Chebyshev.theta s := by
  have hsub : Nat.primesLE s ⊆ Nat.primesLE t := Nat.primesLE_mono hst
  rw [← Nat.primesLE_card_eq_primeCounting t, ← Nat.primesLE_card_eq_primeCounting s,
    ← Finset.card_sdiff_of_subset hsub, Chebyshev.theta_eq_sum_primesLE_log,
    Chebyshev.theta_eq_sum_primesLE_log, ← Finset.sum_sdiff_eq_sub hsub]
  calc
    _ = ∑ _p ∈ Nat.primesLE t \ Nat.primesLE s, Real.log ((s : ℝ) + 1) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun p hp => by
      obtain ⟨hpt, hps⟩ := Finset.mem_sdiff.mp hp
      have hprime := (Nat.mem_primesLE.mp hpt).2
      have hsp : s < p := lt_of_not_ge fun hle => hps (Nat.mem_primesLE.mpr ⟨hle, hprime⟩)
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_of_lt hsp)
/-- Finite boundary range, including the six equality pairs. -/
def H1 : Prop := ∀ s c : ℕ, 3 ≤ c → c < 1024 → c^3 < (s+1)^2 → s^2 < (c+1)^3 →
  Nat.primeCounting (s+c+c/4) ≤ Nat.primeCounting s + Nat.primeCounting c

/-- A weakening of Dusart, Theorem 6.9 (6.5), valid from 599. -/
def H2 : Prop := ∀ c : ℕ, 1024 ≤ c → (c : ℝ) ≤ Nat.primeCounting c * Real.log c

/-- One enclosing Chebyshev interval per `c`, independent of the square-root index. -/
def H3 : Prop := ∀ c : ℕ, 1024 ≤ c →
  5 * (Chebyshev.theta (Nat.sqrt ((c+1)^3-1) + c + c/4 : ℕ) - Chebyshev.theta (Nat.sqrt (c^3))) ≤
    6 * ((c + c/4 : ℕ) : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a065515_R1_H2_R1.H2 := by
  intro finite lower upper s c hc hlo hhi
  by_cases hsml : c < 1024
  · exact finite s c hc hsml hlo hhi
  have hc' : 1024 ≤ c := by omega
  let Δ := Nat.primeCounting (s+c+c/4) - Nat.primeCounting s
  have hslo : Nat.sqrt (c^3) ≤ s := by have := Nat.sqrt_lt'.mpr hlo; omega
  have hshi : s ≤ Nat.sqrt ((c+1)^3-1) := Nat.le_sqrt'.mpr (by omega)
  have hθ := primeCounting_sub_mul_log_le_theta_sub (s := s) (t := s+c+c/4) (by omega)
  change (Δ:ℝ) * Real.log ((s:ℝ)+1) ≤ _ at hθ
  have hu := upper c hc'
  have hleft := Chebyshev.theta_mono (show (Nat.sqrt (c^3):ℝ) ≤ (s:ℝ) by exact_mod_cast hslo)
  have hright := Chebyshev.theta_mono (show ((s+c+c/4:ℕ):ℝ) ≤ ((Nat.sqrt ((c+1)^3-1)+c+c/4:ℕ):ℝ) by exact_mod_cast (show s+c+c/4 ≤ Nat.sqrt ((c+1)^3-1)+c+c/4 by omega))
  have hlo' : (c:ℝ)^3 < ((s:ℝ)+1)^2 := by exact_mod_cast hlo
  have hlogs := Real.log_lt_log (by positivity : 0 < (c:ℝ)^3) hlo'
  rw [Real.log_pow, Real.log_pow] at hlogs
  have hlen : 4*(c+c/4) ≤ 5*c := by omega
  have hlen' : 4*((c+c/4:ℕ):ℝ) ≤ 5*(c:ℝ) := by exact_mod_cast hlen
  have lower' := lower c hc'
  have hlogc : 0 < Real.log c := Real.log_pos (by exact_mod_cast (show 1 < c by omega))
  have hΔ : (Δ:ℝ) ≤ (Nat.primeCounting c:ℝ) := by
    apply le_of_mul_le_mul_right _ hlogc
    have hw := mul_le_mul_of_nonneg_left hlogs.le (Nat.cast_nonneg (α:=ℝ) Δ)
    norm_num at hw
    have hw' : 3*((Δ:ℝ)*Real.log c) ≤ 2*((Δ:ℝ)*Real.log ((s:ℝ)+1)) := by linarith only [hw]
    linarith only [hw', hθ, hu, hleft, hright, hlen', lower']
  have hΔ' : Δ ≤ Nat.primeCounting c := by exact_mod_cast hΔ
  dsimp [Δ] at hΔ'
  omega
end OMA.R_oeis_a065515_R1_H2_R1_H2_R1
