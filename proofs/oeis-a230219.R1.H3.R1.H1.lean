import OMAReductions.R_oeis_a230219_R1_H3_R1
import Mathlib

open Finset OMA.S_oeis_a230219
open scoped Classical

/-!
For `n = 2^20` the bound is `sqrt(2^21 + 1) / 8 = 1448 / 8 = 181`. The list `U` gives 182 distinct
`u ≤ n / 2` with `2u+1`, `2u+7`, `6u+11` and `2(n-u)+9` prime (that is, `InA230217 (2u+1)` and
`2(n-u)+9` prime). Primality is checked in the kernel by trial division (`isPr_sound`).
-/

namespace OMA.P_a230219_R1_H3_R1_H1

/-- Trial division by every `q` with `2 ≤ q ≤ B + 1`. -/
def trialAll (N : ℕ) (B : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun t ih => ih && !(Nat.beq (N % (t + 2)) 0)) B

theorem trialAll_sound (N : ℕ) : ∀ B, trialAll N B = true → ∀ q, 2 ≤ q → q ≤ B + 1 → ¬ q ∣ N := by
  intro B
  induction B with
  | zero => intro _ q h1 h2; omega
  | succ B ih =>
    intro h q h1 h2 hdv
    have h' : (trialAll N B && !(Nat.beq (N % (B + 2)) 0)) = true := h
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h'
    rcases Nat.lt_or_ge q (B + 2) with hlt | hge
    · exact ih h'.1 q h1 (by omega) hdv
    · have : q = B + 2 := by omega
      subst this
      exact Nat.ne_of_beq_eq_false h'.2 (Nat.mod_eq_zero_of_dvd hdv)

theorem prime_of_trialAll (N B : ℕ) (hN : 2 ≤ N) (hB : N < (B + 2) ^ 2)
    (h : trialAll N B = true) : N.Prime := by
  by_contra hnon
  have hq : N.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : N.minFac ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnon
  have hlt : N.minFac < B + 2 := by
    by_contra hc
    push Not at hc
    have : (B + 2) ^ 2 ≤ N.minFac ^ 2 := Nat.pow_le_pow_left hc 2
    omega
  exact trialAll_sound N B h N.minFac hq.two_le (by omega) (Nat.minFac_dvd N)

/-- Primality test for `N < 1450^2`: trial division up to `min (N - 1) 1449`. -/
def isPr (N : ℕ) : Bool :=
  Nat.ble 2 N && Nat.blt N 2102500 && trialAll N (min (N - 2) 1448)

theorem isPr_sound (N : ℕ) (h : isPr N = true) : N.Prime := by
  simp only [isPr, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h1' := Nat.le_of_ble_eq_true h1
  have h2' : N < 2102500 := Nat.blt_eq.mp h2
  refine prime_of_trialAll N _ h1' ?_ h3
  rcases le_total (N - 2) 1448 with hc | hc
  · rw [min_eq_left hc, Nat.sub_add_cancel h1', pow_two]
    have := Nat.mul_le_mul_left N h1'
    omega
  · rw [min_eq_right hc]
    norm_num
    omega

def U : List ℕ := [15,65,125,155,281,296,366,615,741,771,986,1031,1220,1590,1730,2010,2220,2361,2396,2435,2696,2820,3485,4430,6476,6560,7071,7076,7596,7800,8031,8520,8961,9060,9071,9540,9690,9956,10011,10271,10436,11955,12186,12335,12420,12791,13355,15045,15506,15660,16416,16466,16806,16820,17016,17576,17835,18720,19361,20411,22745,23855,25061,25796,25985,26441,26795,26811,27525,27551,27600,29021,30165,30815,31005,32460,32706,32775,34070,34530,35030,36450,36651,36791,37071,37206,37661,39255,39845,39846,40776,41091,41306,41610,42356,42785,42951,43625,43646,46446,46566,46661,46740,47270,49020,49310,49365,49496,49911,50021,50051,50091,50205,50870,51521,51585,51725,53145,54315,54431,56541,57990,58395,59375,62960,63240,63366,63471,64415,64611,64745,65130,65325,65850,65885,66375,68196,69035,69285,69645,70085,70275,71105,71751,72080,72606,72641,73670,73695,73851,73926,74180,75711,76866,77030,79886,81990,84356,84531,85826,85931,86435,86645,90140,90855,91296,91650,92975,93585,93680,94625,94761,94845,96315,96566,100451,101985,103230,103536,103560,105015,105230]

def ok (u : ℕ) : Bool :=
  Nat.ble u 524288 && isPr (2 * u + 1) && isPr (2 * u + 7) && isPr (6 * u + 11) &&
    isPr (2 * (1048576 - u) + 9)

set_option maxRecDepth 100000 in
theorem allok : U.all ok = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nodup : U.Nodup := by decide +kernel

theorem len : U.length = 182 := by decide +kernel

end OMA.P_a230219_R1_H3_R1_H1

open OMA.P_a230219_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a230219_R1_H3_R1.H1 := by
  intro n _ hn
  subst hn
  have hs : Nat.sqrt (2 * 1048576 + 1) = 1448 := (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm
  rw [hs]
  have hsub : U.toFinset ⊆ (range (1048576 / 2 + 1)).filter
      (fun u => InA230217 (2 * u + 1) ∧ (2 * (1048576 - u) + 9).Prime) := by
    intro u hu
    rw [List.mem_toFinset] at hu
    have h := List.all_eq_true.1 allok u hu
    simp only [ok, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
    have h0' := Nat.le_of_ble_eq_true h0
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ⟨isPr_sound _ h1, ?_, ?_⟩, isPr_sound _ h4⟩
    · rw [show 2 * u + 1 + 6 = 2 * u + 7 by ring]; exact isPr_sound _ h2
    · rw [show 3 * (2 * u + 1) + 8 = 6 * u + 11 by ring]; exact isPr_sound _ h3
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup nodup, len] at hc
  omega
