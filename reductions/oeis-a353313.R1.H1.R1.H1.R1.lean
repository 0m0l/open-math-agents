import OMAReductions.R_oeis_a353313_R1_H1_R1
import Mathlib

/-
  Explicit cycle witnesses for n ≤ 550 with n ≡ 10 (mod 27) of H1 of oeis-a353313.R1.H1.R1.
  The leftover is the same statement for n > 550.
-/

namespace OMA.R_oeis_a353313_R1_H1_R1_H1_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_0 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 0 + 10) ∧ step^[p] (step^[t] (27 * 0 + 10)) = step^[t] (27 * 0 + 10) :=
  mk_cycle (by omega) (by decide) (by decide : step^[12] 10 = 6144) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_1 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 1 + 10) ∧ step^[p] (step^[t] (27 * 1 + 10)) = step^[t] (27 * 1 + 10) :=
  mk_cycle (by omega) (by decide) (by decide : step^[13] 37 = 60) (by decide : step^[3] 60 = 60)
private theorem exists_2 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 2 + 10) ∧ step^[p] (step^[t] (27 * 2 + 10)) = step^[t] (27 * 2 + 10) :=
  mk_cycle (by omega) (by decide) (by decide : step^[12] 64 = 60) (by decide : step^[3] 60 = 60)
private theorem exists_3 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 3 + 10) ∧ step^[p] (step^[t] (27 * 3 + 10)) = step^[t] (27 * 3 + 10) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 91 = 65) (by decide : step^[15] 65 = 59)) (by decide : step^[9] 59 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_4 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 4 + 10) ∧ step^[p] (step^[t] (27 * 4 + 10)) = step^[t] (27 * 4 + 10) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 118 = 2070) (by decide : step^[15] 2070 = 309)) (by decide : step^[9] 309 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_5 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 5 + 10) ∧ step^[p] (step^[t] (27 * 5 + 10)) = step^[t] (27 * 5 + 10) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 145 = 560) (by decide : step^[15] 560 = 48069)) (by decide : step^[15] 48069 = 32809)) (by decide : step^[15] 32809 = 180)) (by decide : step^[1] 180 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_6 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 6 + 10) ∧ step^[p] (step^[t] (27 * 6 + 10)) = step^[t] (27 * 6 + 10) :=
  mk_cycle (by omega) (by decide) (by decide : step^[9] 172 = 144) (by decide : step^[6] 144 = 144)
private theorem exists_7 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 7 + 10) ∧ step^[p] (step^[t] (27 * 7 + 10)) = step^[t] (27 * 7 + 10) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 199 = 690) (by decide : step^[15] 690 = 103)) (by decide : step^[8] 103 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_8 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 8 + 10) ∧ step^[p] (step^[t] (27 * 8 + 10)) = step^[t] (27 * 8 + 10) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 226 = 160) (by decide : step^[6] 160 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_9 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 9 + 10) ∧ step^[p] (step^[t] (27 * 9 + 10)) = step^[t] (27 * 9 + 10) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 253 = 894) (by decide : step^[15] 894 = 129)) (by decide : step^[15] 129 = 2419)) (by decide : step^[15] 2419 = 8250)) (by decide : step^[15] 8250 = 5628)) (by decide : step^[10] 5628 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_10 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 10 + 10) ∧ step^[p] (step^[t] (27 * 10 + 10)) = step^[t] (27 * 10 + 10) :=
  mk_cycle (by omega) (by decide) (by decide : step^[8] 280 = 135) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 135 = 3685) (by decide : step^[15] 3685 = 62975)) (by decide : step^[15] 62975 = 1071539)) (by decide : step^[15] 1071539 = 29225)) (by decide : step^[15] 29225 = 497325)) (by decide : step^[15] 497325 = 2710)) (by decide : step^[13] 2710 = 135))
private theorem exists_11 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 11 + 10) ∧ step^[p] (step^[t] (27 * 11 + 10)) = step^[t] (27 * 11 + 10) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 307 = 5305) (by decide : step^[15] 5305 = 18098)) (by decide : step^[15] 18098 = 12326)) (by decide : step^[15] 12326 = 209894)) (by decide : step^[15] 209894 = 714275)) (by decide : step^[15] 714275 = 3890)) (by decide : step^[15] 3890 = 66250)) (by decide : step^[15] 66250 = 28181810)) (by decide : step^[15] 28181810 = 95900409)) (by decide : step^[15] 95900409 = 2610735)) (by decide : step^[15] 2610735 = 71085)) (by decide : step^[15] 71085 = 388)) (by decide : step^[15] 388 = 290)) (by decide : step^[15] 290 = 1325)) (by decide : step^[3] 1325 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_12 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 12 + 10) ∧ step^[p] (step^[t] (27 * 12 + 10)) = step^[t] (27 * 12 + 10) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 334 = 230) (by decide : step^[15] 230 = 174)) (by decide : step^[7] 174 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_13 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 13 + 10) ∧ step^[p] (step^[t] (27 * 13 + 10)) = step^[t] (27 * 13 + 10) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 361 = 1244) (by decide : step^[15] 1244 = 860)) (by decide : step^[15] 860 = 598)) (by decide : step^[15] 598 = 20)) (by decide : step^[2] 20 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_14 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 14 + 10) ∧ step^[p] (step^[t] (27 * 14 + 10)) = step^[t] (27 * 14 + 10) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 388 = 290) (by decide : step^[15] 290 = 1325)) (by decide : step^[3] 1325 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_15 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 15 + 10) ∧ step^[p] (step^[t] (27 * 15 + 10)) = step^[t] (27 * 15 + 10) :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 415 = 309) (by decide : step^[9] 309 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_16 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 16 + 10) ∧ step^[p] (step^[t] (27 * 16 + 10)) = step^[t] (27 * 16 + 10) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 442 = 37909) (by decide : step^[15] 37909 = 129060)) (by decide : step^[15] 129060 = 715)) (by decide : step^[15] 715 = 499)) (by decide : step^[15] 499 = 74)) (by decide : step^[15] 74 = 6725)) (by decide : step^[15] 6725 = 4585)) (by decide : step^[15] 4585 = 3129)) (by decide : step^[8] 3129 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_17 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 17 + 10) ∧ step^[p] (step^[t] (27 * 17 + 10)) = step^[t] (27 * 17 + 10) :=
  mk_cycle (by omega) (by decide) (by decide : step^[7] 469 = 135) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 135 = 3685) (by decide : step^[15] 3685 = 62975)) (by decide : step^[15] 62975 = 1071539)) (by decide : step^[15] 1071539 = 29225)) (by decide : step^[15] 29225 = 497325)) (by decide : step^[15] 497325 = 2710)) (by decide : step^[13] 2710 = 135))
private theorem exists_18 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 18 + 10) ∧ step^[p] (step^[t] (27 * 18 + 10)) = step^[t] (27 * 18 + 10) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 496 = 8500) (by decide : step^[15] 8500 = 5810)) (by decide : step^[15] 5810 = 3958)) (by decide : step^[15] 3958 = 67400)) (by decide : step^[15] 67400 = 229391)) (by decide : step^[15] 229391 = 2)) (by decide : step^[14] 2 = 6144)) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (by decide : step^[15] 1785900 = 48710)) (by decide : step^[15] 48710 = 165775)) (by decide : step^[15] 165775 = 4519)) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144))
private theorem exists_19 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 19 + 10) ∧ step^[p] (step^[t] (27 * 19 + 10)) = step^[t] (27 * 19 + 10) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 523 = 1810) (by decide : step^[15] 1810 = 31144)) (by decide : step^[15] 31144 = 4249)) (by decide : step^[15] 4249 = 580)) (by decide : step^[5] 580 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_20 : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * 20 + 10) ∧ step^[p] (step^[t] (27 * 20 + 10)) = step^[t] (27 * 20 + 10) :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 550 = 1909) (by decide : step^[15] 1909 = 162810)) (by decide : step^[15] 162810 = 909)) (by decide : step^[12] 909 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_block_0_19 (q : ℕ) (hlo : 0 ≤ q) (hhi : q ≤ 19) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * q + 10) ∧ step^[p] (step^[t] (27 * q + 10)) = step^[t] (27 * q + 10) := by
  interval_cases q
  · exact exists_0
  · exact exists_1
  · exact exists_2
  · exact exists_3
  · exact exists_4
  · exact exists_5
  · exact exists_6
  · exact exists_7
  · exact exists_8
  · exact exists_9
  · exact exists_10
  · exact exists_11
  · exact exists_12
  · exact exists_13
  · exact exists_14
  · exact exists_15
  · exact exists_16
  · exact exists_17
  · exact exists_18
  · exact exists_19
private theorem exists_block_20_20 (q : ℕ) (hlo : 20 ≤ q) (hhi : q ≤ 20) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * q + 10) ∧ step^[p] (step^[t] (27 * q + 10)) = step^[t] (27 * q + 10) := by
  interval_cases q
  · exact exists_20

private theorem exists_of_range (q : ℕ) (hlo : 0 ≤ q) (hN : q ≤ 20) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] (27 * q + 10) ∧ step^[p] (step^[t] (27 * q + 10)) = step^[t] (27 * q + 10) := by
  rcases Nat.lt_or_ge q 20 with h20 | h20
  · exact exists_block_0_19 q hlo (Nat.lt_succ_iff.mp h20)
  exact exists_block_20_20 q h20 hN

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 550 → n % 27 = 10 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop :=
  ∀ n : ℕ, 550 < n → n % 27 = 10 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hhi hr
  have hq : n = 27 * (n / 27) + 10 := by omega
  have hqle : n / 27 ≤ 20 := by omega
  rw [hq]
  exact exists_of_range (n / 27) (Nat.zero_le _) hqle

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H1_R1.H1 := by
  intro h1 h2 n hr
  rcases Nat.lt_or_ge 550 n with h | h
  · exact h2 n h hr
  · exact h1 n h hr

end OMA.R_oeis_a353313_R1_H1_R1_H1_R1
