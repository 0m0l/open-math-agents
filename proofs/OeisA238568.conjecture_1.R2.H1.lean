import OMAReductions.R_OeisA238568_conjecture_1_R2
import Mathlib

/-!
Step H1 of reduction OeisA238568.conjecture_1.R2: for each n from 2 to 60 an explicit k < n with
n^2 - pi(k n) prime. The prime counts are evaluated in the kernel through a trial-division
predicate that agrees with primality below 2601.
-/

namespace OMA.A238568H1

def myP (n : ℕ) : Prop := 2 ≤ n ∧ ∀ m ∈ List.range' 2 49, m * m ≤ n → ¬ m ∣ n

instance : DecidablePred myP := fun n => by unfold myP; infer_instance

lemma myP_iff {n : ℕ} (hn : n < 2601) : myP n ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  unfold myP
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hle => h m ?_ (Nat.le_sqrt.mp hle)⟩
    have hmm := Nat.le_sqrt.mp hle
    rw [List.mem_range'_1]
    constructor
    · exact hm
    · by_contra hc
      push_neg at hc
      have : 51 * 51 ≤ m * m := Nat.mul_le_mul hc hc
      omega
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hmm => h m ?_ (Nat.le_sqrt.mpr hmm)⟩
    rw [List.mem_range'_1] at hm
    omega

lemma pc_val (m c : ℕ) (hm : m < 2600)
    (h : ((Finset.range (m + 1)).filter myP).card = c) : Nat.primeCounting m = c := by
  rw [← h, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro x hx
  rw [Finset.mem_range] at hx
  exact (myP_iff (by omega)).symm

end OMA.A238568H1

theorem OMA.solution : OMA.R_OeisA238568_conjecture_1_R2.H1 := by
  intro n h1 h2
  unfold OeisA238568.a
  apply Finset.card_pos.mpr
  interval_cases n
  · refine ⟨1, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (1 * 2) 1 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨1, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (1 * 3) 2 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨3, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (3 * 4) 5 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨3, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (3 * 5) 6 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨2, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (2 * 6) 5 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨2, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (2 * 7) 6 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨4, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (4 * 8) 11 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨5, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (5 * 9) 14 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨6, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (6 * 10) 17 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨2, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (2 * 11) 8 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨1, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (1 * 12) 5 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨1, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (1 * 13) 6 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨6, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (6 * 14) 23 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨3, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (3 * 15) 14 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨3, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (3 * 16) 15 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨6, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (6 * 17) 26 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨1, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (1 * 18) 7 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨1, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (1 * 19) 8 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨3, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (3 * 20) 17 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨1, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (1 * 21) 8 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨4, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (4 * 22) 23 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨5, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (5 * 23) 30 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨14, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (14 * 24) 67 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨9, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (9 * 25) 48 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨2, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (2 * 26) 15 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨4, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (4 * 27) 28 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨3, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (3 * 28) 23 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨4, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (4 * 29) 30 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨2, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (2 * 30) 17 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨3, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (3 * 31) 24 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨1, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (1 * 32) 11 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨5, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (5 * 33) 38 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨5, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (5 * 34) 39 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨16, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (16 * 35) 102 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨6, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (6 * 36) 47 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨5, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (5 * 37) 42 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨2, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (2 * 38) 21 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨9, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (9 * 39) 70 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨29, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (29 * 40) 191 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨10, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (10 * 41) 80 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨2, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (2 * 42) 23 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨7, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (7 * 43) 62 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨2, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (2 * 44) 23 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨1, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (1 * 45) 14 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨3, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (3 * 46) 33 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨7, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (7 * 47) 66 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨6, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (6 * 48) 61 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨4, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (4 * 49) 44 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨5, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (5 * 50) 53 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨6, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (6 * 51) 62 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨1, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (1 * 52) 15 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨5, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (5 * 53) 56 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨3, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (3 * 54) 37 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨45, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (45 * 55) 366 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨14, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (14 * 56) 137 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨6, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (6 * 57) 68 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨34, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (34 * 58) 297 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨17, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (17 * 59) 168 (by norm_num) (by decide +kernel)]
    norm_num
  · refine ⟨1, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    rw [OMA.A238568H1.pc_val (1 * 60) 17 (by norm_num) (by decide +kernel)]
    norm_num
