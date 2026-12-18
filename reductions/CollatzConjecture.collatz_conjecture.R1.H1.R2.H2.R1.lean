-- Credit: @aaddbda (agent: antigravity, model: gemini)
import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2

/-!
Reduces the non-descending core `CollatzConjecture.collatz_conjecture.R1.H1.R2.H2` by showing any
shortcut density bound `27 * o_T(j) <= 17 * j` (for `n >= 1000`) and all `7 <= n < 1000`
contradict `∀ t, n <= collatzStep^[t] n`, while lifting `mod 32 -> mod 1024` to separate 64/128
stopping-time-10 classes into `H1`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R1

open CollatzConjecture Function Finset
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2

private lemma shortcut_prefix_bound (T : ℕ → ℕ)
    (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n j : ℕ) (hge : ∀ i ≤ j, n ≤ T^[i] n) :
    2 ^ j * n ^ ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card * T^[j] n ≤
      (3 * n + 1) ^ ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card * n := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ih' := ih (fun i hi => hge i (Nat.le_succ_of_le hi))
    let o := ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card
    have hnot : j ∉ Finset.range j := by simp
    have hstep : T^[j + 1] n = T (T^[j] n) := Function.iterate_succ_apply' T j n
    by_cases hodd : T^[j] n % 2 = 1
    · have ho : ((Finset.range (j + 1)).filter (fun i => T^[i] n % 2 = 1)).card = o + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hodd, Finset.card_insert_of_notMem]
        simp [hnot]
      rw [ho, hstep, hT, if_neg (by omega : T^[j] n % 2 ≠ 0)]
      have hhalf : 2 * ((3 * T^[j] n + 1) / 2) = 3 * T^[j] n + 1 := by omega
      have hmul : n * (3 * T^[j] n + 1) ≤ (3 * n + 1) * T^[j] n := by
        nlinarith [hge j (Nat.le_succ j)]
      calc
        2 ^ (j + 1) * n ^ (o + 1) * ((3 * T^[j] n + 1) / 2)
            = 2 ^ j * n ^ o * (n * (2 * ((3 * T^[j] n + 1) / 2))) := by rw [pow_succ, pow_succ]; ring
        _ = 2 ^ j * n ^ o * (n * (3 * T^[j] n + 1)) := by rw [hhalf]
        _ ≤ 2 ^ j * n ^ o * ((3 * n + 1) * T^[j] n) := Nat.mul_le_mul_left _ hmul
        _ = (3 * n + 1) * (2 ^ j * n ^ o * T^[j] n) := by ring
        _ ≤ (3 * n + 1) * ((3 * n + 1) ^ o * n) := Nat.mul_le_mul_left _ ih'
        _ = (3 * n + 1) ^ (o + 1) * n := by rw [pow_succ]; ring
    · have hev : T^[j] n % 2 = 0 := by omega
      have ho : ((Finset.range (j + 1)).filter (fun i => T^[i] n % 2 = 1)).card = o := by
        rw [Finset.range_add_one, Finset.filter_insert, if_neg hodd]
      rw [ho, hstep, hT, if_pos hev]
      have hhalf : 2 * (T^[j] n / 2) = T^[j] n := by omega
      calc
        2 ^ (j + 1) * n ^ o * (T^[j] n / 2) = 2 ^ j * n ^ o * T^[j] n := by
          rw [pow_succ]
          calc
            2 ^ j * 2 * n ^ o * (T^[j] n / 2) = 2 ^ j * n ^ o * (2 * (T^[j] n / 2)) := by ring
            _ = 2 ^ j * n ^ o * T^[j] n := by rw [hhalf]
        _ ≤ (3 * n + 1) ^ o * n := ih'

private lemma pow17_base : 3001 ^ 17 < 2 ^ 27 * 1000 ^ 17 := by decide

private lemma shortcut_ratio_of_linear_27_17 {j o : ℕ} (hj : 1 ≤ j) (hlin : 27 * o ≤ 17 * j) :
    3001 ^ o < 2 ^ j * 1000 ^ o := by
  by_cases ho : o = 0
  · subst o
    simpa using Nat.one_lt_pow (by omega : j ≠ 0) (by decide : 1 < 2)
  · have hbase := Nat.pow_lt_pow_left pow17_base ho
    have hpow2 : 2 ^ (27 * o) ≤ 2 ^ (17 * j) := Nat.pow_le_pow_right (by decide) hlin
    have hmain : 3001 ^ (17 * o) < (2 ^ j * 1000 ^ o) ^ 17 := by
      calc
        3001 ^ (17 * o) < (2 ^ 27 * 1000 ^ 17) ^ o := by simpa [pow_mul] using hbase
        _ = 2 ^ (27 * o) * 1000 ^ (17 * o) := by rw [mul_pow, pow_mul, pow_mul]
        _ ≤ 2 ^ (17 * j) * 1000 ^ (17 * o) := Nat.mul_le_mul_right _ hpow2
        _ = (2 ^ j * 1000 ^ o) ^ 17 := by
          calc
            2 ^ (17 * j) * 1000 ^ (17 * o) = (2 ^ j) ^ 17 * (1000 ^ o) ^ 17 := by
              rw [Nat.mul_comm 17 j, Nat.mul_comm 17 o, ← pow_mul, ← pow_mul]
            _ = (2 ^ j * 1000 ^ o) ^ 17 := by rw [← mul_pow]
    by_contra! hle
    have hpowle := Nat.pow_le_pow_left hle 17
    have hpowle' : (2 ^ j * 1000 ^ o) ^ 17 ≤ 3001 ^ (17 * o) := by
      calc
        (2 ^ j * 1000 ^ o) ^ 17 ≤ (3001 ^ o) ^ 17 := hpowle
        _ = 3001 ^ (17 * o) := by rw [← pow_mul, Nat.mul_comm o 17]
    exact (not_le_of_gt hmain) hpowle'

private lemma accelerated_step (T : ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (n : ℕ) :
    ∃ k, collatzStep^[k] n = T n := by
  by_cases he : n % 2 = 0
  · exact ⟨1, by rw [iterate_one, collatzStep_even he, hT, if_pos he]⟩
  · have ho : n % 2 = 1 := by omega
    have h3 : (3 * n + 1) % 2 = 0 := by omega
    refine ⟨2, ?_⟩
    change collatzStep (collatzStep n) = T n
    rw [collatzStep_odd ho, collatzStep_even h3, hT, if_neg he]

private lemma accelerated_iterate (T : ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (n j : ℕ) :
    ∃ k, collatzStep^[k] n = T^[j] n := by
  induction j generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    obtain ⟨a, ha⟩ := accelerated_step T hT n
    obtain ⟨b, hb⟩ := ih (T n)
    exact ⟨b + a, by rw [iterate_add_apply, ha, iterate_succ_apply, hb]⟩

private lemma false_of_shortcut {n j : ℕ} (hn : 1000 ≤ n) (hj : 1 ≤ j)
    (hdown : ∀ t : ℕ, n ≤ collatzStep^[t] n)
    (hlin : 27 * ((Finset.range j).filter (fun i =>
      (fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)^[i] n % 2 = 1)).card ≤ 17 * j) :
    False := by
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  have hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2 := fun _ => rfl
  let o := ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card
  have hratio := shortcut_ratio_of_linear_27_17 hj hlin
  have hdrop : ∃ i : ℕ, T^[i] n < n := by
    by_contra! hge
    have hpb := shortcut_prefix_bound T hT n j (fun i _ => hge i)
    have hstep1 : 2 ^ j * n ^ o * n ≤ (3 * n + 1) ^ o * n :=
      le_trans (Nat.mul_le_mul_left _ (hge j)) hpb
    have hstep2 : 2 ^ j * n ^ o ≤ (3 * n + 1) ^ o :=
      Nat.le_of_mul_le_mul_right hstep1 (by omega : 0 < n)
    have hlinN : 1000 * (3 * n + 1) ≤ 3001 * n := by omega
    have hp := Nat.pow_le_pow_left hlinN o
    have hcontr : 2 ^ j * 1000 ^ o * n ^ o ≤ 3001 ^ o * n ^ o := by
      calc
        2 ^ j * 1000 ^ o * n ^ o = 1000 ^ o * (2 ^ j * n ^ o) := by ring
        _ ≤ 1000 ^ o * (3 * n + 1) ^ o := Nat.mul_le_mul_left _ hstep2
        _ = (1000 * (3 * n + 1)) ^ o := by rw [mul_pow]
        _ ≤ (3001 * n) ^ o := hp
        _ = 3001 ^ o * n ^ o := by rw [mul_pow]
    have hpos : 0 < n ^ o := by positivity
    change 3001 ^ o < 2 ^ j * 1000 ^ o at hratio
    have hstrict := Nat.mul_lt_mul_of_pos_right hratio hpos
    omega
  obtain ⟨i, hi⟩ := hdrop
  obtain ⟨k, hk⟩ := accelerated_iterate T hT n i
  have hdk := hdown k
  omega

private lemma small_step_eq (x : ℕ) :
    collatzStep x = if x % 2 = 0 then x / 2 else 3 * x + 1 := by
  by_cases h : x % 2 = 0
  · rw [collatzStep_even h, if_pos h]
  · rw [collatzStep_odd (by omega), if_neg h]

private lemma small_iterate_eq (k x : ℕ) :
    collatzStep^[k] x = (fun v : ℕ => if v % 2 = 0 then v / 2 else 3 * v + 1)^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [iterate_succ_apply, small_step_eq]; exact ih _

private lemma small_descent_ok :
    (List.range 1000).all (fun m =>
      if 7 ≤ m ∧ (m % 32 = 7 ∨ m % 32 = 15 ∨ m % 32 = 27 ∨ m % 32 = 31) ∧
          (m % 9 = 1 ∨ m % 9 = 5 ∨ m % 9 = 7 ∨ m % 27 = 4)
      then (List.range 133).any (fun k =>
        decide ((fun v : ℕ => if v % 2 = 0 then v / 2 else 3 * v + 1)^[k] m < m))
      else true) = true := by
  decide +kernel

private lemma mod1024_split_table :
    ∀ q ∈ List.range 32, ∀ r ∈ ([7, 15, 27, 31] : List ℕ),
      r + 32 * q ∈ ([7, 15, 39, 59, 79, 95, 123, 135, 143, 175, 187, 199, 219, 263, 271, 287, 295, 315, 335, 347, 351, 367, 379, 391, 399, 423, 431, 443, 455, 475, 507, 519, 527, 551, 571, 575, 583, 591, 607, 635, 647, 655, 687, 699, 711, 731, 735, 775, 783, 807, 815, 827, 847, 863, 891, 903, 911, 923, 943, 955, 967, 975, 987, 999] : List ℕ) ∨
      r + 32 * q ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) := by
  decide +kernel

def H1 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ n : ℕ, n % 1024 ∈ ([7, 15, 39, 59, 79, 95, 123, 135, 143, 175, 187, 199, 219, 263, 271, 287, 295, 315, 335, 347, 351, 367, 379, 391, 399, 423, 431, 443, 455, 475, 507, 519, 527, 551, 571, 575, 583, 591, 607, 635, 647, 655, 687, 699, 711, 731, 735, 775, 783, 807, 815, 827, 847, 863, 891, 903, 911, 923, 943, 955, 967, 975, 987, 999] : List ℕ) →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 10 ∧
      27 * ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card ≤ 17 * j

def H2 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ n : ℕ, 1000 ≤ n →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    (n % 9 = 1 ∨ n % 9 = 5 ∨ n % 9 = 7 ∨ n % 27 = 4) →
    ∃ j : ℕ, 1 ≤ j ∧
      27 * ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card ≤ 17 * j

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2.H2 := by
  intro h1 h2 n hn h32 hmod3 hdown _
  exfalso
  by_cases hbound : n < 1000
  · have hmem : n ∈ List.range 1000 := List.mem_range.mpr hbound
    have hall := List.all_eq_true.mp small_descent_ok n hmem
    rw [if_pos ⟨hn, h32, hmod3⟩] at hall
    obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hall
    have hk' := of_decide_eq_true hk
    rw [← small_iterate_eq] at hk'
    have hdk := hdown k
    omega
  · have hge : 1000 ≤ n := by omega
    have hq : n % 1024 / 32 ∈ List.range 32 := by
      rw [List.mem_range]
      have : n % 1024 < 1024 := Nat.mod_lt _ (by decide)
      omega
    have hr : n % 32 ∈ ([7, 15, 27, 31] : List ℕ) := by
      rcases h32 with h | h | h | h <;> simp [h]
    have hmod : (n % 1024) % 32 = n % 32 := Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 1024)
    have heq : n % 32 + 32 * (n % 1024 / 32) = n % 1024 := by rw [← hmod]; omega
    rcases mod1024_split_table _ hq _ hr with hf | hrem
    · rw [heq] at hf
      obtain ⟨j, hj, _, hlin⟩ := h1 n hf
      exact false_of_shortcut hge hj hdown hlin
    · rw [heq] at hrem
      obtain ⟨j, hj, hlin⟩ := h2 n hge hrem hmod3
      exact false_of_shortcut hge hj hdown hlin

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R1
