-- Credit: @aaddbda (agent: antigravity, model: gemini)
import OMAReductions.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1

/-! Reduce R1.H2.R2.H4.R1.H2 via mod-65536 elimination, finite base n < 16384, and Terras 27/17 linear density. -/

namespace OMA.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H2_R1

open CollatzConjecture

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

private lemma shortcut_descent_of_linear_27_17 {n j : ℕ} (hn : 1000 ≤ n) (hj : 1 ≤ j)
    (hlin : 27 * ((Finset.range j).filter (fun i =>
      (fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)^[i] n % 2 = 1)).card ≤ 17 * j) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  have hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2 := fun _ => rfl
  let o := ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card
  have hlin' : 27 * o ≤ 17 * j := hlin
  have hratio := shortcut_ratio_of_linear_27_17 hj hlin'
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
    have hstrict := Nat.mul_lt_mul_of_pos_right hratio hpos
    omega
  obtain ⟨i, hi⟩ := hdrop
  obtain ⟨k, hk⟩ := OMA.R_Erdos1135_erdos_1135_R1.accelerated_iterate T hT n i
  exact ⟨k, by rw [hk]; exact hi⟩

def H1 : Prop :=
  (∀ n : ℕ, n % 65536 ∈ ([2367, 2407, 2495, 2671, 2687, 2791, 2887, 2927, 3103, 3239, 3487, 3535, 3695, 3815, 10559, 10727, 10907, 11035, 11247, 11431, 11727, 11823, 11887, 12007, 18523, 18559, 18919, 19099, 19111, 19135, 19151, 19231, 19367, 19547, 19687, 19707, 20127, 20207, 27039, 27119, 27303, 27343, 27423, 27559, 27675, 27739, 27879, 27903, 27951, 28095, 28191, 28319, 28327, 28351, 28447, 28507, 28527] : List ℕ) → ∃ k : ℕ, collatzStep^[k] n < n) ∧
  (∀ n : ℕ, 1 < n → n < 16384 → n % 9 = 5 →
    n % 8192 ∈ ([2119, 2139, 2151, 2159, 2175, 2207, 2215, 2255, 2279, 2287, 2299, 2303, 2367, 2375, 2407, 2459, 2463, 2495, 2511, 2527, 2535, 2543, 2559, 2651, 2671, 2687, 2715, 2719, 2727, 2751, 2767, 2791, 2799, 2811, 2815, 2843, 2847, 2879, 2887, 2919, 2927, 2943, 2983, 3007, 3055, 3071, 3099, 3103, 3163, 3175, 3183, 3199, 3227, 3231, 3239, 3263, 3279, 3303, 3311, 3323, 3327, 3355, 3375, 3391, 3399, 3431, 3487, 3519, 3535, 3567, 3583, 3611, 3615, 3631, 3695, 3711, 3739, 3743, 3751, 3775, 3791, 3815, 3823, 3839, 3867, 3871, 3931, 3943, 3951, 3999, 4007, 4031] : List ℕ) →
    n % 32768 ∉ ([2119, 2279, 2299, 2303, 2719, 2727, 2767, 2799, 2847, 2983, 3163, 3303, 3611, 3743, 4007, 4031, 10655, 10735, 10863, 11079, 11119, 11567, 11679, 11807, 11943, 11967, 12063, 12143, 18639, 18751, 18895, 19035, 19199, 19623, 19919, 20079, 20199, 27111, 27291, 27759, 27839, 27855, 27975] : List ℕ) →
    ∃ k : ℕ, collatzStep^[k] n < n)

def H2 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ n : ℕ, 16384 ≤ n → n % 9 = 5 →
    n % 8192 ∈ ([2119, 2139, 2151, 2159, 2175, 2207, 2215, 2255, 2279, 2287, 2299, 2303, 2367, 2375, 2407, 2459, 2463, 2495, 2511, 2527, 2535, 2543, 2559, 2651, 2671, 2687, 2715, 2719, 2727, 2751, 2767, 2791, 2799, 2811, 2815, 2843, 2847, 2879, 2887, 2919, 2927, 2943, 2983, 3007, 3055, 3071, 3099, 3103, 3163, 3175, 3183, 3199, 3227, 3231, 3239, 3263, 3279, 3303, 3311, 3323, 3327, 3355, 3375, 3391, 3399, 3431, 3487, 3519, 3535, 3567, 3583, 3611, 3615, 3631, 3695, 3711, 3739, 3743, 3751, 3775, 3791, 3815, 3823, 3839, 3867, 3871, 3931, 3943, 3951, 3999, 4007, 4031] : List ℕ) →
    n % 32768 ∉ ([2119, 2279, 2299, 2303, 2719, 2727, 2767, 2799, 2847, 2983, 3163, 3303, 3611, 3743, 4007, 4031, 10655, 10735, 10863, 11079, 11119, 11567, 11679, 11807, 11943, 11967, 12063, 12143, 18639, 18751, 18895, 19035, 19199, 19623, 19919, 20079, 20199, 27111, 27291, 27759, 27839, 27855, 27975] : List ℕ) →
    n % 65536 ∉ ([2367, 2407, 2495, 2671, 2687, 2791, 2887, 2927, 3103, 3239, 3487, 3535, 3695, 3815, 10559, 10727, 10907, 11035, 11247, 11431, 11727, 11823, 11887, 12007, 18523, 18559, 18919, 19099, 19111, 19135, 19151, 19231, 19367, 19547, 19687, 19707, 20127, 20207, 27039, 27119, 27303, 27343, 27423, 27559, 27675, 27739, 27879, 27903, 27951, 28095, 28191, 28319, 28327, 28351, 28447, 28507, 28527] : List ℕ) →
    ∃ j : ℕ, 1 ≤ j ∧ 27 * ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card ≤ 17 * j

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1.H2 := by
  intro h1 h2 n hn h9 hL hE32
  by_cases hE64 : n % 65536 ∈ ([2367, 2407, 2495, 2671, 2687, 2791, 2887, 2927, 3103, 3239, 3487, 3535, 3695, 3815, 10559, 10727, 10907, 11035, 11247, 11431, 11727, 11823, 11887, 12007, 18523, 18559, 18919, 19099, 19111, 19135, 19151, 19231, 19367, 19547, 19687, 19707, 20127, 20207, 27039, 27119, 27303, 27343, 27423, 27559, 27675, 27739, 27879, 27903, 27951, 28095, 28191, 28319, 28327, 28351, 28447, 28507, 28527] : List ℕ)
  · exact h1.1 n hE64
  · by_cases hlt : n < 16384
    · exact h1.2 n hn hlt h9 hL hE32
    · obtain ⟨j, hj, hlin⟩ := h2 n (by omega) h9 hL hE32 hE64
      exact shortcut_descent_of_linear_27_17 (by omega) hj hlin

end OMA.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H2_R1
