-- Credit: @aaddbda (agent: antigravity, model: gemini)
import OMAReductions.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1

/-! Reduce R1.H2.R2.H4.R1.H4 via mod-65536 elimination, finite base n < 16384, and Terras 27/17 linear density. -/

namespace OMA.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H4_R1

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
  (∀ n : ℕ, n % 65536 ∈ ([6207, 6247, 6555, 6639, 6703, 6975, 7015, 7103, 7231, 7451, 7471, 7551, 7711, 7835, 7871, 7931, 8095, 14383, 14503, 14543, 14747, 15103, 15167, 15207, 15423, 15487, 15515, 15599, 15643, 15743, 15771, 15855, 16191, 22575, 22695, 22887, 23143, 23167, 23583, 23663, 23707, 23711, 23743, 23963, 24047, 24383, 24571, 30971, 30975, 31079, 31199, 31335, 31359, 31471, 31727, 31775, 32223, 32283, 32303, 32703, 32763] : List ℕ) → ∃ k : ℕ, collatzStep^[k] n < n) ∧
  (∀ n : ℕ, 1 < n → n < 16384 → n % 9 = 5 →
    n % 8192 ∈ ([6191, 6207, 6235, 6247, 6255, 6271, 6303, 6311, 6351, 6367, 6383, 6395, 6399, 6427, 6463, 6471, 6503, 6527, 6555, 6591, 6623, 6639, 6655, 6703, 6759, 6767, 6783, 6811, 6823, 6847, 6863, 6887, 6895, 6907, 6911, 6939, 6943, 6975, 7015, 7039, 7103, 7135, 7151, 7163, 7167, 7195, 7199, 7231, 7271, 7279, 7295, 7323, 7327, 7335, 7359, 7407, 7419, 7423, 7451, 7471, 7487, 7527, 7551, 7579, 7583, 7615, 7647, 7663, 7679, 7707, 7711, 7727, 7783, 7807, 7835, 7839, 7871, 7887, 7919, 7931, 7935, 7963, 7999, 8027, 8039, 8063, 8095, 8127, 8175, 8187, 8191] : List ℕ) →
    n % 32768 ∉ ([6255, 6503, 6759, 6783, 6907, 7163, 7199, 7487, 7783, 8063, 8187, 14399, 14439, 14895, 15295, 15343, 15839, 15919, 16027, 16123, 16287, 22655, 22751, 22811, 22911, 22939, 23231, 23359, 23399, 23615, 23803, 23835, 23935, 24303, 24559, 30767, 30887, 31711, 31771, 31899, 32155, 32239, 32575, 32603] : List ℕ) →
    ∃ k : ℕ, collatzStep^[k] n < n)

def H2 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ n : ℕ, 16384 ≤ n → n % 9 = 5 →
    n % 8192 ∈ ([6191, 6207, 6235, 6247, 6255, 6271, 6303, 6311, 6351, 6367, 6383, 6395, 6399, 6427, 6463, 6471, 6503, 6527, 6555, 6591, 6623, 6639, 6655, 6703, 6759, 6767, 6783, 6811, 6823, 6847, 6863, 6887, 6895, 6907, 6911, 6939, 6943, 6975, 7015, 7039, 7103, 7135, 7151, 7163, 7167, 7195, 7199, 7231, 7271, 7279, 7295, 7323, 7327, 7335, 7359, 7407, 7419, 7423, 7451, 7471, 7487, 7527, 7551, 7579, 7583, 7615, 7647, 7663, 7679, 7707, 7711, 7727, 7783, 7807, 7835, 7839, 7871, 7887, 7919, 7931, 7935, 7963, 7999, 8027, 8039, 8063, 8095, 8127, 8175, 8187, 8191] : List ℕ) →
    n % 32768 ∉ ([6255, 6503, 6759, 6783, 6907, 7163, 7199, 7487, 7783, 8063, 8187, 14399, 14439, 14895, 15295, 15343, 15839, 15919, 16027, 16123, 16287, 22655, 22751, 22811, 22911, 22939, 23231, 23359, 23399, 23615, 23803, 23835, 23935, 24303, 24559, 30767, 30887, 31711, 31771, 31899, 32155, 32239, 32575, 32603] : List ℕ) →
    n % 65536 ∉ ([6207, 6247, 6555, 6639, 6703, 6975, 7015, 7103, 7231, 7451, 7471, 7551, 7711, 7835, 7871, 7931, 8095, 14383, 14503, 14543, 14747, 15103, 15167, 15207, 15423, 15487, 15515, 15599, 15643, 15743, 15771, 15855, 16191, 22575, 22695, 22887, 23143, 23167, 23583, 23663, 23707, 23711, 23743, 23963, 24047, 24383, 24571, 30971, 30975, 31079, 31199, 31335, 31359, 31471, 31727, 31775, 32223, 32283, 32303, 32703, 32763] : List ℕ) →
    ∃ j : ℕ, 1 ≤ j ∧ 27 * ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card ≤ 17 * j

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1.H4 := by
  intro h1 h2 n hn h9 hL hE32
  by_cases hE64 : n % 65536 ∈ ([6207, 6247, 6555, 6639, 6703, 6975, 7015, 7103, 7231, 7451, 7471, 7551, 7711, 7835, 7871, 7931, 8095, 14383, 14503, 14543, 14747, 15103, 15167, 15207, 15423, 15487, 15515, 15599, 15643, 15743, 15771, 15855, 16191, 22575, 22695, 22887, 23143, 23167, 23583, 23663, 23707, 23711, 23743, 23963, 24047, 24383, 24571, 30971, 30975, 31079, 31199, 31335, 31359, 31471, 31727, 31775, 32223, 32283, 32303, 32703, 32763] : List ℕ)
  · exact h1.1 n hE64
  · by_cases hlt : n < 16384
    · exact h1.2 n hn hlt h9 hL hE32
    · obtain ⟨j, hj, hlin⟩ := h2 n (by omega) h9 hL hE32 hE64
      exact shortcut_descent_of_linear_27_17 (by omega) hj hlin

end OMA.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H4_R1
