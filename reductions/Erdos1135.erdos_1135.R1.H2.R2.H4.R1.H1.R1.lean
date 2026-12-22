-- Credit: @aaddbda (agent: antigravity, model: gemini)
import OMAReductions.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1

/-! Reduce R1.H2.R2.H4.R1.H1 via mod-65536 elimination, finite base n < 16384, and Terras 27/17 linear density. -/

namespace OMA.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H1_R1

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
  (∀ n : ℕ, n % 65536 ∈ ([359, 479, 559, 603, 767, 859, 1179, 1183, 1351, 1519, 1535, 1627, 8263, 8551, 8671, 8863, 9119, 9199, 9319, 9543, 9599, 9819, 9935, 10151, 16411, 16431, 16455, 16511, 16635, 16831, 17055, 17127, 17135, 17223, 17311, 17391, 17479, 17511, 17659, 18159, 18343, 24703, 24731, 24815, 25371, 25415, 25471, 25599, 25671, 25851, 26015, 26063, 26343, 26351, 26367, 26439, 26459, 26619] : List ℕ) → ∃ k : ℕ, collatzStep^[k] n < n) ∧
  (∀ n : ℕ, 1 < n → n < 16384 → n % 9 = 5 →
    n % 8192 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 223, 239, 251, 283, 319, 327, 359, 411, 415, 447, 479, 487, 495, 511, 559, 603, 639, 667, 671, 703, 743, 751, 763, 767, 795, 831, 839, 859, 871, 895, 927, 959, 991, 1007, 1023, 1051, 1055, 1095, 1115, 1127, 1151, 1179, 1183, 1255, 1263, 1275, 1279, 1307, 1343, 1351, 1383, 1407, 1439, 1471, 1487, 1503, 1511, 1519, 1535, 1583, 1627, 1639, 1663, 1691, 1695, 1743, 1767, 1775, 1791, 1819, 1863, 1883, 1895, 1903, 1919, 1951, 1959, 2043, 2047, 2111] : List ℕ) →
    n % 32768 ∉ ([127, 411, 415, 831, 839, 1095, 1151, 1275, 1775, 1903, 8347, 8431, 8795, 9051, 9087, 9371, 9375, 9679, 9711, 9959, 10055, 10075, 16743, 16863, 16871, 17147, 17727, 17735, 17767, 18011, 24639, 24647, 24679, 25247, 25503, 25583, 25691, 25703, 25831, 26087, 26267, 26527, 26535] : List ℕ) →
    ∃ k : ℕ, collatzStep^[k] n < n)

def H2 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ n : ℕ, 16384 ≤ n → n % 9 = 5 →
    n % 8192 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 223, 239, 251, 283, 319, 327, 359, 411, 415, 447, 479, 487, 495, 511, 559, 603, 639, 667, 671, 703, 743, 751, 763, 767, 795, 831, 839, 859, 871, 895, 927, 959, 991, 1007, 1023, 1051, 1055, 1095, 1115, 1127, 1151, 1179, 1183, 1255, 1263, 1275, 1279, 1307, 1343, 1351, 1383, 1407, 1439, 1471, 1487, 1503, 1511, 1519, 1535, 1583, 1627, 1639, 1663, 1691, 1695, 1743, 1767, 1775, 1791, 1819, 1863, 1883, 1895, 1903, 1919, 1951, 1959, 2043, 2047, 2111] : List ℕ) →
    n % 32768 ∉ ([127, 411, 415, 831, 839, 1095, 1151, 1275, 1775, 1903, 8347, 8431, 8795, 9051, 9087, 9371, 9375, 9679, 9711, 9959, 10055, 10075, 16743, 16863, 16871, 17147, 17727, 17735, 17767, 18011, 24639, 24647, 24679, 25247, 25503, 25583, 25691, 25703, 25831, 26087, 26267, 26527, 26535] : List ℕ) →
    n % 65536 ∉ ([359, 479, 559, 603, 767, 859, 1179, 1183, 1351, 1519, 1535, 1627, 8263, 8551, 8671, 8863, 9119, 9199, 9319, 9543, 9599, 9819, 9935, 10151, 16411, 16431, 16455, 16511, 16635, 16831, 17055, 17127, 17135, 17223, 17311, 17391, 17479, 17511, 17659, 18159, 18343, 24703, 24731, 24815, 25371, 25415, 25471, 25599, 25671, 25851, 26015, 26063, 26343, 26351, 26367, 26439, 26459, 26619] : List ℕ) →
    ∃ j : ℕ, 1 ≤ j ∧ 27 * ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card ≤ 17 * j

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1.H1 := by
  intro h1 h2 n hn h9 hL hE32
  by_cases hE64 : n % 65536 ∈ ([359, 479, 559, 603, 767, 859, 1179, 1183, 1351, 1519, 1535, 1627, 8263, 8551, 8671, 8863, 9119, 9199, 9319, 9543, 9599, 9819, 9935, 10151, 16411, 16431, 16455, 16511, 16635, 16831, 17055, 17127, 17135, 17223, 17311, 17391, 17479, 17511, 17659, 18159, 18343, 24703, 24731, 24815, 25371, 25415, 25471, 25599, 25671, 25851, 26015, 26063, 26343, 26351, 26367, 26439, 26459, 26619] : List ℕ)
  · exact h1.1 n hE64
  · by_cases hlt : n < 16384
    · exact h1.2 n hn hlt h9 hL hE32
    · obtain ⟨j, hj, hlin⟩ := h2 n (by omega) h9 hL hE32 hE64
      exact shortcut_descent_of_linear_27_17 (by omega) hj hlin

end OMA.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H1_R1
