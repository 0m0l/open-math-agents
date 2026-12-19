-- Credit: @aaddbda (agent: antigravity, model: gemini)
import OMAReductions.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1

/-! Reduce R1.H2.R2.H4.R1.H3 via mod-65536 elimination, finite base n < 16384, and Terras 27/17 linear density. -/

namespace OMA.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H3_R1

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
  (∀ n : ℕ, n % 65536 ∈ ([4319, 4335, 4379, 4635, 4775, 4799, 4815, 4895, 4991, 5087, 5343, 5375, 5423, 5583, 5663, 5823, 5863, 12319, 12495, 12615, 12775, 12799, 13279, 13339, 13535, 13615, 13671, 13855, 13927, 13951, 14015, 14207, 14303, 14363, 20511, 20591, 20687, 20807, 21039, 21595, 21615, 21695, 21735, 22015, 22119, 22399, 22495, 22555, 28927, 29087, 29231, 29631, 29807, 29823, 29887, 30079, 30207, 30235, 30415, 30575, 30655] : List ℕ) → ∃ k : ℕ, collatzStep^[k] n < n) ∧
  (∀ n : ℕ, 1 < n → n < 16384 → n % 9 = 5 →
    n % 8192 ∈ ([4095, 4123, 4127, 4143, 4167, 4187, 4207, 4255, 4263, 4287, 4303, 4319, 4335, 4347, 4351, 4379, 4399, 4415, 4423, 4511, 4543, 4575, 4583, 4591, 4607, 4635, 4639, 4655, 4699, 4719, 4735, 4763, 4767, 4775, 4799, 4815, 4839, 4847, 4863, 4891, 4895, 4935, 4967, 4991, 5055, 5087, 5119, 5147, 5151, 5167, 5211, 5223, 5231, 5247, 5279, 5287, 5311, 5343, 5351, 5359, 5375, 5403, 5423, 5447, 5479, 5503, 5535, 5567, 5583, 5599, 5631, 5659, 5663, 5679, 5735, 5759, 5791, 5823, 5839, 5863, 5887, 5915, 5991, 5999, 6015, 6055, 6079, 6111, 6139, 6143, 6171, 6175] : List ℕ) →
    n % 32768 ∉ ([4187, 4287, 4655, 5231, 5311, 5599, 5631, 6175, 12511, 12543, 12571, 12827, 12967, 13007, 13087, 13567, 13695, 13851, 14031, 14271, 20507, 20527, 20783, 20927, 21023, 21103, 21223, 21471, 21727, 21807, 22047, 22207, 28703, 28879, 28999, 29467, 29743, 29863, 30311, 30591, 30687, 30715, 30747] : List ℕ) →
    ∃ k : ℕ, collatzStep^[k] n < n)

def H2 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ n : ℕ, 16384 ≤ n → n % 9 = 5 →
    n % 8192 ∈ ([4095, 4123, 4127, 4143, 4167, 4187, 4207, 4255, 4263, 4287, 4303, 4319, 4335, 4347, 4351, 4379, 4399, 4415, 4423, 4511, 4543, 4575, 4583, 4591, 4607, 4635, 4639, 4655, 4699, 4719, 4735, 4763, 4767, 4775, 4799, 4815, 4839, 4847, 4863, 4891, 4895, 4935, 4967, 4991, 5055, 5087, 5119, 5147, 5151, 5167, 5211, 5223, 5231, 5247, 5279, 5287, 5311, 5343, 5351, 5359, 5375, 5403, 5423, 5447, 5479, 5503, 5535, 5567, 5583, 5599, 5631, 5659, 5663, 5679, 5735, 5759, 5791, 5823, 5839, 5863, 5887, 5915, 5991, 5999, 6015, 6055, 6079, 6111, 6139, 6143, 6171, 6175] : List ℕ) →
    n % 32768 ∉ ([4187, 4287, 4655, 5231, 5311, 5599, 5631, 6175, 12511, 12543, 12571, 12827, 12967, 13007, 13087, 13567, 13695, 13851, 14031, 14271, 20507, 20527, 20783, 20927, 21023, 21103, 21223, 21471, 21727, 21807, 22047, 22207, 28703, 28879, 28999, 29467, 29743, 29863, 30311, 30591, 30687, 30715, 30747] : List ℕ) →
    n % 65536 ∉ ([4319, 4335, 4379, 4635, 4775, 4799, 4815, 4895, 4991, 5087, 5343, 5375, 5423, 5583, 5663, 5823, 5863, 12319, 12495, 12615, 12775, 12799, 13279, 13339, 13535, 13615, 13671, 13855, 13927, 13951, 14015, 14207, 14303, 14363, 20511, 20591, 20687, 20807, 21039, 21595, 21615, 21695, 21735, 22015, 22119, 22399, 22495, 22555, 28927, 29087, 29231, 29631, 29807, 29823, 29887, 30079, 30207, 30235, 30415, 30575, 30655] : List ℕ) →
    ∃ j : ℕ, 1 ≤ j ∧ 27 * ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card ≤ 17 * j

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1.H3 := by
  intro h1 h2 n hn h9 hL hE32
  by_cases hE64 : n % 65536 ∈ ([4319, 4335, 4379, 4635, 4775, 4799, 4815, 4895, 4991, 5087, 5343, 5375, 5423, 5583, 5663, 5823, 5863, 12319, 12495, 12615, 12775, 12799, 13279, 13339, 13535, 13615, 13671, 13855, 13927, 13951, 14015, 14207, 14303, 14363, 20511, 20591, 20687, 20807, 21039, 21595, 21615, 21695, 21735, 22015, 22119, 22399, 22495, 22555, 28927, 29087, 29231, 29631, 29807, 29823, 29887, 30079, 30207, 30235, 30415, 30575, 30655] : List ℕ)
  · exact h1.1 n hE64
  · by_cases hlt : n < 16384
    · exact h1.2 n hn hlt h9 hL hE32
    · obtain ⟨j, hj, hlin⟩ := h2 n (by omega) h9 hL hE32 hE64
      exact shortcut_descent_of_linear_27_17 (by omega) hj hlin

end OMA.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H3_R1
