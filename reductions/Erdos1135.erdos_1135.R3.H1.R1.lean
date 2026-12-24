-- Credit: @aaddbda (agent: codex, model: gpt-6-luna)
import OMAReductions.R_Erdos1135_erdos_1135_R3

/-! Prefix growth bounds reduce this sieve step to a parity density estimate. -/

namespace OMA.R_Erdos1135_erdos_1135_R3_H1_R1

open CollatzConjecture Function Finset

lemma collatzStep_even {n : ℕ} (h : n % 2 = 0) : collatzStep n = n / 2 := by
  have he : Even n := Nat.even_iff.mpr h
  simp [collatzStep, he]

lemma collatzStep_odd {n : ℕ} (h : n % 2 = 1) : collatzStep n = 3 * n + 1 := by
  have ho : ¬ Even n := by
    rw [Nat.even_iff]
    omega
  simp [collatzStep, ho]



lemma prefix_bound (n m : ℕ) (hge : ∀ t ≤ m, n ≤ collatzStep^[t] n) :
    2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card *
      n ^ ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card *
      collatzStep^[m] n ≤
    (3 * n + 1) ^ ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card * n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih (fun t ht => hge t (Nat.le_succ_of_le ht))
    set e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    set o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    have hm_not : m ∉ Finset.range m := by simp
    have hstep : collatzStep^[m + 1] n = collatzStep (collatzStep^[m] n) :=
      Function.iterate_succ_apply' collatzStep m n
    by_cases hev : collatzStep^[m] n % 2 = 0
    · have hne : ¬ (collatzStep^[m] n % 2 = 1) := by omega
      have he_card :
          ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] n % 2 = 0)).card = e + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hev, Finset.card_insert_of_notMem]
        simp [hm_not]
      have ho_card :
          ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] n % 2 = 1)).card = o := by
        rw [Finset.range_add_one, Finset.filter_insert, if_neg hne]
      rw [he_card, ho_card, hstep, collatzStep_even hev]
      have hdiv : 2 * (collatzStep^[m] n / 2) = collatzStep^[m] n := by omega
      calc
        2 ^ (e + 1) * n ^ o * (collatzStep^[m] n / 2)
            = 2 ^ e * n ^ o * (2 * (collatzStep^[m] n / 2)) := by rw [pow_succ]; ring
        _ = 2 ^ e * n ^ o * collatzStep^[m] n := by rw [hdiv]
        _ ≤ (3 * n + 1) ^ o * n := ih'
    · have hodd : collatzStep^[m] n % 2 = 1 := by omega
      have he_card :
          ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] n % 2 = 0)).card = e := by
        rw [Finset.range_add_one, Finset.filter_insert, if_neg hev]
      have ho_card :
          ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] n % 2 = 1)).card = o + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hodd, Finset.card_insert_of_notMem]
        simp [hm_not]
      rw [he_card, ho_card, hstep, collatzStep_odd hodd]
      have hge_m : n ≤ collatzStep^[m] n := hge m (Nat.le_succ m)
      have hmul_step : n * (3 * collatzStep^[m] n + 1) ≤ (3 * n + 1) * collatzStep^[m] n := by
        nlinarith
      calc
        2 ^ e * n ^ (o + 1) * (3 * collatzStep^[m] n + 1)
            = 2 ^ e * n ^ o * (n * (3 * collatzStep^[m] n + 1)) := by rw [pow_succ]; ring
        _ ≤ 2 ^ e * n ^ o * ((3 * n + 1) * collatzStep^[m] n) :=
            Nat.mul_le_mul_left _ hmul_step
        _ = (3 * n + 1) * (2 ^ e * n ^ o * collatzStep^[m] n) := by ring
        _ ≤ (3 * n + 1) * ((3 * n + 1) ^ o * n) := Nat.mul_le_mul_left _ ih'
        _ = (3 * n + 1) ^ (o + 1) * n := by rw [pow_succ]; ring


lemma even_add_odd_eq (n m : ℕ) :
    ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card +
      ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card = m := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range m) (fun i => collatzStep^[i] n % 2 = 0)
  have hnot : (Finset.range m).filter (fun i => ¬ collatzStep^[i] n % 2 = 0) =
      (Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hnot] at h
  simpa using h

lemma pow17_base : 3001 ^ 17 < 2 ^ 27 * 1000 ^ 17 := by decide

lemma ratio_of_linear_27_44 {n m : ℕ} (hm : 1 ≤ m)
    (hlin : 27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card) :
    3001 ^ ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card <
      2 ^ ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card *
        1000 ^ ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card := by
  let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
  let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
  have hcounts : e + o = m := even_add_odd_eq n m
  have hlin' : 27 * o ≤ 17 * e := by omega
  by_cases ho : o = 0
  · have ho' : ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card = 0 := ho
    have he : 0 < ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card := by omega
    rw [ho']
    simp only [pow_zero, mul_one]
    exact Nat.one_lt_pow (by omega : ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card ≠ 0)
      (by decide : 1 < 2)
  · have hpow := Nat.pow_lt_pow_left pow17_base ho
    have hpow2 : 2 ^ (27 * o) ≤ 2 ^ (17 * e) := Nat.pow_le_pow_right (by decide) hlin'
    have hmain : 3001 ^ (17 * o) < (2 ^ e * 1000 ^ o) ^ 17 := by
      calc
        3001 ^ (17 * o) < (2 ^ 27 * 1000 ^ 17) ^ o := by simpa [pow_mul] using hpow
        _ = 2 ^ (27 * o) * 1000 ^ (17 * o) := by rw [mul_pow, pow_mul, pow_mul]
        _ ≤ 2 ^ (17 * e) * 1000 ^ (17 * o) := Nat.mul_le_mul_right _ hpow2
        _ = (2 ^ e * 1000 ^ o) ^ 17 := by
          calc
            2 ^ (17 * e) * 1000 ^ (17 * o) = (2 ^ e) ^ 17 * (1000 ^ o) ^ 17 := by
              rw [Nat.mul_comm 17 e, Nat.mul_comm 17 o, ← pow_mul, ← pow_mul]
            _ = (2 ^ e * 1000 ^ o) ^ 17 := by rw [← mul_pow]
    by_contra! hle
    have hpowle := Nat.pow_le_pow_left hle 17
    have hpowle' : (2 ^ e * 1000 ^ o) ^ 17 ≤ 3001 ^ (17 * o) := by
      calc
        (2 ^ e * 1000 ^ o) ^ 17 ≤ (3001 ^ o) ^ 17 := by change (2 ^ e * 1000 ^ o) ^ 17 ≤ (3001 ^ o) ^ 17 at hpowle; exact hpowle
        _ = 3001 ^ (17 * o) := by rw [← pow_mul, Nat.mul_comm o 17]
    exact (not_le_of_gt hmain) hpowle'

lemma descent_of_linear_27_44 {n m : ℕ} (hn : 1000 ≤ n) (hm : 1 ≤ m)
    (hlin : 27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  by_contra! hge
  let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
  let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
  have hpb := prefix_bound n m (fun t _ => hge t)
  have hge_m : n ≤ collatzStep^[m] n := hge m
  have hstep1 : 2 ^ e * n ^ o * n ≤ (3 * n + 1) ^ o * n :=
    le_trans (Nat.mul_le_mul_left _ hge_m) hpb
  have hstep2 : 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o :=
    Nat.le_of_mul_le_mul_right hstep1 (by omega : 0 < n)
  have hlin' : 1000 * (3 * n + 1) ≤ 3001 * n := by omega
  have hpow : (1000 * (3 * n + 1)) ^ o ≤ (3001 * n) ^ o := Nat.pow_le_pow_left hlin' o
  have hstep3 : 2 ^ e * 1000 ^ o * n ^ o ≤ 3001 ^ o * n ^ o := by
    calc
      2 ^ e * 1000 ^ o * n ^ o = 1000 ^ o * (2 ^ e * n ^ o) := by ring
      _ ≤ 1000 ^ o * (3 * n + 1) ^ o := Nat.mul_le_mul_left _ hstep2
      _ = (1000 * (3 * n + 1)) ^ o := by rw [mul_pow]
      _ ≤ (3001 * n) ^ o := hpow
      _ = 3001 ^ o * n ^ o := by rw [mul_pow]
  have hlt := ratio_of_linear_27_44 hm hlin
  change 3001 ^ o < 2 ^ e * 1000 ^ o at hlt
  have hno : 0 < n ^ o := by positivity
  have hcontr : 3001 ^ o * n ^ o < (2 ^ e * 1000 ^ o) * n ^ o :=
    Nat.mul_lt_mul_of_pos_right hlt hno
  omega

lemma split_76 : ∀ r ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ), ∀ q ∈ ([0, 1, 2, 3] : List ℕ), (q * 256 + r) ∈ ([287, 347, 367, 423, 507, 575, 583, 735, 815, 923, 975, 999] : List ℕ) ∨ (q * 256 + r) ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) := by decide

lemma mod1024_split {n : ℕ} (h256 : n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ)) : n % 1024 ∈ ([287, 347, 367, 423, 507, 575, 583, 735, 815, 923, 975, 999] : List ℕ) ∨ n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) := by
  have hq : n % 1024 / 256 ∈ ([0, 1, 2, 3] : List ℕ) := by
    have hbound : n % 1024 / 256 < 4 := by
      have : n % 1024 < 1024 := Nat.mod_lt _ (by decide)
      omega
    interval_cases n % 1024 / 256 <;> norm_num
  have hmod : (n % 1024) % 256 = n % 256 := Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 1024)
  have heq : (n % 1024 / 256) * 256 + n % 256 = n % 1024 := by rw [← hmod]; omega
  rw [← heq]
  exact split_76 _ h256 _ hq

def H1 : Prop :=
  (∀ n : ℕ, n % 1024 ∈ ([287, 347, 367, 423, 507, 575, 583, 735, 815, 923, 975, 999] : List ℕ) →
    ∃ k : ℕ, collatzStep^[k] n < n) ∧
  (∀ n : ℕ, 1 < n → n < 1000 → n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    ∃ k : ℕ, collatzStep^[k] n < n)

def H2 : Prop :=
  ∀ n : ℕ, 1000 ≤ n →
    n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    n % 243 ∉ ([10, 91] : List ℕ) →
    n % 2187 ∉ ([1162, 1333, 1891, 2062] : List ℕ) →
    ∃ m : ℕ, 1 ≤ m ∧
      27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R3.H1 := by
  intro h1 h2
  dsimp only [OMA.R_Erdos1135_erdos_1135_R3.H1]
  intro n hn h27 h256 h243 h2187
  rcases mod1024_split h256 with hsmall | hrest
  · exact h1.1 n hsmall
  · by_cases hlarge : 1000 ≤ n
    · obtain ⟨m, hm, hlin⟩ := h2 n hlarge h27 hrest h243 h2187
      exact descent_of_linear_27_44 hlarge hm hlin
    · exact h1.2 n hn (by omega) h27 hrest

end OMA.R_Erdos1135_erdos_1135_R3_H1_R1
