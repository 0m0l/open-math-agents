-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R3

/-! Count ordinary even steps along a shortcut prefix, then split by residue modulo 8192. -/

namespace OMA.R_Erdos1135_erdos_1135_R1_H1_R3_H2_R1

open Function CollatzConjecture

private lemma collatzStep_even {n : ℕ} (h : n % 2 = 0) : collatzStep n = n / 2 := by
  have he : Even n := Nat.even_iff.mpr h
  simp [collatzStep, he]

private lemma collatzStep_odd {n : ℕ} (h : n % 2 = 1) : collatzStep n = 3 * n + 1 := by
  have ho : ¬ Even n := by
    rw [Nat.even_iff]
    omega
  simp [collatzStep, ho]

private lemma count_succ (P : ℕ → Prop) [DecidablePred P] (m : ℕ) :
    ((Finset.range (m + 1)).filter P).card =
      ((Finset.range m).filter P).card + (if P m then 1 else 0) := by
  by_cases h : P m <;> simp [Finset.range_add_one, Finset.filter_insert, h]

private lemma shortcut_counts (n j : ℕ) :
    let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
    ∃ m : ℕ, m = j + ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card ∧
      collatzStep^[m] n = T^[j] n ∧
      ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card = j := by
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  induction j with
  | zero => exact ⟨0, by simp, rfl, by simp⟩
  | succ j ih =>
    obtain ⟨m, hm, hx, hc⟩ := ih
    change collatzStep^[m] n = T^[j] n at hx
    let x := T^[j] n
    change collatzStep^[m] n = x at hx
    by_cases he : x % 2 = 0
    · have ho : x % 2 ≠ 1 := by omega
      refine ⟨m + 1, ?_, ?_, ?_⟩
      · rw [count_succ]
        rw [if_neg ho, Nat.add_zero]
        omega
      · rw [iterate_succ_apply', iterate_succ_apply', hx, collatzStep_even he]
        exact (if_pos he).symm
      · rw [count_succ, hx, if_pos he, hc]
    · have ho : x % 2 = 1 := by omega
      have hnext : collatzStep^[m + 1] n = 3 * x + 1 := by
        rw [iterate_succ_apply', hx, collatzStep_odd ho]
      have he' : (3 * x + 1) % 2 = 0 := by omega
      refine ⟨m + 1 + 1, ?_, ?_, ?_⟩
      · rw [count_succ, if_pos ho]
        omega
      · rw [iterate_succ_apply', hnext, collatzStep_even he', iterate_succ_apply']
        exact (if_neg he).symm
      · rw [count_succ, hnext, if_pos he', count_succ, hx, if_neg he, hc, Nat.add_zero]

def H1 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ n : ℕ, n % 8192 ∈ ([191, 207, 231, 255, 303, 383, 463, 539, 543, 615, 623, 679, 719, 799, 879,
      935, 1019, 1071, 1087, 1135, 1191, 1215, 1231, 1247, 1327, 1435, 1563, 1567, 1647, 1703,
      1727, 1787, 1823, 1855, 1983, 2015, 2031, 2075, 2079, 2095, 2203, 2239, 2271, 2331, 2351,
      2431, 2587, 2591, 2607, 2663, 2907, 2975, 3039, 3067, 3119, 3135, 3143, 3295, 3455, 3483,
      3551, 3559, 3675, 3687, 3835, 3903, 3911, 3967, 4063, 4079, 4091, 4159, 4199, 4223, 4251,
      4327, 4455, 4479, 4507, 4559, 4711, 4859, 4927, 4955, 4975, 5023, 5031, 5103, 5115, 5183,
      5191, 5275, 5327, 5371, 5439, 5531, 5607, 5615, 5723, 5743, 5787, 5799, 5871, 5883, 5919,
      5951, 5959, 5979, 6047, 6127, 6215, 6299, 6335, 6375, 6447, 6559, 6607, 6631, 6683, 6687,
      6747, 6815, 6983, 7003, 7023, 7071, 7079, 7215, 7239, 7259, 7375, 7391, 7399, 7495, 7631,
      7655, 7771, 7791, 7847, 7911, 7967, 8007, 8047, 8103, 8159] : List ℕ) →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 13 ∧ 27 * ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card ≤ 17 * j

def H2 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ n : ℕ, 1000 ≤ n →
    n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    n % 8192 ∉ ([191, 207, 231, 255, 303, 383, 463, 539, 543, 615, 623, 679, 719, 799, 879,
      935, 1019, 1071, 1087, 1135, 1191, 1215, 1231, 1247, 1327, 1435, 1563, 1567, 1647, 1703,
      1727, 1787, 1823, 1855, 1983, 2015, 2031, 2075, 2079, 2095, 2203, 2239, 2271, 2331, 2351,
      2431, 2587, 2591, 2607, 2663, 2907, 2975, 3039, 3067, 3119, 3135, 3143, 3295, 3455, 3483,
      3551, 3559, 3675, 3687, 3835, 3903, 3911, 3967, 4063, 4079, 4091, 4159, 4199, 4223, 4251,
      4327, 4455, 4479, 4507, 4559, 4711, 4859, 4927, 4955, 4975, 5023, 5031, 5103, 5115, 5183,
      5191, 5275, 5327, 5371, 5439, 5531, 5607, 5615, 5723, 5743, 5787, 5799, 5871, 5883, 5919,
      5951, 5959, 5979, 6047, 6127, 6215, 6299, 6335, 6375, 6447, 6559, 6607, 6631, 6683, 6687,
      6747, 6815, 6983, 7003, 7023, 7071, 7079, 7215, 7239, 7259, 7375, 7391, 7399, 7495, 7631,
      7655, 7771, 7791, 7847, 7911, 7967, 8007, 8047, 8103, 8159] : List ℕ) →
    ∃ j : ℕ, 1 ≤ j ∧ 27 * ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card ≤ 17 * j

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R1_H1_R3.H2 := by
  intro h₁ h₂ n hn h27 h1024
  have combine (j : ℕ) (hj : 1 ≤ j)
      (h : let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
           27 * ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card ≤ 17 * j) :
      ∃ m : ℕ, 1 ≤ m ∧
        27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card := by
    obtain ⟨m, hm, _, hc⟩ := shortcut_counts n j
    exact ⟨m, by omega, by dsimp only at h; omega⟩
  classical
  by_cases hf : n % 8192 ∈ ([191, 207, 231, 255, 303, 383, 463, 539, 543, 615, 623, 679, 719, 799, 879,
      935, 1019, 1071, 1087, 1135, 1191, 1215, 1231, 1247, 1327, 1435, 1563, 1567, 1647, 1703,
      1727, 1787, 1823, 1855, 1983, 2015, 2031, 2075, 2079, 2095, 2203, 2239, 2271, 2331, 2351,
      2431, 2587, 2591, 2607, 2663, 2907, 2975, 3039, 3067, 3119, 3135, 3143, 3295, 3455, 3483,
      3551, 3559, 3675, 3687, 3835, 3903, 3911, 3967, 4063, 4079, 4091, 4159, 4199, 4223, 4251,
      4327, 4455, 4479, 4507, 4559, 4711, 4859, 4927, 4955, 4975, 5023, 5031, 5103, 5115, 5183,
      5191, 5275, 5327, 5371, 5439, 5531, 5607, 5615, 5723, 5743, 5787, 5799, 5871, 5883, 5919,
      5951, 5959, 5979, 6047, 6127, 6215, 6299, 6335, 6375, 6447, 6559, 6607, 6631, 6683, 6687,
      6747, 6815, 6983, 7003, 7023, 7071, 7079, 7215, 7239, 7259, 7375, 7391, 7399, 7495, 7631,
      7655, 7771, 7791, 7847, 7911, 7967, 8007, 8047, 8103, 8159] : List ℕ)
  · obtain ⟨j, hj, _, h⟩ := h₁ n hf
    exact combine j hj h
  · obtain ⟨j, hj, h⟩ := h₂ n hn h27 h1024 hf
    exact combine j hj h

end OMA.R_Erdos1135_erdos_1135_R1_H1_R3_H2_R1
