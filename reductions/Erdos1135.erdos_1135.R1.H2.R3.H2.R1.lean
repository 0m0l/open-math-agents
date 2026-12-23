-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_Erdos1135_erdos_1135_R1_H2_R3

/-! Split off the short parity certificates and count the shortcut steps in each Syracuse block. -/

namespace OMA.R_Erdos1135_erdos_1135_R1_H2_R3_H2_R1

private lemma even_tail (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3*v+1)/2)
    (n w e j : ℕ) (h : T^[j] n = 2^e * w) :
    T^[j+e] n = w ∧
    ((Finset.range (j+e)).filter (fun i => T^[i] n % 2 = 1)).card =
      ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card := by
  induction e generalizing j with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, mul_right_comm] at h
    have hev : T^[j] n % 2 = 0 := by rw [h]; omega
    have hnext : T^[j+1] n = 2^e * w := by
      rw [Function.iterate_succ_apply', hT, if_pos hev, h]; omega
    have hc := ih (j+1) hnext
    rw [show j + (e+1) = j+1+e by omega]
    refine ⟨hc.1, hc.2.trans ?_⟩
    rw [Finset.range_add_one, Finset.filter_insert, if_neg (by omega : T^[j] n % 2 ≠ 1)]

private lemma syracuse_prefix (n : ℕ) (hn : n % 2 = 1) (s : ℕ) :
    let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3*v+1)/2
    let a := fun v : ℕ => (3*v+1).factorization 2
    let syr := fun v : ℕ => (3*v+1) / 2^(a v)
    let j := ∑ i ∈ Finset.range s, a (syr^[i] n)
    T^[j] n = syr^[s] n ∧ syr^[s] n % 2 = 1 ∧
      ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card = s := by
  intro T a syr
  induction s with
  | zero => simpa using hn
  | succ s ih =>
    let j := ∑ i ∈ Finset.range s, a (syr^[i] n)
    let v := syr^[s] n
    obtain ⟨hj, hv, hc⟩ := ih
    change T^[j] n = v at hj
    change v % 2 = 1 at hv
    have ha : 0 < a v := Nat.prime_two.factorization_pos_of_dvd (by omega : 3*v+1 ≠ 0) (by omega)
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have hprod : 2^(a v) * syr v = 3*v+1 := Nat.ordProj_mul_ordCompl_eq_self _ _
    rw [he, pow_succ, mul_right_comm] at hprod
    have hnext : T^[j+1] n = 2^e * syr v := by
      rw [Function.iterate_succ_apply', hj]
      change (if v % 2 = 0 then v/2 else (3*v+1)/2) = _
      rw [if_neg (by omega)]; omega
    obtain ⟨hend, hcount⟩ := even_tail T (fun _ => rfl) n (syr v) e (j+1) hnext
    have hnondvd : ¬ 2 ∣ syr v := Nat.not_dvd_ordCompl Nat.prime_two (by omega : 3*v+1 ≠ 0)
    dsimp only
    rw [Finset.sum_range_succ, Function.iterate_succ_apply' syr]
    change T^[j+a v] n = syr v ∧ syr v % 2 = 1 ∧
      ((Finset.range (j+a v)).filter (fun i => T^[i] n % 2 = 1)).card = s+1
    rw [he, show j+e.succ = j+1+e by omega, hcount]
    refine ⟨hend, by omega, ?_⟩
    rw [Finset.range_add_one, Finset.filter_insert, if_pos (show T^[j] n % 2 = 1 by rw [hj]; exact hv),
      Finset.card_insert_of_notMem (by simp)]
    exact congrArg (· + 1) hc

def H1 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ n : ℕ, n % 8192 ∈ ([191, 207, 231, 255, 303, 383, 463, 539, 543, 615, 623, 679, 719, 799,
      879, 935, 1019, 1071, 1087, 1135, 1191, 1215, 1231, 1247, 1327, 1435, 1563, 1567,
      1647, 1703, 1727, 1787, 1823, 1855, 1983, 2015, 2031, 2075, 2079, 2095, 2203, 2239,
      2271, 2331, 2351, 2431, 2587, 2591, 2607, 2663, 2907, 2975, 3039, 3067, 3119, 3135,
      3143, 3295, 3455, 3483, 3551, 3559, 3675, 3687, 3835, 3903, 3911, 3967, 4063, 4079,
      4091, 4159, 4199, 4223, 4251, 4327, 4455, 4479, 4507, 4559, 4711, 4859, 4927, 4955,
      4975, 5023, 5031, 5103, 5115, 5183, 5191, 5275, 5327, 5371, 5439, 5531, 5607, 5615,
      5723, 5743, 5787, 5799, 5871, 5883, 5919, 5951, 5959, 5979, 6047, 6127, 6215, 6299,
      6335, 6375, 6447, 6559, 6607, 6631, 6683, 6687, 6747, 6815, 6983, 7003, 7023, 7071,
      7079, 7215, 7239, 7259, 7375, 7391, 7399, 7495, 7631, 7655, 7771, 7791, 7847, 7911,
      7967, 8007, 8047, 8103, 8159] : List ℕ) →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 13 ∧
      27 * ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card ≤ 17 * j

def H2 : Prop :=
  let syr : ℕ → ℕ := fun v => (3 * v + 1) / 2 ^ ((3 * v + 1).factorization 2)
  ∀ n : ℕ, 1000 ≤ n → n % 9 = 5 →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    n % 8192 ∉ ([191, 207, 231, 255, 303, 383, 463, 539, 543, 615, 623, 679, 719, 799,
      879, 935, 1019, 1071, 1087, 1135, 1191, 1215, 1231, 1247, 1327, 1435, 1563, 1567,
      1647, 1703, 1727, 1787, 1823, 1855, 1983, 2015, 2031, 2075, 2079, 2095, 2203, 2239,
      2271, 2331, 2351, 2431, 2587, 2591, 2607, 2663, 2907, 2975, 3039, 3067, 3119, 3135,
      3143, 3295, 3455, 3483, 3551, 3559, 3675, 3687, 3835, 3903, 3911, 3967, 4063, 4079,
      4091, 4159, 4199, 4223, 4251, 4327, 4455, 4479, 4507, 4559, 4711, 4859, 4927, 4955,
      4975, 5023, 5031, 5103, 5115, 5183, 5191, 5275, 5327, 5371, 5439, 5531, 5607, 5615,
      5723, 5743, 5787, 5799, 5871, 5883, 5919, 5951, 5959, 5979, 6047, 6127, 6215, 6299,
      6335, 6375, 6447, 6559, 6607, 6631, 6683, 6687, 6747, 6815, 6983, 7003, 7023, 7071,
      7079, 7215, 7239, 7259, 7375, 7391, 7399, 7495, 7631, 7655, 7771, 7791, 7847, 7911,
      7967, 8007, 8047, 8103, 8159] : List ℕ) →
    ∃ s : ℕ, 1 ≤ s ∧ 27 * s ≤ 17 * ∑ i ∈ Finset.range s, (3 * syr^[i] n + 1).factorization 2

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R1_H2_R3.H2 := by
  intro h1 h2 n hn h9 h1024
  let fast := ([191, 207, 231, 255, 303, 383, 463, 539, 543, 615, 623, 679, 719, 799,
      879, 935, 1019, 1071, 1087, 1135, 1191, 1215, 1231, 1247, 1327, 1435, 1563, 1567,
      1647, 1703, 1727, 1787, 1823, 1855, 1983, 2015, 2031, 2075, 2079, 2095, 2203, 2239,
      2271, 2331, 2351, 2431, 2587, 2591, 2607, 2663, 2907, 2975, 3039, 3067, 3119, 3135,
      3143, 3295, 3455, 3483, 3551, 3559, 3675, 3687, 3835, 3903, 3911, 3967, 4063, 4079,
      4091, 4159, 4199, 4223, 4251, 4327, 4455, 4479, 4507, 4559, 4711, 4859, 4927, 4955,
      4975, 5023, 5031, 5103, 5115, 5183, 5191, 5275, 5327, 5371, 5439, 5531, 5607, 5615,
      5723, 5743, 5787, 5799, 5871, 5883, 5919, 5951, 5959, 5979, 6047, 6127, 6215, 6299,
      6335, 6375, 6447, 6559, 6607, 6631, 6683, 6687, 6747, 6815, 6983, 7003, 7023, 7071,
      7079, 7215, 7239, 7259, 7375, 7391, 7399, 7495, 7631, 7655, 7771, 7791, 7847, 7911,
      7967, 8007, 8047, 8103, 8159] : List ℕ)
  by_cases hfast : n % 8192 ∈ fast
  · obtain ⟨j, hj, _, h⟩ := h1 n hfast
    exact ⟨j, hj, h⟩
  · let residues := ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ)
    have table : ∀ r ∈ residues, r % 2 = 1 := by dsimp [residues]; decide +kernel
    have hr := table _ h1024
    have hodd : n % 2 = 1 := by omega
    obtain ⟨s, hs, h⟩ := h2 n hn h9 h1024 hfast
    obtain ⟨_, _, hc⟩ := syracuse_prefix n hodd s
    let syr := fun v : ℕ => (3*v+1) / 2^((3*v+1).factorization 2)
    let j := ∑ i ∈ Finset.range s, (3 * syr^[i] n + 1).factorization 2
    change 27 * s ≤ 17 * j at h
    refine ⟨j, by omega, ?_⟩
    exact hc.symm ▸ h

end OMA.R_Erdos1135_erdos_1135_R1_H2_R3_H2_R1
