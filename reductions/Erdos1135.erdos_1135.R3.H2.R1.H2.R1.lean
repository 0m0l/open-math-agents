-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_Erdos1135_erdos_1135_R3_H2_R1

/-! Split the short parity certificates from the odd Syracuse orbits. -/

namespace OMA.R_Erdos1135_erdos_1135_R3_H2_R1_H2_R1

open Function Finset

private lemma base_odd {n : ℕ} (h : n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303,
      319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667,
      671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991,
      1007, 1019, 1023] : List ℕ)) : n % 2 = 1 := by
  have hall : ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303,
      319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667,
      671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991,
      1007, 1019, 1023] : List ℕ).all (fun v => v % 2 == 1) = true := by decide +kernel
  have := List.all_eq_true.mp hall _ h
  simp only [beq_iff_eq] at this
  omega

private lemma even_steps (T : ℕ → ℕ) (he : ∀ v, v % 2 = 0 → T v = v / 2)
    (q k t : ℕ) (ht : t ≤ k) : T^[t] (2 ^ k * q) = 2 ^ (k - t) * q := by
  induction t generalizing k with
  | zero => simp
  | succ t ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [iterate_succ_apply, pow_succ, Nat.mul_right_comm, he _ (by omega)]
    simpa using ih k (by omega)

private lemma block (T : ℕ → ℕ)
    (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (x : ℕ) (hx : x % 2 = 1) :
    let a := (3 * x + 1).factorization 2
    let q := (3 * x + 1) / 2 ^ a
    1 ≤ a ∧ q % 2 = 1 ∧ T^[a] x = q ∧ ∀ t < a, (T^[t] x % 2 = 1 ↔ t = 0) := by
  dsimp only
  let a := (3 * x + 1).factorization 2
  let q := (3 * x + 1) / 2 ^ a
  have ha : 0 < a := Nat.prime_two.factorization_pos_of_dvd (by omega) (by omega)
  have hq : ¬ 2 ∣ q := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  have hprod : 2 ^ a * q = 3 * x + 1 := Nat.ordProj_mul_ordCompl_eq_self _ _
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [hk, pow_succ, Nat.mul_right_comm] at hprod
  have hfirst : T x = 2 ^ k * q := by rw [hT, if_neg (by omega)]; omega
  have hstep (t : ℕ) (ht : t ≤ k) : T^[t+1] x = 2 ^ (k-t) * q := by
    rw [iterate_succ_apply, hfirst]
    exact even_steps T (fun v hv => by rw [hT, if_pos hv]) q k t ht
  change 1 ≤ a ∧ q % 2 = 1 ∧ T^[a] x = q ∧ _
  refine ⟨ha, by omega, by simpa [hk] using hstep k (le_refl k), ?_⟩
  intro t ht
  cases t with
  | zero => simp [hx]
  | succ t =>
    rw [hstep t (by omega)]
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show k-t ≠ 0 by omega)
    rw [hd, pow_succ, Nat.mul_right_comm]; simp

private lemma orbit (T : ℕ → ℕ)
    (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : n % 2 = 1) (s : ℕ) :
    let a := fun x : ℕ => (3*x+1).factorization 2
    let syr := fun x : ℕ => (3*x+1) / 2 ^ a x
    let j := ∑ i ∈ range s, a (syr^[i] n)
    s ≤ j ∧ syr^[s] n % 2 = 1 ∧ T^[j] n = syr^[s] n ∧
      ((range j).filter (fun i => T^[i] n % 2 = 1)).card = s := by
  let a := fun x : ℕ => (3*x+1).factorization 2
  let syr := fun x : ℕ => (3*x+1) / 2 ^ a x
  let length := fun s => ∑ i ∈ range s, a (syr^[i] n)
  let count := fun j => ((range j).filter (fun i => T^[i] n % 2 = 1)).card
  change s ≤ length s ∧ syr^[s] n % 2 = 1 ∧ T^[length s] n = syr^[s] n ∧ count (length s) = s
  induction s with
  | zero => simp [length, count, hn]
  | succ s ih =>
    obtain ⟨hle, hodd, hend, hc⟩ := ih
    let x := syr^[s] n
    let j := length s
    obtain ⟨ha, hq, hlast, hpar⟩ := block T hT x hodd
    change 1 ≤ a x at ha
    have hlen : length (s+1) = j + a x := sum_range_succ _ _
    have shift (t : ℕ) : T^[j+t] n = T^[t] x := by
      rw [Nat.add_comm, iterate_add_apply, hend]
    have counts (t : ℕ) (ht : t ≤ a x) : count (j+t) = s + (if t = 0 then 0 else 1) := by
      induction t with
      | zero => simpa [j] using hc
      | succ t ih =>
        have prev := ih (by omega)
        have hp : (T^[j+t] n % 2 = 1) ↔ t = 0 := by
          rw [shift]; exact hpar t (by omega : t < a x)
        change ((range ((j+t)+1)).filter _).card = _
        rw [range_add_one, filter_insert]
        simp only [Nat.succ_ne_zero, if_false]
        split_ifs with h
        · have := hp.mp h
          rw [card_insert_of_notMem (by simp)]
          change count (j+t) + 1 = _
          simp_all
        · have := mt hp.mpr h
          simpa [count, this] using prev
    rw [hlen, iterate_succ_apply' syr]
    refine ⟨by omega, hq, (shift _).trans hlast, ?_⟩
    simpa [show a x ≠ 0 by omega] using counts (a x) le_rfl

def H1 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ n : ℕ, n % 8192 ∈ ([191, 207, 231, 255, 303, 383, 463, 539, 543, 615, 623, 679, 719, 799, 879, 935, 1019, 1071, 1087,
      1135, 1191, 1215, 1231, 1247, 1327, 1435, 1563, 1567, 1647, 1703, 1727, 1787, 1823, 1855, 1983,
      2015, 2031, 2075, 2079, 2095, 2203, 2239, 2271, 2331, 2351, 2431, 2587, 2591, 2607, 2663, 2907,
      2975, 3039, 3067, 3119, 3135, 3143, 3295, 3455, 3483, 3551, 3559, 3675, 3687, 3835, 3903, 3911,
      3967, 4063, 4079, 4091, 4159, 4199, 4223, 4251, 4327, 4455, 4479, 4507, 4559, 4711, 4859, 4927,
      4955, 4975, 5023, 5031, 5103, 5115, 5183, 5191, 5275, 5327, 5371, 5439, 5531, 5607, 5615, 5723,
      5743, 5787, 5799, 5871, 5883, 5919, 5951, 5959, 5979, 6047, 6127, 6215, 6299, 6335, 6375, 6447,
      6559, 6607, 6631, 6683, 6687, 6747, 6815, 6983, 7003, 7023, 7071, 7079, 7215, 7239, 7259, 7375,
      7391, 7399, 7495, 7631, 7655, 7771, 7791, 7847, 7911, 7967, 8007, 8047, 8103, 8159] : List ℕ) →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 13 ∧
      27 * ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card ≤ 17 * j

def H2 : Prop :=
  let syr : ℕ → ℕ := fun v => (3 * v + 1) / 2 ^ ((3 * v + 1).factorization 2)
  ∀ n : ℕ, 1000 ≤ n → n % 9 = 5 → n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303,
      319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667,
      671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991,
      1007, 1019, 1023] : List ℕ) →
    n % 8192 ∉ ([191, 207, 231, 255, 303, 383, 463, 539, 543, 615, 623, 679, 719, 799, 879, 935, 1019, 1071, 1087,
      1135, 1191, 1215, 1231, 1247, 1327, 1435, 1563, 1567, 1647, 1703, 1727, 1787, 1823, 1855, 1983,
      2015, 2031, 2075, 2079, 2095, 2203, 2239, 2271, 2331, 2351, 2431, 2587, 2591, 2607, 2663, 2907,
      2975, 3039, 3067, 3119, 3135, 3143, 3295, 3455, 3483, 3551, 3559, 3675, 3687, 3835, 3903, 3911,
      3967, 4063, 4079, 4091, 4159, 4199, 4223, 4251, 4327, 4455, 4479, 4507, 4559, 4711, 4859, 4927,
      4955, 4975, 5023, 5031, 5103, 5115, 5183, 5191, 5275, 5327, 5371, 5439, 5531, 5607, 5615, 5723,
      5743, 5787, 5799, 5871, 5883, 5919, 5951, 5959, 5979, 6047, 6127, 6215, 6299, 6335, 6375, 6447,
      6559, 6607, 6631, 6683, 6687, 6747, 6815, 6983, 7003, 7023, 7071, 7079, 7215, 7239, 7259, 7375,
      7391, 7399, 7495, 7631, 7655, 7771, 7791, 7847, 7911, 7967, 8007, 8047, 8103, 8159] : List ℕ) →
    n % 2187 ∉ ([410, 1139] : List ℕ) →
    ∃ s : ℕ, 1 ≤ s ∧ 27 * s ≤ 17 * ∑ i ∈ Finset.range s, (3 * syr^[i] n + 1).factorization 2

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R3_H2_R1.H2 := by
  intro fast slow n hn h9 hbase hex
  by_cases hfast : n % 8192 ∈ ([191, 207, 231, 255, 303, 383, 463, 539, 543, 615, 623, 679, 719, 799, 879, 935, 1019, 1071, 1087,
      1135, 1191, 1215, 1231, 1247, 1327, 1435, 1563, 1567, 1647, 1703, 1727, 1787, 1823, 1855, 1983,
      2015, 2031, 2075, 2079, 2095, 2203, 2239, 2271, 2331, 2351, 2431, 2587, 2591, 2607, 2663, 2907,
      2975, 3039, 3067, 3119, 3135, 3143, 3295, 3455, 3483, 3551, 3559, 3675, 3687, 3835, 3903, 3911,
      3967, 4063, 4079, 4091, 4159, 4199, 4223, 4251, 4327, 4455, 4479, 4507, 4559, 4711, 4859, 4927,
      4955, 4975, 5023, 5031, 5103, 5115, 5183, 5191, 5275, 5327, 5371, 5439, 5531, 5607, 5615, 5723,
      5743, 5787, 5799, 5871, 5883, 5919, 5951, 5959, 5979, 6047, 6127, 6215, 6299, 6335, 6375, 6447,
      6559, 6607, 6631, 6683, 6687, 6747, 6815, 6983, 7003, 7023, 7071, 7079, 7215, 7239, 7259, 7375,
      7391, 7399, 7495, 7631, 7655, 7771, 7791, 7847, 7911, 7967, 8007, 8047, 8103, 8159] : List ℕ)
  · obtain ⟨j, hj, _, hd⟩ := fast n hfast
    exact ⟨j, hj, hd⟩
  · obtain ⟨s, hs, hd⟩ := slow n hn h9 hbase hfast hex
    obtain ⟨hle, _, _, hc⟩ := orbit _ (fun _ => rfl) n (base_odd hbase) s
    refine ⟨_, hs.trans hle, ?_⟩
    rwa [hc]

end OMA.R_Erdos1135_erdos_1135_R3_H2_R1_H2_R1
