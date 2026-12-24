import OMAReductions.R_GoldbachConjecture_goldbach_R1_H2_R1_H2_R1

private def primes5to97 : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def witnesses : List ℕ :=
  [29, 31, 83, 41, 3, 3, 5, 7, 11, 11,
   13, 17, 17, 19, 23, 23, 61, 29, 29, 3,
   3, 5, 7, 11, 11, 13, 17, 17, 19, 23,
   23, 3, 5, 7, 3, 3, 5, 7, 11, 11,
   3, 5, 7, 19, 11, 13, 3, 3, 5, 7]

private def checkNoSmallPrimeDiv (n : ℕ) : Bool :=
  primes5to97.all fun r => Nat.blt n (r * r) || (n % r != 0)

private def checkPrimeList : Bool :=
  (List.range 101).all fun r =>
    Nat.blt r 5 ||
    (primes5to97.any (fun p => p == r) ||
    ((r % 2 == 0) ||
    ((r % 3 == 0) ||
    ((r % 5 == 0) ||
    (r % 7 == 0)))))

private def checkWitness (k : ℕ) : Bool :=
  let m := 5001 + k
  let p := witnesses.getD k 0
  let q := 2 * m - p
  Nat.ble 3 p &&
  (Nat.ble p m &&
  (((p == 3) || ((p % 2 != 0) && (p % 3 != 0))) &&
  (((q % 2 != 0) && (q % 3 != 0)) &&
  (checkNoSmallPrimeDiv p &&
  checkNoSmallPrimeDiv q))))

private def checkAllWitnesses : Bool :=
  (List.range 50).all checkWitness

private lemma checkPrimeList_eq_true : checkPrimeList = true := rfl

private lemma checkAllWitnesses_eq_true : checkAllWitnesses = true := rfl

private lemma coprime_six_of_mod {n : ℕ} (h2 : (n % 2 != 0) = true) (h3 : (n % 3 != 0) = true) :
    Nat.Coprime n 6 := by
  have h2' : ¬ 2 ∣ n := by
    intro hd
    have hm : n % 2 = 0 := Nat.mod_eq_zero_of_dvd hd
    simp [hm] at h2
  have h3' : ¬ 3 ∣ n := by
    intro hd
    have hm : n % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
    simp [hm] at h3
  have hc2 : Nat.Coprime n 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2').symm
  have hc3 : Nat.Coprime n 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3').symm
  simpa using hc2.mul_right hc3

private lemma mem_primes5to97 {r : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) (h100 : r ≤ 100) :
    r ∈ primes5to97 := by
  have hall := List.all_eq_true.mp checkPrimeList_eq_true r (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Nat.blt_eq, List.any_eq_true, beq_iff_eq] at hall
  rcases hall with hlt | ⟨p, hp, rfl⟩ | h2 | h3 | h5d | h7d
  · omega
  · exact hp
  · have hd : 2 ∣ r := Nat.dvd_of_mod_eq_zero h2
    rcases hr.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  · have hd : 3 ∣ r := Nat.dvd_of_mod_eq_zero h3
    rcases hr.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  · have hd : 5 ∣ r := Nat.dvd_of_mod_eq_zero h5d
    rcases hr.eq_one_or_self_of_dvd 5 hd with h | h
    · omega
    · rw [← h]; decide
  · have hd : 7 ∣ r := Nat.dvd_of_mod_eq_zero h7d
    rcases hr.eq_one_or_self_of_dvd 7 hd with h | h
    · omega
    · rw [← h]; decide

private lemma no_prime_sq_dvd_of_check {n : ℕ} (hle : n ≤ 10100)
    (hcheck : checkNoSmallPrimeDiv n = true) :
    ∀ r : ℕ, r.Prime → 5 ≤ r → r ^ 2 ≤ n → ¬ r ∣ n := by
  intro r hr h5 hr2 hd
  rw [sq] at hr2
  have h100 : r ≤ 100 := by
    by_contra h
    have h101 : 101 ≤ r := by omega
    have hsq : 101 * 101 ≤ r * r := Nat.mul_le_mul h101 h101
    omega
  have hmem : r ∈ primes5to97 := mem_primes5to97 hr h5 h100
  have hcond := List.all_eq_true.mp hcheck r hmem
  simp only [Bool.or_eq_true, Nat.blt_eq, bne_iff_ne, ne_eq] at hcond
  rcases hcond with hlt | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hd)

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R1_H2_R1_H2_R1.H1 := by
  intro m hm1 hm2
  set k := m - 5001
  have hk : k < 50 := by omega
  have hm : 5001 + k = m := by omega
  have hcw : checkWitness k = true :=
    List.all_eq_true.mp checkAllWitnesses_eq_true k (List.mem_range.mpr hk)
  unfold checkWitness at hcw
  rw [hm] at hcw
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, beq_iff_eq] at hcw
  rcases hcw with ⟨hp3, hpm, hp6, ⟨hq2, hq3⟩, hsp, hsq⟩
  refine ⟨witnesses.getD k 0, hp3, hpm, ?_, coprime_six_of_mod hq2 hq3, ?_, ?_⟩
  · rcases hp6 with h3 | ⟨hp2, hp3'⟩
    · exact Or.inl h3
    · exact Or.inr (coprime_six_of_mod hp2 hp3')
  · exact no_prime_sq_dvd_of_check (by omega) hsp
  · exact no_prime_sq_dvd_of_check (by omega) hsq
