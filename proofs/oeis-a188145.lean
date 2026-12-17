import OMAStatements.S_oeis_a188145

open OMA.S_oeis_a188145

set_option maxRecDepth 4096 in
lemma counter_primeA : Nat.Prime 1446001 := by norm_num

set_option maxRecDepth 4096 in
lemma counter_primeB : Nat.Prime 1015661 := by norm_num

lemma counter_primeI : Nat.Prime 1109101813 := by
  apply lucas_primality _ 2
  · reduce_mod_char
  · intro q hq hd
    have hfac : 1109101813 - 1 = 2 * 2 * 3 * 7 * 13 * 1015661 := by decide
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hq counter_primeB] at hd
    rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl <;> (reduce_mod_char; decide)

lemma counter_primeP : Nat.Prime 4737099277 := by
  apply lucas_primality _ 5
  · reduce_mod_char
  · intro q hq hd
    have hfac : 4737099277 - 1 = 2 * 2 * 3 * 3 * 7 * 13 * 1446001 := by decide
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hq counter_primeA] at hd
    rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> (reduce_mod_char; decide)

lemma counter_primeT : Nat.Prime 4436407253 := by
  apply lucas_primality _ 2
  · reduce_mod_char
  · intro q hq hd
    have hfac : 4436407253 - 1 = 2 * 2 * 1109101813 := by decide
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq counter_primeI] at hd
    rcases hd with (rfl | rfl) | rfl <;> (reduce_mod_char; decide)

lemma counter_sum_add (n : ℕ) (f g : ℕ →₀ ℕ) :
    (f + g).sum (fun p e => e * (n / p)) =
      f.sum (fun p e => e * (n / p)) + g.sum (fun p e => e * (n / p)) :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

lemma counter_sum_single (n p : ℕ) :
    (Finsupp.single p (1 : ℕ)).sum (fun q e => e * (n / q)) = n / p := by
  rw [Finsupp.sum_single_index, one_mul]
  exact zero_mul _

lemma counter_arithDeriv (n : ℕ) :
    arithDeriv n = n.factorization.sum (fun p e => e * (n / p)) := by
  unfold Finsupp.sum
  rw [Nat.support_factorization]
  rfl

lemma counter_derivN : arithDeriv 2228757838835730 = 2303191880245721 := by
  have f : Nat.factorization 2228757838835730 =
      Finsupp.single 2 1 + Finsupp.single 3 1 + Finsupp.single 5 1 +
        Finsupp.single 15683 1 + Finsupp.single 4737099277 1 := by
    change Nat.factorization (2 * 3 * 5 * 15683 * 4737099277) = _
    simp (disch := decide) only [Nat.factorization_mul, Nat.prime_two.factorization,
      Nat.prime_three.factorization, (show Nat.Prime 5 by norm_num).factorization,
      (show Nat.Prime 15683 by norm_num).factorization, counter_primeP.factorization]
  rw [counter_arithDeriv, f]
  simp only [counter_sum_add, counter_sum_single]

lemma counter_derivM : arithDeriv 2303191880245721 = 74434041409991 := by
  have f : Nat.factorization 2303191880245721 =
      Finsupp.single 31 1 + Finsupp.single 16747 1 + Finsupp.single 4436407253 1 := by
    change Nat.factorization (31 * 16747 * 4436407253) = _
    simp (disch := decide) only [Nat.factorization_mul,
      (show Nat.Prime 31 by norm_num).factorization,
      (show Nat.Prime 16747 by norm_num).factorization, counter_primeT.factorization]
  rw [counter_arithDeriv, f]
  simp only [counter_sum_add, counter_sum_single]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a188145.main) := by
  intro h
  have H := h 2228757838835730 (by decide)
  rw [counter_derivN, counter_derivM] at H
  have hp := (H.mp (by decide)).2
  rcases (Nat.dvd_prime hp).mp (show 31 ∣ 2303191880245721 by decide) with he | he <;> omega
