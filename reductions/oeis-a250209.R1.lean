import OMAStatements.S_oeis_a250209

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private lemma eval_two_cyclotomic_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < (Polynomial.cyclotomic m ℤ).eval 2 := by
  rcases eq_or_lt_of_le hm with rfl | hm1
  · rw [Polynomial.cyclotomic_one]
    norm_num
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm1) with rfl | hm2
    · rw [Polynomial.cyclotomic_two]
      norm_num
    · exact Polynomial.cyclotomic_pos hm2 2

private lemma inA072226_iff_eval_natAbs {m : ℕ} :
    OMA.S_oeis_a250209.InA072226 m ↔
      1 ≤ m ∧ ∃ p : ℕ, p.Prime ∧ (Polynomial.cyclotomic m ℤ).eval 2 = (p : ℤ) := by
  constructor
  · rintro ⟨hm, hprime⟩
    refine ⟨hm, ((Polynomial.cyclotomic m ℤ).eval 2).natAbs, hprime, ?_⟩
    have hpos := eval_two_cyclotomic_pos hm
    exact (Int.natAbs_of_nonneg hpos.le).symm
  · rintro ⟨hm, p, hp, heval⟩
    refine ⟨hm, ?_⟩
    rw [heval, Int.natAbs_natCast]
    exact hp

private lemma pos_a_iff (n : ℕ) :
    0 < OMA.S_oeis_a250209.a n ↔
      ∃ k : ℕ, 0 < k ∧ OMA.S_oeis_a250209.InA072226 (k * n) := by
  unfold OMA.S_oeis_a250209.a
  constructor
  · intro hpos
    by_contra hemp
    have hset : {k : ℕ | 0 < k ∧ OMA.S_oeis_a250209.InA072226 (k * n)} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hk
      exact hemp ⟨k, hk⟩
    rw [hset, Nat.sInf_empty] at hpos
    omega
  · rintro ⟨k, hk0, hkn⟩
    have hmem := Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ OMA.S_oeis_a250209.InA072226 (k * n)})
      ⟨k, hk0, hkn⟩
    exact hmem.1

private lemma a_spec {n : ℕ} (hpos : 0 < OMA.S_oeis_a250209.a n) :
    OMA.S_oeis_a250209.InA072226 (OMA.S_oeis_a250209.a n * n) := by
  obtain ⟨k, hk0, hkn⟩ := (pos_a_iff n).mp hpos
  have hmem := Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ OMA.S_oeis_a250209.InA072226 (k * n)})
    ⟨k, hk0, hkn⟩
  exact hmem.2

private lemma pos_a_of_dvd {d m : ℕ} (hdm : d ∣ m)
    (hm : 0 < OMA.S_oeis_a250209.a m) :
    0 < OMA.S_oeis_a250209.a d := by
  rcases hdm with ⟨q, rfl⟩
  obtain ⟨k, hk0, hkm⟩ := (pos_a_iff (d * q)).mp hm
  have hq : 0 < q := by
    rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hqpos
    · exfalso
      have h1 : 1 ≤ k * (d * 0) := hkm.1
      omega
    · exact hqpos
  rw [pos_a_iff]
  refine ⟨k * q, Nat.mul_pos hk0 hq, ?_⟩
  have heq : k * q * d = k * (d * q) := by ring
  rw [heq]
  exact hkm

private lemma pos_a_of_inA072226 {m : ℕ} (hm : OMA.S_oeis_a250209.InA072226 m) :
    0 < OMA.S_oeis_a250209.a m := by
  rw [pos_a_iff]
  refine ⟨1, by omega, ?_⟩
  simpa using hm

private lemma eval_cyclotomic_two_pow_succ (r : ℕ) :
    (Polynomial.cyclotomic (2 ^ (r + 1)) ℤ).eval 2 = 2 ^ (2 ^ r) + 1 := by
  rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, add_comm]

private lemma inA072226_32 : OMA.S_oeis_a250209.InA072226 32 := by
  rw [inA072226_iff_eval_natAbs]
  refine ⟨by omega, 65537, by norm_num, ?_⟩
  have h := eval_cyclotomic_two_pow_succ 4
  norm_num at h ⊢
  exact h

private lemma not_inA072226_64 : ¬ OMA.S_oeis_a250209.InA072226 64 := by
  intro h64
  have heval : (Polynomial.cyclotomic 64 ℤ).eval 2 = 4294967297 := by
    have h := eval_cyclotomic_two_pow_succ 5
    norm_num at h ⊢
    exact h
  have hp : (4294967297 : ℕ).Prime := by
    have h1 := h64.2
    rw [heval] at h1
    simpa using h1
  have hcomp : (4294967297 : ℕ) = 641 * 6700417 := by norm_num
  have hdvd : 641 ∣ (4294967297 : ℕ) := ⟨6700417, hcomp⟩
  rcases hp.eq_one_or_self_of_dvd 641 hdvd with h | h <;> omega

private lemma a_64_ne_one : OMA.S_oeis_a250209.a 64 ≠ 1 := by
  intro h1
  have hpos : 0 < OMA.S_oeis_a250209.a 64 := by omega
  have hspec := a_spec hpos
  rw [h1, one_mul] at hspec
  exact not_inA072226_64 hspec

private lemma eval_cyclotomic_24 :
    (Polynomial.cyclotomic 24 ℤ).eval 2 = 241 := by
  have hexp1 : (Polynomial.expand ℤ 2) (Polynomial.cyclotomic 12 ℤ) = Polynomial.cyclotomic 24 ℤ :=
    Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_two (by decide : 2 ∣ 12) ℤ
  have hexp2 : (Polynomial.expand ℤ 2) (Polynomial.cyclotomic 6 ℤ) = Polynomial.cyclotomic 12 ℤ :=
    Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_two (by decide : 2 ∣ 6) ℤ
  have hexp3 : (Polynomial.expand ℤ 2) (Polynomial.cyclotomic 3 ℤ) =
      Polynomial.cyclotomic 6 ℤ * Polynomial.cyclotomic 3 ℤ :=
    Polynomial.cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two (by decide : ¬ 2 ∣ 3) ℤ
  have hc3 : Polynomial.cyclotomic 3 ℤ = ∑ i ∈ Finset.range 3, Polynomial.X ^ i := by
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    exact Polynomial.cyclotomic_prime ℤ 3
  have he1 := congrArg (Polynomial.eval (2 : ℤ)) hexp1
  have he2 := congrArg (Polynomial.eval (4 : ℤ)) hexp2
  have he3 := congrArg (Polynomial.eval (16 : ℤ)) hexp3
  simp only [Polynomial.expand_eval, Polynomial.eval_mul] at he1 he2 he3
  norm_num at he1 he2 he3
  have hv16 : (Polynomial.cyclotomic 3 ℤ).eval 16 = 273 := by
    rw [hc3]
    simp [Finset.sum_range_succ]
  have hv256 : (Polynomial.cyclotomic 3 ℤ).eval 256 = 65793 := by
    rw [hc3]
    simp [Finset.sum_range_succ]
  linarith

private lemma inA072226_24 : OMA.S_oeis_a250209.InA072226 24 := by
  rw [inA072226_iff_eval_natAbs]
  exact ⟨by omega, 241, by norm_num, eval_cyclotomic_24⟩

private lemma inA072226_9 : OMA.S_oeis_a250209.InA072226 9 := by
  rw [inA072226_iff_eval_natAbs]
  refine ⟨by omega, 73, by norm_num, ?_⟩
  have hc : Polynomial.cyclotomic (3 ^ 2) ℤ = ∑ i ∈ Finset.range 3, (Polynomial.X ^ 3 ^ 1) ^ i :=
    Polynomial.cyclotomic_prime_pow_eq_geom_sum (by norm_num : Nat.Prime 3)
  norm_num at hc
  rw [hc]
  simp [Finset.sum_range_succ]

private lemma inA072226_prime_mersenne {p m : ℕ} (hp : p.Prime) (hm : m.Prime)
    (heq : 2 ^ p - 1 = m) : OMA.S_oeis_a250209.InA072226 p := by
  rw [inA072226_iff_eval_natAbs]
  refine ⟨hp.pos, m, hm, ?_⟩
  have hcp : Polynomial.cyclotomic p ℤ = ∑ i ∈ Finset.range p, Polynomial.X ^ i := by
    have : Fact p.Prime := ⟨hp⟩
    exact Polynomial.cyclotomic_prime ℤ p
  have hg : (Polynomial.cyclotomic p ℤ).eval 2 * (2 - 1) = (2 : ℤ) ^ p - 1 := by
    rw [hcp, Polynomial.eval_finsetSum]
    simpa [Polynomial.eval_pow, Polynomial.eval_X] using geom_sum_mul (2 : ℤ) p
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by omega)
  have hz : (2 : ℤ) ^ p - 1 = (m : ℤ) := by
    rw [← heq, Nat.cast_sub h1]
    push_cast
    rfl
  linarith

private lemma inA072226_two_mul_odd_prime {p m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hm : m.Prime)
    (heq : (2 ^ p + 1) / 3 = m) (hdvd : 3 ∣ 2 ^ p + 1) :
    OMA.S_oeis_a250209.InA072226 (2 * p) := by
  rw [inA072226_iff_eval_natAbs]
  refine ⟨by omega, m, hm, ?_⟩
  have hp_not_two : ¬ 2 ∣ p := by
    intro h2
    rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
  have hexp : (Polynomial.expand ℤ 2) (Polynomial.cyclotomic p ℤ) =
      Polynomial.cyclotomic (p * 2) ℤ * Polynomial.cyclotomic p ℤ :=
    Polynomial.cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two hp_not_two ℤ
  have he := congrArg (Polynomial.eval (2 : ℤ)) hexp
  simp only [Polynomial.expand_eval, Polynomial.eval_mul] at he
  norm_num at he
  have hcp : Polynomial.cyclotomic p ℤ = ∑ i ∈ Finset.range p, Polynomial.X ^ i := by
    have : Fact p.Prime := ⟨hp⟩
    exact Polynomial.cyclotomic_prime ℤ p
  have hg2 : (Polynomial.cyclotomic p ℤ).eval 2 * 1 = (2 : ℤ) ^ p - 1 := by
    rw [hcp, Polynomial.eval_finsetSum]
    simpa [Polynomial.eval_pow, Polynomial.eval_X] using geom_sum_mul (2 : ℤ) p
  have hg4 : (Polynomial.cyclotomic p ℤ).eval 4 * 3 = (4 : ℤ) ^ p - 1 := by
    rw [hcp, Polynomial.eval_finsetSum]
    simpa [Polynomial.eval_pow, Polynomial.eval_X] using geom_sum_mul (4 : ℤ) p
  have h4eq : (4 : ℤ) ^ p - 1 = ((2 : ℤ) ^ p - 1) * ((2 : ℤ) ^ p + 1) := by
    have h4 : (4 : ℤ) ^ p = ((2 : ℤ) ^ p) ^ 2 := by
      have : (4 : ℤ) = 2 ^ 2 := by norm_num
      rw [this, ← pow_mul, mul_comm, pow_mul]
    rw [h4]
    ring
  have hc2pos : 0 < (Polynomial.cyclotomic p ℤ).eval 2 := eval_two_cyclotomic_pos hp.pos
  have hmul :
      (Polynomial.cyclotomic p ℤ).eval 2 * (3 * (Polynomial.cyclotomic (p * 2) ℤ).eval 2) =
        (Polynomial.cyclotomic p ℤ).eval 2 * ((2 : ℤ) ^ p + 1) := by
    calc
      (Polynomial.cyclotomic p ℤ).eval 2 * (3 * (Polynomial.cyclotomic (p * 2) ℤ).eval 2)
          = ((Polynomial.cyclotomic (p * 2) ℤ).eval 2 * (Polynomial.cyclotomic p ℤ).eval 2) * 3 := by
            ring
      _ = (Polynomial.cyclotomic p ℤ).eval 4 * 3 := by rw [← he]
      _ = (4 : ℤ) ^ p - 1 := hg4
      _ = ((2 : ℤ) ^ p - 1) * ((2 : ℤ) ^ p + 1) := h4eq
      _ = ((Polynomial.cyclotomic p ℤ).eval 2 * 1) * ((2 : ℤ) ^ p + 1) := by rw [← hg2]
      _ = (Polynomial.cyclotomic p ℤ).eval 2 * ((2 : ℤ) ^ p + 1) := by ring
  have hcancel := mul_left_cancel₀ (by positivity : (Polynomial.cyclotomic p ℤ).eval 2 ≠ 0) hmul
  rcases hdvd with ⟨q, hq⟩
  have hqm : q = m := by omega
  have hz : (2 : ℤ) ^ p + 1 = 3 * (m : ℤ) := by
    have hnat : 2 ^ p + 1 = 3 * m := by omega
    exact_mod_cast hnat
  have hcomm : 2 * p = p * 2 := mul_comm 2 p
  rw [hcomm]
  linarith

private lemma pos_a_le_fourteen :
    ∀ n : ℕ, 1 ≤ n → n ≤ 14 → 0 < OMA.S_oeis_a250209.a n := by
  have h32 := pos_a_of_inA072226 inA072226_32
  have h24 := pos_a_of_inA072226 inA072226_24
  have h9 := pos_a_of_inA072226 inA072226_9
  have h5 := pos_a_of_inA072226 (inA072226_prime_mersenne (p := 5) (m := 31) (by norm_num) (by norm_num) (by norm_num))
  have h10 := pos_a_of_inA072226 (inA072226_two_mul_odd_prime (p := 5) (m := 11) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num))
  have h14 := pos_a_of_inA072226 (inA072226_two_mul_odd_prime (p := 7) (m := 43) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num))
  have h22 := pos_a_of_inA072226 (inA072226_two_mul_odd_prime (p := 11) (m := 683) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num))
  have h13 := pos_a_of_inA072226 (inA072226_prime_mersenne (p := 13) (m := 8191) (by norm_num) (by norm_num) (by norm_num))
  intro n hn1 hn14
  interval_cases n
  · exact pos_a_of_dvd (by norm_num) h32
  · exact pos_a_of_dvd (by norm_num) h32
  · exact pos_a_of_dvd (by norm_num) h24
  · exact pos_a_of_dvd (by norm_num) h32
  · exact h5
  · exact pos_a_of_dvd (by norm_num) h24
  · exact pos_a_of_dvd (by norm_num) h14
  · exact pos_a_of_dvd (by norm_num) h32
  · exact h9
  · exact h10
  · exact pos_a_of_dvd (by norm_num) h22
  · exact pos_a_of_dvd (by norm_num) h24
  · exact h13
  · exact h14

private lemma five_mul_eval_cyclotomic_four_mul_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    5 * (Polynomial.cyclotomic (4 * p) ℤ).eval 2 = 2 ^ (2 * p) + 1 := by
  have hp_not_two : ¬ 2 ∣ p := by
    intro h2
    rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
  have hexp1 : (Polynomial.expand ℤ 2) (Polynomial.cyclotomic (p * 2) ℤ) =
      Polynomial.cyclotomic (p * 2 * 2) ℤ :=
    Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_two ⟨p, by ring⟩ ℤ
  have hexp2 : (Polynomial.expand ℤ 2) (Polynomial.cyclotomic p ℤ) =
      Polynomial.cyclotomic (p * 2) ℤ * Polynomial.cyclotomic p ℤ :=
    Polynomial.cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two hp_not_two ℤ
  have he1 := congrArg (Polynomial.eval (2 : ℤ)) hexp1
  have he2 := congrArg (Polynomial.eval (4 : ℤ)) hexp2
  simp only [Polynomial.expand_eval, Polynomial.eval_mul] at he1 he2
  norm_num at he1 he2
  have hcp : Polynomial.cyclotomic p ℤ = ∑ i ∈ Finset.range p, Polynomial.X ^ i := by
    have : Fact p.Prime := ⟨hp⟩
    exact Polynomial.cyclotomic_prime ℤ p
  have hg4 : (Polynomial.cyclotomic p ℤ).eval 4 * 3 = (4 : ℤ) ^ p - 1 := by
    rw [hcp, Polynomial.eval_finsetSum]
    simpa [Polynomial.eval_pow, Polynomial.eval_X] using geom_sum_mul (4 : ℤ) p
  have hg16 : (Polynomial.cyclotomic p ℤ).eval 16 * 15 = (16 : ℤ) ^ p - 1 := by
    rw [hcp, Polynomial.eval_finsetSum]
    simpa [Polynomial.eval_pow, Polynomial.eval_X] using geom_sum_mul (16 : ℤ) p
  have h16_eq : (16 : ℤ) ^ p - 1 = ((4 : ℤ) ^ p - 1) * ((4 : ℤ) ^ p + 1) := by
    have hpow : (16 : ℤ) ^ p = ((4 : ℤ) ^ p) ^ 2 := by
      rw [← pow_mul, mul_comm]
      have h16 : (16 : ℤ) = 4 ^ 2 := by norm_num
      rw [h16, ← pow_mul]
    rw [hpow]
    ring
  have hcpos : 0 < (Polynomial.cyclotomic p ℤ).eval 4 :=
    Polynomial.cyclotomic_pos (by omega : 2 < p) 4
  have hmul :
      (Polynomial.cyclotomic p ℤ).eval 4 * (3 * (5 * (Polynomial.cyclotomic (p * 2) ℤ).eval 4)) =
        (Polynomial.cyclotomic p ℤ).eval 4 * (3 * ((4 : ℤ) ^ p + 1)) := by
    calc
      (Polynomial.cyclotomic p ℤ).eval 4 * (3 * (5 * (Polynomial.cyclotomic (p * 2) ℤ).eval 4))
          = ((Polynomial.cyclotomic (p * 2) ℤ).eval 4 * (Polynomial.cyclotomic p ℤ).eval 4) * 15 := by
            ring
      _ = (Polynomial.cyclotomic p ℤ).eval 16 * 15 := by rw [← he2]
      _ = (16 : ℤ) ^ p - 1 := hg16
      _ = ((4 : ℤ) ^ p - 1) * ((4 : ℤ) ^ p + 1) := h16_eq
      _ = ((Polynomial.cyclotomic p ℤ).eval 4 * 3) * ((4 : ℤ) ^ p + 1) := by rw [← hg4]
      _ = (Polynomial.cyclotomic p ℤ).eval 4 * (3 * ((4 : ℤ) ^ p + 1)) := by ring
  have hcancel := mul_left_cancel₀ (by positivity : (Polynomial.cyclotomic p ℤ).eval 4 ≠ 0) hmul
  have h4p : p * 2 * 2 = 4 * p := by ring
  rw [h4p] at he1
  have hpow2 : (4 : ℤ) ^ p = 2 ^ (2 * p) := by
    have h4 : (4 : ℤ) = 2 ^ 2 := by norm_num
    rw [h4, ← pow_mul]
  linarith

private lemma not_inA072226_four_mul_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ OMA.S_oeis_a250209.InA072226 (4 * p) := by
  intro h4p
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  rcases hp_odd with ⟨j, rfl⟩
  have hj2 : 2 ≤ j := by omega
  have h5z := five_mul_eval_cyclotomic_four_mul_prime hp hp5
  have hpos := eval_two_cyclotomic_pos (by omega : 1 ≤ 4 * (2 * j + 1))
  set Φ : ℕ := ((Polynomial.cyclotomic (4 * (2 * j + 1)) ℤ).eval 2).natAbs
  have hΦz : (Polynomial.cyclotomic (4 * (2 * j + 1)) ℤ).eval 2 = (Φ : ℤ) :=
    (Int.natAbs_of_nonneg hpos.le).symm
  have hΦ_prime : Φ.Prime := h4p.2
  set t : ℕ := 2 ^ j
  have ht4 : 4 ≤ t := by
    have : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj2
    simpa [t] using this
  let A : ℕ := 2 * t ^ 2 - 2 * t + 1
  let B : ℕ := 2 * t ^ 2 + 2 * t + 1
  have ht2 : 2 * t ≤ 2 * t ^ 2 := by nlinarith
  have hA25 : 25 ≤ A := by
    dsimp [A]
    have : 4 * t ≤ t ^ 2 := by nlinarith
    omega
  have hB41 : 41 ≤ B := by
    dsimp [B]
    nlinarith
  have haurif_z :
      (2 : ℤ) ^ (2 * (2 * j + 1)) + 1 = (A : ℤ) * (B : ℤ) := by
    have hAz : (A : ℤ) = 2 * (t : ℤ) ^ 2 - 2 * (t : ℤ) + 1 := by
      dsimp [A]
      rw [Nat.cast_sub ht2]
      push_cast
      ring
    have hBz : (B : ℤ) = 2 * (t : ℤ) ^ 2 + 2 * (t : ℤ) + 1 := by
      dsimp [B]
    have hpow : (2 : ℤ) ^ (2 * (2 * j + 1)) = 4 * (t : ℤ) ^ 4 := by
      have hexp : 2 * (2 * j + 1) = 2 + j * 4 := by ring
      rw [hexp, pow_add, pow_mul]
      dsimp [t]
    rw [hpow, hAz, hBz]
    ring
  have h5nat : 5 * Φ = A * B := by
    have hz : (5 * Φ : ℤ) = (A * B : ℤ) := by
      push_cast
      rw [← hΦz, h5z, haurif_z]
    exact_mod_cast hz
  have h5dvd : 5 ∣ A * B := ⟨Φ, h5nat.symm⟩
  rcases (by norm_num : Nat.Prime 5).dvd_mul.mp h5dvd with ⟨q, hAq⟩ | ⟨q, hBq⟩
  · have hΦ_eq : Φ = q * B := by
      rw [hAq] at h5nat
      have : 5 * Φ = 5 * (q * B) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have hq5 : 5 ≤ q := by omega
    rcases hΦ_prime.eq_one_or_self_of_dvd q ⟨B, hΦ_eq⟩ with h | h
    · omega
    · nlinarith
  · have hΦ_eq : Φ = A * q := by
      rw [hBq] at h5nat
      have : 5 * Φ = 5 * (A * q) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have hq8 : 8 ≤ q := by omega
    rcases hΦ_prime.eq_one_or_self_of_dvd A ⟨q, hΦ_eq⟩ with h | h
    · omega
    · nlinarith

private lemma a_four_mul_prime_ne_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    OMA.S_oeis_a250209.a (4 * p) ≠ 1 := by
  intro h1
  have hspec := a_spec (n := 4 * p) (by omega)
  rw [h1, one_mul] at hspec
  exact not_inA072226_four_mul_prime hp hp5 hspec

private lemma main_from_hyps
    (h1 : ∀ r : ℕ, 6 ≤ r → ∃ k : ℕ, 0 < k ∧ OMA.S_oeis_a250209.InA072226 (k * 2 ^ r))
    (h2 : ∀ r u : ℕ, 3 ≤ r → Odd u → 3 ≤ u → 25 ≤ 2 ^ r * u →
      ∃ k : ℕ, 0 < k ∧ OMA.S_oeis_a250209.InA072226 (k * (2 ^ r * u))) :
    type_of% @OMA.S_oeis_a250209.main := by
  intro n hn
  by_cases hn14 : n ≤ 14
  · exact pos_a_le_fourteen n hn hn14
  · obtain ⟨v, u, hu_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
    by_cases hu1 : u = 1
    · rw [hu1, mul_one]
      by_cases hv5 : v ≤ 5
      · have hdvd : 2 ^ v ∣ 32 := by
          have h32 : (32 : ℕ) = 2 ^ 5 := by norm_num
          rw [h32]
          exact Nat.pow_dvd_pow 2 hv5
        exact pos_a_of_dvd hdvd (pos_a_of_inA072226 inA072226_32)
      · rw [pos_a_iff]
        exact h1 v (by omega)
    · have hu3 : 3 ≤ u := by
        rcases hu_odd with ⟨j, rfl⟩
        omega
      set r : ℕ := max v 3
      have hr3 : 3 ≤ r := le_max_right v 3
      have hvr : v ≤ r := le_max_left v 3
      have hdvd : 2 ^ v * u ∣ 2 ^ r * u :=
        mul_dvd_mul_right (Nat.pow_dvd_pow 2 hvr) u
      by_cases h25 : 25 ≤ 2 ^ r * u
      · have hpos_ru : 0 < OMA.S_oeis_a250209.a (2 ^ r * u) :=
          (pos_a_iff (2 ^ r * u)).mpr (h2 r u hr3 hu_odd hu3 h25)
        exact pos_a_of_dvd hdvd hpos_ru
      · have h2r_ge : 8 ≤ 2 ^ r := by
          have : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr3
          norm_num at this
          exact this
        have hru_eq : 2 ^ r * u = 24 := by nlinarith
        rw [hru_eq] at hdvd
        exact pos_a_of_dvd hdvd (pos_a_of_inA072226 inA072226_24)

namespace OMA.R_oeis_a250209_R1

/-- Dyadic power-of-two regime beyond the fifth Fermat prime F_5 = 65537: every 2^r with r ≥ 6 has a positive multiple in A072226. -/
def H1 : Prop :=
  ∀ r : ℕ, 6 ≤ r → ∃ k : ℕ, 0 < k ∧ OMA.S_oeis_a250209.InA072226 (k * 2 ^ r)

/-- Aurifeuille-free 8-divisible odd-part regime: every 2^r * u ≥ 25 with r ≥ 3 and odd u ≥ 3 has a positive multiple in A072226. -/
def H2 : Prop :=
  ∀ r u : ℕ, 3 ≤ r → Odd u → 3 ≤ u → 25 ≤ 2 ^ r * u →
    ∃ k : ℕ, 0 < k ∧ OMA.S_oeis_a250209.InA072226 (k * (2 ^ r * u))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a250209.main :=
  main_from_hyps

private lemma necessity_of_hyps
    (hmain : type_of% @OMA.S_oeis_a250209.main) :
    H1 ∧ H2 := by
  have _h64 := @a_64_ne_one
  have _haurif := @a_four_mul_prime_ne_one
  refine ⟨?_, ?_⟩
  · intro r _
    exact (pos_a_iff (2 ^ r)).mp (hmain (2 ^ r) (by positivity))
  · intro r u _ _ hu3 _
    have hpos : 0 < 2 ^ r * u := Nat.mul_pos (by positivity) (by omega)
    exact (pos_a_iff (2 ^ r * u)).mp (hmain (2 ^ r * u) hpos)

end OMA.R_oeis_a250209_R1
