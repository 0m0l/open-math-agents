import OMAStatements.S_oeis_a339883

-- Reduction oeis-a339883.R3 of A339883: Values of Euler's totient phi for A050498.
-- Credit: @OreKouNeko
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a339883_R3

open OMA.S_oeis_a339883

/-- Every start of a 4-term step-6 constant-totient progression is even. -/
def H1 : Prop :=
  ∀ x : ℕ, IsStart x → 2 ∣ x

/-- Every even start of a 4-term step-6 constant-totient progression is divisible by 3. -/
def H2 : Prop :=
  ∀ x : ℕ, IsStart x → 2 ∣ x → 3 ∣ x

/-- No start `6 * m` with both `m` and `m + 4` non-prime extends to a 5th equal totient value. -/
def H3 : Prop :=
  ∀ m : ℕ, IsStart (6 * m) → ¬ m.Prime → ¬ (m + 4).Prime →
    Nat.totient (6 * m + 24) ≠ Nat.totient (6 * m)

lemma coprime_six_of_not_dvd {n : ℕ} (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    Nat.Coprime 6 n := by
  have hc2 : Nat.Coprime 2 n := (Nat.prime_two.coprime_iff_not_dvd).2 h2
  have hc3 : Nat.Coprime 3 n := (Nat.prime_three.coprime_iff_not_dvd).2 h3
  exact hc2.mul_left hc3

lemma totient_six_mul_le (k : ℕ) : Nat.totient (6 * k) ≤ 2 * k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · by_cases h2 : 2 ∣ k
      · rcases h2 with ⟨m, rfl⟩
        have hmul : 6 * (2 * m) = 2 * (6 * m) := by ring
        rw [hmul, Nat.totient_mul_of_prime_of_dvd Nat.prime_two ⟨3 * m, by ring⟩]
        have := ih m (by omega)
        omega
      · by_cases h3 : 3 ∣ k
        · rcases h3 with ⟨m, rfl⟩
          have hmul : 6 * (3 * m) = 3 * (6 * m) := by ring
          rw [hmul, Nat.totient_mul_of_prime_of_dvd Nat.prime_three ⟨2 * m, by ring⟩]
          have := ih m (by omega)
          omega
        · have hc : Nat.Coprime 6 k := coprime_six_of_not_dvd h2 h3
          rw [Nat.totient_mul hc]
          have h6 : Nat.totient 6 = 2 := by decide
          rw [h6]
          have hle := Nat.totient_le k
          omega

lemma totient_six_mul_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    Nat.totient (6 * p) = 2 * (p - 1) := by
  have h2 : ¬ 2 ∣ p := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd
    omega
  have h3 : ¬ 3 ∣ p := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 hd
    omega
  have hc : Nat.Coprime 6 p := coprime_six_of_not_dvd h2 h3
  rw [Nat.totient_mul hc, Nat.totient_prime hp]
  have h6 : Nat.totient 6 = 2 := by decide
  rw [h6]

lemma totient_add_24_ne_of_add_four_prime {m : ℕ} (hm : 1 ≤ m) (hp : (m + 4).Prime) :
    Nat.totient (6 * m + 24) ≠ Nat.totient (6 * m) := by
  have hmul : 6 * m + 24 = 6 * (m + 4) := by ring
  rw [hmul, totient_six_mul_prime hp (by omega)]
  have hle := totient_six_mul_le m
  omega

lemma totient_prime_mul_add_le {q : ℕ} (hq : q.Prime) (r : ℕ) :
    Nat.totient (q * r) + r ≤ q * r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · by_cases hqr : q ∣ r
      · rcases hqr with ⟨r', rfl⟩
        have hlt : r' < q * r' := by
          have := hq.two_le
          nlinarith
        have hstep := ih r' hlt
        rw [Nat.totient_mul_of_prime_of_dvd hq ⟨r', rfl⟩]
        nlinarith
      · have hc : Nat.Coprime q r := (hq.coprime_iff_not_dvd).2 hqr
        rw [Nat.totient_mul hc, Nat.totient_prime hq]
        have hle := Nat.totient_le r
        have hq1 : 1 ≤ q := hq.one_lt.le
        have hmul_le : (q - 1) * Nat.totient r ≤ (q - 1) * r := Nat.mul_le_mul_left _ hle
        have hsub : (q - 1) * r + r = q * r := by
          cases q with
          | zero => omega
          | succ q' => simp [Nat.succ_mul]
        omega

lemma totient_add_24_ne_of_six_mul_prime {p : ℕ} (hp : p.Prime) :
    Nat.totient (6 * p + 24) ≠ Nat.totient (6 * p) := by
  by_cases hp2 : p = 2
  · subst hp2; decide
  by_cases hp3 : p = 3
  · subst hp3; decide
  have hp5 : 5 ≤ p := by
    have h2le := hp.two_le
    by_contra hlt
    have hp4 : p = 4 := by omega
    subst hp4
    exact absurd hp (by decide)
  have h2p : ¬ 2 ∣ p := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd
    omega
  intro heq
  have hmul : 6 * p + 24 = 6 * (p + 4) := by ring
  rw [hmul, totient_six_mul_prime hp hp5] at heq
  set m := p + 4 with hm_def
  have h2m : ¬ 2 ∣ m := by
    intro ⟨k, hk⟩
    apply h2p
    exact ⟨k - 2, by omega⟩
  by_cases h3m : 3 ∣ m
  · have hmul2 : 6 * m = 2 * (3 * m) := by ring
    have h23m : ¬ 2 ∣ 3 * m := by
      intro hd
      rcases (Nat.prime_two.dvd_mul).1 hd with h | h
      · exact absurd h (by decide)
      · exact h2m h
    have hc2 : Nat.Coprime 2 (3 * m) := (Nat.prime_two.coprime_iff_not_dvd).2 h23m
    rw [hmul2, Nat.totient_mul hc2, Nat.totient_mul_of_prime_of_dvd Nat.prime_three h3m] at heq
    have ht2 : Nat.totient 2 = 1 := by decide
    rw [ht2, one_mul] at heq
    rcases h3m with ⟨k, hk⟩
    omega
  · have hc6 : Nat.Coprime 6 m := coprime_six_of_not_dvd h2m h3m
    rw [Nat.totient_mul hc6] at heq
    have ht6 : Nat.totient 6 = 2 := by decide
    rw [ht6] at heq
    have htm : Nat.totient m + 5 = m := by omega
    have hnotprime : ¬ m.Prime := by
      intro hmp
      rw [Nat.totient_prime hmp] at htm
      omega
    set q := m.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqm : q ∣ m := Nat.minFac_dvd m
    have hqsq : q * q ≤ m := by
      have hsq : q ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnotprime
      simpa [sq] using hsq
    have hq5 : 5 ≤ q := by
      have hq2 : q ≠ 2 := by
        intro h; rw [h] at hqm; exact h2m hqm
      have hq3 : q ≠ 3 := by
        intro h; rw [h] at hqm; exact h3m hqm
      have hq2le := hq.two_le
      by_contra hlt
      have hq4 : q = 4 := by omega
      rw [hq4] at hq
      exact absurd hq (by decide)
    rcases hqm with ⟨r, hr⟩
    have hqr : q ≤ r := by nlinarith
    have hbound := totient_prime_mul_add_le hq r
    rw [← hr] at hbound
    have hr5 : r = 5 := by omega
    have hq5' : q = 5 := by omega
    have hm25 : m = 25 := by rw [hr, hq5', hr5]
    have hp21 : p = 21 := by omega
    rw [hp21] at hp
    exact absurd hp (by decide)

lemma totient_dvd_24_of_isStart_of_six_dvd {x : ℕ} (hx : IsStart x) (h6 : 6 ∣ x) :
    24 ∣ Nat.totient x := by
  rcases hx with ⟨_, h6eq, h12eq, h18eq⟩
  rcases h6 with ⟨m, rfl⟩
  have h3 : 3 ∣ Nat.totient (6 * m) := by
    have ht9 : Nat.totient 9 = 6 := by decide
    have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · have hd : 9 ∣ 6 * m := ⟨2 * (m / 3), by omega⟩
      have htd := Nat.totient_dvd_of_dvd hd
      rw [ht9] at htd
      exact dvd_trans ⟨2, rfl⟩ htd
    · have hd : 9 ∣ 6 * m + 12 := ⟨2 * (m / 3) + 2, by omega⟩
      have htd := Nat.totient_dvd_of_dvd hd
      rw [ht9, h12eq] at htd
      exact dvd_trans ⟨2, rfl⟩ htd
    · have hd : 9 ∣ 6 * m + 6 := ⟨2 * (m / 3) + 2, by omega⟩
      have htd := Nat.totient_dvd_of_dvd hd
      rw [ht9, h6eq] at htd
      exact dvd_trans ⟨2, rfl⟩ htd
  have h8 : 8 ∣ Nat.totient (6 * m) := by
    have ht24 : Nat.totient 24 = 8 := by decide
    have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3'
    · have hd : 24 ∣ 6 * m := ⟨m / 4, by omega⟩
      have htd := Nat.totient_dvd_of_dvd hd
      rwa [ht24] at htd
    · have hd : 24 ∣ 6 * m + 18 := ⟨m / 4 + 1, by omega⟩
      have htd := Nat.totient_dvd_of_dvd hd
      rwa [ht24, h18eq] at htd
    · have hd : 24 ∣ 6 * m + 12 := ⟨m / 4 + 1, by omega⟩
      have htd := Nat.totient_dvd_of_dvd hd
      rwa [ht24, h12eq] at htd
    · have hd : 24 ∣ 6 * m + 6 := ⟨m / 4 + 1, by omega⟩
      have htd := Nat.totient_dvd_of_dvd hd
      rwa [ht24, h6eq] at htd
  have hc : Nat.Coprime 8 3 := by decide
  exact hc.mul_dvd_of_dvd_of_dvd h8 h3

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a339883.main := by
  intro h1 h2 h3
  have h6_all : ∀ x : ℕ, IsStart x → 6 ∣ x := by
    intro x hx
    have hx2 : 2 ∣ x := h1 x hx
    have hx3 : 3 ∣ x := h2 x hx hx2
    have hc : Nat.Coprime 2 3 := by decide
    exact hc.mul_dvd_of_dvd_of_dvd hx2 hx3
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases h6_all x hx with ⟨m, rfl⟩
    have hm1 : 1 ≤ m := by
      have := hx.1
      omega
    by_cases hmp : m.Prime
    · exact totient_add_24_ne_of_six_mul_prime hmp
    · by_cases hm4p : (m + 4).Prime
      · exact totient_add_24_ne_of_add_four_prime hm1 hm4p
      · exact h3 m hx hmp hm4p
  · intro x hx
    exact totient_dvd_24_of_isStart_of_six_dvd hx (h6_all x hx)

end OMA.R_oeis_a339883_R3
