import OMAStatements.S_oeis_a324385

/-!
# Prime gaps at highly composite numbers
The prime factors of a highly composite number form an initial segment. Its
preceding prime exceeds half the number when the number is composite. A
composite distance is therefore divisible by a prime exceeding every prime
factor of the highly composite number, and is at least the square of that prime.
-/
namespace OMA.R_oeis_a324385_R1
open OMA.S_oeis_a324385

private theorem divisor_count_of_prime_power {q e : ℕ} (hq : q.Prime) :
    (q ^ e).divisors.card = e + 1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hq]

/-- Prime factors of a highly composite number form an initial segment of the primes. -/
theorem smaller_prime_dvd {m p q : ℕ} (hm : IsHCN m) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hqd : q ∣ m) : p ∣ m := by
  by_contra hpd
  have hm0 : m ≠ 0 := by have := hm.1; omega
  let e := m.factorization q
  let c := ordCompl[q] m
  have hc : 0 < c := Nat.ordCompl_pos q hm0
  have hme : m = q ^ e * c := (Nat.ordProj_mul_ordCompl_eq_self m q).symm
  have hqcop : (q ^ e).Coprime c := (Nat.coprime_ordCompl hq hm0).pow_left _
  have hpcop : (p ^ e).Coprime c :=
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr (fun h => hpd (h.trans (Nat.ordCompl_dvd m q)))).pow_left _
  have he_pos : 0 < e := (hq.dvd_iff_one_le_factorization hm0).mp hqd
  have hp_pow : p ^ e < q ^ e := Nat.pow_lt_pow_left hpq he_pos.ne'
  have hless : p ^ e * c < m := hme ▸ (Nat.mul_lt_mul_of_pos_right hp_pow hc)
  have hge : 1 ≤ p ^ e * c := Nat.mul_pos (pow_pos hp.pos _) hc
  have hcount : (p ^ e * c).divisors.card = m.divisors.card := by
    conv_rhs => rw [hme]
    rw [hpcop.card_divisors_mul, hqcop.card_divisors_mul,
      divisor_count_of_prime_power hp, divisor_count_of_prime_power hq]
  exact (ne_of_lt (hm.2 _ hge hless)) hcount

private theorem prime_candidates_bounded (m : ℕ) : BddAbove {p : ℕ | p.Prime ∧ p ≤ m} :=
  ⟨m, fun _ h => h.2⟩

private theorem prev_prime_prime_and_le {m : ℕ} (hm : 2 ≤ m) :
    (prevPrime m).Prime ∧ prevPrime m ≤ m := by
  exact (show Set.Nonempty {p : ℕ | p.Prime ∧ p ≤ m} from ⟨2, Nat.prime_two, hm⟩).csSup_mem
    (Set.finite_le_nat _ |>.subset fun _ h => h.2)

private theorem le_prev_prime {m p : ℕ} (hp : p.Prime) (hle : p ≤ m) : p ≤ prevPrime m :=
  le_csSup (prime_candidates_bounded m) ⟨hp, hle⟩

/-- The preceding-prime distance is coprime to every composite input. -/
theorem coprime_gap_of_composite {m : ℕ} (hm : 2 ≤ m) (hnp : ¬ m.Prime) :
    m.Coprime (m - prevPrime m) := by
  have hh : m / 2 ≠ 0 := by omega
  obtain ⟨p, hp, hhalf, hbound⟩ := Nat.bertrand (m / 2) hh
  have hbig : m / 2 < prevPrime m := hhalf.trans_le (le_prev_prime hp (by omega))
  obtain ⟨hprev, hle⟩ := prev_prime_prime_and_le hm
  have hndvd : ¬ prevPrime m ∣ m := by
    rintro ⟨k, hk⟩
    have hk2 : 2 ≤ k := by
      by_contra! hn
      rcases (show k = 0 ∨ k = 1 by omega) with h | h
      · rw [h, mul_zero] at hk
        omega
      · rw [h, mul_one] at hk
        exact hnp (hk ▸ hprev)
    have hd := Nat.mul_le_mul_left (prevPrime m) hk2
    omega
  have hc : (prevPrime m).Coprime m := (hprev.coprime_iff_not_dvd).mpr hndvd
  rwa [Nat.coprime_comm, ← Nat.coprime_self_sub_right hle] at hc

/-- A composite gap must be at least the square of a prime larger than every prime factor. -/
theorem composite_gap_lower_bound {m : ℕ} (hm : IsHCN m) (hm2 : 2 ≤ m)
    (hgap : 1 < m - prevPrime m) (hnprime : ¬ (m - prevPrime m).Prime) :
    ∃ r : ℕ, r.Prime ∧ r ∣ m - prevPrime m ∧ r ^ 2 ≤ m - prevPrime m ∧
      (∀ p : ℕ, p.Prime → p ∣ m → p < r) := by
  let gap := m - prevPrime m
  have hmnp : ¬ m.Prime := by
    intro hp
    have he := le_prev_prime hp (le_refl m)
    omega
  have hc := coprime_gap_of_composite hm2 hmnp
  let r := gap.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega : gap ≠ 1)
  have hrd : r ∣ gap := Nat.minFac_dvd gap
  have hrlt : r < gap := (Nat.not_prime_iff_minFac_lt (by omega : 2 ≤ gap)).mp hnprime
  have hsquare : r ^ 2 ≤ gap := by
    obtain ⟨k, hk⟩ := hrd
    have hk1 : k ≠ 1 := by intro he; simp [he] at hk; omega
    have hkgap : k ∣ gap := ⟨r, hk.trans (Nat.mul_comm _ _)⟩
    have hbound := (Nat.le_minFac' (m := r) (n := gap)).mp (Or.inr (le_refl r))
      k (by by_contra! hkt; interval_cases k <;> simp_all) hkgap
    rw [pow_two, hk]
    exact Nat.mul_le_mul_left r hbound
  refine ⟨r, hr, hrd, hsquare, ?_⟩
  intro p hp hpd
  by_contra! hpr
  have hrdm : r ∣ m := by
    rcases lt_or_eq_of_le hpr with hrp | hrp
    · exact smaller_prime_dvd hm hr hp hrp hpd
    · simpa only [hrp] using hpd
  exact hr.ne_one (Nat.eq_one_of_dvd_coprimes hc hrdm hrd)

/-- Exclude composite prime-power gaps whose base exceeds every prime factor of the input. -/
def H1 : Prop := ∀ m r : ℕ, IsHCN m → 2 ≤ m → r.Prime →
  r ∣ m - prevPrime m → r ^ 2 ≤ m - prevPrime m →
  (∀ p : ℕ, p.Prime → p ∣ m → p < r) → IsPrimePow (m - prevPrime m) → False

/-- Exclude mixed-prime gaps with a squared lower bound from the least prime factor. -/
def H2 : Prop := ∀ m r : ℕ, IsHCN m → 2 ≤ m → r.Prime →
  r ∣ m - prevPrime m → r ^ 2 ≤ m - prevPrime m →
  (∀ p : ℕ, p.Prime → p ∣ m → p < r) → ¬ IsPrimePow (m - prevPrime m) → False

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a324385.main := by
  intro primePower mixed m hm hm2
  by_cases hle : m - prevPrime m ≤ 1
  · exact Or.inl hle
  right
  by_contra hn
  obtain ⟨r, hp, hd, hs, hlarge⟩ := composite_gap_lower_bound hm hm2 (by omega) hn
  by_cases hpow : IsPrimePow (m - prevPrime m)
  · exact primePower m r hm hm2 hp hd hs hlarge hpow
  · exact mixed m r hm hm2 hp hd hs hlarge hpow

end OMA.R_oeis_a324385_R1
