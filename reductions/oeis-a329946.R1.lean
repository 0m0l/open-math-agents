import OMAStatements.S_oeis_a329946

-- Reduction oeis-a329946.R1 of A329946 (primes not of the form u(u+1)/2 - v(v-3)/2, u >= v >= 1).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- What is proved here, with no gaps: the factorisation
--     u(u+1) - v(v-3) - 2 = (u - v + 2)(u + v - 1),
-- whose two factors have odd sum 2u + 1, shows that a prime p is reachable exactly when
-- 2(p - 1) = a * b with a + b odd and 2 <= a <= b, i.e. exactly when p - 1 has an odd divisor
-- greater than 1. So the primes in the formalised sequence are exactly the primes p >= 3 with
-- p - 1 a power of two (the Fermat primes 3, 5, 17, 257, 65537, ...), see `unreachable_iff`,
-- and the target is equivalent to the infinitude of primes of the form 2^k + 1, see `main_iff`.
-- What is left: H1 (Proth's test with base 3 for 2^k + 1, a known theorem) and
-- H2 (infinitely many k pass that test; this is the open core, equivalent to the
-- infinitude of Fermat primes).

namespace OMA.R_oeis_a329946_R1

/-- Proth's test with base 3 for numbers 2^k + 1 (known; Mathlib has the case k = 2^n). -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → (3 : ZMod (2 ^ k + 1)) ^ (2 ^ (k - 1)) = -1 → (2 ^ k + 1).Prime

/-- Infinitely many k pass the base-3 test for 2^k + 1. -/
def H2 : Prop :=
  Set.Infinite {k : ℕ | 1 ≤ k ∧ (3 : ZMod (2 ^ k + 1)) ^ (2 ^ (k - 1)) = -1}

/-- The factorisation: `2p = u(u+1) - v(v-3)` iff `2(p-1) = (u-v+2)(u+v-1)`, read in ℕ. -/
theorem factor_of_reach {p u v : ℕ} (hv : 1 ≤ v) (hvu : v ≤ u)
    (h : 2 * (p : ℤ) = (u : ℤ) * ((u : ℤ) + 1) - (v : ℤ) * ((v : ℤ) - 3)) :
    (u - v + 2) * (u + v - 1) + 2 = 2 * p := by
  have h1 : ((u - v + 2 : ℕ) : ℤ) = (u : ℤ) - v + 2 := by push_cast [Nat.cast_sub hvu]; ring
  have h2 : ((u + v - 1 : ℕ) : ℤ) = (u : ℤ) + v - 1 := by
    have : 1 ≤ u + v := by omega
    push_cast [Nat.cast_sub this]; ring
  have : (((u - v + 2) * (u + v - 1) + 2 : ℕ) : ℤ) = ((2 * p : ℕ) : ℤ) := by
    push_cast [h1, h2] at *
    rw [h]; ring
  exact_mod_cast this

/-- A prime `p ≥ 3` with `p - 1` a power of two is not reachable. -/
theorem not_reachable_of_pow {p k : ℕ} (hp : 3 ≤ p) (hk : p = 2 ^ k + 1) : ¬ OMA.S_oeis_a329946.Reachable p := by
  rintro ⟨u, v, hv, hvu, h⟩
  have hf := factor_of_reach hv hvu h
  set a := u - v + 2 with ha
  set b := u + v - 1 with hb
  have hab : a * b = 2 ^ (k + 1) := by rw [pow_succ]; subst hk; omega
  have hpar : a + b = 2 * u + 1 := by omega
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro b hab)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left a hab)
  have ha2 : 2 ≤ a := by omega
  -- b must be odd, hence b = 1
  have hj0 : j = 0 := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · exact h0
    · exfalso
      have hi0 : 0 < i := by
        rcases Nat.eq_zero_or_pos i with h1 | h1
        · rw [h1] at hi; omega
        · exact h1
      have e1 : 2 ∣ a := hi ▸ dvd_pow_self 2 hi0.ne'
      have e2 : 2 ∣ b := hj ▸ dvd_pow_self 2 h0.ne'
      omega
  rw [hj0, pow_zero] at hj
  -- b = 1 forces u = v = 1, a = 2, so 2^(k+1) = 2 and p = 2
  have : u = 1 ∧ v = 1 := by omega
  obtain ⟨rfl, rfl⟩ := this
  have : 2 ^ (k + 1) = 2 := by rw [← hab, hj]; simp [ha]
  have hk0 : k = 0 := by
    have := Nat.pow_right_injective (le_refl 2) (show 2 ^ (k + 1) = 2 ^ 1 by simpa using this)
    omega
  subst hk0; subst hk; norm_num at hp

/-- A factorisation `2(p-1) = a * b` with `a + b` odd and `2 ≤ a ≤ b` makes `p` reachable. -/
theorem reachable_of_factor {p a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hodd : Odd (a + b))
    (hprod : a * b + 2 = 2 * p) : OMA.S_oeis_a329946.Reachable p := by
  obtain ⟨u, hu⟩ := hodd
  refine ⟨u, u + 2 - a, by omega, by omega, ?_⟩
  have hb : (b : ℤ) = 2 * u + 1 - a := by omega
  have hv : ((u + 2 - a : ℕ) : ℤ) = (u : ℤ) + 2 - a := by
    have : a ≤ u + 2 := by omega
    push_cast [Nat.cast_sub this]; ring
  have hp : (2 * p : ℤ) = a * b + 2 := by exact_mod_cast hprod.symm
  rw [hv, hp, hb]; ring

/-- A prime that is not reachable has `p - 1` a power of two. -/
theorem pow_of_not_reachable {p : ℕ} (hp : p.Prime) (h : ¬ OMA.S_oeis_a329946.Reachable p) :
    ∃ k : ℕ, p = 2 ^ k + 1 := by
  have hp2 := hp.two_le
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (n := p - 1) (by omega)
  by_cases hm1 : m = 1
  · exact ⟨k, by subst hm1; omega⟩
  · exfalso
    have hm3 : 3 ≤ m := by obtain ⟨r, rfl⟩ := hm; omega
    have hpos : 0 < 2 ^ (k + 1) := by positivity
    have hev : Even (2 ^ (k + 1)) := (Nat.even_pow.2 ⟨even_two, by omega⟩)
    have hp' : p = 2 ^ k * m + 1 := by omega
    have hprod : 2 ^ (k + 1) * m + 2 = 2 * p := by rw [hp', pow_succ]; ring
    rcases le_total (2 ^ (k + 1)) m with hle | hle
    · exact h (reachable_of_factor (a := 2 ^ (k + 1)) (b := m)
        (by have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega); simpa using this)
        hle (hev.add_odd hm) hprod)
    · exact h (reachable_of_factor (a := m) (b := 2 ^ (k + 1)) (by omega) hle
        (hm.add_even hev) (by rw [mul_comm]; exact hprod))

/-- Exact description of the sequence as formalised: the unreachable primes are the primes
`p ≥ 3` with `p - 1` a power of two, i.e. the Fermat primes. -/
theorem unreachable_iff (p : ℕ) :
    (p.Prime ∧ ¬ OMA.S_oeis_a329946.Reachable p) ↔ (p.Prime ∧ 3 ≤ p ∧ ∃ k : ℕ, p = 2 ^ k + 1) := by
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, ?_, pow_of_not_reachable hp h⟩
    by_contra h3
    have : p = 2 := by have := hp.two_le; omega
    subst this
    exact h ⟨1, 1, le_refl _, le_refl _, by norm_num⟩
  · rintro ⟨hp, h3, k, hk⟩
    exact ⟨hp, not_reachable_of_pow h3 hk⟩

/-- The formalised A329946 conjecture is equivalent to the infinitude of primes `2^k + 1`. -/
theorem main_iff :
    Set.Infinite {p : ℕ | p.Prime ∧ ¬ OMA.S_oeis_a329946.Reachable p} ↔
      Set.Infinite {p : ℕ | p.Prime ∧ ∃ k : ℕ, p = 2 ^ k + 1} := by
  have hS : {p : ℕ | p.Prime ∧ ¬ OMA.S_oeis_a329946.Reachable p} = {p : ℕ | p.Prime ∧ ∃ k : ℕ, p = 2 ^ k + 1} \ {2} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, unreachable_iff]
    constructor
    · rintro ⟨hp, h3, hk⟩; exact ⟨⟨hp, hk⟩, by omega⟩
    · rintro ⟨⟨hp, hk⟩, h2⟩; exact ⟨hp, by have := hp.two_le; omega, hk⟩
  rw [hS]
  exact ⟨fun h => h.mono Set.sdiff_subset, fun h => h.sdiff (Set.finite_singleton 2)⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329946.main := by
  intro h1 h2
  show Set.Infinite {p : ℕ | p.Prime ∧ ¬ OMA.S_oeis_a329946.Reachable p}
  rw [main_iff]
  have hinj : Set.InjOn (fun k : ℕ => 2 ^ k + 1)
      {k : ℕ | 1 ≤ k ∧ (3 : ZMod (2 ^ k + 1)) ^ (2 ^ (k - 1)) = -1} := by
    intro x _ y _ hxy
    exact Nat.pow_right_injective (le_refl 2) (by simpa using hxy)
  refine (h2.image hinj).mono ?_
  rintro p ⟨k, ⟨hk1, hk⟩, rfl⟩
  exact ⟨h1 k hk1 hk, k, rfl⟩

end OMA.R_oeis_a329946_R1
