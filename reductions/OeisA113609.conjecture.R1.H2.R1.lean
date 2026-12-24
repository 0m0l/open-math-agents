import OMAReductions.R_OeisA113609_conjecture_R1

/-!
Reduction of OeisA113609.conjecture.R1.H2 to three prime-exponent problems.
Credit: @HLenu

Extract a prime divisor of each exponent, absorbing the other factors
into the bases. The new lower base need only be a prime power. The new
upper base is a multiple of the original one, so its prime-power property
descends. A gap of two excludes equal exponents. Modulo eight distinguishes
the two square cases from the case of distinct odd prime exponents.
-/

namespace OMA.R_OeisA113609_conjecture_R1_H2_R1

private theorem prime_exponent (z n : ℕ) (hn : 2 ≤ n) :
    ∃ r t : ℕ, r.Prime ∧ 0 < t ∧ z ^ n = (z ^ t) ^ r := by
  obtain ⟨r, hr, t, ht⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have ht0 : t ≠ 0 := by
    intro he
    rw [he, Nat.mul_zero] at ht
    omega
  exact ⟨r, t, hr, Nat.pos_of_ne_zero ht0, by rw [← Nat.pow_mul, Nat.mul_comm t, ← ht]⟩

private theorem no_gap {x y d : Nat} (hx : 0 < x) (hd : 2 ≤ d)
    (gap : x ^ d + 2 = y ^ d) : False := by
  have hxy : x < y := by
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.pow_le_pow_left h d
    omega
  match d with
  | 0 | 1 => omega
  | n + 2 =>
    have h := Nat.pow_lt_pow_left hxy (n := n + 1) (by omega)
    have hmul := Nat.mul_le_mul (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt hxy)
    rw [Nat.succ_mul, Nat.mul_succ] at hmul
    rw [Nat.pow_succ, Nat.pow_succ y] at gap
    have : x ≤ x ^ (n + 1) := Nat.le_self_pow (by omega) x
    omega

private theorem power_parity (a n : Nat) (hn : 2 ≤ n) :
    (a % 2 = 0 ∧ a ^ n % 4 = 0) ∨ (a % 2 = 1 ∧ a ^ n % 2 = 1) := by
  by_cases ha : a % 2 = 0
  · left
    refine ⟨ha, Nat.dvd_iff_mod_eq_zero.mp ?_⟩
    apply Nat.dvd_trans _ (Nat.pow_dvd_pow a hn)
    rw [Nat.pow_two]
    exact Nat.mul_dvd_mul (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero ha)
  · have h : a % 2 = 1 := by omega
    right
    refine ⟨h, ?_⟩
    rw [Nat.pow_mod, h, Nat.one_pow]

private theorem base_filter {p b k l : Nat} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (gap : p ^ k + 2 = b ^ l) :
    p % 2 = 1 ∧ b % 2 = 1 ∧ Nat.Coprime p b := by
  have parity : p % 2 = 1 ∧ b % 2 = 1 := by
    rcases power_parity p k hk with h|h <;>
      rcases power_parity b l hl with h'|h' <;> omega
  refine ⟨parity.1, parity.2, ?_⟩
  have h1 : p.gcd b ∣ p ^ k := by
    apply Nat.dvd_trans _ (Nat.pow_dvd_pow p (show 1 ≤ k by omega))
    rw [Nat.pow_one]
    exact Nat.gcd_dvd_left p b
  have h2 : p.gcd b ∣ b ^ l := by
    apply Nat.dvd_trans _ (Nat.pow_dvd_pow b (show 1 ≤ l by omega))
    rw [Nat.pow_one]
    exact Nat.gcd_dvd_right p b
  rw [← gap] at h2
  have h3 := Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_iff_right h1).mpr h2)
  have h4 := Nat.gcd_pos_of_pos_left b (show 0 < p by omega)
  have h5 : p.gcd b ≠ 2 := by
    intro he
    have hd := Nat.gcd_dvd_left p b
    rw [he, Nat.dvd_iff_mod_eq_zero] at hd
    omega
  change p.gcd b = 1
  omega

private theorem odd_square {a : Nat} (h : a % 2 = 1) : a ^ 2 % 8 = 1 := by
  rw [Nat.pow_mod]
  have hr : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  rcases hr with hr|hr|hr|hr <;> rw [hr]

private theorem odd_power {a n : Nat} (h : a % 2 = 1) (hn : n % 2 = 1) :
    a ^ n % 8 = a % 8 := by
  conv => lhs; rw [show n = 2 * (n / 2) + 1 by omega, Nat.pow_succ, Nat.pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod (a ^ 2), odd_square h, Nat.one_pow]
  omega

/-- The left square case of the Lebesgue–Nagell equation.
    Compare Le and Soydan, arXiv:2001.09617, equation (3.10) with D = 2 and m = 1. -/
def H1 : Prop :=
  ∀ x y s : ℕ, 2 ≤ y → s.Prime → s % 2 = 1 → y % 8 = 3 →
    1000000 ≤ x ^ 2 → x ^ 2 + 2 = y ^ s → False

/-- The upper power is a square. Here x is already a prime power. -/
def H2 : Prop :=
  ∀ x y r : ℕ, IsPrimePow x → 2 ≤ y → r.Prime → r % 2 = 1 →
    x % 8 = 7 → y % 2 = 1 → Nat.Coprime x y →
    1000000 ≤ x ^ r → x ^ r + 2 = y ^ 2 → IsPrimePow y

/-- Both exponents are odd primes and the bases are odd and coprime. -/
def H3 : Prop :=
  ∀ x y r s : ℕ, IsPrimePow x → 2 ≤ y → r.Prime → s.Prime → r ≠ s →
    r % 2 = 1 → s % 2 = 1 → x % 2 = 1 → y % 2 = 1 →
    y % 8 = (x + 2) % 8 → Nat.Coprime x y →
    1000000 ≤ x ^ r → x ^ r + 2 = y ^ s → IsPrimePow y

theorem main : H1 → H2 → H3 → OMA.R_OeisA113609_conjecture_R1.H2 := by
  intro leftSq rightSq oddPair p b k l hp hb hk hl large gap
  obtain ⟨r, u, hr, hu, hleft⟩ := prime_exponent p k hk
  obtain ⟨s, v, hs, hv, hright⟩ := prime_exponent b l hl
  rw [hleft] at large gap
  rw [hright] at gap
  have hx : IsPrimePow (p ^ u) := hp.isPrimePow.pow (Nat.ne_of_gt hu)
  have hy : 2 ≤ b ^ v := Nat.le_trans hb (Nat.le_self_pow (Nat.ne_of_gt hv) b)
  have hd : b ∣ b ^ v := by
    simpa only [Nat.pow_one] using Nat.pow_dvd_pow b (show 1 ≤ v from hv)
  suffices h : IsPrimePow (b ^ v) from h.dvd hd (by omega)
  obtain ⟨ox, oy, cop⟩ := base_filter hr.two_le hs.two_le gap
  have ne : r ≠ s := by
    intro he
    rw [← he] at gap
    exact no_gap (by omega) hr.two_le gap
  rcases hr.eq_two_or_odd with er | orr
  · subst r
    have os := hs.eq_two_or_odd.resolve_left (Ne.symm ne)
    have hxs := odd_square ox
    have hys := odd_power oy os
    exact (leftSq _ _ s hy hs os (by omega) large gap).elim
  · have hxr := odd_power ox orr
    rcases hs.eq_two_or_odd with es | os
    · subst s
      have hys := odd_square oy
      exact rightSq _ _ r hx hy hr orr (by omega) oy cop large gap
    · have hys := odd_power oy os
      exact oddPair _ _ r s hx hy hr hs ne orr os ox oy (by omega) cop large gap

end OMA.R_OeisA113609_conjecture_R1_H2_R1
