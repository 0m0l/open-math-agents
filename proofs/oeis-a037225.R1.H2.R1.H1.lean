import OMAReductions.R_oeis_a037225_R1_H2_R1

-- Step oeis-a037225.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a037225.R1.H2.R1
-- Credit: @sonyafarmer54-art
-- H1 := ∀ n : ℕ, ¬ (∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ 2 * n + 1) → (∃ d : ℕ, d ∣ 2 * n + 1 ∧ 1 < d ∧ d < 2 * n + 1) → (2 * n + 1).primeFactors.card ≤ 3 → ¬ (2 * n + 1).totient ∣ 2 * n

/-- Two odd primes: `(p - 1) (q - 1)` does not divide `p q - 1`. -/
theorem OMA.a037225_two (p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpq : p < q) :
    ¬ (p - 1) * (q - 1) ∣ p * q - 1 := by
  intro h
  have h2 := hp.two_le
  obtain ⟨x, rfl⟩ : ∃ x, p = x + 3 := ⟨p - 3, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, q = y + 4 := ⟨q - 4, by omega⟩
  have e1 : (x + 3 - 1) * (y + 4 - 1) = (x + 2) * (y + 3) := by
    have a1 : x + 3 - 1 = x + 2 := by omega
    have a2 : y + 4 - 1 = y + 3 := by omega
    rw [a1, a2]
  have e2 : (x + 3) * (y + 4) - 1 = (x + 2) * (y + 3) + ((x + 2) + (y + 3)) := by
    have e : (x + 3) * (y + 4) = (x + 2) * (y + 3) + ((x + 2) + (y + 3)) + 1 := by ring
    omega
  rw [e1, e2] at h
  have h' := (Nat.dvd_add_right (dvd_refl _)).1 h
  have hle := Nat.le_of_dvd (by omega) h'
  linarith [Nat.zero_le (x * y)]

/-- The arithmetic core for three primes `2x + 1 < 2y + 1 < 2z + 1`: the quotient is forced
to be `1`, and then `(x, y, z) = (1, 2, 7)`. -/
theorem OMA.a037225_arith (x y z : ℕ) (hx : 1 ≤ x) (hy : x + 1 ≤ y) (hz : y + 1 ≤ z)
    (h : 8 * (x * y * z) ∣ 4 * (x * y + y * z + z * x) + 2 * (x + y + z)) :
    x = 1 ∧ y = 2 ∧ z = 7 := by
  have hP : 0 < x * y * z := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have yz6 : 2 * 3 ≤ y * z := Nat.mul_le_mul (show 2 ≤ y by omega) (show 3 ≤ z by omega)
  have xz3 : 1 * 3 ≤ x * z := Nat.mul_le_mul hx (show 3 ≤ z by omega)
  have xy2 : 1 * 2 ≤ x * y := Nat.mul_le_mul hx (show 2 ≤ y by omega)
  have b1 : x * y * 3 ≤ x * y * z := Nat.mul_le_mul_left (x * y) (show 3 ≤ z by omega)
  have b2 : 1 * (y * z) ≤ x * (y * z) := Nat.mul_le_mul_right (y * z) hx
  have b3 : 2 * (z * x) ≤ y * (z * x) := Nat.mul_le_mul_right (z * x) (show 2 ≤ y by omega)
  have b4 : x * (2 * 3) ≤ x * (y * z) := Nat.mul_le_mul_left x yz6
  have b5 : y * (1 * 3) ≤ y * (x * z) := Nat.mul_le_mul_left y xz3
  have b6 : z * (1 * 2) ≤ z * (x * y) := Nat.mul_le_mul_left z xy2
  have hS : 4 * (x * y + y * z + z * x) + 2 * (x + y + z) = 8 * (x * y * z) :=
    Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by linarith)
  rcases Nat.lt_or_ge x 2 with hx1 | hx2
  · obtain rfl : x = 1 := by omega
    have hE : 2 * (y * z) = 3 * y + 3 * z + 1 := by linarith
    rcases Nat.lt_or_ge y 3 with hy2 | hy3
    · obtain rfl : y = 2 := by omega
      exact ⟨rfl, rfl, by omega⟩
    · have := Nat.mul_le_mul_right z hy3
      omega
  · exfalso
    have yz12 : 3 * 4 ≤ y * z := Nat.mul_le_mul (show 3 ≤ y by omega) (show 4 ≤ z by omega)
    have xz8 : 2 * 4 ≤ x * z := Nat.mul_le_mul hx2 (show 4 ≤ z by omega)
    have xy6 : 2 * 3 ≤ x * y := Nat.mul_le_mul hx2 (show 3 ≤ y by omega)
    have c1 : x * y * 4 ≤ x * y * z := Nat.mul_le_mul_left (x * y) (show 4 ≤ z by omega)
    have c2 : 2 * (y * z) ≤ x * (y * z) := Nat.mul_le_mul_right (y * z) hx2
    have c3 : 3 * (z * x) ≤ y * (z * x) := Nat.mul_le_mul_right (z * x) (show 3 ≤ y by omega)
    have c4 : x * (3 * 4) ≤ x * (y * z) := Nat.mul_le_mul_left x yz12
    have c5 : y * (2 * 4) ≤ y * (x * z) := Nat.mul_le_mul_left y xz8
    have c6 : z * (2 * 3) ≤ z * (x * y) := Nat.mul_le_mul_left z xy6
    linarith

/-- Three odd primes `p < q < r`: `(p - 1) (q - 1) (r - 1)` does not divide `p q r - 1`.
With `p = 2x + 1`, `q = 2y + 1`, `r = 2z + 1` the quotient would have to be `1`, which forces
`(x, y, z) = (1, 2, 7)` and `r = 15`. -/
theorem OMA.a037225_three (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : p ≠ 2) (hpq : p < q) (hqr : q < r) :
    ¬ (p - 1) * (q - 1) * (r - 1) ∣ p * q * r - 1 := by
  intro h
  have h2 := hp.two_le
  have hpo : p % 2 = 1 := by rcases hp.eq_two_or_odd with h' | h' <;> omega
  have hqo : q % 2 = 1 := by rcases hq.eq_two_or_odd with h' | h' <;> omega
  have hro : r % 2 = 1 := by rcases hr.eq_two_or_odd with h' | h' <;> omega
  obtain ⟨x, rfl⟩ : ∃ x, p = 2 * x + 1 := ⟨p / 2, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, q = 2 * y + 1 := ⟨q / 2, by omega⟩
  obtain ⟨z, rfl⟩ : ∃ z, r = 2 * z + 1 := ⟨r / 2, by omega⟩
  have e1 : (2 * x + 1 - 1) * (2 * y + 1 - 1) * (2 * z + 1 - 1) = 8 * (x * y * z) := by
    simp only [Nat.add_sub_cancel]
    ring
  have e2 : (2 * x + 1) * (2 * y + 1) * (2 * z + 1) - 1 =
      8 * (x * y * z) + (4 * (x * y + y * z + z * x) + 2 * (x + y + z)) := by
    have e : (2 * x + 1) * (2 * y + 1) * (2 * z + 1) =
        8 * (x * y * z) + (4 * (x * y + y * z + z * x) + 2 * (x + y + z)) + 1 := by ring
    omega
  rw [e1, e2] at h
  have h' := (Nat.dvd_add_right (dvd_refl _)).1 h
  obtain ⟨rfl, rfl, rfl⟩ := OMA.a037225_arith x y z (by omega) (by omega) (by omega) h'
  norm_num at hr

/-- Lehmer's small cases: an odd squarefree composite `n ≥ 3` with at most three prime
factors has `φ(n) ∤ n - 1`. -/
theorem OMA.a037225_core (n : ℕ) (hn : 3 ≤ n) (ho : Odd n) (hnp : ¬ n.Prime)
    (hsq : Squarefree n) (hc : n.primeFactors.card ≤ 3) : ¬ Nat.totient n ∣ n - 1 := by
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  have hpr : ∀ p ∈ n.primeFactors, p.Prime ∧ p ≠ 2 := by
    intro p hp
    refine ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩
    rintro rfl
    have h2 : 2 ∣ n := Nat.dvd_of_mem_primeFactors hp
    rcases ho with ⟨k, hk⟩
    omega
  have hcases : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨
      n.primeFactors.card = 2 ∨ n.primeFactors.card = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · rw [Finset.card_eq_zero] at h0
    rw [h0, Finset.prod_empty] at hprod
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h1
    have hmem : p ∈ n.primeFactors := by rw [hp]; exact Finset.mem_singleton_self p
    rw [hp, Finset.prod_singleton] at hprod
    exact absurd (hprod ▸ (hpr p hmem).1) hnp
  · obtain ⟨p, q, hpq, hs⟩ := Finset.card_eq_two.1 h2
    have hp := hpr p (by rw [hs]; simp)
    have hq := hpr q (by rw [hs]; simp)
    rw [hs, Finset.prod_pair hpq] at hprod
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp.1 hq.1).2 hpq
    have htot : Nat.totient n = (p - 1) * (q - 1) := by
      rw [← hprod, Nat.totient_mul hcop, Nat.totient_prime hp.1, Nat.totient_prime hq.1]
    rw [htot, ← hprod]
    rcases lt_or_gt_of_ne hpq with hlt | hlt
    · exact OMA.a037225_two p q hp.1 hp.2 hlt
    · intro h
      apply OMA.a037225_two q p hq.1 hq.2 hlt
      rwa [mul_comm (q - 1), mul_comm q]
  · obtain ⟨p, q, r, hpq, hpr', hqr, hs⟩ := Finset.card_eq_three.1 h3
    have hp := hpr p (by rw [hs]; simp)
    have hq := hpr q (by rw [hs]; simp)
    have hr := hpr r (by rw [hs]; simp)
    rw [hs, Finset.prod_insert (by simp [hpq, hpr']), Finset.prod_pair hqr] at hprod
    have cpq : Nat.Coprime p q := (Nat.coprime_primes hp.1 hq.1).2 hpq
    have cpr : Nat.Coprime p r := (Nat.coprime_primes hp.1 hr.1).2 hpr'
    have cqr : Nat.Coprime q r := (Nat.coprime_primes hq.1 hr.1).2 hqr
    have htot : Nat.totient n = (p - 1) * ((q - 1) * (r - 1)) := by
      rw [← hprod, Nat.totient_mul (Nat.Coprime.mul_right cpq cpr), Nat.totient_mul cqr,
        Nat.totient_prime hp.1, Nat.totient_prime hq.1, Nat.totient_prime hr.1]
    have key : ∀ a b c : ℕ, a.Prime ∧ a ≠ 2 → b.Prime ∧ b ≠ 2 → c.Prime ∧ c ≠ 2 → a < b → b < c →
        n = a * b * c → Nat.totient n = (a - 1) * (b - 1) * (c - 1) →
        ¬ Nat.totient n ∣ n - 1 := by
      intro a b c ha hb hc' hab hbc hN hT
      rw [hT, hN]
      exact OMA.a037225_three a b c ha.1 hb.1 hc'.1 ha.2 hab hbc
    rcases lt_or_gt_of_ne hpq with h1 | h1 <;> rcases lt_or_gt_of_ne hpr' with h2 | h2 <;>
      rcases lt_or_gt_of_ne hqr with h3 | h3
    · exact key p q r hp hq hr h1 h3 (by rw [← hprod]; ring) (by rw [htot]; ring)
    · exact key p r q hp hr hq h2 h3 (by rw [← hprod]; ring) (by rw [htot]; ring)
    · omega
    · exact key r p q hr hp hq h2 h1 (by rw [← hprod]; ring) (by rw [htot]; ring)
    · exact key q p r hq hp hr h1 h2 (by rw [← hprod]; ring) (by rw [htot]; ring)
    · omega
    · exact key q r p hq hr hp h3 h2 (by rw [← hprod]; ring) (by rw [htot]; ring)
    · exact key r q p hr hq hp h3 h1 (by rw [← hprod]; ring) (by rw [htot]; ring)

theorem OMA.solution : OMA.R_oeis_a037225_R1_H2_R1.H1 := by
  intro n hE hd hc
  obtain ⟨d, hdvd, hd1, hdlt⟩ := hd
  have hsq : Squarefree (2 * n + 1) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    exact hE ⟨p, hp, by rwa [pow_two]⟩
  have hnp : ¬ (2 * n + 1).Prime := by
    intro hp
    rcases (Nat.dvd_prime hp).1 hdvd with h | h <;> omega
  have h := OMA.a037225_core (2 * n + 1) (by omega) ⟨n, rfl⟩ hnp hsq hc
  rwa [Nat.add_sub_cancel] at h
