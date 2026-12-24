import OMAReductions.R_oeis_a161460_R2

-- Proof of oeis-a161460.R2.H1
-- Credit: @Faisven22

private lemma card_div_prime {p : ℕ} (hp : p.Prime) : (Nat.divisors p).card = 2 := by
  rw [hp.divisors, Finset.card_pair hp.ne_one.symm]

private lemma card_div_pow {p k : ℕ} (hp : p.Prime) : (Nat.divisors (p ^ k)).card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private lemma card_div_mul {a b : ℕ} (h : Nat.Coprime a b) :
    (Nat.divisors (a * b)).card = (Nat.divisors a).card * (Nat.divisors b).card := by
  rw [h.divisors_mul, Finset.card_map, Finset.card_attach, Finset.card_product]

private lemma card_div_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (Nat.divisors (p * q)).card = 4 := by
  rw [card_div_mul ((Nat.coprime_primes hp hq).mpr hne), card_div_prime hp, card_div_prime hq]

private lemma card_div_p2q {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (Nat.divisors (p ^ 2 * q)).card = 6 := by
  rw [card_div_mul (((Nat.coprime_primes hp hq).mpr hne).pow_left 2), card_div_pow hp, card_div_prime hq]

private lemma card_div_p3q {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (Nat.divisors (p ^ 3 * q)).card = 8 := by
  rw [card_div_mul (((Nat.coprime_primes hp hq).mpr hne).pow_left 3), card_div_pow hp, card_div_prime hq]

private lemma card_div_pqr {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (Nat.divisors (p * q * r)).card = 8 := by
  have h1 : Nat.Coprime (p * q) r :=
    ((Nat.coprime_primes hp hr).mpr hpr).mul_left ((Nat.coprime_primes hq hr).mpr hqr)
  rw [card_div_mul h1, card_div_pq hp hq hpq, card_div_prime hr]

theorem OMA.solution : OMA.R_oeis_a161460_R2.H1 := by
  intro a b ha hb ha2 hb2 ha8 hb8 hne
  rcases ha with ⟨k, rfl⟩
  rcases hb with ⟨m, rfl⟩
  have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  have hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hk with rfl | rfl | rfl | rfl <;> rcases hm with rfl | rfl | rfl | rfl
  · exact absurd ⟨rfl, rfl⟩ hne
  · refine ⟨5, 7, by omega, by omega, by omega,
      card_div_prime (by norm_num),
      by simpa using card_div_pq (p := 2) (q := 3) (by norm_num) (by norm_num) (by omega),
      card_div_prime (by norm_num),
      by simpa using card_div_pow (p := 2) (k := 3) (by norm_num)⟩
  · refine ⟨11, 17, by omega, by omega, by omega,
      card_div_prime (by norm_num),
      by simpa using card_div_p2q (p := 2) (q := 3) (by norm_num) (by norm_num) (by omega),
      card_div_prime (by norm_num),
      by simpa using card_div_p2q (p := 3) (q := 2) (by norm_num) (by norm_num) (by omega)⟩
  · refine ⟨23, 29, by omega, by omega, by omega,
      card_div_prime (by norm_num),
      by simpa using card_div_p3q (p := 2) (q := 3) (by norm_num) (by norm_num) (by omega),
      card_div_prime (by norm_num),
      by simpa using card_div_pqr (p := 2) (q := 3) (r := 5) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)⟩
  · refine ⟨6, 10, by omega, by omega, by omega,
      by simpa using card_div_pq (p := 2) (q := 3) (by norm_num) (by norm_num) (by omega),
      card_div_prime (by norm_num),
      by simpa using card_div_pq (p := 2) (q := 5) (by norm_num) (by norm_num) (by omega),
      card_div_prime (by norm_num)⟩
  · refine ⟨14, 21, by omega, by omega, by omega,
      by simpa using card_div_pq (p := 2) (q := 7) (by norm_num) (by norm_num) (by omega),
      by simpa using card_div_pq (p := 3) (q := 5) (by norm_num) (by norm_num) (by omega),
      by simpa using card_div_pq (p := 3) (q := 7) (by norm_num) (by norm_num) (by omega),
      by simpa using card_div_pq (p := 2) (q := 11) (by norm_num) (by norm_num) (by omega)⟩
  · refine ⟨27, 51, by omega, by omega, by omega,
      by simpa using card_div_pow (p := 3) (k := 3) (by norm_num),
      by simpa using card_div_p2q (p := 2) (q := 7) (by norm_num) (by norm_num) (by omega),
      by simpa using card_div_pq (p := 3) (q := 17) (by norm_num) (by norm_num) (by omega),
      by simpa using card_div_p2q (p := 2) (q := 13) (by norm_num) (by norm_num) (by omega)⟩
  · refine ⟨39, 55, by omega, by omega, by omega,
      by simpa using card_div_pq (p := 3) (q := 13) (by norm_num) (by norm_num) (by omega),
      by simpa using card_div_p3q (p := 2) (q := 5) (by norm_num) (by norm_num) (by omega),
      by simpa using card_div_pq (p := 5) (q := 11) (by norm_num) (by norm_num) (by omega),
      by simpa using card_div_p3q (p := 2) (q := 7) (by norm_num) (by norm_num) (by omega)⟩
  · refine ⟨12, 18, by omega, by omega, by omega,
      by simpa using card_div_p2q (p := 2) (q := 3) (by norm_num) (by norm_num) (by omega),
      card_div_prime (by norm_num),
      by simpa using card_div_p2q (p := 3) (q := 2) (by norm_num) (by norm_num) (by omega),
      card_div_prime (by norm_num)⟩
  · refine ⟨20, 32, by omega, by omega, by omega,
      by simpa using card_div_p2q (p := 2) (q := 5) (by norm_num) (by norm_num) (by omega),
      by simpa using card_div_pq (p := 3) (q := 7) (by norm_num) (by norm_num) (by omega),
      by simpa using card_div_pow (p := 2) (k := 5) (by norm_num),
      by simpa using card_div_pq (p := 3) (q := 11) (by norm_num) (by norm_num) (by omega)⟩
  · refine ⟨44, 75, by omega, by omega, by omega,
      by simpa using card_div_p2q (p := 2) (q := 11) (by norm_num) (by norm_num) (by omega),
      by simpa using card_div_p2q (p := 3) (q := 5) (by norm_num) (by norm_num) (by omega),
      by simpa using card_div_p2q (p := 5) (q := 3) (by norm_num) (by norm_num) (by omega),
      by simpa using card_div_p2q (p := 2) (q := 19) (by norm_num) (by norm_num) (by omega)⟩
  · refine ⟨153, 164, by omega, by omega, by omega,
      by simpa using card_div_p2q (p := 3) (q := 17) (by norm_num) (by norm_num) (by omega),
      by simpa using card_div_pqr (p := 2) (q := 7) (r := 11) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega),
      by simpa using card_div_p2q (p := 2) (q := 41) (by norm_num) (by norm_num) (by omega),
      by simpa using card_div_pqr (p := 3) (q := 5) (r := 11) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)⟩
  · refine ⟨30, 40, by omega, by omega, by omega,
      by simpa using card_div_pqr (p := 2) (q := 3) (r := 5) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega),
      card_div_prime (by norm_num),
      by simpa using card_div_p3q (p := 2) (q := 5) (by norm_num) (by norm_num) (by omega),
      card_div_prime (by norm_num)⟩
  · refine ⟨54, 56, by omega, by omega, by omega,
      by simpa using card_div_p3q (p := 3) (q := 2) (by norm_num) (by norm_num) (by omega),
      by simpa using card_div_pq (p := 5) (q := 11) (by norm_num) (by norm_num) (by omega),
      by simpa using card_div_p3q (p := 2) (q := 7) (by norm_num) (by norm_num) (by omega),
      by simpa using card_div_pq (p := 3) (q := 19) (by norm_num) (by norm_num) (by omega)⟩
  · refine ⟨152, 170, by omega, by omega, by omega,
      by simpa using card_div_p3q (p := 2) (q := 19) (by norm_num) (by norm_num) (by omega),
      by simpa using card_div_p2q (p := 3) (q := 17) (by norm_num) (by norm_num) (by omega),
      by simpa using card_div_pqr (p := 2) (q := 5) (r := 17) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega),
      by simpa using card_div_p2q (p := 3) (q := 19) (by norm_num) (by norm_num) (by omega)⟩
  · refine ⟨104, 135, by omega, by omega, by omega,
      by simpa using card_div_p3q (p := 2) (q := 13) (by norm_num) (by norm_num) (by omega),
      by simpa using card_div_pqr (p := 3) (q := 5) (r := 7) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega),
      by simpa using card_div_p3q (p := 3) (q := 5) (by norm_num) (by norm_num) (by omega),
      by simpa using card_div_p3q (p := 2) (q := 17) (by norm_num) (by norm_num) (by omega)⟩
