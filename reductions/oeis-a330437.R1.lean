import OMAStatements.S_oeis_a330437
-- Reduction oeis-a330437.R1 of A330437: from every n >= 2 the orbit of
-- n -> n - 1 + n / gpf(n) reaches a prime.
-- Credit: @vmancier
-- The kernel runs the orbit of every 2 <= n <= 3000 with the statement's own step (values stay
-- below 20000). Each gpf is found by an unproved search and then certified: p is prime, p divides
-- v, and every divisor q > p of v / p has a divisor 2 <= d < q. Primality is trial division.
-- H1 is the finite range 3000 < n <= 1000000 and H2 the tail n > 1000000.

namespace OMA.R_oeis_a330437_R1

open OMA.S_oeis_a330437

/-- Trial division up to 150, sound below 22500. -/
private def tp (v : ℕ) : Bool :=
  decide (2 ≤ v) && (List.range 150).all fun d => decide (d < 2) || decide (v ≤ d) || v % d != 0

/-- Unproved search for the greatest prime factor. -/
private def gs : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, l => l
  | fuel + 1, v, d, l =>
    if v ≤ 1 then l else if v < d * d then v
    else if v % d = 0 then gs fuel (v / d) d d else gs fuel v (d + 1) l

private def gq (v : ℕ) : ℕ := gs 400 v 2 1

/-- Certificate that p is the greatest prime factor of v. -/
private def ok (v p : ℕ) : Bool :=
  tp p && v % p == 0 && (List.range (v / p + 1)).all fun q =>
    decide (q ≤ p) || v / p % q != 0 || (List.range q).any fun d => decide (2 ≤ d) && q % d == 0

/-- Follow the orbit for at most fuel steps, staying below 20000, until a prime. -/
private def go : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, v => decide (0 < v) && decide (v < 20000) &&
    (tp v || (ok v (gq v) && go fuel (v - 1 + v / gq v)))

/-- Block b covers n = 100 b + i for i < 100 (2 <= n <= 3000). -/
private def covered (b : ℕ) : Bool :=
  (List.range 100).all fun i =>
    decide (100 * b + i < 2) || decide (3000 < 100 * b + i) || go 20 (100 * b + i)

private theorem tp_sound {v : ℕ} (hv : v < 22500) (h : tp v = true) : v.Prime := by
  simp only [tp, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < v) hn
  have hp := Nat.minFac_prime (show v ≠ 1 by omega)
  have hlt : v.minFac < 150 := by
    by_contra hc
    have := Nat.pow_le_pow_left (show 150 ≤ v.minFac by omega) 2
    omega
  have hlv := (Nat.not_prime_iff_minFac_lt h2).mp hn
  rcases h _ hlt with (h | h) | h
  · exact absurd hp.two_le (by omega)
  · omega
  · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd v))

private theorem ok_sound {v p : ℕ} (hv : v < 22500) (hv0 : 0 < v) (h : ok v p = true) :
    gpf v = p := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, List.any_eq_true] at h
  obtain ⟨⟨htp, hmod⟩, hall⟩ := h
  have hdvd : p ∣ v := Nat.dvd_of_mod_eq_zero hmod
  have hpv : p ≤ v := Nat.le_of_dvd hv0 hdvd
  have hp : p.Prime := tp_sound (by omega) htp
  have hmem : p ∈ v.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
  apply le_antisymm _ (Finset.le_sup (f := id) hmem)
  apply Finset.sup_le
  intro q hq
  obtain ⟨hqp, hqv, -⟩ := Nat.mem_primeFactors.mp hq
  by_contra hlt
  simp only [id] at hlt
  have hv' : v = p * (v / p) := (Nat.mul_div_cancel' hdvd).symm
  rw [hv'] at hqv
  rcases (Nat.Prime.dvd_mul hqp).mp hqv with h1 | h1
  · exact hlt (le_of_eq ((Nat.prime_dvd_prime_iff_eq hqp hp).mp h1))
  · have hm0 : 0 < v / p := Nat.div_pos hpv hp.pos
    have hqm : q ≤ v / p := Nat.le_of_dvd hm0 h1
    rcases hall q (by omega) with (h2 | h2) | ⟨d, hd, h3, h4⟩
    · exact hlt h2
    · exact h2 (Nat.mod_eq_zero_of_dvd h1)
    · rcases hqp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h4) with h5 | h5 <;> omega

private theorem go_sound : ∀ fuel v, go fuel v = true → ∃ i : ℕ, (step^[i] v).Prime := by
  intro fuel
  induction fuel with
  | zero => intro v h; simp [go] at h
  | succ fuel ih =>
    intro v h
    rw [go, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      Bool.or_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨hv0, hv⟩, h | ⟨hok, h⟩⟩ := h
    · exact ⟨0, tp_sound (v := v) (by omega) h⟩
    · have hs : step v = v - 1 + v / gq v := by rw [step, ok_sound (by omega) hv0 hok]
      obtain ⟨i, hi⟩ := ih _ h
      exact ⟨i + 1, by rw [Function.iterate_succ_apply, hs]; exact hi⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem checked (b : Fin 31) : covered b.val = true := by
  fin_cases b <;> decide +kernel

/-- The finite range 3000 < n <= 1000000. -/
def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → n ≤ 1000000 → ∃ i : ℕ, (step^[i] n).Prime

/-- The tail n > 1000000. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n → ∃ i : ℕ, (step^[i] n).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330437.main := by
  intro h1 h2 n hn
  by_cases hbig : 3000 < n
  · by_cases htail : 1000000 < n
    · exact h2 n htail
    · exact h1 n hbig (by omega)
  have test := List.all_eq_true.mp (checked ⟨n / 100, by omega⟩) (n % 100)
    (List.mem_range.mpr (by omega))
  rw [show 100 * (n / 100) + n % 100 = n by omega, Bool.or_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, decide_eq_true_eq] at test
  rcases test with (h | h) | h
  · omega
  · omega
  · exact go_sound 20 n h

end OMA.R_oeis_a330437_R1
