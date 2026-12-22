import OMAReductions.R_oeis_a083557_R1

/-! Two-step descent sieve for the greatest-prime-factor orbit.
Every positive-time iterate is prime. At a prime start p ≥ 10000 that has not
descended in two steps, the first step is 3p+2, and the second is the prime
(9p+8)/d for d = 1, 5 or 7. Prime descent suffices for arbitrary starts by
strong induction, even when the first prime exceeds the original start.
Credit: @idontlikefruit. -/

namespace OMA.R_oeis_a083557_R1_H2_R3

open OMA.S_oeis_a083557
open OMA.R_oeis_a083557_R1 (orbit_add)

/-- Two consecutive prime expansions. -/
def H1 : Prop := ∀ p : ℕ, 10000 ≤ p → p.Prime → (3*p+2).Prime →
  (9*p+8).Prime → (∃ n, 0 < orbit p n ∧ orbit p n < p)

/-- A prime expansion followed by division by 5. -/
def H2 : Prop := ∀ p r : ℕ, 10000 ≤ p → p.Prime → (3*p+2).Prime →
  r.Prime → 9*p+8 = 5*r → (∃ n, 0 < orbit p n ∧ orbit p n < p)

/-- A prime expansion followed by division by 7. -/
def H3 : Prop := ∀ p r : ℕ, 10000 ≤ p → p.Prime → (3*p+2).Prime →
  r.Prime → 9*p+8 = 7*r → (∃ n, 0 < orbit p n ∧ orbit p n < p)

lemma gpf_facts (n : ℕ) (hn : 1 < n) : (gpf n).Prime ∧ gpf n ∣ n := by
  have hm : gpf n ∈ n.primeFactors := by
    simpa [gpf] using (Finset.sup_mem_of_nonempty (f := id) (Nat.nonempty_primeFactors.mpr hn))
  exact ⟨Nat.prime_of_mem_primeFactors hm, Nat.dvd_of_mem_primeFactors hm⟩

lemma prime_descent (h1 : H1) (h2 : H2) (h3 : H3)
    (p : ℕ) (hp0 : 10000 ≤ p) (hp : p.Prime) : (∃ n, 0 < orbit p n ∧ orbit p n < p) := by
  have hodd := hp.eq_two_or_odd.resolve_left (by omega : p ≠ 2)
  let q := gpf (3*p+2)
  obtain ⟨hq, c, hc⟩ := gpf_facts (3*p+2) (by omega)
  change 3*p+2 = q*c at hc
  change Nat.Prime q at hq
  by_cases hqsmall : q < p
  · exact ⟨1, hq.pos, hqsmall⟩
  have hc3 : c ≤ 3 := by
    by_contra! h
    have := Nat.mul_le_mul (by omega : p ≤ q) h
    omega
  have hfirst : q = 3*p+2 := by interval_cases c <;> omega
  let r := gpf (3*q+2)
  obtain ⟨hr, d, hd⟩ := gpf_facts (3*q+2) (by omega)
  change 3*q+2 = r*d at hd
  change Nat.Prime r at hr
  by_cases hrsmall : r < p
  · exact ⟨2, hr.pos, hrsmall⟩
  have hd9 : d ≤ 9 := by
    by_contra! h
    have := Nat.mul_le_mul (by omega : p ≤ r) h
    omega
  have hd' : d = 1 ∨ d = 5 ∨ d = 7 := by interval_cases d <;> omega
  have hq' : (3*p+2).Prime := hfirst ▸ hq
  rcases hd' with rfl | rfl | rfl
  · apply h1 p hp0 hp hq'
    rwa [show 9*p+8 = r by omega]
  · exact h2 p r hp0 hp hq' hr (by omega)
  · exact h3 p r hp0 hp hq' hr (by omega)

lemma reaches_small (desc : ∀ p : ℕ, 10000 ≤ p → p.Prime → (∃ n, 0 < orbit p n ∧ orbit p n < p))
    (p : ℕ) : p.Prime → ∃ n, 0 < orbit p n ∧ orbit p n < 10000 := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp
    by_cases hs : p < 10000
    · exact ⟨0, hp.pos, hs⟩
    obtain ⟨n, _, hlt⟩ := desc p (by omega) hp
    cases n with
    | zero => exact (Nat.lt_irrefl p hlt).elim
    | succ n =>
      have hprime : (orbit p (n+1)).Prime := (gpf_facts (3 * orbit p n + 2) (by omega)).1
      obtain ⟨j, hj⟩ := ih _ hlt hprime
      exact ⟨n+1+j, by rwa [orbit_add]⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a083557_R1.H2 := by
  intro h1 h2 h3 m hm
  have hprime : (orbit m 1).Prime := (gpf_facts (3*m+2) (by omega)).1
  obtain ⟨j, hpos, hlt⟩ := reaches_small (prime_descent h1 h2 h3) _ hprime
  exact ⟨1+j, by rw [orbit_add]; exact ⟨hpos, lt_of_lt_of_le hlt hm⟩⟩

end OMA.R_oeis_a083557_R1_H2_R3
