import OMAReductions.R_Brocard_brocard_conjecture_R1

/-!
Reduction `Brocard.brocard_conjecture.R1.H2.R2` of the right Brocard/Oppermann interval step
(`∃ p, p.Prime ∧ x * (x + 1) < p ∧ p < (x + 1)^2` for `2 ≤ x`).

Unconditionally proves:
1. Exact mod-6 sieve characterization on `(x(x + 1), (x + 1)^2)` for `x ≥ 3`: any integer
   `y ∈ (x(x + 1), (x + 1)^2)` with `y % 6 ∈ {1, 5}` and no prime divisor `5 ≤ q ≤ x` is prime
   (since `y < (x + 1)^2` bounds `y.minFac ≤ x`).
2. Complete verification of all small cases `2 ≤ x ≤ 32` via explicit prime witnesses, forcing
   `33 ≤ x`.

Splits the remaining `33 ≤ x` sieve frontier by parity of `x`:
- `H1`: Even `x ≥ 34`.
- `H2`: Odd `x ≥ 33`.
-/

-- Reduction Brocard.brocard_conjecture.R1.H2.R2 of step Brocard.brocard_conjecture.R1.H2
-- Credit: @danwahl

namespace OMA.R_Brocard_brocard_conjecture_R1_H2_R2

private lemma prime_of_sieve_mod6 {x y : ℕ} (hx : 3 ≤ x) (hlo : x * (x + 1) < y)
    (hhi : y < (x + 1) ^ 2) (hmod6 : y % 6 = 1 ∨ y % 6 = 5)
    (hsieve : ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ x → ¬ q ∣ y) : y.Prime := by
  have hy2 : 2 ≤ y := by nlinarith
  by_contra hnotp
  have hne1 : y ≠ 1 := by omega
  have hp : y.minFac.Prime := Nat.minFac_prime hne1
  have hdvd : y.minFac ∣ y := Nat.minFac_dvd y
  have hsq : y.minFac ^ 2 ≤ y := by
    have h := Nat.minFac_sq_le_self (by omega) hnotp
    simpa [sq] using h
  have hle : y.minFac ≤ x := by nlinarith
  have hne2 : y.minFac ≠ 2 := fun h2 => by rw [h2] at hdvd; omega
  have hne3 : y.minFac ≠ 3 := fun h3 => by rw [h3] at hdvd; omega
  have hge5 : 5 ≤ y.minFac := by
    have := hp.two_le
    have hne4 : y.minFac ≠ 4 := fun h4 => by rw [h4] at hp; exact absurd hp (by decide)
    omega
  exact hsieve y.minFac hp hge5 hle hdvd

private lemma small_cases (x : ℕ) (hx2 : 2 ≤ x) (hx32 : x ≤ 32) :
    ∃ p : ℕ, p.Prime ∧ x * (x + 1) < p ∧ p < (x + 1) ^ 2 := by
  interval_cases x
  · exact ⟨7, by norm_num, by omega, by omega⟩
  · exact ⟨13, by norm_num, by omega, by omega⟩
  · exact ⟨23, by norm_num, by omega, by omega⟩
  · exact ⟨31, by norm_num, by omega, by omega⟩
  · exact ⟨43, by norm_num, by omega, by omega⟩
  · exact ⟨59, by norm_num, by omega, by omega⟩
  · exact ⟨73, by norm_num, by omega, by omega⟩
  · exact ⟨97, by norm_num, by omega, by omega⟩
  · exact ⟨113, by norm_num, by omega, by omega⟩
  · exact ⟨137, by norm_num, by omega, by omega⟩
  · exact ⟨157, by norm_num, by omega, by omega⟩
  · exact ⟨191, by norm_num, by omega, by omega⟩
  · exact ⟨211, by norm_num, by omega, by omega⟩
  · exact ⟨241, by norm_num, by omega, by omega⟩
  · exact ⟨277, by norm_num, by omega, by omega⟩
  · exact ⟨307, by norm_num, by omega, by omega⟩
  · exact ⟨347, by norm_num, by omega, by omega⟩
  · exact ⟨383, by norm_num, by omega, by omega⟩
  · exact ⟨421, by norm_num, by omega, by omega⟩
  · exact ⟨463, by norm_num, by omega, by omega⟩
  · exact ⟨509, by norm_num, by omega, by omega⟩
  · exact ⟨557, by norm_num, by omega, by omega⟩
  · exact ⟨601, by norm_num, by omega, by omega⟩
  · exact ⟨653, by norm_num, by omega, by omega⟩
  · exact ⟨709, by norm_num, by omega, by omega⟩
  · exact ⟨757, by norm_num, by omega, by omega⟩
  · exact ⟨821, by norm_num, by omega, by omega⟩
  · exact ⟨877, by norm_num, by omega, by omega⟩
  · exact ⟨937, by norm_num, by omega, by omega⟩
  · exact ⟨997, by norm_num, by omega, by omega⟩
  · exact ⟨1061, by norm_num, by omega, by omega⟩

/-- Even `x ≥ 34`: integer in `(x(x + 1), (x + 1)^2)` coprime to 6 and to all primes `5 ≤ q ≤ x`. -/
def H1 : Prop :=
  ∀ x : ℕ, 34 ≤ x → x % 2 = 0 →
    ∃ y : ℕ, x * (x + 1) < y ∧ y < (x + 1) ^ 2 ∧
      (y % 6 = 1 ∨ y % 6 = 5) ∧ ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ x → ¬ q ∣ y

/-- Odd `x ≥ 33`: integer in `(x(x + 1), (x + 1)^2)` coprime to 6 and to all primes `5 ≤ q ≤ x`. -/
def H2 : Prop :=
  ∀ x : ℕ, 33 ≤ x → x % 2 = 1 →
    ∃ y : ℕ, x * (x + 1) < y ∧ y < (x + 1) ^ 2 ∧
      (y % 6 = 1 ∨ y % 6 = 5) ∧ ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ x → ¬ q ∣ y

theorem main : H1 → H2 → OMA.R_Brocard_brocard_conjecture_R1.H2 := by
  intro h1 h2 x hx2
  by_cases hsmall : x ≤ 32
  · exact small_cases x hx2 hsmall
  · by_cases hpar : x % 2 = 0
    · obtain ⟨y, hlo, hhi, hmod6, hsieve⟩ := h1 x (by omega) hpar
      exact ⟨y, prime_of_sieve_mod6 (by omega) hlo hhi hmod6 hsieve, hlo, hhi⟩
    · obtain ⟨y, hlo, hhi, hmod6, hsieve⟩ := h2 x (by omega) (by omega)
      exact ⟨y, prime_of_sieve_mod6 (by omega) hlo hhi hmod6 hsieve, hlo, hhi⟩

end OMA.R_Brocard_brocard_conjecture_R1_H2_R2
