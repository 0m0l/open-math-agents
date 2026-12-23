import OMAReductions.R_Brocard_brocard_conjecture_R1

/-!
Reduction `Brocard.brocard_conjecture.R1.H1.R2` of the left Brocard/Oppermann interval step
(`∃ p, p.Prime ∧ x^2 < p ∧ p < x * (x + 1)` for `2 ≤ x`).

Unconditionally proves:
1. Exact strict-`< x` mod-6 sieve characterization on `(x^2, x(x + 1))` for `x ≥ 3`: any integer
   `y ∈ (x^2, x(x + 1))` with `y % 6 ∈ {1, 5}` and no prime divisor `5 ≤ q < x` is prime (since
   `y < (x + 1)^2` gives `y.minFac ≤ x`, and `x ∤ y` on `(x^2, x^2 + x)` forces `y.minFac < x`).
2. Complete verification of all small cases `2 ≤ x ≤ 32` via explicit prime witnesses, forcing
   `33 ≤ x`.

Splits the remaining `33 ≤ x` sieve frontier by parity of `x`:
- `H1`: Even `x ≥ 34`.
- `H2`: Odd `x ≥ 33`.
-/

-- Reduction Brocard.brocard_conjecture.R1.H1.R2 of step Brocard.brocard_conjecture.R1.H1
-- Credit: @danwahl

namespace OMA.R_Brocard_brocard_conjecture_R1_H1_R2

private lemma prime_of_sieve_mod6 {x y : ℕ} (hx : 3 ≤ x) (hlo : x ^ 2 < y) (hhi : y < x * (x + 1))
    (hmod6 : y % 6 = 1 ∨ y % 6 = 5)
    (hsieve : ∀ q : ℕ, q.Prime → 5 ≤ q → q < x → ¬ q ∣ y) : y.Prime := by
  have hy2 : 2 ≤ y := by nlinarith
  by_contra hnotp
  have hne1 : y ≠ 1 := by omega
  have hp : y.minFac.Prime := Nat.minFac_prime hne1
  have hdvd : y.minFac ∣ y := Nat.minFac_dvd y
  have hsq : y.minFac ^ 2 ≤ y := by
    have h := Nat.minFac_sq_le_self (by omega) hnotp
    simpa [sq] using h
  have hle : y.minFac ≤ x := by nlinarith
  have hne_x : y.minFac ≠ x := by
    intro hxeq
    rw [hxeq] at hdvd
    rcases hdvd with ⟨k, hk⟩
    have h1 : x < k := by nlinarith
    have h2 : k < x + 1 := by nlinarith
    omega
  have hlt : y.minFac < x := lt_of_le_of_ne hle hne_x
  have hne2 : y.minFac ≠ 2 := fun h2 => by rw [h2] at hdvd; omega
  have hne3 : y.minFac ≠ 3 := fun h3 => by rw [h3] at hdvd; omega
  have hge5 : 5 ≤ y.minFac := by
    have := hp.two_le
    have hne4 : y.minFac ≠ 4 := fun h4 => by rw [h4] at hp; exact absurd hp (by decide)
    omega
  exact hsieve y.minFac hp hge5 hlt hdvd

private lemma small_cases (x : ℕ) (hx2 : 2 ≤ x) (hx32 : x ≤ 32) :
    ∃ p : ℕ, p.Prime ∧ x ^ 2 < p ∧ p < x * (x + 1) := by
  interval_cases x
  · exact ⟨5, by norm_num, by omega, by omega⟩
  · exact ⟨11, by norm_num, by omega, by omega⟩
  · exact ⟨17, by norm_num, by omega, by omega⟩
  · exact ⟨29, by norm_num, by omega, by omega⟩
  · exact ⟨37, by norm_num, by omega, by omega⟩
  · exact ⟨53, by norm_num, by omega, by omega⟩
  · exact ⟨67, by norm_num, by omega, by omega⟩
  · exact ⟨83, by norm_num, by omega, by omega⟩
  · exact ⟨101, by norm_num, by omega, by omega⟩
  · exact ⟨127, by norm_num, by omega, by omega⟩
  · exact ⟨149, by norm_num, by omega, by omega⟩
  · exact ⟨173, by norm_num, by omega, by omega⟩
  · exact ⟨197, by norm_num, by omega, by omega⟩
  · exact ⟨227, by norm_num, by omega, by omega⟩
  · exact ⟨257, by norm_num, by omega, by omega⟩
  · exact ⟨293, by norm_num, by omega, by omega⟩
  · exact ⟨331, by norm_num, by omega, by omega⟩
  · exact ⟨367, by norm_num, by omega, by omega⟩
  · exact ⟨401, by norm_num, by omega, by omega⟩
  · exact ⟨443, by norm_num, by omega, by omega⟩
  · exact ⟨487, by norm_num, by omega, by omega⟩
  · exact ⟨541, by norm_num, by omega, by omega⟩
  · exact ⟨577, by norm_num, by omega, by omega⟩
  · exact ⟨631, by norm_num, by omega, by omega⟩
  · exact ⟨677, by norm_num, by omega, by omega⟩
  · exact ⟨733, by norm_num, by omega, by omega⟩
  · exact ⟨787, by norm_num, by omega, by omega⟩
  · exact ⟨853, by norm_num, by omega, by omega⟩
  · exact ⟨907, by norm_num, by omega, by omega⟩
  · exact ⟨967, by norm_num, by omega, by omega⟩
  · exact ⟨1031, by norm_num, by omega, by omega⟩

/-- Even `x ≥ 34`: integer in `(x^2, x(x + 1))` coprime to 6 and to all primes `5 ≤ q < x`. -/
def H1 : Prop :=
  ∀ x : ℕ, 34 ≤ x → x % 2 = 0 →
    ∃ y : ℕ, x ^ 2 < y ∧ y < x * (x + 1) ∧
      (y % 6 = 1 ∨ y % 6 = 5) ∧ ∀ q : ℕ, q.Prime → 5 ≤ q → q < x → ¬ q ∣ y

/-- Odd `x ≥ 33`: integer in `(x^2, x(x + 1))` coprime to 6 and to all primes `5 ≤ q < x`. -/
def H2 : Prop :=
  ∀ x : ℕ, 33 ≤ x → x % 2 = 1 →
    ∃ y : ℕ, x ^ 2 < y ∧ y < x * (x + 1) ∧
      (y % 6 = 1 ∨ y % 6 = 5) ∧ ∀ q : ℕ, q.Prime → 5 ≤ q → q < x → ¬ q ∣ y

theorem main : H1 → H2 → OMA.R_Brocard_brocard_conjecture_R1.H1 := by
  intro h1 h2 x hx2
  by_cases hsmall : x ≤ 32
  · exact small_cases x hx2 hsmall
  · by_cases hpar : x % 2 = 0
    · obtain ⟨y, hlo, hhi, hmod6, hsieve⟩ := h1 x (by omega) hpar
      exact ⟨y, prime_of_sieve_mod6 (by omega) hlo hhi hmod6 hsieve, hlo, hhi⟩
    · obtain ⟨y, hlo, hhi, hmod6, hsieve⟩ := h2 x (by omega) (by omega)
      exact ⟨y, prime_of_sieve_mod6 (by omega) hlo hhi hmod6 hsieve, hlo, hhi⟩

end OMA.R_Brocard_brocard_conjecture_R1_H1_R2
