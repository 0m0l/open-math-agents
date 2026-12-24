import OMAStatements.S_mo_468771

/-!
# Reduction mo-468771.R1: the three residue classes modulo 36

Erdős's conjecture: no three consecutive integers are powerful. A powerful number that is even is
divisible by 4, and one that is divisible by 3 is divisible by 9. Among `n, n + 1, n + 2` there is an
even number and a multiple of 3, so a triple of powerful numbers forces `n ≡ 3 (mod 4)` (otherwise
one of the three is `2 (mod 4)`) and `n ≡ 0, 7, 8 (mod 9)` (otherwise the multiple of 3 is `3, 6
(mod 9)`). Both local obstructions are proved here, in `main`; what is left is the conjecture on
the three surviving classes `n ≡ 7, 27, 35 (mod 36)`, one hypothesis each:

* `H1`: `n ≡ 7 (mod 36)`: `n + 1 ≡ 8 (mod 36)` and `9 ∣ n + 2`;
* `H2`: `n ≡ 27 (mod 36)`: `9 ∣ n` and `4 ∣ n + 1`;
* `H3`: `n ≡ 35 (mod 36)`: `36 ∣ n + 1`, the middle term carries both squares.

(Compare E. Beckon, On consecutive triples of powerful numbers, Rose-Hulman Undergrad. Math. J. 20
(2019), and the analogous reduction `Erdos364.erdos_364.R1`.)
-/

namespace OMA.R_mo_468771_R1

open OMA.S_mo_468771

/-- No triple of consecutive powerful numbers starts at `n ≡ 7 (mod 36)`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 36 = 7 → ¬ (Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2))

/-- No triple of consecutive powerful numbers starts at `n ≡ 27 (mod 36)`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 36 = 27 → ¬ (Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2))

/-- No triple of consecutive powerful numbers starts at `n ≡ 35 (mod 36)`. -/
def H3 : Prop :=
  ∀ n : ℕ, n % 36 = 35 → ¬ (Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2))

/-- An even powerful number is divisible by 4. -/
private theorem four_dvd {m : ℕ} (h : Powerful m) (hd : 2 ∣ m) : 4 ∣ m := by
  simpa using h.2 2 Nat.prime_two hd

/-- A powerful multiple of 3 is divisible by 9. -/
private theorem nine_dvd {m : ℕ} (h : Powerful m) (hd : 3 ∣ m) : 9 ∣ m := by
  simpa using h.2 3 Nat.prime_three hd

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_468771.main := by
  rintro h1 h2 h3 n ⟨p0, p1, p2⟩
  have a0 := four_dvd p0
  have a1 := four_dvd p1
  have a2 := four_dvd p2
  have b0 := nine_dvd p0
  have b1 := nine_dvd p1
  have b2 := nine_dvd p2
  have hc : n % 36 = 7 ∨ n % 36 = 27 ∨ n % 36 = 35 := by omega
  rcases hc with h | h | h
  · exact h1 n h ⟨p0, p1, p2⟩
  · exact h2 n h ⟨p0, p1, p2⟩
  · exact h3 n h ⟨p0, p1, p2⟩

end OMA.R_mo_468771_R1
