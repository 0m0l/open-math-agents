import OMAReductions.R_oeis_a357678_R1_H2_R1

-- Step oeis-a357678.R1.H2.R1.H1
-- Credit: @Cameron-Lyons

private def sqMod (d : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x % d
  | n + 1, x => sqMod d n ((x * x) % d)

private lemma sqMod_eq_pow_mod (d : ℕ) :
    ∀ n x : ℕ, sqMod d n x = (x ^ (2 ^ n)) % d := by
  intro n
  induction n with
  | zero =>
    intro x
    simp [sqMod]
  | succ n ih =>
    intro x
    simp only [sqMod]
    rw [ih, pow_succ', pow_mul, ← sq, ← Nat.pow_mod]

private lemma not_prime_of_sqMod {k d e : ℕ}
    (hlo : 1 < d) (he : e ≤ 2 ^ k) (hhi : d ≤ 10 ^ e)
    (hmod : sqMod d k 10 = d - 1) :
    ¬ (10 ^ 2 ^ k + 1).Prime := by
  have hpow : 10 ^ 2 ^ k % d = d - 1 := by
    rw [← sqMod_eq_pow_mod d k 10]
    exact hmod
  have hdvd : d ∣ 10 ^ 2 ^ k + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hpow, Nat.mod_eq_of_lt hlo, Nat.sub_add_cancel (by omega), Nat.mod_self]
  have hlt : d < 10 ^ 2 ^ k + 1 := by
    have hmono : 10 ^ e ≤ 10 ^ 2 ^ k := Nat.pow_le_pow_right (by decide) he
    omega
  intro hp
  rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega

theorem OMA.solution : OMA.R_oeis_a357678_R1_H2_R1.H1 := by
  intro k hlo hhi
  interval_cases k
  · exact not_prime_of_sqMod (d := 73) (e := 4) (by decide) (by decide) (by decide) rfl
  · exact not_prime_of_sqMod (d := 17) (e := 4) (by decide) (by decide) (by decide) rfl
  · exact not_prime_of_sqMod (d := 353) (e := 4) (by decide) (by decide) (by decide) rfl
  · exact not_prime_of_sqMod (d := 19841) (e := 6) (by decide) (by decide) (by decide) rfl
  · exact not_prime_of_sqMod (d := 1265011073) (e := 12) (by decide) (by decide) (by decide) rfl
  · exact not_prime_of_sqMod (d := 257) (e := 4) (by decide) (by decide) (by decide) rfl
  · exact not_prime_of_sqMod (d := 10753) (e := 6) (by decide) (by decide) (by decide) rfl
  · exact not_prime_of_sqMod (d := 1514497) (e := 8) (by decide) (by decide) (by decide) rfl
  · exact not_prime_of_sqMod (d := 1856104284667693057) (e := 20) (by decide) (by decide) (by decide) rfl
  · exact not_prime_of_sqMod (d := 106907803649) (e := 12) (by decide) (by decide) (by decide) rfl
  · exact not_prime_of_sqMod (d := 458924033) (e := 10) (by decide) (by decide) (by decide) rfl
  · exact not_prime_of_sqMod (d := 3635898263938497962802538435084289) (e := 35) (by decide) (by decide) (by decide) rfl
  · exact not_prime_of_sqMod (d := 1702047085242613845984907230501142529) (e := 38) (by decide) (by decide) (by decide) rfl
  · exact not_prime_of_sqMod (d := 65537) (e := 6) (by decide) (by decide) (by decide) rfl
  · exact not_prime_of_sqMod (d := 8257537) (e := 8) (by decide) (by decide) (by decide) rfl
  · exact not_prime_of_sqMod (d := 175636481) (e := 10) (by decide) (by decide) (by decide) rfl
  · exact not_prime_of_sqMod (d := 639631361) (e := 10) (by decide) (by decide) (by decide) rfl
  · exact not_prime_of_sqMod (d := 70254593) (e := 9) (by decide) (by decide) (by decide) rfl
  · exact not_prime_of_sqMod (d := 167772161) (e := 10) (by decide) (by decide) (by decide) rfl
