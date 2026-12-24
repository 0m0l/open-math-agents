import OMAReductions.R_oeis_a070247_R1_H2_R1

-- Reduction oeis-a070247.R1.H2.R1.H1.R1 of step oeis-a070247.R1.H2.R1.H1
-- Credit: @marksbuild

namespace OMA.R_oeis_a070247_R1_H2_R1_H1_R1

/-- The remaining even indices below 90. -/
def H1 : Prop :=
  ∀ k : ℕ, (k = 24 ∨ k = 32 ∨ k = 34 ∨ k = 36 ∨ k = 42 ∨ k = 44 ∨
    k = 52 ∨ k = 56 ∨ k = 60 ∨ k = 70 ∨ k = 74 ∨ k = 76 ∨
    k = 78 ∨ k = 82 ∨ k = 84 ∨ k = 86) →
    ¬ (10 ^ (2 ^ k) + 1).Prime

/-- The even indices starting at 90. -/
def H2 : Prop :=
  ∀ k : ℕ, 90 ≤ k → Even k → ¬ (10 ^ (2 ^ k) + 1).Prime

private theorem squaring_remainder (q k : ℕ) :
    10 ^ (2 ^ k) % q = Nat.rec (10 % q) (fun _ r => r ^ 2 % q) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    change 10 ^ (2 ^ (k + 1)) % q =
      (Nat.rec (10 % q) (fun _ r => r ^ 2 % q) k) ^ 2 % q
    rw [show 2 ^ (k + 1) = 2 ^ k * 2 by rw [pow_succ], pow_mul]
    simp only [pow_two] at ih ⊢
    rw [Nat.mul_mod (10 ^ (2 ^ k)) (10 ^ (2 ^ k)) q, ih]

private theorem nonprime_of_squaring {k q : ℕ} (hk : 19 ≤ k) (hq : 2 ≤ q)
    (hSize : q ≤ 10 ^ 32)
    (hResidue : Nat.rec (10 % q) (fun _ r => r ^ 2 % q) k + 1 = q) :
    ¬ (10 ^ (2 ^ k) + 1).Prime := by
  have hExponent : 32 ≤ (2 : ℕ) ^ k :=
    (by decide : 32 ≤ (2 : ℕ) ^ 5).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hLess : q < 10 ^ (2 ^ k) + 1 :=
    Nat.lt_succ_of_le (hSize.trans (Nat.pow_le_pow_right (by decide) hExponent))
  apply Nat.not_prime_of_dvd_of_lt _ hq hLess
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, squaring_remainder, Nat.mod_eq_of_lt (by omega : 1 < q),
    hResidue, Nat.mod_self]

theorem main : H1 → H2 → OMA.R_oeis_a070247_R1_H2_R1.H1 := by
  intro finite tail k hk hEven
  apply (OMA.R_oeis_a070247_R1_H2_R1.finite_factor_search k).mp
  change ¬ (10 ^ (2 ^ k) + 1).Prime
  by_cases hTail : 90 ≤ k
  · exact tail k hTail hEven
  by_cases hFinite : k = 24 ∨ k = 32 ∨ k = 34 ∨ k = 36 ∨ k = 42 ∨ k = 44 ∨
      k = 52 ∨ k = 56 ∨ k = 60 ∨ k = 70 ∨ k = 74 ∨ k = 76 ∨
      k = 78 ∨ k = 82 ∨ k = 84 ∨ k = 86
  · exact finite k hFinite
  have hCases :
      k = 20 ∨ k = 22 ∨ k = 26 ∨ k = 28 ∨ k = 30 ∨ k = 38 ∨ k = 40 ∨
      k = 46 ∨ k = 48 ∨ k = 50 ∨ k = 54 ∨ k = 58 ∨ k = 62 ∨ k = 64 ∨
      k = 66 ∨ k = 68 ∨ k = 72 ∨ k = 80 ∨ k = 88 := by
    obtain ⟨m, hm⟩ := hEven
    omega
  -- Wilfrid Keller’s GFN10 factor table: http://www.prothsearch.com/GFN10.html
  -- Each published divisor is checked independently by repeated squaring.
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact nonprime_of_squaring (q := 167772161) hk
      (by decide) (by decide) (by decide +kernel)
  · exact nonprime_of_squaring (q := 101702694862849) hk
      (by decide) (by decide) (by decide +kernel)
  · exact nonprime_of_squaring (q := 2281701377) hk
      (by decide) (by decide) (by decide +kernel)
  · exact nonprime_of_squaring (q := 165422073617842177) hk
      (by decide) (by decide) (by decide +kernel)
  · exact nonprime_of_squaring (q := 572183787362844673) hk
      (by decide) (by decide) (by decide +kernel)
  · exact nonprime_of_squaring (q := 3250327390880785546346497) hk
      (by decide) (by decide) (by decide +kernel)
  · exact nonprime_of_squaring (q := 46179488366593) hk
      (by decide) (by decide) (by decide +kernel)
  · exact nonprime_of_squaring (q := 6999687351218271682561) hk
      (by decide) (by decide) (by decide +kernel)
  · exact nonprime_of_squaring (q := 112589990684262401) hk
      (by decide) (by decide) (by decide +kernel)
  · exact nonprime_of_squaring (q := 1911778041818775553) hk
      (by decide) (by decide) (by decide +kernel)
  · exact nonprime_of_squaring (q := 5121133208275538411521) hk
      (by decide) (by decide) (by decide +kernel)
  · exact nonprime_of_squaring (q := 51881467707308113921) hk
      (by decide) (by decide) (by decide +kernel)
  · exact nonprime_of_squaring (q := 83010348331692982273) hk
      (by decide) (by decide) (by decide +kernel)
  · exact nonprime_of_squaring (q := 2324289753287403503617) hk
      (by decide) (by decide) (by decide +kernel)
  · exact nonprime_of_squaring (q := 1328165573307087716353) hk
      (by decide) (by decide) (by decide +kernel)
  · exact nonprime_of_squaring (q := 9169064822301774888042497) hk
      (by decide) (by decide) (by decide +kernel)
  · exact nonprime_of_squaring (q := 188894659314785808547841) hk
      (by decide) (by decide) (by decide +kernel)
  · exact nonprime_of_squaring (q := 11170909786534234840787960463361) hk
      (by decide) (by decide) (by decide +kernel)
  · exact nonprime_of_squaring (q := 9038819196842204077175955521537) hk
      (by decide) (by decide) (by decide +kernel)

end OMA.R_oeis_a070247_R1_H2_R1_H1_R1
