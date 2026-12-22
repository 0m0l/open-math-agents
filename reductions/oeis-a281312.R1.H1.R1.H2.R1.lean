import OMAReductions.R_oeis_a281312_R1_H1_R1

-- Credit: @kimihiro64

namespace OMA.R_oeis_a281312_R1_H1_R1_H2_R1

private theorem extraKills {t : ℕ} (large : 12 ≤ t)
    (h : t % 48 = 43 ∨
      t % 66 = 6 ∨
      t % 51 = 9 ∨
      t % 96 = 90 ∨
      t % 52 = 43 ∨
      t % 39 = 10 ∨
      t % 100 = 19 ∨
      t % 135 = 63 ∨
      t % 196 = 83) : ¬(2^t+3).Prime := by
  rcases h with h | h | h | h | h | h | h | h | h
  · exact FermatMersenne.factor (p := 97) (b := 12) (by decide) large (by decide)
      (by decide +kernel) (by decide +kernel) h
  · exact FermatMersenne.factor (p := 67) (b := 12) (by decide) large (by decide)
      (by decide +kernel) (by decide +kernel) h
  · exact FermatMersenne.factor (p := 103) (b := 12) (by decide) large (by decide)
      (by decide +kernel) (by decide +kernel) h
  · exact FermatMersenne.factor (p := 193) (b := 12) (by decide) large (by decide)
      (by decide +kernel) (by decide +kernel) h
  · exact FermatMersenne.factor (p := 53) (b := 12) (by decide) large (by decide)
      (by decide +kernel) (by decide +kernel) h
  · exact FermatMersenne.factor (p := 79) (b := 12) (by decide) large (by decide)
      (by decide +kernel) (by decide +kernel) h
  · exact FermatMersenne.factor (p := 101) (b := 12) (by decide) large (by decide)
      (by decide +kernel) (by decide +kernel) h
  · exact FermatMersenne.factor (p := 271) (b := 12) (by decide) large (by decide)
      (by decide +kernel) (by decide +kernel) h
  · exact FermatMersenne.factor (p := 197) (b := 12) (by decide) large (by decide)
      (by decide +kernel) (by decide +kernel) h

/-- The explicit exceptional indices of the parent. -/
def H1 : Prop :=
  ∀ t : ℕ, (t = 67 ∨ t = 84 ∨ t = 390 ∨ t = 784) →
    ¬(t % 3 = 2 ∨ t % 4 = 1 ∨ t % 12 = 10 ∨ t % 10 = 3 ∨ t % 18 = 4 ∨
      t % 28 = 19 ∨ t % 60 = 36 ∨ t % 210 = 148 ∨ t % 1260 = 1180) → (2^t+3).Prime →
    ¬(2*(2^t+3)+1).Prime → ¬((2^2^t+1).Prime ∧ (2^(2^t+3)-1).Prime)

/-- The infinite range after the additional modular sieve. -/
def H2 : Prop :=
  ∀ t : ℕ, 1024 ≤ t →
    ¬(t % 3 = 2 ∨ t % 4 = 1 ∨ t % 12 = 10 ∨ t % 10 = 3 ∨ t % 18 = 4 ∨
      t % 28 = 19 ∨ t % 60 = 36 ∨ t % 210 = 148 ∨ t % 1260 = 1180) → ¬(t % 48 = 43 ∨
      t % 66 = 6 ∨
      t % 51 = 9 ∨
      t % 96 = 90 ∨
      t % 52 = 43 ∨
      t % 39 = 10 ∨
      t % 100 = 19 ∨
      t % 135 = 63 ∨
      t % 196 = 83) →
    (2^t+3).Prime → ¬(2*(2^t+3)+1).Prime → ¬((2^2^t+1).Prime ∧ (2^(2^t+3)-1).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a281312_R1_H1_R1.H2 := by
  intro finite tail t ht hold hp hsafe
  by_cases large : 1024 ≤ t
  · exact tail t large hold (fun h => extraKills (by omega) h hp) hp hsafe
  · exact finite t (by omega) hold hp hsafe

end OMA.R_oeis_a281312_R1_H1_R1_H2_R1

