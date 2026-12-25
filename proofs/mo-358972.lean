import OMAStatements.S_mo_358972

/-!
Source: https://mathoverflow.net/questions/358972
Credit: @Kay0k1

Conditional wild conductor test: if a nonzero eigenvalue forces nontriviality at the last power of a principal unit of order dividing p^(r-1), then p^(r-1) divides the character order. Does not establish the newform input.
-/

open OMA.S_mo_358972

theorem OMA.solution : type_of% @OMA.S_mo_358972.main := by
  intro G _ p m hp u χ a hu h hd
  by_contra ha
  have h₁ : orderOf (χ u) ∣ p ^ (m+1) := orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hu, map_one])
  obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow hp).mp h₁
  have h₂ : ¬ i ≤ m := by
    intro hil
    apply h ha
    rw [map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp (he ▸ pow_dvd_pow p hil : orderOf (χ u) ∣ p ^ m)
  have hi' : i = m+1 := by omega
  apply hd
  rw [← hi', ← he]
  apply orderOf_dvd_of_pow_eq_one
  exact congrArg (fun f : G →* ℂˣ => f u) (pow_orderOf_eq_one χ)
