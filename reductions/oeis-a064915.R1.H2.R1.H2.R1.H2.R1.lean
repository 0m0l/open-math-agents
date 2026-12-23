import OMAReductions.R_oeis_a064915_R1_H2_R1_H2_R1
import Mathlib

/-
Every m with 360 < m <= 380 and 5 not dividing m has a prime q
such that 6 * m - 25 * q is prime. The leftover is every such m > 380.
-/

namespace OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1

private theorem exists_361 (hd : (¬ 5 ∣ 361)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 361 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_362 (hd : (¬ 5 ∣ 362)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 362 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_363 (hd : (¬ 5 ∣ 363)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 363 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_364 (hd : (¬ 5 ∣ 364)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 364 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_365 (hd : (¬ 5 ∣ 365)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 365 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_366 (hd : (¬ 5 ∣ 366)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 366 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_367 (hd : (¬ 5 ∣ 367)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 367 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_368 (hd : (¬ 5 ∣ 368)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 368 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_369 (hd : (¬ 5 ∣ 369)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 369 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_370 (hd : (¬ 5 ∣ 370)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 370 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_371 (hd : (¬ 5 ∣ 371)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 371 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_372 (hd : (¬ 5 ∣ 372)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 372 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_373 (hd : (¬ 5 ∣ 373)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 373 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_374 (hd : (¬ 5 ∣ 374)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 374 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_375 (hd : (¬ 5 ∣ 375)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 375 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_376 (hd : (¬ 5 ∣ 376)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 376 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_377 (hd : (¬ 5 ∣ 377)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 377 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_378 (hd : (¬ 5 ∣ 378)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 378 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_379 (hd : (¬ 5 ∣ 379)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 379 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_380 (hd : (¬ 5 ∣ 380)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 380 - q * 25).Prime :=
  absurd hd (by norm_num)

private theorem exists_of_range (m : ℕ) (hn : 360 < m) (hN : m ≤ 380) (hd : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  have h0 : 361 ≤ m := Nat.succ_le_of_lt hn
  interval_cases m
  · exact exists_361 hd
  · exact exists_362 hd
  · exact exists_363 hd
  · exact exists_364 hd
  · exact exists_365 hd
  · exact exists_366 hd
  · exact exists_367 hd
  · exact exists_368 hd
  · exact exists_369 hd
  · exact exists_370 hd
  · exact exists_371 hd
  · exact exists_372 hd
  · exact exists_373 hd
  · exact exists_374 hd
  · exact exists_375 hd
  · exact exists_376 hd
  · exact exists_377 hd
  · exact exists_378 hd
  · exact exists_379 hd
  · exact exists_380 hd

def H1 : Prop :=
  ∀ m : ℕ, 360 < m → m ≤ 380 → (¬ 5 ∣ m) → ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime

def H2 : Prop :=
  ∀ m : ℕ, 380 < m → (¬ 5 ∣ m) → ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime

theorem H1_holds : H1 := by
  intro m hn hN hd
  exact exists_of_range m hn hN hd

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hgt hd
  by_cases hle : m ≤ 380
  · exact h1 m hgt hle hd
  · exact h2 m (Nat.lt_of_not_ge hle) hd

end OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1
