import OMAStatements.S_oeis_a058249
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a058249.main := by
  intro n hn
  classical
  have hx : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hex : ∃ p, Nat.Prime p ∧ 2 ^ n ≤ p := by
    obtain ⟨p, h1, h2⟩ := Nat.exists_infinite_primes (2 ^ n)
    exact ⟨p, h2, h1⟩
  set p := Nat.find hex with hpdef
  have hp : Nat.Prime p ∧ 2 ^ n ≤ p := Nat.find_spec hex
  set q := Nat.findGreatest Nat.Prime (2 ^ n) with hqdef
  have hq : Nat.Prime q := Nat.findGreatest_spec (P := Nat.Prime) hx Nat.prime_two
  have hqle : q ≤ 2 ^ n := Nat.findGreatest_le _
  have hpmin : ∀ r, Nat.Prime r → 2 ^ n ≤ r → p ≤ r := fun r h1 h2 => Nat.find_min' hex ⟨h1, h2⟩
  have hqmax : ∀ r, Nat.Prime r → r ≤ 2 ^ n → r ≤ q := fun r h1 h2 => Nat.le_findGreatest h2 h1
  refine ⟨p - q, ⟨p, q, hp.1, hq, rfl, hqle, hp.2, hpmin, hqmax⟩, ?_⟩
  rintro e ⟨p', q', hp', hq', he, hq'le, hp'le, hp'min, hq'max⟩
  have h1 : p' = p := le_antisymm (hp'min p hp.1 hp.2) (hpmin p' hp' hp'le)
  have h2 : q' = q := le_antisymm (hqmax q' hq' hq'le) (hq'max q hq hqle)
  rw [he, h1, h2]
