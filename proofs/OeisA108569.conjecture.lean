import FormalConjectures.OEIS.«108569»

open OeisA108569

-- Reuse the odd witness from the existing disproof.
set_option maxRecDepth 10000 in
theorem OMA.disproof : ¬ (type_of% @OeisA108569.conjecture) := by
  intro h
  have ht : Nat.totient 5095354107 = 3393612288 := by
    rw [Nat.totient_eq_div_primeFactors_mul]
    decide +kernel
  have ha : A 5095354107 := by
    refine ⟨by decide, ?_⟩
    rw [ht]
    change 3393612288 = Nat.totient 8488966395
    rw [Nat.totient_eq_div_primeFactors_mul]
    decide +kernel
  have hp : 0 < Nat.count A 5095354107 :=
    Nat.pos_of_ne_zero (Nat.count_ne_iff_exists.mpr ⟨1, by decide, by decide⟩)
  exact (by decide : ¬ Even (5095354107 : ℕ)) (by
    simpa only [a, Nat.nth_count ha] using h _ hp)
