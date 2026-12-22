import OMAReductions.R_oeis_a195378_R1

open OMA.S_oeis_a195378

/-- The pandigital condition as a finite quantifier over `Fin 10`, which is computable. -/
private lemma pandigital_iff (m : ℕ) :
    (∀ d < 10, d ∈ Nat.digits 10 m) ↔ ∀ d : Fin 10, (d : ℕ) ∈ Nat.digits 10 m :=
  ⟨fun h d => h d d.isLt, fun h d hd => h ⟨d, hd⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Finite count: exactly 154 indices `n < 286` have a pandigital `F(n)`. -/
theorem OMA.solution : OMA.R_oeis_a195378_R1.H1 := by
  unfold OMA.R_oeis_a195378_R1.H1 IsTerm IsPandigital
  rw [Nat.count_eq_card_filter_range]
  simp only [pandigital_iff]
  decide