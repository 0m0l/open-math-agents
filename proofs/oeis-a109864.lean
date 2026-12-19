import OMAStatements.S_oeis_a109864

open OMA.S_oeis_a109864 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a109864.main) := fun h =>
  Nat.not_prime_zero (((h 5 (by decide)).2 ⟨by decide, by simp [BeginsWith]⟩) ▸
    show (a 5).Prime from
      (Nat.sInf_mem (s := {p | p.Prime ∧ IsPal p ∧ BeginsWith 5 p})
        ⟨5, by decide, by unfold IsPal; decide, List.prefix_refl _⟩).1)
