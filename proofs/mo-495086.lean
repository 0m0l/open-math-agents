import OMAStatements.S_mo_495086
-- Upstream: lefttosolve statements/mo-495086.lean (declaration OMA.S_mo_495086.main)
-- Credit: @TataSatyaPratheek
-- Idea: `Noncongruence` demands, for N = 1, an element not congruent to 1 mod 1, but every
-- integer congruence modulo 1 holds; so no `HeckeSubstituteData` exists.
open OMA.S_mo_495086 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495086.main) := by
  rintro ⟨D, _⟩
  obtain ⟨γ, _, hγ⟩ := D.noncong 1 Nat.one_pos
  apply hγ
  intro i j
  rw [Nat.cast_one]
  exact Int.modEq_one
