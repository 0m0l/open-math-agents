import OMAStatements.S_mo_243357

open OMA.S_mo_243357

theorem OMA.solution : type_of% @OMA.S_mo_243357.main := by
  let f : ℕ → ℤ := fun k => F (7 * (k : ℤ) + 1) 7
  have hf : StrictMono f := by
    intro a b hab
    have hab' : (a : ℤ) < (b : ℤ) := by exact_mod_cast hab
    have h : 7 * (a : ℤ) + 1 < 7 * (b : ℤ) + 1 := by omega
    have h0 : 0 ≤ 7 * (a : ℤ) + 1 := by positivity
    have h2 := pow_lt_pow_left₀ h h0 (n := 2) (by decide)
    have h3 := pow_lt_pow_left₀ h h0 (n := 3) (by decide)
    have h4 := pow_lt_pow_left₀ h h0 (n := 4) (by decide)
    change F (7 * (a : ℤ) + 1) 7 < F (7 * (b : ℤ) + 1) 7
    unfold F
    nlinarith only [h, h2, h3, h4]
  apply Set.infinite_of_injective_forall_mem hf.injective
  intro k
  change PrimitivelyRep F (f k) ∧ PrimitivelyRep G (f k)
  constructor
  · refine ⟨7 * (k : ℤ) + 1, 7, ⟨1, -(k : ℤ), ?_⟩, rfl⟩
    ring
  · refine ⟨7 * (7 * (k : ℤ) + 1), 1, ⟨0, 1, by ring⟩, ?_⟩
    dsimp [f, F, G]
    ring
