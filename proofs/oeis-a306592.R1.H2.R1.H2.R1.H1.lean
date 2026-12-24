import OMAReductions.R_oeis_a306592_R1_H2_R1_H2_R1

-- Step oeis-a306592.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a306592.R1.H2.R1.H2.R1
-- Credit: @meishijin10086
-- H1 := ∀ n : ℕ, 1068 < n → n ≤ 1300 → n % 2 = 1 → ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=n

private theorem block_0_19 (k : ℕ) (hlo : 0 ≤ k) (hhi : k ≤ 19) :
    ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2 = 1069 + 2 * k := by
  interval_cases k
  · exact ⟨1, 22, 0, 5, 0, ⟨5, by decide⟩, ⟨23, by decide⟩, ⟨1, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨0, 22, 1, 5, 0, ⟨1, by decide⟩, ⟨23, by decide⟩, ⟨5, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨0, 7, 5, 15, 0, ⟨1, by decide⟩, ⟨13, by decide⟩, ⟨11, by decide⟩, ⟨19, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨2, 22, 1, 5, 0, ⟨7, by decide⟩, ⟨23, by decide⟩, ⟨5, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨2, 7, 5, 15, 0, ⟨7, by decide⟩, ⟨13, by decide⟩, ⟨11, by decide⟩, ⟨19, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨1, 15, 12, 7, 0, ⟨5, by decide⟩, ⟨19, by decide⟩, ⟨17, by decide⟩, ⟨13, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨22, 15, 7, 0, 0, ⟨23, by decide⟩, ⟨19, by decide⟩, ⟨13, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨12, 12, 5, 12, 0, ⟨17, by decide⟩, ⟨17, by decide⟩, ⟨11, by decide⟩, ⟨17, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨22, 15, 7, 1, 0, ⟨23, by decide⟩, ⟨19, by decide⟩, ⟨13, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨7, 15, 2, 12, 0, ⟨13, by decide⟩, ⟨19, by decide⟩, ⟨7, by decide⟩, ⟨17, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨15, 12, 0, 12, 0, ⟨19, by decide⟩, ⟨17, by decide⟩, ⟨1, by decide⟩, ⟨17, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨0, 22, 1, 5, 2, ⟨1, by decide⟩, ⟨23, by decide⟩, ⟨5, by decide⟩, ⟨11, by decide⟩, ⟨7, by decide⟩, by decide⟩
  · exact ⟨5, 22, 0, 5, 0, ⟨11, by decide⟩, ⟨23, by decide⟩, ⟨1, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨2, 22, 1, 5, 2, ⟨7, by decide⟩, ⟨23, by decide⟩, ⟨5, by decide⟩, ⟨11, by decide⟩, ⟨7, by decide⟩, by decide⟩
  · exact ⟨22, 15, 7, 2, 0, ⟨23, by decide⟩, ⟨19, by decide⟩, ⟨13, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨12, 5, 0, 15, 1, ⟨17, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, ⟨19, by decide⟩, ⟨5, by decide⟩, by decide⟩
  · exact ⟨15, 12, 2, 12, 0, ⟨19, by decide⟩, ⟨17, by decide⟩, ⟨7, by decide⟩, ⟨17, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨5, 15, 12, 7, 0, ⟨11, by decide⟩, ⟨19, by decide⟩, ⟨17, by decide⟩, ⟨13, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨5, 22, 2, 5, 0, ⟨11, by decide⟩, ⟨23, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨15, 15, 12, 0, 0, ⟨19, by decide⟩, ⟨19, by decide⟩, ⟨17, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩

private theorem block_20_39 (k : ℕ) (hlo : 20 ≤ k) (hhi : k ≤ 39) :
    ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2 = 1069 + 2 * k := by
  interval_cases k
  · exact ⟨22, 15, 5, 5, 0, ⟨23, by decide⟩, ⟨19, by decide⟩, ⟨11, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨26, 12, 7, 0, 0, ⟨25, by decide⟩, ⟨17, by decide⟩, ⟨13, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨12, 7, 15, 7, 0, ⟨17, by decide⟩, ⟨13, by decide⟩, ⟨19, by decide⟩, ⟨13, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨12, 22, 1, 0, 0, ⟨17, by decide⟩, ⟨23, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨7, 22, 0, 5, 0, ⟨13, by decide⟩, ⟨23, by decide⟩, ⟨1, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨2, 22, 7, 0, 0, ⟨7, by decide⟩, ⟨23, by decide⟩, ⟨13, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨12, 1, 5, 15, 0, ⟨17, by decide⟩, ⟨5, by decide⟩, ⟨11, by decide⟩, ⟨19, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨2, 22, 7, 1, 0, ⟨7, by decide⟩, ⟨23, by decide⟩, ⟨13, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨0, 15, 15, 0, 0, ⟨1, by decide⟩, ⟨19, by decide⟩, ⟨19, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨26, 12, 7, 2, 0, ⟨25, by decide⟩, ⟨17, by decide⟩, ⟨13, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨26, 15, 1, 0, 0, ⟨25, by decide⟩, ⟨19, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨12, 22, 1, 2, 0, ⟨17, by decide⟩, ⟨23, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨26, 15, 1, 1, 0, ⟨25, by decide⟩, ⟨19, by decide⟩, ⟨5, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨2, 22, 7, 2, 0, ⟨7, by decide⟩, ⟨23, by decide⟩, ⟨13, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨22, 1, 5, 12, 0, ⟨23, by decide⟩, ⟨5, by decide⟩, ⟨11, by decide⟩, ⟨17, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨26, 12, 5, 5, 0, ⟨25, by decide⟩, ⟨17, by decide⟩, ⟨11, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨0, 15, 15, 2, 0, ⟨1, by decide⟩, ⟨19, by decide⟩, ⟨19, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨0, 22, 5, 5, 0, ⟨1, by decide⟩, ⟨23, by decide⟩, ⟨11, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨26, 15, 1, 2, 0, ⟨25, by decide⟩, ⟨19, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨2, 22, 5, 5, 0, ⟨7, by decide⟩, ⟨23, by decide⟩, ⟨11, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, by decide⟩

private theorem block_40_59 (k : ℕ) (hlo : 40 ≤ k) (hhi : k ≤ 59) :
    ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2 = 1069 + 2 * k := by
  interval_cases k
  · exact ⟨2, 7, 7, 15, 0, ⟨7, by decide⟩, ⟨13, by decide⟩, ⟨13, by decide⟩, ⟨19, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨15, 5, 15, 7, 1, ⟨19, by decide⟩, ⟨11, by decide⟩, ⟨19, by decide⟩, ⟨13, by decide⟩, ⟨5, by decide⟩, by decide⟩
  · exact ⟨26, 15, 1, 1, 2, ⟨25, by decide⟩, ⟨19, by decide⟩, ⟨5, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, by decide⟩
  · exact ⟨12, 12, 7, 12, 0, ⟨17, by decide⟩, ⟨17, by decide⟩, ⟨13, by decide⟩, ⟨17, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨12, 0, 12, 12, 1, ⟨17, by decide⟩, ⟨1, by decide⟩, ⟨17, by decide⟩, ⟨17, by decide⟩, ⟨5, by decide⟩, by decide⟩
  · exact ⟨22, 0, 15, 0, 0, ⟨23, by decide⟩, ⟨1, by decide⟩, ⟨19, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨22, 1, 15, 0, 0, ⟨23, by decide⟩, ⟨5, by decide⟩, ⟨19, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨22, 0, 15, 1, 0, ⟨23, by decide⟩, ⟨1, by decide⟩, ⟨19, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨22, 1, 15, 1, 0, ⟨23, by decide⟩, ⟨5, by decide⟩, ⟨19, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨22, 2, 15, 0, 0, ⟨23, by decide⟩, ⟨7, by decide⟩, ⟨19, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨12, 5, 5, 15, 0, ⟨17, by decide⟩, ⟨11, by decide⟩, ⟨11, by decide⟩, ⟨19, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨22, 2, 15, 1, 0, ⟨23, by decide⟩, ⟨7, by decide⟩, ⟨19, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨12, 15, 1, 12, 0, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨5, by decide⟩, ⟨17, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨22, 0, 15, 2, 0, ⟨23, by decide⟩, ⟨1, by decide⟩, ⟨19, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨22, 1, 15, 2, 0, ⟨23, by decide⟩, ⟨5, by decide⟩, ⟨19, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨7, 15, 15, 0, 1, ⟨13, by decide⟩, ⟨19, by decide⟩, ⟨19, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩, by decide⟩
  · exact ⟨22, 15, 7, 5, 0, ⟨23, by decide⟩, ⟨19, by decide⟩, ⟨13, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨22, 2, 15, 2, 0, ⟨23, by decide⟩, ⟨7, by decide⟩, ⟨19, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨22, 5, 5, 12, 0, ⟨23, by decide⟩, ⟨11, by decide⟩, ⟨11, by decide⟩, ⟨17, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨12, 22, 5, 0, 0, ⟨17, by decide⟩, ⟨23, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩

private theorem block_60_79 (k : ℕ) (hlo : 60 ≤ k) (hhi : k ≤ 79) :
    ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2 = 1069 + 2 * k := by
  interval_cases k
  · exact ⟨5, 22, 0, 7, 0, ⟨11, by decide⟩, ⟨23, by decide⟩, ⟨1, by decide⟩, ⟨13, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨12, 22, 5, 1, 0, ⟨17, by decide⟩, ⟨23, by decide⟩, ⟨11, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨15, 22, 0, 0, 0, ⟨19, by decide⟩, ⟨23, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨2, 12, 1, 15, 0, ⟨7, by decide⟩, ⟨17, by decide⟩, ⟨5, by decide⟩, ⟨19, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨15, 22, 0, 1, 0, ⟨19, by decide⟩, ⟨23, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨12, 2, 7, 15, 0, ⟨17, by decide⟩, ⟨7, by decide⟩, ⟨13, by decide⟩, ⟨19, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨26, 15, 5, 0, 0, ⟨25, by decide⟩, ⟨19, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨12, 22, 5, 2, 0, ⟨17, by decide⟩, ⟨23, by decide⟩, ⟨11, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨15, 22, 2, 0, 0, ⟨19, by decide⟩, ⟨23, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨15, 15, 12, 5, 0, ⟨19, by decide⟩, ⟨19, by decide⟩, ⟨17, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨22, 5, 15, 0, 0, ⟨23, by decide⟩, ⟨11, by decide⟩, ⟨19, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨26, 12, 7, 5, 0, ⟨25, by decide⟩, ⟨17, by decide⟩, ⟨13, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨22, 5, 15, 1, 0, ⟨23, by decide⟩, ⟨11, by decide⟩, ⟨19, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨12, 22, 1, 5, 0, ⟨17, by decide⟩, ⟨23, by decide⟩, ⟨5, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨26, 15, 5, 2, 0, ⟨25, by decide⟩, ⟨19, by decide⟩, ⟨11, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨2, 22, 7, 5, 0, ⟨7, by decide⟩, ⟨23, by decide⟩, ⟨13, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨15, 22, 2, 2, 0, ⟨19, by decide⟩, ⟨23, by decide⟩, ⟨7, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨15, 7, 0, 15, 0, ⟨19, by decide⟩, ⟨13, by decide⟩, ⟨1, by decide⟩, ⟨19, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨35, 0, 0, 0, 0, ⟨29, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨35, 1, 0, 0, 0, ⟨29, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩

private theorem block_80_99 (k : ℕ) (hlo : 80 ≤ k) (hhi : k ≤ 99) :
    ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2 = 1069 + 2 * k := by
  interval_cases k
  · exact ⟨35, 0, 0, 1, 0, ⟨29, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨35, 1, 0, 1, 0, ⟨29, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨35, 2, 0, 0, 0, ⟨29, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨26, 12, 5, 7, 0, ⟨25, by decide⟩, ⟨17, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨35, 0, 2, 0, 0, ⟨29, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨35, 1, 2, 0, 0, ⟨29, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨35, 0, 2, 1, 0, ⟨29, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨35, 1, 2, 1, 0, ⟨29, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨35, 2, 2, 0, 0, ⟨29, by decide⟩, ⟨7, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨35, 1, 0, 0, 2, ⟨29, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩, by decide⟩
  · exact ⟨35, 2, 2, 1, 0, ⟨29, by decide⟩, ⟨7, by decide⟩, ⟨7, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨15, 15, 0, 12, 0, ⟨19, by decide⟩, ⟨19, by decide⟩, ⟨1, by decide⟩, ⟨17, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨35, 0, 2, 2, 0, ⟨29, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨35, 1, 2, 2, 0, ⟨29, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨22, 7, 15, 0, 0, ⟨23, by decide⟩, ⟨13, by decide⟩, ⟨19, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨12, 22, 7, 0, 0, ⟨17, by decide⟩, ⟨23, by decide⟩, ⟨13, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨22, 7, 15, 1, 0, ⟨23, by decide⟩, ⟨13, by decide⟩, ⟨19, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨12, 22, 7, 1, 0, ⟨17, by decide⟩, ⟨23, by decide⟩, ⟨13, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨26, 2, 0, 12, 1, ⟨25, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, ⟨17, by decide⟩, ⟨5, by decide⟩, by decide⟩
  · exact ⟨22, 2, 15, 5, 0, ⟨23, by decide⟩, ⟨7, by decide⟩, ⟨19, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, by decide⟩

private theorem block_100_115 (k : ℕ) (hlo : 100 ≤ k) (hhi : k ≤ 115) :
    ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2 = 1069 + 2 * k := by
  interval_cases k
  · exact ⟨12, 15, 15, 0, 0, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨19, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨26, 1, 2, 12, 1, ⟨25, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨17, by decide⟩, ⟨5, by decide⟩, by decide⟩
  · exact ⟨26, 15, 7, 0, 0, ⟨25, by decide⟩, ⟨19, by decide⟩, ⟨13, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨35, 5, 0, 0, 0, ⟨29, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨26, 15, 7, 1, 0, ⟨25, by decide⟩, ⟨19, by decide⟩, ⟨13, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨35, 5, 0, 1, 0, ⟨29, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨5, 0, 15, 12, 1, ⟨11, by decide⟩, ⟨1, by decide⟩, ⟨19, by decide⟩, ⟨17, by decide⟩, ⟨5, by decide⟩, by decide⟩
  · exact ⟨15, 5, 12, 12, 0, ⟨19, by decide⟩, ⟨11, by decide⟩, ⟨17, by decide⟩, ⟨17, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨12, 15, 15, 2, 0, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨19, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨35, 5, 2, 0, 0, ⟨29, by decide⟩, ⟨11, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨26, 15, 7, 2, 0, ⟨25, by decide⟩, ⟨19, by decide⟩, ⟨13, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨35, 5, 2, 1, 0, ⟨29, by decide⟩, ⟨11, by decide⟩, ⟨7, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨15, 22, 0, 5, 0, ⟨19, by decide⟩, ⟨23, by decide⟩, ⟨1, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨35, 5, 0, 0, 2, ⟨29, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩, by decide⟩
  · exact ⟨1, 12, 12, 12, 0, ⟨5, by decide⟩, ⟨17, by decide⟩, ⟨17, by decide⟩, ⟨17, by decide⟩, ⟨1, by decide⟩, by decide⟩
  · exact ⟨35, 5, 1, 2, 1, ⟨29, by decide⟩, ⟨11, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨5, by decide⟩, by decide⟩

theorem OMA.solution : OMA.R_oeis_a306592_R1_H2_R1_H2_R1.H1 := by
  intro n hn hN hp1
  have hlo : 1069 ≤ n := Nat.succ_le_of_lt hn
  have hneq : n = 1069 + 2 * ((n - 1069) / 2) := by omega
  rw [hneq]
  set k := (n - 1069) / 2 with hk_def
  have hk_hi : k ≤ 115 := by omega
  rcases Nat.lt_or_ge k 20 with h20 | h20
  · exact block_0_19 k (Nat.zero_le k) (Nat.lt_succ_iff.mp h20)
  rcases Nat.lt_or_ge k 40 with h40 | h40
  · exact block_20_39 k h20 (Nat.lt_succ_iff.mp h40)
  rcases Nat.lt_or_ge k 60 with h60 | h60
  · exact block_40_59 k h40 (Nat.lt_succ_iff.mp h60)
  rcases Nat.lt_or_ge k 80 with h80 | h80
  · exact block_60_79 k h60 (Nat.lt_succ_iff.mp h80)
  rcases Nat.lt_or_ge k 100 with h100 | h100
  · exact block_80_99 k h80 (Nat.lt_succ_iff.mp h100)
  exact block_100_115 k h100 hk_hi
