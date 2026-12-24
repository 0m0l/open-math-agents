import OMAStatements.S_mo_84004

open OMA.S_mo_84004

theorem OMA.solution : type_of% @OMA.S_mo_84004.main := by
  intro h n
  have moments (m : ℕ) (p : H) : avg h m radial p = radial p + 2*m*h^2 ∧
      avg h m areaSq p = areaSq p + m*h^2*radial p + m*((m:ℝ)-1)*h^4 := by
    induction m generalizing p with
    | zero => simp [avg]
    | succ m ih =>
      constructor
      · simp only [avg, fun q => (ih q).1, Nat.cast_succ]
        simp only [radial, prod]
        ring
      · simp only [avg, fun q => (ih q).2, Nat.cast_succ]
        simp only [areaSq, radial, prod]
        ring
  refine ⟨moments n, fun e => ?_⟩
  have hn : (n:ℝ) ≠ 0 := by intro z; simp [z] at e
  rw [(moments n _).2]
  simp only [areaSq, radial]
  calc
    _ = ((n:ℝ)-1) / n * ((n:ℝ)*h^2)^2 := by field_simp; ring
    _ = _ := by rw [e]; field_simp
