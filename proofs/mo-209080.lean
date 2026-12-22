import OMAStatements.S_mo_209080

namespace OMA.X_mo_209080

open OMA.S_mo_209080

private theorem signed (x y : ℝ) (h : x^2 = y^2) :
    x = sign (decide (x = y)) * y := by
  by_cases he : x = y
  · simp [he, sign]
  · have hn := (sq_eq_sq_iff_eq_or_eq_neg.1 h).resolve_left he
    simp [sign, hn]

private theorem pieces {m d : ℕ} (X : Samples m d) :
    feasible X ↔ ∃ σ τ, signPiece σ τ X := by
  constructor
  · intro h
    refine ⟨fun i ↦ decide (firstDiff X i = firstDiff X 0),
      fun i ↦ decide (secondDiff X i = secondDiff X 0), fun i ↦ ?_⟩
    exact ⟨signed _ _ (h i 0).1, signed _ _ (h i 0).2⟩
  · rintro ⟨σ, τ, h⟩ i j
    have hs (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]
    rw [(h i).1, (h i).2, (h j).1, (h j).2]
    simp [mul_pow, hs]

end OMA.X_mo_209080

open OMA.X_mo_209080

theorem OMA.solution : type_of% @OMA.S_mo_209080.main := by
  intro m d Z X
  constructor
  · rintro ⟨hX, hopt⟩
    exact ⟨(pieces X).1 hX, fun σ τ Y hY ↦ hopt Y ((pieces Y).2 ⟨σ, τ, hY⟩)⟩
  · rintro ⟨hX, hopt⟩
    refine ⟨(pieces X).2 hX, fun Y hY ↦ ?_⟩
    obtain ⟨σ, τ, hY⟩ := (pieces Y).1 hY
    exact hopt σ τ Y hY
