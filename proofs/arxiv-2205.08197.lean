import OMAStatements.S_arxiv_2205_08197

open OMA.S_arxiv_2205_08197 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2205_08197.main := by
  intro n ξ₁ ξ₂ e₃ e₄ e₅ e₆ X Y h3 h4 h5 h6 _ _
  have key : ∀ u v : ℤ, X = 10*v - 5*e₅ - 2*e₆ → Y = -390*u + 300*v + shift e₃ e₄ e₅ e₆ →
      (linking u v e₃ e₄ e₅ e₆ = 1 - 4*n ↔ 3*X^2 - Y^2 = 26 - 1560*n) := by
    intro u v hX hY
    have hid : 3*X^2 - Y^2 = 390 * linking u v e₃ e₄ e₅ e₆ - 364 := by
      subst hX hY; unfold linking shift
      linear_combination (-130) * h3 + 39 * h4 - 195 * h5 - 78 * h6
    rw [hid]; constructor <;> intro h <;> linarith
  simp only
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hc, hL, hX, hY⟩, _⟩
    simp only at hc hL hX hY
    have hv : (X + 5*e₅ + 2*e₆) / 10 = v := by rw [hX]; omega
    have hnum : 300 * v + shift e₃ e₄ e₅ e₆ - Y = 390 * u := by rw [hY]; ring
    rw [hv, hnum]
    refine ⟨(key u v hX hY).1 hL, ⟨v, by rw [hX]; ring⟩, ⟨u, rfl⟩, ?_⟩
    rw [Int.mul_ediv_cancel_left _ (by norm_num)]; exact hc
  · rintro ⟨hP, hd10, hd390, hc⟩
    set v := (X + 5*e₅ + 2*e₆) / 10 with hvdef
    set u := (300*v + shift e₃ e₄ e₅ e₆ - Y) / 390 with hudef
    have hX : X = 10*v - 5*e₅ - 2*e₆ := by
      have := Int.mul_ediv_cancel' hd10; rw [← hvdef] at this; linarith
    have hY : Y = -390*u + 300*v + shift e₃ e₄ e₅ e₆ := by
      have := Int.mul_ediv_cancel' hd390; rw [← hudef] at this; linarith
    refine ⟨(u, v), ⟨hc, (key u v hX hY).2 hP, hX, hY⟩, ?_⟩
    rintro ⟨u', v'⟩ ⟨_, _, hX', hY'⟩
    simp only at hX' hY'
    have hv' : v' = v := by omega
    subst hv'
    have : u' = u := by omega
    rw [this]
