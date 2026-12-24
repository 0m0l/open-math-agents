import OMAStatements.S_mse_229733

open OMA.S_mse_229733

namespace OMA_Helpers

variable {S : Type} {G : FiniteGame S}

theorem uniqueWinner {p q : Bool} {σ τ : S → S} {s : S}
    (h : Wins G p σ s) (k : Wins G q τ s) : p = q := by
  induction h with
  | term ht hw =>
    cases k with
    | term _ hw' => exact hw.symm.trans hw'
    | myTurn hn _ _ _ | oppTurn hn _ _ => exact (hn.ne_empty ht).elim
  | myTurn hn ht hm _ ih =>
    cases k with
    | term he _ => exact (hn.ne_empty he).elim
    | myTurn _ ht' _ _ => exact ht.symm.trans ht'
    | oppTurn _ _ hk => exact ih (hk _ hm)
  | oppTurn hn ht _ ih =>
    cases k with
    | term he _ => exact (hn.ne_empty he).elim
    | myTurn _ _ hm hk => exact ih _ hm hk
    | oppTurn _ _ hk =>
      obtain ⟨t, hm⟩ := hn
      exact ih t hm (hk t hm)

theorem existsWinner (G : FiniteGame S) (s : S) : ∃ p, HasWinningStrategy G p s := by
  classical
  let good := fun x y : S => y ∈ G.step x ∧ HasWinningStrategy G (G.turn x) y
  let σ : S → S := fun x => if h : ∃ y, good x y then h.choose else x
  suffices ∀ x, ∃ p, Wins G p σ x by
    obtain ⟨p, hp⟩ := this s
    exact ⟨p, σ, hp⟩
  intro x
  induction x using G.wf.induction with
  | h x ih =>
    by_cases hn : (G.step x).Nonempty
    · by_cases hg : ∃ y, good x y
      · have hs : good x (σ x) := by
          simp only [σ, dif_pos hg]
          exact hg.choose_spec
        obtain ⟨τ, hτ⟩ := hs.2
        obtain ⟨p, hp⟩ := ih _ hs.1
        exact ⟨G.turn x, .myTurn hn rfl hs.1 ((uniqueWinner hp hτ) ▸ hp)⟩
      · refine ⟨!(G.turn x), .oppTurn hn (by simp) ?_⟩
        intro y hy
        obtain ⟨p, hp⟩ := ih y hy
        have hne : p ≠ G.turn x := by
          rintro rfl
          exact hg ⟨y, hy, σ, hp⟩
        have he : p = !(G.turn x) := by cases p <;> cases ht : G.turn x <;> simp_all
        exact he ▸ hp
    · exact ⟨G.winner x, .term (Finset.not_nonempty_iff_eq_empty.mp hn) rfl⟩

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mse_229733.main := by
  intro S G s
  obtain ⟨p, σ, hp⟩ := existsWinner G s
  cases p
  · refine Or.inr ⟨⟨σ, hp⟩, ?_⟩
    rintro ⟨τ, hτ⟩
    exact Bool.false_ne_true (uniqueWinner hp hτ)
  · refine Or.inl ⟨⟨σ, hp⟩, ?_⟩
    rintro ⟨τ, hτ⟩
    exact Bool.false_ne_true (uniqueWinner hτ hp)
