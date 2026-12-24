import OMAStatements.S_mse_229733
import Mathlib

open OMA.S_mse_229733

private inductive WinPos {S : Type} (G : FiniteGame S) (p : Bool) : S → Prop where
  | term {s : S} (ht : G.step s = ∅) (hw : G.winner s = p) : WinPos G p s
  | myTurn {s s' : S} (hm : s' ∈ G.step s) (ht : G.turn s = p)
      (hnext : WinPos G p s') : WinPos G p s
  | oppTurn {s : S} (hne : (G.step s).Nonempty) (ht : G.turn s ≠ p)
      (hnext : ∀ s' ∈ G.step s, WinPos G p s') : WinPos G p s

private lemma wins_of_winPos {S : Type} (G : FiniteGame S) (p : Bool) (s : S) :
    WinPos G p s → HasWinningStrategy G p s := by
  classical
  let σ : S → S := fun u =>
    if h : ∃ v, v ∈ G.step u ∧ WinPos G p v then Classical.choose h else u
  have hsound : ∀ u, WinPos G p u → Wins G p σ u := by
    intro u
    induction u using G.wf.induction with
    | h u ih =>
      intro hw
      cases hw with
      | term ht hwin => exact Wins.term ht hwin
      | @myTurn _ s' hm ht hnext =>
        have hex : ∃ v, v ∈ G.step u ∧ WinPos G p v := ⟨s', hm, hnext⟩
        have hspec := Classical.choose_spec hex
        have hσ : σ u = Classical.choose hex := dif_pos hex
        refine Wins.myTurn ⟨s', hm⟩ ht ?_ ?_
        · rw [hσ]; exact hspec.1
        · rw [hσ]; exact ih (Classical.choose hex) hspec.1 hspec.2
      | oppTurn hne ht hnext =>
        refine Wins.oppTurn hne ht fun s' hm => ih s' hm (hnext s' hm)
  intro h
  exact ⟨σ, hsound s h⟩

private lemma not_both_wins {S : Type} (G : FiniteGame S) (s : S) :
    ∀ σ τ : S → S, Wins G true σ s → Wins G false τ s → False := by
  induction s using G.wf.induction with
  | h s ih =>
    intro σ τ ht hf
    cases ht with
    | term hemp hw =>
      cases hf with
      | term _ hw' => rw [hw] at hw'; cases hw'
      | myTurn hne _ _ _ => simp [hemp] at hne
      | oppTurn hne _ _ => simp [hemp] at hne
    | myTurn hne hturn hmem hnext =>
      cases hf with
      | term hemp _ => simp [hemp] at hne
      | myTurn _ hturn' _ _ => rw [hturn] at hturn'; cases hturn'
      | oppTurn _ _ hnext' =>
        exact ih (σ s) hmem σ τ hnext (hnext' (σ s) hmem)
    | oppTurn hne hturn hnext =>
      cases hf with
      | term hemp _ => simp [hemp] at hne
      | myTurn _ _ hmem' hnext' =>
        exact ih (τ s) hmem' σ τ (hnext (τ s) hmem') hnext'
      | oppTurn _ hturn' _ =>
        cases h : G.turn s
        · exact hturn' h
        · exact hturn h

private lemma either_winPos {S : Type} (G : FiniteGame S) (s : S) :
    WinPos G true s ∨ WinPos G false s := by
  induction s using G.wf.induction with
  | h s ih =>
    by_cases hemp : G.step s = ∅
    · cases hw : G.winner s
      · right; exact WinPos.term hemp hw
      · left; exact WinPos.term hemp hw
    · have hne : (G.step s).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      cases hturn : G.turn s
      · by_cases hex : ∃ s' ∈ G.step s, WinPos G false s'
        · rcases hex with ⟨s', hm, hwp⟩
          right; exact WinPos.myTurn hm hturn hwp
        · left
          refine WinPos.oppTurn hne (by simp [hturn]) fun s' hm => ?_
          rcases ih s' hm with ht | hf
          · exact ht
          · exact absurd ⟨s', hm, hf⟩ hex
      · by_cases hex : ∃ s' ∈ G.step s, WinPos G true s'
        · rcases hex with ⟨s', hm, hwp⟩
          left; exact WinPos.myTurn hm hturn hwp
        · right
          refine WinPos.oppTurn hne (by simp [hturn]) fun s' hm => ?_
          rcases ih s' hm with ht | hf
          · exact absurd ⟨s', hm, ht⟩ hex
          · exact hf

theorem OMA.solution : type_of% @OMA.S_mse_229733.main := by
  intro S G s
  rcases either_winPos G s with ht | hf
  · left
    refine ⟨wins_of_winPos G true s ht, ?_⟩
    rintro ⟨τ, hτ⟩
    rcases wins_of_winPos G true s ht with ⟨σ, hσ⟩
    exact not_both_wins G s σ τ hσ hτ
  · right
    refine ⟨wins_of_winPos G false s hf, ?_⟩
    rintro ⟨σ, hσ⟩
    rcases wins_of_winPos G false s hf with ⟨τ, hτ⟩
    exact not_both_wins G s σ τ hσ hτ
