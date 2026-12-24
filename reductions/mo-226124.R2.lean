import OMAStatements.S_mo_226124

/-! Credit: @bigdegenenergy.

Try the opening `(1,2,0)`. Four replies at height zero allow an immediate
cut to a full two-row strip. The remaining replies are a separate obligation.
-/

namespace OMA.R_mo_226124_R2

open OMA.S_mo_226124 (Cell chomp Wins)

/-- The full `1 × 2 × ω` strip is losing, in the constructive sense that
    each non-poison move from it gives a winning board. -/
def H1 : Prop :=
  ∀ d : Cell, d ∈ {p : Cell | p.1 = 0 ∧ p.2.1 ≤ 1} → d ≠ (0, 0, 0) →
    Wins (chomp {p : Cell | p.1 = 0 ∧ p.2.1 ≤ 1} d)

/-- All legal, non-poison replies not handled by the strip argument. -/
def H2 : Prop :=
  ∀ d : Cell, d ∈ chomp Set.univ (1, 2, 0) → d ≠ (0, 0, 0) →
    d ≠ (1, 0, 0) → d ≠ (0, 1, 0) → d ≠ (0, 2, 0) → d ≠ (2, 0, 0) →
    Wins (chomp (chomp Set.univ (1, 2, 0)) d)

theorem swap_chomp (S : Set Cell) (c : Cell) :
    {p : Cell | (p.2.1, p.1, p.2.2) ∈ chomp S c} =
    chomp {p : Cell | (p.2.1, p.1, p.2.2) ∈ S} (c.2.1, c.1, c.2.2) := by
  ext p
  simp only [chomp, Set.mem_ofPred_eq, Set.mem_sdiff]
  tauto

private theorem wins_swap {S : Set Cell} (h : Wins S) :
    Wins {p : Cell | (p.2.1, p.1, p.2.2) ∈ S} := by
  induction h with
  | @move S c hc hne _ ih =>
    refine Wins.move (c.2.1, c.1, c.2.2) hc ?_ ?_
    · intro e
      apply hne
      simpa using (congrArg (fun p : Cell => (p.2.1, p.1, p.2.2)) e)
    · intro d hd hdne
      have hd' : (d.2.1, d.1, d.2.2) ∈ chomp S c := by
        change d ∈ {p : Cell | (p.2.1, p.1, p.2.2) ∈ chomp S c}
        rwa [swap_chomp]
      have hn' : (d.2.1, d.1, d.2.2) ≠ ((0, 0, 0) : Cell) := by
        intro e
        apply hdne
        simpa using (congrArg (fun p : Cell => (p.2.1, p.1, p.2.2)) e)
      simpa only [swap_chomp] using ih _ hd' hn'

private theorem flipped_strip (h : H1) (d : Cell)
    (hd : d ∈ {p : Cell | p.2.1 = 0 ∧ p.1 ≤ 1}) (hne : d ≠ (0, 0, 0)) :
    Wins (chomp {p : Cell | p.2.1 = 0 ∧ p.1 ≤ 1} d) := by
  have hn' : (d.2.1, d.1, d.2.2) ≠ ((0, 0, 0) : Cell) := by
    intro e
    apply hne
    simpa using (congrArg (fun p : Cell => (p.2.1, p.1, p.2.2)) e)
  rcases d with ⟨i, j, k⟩
  simpa only [swap_chomp, Set.mem_ofPred_eq] using wins_swap (h (j, i, k) hd hn')

private theorem trim_first :
    chomp (chomp (chomp (Set.univ : Set Cell) (1, 2, 0)) (1, 0, 0)) (0, 2, 0) =
      {p : Cell | p.1 = 0 ∧ p.2.1 ≤ 1} := by
  ext ⟨i, j, k⟩
  fin_cases i <;> fin_cases j <;> simp [chomp]

private theorem trim_second :
    chomp (chomp (chomp (Set.univ : Set Cell) (1, 2, 0)) (0, 1, 0)) (2, 0, 0) =
      {p : Cell | p.2.1 = 0 ∧ p.1 ≤ 1} := by
  ext ⟨i, j, k⟩
  fin_cases i <;> fin_cases j <;> simp [chomp]

private theorem trim_third :
    chomp (chomp (chomp (Set.univ : Set Cell) (1, 2, 0)) (0, 2, 0)) (1, 0, 0) =
      {p : Cell | p.1 = 0 ∧ p.2.1 ≤ 1} := by
  ext ⟨i, j, k⟩
  fin_cases i <;> fin_cases j <;> simp [chomp]

private theorem trim_fourth :
    chomp (chomp (chomp (Set.univ : Set Cell) (1, 2, 0)) (2, 0, 0)) (0, 1, 0) =
      {p : Cell | p.2.1 = 0 ∧ p.1 ≤ 1} := by
  ext ⟨i, j, k⟩
  fin_cases i <;> fin_cases j <;> simp [chomp]

/-- In each of the four cases, the exhibited countermove leaves a full strip.
    The strip result supplies the continuation after every further reply. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_226124.main := by
  intro strip remainder
  refine Wins.move (1, 2, 0) (Set.mem_univ _) (by decide) ?_
  intro d hd hne
  by_cases h₁ : d = (1, 0, 0)
  · subst d
    refine Wins.move (0, 2, 0) (by simp [chomp]) (by decide) ?_
    rw [trim_first]
    exact strip
  by_cases h₂ : d = (0, 1, 0)
  · subst d
    refine Wins.move (2, 0, 0) (by simp [chomp]) (by decide) ?_
    rw [trim_second]
    exact flipped_strip strip
  by_cases h₃ : d = (0, 2, 0)
  · subst d
    refine Wins.move (1, 0, 0) (by simp [chomp]) (by decide) ?_
    rw [trim_third]
    exact strip
  by_cases h₄ : d = (2, 0, 0)
  · subst d
    refine Wins.move (0, 1, 0) (by simp [chomp]) (by decide) ?_
    rw [trim_fourth]
    exact flipped_strip strip
  exact remainder d hd hne h₁ h₂ h₃ h₄

end OMA.R_mo_226124_R2
