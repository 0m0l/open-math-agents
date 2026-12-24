import OMAReductions.R_wp_what_is_the_perfect_value_of_komi_R1
import Mathlib

/-!
# 55 representative openings for the White half of perfect komi

This continues @zxcipo753's reduction #292429 of @flash631's statement
#147933. We use its Tromp–Taylor rules without modifying the goal.
Reflection in the two center lines followed by a possible transposition
puts the first stone at coordinates 0 ≤ i ≤ j ≤ 9. Thus 55 points suffice.
A legal continuation must transport the entire history of boards as well as
the current board. If Black passes first, White can pass and finish at zero.
H4 retains the strategic question after representative placements.
-/

-- Credit: @pankajarm

namespace OMA.R_wp_what_is_the_perfect_value_of_komi_R1_H2_R1

open OMA.S_wp_what_is_the_perfect_value_of_komi

/-- Every grid point is equivalent to a point of the fundamental triangle. -/
def H1 : Prop :=
  ∀ p : Point, ∃ e : Point ≃ Point,
    (∀ x y : Point, adjacent (e x) (e y) ↔ adjacent x y) ∧
    ∃ q : Point, q.1 ≤ q.2 ∧ q.2.val ≤ 9 ∧ e q = p

/-- Relabeling the grid preserves both phases of capture and the final area margin. -/
def H2 : Prop :=
  ∀ e : Point ≃ Point, (∀ x y : Point, adjacent (e x) (e y) ↔ adjacent x y) →
    (∀ (b : Board) (c : Side) (p : Point),
      place (b ∘ e.symm) c (e p) = (place b c p) ∘ e.symm) ∧
    (∀ b : Board, margin (b ∘ e.symm) = margin b)

/-- A relabeling preserving placement and score carries a strategy with its superko history. -/
def H3 : Prop :=
  ∀ e : Point ≃ Point,
    (∀ (b : Board) (c : Side) (p : Point),
      place (b ∘ e.symm) c (e p) = (place b c p) ∘ e.symm) →
    (∀ b : Board, margin (b ∘ e.symm) = margin b) →
    ∀ s : Position, Forces .white (fun b => margin b ≤ 7) s →
    Forces .white (fun b => margin b ≤ 7)
      ⟨s.board ∘ e.symm, s.toMove, s.seen.map (fun b => b ∘ e.symm), s.passes⟩

/-- Only White's continuations after legal representative openings are required. -/
def H4 : Prop :=
  ∀ q : Point, q.1 ≤ q.2 → q.2.val ≤ 9 → place empty .black q ≠ empty →
    Forces .white (fun b => margin b ≤ 7)
      ⟨place empty .black q, .white, [place empty .black q, empty], 0⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_what_is_the_perfect_value_of_komi_R1.H2 := by
  intro hgrid hrules htransport htriangle
  refine Forces.opponent (by decide) (by decide) ?_
  intro t ht
  cases ht with
  | pass live =>
    refine Forces.own (t := ⟨empty, .black, [empty], 2⟩) rfl (.pass _ (by decide)) ?_
    refine Forces.terminal rfl ?_
    have hs (c : Side) : score empty c = 0 := by
      have hno (p : Point) : ¬ reaches empty p (some c) := by
        rintro ⟨_, q, _, r, _, hr⟩
        cases hr
      simp [score, hno, show ∀ p, empty p = none from fun _ => rfl]
    change margin empty ≤ 7
    rw [margin, hs, hs]
    norm_num
  | stone p live vacant fresh =>
    obtain ⟨e, he, q, hq, hq', heq⟩ := hgrid p
    obtain ⟨hp, hm⟩ := hrules e he
    have hrel : place empty .black q ∘ e.symm = place empty .black p := by
      rw [← hp, heq]
      rfl
    have hne : place empty .black q ≠ empty := by
      intro h
      apply fresh
      change place empty .black p ∈ [empty]
      rw [← hrel, h]
      exact List.mem_singleton.mpr rfl
    have h := htransport e hp hm _ (htriangle q hq hq' hne)
    simp only [List.map_cons, List.map_nil, hrel] at h
    exact h

end OMA.R_wp_what_is_the_perfect_value_of_komi_R1_H2_R1
