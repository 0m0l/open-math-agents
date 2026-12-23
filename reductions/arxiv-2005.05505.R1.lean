import OMAStatements.S_arxiv_2005_05505
import Mathlib

/-!
# Avoidable palindromes with isolated centers

Square factors are handled by a square-free word. A remaining palindrome
has odd length. The published doubled-pattern and parity criteria then
leave square-free palindromes with an isolated center whose variables
each occur at positions of just one parity.
-/

namespace OMA.R_arxiv_2005_05505_R1

open OMA.S_arxiv_2005_05505

private def HasSquare (p : List ℕ) : Prop :=
  ∃ a b c : List ℕ, b ≠ [] ∧ p = a ++ b ++ b ++ c

private def Doubled (p : List ℕ) : Prop :=
  ∀ x ∈ p, 2 ≤ p.count x

private def ParitySeparated (p : List ℕ) : Prop :=
  ∀ (i j : ℕ) (hi : i < p.length) (hj : j < p.length),
    p[i] = p[j] → i % 2 = j % 2

private def IsolatedCenter (p : List ℕ) : Prop :=
  ∃ (a : List ℕ) (x : ℕ), p = a ++ [x] ++ a.reverse ∧ x ∉ a

private theorem palindrome_shape {p : List ℕ} (h : p.Palindrome) :
    (∃ a : List ℕ, p = a ++ a.reverse) ∨
      ∃ (a : List ℕ) (x : ℕ), p = a ++ [x] ++ a.reverse := by
  induction h with
  | nil => exact Or.inl ⟨[], rfl⟩
  | singleton x => exact Or.inr ⟨[], x, rfl⟩
  | cons_concat x _ ih =>
    rcases ih with ⟨a, ha⟩ | ⟨a, y, ha⟩
    · exact Or.inl ⟨x :: a, by simp [ha, List.append_assoc]⟩
    · exact Or.inr ⟨x :: a, y, by simp [ha, List.append_assoc]⟩

private theorem empty_unavoidable : ¬ Avoidable [] := by
  rintro ⟨k, w, hw⟩
  apply hw
  exact ⟨fun _ ↦ [], by simp, 0, by simp⟩

private theorem even_has_square (a : List ℕ) (ha : a ≠ []) : HasSquare (a ++ a.reverse) := by
  cases a using List.reverseRecOn with
  | nil => exact (ha rfl).elim
  | append_singleton b x =>
    exact ⟨b, [x], b.reverse, by simp, by simp [List.append_assoc]⟩

private theorem repeated_center_doubled (a : List ℕ) (x : ℕ) (hx : x ∈ a) :
    Doubled (a ++ [x] ++ a.reverse) := by
  intro y hy
  have ha : y ∈ a := by
    rcases List.mem_append.mp hy with hy | hy
    · rcases List.mem_append.mp hy with hy | hy
      · exact hy
      · rcases List.mem_singleton.mp hy with rfl
        exact hx
    · exact List.mem_reverse.mp hy
  have hc := List.count_pos_iff.mpr ha
  simp only [List.count_append, List.count_reverse]
  omega

/-- A pattern that contains a nonempty square factor is four-avoidable. -/
def H1 : Prop :=
  ∀ p : List ℕ, HasSquare p → KAvoidable 4 p

/-- The published doubled-pattern and mixed-parity avoidance results. -/
def H2 : Prop :=
  ∀ p : List ℕ, p ≠ [] →
    (Doubled p ∨ (p.reverse = p ∧ ¬ ParitySeparated p)) → KAvoidable 4 p

/-- The remaining patterns have an isolated center and no mixed-parity variable or square. -/
def H3 : Prop :=
  ∀ p : List ℕ, IsolatedCenter p → ParitySeparated p →
    ¬ HasSquare p → Avoidable p → KAvoidable 4 p

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2005_05505.main := by
  intro square known residual p hpal hav
  have hne : p ≠ [] := fun he ↦ empty_unavoidable (he ▸ hav)
  by_cases hs : HasSquare p
  · exact square p hs
  by_cases hp : ParitySeparated p
  · rcases palindrome_shape (List.Palindrome.of_reverse_eq hpal) with ⟨a, rfl⟩ | ⟨a, x, rfl⟩
    · have ha : a ≠ [] := fun he ↦ hne (by simp [he])
      exact (hs (even_has_square a ha)).elim
    · by_cases hx : x ∈ a
      · exact known _ hne (Or.inl (repeated_center_doubled a x hx))
      · exact residual _ ⟨a, x, rfl, hx⟩ hp hs hav
  · exact known p hne (Or.inr ⟨hpal, hp⟩)

end OMA.R_arxiv_2005_05505_R1
