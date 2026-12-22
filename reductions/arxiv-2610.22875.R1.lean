import OMAStatements.S_arxiv_2610_22875
import Mathlib.Tactic

-- Reduction arxiv-2610.22875.R1 of Overtake and the recursive-line equality for second-order Zarankiewicz numbers
-- Credit: @Corcholog
--
-- Proves from the cell identity (occupied G).card = G.single.card + 2 * G.double.card <= m * n:
--   1. The general cell-budget bound augmented m n <= secondOrder m n + (limitedHoleCount m n - 1) / 2.
--   2. The full sharp conjecture augmented m n <= secondOrder m n + limitedHoleCount m n / 3
--      for every (m, n) with limitedHoleCount m n <= 4.
--   3. For limitedHoleCount m n = 5, reduces the conjecture to ruling out a single tight
--      extremal class (one-edge deficit 1 and zero unoccupied cells).
-- Remaining hypotheses:
--   H1: the zero-hole, deficit-1 boundary case at limitedHoleCount m n = 5.
--   H2: the general regime limitedHoleCount m n >= 6.

namespace OMA.R_arxiv_2610_22875_R1

open OMA.S_arxiv_2610_22875

private lemma occupied_card_le {m n : ℕ} (G : Configuration m n) :
    (occupied G).card ≤ m * n := by
  have h1 : (occupied G).card ≤ Fintype.card (Cell m n) := Finset.card_le_univ (occupied G)
  simpa [Cell, Fintype.card_prod, Fintype.card_fin] using h1

private lemma length_le_of_admissible {m n : ℕ} {G : Configuration m n} (hG : Admissible G) :
    length G ≤ m * n := by
  have hocc := hG.1
  have hle := occupied_card_le G
  unfold length
  omega

private lemma two_mul_length_eq {m n : ℕ} {G : Configuration m n} (hG : Admissible G) :
    2 * length G = G.single.card + (occupied G).card := by
  have hocc := hG.1
  unfold length
  omega

private lemma single_card_le_zarankiewicz {m n : ℕ} {G : Configuration m n} (hG : Admissible G) :
    G.single.card ≤ zarankiewicz m n := by
  unfold zarankiewicz
  apply le_csSup
  · refine ⟨m * n, ?_⟩
    rintro r ⟨E, _, rfl⟩
    have h1 : E.card ≤ Fintype.card (Cell m n) := Finset.card_le_univ E
    simpa [Cell, Fintype.card_prod, Fintype.card_fin] using h1
  · exact ⟨G.single, hG.2.1, rfl⟩

private lemma length_le_secondOrder_of_eq {m n : ℕ} {G : Configuration m n}
    (hG : Admissible G) (hcard : G.single.card = zarankiewicz m n) :
    length G ≤ secondOrder m n := by
  unfold secondOrder
  apply le_csSup
  · refine ⟨m * n, ?_⟩
    rintro r ⟨H, hH, _, rfl⟩
    exact length_le_of_admissible hH
  · exact ⟨G, hG, hcard, rfl⟩

private lemma two_mul_secondOrder_le {m n : ℕ} :
    2 * secondOrder m n ≤ m * n + zarankiewicz m n := by
  unfold secondOrder
  set S : Set ℕ := {r : ℕ | ∃ G : Configuration m n, Admissible G ∧
    G.single.card = zarankiewicz m n ∧ r = length G}
  rcases S.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, csSup_empty, Nat.bot_eq_zero]
    omega
  · have hbound : sSup S ≤ (m * n + zarankiewicz m n) / 2 := by
      apply csSup_le hne
      rintro r ⟨G, hG, hcard, rfl⟩
      have h2 := two_mul_length_eq hG
      have hocc := occupied_card_le G
      omega
    omega

private lemma hole_identity {m n : ℕ} :
    2 * secondOrder m n + limitedHoleCount m n = m * n + zarankiewicz m n := by
  have hle := two_mul_secondOrder_le (m := m) (n := n)
  unfold limitedHoleCount
  omega

private lemma augmented_le_of_forall {m n B : ℕ}
    (h : ∀ G : Configuration m n, Admissible G → length G ≤ B) :
    augmented m n ≤ B := by
  unfold augmented
  set S : Set ℕ := {r : ℕ | ∃ G : Configuration m n, Admissible G ∧ r = length G}
  rcases S.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, csSup_empty]
    exact Nat.zero_le B
  · apply csSup_le hne
    rintro r ⟨G, hG, rfl⟩
    exact h G hG

/-- The cell-budget bound of the paper: augmented m n <= secondOrder m n + (H - 1) / 2. -/
private lemma augmented_le_cell_budget (m n : ℕ) :
    augmented m n ≤ secondOrder m n + (limitedHoleCount m n - 1) / 2 := by
  apply augmented_le_of_forall
  intro G hG
  have hsz := single_card_le_zarankiewicz hG
  rcases eq_or_lt_of_le hsz with heq | hlt
  · exact (length_le_secondOrder_of_eq hG heq).trans (Nat.le_add_right _ _)
  · have h2 := two_mul_length_eq hG
    have hocc := occupied_card_le G
    have hhole := hole_identity (m := m) (n := n)
    omega

/-- Boundary case H = 5: no admissible configuration with one-edge deficit 1 and zero
unoccupied cells can achieve length secondOrder m n + 2. -/
def H1 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → limitedHoleCount m n = 5 →
    ∀ G : Configuration m n, Admissible G →
      G.single.card + 1 = zarankiewicz m n →
      (occupied G).card = m * n →
      length G ≤ secondOrder m n + 1

/-- General regime H >= 6: the sharp hole budget for limitedHoleCount m n >= 6. -/
def H2 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → 6 ≤ limitedHoleCount m n →
    augmented m n ≤ secondOrder m n + limitedHoleCount m n / 3

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_22875.main := by
  intro h1 h2 m n hm hn
  by_cases hle4 : limitedHoleCount m n ≤ 4
  · have hcb := augmented_le_cell_budget m n
    omega
  by_cases heq5 : limitedHoleCount m n = 5
  · rw [heq5]
    apply augmented_le_of_forall
    intro G hG
    have hsz := single_card_le_zarankiewicz hG
    rcases eq_or_lt_of_le hsz with heq | hlt
    · exact (length_le_secondOrder_of_eq hG heq).trans (Nat.le_add_right _ _)
    · have h2l := two_mul_length_eq hG
      have hocc := occupied_card_le G
      have hhole := hole_identity (m := m) (n := n)
      by_cases htight : G.single.card + 1 = zarankiewicz m n ∧ (occupied G).card = m * n
      · exact h1 m n hm hn heq5 G hG htight.1 htight.2
      · omega
  · exact h2 m n hm hn (by omega)

end OMA.R_arxiv_2610_22875_R1
