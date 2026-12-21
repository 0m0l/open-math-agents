import OMAReductions.R_oeis_a306521_R1

-- Credit: @kumagi
/-!
Fischer's observation in the OEIS A306521 entry suggests testing the phase
window [1/2, 3/4). H1 asks for its frequency among bases. H2 asks whether
the bases misclassified by this test have density zero. The latter permits
exceptions at either edge and does not require a pointwise classification.
-/
namespace OMA.R_oeis_a306521_R1_H2_R1

open OMA.S_oeis_a306521
open scoped Classical

/-- The unperturbed phase window has density one quarter. -/
def H1 : Prop :=
  let W := fun (m : ℕ) => Int.fract (Real.sqrt ((m : ℝ) / Real.log m)) ∈
    Set.Ico (1 / 2 : ℝ) (3 / 4)
  ∀ q : ℕ, ∃ N : ℕ, ∀ n ≥ N, ((q : ℤ) + 1) *
    |4 * (((Finset.Icc 2 n).filter W).card : ℤ) - n| < 4 * (n : ℤ)

/-- Bases where the phase window gives the wrong crossing verdict have density zero. -/
def H2 : Prop :=
  let W := fun (m : ℕ) => Int.fract (Real.sqrt ((m : ℝ) / Real.log m)) ∈
    Set.Ico (1 / 2 : ℝ) (3 / 4)
  ∀ q : ℕ, ∃ N : ℕ, ∀ n ≥ N, ((q : ℤ) + 1) *
    (((Finset.Icc 2 n).filter (fun m => ¬ (a m = b m ↔ W m))).card : ℤ) < n

theorem main : H1 → H2 → OMA.R_oeis_a306521_R1.H2 := by
  intro hfreq herr k
  let W := fun (m : ℕ) => Int.fract (Real.sqrt ((m : ℝ) / Real.log m)) ∈
    Set.Ico (1 / 2 : ℝ) (3 / 4)
  obtain ⟨A, hA⟩ := hfreq (2 * k + 1)
  obtain ⟨B, hB⟩ := herr (2 * k + 1)
  refine ⟨max A B, fun n hn => ?_⟩
  let s := Finset.Icc 2 n
  let c : ℤ := (s.filter W).card
  let d : ℤ := (s.filter (fun m => ¬ (a m = b m ↔ W m))).card
  let E := s.filter (fun m => a m = b m)
  let G := s.filter W
  let D := s.filter (fun m => ¬ (a m = b m ↔ W m))
  have h₁ : E ⊆ G ∪ D := by
    intro m hm
    simp only [E, G, D, Finset.mem_filter, Finset.mem_union] at *
    tauto
  have h₂ : G ⊆ E ∪ D := by
    intro m hm
    simp only [E, G, D, Finset.mem_filter, Finset.mem_union] at *
    tauto
  have hu : (e n : ℤ) ≤ c + d := by
    change (E.card : ℤ) ≤ (G.card : ℤ) + (D.card : ℤ)
    exact_mod_cast (Finset.card_le_card h₁).trans (Finset.card_union_le G D)
  have hl : c ≤ (e n : ℤ) + d := by
    change (G.card : ℤ) ≤ (E.card : ℤ) + (D.card : ℤ)
    exact_mod_cast (Finset.card_le_card h₂).trans (Finset.card_union_le E D)
  let K : ℤ := k + 1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hf := hA n ((le_max_left A B).trans hn)
  have he := hB n ((le_max_right A B).trans hn)
  push_cast at hf he
  change (2 * (k : ℤ) + 1 + 1) * |4 * c - n| < 4 * n at hf
  change (2 * (k : ℤ) + 1 + 1) * d < n at he
  rw [show 2 * (k : ℤ) + 1 + 1 = 2 * K by dsimp [K]; ring] at hf he
  have ht : |4 * (e n : ℤ) - n| ≤ |4 * c - n| + 4 * d := by
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self (4 * c - n), neg_abs_le (4 * c - n)]
  simp only [one_mul]
  change K * |4 * (e n : ℤ) - n| < 4 * n
  linarith [mul_le_mul_of_nonneg_left ht hK]

end OMA.R_oeis_a306521_R1_H2_R1
