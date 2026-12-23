import OMAStatements.S_mo_463658

namespace OMA.R_mo_463658_R1
open OMA.S_mo_463658

def H1 : Prop := ∀ w r, countEvent (@crossing w r) ≤ (2^(2*r+2)-1)^w

def H2 : Prop := ∀ w r (a : CellColouring w r), ¬ crossing a → arm a

def H3 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ w r : ℕ, (countEvent (@arm w r) : ℝ) ≤
  (Fintype.card (CellColouring w r) : ℝ) * (C * w * Real.exp (-(r:ℝ)/C))

private theorem count_mono {w r : ℕ} (P Q : CellColouring w r → Prop)
    (imp : ∀ a, P a → Q a) : countEvent P ≤ countEvent Q := by
  classical
  unfold countEvent
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  exact imp a ha

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_463658.main := by
  classical
  intro h₁ h₂ h₃
  obtain ⟨C,hC,h⟩ := h₃
  refine ⟨h₁,C,hC,?_⟩
  intro w r
  apply le_trans _ (h w r)
  have hn := count_mono (fun a : CellColouring w r => ¬ crossing a) arm (h₂ w r)
  exact_mod_cast hn

end OMA.R_mo_463658_R1
