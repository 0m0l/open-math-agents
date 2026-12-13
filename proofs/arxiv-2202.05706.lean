import OMAStatements.S_arxiv_2202_05706
import Mathlib

open OMA.S_arxiv_2202_05706 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2202_05706.main := by
  intro V _ T w lv hT hle
  refine ⟨⟨{ toEquiv := w, map_rel_iff' := @fun u v => ?_ }, fun v => rfl⟩, ?_⟩
  · have key : ∀ a b : V, ((Fintype.card V : ℤ) - lv a < (Fintype.card V : ℤ) - lv b) ↔
        lv b < lv a := by
      intro a b
      omega
    simp only [inversionGraph, compatibility, Equiv.symm_apply_apply, key]
    tauto
  · intro root parent hroot hpr hadj hreach
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro p
    constructor
    · rintro ⟨h1, h2, hd, ha, hw⟩
      refine ⟨h1, hd, ?_, ha⟩
      rcases hw with hw | ⟨hw, hl⟩
      · exact hw
      · exfalso
        have := w.injective hw
        rw [this] at hl
        exact lt_irrefl _ hl
    · rintro ⟨h1, hd, hw, ha⟩
      refine ⟨h1, ?_, hd, ha, Or.inl hw⟩
      intro h2
      obtain ⟨k, -, hk'⟩ := hd
      rw [h2, Function.iterate_fixed hpr] at hk'
      exact h1 hk'.symm
