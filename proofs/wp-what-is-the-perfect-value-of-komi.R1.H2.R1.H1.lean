import OMAReductions.R_wp_what_is_the_perfect_value_of_komi_R1_H2_R1
import Mathlib

-- Credit: @pankajarm

open OMA.S_wp_what_is_the_perfect_value_of_komi

-- Fold one coordinate about the central line by a path-graph symmetry.
private theorem fold_axis (i : Fin 19) :
    ∃ r : Fin 19 ≃ Fin 19, (∀ a b : Fin 19,
      ((r a).val + 1 = (r b).val ∨ (r b).val + 1 = (r a).val) ↔
      (a.val + 1 = b.val ∨ b.val + 1 = a.val)) ∧
    ∃ j : Fin 19, j.val ≤ 9 ∧ r j = i := by
  by_cases hi : i.val ≤ 9
  · exact ⟨Equiv.refl _, fun _ _ => Iff.rfl, i, hi, rfl⟩
  refine ⟨Fin.revPerm, ?_, i.rev, ?_, Fin.rev_rev i⟩
  · intro a b
    simp only [Fin.revPerm_apply, Fin.rev]
    omega
  · simp only [Fin.rev]
    omega

theorem OMA.solution : OMA.R_wp_what_is_the_perfect_value_of_komi_R1_H2_R1.H1 := by
  rintro ⟨i, j⟩
  obtain ⟨r, hr, a, ha, hi⟩ := fold_axis i
  obtain ⟨s, hs, b, hb, hj⟩ := fold_axis j
  let e : Point ≃ Point := Equiv.prodCongr r s
  have he (x y : Point) : adjacent (e x) (e y) ↔ adjacent x y := by
    change adjacent (r x.1, s x.2) (r y.1, s y.2) ↔ adjacent x y
    simp only [adjacent, r.injective.eq_iff, s.injective.eq_iff, hr, hs]
  have hpt : e (a, b) = (i, j) := Prod.ext hi hj
  rcases le_total a b with hab | hba
  · exact ⟨e, he, (a, b), hab, hb, hpt⟩
  -- Interchanging the axes exchanges the two disjuncts of adjacency.
  refine ⟨(Equiv.prodComm _ _).trans e, ?_, (b, a), hba, ha, hpt⟩
  intro x y
  exact (he x.swap y.swap).trans or_comm
