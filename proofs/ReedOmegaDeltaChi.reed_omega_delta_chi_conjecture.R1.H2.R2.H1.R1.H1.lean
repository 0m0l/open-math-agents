import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2_H1_R1

-- Credit: @pankajarm
-- Shorter proof by KoaOkano.
open SimpleGraph
open scoped ENat

-- Apply the fresh-color argument of pankajarm's largeStar to just the neighborhood.
theorem OMA.solution : OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2_H1_R1.H1 := by
  classical
  rintro V _ G k v hlt ⟨C⟩
  let g : G.neighborSet v → Fin k := fun w =>
    C ⟨w.val, (show G.Adj v w.val from w.property).ne.symm⟩
  have hn : ¬ Function.Surjective g := by
    intro h
    have hle := Nat.card_le_card_of_surjective g h
    rw [Nat.card_fin, Nat.card_coe_set_eq] at hle
    change (G.neighborSet v).encard < (k : ℕ∞) at hlt
    rw [← Set.coe_ncard_eq_encard] at hlt
    exact hlt.not_ge (by exact_mod_cast hle)
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨c,hc⟩ := hn
  refine ⟨Coloring.mk (fun x => if h : x = v then c else C ⟨x,h⟩) ?_⟩
  intro x y h
  by_cases hx : x = v
  · subst x
    simp only [dif_pos rfl, dif_neg h.ne.symm]
    exact (hc ⟨y,h⟩).symm
  by_cases hy : y = v
  · subst y
    simp only [dif_neg hx, dif_pos rfl]
    exact hc ⟨x,h.symm⟩
  simp only [dif_neg hx, dif_neg hy]
  exact C.valid h
