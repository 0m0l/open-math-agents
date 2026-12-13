import OMAStatements.S_mo_309589

open OMA.S_mo_309589

-- Part 1 pointwise by omega; part 2: every vertex in the component of h has weight at most wt h,
-- so if both e i and f i were defined at w h, w⁻¹ a i would be both nonpositive and nonnegative.
theorem OMA.solution : type_of% @OMA.S_mo_309589.main := by
  intro W B I L _ _ _ _ _ _ wt a e f ε φ p he hf hp hw v hu hd ha hs o G
  refine ⟨fun b => forall₂_congr fun w i => by rw [he, hf, hp, abs_eq_max_neg]; omega, fun h P w i => ?_⟩
  obtain ⟨g, hg⟩ := G h P
  obtain rfl | ⟨u, _, j, hj⟩ := (hg h .refl).cases_tail
  · have k (c) (s) : wt (w⁻¹ • c) ≤ wt h :=
      (hg _ (((o w h).tail s).trans (o w⁻¹ c))).rec le_rfl fun _ ⟨k, hk⟩ ih => (hd _ _ _ hk).trans_le ((sub_le_self _ (ha k).le).trans ih)
    cases H : e i (w • h) <;> cases H' : f i (w • h) <;> simp
    have t := k _ (.inr ⟨i, (v _ _ _).1 H⟩)
    have r := k _ (.inl ⟨i, H'⟩)
    simp [hw, hu _ _ _ H, hd _ _ _ H', smul_add, smul_sub] at t r
    exact (hs w⁻¹ i).elim (·.not_ge t) (·.not_ge r)
  · cases (P j).symm.trans ((v _ _ _).2 hj)
