import OMAStatements.S_mo_419675

open OMA.S_mo_419675

theorem OMA.solution : type_of% @OMA.S_mo_419675.main := by
  classical
  intro D V F _ _ _ flip rot vertex face c outer _ _ hv _ hc houter hinter
  by_contra! h
  choose miss hm using h
  have avoid (d : D) : c d ≠ miss (vertex d) := hm (vertex d) d rfl
  have liftInc : ∀ m a b : Fin 3, a ≠ m → b ≠ m →
      inc a b = inc (m + 1) b - inc (m + 1) a := by decide
  let g : D → ℤ := fun d => inc (miss (vertex d) + 1) (c d)
  have localInc (d : D) : inc (c d) (c (rot d)) = g (rot d) - g d := by
    simpa only [g, hv] using liftInc (miss (vertex d)) (c d) (c (rot d))
      (avoid d) (by simpa only [hv] using avoid (rot d))
  have hvertex : (∑ d, inc (c d) (c (rot d))) = 0 := by
    simp_rw [localInc]
    rw [Finset.sum_sub_distrib, Equiv.sum_comp rot g, sub_self]
  let w : D → ℤ := fun d => inc (c d) (c (rot (flip d)))
  have hw : (∑ d, w d) = 0 := by
    have e := Equiv.sum_comp flip (fun d => inc (c d) (c (rot d)))
    simpa only [hc, hvertex, w] using e
  apply houter
  calc
    _ = ∑ f : F, ∑ d : D, if face d = f then w d else 0 :=
      (Finset.sum_eq_single outer (by intro f _ hf; exact hinter f hf)
        (by simp)).symm
    _ = ∑ d, w d := by rw [Finset.sum_comm]; simp
    _ = 0 := hw
