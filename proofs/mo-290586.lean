import OMAStatements.S_mo_290586

private def coordinateSum (G : Type) [AddCommGroup G] (s : ℕ) :
    (Fin s → G) →+ G where
  toFun v := ∑ i, v i
  map_zero' := Finset.sum_const_zero
  map_add' _ _ := Finset.sum_add_distrib

private def kernelEquiv (G : Type) [AddCommGroup G] (n : ℕ) :
    (coordinateSum G (n + 1)).ker ≃+ (Fin n → G) where
  toFun v i := v.val i.succ
  invFun w := ⟨Fin.cons (-∑ i, w i) w, by
    change (∑ i, Fin.cons (-∑ j, w j) w i) = 0
    rw [Fin.sum_univ_succ]
    simp⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have hv := v.property
      change (∑ j, v.val j) = 0 at hv
      rw [Fin.sum_univ_succ, add_eq_zero_iff_eq_neg] at hv
      simpa using hv.symm
    · simp
  right_inv w := by
    funext i
    simp
  map_add' _ _ := rfl

private theorem sumSurjective (G : Type) [AddCommGroup G] (n : ℕ) :
    Function.Surjective (coordinateSum G (n + 1)) := by
  intro g
  refine ⟨Fin.cons g (fun _ => 0), ?_⟩
  change (∑ i, Fin.cons g (fun _ => 0) i) = g
  rw [Fin.sum_univ_succ]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_290586.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ s hs
    cases s with
    | zero => omega
    | succ n =>
      exact ⟨⟨kernelEquiv G n⟩, sumSurjective G n,
        ⟨QuotientAddGroup.quotientKerEquivOfSurjective _ (sumSurjective G n)⟩⟩
  · intro s hs
    cases s with
    | zero => omega
    | succ n =>
      change Nat.card (coordinateSum (ZMod 2) (n + 1)).ker = 2 ^ n
      rw [Nat.card_congr (kernelEquiv (ZMod 2) n).toEquiv]
      simp [Nat.card_eq_fintype_card, Fintype.card_fun]
  · simp [Nat.card_eq_fintype_card, Fintype.card_fun]
