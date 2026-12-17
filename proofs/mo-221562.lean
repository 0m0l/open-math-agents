import OMAStatements.S_mo_221562

open OMA.S_mo_221562

noncomputable section

private def ofPermutations {k d : ℕ} (p : Fin k → Equiv.Perm (Fin d)) :
    CoverPartition k d :=
  ⟨fun y => p y.1 y.2, by
    constructor
    · intro x a
      exact ⟨(x.1, (p x.1).symm a), rfl, (p x.1).apply_symm_apply a⟩
    · intro a
      let fiber : Fin k ≃ { y : Vertex k d // p y.1 y.2 = a } :=
        { toFun := fun i => ⟨(i, (p i).symm a), (p i).apply_symm_apply a⟩
          invFun := fun y => y.val.1
          left_inv := fun _ => rfl
          right_inv := by
            rintro ⟨⟨i, j⟩, hj⟩
            apply Subtype.ext
            change (i, (p i).symm a) = (i, j)
            change p i j = a at hj
            rw [← hj, Equiv.symm_apply_apply] }
      simpa using Nat.card_congr fiber.symm⟩

private def toPermutations {k d : ℕ} (hd : 0 < d) (c : CoverPartition k d)
    (i : Fin k) : Equiv.Perm (Fin d) :=
  Equiv.ofBijective (fun j => c.val (i, j)) (by
    have hs : Function.Surjective (fun j : Fin d => c.val (i, j)) := by
      intro a
      obtain ⟨⟨i', j⟩, hi, hj⟩ := c.property.1 (i, ⟨0, hd⟩) a
      change i = i' at hi
      subst i'
      exact ⟨j, hj⟩
    exact ⟨Finite.injective_iff_surjective.mpr hs, hs⟩)

theorem OMA.solution : type_of% @OMA.S_mo_221562.main := by
  intro k d hd
  let e : CoverPartition k d ≃ (Fin k → Equiv.Perm (Fin d)) :=
    { toFun := toPermutations hd
      invFun := ofPermutations
      left_inv := by
        intro c
        apply Subtype.ext
        ext ⟨i, j⟩
        rfl
      right_inv := by
        intro p
        funext i
        apply Equiv.ext
        intro j
        rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
