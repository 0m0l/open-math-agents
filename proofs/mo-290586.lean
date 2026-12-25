import OMAStatements.S_mo_290586
import Mathlib

private lemma sum_ker_equiv (G : Type) [AddCommGroup G] (s : ℕ) (hs : 1 ≤ s) :
    let sumHom : (Fin s → G) →+ G :=
      { toFun := fun v ↦ ∑ i, v i
        map_zero' := Finset.sum_const_zero
        map_add' := fun v w ↦ Finset.sum_add_distrib }
    Nonempty (sumHom.ker ≃+ (Fin (s - 1) → G)) := by
  dsimp only
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  let sumHom : (Fin (k + 1) → G) →+ G :=
    { toFun := fun v ↦ ∑ i, v i
      map_zero' := Finset.sum_const_zero
      map_add' := fun v w ↦ Finset.sum_add_distrib }
  let e : sumHom.ker ≃+ (Fin k → G) :=
    { toFun := fun x i ↦ x.1 i.castSucc
      invFun := fun u ↦ ⟨Fin.snoc u (-∑ i : Fin k, u i), by
        change ∑ i : Fin (k + 1), Fin.snoc u (-∑ j : Fin k, u j) i = 0
        rw [Fin.sum_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        apply Subtype.ext; funext i
        refine Fin.lastCases ?_ ?_ i
        · simp only [Fin.snoc_last]
          change ∑ j : Fin (k + 1), v j = 0 at hv
          rw [Fin.sum_univ_castSucc] at hv
          exact (eq_neg_of_add_eq_zero_right hv).symm
        · intro j; simp [Fin.snoc_castSucc]
      right_inv := fun u ↦ by funext i; simp [Fin.snoc_castSucc]
      map_add' := fun _ _ ↦ rfl }
  exact ⟨e⟩

theorem OMA.solution : type_of% @OMA.S_mo_290586.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ s hs
    dsimp only
    let sumHom : (Fin s → G) →+ G :=
      { toFun := fun v ↦ ∑ i, v i
        map_zero' := Finset.sum_const_zero
        map_add' := fun v w ↦ Finset.sum_add_distrib }
    have hsurj : Function.Surjective sumHom := fun g ↦ by
      let i0 : Fin s := ⟨0, by omega⟩
      refine ⟨Pi.single i0 g, ?_⟩
      change ∑ i : Fin s, Pi.single i0 g i = g
      simp [Finset.sum_pi_single]
    exact ⟨sum_ker_equiv G s hs, hsurj,
      ⟨QuotientAddGroup.quotientKerEquivOfSurjective sumHom hsurj⟩⟩
  · intro s hs
    dsimp only
    obtain ⟨e⟩ := sum_ker_equiv (ZMod 2) s hs
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_pi, ZMod.card]
    simp
  · rw [Nat.card_eq_fintype_card, Fintype.card_pi]; simp
