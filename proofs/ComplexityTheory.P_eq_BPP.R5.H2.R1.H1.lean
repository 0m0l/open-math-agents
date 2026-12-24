import OMAReductions.R_ComplexityTheory_P_eq_BPP_R5_H2_R1

-- Step ComplexityTheory.P_eq_BPP.R5.H2.R1.H1: hypothesis H1 of reduction ComplexityTheory.P_eq_BPP.R5.H2.R1
-- Credit: @mjkang-estrella

open Finset

-- Adleman's counting argument. Keep the common denominator until after
-- summing over inputs, so short random tapes require no rounding.
theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R5_H2_R1.H1 := by
  intro L p R h n
  let ok (y : Fin n → Bool) (r : Fin (p.eval n) → Bool) :=
    R (List.ofFn y, List.ofFn r) = L (List.ofFn y)
  let bad := fun y => univ.filter fun r => ¬ ok y r
  let D := 2 ^ (n + 2)
  let N := 2 ^ p.eval n
  have tapes : (univ : Finset (Fin (p.eval n) → Bool)).card = N := by
    simp [N]
  have inputs : (univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    simp
  have single (y : Fin n → Bool) : D * (bad y).card ≤ N := by
    have hy := h (List.ofFn y)
    generalize he : (List.ofFn y).length = m at hy
    rw [List.length_ofFn] at he
    subst m
    change (D - 1) * N ≤ D * (univ.filter (ok y)).card at hy
    have split : (univ.filter (ok y)).card + (bad y).card = N :=
      (card_filter_add_card_filter_not _).trans tapes
    have eq := congrArg (fun k => D * k) split
    rw [Nat.mul_add] at eq
    rw [Nat.sub_mul, one_mul] at hy
    omega
  let fails := univ.filter (fun r => ¬ ∀ y, ok y r)
  have cover : fails ⊆ univ.biUnion bad := by
    intro r hr
    obtain ⟨y, hy⟩ := not_forall.mp (mem_filter.mp hr).2
    exact mem_biUnion.mpr ⟨y, mem_univ _, mem_filter.mpr ⟨mem_univ _, hy⟩⟩
  have total : D * fails.card ≤ 2 ^ n * N := by
    calc
      _ ≤ D * ∑ y, (bad y).card :=
        Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le)
      _ = ∑ y, D * (bad y).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _y : Fin n → Bool, N := sum_le_sum fun y _ => single y
      _ = _ := by rw [sum_const, smul_eq_mul, inputs]
  have quarter : 4 * fails.card ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ n by positivity)
    rw [← Nat.mul_assoc]
    simpa only [D, pow_add, show (2 : ℕ)^2 = 4 by rfl] using total
  have split : (univ.filter (fun r => ∀ y, ok y r)).card + fails.card = N :=
    (card_filter_add_card_filter_not _).trans tapes
  change 3 * N ≤ 4 * (univ.filter (fun r => ∀ y, ok y r)).card
  omega
