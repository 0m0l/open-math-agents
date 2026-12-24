import OMAStatements.S_mo_95225

open OMA.S_mo_95225

private theorem card_ker_range {M : Type} [AddCommGroup M] [Finite M]
    (f : AddMonoid.End M) :
    Nat.card f.ker * Nat.card f.range = Nat.card M := by
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]
  exact AddSubgroup.card_mul_index f.ker

theorem OMA.solution : type_of% @OMA.S_mo_95225.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M _ σ n h
    have hr : normOp σ n * diffOp σ = 0 := by
      unfold normOp diffOp
      rw [geom_sum_mul, h, sub_self]
    have hl : diffOp σ * normOp σ n = 0 := by
      unfold normOp diffOp
      rw [mul_geom_sum, h, sub_self]
    exact ⟨fun x => congrArg (fun f : AddMonoid.End M => f x) hr,
      fun x => congrArg (fun f : AddMonoid.End M => f x) hl⟩
  · intro M _ _ σ n
    exact ⟨card_ker_range _, card_ker_range _⟩
  · intro M _ _ σ n _
    dsimp only
    let D := diffOp σ
    let N := normOp σ n
    change Nat.card D.ker * Nat.card D.range = Nat.card N.ker * Nat.card N.range ∧
      Nat.card D.ker / Nat.card N.range = Nat.card N.ker / Nat.card D.range
    have h := (card_ker_range D).trans (card_ker_range N).symm
    refine ⟨h, ?_⟩
    have hD : 0 < Nat.card D.range := Nat.card_pos
    have hN : 0 < Nat.card N.range := Nat.card_pos
    calc
      Nat.card D.ker / Nat.card N.range =
          (Nat.card D.ker * Nat.card D.range) / (Nat.card N.range * Nat.card D.range) :=
        (Nat.mul_div_mul_right _ _ hD).symm
      _ = (Nat.card N.ker * Nat.card N.range) / (Nat.card D.range * Nat.card N.range) := by
        rw [h, mul_comm (Nat.card N.range) (Nat.card D.range)]
      _ = Nat.card N.ker / Nat.card D.range := Nat.mul_div_mul_right _ _ hN
  · intro M _ n x
    simp [diffOp, normOp, AddMonoid.End.one_apply]
