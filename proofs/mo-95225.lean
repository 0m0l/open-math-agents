import OMAStatements.S_mo_95225

open OMA.S_mo_95225

theorem OMA.solution : type_of% @OMA.S_mo_95225.main := by
  have key : ∀ (M : Type) [AddCommGroup M] [Finite M] (f : M →+ M),
      Nat.card f.ker * Nat.card f.range = Nat.card M := fun M _ _ f => by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv, mul_comm]
  refine ⟨fun M _ σ n h => ?_, fun M _ _ σ n => ⟨key M _, key M _⟩, fun M _ _ σ n _ => ?_,
    fun M _ n x => ⟨by simp [diffOp], by simp [normOp]⟩⟩
  · have h1 : normOp σ n * diffOp σ = 0 := by rw [normOp, diffOp, geom_sum_mul, h, sub_self]
    have h2 : diffOp σ * normOp σ n = 0 := by rw [normOp, diffOp, mul_geom_sum, h, sub_self]
    exact ⟨fun x => congrArg (· x) h1, fun x => congrArg (· x) h2⟩
  · have e := (key M (diffOp σ)).trans (key M (normOp σ n)).symm
    have d : ∀ a b c e : ℕ, 0 < b → 0 < e → a * b = c * e → a / e = c / b := fun a b c e hb he h => by
      rw [← Nat.mul_div_mul_right a e hb, ← Nat.mul_div_mul_right c b he, h, mul_comm e b]
    exact ⟨e, d _ _ _ _ Nat.card_pos Nat.card_pos e⟩
