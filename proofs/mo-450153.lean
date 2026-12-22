import OMAStatements.S_mo_450153

/-!
Proof for MathOverflow 450153: shifting any cyclic order on `Option α` so that `none ↦ 0`
gives an `Equiv.Perm α`-equivariant bijection between `CyclicOrder α n` and `α ≃ Fin n`.
Credit: @yhay81
-/

namespace OMA.P_mo_450153

open OMA.S_mo_450153

private def nonzeroEquiv (n : ℕ) : {x : ZMod (n + 1) // x ≠ 0} ≃ Fin n where
  toFun x := ⟨x.1.val - 1, by
    have hpos : 0 < x.1.val := Nat.pos_of_ne_zero fun h0 => x.2 (Fin.ext h0)
    have hlt : x.1.val < n + 1 := x.1.isLt
    omega⟩
  invFun i := ⟨⟨i.val + 1, by omega⟩, fun h => by
    have h0 : i.val + 1 = 0 := congrArg Fin.val h
    omega⟩
  left_inv x := by
    apply Subtype.ext
    apply Fin.ext
    have hpos : 0 < x.1.val := Nat.pos_of_ne_zero fun h0 => x.2 (Fin.ext h0)
    dsimp
    omega
  right_inv i := by
    apply Fin.ext
    dsimp

private def toLinearRaw {α : Type} {n : ℕ} (e : Option α ≃ ZMod (n + 1)) : α ≃ Fin n :=
  let shifted : Option α ≃ ZMod (n + 1) := e.trans (Equiv.addRight (-e none))
  have hnone : shifted none = 0 := by simp [shifted]
  let sub : α ≃ {x : ZMod (n + 1) // x ≠ 0} :=
    { toFun := fun a => ⟨shifted (some a), fun h => by
        have := shifted.injective (h.trans hnone.symm)
        cases this⟩
      invFun := fun x =>
        match h : shifted.symm x.1 with
        | some a => a
        | none => False.elim (x.2 (by
            have := congrArg shifted h
            rw [Equiv.apply_symm_apply, hnone] at this
            exact this))
      left_inv := fun a => by
        dsimp
        split
        · rename_i b hb
          rw [Equiv.symm_apply_apply] at hb
          exact (Option.some.inj hb).symm
        · rename_i hb
          rw [Equiv.symm_apply_apply] at hb
          cases hb
      right_inv := fun x => by
        apply Subtype.ext
        dsimp
        split
        · rename_i a ha
          have := congrArg shifted ha
          rw [Equiv.apply_symm_apply] at this
          exact this.symm
        · rename_i ha
          exfalso
          have := congrArg shifted ha
          rw [Equiv.apply_symm_apply, hnone] at this
          exact x.2 this }
  sub.trans (nonzeroEquiv n)

private lemma toLinearRaw_apply {α : Type} {n : ℕ} (e : Option α ≃ ZMod (n + 1)) (a : α) :
    (toLinearRaw e a).val = (e (some a) - e none).val - 1 := by
  simp [toLinearRaw, nonzeroEquiv, sub_eq_add_neg]

private lemma toLinearRaw_respect {α : Type} {n : ℕ}
    {e₁ e₂ : Option α ≃ ZMod (n + 1)} (h : cyclicRel α n e₁ e₂) :
    toLinearRaw e₁ = toLinearRaw e₂ := by
  obtain ⟨c, hc⟩ := h
  ext a
  rw [toLinearRaw_apply, toLinearRaw_apply, hc (some a), hc none, add_sub_add_right_eq_sub]

private def ofLinearRaw {α : Type} {n : ℕ} (f : α ≃ Fin n) : Option α ≃ ZMod (n + 1) where
  toFun
    | none => 0
    | some a => ((nonzeroEquiv n).symm (f a)).1
  invFun x :=
    if h : x = 0 then none
    else some (f.symm (nonzeroEquiv n ⟨x, h⟩))
  left_inv x := by
    cases x with
    | none => simp
    | some a =>
        have hne : ((nonzeroEquiv n).symm (f a)).1 ≠ 0 := ((nonzeroEquiv n).symm (f a)).2
        simp [hne]
  right_inv x := by
    by_cases h : x = 0
    · simp [h]
    · simp [h]

private lemma toLinearRaw_ofLinearRaw {α : Type} {n : ℕ} (f : α ≃ Fin n) :
    toLinearRaw (ofLinearRaw f) = f := by
  ext a
  rw [toLinearRaw_apply]
  have h1 : ofLinearRaw f none = 0 := rfl
  have h2 : ofLinearRaw f (some a) = ((nonzeroEquiv n).symm (f a)).1 := rfl
  rw [h1, h2, sub_zero]
  dsimp [nonzeroEquiv]

private lemma ofLinearRaw_toLinearRaw {α : Type} {n : ℕ} (e : Option α ≃ ZMod (n + 1)) :
    cyclicRel α n (ofLinearRaw (toLinearRaw e)) e := by
  refine ⟨e none, fun x => ?_⟩
  cases x with
  | none =>
      change e none = 0 + e none
      rw [zero_add]
  | some a =>
      have hne : e (some a) - e none ≠ 0 := by
        intro h0
        have heq : e (some a) = e none := sub_eq_zero.mp h0
        have hinj := e.injective heq
        cases hinj
      have hval : (ofLinearRaw (toLinearRaw e) (some a)).val = (e (some a) - e none).val := by
        have hpos : 0 < (e (some a) - e none).val :=
          Nat.pos_of_ne_zero fun h0 => hne (Fin.ext h0)
        change (toLinearRaw e a).val + 1 = (e (some a) - e none).val
        rw [toLinearRaw_apply]
        omega
      have heq : ofLinearRaw (toLinearRaw e) (some a) = e (some a) - e none := Fin.ext hval
      rw [heq, sub_add_cancel]

end OMA.P_mo_450153

open OMA.S_mo_450153 OMA.P_mo_450153 in
theorem OMA.solution : type_of% @OMA.S_mo_450153.main := by
  intro α n
  refine ⟨{
    toFun := Quotient.lift toLinearRaw (fun _ _ h => toLinearRaw_respect h)
    invFun := fun f => Quotient.mk (cyclicSetoid α n) (ofLinearRaw f)
    left_inv := fun q => by
      induction q using Quotient.inductionOn with
      | _ e =>
          exact Quotient.sound (ofLinearRaw_toLinearRaw e)
    right_inv := fun f => toLinearRaw_ofLinearRaw f
  }, fun σ q => by
    induction q using Quotient.inductionOn with
    | _ e =>
        ext a
        change (toLinearRaw ((Equiv.optionCongr σ.symm).trans e) a).val =
          (toLinearRaw e (σ.symm a)).val
        rw [toLinearRaw_apply, toLinearRaw_apply]
        rfl⟩
