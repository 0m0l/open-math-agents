import OMAStatements.S_mo_114291

open OMA.S_mo_114291

theorem OMA.solution : type_of% @OMA.S_mo_114291.main := by
  intro p hp G hG d power basic γ B top span indep x
  let digit := fun n (y : γ n) => Classical.choose (span n y.val y.property)
  let step := fun n (y : γ n) =>
    (⟨(B n (digit n y))⁻¹ * y.val, Classical.choose_spec (span n y.val y.property)⟩ : γ (n+1))
  let rem : ∀ n, γ n := Nat.rec (motive := fun n => ↥(γ n)) ⟨x, top x⟩ step
  let a := fun n => digit n (rem n)
  have identity (n) : (part B a n)⁻¹ * x = (rem n).val := by
    induction n with
    | zero => rw [part, inv_one, one_mul]; rfl
    | succ n ih =>
      rw [part, mul_inv_rev, mul_assoc, ih]
  have ha : expands B γ x a := by
    intro n
    rw [identity]
    exact (rem n).property
  refine ⟨a, ha, ?_, ?_⟩
  · intro b hb
    have same (n) (h : part B b n = part B a n) : b n = a n := by
      have l := hb (n+1)
      have r := ha (n+1)
      rw [part, h, mul_inv_rev, mul_assoc] at l
      rw [part, mul_inv_rev, mul_assoc] at r
      apply indep
      have t := (γ (n+1)).mul_mem l ((γ (n+1)).inv_mem r)
      rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_assoc (B n (b n))⁻¹,
        mul_inv_cancel, mul_one] at t
      exact t
    have parts (n) : part B b n = part B a n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [part, part, same n ih, ih]
    exact funext (fun n => same n (parts n))
  · intro U h
    obtain ⟨N, hN⟩ := h
    exact ⟨N, fun n hn => hN n hn (ha n)⟩
