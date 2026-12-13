import OMAStatements.S_mo_466282

open OMA.S_mo_466282

theorem OMA.solution : type_of% @OMA.S_mo_466282.main := by
  intro f g hf hg
  have hcode : Function.Injective (code f g) := by
    intro a b h
    cases a <;> cases b <;> simp only [code, Sum.inl.injEq, Sum.inr.injEq] at h ⊢
    · apply hf.injective
      omega
    · omega
    · omega
    · apply hg.injective
      omega
  let e := Equiv.ofInjective (code f g) hcode
  let : Infinite (Set.range (code f g)) :=
    (Set.infinite_range_of_injective hcode).to_subtype
  let order := Nat.Subtype.orderIsoOfNat (Set.range (code f g))
  let rank := e.trans order.symm.toEquiv
  have hr (a b : ℕ ⊕ ℕ) : rank a < rank b ↔ code f g a < code f g b :=
    order.symm.lt_iff_lt
  refine ⟨rank, ?_, ?_, ?_, ?_, hr⟩
  · intro i j hij
    apply (hr (.inl i) (.inl j)).2
    have h := hf hij
    simp only [code]
    omega
  · intro i j hij
    apply (hr (.inr i) (.inr j)).2
    have h := hg hij
    simp only [code]
    omega
  · intro i j
    rw [hr]
    simp only [code]
    omega
  · intro i j
    rw [hr]
    simp only [code]
    omega
