import OMAStatements.S_mo_334796

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_334796

theorem OMA.solution : type_of% @OMA.S_mo_334796.main := by
  intro F _ n _ c hc i s k t _ ht
  have along (r : ℕ) : c s ≤ c (s + (r : ZMod n)) + r := by
    induction r with
    | zero => simp
    | succ r ih =>
      have step := (hc (s + (r : ZMod n))).2
      rw [Nat.cast_succ, ← add_assoc s (r : ZMod n) 1]
      omega
  unfold viaProj
  apply congrArg (Submodule.span F)
  ext v
  constructor
  · rintro ⟨j, a, b, l, hl, rfl⟩
    have h := along b.val
    rw [b.property.1] at h
    have ha := a.property.2.2
    exact ⟨⟨l, by omega⟩, rfl⟩
  · rintro ⟨⟨l, hl⟩, rfl⟩
    let a : PathIx i s k (c s) := ⟨l.val, l.property.1, l.property.2.1.trans_le ht.2, hl⟩
    let b : PathIx s s (c s) t := ⟨0, by simp, ht.1, by simpa using ht.2⟩
    exact ⟨s, a, b, l, by simp [a, b], rfl⟩
