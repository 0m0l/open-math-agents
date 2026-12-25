import OMAStatements.S_mo_325269

open OMA.S_mo_325269

private theorem circle_fixed (x : AddCircle (1 : ℝ)) :
    -x = x ↔ x = 0 ∨ x = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  change -((r : ℝ) : AddCircle (1 : ℝ)) = (r : AddCircle (1 : ℝ)) ↔ _
  have hd (t : ℝ) : ((t : ℝ) : AddCircle (1 : ℝ)) = 0 ↔
      ∃ n : ℤ, (n : ℝ) = t := by
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    simp [zsmul_eq_mul]
  have hs : -((r : ℝ) : AddCircle (1 : ℝ)) = (r : AddCircle (1 : ℝ)) ↔
      ((r + r : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [QuotientAddGroup.mk_add]
    exact ⟨fun h => by nth_rw 1 [← h]; simp, fun h => neg_eq_of_add_eq_zero_left h⟩
  rw [hs, hd]
  constructor
  · rintro ⟨n, hn⟩
    rcases Int.emod_two_eq_zero_or_one n with he | ho
    · left
      apply (hd r).2
      refine ⟨n / 2, ?_⟩
      have h : n / 2 * 2 = n := by omega
      exact_mod_cast (show ((n / 2 : ℤ) : ℝ) = r by
        have hh := congrArg (fun z : ℤ => (z : ℝ)) h
        push_cast at hh
        linarith)
    · right
      apply sub_eq_zero.mp
      rw [← QuotientAddGroup.mk_sub]
      apply (hd _).2
      refine ⟨n / 2, ?_⟩
      have h : n / 2 * 2 + 1 = n := by omega
      have hh := congrArg (fun z : ℤ => (z : ℝ)) h
      push_cast at hh
      linarith
  · rintro (h | h)
    · obtain ⟨n, hn⟩ := (hd r).1 h
      exact ⟨n + n, by push_cast; linarith⟩
    · have hh : ((r - 1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [QuotientAddGroup.mk_sub, h, sub_self]
      obtain ⟨n, hn⟩ := (hd _).1 hh
      exact ⟨n + n + 1, by push_cast; linarith⟩

private theorem circle_card :
    Nat.card {x : AddCircle (1 : ℝ) // -x = x} = 2 := by
  classical
  let h : AddCircle (1 : ℝ) := ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  have hne : h ≠ 0 := by
    intro hh
    change QuotientAddGroup.mk (1 / 2 : ℝ) = 0 at hh
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hh
    obtain ⟨n, hn⟩ := hh
    simp [zsmul_eq_mul] at hn
    have hin : (2 * n : ℤ) = 1 := by
      exact_mod_cast (show (2 : ℝ) * (n : ℝ) = 1 by linarith)
    omega
  let e : Bool ≃ {x : AddCircle (1 : ℝ) // -x = x} :=
    Equiv.ofBijective
      (fun b => if b then ⟨h, (circle_fixed h).2 (Or.inr rfl)⟩
                else ⟨0, by simp⟩)
      (by
        constructor
        · intro a b hab
          cases a <;> cases b
          · rfl
          · exact (hne (congrArg Subtype.val hab).symm).elim
          · exact (hne (congrArg Subtype.val hab)).elim
          · rfl
        · intro x
          rcases (circle_fixed x.1).1 x.2 with hz | hh
          · exact ⟨false, Subtype.ext hz.symm⟩
          · exact ⟨true, Subtype.ext hh.symm⟩)
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

private theorem circle_pi_card :
    Nat.card {x : Fin 4 → AddCircle (1 : ℝ) // -x = x} = 16 := by
  let e : {x : Fin 4 → AddCircle (1 : ℝ) // -x = x} ≃
      (Fin 4 → {x : AddCircle (1 : ℝ) // -x = x}) :=
    { toFun := fun x i => ⟨x.1 i, congrFun x.2 i⟩
      invFun := fun x => ⟨fun i => (x i).1, funext fun i => (x i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_fun, circle_card, Nat.card_eq_fintype_card]
  decide

theorem OMA.solution : type_of% @OMA.S_mo_325269.main := by
  refine ⟨⟨by decide, circle_pi_card⟩, by decide, ?_, by decide⟩
  refine ⟨by decide, by decide, ?_⟩
  intro a b
  simp [chernPair, mul_comm]
