import OMAStatements.S_mo_90770

open OMA.S_mo_90770

private theorem bits : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

private theorem criterion {A : Type} [AddCommGroup A] (t : A) (q : A → ZMod 2)
    (h : Extension t q) :
    (Split q ↔ ∀ x : A, x + x = 0) ∧
    (¬ Split q ↔ ∀ x, q x = 1 → x + x = t ∧
      ∀ y, y = 0 ∨ y = x ∨ y = x + x ∨ y = x + x + x) := by
  obtain ⟨ht, tt, add, ker, u, hu⟩ := h
  have zz : (1 : ZMod 2) + 1 = 0 := by decide
  have cases4 (x : A) (hx : q x = 1) (y : A) :
      y = 0 ∨ y = t ∨ y = x ∨ y = t + x := by
    rcases bits (q y) with hy | hy
    · exact ((ker y).mp hy).imp id Or.inl
    have e : q (y - x) = 0 := by
      apply add_right_cancel (b := q x)
      rw [← add, sub_add_cancel, zero_add, hy, hx]
    rcases (ker _).mp e with a | a
    · exact .inr (.inr (.inl (sub_eq_zero.mp a)))
    · exact .inr (.inr (.inr (sub_eq_iff_eq_add.mp a)))
  have lift (x : A) (hx : q x = 1) (xx : x + x = 0) : Split q := by
    refine ⟨fun i => if i = 0 then 0 else x, ?_, ?_⟩
    · intro a b
      rcases bits a with rfl | rfl <;> rcases bits b with rfl | rfl <;> simp [zz, xx]
    · intro a
      rcases bits a with rfl | rfl <;> simp [hx, (ker 0).mpr (.inl rfl)]
  have exp2 (s : Split q) (y : A) : y + y = 0 := by
    obtain ⟨f, hf, sec⟩ := s
    have f0 : f 0 = 0 := by simpa using (hf 0 0)
    have ff : f 1 + f 1 = 0 := by rw [← hf, zz, f0]
    rcases cases4 _ (sec 1) y with rfl | rfl | rfl | rfl
    · simp
    · exact tt
    · exact ff
    · rw [add_add_add_comm, tt, ff, zero_add]
  refine ⟨⟨exp2, fun e => lift u hu (e u)⟩, ?_, ?_⟩
  · intro ns x hx
    have xx := ((ker (x + x)).mp (by rw [add, hx, zz])).resolve_left
      (fun e => ns (lift x hx e))
    refine ⟨xx, fun y => ?_⟩
    rw [xx]
    rcases cases4 x hx y with a | a | a | a
    · exact .inl a
    · exact .inr (.inr (.inl a))
    · exact .inr (.inl a)
    · exact .inr (.inr (.inr a))
  · exact fun e s => ht ((e u hu).1.symm.trans (exp2 s u))

theorem OMA.solution : type_of% @OMA.S_mo_90770.main := by
  refine ⟨fun _ _ => criterion, ?_, ?_, ?_⟩
  · let q : ZMod 4 → ZMod 2 := fun x => x.val
    have h : Extension 2 q := by unfold Extension; decide +revert
    refine ⟨q, h, fun s => ?_⟩
    exact (by decide : (1 : ZMod 4) + 1 ≠ 0) ((criterion 2 q h).1.mp s 1)
  · unfold Extension
    decide
  · exact ⟨fun a => (a, 0), fun a b => by simp, fun _ => rfl⟩
