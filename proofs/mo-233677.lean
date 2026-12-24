import OMAStatements.S_mo_233677

open OMA.S_mo_233677

theorem OMA.solution : type_of% @OMA.S_mo_233677.main := by
  intro H F z sum sym hsum hsym hgen hzero hone
  have hweightThree : ∀ x : H 3 3, x = z := by
    apply hgen (fun x => x = z) rfl
    · intro a b c
      apply hsym a b c
      cases h : a.val with
      | false => exact (a.property h).elim
      | true => rfl
    · intro x y hx hy
      rw [hx, hy, hsum]
  have descend (p : Nat) (hp : p < 4)
      (heq : ∀ x y : H (2 * (p : Int) - 3) p, x = y)
      (x : Fin 3) (hx : F.mem p x) : F.mem (p + 1) x := by
    obtain ⟨a, _, ha⟩ := F.onto p hp x hx
    obtain ⟨b, _, hb⟩ := F.onto p hp 0 (F.zero p)
    exact F.kernel p x hx (ha.symm.trans ((congrArg (F.code p) (heq a b)).trans hb))
  have hmemTwo (x : Fin 3) : F.mem 2 x :=
    descend 1 (by decide) hone x (descend 0 (by decide) hzero x (F.top x))
  have hmemThree (x : Fin 3) (hx : F.mem 3 x) : x = 0 :=
    F.bottom x (descend 3 (by decide)
      (fun a b => (hweightThree a).trans (hweightThree b).symm) x hx)
  have honto (x : Fin 3) : ∃ a : H 1 2, F.code 2 a = F.cls 2 x := by
    obtain ⟨a, _, ha⟩ := F.onto 2 (by decide) x (hmemTwo x)
    exact ⟨a, ha⟩
  let f (x : Fin 3) := Classical.choose (honto x)
  have hf (x : Fin 3) : F.code 2 (f x) = F.cls 2 x := Classical.choose_spec (honto x)
  refine ⟨f, ?_⟩
  intro x y h
  apply F.separated 2 x y (hmemTwo x) (hmemTwo y) hmemThree
  exact (hf x).symm.trans ((congrArg (F.code 2) h).trans (hf y))
