import OMAStatements.S_mo_312838

theorem OMA.solution : type_of% @OMA.S_mo_312838.main := by
  intro B _ _ hat
  classical
  let sp : B → B := fun x => if h : x ≠ ⊥ then Classical.choose (hat x h) else ⊥
  have sp_spec : ∀ x : B, x ≠ ⊥ → ⊥ < sp x ∧ sp x < x := fun x h => by
    simp only [sp, dif_pos h]
    exact Classical.choose_spec (hat x h)
  let xs : ℕ → B := fun n => Nat.rec ⊤ (fun _ x => x \ sp x) n
  have xs_succ : ∀ n, xs (n + 1) = xs n \ sp (xs n) := fun n => rfl
  have xs_ne : ∀ n, xs n ≠ ⊥ := by
    intro n
    induction n with
    | zero => exact top_ne_bot
    | succ n ih =>
      rw [xs_succ]
      intro h
      have hlt := (sp_spec _ ih).2
      rw [sdiff_eq_bot_iff] at h
      exact absurd (lt_of_lt_of_le hlt h) (lt_irrefl _)
  let d := ⨅ n, xs n
  have hd : ∀ n, d ≤ xs n := fun n => iInf_le _ n
  -- the split-off pieces
  have y_le : ∀ n, sp (xs n) ≤ xs n \ d := by
    intro n
    rw [le_sdiff]
    refine ⟨(sp_spec _ (xs_ne n)).2.le, ?_⟩
    have h1 : Disjoint (sp (xs n)) (xs (n + 1)) := by
      rw [xs_succ]; exact disjoint_sdiff_self_right
    exact h1.mono_right (hd (n + 1))
  have y_ne : ∀ n, sp (xs n) ≠ ⊥ := fun n => (sp_spec _ (xs_ne n)).1.ne'
  have y_disj : ∀ n, Disjoint (sp (xs n)) (xs (n + 1) \ d) := by
    intro n
    rw [xs_succ]
    exact disjoint_sdiff_self_right.mono_right sdiff_le
  refine ⟨fun n => xs n \ d, ?_, ?_, ?_⟩
  · apply strictAnti_nat_of_succ_lt
    intro n
    refine lt_of_le_of_ne (sdiff_le_sdiff_right ?_) ?_
    · rw [xs_succ]; exact sdiff_le
    · intro heq
      have h1 := y_le n
      rw [← heq] at h1
      exact y_ne n ((y_disj n).eq_bot_of_le h1)
  · intro n h
    exact y_ne n (le_bot_iff.mp (h ▸ y_le n))
  · intro c hc
    have h1 : c ≤ d := le_iInf fun n => (hc n).trans sdiff_le
    have h2 : Disjoint c d := by
      have := hc 0
      rw [le_sdiff] at this
      exact this.2
    exact h2.eq_bot_of_le h1
