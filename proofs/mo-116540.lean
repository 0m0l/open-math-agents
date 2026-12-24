import OMAStatements.S_mo_116540

open OMA.S_mo_116540

theorem OMA.solution : type_of% @OMA.S_mo_116540.main := by
  rintro R M _ _ _ T f ⟨d, hd⟩
  constructor
  · have existence : ∃ p, Division T f p := by
      induction d generalizing f with
      | zero =>
        exact ⟨(0, fun _ => 0), ⟨0, fun _ _ => rfl⟩,
          by simp [hd 0 le_rfl], fun n => by simp [hd (n+1) (Nat.zero_le _)]⟩
      | succ d ih =>
        obtain ⟨⟨c, g⟩, ⟨b, hb⟩, h0, hs⟩ := ih (fun n => f (n+1))
          (fun n h => hd (n+1) (Nat.succ_le_succ h))
        let q : ℕ → M := fun n => Nat.casesOn n c g
        refine ⟨(f 0 + T c, q), ⟨b+1, ?_⟩, ?_, ?_⟩
        · rintro (_ | n) h
          · omega
          exact hb n (by omega)
        · exact (add_sub_cancel_right (f 0) (T c)).symm
        · rintro (_ | n)
          · exact h0
          exact hs n
    obtain ⟨p, hp⟩ := existence
    refine ⟨p, hp, ?_⟩
    intro q hq
    obtain ⟨a, ha⟩ := hp.1
    obtain ⟨b, hb⟩ := hq.1
    have aux (k n : ℕ) (h : a+b ≤ n+k) : q.2 n = p.2 n := by
      induction k generalizing n with
      | zero => rw [ha n (by omega), hb n (by omega)]
      | succ k ih =>
        have e := (hq.2.2 n).symm.trans (hp.2.2 n)
        rw [ih (n+1) (by omega)] at e
        simp only [sub_eq_add_neg] at e
        exact add_right_cancel e
    have eq : q.2 = p.2 := funext fun n => aux (a+b) n (by omega)
    have e := hq.2.1.symm.trans hp.2.1
    rw [eq] at e
    simp only [sub_eq_add_neg] at e
    exact Prod.ext (add_right_cancel e) eq
  · rintro N _ _ S u hu p ⟨⟨b, hb⟩, h0, hs⟩
    refine ⟨⟨b, fun n h => ?_⟩, ?_, fun n => ?_⟩
    · exact (congrArg u (hb n h)).trans (map_zero u)
    · simpa only [Function.comp_apply, map_sub, hu] using congrArg u h0
    · simpa only [Function.comp_apply, map_sub, hu] using congrArg u (hs n)
