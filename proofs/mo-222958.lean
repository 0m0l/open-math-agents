import OMAStatements.S_mo_222958

theorem OMA.solution : type_of% @OMA.S_mo_222958.main := by
  intro A _ j k hj hk hsup hcont
  let s : ℕ → A := fun n => j^[n] k
  have step (n : ℕ) : s (n + 1) = j (s n) := Function.iterate_succ_apply' j n k
  have hs : StrictMono s := by
    apply strictMono_nat_of_lt_succ
    intro n
    induction n with
    | zero => exact hk
    | succ n ih =>
      rw [step (n + 1)]
      exact (step n).trans_lt (hj ih)
  constructor
  · intro h
    have hc : OMA.S_mo_222958.CofinalSeq s := by
      intro b
      by_contra hb
      have hbd : BddAbove (Set.range s) := by
        refine ⟨b, ?_⟩
        rintro _ ⟨n, rfl⟩
        exact (lt_of_not_ge (fun hn => hb ⟨n, hn⟩)).le
      obtain ⟨a, ha⟩ := hsup s hs hbd
      have hja := hcont s a hs ha
      apply h
      refine ⟨a, hk.trans_le (ha.1 (Set.mem_range_self 1)), le_antisymm ?_ ?_⟩
      · apply hja.2
        rintro _ ⟨n, rfl⟩
        change j (s n) ≤ a
        rw [← step]
        exact ha.1 (Set.mem_range_self _)
      · apply ha.2
        rintro _ ⟨n, rfl⟩
        apply (hs (Nat.lt_succ_self n)).le.trans
        rw [step]
        exact hj.monotone (ha.1 (Set.mem_range_self _))
    refine ⟨hc, ?_⟩
    intro F
    by_cases hF : F.Nonempty
    · obtain ⟨n, hn⟩ := hc (F.max' hF)
      exact ⟨n + 1, fun a ha => (F.le_max' a ha).trans_lt
        (hn.trans_lt (hs (Nat.lt_succ_self n)))⟩
    · exact ⟨0, fun a ha => (hF ⟨a, ha⟩).elim⟩
  · rintro ⟨hc, _⟩ ⟨a, hka, hfix⟩
    obtain ⟨n, hn⟩ := hc a
    suffices h : s n < a from (not_lt_of_ge hn) h
    clear hn
    induction n with
    | zero => exact hka
    | succ n ih =>
      rw [step]
      exact (hj ih).trans_eq hfix
