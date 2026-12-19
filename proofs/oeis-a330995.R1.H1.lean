import OMAReductions.R_oeis_a330995_R1

/-! Compute small ordinary and strict partition counts by removing a largest allowed part. -/

open Finset OMA.S_oeis_a330995

private noncomputable def bounded (strict : Bool) (m n : ℕ) : Finset (Nat.Partition n) := by
  classical
  exact univ.filter fun p => (∀ x ∈ p.parts, x ≤ m) ∧ (strict = true → p.parts.Nodup)

private theorem mem_bounded {strict : Bool} {m n : ℕ} {p : Nat.Partition n} :
    p ∈ bounded strict m n ↔ (∀ x ∈ p.parts, x ≤ m) ∧ (strict = true → p.parts.Nodup) := by
  classical
  simp [bounded]

private theorem card_bounded_zero (strict : Bool) (n : ℕ) :
    (bounded strict 0 n).card = if n = 0 then 1 else 0 := by
  classical
  by_cases hn : n = 0
  · subst n
    have he : bounded strict 0 0 = univ := by
      ext p
      rw [mem_bounded]
      refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
      simp
    simp [he]
  · have he : bounded strict 0 n = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hz : p.parts = 0 := Multiset.eq_zero_of_forall_notMem fun x hx =>
        (p.parts_pos hx).not_ge ((mem_bounded.mp hp).1 x hx)
      exact hn (by simpa [hz] using p.parts_sum.symm)
    simp [he, hn]

private theorem card_bounded_step (strict : Bool) (m n : ℕ) :
    (bounded strict (m + 1) n).card = (bounded strict m n).card +
      if m + 1 ≤ n then (bounded strict (if strict then m else m + 1) (n - (m + 1))).card else 0 := by
  classical
  let S := bounded strict (m + 1) n
  let hasPart : Nat.Partition n → Prop := fun p => m + 1 ∈ p.parts
  have without : S.filter (fun p => ¬ hasPart p) = bounded strict m n := by
    ext p
    simp only [mem_filter, S, mem_bounded, hasPart]
    constructor
    · rintro ⟨⟨h, hstrict⟩, hn⟩
      refine ⟨fun x hx => ?_, hstrict⟩
      have hb := h x hx
      have hxne : x ≠ m + 1 := fun he => hn (he ▸ hx)
      omega
    · rintro ⟨h, hstrict⟩
      refine ⟨⟨fun x hx => (h x hx).trans (Nat.le_succ _), hstrict⟩, ?_⟩
      intro hp
      have hm := h (m + 1) hp
      omega
  change S.card = _
  rw [← card_filter_add_card_filter_not (s := S) (p := hasPart), without, add_comm]
  congr 1
  by_cases hm : m + 1 ≤ n
  · rw [if_pos hm]
    let e := Nat.Partition.partitionWithPartEquiv (n := n) (a := m + 1) (by omega) hm
    have from_remove (q : Nat.Partition (n - (m + 1))) :
        (e.symm q).1 ∈ S.filter hasPart ↔
          q ∈ bounded strict (if strict then m else m + 1) (n - (m + 1)) := by
      simp only [S, mem_filter, hasPart, mem_bounded, e,
        Nat.Partition.partitionWithPartEquiv_symm_apply_parts, Multiset.mem_cons,
        Multiset.nodup_cons, true_or, and_true]
      cases strict
      · simp only [Bool.false_eq_true, false_implies, and_true, if_false]
        constructor
        · intro h x hx
          exact h x (Or.inr hx)
        · intro h x hx
          rcases hx with rfl | hx
          · exact le_rfl
          · exact h x hx
      · simp only [if_true, true_implies]
        constructor
        · rintro ⟨h, hn, hd⟩
          refine ⟨fun x hx => ?_, hd⟩
          have hb := h x (Or.inr hx)
          have hxne : x ≠ m + 1 := fun he => hn (he ▸ hx)
          omega
        · rintro ⟨h, hd⟩
          refine ⟨?_, ?_, hd⟩
          · intro x hx
            rcases hx with rfl | hx
            · exact le_rfl
            · exact (h x hx).trans (Nat.le_succ _)
          · intro hx
            have hy := h (m + 1) hx
            omega
    let forward (p : Nat.Partition n) (hp : p ∈ S.filter hasPart) := e ⟨p, (mem_filter.mp hp).2⟩
    refine card_bij' forward (fun q _ => (e.symm q).1) ?_ ?_ ?_ ?_
    · intro p hp
      apply (from_remove (forward p hp)).mp
      simpa [forward] using hp
    · exact fun q hq => (from_remove q).mpr hq
    · intro p hp
      simp [forward]
    · intro q hq
      change e ⟨(e.symm q).1, _⟩ = q
      exact e.apply_symm_apply q
  · rw [if_neg hm, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact hm (Nat.Partition.le_of_mem_parts ((mem_filter.mp hp).2))

private def count (strict : Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, 0, n => if n = 0 then 1 else 0
  | fuel + 1, m + 1, n => count strict fuel m n +
      if m + 1 ≤ n then count strict fuel (if strict then m else m + 1) (n - (m + 1)) else 0

private theorem count_eq (strict : Bool) (fuel m n : ℕ) (h : m + n < fuel) :
    count strict fuel m n = (bounded strict m n).card := by
  induction fuel generalizing m n with
  | zero => omega
  | succ fuel ih =>
    cases m with
    | zero => exact (card_bounded_zero strict n).symm
    | succ m =>
      rw [count, card_bounded_step, ih m n (by omega)]
      by_cases hm : m + 1 ≤ n
      · simp only [if_pos hm]
        congr 1
        apply ih
        cases strict <;> simp <;> omega
      · simp [hm]

private theorem P_count (n : ℕ) : P n = count false (n + n + 1) n n := by
  classical
  have he : bounded false n n = univ := by
    ext p
    rw [mem_bounded]
    refine ⟨fun _ => mem_univ _, fun _ => ⟨fun _ hp => Nat.Partition.le_of_mem_parts hp, ?_⟩⟩
    intro he
    contradiction
  rw [count_eq false _ _ _ (by omega), he]
  rfl

private theorem Q_count (n : ℕ) : Q n = count true (n + n + 1) n n := by
  classical
  have he : bounded true n n = Nat.Partition.distincts n := by
    ext p
    simp only [mem_bounded, Nat.Partition.distincts, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2 trivial, fun h => ⟨fun _ hp => Nat.Partition.le_of_mem_parts hp, fun _ => h⟩⟩
  rw [count_eq true _ _ _ (by omega), he]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a330995_R1.H1 := by
  intro n hn
  interval_cases n <;> rw [a, P_count, Q_count] <;> decide +kernel
