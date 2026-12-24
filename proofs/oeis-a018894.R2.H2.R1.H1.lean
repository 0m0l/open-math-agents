import OMAReductions.R_oeis_a018894_R2_H2_R1

open OMA.S_oeis_a018894

private def marks : Finset ℕ := {1,2,4,6,12,24,30,60,120,180,210}

-- Each interval has one earlier value that bounds all its non-records.
private def anchor (n : ℕ) := if n < 4 then 2 else if n < 6 then 4 else
  if n < 12 then 6 else if n < 24 then 12 else if n < 30 then 24 else
  if n < 60 then 30 else if n < 120 then 60 else if n < 180 then 120 else
  if n < 210 then 180 else 210

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem bound : ∀ i : Fin 300, let n := i.val + 1
    n ∈ marks ∨ (1 ≤ anchor n ∧ anchor n < n ∧ ratio n ≤ ratio (anchor n)) := by
  decide +kernel

private theorem marked (t : ℕ) (ht : IsRecord t) (hu : t ≤ 300) : t ∈ marks := by
  have hl := ht.1
  have h := bound ⟨t-1, by omega⟩
  change t-1+1 ∈ marks ∨ (1 ≤ anchor (t-1+1) ∧ anchor (t-1+1) < t-1+1 ∧
    ratio (t-1+1) ≤ ratio (anchor (t-1+1))) at h
  rw [Nat.sub_add_cancel hl] at h
  rcases h with h | ⟨ha,hb,hc⟩
  · exact h
  · exact (not_lt_of_ge hc (ht.2 _ ha hb)).elim

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem certificate : ∀ t ∈ marks, 1 < t →
    ∃ p ∈ ({2,3,5,7} : Finset ℕ), p.Prime ∧ p ∣ t ∧
      ∀ r ∈ marks, r < t/p → ratio r < ratio (t/p) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a018894_R2_H2_R1.H1 := by
  intro t ht hl hu
  obtain ⟨p, _, hp, hd, hs⟩ := certificate t (marked t ht hu) hl
  refine ⟨p, hp, hd, ?_⟩
  intro r hr hb _
  exact hs r (marked r hr (hb.le.trans ((Nat.div_le_self t p).trans hu))) hb
