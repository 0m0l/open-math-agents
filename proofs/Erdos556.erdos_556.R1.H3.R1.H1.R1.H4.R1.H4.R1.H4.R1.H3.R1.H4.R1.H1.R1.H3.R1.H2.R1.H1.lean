import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1

private theorem boundedIndex (x : ℕ) {b : ℕ} (hx : x ≤ b) :
    ∃ i : Fin (b+1), x = i.val := ⟨⟨x, Nat.lt_succ_of_le hx⟩, rfl⟩

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 32768 in
theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro m lm hm d₁ d₂ d₃ ld hd h12 h23 hsum
  by_cases e0 : m = 14 ∧ d₁ = 1 ∧ d₂ = 1 ∧ d₃ = 1
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := e0
    right
    intro a b c ha hb hc hab hbc
    change a ≤ 7 at ha
    change b ≤ 7 at hb
    change c ≤ 7 at hc
    specialize hab rfl
    specialize hbc rfl
    refine ⟨none, ?_⟩
    obtain ⟨ic, rfl⟩ := boundedIndex c hc
    clear hc
    obtain ⟨ib, rfl⟩ := boundedIndex b hb
    clear hb
    interval_cases a <;> (revert ib ic; decide +kernel)
  by_cases e1 : m = 14 ∧ d₁ = 1 ∧ d₂ = 1 ∧ d₃ = 2
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := e1
    right
    intro a b c ha hb hc hab hbc
    change a ≤ 7 at ha
    change b ≤ 7 at hb
    change c ≤ 6 at hc
    specialize hab rfl
    clear hbc
    refine ⟨none, ?_⟩
    obtain ⟨ic, rfl⟩ := boundedIndex c hc
    clear hc
    obtain ⟨ib, rfl⟩ := boundedIndex b hb
    clear hb
    interval_cases a <;> (revert ib ic; decide +kernel)
  by_cases e2 : m = 14 ∧ d₁ = 1 ∧ d₂ = 1 ∧ d₃ = 3
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := e2
    right
    intro a b c ha hb hc hab hbc
    change a ≤ 7 at ha
    change b ≤ 7 at hb
    change c ≤ 5 at hc
    specialize hab rfl
    clear hbc
    refine ⟨none, ?_⟩
    obtain ⟨ic, rfl⟩ := boundedIndex c hc
    clear hc
    obtain ⟨ib, rfl⟩ := boundedIndex b hb
    clear hb
    interval_cases a <;> (revert ib ic; decide +kernel)
  by_cases e3 : m = 15 ∧ d₁ = 1 ∧ d₂ = 1 ∧ d₃ = 1
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := e3
    right
    intro a b c ha hb hc hab hbc
    change a ≤ 8 at ha
    change b ≤ 8 at hb
    change c ≤ 8 at hc
    specialize hab rfl
    specialize hbc rfl
    refine ⟨none, ?_⟩
    obtain ⟨ic, rfl⟩ := boundedIndex c hc
    clear hc
    obtain ⟨ib, rfl⟩ := boundedIndex b hb
    clear hb
    interval_cases a <;> (revert ib ic; decide +kernel)
  by_cases e4 : m = 15 ∧ d₁ = 1 ∧ d₂ = 1 ∧ d₃ = 2
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := e4
    right
    intro a b c ha hb hc hab hbc
    change a ≤ 8 at ha
    change b ≤ 8 at hb
    change c ≤ 6 at hc
    specialize hab rfl
    clear hbc
    refine ⟨none, ?_⟩
    obtain ⟨ic, rfl⟩ := boundedIndex c hc
    clear hc
    obtain ⟨ib, rfl⟩ := boundedIndex b hb
    clear hb
    interval_cases a <;> (revert ib ic; decide +kernel)
  by_cases e5 : m = 15 ∧ d₁ = 1 ∧ d₂ = 1 ∧ d₃ = 4
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := e5
    right
    intro a b c ha hb hc hab hbc
    change a ≤ 8 at ha
    change b ≤ 8 at hb
    change c ≤ 5 at hc
    specialize hab rfl
    clear hbc
    refine ⟨none, ?_⟩
    obtain ⟨ic, rfl⟩ := boundedIndex c hc
    clear hc
    obtain ⟨ib, rfl⟩ := boundedIndex b hb
    clear hb
    interval_cases a <;> (revert ib ic; decide +kernel)
  left
  refine ⟨none, ?_⟩
  have h2 : d₂ ≤ (m-2-d₁)/2 := by omega
  have h3 : d₃ ≤ m-2-d₁-d₂ := by omega
  interval_cases m <;> interval_cases d₁ <;>
    (norm_num at h2
     interval_cases d₂ <;>
       (norm_num at h3
        interval_cases d₃ <;> (first | decide +kernel | omega)))
