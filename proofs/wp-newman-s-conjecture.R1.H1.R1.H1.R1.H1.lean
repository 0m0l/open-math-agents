import OMAReductions.R_wp_newman_s_conjecture_R1_H1_R1_H1_R1

theorem p2 : Fintype.card (Nat.Partition 2) = 2 := by
  have hA : (Nat.Partition.ofSums 2 {2} rfl).parts = {2} := by
    simp [Nat.Partition.ofSums]
  have hB : (Nat.Partition.ofSums 2 {1, 1} (by decide)).parts = {1, 1} := by
    simp [Nat.Partition.ofSums]
  have key : ∀ p : Nat.Partition 2, p = Nat.Partition.ofSums 2 {2} rfl ∨
      p = Nat.Partition.ofSums 2 {1, 1} (by decide) := by
    intro p
    have hsum := p.parts_sum
    have hpos : ∀ {i : ℕ}, i ∈ p.parts → 0 < i := fun hi => p.parts_pos hi
    have hcard : p.parts.card ≤ 2 := by
      have := Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) (fun x hx => hpos hx)
      simpa [hsum] using this
    have hne : p.parts ≠ 0 := by
      intro h; rw [h] at hsum; simp at hsum
    rcases Nat.lt_or_ge p.parts.card 2 with hc | hc
    · left
      have hc1 : p.parts.card = 1 := by
        have : 0 < p.parts.card := Multiset.card_pos.mpr hne
        omega
      obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc1
      rw [ha] at hsum
      simp at hsum
      apply Nat.Partition.ext
      rw [ha, hsum, hA]
    · right
      have hc2 : p.parts.card = 2 := le_antisymm hcard hc
      obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hc2
      rw [hab] at hsum hpos
      have ha : 1 ≤ a := hpos (show a ∈ ({a, b} : Multiset ℕ) by simp)
      have hb : 1 ≤ b := hpos (show b ∈ ({a, b} : Multiset ℕ) by simp)
      simp at hsum
      have ha1 : a = 1 := by omega
      have hb1 : b = 1 := by omega
      apply Nat.Partition.ext
      rw [hab, ha1, hb1, hB]
  have huniv : (Finset.univ : Finset (Nat.Partition 2)) =
      {Nat.Partition.ofSums 2 {2} rfl, Nat.Partition.ofSums 2 {1, 1} (by decide)} := by
    ext p; simpa using key p
  rw [← Finset.card_univ, huniv, Finset.card_pair]
  intro h
  have h' := congrArg Nat.Partition.parts h
  rw [hA, hB] at h'
  have := congrArg (Multiset.count 2) h'
  simp at this

theorem OMA.solution : OMA.R_wp_newman_s_conjecture_R1_H1_R1_H1_R1.H1 := by
  intro M _ hM2 r hr
  subst hM2
  interval_cases r
  · exact ⟨2, by rw [p2]⟩
  · exact ⟨0, by rw [Fintype.card_unique]⟩
