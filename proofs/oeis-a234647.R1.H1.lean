import OMAReductions.R_oeis_a234647_R1

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_oeis_a234647_R1.H1 := by
  change ∀ n : ℕ, n / 2 ≤ (Nat.Partition.distincts n).card
  intro n
  have hsum (i : Fin (n / 2)) : ({i.val, n - i.val} : Multiset ℕ).sum = n := by
    simp
    have := i.isLt
    omega
  let p (i : Fin (n / 2)) : Nat.Partition n :=
    Nat.Partition.ofSums n {i.val, n - i.val} (hsum i)
  have hmem (i : Fin (n / 2)) : n - i.val ∈ (p i).parts := by
    have hpos : n - i.val ≠ 0 := by have := i.isLt; omega
    simp [p, Nat.Partition.ofSums, hpos]
  have hdist (i : Fin (n / 2)) : (p i).parts.Nodup := by
    have hne : i.val ≠ n - i.val := by have := i.isLt; omega
    have h : ({i.val, n - i.val} : Multiset ℕ).Nodup := by simp [hne]
    exact h.filter _
  let f : Fin (n / 2) → ↥(Nat.Partition.distincts n) := fun i =>
    ⟨p i, by simpa [Nat.Partition.distincts] using hdist i⟩
  have hf : Function.Injective f := by
    intro i j hij
    have heq : p i = p j := congrArg Subtype.val hij
    have hm : n - i.val ∈ (p j).parts := by rw [← heq]; exact hmem i
    have hm' : n - i.val ∈ ({j.val, n - j.val} : Multiset ℕ) :=
      (Multiset.mem_filter.mp hm).1
    have hc : n - i.val = j.val ∨ n - i.val = n - j.val := by simpa using hm'
    apply Fin.ext
    rcases hc with h | h <;> have hi := i.isLt <;> have hj := j.isLt <;> omega
  simpa using (Fintype.card_le_of_injective f hf)
