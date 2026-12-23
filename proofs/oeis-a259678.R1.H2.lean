import OMAReductions.R_oeis_a259678_R1

open OMA.S_oeis_a259678

private lemma le_partitionCount (m : ℕ) : m ≤ partitionCount m := by
  let f : Fin m → Nat.Partition m := fun k =>
    { parts := (k.1 + 1) ::ₘ Multiset.replicate (m - (k.1 + 1)) 1
      parts_pos := by
        intro x hx
        rcases Multiset.mem_cons.mp hx with rfl | hx
        · omega
        · rw [Multiset.eq_of_mem_replicate hx]
          omega
      parts_sum := by
        simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]
        omega }
  have hf : Function.Injective f := by
    intro k₁ k₂ h
    have hcard := congrArg (fun p : Nat.Partition m => Multiset.card p.parts) h
    simp only [f, Multiset.card_cons, Multiset.card_replicate] at hcard
    exact Fin.ext (by omega)
  simpa [partitionCount] using Fintype.card_le_of_injective f hf

theorem OMA.solution : OMA.R_oeis_a259678_R1.H2 := by
  intro v
  have hsub : {p : ℕ × ℕ | partitionCount p.1 ^ 2 + partitionCount p.2 ^ 2 = v} ⊆
      Set.Iic v ×ˢ Set.Iic v := by
    rintro ⟨a, b⟩ hab
    simp only [Set.mem_setOf_eq] at hab
    have ha : a ≤ partitionCount a := le_partitionCount a
    have hb : b ≤ partitionCount b := le_partitionCount b
    have ha2 : partitionCount a ≤ partitionCount a ^ 2 := by nlinarith
    have hb2 : partitionCount b ≤ partitionCount b ^ 2 := by nlinarith
    exact ⟨by simp; omega, by simp; omega⟩
  exact ((Set.finite_Iic v).prod (Set.finite_Iic v)).subset hsub
