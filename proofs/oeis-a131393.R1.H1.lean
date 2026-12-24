import OMAReductions.R_oeis_a131393_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a131393_R1.H1 := by
  have hfresh : ∀ s : OMA.S_oeis_a131393.State,
      OMA.S_oeis_a131393.target s ∉ s.positions := by
    intro s
    unfold OMA.S_oeis_a131393.target
    split
    · rename_i hne
      have hm : (OMA.S_oeis_a131393.down s).max' hne ∈ OMA.S_oeis_a131393.down s :=
        Finset.max'_mem _ _
      exact (Finset.mem_filter.mp hm).2.2.1
    · obtain ⟨b, hb⟩ := s.deltas.bddAbove
      obtain ⟨c, hc⟩ := s.positions.bddAbove
      have hbt := Int.self_le_toNat b
      have hset : ({h : ℕ | OMA.S_oeis_a131393.upOK s h} : Set ℕ).Nonempty := by
        refine ⟨b.toNat + c + 1, ?_⟩
        show 0 < b.toNat + c + 1 ∧ ((b.toNat + c + 1 : ℕ) : ℤ) ∉ s.deltas ∧
          s.current + (b.toNat + c + 1) ∉ s.positions
        refine ⟨by omega, ?_, ?_⟩
        · intro hd
          have h1 : ((b.toNat + c + 1 : ℕ) : ℤ) ≤ b := hb (Finset.mem_coe.mpr hd)
          revert h1 hbt
          generalize b.toNat = t
          intro hbt h1
          omega
        · intro hp
          have h1 : s.current + (b.toNat + c + 1) ≤ c := hc (Finset.mem_coe.mpr hp)
          omega
      obtain ⟨-, -, h3⟩ := Nat.sInf_mem hset
      exact h3
  have hpos : ∀ k : ℕ, (OMA.S_oeis_a131393.trajectory (k + 1)).positions =
      insert (OMA.S_oeis_a131393.target (OMA.S_oeis_a131393.trajectory k))
        (OMA.S_oeis_a131393.trajectory k).positions := fun k => rfl
  have hcur : ∀ k : ℕ, OMA.S_oeis_a131393.a (k + 1) =
      OMA.S_oeis_a131393.target (OMA.S_oeis_a131393.trajectory k) := fun k => rfl
  have hP : ∀ k i : ℕ, i ≤ k → OMA.S_oeis_a131393.a i ∈ (OMA.S_oeis_a131393.trajectory k).positions := by
    intro k
    induction k with
    | zero =>
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      show (1 : ℕ) ∈ ({1} : Finset ℕ)
      exact Finset.mem_singleton_self 1
    | succ k ih =>
      intro i hi
      rw [hpos]
      rcases Nat.lt_or_ge i (k + 1) with h | h
      · exact Finset.mem_insert_of_mem (ih i (by omega))
      · have hik : i = k + 1 := by omega
        subst hik
        rw [hcur]
        exact Finset.mem_insert_self _ _
  have hlt : ∀ i j : ℕ, i < j → OMA.S_oeis_a131393.a i ≠ OMA.S_oeis_a131393.a j := by
    intro i j hij heq
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have h1 := hP m i (by omega)
    rw [heq, hcur m] at h1
    exact hfresh _ h1
  intro i j hij
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hlt i j h hij
  · exact hlt j i h hij.symm
