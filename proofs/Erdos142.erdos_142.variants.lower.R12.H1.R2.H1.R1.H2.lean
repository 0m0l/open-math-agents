import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R2_H1_R1
open Finset

/-! Translating a fullest block into the first interval. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R2_H1_R1.H2 := by
  classical
  intro k M B hM hB S hS hfree
  let f := fun x : ℕ => (x - 1) / M
  let block := fun j : ℕ => S.filter (fun x => f x = j)
  have maps (x : ℕ) (hx : x ∈ S) : f x ∈ range B := by
    have := mem_Icc.1 (hS hx)
    exact mem_range.2 ((Nat.div_lt_iff_lt_mul hM).2 (by omega))
  obtain ⟨j, hj, hmax⟩ := exists_max_image (range B)
    (fun i => (block i).card) ⟨0, mem_range.2 hB⟩
  have total : (∑ i ∈ range B, (block i).card) = S.card := by
    dsimp [block]
    rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.2 maps]
  let c := j * M
  have bounds {x : ℕ} (hx : x ∈ block j) : c < x ∧ x ≤ c + M := by
    obtain ⟨hs, he⟩ := mem_filter.1 hx
    have := mem_Icc.1 (hS hs)
    change (x - 1) / M = j at he
    have lo := (Nat.le_div_iff_mul_le hM).1 he.ge
    have hi := (Nat.div_lt_iff_lt_mul hM).1 (show (x-1)/M < j+1 by omega)
    rw [Nat.add_mul, Nat.one_mul] at hi
    dsimp [c]
    omega
  let A := (block j).image (fun x => x - c)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    have := bounds hx
    exact mem_Icc.2 ⟨by omega, by omega⟩
  · intro t ht hp
    obtain ⟨a, d, hc, he⟩ := hp
    let g := fun x : ℕ => c + x
    have hg : Function.Injective g := fun _ _ h => Nat.add_left_cancel h
    apply hfree (g '' t)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz, eq⟩ := mem_image.1 (ht hx)
      have := bounds hz
      have eg : g x = z := by dsimp [g]; omega
      rw [eg]
      exact (mem_filter.1 hz).1
    · refine ⟨c + a, d, ?_, ?_⟩
      · rw [← hc]
        exact ENat.card_congr (Equiv.Set.image g t hg).symm
      · rw [he]
        ext x
        constructor
        · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
          exact ⟨i, hi, Nat.add_assoc _ _ _⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨_, ⟨i, hi, rfl⟩, (Nat.add_assoc _ _ _).symm⟩
  · have hcard : A.card = (block j).card := by
      apply card_image_of_injOn
      intro x hx y hy eq
      have := bounds hx
      have := bounds hy
      dsimp at eq
      omega
    rw [hcard, ← total]
    exact (sum_le_sum hmax).trans_eq (by simp)
