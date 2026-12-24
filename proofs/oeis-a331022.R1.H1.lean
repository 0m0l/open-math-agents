import OMAReductions.R_oeis_a331022_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex)

-- Use TheBeems' construction from R1, recovering the subset by
-- deleting the (unique) part strictly larger than the square root.
theorem OMA.solution : OMA.R_oeis_a331022_R1.H1 := by
  intro k hk
  let m := Nat.sqrt k
  have hm : 4 ≤ m := Nat.le_sqrt.mpr hk
  have hm' : m * m ≤ k := Nat.sqrt_le k
  let S := (Finset.Icc 1 m).powerset
  have hc : Fintype.card (↥S) = 2 ^ m := by
    simp [S, Finset.card_powerset, Nat.card_Icc]
  have bounds (s : ↥S) {i : ℕ} (h : i ∈ s.val) : 1 ≤ i ∧ i ≤ m :=
    Finset.mem_Icc.mp (Finset.mem_powerset.mp s.property h)
  let r := fun s : ↥S => k - s.val.val.sum
  have large (s : ↥S) : m < r s := by
    have hsub : s.val ⊆ Finset.range (m + 1) := by
      intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (bounds s hi).2)
    have hsum := Finset.sum_le_sum_of_subset (f := fun i => i) hsub
    rw [Finset.sum_range_id, Nat.add_sub_cancel] at hsum
    have haux : (m+1)*m + 2*m < 2*k := by nlinarith
    unfold r
    rw [Finset.sum_val]
    simp only [id_eq]
    omega
  let f : ↥S → ↥(Nat.Partition.distincts k) := fun s =>
    let p : Nat.Partition k := ⟨r s ::ₘ s.val.val, by
      intro i hi
      rcases Multiset.mem_cons.mp hi with h | h
      · exact h.symm ▸ (Nat.zero_le m).trans_lt (large s)
      · exact (bounds s h).1, by
      rw [Multiset.sum_cons]
      have ht := large s
      unfold r at *
      omega⟩
    ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Multiset.nodup_cons.mpr
      ⟨fun h => (large s).not_ge (bounds s h).2, s.val.nodup⟩⟩⟩
  have recover (s : ↥S) (i : ℕ) :
      i ∈ s.val ↔ i ∈ (f s).val.parts ∧ i ≤ m := by
    change i ∈ s.val ↔ i ∈ r s ::ₘ s.val.val ∧ _
    rw [Multiset.mem_cons, Finset.mem_val]
    exact ⟨fun hi => ⟨Or.inr hi, (bounds s hi).2⟩, fun h =>
      h.1.resolve_left (fun he => (large s).not_ge (he ▸ h.2))⟩
  have inj : Function.Injective f := by
    intro s t h
    apply Subtype.ext
    ext i
    rw [recover, recover, h]
  exact ⟨(Fintype.equivFinOfCardEq hc).symm.toEmbedding.trans ⟨f, inj⟩⟩

