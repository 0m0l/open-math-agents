import OMAReductions.R_oeis_a209312_R1_H2_R1

open OMA.S_oeis_a209312

private def Covers (s : Finset ℕ) : Prop :=
  ∀ k, k ≤ ∑ d ∈ s, d → ∃ t : Finset ℕ, t ⊆ s ∧ ∑ d ∈ t, d = k

private theorem covers_empty : Covers ∅ := by
  intro k hk
  simp only [Finset.sum_empty] at hk
  exact ⟨∅, Finset.Subset.rfl, by simp [Nat.eq_zero_of_le_zero hk]⟩

private theorem covers_insert {s : Finset ℕ} {a : ℕ} (h : Covers s) (fresh : a ∉ s)
    (gap : a ≤ (∑ d ∈ s, d) + 1) : Covers (insert a s) := by
  intro k hk
  rw [Finset.sum_insert fresh] at hk
  by_cases small : k ≤ ∑ d ∈ s, d
  · obtain ⟨t, sub, val⟩ := h k small
    exact ⟨t, sub.trans (Finset.subset_insert _ _), val⟩
  · obtain ⟨t, sub, val⟩ := h (k-a) (by omega)
    exact ⟨insert a t, Finset.insert_subset_insert _ sub, by
      rw [Finset.sum_insert (fun ha => fresh (sub ha)), val]; omega⟩

private theorem member_le_total {s : Finset ℕ} {d : ℕ} (h : d ∈ s) : d ≤ ∑ x ∈ s, x :=
  Finset.single_le_sum (fun i _ => Nat.zero_le i) h

-- If every integer through the largest element is representable, the same
-- holds through the full sum. For a largest element a, a representation of
-- any k < a uses only the smaller elements.
private theorem covers_of_initial (s : Finset ℕ)
    (initial : ∀ a ∈ s, ∀ k ≤ a, ∃ t : Finset ℕ, t ⊆ s ∧ ∑ d ∈ t, d = k) : Covers s := by
  induction s using Finset.induction_on_max with
  | empty => exact covers_empty
  | insert a s max ih =>
    have fresh : a ∉ s := fun h => (lt_irrefl a) (max a h)
    have below (k : ℕ) (small : k < a) : ∃ t : Finset ℕ, t ⊆ s ∧ ∑ d ∈ t, d = k := by
      obtain ⟨t, sub, val⟩ := initial a (Finset.mem_insert_self _ _) k small.le
      refine ⟨t, ?_, val⟩
      intro d hd
      rcases Finset.mem_insert.mp (sub hd) with rfl | h
      · have h := member_le_total hd
        omega
      · exact h
    have cov := ih (fun d hd k le => below k (le.trans_lt (max d hd)))
    apply covers_insert cov fresh
    by_cases hz : a = 0
    · omega
    · obtain ⟨t, sub, val⟩ := below (a-1) (by omega)
      have h : (∑ d ∈ t, d) ≤ ∑ d ∈ s, d := Finset.sum_le_sum_of_subset sub
      omega

-- For k <= u*m write k = u*q+r. Represent q with divisors of m and scale
-- them by u. Every divisor used to represent r is below u, so these two
-- collections cannot overlap, even if u and m share prime factors.
-- Margenstern's multiplication criterion is recorded by Pollack and Thompson
-- in Practical pretenders, Lemma 2.2 (doi:10.5486/PMD.2013.5428).
private theorem practical_mul {m u : ℕ} (hm : Practical m) (pos : 0 < u)
    (small : u ≤ (∑ d ∈ m.divisors, d) + 1) : Practical (m*u) := by
  have positive : 0 < m := hm.1
  have productPositive := Nat.mul_pos positive pos
  refine ⟨productPositive, covers_of_initial _ ?_⟩
  intro a ha k bound
  have ha' : a ≤ m*u := Nat.le_of_dvd productPositive (Nat.dvd_of_mem_divisors ha)
  have kBound : k ≤ m*u := bound.trans ha'
  have mBound : m ≤ ∑ d ∈ m.divisors, d := member_le_total (Nat.mem_divisors_self _ positive.ne')
  have quotBound : k/u ≤ (∑ d ∈ m.divisors, d) := by
    have h := Nat.div_le_div_right (c := u) kBound
    rw [Nat.mul_div_cancel _ pos] at h
    exact h.trans mBound
  obtain ⟨high, highSub, highVal⟩ := hm.2 (k/u) quotBound
  have remBound := Nat.mod_lt k pos
  obtain ⟨low, lowSub, lowVal⟩ := hm.2 (k%u) (by omega)
  let scaled := high.image (fun d => u*d)
  have disj : Disjoint scaled low := by
    apply Finset.disjoint_left.mpr
    intro z hz hl
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz
    have dpos := Nat.pos_of_mem_divisors (highSub hd)
    have ge : u ≤ u*d := Nat.le_mul_of_pos_right u dpos
    have le := member_le_total hl
    omega
  refine ⟨scaled ∪ low, ?_, ?_⟩
  · apply Finset.union_subset
    · intro z hz
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz
      apply Nat.mem_divisors.mpr
      refine ⟨?_, productPositive.ne'⟩
      simpa only [Nat.mul_comm m u] using Nat.mul_dvd_mul_left u (Nat.dvd_of_mem_divisors (highSub hd))
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors (lowSub hd)).trans (dvd_mul_right m u), productPositive.ne'⟩
  · rw [Finset.sum_union disj]
    have val : (∑ d ∈ scaled, d) = u * (∑ d ∈ high, d) := by
      dsimp only [scaled]
      rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left pos h), Finset.mul_sum]
    rw [val, highVal, lowVal, Nat.add_comm, Nat.mod_add_div]

theorem OMA.solution : OMA.R_oeis_a209312_R1_H2_R1.H1 := by
  intro m t hm lo hi
  have left := practical_mul hm (show 0 < t-1 by omega) (by omega)
  have right := practical_mul hm (show 0 < t+1 by omega) (by omega)
  have less : m < m*t := by
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (by omega : 1 < t) hm.1
  refine ⟨hm, less, Or.inr ⟨?_, ?_⟩⟩
  · simpa only [Nat.mul_sub_left_distrib, Nat.mul_one] using left
  · simpa only [Nat.mul_add, Nat.mul_one] using right
