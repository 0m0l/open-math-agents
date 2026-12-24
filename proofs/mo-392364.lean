import OMAStatements.S_mo_392364

open OMA.S_mo_392364

theorem OMA.solution : type_of% @OMA.S_mo_392364.main := by
  classical
  intro ι inst K w down hw
  let S : Finset ℝ := insert 1 ((Finset.univ.image w).filter (fun a => 0 < a))
  have hs : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let δ := S.min' hs
  have hd : 0 < δ := by
    have hm : δ ∈ S := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hm with h | h
    · rw [h]
      exact zero_lt_one
    · exact (Finset.mem_filter.mp h).2
  have bound (i : ι) (hi : w i ≠ 0) : δ ≤ w i := by
    apply Finset.min'_le
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem w (Finset.mem_univ i), (hw i).lt_of_ne (Ne.symm hi)⟩)
  refine ⟨δ, hd, ?_⟩
  intro e he hed
  let z := fun (x : ι → ℝ) (i : ι) => if w i = 0 then x i else 0
  let m := fun x => ∑ i, z x i
  have pos (x : ι → ℝ) (hx : low K w e x) : 0 < m x := by
    have h : δ * (∑ i, x i) ≤ height w x + δ * m x := by
      unfold height m
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : w i = 0
      · simp [z, hi]
      · simpa [z, hi] using mul_le_mul_of_nonneg_right (bound i hi) (hx.1.1 i)
    rw [hx.1.2.1, mul_one] at h
    exact pos_of_mul_pos_right (by linarith [hx.2] : 0 < δ * m x) hd.le
  let r := fun x i => z x i / m x
  let H := fun p : ℝ × (ι → ℝ) => fun i => (1 - p.1) * p.2 i + p.1 * r p.2 i
  have hh (t : ℝ) (x : ι → ℝ) : height w (H (t,x)) = (1-t) * height w x := by
    unfold height
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : w i = 0
    · simp [hi]
    · simp [H, r, z, hi]
      ring
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · have cz (i : ι) : Continuous (fun p : ℝ × (ι → ℝ) => z p.2 i) := by
      by_cases hi : w i = 0 <;> simp [z, hi] <;> fun_prop
    have cm : Continuous (fun p : ℝ × (ι → ℝ) => m p.2) := by
      unfold m
      exact continuous_finsetSum _ (fun i _ => cz i)
    apply continuousOn_pi.mpr
    intro i
    unfold H r
    refine ContinuousOn.add (by fun_prop) (ContinuousOn.mul (by fun_prop) ?_)
    exact (cz i).continuousOn.div cm.continuousOn (fun p hp => (pos p.2 hp).ne')
  · intro x _
    constructor
    · funext i
      simp [H]
    · simp [hh]
  · intro x hx t ht
    have hm := pos x hx
    have ht' := sub_nonneg.mpr ht.2
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      have hz : 0 ≤ z x i := by
        unfold z
        split
        · exact hx.1.1 i
        · exact le_rfl
      exact add_nonneg (mul_nonneg ht' (hx.1.1 i)) (mul_nonneg ht.1 (div_nonneg hz hm.le))
    · have hr : ∑ i, r x i = 1 := by
        unfold r
        rw [← Finset.sum_div]
        exact div_self hm.ne'
      change ∑ i, ((1-t) * x i + t * r x i) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.1.2.1, hr]
      ring
    · apply down _ hx.1.2.2
      intro i hi
      change 0 < H (t,x) i at hi
      change 0 < x i
      by_contra hn
      have hzero := le_antisymm (le_of_not_gt hn) (hx.1.1 i)
      simp [H, r, z, hzero] at hi
    · rw [hh]
      have hnon : 0 ≤ height w x :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hx.1.1 i)
      nlinarith [hx.2, ht.1]
  · intro x hx hzero t
    have hz (i : ι) : z x i = x i := by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hw j) (hx.1 j))).mp hzero i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hi with h | h <;> simp [z, h]
    have hm : m x = 1 := by simp only [m, hz, hx.2.1]
    funext i
    simp [H, r, hm, hz]
    ring
