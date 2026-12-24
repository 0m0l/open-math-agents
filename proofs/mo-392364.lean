import OMAStatements.S_mo_392364

open OMA.S_mo_392364

theorem OMA.solution : type_of% @OMA.S_mo_392364.main := by
  classical
  intro ι _ K w down hw
  let weights := insert (1 : ℝ) ((Finset.univ.filter fun i => 0 < w i).image w)
  have hn : weights.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let δ := weights.min' hn
  have hδ : 0 < δ := by
    have hm : δ ∈ weights := weights.min'_mem hn
    change δ ∈ insert (1 : ℝ) ((Finset.univ.filter fun i => 0 < w i).image w) at hm
    rcases Finset.mem_insert.mp hm with heq | hm
    · simp [heq]
    · rcases Finset.mem_image.mp hm with ⟨i, hi, heq⟩
      exact heq ▸ (Finset.mem_filter.mp hi).2
  have hbound (i : ι) (hi : w i ≠ 0) : δ ≤ w i := by
    apply weights.min'_le
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (hw i) (Ne.symm hi)⟩, rfl⟩)
  refine ⟨δ, hδ, ?_⟩
  intro e he heδ
  let z (x : ι → ℝ) (i : ι) := if w i = 0 then x i else 0
  let m (x : ι → ℝ) := ∑ i, z x i
  let r (x : ι → ℝ) (i : ι) := z x i / m x
  let H (p : ℝ × (ι → ℝ)) (i : ι) := (1 - p.1) * p.2 i + p.1 * r p.2 i
  have mass_pos (x : ι → ℝ) (hx : low K w e x) : 0 < m x := by
    have hb : δ * (1 - m x) ≤ height w x := by
      have hs : ∑ i, δ * (x i - z x i) ≤ ∑ i, w i * x i := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : w i = 0
        · simp [z, hi]
        · simpa [z, hi] using mul_le_mul_of_nonneg_right (hbound i hi) (hx.1.1 i)
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hx.1.2.1] at hs
      exact hs
    by_contra! hm
    have hmul := mul_nonpos_of_nonneg_of_nonpos hδ.le hm
    have hlt := hx.2.trans_le heδ
    linarith
  have sum_r (x : ι → ℝ) (hx : low K w e x) : ∑ i, r x i = 1 := by
    change ∑ i, z x i / m x = 1
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ (mass_pos x hx).ne'
  have height_r (x : ι → ℝ) : height w (r x) = 0 := by
    unfold height
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : w i = 0 <;> simp [r, z, hi]
  have height_H (t : ℝ) (x : ι → ℝ) :
      height w (H (t,x)) = (1 - t) * height w x := by
    calc
      _ = ∑ i, ((1 - t) * (w i * x i) + t * (w i * r x i)) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [H]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        change (1 - t) * height w x + t * height w (r x) = _
        rw [height_r, mul_zero, add_zero]
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · have cx (i : ι) : Continuous (fun p : ℝ × (ι → ℝ) => p.2 i) :=
      (continuous_apply i).comp continuous_snd
    have cz (i : ι) : Continuous (fun p : ℝ × (ι → ℝ) => z p.2 i) := by
      by_cases hi : w i = 0
      · simpa [z, hi] using cx i
      · simpa [z, hi] using (continuous_const : Continuous (fun _ : ℝ × (ι → ℝ) => (0 : ℝ)))
    have cm : Continuous (fun p : ℝ × (ι → ℝ) => m p.2) :=
      continuous_finsetSum _ (fun i _ => cz i)
    apply continuousOn_pi.2
    intro i
    have cr : ContinuousOn (fun p : ℝ × (ι → ℝ) => r p.2 i) {p | low K w e p.2} :=
      (cz i).continuousOn.div cm.continuousOn (fun p hp => (mass_pos p.2 hp).ne')
    have ct : ContinuousOn (fun p : ℝ × (ι → ℝ) => p.1) {p | low K w e p.2} :=
      continuous_fst.continuousOn
    exact ((continuous_const.continuousOn.sub ct).mul (cx i).continuousOn).add (ct.mul cr)
  · intro x hx
    constructor
    · funext i
      simp [H]
    · simpa using height_H 1 x
  · intro x hx t ht
    have htn : 0 ≤ t := ht.1
    have htc : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hr (i : ι) : 0 ≤ r x i := by
      apply div_nonneg _ (mass_pos x hx).le
      by_cases hi : w i = 0 <;> simp [z, hi, hx.1.1 i]
    refine ⟨⟨fun i => add_nonneg (mul_nonneg htc (hx.1.1 i)) (mul_nonneg htn (hr i)),
      ?_, down _ hx.1.2.2 _ ?_⟩, ?_⟩
    · change ∑ i, ((1 - t) * x i + t * r x i) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.1.2.1, sum_r x hx]
      ring
    · intro i hi
      change 0 < H (t,x) i at hi
      change 0 < x i
      by_contra! hxi
      have hz : x i = 0 := le_antisymm hxi (hx.1.1 i)
      simpa [H, r, z, hz] using hi
    · have hnonneg : 0 ≤ height w x :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hx.1.1 i))
      rw [height_H]
      exact lt_of_le_of_lt (mul_le_of_le_one_left hnonneg (by linarith)) hx.2
  · intro x hx hzero t
    have hz : z x = x := by
      funext i
      by_cases hi : w i = 0
      · simp [z, hi]
      · have hle : w i * x i ≤ height w x :=
          Finset.single_le_sum (fun j _ => mul_nonneg (hw j) (hx.1 j)) (Finset.mem_univ i)
        rw [hzero] at hle
        have hwp : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hi)
        have hxi : x i = 0 := by
          by_contra hne
          exact (not_lt_of_ge hle) (mul_pos hwp (lt_of_le_of_ne (hx.1 i) (Ne.symm hne)))
        simp [z, hi, hxi]
    have hm : m x = 1 := by
      change ∑ i, z x i = 1
      rw [hz]
      exact hx.2.1
    funext i
    change (1 - t) * x i + t * (z x i / m x) = x i
    rw [hz, hm, div_one]
    ring
