import OMAStatements.S_mo_482894
import Mathlib

-- Problem: mo-482894
-- Upstream: https://mathoverflow.net/questions/482894
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482894.main) := by
  rintro ⟨V, V', _, _, _, _, K, K', -, -, hK'⟩
  apply hK'
  obtain ⟨e⟩ : Nonempty (V' ≃ Fin (Fintype.card V')) := ⟨Fintype.equivFin V'⟩
  have hS : ∀ s : Finset V', convexHull ℝ ((fun v => Pi.single (e v) (1:ℝ)) '' (s : Set V')) ⊆
      {x : Fin (Fintype.card V') → ℝ | (∀ i, 0 ≤ x i) ∧ (∀ i, e.symm i ∉ s → x i = 0) ∧
        ∑ i, x i = 1} := by
    intro s
    apply convexHull_min
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨fun i => ?_, fun i hi => ?_, ?_⟩
      · simp only [Pi.single_apply]
        split_ifs <;> simp
      · have hne : i ≠ e v := by
          rintro rfl
          exact hi (by simpa using hv)
        simp [hne]
      · simp [Pi.single_apply]
    · intro x hx y hy a b ha hb hab
      obtain ⟨hx0, hx1, hx2⟩ := hx
      obtain ⟨hy0, hy1, hy2⟩ := hy
      refine ⟨fun i => ?_, fun i hi => ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hx0 i)) (mul_nonneg hb (hy0 i))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx1 i hi, hy1 i hi, mul_zero,
          add_zero]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx2, hy2, mul_one, mul_one, hab]
  have hK : ∀ s : Finset V', ∀ x : Fin (Fintype.card V') → ℝ, (∀ i, 0 ≤ x i) →
      (∀ i, e.symm i ∉ s → x i = 0) → ∑ i, x i = 1 →
      x ∈ convexHull ℝ ((fun v => Pi.single (e v) (1:ℝ)) '' (s : Set V')) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x hx0 hx1 hx2
      exfalso
      have h0 : ∀ i, x i = 0 := fun i => hx1 i (Finset.notMem_empty _)
      simp [h0] at hx2
    | @insert a s ha ih =>
      intro x hx0 hx1 hx2
      have htle : x (e a) ≤ 1 := by
        rw [← hx2]
        exact Finset.single_le_sum (fun i _ => hx0 i) (Finset.mem_univ (e a))
      have hmem : (Pi.single (e a) (1:ℝ) : Fin (Fintype.card V') → ℝ) ∈ convexHull ℝ
          ((fun v => Pi.single (e v) (1:ℝ)) '' ((insert a s : Finset V') : Set V')) := by
        apply subset_convexHull
        exact Set.mem_image_of_mem _ (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
      have hmono : convexHull ℝ ((fun v => (Pi.single (e v) (1:ℝ) : Fin (Fintype.card V') → ℝ))
          '' (s : Set V')) ⊆
          convexHull ℝ ((fun v => Pi.single (e v) (1:ℝ)) '' ((insert a s : Finset V') : Set V')) :=
        convexHull_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))
      rcases eq_or_lt_of_le htle with h1 | h1
      · have hrest : ∀ i ∈ Finset.univ.erase (e a), x i = 0 := by
          apply (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hx0 i)).mp
          have := Finset.add_sum_erase Finset.univ x (Finset.mem_univ (e a))
          rw [hx2, h1] at this
          exact add_left_cancel (this.trans (add_zero 1).symm)
        have hxe : x = Pi.single (e a) (1:ℝ) := by
          funext i
          by_cases hi : i = e a
          · rw [hi, h1]
            simp
          · rw [Pi.single_apply, if_neg hi]
            exact hrest i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
        rw [hxe]
        exact hmem
      · have hpos : 0 < 1 - x (e a) := sub_pos.mpr h1
        let y : Fin (Fintype.card V') → ℝ :=
          fun i => (x i - if i = e a then x (e a) else 0) / (1 - x (e a))
        have hy0 : ∀ i, 0 ≤ y i := by
          intro i
          apply div_nonneg _ hpos.le
          split_ifs with hi
          · rw [hi, sub_self]
          · rw [sub_zero]
            exact hx0 i
        have hy1 : ∀ i, e.symm i ∉ s → y i = 0 := by
          intro i hi
          show (x i - if i = e a then x (e a) else 0) / (1 - x (e a)) = 0
          split_ifs with hia
          · rw [hia, sub_self, zero_div]
          · have hni : e.symm i ∉ insert a s := by
              rw [Finset.mem_insert, not_or]
              refine ⟨fun h => hia ?_, hi⟩
              rw [← h]
              simp
            rw [hx1 i hni, sub_zero, zero_div]
        have hy2 : ∑ i, y i = 1 := by
          show ∑ i, (x i - if i = e a then x (e a) else 0) / (1 - x (e a)) = 1
          simp only [div_eq_mul_inv]
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, hx2]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
          exact mul_inv_cancel₀ hpos.ne'
        have hyx : x = x (e a) • Pi.single (e a) (1:ℝ) + (1 - x (e a)) • y := by
          funext i
          have key : (1 - x (e a)) * ((x i - if i = e a then x (e a) else 0) / (1 - x (e a))) =
              x i - if i = e a then x (e a) else 0 :=
            mul_div_cancel₀ _ hpos.ne'
          show x i = x (e a) * (Pi.single (e a) (1:ℝ) : Fin (Fintype.card V') → ℝ) i +
            (1 - x (e a)) * ((x i - if i = e a then x (e a) else 0) / (1 - x (e a)))
          rw [key, Pi.single_apply]
          split_ifs with hi
          · simp
          · simp
        rw [hyx]
        exact convex_convexHull ℝ _ hmem (hmono (ih y hy0 hy1 hy2)) (hx0 (e a)) hpos.le
          (by simp)
  refine ⟨Fintype.card V', fun v => Pi.single (e v) (1:ℝ), ?_, ?_, ?_⟩
  · intro v w h
    have h' := congrFun h (e v)
    by_contra hvw
    simp [hvw] at h'
  · intro σ _
    have hli : LinearIndependent ℝ
        (fun v : σ => (Pi.single (e v.1) (1:ℝ) : Fin (Fintype.card V') → ℝ)) := by
      rw [linearIndependent_iff']
      intro t g hg i hi
      have h' := congrFun hg (e i.1)
      rw [Finset.sum_apply, Finset.sum_eq_single i] at h'
      · simpa using h'
      · intro j _ hji
        have hne : e i.1 ≠ e j.1 := fun h => hji (Subtype.ext (e.injective h)).symm
        simp [hne]
      · intro hi'
        exact absurd hi hi'
    exact hli.affineIndependent
  · intro σ _ τ _
    apply Set.Subset.antisymm
    · rintro x ⟨h1, h2⟩
      obtain ⟨a0, a1, a2⟩ := hS σ h1
      obtain ⟨b0, b1, b2⟩ := hS τ h2
      apply hK (σ ∩ τ) x a0 _ a2
      intro i hi
      rw [Finset.mem_inter, not_and_or] at hi
      rcases hi with hi | hi
      · exact a1 i hi
      · exact b1 i hi
    · apply Set.subset_inter
      · exact convexHull_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_left))
      · exact convexHull_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_right))
