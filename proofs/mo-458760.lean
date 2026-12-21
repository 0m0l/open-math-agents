import OMAStatements.S_mo_458760
import Mathlib.Tactic.Ring

open OMA.S_mo_458760

private lemma reparam_zero {L L' : ℝ} (hL : 0 < L) (hL' : 0 < L')
    {f : Set.Icc (0 : ℝ) L → Set.Icc (0 : ℝ) L'} (hf : Reparam L L' f) :
    (f ⟨0, le_rfl, hL.le⟩ : ℝ) = 0 := by
  obtain ⟨x, hx⟩ := hf.2.2 ⟨0, le_rfl, hL'.le⟩
  have hle : f ⟨0, le_rfl, hL.le⟩ ≤ f x := hf.2.1 x.2.1
  have h1 : (f ⟨0, le_rfl, hL.le⟩ : ℝ) ≤ 0 := by
    have h2 : (f ⟨0, le_rfl, hL.le⟩ : ℝ) ≤ (f x : ℝ) := hle
    simpa [hx] using h2
  exact le_antisymm h1 (f ⟨0, le_rfl, hL.le⟩).2.1

private lemma reparam_top {L L' : ℝ} (hL : 0 < L) (hL' : 0 < L')
    {f : Set.Icc (0 : ℝ) L → Set.Icc (0 : ℝ) L'} (hf : Reparam L L' f) :
    (f ⟨L, hL.le, le_rfl⟩ : ℝ) = L' := by
  obtain ⟨x, hx⟩ := hf.2.2 ⟨L', hL'.le, le_rfl⟩
  have hle : f x ≤ f ⟨L, hL.le, le_rfl⟩ := hf.2.1 x.2.2
  have h1 : L' ≤ (f ⟨L, hL.le, le_rfl⟩ : ℝ) := by
    have h2 : (f x : ℝ) ≤ (f ⟨L, hL.le, le_rfl⟩ : ℝ) := hle
    simpa [hx] using h2
  exact le_antisymm (f ⟨L, hL.le, le_rfl⟩).2.2 h1

theorem OMA.solution : type_of% @OMA.S_mo_458760.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L _
    exact ⟨continuous_id, monotone_id, Function.surjective_id⟩
  · intro L L' L'' _ _ _ f g hf hg
    exact ⟨hg.1.comp hf.1, hg.2.1.comp hf.2.1, hg.2.2.comp hf.2.2⟩
  · intro L L' hL hL'
    refine ⟨fun t => ⟨(L' / L) * t.1, ?_, ?_⟩, ?_, ?_, ?_⟩
    · exact mul_nonneg (div_nonneg hL'.le hL.le) t.2.1
    · calc (L' / L) * t.1 ≤ (L' / L) * L :=
            mul_le_mul_of_nonneg_left t.2.2 (div_nonneg hL'.le hL.le)
        _ = L' := div_mul_cancel₀ L' hL.ne'
    · exact Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
    · intro a b hab
      exact mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.mpr hab) (div_nonneg hL'.le hL.le)
    · intro y
      refine ⟨⟨(L / L') * y.1, mul_nonneg (div_nonneg hL.le hL'.le) y.2.1, ?_⟩, Subtype.ext ?_⟩
      · calc (L / L') * y.1 ≤ (L / L') * L' :=
              mul_le_mul_of_nonneg_left y.2.2 (div_nonneg hL.le hL'.le)
          _ = L := div_mul_cancel₀ L hL'.ne'
      · change (L' / L) * ((L / L') * y.1) = y.1
        rw [← mul_assoc, div_mul_div_comm, mul_comm L' L, div_self (mul_ne_zero hL.ne' hL'.ne'),
          one_mul]
  · intro L L' hL hL' f g hf hg s hs0 hs1
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
    let hval : Set.Icc (0 : ℝ) L → ℝ := fun t => (1 - s) * (f t : ℝ) + s * (g t : ℝ)
    have hmem : ∀ t, hval t ∈ Set.Icc (0 : ℝ) L' := fun t => by
      constructor
      · exact add_nonneg (mul_nonneg h1s (f t).2.1) (mul_nonneg hs0 (g t).2.1)
      · calc (1 - s) * (f t : ℝ) + s * (g t : ℝ)
            ≤ (1 - s) * L' + s * L' :=
              add_le_add (mul_le_mul_of_nonneg_left (f t).2.2 h1s)
                (mul_le_mul_of_nonneg_left (g t).2.2 hs0)
          _ = L' := by ring
    let h : Set.Icc (0 : ℝ) L → Set.Icc (0 : ℝ) L' := fun t => ⟨hval t, hmem t⟩
    refine ⟨h, ⟨?_, ?_, ?_⟩, fun _ => rfl⟩
    · exact Continuous.subtype_mk
        ((continuous_const.mul (continuous_subtype_val.comp hf.1)).add
          (continuous_const.mul (continuous_subtype_val.comp hg.1))) _
    · intro a b hab
      exact add_le_add
        (mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.mpr (hf.2.1 hab)) h1s)
        (mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.mpr (hg.2.1 hab)) hs0)
    · intro y
      let H : ℝ → ℝ := fun x =>
        if hx : x ∈ Set.Icc (0 : ℝ) L then hval ⟨x, hx⟩ else 0
      have hHcont : ContinuousOn H (Set.Icc 0 L) := by
        have hcont : Continuous hval :=
          (continuous_const.mul (continuous_subtype_val.comp hf.1)).add
            (continuous_const.mul (continuous_subtype_val.comp hg.1))
        rw [continuousOn_iff_continuous_domRestrict]
        convert hcont using 1
        funext t
        exact dif_pos t.2
      have hH0 : H 0 = 0 := by
        dsimp only [H]
        rw [dif_pos ⟨le_rfl, hL.le⟩]
        simp only [hval, reparam_zero hL hL' hf, reparam_zero hL hL' hg, mul_zero, add_zero]
      have hHL : H L = L' := by
        dsimp only [H]
        rw [dif_pos ⟨hL.le, le_rfl⟩]
        simp only [hval, reparam_top hL hL' hf, reparam_top hL hL' hg]
        ring
      have hy : y.1 ∈ Set.Icc (H 0) (H L) := by
        rw [hH0, hHL]
        exact y.2
      obtain ⟨x, hx, hHx⟩ := intermediate_value_Icc hL.le hHcont hy
      refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
      simpa only [H, dif_pos hx] using hHx
