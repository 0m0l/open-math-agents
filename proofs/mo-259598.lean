import OMAStatements.S_mo_259598

open OMA.S_mo_259598

theorem OMA.solution : type_of% @OMA.S_mo_259598.main := by
  constructor
  · intro X f₁ f₂ T hm k
    let S : Set ENNReal := {r | ∃ x : X, (0 < f₂ x ∨ 0 < f₁ x) ∧ T x < k ∧ r = f₂ x / f₁ x}
    refine ⟨sSup S, ?_⟩
    intro x hx
    constructor
    · intro hk
      apply sSup_le
      rintro r ⟨y, hy, hyk, rfl⟩
      exact hm y x hy hx (le_trans hyk.le hk)
    · intro hk
      exact le_sSup ⟨x, hx, hk, rfl⟩
  · intro n θ₁ θ₂ h₁ h₁₂
    have h₂ : 0 < θ₂ := lt_trans h₁ h₁₂
    have hp (θ : ℝ) : 0 < ((ENNReal.ofReal θ)⁻¹) ^ (n + 1) :=
      ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top) _
    have hs (θ : ℝ) (x : Fin (n + 1) → ℝ) :
        0 < unifDensity n θ x ↔ ∀ i, 0 < x i ∧ x i < θ := by
      unfold unifDensity
      split_ifs with h
      · exact iff_of_true (hp θ) h
      · simp [h]
    have hs₂ (x : Fin (n + 1) → ℝ)
        (hx : 0 < unifDensity n θ₂ x ∨ 0 < unifDensity n θ₁ x) :
        ∀ i, 0 < x i ∧ x i < θ₂ := by
      rcases hx with hx | hx
      · exact (hs θ₂ x).mp hx
      · intro i
        obtain ⟨ha, hb⟩ := (hs θ₁ x).mp hx i
        exact ⟨ha, lt_trans hb h₁₂⟩
    have hd (θ : ℝ) (x : Fin (n + 1) → ℝ)
        (hx : ∀ i, 0 < x i ∧ x i < θ) :
        unifDensity n θ x = ((ENNReal.ofReal θ)⁻¹) ^ (n + 1) := by
      simp [unifDensity, hx]
    have hmax (x : Fin (n + 1) → ℝ) (θ : ℝ) :
        maxStat n x < θ ↔ ∀ i, x i < θ := by
      simp [maxStat, Finset.sup'_lt_iff]
    constructor
    · intro x y hx hy hxy
      have hx₂ := hs₂ x hx
      have hy₂ := hs₂ y hy
      by_cases hy₁ : ∀ i, 0 < y i ∧ y i < θ₁
      · have hmy : maxStat n y < θ₁ := (hmax y θ₁).mpr (fun i => (hy₁ i).2)
        have hmx := (hmax x θ₁).mp (lt_of_le_of_lt hxy hmy)
        have hx₁ : ∀ i, 0 < x i ∧ x i < θ₁ := fun i => ⟨(hx₂ i).1, hmx i⟩
        rw [hd θ₂ x hx₂, hd θ₁ x hx₁, hd θ₂ y hy₂, hd θ₁ y hy₁]
      · have hz : unifDensity n θ₁ y = 0 := by simp [unifDensity, hy₁]
        rw [hz, ENNReal.div_zero (ne_of_gt ((hs θ₂ y).mpr hy₂))]
        exact le_top
    · intro k hk hk₁
      rintro ⟨c, hc⟩
      let x : Fin (n + 1) → ℝ := fun _ => k
      let y : Fin (n + 1) → ℝ := fun _ => k / 2
      have hx₁ : ∀ i, 0 < x i ∧ x i < θ₁ := fun i => ⟨hk, hk₁⟩
      have hy₁ : ∀ i, 0 < y i ∧ y i < θ₁ := by
        intro i
        change 0 < k / 2 ∧ k / 2 < θ₁
        constructor <;> linarith
      have hx₂ := hs₂ x (Or.inr ((hs θ₁ x).mpr hx₁))
      have hy₂ := hs₂ y (Or.inr ((hs θ₁ y).mpr hy₁))
      have hmx : maxStat n x = k := by simp [maxStat, x, Finset.sup'_const]
      have hmy : maxStat n y = k / 2 := by simp [maxStat, y, Finset.sup'_const]
      have hcx := (hc x (Or.inr ((hs θ₁ x).mpr hx₁))).1 (by rw [hmx])
      have hcy := (hc y (Or.inr ((hs θ₁ y).mpr hy₁))).2 (by rw [hmy]; linarith)
      rw [hd θ₂ x hx₂, hd θ₁ x hx₁] at hcx
      rw [hd θ₂ y hy₂, hd θ₁ y hy₁] at hcy
      exact (not_lt_of_ge hcx) hcy
