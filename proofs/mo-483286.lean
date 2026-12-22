import OMAStatements.S_mo_483286

open OMA.S_mo_483286
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_483286.main := by
  intro n hn h H
  let A : Matrix (Fin n) (Fin n) ℝ := h (Units.mk0 Complex.I Complex.I_ne_zero)
  let B : Matrix (Fin n) (Fin n) ℝ := ((h (Units.mk0 Complex.I Complex.I_ne_zero))⁻¹ : GL (Fin n) ℝ)
  change IsCartanInvolution n (fun X => A * X * B) at H
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  have hij : i ≠ j := by
    intro e
    have he := congrArg Fin.val e
    simp [i, j] at he
  have hik : i ≠ k := by
    intro e
    have he := congrArg Fin.val e
    simp [i, k] at he
  have hjk : j ≠ k := by
    intro e
    have he := congrArg Fin.val e
    simp [j, k] at he
  obtain ⟨c, d, hcd, hz⟩ : ∃ c d : ℝ, (c ≠ 0 ∨ d ≠ 0) ∧
      c * A j i + d * A k i = 0 := by
    by_cases e : A j i = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [e]⟩
    · exact ⟨-A k i, A j i, Or.inr e, by ring⟩
  let X := single i j c + single i k d
  have ht : trace X = 0 := by simp [X, hij, hik]
  have hX : X ≠ 0 := by
    intro e
    have hc := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) e
    have hd := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i k) e
    simp [X, single_apply, hjk, hjk.symm] at hc hd
    rcases hcd with hc' | hd'
    · exact hc' hc
    · exact hd' hd
  have hzero : X * A * X = 0 := by
    dsimp [X]
    simp only [add_mul, mul_add, single_mul_mul_single]
    ext a b
    by_cases ea : i = a
    · by_cases eb : j = b
      · have ec : k ≠ b := by
          intro e
          exact hjk (eb.trans e.symm)
        simp [single_apply, ea, eb, ec, ← add_mul, hz]
        exact Or.inl (by simpa only [ea, eb] using hz)
      · by_cases ec : k = b
        · simp [single_apply, ea, eb, ec, ← add_mul, hz]
          exact Or.inl (by simpa only [ea, ec] using hz)
        · simp [single_apply, ea, eb, ec]
    · simp [single_apply, ea]
  have hp := H.2.2.2.2.2 X ht hX
  rw [← mul_assoc X (A * X) B, ← mul_assoc X A X,
    hzero, zero_mul, trace_zero] at hp
  simp at hp
