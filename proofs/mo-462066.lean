import OMAStatements.S_mo_462066

namespace OMA_Helpers

open Complex

theorem transform (a b c d : ℤ) (h : a * d - b * c = -1) (τ : UpperHalfPlane) :
    let D : ℂ := c * star (τ : ℂ) + d
    let w : ℂ := (a * star (τ : ℂ) + b) / D
    D ≠ 0 ∧ 0 < w.im ∧ w.im = (τ : ℂ).im / normSq D ∧
      (fun z : ℂ => D⁻¹ * star z) ''
        (Submodule.span ℤ ({(1 : ℂ), (τ : ℂ)} : Set ℂ) : Set ℂ) =
        (Submodule.span ℤ ({(1 : ℂ), w} : Set ℂ) : Set ℂ) := by
  let N : ℂ := a * star (τ : ℂ) + b
  intro D w
  have hp : 0 < (τ : ℂ).im := τ.im_pos
  have hr : (a : ℝ) * d - (b : ℝ) * c = -1 := by exact_mod_cast h
  have hc : (a : ℂ) * d - (b : ℂ) * c = -1 := by exact_mod_cast h
  have cross : N.im * D.re - N.re * D.im = (τ : ℂ).im := by
    simp [N, D, mul_im, mul_re]
    linear_combination -τ.im * hr
  have hd : D ≠ 0 := by
    intro hz
    rw [hz] at cross
    simp at cross
    exact hp.ne cross
  have hw : w.im = (τ : ℂ).im / normSq D := by
    change (N / D).im = _
    rw [Complex.div_im, ← sub_div, cross]
  refine ⟨hd, hw.symm ▸ div_pos hp (Complex.normSq_pos.mpr hd), hw, ?_⟩
  ext z
  simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_span_pair, zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨_, ⟨m, n, rfl⟩, rfl⟩
    refine ⟨b * n - a * m, c * m - d * n, ?_⟩
    simp only [star_add, star_mul, star_intCast]
    push_cast
    change _ + _ * (N / D) = _
    field_simp
    dsimp [N, D]
    linear_combination -((m : ℂ) + n * (starRingEnd ℂ) (τ : ℂ)) * hc
  · rintro ⟨m, n, rfl⟩
    refine ⟨_, ⟨m * d + n * b, m * c + n * a, rfl⟩, ?_⟩
    simp only [star_add, star_mul, star_intCast]
    push_cast
    change _ = _ + _ * (N / D)
    field_simp
    dsimp [N, D]
    ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_462066.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro τ
    obtain ⟨_, hp, _, he⟩ := OMA_Helpers.transform (-1) 0 0 1 (by decide) τ
    simpa using And.intro hp he
  · intro ε h τ
    rw [Matrix.det_fin_two] at h
    exact OMA_Helpers.transform _ _ _ _ h τ
  · rintro ε rfl
    simp [Matrix.det_fin_two]
