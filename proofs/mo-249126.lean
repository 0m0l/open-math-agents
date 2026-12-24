import OMAStatements.S_mo_249126

open OMA.S_mo_249126

namespace OMA.P_mo_249126

theorem square_not_lipschitz :
    ¬ ∃ K, LipschitzOnWith K (fun x : ℝ => x * x) (Set.Ioi 0) := by
  rintro ⟨K, h⟩
  have hK : 0 ≤ (K : ℝ) := K.2
  let x : ℝ := (K : ℝ) + 1
  have hx : x ∈ Set.Ioi (0 : ℝ) := by change 0 < x; dsimp [x]; linarith
  have hy : x + 1 ∈ Set.Ioi (0 : ℝ) := by change 0 < x + 1; dsimp [x]; linarith
  have hb := h.dist_le_mul (x + 1) hy x hx
  simp only [Real.dist_eq] at hb
  have hd : x + 1 - x = 1 := by ring
  rw [hd, abs_one, mul_one] at hb
  have hs := (le_abs_self ((x + 1) * (x + 1) - x * x)).trans hb
  dsimp [x] at hs
  linarith

theorem doubling_bound {K : NNReal} {f : ℝ → ℝ}
    (h : LipschitzWith K (fun y => f (Real.exp y))) {x : ℝ} (hx : 0 < x) :
    |f (x * 2) - f x| ≤ (K : ℝ) * Real.log 2 := by
  have hb := h.dist_le_mul (Real.log x + Real.log 2) (Real.log x)
  simp only [Real.dist_eq, Real.exp_add, Real.exp_log hx,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hb
  have hd : Real.log x + Real.log 2 - Real.log x = Real.log 2 := by ring
  rwa [hd, abs_of_nonneg (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le] at hb

end OMA.P_mo_249126

open OMA.P_mo_249126

theorem OMA.solution : type_of% @OMA.S_mo_249126.main := by
  refine ⟨id, id, LipschitzWith.id, LipschitzWith.id, fun x hx => hx,
    square_not_lipschitz, square_not_lipschitz, ?_, ?_⟩
  · rintro ⟨K, h⟩
    let b := (K : ℝ) * Real.log 2
    have hb : 0 ≤ b := mul_nonneg K.2 (Real.log_pos (by norm_num)).le
    let x := b + 2
    have hx : 0 < x := by dsimp [x]; linarith
    have hxx : 0 ≤ x * (x - 2) := mul_nonneg hx.le (by dsimp [x]; linarith)
    have hd := doubling_bound (f := fun z => z - z ^ 2 / 2) h hx
    have hs : (x - x ^ 2 / 2) - (x * 2 - (x * 2) ^ 2 / 2) ≤ b := by
      have hn := (abs_le.mp hd).1
      dsimp [b]
      linarith only [hn]
    dsimp [x] at hxx hs
    nlinarith
  · rintro ⟨K, h⟩
    let b := (K : ℝ) * Real.log 2
    have hb : 0 ≤ b := mul_nonneg K.2 (Real.log_pos (by norm_num)).le
    let x := b + 2
    have hx : 0 < x := by dsimp [x]; linarith
    have hd := doubling_bound (f := id) h hx
    have hs : x * 2 - x ≤ b := (le_abs_self _).trans hd
    dsimp [x] at hs
    linarith
