import OMAStatements.S_arxiv_2007_00606
import Mathlib

open OMA.S_arxiv_2007_00606

private lemma hs (L u : ℝ) (s : ℝ) : HasDerivAt (fun s => (s - u) / L) (1 / L) s := by
  simpa using ((hasDerivAt_id s).sub_const u).div_const L

private lemma ht (L s a : ℝ) (τ : ℝ) : HasDerivAt (fun τ => (s - a * τ) / L) (-a / L) τ := by
  have := (((hasDerivAt_id τ).const_mul a).const_sub s).div_const L
  simpa [neg_div] using this

private lemma dsx (R h c : ℝ) :
    ds (gx R h c) = fun s τ => -(R / LL R h) * Real.sin ((s - a1 R h c * τ) / LL R h) := by
  funext s τ
  have := ((hs (LL R h) (a1 R h c * τ) s).cos).const_mul R
  exact this.deriv.trans (by ring)

private lemma dsy (R h c : ℝ) :
    ds (gy R h c) = fun s τ => (R / LL R h) * Real.cos ((s - a1 R h c * τ) / LL R h) := by
  funext s τ
  have := ((hs (LL R h) (a1 R h c * τ) s).sin).const_mul R
  exact this.deriv.trans (by ring)

private lemma dsz (R h c : ℝ) : ds (gz R h c) = fun _ _ => h / LL R h := by
  funext s τ
  have := (((hasDerivAt_id s).const_mul h).add_const (b1 R h c * τ)).div_const (LL R h)
  exact this.deriv.trans (by simp)

private lemma dsdsx (R h c : ℝ) : ds (ds (gx R h c)) =
    fun s τ => -(R / LL R h ^ 2) * Real.cos ((s - a1 R h c * τ) / LL R h) := by
  rw [dsx]
  funext s τ
  have := ((hs (LL R h) (a1 R h c * τ) s).sin).const_mul (-(R / LL R h))
  exact this.deriv.trans (by ring)

private lemma dsdsy (R h c : ℝ) : ds (ds (gy R h c)) =
    fun s τ => -(R / LL R h ^ 2) * Real.sin ((s - a1 R h c * τ) / LL R h) := by
  rw [dsy]
  funext s τ
  have := ((hs (LL R h) (a1 R h c * τ) s).cos).const_mul (R / LL R h)
  exact this.deriv.trans (by ring)

private lemma dsdsz (R h c : ℝ) : ds (ds (gz R h c)) = fun _ _ => 0 := by
  rw [dsz]
  funext s τ
  simp [ds]

private lemma dtx (R h c s τ : ℝ) : dt (gx R h c) s τ =
    R * a1 R h c / LL R h * Real.sin ((s - a1 R h c * τ) / LL R h) := by
  have := ((ht (LL R h) s (a1 R h c) τ).cos).const_mul R
  exact this.deriv.trans (by ring)

private lemma dty (R h c s τ : ℝ) : dt (gy R h c) s τ =
    -(R * a1 R h c / LL R h) * Real.cos ((s - a1 R h c * τ) / LL R h) := by
  have := ((ht (LL R h) s (a1 R h c) τ).sin).const_mul R
  exact this.deriv.trans (by ring)

private lemma dtz (R h c s τ : ℝ) : dt (gz R h c) s τ = b1 R h c / LL R h := by
  have := (((hasDerivAt_id τ).const_mul (b1 R h c)).const_add (h * s)).div_const (LL R h)
  exact this.deriv.trans (by simp)

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_00606.main := by
  intro R h c hR hh s τ
  have hL2 : LL R h ^ 2 = h ^ 2 + R ^ 2 := by
    rw [LL, Real.sq_sqrt (by positivity)]
  have hL : 0 < LL R h := Real.sqrt_pos.mpr (by positivity)
  have hL0 : LL R h ≠ 0 := hL.ne'
  rw [dsdsx, dsdsy, dsdsz, dtx, dty, dtz, dsx, dsy, dsz]
  simp only [a1, b1]
  set θ := (s - 2 * c * h / LL R h ^ 2 * τ) / LL R h
  have hsc := Real.sin_sq_add_cos_sq θ
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
    linear_combination (R ^ 2) * hsc - hL2
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    linear_combination (-c) * hsc
