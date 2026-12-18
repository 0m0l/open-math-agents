import OMAStatements.S_mo_495534
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open OMA.S_mo_495534
open Real Set
open scoped ContDiff

namespace OMA.P_mo_495534
noncomputable def H (x y t : ℝ) := cos x + sin t * (2 + cos y)

lemma X : dx H = fun x _ _ => -sin x := by
  funext x y t
  simp [dx, H, deriv_add_const, Real.deriv_cos]

lemma Y : dy H = fun _ y t => sin t * (-sin y) := by
  funext x y t
  simp [dy, H, deriv_const_add, deriv_const_mul_field, Real.deriv_cos]

lemma T : dt H = fun _ y t => cos t * (2 + cos y) := by
  funext x y t
  change deriv (fun a => cos x + sin a * (2 + cos y)) t = _
  simp [deriv_const_add, deriv_mul_const_field, Real.deriv_sin]

lemma XX (x y t : ℝ) : dx (dx H) x y t = -cos x := by
  rw [X]
  exact ((Real.hasDerivAt_sin x).neg).deriv

lemma YY (x y t : ℝ) : dy (dy H) x y t = sin t * (-cos y) := by
  rw [Y]
  exact (((Real.hasDerivAt_sin y).neg).const_mul (sin t)).deriv

lemma TT (x y t : ℝ) : dt (dt H) x y t = -sin t * (2 + cos y) := by
  rw [T]
  exact ((Real.hasDerivAt_cos t).mul_const (2 + cos y)).deriv

lemma YT (x y t : ℝ) : dt (dy H) x y t = cos t * (-sin y) := by
  rw [Y]
  exact ((Real.hasDerivAt_sin t).mul_const (-sin y)).deriv

lemma TY (x y t : ℝ) : dy (dt H) x y t = cos t * (-sin y) := by
  rw [T]
  exact (((Real.hasDerivAt_cos y).const_add 2).const_mul (cos t)).deriv

lemma XY (x y t : ℝ) : dy (dx H) x y t = 0 := by rw [X]; simp [dy]
lemma XT (x y t : ℝ) : dt (dx H) x y t = 0 := by rw [X]; simp [dt]
lemma YX (x y t : ℝ) : dx (dy H) x y t = 0 := by rw [Y]; simp [dx]
lemma TX (x y t : ℝ) : dx (dt H) x y t = 0 := by rw [T]; simp [dx]

lemma finite_sin (C : Set ℝ) (hC : C.Finite) :
    {t ∈ Icc (-(π / 2)) (3 * π / 2) | sin t ∈ C}.Finite := by
  let A := {t ∈ Icc (-(π / 2)) (π / 2) | sin t ∈ C}
  let B := {t ∈ Icc (π / 2) (3 * π / 2) | sin t ∈ C}
  have hA : A.Finite := by
    apply Set.Finite.of_finite_image (f := sin)
    · apply hC.subset
      rintro _ ⟨t, ht, rfl⟩
      exact ht.2
    · intro a ha b hb hab
      exact strictMonoOn_sin.injOn ha.1 hb.1 hab
  have hB : B.Finite := by
    apply Set.Finite.of_finite_image (f := sin)
    · apply hC.subset
      rintro _ ⟨t, ht, rfl⟩
      exact ht.2
    · intro a ha b hb hab
      have ha' : π - a ∈ Icc (-(π / 2)) (π / 2) :=
        ⟨by linarith [ha.1.2], by linarith [ha.1.1]⟩
      have hb' : π - b ∈ Icc (-(π / 2)) (π / 2) :=
        ⟨by linarith [hb.1.2], by linarith [hb.1.1]⟩
      have he := strictMonoOn_sin.injOn ha' hb' (by simpa only [sin_pi_sub] using hab)
      linarith
  apply (hA.union hB).subset
  intro t ht
  rcases le_or_gt t (π / 2) with h | h
  · exact Or.inl ⟨⟨ht.1.1, h⟩, ht.2⟩
  · exact Or.inr ⟨⟨h.le, ht.1.2⟩, ht.2⟩

end OMA.P_mo_495534

open OMA.P_mo_495534

theorem OMA.solution : type_of% @OMA.S_mo_495534.main := by
  refine ⟨H, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Real.contDiff_cos.comp contDiff_fst).add
      ((Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd)).mul
        (contDiff_const.add (Real.contDiff_cos.comp (contDiff_fst.comp contDiff_snd))))
  · intro y t x
    simp [H, cos_add_two_pi]
  · intro x t y
    simp [H, cos_add_two_pi]
  · intro x y t
    simp [H, sin_add_two_pi]
  · intro x y t hc
    rcases hc with ⟨hx, hy, ht⟩
    rw [X] at hx
    rw [Y] at hy
    rw [T] at ht
    have hpos : 0 < 2 + cos y := by linarith [neg_one_le_cos y]
    have ht' : cos t = 0 := (mul_eq_zero.mp ht).resolve_right (ne_of_gt hpos)
    have hs : sin t ≠ 0 := by
      rcases cos_eq_zero_iff_sin_eq.mp ht' with h | h <;> simp [h]
    have hy' : sin y = 0 := by
      simpa using (mul_eq_zero.mp hy).resolve_left hs
    have hx' : sin x = 0 := by simpa using hx
    have hcx : cos x ≠ 0 := by
      rcases sin_eq_zero_iff_cos_eq.mp hx' with h | h <;> simp [h]
    have hcy : cos y ≠ 0 := by
      rcases sin_eq_zero_iff_cos_eq.mp hy' with h | h <;> simp [h]
    simp [Hessian, Matrix.det_fin_three, XX, YY, TT, XY, XT, YX, TX, YT, TY,
      ht', hy', hcx, hcy, hs, ne_of_gt hpos]
  · intro s
    let C : Set ℝ := {0, (s-1)/3, s-1, (s+1)/3, s+1}
    have hC : C.Finite := by
      dsimp [C]
      exact ((((finite_singleton (s+1)).insert ((s+1)/3)).insert (s-1)).insert ((s-1)/3)).insert 0
    apply (finite_sin C hC).subset
    intro t ht
    refine ⟨ht.1, ?_⟩
    have hn := ht.2
    unfold IsRegularSlice at hn
    push_neg at hn
    obtain ⟨x, y, he, hx, hy⟩ := hn
    rw [X] at hx
    rw [Y] at hy
    have hx' : sin x = 0 := by simpa using hx
    unfold H at he
    rcases mul_eq_zero.mp hy with h | h
    · simp [C, h]
    · have hy' : sin y = 0 := by simpa using h
      rcases sin_eq_zero_iff_cos_eq.mp hx' with hx1 | hx1 <;>
        rcases sin_eq_zero_iff_cos_eq.mp hy' with hy1 | hy1 <;>
        rw [hx1, hy1] at he <;>
        simp only [C, mem_insert_iff, mem_singleton_iff] <;>
        first
        | exact Or.inr (Or.inl (by linarith))
        | exact Or.inr (Or.inr (Or.inl (by linarith)))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))
  · intro y
    rw [YY, YX, X, Y]
    simp
