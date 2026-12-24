import OMAStatements.S_mo_229110
import Mathlib

open OMA.S_mo_229110

noncomputable def OMA.mo229110_coords : (C3 × ℝ) ≃ₗ[ℝ] R7 where
  toFun := coords
  invFun r := (![⟨r 0, r 1⟩, ⟨r 2, r 3⟩, ⟨r 4, r 5⟩], r 6)
  map_add' x y := by funext i; fin_cases i <;> simp [coords]
  map_smul' c x := by funext i; fin_cases i <;> simp [coords]
  left_inv x := Prod.ext (funext fun i => by fin_cases i <;> simp [coords]) (by simp [coords])
  right_inv r := by funext i; fin_cases i <;> simp [coords]

noncomputable def OMA.mo229110_D (a b : ℂ) (hab : a * b = 1) : C3 ≃ₗ[ℝ] C3 where
  toFun x := ![a * x 0, x 1, x 2]
  invFun x := ![b * x 0, x 1, x 2]
  map_add' x y := by funext i; fin_cases i <;> simp [mul_add]
  map_smul' c x := by funext i; fin_cases i <;> simp [Complex.real_smul]; ring
  left_inv x := by
    funext i; fin_cases i <;> simp
    rw [← mul_assoc, mul_comm b a, hab, one_mul]
  right_inv x := by
    funext i; fin_cases i <;> simp
    rw [← mul_assoc, hab, one_mul]

theorem OMA.mo229110_positive (a b c : C3) (s t u : ℝ) :
    positive (coords (a, s)) (coords (b, t)) (coords (c, u)) =
      kahler a b * u + kahler b c * s + kahler c a * t + (volume a b c).re := by
  simp [positive, wedge3, coords, kahler, volume, Matrix.det_fin_three, Fin.sum_univ_three]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_229110.main := by
  intro M V _ _ g ω Ω h phase hph p
  obtain ⟨e, hg, hω, hΩ⟩ := h p
  have hpc : phase * (starRingEnd ℂ) phase = 1 := by
    rw [Complex.mul_conj, hph]; simp
  let D := OMA.mo229110_D phase ((starRingEnd ℂ) phase) hpc
  have hDapp : ∀ x : C3, D x = ![phase * x 0, x 1, x 2] := fun x => rfl
  have hmet : ∀ x y : C3, metric (D x) (D y) = metric x y := by
    intro x y
    have key0 : phase * x 0 * (starRingEnd ℂ) (phase * y 0) = x 0 * (starRingEnd ℂ) (y 0) := by
      rw [map_mul]; linear_combination (x 0 * (starRingEnd ℂ) (y 0)) * hpc
    simp only [hDapp, metric, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [key0]
  have hpc' : (starRingEnd ℂ) phase * phase = 1 := by rw [mul_comm]; exact hpc
  have hkah : ∀ x y : C3, kahler (D x) (D y) = kahler x y := by
    intro x y
    have key0 : (starRingEnd ℂ) (phase * x 0) * (phase * y 0) = (starRingEnd ℂ) (x 0) * y 0 := by
      rw [map_mul]; linear_combination ((starRingEnd ℂ) (x 0) * y 0) * hpc'
    simp only [hDapp, kahler, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [key0]
  have hvol : ∀ x y z : C3, volume (D x) (D y) (D z) = phase * volume x y z := by
    intro x y z
    simp only [hDapp, volume, Matrix.det_fin_three]
    simp
    ring
  let e' := e.trans D
  refine ⟨⟨e', fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩, ?_⟩
  · rw [hg]; exact (hmet _ _).symm
  · rw [hω]; exact (hkah _ _).symm
  · rw [hΩ]; exact (hvol _ _ _).symm
  · refine ⟨(e'.prodCongr (LinearEquiv.refl ℝ ℝ)).trans OMA.mo229110_coords, fun u v w => ?_⟩
    change _ = positive (coords (e' u.1, u.2)) (coords (e' v.1, v.2)) (coords (e' w.1, w.2))
    rw [OMA.mo229110_positive]
    simp only [e', LinearEquiv.trans_apply, hkah, hvol, ← hω, ← hΩ]
