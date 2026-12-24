import OMAStatements.S_mo_290213

open OMA.S_mo_290213
open scoped ContDiff BigOperators

namespace OMA.P_mo_290213

lemma constField {n : ℕ} (c : V n) : IsTorusField (fun _ : V n => c) := by
  exact ⟨contDiff_const, fun _ _ => rfl⟩

lemma nablaConst {n : ℕ} (Y : V n → V n) (c : V n) :
    nabla Y (fun _ => c) = 0 := by
  funext x
  simp [nabla]

lemma bracketConstRight {n : ℕ} (X : V n → V n) (c : V n) :
    VectorField.lieBracket ℝ X (fun _ => c) = fun x => - fderiv ℝ X x c := by
  funext x
  simp [VectorField.lieBracket]

lemma bracketConstLeft {n : ℕ} (X : V n → V n) (c : V n) :
    VectorField.lieBracket ℝ (fun _ => c) X = fun x => fderiv ℝ X x c := by
  funext x
  simp [VectorField.lieBracket]

lemma affineConst {n : ℕ} (X : V n → V n) (hX : IsTorusField X)
    (hA : IsAffine X) : ∃ c, ∀ x, X x = c := by
  have hd : Differentiable ℝ X := hX.1.differentiable (by simp)
  have hdd : Differentiable ℝ (fderiv ℝ X) :=
    (hX.1.fderiv_right (m := 1) (by decide)).differentiable_one
  have hB (b : V n) : ∀ x, fderiv ℝ (VectorField.lieBracket ℝ X (fun _ => b)) x = 0 := by
    intro x
    ext a : 1
    have h := hA (fun _ => a) (fun _ => b) (constField a) (constField b)
    rw [nablaConst, VectorField.lieBracket_zero_right, nablaConst] at h
    have hx := congrFun h x
    simpa [nabla] using hx
  have hD (x : V n) : fderiv ℝ X x = fderiv ℝ X 0 := by
    ext b : 1
    have hdB : Differentiable ℝ (VectorField.lieBracket ℝ X (fun _ => b)) := by
      rw [bracketConstRight]
      exact (hdd.clm_apply (differentiable_const b)).neg
    have h := is_const_of_fderiv_eq_zero hdB (hB b) x 0
    simpa [bracketConstRight] using h
  let D := fderiv ℝ X 0
  have hlin : X = fun x => X 0 + D x := by
    refine eq_of_fderiv_eq hd ((differentiable_const (X 0)).add D.differentiable) ?_ 0 ?_
    · intro x
      change fderiv ℝ X x = fderiv ℝ (fun y => X 0 + D y) x
      rw [fderiv_const_add, D.fderiv, hD]
    · change X 0 = X 0 + D 0
      simp
  have hb (i : Fin n) : D (Pi.basisFun ℝ (Fin n) i) = 0 := by
    let m : Fin n → ℤ := Pi.single i 1
    have hm : (fun j => (m j : ℝ)) = Pi.basisFun ℝ (Fin n) i := by
      rw [Pi.basisFun_apply]
      funext j
      by_cases h : j = i
      · subst j
        simp [m]
      · simp [m, Pi.single_eq_of_ne h]
    have h := hX.2 0 m
    rw [zero_add, hm] at h
    conv at h => lhs; rw [hlin]
    exact add_left_cancel (h.trans (add_zero (X 0)).symm)
  have hzero (x : V n) : D x = 0 := by
    rw [← (Pi.basisFun ℝ (Fin n)).sum_repr x, map_sum]
    simp only [map_smul, hb, smul_zero, Finset.sum_const_zero]
  exact ⟨X 0, fun x => by conv => lhs; rw [hlin]; simp [hzero]⟩

lemma constAffine {n : ℕ} (c : V n) : IsAffine (fun _ => c) := by
  intro Y Z hY hZ
  funext x
  rw [bracketConstLeft, bracketConstLeft, bracketConstLeft]
  have h := VectorField.fderiv_apply_lieBracket
    (V := fun _ : V n => c) (W := Y) (hZ.1.contDiffAt (x := x))
    (by simp only [minSmoothness_of_isRCLikeNormedField]; decide)
    (hY.1.differentiable (by simp) x) (differentiableAt_const c)
  change fderiv ℝ (fun y => fderiv ℝ Z y (Y y)) x c -
    fderiv ℝ (fun y => fderiv ℝ Z y c) x (Y x) -
    fderiv ℝ Z x (fderiv ℝ Y x c) = 0
  have hh : VectorField.lieBracket ℝ (fun _ => c) Y x = fderiv ℝ Y x c := by
    rw [bracketConstLeft]
  rw [hh] at h
  rw [← h, sub_self]

lemma derivLine {n : ℕ} (w : V n) : deriv (fun s : ℝ => s • w) = fun _ => w := by
  funext t
  rw [deriv_smul_const differentiableAt_id]
  simp

end OMA.P_mo_290213

open OMA.P_mo_290213

theorem OMA.solution : type_of% @OMA.S_mo_290213.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    constructor
    · exact affineConst X hX
    · rintro ⟨c, hc⟩
      have he : X = fun _ => c := funext hc
      rw [he]
      exact constAffine c
  · intro X hX hA p v t
    obtain ⟨c, hc⟩ := affineConst X hX hA
    simp [hc]
  · intro p v w hv hw
    refine ⟨?_, ?_, ?_⟩
    · intro t
      have he : (fun s : ℝ => p + t • (v + s • w)) =
          fun s : ℝ => (p + t • v) + t • (s • w) := by
        funext s
        rw [smul_add, add_assoc]
      rw [he, deriv_const_add, deriv_fun_const_smul _ (differentiableAt_id.smul_const w), derivLine]
    · intro t
      rw [derivLine]
      simp
    · rintro ⟨X, hX, hA, he⟩
      obtain ⟨c, hc⟩ := affineConst X hX hA
      have h0 := he 0
      have h1 := he 1
      simp [hc] at h0 h1
      exact hw (h1.symm.trans h0)
