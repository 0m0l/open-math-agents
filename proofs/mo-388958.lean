import OMAStatements.S_mo_388958

open OMA.S_mo_388958

namespace OMA.P_mo_388958

abbrev M := Matrix (Fin 3) (Fin 3) ℂ
def D : M := Matrix.diagonal ![(1 : ℂ), 1, 0]

def conj (P Q x : M) : M := P * x * Q

lemma conj_mul (P Q : M) (hq : Q * P = 1) (x y : M) :
    conj P Q (x * y) = conj P Q x * conj P Q y := by
  unfold conj
  calc
    _ = P * x * (Q * P) * y * Q := by rw [hq, mul_one]; noncomm_ring
    _ = _ := by noncomm_ring

lemma conj_sub (P Q x y : M) : conj P Q (x - y) = conj P Q x - conj P Q y := by
  simp [conj, mul_sub, sub_mul]

lemma conj_smul (P Q x : M) (c : ℂ) : conj P Q (c • x) = c • conj P Q x := by
  simp [conj, Matrix.mul_smul, Matrix.smul_mul]

lemma conj_inv (P Q : M) (hq : Q * P = 1) (x : M) :
    conj Q P (conj P Q x) = x := by
  unfold conj
  calc
    _ = (Q * P) * x * (Q * P) := by noncomm_ring
    _ = _ := by rw [hq, one_mul, mul_one]

lemma entry (h : M) (i j : Fin 3) (hc : Matrix.single i j 1 * h = h * Matrix.single i j 1) :
    h j j = h i i := by
  have H := congrArg (fun m : M => m i j) hc
  simpa [Matrix.single_mul_apply_same, Matrix.mul_single_apply_same] using H

lemma block (e f h : M)
    (hh : h = e * f - f * e)
    (he : h * e - e * h = (2 : ℂ) • e)
    (hf : h * f - f * h = (-2 : ℂ) • f)
    (hc : ∀ x : M, x * h = h * x ↔ x * D = D * x) : False := by
  have s00 : Matrix.single 0 0 1 * h = h * Matrix.single 0 0 1 := by
    apply (hc _).mpr
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [D, Matrix.single_apply]
  have s11 : Matrix.single 1 1 1 * h = h * Matrix.single 1 1 1 := by
    apply (hc _).mpr
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [D, Matrix.single_apply]
  have s01 : Matrix.single 0 1 1 * h = h * Matrix.single 0 1 1 := by
    apply (hc _).mpr
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [D, Matrix.single_apply]
  have eq := entry h 0 1 s01
  have h01 : h 0 1 = 0 := by
    have H := congrArg (fun m : M => m 0 1) s00
    change ((Matrix.single 0 0 1 : M) * h) 0 1 = (h * (Matrix.single 0 0 1 : M)) 0 1 at H
    rw [Matrix.single_mul_apply_same, Matrix.mul_single_apply_of_ne _ _ _ _ _ (by decide), one_mul] at H
    exact H
  have h02 : h 0 2 = 0 := by
    have H := congrArg (fun m : M => m 0 2) s00
    change ((Matrix.single 0 0 1 : M) * h) 0 2 = (h * (Matrix.single 0 0 1 : M)) 0 2 at H
    rw [Matrix.single_mul_apply_same, Matrix.mul_single_apply_of_ne _ _ _ _ _ (by decide), one_mul] at H
    exact H
  have h10 : h 1 0 = 0 := by
    have H := congrArg (fun m : M => m 1 0) s00
    change ((Matrix.single 0 0 1 : M) * h) 1 0 = (h * (Matrix.single 0 0 1 : M)) 1 0 at H
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ (by decide), Matrix.mul_single_apply_same, mul_one] at H
    exact H.symm
  have h20 : h 2 0 = 0 := by
    have H := congrArg (fun m : M => m 2 0) s00
    change ((Matrix.single 0 0 1 : M) * h) 2 0 = (h * (Matrix.single 0 0 1 : M)) 2 0 at H
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ (by decide), Matrix.mul_single_apply_same, mul_one] at H
    exact H.symm
  have h12 : h 1 2 = 0 := by
    have H := congrArg (fun m : M => m 1 2) s11
    change ((Matrix.single 1 1 1 : M) * h) 1 2 = (h * (Matrix.single 1 1 1 : M)) 1 2 at H
    rw [Matrix.single_mul_apply_same, Matrix.mul_single_apply_of_ne _ _ _ _ _ (by decide), one_mul] at H
    exact H
  have h21 : h 2 1 = 0 := by
    have H := congrArg (fun m : M => m 2 1) s11
    change ((Matrix.single 1 1 1 : M) * h) 2 1 = (h * (Matrix.single 1 1 1 : M)) 2 1 at H
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ (by decide), Matrix.mul_single_apply_same, mul_one] at H
    exact H.symm
  let a := h 0 0
  let b := h 2 2
  have hd : h = Matrix.diagonal ![a, a, b] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.diagonal_apply, a, b, h01, h02, h10, h20, h12, h21, eq] <;>
      first | exact h01 | exact h02 | exact h10 | exact h20 | exact h12 | exact h21 | rfl
  have E (i j : Fin 3) : (![a,a,b] : Fin 3 → ℂ) i * e i j - e i j * (![a,a,b] : Fin 3 → ℂ) j = 2 * e i j := by
    simpa [hd, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using congrArg (fun m : M => m i j) he
  have F (i j : Fin 3) : (![a,a,b] : Fin 3 → ℂ) i * f i j - f i j * (![a,a,b] : Fin 3 → ℂ) j = -2 * f i j := by
    simpa [hd, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using congrArg (fun m : M => m i j) hf
  have e00 : e 0 0 = 0 := by
    have H := E 0 0
    simp at H
    linear_combination (-(1/2) : ℂ) * H
  have e01 : e 0 1 = 0 := by
    have H := E 0 1
    simp at H
    linear_combination (-(1/2) : ℂ) * H
  have e10 : e 1 0 = 0 := by
    have H := E 1 0
    simp at H
    linear_combination (-(1/2) : ℂ) * H
  have e11 : e 1 1 = 0 := by
    have H := E 1 1
    simp at H
    linear_combination (-(1/2) : ℂ) * H
  have e22 : e 2 2 = 0 := by
    have H := E 2 2
    simp at H
    linear_combination (-(1/2) : ℂ) * H
  have f00 : f 0 0 = 0 := by
    have H := F 0 0
    simp at H
    linear_combination ((1/2) : ℂ) * H
  have f01 : f 0 1 = 0 := by
    have H := F 0 1
    simp at H
    linear_combination ((1/2) : ℂ) * H
  have f10 : f 1 0 = 0 := by
    have H := F 1 0
    simp at H
    linear_combination ((1/2) : ℂ) * H
  have f11 : f 1 1 = 0 := by
    have H := F 1 1
    simp at H
    linear_combination ((1/2) : ℂ) * H
  have f22 : f 2 2 = 0 := by
    have H := F 2 2
    simp at H
    linear_combination ((1/2) : ℂ) * H
  have c (i j : Fin 3) : h i j = (e  i 0 * f 0 j + e i 1 * f 1 j + e i 2 * f 2 j) -
      (f i 0 * e 0 j + f i 1 * e 1 j + f i 2 * e 2 j) := by
    simpa [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three] using congrArg (fun m : M => m i j) hh
  have az : a = 0 := by
    by_cases diff : a - b = 2
    · have e20 : e 2 0 = 0 := by
        have H := E 2 0
        simp at H
        linear_combination (-1/4 : ℂ) * (H + (e 2 0) * diff)
      have e21 : e 2 1 = 0 := by
        have H := E 2 1
        simp at H
        linear_combination (-1/4 : ℂ) * (H + (e 2 1) * diff)
      have f02 : f 0 2 = 0 := by
        have H := F 0 2
        simp at H
        linear_combination (1/4 : ℂ) * (H - (f 0 2) * diff)
      have f12 : f 1 2 = 0 := by
        have H := F 1 2
        simp at H
        linear_combination (1/4 : ℂ) * (H - (f 1 2) * diff)
      have C00 := c 0 0
      have C01 := c 0 1
      have C10 := c 1 0
      have C11 := c 1 1
      rw [eq] at C11
      change a = _ at C00 C11
      rw [h01] at C01
      rw [h10] at C10
      simp [e00, e01, e10, e11, f00, f01, f10, f11, e20, e21, f02, f12] at C00 C01 C10 C11
      rcases C01 with z | z
      · simpa [z] using C00
      · simpa [z] using C11
    · have e02 : e 0 2 = 0 := by
        have H := E 0 2
        simp at H
        have H' : (a - b - 2) * e 0 2 = 0 := by
          linear_combination H
        exact (mul_eq_zero.mp H').resolve_left (sub_ne_zero.mpr diff)
      have e12 : e 1 2 = 0 := by
        have H := E 1 2
        simp at H
        have H' : (a - b - 2) * e 1 2 = 0 := by
          linear_combination H
        exact (mul_eq_zero.mp H').resolve_left (sub_ne_zero.mpr diff)
      have f20 : f 2 0 = 0 := by
        have H := F 2 0
        simp at H
        have H' : (a - b - 2) * f 2 0 = 0 := by
          linear_combination -H
        exact (mul_eq_zero.mp H').resolve_left (sub_ne_zero.mpr diff)
      have f21 : f 2 1 = 0 := by
        have H := F 2 1
        simp at H
        have H' : (a - b - 2) * f 2 1 = 0 := by
          linear_combination -H
        exact (mul_eq_zero.mp H').resolve_left (sub_ne_zero.mpr diff)
      have C00 := c 0 0
      have C01 := c 0 1
      have C10 := c 1 0
      have C11 := c 1 1
      rw [eq] at C11
      change a = _ at C00 C11
      rw [h01] at C01
      rw [h10] at C10
      simp [e00, e01, e10, e11, f00, f01, f10, f11, e02, e12, f20, f21] at C00 C01 C10 C11
      rcases C01 with z | z
      · simpa [z] using C00
      · simpa [z] using C11
  have bt : b = 0 := by
    have T := congrArg Matrix.trace hh
    rw [Matrix.trace_sub, Matrix.trace_mul_comm e f, sub_self] at T
    simpa [hd, az, Matrix.trace, Fin.sum_univ_three] using T
  have hz : h = 0 := by
    rw [hd, az, bt]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply]
  have H := (hc (Matrix.single 0 2 1)).mp (by simp [hz])
  have H' := congrArg (fun m : M => m 0 2) H
  norm_num [D, Matrix.single_apply] at H'
  change (0 : ℂ) = 1 at H'
  norm_num at H'

end OMA.P_mo_388958

open OMA.P_mo_388958

theorem OMA.solution : type_of% @OMA.S_mo_388958.main := by
  intro e f h P Q hh he hf hp hq hc
  have HH := congrArg (conj Q P) hh
  have HE := congrArg (conj Q P) he
  have HF := congrArg (conj Q P) hf
  simp only [conj_sub, conj_mul Q P hp, conj_smul] at HH HE HF
  apply block (conj Q P e) (conj Q P f) (conj Q P h) HH HE HF
  intro x
  have H := hc (conj P Q x)
  have Hh := conj_inv Q P hp h
  change conj P Q x * h = h * conj P Q x ↔ conj P Q x * conj P Q D = conj P Q D * conj P Q x at H
  rw [← Hh, ← conj_mul P Q hq, ← conj_mul P Q hq, ← conj_mul P Q hq, ← conj_mul P Q hq] at H
  constructor
  · intro hx
    have H' := congrArg (conj Q P) (H.mp (congrArg (conj P Q) hx))
    simpa only [conj_inv P Q hq] using H'
  · intro hx
    have H' := congrArg (conj Q P) (H.mpr (congrArg (conj P Q) hx))
    simpa only [conj_inv P Q hq] using H'
