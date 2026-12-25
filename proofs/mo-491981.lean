import OMAStatements.S_mo_491981

open OMA.S_mo_491981 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_491981.main := by
  have hx (p : Polynomial ℤ) : derivative (X * p) - X * derivative p = p := by
    rw [derivative_mul, derivative_X, one_mul, add_sub_cancel_right]
  have hr (p : Polynomial ℤ) : reflPoly (reflPoly p) = p := by
    simp [reflPoly, comp_assoc]
  have hsub (p q : Polynomial ℤ) :
      reflPoly (p - q) = reflPoly p - reflPoly q := by
    simp [reflPoly, sub_comp]
  have hmul (p q : Polynomial ℤ) :
      reflPoly (p * q) = reflPoly p * reflPoly q := by
    simp [reflPoly, mul_comp]
  have hrx (p : Polynomial ℤ) : reflPoly (X * p) = -(X * reflPoly p) := by
    rw [hmul]
    simp [reflPoly]
  have hsmul (c : ℤ) (p : Polynomial ℤ) :
      reflPoly (c • p) = c • reflPoly p := by
    rw [zsmul_eq_mul, zsmul_eq_mul, hmul]
    simp [reflPoly]
  have hq (p : Polynomial ℤ) : X * diffQuot p = p - reflPoly p := by
    have h := X_mul_divX_add (p - reflPoly p)
    have hc : (p - reflPoly p).coeff 0 = 0 := by
      simp [reflPoly, coeff_zero_eq_eval_zero, eval_comp]
    simpa [hc, diffQuot] using h
  have cancelX {p q : Polynomial ℤ} (h : X * p = X * q) : p = q :=
    mul_left_cancel₀ X_ne_zero h
  have hqx (p : Polynomial ℤ) : diffQuot (X * p) = p + reflPoly p := by
    apply cancelX
    rw [hq, hrx, mul_add]
    ring
  have hqr (p : Polynomial ℤ) : reflPoly (diffQuot p) = -diffQuot (reflPoly p) := by
    apply cancelX
    have h := congrArg reflPoly (hq p)
    rw [hrx, hsub, hr] at h
    rw [mul_neg, hq, hr]
    linear_combination -h
  have hdr (p : Polynomial ℤ) : reflPoly (derivative p) = -derivative (reflPoly p) := by
    simp [reflPoly, derivative_comp]
  refine ⟨?_, ?_, ?_⟩
  · intro p q k
    refine ⟨hx p, derivative_mul, ?_⟩
    rw [derivative_mul, derivative_X_pow, add_sub_cancel_right, zsmul_eq_mul]
    rw [C_eq_natCast, Int.cast_natCast]
    ring
  · intro u v
    rcases u with ⟨a, b⟩
    rcases v with ⟨d, e⟩
    refine ⟨?_, ?_, neg_neg _, ?_⟩
    · dsimp [stdSymp]
      ring
    · dsimp [stdSymp]
      ring
    · intro h
      have ha := congrArg Prod.fst h
      have hb := congrArg Prod.snd h
      change -a - a = 0 at ha
      change -b - b = 0 at hb
      exact Prod.ext (show a = 0 by linarith) (show b = 0 by linarith)
  · intro c p
    refine ⟨hr p, hq p, hqx p, ?_, hrx p, ?_⟩
    · have h := hx p
      rw [dunkl, dunkl, hqx, mul_sub, mul_smul_comm, hq]
      simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat] at *
      linear_combination h
    · rw [dunkl, hsub, hsmul, hdr, hqr, dunkl, smul_neg]
      ring
