import OMAStatements.S_mo_223780
import Mathlib

namespace OMA.W207

open OMA.S_mo_223780

lemma tag_mul (a b : Fin 3) : tag a * tag b = tag a := by
  fin_cases a <;> fin_cases b <;> decide

lemma num_mod5 (k : ℕ) (a : Fin 3) :
    (numerator k a).map (Int.castRingHom (ZMod 5)) = (tag a).map (Int.castRingHom (ZMod 5)) := by
  ext i j
  have h5 : (5 : ZMod 5) = 0 := by decide
  simp only [numerator, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    map_add, map_mul, eq_intCast, Int.cast_ofNat, h5, zero_mul, zero_add, Int.cast_natCast]

lemma prod_mod5 (k : ℕ) (a : Fin 3) (u : List (Fin 3)) :
    ((a :: u).map (numerator k)).prod.map (Int.castRingHom (ZMod 5))
      = (tag a).map (Int.castRingHom (ZMod 5)) := by
  induction u generalizing a with
  | nil => simpa using num_mod5 k a
  | cons b u ih =>
    have := ih b
    simp only [List.map_cons, List.prod_cons] at this ⊢
    rw [Matrix.map_mul, num_mod5, this, ← Matrix.map_mul, tag_mul]

lemma approx_eq (k : ℕ) (i : Fin 3) :
    approxMat k i = ((500 * (k : ℚ))⁻¹) • (numerator k i).map (Int.castRingHom ℚ) := by
  ext a b
  simp [approxMat, div_eq_inv_mul]

lemma prod_eq (k : ℕ) (u : List (Fin 3)) :
    (u.map (approxMat k)).prod
      = ((500 * (k : ℚ))⁻¹) ^ u.length • (u.map (numerator k)).prod.map (Int.castRingHom ℚ) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [ih, approx_eq, Matrix.map_mul, smul_mul_smul_comm, pow_succ, mul_comm]

lemma det_ne (k : ℕ) (hk : 0 < k) (i : Fin 3) : (approxMat k i).det ≠ 0 := by
  have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
  fin_cases i <;>
  · simp [Matrix.det_fin_two, approxMat, numerator, C, tag]
    field_simp
    nlinarith

lemma t_ne (k : ℕ) (hk : 0 < k) (n : ℕ) : ((500 * (k : ℚ))⁻¹) ^ n ≠ 0 := by
  have : (0 : ℚ) < k := by exact_mod_cast hk
  positivity

lemma entry_mod5 (k : ℕ) (a : Fin 3) (u : List (Fin 3)) (i j : Fin 2) :
    ((((a :: u).map (numerator k)).prod i j : ℤ) : ZMod 5) = ((tag a i j : ℤ) : ZMod 5) := by
  have := congrFun (congrFun (prod_mod5 k a u) i) j
  simpa [Matrix.map_apply] using this

lemma scalar_contra (k : ℕ) (hk : 0 < k) (a : Fin 3) (u : List (Fin 3)) (s : ℚ)
    (h : ((a :: u).map (approxMat k)).prod = s • (1 : Mat ℚ)) : False := by
  have e0 := congrFun (congrFun h 0) 0
  have e1 := congrFun (congrFun h 1) 1
  rw [prod_eq] at e0 e1
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.one_apply_eq,
    eq_intCast] at e0 e1
  have ht := t_ne k hk (a :: u).length
  have hq : ((((a :: u).map (numerator k)).prod 0 0 : ℤ) : ℚ)
      = ((((a :: u).map (numerator k)).prod 1 1 : ℤ) : ℚ) :=
    mul_left_cancel₀ ht (e0.trans e1.symm)
  have hz : (((a :: u).map (numerator k)).prod 0 0 : ℤ)
      = (((a :: u).map (numerator k)).prod 1 1 : ℤ) := by exact_mod_cast hq
  have h5 := congrArg (fun z : ℤ => (z : ZMod 5)) hz
  simp only [entry_mod5] at h5
  revert h5
  fin_cases a <;> decide

lemma head_eq (k : ℕ) (hk : 0 < k) (a b : Fin 3) (u v : List (Fin 3)) (c : ℚ) (hc : c ≠ 0)
    (h : ((a :: u).map (approxMat k)).prod = c • ((b :: v).map (approxMat k)).prod) :
    a = b := by
  have e0 := congrFun (congrFun h 0) 0
  have e1 := congrFun (congrFun h 1) 0
  rw [prod_eq, prod_eq] at e0 e1
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, eq_intCast] at e0 e1
  set X := ((a :: u).map (numerator k)).prod
  set Y := ((b :: v).map (numerator k)).prod
  set tu := ((500 * (k : ℚ))⁻¹) ^ (a :: u).length
  set tv := ((500 * (k : ℚ))⁻¹) ^ (b :: v).length
  have htu : tu ≠ 0 := t_ne k hk _
  have htv : tv ≠ 0 := t_ne k hk _
  have hm : (tu * c * tv) * ((X 0 0 : ℚ) * (Y 1 0 : ℚ)) = (tu * c * tv) * ((X 1 0 : ℚ) * (Y 0 0 : ℚ)) := by
    linear_combination (c * tv * (Y 1 0 : ℚ)) * e0 - (c * tv * (Y 0 0 : ℚ)) * e1
  have hq := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero htu hc) htv) hm
  have hz : X 0 0 * Y 1 0 = X 1 0 * Y 0 0 := by exact_mod_cast hq
  have h5 := congrArg (fun z : ℤ => (z : ZMod 5)) hz
  simp only [Int.cast_mul, X, Y, entry_mod5] at h5
  revert h5
  fin_cases a <;> fin_cases b <;> decide

lemma free (k : ℕ) (hk : 0 < k) : ∀ (u v : List (Fin 3)) (c : ℚ), c ≠ 0 →
      (u.map (approxMat k)).prod = c • (v.map (approxMat k)).prod → u = v := by
  intro u
  induction u with
  | nil =>
    intro v c hc h
    cases v with
    | nil => rfl
    | cons b v =>
      exfalso
      apply scalar_contra k hk b v c⁻¹
      simp only [List.map_nil, List.prod_nil] at h
      rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  | cons a u ih =>
    intro v c hc h
    cases v with
    | nil =>
      exfalso
      apply scalar_contra k hk a u c
      simpa using h
    | cons b v =>
      have hab := head_eq k hk a b u v c hc h
      subst hab
      simp only [List.map_cons, List.prod_cons] at h
      rw [← Matrix.mul_smul] at h
      have hu : IsUnit (approxMat k a).det := isUnit_iff_ne_zero.mpr (det_ne k hk a)
      have h2 := congrArg (fun M => (approxMat k a)⁻¹ * M) h
      simp only [Matrix.nonsing_inv_mul_cancel_left _ _ hu] at h2
      rw [ih v c hc h2]

lemma approx_close (ε : ℚ) (hε : 0 < ε) (k : ℕ) (hk : 1 / ε < k) (i : Fin 3) (a b : Fin 2) :
    |approxMat k i a b - fern i a b| < ε := by
  have hk0 : (0 : ℚ) < k := lt_trans (by positivity) hk
  have key : approxMat k i a b - fern i a b = (tag i a b : ℚ) / (500 * k) := by
    simp only [approxMat, numerator, fern, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  have ht : |(tag i a b : ℚ)| ≤ 2 := by
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [tag]
  rw [key, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 500 * k), div_lt_iff₀ (by positivity)]
  have : 1 < ε * k := by rwa [div_lt_iff₀ hε, mul_comm] at hk
  nlinarith

end OMA.W207

theorem OMA.solution : type_of% @OMA.S_mo_223780.main := by
  intro ε hε
  refine ⟨⌈1 / ε⌉₊ + 1, Nat.succ_pos _, ?_, ?_, ?_⟩
  · intro i a b
    apply OMA.W207.approx_close ε hε
    push_cast
    linarith [Nat.le_ceil (1 / ε)]
  · exact OMA.W207.det_ne _ (Nat.succ_pos _)
  · exact OMA.W207.free _ (Nat.succ_pos _)
