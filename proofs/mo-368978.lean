import OMAStatements.S_mo_368978
import Mathlib

open OMA.S_mo_368978

def W28c_matProd (R S : Type) [CommRing R] [CommRing S] :
    Matrix (Fin 2) (Fin 2) (R × S) ≃+*
      Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) S where
  toFun M := (M.map Prod.fst, M.map Prod.snd)
  invFun P i j := (P.1 i j, P.2 i j)
  left_inv M := by ext i j <;> rfl
  right_inv P := by ext i j <;> rfl
  map_mul' M N := by
    ext i j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  map_add' M N := by
    ext i j <;> rfl

lemma W28c_P1 : ∀ {m n : ℕ}, Nat.Coprime m n →
      Nonempty (Matrix.GeneralLinearGroup (Fin 2) (ZMod (m * n)) ≃*
        Matrix.GeneralLinearGroup (Fin 2) (ZMod m) ×
          Matrix.GeneralLinearGroup (Fin 2) (ZMod n)) := by
  intro m n hmn
  let e1 : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hmn
  let e2 : Matrix (Fin 2) (Fin 2) (ZMod (m * n)) ≃+*
      Matrix (Fin 2) (Fin 2) (ZMod m × ZMod n) := e1.mapMatrix
  let e3 : Matrix (Fin 2) (Fin 2) (ZMod (m * n)) ≃+*
      Matrix (Fin 2) (Fin 2) (ZMod m) × Matrix (Fin 2) (Fin 2) (ZMod n) :=
    e2.trans (W28c_matProd (ZMod m) (ZMod n))
  exact ⟨(Units.mapEquiv e3.toMulEquiv).trans MulEquiv.prodUnits⟩

lemma W28c_P2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
      Fintype.card (Matrix.GeneralLinearGroup (Fin 2) F) =
        Fintype.card F * (Fintype.card F - 1) ^ 2 * (Fintype.card F + 1) := by
  rw [← Nat.card_eq_fintype_card, Matrix.card_GL_field 2, Fin.prod_univ_two]
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card F = k + 1 := ⟨Fintype.card F - 1, by omega⟩
  rw [hk]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  have e1 : (k + 1) ^ 2 - 1 = k * (k + 2) := Nat.sub_eq_of_eq_add (by ring)
  have e2 : (k + 1) ^ 2 - (k + 1) = (k + 1) * k := Nat.sub_eq_of_eq_add (by ring)
  rw [e1, e2, Nat.add_sub_cancel]
  ring

lemma W28c_P3b {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
        Fintype.card (Fˣ ⊕ (F × Fˣ)) = Fintype.card F ^ 2 - 1 := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_units]
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card F = k + 1 := ⟨Fintype.card F - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel]
  have e1 : (k + 1) ^ 2 - 1 = k * (k + 2) := Nat.sub_eq_of_eq_add (by ring)
  rw [e1]
  ring

lemma W28c_P4card {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (Unit ⊕ Fˣ ⊕ Bool) = Fintype.card F + 2 := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_units, Fintype.card_unit, Fintype.card_bool]
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  omega

lemma W28c_P5 :
    ((∀ q : ℕ, 2 ≤ q →
        (q - 1) + (q - 1) + (q - 1) * (q - 2) / 2 + q * (q - 1) / 2 = q ^ 2 - 1 ∧
        (q - 1) * 1 ^ 2 + (q - 1) * q ^ 2 +
          ((q - 1) * (q - 2) / 2) * (q + 1) ^ 2 +
          (q * (q - 1) / 2) * (q - 1) ^ 2 = q * (q - 1) ^ 2 * (q + 1)) ∧
      (∀ q : ℕ, 3 ≤ q → q % 2 = 1 →
        2 + 2 + (q - 3) / 2 + (q - 1) / 2 = q + 2 ∧
        2 * 1 ^ 2 + 2 * q ^ 2 + ((q - 3) / 2) * (q + 1) ^ 2 + ((q - 1) / 2) * (q - 1) ^ 2 =
          q * (q - 1) * (q + 1))) := by
  constructor
  · intro q hq
    obtain ⟨k, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
    have a1 : k + 2 - 1 = k + 1 := by omega
    have a2 : k + 2 - 2 = k := by omega
    rw [a1, a2]
    have hm1 : (k + 1) * k / 2 * 2 = (k + 1) * k :=
      Nat.div_mul_cancel (Nat.even_mul_pred_self (k + 1)).two_dvd
    have hm2 : (k + 2) * (k + 1) / 2 * 2 = (k + 2) * (k + 1) :=
      Nat.div_mul_cancel (Nat.even_mul_pred_self (k + 2)).two_dvd
    set m1 := (k + 1) * k / 2
    set m2 := (k + 2) * (k + 1) / 2
    have e1 : (k + 2) ^ 2 - 1 = k ^ 2 + 4 * k + 3 := Nat.sub_eq_of_eq_add (by ring)
    rw [e1]
    constructor
    · apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2)
      calc ((k + 1) + (k + 1) + m1 + m2) * 2 = 4 * (k + 1) + m1 * 2 + m2 * 2 := by ring
        _ = 4 * (k + 1) + (k + 1) * k + (k + 2) * (k + 1) := by rw [hm1, hm2]
        _ = (k ^ 2 + 4 * k + 3) * 2 := by ring
    · apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2)
      calc ((k + 1) * 1 ^ 2 + (k + 1) * (k + 2) ^ 2 + m1 * (k + 2 + 1) ^ 2 + m2 * (k + 1) ^ 2) * 2
          = 2 * (k + 1) + 2 * (k + 1) * (k + 2) ^ 2 + (m1 * 2) * (k + 3) ^ 2 +
              (m2 * 2) * (k + 1) ^ 2 := by ring
        _ = 2 * (k + 1) + 2 * (k + 1) * (k + 2) ^ 2 + ((k + 1) * k) * (k + 3) ^ 2 +
              ((k + 2) * (k + 1)) * (k + 1) ^ 2 := by rw [hm1, hm2]
        _ = ((k + 2) * (k + 1) ^ 2 * (k + 2 + 1)) * 2 := by ring
  · intro q hq hodd
    obtain ⟨k, rfl⟩ : ∃ k, q = 2 * k + 3 := ⟨(q - 3) / 2, by omega⟩
    have a1 : (2 * k + 3 - 3) / 2 = k := by omega
    have a2 : (2 * k + 3 - 1) / 2 = k + 1 := by omega
    have a3 : 2 * k + 3 - 1 = 2 * k + 2 := by omega
    rw [a1, a2, a3]
    constructor
    · ring
    · ring

section W28cSec
variable {F : Type*} [Field F]

def W28c_comp (t : F) (d : Fˣ) : Matrix.GeneralLinearGroup (Fin 2) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -(d : F); 1, t]
    (by rw [Matrix.det_fin_two_of]; simp)

def W28c_scal (a : Fˣ) : Matrix.GeneralLinearGroup (Fin 2) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(a : F), 0; 0, (a : F)]
    (by rw [Matrix.det_fin_two_of]; simp)

lemma W28c_comp_val (t : F) (d : Fˣ) :
    ((W28c_comp t d : Matrix.GeneralLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      !![0, -(d : F); 1, t] := rfl

lemma W28c_scal_val (a : Fˣ) :
    ((W28c_scal a : Matrix.GeneralLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      (a : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by
  rw [W28c_scal, Matrix.GeneralLinearGroup.val_mkOfDetNeZero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma W28c_scal_mul_val (a : Fˣ) (X : Matrix.GeneralLinearGroup (Fin 2) F) :
    ((W28c_scal a * X : Matrix.GeneralLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      (a : F) • (X : Matrix (Fin 2) (Fin 2) F) := by
  rw [Units.val_mul, W28c_scal_val, smul_mul_assoc, one_mul]

lemma W28c_scal_central (a : Fˣ) (B : Matrix.GeneralLinearGroup (Fin 2) F) :
    W28c_scal a * B = B * W28c_scal a := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, W28c_scal_val, smul_mul_assoc, one_mul, mul_smul_comm,
    mul_one]

/-- scalar-shaped 2x2 matrix -/
def W28c_isS (M : Matrix (Fin 2) (Fin 2) F) : Prop := M 1 0 = 0 ∧ M 0 1 = 0 ∧ M 0 0 = M 1 1

lemma W28c_isS_smul (a : F) (ha : a ≠ 0) (M : Matrix (Fin 2) (Fin 2) F) :
    W28c_isS (a • M) ↔ W28c_isS M := by
  simp only [W28c_isS, Matrix.smul_apply, smul_eq_mul, mul_eq_zero, ha, false_or]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, mul_left_cancel₀ ha h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rw [h3]⟩

lemma W28c_comp_not_isS (t : F) (d : Fˣ) :
    ¬ W28c_isS ((W28c_comp t d : Matrix.GeneralLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
  rw [W28c_comp_val]
  simp [W28c_isS]

lemma W28c_comp_tr (t : F) (d : Fˣ) :
    Matrix.trace ((W28c_comp t d : Matrix.GeneralLinearGroup (Fin 2) F) :
      Matrix (Fin 2) (Fin 2) F) = t := by
  rw [W28c_comp_val, Matrix.trace_fin_two_of]
  ring

lemma W28c_comp_det (t : F) (d : Fˣ) :
    Matrix.det ((W28c_comp t d : Matrix.GeneralLinearGroup (Fin 2) F) :
      Matrix (Fin 2) (Fin 2) F) = d := by
  rw [W28c_comp_val, Matrix.det_fin_two_of]
  ring

lemma W28c_conj_inv (c X : Matrix.GeneralLinearGroup (Fin 2) F) :
    Matrix.trace ((c * X * c⁻¹ : Matrix.GeneralLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      Matrix.trace (X : Matrix (Fin 2) (Fin 2) F) ∧
    Matrix.det ((c * X * c⁻¹ : Matrix.GeneralLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      Matrix.det (X : Matrix (Fin 2) (Fin 2) F) := by
  have h1 : ((c⁻¹ : Matrix.GeneralLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
      (c : Matrix (Fin 2) (Fin 2) F) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h2 : (c : Matrix (Fin 2) (Fin 2) F) *
      ((c⁻¹ : Matrix.GeneralLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [Units.val_mul, Units.val_mul]
  constructor
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  · rw [Matrix.det_mul, Matrix.det_mul, mul_comm (Matrix.det (c : Matrix (Fin 2) (Fin 2) F)),
      mul_assoc, ← Matrix.det_mul, h2, Matrix.det_one, mul_one]

/-- Key lemma in matrix form. -/
lemma W28c_KLm (a b c d : F) (h : ¬ (c = 0 ∧ b = 0 ∧ a = d)) :
    ∃ Q : Matrix (Fin 2) (Fin 2) F, Q.det ≠ 0 ∧
      !![a, b; c, d] * Q = Q * !![0, -(a * d - b * c); 1, a + d] := by
  by_cases hc : c = 0
  · by_cases hb : b = 0
    · have had : a ≠ d := fun h' => h ⟨hc, hb, h'⟩
      refine ⟨!![1, a; 1, d], ?_, ?_⟩
      · rw [Matrix.det_fin_two_of]
        intro h0
        exact had (by linear_combination -h0)
      · rw [Matrix.mul_fin_two, Matrix.mul_fin_two, hc, hb]
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;> ring
    · refine ⟨!![0, b; 1, d], ?_, ?_⟩
      · rw [Matrix.det_fin_two_of]
        simpa using hb
      · rw [Matrix.mul_fin_two, Matrix.mul_fin_two, hc]
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;> ring
  · refine ⟨!![1, a; 0, c], ?_, ?_⟩
    · rw [Matrix.det_fin_two_of]
      simpa using hc
    · rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring

def W28c_detU (A : Matrix.GeneralLinearGroup (Fin 2) F) : Fˣ :=
  Units.mk0 (Matrix.det (A : Matrix (Fin 2) (Fin 2) F)) (Matrix.GeneralLinearGroup.det_ne_zero A)

lemma W28c_KL (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : ¬ W28c_isS (A : Matrix (Fin 2) (Fin 2) F)) :
    ∃ Q : Matrix.GeneralLinearGroup (Fin 2) F,
      A * Q = Q * W28c_comp (Matrix.trace (A : Matrix (Fin 2) (Fin 2) F)) (W28c_detU A) := by
  have hM := Matrix.eta_fin_two (A : Matrix (Fin 2) (Fin 2) F)
  set a := (A : Matrix (Fin 2) (Fin 2) F) 0 0
  set b := (A : Matrix (Fin 2) (Fin 2) F) 0 1
  set c := (A : Matrix (Fin 2) (Fin 2) F) 1 0
  set d := (A : Matrix (Fin 2) (Fin 2) F) 1 1
  have h' : ¬ (c = 0 ∧ b = 0 ∧ a = d) := hA
  obtain ⟨Q, hQ, hQe⟩ := W28c_KLm a b c d h'
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero Q hQ, ?_⟩
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, W28c_comp_val]
  have htr : Matrix.trace (A : Matrix (Fin 2) (Fin 2) F) = a + d := by
    rw [Matrix.trace_fin_two]
  have hdet : ((W28c_detU A : Fˣ) : F) = a * d - b * c := by
    rw [W28c_detU, Units.val_mk0, Matrix.det_fin_two]
  rw [htr, hdet, hM]
  exact hQe

/-- conjugacy criterion -/
lemma W28c_CC (X Y : Matrix.GeneralLinearGroup (Fin 2) F)
    (hX : ¬ W28c_isS (X : Matrix (Fin 2) (Fin 2) F)) (hY : ¬ W28c_isS (Y : Matrix (Fin 2) (Fin 2) F))
    (htr : Matrix.trace (X : Matrix (Fin 2) (Fin 2) F) = Matrix.trace (Y : Matrix (Fin 2) (Fin 2) F))
    (hdet : Matrix.det (X : Matrix (Fin 2) (Fin 2) F) = Matrix.det (Y : Matrix (Fin 2) (Fin 2) F)) :
    ∃ P : Matrix.GeneralLinearGroup (Fin 2) F, Y = P * X * P⁻¹ := by
  obtain ⟨Q1, h1⟩ := W28c_KL X hX
  obtain ⟨Q2, h2⟩ := W28c_KL Y hY
  have hdU : W28c_detU X = W28c_detU Y := Units.ext (by simp [W28c_detU, hdet])
  rw [htr, hdU] at h1
  set C := W28c_comp (Matrix.trace (Y : Matrix (Fin 2) (Fin 2) F)) (W28c_detU Y)
  have hC : C = Q1⁻¹ * X * Q1 := by rw [mul_assoc, h1, ← mul_assoc, inv_mul_cancel, one_mul]
  have hY' : Y = Q2 * C * Q2⁻¹ := by rw [← h2, mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨Q2 * Q1⁻¹, ?_⟩
  rw [hY', hC]
  group

lemma W28c_central_iff (A : Matrix.GeneralLinearGroup (Fin 2) F) :
    (∀ B : Matrix.GeneralLinearGroup (Fin 2) F, A * B = B * A) ↔
      W28c_isS (A : Matrix (Fin 2) (Fin 2) F) := by
  have hM := Matrix.eta_fin_two (A : Matrix (Fin 2) (Fin 2) F)
  set a := (A : Matrix (Fin 2) (Fin 2) F) 0 0
  set b := (A : Matrix (Fin 2) (Fin 2) F) 0 1
  set c := (A : Matrix (Fin 2) (Fin 2) F) 1 0
  set d := (A : Matrix (Fin 2) (Fin 2) F) 1 1
  constructor
  · intro h
    have e1 := congrArg Units.val (h (Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1]
      (by rw [Matrix.det_fin_two_of]; simp)))
    have e2 := congrArg Units.val (h (Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1]
      (by rw [Matrix.det_fin_two_of]; simp)))
    rw [Units.val_mul, Units.val_mul, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, hM,
      Matrix.mul_fin_two, Matrix.mul_fin_two] at e1 e2
    have f1 := congrFun (congrFun e1 0) 0
    have f2 := congrFun (congrFun e1 0) 1
    have f3 := congrFun (congrFun e2 0) 0
    simp at f1 f2 f3
    refine ⟨f1, ?_, ?_⟩
    · show b = 0
      linear_combination f3
    · show a = d
      linear_combination f2
  · rintro ⟨h1, h2, h3⟩ B
    have h1' : c = 0 := h1
    have h2' : b = 0 := h2
    have h3' : a = d := h3
    have hA : (A : Matrix (Fin 2) (Fin 2) F) = a • (1 : Matrix (Fin 2) (Fin 2) F) := by
      rw [hM]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h1', h2', h3']
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, hA, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

lemma W28c_isS_unit (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (h : W28c_isS (A : Matrix (Fin 2) (Fin 2) F)) : ∃ a : Fˣ, A = W28c_scal a := by
  obtain ⟨h1, h2, h3⟩ := h
  have hne : (A : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := by
    intro h0
    have := Matrix.GeneralLinearGroup.det_ne_zero A
    rw [Matrix.det_fin_two, h1, h0] at this
    simp at this
  refine ⟨Units.mk0 _ hne, ?_⟩
  apply Units.ext
  rw [W28c_scal_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]

lemma W28c_scal_isS (a : Fˣ) :
    W28c_isS ((W28c_scal a : Matrix.GeneralLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
  rw [W28c_scal_val]
  simp [W28c_isS]

lemma W28c_conj_scal (a : Fˣ) (c : Matrix.GeneralLinearGroup (Fin 2) F) :
    c * W28c_scal a * c⁻¹ = W28c_scal a := by
  rw [← W28c_scal_central, mul_assoc, mul_inv_cancel, mul_one]

lemma W28c_scal_mul (a b : Fˣ) :
    (W28c_scal a * W28c_scal b : Matrix.GeneralLinearGroup (Fin 2) F) = W28c_scal (a * b) := by
  apply Units.ext
  rw [W28c_scal_mul_val, W28c_scal_val, W28c_scal_val, smul_smul, Units.val_mul]

lemma W28c_scal_one : (W28c_scal 1 : Matrix.GeneralLinearGroup (Fin 2) F) = 1 := by
  apply Units.ext
  rw [W28c_scal_val]
  simp

lemma W28c_P4a (A : Matrix.GeneralLinearGroup (Fin 2) F) :
    (∀ B : Matrix.GeneralLinearGroup (Fin 2) F, A * B = B * A) ↔
          ∃ a : Fˣ, (A : Matrix (Fin 2) (Fin 2) F) = a.1 • (1 : Matrix (Fin 2) (Fin 2) F) := by
  rw [W28c_central_iff]
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := W28c_isS_unit A h
    exact ⟨a, W28c_scal_val a⟩
  · rintro ⟨a, ha⟩
    rw [ha]
    simp [W28c_isS]

def W28c_Phi : Fˣ ⊕ (F × Fˣ) → ConjClasses (Matrix.GeneralLinearGroup (Fin 2) F)
  | Sum.inl a => ConjClasses.mk (W28c_scal a)
  | Sum.inr p => ConjClasses.mk (W28c_comp p.1 p.2)

lemma W28c_scal_ne_comp (a : Fˣ) (t : F) (d : Fˣ) :
    (W28c_scal a : Matrix.GeneralLinearGroup (Fin 2) F) ≠ W28c_comp t d := by
  intro h
  have := congrArg (fun X : Matrix.GeneralLinearGroup (Fin 2) F =>
    (X : Matrix (Fin 2) (Fin 2) F) 1 0) h
  simp [W28c_scal_val, W28c_comp_val] at this

lemma W28c_P3a : Nonempty (Fˣ ⊕ (F × Fˣ) ≃ ConjClasses (Matrix.GeneralLinearGroup (Fin 2) F)) := by
  refine ⟨Equiv.ofBijective W28c_Phi ⟨?_, ?_⟩⟩
  · intro x y hxy
    rcases x with a | ⟨t, d⟩ <;> rcases y with a' | ⟨t', d'⟩ <;>
      simp only [W28c_Phi] at hxy <;>
      obtain ⟨c, hc⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 hxy)
    · rw [W28c_conj_scal] at hc
      have := congrArg (fun X : Matrix.GeneralLinearGroup (Fin 2) F =>
        (X : Matrix (Fin 2) (Fin 2) F) 0 0) hc
      simp only [W28c_scal_val] at this
      simp at this
      rw [Units.ext this]
    · rw [W28c_conj_scal] at hc
      exact absurd hc (W28c_scal_ne_comp a t' d')
    · have hc' : W28c_comp t d = W28c_scal a' := by
        have : W28c_comp t d = c⁻¹ * (c * W28c_comp t d * c⁻¹) * c := by group
        rw [this, hc, ← inv_inv c, inv_inv c⁻¹]
        conv_rhs => rw [← W28c_conj_scal a' c⁻¹]
      exact absurd hc'.symm (W28c_scal_ne_comp a' t d)
    · obtain ⟨htr, hdet⟩ := W28c_conj_inv c (W28c_comp t d)
      rw [hc, W28c_comp_tr, W28c_comp_tr] at htr
      rw [hc, W28c_comp_det, W28c_comp_det] at hdet
      rw [htr, Units.ext hdet]
  · intro K
    obtain ⟨A, rfl⟩ := ConjClasses.mk_surjective K
    by_cases hA : W28c_isS (A : Matrix (Fin 2) (Fin 2) F)
    · obtain ⟨a, rfl⟩ := W28c_isS_unit A hA
      exact ⟨Sum.inl a, rfl⟩
    · obtain ⟨Q, hQ⟩ := W28c_KL A hA
      refine ⟨Sum.inr (Matrix.trace (A : Matrix (Fin 2) (Fin 2) F), W28c_detU A), ?_⟩
      show ConjClasses.mk _ = ConjClasses.mk A
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
      refine ⟨Q, ?_⟩
      rw [← hQ, mul_assoc, mul_inv_cancel, mul_one]

lemma W28c_pc_iff (A B : Matrix.GeneralLinearGroup (Fin 2) F) :
    IsProjConj A B ↔ ∃ (a : Fˣ) (P : Matrix.GeneralLinearGroup (Fin 2) F),
      B = P * (W28c_scal a * A) * P⁻¹ := by
  have key : ∀ (a : Fˣ) (P : Matrix.GeneralLinearGroup (Fin 2) F),
      P * (W28c_scal a * A) * P⁻¹ = W28c_scal a * (P * A * P⁻¹) := by
    intro a P
    simp only [mul_assoc]
    rw [← mul_assoc P (W28c_scal a), ← W28c_scal_central a P, mul_assoc]
  constructor
  · rintro ⟨a, P, h⟩
    refine ⟨a, P, ?_⟩
    rw [key]
    apply Units.ext
    rw [W28c_scal_mul_val, h]
  · rintro ⟨a, P, h⟩
    refine ⟨a, P, ?_⟩
    rw [h, key, W28c_scal_mul_val]

lemma W28c_pc_inv (X Y : Matrix.GeneralLinearGroup (Fin 2) F) (a : Fˣ)
    (P : Matrix.GeneralLinearGroup (Fin 2) F) (h : Y = P * (W28c_scal a * X) * P⁻¹) :
    Matrix.trace (Y : Matrix (Fin 2) (Fin 2) F) = a * Matrix.trace (X : Matrix (Fin 2) (Fin 2) F) ∧
    Matrix.det (Y : Matrix (Fin 2) (Fin 2) F) = a ^ 2 * Matrix.det (X : Matrix (Fin 2) (Fin 2) F) := by
  obtain ⟨h1, h2⟩ := W28c_conj_inv P (W28c_scal a * X)
  rw [← h] at h1 h2
  constructor
  · rw [h1, W28c_scal_mul_val, Matrix.trace_smul, smul_eq_mul]
  · rw [h2, W28c_scal_mul_val, Matrix.det_smul, Fintype.card_fin]

lemma W28c_one_eq (Z : Matrix.GeneralLinearGroup (Fin 2) F) (a : Fˣ)
    (P : Matrix.GeneralLinearGroup (Fin 2) F) (h : 1 = P * (W28c_scal a * Z) * P⁻¹) :
    W28c_isS (Z : Matrix (Fin 2) (Fin 2) F) := by
  have hZ : W28c_scal a * Z = 1 := by
    calc W28c_scal a * Z = P⁻¹ * (P * (W28c_scal a * Z) * P⁻¹) * P := by group
      _ = 1 := by rw [← h]; group
  have := congrArg Units.val hZ
  rw [W28c_scal_mul_val, Units.val_one] at this
  have hS : W28c_isS ((a : F) • (Z : Matrix (Fin 2) (Fin 2) F)) := by
    rw [this]
    simp [W28c_isS]
  rwa [W28c_isS_smul _ a.ne_zero] at hS

end W28cSec

lemma W28c_P4b {F : Type*} [Field F] [Fintype F] [DecidableEq F] (h2 : (2 : F) ≠ 0) :
    ∃ ψ : Unit ⊕ Fˣ ⊕ Bool → Matrix.GeneralLinearGroup (Fin 2) F,
          (∀ A, ∃ x, IsProjConj A (ψ x)) ∧
          (∀ x y, IsProjConj (ψ x) (ψ y) ↔ x = y) := by
  have hchar : ringChar F ≠ 2 := by
    intro h
    apply h2
    have : CharP F 2 := ringChar.of_eq h
    exact_mod_cast CharP.cast_eq_zero F 2
  obtain ⟨ν0, hν0⟩ := FiniteField.exists_nonsquare hchar
  have hν0ne : ν0 ≠ 0 := by
    rintro rfl
    exact hν0 ⟨0, by simp⟩
  set ν : Fˣ := Units.mk0 ν0 hν0ne with hν
  refine ⟨Sum.elim (fun _ => 1) (Sum.elim (fun u => W28c_comp 1 u)
    (fun b => W28c_comp 0 (if b then 1 else ν))), ?_, ?_⟩
  · intro A
    by_cases hA : W28c_isS (A : Matrix (Fin 2) (Fin 2) F)
    · obtain ⟨a, rfl⟩ := W28c_isS_unit A hA
      refine ⟨Sum.inl (), (W28c_pc_iff _ _).2 ⟨a⁻¹, 1, ?_⟩⟩
      simp only [Sum.elim_inl]
      rw [W28c_scal_mul, inv_mul_cancel, W28c_scal_one]
      group
    · set t := Matrix.trace (A : Matrix (Fin 2) (Fin 2) F) with ht_def
      set δ := W28c_detU A with hδ
      have hδv : ((δ : Fˣ) : F) = Matrix.det (A : Matrix (Fin 2) (Fin 2) F) := by
        simp [hδ, W28c_detU]
      have GS : ∀ (a : Fˣ) (T : Matrix.GeneralLinearGroup (Fin 2) F),
          ¬ W28c_isS (T : Matrix (Fin 2) (Fin 2) F) →
          Matrix.trace (T : Matrix (Fin 2) (Fin 2) F) = a * t →
          Matrix.det (T : Matrix (Fin 2) (Fin 2) F) = a ^ 2 * δ → IsProjConj A T := by
        intro a T hT htr hdet
        apply (W28c_pc_iff _ _).2
        have e1 : ¬ W28c_isS ((W28c_scal a * A : Matrix.GeneralLinearGroup (Fin 2) F) :
            Matrix (Fin 2) (Fin 2) F) := by
          rw [W28c_scal_mul_val, W28c_isS_smul _ a.ne_zero]
          exact hA
        have e2 : Matrix.trace ((W28c_scal a * A : Matrix.GeneralLinearGroup (Fin 2) F) :
            Matrix (Fin 2) (Fin 2) F) = Matrix.trace (T : Matrix (Fin 2) (Fin 2) F) := by
          rw [W28c_scal_mul_val, Matrix.trace_smul, smul_eq_mul, htr]
        have e3 : Matrix.det ((W28c_scal a * A : Matrix.GeneralLinearGroup (Fin 2) F) :
            Matrix (Fin 2) (Fin 2) F) = Matrix.det (T : Matrix (Fin 2) (Fin 2) F) := by
          rw [W28c_scal_mul_val, Matrix.det_smul, Fintype.card_fin, hdet, hδv]
        obtain ⟨P, hP⟩ := W28c_CC (W28c_scal a * A) T e1 hT e2 e3
        exact ⟨a, P, hP⟩
      by_cases ht : t = 0
      · by_cases hsq : IsSquare (δ : F)
        · obtain ⟨s, hs⟩ := hsq
          have hs0 : s ≠ 0 := by
            rintro rfl
            simp at hs
          refine ⟨Sum.inr (Sum.inr true), GS (Units.mk0 s hs0)⁻¹ _ (W28c_comp_not_isS _ _) ?_ ?_⟩
          · simp only [Sum.elim_inr]
            rw [W28c_comp_tr, ht, mul_zero]
          · simp only [Sum.elim_inr]
            rw [W28c_comp_det, hs]
            simp
            field_simp
        · have hχ : IsSquare ((δ : F) * ν0) := by
            have q1 := quadraticChar_neg_one_iff_not_isSquare.2 hsq
            have q2 := quadraticChar_neg_one_iff_not_isSquare.2 hν0
            have q3 : quadraticChar F ((δ : F) * ν0) = 1 := by
              rw [map_mul, q1, q2]
              norm_num
            exact (quadraticChar_one_iff_isSquare (mul_ne_zero δ.ne_zero hν0ne)).1 q3
          obtain ⟨s, hs⟩ := hχ
          have hs0 : s ≠ 0 := by
            rintro rfl
            simp at hs
            exact hν0ne hs
          refine ⟨Sum.inr (Sum.inr false),
            GS (Units.mk0 (ν0 / s) (div_ne_zero hν0ne hs0)) _ (W28c_comp_not_isS _ _) ?_ ?_⟩
          · simp only [Sum.elim_inr]
            rw [W28c_comp_tr, ht, mul_zero]
          · simp only [Sum.elim_inr]
            rw [W28c_comp_det]
            simp [hν]
            field_simp
            linear_combination -1 * hs
      · refine ⟨Sum.inr (Sum.inl ((Units.mk0 t ht)⁻¹ ^ 2 * δ)),
          GS (Units.mk0 t ht)⁻¹ _ (W28c_comp_not_isS _ _) ?_ ?_⟩
        · simp only [Sum.elim_inr, Sum.elim_inl]
          rw [W28c_comp_tr]
          simp [ht]
        · simp only [Sum.elim_inr, Sum.elim_inl]
          rw [W28c_comp_det]
          push_cast
          ring
  · intro x y
    constructor
    · intro h
      obtain ⟨a, P, hP⟩ := (W28c_pc_iff _ _).1 h
      obtain ⟨htr, hdet⟩ := W28c_pc_inv _ _ a P hP
      rcases x with _ | u | b <;> rcases y with _ | u' | b' <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at hP htr hdet
      · rfl
      · rw [mul_one, W28c_conj_scal] at hP
        exact absurd hP.symm (W28c_scal_ne_comp _ _ _)
      · rw [mul_one, W28c_conj_scal] at hP
        exact absurd hP.symm (W28c_scal_ne_comp _ _ _)
      · exact absurd (W28c_one_eq _ a P hP) (W28c_comp_not_isS _ _)
      · rw [W28c_comp_tr, W28c_comp_tr, mul_one] at htr
        rw [W28c_comp_det, W28c_comp_det, ← htr] at hdet
        simp at hdet
        rw [Units.ext hdet]
      · rw [W28c_comp_tr, W28c_comp_tr, mul_one] at htr
        exact absurd htr.symm a.ne_zero
      · exact absurd (W28c_one_eq _ a P hP) (W28c_comp_not_isS _ _)
      · rw [W28c_comp_tr, W28c_comp_tr, mul_zero] at htr
        exact absurd htr one_ne_zero
      · rw [W28c_comp_det, W28c_comp_det] at hdet
        cases b <;> cases b'
        · rfl
        · simp [hν] at hdet
          exact absurd ⟨(a : F)⁻¹, by field_simp; linear_combination -1 * hdet⟩ hν0
        · simp [hν] at hdet
          exact absurd ⟨(a : F), by rw [hdet]; ring⟩ hν0
        · rfl
    · rintro rfl
      refine ⟨1, 1, ?_⟩
      simp

theorem OMA.solution : type_of% @OMA.S_mo_368978.main := by
  exact ⟨W28c_P1, W28c_P2, ⟨W28c_P3a, W28c_P3b⟩,
    ⟨W28c_P4a, fun h2 => ⟨W28c_P4b h2, W28c_P4card⟩⟩, W28c_P5⟩
