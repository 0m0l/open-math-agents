import OMAStatements.S_mo_335021
import Mathlib
-- Credit: @pankajarm

namespace OMA.X177w5C

open OMA.S_mo_335021 Matrix

theorem rightBlock_eq {m r : ℕ} (C : Matrix (Fin m) (Fin r) ℝ) :
    rightBlock C = Matrix.fromCols 0 C := by
  ext i (j | j) <;> rfl

theorem fromRows_add' {a b c : ℕ} (X X' : Matrix (Fin a) (Fin c) ℝ)
    (Z Z' : Matrix (Fin b) (Fin c) ℝ) :
    Matrix.fromRows X Z + Matrix.fromRows X' Z' = Matrix.fromRows (X + X') (Z + Z') := by
  ext (i | i) j <;> rfl

theorem fromCols_add' {a b c : ℕ} (X X' : Matrix (Fin c) (Fin a) ℝ)
    (Z Z' : Matrix (Fin c) (Fin b) ℝ) :
    Matrix.fromCols X Z + Matrix.fromCols X' Z' = Matrix.fromCols (X + X') (Z + Z') := by
  ext i (j | j) <;> rfl

theorem part1a (m r : ℕ)
    (A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin m) (Fin r) ℝ)
    (D Di E : Matrix (Fin r) (Fin r) ℝ)
    (hA : A.transpose = A) (hE : E.transpose = E) (h1 : D * Di = 1) (h2 : Di * D = 1) :
    ∃ P P_inv : Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ,
        P * P_inv = 1 ∧ P_inv * P = 1 ∧
        P.transpose * coisotropicBlockMatrix A C D E * P = hyperbolicSplitMatrix A := by
  have t1 : Diᵀ * Dᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
  have t2 : Dᵀ * Diᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
  have s1 : ∀ {k : ℕ} (X : Matrix (Fin r) (Fin k) ℝ), D * (Di * X) = X := by
    intro k X; rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have s2 : ∀ {k : ℕ} (X : Matrix (Fin r) (Fin k) ℝ), Di * (D * X) = X := by
    intro k X; rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have s3 : ∀ {k : ℕ} (X : Matrix (Fin r) (Fin k) ℝ), Diᵀ * (Dᵀ * X) = X := by
    intro k X; rw [← Matrix.mul_assoc, t1, Matrix.one_mul]
  have s4 : ∀ {k : ℕ} (X : Matrix (Fin r) (Fin k) ℝ), Dᵀ * (Diᵀ * X) = X := by
    intro k X; rw [← Matrix.mul_assoc, t2, Matrix.one_mul]
  let T : Matrix (Fin r) (Fin m) ℝ := -(C * Di)ᵀ
  let Y : Matrix (Fin r) (Fin r) ℝ := -((1/2 : ℝ) • (E * Di)ᵀ)
  refine ⟨Matrix.fromBlocks 1 0 (Matrix.fromRows T 0) (Matrix.fromBlocks Diᵀ Y 0 1),
    Matrix.fromBlocks 1 0 (Matrix.fromRows (-(Dᵀ * T)) 0) (Matrix.fromBlocks Dᵀ (-(Dᵀ * Y)) 0 1),
    ?_, ?_, ?_⟩
  · rw [← fromBlocks_one]
    simp only [fromBlocks_multiply, fromRows_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
      Matrix.mul_one, add_zero, zero_add, fromBlocks_mul_fromRows]
    simp [Matrix.mul_neg, ← Matrix.mul_assoc, t1, t2, fromRows_add', fromBlocks_one]
  · rw [← fromBlocks_one]
    simp only [fromBlocks_multiply, fromRows_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
      Matrix.mul_one, add_zero, zero_add, fromBlocks_mul_fromRows]
    simp [Matrix.mul_neg, ← Matrix.mul_assoc, t1, t2, fromRows_add', fromBlocks_one]
  · unfold coisotropicBlockMatrix hyperbolicSplitMatrix
    rw [rightBlock_eq, transpose_fromCols]
    simp only [fromBlocks_transpose, transpose_fromRows, fromBlocks_multiply, fromRows_mul,
      mul_fromCols, fromCols_mul_fromRows, fromCols_mul_fromBlocks, fromBlocks_mul_fromRows,
      fromRows_mul_fromCols, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
      Matrix.mul_one, add_zero, zero_add, transpose_zero, transpose_one]
    have hTD : Tᵀ * D = -C := by
      simp only [T, transpose_neg, transpose_transpose, Matrix.neg_mul, Matrix.mul_assoc, h2,
        Matrix.mul_one]
    have hDT : Dᵀ * T = -Cᵀ := by
      rw [← transpose_transpose (Dᵀ * T), transpose_mul, transpose_transpose, hTD, transpose_neg]
    have hYD : Yᵀ * D = -((1/2 : ℝ) • E) := by
      simp only [Y, transpose_neg, transpose_smul, transpose_transpose, Matrix.neg_mul,
        Matrix.smul_mul, Matrix.mul_assoc, h2, Matrix.mul_one]
    have hDY : Dᵀ * Y = -((1/2 : ℝ) • E) := by
      rw [← transpose_transpose (Dᵀ * Y), transpose_mul, transpose_transpose, hYD, transpose_neg,
        transpose_smul, hE]
    have hsum : Dᵀ * Y + (Yᵀ * D + E) = 0 := by
      rw [hDY, hYD]; module
    rw [hsum, hTD, hDT, transpose_transpose, h2, t2, fromCols_add', fromRows_add']
    simp [fromCols_zero, fromRows_zero]

theorem part1b (m r : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) :
    ∃ R R_inv : Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ,
        R * R_inv = 1 ∧ R_inv * R = 1 ∧
        R.transpose * hyperbolicSplitMatrix A * R = signedDiagSplitMatrix A := by
  refine ⟨Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks 1 1 1 (-1)),
    Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks ((1/2 : ℝ) • 1) ((1/2 : ℝ) • 1)
      ((1/2 : ℝ) • 1) (-((1/2 : ℝ) • 1))), ?_, ?_, ?_⟩
  · rw [← fromBlocks_one, ← fromBlocks_one]
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
      Matrix.mul_one, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    congr 2 <;> module
  · rw [← fromBlocks_one, ← fromBlocks_one]
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
      Matrix.mul_one, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.smul_mul, Matrix.mul_smul]
    congr 2 <;> module
  · unfold hyperbolicSplitMatrix signedDiagSplitMatrix
    simp only [fromBlocks_transpose, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      transpose_zero, transpose_one, transpose_neg]
    congr 2 <;> module

theorem part1 (m r : ℕ)
    (A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin m) (Fin r) ℝ)
    (D Di E : Matrix (Fin r) (Fin r) ℝ)
    (hA : A.transpose = A) (hE : E.transpose = E) (h1 : D * Di = 1) (h2 : Di * D = 1) :
    (∃ P P_inv : Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ,
        P * P_inv = 1 ∧ P_inv * P = 1 ∧
        P.transpose * coisotropicBlockMatrix A C D E * P = hyperbolicSplitMatrix A) ∧
      (∃ Q Q_inv : Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ,
        Q * Q_inv = 1 ∧ Q_inv * Q = 1 ∧
        Q.transpose * coisotropicBlockMatrix A C D E * Q = signedDiagSplitMatrix A) := by
  obtain ⟨P, Pi, hP1, hP2, hP⟩ := part1a m r A C D Di E hA hE h1 h2
  refine ⟨⟨P, Pi, hP1, hP2, hP⟩, ?_⟩
  obtain ⟨R, Ri, hR1, hR2, hR⟩ := part1b m r A
  refine ⟨P * R, Ri * Pi, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, hR1, Matrix.one_mul, hP1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Pi, hP2, Matrix.one_mul, hR2]
  · rw [transpose_mul, ← hR, ← hP]
    simp only [Matrix.mul_assoc]

theorem part2 (r : ℕ) (v : Fin r ⊕ Fin r → ℝ)
    (h : (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) ℝ) (1 : Matrix (Fin r) (Fin r) ℝ)
      (1 : Matrix (Fin r) (Fin r) ℝ) 0).mulVec v = 0) : v = 0 := by
  rw [← Sum.elim_comp_inl_inr v, fromBlocks_mulVec] at h
  simp only [Matrix.zero_mulVec, Matrix.one_mulVec, zero_add, add_zero] at h
  funext i
  rcases i with i | i
  · have := congrFun h (Sum.inr i)
    simpa using this
  · have := congrFun h (Sum.inl i)
    simpa using this

theorem sum_comb {n : ℕ} (f a b c : Fin n → ℝ) (α β γ : ℝ)
    (h : ∀ i, f i = α * a i + β * b i + γ * c i) :
    ∑ i, f i = α * ∑ i, a i + β * ∑ i, b i + γ * ∑ i, c i := by
  simp only [h, Finset.sum_add_distrib, Finset.mul_sum]

theorem part3 (n : ℕ) (A B C : Set (Fin n → ℝ × ℝ))
    (hA : IsSympIsotropic A) (hB : IsSympIsotropic B) (hC : IsSympIsotropic C)
    (t₁ : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) (ht₁ : t₁ ∈ wallTripleSpace A B C)
    (t₂ : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) (ht₂ : t₂ ∈ wallTripleSpace A B C) :
        wallForm n t₁ t₂ = wallForm n t₂ t₁ ∧
        stdSympForm n t₁.1 t₂.2.1 = stdSympForm n t₁.2.1 t₂.2.2 ∧
        stdSympForm n t₁.2.1 t₂.2.2 = stdSympForm n t₁.2.2 t₂.1 ∧
        wallForm n (t₁.2.1, t₁.1, t₁.2.2) (t₂.2.1, t₂.1, t₂.2.2) = -wallForm n t₁ t₂ := by
  obtain ⟨a1, b1, c1⟩ := t₁
  obtain ⟨a2, b2, c2⟩ := t₂
  obtain ⟨ha1, hb1, hc1, h1⟩ := ht₁
  obtain ⟨ha2, hb2, hc2, h2⟩ := ht₂
  have eA := hA a1 ha1 a2 ha2
  have eB := hB b1 hb1 b2 hb2
  have eC := hC c1 hc1 c2 hc2
  unfold stdSympForm at eA eB eC
  unfold wallForm stdSympForm
  simp only
  have k1 : ∀ i, (c1 i).1 = -(a1 i).1 - (b1 i).1 := fun i => by linarith [(h1 i).1]
  have k2 : ∀ i, (c1 i).2 = -(a1 i).2 - (b1 i).2 := fun i => by linarith [(h1 i).2]
  have k3 : ∀ i, (c2 i).1 = -(a2 i).1 - (b2 i).1 := fun i => by linarith [(h2 i).1]
  have k4 : ∀ i, (c2 i).2 = -(a2 i).2 - (b2 i).2 := fun i => by linarith [(h2 i).2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← sub_eq_zero, ← Finset.sum_sub_distrib, sum_comb _ (fun i => (a1 i).1 * (a2 i).2 - (a1 i).2 * (a2 i).1) (fun i => (b1 i).1 * (b2 i).2 - (b1 i).2 * (b2 i).1) (fun i => (c1 i).1 * (c2 i).2 - (c1 i).2 * (c2 i).1) (-1) (-1) 1, eA, eB, eC]
    · ring
    · intro i; rw [k1, k2, k3, k4]; ring
  · rw [← sub_eq_zero, ← Finset.sum_sub_distrib, sum_comb _ (fun i => (a1 i).1 * (a2 i).2 - (a1 i).2 * (a2 i).1) (fun i => (b1 i).1 * (b2 i).2 - (b1 i).2 * (b2 i).1) (fun i => (c1 i).1 * (c2 i).2 - (c1 i).2 * (c2 i).1) (-1) 0 1, eA, eB, eC]
    · ring
    · intro i; rw [k1, k2, k3, k4]; ring
  · rw [← sub_eq_zero, ← Finset.sum_sub_distrib, sum_comb _ (fun i => (a1 i).1 * (a2 i).2 - (a1 i).2 * (a2 i).1) (fun i => (b1 i).1 * (b2 i).2 - (b1 i).2 * (b2 i).1) (fun i => (c1 i).1 * (c2 i).2 - (c1 i).2 * (c2 i).1) 1 (-1) 0, eA, eB, eC]
    · ring
    · intro i; rw [k1, k2, k3, k4]; ring
  · rw [← sub_eq_zero, sub_neg_eq_add, ← Finset.sum_add_distrib,
      sum_comb _ (fun i => (a1 i).1 * (a2 i).2 - (a1 i).2 * (a2 i).1) (fun i => (b1 i).1 * (b2 i).2 - (b1 i).2 * (b2 i).1) (fun i => (c1 i).1 * (c2 i).2 - (c1 i).2 * (c2 i).1) (-1) (-1) 1, eA, eB, eC]
    · ring
    · intro i; rw [k1, k2, k3, k4]; ring

theorem part4 :
    (let A : Set (Fin 1 → ℝ × ℝ) := {u | (u 0).2 = 0}
     let B : Set (Fin 1 → ℝ × ℝ) := {u | (u 0).1 = 0}
     let C : Set (Fin 1 → ℝ × ℝ) := {u | (u 0).1 = (u 0).2}
     IsSympIsotropic A ∧ IsSympIsotropic B ∧ IsSympIsotropic C ∧
     (∃ t ∈ wallTripleSpace A B C, wallForm 1 t t = 1) ∧
     (∀ t ∈ wallTripleSpace A B C, (t.2.2 0).1 ≠ 0 → 0 < wallForm 1 t t) ∧
     (∀ t ∈ wallTripleSpace B A C, (t.2.2 0).1 ≠ 0 → wallForm 1 t t < 0)) := by
  intro A B C
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv
    simp only [A, Set.mem_setOf_eq] at hu hv
    simp [stdSympForm, hu, hv]
  · intro u hu v hv
    simp only [B, Set.mem_setOf_eq] at hu hv
    simp [stdSympForm, hu, hv]
  · intro u hu v hv
    simp only [C, Set.mem_setOf_eq] at hu hv
    simp [stdSympForm, hu, hv]
  · refine ⟨(fun _ => (-1, 0), fun _ => (0, -1), fun _ => (1, 1)), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp [A]
      · simp [B]
      · simp [C]
      · intro i; norm_num
    · simp [wallForm, stdSympForm]
  · rintro ⟨a, b, c⟩ ⟨ha, hb, hc, h⟩ hs
    simp only [A, B, C, Set.mem_setOf_eq] at ha hb hc
    have e1 := (h 0).1
    have e2 := (h 0).2
    simp only at e1 e2 hs
    simp only [wallForm, stdSympForm, Fin.sum_univ_one]
    have x1 : (a 0).1 = -(c 0).1 := by linarith
    have x2 : (b 0).2 = -(c 0).1 := by linarith
    rw [x1, x2, ha]
    have := sq_pos_of_ne_zero hs
    nlinarith
  · rintro ⟨a, b, c⟩ ⟨ha, hb, hc, h⟩ hs
    simp only [A, B, C, Set.mem_setOf_eq] at ha hb hc
    have e1 := (h 0).1
    have e2 := (h 0).2
    simp only at e1 e2 hs
    simp only [wallForm, stdSympForm, Fin.sum_univ_one]
    have x1 : (b 0).1 = -(c 0).1 := by linarith
    have x2 : (a 0).2 = -(c 0).1 := by linarith
    rw [x1, x2, ha]
    have := sq_pos_of_ne_zero hs
    nlinarith

end OMA.X177w5C

theorem OMA.solution : type_of% @OMA.S_mo_335021.main := by
  refine ⟨fun m r A C D Di E hA hE h1 h2 => OMA.X177w5C.part1 m r A C D Di E hA hE h1 h2,
    OMA.X177w5C.part2, OMA.X177w5C.part3, OMA.X177w5C.part4⟩
