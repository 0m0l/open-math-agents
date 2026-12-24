import OMAStatements.S_mo_335021
import Mathlib.Tactic

namespace OMA.S_mo_335021_Proof

open Matrix OMA.S_mo_335021

private def leftBlock {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin m) (Fin r ⊕ Fin r) ℝ :=
  Matrix.of fun i j => Sum.elim (fun k => X i k) (fun _ => 0) j

private def topCol {m r : ℕ} (X : Matrix (Fin r) (Fin m) ℝ) : Matrix (Fin r ⊕ Fin r) (Fin m) ℝ :=
  Matrix.of fun i j => Sum.elim (fun k => X k j) (fun _ => 0) i

private def botCol {m r : ℕ} (X : Matrix (Fin r) (Fin m) ℝ) : Matrix (Fin r ⊕ Fin r) (Fin m) ℝ :=
  Matrix.of fun i j => Sum.elim (fun _ => 0) (fun k => X k j) i

private lemma rightBlock_transpose {m r : ℕ} (C : Matrix (Fin m) (Fin r) ℝ) :
    (rightBlock C).transpose = botCol C.transpose := by
  ext i j
  rcases i with i | i <;> rfl

private lemma topCol_transpose {m r : ℕ} (X : Matrix (Fin r) (Fin m) ℝ) :
    (topCol X).transpose = leftBlock X.transpose := by
  ext i j
  rcases j with j | j <;> rfl

private lemma rightBlock_mul_topCol {m r n : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin n) ℝ) :
    rightBlock A * topCol B = 0 := by
  ext i j
  simp [Matrix.mul_apply, rightBlock, topCol]

private lemma leftBlock_mul_fromBlocks_zero_one {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℝ)
    (D E : Matrix (Fin r) (Fin r) ℝ) :
    leftBlock X * Matrix.fromBlocks 0 D 1 E = rightBlock (X * D) := by
  ext i j
  rcases j with j | j <;> simp [Matrix.mul_apply, leftBlock, rightBlock, Matrix.one_apply]

private lemma rightBlock_mul_fromBlocks_bot_zero_one {m r : ℕ} (C : Matrix (Fin m) (Fin r) ℝ)
    (U V : Matrix (Fin r) (Fin r) ℝ) :
    rightBlock C * Matrix.fromBlocks U V 0 1 = rightBlock C := by
  ext i j
  rcases j with j | j <;> simp [Matrix.mul_apply, rightBlock, Matrix.one_apply]

private lemma fromBlocks_mul_topCol {m r : ℕ} (D E : Matrix (Fin r) (Fin r) ℝ)
    (X : Matrix (Fin r) (Fin m) ℝ) :
    Matrix.fromBlocks 0 D D.transpose E * topCol X = botCol (D.transpose * X) := by
  ext i j
  rcases i with i | i <;> simp [Matrix.mul_apply, topCol, botCol]

private lemma rightBlock_add {m r : ℕ} (A B : Matrix (Fin m) (Fin r) ℝ) :
    rightBlock A + rightBlock B = rightBlock (A + B) := by
  ext i j
  rcases j with j | j <;> simp [rightBlock]

private lemma rightBlock_zero {m r : ℕ} :
    rightBlock (0 : Matrix (Fin m) (Fin r) ℝ) = 0 := by
  ext i j
  rcases j with j | j <;> simp [rightBlock]

private lemma botCol_add {m r : ℕ} (A B : Matrix (Fin r) (Fin m) ℝ) :
    botCol A + botCol B = botCol (A + B) := by
  ext i j
  rcases i with i | i <;> simp [botCol]

private lemma botCol_zero {m r : ℕ} :
    botCol (0 : Matrix (Fin r) (Fin m) ℝ) = 0 := by
  ext i j
  rcases i with i | i <;> simp [botCol]

private lemma topCol_add {m r : ℕ} (A B : Matrix (Fin r) (Fin m) ℝ) :
    topCol A + topCol B = topCol (A + B) := by
  ext i j
  rcases i with i | i <;> simp [topCol]

private lemma topCol_zero {m r : ℕ} :
    topCol (0 : Matrix (Fin r) (Fin m) ℝ) = 0 := by
  ext i j
  rcases i with i | i <;> simp [topCol]

private lemma fromBlocks_mul_topCol_zero {m r : ℕ} (U V : Matrix (Fin r) (Fin r) ℝ)
    (X : Matrix (Fin r) (Fin m) ℝ) :
    Matrix.fromBlocks U V 0 1 * topCol X = topCol (U * X) := by
  ext i j
  rcases i with i | i <;> simp [Matrix.mul_apply, topCol]

private lemma Linv {r : ℕ} (D D_inv E : Matrix (Fin r) (Fin r) ℝ)
    (hD1 : D * D_inv = 1) (hD2 : D_inv * D = 1) :
    Matrix.fromBlocks D_inv.transpose (-(1 / 2 : ℝ) • (D_inv.transpose * E)) (0 : Matrix (Fin r) (Fin r) ℝ) 1 *
      Matrix.fromBlocks D.transpose ((1 / 2 : ℝ) • E) (0 : Matrix (Fin r) (Fin r) ℝ) 1 = 1 ∧
    Matrix.fromBlocks D.transpose ((1 / 2 : ℝ) • E) (0 : Matrix (Fin r) (Fin r) ℝ) 1 *
      Matrix.fromBlocks D_inv.transpose (-(1 / 2 : ℝ) • (D_inv.transpose * E)) (0 : Matrix (Fin r) (Fin r) ℝ) 1 = 1 := by
  have hDt1 : D_inv.transpose * D.transpose = 1 := by
    rw [← Matrix.transpose_mul, hD1, Matrix.transpose_one]
  have hDt2 : D.transpose * D_inv.transpose = 1 := by
    rw [← Matrix.transpose_mul, hD2, Matrix.transpose_one]
  constructor
  · rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1 <;> simp [hDt1]
  · rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1 <;> simp [hDt2, ← Matrix.mul_assoc]

private lemma Pinv {m r : ℕ} (C : Matrix (Fin m) (Fin r) ℝ) (D D_inv E : Matrix (Fin r) (Fin r) ℝ)
    (hD1 : D * D_inv = 1) (hD2 : D_inv * D = 1) :
    Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 (topCol (-(D_inv.transpose * C.transpose)))
      (Matrix.fromBlocks D_inv.transpose (-(1 / 2 : ℝ) • (D_inv.transpose * E)) (0 : Matrix (Fin r) (Fin r) ℝ) 1) *
    Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 (topCol C.transpose)
      (Matrix.fromBlocks D.transpose ((1 / 2 : ℝ) • E) (0 : Matrix (Fin r) (Fin r) ℝ) 1) = 1 ∧
    Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 (topCol C.transpose)
      (Matrix.fromBlocks D.transpose ((1 / 2 : ℝ) • E) (0 : Matrix (Fin r) (Fin r) ℝ) 1) *
    Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 (topCol (-(D_inv.transpose * C.transpose)))
      (Matrix.fromBlocks D_inv.transpose (-(1 / 2 : ℝ) • (D_inv.transpose * E)) (0 : Matrix (Fin r) (Fin r) ℝ) 1) = 1 := by
  have hDt2 : D.transpose * D_inv.transpose = 1 := by
    rw [← Matrix.transpose_mul, hD2, Matrix.transpose_one]
  obtain ⟨h1, h2⟩ := Linv D D_inv E hD1 hD2
  constructor
  · rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, h1, fromBlocks_mul_topCol_zero]
    simp only [Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [topCol_add, neg_add_cancel, topCol_zero]
  · rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, h2, fromBlocks_mul_topCol_zero]
    simp only [Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [topCol_add, Matrix.mul_neg, ← Matrix.mul_assoc, hDt2, Matrix.one_mul, add_neg_cancel,
      topCol_zero]

private lemma PM {m r : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin m) (Fin r) ℝ)
    (D D_inv E : Matrix (Fin r) (Fin r) ℝ) (hE : E.transpose = E)
    (hD2 : D_inv * D = 1) :
    (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 (topCol (-(D_inv.transpose * C.transpose)))
      (Matrix.fromBlocks D_inv.transpose (-(1 / 2 : ℝ) • (D_inv.transpose * E)) (0 : Matrix (Fin r) (Fin r) ℝ) 1)).transpose
      * coisotropicBlockMatrix A C D E *
    Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 (topCol (-(D_inv.transpose * C.transpose)))
      (Matrix.fromBlocks D_inv.transpose (-(1 / 2 : ℝ) • (D_inv.transpose * E)) (0 : Matrix (Fin r) (Fin r) ℝ) 1)
    = hyperbolicSplitMatrix A := by
  have hDt2 : D.transpose * D_inv.transpose = 1 := by
    rw [← Matrix.transpose_mul, hD2, Matrix.transpose_one]
  rw [Matrix.mul_assoc]
  have hMP : coisotropicBlockMatrix A C D E *
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 (topCol (-(D_inv.transpose * C.transpose)))
      (Matrix.fromBlocks D_inv.transpose (-(1 / 2 : ℝ) • (D_inv.transpose * E)) (0 : Matrix (Fin r) (Fin r) ℝ) 1)
      = Matrix.fromBlocks A (rightBlock C) 0 (Matrix.fromBlocks 0 D 1 ((1 / 2 : ℝ) • E)) := by
    unfold coisotropicBlockMatrix
    rw [Matrix.fromBlocks_multiply, rightBlock_mul_topCol, rightBlock_mul_fromBlocks_bot_zero_one,
      fromBlocks_mul_topCol, rightBlock_transpose]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add]
    rw [botCol_add, Matrix.mul_neg, ← Matrix.mul_assoc, hDt2, Matrix.one_mul, add_neg_cancel,
      botCol_zero, Matrix.fromBlocks_multiply]
    congr 2
    · simp
    · simp
    · simp [hDt2]
    · rw [Matrix.mul_smul, ← Matrix.mul_assoc, hDt2]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_mul,
        Matrix.mul_one, smul_eq_mul]
      ring
  rw [hMP, Matrix.fromBlocks_transpose, Matrix.fromBlocks_transpose, topCol_transpose,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.one_mul, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add, Matrix.transpose_transpose,
    leftBlock_mul_fromBlocks_zero_one]
  rw [rightBlock_add, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, Matrix.neg_mul, Matrix.mul_assoc, hD2, Matrix.mul_one,
    add_neg_cancel, rightBlock_zero, Matrix.fromBlocks_multiply]
  unfold hyperbolicSplitMatrix
  congr 2
  · simp
  · simp [hD2]
  · simp
  · rw [Matrix.transpose_smul, Matrix.transpose_mul, hE, Matrix.smul_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc, hD2]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_mul, Matrix.zero_apply,
      Matrix.mul_one, smul_eq_mul]
    ring

private lemma Rlem (r : ℕ) :
    let R : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ := Matrix.fromBlocks 1 1 1 (-1)
    R * ((1 / 2 : ℝ) • R) = 1 ∧ ((1 / 2 : ℝ) • R) * R = 1 ∧
    R.transpose * Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) ℝ) 1 1 0 * R =
      Matrix.fromBlocks (2 • (1 : Matrix (Fin r) (Fin r) ℝ)) 0 0
        (-(2 • (1 : Matrix (Fin r) (Fin r) ℝ))) := by
  intro R
  have hRR : R * R = (2 : ℝ) • 1 := by
    simp only [R]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
    congr 1 <;> simp [two_smul]
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mul_smul, hRR, smul_smul]; norm_num
  · rw [Matrix.smul_mul, hRR, smul_smul]; norm_num
  · simp only [R]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1 <;> simp [two_smul]

private lemma part1 {m r : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin r) ℝ)
    (D D_inv : Matrix (Fin r) (Fin r) ℝ)
    (E : Matrix (Fin r) (Fin r) ℝ)
    (hE : E.transpose = E)
    (hD1 : D * D_inv = 1) (hD2 : D_inv * D = 1) :
    (∃ P P_inv : Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ,
      P * P_inv = 1 ∧ P_inv * P = 1 ∧
      P.transpose * coisotropicBlockMatrix A C D E * P = hyperbolicSplitMatrix A) ∧
    (∃ Q Q_inv : Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ,
      Q * Q_inv = 1 ∧ Q_inv * Q = 1 ∧
      Q.transpose * coisotropicBlockMatrix A C D E * Q = signedDiagSplitMatrix A) := by
  obtain ⟨hPP, hPiP⟩ := Pinv C D D_inv E hD1 hD2
  have hPM := PM A C D D_inv E hE hD2
  set P := Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0
    (topCol (-(D_inv.transpose * C.transpose)))
    (Matrix.fromBlocks D_inv.transpose (-(1 / 2 : ℝ) • (D_inv.transpose * E))
      (0 : Matrix (Fin r) (Fin r) ℝ) 1) with hP
  set P_inv := Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 (topCol C.transpose)
      (Matrix.fromBlocks D.transpose ((1 / 2 : ℝ) • E) (0 : Matrix (Fin r) (Fin r) ℝ) 1) with hPi
  refine ⟨⟨P, P_inv, hPP, hPiP, hPM⟩, ?_⟩
  obtain ⟨hRR, hRiR, hRHR⟩ := Rlem r
  set R : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ := Matrix.fromBlocks 1 1 1 (-1) with hR
  let S : Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ :=
    Matrix.fromBlocks 1 0 0 R
  let S_inv : Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ :=
    Matrix.fromBlocks 1 0 0 ((1 / 2 : ℝ) • R)
  have hSS : S * S_inv = 1 := by
    simp only [S, S_inv]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, hRR]
    simp
  have hSiS : S_inv * S = 1 := by
    simp only [S, S_inv]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, hRiR]
    simp
  refine ⟨P * S, S_inv * P_inv, ?_, ?_, ?_⟩
  · calc
      (P * S) * (S_inv * P_inv) = P * (S * S_inv) * P_inv := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSS, Matrix.mul_one, hPP]
  · calc
      (S_inv * P_inv) * (P * S) = S_inv * (P_inv * P) * S := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hPiP, Matrix.mul_one, hSiS]
  · calc
      (P * S).transpose * coisotropicBlockMatrix A C D E * (P * S)
        = S.transpose * (P.transpose * coisotropicBlockMatrix A C D E * P) * S := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = S.transpose * hyperbolicSplitMatrix A * S := by rw [hPM]
      _ = signedDiagSplitMatrix A := by
          simp only [S, hyperbolicSplitMatrix, signedDiagSplitMatrix]
          rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
          simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.mul_zero,
            Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, hRHR]

private lemma part2 (r : ℕ) (v : Fin r ⊕ Fin r → ℝ)
    (hv : (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) ℝ) (1 : Matrix (Fin r) (Fin r) ℝ)
      (1 : Matrix (Fin r) (Fin r) ℝ) 0).mulVec v = 0) : v = 0 := by
  let H : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ := Matrix.fromBlocks 0 1 1 0
  have hH : H * H = 1 := by
    dsimp [H]
    rw [Matrix.fromBlocks_multiply]
    simp [← Matrix.fromBlocks_one]
  calc
    v = (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ).mulVec v := (Matrix.one_mulVec v).symm
    _ = (H * H).mulVec v := by rw [hH]
    _ = H.mulVec (H.mulVec v) := (Matrix.mulVec_mulVec v H H).symm
    _ = H.mulVec 0 := by rw [hv]
    _ = 0 := Matrix.mulVec_zero H

private lemma stdSympForm_antisymm (n : ℕ) (u v : Fin n → ℝ × ℝ) :
    stdSympForm n u v = -stdSympForm n v u := by
  simp only [stdSympForm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma part3 (n : ℕ) (A B C : Set (Fin n → ℝ × ℝ))
    (hA : IsSympIsotropic A) (hB : IsSympIsotropic B) (hC : IsSympIsotropic C)
    (t₁ : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) (ht₁ : t₁ ∈ wallTripleSpace A B C)
    (t₂ : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) (ht₂ : t₂ ∈ wallTripleSpace A B C) :
    wallForm n t₁ t₂ = wallForm n t₂ t₁ ∧
    stdSympForm n t₁.1 t₂.2.1 = stdSympForm n t₁.2.1 t₂.2.2 ∧
    stdSympForm n t₁.2.1 t₂.2.2 = stdSympForm n t₁.2.2 t₂.1 ∧
    wallForm n (t₁.2.1, t₁.1, t₁.2.2) (t₂.2.1, t₂.1, t₂.2.2) = -wallForm n t₁ t₂ := by
  rcases t₁ with ⟨a₁, b₁, c₁⟩
  rcases t₂ with ⟨a₂, b₂, c₂⟩
  rcases ht₁ with ⟨ha₁, hb₁, hc₁, hsum₁⟩
  rcases ht₂ with ⟨ha₂, hb₂, hc₂, hsum₂⟩
  have hωa : stdSympForm n a₁ a₂ = 0 := hA a₁ ha₁ a₂ ha₂
  have hωb : stdSympForm n b₁ b₂ = 0 := hB b₁ hb₁ b₂ hb₂
  have hωc : stdSympForm n c₁ c₂ = 0 := hC c₁ hc₁ c₂ hc₂
  have hsymm : stdSympForm n a₁ b₂ = stdSympForm n a₂ b₁ := by
    have hdiff : stdSympForm n a₁ b₂ - stdSympForm n a₂ b₁ +
        stdSympForm n a₁ a₂ + stdSympForm n b₁ b₂ - stdSympForm n c₁ c₂ = 0 := by
      simp only [stdSympForm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      obtain ⟨hx₁, hy₁⟩ := hsum₁ i
      obtain ⟨hx₂, hy₂⟩ := hsum₂ i
      have hc1x : (c₁ i).1 = -(a₁ i).1 - (b₁ i).1 := by linarith
      have hc1y : (c₁ i).2 = -(a₁ i).2 - (b₁ i).2 := by linarith
      have hc2x : (c₂ i).1 = -(a₂ i).1 - (b₂ i).1 := by linarith
      have hc2y : (c₂ i).2 = -(a₂ i).2 - (b₂ i).2 := by linarith
      rw [hc1x, hc1y, hc2x, hc2y]
      ring
    linarith
  have hcyc1 : stdSympForm n a₁ b₂ = stdSympForm n b₁ c₂ := by
    have hdiff : stdSympForm n a₁ b₂ - stdSympForm n b₁ c₂ +
        stdSympForm n a₁ a₂ - stdSympForm n c₁ c₂ = 0 := by
      simp only [stdSympForm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      obtain ⟨hx₁, hy₁⟩ := hsum₁ i
      obtain ⟨hx₂, hy₂⟩ := hsum₂ i
      have hb1x : (b₁ i).1 = -(a₁ i).1 - (c₁ i).1 := by linarith
      have hb1y : (b₁ i).2 = -(a₁ i).2 - (c₁ i).2 := by linarith
      have hb2x : (b₂ i).1 = -(a₂ i).1 - (c₂ i).1 := by linarith
      have hb2y : (b₂ i).2 = -(a₂ i).2 - (c₂ i).2 := by linarith
      rw [hb1x, hb1y, hb2x, hb2y]
      ring
    linarith
  have hcyc2 : stdSympForm n b₁ c₂ = stdSympForm n c₁ a₂ := by
    have hdiff : stdSympForm n b₁ c₂ - stdSympForm n c₁ a₂ +
        stdSympForm n b₁ b₂ - stdSympForm n a₁ a₂ = 0 := by
      simp only [stdSympForm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      obtain ⟨hx₁, hy₁⟩ := hsum₁ i
      obtain ⟨hx₂, hy₂⟩ := hsum₂ i
      have hc1x : (c₁ i).1 = -(a₁ i).1 - (b₁ i).1 := by linarith
      have hc1y : (c₁ i).2 = -(a₁ i).2 - (b₁ i).2 := by linarith
      have hc2x : (c₂ i).1 = -(a₂ i).1 - (b₂ i).1 := by linarith
      have hc2y : (c₂ i).2 = -(a₂ i).2 - (b₂ i).2 := by linarith
      rw [hc1x, hc1y, hc2x, hc2y]
      ring
    linarith
  have hswap : wallForm n (b₁, a₁, c₁) (b₂, a₂, c₂) = -wallForm n (a₁, b₁, c₁) (a₂, b₂, c₂) := by
    dsimp [wallForm]
    rw [stdSympForm_antisymm n b₁ a₂, hsymm]
  exact ⟨hsymm, hcyc1, hcyc2, hswap⟩

private lemma part4 :
    let A : Set (Fin 1 → ℝ × ℝ) := {u | (u 0).2 = 0}
    let B : Set (Fin 1 → ℝ × ℝ) := {u | (u 0).1 = 0}
    let C : Set (Fin 1 → ℝ × ℝ) := {u | (u 0).1 = (u 0).2}
    IsSympIsotropic A ∧ IsSympIsotropic B ∧ IsSympIsotropic C ∧
    (∃ t ∈ wallTripleSpace A B C, wallForm 1 t t = 1) ∧
    (∀ t ∈ wallTripleSpace A B C, (t.2.2 0).1 ≠ 0 → 0 < wallForm 1 t t) ∧
    (∀ t ∈ wallTripleSpace B A C, (t.2.2 0).1 ≠ 0 → wallForm 1 t t < 0) := by
  intro A B C
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv
    simp only [stdSympForm, Fin.sum_univ_one]
    have hu0 : (u 0).2 = 0 := hu
    have hv0 : (v 0).2 = 0 := hv
    rw [hu0, hv0]
    ring
  · intro u hu v hv
    simp only [stdSympForm, Fin.sum_univ_one]
    have hu0 : (u 0).1 = 0 := hu
    have hv0 : (v 0).1 = 0 := hv
    rw [hu0, hv0]
    ring
  · intro u hu v hv
    simp only [stdSympForm, Fin.sum_univ_one]
    have hu0 : (u 0).1 = (u 0).2 := hu
    have hv0 : (v 0).1 = (v 0).2 := hv
    rw [hu0, hv0]
    ring
  · refine ⟨(fun _ => (1, 0), fun _ => (0, 1), fun _ => (-1, -1)), ?_, ?_⟩
    · refine ⟨rfl, rfl, rfl, ?_⟩
      intro i
      fin_cases i
      norm_num
    · simp [wallForm, stdSympForm]
  · intro ⟨a, b, c⟩ ht hc0
    rcases ht with ⟨ha, hb, hc, hsum⟩
    have ha0 : (a 0).2 = 0 := ha
    have hb0 : (b 0).1 = 0 := hb
    have hc_eq : (c 0).1 = (c 0).2 := hc
    obtain ⟨hx, hy⟩ := hsum 0
    have ha1 : (a 0).1 = -(c 0).1 := by linarith
    have hb2 : (b 0).2 = -(c 0).1 := by linarith
    have hwf : wallForm 1 (a, b, c) (a, b, c) = (c 0).1 * (c 0).1 := by
      simp only [wallForm, stdSympForm, Fin.sum_univ_one]
      rw [ha0, hb0, ha1, hb2]
      ring
    rw [hwf]
    exact mul_self_pos.mpr hc0
  · intro ⟨b, a, c⟩ ht hc0
    rcases ht with ⟨hb, ha, hc, hsum⟩
    have hb0 : (b 0).1 = 0 := hb
    have ha0 : (a 0).2 = 0 := ha
    have hc_eq : (c 0).1 = (c 0).2 := hc
    obtain ⟨hx, hy⟩ := hsum 0
    have ha1 : (a 0).1 = -(c 0).1 := by linarith
    have hb2 : (b 0).2 = -(c 0).1 := by linarith
    have hwf : wallForm 1 (b, a, c) (b, a, c) = -((c 0).1 * (c 0).1) := by
      simp only [wallForm, stdSympForm, Fin.sum_univ_one]
      rw [hb0, ha0, ha1, hb2]
      ring
    rw [hwf]
    exact neg_lt_zero.mpr (mul_self_pos.mpr hc0)

end OMA.S_mo_335021_Proof

theorem OMA.solution : type_of% @OMA.S_mo_335021.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m r A C D D_inv E _ hE hD1 hD2
    exact OMA.S_mo_335021_Proof.part1 A C D D_inv E hE hD1 hD2
  · exact OMA.S_mo_335021_Proof.part2
  · exact OMA.S_mo_335021_Proof.part3
  · exact OMA.S_mo_335021_Proof.part4
