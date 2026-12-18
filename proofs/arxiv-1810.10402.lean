import OMAStatements.S_arxiv_1810_10402

open OMA.S_arxiv_1810_10402

namespace OMA.P_arxiv_1810_10402

open Polynomial Matrix

lemma trace_const {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (constantMatrix M).trace = Polynomial.C M.trace := by
  simp [constantMatrix, Matrix.trace, RingHom.mapMatrix_apply, map_sum]

lemma key {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    ((constantMatrix M + (Polynomial.X : Polynomial ℂ) • constantMatrix N).trace).coeff 1
      = N.trace := by
  rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, trace_const, trace_const]
  simp [Polynomial.coeff_C]

lemma cm_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    constantMatrix (M * N) = constantMatrix M * constantMatrix N := by
  simp [constantMatrix, map_mul]

lemma cm_sub {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    constantMatrix (M - N) = constantMatrix M - constantMatrix N := by
  simp [constantMatrix, map_sub]

lemma e1 {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    (tracePotential (constantMatrix A + (Polynomial.X : Polynomial ℂ) • constantMatrix D)
      (constantMatrix B) (constantMatrix C)).coeff 1 = (D * (B * C - C * B)).trace := by
  rw [← key (A * (B * C - C * B)) (D * (B * C - C * B))]
  unfold tracePotential
  congr 2
  simp only [cm_mul, cm_sub, add_mul, smul_mul_assoc]

lemma e2 {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    (tracePotential (constantMatrix A)
      (constantMatrix B + (Polynomial.X : Polynomial ℂ) • constantMatrix D)
      (constantMatrix C)).coeff 1 = (A * (D * C - C * D)).trace := by
  rw [← key (A * (B * C - C * B)) (A * (D * C - C * D))]
  unfold tracePotential
  congr 2
  simp only [cm_mul, cm_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_sub, smul_sub]
  abel

lemma e3 {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    (tracePotential (constantMatrix A) (constantMatrix B)
      (constantMatrix C + (Polynomial.X : Polynomial ℂ) • constantMatrix D)).coeff 1
      = (A * (B * D - D * B)).trace := by
  rw [← key (A * (B * C - C * B)) (A * (B * D - D * B))]
  unfold tracePotential
  congr 2
  simp only [cm_mul, cm_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_sub, smul_sub]
  abel

lemma nondeg {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) :
    (∀ D : Matrix (Fin n) (Fin n) ℂ, (D * K).trace = 0) ↔ K = 0 := by
  constructor
  · intro h
    ext i j
    have := h (Matrix.single j i 1)
    rw [Matrix.trace_single_mul] at this
    simpa using this
  · rintro rfl D
    simp

lemma r2 {n : ℕ} (A C D : Matrix (Fin n) (Fin n) ℂ) :
    (A * (D * C - C * D)).trace = (D * (C * A - A * C)).trace := by
  have h1 : (A * (D * C)).trace = (D * (C * A)).trace := by
    rw [Matrix.trace_mul_comm A, Matrix.mul_assoc]
  have h2 : (A * (C * D)).trace = (D * (A * C)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, h1, h2]

lemma r3 {n : ℕ} (A B D : Matrix (Fin n) (Fin n) ℂ) :
    (A * (B * D - D * B)).trace = (D * (A * B - B * A)).trace := by
  have h1 : (A * (B * D)).trace = (D * (A * B)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  have h2 : (A * (D * B)).trace = (D * (B * A)).trace := by
    rw [Matrix.trace_mul_comm A, Matrix.mul_assoc]
  rw [mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, h1, h2]

end OMA.P_arxiv_1810_10402

open OMA.P_arxiv_1810_10402 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_10402.main := by
  intro n A B C
  have h1 : (∀ D : Matrix (Fin n) (Fin n) ℂ, (D * (B * C - C * B)).trace = 0) ↔ Commute B C := by
    rw [nondeg, sub_eq_zero]; rfl
  have h2 : (∀ D : Matrix (Fin n) (Fin n) ℂ, (D * (C * A - A * C)).trace = 0) ↔ Commute A C := by
    rw [nondeg, sub_eq_zero, eq_comm]; rfl
  have h3 : (∀ D : Matrix (Fin n) (Fin n) ℂ, (D * (A * B - B * A)).trace = 0) ↔ Commute A B := by
    rw [nondeg, sub_eq_zero]; rfl
  rw [← h1, ← h2, ← h3]
  unfold IsCritical
  simp only [e1, e2, e3, r2, r3]
  constructor
  · intro h
    exact ⟨fun D => (h D).2.2, fun D => (h D).1, fun D => (h D).2.1⟩
  · rintro ⟨ha, hb, hc⟩ D
    exact ⟨hb D, hc D, ha D⟩
