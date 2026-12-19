import OMAStatements.S_mo_384647

/-! Proof strategy follows the MathOverflow answer by Dave Benson,
https://mathoverflow.net/a/492755 (CC BY-SA 4.0), made fully elementary. -/

open Matrix
open scoped Kronecker ComplexOrder

namespace OMA.S_mo_384647

abbrev K8 := Fin 4 × Fin 2
abbrev M8 := Matrix K8 K8 ℂ

def cj {n : Type*} (A : Matrix n n ℂ) : Matrix n n ℂ := A.map star

def bd (P Q : M8) : Matrix Idx Idx ℂ := fun a b =>
  if a.1 = b.1 then (if a.1 = 0 then P a.2 b.2 else Q a.2 b.2) else 0

def blk (U : Matrix Idx Idx ℂ) (s t : Fin 2) : M8 := fun x y => U (s, x) (t, y)

lemma rho_eq (A : Matrix (Fin 4) (Fin 4) ℂ) (B C : Matrix (Fin 2) (Fin 2) ℂ) :
    rhoMat A B C = bd (A ⊗ₖ B) (cj A ⊗ₖ C) := by
  ext ⟨s, i, j⟩ ⟨s', i', j'⟩
  simp [rhoMat, bd, cj, kroneckerMap_apply]

lemma ext_blk {U V : Matrix Idx Idx ℂ} (h : ∀ s t, blk U s t = blk V s t) : U = V := by
  ext ⟨s, x⟩ ⟨t, y⟩
  exact congrFun (congrFun (h s t) x) y

lemma blk_mul (U V : Matrix Idx Idx ℂ) (s t : Fin 2) :
    blk (U * V) s t = blk U s 0 * blk V 0 t + blk U s 1 * blk V 1 t := by
  ext x y
  simp only [blk, Matrix.mul_apply, Matrix.add_apply, Fintype.sum_prod_type (f := fun (p : Fin 2 × K8) => U (s, x) p * V p (t, y)), Fin.sum_univ_two]

lemma blk_bd (P Q : M8) (s t : Fin 2) :
    blk (bd P Q) s t = if s = t then (if s = 0 then P else Q) else 0 := by
  ext x y
  fin_cases s <;> fin_cases t <;> simp [blk, bd]

lemma blk_one (s t : Fin 2) : blk (1 : Matrix Idx Idx ℂ) s t = if s = t then 1 else 0 := by
  ext x y
  fin_cases s <;> fin_cases t <;> simp [blk, Matrix.one_apply]

lemma blk_swap (s t : Fin 2) : blk swapMat s t = if s = t then 0 else 1 := by
  ext x y
  fin_cases s <;> fin_cases t <;> simp [blk, swapMat, Matrix.one_apply, Prod.ext_iff]

lemma blk_star (U : Matrix Idx Idx ℂ) (s t : Fin 2) : blk (star U) s t = star (blk U t s) := by
  ext x y
  simp [blk]

lemma blk_neg (U : Matrix Idx Idx ℂ) (s t : Fin 2) : blk (-U) s t = - blk U s t := by
  ext x y
  simp [blk]

lemma bd_mul (P Q P' Q' : M8) : bd P Q * bd P' Q' = bd (P * P') (Q * Q') := by
  apply ext_blk; intro s t
  fin_cases s <;> fin_cases t <;> simp [blk_mul, blk_bd]

lemma bd_one : bd 1 1 = 1 := by
  apply ext_blk; intro s t
  fin_cases s <;> fin_cases t <;> simp [blk_one, blk_bd]

lemma bd_star (P Q : M8) : star (bd P Q) = bd (star P) (star Q) := by
  apply ext_blk; intro s t
  fin_cases s <;> fin_cases t <;> simp [blk_star, blk_bd]

lemma bd_inj {P Q P' Q' : M8} (h : bd P Q = bd P' Q') : P = P' ∧ Q = Q' := by
  have h0 := congrArg (fun U => blk U 0 0) h
  have h1 := congrArg (fun U => blk U 1 1) h
  simp [blk_bd] at h0 h1
  exact ⟨h0, h1⟩

lemma blockScalar_eq (z₁ z₂ : ℂ) : blockScalar z₁ z₂ = bd (z₁ • 1) (z₂ • 1) := by
  ext ⟨s, i, j⟩ ⟨s', i', j'⟩
  fin_cases s <;> fin_cases s' <;> simp [blockScalar, bd, Matrix.one_apply, Prod.ext_iff]

lemma offdiag_zero {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) (e : n → ℂ)
    (h : X * diagonal e = diagonal e * X) (i j : n) (hij : e i ≠ e j) : X i j = 0 := by
  have := congrFun (congrFun h i) j
  simp only [mul_diagonal, diagonal_mul] at this
  have h2 : X i j * (e j - e i) = 0 := by linear_combination this
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact h3
  · exact absurd (sub_eq_zero.1 h3).symm hij

def B1 : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![Complex.I, -Complex.I]
def B2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

lemma B1_mem : B1 ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [B1, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [B1, det_diagonal, Fin.prod_univ_two]

lemma B2_mem : B2 ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [B2, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [B2, det_fin_two]

lemma comm2 (X : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ B ∈ specialUnitaryGroup (Fin 2) ℂ, X * B = B * X) : X = X 0 0 • 1 := by
  have h1 := h B1 B1_mem
  have h2 := h B2 B2_mem
  have hI : Complex.I ≠ -Complex.I := by
    intro h; have := congrArg Complex.im h; simp at this; norm_num at this
  have z01 : X 0 1 = 0 := offdiag_zero X _ h1 0 1 (by simpa using hI)
  have z10 : X 1 0 = 0 := offdiag_zero X _ h1 1 0 (by simpa using hI.symm)
  have e := congrFun (congrFun h2 0) 1
  simp [B2, Matrix.mul_apply, Fin.sum_univ_two, z01] at e
  ext i j; fin_cases i <;> fin_cases j <;> simp [z01, z10, e]

def T1 : Matrix (Fin 4) (Fin 4) ℂ := diagonal ![Complex.I, -Complex.I, 1, 1]
def T2 : Matrix (Fin 4) (Fin 4) ℂ := diagonal ![Complex.I, 1, -Complex.I, 1]
def T3 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 0; 0, 0, 0, 1]
def T4 : Matrix (Fin 4) (Fin 4) ℂ := !![1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 1, 0, 0]

lemma T1_mem : T1 ∈ specialUnitaryGroup (Fin 4) ℂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [T1, Matrix.mul_apply, Fin.sum_univ_four]
  · simp [T1, det_diagonal, Fin.prod_univ_four]

lemma T2_mem : T2 ∈ specialUnitaryGroup (Fin 4) ℂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [T2, Matrix.mul_apply, Fin.sum_univ_four]
  · simp [T2, det_diagonal, Fin.prod_univ_four]

lemma T3_mem : T3 ∈ specialUnitaryGroup (Fin 4) ℂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [T3, Matrix.mul_apply, Fin.sum_univ_four]
  · simp [T3, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

lemma T4_mem : T4 ∈ specialUnitaryGroup (Fin 4) ℂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [T4, Matrix.mul_apply, Fin.sum_univ_four]
  · simp [T4, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

lemma comm4sq (X : Matrix (Fin 4) (Fin 4) ℂ)
    (h : ∀ T ∈ specialUnitaryGroup (Fin 4) ℂ, X * (T * T) = (T * T) * X) : X = X 0 0 • 1 := by
  have h1 := h T1 T1_mem
  have h2 := h T2 T2_mem
  have h3 := h T3 T3_mem
  have h4 := h T4 T4_mem
  simp only [T1, T2, diagonal_mul_diagonal] at h1 h2
  have hI : Complex.I * Complex.I ≠ 1 := by simp; norm_num
  have hI' : (1:ℂ) ≠ Complex.I * Complex.I := fun h => hI h.symm
  have Z : ∀ i j, i ≠ j → X i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact offdiag_zero X _ h1 _ _ (by simpa using hI)
      | exact offdiag_zero X _ h1 _ _ (by simpa using hI')
      | exact offdiag_zero X _ h2 _ _ (by simpa using hI)
      | exact offdiag_zero X _ h2 _ _ (by simpa using hI')
  have e3 := congrFun (congrFun h3 0) 2
  have e3' := congrFun (congrFun h3 1) 0
  have e4 := congrFun (congrFun h4 1) 3
  simp [T3, T4, Matrix.mul_apply, Fin.sum_univ_four, Z] at e3 e3' e4
  ext i j
  by_cases hij : i = j
  · subst hij
    fin_cases i
    · simp
    · simp [e3']
    · simp [e3]
    · simp; rw [← e4, e3']
  · rw [Z i j hij]; simp [hij]

def sb (X : M8) (i k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ := fun j j' => X (i, j) (k, j')

lemma sb_mul (X Y : M8) (i k : Fin 4) : sb (X * Y) i k = ∑ l, sb X i l * sb Y l k := by
  ext j j'
  simp only [sb, Matrix.mul_apply, Matrix.sum_apply,
    Fintype.sum_prod_type (f := fun (p : K8) => X (i, j) p * Y p (k, j'))]

lemma sb_kron (x : Matrix (Fin 4) (Fin 4) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ) (i k : Fin 4) :
    sb (x ⊗ₖ N) i k = x i k • N := by
  ext j j'; simp [sb, kroneckerMap_apply]

lemma sb_star (X : M8) (i k : Fin 4) : sb (star X) i k = star (sb X k i) := by
  ext j j'; simp [sb]

lemma eq_of_sb {X Y : M8} (h : ∀ i k, sb X i k = sb Y i k) : X = Y := by
  ext ⟨i, j⟩ ⟨k, j'⟩
  exact congrFun (congrFun (h i k) j) j'

lemma sb_mul_IB (X : M8) (B : Matrix (Fin 2) (Fin 2) ℂ) (i k : Fin 4) :
    sb (X * ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ B)) i k = sb X i k * B := by
  rw [sb_mul]; simp [sb_kron, Matrix.one_apply]

lemma sb_IB_mul (X : M8) (B : Matrix (Fin 2) (Fin 2) ℂ) (i k : Fin 4) :
    sb (((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ B) * X) i k = B * sb X i k := by
  rw [sb_mul]; simp [sb_kron, Matrix.one_apply]

lemma comm_IB (X : M8)
    (h : ∀ B ∈ specialUnitaryGroup (Fin 2) ℂ,
      X * ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ B) = ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ B) * X) :
    X = (Matrix.of fun i k => X (i, 0) (k, 0)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  apply eq_of_sb; intro i k
  rw [sb_kron, Matrix.of_apply]
  have := comm2 (sb X i k) (fun B hB => by
    have := congrArg (fun Y => sb Y i k) (h B hB)
    simpa [sb_mul_IB, sb_IB_mul] using this)
  exact this

lemma kron_one_inj {x y : Matrix (Fin 4) (Fin 4) ℂ}
    (h : x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) = y ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) : x = y := by
  ext i k
  have := congrFun (congrFun h (i, 0)) (k, 0)
  simpa [kroneckerMap_apply] using this

lemma one_kron_inj {N M : Matrix (Fin 2) (Fin 2) ℂ}
    (h : (1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ N = (1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ M) : N = M := by
  ext j j'
  have := congrFun (congrFun h (0, j)) (0, j')
  simpa [kroneckerMap_apply] using this

lemma kron_eq_one {x : Matrix (Fin 4) (Fin 4) ℂ} {N : Matrix (Fin 2) (Fin 2) ℂ}
    (h : x ⊗ₖ N = 1) : ∃ c d : ℂ, x = c • 1 ∧ N = d • 1 ∧ c * d = 1 := by
  have hs : ∀ i k, x i k • N = if i = k then 1 else 0 := by
    intro i k
    have := congrArg (fun Y => sb Y i k) h
    simp only [sb_kron] at this
    rw [this]; ext j j'
    by_cases hik : i = k <;> simp [sb, Matrix.one_apply, hik]
  have h00 := hs 0 0
  simp only [if_true] at h00
  have hx0 : x 0 0 ≠ 0 := by
    intro h0; rw [h0, zero_smul] at h00; exact zero_ne_one h00
  have hN : N = (x 0 0)⁻¹ • 1 := by
    rw [← h00, smul_smul, inv_mul_cancel₀ hx0, one_smul]
  refine ⟨x 0 0, (x 0 0)⁻¹, ?_, hN, mul_inv_cancel₀ hx0⟩
  ext i k
  have := congrFun (congrFun (hs i k) 0) 0
  rw [hN] at this
  by_cases hik : i = k
  · subst hik; simp at this; simp
    field_simp at this; linear_combination this
  · simp [hik] at this; simp [hik]; tauto

lemma kron_one_eq {X Y : Matrix (Fin 4) (Fin 4) ℂ} {Z : Matrix (Fin 2) (Fin 2) ℂ} (hY : Y ≠ 0)
    (h : X ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) = Y ⊗ₖ Z) : ∃ b : ℂ, Z = b • 1 ∧ X = b • Y := by
  obtain ⟨i, k, hik⟩ : ∃ i k, Y i k ≠ 0 := by
    by_contra! hc; exact hY (by ext i k; exact hc i k)
  have hs := congrArg (fun W => sb W i k) h
  simp only [sb_kron] at hs
  have hZ : Z = (X i k / Y i k) • 1 := by
    rw [div_eq_inv_mul, ← smul_smul, hs, smul_smul, inv_mul_cancel₀ hik, one_smul]
  refine ⟨X i k / Y i k, hZ, ?_⟩
  apply kron_one_inj
  rw [h, hZ, kronecker_smul, smul_kronecker]

lemma comm_scalar_of (P : M8) (hP : star P * P = 1)
    (h : ∀ B ∈ specialUnitaryGroup (Fin 2) ℂ, ∃ B'' : Matrix (Fin 2) (Fin 2) ℂ,
      P * ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ B) = ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ B'') * P)
    (i k i' k' : Fin 4) :
    star (sb P i k) * sb P i' k' = (star (sb P i k) * sb P i' k') 0 0 • 1 := by
  have hP' : P * star P = 1 := mul_eq_one_comm.1 hP
  apply comm2
  intro B hB
  obtain ⟨B'', hB''⟩ := h B hB
  have h2 : star P * ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ B'') =
      ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ B) * star P := by
    calc star P * ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ B'')
        = star P * (((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ B'') * P) * star P := by
          simp only [Matrix.mul_assoc, hP', Matrix.mul_one]
      _ = star P * (P * ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ B)) * star P := by rw [hB'']
      _ = ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ B) * star P := by
          rw [← Matrix.mul_assoc, hP, Matrix.one_mul]
  have e1 := congrArg (fun Y => sb Y k i) h2
  have e2 := congrArg (fun Y => sb Y i' k') hB''
  simp only [sb_mul_IB, sb_IB_mul, sb_star] at e1 e2
  rw [Matrix.mul_assoc, e2, ← Matrix.mul_assoc, e1, Matrix.mul_assoc]

lemma tensor_form (P : M8) (hP : star P * P = 1)
    (h : ∀ B ∈ specialUnitaryGroup (Fin 2) ℂ, ∃ B'' : Matrix (Fin 2) (Fin 2) ℂ,
      P * ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ B) = ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ B'') * P) :
    ∃ (x : Matrix (Fin 4) (Fin 4) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ), P = x ⊗ₖ N := by
  obtain ⟨i0, k0, hN0⟩ : ∃ i k, sb P i k ≠ 0 := by
    by_contra! hc
    have : P = 0 := eq_of_sb (fun i k => by rw [hc i k]; ext; simp [sb])
    rw [this, Matrix.mul_zero] at hP
    exact zero_ne_one hP
  set N := sb P i0 k0 with hNdef
  set t := (star N * N) 0 0 with ht
  have hNN : star N * N = t • 1 := comm_scalar_of P hP h i0 k0 i0 k0
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hNN
    exact hN0 (Matrix.conjTranspose_mul_self_eq_zero.1 hNN)
  have hNN' : N * star N = t • 1 := by
    have : (t⁻¹ • star N) * N = 1 := by
      rw [Matrix.smul_mul, hNN, smul_smul, inv_mul_cancel₀ ht0, one_smul]
    have := mul_eq_one_comm.1 this
    rw [Matrix.mul_smul] at this
    calc N * star N = t • (t⁻¹ • (N * star N)) := by rw [smul_smul, mul_inv_cancel₀ ht0, one_smul]
      _ = t • 1 := by rw [this]
  refine ⟨Matrix.of fun i k => (star N * sb P i k) 0 0 / t, N, ?_⟩
  apply eq_of_sb; intro i k
  rw [sb_kron, Matrix.of_apply]
  have hc := comm_scalar_of P hP h i0 k0 i k
  rw [← hNdef] at hc
  have : t • sb P i k = (star N * sb P i k) 0 0 • N := by
    calc t • sb P i k = (N * star N) * sb P i k := by rw [hNN', Matrix.smul_mul, Matrix.one_mul]
      _ = N * (star N * sb P i k) := by rw [Matrix.mul_assoc]
      _ = _ := by nth_rewrite 1 [hc]; rw [Matrix.mul_smul, Matrix.mul_one]
  rw [div_eq_inv_mul, ← smul_smul, ← this, smul_smul, inv_mul_cancel₀ ht0, one_smul]

lemma cj_mul {n : Type*} [Fintype n] (A B : Matrix n n ℂ) : cj (A * B) = cj A * cj B := by
  ext i j; simp [cj, Matrix.mul_apply]

lemma cj_one {n : Type*} [DecidableEq n] : cj (1 : Matrix n n ℂ) = 1 := by
  ext i j; simp [cj, Matrix.one_apply]

lemma cj_cj {n : Type*} (A : Matrix n n ℂ) : cj (cj A) = A := by
  ext i j; simp [cj]

lemma cj_star {n : Type*} (A : Matrix n n ℂ) : cj (star A) = star (cj A) := by
  ext i j; simp [cj]

lemma cj_smul {n : Type*} (c : ℂ) (A : Matrix n n ℂ) : cj (c • A) = star c • cj A := by
  ext i j; simp [cj]

lemma cj_neg {n : Type*} (A : Matrix n n ℂ) : cj (-A) = - cj A := by
  ext i j; simp [cj]

lemma cj_mem_U {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A ∈ unitaryGroup n ℂ) : cj A ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff] at hA ⊢
  rw [← cj_star, ← cj_mul, hA, cj_one]

lemma det_cj {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    (cj A).det = star A.det := by
  have := RingHom.map_det (starRingEnd ℂ) A
  rw [starRingEnd_apply] at this
  rw [this]; rfl

lemma cj_mem_SU {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A ∈ specialUnitaryGroup n ℂ) : cj A ∈ specialUnitaryGroup n ℂ := by
  rw [mem_specialUnitaryGroup_iff] at hA ⊢
  exact ⟨cj_mem_U hA.1, by rw [det_cj, hA.2, star_one]⟩

lemma star_mem_SU {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A ∈ specialUnitaryGroup n ℂ) : star A ∈ specialUnitaryGroup n ℂ := by
  rw [mem_specialUnitaryGroup_iff] at hA ⊢
  refine ⟨Unitary.star_mem hA.1, ?_⟩
  rw [Matrix.star_eq_conjTranspose, det_conjTranspose, hA.2, star_one]

lemma neg_one_mem_SU2 : (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  refine ⟨by simp, by simp [det_neg]⟩

lemma rho_mul (A A' : Matrix (Fin 4) (Fin 4) ℂ) (B B' C C' : Matrix (Fin 2) (Fin 2) ℂ) :
    rhoMat A B C * rhoMat A' B' C' = rhoMat (A * A') (B * B') (C * C') := by
  rw [rho_eq, rho_eq, rho_eq, bd_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, cj_mul]

lemma rho_star (A : Matrix (Fin 4) (Fin 4) ℂ) (B C : Matrix (Fin 2) (Fin 2) ℂ) :
    star (rhoMat A B C) = rhoMat (star A) (star B) (star C) := by
  rw [rho_eq, rho_eq, bd_star, cj_star]
  simp only [Matrix.star_eq_conjTranspose, conjTranspose_kronecker]

lemma rho_one : rhoMat 1 1 1 = 1 := by
  rw [rho_eq, cj_one, one_kronecker_one, bd_one]

lemma rho_mem_U {A : Matrix (Fin 4) (Fin 4) ℂ} {B C : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ unitaryGroup (Fin 4) ℂ) (hB : B ∈ unitaryGroup (Fin 2) ℂ)
    (hC : C ∈ unitaryGroup (Fin 2) ℂ) : rhoMat A B C ∈ unitaryGroup Idx ℂ := by
  rw [mem_unitaryGroup_iff] at hA hB hC ⊢
  rw [rho_star, rho_mul, hA, hB, hC, rho_one]

lemma swap_bd (P Q : M8) : swapMat * bd P Q * swapMat = bd Q P := by
  apply ext_blk; intro s t
  fin_cases s <;> fin_cases t <;> simp [blk_mul, blk_bd, blk_swap]

lemma swap_swap : swapMat * swapMat = 1 := by
  apply ext_blk; intro s t
  fin_cases s <;> fin_cases t <;> simp [blk_mul, blk_one, blk_swap]

lemma star_swap : star swapMat = swapMat := by
  apply ext_blk; intro s t
  fin_cases s <;> fin_cases t <;> simp [blk_star, blk_swap]

lemma swap_rho (A : Matrix (Fin 4) (Fin 4) ℂ) (B C : Matrix (Fin 2) (Fin 2) ℂ) :
    swapMat * rhoMat A B C * swapMat = rhoMat (cj A) C B := by
  rw [rho_eq, rho_eq, swap_bd, cj_cj]

def inH (M : Matrix Idx Idx ℂ) : Prop :=
  ∃ A ∈ specialUnitaryGroup (Fin 4) ℂ, ∃ B ∈ specialUnitaryGroup (Fin 2) ℂ,
    ∃ C ∈ specialUnitaryGroup (Fin 2) ℂ, M = rhoMat A B C

def zMat : Matrix Idx Idx ℂ := bd (-1) 1

lemma zMat_inH : inH zMat := by
  refine ⟨1, Submonoid.one_mem _, -1, neg_one_mem_SU2, 1, Submonoid.one_mem _, ?_⟩
  rw [rho_eq, cj_one, one_kronecker_one, zMat]
  congr 1
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [kroneckerMap_apply, Matrix.neg_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp [h1, h2]

lemma zMat_comm (P Q : M8) : zMat * bd P Q = bd P Q * zMat := by
  rw [zMat, bd_mul, bd_mul]; simp

lemma diag_of_comm (W : Matrix Idx Idx ℂ) (h : W * zMat = zMat * W) :
    W = bd (blk W 0 0) (blk W 1 1) := by
  have e01 := congrArg (fun U => blk U 0 1) h
  have e10 := congrArg (fun U => blk U 1 0) h
  simp [zMat, blk_mul, blk_bd] at e01 e10
  apply ext_blk; intro s t
  fin_cases s <;> fin_cases t <;> simp [blk_bd]
  · ext x y; have := congrFun (congrFun e01 x) y; simp at this
    have : (2:ℂ) * blk W 0 1 x y = 0 := by linear_combination this
    simpa using this
  · ext x y; have := congrFun (congrFun e10 x) y; simp at this
    have : (2:ℂ) * blk W 1 0 x y = 0 := by linear_combination -this
    simpa using this

lemma anti_of_anticomm (W : Matrix Idx Idx ℂ) (h : W * zMat = -(zMat * W)) :
    swapMat * W = bd (blk W 1 0) (blk W 0 1) := by
  have e00 := congrArg (fun U => blk U 0 0) h
  have e11 := congrArg (fun U => blk U 1 1) h
  simp [zMat, blk_mul, blk_bd, blk_neg] at e00 e11
  apply ext_blk; intro s t
  fin_cases s <;> fin_cases t <;> simp [blk_bd, blk_mul, blk_swap]
  · ext x y; have := congrFun (congrFun e11 x) y; simp at this
    have : (2:ℂ) * blk W 1 1 x y = 0 := by linear_combination this
    simpa using this
  · ext x y; have := congrFun (congrFun e00 x) y; simp at this
    have : (2:ℂ) * blk W 0 0 x y = 0 := by linear_combination -this
    simpa using this

lemma rho_1B1 (B : Matrix (Fin 2) (Fin 2) ℂ) :
    rhoMat 1 B 1 = bd ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ B) 1 := by
  rw [rho_eq, cj_one, one_kronecker_one]

lemma rho_11C (C : Matrix (Fin 2) (Fin 2) ℂ) :
    rhoMat 1 1 C = bd 1 ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ C) := by
  rw [rho_eq, cj_one, one_kronecker_one]

lemma rho_A11 (A : Matrix (Fin 4) (Fin 4) ℂ) :
    rhoMat A 1 1 = bd (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) (cj A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [rho_eq]

lemma kron1_comm {p A : Matrix (Fin 4) (Fin 4) ℂ}
    (h : p ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) * A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) * p ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) : p * A = A * p := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul] at h
  exact kron_one_inj h

lemma one_SU4 : (1 : Matrix (Fin 4) (Fin 4) ℂ) ∈ specialUnitaryGroup (Fin 4) ℂ := Submonoid.one_mem _
lemma one_SU2 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ specialUnitaryGroup (Fin 2) ℂ := Submonoid.one_mem _

lemma centr (W : Matrix Idx Idx ℂ) (h : ∀ M, inH M → W * M = M * W) :
    ∃ z₁ z₂ : ℂ, W = bd (z₁ • 1) (z₂ • 1) := by
  have hW := diag_of_comm W (h zMat zMat_inH)
  set P := blk W 0 0
  set Q := blk W 1 1
  have key : ∀ X Y : M8, inH (bd X Y) → P * X = X * P ∧ Q * Y = Y * Q := by
    intro X Y hXY
    have := h _ hXY
    rw [hW, bd_mul, bd_mul] at this
    exact bd_inj this
  have hP := comm_IB P (fun B hB =>
    (key _ _ ⟨1, one_SU4, B, hB, 1, one_SU2, (rho_1B1 B).symm⟩).1)
  have hQ := comm_IB Q (fun C hC =>
    (key _ _ ⟨1, one_SU4, 1, one_SU2, C, hC, (rho_11C C).symm⟩).2)
  set p := Matrix.of fun i k => P (i, 0) (k, 0)
  set q := Matrix.of fun i k => Q (i, 0) (k, 0)
  have hA : ∀ A ∈ specialUnitaryGroup (Fin 4) ℂ, p * A = A * p ∧ q * cj A = cj A * q := by
    intro A hA
    have := key _ _ ⟨A, hA, 1, one_SU2, 1, one_SU2, (rho_A11 A).symm⟩
    rw [hP, hQ] at this
    exact ⟨kron1_comm this.1, kron1_comm this.2⟩
  have hp := comm4sq p (fun T hT => (hA _ (Submonoid.mul_mem _ hT hT)).1)
  have hq := comm4sq q (fun T hT => by
    have := (hA _ (cj_mem_SU (Submonoid.mul_mem _ hT hT))).2
    rwa [cj_cj] at this)
  refine ⟨p 0 0, q 0 0, ?_⟩
  rw [hW, hP, hQ]
  conv_lhs => rw [hp, hq]
  rw [smul_kronecker, smul_kronecker, one_kronecker_one]

lemma det_smul_one4 (c : ℂ) : (c • (1 : Matrix (Fin 4) (Fin 4) ℂ)).det = c ^ 4 := by
  simp

lemma det_smul_one2 (c : ℂ) : (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = c ^ 2 := by
  simp

lemma normalize (x : Matrix (Fin 4) (Fin 4) ℂ) (α : ℂ) (hα : α ≠ 0) (hx : x * star x = α • 1) :
    ∃ δ : ℂ, δ ≠ 0 ∧ δ⁻¹ • x ∈ specialUnitaryGroup (Fin 4) ℂ := by
  have hdet : x.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hx
    rw [det_mul, h0, zero_mul, det_smul_one4] at this
    exact pow_ne_zero 4 hα this.symm
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq x.det (by norm_num : 0 < 4)
  have hδ0 : δ ≠ 0 := by rintro rfl; simp at hδ; exact hdet hδ.symm
  refine ⟨δ, hδ0, ?_⟩
  set A := δ⁻¹ • x with hAdef
  have hdetA : A.det = 1 := by
    rw [hAdef, det_smul]; simp [← hδ, hδ0]
  set s := δ⁻¹ * star δ⁻¹ * α
  have hAA : A * star A = s • 1 := by
    rw [hAdef, star_smul, Matrix.smul_mul, Matrix.mul_smul, hx, smul_smul, smul_smul]
  have hreal : (A * star A) 0 0 = ((∑ k, Complex.normSq (A 0 k) : ℝ) : ℂ) := by
    simp [Matrix.mul_apply, Complex.mul_conj]
  have hs : s = ((∑ k, Complex.normSq (A 0 k) : ℝ) : ℂ) := by
    rw [← hreal, hAA]; simp
  have hs4 : s ^ 4 = 1 := by
    have := congrArg Matrix.det hAA
    rw [det_mul, Matrix.star_eq_conjTranspose, det_conjTranspose, hdetA, star_one, mul_one,
      det_smul_one4] at this
    exact this.symm
  have ht : (0:ℝ) ≤ ∑ k, Complex.normSq (A 0 k) :=
    Finset.sum_nonneg (fun k _ => Complex.normSq_nonneg _)
  have ht4 : (∑ k, Complex.normSq (A 0 k)) ^ 4 = 1 := by
    rw [hs] at hs4; exact_mod_cast hs4
  have ht1 := (pow_eq_one_iff_of_nonneg ht (by norm_num)).1 ht4
  have hs1 : s = 1 := by rw [hs, ht1]; simp
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  exact ⟨by rw [hAA, hs1, one_smul], hdetA⟩

lemma neg_one_eq_smul {n : Type*} [Fintype n] [DecidableEq n] :
    (-1 : Matrix n n ℂ) = (-1 : ℂ) • 1 := by simp

lemma sq_one_cases {b : ℂ} (h : b * b = 1) : b = 1 ∨ b = -1 := by
  have : (b - 1) * (b + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · left; linear_combination h1
  · right; linear_combination h1

lemma kernel (A : Matrix (Fin 4) (Fin 4) ℂ) (B C : Matrix (Fin 2) (Fin 2) ℂ)
    (hB : B ∈ specialUnitaryGroup (Fin 2) ℂ) :
    rhoMat A B C = 1 ↔ (A = 1 ∧ B = 1 ∧ C = 1) ∨ (A = -1 ∧ B = -1 ∧ C = -1) := by
  constructor
  · intro h
    rw [rho_eq, ← bd_one] at h
    obtain ⟨h1, h2⟩ := bd_inj h
    obtain ⟨c, d, hc, hd, hcd⟩ := kron_eq_one h1
    obtain ⟨c', d', hc', hd', hcd'⟩ := kron_eq_one h2
    have hdet := hB; rw [mem_specialUnitaryGroup_iff] at hdet
    have hd2 : d ^ 2 = 1 := by rw [← det_smul_one2, ← hd, hdet.2]
    have hcd_eq : c = d := by linear_combination d * hcd - c * hd2
    have hc'c : c' = star c := by
      have := congrFun (congrFun hc' 0) 0
      rw [hc] at this; simpa [cj] using this.symm
    rcases sq_one_cases (show d * d = 1 by linear_combination hd2) with hd1 | hd1
    · subst hd1; subst hcd_eq
      have : c' = 1 := by rw [hc'c]; simp
      subst this
      have : d' = 1 := by linear_combination hcd'
      subst this
      left; simp [hc, hd, hd']
    · subst hd1; subst hcd_eq
      have : c' = -1 := by rw [hc'c]; simp
      subst this
      have : d' = -1 := by linear_combination -hcd'
      subst this
      right; simp [hc, hd, hd']
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact rho_one
    · rw [neg_one_eq_smul, neg_one_eq_smul (n := Fin 2), rho_eq, cj_smul, cj_one,
        smul_kronecker, kronecker_smul, smul_kronecker, kronecker_smul, one_kronecker_one,
        smul_smul, smul_smul]
      norm_num
      exact bd_one

lemma conj_bd (P Q X Y : M8) :
    bd P Q * bd X Y * star (bd P Q) = bd (P * X * star P) (Q * Y * star Q) := by
  rw [bd_star, bd_mul, bd_mul]

lemma left_one {X : M8} {A' : Matrix (Fin 4) (Fin 4) ℂ} {B' C' : Matrix (Fin 2) (Fin 2) ℂ}
    (h : bd X 1 = rhoMat A' B' C') : ∃ B'' : Matrix (Fin 2) (Fin 2) ℂ,
      X = (1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ B'' := by
  rw [rho_eq] at h
  obtain ⟨h1, h2⟩ := bd_inj h
  obtain ⟨c, d, hc, -, -⟩ := kron_eq_one h2.symm
  have hA' : A' = star c • 1 := by rw [← cj_cj A', hc, cj_smul, cj_one]
  refine ⟨star c • B', ?_⟩
  rw [h1, hA', smul_kronecker, kronecker_smul]

lemma right_one {Y : M8} {A' : Matrix (Fin 4) (Fin 4) ℂ} {B' C' : Matrix (Fin 2) (Fin 2) ℂ}
    (h : bd 1 Y = rhoMat A' B' C') : ∃ C'' : Matrix (Fin 2) (Fin 2) ℂ,
      Y = (1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ C'' := by
  rw [rho_eq] at h
  obtain ⟨h1, h2⟩ := bd_inj h
  obtain ⟨c, d, hc, -, -⟩ := kron_eq_one h1.symm
  refine ⟨star c • C', ?_⟩
  rw [h2, hc, cj_smul, cj_one, smul_kronecker, kronecker_smul]

lemma intertwine {P Z W : M8} (hP : star P * P = 1) (h : P * Z * star P = W) : P * Z = W * P := by
  rw [← h, Matrix.mul_assoc _ (star P), hP, Matrix.mul_one]

lemma sq_comm {n : Type*} [Fintype n] [DecidableEq n] (x : Matrix n n ℂ) (α : ℂ) (hα : α ≠ 0)
    (h : x * star x = α • 1) : star x * x = α • 1 := by
  have h1 : x * (α⁻¹ • star x) = 1 := by
    rw [Matrix.mul_smul, h, smul_smul, inv_mul_cancel₀ hα, one_smul]
  have h2 := mul_eq_one_comm.1 h1
  rw [Matrix.smul_mul] at h2
  calc star x * x = α • (α⁻¹ • (star x * x)) := by rw [smul_smul, mul_inv_cancel₀ hα, one_smul]
    _ = α • 1 := by rw [h2]

lemma kstar (x : Matrix (Fin 4) (Fin 4) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ) :
    star (x ⊗ₖ N) = star x ⊗ₖ star N := by
  simp only [Matrix.star_eq_conjTranspose, conjTranspose_kronecker]

lemma kconj (x A : Matrix (Fin 4) (Fin 4) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ) :
    (x ⊗ₖ N) * (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star (x ⊗ₖ N) =
      (x * A * star x) ⊗ₖ (N * star N) := by
  rw [kstar, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one]

lemma SU_ne_zero {A : Matrix (Fin 4) (Fin 4) ℂ} (h : A ∈ specialUnitaryGroup (Fin 4) ℂ) : A ≠ 0 := by
  rintro rfl; rw [mem_specialUnitaryGroup_iff] at h; simp at h

lemma unit_of_kron {A : Matrix (Fin 4) (Fin 4) ℂ} {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ unitaryGroup (Fin 4) ℂ) (h : star (A ⊗ₖ B) * (A ⊗ₖ B) = 1) :
    B ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff'] at hA ⊢
  rw [kstar, ← mul_kronecker_mul, hA, ← one_kronecker_one] at h
  exact one_kron_inj h

lemma R_rel (x x' A : Matrix (Fin 4) (Fin 4) ℂ) (α β α' β' ε : ℂ)
    (hx : star x * x = α • 1) (hx' : star x' * x' = α' • 1) (h1 : α * β = 1) (h1' : α' * β' = 1)
    (h : β' • (x' * cj A * star x') = ε • cj (β • (x * A * star x))) :
    (star (cj x) * x') * cj A = ε • (cj A * (star (cj x) * x')) := by
  rw [cj_smul, cj_mul, cj_mul, cj_star] at h
  have h2 := congrArg (fun M => star (cj x) * M * x') h
  have hcx : star (cj x) * cj x = star α • 1 := by rw [← cj_star, ← cj_mul, hx, cj_smul, cj_one]
  have L : star (cj x) * (β' • (x' * cj A * star x')) * x' = (β' * α') • (star (cj x) * x' * cj A) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [show star (cj x) * (x' * cj A * star x') * x' = star (cj x) * x' * cj A * (star x' * x') by
      simp only [Matrix.mul_assoc]]
    rw [hx', Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have Rr : star (cj x) * (ε • (star β • (cj x * cj A * star (cj x)))) * x' =
      (ε * (star β * star α)) • (cj A * (star (cj x) * x')) := by
    rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
    rw [show star (cj x) * (cj x * cj A * star (cj x)) * x' =
        (star (cj x) * cj x) * (cj A * (star (cj x) * x')) by simp only [Matrix.mul_assoc]]
    rw [hcx, Matrix.smul_mul, Matrix.one_mul, smul_smul, smul_smul, mul_assoc]
  rw [L, Rr] at h2
  have e1 : β' * α' = 1 := by rw [mul_comm]; exact h1'
  have e2 : star β * star α = 1 := by rw [← star_mul, h1, star_one]
  rw [e1, one_smul, e2, mul_one] at h2
  exact h2

lemma block_case (P Q : M8) (hP : star P * P = 1) (hQ : star Q * Q = 1)
    (hn : ∀ M, inH M → inH (bd P Q * M * star (bd P Q))) :
    ∃ A ∈ specialUnitaryGroup (Fin 4) ℂ, ∃ B ∈ unitaryGroup (Fin 2) ℂ,
      ∃ C ∈ unitaryGroup (Fin 2) ℂ, bd P Q = rhoMat A B C := by
  have hP' : P * star P = 1 := mul_eq_one_comm.1 hP
  have hQ' : Q * star Q = 1 := mul_eq_one_comm.1 hQ
  obtain ⟨x, N, hxN⟩ := tensor_form P hP (fun B hB => by
    obtain ⟨A', -, B', -, C', -, h⟩ := hn _ ⟨1, one_SU4, B, hB, 1, one_SU2, (rho_1B1 B).symm⟩
    rw [conj_bd, Matrix.mul_one, hQ'] at h
    obtain ⟨B'', hB''⟩ := left_one h
    exact ⟨B'', intertwine hP hB''⟩)
  obtain ⟨x', N', hxN'⟩ := tensor_form Q hQ (fun C hC => by
    obtain ⟨A', -, B', -, C', -, h⟩ := hn _ ⟨1, one_SU4, 1, one_SU2, C, hC, (rho_11C C).symm⟩
    rw [conj_bd, Matrix.mul_one, hP'] at h
    obtain ⟨C'', hC''⟩ := right_one h
    exact ⟨C'', intertwine hQ hC''⟩)
  have k1 : (x * star x) ⊗ₖ (N * star N) = 1 := by
    rw [mul_kronecker_mul, ← kstar, ← hxN, hP']
  have k2 : (x' * star x') ⊗ₖ (N' * star N') = 1 := by
    rw [mul_kronecker_mul, ← kstar, ← hxN', hQ']
  obtain ⟨α, β, hα, hβ, hαβ⟩ := kron_eq_one k1
  obtain ⟨α', β', hα', hβ', hαβ'⟩ := kron_eq_one k2
  have hα0 : α ≠ 0 := left_ne_zero_of_mul_eq_one hαβ
  have hα0' : α' ≠ 0 := left_ne_zero_of_mul_eq_one hαβ'
  have hx := sq_comm x α hα0 hα
  have hx' := sq_comm x' α' hα0' hα'
  set R := star (cj x) * x' with hRdef
  have hrel : ∀ A ∈ specialUnitaryGroup (Fin 4) ℂ, ∃ ε : ℂ, ε * ε = 1 ∧
      R * cj A = ε • (cj A * R) := by
    intro A hA
    obtain ⟨A'', hA'', B'', hB'', C'', hC'', h⟩ :=
      hn _ ⟨A, hA, 1, one_SU2, 1, one_SU2, (rho_A11 A).symm⟩
    rw [conj_bd, hxN, hxN', kconj, kconj, hβ, hβ', rho_eq, kronecker_smul,
      kronecker_smul, ← smul_kronecker, ← smul_kronecker] at h
    obtain ⟨h1, h2⟩ := bd_inj h
    obtain ⟨b, hb, hb'⟩ := kron_one_eq (SU_ne_zero hA'') h1
    obtain ⟨c, hc, hc'⟩ := kron_one_eq (SU_ne_zero (cj_mem_SU hA'')) h2
    have hb2 : b * b = 1 := by
      have := hB''; rw [mem_specialUnitaryGroup_iff, hb, det_smul_one2] at this
      linear_combination this.2
    have hc2 : c * c = 1 := by
      have := hC''; rw [mem_specialUnitaryGroup_iff, hc, det_smul_one2] at this
      linear_combination this.2
    have hbs : star b = b := by
      rcases sq_one_cases hb2 with h | h <;> rw [h] <;> simp
    refine ⟨c * b, by linear_combination (c * c) * hb2 + hc2, ?_⟩
    apply R_rel x x' A α β α' β' (c * b) hx hx' hαβ hαβ'
    rw [hc', hb', cj_smul, hbs, smul_smul]
    congr 1
    linear_combination -c * hb2
  have hR : R = R 0 0 • 1 := comm4sq R (fun T hT => by
    obtain ⟨ε, hε2, hε⟩ := hrel (cj T) (cj_mem_SU hT)
    rw [cj_cj] at hε
    calc R * (T * T) = (R * T) * T := (Matrix.mul_assoc _ _ _).symm
      _ = (ε • (T * R)) * T := by rw [hε]
      _ = ε • (T * (R * T)) := by rw [Matrix.smul_mul, Matrix.mul_assoc]
      _ = ε • (T * (ε • (T * R))) := by rw [hε]
      _ = (ε * ε) • (T * T * R) := by rw [Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      _ = T * T * R := by rw [hε2, one_smul])
  have hcx : cj x * star (cj x) = star α • 1 := by rw [← cj_star, ← cj_mul, hα, cj_smul, cj_one]
  have hsα : star α ≠ 0 := star_ne_zero.2 hα0
  have hx'eq : x' = ((star α)⁻¹ * R 0 0) • cj x := by
    have e : cj x * R = star α • x' := by
      rw [hRdef, ← Matrix.mul_assoc, hcx, Matrix.smul_mul, Matrix.one_mul]
    rw [hR, Matrix.mul_smul, Matrix.mul_one] at e
    rw [← smul_smul, e, smul_smul, inv_mul_cancel₀ hsα, one_smul]
  obtain ⟨δ, hδ0, hA0⟩ := normalize x α hα0 hα
  have hsδ : star δ ≠ 0 := star_ne_zero.2 hδ0
  have hrho : bd P Q = rhoMat (δ⁻¹ • x) (δ • N) ((star δ * ((star α)⁻¹ * R 0 0)) • N') := by
    rw [rho_eq, hxN, hxN', hx'eq]
    congr 1
    · rw [smul_kronecker, kronecker_smul, smul_smul, inv_mul_cancel₀ hδ0, one_smul]
    · rw [cj_smul, smul_kronecker, smul_kronecker, kronecker_smul, smul_smul, star_inv₀,
        ← mul_assoc, inv_mul_cancel₀ hsδ, one_mul]
  refine ⟨δ⁻¹ • x, hA0, δ • N, ?_, (star δ * ((star α)⁻¹ * R 0 0)) • N', ?_, hrho⟩
  · have hU := (mem_specialUnitaryGroup_iff.1 hA0).1
    apply unit_of_kron hU
    have := (bd_inj (hrho.trans (rho_eq _ _ _))).1
    rw [← this]; exact hP
  · have hU := cj_mem_U (mem_specialUnitaryGroup_iff.1 hA0).1
    apply unit_of_kron hU
    have := (bd_inj (hrho.trans (rho_eq _ _ _))).2
    rw [← this]; exact hQ

lemma inH_swap {M : Matrix Idx Idx ℂ} (h : inH M) : inH (swapMat * M * swapMat) := by
  obtain ⟨A, hA, B, hB, C, hC, rfl⟩ := h
  exact ⟨cj A, cj_mem_SU hA, C, hC, B, hB, swap_rho A B C⟩

lemma zMat_sq : zMat * zMat = 1 := by
  rw [zMat, bd_mul]; simp [bd_one]

lemma bd_unitary {P Q : M8} (h : star (bd P Q) * bd P Q = 1) : star P * P = 1 ∧ star Q * Q = 1 := by
  rw [bd_star, bd_mul, ← bd_one] at h
  exact bd_inj h

lemma entry_of_smul_one {z : ℂ} (h : (z • (1 : M8)) = 1) : z = 1 := by
  have := congrFun (congrFun h (0, 0)) (0, 0)
  simpa using this

lemma norm_fwd (U : Matrix Idx Idx ℂ) (hU : star U * U = 1) (hU' : U * star U = 1)
    (N1 : ∀ M, inH M → inH (U * M * star U)) (N2 : ∀ M, inH M → inH (star U * M * U)) :
    ∃ swap : Bool, ∃ A ∈ specialUnitaryGroup (Fin 4) ℂ, ∃ B ∈ unitaryGroup (Fin 2) ℂ,
      ∃ C ∈ unitaryGroup (Fin 2) ℂ, U = (if swap then swapMat else 1) * rhoMat A B C := by
  have cancel : ∀ X, U * (star U * X) = X := by
    intro X; rw [← Matrix.mul_assoc, hU', Matrix.one_mul]
  have cancel' : ∀ X, star U * (U * X) = X := by
    intro X; rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  set W := U * zMat * star U with hWdef
  have hWc : ∀ M, inH M → W * M = M * W := by
    intro M hM
    obtain ⟨A, -, B, -, C, -, hM'⟩ := N2 M hM
    have hc : zMat * (star U * M * U) = (star U * M * U) * zMat := by
      rw [hM', rho_eq, zMat_comm]
    calc W * M = U * (zMat * (star U * M * U)) * star U := by
          simp only [hWdef, Matrix.mul_assoc, hU', Matrix.mul_one]
      _ = U * ((star U * M * U) * zMat) * star U := by rw [hc]
      _ = M * W := by simp only [hWdef, Matrix.mul_assoc, cancel]
  obtain ⟨z₁, z₂, hW⟩ := centr W hWc
  have hWW : W * W = 1 := by
    calc W * W = U * (zMat * zMat) * star U := by
          simp only [hWdef, Matrix.mul_assoc, cancel']
      _ = 1 := by rw [zMat_sq, Matrix.mul_one, hU']
  rw [hW, bd_mul, ← bd_one] at hWW
  obtain ⟨e1, e2⟩ := bd_inj hWW
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul] at e1 e2
  have hz1 := sq_one_cases (entry_of_smul_one e1)
  have hz2 := sq_one_cases (entry_of_smul_one e2)
  have hzU : ∀ c : ℂ, W = c • 1 → zMat = c • 1 := by
    intro c hc
    calc zMat = star U * W * U := by simp only [hWdef, Matrix.mul_assoc, cancel', hU, Matrix.mul_one]
      _ = c • 1 := by rw [hc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]
  have hz00 : zMat (0, 0, 0) (0, 0, 0) = -1 := by simp [zMat, bd]
  have hz11 : zMat (1, 0, 0) (1, 0, 0) = 1 := by simp [zMat, bd]
  have hbdc : ∀ c : ℂ, bd (c • 1) (c • 1) = c • 1 := by
    intro c; rw [← blockScalar_eq]; ext ⟨s, i, j⟩ ⟨s', i', j'⟩
    fin_cases s <;> fin_cases s' <;> simp [blockScalar, Matrix.one_apply, Prod.ext_iff]
  rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
  · exfalso
    have := hzU 1 (by rw [hW, hbdc])
    have := congrFun (congrFun this (0, 0, 0)) (0, 0, 0)
    rw [hz00] at this; simp at this; norm_num at this
  · -- W = - zMat : anti case
    have hWz : W = -zMat := by
      rw [hW, zMat]; apply ext_blk; intro s t
      fin_cases s <;> fin_cases t <;> simp [blk_bd, blk_neg]
    have hanti : U * zMat = -(zMat * U) := by
      calc U * zMat = W * U := by simp only [hWdef, Matrix.mul_assoc, hU, Matrix.mul_one]
        _ = -(zMat * U) := by rw [hWz, Matrix.neg_mul]
    have hV := anti_of_anticomm U hanti
    set V := swapMat * U
    have hVu : star V * V = 1 := by
      simp only [V, star_mul, star_swap, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc swapMat swapMat, swap_swap, Matrix.one_mul, hU]
    rw [hV] at hVu
    obtain ⟨hP, hQ⟩ := bd_unitary hVu
    obtain ⟨A, hA, B, hB, C, hC, h⟩ := block_case _ _ hP hQ (fun M hM => by
      rw [← hV]
      have := inH_swap (N1 M hM)
      simp only [V, star_mul, star_swap, Matrix.mul_assoc] at this ⊢
      exact this)
    refine ⟨true, A, hA, B, hB, C, hC, ?_⟩
    rw [if_pos rfl, ← h, ← hV, ← Matrix.mul_assoc, swap_swap, Matrix.one_mul]
  · -- W = zMat : diag case
    have hWz : W = zMat := by rw [hW, zMat]; simp
    have hcomm : U * zMat = zMat * U := by
      calc U * zMat = W * U := by simp only [hWdef, Matrix.mul_assoc, hU, Matrix.mul_one]
        _ = zMat * U := by rw [hWz]
    have hV := diag_of_comm U hcomm
    have hVu : star U * U = 1 := hU
    rw [hV] at hVu
    obtain ⟨hP, hQ⟩ := bd_unitary hVu
    obtain ⟨A, hA, B, hB, C, hC, h⟩ := block_case _ _ hP hQ (fun M hM => by
      rw [← hV]; exact N1 M hM)
    refine ⟨false, A, hA, B, hB, C, hC, ?_⟩
    rw [if_neg (by decide), Matrix.one_mul, ← h, ← hV]
  · exfalso
    have := hzU (-1) (by rw [hW, hbdc])
    have := congrFun (congrFun this (1, 0, 0)) (1, 0, 0)
    rw [hz11] at this; simp at this; norm_num at this

lemma conjSU2 {B0 B : Matrix (Fin 2) (Fin 2) ℂ} (hB0 : B0 ∈ unitaryGroup (Fin 2) ℂ)
    (hB : B ∈ specialUnitaryGroup (Fin 2) ℂ) : B0 * B * star B0 ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff] at hB ⊢
  refine ⟨Submonoid.mul_mem _ (Submonoid.mul_mem _ hB0 hB.1) (Unitary.star_mem hB0), ?_⟩
  have h1 := congrArg Matrix.det (mem_unitaryGroup_iff.1 hB0)
  rw [det_mul, det_one] at h1
  rw [det_mul, det_mul, hB.2]
  linear_combination h1

lemma conj_rho_H {A0 : Matrix (Fin 4) (Fin 4) ℂ} {B0 C0 : Matrix (Fin 2) (Fin 2) ℂ}
    (hA0 : A0 ∈ specialUnitaryGroup (Fin 4) ℂ) (hB0 : B0 ∈ unitaryGroup (Fin 2) ℂ)
    (hC0 : C0 ∈ unitaryGroup (Fin 2) ℂ) {M : Matrix Idx Idx ℂ} (hM : inH M) :
    inH (rhoMat A0 B0 C0 * M * star (rhoMat A0 B0 C0)) := by
  obtain ⟨A, hA, B, hB, C, hC, rfl⟩ := hM
  refine ⟨A0 * A * star A0, Submonoid.mul_mem _ (Submonoid.mul_mem _ hA0 hA) (star_mem_SU hA0),
    B0 * B * star B0, conjSU2 hB0 hB, C0 * C * star C0, conjSU2 hC0 hC, ?_⟩
  rw [rho_star, rho_mul, rho_mul]

lemma norm_bwd (swap : Bool) {A0 : Matrix (Fin 4) (Fin 4) ℂ} {B0 C0 : Matrix (Fin 2) (Fin 2) ℂ}
    (hA0 : A0 ∈ specialUnitaryGroup (Fin 4) ℂ) (hB0 : B0 ∈ unitaryGroup (Fin 2) ℂ)
    (hC0 : C0 ∈ unitaryGroup (Fin 2) ℂ) (M : Matrix Idx Idx ℂ) (hM : inH M) :
    inH (((if swap then swapMat else 1) * rhoMat A0 B0 C0) * M *
        star ((if swap then swapMat else 1) * rhoMat A0 B0 C0)) ∧
    inH (star ((if swap then swapMat else 1) * rhoMat A0 B0 C0) * M *
        ((if swap then swapMat else 1) * rhoMat A0 B0 C0)) := by
  have h2 : ∀ M', inH M' → inH (star (rhoMat A0 B0 C0) * M' * rhoMat A0 B0 C0) := by
    intro M' hM'
    have := conj_rho_H (star_mem_SU hA0) (Unitary.star_mem hB0) (Unitary.star_mem hC0) hM'
    rwa [← rho_star, star_star] at this
  cases swap
  · simp only [Bool.false_eq_true, if_false, Matrix.one_mul]
    exact ⟨conj_rho_H hA0 hB0 hC0 hM, h2 M hM⟩
  · simp only [if_true]
    constructor
    · have := inH_swap (conj_rho_H hA0 hB0 hC0 hM)
      simpa only [star_mul, star_swap, Matrix.mul_assoc] using this
    · have := h2 _ (inH_swap hM)
      simpa only [star_mul, star_swap, Matrix.mul_assoc] using this

lemma mem_HSet (h : unitaryGroup Idx ℂ) : h ∈ HSet ↔ inH h.1 := by
  constructor
  · rintro ⟨A, B, C, hh⟩
    exact ⟨A.1, A.2, B.1, B.2, C.1, C.2, hh⟩
  · rintro ⟨A, hA, B, hB, C, hC, hh⟩
    exact ⟨⟨A, hA⟩, ⟨B, hB⟩, ⟨C, hC⟩, hh⟩

lemma inH_unitary {M : Matrix Idx Idx ℂ} (h : inH M) : M ∈ unitaryGroup Idx ℂ := by
  obtain ⟨A, hA, B, hB, C, hC, rfl⟩ := h
  exact rho_mem_U (specialUnitaryGroup_le_unitaryGroup hA)
    (specialUnitaryGroup_le_unitaryGroup hB) (specialUnitaryGroup_le_unitaryGroup hC)

lemma norm_one_of {z : ℂ} (h : star z * z = 1) : ‖z‖ = 1 := by
  have := congrArg norm h
  rw [norm_mul, norm_star, norm_one] at this
  have h2 : ‖z‖ ^ 2 = 1 := by rw [sq]; exact this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by norm_num)).1 h2

end OMA.S_mo_384647

theorem OMA.solution : type_of% @OMA.S_mo_384647.main := by
  open OMA.S_mo_384647 in
  refine ⟨?_, ?_, ?_⟩
  · intro U
    constructor
    · intro h
      obtain ⟨z₁, z₂, hW⟩ := centr U.1 (fun M hM => by
        have := h ⟨M, inH_unitary hM⟩ ((mem_HSet _).2 hM)
        exact congrArg Subtype.val this)
      have hu := mem_unitaryGroup_iff'.1 U.2
      rw [hW] at hu
      obtain ⟨e1, e2⟩ := bd_unitary hu
      rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, star_one, Matrix.one_mul, smul_smul] at e1 e2
      refine ⟨z₁, z₂, norm_one_of (entry_of_smul_one e1), norm_one_of (entry_of_smul_one e2), ?_⟩
      rw [hW, blockScalar_eq]
    · rintro ⟨z₁, z₂, -, -, hU⟩ h hh
      obtain ⟨A, -, B, -, C, -, hM⟩ := (mem_HSet h).1 hh
      apply Subtype.ext
      show U.1 * h.1 = h.1 * U.1
      rw [hU, hM, blockScalar_eq, rho_eq, bd_mul, bd_mul]
      simp
  · intro U
    have hU := mem_unitaryGroup_iff'.1 U.2
    have hU' := mem_unitaryGroup_iff.1 U.2
    have conjval : ∀ h : unitaryGroup Idx ℂ, (U * h * U⁻¹).1 = U.1 * h.1 * star U.1 := fun h => rfl
    constructor
    · intro h
      obtain ⟨swap, A, hA, B, hB, C, hC, hEq⟩ := norm_fwd U.1 hU hU'
        (fun M hM => by
          have := (h ⟨M, inH_unitary hM⟩).2 ((mem_HSet _).2 hM)
          rw [mem_HSet, conjval] at this
          exact this)
        (fun M hM => by
          have key : U * (U⁻¹ * ⟨M, inH_unitary hM⟩ * U) * U⁻¹ = ⟨M, inH_unitary hM⟩ := by group
          have := (h (U⁻¹ * ⟨M, inH_unitary hM⟩ * U)).1 (by rw [key]; exact (mem_HSet _).2 hM)
          rw [mem_HSet] at this
          exact this)
      exact ⟨swap, ⟨A, hA⟩, ⟨B, hB⟩, ⟨C, hC⟩, hEq⟩
    · rintro ⟨swap, A, B, C, hEq⟩ h
      have nb := norm_bwd swap A.2 B.2 C.2
      rw [← hEq] at nb
      rw [mem_HSet, mem_HSet, conjval]
      constructor
      · intro hh
        have := (nb _ hh).2
        have e : star U.1 * (U.1 * h.1 * star U.1) * U.1 = h.1 := by
          simp only [Matrix.mul_assoc]
          rw [hU, Matrix.mul_one, ← Matrix.mul_assoc, hU, Matrix.one_mul]
        rwa [e] at this
      · intro hh
        exact (nb _ hh).1
  · intro A B C
    exact kernel A.1 B.1 C.1 B.2
