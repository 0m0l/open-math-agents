import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R2_H1_R1
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Rat.Floor
import Mathlib.Data.ZMod.Basic

/-!
# Verheiden (1978) 8- and 9-Row Balanced-Block Completion Theorems (`H3`)

We prove `family_H3` completely elementarily over `ℚ` and `ℤ` (no `sorry`, no `native_decide`):
1. Balanced-block incidence → partial Hadamard `H₁` and Gram matrix `G = 4k I - H₁ᵀ H₁`.
2. Rational Witt extension via `Nat.sum_four_squares` + rational Householder reflections.
3. Elementary `ℤ`-basis for full-rank subgroups of `ℤ^r` and 5-line unimodular embedding
   `K = L₀ + (L₀* ∩ ℤ^r)`.
4. Hermite's bound in pure `ℚ` (`(v ⬝ᵥ v)^m ≤ (4/3)^(m(m-1)/2) * det(B Bᵀ)`).
5. Classification of unimodular lattices of rank `≤ 8` (`ℤ^n` or `H_8`) and rank `9`
   (existence of a unit vector, hence `ℤ^9` or `H_8 ⊕ ℤ`).
6. Completion for `r = 8` (via even lattice `M₀ ⊆ H_8` and odd 2-neighbor `Λ_odd ≃ ℤ^8`)
   and `r = 9` (via `H_8 ⊕ ℤ → r = 8` or `ℤ^9` strong induction with `(1/2) H_4`).
-/


namespace VerheidenH3
open Matrix
open scoped BigOperators Matrix

/- ## Section 1: Basic matrix and dot-product utilities -/

private lemma isHadamard'_of_int_gram {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (hcard : Fintype.card ι = n) (H : Matrix ι ι ℤ)
    (hpm : ∀ i j : ι, H i j = 1 ∨ H i j = -1)
    (hgram : H * Hᵀ = (n : ℤ) • (1 : Matrix ι ι ℤ)) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, Hadamard.IsHadamard' M := by
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let HR : Matrix ι ι ℝ := H.map (Int.cast : ℤ → ℝ)
  let M : Matrix (Fin n) (Fin n) ℝ := (HR.submatrix e e)ᵀ
  refine ⟨M, ?_, ?_⟩
  · intro i j
    rcases hpm (e j) (e i) with h | h <;> simp [M, HR, h]
  · change (HR.submatrix e e) * (HR.submatrix e e)ᵀ = (n : Matrix (Fin n) (Fin n) ℝ)
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
    have hgramR : HR * HRᵀ = (n : ℝ) • (1 : Matrix ι ι ℝ) := by
      ext i j
      have hij := congrArg (fun X : Matrix ι ι ℤ => (X i j : ℝ)) hgram
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one,
        Int.cast_zero] at hij ⊢
      simpa [HR] using hij
    rw [hgramR]
    ext i j
    simp [Matrix.one_apply, e.injective.eq_iff, Matrix.natCast_apply]

private lemma dot_self_nonneg {N : ℕ} (v : Fin N → ℚ) : 0 ≤ v ⬝ᵥ v := by
  unfold dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private lemma dot_self_eq_zero {N : ℕ} {v : Fin N → ℚ} : v ⬝ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    unfold dotProduct at h
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i))).mp h
    funext i
    exact mul_self_eq_zero.mp (h0 i (Finset.mem_univ i))
  · rintro rfl; simp

private lemma dot_self_pos {N : ℕ} {v : Fin N → ℚ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (dot_self_nonneg v) (Ne.symm (mt dot_self_eq_zero.mp hv))

private lemma mul_transpose_apply {m N : ℕ} (A B : Matrix (Fin m) (Fin N) ℚ) (i j : Fin m) :
    (A * Bᵀ) i j = A i ⬝ᵥ B j := by
  simp [Matrix.mul_apply, dotProduct]

private lemma mat_of_row {ι κ α : Type*} (f : ι → κ → α) (i : ι) : Matrix.of f i = f i := rfl

private lemma zero_fun_vecMul {m N : ℕ} (B : Matrix (Fin m) (Fin N) ℚ) :
    (fun _ : Fin m => (0 : ℚ)) ᵥ* B = 0 := by
  ext j; simp [Matrix.vecMul, dotProduct]

private lemma mat_map_intCast_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    (A * B).map (Int.cast : ℤ → ℚ) = A.map (Int.cast : ℤ → ℚ) * B.map (Int.cast : ℤ → ℚ) := by
  ext i j; rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply]; simp [Matrix.map_apply]

private lemma mulVec_dot_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (u v : Fin n → ℚ) :
    (A *ᵥ u) ⬝ᵥ (A *ᵥ v) = u ⬝ᵥ ((Aᵀ * A) *ᵥ v) := by
  have hL : (A *ᵥ u) ⬝ᵥ (A *ᵥ v) = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin m, A i j * u j * (A i k * v k) := by
    calc (A *ᵥ u) ⬝ᵥ (A *ᵥ v)
        = ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin n, A i j * u j * (A i k * v k) := by
            simp only [dotProduct, Matrix.mulVec]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
      _ = ∑ j : Fin n, ∑ i : Fin m, ∑ k : Fin n, A i j * u j * (A i k * v k) := Finset.sum_comm
      _ = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin m, A i j * u j * (A i k * v k) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hR : u ⬝ᵥ ((Aᵀ * A) *ᵥ v) = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin m, u j * (A i j * A i k * v k) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

private lemma mat_map_intCast_one {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℚ) = 1 := by
  ext i j; simp [Matrix.one_apply]

private lemma mat_map_intCast_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (A.map (Int.cast : ℤ → ℚ)).det = (A.det : ℚ) :=
  (RingHom.map_det (Int.castRingHom ℚ) A).symm


private lemma vecMul_dot_self_eq {m N : ℕ} (B : Matrix (Fin m) (Fin N) ℚ) (c : Fin m → ℚ) :
    (c ᵥ* B) ⬝ᵥ (c ᵥ* B) = c ⬝ᵥ ((B * Bᵀ) *ᵥ c) := by
  simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
  calc ∑ k : Fin N, (∑ i : Fin m, c i * B i k) * (∑ j : Fin m, c j * B j k)
      = ∑ k : Fin N, ∑ i : Fin m, ∑ j : Fin m, c i * B i k * (c j * B j k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
    _ = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin N, c i * B i k * (c j * B j k) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : Fin m, c i * ∑ j : Fin m, (∑ k : Fin N, B i k * B j k) * c j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring

/- ## Section 2: Rational Witt extension via four squares and Householder reflections -/

private lemma exists_rat_orth_matrix_4k (k : ℕ) (hk : 1 ≤ k) :
    ∃ M : Matrix (Fin (4 * k)) (Fin (4 * k)) ℚ,
      M * Mᵀ = ((4 * k : ℕ) : ℚ) • (1 : Matrix (Fin (4 * k)) (Fin (4 * k)) ℚ) := by
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares k
  let aQ : ℚ := 2 * (a : ℚ)
  let bQ : ℚ := 2 * (b : ℚ)
  let cQ : ℚ := 2 * (c : ℚ)
  let dQ : ℚ := 2 * (d : ℚ)
  have hsum4 : aQ ^ 2 + bQ ^ 2 + cQ ^ 2 + dQ ^ 2 = ((4 * k : ℕ) : ℚ) := by
    have hq : ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℕ) : ℚ) = (k : ℚ) := by exact_mod_cast habcd
    simp only [aQ, bQ, cQ, dQ, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at hq ⊢
    linarith
  let W4 : Matrix (Fin 4) (Fin 4) ℚ :=
    !![aQ, bQ, cQ, dQ;
       -bQ, aQ, -dQ, cQ;
       -cQ, dQ, aQ, -bQ;
       -dQ, -cQ, bQ, aQ]
  have hW4 : W4 * W4ᵀ = ((4 * k : ℕ) : ℚ) • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W4, Matrix.mul_apply, Fin.sum_univ_four, ← hsum4] <;> ring
  let D : Matrix (Fin k × Fin 4) (Fin k × Fin 4) ℚ :=
    Matrix.of fun p q => if p.1 = q.1 then W4 p.2 q.2 else 0
  have hD : D * Dᵀ = ((4 * k : ℕ) : ℚ) • (1 : Matrix (Fin k × Fin 4) (Fin k × Fin 4) ℚ) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, D, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
    by_cases hi : i₁ = i₂
    · subst hi
      have h1 : ∀ r : Fin k,
          (∑ s : Fin 4, (if i₁ = r then W4 j₁ s else 0) * (if i₁ = r then W4 j₂ s else 0)) =
          if r = i₁ then (W4 * W4ᵀ) j₁ j₂ else 0 := by
        intro r
        by_cases hr : r = i₁
        · subst hr; simp [Matrix.mul_apply]
        · have hr' : i₁ ≠ r := Ne.symm hr
          simp [hr, hr']
      simp_rw [h1]; simp [hW4, Matrix.one_apply]
    · simp only [hi, false_and, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
      by_cases h1 : i₁ = r
      · subst h1; simp [Ne.symm hi]
      · simp [h1]
  have hcard : Fintype.card (Fin k × Fin 4) = 4 * k := by simp; ring
  let e : Fin (4 * k) ≃ Fin k × Fin 4 := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨D.submatrix e e, ?_⟩
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hD]
  ext i j
  simp [Matrix.one_apply, e.injective.eq_iff]

private lemma householder_step {n : ℕ} {c : ℚ} (hc : 0 < c)
    (u v : Fin n → ℚ) (hu : u ⬝ᵥ u = c) (hv : v ⬝ᵥ v = c) :
    ∃ R : (Fin n → ℚ) → (Fin n → ℚ),
      (∀ x y, R x ⬝ᵥ R y = x ⬝ᵥ y) ∧
      R u = v ∧
      (∀ x, x ⬝ᵥ u = 0 → x ⬝ᵥ v = 0 → R x = x) := by
  by_cases huv : u = v
  · refine ⟨id, fun _ _ => rfl, huv, fun _ _ _ => rfl⟩
  · let w : Fin n → ℚ := u - v
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr huv
    have hww_pos : 0 < w ⬝ᵥ w := dot_self_pos hw_ne
    have hww_ne : w ⬝ᵥ w ≠ 0 := hww_pos.ne'
    let R : (Fin n → ℚ) → (Fin n → ℚ) := fun x => x - ((2 * (x ⬝ᵥ w)) / (w ⬝ᵥ w)) • w
    refine ⟨R, ?_, ?_, ?_⟩
    · intro x y
      simp only [R, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have hxy : y ⬝ᵥ w = w ⬝ᵥ y := dotProduct_comm y w
      rw [hxy]
      field_simp [hww_ne]
      ring
    · have huw : 2 * (u ⬝ᵥ w) = w ⬝ᵥ w := by
        simp only [w, dotProduct_sub, sub_dotProduct, hu, hv]
        rw [dotProduct_comm v u]; ring
      simp only [R, huw, div_self hww_ne, one_smul, w, sub_sub_cancel]
    · intro x hxu hxv
      have hxw : x ⬝ᵥ w = 0 := by simp [w, dotProduct_sub, hxu, hxv]
      simp [R, hxw]

private lemma witt_extend_rows {n : ℕ} {c : ℚ} (hc : 0 < c)
    (M0 : Matrix (Fin n) (Fin n) ℚ) (hM0 : M0 * M0ᵀ = c • (1 : Matrix (Fin n) (Fin n) ℚ)) :
    ∀ (m : ℕ) (hm : m ≤ n) (H₁ : Matrix (Fin m) (Fin n) ℚ),
      H₁ * H₁ᵀ = c • (1 : Matrix (Fin m) (Fin m) ℚ) →
      ∃ M : Matrix (Fin n) (Fin n) ℚ,
        M * Mᵀ = c • (1 : Matrix (Fin n) (Fin n) ℚ) ∧
        ∀ i : Fin m, M (Fin.castLE hm i) = H₁ i := by
  intro m
  induction m with
  | zero =>
    intro hm H₁ _
    exact ⟨M0, hM0, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro hm H₁ hH₁
    let H₁' : Matrix (Fin m) (Fin n) ℚ := Matrix.of fun i => H₁ i.castSucc
    have hH₁' : H₁' * H₁'ᵀ = c • (1 : Matrix (Fin m) (Fin m) ℚ) := by
      ext i j
      have hij := congrArg (fun X : Matrix _ _ ℚ => X i.castSucc j.castSucc) hH₁
      simpa [H₁', Matrix.mul_apply, Matrix.one_apply] using hij
    obtain ⟨M', hM', hM'_rows⟩ := ih (Nat.le_of_succ_le hm) H₁' hH₁'
    let idx : Fin n := ⟨m, hm⟩
    let u : Fin n → ℚ := M' idx
    let v : Fin n → ℚ := H₁ (Fin.last m)
    have hu : u ⬝ᵥ u = c := by
      have h := congrArg (fun X : Matrix _ _ ℚ => X idx idx) hM'
      simpa [u, mul_transpose_apply] using h
    have hv : v ⬝ᵥ v = c := by
      have h := congrArg (fun X : Matrix _ _ ℚ => X (Fin.last m) (Fin.last m)) hH₁
      simpa [v, mul_transpose_apply] using h
    obtain ⟨R, hR_orth, hRu, hR_fix⟩ := householder_step hc u v hu hv
    let M : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i => R (M' i)
    refine ⟨M, ?_, ?_⟩
    · ext i j
      have hij := congrArg (fun X : Matrix _ _ ℚ => X i j) hM'
      simp only [mul_transpose_apply, M, mat_of_row] at hij ⊢
      rw [hR_orth]
      exact hij
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · show R (M' idx) = v
        exact hRu
      · intro j
        have hidx : Fin.castLE hm j.castSucc = Fin.castLE (Nat.le_of_succ_le hm) j := rfl
        rw [show M (Fin.castLE hm j.castSucc) = R (M' (Fin.castLE (Nat.le_of_succ_le hm) j)) from rfl]
        have hrow : M' (Fin.castLE (Nat.le_of_succ_le hm) j) = H₁ j.castSucc := hM'_rows j
        rw [hrow]
        apply hR_fix
        · rw [← hrow]
          have hne : Fin.castLE (Nat.le_of_succ_le hm) j ≠ idx := by
            intro heq
            have : j.val = m := congrArg Fin.val heq
            omega
          have h := congrArg (fun X : Matrix _ _ ℚ => X (Fin.castLE (Nat.le_of_succ_le hm) j) idx) hM'
          simpa [u, mul_transpose_apply, Matrix.one_apply, hne] using h
        · have hne : j.castSucc ≠ Fin.last m := Fin.castSucc_ne_last j
          have h := congrArg (fun X : Matrix _ _ ℚ => X j.castSucc (Fin.last m)) hH₁
          simpa [v, mul_transpose_apply, Matrix.one_apply, hne] using h

private lemma rational_orth_complement {k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ 4 * k)
    (H₁ : Matrix (Fin m) (Fin (4 * k)) ℚ)
    (hH₁ : H₁ * H₁ᵀ = ((4 * k : ℕ) : ℚ) • (1 : Matrix (Fin m) (Fin m) ℚ)) :
    ∃ Q : Matrix (Fin (4 * k - m)) (Fin (4 * k)) ℚ,
      Q * Qᵀ = ((4 * k : ℕ) : ℚ) • (1 : Matrix (Fin (4 * k - m)) (Fin (4 * k - m)) ℚ) ∧
      H₁ * Qᵀ = 0 ∧
      H₁ᵀ * H₁ + Qᵀ * Q = ((4 * k : ℕ) : ℚ) • (1 : Matrix (Fin (4 * k)) (Fin (4 * k)) ℚ) := by
  have hc : (0 : ℚ) < ((4 * k : ℕ) : ℚ) := by positivity
  obtain ⟨M0, hM0⟩ := exists_rat_orth_matrix_4k k hk
  obtain ⟨M, hM, hM_top⟩ := witt_extend_rows hc M0 hM0 m hm H₁ hH₁
  let Q : Matrix (Fin (4 * k - m)) (Fin (4 * k)) ℚ :=
    Matrix.of fun i => M ⟨m + i.val, by omega⟩
  have hQ_orth : Q * Qᵀ = ((4 * k : ℕ) : ℚ) • (1 : Matrix (Fin (4 * k - m)) (Fin (4 * k - m)) ℚ) := by
    ext i j
    have hij := congrArg (fun X : Matrix _ _ ℚ => X ⟨m + i.val, by omega⟩ ⟨m + j.val, by omega⟩) hM
    simp only [mul_transpose_apply, Q, mat_of_row, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.mk.injEq, add_right_inj] at hij ⊢
    simpa [Fin.ext_iff] using hij
  have hHQ : H₁ * Qᵀ = 0 := by
    ext i j
    have hne : (Fin.castLE hm i : Fin (4 * k)) ≠ ⟨m + j.val, by omega⟩ := by
      intro heq
      have : i.val = m + j.val := congrArg Fin.val heq
      omega
    have hij := congrArg (fun X : Matrix _ _ ℚ => X (Fin.castLE hm i) ⟨m + j.val, by omega⟩) hM
    simp only [mul_transpose_apply, hM_top, Matrix.smul_apply, Matrix.one_apply, hne, ↓reduceIte,
      smul_eq_mul, mul_zero] at hij
    change H₁ i ⬝ᵥ Q j = 0; simpa [Q, mat_of_row] using hij
  have hMtM : Mᵀ * M = ((4 * k : ℕ) : ℚ) • (1 : Matrix (Fin (4 * k)) (Fin (4 * k)) ℚ) := by
    have hinv : M * ((((4 * k : ℕ) : ℚ)⁻¹) • Mᵀ) = 1 := by
      rw [Matrix.mul_smul, hM, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    have hinv2 := mul_eq_one_comm.mp hinv
    rw [Matrix.smul_mul] at hinv2
    have h2 := congrArg (fun X => ((4 * k : ℕ) : ℚ) • X) hinv2
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at h2
    exact h2
  have hsplit : H₁ᵀ * H₁ + Qᵀ * Q = Mᵀ * M := by
    ext x y
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    let e : Fin m ⊕ Fin (4 * k - m) ≃ Fin (4 * k) :=
      { toFun := fun s => match s with
          | Sum.inl i => Fin.castLE hm i
          | Sum.inr j => ⟨m + j.val, by omega⟩
        invFun := fun i =>
          if hi : i.val < m then Sum.inl ⟨i.val, hi⟩
          else Sum.inr ⟨i.val - m, by omega⟩
        left_inv := fun s => by
          cases s with
          | inl i => simp [i.isLt]
          | inr j =>
            have hnot : ¬ (m + j.val < m) := by omega
            simp [hnot]
        right_inv := fun i => by
          by_cases hi : i.val < m
          · simp [hi]
          · simp only [hi, ↓reduceDIte]
            ext; simp; omega }
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [e, hM_top i]
  exact ⟨Q, hQ_orth, hHQ, hsplit.trans hMtM⟩

/- ## Section 3: Lattice bases, unimodular lattices, and 5-line unimodular embedding -/

private def latSet {m N : ℕ} (B : Matrix (Fin m) (Fin N) ℚ) : Set (Fin N → ℚ) :=
  {v | ∃ z : Fin m → ℤ, v = (fun i => (z i : ℚ)) ᵥ* B}

private def dualSet {N : ℕ} (S : Set (Fin N → ℚ)) : Set (Fin N → ℚ) :=
  {w | ∀ v ∈ S, ∃ k : ℤ, w ⬝ᵥ v = k}

private def stdZLat (N : ℕ) : Set (Fin N → ℚ) :=
  {v | ∀ i : Fin N, ∃ k : ℤ, v i = k}

private lemma mem_latSet_zero {m N : ℕ} (B : Matrix (Fin m) (Fin N) ℚ) :
    (0 : Fin N → ℚ) ∈ latSet B :=
  ⟨0, by simp [zero_fun_vecMul]⟩

private lemma mem_latSet_add {m N : ℕ} {B : Matrix (Fin m) (Fin N) ℚ} {u v : Fin N → ℚ}
    (hu : u ∈ latSet B) (hv : v ∈ latSet B) : u + v ∈ latSet B := by
  rcases hu with ⟨z₁, rfl⟩
  rcases hv with ⟨z₂, rfl⟩
  refine ⟨z₁ + z₂, ?_⟩
  ext j; simp [Matrix.vecMul, dotProduct, Finset.sum_add_distrib, add_mul]

private lemma mem_latSet_neg {m N : ℕ} {B : Matrix (Fin m) (Fin N) ℚ} {u : Fin N → ℚ}
    (hu : u ∈ latSet B) : -u ∈ latSet B := by
  rcases hu with ⟨z, rfl⟩
  refine ⟨-z, ?_⟩
  ext j; simp [Matrix.vecMul, dotProduct, Finset.sum_neg_distrib]

private lemma mem_latSet_sub {m N : ℕ} {B : Matrix (Fin m) (Fin N) ℚ} {u v : Fin N → ℚ}
    (hu : u ∈ latSet B) (hv : v ∈ latSet B) : u - v ∈ latSet B := by
  rw [sub_eq_add_neg]; exact mem_latSet_add hu (mem_latSet_neg hv)

private lemma mem_latSet_zsmul {m N : ℕ} {B : Matrix (Fin m) (Fin N) ℚ} (c : ℤ) {u : Fin N → ℚ}
    (hu : u ∈ latSet B) : (c : ℚ) • u ∈ latSet B := by
  rcases hu with ⟨z, rfl⟩
  refine ⟨fun i => c * z i, ?_⟩
  ext j
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Int.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma mem_latSet_row {m N : ℕ} (B : Matrix (Fin m) (Fin N) ℚ) (i : Fin m) :
    B i ∈ latSet B := by
  refine ⟨fun j => if j = i then 1 else 0, ?_⟩
  ext k
  simp [Matrix.vecMul, dotProduct]

private lemma subgroup_zpow_has_basis :
    ∀ r : ℕ, ∀ (S : AddSubgroup (Fin r → ℤ)) (m : ℕ), 0 < m →
      (∀ x : Fin r → ℤ, (m : ℤ) • x ∈ S) →
      ∃ A : Matrix (Fin r) (Fin r) ℤ,
        A.det ≠ 0 ∧
        ∀ v : Fin r → ℤ, v ∈ S ↔ ∃ z : Fin r → ℤ, v = z ᵥ* A := by
  intro r
  induction r with
  | zero =>
    intro S m _ _
    refine ⟨0, by simp, fun v => ?_⟩
    have hv : v = 0 := funext fun i => Fin.elim0 i
    subst hv
    exact ⟨fun _ => ⟨0, by simp⟩, fun _ => S.zero_mem⟩
  | succ r ih =>
    intro S m hm hcontain
    classical
    have hex_pos : ∃ t : ℕ, 0 < t ∧ ∃ v ∈ S, v 0 = (t : ℤ) := by
      let e0 : Fin (r + 1) → ℤ := fun i => if i = 0 then 1 else 0
      refine ⟨m, hm, (m : ℤ) • e0, hcontain e0, ?_⟩
      simp [e0]
    let t0 : ℕ := Nat.find hex_pos
    have ht0_spec : 0 < t0 ∧ ∃ v ∈ S, v 0 = (t0 : ℤ) := Nat.find_spec hex_pos
    have ht0_pos : 0 < t0 := ht0_spec.1
    obtain ⟨v0, hv0_mem, hv0_zero⟩ := ht0_spec.2
    have hdiv : ∀ v ∈ S, (t0 : ℤ) ∣ v 0 := by
      intro v hv
      let q : ℤ := v 0 / (t0 : ℤ)
      let rem : ℤ := v 0 % (t0 : ℤ)
      have hrem_nn : 0 ≤ rem := Int.emod_nonneg _ (by omega)
      have hrem_lt : rem < (t0 : ℤ) := Int.emod_lt_of_pos _ (by omega)
      have hrem_eq : (v - q • v0) 0 = rem := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hv0_zero]
        have h := Int.mul_ediv_add_emod (v 0) (t0 : ℤ)
        linarith
      have hrem0 : rem = 0 := by
        by_contra hne
        have hpos_nat : 0 < rem.toNat := by omega
        have hlt_nat : rem.toNat < t0 := by omega
        have hmem_sub : v - q • v0 ∈ S := S.sub_mem hv (S.zsmul_mem hv0_mem q)
        have hcast : ((rem.toNat : ℕ) : ℤ) = rem := Int.toNat_of_nonneg hrem_nn
        exact Nat.find_min hex_pos hlt_nat ⟨hpos_nat, v - q • v0, hmem_sub, hrem_eq.trans hcast.symm⟩
      exact Int.dvd_of_emod_eq_zero hrem0
    let embed : (Fin r → ℤ) →+ (Fin (r + 1) → ℤ) :=
      { toFun := fun x => Fin.cons 0 x
        map_zero' := by ext i; refine Fin.cases ?_ ?_ i <;> simp
        map_add' := fun x y => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    let S' : AddSubgroup (Fin r → ℤ) := S.comap embed
    have hcontain' : ∀ x : Fin r → ℤ, (m : ℤ) • x ∈ S' := by
      intro x
      show embed ((m : ℤ) • x) ∈ S
      have : embed ((m : ℤ) • x) = (m : ℤ) • embed x := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp [embed]
      rw [this]
      exact hcontain (embed x)
    obtain ⟨A', hA'_det, hA'_iff⟩ := ih S' m hm hcontain'
    let A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
      Matrix.of fun i => Fin.cases v0 (fun j => embed (A' j)) i
    have hA_det : A.det = (t0 : ℤ) * A'.det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have htail : (∑ i : Fin r, (-1 : ℤ) ^ (i.succ : ℕ) * A i.succ 0 *
          (A.submatrix i.succ.succAbove Fin.succ).det) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have h0 : A i.succ 0 = 0 := by simp [A, embed]
        simp [h0]
      rw [htail, add_zero]
      have hsub : A.submatrix (0 : Fin (r + 1)).succAbove Fin.succ = A' := by
        ext i j; simp [A, embed, Fin.succAbove_zero]
      rw [hsub]
      simp [A, hv0_zero]
    refine ⟨A, ?_, ?_⟩
    · rw [hA_det]; exact mul_ne_zero (by omega) hA'_det
    · intro v
      constructor
      · intro hv
        obtain ⟨q, hq⟩ := hdiv v hv
        let w : Fin (r + 1) → ℤ := v - q • v0
        have hw_mem : w ∈ S := S.sub_mem hv (S.zsmul_mem hv0_mem q)
        have hw_zero : w 0 = 0 := by
          simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hv0_zero, hq]; ring
        let w' : Fin r → ℤ := fun j => w j.succ
        have hw'_eq : embed w' = w := by
          ext i; refine Fin.cases ?_ ?_ i
          · simp [embed, hw_zero]
          · intro j; simp [embed, w']
        have hw'_mem : w' ∈ S' := by show embed w' ∈ S; rw [hw'_eq]; exact hw_mem
        obtain ⟨z', hz'⟩ := (hA'_iff w').mp hw'_mem
        refine ⟨Fin.cons q z', ?_⟩
        ext i
        have hvec : (Fin.cons q z' ᵥ* A) i = q * v0 i + ∑ j : Fin r, z' j * embed (A' j) i := by
          simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.cons_zero,
            Fin.cons_succ, A, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
        rw [hvec]
        have hsum : (∑ j : Fin r, z' j * embed (A' j) i) = w i := by
          rw [← hw'_eq]
          refine Fin.cases ?_ ?_ i
          · simp [embed]
          · intro k
            simp only [embed, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.cons_succ]
            have hk := congrFun hz' k
            simpa [Matrix.vecMul, dotProduct] using hk.symm
        rw [hsum]
        simp [w]
      · rintro ⟨z, rfl⟩
        have hsum : z ᵥ* A = (z 0) • v0 + ∑ j : Fin r, (z j.succ) • embed (A' j) := by
          ext i
          simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, A, Matrix.of_apply,
            Fin.cases_zero, Fin.cases_succ, Pi.add_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
        rw [hsum]
        refine S.add_mem (S.zsmul_mem hv0_mem _) ?_
        refine S.sum_mem fun j _ => S.zsmul_mem ?_ _
        have hj : A' j ∈ S' := (hA'_iff (A' j)).mpr ⟨fun k => if k = j then 1 else 0, by
          ext l; simp [Matrix.vecMul, dotProduct]⟩
        exact hj

private lemma subgroup_qpow_has_basis {r : ℕ} (S : AddSubgroup (Fin r → ℚ))
    (m₁ m₂ : ℕ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hlo : ∀ x : Fin r → ℤ, (fun i => ((m₁ : ℚ) * (x i : ℚ))) ∈ S)
    (hhi : ∀ v ∈ S, ∀ i : Fin r, ∃ k : ℤ, (m₂ : ℚ) * v i = k) :
    ∃ B : Matrix (Fin r) (Fin r) ℚ,
      B.det ≠ 0 ∧ ∀ v : Fin r → ℚ, v ∈ S ↔ v ∈ latSet B := by
  have hm₂q : (m₂ : ℚ) ≠ 0 := by exact_mod_cast hm₂.ne'
  let scale : (Fin r → ℤ) →+ (Fin r → ℚ) :=
    { toFun := fun x i => (x i : ℚ) / (m₂ : ℚ)
      map_zero' := by ext i; simp
      map_add' := fun x y => by ext i; simp [add_div] }
  let SZ : AddSubgroup (Fin r → ℤ) := S.comap scale
  have hSZ_contain : ∀ x : Fin r → ℤ, ((m₁ * m₂ : ℕ) : ℤ) • x ∈ SZ := by
    intro x
    show scale (((m₁ * m₂ : ℕ) : ℤ) • x) ∈ S
    have heq : scale (((m₁ * m₂ : ℕ) : ℤ) • x) = fun i => (m₁ : ℚ) * (x i : ℚ) := by
      ext i
      simp only [scale, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, smul_eq_mul,
        Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      field_simp [hm₂q]
    rw [heq]
    exact hlo x
  obtain ⟨A, hA_det, hA_iff⟩ := subgroup_zpow_has_basis r SZ (m₁ * m₂) (Nat.mul_pos hm₁ hm₂) hSZ_contain
  let B : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun i j => (A i j : ℚ) / (m₂ : ℚ)
  have hB_eq : B = ((m₂ : ℚ)⁻¹) • A.map (Int.cast : ℤ → ℚ) := by
    ext i j; simp [B, div_eq_inv_mul]
  have hB_det : B.det ≠ 0 := by
    rw [hB_eq, Matrix.det_smul, mat_map_intCast_det, Fintype.card_fin]
    refine mul_ne_zero (pow_ne_zero r (inv_ne_zero hm₂q)) ?_
    exact_mod_cast hA_det
  refine ⟨B, hB_det, fun v => ?_⟩
  constructor
  · intro hv
    choose w hw using hhi v hv
    have hv_eq : v = scale w := by
      ext i
      simp only [scale, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      exact (eq_div_iff hm₂q).mpr (by rw [mul_comm]; exact hw i)
    have hw_mem : w ∈ SZ := by show scale w ∈ S; rw [← hv_eq]; exact hv
    obtain ⟨z, hz⟩ := (hA_iff w).mp hw_mem
    refine ⟨z, ?_⟩
    rw [hv_eq]
    ext j
    simp only [scale, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hz, Matrix.vecMul, dotProduct,
      Int.cast_sum, Int.cast_mul, B, Matrix.of_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  · rintro ⟨z, rfl⟩
    have heq : (fun i => (z i : ℚ)) ᵥ* B = scale (z ᵥ* A) := by
      ext j
      simp only [scale, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.vecMul, dotProduct,
        B, Matrix.of_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    exact (hA_iff (z ᵥ* A)).mpr ⟨z, rfl⟩

private lemma dualSet_latSet_sq {r : ℕ} {B : Matrix (Fin r) (Fin r) ℚ} (hB : B.det ≠ 0) :
    dualSet (latSet B) = latSet (B⁻¹)ᵀ := by
  have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have hmul : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB_unit
  have hmul' : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hB_unit
  ext w
  constructor
  · intro hw
    let c : Fin r → ℚ := fun i => w ⬝ᵥ B i
    have hcZ : ∀ i : Fin r, ∃ k : ℤ, c i = k := fun i => hw (B i) (mem_latSet_row B i)
    choose z hz using hcZ
    refine ⟨z, ?_⟩
    have hc_eq : B *ᵥ w = fun i => (z i : ℚ) := by
      ext i
      have hi := hz i
      simpa [c, Matrix.mulVec, dotProduct, mul_comm] using hi
    have hw_eq : w = B⁻¹ *ᵥ (fun i => (z i : ℚ)) := by
      rw [← hc_eq, Matrix.mulVec_mulVec, hmul', Matrix.one_mulVec]
    rw [hw_eq]
    ext j
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  · rintro ⟨z, rfl⟩ v ⟨y, rfl⟩
    have hdot : ((fun i => (z i : ℚ)) ᵥ* (B⁻¹)ᵀ) ⬝ᵥ ((fun i => (y i : ℚ)) ᵥ* B) =
        ∑ i : Fin r, (z i : ℚ) * (y i : ℚ) := by
      have h1 : (fun i => (z i : ℚ)) ᵥ* (B⁻¹)ᵀ = B⁻¹ *ᵥ (fun i => (z i : ℚ)) := by
        ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      rw [h1]
      calc (B⁻¹ *ᵥ fun i => (z i : ℚ)) ⬝ᵥ ((fun i => (y i : ℚ)) ᵥ* B)
          = (B *ᵥ (B⁻¹ *ᵥ fun i => (z i : ℚ))) ⬝ᵥ (fun i => (y i : ℚ)) := by
              simp only [dotProduct, Matrix.mulVec, Matrix.vecMul, Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
        _ = (fun i => (z i : ℚ)) ⬝ᵥ (fun i => (y i : ℚ)) := by
              rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
        _ = ∑ i : Fin r, (z i : ℚ) * (y i : ℚ) := rfl
    refine ⟨∑ i : Fin r, z i * y i, ?_⟩
    rw [hdot]; push_cast; rfl

private lemma dualSet_dualSet_sq {r : ℕ} {B : Matrix (Fin r) (Fin r) ℚ} (hB : B.det ≠ 0) :
    dualSet (dualSet (latSet B)) = latSet B := by
  have hBt : ((B⁻¹)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hB
  rw [dualSet_latSet_sq hB, dualSet_latSet_sq hBt]
  have hinv : (((B⁻¹)ᵀ)⁻¹)ᵀ = B := by
    have h1 : (B⁻¹)ᵀ * Bᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB),
        Matrix.transpose_one]
    have h2 : ((B⁻¹)ᵀ)⁻¹ = Bᵀ := by
      have hL := Matrix.nonsing_inv_mul (B⁻¹)ᵀ (isUnit_iff_ne_zero.mpr hBt)
      calc ((B⁻¹)ᵀ)⁻¹ = ((B⁻¹)ᵀ)⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = ((B⁻¹)ᵀ)⁻¹ * ((B⁻¹)ᵀ * Bᵀ) := by rw [h1]
        _ = (((B⁻¹)ᵀ)⁻¹ * (B⁻¹)ᵀ) * Bᵀ := (Matrix.mul_assoc ..).symm
        _ = 1 * Bᵀ := by rw [hL]
        _ = Bᵀ := Matrix.one_mul _
    rw [h2, Matrix.transpose_transpose]
  rw [hinv]

private lemma dualSet_stdZLat (r : ℕ) : dualSet (stdZLat r) = stdZLat r := by
  have h1 : stdZLat r = latSet (1 : Matrix (Fin r) (Fin r) ℚ) := by
    ext v
    constructor
    · intro hv
      choose z hz using hv
      exact ⟨z, by ext i; rw [Matrix.vecMul_one]; exact hz i⟩
    · rintro ⟨z, rfl⟩ i
      exact ⟨z i, by rw [Matrix.vecMul_one]⟩
  have hinv1 : (1 : Matrix (Fin r) (Fin r) ℚ)⁻¹ = 1 := by
    have hL := Matrix.nonsing_inv_mul (1 : Matrix (Fin r) (Fin r) ℚ) (by simp)
    simpa using hL
  rw [h1, dualSet_latSet_sq (by simp), hinv1, Matrix.transpose_one]

private def IsUnimodular (n N : ℕ) (B : Matrix (Fin n) (Fin N) ℚ) : Prop :=
  (∀ i j : Fin n, ∃ k : ℤ, (B * Bᵀ) i j = k) ∧ (B * Bᵀ).det = 1

private lemma unimodular_dot_int {n N : ℕ} {B : Matrix (Fin n) (Fin N) ℚ}
    (hU : IsUnimodular n N B) {u v : Fin N → ℚ}
    (hu : u ∈ latSet B) (hv : v ∈ latSet B) : ∃ k : ℤ, u ⬝ᵥ v = k := by
  rcases hu with ⟨z₁, rfl⟩
  rcases hv with ⟨z₂, rfl⟩
  choose G hG using hU.1
  have hdot : ((fun i => (z₁ i : ℚ)) ᵥ* B) ⬝ᵥ ((fun i => (z₂ i : ℚ)) ᵥ* B) =
      ∑ i : Fin n, ∑ j : Fin n, (z₁ i : ℚ) * (G i j : ℚ) * (z₂ j : ℚ) := by
    simp only [dotProduct, Matrix.vecMul]
    calc ∑ k : Fin N, (∑ i : Fin n, (z₁ i : ℚ) * B i k) * (∑ j : Fin n, (z₂ j : ℚ) * B j k)
        = ∑ k : Fin N, ∑ i : Fin n, ∑ j : Fin n, (z₁ i : ℚ) * B i k * ((z₂ j : ℚ) * B j k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin N, (z₁ i : ℚ) * B i k * ((z₂ j : ℚ) * B j k) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, (z₁ i : ℚ) * (B * Bᵀ) i j * (z₂ j : ℚ) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ i : Fin n, ∑ j : Fin n, (z₁ i : ℚ) * (G i j : ℚ) * (z₂ j : ℚ) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hG i j]
  refine ⟨∑ i : Fin n, ∑ j : Fin n, z₁ i * G i j * z₂ j, ?_⟩
  rw [hdot]; push_cast; rfl

private lemma unimodular_embedding_of_basis {r : ℕ} (B0 : Matrix (Fin r) (Fin r) ℚ)
    (hB0_det : B0.det ≠ 0) (hB0_int : ∀ i j : Fin r, ∃ k : ℤ, (B0 * B0ᵀ) i j = k) :
    ∃ B : Matrix (Fin r) (Fin r) ℚ,
      IsUnimodular r r B ∧ latSet B0 ⊆ latSet B ∧ dualSet (latSet B) = latSet B := by
  have hL0_sub_dual : latSet B0 ⊆ dualSet (latSet B0) := by
    rintro u ⟨z₁, rfl⟩ v ⟨z₂, rfl⟩
    choose G hG using hB0_int
    have hdot : ((fun i => (z₁ i : ℚ)) ᵥ* B0) ⬝ᵥ ((fun i => (z₂ i : ℚ)) ᵥ* B0) =
        ∑ i : Fin r, ∑ j : Fin r, (z₁ i : ℚ) * (G i j : ℚ) * (z₂ j : ℚ) := by
      simp only [dotProduct, Matrix.vecMul]
      calc ∑ k : Fin r, (∑ i : Fin r, (z₁ i : ℚ) * B0 i k) * (∑ j : Fin r, (z₂ j : ℚ) * B0 j k)
          = ∑ k : Fin r, ∑ i : Fin r, ∑ j : Fin r, (z₁ i : ℚ) * B0 i k * ((z₂ j : ℚ) * B0 j k) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
        _ = ∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r, (z₁ i : ℚ) * B0 i k * ((z₂ j : ℚ) * B0 j k) := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i : Fin r, ∑ j : Fin r, (z₁ i : ℚ) * (B0 * B0ᵀ) i j * (z₂ j : ℚ) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ i : Fin r, ∑ j : Fin r, (z₁ i : ℚ) * (G i j : ℚ) * (z₂ j : ℚ) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hG i j]
    exact ⟨∑ i : Fin r, ∑ j : Fin r, z₁ i * G i j * z₂ j, by rw [hdot]; push_cast; rfl⟩
  -- Common denominators for B0 and B0⁻¹
  have hden_mat : ∀ M : Matrix (Fin r) (Fin r) ℚ, ∃ d : ℕ, 0 < d ∧
      ∀ i j : Fin r, ∃ k : ℤ, (d : ℚ) * M i j = k := by
    intro M
    let d : ℕ := ∏ i : Fin r, ∏ j : Fin r, (M i j).den
    have hd_pos : 0 < d := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (M i j).pos
    refine ⟨d, hd_pos, fun i j => ?_⟩
    have hdvd : (M i j).den ∣ d := by
      have h1 : (M i j).den ∣ ∏ j' : Fin r, (M i j').den :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      exact dvd_trans h1 (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    rcases hdvd with ⟨q, hq⟩
    refine ⟨(q : ℤ) * (M i j).num, ?_⟩
    rw [hq, Nat.cast_mul, mul_comm ((M i j).den : ℚ) (q : ℚ), mul_assoc, Rat.den_mul_eq_num]
    push_cast; ring
  obtain ⟨d1, hd1_pos, hd1⟩ := hden_mat B0
  obtain ⟨d2, hd2_pos, hd2⟩ := hden_mat B0⁻¹
  have hB0_inv_mul : B0⁻¹ * B0 = 1 := Matrix.nonsing_inv_mul B0 (isUnit_iff_ne_zero.mpr hB0_det)
  have hL0_hi : ∀ v ∈ latSet B0, ∀ j : Fin r, ∃ k : ℤ, (d1 : ℚ) * v j = k := by
    rintro v ⟨z, rfl⟩ j
    choose M1 hM1 using hd1
    refine ⟨∑ i : Fin r, z i * M1 i j, ?_⟩
    simp only [Matrix.vecMul, dotProduct, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [← hM1 i j]; ring
  have hL0_lo : ∀ x : Fin r → ℤ, (fun j => (d2 : ℚ) * (x j : ℚ)) ∈ latSet B0 := by
    intro x
    choose M2 hM2 using hd2
    refine ⟨fun i => ∑ k : Fin r, x k * M2 k i, ?_⟩
    ext j
    simp only [Matrix.vecMul, dotProduct, Int.cast_sum, Int.cast_mul]
    have hcalc : (∑ i : Fin r, (∑ k : Fin r, (x k : ℚ) * (M2 k i : ℚ)) * B0 i j) =
        ∑ k : Fin r, (d2 : ℚ) * (x k : ℚ) * (B0⁻¹ * B0) k j := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [← hM2 k i]; ring
    rw [hcalc, hB0_inv_mul]
    simp [Matrix.one_apply]
  -- Subgroup Ssum = L₀ + ℤ^r has a full-rank basis
  let Ssum : AddSubgroup (Fin r → ℚ) :=
    { carrier := {v | ∃ a ∈ latSet B0, ∃ b ∈ stdZLat r, v = a + b}
      zero_mem' := ⟨0, mem_latSet_zero B0, 0, fun _ => ⟨0, rfl⟩, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ + a₂, mem_latSet_add ha₁ ha₂, b₁ + b₂, ?_, by abel⟩
        intro i; rcases hb₁ i with ⟨k₁, hk₁⟩; rcases hb₂ i with ⟨k₂, hk₂⟩
        exact ⟨k₁ + k₂, by simp [hk₁, hk₂]⟩
      neg_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨-a, mem_latSet_neg ha, -b, ?_, by abel⟩
        intro i; rcases hb i with ⟨k, hk⟩; exact ⟨-k, by simp [hk]⟩ }
  obtain ⟨Bsum, hBsum_det, hBsum_iff⟩ := subgroup_qpow_has_basis Ssum 1 d1 (by omega) hd1_pos
    (fun x => ⟨0, mem_latSet_zero B0, fun i => (x i : ℚ), fun i => ⟨x i, rfl⟩, by ext i; simp⟩)
    (fun v hv j => by
      rcases hv with ⟨a, ha, b, hb, rfl⟩
      rcases hL0_hi a ha j with ⟨ka, hka⟩
      rcases hb j with ⟨kb, hkb⟩
      exact ⟨ka + (d1 : ℤ) * kb, by simp [mul_add, hka, hkb]⟩)
  have hSsum_eq : (Ssum : Set (Fin r → ℚ)) = latSet Bsum := Set.ext hBsum_iff
  have hSsum_dual : dualSet (latSet Bsum) = dualSet (latSet B0) ∩ stdZLat r := by
    rw [← hSsum_eq]
    ext w
    constructor
    · intro hw
      refine ⟨fun a ha => hw a ⟨a, ha, 0, fun _ => ⟨0, rfl⟩, by simp⟩, ?_⟩
      rw [← dualSet_stdZLat r]
      exact fun b hb => hw b ⟨0, mem_latSet_zero B0, b, hb, by simp⟩
    · rintro ⟨hw0, hwZ⟩ v ⟨a, ha, b, hb, rfl⟩
      rcases hw0 a ha with ⟨k₁, hk₁⟩
      rw [← dualSet_stdZLat r] at hwZ
      rcases hwZ b hb with ⟨k₂, hk₂⟩
      exact ⟨k₁ + k₂, by rw [dotProduct_add, hk₁, hk₂]; push_cast; rfl⟩
  have hDualInter_dual : dualSet (dualSet (latSet B0) ∩ stdZLat r) = (Ssum : Set (Fin r → ℚ)) := by
    rw [← hSsum_dual, dualSet_dualSet_sq hBsum_det, hSsum_eq]
  -- Now define K = L₀ + (L₀* ∩ ℤ^r)
  let SK : AddSubgroup (Fin r → ℚ) :=
    { carrier := {v | ∃ a ∈ latSet B0, ∃ b ∈ dualSet (latSet B0) ∩ stdZLat r, v = a + b}
      zero_mem' := ⟨0, mem_latSet_zero B0, 0,
        ⟨fun _ _ => ⟨0, by simp⟩, fun _ => ⟨0, rfl⟩⟩, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, ⟨hb₁d, hb₁z⟩, rfl⟩ ⟨a₂, ha₂, b₂, ⟨hb₂d, hb₂z⟩, rfl⟩
        refine ⟨a₁ + a₂, mem_latSet_add ha₁ ha₂, b₁ + b₂, ⟨?_, ?_⟩, by abel⟩
        · intro u hu
          rcases hb₁d u hu with ⟨k₁, hk₁⟩; rcases hb₂d u hu with ⟨k₂, hk₂⟩
          exact ⟨k₁ + k₂, by rw [add_dotProduct, hk₁, hk₂]; push_cast; rfl⟩
        · intro i
          rcases hb₁z i with ⟨k₁, hk₁⟩; rcases hb₂z i with ⟨k₂, hk₂⟩
          exact ⟨k₁ + k₂, by simp [hk₁, hk₂]⟩
      neg_mem' := by
        rintro _ ⟨a, ha, b, ⟨hbd, hbz⟩, rfl⟩
        refine ⟨-a, mem_latSet_neg ha, -b, ⟨?_, ?_⟩, by abel⟩
        · intro u hu
          rcases hbd u hu with ⟨k, hk⟩
          exact ⟨-k, by rw [neg_dotProduct, hk]; push_cast; rfl⟩
        · intro i; rcases hbz i with ⟨k, hk⟩; exact ⟨-k, by simp [hk]⟩ }
  obtain ⟨B, hB_det, hB_iff⟩ := subgroup_qpow_has_basis SK d2 d1 hd2_pos hd1_pos
    (fun x => ⟨fun j => (d2 : ℚ) * (x j : ℚ), hL0_lo x, 0,
      ⟨fun _ _ => ⟨0, by simp⟩, fun _ => ⟨0, rfl⟩⟩, by simp⟩)
    (fun v hv j => by
      rcases hv with ⟨a, ha, b, ⟨_, hbz⟩, rfl⟩
      rcases hL0_hi a ha j with ⟨ka, hka⟩
      rcases hbz j with ⟨kb, hkb⟩
      exact ⟨ka + (d1 : ℤ) * kb, by simp [mul_add, hka, hkb]⟩)
  have hSK_eq : (SK : Set (Fin r → ℚ)) = latSet B := Set.ext hB_iff
  have hL0_sub_K : latSet B0 ⊆ latSet B := by
    intro a ha
    rw [← hSK_eq]
    exact ⟨a, ha, 0, ⟨fun _ _ => ⟨0, by simp⟩, fun _ => ⟨0, rfl⟩⟩, by simp⟩
  have hK_self_dual : dualSet (latSet B) = latSet B := by
    rw [← hSK_eq]
    ext w
    constructor
    · intro hw
      have hw_dual0 : w ∈ dualSet (latSet B0) := fun a ha =>
        hw a ⟨a, ha, 0, ⟨fun _ _ => ⟨0, by simp⟩, fun _ => ⟨0, rfl⟩⟩, by simp⟩
      have hw_sum : w ∈ (Ssum : Set (Fin r → ℚ)) := by
        rw [← hDualInter_dual]
        exact fun b hb => hw b ⟨0, mem_latSet_zero B0, b, hb, by simp⟩
      rcases hw_sum with ⟨a, ha, b, hbZ, rfl⟩
      have hb_dual0 : b ∈ dualSet (latSet B0) := by
        intro u hu
        rcases hw_dual0 u hu with ⟨k₁, hk₁⟩
        rcases hL0_sub_dual ha u hu with ⟨k₂, hk₂⟩
        refine ⟨k₁ - k₂, ?_⟩
        rw [add_dotProduct] at hk₁
        push_cast; linarith
      exact ⟨a, ha, b, ⟨hb_dual0, hbZ⟩, rfl⟩
    · rintro ⟨a₁, ha₁, b₁, ⟨hb₁d, hb₁z⟩, rfl⟩ v ⟨a₂, ha₂, b₂, ⟨hb₂d, hb₂z⟩, rfl⟩
      rcases hL0_sub_dual ha₁ a₂ ha₂ with ⟨k₁, hk₁⟩
      rcases hb₂d a₁ ha₁ with ⟨k₂, hk₂⟩
      rcases hb₁d a₂ ha₂ with ⟨k₃, hk₃⟩
      have hb_dot : ∃ k₄ : ℤ, b₁ ⬝ᵥ b₂ = k₄ := by
        rw [← dualSet_stdZLat r] at hb₁z
        exact hb₁z b₂ hb₂z
      rcases hb_dot with ⟨k₄, hk₄⟩
      refine ⟨k₁ + k₂ + k₃ + k₄, ?_⟩
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm a₁ b₂, hk₁, hk₂, hk₃, hk₄]
      push_cast; ring
  have hB_unim : IsUnimodular r r B := by
    have hB_int : ∀ i j : Fin r, ∃ k : ℤ, (B * Bᵀ) i j = k := by
      intro i j
      have hi : B i ∈ dualSet (latSet B) := by rw [hK_self_dual]; exact mem_latSet_row B i
      exact hi (B j) (mem_latSet_row B j)
    refine ⟨hB_int, ?_⟩
    have hlat_eq : latSet (B⁻¹)ᵀ = latSet B := by
      rw [← dualSet_latSet_sq hB_det, hK_self_dual]
    have hBBt_det_int : ∃ k : ℤ, (B * Bᵀ).det = k := by
      choose G hG using hB_int
      refine ⟨(Matrix.of G).det, ?_⟩
      have hmat : B * Bᵀ = (Matrix.of G).map (Int.cast : ℤ → ℚ) := by
        ext i j; simp [hG i j]
      rw [hmat, mat_map_intCast_det]
    have hBBt_inv_int : ∀ i j : Fin r, ∃ k : ℤ, ((B * Bᵀ)⁻¹) i j = k := by
      have hrow_in : ∀ i : Fin r, (B⁻¹)ᵀ i ∈ latSet B := fun i => by
        rw [← hlat_eq]; exact mem_latSet_row (B⁻¹)ᵀ i
      intro i j
      have hi : (B⁻¹)ᵀ i ∈ dualSet (latSet B) := by rw [hK_self_dual]; exact hrow_in i
      have hdot := hi ((B⁻¹)ᵀ j) (hrow_in j)
      have hinv_eq : (B * Bᵀ)⁻¹ = (B⁻¹)ᵀ * B⁻¹ := by
        have h1 : (B * Bᵀ) * ((B⁻¹)ᵀ * B⁻¹) = 1 := by
          have hBt : Bᵀ * (B⁻¹)ᵀ = 1 := by
            rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB_det),
              Matrix.transpose_one]
          calc (B * Bᵀ) * ((B⁻¹)ᵀ * B⁻¹) = B * (Bᵀ * (B⁻¹)ᵀ) * B⁻¹ := by simp [Matrix.mul_assoc]
            _ = B * 1 * B⁻¹ := by rw [hBt]
            _ = B * B⁻¹ := by rw [Matrix.mul_one]
            _ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB_det)
        have hBBt_det : (B * Bᵀ).det ≠ 0 := by
          rw [Matrix.det_mul, Matrix.det_transpose]; exact mul_ne_zero hB_det hB_det
        have hL := Matrix.nonsing_inv_mul (B * Bᵀ) (isUnit_iff_ne_zero.mpr hBBt_det)
        calc (B * Bᵀ)⁻¹ = (B * Bᵀ)⁻¹ * 1 := (Matrix.mul_one _).symm
          _ = (B * Bᵀ)⁻¹ * ((B * Bᵀ) * ((B⁻¹)ᵀ * B⁻¹)) := by rw [h1]
          _ = ((B * Bᵀ)⁻¹ * (B * Bᵀ)) * ((B⁻¹)ᵀ * B⁻¹) := (Matrix.mul_assoc ..).symm
          _ = (B⁻¹)ᵀ * B⁻¹ := by rw [hL, Matrix.one_mul]
      rw [hinv_eq]
      have : ((B⁻¹)ᵀ * B⁻¹) i j = (B⁻¹)ᵀ i ⬝ᵥ (B⁻¹)ᵀ j := by
        rw [← Matrix.transpose_transpose B⁻¹]; rfl
      rw [this]; exact hdot
    have hBBt_inv_det_int : ∃ k : ℤ, ((B * Bᵀ)⁻¹).det = k := by
      choose H hH using hBBt_inv_int
      refine ⟨(Matrix.of H).det, ?_⟩
      have hmat : (B * Bᵀ)⁻¹ = (Matrix.of H).map (Int.cast : ℤ → ℚ) := by ext i j; simp [hH i j]
      rw [hmat, mat_map_intCast_det]
    rcases hBBt_det_int with ⟨d, hd⟩
    rcases hBBt_inv_det_int with ⟨e, he⟩
    have hde : (d : ℚ) * (e : ℚ) = 1 := by
      rw [← hd, ← he, ← Matrix.det_mul,
        Matrix.mul_nonsing_inv (B * Bᵀ) (isUnit_iff_ne_zero.mpr (by
          rw [Matrix.det_mul, Matrix.det_transpose]; exact mul_ne_zero hB_det hB_det)),
        Matrix.det_one]
    have hdeZ : d * e = 1 := by exact_mod_cast hde
    have hd_pos : 0 < (B * Bᵀ).det := by
      rw [Matrix.det_mul, Matrix.det_transpose]; exact mul_self_pos.mpr hB_det
    have hd_posZ : 0 < d := by
      have : (0 : ℚ) < (d : ℚ) := by rwa [← hd]
      exact_mod_cast this
    have hd1 : d = 1 := by
      have h1 := Int.eq_one_or_neg_one_of_mul_eq_one hdeZ
      omega
    rw [hd, hd1]; norm_num
  exact ⟨B, hB_unim, hL0_sub_K, hK_self_dual⟩

/- ## Section 4: Primitive vector extension and Hermite's bound in `ℚ` -/

private lemma primitive_extend_unimodular {m : ℕ} (z : Fin (m + 1) → ℤ)
    (hprim : ∀ d : ℕ, 1 < d → ¬ ∀ i, (d : ℤ) ∣ z i) (hz : z ≠ 0) :
    ∃ U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ,
      (U.det = 1 ∨ U.det = -1) ∧ U 0 = z := by
  -- Strong induction on ∑ i, (z i).natAbs
  suffices h : ∀ S : ℕ, ∀ z : Fin (m + 1) → ℤ,
      (∑ i : Fin (m + 1), (z i).natAbs) = S →
      (∀ d : ℕ, 1 < d → ¬ ∀ i, (d : ℤ) ∣ z i) →
      z ≠ 0 →
      ∃ U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ,
        (U.det = 1 ∨ U.det = -1) ∧ U 0 = z by
    exact h _ z rfl hprim hz
  intro S
  induction S using Nat.strong_induction_on with
  | h S ih =>
    intro z hS hprim hz
    let supp := Finset.univ.filter (fun i : Fin (m + 1) => z i ≠ 0)
    have hsupp_ne : supp.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hz; funext i
      by_contra hni
      have : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩
      rw [hemp] at this; simp at this
    by_cases hcard1 : supp.card = 1
    · rcases Finset.card_eq_one.mp hcard1 with ⟨i0, hi0⟩
      have hzi0_ne : z i0 ≠ 0 := by
        have : i0 ∈ supp := by rw [hi0]; exact Finset.mem_singleton_self i0
        exact (Finset.mem_filter.mp this).2
      have hother : ∀ j : Fin (m + 1), j ≠ i0 → z j = 0 := by
        intro j hj
        by_contra hnj
        have : j ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnj⟩
        rw [hi0, Finset.mem_singleton] at this
        exact hj this
      have habs1 : (z i0).natAbs = 1 := by
        by_contra hne1
        have hpos : 0 < (z i0).natAbs := Int.natAbs_pos.mpr hzi0_ne
        have hgt1 : 1 < (z i0).natAbs := by omega
        apply hprim (z i0).natAbs hgt1
        intro j
        by_cases hj : j = i0
        · subst hj; exact Int.natAbs_dvd_self
        · rw [hother j hj]; exact dvd_zero _
      have hzi0_pm : z i0 = 1 ∨ z i0 = -1 := Int.natAbs_eq_iff.mp habs1
      let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i0
      let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
        Matrix.of fun r c => if c = σ r then (if r = 0 then z i0 else 1) else 0
      refine ⟨U, ?_, ?_⟩
      · have hU_eq : U = Matrix.diagonal (fun r => if r = 0 then z i0 else 1) *
            (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ).submatrix σ id := by
          ext r c
          simp [U, Matrix.diagonal_mul, Matrix.one_apply, eq_comm]
        rw [hU_eq, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permute, Matrix.det_one, mul_one]
        have hprod : (∏ r : Fin (m + 1), if r = 0 then z i0 else 1) = z i0 := by
          rw [Finset.prod_ite_eq']; simp
        rw [hprod]
        rcases hzi0_pm with h1 | h1 <;>
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h2 | h2 <;>
          simp [h1, h2]
      · funext c
        simp only [U, Matrix.of_apply, ↓reduceIte, σ, Equiv.swap_apply_left]
        by_cases hc : c = i0
        · subst hc; simp
        · simp [hc, hother c hc]
    · have hcard2 : 2 ≤ supp.card := by
        have := Finset.card_pos.mpr hsupp_ne
        omega
      rcases Finset.one_lt_card.mp (by omega : 1 < supp.card) with ⟨a, ha, b, hb, hab⟩
      have hza : z a ≠ 0 := (Finset.mem_filter.mp ha).2
      have hzb : z b ≠ 0 := (Finset.mem_filter.mp hb).2
      -- Pick i ≠ j in {a, b} with 0 < |z i| ≤ |z j|
      have hex_pair : ∃ i j : Fin (m + 1), i ≠ j ∧ z i ≠ 0 ∧ (z i).natAbs ≤ (z j).natAbs := by
        by_cases hle : (z a).natAbs ≤ (z b).natAbs
        · exact ⟨a, b, hab, hza, hle⟩
        · exact ⟨b, a, hab.symm, hzb, by omega⟩
      rcases hex_pair with ⟨i, j, hij, hzi, hle⟩
      -- Choose s ∈ {1, -1} so |z j + s * z i| < |z j|
      have hex_s : ∃ s : ℤ, (z j + s * z i).natAbs < (z j).natAbs := by
        by_cases h1 : (z j + z i).natAbs < (z j).natAbs
        · exact ⟨1, by simpa using h1⟩
        · refine ⟨-1, ?_⟩
          have : z j + (-1) * z i = z j - z i := by ring
          rw [this]
          omega
      rcases hex_s with ⟨s, hs⟩
      let z' : Fin (m + 1) → ℤ := Function.update z j (z j + s * z i)
      -- Shear matrix E such that z' ᵥ* E = z (i.e. E adds (-s) * row j to row i? Wait:
      -- we want z' = z ᵥ* E_inv, so z = z' ᵥ* E where E has E_{k,l} = δ_{k,l} + (-s) δ_{k,i} δ_{l,j})
      let E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
        Matrix.of fun r c => (if r = c then 1 else 0) + (if r = i ∧ c = j then -s else 0)
      let Einv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
        Matrix.of fun r c => (if r = c then 1 else 0) + (if r = i ∧ c = j then s else 0)
      have hEEinv : E * Einv = 1 := by
        ext r c
        simp only [Matrix.mul_apply, E, Einv, Matrix.of_apply, Matrix.one_apply]
        have hterm : ∀ k : Fin (m + 1),
            ((if r = k then (1 : ℤ) else 0) + (if r = i ∧ k = j then -s else 0)) *
            ((if k = c then 1 else 0) + (if k = i ∧ c = j then s else 0)) =
            (if k = r then (if r = c then (1 : ℤ) else 0) + (if r = i ∧ c = j then s else 0) else 0) +
            (if k = j then (if r = i ∧ c = j then -s else 0) else 0) := by
          intro k
          have h4 : (if r = i ∧ k = j then -s else (0 : ℤ)) * (if k = i ∧ c = j then s else 0) = 0 := by
            by_cases hkj : k = j
            · subst hkj; simp [hij.symm]
            · simp [hkj]
          rw [add_mul, mul_add, mul_add, h4, add_zero]
          have t1 : (if r = k then (1 : ℤ) else 0) * (if k = c then 1 else 0) =
              if k = r then (if r = c then 1 else 0) else 0 := by
            by_cases h : k = r
            · subst h; simp
            · have h' : r ≠ k := Ne.symm h; simp [h, h']
          have t2 : (if r = k then (1 : ℤ) else 0) * (if k = i ∧ c = j then s else 0) =
              if k = r then (if r = i ∧ c = j then s else 0) else 0 := by
            by_cases h : k = r
            · subst h; simp
            · have h' : r ≠ k := Ne.symm h; simp [h, h']
          have t3 : (if r = i ∧ k = j then -s else (0 : ℤ)) * (if k = c then 1 else 0) =
              if k = j then (if r = i ∧ c = j then -s else 0) else 0 := by
            by_cases h : k = j
            · rw [h]; by_cases hcj : c = j
              · subst hcj; simp
              · have hjc : j ≠ c := Ne.symm hcj; simp [hcj, hjc]
            · simp [h]
          rw [t1, t2, t3]
          by_cases h : k = r <;> simp [h, add_assoc]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        by_cases h : r = i ∧ c = j <;> simp [h]
      have hE_det : E.det = 1 ∨ E.det = -1 := by
        have h1 : E.det * Einv.det = 1 := by rw [← Matrix.det_mul, hEEinv, Matrix.det_one]
        exact Int.eq_one_or_neg_one_of_mul_eq_one h1
      have hz'_eq : z' ᵥ* E = z := by
        funext c
        simp only [Matrix.vecMul, dotProduct, E, Matrix.of_apply, mul_add]
        rw [Finset.sum_add_distrib]
        have h1 : (∑ r : Fin (m + 1), z' r * if r = c then 1 else 0) = z' c := by
          have : ∀ r : Fin (m + 1), z' r * (if r = c then (1 : ℤ) else 0) =
              if r = c then z' c else 0 := fun r => by by_cases h : r = c <;> simp [h]
          simp_rw [this]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have h2 : (∑ r : Fin (m + 1), z' r * if r = i ∧ c = j then -s else 0) =
            if c = j then z' i * (-s) else 0 := by
          by_cases hcj : c = j
          · subst hcj
            simp only [and_true, ↓reduceIte]
            have : ∀ r : Fin (m + 1), z' r * (if r = i then -s else 0) =
                if r = i then z' i * (-s) else 0 := fun r => by by_cases h : r = i <;> simp [h]
            simp_rw [this]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          · simp [hcj]
        rw [h1, h2]
        by_cases hcj : c = j
        · subst hcj
          simp only [↓reduceIte, z', Function.update_self, Function.update_of_ne hij]
          ring
        · simp [hcj, z', Function.update_of_ne hcj]
      have hz'_sum_lt : (∑ k : Fin (m + 1), (z' k).natAbs) < S := by
        rw [← hS]
        refine Finset.sum_lt_sum ?_ ⟨j, Finset.mem_univ j, ?_⟩
        · intro k _
          by_cases hkj : k = j
          · subst hkj; simp only [z', Function.update_self]; exact le_of_lt hs
          · simp [z', Function.update_of_ne hkj]
        · simp only [z', Function.update_self]; exact hs
      have hz'_prim : ∀ d : ℕ, 1 < d → ¬ ∀ k, (d : ℤ) ∣ z' k := by
        intro d hd hdiv
        apply hprim d hd
        intro c
        rw [← hz'_eq]
        simp only [Matrix.vecMul, dotProduct]
        exact Finset.dvd_sum fun r _ => dvd_mul_of_dvd_left (hdiv r) _
      have hz'_ne : z' ≠ 0 := by
        intro h0
        have h0' : z = 0 := by rw [← hz'_eq, h0, Matrix.zero_vecMul]
        exact hz h0'
      obtain ⟨U', hU'_det, hU'_0⟩ := ih _ hz'_sum_lt z' rfl hz'_prim hz'_ne
      refine ⟨U' * E, ?_, ?_⟩
      · rw [Matrix.det_mul]
        rcases hU'_det with h1 | h1 <;> rcases hE_det with h2 | h2 <;> simp [h1, h2]
      · funext c
        have hrow : (U' * E) 0 c = (U' 0 ᵥ* E) c := by
          simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
        rw [hrow, hU'_0, hz'_eq]

private lemma hermite_bound :
    ∀ m : ℕ, 1 ≤ m → ∀ {N : ℕ} (B : Matrix (Fin m) (Fin N) ℚ),
      0 < (B * Bᵀ).det →
      ∃ z : Fin m → ℤ, z ≠ 0 ∧
        (((fun i => (z i : ℚ)) ᵥ* B) ⬝ᵥ ((fun i => (z i : ℚ)) ᵥ* B)) ^ m ≤
          ((4 : ℚ) / 3) ^ (m * (m - 1) / 2) * (B * Bᵀ).det := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    intro N B hdet
    cases m with
    | zero =>
      refine ⟨fun _ => 1, fun h => by have := congrFun h 0; norm_num at this, ?_⟩
      have hdet1 : (B * Bᵀ).det = B 0 ⬝ᵥ B 0 := by
        rw [Matrix.det_fin_one]; exact mul_transpose_apply B B 0 0
      have hv : ((fun _ : Fin 1 => (1 : ℚ)) ᵥ* B) = B 0 := by
        ext j; simp [Matrix.vecMul, dotProduct]
      simp only [Int.cast_one]
      rw [hv, hdet1]; norm_num
    | succ k =>
      -- Step 1: every nonzero rational linear combination of rows of B is nonzero
      have hlin_indep : ∀ c : Fin (k + 2) → ℚ, c ≠ 0 → c ᵥ* B ≠ 0 := by
        intro c hc h0
        have hGc : (B * Bᵀ) *ᵥ c = 0 := by
          ext i
          have h1 : ((B * Bᵀ) *ᵥ c) i = B i ⬝ᵥ (c ᵥ* B) := by
            simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.mul_apply,
              Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
          rw [h1, h0, dotProduct_zero]; rfl
        have hinv := Matrix.nonsing_inv_mul (B * Bᵀ) (isUnit_iff_ne_zero.mpr hdet.ne')
        have hc0 : c = 0 := by
          calc c = (1 : Matrix _ _ ℚ) *ᵥ c := (Matrix.one_mulVec c).symm
            _ = ((B * Bᵀ)⁻¹ * (B * Bᵀ)) *ᵥ c := by rw [hinv]
            _ = (B * Bᵀ)⁻¹ *ᵥ ((B * Bᵀ) *ᵥ c) := (Matrix.mulVec_mulVec ..).symm
            _ = 0 := by rw [hGc, Matrix.mulVec_zero]
        exact hc hc0
      -- Step 2: find a shortest nonzero lattice vector via common denominator + Nat.find
      let D : ℕ := ∏ i : Fin (k + 2), ∏ j : Fin N, (B i j).den
      have hD_pos : 0 < D := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (B i j).pos
      have hD_int : ∀ i j, ∃ t : ℤ, (D : ℚ) * B i j = t := by
        intro i j
        have hdvd : (B i j).den ∣ D :=
          dvd_trans (Finset.dvd_prod_of_mem (fun j' => (B i j').den) (Finset.mem_univ j))
            (Finset.dvd_prod_of_mem (fun i' => ∏ j', (B i' j').den) (Finset.mem_univ i))
        rcases hdvd with ⟨q, hq⟩
        refine ⟨(q : ℤ) * (B i j).num, ?_⟩
        rw [hq, Nat.cast_mul, mul_comm ((B i j).den : ℚ) (q : ℚ), mul_assoc, Rat.den_mul_eq_num]
        push_cast; ring
      have hD2_nat : ∀ z : Fin (k + 2) → ℤ, z ≠ 0 →
          ∃ t : ℕ, 0 < t ∧
            ((D : ℚ) ^ 2) * (((fun i => (z i : ℚ)) ᵥ* B) ⬝ᵥ ((fun i => (z i : ℚ)) ᵥ* B)) = (t : ℚ) := by
        intro z hz
        choose M hM using hD_int
        let wZ : Fin N → ℤ := fun j => ∑ i : Fin (k + 2), z i * M i j
        have hw : ∀ j, (D : ℚ) * ((fun i => (z i : ℚ)) ᵥ* B) j = (wZ j : ℚ) := by
          intro j
          simp only [wZ, Matrix.vecMul, dotProduct, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
          refine Finset.sum_congr rfl fun i _ => by rw [← hM i j]; ring
        have hsq : ((D : ℚ) ^ 2) * (((fun i => (z i : ℚ)) ᵥ* B) ⬝ᵥ ((fun i => (z i : ℚ)) ᵥ* B)) =
            ((∑ j : Fin N, (wZ j).natAbs ^ 2 : ℕ) : ℚ) := by
          simp only [dotProduct, Finset.mul_sum, Nat.cast_sum, Nat.cast_pow]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj := hw j
          have hsqj : ((wZ j : ℚ)) ^ 2 = (((wZ j).natAbs : ℚ)) ^ 2 := by
            have h1 : (((wZ j) ^ 2 : ℤ) : ℚ) = ((((wZ j).natAbs : ℤ) ^ 2 : ℤ) : ℚ) :=
              congrArg (Int.cast : ℤ → ℚ) (Int.natAbs_sq (wZ j)).symm
            simpa using h1
          calc (D : ℚ) ^ 2 * (((fun i => (z i : ℚ)) ᵥ* B) j * ((fun i => (z i : ℚ)) ᵥ* B) j)
              = ((D : ℚ) * ((fun i => (z i : ℚ)) ᵥ* B) j) ^ 2 := by ring
            _ = (wZ j : ℚ) ^ 2 := by rw [hj]
            _ = ((wZ j).natAbs : ℚ) ^ 2 := hsqj
        have hv_ne : (fun i => (z i : ℚ)) ᵥ* B ≠ 0 := by
          apply hlin_indep
          intro h0; apply hz; funext i
          have h1 : (z i : ℚ) = 0 := congrFun h0 i; exact_mod_cast h1
        have hposQ : (0 : ℚ) < ((D : ℚ) ^ 2) *
            (((fun i => (z i : ℚ)) ᵥ* B) ⬝ᵥ ((fun i => (z i : ℚ)) ᵥ* B)) :=
          mul_pos (pow_pos (by exact_mod_cast hD_pos) 2) (dot_self_pos hv_ne)
        rw [hsq] at hposQ
        exact ⟨∑ j : Fin N, (wZ j).natAbs ^ 2, by exact_mod_cast hposQ, hsq⟩
      classical
      have hex_min : ∃ t : ℕ, 0 < t ∧ ∃ z : Fin (k + 2) → ℤ, z ≠ 0 ∧
          ((D : ℚ) ^ 2) * (((fun i => (z i : ℚ)) ᵥ* B) ⬝ᵥ ((fun i => (z i : ℚ)) ᵥ* B)) = (t : ℚ) := by
        let e0 : Fin (k + 2) → ℤ := fun i => if i = 0 then 1 else 0
        have he0 : e0 ≠ 0 := fun h => by have := congrFun h 0; simp [e0] at this
        obtain ⟨t, ht, hteq⟩ := hD2_nat e0 he0
        exact ⟨t, ht, e0, he0, hteq⟩
      let tmin : ℕ := Nat.find hex_min
      have htmin_spec := Nat.find_spec hex_min
      obtain ⟨z0, hz0_ne, hz0_eq⟩ := htmin_spec.2
      let v0 : Fin N → ℚ := (fun i => (z0 i : ℚ)) ᵥ* B
      let M : ℚ := v0 ⬝ᵥ v0
      have hM_pos : 0 < M := by
        have hD2_pos : (0 : ℚ) < (D : ℚ) ^ 2 := pow_pos (by exact_mod_cast hD_pos) 2
        have ht_pos : (0 : ℚ) < (tmin : ℚ) := by exact_mod_cast htmin_spec.1
        nlinarith
      have hM_min : ∀ z : Fin (k + 2) → ℤ, z ≠ 0 →
          M ≤ ((fun i => (z i : ℚ)) ᵥ* B) ⬝ᵥ ((fun i => (z i : ℚ)) ᵥ* B) := by
        intro z hz
        obtain ⟨t, ht, hteq⟩ := hD2_nat z hz
        have hle : tmin ≤ t := Nat.find_min' hex_min ⟨ht, z, hz, hteq⟩
        have hleQ : (tmin : ℚ) ≤ (t : ℚ) := by exact_mod_cast hle
        have hD2_pos : (0 : ℚ) < (D : ℚ) ^ 2 := pow_pos (by exact_mod_cast hD_pos) 2
        nlinarith
      -- Step 3: z0 is primitive, so extend to U ∈ GL_{k+2}(ℤ)
      have hz0_prim : ∀ d : ℕ, 1 < d → ¬ ∀ i, (d : ℤ) ∣ z0 i := by
        intro d hd hdiv
        choose y hy using hdiv
        have hy_ne : y ≠ 0 := by
          intro h0; apply hz0_ne; funext i; rw [hy i, h0]; simp
        have hv_y : (fun i => (y i : ℚ)) ᵥ* B = ((d : ℚ)⁻¹) • v0 := by
          ext j
          simp only [v0, Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hdi : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
          have hyi : (z0 i : ℚ) = (d : ℚ) * (y i : ℚ) := by exact_mod_cast hy i
          rw [hyi]; field_simp [hdi]
        have hmin_y := hM_min y hy_ne
        rw [hv_y, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hmin_y
        have hd2 : (1 : ℚ) < (d : ℚ) ^ 2 := by
          have : (1 : ℚ) < (d : ℚ) := by exact_mod_cast hd
          nlinarith
        have hlt : (d : ℚ)⁻¹ * ((d : ℚ)⁻¹ * M) < M := by
          have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (by omega : 0 < d)
          have h1 : (d : ℚ) ^ 2 * ((d : ℚ)⁻¹ * ((d : ℚ)⁻¹ * M)) = M := by
            field_simp [hd_pos.ne']
          nlinarith
        linarith
      obtain ⟨U, hU_det, hU_0⟩ := primitive_extend_unimodular z0 hz0_prim hz0_ne
      let UQ : Matrix (Fin (k + 2)) (Fin (k + 2)) ℚ := U.map (Int.cast : ℤ → ℚ)
      let B' : Matrix (Fin (k + 2)) (Fin N) ℚ := UQ * B
      have hB'_0 : B' 0 = v0 := by
        ext j; simp [B', UQ, v0, Matrix.mul_apply, Matrix.vecMul, dotProduct, hU_0]
      have hB'_det : (B' * B'ᵀ).det = (B * Bᵀ).det := by
        have h1 : B' * B'ᵀ = UQ * (B * Bᵀ) * UQᵀ := by
          simp [B', Matrix.transpose_mul, Matrix.mul_assoc]
        rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
        have hUQ_det : UQ.det = 1 ∨ UQ.det = -1 := by
          have hmap : UQ.det = (U.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) U).symm
          rw [hmap]
          rcases hU_det with h | h <;> [left; right] <;> exact_mod_cast h
        rcases hUQ_det with h | h <;> rw [h] <;> ring
      -- Step 4: project rows 1..k+1 onto v0^⊥
      let β : Fin (k + 1) → ℚ := fun i => (B' i.succ ⬝ᵥ v0) / M
      let W : Matrix (Fin (k + 1)) (Fin N) ℚ :=
        Matrix.of fun i => B' i.succ - (β i) • v0
      have hW_orth : ∀ i : Fin (k + 1), W i ⬝ᵥ v0 = 0 := by
        intro i
        simp only [W, mat_of_row, sub_dotProduct, smul_dotProduct, smul_eq_mul, β]
        field_simp [hM_pos.ne']
        ring
      -- B' = L * [v0; W] where L is unit lower-triangular with det L = 1
      let P : Matrix (Fin (k + 2)) (Fin N) ℚ :=
        Matrix.of fun i => Fin.cases v0 (fun j => W j) i
      let L : Matrix (Fin (k + 2)) (Fin (k + 2)) ℚ :=
        Matrix.of fun i j =>
          if i = j then 1
          else if j = 0 then Fin.cases 0 β i
          else 0
      have hL_det' : L.det = 1 := by
        rw [← Matrix.det_transpose]
        have htri : Lᵀ.BlockTriangular id := by
          intro i j hij
          simp only [Matrix.transpose_apply, L, Matrix.of_apply]
          have hne : j ≠ i := ne_of_lt hij
          have hi0 : i ≠ 0 := by intro h0; subst h0; exact not_lt_zero' hij
          simp [hne, hi0]
        rw [Matrix.det_of_upperTriangular htri]
        simp [L]
      have hB'_LP : B' = L * P := by
        ext i c
        simp only [Matrix.mul_apply]
        refine Fin.cases ?_ ?_ i
        · rw [hB'_0, Fin.sum_univ_succ]
          have htail : (∑ j : Fin (k + 1), L 0 j.succ * P j.succ c) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp [L, Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm]
          rw [htail, add_zero]
          simp [L, P]
        · intro r
          rw [Fin.sum_univ_succ]
          have h0 : L r.succ 0 = β r := by simp [L, Fin.succ_ne_zero]
          have htail : (∑ j : Fin (k + 1), L r.succ j.succ * P j.succ c) = W r c := by
            have hterm : ∀ j : Fin (k + 1), L r.succ j.succ * P j.succ c =
                if j = r then W r c else 0 := by
              intro j
              by_cases hjr : j = r
              · subst hjr; simp [L, P]
              · have hne : r.succ ≠ j.succ := fun h => hjr (Fin.succ_inj.mp h).symm
                simp [L, hne, Fin.succ_ne_zero, hjr]
            simp_rw [hterm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [h0, htail]
          simp [P, W]
      have hPPt_det : (P * Pᵀ).det = M * (W * Wᵀ).det := by
        rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
        have htail : (∑ i : Fin (k + 1), (-1 : ℚ) ^ (i.succ : ℕ) * (P * Pᵀ) i.succ 0 *
            ((P * Pᵀ).submatrix i.succ.succAbove Fin.succ).det) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have h0 : (P * Pᵀ) i.succ 0 = 0 := by
            rw [mul_transpose_apply]; exact hW_orth i
          simp [h0]
        rw [htail, add_zero]
        have hsub : (P * Pᵀ).submatrix (0 : Fin (k + 2)).succAbove Fin.succ = W * Wᵀ := by
          ext i j
          simp [Matrix.submatrix_apply, Fin.succAbove_zero, mul_transpose_apply, P, mat_of_row]
        rw [hsub]
        have h00 : (P * Pᵀ) 0 0 = M := by rw [mul_transpose_apply]; rfl
        simp [h00]
      have hW_det_eq : (B * Bᵀ).det = M * (W * Wᵀ).det := by
        rw [← hB'_det, hB'_LP, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P,
          Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det', one_mul, mul_one, hPPt_det]
      have hW_det_pos : 0 < (W * Wᵀ).det := by
        nlinarith
      -- Step 5: apply IH to W
      obtain ⟨y, hy_ne, hy_bd⟩ := ih (Nat.succ_pos k) W hW_det_pos
      let w : Fin N → ℚ := (fun i => (y i : ℚ)) ᵥ* W
      have hw_orth : w ⬝ᵥ v0 = 0 := by
        simp only [w, Matrix.vecMul, dotProduct, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ => ?_
        have h1 : (∑ j : Fin N, (y i : ℚ) * W i j * v0 j) = (y i : ℚ) * (W i ⬝ᵥ v0) := by
          simp only [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1, hW_orth i, mul_zero]
      let βy : ℚ := ∑ i : Fin (k + 1), (y i : ℚ) * β i
      let t : ℤ := Int.floor (βy + (1 : ℚ) / 2)
      have ht_bd : (βy - (t : ℚ)) ^ 2 ≤ (1 : ℚ) / 4 := by
        have h1 : (t : ℚ) ≤ βy + (1 : ℚ) / 2 := Int.floor_le (βy + (1 : ℚ) / 2)
        have h2 : βy + (1 : ℚ) / 2 < (t : ℚ) + 1 := Int.lt_floor_add_one (βy + (1 : ℚ) / 2)
        nlinarith
      let z1 : Fin (k + 2) → ℤ := Fin.cons (-t) y
      have hz1_ne : z1 ≠ 0 := by
        intro h0; apply hy_ne; funext i
        have := congrFun h0 i.succ; simpa [z1] using this
      let z2 : Fin (k + 2) → ℤ := z1 ᵥ* U
      have hz2_ne : z2 ≠ 0 := by
        intro h0
        have hQ : (fun i => (z1 i : ℚ)) ᵥ* UQ = 0 := by
          ext j
          have := congrFun h0 j
          simpa [z2, UQ, Matrix.vecMul, dotProduct] using congrArg (Int.cast : ℤ → ℚ) this
        have hUQ_det : UQ.det ≠ 0 := by
          have hmap : UQ.det = (U.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) U).symm
          rw [hmap]; rcases hU_det with h | h <;> [rw [h]; rw [h]] <;> norm_num
        have hinv := Matrix.mul_nonsing_inv UQ (isUnit_iff_ne_zero.mpr hUQ_det)
        have hz1Q : (fun i => (z1 i : ℚ)) = 0 := by
          calc (fun i => (z1 i : ℚ)) = (fun i => (z1 i : ℚ)) ᵥ* 1 := (Matrix.vecMul_one _).symm
            _ = (fun i => (z1 i : ℚ)) ᵥ* (UQ * UQ⁻¹) := by rw [hinv]
            _ = ((fun i => (z1 i : ℚ)) ᵥ* UQ) ᵥ* UQ⁻¹ := (Matrix.vecMul_vecMul ..).symm
            _ = 0 := by rw [hQ, Matrix.zero_vecMul]
        apply hz1_ne; funext i
        have h1 : (z1 i : ℚ) = 0 := congrFun hz1Q i; exact_mod_cast h1
      have hv_z2 : (fun i => (z2 i : ℚ)) ᵥ* B = w + (βy - (t : ℚ)) • v0 := by
        have h1 : (fun i => (z2 i : ℚ)) ᵥ* B = (fun i => (z1 i : ℚ)) ᵥ* B' := by
          have hcast : (fun i => (z2 i : ℚ)) = (fun i => (z1 i : ℚ)) ᵥ* UQ := by
            ext j; simp [z2, UQ, Matrix.vecMul, dotProduct]
          rw [hcast, Matrix.vecMul_vecMul]
        rw [h1]
        ext j
        simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, z1, Fin.cons_zero, Fin.cons_succ,
          hB'_0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, W, Matrix.of_apply, Pi.sub_apply,
          βy, Int.cast_neg, mul_sub]
        rw [Finset.sum_sub_distrib, sub_mul, add_mul, Finset.sum_mul]
        have hsum_eq : ∑ x : Fin k, (y x.succ : ℚ) * β x.succ * v0 j =
            ∑ x : Fin k, (y x.succ : ℚ) * (β x.succ * v0 j) :=
          Finset.sum_congr rfl fun x _ => by ring
        rw [hsum_eq]; ring
      have hM_le_v : M ≤ w ⬝ᵥ w + (βy - (t : ℚ)) ^ 2 * M := by
        have hmin := hM_min z2 hz2_ne
        rw [hv_z2] at hmin
        have hdot : (w + (βy - (t : ℚ)) • v0) ⬝ᵥ (w + (βy - (t : ℚ)) • v0) =
            w ⬝ᵥ w + (βy - (t : ℚ)) ^ 2 * M := by
          simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
            hw_orth, dotProduct_comm v0 w, mul_zero, add_zero, zero_add]
          ring
        linarith
      have h34M : ((3 : ℚ) / 4) * M ≤ w ⬝ᵥ w := by nlinarith
      have hpow_le : (((3 : ℚ) / 4) * M) ^ (k + 1) ≤ (w ⬝ᵥ w) ^ (k + 1) :=
        pow_le_pow_left₀ (by positivity) h34M (k + 1)
      have hchain : ((3 : ℚ) / 4) ^ (k + 1) * M ^ (k + 1) ≤
          ((4 : ℚ) / 3) ^ ((k + 1) * k / 2) * (W * Wᵀ).det := by
        rw [← mul_pow]; exact hpow_le.trans hy_bd
      have hfinal : M ^ (k + 2) ≤ ((4 : ℚ) / 3) ^ ((k + 2) * (k + 1) / 2) * (B * Bᵀ).det := by
        have hexp : (k + 2) * (k + 1) / 2 = (k + 1) * k / 2 + (k + 1) := by
          have : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
          rw [this, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
        rw [hexp, hW_det_eq]
        have hcancel : ((4 : ℚ) / 3) ^ (k + 1) * ((3 : ℚ) / 4) ^ (k + 1) = 1 := by
          rw [← mul_pow]; norm_num
        have hmul_pos : (0 : ℚ) < ((4 : ℚ) / 3) ^ (k + 1) * M := by positivity
        have hstep := mul_le_mul_of_nonneg_left hchain hmul_pos.le
        have hMpow : M ^ (k + 2) = M * M ^ (k + 1) := pow_succ' M (k + 1)
        have hLHS : M ^ (k + 2) = (((4 : ℚ) / 3) ^ (k + 1) * M) * (((3 : ℚ) / 4) ^ (k + 1) * M ^ (k + 1)) := by
          calc M ^ (k + 2) = 1 * (M * M ^ (k + 1)) := by rw [one_mul, hMpow]
            _ = (((4 : ℚ) / 3) ^ (k + 1) * ((3 : ℚ) / 4) ^ (k + 1)) * (M * M ^ (k + 1)) := by rw [hcancel]
            _ = (((4 : ℚ) / 3) ^ (k + 1) * M) * (((3 : ℚ) / 4) ^ (k + 1) * M ^ (k + 1)) := by ring
        have hRHS : (((4 : ℚ) / 3) ^ (k + 1) * M) * (((4 : ℚ) / 3) ^ ((k + 1) * k / 2) * (W * Wᵀ).det) =
            ((4 : ℚ) / 3) ^ ((k + 1) * k / 2 + (k + 1)) * (M * (W * Wᵀ).det) := by rw [pow_add]; ring
        calc M ^ (k + 2)
            = (((4 : ℚ) / 3) ^ (k + 1) * M) * (((3 : ℚ) / 4) ^ (k + 1) * M ^ (k + 1)) := hLHS
          _ ≤ (((4 : ℚ) / 3) ^ (k + 1) * M) * (((4 : ℚ) / 3) ^ ((k + 1) * k / 2) * (W * Wᵀ).det) := hstep
          _ = ((4 : ℚ) / 3) ^ ((k + 1) * k / 2 + (k + 1)) * (M * (W * Wᵀ).det) := hRHS
      exact ⟨z0, hz0_ne, hfinal⟩

/- ## Section 5: Unimodular lattice classification in ranks `≤ 8` and `9` -/

private lemma exists_orth_basis_mem_iff {n N : ℕ} {B : Matrix (Fin n) (Fin N) ℚ}
    (hU : IsUnimodular n N B) (e : Fin n → Fin N → ℚ)
    (he_mem : ∀ i, e i ∈ latSet B) (he_orth : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0) :
    ∀ w : Fin N → ℚ, w ∈ latSet B ↔ ∃ z : Fin n → ℤ, w = ∑ i : Fin n, (z i : ℚ) • e i := by
  -- Express e = M * B with M ∈ ℤ^{n × n}; then M * (B Bᵀ) * Mᵀ = I_n ⇒ det M = ±1
  have he_mem' := he_mem
  choose M hM using he_mem
  let MQ : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => (M i j : ℚ)
  have hE_eq : Matrix.of e = MQ * B := by
    ext i j
    have hi := congrFun (hM i) j
    simpa [MQ, Matrix.mul_apply, Matrix.vecMul, dotProduct] using hi
  have hEEt : (Matrix.of e) * (Matrix.of e)ᵀ = 1 := by
    ext i j; rw [mul_transpose_apply, mat_of_row, mat_of_row]; simpa [Matrix.one_apply] using he_orth i j
  have hM_det : MQ.det = 1 ∨ MQ.det = -1 := by
    have h1 : MQ * (B * Bᵀ) * MQᵀ = 1 := by
      have : (MQ * B) * (MQ * B)ᵀ = 1 := by rw [← hE_eq, hEEt]
      simpa [Matrix.transpose_mul, Matrix.mul_assoc] using this
    have hdet1 : MQ.det * (B * Bᵀ).det * MQ.det = 1 := by
      have := congrArg Matrix.det h1
      simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using this
    rw [hU.2, mul_one] at hdet1
    have hM_int : ∃ d : ℤ, MQ.det = d := by
      let MZ : Matrix (Fin n) (Fin n) ℤ := Matrix.of M
      refine ⟨MZ.det, ?_⟩
      have : MQ = MZ.map (Int.cast : ℤ → ℚ) := by ext i j; rfl
      rw [this, mat_map_intCast_det]
    rcases hM_int with ⟨d, hd⟩
    rw [hd] at hdet1
    have hdZ : d * d = 1 := by exact_mod_cast hdet1
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hdZ with rfl | rfl <;> [left; right] <;>
      simp [hd]
  -- Since M is unimodular over ℤ, M⁻¹ is over ℤ (using adjugate!)
  let MZ : Matrix (Fin n) (Fin n) ℤ := Matrix.of M
  have hMZ_det : MZ.det = 1 ∨ MZ.det = -1 := by
    have hmap : (MZ.det : ℚ) = MQ.det := by
      have : MQ = MZ.map (Int.cast : ℤ → ℚ) := by ext i j; rfl
      rw [this, mat_map_intCast_det]
    rcases hM_det with h | h <;> [left; right] <;> exact_mod_cast (hmap.trans h)
  let MZinv : Matrix (Fin n) (Fin n) ℤ := MZ.det • MZ.adjugate
  have hMZinv_mul : MZinv * MZ = 1 := by
    simp only [MZinv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul]
    rcases hMZ_det with h | h <;> simp [h]
  intro w
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨z ᵥ* MZinv, ?_⟩
    have hB_eq : B = (MZinv.map (Int.cast : ℤ → ℚ)) * Matrix.of e := by
      rw [hE_eq, ← Matrix.mul_assoc]
      have hmul : MZinv.map (Int.cast : ℤ → ℚ) * MQ = 1 := by
        have h1 : (MZinv * MZ).map (Int.cast : ℤ → ℚ) = (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℚ) :=
          congrArg (Matrix.map · (Int.cast : ℤ → ℚ)) hMZinv_mul
        have hMQ : MQ = MZ.map (Int.cast : ℤ → ℚ) := by ext i j; rfl
        rw [hMQ, ← mat_map_intCast_mul, hMZinv_mul, mat_map_intCast_one]
      rw [hmul, Matrix.one_mul]
    ext j
    rw [hB_eq, ← Matrix.vecMul_vecMul]
    simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
  · rintro ⟨z, rfl⟩
    have hsum : ∀ s : Finset (Fin n), (∑ i ∈ s, (z i : ℚ) • e i) ∈ latSet B := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [mem_latSet_zero]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact mem_latSet_add (mem_latSet_zsmul (z a) (he_mem' a)) ih
    exact hsum Finset.univ

private lemma unimodular_split_unit {n N : ℕ} {B : Matrix (Fin (n + 1)) (Fin N) ℚ}
    (hU : IsUnimodular (n + 1) N B) {u : Fin N → ℚ} (hu_mem : u ∈ latSet B) (hu_norm : u ⬝ᵥ u = 1) :
    ∃ B' : Matrix (Fin n) (Fin N) ℚ,
      IsUnimodular n N B' ∧
      (∀ i, B' i ⬝ᵥ u = 0) ∧
      (∀ v, v ∈ latSet B' → v ∈ latSet B) ∧
      (∀ w, w ∈ latSet B ↔ ∃ (a : ℤ) (v : Fin N → ℚ), v ∈ latSet B' ∧ w = (a : ℚ) • u + v) := by
  rcases hu_mem with ⟨z, hz⟩
  have hz_ne : z ≠ 0 := by
    intro h0; subst h0; simp [zero_fun_vecMul] at hz; rw [hz] at hu_norm; norm_num at hu_norm
  have hz_prim : ∀ d : ℕ, 1 < d → ¬ ∀ i, (d : ℤ) ∣ z i := by
    intro d hd hdiv
    choose y hy using hdiv
    let v : Fin N → ℚ := (fun i => (y i : ℚ)) ᵥ* B
    have hu_eq : u = (d : ℚ) • v := by
      rw [hz]; ext j
      simp only [v, Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (z i : ℚ) = (d : ℚ) * (y i : ℚ) := by exact_mod_cast hy i
      rw [hi]; ring
    rcases unimodular_dot_int hU ⟨y, rfl⟩ ⟨y, rfl⟩ with ⟨k, hk⟩
    rw [hu_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hk] at hu_norm
    have hZ : (d : ℤ) * ((d : ℤ) * k) = 1 := by exact_mod_cast hu_norm
    have := Int.eq_one_or_neg_one_of_mul_eq_one hZ
    omega
  obtain ⟨U, hU_det, hU_0⟩ := primitive_extend_unimodular z hz_prim hz_ne
  let UQ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := U.map (Int.cast : ℤ → ℚ)
  let B1 : Matrix (Fin (n + 1)) (Fin N) ℚ := UQ * B
  have hB1_0 : B1 0 = u := by
    rw [hz]; ext j; simp [B1, UQ, Matrix.mul_apply, Matrix.vecMul, dotProduct, hU_0]
  have hlat_B1 : latSet B1 = latSet B := by
    let Uinv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := U.det • U.adjugate
    have hUUinv : Uinv * U = 1 := by
      simp only [Uinv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul]
      rcases hU_det with h | h <;> simp [h]
    ext w
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y ᵥ* U, ?_⟩
      ext j
      simp only [B1, UQ, Matrix.vecMul, Matrix.mul_apply, dotProduct, Matrix.map_apply,
        Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    · rintro ⟨y, rfl⟩
      refine ⟨y ᵥ* Uinv, ?_⟩
      have h1 : (Uinv.map (Int.cast : ℤ → ℚ)) * UQ = 1 := by
        change Uinv.map (Int.cast : ℤ → ℚ) * U.map (Int.cast : ℤ → ℚ) = 1
        rw [← mat_map_intCast_mul, hUUinv, mat_map_intCast_one]
      have h2 : ((fun i => ((y ᵥ* Uinv) i : ℚ)) ᵥ* B1) =
          ((fun i => (y i : ℚ)) ᵥ* ((Uinv.map (Int.cast : ℤ → ℚ)) * UQ)) ᵥ* B := by
        have hcast : (fun i => ((y ᵥ* Uinv) i : ℚ)) = (fun i => (y i : ℚ)) ᵥ* Uinv.map (Int.cast : ℤ → ℚ) := by
          ext i; simp [Matrix.vecMul, dotProduct]
        rw [hcast, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_assoc]
      rw [h2, h1, Matrix.vecMul_one]
  have hB1_mem : ∀ i, B1 i ∈ latSet B := fun i => by rw [← hlat_B1]; exact mem_latSet_row B1 i
  have hc_ex : ∀ i : Fin n, ∃ c : ℤ, B1 i.succ ⬝ᵥ u = c :=
    fun i => unimodular_dot_int hU (hB1_mem i.succ) ⟨z, hz⟩
  choose c hc using hc_ex
  let B' : Matrix (Fin n) (Fin N) ℚ := Matrix.of fun i => B1 i.succ - (c i : ℚ) • u
  have hB'_orth : ∀ i, B' i ⬝ᵥ u = 0 := by
    intro i; simp [B', mat_of_row, sub_dotProduct, smul_dotProduct, hc i, hu_norm]
  have hB'_mem : ∀ i, B' i ∈ latSet B := fun i =>
    mem_latSet_sub (hB1_mem i.succ) (mem_latSet_zsmul (c i) ⟨z, hz⟩)
  have hB'_sub : ∀ v, v ∈ latSet B' → v ∈ latSet B := by
    rintro v ⟨y, rfl⟩
    have hsum : ∀ s : Finset (Fin n), (fun j => ∑ i ∈ s, (y i : ℚ) * B' i j) ∈ latSet B := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => exact mem_latSet_zero B
      | @insert a s ha ih =>
        have : (fun j => ∑ i ∈ insert a s, (y i : ℚ) * B' i j) =
            (y a : ℚ) • B' a + (fun j => ∑ i ∈ s, (y i : ℚ) * B' i j) := by
          ext j; simp [Finset.sum_insert ha]
        rw [this]
        exact mem_latSet_add (mem_latSet_zsmul (y a) (hB'_mem a)) ih
    exact hsum Finset.univ
  -- B2 = [u; B'] = L * B1 where L is unit lower triangular with det 1
  let B2 : Matrix (Fin (n + 1)) (Fin N) ℚ := Matrix.of fun i => Fin.cases u (fun j => B' j) i
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
    Matrix.of fun i j => if i = j then 1 else if j = 0 then Fin.cases 0 (fun r => -(c r : ℚ)) i else 0
  have hL_det : L.det = 1 := by
    rw [← Matrix.det_transpose]
    have htri : Lᵀ.BlockTriangular id := by
      intro i j hij
      simp only [Matrix.transpose_apply, L, Matrix.of_apply]
      have hne : j ≠ i := ne_of_lt hij
      have hi0 : i ≠ 0 := by intro h0; subst h0; exact not_lt_zero' hij
      simp [hne, hi0]
    rw [Matrix.det_of_upperTriangular htri]; simp [L]
  have hB2_eq : B2 = L * B1 := by
    ext i k
    simp only [Matrix.mul_apply]
    refine Fin.cases ?_ ?_ i
    · rw [Fin.sum_univ_succ]
      have htail : (∑ j : Fin n, L 0 j.succ * B1 j.succ k) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [L, Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm]
      rw [htail, add_zero]; simp [L, B2, hB1_0]
    · intro r
      rw [Fin.sum_univ_succ]
      have h0 : L r.succ 0 = -(c r : ℚ) := by simp [L, Fin.succ_ne_zero]
      have htail : (∑ j : Fin n, L r.succ j.succ * B1 j.succ k) = B1 r.succ k := by
        have hterm : ∀ j : Fin n, L r.succ j.succ * B1 j.succ k =
            if j = r then B1 r.succ k else 0 := by
          intro j
          by_cases hjr : j = r
          · subst hjr; simp [L]
          · have hne : r.succ ≠ j.succ := fun h => hjr (Fin.succ_inj.mp h).symm
            simp [L, hne, Fin.succ_ne_zero, hjr]
        simp_rw [hterm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [h0, htail, hB1_0]; simp [B2, B']; ring
  have hB2_det : (B2 * B2ᵀ).det = 1 := by
    have hB1_det : (B1 * B1ᵀ).det = 1 := by
      have h1 : B1 * B1ᵀ = UQ * (B * Bᵀ) * UQᵀ := by simp [B1, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hU.2, mul_one]
      have hUQ_det : UQ.det = 1 ∨ UQ.det = -1 := by
        have : UQ.det = (U.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) U).symm
        rw [this]; rcases hU_det with h | h <;> [left; right] <;> exact_mod_cast h
      rcases hUQ_det with h | h <;> rw [h] <;> norm_num
    rw [hB2_eq, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B1,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det, one_mul, mul_one, hB1_det]
  have hB'_det : (B' * B'ᵀ).det = 1 := by
    rw [← hB2_det, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have htail : (∑ i : Fin n, (-1 : ℚ) ^ (i.succ : ℕ) * (B2 * B2ᵀ) i.succ 0 *
        ((B2 * B2ᵀ).submatrix i.succ.succAbove Fin.succ).det) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have : (B2 * B2ᵀ) i.succ 0 = 0 := by rw [mul_transpose_apply]; exact hB'_orth i
        simp [this]
    rw [htail, add_zero]
    have hsub : (B2 * B2ᵀ).submatrix (0 : Fin (n + 1)).succAbove Fin.succ = B' * B'ᵀ := by
      ext i j; simp [Matrix.submatrix_apply, Fin.succAbove_zero, mul_transpose_apply, B2, mat_of_row]
    have h00 : (B2 * B2ᵀ) 0 0 = 1 := by rw [mul_transpose_apply]; exact hu_norm
    rw [hsub, h00]; simp
  have hB'_unim : IsUnimodular n N B' :=
    ⟨fun i j => unimodular_dot_int hU (hB'_mem i) (hB'_mem j), hB'_det⟩
  refine ⟨B', hB'_unim, hB'_orth, hB'_sub, ?_⟩
  intro w
  constructor
  · intro hw
    rw [← hlat_B1] at hw
    rcases hw with ⟨y, rfl⟩
    let a : ℤ := y 0 + ∑ i : Fin n, y i.succ * c i
    let v : Fin N → ℚ := (fun i : Fin n => (y i.succ : ℚ)) ᵥ* B'
    refine ⟨a, v, ⟨fun i => y i.succ, rfl⟩, ?_⟩
    ext j
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, hB1_0, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, a, v, B', Matrix.of_apply, Pi.sub_apply, Int.cast_add, Int.cast_sum,
      Int.cast_mul, add_mul, Finset.sum_mul, mul_sub]
    rw [Finset.sum_sub_distrib]
    ring
  · rintro ⟨a, v, hv, rfl⟩
    exact mem_latSet_add (mem_latSet_zsmul a ⟨z, hz⟩) (hB'_sub v hv)

private lemma lat_orth_perp_basis {m N : ℕ} (B : Matrix (Fin (m + 1)) (Fin N) ℚ)
    (hB_int : ∀ i j, ∃ k : ℤ, (B * Bᵀ) i j = k) (hB_det : 0 < (B * Bᵀ).det)
    {v : Fin N → ℚ} (hv_mem : v ∈ latSet B) {d : ℕ} (hd : 0 < d) (hv_norm : v ⬝ᵥ v = d)
    (hv_prim : ∀ p : ℕ, 1 < p → ∀ z : Fin (m + 1) → ℤ, v = (fun i => (z i : ℚ)) ᵥ* B →
      ¬ ∀ i, (p : ℤ) ∣ z i) :
    ∃ B' : Matrix (Fin m) (Fin N) ℚ,
      (∀ i, B' i ∈ latSet B) ∧
      (∀ i, B' i ⬝ᵥ v = 0) ∧
      (∀ i j, ∃ k : ℤ, (B' * B'ᵀ) i j = k) ∧
      0 < (B' * B'ᵀ).det ∧
      (B' * B'ᵀ).det ≤ (d : ℚ) * (B * Bᵀ).det := by
  rcases hv_mem with ⟨z, hz⟩
  have hz_ne : z ≠ 0 := by
    intro h0; subst h0; simp [zero_fun_vecMul] at hz; rw [hz, dotProduct_zero] at hv_norm
    have : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
    linarith
  obtain ⟨U, hU_det, hU_0⟩ := primitive_extend_unimodular z (fun p hp => hv_prim p hp z hz) hz_ne
  let UQ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := U.map (Int.cast : ℤ → ℚ)
  let B1 : Matrix (Fin (m + 1)) (Fin N) ℚ := UQ * B
  have hB1_0 : B1 0 = v := by
    rw [hz]; ext j; simp [B1, UQ, Matrix.mul_apply, Matrix.vecMul, dotProduct, hU_0]
  have hB1_mem : ∀ i, B1 i ∈ latSet B := fun i => ⟨U i, by
    ext j; simp [B1, UQ, Matrix.mul_apply, Matrix.vecMul, dotProduct]⟩
  have hB1_det : (B1 * B1ᵀ).det = (B * Bᵀ).det := by
    have h1 : B1 * B1ᵀ = UQ * (B * Bᵀ) * UQᵀ := by simp [B1, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hUQ_det : UQ.det = 1 ∨ UQ.det = -1 := by
      have : UQ.det = (U.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) U).symm
      rw [this]; rcases hU_det with h | h <;> [left; right] <;> exact_mod_cast h
    rcases hUQ_det with h | h <;> rw [h] <;> ring
  have hB_dot_int : ∀ {u w : Fin N → ℚ}, u ∈ latSet B → w ∈ latSet B → ∃ k : ℤ, u ⬝ᵥ w = k := by
    intro u w hu hw; rcases hu with ⟨z₁, rfl⟩; rcases hw with ⟨z₂, rfl⟩
    choose G hG using hB_int
    have hdot : ((fun i => (z₁ i : ℚ)) ᵥ* B) ⬝ᵥ ((fun i => (z₂ i : ℚ)) ᵥ* B) =
        ∑ i, ∑ j, (z₁ i : ℚ) * (G i j : ℚ) * (z₂ j : ℚ) := by
      simp only [dotProduct, Matrix.vecMul]
      calc ∑ k : Fin N, (∑ i, (z₁ i : ℚ) * B i k) * (∑ j, (z₂ j : ℚ) * B j k)
          = ∑ k : Fin N, ∑ i, ∑ j, (z₁ i : ℚ) * B i k * ((z₂ j : ℚ) * B j k) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
        _ = ∑ i, ∑ j, ∑ k : Fin N, (z₁ i : ℚ) * B i k * ((z₂ j : ℚ) * B j k) := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i, ∑ j, (z₁ i : ℚ) * (B * Bᵀ) i j * (z₂ j : ℚ) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ i, ∑ j, (z₁ i : ℚ) * (G i j : ℚ) * (z₂ j : ℚ) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hG i j]
    exact ⟨∑ i, ∑ j, z₁ i * G i j * z₂ j, by rw [hdot]; push_cast; rfl⟩
  cases m with
  | zero =>
    let B' : Matrix (Fin 0) (Fin N) ℚ := Matrix.of fun i => Fin.elim0 i
    refine ⟨B', fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp, ?_⟩
    simp only [Matrix.det_fin_zero]
    have hd1 : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    have hB_det_int : ∃ k : ℤ, (B * Bᵀ).det = k := by
      choose G hG using hB_int
      refine ⟨(Matrix.of G).det, ?_⟩
      have : B * Bᵀ = (Matrix.of G).map (Int.cast : ℤ → ℚ) := by ext i j; simp [hG i j]
      rw [this, mat_map_intCast_det]
    rcases hB_det_int with ⟨k, hk⟩
    have hk1 : (1 : ℚ) ≤ (B * Bᵀ).det := by
      rw [hk] at hB_det ⊢
      have hkZ : 0 < k := by exact_mod_cast hB_det
      exact_mod_cast (by omega : (1 : ℤ) ≤ k)
    nlinarith
  | succ m =>
    have ha_ex : ∀ i : Fin (m + 1), ∃ a : ℤ, B1 i.succ ⬝ᵥ v = a :=
      fun i => hB_dot_int (hB1_mem i.succ) ⟨z, hz⟩
    choose a ha using ha_ex
    by_cases ha0 : a = 0
    · let B' : Matrix (Fin (m + 1)) (Fin N) ℚ := Matrix.of fun i => B1 i.succ
      have hB'_orth : ∀ i, B' i ⬝ᵥ v = 0 := fun i => by
        simpa [B', mat_of_row, ha0] using ha i
      have hdet_eq : (B1 * B1ᵀ).det = (d : ℚ) * (B' * B'ᵀ).det := by
        rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
        have htail : (∑ i : Fin (m + 1), (-1 : ℚ) ^ (i.succ : ℕ) * (B1 * B1ᵀ) i.succ 0 *
            ((B1 * B1ᵀ).submatrix i.succ.succAbove Fin.succ).det) = 0 :=
          Finset.sum_eq_zero fun i _ => by
            have : (B1 * B1ᵀ) i.succ 0 = 0 := by rw [mul_transpose_apply, hB1_0]; exact hB'_orth i
            simp [this]
        rw [htail, add_zero]
        have hsub : (B1 * B1ᵀ).submatrix (0 : Fin (m + 2)).succAbove Fin.succ = B' * B'ᵀ := by
          ext i j; simp [Matrix.submatrix_apply, Fin.succAbove_zero, mul_transpose_apply, B', mat_of_row]
        have h00 : (B1 * B1ᵀ) 0 0 = d := by rw [mul_transpose_apply, hB1_0]; exact hv_norm
        rw [hsub, h00]; simp
      refine ⟨B', fun i => hB1_mem i.succ, hB'_orth,
        fun i j => hB_dot_int (hB1_mem i.succ) (hB1_mem j.succ), ?_, ?_⟩
      · have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
        rw [← hB1_det, hdet_eq] at hB_det; nlinarith
      · have hd1 : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
        have hpos : 0 < (B' * B'ᵀ).det := by
          have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
          rw [← hB1_det, hdet_eq] at hB_det; nlinarith
        rw [← hB1_det, hdet_eq]; nlinarith
    · -- a ≠ 0: factor out h = Finset.univ.gcd (fun i => (a i).natAbs) > 0
      let h : ℕ := Finset.univ.gcd (fun i : Fin (m + 1) => (a i).natAbs)
      have hh_pos : 0 < h := by
        by_contra h0
        have hh0 : h = 0 := by omega
        apply ha0; funext i
        exact Int.natAbs_eq_zero.mp (Finset.gcd_eq_zero_iff.mp hh0 i (Finset.mem_univ i))
      have hh_dvd : ∀ i, (h : ℤ) ∣ a i := fun i =>
        Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i))
      choose a' ha' using hh_dvd
      have ha'_ne : a' ≠ 0 := by
        intro h0; apply ha0; funext i; rw [ha' i, h0]; simp
      have ha'_prim : ∀ p : ℕ, 1 < p → ¬ ∀ i, (p : ℤ) ∣ a' i := by
        intro p hp hdiv
        have hph : p * h ∣ h := by
          apply Finset.dvd_gcd
          intro i _
          have hi : ((p * h : ℕ) : ℤ) ∣ a i := by
            rcases hdiv i with ⟨q, hq⟩
            refine ⟨q, ?_⟩; rw [ha' i, hq]; push_cast; ring
          exact Int.ofNat_dvd_left.mp hi
        have hle : p * h ≤ h := Nat.le_of_dvd hh_pos hph
        nlinarith
      obtain ⟨W, hW_det, hW_0⟩ := primitive_extend_unimodular a' ha'_prim ha'_ne
      -- V := (Wᵀ)⁻¹ = W.det • W.adjugateᵀ satisfies V *ᵥ a' = e_0!
      let V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := W.det • W.adjugateᵀ
      have hV_mul_Wt : V * Wᵀ = 1 := by
        simp only [V, Matrix.smul_mul, ← Matrix.transpose_mul, Matrix.mul_adjugate,
          Matrix.transpose_smul, Matrix.transpose_one, smul_smul]
        rcases hW_det with h1 | h1 <;> simp [h1]
      have hV_det : V.det = 1 ∨ V.det = -1 := by
        have h1 : V.det * W.det = 1 := by
          have := congrArg Matrix.det hV_mul_Wt
          simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using this
        exact Int.eq_one_or_neg_one_of_mul_eq_one h1
      have hVa : V *ᵥ a = fun i => if i = 0 then (h : ℤ) else 0 := by
        have ha_eq : a = Wᵀ *ᵥ (fun i => if i = 0 then (h : ℤ) else 0) := by
          funext j
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          have : ∀ k : Fin (m + 1), W k j * (if k = 0 then (h : ℤ) else 0) =
              if k = 0 then W 0 j * (h : ℤ) else 0 := fun k => by by_cases hk : k = 0 <;> simp [hk]
          simp_rw [this]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hW_0]
          rw [ha' j, mul_comm]
        rw [ha_eq, Matrix.mulVec_mulVec, hV_mul_Wt, Matrix.one_mulVec]
      let VQ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := V.map (Int.cast : ℤ → ℚ)
      let Btail : Matrix (Fin (m + 1)) (Fin N) ℚ := VQ * Matrix.of (fun i => B1 i.succ)
      have hBtail_mem : ∀ i, Btail i ∈ latSet B := by
        intro i
        have hsum : ∀ s : Finset (Fin (m + 1)),
            (fun c => ∑ j ∈ s, (V i j : ℚ) * B1 j.succ c) ∈ latSet B := by
          intro s
          classical
          induction s using Finset.induction_on with
          | empty => exact mem_latSet_zero B
          | @insert r s hr ih =>
            have : (fun c => ∑ j ∈ insert r s, (V i j : ℚ) * B1 j.succ c) =
                (V i r : ℚ) • B1 r.succ + (fun c => ∑ j ∈ s, (V i j : ℚ) * B1 j.succ c) := by
              ext c; simp [Finset.sum_insert hr]
            rw [this]
            exact mem_latSet_add (mem_latSet_zsmul (V i r) (hB1_mem r.succ)) ih
        exact hsum Finset.univ
      have hBtail_apply : ∀ (i : Fin (m + 1)) (c : Fin N), Btail i c = ∑ j : Fin (m + 1), VQ i j * B1 j.succ c :=
        fun _ _ => rfl
      have hBtail_dot : ∀ i : Fin (m + 1), Btail i ⬝ᵥ v = if i = 0 then (h : ℚ) else 0 := by
        intro i
        have h1 : Btail i ⬝ᵥ v = ∑ j : Fin (m + 1), (V i j : ℚ) * (a j : ℚ) := by
          simp only [dotProduct, hBtail_apply, VQ, Matrix.map_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : (∑ k : Fin N, (V i j : ℚ) * B1 j.succ k * v k) = (V i j : ℚ) * (B1 j.succ ⬝ᵥ v) := by
            simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [hj, ha j]
        rw [h1]
        have hi := congrFun hVa i
        have hiQ : ((V *ᵥ a) i : ℚ) = ((if i = 0 then (h : ℤ) else 0 : ℤ) : ℚ) :=
          congrArg (Int.cast : ℤ → ℚ) hi
        simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul] at hiQ
        rw [hiQ]; split_ifs <;> simp
      let B' : Matrix (Fin (m + 1)) (Fin N) ℚ :=
        Matrix.of fun i => if i = 0 then (d : ℚ) • Btail 0 - (h : ℚ) • v else Btail i
      have hB'_mem : ∀ i, B' i ∈ latSet B := by
        intro i; by_cases hi : i = 0
        · subst hi; simp only [B', mat_of_row, ↓reduceIte]
          exact mem_latSet_sub (mem_latSet_zsmul (d : ℤ) (hBtail_mem 0))
            (mem_latSet_zsmul (h : ℤ) ⟨z, hz⟩)
        · simp [B', mat_of_row, hi, hBtail_mem i]
      have hB'_orth : ∀ i, B' i ⬝ᵥ v = 0 := by
        intro i; by_cases hi : i = 0
        · subst hi
          simp only [B', mat_of_row, ↓reduceIte, sub_dotProduct, smul_dotProduct, smul_eq_mul,
            hBtail_dot 0, hv_norm]
          ring
        · simp [B', mat_of_row, hi, hBtail_dot i]
      let B2 : Matrix (Fin (m + 2)) (Fin N) ℚ := Matrix.of fun i => Fin.cases v (fun j => B' j) i
      let Pblk : Matrix (Fin (m + 2)) (Fin (m + 2)) ℚ :=
        Matrix.of fun i j =>
          Fin.cases (if j = 0 then 1 else 0)
            (fun r => Fin.cases (if r = 0 then -(h : ℚ) else 0)
              (fun c => (if r = 0 then (d : ℚ) else 1) * VQ r c) j) i
      have hB2_eq : B2 = Pblk * B1 := by
        ext i c
        simp only [Matrix.mul_apply]
        refine Fin.cases ?_ ?_ i
        · rw [Fin.sum_univ_succ]
          have htail : (∑ j : Fin (m + 1), Pblk 0 j.succ * B1 j.succ c) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp [Pblk, Fin.succ_ne_zero]
          rw [htail, add_zero]; simp [Pblk, B2, hB1_0]
        · intro r
          rw [Fin.sum_univ_succ]
          by_cases hr : r = 0
          · subst hr
            simp only [B2, Matrix.of_apply, Fin.cases_succ, B', ↓reduceIte, Pi.sub_apply,
              Pi.smul_apply, smul_eq_mul, hBtail_apply, Pblk, Fin.cases_zero, hB1_0]
            rw [Finset.mul_sum]
            have hsum_eq : ∑ j : Fin (m + 1), (d : ℚ) * (VQ 0 j * B1 j.succ c) =
                ∑ j : Fin (m + 1), (d : ℚ) * VQ 0 j * B1 j.succ c :=
              Finset.sum_congr rfl fun j _ => by ring
            rw [hsum_eq]; ring
          · simp only [B2, Matrix.of_apply, Fin.cases_succ, B', hr, ↓reduceIte, hBtail_apply,
              Pblk, Fin.cases_zero, zero_mul, zero_add, one_mul]
      have hPblk_det : Pblk.det = (d : ℚ) * VQ.det := by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        have htail : (∑ j : Fin (m + 1), (-1 : ℚ) ^ (j.succ : ℕ) * Pblk 0 j.succ *
            (Pblk.submatrix Fin.succ j.succ.succAbove).det) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [Pblk, Fin.succ_ne_zero]
        rw [htail, add_zero]
        have h00 : Pblk 0 0 = 1 := by simp [Pblk]
        have hsub : Pblk.submatrix Fin.succ (0 : Fin (m + 2)).succAbove =
            Matrix.diagonal (fun r : Fin (m + 1) => if r = 0 then (d : ℚ) else 1) * VQ := by
          ext r c
          simp [Matrix.submatrix_apply, Fin.succAbove_zero, Pblk, Matrix.diagonal_mul]
        rw [h00, hsub, Matrix.det_mul, Matrix.det_diagonal]
        have hprod : (∏ r : Fin (m + 1), if r = 0 then (d : ℚ) else (1 : ℚ)) = (d : ℚ) := by
          rw [Finset.prod_ite_eq']; simp
        rw [hprod]; simp
      have hB2_det : (B2 * B2ᵀ).det = (d : ℚ) ^ 2 * (B * Bᵀ).det := by
        rw [hB2_eq, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B1,
          Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hB1_det, hPblk_det]
        have hVQ_det : VQ.det = 1 ∨ VQ.det = -1 := by
          have : VQ.det = (V.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) V).symm
          rw [this]; rcases hV_det with h1 | h1 <;> [left; right] <;> exact_mod_cast h1
        rcases hVQ_det with h1 | h1 <;> rw [h1] <;> ring
      have hB2_split : (B2 * B2ᵀ).det = (d : ℚ) * (B' * B'ᵀ).det := by
        rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
        have htail : (∑ i : Fin (m + 1), (-1 : ℚ) ^ (i.succ : ℕ) * (B2 * B2ᵀ) i.succ 0 *
            ((B2 * B2ᵀ).submatrix i.succ.succAbove Fin.succ).det) = 0 :=
          Finset.sum_eq_zero fun i _ => by
            have : (B2 * B2ᵀ) i.succ 0 = 0 := by rw [mul_transpose_apply]; exact hB'_orth i
            simp [this]
        rw [htail, add_zero]
        have hsub : (B2 * B2ᵀ).submatrix (0 : Fin (m + 2)).succAbove Fin.succ = B' * B'ᵀ := by
          ext i j; simp [Matrix.submatrix_apply, Fin.succAbove_zero, mul_transpose_apply, B2, mat_of_row]
        have h00 : (B2 * B2ᵀ) 0 0 = d := by rw [mul_transpose_apply]; exact hv_norm
        rw [hsub, h00]; simp
      have hdet_eq : (B' * B'ᵀ).det = (d : ℚ) * (B * Bᵀ).det := by
        have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
        apply mul_left_cancel₀ hdQ
        rw [← hB2_split, hB2_det]; ring
      refine ⟨B', hB'_mem, hB'_orth, fun i j => hB_dot_int (hB'_mem i) (hB'_mem j), ?_, ?_⟩
      · rw [hdet_eq]; exact mul_pos (by exact_mod_cast hd) hB_det
      · rw [hdet_eq]

/- ## Section 5b: Classification of unimodular lattices of rank ≤ 9 -/

private def HasOrthBasis (n N : ℕ) (B : Matrix (Fin n) (Fin N) ℚ) : Prop :=
  ∃ e : Fin n → Fin N → ℚ,
    (∀ i, e i ∈ latSet B) ∧ (∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0)

private def IsH8Lattice (N : ℕ) (B : Matrix (Fin 8) (Fin N) ℚ) : Prop :=
  ∃ e : Fin 8 → Fin N → ℚ,
    (∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0) ∧
    (∀ w : Fin N → ℚ, w ∈ latSet B ↔
      (∃ y : Fin 8 → ℤ, Even (∑ i : Fin 8, y i) ∧ w = ∑ i : Fin 8, (y i : ℚ) • e i) ∨
      (∃ y : Fin 8 → ℤ, Even (∑ i : Fin 8, y i) ∧
        w = ∑ i : Fin 8, ((y i : ℚ) + (1 : ℚ) / 2) • e i))

private lemma vecMul_injective_of_det_ne_zero {m N : ℕ} {B : Matrix (Fin m) (Fin N) ℚ}
    (hdet : (B * Bᵀ).det ≠ 0) {c₁ c₂ : Fin m → ℚ} (h : c₁ ᵥ* B = c₂ ᵥ* B) : c₁ = c₂ := by
  have h1 : (c₁ - c₂) ᵥ* B = 0 := by
    ext j
    have hj := congrFun h j
    simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply] at hj ⊢
    linarith
  have h2 : (c₁ - c₂) ᵥ* (B * Bᵀ) = 0 := by
    rw [← Matrix.vecMul_vecMul, h1, Matrix.zero_vecMul]
  haveI : Invertible (B * Bᵀ) := Matrix.invertibleOfIsUnitDet (B * Bᵀ) (isUnit_iff_ne_zero.mpr hdet)
  have h3 : (c₁ - c₂) ᵥ* ((B * Bᵀ) * (B * Bᵀ)⁻¹) = 0 := by
    rw [← Matrix.vecMul_vecMul, h2, Matrix.zero_vecMul]
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.vecMul_one] at h3
  exact sub_eq_zero.mp h3

private lemma hermite_bound_primitive {m N : ℕ} (B : Matrix (Fin (m + 1)) (Fin N) ℚ)
    (hB_det : 0 < (B * Bᵀ).det) :
    ∃ v ∈ latSet B, v ≠ 0 ∧
      (∀ p : ℕ, 1 < p → ∀ z : Fin (m + 1) → ℤ, v = (fun i => (z i : ℚ)) ᵥ* B →
        ¬ ∀ i, (p : ℤ) ∣ z i) ∧
      (v ⬝ᵥ v) ^ (m + 1) ≤ ((4 : ℚ) / 3) ^ ((m + 1) * m / 2) * (B * Bᵀ).det := by
  obtain ⟨z₀, hz₀_ne, hz₀_bd⟩ := hermite_bound (m + 1) (Nat.succ_pos m) B hB_det
  let g : ℕ := Finset.univ.gcd (fun i : Fin (m + 1) => (z₀ i).natAbs)
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    apply hz₀_ne; funext i
    exact Int.natAbs_eq_zero.mp (Finset.gcd_eq_zero_iff.mp hg0 i (Finset.mem_univ i))
  have hg_dvd : ∀ i, (g : ℤ) ∣ z₀ i := fun i =>
    Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  choose z hz using hg_dvd
  let v : Fin N → ℚ := (fun i => (z i : ℚ)) ᵥ* B
  let v₀ : Fin N → ℚ := (fun i => (z₀ i : ℚ)) ᵥ* B
  have hv₀_eq : v₀ = (g : ℚ) • v := by
    ext j
    simp only [v₀, v, Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hz i]; push_cast; ring
  have hz_ne : z ≠ 0 := by
    intro h0; apply hz₀_ne; funext i; rw [hz i, h0]; simp
  have hv_ne : v ≠ 0 := by
    intro h0
    have hq : (fun i => (z i : ℚ)) = (fun _ => (0 : ℚ)) :=
      vecMul_injective_of_det_ne_zero (ne_of_gt hB_det) (by rw [zero_fun_vecMul]; exact h0)
    apply hz_ne; funext i; exact_mod_cast congrFun hq i
  have hv_prim : ∀ p : ℕ, 1 < p → ∀ z' : Fin (m + 1) → ℤ, v = (fun i => (z' i : ℚ)) ᵥ* B →
      ¬ ∀ i, (p : ℤ) ∣ z' i := by
    intro p hp z' hz' hdiv
    have hzz' : z' = z := by
      have hq : (fun i => (z' i : ℚ)) = (fun i => (z i : ℚ)) :=
        vecMul_injective_of_det_ne_zero (ne_of_gt hB_det) hz'.symm
      funext i; exact_mod_cast congrFun hq i
    subst hzz'
    have hpg : p * g ∣ g := by
      apply Finset.dvd_gcd; intro i _
      rcases hdiv i with ⟨q, hq⟩
      have hi : ((p * g : ℕ) : ℤ) ∣ z₀ i := ⟨q, by rw [hz i, hq]; push_cast; ring⟩
      exact Int.ofNat_dvd_left.mp hi
    have hle : p * g ≤ g := Nat.le_of_dvd hg_pos hpg
    nlinarith
  have hnorm_le : v ⬝ᵥ v ≤ v₀ ⬝ᵥ v₀ := by
    rw [hv₀_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hg1 : (1 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hg_pos
    have hnn : 0 ≤ v ⬝ᵥ v := dot_self_nonneg v
    have hg2 : (1 : ℚ) ≤ (g : ℚ) * (g : ℚ) := by nlinarith
    nlinarith
  refine ⟨v, ⟨z, rfl⟩, hv_ne, hv_prim, ?_⟩
  calc (v ⬝ᵥ v) ^ (m + 1) ≤ (v₀ ⬝ᵥ v₀) ^ (m + 1) :=
        pow_le_pow_left₀ (dot_self_nonneg v) hnorm_le (m + 1)
    _ ≤ ((4 : ℚ) / 3) ^ ((m + 1) * m / 2) * (B * Bᵀ).det := by
        simpa [v₀] using hz₀_bd

private lemma unimodular_hasOrthBasis_of_unit {n N : ℕ} {B : Matrix (Fin (n + 1)) (Fin N) ℚ}
    (hU : IsUnimodular (n + 1) N B) {u : Fin N → ℚ} (hu_mem : u ∈ latSet B) (hu_norm : u ⬝ᵥ u = 1)
    (hrec : ∀ B' : Matrix (Fin n) (Fin N) ℚ, IsUnimodular n N B' → HasOrthBasis n N B') :
    HasOrthBasis (n + 1) N B := by
  obtain ⟨B', hU', hB'_orth, hB'_sub, _⟩ := unimodular_split_unit hU hu_mem hu_norm
  obtain ⟨e', he'_mem, he'_orth⟩ := hrec B' hU'
  have he'_u : ∀ i, e' i ⬝ᵥ u = 0 := by
    intro i
    rcases he'_mem i with ⟨z, hz⟩
    rw [hz]
    simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : (∑ k : Fin N, (z j : ℚ) * B' j k * u k) = (z j : ℚ) * (B' j ⬝ᵥ u) := by
      simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [this, hB'_orth j, mul_zero]
  refine ⟨Fin.cases u e', fun i => Fin.cases hu_mem (fun j => hB'_sub _ (he'_mem j)) i, ?_⟩
  intro i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simp [hu_norm]
    · simp [dotProduct_comm u (e' j'), he'_u j', (Fin.succ_ne_zero j').symm]
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simp [he'_u i']
    · simpa [Fin.succ_inj] using he'_orth i' j'

private lemma neighbor_of_unimodular {n N : ℕ} {B : Matrix (Fin n) (Fin N) ℚ}
    (hU : IsUnimodular n N B) {p : ℕ} (hp : p.Prime)
    {t : Fin N → ℚ} (ht_mem : t ∈ latSet B)
    (ht_not : ¬ ∃ w ∈ latSet B, t = (p : ℚ) • w)
    (ht_norm : ∃ k : ℤ, t ⬝ᵥ t = (p : ℚ) ^ 2 * k) :
    ∃ (BK : Matrix (Fin n) (Fin N) ℚ) (x : Fin N → ℚ),
      IsUnimodular n N BK ∧
      x ∈ latSet B ∧
      (∀ w : Fin N → ℚ, w ∈ latSet BK ↔
        ∃ v ∈ latSet B, (∃ a : ℤ, v ⬝ᵥ t = (p : ℚ) * a) ∧
          ∃ c : ℤ, w = v + (c : ℚ) • ((1 / (p : ℚ)) • t)) ∧
      (∀ y ∈ latSet BK, (∃ a : ℤ, (p : ℚ) * (y ⬝ᵥ x) = a) ∧
        (y ∈ latSet B ↔ ∃ a : ℤ, y ⬝ᵥ x = a)) := by
  have hp_pos : 0 < p := hp.pos
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases ht_mem with ⟨zt, hzt⟩
  have hzt_not_dvd : ¬ ∀ i, (p : ℤ) ∣ zt i := by
    intro hdiv
    choose y hy using hdiv
    apply ht_not
    refine ⟨(fun i => (y i : ℚ)) ᵥ* B, ⟨y, rfl⟩, ?_⟩
    rw [hzt]; ext j
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hy i]; push_cast; ring
  -- Gram matrix G over ℤ has det = 1, so G⁻¹ is over ℤ
  choose GZ0 hGZ using hU.1
  let GZ : Matrix (Fin n) (Fin n) ℤ := Matrix.of GZ0
  have hG_map : B * Bᵀ = GZ.map (Int.cast : ℤ → ℚ) := by ext i j; simp [GZ, hGZ i j]
  have hGZ_det : GZ.det = 1 := by
    have h1 : (GZ.det : ℚ) = (B * Bᵀ).det := by rw [hG_map, mat_map_intCast_det]
    rw [hU.2] at h1; exact_mod_cast h1
  have hrow_dot_t : ∀ i : Fin n, B i ⬝ᵥ t = ((GZ *ᵥ zt) i : ℚ) := by
    intro i
    rw [hzt]
    simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (∑ k : Fin N, B i k * ((zt j : ℚ) * B j k)) = (B * Bᵀ) i j * (zt j : ℚ) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hj, hGZ i j]; simp [GZ, mul_comm]
  have hex_i0 : ∃ i₀ : Fin n, ¬ (p : ℤ) ∣ (GZ *ᵥ zt) i₀ := by
    by_contra hall
    push_neg at hall
    apply hzt_not_dvd
    intro i
    have hmul : GZ.adjugate *ᵥ (GZ *ᵥ zt) = zt := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hGZ_det, one_smul, Matrix.one_mulVec]
    rw [← congrFun hmul i]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hall j) _
  rcases hex_i0 with ⟨i₀, hi₀⟩
  -- Pick r : ℤ with r * (GZ *ᵥ zt) i₀ ≡ 1 (mod p)
  haveI : Fact p.Prime := ⟨hp⟩
  let a0 : ℤ := (GZ *ᵥ zt) i₀
  have ha0_ne : (a0 : ZMod p) ≠ 0 := by
    intro h0; exact hi₀ ((ZMod.intCast_zmod_eq_zero_iff_dvd a0 p).mp h0)
  let r : ℤ := ((a0 : ZMod p)⁻¹).val
  have hr_mod : (p : ℤ) ∣ r * a0 - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [r]
    rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ ha0_ne, sub_self]
  let x : Fin N → ℚ := (r : ℚ) • B i₀
  have hx_mem : x ∈ latSet B := mem_latSet_zsmul r (mem_latSet_row B i₀)
  have hxt_mod : ∃ m : ℤ, x ⬝ᵥ t = 1 + (p : ℚ) * m := by
    rcases hr_mod with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h1 : x ⬝ᵥ t = (r : ℚ) * (a0 : ℚ) := by
      simp [x, smul_dotProduct, hrow_dot_t i₀, a0]
    rw [h1]
    have h2 : (r : ℚ) * (a0 : ℚ) - 1 = (p : ℚ) * (m : ℚ) := by exact_mod_cast hm
    linarith
  -- Pull back K to coordinates in Fin n → ℚ
  let S : AddSubgroup (Fin n → ℚ) :=
    { carrier := {y | ∃ z : Fin n → ℤ, (∃ a : ℤ, ((fun i => (z i : ℚ)) ᵥ* B) ⬝ᵥ t = (p : ℚ) * a) ∧
        ∃ c : ℤ, y = (fun i => (z i : ℚ)) + (c : ℚ) • ((1 / (p : ℚ)) • (fun i => (zt i : ℚ)))}
      zero_mem' := ⟨0, ⟨0, by simp [zero_fun_vecMul]⟩, 0, by ext i; simp⟩
      add_mem' := by
        rintro y₁ y₂ ⟨z₁, ⟨a₁, ha₁⟩, c₁, rfl⟩ ⟨z₂, ⟨a₂, ha₂⟩, c₂, rfl⟩
        refine ⟨z₁ + z₂, ⟨a₁ + a₂, ?_⟩, c₁ + c₂, ?_⟩
        · have hadd : (fun i => ((z₁ + z₂) i : ℚ)) ᵥ* B =
              ((fun i => (z₁ i : ℚ)) ᵥ* B) + ((fun i => (z₂ i : ℚ)) ᵥ* B) := by
            ext j; simp [Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
          rw [hadd, add_dotProduct, ha₁, ha₂]; push_cast; ring
        · ext i; simp; ring
      neg_mem' := by
        rintro y ⟨z, ⟨a, ha⟩, c, rfl⟩
        refine ⟨-z, ⟨-a, ?_⟩, -c, ?_⟩
        · have hneg : (fun i => ((-z) i : ℚ)) ᵥ* B = -((fun i => (z i : ℚ)) ᵥ* B) := by
            ext j; simp [Matrix.vecMul, dotProduct, Finset.sum_neg_distrib]
          rw [hneg, neg_dotProduct, ha]; push_cast; ring
        · ext i; simp; ring }
  have hS_lo : ∀ z : Fin n → ℤ, (fun i => (p : ℚ) * (z i : ℚ)) ∈ S := by
    intro z
    refine ⟨(p : ℤ) • z, ?_, 0, by ext i; simp⟩
    obtain ⟨d, hd⟩ := unimodular_dot_int hU (⟨z, rfl⟩ : _ ∈ latSet B) ⟨zt, hzt⟩
    refine ⟨d, ?_⟩
    have hsc : (fun i => (((p : ℤ) • z) i : ℚ)) ᵥ* B = (p : ℚ) • ((fun i => (z i : ℚ)) ᵥ* B) := by
      ext j; simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]
    rw [hsc, smul_dotProduct, smul_eq_mul, hd]
  have hS_hi : ∀ y ∈ S, ∀ i : Fin n, ∃ k : ℤ, (p : ℚ) * y i = k := by
    rintro y ⟨z, _, c, rfl⟩ i
    refine ⟨(p : ℤ) * z i + c * zt i, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp [hpQ]
  obtain ⟨M, hM_det, hM_iff⟩ := subgroup_qpow_has_basis S p p hp_pos hp_pos hS_lo hS_hi
  let BK : Matrix (Fin n) (Fin N) ℚ := M * B
  have hBK_iff : ∀ w : Fin N → ℚ, w ∈ latSet BK ↔
      ∃ v ∈ latSet B, (∃ a : ℤ, v ⬝ᵥ t = (p : ℚ) * a) ∧
        ∃ c : ℤ, w = v + (c : ℚ) • ((1 / (p : ℚ)) • t) := by
    intro w
    constructor
    · rintro ⟨q, rfl⟩
      have hqM : (fun i => (q i : ℚ)) ᵥ* M ∈ S := (hM_iff _).mpr ⟨q, rfl⟩
      rcases hqM with ⟨z, hz_dot, c, hq_eq⟩
      refine ⟨(fun i => (z i : ℚ)) ᵥ* B, ⟨z, rfl⟩, hz_dot, c, ?_⟩
      rw [show ((fun i => (q i : ℚ)) ᵥ* BK) = ((fun i => (q i : ℚ)) ᵥ* M) ᵥ* B by
        exact (Matrix.vecMul_vecMul _ M B).symm, hq_eq, hzt]
      ext j
      simp only [Matrix.vecMul, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    · rintro ⟨_, ⟨z, rfl⟩, hz_dot, c, rfl⟩
      have hyS : (fun i => (z i : ℚ)) + (c : ℚ) • ((1 / (p : ℚ)) • (fun i => (zt i : ℚ))) ∈ S :=
        ⟨z, hz_dot, c, rfl⟩
      rcases (hM_iff _).mp hyS with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [show ((fun i => (q i : ℚ)) ᵥ* BK) = ((fun i => (q i : ℚ)) ᵥ* M) ᵥ* B by
        exact (Matrix.vecMul_vecMul _ M B).symm, ← hq, hzt]
      ext j
      simp only [Matrix.vecMul, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
  -- Integrality of BK
  have hK_dot_int : ∀ {w₁ w₂ : Fin N → ℚ}, w₁ ∈ latSet BK → w₂ ∈ latSet BK →
      ∃ k : ℤ, w₁ ⬝ᵥ w₂ = k := by
    intro w₁ w₂ hw₁ hw₂
    rcases (hBK_iff w₁).mp hw₁ with ⟨v₁, hv₁, ⟨a₁, ha₁⟩, c₁, rfl⟩
    rcases (hBK_iff w₂).mp hw₂ with ⟨v₂, hv₂, ⟨a₂, ha₂⟩, c₂, rfl⟩
    obtain ⟨d₁₂, hd₁₂⟩ := unimodular_dot_int hU hv₁ hv₂
    rcases ht_norm with ⟨kt, hkt⟩
    refine ⟨d₁₂ + c₂ * a₁ + c₁ * a₂ + c₁ * c₂ * kt, ?_⟩
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hd₁₂, ha₁, dotProduct_comm t v₂, ha₂, hkt]
    push_cast; field_simp [hpQ]; ring
  have hBK_int : ∀ i j, ∃ k : ℤ, (BK * BKᵀ) i j = k := fun i j => by
    rw [mul_transpose_apply]; exact hK_dot_int (mem_latSet_row BK i) (mem_latSet_row BK j)
  -- Explicit sublattice A * B ⊆ L₀ ⊆ K with |det A| = p
  let A : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j =>
      if i = i₀ then (if j = i₀ then (p : ℤ) else 0)
      else (if j = i then 1 else 0) - (if j = i₀ then (GZ *ᵥ zt) i * r else 0)
  have hAB_mem : ∀ i : Fin n, ((A.map (Int.cast : ℤ → ℚ)) * B) i ∈ latSet BK := by
    intro i
    rw [hBK_iff]
    refine ⟨((A.map (Int.cast : ℤ → ℚ)) * B) i, ⟨A i, by
      ext k; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]⟩, ?_, 0, by simp⟩
    by_cases hi : i = i₀
    · rw [hi]
      refine ⟨a0, ?_⟩
      have hrow : ((A.map (Int.cast : ℤ → ℚ)) * B) i₀ = (p : ℚ) • B i₀ := by
        ext k
        simp only [Matrix.mul_apply, Matrix.map_apply, A, Matrix.of_apply, ↓reduceIte,
          Pi.smul_apply, smul_eq_mul]
        have : ∀ j : Fin n, (((if j = i₀ then (p : ℤ) else 0 : ℤ) : ℚ) * B j k) =
            if j = i₀ then (p : ℚ) * B i₀ k else 0 := fun j => by by_cases hj : j = i₀ <;> simp [hj]
        simp_rw [this]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hrow, smul_dotProduct, smul_eq_mul, hrow_dot_t i₀]
    · have hrow : ((A.map (Int.cast : ℤ → ℚ)) * B) i =
          B i - (((GZ *ᵥ zt) i * r : ℤ) : ℚ) • B i₀ := by
        ext k
        simp only [Matrix.mul_apply, Matrix.map_apply, A, Matrix.of_apply, hi, ↓reduceIte,
          Int.cast_sub, sub_mul, Finset.sum_sub_distrib, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : (∑ j : Fin n, (((if j = i then (1 : ℤ) else 0 : ℤ) : ℚ) * B j k)) = B i k := by
          have : ∀ j, (((if j = i then (1 : ℤ) else 0 : ℤ) : ℚ) * B j k) =
              if j = i then B i k else 0 := fun j => by by_cases hj : j = i <;> simp [hj]
          simp_rw [this]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have h2 : (∑ j : Fin n, (((if j = i₀ then (GZ *ᵥ zt) i * r else 0 : ℤ) : ℚ) * B j k)) =
            (((GZ *ᵥ zt) i * r : ℤ) : ℚ) * B i₀ k := by
          have : ∀ j, (((if j = i₀ then (GZ *ᵥ zt) i * r else 0 : ℤ) : ℚ) * B j k) =
              if j = i₀ then (((GZ *ᵥ zt) i * r : ℤ) : ℚ) * B i₀ k else 0 := fun j => by
            by_cases hj : j = i₀ <;> simp [hj]
          simp_rw [this]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [h1, h2]
      rw [hrow, sub_dotProduct, smul_dotProduct, smul_eq_mul, hrow_dot_t i, hrow_dot_t i₀]
      rcases hr_mod with ⟨m, hm⟩
      refine ⟨-((GZ *ᵥ zt) i * m), ?_⟩
      have h2 : (r : ℚ) * (a0 : ℚ) - 1 = (p : ℚ) * (m : ℚ) := by exact_mod_cast hm
      change ((GZ *ᵥ zt) i : ℚ) - (((GZ *ᵥ zt) i * r : ℤ) : ℚ) * (a0 : ℚ) = _
      push_cast; linear_combination -((GZ *ᵥ zt) i : ℚ) * h2
  have hA_det : A.det = (p : ℤ) := by
    -- Expand det along row i₀ (only entry (i₀, i₀) is nonzero = p, minor is diagonal 1s!)
    rw [Matrix.det_apply']
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin n, A (σ i) i =
        if σ = 1 then (p : ℤ) else 0 := by
      intro σ
      by_cases hσ : σ = 1
      · subst hσ
        simp only [map_one, Units.val_one, one_mul, Equiv.Perm.coe_one, id_eq, ↓reduceIte]
        have hf : ∀ i : Fin n, A i i = if i = i₀ then (p : ℤ) else 1 := fun i => by
          by_cases hi : i = i₀ <;> simp [A, hi]
        simp_rw [hf]; simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
      · rw [if_neg hσ]
        -- If σ i₀ ≠ i₀, then in row i₀ (which is σ (σ⁻¹ i₀)), col σ⁻¹ i₀ ≠ i₀ gives A i₀ (σ⁻¹ i₀) = 0!
        by_cases hfix : σ i₀ = i₀
        · -- Then ∃ j ≠ i₀ with σ j ≠ j; for that j, σ j ≠ i₀ (since σ i₀ = i₀) and j ≠ σ j and j ≠ i₀, so A (σ j) j = 0!
          have hex : ∃ j : Fin n, σ j ≠ j := by
            by_contra hall; push_neg at hall; exact hσ (Equiv.ext hall)
          rcases hex with ⟨j, hj⟩
          have hj0 : j ≠ i₀ := fun h => hj (by rw [h, hfix])
          have hσj0 : σ j ≠ i₀ := fun h => hj0 (σ.injective (h.trans hfix.symm))
          have h0 : A (σ j) j = 0 := by
            have hne : j ≠ σ j := hj.symm
            simp [A, hσj0, hne, hj0]
          rw [Finset.prod_eq_zero (f := fun i => A (σ i) i) (Finset.mem_univ j) h0, mul_zero]
        · have h0 : A (σ (σ⁻¹ i₀)) (σ⁻¹ i₀) = 0 := by
            have hinv : σ (σ.symm i₀) = i₀ := Equiv.apply_symm_apply σ i₀
            have hne : σ.symm i₀ ≠ i₀ := fun h => hfix (by calc σ i₀ = σ (σ.symm i₀) := by rw [h]
              _ = i₀ := hinv)
            change A (σ (σ.symm i₀)) (σ.symm i₀) = 0
            rw [hinv]; simp [A, hne]
          rw [Finset.prod_eq_zero (f := fun i => A (σ i) i) (Finset.mem_univ (σ⁻¹ i₀)) h0, mul_zero]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · exact (hterm 1).trans (by simp)
    · intro σ _ hσ; exact (hterm σ).trans (by simp [hσ])
    · intro h; exact absurd (Finset.mem_univ 1) h
  -- Write (A * B) = C * BK for integer C, compare Gram determinants!
  choose C hC using hAB_mem
  let CZ : Matrix (Fin n) (Fin n) ℤ := Matrix.of C
  let CQ : Matrix (Fin n) (Fin n) ℚ := CZ.map (Int.cast : ℤ → ℚ)
  have hAB_eq : (A.map (Int.cast : ℤ → ℚ)) * B = CQ * BK := by
    ext i k
    have hi := congrFun (hC i) k
    simpa [CQ, CZ, Matrix.mul_apply, Matrix.vecMul, dotProduct] using hi
  have hGram_eq : (A.map (Int.cast : ℤ → ℚ)) * (B * Bᵀ) * (A.map (Int.cast : ℤ → ℚ))ᵀ =
      CQ * (BK * BKᵀ) * CQᵀ := by
    have h1 : ((A.map (Int.cast : ℤ → ℚ)) * B) * ((A.map (Int.cast : ℤ → ℚ)) * B)ᵀ =
        (CQ * BK) * (CQ * BK)ᵀ := by rw [hAB_eq]
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using h1
  have hdet_eq : ((p : ℤ) : ℚ) ^ 2 = (CZ.det : ℚ) ^ 2 * (BK * BKᵀ).det := by
    have h1 := congrArg Matrix.det hGram_eq
    simp only [Matrix.det_mul, Matrix.det_transpose, hU.2, mul_one] at h1
    have hAQ : (A.map (Int.cast : ℤ → ℚ)).det = (p : ℚ) := by
      rw [mat_map_intCast_det, hA_det]; simp
    have hCQ : CQ.det = (CZ.det : ℚ) := mat_map_intCast_det CZ
    rw [hAQ, hCQ] at h1
    rw [Int.cast_natCast]; linear_combination h1
  -- (BK * BKᵀ).det is a positive integer D dividing p^2
  have hBK_int' := hBK_int
  choose GK0 hGK using hBK_int
  let GK : Matrix (Fin n) (Fin n) ℤ := Matrix.of GK0
  have hGK_map : BK * BKᵀ = GK.map (Int.cast : ℤ → ℚ) := by ext i j; simp [GK, hGK i j]
  have hGK_det : (BK * BKᵀ).det = (GK.det : ℚ) := by rw [hGK_map, mat_map_intCast_det]
  have hBK_det_pos : 0 < (BK * BKᵀ).det := by
    have h1 : BK * BKᵀ = M * (B * Bᵀ) * Mᵀ := by simp [BK, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hU.2, mul_one]
    exact mul_self_pos.mpr hM_det
  have hDZ : (p : ℤ) ^ 2 = CZ.det ^ 2 * GK.det := by
    rw [hGK_det] at hdet_eq; exact_mod_cast hdet_eq
  have hGK_pos : 0 < GK.det := by rw [hGK_det] at hBK_det_pos; exact_mod_cast hBK_det_pos
  have hGK_det_one : GK.det = 1 := by
    -- If |CZ.det| = 1, then C is invertible over ℤ so BK = C⁻¹ * A * B ⊆ latSet B, contradicting (1/p)•t ∈ latSet BK \ latSet B!
    have hC_ne_pm1 : CZ.det ≠ 1 ∧ CZ.det ≠ -1 := by
      have hcontra : CZ.det = 1 ∨ CZ.det = -1 → False := by
        intro hpm
        let Cinv : Matrix (Fin n) (Fin n) ℤ := CZ.det • CZ.adjugate
        have hCinv_mul : Cinv * CZ = 1 := by
          simp only [Cinv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul]
          rcases hpm with h | h <;> simp [h]
        have hBK_eq : BK = ((Cinv * A).map (Int.cast : ℤ → ℚ)) * B := by
          have h1 : (Cinv.map (Int.cast : ℤ → ℚ)) * CQ = 1 := by
            change Cinv.map (Int.cast : ℤ → ℚ) * CZ.map (Int.cast : ℤ → ℚ) = 1
            rw [← mat_map_intCast_mul, hCinv_mul, mat_map_intCast_one]
          calc BK = 1 * BK := (Matrix.one_mul _).symm
            _ = ((Cinv.map (Int.cast : ℤ → ℚ)) * CQ) * BK := by rw [h1]
            _ = (Cinv.map (Int.cast : ℤ → ℚ)) * (CQ * BK) := Matrix.mul_assoc ..
            _ = (Cinv.map (Int.cast : ℤ → ℚ)) * ((A.map (Int.cast : ℤ → ℚ)) * B) := by rw [← hAB_eq]
            _ = ((Cinv * A).map (Int.cast : ℤ → ℚ)) * B := by
                rw [← Matrix.mul_assoc, ← mat_map_intCast_mul]
        have htp_mem : (1 / (p : ℚ)) • t ∈ latSet BK := by
          rw [hBK_iff]
          exact ⟨0, mem_latSet_zero B, ⟨0, by simp⟩, 1, by simp⟩
        rcases htp_mem with ⟨q, hq⟩
        have htp_in_B : (1 / (p : ℚ)) • t ∈ latSet B := by
          refine ⟨q ᵥ* (Cinv * A), ?_⟩
          rw [hq, hBK_eq, ← Matrix.vecMul_vecMul]
          ext k; simp [Matrix.vecMul, dotProduct]
        apply ht_not
        refine ⟨(1 / (p : ℚ)) • t, htp_in_B, ?_⟩
        ext k; simp [hpQ]
      exact ⟨fun h => hcontra (Or.inl h), fun h => hcontra (Or.inr h)⟩
    have hdvd_nat : CZ.det.natAbs ^ 2 * GK.det.natAbs = p ^ 2 := by
      have h1 : ((CZ.det.natAbs ^ 2 * GK.det.natAbs : ℕ) : ℤ) = ((p ^ 2 : ℕ) : ℤ) := by
        rw [Int.natCast_mul, Int.natCast_pow, Int.natCast_pow, Int.natAbs_sq,
          Int.natAbs_of_nonneg (le_of_lt hGK_pos)]
        exact hDZ.symm
      exact_mod_cast h1
    have hC_ge2 : 2 ≤ CZ.det.natAbs := by
      have hne0 : CZ.det.natAbs ≠ 0 := by
        intro h0; rw [h0] at hdvd_nat; simp [sq] at hdvd_nat; exact hp.ne_zero hdvd_nat
      have hne1 : CZ.det.natAbs ≠ 1 := by
        intro h1
        rcases Int.natAbs_eq CZ.det with h | h <;> rw [h1] at h
        · exact hC_ne_pm1.1 h
        · exact hC_ne_pm1.2 h
      omega
    have hC_dvd_p : CZ.det.natAbs ∣ p := by
      have hsq : CZ.det.natAbs ^ 2 ∣ p ^ 2 := ⟨GK.det.natAbs, hdvd_nat.symm⟩
      exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hsq
    have hC_eq_p : CZ.det.natAbs = p :=
      (hp.eq_one_or_self_of_dvd _ hC_dvd_p).resolve_left (by omega)
    rw [hC_eq_p] at hdvd_nat
    have hGK_nat1 : GK.det.natAbs = 1 := by
      have hp2 : 0 < p ^ 2 := pow_pos hp_pos 2
      nlinarith
    omega
  have hBK_unim : IsUnimodular n N BK := ⟨hBK_int', by rw [hGK_det, hGK_det_one]; simp⟩
  refine ⟨BK, x, hBK_unim, hx_mem, hBK_iff, ?_⟩
  intro y hy
  rcases (hBK_iff y).mp hy with ⟨v, hv, ⟨a, ha⟩, c, rfl⟩
  obtain ⟨dvx, hdvx⟩ := unimodular_dot_int hU hv hx_mem
  rcases hxt_mod with ⟨m, hm⟩
  have htx : t ⬝ᵥ x = 1 + (p : ℚ) * m := by rw [dotProduct_comm, hm]
  constructor
  · refine ⟨(p : ℤ) * dvx + c * (1 + (p : ℤ) * m), ?_⟩
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hdvx, htx]
    push_cast; field_simp [hpQ]
  · constructor
    · intro hyB
      exact unimodular_dot_int hU hyB hx_mem
    · rintro ⟨q, hq⟩
      have h1 : (v + (c : ℚ) • ((1 / (p : ℚ)) • t)) ⬝ᵥ x =
          (dvx : ℚ) + (c : ℚ) * (1 / (p : ℚ)) * (1 + (p : ℚ) * m) := by
        simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hdvx, htx]; ring
      rw [h1] at hq
      have h2 : (c : ℚ) = (p : ℚ) * ((q : ℚ) - (dvx : ℚ) - (c : ℚ) * (m : ℚ)) := by
        field_simp [hpQ] at hq ⊢; linarith
      have hdvd : (p : ℤ) ∣ c := ⟨q - dvx - c * m, by exact_mod_cast h2⟩
      rcases hdvd with ⟨c', hc'⟩
      have hsimp : (c : ℚ) • ((1 / (p : ℚ)) • t) = (c' : ℚ) • t := by
        ext k; simp only [Pi.smul_apply, smul_eq_mul, hc', Int.cast_mul, Int.cast_natCast]
        field_simp [hpQ]
      rw [hsimp]
      exact mem_latSet_add hv (mem_latSet_zsmul c' ⟨zt, hzt⟩)

private lemma orth_basis_expand {n N : ℕ} {e : Fin n → Fin N → ℚ}
    (he : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0)
    (c : Fin n → ℚ) :
    (∀ j, (∑ i : Fin n, c i • e i) ⬝ᵥ e j = c j) ∧
    (∑ i : Fin n, c i • e i) ⬝ᵥ (∑ i : Fin n, c i • e i) = ∑ i : Fin n, (c i) ^ 2 := by
  have h1 : ∀ j, (∑ i : Fin n, c i • e i) ⬝ᵥ e j = c j := by
    intro j
    rw [sum_dotProduct]
    have ht : ∀ i : Fin n, (c i • e i) ⬝ᵥ e j = if i = j then c j else 0 := by
      intro i; rw [smul_dotProduct, smul_eq_mul, he i j]
      by_cases hij : i = j <;> simp [hij]
    simp_rw [ht]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine ⟨h1, ?_⟩
  rw [dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_smul, smul_eq_mul, h1 j, sq]

private lemma no_unit_neighbor2_analysis {n N : ℕ} {B BK : Matrix (Fin n) (Fin N) ℚ}
    (hU : IsUnimodular n N B) (hUK : IsUnimodular n N BK)
    (hno1 : ∀ w ∈ latSet B, w ≠ 0 → 2 ≤ w ⬝ᵥ w)
    {x : Fin N → ℚ} (hx_mem : x ∈ latSet B)
    (hK_x : ∀ y ∈ latSet BK, (∃ a : ℤ, (2 : ℚ) * (y ⬝ᵥ x) = a) ∧
      (y ∈ latSet B ↔ ∃ a : ℤ, y ⬝ᵥ x = a))
    (hK_orth : HasOrthBasis n N BK) :
    4 ∣ n ∧ ∀ (hn : n = 8), IsH8Lattice N (B.submatrix (Fin.cast hn.symm) id) := by
  obtain ⟨e, he_mem, he_orth⟩ := hK_orth
  have hBK_eq := exists_orth_basis_mem_iff hUK e he_mem he_orth
  -- Express x in the orthonormal basis e (since 2 • x ∈ K* = K)
  have ha_ex : ∀ i : Fin n, ∃ a : ℤ, (2 : ℚ) * (e i ⬝ᵥ x) = a := fun i => (hK_x (e i) (he_mem i)).1
  choose a ha using ha_ex
  have ha_odd : ∀ i : Fin n, Odd (a i) := by
    intro i
    by_contra hev
    rw [Int.not_odd_iff_even] at hev
    rcases hev with ⟨m, hm⟩
    have hei_in_B : e i ∈ latSet B := by
      rw [(hK_x (e i) (he_mem i)).2]
      refine ⟨m, ?_⟩
      have h1 := ha i
      have h2 : (a i : ℚ) = (2 : ℚ) * (m : ℚ) := by rw [hm]; push_cast; ring
      linarith
    have hei_ne : e i ≠ 0 := by
      intro h0; have := he_orth i i; rw [h0] at this; norm_num at this
    have hge2 := hno1 (e i) hei_in_B hei_ne
    have h1 := he_orth i i
    simp at h1; linarith
  -- Show x = ∑ (a i / 2) • e i! Since both B and K span the same n-dim space, check (x - ∑ (a i / 2) e i) ∈ K⊥ = 0!
  -- Specifically, 2 • x ∈ latSet BK because ∀ y ∈ latSet BK, (2 • x) ⬝ᵥ y = 2 * (y ⬝ᵥ x) ∈ ℤ!
  -- Wait: use that 2 • x ∈ span_ℚ(rows BK) because x ∈ latSet B and 2 • latSet B ⊆ latSet BK?
  -- Even simpler: (2 • x) ⬝ᵥ e i = a i, and ∃ u ∈ latSet BK? Wait: x ∈ latSet B ⇒ 2 • x ∈ latSet BK!
  -- Check: ∀ w ∈ latSet B, does 2 • w ∈ latSet BK?
  -- Wait: hK_x only tells us about y ∈ latSet BK! To show x = ∑ (a i / 2) • e i, show 2 • x ∈ span_ℚ(BK):
  -- Even simpler: compute (2 • x - ∑ a i • e i) ⬝ᵥ (2 • x - ∑ a i • e i) = 0? We'd need x ∈ span_ℚ(e)!
  -- We DO have x ∈ span_ℚ(e) because B and BK are unimodular and K ∩ B has full rank n (since 2 • K ⊆ B ⇒ K ⊆ (1/2) B ⇒ B ⊆ span_ℚ K)!
  have h2e_in_B : ∀ i : Fin n, (2 : ℚ) • e i ∈ latSet B := by
    intro i
    have h2e_K : (2 : ℚ) • e i ∈ latSet BK := mem_latSet_zsmul 2 (he_mem i)
    rw [(hK_x _ h2e_K).2]
    refine ⟨a i, ?_⟩
    rw [smul_dotProduct, smul_eq_mul]; exact ha i
  -- Express (2 • e i) = M * B with M ∈ ℤ^{n × n}; then det(M B (M B)ᵀ) = det(4 I_n) = 4^n ≠ 0 ⇒ M is invertible over ℚ ⇒ B = M⁻¹ (2 • E) ⊆ span_ℚ(e)!
  choose M hM using h2e_in_B
  let MQ : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => (M i j : ℚ)
  let E : Matrix (Fin n) (Fin N) ℚ := Matrix.of e
  have h2E_eq : (2 : ℚ) • E = MQ * B := by
    ext i k
    have hi := congrFun (hM i) k
    simpa [E, MQ, Matrix.mul_apply, Matrix.vecMul, dotProduct] using hi
  have hEEt : E * Eᵀ = 1 := by
    ext i j; rw [mul_transpose_apply]; dsimp only [E]; rw [mat_of_row, mat_of_row]; simpa [Matrix.one_apply] using he_orth i j
  have hMQ_det : MQ.det ≠ 0 := by
    intro h0
    have h1 : (MQ * B) * (MQ * B)ᵀ = ((2 : ℚ) • E) * ((2 : ℚ) • E)ᵀ := by rw [h2E_eq]
    have h2 : (MQ * B) * (MQ * B)ᵀ = MQ * (B * Bᵀ) * MQᵀ := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    have h3 : ((2 : ℚ) • E) * ((2 : ℚ) • E)ᵀ = (4 : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
      simp [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hEEt]; norm_num
    rw [h2, h3] at h1
    have hdet := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_mul, h0, zero_mul, zero_mul, Matrix.det_smul, Matrix.det_one,
      mul_one, Fintype.card_fin] at hdet
    have : (4 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    exact this hdet.symm
  have hspan_e : ∀ w ∈ latSet B, w = ∑ i : Fin n, (w ⬝ᵥ e i) • e i := by
    rintro w ⟨z, rfl⟩
    have hB_eq : B = (2 : ℚ) • (MQ⁻¹ * E) := by
      calc B = (MQ⁻¹ * MQ) * B := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMQ_det), Matrix.one_mul]
        _ = MQ⁻¹ * (MQ * B) := Matrix.mul_assoc ..
        _ = MQ⁻¹ * ((2 : ℚ) • E) := by rw [← h2E_eq]
        _ = (2 : ℚ) • (MQ⁻¹ * E) := Matrix.mul_smul ..
    let c : Fin n → ℚ := (2 : ℚ) • ((fun i => (z i : ℚ)) ᵥ* MQ⁻¹)
    have hw_eq : ((fun i => (z i : ℚ)) ᵥ* B) = ∑ i : Fin n, c i • e i := by
      rw [hB_eq]
      ext k
      simp only [c, E, Matrix.vecMul, dotProduct, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hw_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(orth_basis_expand he_orth c).1 i]
  have hx_eq : x = ∑ i : Fin n, ((a i : ℚ) / 2) • e i := by
    rw [hspan_e x hx_mem]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := ha i
    rw [dotProduct_comm] at h1
    congr 1; linarith
  have h4x_norm : (4 : ℚ) * (x ⬝ᵥ x) = ∑ i : Fin n, (a i : ℚ) ^ 2 := by
    rw [hx_eq, (orth_basis_expand he_orth (fun i => (a i : ℚ) / 2)).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨kx, hkx⟩ := unimodular_dot_int hU hx_mem hx_mem
  have h4kx : 4 * kx = ∑ i : Fin n, (a i) ^ 2 := by
    have : (4 * kx : ℚ) = ∑ i : Fin n, (a i : ℚ) ^ 2 := by rw [← h4x_norm, hkx]
    exact_mod_cast this
  have hmod8 : (∑ i : Fin n, (a i) ^ 2) % 8 = (n : ℤ) % 8 := by
    have hterm : ∀ i : Fin n, (a i) ^ 2 % 8 = 1 := by
      intro i
      rcases ha_odd i with ⟨m, hm⟩
      have hsq : (a i) ^ 2 = 4 * m * (m + 1) + 1 := by rw [hm]; ring
      have hev : Even (m * (m + 1)) := Int.even_mul_succ_self m
      rcases hev with ⟨t, ht⟩
      have hsq2 : (a i) ^ 2 = 8 * t + 1 := by rw [hsq]; linarith
      omega
    have hsum_mod : (∑ i : Fin n, (a i) ^ 2) % 8 = (∑ _i : Fin n, (1 : ℤ)) % 8 := by
      have hdvd : (8 : ℤ) ∣ (∑ i : Fin n, (a i) ^ 2) - (∑ _i : Fin n, (1 : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun i _ => ?_
        have := hterm i; omega
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
    rw [hsum_mod]; simp
  have h4_dvd : 4 ∣ n := by
    have h1 : (n : ℤ) % 4 = 0 := by omega
    exact_mod_cast Int.dvd_of_emod_eq_zero h1
  refine ⟨h4_dvd, ?_⟩
  intro hn8
  subst hn8
  change IsH8Lattice N B
  -- Construct u₀ = (1/2) • ∑ e'_i ∈ latSet B by adjusting signs of e_i!
  -- First, for any y : Fin 8 → ℤ, (∑ y_i • e_i) ∈ latSet B ↔ Even (∑ y_i)!
  have hint_iff : ∀ y : Fin 8 → ℤ, (∑ i : Fin 8, (y i : ℚ) • e i) ∈ latSet B ↔ Even (∑ i : Fin 8, y i) := by
    intro y
    have hyK : (∑ i : Fin 8, (y i : ℚ) • e i) ∈ latSet BK := (hBK_eq _).mpr ⟨y, rfl⟩
    rw [(hK_x _ hyK).2]
    have hdot : (∑ i : Fin 8, (y i : ℚ) • e i) ⬝ᵥ x = (∑ i : Fin 8, (y i * a i : ℤ) : ℚ) / 2 := by
      rw [sum_dotProduct]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_dotProduct, smul_eq_mul]
      have hi := ha i
      have hmul : (y i : ℚ) * (e i ⬝ᵥ x) = (y i : ℚ) * (a i : ℚ) / 2 := by linarith [mul_comm (y i : ℚ) (a i : ℚ), congrArg (fun t => (y i : ℚ) * t) hi]
      exact hmul
    rw [hdot]
    constructor
    · rintro ⟨q, hq⟩
      have h2q : (∑ i : Fin 8, y i * a i) = 2 * q := by
        have hq' : ((∑ i : Fin 8, y i * a i : ℤ) : ℚ) / 2 = (q : ℚ) := by simpa using hq
        have : ((∑ i : Fin 8, y i * a i : ℤ) : ℚ) = (2 * q : ℚ) := by linarith
        exact_mod_cast this
      have hdvd2 : (2 : ℤ) ∣ (∑ i : Fin 8, y i * a i) - (∑ i : Fin 8, y i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun i _ => ?_
        rcases ha_odd i with ⟨m, hm⟩
        refine ⟨y i * m, ?_⟩; rw [hm]; ring
      rw [h2q] at hdvd2
      rcases hdvd2 with ⟨t, ht⟩
      refine ⟨q - t, ?_⟩; omega
    · rintro ⟨q, hq⟩
      have hdvd2 : (2 : ℤ) ∣ (∑ i : Fin 8, y i * a i) - (∑ i : Fin 8, y i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun i _ => ?_
        rcases ha_odd i with ⟨m, hm⟩
        refine ⟨y i * m, ?_⟩; rw [hm]; ring
      rcases hdvd2 with ⟨t, ht⟩
      refine ⟨q + t, ?_⟩
      have hsum : (∑ i : Fin 8, y i * a i) = 2 * (q + t) := by omega
      have hsumQ : ((∑ i : Fin 8, y i * a i : ℤ) : ℚ) = (2 : ℚ) * ((q + t : ℤ) : ℚ) := by
        exact_mod_cast hsum
      have hdiv : ((∑ i : Fin 8, y i * a i : ℤ) : ℚ) / 2 = ((q + t : ℤ) : ℚ) := by linarith
      simpa using hdiv
  -- Choose k : Fin 8 → ℤ so a i - 2 * k i ∈ {-1, 1} and Even (∑ k i)!
  let k0 : Fin 8 → ℤ := fun i => (a i - 1) / 2
  have hk0 : ∀ i, a i = 2 * k0 i + 1 := fun i => by
    rcases ha_odd i with ⟨m, hm⟩
    have : k0 i = m := by simp [k0, hm]
    omega
  let k : Fin 8 → ℤ := fun i =>
    if Even (∑ j : Fin 8, k0 j) then k0 i else if i = 0 then k0 0 + 1 else k0 i
  have hk_even : Even (∑ i : Fin 8, k i) := by
    by_cases hev : Even (∑ j : Fin 8, k0 j)
    · simpa [k, hev] using hev
    · have hsum : (∑ i : Fin 8, k i) = (∑ i : Fin 8, k0 i) + 1 := by
        have : ∀ i : Fin 8, k i = k0 i + if i = 0 then 1 else 0 := fun i => by
          by_cases hi : i = 0 <;> simp [k, hev, hi]
        simp_rw [this]; simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum]
      rw [Int.not_even_iff_odd] at hev
      rcases hev with ⟨m, hm⟩
      exact ⟨m + 1, by omega⟩
  let sgn : Fin 8 → ℤ := fun i => a i - 2 * k i
  have hsgn_pm : ∀ i, sgn i = 1 ∨ sgn i = -1 := by
    intro i
    by_cases hev : Even (∑ j : Fin 8, k0 j)
    · left; simp [sgn, k, hev, hk0 i]
    · by_cases hi : i = 0
      · subst hi; right; simp [sgn, k, hev, hk0 0]; ring
      · left; simp [sgn, k, hev, hi, hk0 i]
  let e' : Fin 8 → Fin N → ℚ := fun i => (sgn i : ℚ) • e i
  have he'_orth : ∀ i j, e' i ⬝ᵥ e' j = if i = j then 1 else 0 := by
    intro i j
    simp only [e', smul_dotProduct, dotProduct_smul, smul_eq_mul, he_orth i j]
    by_cases hij : i = j
    · subst hij; rcases hsgn_pm i with h | h <;> simp [h]
    · simp [hij]
  have hu0_mem : (∑ i : Fin 8, ((1 : ℚ) / 2) • e' i) ∈ latSet B := by
    have hdiff : (∑ i : Fin 8, ((1 : ℚ) / 2) • e' i) = x - ∑ i : Fin 8, (k i : ℚ) • e i := by
      rw [hx_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [e', sgn, smul_smul, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      rw [← sub_smul]; congr 1; ring
    rw [hdiff]
    exact mem_latSet_sub hx_mem ((hint_iff k).mpr hk_even)
  have hint_iff' : ∀ y : Fin 8 → ℤ,
      (∑ i : Fin 8, (y i : ℚ) • e' i) ∈ latSet B ↔ Even (∑ i : Fin 8, y i) := by
    intro y
    have hrew : (∑ i : Fin 8, (y i : ℚ) • e' i) = ∑ i : Fin 8, ((y i * sgn i : ℤ) : ℚ) • e i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [e', smul_smul]
    rw [hrew, hint_iff]
    have hpar : (2 : ℤ) ∣ (∑ i : Fin 8, y i * sgn i) - (∑ i : Fin 8, y i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun i _ => ?_
      rcases hsgn_pm i with h | h <;> rw [h]
      · simp
      · exact ⟨-y i, by ring⟩
    rcases hpar with ⟨t, ht⟩
    constructor <;> rintro ⟨q, hq⟩
    · exact ⟨q - t, by omega⟩
    · exact ⟨q + t, by omega⟩
  refine ⟨e', he'_orth, ?_⟩
  intro w
  constructor
  · intro hw
    have hw_exp : w = ∑ i : Fin 8, (w ⬝ᵥ e' i) • e' i := by
      conv_lhs => rw [hspan_e w hw]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [e', dotProduct_smul, smul_smul, smul_eq_mul]
      rcases hsgn_pm i with h | h <;> simp [h]
    -- Since 2 • e' i ∈ latSet B, 2 * (w ⬝ᵥ e' i) ∈ ℤ!
    have h2e'_mem : ∀ i : Fin 8, (2 : ℚ) • e' i ∈ latSet B := fun i => by
      have h1 : (2 : ℚ) • e' i = ∑ j : Fin 8, (((if j = i then (2 : ℤ) else 0 : ℤ) : ℚ)) • e' j := by
        have ht : ∀ j : Fin 8, (((if j = i then (2 : ℤ) else 0 : ℤ) : ℚ)) • e' j =
            if j = i then (2 : ℚ) • e' i else 0 := fun j => by by_cases hj : j = i <;> simp [hj]
        simp_rw [ht]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [h1, hint_iff']
      simp [Finset.sum_ite_eq']
    have hb_ex : ∀ i : Fin 8, ∃ b : ℤ, (2 : ℚ) * (w ⬝ᵥ e' i) = b := by
      intro i
      obtain ⟨b, hb⟩ := unimodular_dot_int hU hw (h2e'_mem i)
      refine ⟨b, ?_⟩
      simpa [dotProduct_smul, smul_eq_mul] using hb
    choose b hb using hb_ex
    -- All b i have the same parity because e' i + e' j ∈ latSet B!
    have hpar_all : ∀ i j : Fin 8, Even (b i - b j) := by
      intro i j
      have hij_mem : e' i + e' j ∈ latSet B := by
        by_cases hij : i = j
        · subst hij; simpa [two_smul] using h2e'_mem i
        · have hsum : e' i + e' j = ∑ l : Fin 8,
              (((if l = i then (1 : ℤ) else if l = j then 1 else 0 : ℤ) : ℚ)) • e' l := by
            have ht : ∀ l : Fin 8, (((if l = i then (1 : ℤ) else if l = j then 1 else 0 : ℤ) : ℚ)) • e' l =
                (if l = i then e' i else 0) + (if l = j then e' j else 0) := by
              intro l
              by_cases hli : l = i
              · rw [hli]; simp [hij]
              · by_cases hlj : l = j
                · rw [hlj]; simp [Ne.symm hij]
                · simp [hli, hlj]
            simp_rw [ht]; simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hsum, hint_iff']
          have hs : (∑ l : Fin 8, (if l = i then (1 : ℤ) else if l = j then 1 else 0)) = 2 := by
            have ht : ∀ l : Fin 8, (if l = i then (1 : ℤ) else if l = j then 1 else 0) =
                (if l = i then (1 : ℤ) else 0) + (if l = j then 1 else 0) := by
              intro l
              by_cases hli : l = i
              · rw [hli]; simp [hij]
              · by_cases hlj : l = j
                · rw [hlj]; simp [Ne.symm hij]
                · simp [hli, hlj]
            simp_rw [ht]; simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num
          rw [hs]; exact ⟨1, rfl⟩
      obtain ⟨d, hd⟩ := unimodular_dot_int hU hw hij_mem
      have h1 : (b i + b j : ℚ) = (2 : ℚ) * (d : ℚ) := by
        rw [dotProduct_add] at hd; linarith [hb i, hb j]
      have h2 : b i + b j = 2 * d := by exact_mod_cast h1
      exact ⟨d - b j, by omega⟩
    by_cases hb0 : Even (b 0)
    · left
      have hbev : ∀ i, Even (b i) := fun i => by
        rcases hb0 with ⟨m0, hm0⟩; rcases hpar_all i 0 with ⟨m, hm⟩; exact ⟨m0 + m, by omega⟩
      choose y hy using hbev
      have hw_y : w = ∑ i : Fin 8, (y i : ℚ) • e' i := by
        rw [hw_exp]; refine Finset.sum_congr rfl fun i _ => ?_
        congr 1; have hi := hb i; have hyi : (b i : ℚ) = (2 : ℚ) * (y i : ℚ) := by rw [hy i]; push_cast; ring
        linarith
      exact ⟨y, (hint_iff' y).mp (hw_y ▸ hw), hw_y⟩
    · right
      rw [Int.not_even_iff_odd] at hb0
      have hbodd : ∀ i, Odd (b i) := fun i => by
        rcases hb0 with ⟨m0, hm0⟩; rcases hpar_all i 0 with ⟨m, hm⟩; exact ⟨m0 + m, by omega⟩
      choose y hy using hbodd
      have hw_y : w = ∑ i : Fin 8, ((y i : ℚ) + (1 : ℚ) / 2) • e' i := by
        rw [hw_exp]; refine Finset.sum_congr rfl fun i _ => ?_
        congr 1; have hi := hb i; have hyi : (b i : ℚ) = (2 : ℚ) * (y i : ℚ) + 1 := by rw [hy i]; push_cast; ring
        linarith
      have hsub : w - (∑ i : Fin 8, ((1 : ℚ) / 2) • e' i) = ∑ i : Fin 8, (y i : ℚ) • e' i := by
        rw [hw_y, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sub_smul]; congr 1; ring
      have hy_ev : Even (∑ i : Fin 8, y i) :=
        (hint_iff' y).mp (hsub ▸ mem_latSet_sub hw hu0_mem)
      exact ⟨y, hy_ev, hw_y⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact (hint_iff' y).mpr hy
    · have hsum : (∑ i : Fin 8, ((y i : ℚ) + (1 : ℚ) / 2) • e' i) =
          (∑ i : Fin 8, (y i : ℚ) • e' i) + (∑ i : Fin 8, ((1 : ℚ) / 2) • e' i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => add_smul ..
      rw [hsum]
      exact mem_latSet_add ((hint_iff' y).mpr hy) hu0_mem

private lemma unimodular_le_5 :
    ∀ n : ℕ, n ≤ 5 → ∀ {N : ℕ} (B : Matrix (Fin n) (Fin N) ℚ),
      IsUnimodular n N B → HasOrthBasis n N B := by
  intro n
  induction n with
  | zero =>
    intro _ N B _
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro hm N B hU
    obtain ⟨v, hv_mem, hv_ne, _, hv_bd⟩ := hermite_bound_primitive B (by rw [hU.2]; norm_num)
    rw [hU.2, mul_one] at hv_bd
    obtain ⟨d, hd⟩ := unimodular_dot_int hU hv_mem hv_mem
    have hv_pos : 0 < v ⬝ᵥ v := dot_self_pos hv_ne
    have hd_pos : 0 < d := by rw [hd] at hv_pos; exact_mod_cast hv_pos
    have hm4 : m ≤ 4 := by omega
    have hpow_lt : ((4 : ℚ) / 3) ^ ((m + 1) * m / 2) < (2 : ℚ) ^ (m + 1) := by
      interval_cases m <;> norm_num
    have hv_lt2 : v ⬝ᵥ v < 2 := by
      by_contra hge
      push_neg at hge
      have h1 : (2 : ℚ) ^ (m + 1) ≤ (v ⬝ᵥ v) ^ (m + 1) := pow_le_pow_left₀ (by norm_num) hge _
      linarith
    have hd1 : d = 1 := by
      have : (d : ℚ) < 2 := by rwa [← hd]
      have hd_lt2 : d < 2 := by exact_mod_cast this
      omega
    have hv_norm : v ⬝ᵥ v = 1 := by rw [hd, hd1]; simp
    exact unimodular_hasOrthBasis_of_unit hU hv_mem hv_norm (fun B' hU' => ih (by omega) B' hU')

private lemma no_unit_pair_norm2_step {n N : ℕ} {B : Matrix (Fin (n + 2)) (Fin N) ℚ}
    (hU : IsUnimodular (n + 2) N B)
    (hno1 : ∀ w ∈ latSet B, w ≠ 0 → 2 ≤ w ⬝ᵥ w)
    (hrec : ∀ B' : Matrix (Fin n) (Fin N) ℚ, IsUnimodular n N B' → HasOrthBasis n N B')
    {v w : Fin N → ℚ} (hv_mem : v ∈ latSet B) (hw_mem : w ∈ latSet B)
    (hv2 : v ⬝ᵥ v = 2) (hw2 : w ⬝ᵥ w = 2) (hvw : v ⬝ᵥ w = 0) :
    4 ∣ (n + 2) ∧ ∀ (hn : n + 2 = 8), IsH8Lattice N (B.submatrix (Fin.cast hn.symm) id) := by
  let t : Fin N → ℚ := v + w
  have ht_mem : t ∈ latSet B := mem_latSet_add hv_mem hw_mem
  have ht_norm : t ⬝ᵥ t = 4 := by
    simp only [t, add_dotProduct, dotProduct_add, hv2, hw2, hvw, dotProduct_comm w v]; norm_num
  have ht_not2 : ¬ ∃ u ∈ latSet B, t = (2 : ℚ) • u := by
    rintro ⟨u, hu_mem, htu⟩
    have hu_norm : u ⬝ᵥ u = 1 := by
      have h1 : t ⬝ᵥ t = 4 * (u ⬝ᵥ u) := by
        rw [htu, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
      linarith
    have hu_ne : u ≠ 0 := by intro h0; rw [h0] at hu_norm; norm_num at hu_norm
    linarith [hno1 u hu_mem hu_ne]
  obtain ⟨BK, x, hUK, hx_mem, hBK_iff, hK_x⟩ :=
    neighbor_of_unimodular hU Nat.prime_two ht_mem ht_not2 ⟨1, by rw [ht_norm]; norm_num⟩
  let e1 : Fin N → ℚ := (1 / (2 : ℚ)) • t
  let e2 : Fin N → ℚ := v - e1
  have he1_mem : e1 ∈ latSet BK := (hBK_iff e1).mpr ⟨0, mem_latSet_zero B, ⟨0, by simp⟩, 1, by simp [e1]⟩
  have hv_in_K : v ∈ latSet BK := (hBK_iff v).mpr ⟨v, hv_mem, ⟨1, by
    simp [t, dotProduct_add, hv2, hvw]⟩, 0, by simp⟩
  have he2_mem : e2 ∈ latSet BK := mem_latSet_sub hv_in_K he1_mem
  have he1_norm : e1 ⬝ᵥ e1 = 1 := by
    simp [e1, smul_dotProduct, dotProduct_smul, ht_norm]; norm_num
  have he1_e2 : e2 ⬝ᵥ e1 = 0 := by
    simp only [e2, e1, t, sub_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_add,
      add_dotProduct, hv2, hw2, hvw, dotProduct_comm w v, smul_eq_mul]
    norm_num
  have he2_norm : e2 ⬝ᵥ e2 = 1 := by
    simp only [e2, e1, t, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      dotProduct_add, add_dotProduct, hv2, hw2, hvw, dotProduct_comm w v, smul_eq_mul]
    norm_num
  -- Split off e1, then e2 ∈ latSet B1, then call hrec on rank n!
  have hK_orth : HasOrthBasis (n + 2) N BK := by
    obtain ⟨B1, hU1, hB1_orth, hB1_sub, hB1_iff⟩ := unimodular_split_unit hUK he1_mem he1_norm
    have he2_in_B1 : e2 ∈ latSet B1 := by
      rcases (hB1_iff e2).mp he2_mem with ⟨a, v1, hv1, he2_eq⟩
      have hv1_orth : v1 ⬝ᵥ e1 = 0 := by
        rcases hv1 with ⟨z, rfl⟩
        simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        have : (∑ k : Fin N, (z j : ℚ) * B1 j k * e1 k) = (z j : ℚ) * (B1 j ⬝ᵥ e1) := by
          simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [this, hB1_orth j, mul_zero]
      have ha0 : a = 0 := by
        have hdot := congrArg (· ⬝ᵥ e1) he2_eq
        simp only [he1_e2, add_dotProduct, smul_dotProduct, smul_eq_mul, he1_norm, hv1_orth,
          mul_one, add_zero] at hdot
        exact_mod_cast hdot.symm
      rw [he2_eq, ha0]; simpa using hv1
    obtain ⟨e', he'_mem, he'_orth⟩ := unimodular_hasOrthBasis_of_unit hU1 he2_in_B1 he2_norm hrec
    have he'_e1 : ∀ i, e' i ⬝ᵥ e1 = 0 := by
      intro i
      rcases he'_mem i with ⟨z, hz⟩
      rw [hz]
      simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : (∑ k : Fin N, (z j : ℚ) * B1 j k * e1 k) = (z j : ℚ) * (B1 j ⬝ᵥ e1) := by
        simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, hB1_orth j, mul_zero]
    refine ⟨Fin.cases e1 e', fun i => Fin.cases he1_mem (fun j => hB1_sub _ (he'_mem j)) i, ?_⟩
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp [he1_norm]
      · simp [dotProduct_comm e1 (e' j'), he'_e1 j', (Fin.succ_ne_zero j').symm]
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp [he'_e1 i']
      · simpa [Fin.succ_inj] using he'_orth i' j'
  exact no_unit_neighbor2_analysis hU hUK hno1 hx_mem hK_x hK_orth

private lemma unimodular_no_unit_exists_norm2_pair {m N : ℕ} {B : Matrix (Fin (m + 1)) (Fin N) ℚ}
    (hU : IsUnimodular (m + 1) N B)
    (hno1 : ∀ w ∈ latSet B, w ≠ 0 → 2 ≤ w ⬝ᵥ w)
    (hbd1 : ((4 : ℚ) / 3) ^ ((m + 1) * m / 2) < (3 : ℚ) ^ (m + 1))
    (hbd2 : ((4 : ℚ) / 3) ^ (m * (m - 1) / 2) * 2 < (3 : ℚ) ^ m)
    (hm : 1 ≤ m) :
    ∃ v w : Fin N → ℚ, v ∈ latSet B ∧ w ∈ latSet B ∧
      v ⬝ᵥ v = 2 ∧ w ⬝ᵥ w = 2 ∧ v ⬝ᵥ w = 0 := by
  obtain ⟨v, hv_mem, hv_ne, hv_prim, hv_bd⟩ := hermite_bound_primitive B (by rw [hU.2]; norm_num)
  rw [hU.2, mul_one] at hv_bd
  obtain ⟨dv, hdv⟩ := unimodular_dot_int hU hv_mem hv_mem
  have hv_ge2 := hno1 v hv_mem hv_ne
  have hv_lt3 : v ⬝ᵥ v < 3 := by
    by_contra hge; push_neg at hge
    have h1 : (3 : ℚ) ^ (m + 1) ≤ (v ⬝ᵥ v) ^ (m + 1) := pow_le_pow_left₀ (by norm_num) hge _
    linarith
  have hv2 : v ⬝ᵥ v = 2 := by
    have h1 : (2 : ℚ) ≤ (dv : ℚ) := by rwa [← hdv]
    have h2 : (dv : ℚ) < 3 := by rwa [← hdv]
    have h1Z : 2 ≤ dv := by exact_mod_cast h1
    have h2Z : dv < 3 := by exact_mod_cast h2
    have hdv2 : dv = 2 := by omega
    rw [hdv, hdv2]; norm_num
  obtain ⟨B', hB'_mem, hB'_orth, hB'_int, hB'_pos, hB'_det⟩ :=
    lat_orth_perp_basis B hU.1 (by rw [hU.2]; norm_num) hv_mem (by norm_num : 0 < 2) (by simpa using hv2) hv_prim
  rw [hU.2, mul_one] at hB'_det
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨w, hw_mem', hw_ne, _, hw_bd⟩ := hermite_bound_primitive B' hB'_pos
  have hw_mem : w ∈ latSet B := by
    rcases hw_mem' with ⟨z, rfl⟩
    have hsum : ∀ s : Finset (Fin (m' + 1)), (fun k => ∑ i ∈ s, (z i : ℚ) * B' i k) ∈ latSet B := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => exact mem_latSet_zero B
      | @insert a s ha ih =>
        have : (fun k => ∑ i ∈ insert a s, (z i : ℚ) * B' i k) =
            (z a : ℚ) • B' a + (fun k => ∑ i ∈ s, (z i : ℚ) * B' i k) := by
          ext k; simp [Finset.sum_insert ha]
        rw [this]; exact mem_latSet_add (mem_latSet_zsmul (z a) (hB'_mem a)) ih
    exact hsum Finset.univ
  have hvw : v ⬝ᵥ w = 0 := by
    rcases hw_mem' with ⟨z, rfl⟩
    rw [dotProduct_comm]
    simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : (∑ k : Fin N, (z i : ℚ) * B' i k * v k) = (z i : ℚ) * (B' i ⬝ᵥ v) := by
      simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [this, hB'_orth i, mul_zero]
  obtain ⟨dw, hdw⟩ := unimodular_dot_int hU hw_mem hw_mem
  have hw_ge2 := hno1 w hw_mem hw_ne
  have hw_lt3 : w ⬝ᵥ w < 3 := by
    by_contra hge; push_neg at hge
    have h1 : (3 : ℚ) ^ (m' + 1) ≤ (w ⬝ᵥ w) ^ (m' + 1) := pow_le_pow_left₀ (by norm_num) hge _
    have hpow_nn : (0 : ℚ) ≤ ((4 : ℚ) / 3) ^ ((m' + 1) * m' / 2) := by positivity
    have h2 : ((4 : ℚ) / 3) ^ ((m' + 1) * m' / 2) * (B' * B'ᵀ).det ≤
        ((4 : ℚ) / 3) ^ ((m' + 1) * m' / 2) * 2 :=
      mul_le_mul_of_nonneg_left (by simpa using hB'_det) hpow_nn
    dsimp only [Nat.succ_eq_add_one] at hbd2; simp only [Nat.add_sub_cancel] at hbd2; linarith [hbd2, hw_bd, h1, h2]
  have hw2 : w ⬝ᵥ w = 2 := by
    have h1 : (2 : ℚ) ≤ (dw : ℚ) := by rwa [← hdw]
    have h2 : (dw : ℚ) < 3 := by rwa [← hdw]
    have h1Z : 2 ≤ dw := by exact_mod_cast h1
    have h2Z : dw < 3 := by exact_mod_cast h2
    have hdw2 : dw = 2 := by omega
    rw [hdw, hdw2]; norm_num
  exact ⟨v, w, hv_mem, hw_mem, hv2, hw2, hvw⟩

private lemma unimodular_no_unit_or_exists_unit {n N : ℕ} {B : Matrix (Fin n) (Fin N) ℚ}
    (hU : IsUnimodular n N B) :
    (∃ u ∈ latSet B, u ⬝ᵥ u = 1) ∨ (∀ w ∈ latSet B, w ≠ 0 → 2 ≤ w ⬝ᵥ w) := by
  by_cases h : ∃ u ∈ latSet B, u ⬝ᵥ u = 1
  · exact Or.inl h
  · right
    intro w hw hne
    obtain ⟨d, hd⟩ := unimodular_dot_int hU hw hw
    have hpos : 0 < w ⬝ᵥ w := dot_self_pos hne
    have hd_pos : 0 < d := by rw [hd] at hpos; exact_mod_cast hpos
    have hd_ne1 : d ≠ 1 := fun h1 => h ⟨w, hw, by rw [hd, h1]; simp⟩
    have hd_ge2 : (2 : ℤ) ≤ d := by omega
    rw [hd]; exact_mod_cast hd_ge2

private lemma unimodular_rank_6 {N : ℕ} (B : Matrix (Fin 6) (Fin N) ℚ)
    (hU : IsUnimodular 6 N B) : HasOrthBasis 6 N B := by
  rcases unimodular_no_unit_or_exists_unit hU with ⟨u, hu, hu1⟩ | hno1
  · exact unimodular_hasOrthBasis_of_unit hU hu hu1 (fun B' hU' => unimodular_le_5 5 (le_refl 5) B' hU')
  · obtain ⟨v, w, hv, hw, hv2, hw2, hvw⟩ :=
      unimodular_no_unit_exists_norm2_pair hU hno1 (by norm_num) (by norm_num) (by omega)
    have h4 := (no_unit_pair_norm2_step hU hno1
      (fun B' hU' => unimodular_le_5 4 (by omega) B' hU') hv hw hv2 hw2 hvw).1
    omega

private lemma unimodular_rank_7 {N : ℕ} (B : Matrix (Fin 7) (Fin N) ℚ)
    (hU : IsUnimodular 7 N B) : HasOrthBasis 7 N B := by
  rcases unimodular_no_unit_or_exists_unit hU with ⟨u, hu, hu1⟩ | hno1
  · exact unimodular_hasOrthBasis_of_unit hU hu hu1 (fun B' hU' => unimodular_rank_6 B' hU')
  · obtain ⟨v, w, hv, hw, hv2, hw2, hvw⟩ :=
      unimodular_no_unit_exists_norm2_pair hU hno1 (by norm_num) (by norm_num) (by omega)
    have h4 := (no_unit_pair_norm2_step hU hno1
      (fun B' hU' => unimodular_le_5 5 (le_refl 5) B' hU') hv hw hv2 hw2 hvw).1
    omega

private lemma unimodular_rank_8 {N : ℕ} (B : Matrix (Fin 8) (Fin N) ℚ)
    (hU : IsUnimodular 8 N B) : HasOrthBasis 8 N B ∨ IsH8Lattice N B := by
  rcases unimodular_no_unit_or_exists_unit hU with ⟨u, hu, hu1⟩ | hno1
  · exact Or.inl (unimodular_hasOrthBasis_of_unit hU hu hu1 (fun B' hU' => unimodular_rank_7 B' hU'))
  · obtain ⟨v, w, hv, hw, hv2, hw2, hvw⟩ :=
      unimodular_no_unit_exists_norm2_pair hU hno1 (by norm_num) (by norm_num) (by omega)
    exact Or.inr ((no_unit_pair_norm2_step hU hno1
      (fun B' hU' => unimodular_rank_6 B' hU') hv hw hv2 hw2 hvw).2 rfl)

private lemma H8_coset_rep {N : ℕ} {B : Matrix (Fin 8) (Fin N) ℚ}
    (hH8 : IsH8Lattice N B) {v : Fin N → ℚ} (hv : v ∈ latSet B)
    (hv_not2 : ¬ ∃ u ∈ latSet B, v = (2 : ℚ) • u) :
    ∃ u ∈ latSet B, (v + (2 : ℚ) • u) ⬝ᵥ (v + (2 : ℚ) • u) = 2 ∨
      (v + (2 : ℚ) • u) ⬝ᵥ (v + (2 : ℚ) • u) = 4 := by
  obtain ⟨e, he_orth, hB_iff⟩ := hH8
  have h2u_mem : ∀ w : Fin N → ℚ, w ∈ latSet B → (2 : ℚ) • w ∈ latSet B :=
    fun w hw => mem_latSet_zsmul 2 hw
  -- Helper: v - t ∈ 2 • latSet B gives u = -w with v + 2 • u = t
  have of_rep : ∀ t : Fin N → ℚ, (∃ w ∈ latSet B, v - t = (2 : ℚ) • w) →
      (t ⬝ᵥ t = 2 ∨ t ⬝ᵥ t = 4) →
      ∃ u ∈ latSet B, (v + (2 : ℚ) • u) ⬝ᵥ (v + (2 : ℚ) • u) = 2 ∨
        (v + (2 : ℚ) • u) ⬝ᵥ (v + (2 : ℚ) • u) = 4 := by
    rintro t ⟨w, hw, hvt⟩ ht
    refine ⟨-w, mem_latSet_neg hw, ?_⟩
    have heq : v + (2 : ℚ) • (-w) = t := by
      ext k; have hk := congrFun hvt k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        Pi.neg_apply, smul_eq_mul] at hk ⊢; linarith
    rwa [heq]
  have h2u0 : (∑ i : Fin 8, (1 : ℚ) • e i) = (2 : ℚ) • (∑ i : Fin 8, ((1 : ℚ) / 2) • e i) := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]; norm_num
  have hu0_mem : (∑ i : Fin 8, ((1 : ℚ) / 2) • e i) ∈ latSet B :=
    (hB_iff _).mpr (Or.inr ⟨0, ⟨0, rfl⟩, by simp⟩)
  -- Helper for Case 1 (integer coordinates y with Even (∑ y))
  have handle_int : ∀ y : Fin 8 → ℤ, Even (∑ i : Fin 8, y i) →
      v = ∑ i : Fin 8, (y i : ℚ) • e i →
      (Finset.univ.filter (fun i : Fin 8 => Odd (y i))).card ≤ 4 →
      ∃ u ∈ latSet B, (v + (2 : ℚ) • u) ⬝ᵥ (v + (2 : ℚ) • u) = 2 ∨
        (v + (2 : ℚ) • u) ⬝ᵥ (v + (2 : ℚ) • u) = 4 := by
    intro y hy_ev hv_eq hcard_le4
    let S := Finset.univ.filter (fun i : Fin 8 => Odd (y i))
    have hS_even : Even S.card := by
      have hpar : (2 : ℤ) ∣ (∑ i : Fin 8, y i) - (S.card : ℤ) := by
        have hSc : (S.card : ℤ) = ∑ i : Fin 8, (if Odd (y i) then (1 : ℤ) else 0) := by
          simp [S, Finset.sum_boole]
        rw [hSc, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun i _ => ?_
        by_cases hi : Odd (y i)
        · rw [if_pos hi]; rcases hi with ⟨m, hm⟩; exact ⟨m, by omega⟩
        · rw [if_neg hi]; rw [Int.not_odd_iff_even] at hi; rcases hi with ⟨m, hm⟩; exact ⟨m, by omega⟩
      rcases hy_ev with ⟨q, hq⟩
      rcases hpar with ⟨t, ht⟩
      have h2 : (S.card : ℤ) = 2 * (q - t) := by omega
      exact ⟨(q - t).toNat, by omega⟩
    have hSle4 : S.card ≤ 4 := hcard_le4
    have hcard_cases : S.card = 0 ∨ S.card = 2 ∨ S.card = 4 := by
      rcases hS_even with ⟨m, hm⟩; omega
    rcases hcard_cases with h0 | h2 | h4
    · -- All y i are even! Write y i = 2 * z i; since v ∉ 2 L, ∑ z i must be odd!
      have hall_ev : ∀ i : Fin 8, Even (y i) := fun i => by
        by_contra ho; rw [Int.not_even_iff_odd] at ho
        have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ho⟩
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      choose z hz using hall_ev
      have hz_odd : Odd (∑ i : Fin 8, z i) := by
        by_contra hev; rw [Int.not_odd_iff_even] at hev
        apply hv_not2
        refine ⟨∑ i : Fin 8, (z i : ℚ) • e i, (hB_iff _).mpr (Or.inl ⟨z, hev, rfl⟩), ?_⟩
        rw [hv_eq, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [hz i, smul_smul]; congr 1; push_cast; ring
      -- Take t = 2 • e 0 (norm 4)!
      apply of_rep ((2 : ℚ) • e 0)
      · let z' : Fin 8 → ℤ := fun i => if i = 0 then z 0 - 1 else z i
        have hz'_ev : Even (∑ i : Fin 8, z' i) := by
          have hs : (∑ i : Fin 8, z' i) = (∑ i : Fin 8, z i) - 1 := by
            have : ∀ i : Fin 8, z' i = z i - if i = 0 then 1 else 0 := fun i => by
              by_cases hi : i = 0 <;> simp [z', hi]
            simp_rw [this]; simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hs]; rcases hz_odd with ⟨m, hm⟩; exact ⟨m, by omega⟩
        refine ⟨∑ i : Fin 8, (z' i : ℚ) • e i, (hB_iff _).mpr (Or.inl ⟨z', hz'_ev, rfl⟩), ?_⟩
        rw [hv_eq, Finset.smul_sum]
        have h2e0 : (2 : ℚ) • e 0 = ∑ i : Fin 8, (if i = 0 then (2 : ℚ) else 0) • e i := by
          have : ∀ i : Fin 8, (if i = 0 then (2 : ℚ) else 0) • e i =
              if i = 0 then (2 : ℚ) • e 0 else 0 := fun i => by by_cases hi : i = 0 <;> simp [hi]
          simp_rw [this]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [h2e0, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sub_smul, smul_smul]
        congr 1; by_cases hi : i = 0
        · subst hi; simp [z', hz 0]; push_cast; ring
        · simp [z', hi, hz i]; push_cast; ring
      · right; simp [smul_dotProduct, dotProduct_smul, he_orth 0 0]; norm_num
    · -- S.card = 2 or 4: pick an element i0 ∈ S, set r i = 1 for i ∈ S, 0 else, flip r i0 to -1 if needed!
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨i0, hi0⟩
      let r0 : Fin 8 → ℤ := fun i => if i ∈ S then 1 else 0
      have hdiff_ev : ∀ i : Fin 8, Even (y i - r0 i) := fun i => by
        by_cases hi : i ∈ S
        · have ho : Odd (y i) := (Finset.mem_filter.mp hi).2
          rcases ho with ⟨m, hm⟩; exact ⟨m, by simp [r0, hi]; omega⟩
        · have he : Even (y i) := by
            rw [← Int.not_odd_iff_even]; exact fun ho => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ho⟩)
          rcases he with ⟨m, hm⟩; exact ⟨m, by simp [r0, hi]; omega⟩
      choose q0 hq0 using hdiff_ev
      let r : Fin 8 → ℤ := fun i =>
        if Even (∑ j : Fin 8, q0 j) then r0 i else if i = i0 then -1 else r0 i
      let q : Fin 8 → ℤ := fun i =>
        if Even (∑ j : Fin 8, q0 j) then q0 i else if i = i0 then q0 i0 + 1 else q0 i
      have hq_ev : Even (∑ i : Fin 8, q i) := by
        by_cases hev : Even (∑ j : Fin 8, q0 j)
        · simpa [q, hev] using hev
        · have hs : (∑ i : Fin 8, q i) = (∑ i : Fin 8, q0 i) + 1 := by
            have : ∀ i : Fin 8, q i = q0 i + if i = i0 then 1 else 0 := fun i => by
              by_cases hi : i = i0 <;> simp [q, hev, hi]
            simp_rw [this]; simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hs]; rw [Int.not_even_iff_odd] at hev; rcases hev with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
      have hy_qr : ∀ i : Fin 8, y i - r i = 2 * q i := fun i => by
        by_cases hev : Even (∑ j : Fin 8, q0 j)
        · simp only [r, q, hev, ↓reduceIte]; have := hq0 i; omega
        · by_cases hi : i = i0
          · rw [hi]; simp only [r, q, hev, ↓reduceIte]; have := hq0 i0; simp [r0, hi0] at this; omega
          · simp only [r, q, hev, hi, ↓reduceIte]; have := hq0 i; omega
      let t : Fin N → ℚ := ∑ i : Fin 8, (r i : ℚ) • e i
      apply of_rep t
      · refine ⟨∑ i : Fin 8, (q i : ℚ) • e i, (hB_iff _).mpr (Or.inl ⟨q, hq_ev, rfl⟩), ?_⟩
        rw [hv_eq, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sub_smul, smul_smul]; congr 1
        have := hy_qr i; exact_mod_cast this
      · left
        rw [(orth_basis_expand he_orth (fun i => (r i : ℚ))).2]
        have hsq : ∀ i : Fin 8, (r i : ℚ) ^ 2 = if i ∈ S then 1 else 0 := fun i => by
          by_cases hev : Even (∑ j : Fin 8, q0 j)
          · by_cases hi : i ∈ S <;> simp [r, r0, hev, hi]
          · by_cases hi : i = i0
            · subst hi; simp [r, hev, hi0]
            · by_cases hiS : i ∈ S <;> simp [r, r0, hev, hi, hiS]
        simp_rw [hsq, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, h2]; norm_num
    · -- S.card = 4: exact same construction gives t² = 4!
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨i0, hi0⟩
      let r0 : Fin 8 → ℤ := fun i => if i ∈ S then 1 else 0
      have hdiff_ev : ∀ i : Fin 8, Even (y i - r0 i) := fun i => by
        by_cases hi : i ∈ S
        · have ho : Odd (y i) := (Finset.mem_filter.mp hi).2
          rcases ho with ⟨m, hm⟩; exact ⟨m, by simp [r0, hi]; omega⟩
        · have he : Even (y i) := by
            rw [← Int.not_odd_iff_even]; exact fun ho => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ho⟩)
          rcases he with ⟨m, hm⟩; exact ⟨m, by simp [r0, hi]; omega⟩
      choose q0 hq0 using hdiff_ev
      let r : Fin 8 → ℤ := fun i =>
        if Even (∑ j : Fin 8, q0 j) then r0 i else if i = i0 then -1 else r0 i
      let q : Fin 8 → ℤ := fun i =>
        if Even (∑ j : Fin 8, q0 j) then q0 i else if i = i0 then q0 i0 + 1 else q0 i
      have hq_ev : Even (∑ i : Fin 8, q i) := by
        by_cases hev : Even (∑ j : Fin 8, q0 j)
        · simpa [q, hev] using hev
        · have hs : (∑ i : Fin 8, q i) = (∑ i : Fin 8, q0 i) + 1 := by
            have : ∀ i : Fin 8, q i = q0 i + if i = i0 then 1 else 0 := fun i => by
              by_cases hi : i = i0 <;> simp [q, hev, hi]
            simp_rw [this]; simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hs]; rw [Int.not_even_iff_odd] at hev; rcases hev with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
      have hy_qr : ∀ i : Fin 8, y i - r i = 2 * q i := fun i => by
        by_cases hev : Even (∑ j : Fin 8, q0 j)
        · simp only [r, q, hev, ↓reduceIte]; have := hq0 i; omega
        · by_cases hi : i = i0
          · rw [hi]; simp only [r, q, hev, ↓reduceIte]; have := hq0 i0; simp [r0, hi0] at this; omega
          · simp only [r, q, hev, hi, ↓reduceIte]; have := hq0 i; omega
      let t : Fin N → ℚ := ∑ i : Fin 8, (r i : ℚ) • e i
      apply of_rep t
      · refine ⟨∑ i : Fin 8, (q i : ℚ) • e i, (hB_iff _).mpr (Or.inl ⟨q, hq_ev, rfl⟩), ?_⟩
        rw [hv_eq, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sub_smul, smul_smul]; congr 1
        have := hy_qr i; exact_mod_cast this
      · right
        rw [(orth_basis_expand he_orth (fun i => (r i : ℚ))).2]
        have hsq : ∀ i : Fin 8, (r i : ℚ) ^ 2 = if i ∈ S then 1 else 0 := fun i => by
          by_cases hev : Even (∑ j : Fin 8, q0 j)
          · by_cases hi : i ∈ S <;> simp [r, r0, hev, hi]
          · by_cases hi : i = i0
            · subst hi; simp [r, hev, hi0]
            · by_cases hiS : i ∈ S <;> simp [r, r0, hev, hi, hiS]
        simp_rw [hsq, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, h4]; norm_num
  -- Now split on the two cosets of H_8!
  rcases (hB_iff v).mp hv with ⟨y, hy_ev, hv_eq⟩ | ⟨y, hy_ev, hv_eq⟩
  · by_cases hle4 : (Finset.univ.filter (fun i : Fin 8 => Odd (y i))).card ≤ 4
    · exact handle_int y hy_ev hv_eq hle4
    · -- Subtract 2 • u0 = ∑ 1 • e i to flip odd/even coordinates so card ≤ 4!
      let y' : Fin 8 → ℤ := fun i => y i - 1
      have hy'_ev : Even (∑ i : Fin 8, y' i) := by
        have hs : (∑ i : Fin 8, y' i) = (∑ i : Fin 8, y i) - 8 := by
          simp [y', Finset.sum_sub_distrib]
        rw [hs]; rcases hy_ev with ⟨m, hm⟩; exact ⟨m - 4, by omega⟩
      let v' : Fin N → ℚ := v - (2 : ℚ) • (∑ i : Fin 8, ((1 : ℚ) / 2) • e i)
      have hv'_eq : v' = ∑ i : Fin 8, (y' i : ℚ) • e i := by
        simp only [v', hv_eq, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, ← sub_smul]; congr 1; simp [y']
      have hv'_mem : v' ∈ latSet B := mem_latSet_sub hv (h2u_mem _ hu0_mem)
      have hv'_not2 : ¬ ∃ u ∈ latSet B, v' = (2 : ℚ) • u := by
        rintro ⟨u, hu, h⟩
        apply hv_not2
        refine ⟨u + ∑ i : Fin 8, ((1 : ℚ) / 2) • e i, mem_latSet_add hu hu0_mem, ?_⟩
        rw [smul_add, ← h]; simp [v']
      have hcard'_le4 : (Finset.univ.filter (fun i : Fin 8 => Odd (y' i))).card ≤ 4 := by
        have hcomp : (Finset.univ.filter (fun i : Fin 8 => Odd (y' i))).card +
            (Finset.univ.filter (fun i : Fin 8 => Odd (y i))).card = 8 := by
          have h1 : Finset.univ.filter (fun i : Fin 8 => Odd (y' i)) =
              Finset.univ.filter (fun i : Fin 8 => ¬ Odd (y i)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, y', Int.not_odd_iff_even]
            constructor <;> rintro ⟨m, hm⟩
            · exact ⟨m + 1, by omega⟩
            · exact ⟨m - 1, by omega⟩
          rw [h1, add_comm, Finset.card_filter_add_card_filter_not]; simp
        omega
      -- Apply handle_int-like reduction to v' (or directly reduce via v' = v - 2 u0):
      have hv'_rep : ∃ u' ∈ latSet B, (v' + (2 : ℚ) • u') ⬝ᵥ (v' + (2 : ℚ) • u') = 2 ∨
          (v' + (2 : ℚ) • u') ⬝ᵥ (v' + (2 : ℚ) • u') = 4 := by
        -- Reuse the exact proof on y' by noting handle_int depended on v only via hv_eq and hv_not2!
        -- Wait: handle_int captured v, so just handle y' directly (card ∈ {0, 2, 4}):
        let S := Finset.univ.filter (fun i : Fin 8 => Odd (y' i))
        have hS_even : Even S.card := by
          have hpar : (2 : ℤ) ∣ (∑ i : Fin 8, y' i) - (S.card : ℤ) := by
            have hSc : (S.card : ℤ) = ∑ i : Fin 8, (if Odd (y' i) then (1 : ℤ) else 0) := by
              simp [S, Finset.sum_boole]
            rw [hSc, ← Finset.sum_sub_distrib]
            refine Finset.dvd_sum fun i _ => ?_
            by_cases hi : Odd (y' i)
            · rw [if_pos hi]; rcases hi with ⟨m, hm⟩; exact ⟨m, by omega⟩
            · rw [if_neg hi]; rw [Int.not_odd_iff_even] at hi; rcases hi with ⟨m, hm⟩; exact ⟨m, by omega⟩
          rcases hy'_ev with ⟨q, hq⟩; rcases hpar with ⟨t, ht⟩
          exact ⟨(q - t).toNat, by omega⟩
        have hSle4 : S.card ≤ 4 := hcard'_le4
        have hcard_cases : S.card = 0 ∨ S.card = 2 ∨ S.card = 4 := by
          rcases hS_even with ⟨m, hm⟩; omega
        rcases hcard_cases with h0 | h24
        · have hall_ev : ∀ i : Fin 8, Even (y' i) := fun i => by
            by_contra ho; rw [Int.not_even_iff_odd] at ho
            have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ho⟩⟩
            omega
          choose z hz using hall_ev
          have hz_odd : Odd (∑ i : Fin 8, z i) := by
            by_contra hev; rw [Int.not_odd_iff_even] at hev
            apply hv'_not2
            refine ⟨∑ i : Fin 8, (z i : ℚ) • e i, (hB_iff _).mpr (Or.inl ⟨z, hev, rfl⟩), ?_⟩
            rw [hv'_eq, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [hz i, smul_smul]; congr 1; push_cast; ring
          let z' : Fin 8 → ℤ := fun i => if i = 0 then z 0 - 1 else z i
          have hz'_ev : Even (∑ i : Fin 8, z' i) := by
            have hs : (∑ i : Fin 8, z' i) = (∑ i : Fin 8, z i) - 1 := by
              have : ∀ i : Fin 8, z' i = z i - if i = 0 then 1 else 0 := fun i => by
                by_cases hi : i = 0 <;> simp [z', hi]
              simp_rw [this]; simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rw [hs]; rcases hz_odd with ⟨m, hm⟩; exact ⟨m, by omega⟩
          refine ⟨-(∑ i : Fin 8, (z' i : ℚ) • e i), mem_latSet_neg ((hB_iff _).mpr (Or.inl ⟨z', hz'_ev, rfl⟩)), ?_⟩
          have heq : v' + (2 : ℚ) • (-(∑ i : Fin 8, (z' i : ℚ) • e i)) = (2 : ℚ) • e 0 := by
            rw [hv'_eq, smul_neg, ← sub_eq_add_neg, Finset.smul_sum, ← Finset.sum_sub_distrib]
            have h2e0 : (2 : ℚ) • e 0 = ∑ i : Fin 8, (if i = 0 then (2 : ℚ) else 0) • e i := by
              have : ∀ i : Fin 8, (if i = 0 then (2 : ℚ) else 0) • e i =
                  if i = 0 then (2 : ℚ) • e 0 else 0 := fun i => by by_cases hi : i = 0 <;> simp [hi]
              simp_rw [this]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rw [h2e0]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_smul, ← sub_smul]; congr 1
            by_cases hi : i = 0
            · subst hi; simp [z', hz 0]; push_cast; ring
            · simp [z', hi, hz i]; push_cast; ring
          rw [heq]; right; simp [smul_dotProduct, dotProduct_smul, he_orth 0 0]; norm_num
        · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
          rcases hne with ⟨i0, hi0⟩
          let r0 : Fin 8 → ℤ := fun i => if i ∈ S then 1 else 0
          have hdiff_ev : ∀ i : Fin 8, Even (y' i - r0 i) := fun i => by
            by_cases hi : i ∈ S
            · rcases (Finset.mem_filter.mp hi).2 with ⟨m, hm⟩; exact ⟨m, by simp [r0, hi]; omega⟩
            · have he : Even (y' i) := by
                rw [← Int.not_odd_iff_even]; exact fun ho => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ho⟩)
              rcases he with ⟨m, hm⟩; exact ⟨m, by simp [r0, hi]; omega⟩
          choose q0 hq0 using hdiff_ev
          let r : Fin 8 → ℤ := fun i =>
            if Even (∑ j : Fin 8, q0 j) then r0 i else if i = i0 then -1 else r0 i
          let q : Fin 8 → ℤ := fun i =>
            if Even (∑ j : Fin 8, q0 j) then q0 i else if i = i0 then q0 i0 + 1 else q0 i
          have hq_ev : Even (∑ i : Fin 8, q i) := by
            by_cases hev : Even (∑ j : Fin 8, q0 j)
            · simpa [q, hev] using hev
            · have hs : (∑ i : Fin 8, q i) = (∑ i : Fin 8, q0 i) + 1 := by
                have : ∀ i : Fin 8, q i = q0 i + if i = i0 then 1 else 0 := fun i => by
                  by_cases hi : i = i0 <;> simp [q, hev, hi]
                simp_rw [this]; simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              rw [hs]; rw [Int.not_even_iff_odd] at hev; rcases hev with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
          have hy_qr : ∀ i : Fin 8, y' i - r i = 2 * q i := fun i => by
            by_cases hev : Even (∑ j : Fin 8, q0 j)
            · simp only [r, q, hev, ↓reduceIte]; have := hq0 i; omega
            · by_cases hi : i = i0
              · rw [hi]; simp only [r, q, hev, ↓reduceIte]; have := hq0 i0; simp [r0, hi0] at this; omega
              · simp only [r, q, hev, hi, ↓reduceIte]; have := hq0 i; omega
          refine ⟨-(∑ i : Fin 8, (q i : ℚ) • e i), mem_latSet_neg ((hB_iff _).mpr (Or.inl ⟨q, hq_ev, rfl⟩)), ?_⟩
          have heq : v' + (2 : ℚ) • (-(∑ i : Fin 8, (q i : ℚ) • e i)) = ∑ i : Fin 8, (r i : ℚ) • e i := by
            rw [hv'_eq, smul_neg, ← sub_eq_add_neg, Finset.smul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_smul, ← sub_smul]; congr 1
            have := hy_qr i; exact_mod_cast (by omega : y' i - 2 * q i = r i)
          rw [heq, (orth_basis_expand he_orth (fun i => (r i : ℚ))).2]
          have hsq : ∀ i : Fin 8, (r i : ℚ) ^ 2 = if i ∈ S then 1 else 0 := fun i => by
            by_cases hev : Even (∑ j : Fin 8, q0 j)
            · by_cases hi : i ∈ S <;> simp [r, r0, hev, hi]
            · by_cases hi : i = i0
              · subst hi; simp [r, hev, hi0]
              · by_cases hiS : i ∈ S <;> simp [r, r0, hev, hi, hiS]
          simp_rw [hsq, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
          rcases h24 with h2 | h4
          · left; simp [h2]
          · right; simp [h4]
      rcases hv'_rep with ⟨u', hu', hnorm⟩
      refine ⟨u' - ∑ i : Fin 8, ((1 : ℚ) / 2) • e i, mem_latSet_sub hu' hu0_mem, ?_⟩
      have heq : v + (2 : ℚ) • (u' - ∑ i : Fin 8, ((1 : ℚ) / 2) • e i) = v' + (2 : ℚ) • u' := by
        simp only [v', smul_sub]; abel
      rwa [heq]
  · -- Case 2: half-integer coordinates y i + 1/2!
    let r0 : Fin 8 → ℤ := fun i => if Even (y i) then 0 else -1
    have hdiff_ev : ∀ i : Fin 8, Even (y i - r0 i) := fun i => by
      by_cases he : Even (y i)
      · rcases he with ⟨m, hm⟩; exact ⟨m, by simp [r0, show Even (y i) from ⟨m, hm⟩]; omega⟩
      · rw [Int.not_even_iff_odd] at he; rcases he with ⟨m, hm⟩
        exact ⟨m + 1, by simp [r0, Int.not_even_iff_odd.mpr ⟨m, hm⟩]; omega⟩
    choose q0 hq0 using hdiff_ev
    by_cases hq_ev : Even (∑ i : Fin 8, q0 i)
    · let t : Fin N → ℚ := ∑ i : Fin 8, ((r0 i : ℚ) + (1 : ℚ) / 2) • e i
      apply of_rep t
      · refine ⟨∑ i : Fin 8, (q0 i : ℚ) • e i, (hB_iff _).mpr (Or.inl ⟨q0, hq_ev, rfl⟩), ?_⟩
        rw [hv_eq, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sub_smul, smul_smul]; congr 1
        have := hq0 i
        have hQ : (y i : ℚ) - (r0 i : ℚ) = (2 : ℚ) * (q0 i : ℚ) := by exact_mod_cast (by omega : y i - r0 i = 2 * q0 i)
        linarith
      · left
        rw [(orth_basis_expand he_orth (fun i => (r0 i : ℚ) + (1 : ℚ) / 2)).2]
        have hsq : ∀ i : Fin 8, ((r0 i : ℚ) + (1 : ℚ) / 2) ^ 2 = (1 : ℚ) / 4 := fun i => by
          by_cases he : Even (y i) <;> simp [r0, he] <;> norm_num
        simp_rw [hsq]; norm_num
    · -- Flip coordinate 0: r0 0 = 0 ↦ -2 (so -3/2), r0 0 = -1 ↦ 1 (so 3/2)!
      let δ : ℤ := if Even (y 0) then -2 else 2
      let r : Fin 8 → ℤ := fun i => if i = 0 then r0 0 + δ else r0 i
      let q : Fin 8 → ℤ := fun i => if i = 0 then q0 0 - δ / 2 else q0 i
      have hq'_ev : Even (∑ i : Fin 8, q i) := by
        have hs : (∑ i : Fin 8, q i) = (∑ i : Fin 8, q0 i) - δ / 2 := by
          have : ∀ i : Fin 8, q i = q0 i - if i = 0 then δ / 2 else 0 := fun i => by
            by_cases hi : i = 0 <;> simp [q, hi]
          simp_rw [this]; simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hs]; rw [Int.not_even_iff_odd] at hq_ev; rcases hq_ev with ⟨m, hm⟩
        by_cases h0 : Even (y 0)
        · exact ⟨m + 1, by simp [δ, h0]; omega⟩
        · exact ⟨m, by simp [δ, h0]; omega⟩
      let t : Fin N → ℚ := ∑ i : Fin 8, ((r i : ℚ) + (1 : ℚ) / 2) • e i
      apply of_rep t
      · refine ⟨∑ i : Fin 8, (q i : ℚ) • e i, (hB_iff _).mpr (Or.inl ⟨q, hq'_ev, rfl⟩), ?_⟩
        rw [hv_eq, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sub_smul, smul_smul]; congr 1
        by_cases hi : i = 0
        · subst hi
          have h0 := hq0 0
          by_cases he : Even (y 0)
          · have hQ : (y 0 : ℚ) = (2 : ℚ) * (q0 0 : ℚ) := by simp [r0, he] at h0; exact_mod_cast (by omega : y 0 = 2 * q0 0)
            simp [r, q, r0, δ, he]; linarith
          · have hQ : (y 0 : ℚ) + 1 = (2 : ℚ) * (q0 0 : ℚ) := by simp [r0, he] at h0; exact_mod_cast (by omega : y 0 + 1 = 2 * q0 0)
            simp [r, q, r0, δ, he]; linarith
        · have := hq0 i
          have hQ : (y i : ℚ) - (r0 i : ℚ) = (2 : ℚ) * (q0 i : ℚ) := by exact_mod_cast (by omega : y i - r0 i = 2 * q0 i)
          simp [r, q, hi]; linarith
      · right
        rw [(orth_basis_expand he_orth (fun i => (r i : ℚ) + (1 : ℚ) / 2)).2]
        have hsq : ∀ i : Fin 8, ((r i : ℚ) + (1 : ℚ) / 2) ^ 2 =
            if i = 0 then (9 : ℚ) / 4 else (1 : ℚ) / 4 := fun i => by
          by_cases hi : i = 0
          · subst hi; by_cases he : Even (y 0) <;> simp [r, r0, δ, he] <;> norm_num
          · by_cases he : Even (y i) <;> simp [r, r0, hi, he] <;> norm_num
        simp_rw [hsq]
        rw [Fin.sum_univ_eight]
        simp; norm_num

private lemma unimodular_rank_9_unit {N : ℕ} (B : Matrix (Fin 9) (Fin N) ℚ)
    (hU : IsUnimodular 9 N B) : ∃ u ∈ latSet B, u ⬝ᵥ u = 1 := by
  by_contra hno_unit
  have hno1 : ∀ w ∈ latSet B, w ≠ 0 → 2 ≤ w ⬝ᵥ w :=
    (unimodular_no_unit_or_exists_unit hU).resolve_left hno_unit
  -- Case 1: B has a norm-2 vector → orthogonal norm-2 vector → 2-neighbor splits ℤ^9 → 4 ∣ 9 contradiction!
  by_cases hex2 : ∃ v ∈ latSet B, v ⬝ᵥ v = 2
  · rcases hex2 with ⟨v, hv_mem, hv2⟩
    have hv_prim : ∀ p : ℕ, 1 < p → ∀ z : Fin 9 → ℤ, v = (fun i => (z i : ℚ)) ᵥ* B →
        ¬ ∀ i, (p : ℤ) ∣ z i := by
      intro p hp z hz hdiv
      choose y hy using hdiv
      let u : Fin N → ℚ := (fun i => (y i : ℚ)) ᵥ* B
      have hvu : v = (p : ℚ) • u := by
        rw [hz]; ext k; simp only [u, Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [hy i]; push_cast; ring
      have hu_norm : (p : ℚ) ^ 2 * (u ⬝ᵥ u) = 2 := by
        have := hv2; rw [hvu, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
        linarith
      have hu_ne : u ≠ 0 := by intro h0; rw [h0] at hu_norm; simp at hu_norm
      have hu_ge2 := hno1 u ⟨y, rfl⟩ hu_ne
      have hp2 : (4 : ℚ) ≤ (p : ℚ) ^ 2 := by
        have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
        nlinarith
      nlinarith
    obtain ⟨B', hB'_mem, hB'_orth, _, hB'_pos, hB'_det⟩ :=
      lat_orth_perp_basis B hU.1 (by rw [hU.2]; norm_num) hv_mem (by norm_num : 0 < 2) (by simpa using hv2) hv_prim
    rw [hU.2, mul_one] at hB'_det
    obtain ⟨w, hw_mem', hw_ne, _, hw_bd⟩ := hermite_bound_primitive B' hB'_pos
    have hw_mem : w ∈ latSet B := by
      rcases hw_mem' with ⟨z, rfl⟩
      have hsum : ∀ s : Finset (Fin 8), (fun k => ∑ i ∈ s, (z i : ℚ) * B' i k) ∈ latSet B := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => exact mem_latSet_zero B
        | @insert a s ha ih =>
          have : (fun k => ∑ i ∈ insert a s, (z i : ℚ) * B' i k) =
              (z a : ℚ) • B' a + (fun k => ∑ i ∈ s, (z i : ℚ) * B' i k) := by
            ext k; simp [Finset.sum_insert ha]
          rw [this]; exact mem_latSet_add (mem_latSet_zsmul (z a) (hB'_mem a)) ih
      exact hsum Finset.univ
    have hvw : v ⬝ᵥ w = 0 := by
      rcases hw_mem' with ⟨z, rfl⟩
      rw [dotProduct_comm]; simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ => ?_
      have : (∑ k : Fin N, (z i : ℚ) * B' i k * v k) = (z i : ℚ) * (B' i ⬝ᵥ v) := by
        simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, hB'_orth i, mul_zero]
    obtain ⟨dw, hdw⟩ := unimodular_dot_int hU hw_mem hw_mem
    have hw_ge2 := hno1 w hw_mem hw_ne
    have hw_lt3 : w ⬝ᵥ w < 3 := by
      by_contra hge; push_neg at hge
      have h1 : (3 : ℚ) ^ 8 ≤ (w ⬝ᵥ w) ^ 8 := pow_le_pow_left₀ (by norm_num) hge 8
      have h2 : ((4 : ℚ) / 3) ^ 28 * (B' * B'ᵀ).det ≤ ((4 : ℚ) / 3) ^ 28 * 2 :=
        mul_le_mul_of_nonneg_left (by simpa using hB'_det) (by positivity)
      have hnum : ((4 : ℚ) / 3) ^ 28 * 2 < (3 : ℚ) ^ 8 := by norm_num
      linarith
    have hw2 : w ⬝ᵥ w = 2 := by
      have h1Z : 2 ≤ dw := by exact_mod_cast (show (2 : ℚ) ≤ (dw : ℚ) by rwa [← hdw])
      have h2Z : dw < 3 := by exact_mod_cast (show (dw : ℚ) < 3 by rwa [← hdw])
      rw [hdw, show dw = 2 by omega]; norm_num
    have h4 := (no_unit_pair_norm2_step hU hno1
      (fun B1 hU1 => unimodular_rank_7 B1 hU1) hv_mem hw_mem hv2 hw2 hvw).1
    omega
  · -- Case 2: No norm-1 and no norm-2 vectors! Every nonzero vector has norm ≥ 3!
    have hno2 : ∀ w ∈ latSet B, w ≠ 0 → 3 ≤ w ⬝ᵥ w := by
      intro w hw hne
      obtain ⟨d, hd⟩ := unimodular_dot_int hU hw hw
      have hge2 := hno1 w hw hne
      have hd_ge2 : 2 ≤ d := by exact_mod_cast (show (2 : ℚ) ≤ (d : ℚ) by rwa [← hd])
      have hd_ne2 : d ≠ 2 := fun h2 => hex2 ⟨w, hw, by rw [hd, h2]; norm_num⟩
      have hd_ge3 : (3 : ℤ) ≤ d := by omega
      rw [hd]; exact_mod_cast hd_ge3
    -- Find v ∈ L of norm 3
    obtain ⟨v, hv_mem, hv_ne, hv_prim, hv_bd⟩ := hermite_bound_primitive B (by rw [hU.2]; norm_num)
    rw [hU.2, mul_one] at hv_bd
    have hv3 : v ⬝ᵥ v = 3 := by
      obtain ⟨d, hd⟩ := unimodular_dot_int hU hv_mem hv_mem
      have hge3 := hno2 v hv_mem hv_ne
      have hlt4 : v ⬝ᵥ v < 4 := by
        by_contra hge; push_neg at hge
        have h1 : (4 : ℚ) ^ 9 ≤ (v ⬝ᵥ v) ^ 9 := pow_le_pow_left₀ (by norm_num) hge 9
        have hnum : ((4 : ℚ) / 3) ^ 36 < (4 : ℚ) ^ 9 := by norm_num
        linarith
      have h1Z : 3 ≤ d := by exact_mod_cast (show (3 : ℚ) ≤ (d : ℚ) by rwa [← hd])
      have h2Z : d < 4 := by exact_mod_cast (show (d : ℚ) < 4 by rwa [← hd])
      rw [hd, show d = 3 by omega]; norm_num
    -- Find w ∈ v⊥ ∩ L of norm 3
    obtain ⟨B1, hB1_mem, hB1_orth, hB1_int, hB1_pos, hB1_det⟩ :=
      lat_orth_perp_basis B hU.1 (by rw [hU.2]; norm_num) hv_mem (by norm_num : 0 < 3) (by simpa using hv3) hv_prim
    rw [hU.2, mul_one] at hB1_det
    have hB1_sub : ∀ x, x ∈ latSet B1 → x ∈ latSet B := by
      rintro x ⟨z, rfl⟩
      have hsum : ∀ s : Finset (Fin 8), (fun k => ∑ i ∈ s, (z i : ℚ) * B1 i k) ∈ latSet B := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => exact mem_latSet_zero B
        | @insert a s ha ih =>
          have : (fun k => ∑ i ∈ insert a s, (z i : ℚ) * B1 i k) =
              (z a : ℚ) • B1 a + (fun k => ∑ i ∈ s, (z i : ℚ) * B1 i k) := by
            ext k; simp [Finset.sum_insert ha]
          rw [this]; exact mem_latSet_add (mem_latSet_zsmul (z a) (hB1_mem a)) ih
      exact hsum Finset.univ
    have hB1_dot_v : ∀ x, x ∈ latSet B1 → x ⬝ᵥ v = 0 := by
      rintro x ⟨z, rfl⟩
      simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ => ?_
      have : (∑ k : Fin N, (z i : ℚ) * B1 i k * v k) = (z i : ℚ) * (B1 i ⬝ᵥ v) := by
        simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, hB1_orth i, mul_zero]
    obtain ⟨w, hw_mem1, hw_ne, hw_prim1, hw_bd⟩ := hermite_bound_primitive B1 hB1_pos
    have hw_mem : w ∈ latSet B := hB1_sub w hw_mem1
    have hvw : v ⬝ᵥ w = 0 := by rw [dotProduct_comm]; exact hB1_dot_v w hw_mem1
    have hw3 : w ⬝ᵥ w = 3 := by
      obtain ⟨d, hd⟩ := unimodular_dot_int hU hw_mem hw_mem
      have hge3 := hno2 w hw_mem hw_ne
      have hlt4 : w ⬝ᵥ w < 4 := by
        by_contra hge; push_neg at hge
        have h1 : (4 : ℚ) ^ 8 ≤ (w ⬝ᵥ w) ^ 8 := pow_le_pow_left₀ (by norm_num) hge 8
        have h2 : ((4 : ℚ) / 3) ^ 28 * (B1 * B1ᵀ).det ≤ ((4 : ℚ) / 3) ^ 28 * 3 :=
          mul_le_mul_of_nonneg_left (by simpa using hB1_det) (by positivity)
        have hnum : ((4 : ℚ) / 3) ^ 28 * 3 < (4 : ℚ) ^ 8 := by norm_num
        linarith
      have h1Z : 3 ≤ d := by exact_mod_cast (show (3 : ℚ) ≤ (d : ℚ) by rwa [← hd])
      have h2Z : d < 4 := by exact_mod_cast (show (d : ℚ) < 4 by rwa [← hd])
      rw [hd, show d = 3 by omega]; norm_num
    -- Find u ∈ v⊥ ∩ w⊥ ∩ L of norm 3
    obtain ⟨B2, hB2_mem1, hB2_orth, _, hB2_pos, hB2_det⟩ :=
      lat_orth_perp_basis B1 hB1_int hB1_pos hw_mem1 (by norm_num : 0 < 3) (by simpa using hw3) hw_prim1
    have hB2_sub1 : ∀ x, x ∈ latSet B2 → x ∈ latSet B1 := by
      rintro x ⟨z, rfl⟩
      have hsum : ∀ s : Finset (Fin 7), (fun k => ∑ i ∈ s, (z i : ℚ) * B2 i k) ∈ latSet B1 := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => exact mem_latSet_zero B1
        | @insert a s ha ih =>
          have : (fun k => ∑ i ∈ insert a s, (z i : ℚ) * B2 i k) =
              (z a : ℚ) • B2 a + (fun k => ∑ i ∈ s, (z i : ℚ) * B2 i k) := by
            ext k; simp [Finset.sum_insert ha]
          rw [this]; exact mem_latSet_add (mem_latSet_zsmul (z a) (hB2_mem1 a)) ih
      exact hsum Finset.univ
    obtain ⟨u, hu_mem2, hu_ne, _, hu_bd⟩ := hermite_bound_primitive B2 hB2_pos
    have hu_mem1 : u ∈ latSet B1 := hB2_sub1 u hu_mem2
    have hu_mem : u ∈ latSet B := hB1_sub u hu_mem1
    have hvu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact hB1_dot_v u hu_mem1
    have hwu : w ⬝ᵥ u = 0 := by
      rcases hu_mem2 with ⟨z, rfl⟩
      rw [dotProduct_comm]; simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ => ?_
      have : (∑ k : Fin N, (z i : ℚ) * B2 i k * w k) = (z i : ℚ) * (B2 i ⬝ᵥ w) := by
        simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, hB2_orth i, mul_zero]
    have hu3 : u ⬝ᵥ u = 3 := by
      obtain ⟨d, hd⟩ := unimodular_dot_int hU hu_mem hu_mem
      have hge3 := hno2 u hu_mem hu_ne
      have hlt4 : u ⬝ᵥ u < 4 := by
        by_contra hge; push_neg at hge
        have h1 : (4 : ℚ) ^ 7 ≤ (u ⬝ᵥ u) ^ 7 := pow_le_pow_left₀ (by norm_num) hge 7
        have hdet9 : (B2 * B2ᵀ).det ≤ 9 := by
          have : (B2 * B2ᵀ).det ≤ 3 * (B1 * B1ᵀ).det := by simpa using hB2_det
          have : (B1 * B1ᵀ).det ≤ 3 := by simpa using hB1_det
          linarith
        have h2 : ((4 : ℚ) / 3) ^ 21 * (B2 * B2ᵀ).det ≤ ((4 : ℚ) / 3) ^ 21 * 9 :=
          mul_le_mul_of_nonneg_left hdet9 (by positivity)
        have hnum : ((4 : ℚ) / 3) ^ 21 * 9 < (4 : ℚ) ^ 7 := by norm_num
        linarith
      have h1Z : 3 ≤ d := by exact_mod_cast (show (3 : ℚ) ≤ (d : ℚ) by rwa [← hd])
      have h2Z : d < 4 := by exact_mod_cast (show (d : ℚ) < 4 by rwa [← hd])
      rw [hd, show d = 3 by omega]; norm_num
    -- Form 3-neighbor BK at t = v + w + u (t² = 9), split off unit t / 3 → rank-8 unimodular K'!
    let t : Fin N → ℚ := v + w + u
    have ht_mem : t ∈ latSet B := mem_latSet_add (mem_latSet_add hv_mem hw_mem) hu_mem
    have ht9 : t ⬝ᵥ t = 9 := by
      simp only [t, add_dotProduct, dotProduct_add, hv3, hw3, hu3, hvw, hvu, hwu,
        dotProduct_comm w v, dotProduct_comm u v, dotProduct_comm u w]
      norm_num
    have ht_not3 : ¬ ∃ z ∈ latSet B, t = (3 : ℚ) • z := by
      rintro ⟨z, hz_mem, htz⟩
      have hz1 : z ⬝ᵥ z = 1 := by
        have := ht9; rw [htz, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
        linarith
      exact hno_unit ⟨z, hz_mem, hz1⟩
    obtain ⟨BK, x, hUK, _, hBK_iff, hK_x⟩ :=
      neighbor_of_unimodular hU Nat.prime_three ht_mem ht_not3 ⟨1, by rw [ht9]; norm_num⟩
    let e0 : Fin N → ℚ := (1 / (3 : ℚ)) • t
    have he0_mem : e0 ∈ latSet BK := (hBK_iff e0).mpr ⟨0, mem_latSet_zero B, ⟨0, by simp⟩, 1, by simp [e0]⟩
    have he0_norm : e0 ⬝ᵥ e0 = 1 := by simp [e0, smul_dotProduct, dotProduct_smul, ht9]; norm_num
    obtain ⟨B', hU', _, hB'_sub, _⟩ := unimodular_split_unit hUK he0_mem he0_norm
    -- Whether B' is ℤ^8 or H_8, there exist 8 orthonormal vectors e' with e' i - e' j ∈ latSet B' ⊆ latSet BK!
    have hex_orth4 : ∃ e' : Fin 8 → Fin N → ℚ,
        (∀ i j, e' i ⬝ᵥ e' j = if i = j then 1 else 0) ∧
        (∀ i j, e' i - e' j ∈ latSet BK) := by
      rcases unimodular_rank_8 B' hU' with ⟨e', he'_mem, he'_orth⟩ | ⟨e', he'_orth, hB'_iff⟩
      · exact ⟨e', he'_orth, fun i j => mem_latSet_sub (hB'_sub _ (he'_mem i)) (hB'_sub _ (he'_mem j))⟩
      · refine ⟨e', he'_orth, fun i j => hB'_sub _ ?_⟩
        by_cases hij : i = j
        · subst hij; simpa using mem_latSet_zero B'
        · rw [hB'_iff]; left
          let y : Fin 8 → ℤ := fun l => if l = i then 1 else if l = j then -1 else 0
          refine ⟨y, ?_, ?_⟩
          · have hs : (∑ l : Fin 8, y l) = 0 := by
              have ht : ∀ l : Fin 8, y l = (if l = i then (1 : ℤ) else 0) + (if l = j then -1 else 0) := by
                intro l
                by_cases hli : l = i
                · rw [hli]; simp [y, hij]
                · by_cases hlj : l = j
                  · rw [hlj]; simp [y, Ne.symm hij]
                  · simp [y, hli, hlj]
              simp_rw [ht]; simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              ring
            rw [hs]; exact ⟨0, rfl⟩
          · have ht : ∀ l : Fin 8, (y l : ℚ) • e' l =
                (if l = i then e' i else 0) + (if l = j then -e' j else 0) := by
              intro l
              by_cases hli : l = i
              · rw [hli]; simp [y, hij]
              · by_cases hlj : l = j
                · rw [hlj]; simp [y, Ne.symm hij]
                · simp [y, hli, hlj]
            simp_rw [ht]; simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            abel
    rcases hex_orth4 with ⟨e', he'_orth, hdiff_K⟩
    -- Pigeonhole on Fin 4 → ZMod 3 gives i ≠ j with (e' j - e' i) ∈ latSet B and norm 2!
    have ha_ex : ∀ i : Fin 4, ∃ a : ℤ, (3 : ℚ) * ((e' 0 - e' ⟨i.val, by omega⟩) ⬝ᵥ x) = a :=
      fun i => (hK_x _ (hdiff_K 0 ⟨i.val, by omega⟩)).1
    choose a ha using ha_ex
    let f : Fin 4 → ZMod 3 := fun i => (a i : ZMod 3)
    have hcard_lt : Fintype.card (ZMod 3) < Fintype.card (Fin 4) := by simp
    obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
    have hdvd3 : (3 : ℤ) ∣ a i - a j := by
      change ((3 : ℕ) : ℤ) ∣ a i - a j
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; exact sub_eq_zero.mpr hfij
    rcases hdvd3 with ⟨q, hq⟩
    let dvec : Fin N → ℚ := e' ⟨j.val, by omega⟩ - e' ⟨i.val, by omega⟩
    have hdvec_K : dvec ∈ latSet BK := hdiff_K ⟨j.val, by omega⟩ ⟨i.val, by omega⟩
    have hdvec_B : dvec ∈ latSet B := by
      rw [(hK_x dvec hdvec_K).2]
      refine ⟨q, ?_⟩
      have hsub : dvec = (e' 0 - e' ⟨i.val, by omega⟩) - (e' 0 - e' ⟨j.val, by omega⟩) := by
        ext k; simp [dvec]
      have h1 : (3 : ℚ) * (dvec ⬝ᵥ x) = (a i : ℚ) - (a j : ℚ) := by
        rw [hsub, sub_dotProduct, mul_sub, ha i, ha j]
      have h2 : (a i : ℚ) - (a j : ℚ) = (3 : ℚ) * (q : ℚ) := by exact_mod_cast hq
      linarith
    have hdvec_norm : dvec ⬝ᵥ dvec = 2 := by
      have hne : (⟨j.val, by omega⟩ : Fin 8) ≠ ⟨i.val, by omega⟩ := by
        intro h; apply hij; exact Fin.ext (by simpa [Fin.ext_iff] using h.symm)
      simp [dvec, sub_dotProduct, dotProduct_sub, he'_orth, hne, hne.symm]; norm_num
    exact hex2 ⟨dvec, hdvec_B, hdvec_norm⟩

/- ## Section 6: Verheiden (1978) 8- and 9-row Hadamard completion theorems -/

private lemma odd_sq_ge1 {z : ℤ} (hz : Odd z) : (1 : ℤ) ≤ z ^ 2 := by
  rcases hz with ⟨m, rfl⟩
  have h1 : (2 * m + 1) ^ 2 = 4 * m * (m + 1) + 1 := by ring
  have h2 : 0 ≤ m * (m + 1) := by rcases le_or_gt 0 m with hm | hm <;> nlinarith
  linarith

private lemma odd_sq_lt9_le1 {z : ℤ} (hz : Odd z) (hlt : z ^ 2 < 9) : z ^ 2 ≤ 1 := by
  rcases hz with ⟨m, rfl⟩
  have hm : m = 0 ∨ m = -1 := by
    rcases lt_or_ge m (-1) with h1 | h1
    · nlinarith
    · rcases lt_or_ge 0 m with h2 | h2
      · nlinarith
      · omega
  rcases hm with rfl | rfl <;> norm_num

private lemma even_ne_zero_sq_ge4 {z : ℤ} (he : Even z) (hne : z ≠ 0) : (4 : ℤ) ≤ z ^ 2 := by
  rcases he with ⟨m, rfl⟩
  have hm : m ≠ 0 := fun h0 => hne (by simp [h0])
  have h1 : (1 : ℤ) ≤ m ^ 2 := by rcases lt_or_gt_of_ne hm with h | h <;> nlinarith
  nlinarith

private lemma int_eq_pm1_of_sq_eq_one {z : ℤ} (h : z ^ 2 = 1) : z = 1 ∨ z = -1 := by
  rcases mul_eq_zero.mp (show (z - 1) * (z + 1) = 0 by linear_combination h) with h1 | h1
  · left; omega
  · right; omega

private lemma int_eq_pm2_of_sq_eq_four {z : ℤ} (h : z ^ 2 = 4) : z = 2 ∨ z = -2 := by
  rcases mul_eq_zero.mp (show (z - 2) * (z + 2) = 0 by linear_combination h) with h1 | h1
  · left; omega
  · right; omega

private lemma odd_sq_sum_eq_card {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ℤ}
    (hodd : ∀ i : ι, Odd (f i)) (hsum : ∑ i : ι, (f i) ^ 2 = (Fintype.card ι : ℤ)) :
    ∀ i : ι, f i = 1 ∨ f i = -1 := by
  have hge1 : ∀ i : ι, (1 : ℤ) ≤ (f i) ^ 2 := fun i => by
    rcases hodd i with ⟨m, hm⟩
    have h1 : (f i) ^ 2 = 4 * m * (m + 1) + 1 := by rw [hm]; ring
    have h2 : 0 ≤ m * (m + 1) := by rcases le_or_gt 0 m with hm0 | hm0 <;> nlinarith
    linarith
  intro i₀
  have hle1 : (f i₀) ^ 2 ≤ 1 := by
    have hrest : ((Fintype.card ι : ℤ) - 1) ≤ ∑ i ∈ Finset.univ.erase i₀, (f i) ^ 2 := by
      have hc : (Finset.univ.erase i₀ : Finset ι).card = Fintype.card ι - 1 := by
        simp [Finset.card_erase_of_mem]
      calc ((Fintype.card ι : ℤ) - 1)
          = ∑ _i ∈ Finset.univ.erase i₀, (1 : ℤ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, hc]
              have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
              omega
        _ ≤ ∑ i ∈ Finset.univ.erase i₀, (f i) ^ 2 := Finset.sum_le_sum fun i _ => hge1 i
    have hsplit : ∑ i : ι, (f i) ^ 2 = (f i₀) ^ 2 + ∑ i ∈ Finset.univ.erase i₀, (f i) ^ 2 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
    linarith
  have heq1 : (f i₀) ^ 2 = 1 := le_antisymm hle1 (hge1 i₀)
  have hfac : (f i₀ - 1) * (f i₀ + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; omega
  · right; omega

private lemma hadamard_of_pm_completion {k m r : ℕ} (hmr : m + r = 4 * k)
    (H₁ : Matrix (Fin m) (Fin (4 * k)) ℤ)
    (hH₁_pm : ∀ i x, H₁ i x = 1 ∨ H₁ i x = -1)
    (hH₁_gram : H₁ * H₁ᵀ = ((4 * k : ℕ) : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ))
    (Q : Matrix (Fin r) (Fin (4 * k)) ℚ)
    (hQ_gram : Q * Qᵀ = ((4 * k : ℕ) : ℚ) • (1 : Matrix (Fin r) (Fin r) ℚ))
    (hHQ : H₁.map (Int.cast : ℤ → ℚ) * Qᵀ = 0)
    (f : Fin r → Fin r → ℚ)
    (hf_orth : ∀ a b : Fin r, f a ⬝ᵥ f b = if a = b then 1 else 0)
    (hf_pm : ∀ (a : Fin r) (x : Fin (4 * k)),
      Qᵀ x ⬝ᵥ f a = 1 ∨ Qᵀ x ⬝ᵥ f a = -1) :
    ∃ M : Matrix (Fin (4 * k)) (Fin (4 * k)) ℝ, Hadamard.IsHadamard' M := by
  let F : Matrix (Fin r) (Fin (4 * k)) ℤ :=
    Matrix.of fun a x => if Qᵀ x ⬝ᵥ f a = 1 then 1 else -1
  have hF_cast : F.map (Int.cast : ℤ → ℚ) = Matrix.of f * Q := by
    ext a x
    simp only [F, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply]
    have hdot : Qᵀ x ⬝ᵥ f a = ∑ b : Fin r, f a b * Q b x := by
      simp only [dotProduct, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [← hdot]
    rcases hf_pm a x with h | h <;> rw [h] <;> norm_num
  have hFFt : F * Fᵀ = ((4 * k : ℕ) : ℤ) • (1 : Matrix (Fin r) (Fin r) ℤ) := by
    have hQ : F.map (Int.cast : ℤ → ℚ) * (F.map (Int.cast : ℤ → ℚ))ᵀ =
        ((4 * k : ℕ) : ℚ) • (1 : Matrix (Fin r) (Fin r) ℚ) := by
      rw [hF_cast, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ_gram,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
      have hff : Matrix.of f * (Matrix.of f)ᵀ = (1 : Matrix (Fin r) (Fin r) ℚ) := by
        ext a b; rw [mul_transpose_apply, mat_of_row, mat_of_row]; simpa [Matrix.one_apply] using hf_orth a b
      rw [hff]
    ext a b
    have hab := congrArg (fun X : Matrix (Fin r) (Fin r) ℚ => X a b) hQ
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul] at hab ⊢
    exact_mod_cast hab
  have hH₁Ft : H₁ * Fᵀ = 0 := by
    have hQ : H₁.map (Int.cast : ℤ → ℚ) * (F.map (Int.cast : ℤ → ℚ))ᵀ = 0 := by
      rw [hF_cast, Matrix.transpose_mul, ← Matrix.mul_assoc, hHQ, Matrix.zero_mul]
    ext i a
    have hia := congrArg (fun X : Matrix (Fin m) (Fin r) ℚ => X i a) hQ
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.zero_apply] at hia ⊢
    exact_mod_cast hia
  -- Assemble H : Matrix (Fin m ⊕ Fin r) (Fin (4 * k)) ℤ, reindex columns via Equiv!
  let e : Fin m ⊕ Fin r ≃ Fin (4 * k) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sum, hmr] : Fintype.card (Fin m ⊕ Fin r) = 4 * k))
  let H : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℤ :=
    Matrix.of fun i j => Sum.elim (fun a => H₁ a (e j)) (fun b => F b (e j)) i
  refine isHadamard'_of_int_gram (by simp [Fintype.card_sum, hmr]) H ?_ ?_
  · intro i j
    cases i with
    | inl a => exact hH₁_pm a (e j)
    | inr b => simp only [H, Matrix.of_apply, Sum.elim_inr, F]; split_ifs <;> tauto
  · ext i₁ i₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    rw [show (∑ j : Fin m ⊕ Fin r, H i₁ j * H i₂ j) =
        ∑ x : Fin (4 * k), (Sum.elim (fun a => H₁ a x) (fun b => F b x) i₁) *
          (Sum.elim (fun a => H₁ a x) (fun b => F b x) i₂) by
      exact Equiv.sum_comp e (fun x => (Sum.elim (fun a => H₁ a x) (fun b => F b x) i₁) *
        (Sum.elim (fun a => H₁ a x) (fun b => F b x) i₂))]
    cases i₁ with
    | inl a₁ =>
      cases i₂ with
      | inl a₂ =>
        have h := congrArg (fun X : Matrix (Fin m) (Fin m) ℤ => X a₁ a₂) hH₁_gram
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
      | inr b₂ =>
        have h := congrArg (fun X : Matrix (Fin m) (Fin r) ℤ => X a₁ b₂) hH₁Ft
        simpa [Matrix.mul_apply, Matrix.transpose_apply] using h
    | inr b₁ =>
      cases i₂ with
      | inl a₂ =>
        have h := congrArg (fun X : Matrix (Fin m) (Fin r) ℤ => X a₂ b₁) hH₁Ft
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
        simp only [Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte, mul_zero]
        simpa [mul_comm] using h
      | inr b₂ =>
        have h := congrArg (fun X : Matrix (Fin r) (Fin r) ℤ => X b₁ b₂) hFFt
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h

private lemma span_of_cols_has_basis {r k : ℕ} (hk : 1 ≤ k)
    (Q : Matrix (Fin r) (Fin (4 * k)) ℚ)
    (hQ : Q * Qᵀ = ((4 * k : ℕ) : ℚ) • (1 : Matrix (Fin r) (Fin r) ℚ))
    (S : AddSubgroup (Fin r → ℚ))
    (hS_cols : ∀ x : Fin (4 * k), Qᵀ x ∈ S)
    (m₂ : ℕ) (hm₂ : 0 < m₂)
    (hS_hi : ∀ v ∈ S, ∀ i : Fin r, ∃ z : ℤ, (m₂ : ℚ) * v i = z) :
    ∃ B0 : Matrix (Fin r) (Fin r) ℚ,
      B0.det ≠ 0 ∧ ∀ v : Fin r → ℚ, v ∈ S ↔ v ∈ latSet B0 := by
  -- Clear denominators of Q to get mQ > 0 such that mQ * Q i x ∈ ℤ for all i, x
  let mQ : ℕ := ∏ p : Fin r × Fin (4 * k), (Q p.1 p.2).den
  have hmQ_pos : 0 < mQ := Finset.prod_pos fun p _ => (Q p.1 p.2).pos
  have hQ_int : ∀ (i : Fin r) (x : Fin (4 * k)), ∃ z : ℤ, (mQ : ℚ) * Q i x = z := by
    intro i x
    have hdvd : (Q i x).den ∣ mQ := Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, x))
    rcases hdvd with ⟨c, hc⟩
    refine ⟨(Q i x).num * (c : ℤ), ?_⟩
    have hq : Q i x = ((Q i x).num : ℚ) / ((Q i x).den : ℚ) := (Rat.num_div_den (Q i x)).symm
    have hden : ((Q i x).den : ℚ) ≠ 0 := by exact_mod_cast (Q i x).pos.ne'
    conv_lhs => rw [hq, hc]
    push_cast; field_simp [hden]
  choose ZQ hZQ using hQ_int
  let m₁ : ℕ := 4 * k * mQ
  have hm₁_pos : 0 < m₁ := by positivity
  have hS_lo : ∀ y : Fin r → ℤ, (fun i => (m₁ : ℚ) * (y i : ℚ)) ∈ S := by
    intro y
    have hunit : ∀ i : Fin r, (fun j : Fin r => if j = i then (m₁ : ℚ) else 0) ∈ S := by
      intro i
      have hsum : (fun j : Fin r => if j = i then (m₁ : ℚ) else 0) =
          ∑ x : Fin (4 * k), (ZQ i x) • (Qᵀ x) := by
        ext j
        have h1 : (∑ x : Fin (4 * k), (ZQ i x : ℚ) * Q j x) =
            (mQ : ℚ) * (Q * Qᵀ) i j := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by rw [← hZQ i x]; ring
        have h2 : (∑ x : Fin (4 * k), (ZQ i x) • (Qᵀ x)) j =
            ∑ x : Fin (4 * k), (ZQ i x : ℚ) * Q j x := by
          rw [Finset.sum_apply]; refine Finset.sum_congr rfl fun x _ => by simp [zsmul_eq_mul]
        rw [h2, h1, hQ]
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, m₁, Nat.cast_mul, Nat.cast_ofNat]
        by_cases hij : j = i
        · subst hij; simp; ring
        · have hne : i ≠ j := Ne.symm hij; simp [hij, hne]
      rw [hsum]
      exact S.sum_mem fun x _ => S.zsmul_mem (hS_cols x) (ZQ i x)
    have hcomb : (fun j : Fin r => (m₁ : ℚ) * (y j : ℚ)) =
        ∑ i : Fin r, (y i) • (fun j : Fin r => if j = i then (m₁ : ℚ) else 0) := by
      ext j
      rw [Finset.sum_apply]
      have ht : ∀ i : Fin r, ((y i) • (fun j : Fin r => if j = i then (m₁ : ℚ) else 0)) j =
          if i = j then (m₁ : ℚ) * (y j : ℚ) else 0 := fun i => by
        simp only [Pi.smul_apply, zsmul_eq_mul]
        by_cases hij : i = j
        · subst hij; simp [mul_comm]
        · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]
      simp_rw [ht]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hcomb]
    exact S.sum_mem fun i _ => S.zsmul_mem (hunit i) (y i)
  exact subgroup_qpow_has_basis S m₁ m₂ hm₁_pos hm₂ hS_lo hS_hi

private lemma H8_std_basis_of_orth {e : Fin 8 → Fin 8 → ℚ}
    (he_orth : ∀ i j : Fin 8, e i ⬝ᵥ e j = if i = j then 1 else 0) :
    ∃ B : Matrix (Fin 8) (Fin 8) ℚ,
      IsUnimodular 8 8 B ∧
      IsH8Lattice 8 B ∧
      (∀ y : Fin 8 → ℤ, Even (∑ i : Fin 8, y i) → (∑ i : Fin 8, (y i : ℚ) • e i) ∈ latSet B) := by
  -- Lower-triangular basis L_E8 * E with diagonal (2, 1, 1, 1, 1, 1, 1, 1/2), det = 1!
  let L : Matrix (Fin 8) (Fin 8) ℚ :=
    Matrix.of fun i j =>
      if i = 0 then (if j = 0 then 2 else 0)
      else if i = 7 then (1 : ℚ) / 2
      else (if j = 0 then 1 else 0) + (if j = i then 1 else 0)
  let E : Matrix (Fin 8) (Fin 8) ℚ := Matrix.of e
  let B : Matrix (Fin 8) (Fin 8) ℚ := L * E
  have hEEt : E * Eᵀ = 1 := by
    ext i j; rw [mul_transpose_apply]; dsimp only [E]; rw [mat_of_row, mat_of_row]; simpa [Matrix.one_apply] using he_orth i j
  have hL_tri : L.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i < j := hij
    have hi7 : i ≠ 7 := by
      intro h7; subst h7; exact absurd hlt (not_lt.mpr (Fin.le_last j))
    by_cases hi0 : i = 0
    · subst hi0; have hj0 : j ≠ 0 := ne_of_gt hlt; simp [L, hj0]
    · have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hlt)
      have hji : j ≠ i := ne_of_gt hlt
      simp [L, hi0, hi7, hj0, hji]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri, Fin.prod_univ_eight]
    simp [L]
  have hB_det : (B * Bᵀ).det = 1 := by
    have h1 : B * Bᵀ = L * Lᵀ := by
      calc B * Bᵀ = L * (E * Eᵀ) * Lᵀ := by simp [B, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = L * Lᵀ := by rw [hEEt, Matrix.mul_one]
    rw [h1, Matrix.det_mul, Matrix.det_transpose, hL_det]; norm_num
  have hB_row : ∀ i : Fin 8, B i = ∑ j : Fin 8, L i j • e j := by
    intro i; ext k; simp [B, E, Matrix.mul_apply]
  have hL_int : ∀ i j : Fin 8, ∃ k : ℤ, (L * Lᵀ) i j = k := by
    intro i j
    have h1 : (L * Lᵀ) i j = ∑ l : Fin 8, L i l * L j l := by
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [h1]
    by_cases hi0 : i = 0
    · subst hi0
      have ht : ∀ l : Fin 8, L 0 l * L j l = if l = 0 then 2 * L j 0 else 0 := fun l => by
        by_cases hl : l = 0 <;> simp [L, hl]
      simp_rw [ht]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hj0 : j = 0
      · subst hj0; exact ⟨4, by simp [L]; norm_num⟩
      · by_cases hj7 : j = 7
        · subst hj7; exact ⟨1, by simp [L]⟩
        · exact ⟨2, by simp [L, hj0, hj7, Ne.symm hj0]⟩
    · by_cases hj0 : j = 0
      · subst hj0
        have ht : ∀ l : Fin 8, L i l * L 0 l = if l = 0 then L i 0 * 2 else 0 := fun l => by
          by_cases hl : l = 0 <;> simp [L, hl]
        simp_rw [ht]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases hi7 : i = 7
        · subst hi7; exact ⟨1, by simp [L]⟩
        · exact ⟨2, by simp [L, hi0, hi7, Ne.symm hi0]⟩
      · by_cases hi7 : i = 7
        · subst hi7
          by_cases hj7 : j = 7
          · subst hj7; refine ⟨2, ?_⟩; simp [L]; norm_num
          · have ht : ∀ l : Fin 8, L 7 l * L j l =
                (if l = 0 then (1 : ℚ) / 2 else 0) + (if l = j then (1 : ℚ) / 2 else 0) := by
              intro l; by_cases hl0 : l = 0
              · rw [hl0]; simp [L, hj0, hj7, Ne.symm hj0]
              · by_cases hlj : l = j
                · rw [hlj]; simp [L, hj0, hj7]
                · simp [L, hj0, hj7, hl0, hlj]
            simp_rw [ht]; simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            exact ⟨1, by norm_num⟩
        · by_cases hj7 : j = 7
          · subst hj7
            have ht : ∀ l : Fin 8, L i l * L 7 l =
                (if l = 0 then (1 : ℚ) / 2 else 0) + (if l = i then (1 : ℚ) / 2 else 0) := by
              intro l; by_cases hl0 : l = 0
              · rw [hl0]; simp [L, hi0, hi7, Ne.symm hi0]
              · by_cases hli : l = i
                · rw [hli]; simp [L, hi0, hi7]
                · simp [L, hi0, hi7, hl0, hli]
            simp_rw [ht]; simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            exact ⟨1, by norm_num⟩
          · have ht : ∀ l : Fin 8, L i l * L j l =
                (if l = 0 then (1 : ℚ) else 0) + (if l = i ∧ i = j then (1 : ℚ) else 0) := by
              intro l; by_cases hl0 : l = 0
              · rw [hl0]; simp [L, hi0, hi7, hj0, hj7, Ne.symm hi0, Ne.symm hj0]
              · by_cases hli : l = i
                · rw [hli]; by_cases hij : i = j <;> simp [L, hi0, hi7, hj0, hj7, hl0, hij]
                · simp [L, hi0, hi7, hj0, hj7, hl0, hli]
            simp_rw [ht, Finset.sum_add_distrib]
            have hs1 : (∑ l : Fin 8, if l = 0 then (1 : ℚ) else 0) = 1 := by simp
            rw [hs1]
            by_cases hij : i = j
            · subst hij; exact ⟨2, by simp; norm_num⟩
            · exact ⟨1, by simp [hij]⟩
  have hB_int : ∀ i j : Fin 8, ∃ k : ℤ, (B * Bᵀ) i j = k := by
    intro i j
    have h1 : B * Bᵀ = L * Lᵀ := by
      calc B * Bᵀ = L * (E * Eᵀ) * Lᵀ := by simp [B, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = L * Lᵀ := by rw [hEEt, Matrix.mul_one]
    rw [h1]; exact hL_int i j
  have hB_unim : IsUnimodular 8 8 B := ⟨hB_int, hB_det⟩
  have hB_iff : ∀ w : Fin 8 → ℚ, w ∈ latSet B ↔
      (∃ y : Fin 8 → ℤ, Even (∑ i : Fin 8, y i) ∧ w = ∑ i : Fin 8, (y i : ℚ) • e i) ∨
      (∃ y : Fin 8 → ℤ, Even (∑ i : Fin 8, y i) ∧
        w = ∑ i : Fin 8, ((y i : ℚ) + (1 : ℚ) / 2) • e i) := by
    intro w
    constructor
    · rintro ⟨z, rfl⟩
      have hvec : ((fun i => (z i : ℚ)) ᵥ* B) =
          ∑ j : Fin 8, ((fun i => (z i : ℚ)) ᵥ* L) j • e j := by
        ext k
        simp only [B, E, Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.of_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hcoord : ∀ j : Fin 8, ((fun i => (z i : ℚ)) ᵥ* L) j =
          if j = 0 then (2 : ℚ) * z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 + (z 7 : ℚ) / 2
          else if j = 7 then (z 7 : ℚ) / 2
          else (z j : ℚ) + (z 7 : ℚ) / 2 := by
        intro j; simp only [Matrix.vecMul, dotProduct]; rw [Fin.sum_univ_eight]
        fin_cases j <;> simp [L] <;> ring
      rcases Int.even_or_odd (z 7) with ⟨m, hm⟩ | ⟨m, hm⟩
      · left
        let y : Fin 8 → ℤ := fun j =>
          if j = 0 then 2 * z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 + m
          else if j = 7 then m
          else z j + m
        refine ⟨y, ?_, ?_⟩
        · rw [Fin.sum_univ_eight]; simp [y]
          refine ⟨z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 + 4 * m, ?_⟩; ring
        · rw [hvec]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [hcoord j]; congr 1
          have hmQ : (z 7 : ℚ) / 2 = (m : ℚ) := by rw [hm]; push_cast; ring
          rw [hmQ]; fin_cases j <;> simp [y] <;> ring
      · right
        let y : Fin 8 → ℤ := fun j =>
          if j = 0 then 2 * z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 + m
          else if j = 7 then m
          else z j + m
        refine ⟨y, ?_, ?_⟩
        · rw [Fin.sum_univ_eight]; simp [y]
          refine ⟨z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 + 4 * m, ?_⟩; ring
        · rw [hvec]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [hcoord j]; congr 1
          have hmQ : (z 7 : ℚ) / 2 = (m : ℚ) + (1 : ℚ) / 2 := by rw [hm]; push_cast; ring
          rw [hmQ]; fin_cases j <;> simp [y] <;> ring
    · rintro (⟨y, hy_ev, rfl⟩ | ⟨y, hy_ev, rfl⟩)
      · have hsum_ev : Even (y 0 - (y 1 + y 2 + y 3 + y 4 + y 5 + y 6) + 5 * y 7) := by
          rw [Fin.sum_univ_eight] at hy_ev
          rcases hy_ev with ⟨q, hq⟩
          exact ⟨q - (y 1 + y 2 + y 3 + y 4 + y 5 + y 6) + 2 * y 7, by omega⟩
        rcases hsum_ev with ⟨z0, hz0⟩
        let z : Fin 8 → ℤ := fun i =>
          if i = 0 then z0 else if i = 7 then 2 * y 7 else y i - y 7
        refine ⟨z, ?_⟩
        have hvec : ((fun i => (z i : ℚ)) ᵥ* B) =
            ∑ j : Fin 8, ((fun i => (z i : ℚ)) ᵥ* L) j • e j := by
          ext k
          simp only [B, E, Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.of_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hvec]; refine Finset.sum_congr rfl fun j _ => ?_; congr 1
        simp only [Matrix.vecMul, dotProduct]; rw [Fin.sum_univ_eight]
        fin_cases j <;> simp [L, z] <;> (try ring)
        have hQ : (y 0 : ℚ) - (y 1 + y 2 + y 3 + y 4 + y 5 + y 6) + 5 * y 7 = 2 * z0 := by
          exact_mod_cast (by omega : y 0 - (y 1 + y 2 + y 3 + y 4 + y 5 + y 6) + 5 * y 7 = 2 * z0)
        linarith
      · have hsum_ev : Even (y 0 - (y 1 + y 2 + y 3 + y 4 + y 5 + y 6) + 5 * y 7) := by
          rw [Fin.sum_univ_eight] at hy_ev
          rcases hy_ev with ⟨q, hq⟩
          exact ⟨q - (y 1 + y 2 + y 3 + y 4 + y 5 + y 6) + 2 * y 7, by omega⟩
        rcases hsum_ev with ⟨z0, hz0⟩
        let z : Fin 8 → ℤ := fun i =>
          if i = 0 then z0 else if i = 7 then 2 * y 7 + 1 else y i - y 7
        refine ⟨z, ?_⟩
        have hvec : ((fun i => (z i : ℚ)) ᵥ* B) =
            ∑ j : Fin 8, ((fun i => (z i : ℚ)) ᵥ* L) j • e j := by
          ext k
          simp only [B, E, Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.of_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hvec]; refine Finset.sum_congr rfl fun j _ => ?_; congr 1
        simp only [Matrix.vecMul, dotProduct]; rw [Fin.sum_univ_eight]
        fin_cases j <;> simp [L, z] <;> (try ring)
        have hQ : (y 0 : ℚ) - (y 1 + y 2 + y 3 + y 4 + y 5 + y 6) + 5 * y 7 = 2 * z0 := by
          exact_mod_cast (by omega : y 0 - (y 1 + y 2 + y 3 + y 4 + y 5 + y 6) + 5 * y 7 = 2 * z0)
        linarith
  exact ⟨B, hB_unim, ⟨e, he_orth, hB_iff⟩, fun y hy => (hB_iff _).mpr (Or.inl ⟨y, hy, rfl⟩)⟩

private lemma H8_all_norms_even {N : ℕ} {B : Matrix (Fin 8) (Fin N) ℚ}
    (hH8 : IsH8Lattice N B) :
    ∀ w ∈ latSet B, ∃ m : ℤ, w ⬝ᵥ w = (2 : ℚ) * m := by
  obtain ⟨e, he_orth, hB_iff⟩ := hH8
  intro w hw
  rcases (hB_iff w).mp hw with ⟨y, hy_ev, rfl⟩ | ⟨y, hy_ev, rfl⟩
  · rw [(orth_basis_expand he_orth (fun i => (y i : ℚ))).2]
    have hpar : (2 : ℤ) ∣ (∑ i : Fin 8, (y i) ^ 2) - (∑ i : Fin 8, y i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun i _ => ?_
      have : (y i) ^ 2 - y i = y i * (y i - 1) := by ring
      rw [this]
      rcases Int.even_or_odd (y i) with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨m * (y i - 1), by rw [hm]; ring⟩
      · exact ⟨y i * m, by rw [hm]; ring⟩
    rcases hy_ev with ⟨q, hq⟩; rcases hpar with ⟨t, ht⟩
    refine ⟨q + t, ?_⟩
    have hZ : ∑ i : Fin 8, (y i) ^ 2 = 2 * (q + t) := by omega
    exact_mod_cast hZ
  · rw [(orth_basis_expand he_orth (fun i => (y i : ℚ) + (1 : ℚ) / 2)).2]
    have hexp : ∑ i : Fin 8, ((y i : ℚ) + (1 : ℚ) / 2) ^ 2 =
        (∑ i : Fin 8, ((y i) ^ 2 + y i : ℤ) : ℚ) + 2 := by
      have h1 : ∀ i : Fin 8, ((y i : ℚ) + (1 : ℚ) / 2) ^ 2 =
          (((y i) ^ 2 + y i : ℤ) : ℚ) + (1 : ℚ) / 4 := fun i => by push_cast; ring
      simp_rw [h1]; rw [Finset.sum_add_distrib]; simp [Finset.sum_const]; norm_num
    rw [hexp]
    have hev : Even (∑ i : Fin 8, ((y i) ^ 2 + y i)) := by
      have hdvd : (2 : ℤ) ∣ ∑ i : Fin 8, ((y i) ^ 2 + y i) := by
        refine Finset.dvd_sum fun i _ => ?_
        rcases Int.even_or_odd (y i) with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ⟨2 * m ^ 2 + m, by rw [hm]; ring⟩
        · exact ⟨2 * m ^ 2 + 3 * m + 1, by rw [hm]; ring⟩
      rcases hdvd with ⟨t, ht⟩; exact ⟨t, by omega⟩
    rcases hev with ⟨m, hm⟩
    refine ⟨m + 1, ?_⟩
    have hQ : ((∑ i : Fin 8, ((y i) ^ 2 + y i) : ℤ) : ℚ) = (2 : ℚ) * m := by rw [hm]; push_cast; ring
    push_cast at hQ ⊢; linarith

private lemma complete_r8_of_gram {k : ℕ} (hk : 2 ≤ k)
    (H₁ : Matrix (Fin (4 * k - 8)) (Fin (4 * k)) ℤ)
    (hH₁_pm : ∀ i x, H₁ i x = 1 ∨ H₁ i x = -1)
    (hH₁_gram : H₁ * H₁ᵀ = ((4 * k : ℕ) : ℤ) • (1 : Matrix (Fin (4 * k - 8)) (Fin (4 * k - 8)) ℤ))
    (hex_mod4 : ∃ x₀ y₀ : Fin (4 * k),
      ¬ (4 : ℤ) ∣ ((((4 * k : ℕ) : ℤ) • (1 : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ) - H₁ᵀ * H₁) x₀ y₀)) :
    ∃ M : Matrix (Fin (4 * k)) (Fin (4 * k)) ℝ, Hadamard.IsHadamard' M := by
  have hk1 : 1 ≤ k := by omega
  have hm_le : 4 * k - 8 ≤ 4 * k := by omega
  have hr8 : 4 * k - (4 * k - 8) = 8 := by omega
  let H₁Q : Matrix (Fin (4 * k - 8)) (Fin (4 * k)) ℚ := H₁.map (Int.cast : ℤ → ℚ)
  have hH₁Q_gram : H₁Q * H₁Qᵀ = ((4 * k : ℕ) : ℚ) • (1 : Matrix (Fin (4 * k - 8)) (Fin (4 * k - 8)) ℚ) := by
    ext i j
    have hij := congrArg (fun X : Matrix _ _ ℤ => (X i j : ℚ)) hH₁_gram
    simpa [H₁Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hij
  obtain ⟨Q0, hQ0_gram, hH₁Q0, hsumQ0⟩ := rational_orth_complement hk1 hm_le H₁Q hH₁Q_gram
  let Q : Matrix (Fin 8) (Fin (4 * k)) ℚ := Q0.submatrix (Fin.cast hr8.symm) id
  have hQ_gram : Q * Qᵀ = ((4 * k : ℕ) : ℚ) • (1 : Matrix (Fin 8) (Fin 8) ℚ) := by
    ext a b
    have h := congrArg (fun X : Matrix _ _ ℚ => X (Fin.cast hr8.symm a) (Fin.cast hr8.symm b)) hQ0_gram
    simpa [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] using h
  have hH₁Q : H₁Q * Qᵀ = 0 := by
    ext i a
    have h := congrArg (fun X : Matrix _ _ ℚ => X i (Fin.cast hr8.symm a)) hH₁Q0
    simpa [Q, Matrix.mul_apply, Matrix.transpose_apply] using h
  let G : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ :=
    ((4 * k : ℕ) : ℤ) • (1 : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ) - H₁ᵀ * H₁
  have hq_dot : ∀ x y : Fin (4 * k), Qᵀ x ⬝ᵥ Qᵀ y = (G x y : ℚ) := by
    intro x y
    have h := congrArg (fun X : Matrix _ _ ℚ => X x y) hsumQ0
    have hQeq : (Qᵀ * Q) x y = (Q0ᵀ * Q0) x y := by
      simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      exact Equiv.sum_comp (finCongr hr8.symm) (fun a => Q0 a x * Q0 a y)
    have hH1eq : (H₁Qᵀ * H₁Q) x y = ((H₁ᵀ * H₁) x y : ℚ) := by
      simp [H₁Q, Matrix.mul_apply, Matrix.transpose_apply]
    have h1 : Qᵀ x ⬝ᵥ Qᵀ y = (Qᵀ * Q) x y := by
      simp [dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
    rw [h1, hQeq]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
    simp only [G, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero]
    linarith [h, hH1eq]
  -- Hamming distance formula for G x y!
  have hG_hamm : ∀ x y : Fin (4 * k),
      G x y = (if x = y then (4 * k : ℤ) else 0) - ((4 * k - 8 : ℕ) : ℤ) +
        2 * ((Finset.univ.filter (fun i : Fin (4 * k - 8) => H₁ i x ≠ H₁ i y)).card : ℤ) := by
    intro x y
    have hdot : (H₁ᵀ * H₁) x y = ((4 * k - 8 : ℕ) : ℤ) -
        2 * ((Finset.univ.filter (fun i : Fin (4 * k - 8) => H₁ i x ≠ H₁ i y)).card : ℤ) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      have hterm : ∀ i : Fin (4 * k - 8), H₁ i x * H₁ i y =
          1 - 2 * (if H₁ i x ≠ H₁ i y then (1 : ℤ) else 0) := by
        intro i
        rcases hH₁_pm i x with hx | hx <;> rcases hH₁_pm i y with hy | hy <;> simp [hx, hy]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, mul_one, Finset.sum_boole]
    simp only [G, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hdot]
    by_cases hxy : x = y <;> simp [hxy] <;> ring
  have hG_diag : ∀ x : Fin (4 * k), G x x = 8 := fun x => by
    rw [hG_hamm x x]; simp; omega
  have hG_even : ∀ x y : Fin (4 * k), (2 : ℤ) ∣ G x y := fun x y => by
    rw [hG_hamm x y]
    by_cases hxy : x = y
    · subst hxy; simp; omega
    · simp only [hxy, ↓reduceIte, zero_sub]
      refine ⟨((Finset.univ.filter (fun i : Fin (4 * k - 8) => H₁ i x ≠ H₁ i y)).card : ℤ) - (2 * k - 4 : ℕ), ?_⟩
      omega
  -- Partition Fin (4 * k) by parity of Hamming distance to x₀!
  rcases hex_mod4 with ⟨x₀, y₀, hx₀y₀⟩
  let dH : Fin (4 * k) → Fin (4 * k) → ℕ := fun x y =>
    (Finset.univ.filter (fun i : Fin (4 * k - 8) => H₁ i x ≠ H₁ i y)).card
  have hdH_tri : ∀ x y z : Fin (4 * k), (2 : ℤ) ∣ (dH x y : ℤ) - (dH x z : ℤ) - (dH z y : ℤ) := by
    intro x y z
    have hsum : (dH x y : ℤ) - (dH x z : ℤ) - (dH z y : ℤ) =
        ∑ i : Fin (4 * k - 8),
          ((if H₁ i x ≠ H₁ i y then (1 : ℤ) else 0) -
           (if H₁ i x ≠ H₁ i z then (1 : ℤ) else 0) -
           (if H₁ i z ≠ H₁ i y then (1 : ℤ) else 0)) := by
      simp only [dH, Finset.sum_sub_distrib, Finset.sum_boole]
    rw [hsum]
    refine Finset.dvd_sum fun i _ => ?_
    rcases hH₁_pm i x with hx | hx <;> rcases hH₁_pm i y with hy | hy <;>
      rcases hH₁_pm i z with hz | hz <;> simp [hx, hy, hz]
  have hG_mod4_iff : ∀ x y : Fin (4 * k), (4 : ℤ) ∣ G x y ↔ Even (dH x y) := by
    intro x y
    rw [hG_hamm x y]
    change (4 : ℤ) ∣ (if x = y then (4 * k : ℤ) else 0) - ((4 * k - 8 : ℕ) : ℤ) + 2 * (dH x y : ℤ) ↔ _
    have h4k : (4 : ℤ) ∣ ((4 * k - 8 : ℕ) : ℤ) := ⟨(k - 2 : ℕ), by omega⟩
    by_cases hxy : x = y
    · subst hxy; simp [dH]; omega
    · simp only [hxy, ↓reduceIte, zero_sub]
      constructor
      · rintro ⟨q, hq⟩
        have h2 : (dH x y : ℤ) = 2 * (q + (k - 2 : ℕ)) := by omega
        exact ⟨(q + (k - 2 : ℕ)).toNat, by omega⟩
      · rintro ⟨m, hm⟩
        exact ⟨(m : ℤ) - (k - 2 : ℕ), by omega⟩
  have hy₀_odd : Odd (dH x₀ y₀) := by
    rw [← Nat.not_even_iff_odd]; exact fun h => hx₀y₀ ((hG_mod4_iff x₀ y₀).mpr h)
  let inA : Fin (4 * k) → Prop := fun x => Even (dH x x₀)
  have hx₀_A : inA x₀ := by simp [inA, dH]
  have hy₀_notA : ¬ inA y₀ := by
    intro h
    have hsym : dH y₀ x₀ = dH x₀ y₀ := by
      simp only [dH]; congr 1; ext i; simp [ne_comm]
    dsimp only [inA] at h; rw [hsym] at h
    exact (Nat.not_even_iff_odd.mpr hy₀_odd) h
  have hG_AA : ∀ x y : Fin (4 * k), inA x → inA y → (4 : ℤ) ∣ G x y := by
    intro x y hx hy
    rw [hG_mod4_iff]
    have htri := hdH_tri x y x₀
    have hsym : dH x₀ y = dH y x₀ := by simp only [dH]; congr 1; ext i; simp [ne_comm]
    rw [hsym] at htri
    rcases hx with ⟨mx, hmx⟩; rcases hy with ⟨my, hmy⟩; rcases htri with ⟨t, ht⟩
    have hZ : (dH x y : ℤ) = 2 * (t + mx + my) := by omega
    exact ⟨(t + mx + my).toNat, by omega⟩
  have hG_BB : ∀ x y : Fin (4 * k), ¬ inA x → ¬ inA y → (4 : ℤ) ∣ G x y := by
    intro x y hx hy
    rw [hG_mod4_iff]
    have htri := hdH_tri x y x₀
    have hsym : dH x₀ y = dH y x₀ := by simp only [dH]; congr 1; ext i; simp [ne_comm]
    rw [hsym] at htri
    dsimp only [inA] at hx hy; rw [Nat.not_even_iff_odd] at hx hy
    rcases hx with ⟨mx, hmx⟩; rcases hy with ⟨my, hmy⟩; rcases htri with ⟨t, ht⟩
    have hZ : (dH x y : ℤ) = 2 * (t + mx + my + 1) := by omega
    exact ⟨(t + mx + my + 1).toNat, by omega⟩
  have hG_AB : ∀ x y : Fin (4 * k), inA x → ¬ inA y → ∃ m : ℤ, G x y = 4 * m + 2 := by
    intro x y hx hy
    have hev := hG_even x y
    have hnot4 : ¬ (4 : ℤ) ∣ G x y := by
      intro h4
      have hxy := (hG_mod4_iff x y).mp h4
      have htri := hdH_tri x y x₀
      have hsym : dH x₀ y = dH y x₀ := by simp only [dH]; congr 1; ext i; simp [ne_comm]
      rw [hsym] at htri
      dsimp only [inA] at hy; rw [Nat.not_even_iff_odd] at hy
      rcases hx with ⟨mx, hmx⟩; rcases hy with ⟨my, hmy⟩; rcases hxy with ⟨mxy, hmxy⟩
      rcases htri with ⟨t, ht⟩; omega
    rcases hev with ⟨q, hq⟩
    rcases Int.even_or_odd q with ⟨m, hm⟩ | ⟨m, hm⟩
    · exfalso; apply hnot4; exact ⟨m, by omega⟩
    · exact ⟨m, by omega⟩
  -- Define u x = (1/2) • Qᵀ x and even integral lattice M₀ = closure({u x | x ∈ A} ∪ {u y - u y₀ | y ∉ A} ∪ {2 • u y₀})!
  let u : Fin (4 * k) → Fin 8 → ℚ := fun x => ((1 : ℚ) / 2) • Qᵀ x
  have hu_dot : ∀ x y : Fin (4 * k), u x ⬝ᵥ u y = (G x y : ℚ) / 4 := by
    intro x y; simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul, hq_dot]; ring
  have hu_norm : ∀ x : Fin (4 * k), u x ⬝ᵥ u x = 2 := by
    intro x; rw [hu_dot, hG_diag]; norm_num
  let gens : Set (Fin 8 → ℚ) :=
    {v | (∃ x : Fin (4 * k), inA x ∧ v = u x) ∨
         (∃ y : Fin (4 * k), ¬ inA y ∧ v = u y - u y₀) ∨
         v = (2 : ℚ) • u y₀}
  let M₀ : AddSubgroup (Fin 8 → ℚ) := AddSubgroup.closure gens
  have hgens_dot_int : ∀ v₁ ∈ gens, ∀ v₂ ∈ gens, ∃ c : ℤ, v₁ ⬝ᵥ v₂ = c := by
    have hux_uy : ∀ x y : Fin (4 * k), inA x → ¬ inA y → ∃ c : ℤ, u x ⬝ᵥ (u y - u y₀) = c := by
      intro x y hx hy
      rcases hG_AB x y hx hy with ⟨m1, hm1⟩
      rcases hG_AB x y₀ hx hy₀_notA with ⟨m2, hm2⟩
      refine ⟨m1 - m2, ?_⟩
      rw [dotProduct_sub, hu_dot, hu_dot, hm1, hm2]; push_cast; ring
    have huy_uy : ∀ y₁ y₂ : Fin (4 * k), ¬ inA y₁ → ¬ inA y₂ →
        ∃ c : ℤ, (u y₁ - u y₀) ⬝ᵥ (u y₂ - u y₀) = c := by
      intro y₁ y₂ hy₁ hy₂
      rcases hG_BB y₁ y₂ hy₁ hy₂ with ⟨m1, hm1⟩
      rcases hG_BB y₁ y₀ hy₁ hy₀_notA with ⟨m2, hm2⟩
      rcases hG_BB y₀ y₂ hy₀_notA hy₂ with ⟨m3, hm3⟩
      refine ⟨m1 - m2 - m3 + 2, ?_⟩
      simp only [sub_dotProduct, dotProduct_sub, hu_dot, hG_diag, hm1, hm2, hm3]
      push_cast; ring
    rintro v₁ (⟨x₁, hx₁, rfl⟩ | ⟨y₁, hy₁, rfl⟩ | rfl) v₂ (⟨x₂, hx₂, rfl⟩ | ⟨y₂, hy₂, rfl⟩ | rfl)
    · rcases hG_AA x₁ x₂ hx₁ hx₂ with ⟨m, hm⟩
      exact ⟨m, by rw [hu_dot, hm]; push_cast; ring⟩
    · exact hux_uy x₁ y₂ hx₁ hy₂
    · rcases hG_AB x₁ y₀ hx₁ hy₀_notA with ⟨m, hm⟩
      exact ⟨2 * m + 1, by rw [dotProduct_smul, smul_eq_mul, hu_dot, hm]; push_cast; ring⟩
    · rw [dotProduct_comm]; exact hux_uy x₂ y₁ hx₂ hy₁
    · exact huy_uy y₁ y₂ hy₁ hy₂
    · rcases hG_BB y₁ y₀ hy₁ hy₀_notA with ⟨m, hm⟩
      exact ⟨2 * m - 4, by rw [dotProduct_smul, sub_dotProduct, smul_eq_mul, hu_dot, hu_norm, hm]; push_cast; ring⟩
    · rcases hG_AB x₂ y₀ hx₂ hy₀_notA with ⟨m, hm⟩
      exact ⟨2 * m + 1, by rw [smul_dotProduct, smul_eq_mul, dotProduct_comm, hu_dot, hm]; push_cast; ring⟩
    · rcases hG_BB y₂ y₀ hy₂ hy₀_notA with ⟨m, hm⟩
      exact ⟨2 * m - 4, by rw [smul_dotProduct, dotProduct_sub, smul_eq_mul, dotProduct_comm (u y₀) (u y₂), hu_dot, hu_norm, hm]; push_cast; ring⟩
    · exact ⟨8, by rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hu_norm]; norm_num⟩
  have hgens_even : ∀ v ∈ gens, ∃ c : ℤ, v ⬝ᵥ v = (2 : ℚ) * c := by
    rintro v (⟨x, _, rfl⟩ | ⟨y, hy, rfl⟩ | rfl)
    · exact ⟨1, by rw [hu_norm]; norm_num⟩
    · rcases hG_BB y y₀ hy hy₀_notA with ⟨m, hm⟩
      refine ⟨2 - m, ?_⟩
      simp only [sub_dotProduct, dotProduct_sub, hu_norm, dotProduct_comm (u y₀) (u y), hu_dot, hm]
      push_cast; ring
    · exact ⟨4, by rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hu_norm]; norm_num⟩
  have hM₀_dot_int : ∀ v₁ ∈ M₀, ∀ v₂ ∈ M₀, ∃ c : ℤ, v₁ ⬝ᵥ v₂ = c := by
    intro v₁ hv₁
    refine AddSubgroup.closure_induction (p := fun v₁ _ => ∀ v₂ ∈ M₀, ∃ c : ℤ, v₁ ⬝ᵥ v₂ = c) ?_ ?_ ?_ ?_ hv₁
    · intro g₁ hg₁ v₂ hv₂
      refine AddSubgroup.closure_induction (p := fun v₂ _ => ∃ c : ℤ, g₁ ⬝ᵥ v₂ = c) ?_ ?_ ?_ ?_ hv₂
      · intro g₂ hg₂; exact hgens_dot_int g₁ hg₁ g₂ hg₂
      · exact ⟨0, by simp⟩
      · rintro a b _ _ ⟨ca, hca⟩ ⟨cb, hcb⟩; exact ⟨ca + cb, by rw [dotProduct_add, hca, hcb]; push_cast; ring⟩
      · rintro a _ ⟨ca, hca⟩; exact ⟨-ca, by rw [dotProduct_neg, hca]; push_cast; ring⟩
    · intro _ _; exact ⟨0, by simp⟩
    · rintro a b _ _ iha ihb v₂ hv₂
      rcases iha v₂ hv₂ with ⟨ca, hca⟩; rcases ihb v₂ hv₂ with ⟨cb, hcb⟩
      exact ⟨ca + cb, by rw [add_dotProduct, hca, hcb]; push_cast; ring⟩
    · rintro a _ iha v₂ hv₂
      rcases iha v₂ hv₂ with ⟨ca, hca⟩
      exact ⟨-ca, by rw [neg_dotProduct, hca]; push_cast; ring⟩
  have hM₀_even : ∀ v ∈ M₀, ∃ c : ℤ, v ⬝ᵥ v = (2 : ℚ) * c := by
    intro v hv
    refine AddSubgroup.closure_induction (p := fun v _ => ∃ c : ℤ, v ⬝ᵥ v = (2 : ℚ) * c) ?_ ?_ ?_ ?_ hv
    · intro g hg; exact hgens_even g hg
    · exact ⟨0, by simp⟩
    · rintro a b ha hb ⟨ca, hca⟩ ⟨cb, hcb⟩
      obtain ⟨cab, hcab⟩ := hM₀_dot_int a ha b hb
      refine ⟨ca + cb + cab, ?_⟩
      simp only [add_dotProduct, dotProduct_add, hca, hcb, dotProduct_comm b a, hcab]
      push_cast; ring
    · rintro a _ ⟨ca, hca⟩
      exact ⟨ca, by simp [hca]⟩
  -- M₀ contains Qᵀ x = 2 • u x for all x!
  have hM₀_cols : ∀ x : Fin (4 * k), Qᵀ x ∈ M₀ := by
    intro x
    have h2u : Qᵀ x = (2 : ℚ) • u x := by ext i; simp [u]
    rw [h2u]
    by_cases hx : inA x
    · have hu_mem : u x ∈ M₀ := AddSubgroup.subset_closure (Or.inl ⟨x, hx, rfl⟩)
      simpa [two_smul] using M₀.add_mem hu_mem hu_mem
    · have hdiff : u x - u y₀ ∈ M₀ := AddSubgroup.subset_closure (Or.inr (Or.inl ⟨x, hx, rfl⟩))
      have h2y0 : (2 : ℚ) • u y₀ ∈ M₀ := AddSubgroup.subset_closure (Or.inr (Or.inr rfl))
      have heq : (2 : ℚ) • u x = ((u x - u y₀) + (u x - u y₀)) + (2 : ℚ) • u y₀ := by
        ext i; simp; ring
      rw [heq]
      exact M₀.add_mem (M₀.add_mem hdiff hdiff) h2y0
  -- Denominator bound for M₀: 2 * mQ clears denominators of all generators of M₀!
  let mQ : ℕ := ∏ p : Fin 8 × Fin (4 * k), (Q p.1 p.2).den
  have hmQ_pos : 0 < mQ := Finset.prod_pos fun p _ => (Q p.1 p.2).pos
  have hQ_den : ∀ (x : Fin (4 * k)) (i : Fin 8), ∃ z : ℤ, (mQ : ℚ) * Q i x = z := by
    intro x i
    have hdvd : (Q i x).den ∣ mQ := Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, x))
    rcases hdvd with ⟨c, hc⟩
    refine ⟨(Q i x).num * (c : ℤ), ?_⟩
    have hq : Q i x = ((Q i x).num : ℚ) / ((Q i x).den : ℚ) := (Rat.num_div_den (Q i x)).symm
    have hden : ((Q i x).den : ℚ) ≠ 0 := by exact_mod_cast (Q i x).pos.ne'
    conv_lhs => rw [hq, hc]
    push_cast; field_simp [hden]
  have hM₀_hi : ∀ v ∈ M₀, ∀ i : Fin 8, ∃ z : ℤ, ((2 * mQ : ℕ) : ℚ) * v i = z := by
    intro v hv
    refine AddSubgroup.closure_induction (p := fun v _ => ∀ i : Fin 8, ∃ z : ℤ, ((2 * mQ : ℕ) : ℚ) * v i = z) ?_ ?_ ?_ ?_ hv
    · rintro g (⟨x, _, rfl⟩ | ⟨y, _, rfl⟩ | rfl) i
      · rcases hQ_den x i with ⟨z, hz⟩
        exact ⟨z, by simp only [u, Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply, Nat.cast_mul, Nat.cast_ofNat]; linarith⟩
      · rcases hQ_den y i with ⟨z1, hz1⟩; rcases hQ_den y₀ i with ⟨z2, hz2⟩
        exact ⟨z1 - z2, by simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply, Nat.cast_mul, Nat.cast_ofNat, Int.cast_sub]; linarith⟩
      · rcases hQ_den y₀ i with ⟨z, hz⟩
        exact ⟨2 * z, by simp only [u, Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply, Nat.cast_mul, Nat.cast_ofNat, Int.cast_mul, Int.cast_ofNat]; linarith⟩
    · intro i; exact ⟨0, by simp⟩
    · rintro a b _ _ iha ihb i
      rcases iha i with ⟨za, hza⟩; rcases ihb i with ⟨zb, hzb⟩
      exact ⟨za + zb, by simp only [Pi.add_apply, mul_add, hza, hzb, Int.cast_add]⟩
    · rintro a _ iha i
      rcases iha i with ⟨za, hza⟩
      exact ⟨-za, by simp only [Pi.neg_apply, mul_neg, hza, Int.cast_neg]⟩
  obtain ⟨B0, hB0_det, hB0_iff⟩ := span_of_cols_has_basis hk1 Q hQ_gram M₀ hM₀_cols (2 * mQ) (by positivity) hM₀_hi
  have hB0_int : ∀ i j : Fin 8, ∃ c : ℤ, (B0 * B0ᵀ) i j = c := fun i j => by
    rw [mul_transpose_apply]
    exact hM₀_dot_int (B0 i) ((hB0_iff _).mpr (mem_latSet_row B0 i))
      (B0 j) ((hB0_iff _).mpr (mem_latSet_row B0 j))
  obtain ⟨BE0, hBE0_unim, hM₀_sub_BE0, _⟩ := unimodular_embedding_of_basis B0 hB0_det hB0_int
  -- Obtain an H_8 lattice BE containing M₀!
  have hex_H8 : ∃ BE : Matrix (Fin 8) (Fin 8) ℚ,
      IsUnimodular 8 8 BE ∧ IsH8Lattice 8 BE ∧ ∀ v ∈ M₀, v ∈ latSet BE := by
    rcases unimodular_rank_8 BE0 hBE0_unim with ⟨e, he_mem, he_orth⟩ | hH8
    · obtain ⟨BH8, hBH8_unim, hBH8_H8, hBH8_even_int⟩ := H8_std_basis_of_orth he_orth
      have hBE0_eq := exists_orth_basis_mem_iff hBE0_unim e he_mem he_orth
      refine ⟨BH8, hBH8_unim, hBH8_H8, ?_⟩
      intro v hv
      have hv_BE0 : v ∈ latSet BE0 := hM₀_sub_BE0 ((hB0_iff v).mp hv)
      rcases (hBE0_eq v).mp hv_BE0 with ⟨y, rfl⟩
      apply hBH8_even_int y
      obtain ⟨c, hc⟩ := hM₀_even _ hv
      rw [(orth_basis_expand he_orth (fun i => (y i : ℚ))).2] at hc
      have hsqZ : ∑ i : Fin 8, (y i) ^ 2 = 2 * c := by exact_mod_cast hc
      have hpar : (2 : ℤ) ∣ (∑ i : Fin 8, (y i) ^ 2) - (∑ i : Fin 8, y i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun i _ => ?_
        rcases Int.even_or_odd (y i) with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ⟨2 * m ^ 2 - m, by rw [hm]; ring⟩
        · exact ⟨2 * m ^ 2 + m, by rw [hm]; ring⟩
      rcases hpar with ⟨t, ht⟩
      exact ⟨c - t, by omega⟩
    · exact ⟨BE0, hBE0_unim, hH8, fun v hv => hM₀_sub_BE0 ((hB0_iff v).mp hv)⟩
  rcases hex_H8 with ⟨BE, hBE_unim, hBE_H8, hM₀_sub_E⟩
  have h2uy0_E : (2 : ℚ) • u y₀ ∈ latSet BE :=
    hM₀_sub_E _ (AddSubgroup.subset_closure (Or.inr (Or.inr rfl)))
  have h2uy0_not2E : ¬ ∃ w ∈ latSet BE, (2 : ℚ) • u y₀ = (2 : ℚ) • w := by
    rintro ⟨w, hw, h⟩
    have hwu : w = u y₀ := by
      ext i; have hi := congrFun h i; simp only [Pi.smul_apply, smul_eq_mul] at hi; linarith
    subst hwu
    have hux0_E : u x₀ ∈ latSet BE := hM₀_sub_E _ (AddSubgroup.subset_closure (Or.inl ⟨x₀, hx₀_A, rfl⟩))
    obtain ⟨c, hc⟩ := unimodular_dot_int hBE_unim hux0_E hw
    rcases hG_AB x₀ y₀ hx₀_A hy₀_notA with ⟨m, hm⟩
    rw [hu_dot, hm] at hc
    have hZ : 4 * m + 2 = 4 * c := by
      have : (4 * m + 2 : ℚ) = (4 * c : ℚ) := by push_cast at hc ⊢; linarith
      exact_mod_cast this
    omega
  obtain ⟨z₀, hz₀_E, ht_norm24⟩ := H8_coset_rep hBE_H8 h2uy0_E h2uy0_not2E
  let t : Fin 8 → ℚ := (2 : ℚ) • u y₀ + (2 : ℚ) • z₀
  have ht_E : t ∈ latSet BE := mem_latSet_add h2uy0_E (mem_latSet_zsmul 2 hz₀_E)
  obtain ⟨dz, hdz⟩ := H8_all_norms_even hBE_H8 z₀ hz₀_E
  obtain ⟨duz, hduz⟩ := unimodular_dot_int hBE_unim h2uy0_E hz₀_E
  have ht_expand : t ⬝ᵥ t = (4 : ℚ) * (2 + (duz : ℚ) + (2 : ℚ) * dz) := by
    have h1 : (2 : ℚ) • u y₀ ⬝ᵥ (2 : ℚ) • u y₀ = 8 := by
      simp [smul_dotProduct, dotProduct_smul, hu_norm]; norm_num
    have h2 : (2 : ℚ) • u y₀ ⬝ᵥ (2 : ℚ) • z₀ = (2 : ℚ) * duz := by
      rw [dotProduct_smul, smul_eq_mul, hduz]
    have h3 : (2 : ℚ) • z₀ ⬝ᵥ (2 : ℚ) • z₀ = (8 : ℚ) * dz := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hdz]; ring
    simp only [t, add_dotProduct, dotProduct_add, dotProduct_comm ((2 : ℚ) • z₀) ((2 : ℚ) • u y₀),
      h1, h2, h3]
    ring
  have ht4 : t ⬝ᵥ t = 4 := by
    rcases ht_norm24 with h2 | h4
    · exfalso
      rw [ht_expand] at h2
      have hZ : 4 * (2 + duz + 2 * dz) = 2 := by
        have : (4 * (2 + duz + 2 * dz) : ℚ) = 2 := by push_cast; linarith
        exact_mod_cast this
      omega
    · exact h4
  have hduz_odd : Odd duz := by
    rw [ht_expand] at ht4
    have hZ : 2 + duz + 2 * dz = 1 := by
      have : (2 + duz + 2 * dz : ℚ) = 1 := by push_cast; linarith
      exact_mod_cast this
    exact ⟨-dz - 1, by omega⟩
  have ht_not2E : ¬ ∃ w ∈ latSet BE, t = (2 : ℚ) • w := by
    rintro ⟨w, hw, htw⟩
    apply h2uy0_not2E
    refine ⟨w - z₀, mem_latSet_sub hw hz₀_E, ?_⟩
    ext i; have hi := congrFun htw i; simp only [t, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  obtain ⟨BΛ, _, hBΛ_unim, _, hBΛ_iff, _⟩ :=
    neighbor_of_unimodular hBE_unim Nat.prime_two ht_E ht_not2E ⟨1, by rw [ht4]; norm_num⟩
  have hBΛ_orth : HasOrthBasis 8 8 BΛ := by
    rcases unimodular_rank_8 BΛ hBΛ_unim with horth | hH8
    · exact horth
    · exfalso
      have ht2_mem : ((1 : ℚ) / 2) • t ∈ latSet BΛ :=
        (hBΛ_iff _).mpr ⟨0, mem_latSet_zero BE, ⟨0, by simp⟩, 1, by simp⟩
      obtain ⟨m, hm⟩ := H8_all_norms_even hH8 _ ht2_mem
      have hnorm1 : ((1 : ℚ) / 2) • t ⬝ᵥ ((1 : ℚ) / 2) • t = 1 := by
        simp [smul_dotProduct, dotProduct_smul, ht4]; norm_num
      rw [hnorm1] at hm
      have hZ : 2 * m = 1 := by exact_mod_cast hm.symm
      omega
  obtain ⟨f, hf_mem, hf_orth⟩ := hBΛ_orth
  -- Every f a is orthogonal basis of Λ; prove Qᵀ x ⬝ᵥ f a is an ODD integer for ALL x, a!
  have hqf_odd : ∀ (a : Fin 8) (x : Fin (4 * k)), ∃ z : ℤ, Odd z ∧ Qᵀ x ⬝ᵥ f a = z := by
    intro a x
    rcases (hBΛ_iff (f a)).mp (hf_mem a) with ⟨wa, hwa_E, ⟨da, hda⟩, ca, hfa_eq⟩
    have hca_odd : Odd ca := by
      by_contra hev; rw [Int.not_odd_iff_even] at hev
      rcases hev with ⟨m, hm⟩
      have hfa_E : f a ∈ latSet BE := by
        have hrew : f a = wa + (m : ℚ) • t := by
          rw [hfa_eq, hm]; ext i; simp; ring
        rw [hrew]; exact mem_latSet_add hwa_E (mem_latSet_zsmul m ht_E)
      obtain ⟨r, hr⟩ := H8_all_norms_even hBE_H8 (f a) hfa_E
      have h1 := hf_orth a a; simp at h1; rw [h1] at hr
      have hZ : 2 * r = 1 := by exact_mod_cast hr.symm
      omega
    by_cases hx : inA x
    · have hux_E : u x ∈ latSet BE := hM₀_sub_E _ (AddSubgroup.subset_closure (Or.inl ⟨x, hx, rfl⟩))
      obtain ⟨c1, hc1⟩ := unimodular_dot_int hBE_unim hux_E hwa_E
      obtain ⟨c2, hc2⟩ := unimodular_dot_int hBE_unim hux_E hz₀_E
      rcases hG_AB x y₀ hx hy₀_notA with ⟨m, hm⟩
      refine ⟨2 * c1 + ca * (2 * m + 1 + 2 * c2), ?_, ?_⟩
      · rcases hca_odd with ⟨q, hq⟩
        exact ⟨c1 + q * (2 * m + 1 + 2 * c2) + m + c2, by rw [hq]; ring⟩
      · have hqx : Qᵀ x = (2 : ℚ) • u x := by ext i; simp [u]
        have huxt : u x ⬝ᵥ t = (2 * m + 1 : ℚ) + (2 : ℚ) * c2 := by
          simp only [t, dotProduct_add, dotProduct_smul, smul_eq_mul, hu_dot, hm, hc2]
          push_cast; ring
        have h2a : ((2 : ℚ) • u x) ⬝ᵥ wa = (2 : ℚ) * (c1 : ℚ) := by
          rw [smul_dotProduct, smul_eq_mul, hc1]
        have h2b : ((2 : ℚ) • u x) ⬝ᵥ t = (2 : ℚ) * (u x ⬝ᵥ t) := by
          rw [smul_dotProduct, smul_eq_mul]
        rw [hqx, hfa_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          h2a, h2b, huxt]
        push_cast; ring
    · have hdiff_E : u x - u y₀ ∈ latSet BE :=
        hM₀_sub_E _ (AddSubgroup.subset_closure (Or.inr (Or.inl ⟨x, hx, rfl⟩)))
      obtain ⟨c1, hc1⟩ := unimodular_dot_int hBE_unim hdiff_E hwa_E
      obtain ⟨c2, hc2⟩ := unimodular_dot_int hBE_unim hdiff_E hz₀_E
      rcases hG_BB x y₀ hx hy₀_notA with ⟨m, hm⟩
      obtain ⟨c3, hc3⟩ := unimodular_dot_int hBE_unim hz₀_E hwa_E
      -- Qᵀ x = 2 • (u x - u y₀) + t - 2 • z₀!
      have hqx : Qᵀ x = (2 : ℚ) • (u x - u y₀) + t - (2 : ℚ) • z₀ := by
        ext i; simp only [t, u, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hdifft : (u x - u y₀) ⬝ᵥ t = (2 : ℚ) * (m - 2 + c2) := by
        simp only [t, dotProduct_add, dotProduct_smul, sub_dotProduct, smul_eq_mul, hu_dot, hG_diag, hm, hc2]
        push_cast; ring
      have htfa : t ⬝ᵥ f a = (2 : ℚ) * (da + ca) := by
        rw [hfa_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          dotProduct_comm t wa, hda, ht4]
        push_cast; ring
      have hz0t : z₀ ⬝ᵥ t = (duz : ℚ) + (4 : ℚ) * dz := by
        simp only [t, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm z₀ ((2 : ℚ) • u y₀),
          hduz, hdz]
        ring
      have h2z0fa : (2 : ℚ) • z₀ ⬝ᵥ f a = (2 : ℚ) * c3 + (ca : ℚ) * ((duz : ℚ) + (4 : ℚ) * dz) := by
        rw [hfa_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_dotProduct,
          smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hc3, hz0t]
        ring
      refine ⟨2 * c1 + ca * (2 * (m - 2 + c2)) + 2 * (da + ca) - (2 * c3 + ca * (duz + 4 * dz)), ?_, ?_⟩
      · rcases hca_odd with ⟨q1, hq1⟩; rcases hduz_odd with ⟨q2, hq2⟩
        exact ⟨c1 + ca * (m - 2 + c2) + da + ca - c3 - ca * (2 * dz) - (2 * q1 * q2 + q1 + q2) - 1, by
          rw [hq1, hq2]; ring⟩
      · rw [hqx, sub_dotProduct, add_dotProduct, h2z0fa, htfa]
        have hterm1 : (2 : ℚ) • (u x - u y₀) ⬝ᵥ f a = (2 : ℚ) * c1 + (ca : ℚ) * ((2 : ℚ) * (m - 2 + c2)) := by
          rw [hfa_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_dotProduct,
            smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hc1, hdifft]
          ring
        rw [hterm1]; push_cast; ring
  have hf_pm : ∀ (a : Fin 8) (x : Fin (4 * k)), Qᵀ x ⬝ᵥ f a = 1 ∨ Qᵀ x ⬝ᵥ f a = -1 := by
    intro a x
    choose z hz_odd hz_eq using fun b => hqf_odd b x
    have hsum_sq : ∑ b : Fin 8, (z b) ^ 2 = (Fintype.card (Fin 8) : ℤ) := by
      have hF : Matrix.of f * (Matrix.of f)ᵀ = (1 : Matrix (Fin 8) (Fin 8) ℚ) := by
        ext i j; rw [mul_transpose_apply, mat_of_row, mat_of_row]; simpa [Matrix.one_apply] using hf_orth i j
      have hFtF : (Matrix.of f)ᵀ * Matrix.of f = (1 : Matrix (Fin 8) (Fin 8) ℚ) :=
        mul_eq_one_comm.mp hF
      have hexp : ∑ b : Fin 8, (Qᵀ x ⬝ᵥ f b) ^ 2 = Qᵀ x ⬝ᵥ Qᵀ x := by
        calc ∑ b : Fin 8, (Qᵀ x ⬝ᵥ f b) ^ 2
            = (Matrix.of f *ᵥ Qᵀ x) ⬝ᵥ (Matrix.of f *ᵥ Qᵀ x) := by
                simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, sq]
                refine Finset.sum_congr rfl fun b _ => by
                  have hc : (∑ i : Fin 8, Qᵀ x i * f b i) = ∑ i : Fin 8, f b i * Qᵀ x i :=
                    Finset.sum_congr rfl fun i _ => mul_comm _ _
                  rw [hc]
          _ = Qᵀ x ⬝ᵥ (((Matrix.of f)ᵀ * Matrix.of f) *ᵥ Qᵀ x) :=
                mulVec_dot_mulVec (Matrix.of f) (Qᵀ x) (Qᵀ x)
          _ = Qᵀ x ⬝ᵥ Qᵀ x := by rw [hFtF, Matrix.one_mulVec]
      have h8 : ∑ b : Fin 8, (z b : ℚ) ^ 2 = 8 := by
        simp_rw [← hz_eq]; rw [hexp, hq_dot, hG_diag]; norm_num
      have h8Z : ∑ b : Fin 8, (z b) ^ 2 = 8 := by exact_mod_cast h8
      simpa using h8Z
    rcases odd_sq_sum_eq_card hz_odd hsum_sq a with h1 | h1
    · left; rw [hz_eq a, h1]; norm_num
    · right; rw [hz_eq a, h1]; norm_num
  exact hadamard_of_pm_completion (by omega : (4 * k - 8) + 8 = 4 * k) H₁ hH₁_pm hH₁_gram Q hQ_gram hH₁Q f hf_orth hf_pm

set_option maxHeartbeats 800000 in
private lemma complete_r9_of_gram {k : ℕ} (hk : 3 ≤ k)
    (H₁ : Matrix (Fin (4 * k - 9)) (Fin (4 * k)) ℤ)
    (hH₁_pm : ∀ i x, H₁ i x = 1 ∨ H₁ i x = -1)
    (hH₁_row0 : ∀ x : Fin (4 * k), H₁ ⟨0, by omega⟩ x = 1)
    (hH₁_gram : H₁ * H₁ᵀ = ((4 * k : ℕ) : ℤ) • (1 : Matrix (Fin (4 * k - 9)) (Fin (4 * k - 9)) ℤ))
    (p : Fin (4 * k) → ℤ)
    (hp_pm : ∀ x, p x = 1 ∨ p x = -1)
    (hG_mod4 : ∀ x y : Fin (4 * k),
      (4 : ℤ) ∣ ((((4 * k : ℕ) : ℤ) • (1 : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ) - H₁ᵀ * H₁) x y - p x * p y))
    (hp_ne : (Finset.univ.filter (fun x : Fin (4 * k) => p x = -1)).card ≠ 2 * k) :
    ∃ M : Matrix (Fin (4 * k)) (Fin (4 * k)) ℝ, Hadamard.IsHadamard' M := by
  have hk1 : 1 ≤ k := by omega
  have hm_le : 4 * k - 9 ≤ 4 * k := by omega
  have hr9 : 4 * k - (4 * k - 9) = 9 := by omega
  let H₁Q : Matrix (Fin (4 * k - 9)) (Fin (4 * k)) ℚ := H₁.map (Int.cast : ℤ → ℚ)
  have hH₁Q_gram : H₁Q * H₁Qᵀ = ((4 * k : ℕ) : ℚ) • (1 : Matrix (Fin (4 * k - 9)) (Fin (4 * k - 9)) ℚ) := by
    ext i j
    have hij := congrArg (fun X : Matrix _ _ ℤ => (X i j : ℚ)) hH₁_gram
    simpa [H₁Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hij
  obtain ⟨Q0, hQ0_gram, hH₁Q0, hsumQ0⟩ := rational_orth_complement hk1 hm_le H₁Q hH₁Q_gram
  let Q : Matrix (Fin 9) (Fin (4 * k)) ℚ := Q0.submatrix (Fin.cast hr9.symm) id
  have hQ_gram : Q * Qᵀ = ((4 * k : ℕ) : ℚ) • (1 : Matrix (Fin 9) (Fin 9) ℚ) := by
    ext a b
    have h := congrArg (fun X : Matrix _ _ ℚ => X (Fin.cast hr9.symm a) (Fin.cast hr9.symm b)) hQ0_gram
    simpa [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] using h
  have hH₁Q : H₁Q * Qᵀ = 0 := by
    ext i a
    have h := congrArg (fun X : Matrix _ _ ℚ => X i (Fin.cast hr9.symm a)) hH₁Q0
    simpa [Q, Matrix.mul_apply, Matrix.transpose_apply] using h
  let G : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ :=
    ((4 * k : ℕ) : ℤ) • (1 : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ) - H₁ᵀ * H₁
  have hq_dot : ∀ x y : Fin (4 * k), Qᵀ x ⬝ᵥ Qᵀ y = (G x y : ℚ) := by
    intro x y
    have h := congrArg (fun X : Matrix _ _ ℚ => X x y) hsumQ0
    have hQeq : (Qᵀ * Q) x y = (Q0ᵀ * Q0) x y := by
      simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      exact Equiv.sum_comp (finCongr hr9.symm) (fun a => Q0 a x * Q0 a y)
    have hH1eq : (H₁Qᵀ * H₁Q) x y = ((H₁ᵀ * H₁) x y : ℚ) := by
      simp [H₁Q, Matrix.mul_apply, Matrix.transpose_apply]
    have h1 : Qᵀ x ⬝ᵥ Qᵀ y = (Qᵀ * Q) x y := by
      simp [dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
    rw [h1, hQeq]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
    simp only [G, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero]
    linarith [h, hH1eq]
  have hG_diag : ∀ x : Fin (4 * k), G x x = 9 := by
    intro x
    have hH : (H₁ᵀ * H₁) x x = ((4 * k - 9 : ℕ) : ℤ) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      have ht : ∀ i : Fin (4 * k - 9), H₁ i x * H₁ i x = 1 := fun i => by
        rcases hH₁_pm i x with h | h <;> simp [h]
      simp_rw [ht, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    simp only [G, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, mul_one,
      smul_eq_mul, hH]
    omega
  have hG_odd : ∀ x y : Fin (4 * k), Odd (G x y) := by
    intro x y
    rcases hG_mod4 x y with ⟨m, hm⟩
    change G x y - p x * p y = 4 * m at hm
    rcases hp_pm x with hx | hx <;> rcases hp_pm y with hy | hy
    · exact ⟨2 * m, by rw [hx, hy] at hm; omega⟩
    · exact ⟨2 * m - 1, by rw [hx, hy] at hm; omega⟩
    · exact ⟨2 * m - 1, by rw [hx, hy] at hm; omega⟩
    · exact ⟨2 * m, by rw [hx, hy] at hm; omega⟩
  -- Helper: if a unit vector u : Fin 9 → ℚ has Qᵀ x ⬝ᵥ u an odd integer for all x, append that ±1 row and call complete_r8_of_gram!
  have reduce_from_odd_unit : ∀ (u : Fin 9 → ℚ), u ⬝ᵥ u = 1 →
      (∀ x : Fin (4 * k), ∃ a : ℤ, Odd a ∧ Qᵀ x ⬝ᵥ u = a) →
      ∃ M : Matrix (Fin (4 * k)) (Fin (4 * k)) ℝ, Hadamard.IsHadamard' M := by
    intro u hu1 hu_odd
    choose a ha_odd ha_eq using hu_odd
    have hsum_sq : ∑ x : Fin (4 * k), (a x) ^ 2 = (Fintype.card (Fin (4 * k)) : ℤ) := by
      have hQ : ∑ x : Fin (4 * k), (a x : ℚ) ^ 2 = ((4 * k : ℕ) : ℚ) := by
        calc ∑ x : Fin (4 * k), (a x : ℚ) ^ 2
            = ∑ x : Fin (4 * k), (Qᵀ x ⬝ᵥ u) ^ 2 := by
                refine Finset.sum_congr rfl fun x _ => by rw [ha_eq x]
          _ = (Qᵀ *ᵥ u) ⬝ᵥ (Qᵀ *ᵥ u) := by
                simp only [dotProduct, Matrix.mulVec, sq]
          _ = u ⬝ᵥ ((Q * Qᵀ) *ᵥ u) := by
                simpa [Matrix.transpose_transpose] using mulVec_dot_mulVec Qᵀ u u
          _ = ((4 * k : ℕ) : ℚ) := by
                rw [hQ_gram, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
                  hu1, mul_one]
      have hZ : ∑ x : Fin (4 * k), (a x) ^ 2 = ((4 * k : ℕ) : ℤ) := by exact_mod_cast hQ
      simpa using hZ
    have ha_pm : ∀ x : Fin (4 * k), a x = 1 ∨ a x = -1 := odd_sq_sum_eq_card ha_odd hsum_sq
    have ha_orth_H₁ : ∀ i : Fin (4 * k - 9), ∑ x : Fin (4 * k), H₁ i x * a x = 0 := by
      intro i
      have h1 : (∑ x : Fin (4 * k), (H₁ i x : ℚ) * (a x : ℚ)) = 0 := by
        calc ∑ x : Fin (4 * k), (H₁ i x : ℚ) * (a x : ℚ)
            = ∑ x : Fin (4 * k), H₁Q i x * (Qᵀ x ⬝ᵥ u) := by
                refine Finset.sum_congr rfl fun x _ => by simp [H₁Q, ha_eq x]
          _ = ((H₁Q * Qᵀ) *ᵥ u) i := by
                simp only [Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
                  Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := by rw [hH₁Q, Matrix.zero_mulVec]; rfl
      exact_mod_cast h1
    -- Append row a to H₁ to form H₁' : Matrix (Fin (4 * k - 8)) (Fin (4 * k)) ℤ!
    have hsucc : (4 * k - 9) + 1 = 4 * k - 8 := by omega
    let H₁' : Matrix (Fin (4 * k - 8)) (Fin (4 * k)) ℤ :=
      Matrix.of fun i x =>
        if hi : i.val < 4 * k - 9 then H₁ ⟨i.val, hi⟩ x else a x
    have hH₁'_pm : ∀ i x, H₁' i x = 1 ∨ H₁' i x = -1 := fun i x => by
      simp only [H₁', Matrix.of_apply]; split_ifs with hi
      · exact hH₁_pm ⟨i.val, hi⟩ x
      · exact ha_pm x
    have hH₁'_gram : H₁' * H₁'ᵀ = ((4 * k : ℕ) : ℤ) • (1 : Matrix (Fin (4 * k - 8)) (Fin (4 * k - 8)) ℤ) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, H₁', Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      by_cases hi : i.val < 4 * k - 9
      · by_cases hj : j.val < 4 * k - 9
        · simp only [hi, hj, ↓reduceDIte]
          have h := congrArg (fun X : Matrix _ _ ℤ => X ⟨i.val, hi⟩ ⟨j.val, hj⟩) hH₁_gram
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] using h
        · have hne : i ≠ j := fun h => hj (by rw [← h]; exact hi)
          simp only [hi, hj, ↓reduceDIte, hne, ↓reduceIte, mul_zero]
          exact ha_orth_H₁ ⟨i.val, hi⟩
      · by_cases hj : j.val < 4 * k - 9
        · have hne : i ≠ j := fun h => hi (by rw [h]; exact hj)
          simp only [hi, hj, ↓reduceDIte, hne, ↓reduceIte, mul_zero]
          simpa [mul_comm] using ha_orth_H₁ ⟨j.val, hj⟩
        · have heq : i = j := Fin.ext (by omega)
          simp only [hi, hj, ↓reduceDIte, heq, ↓reduceIte, mul_one]
          have h1 : ∀ x : Fin (4 * k), a x * a x = 1 := fun x => by rcases ha_pm x with h | h <;> simp [h]
          simp_rw [h1]; simp
    -- Show ∃ x y, ¬ 4 ∣ G' x y using hp_ne!
    have hex_mod4 : ∃ x y : Fin (4 * k),
        ¬ (4 : ℤ) ∣ ((((4 * k : ℕ) : ℤ) • (1 : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ) - H₁'ᵀ * H₁') x y) := by
      by_contra hall
      push_neg at hall
      have hG'_eq : ∀ x y : Fin (4 * k),
          (((4 * k : ℕ) : ℤ) • (1 : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ) - H₁'ᵀ * H₁') x y =
          G x y - a x * a y := by
        intro x y
        have hH : (H₁'ᵀ * H₁') x y = (H₁ᵀ * H₁) x y + a x * a y := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          have hlast : (⟨4 * k - 9, by omega⟩ : Fin (4 * k - 8)) ∈ Finset.univ := Finset.mem_univ _
          rw [← Finset.add_sum_erase _ _ hlast, add_comm]
          congr 1
          · symm
            refine Finset.sum_bij (fun i _ => (⟨i.val, by omega⟩ : Fin (4 * k - 8))) ?_ ?_ ?_ ?_
            · intro i _
              exact Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
            · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
            · intro j hj
              have hjne : j.val ≠ 4 * k - 9 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
              exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
            · intro i _; simp [H₁', i.isLt]
          · simp [H₁']
        simp only [G, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hH]
        ring
      have hap : ∀ x y : Fin (4 * k), a x * a y = p x * p y := by
        intro x y
        have h1 := hall x y; rw [hG'_eq] at h1
        have h2 := hG_mod4 x y
        have h3 : (4 : ℤ) ∣ p x * p y - a x * a y := by
          rcases h1 with ⟨q1, hq1⟩; rcases h2 with ⟨q2, hq2⟩
          exact ⟨q1 - q2, by linarith⟩
        rcases ha_pm x with hax | hax <;> rcases ha_pm y with hay | hay <;>
          rcases hp_pm x with hpx | hpx <;> rcases hp_pm y with hpy | hpy <;>
          (simp [hax, hay, hpx, hpy] at h3 ⊢; try omega)
      -- Since row 0 of H₁ is all-1s, ∑ a x = 0 ⇒ #{x | a x = -1} = 2 * k!
      have hsum_a : ∑ x : Fin (4 * k), a x = 0 := by
        simpa [hH₁_row0] using ha_orth_H₁ ⟨0, by omega⟩
      have ha_neg_card : (Finset.univ.filter (fun x : Fin (4 * k) => a x = -1)).card = 2 * k := by
        have h1 : ∑ x : Fin (4 * k), (1 - 2 * (if a x = -1 then (1 : ℤ) else 0)) = 0 := by
          trans (∑ x : Fin (4 * k), a x)
          · exact Finset.sum_congr rfl fun x _ => by rcases ha_pm x with h | h <;> simp [h]
          · exact hsum_a
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, mul_one, Finset.sum_boole] at h1
        omega
      let x₀ : Fin (4 * k) := ⟨0, by omega⟩
      have heq_or_neg : (∀ x, p x = a x) ∨ (∀ x, p x = -a x) := by
        by_cases h0 : p x₀ = a x₀
        · left; intro x
          have h := hap x x₀
          rw [h0] at h
          rcases ha_pm x₀ with hax0 | hax0 <;> rw [hax0] at h <;> linarith
        · right; intro x
          have h := hap x x₀
          have hneg : p x₀ = -a x₀ := by
            rcases ha_pm x₀ with hax0 | hax0 <;> rcases hp_pm x₀ with hpx0 | hpx0 <;> omega
          rw [hneg] at h
          rcases ha_pm x₀ with hax0 | hax0 <;> rw [hax0] at h <;> linarith
      apply hp_ne
      rcases heq_or_neg with h | h
      · simpa [h] using ha_neg_card
      · have hcomp : Finset.univ.filter (fun x : Fin (4 * k) => p x = -1) =
            Finset.univ.filter (fun x : Fin (4 * k) => ¬ a x = -1) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, h x]
          rcases ha_pm x with hax | hax <;> simp [hax]
        rw [hcomp]
        have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun x : Fin (4 * k) => a x = -1)
        simp only [Finset.card_fin, ha_neg_card] at htot
        omega
    exact complete_r8_of_gram (by omega : 2 ≤ k) H₁' hH₁'_pm hH₁'_gram hex_mod4
  -- Embed L₀ = closure {Qᵀ x} into a rank-9 unimodular lattice B!
  let L₀ : AddSubgroup (Fin 9 → ℚ) := AddSubgroup.closure (Set.range fun x : Fin (4 * k) => Qᵀ x)
  have hL₀_dot_int : ∀ v₁ ∈ L₀, ∀ v₂ ∈ L₀, ∃ c : ℤ, v₁ ⬝ᵥ v₂ = c := by
    intro v₁ hv₁
    refine AddSubgroup.closure_induction (p := fun v₁ _ => ∀ v₂ ∈ L₀, ∃ c : ℤ, v₁ ⬝ᵥ v₂ = c) ?_ ?_ ?_ ?_ hv₁
    · rintro _ ⟨x, rfl⟩ v₂ hv₂
      refine AddSubgroup.closure_induction (p := fun v₂ _ => ∃ c : ℤ, Qᵀ x ⬝ᵥ v₂ = c) ?_ ?_ ?_ ?_ hv₂
      · rintro _ ⟨y, rfl⟩; exact ⟨G x y, hq_dot x y⟩
      · exact ⟨0, by simp⟩
      · rintro a b _ _ ⟨ca, hca⟩ ⟨cb, hcb⟩; exact ⟨ca + cb, by rw [dotProduct_add, hca, hcb]; push_cast; ring⟩
      · rintro a _ ⟨ca, hca⟩; exact ⟨-ca, by rw [dotProduct_neg, hca]; push_cast; ring⟩
    · intro _ _; exact ⟨0, by simp⟩
    · rintro a b _ _ iha ihb v₂ hv₂
      rcases iha v₂ hv₂ with ⟨ca, hca⟩; rcases ihb v₂ hv₂ with ⟨cb, hcb⟩
      exact ⟨ca + cb, by rw [add_dotProduct, hca, hcb]; push_cast; ring⟩
    · rintro a _ iha v₂ hv₂
      rcases iha v₂ hv₂ with ⟨ca, hca⟩
      exact ⟨-ca, by rw [neg_dotProduct, hca]; push_cast; ring⟩
  let mQ : ℕ := ∏ r : Fin 9 × Fin (4 * k), (Q r.1 r.2).den
  have hmQ_pos : 0 < mQ := Finset.prod_pos fun r _ => (Q r.1 r.2).pos
  have hL₀_hi : ∀ v ∈ L₀, ∀ i : Fin 9, ∃ z : ℤ, (mQ : ℚ) * v i = z := by
    intro v hv
    refine AddSubgroup.closure_induction (p := fun v _ => ∀ i : Fin 9, ∃ z : ℤ, (mQ : ℚ) * v i = z) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨x, rfl⟩ i
      have hdvd : (Q i x).den ∣ mQ := Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, x))
      rcases hdvd with ⟨c, hc⟩
      refine ⟨(Q i x).num * (c : ℤ), ?_⟩
      have hq : Q i x = ((Q i x).num : ℚ) / ((Q i x).den : ℚ) := (Rat.num_div_den (Q i x)).symm
      have hden : ((Q i x).den : ℚ) ≠ 0 := by exact_mod_cast (Q i x).pos.ne'
      simp only [Matrix.transpose_apply]; conv_lhs => rw [hq, hc]
      push_cast; field_simp [hden]
    · intro i; exact ⟨0, by simp⟩
    · rintro a b _ _ iha ihb i
      rcases iha i with ⟨za, hza⟩; rcases ihb i with ⟨zb, hzb⟩
      exact ⟨za + zb, by simp only [Pi.add_apply, mul_add, hza, hzb, Int.cast_add]⟩
    · rintro a _ iha i
      rcases iha i with ⟨za, hza⟩
      exact ⟨-za, by simp only [Pi.neg_apply, mul_neg, hza, Int.cast_neg]⟩
  obtain ⟨B0, hB0_det, hB0_iff⟩ := span_of_cols_has_basis hk1 Q hQ_gram L₀
    (fun x => AddSubgroup.subset_closure ⟨x, rfl⟩) mQ hmQ_pos hL₀_hi
  have hB0_int : ∀ i j : Fin 9, ∃ c : ℤ, (B0 * B0ᵀ) i j = c := fun i j => by
    rw [mul_transpose_apply]
    exact hL₀_dot_int (B0 i) ((hB0_iff _).mpr (mem_latSet_row B0 i))
      (B0 j) ((hB0_iff _).mpr (mem_latSet_row B0 j))
  obtain ⟨B, hB_unim, hL₀_sub_B, _⟩ := unimodular_embedding_of_basis B0 hB0_det hB0_int
  have hq_in_B : ∀ x : Fin (4 * k), Qᵀ x ∈ latSet B := fun x =>
    hL₀_sub_B ((hB0_iff _).mp (AddSubgroup.subset_closure ⟨x, rfl⟩))
  -- Rank 9 unimodular lattice splits off a unit vector u → B' of rank 8 is either ℤ^8 or H_8!
  obtain ⟨u, hu_mem, hu1⟩ := unimodular_rank_9_unit B hB_unim
  obtain ⟨B', hB'_unim, hB'_orth, hB'_sub, hB'_iff⟩ := unimodular_split_unit hB_unim hu_mem hu1
  rcases unimodular_rank_8 B' hB'_unim with horth8 | hH8
  · -- Case ℤ^9: build orthonormal basis e : Fin 9 → Fin 9 → ℚ with Qᵀ x ⬝ᵥ e i ∈ ℤ!
    obtain ⟨e', he'_mem, he'_orth⟩ := horth8
    have he'_u : ∀ i : Fin 8, e' i ⬝ᵥ u = 0 := by
      intro i; rcases he'_mem i with ⟨z, hz⟩; rw [hz]
      simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ => ?_
      have : (∑ l : Fin 9, (z j : ℚ) * B' j l * u l) = (z j : ℚ) * (B' j ⬝ᵥ u) := by
        simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      rw [this, hB'_orth j, mul_zero]
    let e0 : Fin 9 → Fin 9 → ℚ := Fin.cases u e'
    have he0_orth : ∀ i j : Fin 9, e0 i ⬝ᵥ e0 j = if i = j then 1 else 0 := by
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp [e0, hu1]
        · simp [e0, dotProduct_comm u (e' j'), he'_u j', Ne.symm (Fin.succ_ne_zero j')]
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp [e0, he'_u i']
        · simpa [e0, Fin.succ_inj] using he'_orth i' j'
    have he0_int : ∀ (x : Fin (4 * k)) (i : Fin 9), ∃ c : ℤ, Qᵀ x ⬝ᵥ e0 i = c := by
      intro x i
      refine Fin.cases ?_ (fun i' => ?_) i
      · exact unimodular_dot_int hB_unim (hq_in_B x) hu_mem
      · exact unimodular_dot_int hB_unim (hq_in_B x) (hB'_sub _ (he'_mem i'))
    -- Strong induction on deficit = 4 * k - #{x | ∀ i, Qᵀ x ⬝ᵥ e i = ±1}!
    suffices hstep : ∀ d : ℕ, ∀ (e : Fin 9 → Fin 9 → ℚ),
        (∀ i j : Fin 9, e i ⬝ᵥ e j = if i = j then 1 else 0) →
        (∀ (x : Fin (4 * k)) (i : Fin 9), ∃ c : ℤ, Qᵀ x ⬝ᵥ e i = c) →
        4 * k - (Finset.univ.filter (fun x : Fin (4 * k) =>
          ∀ i : Fin 9, Qᵀ x ⬝ᵥ e i = 1 ∨ Qᵀ x ⬝ᵥ e i = -1)).card = d →
        ∃ M : Matrix (Fin (4 * k)) (Fin (4 * k)) ℝ, Hadamard.IsHadamard' M by
      exact hstep _ e0 he0_orth he0_int rfl
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro e he_orth he_int hd
      choose c hc using he_int
      let S9 := Finset.univ.filter (fun x : Fin (4 * k) =>
        ∀ i : Fin 9, Qᵀ x ⬝ᵥ e i = 1 ∨ Qᵀ x ⬝ᵥ e i = -1)
      change 4 * k - S9.card = d at hd
      have hE_orth : (Matrix.of e)ᵀ * Matrix.of e = (1 : Matrix (Fin 9) (Fin 9) ℚ) := by
        apply mul_eq_one_comm.mp
        ext i j; rw [mul_transpose_apply, mat_of_row, mat_of_row]; simpa [Matrix.one_apply] using he_orth i j
      have hc_dot : ∀ x y : Fin (4 * k), ∑ i : Fin 9, c x i * c y i = G x y := by
        intro x y
        have h1 : ∑ i : Fin 9, (c x i : ℚ) * (c y i : ℚ) = (G x y : ℚ) := by
          rw [← hq_dot x y]
          calc ∑ i : Fin 9, (c x i : ℚ) * (c y i : ℚ)
              = (Matrix.of e *ᵥ Qᵀ x) ⬝ᵥ (Matrix.of e *ᵥ Qᵀ y) := by
                  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
                  refine Finset.sum_congr rfl fun i _ => by
                    have hcx : (∑ j : Fin 9, e i j * Qᵀ x j) = (c x i : ℚ) := by
                      rw [← hc x i]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
                    have hcy : (∑ j : Fin 9, e i j * Qᵀ y j) = (c y i : ℚ) := by
                      rw [← hc y i]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
                    rw [hcx, hcy]
            _ = Qᵀ x ⬝ᵥ (((Matrix.of e)ᵀ * Matrix.of e) *ᵥ Qᵀ y) :=
                  mulVec_dot_mulVec (Matrix.of e) (Qᵀ x) (Qᵀ y)
            _ = Qᵀ x ⬝ᵥ Qᵀ y := by rw [hE_orth, Matrix.one_mulVec]
        exact_mod_cast h1
      have hc_sq : ∀ x : Fin (4 * k), ∑ i : Fin 9, (c x i) ^ 2 = 9 := fun x => by
        simpa [sq, hG_diag x] using hc_dot x x
      by_cases hd0 : d = 0
      · have hS9_all : ∀ x : Fin (4 * k), x ∈ S9 := by
          have hcard_le : S9.card ≤ 4 * k := by simpa using Finset.card_le_univ S9
          have hcard_eq : S9.card = 4 * k := by omega
          intro x
          by_contra hx
          have hlt : S9.card < (Finset.univ : Finset (Fin (4 * k))).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => hx (h ▸ Finset.mem_univ x)⟩)
          simp at hlt; omega
        exact hadamard_of_pm_completion (by omega : (4 * k - 9) + 9 = 4 * k)
          H₁ hH₁_pm hH₁_gram Q hQ_gram hH₁Q e he_orth
          (fun i x => (Finset.mem_filter.mp (hS9_all x)).2 i)
      · -- ∃ x₀ ∉ S9!
        have hex_not : ∃ x₀ : Fin (4 * k), x₀ ∉ S9 := by
          by_contra hall; push_neg at hall
          have hS9_univ : S9 = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
          rw [hS9_univ, Finset.card_fin] at hd; omega
        rcases hex_not with ⟨x₀, hx₀_not⟩
        let V := Finset.univ.filter (fun i : Fin 9 => Odd (c x₀ i))
        have hV_mod4 : V.card % 4 = 1 := by
          have hsum_mod4 : (∑ i : Fin 9, (c x₀ i) ^ 2) % 4 = (V.card : ℤ) % 4 := by
            have hV_sum : (V.card : ℤ) = ∑ i : Fin 9, (if Odd (c x₀ i) then (1 : ℤ) else 0) := by
              simp [V, Finset.sum_boole]
            have hdvd : (4 : ℤ) ∣ (∑ i : Fin 9, (c x₀ i) ^ 2) - (V.card : ℤ) := by
              rw [hV_sum, ← Finset.sum_sub_distrib]
              refine Finset.dvd_sum fun i _ => ?_
              by_cases ho : Odd (c x₀ i)
              · rw [if_pos ho]; rcases ho with ⟨m, hm⟩; exact ⟨m ^ 2 + m, by rw [hm]; ring⟩
              · rw [if_neg ho]; rw [Int.not_odd_iff_even] at ho; rcases ho with ⟨m, hm⟩
                exact ⟨m ^ 2, by rw [hm]; ring⟩
            exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
          rw [hc_sq x₀] at hsum_mod4
          omega
        have hV_le9 : V.card ≤ 9 := by simpa using Finset.card_le_univ V
        have hV_ne9 : V.card ≠ 9 := by
          intro h9
          have hall_odd : ∀ i : Fin 9, Odd (c x₀ i) := by
            intro i
            have hV_univ : V = Finset.univ := Finset.eq_univ_of_card V (by simpa using h9)
            exact (Finset.mem_filter.mp (show i ∈ V by rw [hV_univ]; exact Finset.mem_univ i)).2
          have hpm := odd_sq_sum_eq_card hall_odd (by simpa using hc_sq x₀)
          apply hx₀_not
          simp only [S9, Finset.mem_filter, Finset.mem_univ, true_and]
          intro i; rw [hc x₀ i]
          rcases hpm i with h | h <;> [left; right] <;> simp [h]
        have hV_15 : V.card = 1 ∨ V.card = 5 := by omega
        rcases hV_15 with hV1 | hV5
        · -- Subcase |V| = 1: unique odd coordinate i₀ has c x i₀ ODD for ALL x → reduce_from_odd_unit!
          obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hV1
          apply reduce_from_odd_unit (e i₀) (by simpa using he_orth i₀ i₀)
          intro x
          refine ⟨c x i₀, ?_, hc x i₀⟩
          have hG_x := hG_odd x x₀
          rw [← hc_dot x x₀] at hG_x
          have hother : ∀ i ∈ Finset.univ.erase i₀, Even (c x i * c x₀ i) := by
            intro i hi
            have hi_notV : i ∉ V := by simp [hi₀_eq, Finset.ne_of_mem_erase hi]
            have hi_ev : Even (c x₀ i) := by
              rw [← Int.not_odd_iff_even]
              exact fun ho => hi_notV (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ho⟩)
            rcases hi_ev with ⟨m, hm⟩; exact ⟨c x i * m, by rw [hm]; ring⟩
          have hsum_ev : Even (∑ i ∈ Finset.univ.erase i₀, c x i * c x₀ i) := by
            have hdvd : (2 : ℤ) ∣ ∑ i ∈ Finset.univ.erase i₀, c x i * c x₀ i :=
              Finset.dvd_sum fun i hi => by rcases hother i hi with ⟨m, hm⟩; exact ⟨m, by omega⟩
            rcases hdvd with ⟨t, ht⟩; exact ⟨t, by omega⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hG_x
          have hodd_prod : Odd (c x i₀ * c x₀ i₀) := by
            rcases hG_x with ⟨m1, hm1⟩; rcases hsum_ev with ⟨m2, hm2⟩; exact ⟨m1 - m2, by omega⟩
          by_contra hev; rw [Int.not_odd_iff_even] at hev
          rcases hev with ⟨m, hm⟩; rcases hodd_prod with ⟨q, hq⟩
          have : 2 * (m * c x₀ i₀) = 2 * q + 1 := by rw [← hq, hm]; ring
          omega
        · -- Subcase |V| = 5: W = Vᶜ has card 4; c x₀ is ±1 on V and (±2, 0, 0, 0) on W!
          let W := Vᶜ
          have hW_card : W.card = 4 := by
            have := Finset.card_compl V; change W.card = _ at this; simp only [Fintype.card_fin] at this; omega
          -- On V, c x₀ i ∈ {±1}; on W, ∑ (c x₀ i)^2 = 4 so ∃! w₀ ∈ W with |c x₀ w₀| = 2 and others 0!
          have hV_sq_ge : (5 : ℤ) ≤ ∑ i ∈ V, (c x₀ i) ^ 2 := by
            calc (5 : ℤ) = ∑ _i ∈ V, (1 : ℤ) := by rw [Finset.sum_const, hV5]; norm_num
              _ ≤ ∑ i ∈ V, (c x₀ i) ^ 2 := Finset.sum_le_sum fun i hi =>
                  odd_sq_ge1 (Finset.mem_filter.mp hi).2
          have hW_sq_eq4 : ∑ i ∈ W, (c x₀ i) ^ 2 = 4 := by
            have hsplit : ∑ i ∈ V, (c x₀ i) ^ 2 + ∑ i ∈ W, (c x₀ i) ^ 2 = 9 := by
              rw [Finset.sum_add_sum_compl V, hc_sq x₀]
            have hW_div4 : (4 : ℤ) ∣ ∑ i ∈ W, (c x₀ i) ^ 2 := by
              refine Finset.dvd_sum fun i hi => ?_
              have hi_ev : Even (c x₀ i) := by
                rw [← Int.not_odd_iff_even]
                exact fun ho => (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ho⟩)
              rcases hi_ev with ⟨m, hm⟩; exact ⟨m ^ 2, by rw [hm]; ring⟩
            have hW_ne0 : ∑ i ∈ W, (c x₀ i) ^ 2 ≠ 0 := by
              intro h0
              -- If W is all 0, then ∑_{i ∈ V} (c x₀ i)^2 = 9 with 5 odd squares: one ≥ 9, others ≥ 1 ⇒ ≥ 13, impossible!
              have hV9 : ∑ i ∈ V, (c x₀ i) ^ 2 = 9 := by omega
              have hex_gt1 : ∃ i ∈ V, (c x₀ i) ^ 2 ≥ 9 := by
                by_contra hall; push_neg at hall
                have hle5 : ∑ i ∈ V, (c x₀ i) ^ 2 ≤ 5 := by
                  calc ∑ i ∈ V, (c x₀ i) ^ 2 ≤ ∑ _i ∈ V, (1 : ℤ) := Finset.sum_le_sum fun i hi =>
                        odd_sq_lt9_le1 (Finset.mem_filter.mp hi).2 (hall i hi)
                    _ = 5 := by rw [Finset.sum_const, hV5]; norm_num
                omega
              rcases hex_gt1 with ⟨i1, hi1, hi1_9⟩
              have hrest : (4 : ℤ) ≤ ∑ i ∈ V.erase i1, (c x₀ i) ^ 2 := by
                calc (4 : ℤ) = ∑ _i ∈ V.erase i1, (1 : ℤ) := by
                      rw [Finset.sum_const, Finset.card_erase_of_mem hi1, hV5]; norm_num
                  _ ≤ ∑ i ∈ V.erase i1, (c x₀ i) ^ 2 := Finset.sum_le_sum fun i hi =>
                      odd_sq_ge1 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
              have hsp := (Finset.add_sum_erase (s := V) (f := fun i => (c x₀ i) ^ 2) hi1).symm
              omega
            rcases hW_div4 with ⟨q, hq⟩
            have hW_nn : 0 ≤ ∑ i ∈ W, (c x₀ i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
            omega
          have hV_pm : ∀ i ∈ V, c x₀ i = 1 ∨ c x₀ i = -1 := by
            have hV_sq5 : ∑ i ∈ V, (c x₀ i) ^ 2 = 5 := by
              have hsplit : ∑ i ∈ V, (c x₀ i) ^ 2 + ∑ i ∈ W, (c x₀ i) ^ 2 = 9 := by
                rw [Finset.sum_add_sum_compl V, hc_sq x₀]
              omega
            intro i₀ hi₀
            have hge1 : ∀ i ∈ V, (1 : ℤ) ≤ (c x₀ i) ^ 2 := fun i hi => odd_sq_ge1 (Finset.mem_filter.mp hi).2
            have hrest : (4 : ℤ) ≤ ∑ i ∈ V.erase i₀, (c x₀ i) ^ 2 := by
              calc (4 : ℤ) = ∑ _i ∈ V.erase i₀, (1 : ℤ) := by
                    rw [Finset.sum_const, Finset.card_erase_of_mem hi₀, hV5]; norm_num
                _ ≤ ∑ i ∈ V.erase i₀, (c x₀ i) ^ 2 := Finset.sum_le_sum fun i hi =>
                    hge1 i (Finset.mem_of_mem_erase hi)
            have hsp := (Finset.add_sum_erase (s := V) (f := fun i => (c x₀ i) ^ 2) hi₀).symm
            have hle1 : (c x₀ i₀) ^ 2 ≤ 1 := by linarith only [hV_sq5, hrest, hsp]
            exact int_eq_pm1_of_sq_eq_one (le_antisymm hle1 (hge1 i₀ hi₀))
          have hex_w₀ : ∃ w₀ ∈ W, (c x₀ w₀ = 2 ∨ c x₀ w₀ = -2) ∧ ∀ j ∈ W, j ≠ w₀ → c x₀ j = 0 := by
            have hex_nz : ∃ w₀ ∈ W, c x₀ w₀ ≠ 0 := by
              by_contra hall; push_neg at hall
              have h0 : ∑ i ∈ W, (c x₀ i) ^ 2 = 0 := Finset.sum_eq_zero fun i hi => by simp [hall i hi]
              omega
            rcases hex_nz with ⟨w₀, hw₀, hw₀_nz⟩
            have hw₀_ev : Even (c x₀ w₀) := by
              rw [← Int.not_odd_iff_even]
              exact fun ho => (Finset.mem_compl.mp hw₀) (Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, ho⟩)
            have hw₀_sq4 : (c x₀ w₀) ^ 2 = 4 := by
              have hge4 : (4 : ℤ) ≤ (c x₀ w₀) ^ 2 := even_ne_zero_sq_ge4 hw₀_ev hw₀_nz
              have hle4 : (c x₀ w₀) ^ 2 ≤ 4 := by
                rw [← hW_sq_eq4]
                exact Finset.single_le_sum (fun i _ => sq_nonneg (c x₀ i)) hw₀
              omega
            refine ⟨w₀, hw₀, int_eq_pm2_of_sq_eq_four hw₀_sq4, ?_⟩
            intro j hj hne
            have hrest0 : ∑ i ∈ W.erase w₀, (c x₀ i) ^ 2 = 0 := by
              have hsp := Finset.add_sum_erase (s := W) (f := fun i => (c x₀ i) ^ 2) hw₀
              omega
            have hle : (c x₀ j) ^ 2 ≤ 0 := by
              rw [← hrest0]
              exact Finset.single_le_sum (fun i _ => sq_nonneg (c x₀ i)) (Finset.mem_erase.mpr ⟨hne, hj⟩)
            exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg (c x₀ j)))
          rcases hex_w₀ with ⟨w₀, hw₀_W, hw₀_pm2, hW_zero⟩
          -- For EVERY x, ∑_{i ∈ W} c x i is EVEN!
          have hW_sum_even : ∀ x : Fin (4 * k), Even (∑ i ∈ W, c x i) := by
            intro x
            have hV_odd : Odd (∑ i ∈ V, c x i) := by
              have hG := hG_odd x x₀
              rw [← hc_dot x x₀, ← Finset.sum_add_sum_compl V] at hG
              have hW_ev : Even (∑ i ∈ W, c x i * c x₀ i) := by
                have hdvd : (2 : ℤ) ∣ ∑ i ∈ W, c x i * c x₀ i := Finset.dvd_sum fun i hi => by
                  by_cases hiw : i = w₀
                  · rw [hiw]; rcases hw₀_pm2 with h | h <;> rw [h] <;> [exact ⟨c x w₀, by ring⟩; exact ⟨-c x w₀, by ring⟩]
                  · rw [hW_zero i hi hiw, mul_zero]; exact dvd_zero 2
                rcases hdvd with ⟨t, ht⟩; exact ⟨t, by omega⟩
              have hV_par : (2 : ℤ) ∣ (∑ i ∈ V, c x i * c x₀ i) - (∑ i ∈ V, c x i) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.dvd_sum fun i hi => ?_
                rcases hV_pm i hi with h | h <;> rw [h]
                · simp
                · exact ⟨-c x i, by ring⟩
              rcases hG with ⟨m1, hm1⟩; rcases hW_ev with ⟨m2, hm2⟩; rcases hV_par with ⟨m3, hm3⟩
              change ∑ i ∈ V, c x i * c x₀ i + ∑ i ∈ W, c x i * c x₀ i = 2 * m1 + 1 at hm1
              exact ⟨m1 - m2 - m3, by omega⟩
            have hall_odd : Odd (∑ i : Fin 9, c x i) := by
              have hpar : (2 : ℤ) ∣ (∑ i : Fin 9, (c x i) ^ 2) - (∑ i : Fin 9, c x i) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.dvd_sum fun i _ => ?_
                rcases Int.even_or_odd (c x i) with ⟨m, hm⟩ | ⟨m, hm⟩
                · exact ⟨2 * m ^ 2 - m, by rw [hm]; ring⟩
                · exact ⟨2 * m ^ 2 + m, by rw [hm]; ring⟩
              rw [hc_sq x] at hpar
              rcases hpar with ⟨t, ht⟩; exact ⟨4 - t, by omega⟩
            have hsplit : ∑ i ∈ V, c x i + ∑ i ∈ W, c x i = ∑ i : Fin 9, c x i :=
              Finset.sum_add_sum_compl V _
            rcases hV_odd with ⟨m1, hm1⟩; rcases hall_odd with ⟨m2, hm2⟩
            exact ⟨m2 - m1, by omega⟩
          -- For ALL x, y ∈ S9, ∏_{j ∈ W} c x j = ∏_{j ∈ W} c y j!
          have hS9_prod_const : ∀ x ∈ S9, ∀ y ∈ S9, ∏ j ∈ W, c x j = ∏ j ∈ W, c y j := by
            intro x hx y hy
            have hx_pm : ∀ i : Fin 9, c x i = 1 ∨ c x i = -1 := fun i => by
              have h := (Finset.mem_filter.mp hx).2 i
              rw [hc x i] at h; rcases h with h | h <;> [left; right] <;> exact_mod_cast h
            have hy_pm : ∀ i : Fin 9, c y i = 1 ∨ c y i = -1 := fun i => by
              have h := (Finset.mem_filter.mp hy).2 i
              rw [hc y i] at h; rcases h with h | h <;> [left; right] <;> exact_mod_cast h
            -- Compute G x x₀ mod 4, G y x₀ mod 4, and G x y mod 4!
            let kx := (V.filter (fun i => c x i ≠ c x₀ i)).card
            let ky := (V.filter (fun i => c y i ≠ c x₀ i)).card
            let kxy := (V.filter (fun i => c x i ≠ c y i)).card
            let mxy := (W.filter (fun j => c x j ≠ c y j)).card
            have hGxx0 : (4 : ℤ) ∣ G x x₀ - (3 - 2 * (kx : ℤ)) := by
              rw [← hc_dot x x₀, ← Finset.sum_add_sum_compl V]
              have hV_val : ∑ i ∈ V, c x i * c x₀ i = 5 - 2 * (kx : ℤ) := by
                have ht : ∀ i ∈ V, c x i * c x₀ i = 1 - 2 * (if c x i ≠ c x₀ i then (1 : ℤ) else 0) :=
                  fun i hi => by
                    rcases hx_pm i with h1 | h1 <;> rcases hV_pm i hi with h2 | h2 <;> simp [h1, h2]
                rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, ← Finset.mul_sum,
                  Finset.sum_const, hV5, Finset.sum_boole]
                simp only [kx, ky, nsmul_eq_mul, mul_one]; norm_num
              have hW_val : ∑ j ∈ W, c x j * c x₀ j = c x w₀ * c x₀ w₀ := by
                rw [← Finset.add_sum_erase _ _ hw₀_W]
                have h0 : ∑ j ∈ W.erase w₀, c x j * c x₀ j = 0 :=
                  Finset.sum_eq_zero fun j hj => by rw [hW_zero j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj), mul_zero]
                rw [h0, add_zero]
              rw [hV_val, hW_val]
              rcases hx_pm w₀ with h1 | h1 <;> rcases hw₀_pm2 with h2 | h2 <;> rw [h1, h2]
              · exact ⟨1, by ring⟩
              · exact ⟨0, by ring⟩
              · exact ⟨0, by ring⟩
              · exact ⟨1, by ring⟩
            have hGyx0 : (4 : ℤ) ∣ G y x₀ - (3 - 2 * (ky : ℤ)) := by
              rw [← hc_dot y x₀, ← Finset.sum_add_sum_compl V]
              have hV_val : ∑ i ∈ V, c y i * c x₀ i = 5 - 2 * (ky : ℤ) := by
                have ht : ∀ i ∈ V, c y i * c x₀ i = 1 - 2 * (if c y i ≠ c x₀ i then (1 : ℤ) else 0) :=
                  fun i hi => by
                    rcases hy_pm i with h1 | h1 <;> rcases hV_pm i hi with h2 | h2 <;> simp [h1, h2]
                rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, ← Finset.mul_sum,
                  Finset.sum_const, hV5, Finset.sum_boole]
                simp only [kx, ky, nsmul_eq_mul, mul_one]; norm_num
              have hW_val : ∑ j ∈ W, c y j * c x₀ j = c y w₀ * c x₀ w₀ := by
                rw [← Finset.add_sum_erase _ _ hw₀_W]
                have h0 : ∑ j ∈ W.erase w₀, c y j * c x₀ j = 0 :=
                  Finset.sum_eq_zero fun j hj => by rw [hW_zero j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj), mul_zero]
                rw [h0, add_zero]
              rw [hV_val, hW_val]
              rcases hy_pm w₀ with h1 | h1 <;> rcases hw₀_pm2 with h2 | h2 <;> rw [h1, h2]
              · exact ⟨1, by ring⟩
              · exact ⟨0, by ring⟩
              · exact ⟨0, by ring⟩
              · exact ⟨1, by ring⟩
            have hGxy_dir : G x y = 9 - 2 * (kxy : ℤ) - 2 * (mxy : ℤ) := by
              rw [← hc_dot x y, ← Finset.sum_add_sum_compl V]
              have hV_val : ∑ i ∈ V, c x i * c y i = 5 - 2 * (kxy : ℤ) := by
                have ht : ∀ i ∈ V, c x i * c y i = 1 - 2 * (if c x i ≠ c y i then (1 : ℤ) else 0) :=
                  fun i _ => by rcases hx_pm i with h1 | h1 <;> rcases hy_pm i with h2 | h2 <;> simp [h1, h2]
                rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, ← Finset.mul_sum,
                  Finset.sum_const, hV5, Finset.sum_boole]; simp only [kxy, nsmul_eq_mul, mul_one]; norm_num
              have hW_val : ∑ j ∈ W, c x j * c y j = 4 - 2 * (mxy : ℤ) := by
                have ht : ∀ j ∈ W, c x j * c y j = 1 - 2 * (if c x j ≠ c y j then (1 : ℤ) else 0) :=
                  fun j _ => by rcases hx_pm j with h1 | h1 <;> rcases hy_pm j with h2 | h2 <;> simp [h1, h2]
                rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, ← Finset.mul_sum,
                  Finset.sum_const, hW_card, Finset.sum_boole]; simp only [mxy, nsmul_eq_mul, mul_one]; norm_num
              rw [hV_val, hW_val]; ring
            -- G x y ≡ p x * p y = (p x * p x₀) * (p y * p x₀) ≡ G x x₀ * G y x₀ (mod 4)!
            have hG_prod4 : (4 : ℤ) ∣ G x y - G x x₀ * G y x₀ := by
              rcases hG_mod4 x y with ⟨q1, hq1⟩
              rcases hG_mod4 x x₀ with ⟨q2, hq2⟩
              rcases hG_mod4 y x₀ with ⟨q3, hq3⟩
              change G x y - p x * p y = 4 * q1 at hq1
              change G x x₀ - p x * p x₀ = 4 * q2 at hq2
              change G y x₀ - p y * p x₀ = 4 * q3 at hq3
              have hpx0 : p x₀ * p x₀ = 1 := by rcases hp_pm x₀ with h | h <;> simp [h]
              refine ⟨q1 - q2 * (p y * p x₀) - q3 * (p x * p x₀) - 4 * q2 * q3, ?_⟩
              have e1 : G x y = p x * p y + 4 * q1 := by linarith only [hq1]
              have e2 : G x x₀ = p x * p x₀ + 4 * q2 := by linarith only [hq2]
              have e3 : G y x₀ = p y * p x₀ + 4 * q3 := by linarith only [hq3]
              rw [e1, e2, e3]
              linear_combination -p x * p y * hpx0
            have hk_par : (2 : ℤ) ∣ (kxy : ℤ) - (kx : ℤ) - (ky : ℤ) := by
              have hs : (kxy : ℤ) - (kx : ℤ) - (ky : ℤ) =
                  ∑ i ∈ V, ((if c x i ≠ c y i then (1 : ℤ) else 0) -
                    (if c x i ≠ c x₀ i then (1 : ℤ) else 0) -
                    (if c y i ≠ c x₀ i then (1 : ℤ) else 0)) := by
                simp only [kxy, kx, ky, Finset.sum_sub_distrib, Finset.sum_boole]
              rw [hs]
              refine Finset.dvd_sum fun i hi => ?_
              rcases hx_pm i with h1 | h1 <;> rcases hy_pm i with h2 | h2 <;>
                rcases hV_pm i hi with h3 | h3 <;> simp [h1, h2, h3]
            have hmxy_even : Even mxy := by
              rcases hGxx0 with ⟨a1, ha1⟩; rcases hGyx0 with ⟨a2, ha2⟩
              rcases hG_prod4 with ⟨a3, ha3⟩; rcases hk_par with ⟨a4, ha4⟩
              have h4 : (4 : ℤ) ∣ 2 * (mxy : ℤ) := by
                have hcomb : 2 * (mxy : ℤ) = 9 - 2 * (kxy : ℤ) - G x y := by linarith only [hGxy_dir]
                refine ⟨-a4 + (kx : ℤ) + (ky : ℤ) - (kx : ℤ) * (ky : ℤ) - a3 -
                  a1 * (3 - 2 * (ky : ℤ)) - a2 * (3 - 2 * (kx : ℤ)) - 4 * a1 * a2, ?_⟩
                have e1 : G x x₀ = 3 - 2 * (kx : ℤ) + 4 * a1 := by linarith only [ha1]
                have e2 : G y x₀ = 3 - 2 * (ky : ℤ) + 4 * a2 := by linarith only [ha2]
                have e3 : G x y = G x x₀ * G y x₀ + 4 * a3 := by linarith only [ha3]
                rw [hcomb, e3, e1, e2]
                linear_combination -2 * ha4
              rcases h4 with ⟨t, ht⟩
              exact ⟨t.toNat, by omega⟩
            -- Since #{j ∈ W | c x j ≠ c y j} is even, ∏_{j ∈ W} c x j = ∏_{j ∈ W} c y j!
            have hprod_mul : (∏ j ∈ W, c x j) * (∏ j ∈ W, c y j) = (-1 : ℤ) ^ mxy := by
              rw [← Finset.prod_mul_distrib]
              have ht : ∀ j ∈ W, c x j * c y j = if c x j ≠ c y j then (-1 : ℤ) else 1 := fun j _ => by
                rcases hx_pm j with h1 | h1 <;> rcases hy_pm j with h2 | h2 <;> simp [h1, h2]
              rw [Finset.prod_congr rfl ht, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
                mul_one]
            rcases hmxy_even with ⟨t, ht⟩
            rw [ht, ← two_mul, pow_mul] at hprod_mul
            norm_num at hprod_mul
            have hpx : (∏ j ∈ W, c x j) = 1 ∨ (∏ j ∈ W, c x j) = -1 := by
              have hsq : (∏ j ∈ W, c x j) ^ 2 = 1 := by
                rw [← Finset.prod_pow]
                exact Finset.prod_eq_one fun j _ => by rcases hx_pm j with h | h <;> simp [h]
              exact int_eq_pm1_of_sq_eq_one hsq
            have hpy : (∏ j ∈ W, c y j) = 1 ∨ (∏ j ∈ W, c y j) = -1 := by
              have hsq : (∏ j ∈ W, c y j) ^ 2 = 1 := by
                rw [← Finset.prod_pow]
                exact Finset.prod_eq_one fun j _ => by rcases hy_pm j with h | h <;> simp [h]
              exact int_eq_pm1_of_sq_eq_one hsq
            rcases hpx with hx1 | hx1 <;> rcases hpy with hy1 | hy1 <;> rw [hx1, hy1] at hprod_mul ⊢ <;> omega
          -- Enumerate W = {w₀, w₁, w₂, w₃} and apply (1/2) H₄ diag(1, 1, 1, σ) where σ = -∏_{W} c x₁ (or 1)!
          have hW_er_card : (W.erase w₀).card = 3 := by
            rw [Finset.card_erase_of_mem hw₀_W, hW_card]
          obtain ⟨w₁, w₂, w₃, hw12, hw13, hw23, hW_er_eq⟩ := Finset.card_eq_three.mp hW_er_card
          have hw1_er : w₁ ∈ W.erase w₀ := by rw [hW_er_eq]; simp
          have hw2_er : w₂ ∈ W.erase w₀ := by rw [hW_er_eq]; simp
          have hw3_er : w₃ ∈ W.erase w₀ := by rw [hW_er_eq]; simp
          have hw1_W : w₁ ∈ W := Finset.mem_of_mem_erase hw1_er
          have hw2_W : w₂ ∈ W := Finset.mem_of_mem_erase hw2_er
          have hw3_W : w₃ ∈ W := Finset.mem_of_mem_erase hw3_er
          have hw01 : w₀ ≠ w₁ := (Finset.ne_of_mem_erase hw1_er).symm
          have hw02 : w₀ ≠ w₂ := (Finset.ne_of_mem_erase hw2_er).symm
          have hw03 : w₀ ≠ w₃ := (Finset.ne_of_mem_erase hw3_er).symm
          have hW_eq : W = {w₀, w₁, w₂, w₃} := by
            rw [← Finset.insert_erase hw₀_W, hW_er_eq]
          let σ : ℤ := if h : S9.Nonempty then -(∏ j ∈ W, c h.choose j) else 1
          have hσ_pm : σ = 1 ∨ σ = -1 := by
            by_cases h : S9.Nonempty
            · simp only [σ, h, ↓reduceDIte]
              have hpm : ∀ j ∈ W, c h.choose j = 1 ∨ c h.choose j = -1 := fun j _ => by
                have hj := (Finset.mem_filter.mp h.choose_spec).2 j
                rw [hc h.choose j] at hj; rcases hj with hj | hj <;> [left; right] <;> exact_mod_cast hj
              have hsq : (∏ j ∈ W, c h.choose j) ^ 2 = 1 := by
                rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun j hj => by rcases hpm j hj with h1 | h1 <;> simp [h1]
              rcases int_eq_pm1_of_sq_eq_one hsq with h1 | h1
              · right; omega
              · left; omega
            · left; simp [σ, h]
          have hσ_S9 : ∀ x ∈ S9, (∏ j ∈ W, c x j) * σ = -1 := by
            intro x hx
            have hne : S9.Nonempty := ⟨x, hx⟩
            have heq := hS9_prod_const x hx hne.choose hne.choose_spec
            simp only [σ, hne, ↓reduceDIte, heq]
            have hpm : ∀ j ∈ W, c hne.choose j = 1 ∨ c hne.choose j = -1 := fun j _ => by
              have hj := (Finset.mem_filter.mp hne.choose_spec).2 j
              rw [hc hne.choose j] at hj; rcases hj with hj | hj <;> [left; right] <;> exact_mod_cast hj
            have hsq : (∏ j ∈ W, c hne.choose j) ^ 2 = 1 := by
              rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun j hj => by rcases hpm j hj with h1 | h1 <;> simp [h1]
            linarith
          let e' : Fin 9 → Fin 9 → ℚ := fun i =>
            if i = w₀ then ((1 : ℚ) / 2) • (e w₀ + e w₁ + e w₂ + (σ : ℚ) • e w₃)
            else if i = w₁ then ((1 : ℚ) / 2) • (e w₀ + e w₁ - e w₂ - (σ : ℚ) • e w₃)
            else if i = w₂ then ((1 : ℚ) / 2) • (e w₀ - e w₁ + e w₂ - (σ : ℚ) • e w₃)
            else if i = w₃ then ((1 : ℚ) / 2) • (e w₀ - e w₁ - e w₂ + (σ : ℚ) • e w₃)
            else e i
          have hσQ2 : (σ : ℚ) ^ 2 = 1 := by rcases hσ_pm with h | h <;> simp [h]
          have he'_orth : ∀ i j : Fin 9, e' i ⬝ᵥ e' j = if i = j then 1 else 0 := by
            intro i j
            have hdot_lin : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : ℚ),
                (a0 • e w₀ + a1 • e w₁ + a2 • e w₂ + a3 • e w₃) ⬝ᵥ
                (b0 • e w₀ + b1 • e w₁ + b2 • e w₂ + b3 • e w₃) =
                a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 := by
              intro a0 a1 a2 a3 b0 b1 b2 b3
              simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
                smul_eq_mul, he_orth, hw01, hw01.symm, hw02, hw02.symm, hw03, hw03.symm,
                hw12, hw12.symm, hw13, hw13.symm, hw23, hw23.symm, ↓reduceIte]
              ring
            have hdot_out : ∀ (k : Fin 9), k ≠ w₀ → k ≠ w₁ → k ≠ w₂ → k ≠ w₃ →
                ∀ (a0 a1 a2 a3 : ℚ),
                  (a0 • e w₀ + a1 • e w₁ + a2 • e w₂ + a3 • e w₃) ⬝ᵥ e k = 0 := by
              intro k hk0 hk1 hk2 hk3 a0 a1 a2 a3
              simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, he_orth,
                hk0.symm, hk1.symm, hk2.symm, hk3.symm, ↓reduceIte]
              ring
            have hrew : ∀ (s0 s1 s2 s3 : ℚ),
                ((1 : ℚ) / 2) • (s0 • e w₀ + s1 • e w₁ + s2 • e w₂ + s3 • e w₃) =
                ((s0 / 2) • e w₀ + (s1 / 2) • e w₁ + (s2 / 2) • e w₂ + (s3 / 2) • e w₃) := by
              intro s0 s1 s2 s3; ext l; simp; ring
            have he0 : e' w₀ = ((1 : ℚ) / 2) • e w₀ + ((1 : ℚ) / 2) • e w₁ +
                ((1 : ℚ) / 2) • e w₂ + ((σ : ℚ) / 2) • e w₃ := by ext l; simp [e']; ring
            have he1 : e' w₁ = ((1 : ℚ) / 2) • e w₀ + ((1 : ℚ) / 2) • e w₁ +
                (-(1 : ℚ) / 2) • e w₂ + (-(σ : ℚ) / 2) • e w₃ := by ext l; simp [e', hw01.symm]; ring
            have he2 : e' w₂ = ((1 : ℚ) / 2) • e w₀ + (-(1 : ℚ) / 2) • e w₁ +
                ((1 : ℚ) / 2) • e w₂ + (-(σ : ℚ) / 2) • e w₃ := by ext l; simp [e', hw02.symm, hw12.symm]; ring
            have he3 : e' w₃ = ((1 : ℚ) / 2) • e w₀ + (-(1 : ℚ) / 2) • e w₁ +
                (-(1 : ℚ) / 2) • e w₂ + ((σ : ℚ) / 2) • e w₃ := by ext l; simp [e', hw03.symm, hw13.symm, hw23.symm]; ring
            by_cases hi0 : i = w₀
            · rw [hi0, he0]
              by_cases hj0 : j = w₀
              · rw [hj0, he0, hdot_lin]; simp; linarith only [hσQ2]
              · by_cases hj1 : j = w₁
                · rw [hj1, he1, hdot_lin, if_neg hw01]; linarith only [hσQ2]
                · by_cases hj2 : j = w₂
                  · rw [hj2, he2, hdot_lin, if_neg hw02]; linarith only [hσQ2]
                  · by_cases hj3 : j = w₃
                    · rw [hj3, he3, hdot_lin, if_neg hw03]; linarith only [hσQ2]
                    · have hej : e' j = e j := by simp [e', hj0, hj1, hj2, hj3]
                      rw [hej, hdot_out j hj0 hj1 hj2 hj3, if_neg (Ne.symm hj0)]
            · by_cases hi1 : i = w₁
              · rw [hi1, he1]
                by_cases hj0 : j = w₀
                · rw [hj0, he0, hdot_lin, if_neg hw01.symm]; linarith only [hσQ2]
                · by_cases hj1 : j = w₁
                  · rw [hj1, he1, hdot_lin]; simp; linarith only [hσQ2]
                  · by_cases hj2 : j = w₂
                    · rw [hj2, he2, hdot_lin, if_neg hw12]; linarith only [hσQ2]
                    · by_cases hj3 : j = w₃
                      · rw [hj3, he3, hdot_lin, if_neg hw13]; linarith only [hσQ2]
                      · have hej : e' j = e j := by simp [e', hj0, hj1, hj2, hj3]
                        rw [hej, hdot_out j hj0 hj1 hj2 hj3, if_neg (Ne.symm hj1)]
              · by_cases hi2 : i = w₂
                · rw [hi2, he2]
                  by_cases hj0 : j = w₀
                  · rw [hj0, he0, hdot_lin, if_neg hw02.symm]; linarith only [hσQ2]
                  · by_cases hj1 : j = w₁
                    · rw [hj1, he1, hdot_lin, if_neg hw12.symm]; linarith only [hσQ2]
                    · by_cases hj2 : j = w₂
                      · rw [hj2, he2, hdot_lin]; simp; linarith only [hσQ2]
                      · by_cases hj3 : j = w₃
                        · rw [hj3, he3, hdot_lin, if_neg hw23]; linarith only [hσQ2]
                        · have hej : e' j = e j := by simp [e', hj0, hj1, hj2, hj3]
                          rw [hej, hdot_out j hj0 hj1 hj2 hj3, if_neg (Ne.symm hj2)]
                · by_cases hi3 : i = w₃
                  · rw [hi3, he3]
                    by_cases hj0 : j = w₀
                    · rw [hj0, he0, hdot_lin, if_neg hw03.symm]; linarith only [hσQ2]
                    · by_cases hj1 : j = w₁
                      · rw [hj1, he1, hdot_lin, if_neg hw13.symm]; linarith only [hσQ2]
                      · by_cases hj2 : j = w₂
                        · rw [hj2, he2, hdot_lin, if_neg hw23.symm]; linarith only [hσQ2]
                        · by_cases hj3 : j = w₃
                          · rw [hj3, he3, hdot_lin]; simp; linarith only [hσQ2]
                          · have hej : e' j = e j := by simp [e', hj0, hj1, hj2, hj3]
                            rw [hej, hdot_out j hj0 hj1 hj2 hj3, if_neg (Ne.symm hj3)]
                  · have hei : e' i = e i := by simp [e', hi0, hi1, hi2, hi3]
                    rw [hei]
                    by_cases hj0 : j = w₀
                    · rw [hj0, dotProduct_comm, he0, hdot_out i hi0 hi1 hi2 hi3, if_neg hi0]
                    · by_cases hj1 : j = w₁
                      · rw [hj1, dotProduct_comm, he1, hdot_out i hi0 hi1 hi2 hi3, if_neg hi1]
                      · by_cases hj2 : j = w₂
                        · rw [hj2, dotProduct_comm, he2, hdot_out i hi0 hi1 hi2 hi3, if_neg hi2]
                        · by_cases hj3 : j = w₃
                          · rw [hj3, dotProduct_comm, he3, hdot_out i hi0 hi1 hi2 hi3, if_neg hi3]
                          · have hej : e' j = e j := by simp [e', hj0, hj1, hj2, hj3]
                            rw [hej, he_orth i j]
          -- Integrality of Qᵀ x ⬝ᵥ e' i for all x, i!
          have he'_int : ∀ (x : Fin (4 * k)) (i : Fin 9), ∃ z : ℤ, Qᵀ x ⬝ᵥ e' i = z := by
            intro x i
            have hev_sum : Even (c x w₀ + c x w₁ + c x w₂ + c x w₃) := by
              have h := hW_sum_even x
              rw [hW_eq, Finset.sum_insert (by simp [hw01, hw02, hw03]),
                Finset.sum_insert (by simp [hw12, hw13]), Finset.sum_insert (by simp [hw23]),
                Finset.sum_singleton] at h
              simpa [add_assoc] using h
            have h4ev : ∀ s1 s2 s3 : ℤ, (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) → (s3 = 1 ∨ s3 = -1) →
                Even (c x w₀ + s1 * c x w₁ + s2 * c x w₂ + s3 * c x w₃) := by
              intro s1 s2 s3 hs1 hs2 hs3
              rcases hev_sum with ⟨m, hm⟩
              rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl
              · exact ⟨m, by omega⟩
              · exact ⟨m - c x w₃, by omega⟩
              · exact ⟨m - c x w₂, by omega⟩
              · exact ⟨m - c x w₂ - c x w₃, by omega⟩
              · exact ⟨m - c x w₁, by omega⟩
              · exact ⟨m - c x w₁ - c x w₃, by omega⟩
              · exact ⟨m - c x w₁ - c x w₂, by omega⟩
              · exact ⟨m - c x w₁ - c x w₂ - c x w₃, by omega⟩
            by_cases hi0 : i = w₀
            · rw [hi0]
              rcases h4ev 1 1 σ (Or.inl rfl) (Or.inl rfl) hσ_pm with ⟨m, hm⟩
              refine ⟨m, ?_⟩
              simp only [e', ↓reduceIte, dotProduct_smul, dotProduct_add, smul_eq_mul, hc]
              have hQ : (c x w₀ : ℚ) + c x w₁ + c x w₂ + σ * c x w₃ = 2 * m := by exact_mod_cast (by linear_combination hm : c x w₀ + c x w₁ + c x w₂ + σ * c x w₃ = 2 * m)
              linarith
            · by_cases hi1 : i = w₁
              · rw [hi1]
                rcases h4ev 1 (-1) (-σ) (Or.inl rfl) (Or.inr rfl) (by rcases hσ_pm with h | h <;> [right; left] <;> omega) with ⟨m, hm⟩
                refine ⟨m, ?_⟩
                simp only [e', hw01.symm, ↓reduceIte, dotProduct_smul, dotProduct_add, dotProduct_sub, smul_eq_mul, hc]
                have hQ : (c x w₀ : ℚ) + c x w₁ - c x w₂ - σ * c x w₃ = 2 * m := by exact_mod_cast (by linear_combination hm : c x w₀ + c x w₁ - c x w₂ - σ * c x w₃ = 2 * m)
                linarith
              · by_cases hi2 : i = w₂
                · rw [hi2]
                  rcases h4ev (-1) 1 (-σ) (Or.inr rfl) (Or.inl rfl) (by rcases hσ_pm with h | h <;> [right; left] <;> omega) with ⟨m, hm⟩
                  refine ⟨m, ?_⟩
                  simp only [e', hw02.symm, hw12.symm, ↓reduceIte, dotProduct_smul, dotProduct_add, dotProduct_sub, smul_eq_mul, hc]
                  have hQ : (c x w₀ : ℚ) - c x w₁ + c x w₂ - σ * c x w₃ = 2 * m := by exact_mod_cast (by linear_combination hm : c x w₀ - c x w₁ + c x w₂ - σ * c x w₃ = 2 * m)
                  linarith
                · by_cases hi3 : i = w₃
                  · rw [hi3]
                    rcases h4ev (-1) (-1) σ (Or.inr rfl) (Or.inr rfl) hσ_pm with ⟨m, hm⟩
                    refine ⟨m, ?_⟩
                    simp only [e', hw03.symm, hw13.symm, hw23.symm, ↓reduceIte, dotProduct_smul, dotProduct_add, dotProduct_sub, smul_eq_mul, hc]
                    have hQ : (c x w₀ : ℚ) - c x w₁ - c x w₂ + σ * c x w₃ = 2 * m := by exact_mod_cast (by linear_combination hm : c x w₀ - c x w₁ - c x w₂ + σ * c x w₃ = 2 * m)
                    linarith
                  · exact ⟨c x i, by simp [e', hi0, hi1, hi2, hi3, hc]⟩
          -- Show S9 ⊆ S9' and x₀ ∈ S9' \ S9!
          let S9' := Finset.univ.filter (fun x : Fin (4 * k) =>
            ∀ i : Fin 9, Qᵀ x ⬝ᵥ e' i = 1 ∨ Qᵀ x ⬝ᵥ e' i = -1)
          have hS9_sub : S9 ⊆ S9' := by
            intro x hx
            have hx_pm : ∀ i : Fin 9, c x i = 1 ∨ c x i = -1 := fun i => by
              have h := (Finset.mem_filter.mp hx).2 i
              rw [hc x i] at h; rcases h with h | h <;> [left; right] <;> exact_mod_cast h
            have hprod_neg1 : c x w₀ * c x w₁ * c x w₂ * (σ * c x w₃) = -1 := by
              have h := hσ_S9 x hx
              rw [hW_eq, Finset.prod_insert (by simp [hw01, hw02, hw03]),
                Finset.prod_insert (by simp [hw12, hw13]), Finset.prod_insert (by simp [hw23]),
                Finset.prod_singleton] at h
              linarith
            simp only [S9', Finset.mem_filter, Finset.mem_univ, true_and]
            intro i
            have h4pm : ∀ (a b c0 d0 : ℤ), (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
                (c0 = 1 ∨ c0 = -1) → (d0 = 1 ∨ d0 = -1) → a * b * c0 * d0 = -1 →
                ((1 : ℚ) / 2 * ((a : ℚ) + b + c0 + d0) = 1 ∨ (1 : ℚ) / 2 * ((a : ℚ) + b + c0 + d0) = -1) := by
              intro a b c0 d0 ha hb hc0 hd0 hp
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
                rcases hc0 with rfl | rfl <;> rcases hd0 with rfl | rfl <;>
                (try simp at hp) <;> norm_num
            have hd_pm : σ * c x w₃ = 1 ∨ σ * c x w₃ = -1 := by
              rcases hσ_pm with hs | hs <;> rcases hx_pm w₃ with h3 | h3 <;> simp [hs, h3]
            by_cases hi0 : i = w₀
            · rw [hi0]
              simp only [e', ↓reduceIte, dotProduct_smul, dotProduct_add, smul_eq_mul, hc]
              simpa [Int.cast_mul] using h4pm (c x w₀) (c x w₁) (c x w₂) (σ * c x w₃)
                (hx_pm w₀) (hx_pm w₁) (hx_pm w₂) hd_pm hprod_neg1
            · by_cases hi1 : i = w₁
              · rw [hi1]
                simp only [e', hw01.symm, ↓reduceIte, dotProduct_smul, dotProduct_add, dotProduct_sub, smul_eq_mul, hc]
                have h := h4pm (c x w₀) (c x w₁) (-c x w₂) (-(σ * c x w₃))
                  (hx_pm w₀) (hx_pm w₁) (by rcases hx_pm w₂ with h | h <;> simp [h])
                  (by rcases hd_pm with h | h <;> simp [h]) (by linarith)
                rcases h with h | h <;> [left; right] <;> push_cast at h <;> linarith
              · by_cases hi2 : i = w₂
                · rw [hi2]
                  simp only [e', hw02.symm, hw12.symm, ↓reduceIte, dotProduct_smul, dotProduct_add, dotProduct_sub, smul_eq_mul, hc]
                  have h := h4pm (c x w₀) (-c x w₁) (c x w₂) (-(σ * c x w₃))
                    (hx_pm w₀) (by rcases hx_pm w₁ with h | h <;> simp [h]) (hx_pm w₂)
                    (by rcases hd_pm with h | h <;> simp [h]) (by linarith)
                  rcases h with h | h <;> [left; right] <;> push_cast at h <;> linarith
                · by_cases hi3 : i = w₃
                  · rw [hi3]
                    simp only [e', hw03.symm, hw13.symm, hw23.symm, ↓reduceIte, dotProduct_smul, dotProduct_add, dotProduct_sub, smul_eq_mul, hc]
                    have h := h4pm (c x w₀) (-c x w₁) (-c x w₂) (σ * c x w₃)
                      (hx_pm w₀) (by rcases hx_pm w₁ with h | h <;> simp [h])
                      (by rcases hx_pm w₂ with h | h <;> simp [h]) hd_pm (by linarith)
                    rcases h with h | h <;> [left; right] <;> push_cast at h <;> linarith
                  · simp only [e', hi0, hi1, hi2, hi3, ↓reduceIte]
                    exact (Finset.mem_filter.mp hx).2 i
          have hx₀_in_S9' : x₀ ∈ S9' := by
            simp only [S9', Finset.mem_filter, Finset.mem_univ, true_and]
            have hz1 : c x₀ w₁ = 0 := hW_zero w₁ hw1_W hw01.symm
            have hz2 : c x₀ w₂ = 0 := hW_zero w₂ hw2_W hw02.symm
            have hz3 : c x₀ w₃ = 0 := hW_zero w₃ hw3_W hw03.symm
            intro i
            by_cases hi0 : i = w₀
            · rw [hi0]; simp only [e', ↓reduceIte, dotProduct_smul, dotProduct_add, smul_eq_mul, hc, hz1, hz2, hz3]
              rcases hw₀_pm2 with h | h <;> rw [h] <;> [left; right] <;> norm_num
            · by_cases hi1 : i = w₁
              · rw [hi1]; simp only [e', hw01.symm, ↓reduceIte, dotProduct_smul, dotProduct_add, dotProduct_sub, smul_eq_mul, hc, hz1, hz2, hz3]
                rcases hw₀_pm2 with h | h <;> rw [h] <;> [left; right] <;> norm_num
              · by_cases hi2 : i = w₂
                · rw [hi2]; simp only [e', hw02.symm, hw12.symm, ↓reduceIte, dotProduct_smul, dotProduct_add, dotProduct_sub, smul_eq_mul, hc, hz1, hz2, hz3]
                  rcases hw₀_pm2 with h | h <;> rw [h] <;> [left; right] <;> norm_num
                · by_cases hi3 : i = w₃
                  · rw [hi3]; simp only [e', hw03.symm, hw13.symm, hw23.symm, ↓reduceIte, dotProduct_smul, dotProduct_add, dotProduct_sub, smul_eq_mul, hc, hz1, hz2, hz3]
                    rcases hw₀_pm2 with h | h <;> rw [h] <;> [left; right] <;> norm_num
                  · have hiV : i ∈ V := by
                      by_contra hniV
                      have hiW : i ∈ W := Finset.mem_compl.mpr hniV
                      rw [hW_eq] at hiW; simp [hi0, hi1, hi2, hi3] at hiW
                    simp only [e', hi0, hi1, hi2, hi3, ↓reduceIte, hc]
                    rcases hV_pm i hiV with h | h <;> rw [h] <;> [left; right] <;> norm_num
          have hcard_lt : S9.card < S9'.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS9_sub, fun heq => hx₀_not (heq ▸ hx₀_in_S9')⟩)
          have hS9'_le : S9'.card ≤ 4 * k := by simpa using Finset.card_le_univ S9'
          exact ih (4 * k - S9'.card) (by omega) e' he'_orth he'_int rfl
  · -- Case H_8 ⊕ ℤ: every Qᵀ x = a x • u + w x with w x ∈ H_8 (even norm), so a x is ODD!
    apply reduce_from_odd_unit u hu1
    intro x
    rcases (hB'_iff (Qᵀ x)).mp (hq_in_B x) with ⟨a, w, hw_B', hqx_eq⟩
    have hw_orth : w ⬝ᵥ u = 0 := by
      rcases hw_B' with ⟨z, rfl⟩
      simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ => ?_
      have : (∑ l : Fin 9, (z i : ℚ) * B' i l * u l) = (z i : ℚ) * (B' i ⬝ᵥ u) := by
        simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      rw [this, hB'_orth i, mul_zero]
    have hdot_u : Qᵀ x ⬝ᵥ u = a := by
      rw [hqx_eq, add_dotProduct, smul_dotProduct, smul_eq_mul, hu1, hw_orth]; ring
    obtain ⟨m, hm⟩ := H8_all_norms_even hH8 w hw_B'
    have hnorm9 : (a : ℚ) ^ 2 + (2 : ℚ) * m = 9 := by
      have h1 : Qᵀ x ⬝ᵥ Qᵀ x = 9 := by rw [hq_dot, hG_diag]; norm_num
      simp only [hqx_eq, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, hu1, hw_orth, dotProduct_comm u w, hm] at h1
      linarith only [h1]
    have hZ : a ^ 2 + 2 * m = 9 := by exact_mod_cast hnorm9
    have ha_odd : Odd a := by
      by_contra hev; rw [Int.not_odd_iff_even] at hev
      rcases hev with ⟨t, ht⟩
      have : 4 * t ^ 2 + 2 * m = 9 := by rw [ht] at hZ; linarith
      omega
    exact ⟨a, ha_odd, hdot_u⟩

theorem family_H3 :
    ∀ k : ℕ, Odd k → 2 ≤ k →
      ((∃ B : Fin (4 * k - 10) → Finset (Fin (4 * k)),
          (∀ i, (B i).card = 2 * k) ∧
          (∀ i j, i ≠ j → ((B i) ∩ (B j)).card = k) ∧
          (Finset.univ.filter (fun x => Odd ((Finset.univ.filter (fun i => x ∈ B i)).card))).card ≠ 2 * k) ∨
        (∃ B : Fin (4 * k - 9) → Finset (Fin (4 * k)),
          (∀ i, (B i).card = 2 * k) ∧
          (∀ i j, i ≠ j → ((B i) ∩ (B j)).card = k) ∧
          ∃ x y, x ≠ y ∧ Odd ((Finset.univ.filter (fun i =>
            (x ∈ B i ∧ y ∉ B i) ∨ (x ∉ B i ∧ y ∈ B i))).card))) →
      ∃ M, Hadamard.IsHadamard' (n := 4 * k) M := by
  intro k hk_odd hk h
  have hk3 : 3 ≤ k := by rcases hk_odd with ⟨m, hm⟩; omega
  have hblocks_orth : ∀ {m : ℕ} (B : Fin m → Finset (Fin (4 * k))),
      (∀ i, (B i).card = 2 * k) →
      (∀ i j, i ≠ j → ((B i) ∩ (B j)).card = k) →
      let H₁ : Matrix (Fin (m + 1)) (Fin (4 * k)) ℤ :=
        Matrix.of fun i x =>
          if hi : i.val = 0 then 1
          else if x ∈ B ⟨i.val - 1, by omega⟩ then 1 else -1
      (∀ i x, H₁ i x = 1 ∨ H₁ i x = -1) ∧
      (∀ x, H₁ ⟨0, Nat.succ_pos m⟩ x = 1) ∧
      H₁ * H₁ᵀ = ((4 * k : ℕ) : ℤ) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) := by
    intro m B hcard hinter
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro i x; simp only [Matrix.of_apply]; split_ifs <;> tauto
    · intro x; simp
    · ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mul_one]
        have ht : ∀ x : Fin (4 * k),
            (if hi : i.val = 0 then (1 : ℤ) else if x ∈ B ⟨i.val - 1, by omega⟩ then 1 else -1) *
            (if hi : i.val = 0 then (1 : ℤ) else if x ∈ B ⟨i.val - 1, by omega⟩ then 1 else -1) = 1 := by
          intro x; split_ifs <;> norm_num
        simp_rw [ht, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      · simp only [hij, ↓reduceIte, mul_zero]
        by_cases hi : i.val = 0
        · have hj : j.val ≠ 0 := fun h0 => hij (Fin.ext (by omega))
          simp only [hi, hj, ↓reduceDIte, one_mul]
          have hterm : ∀ x : Fin (4 * k), (if x ∈ B ⟨j.val - 1, by omega⟩ then (1 : ℤ) else -1) =
              2 * (if x ∈ B ⟨j.val - 1, by omega⟩ then (1 : ℤ) else 0) - 1 := fun x => by
            split_ifs <;> norm_num
          simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
            Finset.filter_mem_eq_inter, Finset.univ_inter, hcard, Finset.sum_const,
            Finset.card_fin, nsmul_eq_mul, mul_one]
          omega
        · by_cases hj : j.val = 0
          · simp only [hi, hj, ↓reduceDIte, mul_one]
            have hterm : ∀ x : Fin (4 * k), (if x ∈ B ⟨i.val - 1, by omega⟩ then (1 : ℤ) else -1) =
                2 * (if x ∈ B ⟨i.val - 1, by omega⟩ then (1 : ℤ) else 0) - 1 := fun x => by
              split_ifs <;> norm_num
            simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
              Finset.filter_mem_eq_inter, Finset.univ_inter, hcard, Finset.sum_const,
              Finset.card_fin, nsmul_eq_mul, mul_one]
            omega
          · simp only [hi, hj, ↓reduceDIte]
            let Bi := B ⟨i.val - 1, by omega⟩
            let Bj := B ⟨j.val - 1, by omega⟩
            have hne_idx : (⟨i.val - 1, by omega⟩ : Fin m) ≠ ⟨j.val - 1, by omega⟩ := by
              intro h; apply hij; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
            have hterm : ∀ x : Fin (4 * k),
                (if x ∈ Bi then (1 : ℤ) else -1) * (if x ∈ Bj then (1 : ℤ) else -1) =
                4 * (if x ∈ Bi ∩ Bj then (1 : ℤ) else 0) -
                2 * (if x ∈ Bi then (1 : ℤ) else 0) -
                2 * (if x ∈ Bj then (1 : ℤ) else 0) + 1 := fun x => by
              by_cases h1 : x ∈ Bi <;> by_cases h2 : x ∈ Bj <;> simp [h1, h2]
            change ∑ x : Fin (4 * k), (if x ∈ Bi then (1 : ℤ) else -1) * (if x ∈ Bj then (1 : ℤ) else -1) = 0
            simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
              Finset.card_fin, nsmul_eq_mul, mul_one]
            have h1 : (Bi ∩ Bj).card = k := hinter _ _ hne_idx
            have h2 : Bi.card = 2 * k := hcard ⟨i.val - 1, by omega⟩
            have h3 : Bj.card = 2 * k := hcard ⟨j.val - 1, by omega⟩
            change 4 * ((Bi ∩ Bj).card : ℤ) - 2 * (Bi.card : ℤ) - 2 * (Bj.card : ℤ) + (4 * k : ℤ) = 0
            omega
  rcases h with ⟨B, hcard, hinter, hodd_ne⟩ | ⟨B, hcard, hinter, x₀, y₀, hxy, hsep_odd⟩
  · -- Case D8: 4 * k - 10 blocks → 4 * k - 9 rows → complete_r9_of_gram!
    have heq : (4 * k - 10) + 1 = 4 * k - 9 := by omega
    obtain ⟨hpm, hrow0, hgram⟩ := hblocks_orth B hcard hinter
    let H₁0 : Matrix (Fin ((4 * k - 10) + 1)) (Fin (4 * k)) ℤ :=
      Matrix.of fun i x =>
        if hi : i.val = 0 then 1
        else if x ∈ B ⟨i.val - 1, by omega⟩ then 1 else -1
    let H₁ : Matrix (Fin (4 * k - 9)) (Fin (4 * k)) ℤ := H₁0.submatrix (Fin.cast heq.symm) id
    have hH₁_pm : ∀ i x, H₁ i x = 1 ∨ H₁ i x = -1 := fun i x => hpm (Fin.cast heq.symm i) x
    have hH₁_row0 : ∀ x, H₁ ⟨0, by omega⟩ x = 1 := fun x => hrow0 x
    have hH₁_gram : H₁ * H₁ᵀ = ((4 * k : ℕ) : ℤ) • (1 : Matrix (Fin (4 * k - 9)) (Fin (4 * k - 9)) ℤ) := by
      ext i j
      have hgram' : H₁0 * H₁0ᵀ = ((4 * k : ℕ) : ℤ) • (1 : Matrix (Fin ((4 * k - 10) + 1)) (Fin ((4 * k - 10) + 1)) ℤ) := hgram
      have hij := congrArg (fun X : Matrix _ _ ℤ => X (Fin.cast heq.symm i) (Fin.cast heq.symm j)) hgram'
      simpa [H₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] using hij
    let r : Fin (4 * k) → ℕ := fun x => (Finset.univ.filter (fun i : Fin (4 * k - 10) => x ∈ B i)).card
    let p : Fin (4 * k) → ℤ := fun x => if Odd (r x) then -1 else 1
    have hp_pm : ∀ x, p x = 1 ∨ p x = -1 := fun x => by dsimp [p]; split_ifs <;> tauto
    have hp_ne : (Finset.univ.filter (fun x : Fin (4 * k) => p x = -1)).card ≠ 2 * k := by
      have hfilt : Finset.univ.filter (fun x : Fin (4 * k) => p x = -1) =
          Finset.univ.filter (fun x : Fin (4 * k) => Odd (r x)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, p]
        by_cases ho : Odd (r x) <;> simp [ho]
      rw [hfilt]; exact hodd_ne
    have hG_mod4 : ∀ x y : Fin (4 * k),
        (4 : ℤ) ∣ ((((4 * k : ℕ) : ℤ) • (1 : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ) - H₁ᵀ * H₁) x y - p x * p y) := by
      intro x y
      let dxy : ℕ := (Finset.univ.filter (fun i : Fin (4 * k - 10) =>
        (x ∈ B i ∧ y ∉ B i) ∨ (x ∉ B i ∧ y ∈ B i))).card
      have hH_xy : (H₁ᵀ * H₁) x y = ((4 * k - 9 : ℕ) : ℤ) - 2 * (dxy : ℤ) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        rw [show (∑ i : Fin (4 * k - 9), H₁ i x * H₁ i y) =
            ∑ i : Fin ((4 * k - 10) + 1), H₁0 i x * H₁0 i y by
          exact Equiv.sum_comp (finCongr heq.symm) (fun i => H₁0 i x * H₁0 i y)]
        rw [Fin.sum_univ_succ]
        have h0 : H₁0 0 x * H₁0 0 y = 1 := by simp [H₁0]
        rw [h0]
        have htail : ∑ i : Fin (4 * k - 10), H₁0 i.succ x * H₁0 i.succ y =
            ((4 * k - 10 : ℕ) : ℤ) - 2 * (dxy : ℤ) := by
          have ht : ∀ i : Fin (4 * k - 10), H₁0 i.succ x * H₁0 i.succ y =
              1 - 2 * (if (x ∈ B i ∧ y ∉ B i) ∨ (x ∉ B i ∧ y ∈ B i) then (1 : ℤ) else 0) := by
            intro i
            simp only [H₁0, Matrix.of_apply, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte,
              Nat.add_sub_cancel]
            by_cases hx : x ∈ B i <;> by_cases hy : y ∈ B i <;> simp [hx, hy]
          simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul, mul_one, Finset.sum_boole]; rfl
        rw [htail]; omega
      have hdxy_par : (2 : ℤ) ∣ (dxy : ℤ) - (r x : ℤ) - (r y : ℤ) := by
        have hs : (dxy : ℤ) - (r x : ℤ) - (r y : ℤ) =
            ∑ i : Fin (4 * k - 10),
              ((if (x ∈ B i ∧ y ∉ B i) ∨ (x ∉ B i ∧ y ∈ B i) then (1 : ℤ) else 0) -
               (if x ∈ B i then (1 : ℤ) else 0) -
               (if y ∈ B i then (1 : ℤ) else 0)) := by
          simp only [dxy, r, Finset.sum_sub_distrib, Finset.sum_boole]
        rw [hs]
        refine Finset.dvd_sum fun i _ => ?_
        by_cases hx : x ∈ B i <;> by_cases hy : y ∈ B i <;> simp [hx, hy]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hH_xy]
      rcases hdxy_par with ⟨t, ht⟩
      by_cases hrx : Odd (r x) <;> by_cases hry : Odd (r y)
      · simp only [p, hrx, hry, ↓reduceIte]
        rcases hrx with ⟨mx, hmx⟩; rcases hry with ⟨my, hmy⟩
        by_cases hxy : x = y
        · subst hxy; simp; exact ⟨k + t + mx + my - (k - 2 : ℕ) + 1, by omega⟩
        · simp [hxy]; exact ⟨t + mx + my - (k - 2 : ℕ) + 1, by omega⟩
      · simp only [p, hrx, hry, ↓reduceIte]
        have hny := hry
        rcases hrx with ⟨mx, hmx⟩; rw [Nat.not_odd_iff_even] at hry; rcases hry with ⟨my, hmy⟩
        by_cases hxy : x = y
        · subst hxy; exfalso; exact hny ⟨mx, hmx⟩
        · simp [hxy]; exact ⟨t + mx + my - (k - 2 : ℕ) + 1, by omega⟩
      · simp only [p, hrx, hry, ↓reduceIte]
        have hnx := hrx
        rw [Nat.not_odd_iff_even] at hrx; rcases hrx with ⟨mx, hmx⟩; rcases hry with ⟨my, hmy⟩
        by_cases hxy : x = y
        · subst hxy; exfalso; exact hnx ⟨my, hmy⟩
        · simp [hxy]; exact ⟨t + mx + my - (k - 2 : ℕ) + 1, by omega⟩
      · simp only [p, hrx, hry, ↓reduceIte]
        rw [Nat.not_odd_iff_even] at hrx hry; rcases hrx with ⟨mx, hmx⟩; rcases hry with ⟨my, hmy⟩
        by_cases hxy : x = y
        · subst hxy; simp; exact ⟨k + t + mx + my - (k - 2 : ℕ), by omega⟩
        · simp [hxy]; exact ⟨t + mx + my - (k - 2 : ℕ), by omega⟩
    exact complete_r9_of_gram hk3 H₁ hH₁_pm hH₁_row0 hH₁_gram p hp_pm hG_mod4 hp_ne
  · -- Case D9: 4 * k - 9 blocks → 4 * k - 8 rows → complete_r8_of_gram!
    have heq : (4 * k - 9) + 1 = 4 * k - 8 := by omega
    obtain ⟨hpm, _, hgram⟩ := hblocks_orth B hcard hinter
    let H₁0 : Matrix (Fin ((4 * k - 9) + 1)) (Fin (4 * k)) ℤ :=
      Matrix.of fun i x =>
        if hi : i.val = 0 then 1
        else if x ∈ B ⟨i.val - 1, by omega⟩ then 1 else -1
    let H₁ : Matrix (Fin (4 * k - 8)) (Fin (4 * k)) ℤ := H₁0.submatrix (Fin.cast heq.symm) id
    have hH₁_pm : ∀ i x, H₁ i x = 1 ∨ H₁ i x = -1 := fun i x => hpm (Fin.cast heq.symm i) x
    have hH₁_gram : H₁ * H₁ᵀ = ((4 * k : ℕ) : ℤ) • (1 : Matrix (Fin (4 * k - 8)) (Fin (4 * k - 8)) ℤ) := by
      ext i j
      have hgram' : H₁0 * H₁0ᵀ = ((4 * k : ℕ) : ℤ) • (1 : Matrix (Fin ((4 * k - 9) + 1)) (Fin ((4 * k - 9) + 1)) ℤ) := hgram
      have hij := congrArg (fun X : Matrix _ _ ℤ => X (Fin.cast heq.symm i) (Fin.cast heq.symm j)) hgram'
      simpa [H₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] using hij
    have hex_mod4 : ∃ x y : Fin (4 * k),
        ¬ (4 : ℤ) ∣ ((((4 * k : ℕ) : ℤ) • (1 : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ) - H₁ᵀ * H₁) x y) := by
      refine ⟨x₀, y₀, ?_⟩
      let dxy : ℕ := (Finset.univ.filter (fun i : Fin (4 * k - 9) =>
        (x₀ ∈ B i ∧ y₀ ∉ B i) ∨ (x₀ ∉ B i ∧ y₀ ∈ B i))).card
      have hH_xy : (H₁ᵀ * H₁) x₀ y₀ = ((4 * k - 8 : ℕ) : ℤ) - 2 * (dxy : ℤ) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        rw [show (∑ i : Fin (4 * k - 8), H₁ i x₀ * H₁ i y₀) =
            ∑ i : Fin ((4 * k - 9) + 1), H₁0 i x₀ * H₁0 i y₀ by
          exact Equiv.sum_comp (finCongr heq.symm) (fun i => H₁0 i x₀ * H₁0 i y₀)]
        rw [Fin.sum_univ_succ]
        have h0 : H₁0 0 x₀ * H₁0 0 y₀ = 1 := by simp [H₁0]
        rw [h0]
        have htail : ∑ i : Fin (4 * k - 9), H₁0 i.succ x₀ * H₁0 i.succ y₀ =
            ((4 * k - 9 : ℕ) : ℤ) - 2 * (dxy : ℤ) := by
          have ht : ∀ i : Fin (4 * k - 9), H₁0 i.succ x₀ * H₁0 i.succ y₀ =
              1 - 2 * (if (x₀ ∈ B i ∧ y₀ ∉ B i) ∨ (x₀ ∉ B i ∧ y₀ ∈ B i) then (1 : ℤ) else 0) := by
            intro i
            simp only [H₁0, Matrix.of_apply, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte,
              Nat.add_sub_cancel]
            by_cases hx : x₀ ∈ B i <;> by_cases hy : y₀ ∈ B i <;> simp [hx, hy]
          simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul, mul_one, Finset.sum_boole]; rfl
        rw [htail]; omega
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hxy, ↓reduceIte, smul_eq_mul,
        mul_zero, zero_sub, hH_xy]
      rcases hsep_odd with ⟨m, hm⟩
      rintro ⟨q, hq⟩
      change -(↑(4 * k - 8) - 2 * (dxy : ℤ)) = 4 * q at hq
      omega
    exact complete_r8_of_gram hk H₁ hH₁_pm hH₁_gram hex_mod4

end VerheidenH3

theorem OMA.solution : OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R2_H1_R1.H3 :=
  VerheidenH3.family_H3
