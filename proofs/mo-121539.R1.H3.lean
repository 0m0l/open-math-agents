import OMAReductions.R_mo_121539_R1
import Mathlib

namespace OMA.P_mo_121539_R1_H3

open scoped BigOperators

section TitsForm

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- The Tits bilinear form entries associated with a Coxeter matrix. -/
noncomputable def titsForm (M : CoxeterMatrix B) (i j : B) : ℝ :=
  if M i j = 0 then -1 else -Real.cos (Real.pi / (M i j : ℝ))

omit [Fintype B] [DecidableEq B] in
lemma titsForm_self (M : CoxeterMatrix B) (i : B) : titsForm M i i = 1 := by
  simp [titsForm]

omit [Fintype B] [DecidableEq B] in
lemma titsForm_symm (M : CoxeterMatrix B) (i j : B) : titsForm M i j = titsForm M j i := by
  simp only [titsForm, M.symmetric i j]

/-- The Tits reflection matrix for simple generator `i`. -/
noncomputable def reflMat (M : CoxeterMatrix B) (i : B) : Matrix B B ℝ :=
  Matrix.of fun p q => (if p = q then (1 : ℝ) else 0) - if p = i then 2 * titsForm M i q else 0

lemma reflMat_mulVec (M : CoxeterMatrix B) (i : B) (v : B → ℝ) :
    (reflMat M i).mulVec v = v - (2 * ∑ q : B, titsForm M i q * v q) • Pi.single i (1 : ℝ) := by
  ext p
  simp only [Matrix.mulVec, dotProduct, reflMat, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply]
  by_cases hp : p = i
  · subst hp
    simp [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc]
  · simp [hp, ite_mul]

lemma reflMat_mulVec_basis (M : CoxeterMatrix B) (i j : B) :
    (reflMat M i).mulVec (Pi.single j (1 : ℝ)) =
      Pi.single j (1 : ℝ) - (2 * titsForm M i j) • Pi.single i (1 : ℝ) := by
  rw [reflMat_mulVec]
  congr 2
  have hsum : (∑ q : B, titsForm M i q * (Pi.single j (1 : ℝ) : B → ℝ) q) = titsForm M i j := by
    simp [Pi.single_apply]
  rw [hsum]

lemma reflMat_mulVec_self (M : CoxeterMatrix B) (i : B) :
    (reflMat M i).mulVec (Pi.single i (1 : ℝ)) = -(Pi.single i (1 : ℝ)) := by
  rw [reflMat_mulVec_basis, titsForm_self]
  ext p
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.single_apply]
  by_cases hp : p = i <;> simp [hp] <;> ring

lemma reflMat_mulVec_reflMat_mulVec (M : CoxeterMatrix B) (i : B) (v : B → ℝ) :
    (reflMat M i).mulVec ((reflMat M i).mulVec v) = v := by
  rw [reflMat_mulVec M i v, Matrix.mulVec_sub, Matrix.mulVec_smul,
    reflMat_mulVec M i v, reflMat_mulVec_self, smul_neg, sub_neg_eq_add, sub_add_cancel]

lemma reflMat_mul_self (M : CoxeterMatrix B) (i : B) :
    reflMat M i * reflMat M i = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro q
  rw [← Matrix.mulVec_mulVec, reflMat_mulVec_reflMat_mulVec, Matrix.one_mulVec]

/-- The reflection matrix for generator `i` as a unit in `Matrix B B ℝ`. -/
noncomputable def reflUnit (M : CoxeterMatrix B) (i : B) : (Matrix B B ℝ)ˣ :=
  ⟨reflMat M i, reflMat M i, reflMat_mul_self M i, reflMat_mul_self M i⟩

@[simp]
lemma reflUnit_val (M : CoxeterMatrix B) (i : B) : (reflUnit M i).val = reflMat M i := rfl

end TitsForm

section DihedralAnalysis

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Matrix product corresponding to `alternatingWord i j r` in the Tits representation. -/
noncomputable def altMat (M : CoxeterMatrix B) (i j : B) : ℕ → Matrix B B ℝ
  | 0 => 1
  | r + 1 => (if Even r then reflMat M j else reflMat M i) * altMat M i j r

lemma altMat_even_mul (M : CoxeterMatrix B) (i j : B) (k : ℕ) :
    altMat M i j (2 * k) = (reflMat M i * reflMat M j) ^ k := by
  induction k with
  | zero => simp [altMat]
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, altMat, altMat, ih]
    have hodd : ¬ Even (2 * k + 1) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨k, rfl⟩
    have heven : Even (2 * k) := ⟨k, two_mul k⟩
    rw [if_neg hodd, if_pos heven, ← mul_assoc, pow_succ']

private noncomputable def cheb (θ : ℝ) (k : ℕ) : ℝ :=
  Real.sin ((k : ℝ) * θ) / Real.sin θ

private lemma cheb_zero (θ : ℝ) : cheb θ 0 = 0 := by
  simp [cheb]

private lemma cheb_one {θ : ℝ} (hsin : Real.sin θ ≠ 0) : cheb θ 1 = 1 := by
  simp [cheb, div_self hsin]

private lemma cheb_rec {θ : ℝ} (k : ℕ) :
    2 * Real.cos θ * cheb θ (k + 1) - cheb θ k = cheb θ (k + 2) := by
  unfold cheb
  have h1 : ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
  have h2 : (k : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]
  ring_nf

lemma altMat_mulVec_finite (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j)
    (hM : M i j ≠ 0) (r : ℕ) :
    let θ := Real.pi / (M i j : ℝ)
    (altMat M i j r).mulVec (Pi.single i (1 : ℝ)) =
      if Even r then cheb θ (r + 1) • Pi.single i (1 : ℝ) + cheb θ r • Pi.single j (1 : ℝ)
      else cheb θ r • Pi.single i (1 : ℝ) + cheb θ (r + 1) • Pi.single j (1 : ℝ) := by
  intro θ
  have hm2 : 2 ≤ M i j := by
    have h1 := M.off_diagonal i j hij
    omega
  have hmpos : (0 : ℝ) < (M i j : ℝ) := by exact_mod_cast (by omega : 0 < M i j)
  have hθpos : 0 < θ := div_pos Real.pi_pos hmpos
  have hθlt : θ < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < M i j))
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθpos hθlt).ne'
  have hc : titsForm M i j = -Real.cos θ := by simp [titsForm, hM, θ]
  have hcj : titsForm M j i = -Real.cos θ := by rw [titsForm_symm, hc]
  induction r with
  | zero =>
    rw [altMat, Matrix.one_mulVec]
    simp [cheb_zero, cheb_one hsin]
  | succ r ih =>
    rw [altMat, ← Matrix.mulVec_mulVec, ih]
    by_cases hr : Even r
    · have hr1 : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using hr
      rw [if_pos hr, if_pos hr, if_neg hr1]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, reflMat_mulVec_basis, titsForm_self, hcj]
      have hrec : 2 * Real.cos θ * cheb θ (r + 1) - cheb θ r = cheb θ (r + 2) := cheb_rec r
      ext p
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination ((Pi.single j (1 : ℝ) : B → ℝ) p) * hrec
    · have hr1 : Even (r + 1) := by simpa [Nat.even_add_one] using hr
      rw [if_neg hr, if_neg hr, if_pos hr1]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, reflMat_mulVec_basis, titsForm_self, hc]
      have hrec : 2 * Real.cos θ * cheb θ (r + 1) - cheb θ r = cheb θ (r + 2) := cheb_rec r
      ext p
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination ((Pi.single i (1 : ℝ) : B → ℝ) p) * hrec

lemma altMat_mulVec_inf (M : CoxeterMatrix B) {i j : B} (_hij : i ≠ j)
    (hM : M i j = 0) (r : ℕ) :
    (altMat M i j r).mulVec (Pi.single i (1 : ℝ)) =
      if Even r then ((r + 1 : ℕ) : ℝ) • Pi.single i (1 : ℝ) + (r : ℝ) • Pi.single j (1 : ℝ)
      else (r : ℝ) • Pi.single i (1 : ℝ) + ((r + 1 : ℕ) : ℝ) • Pi.single j (1 : ℝ) := by
  have hc : titsForm M i j = -1 := by simp [titsForm, hM]
  have hcj : titsForm M j i = -1 := by rw [titsForm_symm, hc]
  induction r with
  | zero =>
    rw [altMat, Matrix.one_mulVec]
    simp
  | succ r ih =>
    rw [altMat, ← Matrix.mulVec_mulVec, ih]
    by_cases hr : Even r
    · have hr1 : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using hr
      rw [if_pos hr, if_pos hr, if_neg hr1]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, reflMat_mulVec_basis, titsForm_self, hcj]
      ext p
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      push_cast
      ring
    · have hr1 : Even (r + 1) := by simpa [Nat.even_add_one] using hr
      rw [if_neg hr, if_neg hr, if_pos hr1]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, reflMat_mulVec_basis, titsForm_self, hc]
      ext p
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      push_cast
      ring

private lemma pow_reflMat_mulVec_self (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j)
    (hM : M i j ≠ 0) :
    ((reflMat M i * reflMat M j) ^ (M i j)).mulVec (Pi.single i (1 : ℝ)) = Pi.single i (1 : ℝ) := by
  rw [← altMat_even_mul, altMat_mulVec_finite M hij hM (2 * M i j)]
  have heven : Even (2 * M i j) := ⟨M i j, two_mul _⟩
  rw [if_pos heven]
  let θ := Real.pi / (M i j : ℝ)
  have hm2 : 2 ≤ M i j := by
    have h1 := M.off_diagonal i j hij
    omega
  have hmpos : (0 : ℝ) < (M i j : ℝ) := by exact_mod_cast (by omega : 0 < M i j)
  have hθpos : 0 < θ := div_pos Real.pi_pos hmpos
  have hθlt : θ < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < M i j))
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθpos hθlt).ne'
  have hmne : (M i j : ℝ) ≠ 0 := hmpos.ne'
  have h2m : cheb θ (2 * M i j) = 0 := by
    change Real.sin (((2 * M i j : ℕ) : ℝ) * θ) / Real.sin θ = 0
    have harg : (((2 * M i j : ℕ) : ℝ) * θ) = 2 * Real.pi := by
      dsimp [θ]
      push_cast
      field_simp [hmne]
    rw [harg, Real.sin_two_pi, zero_div]
  have h2m1 : cheb θ (2 * M i j + 1) = 1 := by
    change Real.sin (((2 * M i j + 1 : ℕ) : ℝ) * θ) / Real.sin θ = 1
    have harg : (((2 * M i j + 1 : ℕ) : ℝ) * θ) = θ + 2 * Real.pi := by
      dsimp [θ]
      push_cast
      field_simp [hmne]
      ring
    rw [harg, Real.sin_add_two_pi, div_self hsin]
  rw [h2m, h2m1, one_smul, zero_smul, add_zero]

private lemma reflMat_pair_pow_mul_symm (M : CoxeterMatrix B) (i j : B) (m : ℕ) :
    (reflMat M i * reflMat M j) ^ m * (reflMat M j * reflMat M i) ^ m = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      (reflMat M i * reflMat M j) ^ (m + 1) * (reflMat M j * reflMat M i) ^ (m + 1)
          = (reflMat M i * reflMat M j) * ((reflMat M i * reflMat M j) ^ m *
              (reflMat M j * reflMat M i) ^ m) * (reflMat M j * reflMat M i) := by
            rw [pow_succ', pow_succ]
            simp only [mul_assoc]
      _ = (reflMat M i * reflMat M j) * 1 * (reflMat M j * reflMat M i) := by rw [ih]
      _ = reflMat M i * (reflMat M j * reflMat M j) * reflMat M i := by
            simp only [mul_one, mul_assoc]
      _ = 1 := by rw [reflMat_mul_self, mul_one, reflMat_mul_self]

lemma reflMat_pair_pow_eq_one (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j)
    (hM : M i j ≠ 0) :
    (reflMat M i * reflMat M j) ^ (M i j) = 1 := by
  let A := (reflMat M i * reflMat M j) ^ (M i j)
  have hAi : A.mulVec (Pi.single i (1 : ℝ)) = Pi.single i (1 : ℝ) :=
    pow_reflMat_mulVec_self M hij hM
  have hB : ((reflMat M j * reflMat M i) ^ (M j i)).mulVec (Pi.single j (1 : ℝ)) =
      Pi.single j (1 : ℝ) :=
    pow_reflMat_mulVec_self M hij.symm (by simpa [M.symmetric] using hM)
  rw [M.symmetric j i] at hB
  have hAj : A.mulVec (Pi.single j (1 : ℝ)) = Pi.single j (1 : ℝ) := by
    calc
      A.mulVec (Pi.single j (1 : ℝ))
          = A.mulVec (((reflMat M j * reflMat M i) ^ (M i j)).mulVec (Pi.single j (1 : ℝ))) := by
            rw [hB]
      _ = (A * (reflMat M j * reflMat M i) ^ (M i j)).mulVec (Pi.single j (1 : ℝ)) := by
            rw [Matrix.mulVec_mulVec]
      _ = (1 : Matrix B B ℝ).mulVec (Pi.single j (1 : ℝ)) := by
            rw [reflMat_pair_pow_mul_symm]
      _ = Pi.single j (1 : ℝ) := Matrix.one_mulVec _
  have hm2 : 2 ≤ M i j := by
    have h1 := M.off_diagonal i j hij
    omega
  let θ := Real.pi / (M i j : ℝ)
  have hmpos : (0 : ℝ) < (M i j : ℝ) := by exact_mod_cast (by omega : 0 < M i j)
  have hθpos : 0 < θ := div_pos Real.pi_pos hmpos
  have hθlt : θ < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < M i j))
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθpos hθlt).ne'
  have hc : titsForm M i j = -Real.cos θ := by simp [titsForm, hM, θ]
  have hcj : titsForm M j i = -Real.cos θ := by rw [titsForm_symm, hc]
  let d : ℝ := 1 - Real.cos θ ^ 2
  have hd_eq : d = Real.sin θ ^ 2 := by
    have := Real.sin_sq_add_cos_sq θ
    dsimp [d]
    linarith
  have hd_ne : d ≠ 0 := by
    rw [hd_eq]
    exact pow_ne_zero 2 hsin
  apply Matrix.ext_of_mulVec_single
  intro q
  rw [Matrix.one_mulVec]
  let v : B → ℝ := Pi.single q (1 : ℝ)
  change A.mulVec v = v
  let α : ℝ := ∑ x : B, titsForm M i x * v x
  let β : ℝ := ∑ x : B, titsForm M j x * v x
  let a : ℝ := (α + Real.cos θ * β) / d
  let b : ℝ := (Real.cos θ * α + β) / d
  let w : B → ℝ := v - a • Pi.single i (1 : ℝ) - b • Pi.single j (1 : ℝ)
  have hwi : (∑ x : B, titsForm M i x * w x) = 0 := by
    have hsum : (∑ x : B, titsForm M i x * w x) =
        α - a * titsForm M i i - b * titsForm M i j := by
      simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, α]
      have s1 : (∑ x : B, titsForm M i x * (a * (Pi.single i (1 : ℝ) : B → ℝ) x)) =
          a * titsForm M i i := by
        simp [Pi.single_apply, mul_comm]
      have s2 : (∑ x : B, titsForm M i x * (b * (Pi.single j (1 : ℝ) : B → ℝ) x)) =
          b * titsForm M i j := by
        simp [Pi.single_apply, mul_comm]
      rw [s1, s2]
    rw [hsum, titsForm_self, hc]
    dsimp [a, b]
    field_simp [hd_ne]
    dsimp [d]
    ring
  have hwj : (∑ x : B, titsForm M j x * w x) = 0 := by
    have hsum : (∑ x : B, titsForm M j x * w x) =
        β - a * titsForm M j i - b * titsForm M j j := by
      simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, β]
      have s1 : (∑ x : B, titsForm M j x * (a * (Pi.single i (1 : ℝ) : B → ℝ) x)) =
          a * titsForm M j i := by
        simp [Pi.single_apply, mul_comm]
      have s2 : (∑ x : B, titsForm M j x * (b * (Pi.single j (1 : ℝ) : B → ℝ) x)) =
          b * titsForm M j j := by
        simp [Pi.single_apply, mul_comm]
      rw [s1, s2]
    rw [hsum, titsForm_self, hcj]
    dsimp [a, b]
    field_simp [hd_ne]
    dsimp [d]
    ring
  have hriw : (reflMat M i).mulVec w = w := by
    rw [reflMat_mulVec, hwi, mul_zero, zero_smul, sub_zero]
  have hrjw : (reflMat M j).mulVec w = w := by
    rw [reflMat_mulVec, hwj, mul_zero, zero_smul, sub_zero]
  have hAw : A.mulVec w = w := by
    change ((reflMat M i * reflMat M j) ^ (M i j)).mulVec w = w
    induction (M i j) with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ihm, ← Matrix.mulVec_mulVec, hrjw, hriw]
  have hv_eq : v = a • Pi.single i (1 : ℝ) + b • Pi.single j (1 : ℝ) + w := by
    ext x
    simp [w]
  rw [hv_eq, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    hAi, hAj, hAw]

lemma reflUnit_isLiftable (M : CoxeterMatrix B) : M.IsLiftable (reflUnit M) := by
  intro i j
  apply Units.ext
  push_cast
  simp only [reflUnit_val]
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal i, pow_one, reflMat_mul_self]
  · by_cases hM : M i j = 0
    · rw [hM, pow_zero]
    · exact reflMat_pair_pow_eq_one M hij hM

lemma cheb_nonneg {m r : ℕ} (hm2 : 2 ≤ m) (hr : r ≤ m) :
    0 ≤ cheb (Real.pi / (m : ℝ)) r := by
  let θ := Real.pi / (m : ℝ)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hθpos : 0 < θ := div_pos Real.pi_pos hmpos
  have hθlt : θ < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < m))
  have hsinpos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθpos hθlt
  have harg_nonneg : 0 ≤ (r : ℝ) * θ := by positivity
  have harg_le : (r : ℝ) * θ ≤ Real.pi := by
    calc
      (r : ℝ) * θ ≤ (m : ℝ) * θ := mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hθpos.le
      _ = Real.pi := mul_div_cancel₀ _ hmpos.ne'
  exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi harg_nonneg harg_le) hsinpos.le

lemma cheb_pos {m r : ℕ} (hm2 : 2 ≤ m) (hr0 : 0 < r) (hr : r < m) :
    0 < cheb (Real.pi / (m : ℝ)) r := by
  let θ := Real.pi / (m : ℝ)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hθpos : 0 < θ := div_pos Real.pi_pos hmpos
  have hθlt : θ < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < m))
  have hsinpos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθpos hθlt
  have harg_pos : 0 < (r : ℝ) * θ := mul_pos (by exact_mod_cast hr0) hθpos
  have harg_lt : (r : ℝ) * θ < Real.pi := by
    calc
      (r : ℝ) * θ < (m : ℝ) * θ := mul_lt_mul_of_pos_right (by exact_mod_cast hr) hθpos
      _ = Real.pi := mul_div_cancel₀ _ hmpos.ne'
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt) hsinpos

end DihedralAnalysis

section Faithfulness

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- The Tits representation `M.Group →* (Matrix B B ℝ)ˣ`. -/
noncomputable def titsRep (M : CoxeterMatrix B) : M.Group →* (Matrix B B ℝ)ˣ :=
  M.toCoxeterSystem.lift ⟨reflUnit M, reflUnit_isLiftable M⟩

lemma titsRep_simple (M : CoxeterMatrix B) (i : B) :
    (titsRep M (M.toCoxeterSystem.simple i)).val = reflMat M i := by
  rw [titsRep, CoxeterSystem.lift_apply_simple]
  rfl

lemma titsRep_alternatingWord (M : CoxeterMatrix B) (i j : B) (r : ℕ) :
    (titsRep M (M.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord i j r))).val =
      altMat M i j r := by
  induction r with
  | zero => simp [CoxeterSystem.alternatingWord, altMat]
  | succ r ih =>
    rw [CoxeterSystem.alternatingWord_succ', CoxeterSystem.wordProd_cons, map_mul,
      Units.val_mul, ih, altMat]
    split_ifs <;> rw [titsRep_simple]

/-- Nonzero nonnegative vectors in `B → ℝ`. -/
def IsPosVec (v : B → ℝ) : Prop :=
  (∀ k, 0 ≤ v k) ∧ v ≠ 0

section PosVec

lemma isPosVec_single {B : Type*} [DecidableEq B] (i : B) :
    IsPosVec (Pi.single i (1 : ℝ)) := by
  refine ⟨fun k => ?_, fun h => ?_⟩
  · simp [Pi.single_apply]
    split_ifs <;> norm_num
  · have := congrFun h i
    simp at this

lemma isPosVec_add_smul {B : Type*} {u v : B → ℝ} {a b : ℝ} (hu : IsPosVec u) (hv : IsPosVec v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    IsPosVec (a • u + b • v) := by
  refine ⟨fun k => add_nonneg (mul_nonneg ha (hu.1 k)) (mul_nonneg hb (hv.1 k)), ?_⟩
  intro hzero
  by_cases ha0 : 0 < a
  · apply hu.2
    ext k
    have hk := congrFun hzero k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    have h1 : 0 ≤ a * u k := mul_nonneg ha (hu.1 k)
    have h2 : 0 ≤ b * v k := mul_nonneg hb (hv.1 k)
    have h3 : a * u k = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left ha0.ne'
  · have hb0 : 0 < b := by linarith
    apply hv.2
    ext k
    have hk := congrFun hzero k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    have h1 : 0 ≤ a * u k := mul_nonneg ha (hu.1 k)
    have h2 : 0 ≤ b * v k := mul_nonneg hb (hv.1 k)
    have h3 : b * v k = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left hb0.ne'

end PosVec

omit [Fintype B] [DecidableEq B] in
private lemma greedy_descent_aux (M : CoxeterMatrix B) :
    ∀ (n : ℕ) (w : M.Group) (i j : B),
      M.toCoxeterSystem.length w = n →
      ¬ M.toCoxeterSystem.IsRightDescent w i →
      M.toCoxeterSystem.IsRightDescent w j →
      ∃ r : ℕ, 1 ≤ r ∧ ∃ w' : M.Group,
        w = w' * M.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord i j r) ∧
        M.toCoxeterSystem.length w = M.toCoxeterSystem.length w' + r ∧
        ¬ M.toCoxeterSystem.IsRightDescent w' i ∧ ¬ M.toCoxeterSystem.IsRightDescent w' j := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w i j hlen hi hj
    let cs := M.toCoxeterSystem
    let w₁ := w * cs.simple j
    have hj_lt : cs.length (w * cs.simple j) < cs.length w := hj
    have hmul := cs.length_mul_simple w j
    have hlen1 : cs.length w = cs.length w₁ + 1 := by
      dsimp only [w₁]
      omega
    have hw_eq : w = w₁ * cs.simple j := by
      simp only [w₁, mul_assoc, cs.simple_mul_simple_self, mul_one]
    have hnotj : ¬ cs.IsRightDescent w₁ j := by
      intro hc
      have : cs.length (w₁ * cs.simple j) < cs.length w₁ := hc
      rw [← hw_eq] at this
      omega
    by_cases hni : ¬ cs.IsRightDescent w₁ i
    · refine ⟨1, le_rfl, w₁, ?_, ?_, hni, hnotj⟩
      · dsimp only [cs] at hw_eq
        simp [CoxeterSystem.alternatingWord, hw_eq]
      · exact hlen1
    · push Not at hni
      obtain ⟨r', hr', w', hw1_eq, hlen', hw'j, hw'i⟩ :=
        ih (cs.length w₁) (hlen ▸ hj_lt) w₁ j i rfl hnotj hni
      refine ⟨r' + 1, by omega, w', ?_, ?_, hw'i, hw'j⟩
      · rw [hw_eq, hw1_eq, mul_assoc, ← cs.wordProd_concat, ← CoxeterSystem.alternatingWord_succ]
      · rw [hlen1, hlen']
        omega

omit [Fintype B] [DecidableEq B] in
private lemma alternating_bound (M : CoxeterMatrix B) {w w' : M.Group} {i j : B} {r : ℕ}
    (hij : i ≠ j) (hM : M i j ≠ 0)
    (hw : w = w' * M.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord i j r))
    (hlen : M.toCoxeterSystem.length w = M.toCoxeterSystem.length w' + r)
    (hi : ¬ M.toCoxeterSystem.IsRightDescent w i) :
    r < M i j := by
  let cs := M.toCoxeterSystem
  have hred : cs.IsReduced (CoxeterSystem.alternatingWord i j r) := by
    have h1 : cs.length w ≤ cs.length w' +
        cs.length (cs.wordProd (CoxeterSystem.alternatingWord i j r)) := by
      rw [hw]
      exact cs.length_mul_le _ _
    have h2 : cs.length (cs.wordProd (CoxeterSystem.alternatingWord i j r)) ≤
        (CoxeterSystem.alternatingWord i j r).length := cs.length_wordProd_le _
    rw [CoxeterSystem.length_alternatingWord] at h2
    change cs.length (cs.wordProd (CoxeterSystem.alternatingWord i j r)) =
      (CoxeterSystem.alternatingWord i j r).length
    rw [CoxeterSystem.length_alternatingWord]
    dsimp only [cs] at h1 h2 ⊢
    omega
  have hr_le : r ≤ M i j := by
    by_contra! hgt
    exact cs.not_isReduced_alternatingWord i j hM hgt hred
  refine lt_of_le_of_ne hr_le ?_
  intro hr_eq
  subst hr_eq
  have hm2 : 2 ≤ M i j := by
    have := M.off_diagonal i j hij
    omega
  have hswap : cs.wordProd (CoxeterSystem.alternatingWord i j (M i j)) =
      cs.wordProd (CoxeterSystem.alternatingWord j i (M i j)) := by
    have h := cs.prod_alternatingWord_eq_prod_alternatingWord_sub i j (M i j) (by omega)
    rwa [show M i j * 2 - M i j = M i j by omega] at h
  have hsplit : CoxeterSystem.alternatingWord j i (M i j) =
      (CoxeterSystem.alternatingWord i j (M i j - 1)).concat i := by
    conv_lhs => rw [show M i j = (M i j - 1) + 1 by omega]
    rfl
  have hwi : w * cs.simple i =
      w' * cs.wordProd (CoxeterSystem.alternatingWord i j (M i j - 1)) := by
    rw [hw, hswap, hsplit, cs.wordProd_concat, mul_assoc w', mul_assoc _ (cs.simple i),
      cs.simple_mul_simple_self, mul_one]
  have hlen_lt : cs.length (w * cs.simple i) < cs.length w := by
    calc
      cs.length (w * cs.simple i)
          ≤ cs.length w' + cs.length (cs.wordProd (CoxeterSystem.alternatingWord i j (M i j - 1))) := by
            rw [hwi]
            exact cs.length_mul_le _ _
      _ ≤ cs.length w' + (M i j - 1) := by
            have := cs.length_wordProd_le (CoxeterSystem.alternatingWord i j (M i j - 1))
            rw [CoxeterSystem.length_alternatingWord] at this
            omega
      _ < cs.length w' + M i j := by omega
      _ = cs.length w := hlen.symm
  exact hi hlen_lt

private lemma titsRep_pos_aux (M : CoxeterMatrix B) :
    ∀ (n : ℕ) (w : M.Group) (i : B),
      M.toCoxeterSystem.length w = n →
      ¬ M.toCoxeterSystem.IsRightDescent w i →
      IsPosVec ((titsRep M w).val.mulVec (Pi.single i (1 : ℝ))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w i hlen hi
    let cs := M.toCoxeterSystem
    by_cases hw1 : w = 1
    · subst hw1
      rw [map_one, Units.val_one, Matrix.one_mulVec]
      exact isPosVec_single i
    · obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw1
      have hij : i ≠ j := by
        intro heq
        subst heq
        exact hi hj
      obtain ⟨r, hr1, w', hw_eq, hlen', hw'i, hw'j⟩ :=
        greedy_descent_aux M n w i j hlen hi hj
      have hlt' : cs.length w' < n := by
        dsimp only [cs]
        omega
      have hu := ih (cs.length w') hlt' w' i rfl hw'i
      have hv := ih (cs.length w') hlt' w' j rfl hw'j
      have hsplit : (titsRep M w).val.mulVec (Pi.single i (1 : ℝ)) =
          (titsRep M w').val.mulVec
            ((altMat M i j r).mulVec (Pi.single i (1 : ℝ))) := by
        conv_lhs => rw [hw_eq, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
        rw [titsRep_alternatingWord]
      rw [hsplit]
      by_cases hM : M i j = 0
      · rw [altMat_mulVec_inf M hij hM r]
        split_ifs
        · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
          exact isPosVec_add_smul hu hv (by positivity) (by positivity) (by positivity)
        · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
          exact isPosVec_add_smul hu hv (by positivity) (by positivity) (by positivity)
      · have hr_lt : r < M i j := alternating_bound M hij hM hw_eq hlen' hi
        have hm2 : 2 ≤ M i j := by
          have := M.off_diagonal i j hij
          omega
        let θ := Real.pi / (M i j : ℝ)
        have hcr : 0 ≤ cheb θ r := cheb_nonneg hm2 (by omega)
        have hcr1 : 0 ≤ cheb θ (r + 1) := cheb_nonneg hm2 (by omega)
        have hcr_pos : 0 < cheb θ r := cheb_pos hm2 hr1 hr_lt
        rw [altMat_mulVec_finite M hij hM r]
        split_ifs
        · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
          exact isPosVec_add_smul hu hv hcr1 hcr (by linarith)
        · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
          exact isPosVec_add_smul hu hv hcr hcr1 (by linarith)

lemma titsRep_injective (M : CoxeterMatrix B) : Function.Injective (titsRep M) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hw1
  let cs := M.toCoxeterSystem
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw1
  let w₁ := w * cs.simple i
  have hw_eq : w = w₁ * cs.simple i := by
    simp only [w₁, mul_assoc, cs.simple_mul_simple_self, mul_one]
  have hni : ¬ cs.IsRightDescent w₁ i := by
    intro hc
    have h1 : cs.length (w₁ * cs.simple i) < cs.length w₁ := hc
    rw [← hw_eq] at h1
    have h2 : cs.length w₁ < cs.length w := hi
    omega
  have hpos := titsRep_pos_aux M (cs.length w₁) w₁ i rfl hni
  have hrep : (titsRep M w₁).val = reflMat M i := by
    change (titsRep M (w * cs.simple i)).val = reflMat M i
    rw [map_mul, hw, one_mul, titsRep_simple]
  have hneg : (titsRep M w₁).val.mulVec (Pi.single i (1 : ℝ)) = -(Pi.single i (1 : ℝ)) := by
    rw [hrep, reflMat_mulVec_self]
  have hcoord := hpos.1 i
  rw [hneg, Pi.neg_apply, Pi.single_eq_same] at hcoord
  linarith

end Faithfulness

section FactorizationAndMalcev

/-- Embed `titsRep` into matrices over the finitely generated `ℤ`-subalgebra generated by
the entries of the Tits bilinear form. -/
lemma exists_finiteType_domain_rep {B : Type} [Fintype B] [DecidableEq B]
    (M : CoxeterMatrix B) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra.FiniteType ℤ R)
      (ρ : M.Group →* (Matrix B B R)ˣ), Function.Injective ρ := by
  let E : Set ℝ := Set.range fun p : B × B => titsForm M p.1 p.2
  have hEfin : E.Finite := Set.finite_range _
  let R : Subalgebra ℤ ℝ := Algebra.adjoin ℤ E
  have hFT : Algebra.FiniteType ℤ R := Algebra.FiniteType.adjoin_of_finite hEfin
  have hrefl_mem : ∀ i p q : B, reflMat M i p q ∈ R := by
    intro i p q
    dsimp [reflMat]
    refine Subalgebra.sub_mem _ ?_ ?_
    · split_ifs
      · exact R.one_mem
      · exact R.zero_mem
    · split_ifs
      · refine Subalgebra.mul_mem _ ?_ ?_
        · exact_mod_cast R.natCast_mem 2
        · exact Algebra.subset_adjoin ⟨(i, q), rfl⟩
      · exact R.zero_mem
  let reflMatR (i : B) : Matrix B B R :=
    Matrix.of fun p q => ⟨reflMat M i p q, hrefl_mem i p q⟩
  have hmap (i : B) : R.val.mapMatrix (reflMatR i) = reflMat M i := by
    ext p q
    rfl
  have hinjMat : Function.Injective (R.val.mapMatrix (m := B)) := by
    intro X Y hXY
    ext p q
    exact congrFun (congrFun hXY p) q
  have hrefl_sq (i : B) : reflMatR i * reflMatR i = 1 := by
    apply hinjMat
    rw [map_mul, map_one, hmap, reflMat_mul_self]
  let reflUnitR (i : B) : (Matrix B B R)ˣ :=
    ⟨reflMatR i, reflMatR i, hrefl_sq i, hrefl_sq i⟩
  have hlift : M.IsLiftable reflUnitR := by
    intro i j
    apply Units.ext
    push_cast
    apply hinjMat
    rw [map_pow, map_mul, map_one]
    change (reflMat M i * reflMat M j) ^ (M i j) = 1
    by_cases hij : i = j
    · subst hij
      rw [M.diagonal i, pow_one, reflMat_mul_self]
    · by_cases hM : M i j = 0
      · rw [hM, pow_zero]
      · exact reflMat_pair_pow_eq_one M hij hM
  let ρ : M.Group →* (Matrix B B R)ˣ := M.toCoxeterSystem.lift ⟨reflUnitR, hlift⟩
  let incl : (Matrix B B R)ˣ →* (Matrix B B ℝ)ˣ := Units.map R.val.mapMatrix.toMonoidHom
  have hcomp : incl.comp ρ = titsRep M := by
    apply M.toCoxeterSystem.ext_simple
    intro i
    apply Units.ext
    change R.val.mapMatrix ((ρ (M.toCoxeterSystem.simple i)).val) =
      (titsRep M (M.toCoxeterSystem.simple i)).val
    rw [CoxeterSystem.lift_apply_simple, titsRep_simple]
    exact hmap i
  refine ⟨R, inferInstance, inferInstance, hFT, ρ, ?_⟩
  have hinj_tits : Function.Injective (⇑incl ∘ ⇑ρ) := by
    change Function.Injective (incl.comp ρ)
    rw [hcomp]
    exact titsRep_injective M
  exact Function.Injective.of_comp hinj_tits

lemma isJacobsonRing_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_sInf_maximal]
  intro I hI
  by_cases hbot : I = ⊥
  · subst hbot
    refine ⟨{J : Ideal ℤ | J.IsMaximal}, fun _ hJ => Or.inl hJ, ?_⟩
    apply le_antisymm
    · exact bot_le
    · intro x hx
      rw [Ideal.mem_sInf] at hx
      by_contra hx0
      obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible hp_int.irreducible
      have hmem : x ∈ Ideal.span {(p : ℤ)} := hx hmax
      have hdvd : (p : ℤ) ∣ x := Ideal.mem_span_singleton.mp hmem
      have hdvd_nat : p ∣ x.natAbs := Int.natCast_dvd.mp hdvd
      have hpos : 0 < x.natAbs := Int.natAbs_pos.mpr hx0
      have hle := Nat.le_of_dvd hpos hdvd_nat
      omega
  · refine ⟨{I}, fun J hJ => Or.inl (hJ ▸ hI.isMaximal hbot), ?_⟩
    simp

lemma exists_pos_nat_cast_eq_zero_of_module_finite_int
    (F : Type*) [Field F] [instAlg : Algebra ℤ F]
    (hfin : @Module.Finite ℤ F _ _ instAlg.toModule) :
    ∃ n : ℕ, 0 < n ∧ (n : F) = 0 := by
  by_cases h2 : (2 : F) = 0
  · exact ⟨2, by omega, h2⟩
  · have hInt : Algebra.IsIntegral ℤ F := @Algebra.IsIntegral.of_finite ℤ F _ _ instAlg hfin
    have hint : IsIntegral ℤ ((2 : F)⁻¹) := @Algebra.IsIntegral.isIntegral ℤ F _ _ instAlg hInt ((2 : F)⁻¹)
    obtain ⟨p, hpMonic, hpEval⟩ := hint
    let d := p.natDegree
    let z : ℤ := 1 + 2 * ∑ k ∈ Finset.range d, p.coeff k * (2 : ℤ) ^ (d - 1 - k)
    have hz_odd : z % 2 = 1 := by
      dsimp [z]
      omega
    have hz_ne : z ≠ 0 := by omega
    have hpow : (2 : F) ^ d ≠ 0 := pow_ne_zero d h2
    have heval : (2 : F) ^ d * Polynomial.eval₂ (algebraMap ℤ F) ((2 : F)⁻¹) p = 0 := by
      rw [hpEval, mul_zero]
    rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum] at heval
    have hsum : (∑ i ∈ Finset.range (d + 1),
        (2 : F) ^ d * (algebraMap ℤ F (p.coeff i) * ((2 : F)⁻¹) ^ i)) = (z : F) := by
      rw [Finset.sum_range_succ, hpMonic.coeff_natDegree]
      simp only [map_one, one_mul, inv_pow, mul_inv_cancel₀ hpow]
      have htail : (∑ i ∈ Finset.range d,
          (2 : F) ^ d * (algebraMap ℤ F (p.coeff i) * (((2 : F) ^ i)⁻¹))) =
          2 * ∑ i ∈ Finset.range d, (p.coeff i : F) * (2 : F) ^ (d - 1 - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hklt : k < d := Finset.mem_range.mp hk
        have hsplit : d = (d - 1 - k) + 1 + k := by omega
        calc
          (2 : F) ^ d * (algebraMap ℤ F (p.coeff k) * ((2 : F) ^ k)⁻¹)
              = (p.coeff k : F) * ((2 : F) ^ ((d - 1 - k) + 1 + k) * ((2 : F) ^ k)⁻¹) := by
                rw [eq_intCast, ← hsplit]; ring
          _ = (p.coeff k : F) * ((2 : F) ^ (d - 1 - k) * 2 * (2 : F) ^ k * ((2 : F) ^ k)⁻¹) := by
                rw [pow_add, pow_add, pow_one]
          _ = (p.coeff k : F) * ((2 : F) ^ (d - 1 - k) * 2) := by
                rw [mul_assoc _ ((2 : F) ^ k), mul_inv_cancel₀ (pow_ne_zero k h2), mul_one]
          _ = 2 * ((p.coeff k : F) * (2 : F) ^ (d - 1 - k)) := by ring
      rw [htail]
      push_cast [z]
      ring
    have hzF : (z : F) = 0 := hsum ▸ heval
    refine ⟨z.natAbs, Int.natAbs_pos.mpr hz_ne, ?_⟩
    rcases Int.natAbs_eq z with h | h
    · have hF := congrArg (Int.cast : ℤ → F) h
      rw [hzF, Int.cast_natCast] at hF
      exact hF.symm
    · have hF := congrArg (Int.cast : ℤ → F) h
      rw [hzF, Int.cast_neg, Int.cast_natCast] at hF
      exact neg_eq_zero.mp hF.symm

lemma finite_of_field_module_finite_int
    (F : Type*) [Field F] [instAlg : Algebra ℤ F]
    (hfin : @Module.Finite ℤ F _ _ instAlg.toModule) : Finite F := by
  obtain ⟨n, hn_pos, hnF⟩ := exists_pos_nat_cast_eq_zero_of_module_finite_int F hfin
  obtain ⟨k, f, hf⟩ := @Module.Finite.exists_fin' ℤ F _ _ instAlg.toModule hfin
  let g : (Fin k → Fin n) → F := fun v => f (fun i => ((v i).val : ℤ))
  refine Finite.of_surjective g ?_
  intro y
  obtain ⟨x, rfl⟩ := hf y
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn_pos
  refine ⟨fun i => ⟨(x i % (n : ℤ)).toNat, ?_⟩, ?_⟩
  · have hlt := Int.emod_lt_of_pos (x i) hnZ
    have hnonneg := Int.emod_nonneg (x i) hnZ.ne'
    omega
  · dsimp [g]
    have hdecomp : x - (fun i => (((x i % (n : ℤ)).toNat : ℕ) : ℤ)) =
        (n : ℤ) • fun i => x i / (n : ℤ) := by
      ext i
      have hnonneg := Int.emod_nonneg (x i) hnZ.ne'
      have htoNat : ((x i % (n : ℤ)).toNat : ℤ) = x i % (n : ℤ) := Int.toNat_of_nonneg hnonneg
      have hdiv := Int.mul_ediv_add_emod (x i) (n : ℤ)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, htoNat]
      linarith
    have hzero : f (x - fun i => (((x i % (n : ℤ)).toNat : ℕ) : ℤ)) = 0 := by
      rw [hdecomp]
      change f.toAddMonoidHom ((n : ℤ) • fun i => x i / (n : ℤ)) = 0
      rw [map_zsmul, zsmul_eq_mul, Int.cast_natCast, hnF, zero_mul]
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero.symm

lemma exists_finite_ringHom_ne_zero {R : Type} [CommRing R] [IsDomain R] [Algebra.FiniteType ℤ R]
    {a : R} (ha : a ≠ 0) :
    ∃ (F : Type) (_ : CommRing F) (_ : Finite F) (φ : R →+* F), φ a ≠ 0 := by
  let S := Localization.Away a
  have hinj : Function.Injective (algebraMap R S) :=
    IsLocalization.injective S (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ha))
  have hnt : Nontrivial S := nontrivial_of_ne (algebraMap R S 1) (algebraMap R S 0)
    (fun h => one_ne_zero (hinj h))
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let F := S ⧸ m
  let _ : Field F := Ideal.Quotient.field m
  have _ : IsJacobsonRing ℤ := isJacobsonRing_int
  have hfinMod := finite_of_finite_type_of_isJacobsonRing ℤ F
  have hfin : Finite F := finite_of_field_module_finite_int F hfinMod
  let φ : R →+* F := (Ideal.Quotient.mk m).comp (algebraMap R S)
  have hunitS : IsUnit (algebraMap R S a) := IsLocalization.Away.algebraMap_isUnit a
  have hunitF : IsUnit (φ a) := hunitS.map (Ideal.Quotient.mk m)
  exact ⟨F, inferInstance, hfin, φ, hunitF.ne_zero⟩

end FactorizationAndMalcev

theorem solution : OMA.R_mo_121539_R1.H3 := by
  intro B _ M
  classical
  let _ : Fintype B := Fintype.ofFinite B
  obtain ⟨R, _, _, hFT, ρ, hρ_inj⟩ := exists_finiteType_domain_rep M
  rw [Group.residuallyFinite_iff_exists_finiteIndex]
  intro w hw
  have hne1 : ρ w ≠ 1 := fun h => hw (hρ_inj (h.trans (map_one ρ).symm))
  have hmne : (ρ w).val ≠ (1 : Matrix B B R) := fun h => hne1 (Units.ext h)
  have hentry : ∃ p q : B, (ρ w).val p q ≠ (1 : Matrix B B R) p q := by
    by_contra h
    push Not at h
    apply hmne
    ext p q
    exact h p q
  obtain ⟨p, q, hpq⟩ := hentry
  let a : R := (ρ w).val p q - (1 : Matrix B B R) p q
  have ha : a ≠ 0 := sub_ne_zero.mpr hpq
  obtain ⟨F, _, hFinF, φ, hφa⟩ := exists_finite_ringHom_ne_zero ha
  let ψ : M.Group →* (Matrix B B F)ˣ := (Units.map φ.mapMatrix.toMonoidHom).comp ρ
  have _ : Finite (Matrix B B F) := inferInstance
  have _ : Finite (Matrix B B F)ˣ := inferInstance
  have hfinIdx : ψ.ker.FiniteIndex := inferInstance
  refine ⟨ψ.ker, hfinIdx, ?_⟩
  intro hker
  rw [MonoidHom.mem_ker] at hker
  have hval : (ψ w).val = φ.mapMatrix (1 : Matrix B B R) := by
    rw [congrArg Units.val hker, Units.val_one, ← map_one φ.mapMatrix]
  have hentryF := congrFun (congrFun hval p) q
  change φ ((ρ w).val p q) = φ ((1 : Matrix B B R) p q) at hentryF
  apply hφa
  dsimp [a]
  rw [map_sub, hentryF, sub_self]

end OMA.P_mo_121539_R1_H3

theorem OMA.solution : OMA.R_mo_121539_R1.H3 := OMA.P_mo_121539_R1_H3.solution

