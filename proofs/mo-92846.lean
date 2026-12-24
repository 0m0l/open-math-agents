import OMAStatements.S_mo_92846
import Mathlib

open Matrix

namespace MO92846

lemma orth_iff {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) :
    O ∈ Matrix.orthogonalGroup (Fin n) ℝ ↔ O * O.transpose = 1 :=
  Matrix.mem_orthogonalGroup_iff (Fin n) ℝ

lemma mmt_apply {n : ℕ} (O B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (O * B * O.transpose) i j = ∑ p, ∑ q, O i p * B p q * O j q := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma mmt_rows {n : ℕ} (r : Fin n → Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (Matrix.of r * B * (Matrix.of r).transpose) i j = r i ⬝ᵥ (B *ᵥ r j) := by
  rw [mmt_apply]
  simp only [Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

lemma skew_dot {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A) (x y : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = -((A *ᵥ x) ⬝ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, Matrix.neg_mulVec, neg_dotProduct]

lemma exists_pair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) (h0 : A ≠ 0) :
    ∃ (u w : Fin n → ℝ) (α : ℝ), u ⬝ᵥ u = 1 ∧ w ⬝ᵥ w = 1 ∧ u ⬝ᵥ w = 0 ∧
      A *ᵥ u = α • w ∧ A *ᵥ w = -α • u := by
  classical
  have hct : A.conjTranspose = -A := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hA]
  have hH : (A.conjTranspose * A).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  have hne : A.conjTranspose * A ≠ 0 := fun h => h0 (Matrix.conjTranspose_mul_self_eq_zero.mp h)
  obtain ⟨j, hj⟩ : ∃ j, hH.eigenvalues j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (hH.eigenvalues_eq_zero_iff.mp (funext hc))
  have hu : (A.conjTranspose * A) *ᵥ WithLp.ofLp (hH.eigenvectorBasis j) =
      hH.eigenvalues j • WithLp.ofLp (hH.eigenvectorBasis j) := hH.mulVec_eigenvectorBasis j
  have huu : WithLp.ofLp (hH.eigenvectorBasis j) ⬝ᵥ WithLp.ofLp (hH.eigenvectorBasis j) = 1 := by
    have h1 := orthonormal_iff_ite.mp (hH.eigenvectorBasis).orthonormal j j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    simpa using h1
  generalize WithLp.ofLp (hH.eigenvectorBasis j) = u at hu huu
  generalize hH.eigenvalues j = μ at hu hj
  have hAA : A *ᵥ (A *ᵥ u) = -(μ • u) := by
    rw [← hu, hct, Matrix.neg_mul, Matrix.neg_mulVec, neg_neg, Matrix.mulVec_mulVec]
  have hμeq : (A *ᵥ u) ⬝ᵥ (A *ᵥ u) = μ := by
    have : u ⬝ᵥ (A *ᵥ (A *ᵥ u)) = -((A *ᵥ u) ⬝ᵥ (A *ᵥ u)) := skew_dot hA u (A *ᵥ u)
    rw [hAA, dotProduct_neg, dotProduct_smul, huu, smul_eq_mul, mul_one] at this
    linarith
  have hμpos : 0 < μ := by
    have : 0 ≤ (A *ᵥ u) ⬝ᵥ (A *ᵥ u) := by
      simp only [dotProduct]; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    rw [hμeq] at this; exact lt_of_le_of_ne this (Ne.symm hj)
  have hα : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμpos
  have hαα : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμpos.le
  generalize Real.sqrt μ = α at hα hαα
  subst hαα
  have huAu : u ⬝ᵥ (A *ᵥ u) = 0 := by
    have := skew_dot hA u u; rw [dotProduct_comm (A *ᵥ u) u] at this; linarith
  refine ⟨u, α⁻¹ • (A *ᵥ u), α, huu, ?_, ?_, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, hμeq, smul_eq_mul, smul_eq_mul]; field_simp
  · rw [dotProduct_smul, huAu, smul_zero]
  · rw [smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
  · rw [Matrix.mulVec_smul, hAA]
    ext i
    simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    field_simp

lemma ext_basis {n : ℕ} (u w : Fin (n+2) → ℝ) (huu : u ⬝ᵥ u = 1) (hww : w ⬝ᵥ w = 1)
    (huw : u ⬝ᵥ w = 0) :
    ∃ r : Fin (n+2) → Fin (n+2) → ℝ, (∀ i j, r i ⬝ᵥ r j = if i = j then 1 else 0) ∧
      r 0 = u ∧ r 1 = w := by
  classical
  have hwu : w ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huw
  let v : Fin (n+2) → EuclideanSpace ℝ (Fin (n+2)) :=
    fun i => if i = 0 then WithLp.toLp 2 u else WithLp.toLp 2 w
  have h10 : (1 : Fin (n+2)) ≠ 0 := by simp
  have hnu : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin (n+2)))‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, EuclideanSpace.inner_toLp_toLp]; simp [huu]
  have hnw : ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin (n+2)))‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, EuclideanSpace.inner_toLp_toLp]; simp [hww]
  have hv : Orthonormal ℝ (({0, 1} : Set (Fin (n+2))).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [v, h10, h10.symm, Set.domRestrict, EuclideanSpace.inner_toLp_toLp, hnu, hnw, huw, hwu]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨fun i => WithLp.ofLp (b i), ?_, ?_, ?_⟩
  · intro i j
    have := orthonormal_iff_ite.mp b.orthonormal j i
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    simpa [eq_comm] using this
  · show WithLp.ofLp (b 0) = u
    rw [hb 0 (by simp)]; simp [v]
  · show WithLp.ofLp (b 1) = w
    rw [hb 1 (by simp)]; simp [v, h10]

def ext2 {m : ℕ} (O2 : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin (m+2)) (Fin (m+2)) ℝ :=
  Matrix.of (vecCons (vecCons 1 0) (vecCons (vecCons 0 (vecCons 1 0))
    (fun k => vecCons 0 (vecCons 0 (O2 k)))))

lemma fin_cases2 {m : ℕ} (i : Fin (m+2)) : i = 0 ∨ i = 1 ∨ ∃ k : Fin m, i = k.succ.succ := by
  rcases Fin.eq_zero_or_eq_succ i with h | ⟨j, rfl⟩
  · exact Or.inl h
  · rcases Fin.eq_zero_or_eq_succ j with h | ⟨k, rfl⟩
    · subst h; exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨k, rfl⟩)

lemma ss_ne_one {m : ℕ} (k : Fin m) : ((k.succ.succ : Fin (m+2)) = 1) ↔ False := by
  constructor
  · intro h; have := congrArg Fin.val h; simp at this
  · intro h; exact h.elim

lemma one_ne_ss {m : ℕ} (k : Fin m) : ((1 : Fin (m+2)) = k.succ.succ) ↔ False := by
  rw [eq_comm]; exact ss_ne_one k

lemma zero_ne_ss {m : ℕ} (k : Fin m) : ((0 : Fin (m+2)) = k.succ.succ) ↔ False := by
  constructor
  · intro h; exact Fin.succ_ne_zero _ h.symm
  · intro h; exact h.elim

lemma ext2_orth {m : ℕ} (O2 : Matrix (Fin m) (Fin m) ℝ) (h : O2 * O2.transpose = 1) :
    ext2 O2 * (ext2 O2).transpose = 1 := by
  have h' : ∀ k l, ∑ p, O2 k p * O2 l p = if k = l then 1 else 0 := by
    intro k l
    have := congrFun (congrFun h k) l
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  ext i j
  rcases fin_cases2 i with rfl | rfl | ⟨k, rfl⟩ <;> rcases fin_cases2 j with rfl | rfl | ⟨l, rfl⟩ <;>
    simp [ext2, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, ss_ne_one, one_ne_ss, zero_ne_ss, h']


lemma SB_ss {m : ℕ} (a : ℕ → ℝ) (k l : Fin m) :
    OMA.S_mo_92846.skewBlockDiagonal (m+2) a k.succ.succ l.succ.succ =
      OMA.S_mo_92846.skewBlockDiagonal m (fun t => a (t+1)) k l := by
  have e1 : ∀ x : ℕ, Even (x + 1 + 1) ↔ Even x := fun x => by
    rw [Nat.even_add_one, Nat.even_add_one, not_not]
  have d1 : ∀ x : ℕ, (x + 1 + 1) / 2 = x / 2 + 1 := fun x => by omega
  simp only [OMA.S_mo_92846.skewBlockDiagonal, Matrix.of_apply, Fin.val_succ, e1, d1]
  simp

lemma key (a : ℕ → ℝ) (i j : ℕ) :
    (if i = 0 then (-1 : ℝ) else 1) *
      (if i + 1 = j ∧ Even i then a (i / 2) else if j + 1 = i ∧ Even j then -a (j / 2) else 0) *
      (if j = 0 then (-1 : ℝ) else 1) =
    (if i + 1 = j ∧ Even i then (fun t => if t = 0 then -a 0 else a t) (i / 2)
      else if j + 1 = i ∧ Even j then -(fun t => if t = 0 then -a 0 else a t) (j / 2) else 0) := by
  simp only [Nat.even_iff]
  split_ifs <;> first | ring1 | (exfalso; omega) | (subst_vars; simp_all) | simp_all

lemma det_fix {n : ℕ} (A O : Matrix (Fin n) (Fin n) ℝ) (hO : O ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (a : ℕ → ℝ) (h : O * A * O.transpose = OMA.S_mo_92846.skewBlockDiagonal n a) :
    ∃ O ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∃ a : ℕ → ℝ,
      O * A * O.transpose = OMA.S_mo_92846.skewBlockDiagonal n a := by
  have hd : O.det = 1 ∨ O.det = -1 := by
    have := congrArg Matrix.det ((orth_iff O).1 hO)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    exact mul_self_eq_one_iff.mp this
  rcases hd with hd | hd
  · exact ⟨O, Matrix.mem_specialOrthogonalGroup_iff.2 ⟨hO, hd⟩, a, h⟩
  · cases n with
    | zero => rw [Matrix.det_isEmpty] at hd; norm_num at hd
    | succ n =>
      let s : Fin (n+1) → ℝ := fun i => if (i : ℕ) = 0 then -1 else 1
      have hDD : Matrix.diagonal s * (Matrix.diagonal s).transpose = 1 := by
        rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; funext i; simp only [s]; split_ifs <;> norm_num
      have hdetD : (Matrix.diagonal s).det = -1 := by
        rw [Matrix.det_diagonal, Fin.prod_univ_succ]; simp [s]
      refine ⟨Matrix.diagonal s * O, Matrix.mem_specialOrthogonalGroup_iff.2
        ⟨mul_mem ((orth_iff _).2 hDD) hO, by rw [Matrix.det_mul, hdetD, hd]; norm_num⟩,
        fun t => if t = 0 then -a 0 else a t, ?_⟩
      have e : Matrix.diagonal s * O * A * (Matrix.diagonal s * O).transpose =
          Matrix.diagonal s * (O * A * O.transpose) * Matrix.diagonal s := by
        rw [Matrix.transpose_mul, Matrix.diagonal_transpose]; simp only [Matrix.mul_assoc]
      rw [e, h]
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [OMA.S_mo_92846.skewBlockDiagonal, Matrix.of_apply, s]
      exact key a i j

theorem orth_form : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.transpose = -A →
    ∃ O ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ a : ℕ → ℝ,
      O * A * O.transpose = OMA.S_mo_92846.skewBlockDiagonal n a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  match n, ih with
  | 0, _ =>
    intro A _
    exact ⟨1, one_mem _, 0, by ext i; exact i.elim0⟩
  | 1, _ =>
    intro A hA
    refine ⟨1, one_mem _, 0, ?_⟩
    have h00 := congrFun (congrFun hA 0) 0
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h00
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [OMA.S_mo_92846.skewBlockDiagonal]
    linarith
  | m + 2, ih =>
    intro A hA
    by_cases h0 : A = 0
    · refine ⟨1, one_mem _, 0, ?_⟩
      subst h0
      ext i j
      simp [OMA.S_mo_92846.skewBlockDiagonal]
    obtain ⟨u, w, α, huu, hww, huw, hAu, hAw⟩ := exists_pair A hA h0
    obtain ⟨r, hr, hr0, hr1⟩ := ext_basis u w huu hww huw
    have hO1 : Matrix.of r ∈ Matrix.orthogonalGroup (Fin (m+2)) ℝ := by
      rw [orth_iff]; ext i j
      rw [Matrix.one_apply, ← hr]; rfl
    have hAr0 : A *ᵥ r 0 = α • r 1 := by rw [hr0, hr1]; exact hAu
    have hAr1 : A *ᵥ r 1 = -α • r 0 := by rw [hr0, hr1]; exact hAw
    set B := Matrix.of r * A * (Matrix.of r).transpose with hBdef
    have hBe : ∀ i j, B i j = r i ⬝ᵥ (A *ᵥ r j) := fun i j => mmt_rows r A i j
    have hBi0 : ∀ i, B i 0 = if i = 1 then α else 0 := by
      intro i; rw [hBe, hAr0, dotProduct_smul, hr, smul_eq_mul]; split_ifs <;> simp
    have hBi1 : ∀ i, B i 1 = if i = 0 then -α else 0 := by
      intro i; rw [hBe, hAr1, dotProduct_smul, hr, smul_eq_mul]; split_ifs <;> simp
    have hB0j : ∀ j, B 0 j = if j = 1 then -α else 0 := by
      intro j; rw [hBe, skew_dot hA, hAr0, smul_dotProduct, hr, smul_eq_mul]
      by_cases hj : j = 1
      · subst hj; simp
      · simp [hj, Ne.symm hj]
    have hB1j : ∀ j, B 1 j = if j = 0 then α else 0 := by
      intro j; rw [hBe, skew_dot hA, hAr1, smul_dotProduct, hr, smul_eq_mul]
      by_cases hj : j = 0
      · subst hj; simp
      · simp [hj, Ne.symm hj]
    have hBskew : B.transpose = -B := by
      rw [hBdef, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    set C : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k l => B k.succ.succ l.succ.succ with hCdef
    have hC : C.transpose = -C := by
      ext k l
      have := congrFun (congrFun hBskew k.succ.succ) l.succ.succ
      simpa [hCdef] using this
    obtain ⟨O2, hO2, a', hO2C⟩ := ih m (by omega) C hC
    refine ⟨ext2 O2 * Matrix.of r, mul_mem ((orth_iff _).2 (ext2_orth O2 ((orth_iff _).1 hO2))) hO1,
      fun t => if t = 0 then -α else a' (t - 1), ?_⟩
    have e : ext2 O2 * Matrix.of r * A * (ext2 O2 * Matrix.of r).transpose =
        ext2 O2 * B * (ext2 O2).transpose := by
      rw [hBdef, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [e]
    have hss : ∀ k l, ∑ p, ∑ q, O2 k p * B p.succ.succ q.succ.succ * O2 l q =
        OMA.S_mo_92846.skewBlockDiagonal m a' k l := by
      intro k l; rw [← hO2C, mmt_apply]; simp only [hCdef, Matrix.of_apply]
    ext i j
    rw [mmt_apply]
    rcases fin_cases2 i with rfl | rfl | ⟨k, rfl⟩ <;> rcases fin_cases2 j with rfl | rfl | ⟨l, rfl⟩
    all_goals simp [Fin.sum_univ_succ, ext2, hBi0, hBi1, hB0j, hB1j, ss_ne_one, one_ne_ss,
      zero_ne_ss, OMA.S_mo_92846.skewBlockDiagonal]
    have e1 : ∀ x : ℕ, Even (x + 1 + 1) ↔ Even x := fun x => by
      rw [Nat.even_add_one, Nat.even_add_one, not_not]
    have d1 : ∀ x : ℕ, (x + 1 + 1) / 2 - 1 = x / 2 := fun x => by omega
    all_goals rw [hss]; simp only [OMA.S_mo_92846.skewBlockDiagonal, Matrix.of_apply, e1, d1]

theorem final : type_of% @OMA.S_mo_92846.main := by
  intro n A hA
  obtain ⟨O, hO, a, h⟩ := orth_form n A hA
  exact det_fix A O hO a h

end MO92846

theorem OMA.solution : type_of% @OMA.S_mo_92846.main := MO92846.final
