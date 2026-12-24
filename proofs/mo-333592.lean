import OMAStatements.S_mo_333592

open OMA.S_mo_333592
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace OMA.P_mo_333592

def Good {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (A : Matrix ι ι ℝ) (a : ι → ℝ) (L : ℝ) : Prop :=
  Aᵀ = -A ∧ A * A = -((k : ℝ) • (1 : Matrix ι ι ℝ)) ∧
  (∀ i, ∑ j, |A i j| = k) ∧ 1 ≤ L ∧
  (∀ i, 1 ≤ a i ∧ a i ≤ L) ∧
  ∀ i j, A i j = 0 ∨ (A i j = 1 ∧ 2 * a j ≤ a i) ∨
    (A i j = -1 ∧ 2 * a i ≤ a j)

lemma extend {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {A : Matrix ι ι ℝ} {a : ι → ℝ} {L : ℝ} (h : Good k A a L) :
    Good (k+1) (fromBlocks A (-1) 1 (-A))
      (Sum.elim a (fun i => 2 * L^2 / a i)) (2 * L^2) := by
  rcases h with ⟨ht, hm, hr, hL, ha, he⟩
  have hK : L ≤ 2 * L^2 := by nlinarith
  have hp (i : ι) : 0 < a i := lt_of_lt_of_le zero_lt_one (ha i).1
  have hpos : 0 < 2 * L^2 := by positivity
  have hlow (i : ι) : 2*L ≤ 2 * L^2 / a i := by
    apply (le_div_iff₀ (hp i)).2
    nlinarith [mul_le_mul_of_nonneg_left (ha i).2 (show 0 ≤ 2*L by linarith)]
  have hflip (i j : ι) (hij : 2 * a j ≤ a i) :
      2 * (2 * L^2 / a i) ≤ 2 * L^2 / a j := by
    rw [mul_comm 2, div_mul_eq_mul_div, div_le_div_iff₀ (hp i) (hp j)]
    nlinarith [mul_le_mul_of_nonneg_left hij hpos.le]
  refine ⟨?_, ?_, ?_, by linarith, ?_, ?_⟩
  · simp [fromBlocks_transpose, fromBlocks_neg, ht]
  · rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul, fromBlocks_neg]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_one, neg_neg,
      hm, add_neg_cancel, neg_add_cancel, smul_zero, neg_zero, fromBlocks_inj]
    constructor
    · rw [Nat.cast_succ, add_smul]; simp [add_comm]
    · rw [Nat.cast_succ, add_smul]; simp [add_comm]
  · intro i
    cases i with
    | inl i =>
      simp [Fintype.sum_sum_type, fromBlocks, hr, Matrix.one_apply, abs_ite]
    | inr i =>
      simp [Fintype.sum_sum_type, fromBlocks, hr, Matrix.one_apply, abs_ite, add_comm]
  · intro i
    cases i with
    | inl i => exact ⟨(ha i).1, (ha i).2.trans hK⟩
    | inr i =>
      exact ⟨by change 1 ≤ 2 * L^2 / a i; linarith [hlow i], (div_le_iff₀ (hp i)).2
        (by nlinarith [mul_le_mul_of_nonneg_left (ha i).1 hpos.le])⟩
  · intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact he i j
      | inr j =>
        by_cases hij : i = j
        · subst j
          right; right
          exact ⟨by simp [fromBlocks, Matrix.one_apply], by
            simpa using (show 2*a i ≤ 2*L^2/a i from by linarith [(ha i).2, hlow i])⟩
        · left; simp [fromBlocks, Matrix.one_apply, hij]
    | inr i =>
      cases j with
      | inl j =>
        by_cases hij : i = j
        · subst j
          right; left
          exact ⟨by simp [fromBlocks, Matrix.one_apply], by
            simpa using (show 2*a i ≤ 2*L^2/a i from by linarith [(ha i).2, hlow i])⟩
        · left; simp [fromBlocks, Matrix.one_apply, hij]
      | inr j =>
        rcases he i j with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; simp [fromBlocks, h0]
        · right; right; exact ⟨by simp [fromBlocks, h1], hflip i j h2⟩
        · right; left; exact ⟨by simp [fromBlocks, h1], hflip j i h2⟩

lemma exists_good (k : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∃ (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (L : ℝ),
      Good k A a L := by
  induction k with
  | zero =>
    exact ⟨1, by decide, 0, fun _ => 1, 1, by simp [Good]⟩
  | succ k ih =>
    obtain ⟨n, hn, A, a, L, h⟩ := ih
    let e : Fin (n+n) ≃ Fin n ⊕ Fin n := finSumFinEquiv.symm
    let B := fromBlocks A (-1) 1 (-A)
    let b := Sum.elim a (fun i => 2*L^2/a i)
    obtain ⟨ht, hm, hr, hL, ha, he⟩ := extend h
    refine ⟨n+n, by omega, B.submatrix e e, b ∘ e, 2*L^2, ?_, ?_, ?_, hL, ?_, ?_⟩
    · change (B.submatrix e e)ᵀ = _
      ext i j
      exact congrFun (congrFun ht (e i)) (e j)
    · rw [submatrix_mul_equiv, hm]
      simp [Matrix.submatrix_smul, Matrix.submatrix_neg]
    · intro i
      change ∑ j, |B (e i) (e j)| = _
      exact (e.sum_comp (fun j => |B (e i) j|)).trans (hr (e i))
    · exact fun i => ha (e i)
    · exact fun i j => he (e i) (e j)

lemma coeff {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : z = 0 ∨ (z = 1 ∧ 2*y ≤ x) ∨ (z = -1 ∧ 2*x ≤ y)) :
    |z| / 3 ≤ (x-y)/(x+y)*z := by
  rcases h with rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · simp
  · simp only [abs_one, mul_one]
    apply (le_div_iff₀ (by positivity : 0 < x+y)).2
    linarith
  · simp only [abs_neg, abs_one, mul_neg, mul_one]
    rw [← neg_div]
    apply (le_div_iff₀ (by positivity : 0 < x+y)).2
    linarith

end OMA.P_mo_333592

open OMA.P_mo_333592

theorem OMA.solution : type_of% @OMA.S_mo_333592.main := by
  intro ⟨C, hC⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (3*|C|+1)
  have hp : 0 < (N : ℝ) := by linarith [abs_nonneg C]
  obtain ⟨n, hn, A, a, L, ht, hm, hr, hL, ha, he⟩ := exists_good (N^2)
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hnorm := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [conjTranspose_eq_transpose_of_trivial, ht, neg_mul, hm, neg_neg, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ((N^2 : ℕ) : ℝ)), CStarRing.norm_one,
    mul_one, Nat.cast_pow] at hnorm
  have hnA : ‖A‖ = N := by nlinarith [norm_nonneg A]
  let X := (1/(N:ℝ)) • A
  have hX : ‖X‖ ≤ 1 := by
    simp [X, norm_smul, Real.norm_eq_abs, abs_of_pos hp, hnA, hp.ne']
  let M : Matrix (Fin n) (Fin n) ℝ := fun i j => (a i - a j)/(a i + a j)
  let B := Matrix.hadamard M A
  have hB : ‖B‖ ≤ C*N := by
    have h := hC n n hn hn a a (fun i => by linarith [(ha i).1])
      (fun i => by linarith [(ha i).1]) X hX
    change ‖Matrix.hadamard M ((1/(N:ℝ)) • A)‖ ≤ C at h
    rw [hadamard_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1/(N:ℝ)),
      one_div, inv_mul_le_iff₀ hp] at h
    simpa [B, mul_comm] using h
  have hrow (i : Fin n) : (N:ℝ)^2/3 ≤ ∑ j, B i j := by
    rw [← Nat.cast_pow, ← hr i, Finset.sum_div]
    exact Finset.sum_le_sum fun j _ => coeff (by linarith [(ha i).1])
      (by linarith [(ha j).1]) (he i j)
  let v : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv _ _).symm (fun _ => 1)
  let w : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv _ _).symm (B *ᵥ v)
  have hv : ‖v‖^2 = n := by simp [EuclideanSpace.real_norm_sq_eq, v]
  have hw : (n:ℝ)*((N:ℝ)^2/3)^2 ≤ ‖w‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ = ∑ _ : Fin n, ((N:ℝ)^2/3)^2 := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        have hs := (sq_le_sq₀ (by positivity : 0 ≤ (N:ℝ)^2/3)
          (le_trans (by positivity : 0 ≤ (N:ℝ)^2/3) (hrow i))).2 (hrow i)
        simpa [w, v, Matrix.mulVec, dotProduct] using hs
  have hmv := Matrix.l2_opNorm_mulVec B v
  change ‖w‖ ≤ ‖B‖ * ‖v‖ at hmv
  have hb' : (N:ℝ)^2/3 ≤ ‖B‖ := by
    have hs := (sq_le_sq₀ (norm_nonneg w) (by positivity : 0 ≤ ‖B‖ * ‖v‖)).2 hmv
    rw [mul_pow, hv] at hs
    have hnn : 0 < (n : ℝ) := by exact_mod_cast hn
    have hh : ((N:ℝ)^2/3)^2 ≤ ‖B‖^2 := by
      apply (mul_le_mul_iff_right₀ hnn).1
      linarith [mul_comm (↑n : ℝ) (((N:ℝ)^2/3)^2)]
    exact (sq_le_sq₀ (by positivity) (norm_nonneg B)).1 hh
  have hnc : 3*C < (N:ℝ) := by linarith [le_abs_self C]
  nlinarith [mul_pos hp (sub_pos.mpr hnc)]
