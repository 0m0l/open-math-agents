import OMAStatements.S_mo_125073
import Mathlib
-- Credit: @pankajarm

namespace OMA.X169A

open OMA.S_mo_125073 Matrix


lemma br_apply (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℂ) : matBr n X Y = X * Y - Y * X := rfl

lemma blk_mul (k m : ℕ) (v₁ v₂ : Fin k → ℂ) (A₁ A₂ : Matrix (Fin m) (Fin m) ℂ) :
    blockExt k m v₁ A₁ * blockExt k m v₂ A₂ = blockExt k m (v₁ + v₂) (A₁ * A₂) := by
  ext r c
  rcases r with i | (u | i) <;> rcases c with j | (w | j) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, blockExt, Finset.sum_ite_eq, Finset.sum_ite_eq',
      add_comm]

lemma blk_one (k m : ℕ) : blockExt k m 0 (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  ext r c
  rcases r with i | (u | i) <;> rcases c with j | (w | j) <;>
    simp [blockExt, Matrix.one_apply]

lemma blk_sq (k m : ℕ) (v : Fin k → ℂ) :
    (blockExt k m v 1 - 1) ^ 2 = 0 := by
  ext r c
  rcases r with i | (u | i) <;> rcases c with j | (w | j) <;>
    simp [sq, Matrix.mul_apply, Fintype.sum_sum_type, blockExt, Matrix.one_apply,
      Finset.sum_ite_eq, Finset.sum_ite_eq', sub_eq_zero]

lemma blk_inj (k m : ℕ) (v₁ v₂ : Fin k → ℂ) (A₁ A₂ : Matrix (Fin m) (Fin m) ℂ) :
    blockExt k m v₁ A₁ = blockExt k m v₂ A₂ ↔ v₁ = v₂ ∧ A₁ = A₂ := by
  constructor
  · intro h
    refine ⟨funext fun i => ?_, Matrix.ext fun i j => ?_⟩
    · have := congrFun (congrFun h (Sum.inl i)) (Sum.inr (Sum.inl ()))
      simpa [blockExt] using this
    · have := congrFun (congrFun h (Sum.inr (Sum.inr i))) (Sum.inr (Sum.inr j))
      simpa [blockExt] using this
  · rintro ⟨rfl, rfl⟩; rfl

lemma part4 : ∀ (k m : ℕ) (v₁ v₂ : Fin k → ℂ) (A₁ A₂ : Matrix (Fin m) (Fin m) ℂ),
      blockExt k m v₁ A₁ * blockExt k m v₂ A₂ = blockExt k m (v₁ + v₂) (A₁ * A₂) ∧
      blockExt k m 0 (1 : Matrix (Fin m) (Fin m) ℂ) = 1 ∧
      blockExt k m v₁ 1 * blockExt k m v₂ A₂ = blockExt k m v₂ A₂ * blockExt k m v₁ 1 ∧
      (blockExt k m v₁ 1 - 1) ^ 2 = 0 ∧
      (blockExt k m v₁ A₁ = blockExt k m v₂ A₂ ↔ v₁ = v₂ ∧ A₁ = A₂) := by
  intro k m v₁ v₂ A₁ A₂
  refine ⟨blk_mul _ _ _ _ _ _, blk_one _ _, ?_, blk_sq _ _ _, blk_inj _ _ _ _ _ _⟩
  rw [blk_mul, blk_mul, add_comm v₁ v₂, one_mul, mul_one]

lemma part3 : ∀ (ψ : ℂ → ℂ), (∀ z₁ z₂ : ℂ, ψ (z₁ + z₂) = ψ z₁ + ψ z₂) →
      ψ 1 = 0 → ψ Complex.I = 0 →
      ∀ (a b : ℚ), ψ ((a : ℂ) + (b : ℂ) * Complex.I) = 0 := by
  intro ψ hadd h1 hI a b
  let f : ℂ →+ ℂ := AddMonoidHom.mk' ψ hadd
  have key : ∀ (c : ℚ) (x : ℂ), ψ ((c : ℂ) * x) = (c : ℂ) * ψ x := by
    intro c x
    have := map_ratCast_smul f ℚ ℚ c x
    simpa [f, Rat.cast_smul_eq_qsmul, Rat.smul_def] using this
  rw [hadd, key b, hI, mul_zero, add_zero]
  have := key a 1
  rw [mul_one] at this
  rw [this, h1, mul_zero]

lemma unip_mul (z₁ z₂ : ℂ) : unipMat z₁ * unipMat z₂ = unipMat (z₁ + z₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [unipMat, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma unip_pow (z : ℂ) (m : ℕ) : unipMat z ^ m = unipMat (m * z) := by
  induction m with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [unipMat]
  | succ m ih => rw [pow_succ, ih, unip_mul]; push_cast; ring_nf

lemma part2 : ((∀ z₁ z₂ : ℂ, unipMat z₁ * unipMat z₂ = unipMat (z₁ + z₂) ∧
        matBr 2 (unipLie z₁) (unipLie z₂) = 0) ∧
     (∀ z : ℂ, (isUnitary (unipMat z) ∨ ∃ m : ℕ, 0 < m ∧ unipMat z ^ m = 1) → z = 0) ∧
     (∀ (φ : ℂ → ℂ), (∀ w₁ w₂ : ℂ, w₁ ≠ 0 → w₂ ≠ 0 → φ (w₁ * w₂) = φ w₁ + φ w₂) →
        ∀ (w : ℂ) (m : ℕ), 0 < m → w ^ m = 1 → φ w = 0)) := by
  refine ⟨fun z₁ z₂ => ⟨unip_mul _ _, ?_⟩, ?_, ?_⟩
  · rw [br_apply]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [unipLie, Matrix.mul_apply, Fin.sum_univ_two]
  · rintro z (h | ⟨m, hm, h⟩)
    · have := congrFun (congrFun h 1) 1
      simpa [unipMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] using this
    · rw [unip_pow] at h
      have := congrFun (congrFun h 0) 1
      simp [unipMat] at this
      rcases this with h' | h'
      · omega
      · exact h'
  · intro φ hφ w m hm hw
    have hw0 : w ≠ 0 := by
      rintro rfl; rw [zero_pow (by omega)] at hw; exact zero_ne_one hw
    have h1 : φ 1 = 0 := by
      have := hφ 1 1 one_ne_zero one_ne_zero; simp at this; exact this
    have hpow : ∀ k : ℕ, φ (w ^ k) = k * φ w := by
      intro k; induction k with
      | zero => simp [h1]
      | succ k ih =>
        rw [pow_succ, hφ _ _ (pow_ne_zero _ hw0) hw0, ih]; push_cast; ring
    have := hpow m
    rw [hw, h1] at this
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    exact (mul_eq_zero.mp this.symm).resolve_left hm'



lemma skew_entry {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (h : isSkewHermitian A) (i j : Fin n) :
    star (A j i) = - A i j := by
  have := congrFun (congrFun h i) j
  simpa [Matrix.conjTranspose_apply] using this

lemma part1a : ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ),
      ∃! p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ,
        isSkewHermitian p.1 ∧ isSkewHermitian p.2 ∧ X = p.1 + Complex.I • p.2 := by
  intro n X
  refine ⟨(Matrix.of fun i j => (1/2 : ℂ) * (X i j - star (X j i)),
      Matrix.of fun i j => (-Complex.I / 2) * (X i j + star (X j i))), ⟨?_, ?_, ?_⟩, ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply]
    ring
  · ext i j
    simp [Matrix.conjTranspose_apply]
    ring
  · ext i j
    simp
    ring_nf
    rw [Complex.I_sq]
    ring
  · rintro ⟨A, B⟩ ⟨hA, hB, hX⟩
    simp only at hA hB hX
    have hXe : ∀ i j, X i j = A i j + Complex.I * B i j := by
      intro i j; rw [hX]; simp
    have hs : ∀ i j, star (X j i) = - A i j + Complex.I * B i j := by
      intro i j
      rw [hXe j i, star_add, star_mul, skew_entry hA, skew_entry hB]
      simp only [Complex.star_def, Complex.conj_I]
      ring
    refine Prod.ext ?_ ?_
    · ext i j
      simp only [Matrix.of_apply]
      rw [hXe, hs]; ring
    · ext i j
      simp only [Matrix.of_apply]
      rw [hXe, hs]; ring_nf; rw [Complex.I_sq]; ring

lemma trace_skew {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (h : isSkewHermitian A) :
    star A.trace = - A.trace := by
  rw [← Matrix.trace_conjTranspose, h, Matrix.trace_neg]

lemma part1b : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ),
      isSkewHermitian A → isSkewHermitian B →
      ((A + Complex.I • B).trace = 0 ↔ A.trace = 0 ∧ B.trace = 0) := by
  intro n A B hA hB
  rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  constructor
  · intro h
    have ha := trace_skew hA
    have hb := trace_skew hB
    have h2 : star (A.trace + Complex.I * B.trace) = 0 := by rw [h, star_zero]
    rw [star_add, star_mul, ha, hb] at h2
    simp only [Complex.star_def, Complex.conj_I] at h2
    have hb0 : Complex.I * B.trace = 0 := by linear_combination (h + h2) / 2
    have hb0' : B.trace = 0 := by
      rcases mul_eq_zero.mp hb0 with h' | h'
      · exact absurd h' Complex.I_ne_zero
      · exact h'
    refine ⟨?_, hb0'⟩
    rw [hb0', mul_zero, add_zero] at h; exact h
  · rintro ⟨h1, h2⟩; rw [h1, h2]; ring



lemma comm_mem {n : ℕ} (u v : Matrix (Fin n) (Fin n) ℂ) :
    u * v - v * u ∈ derivedIdeal ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n) :=
  Submodule.subset_span ⟨u, v, rfl⟩

lemma trace_der {n : ℕ} {z : Matrix (Fin n) (Fin n) ℂ}
    (hz : z ∈ derivedIdeal ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n)) : z.trace = 0 := by
  unfold derivedIdeal at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, v, rfl⟩ := hx
    rw [br_apply, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.trace_add, hx, hy, add_zero]
  | smul a x _ hx => rw [Matrix.trace_smul, hx, smul_zero]

lemma D_mem {n : ℕ} (i₀ : Fin n) (X : Matrix (Fin n) (Fin n) ℂ) :
    X - X.trace • single i₀ i₀ (1 : ℂ) ∈ derivedIdeal ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n) := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q hp hq =>
    have : p + q - (p + q).trace • single i₀ i₀ (1 : ℂ) =
        (p - p.trace • single i₀ i₀ (1 : ℂ)) + (q - q.trace • single i₀ i₀ (1 : ℂ)) := by
      rw [Matrix.trace_add, add_smul]; abel
    rw [this]; exact Submodule.add_mem _ hp hq
  | h_std_basis i j x =>
    by_cases hij : i = j
    · subst hij
      have : single i i x - (single i i x).trace • single i₀ i₀ (1 : ℂ) =
          single i i₀ x * single i₀ i 1 - single i₀ i 1 * single i i₀ x := by
        rw [single_mul_single_same, single_mul_single_same, trace_single_eq_same]
        rw [Matrix.smul_single]; simp
      rw [this]; exact comm_mem _ _
    · have : single i j x - (single i j x).trace • single i₀ i₀ (1 : ℂ) =
          single i i 1 * single i j x - single i j x * single i i 1 := by
        rw [single_mul_single_same, single_mul_single_of_ne (h := Ne.symm hij), trace_single_eq_of_ne (h := hij)]
        simp
      rw [this]; exact comm_mem _ _

lemma part1c : ∀ n : ℕ, 1 ≤ n → isReductiveLieAlg ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n) := by
  intro n hn
  have i₀ : Fin n := ⟨0, hn⟩
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  constructor
  · rw [eq_top_iff]
    intro X _
    have hscal : ∀ c : ℂ, c • (1 : Matrix (Fin n) (Fin n) ℂ) ∈
        lieCenter ℂ (Matrix (Fin n) (Fin n) ℂ) (matBr n) := by
      intro c Y
      rw [br_apply]; simp
    have e : X = ((X - X.trace • single i₀ i₀ (1 : ℂ)) -
        (X.trace / n) • ((1 : Matrix (Fin n) (Fin n) ℂ) -
          (1 : Matrix (Fin n) (Fin n) ℂ).trace • single i₀ i₀ (1 : ℂ))) +
        (X.trace / n) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [Matrix.trace_one, Fintype.card_fin, smul_sub, smul_smul, div_mul_cancel₀ _ hn0]
      abel
    rw [e]
    refine Submodule.add_mem_sup ?_ (hscal _)
    exact Submodule.sub_mem _ (D_mem i₀ X) (Submodule.smul_mem _ _ (D_mem i₀ 1))
  · rw [eq_bot_iff]
    rintro z ⟨hd, hc⟩
    have htr := trace_der hd
    have hcomm : ∀ i j : Fin n, Commute (single i j (1 : ℂ)) z := by
      intro i j
      have := hc (single i j 1)
      rw [br_apply, sub_eq_zero] at this
      exact this.symm
    obtain ⟨c, rfl⟩ := mem_range_scalar_iff_commute_single'.mpr hcomm
    have htr' : (n : ℂ) * c = 0 := by
      rw [← htr]; simp [Matrix.scalar_apply, Matrix.trace_diagonal]
    have hc0 : c = 0 := (mul_eq_zero.mp htr').resolve_left hn0
    simp [hc0]

end OMA.X169A

theorem OMA.solution : type_of% @OMA.S_mo_125073.main :=
  ⟨OMA.X169A.part1a, OMA.X169A.part1b, OMA.X169A.part1c, OMA.X169A.part2, OMA.X169A.part3,
    OMA.X169A.part4⟩
