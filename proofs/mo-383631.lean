import OMAStatements.S_mo_383631
import Mathlib

open OMA.S_mo_383631

theorem OMA.solution : type_of% @OMA.S_mo_383631.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Slope seesaw property for short exact sequences
    intro r₁ r₂ d₁ d₂ hr₁ hr₂
    dsimp only
    have hr : 0 < r₁ + r₂ := by linarith
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [div_lt_div_iff₀ hr₁ hr] at h; rw [div_lt_div_iff₀ hr hr₂]; nlinarith
    · rw [div_lt_div_iff₀ hr hr₂] at h; rw [div_lt_div_iff₀ hr₁ hr]; nlinarith
    · rw [div_eq_div_iff hr₁.ne' hr.ne'] at h; rw [div_eq_div_iff hr.ne' hr₂.ne']; nlinarith
    · rw [div_eq_div_iff hr.ne' hr₂.ne'] at h; rw [div_eq_div_iff hr₁.ne' hr.ne']; nlinarith
    · rw [div_lt_div_iff₀ hr hr₁] at h; rw [div_lt_div_iff₀ hr₂ hr]; nlinarith
    · rw [div_lt_div_iff₀ hr₂ hr] at h; rw [div_lt_div_iff₀ hr hr₁]; nlinarith
  · -- (2) Polystable direct-sum slope identity
    intro k r d c hk hr hslope
    have hsum_pos : 0 < ∑ i : Fin k, r i :=
      Finset.sum_pos (fun i _ => hr i) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    have hdi : ∀ i : Fin k, d i = c * r i := fun i => (div_eq_iff (hr i).ne').mp (hslope i)
    simp_rw [hdi, ← Finset.mul_sum]
    exact mul_div_cancel_right₀ c hsum_pos.ne'
  · -- (3) Topological uniqueness of Hermite-Einstein constant λ
    intro r A lam hr hA
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    rw [hA, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im]
    field_simp [hr']; ring
  · -- (4) Frobenius-norm lower bound and Hermite-Einstein rigidity
    intro r A hr hH
    dsimp only
    set lam : ℝ := A.trace.re / (r : ℝ)
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have hfrob_sum : ∀ M : Matrix (Fin r) (Fin r) ℂ,
        frobSq r M = ∑ i : Fin r, ∑ j : Fin r, Complex.normSq (M i j) := fun M => by
      unfold frobSq Matrix.trace Matrix.diag
      simp only [Complex.re_sum, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    have htr_eq : (Matrix.conjTranspose A * ((lam : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ))).trace.re =
        lam * A.trace.re := by
      rw [Matrix.mul_smul, Matrix.mul_one, hH.eq, Matrix.trace_smul, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have htr_eq2 : (Matrix.conjTranspose ((lam : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) * A).trace.re =
        lam * A.trace.re := by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have h1_frob : frobSq r ((lam : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) = (r : ℝ) * lam ^ 2 := by
      unfold frobSq
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
      simp [Complex.mul_re]; ring
    have hpyth : frobSq r A = frobSq r (A - (lam : ℂ) • 1) + A.trace.re ^ 2 / (r : ℝ) := by
      have hexp : frobSq r (A - (lam : ℂ) • 1) =
          frobSq r A - (Matrix.conjTranspose A * ((lam : ℂ) • 1)).trace.re -
          (Matrix.conjTranspose ((lam : ℂ) • 1) * A).trace.re +
          frobSq r ((lam : ℂ) • 1) := by
        unfold frobSq
        rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
          Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
        simp only [Complex.sub_re]; ring
      rw [hexp, htr_eq, htr_eq2, h1_frob]
      dsimp only [lam]; field_simp [hr']; ring
    have hnn : 0 ≤ frobSq r (A - (lam : ℂ) • 1) := by
      rw [hfrob_sum]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hle : A.trace.re ^ 2 / (r : ℝ) ≤ frobSq r A := by linarith
    have hiff : frobSq r A = A.trace.re ^ 2 / (r : ℝ) ↔ A = (lam : ℂ) • 1 := by
      constructor
      · intro h
        have hz : frobSq r (A - (lam : ℂ) • 1) = 0 := by linarith
        rw [hfrob_sum] at hz
        ext i j
        have hi0 : ∑ j' : Fin r, Complex.normSq ((A - (lam : ℂ) • 1) i j') = 0 := by
          have hle_i := Finset.single_le_sum (f := fun i' : Fin r => ∑ j' : Fin r, Complex.normSq ((A - (lam : ℂ) • 1) i' j'))
            (fun i' _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
          have hnn_i := Finset.sum_nonneg (s := Finset.univ) fun j' _ => Complex.normSq_nonneg ((A - (lam : ℂ) • 1) i j')
          linarith
        have hj0 : Complex.normSq ((A - (lam : ℂ) • 1) i j) = 0 := by
          have hle_j := Finset.single_le_sum (f := fun j' : Fin r => Complex.normSq ((A - (lam : ℂ) • 1) i j'))
            (fun j' _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
          linarith [Complex.normSq_nonneg ((A - (lam : ℂ) • 1) i j)]
        exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hj0)
      · intro h
        have hLHS : frobSq r A = (r : ℝ) * lam ^ 2 := by rw [h, h1_frob]
        rw [hLHS]; dsimp only [lam]; field_simp [hr']
    exact ⟨hpyth, hle, hiff⟩
