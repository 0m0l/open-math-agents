import OMAStatements.S_mo_287257
import Mathlib

open OMA.S_mo_287257

theorem OMA.solution : type_of% @OMA.S_mo_287257.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Line-bundle twist invariance
    intro r c₁ c₂ l; unfold bogomolovDisc; ring
  · -- (2) Split-bundle Bogomolov discriminant
    intro r a
    dsimp only
    have hsum : (∑ i : Fin r, ∑ j : Fin r, (a i - a j) ^ 2) =
        2 * ((r : ℝ) * (∑ i : Fin r, (a i) ^ 2) - (∑ i : Fin r, a i) ^ 2) := by
      have hsub : ∀ i j : Fin r, (a i - a j) ^ 2 = (a i) ^ 2 - 2 * (a i * a j) + (a j) ^ 2 :=
        fun i j => by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have heq : bogomolovDisc (r : ℝ) (∑ i : Fin r, a i)
        (((∑ i : Fin r, a i) ^ 2 - ∑ i : Fin r, (a i) ^ 2) / 2) =
        -(∑ i : Fin r, ∑ j : Fin r, (a i - a j) ^ 2) / 2 := by
      unfold bogomolovDisc; rw [hsum]; ring
    have hnn : 0 ≤ ∑ i : Fin r, ∑ j : Fin r, (a i - a j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨heq, by linarith, ?_⟩
    rw [heq]
    constructor
    · intro hz i j
      have h0 : ∑ i' : Fin r, ∑ j' : Fin r, (a i' - a j') ^ 2 = 0 := by linarith
      have hle_j : (a i - a j) ^ 2 ≤ ∑ j' : Fin r, (a i - a j') ^ 2 :=
        Finset.single_le_sum (f := fun j' : Fin r => (a i - a j') ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have hle_i : (∑ j' : Fin r, (a i - a j') ^ 2) ≤
          ∑ i' : Fin r, ∑ j' : Fin r, (a i' - a j') ^ 2 :=
        Finset.single_le_sum (f := fun i' : Fin r => ∑ j' : Fin r, (a i' - a j') ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg (a i - a j)]))
    · intro hall
      have hz : ∑ i : Fin r, ∑ j : Fin r, (a i - a j) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [hall i j]; simp
      linarith
  · -- (3) Line bundles: Δ = 0, ch_k ≠ 0, multiplicativity of ch_k
    intro c c₁ c₂ k
    refine ⟨by unfold bogomolovDisc; ring, ?_, ?_⟩
    · intro hc; unfold chernCharLine
      exact div_ne_zero (pow_ne_zero k hc) (by exact_mod_cast Nat.factorial_ne_zero k)
    · unfold chernCharLine
      rw [add_pow, Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hchoose : (Nat.choose k j : ℝ) * (Nat.factorial j : ℝ) * (Nat.factorial (k - j) : ℝ) =
          (Nat.factorial k : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
      have hfj : (Nat.factorial j : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
      have hfsub : (Nat.factorial (k - j) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - j)
      have hfk : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      field_simp [hfj, hfsub, hfk]
      linear_combination -(c₁ ^ j * c₂ ^ (k - j)) * hchoose
  · -- (4) Hermitian matrix Cauchy-Schwarz inequality and rigidity
    intro r A hr hH
    set lam : ℝ := A.trace.re / (r : ℝ)
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have hfrob : ∀ M : Matrix (Fin r) (Fin r) ℂ,
        M.IsHermitian → (M * M).trace.re = ∑ i : Fin r, ∑ j : Fin r, Complex.normSq (M i j) :=
      fun M hM => by
        conv_lhs => arg 1; arg 1; rw [← hM.eq]
        unfold Matrix.trace
        simp only [Matrix.diag_apply, Complex.re_sum, Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          have hji : M j i = star (M i j) := by
            simpa [Matrix.conjTranspose_apply] using (congr_arg (fun X : Matrix (Fin r) (Fin r) ℂ => X j i) hM.eq).symm
          rw [hji]
          simp [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    have hD_herm : (A - ((lam : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hH.eq, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
    have hpyth : (A * A).trace.re =
        ((A - ((lam : ℝ) : ℂ) • 1) * (A - ((lam : ℝ) : ℂ) • 1)).trace.re +
          A.trace.re ^ 2 / (r : ℝ) := by
      have hexp : ((A - ((lam : ℝ) : ℂ) • 1) * (A - ((lam : ℝ) : ℂ) • 1)).trace.re =
          (A * A).trace.re - 2 * lam * A.trace.re + (r : ℝ) * lam ^ 2 := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
          Matrix.trace_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
          Fintype.card_fin]
        simp only [smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im]
        ring
      rw [hexp]; dsimp only [lam]; field_simp [hr']; ring
    have hnn : 0 ≤ ((A - ((lam : ℝ) : ℂ) • 1) * (A - ((lam : ℝ) : ℂ) • 1)).trace.re := by
      rw [hfrob _ hD_herm]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hpos_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hle : A.trace.re ^ 2 ≤ (r : ℝ) * (A * A).trace.re := by
      rw [hpyth]; field_simp [hr']; nlinarith
    refine ⟨hle, ?_⟩
    constructor
    · intro heq
      have hz : ((A - ((lam : ℝ) : ℂ) • 1) * (A - ((lam : ℝ) : ℂ) • 1)).trace.re = 0 := by
        rw [hpyth] at heq; field_simp [hr'] at heq; nlinarith
      rw [hfrob _ hD_herm] at hz
      ext i j
      have hle_j : Complex.normSq ((A - ((lam : ℝ) : ℂ) • 1) i j) ≤
          ∑ j' : Fin r, Complex.normSq ((A - ((lam : ℝ) : ℂ) • 1) i j') :=
        Finset.single_le_sum (f := fun j' : Fin r => Complex.normSq ((A - ((lam : ℝ) : ℂ) • 1) i j'))
          (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
      have hle_i : (∑ j' : Fin r, Complex.normSq ((A - ((lam : ℝ) : ℂ) • 1) i j')) ≤
          ∑ i' : Fin r, ∑ j' : Fin r, Complex.normSq ((A - ((lam : ℝ) : ℂ) • 1) i' j') :=
        Finset.single_le_sum (f := fun i' : Fin r => ∑ j' : Fin r, Complex.normSq ((A - ((lam : ℝ) : ℂ) • 1) i' j'))
          (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
      have h0 : Complex.normSq ((A - ((lam : ℝ) : ℂ) • 1) i j) = 0 :=
        le_antisymm (by linarith) (Complex.normSq_nonneg _)
      exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp h0)
    · intro h
      have hAA : (A * A).trace.re = (r : ℝ) * lam ^ 2 := by
        rw [h, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul,
          Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
        simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.natCast_re, Complex.natCast_im]; ring
      rw [hAA]; dsimp only [lam]; field_simp [hr']
