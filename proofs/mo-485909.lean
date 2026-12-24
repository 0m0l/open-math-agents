import OMAStatements.S_mo_485909

open Nat Finset Real ENNReal Fin Fintype Matrix
open OMA.S_mo_485909
open scoped Norms.L2Operator Topology ENNReal
open Filter

namespace OMA.P_mo_485909

noncomputable abbrev Alg := OMA.S_mo_485909.Algebra

def idx (j n : ℕ) : Fin (2 ^ j) := ⟨n % 2 ^ j, mod_lt _ (Nat.two_pow_pos j)⟩

noncomputable def X (n : ℕ) : Alg :=
  lp.single ∞ (log 2 n)
    (single (idx (log 2 n) 0) (idx (log 2 n) n) (1 : ℂ) : Block (log 2 n))

lemma X_self (n : ℕ) :
    (X n) (log 2 n) = single (idx (log 2 n) 0) (idx (log 2 n) n) (1 : ℂ) :=
  lp.single_apply_self _ _ _

lemma X_ne (n j : ℕ) (h : j ≠ log 2 n) : (X n) j = 0 :=
  lp.single_apply_ne _ _ _ h

lemma X_at (n j : ℕ) (h : log 2 n = j) :
    (X n) j = single (idx j 0) (idx j n) (1 : ℂ) := by
  subst h; exact X_self n

lemma energy_X (n : ℕ) : energy (X n) = ((2 : ℝ≥0∞) ^ log 2 n)⁻¹ := by
  unfold energy OMA.S_mo_485909.trace
  rw [tsum_eq_single (log 2 n)]
  · rw [lp.infty_coeFn_mul, Pi.mul_apply, lp.star_apply, X_self, star_eq_conjTranspose,
      conjTranspose_single, single_mul_single_same, trace_single_eq_same]
    simp
  · intro j hj
    rw [lp.infty_coeFn_mul, Pi.mul_apply, X_ne n j hj]
    simp

lemma l2_tendsto : Tendsto (fun n => l2Norm (X n)) atTop (𝓝 0) := by
  have h1 : ∀ n, l2Norm (X n) = sqrt ((2 : ℝ)⁻¹ ^ log 2 n) := by
    intro n
    unfold l2Norm
    rw [energy_X]
    simp [toReal_inv, toReal_pow]
  have h2 : Tendsto (fun n => log 2 n) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨2 ^ b, fun n hn => le_log_of_pow_le (by norm_num) hn⟩
  have h3 : Tendsto (fun n => (2 : ℝ)⁻¹ ^ log 2 n) atTop (𝓝 0) :=
    (_root_.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp h2
  have h4 := (continuous_sqrt.tendsto 0).comp h3
  rw [Real.sqrt_zero] at h4
  exact Tendsto.congr (fun n => (h1 n).symm) h4

lemma norm_diag (j : ℕ) (i : Fin (2 ^ j)) (c : ℂ) :
    ‖(single i i c : Block j)‖ = ‖c‖ := by
  rw [← diagonal_single, l2_opNorm_diagonal, Pi.norm_single]

noncomputable def P (N : ℕ) : Alg :=
  ⟨fun j => if N ≤ j then (single (idx j 0) (idx j 0) (1 : ℂ) : Block j) else 0, by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨j, rfl⟩
    dsimp only
    split_ifs
    · rw [norm_diag]; simp
    · simp⟩

lemma P_apply (N j : ℕ) :
    (P N) j = if N ≤ j then (single (idx j 0) (idx j 0) (1 : ℂ) : Block j) else 0 := rfl

lemma P_proj (N : ℕ) : IsStarProjection (P N) := by
  refine ⟨?_, ?_⟩
  · show P N * P N = P N
    apply lp.ext; funext j
    rw [lp.infty_coeFn_mul, Pi.mul_apply, P_apply]
    split_ifs <;> simp
  · show star (P N) = P N
    apply lp.ext; funext j
    rw [lp.coeFn_star, Pi.star_apply, P_apply]
    split_ifs <;> simp [star_eq_conjTranspose, conjTranspose_single]

lemma trace_P (N : ℕ) : OMA.S_mo_485909.trace (P N) = (2 : ℝ≥0∞)⁻¹ ^ N * 2 := by
  have h := Summable.sum_add_tsum_nat_add'
    (f := fun j => ((2 : ℝ≥0∞) ^ j)⁻¹ * ENNReal.ofReal (Matrix.trace ((P N) j)).re) (k := N)
    ENNReal.summable
  have hz : ∀ i ∈ range N,
      ((2 : ℝ≥0∞) ^ i)⁻¹ * ENNReal.ofReal (Matrix.trace ((P N) i)).re = 0 := by
    intro i hi
    rw [P_apply, if_neg (by simpa using hi)]; simp
  have ht : ∀ i : ℕ,
      ((2 : ℝ≥0∞) ^ (i + N))⁻¹ * ENNReal.ofReal (Matrix.trace ((P N) (i + N))).re
        = (2 : ℝ≥0∞)⁻¹ ^ N * (2 : ℝ≥0∞)⁻¹ ^ i := by
    intro i
    rw [P_apply, if_pos (le_add_left N i), trace_single_eq_same, Complex.one_re,
      ENNReal.ofReal_one, mul_one, ENNReal.inv_pow, pow_add, mul_comm]
  simp only [sum_eq_zero hz, zero_add, ht] at h
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv] at h
  exact h.symm

lemma P_mul_X (N n : ℕ) (h : 2 ^ N ≤ n) : P N * X n = X n := by
  apply lp.ext; funext j
  rw [lp.infty_coeFn_mul, Pi.mul_apply]
  by_cases hj : j = log 2 n
  · subst hj
    rw [P_apply, if_pos (le_log_of_pow_le (by norm_num) h), X_self]
    simp
  · rw [X_ne n j hj, mul_zero]

lemma bilateral : BilaterallyAlmostUniformlyZero X := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_inv_two_pow_lt (a := ENNReal.ofReal ε / 2) (by simp [hε])
  refine ⟨1 - P N, (P_proj N).one_sub, ?_, ?_⟩
  · rw [_root_.sub_sub_cancel, trace_P]
    exact mul_lt_of_lt_div hN
  · refine tendsto_atTop_of_eventually_const (i₀ := 2 ^ N) fun n hn => ?_
    rw [sub_mul, one_mul, P_mul_X N n hn, sub_self, zero_mul, norm_zero]

lemma not_au : ¬ AlmostUniformlyZero X := by
  intro h
  obtain ⟨e, he, htr, hlim⟩ := h (1 / 2) (by norm_num)
  obtain ⟨j, hj⟩ := eventually_atTop.1
    (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  have hee : e j * e j = e j := congrArg (fun f : Alg => f j) he.isIdempotentElem.eq
  have hes : star (e j) = e j := congrArg (fun f : Alg => f j) he.isSelfAdjoint.star_eq
  have h1 := lt_of_le_of_lt (ENNReal.le_tsum
    (f := fun i => ((2 : ℝ≥0∞) ^ i)⁻¹ * ENNReal.ofReal (Matrix.trace ((1 - e) i)).re) j) htr
  have h1e : (1 - e) j = 1 - e j := by
    rw [lp.coeFn_sub, lp.infty_coeFn_one]; rfl
  have h2 : ((2 : ℝ≥0∞) ^ j)⁻¹ = ENNReal.ofReal (((2 : ℝ) ^ j)⁻¹) := by
    rw [ofReal_inv_of_pos (by positivity), ofReal_pow (by norm_num)]; simp
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  simp only [h1e, trace_sub, trace_one, Fintype.card_fin, Complex.sub_re, Complex.natCast_re] at h1
  rw [h2, ← ofReal_mul (by positivity), ofReal_lt_ofReal_iff (by norm_num)] at h1
  have h3 := mul_lt_mul_of_pos_left h1 hp
  rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at h3
  have hs : ∑ k : Fin (2 ^ j), (e j k k).re = (Matrix.trace (e j)).re := by
    simp [Matrix.trace, Complex.re_sum]
  have hc : ∑ _k : Fin (2 ^ j), (1 / 2 : ℝ) = 2 ^ j * (1 / 2) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hk : ∃ k : Fin (2 ^ j), (1 / 2 : ℝ) < (e j k k).re := by
    by_contra hall
    push_neg at hall
    have hle : ∑ k : Fin (2 ^ j), (e j k k).re ≤ ∑ _k : Fin (2 ^ j), (1 / 2 : ℝ) :=
      sum_le_sum fun k _ => hall k
    rw [hs, hc] at hle
    push_cast at h3
    linarith
  obtain ⟨k, hk⟩ := hk
  have hkl := k.isLt
  have hlog : log 2 (2 ^ j + k) = j :=
    log_eq_of_pow_le_of_lt_pow (le_add_right _ _) (by rw [pow_succ]; omega)
  have hidx : idx j (2 ^ j + k) = k := by
    apply Fin.ext
    show (2 ^ j + (k : ℕ)) % 2 ^ j = k
    rw [add_mod_left, mod_eq_of_lt hkl]
  have hge : 2 ^ j + (k : ℕ) ≥ j := by
    have : j < 2 ^ j := Nat.lt_two_pow_self
    omega
  have hlt := hj _ hge
  have hA0 : (X (2 ^ j + k) * e) j = single (idx j 0) k (1 : ℂ) * e j := by
    rw [lp.infty_coeFn_mul, Pi.mul_apply, X_at _ j hlog, hidx]
  have hAle : ‖single (idx j 0) k (1 : ℂ) * e j‖ ≤ ‖X (2 ^ j + k) * e‖ := by
    rw [← hA0]; exact lp.norm_apply_le_norm top_ne_zero _ j
  have hAA : (single (idx j 0) k (1 : ℂ) * e j) * star (single (idx j 0) k (1 : ℂ) * e j)
      = single (idx j 0) (idx j 0) (e j k k) := by
    rw [star_mul, hes, star_eq_conjTranspose, conjTranspose_single, mul_assoc,
      ← mul_assoc (e j), hee, ← mul_assoc, single_mul_mul_single]
    simp
  have hn := CStarRing.norm_self_mul_star (x := single (idx j 0) k (1 : ℂ) * e j)
  rw [hAA, norm_diag] at hn
  have hre := Complex.re_le_norm (e j k k)
  have hnn := norm_nonneg (single (idx j 0) k (1 : ℂ) * e j)
  have hsq := mul_le_mul hAle hAle hnn (le_trans hnn hAle)
  nlinarith [mul_lt_mul'' hlt hlt (norm_nonneg _) (norm_nonneg _)]

end OMA.P_mo_485909

theorem OMA.solution : type_of% @OMA.S_mo_485909.main := by
  refine ⟨OMA.P_mo_485909.X, fun n => ?_, OMA.P_mo_485909.l2_tendsto,
    OMA.P_mo_485909.bilateral, OMA.P_mo_485909.not_au⟩
  rw [OMA.P_mo_485909.energy_X]
  exact inv_lt_top.2 (pos_iff_ne_zero.2 (pow_ne_zero _ (by norm_num)))
