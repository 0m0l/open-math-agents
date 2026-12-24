import OMAStatements.S_mo_363984
import Mathlib

open Filter Topology Matrix OMA.S_mo_363984

private lemma norm_pow_le_mat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    let B : ℝ := Fintype.card ι * (∑ i : ι, ∑ j : ι, ‖M i j‖) + 1
    0 ≤ B ∧ ∀ k : ℕ, ∀ i j : ι, ‖(M ^ k) i j‖ ≤ B ^ k := by
  intro B
  have hS_nn : 0 ≤ ∑ i : ι, ∑ j : ι, ‖M i j‖ :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  have hB_ge1 : 1 ≤ B := by
    have : 0 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, ∑ j : ι, ‖M i j‖ := by positivity
    dsimp only [B]; linarith
  have hB_nn : 0 ≤ B := by linarith
  have hM_le : ∀ i j : ι, ‖M i j‖ ≤ ∑ a : ι, ∑ b : ι, ‖M a b‖ := by
    intro i j
    calc ‖M i j‖ ≤ ∑ b : ι, ‖M i b‖ :=
          Finset.single_le_sum (fun b _ => norm_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ a : ι, ∑ b : ι, ‖M a b‖ :=
          Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg _) (Finset.mem_univ i)
  refine ⟨hB_nn, ?_⟩
  intro k
  induction k with
  | zero =>
    intro i j
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    calc ‖∑ p : ι, (M ^ k) i p * M p j‖
        ≤ ∑ p : ι, ‖(M ^ k) i p * M p j‖ := norm_sum_le _ _
      _ = ∑ p : ι, ‖(M ^ k) i p‖ * ‖M p j‖ := Finset.sum_congr rfl fun p _ => norm_mul _ _
      _ ≤ ∑ _p : ι, B ^ k * (∑ a : ι, ∑ b : ι, ‖M a b‖) :=
          Finset.sum_le_sum fun p _ => mul_le_mul (ih i p) (hM_le p j) (norm_nonneg _) (pow_nonneg hB_nn k)
      _ = (Fintype.card ι : ℝ) * (B ^ k * ∑ a : ι, ∑ b : ι, ‖M a b‖) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = B ^ k * ((Fintype.card ι : ℝ) * ∑ a : ι, ∑ b : ι, ‖M a b‖) := by ring
      _ ≤ B ^ k * B := mul_le_mul_of_nonneg_left (by dsimp only [B]; linarith) (pow_nonneg hB_nn k)
      _ = B ^ (k + 1) := by rw [pow_succ]

private lemma summable_matExp_term {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (i j : ι) :
    Summable (fun k : ℕ => (k.factorial : ℂ)⁻¹ * (M ^ k) i j) := by
  obtain ⟨hB_nn, hB⟩ := norm_pow_le_mat M
  let B : ℝ := Fintype.card ι * (∑ a : ι, ∑ b : ι, ‖M a b‖) + 1
  refine Summable.of_norm_bounded (g := fun k : ℕ => B ^ k / (k.factorial : ℝ))
    (Real.summable_pow_div_factorial B) fun k => ?_
  rw [norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hB k i j) (by positivity)

private lemma matExp_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    matExp (0 : Matrix ι ι ℂ) = 1 := by
  ext i j
  simp only [matExp, Matrix.one_apply]
  rw [tsum_eq_single 0]
  · simp [Matrix.one_apply]
  · intro k hk
    cases k with
    | zero => exact (hk rfl).elim
    | succ m => simp [pow_succ]

private lemma matExp_comm_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A M : Matrix ι ι ℂ) (hAM : A * M = M * A) :
    A * matExp M = matExp M * A := by
  have hpow : ∀ k : ℕ, A * M ^ k = M ^ k * A := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hAM, ← Matrix.mul_assoc]
  ext i j
  simp only [Matrix.mul_apply, matExp]
  have hL : (∑ p : ι, A i p * ∑' k : ℕ, (k.factorial : ℂ)⁻¹ * (M ^ k) p j) =
      ∑' k : ℕ, (k.factorial : ℂ)⁻¹ * (∑ p : ι, A i p * (M ^ k) p j) := by
    calc _ = ∑ p : ι, ∑' k : ℕ, A i p * ((k.factorial : ℂ)⁻¹ * (M ^ k) p j) :=
          Finset.sum_congr rfl fun p _ => (tsum_mul_left).symm
      _ = ∑' k : ℕ, ∑ p : ι, A i p * ((k.factorial : ℂ)⁻¹ * (M ^ k) p j) :=
          (Summable.tsum_finsetSum fun p _ => (summable_matExp_term M p j).mul_left _).symm
      _ = ∑' k : ℕ, (k.factorial : ℂ)⁻¹ * (∑ p : ι, A i p * (M ^ k) p j) := by
          refine tsum_congr fun k => ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
  have hR : (∑ p : ι, (∑' k : ℕ, (k.factorial : ℂ)⁻¹ * (M ^ k) i p) * A p j) =
      ∑' k : ℕ, (k.factorial : ℂ)⁻¹ * (∑ p : ι, (M ^ k) i p * A p j) := by
    calc _ = ∑ p : ι, ∑' k : ℕ, ((k.factorial : ℂ)⁻¹ * (M ^ k) i p) * A p j :=
          Finset.sum_congr rfl fun p _ => (tsum_mul_right).symm
      _ = ∑' k : ℕ, ∑ p : ι, ((k.factorial : ℂ)⁻¹ * (M ^ k) i p) * A p j :=
          (Summable.tsum_finsetSum fun p _ => (summable_matExp_term M i p).mul_right _).symm
      _ = ∑' k : ℕ, (k.factorial : ℂ)⁻¹ * (∑ p : ι, (M ^ k) i p * A p j) := by
          refine tsum_congr fun k => ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
  rw [hL, hR]
  refine tsum_congr fun k => ?_
  congr 1
  simpa only [Matrix.mul_apply] using congrFun (congrFun (hpow k) i) j

private lemma matExp_add_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y : Matrix ι ι ℂ) (hXY : X * Y = Y * X) :
    matExp (X + Y) = matExp X * matExp Y := by
  ext i j
  simp only [matExp, Matrix.mul_apply]
  have hR : (∑ p : ι, (∑' a : ℕ, (a.factorial : ℂ)⁻¹ * (X ^ a) i p) *
      (∑' b : ℕ, (b.factorial : ℂ)⁻¹ * (Y ^ b) p j)) =
      ∑' n : ℕ, ∑ a ∈ Finset.range (n + 1),
        (a.factorial : ℂ)⁻¹ * ((n - a).factorial : ℂ)⁻¹ * (∑ p : ι, (X ^ a) i p * (Y ^ (n - a)) p j) := by
    have hprod : ∀ p : ι,
        (∑' a : ℕ, (a.factorial : ℂ)⁻¹ * (X ^ a) i p) *
        (∑' b : ℕ, (b.factorial : ℂ)⁻¹ * (Y ^ b) p j) =
        ∑' n : ℕ, ∑ a ∈ Finset.range (n + 1),
          ((a.factorial : ℂ)⁻¹ * (X ^ a) i p) * (((n - a).factorial : ℂ)⁻¹ * (Y ^ (n - a)) p j) := by
      intro p
      have hSX : Summable (fun a : ℕ => ‖(a.factorial : ℂ)⁻¹ * (X ^ a) i p‖) :=
        (summable_matExp_term X i p).norm
      have hSY : Summable (fun b : ℕ => ‖(b.factorial : ℂ)⁻¹ * (Y ^ b) p j‖) :=
        (summable_matExp_term Y p j).norm
      exact tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hSX hSY
    simp_rw [hprod]
    have hsum_n : ∀ p : ι, Summable (fun n : ℕ => ∑ a ∈ Finset.range (n + 1),
        ((a.factorial : ℂ)⁻¹ * (X ^ a) i p) * (((n - a).factorial : ℂ)⁻¹ * (Y ^ (n - a)) p j)) := by
      intro p
      obtain ⟨hBX_nn, hBX⟩ := norm_pow_le_mat X
      obtain ⟨hBY_nn, hBY⟩ := norm_pow_le_mat Y
      let BX : ℝ := Fintype.card ι * (∑ r : ι, ∑ c : ι, ‖X r c‖) + 1
      let BY : ℝ := Fintype.card ι * (∑ r : ι, ∑ c : ι, ‖Y r c‖) + 1
      refine Summable.of_norm_bounded (g := fun n : ℕ => (BX + BY) ^ n / (n.factorial : ℝ))
        (Real.summable_pow_div_factorial (BX + BY)) fun n => ?_
      calc ‖∑ a ∈ Finset.range (n + 1),
              ((a.factorial : ℂ)⁻¹ * (X ^ a) i p) * (((n - a).factorial : ℂ)⁻¹ * (Y ^ (n - a)) p j)‖
          ≤ ∑ a ∈ Finset.range (n + 1),
              ‖((a.factorial : ℂ)⁻¹ * (X ^ a) i p) * (((n - a).factorial : ℂ)⁻¹ * (Y ^ (n - a)) p j)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ a ∈ Finset.range (n + 1),
              ((a.factorial : ℝ)⁻¹ * BX ^ a) * (((n - a).factorial : ℝ)⁻¹ * BY ^ (n - a)) := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_natCast, Complex.norm_natCast]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hBX a i p) (by positivity))
              (mul_le_mul_of_nonneg_left (hBY (n - a) p j) (by positivity))
              (by positivity) (by positivity)
        _ = (n.factorial : ℝ)⁻¹ * ∑ a ∈ Finset.range (n + 1),
              BX ^ a * BY ^ (n - a) * (n.choose a : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha => ?_
            have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            have hc : (n.choose a : ℝ) * (a.factorial : ℝ) * ((n - a).factorial : ℝ) = (n.factorial : ℝ) := by
              exact_mod_cast Nat.choose_mul_factorial_mul_factorial han
            have hf1 : (a.factorial : ℝ) ≠ 0 := by positivity
            have hf2 : ((n - a).factorial : ℝ) ≠ 0 := by positivity
            have hf3 : (n.factorial : ℝ) ≠ 0 := by positivity
            field_simp [hf1, hf2, hf3]
            have heq : (a.factorial : ℝ) * BX ^ a * ((n - a).factorial : ℝ) * BY ^ (n - a) * (n.choose a : ℝ) =
                BX ^ a * BY ^ (n - a) * (n.factorial : ℝ) := by
              linear_combination (BX ^ a * BY ^ (n - a)) * hc
            exact heq.symm
        _ = (BX + BY) ^ n / (n.factorial : ℝ) := by rw [← add_pow, div_eq_inv_mul]
    rw [← Summable.tsum_finsetSum fun p _ => hsum_n p]
    refine tsum_congr fun n => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hR]
  refine tsum_congr fun n => ?_
  have hcomm : Commute X Y := hXY
  have hbin : (X + Y) ^ n = ∑ a ∈ Finset.range (n + 1), (n.choose a : ℂ) • (X ^ a * Y ^ (n - a)) := by
    rw [hcomm.add_pow]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Nat.cast_smul_eq_nsmul ℂ]
    ext r c
    simp only [Matrix.mul_apply, Matrix.smul_apply, nsmul_eq_mul,
      Matrix.natCast_apply, Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hentry : ((X + Y) ^ n) i j =
      ∑ a ∈ Finset.range (n + 1), (n.choose a : ℂ) * ∑ p : ι, (X ^ a) i p * (Y ^ (n - a)) p j := by
    rw [hbin, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  rw [hentry, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hc : (n.choose a : ℂ) * (a.factorial : ℂ) * ((n - a).factorial : ℂ) = (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial han
  have hf1 : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have hf2 : ((n - a).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - a))
  have hf3 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hf1, hf2, hf3]
  linear_combination (∑ p : ι, (X ^ a) i p * (Y ^ (n - a)) p j) * hc

private lemma hasDerivAt_matExp_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (t : ℝ) (i j : ι) :
    HasDerivAt (fun r : ℝ => matExp ((-r : ℂ) • M) i j) ((-M * matExp ((-t : ℂ) • M)) i j) t := by
  have hshift : ∀ r : ℝ, matExp ((-r : ℂ) • M) = matExp ((-(r - t) : ℂ) • M) * matExp ((-t : ℂ) • M) := by
    intro r
    have hadd : (-r : ℂ) • M = (-(r - t) : ℂ) • M + (-t : ℂ) • M := by
      rw [← add_smul]; congr 1; push_cast; ring
    rw [hadd]
    exact matExp_add_of_commute _ _ (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, mul_comm])
  let K : Matrix ι ι ℂ := matExp ((-t : ℂ) • M)
  have h0 : ∀ a b : ι, HasDerivAt (fun h : ℝ => matExp ((-h : ℂ) • M) a b) ((-M) a b) 0 := by
    intro a b
    obtain ⟨hB_nn, hB⟩ := norm_pow_le_mat M
    let B : ℝ := Fintype.card ι * (∑ r : ι, ∑ c : ι, ‖M r c‖) + 1
    have hterm_eq : ∀ h : ℝ, matExp ((-h : ℂ) • M) a b =
        (1 : Matrix ι ι ℂ) a b + (-h : ℂ) * M a b +
        ∑' k : ℕ, (((k + 2).factorial : ℂ)⁻¹ * (-h : ℂ) ^ (k + 2) * (M ^ (k + 2)) a b) := by
      intro h
      simp only [matExp]
      have hs : Summable (fun k : ℕ => (k.factorial : ℂ)⁻¹ * ((((-h : ℝ) : ℂ) • M) ^ k) a b) :=
        summable_matExp_term (((-h : ℝ) : ℂ) • M) a b
      have hsp := hs.tsum_eq_zero_add
      have hs1 : Summable (fun k : ℕ => ((k + 1).factorial : ℂ)⁻¹ * ((((-h : ℝ) : ℂ) • M) ^ (k + 1)) a b) :=
        (summable_nat_add_iff (f := fun k : ℕ => (k.factorial : ℂ)⁻¹ * ((((-h : ℝ) : ℂ) • M) ^ k) a b) 1).mpr hs
      rw [show (-(h : ℂ)) = ((-h : ℝ) : ℂ) from (Complex.ofReal_neg h).symm, hsp, hs1.tsum_eq_zero_add]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
        zero_add, Nat.factorial_one, pow_one, Matrix.smul_apply, smul_eq_mul, smul_pow,
        Complex.ofReal_neg]
      ring
    have hrem : HasDerivAt
        (fun h : ℝ => ∑' k : ℕ, (((k + 2).factorial : ℂ)⁻¹ * (-h : ℂ) ^ (k + 2) * (M ^ (k + 2)) a b)) 0 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hbound : ∀ h : ℝ, |h| ≤ 1 →
          ‖h⁻¹ • ((∑' k : ℕ, (((k + 2).factorial : ℂ)⁻¹ * (-h : ℂ) ^ (k + 2) * (M ^ (k + 2)) a b)) - 0)‖ ≤
            |h| * (B ^ 2 * Real.exp B) := by
        intro h hh
        by_cases h0' : h = 0
        · subst h0'; simp
        · rw [sub_zero, norm_smul, norm_inv, Real.norm_eq_abs]
          have hsum_bd : ‖∑' k : ℕ, (((k + 2).factorial : ℂ)⁻¹ * (-h : ℂ) ^ (k + 2) * (M ^ (k + 2)) a b)‖ ≤
              h ^ 2 * (B ^ 2 * Real.exp B) := by
            have hSB : Summable (fun k : ℕ => h ^ 2 * B ^ 2 * (B ^ k / (k.factorial : ℝ))) :=
              (Real.summable_pow_div_factorial B).mul_left _
            have hS : Summable (fun k : ℕ => ‖((k + 2).factorial : ℂ)⁻¹ * (-h : ℂ) ^ (k + 2) * (M ^ (k + 2)) a b‖) := by
              refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hSB
              rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs]
              have habs : |h| ^ (k + 2) ≤ h ^ 2 := by
                rw [pow_add, sq_abs]
                calc |h| ^ k * h ^ 2 ≤ 1 ^ k * h ^ 2 :=
                      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg h) hh k) (sq_nonneg h)
                  _ = h ^ 2 := by simp
              have hfac : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
                exact_mod_cast Nat.factorial_le (by omega : k ≤ k + 2)
              have hfinv : ((k + 2).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ :=
                inv_anti₀ (by positivity) hfac
              calc ((k + 2).factorial : ℝ)⁻¹ * |h| ^ (k + 2) * ‖(M ^ (k + 2)) a b‖
                  ≤ (k.factorial : ℝ)⁻¹ * h ^ 2 * B ^ (k + 2) :=
                    mul_le_mul (mul_le_mul hfinv habs (by positivity) (by positivity))
                      (hB (k + 2) a b) (norm_nonneg _) (by positivity)
                _ = h ^ 2 * B ^ 2 * (B ^ k / (k.factorial : ℝ)) := by rw [pow_add, div_eq_inv_mul]; ring
            calc ‖∑' k : ℕ, (((k + 2).factorial : ℂ)⁻¹ * (-h : ℂ) ^ (k + 2) * (M ^ (k + 2)) a b)‖
                ≤ ∑' k : ℕ, ‖((k + 2).factorial : ℂ)⁻¹ * (-h : ℂ) ^ (k + 2) * (M ^ (k + 2)) a b‖ :=
                  norm_tsum_le_tsum_norm hS
              _ ≤ ∑' k : ℕ, h ^ 2 * B ^ 2 * (B ^ k / (k.factorial : ℝ)) := by
                  refine hS.tsum_le_tsum (fun k => ?_) hSB
                  rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs]
                  have habs : |h| ^ (k + 2) ≤ h ^ 2 := by
                    rw [pow_add, sq_abs]
                    calc |h| ^ k * h ^ 2 ≤ 1 ^ k * h ^ 2 :=
                          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg h) hh k) (sq_nonneg h)
                      _ = h ^ 2 := by simp
                  have hfac : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
                    exact_mod_cast Nat.factorial_le (by omega : k ≤ k + 2)
                  calc ((k + 2).factorial : ℝ)⁻¹ * |h| ^ (k + 2) * ‖(M ^ (k + 2)) a b‖
                      ≤ (k.factorial : ℝ)⁻¹ * h ^ 2 * B ^ (k + 2) :=
                        mul_le_mul (mul_le_mul (inv_anti₀ (by positivity) hfac) habs (by positivity) (by positivity))
                          (hB (k + 2) a b) (norm_nonneg _) (by positivity)
                    _ = h ^ 2 * B ^ 2 * (B ^ k / (k.factorial : ℝ)) := by rw [pow_add, div_eq_inv_mul]; ring
              _ = h ^ 2 * (B ^ 2 * Real.exp B) := by
                  rw [tsum_mul_left, show (∑' k : ℕ, B ^ k / (k.factorial : ℝ)) = Real.exp B by
                    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]]; ring
          calc |h|⁻¹ * ‖∑' k : ℕ, (((k + 2).factorial : ℂ)⁻¹ * (-h : ℂ) ^ (k + 2) * (M ^ (k + 2)) a b)‖
              ≤ |h|⁻¹ * (h ^ 2 * (B ^ 2 * Real.exp B)) := mul_le_mul_of_nonneg_left hsum_bd (by positivity)
            _ = |h| * (B ^ 2 * Real.exp B) := by rw [← sq_abs h]; field_simp [abs_ne_zero.mpr h0']
      have h0_lim : Tendsto (fun h : ℝ => |h| * (B ^ 2 * Real.exp B)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        simpa using ((continuous_abs.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const (B ^ 2 * Real.exp B)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0_lim)
      have hev : ∀ᶠ h in nhdsWithin (0 : ℝ) {0}ᶜ, |h| ≤ 1 := by
        have h1 : ∀ᶠ h in nhds (0 : ℝ), dist h 0 < 1 := Metric.ball_mem_nhds 0 one_pos
        exact (h1.filter_mono nhdsWithin_le_nhds).mono fun h hh => by
          rw [Real.dist_eq, sub_zero] at hh; exact hh.le
      exact hev.mono fun h hh => by
        have h0s : (∑' k : ℕ, (((k + 2).factorial : ℂ)⁻¹ * (-(0 : ℝ) : ℂ) ^ (k + 2) * (M ^ (k + 2)) a b)) = 0 := by
          simp [zero_pow (Nat.succ_ne_zero _)]
        simpa only [zero_add, h0s] using hbound h hh
    have hlin : HasDerivAt (fun h : ℝ => (1 : Matrix ι ι ℂ) a b + (-h : ℂ) * M a b) ((-M) a b) 0 := by
      have hc : HasDerivAt (fun h : ℝ => ((-h : ℝ) : ℂ)) (-1 : ℂ) 0 :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).neg).congr_deriv (by simp [Complex.ofRealCLM_apply])
      have hc' : HasDerivAt (fun h : ℝ => -(h : ℂ)) (-1 : ℂ) 0 := by simpa [Complex.ofReal_neg] using hc
      exact ((hc'.mul_const (M a b)).const_add _).congr_deriv (by simp)
    have htot : HasDerivAt
        (fun h : ℝ => ((1 : Matrix ι ι ℂ) a b + (-h : ℂ) * M a b) +
          ∑' k : ℕ, (((k + 2).factorial : ℂ)⁻¹ * (-h : ℂ) ^ (k + 2) * (M ^ (k + 2)) a b))
        ((-M) a b) 0 := by
      have h := hlin.add hrem
      exact h.congr_deriv (by simp)
    have hfn : (fun h : ℝ => matExp ((-h : ℂ) • M) a b) =
        fun h : ℝ => ((1 : Matrix ι ι ℂ) a b + (-h : ℂ) * M a b) +
          ∑' k : ℕ, (((k + 2).factorial : ℂ)⁻¹ * (-h : ℂ) ^ (k + 2) * (M ^ (k + 2)) a b) := funext hterm_eq
    rw [hfn]; exact htot
  have hfn : (fun r : ℝ => matExp ((-r : ℂ) • M) i j) =
      fun r : ℝ => ∑ p : ι, matExp ((-(r - t) : ℂ) • M) i p * K p j := by
    funext r; simpa [Matrix.mul_apply, K] using congrFun (congrFun (hshift r) i) j
  rw [hfn]
  have hd_p : ∀ p : ι, HasDerivAt (fun r : ℝ => matExp ((-(r - t) : ℂ) • M) i p * K p j)
      ((-M) i p * K p j) t := by
    intro p
    have hsub : HasDerivAt (fun r : ℝ => r - t) 1 t := (hasDerivAt_id' t).sub_const t
    have h0' : HasDerivAt (fun h : ℝ => matExp ((-h : ℂ) • M) i p) ((-M) i p) ((fun r : ℝ => r - t) t) := by
      simpa [sub_self] using h0 i p
    have hc : HasDerivAt (fun r : ℝ => matExp ((-(r - t) : ℂ) • M) i p) ((-M) i p) t := by
      have h1 : HasDerivAt ((fun h : ℝ => matExp ((-h : ℂ) • M) i p) ∘ fun r : ℝ => r - t) ((1 : ℝ) • (-M) i p) t :=
        h0'.scomp (h := fun r : ℝ => r - t) t hsub
      have h2 := h1.congr_deriv (one_smul ℝ ((-M) i p))
      exact (by simpa only [Function.comp_def, Complex.ofReal_sub] using h2 :
        HasDerivAt (fun r : ℝ => matExp ((-(r - t) : ℂ) • M) i p) ((-M) i p) t)
    exact (hc.mul_const (K p j))
  have hsum := HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) => hd_p p
  exact hsum.congr_deriv (by simp [Matrix.mul_apply, K])

private lemma matExp_kronecker_one {n₁ n₂ : ℕ} (F₁ : Matrix (Fin n₁) (Fin n₁) ℂ) :
    matExp (Matrix.kroneckerMap (· * ·) F₁ (1 : Matrix (Fin n₂) (Fin n₂) ℂ)) =
    Matrix.kroneckerMap (· * ·) (matExp F₁) (1 : Matrix (Fin n₂) (Fin n₂) ℂ) := by
  have hpow : ∀ k : ℕ, (Matrix.kroneckerMap (· * ·) F₁ (1 : Matrix (Fin n₂) (Fin n₂) ℂ)) ^ k =
      Matrix.kroneckerMap (· * ·) (F₁ ^ k) (1 : Matrix (Fin n₂) (Fin n₂) ℂ) := by
    intro k; induction k with
    | zero => ext ⟨a, b⟩ ⟨c, d⟩; simp only [pow_zero, Matrix.one_apply, Matrix.kroneckerMap_apply, Prod.mk.injEq]; split_ifs <;> simp_all
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [matExp, hpow, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hbd : b = d
  · subst hbd; simp
  · simp [hbd]

private lemma matExp_one_kronecker {n₁ n₂ : ℕ} (F₂ : Matrix (Fin n₂) (Fin n₂) ℂ) :
    matExp (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n₁) (Fin n₁) ℂ) F₂) =
    Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n₁) (Fin n₁) ℂ) (matExp F₂) := by
  have hpow : ∀ k : ℕ, (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n₁) (Fin n₁) ℂ) F₂) ^ k =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n₁) (Fin n₁) ℂ) (F₂ ^ k) := by
    intro k; induction k with
    | zero => ext ⟨a, b⟩ ⟨c, d⟩; simp only [pow_zero, Matrix.one_apply, Matrix.kroneckerMap_apply, Prod.mk.injEq]; split_ifs <;> simp_all
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [matExp, hpow, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hac : a = c
  · subst hac; simp
  · simp [hac]

private lemma matExp_fromBlocks {n₁ n₂ : ℕ}
    (X : Matrix (Fin n₁) (Fin n₁) ℂ) (Y : Matrix (Fin n₂) (Fin n₂) ℂ) :
    matExp (Matrix.fromBlocks X 0 0 Y) = Matrix.fromBlocks (matExp X) 0 0 (matExp Y) := by
  have hpow : ∀ k : ℕ, (Matrix.fromBlocks X 0 0 Y) ^ k = Matrix.fromBlocks (X ^ k) 0 0 (Y ^ k) := by
    intro k; induction k with
    | zero => ext a b; cases a <;> cases b <;> simp [Matrix.one_apply, Matrix.fromBlocks]
    | succ k ih =>
      rw [pow_succ, ih, Matrix.fromBlocks_multiply, pow_succ, pow_succ]
      simp
  ext a b; cases a <;> cases b <;> simp only [matExp, hpow, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, mul_zero, tsum_zero]

theorem OMA.solution : type_of% @OMA.S_mo_363984.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Dirac operator properties & positive eigenvalue pairing
    intro m n A
    have hherm : (diracMat A)ᴴ = diracMat A := by
      simp [diracMat, Matrix.fromBlocks_conjTranspose]
    have hodd : grading n m * diracMat A + diracMat A * grading n m = 0 := by
      simp [grading, diracMat, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    have hgam2 : grading n m * grading n m = 1 := by
      simp [grading, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
    have hD2 : diracMat A * diracMat A = Matrix.fromBlocks (Aᴴ * A) 0 0 (A * Aᴴ) := by
      simp [diracMat, Matrix.fromBlocks_multiply]
    refine ⟨hherm, hodd, hgam2, hD2, ?_⟩
    intro lam hlam
    let K1 := LinearMap.ker (Aᴴ * A - lam • 1).mulVecLin
    let K2 := LinearMap.ker (A * Aᴴ - lam • 1).mulVecLin
    have hfwd : ∀ v ∈ K1, A.mulVec v ∈ K2 := by
      intro v hv
      simp only [K1, K2, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv ⊢
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
    have hbwd : ∀ w ∈ K2, (lam⁻¹ • Aᴴ.mulVec w) ∈ K1 := by
      intro w hw
      simp only [K1, K2, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw ⊢
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hw,
        Matrix.mulVec_smul, smul_comm]
    let e : K1 ≃ₗ[ℂ] K2 :=
      { toFun := fun v => ⟨A.mulVec v.val, hfwd v.val v.property⟩
        invFun := fun w => ⟨lam⁻¹ • Aᴴ.mulVec w.val, hbwd w.val w.property⟩
        map_add' := fun u v => Subtype.ext (Matrix.mulVec_add A u.val v.val)
        map_smul' := fun r v => Subtype.ext (Matrix.mulVec_smul A r v.val)
        left_inv := fun v => by
          apply Subtype.ext
          have hv := v.property
          simp only [K1, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
            Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
          simp only [Matrix.mulVec_mulVec, hv, smul_smul, inv_mul_cancel₀ hlam, one_smul]
        right_inv := fun w => by
          apply Subtype.ext
          have hw := w.property
          simp only [K2, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
            Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw
          simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hw, smul_smul, inv_mul_cancel₀ hlam, one_smul] }
    exact ⟨e, fun _ => rfl⟩
  · -- (2) Heat semigroup & McKean-Singer formula
    intro m n A t s
    let D := diracMat A
    let D2 := D * D
    have hD2_comm : D * D2 = D2 * D := by simp [D2, Matrix.mul_assoc]
    have hstr_const : ∀ r : ℝ, supertrace n m (matExp ((-r : ℂ) • D2)) = (n : ℂ) - (m : ℂ) := by
      have hderiv0 : ∀ r : ℝ, HasDerivAt (fun u : ℝ => supertrace n m (matExp ((-u : ℂ) • D2))) 0 r := by
        intro r
        have hsum := HasDerivAt.fun_sum fun (p : Fin n ⊕ Fin m) (_ : p ∈ Finset.univ) =>
          ((hasDerivAt_matExp_smul D2 r p p).const_mul (grading n m p p))
        have htr_fn : (fun u : ℝ => supertrace n m (matExp ((-u : ℂ) • D2))) =
            fun u : ℝ => ∑ p : Fin n ⊕ Fin m, grading n m p p * matExp ((-u : ℂ) • D2) p p := by
          funext u; rw [supertrace, Matrix.trace]; refine Finset.sum_congr rfl fun p _ => ?_
          change (grading n m * matExp ((-u : ℂ) • D2)) p p = grading n m p p * matExp ((-u : ℂ) • D2) p p
          rw [Matrix.mul_apply, Finset.sum_eq_single p]
          · intro q _ hq
            cases p <;> cases q <;> simp only [grading, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
              Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
              Matrix.one_apply, Matrix.neg_apply]
            · rw [if_neg (fun h => hq (congrArg Sum.inl h.symm)), zero_mul]
            · rw [if_neg (fun h => hq (congrArg Sum.inr h.symm)), neg_zero, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [htr_fn]
        refine hsum.congr_deriv ?_
        have hval : (∑ p : Fin n ⊕ Fin m, grading n m p p * (-D2 * matExp ((-r : ℂ) • D2)) p p) =
            Matrix.trace (grading n m * (-D2 * matExp ((-r : ℂ) • D2))) := by
          rw [Matrix.trace]; refine Finset.sum_congr rfl fun p _ => ?_
          symm
          change (grading n m * (-D2 * matExp ((-r : ℂ) • D2))) p p =
            grading n m p p * (-D2 * matExp ((-r : ℂ) • D2)) p p
          rw [Matrix.mul_apply, Finset.sum_eq_single p]
          · intro q _ hq
            cases p <;> cases q <;> simp only [grading, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
              Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
              Matrix.one_apply, Matrix.neg_apply]
            · rw [if_neg (fun h => hq (congrArg Sum.inl h.symm)), zero_mul]
            · rw [if_neg (fun h => hq (congrArg Sum.inr h.symm)), neg_zero, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hval]
        let B : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ := D * matExp ((-r : ℂ) • D2)
        have hDB : D * B = B * D := by
          have hc : D * matExp ((-r : ℂ) • D2) = matExp ((-r : ℂ) • D2) * D :=
            matExp_comm_mul D ((-r : ℂ) • D2) (by rw [Matrix.mul_smul, Matrix.smul_mul, hD2_comm])
          show D * (D * matExp ((-r : ℂ) • D2)) = (D * matExp ((-r : ℂ) • D2)) * D
          conv_lhs => rw [hc, ← Matrix.mul_assoc]
        have hodd : grading n m * D + D * grading n m = 0 := by
          simp [D, grading, diracMat, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
        have h2 : (2 : ℂ) * Matrix.trace (grading n m * (D * B)) = 0 := by
          have hcyc : Matrix.trace (grading n m * (B * D)) = Matrix.trace (D * grading n m * B) := by
            rw [← Matrix.mul_assoc (grading n m) B D, Matrix.trace_mul_comm (grading n m * B) D,
              ← Matrix.mul_assoc]
          calc (2 : ℂ) * Matrix.trace (grading n m * (D * B))
              = Matrix.trace (grading n m * (D * B)) + Matrix.trace (grading n m * (D * B)) := by ring
            _ = Matrix.trace (grading n m * (D * B)) + Matrix.trace (grading n m * (B * D)) := by rw [hDB]
            _ = Matrix.trace (grading n m * D * B) + Matrix.trace (D * grading n m * B) := by
                rw [← Matrix.mul_assoc (grading n m) D B, hcyc]
            _ = Matrix.trace ((grading n m * D + D * grading n m) * B) := by
                rw [Matrix.add_mul, Matrix.trace_add]
            _ = 0 := by rw [hodd, Matrix.zero_mul, Matrix.trace_zero]
        have h0 : Matrix.trace (grading n m * (D * B)) = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
        rw [show -D2 * matExp ((-r : ℂ) • D2) = -(D * B) by dsimp only [D2, B]; rw [Matrix.neg_mul, Matrix.mul_assoc],
          Matrix.mul_neg, Matrix.trace_neg, h0, neg_zero]
      intro r
      have heq := is_const_of_deriv_eq_zero (fun u => (hderiv0 u).differentiableAt)
        (fun u => (hderiv0 u).deriv) r 0
      rw [heq]; simp [matExp_zero, supertrace, grading, Matrix.trace, Matrix.diag,
        Fintype.sum_sum_type, Matrix.fromBlocks]; ring
    have hrank : (n : ℤ) - (m : ℤ) =
        (Module.finrank ℂ (LinearMap.ker A.mulVecLin) : ℤ) -
        (Module.finrank ℂ (LinearMap.ker Aᴴ.mulVecLin) : ℤ) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      have h2 := LinearMap.finrank_range_add_finrank_ker Aᴴ.mulVecLin
      simp only [Module.finrank_pi, Fintype.card_fin] at h1 h2
      have hrr : Module.finrank ℂ (LinearMap.range A.mulVecLin) =
          Module.finrank ℂ (LinearMap.range Aᴴ.mulVecLin) := by
        have h1' : Module.finrank ℂ (LinearMap.range A.mulVecLin) = A.rank := rfl
        have h2' : Module.finrank ℂ (LinearMap.range Aᴴ.mulVecLin) = Aᴴ.rank := rfl
        rw [h1', h2']
        let e : (Fin n → ℂ) → (Fin n → ℂ) := fun v j => starRingEnd ℂ (v j)
        have hker_eq : Module.finrank ℂ (LinearMap.ker A.mulVecLin) =
            Module.finrank ℂ (LinearMap.ker (A.map (starRingEnd ℂ)).mulVecLin) := by
          let b := Module.finBasis ℂ (LinearMap.ker A.mulVecLin)
          have hmem : ∀ v, v ∈ LinearMap.ker A.mulVecLin ↔ e v ∈ LinearMap.ker (A.map (starRingEnd ℂ)).mulVecLin := by
            intro v; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
            have hm : (A.map (starRingEnd ℂ)).mulVec (e v) = fun i => starRingEnd ℂ (A.mulVec v i) := by
              ext i; simp [Matrix.mulVec, dotProduct, e, Matrix.map_apply, map_sum, map_mul]
            rw [hm]; constructor
            · intro h; ext i; simp [h]
            · intro h; ext i; exact (starRingEnd ℂ).injective (by simpa using congrFun h i)
          let w : Fin (Module.finrank ℂ (LinearMap.ker A.mulVecLin)) →
              LinearMap.ker (A.map (starRingEnd ℂ)).mulVecLin :=
            fun i => ⟨e (b i).val, (hmem _).mp (b i).property⟩
          have hli : LinearIndependent ℂ w := by
            rw [Fintype.linearIndependent_iff]; intro g hg
            have h0 : ∑ i, starRingEnd ℂ (g i) • (b i).val = 0 := by
              ext j
              have hj := congrFun (congrArg Subtype.val hg) j
              simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
                Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, w, e] at hj
              have := congrArg (starRingEnd ℂ) hj
              simpa [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] using this
            have h0' : ∑ i, starRingEnd ℂ (g i) • b i = 0 := Subtype.ext (by simpa using h0)
            have hc := Fintype.linearIndependent_iff.mp b.linearIndependent (fun i => starRingEnd ℂ (g i)) h0'
            intro i; exact (starRingEnd ℂ).injective (by simpa using hc i)
          have hsp : ⊤ ≤ Submodule.span ℂ (Set.range w) := by
            intro ⟨v, hv⟩ _
            have hev : e v ∈ LinearMap.ker A.mulVecLin := by
              rw [hmem]; simpa [show e (e v) = v by ext j; simp [e]] using hv
            have hrep := b.sum_repr ⟨e v, hev⟩
            have hval : ∑ i, starRingEnd ℂ (b.repr ⟨e v, hev⟩ i) • (w i).val = v := by
              ext j
              have hj := congrFun (congrArg Subtype.val hrep) j
              simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
                Pi.smul_apply, smul_eq_mul] at hj
              have := congrArg (starRingEnd ℂ) hj
              simpa [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, w, e] using this
            have hmem_s : (⟨v, hv⟩ : LinearMap.ker (A.map (starRingEnd ℂ)).mulVecLin) =
                ∑ i, starRingEnd ℂ (b.repr ⟨e v, hev⟩ i) • w i := Subtype.ext (by simpa using hval.symm)
            rw [hmem_s]
            exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
          exact (Module.finrank_eq_card_basis (Module.Basis.mk hli hsp) |>.trans (Fintype.card_fin _)).symm
        have hr_conj : (A.map (starRingEnd ℂ)).rank = A.rank := by
          have hk1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
          have hk2 := LinearMap.finrank_range_add_finrank_ker (A.map (starRingEnd ℂ)).mulVecLin
          rw [hker_eq] at hk1
          exact (by linarith : Module.finrank ℂ (LinearMap.range (A.map (starRingEnd ℂ)).mulVecLin) =
            Module.finrank ℂ (LinearMap.range A.mulVecLin))
        rw [show Aᴴ = (A.map (starRingEnd ℂ))ᵀ by ext i j; rfl, Matrix.rank_transpose, hr_conj]
      omega
    refine ⟨matExp_zero, hasDerivAt_matExp_smul D2 t, ?_, hstr_const t, hrank⟩
    rw [show ((s + t : ℝ) : ℂ) • D2 = (s : ℂ) • D2 + (t : ℂ) • D2 by rw [← add_smul]; push_cast; rfl]
    exact matExp_add_of_commute _ _ (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, mul_comm])
  · -- (3) Chern character properties
    intro n₁ n₂ F₁ F₂ c
    let α : ℂ := -(2 * (Real.pi : ℂ) * Complex.I)⁻¹
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [chernChar, matExp_zero, Matrix.trace, Matrix.diag]
    · simp only [chernChar]
      have hblk : α • Matrix.fromBlocks F₁ 0 0 F₂ = Matrix.fromBlocks (α • F₁) 0 0 (α • F₂) := by
        ext a b; cases a <;> cases b <;> simp [Matrix.fromBlocks]
      rw [hblk, matExp_fromBlocks]
      simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
      have hα : Complex.I * ((Real.pi : ℂ)⁻¹ * 2⁻¹) = -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        field_simp [hpi, Complex.I_ne_zero]; exact Complex.I_sq
      dsimp only [α]
    · simp only [chernChar, Matrix.trace, Fin.sum_univ_one, Matrix.diag, matExp]
      have hpow : ∀ k : ℕ, ((α • Matrix.of fun (_ _ : Fin 1) => c) ^ k) 0 0 = (α * c) ^ k := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]
          simp [Matrix.smul_apply]
      change (∑' k : ℕ, (k.factorial : ℂ)⁻¹ * ((α • Matrix.of fun (_ _ : Fin 1) => c) ^ k) 0 0) = _
      simp_rw [hpow, ← div_eq_inv_mul, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
      refine congrArg (fun z : ℂ => ∑' k : ℕ, z ^ k / (k.factorial : ℂ)) (by dsimp only [α]; ring)
    · simp only [chernChar]
      let X : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℂ :=
        Matrix.kroneckerMap (· * ·) (α • F₁) (1 : Matrix (Fin n₂) (Fin n₂) ℂ)
      let Y : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℂ :=
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n₁) (Fin n₁) ℂ) (α • F₂)
      have hadd : α • (Matrix.kroneckerMap (· * ·) F₁ (1 : Matrix (Fin n₂) (Fin n₂) ℂ) +
          Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n₁) (Fin n₁) ℂ) F₂) = X + Y := by
        ext ⟨a, b⟩ ⟨c, d⟩; simp [X, Y, Matrix.kroneckerMap_apply]; ring
      have hcomm : X * Y = Y * X := by
        simp [X, Y, ← Matrix.mul_kronecker_mul]
      rw [hadd, matExp_add_of_commute X Y hcomm, matExp_kronecker_one, matExp_one_kronecker,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      exact Matrix.trace_kronecker (matExp (α • F₁)) (matExp (α • F₂))
  · -- (4) Â-genus properties
    have hsinh_gt : ∀ t : ℝ, 0 < t → t < Real.sinh t := by
      intro t ht
      let g : ℝ → ℝ := fun s => Real.sinh s - s
      have hg0 : g 0 = 0 := by simp [g]
      have hgd : ∀ s : ℝ, HasDerivAt g (Real.cosh s - 1) s := fun s =>
        (Real.hasDerivAt_sinh s).sub (hasDerivAt_id' s)
      have hmono : StrictMonoOn g (Set.Icc 0 t) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
          (continuous_iff_continuousAt.mpr fun s => (hgd s).continuousAt).continuousOn ?_
        intro s hs; rw [interior_Icc] at hs; rw [(hgd s).deriv]
        have hch : 1 < Real.cosh s := by
          have := Real.cosh_sq_sub_sinh_sq s
          have hsh : Real.sinh s ≠ 0 := by
            intro heq; rw [Real.sinh_eq] at heq
            have : Real.exp s = Real.exp (-s) := by linarith
            linarith [Real.exp_injective this, hs.1]
          have hcp := Real.cosh_pos s
          nlinarith [sq_pos_of_ne_zero hsh]
        linarith
      linarith [hmono ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x; simp only [ahat, neg_div, Real.sinh_neg, div_neg, neg_neg]
    · intro x hx
      by_cases hp : 0 < x
      · have hs : 0 < x / 2 := by linarith
        have hlt := hsinh_gt (x / 2) hs
        refine ⟨div_pos hs (by linarith), (div_lt_one (by linarith)).mpr hlt⟩
      · have hn : 0 < -x / 2 := by linarith [lt_of_le_of_ne (le_of_not_gt hp) hx]
        have heq : ahat x = ahat (-x) := by simp only [ahat, neg_div, Real.sinh_neg, div_neg, neg_neg]
        rw [heq]; have hlt := hsinh_gt (-x / 2) hn
        refine ⟨div_pos hn (by linarith), (div_lt_one (by linarith)).mpr hlt⟩
    · have hd0 : HasDerivAt (fun x : ℝ => Real.sinh (x / 2)) (1 / 2 : ℝ) (0 : ℝ) := by
        have h := (Real.hasDerivAt_sinh ((0 : ℝ) / 2)).comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).div_const (2 : ℝ))
        exact h.congr_deriv (by simp [Real.cosh_zero])
      have hslope : Tendsto (fun x : ℝ => Real.sinh (x / 2) / x) (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (1 / 2 : ℝ)) := by
        have := hd0.tendsto_slope_zero
        simpa [Real.sinh_zero, smul_eq_mul, div_eq_inv_mul] using this
      have hinv := (hslope.const_mul (2 : ℝ)).inv₀ (by norm_num)
      refine (by simpa using hinv : Tendsto (fun x : ℝ => (2 * (Real.sinh (x / 2) / x))⁻¹)
        (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds 1)).congr fun x => ?_
      simp only [ahat]; field_simp
    · intro t; ring
    · -- Taylor o(h^5) bound for sinh(h/2) * (1 - h^2/24 + 7 h^4/5760) - h/2
      have hsinh_taylor : ∀ u : ℝ, |u| ≤ 1 → |Real.sinh u - (u + u ^ 3 / 6 + u ^ 5 / 120)| ≤ |u| ^ 7 := by
        intro u hu
        have hS : HasSum (fun n : ℕ => u ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) (Real.sinh u) := by
          have he1 : HasSum (fun n : ℕ => u ^ n / (n.factorial : ℝ)) (Real.exp u) := by
            rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
            exact (Real.summable_pow_div_factorial u).hasSum
          have he2 : HasSum (fun n : ℕ => (-u) ^ n / (n.factorial : ℝ)) (Real.exp (-u)) := by
            rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
            exact (Real.summable_pow_div_factorial (-u)).hasSum
          have hsub : HasSum (fun n : ℕ => (u ^ n - (-u) ^ n) / (2 * (n.factorial : ℝ))) (Real.sinh u) := by
            rw [Real.sinh_eq]
            have h1 := ((he1.sub he2).mul_left (1 / 2 : ℝ)).congr_fun
              (g := fun n : ℕ => (u ^ n - (-u) ^ n) / (2 * (n.factorial : ℝ))) (fun n => by ring)
            simpa [div_eq_inv_mul] using h1
          have hev_eq : (fun n : ℕ => (u ^ (2 * n + 1) - (-u) ^ (2 * n + 1)) / (2 * ((2 * n + 1).factorial : ℝ))) =
              fun n : ℕ => u ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
            funext n; rw [Odd.neg_pow ⟨n, rfl⟩]; ring
          have hzero : ∀ k : ℕ, (∀ n, k ≠ 2 * n + 1) → (u ^ k - (-u) ^ k) / (2 * (k.factorial : ℝ)) = 0 := by
            intro k hk
            rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
            · rw [Even.neg_pow ⟨m, rfl⟩]; ring
            · exact (hk m rfl).elim
          have hcomp' : HasSum (fun n : ℕ => (u ^ (2 * n + 1) - (-u) ^ (2 * n + 1)) / (2 * ((2 * n + 1).factorial : ℝ))) (Real.sinh u) := by
            have hinj : Function.Injective (fun n : ℕ => 2 * n + 1) := fun a b h => by dsimp only at h; omega
            exact (hinj.hasSum_iff (f := fun k : ℕ => (u ^ k - (-u) ^ k) / (2 * (k.factorial : ℝ)))
              (fun k hk => hzero k fun n hn => hk ⟨n, hn.symm⟩)).mpr hsub
          rwa [show (fun n : ℕ => (u ^ (2 * n + 1) - (-u) ^ (2 * n + 1)) / (2 * ((2 * n + 1).factorial : ℝ))) =
              fun n => u ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) from hev_eq] at hcomp'
        have hrem_s : HasSum (fun n : ℕ => u ^ (2 * (n + 3) + 1) / ((2 * (n + 3) + 1).factorial : ℝ))
            (Real.sinh u - (u + u ^ 3 / 6 + u ^ 5 / 120)) := by
          have hs := (hasSum_nat_add_iff' 3).mpr hS
          have hfin : ∑ i ∈ Finset.range 3, u ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ) =
              u + u ^ 3 / 6 + u ^ 5 / 120 := by
            norm_num [Finset.sum_range_succ, Nat.factorial]
          rwa [hfin] at hs
        have hterm_bd : ∀ n : ℕ, ‖u ^ (2 * (n + 3) + 1) / ((2 * (n + 3) + 1).factorial : ℝ)‖ ≤
            |u| ^ 7 / 2 * (1 / 2 : ℝ) ^ n := by
          intro n
          rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (show 0 < ((2 * (n + 3) + 1).factorial : ℝ) by positivity)]
          have hp : |u| ^ (2 * (n + 3) + 1) ≤ |u| ^ 7 := by
            rw [show 2 * (n + 3) + 1 = 7 + 2 * n by omega, pow_add]
            calc |u| ^ 7 * |u| ^ (2 * n) ≤ |u| ^ 7 * 1 ^ (2 * n) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) hu _) (by positivity)
              _ = |u| ^ 7 := by simp
          have hf : 2 * (2 : ℝ) ^ n ≤ ((2 * (n + 3) + 1).factorial : ℝ) := by
            have hn : ∀ m : ℕ, 2 * 2 ^ m ≤ (2 * (m + 3) + 1).factorial := by
              intro m; induction m with
              | zero => decide
              | succ m ih =>
                have : 2 * (m + 1 + 3) + 1 = (2 * (m + 3) + 1) + 2 := by omega
                have h42 : 2 ≤ (2 * (m + 3) + 1 + 2) * (2 * (m + 3) + 1 + 1) := by nlinarith
                rw [this, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
                calc 2 * (2 ^ m * 2) = 2 * (2 * 2 ^ m) := by ring
                  _ ≤ 2 * (2 * (m + 3) + 1).factorial := Nat.mul_le_mul_left 2 ih
                  _ ≤ ((2 * (m + 3) + 1 + 2) * (2 * (m + 3) + 1 + 1)) * (2 * (m + 3) + 1).factorial :=
                      Nat.mul_le_mul_right _ h42
                  _ = (2 * (m + 3) + 1 + 2) * ((2 * (m + 3) + 1 + 1) * (2 * (m + 3) + 1).factorial) := by ring
            exact_mod_cast hn n
          calc |u| ^ (2 * (n + 3) + 1) / ((2 * (n + 3) + 1).factorial : ℝ)
              ≤ |u| ^ 7 / (2 * (2 : ℝ) ^ n) := div_le_div₀ (by positivity) hp (by positivity) hf
            _ = |u| ^ 7 / 2 * (1 / 2 : ℝ) ^ n := by rw [one_div, inv_pow]; ring
        have hgeom : Summable (fun n : ℕ => |u| ^ 7 / 2 * (1 / 2 : ℝ) ^ n) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        have hSn' : Summable (fun n : ℕ => ‖u ^ (2 * (n + 3) + 1) / ((2 * (n + 3) + 1).factorial : ℝ)‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd hgeom
        rw [← hrem_s.tsum_eq]
        calc |∑' n : ℕ, u ^ (2 * (n + 3) + 1) / ((2 * (n + 3) + 1).factorial : ℝ)|
            = ‖∑' n : ℕ, u ^ (2 * (n + 3) + 1) / ((2 * (n + 3) + 1).factorial : ℝ)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∑' n : ℕ, ‖u ^ (2 * (n + 3) + 1) / ((2 * (n + 3) + 1).factorial : ℝ)‖ := norm_tsum_le_tsum_norm hSn'
          _ ≤ ∑' n : ℕ, |u| ^ 7 / 2 * (1 / 2 : ℝ) ^ n := hSn'.tsum_le_tsum hterm_bd hgeom
          _ = |u| ^ 7 := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (by simpa using ((continuous_abs.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const (4 : ℝ) :
          Tendsto (fun h : ℝ => |h| * 4) (nhdsWithin 0 {0}ᶜ) (nhds 0))
      have hev : ∀ᶠ h in nhdsWithin (0 : ℝ) {0}ᶜ, |h| ≤ 1 ∧ h ≠ 0 := by
        have h1 : ∀ᶠ h in nhds (0 : ℝ), dist h 0 < 1 := Metric.ball_mem_nhds 0 one_pos
        rw [eventually_nhdsWithin_iff]
        exact h1.mono fun h hh hne => ⟨by rw [Real.dist_eq, sub_zero] at hh; exact hh.le, hne⟩
      refine hev.mono fun h ⟨hh, hne⟩ => ?_
      let t := h / 2
      have ht : |t| ≤ 1 := by simp only [t, abs_div]; norm_num; linarith
      have hpoly : (1 - h ^ 2 / 24 + 7 * h ^ 4 / 5760) = 1 - t ^ 2 / 6 + 7 * t ^ 4 / 360 := by
        dsimp only [t]; ring
      have hq_bd : |1 - t ^ 2 / 6 + 7 * t ^ 4 / 360| ≤ 2 := by
        have h1 : |t ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg t) ht
        have h2 : |t ^ 4| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg t) ht
        have ha : |1 - t ^ 2 / 6 + 7 * t ^ 4 / 360| ≤ |1 - t ^ 2 / 6| + |7 * t ^ 4 / 360| := abs_add_le _ _
        have hb : |1 - t ^ 2 / 6| ≤ |1| + |t ^ 2 / 6| := abs_sub _ _
        have hc : |t ^ 2 / 6| = |t ^ 2| / 6 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        have hd : |7 * t ^ 4 / 360| = 7 * |t ^ 4| / 360 := by
          rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7), abs_of_pos (by norm_num : (0 : ℝ) < 360)]
        rw [abs_one] at hb; linarith
      have hrem_bd : |(Real.sinh t - (t + t ^ 3 / 6 + t ^ 5 / 120)) * (1 - t ^ 2 / 6 + 7 * t ^ 4 / 360)| ≤
          2 * |t| ^ 7 := by
        rw [abs_mul]
        calc _ ≤ |t| ^ 7 * 2 := mul_le_mul (hsinh_taylor t ht) hq_bd (abs_nonneg _) (by positivity)
          _ = 2 * |t| ^ 7 := by ring
      have hmain_id : Real.sinh t * (1 - t ^ 2 / 6 + 7 * t ^ 4 / 360) - t =
          (Real.sinh t - (t + t ^ 3 / 6 + t ^ 5 / 120)) * (1 - t ^ 2 / 6 + 7 * t ^ 4 / 360) +
          (t ^ 7 / 540 + 7 * t ^ 9 / 43200) := by ring
      have hpt_bd : |t ^ 7 / 540 + 7 * t ^ 9 / 43200| ≤ |t| ^ 7 := by
        have ht9 : |t ^ 9| ≤ |t| ^ 7 := by
          rw [abs_pow, show (9 : ℕ) = 7 + 2 by decide, pow_add]
          calc |t| ^ 7 * |t| ^ 2 ≤ |t| ^ 7 * 1 ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht 2) (by positivity)
            _ = |t| ^ 7 := by simp
        have hadd : |t ^ 7 / 540 + 7 * t ^ 9 / 43200| ≤ |t ^ 7 / 540| + |7 * t ^ 9 / 43200| := abs_add_le _ _
        have h1 : |t ^ 7 / 540| = |t| ^ 7 / 540 := by
          rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 540)]
        have h2 : |7 * t ^ 9 / 43200| = 7 * |t ^ 9| / 43200 := by
          rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7), abs_of_pos (by norm_num : (0 : ℝ) < 43200)]
        have ht7_nn : 0 ≤ |t| ^ 7 := by positivity
        linarith
      rw [Real.norm_eq_abs, abs_div, abs_pow, hpoly, hmain_id]
      have hnum_bd : |Real.sinh t - (t + t ^ 3 / 6 + t ^ 5 / 120)| * |1 - t ^ 2 / 6 + 7 * t ^ 4 / 360| ≤ 2 * |t| ^ 7 := by
        rwa [← abs_mul]
      have htot : |(Real.sinh t - (t + t ^ 3 / 6 + t ^ 5 / 120)) * (1 - t ^ 2 / 6 + 7 * t ^ 4 / 360) +
          (t ^ 7 / 540 + 7 * t ^ 9 / 43200)| ≤ 3 * |t| ^ 7 := by
        linarith [abs_add_le ((Real.sinh t - (t + t ^ 3 / 6 + t ^ 5 / 120)) * (1 - t ^ 2 / 6 + 7 * t ^ 4 / 360))
          (t ^ 7 / 540 + 7 * t ^ 9 / 43200)]
      have hpow_h : |t| ^ 7 = |h| ^ 7 / 128 := by simp only [t, abs_div]; norm_num [div_pow]
      have hdiv : 3 * |t| ^ 7 / |h| ^ 5 ≤ |h| * 4 := by
        rw [hpow_h]
        have hh5 : 0 < |h| ^ 5 := pow_pos (abs_pos.mpr hne) 5
        rw [div_le_iff₀ hh5]
        have : |h| ^ 7 = |h| ^ 2 * |h| ^ 5 := by ring
        rw [this]
        have h1 : |h| ^ 2 ≤ |h| := by nlinarith [abs_nonneg h]
        nlinarith [abs_nonneg h, hh5]
      exact (div_le_div_of_nonneg_right htot (by positivity)).trans hdiv
  · -- (5) Chern-Weil Bianchi closedness
    intro n k F A
    rw [Matrix.trace_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk : j < k := Finset.mem_range.mp hj
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
    have h1 : Matrix.trace (F ^ j * (F * A) * F ^ (k - 1 - j)) = Matrix.trace (F ^ k * A) := by
      rw [← Matrix.mul_assoc (F ^ j) F A, ← pow_succ, Matrix.mul_assoc (F ^ (j + 1)) A (F ^ (k - 1 - j)),
        Matrix.trace_mul_comm (F ^ (j + 1)) (A * F ^ (k - 1 - j)), Matrix.mul_assoc A,
        Matrix.trace_mul_comm A, ← pow_add, show k - 1 - j + (j + 1) = k by omega]
    have h2 : Matrix.trace (F ^ j * (A * F) * F ^ (k - 1 - j)) = Matrix.trace (F ^ k * A) := by
      rw [← Matrix.mul_assoc (F ^ j) A F, Matrix.mul_assoc (F ^ j * A) F (F ^ (k - 1 - j)),
        ← pow_succ', Matrix.trace_mul_comm (F ^ j * A) (F ^ (k - 1 - j + 1)),
        ← Matrix.mul_assoc, ← pow_add, show k - 1 - j + 1 + j = k by omega]
    rw [h1, h2, sub_self]
