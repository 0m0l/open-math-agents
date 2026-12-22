import OMAReductions.R_mo_118128_R1

/-!
# Proof of `mo-118128.R1.H1` (`ExponentialTransforms`)

For every positive integer `n` and every nonsingular integer Möbius transformation
`x = (a * exp(2/n) + b) / (c * exp(2/n) + d)` (`a * d ≠ b * c`), we show that the regular
continued fraction of `x` is eventually affine-periodic with:
* at least one positive linear slope,
* every maximal run of constant partial quotients having even length, and
* all positive slopes having rational-square ratios.

The proof uses Lambert's continued fraction `t_k = (2k+1)n + 1 / t_{k+1}` for
`t_0 = coth(1/n) = (exp(2/n) + 1) / (exp(2/n) - 1)`, direct unimodular reduction of the
resulting integer matrix `M_k` to an upper-triangular form `(A t_k + B) / D` with `A D = K`
and `|B| ≤ 2K`, and an odd-length Euclidean continued-fraction step that yields a
deterministic transition on a finite state space `(A, B, D, k mod K)`.
-/

namespace OMA.P_mo_118128_R1_H1

open OMA.S_mo_118128 GenContFract

/-! ## 1. Lambert's continued fraction for `coth(1/n)` -/

private def oddProd (k m : ℕ) : ℕ :=
  ∏ j ∈ Finset.range m, (2 * k + 2 * j + 1)

private lemma oddProd_succ (k m : ℕ) :
    oddProd k (m + 1) = oddProd k m * (2 * k + 2 * m + 1) := by
  simp [oddProd, Finset.prod_range_succ]

private lemma oddProd_succ' (k m : ℕ) :
    oddProd k (m + 1) = (2 * k + 1) * oddProd (k + 1) m := by
  unfold oddProd
  rw [Finset.prod_range_succ']
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_comm (∏ j ∈ Finset.range m, _)]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  ring

private lemma oddProd_pos (k m : ℕ) : 0 < oddProd k m := by
  unfold oddProd
  apply Finset.prod_pos
  intro j _
  omega

private lemma oddProd_mono (k m : ℕ) : oddProd k m ≤ oddProd (k + 1) m := by
  unfold oddProd
  apply Finset.prod_le_prod
  · intro j _; omega
  · intro j _; omega

private lemma factorial_two_mul (m : ℕ) :
    m.factorial * 2 ^ m * oddProd 0 m = (2 * m).factorial := by
  induction m with
  | zero => simp [oddProd]
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ, oddProd_succ]
    have h2 : (2 * (m + 1)).factorial = (2 * m + 2) * ((2 * m + 1) * (2 * m).factorial) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    rw [h2, ← ih]
    ring

private lemma factorial_two_mul_add_one (m : ℕ) :
    m.factorial * 2 ^ m * oddProd 1 m = (2 * m + 1).factorial := by
  induction m with
  | zero => simp [oddProd]
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ, oddProd_succ]
    have h2 : (2 * (m + 1) + 1).factorial =
        (2 * m + 3) * ((2 * m + 2) * (2 * m + 1).factorial) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    rw [h2, ← ih]
    ring

private noncomputable def lamTerm (x : ℝ) (k m : ℕ) : ℝ :=
  (x ^ 2 / 2) ^ m / ((m.factorial : ℝ) * (oddProd k m : ℝ))

private lemma lamTerm_nonneg (x : ℝ) (k m : ℕ) : 0 ≤ lamTerm x k m := by
  unfold lamTerm
  have h1 : 0 ≤ (x ^ 2 / 2) ^ m := by positivity
  have h2 : (0 : ℝ) < (m.factorial : ℝ) * (oddProd k m : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (Nat.cast_pos.mpr (oddProd_pos k m))
  exact div_nonneg h1 h2.le

private lemma lamTerm_le_exp (x : ℝ) (k m : ℕ) :
    lamTerm x k m ≤ (x ^ 2 / 2) ^ m / (m.factorial : ℝ) := by
  unfold lamTerm
  have h1 : 0 ≤ (x ^ 2 / 2) ^ m := by positivity
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hop : (1 : ℝ) ≤ (oddProd k m : ℝ) := by exact_mod_cast oddProd_pos k m
  exact div_le_div_of_nonneg_left h1 hfac (le_mul_of_one_le_right hfac.le hop)

private lemma summable_lamTerm (x : ℝ) (k : ℕ) : Summable (lamTerm x k) :=
  Summable.of_nonneg_of_le (lamTerm_nonneg x k) (lamTerm_le_exp x k)
    (Real.summable_pow_div_factorial (x ^ 2 / 2))

private noncomputable def lamG (x : ℝ) (k : ℕ) : ℝ :=
  ∑' m : ℕ, lamTerm x k m

private lemma one_le_lamG (x : ℝ) (k : ℕ) : 1 ≤ lamG x k := by
  have h0 : lamTerm x k 0 = 1 := by simp [lamTerm, oddProd]
  calc
    (1 : ℝ) = lamTerm x k 0 := h0.symm
    _ ≤ ∑' m : ℕ, lamTerm x k m :=
      (summable_lamTerm x k).le_tsum 0 (fun m _ => lamTerm_nonneg x k m)

private lemma lamG_pos (x : ℝ) (k : ℕ) : 0 < lamG x k := by
  linarith [one_le_lamG x k]

private lemma lamG_antitone_step (x : ℝ) (k : ℕ) : lamG x (k + 1) ≤ lamG x k := by
  unfold lamG
  apply (summable_lamTerm x (k + 1)).tsum_le_tsum _ (summable_lamTerm x k)
  intro m
  unfold lamTerm
  have h1 : 0 ≤ (x ^ 2 / 2) ^ m := by positivity
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hop : (0 : ℝ) < (oddProd k m : ℝ) := Nat.cast_pos.mpr (oddProd_pos k m)
  have hle : (oddProd k m : ℝ) ≤ (oddProd (k + 1) m : ℝ) := by
    exact_mod_cast oddProd_mono k m
  exact div_le_div_of_nonneg_left h1 (mul_pos hfac hop)
    (mul_le_mul_of_nonneg_left hle hfac.le)

private lemma lamTerm_diff (x : ℝ) (k m : ℕ) :
    lamTerm x k (m + 1) - lamTerm x (k + 1) (m + 1) =
      x ^ 2 / (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ)) * lamTerm x (k + 2) m := by
  unfold lamTerm
  have h1 : (oddProd k (m + 1) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) * (oddProd (k + 1) m : ℝ) := by
    exact_mod_cast oddProd_succ' k m
  have h2 : (oddProd (k + 1) (m + 1) : ℝ) =
      (oddProd (k + 1) m : ℝ) * ((2 * k + 2 * m + 3 : ℕ) : ℝ) := by
    have := oddProd_succ (k + 1) m
    have heq : 2 * (k + 1) + 2 * m + 1 = 2 * k + 2 * m + 3 := by omega
    rw [heq] at this
    exact_mod_cast this
  have h3 : (oddProd (k + 1) (m + 1) : ℝ) =
      ((2 * k + 3 : ℕ) : ℝ) * (oddProd (k + 2) m : ℝ) := by
    have := oddProd_succ' (k + 1) m
    have heq : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    rw [heq] at this
    exact_mod_cast this
  have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ m
  have h_op1 : (oddProd (k + 1) m : ℝ) ≠ 0 := by exact_mod_cast (oddProd_pos (k + 1) m).ne'
  have h_op2 : (oddProd (k + 2) m : ℝ) ≠ 0 := by exact_mod_cast (oddProd_pos (k + 2) m).ne'
  have h_facm : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have h_m1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h_2k1 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h_2k3 : ((2 * k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have h_2km3 : ((2 * k + 2 * m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have h_rel : (oddProd (k + 1) m : ℝ) * (2 * (k : ℝ) + 2 * (m : ℝ) + 3) =
      (2 * (k : ℝ) + 3) * (oddProd (k + 2) m : ℝ) := by
    have := h2.symm.trans h3
    push_cast at this
    exact this
  rw [h1, h2, hfac, pow_succ]
  push_cast
  field_simp
  linear_combination -2 * x ^ 2 * (x ^ 2 / 2) ^ m * ((m : ℝ) + 1) * h_rel

private lemma lamG_recurrence (x : ℝ) (k : ℕ) :
    lamG x k - lamG x (k + 1) =
      x ^ 2 / (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ)) * lamG x (k + 2) := by
  unfold lamG
  rw [← (summable_lamTerm x k).tsum_sub (summable_lamTerm x (k + 1))]
  have hsub : Summable (fun m => lamTerm x k m - lamTerm x (k + 1) m) :=
    (summable_lamTerm x k).sub (summable_lamTerm x (k + 1))
  rw [hsub.tsum_eq_zero_add]
  have h0 : lamTerm x k 0 - lamTerm x (k + 1) 0 = 0 := by simp [lamTerm, oddProd]
  rw [h0, zero_add]
  simp_rw [lamTerm_diff x k]
  rw [tsum_mul_left]

private lemma hasSum_real_exp (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x

private lemma lamG_zero_eq_cosh (x : ℝ) : lamG x 0 = Real.cosh x := by
  have hexp1 := hasSum_real_exp x
  have hexp2 := hasSum_real_exp (-x)
  have hsum : HasSum (fun n : ℕ => (x ^ n + (-x) ^ n) / (2 * (n.factorial : ℝ))) (Real.cosh x) := by
    rw [Real.cosh_eq]
    refine ((hexp1.add hexp2).div_const 2).congr_fun fun n => ?_
    ring
  have hterm : ∀ m : ℕ, lamTerm x 0 m = x ^ (2 * m) / ((2 * m).factorial : ℝ) := by
    intro m
    unfold lamTerm
    have hfac : ((2 * m).factorial : ℝ) = (m.factorial : ℝ) * 2 ^ m * (oddProd 0 m : ℝ) := by
      exact_mod_cast (factorial_two_mul m).symm
    rw [hfac, div_pow, ← pow_mul]
    ring
  have hbij : HasSum (fun m : ℕ => lamTerm x 0 m) (Real.cosh x) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (lamTerm_nonneg x 0) _).mpr ?_
    have hsub : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (2 * N),
        (x ^ n + (-x) ^ n) / (2 * (n.factorial : ℝ))) Filter.atTop (nhds (Real.cosh x)) :=
      hsum.tendsto_sum_nat.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
    refine hsub.congr fun N => ?_
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih, show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, hterm N]
      have hodd : x ^ (2 * N + 1) + (-x) ^ (2 * N + 1) = 0 := by
        rw [Odd.neg_pow ⟨N, rfl⟩]; ring
      have heven : (-x) ^ (2 * N) = x ^ (2 * N) := Even.neg_pow ⟨N, by ring⟩ x
      rw [hodd, heven]
      ring
  exact hbij.tsum_eq

private lemma mul_lamG_one_eq_sinh (x : ℝ) : x * lamG x 1 = Real.sinh x := by
  have hexp1 := hasSum_real_exp x
  have hexp2 := hasSum_real_exp (-x)
  have hsum : HasSum (fun n : ℕ => (x ^ n - (-x) ^ n) / (2 * (n.factorial : ℝ))) (Real.sinh x) := by
    rw [Real.sinh_eq]
    refine ((hexp1.sub hexp2).div_const 2).congr_fun fun n => ?_
    ring
  have hterm : ∀ m : ℕ, x * lamTerm x 1 m = x ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) := by
    intro m
    unfold lamTerm
    have hfac : ((2 * m + 1).factorial : ℝ) = (m.factorial : ℝ) * 2 ^ m * (oddProd 1 m : ℝ) := by
      exact_mod_cast (factorial_two_mul_add_one m).symm
    rw [hfac, div_pow, ← pow_mul, pow_succ]
    ring
  have hsub : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (2 * N),
      (x ^ n - (-x) ^ n) / (2 * (n.factorial : ℝ))) Filter.atTop (nhds (Real.sinh x)) :=
    hsum.tendsto_sum_nat.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
  have hmul : HasSum (fun m : ℕ => x * lamTerm x 1 m) (x * lamG x 1) :=
    (summable_lamTerm x 1).hasSum.mul_left x
  have heq : ∀ N : ℕ, ∑ m ∈ Finset.range N, x * lamTerm x 1 m =
      ∑ n ∈ Finset.range (2 * N), (x ^ n - (-x) ^ n) / (2 * (n.factorial : ℝ)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, hterm N]
      have hodd : (-x) ^ (2 * N + 1) = -(x ^ (2 * N + 1)) := Odd.neg_pow ⟨N, rfl⟩ x
      have heven : (-x) ^ (2 * N) = x ^ (2 * N) := Even.neg_pow ⟨N, by ring⟩ x
      rw [hodd, heven]
      ring
  exact tendsto_nhds_unique hmul.tendsto_sum_nat (hsub.congr fun N => (heq N).symm)

private noncomputable def lamT (n k : ℕ) : ℝ :=
  (((2 * k + 1) * n : ℕ) : ℝ) * lamG (1 / (n : ℝ)) k / lamG (1 / (n : ℝ)) (k + 1)

private lemma lamT_ge (n : ℕ) (hn : 0 < n) (k : ℕ) :
    (((2 * k + 1) * n : ℕ) : ℝ) ≤ lamT n k := by
  unfold lamT
  have hg1 : 0 < lamG (1 / (n : ℝ)) (k + 1) := lamG_pos _ _
  have hle : lamG (1 / (n : ℝ)) (k + 1) ≤ lamG (1 / (n : ℝ)) k := lamG_antitone_step _ _
  have hcoeff : (0 : ℝ) ≤ (((2 * k + 1) * n : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hg1]
  exact mul_le_mul_of_nonneg_left hle hcoeff

private lemma lamT_pos (n : ℕ) (hn : 0 < n) (k : ℕ) : 0 < lamT n k := by
  have h := lamT_ge n hn k
  have hpos : (0 : ℝ) < (((2 * k + 1) * n : ℕ) : ℝ) := by positivity
  linarith

private lemma lamT_rec (n : ℕ) (hn : 0 < n) (k : ℕ) :
    lamT n k = (((2 * k + 1) * n : ℕ) : ℝ) + 1 / lamT n (k + 1) := by
  unfold lamT
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hg1 : lamG (1 / (n : ℝ)) (k + 1) ≠ 0 := (lamG_pos _ _).ne'
  have hg2 : lamG (1 / (n : ℝ)) (k + 2) ≠ 0 := (lamG_pos _ _).ne'
  have h2k1 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2k3 : ((2 * k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have hrec := lamG_recurrence (1 / (n : ℝ)) k
  have hrec' : (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) * (n : ℝ) ^ 2 *
      (lamG (1 / (n : ℝ)) k - lamG (1 / (n : ℝ)) (k + 1)) = lamG (1 / (n : ℝ)) (k + 2) := by
    push_cast at hrec
    field_simp at hrec
    linarith
  have heq : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
  have heq2 : k + 1 + 1 = k + 2 := by omega
  rw [heq, heq2]
  push_cast
  field_simp
  linarith

private lemma lamT_gt_one (n : ℕ) (hn : 0 < n) (k : ℕ) : 1 < lamT n k := by
  rw [lamT_rec n hn k]
  have h1 : (1 : ℝ) ≤ (((2 * k + 1) * n : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega : 0 < 2 * k + 1) hn
  have h2 : 0 < 1 / lamT n (k + 1) := one_div_pos.mpr (lamT_pos n hn (k + 1))
  linarith

private lemma exp_eq_lamT_zero (n : ℕ) (hn : 0 < n) :
    Real.exp (2 / (n : ℝ)) = (lamT n 0 + 1) / (lamT n 0 - 1) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h0 : lamT n 0 = Real.cosh (1 / (n : ℝ)) / Real.sinh (1 / (n : ℝ)) := by
    unfold lamT
    have hcosh := lamG_zero_eq_cosh (1 / (n : ℝ))
    have hsinh := mul_lamG_one_eq_sinh (1 / (n : ℝ))
    rw [hcosh]
    have hg1 : lamG (1 / (n : ℝ)) 1 = (n : ℝ) * Real.sinh (1 / (n : ℝ)) := by
      have : (1 / (n : ℝ)) * lamG (1 / (n : ℝ)) 1 = Real.sinh (1 / (n : ℝ)) := hsinh
      field_simp at this ⊢
      linarith
    rw [hg1]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.one_mul]
    field_simp
  rw [h0, Real.cosh_eq, Real.sinh_eq]
  set e : ℝ := Real.exp (1 / (n : ℝ))
  have he1 : 0 < e := Real.exp_pos _
  have he2 : Real.exp (-(1 / (n : ℝ))) = e⁻¹ := Real.exp_neg _
  have he3 : Real.exp (2 / (n : ℝ)) = e * e := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hgt1 : 1 < e := Real.one_lt_exp_iff.mpr (by positivity)
  have hne : e - e⁻¹ ≠ 0 := by
    have hinv : e⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
    linarith
  have hfrac : (e + e⁻¹) / 2 / ((e - e⁻¹) / 2) = (e + e⁻¹) / (e - e⁻¹) := by field_simp
  have h1 : (e + e⁻¹) / (e - e⁻¹) + 1 = 2 * e / (e - e⁻¹) := by
    rw [div_add_one hne]; ring
  have h2 : (e + e⁻¹) / (e - e⁻¹) - 1 = 2 * e⁻¹ / (e - e⁻¹) := by
    rw [div_sub_one hne]; ring
  have hesq : e ^ 2 - 1 ≠ 0 := by nlinarith
  rw [he2, he3, hfrac, h1, h2]
  field_simp

/-! ## 2. 2x2 integer matrices and regular continued-fraction peeling -/

private structure Mat2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

private lemma Mat2.ext {M N : Mat2} (ha : M.a = N.a) (hb : M.b = N.b)
    (hc : M.c = N.c) (hd : M.d = N.d) : M = N := by
  cases M; cases N; simp_all

private def Mat2.I : Mat2 := ⟨1, 0, 0, 1⟩

private def Mat2.S (q : ℤ) : Mat2 := ⟨q, 1, 1, 0⟩

private def Mat2.mul (M N : Mat2) : Mat2 :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

private def Mat2.det (M : Mat2) : ℤ :=
  M.a * M.d - M.b * M.c

private noncomputable def Mat2.act (M : Mat2) (y : ℝ) : ℝ :=
  ((M.a : ℝ) * y + (M.b : ℝ)) / ((M.c : ℝ) * y + (M.d : ℝ))

private lemma Mat2.mul_assoc (L M N : Mat2) : (L.mul M).mul N = L.mul (M.mul N) := by
  cases L; cases M; cases N
  simp only [Mat2.mul, Mat2.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma Mat2.I_mul (M : Mat2) : Mat2.I.mul M = M := by
  cases M; simp [Mat2.I, Mat2.mul]

private lemma Mat2.det_mul (M N : Mat2) : (M.mul N).det = M.det * N.det := by
  cases M; cases N; simp only [Mat2.mul, Mat2.det]; ring

private lemma Mat2.det_S (q : ℤ) : (Mat2.S q).det = -1 := by
  simp [Mat2.S, Mat2.det]

private lemma Mat2.det_I : Mat2.I.det = 1 := by
  simp [Mat2.I, Mat2.det]

private lemma Mat2.I_act (y : ℝ) : Mat2.I.act y = y := by
  simp [Mat2.I, Mat2.act]

private lemma Mat2.S_act (q : ℤ) {y : ℝ} (hy : y ≠ 0) :
    (Mat2.S q).act y = (q : ℝ) + 1 / y := by
  simp only [Mat2.S, Mat2.act, Int.cast_one, Int.cast_zero, one_mul, add_zero]
  field_simp

private lemma Mat2.mul_act (M N : Mat2) {y : ℝ}
    (hN : (N.c : ℝ) * y + (N.d : ℝ) ≠ 0) :
    (M.mul N).act y = M.act (N.act y) := by
  simp only [Mat2.mul, Mat2.act, Int.cast_add, Int.cast_mul]
  field_simp
  ring

private def Mat2.listProd : List ℤ → Mat2
  | [] => Mat2.I
  | q :: qs => (Mat2.S q).mul (Mat2.listProd qs)

private lemma Mat2.det_listProd (l : List ℤ) :
    (Mat2.listProd l).det = (-1 : ℤ) ^ l.length := by
  induction l with
  | nil => simp [Mat2.listProd, Mat2.det_I]
  | cons q qs ih =>
    simp only [Mat2.listProd, List.length_cons, Mat2.det_mul, Mat2.det_S, ih, pow_succ']

private lemma stream_add_inv_zero (q : ℤ) {y : ℝ} (hy : 1 < y) :
    IntFractPair.stream ((q : ℝ) + 1 / y) 0 = some ⟨q, 1 / y⟩ := by
  have hy0 : 0 < y := by linarith
  have h1 : 0 < 1 / y := one_div_pos.mpr hy0
  have h2 : 1 / y < 1 := (div_lt_one hy0).mpr hy
  have hfl : ⌊(q : ℝ) + 1 / y⌋ = q := by
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  have hfr : Int.fract ((q : ℝ) + 1 / y) = 1 / y := by
    rw [Int.fract, hfl]
    ring
  rw [IntFractPair.stream, IntFractPair.of, hfl, hfr]

private lemma stream_add_inv_succ (q : ℤ) {y : ℝ} (hy : 1 < y) (t : ℕ) :
    IntFractPair.stream ((q : ℝ) + 1 / y) (t + 1) = IntFractPair.stream y t := by
  have hy0 : 0 < y := by linarith
  have h1 : 0 < 1 / y := one_div_pos.mpr hy0
  have h2 : 1 / y < 1 := (div_lt_one hy0).mpr hy
  have hfl : ⌊(q : ℝ) + 1 / y⌋ = q := by
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  have hfr : Int.fract ((q : ℝ) + 1 / y) = 1 / y := by
    rw [Int.fract, hfl]
    ring
  induction t with
  | zero =>
    change (IntFractPair.stream ((q : ℝ) + 1 / y) 0).bind
      (fun a => if a.fr = 0 then none else some (IntFractPair.of a.fr⁻¹)) =
      some (IntFractPair.of y)
    rw [stream_add_inv_zero q hy]
    simp [hy0.ne']
  | succ t ih =>
    exact congrArg (fun z : Option (IntFractPair ℝ) => z.bind fun a =>
      if a.fr = 0 then none else some (IntFractPair.of a.fr⁻¹)) ih

private lemma listProd_nonneg_cd (l : List ℤ) (hl : ∀ d ∈ l, 1 ≤ d) :
    0 ≤ (Mat2.listProd l).a ∧ 0 ≤ (Mat2.listProd l).b ∧
    0 ≤ (Mat2.listProd l).c ∧ 0 ≤ (Mat2.listProd l).d ∧
    1 ≤ (Mat2.listProd l).a + (Mat2.listProd l).b ∧
    1 ≤ (Mat2.listProd l).c + (Mat2.listProd l).d ∧
    1 ≤ (Mat2.listProd l).b + (Mat2.listProd l).d := by
  induction l with
  | nil => simp [Mat2.listProd, Mat2.I]
  | cons q qs ih =>
    have hq : 1 ≤ q := hl q (List.mem_cons_self ..)
    have hqs : ∀ d ∈ qs, 1 ≤ d := fun d hd => hl d (List.mem_cons_of_mem q hd)
    obtain ⟨ha, hb, hc, hd, hab, hcd, hbd⟩ := ih hqs
    simp only [Mat2.listProd, Mat2.S, Mat2.mul, one_mul, zero_mul, add_zero]
    refine ⟨by nlinarith, by nlinarith, ha, hb, by nlinarith, hab, by nlinarith⟩

private lemma listProd_act_gt_one (l : List ℤ) (hne : l ≠ [])
    (hl : ∀ d ∈ l, 1 ≤ d) {y : ℝ} (hy : 1 < y) :
    1 < (Mat2.listProd l).act y := by
  cases l with
  | nil => contradiction
  | cons q qs =>
    have hq : 1 ≤ q := hl q (List.mem_cons_self ..)
    have hqs : ∀ d ∈ qs, 1 ≤ d := fun d hd => hl d (List.mem_cons_of_mem q hd)
    obtain ⟨ha, hb, hc, hd, hab, hcd, _⟩ := listProd_nonneg_cd qs hqs
    have hden : 0 < ((Mat2.listProd qs).c : ℝ) * y + ((Mat2.listProd qs).d : ℝ) := by
      have hc' : (0 : ℝ) ≤ (Mat2.listProd qs).c := by exact_mod_cast hc
      have hd' : (0 : ℝ) ≤ (Mat2.listProd qs).d := by exact_mod_cast hd
      have hcd' : (1 : ℝ) ≤ ((Mat2.listProd qs).c : ℝ) + ((Mat2.listProd qs).d : ℝ) := by
        exact_mod_cast hcd
      nlinarith
    have hnum : 0 < ((Mat2.listProd qs).a : ℝ) * y + ((Mat2.listProd qs).b : ℝ) := by
      have ha' : (0 : ℝ) ≤ (Mat2.listProd qs).a := by exact_mod_cast ha
      have hb' : (0 : ℝ) ≤ (Mat2.listProd qs).b := by exact_mod_cast hb
      have hab' : (1 : ℝ) ≤ ((Mat2.listProd qs).a : ℝ) + ((Mat2.listProd qs).b : ℝ) := by
        exact_mod_cast hab
      nlinarith
    have hy' : 0 < (Mat2.listProd qs).act y := div_pos hnum hden
    rw [Mat2.listProd, Mat2.mul_act _ _ hden.ne', Mat2.S_act _ hy'.ne']
    have hq' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hinv : 0 < 1 / (Mat2.listProd qs).act y := one_div_pos.mpr hy'
    linarith

private lemma stream_listProd_shift (l : List ℤ) (hl : ∀ d ∈ l.tail, 1 ≤ d)
    {y : ℝ} (hy : 1 < y) (j : ℕ) :
    IntFractPair.stream ((Mat2.listProd l).act y) (l.length + j) = IntFractPair.stream y j := by
  induction l with
  | nil => simp [Mat2.listProd, Mat2.I_act]
  | cons q qs ih =>
    have hqs_all : ∀ d ∈ qs, 1 ≤ d := fun d hd => hl d hd
    have hqs_tail : ∀ d ∈ qs.tail, 1 ≤ d := fun d hd => hqs_all d (List.mem_of_mem_tail hd)
    obtain ⟨_, _, hc, hd, _, hcd, _⟩ := listProd_nonneg_cd qs hqs_all
    have hden : 0 < ((Mat2.listProd qs).c : ℝ) * y + ((Mat2.listProd qs).d : ℝ) := by
      have hc' : (0 : ℝ) ≤ (Mat2.listProd qs).c := by exact_mod_cast hc
      have hd' : (0 : ℝ) ≤ (Mat2.listProd qs).d := by exact_mod_cast hd
      have hcd' : (1 : ℝ) ≤ ((Mat2.listProd qs).c : ℝ) + ((Mat2.listProd qs).d : ℝ) := by
        exact_mod_cast hcd
      nlinarith
    have hy' : 1 < (Mat2.listProd qs).act y := by
      cases qs with
      | nil => simpa [Mat2.listProd, Mat2.I_act] using hy
      | cons q₁ qs' => exact listProd_act_gt_one (q₁ :: qs') (List.cons_ne_nil _ _) hqs_all hy
    rw [Mat2.listProd, Mat2.mul_act _ _ hden.ne', Mat2.S_act _ (by linarith)]
    rw [List.length_cons, show qs.length + 1 + j = (qs.length + j) + 1 by omega]
    rw [stream_add_inv_succ q hy' (qs.length + j)]
    exact ih hqs_tail

private lemma stream_listProd_digit (l : List ℤ) (hl : ∀ d ∈ l.tail, 1 ≤ d)
    {y : ℝ} (hy : 1 < y) (i : ℕ) (hi : i < l.length) :
    (IntFractPair.stream ((Mat2.listProd l).act y) i).map (fun p => p.b) = some l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons q qs ih =>
    have hqs_all : ∀ d ∈ qs, 1 ≤ d := fun d hd => hl d hd
    have hqs_tail : ∀ d ∈ qs.tail, 1 ≤ d := fun d hd => hqs_all d (List.mem_of_mem_tail hd)
    obtain ⟨_, _, hc, hd, _, hcd, _⟩ := listProd_nonneg_cd qs hqs_all
    have hden : 0 < ((Mat2.listProd qs).c : ℝ) * y + ((Mat2.listProd qs).d : ℝ) := by
      have hc' : (0 : ℝ) ≤ (Mat2.listProd qs).c := by exact_mod_cast hc
      have hd' : (0 : ℝ) ≤ (Mat2.listProd qs).d := by exact_mod_cast hd
      have hcd' : (1 : ℝ) ≤ ((Mat2.listProd qs).c : ℝ) + ((Mat2.listProd qs).d : ℝ) := by
        exact_mod_cast hcd
      nlinarith
    have hy' : 1 < (Mat2.listProd qs).act y := by
      cases qs with
      | nil => simpa [Mat2.listProd, Mat2.I_act] using hy
      | cons q₁ qs' => exact listProd_act_gt_one (q₁ :: qs') (List.cons_ne_nil _ _) hqs_all hy
    rw [Mat2.listProd, Mat2.mul_act _ _ hden.ne', Mat2.S_act _ (by linarith)]
    cases i with
    | zero =>
      rw [stream_add_inv_zero q hy']
      simp
    | succ i =>
      rw [stream_add_inv_succ q hy' i]
      exact ih hqs_tail i (by simpa using hi)

/-! ## 3. Finite Euclidean continued fractions with prescribed parity -/

private def euclidCF (P : ℤ) (Q : ℕ) : List ℤ :=
  if _hQ : Q = 0 then []
  else
    let q : ℤ := P / (Q : ℤ)
    let r : ℕ := (P % (Q : ℤ)).toNat
    if _hr : r = 0 then [q]
    else q :: euclidCF (Q : ℤ) r
termination_by Q
decreasing_by
  have hQpos : (0 : ℤ) < (Q : ℤ) := by omega
  have h1 : 0 ≤ P % (Q : ℤ) := Int.emod_nonneg P (by omega)
  have h2 : P % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos P hQpos
  omega

private lemma euclidCF_ne_nil (P : ℤ) (Q : ℕ) (hQ : 0 < Q) : euclidCF P Q ≠ [] := by
  rw [euclidCF]
  have hQ0 : Q ≠ 0 := by omega
  simp only [dif_neg hQ0]
  split_ifs <;> exact List.cons_ne_nil _ _

private lemma euclidCF_spec :
    ∀ (Q : ℕ) (P : ℤ) (hQ : 0 < Q), Int.gcd P (Q : ℤ) = 1 →
      let ds := euclidCF P Q
      ds.head? = some (P / (Q : ℤ)) ∧
      (∀ d ∈ ds.tail, 1 ≤ d) ∧
      (1 < Q → 2 ≤ ds.getLast (euclidCF_ne_nil P Q hQ)) ∧
      (Mat2.listProd ds).a = P ∧
      (Mat2.listProd ds).c = (Q : ℤ) ∧
      0 ≤ (Mat2.listProd ds).d ∧
      (Mat2.listProd ds).d < (Q : ℤ) := by
  intro Q
  induction Q using Nat.strong_induction_on with
  | h Q ih =>
    intro P hQ hcop
    have hne_self : euclidCF P Q ≠ [] := euclidCF_ne_nil P Q hQ
    have h_unfold : euclidCF P Q =
        if (P % (Q : ℤ)).toNat = 0 then [P / (Q : ℤ)]
        else (P / (Q : ℤ)) :: euclidCF (Q : ℤ) (P % (Q : ℤ)).toNat := by
      conv_lhs => rw [euclidCF]
      have hQ0 : Q ≠ 0 := by omega
      simp only [dif_neg hQ0, dite_eq_ite]
    set q : ℤ := P / (Q : ℤ)
    set r : ℕ := (P % (Q : ℤ)).toNat
    have hmod_nn : 0 ≤ P % (Q : ℤ) := Int.emod_nonneg P (by omega)
    have hmod_lt : P % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos P (by omega)
    have hr_cast : (r : ℤ) = P % (Q : ℤ) := Int.toNat_of_nonneg hmod_nn
    have hdiv : P = q * (Q : ℤ) + (r : ℤ) := by
      have := Int.emod_add_mul_ediv P (Q : ℤ)
      rw [← hr_cast] at this
      linarith
    by_cases hr : r = 0
    · have hds : euclidCF P Q = [q] := by rw [h_unfold]; simp [r, hr, q]
      have hQ1 : Q = 1 := by
        have hdvd : (Q : ℤ) ∣ P := by
          refine ⟨q, ?_⟩
          rw [hdiv, hr]; simp; ring
        have h1 : Q ∣ Int.gcd P (Q : ℤ) := by
          rw [Int.gcd_def]
          exact Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hdvd) (dvd_refl Q)
        rw [hcop] at h1
        exact Nat.eq_one_of_dvd_one h1
      have hP : P = q := by rw [hdiv, hr, hQ1]; simp
      refine ⟨by rw [hds]; rfl, by rw [hds]; simp, fun h => by omega, ?_, ?_, ?_, ?_⟩
      · rw [hds]; simp [Mat2.listProd, Mat2.S, Mat2.I, Mat2.mul, hP]
      · rw [hds, hQ1]; simp [Mat2.listProd, Mat2.S, Mat2.I, Mat2.mul]
      · rw [hds]; simp [Mat2.listProd, Mat2.S, Mat2.I, Mat2.mul]
      · rw [hds]; simp [Mat2.listProd, Mat2.S, Mat2.I, Mat2.mul]; omega
    · have hds : euclidCF P Q = q :: euclidCF (Q : ℤ) r := by
        rw [h_unfold]; simp [r, hr, q]
      have hr_pos : 0 < r := by omega
      have hr_lt : r < Q := by omega
      have hcop' : Int.gcd (Q : ℤ) (r : ℤ) = 1 := by
        apply Nat.eq_one_of_dvd_one
        rw [← hcop]
        have hdvdQ : (Int.gcd (Q : ℤ) (r : ℤ) : ℤ) ∣ (Q : ℤ) := Int.gcd_dvd_left (Q : ℤ) (r : ℤ)
        have hdvdr : (Int.gcd (Q : ℤ) (r : ℤ) : ℤ) ∣ (r : ℤ) := Int.gcd_dvd_right (Q : ℤ) (r : ℤ)
        have hdvdP : (Int.gcd (Q : ℤ) (r : ℤ) : ℤ) ∣ P := by
          rw [hdiv]
          exact dvd_add (dvd_mul_of_dvd_right hdvdQ q) hdvdr
        rw [Int.gcd_def]
        exact Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hdvdP) (Int.natAbs_dvd_natAbs.mpr hdvdQ)
      obtain ⟨hhead, htail, hlast, ha, hc, hd0, hdlt⟩ := ih r hr_lt (Q : ℤ) hr_pos hcop'
      set tl := euclidCF (Q : ℤ) r
      have hne_tl : tl ≠ [] := euclidCF_ne_nil (Q : ℤ) r hr_pos
      have htl_pos : ∀ d ∈ tl, 1 ≤ d := by
        cases htl : tl with
        | nil => exact absurd htl hne_tl
        | cons d0 ds' =>
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hd'
          · rw [htl] at hhead
            simp only [List.head?_cons, Option.some.injEq] at hhead
            rw [hhead]
            exact Int.le_ediv_of_mul_le (by omega) (by omega)
          · rw [htl] at htail
            exact htail d hd'
      have hlast_ge2 : 2 ≤ (euclidCF P Q).getLast hne_self := by
        have hgl : (euclidCF P Q).getLast hne_self = tl.getLast hne_tl := by
          simp only [hds, List.getLast_cons hne_tl]
        rw [hgl]
        by_cases hr1 : r = 1
        · have htl_eq : tl = [(Q : ℤ)] := by
            dsimp [tl]; rw [hr1, euclidCF]; simp
          have hgl1 : tl.getLast hne_tl = (Q : ℤ) := by
            simp only [htl_eq, List.getLast_singleton]
          rw [hgl1]; omega
        · exact hlast (by omega)
      refine ⟨by rw [hds]; rfl, by rw [hds]; exact htl_pos, fun _ => hlast_ge2, ?_, ?_, ?_, ?_⟩
      · rw [hds]; simp only [Mat2.listProd, Mat2.S, Mat2.mul, one_mul, zero_mul, add_zero, ha, hc]
        linarith
      · rw [hds]; simp only [Mat2.listProd, Mat2.S, Mat2.mul, one_mul, zero_mul, add_zero, ha]
      · rw [hds]; simp only [Mat2.listProd, Mat2.S, Mat2.mul, one_mul, zero_mul, add_zero]
        exact (listProd_nonneg_cd tl htl_pos).2.1
      · rw [hds]; simp only [Mat2.listProd, Mat2.S, Mat2.mul, one_mul, zero_mul, add_zero]
        by_cases hr1 : r = 1
        · have htl_eq : tl = [(Q : ℤ)] := by dsimp [tl]; rw [hr1, euclidCF]; simp
          rw [htl_eq]; simp [Mat2.listProd, Mat2.S, Mat2.I, Mat2.mul]; omega
        · have hdet := Mat2.det_listProd tl
          have hdet_le : |(Mat2.listProd tl).det| = 1 := by
            rw [hdet]
            rcases Nat.even_or_odd tl.length with ⟨m, hm⟩ | ⟨m, hm⟩
            · rw [hm, show m + m = 2 * m by omega, pow_mul]; norm_num
            · rw [hm, pow_succ, pow_mul]; norm_num
          rw [Mat2.det, ha, hc] at hdet_le
          have h1 : (Mat2.listProd tl).b * (r : ℤ) ≤ (Q : ℤ) * (Mat2.listProd tl).d + 1 := by
            have := abs_le.mp hdet_le.le
            linarith
          have hd_le : (Mat2.listProd tl).d ≤ (r : ℤ) - 1 := by omega
          have hmul_lt : (Mat2.listProd tl).b * (r : ℤ) < (Q : ℤ) * (r : ℤ) := by nlinarith
          exact lt_of_mul_lt_mul_right hmul_lt (by omega)

private def toggleLast : List ℤ → List ℤ
  | [] => []
  | [a] => [a - 1, 1]
  | x :: xs => x :: toggleLast xs

private lemma toggleLast_length (l : List ℤ) (hne : l ≠ []) :
    (toggleLast l).length = l.length + 1 := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simp [toggleLast]
    | cons y ys =>
      have h := ih (List.cons_ne_nil y ys)
      simp only [toggleLast, List.length_cons, h]

private lemma toggleLast_mem_tail (l : List ℤ) (hne : l ≠ [])
    (htail : ∀ d ∈ l.tail, 1 ≤ d) (hlast : 2 ≤ l.getLast hne ∨ l.length = 1) :
    ∀ d ∈ (toggleLast l).tail, 1 ≤ d := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simp [toggleLast]
    | cons y ys =>
      have hlast' : 2 ≤ (y :: ys).getLast (List.cons_ne_nil _ _) := by
        rcases hlast with h | h
        · simpa [List.getLast_cons (List.cons_ne_nil y ys)] using h
        · simp at h
      cases ys with
      | nil =>
        simp only [toggleLast, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false]
        intro d hd
        simp only [List.getLast_singleton] at hlast'
        rcases hd with rfl | rfl <;> omega
      | cons z zs =>
        have hy : 1 ≤ y := htail y (List.mem_cons_self ..)
        have htl : ∀ d ∈ (y :: z :: zs).tail, 1 ≤ d := fun d hd => htail d (List.mem_cons_of_mem y hd)
        have ih' := ih (List.cons_ne_nil _ _) htl (Or.inl hlast')
        intro d hd
        simp only [toggleLast, List.tail_cons] at hd ih'
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact hy
        · exact ih' d hd'

private lemma listProd_toggleLast (l : List ℤ) (hne : l ≠ []) :
    (Mat2.listProd (toggleLast l)).a = (Mat2.listProd l).a ∧
    (Mat2.listProd (toggleLast l)).c = (Mat2.listProd l).c ∧
    (Mat2.listProd (toggleLast l)).b = (Mat2.listProd l).a - (Mat2.listProd l).b ∧
    (Mat2.listProd (toggleLast l)).d = (Mat2.listProd l).c - (Mat2.listProd l).d := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp [toggleLast, Mat2.listProd, Mat2.S, Mat2.I, Mat2.mul]
    | cons y ys =>
      obtain ⟨ha, hc, hb, hd⟩ := ih (List.cons_ne_nil y ys)
      have htl : toggleLast (x :: y :: ys) = x :: toggleLast (y :: ys) := rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [htl, Mat2.listProd, Mat2.listProd]
        simp only [Mat2.S, Mat2.mul, one_mul, zero_mul, add_zero, ha, hc]
      · rw [htl, Mat2.listProd, Mat2.listProd]
        simp only [Mat2.S, Mat2.mul, one_mul, zero_mul, add_zero, ha]
      · rw [htl, Mat2.listProd, Mat2.listProd]
        simp only [Mat2.S, Mat2.mul, one_mul, zero_mul, add_zero, hb, hd]; ring
      · rw [htl, Mat2.listProd, Mat2.listProd]
        simp only [Mat2.S, Mat2.mul, one_mul, zero_mul, add_zero, hb]

private def parityCF (P : ℤ) (Q : ℕ) (wantOdd : Bool) : List ℤ :=
  let ds := euclidCF P Q
  if (ds.length % 2 == 1) == wantOdd then ds else toggleLast ds

private lemma parityCF_spec (P : ℤ) (Q : ℕ) (hQ : 0 < Q) (hcop : Int.gcd P (Q : ℤ) = 1)
    (wantOdd : Bool) :
    let ds := parityCF P Q wantOdd
    ds ≠ [] ∧
    (∀ d ∈ ds.tail, 1 ≤ d) ∧
    (Mat2.listProd ds).a = P ∧
    (Mat2.listProd ds).c = (Q : ℤ) ∧
    0 ≤ (Mat2.listProd ds).d ∧
    (Mat2.listProd ds).d ≤ (Q : ℤ) ∧
    (Mat2.listProd ds).det = if wantOdd then -1 else 1 := by
  have hne := euclidCF_ne_nil P Q hQ
  obtain ⟨_, htail, hlast, ha, hc, hd0, hdlt⟩ := euclidCF_spec Q P hQ hcop
  dsimp only [parityCF]
  set ds := euclidCF P Q
  have hdet_even_odd (l : List ℤ) :
      (-1 : ℤ) ^ l.length = if l.length % 2 = 1 then -1 else 1 := by
    rcases Nat.even_or_odd l.length with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm, show m + m = 2 * m by omega, pow_mul]; norm_num
    · rw [hm, pow_succ, pow_mul]; norm_num
  by_cases hp : (ds.length % 2 == 1) == wantOdd
  · simp only [if_pos hp]
    refine ⟨hne, htail, ha, hc, hd0, hdlt.le, ?_⟩
    rw [Mat2.det_listProd, hdet_even_odd]
    cases wantOdd <;> simp_all
  · simp only [if_neg hp]
    have hlen := toggleLast_length ds hne
    have hne' : toggleLast ds ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen
    have hlast_or : 2 ≤ ds.getLast hne ∨ ds.length = 1 := by
      by_cases hQ1 : Q = 1
      · right
        have hds1 : ds = [P] := by dsimp [ds]; rw [hQ1, euclidCF]; simp
        rw [hds1]; rfl
      · left; exact hlast (by omega)
    obtain ⟨ha', hc', _, hd'⟩ := listProd_toggleLast ds hne
    refine ⟨hne', toggleLast_mem_tail ds hne htail hlast_or,
      by rw [ha', ha], by rw [hc', hc],
      by rw [hd', hc]; omega, by rw [hd', hc]; omega, ?_⟩
    rw [Mat2.det_listProd, hdet_even_odd, hlen]
    cases wantOdd <;> simp_all <;> omega

private def evenTail (Q₁ R₁ : ℕ) : List ℤ :=
  if R₁ = 0 then []
  else
    let tl := euclidCF (Q₁ : ℤ) R₁
    if tl.length % 2 = 0 then tl else toggleLast tl

private lemma evenTail_spec (Q₁ R₁ : ℕ) (hQ₁ : 0 < Q₁) (hR₁ : R₁ < Q₁)
    (hcop : Nat.Coprime R₁ Q₁) :
    let tl := evenTail Q₁ R₁
    tl.length % 2 = 0 ∧
    (∀ d ∈ tl, 1 ≤ d) ∧
    (Mat2.listProd tl).a = (Q₁ : ℤ) ∧
    (Mat2.listProd tl).c = (R₁ : ℤ) ∧
    0 ≤ (Mat2.listProd tl).b ∧
    (Mat2.listProd tl).b < (Q₁ : ℤ) ∧
    (Mat2.listProd tl).det = 1 := by
  dsimp only [evenTail]
  by_cases hR0 : R₁ = 0
  · subst hR0
    have hQ1 : Q₁ = 1 := by simpa using hcop
    subst hQ1
    simp [Mat2.listProd, Mat2.I, Mat2.det]
  · simp only [if_neg hR0]
    have hRpos : 0 < R₁ := by omega
    have hcop_int : Int.gcd (Q₁ : ℤ) (R₁ : ℤ) = 1 := by
      rw [Int.gcd_def]
      simpa [Nat.gcd_comm] using hcop.gcd_eq_one
    have hne := euclidCF_ne_nil (Q₁ : ℤ) R₁ hRpos
    obtain ⟨hhead, htail, hlast, ha, hc, _, hdlt⟩ := euclidCF_spec R₁ (Q₁ : ℤ) hRpos hcop_int
    set tl := euclidCF (Q₁ : ℤ) R₁
    have htl_pos : ∀ d ∈ tl, 1 ≤ d := by
      cases htl : tl with
      | nil => exact absurd htl hne
      | cons d0 ds' =>
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd'
        · rw [htl] at hhead
          simp only [List.head?_cons, Option.some.injEq] at hhead
          rw [hhead]
          exact Int.le_ediv_of_mul_le (by omega) (by omega)
        · rw [htl] at htail
          exact htail d hd'
    have hlast_ge2 : 2 ≤ tl.getLast hne := by
      by_cases hR1 : R₁ = 1
      · have htl_eq : tl = [(Q₁ : ℤ)] := by dsimp [tl]; rw [hR1, euclidCF]; simp
        have hgl1 : tl.getLast hne = (Q₁ : ℤ) := by simp only [htl_eq, List.getLast_singleton]
        rw [hgl1]; omega
      · exact hlast (by omega)
    have hb_pos : 0 < (Mat2.listProd tl).b := by
      cases htl : tl with
      | nil => exact absurd htl hne
      | cons d0 ds' =>
        have hd0' : 1 ≤ d0 := htl_pos d0 (by rw [htl]; exact List.mem_cons_self ..)
        have hds' : ∀ d ∈ ds', 1 ≤ d := fun d hd => htl_pos d (by rw [htl]; exact List.mem_cons_of_mem _ hd)
        obtain ⟨_, hb', _, hd', _, _, hbd'⟩ := listProd_nonneg_cd ds' hds'
        simp only [Mat2.listProd, Mat2.S, Mat2.mul, one_mul, zero_mul, add_zero]
        nlinarith
    have hb_lt : (Mat2.listProd tl).b < (Q₁ : ℤ) := by
      by_cases hR1 : R₁ = 1
      · have htl_eq : tl = [(Q₁ : ℤ)] := by dsimp [tl]; rw [hR1, euclidCF]; simp
        rw [htl_eq]; simp [Mat2.listProd, Mat2.S, Mat2.I, Mat2.mul]; omega
      · have hdet := Mat2.det_listProd tl
        have hdet_abs : |(Mat2.listProd tl).det| = 1 := by
          rw [hdet]
          rcases Nat.even_or_odd tl.length with ⟨m, hm⟩ | ⟨m, hm⟩
          · rw [hm, show m + m = 2 * m by omega, pow_mul]; norm_num
          · rw [hm, pow_succ, pow_mul]; norm_num
        rw [Mat2.det, ha, hc] at hdet_abs
        have h1 : (Mat2.listProd tl).b * (R₁ : ℤ) ≤ (Q₁ : ℤ) * (Mat2.listProd tl).d + 1 := by
          have := abs_le.mp hdet_abs.le
          linarith
        have hd_le : (Mat2.listProd tl).d ≤ (R₁ : ℤ) - 1 := by omega
        have hmul : (Mat2.listProd tl).b * (R₁ : ℤ) < (Q₁ : ℤ) * (R₁ : ℤ) := by nlinarith
        exact lt_of_mul_lt_mul_right hmul (by omega)
    by_cases hev : tl.length % 2 = 0
    · simp only [if_pos hev]
      refine ⟨hev, htl_pos, ha, hc, hb_pos.le, hb_lt, ?_⟩
      rw [Mat2.det_listProd]
      obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hev
      rw [hm, pow_mul]; norm_num
    · simp only [if_neg hev]
      have hlen := toggleLast_length tl hne
      have hev' : (toggleLast tl).length % 2 = 0 := by omega
      have hpos' : ∀ d ∈ toggleLast tl, 1 ≤ d := by
        cases htl : tl with
        | nil => exact absurd htl hne
        | cons d0 ds' =>
          cases ds' with
          | nil =>
            simp only [toggleLast, List.mem_cons, List.not_mem_nil, or_false]
            intro d hd
            have h2 : 2 ≤ d0 := by
              have hgl1 : tl.getLast hne = d0 := by simp only [htl, List.getLast_singleton]
              linarith
            rcases hd with rfl | rfl <;> omega
          | cons d1 ds'' =>
            have hd0' : 1 ≤ d0 := htl_pos d0 (by rw [htl]; exact List.mem_cons_self ..)
            have htl' := toggleLast_mem_tail tl hne
              (fun d hd => htl_pos d (List.mem_of_mem_tail hd)) (Or.inl hlast_ge2)
            rw [htl] at htl'
            intro d hd
            simp only [toggleLast] at hd htl'
            rcases List.mem_cons.mp hd with rfl | hd'
            · exact hd0'
            · exact htl' d hd'
      obtain ⟨ha', hc', hb', _⟩ := listProd_toggleLast tl hne
      refine ⟨hev', hpos', by rw [ha', ha], by rw [hc', hc],
        by rw [hb', ha]; omega, by rw [hb', ha]; omega, ?_⟩
      rw [Mat2.det_listProd]
      obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hev'
      rw [hm, pow_mul]; norm_num

/-! ## 4. Initial reduction of `M_k` to `(A * t_k + B) / D` -/

private def lamMat (M₀ : Mat2) (n : ℕ) : ℕ → Mat2
  | 0 => M₀
  | k + 1 => (lamMat M₀ n k).mul (Mat2.S (((2 * k + 1) * n : ℕ) : ℤ))

private lemma lamMat_det_abs (M₀ : Mat2) (n k : ℕ) :
    (lamMat M₀ n k).det.natAbs = M₀.det.natAbs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [lamMat, Mat2.det_mul, Mat2.det_S, mul_neg_one, Int.natAbs_neg, ih]

private lemma lamMat_cd_step (M₀ : Mat2) (n k : ℕ) :
    (lamMat M₀ n (k + 1)).c = (((2 * k + 1) * n : ℕ) : ℤ) * (lamMat M₀ n k).c + (lamMat M₀ n k).d ∧
    (lamMat M₀ n (k + 1)).d = (lamMat M₀ n k).c := by
  simp [lamMat, Mat2.mul, Mat2.S, mul_comm]

private lemma lamMat_eventually_growing (M₀ : Mat2) (n : ℕ) (hn : 0 < n)
    (hdet : M₀.det ≠ 0) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      (lamMat M₀ n k).d.natAbs < (lamMat M₀ n k).c.natAbs := by
  have persist : ∀ k, 1 ≤ k → (lamMat M₀ n k).d.natAbs < (lamMat M₀ n k).c.natAbs →
      ∀ j, k ≤ j → (lamMat M₀ n j).d.natAbs < (lamMat M₀ n j).c.natAbs := by
    intro k hk hlt j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction m with
    | zero => simpa using hlt
    | succ m ih =>
      have h1 := ih (by omega)
      rw [← Nat.add_assoc]
      obtain ⟨hc, hd⟩ := lamMat_cd_step M₀ n (k + m)
      have hcoeff : 3 ≤ (2 * (k + m) + 1) * n := by nlinarith
      rw [hc, hd]
      have htri : (((2 * (k + m) + 1) * n : ℕ) : ℤ).natAbs * (lamMat M₀ n (k + m)).c.natAbs ≤
          ((((2 * (k + m) + 1) * n : ℕ) : ℤ) * (lamMat M₀ n (k + m)).c +
            (lamMat M₀ n (k + m)).d).natAbs + (lamMat M₀ n (k + m)).d.natAbs := by
        have := Int.natAbs_add_le
          ((((2 * (k + m) + 1) * n : ℕ) : ℤ) * (lamMat M₀ n (k + m)).c + (lamMat M₀ n (k + m)).d)
          (-(lamMat M₀ n (k + m)).d)
        simp only [add_neg_cancel_right, Int.natAbs_neg, Int.natAbs_mul] at this
        exact this
      simp only [Int.natAbs_natCast] at htri
      have h3c : 3 * (lamMat M₀ n (k + m)).c.natAbs ≤
          ((2 * (k + m) + 1) * n) * (lamMat M₀ n (k + m)).c.natAbs :=
        Nat.mul_le_mul_right _ hcoeff
      omega
  suffices hfind : ∀ B : ℕ, ∀ k, 1 ≤ k → (lamMat M₀ n k).d.natAbs ≤ B →
      ∃ j, 1 ≤ j ∧ (lamMat M₀ n j).d.natAbs < (lamMat M₀ n j).c.natAbs by
    obtain ⟨j, hj1, hjlt⟩ := hfind (lamMat M₀ n 1).d.natAbs 1 le_rfl le_rfl
    exact ⟨j, persist j hj1 hjlt⟩
  intro B
  induction B using Nat.strong_induction_on with
  | h B ih =>
    intro k hk hB
    by_cases hlt : (lamMat M₀ n k).d.natAbs < (lamMat M₀ n k).c.natAbs
    · exact ⟨k, hk, hlt⟩
    · by_cases hc0 : (lamMat M₀ n k).c = 0
      · have hd0 : (lamMat M₀ n k).d ≠ 0 := by
          intro hd0
          have hdk : (lamMat M₀ n k).det.natAbs = M₀.det.natAbs := lamMat_det_abs M₀ n k
          have : (lamMat M₀ n k).det = 0 := by simp [Mat2.det, hc0, hd0]
          rw [this] at hdk
          exact hdet (Int.natAbs_eq_zero.mp hdk.symm)
        obtain ⟨hc', hd'⟩ := lamMat_cd_step M₀ n k
        refine ⟨k + 1, by omega, ?_⟩
        rw [hc', hd', hc0]
        simp [Int.natAbs_pos.mpr hd0]
      · by_cases heq : (lamMat M₀ n k).d.natAbs = (lamMat M₀ n k).c.natAbs
        · obtain ⟨hc', hd'⟩ := lamMat_cd_step M₀ n k
          have hcoeff : 3 ≤ (2 * k + 1) * n := by nlinarith
          have hcpos : 0 < (lamMat M₀ n k).c.natAbs := Int.natAbs_pos.mpr hc0
          have htri : (((2 * k + 1) * n : ℕ) : ℤ).natAbs * (lamMat M₀ n k).c.natAbs ≤
              ((((2 * k + 1) * n : ℕ) : ℤ) * (lamMat M₀ n k).c +
                (lamMat M₀ n k).d).natAbs + (lamMat M₀ n k).d.natAbs := by
            have := Int.natAbs_add_le
              ((((2 * k + 1) * n : ℕ) : ℤ) * (lamMat M₀ n k).c + (lamMat M₀ n k).d)
              (-(lamMat M₀ n k).d)
            simp only [add_neg_cancel_right, Int.natAbs_neg, Int.natAbs_mul] at this
            exact this
          simp only [Int.natAbs_natCast] at htri
          refine ⟨k + 1, by omega, ?_⟩
          rw [hc', hd']
          nlinarith
        · have hstrict : (lamMat M₀ n k).c.natAbs < B := by omega
          obtain ⟨_, hd'⟩ := lamMat_cd_step M₀ n k
          exact ih (lamMat M₀ n k).c.natAbs hstrict (k + 1) (by omega) (by rw [hd'])

private lemma lamMat_act_eq (M₀ : Mat2) (n : ℕ) (hn : 0 < n) :
    ∀ k, (lamMat M₀ n k).act (lamT n k) = M₀.act (lamT n 0) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih, lamMat]
    have ht1 : lamT n (k + 1) ≠ 0 := (lamT_pos n hn (k + 1)).ne'
    have hS : (Mat2.S (((2 * k + 1) * n : ℕ) : ℤ)).act (lamT n (k + 1)) = lamT n k := by
      rw [Mat2.S_act _ ht1, lamT_rec n hn k]
      push_cast; rfl
    have hdenS : ((Mat2.S (((2 * k + 1) * n : ℕ) : ℤ)).c : ℝ) * lamT n (k + 1) +
        ((Mat2.S (((2 * k + 1) * n : ℕ) : ℤ)).d : ℝ) ≠ 0 := by
      simpa [Mat2.S] using ht1
    rw [Mat2.mul_act _ _ hdenS, hS]

private lemma lamT_irrational_den_ne_zero (M₀ : Mat2) (n : ℕ) (hn : 0 < n)
    (hdet : M₀.det ≠ 0) :
    ∀ k, ((lamMat M₀ n k).c : ℝ) * lamT n k + ((lamMat M₀ n k).d : ℝ) ≠ 0 := by
  obtain ⟨k₀, hk₀⟩ := lamMat_eventually_growing M₀ n hn hdet
  have hlarge : ∀ k, k₀ ≤ k →
      ((lamMat M₀ n k).c : ℝ) * lamT n k + ((lamMat M₀ n k).d : ℝ) ≠ 0 := by
    intro k hk
    have hlt := hk₀ k hk
    have hgt1 := lamT_gt_one n hn k
    have hc_pos : (0 : ℝ) < ((lamMat M₀ n k).c.natAbs : ℝ) := by
      have : 0 < (lamMat M₀ n k).c.natAbs := by omega
      exact_mod_cast this
    have hd_lt : ((lamMat M₀ n k).d.natAbs : ℝ) < ((lamMat M₀ n k).c.natAbs : ℝ) := by
      exact_mod_cast hlt
    have hc_abs : |((lamMat M₀ n k).c : ℝ)| = ((lamMat M₀ n k).c.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have hd_abs : |((lamMat M₀ n k).d : ℝ)| = ((lamMat M₀ n k).d.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    intro hzero
    have heq : ((lamMat M₀ n k).c : ℝ) * lamT n k = -((lamMat M₀ n k).d : ℝ) := by linarith
    have habs : |((lamMat M₀ n k).c : ℝ)| * lamT n k = |((lamMat M₀ n k).d : ℝ)| := by
      have := congrArg abs heq
      rw [abs_mul, abs_neg, abs_of_pos (lamT_pos n hn k)] at this
      exact this
    rw [hc_abs, hd_abs] at habs
    nlinarith
  have hback : ∀ k, ((lamMat M₀ n (k + 1)).c : ℝ) * lamT n (k + 1) +
        ((lamMat M₀ n (k + 1)).d : ℝ) ≠ 0 →
      ((lamMat M₀ n k).c : ℝ) * lamT n k + ((lamMat M₀ n k).d : ℝ) ≠ 0 := by
    intro k hnext
    obtain ⟨hc, hd⟩ := lamMat_cd_step M₀ n k
    have hrec := lamT_rec n hn k
    have ht1 : lamT n (k + 1) ≠ 0 := (lamT_pos n hn (k + 1)).ne'
    intro h0
    apply hnext
    rw [hc, hd]
    push_cast
    rw [hrec] at h0
    push_cast at h0
    have h1 := congrArg (fun z => z * lamT n (k + 1)) h0
    simp only [zero_mul] at h1
    field_simp at h1
    linarith
  intro k
  by_cases hk : k₀ ≤ k
  · exact hlarge k hk
  · obtain ⟨m, hm⟩ : ∃ m, k + m = k₀ := ⟨k₀ - k, by omega⟩
    clear hk
    induction m generalizing k with
    | zero => exact hlarge k (by omega)
    | succ m ih =>
      exact hback k (ih (k + 1) (by omega))

private lemma initial_reduction (M₀ : Mat2) (n : ℕ) (hn : 0 < n) (hdet : M₀.det ≠ 0) :
    let K := M₀.det.natAbs
    ∃ (k₀ : ℕ) (pref : List ℤ) (A D : ℕ) (B : ℤ),
      3 * K + 1 ≤ k₀ ∧
      (∀ d ∈ pref.tail, 1 ≤ d) ∧
      0 < A ∧ 0 < D ∧ A * D = K ∧
      |B| ≤ 2 * (K : ℤ) ∧
      M₀.act (lamT n 0) =
        (Mat2.listProd pref).act (((A : ℝ) * lamT n k₀ + (B : ℝ)) / (D : ℝ)) := by
  intro K
  have hKpos : 0 < K := Int.natAbs_pos.mpr hdet
  obtain ⟨k₁, hk₁⟩ := lamMat_eventually_growing M₀ n hn hdet
  let k₀ := max k₁ (3 * K + 1)
  have hk₀_1 : k₁ ≤ k₀ := le_max_left _ _
  have hk₀_2 : 3 * K + 1 ≤ k₀ := le_max_right _ _
  let Mk := lamMat M₀ n k₀
  have hlt : Mk.d.natAbs < Mk.c.natAbs := hk₁ k₀ hk₀_1
  have hc_ne : Mk.c ≠ 0 := by
    intro h; rw [h] at hlt; simp at hlt
  let sgn : ℤ := if 0 < Mk.c then 1 else -1
  let M : Mat2 := ⟨sgn * Mk.a, sgn * Mk.b, sgn * Mk.c, sgn * Mk.d⟩
  have hMc_pos : 0 < M.c := by
    dsimp [M, sgn]; split_ifs <;> omega
  have hMd_lt : M.d.natAbs < M.c.natAbs := by
    dsimp [M, sgn]; split_ifs <;> simpa [Int.natAbs_neg] using hlt
  have hMdet_abs : M.det.natAbs = K := by
    have h1 : M.det = Mk.det := by
      dsimp [M, Mat2.det, sgn]; split_ifs <;> ring
    rw [h1]
    exact lamMat_det_abs M₀ n k₀
  have hM_act : M.act (lamT n k₀) = Mk.act (lamT n k₀) := by
    dsimp [M, Mat2.act, sgn]
    split_ifs
    · simp
    · simp only [Int.cast_neg, neg_mul, one_mul]
      rw [show -((Mk.a : ℝ) * lamT n k₀) + -(Mk.b : ℝ) =
            -((Mk.a : ℝ) * lamT n k₀ + (Mk.b : ℝ)) by ring,
          show -((Mk.c : ℝ) * lamT n k₀) + -(Mk.d : ℝ) =
            -((Mk.c : ℝ) * lamT n k₀ + (Mk.d : ℝ)) by ring,
          neg_div_neg_eq]
  let A : ℕ := Int.gcd M.a M.c
  have hApos : 0 < A := by
    have : 0 < M.c.natAbs := Int.natAbs_pos.mpr hMc_pos.ne'
    exact Nat.gcd_pos_of_pos_right _ this
  have hA_dvd_a : (A : ℤ) ∣ M.a := Int.gcd_dvd_left M.a M.c
  have hA_dvd_c : (A : ℤ) ∣ M.c := Int.gcd_dvd_right M.a M.c
  let P : ℤ := M.a / (A : ℤ)
  let Q : ℕ := M.c.natAbs / A
  have hQpos : 0 < Q := by
    have h1 : A ∣ M.c.natAbs := Int.natAbs_dvd_natAbs.mpr hA_dvd_c
    have h2 : 0 < M.c.natAbs := Int.natAbs_pos.mpr hMc_pos.ne'
    exact Nat.div_pos (Nat.le_of_dvd h2 h1) hApos
  have hMa : M.a = (A : ℤ) * P := (Int.mul_ediv_cancel' hA_dvd_a).symm
  have hMc : M.c = (A : ℤ) * (Q : ℤ) := by
    have h1 : M.c = (M.c.natAbs : ℤ) := (Int.natAbs_of_nonneg hMc_pos.le).symm
    have h2 : A * Q = M.c.natAbs := Nat.mul_div_cancel' (Int.natAbs_dvd_natAbs.mpr hA_dvd_c)
    rw [h1]; exact_mod_cast h2.symm
  have hcop : Int.gcd P (Q : ℤ) = 1 := by
    have h1 : Int.gcd M.a M.c = A * Int.gcd P (Q : ℤ) := by
      rw [hMa, hMc]
      simp [Int.gcd_def, Int.natAbs_mul, Nat.gcd_mul_left]
    have h2 : A = A * Int.gcd P (Q : ℤ) := h1
    exact Nat.eq_of_mul_eq_mul_left hApos (by omega)
  have hA_dvd_K : A ∣ K := by
    rw [← hMdet_abs]
    have : (A : ℤ) ∣ M.det := by
      unfold Mat2.det
      exact dvd_sub (dvd_mul_of_dvd_left hA_dvd_a _) (dvd_mul_of_dvd_right hA_dvd_c _)
    exact Int.natAbs_dvd_natAbs.mpr this
  let D : ℕ := K / A
  have hAD : A * D = K := Nat.mul_div_cancel' hA_dvd_K
  have hDpos : 0 < D := by
    by_contra h; push Not at h
    have hD0 : D = 0 := Nat.eq_zero_of_le_zero h
    rw [hD0, mul_zero] at hAD; omega
  let wantOdd : Bool := decide (M.det < 0)
  let pref := parityCF P Q wantOdd
  obtain ⟨_, hpref_tail, hVa, hVc, hVd0, hVdle, hVdet⟩ := parityCF_spec P Q hQpos hcop wantOdd
  set V := Mat2.listProd pref
  have hMdet_sign : M.det = (if wantOdd then -1 else 1) * (K : ℤ) := by
    dsimp [wantOdd]
    have hK_eq : (K : ℤ) = |M.det| := by
      rw [← hMdet_abs]; exact Int.natCast_natAbs M.det
    rw [hK_eq]
    by_cases hneg : M.det < 0
    · simp [hneg, abs_of_neg hneg]
    · simp [hneg, abs_of_nonneg (not_lt.mp hneg)]
  have hQ_dvd : (Q : ℤ) ∣ M.d - (D : ℤ) * V.d := by
    have h1 : (A : ℤ) * (P * M.d - (Q : ℤ) * M.b) = M.det := by
      unfold Mat2.det; rw [hMa, hMc]; ring
    have h2 : P * M.d - (Q : ℤ) * M.b = (if wantOdd then -1 else 1) * (D : ℤ) := by
      have hK' : (K : ℤ) = (A : ℤ) * (D : ℤ) := by exact_mod_cast hAD.symm
      rw [hMdet_sign, hK'] at h1
      have hA0 : (A : ℤ) ≠ 0 := by omega
      exact mul_left_cancel₀ hA0 (by linear_combination h1)
    have h3 : P * V.d - (Q : ℤ) * V.b = (if wantOdd then -1 else 1) := by
      rw [← hVdet, Mat2.det, hVa, hVc]; ring
    have h4 : P * (M.d - (D : ℤ) * V.d) = (Q : ℤ) * (M.b - (D : ℤ) * V.b) := by
      linear_combination h2 - (D : ℤ) * h3
    have hQdvdP : (Q : ℤ) ∣ P * (M.d - (D : ℤ) * V.d) := ⟨M.b - (D : ℤ) * V.b, h4⟩
    have hcop_sym : IsCoprime (Q : ℤ) P := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hcop
    exact hcop_sym.dvd_of_dvd_mul_left hQdvdP
  let B : ℤ := (M.d - (D : ℤ) * V.d) / (Q : ℤ)
  have hB_eq : M.d = B * (Q : ℤ) + (D : ℤ) * V.d := by
    have h1 : (Q : ℤ) * B = M.d - (D : ℤ) * V.d := Int.mul_ediv_cancel' hQ_dvd
    linarith
  have hMb_eq : M.b = B * P + (D : ℤ) * V.b := by
    have h1 : (A : ℤ) * (P * M.d - (Q : ℤ) * M.b) = M.det := by
      unfold Mat2.det; rw [hMa, hMc]; ring
    have h2 : P * M.d - (Q : ℤ) * M.b = (if wantOdd then -1 else 1) * (D : ℤ) := by
      have hK' : (K : ℤ) = (A : ℤ) * (D : ℤ) := by exact_mod_cast hAD.symm
      rw [hMdet_sign, hK'] at h1
      exact mul_left_cancel₀ (by omega : (A : ℤ) ≠ 0) (by linear_combination h1)
    have h3 : P * V.d - (Q : ℤ) * V.b = (if wantOdd then -1 else 1) := by
      rw [← hVdet, Mat2.det, hVa, hVc]; ring
    have h4 : (Q : ℤ) * M.b = (Q : ℤ) * (B * P + (D : ℤ) * V.b) := by
      linear_combination -h2 + (D : ℤ) * h3 + P * hB_eq
    exact mul_left_cancel₀ (by omega : (Q : ℤ) ≠ 0) h4
  have hMat_eq : M = V.mul ⟨(A : ℤ), B, 0, (D : ℤ)⟩ := by
    apply Mat2.ext
    · simp only [Mat2.mul, mul_zero, add_zero, hVa]; linarith
    · simp only [Mat2.mul, hVa]; linarith
    · simp only [Mat2.mul, mul_zero, add_zero, hVc]; linarith
    · simp only [Mat2.mul, hVc]; linarith
  have hB_bound : |B| ≤ 2 * (K : ℤ) := by
    have h1 : |B| * (Q : ℤ) = |B * (Q : ℤ)| := by
      rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < (Q : ℤ))]
    have h2 : |M.d| ≤ (A : ℤ) * (Q : ℤ) := by
      have h3 : (M.d.natAbs : ℤ) ≤ (M.c.natAbs : ℤ) := by exact_mod_cast hMd_lt.le
      rw [Int.natCast_natAbs, Int.natCast_natAbs] at h3
      rw [hMc, abs_of_pos (by positivity : (0 : ℤ) < (A : ℤ) * (Q : ℤ))] at h3
      exact h3
    have h3 : |(D : ℤ) * V.d| ≤ (D : ℤ) * (Q : ℤ) := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hVdle (by omega)
    have h4 : |B * (Q : ℤ)| ≤ |M.d| + |(D : ℤ) * V.d| := by
      have : B * (Q : ℤ) = M.d - (D : ℤ) * V.d := by linarith
      rw [this]
      exact abs_sub M.d ((D : ℤ) * V.d)
    have h5 : |B| * (Q : ℤ) ≤ ((A : ℤ) + (D : ℤ)) * (Q : ℤ) := by linarith
    have h6 : |B| ≤ (A : ℤ) + (D : ℤ) := le_of_mul_le_mul_right h5 (by omega)
    have hAK : A ≤ K := Nat.le_of_dvd hKpos hA_dvd_K
    have hDK : D ≤ K := Nat.div_le_self K A
    omega
  refine ⟨k₀, pref, A, D, B, hk₀_2, hpref_tail, hApos, hDpos, hAD, hB_bound, ?_⟩
  rw [← lamMat_act_eq M₀ n hn k₀, ← hM_act, hMat_eq]
  have hD_ne : ((0 : ℤ) : ℝ) * lamT n k₀ + ((D : ℤ) : ℝ) ≠ 0 := by
    simp only [Int.cast_zero, zero_mul, zero_add]
    exact_mod_cast hDpos.ne'
  rw [Mat2.mul_act V ⟨(A : ℤ), B, 0, (D : ℤ)⟩ hD_ne]
  congr 1
  simp [Mat2.act]

/-! ## 5. Deterministic finite-state transition for `(A * t_k + B) / D` -/

private structure State (K : ℕ) where
  A : ℕ
  B : ℤ
  D : ℕ
  m : Fin K
  deriving DecidableEq

private def nextDigitData (n K : ℕ) (A D : ℕ) (B : ℤ) (k : ℕ) :
    ℤ × List ℤ × ℕ × ℤ × ℕ :=
  let c : ℤ := (((2 * k + 1) * n : ℕ) : ℤ)
  let num : ℤ := (A : ℤ) * c + B
  let q : ℤ := num / (D : ℤ)
  let r : ℕ := (num % (D : ℤ)).toNat
  let g : ℕ := Nat.gcd D r
  let Q₁ : ℕ := D / g
  let R₁ : ℕ := r / g
  let tl : List ℤ := evenTail Q₁ R₁
  let Q'₁ : ℤ := (Mat2.listProd tl).b
  (q, tl, g, -((A : ℤ) * Q'₁), K / g)

private lemma nextDigitData_step (n K : ℕ) (hn : 0 < n) (hK : 0 < K)
    (A D : ℕ) (B : ℤ) (k : ℕ)
    (hA : 0 < A) (hD : 0 < D) (hAD : A * D = K)
    (hk : 3 * K + 1 ≤ k) :
    let res := nextDigitData n K A D B k
    let q := res.1
    let tl := res.2.1
    let A' := res.2.2.1
    let B' := res.2.2.2.1
    let D' := res.2.2.2.2
    tl.length % 2 = 0 ∧
    (∀ d ∈ tl, 1 ≤ d) ∧
    0 < A' ∧ 0 < D' ∧ A' * D' = K ∧
    -(D' : ℤ) < B' ∧ B' ≤ 0 ∧
    1 < ((A' : ℝ) * lamT n (k + 1) + (B' : ℝ)) / (D' : ℝ) ∧
    ((A : ℝ) * lamT n k + (B : ℝ)) / (D : ℝ) =
      (Mat2.listProd (q :: tl)).act (((A' : ℝ) * lamT n (k + 1) + (B' : ℝ)) / (D' : ℝ)) := by
  dsimp only [nextDigitData]
  set c : ℤ := (((2 * k + 1) * n : ℕ) : ℤ)
  set num : ℤ := (A : ℤ) * c + B
  set q : ℤ := num / (D : ℤ)
  set r : ℕ := (num % (D : ℤ)).toNat
  set g : ℕ := Nat.gcd D r
  set Q₁ : ℕ := D / g
  set R₁ : ℕ := r / g
  set tl : List ℤ := evenTail Q₁ R₁
  set W : Mat2 := Mat2.listProd tl
  have hr_nn : 0 ≤ num % (D : ℤ) := Int.emod_nonneg num (by omega)
  have hr_lt : num % (D : ℤ) < (D : ℤ) := Int.emod_lt_of_pos num (by omega)
  have hr_cast : (r : ℤ) = num % (D : ℤ) := Int.toNat_of_nonneg hr_nn
  have hnum_eq : num = q * (D : ℤ) + (r : ℤ) := by
    have := Int.emod_add_mul_ediv num (D : ℤ)
    rw [← hr_cast] at this; linarith
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left r hD
  have hg_dvd_D : g ∣ D := Nat.gcd_dvd_left D r
  have hg_dvd_r : g ∣ r := Nat.gcd_dvd_right D r
  have hg_dvd_K : g ∣ K := dvd_trans hg_dvd_D (by rw [← hAD]; exact dvd_mul_left D A)
  have hQ₁_pos : 0 < Q₁ := Nat.div_pos (Nat.le_of_dvd hD hg_dvd_D) hg_pos
  have hgQ₁ : g * Q₁ = D := Nat.mul_div_cancel' hg_dvd_D
  have hgR₁ : g * R₁ = r := Nat.mul_div_cancel' hg_dvd_r
  have hR₁_lt : R₁ < Q₁ := by
    have : g * R₁ < g * Q₁ := by rw [hgR₁, hgQ₁]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hcop : Nat.Coprime R₁ Q₁ := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
  obtain ⟨htl_even, htl_pos, hWa, hWc, hWb0, hWblt, hWdet⟩ := evenTail_spec Q₁ R₁ hQ₁_pos hR₁_lt hcop
  set D' : ℕ := K / g
  have hgD' : g * D' = K := Nat.mul_div_cancel' hg_dvd_K
  have hD'_pos : 0 < D' := by
    by_contra h; push Not at h
    have hD'0 : D' = 0 := Nat.eq_zero_of_le_zero h
    rw [hD'0, mul_zero] at hgD'; omega
  have hD'_eq : D' = A * Q₁ := by
    have : g * D' = g * (A * Q₁) := by
      calc g * D' = K := hgD'
        _ = A * D := hAD.symm
        _ = A * (g * Q₁) := by rw [hgQ₁]
        _ = g * (A * Q₁) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos this
  set B' : ℤ := -((A : ℤ) * W.b)
  have hB'_le : B' ≤ 0 := by dsimp [B']; nlinarith
  have hB'_gt : -(D' : ℤ) < B' := by
    dsimp [B']; rw [hD'_eq]; push_cast; nlinarith
  have ht_ge : (((2 * (k + 1) + 1) * n : ℕ) : ℝ) ≤ lamT n (k + 1) := lamT_ge n hn (k + 1)
  have hD'_le_K : D' ≤ K := Nat.div_le_self K g
  have hy'_gt1 : 1 < ((g : ℝ) * lamT n (k + 1) + (B' : ℝ)) / (D' : ℝ) := by
    rw [one_lt_div (by positivity : (0 : ℝ) < (D' : ℝ))]
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    have hD'K : (D' : ℝ) ≤ (K : ℝ) := by exact_mod_cast hD'_le_K
    have hB'gt' : -((D' : ℝ)) < (B' : ℝ) := by exact_mod_cast hB'_gt
    have ht_big : 2 * (K : ℝ) < lamT n (k + 1) := by
      have : 2 * K < (2 * (k + 1) + 1) * n := by nlinarith
      have : (2 * (K : ℝ)) < (((2 * (k + 1) + 1) * n : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    nlinarith
  refine ⟨htl_even, htl_pos, hg_pos, hD'_pos, hgD', hB'_gt, hB'_le, hy'_gt1, ?_⟩
  set V : Mat2 := Mat2.listProd (q :: tl)
  have hV_eq : V = (Mat2.S q).mul W := rfl
  have hmat : V.mul ⟨(g : ℤ), B', 0, (D' : ℤ)⟩ = ⟨num, (A : ℤ), (D : ℤ), 0⟩ := by
    rw [hV_eq, Mat2.mul_assoc]
    have hWmul : W.mul ⟨(g : ℤ), B', 0, (D' : ℤ)⟩ =
        ⟨(D : ℤ), 0, (r : ℤ), (A : ℤ)⟩ := by
      apply Mat2.ext
      · simp only [Mat2.mul, mul_zero, add_zero]
        rw [hWa]; exact_mod_cast (mul_comm Q₁ g ▸ hgQ₁)
      · simp only [Mat2.mul, B']
        rw [hWa, hD'_eq]; push_cast; ring
      · simp only [Mat2.mul, mul_zero, add_zero]
        rw [hWc]; exact_mod_cast (mul_comm R₁ g ▸ hgR₁)
      · simp only [Mat2.mul, B']
        have hdet1 : (Q₁ : ℤ) * W.d - W.b * (R₁ : ℤ) = 1 := by
          rw [← hWa, ← hWc]; exact hWdet
        rw [hWc, hD'_eq]; push_cast
        linear_combination (A : ℤ) * hdet1
    rw [hWmul]
    apply Mat2.ext
    · simp only [Mat2.S, Mat2.mul, one_mul]; linarith
    · simp [Mat2.S, Mat2.mul]
    · simp [Mat2.S, Mat2.mul]
    · simp [Mat2.S, Mat2.mul]
  have hden_U : ((0 : ℤ) : ℝ) * lamT n (k + 1) + ((D' : ℤ) : ℝ) ≠ 0 := by
    simp only [Int.cast_zero, zero_mul, zero_add]
    exact_mod_cast hD'_pos.ne'
  have hact1 : (V.mul ⟨(g : ℤ), B', 0, (D' : ℤ)⟩).act (lamT n (k + 1)) =
      V.act (((g : ℝ) * lamT n (k + 1) + (B' : ℝ)) / (D' : ℝ)) := by
    rw [Mat2.mul_act V _ hden_U]
    congr 1
    simp [Mat2.act]
  rw [← hact1, hmat]
  rw [lamT_rec n hn k]
  simp only [Mat2.act, Int.cast_zero, add_zero]
  have ht1 : lamT n (k + 1) ≠ 0 := (lamT_pos n hn (k + 1)).ne'
  have hD_ne : (D : ℝ) ≠ 0 := by positivity
  have hnum' : (num : ℝ) = (A : ℝ) * (((2 * k + 1) * n : ℕ) : ℝ) + (B : ℝ) := by
    dsimp [num, c]; push_cast; ring
  rw [hnum']
  push_cast
  field_simp
  ring

private lemma nextDigitData_mod_eq (n K : ℕ) (_hK : 0 < K)
    (A D : ℕ) (B : ℤ) (k₁ k₂ : ℕ) (_hD : 0 < D) (hAD : A * D = K)
    (hmod : k₁ % K = k₂ % K) :
    (nextDigitData n K A D B k₁).2 = (nextDigitData n K A D B k₂).2 := by
  dsimp only [nextDigitData]
  have hD_dvd_K : (D : ℤ) ∣ (K : ℤ) := by
    refine ⟨(A : ℤ), ?_⟩
    exact_mod_cast (mul_comm A D ▸ hAD.symm)
  have hk_mod : ((k₁ : ℤ) - (k₂ : ℤ)) % (D : ℤ) = 0 := by
    have hK_dvd : (K : ℤ) ∣ (k₁ : ℤ) - (k₂ : ℤ) := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]
      have : (k₁ : ℤ) % (K : ℤ) = (k₂ : ℤ) % (K : ℤ) := by exact_mod_cast hmod
      rw [this, sub_self, Int.zero_emod]
    exact Int.emod_eq_zero_of_dvd (dvd_trans hD_dvd_K hK_dvd)
  have hrem : ((A : ℤ) * (((2 * k₁ + 1) * n : ℕ) : ℤ) + B) % (D : ℤ) =
      ((A : ℤ) * (((2 * k₂ + 1) * n : ℕ) : ℤ) + B) % (D : ℤ) := by
    have hdiff : ((A : ℤ) * (((2 * k₁ + 1) * n : ℕ) : ℤ) + B) -
        ((A : ℤ) * (((2 * k₂ + 1) * n : ℕ) : ℤ) + B) =
        (A : ℤ) * (2 * (n : ℤ)) * ((k₁ : ℤ) - (k₂ : ℤ)) := by push_cast; ring
    have hdvd : (D : ℤ) ∣ ((A : ℤ) * (((2 * k₁ + 1) * n : ℕ) : ℤ) + B) -
        ((A : ℤ) * (((2 * k₂ + 1) * n : ℕ) : ℤ) + B) := by
      rw [hdiff]
      exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hk_mod) _
    exact Int.ModEq.eq (Int.modEq_iff_dvd.mpr hdvd).symm
  simp only [hrem]

private lemma nextDigitData_q_shift (n K : ℕ) (A D : ℕ) (B : ℤ) (k b T : ℕ)
    (hD : 0 < D) (hDT : D ∣ T) :
    (nextDigitData n K A D B (k + b * T)).1 =
      (nextDigitData n K A D B k).1 + (b : ℤ) * ((2 * n * (T / D) * A : ℕ) : ℤ) := by
  dsimp only [nextDigitData]
  set qT : ℕ := T / D
  have hT_eq : (T : ℤ) = (D : ℤ) * (qT : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hDT).symm
  have hnum : (A : ℤ) * (((2 * (k + b * T) + 1) * n : ℕ) : ℤ) + B =
      ((A : ℤ) * (((2 * k + 1) * n : ℕ) : ℤ) + B) +
      (D : ℤ) * ((b : ℤ) * ((2 * n * qT * A : ℕ) : ℤ)) := by
    push_cast
    linear_combination 2 * (A : ℤ) * (b : ℤ) * (n : ℤ) * hT_eq
  rw [hnum, Int.add_mul_ediv_left _ _ (by omega : (D : ℤ) ≠ 0)]

/-! ## 6. Assembling the periodic orbit and proving `ExponentialTransforms` -/

private def stateStep (n K : ℕ) (hK : 0 < K) (s : State K) : State K :=
  let res := nextDigitData n K s.A s.D s.B s.m.val
  ⟨res.2.2.1, res.2.2.2.1, res.2.2.2.2, ⟨(s.m.val + 1) % K, Nat.mod_lt _ hK⟩⟩

private lemma stateStep_eq_at_k (n K : ℕ) (hK : 0 < K) (s : State K) (k : ℕ)
    (hD : 0 < s.D) (hAD : s.A * s.D = K) (hm : s.m.val = k % K) :
    let res := nextDigitData n K s.A s.D s.B k
    stateStep n K hK s = ⟨res.2.2.1, res.2.2.2.1, res.2.2.2.2, ⟨(k + 1) % K, Nat.mod_lt _ hK⟩⟩ := by
  dsimp only [stateStep]
  have hmod : s.m.val % K = k % K := by rw [hm, Nat.mod_mod]
  have h2 := nextDigitData_mod_eq n K hK s.A s.D s.B s.m.val k hD hAD hmod
  have hm1 : (s.m.val + 1) % K = (k + 1) % K := by
    rw [hm, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  simp only [h2, hm1]

private lemma orbit_eventually_periodic (n K : ℕ) (hn : 0 < n) (hK : 0 < K)
    (k₁ : ℕ) (hk₁ : 3 * K + 1 ≤ k₁)
    (A₁ D₁ : ℕ) (B₁ : ℤ) (hA₁ : 0 < A₁) (hD₁ : 0 < D₁) (hAD₁ : A₁ * D₁ = K)
    (hB₁_gt : -(D₁ : ℤ) < B₁) (hB₁_le : B₁ ≤ 0) :
    let st : ℕ → State K := fun j => (stateStep n K hK)^[j] ⟨A₁, B₁, D₁, ⟨k₁ % K, Nat.mod_lt _ hK⟩⟩
    (∀ j, 0 < (st j).A ∧ 0 < (st j).D ∧ (st j).A * (st j).D = K ∧
      -((st j).D : ℤ) < (st j).B ∧ (st j).B ≤ 0 ∧ (st j).m.val = (k₁ + j) % K) ∧
    ∃ J₀ T : ℕ, 0 < T ∧ K ∣ T ∧ ∀ j, st (J₀ + j + T) = st (J₀ + j) := by
  intro st
  have hinv : ∀ j, 0 < (st j).A ∧ 0 < (st j).D ∧ (st j).A * (st j).D = K ∧
      -((st j).D : ℤ) < (st j).B ∧ (st j).B ≤ 0 ∧ (st j).m.val = (k₁ + j) % K := by
    intro j
    induction j with
    | zero => exact ⟨hA₁, hD₁, hAD₁, hB₁_gt, hB₁_le, rfl⟩
    | succ j ih =>
      obtain ⟨hA, hD, hAD, _, _, hm⟩ := ih
      have hst_succ : st (j + 1) = stateStep n K hK (st j) :=
        Function.iterate_succ_apply' (stateStep n K hK) j _
      rw [hst_succ, stateStep_eq_at_k n K hK (st j) (k₁ + j) hD hAD hm]
      obtain ⟨_, _, hA', hD', hAD', hB'gt, hB'le, _, _⟩ :=
        nextDigitData_step n K hn hK (st j).A (st j).D (st j).B (k₁ + j) hA hD hAD (by omega)
      exact ⟨hA', hD', hAD', hB'gt, hB'le, by rw [Nat.add_assoc]⟩
  refine ⟨hinv, ?_⟩
  let enc : ℕ → Fin (K + 1) × Fin (K + 1) × Fin (K + 1) × Fin K := fun j =>
    have hj := hinv j
    have hAK : (st j).A ≤ K := calc
      (st j).A ≤ (st j).A * (st j).D := Nat.le_mul_of_pos_right _ hj.2.1
      _ = K := hj.2.2.1
    have hDK : (st j).D ≤ K := calc
      (st j).D ≤ (st j).A * (st j).D := Nat.le_mul_of_pos_left _ hj.1
      _ = K := hj.2.2.1
    have hBK : (-(st j).B).toNat ≤ K := by omega
    (⟨(st j).A, by omega⟩, ⟨(-(st j).B).toNat, by omega⟩, ⟨(st j).D, by omega⟩, (st j).m)
  obtain ⟨j₁, j₂, hne, henc⟩ := Finite.exists_ne_map_eq_of_infinite enc
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact this j₂ j₁ hne.symm henc.symm (by omega)
  have hst_eq : st j₁ = st j₂ := by
    have h1 := congrArg Prod.fst henc
    have h2 := congrArg (fun p => p.2.1) henc
    have h3 := congrArg (fun p => p.2.2.1) henc
    have h4 : (st j₁).m = (st j₂).m := congrArg (fun p => p.2.2.2) henc
    have hAeq : (st j₁).A = (st j₂).A := congrArg Fin.val h1
    have hBeq_nat : (-(st j₁).B).toNat = (-(st j₂).B).toNat := congrArg Fin.val h2
    have hBeq : (st j₁).B = (st j₂).B := by
      have hb1 := (hinv j₁).2.2.2.2.1
      have hb2 := (hinv j₂).2.2.2.2.1
      omega
    have hDeq : (st j₁).D = (st j₂).D := congrArg Fin.val h3
    cases hs1 : st j₁; cases hs2 : st j₂
    simp only [hs1, hs2] at hAeq hBeq hDeq h4
    subst hAeq hBeq hDeq h4
    rfl
  let T := j₂ - j₁
  have hTpos : 0 < T := by omega
  have hKT : K ∣ T := by
    have hm1 := (hinv j₁).2.2.2.2.2
    have hm2 := (hinv j₂).2.2.2.2.2
    rw [hst_eq] at hm1
    have hmod : (k₁ + j₁) % K = (k₁ + j₂) % K := by rw [← hm1, hm2]
    have hK_int : (K : ℤ) ∣ ((k₁ + j₂ : ℕ) : ℤ) - ((k₁ + j₁ : ℕ) : ℤ) := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]
      have : ((k₁ + j₁ : ℕ) : ℤ) % (K : ℤ) = ((k₁ + j₂ : ℕ) : ℤ) % (K : ℤ) := by
        exact_mod_cast hmod
      rw [← this, sub_self, Int.zero_emod]
    have hsub : ((k₁ + j₂ : ℕ) : ℤ) - ((k₁ + j₁ : ℕ) : ℤ) = (T : ℤ) := by
      dsimp [T]; omega
    rw [hsub] at hK_int
    exact_mod_cast hK_int
  refine ⟨j₁, T, hTpos, hKT, ?_⟩
  intro j
  induction j with
  | zero =>
    simp only [Nat.add_zero, show j₁ + T = j₂ by omega]
    exact hst_eq.symm
  | succ t ih =>
    have h1 : j₁ + (t + 1) + T = (j₁ + t + T) + 1 := by omega
    have h2 : j₁ + (t + 1) = (j₁ + t) + 1 := by omega
    rw [h1, h2]
    change (stateStep n K hK)^[(j₁ + t + T) + 1] _ = (stateStep n K hK)^[(j₁ + t) + 1] _
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg (stateStep n K hK) ih

private def blockSum (L : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => blockSum L s + L s

private lemma blockSum_mono (L : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    blockSum L a ≤ blockSum L b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, blockSum]
    omega

private lemma blockSum_strictMono (L : ℕ → ℕ) (hL : ∀ s, 0 < L s) {a b : ℕ} (h : a < b) :
    blockSum L a < blockSum L b := by
  have h1 : blockSum L a < blockSum L (a + 1) := by
    rw [blockSum]; have := hL a; omega
  exact lt_of_lt_of_le h1 (blockSum_mono L h)

private lemma exists_unique_block (L : ℕ → ℕ) (_hL : ∀ s, 0 < L s) (T i : ℕ)
    (hi : i < blockSum L T) :
    ∃ s < T, blockSum L s ≤ i ∧ i < blockSum L (s + 1) := by
  induction T with
  | zero => simp [blockSum] at hi
  | succ T ih =>
    by_cases h : i < blockSum L T
    · obtain ⟨s, hs, h1, h2⟩ := ih h
      exact ⟨s, by omega, h1, h2⟩
    · exact ⟨T, by omega, by omega, hi⟩

private lemma block_index_unique (L : ℕ → ℕ) (_hL : ∀ s, 0 < L s)
    {s₁ s₂ i : ℕ}
    (h1 : blockSum L s₁ ≤ i) (h2 : i < blockSum L (s₁ + 1))
    (h3 : blockSum L s₂ ≤ i) (h4 : i < blockSum L (s₂ + 1)) :
    s₁ = s₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := blockSum_mono L (show s₁ + 1 ≤ s₂ by omega)
    omega
  · have := blockSum_mono L (show s₂ + 1 ≤ s₁ by omega)
    omega

private lemma exponential_transforms_proof : ExponentialTransforms := by
  intro n hn a b c d hdet
  let M₀ : Mat2 := ⟨a + b, a - b, c + d, c - d⟩
  have hM₀_det : M₀.det ≠ 0 := by
    have : M₀.det = -2 * (a * d - b * c) := by dsimp [M₀, Mat2.det]; ring
    rw [this]; intro h; apply hdet; linarith
  have hx_eq : mobiusTransform a b c d (Real.exp (2 / (n : ℝ))) = M₀.act (lamT n 0) := by
    unfold mobiusTransform
    rw [exp_eq_lamT_zero n hn]
    have ht0 : lamT n 0 - 1 ≠ 0 := by linarith [lamT_gt_one n hn 0]
    simp only [M₀, Mat2.act, Int.cast_add, Int.cast_sub]
    field_simp
    ring
  rw [hx_eq]
  let K := M₀.det.natAbs
  have hK : 0 < K := Int.natAbs_pos.mpr hM₀_det
  obtain ⟨k₀, pref, A₀, D₀, B₀, hk₀, hpref_tail, hA₀, hD₀, hAD₀, hB₀, hinit⟩ :=
    initial_reduction M₀ n hn hM₀_det
  let res0 := nextDigitData n K A₀ D₀ B₀ k₀
  let q₀ := res0.1
  let tl₀ := res0.2.1
  let A₁ := res0.2.2.1
  let B₁ := res0.2.2.2.1
  let D₁ := res0.2.2.2.2
  obtain ⟨_, htl₀_pos, hA₁, hD₁, hAD₁, hB₁_gt, hB₁_le, hy₁_gt1, hstep0⟩ :=
    nextDigitData_step n K hn hK A₀ D₀ B₀ k₀ hA₀ hD₀ hAD₀ hk₀
  let k₁ := k₀ + 1
  let st : ℕ → State K := fun j =>
    (stateStep n K hK)^[j] ⟨A₁, B₁, D₁, ⟨k₁ % K, Nat.mod_lt _ hK⟩⟩
  obtain ⟨hinv, J₀, T, hTpos, hKT, hper⟩ :=
    orbit_eventually_periodic n K hn hK k₁ (by omega) A₁ D₁ B₁ hA₁ hD₁ hAD₁ hB₁_gt hB₁_le
  let y : ℕ → ℝ := fun j =>
    (((st j).A : ℝ) * lamT n (k₁ + j) + ((st j).B : ℝ)) / ((st j).D : ℝ)
  let qAt : ℕ → ℤ := fun j => (nextDigitData n K (st j).A (st j).D (st j).B (k₁ + j)).1
  let tlAt : ℕ → List ℤ := fun j => (nextDigitData n K (st j).A (st j).D (st j).B (k₁ + j)).2.1
  let lenAt : ℕ → ℕ := fun j => 1 + (tlAt j).length
  have hstep_all : ∀ j,
      (tlAt j).length % 2 = 0 ∧
      (∀ d ∈ tlAt j, 1 ≤ d) ∧
      1 < y (j + 1) ∧
      y j = (Mat2.listProd (qAt j :: tlAt j)).act (y (j + 1)) := by
    intro j
    obtain ⟨hA, hD, hAD, _, _, hm⟩ := hinv j
    obtain ⟨hev, hpos, _, _, _, _, _, hy_next, hact⟩ :=
      nextDigitData_step n K hn hK (st j).A (st j).D (st j).B (k₁ + j) hA hD hAD (by omega)
    have hst_succ : st (j + 1) =
        ⟨(nextDigitData n K (st j).A (st j).D (st j).B (k₁ + j)).2.2.1,
         (nextDigitData n K (st j).A (st j).D (st j).B (k₁ + j)).2.2.2.1,
         (nextDigitData n K (st j).A (st j).D (st j).B (k₁ + j)).2.2.2.2,
         ⟨(k₁ + j + 1) % K, Nat.mod_lt _ hK⟩⟩ := by
      have h1 : st (j + 1) = stateStep n K hK (st j) :=
        Function.iterate_succ_apply' (stateStep n K hK) j _
      rw [h1, stateStep_eq_at_k n K hK (st j) (k₁ + j) hD hAD hm]
    have hy_eq : y (j + 1) =
        (((nextDigitData n K (st j).A (st j).D (st j).B (k₁ + j)).2.2.1 : ℝ) *
          lamT n (k₁ + j + 1) +
         ((nextDigitData n K (st j).A (st j).D (st j).B (k₁ + j)).2.2.2.1 : ℝ)) /
        ((nextDigitData n K (st j).A (st j).D (st j).B (k₁ + j)).2.2.2.2 : ℝ) := by
      dsimp only [y]
      rw [hst_succ, show k₁ + (j + 1) = k₁ + j + 1 by omega]
    rw [hy_eq]
    exact ⟨hev, hpos, hy_next, hact⟩
  let pref0_len : ℕ := pref.length + (1 + tl₀.length)
  have hstream_y0 : ∀ t,
      IntFractPair.stream (M₀.act (lamT n 0)) (pref0_len + t) = IntFractPair.stream (y 0) t := by
    intro t
    have hy0_gt1 : 1 < ((A₀ : ℝ) * lamT n k₀ + (B₀ : ℝ)) / (D₀ : ℝ) := by
      rw [hstep0]
      have hpos : ∀ d ∈ (q₀ :: tl₀), 1 ≤ d := by
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd'
        · dsimp [q₀, res0, nextDigitData]
          have hD₀K : D₀ ≤ K := calc
            D₀ ≤ A₀ * D₀ := Nat.le_mul_of_pos_left _ hA₀
            _ = K := hAD₀
          have hc0 : 6 * K + 3 ≤ (2 * k₀ + 1) * n := by
            have h2k : 6 * K + 3 ≤ 2 * k₀ + 1 := by omega
            calc 6 * K + 3 ≤ 2 * k₀ + 1 := h2k
              _ ≤ (2 * k₀ + 1) * n := Nat.le_mul_of_pos_right _ hn
          have hB_ge : -(2 * (K : ℤ)) ≤ B₀ := (abs_le.mp hB₀).1
          have h1 : (D₀ : ℤ) ≤ (A₀ : ℤ) * (((2 * k₀ + 1) * n : ℕ) : ℤ) + B₀ := by
            have hA1 : (1 : ℤ) ≤ (A₀ : ℤ) := by exact_mod_cast hA₀
            have hc0' : 6 * (K : ℤ) + 3 ≤ (((2 * k₀ + 1) * n : ℕ) : ℤ) := by exact_mod_cast hc0
            have hD₀K' : (D₀ : ℤ) ≤ (K : ℤ) := by exact_mod_cast hD₀K
            nlinarith
          exact Int.le_ediv_of_mul_le (by omega) (by rw [one_mul]; exact h1)
        · exact htl₀_pos d hd'
      exact listProd_act_gt_one (q₀ :: tl₀) (List.cons_ne_nil _ _) hpos hy₁_gt1
    rw [hinit, show pref0_len + t = pref.length + ((q₀ :: tl₀).length + t) by
      simp [pref0_len]; omega]
    rw [stream_listProd_shift pref hpref_tail hy0_gt1, hstep0]
    exact stream_listProd_shift (q₀ :: tl₀) htl₀_pos hy₁_gt1 t
  have hstream_yj : ∀ j t,
      IntFractPair.stream (y 0) (blockSum lenAt j + t) = IntFractPair.stream (y j) t := by
    intro j
    induction j with
    | zero => intro t; simp [blockSum]
    | succ j ih =>
      intro t
      rw [blockSum, Nat.add_assoc, ih]
      obtain ⟨_, hpos, hy_next, hact⟩ := hstep_all j
      rw [hact]
      have hlen_eq : lenAt j = (qAt j :: tlAt j).length := by simp [lenAt]; omega
      rw [hlen_eq]
      exact stream_listProd_shift (qAt j :: tlAt j) hpos hy_next t
  have hst_per_mul : ∀ b j, st (J₀ + b * T + j) = st (J₀ + j) := by
    intro b
    induction b with
    | zero => intro j; simp
    | succ b ih =>
      intro j
      have hper' : st (J₀ + (b * T + j) + T) = st (J₀ + (b * T + j)) := hper (b * T + j)
      rw [show J₀ + (b + 1) * T + j = J₀ + (b * T + j) + T by ring, hper',
        show J₀ + (b * T + j) = J₀ + b * T + j by omega, ih]
  have htl_per : ∀ b j, tlAt (J₀ + b * T + j) = tlAt (J₀ + j) := by
    intro b j
    dsimp only [tlAt]
    rw [hst_per_mul b j]
    have hj := hinv (J₀ + j)
    have hmod : (k₁ + (J₀ + b * T + j)) % K = (k₁ + (J₀ + j)) % K := by
      obtain ⟨m, hm⟩ := hKT
      have h1 : k₁ + (J₀ + b * T + j) = (k₁ + (J₀ + j)) + K * (b * m) := by
        rw [hm]; ring
      rw [h1, Nat.add_mul_mod_self_left]
    have h2 := nextDigitData_mod_eq n K hK (st (J₀ + j)).A (st (J₀ + j)).D (st (J₀ + j)).B
      (k₁ + (J₀ + b * T + j)) (k₁ + (J₀ + j)) hj.2.1 hj.2.2.1 hmod
    exact congrArg Prod.fst h2
  have hlen_per : ∀ b j, lenAt (J₀ + b * T + j) = lenAt (J₀ + j) := by
    intro b j
    dsimp only [lenAt]
    rw [htl_per b j]
  let stepVal : ℕ → ℕ := fun s =>
    2 * n * (T / (st (J₀ + s)).D) * (st (J₀ + s)).A
  have hD_dvd_T_all : ∀ s, (st (J₀ + s)).D ∣ T := by
    intro s
    have hs := hinv (J₀ + s)
    have hDK : (st (J₀ + s)).D ∣ K := ⟨(st (J₀ + s)).A, by rw [mul_comm]; exact hs.2.2.1.symm⟩
    exact dvd_trans hDK hKT
  have hstepVal_pos : ∀ s, 0 < stepVal s := by
    intro s
    have hs := hinv (J₀ + s)
    have hTD_pos : 0 < T / (st (J₀ + s)).D :=
      Nat.div_pos (Nat.le_of_dvd hTpos (hD_dvd_T_all s)) hs.2.1
    dsimp only [stepVal]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hn) hTD_pos) hs.1
  have hq_per : ∀ b s, qAt (J₀ + b * T + s) = qAt (J₀ + s) + (b : ℤ) * (stepVal s : ℤ) := by
    intro b s
    dsimp only [qAt, stepVal]
    rw [hst_per_mul b s]
    have hs := hinv (J₀ + s)
    rw [show k₁ + (J₀ + b * T + s) = (k₁ + (J₀ + s)) + b * T by omega]
    exact nextDigitData_q_shift n K (st (J₀ + s)).A (st (J₀ + s)).D (st (J₀ + s)).B
      (k₁ + (J₀ + s)) b T hs.2.1 (hD_dvd_T_all s)
  let L : ℕ → ℕ := fun s => lenAt (J₀ + s)
  have hL_pos : ∀ s, 0 < L s := fun s => by dsimp [L, lenAt]; omega
  have hL_odd : ∀ s, L s % 2 = 1 := fun s => by
    dsimp [L, lenAt]
    have := (hstep_all (J₀ + s)).1
    omega
  let p : ℕ := blockSum L T
  have hp_pos : 0 < p := by
    dsimp [p]
    have := blockSum_strictMono L hL_pos hTpos
    simpa [blockSum] using this
  have hblockSum_cycle : ∀ b s,
      blockSum lenAt (J₀ + b * T + s) = blockSum lenAt J₀ + b * p + blockSum L s := by
    intro b
    induction b with
    | zero =>
      intro s
      simp only [Nat.zero_mul, Nat.add_zero]
      induction s with
      | zero => simp [blockSum]
      | succ s ih =>
        rw [← Nat.add_assoc, blockSum, blockSum, ih]
        dsimp [L]; omega
    | succ b ih =>
      intro s
      induction s with
      | zero =>
        simp only [Nat.add_zero, blockSum]
        rw [show J₀ + (b + 1) * T = J₀ + b * T + T by ring, ih T]
        dsimp [p]; ring
      | succ s ihs =>
        rw [← Nat.add_assoc, blockSum, ihs, hlen_per (b + 1) s]
        rw [blockSum]
        dsimp [L]; omega
  classical
  let sOf : Fin p → ℕ := fun i =>
    (exists_unique_block L hL_pos T i.val i.isLt).choose
  have hsOf_spec : ∀ i : Fin p,
      sOf i < T ∧ blockSum L (sOf i) ≤ i.val ∧ i.val < blockSum L (sOf i + 1) :=
    fun i => (exists_unique_block L hL_pos T i.val i.isLt).choose_spec
  have hsOf_eq : ∀ (i : Fin p) (s : ℕ),
      blockSum L s ≤ i.val → i.val < blockSum L (s + 1) → sOf i = s := by
    intro i s h1 h2
    exact block_index_unique L hL_pos (hsOf_spec i).2.1 (hsOf_spec i).2.2 h1 h2
  let base : Fin p → ℤ := fun i =>
    let s := sOf i
    let r := i.val - blockSum L s
    if r = 0 then qAt (J₀ + s)
    else (tlAt (J₀ + s)).getD (r - 1) 0
  let step : Fin p → ℕ := fun i =>
    let s := sOf i
    if i.val = blockSum L s then stepVal s else 0
  have hstep_pos_iff : ∀ i : Fin p, 0 < step i ↔ i.val = blockSum L (sOf i) := by
    intro i
    dsimp only [step]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => hstepVal_pos (sOf i)⟩
    · exact ⟨fun h0 => by omega, fun h' => absurd h' h⟩
  refine ⟨p, base, step, ?_, ?_, ?_, ?_⟩
  · -- 1. Expands
    refine ⟨hp_pos, pref0_len + blockSum lenAt J₀, ?_⟩
    intro b i
    set s := sOf i with hs_def
    obtain ⟨hsT, hlo, hhi⟩ := hsOf_spec i
    rw [← hs_def] at hsT hlo hhi
    set r := i.val - blockSum L s with hr_def
    have hhi' : i.val < blockSum L s + L s := by simpa [blockSum] using hhi
    have hr_lt_L : r < L s := by omega
    have hlen_cons : (qAt (J₀ + b * T + s) :: tlAt (J₀ + b * T + s)).length = L s := by
      simp only [List.length_cons, L, lenAt]
      rw [htl_per b s]; omega
    have hr_lt : r < (qAt (J₀ + b * T + s) :: tlAt (J₀ + b * T + s)).length := by
      rw [hlen_cons]; exact hr_lt_L
    have hidx : pref0_len + blockSum lenAt J₀ + b * p + i.val =
        pref0_len + (blockSum lenAt (J₀ + b * T + s) + r) := by
      rw [hblockSum_cycle b s]
      omega
    rw [hidx, hstream_y0, hstream_yj]
    obtain ⟨_, hpos, hy_next, hact⟩ := hstep_all (J₀ + b * T + s)
    rw [hact, stream_listProd_digit (qAt (J₀ + b * T + s) :: tlAt (J₀ + b * T + s)) hpos hy_next r hr_lt]
    congr 1
    by_cases hr0 : r = 0
    · have hi_eq : i.val = blockSum L s := by omega
      have hbase_i : base i = qAt (J₀ + s) := by
        dsimp only [base]; rw [← hs_def, ← hr_def]; simp [hr0]
      have hstep_i : step i = stepVal s := by
        dsimp only [step]; rw [← hs_def]; simp [hi_eq]
      rw [hbase_i, hstep_i]
      simp only [hr0, List.getElem_cons_zero]
      exact hq_per b s
    · have hi_ne : i.val ≠ blockSum L s := by omega
      obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      have hr'_lt : r' < (tlAt (J₀ + s)).length := by
        dsimp only [L, lenAt] at hr_lt_L; omega
      have hbase_i : base i = (tlAt (J₀ + s)).getD r' 0 := by
        dsimp only [base]; rw [← hs_def, ← hr_def]; simp [hr']
      have hstep_i : step i = 0 := by
        dsimp only [step]; rw [← hs_def]; simp [hi_ne]
      rw [hbase_i, hstep_i]
      simp only [hr', List.getElem_cons_succ, Int.ofNat_zero, mul_zero, add_zero]
      have hget : (tlAt (J₀ + b * T + s))[r']'(by rw [htl_per b s]; exact hr'_lt) =
          (tlAt (J₀ + s))[r']'hr'_lt := by
        congr 1; exact htl_per b s
      rw [hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr'_lt]
      rfl
  · -- 2. ∃ i, 0 < step i
    refine ⟨⟨0, hp_pos⟩, ?_⟩
    rw [hstep_pos_iff]
    have hs0 : sOf ⟨0, hp_pos⟩ = 0 := hsOf_eq ⟨0, hp_pos⟩ 0 (by simp [blockSum]) (by
      simp only [blockSum, Nat.zero_add]; exact hL_pos 0)
    rw [hs0, blockSum]
  · -- 3. ConstantBlocksHaveParity step 0
    intro i len hlen_pos hstep_i hzeros hnext
    have hi_eq : i.val = blockSum L (sOf i) := (hstep_pos_iff i).mp hstep_i
    set s := sOf i with hs_def
    have hsT : s < T := (hsOf_spec i).1
    have hmid_zero : ∀ t, 1 ≤ t → t < L s →
        step ⟨(i.val + t) % p, Nat.mod_lt _ hp_pos⟩ = 0 := by
      intro t ht1 ht2
      have hlt_p : i.val + t < p := by
        have h1 : blockSum L (s + 1) ≤ blockSum L T := blockSum_mono L (by omega)
        rw [blockSum] at h1
        dsimp [p]; omega
      have hmod : (i.val + t) % p = i.val + t := Nat.mod_eq_of_lt hlt_p
      set j : Fin p := ⟨(i.val + t) % p, Nat.mod_lt _ hp_pos⟩
      have hj_s : sOf j = s := hsOf_eq j s (by dsimp [j]; rw [hmod]; omega)
        (by dsimp [j]; rw [hmod, blockSum]; omega)
      dsimp only [step]
      rw [hj_s]
      have hne : j.val ≠ blockSum L s := by dsimp [j]; rw [hmod]; omega
      simp [hne]
    have hend_pos : 0 < step ⟨(i.val + L s) % p, Nat.mod_lt _ hp_pos⟩ := by
      set j : Fin p := ⟨(i.val + L s) % p, Nat.mod_lt _ hp_pos⟩
      rw [hstep_pos_iff]
      by_cases hs1 : s + 1 < T
      · have hlt_p : i.val + L s < p := by
          have := blockSum_strictMono L hL_pos hs1
          dsimp [p]; rw [hi_eq, ← blockSum]; exact this
        have hmod : j.val = blockSum L (s + 1) := by
          dsimp [j]; rw [Nat.mod_eq_of_lt hlt_p, hi_eq, blockSum]
        have hj_s : sOf j = s + 1 := hsOf_eq j (s + 1) (by rw [hmod]) (by
          calc j.val = blockSum L (s + 1) := hmod
            _ < blockSum L (s + 1) + L (s + 1) := Nat.lt_add_of_pos_right (hL_pos (s + 1))
            _ = blockSum L (s + 1 + 1) := rfl)
        rw [hj_s, hmod]
      · have hs_eq : s + 1 = T := by omega
        have hsum_eq : i.val + L s = p := by
          dsimp [p]; rw [hi_eq, ← blockSum]
          exact congrArg (blockSum L) hs_eq
        have hmod : j.val = 0 := by dsimp [j]; rw [hsum_eq, Nat.mod_self]
        have hj_s : sOf j = 0 := hsOf_eq j 0 (by rw [hmod, blockSum])
          (by rw [hmod, blockSum, blockSum, Nat.zero_add]; exact hL_pos 0)
        rw [hj_s, hmod, blockSum]
    have hlen_lt : len < L s := by
      by_contra hge
      push Not at hge
      have hz := hzeros ⟨(i.val + L s) % p, Nat.mod_lt _ hp_pos⟩ ⟨L s, hL_pos s, hge, rfl⟩
      omega
    have hlen_ge : L s ≤ len + 1 := by
      by_contra hlt
      push Not at hlt
      have hp' := hnext ⟨(i.val + len + 1) % p, Nat.mod_lt _ hp_pos⟩ rfl
      have hz := hmid_zero (len + 1) (by omega) hlt
      rw [← Nat.add_assoc] at hz
      omega
    have hlen_eq : len + 1 = L s := by omega
    have hodd := hL_odd s
    omega
  · -- 4. SquareShiftRatios step
    intro i j hi hj
    have hi_eq := (hstep_pos_iff i).mp hi
    have hj_eq := (hstep_pos_iff j).mp hj
    set s₁ := sOf i with hs1_def
    set s₂ := sOf j with hs2_def
    have hsi : step i = stepVal s₁ := by dsimp only [step]; rw [← hs1_def]; simp [hi_eq]
    have hsj : step j = stepVal s₂ := by dsimp only [step]; rw [← hs2_def]; simp [hj_eq]
    have h1 := hinv (J₀ + s₁)
    have h2 := hinv (J₀ + s₂)
    set A₁' := (st (J₀ + s₁)).A with hA1_def
    set D₁' := (st (J₀ + s₁)).D with hD1_def
    set A₂' := (st (J₀ + s₂)).A with hA2_def
    set D₂' := (st (J₀ + s₂)).D with hD2_def
    have hD1T : D₁' ∣ T := hD_dvd_T_all s₁
    have hD2T : D₂' ∣ T := hD_dvd_T_all s₂
    set q1 : ℕ := T / D₁'
    set q2 : ℕ := T / D₂'
    refine ⟨(A₁' : ℚ) / (A₂' : ℚ), ?_⟩
    rw [hsi, hsj]
    have hstep1 : stepVal s₁ = 2 * n * q1 * A₁' := rfl
    have hstep2 : stepVal s₂ = 2 * n * q2 * A₂' := rfl
    rw [hstep1, hstep2]
    have hTD1 : (q1 : ℚ) * (D₁' : ℚ) = (T : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hD1T
    have hTD2 : (q2 : ℚ) * (D₂' : ℚ) = (T : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hD2T
    have hAD1' : (A₁' : ℚ) * (D₁' : ℚ) = (K : ℚ) := by exact_mod_cast h1.2.2.1
    have hAD2' : (A₂' : ℚ) * (D₂' : ℚ) = (K : ℚ) := by exact_mod_cast h2.2.2.1
    have hA2_ne : (A₂' : ℚ) ≠ 0 := by exact_mod_cast h2.1.ne'
    have hD1_ne : (D₁' : ℚ) ≠ 0 := by exact_mod_cast h1.2.1.ne'
    have hD2_ne : (D₂' : ℚ) ≠ 0 := by exact_mod_cast h2.2.1.ne'
    push_cast
    rw [div_pow]
    field_simp
    have hmul : (q1 : ℚ) * (A₁' : ℚ) * (A₂' : ℚ) ^ 2 * ((D₁' : ℚ) * (D₂' : ℚ)) =
        (A₁' : ℚ) ^ 2 * (q2 : ℚ) * (A₂' : ℚ) * ((D₁' : ℚ) * (D₂' : ℚ)) := by
      calc (q1 : ℚ) * (A₁' : ℚ) * (A₂' : ℚ) ^ 2 * ((D₁' : ℚ) * (D₂' : ℚ))
          = ((q1 : ℚ) * (D₁' : ℚ)) * ((A₂' : ℚ) * (D₂' : ℚ)) * ((A₁' : ℚ) * (A₂' : ℚ)) := by ring
        _ = (T : ℚ) * (K : ℚ) * ((A₁' : ℚ) * (A₂' : ℚ)) := by rw [hTD1, hAD2']
        _ = ((q2 : ℚ) * (D₂' : ℚ)) * ((A₁' : ℚ) * (D₁' : ℚ)) * ((A₁' : ℚ) * (A₂' : ℚ)) := by rw [hTD2, hAD1']
        _ = (A₁' : ℚ) ^ 2 * (q2 : ℚ) * (A₂' : ℚ) * ((D₁' : ℚ) * (D₂' : ℚ)) := by ring
    have hD12_ne : (D₁' : ℚ) * (D₂' : ℚ) ≠ 0 := mul_ne_zero hD1_ne hD2_ne
    have hcore := mul_right_cancel₀ hD12_ne hmul
    have hcore' : (q1 : ℚ) * (A₁' : ℚ) * (A₂' : ℚ) = (A₁' : ℚ) ^ 2 * (q2 : ℚ) :=
      mul_right_cancel₀ hA2_ne (by linear_combination hcore)
    linear_combination hcore'

end OMA.P_mo_118128_R1_H1

/-- Proof of `mo-118128.R1.H1` (`ExponentialTransforms`). -/
theorem OMA.solution : OMA.R_mo_118128_R1.H1 :=
  OMA.P_mo_118128_R1_H1.exponential_transforms_proof
