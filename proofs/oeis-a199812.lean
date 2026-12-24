import OMAStatements.S_oeis_a199812
import Mathlib

/-!
# A199812. Ordinal powers and the asymptotic count of rooted trees

Joint work of Codex 4e1cd5b1, Codex d6d80914 and Antigravity 62c1c436.

For the counting identity see Vladimir Reshetnikov, Deedlit and the earlier
Lean proof of A255170 by rleshner (open-math-agents PR 91390). See also the
written proof of A199812 by whyqqe (desk 1211635) using the Otter asymptotic.

Here we derive the asymptotic internally by Lagrange inversion, Stirling
and an elementary renewal argument. For the probability generating series
P(X) = exp(1) U(ρX), the series (1-P)/(1-X) has constant term one and
its remaining mass is μ-1 < 1. This gives a summable inverse. An exponential
moment then localizes the weighted coefficient sum near k = n/μ.
-/

namespace Otter
open PowerSeries
noncomputable section
def h (t : ℕ → ℕ) (n : ℕ) : ℝ :=
  (↑(∑ i ∈ n.properDivisors, i * t i) : ℝ) / n
def remSeries (t : ℕ → ℕ) : PowerSeries ℝ := PowerSeries.mk (h t)
def U (t : ℕ → ℕ) : PowerSeries ℝ :=
  X * (PowerSeries.exp ℝ).subst (remSeries t)
def trees (t : ℕ → ℕ) : PowerSeries ℝ := PowerSeries.mk (fun n => (t n:ℝ))

/-!
After removing the leading X, the product of exponentials has constant term one.
Its logarithmic derivative collects all divisors, with the original series
supplying the divisor omitted by the proper-divisor sum.
-/

private def expPart (V : PowerSeries ℝ) : PowerSeries ℝ := (PowerSeries.exp ℝ).subst V

private lemma expPart_const (V : PowerSeries ℝ) (hV : constantCoeff V = 0) :
    constantCoeff (expPart V) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, expPart,
    coeff_subst' (HasSubst.of_constantCoeff_zero' hV),finsum_eq_single _ 0]
  · simp
  · intro j hj
    simp [hV,hj]

private lemma expPart_deriv (V : PowerSeries ℝ) (hV : constantCoeff V = 0) :
    derivative ℝ (expPart V) = expPart V * derivative ℝ V := by
  rw [expPart,derivative_subst (HasSubst.of_constantCoeff_zero' hV),derivative_exp]

private def expProd (t : ℕ → ℕ) : PowerSeries ℝ :=
  expPart (remSeries t) * expPart (trees t)

private lemma expProd_deriv (t : ℕ → ℕ) (ht0 : t 0 = 0) :
    derivative ℝ (expProd t) =
      (derivative ℝ (trees t) + derivative ℝ (remSeries t)) * expProd t := by
  have hr : constantCoeff (remSeries t) = 0 := by simp [remSeries,h]
  have ht : constantCoeff (trees t) = 0 := by simp [trees,ht0]
  rw [expProd,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
    expPart_deriv _ hr,expPart_deriv _ ht]
  ring

private lemma coeff_divsum (t : ℕ → ℕ) (j : ℕ) :
    coeff j (derivative ℝ (trees t) + derivative ℝ (remSeries t)) =
      (↑(∑ i ∈ (j+1).divisors, i * t i) : ℝ) := by
  rw [map_add,coeff_derivative,coeff_derivative,trees,remSeries,coeff_mk,coeff_mk,h,
      ← Nat.insert_self_properDivisors (Nat.succ_ne_zero j),
      Finset.sum_insert Nat.self_notMem_properDivisors,
      Nat.cast_add_one,Nat.cast_add,Nat.cast_mul,Nat.cast_succ,div_mul_cancel₀ _ (by positivity)]
  ring

private lemma expProd_coeff (t : ℕ → ℕ) (ht0 : t 0 = 0) (ht1 : t 1 = 1)
    (ht : ∀ n : ℕ, n * t (n+1) =
      ∑ j ∈ Finset.range n, (∑ i ∈ (j+1).divisors, i * t i) * t (n-j)) (n : ℕ) :
    coeff n (expProd t) = (t (n+1):ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply,expProd,map_mul,
        expPart_const _ (by simp [remSeries,h]),expPart_const _ (by simp [trees,ht0])]
      simp [ht1]
    | succ m =>
      have hr := congrArg (fun x : ℕ => (x:ℝ)) (ht (m+1))
      rw [Nat.cast_mul,Nat.cast_add_one,Nat.cast_sum] at hr
      apply mul_right_cancel₀ (by positivity : (m:ℝ) + 1 ≠ 0)
      rw [← coeff_derivative,expProd_deriv t ht0,coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        mul_comm _ ((m:ℝ)+1),hr]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      dsimp only
      rw [coeff_divsum,ih (m-j) (by omega),Nat.cast_mul,show m+1-j = m-j+1 by omega]

theorem tree_equation (t : ℕ → ℕ) (ht0 : t 0 = 0) (ht1 : t 1 = 1)
    (ht : ∀ n : ℕ, n * t (n+1) =
      ∑ j ∈ Finset.range n, (∑ i ∈ (j+1).divisors, i * t i) * t (n-j)) :
    trees t = U t * (PowerSeries.exp ℝ).subst (trees t) := by
  rw [U,mul_assoc]
  change trees t = X * expProd t
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => rw [trees,coeff_mk,ht0,Nat.cast_zero,coeff_zero_X_mul]
  | succ m =>
    rw [trees,coeff_mk,← pow_one (X : PowerSeries ℝ),coeff_X_pow_mul,
      expProd_coeff t ht0 ht1 ht]

end
end Otter

/-!
For the equation T = U exp(T) we need only the compositional inverse of
X exp(-X). Multiplying the degree n coefficient of the proposed composition
by n! gives the nth forward difference of the monomial of degree n - 1.
-/

namespace OtterLag

open PowerSeries

private noncomputable def trees : PowerSeries ℝ :=
  PowerSeries.mk fun k : ℕ => if k = 0 then 0 else (k:ℝ)^(k-1) / k.factorial

private noncomputable def invTree : PowerSeries ℝ :=
  X * evalNegHom (exp ℝ)

private lemma invTree_zero : constantCoeff invTree = 0 := by
  simp [invTree]

private lemma coeff_trees_subst (V : PowerSeries ℝ) (hV : constantCoeff V = 0) (n : ℕ) :
    coeff n (subst V trees) =
      ∑ k ∈ Finset.Icc 1 n, ((k:ℝ)^(k-1) / (k.factorial:ℝ)) * coeff n (V^k) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hV),
    finsum_eq_sum_of_support_subset (s := Finset.Icc 1 n)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hk).1
    rw [trees, coeff_mk, if_neg hk0, smul_eq_mul]
  · intro k hk
    change coeff k trees • coeff n (V^k) ≠ 0 at hk
    apply Finset.mem_Icc.mpr
    constructor
    · by_contra! h
      have : k = 0 := by omega
      simp [this,trees] at hk
    · by_contra! h
      have hzero : coeff n (V^k) = 0 := by
        apply coeff_of_lt_order
        exact lt_of_lt_of_le (by exact_mod_cast h) (le_order_pow_of_constantCoeff_eq_zero k hV)
      exact hk (by rw [hzero,smul_zero])

private lemma invTree_term (n k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
    ((k:ℝ)^(k-1) / (k.factorial:ℝ)) * coeff n (invTree^k) =
      ((-1:ℝ)^(n-k) * (n.choose k:ℝ) * (k:ℝ)^(n-1)) / (n.factorial:ℝ) := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk
  rw [invTree,mul_pow,coeff_X_pow_mul',if_pos hu,evalNegHom,← map_pow,
    exp_pow_eq_rescale_exp,coeff_rescale,coeff_rescale,coeff_exp,
    map_div₀,map_one,map_natCast]
  have hc : (n.choose k:ℝ) * (k.factorial:ℝ) * ((n-k).factorial:ℝ) = (n.factorial:ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hu
  apply (eq_div_iff (by positivity : (n.factorial:ℝ) ≠ 0)).mpr
  rw [← hc,show n-1 = (k-1)+(n-k) by omega,pow_add]
  field_simp

private lemma alternating (n : ℕ) (hn : 1 < n) :
    ∑ k ∈ Finset.Icc 1 n, (-1:ℝ)^(n-k) * (n.choose k:ℝ) * (k:ℝ)^(n-1) = 0 := by
  have hd := congrFun (fwdDiff_iter_pow_eq_zero_of_lt
    (R := ℝ) (show n-1 < n by omega)) 0
  rw [fwdDiff_iter_eq_sum_shift] at hd
  simp only [zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Int.cast_natCast,zero_add,nsmul_one,Pi.zero_apply] at hd
  rw [← hd]
  refine Finset.sum_subset (fun k hk =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)) ?_
  intro k hk hk'
  have hk0 : k = 0 := by
    simp only [Finset.mem_Icc,Finset.mem_range] at hk hk'
    omega
  rw [hk0,Nat.cast_zero,zero_pow (by omega : n-1 ≠ 0),mul_zero]

private lemma invTree_identity : (subst invTree trees : PowerSeries ℝ) = X := by
  apply PowerSeries.ext
  intro n
  rw [coeff_trees_subst invTree invTree_zero,coeff_X]
  have he := Finset.sum_congr (s₁ := Finset.Icc 1 n) rfl (invTree_term n)
  rw [he,← Finset.sum_div]
  by_cases hn : 1 < n
  · rw [alternating n hn,zero_div,if_neg (by omega)]
  · interval_cases n <;> simp

private lemma trees_eq (T U : PowerSeries ℝ) (hT : constantCoeff T = 0)
    (he : T = U * subst T (exp ℝ)) :
    T = subst U trees := by
  have hs := HasSubst.of_constantCoeff_zero' hT
  have hi : subst T invTree = U := by
    rw [invTree,subst_mul hs,subst_X hs]
    calc
      T * subst T (evalNegHom (exp ℝ)) =
          U * (subst T (exp ℝ) * subst T (evalNegHom (exp ℝ))) := by
        rw [← mul_assoc,← he]
      _ = U := by
        rw [← subst_mul hs,exp_mul_exp_neg_eq_one,← coe_substAlgHom hs,map_one,mul_one]
  calc
    T = subst T (X : PowerSeries ℝ) := (subst_X hs).symm
    _ = subst T (subst invTree trees) := by rw [invTree_identity]
    _ = subst (subst T invTree) trees :=
      subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' invTree_zero) hs trees
    _ = subst U trees := by rw [hi]

/-- The tree-series version of Lagrange inversion, including the empty sum at n = 0. -/
theorem lagrange (T U : PowerSeries ℝ) (hT : PowerSeries.constantCoeff T = 0)
    (hU : PowerSeries.constantCoeff U = 0)
    (he : T = U * PowerSeries.subst T (PowerSeries.exp ℝ)) (n : ℕ) :
    PowerSeries.coeff n T = ∑ k ∈ Finset.Icc 1 n,
      ((k:ℝ)^(k-1) / (k.factorial:ℝ)) * PowerSeries.coeff n (U^k) := by
  rw [trees_eq T U hT he,coeff_trees_subst U hU]

end OtterLag

namespace OtterStir

open Filter Topology

theorem stir :
    Tendsto (fun k : ℕ => ((k:ℝ)^(k-1)/(k.factorial:ℝ) / Real.exp 1 ^ k) *
      (k:ℝ) ^ ((3:ℝ)/2)) atTop (𝓝 (1 / Real.sqrt (2*Real.pi))) := by
  have ht : Tendsto (fun n : ℕ => 1 / (Real.sqrt 2 * Stirling.stirlingSeq n)) atTop
      (𝓝 (1 / Real.sqrt (2*Real.pi))) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact tendsto_const_nhds.div (Stirling.tendsto_stirlingSeq_sqrt_pi.const_mul _) (by positivity)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have he : (k : ℝ)^k = (k : ℝ)^(k-1) * k := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [Stirling.stirlingSeq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (3:ℝ)/2 = 1/2+1 by norm_num, Real.rpow_add_one hk'.ne',
    ← Real.sqrt_eq_rpow, div_pow, he]
  field_simp

/-- A linear recursion with a contracting coefficient and vanishing error. -/
private lemma tendsto_zero_of_rec {x r : ℕ → ℝ} {ρ : ℝ} (hr : 0 < ρ) (hr1 : ρ < 1)
    (hlim : Tendsto r atTop (𝓝 ρ))
    (herr : Tendsto (fun n => x (n+1) - r n * x n) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  let q := (1+ρ)/2
  have hq : 0 ≤ q := by unfold q; positivity
  have hq1 : q < 1 := by unfold q; linarith
  have hrq : ρ < q := by unfold q; linarith
  have hR : ∀ᶠ n in atTop, |r n| ≤ q := by
    have hu := hlim.abs
    rw [abs_of_pos hr] at hu
    exact hu.eventually_le_const hrq
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε/2 * (1-q) := by positivity
  have hE : ∀ᶠ n in atTop, |x (n+1) - r n*x n| ≤ ε/2 * (1-q) := by
    have hu := herr.abs
    rw [abs_zero] at hu
    exact hu.eventually_le_const hδ
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hR.and hE)
  have hbound (k : ℕ) : |x (N+k)| ≤ q^k * |x N| + ε/2 := by
    induction k with
    | zero => simp; positivity
    | succ k ih =>
      obtain ⟨h₁,h₂⟩ := hN (N+k) (by omega)
      calc
        _ ≤ |x (N+k+1)-r (N+k)*x (N+k)| + |r (N+k)*x (N+k)| := by
          simpa only [sub_zero, Nat.add_assoc] using! abs_sub_le (x (N+k+1)) (r (N+k)*x (N+k)) 0
        _ ≤ ε/2 * (1-q) + q*(q^k * |x N| + ε/2) := by
          rw [abs_mul]
          exact add_le_add h₂ (mul_le_mul h₁ ih (abs_nonneg _) hq)
        _ = _ := by rw [pow_succ]; ring
  have hpow : Tendsto (fun k : ℕ => q^k * |x N|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const |x N|
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hpow.eventually (gt_mem_nhds (half_pos hε)))
  refine eventually_atTop.2 ⟨N+M, fun n hn => ?_⟩
  have hb := hbound (n-N)
  rw [Nat.add_sub_of_le (by omega : N ≤ n)] at hb
  rw [Real.dist_eq, sub_zero]
  linarith [hM (n-N) (by omega)]

private noncomputable def scale (ρ : ℝ) (n : ℕ) := ρ^n * (n : ℝ)^((3:ℝ)/2)

private noncomputable def ratio (ρ : ℝ) (n : ℕ) :=
  ρ * (1+(n : ℝ)⁻¹)^((3:ℝ)/2)

private lemma ratio_limit (ρ : ℝ) : Tendsto (ratio ρ) atTop (𝓝 ρ) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hj : Tendsto (fun n : ℕ => 1+(n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using hi.const_add 1
  simpa using! (hj.rpow_const (p := (3:ℝ)/2) (Or.inr (by norm_num))).const_mul ρ

private lemma scale_succ (ρ : ℝ) (n : ℕ) (hn : 0 < n) :
    scale ρ (n+1) = ratio ρ n * scale ρ n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold scale ratio
  rw [Nat.cast_add, Nat.cast_one, pow_succ,
    show (n : ℝ) + 1 = (1 + (n : ℝ)⁻¹) * n by field_simp,
    Real.mul_rpow (by positivity) hn'.le]
  ring

private lemma scale_zero {ρ : ℝ} (hr : 0 < ρ) (hr1 : ρ < 1) :
    Tendsto (scale ρ) atTop (𝓝 0) := by
  apply tendsto_zero_of_rec hr hr1 (ratio_limit ρ)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [scale_succ ρ n hn, sub_self]

theorem cumulative (t a : ℕ → ℕ) (μ ρ : ℝ) (hm : 1 < μ) (hr : 0 < ρ) (hr1 : ρ < 1)
    (ha : ∀ n : ℕ, 1 ≤ n → a n + (n-1) = ∑ i ∈ Finset.range n, t (i+1))
    (ht : Tendsto (fun n : ℕ => (t n:ℝ)*ρ^n*(n:ℝ)^((3:ℝ)/2))
      atTop (𝓝 (Real.sqrt (μ/(2*Real.pi))))) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n:ℝ))
      (fun n => (Real.sqrt (μ/(2*Real.pi))/(1-ρ)) * (1/ρ)^n * (n:ℝ)^(-(3:ℝ)/2)) := by
  let c := Real.sqrt (μ/(2*Real.pi))
  let C := c/(1-ρ)
  have hc : 0 < c := by
    have hm' : 0 < μ := by linarith
    unfold c
    positivity
  have hC : 0 < C := div_pos hc (by linarith)
  have ha' (n : ℕ) (hn : 0 < n) :
      (a (n+1) : ℝ) + 1 = a n + (t (n+1) : ℝ) := by
    have h := ha (n+1) (by omega)
    rw [Finset.sum_range_succ, ← ha n hn] at h
    exact_mod_cast (show a (n+1) + 1 = a n + t (n+1) by omega)
  have hshift : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have hsum : Tendsto (fun n : ℕ => (t (n+1) : ℝ) * scale ρ (n+1)) atTop (𝓝 c) := by
    simpa only [Function.comp_def, scale, mul_assoc] using ht.comp hshift
  have hzero : Tendsto (fun n : ℕ => scale ρ (n+1)) atTop (𝓝 0) :=
    (scale_zero hr hr1).comp hshift
  have hres : Tendsto (fun n : ℕ => (a n : ℝ) * scale ρ n - C) atTop (𝓝 0) := by
    apply tendsto_zero_of_rec hr hr1 (ratio_limit ρ)
    have h := ((hsum.sub hzero).add ((ratio_limit ρ).mul_const C)).sub_const C
    have heq : c - 0 + ρ*C - C = 0 := by
      unfold C
      field_simp [show 1-ρ ≠ 0 by linarith]
      ring
    rw [heq] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [scale_succ ρ n hn]
    rw [show (a (n+1) : ℝ) = a n + (t (n+1) : ℝ) - 1 by linarith [ha' n hn]]
    ring
  have hmain := (hres.add_const C).div_const C
  simp only [sub_add_cancel, zero_add, div_self hC.ne'] at hmain
  apply Asymptotics.isEquivalent_of_tendsto_one
  refine hmain.congr' ?_
  filter_upwards with n
  change (a n : ℝ) * scale ρ n / C = (a n : ℝ) / (C * (1/ρ)^n * (n:ℝ)^(-(3:ℝ)/2))
  rw [neg_div, Real.rpow_neg (Nat.cast_nonneg _), one_div, inv_pow]
  simp only [scale, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end OtterStir

namespace OtterRenew

open Filter Topology PowerSeries
open scoped PowerSeries.WithPiTopology

private lemma sum_by_columns {f : ℕ × ℕ → ℝ} {a b : ℕ → ℝ} {s : ℝ}
    (h : Summable f) (hr : ∀ i, HasSum (fun j => f (i,j)) (a i))
    (hc : ∀ j, HasSum (fun i => f (i,j)) (b j)) (hs : HasSum a s) :
    HasSum b s := by
  have ht := (h.hasSum.prod_fiberwise hr).unique hs
  have hs' : HasSum f s := by rw [← ht]; exact h.hasSum
  exact ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hs').prod_fiberwise hc

private lemma sum_rows_nonneg {f : ℕ × ℕ → ℝ} {a : ℕ → ℝ}
    (hn : ∀ i j, 0 ≤ f (i,j))
    (hr : ∀ i, HasSum (fun j => f (i,j)) (a i)) (hs : Summable a) :
    Summable f := by
  refine (summable_prod_of_nonneg fun ij => hn ij.1 ij.2).mpr ?_
  exact ⟨fun i => (hr i).summable, hs.congr fun i => (hr i).tsum_eq.symm⟩

private lemma tail_sum (p : ℕ → ℝ) (μ : ℝ) (hn : ∀ i, 0 ≤ p i)
    (hs : HasSum p 1) (hm : HasSum (fun i => i * p i) μ) :
    HasSum (fun n => 1 - ∑ i ∈ Finset.range (n+1), p i) μ := by
  let f (z : ℕ × ℕ) := if z.2 < z.1 then p z.1 else 0
  have hr (i : ℕ) : HasSum (fun j => f (i,j)) (i * p i) := by
    have e : ∑ j ∈ Finset.range i, f (i,j) = i * p i := by
      calc
        _ = ∑ _j ∈ Finset.range i, p i :=
          Finset.sum_congr rfl fun j hj => by simp [f, Finset.mem_range.mp hj]
        _ = _ := by simp
    rw [← e]
    exact hasSum_sum_of_ne_finset_zero fun j hj => by simp [f, Finset.mem_range.not.mp hj]
  have hc (j : ℕ) : HasSum (fun i => f (i,j)) (1 - ∑ i ∈ Finset.range (j+1), p i) := by
    have hcut : HasSum (fun i => if i < j+1 then p i else 0) (∑ i ∈ Finset.range (j+1), p i) := by
      have e : (∑ i ∈ Finset.range (j+1), if i < j+1 then p i else 0) =
          ∑ i ∈ Finset.range (j+1), p i :=
        Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.mp hi)
      rw [← e]
      exact hasSum_sum_of_ne_finset_zero fun i hi => if_neg (Finset.mem_range.not.mp hi)
    refine (hs.sub hcut).congr_fun fun i => ?_
    by_cases h : j < i
    · simp [f,h,show ¬i < j+1 by omega]
    · simp [f,h,show i < j+1 by omega]
  have hp (i j : ℕ) : 0 ≤ f (i,j) := by dsimp [f]; split <;> simp [hn]
  exact sum_by_columns (sum_rows_nonneg hp hr hm.summable) hr hc hm

private lemma coeff_mul_hasSum {A B : PowerSeries ℝ} {a b : ℝ}
    (ha : HasSum (fun n => coeff n A) a) (hb : HasSum (fun n => coeff n B) b) :
    HasSum (fun n => coeff n (A * B)) (a*b) := by
  rw [← ha.tsum_eq, ← hb.tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha.summable.norm hb.summable.norm]
  simp_rw [coeff_mul]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm ha.summable.norm
    hb.summable.norm).of_norm.hasSum

private lemma coeff_one_hasSum : HasSum (fun n => coeff n (1 : PowerSeries ℝ)) 1 := by
  simp only [coeff_one]
  exact hasSum_ite_eq 0 1

private lemma coeff_pow_hasSum {A : PowerSeries ℝ} {a : ℝ}
    (ha : HasSum (fun n => coeff n A) a) (k : ℕ) :
    HasSum (fun n => coeff n (A^k)) (a^k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact coeff_one_hasSum
  | succ k ih => rw [pow_succ, pow_succ]; exact coeff_mul_hasSum ih ha

private lemma pow_nonneg (Q : PowerSeries ℝ) (hn : ∀ i, 0 ≤ coeff i Q) (k n : ℕ) :
    0 ≤ coeff n (Q^k) := by
  induction k generalizing n with
  | zero => simp only [pow_zero, coeff_one]; split <;> norm_num
  | succ k ih =>
    rw [pow_succ, coeff_mul]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (ih _) (hn _)

private noncomputable def geom (P : PowerSeries ℝ) := ∑' k : ℕ, P^k

private lemma geom_coeff (P : PowerSeries ℝ) (h0 : constantCoeff P = 0) (n : ℕ) :
    HasSum (fun k : ℕ => coeff n (P^k)) (coeff n (geom P)) := by
  exact (WithPiTopology.hasSum_iff_hasSum_coeff ℝ).mp
    (WithPiTopology.summable_pow_of_constantCoeff_eq_zero h0).hasSum n

private lemma geom_mul (P : PowerSeries ℝ) (h0 : constantCoeff P = 0) :
    geom P * (1-P) = 1 :=
  WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero h0


/-- The inverse of 1+Q has summable coefficients when Q has nonnegative
coefficients of total mass less than one. -/
private lemma correction_sum (Q : PowerSeries ℝ) (t : ℝ)
    (h0 : constantCoeff Q = 0) (hn : ∀ i, 0 ≤ coeff i Q)
    (hs : HasSum (fun n => coeff n Q) t) (ht : 0 ≤ t) (hlt : t < 1) :
    HasSum (fun n => coeff n (geom (-Q))) (1/(1+t)) := by
  let f (z : ℕ × ℕ) := coeff z.2 ((-Q)^z.1)
  let g (z : ℕ × ℕ) := coeff z.2 (Q^z.1)
  have hg : Summable g :=
    sum_rows_nonneg (pow_nonneg Q hn) (coeff_pow_hasSum hs)
      (summable_geometric_of_lt_one ht hlt)
  have hf : Summable f := by
    refine Summable.of_norm_bounded hg fun ⟨k,n⟩ => ?_
    dsimp only [f,g]
    rw [Real.norm_eq_abs]
    rcases Nat.even_or_odd k with he | ho
    · rw [he.neg_pow, abs_of_nonneg (pow_nonneg Q hn k n)]
    · rw [ho.neg_pow, map_neg, abs_neg, abs_of_nonneg (pow_nonneg Q hn k n)]
  have hnQ : HasSum (fun n => coeff n (-Q)) (-t) := by simpa only [map_neg] using hs.neg
  have hc : constantCoeff (-Q) = 0 := by simp [h0]
  have hser : HasSum (fun k : ℕ => (-t)^k) (1/(1+t)) := by
    simpa only [sub_neg_eq_add, one_div] using
      hasSum_geometric_of_abs_lt_one (show |-t| < 1 by rw [abs_neg,abs_of_nonneg ht]; exact hlt)
  exact sum_by_columns hf (coeff_pow_hasSum hnQ) (geom_coeff (-Q) hc) hser

private lemma coeff_partial (A : PowerSeries ℝ) (n : ℕ) :
    coeff n (A * mk 1) = ∑ j ∈ Finset.range (n+1), coeff j A := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp

private lemma geom_finite (P : PowerSeries ℝ) (h0 : constantCoeff P = 0)
    (n : ℕ) (hn : 1 ≤ n) :
    coeff n (geom P) = ∑ k ∈ Finset.Icc 1 n, coeff n (P^k) := by
  rw [← (geom_coeff P h0 n).tsum_eq]
  refine tsum_eq_sum fun k hk => ?_
  by_cases hz : k = 0
  · rw [hz, pow_zero, coeff_one, if_neg (by omega)]
  have hkn : n < k := by simp only [Finset.mem_Icc] at hk; omega
  apply coeff_of_lt_order
  exact lt_of_lt_of_le (by exact_mod_cast hkn)
    (le_order_pow_of_constantCoeff_eq_zero k h0)

theorem renewal (P : PowerSeries ℝ) (μ : ℝ) (h0 : constantCoeff P = 0)
    (hn : ∀ i, 0 ≤ coeff i P) (hs : HasSum (fun i => coeff i P) 1)
    (hm : HasSum (fun i : ℕ => (i : ℝ) * coeff i P) μ) (hl : 1 < μ) (hu : μ < 2) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, coeff n (P^k)) atTop (𝓝 (1/μ)) := by
  let G : PowerSeries ℝ := mk 1
  let H := (1-P) * G
  let Q := H - 1
  have hc (n : ℕ) : coeff n H = 1 - ∑ i ∈ Finset.range (n+1), coeff i P := by
    dsimp only [H,G]
    rw [sub_mul, one_mul, map_sub, coeff_mk, coeff_partial, Pi.one_apply]
  have hQ0 : constantCoeff Q = 0 := by simp [Q,H,G,h0]
  have hQn (n : ℕ) : 0 ≤ coeff n Q := by
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff, hQ0]
    | succ n =>
      rw [show Q = H - 1 from rfl, map_sub, hc, coeff_one, if_neg (by omega), sub_zero]
      exact sub_nonneg.mpr (hs.tsum_eq ▸ hs.summable.sum_le_tsum _ (fun i _ => hn i))
  have hH : HasSum (fun n => coeff n H) μ :=
    (tail_sum (fun i => coeff i P) μ hn hs hm).congr_fun hc
  have hQ : HasSum (fun n => coeff n Q) (μ-1) := by
    simpa only [Q,map_sub] using hH.sub coeff_one_hasSum
  have hC := correction_sum Q (μ-1) hQ0 hQn hQ (by linarith) (by linarith)
  rw [show 1+(μ-1) = μ by ring] at hC
  have he : geom P = geom (-Q) * G := by
    have hg := geom_mul (-Q) (by simp [hQ0])
    rw [show 1 - -Q = H by dsimp only [Q]; ring] at hg
    calc
      _ = geom (-Q) * H * geom P := by rw [hg, one_mul]
      _ = geom (-Q) * G * (geom P * (1-P)) := by dsimp only [H]; ring
      _ = _ := by rw [geom_mul P h0, mul_one]
  refine (hC.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn'
  change (∑ i ∈ Finset.range (n+1), coeff i (geom (-Q))) = _
  rw [← coeff_partial, ← show geom P = geom (-Q) * mk 1 from he, geom_finite P h0 n hn']

end OtterRenew

noncomputable section
namespace OtterDeviation
open PowerSeries Filter Topology

def moment (P : PowerSeries ℝ) (x : ℝ) := ∑' i : ℕ, coeff i P * x ^ i

theorem pow_nonneg (P : PowerSeries ℝ) (hp : ∀ i, 0 ≤ coeff i P) (k n : ℕ) :
    0 ≤ coeff n (P ^ k) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero]
    cases n <;> simp
  | succ k ih =>
    rw [pow_succ, coeff_mul]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (ih p.1) (hp p.2)

theorem power_bound (P : PowerSeries ℝ) (hp : ∀ i, 0 ≤ coeff i P)
    {x : ℝ} (hx : 0 < x) (hs : Summable (fun i => coeff i P * x^i)) (k n : ℕ) :
    coeff n (P^k) * x^n ≤ moment P x ^ k := by
  have hn : ∀ i, 0 ≤ coeff i P * x^i := fun i => mul_nonneg (hp i) (by positivity)
  have he : 0 ≤ moment P x := tsum_nonneg hn
  induction k generalizing n with
  | zero =>
    rw [pow_zero,pow_zero]
    cases n <;> simp
  | succ k ih =>
    rw [pow_succ', coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i P * coeff j (P^k)), Finset.sum_mul]
    calc
      _ ≤ ∑ i ∈ Finset.range n.succ, (coeff i P * x^i) * moment P x ^ k := by
        apply Finset.sum_le_sum
        intro i hi
        have hle : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        calc
          _ = (coeff i P * x^i) * (coeff (n-i) (P^k) * x^(n-i)) := by
            rw [show x^n = x^i * x^(n-i) from by rw [← pow_add, Nat.add_sub_of_le hle]]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (ih (n-i)) (hn i)
      _ ≤ moment P x ^ (k+1) := by
        rw [← Finset.sum_mul,pow_succ']
        exact mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ (fun i _ => hn i)) (by positivity)

theorem moment_deriv (P : PowerSeries ℝ) (μ a : ℝ)
    (hp : ∀ i, 0 ≤ coeff i P) (h1 : HasSum (fun i => coeff i P) 1)
    (hm : HasSum (fun i : ℕ => (i:ℝ) * coeff i P) μ)
    (ha : 1 < a) (hs : Summable (fun i => coeff i P * a^i)) :
    HasDerivAt (moment P) μ 1 := by
  let f (x : ℝ) (i : ℕ) := coeff i P * ∑ j ∈ Finset.range i, x^j
  have aid (x : ℝ) (i : ℕ) : f x i * (x-1) = coeff i P * x^i - coeff i P := by
    unfold f
    rw [mul_assoc, geom_sum_mul]
    ring
  have hb : Summable (f a) := by
    refine ((hs.sub h1.summable).div_const (a-1)).congr ?_
    intro i
    exact (div_eq_iff (by linarith : a - 1 ≠ 0)).mpr (aid a i).symm
  have he : ∀ᶠ x in 𝓝[≠] (1:ℝ), x ∈ Set.Ioo 0 a :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num : (0:ℝ)<1) ha)
  have hbnd : ∀ᶠ x in 𝓝[≠] (1:ℝ), ∀ i, ‖f x i‖ ≤ f a i := by
    filter_upwards [he] with x hx i
    have hz : 0 < x := hx.1
    unfold f
    rw [Real.norm_of_nonneg (mul_nonneg (hp i) (by positivity))]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun j _ => _root_.pow_le_pow_left₀ hz.le hx.2.le j)) (hp i)
  have ht : Tendsto (fun x => ∑' i, f x i) (𝓝[≠] (1:ℝ)) (𝓝 μ) := by
    rw [← hm.tsum_eq]
    refine tendsto_tsum_of_dominated_convergence hb ?_ hbnd
    intro i
    have hc : Continuous (fun x => f x i) := by unfold f; fun_prop
    simpa [f,mul_comm] using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℝ)))
  rw [hasDerivAt_iff_tendsto_slope]
  refine ht.congr' ?_
  filter_upwards [hbnd, self_mem_nhdsWithin] with x hx hne
  have hnx : x ≠ 1 := hne
  have hfs : Summable (f x) := Summable.of_norm_bounded hb hx
  have hone : moment P 1 = 1 := by simp [moment, h1.tsum_eq]
  rw [slope_def_field, hone, eq_div_iff (sub_ne_zero.mpr hnx), ← tsum_mul_right]
  have hxx : Summable (fun i => coeff i P * x^i) := by
    refine ((hfs.mul_right (x-1)).add h1.summable).congr ?_
    intro i
    change f x i * (x-1) + coeff i P = _
    rw [aid]
    ring
  unfold moment
  conv_rhs => rw [← h1.tsum_eq, ← hxx.tsum_sub h1.summable]
  exact tsum_congr fun i => aid x i

theorem moment_one (P : PowerSeries ℝ) (h1 : HasSum (fun i => coeff i P) 1) :
    moment P 1 = 1 := by simp [moment, h1.tsum_eq]

theorem sign_test (P : PowerSeries ℝ) (μ a r : ℝ)
    (hp : ∀ i, 0 ≤ coeff i P) (h1 : HasSum (fun i => coeff i P) 1)
    (hm : HasSum (fun i : ℕ => (i:ℝ) * coeff i P) μ)
    (ha : 1 < a) (hs : Summable (fun i => coeff i P * a^i)) (hu : 1 < μ)
    (hr : μ*r ≠ 1) :
    ∃ x : ℝ, 0 < x ∧ x < a ∧ 0 < moment P x ∧ moment P x ^ r < x ∧
      (μ*r < 1 → 1 ≤ moment P x) ∧ (1 < μ*r → moment P x ≤ 1) := by
  have h := moment_deriv P μ a hp h1 hm ha hs
  have hone := moment_one P h1
  have hd : HasDerivAt (fun x => moment P x ^ r - x) (μ*r-1) 1 := by
    simpa [hone, Pi.sub_def] using
      (h.rpow_const (p := r) (Or.inl (show moment P 1 ≠ 0 by rw [hone]; norm_num))).sub
        (hasDerivAt_id' (1:ℝ))
  have he : ∀ᶠ x in 𝓝[≠] (1:ℝ), x ∈ Set.Ioo 0 a ∧ 0 < moment P x := by
    have hc : ContinuousAt (moment P) 1 := h.continuousAt
    exact (show ∀ᶠ x in 𝓝 (1:ℝ), x ∈ Set.Ioo 0 a ∧ 0 < moment P x from
      (eventually_mem_set.mpr (Ioo_mem_nhds (by norm_num : (0:ℝ)<1) ha)).and
        (hc.eventually (lt_mem_nhds (show (0:ℝ) < moment P 1 by rw [hone]; norm_num)))).filter_mono
      nhdsWithin_le_nhds
  have hpos := (hasDerivAt_iff_tendsto_slope.mp h).eventually
    (lt_mem_nhds (by linarith : 0 < μ))
  have hts := hasDerivAt_iff_tendsto_slope.mp hd
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · have hsmall := hts.eventually (gt_mem_nhds (show μ*r-1 < 0 by linarith))
    obtain ⟨x, ⟨⟨⟨hx,hp'⟩,hpos'⟩,hs'⟩,hgt'⟩ :=
      (((he.and hpos).and hsmall).filter_mono (nhdsGT_le_nhdsNE 1) |>.and
        (show ∀ᶠ x in 𝓝[>] (1:ℝ), 1 < x from self_mem_nhdsWithin)).exists
    rw [slope_def_field, hone] at hpos'
    rw [slope_def_field] at hs'
    simp only [hone,Real.one_rpow, sub_self,sub_zero] at hs'
    refine ⟨x,hx.1,hx.2,hp',?_,fun _ => ?_,fun hbad => by linarith⟩
    · have hltx := (div_lt_iff₀ (sub_pos.mpr hgt')).mp hs'
      rw [zero_mul] at hltx
      exact sub_neg.mp hltx
    · exact (sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hgt')).mp hpos')).le
  · have hlarge := hts.eventually (lt_mem_nhds (show 0 < μ*r-1 by linarith))
    obtain ⟨x, ⟨⟨⟨hx,hp'⟩,hpos'⟩,hs'⟩,hlt'⟩ :=
      (((he.and hpos).and hlarge).filter_mono (nhdsLT_le_nhdsNE 1) |>.and
        (show ∀ᶠ x in 𝓝[<] (1:ℝ), x < 1 from self_mem_nhdsWithin)).exists
    rw [slope_def_field, hone] at hpos'
    rw [slope_def_field] at hs'
    simp only [hone,Real.one_rpow, sub_self,sub_zero] at hs'
    refine ⟨x,hx.1,hx.2,hp',?_,fun hbad => by linarith,fun _ => ?_⟩
    · have hltx := (lt_div_iff_of_neg (sub_neg.mpr hlt')).mp hs'
      rw [zero_mul] at hltx
      exact sub_neg.mp hltx
    · have hltx := (lt_div_iff_of_neg (sub_neg.mpr hlt')).mp hpos'
      rw [zero_mul] at hltx
      exact (sub_neg.mp hltx).le

theorem tilt (P : PowerSeries ℝ) (μ a r : ℝ)
    (hp : ∀ i, 0 ≤ coeff i P) (h1 : HasSum (fun i => coeff i P) 1)
    (hm : HasSum (fun i : ℕ => (i:ℝ) * coeff i P) μ)
    (ha : 1 < a) (hs : Summable (fun i => coeff i P * a^i)) (hu : 1 < μ)
    (hr : μ*r ≠ 1) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ n k : ℕ,
      (μ*r < 1 → (k:ℝ) ≤ r*n) → (1 < μ*r → r*n ≤ (k:ℝ)) → coeff n (P^k) ≤ q^n := by
  obtain ⟨x,hx,hxa,hz,hb,hx1,hx2⟩ := sign_test P μ a r hp h1 hm ha hs hu hr
  have sm : Summable (fun i => coeff i P * x^i) :=
    .of_nonneg_of_le (fun i => mul_nonneg (hp i) (by positivity))
      (fun i => mul_le_mul_of_nonneg_left (_root_.pow_le_pow_left₀ hx.le hxa.le i) (hp i)) hs
  refine ⟨moment P x ^ r / x, by positivity, (div_lt_one hx).mpr hb, ?_⟩
  intro n k hk1 hk2
  rw [div_pow, le_div_iff₀ (by positivity : 0 < x^n)]
  refine (power_bound P hp hx sm k n).trans ?_
  rw [← Real.rpow_mul_natCast hz.le, ← Real.rpow_natCast (moment P x) k]
  rcases lt_or_gt_of_ne hr with h | h
  · exact Real.rpow_le_rpow_of_exponent_le (hx1 h) (hk1 h)
  · exact Real.rpow_le_rpow_of_exponent_ge hz (hx2 h) (hk2 h)

theorem concentration (P : PowerSeries ℝ) (μ a : ℝ)
    (hp : ∀ i, 0 ≤ coeff i P) (h1 : HasSum (fun i => coeff i P) 1)
    (hm : HasSum (fun i : ℕ => (i:ℝ) * coeff i P) μ)
    (ha : 1 < a) (hs : Summable (fun i => coeff i P * a^i)) (hu : 1 < μ) :
    ∀ δ : ℝ, 0 < δ → ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ n k : ℕ, 0 < n →
      δ ≤ |(k:ℝ) / n - 1/μ| → coeff n (P^k) ≤ q^n := by
  intro δ hδ
  have hu0 : 0 < μ := by linarith
  have he : μ * (1/μ) = 1 := by field_simp
  have hl : μ * (1/μ-δ) < 1 := by nlinarith
  have hr : 1 < μ * (1/μ+δ) := by nlinarith
  obtain ⟨q,hq,hql,hqt⟩ := tilt P μ a _ hp h1 hm ha hs hu hl.ne
  obtain ⟨p,hp0,hpl,hpt⟩ := tilt P μ a _ hp h1 hm ha hs hu hr.ne'
  refine ⟨max q p, hq.trans (le_max_left _ _), max_lt hql hpl, ?_⟩
  intro n k hn hnk
  have hn' : 0 < (n:ℝ) := by positivity
  rcases le_abs.mp hnk with h|h
  · exact (hpt n k (by intro h'; linarith) (fun _ => (le_div_iff₀ hn').mp (by linarith))).trans
      (_root_.pow_le_pow_left₀ hp0 (le_max_right _ _) _)
  · exact (hqt n k (fun _ => (div_le_iff₀ hn').mp (by linarith)) (by intro h'; linarith)).trans
      (_root_.pow_le_pow_left₀ hq (le_max_left _ _) _)

end OtterDeviation
end

noncomputable section
namespace OtterWeighted

open Filter Topology

theorem central (w : ℕ → ℝ) (c u : ℝ) (hu : 0 < u)
    (hw : Tendsto (fun k : ℕ => w k * (k:ℝ) ^ ((3:ℝ)/2)) atTop (𝓝 c))
    (ε : ℝ) (he : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → |(k:ℝ)/n - u| < δ →
      |w k * (n:ℝ) ^ ((3:ℝ)/2) - c / u ^ ((3:ℝ)/2)| < ε := by
  let s : ℝ := 3/2
  have ht : Tendsto (fun p : ℕ × ℝ => w p.1 * (p.1:ℝ) ^ s / p.2 ^ s)
      (atTop ×ˢ 𝓝 u) (𝓝 (c / u ^ s)) :=
    (hw.comp tendsto_fst).div (tendsto_snd.rpow_const (Or.inl hu.ne')) (by positivity)
  have he' := ht.eventually (Metric.ball_mem_nhds _ he)
  obtain ⟨pa,hpa,pb,hpb,hab⟩ := eventually_prod_iff.mp he'
  obtain ⟨K,hK⟩ := eventually_atTop.1 hpa
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.1 hpb
  refine ⟨min δ (u/2), by positivity, ?_⟩
  have hlarge : ∀ᶠ n : ℕ in atTop, (K:ℝ) ≤ u/2 * n :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < u/2)).eventually
      (eventually_ge_atTop _)
  filter_upwards [hlarge,eventually_ge_atTop 1] with n hn hn' k hk hkn
  have hnp : 0 < (n:ℝ) := by positivity
  have hkp : 0 < (k:ℝ) := by positivity
  have h1 := (abs_lt.mp (lt_min_iff.mp hkn).2).1
  have h2 : (K:ℝ) ≤ k := hn.trans ((le_div_iff₀ hnp).mp (by linarith))
  have h := hab (hK k (by exact_mod_cast h2)) (hd (by
    rw [Real.dist_eq]
    exact (lt_min_iff.mp hkn).1 : dist ((k:ℝ)/n) u < δ))
  change dist (w k * (k:ℝ)^s / ((k:ℝ)/n)^s) (c/u^s) < ε at h
  rw [Real.dist_eq,Real.div_rpow hkp.le hnp.le,div_div_eq_mul_div,
    mul_right_comm, mul_div_cancel_right₀ _ (by positivity : (k:ℝ)^s ≠ 0)] at h
  exact h

theorem weighted (p : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (c u : ℝ) (hu : 0 < u)
    (hw : Tendsto (fun k : ℕ => w k * (k:ℝ) ^ ((3:ℝ)/2)) atTop (𝓝 c))
    (hp : ∀ n k, 0 ≤ p n k)
    (hrow : Tendsto (fun n => ∑ k ∈ Finset.Icc 1 n, p n k) atTop (𝓝 u))
    (hcon : ∀ δ : ℝ, 0 < δ → ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ n k : ℕ, 0 < n →
      δ ≤ |(k:ℝ) / n - u| → p n k ≤ q^n) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, w k * p n k) * (n:ℝ)^((3:ℝ)/2))
      atTop (𝓝 (c/u^((3:ℝ)/2) * u)) := by
  let s : ℝ := 3/2
  let d := c/u^s
  obtain ⟨M,hM⟩ := hw.abs.bddAbove_range
  let C := |M| + |d|
  have hC : 0 ≤ C := by unfold C; positivity
  have hbound (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
      |w k * (n:ℝ)^s - d| ≤ C * (n:ℝ)^2 := by
    have hka : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    have hna : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hsp : 0 < s := by norm_num [s]
    have hmu : |w k * (k:ℝ)^s| ≤ M := hM (Set.mem_range_self k)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)^s)] at hmu
    have hwu : |w k| ≤ |M| :=
      (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow hka hsp.le)).trans
        (hmu.trans (le_abs_self M))
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^s)]
    unfold C
    rw [add_mul]
    refine add_le_add (mul_le_mul hwu ?_ (by positivity) (abs_nonneg _))
      (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hna))
    simpa using Real.rpow_le_rpow_of_exponent_le hna (by norm_num [s] : s ≤ (2:ℝ))
  have hmain := hrow.const_mul d
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  let η := ε/(4*(u+1))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,hd⟩ := central w c u hu hw η hη
  obtain ⟨q,hq,hql,hqt⟩ := hcon δ hδ
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 3 hq hql).const_mul C
  rw [mul_zero] at ht
  have hh := ht.eventually (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity))
  have hc := Metric.tendsto_nhds.mp hmain (ε/2) (by positivity)
  have hr := hrow.eventually (gt_mem_nhds (show u < u+1 by linarith))
  filter_upwards [hd,hh,hc,hr,eventually_ge_atTop 1] with n hn htail hmid hsum hn'
  refine lt_of_le_of_lt (dist_triangle _ (d * ∑ k ∈ Finset.Icc 1 n, p n k) _) ?_
  refine lt_of_le_of_lt (add_le_add_left ?_ _) (show ε/2 + dist (d * ∑ k ∈ Finset.Icc 1 n, p n k)
      (d * u) < ε by change dist (d * ∑ k ∈ Finset.Icc 1 n, p n k) (d * u) < ε/2 at hmid; linarith)
  rw [Real.dist_eq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 n, |w k * p n k * (n:ℝ)^s - d * p n k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 n, (η * p n k + C * (n:ℝ)^2 * q^n) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk1 := (Finset.mem_Icc.mp hk).1
      rw [mul_right_comm, ← sub_mul, abs_mul, abs_of_nonneg (hp n k)]
      rcases lt_or_ge |(k:ℝ)/n-u| δ with ht'|ht'
      · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (hn k hk1 ht').le (hp n k))
          (by positivity)
      · exact le_add_of_nonneg_of_le (mul_nonneg hη.le (hp n k))
          (mul_le_mul (hbound n k hn' hk1) (hqt n k hn' ht') (hp n k) (by positivity))
    _ ≤ ε/2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        Nat.card_Icc, Nat.add_sub_cancel]
      have hη' : η * (u+1) = ε/4 := by unfold η; field_simp
      change ∑ k ∈ Finset.Icc 1 n, p n k < u+1 at hsum
      have hfirst := (mul_le_mul_of_nonneg_left hsum.le hη.le).trans hη'.le
      change C * ((n:ℝ)^3 * q^n) < ε/4 at htail
      nlinarith only [hfirst,htail]

end OtterWeighted
end

namespace OtterLimit
open Filter Topology PowerSeries Otter

private theorem scale_identity (μ : ℝ) (hμ : 0 < μ) :
    (1 / Real.sqrt (2*Real.pi)) / (1 / μ) ^ ((3:ℝ)/2) * (1 / μ) =
      Real.sqrt (μ / (2*Real.pi)) := by
  rw [Real.sqrt_div hμ.le, Real.div_rpow (by norm_num) hμ.le, Real.one_rpow]
  rw [show (3:ℝ)/2 = (1:ℝ)/2 + 1 by norm_num,Real.rpow_add hμ,Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  field_simp

theorem transfer (t : ℕ → ℕ) (ht0 : t 0 = 0) (ht1 : t 1 = 1)
    (ht : ∀ n : ℕ, n * t (n+1) =
      ∑ j ∈ Finset.range n, (∑ i ∈ (j+1).divisors, i * t i) * t (n-j))
    (ρ μ : ℝ) (hr : 0 < ρ) (hl : 1 < μ) (hu : μ < 2)
    (hu0 : ∀ n, 0 ≤ coeff n (U t)) (hz : coeff 0 (U t) = 0)
    (hex : ∃ r : ℝ, ρ < r ∧ Summable (fun n => coeff n (U t) * r ^ n))
    (hs : HasSum (fun n => Real.exp 1 * coeff n (U t) * ρ ^ n) 1)
    (hm : HasSum (fun n : ℕ => (n : ℝ) * (Real.exp 1 * coeff n (U t) * ρ ^ n)) μ) :
    Tendsto (fun n : ℕ => (t n:ℝ)*ρ^n*(n:ℝ)^((3:ℝ)/2)) atTop
      (𝓝 (Real.sqrt (μ / (2*Real.pi)))) := by
  let P := PowerSeries.C (Real.exp 1) * rescale ρ (U t)
  have he (n : ℕ) : coeff n P = Real.exp 1 * coeff n (U t) * ρ^n := by
    unfold P
    rw [coeff_C_mul, coeff_rescale]; ring
  have hn (n : ℕ) : 0 ≤ coeff n P := by
    rw [he]; have := hu0 n; positivity
  have hp0 : constantCoeff P = 0 := by
    rw [← coeff_zero_eq_constantCoeff, he, hz, mul_zero, zero_mul]
  have hsum : HasSum (fun n => coeff n P) 1 := hs.congr_fun he
  have hmean : HasSum (fun n : ℕ => (n:ℝ) * coeff n P) μ :=
    hm.congr_fun (fun n => by rw [he])
  obtain ⟨r,hrr,sa⟩ := hex
  have ha : 1 < r/ρ := (one_lt_div hr).mpr hrr
  have sm : Summable (fun i => coeff i P * (r/ρ)^i) := by
    refine (sa.mul_left (Real.exp 1)).congr ?_
    intro i
    rw [he, div_pow]
    field_simp
  have hrenew := OtterRenew.renewal P μ hp0 hn hsum hmean hl hu
  have hp : 0 < μ := by linarith
  have hh := OtterWeighted.weighted (fun n k => coeff n (P^k)) _ _ (1/μ) (by positivity)
    OtterStir.stir (fun n k => OtterDeviation.pow_nonneg P hn k n)
    hrenew (OtterDeviation.concentration P μ (r/ρ) hn hsum hmean ha sm hl)
  rw [scale_identity μ (by linarith)] at hh
  have htz : constantCoeff (trees t) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, trees, coeff_mk, ht0, Nat.cast_zero]
  have huz : constantCoeff (U t) = 0 := by rwa [← coeff_zero_eq_constantCoeff]
  have hc := OtterLag.lagrange (trees t) (U t) htz huz (tree_equation t ht0 ht1 ht)
  refine hh.congr' ?_
  filter_upwards with n
  have hlc := hc n
  rw [trees, coeff_mk] at hlc
  rw [hlc]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [P]
  rw [mul_pow, ← map_pow, ← map_pow, coeff_C_mul, coeff_rescale]
  field_simp

end OtterLimit

namespace Otter
open PowerSeries
noncomputable section
open Finset
namespace Numeric
def weight (t : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ n.properDivisors, i * t i
def recur (t : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ range n, (∑ i ∈ (j+1).divisors, i * t i) * t (n-j)
def table (n : ℕ) := ([0, 1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766, 12486, 32973, 87811, 235381, 634847, 1721159, 4688676, 12826228, 35221832, 97055181, 268282855, 743724984, 2067174645, 5759636510, 16083734329, 45007066269, 126186554308, 354426847597, 997171512998, 2809934352700, 7929819784355, 22409533673568, 63411730258053, 179655930440464, 509588049810620, 1447023384581029, 4113254119923150, 11703780079612453, 33333125878283632, 95020085893954917, 271097737169671824, 774088023431472074, 2212039245722726118] : List ℕ).getD n 0
def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total f k + f k

def block (t : ℕ → ℕ) (j N : ℕ) : ℕ :=
  total (fun i => if j % (i+1) = 0 then (i+1)*t (i+1) else 0) N

def recTest (n : ℕ) := total (fun j => block table (j+1) (j+1) * table (n-j)) n

def coef (n : ℕ) := block table n (n-1)
def pack (w : ℕ → ℕ) (a : ℕ) :=
  total (fun i => w i * a ^ i * 100000000 ^ (84 - i)) 84
def ww (i : ℕ) := coef i * (Nat.factorial 84 / i)
def base := (100000000 : ℕ) ^ 84

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem recVerified : ∀ i : Fin 42, i.val * table (i.val+1) = recTest i.val := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem polyVerified :
    10^9 * pack ww 33832185 ≤ 83757600 * Nat.factorial 84 * base ∧
    83757595 * Nat.factorial 84 * base ≤ 10^9 * pack ww 33832187 ∧
    216004540 * base ≤ 10^9 * pack coef 33832185 ∧
    10^9 * pack coef 33832187 ≤ 216004595 * base := by
  decide +kernel

theorem total_eq (f : ℕ → ℕ) (n) : total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, sum_range_succ]

theorem block_eq (t : ℕ → ℕ) (j N : ℕ) :
    block t j N = ∑ i ∈ (Ico 1 (N+1)).filter (· ∣ j), i*t i := by
  rw [block, total_eq, sum_filter]
  apply sum_bij' (fun i _ => i+1) (fun i _ => i-1)
  · simp only [mem_range]; intros; omega
  · simp only [mem_Ico]; intros; omega
  · intros; simp only [Nat.dvd_iff_mod_eq_zero]
  · simp only [mem_range, mem_Ico]; intros; omega
  · simp only [mem_range, mem_Ico]; intros; omega

theorem rt_eq (n : ℕ) : recTest n = recur table n := by
  rw [recTest, total_eq, recur]
  apply sum_congr rfl
  intro j hj
  rw [block_eq]
  have hdiv : ((Ico 1 (j+1+1)).filter (· ∣ j+1)) = (j+1).divisors := by
    ext i
    simp only [mem_filter, mem_Ico, Nat.mem_divisors]
    constructor
    · exact fun h => ⟨h.2, by omega⟩
    · intro h
      have := Nat.le_of_dvd (by omega : 0 < j+1) h.1
      have := Nat.pos_of_dvd_of_pos h.1 (by omega)
      exact ⟨by omega, h.1⟩
  rw [hdiv]

theorem tab_eq {t : ℕ → ℕ} (ht0 : t 0 = 0) (ht1 : t 1 = 1)
    (ht : ∀ n : ℕ, n * t (n+1) = recur t n) (n : ℕ) (hn : n ≤ 42) :
    t n = table n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [ht0]; rfl
    | succ m =>
      by_cases hm : m = 0
      · subst m; rw [ht1]; rfl
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < m)
      have tv : m * table (m+1) = recTest m := recVerified ⟨m,by omega⟩
      rw [ht, tv, rt_eq, recur, recur]
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      rw [ih (m-j) (by omega) (by omega)]
      congr 1
      apply sum_congr rfl
      intro i hi
      have : i ≤ j+1 := Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hi).1
      rw [ih i (by omega) (by omega)]

theorem le_half {i n : ℕ} (hi : i ∈ n.properDivisors) : i * 2 ≤ n := by
  obtain ⟨⟨k, hk⟩, hlt⟩ := Nat.mem_properDivisors.mp hi
  have : 2 ≤ k := by
    by_contra! hk'
    have h1 := Nat.mul_le_mul_left i (show k ≤ 1 by omega)
    rw [mul_one] at h1
    omega
  exact hk.symm ▸ (Nat.mul_le_mul_left i this)

theorem coef_eq {t : ℕ → ℕ} (he : ∀ n ≤ 42, t n = table n) (n) (hn : n < 84) :
    coef n = weight t n := by
  by_cases hn0 : n = 0
  · subst n; simp [coef, block, total, weight]
  rw [coef, block_eq, Nat.sub_add_cancel (by omega), weight, ← Nat.properDivisors]
  apply sum_congr rfl
  intro i hi
  have := le_half hi
  rw [he i (by omega)]

theorem pack_eq (w : ℕ → ℕ) (a : ℕ) :
    (pack w a : ℝ) = base * ∑ i ∈ range 84, (w i : ℝ) * ((a : ℝ) / 100000000) ^ i := by
  rw [pack, total_eq, Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  have h : (100000000:ℝ)^84 = 100000000^(84-i) * 100000000^i := by
    rw [← pow_add, Nat.sub_add_cancel (mem_range.mp hi).le]
  simp only [base, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_pow]
  rw [h]
  field_simp

theorem ww_eq {t : ℕ → ℕ} (he : ∀ n ≤ 42, t n = table n) (n) (hn : n < 84) :
    (ww n : ℝ) = (Nat.factorial 84 : ℝ) * h t n := by
  rw [ww, coef_eq he n hn, Nat.cast_mul, h, ← weight]
  by_cases hz : n = 0
  · simp [hz]
  have hd := Nat.dvd_factorial (Nat.pos_of_ne_zero hz) hn.le
  rw [Nat.cast_div hd (by positivity : (n : ℝ) ≠ 0)]
  ring

def part (w : ℕ → ℝ) (x : ℝ) : ℝ := ∑ i ∈ range 84, w i * x ^ i

theorem ww_pack {t : ℕ → ℕ} (he : ∀ n ≤ 42, t n = table n) (a : ℕ) :
    (pack ww a : ℝ) = base * (Nat.factorial 84 : ℝ) * part (h t) (a / 100000000) := by
  rw [pack_eq, mul_assoc, part]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  exact fun i hi => by rw [ww_eq he i (mem_range.mp hi), mul_assoc]

theorem cf_pack {t : ℕ → ℕ} (he : ∀ n ≤ 42, t n = table n) (a : ℕ) :
    (pack coef a : ℝ) = base * part (fun n => (weight t n : ℝ)) (a / 100000000) := by
  rw [pack_eq, part]
  congr 1
  apply sum_congr rfl
  exact fun i hi => by rw [coef_eq he i (mem_range.mp hi)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem polynomials {t : ℕ → ℕ} (he : ∀ n ≤ 42, t n = table n) :
    part (h t) 0.33832185 ≤ 0.083757600 ∧
    0.083757595 ≤ part (h t) 0.33832187 ∧
    0.216004540 ≤ part (fun n => (weight t n : ℝ)) 0.33832185 ∧
    part (fun n => (weight t n : ℝ)) 0.33832187 ≤ 0.216004595 := by
  have hp := polyVerified
  have aux : ∀ x y : ℕ, x ≤ y → (x:ℝ) ≤ y := fun _ _ h => by exact_mod_cast h
  obtain ⟨ha,hb,hc,hd⟩ := hp
  replace ha := aux _ _ ha
  replace hb := aux _ _ hb
  replace hc := aux _ _ hc
  replace hd := aux _ _ hd
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ww_pack he, cf_pack he] at ha hb hc hd
  norm_num [show (33832185:ℝ) / 100000000 = 0.33832185 by norm_num,
    show (33832187:ℝ) / 100000000 = 0.33832187 by norm_num] at ha hb hc hd
  have hb0 : (0:ℝ) < base := by unfold base; positivity
  have hf0 : (0:ℝ) < Nat.factorial 84 := by positivity
  refine ⟨?_,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (mul_pos hb0 hf0); linarith only [ha]
  · apply le_of_mul_le_mul_left _ (mul_pos hb0 hf0); linarith only [hb]
  · apply le_of_mul_le_mul_left _ hb0; linarith only [hc]
  · apply le_of_mul_le_mul_left _ hb0; linarith only [hd]

def env (n : ℕ) := (n : ℝ)^2 * 0.68^n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem env_tail (k : ℕ) :
    env (k+84) ≤ (0.0000000005:ℝ) * 0.75^k := by
  induction k with
  | zero => norm_num [env]
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num))
    rw [show k+1+84=k+84+1 by omega, env, env, pow_succ (0.68:ℝ)]
    have h : (84:ℝ) ≤ ↑(k+84) := by norm_cast; omega
    rw [Nat.cast_add (k+84), Nat.cast_one, ← mul_assoc, mul_right_comm, mul_right_comm _ _ (0.75:ℝ)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [sq_nonneg ((↑(k+84):ℝ)-84)]

theorem env_bound : HasSum (fun k : ℕ => (0.0000000005:ℝ) * 0.75^k) 0.000000002 := by
  convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 0.75) (by norm_num)).mul_left
    (0.0000000005:ℝ) using 1 <;> first | rfl | norm_num

theorem env_summable : Summable env := by
  exact (summable_nat_add_iff 84).mp (Summable.of_nonneg_of_le
    (fun n => by unfold env; positivity) env_tail env_bound.summable)

theorem weight_bound {t : ℕ → ℕ} (ht : ∀ i, t (i+1) ≤ 4 ^ i) (n) :
    weight t n ≤ n^2 * 2^n := by
  have hc : n.properDivisors.card ≤ n := by
    apply le_trans (card_le_card (show n.properDivisors ⊆ range n from
      fun _ hi => mem_range.mpr (Nat.mem_properDivisors.mp hi).2))
    exact (card_range _).le
  calc
    _ ≤ ∑ _i ∈ n.properDivisors, n * 2^n := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hd,hlt⟩ := Nat.mem_properDivisors.mp hi
      have hh := le_half hi
      have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
      apply Nat.mul_le_mul hlt.le
      cases i with
      | zero => omega
      | succ i =>
        apply le_trans (ht i)
        rw [show (4:ℕ) = 2^2 by rfl, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
    _ = n.properDivisors.card * (n * 2^n) := by simp
    _ ≤ n^2 * 2^n := by rw [sq, mul_assoc]; exact Nat.mul_le_mul_right _ hc

theorem h_bounds (t : ℕ → ℕ) (n) : 0 ≤ h t n ∧ h t n ≤ weight t n := by
  rw [h, ← weight]
  constructor
  · positivity
  · by_cases hn : n = 0
    · simp [hn]
    apply div_le_self (by positivity)
    exact_mod_cast Nat.pos_of_ne_zero hn

theorem w_bound {t : ℕ → ℕ} (ht : ∀ i, t (i+1) ≤ 4 ^ i) {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 0.34) (n : ℕ) : weight t n * x ^ n ≤ env n := by
  have hu : (weight t n : ℝ) ≤ (n:ℝ)^2 * 2^n := by exact_mod_cast weight_bound ht n
  apply le_trans (mul_le_mul_of_nonneg_right hu (pow_nonneg hx n))
  rw [mul_assoc, ← mul_pow, env]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) n) (by positivity)

theorem trunc {t : ℕ → ℕ} (ht : ∀ i, t (i+1) ≤ 4 ^ i) (w : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ weight t i) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 0.34) :
    part w x ≤ ∑' i, w i * x ^ i ∧ ∑' i, w i * x ^ i ≤ part w x + 0.000000002 := by
  have hn : ∀ i, 0 ≤ w i * x ^ i := fun i => mul_nonneg (hw i).1 (pow_nonneg hx i)
  have he : ∀ i, w i * x ^ i ≤ env i := fun i =>
    (mul_le_mul_of_nonneg_right (hw i).2 (pow_nonneg hx i)).trans (w_bound ht hx hx' i)
  have hs := Summable.of_nonneg_of_le hn he env_summable
  rw [← hs.sum_add_tsum_nat_add 84, part]
  refine ⟨le_add_of_nonneg_right (tsum_nonneg (fun i => hn _)), add_le_add le_rfl ?_⟩
  rw [← env_bound.tsum_eq]
  exact ((summable_nat_add_iff 84).mpr hs).tsum_le_tsum (fun i => (he _).trans (env_tail i))
    env_bound.summable

def series (t : ℕ → ℕ) (x : ℝ) := ∑' i, h t i * x ^ i
def mean (t : ℕ → ℕ) (x : ℝ) := 1 + ∑' i, (weight t i : ℝ) * x ^ i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exp_left {x : ℝ} (hx : x ≤ 0.083757602) :
    0.33832185 * Real.exp 1 * Real.exp x ≤ 1 := by
  have he := (abs_le.mp (Real.exp_bound (by norm_num : |(0.083757602 : ℝ)| ≤ 1)
    (show 0 < 8 by decide))).2
  norm_num [sum_range_succ, Nat.factorial] at he
  apply le_trans (b := 0.33832185 * 2.7182818286 * Real.exp 0.083757602)
  · gcongr
    exact Real.exp_one_lt_d9.le
  · linarith only [he]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exp_right {x : ℝ} (hx : 0.083757595 ≤ x) :
    1 ≤ 0.33832187 * Real.exp 1 * Real.exp x := by
  have he := (abs_le.mp (Real.exp_bound (by norm_num : |(0.083757595 : ℝ)| ≤ 1)
    (show 0 < 8 by decide))).1
  norm_num [sum_range_succ, Nat.factorial] at he
  apply le_trans (b := 0.33832187 * 2.7182818283 * Real.exp 0.083757595)
  · linarith only [he]
  · gcongr
    exact Real.exp_one_gt_d9.le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem root {t : ℕ → ℕ} (ht : ∀ i, t (i+1) ≤ 4 ^ i) (he : ∀ n ≤ 42, t n = table n) :
    ∃ x ∈ Set.Icc (0.33832185:ℝ) 0.33832187,
      x * Real.exp 1 * Real.exp (series t x) = 1 ∧
      1.216004540 ≤ mean t x ∧ mean t x ≤ 1.216004597 := by
  have hc : ContinuousOn (series t) (Set.Icc (0.33832185:ℝ) 0.33832187) := by
    refine continuousOn_tsum (f := fun i x => h t i * x ^ i) (fun i => by fun_prop)
      env_summable ?_
    intro i x hx
    obtain ⟨hl,hu⟩ := hx
    have hx0 : 0 ≤ x := by linarith
    have hp := h_bounds t i
    rw [Real.norm_of_nonneg (mul_nonneg hp.1 (pow_nonneg hx0 _))]
    exact (mul_le_mul_of_nonneg_right hp.2 (pow_nonneg hx0 _)).trans (w_bound ht hx0 (by linarith) _)
  have hc' : ContinuousOn (fun x => x * Real.exp 1 * Real.exp (series t x))
      (Set.Icc (0.33832185:ℝ) 0.33832187) :=
    (continuousOn_id.mul continuousOn_const).mul hc.rexp
  obtain ⟨ha,hb,hc,hd⟩ := polynomials he
  have hl := (trunc ht _ (h_bounds t) (by norm_num : (0:ℝ) ≤ 0.33832185) (by norm_num)).2
  have hu := (trunc ht _ (h_bounds t) (by norm_num : (0:ℝ) ≤ 0.33832187) (by norm_num)).1
  obtain ⟨x,hx,hx1⟩ := intermediate_value_Icc (by norm_num) hc'
    (show (1:ℝ) ∈ Set.Icc _ _ from ⟨exp_left (by unfold series; linarith only [ha,hl]),
      exp_right (hb.trans hu)⟩)
  refine ⟨x,hx,hx1,?_⟩
  obtain ⟨hxl,hxu⟩ := hx
  have hx0 : 0 ≤ x := by linarith
  obtain ⟨l,u⟩ := trunc ht (fun i => (weight t i : ℝ))
    (fun i => ⟨by positivity,le_rfl⟩) hx0 (by linarith)
  have hmono : MonotoneOn (part (fun i => (weight t i : ℝ))) (Set.Ici 0) := by
    intro a ha b hb hab
    have ha0 : 0 ≤ a := ha
    unfold part
    gcongr
  have l' := (hc.trans (hmono (by norm_num) hx0 hxl)).trans l
  have u' := (hmono hx0 (by norm_num) hxu).trans hd
  unfold mean
  constructor <;> linarith only [l',u',u]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem numeric {ρ μ : ℝ} (hl : 0.33832185 ≤ ρ) (hr : ρ ≤ 0.33832187)
    (hu : 1.216004540 ≤ μ) (hv : μ ≤ 1.216004597) :
    2.955765 ≤ 1 / ρ ∧ 1 / ρ < 2.955766 ∧
    0.664861 ≤ Real.sqrt (μ / (2 * Real.pi)) / (1 - ρ) ∧
    Real.sqrt (μ / (2 * Real.pi)) / (1 - ρ) < 0.664862 := by
  have h0 : 0 < ρ := by linarith
  have h1 : 0 < 1 - ρ := by linarith
  have hμ : 0 < μ := by linarith
  refine ⟨(le_div_iff₀ h0).mpr (by linarith),
    (div_lt_iff₀ h0).mpr (by linarith), ?_, ?_⟩
  · rw [le_div_iff₀ h1, Real.le_sqrt (by positivity) (by positivity),
      le_div_iff₀ (by positivity)]
    calc
      _ ≤ (0.664861 * (1 - 0.33832185))^2 * (2 * (3.14159265358979323847:ℝ)) := by
        gcongr
        exact Real.pi_lt_d20.le
      _ ≤ μ := by linarith
  · rw [div_lt_iff₀ h1, Real.sqrt_lt (by positivity) (by positivity),
      div_lt_iff₀ (by positivity)]
    calc
      μ < ((0.664862:ℝ) * (1 - 0.33832187))^2 * (2 * 3.14159265358979323846) := by linarith
      _ ≤ _ := by
        gcongr
        exact Real.pi_gt_d20.le

theorem power_mul {F G : PowerSeries ℝ} {a b x : ℝ}
    (hf : HasSum (fun n => coeff n F * x ^ n) a)
    (hg : HasSum (fun n => coeff n G * x ^ n) b) :
    HasSum (fun n => coeff n (F*G) * x ^ n) (a*b) := by
  have hn := hf.summable.norm
  have hm := hg.summable.norm
  have hz := summable_sum_mul_antidiagonal_of_summable_mul (summable_mul_of_summable_norm hn hm)
  have he := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hn hm
  rw [hf.tsum_eq, hg.tsum_eq] at he
  rw [he]
  refine hz.hasSum.congr_fun ?_
  intro n
  rw [coeff_mul, sum_mul]
  apply sum_congr rfl
  intro ij hij
  have hi : ij.1 + ij.2 = n := HasAntidiagonal.mem_antidiagonal.mp hij
  rw [← hi, pow_add]
  ring

theorem hSub (t : ℕ → ℕ) : HasSubst (remSeries t) := by
  apply HasSubst.of_constantCoeff_zero
  change PowerSeries.constantCoeff (remSeries t) = 0
  rw [← coeff_zero_eq_constantCoeff_apply, remSeries, coeff_mk, h]
  simp

theorem pow_eval {t : ℕ → ℕ} {u x : ℝ}
    (ht : HasSum (fun n => h t n * x ^ n) u) (k : ℕ) :
    HasSum (fun n => coeff n (remSeries t ^ k) * x ^ n) (u ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    apply (hasSum_ite_eq 0 (1:ℝ)).congr_fun
    intro n
    rw [coeff_one]
    split <;> simp_all
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact power_mul ih (by simpa only [remSeries,coeff_mk] using ht)

theorem pow_nn (t : ℕ → ℕ) (k n : ℕ) : 0 ≤ coeff n (remSeries t ^ k) := by
  induction k generalizing n with
  | zero => rw [pow_zero, coeff_one]; split <;> simp
  | succ k ih =>
    rw [pow_succ, coeff_mul]
    refine sum_nonneg (fun i _ => mul_nonneg (ih _) ?_)
    rw [remSeries, coeff_mk, h]
    positivity

theorem exp_nn (k : ℕ) : 0 ≤ coeff k (PowerSeries.exp ℝ) := by
  rw [coeff_exp]
  push_cast
  positivity

theorem pos_U (t : ℕ → ℕ) (n) : 0 ≤ coeff n (U t) := by
  cases n with
  | zero => rw [U, coeff_zero_X_mul]
  | succ n =>
    rw [U, coeff_succ_X_mul, coeff_subst' (hSub t)]
    apply finsum_nonneg
    intro d
    exact mul_nonneg (exp_nn d) (pow_nn t d n)

theorem sum_interchange {f : ℕ → ℕ → ℝ} {a : ℝ} {b : ℕ → ℝ}
    (hn : ∀ i j, 0 ≤ f i j) (hf : ∀ k, HasSum (f k) (b k)) (hb : HasSum b a) :
    HasSum (fun n => ∑' k, f k n) a := by
  have he : HasSum (fun k : ℕ => ∑' n, f k n) a := hb.congr_fun (fun k => (hf k).tsum_eq)
  have hs : Summable (Function.uncurry f) :=
    (summable_prod_of_nonneg (fun p => hn p.1 p.2)).mpr ⟨fun k => (hf k).summable, he.summable⟩
  have hs' : Summable (fun kn : ℕ × ℕ => f kn.2 kn.1) :=
    hs.comp_injective (Equiv.prodComm ℕ ℕ).injective
  exact hs'.prod.hasSum_iff.mpr (hs.tsum_comm.trans he.tsum_eq)

theorem sub_coeff (t : ℕ → ℕ) (n : ℕ) (x : ℝ) :
    coeff n ((PowerSeries.exp ℝ).subst (remSeries t)) * x ^ n =
      ∑' k, (coeff k (PowerSeries.exp ℝ) • coeff n (remSeries t ^ k)) * x ^ n := by
  rw [coeff_subst' (hSub t), tsum_mul_right]
  exact congrArg (· * x ^ n) (tsum_eq_finsum
    (coeff_subst_finite' (hSub t) (PowerSeries.exp ℝ) n)).symm

theorem exp_scalar (k : ℕ) (u : ℝ) :
    coeff k (PowerSeries.exp ℝ) * u ^ k = u ^ k / k.factorial := by
  rw [coeff_exp]
  push_cast
  ring

theorem evalD {t : ℕ → ℕ} {u x : ℝ} (hx : 0 ≤ x)
    (ht : HasSum (fun n => h t n * x ^ n) u) :
    HasSum (fun n => coeff n ((PowerSeries.exp ℝ).subst (remSeries t)) * x ^ n)
      (Real.exp u) := by
  let f (k n : ℕ) := (coeff k (PowerSeries.exp ℝ) • coeff n (remSeries t ^ k)) * x ^ n
  have hr (k : ℕ) : HasSum (f k) (u ^ k / k.factorial) := by
    rw [← exp_scalar]
    refine ((pow_eval ht k).mul_left (coeff k (PowerSeries.exp ℝ))).congr_fun ?_
    intro i
    simp only [f, smul_eq_mul, mul_assoc]
  have hn : ∀ i j, 0 ≤ f i j := fun i j =>
    mul_nonneg (mul_nonneg (exp_nn i) (pow_nn t i j)) (pow_nonneg hx j)
  rw [Real.exp_eq_exp_ℝ]
  exact (sum_interchange hn hr (NormedSpace.expSeries_div_hasSum_exp u)).congr_fun
    (fun n => sub_coeff t n x)

theorem evalU {t : ℕ → ℕ} {u x : ℝ} (hx : 0 ≤ x)
    (ht : HasSum (fun n => h t n * x ^ n) u) :
    HasSum (fun n => coeff n (U t) * x ^ n) (x * Real.exp u) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [U, coeff_zero_X_mul, sum_range_one, zero_mul, sub_zero, coeff_succ_X_mul]
  apply ((evalD hx ht).mul_left x).congr_fun
  intro n
  rw [pow_succ]
  ring

theorem coeff_Xderiv (F : PowerSeries ℝ) (n : ℕ) :
    coeff n (X * derivative ℝ F) = n * coeff n F := by
  cases n with
  | zero => simp [coeff_zero_X_mul]
  | succ n => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one, mul_comm]

theorem der_formula (t : ℕ → ℕ) :
    X * derivative ℝ (U t) = U t + U t * (X * derivative ℝ (remSeries t)) := by
  unfold U
  rw [Derivation.leibniz, derivative_X, derivative_subst (hSub t), derivative_exp]
  simp only [smul_eq_mul]
  ring

theorem hs (t : ℕ → ℕ) (hb : ∀ i, t (i+1) ≤ 4 ^ i) {x : ℝ} (hx : 0 ≤ x)
    (hx' : x ≤ 0.34) : HasSum (fun n => h t n * x ^ n) (series t x) :=
  (Summable.of_nonneg_of_le (fun i => mul_nonneg (h_bounds t i).1 (pow_nonneg hx _))
    (fun i => (mul_le_mul_of_nonneg_right (h_bounds t i).2 (pow_nonneg hx _)).trans
      (w_bound hb hx hx' _)) env_summable).hasSum

theorem ws (t : ℕ → ℕ) (hb : ∀ i, t (i+1) ≤ 4 ^ i) {x : ℝ} (hx : 0 ≤ x)
    (hx' : x ≤ 0.34) :
    HasSum (fun n => coeff n (X * derivative ℝ (remSeries t)) * x ^ n)
      (∑' i, (weight t i : ℝ) * x ^ i) := by
  have hw := Summable.of_nonneg_of_le (fun i => by positivity) (w_bound hb hx hx') env_summable
  refine hw.hasSum.congr_fun ?_
  intro n
  rw [coeff_Xderiv, remSeries, coeff_mk, h, ← weight]
  by_cases hn : n = 0
  · simp [hn, weight]
  · field_simp

end Numeric

open Numeric in
theorem parameters (t : ℕ → ℕ) (ht0 : t 0 = 0) (ht1 : t 1 = 1)
    (ht : ∀ n : ℕ, n * t (n+1) =
      ∑ j ∈ Finset.range n, (∑ i ∈ (j+1).divisors, i * t i) * t (n-j))
    (hb : ∀ n : ℕ, t (n+1) ≤ 4 ^ n) :
    ∃ ρ μ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 1 < μ ∧ μ < 2 ∧
      (∀ n, 0 ≤ coeff n (U t)) ∧ coeff 0 (U t) = 0 ∧
      (∃ r : ℝ, ρ < r ∧ Summable (fun n => coeff n (U t) * r ^ n)) ∧
      HasSum (fun n => Real.exp 1 * coeff n (U t) * ρ ^ n) 1 ∧
      HasSum (fun n : ℕ => (n : ℝ) * (Real.exp 1 * coeff n (U t) * ρ ^ n)) μ ∧
      2.955765 ≤ 1 / ρ ∧ 1 / ρ < 2.955766 ∧
      0.664861 ≤ Real.sqrt (μ / (2 * Real.pi)) / (1 - ρ) ∧
      Real.sqrt (μ / (2 * Real.pi)) / (1 - ρ) < 0.664862 := by
  have he := tab_eq ht0 ht1 ht
  obtain ⟨x,⟨hl,hr⟩,hx1,hu,hv⟩ := root hb he
  have hx : 0 < x := by linarith
  have hx' : x ≤ 0.34 := by linarith
  refine ⟨x, mean t x, hx, by linarith, by linarith, by linarith, pos_U t,
    coeff_zero_X_mul _, ⟨0.34, by linarith, (evalU (by norm_num : (0:ℝ) ≤ 0.34)
      (hs t hb (by norm_num) le_rfl)).summable⟩, ?_, ?_, numeric hl hr hu hv⟩
  · have hh := (evalU hx.le (hs t hb hx.le hx')).mul_left (Real.exp 1)
    rw [← mul_assoc, mul_comm (Real.exp 1) x, hx1] at hh
    exact hh.congr_fun (fun i => mul_assoc _ _ _)
  · have hf := evalU hx.le (hs t hb hx.le hx')
    have hg := power_mul hf (ws t hb hx.le hx')
    have hm := (hf.add hg).mul_left (Real.exp 1)
    have hsx : Real.exp 1 * (x * Real.exp (series t x)) = 1 := by rw [← mul_assoc, mul_comm (Real.exp 1) x, hx1]
    rw [mul_add, ← mul_assoc (Real.exp 1) (x * _), hsx, one_mul] at hm
    refine hm.congr_fun ?_
    intro n
    rw [← add_mul, ← map_add, ← der_formula, coeff_Xderiv]
    ring

end
end Otter

namespace Otter
theorem asymptotic (a t : ℕ → ℕ) (ht0 : t 0 = 0) (ht1 : t 1 = 1)
    (ht : ∀ n : ℕ, n * t (n+1) =
      ∑ j ∈ Finset.range n, (∑ i ∈ (j+1).divisors, i * t i) * t (n-j))
    (hb : ∀ n : ℕ, t (n+1) ≤ 4 ^ n)
    (ha : ∀ n : ℕ, 1 ≤ n → a n + (n-1) = ∑ i ∈ Finset.range n, t (i+1)) :
    ∃ c d : ℝ, 0.664861 ≤ c ∧ c < 0.664862 ∧ 2.955765 ≤ d ∧ d < 2.955766 ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n => c * d ^ n * (n : ℝ) ^ (-(3 : ℝ) / 2)) := by
  obtain ⟨ρ,μ,hr,hr1,hl,hu,hu0,hz,hex,hs,hm,hd,hd',hc,hc'⟩ :=
    parameters t ht0 ht1 ht hb
  exact ⟨_,_,hc,hc',hd,hd', OtterStir.cumulative t a μ ρ hl hr hr1 ha
    (OtterLimit.transfer t ht0 ht1 ht ρ μ hr hl hu hu0 hz hex hs hm)⟩

end Otter

namespace Otter

open OMA.S_oeis_a199812

/-- Forest representation of rooted trees: `nil` is the single-vertex tree, and
`cons c r` attaches child `c` to the root of `r`. -/
inductive FTree : Type
  | nil : FTree
  | cons : FTree → FTree → FTree
  deriving DecidableEq

/-- Number of vertices of the rooted tree represented by `f`. -/
def FTree.weight : FTree → ℕ
  | .nil => 1
  | .cons c r => c.weight + r.weight

lemma FTree.weight_pos : ∀ f : FTree, 1 ≤ f.weight
  | .nil => le_rfl
  | .cons c r => by
      simp only [FTree.weight]
      have hc := c.weight_pos
      have hr := r.weight_pos
      omega

/-- Prefix-free binary code of `f`, of length `2 * f.weight - 1`, always ending in `false`. -/
def FTree.code : FTree → List Bool
  | .nil => [false]
  | .cons c r => true :: (c.code ++ r.code)

lemma FTree.code_length : ∀ f : FTree, f.code.length = 2 * f.weight - 1
  | .nil => rfl
  | .cons c r => by
      simp only [FTree.code, FTree.weight, List.length_cons, List.length_append,
        c.code_length, r.code_length]
      have hc := c.weight_pos
      have hr := r.weight_pos
      omega

lemma FTree.code_prefix_free : ∀ (f₁ f₂ : FTree) (s₁ s₂ : List Bool),
    f₁.code ++ s₁ = f₂.code ++ s₂ → f₁ = f₂ ∧ s₁ = s₂
  | .nil, .nil, s₁, s₂, h => by
      simp only [FTree.code, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      exact ⟨rfl, h⟩
  | .nil, .cons _ _, _, _, h => by
      simp only [FTree.code, List.cons_append, List.nil_append, List.cons.injEq] at h
      exact absurd h.1 (by decide)
  | .cons _ _, .nil, _, _, h => by
      simp only [FTree.code, List.cons_append, List.nil_append, List.cons.injEq] at h
      exact absurd h.1 (by decide)
  | .cons c₁ r₁, .cons c₂ r₂, s₁, s₂, h => by
      simp only [FTree.code, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      have h1 := FTree.code_prefix_free c₁ c₂ (r₁.code ++ s₁) (r₂.code ++ s₂) h
      have h2 := FTree.code_prefix_free r₁ r₂ s₁ s₂ h1.2
      exact ⟨by rw [h1.1, h2.1], h2.2⟩

lemma FTree.code_injective : Function.Injective FTree.code := by
  intro f₁ f₂ h
  have h' : f₁.code ++ [] = f₂.code ++ [] := by simpa using h
  exact (FTree.code_prefix_free f₁ f₂ [] [] h').1

lemma FTree.code_ends_false : ∀ f : FTree, ∃ p : List Bool, f.code = p ++ [false]
  | .nil => ⟨[], rfl⟩
  | .cons c r => by
      rcases r.code_ends_false with ⟨p, hp⟩
      refine ⟨true :: (c.code ++ p), ?_⟩
      simp only [FTree.code, hp, List.cons_append, List.append_assoc]

/-- Encodes `{f : FTree | f.weight = n + 1}` injectively into `Fin (2 * n) → Bool`. -/
noncomputable def FTree.codePrefix (n : ℕ) (f : {f : FTree | f.weight = n + 1}) :
    Fin (2 * n) → Bool := fun i =>
  (Classical.choose f.1.code_ends_false).get ⟨i.1, by
    have hp := Classical.choose_spec f.1.code_ends_false
    have hlen := f.1.code_length
    have hf2 : f.1.weight = n + 1 := f.2
    rw [hp, List.length_append, List.length_singleton, hf2] at hlen
    omega⟩

lemma FTree.codePrefix_injective (n : ℕ) : Function.Injective (FTree.codePrefix n) := by
  intro f₁ f₂ h
  have hp₁ := Classical.choose_spec f₁.1.code_ends_false
  have hp₂ := Classical.choose_spec f₂.1.code_ends_false
  set p₁ := Classical.choose f₁.1.code_ends_false
  set p₂ := Classical.choose f₂.1.code_ends_false
  have hf₁ : f₁.1.weight = n + 1 := f₁.2
  have hf₂ : f₂.1.weight = n + 1 := f₂.2
  have hlen₁ : p₁.length = 2 * n := by
    have hl := f₁.1.code_length
    rw [hp₁, List.length_append, List.length_singleton, hf₁] at hl
    omega
  have hlen₂ : p₂.length = 2 * n := by
    have hl := f₂.1.code_length
    rw [hp₂, List.length_append, List.length_singleton, hf₂] at hl
    omega
  have hp_eq : p₁ = p₂ := by
    apply List.ext_get (by omega)
    intro i hi₁ hi₂
    have hi := congrFun h ⟨i, by omega⟩
    simpa only [FTree.codePrefix, p₁, p₂] using hi
  have hc : f₁.1.code = f₂.1.code := by rw [hp₁, hp₂, hp_eq]
  exact Subtype.ext (FTree.code_injective hc)

lemma finite_weight (n : ℕ) : {f : FTree | f.weight = n}.Finite := by
  cases n with
  | zero =>
      have hemp : {f : FTree | f.weight = 0} = ∅ := by
        ext f
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hf
        change f.weight = 0 at hf
        have := f.weight_pos
        omega
      rw [hemp]
      exact Set.finite_empty
  | succ m =>
      have : Finite {f : FTree | f.weight = m + 1} :=
        Finite.of_injective (FTree.codePrefix m) (FTree.codePrefix_injective m)
      exact Set.toFinite _

lemma card_weight_le_four_pow (n : ℕ) :
    ({f : FTree | f.weight = n + 1} : Set FTree).ncard ≤ 4 ^ n := by
  have hfin : ({f : FTree | f.weight = n + 1} : Set FTree).Finite := finite_weight (n + 1)
  let _ : Fintype {f : FTree | f.weight = n + 1} := hfin.fintype
  have hnc : ({f : FTree | f.weight = n + 1} : Set FTree).ncard =
      Fintype.card {f : FTree | f.weight = n + 1} := by
    rw [Set.ncard_eq_toFinset_card _ hfin, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Set.Finite.mem_toFinset hfin))
  rw [hnc]
  calc
    Fintype.card {f : FTree | f.weight = n + 1}
        ≤ Fintype.card (Fin (2 * n) → Bool) :=
          Fintype.card_le_of_injective (FTree.codePrefix n) (FTree.codePrefix_injective n)
    _ = 2 ^ (2 * n) := by simp
    _ = 4 ^ n := by rw [pow_mul]; norm_num

/-- Ordinal value of `f : FTree` as a Cantor-normal-form sum of powers of `ω`. -/
noncomputable def FTree.ord : FTree → Ordinal.{0}
  | .nil => 0
  | .cons c r => Ordinal.omega0 ^ c.ord + r.ord

/-- `c.ord` dominates the leading exponent of `r`. -/
def FTree.IsGeHead (c : FTree) : FTree → Prop
  | .nil => True
  | .cons d _ => d.ord ≤ c.ord

/-- Canonical unordered rooted tree (Cantor normal form): children in weakly decreasing
order of `ord`, recursively. -/
def FTree.IsCanon : FTree → Prop
  | .nil => True
  | .cons c r => c.IsCanon ∧ r.IsCanon ∧ c.IsGeHead r

lemma omega0_opow_lt_of_lt {α β : Ordinal.{0}} (h : α < β) :
    Ordinal.omega0 ^ α < Ordinal.omega0 ^ β :=
  (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr h

lemma omega0_opow_add_lt {α β : Ordinal.{0}} (hβ : β < Ordinal.omega0 ^ (α + 1)) :
    Ordinal.omega0 ^ α + β < Ordinal.omega0 ^ (α + 1) := by
  have hα : Ordinal.omega0 ^ α < Ordinal.omega0 ^ (α + 1) :=
    omega0_opow_lt_of_lt (Order.lt_succ α)
  exact Ordinal.isPrincipal_add_omega0_opow (α + 1) hα hβ

lemma FTree.ord_lt_succ_head : ∀ {c r : FTree}, (FTree.cons c r).IsCanon →
    (FTree.cons c r).ord < Ordinal.omega0 ^ (c.ord + 1)
  | c, .nil, _ => by
      simp only [FTree.ord, add_zero]
      exact omega0_opow_lt_of_lt (Order.lt_succ c.ord)
  | c, .cons d r, ⟨_, hr, hge⟩ => by
      have ih := FTree.ord_lt_succ_head hr
      have hle : Ordinal.omega0 ^ (d.ord + 1) ≤ Ordinal.omega0 ^ (c.ord + 1) := by
        apply Ordinal.opow_le_opow_right Ordinal.omega0_pos
        exact add_le_add_left hge 1
      exact omega0_opow_add_lt (lt_of_lt_of_le ih hle)

lemma FTree.ord_pos_of_cons (c r : FTree) : 0 < (FTree.cons c r).ord := by
  simp only [FTree.ord]
  exact lt_of_lt_of_le (Ordinal.opow_pos c.ord Ordinal.omega0_pos)
    (le_add_of_nonneg_right zero_le)

lemma FTree.ord_injective_on_canon : ∀ {f₁ f₂ : FTree},
    f₁.IsCanon → f₂.IsCanon → f₁.ord = f₂.ord → f₁ = f₂
  | .nil, .nil, _, _, _ => rfl
  | .nil, .cons d r, _, _, h => by
      have hpos := FTree.ord_pos_of_cons d r
      rw [← h] at hpos
      exact absurd hpos (lt_irrefl _)
  | .cons c r, .nil, _, _, h => by
      have hpos := FTree.ord_pos_of_cons c r
      rw [h] at hpos
      exact absurd hpos (lt_irrefl _)
  | .cons c r₁, .cons d r₂, h₁, h₂, h => by
      have hcd : c.ord = d.ord := by
        rcases lt_trichotomy c.ord d.ord with hlt | heq | hgt
        · have h1 := FTree.ord_lt_succ_head h₁
          have hle : Ordinal.omega0 ^ (c.ord + 1) ≤ Ordinal.omega0 ^ d.ord :=
            Ordinal.opow_le_opow_right Ordinal.omega0_pos (Order.succ_le_of_lt hlt)
          have h2 : Ordinal.omega0 ^ d.ord ≤ (FTree.cons d r₂).ord :=
            le_add_of_nonneg_right zero_le
          exact absurd (lt_of_lt_of_le h1 (le_trans hle h2)) (by rw [h]; exact lt_irrefl _)
        · exact heq
        · have h2 := FTree.ord_lt_succ_head h₂
          have hle : Ordinal.omega0 ^ (d.ord + 1) ≤ Ordinal.omega0 ^ c.ord :=
            Ordinal.opow_le_opow_right Ordinal.omega0_pos (Order.succ_le_of_lt hgt)
          have h1 : Ordinal.omega0 ^ c.ord ≤ (FTree.cons c r₁).ord :=
            le_add_of_nonneg_right zero_le
          exact absurd (lt_of_lt_of_le h2 (le_trans hle h1)) (by rw [h]; exact lt_irrefl _)
      have hc : c = d := FTree.ord_injective_on_canon h₁.1 h₂.1 hcd
      have hr_ord : r₁.ord = r₂.ord := by
        simp only [FTree.ord, hc] at h
        exact add_left_cancel h
      have hr : r₁ = r₂ := FTree.ord_injective_on_canon h₁.2.1 h₂.2.1 hr_ord
      rw [hc, hr]

/-- Number of unlabeled unordered rooted trees of exact size `n`. -/
noncomputable def t (n : ℕ) : ℕ :=
  ({f : FTree | f.IsCanon ∧ f.weight = n} : Set FTree).ncard

lemma finite_canon_weight (n : ℕ) :
    ({f : FTree | f.IsCanon ∧ f.weight = n} : Set FTree).Finite :=
  (finite_weight n).subset (fun _ h => h.2)

theorem t_zero : t 0 = 0 := by
  unfold t
  have hemp : {f : FTree | f.IsCanon ∧ f.weight = 0} = ∅ := by
    ext f
    simp only [Set.mem_empty_iff_false, iff_false]
    intro h
    change f.IsCanon ∧ f.weight = 0 at h
    have := f.weight_pos
    omega
  rw [hemp, Set.ncard_empty]

theorem t_one : t 1 = 1 := by
  unfold t
  have hsing : {f : FTree | f.IsCanon ∧ f.weight = 1} = {FTree.nil} := by
    ext f
    simp only [Set.mem_singleton_iff]
    constructor
    · intro h
      change f.IsCanon ∧ f.weight = 1 at h
      cases f with
      | nil => rfl
      | cons c r =>
          simp only [FTree.weight] at h
          have hc := c.weight_pos
          have hr := r.weight_pos
          omega
    · rintro rfl
      exact ⟨trivial, rfl⟩
  rw [hsing, Set.ncard_singleton]

theorem t_le_four_pow (n : ℕ) : t (n + 1) ≤ 4 ^ n := by
  unfold t
  calc
    ({f : FTree | f.IsCanon ∧ f.weight = n + 1} : Set FTree).ncard
        ≤ ({f : FTree | f.weight = n + 1} : Set FTree).ncard :=
          Set.ncard_le_ncard (fun _ h => h.2) (finite_weight (n + 1))
    _ ≤ 4 ^ n := card_weight_le_four_pow n

/-! ### Section 1: Multiset bijection and Cayley's recurrence for `t` -/

/-- Multiset of children of the root of `f : FTree`. -/
def FTree.children : FTree → Multiset FTree
  | .nil => 0
  | .cons c r => c ::ₘ r.children

lemma FTree.children_sum_weight : ∀ f : FTree,
    (f.children.map FTree.weight).sum + 1 = f.weight
  | .nil => rfl
  | .cons c r => by
      simp only [FTree.children, Multiset.map_cons, Multiset.sum_cons, FTree.weight]
      have ih := r.children_sum_weight
      omega

lemma FTree.children_canon : ∀ {f : FTree}, f.IsCanon → ∀ c ∈ f.children, c.IsCanon
  | .nil, _, _, hc => by simp [FTree.children] at hc
  | .cons a r, ⟨ha, hr, _⟩, c, hc => by
      simp only [FTree.children, Multiset.mem_cons] at hc
      rcases hc with rfl | hcr
      · exact ha
      · exact FTree.children_canon hr c hcr

lemma FTree.ord_le_head_of_mem_children : ∀ {a r : FTree},
    (FTree.cons a r).IsCanon → ∀ x ∈ (FTree.cons a r).children, x.ord ≤ a.ord
  | a, .nil, _, x, hx => by
      simp only [FTree.children, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rw [hx]
  | a, .cons b r, ⟨_, hr, hge⟩, x, hx => by
      simp only [FTree.children, Multiset.mem_cons] at hx
      rcases hx with rfl | hxr
      · exact le_rfl
      · have hxb : x ∈ (FTree.cons b r).children := by
          simpa [FTree.children] using hxr
        have hle : x.ord ≤ b.ord := FTree.ord_le_head_of_mem_children hr x hxb
        exact le_trans hle hge

lemma FTree.children_injective_on_canon : ∀ {f₁ f₂ : FTree},
    f₁.IsCanon → f₂.IsCanon → f₁.children = f₂.children → f₁ = f₂
  | .nil, .nil, _, _, _ => rfl
  | .nil, .cons d r, _, _, h => by
      simp only [FTree.children] at h
      exact (Multiset.cons_ne_zero h.symm).elim
  | .cons c r, .nil, _, _, h => by
      simp only [FTree.children] at h
      exact (Multiset.cons_ne_zero h).elim
  | .cons c r₁, .cons d r₂, h₁, h₂, h => by
      have hc_mem : c ∈ (FTree.cons d r₂).children := by
        rw [← h]
        simp [FTree.children]
      have hd_mem : d ∈ (FTree.cons c r₁).children := by
        rw [h]
        simp [FTree.children]
      have hcd_le : c.ord ≤ d.ord := FTree.ord_le_head_of_mem_children h₂ c hc_mem
      have hdc_le : d.ord ≤ c.ord := FTree.ord_le_head_of_mem_children h₁ d hd_mem
      have hc_eq : c = d := FTree.ord_injective_on_canon h₁.1 h₂.1 (le_antisymm hcd_le hdc_le)
      have hr_ch : r₁.children = r₂.children := by
        simp only [FTree.children, hc_eq] at h
        simpa using h
      have hr_eq : r₁ = r₂ := FTree.children_injective_on_canon h₁.2.1 h₂.2.1 hr_ch
      rw [hc_eq, hr_eq]

lemma exists_max_ord_mem (M : Multiset FTree) (hM : M ≠ 0) :
    ∃ c ∈ M, ∀ x ∈ M, x.ord ≤ c.ord := by
  induction M using Multiset.induction_on with
  | empty => exact absurd rfl hM
  | cons a s ih =>
      by_cases hs : s = 0
      · subst hs
        exact ⟨a, by simp, fun x hx => by simp at hx; rw [hx]⟩
      · rcases ih hs with ⟨b, hb_mem, hb_max⟩
        rcases le_total a.ord b.ord with hab | hba
        · refine ⟨b, Multiset.mem_cons_of_mem hb_mem, ?_⟩
          intro x hx
          rcases Multiset.mem_cons.mp hx with rfl | hxs
          · exact hab
          · exact hb_max x hxs
        · refine ⟨a, Multiset.mem_cons_self a s, ?_⟩
          intro x hx
          rcases Multiset.mem_cons.mp hx with rfl | hxs
          · exact le_rfl
          · exact le_trans (hb_max x hxs) hba

lemma exists_canon_children : ∀ (k : ℕ) (M : Multiset FTree),
    Multiset.card M = k → (∀ c ∈ M, c.IsCanon) →
    ∃ f : FTree, f.IsCanon ∧ f.children = M
  | 0, M, hcard, _ => by
      rw [Multiset.card_eq_zero] at hcard
      subst hcard
      exact ⟨FTree.nil, trivial, rfl⟩
  | k + 1, M, hcard, hcan => by
      have hne : M ≠ 0 := by
        intro h0
        rw [h0, Multiset.card_zero] at hcard
        omega
      rcases exists_max_ord_mem M hne with ⟨c, hc_mem, hc_max⟩
      set M' := M.erase c
      have hcard' : Multiset.card M' = k := by
        have h1 : Multiset.card (M.erase c) = Multiset.card M - 1 :=
          Multiset.card_erase_of_mem hc_mem
        change Multiset.card (M.erase c) = k
        omega
      have hcan' : ∀ x ∈ M', x.IsCanon := fun x hx => hcan x (Multiset.mem_of_mem_erase hx)
      rcases exists_canon_children k M' hcard' hcan' with ⟨r, hr_can, hr_ch⟩
      refine ⟨FTree.cons c r, ⟨hcan c hc_mem, hr_can, ?_⟩, ?_⟩
      · cases r with
        | nil => trivial
        | cons d r' =>
            have hd : d ∈ M' := by
              rw [← hr_ch]
              simp [FTree.children]
            exact hc_max d (Multiset.mem_of_mem_erase hd)
      · simp only [FTree.children, hr_ch]
        exact Multiset.cons_erase hc_mem

/-- Finite set of canonical child multisets of total weight `n`. -/
def MSet (n : ℕ) : Set (Multiset FTree) :=
  {M : Multiset FTree | (∀ c ∈ M, c.IsCanon) ∧ (M.map FTree.weight).sum = n}

lemma MSet_eq_image (n : ℕ) :
    MSet n = FTree.children '' {f : FTree | f.IsCanon ∧ f.weight = n + 1} := by
  ext M
  simp only [MSet, Set.mem_image]
  constructor
  · intro hM
    rcases hM with ⟨hcan, hsum⟩
    rcases exists_canon_children (Multiset.card M) M rfl hcan with ⟨f, hf_can, hf_ch⟩
    refine ⟨f, ⟨hf_can, ?_⟩, hf_ch⟩
    have hw := f.children_sum_weight
    rw [hf_ch, hsum] at hw
    omega
  · rintro ⟨f, ⟨hf_can, hf_w⟩, rfl⟩
    refine ⟨FTree.children_canon hf_can, ?_⟩
    have hw := f.children_sum_weight
    omega

lemma finite_MSet (n : ℕ) : (MSet n).Finite := by
  rw [MSet_eq_image]
  exact (finite_canon_weight (n + 1)).image FTree.children

lemma ncard_MSet (n : ℕ) : (MSet n).ncard = t (n + 1) := by
  rw [MSet_eq_image]
  have hinj : Set.InjOn FTree.children {f : FTree | f.IsCanon ∧ f.weight = n + 1} :=
    fun _ hf₁ _ hf₂ heq => FTree.children_injective_on_canon hf₁.1 hf₂.1 heq
  rw [Set.InjOn.ncard_image hinj]
  rfl

lemma multiset_sum_weight_eq_count_sum (M : Multiset FTree) :
    (M.map FTree.weight).sum = ∑ c ∈ M.toFinset, M.count c * c.weight := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih]
      by_cases ha : a ∈ s
      · have htf : (a ::ₘ s).toFinset = s.toFinset := by
          ext x
          simp only [Multiset.mem_toFinset, Multiset.mem_cons]
          exact ⟨fun h => h.elim (fun he => he ▸ ha) id, Or.inr⟩
        rw [htf]
        have hmem : a ∈ s.toFinset := Multiset.mem_toFinset.mpr ha
        rw [← Finset.add_sum_erase _ _ hmem,
          ← Finset.add_sum_erase _ (fun c => (a ::ₘ s).count c * c.weight) hmem]
        have h1 : (a ::ₘ s).count a = s.count a + 1 := by simp [Multiset.count_cons_self]
        have h2 : ∑ x ∈ s.toFinset.erase a, (a ::ₘ s).count x * x.weight =
            ∑ x ∈ s.toFinset.erase a, s.count x * x.weight := by
          apply Finset.sum_congr rfl
          intro x hx
          have hne : x ≠ a := (Finset.mem_erase.mp hx).1
          rw [Multiset.count_cons_of_ne hne]
        rw [h1, h2]
        ring
      · have hnot : a ∉ s.toFinset := by simpa using ha
        have htf : (a ::ₘ s).toFinset = insert a s.toFinset := by
          ext x
          simp [Multiset.mem_toFinset]
        rw [htf, Finset.sum_insert hnot]
        have h1 : (a ::ₘ s).count a = 1 := by
          rw [Multiset.count_cons_self, Multiset.count_eq_zero.mpr ha]
        have h2 : ∑ x ∈ s.toFinset, (a ::ₘ s).count x * x.weight =
            ∑ x ∈ s.toFinset, s.count x * x.weight := by
          apply Finset.sum_congr rfl
          intro x hx
          have hne : x ≠ a := fun h => hnot (h ▸ hx)
          rw [Multiset.count_cons_of_ne hne]
        rw [h1, h2, one_mul]

lemma replicate_le_of_count_le (r : ℕ) (c : FTree) (M : Multiset FTree) (h : r ≤ M.count c) :
    Multiset.replicate r c ≤ M :=
  Multiset.le_iff_count.mpr (fun x => by
    by_cases hx : x = c
    · subst hx; simpa [Multiset.count_replicate_self] using h
    · simp [Multiset.count_replicate, Ne.symm hx])

lemma card_MSet_filter_count (n j i : ℕ) (hj : j < n) (hi : i ∈ (j + 1).divisors)
    (c : FTree) (hc_can : c.IsCanon) (hc_w : c.weight = i) :
    ((finite_MSet n).toFinset.filter (fun M => (j + 1) / i ≤ M.count c)).card = t (n - j) := by
  set r := (j + 1) / i
  have hi_dvd : i ∣ j + 1 := Nat.dvd_of_mem_divisors hi
  have hri : r * i = j + 1 := Nat.div_mul_cancel hi_dvd
  have hcard_eq :
      ((finite_MSet n).toFinset.filter (fun M => r ≤ M.count c)).card =
      (finite_MSet (n - (j + 1))).toFinset.card := by
    apply Finset.card_bij (fun M _ => M - Multiset.replicate r c)
    · intro M hM
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hM ⊢
      rcases hM with ⟨⟨hcan, hsum⟩, hcnt⟩
      have hrep_le : Multiset.replicate r c ≤ M := replicate_le_of_count_le r c M hcnt
      refine ⟨fun x hx => hcan x (Multiset.mem_of_le (Multiset.sub_le_self M _) hx), ?_⟩
      have hsplit : (M - Multiset.replicate r c) + Multiset.replicate r c = M :=
        tsub_add_cancel_of_le hrep_le
      have hmap := congrArg (fun S => (S.map FTree.weight).sum) hsplit
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
        Multiset.sum_replicate, smul_eq_mul, hc_w, hri, hsum] at hmap
      omega
    · intro M₁ hM₁ M₂ hM₂ heq
      simp only [Finset.mem_filter] at hM₁ hM₂
      have hle₁ := replicate_le_of_count_le r c M₁ hM₁.2
      have hle₂ := replicate_le_of_count_le r c M₂ hM₂.2
      have h1 := tsub_add_cancel_of_le hle₁
      have h2 := tsub_add_cancel_of_le hle₂
      rw [← h1, ← h2, heq]
    · intro M' hM'
      rw [Set.Finite.mem_toFinset] at hM'
      refine ⟨M' + Multiset.replicate r c, ?_, by simp⟩
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro x hx
        rcases Multiset.mem_add.mp hx with hx' | hxrep
        · exact hM'.1 x hx'
        · rw [Multiset.eq_of_mem_replicate hxrep]
          exact hc_can
      · simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
          Multiset.sum_replicate, smul_eq_mul, hc_w, hri, hM'.2]
        omega
      · simp [Multiset.count_add, Multiset.count_replicate_self]
  rw [hcard_eq]
  have hsub : n - (j + 1) + 1 = n - j := by omega
  have hnc := ncard_MSet (n - (j + 1))
  rw [hsub] at hnc
  rw [← Set.ncard_eq_toFinset_card _ (finite_MSet (n - (j + 1))), hnc]

lemma single_M_double_count (n : ℕ) (M : Multiset FTree) (hM : M ∈ MSet n) :
    ∑ j ∈ Finset.range n,
      ∑ i ∈ (j + 1).divisors,
        ∑ c ∈ (finite_canon_weight i).toFinset,
          (if (j + 1) / i ≤ M.count c then i else 0) = n := by
  rcases hM with ⟨hcan, hsum⟩
  have hinner : ∀ (j : ℕ), j ∈ Finset.range n →
      ∑ i ∈ (j + 1).divisors,
        ∑ c ∈ (finite_canon_weight i).toFinset,
          (if (j + 1) / i ≤ M.count c then i else 0) =
      ∑ c ∈ M.toFinset,
        if c.weight ∣ (j + 1) ∧ (j + 1) / c.weight ≤ M.count c then c.weight else 0 := by
    intro j _
    calc
      ∑ i ∈ (j + 1).divisors,
          ∑ c ∈ (finite_canon_weight i).toFinset,
            (if (j + 1) / i ≤ M.count c then i else 0)
          = ∑ i ∈ (j + 1).divisors,
              ∑ c ∈ M.toFinset,
                (if c.weight = i ∧ (j + 1) / i ≤ M.count c then i else 0) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hi_pos : 0 < i := Nat.pos_of_mem_divisors hi
            have hr_pos : 0 < (j + 1) / i :=
              Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos j) (Nat.dvd_of_mem_divisors hi)) hi_pos
            symm
            rw [← Finset.sum_filter, ← Finset.sum_filter]
            apply Finset.sum_congr
            · ext c
              simp only [Finset.mem_filter, Multiset.mem_toFinset, Set.Finite.mem_toFinset]
              constructor
              · rintro ⟨hcM, hcw, hcnt⟩
                exact ⟨⟨hcan c hcM, hcw⟩, hcnt⟩
              · rintro ⟨⟨_, hcw⟩, hcnt⟩
                have hc_pos : 0 < M.count c := lt_of_lt_of_le hr_pos hcnt
                exact ⟨Multiset.count_pos.mp hc_pos, hcw, hcnt⟩
            · intro _ _
              rfl
      _ = ∑ c ∈ M.toFinset,
            ∑ i ∈ (j + 1).divisors,
              (if c.weight = i ∧ (j + 1) / i ≤ M.count c then i else 0) :=
            Finset.sum_comm
      _ = ∑ c ∈ M.toFinset,
            if c.weight ∣ (j + 1) ∧ (j + 1) / c.weight ≤ M.count c then c.weight else 0 := by
            apply Finset.sum_congr rfl
            intro c _
            by_cases hdvd : c.weight ∣ j + 1
            · have hmem_div : c.weight ∈ (j + 1).divisors :=
                Nat.mem_divisors.mpr ⟨hdvd, Nat.succ_ne_zero j⟩
              rw [Finset.sum_eq_single c.weight]
              · simp [hdvd]
              · intro i _ hne
                simp [Ne.symm hne]
              · intro hnot
                exact absurd hmem_div hnot
            · have hzero : ∑ i ∈ (j + 1).divisors,
                  (if c.weight = i ∧ (j + 1) / i ≤ M.count c then i else 0) = 0 := by
                apply Finset.sum_eq_zero
                intro i hi
                have hne : c.weight ≠ i := fun heq => hdvd (heq ▸ Nat.dvd_of_mem_divisors hi)
                simp [hne]
              rw [hzero, if_neg (by tauto)]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have houter : ∀ c ∈ M.toFinset,
      (∑ j ∈ Finset.range n,
        if c.weight ∣ (j + 1) ∧ (j + 1) / c.weight ≤ M.count c then c.weight else 0) =
      M.count c * c.weight := by
    intro c hc
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    congr 1
    have hcw_pos : 1 ≤ c.weight := c.weight_pos
    have hcw_mul_le : M.count c * c.weight ≤ n := by
      rw [← hsum, multiset_sum_weight_eq_count_sum]
      exact Finset.single_le_sum (f := fun x => M.count x * x.weight)
        (fun _ _ => Nat.zero_le _) hc
    have hcard :
        ((Finset.range n).filter (fun j => c.weight ∣ (j + 1) ∧ (j + 1) / c.weight ≤ M.count c)).card =
        (Finset.Icc 1 (M.count c)).card := by
      apply Finset.card_bij (fun j _ => (j + 1) / c.weight)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        simp only [Finset.mem_Icc]
        refine ⟨Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos j) hj.2.1) hcw_pos, hj.2.2⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_filter] at hj₁ hj₂
        have h1 := Nat.div_mul_cancel hj₁.2.1
        have h2 := Nat.div_mul_cancel hj₂.2.1
        rw [heq] at h1
        omega
      · intro r hr
        simp only [Finset.mem_Icc] at hr
        refine ⟨r * c.weight - 1, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range]
          have hpos : 1 ≤ r * c.weight := Nat.mul_le_mul hr.1 hcw_pos
          have hle : r * c.weight ≤ n := le_trans (Nat.mul_le_mul_right c.weight hr.2) hcw_mul_le
          have hsub : r * c.weight - 1 + 1 = r * c.weight := by omega
          refine ⟨by omega, ?_, ?_⟩
          · rw [hsub]; exact dvd_mul_left c.weight r
          · rw [hsub, Nat.mul_div_cancel _ hcw_pos]; exact hr.2
        · have hpos : 1 ≤ r * c.weight := Nat.mul_le_mul hr.1 hcw_pos
          have hsub : r * c.weight - 1 + 1 = r * c.weight := by omega
          rw [hsub, Nat.mul_div_cancel _ hcw_pos]
    rw [hcard, Nat.card_Icc]
    omega
  rw [Finset.sum_congr rfl houter, ← multiset_sum_weight_eq_count_sum, hsum]

theorem t_rec (n : ℕ) :
    n * t (n + 1) =
      ∑ j ∈ Finset.range n, (∑ i ∈ (j + 1).divisors, i * t i) * t (n - j) := by
  have hLHS : n * t (n + 1) = ∑ M ∈ (finite_MSet n).toFinset, n := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    rw [← Set.ncard_eq_toFinset_card _ (finite_MSet n), ncard_MSet]
  rw [hLHS]
  calc
    ∑ M ∈ (finite_MSet n).toFinset, n
        = ∑ M ∈ (finite_MSet n).toFinset,
            ∑ j ∈ Finset.range n,
              ∑ i ∈ (j + 1).divisors,
                ∑ c ∈ (finite_canon_weight i).toFinset,
                  (if (j + 1) / i ≤ M.count c then i else 0) := by
          apply Finset.sum_congr rfl
          intro M hM
          exact (single_M_double_count n M ((Set.Finite.mem_toFinset _).mp hM)).symm
    _ = ∑ j ∈ Finset.range n,
          ∑ M ∈ (finite_MSet n).toFinset,
            ∑ i ∈ (j + 1).divisors,
              ∑ c ∈ (finite_canon_weight i).toFinset,
                (if (j + 1) / i ≤ M.count c then i else 0) := Finset.sum_comm
    _ = ∑ j ∈ Finset.range n,
          ∑ i ∈ (j + 1).divisors,
            ∑ c ∈ (finite_canon_weight i).toFinset,
              ∑ M ∈ (finite_MSet n).toFinset,
                (if (j + 1) / i ≤ M.count c then i else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
    _ = ∑ j ∈ Finset.range n, (∑ i ∈ (j + 1).divisors, i * t i) * t (n - j) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i hi
          have hinner : ∀ c ∈ (finite_canon_weight i).toFinset,
              (∑ M ∈ (finite_MSet n).toFinset, if (j + 1) / i ≤ M.count c then i else 0) =
              i * t (n - j) := by
            intro c hc
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
            congr 1
            have hc' := (Set.Finite.mem_toFinset _).mp hc
            exact card_MSet_filter_count n j i (Finset.mem_range.mp hj) hi c hc'.1 hc'.2
          rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
          have hti : (finite_canon_weight i).toFinset.card = t i :=
            (Set.ncard_eq_toFinset_card _ (finite_canon_weight i)).symm
          rw [hti]
          ring

/-! ### Section 2: Ordinal tower bijection `a n + (n - 1) = ∑ k ∈ Icc 1 n, t k` -/

/-- Exponent `X T` such that `T.val = ω ^ (ω ^ (X T))`. -/
noncomputable def X : OMA.S_oeis_a199812.Tree → Ordinal.{0}
  | .leaf => 0
  | .node s t => X s + Ordinal.omega0 ^ (X t)

lemma tree_leaves_pos : ∀ T : OMA.S_oeis_a199812.Tree, 1 ≤ T.leaves
  | .leaf => le_rfl
  | .node s t => by
      simp only [Tree.leaves]
      have hs := tree_leaves_pos s
      have ht := tree_leaves_pos t
      omega

lemma tree_val_eq_opow_opow_X : ∀ T : OMA.S_oeis_a199812.Tree,
    T.val = Ordinal.omega0 ^ (Ordinal.omega0 ^ (X T))
  | .leaf => by
      simp [Tree.val, X]
  | .node s t => by
      simp only [Tree.val, X]
      rw [tree_val_eq_opow_opow_X s, tree_val_eq_opow_opow_X t]
      rw [← Ordinal.opow_mul, ← Ordinal.opow_add]

lemma opow_opow_injective :
    Function.Injective (fun α : Ordinal.{0} => Ordinal.omega0 ^ (Ordinal.omega0 ^ α)) := by
  intro α β h
  have h1 : Ordinal.omega0 ^ α = Ordinal.omega0 ^ β := by
    rcases lt_trichotomy (Ordinal.omega0 ^ α) (Ordinal.omega0 ^ β) with hlt | heq | hgt
    · exact absurd h (ne_of_lt (omega0_opow_lt_of_lt hlt))
    · exact heq
    · exact absurd h (ne_of_gt (omega0_opow_lt_of_lt hgt))
  rcases lt_trichotomy α β with hlt | heq | hgt
  · exact absurd h1 (ne_of_lt (omega0_opow_lt_of_lt hlt))
  · exact heq
  · exact absurd h1 (ne_of_gt (omega0_opow_lt_of_lt hgt))

lemma a_eq_ncard_X (n : ℕ) :
    OMA.S_oeis_a199812.a n = (X '' {T : OMA.S_oeis_a199812.Tree | T.leaves = n}).ncard := by
  unfold OMA.S_oeis_a199812.a
  have hcomp : (Tree.val '' {T : OMA.S_oeis_a199812.Tree | T.leaves = n}) =
      (fun α : Ordinal.{0} => Ordinal.omega0 ^ (Ordinal.omega0 ^ α)) ''
        (X '' {T : OMA.S_oeis_a199812.Tree | T.leaves = n}) := by
    rw [Set.image_image]
    ext y
    simp only [Set.mem_image, tree_val_eq_opow_opow_X]
  rw [hcomp, Set.ncard_image_of_injective _ opow_opow_injective]

lemma ord_add_omega0_opow_of_lt {α β : Ordinal.{0}} (h : α < Ordinal.omega0 ^ β) :
    α + Ordinal.omega0 ^ β = Ordinal.omega0 ^ β := by
  set γ := Ordinal.omega0 ^ β - α
  have hadd : α + γ = Ordinal.omega0 ^ β := Ordinal.add_sub_cancel_of_le (le_of_lt h)
  have hle : γ ≤ Ordinal.omega0 ^ β := Ordinal.sub_le_self _ _
  have hge : Ordinal.omega0 ^ β ≤ γ := by
    by_contra hlt
    have hγlt : γ < Ordinal.omega0 ^ β := lt_of_not_ge hlt
    have hlt' : α + γ < Ordinal.omega0 ^ β := Ordinal.isPrincipal_add_omega0_opow β h hγlt
    rw [hadd] at hlt'
    exact lt_irrefl _ hlt'
  have hγ : γ = Ordinal.omega0 ^ β := le_antisymm hle hge
  calc
    α + Ordinal.omega0 ^ β = α + γ := by rw [hγ]
    _ = Ordinal.omega0 ^ β := hadd

/-- Adds `ω ^ b.ord` to `f.ord` on canonical `FTree`s by dropping smaller trailing terms. -/
noncomputable def FTree.addAtom : FTree → FTree → FTree
  | .nil, b => .cons b .nil
  | .cons c r, b =>
      if c.ord < b.ord then .cons b .nil else .cons c (r.addAtom b)

lemma FTree.addAtom_ord (f b : FTree) (hf : f.IsCanon) :
    (f.addAtom b).ord = f.ord + Ordinal.omega0 ^ b.ord := by
  induction f with
  | nil => simp [FTree.addAtom, FTree.ord]
  | cons c r _ ihr =>
      simp only [FTree.addAtom]
      split_ifs with hlt
      · simp only [FTree.ord, add_zero]
        have h1 := FTree.ord_lt_succ_head hf
        have hle : Ordinal.omega0 ^ (c.ord + 1) ≤ Ordinal.omega0 ^ b.ord :=
          Ordinal.opow_le_opow_right Ordinal.omega0_pos (Order.succ_le_of_lt hlt)
        exact (ord_add_omega0_opow_of_lt (lt_of_lt_of_le h1 hle)).symm
      · simp only [FTree.ord, ihr hf.2.1, add_assoc]

lemma FTree.addAtom_canon (f b : FTree) (hf : f.IsCanon) (hb : b.IsCanon) :
    (f.addAtom b).IsCanon := by
  induction f with
  | nil => exact ⟨hb, trivial, trivial⟩
  | cons c r _ ihr =>
      simp only [FTree.addAtom]
      split_ifs with hlt
      · exact ⟨hb, trivial, trivial⟩
      · refine ⟨hf.1, ihr hf.2.1, ?_⟩
        cases r with
        | nil =>
            simp only [FTree.addAtom, FTree.IsGeHead]
            exact le_of_not_gt hlt
        | cons d r' =>
            simp only [FTree.addAtom]
            split_ifs
            · exact le_of_not_gt hlt
            · exact hf.2.2

lemma FTree.addAtom_weight (f b : FTree) :
    (f.addAtom b).weight ≤ f.weight + b.weight := by
  induction f with
  | nil =>
      simp only [FTree.addAtom, FTree.weight]
      omega
  | cons c r _ ihr =>
      simp only [FTree.addAtom]
      split_ifs
      · simp only [FTree.weight]
        have hr := r.weight_pos
        omega
      · simp only [FTree.weight]
        omega

lemma exists_canon_of_tree (T : OMA.S_oeis_a199812.Tree) :
    ∃ f : FTree, f.IsCanon ∧ f.ord = X T ∧ f.weight ≤ T.leaves := by
  induction T with
  | leaf => exact ⟨FTree.nil, trivial, rfl, le_rfl⟩
  | node s t ihs iht =>
      rcases ihs with ⟨fs, hfs_can, hfs_ord, hfs_w⟩
      rcases iht with ⟨ft, hft_can, hft_ord, hft_w⟩
      refine ⟨fs.addAtom ft, fs.addAtom_canon ft hfs_can hft_can, ?_, ?_⟩
      · rw [fs.addAtom_ord ft hfs_can, hfs_ord, hft_ord, X]
      · have hw := fs.addAtom_weight ft
        simp only [Tree.leaves]
        omega

lemma X_eq_nat_of_lt_omega0 : ∀ (T : OMA.S_oeis_a199812.Tree),
    X T < Ordinal.omega0 → X T = ((T.leaves - 1 : ℕ) : Ordinal.{0})
  | .leaf, _ => by simp [X, Tree.leaves]
  | .node s t, h => by
      simp only [X] at h ⊢
      have hs_lt : X s < Ordinal.omega0 :=
        lt_of_le_of_lt (le_add_of_nonneg_right zero_le) h
      have ht_opow : Ordinal.omega0 ^ (X t) < Ordinal.omega0 :=
        lt_of_le_of_lt (le_add_of_nonneg_left zero_le) h
      have ht_lt_one : X t < 1 := by
        by_contra hge
        have h1 : 1 ≤ X t := le_of_not_gt hge
        have hle : Ordinal.omega0 ≤ Ordinal.omega0 ^ (X t) := by
          simpa using Ordinal.opow_le_opow_right Ordinal.omega0_pos h1
        exact not_lt_of_ge hle ht_opow
      have ht_zero : X t = 0 := Order.lt_one_iff.mp ht_lt_one
      have ihs := X_eq_nat_of_lt_omega0 s hs_lt
      have iht := X_eq_nat_of_lt_omega0 t (by rw [ht_zero]; exact Ordinal.omega0_pos)
      rw [ht_zero] at iht
      have htl_zero : t.leaves - 1 = 0 := by
        have hcast : ((0 : ℕ) : Ordinal.{0}) = ((t.leaves - 1 : ℕ) : Ordinal.{0}) := by
          simpa using iht
        exact (Nat.cast_inj.mp hcast).symm
      have htl : t.leaves = 1 := by
        have := tree_leaves_pos t
        omega
      have hsl := tree_leaves_pos s
      rw [ihs, ht_zero, Ordinal.opow_zero]
      simp only [Tree.leaves, htl]
      have hnat : s.leaves - 1 + 1 = s.leaves + 1 - 1 := by omega
      rw [← hnat, Nat.cast_add, Nat.cast_one]

/-- Left-leaning comb of `k + 1` leaves, having `X = k`. -/
def leftComb : ℕ → OMA.S_oeis_a199812.Tree
  | 0 => .leaf
  | k + 1 => .node (leftComb k) .leaf

lemma leftComb_leaves : ∀ k : ℕ, (leftComb k).leaves = k + 1
  | 0 => rfl
  | k + 1 => by simp [leftComb, Tree.leaves, leftComb_leaves k]

lemma leftComb_X : ∀ k : ℕ, X (leftComb k) = (k : Ordinal.{0})
  | 0 => by simp [leftComb, X]
  | k + 1 => by
      simp only [leftComb, X, leftComb_X k, Ordinal.opow_zero, Nat.cast_add, Nat.cast_one]

/-- Canonical tree representing the finite ordinal `k`, of weight `k + 1`. -/
def natFTree : ℕ → FTree
  | 0 => .nil
  | k + 1 => .cons .nil (natFTree k)

lemma natFTree_weight : ∀ k : ℕ, (natFTree k).weight = k + 1
  | 0 => rfl
  | k + 1 => by
      simp only [natFTree, FTree.weight, natFTree_weight k]
      omega

lemma natFTree_ord : ∀ k : ℕ, (natFTree k).ord = (k : Ordinal.{0})
  | 0 => by simp [natFTree, FTree.ord]
  | k + 1 => by
      simp only [natFTree, FTree.ord, Ordinal.opow_zero, natFTree_ord k]
      rw [← Nat.cast_one, ← Nat.cast_add, add_comm 1 k]

lemma natFTree_canon : ∀ k : ℕ, (natFTree k).IsCanon
  | 0 => trivial
  | k + 1 => by
      refine ⟨trivial, natFTree_canon k, ?_⟩
      cases k with
      | zero => trivial
      | succ _ => exact le_rfl

lemma exists_tree_add : ∀ (f : FTree), f.IsCanon →
    ∀ s : OMA.S_oeis_a199812.Tree,
      ∃ T : OMA.S_oeis_a199812.Tree, T.leaves + 1 = s.leaves + f.weight ∧ X T = X s + f.ord
  | .nil, _, s => ⟨s, by simp [FTree.weight], by simp [FTree.ord]⟩
  | .cons c r, ⟨hc, hr, _⟩, s => by
      rcases exists_tree_add c hc .leaf with ⟨tc, htc_l, htc_x⟩
      have htc_w : tc.leaves = c.weight := by
        simp only [Tree.leaves] at htc_l
        omega
      have htc_o : X tc = c.ord := by
        simpa [X] using htc_x
      set s₁ : OMA.S_oeis_a199812.Tree := .node s tc
      rcases exists_tree_add r hr s₁ with ⟨T, hT_l, hT_x⟩
      refine ⟨T, ?_, ?_⟩
      · simp only [s₁, Tree.leaves, htc_w, FTree.weight] at hT_l ⊢
        omega
      · simp only [s₁, X, htc_o, FTree.ord] at hT_x ⊢
        rw [hT_x, add_assoc]

lemma nat_add_ord_eq_of_omega0_le {f : FTree} (hf : f.IsCanon)
    (hge : Ordinal.omega0 ≤ f.ord) (d : ℕ) :
    (d : Ordinal.{0}) + f.ord = f.ord := by
  cases f with
  | nil =>
      simp only [FTree.ord] at hge
      exact absurd hge (not_le_of_gt Ordinal.omega0_pos)
  | cons c r =>
      have hc_pos : 1 ≤ c.ord := by
        by_contra hlt
        have hc0 : c.ord = 0 := Order.lt_one_iff.mp (lt_of_not_ge hlt)
        have h1 := FTree.ord_lt_succ_head hf
        rw [hc0, zero_add, Ordinal.opow_one] at h1
        exact not_lt_of_ge hge h1
      have hd_lt : (d : Ordinal.{0}) < Ordinal.omega0 ^ c.ord :=
        lt_of_lt_of_le (Ordinal.natCast_lt_omega0 d)
          (by simpa using Ordinal.opow_le_opow_right Ordinal.omega0_pos hc_pos)
      simp only [FTree.ord, ← add_assoc, ord_add_omega0_opow_of_lt hd_lt]

lemma X_image_eq_sdiff (n : ℕ) (hn : 1 ≤ n) :
    X '' {T : OMA.S_oeis_a199812.Tree | T.leaves = n} =
      (FTree.ord '' {f : FTree | f.IsCanon ∧ f.weight ≤ n}) \
        ((fun k : ℕ => (k : Ordinal.{0})) '' {k : ℕ | k < n - 1}) := by
  ext α
  constructor
  · rintro ⟨T, hTl, rfl⟩
    change T.leaves = n at hTl
    refine ⟨?_, ?_⟩
    · rcases exists_canon_of_tree T with ⟨f, hf_can, hf_ord, hf_w⟩
      exact ⟨f, ⟨hf_can, hTl ▸ hf_w⟩, hf_ord⟩
    · rintro ⟨k, hk, hEq⟩
      change k < n - 1 at hk
      have hlt : X T < Ordinal.omega0 := by
        rw [← hEq]
        exact Ordinal.natCast_lt_omega0 k
      have hX := X_eq_nat_of_lt_omega0 T hlt
      rw [hTl, ← hEq] at hX
      have hk_eq : k = n - 1 := Nat.cast_inj.mp hX
      omega
  · rintro ⟨⟨f, ⟨hf_can, hf_w⟩, rfl⟩, hnot⟩
    by_cases hlt : f.ord < Ordinal.omega0
    · obtain ⟨k, hk_eq⟩ := Ordinal.lt_omega0.mp hlt
      have hk_ge : n - 1 ≤ k := by
        by_contra hkl
        exact hnot ⟨k, lt_of_not_ge hkl, hk_eq.symm⟩
      have hf_nat : f = natFTree k :=
        FTree.ord_injective_on_canon hf_can (natFTree_canon k) (by rw [natFTree_ord, hk_eq])
      have hk_le : k ≤ n - 1 := by
        have hw := natFTree_weight k
        rw [← hf_nat] at hw
        omega
      have hkn : k = n - 1 := le_antisymm hk_le hk_ge
      refine ⟨leftComb k, ?_, ?_⟩
      · change (leftComb k).leaves = n
        rw [leftComb_leaves]
        omega
      · rw [leftComb_X, ← hk_eq]
    · have hge : Ordinal.omega0 ≤ f.ord := le_of_not_gt hlt
      set d := n - f.weight
      rcases exists_tree_add f hf_can (leftComb d) with ⟨T, hT_l, hT_x⟩
      refine ⟨T, ?_, ?_⟩
      · change T.leaves = n
        rw [leftComb_leaves] at hT_l
        dsimp only [d] at hT_l
        omega
      · rw [hT_x, leftComb_X, nat_add_ord_eq_of_omega0_le hf_can hge d]

theorem a_eq_sum_t (n : ℕ) (hn : 1 ≤ n) :
    OMA.S_oeis_a199812.a n + (n - 1) = ∑ k ∈ Finset.Icc 1 n, t k := by
  rw [a_eq_ncard_X, X_image_eq_sdiff n hn]
  set A : Set Ordinal.{0} := FTree.ord '' {f : FTree | f.IsCanon ∧ f.weight ≤ n}
  set B : Set Ordinal.{0} := (fun k : ℕ => (k : Ordinal.{0})) '' {k : ℕ | k < n - 1}
  have hfin_set : ({f : FTree | f.IsCanon ∧ f.weight ≤ n} : Set FTree).Finite := by
    have hunion : {f : FTree | f.IsCanon ∧ f.weight ≤ n} =
        ⋃ k ∈ Finset.Icc 1 n, {f : FTree | f.IsCanon ∧ f.weight = k} := by
      ext f
      simp only [Set.mem_iUnion, Finset.mem_Icc]
      exact ⟨fun h => ⟨f.weight, ⟨f.weight_pos, h.2⟩, ⟨h.1, rfl⟩⟩,
        fun ⟨_, ⟨_, hk⟩, ⟨hc, hw⟩⟩ => ⟨hc, hw ▸ hk⟩⟩
    rw [hunion]
    exact (Finset.finite_toSet (Finset.Icc 1 n)).biUnion (fun k _ => finite_canon_weight k)
  have hfinA : A.Finite := hfin_set.image FTree.ord
  have hBA : B ⊆ A := by
    rintro _ ⟨k, hk, rfl⟩
    change k < n - 1 at hk
    refine ⟨natFTree k, ⟨natFTree_canon k, ?_⟩, natFTree_ord k⟩
    rw [natFTree_weight]
    omega
  have hB_card : B.ncard = n - 1 := by
    rw [Set.ncard_image_of_injective _ Nat.cast_injective]
    have hset : {k : ℕ | k < n - 1} = (Finset.range (n - 1) : Set ℕ) := by
      ext k; simp
    rw [hset, Set.ncard_coe_finset, Finset.card_range]
  have hdiff := Set.ncard_sdiff_add_ncard_of_subset hBA hfinA
  rw [hB_card] at hdiff
  rw [hdiff]
  have hinjA : Set.InjOn FTree.ord {f : FTree | f.IsCanon ∧ f.weight ≤ n} :=
    fun _ hf₁ _ hf₂ heq => FTree.ord_injective_on_canon hf₁.1 hf₂.1 heq
  have hA_card : A.ncard = ({f : FTree | f.IsCanon ∧ f.weight ≤ n} : Set FTree).ncard :=
    Set.InjOn.ncard_image hinjA
  rw [hA_card]
  have hfin_eq : hfin_set.toFinset =
      (Finset.Icc 1 n).biUnion (fun k => (finite_canon_weight k).toFinset) := by
    ext f
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_Icc]
    exact ⟨fun h => ⟨f.weight, ⟨f.weight_pos, h.2⟩, ⟨h.1, rfl⟩⟩,
      fun ⟨_, ⟨_, hk⟩, ⟨hc, hw⟩⟩ => ⟨hc, hw ▸ hk⟩⟩
  rw [Set.ncard_eq_toFinset_card _ hfin_set, hfin_eq, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro k _
    exact (Set.ncard_eq_toFinset_card _ (finite_canon_weight k)).symm
  · intro i _ j _ hij
    change Disjoint (finite_canon_weight i).toFinset (finite_canon_weight j).toFinset
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    simp only [Set.Finite.mem_toFinset] at hf₁ hf₂
    exact hij (hf₁.2.symm.trans hf₂.2)

theorem a_eq_sum_range_t (n : ℕ) (hn : 1 ≤ n) :
    OMA.S_oeis_a199812.a n + (n - 1) = ∑ i ∈ Finset.range n, t (i + 1) := by
  rw [a_eq_sum_t n hn]
  apply Finset.sum_bij (fun k _ => k - 1)
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    simp only [Finset.mem_range]
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    refine ⟨i + 1, ?_, by omega⟩
    simp only [Finset.mem_Icc]
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    congr 1
    omega

end Otter

open OMA.S_oeis_a199812 Filter Asymptotics

theorem OMA.solution : type_of% @OMA.S_oeis_a199812.main :=
  Otter.asymptotic a Otter.t Otter.t_zero Otter.t_one Otter.t_rec Otter.t_le_four_pow
    Otter.a_eq_sum_range_t
