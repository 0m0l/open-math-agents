import OMAStatements.S_mo_443892

-- Problem: Does $p$-adic Baker theorem holds in the given case?
-- Upstream: formal-conjectures statements/mo-443892.lean:0 (declaration OMA.S_mo_443892.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

open OMA.S_mo_443892

namespace MO443892

/-- Special case of the normalized statement: rational coefficients are excluded by
ℚ-linear independence alone. -/
theorem no_rat_relation (p n : ℕ) [Fact p.Prime] (L : Fin n → ℂ_[p])
    (hli : LinearIndependent ℚ L) (i : Fin n) (q : Fin n → ℚ) :
    L i ≠ ∑ j ∈ Finset.univ.erase i, (q j : ℂ_[p]) * L j := by
  intro h
  classical
  let g : Fin n → ℚ := fun j => if j = i then -1 else q j
  have hz := Fintype.linearIndependent_iff.mp hli g
  refine absurd (hz ?_ i) (by simp [g])
  simp_rw [Rat.smul_def]
  rw [← Finset.add_sum_erase Finset.univ (fun j => (g j : ℂ_[p]) * L j) (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, (g j : ℂ_[p]) * L j =
      ∑ j ∈ Finset.univ.erase i, (q j : ℂ_[p]) * L j := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp only [g, hji, if_false]
  rw [hrest, ← h]
  simp [g]

section general

variable {p : ℕ} [Fact p.Prime]

/-- General-prime version of the cast lower bound: `1 / k ≤ ‖(k : ℂ_[p])‖`. -/
theorem norm_natCast_ge_gen (k : ℕ) (hk : 0 < k) : 1 / (k : ℝ) ≤ ‖(k : ℂ_[p])‖ := by
  have h1 : (k : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] ((k : ℚ) : ℚ_[p]) := by
    rw [map_ratCast]; push_cast; rfl
  rw [h1, norm_algebraMap', Padic.eq_padicNorm]
  have hv := Nat.le_of_dvd hk (pow_padicValNat_dvd (p := p) (n := k))
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [padicNorm.eq_zpow_of_nonzero hk0]
  push_cast
  rw [padicValRat.of_nat, zpow_neg, zpow_natCast, one_div]
  exact inv_anti₀ (by positivity) (by exact_mod_cast hv)

/-- The `n`-th term of the logarithm series, for a general prime. -/
noncomputable def termG (x : ℂ_[p]) (n : ℕ) : ℂ_[p] :=
  (-1 : ℂ_[p]) ^ n * x ^ (n + 1) / ((n + 1 : ℕ) : ℂ_[p])

theorem termG_norm_le (x : ℂ_[p]) (n : ℕ) :
    ‖termG x n‖ ≤ ((n + 1 : ℕ) : ℝ) * ‖x‖ ^ (n + 1) := by
  have hk := norm_natCast_ge_gen (p := p) (n + 1) (Nat.succ_pos n)
  have hpos : 0 < ‖((n + 1 : ℕ) : ℂ_[p])‖ := lt_of_lt_of_le (by positivity) hk
  rw [termG, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    div_le_iff₀ hpos]
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have : ((n + 1 : ℕ) : ℝ) * ‖((n + 1 : ℕ) : ℂ_[p])‖ ≥ 1 := by
    rw [ge_iff_le, ← div_le_iff₀' hn]; exact hk
  nlinarith [pow_nonneg (norm_nonneg x) (n + 1)]

/-- The p-adic logarithm series converges on the open unit disc around `1`, for any prime. -/
theorem padicLog_summable (y : ℂ_[p]) (hy : ‖y - 1‖ < 1) :
    Summable (fun n : ℕ => (-1 : ℂ_[p]) ^ n * (y - 1) ^ (n + 1) / ((n + 1 : ℕ) : ℂ_[p])) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  have h := (tendsto_self_mul_const_pow_of_lt_one (norm_nonneg (y - 1)) hy).comp
    (Filter.tendsto_add_atTop_nat 1)
  refine squeeze_zero_norm (fun n => ?_) h
  simpa [termG] using termG_norm_le (y - 1) n

end general

section powerLimits

open Filter Topology
variable {p : ℕ} [Fact p.Prime]

theorem chooseLimit (k : ℕ) :
    Tendsto (fun r : ℕ => (((p ^ r - 1).choose k : ℕ) : ℂ_[p]))
      atTop (𝓝 ((-1 : ℂ_[p]) ^ k)) := by
  have hp := (Fact.out : p.Prime)
  have hsmall : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap']
    exact Padic.norm_p_lt_one
  induction k with
  | zero => simp
  | succ k ih =>
    have h := (ih.mul (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hsmall).sub_const
      1).sub_const (k : ℂ_[p]))).div_const ((k : ℂ_[p]) + 1)
    have hk : (k : ℂ_[p]) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [show (-1 : ℂ_[p]) ^ k * (0 - 1 - k) / (k + 1) = (-1) ^ (k + 1) by
      rw [div_eq_iff hk]; ring] at h
    refine h.congr' ?_
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hp.one_lt).eventually
      (eventually_ge_atTop (k + 1))] with r hr
    change k + 1 ≤ p ^ r at hr
    rw [div_eq_iff hk]
    have e := congrArg (Nat.cast : ℕ → ℂ_[p]) (Nat.choose_succ_right_eq (p ^ r - 1) k)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ p ^ r - 1),
      Nat.cast_sub (by omega : 1 ≤ p ^ r), Nat.cast_pow, Nat.cast_add, Nat.cast_one] at e
    exact e.symm

theorem binomialQuot (x : ℂ_[p]) (m : ℕ) :
    ( (1 + x) ^ (m + 1) - 1) / ((m + 1 : ℕ) : ℂ_[p]) =
      ∑' k : ℕ, ((m.choose k : ℂ_[p]) * x ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[p])) := by
  rw [tsum_eq_sum (s := Finset.range (m + 1)) (fun k hk => by
    rw [Finset.mem_range] at hk
    simp [Nat.choose_eq_zero_of_lt (show m < k by omega)]),
    add_comm 1 x, add_pow, Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have e := congrArg (Nat.cast : ℕ → ℂ_[p]) (Nat.add_one_mul_choose_eq m k)
  rw [Nat.cast_mul, Nat.cast_mul] at e
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))]
  linear_combination -x ^ (k + 1) * e

/-- The binomial expansion of the difference quotient converges termwise to the
logarithm series. The factor from the binomial coefficient has norm at most one. -/
theorem logLimit {a : ℂ_[p]} (ha : ‖a - 1‖ < 1) :
    Tendsto (fun r : ℕ => (a ^ (p ^ r) - 1) / (p : ℂ_[p]) ^ r) atTop
      (𝓝 (padicLog p a)) := by
  have hs : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * ‖a - 1‖ ^ (k + 1)) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖‖a - 1‖‖ < 1 by simpa using ha)
    simpa only [pow_one] using (summable_nat_add_iff 1).mpr h
  let f := fun r k : ℕ => (((p ^ r - 1).choose k : ℂ_[p]) *
    (a - 1) ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[p]))
  unfold padicLog
  have hpoint : ∀ k, Tendsto (fun r => f r k) atTop (𝓝 (termG (a - 1) k)) :=
    fun k => ((chooseLimit k).mul_const _).div_const _
  have hbound : ∀ᶠ r in atTop, ∀ k, ‖f r k‖ ≤ ((k + 1 : ℕ) : ℝ) * ‖a - 1‖ ^ (k + 1) := by
    refine Eventually.of_forall (fun r k => le_trans ?_ (termG_norm_le (a - 1) k))
    simp only [f, termG, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_natCast_le_one _ _) (by positivity))
      (by positivity)
  refine (tendsto_tsum_of_dominated_convergence hs hpoint hbound).congr' ?_
  refine Eventually.of_forall (fun r => ?_)
  have hp := (Fact.out : p.Prime)
  dsimp only [f]
  rw [← binomialQuot, Nat.sub_add_cancel (show 1 ≤ p ^ r by exact Nat.one_le_pow _ _ hp.pos),
    add_sub_cancel, Nat.cast_pow]

def PowerSlope (x d : ℂ_[p]) : Prop :=
  Tendsto (fun r : ℕ => (x ^ (p ^ r) - 1) / (p : ℂ_[p]) ^ r) atTop (𝓝 d)

theorem PowerSlope.mul {x y d e : ℂ_[p]} (h : PowerSlope x d) (g : PowerSlope y e) :
    PowerSlope (x * y) (d + e) := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hs : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap']
    exact Padic.norm_p_lt_one
  unfold PowerSlope at *
  have hy : Tendsto (fun r : ℕ => y ^ (p ^ r)) atTop (𝓝 1) := by
    have hg := (g.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hs)).add_const 1
    rw [mul_zero, zero_add] at hg
    refine hg.congr' (Eventually.of_forall (fun r => ?_))
    rw [div_mul_cancel₀ _ (pow_ne_zero r hp0), sub_add_cancel]
  have ht := (h.mul hy).add g
  rw [mul_one] at ht
  refine ht.congr' (Eventually.of_forall (fun r => ?_))
  simp only [mul_pow]; ring

theorem PowerSlope.pow {x d : ℂ_[p]} (h : PowerSlope x d) (k : ℕ) :
    PowerSlope (x ^ k) (k * d) := by
  induction k with
  | zero => simp [PowerSlope]
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

theorem monomialSlope {n : ℕ} {a : Fin n → ℂ_[p]}
    (ha : ∀ j, ‖a j - 1‖ < 1) (v : Fin n → ℕ) :
    PowerSlope (∏ j, (a j) ^ v j) (∑ j, (v j : ℂ_[p]) * padicLog p (a j)) := by
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp [PowerSlope]
  | @insert j s hjs ih =>
    rw [Finset.prod_insert hjs, Finset.sum_insert hjs]
    exact ((show PowerSlope (a j) (padicLog p (a j)) from logLimit (ha j)).pow _).mul ih

theorem monomial_injective {n : ℕ} {a : Fin n → ℂ_[p]}
    (ha : ∀ j, ‖a j - 1‖ < 1)
    (hli : LinearIndependent ℚ (fun j => padicLog p (a j))) {m : ℕ} (hm : 0 < m) :
    Function.Injective (fun v : Fin n → ℕ => (∏ j, (a j) ^ v j) ^ m) := by
  intro v w h
  have hv := (monomialSlope ha v).pow m
  have hw := (monomialSlope ha w).pow m
  change (∏ j, (a j) ^ v j) ^ m = (∏ j, (a j) ^ w j) ^ m at h
  rw [h] at hv
  have eq := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne') (tendsto_nhds_unique hv hw)
  have he := Fintype.linearIndependent_iff.mp hli (fun j => (v j : ℚ) - w j)
  simp only [sub_smul, Rat.smul_def, Rat.cast_natCast, Finset.sum_sub_distrib, eq,
    sub_self, forall_const] at he
  funext j
  exact_mod_cast sub_eq_zero.mp (he j)

end powerLimits

section interpolation

open Polynomial Filter Topology
variable {p : ℕ} [Fact p.Prime]

private theorem smallSum {ι : Type} (s : Finset ι) (f : ι → ℂ_[p])
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h i (by simp)) (ih (fun j hj => h j (by simp [hj]))))

private def Bound (P : Polynomial ℂ_[p]) (B : ℝ) : Prop :=
  ∀ k, ‖P.coeff k‖ ≤ B * (1 / 2 : ℝ) ^ k

private noncomputable def strip (a : ℂ_[p]) (P : Polynomial ℂ_[p]) := P /ₘ (X - C a)

private theorem strip_id (a : ℂ_[p]) (P : Polynomial ℂ_[p]) :
    C (P.eval a) + (X - C a) * strip a P = P := by
  rw [← modByMonic_X_sub_C_eq_C_eval]
  exact modByMonic_add_div _ _

private theorem Bound.strip_le {P : Polynomial ℂ_[p]} {B : ℝ} (hb : 0 ≤ B)
    (h : Bound P B) {a : ℂ_[p]} (ha : ‖a‖ ≤ 1) : Bound (strip a P) (B * (1 / 2)) := by
  intro k
  rw [strip, coeff_divByMonic_X_sub_C]
  refine smallSum _ _ (by positivity) (fun i hi => ?_)
  rw [norm_mul, norm_pow]
  have hik := (Finset.mem_Icc.mp hi).1
  calc
    _ ≤ 1 * (B * (1 / 2 : ℝ) ^ i) := mul_le_mul (pow_le_one₀ (norm_nonneg _) ha)
      (h i) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (B * (1 / 2 : ℝ) ^ (k+1)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hik) hb) zero_le_one
    _ = _ := by ring

private theorem Bound.eval_le {P : Polynomial ℂ_[p]} {B : ℝ} (hb : 0 ≤ B)
    (h : Bound P B) {a : ℂ_[p]} (ha : ‖a‖ ≤ 1) : ‖P.eval a‖ ≤ B := by
  rw [eval_eq_sum_range]
  refine smallSum _ _ hb (fun i _ => ?_)
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha)).trans
    ((h i).trans (mul_le_of_le_one_right hb (pow_le_one₀ (by norm_num) (by norm_num))))

private theorem Bound.deriv {P : Polynomial ℂ_[p]} {B : ℝ} (hb : 0 ≤ B)
    (h : Bound P B) : Bound (derivative P) B := by
  intro k
  rw [coeff_derivative, norm_mul, ← Nat.cast_succ]
  refine (mul_le_of_le_one_right (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one _ _)).trans ((h _).trans ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.le_succ k)) hb

private theorem strip_eval (a b : ℂ_[p]) (P : Polynomial ℂ_[p]) :
    P.eval b = P.eval a + (b - a) * (strip a P).eval b := by
  simpa using (congrArg (eval b) (strip_id a P)).symm

private theorem strip_deriv (a : ℂ_[p]) (P : Polynomial ℂ_[p]) (k : ℕ) :
    derivative^[k+1] P = C ((k+1 : ℕ) : ℂ_[p]) * derivative^[k] (strip a P) +
      (X - C a) * derivative^[k+1] (strip a P) := by
  induction k with
  | zero =>
    simpa [derivative_mul] using (congrArg derivative (strip_id a P)).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_add, derivative_mul, derivative_C, zero_mul,
      zero_add, derivative_mul, derivative_X_sub_C, one_mul, ← Function.iterate_succ_apply' (derivative (R := ℂ_[p])),
      ← Function.iterate_succ_apply' (derivative (R := ℂ_[p])), Nat.cast_succ (k+1), map_add, map_one]
    ring

private theorem strip_same (a : ℂ_[p]) (P : Polynomial ℂ_[p]) :
    (strip a P).eval a = (derivative P).eval a := by
  simpa using (congrArg (eval a) (strip_deriv a P 0)).symm

private theorem diff_estimate (P : Polynomial ℂ_[p]) (h : Bound P 1)
    (a b : ℂ_[p]) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hne : b - a ≠ 0) :
    ‖(P.eval b - P.eval a) / (b - a) - (derivative P).eval a‖ ≤ ‖b - a‖ := by
  rw [strip_eval a b P, add_sub_cancel_left, mul_div_cancel_left₀ _ hne,
    ← strip_same, strip_eval a b (strip a P), add_sub_cancel_left, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    ((((h.strip_le (by norm_num) ha).strip_le (by norm_num) ha).eval_le
      (by norm_num) hb).trans (by norm_num))

private def Van (P : ℕ → Polynomial ℂ_[p]) (s k : ℕ) : Prop :=
  Tendsto (fun r => (derivative^[k] (P r)).eval (s : ℂ_[p])) atTop (𝓝 0)

private theorem strip_limit {P : ℕ → Polynomial ℂ_[p]} {a b : ℕ} {x : ℂ_[p]}
    (ha : Van P a 0) (hb : Tendsto (fun r => (P r).eval (b : ℂ_[p])) atTop (𝓝 x)) :
    Tendsto (fun r => ((b : ℂ_[p]) - a) * (strip a (P r)).eval (b : ℂ_[p])) atTop (𝓝 x) := by
  have h := hb.sub (show Tendsto (fun r => (P r).eval (a : ℂ_[p])) atTop (𝓝 0) from ha)
  rw [sub_zero] at h
  exact h.congr' (Eventually.of_forall (fun r => by
    simp only [strip_eval (a : ℂ_[p]) (b : ℂ_[p]) (P r), add_sub_cancel_left]))

private theorem strip_van {P : ℕ → Polynomial ℂ_[p]} {a b : ℕ} (ha : Van P a 0)
    (hne : b ≠ a) (k : ℕ) (hb : ∀ j ≤ k, Van P b j) :
    Van (fun r => strip a (P r)) b k := by
  have hn : (b : ℂ_[p]) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  suffices Tendsto (fun r => ((b : ℂ_[p]) - a) * (derivative^[k]
      (strip a (P r))).eval (b : ℂ_[p])) atTop (𝓝 0) by
    simpa only [Van, zero_div, mul_div_cancel_left₀ _ hn] using this.div_const ((b : ℂ_[p]) - a)
  induction k with
  | zero => exact strip_limit (b := b) (x := 0) ha (hb 0 le_rfl)
  | succ k ih =>
    have prev := (ih (fun j hj => hb j (by omega))).div_const ((b : ℂ_[p]) - a)
    simp only [zero_div, mul_div_cancel_left₀ _ hn] at prev
    have h := hb (k+1) le_rfl
    unfold Van at h
    have ht := h.sub (prev.const_mul ((k+1 : ℕ) : ℂ_[p]))
    have eq := fun r => strip_deriv (a : ℂ_[p]) (P r) k
    simp only [mul_zero, sub_zero, eq, eval_add, eval_mul,
      eval_C, eval_sub, eval_X, add_sub_cancel_left] at ht
    exact ht

private theorem strip_self_van {P : ℕ → Polynomial ℂ_[p]} {a k : ℕ}
    (h : Van P a (k+1)) : Van (fun r => strip a (P r)) a k := by
  unfold Van at *
  have eq := fun r => strip_deriv (a : ℂ_[p]) (P r) k
  simp only [eq, eval_add, eval_mul, eval_C, eval_sub,
    eval_X, sub_self, zero_mul, add_zero] at h
  have hn : ((k+1 : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  simpa only [zero_div, mul_div_cancel_left₀ _ hn] using h.div_const ((k+1 : ℕ) : ℂ_[p])

/-- Strip off roots one at a time from the approximating polynomials. Each division
improves the coefficient bound by a factor of two. The remainders tend to zero. -/
private theorem interpolate {S T m : ℕ} (P : ℕ → Polynomial ℂ_[p]) {x : ℂ_[p]}
    (hP : ∀ r, Bound (P r) 1)
    (hV : ∀ s < S, ∀ k < T, Van P s k)
    (hlim : Tendsto (fun r => (P r).eval (m : ℂ_[p])) atTop (𝓝 x)) :
    ‖x‖ ≤ (1 / 2 : ℝ) ^ (S * T) := by
  suffices ∀ (d : ℕ) (ν : ℕ → ℕ), (∑ s ∈ Finset.range S, ν s) = d →
      ∀ (Q : ℕ → Polynomial ℂ_[p]) (B : ℝ) (y : ℂ_[p]), 0 ≤ B →
      (∀ r, Bound (Q r) B) → (∀ s < S, ∀ k < ν s, Van Q s k) →
      Tendsto (fun r => (Q r).eval (m : ℂ_[p])) atTop (𝓝 y) →
      ‖y‖ ≤ B * (1 / 2 : ℝ) ^ d by
    simpa using this (S*T) (fun _ => T) (by simp) P 1 x zero_le_one hP hV hlim
  intro d
  induction d with
  | zero =>
    intro ν _ Q B y hB hQ _ hy
    simpa using (le_of_tendsto hy.norm (Eventually.of_forall (fun r =>
      (hQ r).eval_le hB (IsUltrametricDist.norm_natCast_le_one _ _))))
  | succ d ih =>
    intro ν hd Q B y hB hQ hv hy
    obtain ⟨a, ha, hpos⟩ : ∃ a ∈ Finset.range S, ν a ≠ 0 := by
      by_contra! h
      rw [Finset.sum_eq_zero h] at hd
      omega
    have hva := hv a (Finset.mem_range.mp ha) 0 (Nat.pos_of_ne_zero hpos)
    by_cases he : m = a
    · subst m
      rw [tendsto_nhds_unique hy hva, norm_zero]
      positivity
    have hn : (m : ℂ_[p]) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
    let μ := fun s => if s = a then ν s - 1 else ν s
    have hμ : ∑ s ∈ Finset.range S, μ s = d := by
      rw [← Finset.add_sum_erase _ μ ha]
      rw [← Finset.add_sum_erase _ ν ha] at hd
      have e : ∑ s ∈ (Finset.range S).erase a, μ s =
          ∑ s ∈ (Finset.range S).erase a, ν s := by
        exact Finset.sum_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj))
      rw [e, show μ a = ν a - 1 by simp [μ]]
      omega
    have ht := (strip_limit hva hy).div_const ((m : ℂ_[p]) - a)
    simp only [mul_div_cancel_left₀ _ hn] at ht
    have hi := ih μ hμ (fun r => strip a (Q r)) (B * (1/2)) (y / ((m : ℂ_[p]) - a)) (by positivity)
      (fun r => (hQ r).strip_le hB (IsUltrametricDist.norm_natCast_le_one _ a))
    have hj : ∀ s < S, ∀ k < μ s, Van (fun r => strip a (Q r)) s k := by
      intro s hs k hk
      by_cases h : s = a
      · subst s
        simp only [μ, if_true] at hk
        exact strip_self_van (hv a hs _ (by omega))
      · simp only [μ, if_neg h] at hk
        exact strip_van hva h k (fun j hj => hv s hs j (by omega))
    have hh := hi hj ht
    have h1 : ‖(m : ℂ_[p]) - a‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      apply (IsUltrametricDist.norm_add_le_max _ _).trans
      rw [norm_neg]
      exact max_le (IsUltrametricDist.norm_natCast_le_one _ _)
        (IsUltrametricDist.norm_natCast_le_one _ _)
    calc
      ‖y‖ = ‖y / ((m : ℂ_[p]) - a)‖ * ‖(m : ℂ_[p]) - a‖ := by
        rw [← norm_mul, div_mul_cancel₀ _ hn]
      _ ≤ _ := (mul_le_of_le_one_right (norm_nonneg _) h1).trans (hh.trans (by
        rw [pow_succ]; exact le_of_eq (by ring)))

/-- Newton polynomial for the function on natural numbers sending s to z^s. -/
private noncomputable def approxPow (z : ℂ_[p]) (r : ℕ) : Polynomial ℂ_[p] :=
  ∑ k ∈ Finset.range (r+1), C ((z-1)^k / (k.factorial : ℂ_[p])) * descPochhammer ℂ_[p] k

private theorem approxPow_eval (z : ℂ_[p]) {s r : ℕ} (hs : s ≤ r) :
    (approxPow z r).eval (s : ℂ_[p]) = z ^ s := by
  rw [approxPow, eval_finsetSum]
  calc
    _ = ∑ k ∈ Finset.range (r+1), (z-1)^k * (s.choose k : ℂ_[p]) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
    _ = ∑ k ∈ Finset.range (s+1), (z-1)^k * (s.choose k : ℂ_[p]) := by
      symm
      exact Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hk => by
        rw [Finset.mem_range] at hk
        simp [Nat.choose_eq_zero_of_lt (show s < k by omega)])
    _ = z ^ s := by simpa using (add_pow (z-1) 1 s).symm

private theorem approxPow_bound {z : ℂ_[p]} (hz : ‖z-1‖ * p ≤ 1/2) (r : ℕ) :
    Bound (approxPow z r) 1 := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  intro i
  rw [approxPow, finsetSum_coeff, one_mul]
  refine smallSum _ _ (by positivity) (fun k _ => ?_)
  rw [coeff_C_mul]
  rcases lt_or_ge k i with hki | hki
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [descPochhammer_natDegree]; exact hki),
      mul_zero, norm_zero]
    positivity
  have hc : ‖(descPochhammer ℂ_[p] k).coeff i‖ ≤ 1 := by
    rw [← descPochhammer_map (Int.castRingHom ℂ_[p]), coeff_map]
    exact IsUltrametricDist.norm_intCast_le_one _ _
  have hf : ‖(k.factorial : ℂ_[p])‖⁻¹ ≤ (p : ℝ) ^ k := by
    have h0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) k.factorial, norm_algebraMap',
      ← Rat.cast_natCast, Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero h0]
    push_cast
    rw [padicValRat.of_nat, zpow_neg, inv_inv, zpow_natCast]
    exact pow_le_pow_right₀ hp (padicValNat_factorial_le p k)
  rw [norm_mul, norm_div, norm_pow, div_eq_mul_inv]
  refine (mul_le_of_le_one_right (by positivity) hc).trans
    ((mul_le_mul_of_nonneg_left hf (by positivity)).trans ?_)
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hz k).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hki)

private theorem diff_limit {P : ℕ → Polynomial ℂ_[p]} {f : ℕ → ℂ_[p]} {s : ℕ} {d : ℂ_[p]}
    (hP : ∀ r, Bound (P r) 1)
    (hf : ∀ m : ℕ, Tendsto (fun r => (P r).eval (m : ℂ_[p])) atTop (𝓝 (f m)))
    (hd : Tendsto (fun k : ℕ => (f (s + p ^ k) - f s) / (p : ℂ_[p]) ^ k) atTop (𝓝 d)) :
    Tendsto (fun r => (derivative (P r)).eval (s : ℂ_[p])) atTop (𝓝 d) := by
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hs : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap']
    exact Padic.norm_p_lt_one
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hε : 0 < ε / 3 := by positivity
  obtain ⟨k, hk, hk'⟩ := ((Metric.tendsto_nhds.mp hd _ hε).and
    (Metric.tendsto_nhds.mp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hs) _ hε)).exists
  rw [dist_zero_right] at hk'
  let b := s + p ^ k
  have e : (b : ℂ_[p]) - s = (p : ℂ_[p]) ^ k := by simp [b]
  have h := ((hf b).sub (hf s)).div_const ((p : ℂ_[p]) ^ k)
  filter_upwards [Metric.tendsto_nhds.mp h _ hε] with r hr
  have h1 := diff_estimate (P r) (hP r) (s : ℂ_[p]) (b : ℂ_[p])
    (IsUltrametricDist.norm_natCast_le_one _ _) (IsUltrametricDist.norm_natCast_le_one _ _)
    (by rw [e]; exact pow_ne_zero _ hp0)
  rw [e, ← dist_eq_norm, dist_comm] at h1
  exact lt_of_le_of_lt (dist_triangle _ _ _) (show
      dist ((derivative (P r)).eval (s : ℂ_[p])) ((eval (b : ℂ_[p]) (P r) -
      eval (s : ℂ_[p]) (P r)) / (p : ℂ_[p]) ^ k) + _ < ε from
    lt_of_le_of_lt (add_le_add h1 (dist_triangle _ ((f b - f s) / (p : ℂ_[p]) ^ k) _))
      (by dsimp only [b] at *; linarith))

private theorem iter_limit {z d : ℂ_[p]} (hz : ‖z-1‖ * p ≤ 1/2) (hd : PowerSlope z d)
    (k s : ℕ) : Tendsto (fun r => (derivative^[k] (approxPow z r)).eval (s : ℂ_[p]))
      atTop (𝓝 (d^k * z^s)) := by
  induction k generalizing s with
  | zero =>
    simp only [pow_zero, one_mul, Function.iterate_zero_apply]
    exact tendsto_nhds_of_eventually_eq ((eventually_ge_atTop s).mono
      (fun r hr => approxPow_eval z hr))
  | succ k ih =>
    have hb : ∀ r, Bound (derivative^[k] (approxPow z r)) 1 := by
      intro r
      clear ih
      induction k with
      | zero => exact approxPow_bound hz r
      | succ k h =>
        rw [Function.iterate_succ_apply']
        exact h.deriv zero_le_one
    simp only [Function.iterate_succ_apply' (derivative (R := ℂ_[p])) k]
    refine diff_limit (s := s) (f := fun m => d^k * z^m) hb ih ?_
    unfold PowerSlope at hd
    have hh := hd.const_mul (d^k * z^s)
    rw [show d^k * z^s * d = d^(k+1) * z^s by ring] at hh
    refine hh.congr' (Eventually.of_forall (fun r => ?_))
    simp only [pow_add]
    ring

/-- Vanishing of the first T moments at S consecutive points gives exponential
smallness at every natural number. The slopes supply the derivatives. -/
theorem power_interpolate {ι : Type} [Fintype ι] (z d c : ι → ℂ_[p]) {S T : ℕ}
    (hz : ∀ j, ‖z j-1‖ * p ≤ 1/2) (hd : ∀ j, PowerSlope (z j) (d j))
    (hc : ∀ j, ‖c j‖ ≤ 1)
    (hv : ∀ s < S, ∀ k < T, ∑ j, c j * (d j ^ k * z j ^ s) = 0) (m : ℕ) :
    ‖∑ j, c j * z j ^ m‖ ≤ (1 / 2 : ℝ) ^ (S * T) := by
  let P := fun r => ∑ j, C (c j) * approxPow (z j) r
  have hlim : ∀ k s : ℕ, Tendsto (fun r => (derivative^[k] (P r)).eval (s : ℂ_[p]))
      atTop (𝓝 (∑ j, c j * (d j ^ k * z j ^ s))) := by
    intro k s
    have h := tendsto_finsetSum Finset.univ
      (fun j _ => (iter_limit (hz j) (hd j) k s).const_mul (c j))
    have e : ∀ r, derivative^[k] (P r) =
        ∑ j, C (c j) * derivative^[k] (approxPow (z j) r) := by
      intro r
      clear h
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [Function.iterate_succ_apply', ih, map_sum, derivative_mul,
          derivative_C, zero_mul, zero_add]
    simp only [e, eval_finsetSum, eval_mul, eval_C]
    exact h
  refine interpolate (S := S) (T := T) (m := m) P ?_ ?_ ?_
  · intro r k
    unfold P
    rw [finsetSum_coeff]
    refine smallSum _ _ (by positivity) (fun j _ => ?_)
    rw [coeff_C_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc j)).trans (approxPow_bound (hz j) r k)
  · intro s hs k hk
    have h := hlim k s
    rw [hv s hs k hk] at h
    exact h
  · simpa using hlim 0 m

end interpolation

section arithmetic

variable {p d : ℕ} [Fact p.Prime]

/-- Rows of the matrix express multiplication by x on a rational basis b. -/
private def Acts (b : Fin d → ℂ_[p]) (M : Matrix (Fin d) (Fin d) ℤ) (x : ℂ_[p]) :=
  ∀ i, ∑ j, (M i j : ℂ_[p]) * b j = x * b i

private theorem Acts.mul {b : Fin d → ℂ_[p]} {M N : Matrix (Fin d) (Fin d) ℤ}
    {x y : ℂ_[p]} (h : Acts b M x) (g : Acts b N y) : Acts b (M*N) (x*y) := by
  unfold Acts at h g
  intro i
  simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, g]
  rw [← mul_assoc, mul_right_comm, ← h, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem Acts.det_ne {b : Fin d → ℂ_[p]} {M : Matrix (Fin d) (Fin d) ℤ}
    {x : ℂ_[p]} (h : Acts b M x) (hb : LinearIndependent ℚ b) (hx : x ≠ 0) :
    M.det ≠ 0 := by
  unfold Acts at h
  intro he
  obtain ⟨v, hv, hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr he
  have h0 : (∑ j, (v j : ℂ_[p]) * b j) * x = 0 := by
    calc
      _ = ∑ i, (v i : ℂ_[p]) * (x * b i) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = ∑ j, ((Matrix.vecMul v M j : ℤ) : ℂ_[p]) * b j := by
        simp only [← h, Matrix.vecMul, dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
          Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
      _ = 0 := by simp [hvM]
  have h1 := Fintype.linearIndependent_iff.mp hb (fun i => (v i : ℚ))
  simp only [Rat.smul_def, Rat.cast_intCast, (mul_eq_zero.mp h0).resolve_right hx] at h1
  apply hv
  funext i
  simpa using h1 (by trivial) i

private theorem Acts.det_norm {b : Fin d → ℂ_[p]} {M : Matrix (Fin d) (Fin d) ℤ}
    {x : ℂ_[p]} (h : Acts b M x) (hb : LinearIndependent ℚ b) (hd : 0 < d) :
    ‖(M.det : ℂ_[p])‖ ≤ ‖x‖ := by
  unfold Acts at h
  let i0 : Fin d := ⟨0, hd⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖b i‖)
    ⟨i0, Finset.mem_univ _⟩
  have he : (M.det : ℂ_[p]) * b i = x * ∑ j, (M.adjugate i j : ℂ_[p]) * b j := by
    calc
      _ = ∑ j, ((M.adjugate * M) i j : ℂ_[p]) * b j := by
        rw [Matrix.adjugate_mul]
        simp [Matrix.one_apply]
      _ = _ := by
        simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, h]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (hb.ne_zero i))
  rw [← norm_mul, he, norm_mul]
  refine mul_le_mul_of_nonneg_left (smallSum _ _ (norm_nonneg _) ?_) (norm_nonneg _)
  intro j hj
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans
    (hi j hj)

private def Ht (b : Fin d → ℂ_[p]) (H k : ℕ) (x : ℂ_[p]) :=
  ∃ M : Matrix (Fin d) (Fin d) ℤ, Acts b M x ∧ ∀ i j, |M i j| ≤ (H : ℤ)^k

variable {b : Fin d → ℂ_[p]} {H k l : ℕ} {x y : ℂ_[p]}

private theorem Ht.up (h : Ht b H k x) (hH : 1 ≤ H) (hkl : k ≤ l) : Ht b H l x := by
  obtain ⟨M, hM, hq⟩ := h
  exact ⟨M, hM, fun i j => (hq i j).trans (pow_le_pow_right₀ (by exact_mod_cast hH) hkl)⟩

private theorem htInt (b : Fin d → ℂ_[p]) (t : ℤ) (ht : |t| ≤ (H : ℤ)^k) :
    Ht b H k (t : ℂ_[p]) := by
  refine ⟨t • (1 : Matrix (Fin d) (Fin d) ℤ), ?_, ?_⟩
  · intro i
    simp [Matrix.one_apply]
  · intro i j
    by_cases he : i = j <;> simp [he, ht]

private theorem Ht.mul (h : Ht b H k x) (g : Ht b H l y) (hd : d ≤ H) :
    Ht b H (k + l + 1) (x*y) := by
  obtain ⟨M, hM, hm⟩ := h
  obtain ⟨N, hN, hn⟩ := g
  refine ⟨M*N, hM.mul hN, fun i j => ?_⟩
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin d, (H : ℤ)^k * (H : ℤ)^l := by
      refine Finset.sum_le_sum (fun t _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (hm i t) (hn t j) (abs_nonneg _) (by positivity)
    _ = (H : ℤ)^(k+l) * d := by simp [pow_add]; ring
    _ ≤ _ := by rw [pow_succ]; gcongr

private theorem Ht.pow (h : Ht b H k x) (hd : d ≤ H) (n : ℕ) :
    Ht b H ((k+1)*n) (x^n) := by
  induction n with
  | zero =>
    simpa using (htInt (H := H) (k := 0) b 1 (by simp))
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ, ← add_assoc]
    exact ih.mul h hd

private theorem htSum {ι : Type} (s : Finset ι) (f : ι → ℂ_[p])
    (hs : s.card ≤ H) (hf : ∀ i, Ht b H k (f i)) :
    Ht b H (k+1) (∑ i ∈ s, f i) := by
  choose M hM hm using hf
  refine ⟨∑ i ∈ s, M i, ?_, ?_⟩
  · intro i
    simp only [Matrix.sum_apply, Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => hM j i)
  · intro i j
    rw [Matrix.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ s, (H : ℤ)^k := Finset.sum_le_sum (fun t _ => hm t i j)
      _ = (H : ℤ)^k * s.card := by simp [mul_comm]
      _ ≤ _ := by rw [pow_succ]; gcongr

private theorem htProd {ι : Type} (s : Finset ι) (f : ι → ℂ_[p])
    (hd : d ≤ H) (hf : ∀ i, Ht b H k (f i)) :
    Ht b H ((k+1)*s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (htInt (H := H) (k := 0) b 1 (by simp))
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.mul_succ,
      ← add_assoc, mul_comm (f i)]
    exact ih.mul (hf i) hd

private theorem det_size {M : Matrix (Fin d) (Fin d) ℤ}
    (hd : Fintype.card (Equiv.Perm (Fin d)) ≤ H)
    (hm : ∀ i j, |M i j| ≤ (H : ℤ)^k) :
    |M.det| ≤ (H : ℤ)^(k*d+1) := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin d), (H : ℤ)^(k*d) := by
      refine Finset.sum_le_sum (fun σ _ => ?_)
      rw [abs_mul, Int.cast_id, Int.units_eq_one_or (Equiv.Perm.sign σ) |>.elim
        (fun e => show |(Equiv.Perm.sign σ : ℤ)| = 1 by simp [e])
        (fun e => by simp [e]), one_mul, Finset.abs_prod]
      simpa [pow_mul] using Finset.prod_le_prod (s := Finset.univ)
        (fun i _ => abs_nonneg (M (σ i) i)) (fun i _ => hm (σ i) i)
    _ = (H : ℤ)^(k*d) * Fintype.card (Equiv.Perm (Fin d)) := by simp [mul_comm]
    _ ≤ _ := by rw [pow_succ]; gcongr

/-- A nonzero determinant is an integer. Its ordinary size bounds how small its
p-adic norm can be, and the adjugate bounds that norm from above by the norm of x. -/
private theorem force_zero (h : Ht b H k x) (hb : LinearIndependent ℚ b) (hd : 0 < d)
    (hH : Fintype.card (Equiv.Perm (Fin d)) ≤ H) {h₀ N : ℕ} (hh : H ≤ 2^h₀)
    (hN : h₀ * (k*d+1) < N) (hx : ‖x‖ ≤ (1/2 : ℝ)^N) : x = 0 := by
  by_contra hn
  obtain ⟨M, hM, hm⟩ := h
  have h0 := hM.det_ne hb hn
  have hl := norm_natCast_ge_gen (p := p) M.det.natAbs (Int.natAbs_pos.mpr h0)
  have he : ‖(M.det.natAbs : ℂ_[p])‖ = ‖(M.det : ℂ_[p])‖ := by
    rcases Int.natAbs_eq_iff.mp (rfl : M.det.natAbs = _) with e | e
    · conv_rhs => rw [e, Int.cast_natCast]
    · conv_rhs => rw [e, Int.cast_neg, Int.cast_natCast, norm_neg]
  rw [he] at hl
  have hu := hl.trans ((hM.det_norm hb hd).trans hx)
  have h1 : M.det.natAbs ≤ H^(k*d+1) := by
    have hj := det_size hH hm
    rw [← Int.natCast_natAbs] at hj
    exact_mod_cast hj
  have h2 : M.det.natAbs < 2^N := by
    refine h1.trans_lt ((Nat.pow_le_pow_left hh _).trans_lt ?_)
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) hN
  rw [one_div_pow, one_div, one_div] at hu
  exact (not_le_of_gt (inv_strictAnti₀ (by positivity : (0 : ℝ) < M.det.natAbs)
    (show (M.det.natAbs : ℝ) < 2^N by exact_mod_cast h2))) hu

/-- Pigeonhole the integer matrices for all row sums to get a bounded integer
vector annihilating every row. -/
private theorem aux_exists {ι ρ : Type} [Fintype ι] [Fintype ρ] (A : ρ → ι → ℂ_[p])
    (hb : LinearIndependent ℚ b) (hd : 0 < d) (hdH : d ≤ H) (hH : 4 ≤ H)
    (hι : Fintype.card ι ≤ H) (hk : 4 ≤ k)
    (hρ : 4*d*d*Fintype.card ρ < Fintype.card ι)
    (ha : ∀ r i, Ht b H k (A r i)) :
    ∃ c : ι → ℤ, (∃ i, c i ≠ 0) ∧ (∀ i, |c i| ≤ (H : ℤ)^k) ∧
      ∀ r, ∑ i, (c i : ℂ_[p]) * A r i = 0 := by
  classical
  let V := ι → Fin (H^k)
  let F := fun (u : V) (r : ρ) => ∑ i, ((u i).val : ℂ_[p]) * A r i
  have hu : ∀ (u : V) i, ((u i).val : ℤ) ≤ (H : ℤ)^k :=
    fun u i => by exact_mod_cast (u i).isLt.le
  have hF : ∀ u r, Ht b H (k+k+1+1) (F u r) := by
    intro u r
    refine htSum _ _ (by simpa) (fun i => Ht.mul ?_ (ha r i) hdH)
    simpa using htInt b (u i).val (H := H) (k := k) (by simpa using hu u i)
  choose M hM hm using hF
  let L := (H : ℤ)^(k+k+1+1)
  have ht : 2*L < (H : ℤ)^(4*k) := by
    have hh : 4 ≤ (H : ℤ) := by omega
    calc
      _ < L * H := by
        rw [mul_comm 2]
        exact mul_lt_mul_of_pos_left (by omega) (by unfold L; positivity)
      _ = (H : ℤ)^(k+k+1+1+1) := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by omega) (by omega)
  let encode : V → ρ → Fin d → Fin d → Fin (H^(4*k)) := fun u r i j =>
    ⟨(M u r i j + L).toNat, by
      have he : M u r i j ≤ L := (abs_le.mp (hm u r i j)).2
      have hHt : ((H^(4*k) : ℕ) : ℤ) = (H : ℤ)^(4*k) := by push_cast; rfl
      have hL : 0 ≤ L := by unfold L; positivity
      omega⟩
  have hcard : Fintype.card (ρ → Fin d → Fin d → Fin (H^(4*k))) < Fintype.card V := by
    simp only [V, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
    apply Nat.pow_lt_pow_right (by omega)
    convert Nat.mul_lt_mul_of_pos_left hρ (show 0 < k by omega) using 1
    ring
  obtain ⟨u, v, huv, hne⟩ := Fintype.exists_ne_map_eq_of_card_lt encode hcard
  have heq : M u = M v := by
    funext r
    ext i j
    have h := congrArg Fin.val (congrFun (congrFun (congrFun hne r) i) j)
    dsimp [encode] at h
    have hu' : -L ≤ M u r i j := (abs_le.mp (hm u r i j)).1
    have hv' : -L ≤ M v r i j := (abs_le.mp (hm v r i j)).1
    omega
  refine ⟨fun i => ((u i).val : ℤ) - (v i).val, ?_, ?_, ?_⟩
  · by_contra! he
    exact huv (funext (fun i => Fin.ext (by have := he i; omega)))
  · intro i
    have := hu u i
    have := hu v i
    dsimp only
    exact abs_le.mpr (by constructor <;> omega)
  · intro r
    let i : Fin d := ⟨0,hd⟩
    have h := hM u r i
    rw [heq, hM v r i] at h
    have e := mul_right_cancel₀ (hb.ne_zero i) h
    simp only [Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr e.symm

private theorem acts_small (hb : LinearIndependent ℚ b) (hd : 0 < d)
    {M : Matrix (Fin d) (Fin d) ℤ} (h : Acts b M x) : ‖x‖ ≤ 1 := by
  let i0 : Fin d := ⟨0, hd⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖b i‖)
    ⟨i0, Finset.mem_univ _⟩
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (hb.ne_zero i))
  rw [one_mul, ← norm_mul, ← h i]
  refine smallSum _ _ (norm_nonneg _) (fun j hj => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans
    (hi j hj)

private theorem prepare {ι : Type} [Fintype ι] (a : ι → ℂ_[p])
    (ha : ∀ i, IsAlgebraic ℚ (a i)) :
    ∃ (d D W : ℕ) (b : Fin d → ℂ_[p]), 0 < d ∧ 0 < D ∧ LinearIndependent ℚ b ∧
      ∀ H ≥ W, D ≤ H ∧ ∀ i, Ht b H 1 (D * a i) := by
  classical
  let K := IntermediateField.adjoin ℚ (Set.range a)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩
    exact (ha i).isIntegral)
  let d := Module.finrank ℚ K
  let e := Module.finBasis ℚ K
  let b : Fin d → ℂ_[p] := fun i => (e i : ℂ_[p])
  let A : ι → K := fun i => ⟨a i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩
  let J := ι × Fin d × Fin d
  let q := fun j : J => e.repr (A j.1 * e j.2.1) j.2.2
  let D := ∏ j : J, (q j).den
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => (q j).den_ne_zero)
  have hq : ∀ j : J, ∃ t : ℤ, (t : ℚ) = (D : ℚ) * q j := by
    intro j
    obtain ⟨k,hk⟩ : (q j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    refine ⟨(q j).num * (k : ℤ), ?_⟩
    rw [hk, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ← Rat.mul_den_eq_num]
    ring
  choose t ht using hq
  let W := D + Finset.univ.sup (fun j : J => (t j).natAbs)
  refine ⟨d, D, W, b, Module.finrank_pos, Nat.pos_of_ne_zero hD, ?_, ?_⟩
  · exact e.linearIndependent.map' K.val.toLinearMap
      (LinearMap.ker_eq_bot.mpr (fun _ _ h => Subtype.ext h))
  intro H hH
  refine ⟨le_trans (Nat.le_add_right _ _) hH, fun i => ⟨Matrix.of (fun j k => t (i,j,k)), ?_, ?_⟩⟩
  · intro j
    have he : ∑ k, (q (i,j,k) : ℂ_[p]) * b k = a i * b j := by
      have hr := congrArg K.val (e.sum_repr (A i * e j))
      simp only [map_sum, Rat.smul_def, map_mul] at hr
      exact hr
    rw [mul_assoc, ← he, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.of_apply, ← mul_assoc, ← Rat.cast_intCast, ht, Rat.cast_mul, Rat.cast_natCast]
  · intro j k
    rw [Matrix.of_apply, pow_one, ← Int.natCast_natAbs]
    have h1 : (t (i,j,k)).natAbs ≤ H :=
      (Finset.le_sup (f := fun j : J => (t j).natAbs) (Finset.mem_univ (i,j,k))).trans
        ((Nat.le_add_left _ D).trans hH)
    exact_mod_cast h1

end arithmetic

section extrapolation

variable {p : ℕ} [Fact p.Prime] {ι τ : Type} [Fintype ι] [Fintype τ]

private noncomputable def wt (θ : ι → τ → ℂ_[p]) (t : τ → ℕ) (v : ι) :=
  ∏ j, θ v j ^ t j

private theorem vanishHigher (θ : ι → τ → ℂ_[p]) (ω : τ → ℂ_[p]) (z c : ι → ℂ_[p])
    (s R : ℕ) (h : ∀ t : τ → ℕ, (∀ j, t j < R) →
      ∑ v, (c v * wt θ t v) * z v ^ s = 0)
    (k : ℕ) (t : τ → ℕ) (ht : ∀ j, t j + k < R) :
    ∑ v, (c v * wt θ t v) * ((∑ j, ω j * θ v j)^k * z v ^ s) = 0 := by
  classical
  induction k generalizing t with
  | zero => simpa using h t (by simpa using ht)
  | succ k ih =>
    let u := fun j l => t l + if l = j then 1 else 0
    have he : ∀ j v, wt θ (u j) v = wt θ t v * θ v j := by
      intro j v
      simp only [wt, u, pow_add, Finset.prod_mul_distrib]
      simp [apply_ite]
    simp only [pow_succ, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hh := ih (u j) (fun l => by
      have := ht l
      unfold u
      split <;> omega)
    rw [← mul_zero (ω j), ← hh, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => by rw [he]; ring)

private theorem vandermonde_end {z c : ι → ℂ_[p]} (hz : Function.Injective z)
    (hc : ∃ v, c v ≠ 0)
    (h : ∀ m < Fintype.card ι, ∑ v, c v * z v ^ m = 0) : False := by
  let e := (Fintype.equivFin ι).symm
  have h0 : (c ∘ e) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (hz.comp e.injective)
    intro i
    exact (e.sum_comp (fun v => c v * z v ^ i.val)).trans (h i i.isLt)
  obtain ⟨v,hv⟩ := hc
  obtain ⟨i,rfl⟩ := e.surjective v
  exact hv (congrFun h0 i)

/-- Extend the vanishing range while spending T orders of differentiation per step.
Scaling z by U clears denominators for the arithmetic estimates. -/
private theorem extrapolate {d H h S T B K : ℕ} {b : Fin d → ℂ_[p]}
    (hb : LinearIndependent ℚ b) (hd : 0 < d) (hdH : d ≤ H) (hH : 4 ≤ H)
    (hperm : Fintype.card (Equiv.Perm (Fin d)) ≤ H) (hh : H ≤ 2^h)
    (hι : Fintype.card ι ≤ H) (hend : Fintype.card ι ≤ S * B^K)
    (hcount : 4*d*d*(S * ((K+1)*T)^Fintype.card τ) < Fintype.card ι)
    (k : ℕ → ℕ) (hk : 4 ≤ k S)
    (hgap : ∀ r ≥ S, h * ((k S + k (r*B) + 1 + 1)*d+1) < r*T)
    (hB : 1 ≤ B) (hT : 0 < T)
    (θ : ι → τ → ℂ_[p]) (ω : τ → ℂ_[p]) (z : ι → ℂ_[p]) (U : ℂ_[p])
    (hθ : ∀ v j, ‖θ v j‖ ≤ 1) (hhU : ‖U‖ ≤ 1)
    (hU : U ≠ 0) (hinj : Function.Injective z)
    (hz : ∀ v, ‖z v - 1‖ * p ≤ 1/2)
    (hslope : ∀ v, PowerSlope (z v) (∑ j, ω j * θ v j))
    (hrow : ∀ r ≥ S, ∀ s < r, ∀ t : τ → ℕ, (∀ j, t j < (K+1)*T) →
      ∀ v, Ht b H (k r) (wt θ t v * (U * z v)^s)) : False := by
  classical
  let R := Fin S × (τ → Fin ((K+1)*T))
  let A : R → ι → ℂ_[p] := fun r v =>
    wt θ (fun j => (r.2 j).val) v * (U * z v)^r.1.val
  have hA : ∀ r v, Ht b H (k S) (A r v) :=
    fun r => hrow S le_rfl _ r.1.isLt _ (fun j => (r.2 j).isLt)
  have hsize : 4*d*d*Fintype.card R < Fintype.card ι := by
    simpa [R, Fintype.card_fun] using hcount
  obtain ⟨c, hne, hc, hcA⟩ := aux_exists A hb hd hdH hH hι hk hsize hA
  let F := fun (t : τ → ℕ) (s : ℕ) =>
    ∑ v, ((c v : ℂ_[p]) * wt θ t v) * z v ^ s
  have he : ∀ t s, U^s * F t s =
      ∑ v, (c v : ℂ_[p]) * (wt θ t v * (U * z v)^s) := by
    intro t s
    unfold F
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => by rw [mul_pow]; ring)
  have hall : ∀ l ≤ K, ∀ s < S * B^l, ∀ t : τ → ℕ,
      (∀ j, t j < (K+1-l)*T) → F t s = 0 := by
    intro l
    induction l with
    | zero =>
      intro _ s hs t ht
      simp only [pow_zero, mul_one] at hs
      simp only [Nat.sub_zero] at ht
      apply (mul_eq_zero.mp ((he t s).trans (hcA (⟨s,hs⟩, fun j => ⟨t j,ht j⟩)))).resolve_left
      exact pow_ne_zero _ hU
    | succ l ih =>
      intro hl s hs t ht
      let r := S * B^l
      have hr : S ≤ r := Nat.le_mul_of_pos_right S (Nat.pow_pos (by omega))
      rw [pow_succ, ← mul_assoc] at hs
      have ht' : ∀ j, t j < (K+1)*T := fun j =>
        (ht j).trans_le (Nat.mul_le_mul_right T (Nat.sub_le _ _))
      have hv : ∀ u < r, ∀ j < T, ∑ v, ((c v : ℂ_[p]) * wt θ t v) *
          ((∑ i, ω i * θ v i)^j * z v ^ u) = 0 := by
        intro u hu j hj
        refine vanishHigher θ ω z (fun v => c v) u _ (ih (by omega) u hu) j t ?_
        intro i
        rw [show K+1-l = K+1-(l+1)+1 by omega, Nat.add_mul, one_mul]
        exact Nat.add_lt_add (ht i) hj
      have hc' : ∀ v, ‖(c v : ℂ_[p]) * wt θ t v‖ ≤ 1 := by
        intro v
        rw [norm_mul, wt, norm_prod]
        apply mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one _ _) (by positivity)
        exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hθ v j))
      have hu : ‖F t s‖ ≤ (1/2 : ℝ)^(r*T) :=
        power_interpolate z _ _ hz hslope hc' hv s
      have hsmall : ‖U^s * F t s‖ ≤ (1/2 : ℝ)^(r*T) := by
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hhU)).trans hu
      apply (mul_eq_zero.mp (force_zero _ hb hd hperm hh (hgap r hr) hsmall)).resolve_left
      · exact pow_ne_zero _ hU
      rw [he]
      refine htSum _ _ (by simpa) (fun v => ?_)
      exact (htInt b (c v) (hc v)).mul
        (hrow _ (hr.trans (Nat.le_mul_of_pos_right r hB)) s hs t ht' v) hdH
  apply vandermonde_end (c := fun v => (c v : ℂ_[p])) hinj
  · simpa using hne
  intro m hm
  have h0 := hall K le_rfl m (hm.trans_le hend) (fun _ => 0) (fun _ => by simpa using hT)
  simpa [F, wt] using h0

end extrapolation


section parameters

private theorem count_bound (q d B K L : ℕ) (hL : L = B^(3*q+4))
    (hB : 4*d*d*(K+1)^q < B) (hb : 0 < B) :
    4*d*d*(B^3*((K+1)*(L*B^3))^q) < L^(q+1) := by
  have hl : 0 < L := hL.symm ▸ Nat.pow_pos hb
  calc
    _ = 4*d*d*(K+1)^q * (B^3 * L^q * (B^3)^q) := by rw [mul_pow, mul_pow]; ring
    _ < B * (B^3 * L^q * (B^3)^q) := by gcongr
    _ = L^(q+1) := by
      rw [← pow_mul, pow_succ L, hL, pow_add B (3*q) 4]
      ring

private theorem gap_bound (d B K C L r : ℕ)
    (hB : K * ((C+C+1+1)*d+1) < B)
    (hL : 0 < L) (hr : B^3 ≤ r) (hb : 1 ≤ B) :
    B*K * ((C*L*B^3 + C*L*(r*B) + 1 + 1)*d+1) < r*(L*B^3) := by
  have h₁ : 1 ≤ L*r*B := by
    have : 0 < r := lt_of_lt_of_le (by positivity) hr
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h₂ : B^3 ≤ r*B := hr.trans (Nat.le_mul_of_pos_right r hb)
  calc
    _ ≤ B*K * ((C*L*(r*B) + C*L*(r*B) + L*r*B + L*r*B)*d+L*r*B) := by
      exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h₂) le_rfl) h₁) h₁)) h₁)
    _ = K * ((C+C+1+1)*d+1) * (B * (L*r*B)) := by ring
    _ < B * (B * (L*r*B)) := Nat.mul_lt_mul_of_pos_right hB
      (Nat.mul_pos hb h₁)
    _ = _ := by ring

private theorem row_bound (q Z K L s r T : ℕ) (hs : s < r) (hT : T ≤ L*r)
    (hl : 1 ≤ L) :
    (5*((K+1)*T)+1)*q + (Z*L+1)*s + 1 ≤
      ((5*(K+1)+1)*q + (Z+1) + 5)*L*r := by
  have hr : 0 < r := by omega
  have h1 : 1 ≤ L*r := Nat.mul_pos hl hr
  calc
    _ ≤ (5*((K+1)*(L*r))+L*r)*q + (Z*L+L)*r + L*r := by
      apply Nat.add_le_add _ h1
      apply Nat.add_le_add
      · exact Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ hT)) h1)
      · exact Nat.mul_le_mul (Nat.add_le_add_left hl _) hs.le
    _ ≤ _ := by ring_nf; omega

end parameters


section specialization

open Filter Topology

variable {p n d H L D : ℕ} [Fact p.Prime] {a : Fin n → ℂ_[p]} {b : Fin d → ℂ_[p]}

private theorem simultaneous_power (ha : ∀ j, ‖a j - 1‖ < 1) :
    ∃ m : ℕ, 0 < m ∧ ∀ j, ‖a j ^ m - 1‖ * p ≤ 1/2 := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hs : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap']
    exact Padic.norm_p_lt_one
  have he : ∀ᶠ r : ℕ in atTop, ∀ j, ‖a j ^ (p^r) - 1‖ * p ≤ 1/2 := by
    apply eventually_all.mpr
    intro j
    have h := (((logLimit (ha j)).mul
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hs)).norm.mul_const (p : ℝ))
    simp only [mul_zero, norm_zero, zero_mul, div_mul_cancel₀ _ (pow_ne_zero _ hp0)] at h
    exact (h.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)).mono (fun r hr => hr.le)
  obtain ⟨r, hr⟩ := he.exists
  exact ⟨p^r, Nat.pow_pos hp.pos, hr⟩

private theorem near_mul {x y : ℂ_[p]} (hx : ‖x-1‖ * p ≤ 1/2)
    (hy : ‖y-1‖ * p ≤ 1/2) : ‖x*y-1‖ * p ≤ 1/2 := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hx' : ‖x‖ ≤ 1 := by
    have h1 : ‖x-1‖ ≤ 1 := by nlinarith [norm_nonneg (x-1)]
    simpa using (IsUltrametricDist.norm_add_le_max (x-1) 1).trans (max_le h1 (by simp))
  rw [show x*y-1 = x*(y-1)+(x-1) by ring]
  refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _)
    (Nat.cast_nonneg p)).trans ?_
  rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg p)]
  exact max_le (by rw [norm_mul, mul_assoc]; exact
    (mul_le_of_le_one_left (by positivity) hx').trans hy) hx

private theorem near_prod (ha : ∀ j, ‖a j - 1‖ * p ≤ 1/2) (v : Fin n → Fin L) :
    ‖(∏ j, a j ^ (v j).val) - 1‖ * p ≤ 1/2 := by
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj]
    refine near_mul ?_ ih
    generalize (v j).val = k
    induction k with
    | zero => simp
    | succ k hk => rw [pow_succ]; exact near_mul hk (ha j)

private theorem height_add {x y : ℂ_[p]} (hH : 2 ≤ H)
    (hx : Ht b H 3 x) (hy : Ht b H 3 y) : Ht b H 4 (x+y) := by
  have hh := htSum (b := b) (k := 3) (H := H) Finset.univ ![x,y]
    (by simpa) (fun j => by fin_cases j <;> assumption)
  simpa [Fin.sum_univ_succ] using hh

private theorem height_nat (b : Fin d → ℂ_[p]) {t : ℕ} (ht : t ≤ H) :
    Ht b H 1 (t : ℂ_[p]) := by
  simpa using htInt b (t : ℤ) (H := H) (k := 1) (by simpa using ht)

private theorem prod_ht (hL : 1 ≤ L) (hH : 1 ≤ H) (hdH : d ≤ H) (hD : D ≤ H)
    (ha : ∀ j, Ht b H 1 (D * a j)) (v : Fin n → Fin L) :
    Ht b H (6*n*L) (((D : ℂ_[p]) ^ L)^n * (∏ j, a j ^ (v j).val)) := by
  have hv : ∀ j, Ht b H (2*L+1) ((D : ℂ_[p])^L * a j ^ (v j).val) := by
    intro j
    have hh := ((ha j).pow hdH (v j).val).mul
      ((height_nat b hD).pow hdH (L - (v j).val)) hdH
    rw [mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_of_le (v j).isLt.le] at hh
    exact hh.up hH (by have := (v j).isLt; omega)
  have hg := htProd Finset.univ _ hdH hv
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hg
  apply hg.up hH
  rw [mul_right_comm 6 n]
  exact Nat.mul_le_mul_right n (by omega)

private theorem dot_erase (i : Fin n) (β u : Fin n → ℂ_[p]) (v : Fin n → Fin L)
    (he : u i = ∑ j ∈ Finset.univ.erase i, β j * u j)
    (hD : (D : ℂ_[p]) ≠ 0) (m : ℕ) :
    (m : ℂ_[p]) * (∑ j, ((v j).val : ℂ_[p]) * u j) =
      ∑ j : ↥(Finset.univ.erase i), ((m : ℂ_[p]) * u j / D) *
        (D * ((v j).val : ℂ_[p]) + (D * β j) * (v i).val) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), he, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [← Finset.sum_attach]
  exact Finset.sum_congr rfl (fun _ _ => by field_simp; ring)

private theorem eval_grid (i : Fin n) (β : Fin n → ℂ_[p])
    (ha : ∀ j, ‖a j - 1‖ < 1)
    (hli : LinearIndependent ℚ (fun j => padicLog p (a j)))
    (he : padicLog p (a i) = ∑ j ∈ Finset.univ.erase i, β j * padicLog p (a j))
    (m : ℕ) (hm : 0 < m) (hnear : ∀ j, ‖a j ^ m - 1‖ * p ≤ 1/2)
    (hb : LinearIndependent ℚ b) (hd : 0 < d) (hD : 0 < D)
    (hDH : D ≤ H) (hdH : d ≤ H) (hH : 4 ≤ H)
    (haH : ∀ j, Ht b H 1 (D * a j ^ m)) (hβH : ∀ j, Ht b H 1 (D * β j))
    (hperm : Fintype.card (Equiv.Perm (Fin d)) ≤ H)
    {h S T B K : ℕ} (hh : H ≤ 2^h) (hL : 1 ≤ L) (hLH : L ≤ H)
    (hι : L^n ≤ H) (hend : L^n ≤ S * B^K)
    (hcount : 4*d*d*(S * ((K+1)*T)^(n-1)) < L^n)
    (k : ℕ → ℕ) (hk : 4 ≤ k S)
    (hgap : ∀ r ≥ S, h * ((k S + k (r*B) + 1 + 1)*d+1) < r*T)
    (hB : 1 ≤ B) (hT : 0 < T)
    (hrow : ∀ r ≥ S, ∀ s < r, (5*((K+1)*T)+1)*(n-1) + (6*n*L+1)*s + 1 ≤ k r) :
    False := by
  classical
  let ι := Fin n → Fin L
  let τ := ↥(Finset.univ.erase i)
  have hcard : Fintype.card ι = L^n := by simp [ι]
  have hτ : Fintype.card τ = n-1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  let z := fun v : ι => ∏ j, (a j ^ m) ^ (v j).val
  let U := ((D : ℂ_[p]) ^ L)^n
  let θ := fun (v : ι) (j : τ) =>
    (D : ℂ_[p]) * (v j).val + (D * β j) * (v i).val
  let ω := fun j : τ => (m : ℂ_[p]) * padicLog p (a j) / D
  have hθ : ∀ v j, Ht b H 4 (θ v j) := by
    intro v j
    have hv := fun j => height_nat b (((v j).isLt.le).trans hLH)
    exact height_add (by omega) ((height_nat b hDH).mul (hv j) hdH)
      ((hβH j).mul (hv i) hdH)
  have hv : ∀ v : ι, z v = (∏ j, a j ^ (v j).val) ^ m := by
    intro v
    unfold z
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun j _ => by rw [← pow_mul, ← pow_mul, Nat.mul_comm])
  have hd0 : (D : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  refine extrapolate (S := S) (T := T) (B := B) (K := K) hb hd hdH hH hperm hh
    (by rwa [hcard]) (by rwa [hcard]) (by rwa [hcard, hτ]) k hk hgap hB hT θ ω z U ?_ ?_
    (pow_ne_zero _ (pow_ne_zero _ hd0)) ?_ (near_prod hnear) ?_ ?_
  · intro v j
    obtain ⟨M,hM,_⟩ := hθ v j
    exact acts_small hb hd hM
  · unfold U
    rw [norm_pow, norm_pow]
    exact pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one _ _))
  · intro v w h
    rw [hv, hv] at h
    have h' : (fun j => (v j).val) = (fun j => (w j).val) :=
      monomial_injective ha hli hm h
    exact funext (fun j => Fin.ext (congrFun h' j))
  · intro v
    rw [hv, ← dot_erase i β (fun j => padicLog p (a j)) v he hd0 m]
    exact (monomialSlope ha (fun j => (v j).val)).pow m
  · intro r hr s hs t ht v
    have hw : Ht b H ((5*((K+1)*T)+1)*(n-1)) (wt θ t v) := by
      rw [← hτ]
      unfold wt
      refine (htProd (k := 5*((K+1)*T)) Finset.univ _ hdH (fun j => ?_)) |>.up
        (by omega) (by simp)
      exact ((hθ v j).pow hdH _).up (by omega) (Nat.mul_le_mul_left 5 (ht j).le)
    have hz : Ht b H (6*n*L) (U * z v) :=
      prod_ht (a := fun j => a j ^ m) hL (by omega) hdH hDH haH v
    exact (hw.mul (hz.pow hdH s) hdH).up (by omega) (hrow r hr s hs)

end specialization

/-- The genuinely transcendental case of Brumer's theorem (Baker's method for linear
forms in p-adic logarithms): some coefficient is an irrational algebraic number. -/
theorem brumer_irrational (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n) (a : Fin n → ℂ_[p])
    (ha : ∀ i, IsAlgebraic ℚ (a i) ∧ ‖a i - 1‖ < 1)
    (hli : LinearIndependent ℚ (fun i => padicLog p (a i)))
    (i : Fin n) (β : Fin n → ℂ_[p]) (hβ : ∀ j, IsAlgebraic ℚ (β j))
    (hirr : ¬ ∀ j ∈ Finset.univ.erase i, ∃ r : ℚ, β j = r) :
    padicLog p (a i) ≠ ∑ j ∈ Finset.univ.erase i, β j * padicLog p (a j) := by
  classical
  -- The argument excludes every algebraic relation of this form.
  clear hirr
  intro he
  have hnear : ∀ j, ‖a j - 1‖ < 1 := fun j => (ha j).2
  obtain ⟨m, hm, hma⟩ := simultaneous_power hnear
  let f : Fin n ⊕ Fin n → ℂ_[p] := Sum.elim (fun j => a j ^ m) β
  have hf : ∀ j, IsAlgebraic ℚ (f j) := by
    rintro (j | j)
    · exact (ha j).1.pow m
    · exact hβ j
  obtain ⟨d,D,W,b,hd,hD,hb,hW⟩ := prepare f hf
  -- There are n−1 independent derivative indices. The grid has L^n columns.
  -- Each of K steps multiplies the number of evaluation points by B.
  let q := n-1
  let K := (3*q+4)*n
  let C := (5*(K+1)+1)*q + (6*n+1) + 5
  let B := W + d + Fintype.card (Equiv.Perm (Fin d)) + 4*d*d*(K+1)^q +
    K*((C+C+1+1)*d+1) + 4
  let L := B^(3*q+4)
  let H := B^K
  have hk : 0 < K := Nat.mul_pos (by omega) (by omega)
  have hB : 4 ≤ B := by unfold B; omega
  have hb1 : 1 ≤ B := by omega
  have hBH : B ≤ H := Nat.le_pow hk
  have hL : 1 ≤ L := Nat.pow_pos hb1
  have hLH : L^n = H := by rw [show H = B^((3*q+4)*n) from rfl, pow_mul]
  have hw : W ≤ H := le_trans (by unfold B; omega : W ≤ B) hBH
  obtain ⟨hDH, hF⟩ := hW H hw
  have hdH : d ≤ H := le_trans (by unfold B; omega : d ≤ B) hBH
  have hperm : Fintype.card (Equiv.Perm (Fin d)) ≤ H := by
    apply le_trans _ hBH
    unfold B
    omega
  have hh : H ≤ 2^(B*K) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le K
  have hcnt : 4*d*d*(K+1)^q < B := by unfold B; omega
  have hgap : K*((C+C+1+1)*d+1) < B := by unfold B; omega
  have hq : q+1 = n := by unfold q; omega
  have hc := count_bound q d B K L rfl hcnt hb1
  rw [hq] at hc
  refine eval_grid (L := L) (S := B^3) (T := L*B^3) (B := B) (K := K)
    i β hnear hli he m hm hma hb hd hD hDH hdH (hB.trans hBH)
    (fun j => hF (.inl j)) (fun j => hF (.inr j)) hperm hh hL
    ((Nat.le_pow (by omega : 0 < n)).trans hLH.le) hLH.le ?_ hc
    (fun r => C*L*r) ?_ ?_ hb1 (by positivity) ?_
  · rw [hLH]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  · have hC : 4 ≤ C := by unfold C; omega
    exact (hC.trans (Nat.le_mul_of_pos_right C hL)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  · intro r hr
    exact gap_bound d B K C L r hgap hL hr hb1
  · intro r hr s hs
    exact row_bound q (6*n) K L s r _ hs (Nat.mul_le_mul_left L hr) hL

/-- Normalized Brumer statement: no logarithm is an algebraic linear combination of
the others. -/
theorem brumer_normalized (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n) (a : Fin n → ℂ_[p])
    (ha : ∀ i, IsAlgebraic ℚ (a i) ∧ ‖a i - 1‖ < 1)
    (hli : LinearIndependent ℚ (fun i => padicLog p (a i)))
    (i : Fin n) (β : Fin n → ℂ_[p]) (hβ : ∀ j, IsAlgebraic ℚ (β j)) :
    padicLog p (a i) ≠ ∑ j ∈ Finset.univ.erase i, β j * padicLog p (a j) := by
  classical
  by_cases hrat : ∀ j ∈ Finset.univ.erase i, ∃ r : ℚ, β j = r
  · let q : Fin n → ℚ := fun j => if h : ∃ r : ℚ, β j = r then h.choose else 0
    have hsum : ∑ j ∈ Finset.univ.erase i, β j * padicLog p (a j) =
        ∑ j ∈ Finset.univ.erase i, (q j : ℂ_[p]) * padicLog p (a j) := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hex := hrat j hj
      simp only [q, dif_pos hex]
      rw [← hex.choose_spec]
    rw [hsum]
    exact no_rat_relation p n (fun j => padicLog p (a j)) hli i q
  · exact brumer_irrational p n hn a ha hli i β hβ hrat

theorem brumer_ge_two (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n) (a : Fin n → ℂ_[p])
    (ha : ∀ i, IsAlgebraic ℚ (a i) ∧ ‖a i - 1‖ < 1)
    (hli : LinearIndependent ℚ (fun i => padicLog p (a i))) :
    IndepOverAlgebraic p n (fun i => padicLog p (a i)) := by
  intro c hc hsum i
  by_contra hci
  set L : Fin n → ℂ_[p] := fun j => padicLog p (a j) with hL
  have hsum' : c i * L i + ∑ j ∈ Finset.univ.erase i, c j * L j = 0 := by
    rw [Finset.add_sum_erase Finset.univ (fun j => c j * L j) (Finset.mem_univ i)]; exact hsum
  apply brumer_normalized p n hn a ha hli i (fun j => -c j / c i)
    (fun j => by
      rw [div_eq_mul_inv]
      exact IsAlgebraic.mul (IsAlgebraic.neg (hc j)) (IsAlgebraic.inv (hc i)))
  have hS : ∑ j ∈ Finset.univ.erase i, (-c j / c i) * L j =
      -(∑ j ∈ Finset.univ.erase i, c j * L j) / c i := by
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  change L i = ∑ j ∈ Finset.univ.erase i, (-c j / c i) * L j
  rw [hS, eq_div_iff hci]
  linear_combination hsum'

theorem brumer_core (p n : ℕ) [Fact p.Prime] (a : Fin n → ℂ_[p])
    (ha : ∀ i, IsAlgebraic ℚ (a i) ∧ ‖a i - 1‖ < 1)
    (hli : LinearIndependent ℚ (fun i => padicLog p (a i))) :
    IndepOverAlgebraic p n (fun i => padicLog p (a i)) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · intro c _ hsum i
    interval_cases n
    · exact i.elim0
    · have h0 := hli.ne_zero 0
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hsum
      exact (mul_eq_zero.mp hsum).resolve_right h0
  · exact brumer_ge_two p n hn a ha hli

section helpers

variable [Fact (Nat.Prime 2)]

theorem norm_ratCast' (q : ℚ) : ‖(q : ℂ_[2])‖ = (padicNorm 2 q : ℝ) := by
  rw [← map_ratCast (algebraMap ℚ_[2] ℂ_[2]) q, norm_algebraMap', Padic.eq_padicNorm]

theorem norm_natCast_ge (k : ℕ) (hk : 0 < k) : 1 / (k : ℝ) ≤ ‖(k : ℂ_[2])‖ := by
  have h1 : (k : ℂ_[2]) = ((k : ℚ) : ℂ_[2]) := by push_cast; rfl
  rw [h1, norm_ratCast']
  have hv := Nat.le_of_dvd hk (pow_padicValNat_dvd (p := 2) (n := k))
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [padicNorm.eq_zpow_of_nonzero hk0]
  push_cast
  rw [padicValRat.of_nat, zpow_neg, zpow_natCast, one_div]
  exact inv_anti₀ (by positivity) (by exact_mod_cast hv)

theorem norm_two : ‖(2 : ℂ_[2])‖ = 1 / 2 := by
  have h1 : (2 : ℂ_[2]) = ((2 : ℚ) : ℂ_[2]) := by push_cast; rfl
  rw [h1, norm_ratCast']
  have : padicNorm 2 (2 : ℚ) = 1 / 2 := by
    have := padicNorm.padicNorm_p_of_prime (p := 2)
    push_cast at this
    rw [this]; norm_num
  rw [this]; norm_num

theorem norm_add_of_lt {a b : ℂ_[2]} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

theorem norm_three : ‖(3 : ℂ_[2])‖ = 1 := by
  have : (3 : ℂ_[2]) = 1 + 2 := by norm_num
  rw [this, norm_add_of_lt] <;> simp [norm_two]
  norm_num

noncomputable def term (x : ℂ_[2]) (n : ℕ) : ℂ_[2] :=
  (-1 : ℂ_[2]) ^ n * x ^ (n + 1) / ((n + 1 : ℕ) : ℂ_[2])

theorem term_norm_le (x : ℂ_[2]) (n : ℕ) :
    ‖term x n‖ ≤ ((n + 1 : ℕ) : ℝ) * ‖x‖ ^ (n + 1) := by
  have hk := norm_natCast_ge (n + 1) (Nat.succ_pos n)
  have hpos : 0 < ‖((n + 1 : ℕ) : ℂ_[2])‖ := lt_of_lt_of_le (by positivity) hk
  rw [term, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    div_le_iff₀ hpos]
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have : ((n + 1 : ℕ) : ℝ) * ‖((n + 1 : ℕ) : ℂ_[2])‖ ≥ 1 := by
    rw [ge_iff_le, ← div_le_iff₀' hn]; exact hk
  nlinarith [pow_nonneg (norm_nonneg x) (n + 1)]

theorem term_summable (x : ℂ_[2]) (hx : ‖x‖ < 1) : Summable (term x) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  have h := (tendsto_self_mul_const_pow_of_lt_one (norm_nonneg x) hx).comp
    (Filter.tendsto_add_atTop_nat 1)
  refine squeeze_zero_norm (fun n => ?_) h
  simpa using term_norm_le x n

theorem padicLog_one_add (x : ℂ_[2]) : padicLog 2 (1 + x) = ∑' n, term x n := by
  simp only [padicLog, add_sub_cancel_left, term]

omit [Fact (Nat.Prime 2)] in
theorem nat_ineq (m : ℕ) (hm : 4 ≤ m) : m * 4 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; omega


omit [Fact (Nat.Prime 2)] in
theorem real_ineq2 (m : ℕ) (hm : 4 ≤ m) : (m : ℝ) * (1 / 2) ^ m ≤ 1 / 4 := by
  have h := nat_ineq m hm
  have h' : (m : ℝ) * 4 ≤ (2 : ℝ) ^ m := by exact_mod_cast h
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  rw [one_div_pow, ← div_eq_mul_one_div, div_le_div_iff₀ hp (by norm_num)]
  linarith

omit [Fact (Nat.Prime 2)] in
theorem real_ineq4 (m : ℕ) (hm : 2 ≤ m) : (m : ℝ) * (1 / 4) ^ m ≤ 1 / 8 := by
  have h := nat_ineq (2 * m) (by omega)
  have h2 : (2 : ℕ) ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
  rw [h2] at h
  have h' : (m : ℝ) * 8 ≤ (4 : ℝ) ^ m := by exact_mod_cast (by omega : m * 8 ≤ 4 ^ m)
  have hp : (0 : ℝ) < 4 ^ m := by positivity
  rw [one_div_pow, ← div_eq_mul_one_div, div_le_div_iff₀ hp (by norm_num)]
  linarith

theorem norm_four : ‖(4 : ℂ_[2])‖ = 1 / 4 := by
  have : (4 : ℂ_[2]) = 2 ^ 2 := by norm_num
  rw [this, norm_pow, norm_two]; norm_num

theorem norm_log5 : ‖padicLog 2 5‖ = 1 / 4 := by
  have h5 : (5 : ℂ_[2]) = 1 + 4 := by norm_num
  have hs := term_summable 4 (by rw [norm_four]; norm_num)
  rw [h5, padicLog_one_add, ← hs.sum_add_tsum_nat_add 1]
  have e : ∑ j ∈ Finset.range 1, term 4 j = 4 := by simp [term]
  rw [e]
  have ht : ‖∑' j, term 4 (j + 1)‖ ≤ 1 / 8 := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by norm_num) (fun j => ?_)
    refine (term_norm_le 4 (j + 1)).trans ?_
    rw [norm_four]
    exact real_ineq4 (j + 1 + 1) (by omega)
  rw [norm_add_of_lt] <;> rw [norm_four]
  linarith

theorem norm_i_eq_one' (i : ℂ_[2]) (hi : i ^ 2 = -1) : ‖i‖ = 1 := by
  have h : ‖i‖ ^ 2 = 1 := by rw [← norm_pow, hi, norm_neg, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

theorem norm_logi (i : ℂ_[2]) (hi : i ^ 2 = -1) :
    ‖padicLog 2 (1 + 2 * i)‖ ^ 2 = 1 / 8 := by
  have hx : ‖2 * i‖ = 1 / 2 := by rw [norm_mul, norm_two, norm_i_eq_one' i hi, mul_one]
  have hs := term_summable (2 * i) (by rw [hx]; norm_num)
  rw [padicLog_one_add, ← hs.sum_add_tsum_nat_add 2]
  have e : ∑ j ∈ Finset.range 2, term (2 * i) j = 2 + 2 * i := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, term]
    have : (2 * i) ^ 2 = -4 := by rw [mul_pow, hi]; norm_num
    rw [this]; norm_num; ring
  rw [e]
  have hr : ‖(2 + 2 * i : ℂ_[2])‖ ^ 2 = 1 / 8 := by
    rw [← norm_pow]
    have : (2 + 2 * i : ℂ_[2]) ^ 2 = 8 * i := by
      have : (2 + 2 * i : ℂ_[2]) ^ 2 = 4 + 8 * i + 4 * i ^ 2 := by ring
      rw [this, hi]; ring
    rw [this, norm_mul, norm_i_eq_one' i hi, mul_one]
    have : (8 : ℂ_[2]) = 2 ^ 3 := by norm_num
    rw [this, norm_pow, norm_two]; norm_num
  have ht : ‖∑' j, term (2 * i) (j + 2)‖ ≤ 1 / 4 := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by norm_num) (fun j => ?_)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [term, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, hx]
      have : (((0 + 2 + 1 : ℕ)) : ℂ_[2]) = 3 := by norm_num
      rw [this, norm_three]; norm_num
    · refine (term_norm_le (2 * i) (j + 2)).trans ?_
      rw [hx]
      exact real_ineq2 (j + 2 + 1) (by omega)
  have hpos : (1 : ℝ) / 4 < ‖(2 + 2 * i : ℂ_[2])‖ := by
    nlinarith [norm_nonneg (2 + 2 * i : ℂ_[2])]
  rw [norm_add_of_lt (lt_of_le_of_lt ht hpos), hr]

omit [Fact (Nat.Prime 2)] in
theorem padicNorm_zpow (q : ℚ) (hq : q ≠ 0) : ∃ e : ℤ, (padicNorm 2 q : ℝ) = (2 : ℝ) ^ e :=
  ⟨-padicValRat 2 q, by rw [padicNorm.eq_zpow_of_nonzero hq]; push_cast; rfl⟩

theorem linIndep_of_norms (x y : ℂ_[2]) (hx : ‖x‖ = 1 / 4) (hy : ‖y‖ ^ 2 = 1 / 8) :
    LinearIndependent ℚ ![x, y] := by
  have hy0 : 0 < ‖y‖ := by
    rcases (norm_nonneg y).lt_or_eq with h | h
    · exact h
    · rw [← h] at hy; norm_num at hy
  rw [LinearIndependent.pair_iff]
  intro s t hst
  rw [Rat.smul_def, Rat.smul_def] at hst
  have hx0 : x ≠ 0 := by
    intro h; rw [h, norm_zero] at hx; norm_num at hx
  have hy0' : y ≠ 0 := norm_pos_iff.mp hy0
  by_cases hs : s = 0
  · subst hs
    refine ⟨rfl, ?_⟩
    simp only [Rat.cast_zero, zero_mul, zero_add, mul_eq_zero, Rat.cast_eq_zero] at hst
    exact hst.resolve_right hy0'
  by_cases ht : t = 0
  · subst ht
    simp only [Rat.cast_zero, zero_mul, add_zero, mul_eq_zero, Rat.cast_eq_zero] at hst
    exact absurd (hst.resolve_right hx0) hs
  have hn : ‖(s : ℂ_[2]) * x‖ = ‖(t : ℂ_[2]) * y‖ := by
    rw [eq_neg_of_add_eq_zero_left hst, norm_neg]
  rw [norm_mul, norm_mul, norm_ratCast', norm_ratCast', hx] at hn
  exfalso
  obtain ⟨a, ha⟩ := padicNorm_zpow s hs
  obtain ⟨b, hb⟩ := padicNorm_zpow t ht
  rw [ha, hb] at hn
  have h2 : ((2 : ℝ) ^ a) ^ 2 = 2 * ((2 : ℝ) ^ b) ^ 2 := by
    have := congrArg (fun z => z ^ 2) hn
    simp only [mul_pow, hy] at this
    linarith
  have h3 : (2 : ℝ) ^ (2 * a) = (2 : ℝ) ^ (2 * b + 1) := by
    rw [zpow_add₀ two_ne_zero, zpow_one, mul_comm (2 : ℤ) a, mul_comm (2 : ℤ) b,
      zpow_mul, zpow_mul]
    norm_cast at h2 ⊢
    linarith
  have h4 := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) h3
  omega


end helpers

theorem exists_sqrt_neg_one [Fact (Nat.Prime 2)] : ∃ i : ℂ_[2], i ^ 2 = -1 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : PadicAlgCl 2) two_pos
  refine ⟨UniformSpace.Completion.coeRingHom z, ?_⟩
  rw [← map_pow, hz, map_neg, map_one]

theorem norm_two_lt_one [Fact (Nat.Prime 2)] : ‖(2 : ℂ_[2])‖ < 1 := by
  have h1 : (2 : ℂ_[2]) = (((2 : ℚ_[2]) : PadicAlgCl 2) : ℂ_[2]) := by
    rw [map_ofNat]
    exact (map_ofNat (UniformSpace.Completion.coeRingHom : PadicAlgCl 2 →+* ℂ_[2]) 2).symm
  rw [h1, PadicComplex.norm_extends, PadicAlgCl.norm_extends]
  have := Padic.norm_p_lt_one (p := 2)
  exact_mod_cast this

theorem norm_i_eq_one [Fact (Nat.Prime 2)] (i : ℂ_[2]) (hi : i ^ 2 = -1) : ‖i‖ = 1 := by
  have h : ‖i‖ ^ 2 = 1 := by rw [← norm_pow, hi, norm_neg, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

theorem example_hyp [Fact (Nat.Prime 2)] (i : ℂ_[2]) (hi : i ^ 2 = -1) :
    ∀ j, IsAlgebraic ℚ ((![5, 1 + 2 * i] : Fin 2 → ℂ_[2]) j) ∧
      ‖(![5, 1 + 2 * i] : Fin 2 → ℂ_[2]) j - 1‖ < 1 := by
  have h2 := norm_two_lt_one
  have hia : IsAlgebraic ℚ i := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · exact Polynomial.X_pow_add_C_ne_zero two_pos 1
    · simp [hi]
  intro j
  fin_cases j
  · refine ⟨?_, ?_⟩
    · simpa using isAlgebraic_natCast (R := ℚ) (A := ℂ_[2]) 5
    · have : (5 : ℂ_[2]) - 1 = 2 ^ 2 := by norm_num
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, this, norm_pow]
      nlinarith [norm_nonneg (2 : ℂ_[2])]
  · refine ⟨?_, ?_⟩
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact (isAlgebraic_one).add ((isAlgebraic_natCast 2).mul hia)
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        add_sub_cancel_left, norm_mul, norm_i_eq_one i hi, mul_one]
      exact h2

/-- ℚ-linear independence of log 5 and log (1 + 2i) in ℂ_[2]. -/
theorem example_linIndep [Fact (Nat.Prime 2)] (i : ℂ_[2]) (hi : i ^ 2 = -1) :
    LinearIndependent ℚ (fun j => padicLog 2 ((![5, 1 + 2 * i] : Fin 2 → ℂ_[2]) j)) := by
  have e : (fun j => padicLog 2 ((![5, 1 + 2 * i] : Fin 2 → ℂ_[2]) j)) =
      ![padicLog 2 5, padicLog 2 (1 + 2 * i)] := by
    funext j; fin_cases j <;> rfl
  rw [e]
  exact linIndep_of_norms _ _ norm_log5 (norm_logi i hi)

end MO443892

theorem OMA.solution : type_of% @OMA.S_mo_443892.main := by
  refine ⟨fun p n _ a ha hli => MO443892.brumer_core p n a ha hli, ?_⟩
  intro _
  obtain ⟨i, hi⟩ := MO443892.exists_sqrt_neg_one
  refine ⟨i, hi, ?_⟩
  intro a
  have h1 := MO443892.example_hyp i hi
  have h2 := MO443892.example_linIndep i hi
  exact ⟨h1, h2, MO443892.brumer_core 2 2 _ h1 h2⟩
