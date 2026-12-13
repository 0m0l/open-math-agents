import OMAStatements.S_mo_504373
import Mathlib

open Filter Set Polynomial
open scoped Topology BigOperators

namespace DirichletInterpolation

private noncomputable def node (n : ℕ) : ℝ := (1 / 4 : ℝ) ^ (n + 1)

private noncomputable def scale (n : ℕ) : ℝ := Real.pi ^ (2 * (n + 1))

private noncomputable def vanish (n : ℕ) : ℝ[X] :=
  (X - C 4) * ∏ j ∈ Finset.range n, (X - C (node j))

private theorem node_pos (n : ℕ) : 0 < node n := by unfold node; positivity

private theorem node_lt_one (n : ℕ) : node n < 1 := by
  unfold node
  exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

private theorem node_inj : Function.Injective node :=
  (show StrictAnti node from by
    intro a b hab
    unfold node
    exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)).injective

private theorem eval_vanish_old {j n : ℕ} (hj : j < n) : (vanish n).eval (node j) = 0 := by
  unfold vanish
  rw [eval_mul, eval_prod]
  apply mul_eq_zero_of_right
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hj) (by simp)

private theorem eval_vanish_four (n : ℕ) : (vanish n).eval 4 = 0 := by
  simp [vanish]

private theorem eval_vanish_current (n : ℕ) : (vanish n).eval (node n) ≠ 0 := by
  simp only [vanish, eval_mul, eval_sub, eval_X, eval_C, eval_prod]
  refine mul_ne_zero (sub_ne_zero.mpr (by linarith [node_lt_one n])) ?_
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun e => (Nat.ne_of_lt (Finset.mem_range.mp hj)) (node_inj e.symm))

private theorem eval_vanish_origin (n : ℕ) : (vanish n).eval 0 ≠ 0 := by
  simp only [vanish, eval_mul, eval_sub, eval_X, eval_C, eval_prod]
  refine mul_ne_zero (by norm_num) ?_
  exact Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (node_pos j).ne

private theorem pick_parameter (u v d ε : ℝ) (hv : v ≠ 0) (hd : d ≠ 0) (hε : 0 < ε) :
    ∃ a : ℝ, |a| < ε ∧ ∃ q : ℚ, u + a * v = d * q := by
  let w := ε * |v| / |d|
  have hw : 0 < w := div_pos (mul_pos hε (abs_pos.mpr hv)) (abs_pos.mpr hd)
  obtain ⟨q, hl, hr⟩ := exists_rat_btwn (show u / d - w < u / d + w by linarith)
  let a := ((d * (q : ℝ)) - u) / v
  refine ⟨a, ?_, q, ?_⟩
  · have hq : |(q : ℝ) - u / d| < w := abs_lt.mpr ⟨by linarith, by linarith⟩
    have he : d * (q : ℝ) - u = d * ((q : ℝ) - u / d) := by field_simp [hd]
    change |(d * (q : ℝ) - u) / v| < ε
    rw [he, abs_div, abs_mul, div_lt_iff₀ (abs_pos.mpr hv)]
    have hh : |d| * |(q : ℝ) - u / d| < |d| * w := mul_lt_mul_of_pos_left hq (abs_pos.mpr hd)
    rwa [show |d| * w = ε * |v| by dsimp [w]; field_simp [abs_ne_zero.mpr hd]] at hh
  · dsimp [a]
    field_simp [hv]
    ring

private noncomputable def budget (n k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + k) / ((n : ℝ) + 2) ^ k

private theorem budget_pos (n k : ℕ) : 0 < budget n k := by unfold budget; positivity

private theorem small_coeffs (p : ℝ[X]) (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℝ, |a| < ε → ∀ k : ℕ,
      |(C a * p).coeff k| ≤ budget n k / 2 := by
  let H := ∑ k ∈ p.support, |p.coeff k| / budget n k
  have hH : 0 ≤ H := Finset.sum_nonneg fun k _ => div_nonneg (abs_nonneg _) (budget_pos n k).le
  let ε := 1 / (2 * (H + 1))
  refine ⟨ε, by positivity, ?_⟩
  intro a ha k
  rw [coeff_C_mul, abs_mul]
  by_cases hk : k ∈ p.support
  · have hsum : |p.coeff k| / budget n k ≤ H :=
      Finset.single_le_sum (fun i _ => div_nonneg (abs_nonneg _) (budget_pos n i).le) hk
    have hc : |p.coeff k| ≤ H * budget n k := (div_le_iff₀ (budget_pos n k)).mp hsum
    have hd : |a| * H ≤ 1 / 2 := by
      have ha' : |a| * (2 * (H + 1)) < 1 := (lt_div_iff₀ (by positivity)).mp ha
      nlinarith [abs_nonneg a]
    calc |a| * |p.coeff k| ≤ |a| * (H * budget n k) := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
      _ = (|a| * H) * budget n k := (mul_assoc _ _ _).symm
      _ ≤ (1 / 2) * budget n k := mul_le_mul_of_nonneg_right hd (budget_pos n k).le
      _ = budget n k / 2 := by ring
  · simpa [notMem_support_iff.mp hk] using div_nonneg (budget_pos n k).le (by norm_num : (0 : ℝ) ≤ 2)

private theorem coeff_shift_lt (p : ℝ[X]) {n k : ℕ} (hk : k < n) :
    (X ^ n * p).coeff k = 0 := by
  rw [mul_comm, coeff_mul_X_pow', if_neg (not_le.mpr hk)]

private theorem coeff_shift_eq (p : ℝ[X]) (n : ℕ) : (X ^ n * p).coeff n = p.eval 0 := by
  rw [← coeff_zero_eq_eval_zero]
  simpa using coeff_X_pow_mul p n 0

private def Step (n : ℕ) (p q : ℝ[X]) : Prop :=
  (∀ k < n, q.coeff k = p.coeff k) ∧
  (∃ c : ℚ, q.coeff n = c) ∧
  (∀ j < n, q.eval (node j) = p.eval (node j)) ∧
  (∃ c : ℚ, q.eval (node n) = scale n * c) ∧
  q.eval 4 = p.eval 4 ∧
  (∀ k, |(q - p).coeff k| ≤ budget n k)

private theorem exists_step (n : ℕ) (p : ℝ[X]) : ∃ q, Step n p q := by
  let A : ℝ[X] := X ^ n * vanish n
  let B : ℝ[X] := X ^ (n + 1) * vanish n
  obtain ⟨ea, hea, ha⟩ := small_coeffs A n
  obtain ⟨eb, heb, hb⟩ := small_coeffs B n
  have hA : A.coeff n ≠ 0 := by rw [show A = X ^ n * vanish n by rfl, coeff_shift_eq]; exact eval_vanish_origin n
  have hB : B.eval (node n) ≠ 0 := by
    simp only [B, eval_mul, eval_pow, eval_X]
    exact mul_ne_zero (pow_ne_zero _ (node_pos n).ne') (eval_vanish_current n)
  obtain ⟨a, ha', qa, hqa⟩ := pick_parameter (p.coeff n) (A.coeff n) 1 ea hA one_ne_zero hea
  let p' := p + C a * A
  obtain ⟨b, hb', qb, hqb⟩ := pick_parameter (p'.eval (node n)) (B.eval (node n)) (scale n) eb hB
    (pow_ne_zero _ Real.pi_ne_zero) heb
  refine ⟨p' + C b * B, ?_, ⟨qa, ?_⟩, ?_, ⟨qb, ?_⟩, ?_, ?_⟩
  · intro k hk
    simp [p', A, B, coeff_C_mul, coeff_shift_lt _ hk, coeff_shift_lt _ (by omega : k < n + 1)]
  · simp only [p', coeff_add, coeff_C_mul, B, coeff_shift_lt _ (Nat.lt_succ_self n), mul_zero, add_zero]
    simpa using hqa
  · intro j hj
    simp [p', A, B, eval_vanish_old hj]
  · simpa using hqb
  · simp [p', A, B, eval_vanish_four]
  · intro k
    have hpoly : p' + C b * B - p = C a * A + C b * B := by dsimp [p']; ring
    rw [hpoly, coeff_add]
    exact (abs_add_le _ _).trans (by linarith [ha a ha' k, hb b hb' k])

private noncomputable def stages : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => (exists_step n (stages n)).choose

private theorem stage_spec (n : ℕ) : Step n (stages n) (stages (n + 1)) :=
  (exists_step n (stages n)).choose_spec

private noncomputable def delta (n : ℕ) : ℝ[X] := stages (n + 1) - stages n

private noncomputable def aCoeff (k : ℕ) : ℝ := (stages (k + 1)).coeff k

private theorem aCoeff_rat (k : ℕ) : ∃ q : ℚ, aCoeff k = q := (stage_spec k).2.1

private theorem delta_low {n k : ℕ} (h : k < n) : (delta n).coeff k = 0 := by
  simp [delta, (stage_spec n).1 k h]

private theorem delta_bound (n k : ℕ) : |(delta n).coeff k| ≤ budget n k :=
  (stage_spec n).2.2.2.2.2 k

private theorem delta_eval_old {j n : ℕ} (h : j < n) : (delta n).eval (node j) = 0 := by
  simp [delta, (stage_spec n).2.2.1 j h]

private theorem delta_four (n : ℕ) : (delta n).eval 4 = 0 := by
  simp [delta, (stage_spec n).2.2.2.2.1]

private theorem telescope (n : ℕ) : 1 + ∑ j ∈ Finset.range n, delta j = stages n := by
  induction n with
  | zero => simp [stages]
  | succ n ih => rw [Finset.sum_range_succ, ← add_assoc, ih, delta]; abel

private noncomputable def terms (z : ℂ) (n k : ℕ) : ℂ := ((delta n).coeff k : ℂ) * z ^ k

private theorem terms_abs (z : ℂ) : Summable (fun nk : ℕ × ℕ => ‖terms z nk.1 nk.2‖) := by
  have hrow (n : ℕ) : Summable (fun k : ℕ => ‖terms z n k‖) := by
    apply summable_of_ne_finset_zero (s := (delta n).support)
    intro k hk
    simp [terms, notMem_support_iff.mp hk]
  have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
  rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
  refine ⟨hrow, ?_⟩
  apply (summable_nat_add_iff N).mp
  apply (hgeom.mul_left (∑' k : ℕ, (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ N)).of_nonneg_of_le
  · intro n
    exact tsum_nonneg fun k => norm_nonneg _
  · intro n
    have hn : ‖z‖ ≤ ((n + N : ℕ) : ℝ) + 2 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      (∑' k : ℕ, ‖terms z (n + N) k‖) ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (n + N + k) := by
        apply (hrow (n + N)).tsum_le_tsum _ (by simpa only [pow_add] using hgeom.mul_left ((1 / 2 : ℝ) ^ (n + N)))
        intro k
        rw [terms, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
        have hnk := mul_le_mul (delta_bound (n + N) k)
          (pow_le_pow_left₀ (norm_nonneg z) hn k) (pow_nonneg (norm_nonneg z) k)
          (budget_pos (n + N) k).le
        refine hnk.trans_eq ?_
        unfold budget
        field_simp
      _ = (∑' k : ℕ, (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ N) * (1 / 2 : ℝ) ^ n := by
        rw [← tsum_mul_right]
        congr 1
        funext k
        simp only [pow_add]
        ring

private theorem terms_row (z : ℂ) (n : ℕ) :
    (∑' k : ℕ, terms z n k) = ((delta n).map Complex.ofRealHom).eval z := by
  rw [tsum_eq_sum (s := (delta n).support), Polynomial.eval_map, Polynomial.eval₂_eq_sum]
  · rfl
  · intro k hk
    simp [terms, notMem_support_iff.mp hk]

private theorem terms_column (z : ℂ) (k : ℕ) :
    (∑' n : ℕ, terms z n k) + (((1 : ℝ[X]).coeff k : ℝ) : ℂ) * z ^ k =
    (aCoeff k : ℂ) * z ^ k := by
  rw [tsum_eq_sum (s := Finset.range (k + 1))]
  · have ht := congrArg (fun p : ℝ[X] => p.coeff k) (telescope (k + 1))
    simp only [coeff_add, finsetSum_coeff] at ht
    unfold aCoeff terms
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← add_mul, ← Complex.ofReal_add, add_comm, ht]
  · intro n hn
    have hkn : k < n := by simp only [Finset.mem_range, not_lt] at hn; omega
    simp [terms, delta_low hkn]

private noncomputable def G (z : ℂ) : ℂ := ∑' k : ℕ, (aCoeff k : ℂ) * z ^ k

private theorem G_abs (z : ℂ) : Summable (fun k : ℕ => ‖(aCoeff k : ℂ) * z ^ k‖) := by
  have hs := (terms_abs z).prod_symm
  have ht := (summable_prod_of_nonneg (fun _ : ℕ × ℕ => norm_nonneg _)).mp hs
  have hconst : Summable (fun k : ℕ => ‖(((1 : ℝ[X]).coeff k : ℝ) : ℂ) * z ^ k‖) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro k hk
    simp [coeff_one, show k ≠ 0 by simpa using hk]
  apply (ht.2.add hconst).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro k
  rw [← terms_column]
  exact (norm_add_le _ _).trans (add_le_add_left (norm_tsum_le_tsum_norm (ht.1 k)) _)

private theorem G_poly (z : ℂ) : G z = 1 + ∑' n : ℕ, ((delta n).map Complex.ofRealHom).eval z := by
  have hs : Summable (Function.uncurry (terms z)) := (terms_abs z).of_norm
  have hcols : Summable (fun k : ℕ => ∑' n : ℕ, terms z n k) := hs.prod_symm.prod
  have hconst (k : ℕ) : (((1 : ℝ[X]).coeff k : ℝ) : ℂ) * z ^ k = if k = 0 then 1 else 0 := by
    by_cases hk : k = 0 <;> simp [coeff_one, hk]
  have hc : Summable (fun k : ℕ => (((1 : ℝ[X]).coeff k : ℝ) : ℂ) * z ^ k) := by
    apply summable_of_ne_finset_zero (s := {0})
    simp [hconst]
  calc
    G z = (∑' k : ℕ, ∑' n : ℕ, terms z n k) + 1 := by
      unfold G
      simp_rw [← terms_column]
      rw [hcols.tsum_add hc]
      simp [hconst]
    _ = 1 + ∑' n : ℕ, ((delta n).map Complex.ofRealHom).eval z := by
      calc
        (∑' k : ℕ, ∑' n : ℕ, terms z n k) + 1 = 1 + (∑' k : ℕ, ∑' n : ℕ, terms z n k) := add_comm _ _
        _ = 1 + (∑' n : ℕ, ∑' k : ℕ, terms z n k) := congrArg (fun t : ℂ => 1 + t) hs.tsum_comm
        _ = 1 + ∑' n : ℕ, ((delta n).map Complex.ofRealHom).eval z := by simp only [terms_row]

private theorem eval_cast (p : ℝ[X]) (x : ℝ) :
    (p.map Complex.ofRealHom).eval (x : ℂ) = ((p.eval x : ℝ) : ℂ) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply Complex.ofRealHom x

private theorem G_node (j : ℕ) : ∃ q : ℚ, G (node j) = (q : ℂ) * (scale j : ℂ) := by
  classical
  obtain ⟨q, hq⟩ := (stage_spec j).2.2.2.1
  refine ⟨q, ?_⟩
  rw [G_poly, tsum_eq_sum (s := Finset.range (j + 1))]
  · have ht := congrArg (fun p : ℝ[X] => p.eval (node j)) (telescope (j + 1))
    simp only [eval_add, eval_one, eval_finsetSum, hq] at ht
    simp_rw [eval_cast]
    exact_mod_cast (ht.trans (mul_comm _ _))
  · intro n hn
    have h : j < n := by simp only [Finset.mem_range, not_lt] at hn; omega
    simp [eval_cast, delta_eval_old h]

private theorem G_four : G 4 = 1 := by
  rw [G_poly]
  have h (n : ℕ) : ((delta n).map Complex.ofRealHom).eval 4 = 0 := by
    rw [← Complex.ofReal_ofNat, eval_cast, delta_four, Complex.ofReal_zero]
  simp [h]

private theorem G_diff : Differentiable ℂ G := by
  intro z
  let r := ‖z‖ + 1
  have hr : 0 < r := by dsimp [r]; positivity
  change DifferentiableAt ℂ (fun w : ℂ => ∑' k : ℕ, (aCoeff k : ℂ) * w ^ k) z
  apply DifferentiableOn.differentiableAt _ (Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball 0 r by
    simp [r, Metric.mem_ball, dist_zero_right]))
  refine Complex.differentiableOn_tsum_of_summable_norm (F := fun k w => (aCoeff k : ℂ) * w ^ k)
    (G_abs (r : ℂ)) (fun k => by fun_prop) Metric.isOpen_ball ?_
  intro k w hw
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.le]
  have hwr : ‖w‖ ≤ r := le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hwr _) (abs_nonneg _)

private def powTwo (k : ℕ) : ℕ := 2 ^ k

private theorem powTwo_inj : Function.Injective powTwo :=
  (pow_right_strictMono₀ (show 1 < (2 : ℕ) by decide)).injective

private noncomputable def coeffDirichlet : ℕ → ℂ :=
  Function.extend powTwo (fun k => (aCoeff k : ℂ)) 0

private noncomputable def F (s : ℂ) : ℂ := G ((2 : ℂ) ^ (-s))

private theorem F_diff : Differentiable ℂ F :=
  G_diff.comp (differentiable_neg.const_cpow (Or.inl (by norm_num)))

private theorem coeffDirichlet_alg (n : ℕ) : IsAlgebraic ℚ (coeffDirichlet n) := by
  by_cases hn : n ∈ range powTwo
  · obtain ⟨k, rfl⟩ := hn
    obtain ⟨q, hq⟩ := aCoeff_rat k
    rw [coeffDirichlet, powTwo_inj.extend_apply, hq]
    exact_mod_cast (isAlgebraic_algebraMap (A := ℂ) q)
  · rw [coeffDirichlet, Function.extend_apply' _ _ _ hn]
    exact isAlgebraic_zero

private theorem F_dirichlet (s : ℂ) : LSeriesHasSum coeffDirichlet s (F s) := by
  change HasSum (LSeries.term coeffDirichlet s) (F s)
  have hzero : ∀ n ∉ range powTwo, LSeries.term coeffDirichlet s n = 0 := by
    intro n hn
    simp [LSeries.term, coeffDirichlet, Function.extend_apply' _ _ _ hn]
  apply (powTwo_inj.hasSum_iff hzero).mp
  have hs := (G_abs ((2 : ℂ) ^ (-s))).of_norm.hasSum
  apply hs.congr_fun
  intro k
  have hk : powTwo k ≠ 0 := by unfold powTwo; positivity
  simp only [Function.comp_apply, LSeries.term, hk, if_false, coeffDirichlet, powTwo_inj.extend_apply]
  unfold powTwo
  rw [Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, ← Complex.cpow_neg]
  congr 1
  have he := Complex.natCast_cpow_natCast_mul 2 k (-s)
  push_cast at he
  exact he.symm.trans (Complex.cpow_nat_mul _ _ _)

private theorem F_even (n : ℕ) (hn : 1 ≤ n) :
    ∃ q : ℚ, F (2 * (n : ℂ)) = (q : ℂ) * (Real.pi : ℂ) ^ (2 * n) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hz : ((2 : ℂ) ^ (-(2 * ((j + 1 : ℕ) : ℂ)))) = (node j : ℂ) := by
    rw [show -(2 * ((j + 1 : ℕ) : ℂ)) = -(((2 * (j + 1)) : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_neg, Complex.cpow_natCast, pow_mul]
    simpa only [node, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.ofReal_inv, inv_pow, one_div] using congrArg (fun x : ℂ => x ^ (j + 1))
        (show ((2 : ℂ) ^ (2 : ℕ))⁻¹ = (4 : ℂ)⁻¹ by norm_num)
  obtain ⟨q, hq⟩ := G_node j
  refine ⟨q, ?_⟩
  change G ((2 : ℂ) ^ (-(2 * ((j + 1 : ℕ) : ℂ)))) = _
  rw [hz]
  simpa [scale] using hq

private theorem F_neg_two : F (-2) = 1 := by
  unfold F
  rw [show -(-2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  convert G_four using 1
  norm_num

private theorem solved : ¬ (type_of% @OMA.S_mo_504373.main) := by
  intro h
  have hc := F_diff.continuous
  have hm : MeromorphicOn F Set.univ := fun z _ => (F_diff.analyticAt z).meromorphicAt
  have h' := h coeffDirichlet F coeffDirichlet_alg hm
    ⟨0, fun s _ => ⟨(F_dirichlet s).LSeriesSummable, (F_dirichlet s).LSeries_eq.symm⟩⟩
    ⟨1, by decide, fun n hn => by
      obtain ⟨q, hq⟩ := F_even n hn
      refine ⟨(q : ℂ), isAlgebraic_algebraMap (A := ℂ) q, ?_⟩
      simpa [hq] using ((hc.continuousAt (x := 2 * (n : ℂ))).tendsto.mono_left nhdsWithin_le_nhds)⟩
    (fun z _ => ⟨F z, (hc.continuousAt (x := z)).tendsto.mono_left nhdsWithin_le_nhds⟩) 1 (by decide)
  have h'' : Tendsto F (𝓝[≠] (-2 : ℂ)) (𝓝 0) := by simpa using h'
  have hf : Tendsto F (𝓝[≠] (-2 : ℂ)) (𝓝 1) :=
    F_neg_two ▸ (hc.continuousAt (x := -2)).tendsto.mono_left nhdsWithin_le_nhds
  exact one_ne_zero (tendsto_nhds_unique hf h'')

end DirichletInterpolation

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504373.main) := DirichletInterpolation.solved
