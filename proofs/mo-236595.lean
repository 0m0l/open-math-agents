import OMAStatements.S_mo_236595

/-!
# Proof of MathOverflow #236595

Credit: @Andyi955

We prove that every real Banach space `X` is weakly sequentially complete of order 2, and in
particular the continuous dual `J* = StrongDual ℝ JamesSpace` of the classical James space `J`
is weakly sequentially complete of order 2.

Proof outline:
1. If `(x_n)` is weakly 2-Cauchy in `X`, then for every `f ∈ X*`, the scalar sequence `(f(x_n))`
   is Cauchy (otherwise we extract strictly increasing `(k_n)` and `(j_n)` with
   `|f(x_{k_n} - x_{j_n})| ≥ ε`, contradicting `∑ |f(x_{k_n} - x_{j_n})|^2 < ∞`), hence
   converges to a limit `L(f) ∈ ℝ`.
2. Choosing strictly increasing `(j_n)` with `|f(x_{j_n}) - L(f)| < 2^(-n)` and pairing it with
   `k_n = n`, we obtain `∑ |f(x_n) - L(f)|^2 < ∞` for every `f ∈ X*`.
3. By Banach-Steinhaus on `X*`, `L : X* →L[ℝ] ℝ` is continuous and linear, and the truncated
   evaluation operators `T_N : X* →L[ℝ] ℓ²(ℕ)`, `(T_N f)_n = (f(x_n) - L(f)) · 1_{n < N}`, are
   uniformly bounded by a constant `C ≥ 0`.
4. By Cauchy-Schwarz, the Cesaro averages `w_N = (N + 1)^(-1) ∑_{n=0}^N x_n ∈ X` satisfy
   `|f(w_N) - L(f)| ≤ (C / √(N + 1)) ‖f‖` for every `f ∈ X*`.
5. By Hahn-Banach (`NormedSpace.norm_le_dual_bound`), `(w_N)` is norm-Cauchy in the Banach
   space `X`, hence converges in norm to some `a ∈ X`.
6. For every `f ∈ X*`, `f(a) = lim f(w_N) = L(f)`, so `∑ |f(x_n - a)|^2 = ∑ |f(x_n) - L(f)|^2 < ∞`.
   Thus `(x_n)` is weakly 2-convergent to `a ∈ X`.
-/

namespace MO236595Proof

open OMA.S_mo_236595 Filter

private lemma cauchy_eval {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : ℕ → X} (hx : IsWeaklyTwoCauchy x) (f : StrongDual ℝ X) :
    CauchySeq (fun n => f (x n)) := by
  by_contra hnot
  rw [Metric.cauchySeq_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, hbad⟩
  have hbad' : ∀ N : ℕ, ∃ p : ℕ × ℕ, N ≤ p.1 ∧ N ≤ p.2 ∧ ε ≤ |f (x p.1) - f (x p.2)| := by
    intro N
    rcases hbad N with ⟨m, hm, n, hn, hmn⟩
    refine ⟨(m, n), hm, hn, ?_⟩
    simpa [Real.dist_eq] using hmn
  let seq : ℕ → ℕ × ℕ :=
    Nat.rec (Classical.choose (hbad' 0))
      (fun _ prev => Classical.choose (hbad' (max prev.1 prev.2 + 1)))
  let k : ℕ → ℕ := fun n => (seq n).1
  let j : ℕ → ℕ := fun n => (seq n).2
  have hk : StrictMono k := strictMono_nat_of_lt_succ fun n => by
    have hspec := Classical.choose_spec (hbad' (max (seq n).1 (seq n).2 + 1))
    change (seq n).1 < (Classical.choose (hbad' (max (seq n).1 (seq n).2 + 1))).1
    exact lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left _ _)) hspec.1
  have hj : StrictMono j := strictMono_nat_of_lt_succ fun n => by
    have hspec := Classical.choose_spec (hbad' (max (seq n).1 (seq n).2 + 1))
    change (seq n).2 < (Classical.choose (hbad' (max (seq n).1 (seq n).2 + 1))).2
    exact lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right _ _)) hspec.2.1
  have hge : ∀ n : ℕ, ε ^ 2 ≤ |f (x (k n) - x (j n))| ^ (2 : ℕ) := by
    intro n
    have hdiff : ε ≤ |f (x (k n)) - f (x (j n))| := by
      cases n with
      | zero => exact (Classical.choose_spec (hbad' 0)).2.2
      | succ m =>
        exact (Classical.choose_spec (hbad' (max (seq m).1 (seq m).2 + 1))).2.2
    rw [map_sub]
    exact sq_le_sq' (by linarith [abs_nonneg (f (x (k n)) - f (x (j n)))]) hdiff
  have hsumm := hx k j hk hj f
  have htend : Tendsto (fun n => |f (x (k n) - x (j n))| ^ (2 : ℕ)) atTop (nhds 0) :=
    hsumm.tendsto_atTop_zero
  rcases Metric.tendsto_atTop.mp htend (ε ^ 2) (sq_pos_of_pos hε) with ⟨N, hN⟩
  have h1 := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
  linarith [hge N]

private lemma summable_sub_limit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : ℕ → X} (hx : IsWeaklyTwoCauchy x) (f : StrongDual ℝ X) {l : ℝ}
    (hl : Tendsto (fun n => f (x n)) atTop (nhds l)) :
    Summable (fun n => |f (x n) - l| ^ (2 : ℕ)) := by
  have hN_ex : ∀ n : ℕ, ∃ N : ℕ, ∀ m ≥ N, |f (x m) - l| < (1 / 2 : ℝ) ^ n := by
    intro n
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    rcases Metric.tendsto_atTop.mp hl ((1 / 2 : ℝ) ^ n) hpos with ⟨N, hN⟩
    refine ⟨N, fun m hm => ?_⟩
    simpa [Real.dist_eq] using hN m hm
  let Nfn : ℕ → ℕ := fun n => Classical.choose (hN_ex n)
  let j : ℕ → ℕ := Nat.rec (Nfn 0) (fun n prev => max (prev + 1) (Nfn (n + 1)))
  have hj : StrictMono j := strictMono_nat_of_lt_succ fun n => by
    change j n < max (j n + 1) (Nfn (n + 1))
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_le : ∀ n : ℕ, Nfn n ≤ j n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  have hj_bound : ∀ n : ℕ, |f (x (j n)) - l| ^ (2 : ℕ) ≤ (1 / 4 : ℝ) ^ n := by
    intro n
    have hlt : |f (x (j n)) - l| < (1 / 2 : ℝ) ^ n :=
      Classical.choose_spec (hN_ex n) (j n) (hN_le n)
    have hle : |f (x (j n)) - l| ^ (2 : ℕ) ≤ ((1 / 2 : ℝ) ^ n) ^ (2 : ℕ) :=
      sq_le_sq' (by linarith [abs_nonneg (f (x (j n)) - l)]) hlt.le
    calc |f (x (j n)) - l| ^ (2 : ℕ)
        ≤ ((1 / 2 : ℝ) ^ n) ^ (2 : ℕ) := hle
      _ = ((1 / 2 : ℝ) ^ (2 : ℕ)) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (1 / 4 : ℝ) ^ n := by norm_num
  have hsumm_j : Summable (fun n => |f (x (j n)) - l| ^ (2 : ℕ)) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hj_bound
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hsumm_diff : Summable (fun n => |f (x n) - f (x (j n))| ^ (2 : ℕ)) := by
    simpa [map_sub] using hx id j strictMono_id hj f
  have hdom : ∀ n : ℕ,
      |f (x n) - l| ^ (2 : ℕ) ≤
        2 * |f (x n) - f (x (j n))| ^ (2 : ℕ) + 2 * |f (x (j n)) - l| ^ (2 : ℕ) := by
    intro n
    have htri : |f (x n) - l| ≤ |f (x n) - f (x (j n))| + |f (x (j n)) - l| :=
      abs_sub_le (f (x n)) (f (x (j n))) l
    nlinarith [abs_nonneg (f (x n) - l),
      abs_nonneg (f (x n) - f (x (j n))),
      abs_nonneg (f (x (j n)) - l),
      sq_nonneg (|f (x n) - f (x (j n))| - |f (x (j n)) - l|)]
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hdom
    ((hsumm_diff.mul_left 2).add (hsumm_j.mul_left 2))

private lemma bdd_of_tendsto_norm {a : ℕ → ℝ} {l : ℝ} (ha : Tendsto a atTop (nhds l)) :
    ∃ C : ℝ, ∀ n : ℕ, ‖a n‖ ≤ C := by
  rcases Metric.tendsto_atTop.mp ha 1 one_pos with ⟨N, hN⟩
  refine ⟨|l| + 1 + ∑ k ∈ Finset.range N, |a k|, fun n => ?_⟩
  rw [Real.norm_eq_abs]
  by_cases hn : n < N
  · have hle : |a n| ≤ ∑ k ∈ Finset.range N, |a k| :=
      Finset.single_le_sum (f := fun k => |a k|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hn)
    linarith [abs_nonneg l]
  · have hge : N ≤ n := Nat.le_of_not_lt hn
    have h1 : |a n - l| < 1 := by simpa [Real.dist_eq] using hN n hge
    have htri : |a n| ≤ |l| + |a n - l| := by
      have := abs_add_le l (a n - l)
      simpa [add_sub_cancel] using this
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N, |a k| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith

private lemma tendsto_div_sqrt_zero (C : ℝ) :
    Tendsto (fun N : ℕ => C / Real.sqrt ((N : ℝ) + 1)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℕ := Nat.ceil (((|C| + 1) / ε) ^ 2) + 1
  refine ⟨M, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  have hsq : ((|C| + 1) / ε) ^ 2 < (n : ℝ) + 1 := by
    have h1 : ((|C| + 1) / ε) ^ 2 ≤ (Nat.ceil (((|C| + 1) / ε) ^ 2) : ℝ) :=
      Nat.le_ceil _
    have h2 : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have h3 : (Nat.ceil (((|C| + 1) / ε) ^ 2) : ℝ) + 1 = (M : ℝ) := by
      simp [M]
    linarith
  have hrt : (|C| + 1) / ε < Real.sqrt ((n : ℝ) + 1) := by
    have hpos : 0 ≤ (|C| + 1) / ε := by positivity
    rw [← Real.sqrt_sq hpos]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have hrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [div_lt_iff₀ hrt_pos]
  have hmul : |C| + 1 < ε * Real.sqrt ((n : ℝ) + 1) := by
    rwa [div_lt_iff₀ hε, mul_comm] at hrt
  linarith

private theorem banach_weaklyTwoSequentiallyComplete
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    IsWeaklyTwoSequentiallyComplete X := by
  intro x hx
  -- Step 1: pointwise weak* limit L : X* → ℝ
  have hlim_ex : ∀ f : StrongDual ℝ X, ∃ l : ℝ, Tendsto (fun n => f (x n)) atTop (nhds l) :=
    fun f => cauchySeq_tendsto_of_complete (cauchy_eval hx f)
  let L : StrongDual ℝ X → ℝ := fun f => Classical.choose (hlim_ex f)
  have hL : ∀ f : StrongDual ℝ X, Tendsto (fun n => f (x n)) atTop (nhds (L f)) :=
    fun f => Classical.choose_spec (hlim_ex f)
  -- Step 2: L is continuous linear by Banach-Steinhaus
  let ev : ℕ → StrongDual ℝ X →L[ℝ] ℝ := fun n => ContinuousLinearMap.apply ℝ ℝ (x n)
  have hev_bdd : ∀ f : StrongDual ℝ X, ∃ C : ℝ, ∀ n : ℕ, ‖ev n f‖ ≤ C :=
    fun f => bdd_of_tendsto_norm (hL f)
  rcases banach_steinhaus hev_bdd with ⟨M, hM⟩
  let M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  have hM'_bound : ∀ (n : ℕ) (f : StrongDual ℝ X), ‖f (x n)‖ ≤ M' * ‖f‖ := by
    intro n f
    calc ‖f (x n)‖ = ‖ev n f‖ := rfl
      _ ≤ ‖ev n‖ * ‖f‖ := (ev n).le_opNorm f
      _ ≤ M' * ‖f‖ := mul_le_mul_of_nonneg_right (le_trans (hM n) (le_max_left M 0)) (norm_nonneg f)
  have hL_bound : ∀ f : StrongDual ℝ X, ‖L f‖ ≤ M' * ‖f‖ := fun f =>
    le_of_tendsto (hL f).norm (Eventually.of_forall fun n => hM'_bound n f)
  let L_lin : StrongDual ℝ X →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun f g =>
        tendsto_nhds_unique (hL (f + g)) (by simpa using (hL f).add (hL g))
      map_smul' := fun c f =>
        tendsto_nhds_unique (hL (c • f)) (by simpa using (hL f).const_mul c) }
  let L_clm : StrongDual ℝ X →L[ℝ] ℝ := L_lin.mkContinuous M' hL_bound
  have hL_clm : ∀ f : StrongDual ℝ X, L_clm f = L f := fun _ => rfl
  -- Step 3: uniform ℓ² bound via Banach-Steinhaus into lp (fun _ : ℕ => ℝ) 2
  let trunc : ℕ → StrongDual ℝ X → ℕ → ℝ :=
    fun N f n => if n < N then f (x n) - L_clm f else 0
  have htrunc_mem : ∀ (N : ℕ) (f : StrongDual ℝ X), Memℓp (trunc N f) 2 := by
    intro N f
    apply memℓp_gen
    refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn => ?_
    have hnot : ¬ n < N := by simpa using hn
    simp [trunc, hnot]
  have htrunc_norm : ∀ (N : ℕ) (f : StrongDual ℝ X),
      ‖(⟨trunc N f, htrunc_mem N f⟩ : lp (fun _ : ℕ => ℝ) 2)‖ =
        Real.sqrt (∑ n ∈ Finset.range N, |f (x n) - L_clm f| ^ (2 : ℕ)) := by
    intro N f
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    have h2 : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
    rw [h2, ← Real.sqrt_eq_rpow]
    congr 1
    rw [tsum_eq_sum (s := Finset.range N)]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hlt : n < N := Finset.mem_range.mp hn
      simp [trunc, hlt, Real.norm_eq_abs]
    · intro n hn
      have hnot : ¬ n < N := by simpa using hn
      simp [trunc, hnot]
  let T : ℕ → StrongDual ℝ X →L[ℝ] lp (fun _ : ℕ => ℝ) 2 := fun N =>
    LinearMap.mkContinuous
      { toFun := fun f => ⟨trunc N f, htrunc_mem N f⟩
        map_add' := fun f g => by
          apply Subtype.ext
          funext n
          change trunc N (f + g) n = trunc N f n + trunc N g n
          by_cases hlt : n < N
          · simp only [trunc, if_pos hlt, add_apply, map_add]
            ring
          · simp [trunc, hlt]
        map_smul' := fun c f => by
          apply Subtype.ext
          funext n
          change trunc N (c • f) n = c * trunc N f n
          by_cases hlt : n < N
          · simp only [trunc, if_pos hlt, smul_apply, smul_eq_mul, map_smul]
            ring
          · simp [trunc, hlt] }
      (Real.sqrt (N : ℝ) * (M' + ‖L_clm‖))
      (fun f => by
        change ‖(⟨trunc N f, htrunc_mem N f⟩ : lp (fun _ : ℕ => ℝ) 2)‖ ≤
          Real.sqrt (N : ℝ) * (M' + ‖L_clm‖) * ‖f‖
        rw [htrunc_norm N f]
        have hterm : ∀ n ∈ Finset.range N,
            |f (x n) - L_clm f| ^ (2 : ℕ) ≤ ((M' + ‖L_clm‖) * ‖f‖) ^ (2 : ℕ) := by
          intro n _
          have h1 : |f (x n) - L_clm f| ≤ (M' + ‖L_clm‖) * ‖f‖ := by
            have hfx : |f (x n)| ≤ M' * ‖f‖ := by simpa [Real.norm_eq_abs] using hM'_bound n f
            have hLf : |L_clm f| ≤ ‖L_clm‖ * ‖f‖ := by
              simpa [Real.norm_eq_abs] using L_clm.le_opNorm f
            have htri : |f (x n) - L_clm f| ≤ |f (x n)| + |L_clm f| := abs_sub _ _
            linarith
          exact sq_le_sq' (by linarith [abs_nonneg (f (x n) - L_clm f)]) h1
        have hsum_le :
            ∑ n ∈ Finset.range N, |f (x n) - L_clm f| ^ (2 : ℕ) ≤
              (N : ℝ) * ((M' + ‖L_clm‖) * ‖f‖) ^ (2 : ℕ) := by
          calc ∑ n ∈ Finset.range N, |f (x n) - L_clm f| ^ (2 : ℕ)
              ≤ ∑ _n ∈ Finset.range N, ((M' + ‖L_clm‖) * ‖f‖) ^ (2 : ℕ) :=
                Finset.sum_le_sum hterm
            _ = (N : ℝ) * ((M' + ‖L_clm‖) * ‖f‖) ^ (2 : ℕ) := by simp
        have hnonneg : 0 ≤ (M' + ‖L_clm‖) * ‖f‖ :=
          mul_nonneg (add_nonneg hM'_nonneg (ContinuousLinearMap.opNorm_nonneg L_clm)) (norm_nonneg f)
        calc Real.sqrt (∑ n ∈ Finset.range N, |f (x n) - L_clm f| ^ (2 : ℕ))
            ≤ Real.sqrt ((N : ℝ) * ((M' + ‖L_clm‖) * ‖f‖) ^ (2 : ℕ)) :=
              Real.sqrt_le_sqrt hsum_le
          _ = Real.sqrt (N : ℝ) * Real.sqrt (((M' + ‖L_clm‖) * ‖f‖) ^ (2 : ℕ)) :=
              Real.sqrt_mul (Nat.cast_nonneg N) _
          _ = Real.sqrt (N : ℝ) * ((M' + ‖L_clm‖) * ‖f‖) := by rw [Real.sqrt_sq hnonneg]
          _ = Real.sqrt (N : ℝ) * (M' + ‖L_clm‖) * ‖f‖ := by ring)
  have hT_bdd : ∀ f : StrongDual ℝ X, ∃ C : ℝ, ∀ N : ℕ, ‖T N f‖ ≤ C := by
    intro f
    have hsumm := summable_sub_limit hx f (hL f)
    refine ⟨Real.sqrt (∑' n, |f (x n) - L f| ^ (2 : ℕ)), fun N => ?_⟩
    change ‖(⟨trunc N f, htrunc_mem N f⟩ : lp (fun _ : ℕ => ℝ) 2)‖ ≤ _
    rw [htrunc_norm N f]
    apply Real.sqrt_le_sqrt
    simpa [hL_clm] using hsumm.sum_le_tsum (Finset.range N) (fun _ _ => sq_nonneg _)
  rcases banach_steinhaus hT_bdd with ⟨C, hC⟩
  let C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  have hC'_bound : ∀ (N : ℕ) (f : StrongDual ℝ X),
      Real.sqrt (∑ n ∈ Finset.range N, |f (x n) - L_clm f| ^ (2 : ℕ)) ≤ C' * ‖f‖ := by
    intro N f
    calc Real.sqrt (∑ n ∈ Finset.range N, |f (x n) - L_clm f| ^ (2 : ℕ))
        = ‖T N f‖ := (htrunc_norm N f).symm
      _ ≤ ‖T N‖ * ‖f‖ := (T N).le_opNorm f
      _ ≤ C' * ‖f‖ := mul_le_mul_of_nonneg_right (le_trans (hC N) (le_max_left C 0)) (norm_nonneg f)
  -- Step 4: Cesaro averages
  let w : ℕ → X := fun N => ((N : ℝ) + 1)⁻¹ • ∑ n ∈ Finset.range (N + 1), x n
  have hw_eval : ∀ (N : ℕ) (f : StrongDual ℝ X),
      |f (w N) - L_clm f| ≤ (C' / Real.sqrt ((N : ℝ) + 1)) * ‖f‖ := by
    intro N f
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hrew : f (w N) - L_clm f =
        ((N : ℝ) + 1)⁻¹ * ∑ n ∈ Finset.range (N + 1), (f (x n) - L_clm f) := by
      simp only [w, map_smul, map_sum, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hNpos.ne']
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
    have hsum_abs :
        |∑ n ∈ Finset.range (N + 1), (f (x n) - L_clm f)| ≤
          ∑ n ∈ Finset.range (N + 1), |f (x n) - L_clm f| :=
      Finset.abs_sum_le_sum_abs _ _
    have hcs :
        ∑ n ∈ Finset.range (N + 1), |f (x n) - L_clm f| ≤
          Real.sqrt ((N : ℝ) + 1) *
            Real.sqrt (∑ n ∈ Finset.range (N + 1), |f (x n) - L_clm f| ^ (2 : ℕ)) := by
      have hsq :
          (∑ n ∈ Finset.range (N + 1), (1 : ℝ) * |f (x n) - L_clm f|) ^ 2 ≤
            (∑ _n ∈ Finset.range (N + 1), (1 : ℝ) ^ 2) *
              (∑ n ∈ Finset.range (N + 1), |f (x n) - L_clm f| ^ (2 : ℕ)) :=
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (N + 1))
          (fun _ => (1 : ℝ)) (fun n => |f (x n) - L_clm f|)
      have hsq' :
          (∑ n ∈ Finset.range (N + 1), |f (x n) - L_clm f|) ^ 2 ≤
            (Real.sqrt ((N : ℝ) + 1) *
              Real.sqrt (∑ n ∈ Finset.range (N + 1), |f (x n) - L_clm f| ^ (2 : ℕ))) ^ 2 := by
        have hsnonneg : 0 ≤ ∑ n ∈ Finset.range (N + 1), |f (x n) - L_clm f| ^ (2 : ℕ) :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        calc (∑ n ∈ Finset.range (N + 1), |f (x n) - L_clm f|) ^ 2
            = (∑ n ∈ Finset.range (N + 1), (1 : ℝ) * |f (x n) - L_clm f|) ^ 2 := by simp
          _ ≤ (∑ _n ∈ Finset.range (N + 1), (1 : ℝ) ^ 2) *
                (∑ n ∈ Finset.range (N + 1), |f (x n) - L_clm f| ^ (2 : ℕ)) := hsq
          _ = ((N : ℝ) + 1) * (∑ n ∈ Finset.range (N + 1), |f (x n) - L_clm f| ^ (2 : ℕ)) := by
                simp [Nat.cast_add, Nat.cast_one]
          _ = (Real.sqrt ((N : ℝ) + 1)) ^ 2 *
                (Real.sqrt (∑ n ∈ Finset.range (N + 1), |f (x n) - L_clm f| ^ (2 : ℕ))) ^ 2 := by
                rw [Real.sq_sqrt hNpos.le, Real.sq_sqrt hsnonneg]
          _ = (Real.sqrt ((N : ℝ) + 1) *
                Real.sqrt (∑ n ∈ Finset.range (N + 1), |f (x n) - L_clm f| ^ (2 : ℕ))) ^ 2 := by
                ring
      exact le_of_sq_le_sq hsq' (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hrt_pos : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.mpr hNpos
    calc ((N : ℝ) + 1)⁻¹ * |∑ n ∈ Finset.range (N + 1), (f (x n) - L_clm f)|
        ≤ ((N : ℝ) + 1)⁻¹ * ∑ n ∈ Finset.range (N + 1), |f (x n) - L_clm f| :=
          mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.mpr hNpos.le)
      _ ≤ ((N : ℝ) + 1)⁻¹ *
            (Real.sqrt ((N : ℝ) + 1) *
              Real.sqrt (∑ n ∈ Finset.range (N + 1), |f (x n) - L_clm f| ^ (2 : ℕ))) :=
          mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hNpos.le)
      _ ≤ ((N : ℝ) + 1)⁻¹ * (Real.sqrt ((N : ℝ) + 1) * (C' * ‖f‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hC'_bound (N + 1) f) hrt_pos.le)
            (inv_nonneg.mpr hNpos.le)
      _ = (C' / Real.sqrt ((N : ℝ) + 1)) * ‖f‖ := by
          field_simp [hNpos.ne', hrt_pos.ne']
          rw [Real.sq_sqrt hNpos.le]
  -- Step 5: (w N) is norm-Cauchy via Hahn-Banach
  have hw_cauchy : CauchySeq w := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend0 := tendsto_div_sqrt_zero C'
    rcases Metric.tendsto_atTop.mp htend0 (ε / 2) (half_pos hε) with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hnorm : ‖w m - w n‖ ≤ C' / Real.sqrt ((m : ℝ) + 1) + C' / Real.sqrt ((n : ℝ) + 1) := by
      refine NormedSpace.norm_le_dual_bound ℝ (w m - w n) (by positivity) fun f => ?_
      rw [Real.norm_eq_abs, map_sub]
      have htri : |f (w m) - f (w n)| ≤ |f (w m) - L_clm f| + |f (w n) - L_clm f| := by
        have := abs_sub_le (f (w m)) (L_clm f) (f (w n))
        simpa [abs_sub_comm (L_clm f) (f (w n))] using this
      have hm' := hw_eval m f
      have hn' := hw_eval n f
      linarith
    have hm_lt : C' / Real.sqrt ((m : ℝ) + 1) < ε / 2 := by
      have h1 := hN₀ m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact h1
    have hn_lt : C' / Real.sqrt ((n : ℝ) + 1) < ε / 2 := by
      have h1 := hN₀ n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact h1
    linarith
  -- Step 6: norm limit a ∈ X is the weak 2-limit of (x n)
  rcases cauchySeq_tendsto_of_complete hw_cauchy with ⟨a, ha⟩
  refine ⟨a, fun f => ?_⟩
  have hfa : f a = L_clm f := by
    have ht1 : Tendsto (fun N => f (w N)) atTop (nhds (f a)) :=
      (f.continuous.tendsto a).comp ha
    have ht2 : Tendsto (fun N => f (w N)) atTop (nhds (L_clm f)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have ht0 : Tendsto (fun N : ℕ => (C' * ‖f‖) / Real.sqrt ((N : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_div_sqrt_zero (C' * ‖f‖)
      rcases Metric.tendsto_atTop.mp ht0 ε hε with ⟨N₀, hN₀⟩
      refine ⟨N₀, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have h1 := hN₀ n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      have h2 := hw_eval n f
      have hdiv : (C' / Real.sqrt ((n : ℝ) + 1)) * ‖f‖ =
          (C' * ‖f‖) / Real.sqrt ((n : ℝ) + 1) := by ring
      linarith
    exact tendsto_nhds_unique ht1 ht2
  have hsumm := summable_sub_limit hx f (hL f)
  simpa [map_sub, hfa, hL_clm] using hsumm

end MO236595Proof

theorem OMA.solution : type_of% @OMA.S_mo_236595.main :=
  MO236595Proof.banach_weaklyTwoSequentiallyComplete
