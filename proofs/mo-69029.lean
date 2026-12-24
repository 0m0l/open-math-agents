import OMAStatements.S_mo_69029
import Mathlib

namespace OMA_H_S
open Finset Filter Topology OMA.S_mo_69029

lemma coeffs_zero (n : ℕ) (a : ℕ → ℝ)
    (h : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      |∑ j ∈ range (n + 1), ε ^ j * a j| ≤ η * ε ^ n) : ∀ j ≤ n, a j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have t1 : Tendsto (fun ε : ℝ => ∑ i ∈ range (n + 1), ε ^ (i - j) * a i) (𝓝[>] 0) (𝓝 (a j)) := by
      have : Tendsto (fun ε : ℝ => ∑ i ∈ range (n + 1), ε ^ (i - j) * a i) (𝓝 0)
          (𝓝 (∑ i ∈ range (n + 1), (0:ℝ) ^ (i - j) * a i)) :=
        tendsto_finsetSum _ (fun i _ => ((continuous_pow (i - j)).tendsto 0).mul_const _)
      have e : ∑ i ∈ range (n + 1), (0:ℝ) ^ (i - j) * a i = a j := by
        rw [sum_eq_single j]
        · simp
        · intro i hi hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [ih i hlt (by omega), mul_zero]
          · rw [zero_pow (by omega), zero_mul]
        · intro hn; exact absurd (mem_range.2 (by omega)) hn
      rw [e] at this
      exact this.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (fun ε : ℝ => ∑ i ∈ range (n + 1), ε ^ (i - j) * a i) (𝓝[>] 0) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      obtain ⟨δ, hδ, H⟩ := h (η/2) (by positivity)
      have : Set.Ioo (0:ℝ) (min δ 1) ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT (lt_min hδ one_pos)
      filter_upwards [this] with ε hε
      have h0 : 0 < ε := hε.1
      have h1 : ε < 1 := lt_of_lt_of_le hε.2 (min_le_right _ _)
      have e : ∑ i ∈ range (n + 1), ε ^ i * a i = ε ^ j * ∑ i ∈ range (n + 1), ε ^ (i - j) * a i := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        rcases lt_or_ge i j with hlt | hge
        · rw [ih i hlt (by omega)]; ring
        · rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hge]
      have := H ε h0 (lt_of_lt_of_le hε.2 (min_le_left _ _))
      rw [e, abs_mul, abs_of_pos (pow_pos h0 j)] at this
      have h2 : ε ^ n ≤ ε ^ j := pow_le_pow_of_le_one h0.le h1.le hj
      have h3 : |∑ i ∈ range (n + 1), ε ^ (i - j) * a i| ≤ η/2 := by
        apply le_of_mul_le_mul_left _ (pow_pos h0 j)
        calc _ ≤ η/2 * ε^n := this
          _ ≤ ε^j * (η/2) := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
      rw [Real.dist_eq, sub_zero]
      linarith
    exact tendsto_nhds_unique t1 t2

lemma taylor {N : ℕ} (h : (Fin N → ℝ) → ℝ) (k : ℕ) (hh : ContDiff ℝ (k+1) h) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Fin N → ℝ, ‖y‖ ≤ R →
      |h y - ∑ m ∈ range (k+1), (m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m h 0 (fun _ => y)|
        ≤ C * ‖y‖^(k+1) := by
  have hc : Continuous (iteratedFDeriv ℝ (k+1) h) :=
    hh.continuous_iteratedFDeriv (by norm_cast)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin N → ℝ) R).exists_bound_of_continuousOn hc.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simpa using hR))
  refine ⟨M / k.factorial, by positivity, fun y hy => ?_⟩
  let L : ℝ →L[ℝ] (Fin N → ℝ) := ContinuousLinearMap.toSpanSingleton ℝ y
  let φ : ℝ → ℝ := h ∘ L
  have hφ : ContDiff ℝ (k+1) φ := hh.comp L.contDiff
  have hd : ∀ m ≤ k+1, ∀ t : ℝ, iteratedDeriv m φ t = iteratedFDeriv ℝ m h (t • y) (fun _ => y) := by
    intro m hm t
    rw [iteratedDeriv_eq_iteratedFDeriv]
    have := L.iteratedFDeriv_comp_right hh t (i := m) (by exact_mod_cast hm)
    show iteratedFDeriv ℝ m (h ∘ L) t (fun _ => 1) = _
    rw [this]
    simp [L]
  have hw : ∀ m ≤ k+1, ∀ t ∈ Set.Icc (0:ℝ) 1, iteratedDerivWithin m φ (Set.Icc 0 1) t
      = iteratedDeriv m φ t := by
    intro m hm t ht
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc one_pos)
      (hφ.contDiffAt.of_le (by exact_mod_cast hm)) ht
  have := taylor_mean_remainder_bound (f := φ) (a := 0) (b := 1) (x := 1) (n := k)
    (C := M * ‖y‖^(k+1)) zero_le_one hφ.contDiffOn (by simp) (by
      intro t ht
      rw [hw _ le_rfl t ht, hd _ le_rfl]
      refine le_trans (ContinuousMultilinearMap.le_opNorm _ _) ?_
      rw [prod_const, card_univ, Fintype.card_fin]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply hM
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖y‖ ≤ 1 * R := mul_le_mul ht.2 hy (norm_nonneg _) zero_le_one
        _ = R := one_mul _)
  have e : taylorWithinEval φ k (Set.Icc 0 1) 0 1
      = ∑ m ∈ range (k+1), (m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m h 0 (fun _ => y) := by
    rw [taylor_within_apply]
    apply sum_congr rfl
    intro m hm
    have hm' : m ≤ k+1 := by have := mem_range.1 hm; omega
    rw [hw m hm' 0 (by simp), hd m hm']
    simp
  have e1 : φ 1 = h y := by simp [φ, L]
  rw [e, e1, Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  simp only [sub_zero, one_pow, mul_one]
  ring

lemma poly {N : ℕ} (h : (Fin N → ℝ) → ℝ) (k : ℕ) :
    ∃ q : MvPolynomial (Fin N) ℝ, ∀ y, MvPolynomial.eval y q
      = ∑ m ∈ range (k+1), (m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m h 0 (fun _ => y) := by
  classical
  refine ⟨∑ m ∈ range (k+1), MvPolynomial.C (m.factorial : ℝ)⁻¹ *
    ∑ s : Fin m → Fin N, MvPolynomial.C (iteratedFDeriv ℝ m h 0 (fun i => Pi.single (s i) 1))
      * ∏ i, MvPolynomial.X (s i), fun y => ?_⟩
  simp only [map_sum, map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X]
  apply sum_congr rfl
  intro m _
  congr 1
  have hy : y = ∑ j, y j • (Pi.single j 1 : Fin N → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single y]
    apply sum_congr rfl
    intro j _
    rw [← Pi.single_smul]; simp
  conv_rhs => rw [show (fun _ : Fin m => y) = (fun _ : Fin m => ∑ j, y j • (Pi.single j 1 : Fin N → ℝ))
    from funext fun _ => hy]
  rw [ContinuousMultilinearMap.map_sum]
  apply sum_congr rfl
  intro s _
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]

lemma dil_eval {N : ℕ} (w : Fin N → ℕ) (r : ℝ) (x : Fin N → ℝ) (p : MvPolynomial (Fin N) ℝ) :
    MvPolynomial.eval (dil w r x) p
      = ∑ d ∈ p.support, r ^ (Finsupp.weight w d) * (p.coeff d * ∏ i, x i ^ d i) := by
  rw [MvPolynomial.eval_eq']
  apply sum_congr rfl
  intro d _
  have : ∏ i, (dil w r x i) ^ d i = r ^ (Finsupp.weight w d) * ∏ i, x i ^ d i := by
    simp only [dil, mul_pow, prod_mul_distrib, ← pow_mul]
    rw [prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum_fintype]
    · simp only [smul_eq_mul, mul_comm]
    · simp
  rw [this]; ring

lemma comp_eval {N : ℕ} (w : Fin N → ℕ) (j : ℕ) (x : Fin N → ℝ) (p : MvPolynomial (Fin N) ℝ) :
    MvPolynomial.eval x (MvPolynomial.weightedHomogeneousComponent w j p)
      = ∑ d ∈ p.support with Finsupp.weight w d = j, p.coeff d * ∏ i, x i ^ d i := by
  classical
  rw [MvPolynomial.weightedHomogeneousComponent_apply, map_sum]
  apply sum_congr rfl
  intro d _
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype]
  simp

end OMA_H_S

open Finset Filter Topology OMA.S_mo_69029 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_69029.main := by
  classical
  intro N G k f hf g
  set h : (Fin N → ℝ) → ℝ := fun y => f (G.mul g y) with hhdef
  have hmul : ContDiff ℝ ((k:WithTop ℕ∞)+1) (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G.mul p.1 p.2) :=
    G.contDiff_mul.of_le (by
      have : (((k+1 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
        WithTop.coe_le_coe.2 le_top
      exact_mod_cast this)
  have hh : ContDiff ℝ (k+1) h :=
    hf.comp (hmul.comp (contDiff_const.prodMk contDiff_id))
  obtain ⟨q, hq⟩ := poly h k
  set P : ℕ → (Fin N → ℝ) → ℝ := fun j x =>
    MvPolynomial.eval x (MvPolynomial.weightedHomogeneousComponent G.w j q) with hP
  have hom : ∀ j, IsHomogeneousPolynomial G j (P j) := by
    intro j
    refine ⟨⟨_, fun x => rfl⟩, fun r _ x => ?_⟩
    simp only [hP]
    rw [comp_eval, comp_eval, mul_sum]
    apply sum_congr rfl
    intro d hd
    rw [← (mem_filter.1 hd).2]
    have : ∏ i, (dil G.w r x i) ^ d i = r ^ (Finsupp.weight G.w d) * ∏ i, x i ^ d i := by
      simp only [dil, mul_pow, prod_mul_distrib, ← pow_mul]
      rw [prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum_fintype]
      · simp only [smul_eq_mul, mul_comm]
      · simp
    rw [this]; ring
  have est : ∀ n ≤ k, ∀ K : Set (Fin N → ℝ), IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x ∈ K,
      |h (dil G.w ε x) - ∑ j ∈ range (n + 1), ε ^ j * P j x| ≤ C * ε ^ (n + 1) := by
    intro n hn K hK
    obtain ⟨R0, hR0⟩ := hK.exists_bound_of_continuousOn (f := fun x => x) continuousOn_id
    set R := max R0 0 with hRdef
    have hR : 0 ≤ R := le_max_right _ _
    obtain ⟨C, hC, HT⟩ := taylor h k hh R hR
    have hcont : Continuous (fun x : Fin N → ℝ => ∑ d ∈ q.support, |q.coeff d * ∏ i, x i ^ d i|) := by
      fun_prop
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨C * R^(k+1) + max B 0, by positivity, fun ε h0 h1 x hx => ?_⟩
    have hxR : ‖x‖ ≤ R := le_trans (hR0 x hx) (le_max_left _ _)
    have hdn : ‖dil G.w ε x‖ ≤ ε * R := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      simp only [dil, norm_mul, norm_pow, Real.norm_of_nonneg h0.le]
      apply mul_le_mul
      · calc ε ^ G.w i ≤ ε ^ 1 := pow_le_pow_of_le_one h0.le h1 (G.one_le_w i)
          _ = ε := pow_one _
      · exact le_trans (norm_le_pi_norm x i) hxR
      · exact norm_nonneg _
      · exact h0.le
    have A := HT (dil G.w ε x) (le_trans hdn (by nlinarith))
    rw [← hq] at A
    have A' : |h (dil G.w ε x) - MvPolynomial.eval (dil G.w ε x) q| ≤ C * R^(k+1) * ε^(n+1) := by
      refine A.trans ?_
      calc C * ‖dil G.w ε x‖ ^ (k+1) ≤ C * (ε * R)^(k+1) := by gcongr
        _ = C * R^(k+1) * ε^(k+1) := by rw [mul_pow]; ring
        _ ≤ C * R^(k+1) * ε^(n+1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0.le h1 (by omega)) (by positivity)
    have split : MvPolynomial.eval (dil G.w ε x) q - ∑ j ∈ range (n + 1), ε ^ j * P j x
        = ∑ d ∈ q.support with ¬ Finsupp.weight G.w d < n+1,
            ε ^ (Finsupp.weight G.w d) * (q.coeff d * ∏ i, x i ^ d i) := by
      have e : ∑ j ∈ range (n + 1), ε ^ j * P j x
          = ∑ d ∈ q.support with Finsupp.weight G.w d < n+1,
            ε ^ (Finsupp.weight G.w d) * (q.coeff d * ∏ i, x i ^ d i) := by
        rw [← sum_fiberwise_of_maps_to (s := q.support.filter (fun d => Finsupp.weight G.w d < n+1))
          (t := range (n+1)) (g := fun d => Finsupp.weight G.w d)
          (fun d hd => mem_range.2 (mem_filter.1 hd).2)]
        apply sum_congr rfl
        intro j hj
        simp only [hP]
        rw [comp_eval, mul_sum, filter_filter]
        apply sum_congr
        · apply filter_congr
          intro d _
          have := mem_range.1 hj
          constructor
          · intro e; exact ⟨by omega, e⟩
          · intro e; exact e.2
        · intro d hd
          rw [(mem_filter.1 hd).2.2]
      rw [e, dil_eval, ← sum_filter_add_sum_filter_not q.support (fun d => Finsupp.weight G.w d < n+1)]
      ring
    have B' : |MvPolynomial.eval (dil G.w ε x) q - ∑ j ∈ range (n + 1), ε ^ j * P j x|
        ≤ max B 0 * ε^(n+1) := by
      rw [split]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hb : ∑ d ∈ q.support, |q.coeff d * ∏ i, x i ^ d i| ≤ max B 0 :=
        le_trans (le_trans (le_abs_self _) (hB x hx)) (le_max_left _ _)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (by positivity))
      rw [sum_mul]
      refine le_trans (sum_le_sum (g := fun d => |q.coeff d * ∏ i, x i ^ d i| * ε^(n+1)) ?_)
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
      intro d hd
      rw [abs_mul, abs_of_nonneg (pow_nonneg h0.le _), mul_comm]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact pow_le_pow_of_le_one h0.le h1 (by have := (mem_filter.1 hd).2; omega)
    calc _ ≤ |h (dil G.w ε x) - MvPolynomial.eval (dil G.w ε x) q|
          + |MvPolynomial.eval (dil G.w ε x) q - ∑ j ∈ range (n + 1), ε ^ j * P j x| :=
          abs_sub_le _ _ _
      _ ≤ C * R^(k+1) * ε^(n+1) + max B 0 * ε^(n+1) := add_le_add A' B'
      _ = _ := by ring
  have uniq : ∀ Q : ℕ → (Fin N → ℝ) → ℝ, HasPointwiseExpansion G f g k Q → ∀ j ≤ k, Q j = P j := by
    intro Q hQ j hj
    funext x
    have := coeffs_zero k (fun j => Q j x - P j x) (by
      intro η hη
      obtain ⟨δ, hδ, H⟩ := hQ x (η/2) (by positivity)
      obtain ⟨C, hC, HC⟩ := est k le_rfl {x} isCompact_singleton
      refine ⟨min δ (min 1 (η/2/(C+1))), lt_min hδ (lt_min one_pos (by positivity)), fun ε h0 h1 => ?_⟩
      have a := H ε h0 (lt_of_lt_of_le h1 (min_le_left _ _))
      have h2 : ε < 1 := lt_of_lt_of_le h1 (le_trans (min_le_right _ _) (min_le_left _ _))
      have h3 : ε < η/2/(C+1) := lt_of_lt_of_le h1 (le_trans (min_le_right _ _) (min_le_right _ _))
      have b := HC ε h0 h2.le x rfl
      have h4 : C * ε ≤ η/2 := by
        rw [lt_div_iff₀ (by positivity)] at h3
        nlinarith
      have h5 : C * ε^(k+1) ≤ η/2 * ε^k := by
        rw [pow_succ]
        calc C * (ε^k * ε) = (C*ε) * ε^k := by ring
          _ ≤ η/2 * ε^k := mul_le_mul_of_nonneg_right h4 (by positivity)
      simp only [mul_sub, sum_sub_distrib]
      have e : f (G.mul g (dil G.w ε x)) = h (dil G.w ε x) := rfl
      rw [e] at a
      rw [abs_le] at a b ⊢
      constructor <;> linarith [a.1, a.2, b.1, b.2]) j hj
    exact sub_eq_zero.1 this
  have hdil : ∀ x, HasDerivAt (fun ε : ℝ => dil G.w ε x) (fun i => if G.w i = 1 then x i else 0) 0 := by
    intro x
    rw [hasDerivAt_pi]
    intro i
    have := (hasDerivAt_pow (G.w i) (0:ℝ)).mul_const (x i)
    refine this.congr_deriv ?_
    split_ifs with hi
    · simp [hi]
    · have := G.one_le_w i
      rw [zero_pow (by omega)]; simp
  have dil0 : ∀ x, dil G.w 0 x = 0 := by
    intro x; funext i
    have := G.one_le_w i
    simp [dil, zero_pow (show G.w i ≠ 0 by omega)]
  have h00 : h 0 = f g := by simp [hhdef, G.mul_zero]
  have P0 : ∀ x, P 0 x = f g := by
    intro x
    obtain ⟨C, hC, HC⟩ := est 0 (Nat.zero_le _) {x} isCompact_singleton
    have t1 : Tendsto (fun ε => h (dil G.w ε x)) (𝓝[>] 0) (𝓝 (f g)) := by
      have c : Tendsto (fun ε => h (dil G.w ε x)) (𝓝 0) (𝓝 (h (dil G.w 0 x))) :=
        (hh.continuous.continuousAt).tendsto.comp (hdil x).continuousAt.tendsto
      rw [dil0, h00] at c
      exact c.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (fun ε => h (dil G.w ε x)) (𝓝[>] 0) (𝓝 (P 0 x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have z : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun ε : ℝ => C * ε) (𝓝 0) (𝓝 (C*0)) := tendsto_id.const_mul C
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ z
      filter_upwards [Ioo_mem_nhdsGT (one_pos (α := ℝ))] with ε hε
      have := HC ε hε.1 hε.2.le x rfl
      simpa using this
    exact tendsto_nhds_unique t2 t1
  refine ⟨P, hom, P0, ?_, ?_, uniq, ?_⟩
  · intro hk
    have lim : ∀ K : Set (Fin N → ℝ), IsCompact K → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
        ∀ ε : ℝ, 0 < ε → ε < δ → ∀ x ∈ K, |(h (dil G.w ε x) - f g) / ε - P 1 x| < η := by
      intro K hK η hη
      obtain ⟨C, hC, HC⟩ := est 1 hk K hK
      refine ⟨min 1 (η/(C+1)), lt_min one_pos (by positivity), fun ε h0 h1 x hx => ?_⟩
      have h2 : ε < 1 := lt_of_lt_of_le h1 (min_le_left _ _)
      have h3 : ε < η/(C+1) := lt_of_lt_of_le h1 (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at h3
      have a := HC ε h0 h2.le x hx
      rw [sum_range_succ, sum_range_one, P0, pow_zero, one_mul, pow_one] at a
      have e : (h (dil G.w ε x) - f g) / ε - P 1 x = (h (dil G.w ε x) - (f g + ε * P 1 x))/ε := by
        field_simp
        ring
      rw [e, abs_div, abs_of_pos h0, div_lt_iff₀ h0]
      refine lt_of_le_of_lt a ?_
      rw [show C * ε^(1+1) = (C*ε)*ε by ring]
      exact mul_lt_mul_of_pos_right (by nlinarith) h0
    refine ⟨?_, lim⟩
    intro x y
    have slope : ∀ (u : ℝ → ℝ) (d : ℝ), HasDerivAt u d 0 → u 0 = f g →
        Tendsto (fun ε => (u ε - f g)/ε) (𝓝[>] 0) (𝓝 d) := by
      intro u d hu u0
      have := hu.tendsto_slope_zero_right
      simpa [u0, div_eq_inv_mul] using this
    have plim : ∀ z, Tendsto (fun ε => (h (dil G.w ε z) - f g)/ε) (𝓝[>] 0) (𝓝 (P 1 z)) := by
      intro z
      rw [Metric.tendsto_nhds]
      intro η hη
      obtain ⟨δ, hδ, H⟩ := lim {z} isCompact_singleton η hη
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
      exact H ε hε.1 hε.2 z rfl
    have h1k : (1 : WithTop ℕ∞) ≤ (k:WithTop ℕ∞)+1 := le_add_self
    have hdh : HasFDerivAt h (fderiv ℝ h 0) 0 :=
      (hh.differentiable (by positivity) 0).hasFDerivAt
    have key : ∀ z, P 1 z = fderiv ℝ h 0 (fun i => if G.w i = 1 then z i else 0) := by
      intro z
      have d : HasDerivAt (fun ε => h (dil G.w ε z))
          (fderiv ℝ h 0 (fun i => if G.w i = 1 then z i else 0)) 0 :=
        HasFDerivAt.comp_hasDerivAt (l := h) (f := fun ε => dil G.w ε z) (0:ℝ) (by rw [dil0]; exact hdh) (hdil z)
      exact tendsto_nhds_unique (plim z) (slope _ _ d (by rw [dil0, h00]))
    set F : (Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun p => h (G.mul p.1 p.2) with hF
    have hFc : ContDiff ℝ ((k:WithTop ℕ∞)+1) F := hh.comp hmul
    have hFd : HasFDerivAt F (fderiv ℝ F 0) 0 :=
      (hFc.differentiable (by positivity) 0).hasFDerivAt
    have d : HasDerivAt (fun ε => F (dil G.w ε x, dil G.w ε y))
        (fderiv ℝ F 0 ((fun i => if G.w i = 1 then x i else 0), (fun i => if G.w i = 1 then y i else 0))) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := F) (f := fun ε => (dil G.w ε x, dil G.w ε y)) (0:ℝ) (by rw [dil0, dil0, Prod.mk_zero_zero]; exact hFd)
        ((hdil x).prodMk (hdil y))
    have left : (fderiv ℝ F 0).comp (ContinuousLinearMap.inl ℝ _ _) = fderiv ℝ h 0 := by
      have a : HasFDerivAt (F ∘ (ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin N → ℝ)))
          ((fderiv ℝ F 0).comp (ContinuousLinearMap.inl ℝ _ _)) 0 :=
        HasFDerivAt.comp (0 : Fin N → ℝ) (by rw [map_zero]; exact hFd) (ContinuousLinearMap.hasFDerivAt _)
      have e : F ∘ (ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin N → ℝ)) = h := by
        funext z; simp [hF, G.mul_zero]
      rw [e] at a
      exact a.unique hdh
    have right : (fderiv ℝ F 0).comp (ContinuousLinearMap.inr ℝ _ _) = fderiv ℝ h 0 := by
      have a : HasFDerivAt (F ∘ (ContinuousLinearMap.inr ℝ (Fin N → ℝ) (Fin N → ℝ)))
          ((fderiv ℝ F 0).comp (ContinuousLinearMap.inr ℝ _ _)) 0 :=
        HasFDerivAt.comp (0 : Fin N → ℝ) (by rw [map_zero]; exact hFd) (ContinuousLinearMap.hasFDerivAt _)
      have e : F ∘ (ContinuousLinearMap.inr ℝ (Fin N → ℝ) (Fin N → ℝ)) = h := by
        funext z; simp [hF, G.zero_mul]
      rw [e] at a
      exact a.unique hdh
    have t1 := slope _ _ d (by simp [hF, dil0, G.mul_zero, h00])
    have t2 : Tendsto (fun ε => (F (dil G.w ε x, dil G.w ε y) - f g)/ε) (𝓝[>] 0)
        (𝓝 (P 1 (G.mul x y))) := by
      refine (plim (G.mul x y)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [hF]
      rw [G.dil_mul ε hε]
    rw [tendsto_nhds_unique t2 t1, key x, key y]
    conv_rhs => rw [← left]
    nth_rw 2 [left]
    rw [← right]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply]
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  · intro K hK
    obtain ⟨C, _, HC⟩ := est k le_rfl K hK
    exact ⟨C, HC⟩
  · intro hw hadd j hj x
    have := uniq (fun j x => (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j f g (fun _ => x)) (by
      intro z η hη
      obtain ⟨C, hC, HT⟩ := taylor h k hh ‖z‖ (norm_nonneg _)
      refine ⟨min 1 (η/(C * ‖z‖^(k+1)+1)), lt_min one_pos (by positivity), fun ε h0 h1 => ?_⟩
      have h2 : ε < 1 := lt_of_lt_of_le h1 (min_le_left _ _)
      have h3 : ε < η/(C * ‖z‖^(k+1)+1) := lt_of_lt_of_le h1 (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at h3
      have ed : dil G.w ε z = ε • z := by
        funext i; simp [dil, hw]
      have hn : ‖ε • z‖ = ε * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg h0.le]
      have a := HT (ε • z) (by rw [hn]; exact mul_le_of_le_one_left (norm_nonneg _) h2.le)
      have eh : h = fun y => f (g + y) := by funext y; simp [hhdef, hadd]
      have es : ∀ m, iteratedFDeriv ℝ m h 0 (fun _ => ε • z)
          = ε^m * iteratedFDeriv ℝ m f g (fun _ => z) := by
        intro m
        rw [eh, iteratedFDeriv_comp_add_left, add_zero]
        rw [ContinuousMultilinearMap.map_smul_univ (iteratedFDeriv ℝ m f g) (fun _ => ε) (fun _ => z)]
        simp
      have e : f (G.mul g (dil G.w ε z)) = h (ε • z) := by rw [ed]
      rw [e]
      have es' : ∑ j ∈ range (k + 1), ε ^ j * ((j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j f g (fun _ => z))
          = ∑ m ∈ range (k+1), (m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m h 0 (fun _ => ε • z) := by
        apply sum_congr rfl
        intro m _
        rw [es]; ring
      rw [es']
      refine a.trans ?_
      rw [hn, mul_pow, pow_succ ε]
      calc C * (ε^k * ε * ‖z‖^(k+1)) = (ε * (C * ‖z‖^(k+1))) * ε^k := by ring
        _ ≤ η * ε^k := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)) j hj
    exact (congrFun this x).symm
