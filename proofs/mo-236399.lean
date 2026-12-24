import OMAStatements.S_mo_236399
import Mathlib

open Filter MeasureTheory OMA.S_mo_236399

private lemma normSq_pos {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < normSq n x := by
  have hex : ∃ j : Fin n, x j ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  rcases hex with ⟨j, hj⟩
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩

private lemma hasDerivAt_normSq_coord (n : ℕ) (j : Fin n) (x : Fin n → ℝ) :
    HasDerivAt (fun s : ℝ => normSq n (Function.update x j s)) (2 * x j) (x j) := by
  have hfn : (fun s : ℝ => normSq n (Function.update x j s)) =
      fun s => (∑ k ∈ Finset.univ.erase j, x k ^ 2) + s ^ 2 := by
    ext s; simp only [normSq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
    have hs : ∑ k ∈ Finset.univ.erase j, (Function.update x j s k) ^ 2 =
        ∑ k ∈ Finset.univ.erase j, x k ^ 2 :=
      Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [hs]; ring
  rw [hfn]
  exact (((hasDerivAt_id' (x j)).pow 2).const_add _).congr_deriv (by ring)

theorem OMA.solution : type_of% @OMA.S_mo_236399.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Conformal scaling of 2-energy, n-energy, and p-energy
    intro n p lam hn hlam
    refine ⟨?_, ?_, ?_, by rw [← Real.rpow_add hlam]; rfl⟩
    · rw [← Real.rpow_add hlam, Real.rpow_def_of_pos hlam, Real.exp_eq_one_iff,
        mul_eq_zero, Real.log_eq_zero]
      constructor
      · rintro ((h | h | h) | h)
        · exact Or.inl (by linarith)
        · exact Or.inl h
        · exact Or.inl (by linarith)
        · exact Or.inr (by
            have : (n : ℝ) = 2 := by linarith
            exact_mod_cast this)
      · rintro (h | h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inr (by subst h; norm_num)
    · intro hn3 hlam1
      have hneg : (2 : ℝ) - (n : ℝ) < 0 := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        linarith
      exact Real.rpow_lt_one_of_one_lt_of_neg hlam1 hneg
    · rw [← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero]
  · -- (2) Hedgehog map gradient norm & radial 2-energy / n-energy integrals
    intro n x ε hn hx
    have hns_pos : 0 < normSq n x := normSq_pos hx
    set r := Real.sqrt (normSq n x)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hns_pos
    have hr2 : r ^ 2 = normSq n x := Real.sq_sqrt hns_pos.le
    have hpd : ∀ i j : Fin n, pDeriv n j (fun y => hedgehog n y i) x =
        ((if i = j then (1 : ℝ) else 0) * normSq n x - x i * x j) / r ^ 3 := by
      intro i j
      have hsq_d : HasDerivAt (fun s : ℝ => Real.sqrt (normSq n (Function.update x j s)))
          (x j / r) (x j) := by
        have h := (hasDerivAt_normSq_coord n j x).sqrt (by rw [Function.update_eq_self]; exact hns_pos.ne')
        exact h.congr_deriv (by rw [Function.update_eq_self]; ring)
      have hnum_d : HasDerivAt (fun s : ℝ => Function.update x j s i)
          (if i = j then (1 : ℝ) else 0) (x j) := by
        by_cases hij : i = j
        · subst hij; simpa [Function.update_self] using hasDerivAt_id' (x i)
        · simpa [Function.update_of_ne hij, hij] using hasDerivAt_const (x j) (x i)
      have hdiv := hnum_d.div hsq_d (by rw [Function.update_eq_self]; exact hr_pos.ne')
      rw [pDeriv]
      change deriv (fun s => Function.update x j s i / Real.sqrt (normSq n (Function.update x j s))) (x j) = _
      have hd := hdiv.deriv
      change deriv (fun s => Function.update x j s i / Real.sqrt (normSq n (Function.update x j s))) (x j) = _ at hd
      rw [hd, Function.update_eq_self]
      change ((if i = j then (1 : ℝ) else 0) * r - x i * (x j / r)) / r ^ 2 = _
      field_simp [hr_pos.ne']
      rw [hr2]
    have hgrad : ∑ i : Fin n, ∑ j : Fin n, (pDeriv n j (fun y => hedgehog n y i) x) ^ 2 =
        ((n : ℝ) - 1) / normSq n x := by
      have hsq_term : ∀ i j : Fin n,
          (pDeriv n j (fun y => hedgehog n y i) x) ^ 2 =
          ((if i = j then normSq n x ^ 2 else 0) -
            2 * (if i = j then normSq n x * x i ^ 2 else 0) + x i ^ 2 * x j ^ 2) / normSq n x ^ 3 := by
        intro i j
        rw [hpd i j, div_pow, show (r ^ 3) ^ 2 = normSq n x ^ 3 by
          calc (r ^ 3) ^ 2 = (r ^ 2) ^ 3 := by ring
            _ = normSq n x ^ 3 := by rw [hr2]]
        by_cases hij : i = j
        · subst hij; simp; ring
        · simp [hij]; ring
      simp_rw [hsq_term, ← Finset.sum_div]
      rw [show ∑ i : Fin n, ∑ j : Fin n,
            ((if i = j then normSq n x ^ 2 else 0) -
              2 * (if i = j then normSq n x * x i ^ 2 else 0) + x i ^ 2 * x j ^ 2) =
          ((n : ℝ) - 1) * normSq n x ^ 2 by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hs1 : ∑ i : Fin n, ∑ j : Fin n, (if i = j then normSq n x ^ 2 else 0) =
            (n : ℝ) * normSq n x ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
        have hs2 : ∑ i : Fin n, ∑ j : Fin n, (if i = j then normSq n x * x i ^ 2 else 0) =
            normSq n x ^ 2 := by
          have : ∀ i : Fin n, ∑ j : Fin n, (if i = j then normSq n x * x i ^ 2 else 0) =
              normSq n x * x i ^ 2 := fun i => by simp
          simp_rw [this, ← Finset.mul_sum]; change normSq n x * normSq n x = _; ring
        have hs3 : ∑ i : Fin n, ∑ j : Fin n, x i ^ 2 * x j ^ 2 = normSq n x ^ 2 := by
          simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]; change normSq n x * normSq n x = _; ring
        rw [hs1, hs2, show ∑ x_1 : Fin n, x x_1 ^ 2 * ∑ i : Fin n, x i ^ 2 = normSq n x ^ 2 by
          rw [← Finset.sum_mul]; change normSq n x * normSq n x = _; ring]; ring]
      field_simp [hns_pos.ne']
    have hinv_int : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∫ r in δ..1, r ^ (-(1 : ℝ)) = -Real.log δ := by
      intro δ hδ _
      have h1 : (∫ r in δ..1, r ^ (-(1 : ℝ))) = ∫ r in δ..1, r⁻¹ :=
        intervalIntegral.integral_congr fun r _ => Real.rpow_neg_one r
      rw [h1, integral_inv_of_pos hδ (by norm_num : (0 : ℝ) < 1), one_div, Real.log_inv]
    have hlog_top : Tendsto (fun δ : ℝ => -Real.log δ) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    refine ⟨hgrad, ?_, ?_, ?_⟩
    · intro hn2; subst hn2
      have hval : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          ∫ r in δ..1, (((2 : ℕ) : ℝ) - 1) * r ^ (((2 : ℕ) : ℝ) - 3) = -Real.log δ := by
        intro δ hδ hδ1
        have heq : (fun r : ℝ => (((2 : ℕ) : ℝ) - 1) * r ^ (((2 : ℕ) : ℝ) - 3)) =
            fun r => r ^ (-(1 : ℝ)) := by ext r; norm_num
        rw [heq, hinv_int δ hδ hδ1]
      refine ⟨hval ε, hlog_top.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with δ ⟨hδ0, hδ1⟩
      exact (hval δ hδ0 hδ1.le).symm
    · intro hn3
      have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have hn2_pos : 0 < (n : ℝ) - 2 := by linarith
      have hval : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          ∫ r in δ..1, ((n : ℝ) - 1) * r ^ ((n : ℝ) - 3) =
            ((n : ℝ) - 1) * (1 - δ ^ ((n : ℝ) - 2)) / ((n : ℝ) - 2) := by
        intro δ hδ hδ1
        rw [intervalIntegral.integral_const_mul]
        have hne : (0 : ℝ) ∉ Set.uIcc δ 1 := by
          rw [Set.uIcc_of_le hδ1]; intro h0; linarith [h0.1]
        rw [integral_rpow (Or.inr ⟨by linarith, hne⟩), Real.one_rpow,
          show (n : ℝ) - 3 + 1 = (n : ℝ) - 2 by ring]
        ring
      refine ⟨hval ε, ?_⟩
      have h0 : Tendsto (fun δ : ℝ => δ ^ ((n : ℝ) - 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hc := Real.continuous_rpow_const hn2_pos.le
        simpa [Real.zero_rpow hn2_pos.ne'] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hlim : Tendsto (fun δ : ℝ => ((n : ℝ) - 1) * (1 - δ ^ ((n : ℝ) - 2)) / ((n : ℝ) - 2))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (((n : ℝ) - 1) / ((n : ℝ) - 2))) := by
        simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul ((n : ℝ) - 1)).div_const ((n : ℝ) - 2)
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with δ ⟨hδ0, hδ1⟩
      exact (hval δ hδ0 hδ1.le).symm
    · have hc_pos : 0 < ((n : ℝ) - 1) ^ ((n : ℝ) / 2) := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        exact Real.rpow_pos_of_pos (by linarith) _
      refine (hlog_top.const_mul_atTop hc_pos).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with δ ⟨hδ0, hδ1⟩
      rw [intervalIntegral.integral_const_mul, hinv_int δ hδ0 hδ1.le]
  · -- (3) Energy dissipation identity and S^1 heat flow mode
    intro E D k t x
    refine ⟨?_, ?_⟩
    · intro hDc hDnn hEd ht
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hEd s) ((hDc.const_mul (-2)).intervalIntegrable 0 t)
      have hmul : ∫ s in (0 : ℝ)..t, (-2 : ℝ) * D s = -2 * ∫ s in (0 : ℝ)..t, D s :=
        intervalIntegral.integral_const_mul (-2) D
      have hD_int_nn : 0 ≤ ∫ s in (0 : ℝ)..t, D s :=
        intervalIntegral.integral_nonneg ht fun s _ => hDnn s
      refine ⟨by linarith, by linarith⟩
    · dsimp only
      have hdt : deriv (fun s => Real.exp (-(k ^ 2) * s) * Real.sin (k * x)) t =
          -(k ^ 2) * (Real.exp (-(k ^ 2) * t) * Real.sin (k * x)) := by
        have he : HasDerivAt (fun s : ℝ => Real.exp (-(k ^ 2) * s)) (-(k ^ 2) * Real.exp (-(k ^ 2) * t)) t :=
          (((hasDerivAt_id' t).const_mul (-(k ^ 2))).exp).congr_deriv (by ring)
        exact (he.mul_const (Real.sin (k * x))).deriv.trans (by ring)
      have hdx1 : ∀ y : ℝ, deriv (fun z => Real.exp (-(k ^ 2) * t) * Real.sin (k * z)) y =
          Real.exp (-(k ^ 2) * t) * (k * Real.cos (k * y)) := fun y => by
        have hs : HasDerivAt (fun z : ℝ => Real.sin (k * z)) (Real.cos (k * y) * k) y := by
          simpa [Function.comp_def] using (Real.hasDerivAt_sin (k * y)).comp y ((hasDerivAt_id' y).const_mul k)
        exact (hs.const_mul (Real.exp (-(k ^ 2) * t))).deriv.trans (by ring)
      have hdx2 : deriv (deriv (fun z => Real.exp (-(k ^ 2) * t) * Real.sin (k * z))) x =
          -(k ^ 2) * (Real.exp (-(k ^ 2) * t) * Real.sin (k * x)) := by
        rw [funext hdx1]
        have hc : HasDerivAt (fun y : ℝ => Real.cos (k * y)) (-Real.sin (k * x) * k) x := by
          simpa [Function.comp_def] using (Real.hasDerivAt_cos (k * x)).comp x ((hasDerivAt_id' x).const_mul k)
        exact ((hc.const_mul k).const_mul (Real.exp (-(k ^ 2) * t))).deriv.trans (by ring)
      refine ⟨by rw [hdt, hdx2], ?_⟩
      rw [hdx1 x, mul_pow]
      congr 1; rw [pow_two, ← Real.exp_add]; congr 1; ring
