import OMAStatements.S_mo_214671

open OMA.S_mo_214671
open MvPolynomial MeasureTheory
open scoped unitInterval

namespace OMA.P_mo_214671

noncomputable def basePoly (n : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∏ i ∈ Finset.range n, (X 0 - C (2 * (i : ℤ) + 4))

noncomputable def examplePoly (n d : ℕ) : MvPolynomial (Fin 2) ℤ :=
  basePoly n ^ 2 - X 1 ^ d

def factors {R : Type*} [CommRing R] (n : ℕ) (x : R) : R :=
  ∏ i ∈ Finset.range n, (x - (2 * (i : R) + 4))

lemma eval_example {R : Type*} [CommRing R] (n d : ℕ) (x y : R) :
    (examplePoly n d).eval₂ (Int.castRingHom R) ![x, y] = factors n x ^ 2 - y ^ d := by
  simp [examplePoly, basePoly, factors, eval₂_sub, eval₂_pow]

lemma degree_example {n d : ℕ} (h : 2 * n < d) :
    (examplePoly n d).totalDegree = d := by
  have hb : (basePoly n).totalDegree ≤ n := by
    unfold basePoly
    refine (totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ Finset.range n, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro i _
        simpa using (totalDegree_sub_C_le (X (R := ℤ) (0 : Fin 2)) (2 * (i : ℤ) + 4))
      _ = n := by simp
  have hsq : (basePoly n ^ 2).totalDegree < d := by
    have hp := totalDegree_pow (basePoly n) 2
    omega
  unfold examplePoly
  rw [sub_eq_add_neg, totalDegree_add_eq_right_of_totalDegree_lt,
    totalDegree_neg, totalDegree_X_pow]
  simpa only [totalDegree_neg, totalDegree_X_pow] using hsq

lemma factors_at_root (n i : ℕ) (hi : i < n) :
    factors n (2 * (i : ℝ) + 4) = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hi)
  exact sub_self _

lemma factors_at_sample_ne_zero (n i : ℕ) : factors n (2 * (i : ℝ) + 3) ≠ 0 := by
  unfold factors
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  apply sub_ne_zero.mpr
  intro h
  have hz : (2 : ℤ) * (i : ℤ) + 3 = 2 * (j : ℤ) + 4 := by exact_mod_cast h
  omega

lemma many_components (n d : ℕ) (hd : d ≠ 0) :
    ∃ points : Fin n → ℝ × ℝ, (∀ i, points i ∈ torusZeros (examplePoly n d)) ∧
      Function.Injective
        (fun i => connectedComponentIn (torusZeros (examplePoly n d)) (points i)) := by
  let x : Fin n → ℝ := fun i => 2 * (i.val : ℝ) + 3
  let y : Fin n → ℝ := fun i => (factors n (x i) ^ 2) ^ ((d : ℝ)⁻¹)
  let points : Fin n → ℝ × ℝ := fun i => (x i, y i)
  have hpoints (i : Fin n) : points i ∈ torusZeros (examplePoly n d) := by
    change x i ≠ 0 ∧ y i ≠ 0 ∧
      (examplePoly n d).eval₂ (Int.castRingHom ℝ) ![x i, y i] = 0
    have hx : 0 < x i := by dsimp [x]; positivity
    have hy : 0 < y i := Real.rpow_pos_of_pos
      (sq_pos_of_ne_zero (factors_at_sample_ne_zero n i.val)) _
    refine ⟨hx.ne', hy.ne', ?_⟩
    rw [eval_example, Real.rpow_inv_natCast_pow (sq_nonneg (factors n (x i))) hd,
      sub_self]
  refine ⟨points, hpoints, ?_⟩
  have separate (i j : Fin n) (hij : i < j) :
      connectedComponentIn (torusZeros (examplePoly n d)) (points i) ≠
      connectedComponentIn (torusZeros (examplePoly n d)) (points j) := by
    intro hEq
    let S := connectedComponentIn (torusZeros (examplePoly n d)) (points i)
    have hS : IsPreconnected (Prod.fst '' S) :=
      isPreconnected_connectedComponentIn.image _ continuous_fst.continuousOn
    have hi : x i ∈ Prod.fst '' S := ⟨points i, mem_connectedComponentIn (hpoints i), rfl⟩
    have hj : x j ∈ Prod.fst '' S := by
      refine ⟨points j, ?_, rfl⟩
      change points j ∈ connectedComponentIn _ (points i)
      rw [hEq]
      exact mem_connectedComponentIn (hpoints j)
    have hlt : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      exact_mod_cast (Nat.succ_le_iff.mpr hij : i.val + 1 ≤ j.val)
    have hb : 2 * (i.val : ℝ) + 4 ∈ Prod.fst '' S :=
      hS.ordConnected.out hi hj ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
    obtain ⟨p, hp, hroot⟩ := hb
    obtain ⟨_, hpn, he⟩ := connectedComponentIn_subset _ _ hp
    rw [eval_example, hroot, factors_at_root n i.val i.isLt, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_sub, neg_eq_zero] at he
    exact (pow_ne_zero d hpn) he
  intro i j heq
  rcases lt_trichotomy i j with hij | hij | hji
  · exact (separate i j hij heq).elim
  · exact hij
  · exact (separate j i hji heq.symm).elim

lemma circle_norm (t : unitInterval) : ‖circlePoint t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma circle_continuous : Continuous circlePoint := by
  unfold circlePoint
  fun_prop

noncomputable def sizeBound (n : ℕ) : ℝ := ((2 * (n : ℝ) + 5) ^ n) ^ 2 + 1

lemma circle_factors_bounds (n : ℕ) (hn : 0 < n) (t : unitInterval) :
    3 ≤ ‖factors n (circlePoint t)‖ ∧
      ‖factors n (circlePoint t)‖ ≤ (2 * (n : ℝ) + 5) ^ n := by
  have hnorm (i : ℕ) : ‖(2 * (i : ℂ) + 4)‖ = 2 * (i : ℝ) + 4 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  unfold factors
  rw [norm_prod]
  constructor
  · have hprod : (3 : ℝ) ^ n ≤
        ∏ i ∈ Finset.range n, ‖circlePoint t - (2 * (i : ℂ) + 4)‖ := by
      calc
        (3 : ℝ) ^ n = ∏ _i ∈ Finset.range n, (3 : ℝ) := by simp
        _ ≤ _ := by
          apply Finset.prod_le_prod (fun _ _ => by norm_num)
          intro i _
          have h := norm_sub_norm_le (2 * (i : ℂ) + 4) (circlePoint t)
          rw [hnorm, circle_norm, norm_sub_rev] at h
          have hi : (0 : ℝ) ≤ (i : ℝ) := by positivity
          linarith
    have hthree : (3 : ℝ) ≤ 3 ^ n := by
      cases n with
      | zero => omega
      | succ n =>
        rw [pow_succ]
        have hpow : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
        linarith
    exact hthree.trans hprod
  · calc
      _ ≤ ∏ _i ∈ Finset.range n, (2 * (n : ℝ) + 5) := by
        apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        intro i hi
        have hin : (i : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Finset.mem_range.mp hi).le
        have h := norm_sub_le (circlePoint t) (2 * (i : ℂ) + 4)
        rw [circle_norm, hnorm] at h
        linarith
      _ = _ := by simp

lemma eval_bounds (n d : ℕ) (hn : 0 < n) (t : unitInterval × unitInterval) :
    1 ≤ ‖factors n (circlePoint t.1) ^ 2 - circlePoint t.2 ^ d‖ ∧
      ‖factors n (circlePoint t.1) ^ 2 - circlePoint t.2 ^ d‖ ≤ sizeBound n := by
  obtain ⟨hlo, hhi⟩ := circle_factors_bounds n hn t.1
  have hu : ‖circlePoint t.2 ^ d‖ = 1 := by rw [norm_pow, circle_norm, one_pow]
  constructor
  · have h := norm_sub_norm_le (factors n (circlePoint t.1) ^ 2) (circlePoint t.2 ^ d)
    rw [norm_pow, hu] at h
    nlinarith
  · have h := norm_sub_le (factors n (circlePoint t.1) ^ 2) (circlePoint t.2 ^ d)
    rw [norm_pow, hu] at h
    unfold sizeBound
    refine h.trans (add_le_add_left ?_ _)
    gcongr

lemma log_example (n d : ℕ) (t : unitInterval × unitInterval) :
    logValue (examplePoly n d) t =
      Real.log ‖factors n (circlePoint t.1) ^ 2 - circlePoint t.2 ^ d‖ := by
  rw [logValue, eval_example]

lemma log_integrable (n d : ℕ) (hn : 0 < n) :
    Integrable (logValue (examplePoly n d)) := by
  have hc : Continuous (fun t : unitInterval × unitInterval =>
      ‖factors n (circlePoint t.1) ^ 2 - circlePoint t.2 ^ d‖) := by
    unfold factors
    have h := circle_continuous
    fun_prop
  have hlog : Continuous (logValue (examplePoly n d)) := by
    rw [show logValue (examplePoly n d) = _ from funext (log_example n d)]
    exact continuous_iff_continuousAt.mpr fun t =>
      (Real.continuousAt_log (by have := (eval_bounds n d hn t).1; positivity)).comp hc.continuousAt
  exact hlog.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma average_bounds (n d : ℕ) (hn : 0 < n) :
    0 ≤ (∫ t, logValue (examplePoly n d) t) ∧
      (∫ t, logValue (examplePoly n d) t) ≤ Real.log (sizeBound n) := by
  have hi := log_integrable n d hn
  constructor
  · apply integral_nonneg
    intro t
    rw [log_example]
    exact Real.log_nonneg (eval_bounds n d hn t).1
  · have h := integral_mono hi (integrable_const (Real.log (sizeBound n))) (fun t => by
      rw [log_example]
      obtain ⟨hlo, hhi⟩ := eval_bounds n d hn t
      exact Real.log_le_log (by positivity) hhi)
    simpa using h

end OMA.P_mo_214671

open OMA.P_mo_214671

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_214671.main) := by
  rintro ⟨ε, N, hε, hbound⟩
  let n := N + 1
  have hn : 0 < n := by dsimp [n]; omega
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.log (sizeBound n) / ε)
  let d := 2 * n + k + 1
  have hd : 0 < d := by dsimp [d]; omega
  have hdeg : (examplePoly n d).totalDegree = d := degree_example (by dsimp [d]; omega)
  have hdn : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hk' : Real.log (sizeBound n) < ε * (d : ℝ) := by
    have h := (div_lt_iff₀ hε).mp hk
    have hkd : (k : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (show k ≤ d by dsimp [d]; omega)
    calc
      Real.log (sizeBound n) < (k : ℝ) * ε := h
      _ = ε * (k : ℝ) := mul_comm _ _
      _ ≤ ε * (d : ℝ) := mul_le_mul_of_nonneg_left hkd hε.le
  obtain ⟨hlo, hhi⟩ := average_bounds n d hn
  have hsmall : normalizedMahler (examplePoly n d) < ε := by
    unfold normalizedMahler
    rw [hdeg, div_lt_iff₀ hdn]
    exact hhi.trans_lt hk'
  have hnonneg : 0 ≤ normalizedMahler (examplePoly n d) := by
    unfold normalizedMahler
    rw [hdeg]
    exact div_nonneg hlo hdn.le
  obtain ⟨points, hz, hinj⟩ := many_components n d hd.ne'
  exact hbound _ (by rw [hdeg]; exact hd) (log_integrable n d hn) hnonneg hsmall points hz hinj
