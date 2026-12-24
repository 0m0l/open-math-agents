import OMAStatements.S_mo_420476
import Mathlib

open Filter MeasureTheory OMA.S_mo_420476

private lemma normSq3_pos {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < normSq3 x := by
  have hex : ∃ j : Fin 3, x j ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  rcases hex with ⟨j, hj⟩
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩

private lemma pDeriv3_abcU (A B C ν t : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) :
    pDeriv3 i (fun y => abcU A B C ν t y j) x =
      Real.exp (-ν * t) *
        (match j, i with
        | 0, 1 => -C * Real.sin (x 1)
        | 0, 2 => A * Real.cos (x 2)
        | 1, 0 => B * Real.cos (x 0)
        | 1, 2 => -A * Real.sin (x 2)
        | 2, 0 => -B * Real.sin (x 0)
        | 2, 1 => C * Real.cos (x 1)
        | _, _ => 0) := by
  fin_cases j <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, pDeriv3, abcU,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  · simp [deriv_const]
  · exact (((Real.hasDerivAt_cos (x 1)).const_mul C).const_add (A * Real.sin (x 2)) |>.const_mul _).deriv.trans (by ring)
  · exact (((Real.hasDerivAt_sin (x 2)).const_mul A).add_const (C * Real.cos (x 1)) |>.const_mul _).deriv.trans (by ring)
  · exact (((Real.hasDerivAt_sin (x 0)).const_mul B).add_const (A * Real.cos (x 2)) |>.const_mul _).deriv.trans (by ring)
  · simp [deriv_const]
  · exact (((Real.hasDerivAt_cos (x 2)).const_mul A).const_add (B * Real.sin (x 0)) |>.const_mul _).deriv.trans (by ring)
  · exact (((Real.hasDerivAt_cos (x 0)).const_mul B).const_add (C * Real.sin (x 1)) |>.const_mul _).deriv.trans (by ring)
  · exact (((Real.hasDerivAt_sin (x 1)).const_mul C).add_const (B * Real.cos (x 0)) |>.const_mul _).deriv.trans (by ring)
  · simp [deriv_const]

private lemma pDeriv3_comm {p : (Fin 3 → ℝ) → ℝ} (hp : ContDiff ℝ 2 p) (i j : Fin 3) (x : Fin 3 → ℝ) :
    pDeriv3 i (pDeriv3 j p) x = pDeriv3 j (pDeriv3 i p) x := by
  have h1 : ∀ a b : Fin 3, pDeriv3 a (pDeriv3 b p) x =
      fderiv ℝ (fderiv ℝ p) x (Pi.single a 1) (Pi.single b 1) := by
    intro a b
    have hpd : pDeriv3 b p = fun y => fderiv ℝ p y (Pi.single b 1) := by
      ext y
      have hupd : HasDerivAt (fun s : ℝ => Function.update y b s) (Pi.single b (1 : ℝ)) (y b) := by
        rw [hasDerivAt_pi]; intro k; by_cases hk : k = b
        · subst hk; simpa [Pi.single_eq_same] using hasDerivAt_id' (y k)
        · simpa [Function.update_of_ne hk, Pi.single_eq_of_ne hk] using hasDerivAt_const (y b) (y k)
      have hf : HasFDerivAt p (fderiv ℝ p y) (Function.update y b (y b)) := by
        rw [Function.update_eq_self]
        exact ((hp.differentiable (by norm_num)).differentiableAt (x := y)).hasFDerivAt
      exact (hf.comp_hasDerivAt (y b) hupd).deriv
    rw [pDeriv3, hpd]
    have hupd : HasDerivAt (fun s : ℝ => Function.update x a s) (Pi.single a (1 : ℝ)) (x a) := by
      rw [hasDerivAt_pi]; intro k; by_cases hk : k = a
      · subst hk; simpa [Pi.single_eq_same] using hasDerivAt_id' (x k)
      · simpa [Function.update_of_ne hk, Pi.single_eq_of_ne hk] using hasDerivAt_const (x a) (x k)
    have hdf : HasFDerivAt (fderiv ℝ p) (fderiv ℝ (fderiv ℝ p) x) (Function.update x a (x a)) := by
      rw [Function.update_eq_self]
      have hd1 : ContDiff ℝ 1 (fderiv ℝ p) := hp.fderiv_right (by norm_num)
      exact ((hd1.differentiable (by norm_num)).differentiableAt (x := x)).hasFDerivAt
    have hcomp := hdf.comp_hasDerivAt (x a) hupd
    have happ := (ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ))).hasFDerivAt.comp_hasDerivAt (x a) hcomp
    exact happ.deriv
  rw [h1 i j, h1 j i]
  exact ((hp.contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num)).eq (Pi.single i 1) (Pi.single j 1)

theorem OMA.solution : type_of% @OMA.S_mo_420476.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Biot-Savart kernel scaling, divergence-free, cross-product bounds
    intro x w lam hx hlam
    have hpos : 0 < normSq3 x := normSq3_pos hx
    have hspos : 0 < Real.sqrt (normSq3 x) := Real.sqrt_pos.mpr hpos
    have hpi : 0 < Real.pi := Real.pi_pos
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext j; simp only [bsK, Pi.smul_apply, smul_eq_mul]
      have hns : normSq3 (lam • x) = lam ^ 2 * normSq3 x := by
        simp only [normSq3, dot3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hns, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam.le, mul_pow]
      field_simp [hlam.ne', hpi.ne', hspos.ne']
    · have hpd : ∀ j : Fin 3, pDeriv3 j (fun y => bsK y j) x =
          (3 * x j ^ 2 - normSq3 x) / (4 * Real.pi * (Real.sqrt (normSq3 x)) ^ 5) := by
        intro j
        have hns_d : HasDerivAt (fun s : ℝ => normSq3 (Function.update x j s)) (2 * x j) (x j) := by
          have hfn : (fun s : ℝ => normSq3 (Function.update x j s)) =
              fun s => (∑ i ∈ Finset.univ.erase j, x i * x i) + s * s := by
            ext s; simp only [normSq3, dot3]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
            have hs : ∑ i ∈ Finset.univ.erase j, Function.update x j s i * Function.update x j s i =
                ∑ i ∈ Finset.univ.erase j, x i * x i :=
              Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            rw [hs]; ring
          rw [hfn]
          have hd := ((hasDerivAt_id' (x j)).mul (hasDerivAt_id' (x j))).const_add
            (∑ i ∈ Finset.univ.erase j, x i * x i)
          exact hd.congr_deriv (by ring)
        have hsq_d : HasDerivAt (fun s : ℝ => Real.sqrt (normSq3 (Function.update x j s)))
            (x j / Real.sqrt (normSq3 x)) (x j) := by
          have h := hns_d.sqrt (by rw [Function.update_eq_self]; exact hpos.ne')
          exact h.congr_deriv (by rw [Function.update_eq_self]; ring)
        have hden_d : HasDerivAt (fun s : ℝ => 4 * Real.pi * (Real.sqrt (normSq3 (Function.update x j s))) ^ 3)
            (12 * Real.pi * x j * Real.sqrt (normSq3 x)) (x j) := by
          have h := (hsq_d.pow 3).const_mul (4 * Real.pi)
          exact h.congr_deriv (by rw [Function.update_eq_self]; field_simp [hspos.ne']; ring)
        have hnum_d : HasDerivAt (fun s : ℝ => -Function.update x j s j) (-1) (x j) := by
          have hfn : (fun s : ℝ => -Function.update x j s j) = fun s => -s := by ext s; simp
          rw [hfn]; exact (hasDerivAt_id' (x j)).neg
        have hdiv : HasDerivAt (fun s : ℝ => bsK (Function.update x j s) j) _ (x j) :=
          hnum_d.div hden_d (by rw [Function.update_eq_self]; positivity)
        rw [pDeriv3, hdiv.deriv, Function.update_eq_self]
        have hsq : Real.sqrt (normSq3 x) ^ 2 = normSq3 x := Real.sq_sqrt hpos.le
        field_simp [hpi.ne', hspos.ne']
        rw [hsq]; ring
      simp_rw [hpd, ← Finset.sum_div]
      have hnum : ∑ j : Fin 3, (3 * x j ^ 2 - normSq3 x) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have : ∑ j : Fin 3, x j ^ 2 = normSq3 x := by simp [normSq3, dot3, sq]
        rw [this]; ring
      rw [hnum, zero_div]
    · simp only [dot3, cross3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
    · simp only [dot3, cross3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
    · simp only [normSq3, dot3, cross3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hlag : (bsK x 1 * w 2 - bsK x 2 * w 1) * (bsK x 1 * w 2 - bsK x 2 * w 1) +
          (bsK x 2 * w 0 - bsK x 0 * w 2) * (bsK x 2 * w 0 - bsK x 0 * w 2) +
          (bsK x 0 * w 1 - bsK x 1 * w 0) * (bsK x 0 * w 1 - bsK x 1 * w 0) +
          (bsK x 0 * w 0 + bsK x 1 * w 1 + bsK x 2 * w 2) ^ 2 =
          (bsK x 0 * bsK x 0 + bsK x 1 * bsK x 1 + bsK x 2 * bsK x 2) * (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) := by ring
      nlinarith [sq_nonneg (bsK x 0 * w 0 + bsK x 1 * w 1 + bsK x 2 * w 2)]
  · -- (2) Radial cutoff integrals in R^3
    intro q ε R
    have hint_rpow : ∀ (α a b : ℝ), α ≠ -1 → 0 < a → a ≤ b →
        ∫ r in a..b, r ^ α = (b ^ (α + 1) - a ^ (α + 1)) / (α + 1) := by
      intro α a b hα ha hab
      have hpos : ∀ r ∈ Set.uIcc a b, 0 < r := fun r hr => by
        rw [Set.uIcc_of_le hab] at hr; linarith [hr.1]
      have hne : ∀ r ∈ Set.uIcc a b, r ≠ 0 := fun r hr => (hpos r hr).ne'
      exact integral_rpow (Or.inr ⟨hα, fun h0 => hne 0 h0 rfl⟩)
    refine ⟨?_, ?_, ?_, by norm_num⟩
    · intro _ hq
      have hα : 2 - 2 * q ≠ -1 := by linarith
      have hp : 0 < 3 - 2 * q := by linarith
      have hval : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∫ r in δ..1, r ^ (2 - 2 * q) = (1 - δ ^ (3 - 2 * q)) / (3 - 2 * q) := by
        intro δ hδ hδ1
        rw [hint_rpow (2 - 2 * q) δ 1 hα hδ hδ1, Real.one_rpow,
          show 2 - 2 * q + 1 = 3 - 2 * q by ring]
      refine ⟨hval ε, ?_⟩
      have ht : Tendsto (fun δ : ℝ => (1 - δ ^ (3 - 2 * q)) / (3 - 2 * q))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (3 - 2 * q))) := by
        have h0 : Tendsto (fun δ : ℝ => δ ^ (3 - 2 * q)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have hc := Real.continuous_rpow_const hp.le
          simpa [Real.zero_rpow hp.ne'] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).div_const (3 - 2 * q)
      refine ht.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with δ ⟨hδ0, hδ1⟩
      exact (hval δ hδ0 hδ1.le).symm
    · refine ⟨?_, ?_⟩
      · intro hε hε1
        have h1 : (∫ r in ε..1, r ^ (-(1 : ℝ))) = ∫ r in ε..1, r⁻¹ :=
          intervalIntegral.integral_congr fun r _ => Real.rpow_neg_one r
        rw [h1, integral_inv_of_pos hε (by norm_num : (0 : ℝ) < 1), one_div, Real.log_inv]
      · have htop : Tendsto (fun δ : ℝ => -Real.log δ) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
          Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
        refine htop.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with δ ⟨hδ0, hδ1⟩
        have h1 : (∫ r in δ..1, r ^ (-(1 : ℝ))) = ∫ r in δ..1, r⁻¹ :=
          intervalIntegral.integral_congr fun r _ => Real.rpow_neg_one r
        rw [h1, integral_inv_of_pos hδ0 (by norm_num : (0 : ℝ) < 1), one_div, Real.log_inv]
    · intro hq
      have hα : 2 - 2 * q ≠ -1 := by linarith
      have hp : 0 < 2 * q - 3 := by linarith
      have hval : ∀ L : ℝ, 1 ≤ L → ∫ r in (1 : ℝ)..L, r ^ (2 - 2 * q) = (1 - L ^ (3 - 2 * q)) / (2 * q - 3) := by
        intro L hL
        rw [hint_rpow (2 - 2 * q) 1 L hα (by norm_num) hL, Real.one_rpow,
          show 2 - 2 * q + 1 = -(2 * q - 3) by ring, show 3 - 2 * q = -(2 * q - 3) by ring]
        field_simp [hp.ne']; ring
      refine ⟨hval R, ?_⟩
      have ht : Tendsto (fun L : ℝ => (1 - L ^ (3 - 2 * q)) / (2 * q - 3)) atTop (nhds (1 / (2 * q - 3))) := by
        have h0 : Tendsto (fun L : ℝ => L ^ (3 - 2 * q)) atTop (nhds 0) :=
          tendsto_rpow_neg_atTop hp |>.congr fun L => by congr 1; ring
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).div_const (2 * q - 3)
      refine ht.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
      exact (hval L hL).symm
  · -- (3) Exact 3D ABC Beltrami Navier-Stokes flow
    intro A B C ν t x
    have hdiv : ∑ j : Fin 3, pDeriv3 j (fun y => abcU A B C ν t y j) x = 0 := by
      rw [Fin.sum_univ_three, pDeriv3_abcU, pDeriv3_abcU, pDeriv3_abcU]; simp
    have hcurl : ![pDeriv3 1 (fun y => abcU A B C ν t y 2) x - pDeriv3 2 (fun y => abcU A B C ν t y 1) x,
        pDeriv3 2 (fun y => abcU A B C ν t y 0) x - pDeriv3 0 (fun y => abcU A B C ν t y 2) x,
        pDeriv3 0 (fun y => abcU A B C ν t y 1) x - pDeriv3 1 (fun y => abcU A B C ν t y 0) x] =
        abcU A B C ν t x := by
      ext j; fin_cases j
      · change pDeriv3 1 (fun y => abcU A B C ν t y 2) x - pDeriv3 2 (fun y => abcU A B C ν t y 1) x = abcU A B C ν t x 0
        rw [pDeriv3_abcU, pDeriv3_abcU]; simp [abcU]; ring
      · change pDeriv3 2 (fun y => abcU A B C ν t y 0) x - pDeriv3 0 (fun y => abcU A B C ν t y 2) x = abcU A B C ν t x 1
        rw [pDeriv3_abcU, pDeriv3_abcU]; simp [abcU]; ring
      · change pDeriv3 0 (fun y => abcU A B C ν t y 1) x - pDeriv3 1 (fun y => abcU A B C ν t y 0) x = abcU A B C ν t x 2
        rw [pDeriv3_abcU, pDeriv3_abcU]; simp [abcU]; ring
    have hdt : ∀ j : Fin 3, deriv (fun s => abcU A B C ν s x j) t = -ν * abcU A B C ν t x j := by
      intro j
      have he : HasDerivAt (fun s : ℝ => Real.exp (-ν * s)) (-ν * Real.exp (-ν * t)) t :=
        (((hasDerivAt_id' t).const_mul (-ν)).exp).congr_deriv (by ring)
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, abcU,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      · exact (he.mul_const _).deriv.trans (by ring)
      · exact (he.mul_const _).deriv.trans (by ring)
      · exact (he.mul_const _).deriv.trans (by ring)
    have hlap : ∀ j : Fin 3, ∑ i : Fin 3, pDeriv3 i (pDeriv3 i (fun y => abcU A B C ν t y j)) x =
        -abcU A B C ν t x j := by
      intro j
      have heq : ∀ i : Fin 3, pDeriv3 i (fun y => abcU A B C ν t y j) = fun y =>
          Real.exp (-ν * t) *
            (match j, i with
            | 0, 1 => -C * Real.sin (y 1)
            | 0, 2 => A * Real.cos (y 2)
            | 1, 0 => B * Real.cos (y 0)
            | 1, 2 => -A * Real.sin (y 2)
            | 2, 0 => -B * Real.sin (y 0)
            | 2, 1 => C * Real.cos (y 1)
            | _, _ => 0) := fun i => funext fun y => pDeriv3_abcU A B C ν t y i j
      rw [Fin.sum_univ_three]
      simp_rw [heq]
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, pDeriv3, abcU,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Function.update_self]
      · rw [deriv_const,
          (((Real.hasDerivAt_sin (x 1)).const_mul (-C)).const_mul _).deriv,
          (((Real.hasDerivAt_cos (x 2)).const_mul A).const_mul _).deriv]; ring
      · rw [(((Real.hasDerivAt_cos (x 0)).const_mul B).const_mul _).deriv,
          deriv_const,
          (((Real.hasDerivAt_sin (x 2)).const_mul (-A)).const_mul _).deriv]; ring
      · rw [(((Real.hasDerivAt_sin (x 0)).const_mul (-B)).const_mul _).deriv,
          (((Real.hasDerivAt_cos (x 1)).const_mul C).const_mul _).deriv,
          deriv_const]; ring
    have hgradP : ∀ j : Fin 3, pDeriv3 j (abcP A B C ν t) x =
        -∑ k : Fin 3, abcU A B C ν t x k * pDeriv3 j (fun y => abcU A B C ν t y k) x := by
      intro j
      have hd : HasDerivAt (fun s : ℝ => normSq3 (abcU A B C ν t (Function.update x j s)))
          (2 * ∑ k : Fin 3, abcU A B C ν t x k * pDeriv3 j (fun y => abcU A B C ν t y k) x) (x j) := by
        have hcomp : ∀ k : Fin 3, HasDerivAt (fun s : ℝ => abcU A B C ν t (Function.update x j s) k)
            (pDeriv3 j (fun y => abcU A B C ν t y k) x) (x j) := by
          intro k
          have hfn : (fun s : ℝ => abcU A B C ν t (Function.update x j s) k) =
              fun s => Real.exp (-ν * t) *
                (match k with
                | 0 => A * Real.sin (Function.update x j s 2) + C * Real.cos (Function.update x j s 1)
                | 1 => B * Real.sin (Function.update x j s 0) + A * Real.cos (Function.update x j s 2)
                | 2 => C * Real.sin (Function.update x j s 1) + B * Real.cos (Function.update x j s 0)) := by
            ext s; fin_cases k <;> simp [abcU]
          rw [hfn, pDeriv3_abcU]
          fin_cases k <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
            Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
            Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
            Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
            Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
            Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
          · simpa using hasDerivAt_const (x 0) _
          · exact (((Real.hasDerivAt_cos (x 1)).const_mul C).const_add (A * Real.sin (x 2)) |>.const_mul _).congr_deriv (by ring)
          · exact (((Real.hasDerivAt_sin (x 2)).const_mul A).add_const (C * Real.cos (x 1)) |>.const_mul _).congr_deriv (by ring)
          · exact (((Real.hasDerivAt_sin (x 0)).const_mul B).add_const (A * Real.cos (x 2)) |>.const_mul _).congr_deriv (by ring)
          · simpa using hasDerivAt_const (x 1) _
          · exact (((Real.hasDerivAt_cos (x 2)).const_mul A).const_add (B * Real.sin (x 0)) |>.const_mul _).congr_deriv (by ring)
          · exact (((Real.hasDerivAt_cos (x 0)).const_mul B).const_add (C * Real.sin (x 1)) |>.const_mul _).congr_deriv (by ring)
          · exact (((Real.hasDerivAt_sin (x 1)).const_mul C).add_const (B * Real.cos (x 0)) |>.const_mul _).congr_deriv (by ring)
          · simpa using hasDerivAt_const (x 2) _
        have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => (hcomp k).mul (hcomp k)
        exact hsum.congr_deriv (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [Function.update_eq_self]; ring)
      rw [pDeriv3]
      change deriv (fun s => -(1 / 2 : ℝ) * normSq3 (abcU A B C ν t (Function.update x j s))) (x j) = _
      rw [(hd.const_mul (-(1 / 2 : ℝ))).deriv]; ring
    refine ⟨hdiv, hcurl, ?_, ?_⟩
    · intro j
      rw [hdt j, hlap j, hgradP j, Fin.sum_univ_three, Fin.sum_univ_three]
      simp_rw [pDeriv3_abcU]
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, abcU,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
    · simp only [normSq3, dot3, Fin.sum_univ_three, abcU,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hs0 := Real.sin_sq_add_cos_sq (x 0)
      have hs1 := Real.sin_sq_add_cos_sq (x 1)
      have hs2 := Real.sin_sq_add_cos_sq (x 2)
      have hexp : Real.exp (-ν * t) * Real.exp (-ν * t) = Real.exp (-2 * ν * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have h0 : (A * Real.sin (x 2) + C * Real.cos (x 1)) ^ 2 ≤ 2 * (A ^ 2 + C ^ 2) := by
        have hsz : Real.sin (x 2) ^ 2 ≤ 1 := by nlinarith [hs2, sq_nonneg (Real.cos (x 2))]
        have hcy : Real.cos (x 1) ^ 2 ≤ 1 := by nlinarith [hs1, sq_nonneg (Real.sin (x 1))]
        nlinarith [sq_nonneg (A * Real.sin (x 2) - C * Real.cos (x 1)), sq_nonneg A, sq_nonneg C]
      have h1 : (B * Real.sin (x 0) + A * Real.cos (x 2)) ^ 2 ≤ 2 * (B ^ 2 + A ^ 2) := by
        have hsx : Real.sin (x 0) ^ 2 ≤ 1 := by nlinarith [hs0, sq_nonneg (Real.cos (x 0))]
        have hcz : Real.cos (x 2) ^ 2 ≤ 1 := by nlinarith [hs2, sq_nonneg (Real.sin (x 2))]
        nlinarith [sq_nonneg (B * Real.sin (x 0) - A * Real.cos (x 2)), sq_nonneg B, sq_nonneg A]
      have h2 : (C * Real.sin (x 1) + B * Real.cos (x 0)) ^ 2 ≤ 2 * (C ^ 2 + B ^ 2) := by
        have hsy : Real.sin (x 1) ^ 2 ≤ 1 := by nlinarith [hs1, sq_nonneg (Real.cos (x 1))]
        have hcx : Real.cos (x 0) ^ 2 ≤ 1 := by nlinarith [hs0, sq_nonneg (Real.sin (x 0))]
        nlinarith [sq_nonneg (C * Real.sin (x 1) - B * Real.cos (x 0)), sq_nonneg C, sq_nonneg B]
      have htot : Real.exp (-ν * t) * (A * Real.sin (x 2) + C * Real.cos (x 1)) * (Real.exp (-ν * t) * (A * Real.sin (x 2) + C * Real.cos (x 1))) +
          Real.exp (-ν * t) * (B * Real.sin (x 0) + A * Real.cos (x 2)) * (Real.exp (-ν * t) * (B * Real.sin (x 0) + A * Real.cos (x 2))) +
          Real.exp (-ν * t) * (C * Real.sin (x 1) + B * Real.cos (x 0)) * (Real.exp (-ν * t) * (C * Real.sin (x 1) + B * Real.cos (x 0))) =
          Real.exp (-2 * ν * t) * ((A * Real.sin (x 2) + C * Real.cos (x 1)) ^ 2 + (B * Real.sin (x 0) + A * Real.cos (x 2)) ^ 2 + (C * Real.sin (x 1) + B * Real.cos (x 0)) ^ 2) := by
        linear_combination ((A * Real.sin (x 2) + C * Real.cos (x 1)) ^ 2 + (B * Real.sin (x 0) + A * Real.cos (x 2)) ^ 2 + (C * Real.sin (x 1) + B * Real.cos (x 0)) ^ 2) * hexp
      rw [htot]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  · -- (4) Curl of a C^2 gradient vanishes
    intro p x hp
    exact ⟨pDeriv3_comm hp 1 2 x, pDeriv3_comm hp 2 0 x, pDeriv3_comm hp 0 1 x⟩
