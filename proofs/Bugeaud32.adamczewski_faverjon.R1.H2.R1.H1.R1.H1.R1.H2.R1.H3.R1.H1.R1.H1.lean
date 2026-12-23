import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1

open Polynomial Set
open scoped ENNReal

private noncomputable def series (a : ℕ → ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (a n : ℂ) * z ^ n

private lemma series_real (a : ℕ → ℕ) (x : ℝ) :
    series a x = ((∑' n : ℕ, (a n : ℝ) * x ^ n : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  simp [series]

private lemma series_analytic (a : ℕ → ℕ) (B : ℕ) (hB : ∀ n, a n ≤ B)
    (z : ℂ) (hz : ‖z‖ < 1) : AnalyticAt ℂ (series a) z := by
  let c : ℕ → ℂ := fun n => a n
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hr : 1 ≤ p.radius := by
    simpa using p.le_radius_of_bound (r := 1) B (fun n => by
      simp only [p, FormalMultilinearSeries.ofScalars_norm, c, Complex.norm_natCast,
        NNReal.coe_one, one_pow, mul_one]
      exact_mod_cast hB n)
  have hmem : z ∈ Metric.eball 0 p.radius := by
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_of_lt_of_le ?_ hr
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hz
  have h := (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hr)).analyticAt_of_mem hmem
  change AnalyticAt ℂ (FormalMultilinearSeries.ofScalarsSum c) z at h
  rw [FormalMultilinearSeries.ofScalarsSum_eq_tsum] at h
  simp only [smul_eq_mul] at h
  exact h

private lemma disk_identity (g : ℂ → ℂ)
    (ha : ∀ z, ‖z‖ < 1 → AnalyticAt ℂ g z)
    (h : ∀ x : ℝ, 0 < x → x < 1 → g x = 0) :
    ∀ z, ‖z‖ < 1 → g z = 0 := by
  let D := Metric.ball (0 : ℂ) 1
  have hg : AnalyticOnNhd ℂ g D := by
    intro z hz
    exact ha z (by simpa [D, Metric.mem_ball, dist_zero_right] using hz)
  have hz0 : (0 : ℂ) ∈ D := Metric.mem_ball_self zero_lt_one
  have hc : (0 : ℂ) ∈ closure ({z | g z = (fun _ : ℂ => 0) z} \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let x : ℝ := min ε 1 / 2
    have hx : 0 < x := div_pos (lt_min hε zero_lt_one) (by norm_num)
    have hxe : x < ε := by
      have := min_le_left ε (1 : ℝ)
      dsimp [x]
      linarith
    have hx1 : x < 1 := by
      have := min_le_right ε (1 : ℝ)
      dsimp [x]
      linarith
    refine ⟨(x : ℂ), ⟨h x hx hx1, ?_⟩, ?_⟩
    · simpa using hx.ne'
    · simpa [dist_comm, dist_zero_right, Complex.norm_real, abs_of_pos hx] using hxe
  intro z hz
  exact hg.eqOn_of_preconnected_of_mem_closure analyticOnNhd_const
    (convex_ball (0 : ℂ) 1).isPreconnected hz0 hc
    (by simpa [D, Metric.mem_ball, dist_zero_right] using hz)

private lemma eval_analytic (P : ℚ[X]) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => aeval w P) z := by
  simp only [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  exact Finset.analyticAt_fun_sum _ fun i _ => by fun_prop

private lemma relation_analytic {ι : Type} [Fintype ι] (a : ℕ → ℕ)
    (B : ℕ) (hB : ∀ n, a n ≤ B) (P : ι → ℚ[X]) (e : ι → ℕ)
    (he : ∀ i, e i ≠ 0) (z : ℂ) (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (fun w : ℂ => ∑ i, aeval w (P i) * series a (w ^ e i)) z := by
  refine Finset.analyticAt_fun_sum _ fun i _ => (eval_analytic (P i) z).fun_mul ?_
  apply AnalyticAt.fun_comp
  · exact series_analytic a B hB _ (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (he i))
  · fun_prop

private lemma relation_real {ι : Type} [Fintype ι] (a : ℕ → ℕ)
    (P : ι → ℚ[X]) (e : ι → ℕ) (x : ℝ) :
    (∑ i, aeval (x : ℂ) (P i) * series a ((x : ℂ) ^ e i)) =
      ((∑ i, aeval x (P i) * (∑' n : ℕ, (a n : ℝ) * (x ^ e i) ^ n) : ℝ) : ℂ) := by
  let f : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have hf (p : ℚ[X]) : aeval (x : ℂ) p = ((aeval x p : ℝ) : ℂ) :=
    aeval_algHom_apply f x p
  simp only [hf, ← Complex.ofReal_pow, series_real, ← Complex.ofReal_mul, Complex.ofReal_sum]

-- Collect the exponents in a single residue class and divide out the common power.
private noncomputable def sectionPoly (q : ℕ) (r : Fin q) (P : ℚ[X]) : ℚ[X] :=
  ∑ k ∈ P.support, if k % q = r.val then monomial (k / q) (P.coeff k) else 0

private lemma section_reconstruction (q : ℕ) (hq : 0 < q) (P : ℚ[X]) :
    (∑ r : Fin q, X ^ r.val * expand ℚ q (sectionPoly q r P)) = P := by
  classical
  unfold sectionPoly
  simp only [map_sum, Finset.mul_sum, apply_ite (expand ℚ q), map_zero, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  conv_rhs => rw [← P.sum_monomial_eq, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  let r : Fin q := ⟨k % q, Nat.mod_lt _ hq⟩
  rw [Finset.sum_eq_single r]
  · simp only [r, if_true, expand_monomial, ← monomial_one_right_eq_X_pow, monomial_mul_monomial, one_mul]
    rw [Nat.mul_comm (k / q) q, Nat.add_comm (k % q), Nat.div_add_mod]
  · intro j _ hj
    have hn : k % q ≠ j.val := fun h => hj (Fin.ext h.symm)
    rw [if_neg hn]
  · simp

private lemma section_eval (q : ℕ) (hq : 0 < q) (P : ℚ[X]) (z : ℂ) :
    aeval z P = ∑ r : Fin q, z ^ r.val * aeval (z ^ q) (sectionPoly q r P) := by
  have h := congrArg (aeval z : ℚ[X] →ₐ[ℚ] ℂ) (section_reconstruction q hq P)
  simpa only [map_sum, map_mul, map_pow, aeval_X, expand_eq_comp_X_pow, aeval_comp] using h.symm

-- A polynomial of degree below q vanishes if it is zero at every root of X^q - C y.
private lemma polynomial_fiber_zero (q : ℕ) (hq : 0 < q) (y : ℂ) (hy : y ≠ 0)
    (b : Fin q → ℂ) (h : ∀ z : ℂ, z ^ q = y → ∑ r : Fin q, z ^ r.val * b r = 0) :
    ∀ r, b r = 0 := by
  classical
  let U : ℂ[X] := X ^ q - C y
  let V : ℂ[X] := ∑ r : Fin q, monomial r.val (b r)
  have hn : U ≠ 0 := X_pow_sub_C_ne_zero hq y
  have hs : U.roots.Nodup := nodup_roots (separable_X_pow_sub_C (n := q) y (by exact_mod_cast hq.ne') hy)
  have hcard : U.roots.toFinset.card = q := by
    rw [Multiset.toFinset_card_of_nodup hs, IsAlgClosed.card_roots_eq_natDegree, natDegree_X_pow_sub_C]
  have hv : V.natDegree < q := by
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun i _ => ?_) (show q - 1 < q by omega)
    exact (natDegree_monomial_le _).trans (by have := i.isLt; omega)
  have hzero : V = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero V
      (f := fun z : U.roots.toFinset => (z : ℂ)) Subtype.val_injective
    · intro z
      have hz := (mem_roots hn).mp (Multiset.mem_toFinset.mp z.property)
      have hz' : (z : ℂ) ^ q = y := by simpa [U, IsRoot, sub_eq_zero] using hz
      simpa [V, eval_finsetSum, eval_monomial, mul_comm] using h z hz'
    · simpa [hcard] using hv
  intro r
  have hc := congrArg (fun p : ℂ[X] => p.coeff r.val) hzero
  rw [show V.coeff r.val = b r by
    rw [show V = ∑ i : Fin q, monomial i.val (b i) from rfl, finsetSum_coeff,
      Finset.sum_eq_single r]
    · simp
    · intro j _ hj
      rw [coeff_monomial, if_neg (show j.val ≠ r.val from fun h => hj (Fin.ext h))]
    · simp] at hc
  simpa using hc

private lemma shift_relation {ι : Type} [Fintype ι] (q : ℕ) (hq : 0 < q)
    (a : ℕ → ℕ) (B : ℕ) (hB : ∀ n, a n ≤ B)
    (P : ι → ℚ[X]) (e : ι → ℕ) (he : ∀ i, e i ≠ 0)
    (hp : ∃ i, P i ≠ 0)
    (h : ∀ x : ℝ, |x| < 1 →
      ∑ i, aeval x (P i) * (∑' n : ℕ, (a n : ℝ) * (x ^ (q * e i)) ^ n) = 0) :
    ∃ Q : ι → ℚ[X], (∃ i, Q i ≠ 0) ∧ ∀ x : ℝ, |x| < 1 →
      ∑ i, aeval x (Q i) * (∑' n : ℕ, (a n : ℝ) * (x ^ e i) ^ n) = 0 := by
  have hc := disk_identity _
    (relation_analytic a B hB P (fun i => q * e i) (fun i => mul_ne_zero hq.ne' (he i)))
    (fun x hx hx1 => by rw [relation_real, h x (by rwa [abs_of_pos hx]), Complex.ofReal_zero])
  obtain ⟨i, hi⟩ := hp
  have hr : ∃ r : Fin q, sectionPoly q r (P i) ≠ 0 := by
    by_contra! hn
    apply hi
    rw [← section_reconstruction q hq (P i)]
    simp [hn]
  obtain ⟨r, hr⟩ := hr
  let Q := fun r : Fin q => fun i => sectionPoly q r (P i)
  have hsections (y : ℂ) (hy : y ≠ 0) (hy1 : ‖y‖ < 1) :
      ∀ r : Fin q, ∑ i, aeval y (Q r i) * series a (y ^ e i) = 0 := by
    apply polynomial_fiber_zero q hq y hy
    intro z hz
    have hz1 : ‖z‖ < 1 := by
      by_contra! hn
      have hh : 1 ≤ ‖z‖ ^ q := one_le_pow₀ hn
      rw [← norm_pow, hz] at hh
      exact (not_le_of_gt hy1) hh
    have rel := hc z hz1
    simp only [show ∀ i, aeval z (P i) = _ from
      fun i => section_eval q hq (P i) z, pow_mul, hz, Finset.sum_mul, mul_assoc] at rel
    rw [Finset.sum_comm] at rel
    simpa only [Finset.mul_sum] using rel
  have hQ := disk_identity _ (relation_analytic a B hB (Q r) e he)
    (fun x hx hx1 => hsections x (by simpa using hx.ne')
      (by simpa [Complex.norm_real, abs_of_pos hx] using hx1) r)
  refine ⟨Q r, ⟨i, hr⟩, fun x hx => ?_⟩
  have hh := hQ (x : ℂ) (by simpa [Complex.norm_real] using hx)
  rw [relation_real] at hh
  exact_mod_cast hh

private lemma normalize (q : ℕ) (hq : 0 < q) (a : ℕ → ℕ) (B : ℕ) (hB : ∀ n, a n ≤ B)
    (m : ℕ) (P : Fin (m + 1) → ℚ[X]) (hp : ∃ i, P i ≠ 0)
    (h : ∀ x : ℝ, |x| < 1 →
      ∑ i, aeval x (P i) * (∑' n : ℕ, (a n : ℝ) * (x ^ (q ^ i.val)) ^ n) = 0) :
    ∃ (m : ℕ) (P : Fin (m + 1) → ℚ[X]), P 0 ≠ 0 ∧ ∀ x : ℝ, |x| < 1 →
      ∑ i, aeval x (P i) * (∑' n : ℕ, (a n : ℝ) * (x ^ (q ^ i.val)) ^ n) = 0 := by
  induction m with
  | zero =>
    obtain ⟨i, hi⟩ := hp
    have ei : i = 0 := Fin.ext (by have := i.isLt; omega)
    exact ⟨0, P, ei ▸ hi, h⟩
  | succ m ih =>
    by_cases h0 : P 0 = 0
    · have hs : ∃ i : Fin (m + 1), P i.succ ≠ 0 := by
        obtain ⟨i, hi⟩ := hp
        refine Fin.cases (fun hi => (hi h0).elim) (fun j hj => ⟨j, hj⟩) i hi
      obtain ⟨Q, hQ, heq⟩ := shift_relation q hq a B hB (fun i : Fin (m + 1) => P i.succ)
        (fun i => q ^ i.val) (fun _ => pow_ne_zero _ hq.ne') hs (fun x hx => by
          simpa only [Fin.sum_univ_succ, h0, map_zero, zero_mul, zero_add, Fin.val_succ, pow_succ']
            using h x hx)
      exact ih Q hQ heq
    · exact ⟨m + 1, P, h0, h⟩

end OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1
open OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro q α a F hq _ _ hbdd heq
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨m, P, hp, h⟩ := heq
  exact normalize q (by omega) a B hB m P hp h
