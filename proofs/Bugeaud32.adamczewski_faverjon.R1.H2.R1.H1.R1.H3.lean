import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy, original proof in PR #345683 (Apache-2.0).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bc6918559adca2400bb94beb6d0c2e0ce6bd43b0/proofs/Bugeaud32.adamczewski_faverjon.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.lean
-- Adapted to H3 of the earlier separated-variables split. The import, namespace
-- and target have changed. The independent-variable argument is the author's.
-- Background: B. Adamczewski and C. Faverjon, arXiv:2012.08283.

/-!
Separated variables. Step 1: a bounded natural power series that is transcendental over the
rational polynomials is transcendental over the real polynomials, because the coefficients of
`z ^ k * F ^ l` are natural numbers and a rational linear functional on the reals sends a real
relation to a rational relation. Step 2: release one pair of variables at a time.
-/

open Filter Topology

namespace OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H3

/-- The power series of a polynomial expression in `z` and `F z`. -/
noncomputable def ser (a : ℕ → ℕ) (R : MvPolynomial (Fin 2) ℝ) : PowerSeries ℝ :=
  MvPolynomial.aeval ![PowerSeries.X, PowerSeries.mk fun n => (a n : ℝ)] R

/-- `g` is the absolutely convergent sum of the series `f` at `z`. -/
def Sums (f : PowerSeries ℝ) (z g : ℝ) : Prop :=
  (Summable fun n => ‖PowerSeries.coeff n f * z ^ n‖) ∧
    ∑' n, PowerSeries.coeff n f * z ^ n = g

lemma Sums.add {f g : PowerSeries ℝ} {z u v : ℝ} (hf : Sums f z u) (hg : Sums g z v) :
    Sums (f + g) z (u + v) := by
  have he : (fun n => PowerSeries.coeff n (f + g) * z ^ n) =
      fun n => PowerSeries.coeff n f * z ^ n + PowerSeries.coeff n g * z ^ n := by
    funext n
    rw [map_add, add_mul]
  refine ⟨?_, ?_⟩
  · have h : Summable fun n => PowerSeries.coeff n (f + g) * z ^ n := by
      rw [he]
      exact hf.1.of_norm.add hg.1.of_norm
    exact h.norm
  · rw [he, hf.1.of_norm.tsum_add hg.1.of_norm, hf.2, hg.2]

lemma Sums.mul {f g : PowerSeries ℝ} {z u v : ℝ} (hf : Sums f z u) (hg : Sums g z v) :
    Sums (f * g) z (u * v) := by
  have he : (fun n => PowerSeries.coeff n (f * g) * z ^ n) =
      fun n => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
        (PowerSeries.coeff kl.1 f * z ^ kl.1) * (PowerSeries.coeff kl.2 g * z ^ kl.2) := by
    funext n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hkl, pow_add]
    ring
  refine ⟨?_, ?_⟩
  · have h := summable_norm_sum_mul_antidiagonal_of_summable_norm hf.1 hg.1
    exact (summable_congr fun n => congrArg norm (congrFun he n)).2 h
  · rw [he, ← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf.1 hg.1, hf.2, hg.2]

lemma sums_C (r z : ℝ) : Sums (PowerSeries.C r) z r := by
  have hz : ∀ n, n ≠ 0 → PowerSeries.coeff n (PowerSeries.C r) * z ^ n = 0 := by
    intro n hn
    rw [PowerSeries.coeff_C, if_neg hn, zero_mul]
  refine ⟨?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    rw [hz n (by simpa using hn), norm_zero]
  · rw [tsum_eq_single 0 hz]
    simp

lemma sums_X (z : ℝ) : Sums PowerSeries.X z z := by
  have hz : ∀ n, n ≠ 1 → PowerSeries.coeff n (PowerSeries.X : PowerSeries ℝ) * z ^ n = 0 := by
    intro n hn
    rw [PowerSeries.coeff_X, if_neg hn, zero_mul]
  refine ⟨?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := {1}) fun n hn => ?_
    rw [hz n (by simpa using hn), norm_zero]
  · rw [tsum_eq_single 1 hz]
    simp

lemma sums_mk (a : ℕ → ℕ) (B : ℕ) (hB : ∀ n, a n ≤ B) (z : ℝ) (hz : |z| < 1) :
    Sums (PowerSeries.mk fun n => (a n : ℝ)) z (∑' n : ℕ, (a n : ℝ) * z ^ n) := by
  refine ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one (abs_nonneg z) hz).mul_left (B : ℝ))
    rw [PowerSeries.coeff_mk, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB n) (pow_nonneg (abs_nonneg z) n)
  · simp only [PowerSeries.coeff_mk]

lemma sums_ser (a : ℕ → ℕ) (B : ℕ) (hB : ∀ n, a n ≤ B) (z : ℝ) (hz : |z| < 1)
    (R : MvPolynomial (Fin 2) ℝ) :
    Sums (ser a R) z (MvPolynomial.eval ![z, ∑' n : ℕ, (a n : ℝ) * z ^ n] R) := by
  induction R using MvPolynomial.induction_on with
  | C r =>
    have h : ser a (MvPolynomial.C r) = PowerSeries.C r := by
      unfold ser
      rw [MvPolynomial.aeval_C]
      rfl
    rw [h, MvPolynomial.eval_C]
    exact sums_C r z
  | add p q hp hq =>
    have h : ser a (p + q) = ser a p + ser a q := map_add _ _ _
    rw [h, map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have h : ser a (p * MvPolynomial.X i) = ser a p * ser a (MvPolynomial.X i) := map_mul _ _ _
    rw [h, map_mul]
    refine hp.mul ?_
    unfold ser
    rw [MvPolynomial.aeval_X, MvPolynomial.eval_X]
    fin_cases i
    · exact sums_X z
    · exact sums_mk a B hB z hz

/-- A series that sums to zero on the unit interval is zero. -/
lemma eq_zero_of_sums (f : PowerSeries ℝ) (h : ∀ z : ℝ, |z| < 1 → Sums f z 0) : f = 0 := by
  have hp : HasFPowerSeriesAt (0 : ℝ → ℝ)
      (FormalMultilinearSeries.ofScalars ℝ fun n => PowerSeries.coeff n f) 0 := by
    rw [hasFPowerSeriesAt_iff]
    have hn : ∀ᶠ z : ℝ in 𝓝 0, |z| < 1 :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds (by simp)
    filter_upwards [hn] with z hz
    have hs := (h z hz).1.of_norm.hasSum
    rw [(h z hz).2] at hs
    simpa only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm, Pi.zero_apply]
      using hs
  ext n
  have h0 : (FormalMultilinearSeries.ofScalars ℝ fun n => PowerSeries.coeff n f).coeff n = 0 := by
    rw [hp.eq_zero]
    rfl
  rw [FormalMultilinearSeries.coeff_ofScalars] at h0
  rw [h0, map_zero]

/-- Coefficients of the monomials `z ^ k * F ^ l`: natural numbers. -/
noncomputable def co (a : ℕ → ℕ) (n : ℕ) (m : Fin 2 →₀ ℕ) : ℕ :=
  PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℕ) ^ m 0 * PowerSeries.mk a ^ m 1)

lemma coeff_ser (a : ℕ → ℕ) (R : MvPolynomial (Fin 2) ℝ) (n : ℕ) :
    PowerSeries.coeff n (ser a R) = ∑ m ∈ R.support, R.coeff m * (co a n m : ℝ) := by
  have hmk : (PowerSeries.mk fun n => (a n : ℝ)) =
      PowerSeries.map (Nat.castRingHom ℝ) (PowerSeries.mk a) := by
    ext n
    simp
  unfold ser
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hc : (algebraMap ℝ (PowerSeries ℝ)) (R.coeff m) = PowerSeries.C (R.coeff m) := rfl
  rw [hc, PowerSeries.coeff_C_mul, Fin.prod_univ_two]
  congr 1
  have he : (![PowerSeries.X, PowerSeries.mk fun n => (a n : ℝ)] 0 : PowerSeries ℝ) ^ m 0 *
      (![PowerSeries.X, PowerSeries.mk fun n => (a n : ℝ)] 1 : PowerSeries ℝ) ^ m 1 =
      PowerSeries.map (Nat.castRingHom ℝ)
        ((PowerSeries.X : PowerSeries ℕ) ^ m 0 * PowerSeries.mk a ^ m 1) := by
    rw [map_mul, map_pow, map_pow, PowerSeries.map_X, ← hmk]
    rfl
  rw [he, PowerSeries.coeff_map]
  rfl

/-- Descent of the relation from real to rational coefficients. -/
lemma real_transcendental (a : ℕ → ℕ) (B : ℕ) (hB : ∀ n, a n ≤ B)
    (h : ∀ R : MvPolynomial (Fin 2) ℚ,
      (∀ z : ℝ, |z| < 1 →
        MvPolynomial.aeval ![z, ∑' n : ℕ, (a n : ℝ) * z ^ n] R = 0) → R = 0)
    (R : MvPolynomial (Fin 2) ℝ)
    (hR : ∀ z : ℝ, |z| < 1 →
      MvPolynomial.eval ![z, ∑' n : ℕ, (a n : ℝ) * z ^ n] R = 0) : R = 0 := by
  classical
  have hser : ser a R = 0 := by
    refine eq_zero_of_sums _ fun z hz => ?_
    have hs := sums_ser a B hB z hz R
    rwa [hR z hz] at hs
  ext m₀
  rw [MvPolynomial.coeff_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℚ (R.coeff m₀)).1 fun l => ?_
  let S : MvPolynomial (Fin 2) ℚ :=
    ∑ m ∈ R.support, MvPolynomial.monomial m (l (R.coeff m))
  have hSc : ∀ m, S.coeff m = l (R.coeff m) := by
    intro m
    simp only [S, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 hm, map_zero]
  have hS : S = 0 := by
    refine h S fun z hz => ?_
    have hS0 : ser a (MvPolynomial.map (algebraMap ℚ ℝ) S) = 0 := by
      ext n
      have hsub : (MvPolynomial.map (algebraMap ℚ ℝ) S).support ⊆ R.support := by
        intro m hm
        rw [MvPolynomial.mem_support_iff] at hm ⊢
        intro h0
        apply hm
        rw [MvPolynomial.coeff_map, hSc, h0, map_zero, map_zero]
      rw [coeff_ser, Finset.sum_subset hsub (fun m _ hm => by
        rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul])]
      have h1 : ∑ m ∈ R.support, R.coeff m * (co a n m : ℝ) = 0 := by
        rw [← coeff_ser, hser, map_zero]
      have h2 : ∑ m ∈ R.support, l (R.coeff m) * (co a n m : ℚ) = 0 := by
        have h3 := congrArg l h1
        rw [map_sum, map_zero] at h3
        rw [← h3]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_comm (R.coeff m), ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, mul_comm]
      have h4 := congrArg (fun q : ℚ => (q : ℝ)) h2
      simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, Rat.cast_zero] at h4
      rw [map_zero, ← h4]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MvPolynomial.coeff_map, hSc]
      rfl
    have hs := sums_ser a B hB z hz (MvPolynomial.map (algebraMap ℚ ℝ) S)
    rw [hS0] at hs
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map, ← hs.2]
    simp
  rw [← hSc, hS, MvPolynomial.coeff_zero]

/-- Release of one pair of variables at a time. -/
lemma separated {ι : Type} [Fintype ι] (F : ι → ℝ → ℝ)
    (h : ∀ i, ∀ R : MvPolynomial (Fin 2) ℝ,
      (∀ z : ℝ, |z| < 1 → MvPolynomial.eval ![z, F i z] R = 0) → R = 0)
    (Q : MvPolynomial (ι ⊕ ι) ℝ)
    (hQ : ∀ z : ι → ℝ, (∀ i, |z i| < 1) →
      MvPolynomial.eval (Sum.elim z (fun i => F i (z i))) Q = 0) : Q = 0 := by
  classical
  have key : ∀ s : Finset ι, ∀ u v : ι → ℝ,
      (∀ i, i ∉ s → |u i| < 1 ∧ v i = F i (u i)) →
      MvPolynomial.eval (Sum.elim u v) Q = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro u v huv
      have hv : v = fun i => F i (u i) := funext fun i => (huv i (by simp)).2
      rw [hv]
      exact hQ u fun i => (huv i (by simp)).1
    | insert i s _ ih =>
      intro u v huv
      let g : ι ⊕ ι → MvPolynomial (Fin 2) ℝ := Sum.elim
        (fun j => if j = i then MvPolynomial.X 0 else MvPolynomial.C (u j))
        (fun j => if j = i then MvPolynomial.X 1 else MvPolynomial.C (v j))
      have hg : ∀ x y : ℝ, MvPolynomial.eval ![x, y] (MvPolynomial.bind₁ g Q) =
          MvPolynomial.eval (Sum.elim (Function.update u i x) (Function.update v i y)) Q := by
        intro x y
        have h1 : (fun w => MvPolynomial.eval ![x, y] (g w)) =
            Sum.elim (Function.update u i x) (Function.update v i y) := by
          funext w
          rcases w with j | j
          · by_cases hj : j = i
            · subst hj
              simp [g]
            · simp [g, hj]
          · by_cases hj : j = i
            · subst hj
              simp [g]
            · simp [g, hj]
        rw [← h1]
        change MvPolynomial.eval₂Hom (RingHom.id ℝ) _ _ = _
        rw [MvPolynomial.eval₂Hom_bind₁]
        rfl
      have hzero : MvPolynomial.bind₁ g Q = 0 := by
        refine h i _ fun z hz => ?_
        rw [hg]
        refine ih _ _ fun j hj => ?_
        by_cases hji : j = i
        · subst hji
          simp [hz]
        · rw [Function.update_of_ne hji, Function.update_of_ne hji]
          exact huv j (by simp [hji, hj])
      have h2 := hg (u i) (v i)
      rw [hzero, map_zero, Function.update_eq_self, Function.update_eq_self] at h2
      exact h2.symm
  refine MvPolynomial.funext fun w => ?_
  rw [map_zero, ← Sum.elim_comp_inl_inr w]
  exact key Finset.univ _ _ fun i hi => absurd (Finset.mem_univ i) hi

end OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H3

open OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H3 in
theorem OMA.solution : OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1.H3 := by
  intro ι _ a F hbdd hF Q hQ
  have h0 : MvPolynomial.map (algebraMap ℚ ℝ) Q = 0 := by
    refine separated F (fun i => ?_) _ fun z hz => ?_
    · obtain ⟨B, hB⟩ := hbdd i
      exact real_transcendental (a i) B hB (hF i)
    · have h := hQ z hz
      rwa [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map] at h
  exact MvPolynomial.map_injective _ (algebraMap ℚ ℝ).injective (h0.trans (map_zero _).symm)
