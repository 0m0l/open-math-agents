import OMAReductions.R_oeis_a309387_R2

namespace OMA_A309387_R2_H3

open OMA.S_oeis_a309387


lemma mono_prefix (p : ℕ) {m n : ℕ} (h : m ≤ n) :
    usedPrefix p m ⊆ usedPrefix p n := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih =>
    intro x hx
    rw [usedPrefix]
    exact Finset.mem_insert_of_mem (ih hx)

private lemma first_value (p : ℕ) :
    leastUnusedDivisor p 1 (usedPrefix p 0) = 1 := by
  have hS : (1 : ℕ) ∈ {d : ℕ | 0 < d ∧ d ∣ p * (1 : ℕ).choose 2 ∧ d ∉ (∅ : Finset ℕ)} := by
    refine ⟨by norm_num, ?_, by simp⟩
    rw [show (1 : ℕ).choose 2 = 0 by decide, Nat.mul_zero]
    exact one_dvd 0
  change sInf {d : ℕ | 0 < d ∧ d ∣ p * (1 : ℕ).choose 2 ∧ d ∉ (∅ : Finset ℕ)} = 1
  exact le_antisymm (Nat.sInf_le hS) (le_csInf ⟨1, hS⟩ fun _ hd => hd.1)

private lemma first_prefix (p : ℕ) : usedPrefix p 1 = {1} := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, usedPrefix]
  change insert (leastUnusedDivisor p 1 (usedPrefix p 0)) (usedPrefix p 0) = {1}
  rw [first_value]
  change insert (1 : ℕ) (∅ : Finset ℕ) = {1}
  rfl

private lemma mem_usedPrefix_of_all_lt_used (p n t : ℕ) (hn : 1 ≤ n) (ht : 0 < t)
    (hdvd : t ∣ p * n.choose 2)
    (hprev : ∀ d, 0 < d → d < t → d ∣ p * n.choose 2 → d ∈ usedPrefix p (n - 1)) :
    t ∈ usedPrefix p n := by
  by_cases seen : t ∈ usedPrefix p (n - 1)
  · exact mono_prefix p (by omega) seen
  · let S := {d : ℕ | 0 < d ∧ d ∣ p * n.choose 2 ∧ d ∉ usedPrefix p (n - 1)}
    have hMem : t ∈ S := ⟨ht, hdvd, seen⟩
    have hL : leastUnusedDivisor p n (usedPrefix p (n - 1)) = t := by
      change sInf S = t
      apply le_antisymm
      · exact Nat.sInf_le hMem
      · apply le_csInf ⟨t, hMem⟩
        rintro d ⟨hdpos, hddvd, hdnot⟩
        by_contra hle
        exact hdnot (hprev d hdpos (Nat.lt_of_not_le hle) hddvd)
    have hsuc : n = (n - 1) + 1 := by omega
    rw [hsuc, usedPrefix, show (n - 1) + 1 = n by omega, hL]
    exact Finset.mem_insert_self _ _

private lemma mem_usedPrefix_or_of_all_lt_used (p n t₁ t₂ : ℕ) (hn : 1 ≤ n)
    (ht₁ : 0 < t₁) (hlt : t₁ < t₂)
    (hdvd₁ : t₁ ∣ p * n.choose 2) (hdvd₂ : t₂ ∣ p * n.choose 2)
    (hprev : ∀ d, 0 < d → d < t₂ → d ≠ t₁ → d ∣ p * n.choose 2 → d ∈ usedPrefix p (n - 1)) :
    t₁ ∈ usedPrefix p n ∨ t₂ ∈ usedPrefix p n := by
  by_cases h1 : t₁ ∈ usedPrefix p (n - 1)
  · right
    refine mem_usedPrefix_of_all_lt_used p n t₂ hn (by omega) hdvd₂ ?_
    intro d hdpos hdlt hddvd
    by_cases hdeq : d = t₁
    · rwa [hdeq]
    · exact hprev d hdpos hdlt hdeq hddvd
  · left
    refine mem_usedPrefix_of_all_lt_used p n t₁ hn ht₁ hdvd₁ ?_
    intro d hdpos hdlt hddvd
    exact hprev d hdpos (by omega) (by omega) hddvd

private lemma p_mem_two (p : ℕ) (hp : p.Prime) : p ∈ usedPrefix p 2 := by
  have hc2 : (2 : ℕ).choose 2 = 1 := by decide
  refine mem_usedPrefix_of_all_lt_used p 2 p (by omega) hp.pos
    (by rw [hc2]; exact dvd_mul_right p 1) ?_
  intro d hdpos hdlt hddvd
  rw [hc2, mul_one] at hddvd
  rcases (Nat.dvd_prime hp).mp hddvd with rfl | rfl
  · rw [show 2 - 1 = 1 by rfl, first_prefix]
    exact Finset.mem_singleton_self 1
  · omega

private lemma all_half_covered (p : ℕ) :
    ∀ d : ℕ, 0 < d → d ∈ usedPrefix p (2 * d) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    have hchoose : (2 * d).choose 2 = d * (2 * d - 1) := by
      rw [Nat.choose_two_right, Nat.mul_assoc]
      exact Nat.mul_div_cancel_left (d * (2 * d - 1)) (by norm_num : 0 < 2)
    refine mem_usedPrefix_of_all_lt_used p (2 * d) d (by omega) hd ?_ ?_
    · rw [hchoose]
      exact ⟨p * (2 * d - 1), by ring⟩
    · intro e hepos helt _
      exact mono_prefix p (by omega) (ih e helt hepos)

private lemma odd_mem_add_one (p K : ℕ) (hp : Odd p) (hK : Odd K) :
    K ∈ usedPrefix p (K + 1) := by
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    have hKpos : 0 < K := hK.pos
    have hmod : K % 4 = 1 ∨ K % 4 = 3 := by
      obtain ⟨t, ht⟩ := hK
      omega
    rcases hmod with hmod | hmod
    · have hhalf : Odd ((K + 1) / 2) := ⟨(K - 1) / 4, by omega⟩
      have hchoose : (K + 1).choose 2 = K * ((K + 1) / 2) := by
        rw [Nat.choose_two_right, show K + 1 - 1 = K by omega, Nat.mul_comm (K + 1) K]
        exact Nat.mul_div_assoc K (by omega : 2 ∣ K + 1)
      have hoddprod : Odd (p * (K + 1).choose 2) := by
        rw [hchoose]
        exact Odd.mul hp (Odd.mul hK hhalf)
      refine mem_usedPrefix_of_all_lt_used p (K + 1) K (by omega) hKpos ?_ ?_
      · rw [hchoose]
        exact ⟨p * ((K + 1) / 2), by ring⟩
      · intro d _ hdlt hddvd
        have hdodd : Odd d := Odd.of_dvd_nat hoddprod hddvd
        have hmemd : d ∈ usedPrefix p (d + 1) := ih d hdlt hdodd
        obtain ⟨a, ha⟩ := hdodd
        obtain ⟨b, hb⟩ := hK
        exact mono_prefix p (by omega) hmemd
    · have hhalf : Odd ((K - 1) / 2) := ⟨(K - 3) / 4, by omega⟩
      have hchoose : K.choose 2 = K * ((K - 1) / 2) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_assoc K (by omega : 2 ∣ K - 1)
      have hoddprod : Odd (p * K.choose 2) := by
        rw [hchoose]
        exact Odd.mul hp (Odd.mul hK hhalf)
      have hmemK : K ∈ usedPrefix p K := by
        refine mem_usedPrefix_of_all_lt_used p K K (by omega) hKpos ?_ ?_
        · rw [hchoose]
          exact ⟨p * ((K - 1) / 2), by ring⟩
        · intro d _ hdlt hddvd
          have hdodd : Odd d := Odd.of_dvd_nat hoddprod hddvd
          have hmemd : d ∈ usedPrefix p (d + 1) := ih d hdlt hdodd
          obtain ⟨a, ha⟩ := hdodd
          obtain ⟨b, hb⟩ := hK
          exact mono_prefix p (by omega) hmemd
      exact mono_prefix p (by omega) hmemK

private lemma odd_three_mod_four_mem (p K : ℕ) (hp : Odd p) (hmod : K % 4 = 3) :
    K ∈ usedPrefix p K := by
  have hK : Odd K := ⟨K / 2, by omega⟩
  have hhalf : Odd ((K - 1) / 2) := ⟨(K - 3) / 4, by omega⟩
  have hchoose : K.choose 2 = K * ((K - 1) / 2) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_assoc K (by omega : 2 ∣ K - 1)
  have hoddprod : Odd (p * K.choose 2) := by
    rw [hchoose]
    exact Odd.mul hp (Odd.mul hK hhalf)
  refine mem_usedPrefix_of_all_lt_used p K K (by omega) hK.pos ?_ ?_
  · rw [hchoose]
    exact ⟨p * ((K - 1) / 2), by ring⟩
  · intro d _ hdlt hddvd
    have hdodd : Odd d := Odd.of_dvd_nat hoddprod hddvd
    have hmemd : d ∈ usedPrefix p (d + 1) := odd_mem_add_one p d hp hdodd
    obtain ⟨a, ha⟩ := hdodd
    exact mono_prefix p (by omega) hmemd

section PNTInAP

open MeasureTheory Filter Topology ArithmeticFunction

private noncomputable def psiAP (q : ℕ) (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a n

private noncomputable def thetaAP (q : ℕ) (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n : ℕ => n.Prime ∧ (n : ZMod q) = a), Real.log n

private noncomputable def S_ap (q : ℕ) (a : ZMod q) (t : ℝ) : ℝ :=
  Real.exp (-t) * psiAP q a (Real.exp t)

private noncomputable def H_ap (q : ℕ) [NeZero q] (a : ZMod q) (s : ℂ) : ℂ :=
  (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a (1 + s) - (q.totient : ℂ)⁻¹) / (1 + s)

private noncomputable def K (w : ℝ) : ℝ :=
  (Real.sinc w) ^ 2

/-! ### Basic properties of `psiAP`, `thetaAP`, `S_ap`, `H_ap` -/

private lemma psiAP_nonneg (q : ℕ) (a : ZMod q) (x : ℝ) : 0 ≤ psiAP q a x :=
  Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt.residueClass_nonneg a _

private lemma psiAP_mono (q : ℕ) (a : ZMod q) : Monotone (psiAP q a) := by
  intro x y hxy
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
    ArithmeticFunction.vonMangoldt.residueClass_nonneg a _)
  exact Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxy)

private lemma psiAP_le_psi (q : ℕ) (a : ZMod q) (x : ℝ) :
    psiAP q a x ≤ Chebyshev.psi x := by
  unfold psiAP Chebyshev.psi
  exact Finset.sum_le_sum fun n _ => ArithmeticFunction.vonMangoldt.residueClass_le a n

private lemma S_ap_nonneg (q : ℕ) (a : ZMod q) (t : ℝ) : 0 ≤ S_ap q a t :=
  mul_nonneg (Real.exp_nonneg _) (psiAP_nonneg q a _)

private lemma S_ap_le (q : ℕ) (a : ZMod q) (t : ℝ) : S_ap q a t ≤ Real.log 4 + 4 := by
  unfold S_ap
  have h1 : psiAP q a (Real.exp t) ≤ (Real.log 4 + 4) * Real.exp t :=
    (psiAP_le_psi q a (Real.exp t)).trans (Chebyshev.psi_le_const_mul_self (Real.exp_nonneg t))
  calc
    Real.exp (-t) * psiAP q a (Real.exp t)
        ≤ Real.exp (-t) * ((Real.log 4 + 4) * Real.exp t) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
    _ = (Real.log 4 + 4) * (Real.exp (-t) * Real.exp t) := by ring
    _ = Real.log 4 + 4 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private lemma measurable_S_ap (q : ℕ) (a : ZMod q) : Measurable (S_ap q a) :=
  (Real.continuous_exp.comp continuous_neg).measurable.mul
    ((psiAP_mono q a).measurable.comp Real.continuous_exp.measurable)

private lemma thetaAP_le_psiAP (q : ℕ) (a : ZMod q) (x : ℝ) :
    thetaAP q a x ≤ psiAP q a x := by
  unfold thetaAP psiAP
  calc
    ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n : ℕ => n.Prime ∧ (n : ZMod q) = a), Real.log n
        = ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n : ℕ => n.Prime ∧ (n : ZMod q) = a),
            ArithmeticFunction.vonMangoldt.residueClass a n := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hmem := (Finset.mem_filter.mp hn).2
          simp [ArithmeticFunction.vonMangoldt.residueClass, hmem.2,
            ArithmeticFunction.vonMangoldt_apply_prime hmem.1]
    _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => ArithmeticFunction.vonMangoldt.residueClass_nonneg a _)

private lemma psiAP_sub_thetaAP_le (q : ℕ) (a : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    psiAP q a x - thetaAP q a x ≤ 2 * Real.sqrt x * Real.log x := by
  have htheta : thetaAP q a x =
      ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime,
        ArithmeticFunction.vonMangoldt.residueClass a n := by
    unfold thetaAP
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hp : n.Prime
    · by_cases ha : (n : ZMod q) = a
      · simp [ArithmeticFunction.vonMangoldt.residueClass, hp, ha,
          ArithmeticFunction.vonMangoldt_apply_prime hp]
      · simp [ArithmeticFunction.vonMangoldt.residueClass, hp, ha]
    · simp [hp]
  have hsplit : psiAP q a x - thetaAP q a x =
      ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt.residueClass a n := by
    rw [htheta, psiAP]
    have hsum := Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊x⌋₊) Nat.Prime
      (fun n => ArithmeticFunction.vonMangoldt.residueClass a n)
    linarith
  calc
    psiAP q a x - thetaAP q a x
        = ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ n.Prime),
            ArithmeticFunction.vonMangoldt.residueClass a n := hsplit
    _ ≤ ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ n.Prime),
            ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum fun n _ => ArithmeticFunction.vonMangoldt.residueClass_le a n
    _ = Chebyshev.psi x - Chebyshev.theta x := (Chebyshev.psi_sub_theta_eq_sum_not_prime x).symm
    _ ≤ 2 * Real.sqrt x * Real.log x := Chebyshev.psi_sub_theta_le hx

private lemma continuousOn_H_ap (q : ℕ) [NeZero q] (a : ZMod q) :
    ContinuousOn (H_ap q a) {s : ℂ | 0 ≤ s.re} := by
  unfold H_ap
  have hshift : ContinuousOn (fun s : ℂ => (1 : ℂ) + s) {s : ℂ | 0 ≤ s.re} :=
    (continuous_const.add continuous_id).continuousOn
  have hmaps : Set.MapsTo (fun s : ℂ => (1 : ℂ) + s) {s : ℂ | 0 ≤ s.re} {z : ℂ | 1 ≤ z.re} := by
    intro s hs
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.one_re] at hs ⊢
    linarith
  have hnum : ContinuousOn
      (fun s : ℂ => ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a (1 + s) -
        (q.totient : ℂ)⁻¹) {s : ℂ | 0 ≤ s.re} :=
    ((ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux a).comp hshift hmaps).sub
      continuousOn_const
  refine hnum.div hshift fun s hs => ?_
  intro hzero
  have hre : ((1 : ℂ) + s).re = 0 := by rw [hzero]; simp
  simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.one_re] at hs hre
  linarith

/-! ### Properties of the Fejer kernel `K w = (Real.sinc w)^2` -/

private lemma continuous_K : Continuous K :=
  Real.continuous_sinc.pow 2

private lemma K_nonneg (w : ℝ) : 0 ≤ K w :=
  sq_nonneg _

private lemma K_zero : K 0 = 1 := by
  simp [K]

private lemma K_neg (w : ℝ) : K (-w) = K w := by
  by_cases hw : w = 0
  · simp [hw]
  · simp [K, Real.sinc, hw, Real.sin_neg, div_neg, neg_div]

private lemma K_le_bound (w : ℝ) : K w ≤ 2 * (1 + w ^ 2)⁻¹ := by
  have hpos : 0 < 1 + w ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  by_cases hw : |w| ≤ 1
  · have hK1 : K w ≤ 1 := by
      unfold K
      have h1 := Real.abs_sinc_le_one w
      nlinarith [abs_le.mp h1]
    have hw2 : w ^ 2 ≤ 1 := by nlinarith [abs_le.mp hw]
    nlinarith [K_nonneg w]
  · have hw' : 1 < |w| := lt_of_not_ge hw
    have hw0 : w ≠ 0 := by
      intro h; subst h; simp at hw'; linarith
    have hw2 : 1 ≤ w ^ 2 := by
      nlinarith [sq_abs w, abs_nonneg w]
    have hKinv : K w * w ^ 2 ≤ 1 := by
      unfold K
      rw [Real.sinc, if_neg hw0, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hw0)]
      have h1 := Real.abs_sin_le_one w
      nlinarith [abs_le.mp h1]
    have h1 : K w * (1 + w ^ 2) ≤ K w * (2 * w ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (K_nonneg w)
    linarith

private lemma integrable_K : Integrable K := by
  refine (integrable_inv_one_add_sq.const_mul 2).mono' continuous_K.aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_of_nonneg (K_nonneg w)]
  exact K_le_bound w

private lemma integral_K_pos : 0 < ∫ w : ℝ, K w := by
  have hcont : ContinuousAt K 0 := continuous_K.continuousAt
  have hhalf : (1 / 2 : ℝ) < K 0 := by rw [K_zero]; norm_num
  have hev : ∀ᶠ w in 𝓝 (0 : ℝ), (1 / 2 : ℝ) < K w :=
    hcont.eventually (Ioi_mem_nhds hhalf)
  obtain ⟨r, hrpos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  have hr2 : 0 < r / 2 := by linarith
  have hbound : ∀ w ∈ Set.Icc (-(r / 2)) (r / 2), (1 / 2 : ℝ) ≤ K w := by
    intro w hw
    apply le_of_lt
    apply hr
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hw.1, hw.2]
  have h1 : ∫ _ in Set.Icc (-(r / 2)) (r / 2), (1 / 2 : ℝ) ≤
      ∫ w in Set.Icc (-(r / 2)) (r / 2), K w :=
    setIntegral_mono_on (integrableOn_const (by simp)) integrable_K.integrableOn
      measurableSet_Icc hbound
  have h2 : ∫ w in Set.Icc (-(r / 2)) (r / 2), K w ≤ ∫ w : ℝ, K w :=
    setIntegral_le_integral integrable_K (Eventually.of_forall K_nonneg)
  have hvol : ∫ _ in Set.Icc (-(r / 2)) (r / 2), (1 / 2 : ℝ) = r / 2 := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
    ring
  linarith

private lemma tendsto_setIntegral_Icc_K :
    Tendsto (fun A : ℝ => ∫ w in Set.Icc (-A) A, K w) atTop (𝓝 (∫ w : ℝ, K w)) := by
  have heq : (fun A : ℝ => ∫ w in Set.Icc (-A) A, K w) =
      (fun A : ℝ => ∫ w : ℝ, Set.indicator (Set.Icc (-A) A) K w) := by
    ext A; exact (integral_indicator measurableSet_Icc).symm
  rw [heq]
  refine tendsto_integral_filter_of_dominated_convergence K ?_ ?_ integrable_K ?_
  · exact Eventually.of_forall fun A =>
      continuous_K.aestronglyMeasurable.indicator measurableSet_Icc
  · exact Eventually.of_forall fun A => Eventually.of_forall fun w => by
      by_cases hw : w ∈ Set.Icc (-A) A
      · simp [hw, Real.norm_of_nonneg (K_nonneg w)]
      · simp [hw, K_nonneg w]
  · refine Eventually.of_forall fun w => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |w|] with A hA
    have hw : w ∈ Set.Icc (-A) A := by
      rw [Set.mem_Icc]
      exact abs_le.mp hA
    simp [hw]

private lemma tendsto_setIntegral_Ioi_K :
    Tendsto (fun B : ℝ => ∫ w in Set.Ioi B, K w) atBot (𝓝 (∫ w : ℝ, K w)) := by
  have heq : (fun B : ℝ => ∫ w in Set.Ioi B, K w) =
      (fun B : ℝ => ∫ w : ℝ, Set.indicator (Set.Ioi B) K w) := by
    ext B; exact (integral_indicator measurableSet_Ioi).symm
  rw [heq]
  refine tendsto_integral_filter_of_dominated_convergence K ?_ ?_ integrable_K ?_
  · exact Eventually.of_forall fun B =>
      continuous_K.aestronglyMeasurable.indicator measurableSet_Ioi
  · exact Eventually.of_forall fun B => Eventually.of_forall fun w => by
      by_cases hw : w ∈ Set.Ioi B
      · simp [hw, Real.norm_of_nonneg (K_nonneg w)]
      · simp [hw, K_nonneg w]
  · refine Eventually.of_forall fun w => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot w] with B hB
    have hw : w ∈ Set.Ioi B := hB
    simp [hw]

private lemma fejer_kernel_eq {lam : ℝ} (hlam : 0 < lam) (v : ℝ) :
    ∫ y in Set.Ioc (-2 * lam) (2 * lam),
        (((1 - |y| / (2 * lam) : ℝ) : ℂ) * Complex.exp (Complex.I * (y : ℂ) * (v : ℂ)))
      = ((2 * lam * K (lam * v) : ℝ) : ℂ) := by
  rw [← intervalIntegral.integral_of_le (by linarith : -2 * lam ≤ 2 * lam)]
  let g : ℝ → ℂ := fun y =>
    (((1 - |y| / (2 * lam) : ℝ) : ℂ) * Complex.exp (Complex.I * (y : ℂ) * (v : ℂ)))
  have hcont : Continuous g := by
    refine Continuous.mul ?_ ?_
    · exact Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_abs.div_const _))
    · exact Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  have hsplit : (∫ y in (-2 * lam)..(2 * lam), g y) =
      (∫ y in (-2 * lam)..(0 : ℝ), g y) + (∫ y in (0 : ℝ)..(2 * lam), g y) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  change (∫ y in (-2 * lam)..(2 * lam), g y) = _
  rw [hsplit]
  have hneg : (∫ y in (-2 * lam)..(0 : ℝ), g y) = ∫ y in (0 : ℝ)..(2 * lam), g (-y) := by
    have h := intervalIntegral.integral_comp_neg (f := g) (a := (0 : ℝ)) (b := 2 * lam)
    rw [neg_zero, ← neg_mul] at h
    exact h.symm
  have hneg_int : IntervalIntegrable (fun y => g (-y)) volume 0 (2 * lam) :=
    (hcont.comp continuous_neg).intervalIntegrable _ _
  rw [hneg, ← intervalIntegral.integral_add hneg_int (hcont.intervalIntegrable _ _)]
  have hcomb : ∫ y in (0 : ℝ)..(2 * lam), (g (-y) + g y) =
      ∫ y in (0 : ℝ)..(2 * lam), (((1 - y / (2 * lam)) * (2 * Real.cos (y * v)) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ 2 * lam)] at hy
    have habs : |y| = y := abs_of_nonneg hy.1
    have hcos : Complex.exp (Complex.I * ((-y : ℝ) : ℂ) * (v : ℂ)) +
        Complex.exp (Complex.I * (y : ℂ) * (v : ℂ)) = ((2 * Real.cos (y * v) : ℝ) : ℂ) := by
      have h1 : Complex.I * (y : ℂ) * (v : ℂ) = ((y * v : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have h2 : Complex.I * ((-y : ℝ) : ℂ) * (v : ℂ) = -(((y * v : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [h1, h2, add_comm]
      have hrhs : ((2 * Real.cos (y * v) : ℝ) : ℂ) =
          2 * Complex.cos ((y * v : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_cos]
        norm_num
      rw [hrhs, Complex.cos]
      field_simp
    simp only [g, abs_neg, habs]
    calc
      ((1 - y / (2 * lam) : ℝ) : ℂ) * Complex.exp (Complex.I * ((-y : ℝ) : ℂ) * (v : ℂ)) +
          ((1 - y / (2 * lam) : ℝ) : ℂ) * Complex.exp (Complex.I * (y : ℂ) * (v : ℂ))
          = ((1 - y / (2 * lam) : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((-y : ℝ) : ℂ) * (v : ℂ)) +
                Complex.exp (Complex.I * (y : ℂ) * (v : ℂ))) := by ring
      _ = ((1 - y / (2 * lam) : ℝ) : ℂ) * ((2 * Real.cos (y * v) : ℝ) : ℂ) := by rw [hcos]
      _ = (((1 - y / (2 * lam)) * (2 * Real.cos (y * v)) : ℝ) : ℂ) := by push_cast; ring
  rw [hcomb, intervalIntegral.integral_ofReal]
  congr 1
  by_cases hv : v = 0
  · subst hv
    simp only [mul_zero, Real.cos_zero, mul_one, K_zero]
    let F : ℝ → ℝ := fun y => 2 * y - y ^ 2 / (2 * lam)
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) (2 * lam),
        HasDerivAt F ((1 - y / (2 * lam)) * 2) y := by
      intro y _
      have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 y := by
        simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
      have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / (2 * lam)) (2 * y / (2 * lam)) y := by
        simpa using ((hasDerivAt_pow 2 y).div_const (2 * lam))
      have h3 : HasDerivAt F (2 - 2 * y / (2 * lam)) y := h1.fun_sub h2
      convert h3 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_const.sub (continuous_id.div_const _)).mul continuous_const).intervalIntegrable _ _)]
    dsimp [F]
    field_simp [hlam.ne']
    ring
  · let F : ℝ → ℝ := fun y =>
      2 * ((1 - y / (2 * lam)) * Real.sin (y * v) / v - Real.cos (y * v) / (2 * lam * v ^ 2))
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) (2 * lam),
        HasDerivAt F ((1 - y / (2 * lam)) * (2 * Real.cos (y * v))) y := by
      intro y _
      change HasDerivAt
        (fun y : ℝ => 2 * ((1 - y / (2 * lam)) * Real.sin (y * v) / v -
          Real.cos (y * v) / (2 * lam * v ^ 2)))
        ((1 - y / (2 * lam)) * (2 * Real.cos (y * v))) y
      have hlin : HasDerivAt (fun y : ℝ => 1 - y / (2 * lam)) (-(1 / (2 * lam))) y := by
        have h := (hasDerivAt_const y (1 : ℝ)).fun_sub ((hasDerivAt_id y).div_const (2 * lam))
        simpa [Pi.sub_apply] using h
      have hmul : HasDerivAt (fun y : ℝ => y * v) v y := by
        simpa using (hasDerivAt_id y).mul_const v
      have hsin : HasDerivAt (fun y : ℝ => Real.sin (y * v)) (Real.cos (y * v) * v) y :=
        hmul.sin
      have hcos : HasDerivAt (fun y : ℝ => Real.cos (y * v)) (-Real.sin (y * v) * v) y :=
        hmul.cos
      have hprod := (((hlin.fun_mul hsin).div_const v).fun_sub
        (hcos.div_const (2 * lam * v ^ 2))).const_mul (2 : ℝ)
      refine hprod.congr_deriv ?_
      field_simp [hlam.ne', hv]
      ring
    have hint : IntervalIntegrable (fun y => (1 - y / (2 * lam)) * (2 * Real.cos (y * v)))
        volume 0 (2 * lam) :=
      ((continuous_const.sub (continuous_id.div_const _)).mul
        (continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hlv : lam * v ≠ 0 := mul_ne_zero hlam.ne' hv
    have hcos2 : Real.cos (2 * lam * v) = 1 - 2 * Real.sin (lam * v) ^ 2 := by
      have h1 := Real.cos_two_mul (lam * v)
      have h2 := Real.sin_sq_add_cos_sq (lam * v)
      have h3 : 2 * (lam * v) = 2 * lam * v := by ring
      rw [h3] at h1
      linarith
    dsimp [F]
    rw [hcos2, K, Real.sinc, if_neg hlv]
    simp only [zero_div, sub_zero, zero_mul, Real.sin_zero, Real.cos_zero, mul_zero]
    field_simp [hlam.ne', hv]
    ring

/-! ### Laplace transform of `S_ap - c` equals `H_ap` on `Re(s) > 0` -/

private lemma laplace_S_ap_sub_c (q : ℕ) [NeZero q] {a : ZMod q} (ha : IsUnit a)
    {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ),
        ((((S_ap q a t - (q.totient : ℝ)⁻¹) : ℝ) : ℂ) * Complex.exp (-s * (t : ℂ)))
      = H_ap q a s := by
  let z : ℂ := 1 + s
  have hz_re : 1 < z.re := by simp [z, hs]
  have hz_re_pos : 0 < z.re := by linarith
  have hz_ne : z ≠ 0 := by intro h; rw [h] at hz_re; simp at hz_re; linarith
  have hs_ne : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  let F : ℕ → ℝ → ℂ := fun n t =>
    if n = 0 then 0 else
      Set.indicator (Set.Ici (Real.log n))
        (fun t => (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ) *
          Complex.exp (-z * (t : ℂ))) t
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro n
    by_cases hn : n = 0
    · simp [F, hn]
    · simp only [F, hn, ↓reduceIte]
      have hneg_re : (-z).re < 0 := by simp [z]; linarith
      have hint_exp : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ))) (Set.Ioi (0 : ℝ)) :=
        integrableOn_exp_mul_complex_Ioi hneg_re 0
      exact (hint_exp.const_mul _).indicator measurableSet_Ici
  have hIoi_inter : ∀ n : ℕ, n ≠ 0 →
      (Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log n) : Set ℝ) =ᵐ[volume] Set.Ioi (Real.log n) := by
    intro n hn
    have hlog_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
    have hsub1 : Set.Ioi (Real.log n) ⊆ Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log n) := fun t ht =>
      ⟨lt_of_le_of_lt hlog_nonneg (Set.mem_Ioi.mp ht), Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp ht))⟩
    have hsub2 : Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log n) ⊆ Set.Ici (Real.log n) :=
      Set.inter_subset_right
    have hae : (Set.Ioi (Real.log n) : Set ℝ) =ᵐ[volume] Set.Ici (Real.log n) := Ioi_ae_eq_Ici
    filter_upwards [hae] with t ht
    exact propext ⟨fun h => ht.mpr (hsub2 h), fun h => hsub1 h⟩
  have hF_norm : ∀ n : ℕ,
      ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ =
        if n = 0 then 0 else
          (ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ z.re) / z.re := by
    intro n
    by_cases hn : n = 0
    · simp [F, hn]
    · simp only [F, hn, ↓reduceIte]
      have hnorm_ind : (fun t : ℝ => ‖Set.indicator (Set.Ici (Real.log n))
          (fun t => (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ) *
            Complex.exp (-z * (t : ℂ))) t‖) =
          Set.indicator (Set.Ici (Real.log n))
            (fun t => ArithmeticFunction.vonMangoldt.residueClass a n *
              Real.exp (-z.re * t)) := by
        ext t
        by_cases ht : t ∈ Set.Ici (Real.log n)
        · simp [ht, Complex.norm_exp,
            abs_of_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg a n)]
        · simp [ht]
      rw [hnorm_ind, setIntegral_indicator measurableSet_Ici,
        setIntegral_congr_set (hIoi_inter n hn), integral_const_mul,
        integral_exp_mul_Ioi (by linarith : -z.re < 0) (Real.log n)]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hexp : Real.exp (-z.re * Real.log n) = ((n : ℝ) ^ z.re)⁻¹ := by
        rw [← Real.rpow_neg hn_pos.le, Real.rpow_def_of_pos hn_pos]
        congr 1; ring
      rw [hexp]
      field_simp [hz_re_pos.ne']
  have hF_sum : Summable fun n : ℕ => ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ := by
    simp_rw [hF_norm]
    have hbase : Summable fun n : ℕ =>
        ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ z.re :=
      LSeries.summable_real_of_abscissaOfAbsConv_lt <|
        (ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one a).trans_lt <|
          by exact_mod_cast hz_re
    refine (hbase.div_const z.re).congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn]
  have hF_int_val : ∀ n : ℕ,
      ∫ t in Set.Ioi (0 : ℝ), F n t =
        LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt.residueClass a k : ℂ)) z n / z := by
    intro n
    by_cases hn : n = 0
    · simp [F, hn]
    · simp only [F, hn, ↓reduceIte]
      rw [setIntegral_indicator measurableSet_Ici, setIntegral_congr_set (hIoi_inter n hn),
        integral_const_mul, integral_exp_mul_complex_Ioi (by simp [z]; linarith : (-z).re < 0)
          (Real.log n)]
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hexp : Complex.exp (-z * (Real.log n : ℂ)) = ((n : ℂ) ^ z)⁻¹ := by
        rw [← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hn_ne,
          Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_natCast]
        congr 1; ring
      rw [LSeries.term_of_ne_zero hn, hexp]
      field_simp [hz_ne]
  have htsum_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      ∑' n : ℕ, F n t = (S_ap q a t : ℂ) * Complex.exp (-s * (t : ℂ)) := by
    intro t ht
    have hsupp : ∀ n ∉ Finset.Ioc 0 ⌊Real.exp t⌋₊, F n t = 0 := by
      intro n hn
      by_cases hn0 : n = 0
      · simp [F, hn0]
      · simp only [Finset.mem_Ioc, Nat.pos_of_ne_zero hn0, true_and, not_le] at hn
        have hlt : Real.exp t < (n : ℝ) := (Nat.floor_lt (Real.exp_nonneg t)).mp hn
        have hlog : t < Real.log n := by
          have := Real.log_lt_log (Real.exp_pos t) hlt
          rwa [Real.log_exp] at this
        have hnotmem : t ∉ Set.Ici (Real.log n) := not_le.mpr hlog
        simp [F, hn0, hnotmem]
    rw [tsum_eq_sum hsupp]
    have hterm : ∀ n ∈ Finset.Ioc 0 ⌊Real.exp t⌋₊,
        F n t = (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ) *
          Complex.exp (-z * (t : ℂ)) := by
      intro n hn
      have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Ioc.mp hn).1
      have hle : (n : ℝ) ≤ Real.exp t :=
        (Nat.le_floor_iff (Real.exp_nonneg t)).mp (Finset.mem_Ioc.mp hn).2
      have hlog : Real.log n ≤ t := by
        have := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) hle
        rwa [Real.log_exp] at this
      simp [F, hn0, Set.mem_Ici.mpr hlog]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    unfold S_ap psiAP
    push_cast
    calc
      (∑ i ∈ Finset.Ioc 0 ⌊Real.exp t⌋₊, (ArithmeticFunction.vonMangoldt.residueClass a i : ℂ)) *
          Complex.exp (-z * (t : ℂ))
          = (∑ i ∈ Finset.Ioc 0 ⌊Real.exp t⌋₊,
              (ArithmeticFunction.vonMangoldt.residueClass a i : ℂ)) *
            (Complex.exp (-(t : ℂ)) * Complex.exp (-s * (t : ℂ))) := by
            rw [← Complex.exp_add]
            congr 2
            simp only [z]
            ring
      _ = (Complex.exp (-(t : ℂ)) *
            ∑ i ∈ Finset.Ioc 0 ⌊Real.exp t⌋₊,
              (ArithmeticFunction.vonMangoldt.residueClass a i : ℂ)) *
            Complex.exp (-s * (t : ℂ)) := by ring
  have hS_laplace : ∫ t in Set.Ioi (0 : ℝ), (S_ap q a t : ℂ) * Complex.exp (-s * (t : ℂ)) =
      LSeries (fun k : ℕ => (ArithmeticFunction.vonMangoldt.residueClass a k : ℂ)) z / z := by
    have hhs := hasSum_integral_of_summable_integral_norm hF_int hF_sum
    have hts := hhs.tsum_eq.symm
    rw [← setIntegral_congr_fun measurableSet_Ioi htsum_eq, hts]
    simp_rw [hF_int_val]
    rw [tsum_div_const]
    rfl
  have hS_int : IntegrableOn (fun t : ℝ => (S_ap q a t : ℂ) * Complex.exp (-s * (t : ℂ)))
      (Set.Ioi (0 : ℝ)) := by
    refine ((integrableOn_exp_mul_Ioi (by linarith : -s.re < 0) 0).const_mul (Real.log 4 + 4)).mono'
      ?_ ?_
    · exact ((Complex.continuous_ofReal.measurable.comp (measurable_S_ap q a)).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable
    · filter_upwards with t
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (S_ap_nonneg q a t), Complex.norm_exp]
      have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
      rw [hre]
      exact mul_le_mul_of_nonneg_right (S_ap_le q a t) (Real.exp_nonneg _)
  have hc_int : IntegrableOn (fun t : ℝ => ((q.totient : ℝ)⁻¹ : ℂ) * Complex.exp (-s * (t : ℂ)))
      (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_complex_Ioi (by simp; linarith : (-s).re < 0) 0).const_mul _
  have hc_laplace : ∫ t in Set.Ioi (0 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * Complex.exp (-s * (t : ℂ)) =
      (q.totient : ℂ)⁻¹ / s := by
    rw [integral_const_mul, integral_exp_mul_complex_Ioi (by simp; linarith : (-s).re < 0) 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_neg, Complex.ofReal_natCast]
    ring
  have hsub_eq : (fun t : ℝ => (((S_ap q a t - (q.totient : ℝ)⁻¹ : ℝ) : ℂ) *
      Complex.exp (-s * (t : ℂ)))) =
      (fun t : ℝ => (S_ap q a t : ℂ) * Complex.exp (-s * (t : ℂ)) -
        ((q.totient : ℝ)⁻¹ : ℂ) * Complex.exp (-s * (t : ℂ))) := by
    ext t; push_cast; ring
  rw [hsub_eq, integral_sub hS_int hc_int, hS_laplace, hc_laplace]
  have heqOn := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux ha
    (Set.mem_ofPred.mpr hz_re)
  unfold H_ap
  change LSeries (fun k : ℕ => (ArithmeticFunction.vonMangoldt.residueClass a k : ℂ)) z / z -
      (q.totient : ℂ)⁻¹ / s =
    (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a z - (q.totient : ℂ)⁻¹) / z
  rw [heqOn]
  dsimp only
  have hz_sub : z - 1 = s := by simp [z]
  have hqt_ne : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [hz_sub]
  field_simp [hz_ne, hs_ne, hqt_ne]
  simp only [z]
  ring

/-! ### Fubini step, `ε → 0⁺`, and Riemann-Lebesgue (`u → ∞`) -/

private lemma wiener_ikehara_fubini (q : ℕ) [NeZero q] {a : ZMod q} (ha : IsUnit a)
    {eps lam : ℝ} (heps : 0 < eps) (hlam : 0 < lam) (u : ℝ) :
    ∫ y in Set.Ioc (-2 * lam) (2 * lam),
        (((1 - |y| / (2 * lam) : ℝ) : ℂ) * H_ap q a ((eps : ℂ) + Complex.I * (y : ℂ)) *
          Complex.exp (Complex.I * (y : ℂ) * (u : ℂ)))
      = ∫ t in Set.Ioi (0 : ℝ),
        ((((S_ap q a t - (q.totient : ℝ)⁻¹) * Real.exp (-eps * t) *
          (2 * lam * K (lam * (u - t))) : ℝ) : ℂ)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-2 * lam) (2 * lam))
  let ν : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let G : ℝ → ℝ → ℂ := fun y t =>
    (((1 - |y| / (2 * lam) : ℝ) : ℂ) * (((S_ap q a t - (q.totient : ℝ)⁻¹ : ℝ) : ℂ) *
      Complex.exp (-((eps : ℂ) + Complex.I * (y : ℂ)) * (t : ℂ))) *
      Complex.exp (Complex.I * (y : ℂ) * (u : ℂ)))
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp [μ, Real.volume_Ioc]
  have hG_int : Integrable (Function.uncurry G) (μ.prod ν) := by
    let C : ℝ := Real.log 4 + 4 + (q.totient : ℝ)⁻¹
    have hC : 0 ≤ C := by positivity
    have hbound_ν : Integrable (fun t : ℝ => C * Real.exp (-eps * t)) ν :=
      (integrableOn_exp_mul_Ioi (by linarith : -eps < 0) 0).const_mul C
    have hbound : Integrable (fun p : ℝ × ℝ => C * Real.exp (-eps * p.2)) (μ.prod ν) :=
      hbound_ν.comp_snd μ
    refine hbound.mono' ?_ ?_
    · have hm1 : Measurable (fun p : ℝ × ℝ => ((1 - |p.1| / (2 * lam) : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.comp
          (continuous_const.sub ((continuous_abs.comp continuous_fst).div_const _))).measurable
      have hm2 : Measurable (fun p : ℝ × ℝ => ((S_ap q a p.2 - (q.totient : ℝ)⁻¹ : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          (((measurable_S_ap q a).comp measurable_snd).sub measurable_const)
      have hm3 : Measurable (fun p : ℝ × ℝ =>
          Complex.exp (-((eps : ℂ) + Complex.I * (p.1 : ℂ)) * (p.2 : ℂ))) :=
        (Complex.continuous_exp.comp
          (((continuous_const.add (continuous_const.mul
            (Complex.continuous_ofReal.comp continuous_fst))).neg).mul
            (Complex.continuous_ofReal.comp continuous_snd))).measurable
      have hm4 : Measurable (fun p : ℝ × ℝ => Complex.exp (Complex.I * (p.1 : ℂ) * (u : ℂ))) :=
        (Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
            continuous_const)).measurable
      exact ((hm1.mul (hm2.mul hm3)).mul hm4).aestronglyMeasurable
    · have hae1 : ∀ᵐ p ∂(μ.prod ν), p.1 ∈ Set.Ioc (-2 * lam) (2 * lam) := by
        have h1 : ∀ᵐ y ∂μ, y ∈ Set.Ioc (-2 * lam) (2 * lam) :=
          ae_restrict_mem measurableSet_Ioc
        exact Measure.quasiMeasurePreserving_fst.ae h1
      filter_upwards [hae1] with p hp
      change ‖G p.1 p.2‖ ≤ C * Real.exp (-eps * p.2)
      simp only [G, norm_mul, Complex.norm_real, Complex.norm_exp]
      have hw : ‖1 - |p.1| / (2 * lam)‖ ≤ 1 := by
        have habs : |p.1| ≤ 2 * lam := abs_le.mpr ⟨by linarith [hp.1], hp.2⟩
        have h0 : 0 ≤ |p.1| / (2 * lam) := div_nonneg (abs_nonneg _) (by linarith)
        have h1 : |p.1| / (2 * lam) ≤ 1 := (div_le_one (by linarith)).mpr habs
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        linarith
      have hS : ‖S_ap q a p.2 - (q.totient : ℝ)⁻¹‖ ≤ C := by
        rw [Real.norm_eq_abs]
        have hlo := S_ap_nonneg q a p.2
        have hhi := S_ap_le q a p.2
        have hc0 : 0 ≤ (q.totient : ℝ)⁻¹ := by positivity
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hre1 : (-((eps : ℂ) + Complex.I * (p.1 : ℂ)) * (p.2 : ℂ)).re = -eps * p.2 := by
        simp
      have hre2 : (Complex.I * (p.1 : ℂ) * (u : ℂ)).re = 0 := by simp
      rw [hre1, hre2, Real.exp_zero, mul_one]
      have hprod : ‖1 - |p.1| / (2 * lam)‖ * (‖S_ap q a p.2 - (q.totient : ℝ)⁻¹‖ *
          Real.exp (-eps * p.2)) ≤ 1 * (C * Real.exp (-eps * p.2)) :=
        mul_le_mul hw (mul_le_mul_of_nonneg_right hS (Real.exp_nonneg _))
          (by positivity) (by positivity)
      simpa using hprod
  have hlhs : ∫ y, (∫ t, G y t ∂ν) ∂μ =
      ∫ y in Set.Ioc (-2 * lam) (2 * lam),
        (((1 - |y| / (2 * lam) : ℝ) : ℂ) * H_ap q a ((eps : ℂ) + Complex.I * (y : ℂ)) *
          Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))) := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    have hre : ((eps : ℂ) + Complex.I * (y : ℂ)).re = eps := by simp
    have hlap := laplace_S_ap_sub_c q ha (s := (eps : ℂ) + Complex.I * (y : ℂ)) (by rwa [hre])
    have hrew : (fun t : ℝ => G y t) = (fun t : ℝ =>
        (((1 - |y| / (2 * lam) : ℝ) : ℂ) * Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))) *
          (((S_ap q a t - (q.totient : ℝ)⁻¹ : ℝ) : ℂ) *
            Complex.exp (-((eps : ℂ) + Complex.I * (y : ℂ)) * (t : ℂ)))) := by
      ext t; simp only [G]; ring
    rw [hrew, integral_const_mul, hlap]
    ring
  have hrhs : ∫ t, (∫ y, G y t ∂μ) ∂ν =
      ∫ t in Set.Ioi (0 : ℝ),
        ((((S_ap q a t - (q.totient : ℝ)⁻¹) * Real.exp (-eps * t) *
          (2 * lam * K (lam * (u - t))) : ℝ) : ℂ)) := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    have hrew : (fun y : ℝ => G y t) = (fun y : ℝ =>
        ((((S_ap q a t - (q.totient : ℝ)⁻¹) * Real.exp (-eps * t) : ℝ) : ℂ)) *
          (((1 - |y| / (2 * lam) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (y : ℂ) * ((u - t : ℝ) : ℂ)))) := by
      ext y
      simp only [G]
      have hexp : Complex.exp (-((eps : ℂ) + Complex.I * (y : ℂ)) * (t : ℂ)) *
          Complex.exp (Complex.I * (y : ℂ) * (u : ℂ)) =
          (Real.exp (-eps * t) : ℂ) * Complex.exp (Complex.I * (y : ℂ) * ((u - t : ℝ) : ℂ)) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        ((1 - |y| / (2 * lam) : ℝ) : ℂ) *
            (((S_ap q a t - (q.totient : ℝ)⁻¹ : ℝ) : ℂ) *
              Complex.exp (-((eps : ℂ) + Complex.I * (y : ℂ)) * (t : ℂ))) *
            Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))
            = ((S_ap q a t - (q.totient : ℝ)⁻¹ : ℝ) : ℂ) * ((1 - |y| / (2 * lam) : ℝ) : ℂ) *
                (Complex.exp (-((eps : ℂ) + Complex.I * (y : ℂ)) * (t : ℂ)) *
                  Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))) := by ring
        _ = ((S_ap q a t - (q.totient : ℝ)⁻¹ : ℝ) : ℂ) * ((1 - |y| / (2 * lam) : ℝ) : ℂ) *
              ((Real.exp (-eps * t) : ℂ) *
                Complex.exp (Complex.I * (y : ℂ) * ((u - t : ℝ) : ℂ))) := by rw [hexp]
        _ = (((S_ap q a t - (q.totient : ℝ)⁻¹) * Real.exp (-eps * t) : ℝ) : ℂ) *
              (((1 - |y| / (2 * lam) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (y : ℂ) * ((u - t : ℝ) : ℂ))) := by push_cast; ring
    rw [hrew, integral_const_mul, fejer_kernel_eq hlam (u - t)]
    push_cast
    ring
  rw [← hlhs, integral_integral_swap hG_int, hrhs]

private lemma integrable_K_affine {lam : ℝ} (hlam : 0 < lam) (u : ℝ) :
    Integrable (fun t : ℝ => 2 * lam * K (lam * (u - t))) := by
  have h1 : Integrable (fun t : ℝ => K (lam * t)) :=
    integrable_K.comp_mul_left' hlam.ne'
  have h2 : Integrable (fun t : ℝ => K (lam * (t - u))) := by
    have := h1.comp_sub_right u
    simpa [sub_eq_add_neg] using this
  have h3 : Integrable (fun t : ℝ => K (lam * (u - t))) := by
    refine h2.congr (Eventually.of_forall fun t => ?_)
    dsimp only
    have : lam * (u - t) = -(lam * (t - u)) := by ring
    rw [this, K_neg]
  exact h3.const_mul (2 * lam)

private lemma wiener_ikehara_eps_zero (q : ℕ) [NeZero q] {a : ZMod q} (ha : IsUnit a)
    {lam : ℝ} (hlam : 0 < lam) (u : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), (S_ap q a t - (q.totient : ℝ)⁻¹) * (2 * lam * K (lam * (u - t))) =
      (∫ y in Set.Ioc (-2 * lam) (2 * lam),
        (((1 - |y| / (2 * lam) : ℝ) : ℂ) * H_ap q a (Complex.I * (y : ℂ)) *
          Complex.exp (Complex.I * (y : ℂ) * (u : ℂ)))).re := by
  let eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have heps_pos : ∀ n : ℕ, 0 < eps n := fun n => by dsimp [eps]; positivity
  have heps_le : ∀ n : ℕ, eps n ≤ 1 := fun n => by
    dsimp [eps]; rw [div_le_one (by positivity)]; linarith
  have heps_lim : Tendsto eps atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  -- Compact box bound for H_ap
  let B : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + Complex.I * (p.2 : ℂ)) ''
    (Set.Icc 0 1 ×ˢ Set.Icc (-2 * lam) (2 * lam))
  have hB_comp : IsCompact B :=
    (isCompact_Icc.prod isCompact_Icc).image
      ((Complex.continuous_ofReal.comp continuous_fst).add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
  have hB_sub : B ⊆ {s : ℂ | 0 ≤ s.re} := by
    rintro s ⟨⟨x, y⟩, ⟨hx, _⟩, rfl⟩
    simp [hx.1]
  have hH_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ B, ‖H_ap q a s‖ ≤ M := by
    have hcont : ContinuousOn (fun s : ℂ => ‖H_ap q a s‖) B :=
      continuous_norm.comp_continuousOn ((continuousOn_H_ap q a).mono hB_sub)
    obtain ⟨M, hM⟩ := bddAbove_def.mp (hB_comp.bddAbove_image hcont)
    refine ⟨max M 0, le_max_right _ _, fun s hs => ?_⟩
    exact (hM _ ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  obtain ⟨M, hM0, hM⟩ := hH_bdd
  -- Convergence of LHS (y-integral)
  have hlhs_tendsto : Tendsto (fun n : ℕ =>
      ∫ y in Set.Ioc (-2 * lam) (2 * lam),
        (((1 - |y| / (2 * lam) : ℝ) : ℂ) * H_ap q a ((eps n : ℂ) + Complex.I * (y : ℂ)) *
          Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))))
      atTop
      (𝓝 (∫ y in Set.Ioc (-2 * lam) (2 * lam),
        (((1 - |y| / (2 * lam) : ℝ) : ℂ) * H_ap q a (Complex.I * (y : ℂ)) *
          Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M) ?_
      (integrableOn_const (by simp)) ?_ ?_
    · intro n
      have hmaps : Set.MapsTo (fun y : ℝ => (eps n : ℂ) + Complex.I * (y : ℂ))
          (Set.Ioc (-2 * lam) (2 * lam)) {s : ℂ | 0 ≤ s.re} := by
        intro y _; simp [(heps_pos n).le]
      have hHcont : ContinuousOn (fun y : ℝ => H_ap q a ((eps n : ℂ) + Complex.I * (y : ℂ)))
          (Set.Ioc (-2 * lam) (2 * lam)) :=
        (continuousOn_H_ap q a).comp
          (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousOn hmaps
      have hcont : ContinuousOn (fun y : ℝ =>
          (((1 - |y| / (2 * lam) : ℝ) : ℂ) * H_ap q a ((eps n : ℂ) + Complex.I * (y : ℂ)) *
            Complex.exp (Complex.I * (y : ℂ) * (u : ℂ)))) (Set.Ioc (-2 * lam) (2 * lam)) :=
        (((Complex.continuous_ofReal.comp
          (continuous_const.sub (continuous_abs.div_const _))).continuousOn.mul hHcont).mul
          (Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).continuousOn)
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hsB : (eps n : ℂ) + Complex.I * (y : ℂ) ∈ B :=
        ⟨⟨eps n, y⟩, ⟨⟨(heps_pos n).le, heps_le n⟩, ⟨le_of_lt hy.1, hy.2⟩⟩, rfl⟩
      have hw : ‖(1 - |y| / (2 * lam) : ℝ)‖ ≤ 1 := by
        have habs : |y| ≤ 2 * lam := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
        have h0 : 0 ≤ |y| / (2 * lam) := div_nonneg (abs_nonneg _) (by linarith)
        have h1 : |y| / (2 * lam) ≤ 1 := (div_le_one (by linarith)).mpr habs
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        linarith
      simp only [norm_mul, Complex.norm_real, Complex.norm_exp]
      have hre : (Complex.I * (y : ℂ) * (u : ℂ)).re = 0 := by simp
      rw [hre, Real.exp_zero, mul_one]
      calc
        ‖1 - |y| / (2 * lam)‖ * ‖H_ap q a ((eps n : ℂ) + Complex.I * (y : ℂ))‖
            ≤ 1 * M := mul_le_mul hw (hM _ hsB) (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y _
      have hlim_s : Tendsto (fun n : ℕ => (eps n : ℂ) + Complex.I * (y : ℂ))
          atTop (𝓝 (Complex.I * (y : ℂ))) := by
        simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp heps_lim).add
          (tendsto_const_nhds (x := Complex.I * (y : ℂ)))
      have hlim_within : Tendsto (fun n : ℕ => (eps n : ℂ) + Complex.I * (y : ℂ))
          atTop (𝓝[{s : ℂ | 0 ≤ s.re}] (Complex.I * (y : ℂ))) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨hlim_s, Eventually.of_forall fun n => by simp [(heps_pos n).le]⟩
      have hHlim : Tendsto (fun n : ℕ => H_ap q a ((eps n : ℂ) + Complex.I * (y : ℂ)))
          atTop (𝓝 (H_ap q a (Complex.I * (y : ℂ)))) :=
        ((continuousOn_H_ap q a) (Complex.I * (y : ℂ)) (by simp)).tendsto.comp hlim_within
      exact (tendsto_const_nhds.mul hHlim).mul tendsto_const_nhds
  -- Convergence of RHS (t-integral)
  let C : ℝ := Real.log 4 + 4 + (q.totient : ℝ)⁻¹
  have hC : 0 ≤ C := by positivity
  have hrhs_tendsto : Tendsto (fun n : ℕ =>
      ∫ t in Set.Ioi (0 : ℝ),
        ((((S_ap q a t - (q.totient : ℝ)⁻¹) * Real.exp (-eps n * t) *
          (2 * lam * K (lam * (u - t))) : ℝ) : ℂ)))
      atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ),
        ((((S_ap q a t - (q.totient : ℝ)⁻¹) * (2 * lam * K (lam * (u - t))) : ℝ) : ℂ)))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun t : ℝ => C * (2 * lam * K (lam * (u - t)))) ?_
      ((integrable_K_affine hlam u).const_mul C).integrableOn ?_ ?_
    · intro n
      refine (Complex.continuous_ofReal.measurable.comp ?_).aestronglyMeasurable
      exact (((measurable_S_ap q a).sub measurable_const).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).mul
        (continuous_const.mul
          (continuous_K.comp (continuous_const.mul (continuous_const.sub continuous_id)))).measurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
      have hS : |S_ap q a t - (q.totient : ℝ)⁻¹| ≤ C := by
        have hlo := S_ap_nonneg q a t
        have hhi := S_ap_le q a t
        have hc0 : 0 ≤ (q.totient : ℝ)⁻¹ := by positivity
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hexp : |Real.exp (-eps n * t)| ≤ 1 := by
        rw [abs_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [heps_pos n, Set.mem_Ioi.mp ht])
      have hK : |2 * lam * K (lam * (u - t))| = 2 * lam * K (lam * (u - t)) :=
        abs_of_nonneg (mul_nonneg (by linarith) (K_nonneg _))
      rw [hK]
      have h1 : |S_ap q a t - (q.totient : ℝ)⁻¹| * |Real.exp (-eps n * t)| ≤ C * 1 :=
        mul_le_mul hS hexp (abs_nonneg _) hC
      rw [mul_one] at h1
      exact mul_le_mul_of_nonneg_right h1 (mul_nonneg (by linarith) (K_nonneg _))
    · filter_upwards with t
      have hlim_exp : Tendsto (fun n : ℕ => Real.exp (-eps n * t)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ => -eps n * t) atTop (𝓝 0) := by
          simpa using heps_lim.neg.mul_const t
        simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
      have hlim_real : Tendsto (fun n : ℕ =>
          (S_ap q a t - (q.totient : ℝ)⁻¹) * Real.exp (-eps n * t) *
            (2 * lam * K (lam * (u - t)))) atTop
          (𝓝 ((S_ap q a t - (q.totient : ℝ)⁻¹) * (2 * lam * K (lam * (u - t))))) := by
        simpa using (tendsto_const_nhds.mul hlim_exp).mul tendsto_const_nhds
      exact (Complex.continuous_ofReal.tendsto _).comp hlim_real
  have heq_n : ∀ n : ℕ,
      (∫ y in Set.Ioc (-2 * lam) (2 * lam),
        (((1 - |y| / (2 * lam) : ℝ) : ℂ) * H_ap q a ((eps n : ℂ) + Complex.I * (y : ℂ)) *
          Complex.exp (Complex.I * (y : ℂ) * (u : ℂ)))) =
      (∫ t in Set.Ioi (0 : ℝ),
        ((((S_ap q a t - (q.totient : ℝ)⁻¹) * Real.exp (-eps n * t) *
          (2 * lam * K (lam * (u - t))) : ℝ) : ℂ))) :=
    fun n => wiener_ikehara_fubini q ha (heps_pos n) hlam u
  have hlim_eq : ∫ t in Set.Ioi (0 : ℝ),
        ((((S_ap q a t - (q.totient : ℝ)⁻¹) * (2 * lam * K (lam * (u - t))) : ℝ) : ℂ)) =
      ∫ y in Set.Ioc (-2 * lam) (2 * lam),
        (((1 - |y| / (2 * lam) : ℝ) : ℂ) * H_ap q a (Complex.I * (y : ℂ)) *
          Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))) :=
    tendsto_nhds_unique hrhs_tendsto (hlhs_tendsto.congr heq_n)
  have hre_eq := congr_arg Complex.re hlim_eq
  rw [integral_complex_ofReal] at hre_eq
  simpa using hre_eq

private lemma wiener_ikehara_lim_u (q : ℕ) [NeZero q] {a : ZMod q} (ha : IsUnit a)
    {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun u : ℝ =>
      ∫ t in Set.Ioi (0 : ℝ), S_ap q a t * (lam * K (lam * (t - u))))
      atTop (𝓝 ((q.totient : ℝ)⁻¹ * ∫ w : ℝ, K w)) := by
  -- Step 1: Riemann-Lebesgue gives RHS -> 0 as u -> +infinity
  let phi : ℝ → ℂ := Set.indicator (Set.Ioc (-2 * lam) (2 * lam))
    (fun y => ((1 - |y| / (2 * lam) : ℝ) : ℂ) * H_ap q a (Complex.I * (y : ℂ)))
  have hrl : Tendsto (fun u : ℝ =>
      (∫ y in Set.Ioc (-2 * lam) (2 * lam),
        (((1 - |y| / (2 * lam) : ℝ) : ℂ) * H_ap q a (Complex.I * (y : ℂ)) *
          Complex.exp (Complex.I * (y : ℂ) * (u : ℂ)))).re)
      atTop (𝓝 0) := by
    have h1 := Real.tendsto_integral_exp_smul_cocompact phi
    have h2 : Tendsto (fun u : ℝ => -u / (2 * Real.pi)) atTop (cocompact ℝ) := by
      refine Tendsto.mono_right ?_ atBot_le_cocompact
      have hpi : 0 < 2 * Real.pi := by positivity
      exact (tendsto_neg_atTop_atBot).atBot_div_const hpi
    have h3 : Tendsto (fun u : ℝ =>
        ∫ y : ℝ, Real.fourierChar (-(y * (-u / (2 * Real.pi)))) • phi y) atTop (𝓝 0) :=
      h1.comp h2
    have h4 : ∀ u : ℝ,
        (∫ y : ℝ, Real.fourierChar (-(y * (-u / (2 * Real.pi)))) • phi y) =
        ∫ y in Set.Ioc (-2 * lam) (2 * lam),
          (((1 - |y| / (2 * lam) : ℝ) : ℂ) * H_ap q a (Complex.I * (y : ℂ)) *
            Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))) := by
      intro u
      rw [← integral_indicator measurableSet_Ioc]
      congr 1; ext y
      by_cases hy : y ∈ Set.Ioc (-2 * lam) (2 * lam)
      · simp only [phi, Set.indicator_of_mem hy, Circle.smul_def, Real.fourierChar_apply]
        have hexp : (((2 * Real.pi * -(y * (-u / (2 * Real.pi))) : ℝ) : ℂ) * Complex.I) =
            Complex.I * (y : ℂ) * (u : ℂ) := by
          have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
          have hreal : 2 * Real.pi * -(y * (-u / (2 * Real.pi))) = y * u := by
            field_simp [hpi]
          rw [hreal]; push_cast; ring
        rw [hexp]; ring
      · simp only [phi, Set.indicator_of_notMem hy, smul_zero]
    simp_rw [h4] at h3
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp h3
  -- Step 2: Connect to S_ap integral
  have hdiff_tendsto : Tendsto (fun u : ℝ =>
      ∫ t in Set.Ioi (0 : ℝ), (S_ap q a t - (q.totient : ℝ)⁻¹) * (2 * lam * K (lam * (u - t))))
      atTop (𝓝 0) := by
    simpa [wiener_ikehara_eps_zero q ha hlam] using hrl
  -- Step 3: Change of variables for the constant term
  have hconst_eq : ∀ u : ℝ,
      ∫ t in Set.Ioi (0 : ℝ), (lam * K (lam * (t - u))) =
        ∫ w in Set.Ioi (-lam * u), K w := by
    intro u
    rw [integral_const_mul]
    have hsub : ∫ t in Set.Ioi (0 : ℝ), K (lam * (t - u)) =
        ∫ s in Set.Ioi (-u), K (lam * s) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      have := integral_sub_right_eq_self (μ := volume)
        (fun s : ℝ => Set.indicator (Set.Ioi (-u)) (fun s => K (lam * s)) s) u
      rw [← this]
      congr 1; ext t
      by_cases ht : 0 < t
      · have ht' : -u < t - u := by linarith
        simp [Set.mem_Ioi, ht, ht']
      · have ht' : ¬ (-u < t - u) := by linarith
        simp [Set.mem_Ioi, ht, ht']
    rw [hsub]
    have hmul := integral_comp_mul_left_Ioi' K (-u) hlam
    rw [← smul_eq_mul, hmul, mul_neg, neg_mul]
  have hconst_tendsto : Tendsto (fun u : ℝ =>
      ∫ t in Set.Ioi (0 : ℝ), (q.totient : ℝ)⁻¹ * (lam * K (lam * (t - u))))
      atTop (𝓝 ((q.totient : ℝ)⁻¹ * ∫ w : ℝ, K w)) := by
    have hrew : ∀ u : ℝ,
        ∫ t in Set.Ioi (0 : ℝ), (q.totient : ℝ)⁻¹ * (lam * K (lam * (t - u))) =
          (q.totient : ℝ)⁻¹ * ∫ w in Set.Ioi (-lam * u), K w :=
      fun u => by rw [integral_const_mul, hconst_eq u]
    simp_rw [hrew]
    refine tendsto_const_nhds.mul ?_
    refine tendsto_setIntegral_Ioi_K.comp ?_
    have hneg : Tendsto (fun u : ℝ => (-lam) * u) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith : (-lam) < 0)
    exact hneg
  -- Step 4: Combine diff/2 + const
  have hcomb : ∀ u : ℝ,
      ∫ t in Set.Ioi (0 : ℝ), S_ap q a t * (lam * K (lam * (t - u))) =
        (∫ t in Set.Ioi (0 : ℝ),
          (S_ap q a t - (q.totient : ℝ)⁻¹) * (2 * lam * K (lam * (u - t)))) / 2 +
        ∫ t in Set.Ioi (0 : ℝ), (q.totient : ℝ)⁻¹ * (lam * K (lam * (t - u))) := by
    intro u
    have hKsym : ∀ t : ℝ, K (lam * (u - t)) = K (lam * (t - u)) := fun t => by
      have : lam * (u - t) = -(lam * (t - u)) := by ring
      rw [this, K_neg]
    have hIntK : IntegrableOn (fun t : ℝ => lam * K (lam * (t - u))) (Set.Ioi (0 : ℝ)) := by
      have h1 := (integrable_K_affine hlam u).const_mul (2 : ℝ)⁻¹
      refine (h1.integrableOn).congr_fun (fun t _ => ?_) measurableSet_Ioi
      dsimp only
      rw [hKsym t]; ring
    have hIntS : IntegrableOn (fun t : ℝ => S_ap q a t * (lam * K (lam * (t - u))))
        (Set.Ioi (0 : ℝ)) := by
      refine (hIntK.const_mul (Real.log 4 + 4)).mono' ?_ ?_
      · exact ((measurable_S_ap q a).mul (continuous_const.mul
          (continuous_K.comp (continuous_const.mul (continuous_id.sub continuous_const)))).measurable).aestronglyMeasurable
      · filter_upwards with t
        rw [Real.norm_of_nonneg (mul_nonneg (S_ap_nonneg q a t)
          (mul_nonneg hlam.le (K_nonneg _)))]
        exact mul_le_mul_of_nonneg_right (S_ap_le q a t) (mul_nonneg hlam.le (K_nonneg _))
    have hIntC : IntegrableOn (fun t : ℝ => (q.totient : ℝ)⁻¹ * (lam * K (lam * (t - u))))
        (Set.Ioi (0 : ℝ)) := hIntK.const_mul _
    have hhalf : (∫ t in Set.Ioi (0 : ℝ),
          (S_ap q a t - (q.totient : ℝ)⁻¹) * (2 * lam * K (lam * (u - t)))) / 2 =
        ∫ t in Set.Ioi (0 : ℝ),
          (S_ap q a t * (lam * K (lam * (t - u))) -
            (q.totient : ℝ)⁻¹ * (lam * K (lam * (t - u)))) := by
      rw [← integral_div]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [hKsym t]; ring
    rw [hhalf, integral_sub hIntS hIntC]
    ring
  simp_rw [hcomb]
  simpa using (hdiff_tendsto.div_const 2).add hconst_tendsto

/-! ### Tauberian deduction: `S_ap q a u → (q.totient)⁻¹` as `u → ∞` -/

private lemma integral_K_Icc_shift {lam : ℝ} (hlam : 0 < lam) (v δ : ℝ) :
    ∫ t in Set.Icc (v - δ) (v + δ), lam * K (lam * (t - v)) =
      ∫ w in Set.Icc (-lam * δ) (lam * δ), K w := by
  rw [integral_const_mul, ← integral_indicator measurableSet_Icc,
    ← integral_indicator measurableSet_Icc]
  have hsub : ∫ t : ℝ, Set.indicator (Set.Icc (v - δ) (v + δ)) (fun t => K (lam * (t - v))) t =
      ∫ s : ℝ, Set.indicator (Set.Icc (-δ) δ) (fun s => K (lam * s)) s := by
    have := integral_sub_right_eq_self (μ := volume)
      (fun s : ℝ => Set.indicator (Set.Icc (-δ) δ) (fun s => K (lam * s)) s) v
    rw [← this]
    congr 1; ext t
    by_cases ht : t ∈ Set.Icc (v - δ) (v + δ)
    · have ht' : t - v ∈ Set.Icc (-δ) δ := by
        simp only [Set.mem_Icc] at ht ⊢; constructor <;> linarith
      simp [ht, ht']
    · have ht' : t - v ∉ Set.Icc (-δ) δ := by
        simp only [Set.mem_Icc] at ht ⊢; intro h; exact ht ⟨by linarith, by linarith⟩
      simp [ht, ht']
  rw [hsub]
  have hmul : lam * ∫ s : ℝ, Set.indicator (Set.Icc (-δ) δ) (fun s => K (lam * s)) s =
      ∫ w : ℝ, Set.indicator (Set.Icc (-lam * δ) (lam * δ)) K w := by
    have hcomp := Measure.integral_comp_mul_left
      (fun w : ℝ => Set.indicator (Set.Icc (-lam * δ) (lam * δ)) K w) lam
    rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hlam)] at hcomp
    have hind : (fun s : ℝ => Set.indicator (Set.Icc (-δ) δ) (fun s => K (lam * s)) s) =
        (fun s : ℝ => Set.indicator (Set.Icc (-lam * δ) (lam * δ)) K (lam * s)) := by
      ext s
      by_cases hs : s ∈ Set.Icc (-δ) δ
      · have hs' : lam * s ∈ Set.Icc (-lam * δ) (lam * δ) := by
          simp only [Set.mem_Icc] at hs ⊢
          constructor <;> nlinarith
        simp only [Set.indicator_of_mem hs, Set.indicator_of_mem hs']
      · have hs' : lam * s ∉ Set.Icc (-lam * δ) (lam * δ) := by
          simp only [Set.mem_Icc] at hs ⊢
          intro h; exact hs ⟨by nlinarith, by nlinarith⟩
        simp only [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs']
    rw [hind, hcomp]
    field_simp [hlam.ne']
  exact hmul

private lemma tendsto_S_ap (q : ℕ) [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    Tendsto (S_ap q a) atTop (𝓝 ((q.totient : ℝ)⁻¹)) := by
  set c : ℝ := (q.totient : ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))
  set M : ℝ := ∫ w : ℝ, K w
  have hM : 0 < M := integral_K_pos
  set C₀ : ℝ := Real.log 4 + 4
  have hC₀ : 0 < C₀ := by positivity
  rw [Metric.tendsto_atTop]
  intro eps0 heps0
  let eps : ℝ := min eps0 (c / 2)
  have heps : 0 < eps := lt_min heps0 (by linarith)
  have heps_le : eps ≤ eps0 := min_le_left _ _
  have hce : 0 < c - eps := by
    have : eps ≤ c / 2 := min_le_right _ _
    linarith
  -- Upper bound: eventually S_ap q a u < c + eps
  have hupper : ∀ᶠ u : ℝ in atTop, S_ap q a u < c + eps := by
    have hratio : c / (c + eps) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    let r : ℝ := (1 + c / (c + eps)) / 2
    have hr_gt : c / (c + eps) < r := by dsimp [r]; linarith
    have hr_lt : r < 1 := by dsimp [r]; linarith
    have hδ_lim : Tendsto (fun δ : ℝ => (c / (c + eps)) * Real.exp (2 * δ)) (𝓝 0)
        (𝓝 (c / (c + eps))) := by
      have hc1 : Continuous (fun δ : ℝ => (c / (c + eps)) * Real.exp (2 * δ)) := by fun_prop
      simpa using hc1.tendsto 0
    obtain ⟨δ, hδpos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ (c / (c + eps)) * Real.exp (2 * δ) < r := by
      have hev := hδ_lim.eventually (Iio_mem_nhds hr_gt)
      obtain ⟨ρ, hρpos, hρ⟩ := Metric.eventually_nhds_iff.mp hev
      refine ⟨ρ / 2, by linarith, hρ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    obtain ⟨A, hA⟩ : ∃ A : ℝ, 0 < A ∧ r * M < ∫ w in Set.Icc (-A) A, K w := by
      have hev := tendsto_setIntegral_Icc_K.eventually (Ioi_mem_nhds (by nlinarith : r * M < M))
      obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp hev
      exact ⟨max A₀ 1, by positivity, hA₀ (max A₀ 1) (le_max_left _ _)⟩
    let lam : ℝ := A / δ
    have hlam : 0 < lam := div_pos hA.1 hδpos
    have hlamδ : lam * δ = A := div_mul_cancel₀ A hδpos.ne'
    let I_A : ℝ := ∫ w in Set.Icc (-A) A, K w
    have hIA_pos : 0 < I_A := lt_trans (by positivity : 0 < r * M) hA.2
    have hthresh : c * M < Real.exp (-2 * δ) * (c + eps) * I_A := by
      have h1 : c * Real.exp (2 * δ) < r * (c + eps) := by
        have := (mul_lt_mul_of_pos_right hδ (by linarith : 0 < c + eps))
        rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ (by linarith : c + eps ≠ 0)] at this
      have h2 : c * M * Real.exp (2 * δ) < (c + eps) * I_A := by
        calc
          c * M * Real.exp (2 * δ) = (c * Real.exp (2 * δ)) * M := by ring
          _ < (r * (c + eps)) * M := mul_lt_mul_of_pos_right h1 hM
          _ = (c + eps) * (r * M) := by ring
          _ < (c + eps) * I_A := mul_lt_mul_of_pos_left hA.2 (by linarith)
      have h3 := mul_lt_mul_of_pos_left h2 (Real.exp_pos (-2 * δ))
      calc
        c * M = Real.exp (-2 * δ) * (c * M * Real.exp (2 * δ)) := by
          rw [← mul_assoc, mul_comm (Real.exp (-2 * δ)), mul_assoc, ← Real.exp_add]
          simp
        _ < Real.exp (-2 * δ) * ((c + eps) * I_A) := h3
        _ = Real.exp (-2 * δ) * (c + eps) * I_A := by ring
    have hlim := (wiener_ikehara_lim_u q ha hlam).comp
      (tendsto_atTop_add_const_right atTop δ tendsto_id)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually (Iio_mem_nhds hthresh)] with u hu hlt
    have hIntK : IntegrableOn (fun t : ℝ => lam * K (lam * (t - (u + δ)))) (Set.Ioi (0 : ℝ)) := by
      have h1 := (integrable_K_affine hlam (u + δ)).const_mul (2 : ℝ)⁻¹
      refine h1.integrableOn.congr_fun (fun t _ => ?_) measurableSet_Ioi
      dsimp only
      have hsym : K (lam * (u + δ - t)) = K (lam * (t - (u + δ))) := by
        have : lam * (u + δ - t) = -(lam * (t - (u + δ))) := by ring
        rw [this, K_neg]
      rw [hsym]; ring
    have hIntS : IntegrableOn (fun t : ℝ => S_ap q a t * (lam * K (lam * (t - (u + δ)))))
        (Set.Ioi (0 : ℝ)) := by
      refine (hIntK.const_mul C₀).mono' ?_ ?_
      · exact ((measurable_S_ap q a).mul (continuous_const.mul
          (continuous_K.comp (continuous_const.mul (continuous_id.sub continuous_const)))).measurable).aestronglyMeasurable
      · filter_upwards with t
        rw [Real.norm_of_nonneg (mul_nonneg (S_ap_nonneg q a t)
          (mul_nonneg hlam.le (K_nonneg _)))]
        exact mul_le_mul_of_nonneg_right (S_ap_le q a t) (mul_nonneg hlam.le (K_nonneg _))
    have hsub : Set.Icc u (u + 2 * δ) ⊆ Set.Ioi (0 : ℝ) := fun t ht =>
      lt_of_lt_of_le hu ht.1
    have hmono_int : ∫ t in Set.Icc u (u + 2 * δ),
          Real.exp (-2 * δ) * S_ap q a u * (lam * K (lam * (t - (u + δ)))) ≤
        ∫ t in Set.Ioi (0 : ℝ), S_ap q a t * (lam * K (lam * (t - (u + δ)))) := by
      calc
        ∫ t in Set.Icc u (u + 2 * δ),
            Real.exp (-2 * δ) * S_ap q a u * (lam * K (lam * (t - (u + δ))))
            ≤ ∫ t in Set.Icc u (u + 2 * δ),
                S_ap q a t * (lam * K (lam * (t - (u + δ)))) := by
              refine setIntegral_mono_on ((hIntK.mono_set hsub).const_mul _)
                (hIntS.mono_set hsub) measurableSet_Icc fun t ht => ?_
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hlam.le (K_nonneg _))
              have hpsi : psiAP q a (Real.exp u) ≤ psiAP q a (Real.exp t) :=
                psiAP_mono q a (Real.exp_le_exp.mpr ht.1)
              have hexp_le : Real.exp (-2 * δ) * Real.exp (-u) ≤ Real.exp (-t) := by
                rw [← Real.exp_add]
                exact Real.exp_le_exp.mpr (by linarith [ht.2])
              unfold S_ap
              calc
                Real.exp (-2 * δ) * (Real.exp (-u) * psiAP q a (Real.exp u))
                    = (Real.exp (-2 * δ) * Real.exp (-u)) * psiAP q a (Real.exp u) := by ring
                _ ≤ Real.exp (-t) * psiAP q a (Real.exp u) :=
                      mul_le_mul_of_nonneg_right hexp_le (psiAP_nonneg q a _)
                _ ≤ Real.exp (-t) * psiAP q a (Real.exp t) :=
                      mul_le_mul_of_nonneg_left hpsi (Real.exp_nonneg _)
        _ ≤ ∫ t in Set.Ioi (0 : ℝ), S_ap q a t * (lam * K (lam * (t - (u + δ)))) := by
              refine setIntegral_mono_set hIntS
                (Eventually.of_forall fun t => mul_nonneg (S_ap_nonneg q a t)
                  (mul_nonneg hlam.le (K_nonneg _)))
                (LE.le.eventuallyLE hsub)
    have hlhs_eval : ∫ t in Set.Icc u (u + 2 * δ),
          Real.exp (-2 * δ) * S_ap q a u * (lam * K (lam * (t - (u + δ)))) =
        Real.exp (-2 * δ) * S_ap q a u * I_A := by
      rw [integral_const_mul]
      congr 1
      have h1 : Set.Icc u (u + 2 * δ) = Set.Icc ((u + δ) - δ) ((u + δ) + δ) := by
        congr 1 <;> ring
      rw [h1, integral_K_Icc_shift hlam (u + δ) δ, show -lam * δ = -(lam * δ) by ring, hlamδ]
    rw [hlhs_eval] at hmono_int
    have hstrict : Real.exp (-2 * δ) * S_ap q a u * I_A <
        Real.exp (-2 * δ) * (c + eps) * I_A := lt_of_le_of_lt hmono_int hlt
    have hpos_fac : 0 < Real.exp (-2 * δ) * I_A := mul_pos (Real.exp_pos _) hIA_pos
    have hstrict' : S_ap q a u * (Real.exp (-2 * δ) * I_A) <
        (c + eps) * (Real.exp (-2 * δ) * I_A) := by linarith
    exact lt_of_mul_lt_mul_right hstrict' hpos_fac.le
  -- Lower bound: eventually c - eps < S_ap q a u
  have hlower : ∀ᶠ u : ℝ in atTop, c - eps < S_ap q a u := by
    have hδ_lim : Tendsto (fun δ : ℝ => Real.exp (2 * δ) * (c - eps)) (𝓝 0) (𝓝 (c - eps)) := by
      have hc1 : Continuous (fun δ : ℝ => Real.exp (2 * δ) * (c - eps)) := by fun_prop
      simpa using hc1.tendsto 0
    obtain ⟨δ, hδpos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ Real.exp (2 * δ) * (c - eps) < c - eps / 2 := by
      have hev := hδ_lim.eventually (Iio_mem_nhds (by linarith : c - eps < c - eps / 2))
      obtain ⟨ρ, hρpos, hρ⟩ := Metric.eventually_nhds_iff.mp hev
      refine ⟨ρ / 2, by linarith, hρ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    obtain ⟨A, hApos, hA⟩ : ∃ A : ℝ, 0 < A ∧
        C₀ * (M - ∫ w in Set.Icc (-A) A, K w) < (eps / 4) * M := by
      have hlim_diff : Tendsto (fun A : ℝ => C₀ * (M - ∫ w in Set.Icc (-A) A, K w))
          atTop (𝓝 0) := by
        simpa [M] using (tendsto_const_nhds (x := C₀)).mul
          ((tendsto_const_nhds (x := M)).sub tendsto_setIntegral_Icc_K)
      have hev := hlim_diff.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (eps / 4) * M))
      obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp hev
      exact ⟨max A₀ 1, by positivity, hA₀ (max A₀ 1) (le_max_left _ _)⟩
    let lam : ℝ := A / δ
    have hlam : 0 < lam := div_pos hApos hδpos
    have hlamδ : lam * δ = A := div_mul_cancel₀ A hδpos.ne'
    have hlim := (wiener_ikehara_lim_u q ha hlam).comp
      (tendsto_atTop_add_const_right atTop (-δ) tendsto_id)
    have hthresh : (c - eps / 4) * M < c * M := by nlinarith
    filter_upwards [eventually_gt_atTop (2 * δ), hlim.eventually (Ioi_mem_nhds hthresh)]
      with u hu hgt
    let v : ℝ := u - δ
    have hIntK_full : Integrable (fun t : ℝ => lam * K (lam * (t - v))) := by
      have h1 := (integrable_K_affine hlam v).const_mul (2 : ℝ)⁻¹
      refine h1.congr (Eventually.of_forall fun t => ?_)
      dsimp only
      have hsym : K (lam * (v - t)) = K (lam * (t - v)) := by
        have : lam * (v - t) = -(lam * (t - v)) := by ring
        rw [this, K_neg]
      rw [hsym]; ring
    have hIntK_tot : ∫ t : ℝ, lam * K (lam * (t - v)) = M := by
      rw [integral_const_mul, integral_sub_right_eq_self (μ := volume) (fun s => K (lam * s)) v,
        Measure.integral_comp_mul_left K lam, smul_eq_mul, abs_of_pos (inv_pos.mpr hlam)]
      field_simp [hlam.ne']
      rfl
    have hIntS_Ioi : IntegrableOn (fun t : ℝ => S_ap q a t * (lam * K (lam * (t - v))))
        (Set.Ioi (0 : ℝ)) := by
      refine (hIntK_full.integrableOn.const_mul C₀).mono' ?_ ?_
      · exact ((measurable_S_ap q a).mul (continuous_const.mul
          (continuous_K.comp (continuous_const.mul (continuous_id.sub continuous_const)))).measurable).aestronglyMeasurable
      · filter_upwards with t
        rw [Real.norm_of_nonneg (mul_nonneg (S_ap_nonneg q a t)
          (mul_nonneg hlam.le (K_nonneg _)))]
        exact mul_le_mul_of_nonneg_right (S_ap_le q a t) (mul_nonneg hlam.le (K_nonneg _))
    let sA : Set ℝ := Set.Icc (u - 2 * δ) u
    have hsA_sub : sA ⊆ Set.Ioi (0 : ℝ) := fun t ht => by
      simp only [sA, Set.mem_Icc] at ht
      simp only [Set.mem_Ioi]; linarith
    have hsplit : ∫ t in Set.Ioi (0 : ℝ), S_ap q a t * (lam * K (lam * (t - v))) =
        (∫ t in sA, S_ap q a t * (lam * K (lam * (t - v)))) +
        (∫ t in Set.Ioi (0 : ℝ) \ sA, S_ap q a t * (lam * K (lam * (t - v)))) := by
      rw [← setIntegral_union disjoint_sdiff_self_right (measurableSet_Ioi.diff measurableSet_Icc)
        (hIntS_Ioi.mono_set hsA_sub) (hIntS_Ioi.mono_set Set.sdiff_subset),
        Set.union_sdiff_cancel hsA_sub]
    -- Bound part 1 (on sA)
    have hpart1 : ∫ t in sA, S_ap q a t * (lam * K (lam * (t - v))) ≤
        Real.exp (2 * δ) * S_ap q a u * M := by
      calc
        ∫ t in sA, S_ap q a t * (lam * K (lam * (t - v)))
            ≤ ∫ t in sA, Real.exp (2 * δ) * S_ap q a u * (lam * K (lam * (t - v))) := by
              refine setIntegral_mono_on (hIntS_Ioi.mono_set hsA_sub)
                (hIntK_full.integrableOn.const_mul _) measurableSet_Icc fun t ht => ?_
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hlam.le (K_nonneg _))
              have hpsi : psiAP q a (Real.exp t) ≤ psiAP q a (Real.exp u) :=
                psiAP_mono q a (Real.exp_le_exp.mpr ht.2)
              have hexp_le : Real.exp (-t) ≤ Real.exp (2 * δ) * Real.exp (-u) := by
                rw [← Real.exp_add]
                exact Real.exp_le_exp.mpr (by linarith [ht.1])
              unfold S_ap
              calc
                Real.exp (-t) * psiAP q a (Real.exp t)
                    ≤ Real.exp (-t) * psiAP q a (Real.exp u) :=
                      mul_le_mul_of_nonneg_left hpsi (Real.exp_nonneg _)
                _ ≤ (Real.exp (2 * δ) * Real.exp (-u)) * psiAP q a (Real.exp u) :=
                      mul_le_mul_of_nonneg_right hexp_le (psiAP_nonneg q a _)
                _ = Real.exp (2 * δ) * (Real.exp (-u) * psiAP q a (Real.exp u)) := by ring
        _ = Real.exp (2 * δ) * S_ap q a u * ∫ t in sA, lam * K (lam * (t - v)) :=
              integral_const_mul _ _
        _ ≤ Real.exp (2 * δ) * S_ap q a u * M := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_nonneg _) (S_ap_nonneg q a u))
              rw [← hIntK_tot]
              exact setIntegral_le_integral hIntK_full
                (Eventually.of_forall fun t => mul_nonneg hlam.le (K_nonneg _))
    -- Bound part 2 (on Ioi 0 \ sA)
    have hpart2 : ∫ t in Set.Ioi (0 : ℝ) \ sA, S_ap q a t * (lam * K (lam * (t - v))) ≤
        C₀ * (M - ∫ w in Set.Icc (-A) A, K w) := by
      have hcomp_sA : ∫ t in sAᶜ, lam * K (lam * (t - v)) =
          M - ∫ w in Set.Icc (-A) A, K w := by
        have hunion := setIntegral_union (disjoint_compl_right : Disjoint sA sAᶜ)
          measurableSet_Icc.compl hIntK_full.integrableOn hIntK_full.integrableOn
        rw [Set.union_compl_self, setIntegral_univ, hIntK_tot] at hunion
        have hsA_eval : ∫ t in sA, lam * K (lam * (t - v)) = ∫ w in Set.Icc (-A) A, K w := by
          have h1 : sA = Set.Icc (v - δ) (v + δ) := by dsimp [sA, v]; congr 1 <;> ring
          rw [h1, integral_K_Icc_shift hlam v δ, show -lam * δ = -(lam * δ) by ring, hlamδ]
        linarith
      calc
        ∫ t in Set.Ioi (0 : ℝ) \ sA, S_ap q a t * (lam * K (lam * (t - v)))
            ≤ ∫ t in Set.Ioi (0 : ℝ) \ sA, C₀ * (lam * K (lam * (t - v))) := by
              refine setIntegral_mono_on (hIntS_Ioi.mono_set Set.sdiff_subset)
                (hIntK_full.integrableOn.const_mul C₀) (measurableSet_Ioi.diff measurableSet_Icc)
                fun t _ => mul_le_mul_of_nonneg_right (S_ap_le q a t)
                  (mul_nonneg hlam.le (K_nonneg _))
        _ = C₀ * ∫ t in Set.Ioi (0 : ℝ) \ sA, lam * K (lam * (t - v)) :=
              integral_const_mul _ _
        _ ≤ C₀ * ∫ t in sAᶜ, lam * K (lam * (t - v)) := by
              refine mul_le_mul_of_nonneg_left ?_ hC₀.le
              refine setIntegral_mono_set hIntK_full.integrableOn
                (Eventually.of_forall fun t => mul_nonneg hlam.le (K_nonneg _))
                (LE.le.eventuallyLE fun t ht => ht.2)
        _ = C₀ * (M - ∫ w in Set.Icc (-A) A, K w) := by rw [hcomp_sA]
    have hgt' : (c - eps / 4) * M <
        ∫ t in Set.Ioi (0 : ℝ), S_ap q a t * (lam * K (lam * (t - v))) := by
      simpa [v, sub_eq_add_neg] using hgt
    have hcomb : (c - eps / 2) * M < Real.exp (2 * δ) * S_ap q a u * M := by
      linarith [hsplit, hpart1, hpart2, hA]
    have hstep : Real.exp (2 * δ) * (c - eps) * M < Real.exp (2 * δ) * S_ap q a u * M :=
      lt_trans (mul_lt_mul_of_pos_right hδ hM) hcomb
    have hpos_fac : 0 < Real.exp (2 * δ) * M := mul_pos (Real.exp_pos _) hM
    have hstep' : (c - eps) * (Real.exp (2 * δ) * M) < S_ap q a u * (Real.exp (2 * δ) * M) := by
      linarith
    exact lt_of_mul_lt_mul_right hstep' hpos_fac.le
  -- Combine upper and lower bounds
  obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp hupper
  obtain ⟨U₂, hU₂⟩ := eventually_atTop.mp hlower
  refine ⟨max U₁ U₂, fun u hu => ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [hU₂ u (le_trans (le_max_right _ _) hu)]
  · linarith [hU₁ u (le_trans (le_max_left _ _) hu)]

private lemma tendsto_psiAP_div (q : ℕ) [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun x : ℝ => psiAP q a x / x) atTop (𝓝 ((q.totient : ℝ)⁻¹)) := by
  have h1 := (tendsto_S_ap q ha).comp Real.tendsto_log_atTop
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  unfold S_ap
  simp only [Function.comp_apply, Real.exp_neg, Real.exp_log hx, inv_mul_eq_div]

end PNTInAP

open MeasureTheory Filter Topology ArithmeticFunction
open scoped Classical

/-! ### Existence of a prime congruent to 47 modulo 27720 in a window near p/2 -/

lemma exists_prime_47_mod_27720 :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → p ≠ 2 →
      ∃ u : ℕ, u.Prime ∧ u % 27720 = 47 ∧ 47 * p < 100 * u ∧ 2 * u ≤ p := by
  haveI : NeZero (27720 : ℕ) := ⟨by decide⟩
  let a : ZMod 27720 := (47 : ZMod 27720)
  have ha : IsUnit a := by
    rw [show a = ((47 : ℕ) : ZMod 27720) from rfl, ZMod.isUnit_iff_coprime]
    decide
  set c : ℝ := ((27720 : ℕ).totient : ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (by decide : 0 < 27720))
  have hpsi := tendsto_psiAP_div 27720 ha
  have hpsi_half : ∀ᶠ x : ℝ in atTop, (c - c / 100) * (x / 2) ≤ psiAP 27720 a (x / 2) := by
    have hcomp := hpsi.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hcomp.eventually (Ioi_mem_nhds (by linarith : c - c / 100 < c))] with x hx hgt
    have h1 := (le_div_iff₀ (by linarith : (0 : ℝ) < x / 2)).mp (le_of_lt hgt)
    exact h1
  have hpsi_lo : ∀ᶠ x : ℝ in atTop,
      psiAP 27720 a (47 * x / 100) ≤ (c + c / 100) * (47 * x / 100) := by
    have hcomp := hpsi.comp
      ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 47)).atTop_div_const
        (by norm_num : (0 : ℝ) < 100))
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hcomp.eventually (Iio_mem_nhds (by linarith : c < c + c / 100))] with x hx hlt
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 47 * x / 100)).mp (le_of_lt hlt)
  have hsmall_err : ∀ᶠ x : ℝ in atTop,
      2 * Real.sqrt (x / 2) * Real.log (x / 2) + Real.log x < (c / 1000) * x := by
    have hlo : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ (1 / 4 : ℝ)) :=
      isLittleO_log_rpow_atTop (by norm_num)
    have hbd := hlo.bound (show (0 : ℝ) < c / 4000 by positivity)
    filter_upwards [hbd, eventually_ge_atTop (16 : ℝ)] with x hx hx16
    have hxpos : 0 < x := by linarith
    have hxlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hxr_nonneg : 0 ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg hxpos.le _
    rw [Real.norm_of_nonneg hxlog_nonneg, Real.norm_of_nonneg hxr_nonneg] at hx
    have hlog_half : Real.log (x / 2) ≤ Real.log x :=
      Real.log_le_log (by linarith) (by linarith)
    have hsqrt_half : Real.sqrt (x / 2) ≤ Real.sqrt x :=
      Real.sqrt_le_sqrt (by linarith)
    have hsqrt_rpow : Real.sqrt x * x ^ (1 / 4 : ℝ) ≤ x := by
      have h1 : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
      rw [h1, ← Real.rpow_add hxpos]
      have h34 : (1 / 2 : ℝ) + 1 / 4 = 3 / 4 := by norm_num
      rw [h34]
      calc
        x ^ (3 / 4 : ℝ) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = x := Real.rpow_one x
    have hx_rpow_le : x ^ (1 / 4 : ℝ) ≤ x := by
      calc
        x ^ (1 / 4 : ℝ) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = x := Real.rpow_one x
    have hterm1 : 2 * Real.sqrt (x / 2) * Real.log (x / 2) ≤ (c / 2000) * x := by
      calc
        2 * Real.sqrt (x / 2) * Real.log (x / 2)
            ≤ 2 * Real.sqrt x * Real.log x := by
              nlinarith [Real.sqrt_nonneg (x / 2), Real.log_nonneg (by linarith : (1 : ℝ) ≤ x / 2)]
        _ ≤ 2 * Real.sqrt x * (c / 4000 * x ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left hx (by positivity)
        _ = (c / 2000) * (Real.sqrt x * x ^ (1 / 4 : ℝ)) := by ring
        _ ≤ (c / 2000) * x := mul_le_mul_of_nonneg_left hsqrt_rpow (by positivity)
    have hterm2 : Real.log x ≤ (c / 4000) * x :=
      hx.trans (mul_le_mul_of_nonneg_left hx_rpow_le (by positivity))
    have hcx : 0 < c * x := mul_pos hc hxpos
    nlinarith [hterm1, hterm2, hcx]
  have hall := (hpsi_half.and hpsi_lo).and
    (hsmall_err.and (eventually_ge_atTop (16 : ℝ)))
  obtain ⟨X, hX⟩ := eventually_atTop.mp hall
  refine ⟨max (⌈max X 16⌉₊ + 1) 100, fun p hpP hp hp2 => ?_⟩
  have hp100 : 100 ≤ p := le_trans (le_max_right _ _) hpP
  have hpX : X ≤ (p : ℝ) := by
    have h1 : max X 16 ≤ (⌈max X 16⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈max X 16⌉₊ : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (by have := le_trans (le_max_left _ _) hpP; omega :
        ⌈max X 16⌉₊ ≤ p)
    linarith [le_max_left X 16]
  obtain ⟨⟨hlo_ineq, hhi_ineq⟩, ⟨herr_ineq, hp16⟩⟩ := hX (p : ℝ) hpX
  have hpR : (100 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp100
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
  have hlogp : Real.log (p : ℝ) = Real.log (p : ℝ) := rfl
  have hdelta : (c / 1000) * (p : ℝ) ≤
      psiAP 27720 a ((p : ℝ) / 2) - psiAP 27720 a (47 * (p : ℝ) / 100) := by
    have hcoef : (c - c / 100) * ((p : ℝ) / 2) -
        (c + c / 100) * (47 * (p : ℝ) / 100) =
        (203 / 10000 : ℝ) * c * (p : ℝ) := by ring
    have hcp : 0 ≤ c * (p : ℝ) := mul_nonneg hc.le hp0
    have htarget : (c / 1000 : ℝ) * (p : ℝ) ≤ (203 / 10000 : ℝ) * c * (p : ℝ) := by
      nlinarith [hcp]
    have hlo_mem : (c - c / 100) * ((p : ℝ) / 2) ≤ psiAP 27720 a ((p : ℝ) / 2) := by
      simpa using hlo_ineq
    have hhi_mem : psiAP 27720 a (47 * (p : ℝ) / 100) ≤
        (c + c / 100) * (47 * (p : ℝ) / 100) := hhi_ineq
    nlinarith
  have herr_psi : psiAP 27720 a ((p : ℝ) / 2) - thetaAP 27720 a ((p : ℝ) / 2) ≤
      2 * Real.sqrt ((p : ℝ) / 2) * Real.log ((p : ℝ) / 2) :=
    psiAP_sub_thetaAP_le 27720 a (by linarith)
  have htheta_le : thetaAP 27720 a (47 * (p : ℝ) / 100) ≤
      psiAP 27720 a (47 * (p : ℝ) / 100) :=
    thetaAP_le_psiAP 27720 a _
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have htheta_gt : Real.log (p : ℝ) <
      thetaAP 27720 a ((p : ℝ) / 2) - thetaAP 27720 a (47 * (p : ℝ) / 100) := by
    have herr := herr_ineq
    linarith
  let S_p : Finset ℕ := (Finset.Ioc ⌊47 * (p : ℝ) / 100⌋₊ ⌊(p : ℝ) / 2⌋₊).filter
    (fun k : ℕ => k.Prime ∧ (k : ZMod 27720) = a)
  have htheta_diff : thetaAP 27720 a ((p : ℝ) / 2) - thetaAP 27720 a (47 * (p : ℝ) / 100) =
      ∑ k ∈ S_p, Real.log (k : ℝ) := by
    unfold thetaAP
    have hfle : ⌊47 * (p : ℝ) / 100⌋₊ ≤ ⌊(p : ℝ) / 2⌋₊ :=
      Nat.floor_mono (by linarith)
    have hdisj : Disjoint
        ((Finset.Ioc 0 ⌊47 * (p : ℝ) / 100⌋₊).filter (fun n : ℕ => n.Prime ∧ (n : ZMod 27720) = a))
        S_p := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have h1' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk1).1).2
      have h2' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk2).1).1
      omega
    have hunion :
        ((Finset.Ioc 0 ⌊47 * (p : ℝ) / 100⌋₊).filter (fun n : ℕ => n.Prime ∧ (n : ZMod 27720) = a)) ∪ S_p =
        (Finset.Ioc 0 ⌊(p : ℝ) / 2⌋₊).filter (fun n : ℕ => n.Prime ∧ (n : ZMod 27720) = a) := by
      ext k
      simp only [S_p, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro (⟨⟨h0, hle⟩, hp'⟩ | ⟨⟨hlt, hle⟩, hp'⟩)
        · exact ⟨⟨h0, le_trans hle hfle⟩, hp'⟩
        · exact ⟨⟨by omega, hle⟩, hp'⟩
      · rintro ⟨⟨h0, hle⟩, hp'⟩
        by_cases hle' : k ≤ ⌊47 * (p : ℝ) / 100⌋₊
        · exact Or.inl ⟨⟨h0, hle'⟩, hp'⟩
        · exact Or.inr ⟨⟨by omega, hle⟩, hp'⟩
    have hsum := Finset.sum_union hdisj (f := fun n : ℕ => Real.log (n : ℝ))
    rw [hunion] at hsum
    linarith
  have hsum_le : ∑ k ∈ S_p, Real.log (k : ℝ) ≤ (S_p.card : ℝ) * Real.log (p : ℝ) := by
    calc
      ∑ k ∈ S_p, Real.log (k : ℝ) ≤ ∑ _k ∈ S_p, Real.log (p : ℝ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hmem := Finset.mem_filter.mp hk
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hmem.2.1.pos
        have hkle : (k : ℝ) ≤ (p : ℝ) / 2 :=
          (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Ioc.mp hmem.1).2
        exact Real.log_le_log hkpos (by linarith)
      _ = (S_p.card : ℝ) * Real.log (p : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_pos : 0 < S_p.card := by
    by_contra hle0
    have hcard0 : S_p.card = 0 := by omega
    have hsum0 : ∑ k ∈ S_p, Real.log (k : ℝ) = 0 := by
      rw [Finset.card_eq_zero.mp hcard0]
      simp
    linarith
  obtain ⟨u, hu_mem⟩ := Finset.card_pos.mp hcard_pos
  have hmem := Finset.mem_filter.mp hu_mem
  have hioc := Finset.mem_Ioc.mp hmem.1
  have hu_mod : u % 27720 = 47 := by
    have hcast : ((u : ℕ) : ZMod 27720) = ((47 : ℕ) : ZMod 27720) := by
      simpa [a] using hmem.2.2
    have hmeq : u ≡ 47 [MOD 27720] := (ZMod.natCast_eq_natCast_iff u 47 27720).mp hcast
    simpa [Nat.ModEq] using hmeq
  have hlo_real : 47 * (p : ℝ) / 100 < (u : ℝ) := by
    exact (Nat.floor_lt (by positivity)).mp hioc.1
  have hhi_real : (u : ℝ) ≤ (p : ℝ) / 2 :=
    (Nat.le_floor_iff (by linarith)).mp hioc.2
  have hlo_nat : 47 * p < 100 * u := by
    have hreal : (47 * p : ℝ) < (100 * u : ℝ) := by linarith
    exact_mod_cast hreal
  have hhi_nat : 2 * u ≤ p := by
    have hreal : (2 * u : ℝ) ≤ (p : ℝ) := by linarith
    exact_mod_cast hreal
  exact ⟨u, hmem.2.1, hu_mod, hlo_nat, hhi_nat⟩
private lemma dvd_mul_factor {d m n : ℕ} (hcop : m.Coprime n) (hd : d ∣ m * n) :
    ∃ a b, a ∣ m ∧ b ∣ n ∧ d = a * b :=
  ⟨d.gcd m, d.gcd n, Nat.gcd_dvd_right d m, Nat.gcd_dvd_right d n,
    ((Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr hd).symm⟩

private lemma dvd_prime_mul_prime {q₁ q₂ a : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hne : q₁ ≠ q₂) (ha : a ∣ q₁ * q₂) : a = 1 ∨ a = q₁ ∨ a = q₂ ∨ a = q₁ * q₂ := by
  have hcop : q₁.Coprime q₂ := hq₁.coprime_iff_not_dvd.mpr fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq hq₁ hq₂).mp h)
  obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := dvd_mul_factor hcop ha
  rcases (Nat.dvd_prime hq₁).mp hd₁ with rfl | rfl <;>
    rcases (Nat.dvd_prime hq₂).mp hd₂ with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl (by simp)))
  · exact Or.inr (Or.inl (by simp))
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma K_quot_small_impossible (K m : ℕ) (hK : ∃ t : ℕ, K = 25410 * t + 43)
    (hm1 : 1 < m) (hmle : m ≤ 12) (hmdvd : m ∣ K) : False := by
  obtain ⟨t, rfl⟩ := hK
  interval_cases m <;> {
    have h0 := Nat.mod_eq_zero_of_dvd hmdvd
    omega
  }

private lemma N_quot_small_impossible (N m : ℕ) (hN : ∃ t : ℕ, N = 332640 * t + 563)
    (hm1 : 1 < m) (hmle : m ≤ 12) (hmdvd : m ∣ N) : False := by
  obtain ⟨t, rfl⟩ := hN
  interval_cases m <;> {
    have h0 := Nat.mod_eq_zero_of_dvd hmdvd
    omega
  }

private lemma divisors_33 (s : ℕ) (hs : s ∣ 33) : s = 1 ∨ s = 3 ∨ s = 11 ∨ s = 33 := by
  have h : s ∣ 3 * 11 := by simpa using hs
  exact dvd_prime_mul_prime (by norm_num : Nat.Prime 3) (by norm_num : Nat.Prime 11) (by norm_num) h

private lemma N_div_bound (N : ℕ) (hNform : ∃ t : ℕ, N = 332640 * t + 563)
    (b : ℕ) (hbpos : 0 < b) (hbdvd : b ∣ N) (hblt : b < N) : 13 * b ≤ N := by
  set q : ℕ := N / b with hqdef
  have hNpos : 0 < N := by
    obtain ⟨t, ht⟩ := hNform
    omega
  have hNq : N = b * q := by
    rw [hqdef]
    exact (Nat.mul_div_cancel' hbdvd).symm
  have hqpos : 0 < q := by
    rw [hqdef]
    exact Nat.div_pos (Nat.le_of_dvd hNpos hbdvd) hbpos
  have hqne1 : q ≠ 1 := by
    intro hq1
    rw [hq1, Nat.mul_one] at hNq
    omega
  have hqgt1 : 1 < q := by omega
  have hqdvdN : q ∣ N := ⟨b, by rw [hNq]; ring⟩
  by_contra hle
  have hle' : N < 13 * b := by omega
  have hrq : b * q < b * 13 := by
    calc b * q = N := hNq.symm
      _ < 13 * b := hle'
      _ = b * 13 := by ring
  have hqlt13 : q < 13 := (Nat.mul_lt_mul_left hbpos).mp hrq
  have hqle12 : q ≤ 12 := by omega
  exact N_quot_small_impossible N q hNform hqgt1 hqle12 hqdvdN

private lemma four_not_dvd_six_mul_odd (N : ℕ) (hNodd : Odd N) : ¬ 4 ∣ 6 * N := by
  intro h4
  obtain ⟨c, hc⟩ := h4
  have hXodd : Odd (3 * N) := Odd.mul ⟨1, by norm_num⟩ hNodd
  obtain ⟨k, hk⟩ := hXodd
  have h : 2 * (3 * N) = 4 * c := by
    rw [show 2 * (3 * N) = 6 * N by ring, hc]
  omega

private lemma lemmaL (p u : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hu : u.Prime)
    (hu_mod : u % 27720 = 47) (h2u : 2 * u ≤ p) (h4p : 4 * p < 11 * u) :
    6 * u ∈ usedPrefix p (11 * u) := by
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hu_pos : 0 < u := hu.pos
  obtain ⟨t, ht⟩ : ∃ t : ℕ, u = 27720 * t + 47 := by
    refine ⟨u / 27720, ?_⟩
    have h := Nat.div_add_mod u 27720
    omega
  have huodd : Odd u := ⟨13860 * t + 23, by omega⟩
  set K0 : ℕ := (11 * u - 1) / 12 with hKdef
  have hnum : 11 * u - 1 = 12 * (25410 * t + 43) := by
    rw [ht]
    omega
  have hKval : K0 = 25410 * t + 43 := by
    rw [hKdef, hnum, Nat.mul_div_cancel_left _ (by norm_num : 0 < 12)]
  have hKmul : 12 * K0 = 11 * u - 1 := by
    rw [hKval]
    omega
  have hKpos : 0 < K0 := by omega
  have hKform : ∃ t' : ℕ, K0 = 25410 * t' + 43 := ⟨t, hKval⟩
  have hKmod3 : K0 % 3 = 1 := by
    obtain ⟨t', ht'⟩ := hKform
    omega
  have hKmod11 : K0 % 11 = 10 := by
    obtain ⟨t', ht'⟩ := hKform
    omega
  have hcop33K : Nat.Coprime 33 K0 := by
    have hK3ne : ¬ 3 ∣ K0 := by
      intro hd; have := Nat.mod_eq_zero_of_dvd hd; omega
    have hK11ne : ¬ 11 ∣ K0 := by
      intro hd; have := Nat.mod_eq_zero_of_dvd hd; omega
    have h3 : Nat.Coprime 3 K0 := (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 3)).mpr hK3ne
    have h11 : Nat.Coprime 11 K0 := (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 11)).mpr hK11ne
    rw [show (33 : ℕ) = 3 * 11 by norm_num]
    exact h3.mul_left h11
  have hK_div_bound : ∀ r : ℕ, 0 < r → r ∣ K0 → r < K0 → 13 * r ≤ K0 := by
    intro r hrpos hrdvd hrlt
    set q : ℕ := K0 / r with hqdef
    have hKq : K0 = r * q := by
      rw [hqdef]
      exact (Nat.mul_div_cancel' hrdvd).symm
    have hqpos : 0 < q := by
      rw [hqdef]
      exact Nat.div_pos (Nat.le_of_dvd hKpos hrdvd) hrpos
    have hqne1 : q ≠ 1 := by
      intro hq1
      rw [hq1, Nat.mul_one] at hKq
      omega
    have hqgt1 : 1 < q := by omega
    have hqdvdK : q ∣ K0 := ⟨r, by rw [hKq]; ring⟩
    by_contra hle
    have hle' : K0 < 13 * r := by omega
    have hrq : r * q < r * 13 := by
      calc r * q = K0 := hKq.symm
        _ < 13 * r := hle'
        _ = r * 13 := by ring
    have hqlt13 : q < 13 := (Nat.mul_lt_mul_left hrpos).mp hrq
    have hqle12 : q ≤ 12 := by omega
    exact K_quot_small_impossible K0 q hKform hqgt1 hqle12 hqdvdK
  have hu_ge : 47 ≤ u := by rw [ht]; omega
  have hchoose : (11 * u).choose 2 = 66 * u * K0 := by
    rw [Nat.choose_two_right]
    have h2 : 2 ∣ 12 * K0 := ⟨6 * K0, by ring⟩
    rw [show 11 * u - 1 = 12 * K0 by omega, Nat.mul_div_assoc (11 * u) h2]
    rw [show 12 * K0 = 2 * (6 * K0) by ring, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    ring
  have hdvd : 6 * u ∣ p * (11 * u).choose 2 := by
    rw [hchoose]
    refine ⟨11 * p * K0, ?_⟩
    ring
  refine mem_usedPrefix_of_all_lt_used p (11 * u) (6 * u) (by omega) (by omega) hdvd ?_
  intro d hdpos hdlt hddvd
  by_cases hpdiv : p ∣ d
  · obtain ⟨e, rfl⟩ := hpdiv
    have hepos : 0 < e := by
      by_contra h
      have he0 : e = 0 := by omega
      subst e
      simp at hdpos
    have helt3 : e < 3 := by nlinarith
    have he12 : e = 1 ∨ e = 2 := by omega
    rcases he12 with rfl | rfl
    · rw [mul_one]
      exact mono_prefix p (by omega : 2 ≤ 11 * u - 1) (p_mem_two p hp)
    · have hhalf := all_half_covered p (2 * p) (by have := hp.pos; omega)
      rw [show p * 2 = 2 * p by ring]
      exact mono_prefix p (by omega : 2 * (2 * p) ≤ 11 * u - 1) hhalf
  · have hcop : p.Coprime d := hp.coprime_iff_not_dvd.mpr hpdiv
    have hdC : d ∣ 66 * u * K0 := by
      rw [← hchoose]
      exact hcop.symm.dvd_of_dvd_mul_left hddvd
    by_cases hudiv : u ∣ d
    · obtain ⟨e, rfl⟩ := hudiv
      have hepos : 0 < e := by
        by_contra h
        have he0 : e = 0 := by omega
        subst e
        simp at hdpos
      have helt6 : e < 6 := by nlinarith
      interval_cases e
      · rw [mul_one]
        have hmem := odd_mem_add_one p u hpodd huodd
        exact mono_prefix p (by omega : u + 1 ≤ 11 * u - 1) hmem
      · have hmem := all_half_covered p (u * 2) (by omega)
        exact mono_prefix p (by omega : 2 * (u * 2) ≤ 11 * u - 1) hmem
      · have hodd3 : Odd (u * 3) := Odd.mul huodd (show Odd 3 from ⟨1, by norm_num⟩)
        have hmem := odd_mem_add_one p (u * 3) hpodd hodd3
        exact mono_prefix p (by omega : u * 3 + 1 ≤ 11 * u - 1) hmem
      · have hmem := all_half_covered p (u * 4) (by omega)
        exact mono_prefix p (by omega : 2 * (u * 4) ≤ 11 * u - 1) hmem
      · have hodd5 : Odd (u * 5) := Odd.mul huodd (show Odd 5 from ⟨2, by norm_num⟩)
        have hmem := odd_mem_add_one p (u * 5) hpodd hodd5
        exact mono_prefix p (by omega : u * 5 + 1 ≤ 11 * u - 1) hmem
    · have hcopu : u.Coprime d := hu.coprime_iff_not_dvd.mpr hudiv
      have hd66K : d ∣ 66 * K0 := by
        have h := hdC
        rw [show 66 * u * K0 = u * (66 * K0) by ring] at h
        exact hcopu.symm.dvd_of_dvd_mul_left h
      by_cases hodd : Odd d
      · have hmem := odd_mem_add_one p d hpodd hodd
        exact mono_prefix p (by omega : d + 1 ≤ 11 * u - 1) hmem
      · have hdeven : Even d := Nat.not_odd_iff_even.mp hodd
        by_cases hsmall : 2 * d ≤ 11 * u - 1
        · exact mono_prefix p hsmall (all_half_covered p d hdpos)
        · obtain ⟨a, ha⟩ := hdeven
          have hd2 : d = 2 * a := by omega
          rw [hd2] at hdlt hd66K ⊢
          have ha_dvd : a ∣ 33 * K0 := by
            have h66 : 2 * a ∣ 2 * (33 * K0) := by
              rw [show 2 * (33 * K0) = 66 * K0 by ring]
              exact hd66K
            exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp h66
          have ha_lt : a < 3 * u := by omega
          have ha_gt : 3 * K0 < a := by omega
          obtain ⟨s, r, hs33, hrK, hsa⟩ := dvd_mul_factor hcop33K ha_dvd
          have hscases := divisors_33 s hs33
          rcases hscases with rfl | rfl | rfl | rfl
          · have hrle : r ≤ K0 := Nat.le_of_dvd hKpos hrK
            rw [one_mul] at hsa
            exfalso
            omega
          · by_cases hrEq : r = K0
            · subst hrEq
              rw [mul_comm] at hsa
              exfalso
              omega
            · have hrlt : r < K0 := lt_of_le_of_ne (Nat.le_of_dvd hKpos hrK) hrEq
              have hrpos : 0 < r := Nat.pos_of_dvd_of_pos hrK hKpos
              have hbound := hK_div_bound r hrpos hrK hrlt
              rw [hsa] at ha_gt
              exfalso
              omega
          · by_cases hrEq : r = K0
            · subst hrEq
              rw [hsa] at ha_lt
              have h11 : 3 * u < 11 * K0 := by omega
              exfalso
              omega
            · have hrpos : 0 < r := Nat.pos_of_dvd_of_pos hrK hKpos
              have hrlt : r < K0 := lt_of_le_of_ne (Nat.le_of_dvd hKpos hrK) hrEq
              have hbound := hK_div_bound r hrpos hrK hrlt
              rw [hsa] at ha_gt
              exfalso
              omega
          · by_cases hrEq : r = K0
            · subst hrEq
              rw [hsa] at ha_lt
              have h33 : 3 * u < 33 * K0 := by omega
              exfalso
              omega
            · have hrpos : 0 < r := Nat.pos_of_dvd_of_pos hrK hKpos
              have hrlt : r < K0 := lt_of_le_of_ne (Nat.le_of_dvd hKpos hrK) hrEq
              have hbound := hK_div_bound r hrpos hrK hrlt
              rw [hsa] at ha_gt
              exfalso
              omega

lemma main_cover (p u : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hu : u.Prime)
    (hu_mod : u % 27720 = 47) (h47 : 47 * p < 100 * u) (h2u : 2 * u ≤ p) :
    6 * p ∈ usedPrefix p (12 * u) := by
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hu_pos : 0 < u := hu.pos
  obtain ⟨t, ht⟩ : ∃ t : ℕ, u = 27720 * t + 47 := by
    refine ⟨u / 27720, ?_⟩
    have h := Nat.div_add_mod u 27720
    omega
  have hu_ge : 47 ≤ u := by rw [ht]; omega
  have hp_ge : 11 < p := by nlinarith
  have h4p_11u : 4 * p < 11 * u := by nlinarith
  have h6u : 6 * u ∈ usedPrefix p (11 * u) :=
    lemmaL p u hp hp2 hu hu_mod h2u h4p_11u
  have huodd : Odd u := ⟨13860 * t + 23, by omega⟩
  set N : ℕ := 12 * u - 1 with hNdef
  have hNpos : 0 < N := by omega
  have hNodd : Odd N := ⟨6 * u - 1, by omega⟩
  have hNform : ∃ t' : ℕ, N = 332640 * t' + 563 := by
    refine ⟨t, ?_⟩
    rw [hNdef, ht]
    omega
  have hNmod4 : N % 4 = 3 := by
    obtain ⟨t', ht'⟩ := hNform
    omega
  have hNmod2 : N % 2 = 1 := by
    obtain ⟨t', ht'⟩ := hNform
    omega
  have hNmod3 : N % 3 = 2 := by
    obtain ⟨t', ht'⟩ := hNform
    omega
  have hNmod5 : N % 5 = 3 := by
    obtain ⟨t', ht'⟩ := hNform
    omega
  have hcop6N : Nat.Coprime 6 N := by
    have h2 : Nat.Coprime 2 N := by
      refine (Nat.prime_two.coprime_iff_not_dvd).mpr ?_
      intro h2d; have h0 := Nat.mod_eq_zero_of_dvd h2d; omega
    have h3 : Nat.Coprime 3 N := by
      refine (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 3)).mpr ?_
      intro h3d; have h0 := Nat.mod_eq_zero_of_dvd h3d; omega
    rw [show (6 : ℕ) = 2 * 3 by norm_num]
    exact h2.mul_left h3
  have hchoose : (12 * u).choose 2 = 6 * u * N := by
    rw [Nat.choose_two_right]
    have hX : (12 * u) * (12 * u - 1) = 2 * (6 * u * N) := by
      rw [hNdef]
      ring
    rw [hX, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  have hdvd : 6 * p ∣ p * (12 * u).choose 2 := by
    rw [hchoose]
    refine ⟨u * N, ?_⟩
    ring
  refine mem_usedPrefix_of_all_lt_used p (12 * u) (6 * p) (by omega) (by have := hp.pos; omega) hdvd ?_
  intro d hdpos hdlt hddvd
  by_cases hpdiv : p ∣ d
  · obtain ⟨e, rfl⟩ := hpdiv
    have hepos : 0 < e := by
      by_contra h
      have he0 : e = 0 := by omega
      subst e
      simp at hdpos
    have helt6 : e < 6 := by nlinarith
    interval_cases e
    · rw [mul_one]
      exact mono_prefix p (by omega : 2 ≤ 12 * u - 1) (p_mem_two p hp)
    · have hhalf := all_half_covered p (2 * p) (by have := hp.pos; omega)
      rw [show p * 2 = 2 * p by ring]
      exact mono_prefix p (by omega : 2 * (2 * p) ≤ 12 * u - 1) hhalf
    · have hodd3p : Odd (p * 3) := Odd.mul hpodd (show Odd 3 from ⟨1, by norm_num⟩)
      have hmem := odd_mem_add_one p (p * 3) hpodd hodd3p
      exact mono_prefix p (by omega : p * 3 + 1 ≤ 12 * u - 1) hmem
    · exfalso
      have h4' : p * 4 ∣ p * (6 * u * N) := by
        have h := hddvd
        rw [hchoose] at h
        exact h
      have h4uN : 4 ∣ 6 * u * N := (Nat.mul_dvd_mul_iff_left hp.pos).mp h4'
      have huNodd : Odd (u * N) := Odd.mul huodd hNodd
      have h4six : 4 ∣ 6 * (u * N) := by simpa [mul_assoc] using h4uN
      exact four_not_dvd_six_mul_odd (u * N) huNodd h4six
    · have hodd5p : Odd (p * 5) := Odd.mul hpodd (show Odd 5 from ⟨2, by norm_num⟩)
      have hmem := odd_mem_add_one p (p * 5) hpodd hodd5p
      exact mono_prefix p (by omega : p * 5 + 1 ≤ 12 * u - 1) hmem
  · have hcop : p.Coprime d := hp.coprime_iff_not_dvd.mpr hpdiv
    have hd6uN : d ∣ 6 * u * N := by
      rw [hchoose] at hddvd
      exact hcop.symm.dvd_of_dvd_mul_left hddvd
    by_cases hudiv : u ∣ d
    · obtain ⟨e, rfl⟩ := hudiv
      have hepos : 0 < e := by
        by_contra h
        have he0 : e = 0 := by omega
        subst e
        simp at hdpos
      have he_lt : 47 * e < 600 := by
        have h1 : 47 * (u * e) < 282 * p := by nlinarith
        have h2 : 282 * p < 600 * u := by nlinarith
        have h3 : 47 * (u * e) < 600 * u := lt_trans h1 h2
        have h3' : u * (47 * e) < u * 600 := by
          calc
            u * (47 * e) = 47 * (u * e) := by ring
            _ < 600 * u := h3
            _ = u * 600 := by ring
        exact (Nat.mul_lt_mul_left hu_pos).mp h3'
      have he_le12 : e ≤ 12 := by omega
      have he_dvd : e ∣ 6 * N := by
        have h := hd6uN
        rw [show 6 * u * N = u * (6 * N) by ring] at h
        exact Nat.dvd_of_mul_dvd_mul_left hu_pos h
      have he_cases : e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨
          e = 7 ∨ e = 8 ∨ e = 9 ∨ e = 10 ∨ e = 11 ∨ e = 12 := by omega
      rcases he_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [mul_one]
        have hmem := odd_mem_add_one p u hpodd huodd
        exact mono_prefix p (by omega : u + 1 ≤ 12 * u - 1) hmem
      · have hmem := all_half_covered p (u * 2) (by omega)
        exact mono_prefix p (by omega : 2 * (u * 2) ≤ 12 * u - 1) hmem
      · have hodd3 : Odd (u * 3) := Odd.mul huodd (show Odd 3 from ⟨1, by norm_num⟩)
        have hmem := odd_mem_add_one p (u * 3) hpodd hodd3
        exact mono_prefix p (by omega : u * 3 + 1 ≤ 12 * u - 1) hmem
      · exfalso
        exact four_not_dvd_six_mul_odd N hNodd he_dvd
      · have hodd5 : Odd (u * 5) := Odd.mul huodd (show Odd 5 from ⟨2, by norm_num⟩)
        have hmem := odd_mem_add_one p (u * 5) hpodd hodd5
        exact mono_prefix p (by omega : u * 5 + 1 ≤ 12 * u - 1) hmem
      · rw [show u * 6 = 6 * u by ring]
        exact mono_prefix p (by omega : 11 * u ≤ 12 * u - 1) h6u
      · have hodd7 : Odd (u * 7) := Odd.mul huodd (show Odd 7 from ⟨3, by norm_num⟩)
        have hmem := odd_mem_add_one p (u * 7) hpodd hodd7
        exact mono_prefix p (by omega : u * 7 + 1 ≤ 12 * u - 1) hmem
      · exfalso
        have h8 : 8 ∣ 6 * N := he_dvd
        have h4 : 4 ∣ 6 * N := dvd_trans (by norm_num : 4 ∣ 8) h8
        exact four_not_dvd_six_mul_odd N hNodd h4
      · have hodd9 : Odd (u * 9) := Odd.mul huodd (show Odd 9 from ⟨4, by norm_num⟩)
        have hmem := odd_mem_add_one p (u * 9) hpodd hodd9
        exact mono_prefix p (by omega : u * 9 + 1 ≤ 12 * u - 1) hmem
      · exfalso
        have h5 : 5 ∣ 6 * N := dvd_trans (by norm_num : 5 ∣ 10) he_dvd
        have h5N : 5 ∣ N := (by decide : Nat.Coprime 5 6).dvd_of_dvd_mul_left h5
        have h0 : N % 5 = 0 := Nat.mod_eq_zero_of_dvd h5N
        omega
      · have hodd11 : Odd (u * 11) := Odd.mul huodd (show Odd 11 from ⟨5, by norm_num⟩)
        have hmem := odd_mem_add_one p (u * 11) hpodd hodd11
        exact mono_prefix p (by omega : u * 11 + 1 ≤ 12 * u - 1) hmem
      · exfalso
        have h4 : 4 ∣ 6 * N := dvd_trans (by norm_num : 4 ∣ 12) he_dvd
        exact four_not_dvd_six_mul_odd N hNodd h4
    · have hcopu : u.Coprime d := hu.coprime_iff_not_dvd.mpr hudiv
      have hd6N : d ∣ 6 * N := by
        have h := hd6uN
        rw [show 6 * u * N = u * (6 * N) by ring] at h
        exact hcopu.symm.dvd_of_dvd_mul_left h
      obtain ⟨a, b, ha6, hbN, hdab⟩ := dvd_mul_factor hcop6N hd6N
      have ha_cases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 6 := by
        have ha6' : a ∣ 2 * 3 := by simpa using ha6
        rcases dvd_prime_mul_prime (by norm_num : Nat.Prime 2) (by norm_num : Nat.Prime 3) (by norm_num) ha6' with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (by simpa using h)))
      by_cases hbEq : b = N
      · subst hbEq
        have hNu : 5 * p + 1 < 12 * u := by nlinarith [h47, hp_ge]
        have hNgt5p : 5 * p < N := by
          rw [hNdef]
          omega
        have ha1 : a = 1 := by
          rcases ha_cases with rfl | rfl | rfl | rfl
          · rfl
          · rw [hdab] at hdlt; exfalso; omega
          · rw [hdab] at hdlt; exfalso; omega
          · rw [hdab] at hdlt; exfalso; omega
        subst ha1
        rw [one_mul] at hdab
        rw [hdab]
        exact odd_three_mod_four_mem p N hpodd hNmod4
      · have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hbN hNpos
        have hblt : b < N := lt_of_le_of_ne (Nat.le_of_dvd hNpos hbN) hbEq
        have hbound := N_div_bound N hNform b hbpos hbN hblt
        have h13 : 13 * b ≤ 12 * u - 1 := by
          simpa [hNdef] using hbound
        have hb_lt_u : b < u := by
          by_contra hle
          have hub : u ≤ b := by omega
          have h12 : 12 * u ≤ 12 * b := Nat.mul_le_mul_left 12 hub
          omega
        have hd_lt6u : d < 6 * u := by
          rw [hdab]
          rcases ha_cases with rfl | rfl | rfl | rfl
          · rw [one_mul]; omega
          · omega
          · omega
          · omega
        have h2d : 2 * d ≤ 12 * u - 1 := by omega
        exact mono_prefix p h2d (all_half_covered p d hdpos)

end OMA_A309387_R2_H3

theorem OMA.solution : OMA.R_oeis_a309387_R2.H3 := by
  obtain ⟨P, hP⟩ := OMA_A309387_R2_H3.exists_prime_47_mod_27720
  refine ⟨P, ?_⟩
  intro p q hpP hp hp2 hq hq2 hqp h2p hdiv h6pq
  obtain ⟨u, hu, hu_mod, h47, h2u⟩ := hP p hpP hp hp2
  have hmain := OMA_A309387_R2_H3.main_cover p u hp hp2 hu hu_mod h47 h2u
  have hle : 12 * u ≤ q - 1 := by
    have h1 : 12 * u ≤ 6 * p := by nlinarith
    have h2 : 6 * p ≤ q - 1 := by omega
    omega
  have hfinal := OMA_A309387_R2_H3.mono_prefix p hle hmain
  rw [show p * 6 = 6 * p by ring]
  exact hfinal
