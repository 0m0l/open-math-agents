import FormalConjectures.Wikipedia.MontgomeryPairCorrelationConjecture

-- Reduction MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.R2 of Montgomery's GUE pair correlation conjecture for zeta zeros
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R2

open MontgomeryPairCorrelationConjecture Filter
-- Support and monotonicity lemmas from @Cameron-Lyons, reduction R1.
theorem finite_support_analyticOrder_riemannZeta {S : Set ℂ} (hS : Bornology.IsBounded S) :
    (S ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite := by
  refine hS.finite_riemannZeta_zeros.subset (fun s ⟨hsS, hs_supp⟩ ↦ ⟨hsS, ?_⟩)
  by_contra hnz
  exact hs_supp (Complex.analyticOrderNatAt_eq_zero_of_ne_zero hnz)

theorem zeroCountOn_riemannZeta_mono {A B : Set ℂ} (hAB : A ⊆ B) (hB : Bornology.IsBounded B) :
    Complex.zeroCountOn riemannZeta A ≤ Complex.zeroCountOn riemannZeta B := by
  have hfinB := finite_support_analyticOrder_riemannZeta hB
  have hfinA : (A ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
    hfinB.subset (Set.inter_subset_inter_left _ hAB)
  have hfinDiff : ((B \ A) ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
    hfinB.subset (Set.inter_subset_inter_left _ Set.sdiff_subset)
  have hunion : B = A ∪ (B \ A) := (Set.union_sdiff_cancel hAB).symm
  unfold Complex.zeroCountOn
  conv_rhs => rw [hunion]
  rw [finsum_mem_union' disjoint_sdiff_self_right hfinA hfinDiff]
  omega

theorem criticalStrip_isBounded (T : ℝ) :
    Bornology.IsBounded {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc 0 T} := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  refine ⟨1 + max T 0, fun s ⟨hre, him0, himT⟩ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm := Complex.norm_le_abs_re_add_abs_im s
  have habs_re : |s.re| = 1 / 2 := by rw [hre]; norm_num
  have habs_im : |s.im| = s.im := abs_of_pos him0
  have him_le : s.im ≤ max T 0 := le_trans himT (le_max_left T 0)
  linarith

theorem finite_ordinate_support (T : ℝ) :
    ({γ ∈ Set.Ioc 0 T |
      MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ ≠ 0}).Finite := by
  let φ : ℝ → ℂ := fun γ ↦ (1 / 2 : ℂ) + Complex.I * (γ : ℂ)
  have hφ_inj : Function.Injective φ := by
    intro γ₁ γ₂ h
    have him := congrArg Complex.im h
    simpa [φ] using him
  have hfin_zeros := (criticalStrip_isBounded T).finite_riemannZeta_zeros
  have himg_sub : φ '' {γ ∈ Set.Ioc 0 T |
        MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ ≠ 0} ⊆
      {s ∈ {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc 0 T} | riemannZeta s = 0} := by
    rintro s ⟨γ, ⟨hγ_Ioc, hγ_mult⟩, rfl⟩
    refine ⟨⟨by simp [φ], by simpa [φ] using hγ_Ioc⟩, ?_⟩
    by_contra hnz
    exact hγ_mult
      (MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity_eq_zero_of_ne_zero hnz)
  exact (hfin_zeros.subset himg_sub).of_finite_image hφ_inj.injOn

theorem finite_mul_ordinate_support (T : ℝ) (g : ℝ → ℕ) :
    (Set.Ioc 0 T ∩
      Function.support
        (fun γ ↦ MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ * g γ)).Finite := by
  refine (finite_ordinate_support T).subset (fun γ ⟨hγ_Ioc, hγ_supp⟩ ↦ ⟨hγ_Ioc, ?_⟩)
  intro hzero
  apply hγ_supp
  simp [hzero]

theorem finsum_ordinate_le {T : ℝ} {g₁ g₂ : ℝ → ℕ}
    (hle : ∀ γ ∈ Set.Ioc 0 T, g₁ γ ≤ g₂ γ) :
    (∑ᶠ γ ∈ Set.Ioc 0 T,
        MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ * g₁ γ) ≤
      (∑ᶠ γ ∈ Set.Ioc 0 T,
        MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ * g₂ γ) := by
  let d : ℝ → ℕ := fun γ ↦ g₂ γ - g₁ γ
  have hfin₁ := finite_mul_ordinate_support T g₁
  have hfin_d := finite_mul_ordinate_support T d
  have heq : (∑ᶠ γ ∈ Set.Ioc 0 T,
        MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ * g₂ γ) =
      (∑ᶠ γ ∈ Set.Ioc 0 T,
        (MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ * g₁ γ +
         MontgomeryPairCorrelationConjecture.zetaCriticalZeroMultiplicity γ * d γ)) := by
    refine finsum_mem_congr rfl (fun γ hγ ↦ ?_)
    rw [← mul_add, Nat.add_sub_of_le (hle γ hγ)]
  rw [heq, finsum_mem_add_distrib' hfin₁ hfin_d]
  omega

theorem guePairKernel_continuous :
    Continuous MontgomeryPairCorrelationConjecture.guePairKernel := by
  unfold MontgomeryPairCorrelationConjecture.guePairKernel
  exact continuous_const.sub ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2)


lemma grow {s t : ℝ} (hs : s ≤ t) (g : ℝ → ℕ) :
    (∑ᶠ x ∈ Set.Ioc 0 s, zetaCriticalZeroMultiplicity x * g x) ≤
    (∑ᶠ x ∈ Set.Ioc 0 t, zetaCriticalZeroMultiplicity x * g x) := by
  have sub : Set.Ioc 0 s ⊆ Set.Ioc 0 t := Set.Ioc_subset_Ioc_right hs
  have f := finite_mul_ordinate_support t g
  have d := f.subset (Set.inter_subset_inter_left _ (Set.sdiff_subset (t := Set.Ioc 0 s)))
  conv_rhs => rw [← Set.union_sdiff_cancel sub]
  rw [finsum_mem_union' disjoint_sdiff_self_right (finite_mul_ordinate_support s g) d]
  omega

lemma dilate {s t r a b : ℝ} (hs : Real.exp 1 ≤ s) (hst : s ≤ t) (hrt : t ≤ r*s)
    (ha : 0 < a) (hb : 0 < b) :
    (zetaPairCorrelationCount s a b : ℝ) / (s / (2*Real.pi)*Real.log s) ≤
      r^2*((zetaPairCorrelationCount t a (r*b) : ℝ) / (t / (2*Real.pi)*Real.log t)) := by
  have hs0 := (Real.exp_pos 1).trans_le hs
  have ht0 := hs0.trans_le hst
  have hr : 1 ≤ r := le_of_mul_le_mul_right (by rw [one_mul];exact hst.trans hrt) hs0
  have hr0 : 0 < r := by linarith
  have hlog : 1 ≤ Real.log s := by rwa [Real.le_log_iff_exp_le hs0]
  have hl : Real.log s ≤ Real.log t := Real.log_le_log hs0 hst
  have hu : Real.log t ≤ r*Real.log s := calc
    _ ≤ Real.log (r*s) := Real.log_le_log ht0 hrt
    _ = Real.log r + Real.log s := Real.log_mul hr0.ne' hs0.ne'
    _ ≤ _ := by nlinarith [Real.log_le_sub_one_of_pos hr0]
  have ls : 0 < Real.log s := by linarith
  have lt := ls.trans_le hl
  have c : zetaPairCorrelationCount s a b ≤ zetaPairCorrelationCount t a (r*b) := by
    unfold zetaPairCorrelationCount
    refine le_trans (finsum_ordinate_le ?_) (grow hst _)
    intro y _
    refine zeroCountOn_riemannZeta_mono ?_ ?_
    · rintro z ⟨he,⟨hz,hz'⟩,lo,hi⟩
      refine ⟨he,⟨hz,hz'.trans hst⟩,le_trans ?_ lo,hi.trans ?_⟩
      · exact div_le_div_of_nonneg_left (by positivity) ls hl
      · apply (div_le_div_iff₀ ls lt).mpr
        convert mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*Real.pi*b by positivity) using 1
        ring
    · exact (criticalStrip_isBounded t).subset (fun z hz => ⟨hz.1,hz.2.1⟩)
  have den : t/(2*Real.pi)*Real.log t ≤ r^2*(s/(2*Real.pi)*Real.log s) := calc
    _ ≤ (r*s)/(2*Real.pi)*(r*Real.log s) := by gcongr
    _ = _ := by ring
  rw [←mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  refine le_trans (mul_le_mul (Nat.cast_le.mpr c) den (by positivity) (by positivity)) ?_
  exact le_of_eq (by ring)

open Filter Finset

lemma blocks {u : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∑ i ∈ range n, u i) atTop (nhds l))
    (k : ℕ) (hk : 0 < k) :
    Tendsto (fun m : ℕ => (m:ℝ)⁻¹ * ∑ i ∈ Ico (k*m) ((k+1)*m), u i) atTop (nhds l) := by
  have aux (j : ℕ) (hj : 0 < j) :
      Tendsto (fun m : ℕ => (m:ℝ)⁻¹ * ∑ i ∈ range (j*m), u i) atTop (nhds (j*l)) := by
    have ht : Tendsto (fun m : ℕ => j*m) atTop atTop :=
      tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m hj) tendsto_id
    apply ((h.comp ht).const_mul (j:ℝ)).congr
    intro m
    simp only [Function.comp_apply,Nat.cast_mul,mul_inv_rev]
    have hj0 : (j:ℝ) ≠ 0 := by positivity
    field_simp
  have sub := (aux (k+1) (by omega)).sub (aux k hk)
  rw [show ((k+1 : ℕ):ℝ)*l-k*l=l by push_cast;ring] at sub
  apply sub.congr
  intro m
  rw [sum_Ico_eq_sub _ (Nat.mul_le_mul_right m (Nat.le_succ k)),mul_sub]

lemma block_const {k m : ℕ} (hm : 0 < m) (c : ℝ) :
    (m:ℝ)⁻¹ * (∑ _i ∈ Ico (k*m) ((k+1)*m), c) = c := by
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,add_mul,one_mul,Nat.add_sub_cancel_left,
    ←mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

lemma window (r : ℝ) (hr : 1 < r) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ t : ℝ in atTop,
      let m := ⌊t/((k:ℝ)+1)⌋₊
      0 < m ∧ Real.exp 1 ≤ (↑(k*m) : ℝ) ∧ (↑((k+1)*m) : ℝ) ≤ t ∧
        t ≤ (↑((k+2)*m) : ℝ) ∧ (↑((k+3)*m) : ℝ) ≤ r*(↑(k*m) : ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (3/(r-1))
  have hk0 : 0 < k := by
    have : (0:ℝ) < k := lt_trans (by apply div_pos <;> linarith) hk
    exact_mod_cast this
  have wk : (k:ℝ)+3 ≤ r*k := by
    have := (div_lt_iff₀ (by linarith : 0 < r-1)).mp hk
    nlinarith
  refine ⟨k,hk0,?_⟩
  have ht : Tendsto (fun t : ℝ => ⌊t/((k:ℝ)+1)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const (by positivity : 0 < (k:ℝ)+1))
  filter_upwards [ht.eventually (eventually_ge_atTop (k+1)),
    (tendsto_natCast_atTop_atTop.comp ht).eventually (eventually_ge_atTop (Real.exp 1)),
    eventually_ge_atTop (0:ℝ)] with t hm he ht0
  let m := ⌊t/((k:ℝ)+1)⌋₊
  change k+1 ≤ m at hm
  change Real.exp 1 ≤ (m:ℝ) at he
  have h1 : 0 < (k:ℝ)+1 := by positivity
  have h2 : (k:ℝ)+1 ≤ m := by exact_mod_cast hm
  have h3 : t < (m+1 : ℝ)*((k:ℝ)+1) := (div_lt_iff₀ h1).mp (Nat.lt_floor_add_one _)
  refine ⟨show 0 < m by omega,he.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left m hk0)),?_,?_,?_⟩
  · push_cast
    rw [mul_comm]
    exact (le_div_iff₀ h1).mp (Nat.floor_le (by positivity))
  · push_cast
    change t ≤ ((k:ℝ)+2)*m
    nlinarith
  · push_cast
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right wk (by positivity)

open Filter Finset
open scoped Topology

/-- Discrete Cesàro means control all real heights provided the parameter can
be dilated to compensate for the change of normalization. -/
lemma slide (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (F : ℝ → ℝ → ℝ) (J : ℝ → ℝ) (hc : Continuous J)
    (mono : ∀ {s t r y : ℝ}, Real.exp 1 ≤ s → s ≤ t → t ≤ r*s → 0 < y →
      F s y ≤ r^2*F t (r*y))
    (lim : ∀ y : ℝ, a < y →
      Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∑ i ∈ range n, F i y) atTop (𝓝 (J y))) :
    Tendsto (fun t => F t b) atTop (𝓝 (J b)) := by
  have hb := ha.trans hab
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have lo : ∀ᶠ r : ℝ in 𝓝 1, r^2*(J b-ε) < J (b/r) :=
    (show ContinuousAt (fun r : ℝ => J (b/r) - r^2*(J b-ε)) 1 by fun_prop (disch := norm_num)).eventually
      (lt_mem_nhds (show (0:ℝ) < J (b/1) - 1^2*(J b-ε) by simpa using hε))
      |>.mono (fun r h => sub_pos.mp h)
  have hi : ∀ᶠ r : ℝ in 𝓝 1, r^2*J (r*b) < J b+ε :=
    (show ContinuousAt (fun r : ℝ => r^2*J (r*b)) 1 by fun_prop (disch := norm_num)).eventually
      (gt_mem_nhds (show (1:ℝ)^2*J (1*b) < J b+ε by simpa using hε))
  have sep : ∀ᶠ r : ℝ in 𝓝 1, a < b/r :=
    (show ContinuousAt (fun r : ℝ => b/r) 1 by fun_prop (disch := norm_num)).eventually
      (lt_mem_nhds (show a < b/1 by simpa))
  have hR : ∀ᶠ r : ℝ in 𝓝[>] 1, 1 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hlo,hhi,hsep⟩ := (hR.and ((lo.and (hi.and sep)).filter_mono nhdsWithin_le_nhds)).exists
  change 1 < r at hr
  have hr0 : 0 < r := by linarith
  obtain ⟨k,hk,hw⟩ := window r hr
  have ht : Tendsto (fun t : ℝ => ⌊t/((k:ℝ)+1)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const (by positivity : 0 < (k:ℝ)+1))
  have low := (blocks (lim _ hsep) k hk).eventually_const_lt hlo
  have high := ((blocks (lim (r*b) (by nlinarith)) (k+2) (by omega)).const_mul (r^2)).eventually_lt_const hhi
  filter_upwards [hw,ht.eventually low,ht.eventually high] with t hW hl hu
  let m := ⌊t/((k:ℝ)+1)⌋₊
  obtain ⟨hm,hexp,hleft,hright,hrat⟩ := hW
  have htm : (↑(k*m):ℝ) ≤ t := le_trans
    (Nat.cast_le.mpr (Nat.mul_le_mul_right m (Nat.le_succ k))) hleft
  have htE := hexp.trans htm
  rw [Real.dist_eq,abs_lt]
  constructor
  · have hlow : r^2*(J b-ε) < r^2*F t b := by
      refine lt_of_lt_of_le hl ?_
      conv_rhs => rw [←block_const (k := k) (m := m) hm (r^2*F t b)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro i hi
      obtain ⟨hil,hiu⟩ := mem_Ico.mp hi
      have hl' : (↑(k*m):ℝ) ≤ i := Nat.cast_le.mpr hil
      have hi' : (i:ℝ) ≤ t := le_trans (Nat.cast_le.mpr hiu.le) hleft
      have ht' : t ≤ r*i := calc
        t ≤ (↑((k+2)*m):ℝ) := hright
        _ ≤ (↑((k+3)*m):ℝ) := Nat.cast_le.mpr (Nat.mul_le_mul_right m (by omega))
        _ ≤ r*(↑(k*m):ℝ) := hrat
        _ ≤ _ := mul_le_mul_of_nonneg_left hl' hr0.le
      simpa only [mul_div_cancel₀ _ hr0.ne'] using mono (hexp.trans hl') hi' ht' (div_pos hb hr0)
    linarith [lt_of_mul_lt_mul_left hlow (sq_nonneg r)]
  · have hupper : F t b < J b+ε := by
      refine lt_of_le_of_lt ?_ hu
      rw [←mul_assoc,mul_comm (r^2),mul_assoc,Finset.mul_sum]
      conv_lhs => rw [←block_const (k := k+2) (m := m) hm (F t b)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro i hi
      obtain ⟨hil,hiu⟩ := mem_Ico.mp hi
      exact mono htE (hright.trans (Nat.cast_le.mpr hil)) (le_trans (Nat.cast_le.mpr hiu.le)
        (hrat.trans (mul_le_mul_of_nonneg_left htm hr0.le))) hb
    linarith

open MontgomeryPairCorrelationConjecture Filter Finset

/-- Lower bound on the Cesàro averages over integer heights. -/
def H1 : Prop := RiemannHypothesis → ∀ a b : ℝ, 0 < a → a < b →
    ∀ L : ℝ, L < (∫ x in a..b, guePairKernel x) → ∀ᶠ n : ℕ in atTop,
      L < (n:ℝ)⁻¹ * ∑ i ∈ range n,
        (zetaPairCorrelationCount i a b : ℝ) / (((i:ℝ)/(2*Real.pi))*Real.log i)

/-- Matching upper bound on the same averages. -/
def H2 : Prop := RiemannHypothesis → ∀ a b : ℝ, 0 < a → a < b →
    ∀ U : ℝ, (∫ x in a..b, guePairKernel x) < U → ∀ᶠ n : ℕ in atTop,
      (n:ℝ)⁻¹ * (∑ i ∈ range n,
        (zetaPairCorrelationCount i a b : ℝ) / (((i:ℝ)/(2*Real.pi))*Real.log i)) < U

theorem necessary (h : type_of% @MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture) :
    H1 ∧ H2 := by
  constructor <;> intro rh a b ha hab
  · exact (tendsto_order.mp (((h rh a b ha hab).comp tendsto_natCast_atTop_atTop).cesaro)).1
  · exact (tendsto_order.mp (((h rh a b ha hab).comp tendsto_natCast_atTop_atTop).cesaro)).2

theorem main : H1 → H2 → type_of% @MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture := by
  intro h₁ h₂ rh a b ha hab
  refine slide a b ha hab
    (fun t y => (zetaPairCorrelationCount t a y : ℝ) / ((t/(2*Real.pi))*Real.log t))
    (fun y => ∫ x in a..y, guePairKernel x)
    (intervalIntegral.continuous_primitive (fun x y => guePairKernel_continuous.intervalIntegrable x y) a)
    (fun hs hst hrt hy => dilate hs hst hrt ha hy) ?_
  intro y hy
  exact tendsto_order.mpr ⟨h₁ rh a y ha hy,h₂ rh a y ha hy⟩

end OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R2
