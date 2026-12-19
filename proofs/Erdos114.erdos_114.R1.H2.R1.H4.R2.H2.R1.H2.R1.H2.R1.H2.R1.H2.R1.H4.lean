import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
open Complex renaming I → 𝒞,ofReal → 𝒠,exp → 𝒣,continuous_ofReal → 𝒤,ofReal_ne_zero → 𝒨,norm_real → 𝒱,ofReal_one → 𝒵,normSq_eq_norm_sq → 𝒺,ofRealCLM → 𝒼,isometry_ofReal → 𝒾,norm_exp_ofReal_mul_I → 𝓀,ofReal_pow → 𝓃,normSq_apply → 𝓇,ofReal_injective → 𝓍,mul_im → 𝓖,ofReal_re → 𝓙,continuous_im → 𝓥,mul_re → 𝓧,ofReal_sub → 𝓳,slitPlane → 𝓷,ofReal_im → 𝓸,nnnorm_exp_ofReal_mul_I → 𝓼,image_exp_Ioc_eq_sphere → 𝓽,ext → 𝔀,exp_add → 𝔂,one_re → 𝔆,cpow_nat_inv_pow → 𝔎,ofRealCLM_apply → 𝔓,exp_neg → 𝔳,sub_re → 𝔶,sub_im → 𝔷,one_im → 𝔸,add_re → 𝔹,add_im → 𝔺,imCLM → 𝕁,im → 𝕉,zero_im → 𝖙,sq_norm → 𝖚,re_sum → 𝖛,re_add_im → 𝖜,re → 𝖝,ofReal_neg → 𝖞,ofReal_cpow → 𝖟,norm_mul_exp_arg_mul_I → Ā,norm_I → ā,mem_slitPlane_iff → Ă,im_sum → ă,hasFPowerSeriesOnBall_of_differentiable_off_countable → Ą,exp_pi_mul_I → ą,exp_ne_zero → Ć,exp_im → ć,exp_conj → Ĉ,exists_continuousOn_pow_eq → ĉ,div_ofNat_re → Ċ,continuous_re → ċ,conj_re → Č,conj_im → č,abs_im_le_norm → Ď
open ENNReal renaming ofReal → 𝒜,ofReal_ne_top → 𝒪,ofReal_mul → 𝒰,ofReal_lt_top → 𝒶,inv_mul_cancel → 𝓄,mul_lt_top → 𝓎,ofReal_toReal → 𝓑,ofReal_pos → 𝓗,mul_ne_top → 𝓘,toReal_nonneg → 𝓣,tsum_set_one → 𝓨,ofReal_add → 𝓲,rpow_one → 𝓿,ofReal_inv_of_pos → 𝔉,ofReal_of_nonpos → 𝔌,ofReal_le_ofReal → 𝔍,toReal_ofReal → 𝔛,toReal_mono → 𝔣,inv_le_inv → 𝔧,coe_inv → 𝔲,tsum_mul_left → 𝖁,tsum_le_tsum → 𝖂,tsum_biUnion → 𝖃,tsum_add → 𝖄,toReal_pos → 𝖅,toReal_le_toReal → 𝖆,sum_le_tsum → 𝖇,recTopCoe → 𝖈,ofReal_tsum_of_nonneg → 𝖉,ofReal_one → 𝖊,ofReal_le_ofReal_iff → 𝖋,ofReal_coe_nnreal → 𝖌,limsup_const_mul_of_ne_top → 𝖍,liminf_const_mul_of_ne_zero_of_ne_top → 𝖎,le_tsum → 𝖏,le_div_iff_mul_le → 𝖐,inv_pos → 𝖑,inv_ne_top → 𝖒,inv_mul_le_iff → 𝖓,div_le_iff → 𝖔,continuous_ofReal → 𝖕,coe_ne_top → 𝖖,coe_lt_coe → 𝖗,add_le_add_iff_right → 𝖘
open Filter renaming mem_of_superset → 𝒴
open Filter.Eventually renaming of_forall → 𝓬
open Finset renaming range → 𝒳,mem_singleton → 𝓋,mem_range → 𝓌,mem_insert → 𝓏,finite_toSet → 𝓱,sum_subset → 𝔯,sum_congr → 𝔱,sum_pair → 𝔵,mem_coe → 𝔿,sup_le → 𝕄,sum_range_succ' → ē,sum_range_succ → Ĕ,sum_range_sub → ĕ,sum_mul → Ė,sum_le_sum → ė,sum_const → Ę,sum_add_distrib → ę,mem_filter → Ě,measurable_sum → ě,filter_true → Ĝ,card_empty → ĝ,analyticOnNhd_fun_sum → Ğ
open Fintype renaming card_le_of_injective → 𝔄,card_fin → 𝔭,card_coe → 𝔮
open Function renaming Injective → 𝒿,iterate_succ_apply → 𝓅,iterate_succ_apply' → 𝓓,comp_apply → 𝓔,uncurry → 𝓜,comp_def → 𝓶,support → 𝓻,iterate_zero_apply → 𝔃,Surjective → 𝔞,mem_support → 𝕽,iterate_one → 𝕾,Periodic → 𝕿
open Multiset renaming mem_toFinset → 𝒭,mem_map → 𝓊,prod_cons → 𝓰,map_cons → 𝓵,map_map → 𝓺,toFinset_card_le → 𝔇,mem_cons_of_mem → 𝔈,sum_replicate → 𝔑,mem_cons_self → 𝔒,induction_on → 𝔘,sum_map_sub → 𝔚,map_const' → 𝔝,card_map → 𝔦,map_id' → 𝔩,sum_le_card_nsmul → 𝕣,replicate → 𝕤,prod_zero → 𝕥,prod_eq_zero_iff → 𝕦,prod_eq_zero → 𝕧,mem_singleton → 𝕨,mem_of_mem_erase → 𝕩,mem_map_of_mem → 𝕪,mem_dedup → 𝕫,map_zero → 𝕬,map_congr → 𝕭,le_iff_count → 𝕮,ext → 𝕯,eq_replicate_card → 𝕰,eq_of_le_of_card_le → 𝕱,count_pos → 𝕲,count_map_eq_count → 𝕳,count_eq_zero_of_notMem → 𝕴,count_dedup → 𝕵,count_add → 𝕶,cons_erase → 𝕷,card_erase_of_mem → 𝕸,card_eq_one → 𝕹,card_cons → 𝕺,card_add → 𝕻,card → 𝕼
open MvPolynomial renaming eval → 𝒧,C → 𝒯,eval_C → 𝓠,X → 𝓹
open Nat renaming cast_ne_zero → 𝒷,lt_succ_self → 𝓂,sub_add_cancel → 𝓛,sub_le → 𝓾,strong_induction_on → 𝔢,cast_one → 𝔤,choose_zero_right → 𝔨,zero_le → 𝔪,lt_succ_of_le → 𝔾,lt_succ_iff → 𝕆,choose_self → 𝕇,cast_ofNat → 𝕈,sub_zero → 𝕏,sub_self → 𝕐,mul_succ → 𝕑,mul_one → 𝕓
open Polynomial renaming derivative → 𝒝,toFn → 𝒡,ofFn_degree_lt → 𝓈,resultant → 𝓐,ofFn_coeff_eq_zero_of_ge → 𝓩,ofFn_coeff_eq_val_of_lt → 𝓫,map_id → 𝓯,map_C → 𝓴,ofFinsupp → 𝔐,map_comp → 𝔗,map_mul → 𝔙,ofFn → 𝔥,sum_over_range' → 𝕗,nextCoeff → 𝕘,natDegree_add_C → 𝕙,natDegree → 𝕚,map_sub → 𝕛,map_add → 𝕝,induction_on' → 𝕞,eval_comp → 𝕟,derivative_eval → 𝕠,cauchyBound → 𝕡,C_1 → 𝕢
open Real renaming circleAverage → 𝒢,norm_eq_abs → 𝒩,volume_Icc → 𝒲,pi_pos → 𝒽,two_pi_pos → 𝓆,circleAverage_congr_sphere → 𝓒,sin → 𝓭,rpow_pos_of_pos → 𝓮,sqrt → 𝔅,circleAverage_fun_smul → 𝔋,exp → 𝔏,dist_eq → 𝔟,norm_of_nonneg → 𝔬,volume_Ioc → 𝕃,log_one → 𝕊
open Set renaming inter_subset_right → 𝒥,InjOn → 𝒦,inter_eq_self_of_subset_left → 𝒬,univ → 𝒸,mem_iUnion → 𝒹,inter_subset_left → 𝒻,image_mono → 𝓁,mem_ofPred_eq → 𝓉,Finite → 𝓚,mem_preimage → 𝓡,inter_iUnion → 𝓢,mem_univ → 𝓦,mapsTo_univ → 𝓪,disjoint_left → 𝔁,image_image → 𝔊,EqOn → 𝔔,univ_inter → 𝔕,Icc_union_Icc_eq_Icc → 𝔜,injOn_iff_injective → 𝔡,ncard_coe_finset → 𝔫,subset_univ → 𝕅,toFinite → 𝕎
open Set.Subset renaming antisymm → 𝔖


noncomputable section
section ParametricCircleIntegralBackport
open MeasureTheory Metric Set Filter
open scoped Real Topology Interval NNReal
variable {𝕜 E H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℂ E] [SMulCommClass 𝕜 ℂ E]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  {c : ℂ} {R : ℝ} {s : Set H} {bound : ℂ → ℝ}
section Aux
theorem aestronglyMeasurable_deriv_circleMap_smul {f : ℂ → E}
    (hf : AEStronglyMeasurable (f <| circleMap c R ·) (volume.restrict (Ι 0 (2 * π)))) :
    AEStronglyMeasurable (fun θ : ℝ ↦ deriv (circleMap c R) θ • f (circleMap c R θ))
      (volume.restrict (Ι 0 (2 * π))) := by
  have : Continuous (deriv (circleMap c R) ·) := by simp only [deriv_circleMap]; fun_prop
  exact this.aestronglyMeasurable.smul hf
theorem lipschitzOnWith_deriv_circleMap_smul {α : Type*} [PseudoEMetricSpace α]
    {t : Set α} {g : α → E} {θ b : ℝ} (hg : LipschitzOnWith ‖b‖₊ g t) :
    LipschitzOnWith ‖|R| * b‖₊ (fun x ↦ deriv (circleMap c R) θ • g x) t := by
  have := (lipschitzWith_smul (deriv (circleMap c R) θ)).comp_lipschitzOnWith hg
  refine this.weaken (le_of_eq ?_)
  ext
  simp [deriv_circleMap]
theorem norm_deriv_circleMap_smul_le {v : E} {θ b : ℝ} (h : ‖v‖ ≤ b) :
    ‖deriv (circleMap c R) θ • v‖ ≤ |R| * b := by
  rw [norm_smul, deriv_circleMap, norm_mul, norm_circleMap_zero, ā            , mul_one]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg R)
end Aux
theorem hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le
    {F : 𝕜 → ℂ → E} {F' : 𝕜 → ℂ → E} {x₀ : 𝕜} {s : Set 𝕜} (hs : s ∈ 𝓝 x₀)
    (hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun θ : ℝ ↦ F x (circleMap c R θ))
      (volume.restrict (Ι 0 (2 * π))))
    (hF_int : CircleIntegrable (F x₀) c R)
    (hF'_meas : AEStronglyMeasurable (fun θ : ℝ ↦ F' x₀ (circleMap c R θ))
      (volume.restrict (Ι 0 (2 * π))))
    (h_bound : ∀ z ∈ sphere c |R|, ∀ x ∈ s, ‖F' x z‖ ≤ bound z)
    (bound_integrable : CircleIntegrable bound c R)
    (h_diff : ∀ z ∈ sphere c |R|, ∀ x ∈ s, HasDerivAt (fun x ↦ F x z) (F' x z) x) :
    CircleIntegrable (F' x₀) c R ∧
      HasDerivAt (fun x ↦ ∮ z in C(c, R), F x z) (∮ z in C(c, R), F' x₀ z) x₀ := by
  rw [circleIntegrable_iff]
  exact intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun θ ↦ |R| * bound (circleMap c R θ)) hs
    (hF_meas.mono fun _ hx ↦ aestronglyMeasurable_deriv_circleMap_smul hx)
    ((circleIntegrable_iff R).mp hF_int) (aestronglyMeasurable_deriv_circleMap_smul hF'_meas)
    (.of_forall fun θ _ x hx ↦
      norm_deriv_circleMap_smul_le (h_bound _ (circleMap_mem_sphere' c R θ) x hx))
    (bound_integrable.const_mul _)
    (.of_forall fun θ _ x hx ↦ (h_diff _ (circleMap_mem_sphere' c R θ) x hx).const_smul _)
end ParametricCircleIntegralBackport
theorem Multiset.coe_toFinset {α : Type*} [DecidableEq α] (s : Multiset α) :
    (s.toFinset : Set α) = {a | a ∈ s} := by
  ext; simp
theorem Polynomial.natDegree_add_one {R : Type*} [Semiring R] {p : Polynomial R} :
    (p + 1).natDegree = p.natDegree := by
  rw [← 𝕢          , 𝕙                      ]
section
open Polynomial
open scoped MeasureTheory ENNReal
namespace EHP
def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}
def length (p : ℂ[X]) : ℝ≥0∞ := μH[1] (lemniscate p)
def model (n : ℕ) : ℂ[X] := X ^ n - 1
def extremalPolynomial (n : ℕ) (z₀ v : ℂ) : ℂ[X] := (X - C z₀) ^ n - C v
@[simp] theorem mem_lemniscate (p : ℂ[X]) (z : ℂ) :
    z ∈ lemniscate p ↔ ‖p.eval z‖ = 1 := Iff.rfl
end EHP
end
section
open Polynomial
open MeasureTheory
namespace EHP
def imaginaryPart (p : ℂ[X]) : ℝ[X] := 𝔐                 ⟨p.toFinsupp.coeff.mapRange 𝕉       (by simp)⟩
@[simp] theorem imaginaryPart_coeff (p : ℂ[X]) (j : ℕ) :
    (imaginaryPart p).coeff j = (p.coeff j).im := rfl
theorem imaginaryPart_natDegree_le (p : ℂ[X]) :
    (imaginaryPart p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [coeff_eq_zero_of_natDegree_lt hj]
theorem imaginaryPart_eval (p : ℂ[X]) (x : ℝ) :
    (imaginaryPart p).eval x = (p.eval (x : ℂ)).im := by
  rw [eval_eq_sum_range' ((imaginaryPart_natDegree_le p).trans_lt (𝓂             _)),
    eval_eq_sum_range]
  simp only [imaginaryPart_coeff, ă            , ← 𝓃              , 𝓖          , 𝓸             , 𝓙             , mul_zero, zero_add]
end EHP
end
section
open Polynomial
namespace EHP
def IsCriticalPoint (p : ℂ[X]) (ζ : ℂ) : Prop := p.derivative.eval ζ = 0
def criticalValues (p : ℂ[X]) : Set ℂ := p.eval '' {ζ | IsCriticalPoint p ζ}
theorem roots_derivative_add_dedup (p : ℂ[X]) (hp : p ≠ 0) (hn : 0 < p.natDegree)
    (hcrit : ∀ ζ : ℂ, p.derivative.IsRoot ζ → p.IsRoot ζ) :
    p.derivative.roots + p.roots.dedup = p.roots := by
  classical
  have hp' : p.derivative ≠ 0 := derivative_ne_zero.mpr hn.ne'
  apply 𝕯.mpr        
  intro ζ
  by_cases hζ : ζ ∈ p.roots
  · have hr : p.IsRoot ζ := (mem_roots hp).mp hζ
    rw [𝕶              , count_roots, 𝕵                ,
      if_pos hζ, count_roots, derivative_rootMultiplicity_of_root hr]
    have hm : 0 < p.rootMultiplicity ζ := by
      rw [← count_roots]
      exact 𝕲.mpr               hζ
    omega
  · have hζ' : ζ ∉ p.derivative.roots := by
      intro h
      exact hζ ((mem_roots hp).mpr (hcrit ζ ((mem_roots hp').mp h)))
    simp [hζ, hζ']
theorem eq_pow_of_critical_points_are_roots (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcrit : ∀ ζ : ℂ, p.derivative.IsRoot ζ → p.IsRoot ζ) :
    ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree := by
  classical
  have hsum := roots_derivative_add_dedup p hp.ne_zero hn hcrit
  have hcard := congrArg 𝕼          hsum
  rw [𝕻             ,
    ← (IsAlgClosed.splits p.derivative).natDegree_eq_card_roots,
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots,
    natDegree_derivative] at hcard
  have hone : p.roots.dedup.card = 1 := by omega
  obtain ⟨z₀, hz₀⟩ := 𝕹.mp                 hone
  have hroots : p.roots = 𝕤               p.roots.card z₀ := by
    apply 𝕰.mpr                      
    intro z hz
    have hd : z ∈ p.roots.dedup := 𝕫.mpr               hz
    rw [hz₀] at hd
    exact 𝕨.mp                   hd
  refine ⟨z₀, ?_⟩
  calc
    p = (p.roots.map fun z => X - C z).prod :=
      (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
    _ = (X - C z₀) ^ p.roots.card := by rw [hroots]; simp
    _ = (X - C z₀) ^ p.natDegree := by
      rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
theorem single_critical_value (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (v : ℂ) (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ → p.eval ζ = v) :
    ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree + C v := by
  have hq : (p - C v).Monic := by
    exact hp.sub_of_left ((degree_C_le).trans_lt (natDegree_pos_iff_degree_pos.mp hn))
  have hnq : 0 < (p - C v).natDegree := by simpa using hn
  have hc : ∀ ζ : ℂ, (p - C v).derivative.IsRoot ζ → (p - C v).IsRoot ζ := by
    intro ζ hζ
    have hpc : IsCriticalPoint p ζ := by simpa [IsCriticalPoint, IsRoot.def] using hζ
    simp [IsRoot.def, hv ζ hpc]
  obtain ⟨z₀, hz₀⟩ := eq_pow_of_critical_points_are_roots (p - C v) hq hnq hc
  refine ⟨z₀, ?_⟩
  simpa using (sub_eq_iff_eq_add.mp hz₀)
end EHP
end
section
open Polynomial
namespace EHP
theorem criticalValues_finite (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (criticalValues p).Finite := by
  apply 𝓚.image      
  simpa [IsCriticalPoint, IsRoot] using
    finite_setOfPred_isRoot (derivative_ne_zero.mpr hn.ne' : p.derivative ≠ 0)
theorem fiber_polynomial_ne_zero (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
    p - C w ≠ 0 := by
  apply ne_zero_of_natDegree_gt (n := 0)
  simpa only [natDegree_sub_C] using hn
theorem fiber_finite (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
    𝓚       {z : ℂ | p.eval z = w} := by
  simpa [IsRoot, sub_eq_zero] using finite_setOfPred_isRoot (fiber_polynomial_ne_zero p hn w)
end EHP
end
section
open Polynomial
open scoped MeasureTheory
namespace EHP
theorem lemniscate_comp_affine (p : ℂ[X]) (u a : ℂ) :
    lemniscate (p.comp (C u * X + C a)) =
      (fun z : ℂ => u * z + a) ⁻¹' lemniscate p := by
  ext z
  simp [lemniscate, 𝕟                ]
theorem length_comp_affine (p : ℂ[X]) {u : ℂ} (hu : ‖u‖ = 1) (a : ℂ) :
    length (p.comp (C u * X + C a)) = length p := by
  have hu₀ : u ≠ 0 := by
    intro h
    simp [h] at hu
  have hi : Isometry (fun z : ℂ => u * z + a) := by
    apply isometry_iff_dist_eq.mpr
    intro z w
    simp only [dist_eq_norm]
    calc
      ‖u * z + a - (u * w + a)‖ = ‖u * (z - w)‖ := by congr 1; ring
      _ = ‖z - w‖ := by rw [norm_mul, hu, one_mul]
  have hs : 𝔞                (fun z : ℂ => u * z + a) := by
    intro w
    refine ⟨(w - a) / u, ?_⟩
    field_simp
    ring
  unfold length
  rw [lemniscate_comp_affine, hi.hausdorffMeasure_preimage (Or.inr hs)]
  simp [hs.range_eq]
theorem length_comp_translate (p : ℂ[X]) (a : ℂ) :
    length (p.comp (X + C a)) = length p := by
  simpa using length_comp_affine p (u := 1) (by simp) a
theorem lemniscate_mul_unit (p : ℂ[X]) {v : ℂ} (hv : ‖v‖ = 1) :
    lemniscate (C v * p) = lemniscate p := by
  ext z
  simp [lemniscate, hv]
theorem length_mul_unit (p : ℂ[X]) {v : ℂ} (hv : ‖v‖ = 1) :
    length (C v * p) = length p := by
  unfold length
  rw [lemniscate_mul_unit p hv]
theorem length_extremalPolynomial (n : ℕ) (hn : 0 < n) (z₀ v : ℂ)
    (hv : ‖v‖ = 1) :
    length (extremalPolynomial n z₀ v) = length (model n) := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq v hn
  have hun : ‖u‖ ^ n = 1 := by
    rw [← norm_pow, hu, hv]
  have hu₁ : ‖u‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg u) hn.ne').mp hun
  have hpoly : (extremalPolynomial n z₀ v).comp (C u * X + C z₀) =
      C v * model n := by
    simp only [extremalPolynomial, sub_comp, pow_comp, X_comp, C_comp,
      add_sub_cancel_right, mul_pow, ← map_pow, hu, model]
    ring
  calc
    length (extremalPolynomial n z₀ v) =
        length ((extremalPolynomial n z₀ v).comp (C u * X + C z₀)) :=
      (length_comp_affine _ hu₁ _).symm
    _ = length (C v * model n) := by rw [hpoly]
    _ = length (model n) := length_mul_unit _ hv
end EHP
end
section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
theorem lemniscate_eq_preimage_sphere (p : ℂ[X]) :
    lemniscate p = p.eval ⁻¹' Metric.sphere (0 : ℂ) 1 := by
  ext z
  simp [lemniscate]
theorem isClosed_lemniscate (p : ℂ[X]) : IsClosed (lemniscate p) := by
  rw [lemniscate_eq_preimage_sphere]
  exact Metric.isClosed_sphere.preimage p.continuous
theorem isCompact_lemniscate (p : ℂ[X]) (hn : 0 < p.natDegree) :
    IsCompact (lemniscate p) := by
  rw [lemniscate_eq_preimage_sphere]
  exact (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isCompact_preimage
    (isCompact_sphere 0 1)
theorem hausdorffMeasure_unitCircle_le :
    μH[1] (Metric.sphere (0 : ℂ) 1) ≤ 𝒜           (2 * Real.pi) := by
  have h := (lipschitzWith_circleMap (0 : ℂ) 1).hausdorffMeasure_image_le
    (d := 1) (by positivity) (Set.Ioc (-Real.pi) Real.pi)
  have hf : circleMap (0 : ℂ) 1 = fun θ : ℝ => 𝒣        (θ * 𝒞     ) := by
    funext θ
    simp [circleMap]
  rw [hf, 𝓽                           ] at h
  simpa [hausdorffMeasure_real, 𝕃           , sub_neg_eq_add, two_mul] using h
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
theorem finiteAtFilter_preimage_of_nonzero_derivative
    (f : ℂ → ℂ) (a d : ℂ) (hf : HasStrictDerivAt f d a) (hd : d ≠ 0)
    (S : Set ℂ) (hS : μH[1] S < ⊤) :
    (μH[1] : Measure ℂ).FiniteAtFilter (𝓝[f ⁻¹' S] a) := by
  let g := hf.localInverse f d a hd
  have hg : HasStrictDerivAt g d⁻¹ (f a) := hf.to_localInverse hd
  obtain ⟨K, V, hV, hLip⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith
  refine ⟨g '' (V ∩ S), ?_, ?_⟩
  · rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [hf.eventually_left_inverse hd, hf.hasDerivAt.continuousAt.preimage_mem_nhds hV]
      with z hz hzV
    intro hzS
    exact ⟨f z, ⟨hzV, hzS⟩, hz⟩
  · have hmeasure := (hLip.mono (show V ∩ S ⊆ V from 𝒻                 )).hausdorffMeasure_image_le
      (d := 1) (by norm_num)
    apply hmeasure.trans_lt
    rw [𝓿            ]
    exact 𝓎               (by simp) ((measure_mono 𝒥                  ).trans_lt hS)
end EHP
end
section
open Polynomial Topology Filter
open scoped Topology
namespace EHP
theorem polynomial_isLocalHomeomorphOn_regular (p : ℂ[X]) :
    IsLocalHomeomorphOn p.eval (p.eval ⁻¹' (criticalValues p)ᶜ) := by
  intro z hz
  have hd : p.derivative.eval z ≠ 0 := by
    intro hzero
    exact hz ⟨z, hzero, rfl⟩
  let hf := (p.hasStrictDerivAt z).hasStrictFDerivAt_equiv hd
  exact ⟨hf.toOpenPartialHomeomorph p.eval, hf.mem_toOpenPartialHomeomorph_source, rfl⟩
theorem polynomial_isCoveringMapOn_regular (p : ℂ[X]) (hn : 0 < p.natDegree) :
    IsCoveringMapOn p.eval (criticalValues p)ᶜ := by
  have hclosed := (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isClosedMap
  apply hclosed.isCoveringMapOn_of_isLocalHomeomorphOn
  · intro w hw
    change 𝓚       {z : ℂ | p.eval z = w}
    exact fiber_finite p hn w
  · exact polynomial_isLocalHomeomorphOn_regular p
end EHP
end
section
open Polynomial
namespace EHP
theorem exists_local_power_coordinate (p : ℂ[X]) (hn : 0 < p.natDegree) (ζ : ℂ) :
    ∃ (m : ℕ) (φ : ℂ → ℂ) (b : ℂ),
      0 < m ∧ b ≠ 0 ∧ φ ζ = 0 ∧ HasStrictDerivAt φ b ζ ∧
      ∀ z, p.eval z = φ z ^ m + p.eval ζ := by
  classical
  let q : ℂ[X] := p - C (p.eval ζ)
  have hq : q ≠ 0 := by
    intro hq
    have hp : p = C (p.eval ζ) := sub_eq_zero.mp hq
    have hdeg := congrArg 𝕚                 hp
    rw [natDegree_C] at hdeg
    omega
  let m : ℕ := q.rootMultiplicity ζ
  have hm : 0 < m := (rootMultiplicity_pos hq).mpr (by simp [IsRoot, q])
  obtain ⟨g, hg, hgn⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq ζ
  have hgv : g.eval ζ ≠ 0 := by
    intro hz
    exact hgn (dvd_iff_isRoot.mpr hz)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (g.eval ζ) hm
  have hbne : b ≠ 0 := by
    intro h
    simp [h, hm.ne'] at hb
    exact hgv hb.symm
  let φ : ℂ → ℂ := fun z => (z - ζ) * b * ((g.eval z / g.eval ζ) ^ ((m : ℂ)⁻¹))
  have hroot := ((g.hasStrictDerivAt ζ).div_const (g.eval ζ)).cpow_const
    (c := (m : ℂ)⁻¹) (by simp [hgv, 𝓷             ])
  have hlinear : HasStrictDerivAt (fun z : ℂ => z - ζ) 1 ζ := by
    simpa using! (hasStrictDerivAt_id ζ).sub (hasStrictDerivAt_const ζ ζ)
  have hd : HasStrictDerivAt φ b ζ := by
    convert (hlinear.mul_const b).mul hroot using 1
    all_goals try with_reducible_and_instances rfl
    simp [hgv]
  refine ⟨m, φ, b, hm, hbne, by simp [φ], hd, ?_⟩
  intro z
  have he := congrArg (fun r : ℂ[X] => r.eval z) hg
  simp only [q, eval_sub, eval_C, eval_mul, eval_pow, eval_X] at he
  have hp : φ z ^ m = (z - ζ) ^ m * g.eval z := by
    dsimp [φ]
    rw [mul_pow, mul_pow, 𝔎                     _ hm.ne', hb]
    field_simp [hgv]
  rw [hp]
  exact sub_eq_iff_eq_add.mp he
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
theorem hausdorffMeasure_image_lt_top_of_strictDerivAt
    (f : ℂ → ℂ) (S : Set ℂ) (hcompact : IsCompact S)
    (hfinite : μH[1] S < ⊤)
    (hf : ∀ z ∈ S, ∃ d, HasStrictDerivAt f d z) :
    μH[1] (f '' S) < ⊤ := by
  have hlocal : LocallyLipschitzOn S f := by
    intro z hz
    obtain ⟨d, hd⟩ := hf z hz
    obtain ⟨K, V, hV, hLip⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hLip⟩
  obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact hcompact
  apply (hK.hausdorffMeasure_image_le (d := 1) (by norm_num)).trans_lt
  rw [𝓿            ]
  exact 𝓎               (by simp) hfinite
theorem complex_sqrt_of_nonneg (s : ℝ) (hs : 0 ≤ s) :
    (s : ℂ) ^ (2⁻¹ : ℂ) = (𝔅      s : ℂ) := by
  rw [Real.sqrt_eq_rpow, 𝖟                hs]
  norm_num
def radialBase (m : ℕ) (σ z : ℂ) : ℂ :=
  -(z ^ m) / 2 + σ * (1 - z ^ (2 * m) / 4) ^ (2⁻¹ : ℂ)
def radialArm (m : ℕ) (σ z : ℂ) : ℂ :=
  z * radialBase m σ z ^ ((m : ℂ)⁻¹)
theorem radialBase_real (m : ℕ) (σ : ℂ) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    radialBase m σ r = -(r : ℂ) ^ m / 2 +
      σ * (𝔅      (1 - r ^ (2 * m) / 4) : ℂ) := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hs : 0 ≤ 1 - r ^ (2 * m) / 4 := by linarith
  unfold radialBase
  rw [show (1 - (r : ℂ) ^ (2 * m) / 4) =
    ((1 - r ^ (2 * m) / 4 : ℝ) : ℂ) by push_cast; rfl,
    complex_sqrt_of_nonneg _ hs]
theorem radialBase_mem_slitPlane (m : ℕ) (σ : ℂ)
    (hσ : σ = 𝒞      ∨ σ = -𝒞     ) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    radialBase m σ r ∈ 𝓷              := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hs : 0 < 𝔅      (1 - r ^ (2 * m) / 4) :=
    Real.sqrt_pos.mpr (by linarith)
  rw [radialBase_real m σ r hr, Ă                       ]
  right
  rcases hσ with rfl | rfl <;> simpa [← 𝓃              ] using hs.ne'
theorem radialArm_hasStrictDerivAt (m : ℕ) (σ : ℂ)
    (hσ : σ = 𝒞      ∨ σ = -𝒞     ) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ d, HasStrictDerivAt (radialArm m σ) d (r : ℂ) := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hinner : (1 - (r : ℂ) ^ (2 * m) / 4) ∈ 𝓷              := by
    left
    simp only [𝔶          , 𝔆          , Ċ                  ,
      ← 𝓃              , 𝓙             ]
    linarith
  have hpow := (hasStrictDerivAt_id (r : ℂ)).pow (2 * m)
  have hroot := (hpow.div_const (4 : ℂ)).const_sub (1 : ℂ)
  have hroot' := hroot.cpow_const (c := (2⁻¹ : ℂ)) hinner
  have hb := (((hasStrictDerivAt_id (r : ℂ)).pow m).neg.div_const (2 : ℂ)).add
    (hroot'.const_mul σ)
  have hb' : ∃ d, HasStrictDerivAt (radialBase m σ) d (r : ℂ) := by
    exact ⟨_, hb⟩
  obtain ⟨d, hd⟩ := hb'
  have ha := hd.cpow_const (c := ((m : ℂ)⁻¹)) (radialBase_mem_slitPlane m σ hσ r hr)
  exact ⟨_, (hasStrictDerivAt_id (r : ℂ)).mul ha⟩
theorem radialArm_image_finite (m : ℕ) (σ : ℂ)
    (hσ : σ = 𝒞      ∨ σ = -𝒞     ) :
    μH[1] ((radialArm m σ) '' (𝒠           '' Set.Icc (0 : ℝ) 1)) < ⊤ := by
  apply hausdorffMeasure_image_lt_top_of_strictDerivAt
  · exact isCompact_Icc.image 𝒤                     
  · rw [𝒾.hausdorffMeasure_image                    (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, 𝒲           ]
  · rintro z ⟨r, hr, rfl⟩
    exact radialArm_hasStrictDerivAt m σ hσ r hr
theorem exists_radialArm_representation (m : ℕ) (hm : 0 < m) (z : ℂ)
    (hz : ‖z ^ m + 1‖ = 1) (hzbound : ‖z‖ ≤ 1) :
    ∃ σ u : ℂ, (σ = 𝒞      ∨ σ = -𝒞     ) ∧ u ^ m = 1 ∧
      z = u * radialArm m σ (‖z‖ : ℂ) := by
  let r : ℝ := ‖z‖
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨norm_nonneg _, hzbound⟩
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hsq : (𝔅      (1 - r ^ (2 * m) / 4)) ^ 2 =
      1 - r ^ (2 * m) / 4 := Real.sq_sqrt (by linarith)
  have hnorm := 𝒺                      (z ^ m)
  have hcircle := 𝒺                      (z ^ m + 1)
  rw [hz] at hcircle
  simp only [𝓇                , 𝔹          , 𝔺          , 𝔆          , 𝔸          ] at hcircle hnorm
  rw [norm_pow] at hnorm
  change (z ^ m).re * (z ^ m).re + (z ^ m).im * (z ^ m).im = (r ^ m) ^ 2 at hnorm
  have hre : (z ^ m).re = -(r ^ m) ^ 2 / 2 := by nlinarith
  have hpow : r ^ (2 * m) = (r ^ m) ^ 2 := by rw [Nat.mul_comm, pow_mul]
  have him : (z ^ m).im ^ 2 =
      (r ^ m * 𝔅      (1 - r ^ (2 * m) / 4)) ^ 2 := by
    rw [mul_pow, hsq, hpow]
    rw [hre] at hnorm
    nlinarith
  obtain ⟨σ, hσ, hbase⟩ : ∃ σ : ℂ, (σ = 𝒞      ∨ σ = -𝒞     ) ∧
      z ^ m = (r : ℂ) ^ m * radialBase m σ r := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with him | him
    · refine ⟨𝒞     , Or.inl rfl, ?_⟩
      rw [radialBase_real m 𝒞      r hr]
      apply 𝔀        <;> simp [𝓧          , 𝓖          , ← 𝓃              , hre, him]
      ring
    · refine ⟨-𝒞     , Or.inr rfl, ?_⟩
      rw [radialBase_real m (-𝒞     ) r hr]
      apply 𝔀        <;> simp [𝓧          , 𝓖          , ← 𝓃              , hre, him]
      ring
  have ha : (radialArm m σ r) ^ m = z ^ m := by
    rw [radialArm, mul_pow, 𝔎                     _ hm.ne']
    exact hbase.symm
  by_cases hz0 : z = 0
  · refine ⟨σ, 1, hσ, by simp, ?_⟩
    simp [hz0, radialArm]
  · have hane : radialArm m σ r ≠ 0 := by
      intro h
      rw [h, zero_pow hm.ne'] at ha
      exact pow_ne_zero _ hz0 ha.symm
    refine ⟨σ, z / radialArm m σ r, hσ, ?_, ?_⟩
    · rw [div_pow, ha, div_self (pow_ne_zero _ hz0)]
    · exact (div_mul_cancel₀ z hane).symm
theorem hausdorffMeasure_mul_image_lt_top (u : ℂ) (S : Set ℂ)
    (hS : μH[1] S < ⊤) : μH[1] ((fun z : ℂ => u * z) '' S) < ⊤ := by
  have hLip : LipschitzWith ‖u‖₊ (fun z : ℂ => u * z) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [dist_eq_norm, ← mul_sub]
  apply (hLip.hausdorffMeasure_image_le (d := 1) (by norm_num) S).trans_lt
  rw [𝓿            ]
  exact 𝓎               (by simp) hS
theorem power_curve_in_unitDisk_finite (m : ℕ) (hm : 0 < m) :
    μH[1] {z : ℂ | ‖z‖ ≤ 1 ∧ ‖z ^ m + 1‖ = 1} < ⊤ := by
  let A : Set ℂ := (radialArm m 𝒞      '' (𝒠           '' Set.Icc (0 : ℝ) 1)) ∪
    (radialArm m (-𝒞     ) '' (𝒠           '' Set.Icc (0 : ℝ) 1))
  have hA : μH[1] A < ⊤ := measure_union_lt_top
    (radialArm_image_finite m 𝒞      (Or.inl rfl))
    (radialArm_image_finite m (-𝒞     ) (Or.inr rfl))
  have hroots : 𝓚       {u : ℂ | u ^ m = 1} := by
    have hpoly : (X ^ m - 1 : ℂ[X]) ≠ 0 := by
      apply ne_zero_of_natDegree_gt (n := 0)
      simpa only [← C_1, natDegree_X_pow_sub_C] using hm
    simpa [IsRoot, sub_eq_zero] using finite_setOfPred_isRoot hpoly
  have hU : μH[1] (⋃ u ∈ {u : ℂ | u ^ m = 1}, (fun z => u * z) '' A) < ⊤ :=
    measure_biUnion_lt_top hroots (fun u _ => hausdorffMeasure_mul_image_lt_top u A hA)
  apply lt_of_le_of_lt (measure_mono ?_) hU
  rintro z ⟨hzbound, hz⟩
  obtain ⟨σ, u, hσ, hu, heq⟩ := exists_radialArm_representation m hm z hz hzbound
  refine 𝒹.mpr           ⟨u, 𝒹.mpr           ⟨hu, ?_⟩⟩
  refine ⟨radialArm m σ (‖z‖ : ℂ), ?_, heq.symm⟩
  have hmem : (‖z‖ : ℂ) ∈ 𝒠           '' Set.Icc (0 : ℝ) 1 :=
    ⟨‖z‖, ⟨norm_nonneg _, hzbound⟩, rfl⟩
  rcases hσ with rfl | rfl
  · exact Or.inl ⟨_, hmem, rfl⟩
  · exact Or.inr ⟨_, hmem, rfl⟩
theorem length_power_add_one_lt_top (m : ℕ) (hm : 0 < m) :
    length (X ^ m + 1 : ℂ[X]) < ⊤ := by
  have hn : 0 < (X ^ m + 1 : ℂ[X]).natDegree := by rw [show (X ^ m + 1 : ℂ[X]) = X ^ m + C 1 by simp, natDegree_X_pow_add_C]; exact hm
  apply (isCompact_lemniscate (X ^ m + 1) hn).measure_lt_top_of_nhdsWithin
  intro z hz
  by_cases hz0 : z = 0
  · subst z
    refine ⟨{z : ℂ | ‖z‖ ≤ 1 ∧ ‖z ^ m + 1‖ = 1}, ?_,
      power_curve_in_unitDisk_finite m hm⟩
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hzball
    intro hzcurve
    exact ⟨le_of_lt (by simpa using hzball), by simpa [lemniscate] using hzcurve⟩
  · have hderiv : (X ^ m + 1 : ℂ[X]).derivative.eval z ≠ 0 := by
      simpa [derivative_pow] using mul_ne_zero (𝒷.mpr             hm.ne' : (m : ℂ) ≠ 0)
        (pow_ne_zero (m - 1) hz0)
    have h := finiteAtFilter_preimage_of_nonzero_derivative
      (X ^ m + 1 : ℂ[X]).eval z ((X ^ m + 1 : ℂ[X]).derivative.eval z)
      ((X ^ m + 1 : ℂ[X]).hasStrictDerivAt z) hderiv (Metric.sphere 0 1)
      (hausdorffMeasure_unitCircle_le.trans_lt 𝒶                 )
    rwa [← lemniscate_eq_preimage_sphere] at h
theorem length_model_lt_top (m : ℕ) (hm : 0 < m) : length (model m) < ⊤ := by
  have h := length_extremalPolynomial m hm 0 (-1) (by norm_num)
  have heq : length (X ^ m + 1 : ℂ[X]) = length (model m) := by
    simpa [extremalPolynomial] using h
  rw [← heq]
  exact length_power_add_one_lt_top m hm
theorem length_power_add_unit_lt_top (m : ℕ) (hm : 0 < m) (v : ℂ) (hv : ‖v‖ = 1) :
    length (X ^ m + C v : ℂ[X]) < ⊤ := by
  have h := length_extremalPolynomial m hm 0 (-v) (by simpa using hv)
  have heq : length (X ^ m + C v : ℂ[X]) = length (model m) := by
    simpa [extremalPolynomial] using h
  rw [heq]
  exact length_model_lt_top m hm
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
theorem length_lt_top (p : ℂ[X]) (hn : 0 < p.natDegree) : length p < ⊤ := by
  apply (isCompact_lemniscate p hn).measure_lt_top_of_nhdsWithin
  intro ζ hζ
  obtain ⟨m, φ, b, hm, hb, hφ0, hφ, hnormal⟩ := exists_local_power_coordinate p hn ζ
  have hv : ‖p.eval ζ‖ = 1 := hζ
  have hfinite := length_power_add_unit_lt_top m hm (p.eval ζ) hv
  have heq : φ ⁻¹' lemniscate (X ^ m + C (p.eval ζ)) = lemniscate p := by
    ext z
    simp only [𝓡            , lemniscate, 𝓉             , eval_add, eval_pow,
      eval_X, eval_C]
    rw [hnormal z]
  have h := finiteAtFilter_preimage_of_nonzero_derivative φ ζ b hφ hb
    (lemniscate (X ^ m + C (p.eval ζ))) hfinite
  rwa [heq] at h
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace EHP
theorem exists_local_hausdorff_upper_bound (f : ℂ → ℂ) (x d : ℂ)
    (hf : HasStrictDerivAt f d x) (K : ℝ≥0) (hK : ‖d‖₊ < K) :
    ∃ U ∈ 𝓝 x, ∀ S ⊆ U, μH[1] (f '' S) ≤ (K : ℝ≥0∞) * μH[1] S := by
  obtain ⟨U, hU, hLip⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K
    (by simpa using hK)
  refine ⟨U, hU, fun S hS => ?_⟩
  simpa using (hLip.mono hS).hausdorffMeasure_image_le (d := 1) (by norm_num)
theorem exists_local_hausdorff_lower_bound (f : ℂ → ℂ) (x d : ℂ)
    (hf : HasStrictDerivAt f d x) (hd : d ≠ 0)
    (K : ℝ≥0) (hK : ‖d⁻¹‖₊ < K) :
    ∃ U ∈ 𝓝 x, ∀ S ⊆ U, μH[1] S ≤ (K : ℝ≥0∞) * μH[1] (f '' S) := by
  let g := hf.localInverse f d x hd
  have hg : HasStrictDerivAt g d⁻¹ (f x) := hf.to_localInverse hd
  obtain ⟨V, hV, hLip⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K
    (by simpa using hK)
  let U := {z | g (f z) = z} ∩ f ⁻¹' V
  have hU : U ∈ 𝓝 x := inter_mem (hf.eventually_left_inverse hd)
    (hf.hasDerivAt.continuousAt.preimage_mem_nhds hV)
  refine ⟨U, hU, fun S hS => ?_⟩
  have himage : f '' S ⊆ V := by
    rintro w ⟨z, hz, rfl⟩
    exact (hS hz).2
  have hinverse : g '' (f '' S) = S := by
    ext z
    constructor
    · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
      have hyinv : g (f y) = y := (hS hy).1
      rw [hyinv]
      exact hy
    · intro hz
      exact ⟨f z, ⟨z, hz, rfl⟩, (hS hz).1⟩
  have h := (hLip.mono himage).hausdorffMeasure_image_le (d := 1) (by norm_num)
  simpa [hinverse] using h
end EHP
end
section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace EHP
def imageLengthMeasure (f : ℂ → ℂ) (S : Set ℂ) : Measure ℂ :=
  Measure.map (fun z : S => (z : ℂ))
    ((μH[1] : Measure ℂ).comap (fun z : S => f z))
theorem imageLengthMeasure_apply (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hf : ContinuousOn f S) (hinj : 𝒦      f S)
    (A : Set ℂ) (hA : MeasurableSet A) :
    imageLengthMeasure f S A = μH[1] (f '' (A ∩ S)) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hemb : MeasurableEmbedding (fun z : S => f z) :=
    (hf.domRestrict.isClosedEmbedding (𝔡.mp                    hinj)).measurableEmbedding
  unfold imageLengthMeasure
  rw [Measure.map_apply measurable_subtype_coe hA, hemb.comap_apply]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨w, hwS⟩, hwA, rfl⟩
    exact ⟨w, ⟨hwA, hwS⟩, rfl⟩
  · rintro ⟨w, ⟨hwA, hwS⟩, rfl⟩
    exact ⟨⟨w, hwS⟩, hwA, rfl⟩
theorem imageLengthMeasure_le (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hinj : 𝒦      f S)
    (K : ℝ≥0) (hLip : LipschitzOnWith K f S) :
    imageLengthMeasure f S ≤ (K : ℝ≥0∞) • (μH[1] : Measure ℂ).restrict S := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [imageLengthMeasure_apply f S hS hLip.continuousOn hinj A hA,
    Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
  simpa using (hLip.mono (show A ∩ S ⊆ S from 𝒥                  )).hausdorffMeasure_image_le
    (d := 1) (by norm_num)
theorem imageLengthMeasure_absolutelyContinuous (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hinj : 𝒦      f S)
    (hf : ∀ z ∈ S, ∃ d, HasStrictDerivAt f d z) :
    imageLengthMeasure f S ≪ (μH[1] : Measure ℂ).restrict S := by
  have hlocal : LocallyLipschitzOn S f := by
    intro z hz
    obtain ⟨d, hd⟩ := hf z hz
    obtain ⟨K, V, hV, hLip⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hLip⟩
  obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact hS
  exact Measure.absolutelyContinuous_of_le_smul (imageLengthMeasure_le f S hS hinj K hK)
end EHP
end
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
theorem ennreal_le_coe_of_upper_bounds (a : ℝ≥0∞) (b : ℝ≥0)
    (h : ∀ K : ℝ≥0, b < K → a ≤ K) : a ≤ b := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  induction c using 𝖈              with
  | top => exact le_top
  | coe K => exact h K (𝖗.mp               hc)
theorem image_length_ratio_limit (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hf : ContinuousOn f S) (hinj : 𝒦      f S)
    (x d : ℂ) (hderiv : HasStrictDerivAt f d x) (hd : d ≠ 0)
    (hx : x ∈ ((μH[1] : Measure ℂ).restrict S).support)
    (L : ℝ≥0∞)
    (hlim : Tendsto (fun r : ℝ => imageLengthMeasure f S (closedBall x r) /
      ((μH[1] : Measure ℂ).restrict S) (closedBall x r)) (𝓝[>] 0) (𝓝 L)) :
    L = (‖d‖₊ : ℝ≥0∞) := by
  let μ := (μH[1] : Measure ℂ).restrict S
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfinite.ne
  have hpos (r : ℝ) (hr : 0 < r) : μ (closedBall x r) ≠ 0 := by
    exact ((Measure.mem_support_iff_forall x).mp hx _ (closedBall_mem_nhds x hr)).ne'
  have hupper : L ≤ (‖d‖₊ : ℝ≥0∞) := by
    apply ennreal_le_coe_of_upper_bounds
    intro K hK
    obtain ⟨U, hU, hbound⟩ := exists_local_hausdorff_upper_bound f x d hderiv K hK
    apply le_of_tendsto hlim
    filter_upwards [(eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with r hrU hrpos
    rw [𝖔               (hpos r hrpos) (measure_ne_top μ _)]
    rw [imageLengthMeasure_apply f S hS hf hinj _ isClosed_closedBall.measurableSet,
      Measure.restrict_apply isClosed_closedBall.measurableSet]
    exact hbound _ (𝒻.trans                  hrU)
  have hlower : L⁻¹ ≤ (‖d⁻¹‖₊ : ℝ≥0∞) := by
    apply ennreal_le_coe_of_upper_bounds
    intro K hK
    have hK0 : K ≠ 0 := (lt_of_le_of_lt zero_le hK).ne'
    obtain ⟨U, hU, hbound⟩ := exists_local_hausdorff_lower_bound f x d hderiv hd K hK
    have hlow : (K : ℝ≥0∞)⁻¹ ≤ L := by
      apply ge_of_tendsto hlim
      filter_upwards [(eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with r hrU hrpos
      apply (𝖐                      (Or.inl (hpos r hrpos))
        (Or.inl (measure_ne_top μ _))).mpr
      apply (𝖓                   (by exact_mod_cast hK0) (by simp)).mpr
      rw [imageLengthMeasure_apply f S hS hf hinj _ isClosed_closedBall.measurableSet,
        Measure.restrict_apply isClosed_closedBall.measurableSet]
      exact hbound _ (𝒻.trans                  hrU)
    simpa using 𝔧.mpr               hlow
  have hnorm : (‖d⁻¹‖₊ : ℝ≥0∞) = (‖d‖₊ : ℝ≥0∞)⁻¹ := by
    rw [nnnorm_inv, 𝔲            (by simpa using hd)]
  rw [hnorm] at hlower
  exact le_antisymm hupper (𝔧.mp               hlower)
theorem imageLengthMeasure_eq_withDensity
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hinj : 𝒦      f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) :
    imageLengthMeasure f S =
      ((μH[1] : Measure ℂ).restrict S).withDensity (fun z => (‖df z‖₊ : ℝ≥0∞)) := by
  let μ := (μH[1] : Measure ℂ).restrict S
  let ν := imageLengthMeasure f S
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfinite.ne
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hfiniteImage : μH[1] (f '' S) < ⊤ :=
    hausdorffMeasure_image_lt_top_of_strictDerivAt f S hS hfinite
      (fun z hz => ⟨df z, hderiv z hz⟩)
  let : IsFiniteMeasure ν := ⟨by
    change imageLengthMeasure f S 𝒸     < ⊤
    rw [imageLengthMeasure_apply f S hS hf hinj _ MeasurableSet.univ, 𝔕          ]
    exact hfiniteImage⟩
  have hrn : ν.rnDeriv μ =ᵐ[μ] fun z => (‖df z‖₊ : ℝ≥0∞) := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν μ, μ.support_mem_ae,
      ae_restrict_mem hS.measurableSet] with z hzlim hzsupport hzS
    exact image_length_ratio_limit f S hS hfinite hf hinj z (df z)
      (hderiv z hzS) (hdf z hzS) hzsupport _ hzlim
  have habs : ν ≪ μ := imageLengthMeasure_absolutelyContinuous f S hS hinj
    (fun z hz => ⟨df z, hderiv z hz⟩)
  have hmeasure : μ.withDensity (fun z => (‖df z‖₊ : ℝ≥0∞)) = ν :=
    (withDensity_congr_ae hrn.symm).trans (Measure.withDensity_rnDeriv_eq ν μ habs)
  exact hmeasure.symm
theorem hausdorffMeasure_image_eq_lintegral_deriv
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hinj : 𝒦      f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) :
    μH[1] (f '' S) = ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hmass := congrArg (fun ρ : Measure ℂ => ρ 𝒸    )
    (imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf).symm
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hmass
  rw [imageLengthMeasure_apply f S hS hf hinj _ MeasurableSet.univ, 𝔕          ] at hmass
  exact hmass.symm
theorem hausdorffMeasure_image_inter_eq_lintegral_deriv
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hinj : 𝒦      f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) (A : Set ℂ) (hA : MeasurableSet A) :
    μH[1] (f '' (A ∩ S)) =
      ∫⁻ z in A ∩ S, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hmass := congrArg (fun ρ : Measure ℂ => ρ A)
    (imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf)
  rw [imageLengthMeasure_apply f S hS hf hinj A hA, withDensity_apply _ hA,
    Measure.restrict_restrict hA] at hmass
  exact hmass
theorem lemniscate_image_length (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f df : ℂ → ℂ) (hinj : 𝒦      f (lemniscate p))
    (hderiv : ∀ z ∈ lemniscate p, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ lemniscate p, df z ≠ 0) :
    μH[1] (f '' lemniscate p) =
      ∫⁻ z in lemniscate p, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) :=
  hausdorffMeasure_image_eq_lintegral_deriv f df (lemniscate p)
    (isCompact_lemniscate p hn) (length_lt_top p hn) hinj hderiv hdf
end EHP
end
section
open Polynomial MeasureTheory Topology Filter
open scoped ENNReal NNReal Topology
namespace EHP
def inverseSpeed (p : ℂ[X]) (w : ℂ) : ℝ≥0∞ :=
  ∑' z : p.eval ⁻¹' {w}, (‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹
section Branches
variable {I : Type*} [TopologicalSpace I] (p : ℂ[X]) (e : Bundle.Trivialization I p.eval)
def inverseBranch (i : I) (w : ℂ) : ℂ := e.toOpenPartialHomeomorph.symm (w, i)
theorem eval_inverseBranch (i : I) (w : ℂ) (hw : w ∈ e.baseSet) :
    p.eval (inverseBranch p e i w) = w := e.proj_symm_apply' hw
theorem inverseBranch_injOn (i : I) : 𝒦      (inverseBranch p e i) e.baseSet := by
  intro w hw v hv heq
  simpa only [eval_inverseBranch p e i w hw, eval_inverseBranch p e i v hv]
    using congrArg p.eval heq
theorem inverseBranch_hasStrictDerivAt (i : I) (w : ℂ) (hw : w ∈ e.baseSet)
    (hregular : w ∉ criticalValues p) :
    HasStrictDerivAt (inverseBranch p e i)
      (p.derivative.eval (inverseBranch p e i w))⁻¹ w := by
  apply (p.hasStrictDerivAt (inverseBranch p e i w)).of_local_left_inverse
    (e.continuousAt_symm_prodMk_left hw)
  · intro hzero
    exact hregular ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w hw⟩
  · filter_upwards [e.open_baseSet.mem_nhds hw] with v hv
    exact eval_inverseBranch p e i v hv
theorem inverseBranch_derivative_ne_zero (i : I) (w : ℂ) (hw : w ∈ e.baseSet)
    (hregular : w ∉ criticalValues p) :
    (p.derivative.eval (inverseBranch p e i w))⁻¹ ≠ 0 := by
  apply inv_ne_zero
  intro hzero
  exact hregular ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w hw⟩
theorem preimage_eq_iUnion_inverseBranch (S : Set ℂ) (hS : S ⊆ e.baseSet) :
    p.eval ⁻¹' S = ⋃ i : I, inverseBranch p e i '' S := by
  ext z
  constructor
  · intro hz
    refine 𝒹.mpr           ⟨(e z).2, p.eval z, hz, ?_⟩
    exact e.symm_apply_mk_proj (e.mem_source.mpr (hS hz))
  · intro hz
    obtain ⟨i, w, hw, rfl⟩ := 𝒹.mp           hz
    simpa only [𝓡            , eval_inverseBranch p e i w (hS hw)] using hw
theorem inverseBranch_images_pairwiseDisjoint (S : Set ℂ) (hS : S ⊆ e.baseSet) :
    Pairwise (fun i j : I => Disjoint (inverseBranch p e i '' S) (inverseBranch p e j '' S)) := by
  intro i j hij
  apply 𝔁.mpr             
  rintro z ⟨w, hw, rfl⟩ ⟨v, hv, heq⟩
  have h := congrArg e heq
  change e (e.toOpenPartialHomeomorph.symm (v, j)) =
    e (e.toOpenPartialHomeomorph.symm (w, i)) at h
  rw [e.apply_symm_apply' (hS hv), e.apply_symm_apply' (hS hw)] at h
  exact hij (congrArg Prod.snd h).symm
theorem inverseSpeed_eq_tsum_branches (w : ℂ) (hw : w ∈ e.baseSet) :
    inverseSpeed p w =
      ∑' i : I, (‖p.derivative.eval (inverseBranch p e i w)‖₊ : ℝ≥0∞)⁻¹ := by
  exact ((e.preimageSingletonHomeomorph hw).toEquiv.symm.tsum_eq
    (fun z : p.eval ⁻¹' {w} => (‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹)).symm
end Branches
theorem measurableSet_image_inter_compact (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hf : ContinuousOn f S) (hinj : 𝒦      f S)
    (A : Set ℂ) (hA : MeasurableSet A) : MeasurableSet (f '' (A ∩ S)) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hemb : MeasurableEmbedding (fun z : S => f z) :=
    (hf.domRestrict.isClosedEmbedding (𝔡.mp                    hinj)).measurableEmbedding
  have himage : (fun z : S => f z) '' (Subtype.val ⁻¹' A) = f '' (A ∩ S) := by
    ext z
    constructor
    · rintro ⟨⟨w, hwS⟩, hwA, rfl⟩
      exact ⟨w, ⟨hwA, hwS⟩, rfl⟩
    · rintro ⟨w, ⟨hwA, hwS⟩, rfl⟩
      exact ⟨⟨w, hwS⟩, hwA, rfl⟩
  rw [← himage]
  exact hemb.measurableSet_image' (measurable_subtype_coe hA)
theorem inverse_length_inter_in_trivialization {I : Type*} [TopologicalSpace I] [Countable I]
    (p : ℂ[X]) (e : Bundle.Trivialization I p.eval) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤) (hbase : S ⊆ e.baseSet)
    (hregular : S ⊆ (criticalValues p)ᶜ) (A : Set ℂ) (hA : MeasurableSet A) :
    μH[1] (p.eval ⁻¹' (A ∩ S)) =
      ∫⁻ w in A ∩ S, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have hcont (i : I) : ContinuousOn (inverseBranch p e i) S :=
    e.continuousOn_symm_prodMk_left.mono hbase
  have hbranch (i : I) : μH[1] (inverseBranch p e i '' (A ∩ S)) =
      ∫⁻ w in A ∩ S, (‖p.derivative.eval (inverseBranch p e i w)‖₊ : ℝ≥0∞)⁻¹
        ∂(μH[1] : Measure ℂ) := by
    rw [hausdorffMeasure_image_inter_eq_lintegral_deriv _
      (fun w => (p.derivative.eval (inverseBranch p e i w))⁻¹) S hS hfinite
      ((inverseBranch_injOn p e i).mono hbase)
      (fun w hw => inverseBranch_hasStrictDerivAt p e i w (hbase hw) (hregular hw))
      (fun w hw => inverseBranch_derivative_ne_zero p e i w (hbase hw) (hregular hw)) A hA]
    apply setLIntegral_congr_fun (hA.inter hS.measurableSet)
    intro w hw
    have hd : p.derivative.eval (inverseBranch p e i w) ≠ 0 := by
      intro hzero
      exact hregular hw.2 ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w (hbase hw.2)⟩
    dsimp only
    rw [nnnorm_inv, 𝔲            (by simpa using hd)]
  rw [preimage_eq_iUnion_inverseBranch p e (A ∩ S) (𝒥.trans                   hbase),
    measure_iUnion (inverseBranch_images_pairwiseDisjoint p e (A ∩ S)
      (𝒥.trans                   hbase))
      (fun i => measurableSet_image_inter_compact _ S hS (hcont i)
        ((inverseBranch_injOn p e i).mono hbase) A hA)]
  simp_rw [hbranch]
  rw [← lintegral_tsum]
  · apply setLIntegral_congr_fun (hA.inter hS.measurableSet)
    intro w hw
    exact (inverseSpeed_eq_tsum_branches p e w (hbase hw.2)).symm
  · intro i
    have hc : ContinuousOn (fun w => p.derivative.eval (inverseBranch p e i w)) (A ∩ S) :=
      p.derivative.continuous.comp_continuousOn ((hcont i).mono 𝒥                  )
    exact hc.enorm.inv.aemeasurable (hA.inter hS.measurableSet)
end EHP
end
section
open Polynomial MeasureTheory Topology Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
def inverseImageLengthMeasure (p : ℂ[X]) (K : Set ℂ) : Measure ℂ :=
  Measure.map p.eval ((μH[1] : Measure ℂ).restrict (p.eval ⁻¹' K))
theorem inverseImageLengthMeasure_apply (p : ℂ[X]) (K A : Set ℂ)
    (hA : MeasurableSet A) :
    inverseImageLengthMeasure p K A = μH[1] (p.eval ⁻¹' (A ∩ K)) := by
  rw [inverseImageLengthMeasure, Measure.map_apply p.continuous.measurable hA,
    Measure.restrict_apply (p.continuous.measurable hA), Set.preimage_inter]
theorem measure_restrict_eq_of_locally_eq (μ ν : Measure ℂ) (S : Set ℂ)
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, U ⊆ S ∧ μ.restrict U = ν.restrict U) :
    μ.restrict S = ν.restrict S := by
  choose U hU hsub heq using h
  obtain ⟨T, hTcount, hcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover' U hU
  have hUnion : (⋃ x ∈ T, U x.1 x.2) = S := by
    apply 𝔖                _ hcover
    exact Set.iUnion₂_subset fun x _ => hsub x.1 x.2
  rw [← hUnion]
  exact (Measure.restrict_biUnion_congr hTcount).mpr (fun x hx => heq x.1 x.2)
theorem critical_fibers_finite (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (p.eval ⁻¹' criticalValues p).Finite := by
  apply (criticalValues_finite p hn).preimage'
  intro w hw
  change 𝓚       {z : ℂ | p.eval z = w}
  exact fiber_finite p hn w
theorem inverseSpeed_continuousAt (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ)
    (hw : w ∉ criticalValues p) : ContinuousAt (inverseSpeed p) w := by
  classical
  have hI : (p.eval ⁻¹' {w}).Finite := by
    change 𝓚       {z : ℂ | p.eval z = w}
    exact fiber_finite p hn w
  let : Fintype (p.eval ⁻¹' {w}) := hI.fintype
  let : Nonempty (p.eval ⁻¹' {w}) := by
    obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hn.ne' w
    exact ⟨⟨z, hz⟩⟩
  let hc := polynomial_isCoveringMapOn_regular p hn w hw
  let e := hc.toTrivialization
  have he : w ∈ e.baseSet := hc.mem_toTrivialization_baseSet
  have hcont (i : p.eval ⁻¹' {w}) : ContinuousAt
      (fun v => (‖p.derivative.eval (inverseBranch p e i v)‖₊ : ℝ≥0∞)⁻¹) w :=
    (p.derivative.continuous.continuousAt.comp (e.continuousAt_symm_prodMk_left he)).enorm.inv
  have hsum : ContinuousAt
      (fun v => ∑ i : p.eval ⁻¹' {w},
        (‖p.derivative.eval (inverseBranch p e i v)‖₊ : ℝ≥0∞)⁻¹) w :=
    tendsto_finsetSum _ (fun i _ => hcont i)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with v hv
  simpa only [tsum_fintype] using inverseSpeed_eq_tsum_branches p e v hv
theorem inverseSpeed_measurable (p : ℂ[X]) (hn : 0 < p.natDegree) :
    Measurable (inverseSpeed p) := by
  have hc : ContinuousOn (inverseSpeed p) (criticalValues p)ᶜ :=
    fun w hw => (inverseSpeed_continuousAt p hn w hw).continuousWithinAt
  apply hc.measurable_of_countable_compl
  simpa only [compl_compl] using (criticalValues_finite p hn).countable
theorem inverseImageLengthMeasure_regular (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤) :
    (inverseImageLengthMeasure p K).restrict (criticalValues p)ᶜ =
      (((μH[1] : Measure ℂ).restrict K).withDensity (inverseSpeed p)).restrict
        (criticalValues p)ᶜ := by
  apply measure_restrict_eq_of_locally_eq
  intro w hw
  have hI : (p.eval ⁻¹' {w}).Finite := by
    change 𝓚       {z : ℂ | p.eval z = w}
    exact fiber_finite p hn w
  let : Fintype (p.eval ⁻¹' {w}) := hI.fintype
  let : Nonempty (p.eval ⁻¹' {w}) := by
    obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hn.ne' w
    exact ⟨⟨z, hz⟩⟩
  let hc := polynomial_isCoveringMapOn_regular p hn w hw
  let e := hc.toTrivialization
  have he : w ∈ e.baseSet := hc.mem_toTrivialization_baseSet
  have hnhds : e.baseSet ∩ (criticalValues p)ᶜ ∈ 𝓝 w :=
    Filter.inter_mem (e.open_baseSet.mem_nhds he)
      ((criticalValues_finite p hn).isClosed.isOpen_compl.mem_nhds hw)
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hnhds
  refine ⟨closedBall w r, closedBall_mem_nhds w hr,
    fun z hz => (hball hz).2, ?_⟩
  ext A hA
  rw [Measure.restrict_apply hA,
    inverseImageLengthMeasure_apply p K (A ∩ closedBall w r)
      (hA.inter isClosed_closedBall.measurableSet),
    Measure.restrict_apply hA,
    withDensity_apply _ (hA.inter isClosed_closedBall.measurableSet),
    Measure.restrict_restrict (hA.inter isClosed_closedBall.measurableSet), Set.inter_assoc]
  exact inverse_length_inter_in_trivialization p e (closedBall w r ∩ K)
    ((isCompact_closedBall w r).inter hK)
    ((measure_mono 𝒥                  ).trans_lt hfinite)
    (fun z hz => (hball hz.1).1) (fun z hz => (hball hz.1).2) A hA
theorem inverseImageLengthMeasure_eq_withDensity (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤) :
    inverseImageLengthMeasure p K =
      ((μH[1] : Measure ℂ).restrict K).withDensity (inverseSpeed p) := by
  let : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  let ν := inverseImageLengthMeasure p K
  let ρ := ((μH[1] : Measure ℂ).restrict K).withDensity (inverseSpeed p)
  have hCV := (criticalValues_finite p hn).measurableSet
  have hnullν : ν (criticalValues p) = 0 := by
    rw [inverseImageLengthMeasure_apply p K _ hCV]
    exact measure_mono_null (Set.preimage_mono 𝒻                 )
      ((critical_fibers_finite p hn).measure_zero _)
  have hnullρ : ρ (criticalValues p) = 0 := by
    rw [withDensity_apply _ hCV, Measure.restrict_restrict hCV]
    have hnull : μH[1] (criticalValues p ∩ K) = 0 :=
      measure_mono_null 𝒻                  ((criticalValues_finite p hn).measure_zero _)
    rw [Measure.restrict_zero_set hnull, lintegral_zero_measure]
  calc
    ν = ν.restrict (criticalValues p)ᶜ + ν.restrict (criticalValues p) :=
      (Measure.restrict_compl_add_restrict hCV).symm
    _ = ρ.restrict (criticalValues p)ᶜ + ρ.restrict (criticalValues p) := by
      rw [Measure.restrict_zero_set hnullν, Measure.restrict_zero_set hnullρ]
      exact congrArg (fun μ : Measure ℂ => μ + 0)
        (inverseImageLengthMeasure_regular p hn K hK hfinite)
    _ = ρ := Measure.restrict_compl_add_restrict hCV
theorem inverse_length_compact (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤) :
    μH[1] (p.eval ⁻¹' K) = ∫⁻ w in K, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have h := congrArg (fun μ : Measure ℂ => μ 𝒸    )
    (inverseImageLengthMeasure_eq_withDensity p hn K hK hfinite)
  simpa only [inverseImageLengthMeasure_apply p K 𝒸     MeasurableSet.univ, 𝔕          , withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h
theorem length_eq_inverseSpeed_circle (p : ℂ[X]) (hn : 0 < p.natDegree) :
    length p = ∫⁻ w in sphere (0 : ℂ) 1, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  unfold length
  rw [lemniscate_eq_preimage_sphere]
  exact inverse_length_compact p hn _ (isCompact_sphere 0 1)
    (hausdorffMeasure_unitCircle_le.trans_lt 𝒶                 )
end EHP
end
section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
theorem exists_injective_open_of_strictDeriv (f : ℝ → ℝ) (x d : ℝ)
    (hf : HasStrictDerivAt f d x) (hd : d ≠ 0) :
    ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ 𝒦      f U := by
  obtain ⟨U, hsub, hopen, hx⟩ := mem_nhds_iff.mp (hf.eventually_left_inverse hd)
  refine ⟨U, hopen, hx, ?_⟩
  intro a ha b hb heq
  calc
    a = hf.localInverse f d x hd (f a) := (hsub ha).symm
    _ = hf.localInverse f d x hd (f b) := congrArg _ heq
    _ = b := hsub hb
theorem exists_injective_measurable_partition (f : ℝ → ℝ) (S : Set ℝ)
    (hS : MeasurableSet S)
    (hloc : ∀ x ∈ S, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ 𝒦      f U) :
    ∃ T : ℕ → Set ℝ, (∀ i, MeasurableSet (T i)) ∧
      Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      (⋃ i, T i) = S ∧ ∀ i, 𝒦      f (T i) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => ∅, by simp, by simp [Pairwise], by simp, by simp⟩
  let : Nonempty S := hne.to_subtype
  choose U hopen hmem hinj using (fun x : S => hloc x.1 x.2)
  have hcover : S ⊆ ⋃ x : S, U x := by
    intro x hx
    exact 𝒹.mpr           ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover
    U hopen hcover
  let V : ℕ → Set ℝ := fun i => U (v i)
  refine ⟨fun i => S ∩ disjointed V i, ?_, ?_, ?_, ?_⟩
  · intro i
    exact hS.inter (MeasurableSet.disjointed (fun j => (hopen (v j)).measurableSet) i)
  · exact pairwise_disjoint_mono (disjoint_disjointed V) (fun _ => 𝒥                  )
  · rw [← 𝓢            , iUnion_disjointed, 𝒬                             hv]
  · intro i
    exact (hinj (v i)).mono (𝒥.trans                   (disjointed_subset V i))
def realFiberCount (f : ℝ → ℝ) (S : Set ℝ) (y : ℝ) : ℝ≥0∞ :=
  ({x : ℝ | x ∈ S ∧ f x = y}.encard : ℝ≥0∞)
theorem realFiberCount_eq_tsum (f : ℝ → ℝ) (S : Set ℝ) (T : ℕ → Set ℝ)
    (hdis : Pairwise (fun i j => Disjoint (T i) (T j)))
    (hcover : (⋃ i, T i) = S) (hinj : ∀ i, 𝒦      f (T i)) (y : ℝ) :
    realFiberCount f S y = ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  classical
  let I : Set ℕ := {i | y ∈ f '' T i}
  let F : Set ℝ := {x | x ∈ S ∧ f x = y}
  have hex : ∀ i : I, ∃ x : ℝ, x ∈ T i.1 ∧ f x = y := fun i => i.2
  choose g hmem hvalue using hex
  let e : I → F := fun i => ⟨g i, ⟨hcover ▸ 𝒹.mpr           ⟨i.1, hmem i⟩, hvalue i⟩⟩
  have hei : 𝒿               e := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have heq : g i = g j := congrArg Subtype.val hij
    exact 𝔁.mp              (hdis hne) (hmem i) (heq ▸ hmem j)
  have hes : 𝔞                e := by
    intro x
    have hx : x.1 ∈ ⋃ i, T i := hcover.symm ▸ x.2.1
    obtain ⟨i, hi⟩ := 𝒹.mp           hx
    let k : I := ⟨i, ⟨x.1, hi, x.2.2⟩⟩
    refine ⟨k, Subtype.ext ?_⟩
    exact hinj i (hmem k) hi ((hvalue k).trans x.2.2.symm)
  calc
    realFiberCount f S y = (F.encard : ℝ≥0∞) := rfl
    _ = (I.encard : ℝ≥0∞) := by rw [Set.encard_congr (Equiv.ofBijective e ⟨hei, hes⟩)]
    _ = ∑' _ : I, (1 : ℝ≥0∞) := (𝓨                 I).symm
    _ = ∑' i : ℕ, I.indicator (fun _ => (1 : ℝ≥0∞)) i :=
      tsum_subtype I (fun _ : ℕ => (1 : ℝ≥0∞))
    _ = ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
      apply tsum_congr
      intro i
      simp only [Set.indicator, I, 𝓉             ]
theorem real_area_formula_regular (f d : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hf : ∀ x ∈ S, HasStrictDerivAt f (d x) x) (hd : ∀ x ∈ S, d x ≠ 0) :
    (∫⁻ y : ℝ, realFiberCount f S y) = ∫⁻ x in S, 𝒜           |d x| := by
  classical
  obtain ⟨T, hTm, hdis, hcover, hinj⟩ := exists_injective_measurable_partition f S hS
    (fun x hx => exists_injective_open_of_strictDeriv f x (d x) (hf x hx) (hd x hx))
  have hsub (i : ℕ) : T i ⊆ S := by
    rw [← hcover]
    exact Set.subset_iUnion T i
  have hcont (i : ℕ) : ContinuousOn f (T i) :=
    fun x hx => (hf x (hsub i hx)).hasDerivAt.continuousAt.continuousWithinAt
  have himage (i : ℕ) : MeasurableSet (f '' T i) :=
    (hTm i).image_of_continuousOn_injOn (hcont i) (hinj i)
  have hpiece (i : ℕ) : volume (f '' T i) = ∫⁻ x in T i, 𝒜           |d x| := by
    simpa only [lintegral_one, Measure.restrict_apply_univ, mul_one] using
      (lintegral_image_eq_lintegral_abs_deriv_mul (hTm i)
        (fun x hx => (hf x (hsub i hx)).hasDerivAt.hasDerivWithinAt) (hinj i)
        (fun _ => (1 : ℝ≥0∞)))
  calc
    (∫⁻ y : ℝ, realFiberCount f S y) =
        ∫⁻ y : ℝ, ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
      apply lintegral_congr
      exact realFiberCount_eq_tsum f S T hdis hcover hinj
    _ = ∑' i, ∫⁻ y : ℝ, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y :=
      lintegral_tsum (fun i => (measurable_const.indicator (himage i)).aemeasurable)
    _ = ∑' i, volume (f '' T i) := by
      apply tsum_congr
      intro i
      simp [lintegral_indicator (himage i)]
    _ = ∑' i, ∫⁻ x in T i, 𝒜           |d x| := by simp only [hpiece]
    _ = ∫⁻ x in S, 𝒜           |d x| := by
      rw [← hcover, lintegral_iUnion hTm hdis]
theorem realFiberCount_measurable_regular (f d : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hf : ∀ x ∈ S, HasStrictDerivAt f (d x) x) (hd : ∀ x ∈ S, d x ≠ 0) :
    Measurable (realFiberCount f S) := by
  classical
  obtain ⟨T, hTm, hdis, hcover, hinj⟩ := exists_injective_measurable_partition f S hS
    (fun x hx => exists_injective_open_of_strictDeriv f x (d x) (hf x hx) (hd x hx))
  have himage (i : ℕ) : MeasurableSet (f '' T i) := by
    apply (hTm i).image_of_continuousOn_injOn _ (hinj i)
    intro x hx
    have hxS : x ∈ S := hcover ▸ 𝒹.mpr           ⟨i, hx⟩
    exact (hf x hxS).hasDerivAt.continuousAt.continuousWithinAt
  have heq : realFiberCount f S =
      fun y => ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y :=
    funext (realFiberCount_eq_tsum f S T hdis hcover hinj)
  rw [heq]
  exact Measurable.tsum (fun i => measurable_const.indicator (himage i))
theorem image_derivative_zero_null (f : ℝ → ℝ) (S : Set ℝ)
    (hf : ∀ x ∈ S, HasDerivAt f 0 x) : volume (f '' S) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (fun x hx => (hf x hx).hasFDerivAt.hasFDerivWithinAt)
  intro x hx
  simp only [ContinuousLinearMap.det_toSpanSingleton]
theorem real_area_formula (f d : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hdm : Measurable d) (hf : ∀ x ∈ S, HasStrictDerivAt f (d x) x) :
    (∫⁻ y : ℝ, realFiberCount f S y) = ∫⁻ x in S, 𝒜           |d x| := by
  classical
  let C : Set ℝ := {x | x ∈ S ∧ d x = 0}
  let G : Set ℝ := S \ C
  have hCm : MeasurableSet C := hS.inter (hdm (measurableSet_singleton 0))
  have hGm : MeasurableSet G := hS.diff hCm
  have hCnull : volume (f '' C) = 0 := by
    apply image_derivative_zero_null f C
    intro x hx
    simpa only [hx.2] using (hf x hx.1).hasDerivAt
  have hcount : (fun y => realFiberCount f S y) =ᵐ[volume]
      (fun y => realFiberCount f G y) := by
    filter_upwards [compl_mem_ae_iff.mpr hCnull] with y hy
    apply congrArg (fun A : Set ℝ => (A.encard : ℝ≥0∞))
    ext x
    constructor
    · rintro ⟨hx, heq⟩
      refine ⟨⟨hx, ?_⟩, heq⟩
      intro hxC
      exact hy ⟨x, hxC, heq⟩
    · rintro ⟨hx, heq⟩
      exact ⟨hx.1, heq⟩
  have hzero : (∫⁻ x in C, 𝒜           |d x|) = 0 := by
    apply setLIntegral_eq_zero hCm
    intro x hx
    simp [hx.2]
  rw [lintegral_congr_ae hcount, real_area_formula_regular f d G hGm
    (fun x hx => hf x hx.1) (fun x hx hdx => hx.2 ⟨hx.1, hdx⟩)]
  have hsplit : G ∪ C = S := by
    exact Set.sdiff_union_of_subset (fun x hx => hx.1)
  rw [← hsplit, lintegral_union hCm Set.disjoint_sdiff_left, hzero, add_zero]
theorem realFiberCount_aemeasurable (f d : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hdm : Measurable d) (hf : ∀ x ∈ S, HasStrictDerivAt f (d x) x) :
    AEMeasurable (realFiberCount f S) volume := by
  classical
  let C : Set ℝ := {x | x ∈ S ∧ d x = 0}
  let G : Set ℝ := S \ C
  have hCm : MeasurableSet C := hS.inter (hdm (measurableSet_singleton 0))
  have hnull : volume (f '' C) = 0 := image_derivative_zero_null f C
    (fun x hx => by simpa only [hx.2] using (hf x hx.1).hasDerivAt)
  have hm := realFiberCount_measurable_regular f d G (hS.diff hCm)
    (fun x hx => hf x hx.1) (fun x hx hdx => hx.2 ⟨hx.1, hdx⟩)
  apply hm.aemeasurable.congr
  filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
  apply congrArg (fun A : Set ℝ => (A.encard : ℝ≥0∞))
  ext x
  constructor
  · rintro ⟨hx, hxy⟩
    exact ⟨hx.1, hxy⟩
  · rintro ⟨hx, hxy⟩
    exact ⟨⟨hx, fun hxC => hy ⟨x, hxC, hxy⟩⟩, hxy⟩
end EHP
end
section
open MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
theorem hausdorffMeasure_circleArc (a b : ℝ) (hwidth : b - a < 2 * Real.pi) :
    μH[1] ((fun t : ℝ => 𝒣        (t * 𝒞     )) '' Set.Icc a b) = 𝒜           (b - a) := by
  let S : Set ℂ := 𝒠           '' Set.Icc a b
  let f : ℂ → ℂ := fun z => 𝒣        (z * 𝒞     )
  let df : ℂ → ℂ := fun z => 𝒣        (z * 𝒞     ) * 𝒞     
  have hS : IsCompact S := isCompact_Icc.image 𝒤                     
  have hmeasureS : μH[1] S = 𝒜           (b - a) := by
    rw [𝒾.hausdorffMeasure_image                    (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, 𝒲           ]
  have hderiv : ∀ z, HasStrictDerivAt f (df z) z := by
    intro z
    simpa [f, df, mul_comm] using! ((hasStrictDerivAt_id z).mul_const 𝒞     ).cexp
  have hnorm : ∀ z ∈ S, (‖df z‖₊ : ℝ≥0∞) = 1 := by
    rintro z ⟨t, ht, rfl⟩
    simp [df, nnnorm_mul, 𝓼                           ]
  have hinj : 𝒦      f S := by
    rintro z ⟨s, hs, rfl⟩ w ⟨t, ht, rfl⟩ heq
    have hdist : |s - t| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have heq' : circleMap (0 : ℂ) 1 s = circleMap 0 1 t := by
      simpa [circleMap, f] using heq
    exact congrArg 𝒠           (eq_of_circleMap_eq one_ne_zero hdist heq')
  have h := hausdorffMeasure_image_eq_lintegral_deriv f df S hS
    (hmeasureS.trans_lt 𝒶                 ) hinj (fun z _ => hderiv z)
    (fun z hz => by simp [df])
  rw [setLIntegral_congr_fun hS.measurableSet hnorm] at h
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul] at h
  rw [hmeasureS] at h
  have himage : f '' S = (fun t : ℝ => 𝒣        (t * 𝒞     )) '' Set.Icc a b := by
    dsimp only [S]
    rw [𝔊           ]
  rwa [himage] at h
theorem hausdorffMeasure_unitCircle :
    μH[1] (Metric.sphere (0 : ℂ) 1) = 𝒜           (2 * Real.pi) := by
  apply le_antisymm hausdorffMeasure_unitCircle_le
  have ht : Tendsto (fun r : ℝ => 𝒜           (2 * r)) (𝓝[<] Real.pi)
      (𝓝 (𝒜           (2 * Real.pi))) :=
    ((𝖕.comp                      (continuous_const.mul continuous_id)).tendsto _).mono_left
      nhdsWithin_le_nhds
  apply le_of_tendsto ht
  have hpositive : ∀ᶠ r : ℝ in 𝓝[<] Real.pi, 0 < r :=
    (show ∀ᶠ r : ℝ in 𝓝 Real.pi, 0 < r from Ioi_mem_nhds 𝒽       ).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hpositive] with r hr hpos
  change r < Real.pi at hr
  have h := hausdorffMeasure_circleArc (-r) r (by linarith)
  rw [sub_neg_eq_add, ← two_mul] at h
  rw [← h]
  apply measure_mono
  rintro z ⟨t, ht, rfl⟩
  simp [𝓀                         ]
end EHP
end
section
open MeasureTheory
open scoped ENNReal NNReal
namespace EHP
theorem map_imageLengthMeasure (f : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S)
    (hf : ContinuousOn f S) (hinj : 𝒦      f S) (hfm : Measurable f) :
    Measure.map f (imageLengthMeasure f S) = (μH[1] : Measure ℂ).restrict (f '' S) := by
  ext A hA
  rw [Measure.map_apply hfm hA,
    imageLengthMeasure_apply f S hS hf hinj (f ⁻¹' A) (hfm hA),
    Measure.restrict_apply hA]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨hxA, hxS⟩, rfl⟩
    exact ⟨hxA, x, hxS, rfl⟩
  · rintro ⟨hyA, x, hxS, rfl⟩
    exact ⟨x, ⟨hyA, hxS⟩, rfl⟩
theorem weighted_hausdorff_image (f df : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤) (hinj : 𝒦      f S)
    (hfm : Measurable f) (hdfc : ContinuousOn df S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in f '' S, g w ∂(μH[1] : Measure ℂ) =
      ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) * g (f z) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  rw [← map_imageLengthMeasure f S hS hf hinj hfm, lintegral_map hg hfm,
    imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf]
  have hdmeas : AEMeasurable (fun z => (‖df z‖₊ : ℝ≥0∞))
      ((μH[1] : Measure ℂ).restrict S) := hdfc.enorm.aemeasurable hS.measurableSet
  exact lintegral_withDensity_eq_lintegral_mul₀ hdmeas ((hg.comp hfm).aemeasurable)
end EHP
end
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace EHP
theorem map_ofReal_restrict (S : Set ℝ) :
    Measure.map 𝒠           (volume.restrict S) =
      (μH[1] : Measure ℂ).restrict (𝒠           '' S) := by
  ext A hA
  rw [Measure.map_apply 𝒤.measurable                      hA,
    Measure.restrict_apply (𝒤.measurable                      hA),
    Measure.restrict_apply hA, ← hausdorffMeasure_real]
  rw [← 𝒾.hausdorffMeasure_image                    (Or.inl (by norm_num))]
  congr 1
  ext z
  constructor
  · rintro ⟨r, ⟨hrA, hrS⟩, rfl⟩
    exact ⟨hrA, r, hrS, rfl⟩
  · rintro ⟨hzA, r, hrS, rfl⟩
    exact ⟨r, ⟨hzA, hrS⟩, rfl⟩
theorem lintegral_circleArc (a b : ℝ) (hwidth : b - a < 2 * Real.pi)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in ((fun t : ℝ => 𝒣        (t * 𝒞     )) '' Set.Icc a b),
      g w ∂(μH[1] : Measure ℂ) =
        ∫⁻ t in Set.Icc a b, g (𝒣        (t * 𝒞     )) := by
  let S : Set ℂ := 𝒠           '' Set.Icc a b
  let f : ℂ → ℂ := fun z => 𝒣        (z * 𝒞     )
  let df : ℂ → ℂ := fun z => 𝒣        (z * 𝒞     ) * 𝒞     
  have hS : IsCompact S := isCompact_Icc.image 𝒤                     
  have hfinite : μH[1] S < ⊤ := by
    rw [𝒾.hausdorffMeasure_image                    (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, 𝒲           ]
  have hderiv : ∀ z, HasStrictDerivAt f (df z) z := by
    intro z
    simpa [f, df, mul_comm] using! ((hasStrictDerivAt_id z).mul_const 𝒞     ).cexp
  have hnorm : ∀ z ∈ S, (‖df z‖₊ : ℝ≥0∞) = 1 := by
    rintro z ⟨t, ht, rfl⟩
    simp [df, nnnorm_mul, 𝓼                           ]
  have hinj : 𝒦      f S := by
    rintro z ⟨s, hs, rfl⟩ w ⟨t, ht, rfl⟩ heq
    have hdist : |s - t| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have heq' : circleMap (0 : ℂ) 1 s = circleMap 0 1 t := by
      simpa [circleMap, f] using heq
    exact congrArg 𝒠           (eq_of_circleMap_eq one_ne_zero hdist heq')
  have hfm : Measurable f := by fun_prop
  have hdfc : ContinuousOn df S := by fun_prop
  have h := weighted_hausdorff_image f df S hS hfinite hinj hfm hdfc
    (fun z _ => hderiv z) (fun z _ => by simp [df]) g hg
  have hsimp : ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) * g (f z) ∂(μH[1] : Measure ℂ) =
      ∫⁻ z in S, g (f z) ∂(μH[1] : Measure ℂ) := by
    apply setLIntegral_congr_fun hS.measurableSet
    intro z hz
    simp [hnorm z hz]
  rw [hsimp, ← map_ofReal_restrict (Set.Icc a b)] at h
  have hmap : (∫⁻ z : ℂ, g (f z) ∂Measure.map 𝒠          
      (volume.restrict (Set.Icc a b))) =
      ∫⁻ t in Set.Icc a b, g (f (t : ℂ)) :=
    lintegral_map (show Measurable (fun z => g (f z)) from hg.comp hfm)
      𝒤.measurable                     
  rw [hmap] at h
  have himage : f '' S = (fun t : ℝ => 𝒣        (t * 𝒞     )) '' Set.Icc a b := by
    dsimp only [S]
    rw [𝔊           ]
  rwa [himage] at h
theorem semicircles_inter_subset :
    ((fun t : ℝ => 𝒣        (t * 𝒞     )) '' Set.Icc (-Real.pi) 0) ∩
      ((fun t : ℝ => 𝒣        (t * 𝒞     )) '' Set.Icc 0 Real.pi) ⊆
        ({1, -1} : Set ℂ) := by
  rintro z ⟨⟨s, hs, rfl⟩, t, ht, heq⟩
  by_cases hdist : |s - t| < 2 * Real.pi
  · have hst : s = t := eq_of_circleMap_eq (c := (0 : ℂ)) (by norm_num : (1 : ℝ) ≠ 0) hdist
      (by simpa [circleMap] using heq.symm)
    have hs0 : s = 0 := by linarith [hs.2, ht.1]
    simp [hs0]
  · have hsπ : s = -Real.pi := by
      rw [abs_of_nonpos (by linarith [hs.2, ht.1])] at hdist
      linarith [hs.1, ht.2]
    simp [hsπ, 𝔳           , ą                  ]
theorem lintegral_unitCircle (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in sphere (0 : ℂ) 1, g w ∂(μH[1] : Measure ℂ) =
      ∫⁻ t in Set.Icc (-Real.pi) Real.pi, g (𝒣        (t * 𝒞     )) := by
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  let c : ℝ → ℂ := fun t => 𝒣        (t * 𝒞     )
  have hc : Continuous c := by fun_prop
  have hfull : c '' Set.Icc (-Real.pi) Real.pi = sphere 0 1 := by
    apply 𝔖               
    · rintro z ⟨t, ht, rfl⟩
      simp [c]
    · rw [← 𝓽                           ]
      exact 𝓁           Set.Ioc_subset_Icc_self
  have hsplit : c '' Set.Icc (-Real.pi) Real.pi =
      c '' Set.Icc (-Real.pi) 0 ∪ c '' Set.Icc 0 Real.pi := by
    rw [← Set.image_union, 𝔜                     (by linarith [𝒽       ])
      𝒽.le       ]
  have hdis : AEDisjoint (μH[1] : Measure ℂ)
      (c '' Set.Icc (-Real.pi) 0) (c '' Set.Icc 0 Real.pi) :=
    measure_mono_null semicircles_inter_subset (𝕎         ({1, -1} : Set ℂ) |>.measure_zero _)
  rw [← hfull, hsplit, Measure.restrict_union₀ hdis
    (isCompact_Icc.image hc).measurableSet.nullMeasurableSet, lintegral_add_measure]
  rw [lintegral_circleArc _ _ (by linarith [𝒽       ]) g hg,
    lintegral_circleArc _ _ (by linarith [𝒽       ]) g hg]
  have hdisR : AEDisjoint (volume : Measure ℝ)
      (Set.Icc (-Real.pi) 0) (Set.Icc 0 Real.pi) := by
    apply measure_mono_null (t := {0})
    · intro x hx
      exact Set.mem_singleton_iff.mpr (le_antisymm hx.1.2 hx.2.1)
    · exact measure_singleton 0
  rw [← lintegral_add_measure, ← Measure.restrict_union₀ hdisR
    measurableSet_Icc.nullMeasurableSet, 𝔜                     (by linarith [𝒽       ]) 𝒽.le       ]
end EHP
end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem integral_abs_sin_pi : (∫ θ in (0 : ℝ)..Real.pi, |𝓭     θ|) = 2 := by
  have heq : (∫ θ in (0 : ℝ)..Real.pi, |𝓭     θ|) =
      ∫ θ in (0 : ℝ)..Real.pi, 𝓭     θ := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [Set.uIcc_of_le 𝒽.le       ] at hθ
    exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hθ)
  rw [heq, integral_sin]
  norm_num
theorem integral_abs_sin_sub (a : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, |𝓭     (a - θ)|) = 2 := by
  have hper : 𝕿              (fun θ : ℝ => |𝓭     θ|) Real.pi := by
    intro θ
    simp [Real.sin_add_pi]
  rw [intervalIntegral.integral_comp_sub_left (fun θ : ℝ => |𝓭     θ|) a]
  have h := hper.intervalIntegral_add_eq (a - Real.pi) 0
  simpa only [sub_add_cancel, sub_zero, zero_add, integral_abs_sin_pi] using h
theorem integral_absolute_normal_projection (v : ℂ) :
    (∫ θ in (0 : ℝ)..Real.pi,
      |(𝒣        (-(θ : ℂ) * 𝒞     ) * v).im|) = 2 * ‖v‖ := by
  have heq (θ : ℝ) : |(𝒣        (-(θ : ℂ) * 𝒞     ) * v).im| =
      ‖v‖ * |𝓭     (v.arg - θ)| := by
    have hc : 𝒣        (-(θ : ℂ) * 𝒞     ) * v =
        (‖v‖ : ℂ) * 𝒣        (((v.arg - θ : ℝ) : ℂ) * 𝒞     ) := by
      calc
        𝒣        (-(θ : ℂ) * 𝒞     ) * v = 𝒣        (-(θ : ℂ) * 𝒞     ) *
              ((‖v‖ : ℂ) * 𝒣        ((v.arg : ℂ) * 𝒞     )) :=
          congrArg _ (Ā                             v).symm
        _ = (‖v‖ : ℂ) * (𝒣        (-(θ : ℂ) * 𝒞     ) * 𝒣        ((v.arg : ℂ) * 𝒞     )) := by ring
        _ = _ := by
          rw [← 𝔂           ]
          congr 2
          push_cast
          ring
    rw [hc]
    simp [𝓖          , ć            , abs_mul, abs_of_nonneg (norm_nonneg v)]
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul, integral_abs_sin_sub]
  ring
theorem lintegral_absolute_normal_projection (v : ℂ) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, 𝒜           |(𝒣        (-(θ : ℂ) * 𝒞     ) * v).im|) =
        2 * (‖v‖₊ : ℝ≥0∞) := by
  have hc : Continuous (fun θ : ℝ => |(𝒣        (-(θ : ℂ) * 𝒞     ) * v).im|) := by
    fun_prop
  have hi : IntegrableOn (fun θ : ℝ => |(𝒣        (-(θ : ℂ) * 𝒞     ) * v).im|)
      (Set.Icc (0 : ℝ) Real.pi) volume := hc.continuousOn.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ => abs_nonneg _)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le 𝒽.le       ,
    integral_absolute_normal_projection, 𝒰               (by norm_num)]
  simp [enorm_eq_nnnorm]
end EHP
end
section
open Polynomial
namespace EHP
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0
theorem isCentered_iff_sum_roots (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    IsCentered p ↔ p.roots.sum = 0 := by
  rw [IsCentered, ← nextCoeff_of_natDegree_pos hn,
    (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp, neg_eq_zero]
theorem monic_comp_translate (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
    (p.comp (X + C a)).Monic := by
  change (p.comp (X + C a)).leadingCoeff = 1
  rw [← taylor_apply, leadingCoeff_taylor]
  exact hp
theorem natDegree_comp_translate (p : ℂ[X]) (a : ℂ) :
    (p.comp (X + C a)).natDegree = p.natDegree := by
  rw [← taylor_apply, natDegree_taylor]
theorem nextCoeff_comp_translate (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
    (p.comp (X + C a)).nextCoeff = p.nextCoeff + p.natDegree * a := by
  have hr : (p.comp (X + C a)).roots = p.roots.map (fun z => z - a) := by
    simpa using roots_comp_C_mul_X_add_C p 1 a isUnit_one
  rw [(IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic
    (monic_comp_translate p hp a), hr,
    (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp]
  simp only [𝔚                , 𝔩            , 𝔝               , 𝔑                  , nsmul_eq_mul]
  rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
  ring
def centeringShift (p : ℂ[X]) : ℂ := -p.nextCoeff / p.natDegree
def centeredPolynomial (p : ℂ[X]) : ℂ[X] := p.comp (X + C (centeringShift p))
theorem centeredPolynomial_spec (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    (centeredPolynomial p).Monic ∧
      (centeredPolynomial p).natDegree = p.natDegree ∧
      IsCentered (centeredPolynomial p) ∧
      length (centeredPolynomial p) = length p := by
  have hn₀ : (p.natDegree : ℂ) ≠ 0 := 𝒷.mpr             hn.ne'
  refine ⟨monic_comp_translate p hp _, natDegree_comp_translate p _, ?_,
    length_comp_translate p _⟩
  unfold IsCentered
  rw [← nextCoeff_of_natDegree_pos (by simpa [centeredPolynomial,
    natDegree_comp_translate] using hn)]
  rw [centeredPolynomial, nextCoeff_comp_translate p hp, centeringShift]
  field_simp
  ring
end EHP
end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
def normalProjection (θ : ℝ) (z : ℂ) : ℝ :=
  (𝒣        (-(θ : ℂ) * 𝒞     ) * z).im
def curveIntersectionCount (S : Set ℂ) (θ h : ℝ) : ℝ≥0∞ :=
  ({z : ℂ | z ∈ S ∧ normalProjection θ z = h}.encard : ℝ≥0∞)
theorem projection_count_image (g : ℝ → ℂ) (S : Set ℝ) (hg : 𝒦      g S) (θ h : ℝ) :
    curveIntersectionCount (g '' S) θ h = realFiberCount (normalProjection θ ∘ g) S h := by
  have heq : {z : ℂ | z ∈ g '' S ∧ normalProjection θ z = h} =
      g '' {x : ℝ | x ∈ S ∧ normalProjection θ (g x) = h} := by
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      exact ⟨x, ⟨hx, hz⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hz⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hz⟩
  unfold curveIntersectionCount realFiberCount
  rw [heq, (hg.mono (fun x hx => hx.1)).encard_image]
  rfl
theorem hasStrictDerivAt_im_comp_ofReal {f : ℂ → ℂ} {d : ℂ} {x : ℝ}
    (hf : HasStrictDerivAt f d (x : ℂ)) :
    HasStrictDerivAt (fun t : ℝ => (f t).im) d.im x := by
  have A : HasStrictFDerivAt ((↑) : ℝ → ℂ) 𝒼              x :=
    𝒼.hasStrictFDerivAt             
  have B : HasStrictFDerivAt f
      ((ContinuousLinearMap.smulRight 1 d : ℂ →L[ℂ] ℂ).restrictScalars ℝ)
      (𝒼              x) := hf.hasStrictFDerivAt.restrictScalars ℝ
  have C : HasStrictFDerivAt 𝕉       𝕁          (f (𝒼              x)) :=
    𝕁.hasStrictFDerivAt         
  simpa using (C.comp x (B.comp x A)).hasStrictDerivAt
end EHP
end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem projection_count_integral_on (f : ℂ → ℂ) (S : Set ℝ) (hS : MeasurableSet S)
    (hinj : 𝒦      f (𝒠           '' S))
    (ha : ∀ z ∈ 𝒠           '' S, AnalyticAt ℂ f z) (θ : ℝ) :
    (∫⁻ h : ℝ, curveIntersectionCount ((fun t : ℝ => f t) '' S) θ h) =
      ∫⁻ t in S, 𝒜           |normalProjection θ (deriv f t)| := by
  have hgi : 𝒦      (fun t : ℝ => f t) S := by
    intro r hr s hs heq
    exact 𝓍                     (hinj ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩ heq)
  have hm : Measurable (fun t : ℝ => normalProjection θ (deriv f t)) := by
    unfold normalProjection
    exact 𝓥.measurable.comp                 
      (measurable_const.mul ((measurable_deriv f).comp 𝒤.measurable                     ))
  simp_rw [projection_count_image (fun t : ℝ => f t) S hgi]
  apply real_area_formula _ _ S hS hm
  intro t ht
  exact hasStrictDerivAt_im_comp_ofReal
    ((ha t ⟨t, ht, rfl⟩).hasStrictDerivAt.const_mul (𝒣        (-(θ : ℂ) * 𝒞     )))
theorem projection_count_aemeasurable (f : ℂ → ℂ) (S : Set ℝ) (hS : MeasurableSet S)
    (hinj : 𝒦      f (𝒠           '' S))
    (ha : ∀ z ∈ 𝒠           '' S, AnalyticAt ℂ f z) (θ : ℝ) :
    AEMeasurable (curveIntersectionCount ((fun t : ℝ => f t) '' S) θ) volume := by
  have hgi : 𝒦      (fun t : ℝ => f t) S := by
    intro r hr s hs heq
    exact 𝓍                     (hinj ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩ heq)
  have hm : Measurable (fun t : ℝ => normalProjection θ (deriv f t)) := by
    unfold normalProjection
    exact 𝓥.measurable.comp                 
      (measurable_const.mul ((measurable_deriv f).comp 𝒤.measurable                     ))
  have heq : curveIntersectionCount ((fun t : ℝ => f t) '' S) θ =
      realFiberCount (normalProjection θ ∘ (fun t : ℝ => f t)) S :=
    funext (projection_count_image (fun t : ℝ => f t) S hgi θ)
  rw [heq]
  apply realFiberCount_aemeasurable _ _ S hS hm
  intro t ht
  exact hasStrictDerivAt_im_comp_ofReal
    ((ha t ⟨t, ht, rfl⟩).hasStrictDerivAt.const_mul (𝒣        (-(θ : ℂ) * 𝒞     )))
theorem projection_integral_measurable (f : ℂ → ℂ) (S : Set ℝ) (hS : MeasurableSet S)
    (hinj : 𝒦      f (𝒠           '' S))
    (ha : ∀ z ∈ 𝒠           '' S, AnalyticAt ℂ f z) :
    Measurable (fun θ : ℝ => ∫⁻ h : ℝ,
      curveIntersectionCount ((fun t : ℝ => f t) '' S) θ h) := by
  simp_rw [projection_count_integral_on f S hS hinj ha]
  apply Measurable.lintegral_prod_right
  have hmderiv : Measurable (fun x : ℝ × ℝ => deriv f (x.2 : ℂ)) :=
    (measurable_deriv f).comp (𝒤.measurable.comp                      measurable_snd)
  unfold normalProjection 𝓜            
  fun_prop
theorem length_image_real_subset (f : ℂ → ℂ) (a b : ℝ) (S : Set ℝ)
    (hS : MeasurableSet S) (hsub : S ⊆ Set.Icc a b)
    (hinj : 𝒦      f (𝒠           '' Set.Icc a b))
    (ha : ∀ z ∈ 𝒠           '' Set.Icc a b, AnalyticAt ℂ f z)
    (hd : ∀ z ∈ 𝒠           '' Set.Icc a b, deriv f z ≠ 0) :
    μH[1] ((fun t : ℝ => f t) '' S) = ∫⁻ t in S, (‖deriv f t‖₊ : ℝ≥0∞) := by
  let K : Set ℂ := 𝒠           '' Set.Icc a b
  let A : Set ℂ := 𝒠           '' S
  have hK : IsCompact K := isCompact_Icc.image 𝒤                     
  have hfinite : μH[1] K < ⊤ := by
    rw [𝒾.hausdorffMeasure_image                    (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, 𝒲           ]
  have hA : MeasurableSet A := hS.image_of_continuousOn_injOn
    𝒤.continuousOn                      𝓍.injOn                    
  have hAK : A ⊆ K := 𝓁           hsub
  have h := hausdorffMeasure_image_inter_eq_lintegral_deriv f (deriv f) K hK hfinite hinj
    (fun z hz => (ha z hz).hasStrictDerivAt) hd A hA
  rw [𝒬                             hAK] at h
  have hmap : (∫⁻ z : ℂ, (‖deriv f z‖₊ : ℝ≥0∞)
      ∂Measure.map 𝒠           (volume.restrict S)) =
        ∫⁻ t in S, (‖deriv f t‖₊ : ℝ≥0∞) :=
    lintegral_map (measurable_deriv f).enorm 𝒤.measurable                     
  rw [← map_ofReal_restrict S, hmap, 𝔊           ] at h
  exact h
theorem crofton_analytic_arc_subset (f : ℂ → ℂ) (a b : ℝ) (S : Set ℝ)
    (hS : MeasurableSet S) (hsub : S ⊆ Set.Icc a b)
    (hinj : 𝒦      f (𝒠           '' Set.Icc a b))
    (ha : ∀ z ∈ 𝒠           '' Set.Icc a b, AnalyticAt ℂ f z)
    (hd : ∀ z ∈ 𝒠           '' Set.Icc a b, deriv f z ≠ 0) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount ((fun t : ℝ => f t) '' S) θ h) =
        2 * μH[1] ((fun t : ℝ => f t) '' S) := by
  have hiS := hinj.mono (𝓁           hsub)
  have haS : ∀ z ∈ 𝒠           '' S, AnalyticAt ℂ f z :=
    fun z hz => ha z (𝓁           hsub hz)
  have hm : Measurable (fun x : ℝ × ℝ => 𝒜           |normalProjection x.1 (deriv f (x.2 : ℂ))|) := by
    have hmderiv : Measurable (fun x : ℝ × ℝ => deriv f (x.2 : ℂ)) :=
      (measurable_deriv f).comp (𝒤.measurable.comp                      measurable_snd)
    unfold normalProjection
    fun_prop
  simp_rw [projection_count_integral_on f S hS hiS haS]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [normalProjection, lintegral_absolute_normal_projection]
  rw [lintegral_const_mul' _ _ (by norm_num), length_image_real_subset f a b S hS hsub hinj ha hd]
end EHP
end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem curveIntersectionCount_iUnion (S : ℕ → Set ℂ)
    (hdis : Pairwise (fun i j => Disjoint (S i) (S j))) (θ h : ℝ) :
    curveIntersectionCount (⋃ i, S i) θ h = ∑' i, curveIntersectionCount (S i) θ h := by
  let T : ℕ → Set ℂ := fun i => {z | z ∈ S i ∧ normalProjection θ z = h}
  have heq : {z : ℂ | z ∈ ⋃ i, S i ∧ normalProjection θ z = h} = ⋃ i, T i := by
    ext z
    simp only [𝓉             , 𝒹          , T]
    aesop
  have hpair : 𝒸.PairwiseDisjoint     T := by
    intro i hi j hj hij
    exact (hdis hij).mono (fun z hz => hz.1) (fun z hz => hz.1)
  unfold curveIntersectionCount
  rw [heq, ← 𝓨                , 𝖃                 (f := fun _ : ℂ => (1 : ℝ≥0∞)) hpair]
  simp only [𝓨                , T]
theorem crofton_disjoint_union (S : ℕ → Set ℂ)
    (hS : ∀ i, MeasurableSet (S i))
    (hdis : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hcount : ∀ i θ, AEMeasurable (curveIntersectionCount (S i) θ) volume)
    (houter : ∀ i, Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount (S i) θ h))
    (hcrofton : ∀ i, (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (S i) θ h) = 2 * μH[1] (S i)) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (⋃ i, S i) θ h) = 2 * μH[1] (⋃ i, S i) := by
  simp_rw [curveIntersectionCount_iUnion S hdis]
  have hinner (θ : ℝ) : (∫⁻ h : ℝ, ∑' i, curveIntersectionCount (S i) θ h) =
      ∑' i, ∫⁻ h : ℝ, curveIntersectionCount (S i) θ h :=
    lintegral_tsum (fun i => hcount i θ)
  simp_rw [hinner]
  rw [lintegral_tsum (fun i => (houter i).aemeasurable)]
  simp_rw [hcrofton]
  rw [𝖁                 , measure_iUnion hdis hS]
theorem projection_integral_union_countable (S D : Set ℂ) (hD : D.Countable) (θ : ℝ) :
    (∫⁻ h : ℝ, curveIntersectionCount (S ∪ D) θ h) =
      ∫⁻ h : ℝ, curveIntersectionCount S θ h := by
  apply lintegral_congr_ae
  have hnull : volume (normalProjection θ '' D) = 0 :=
    (hD.image _).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with h hh
  unfold curveIntersectionCount
  congr 2
  ext z
  constructor
  · rintro ⟨hz | hz, heq⟩
    · exact ⟨hz, heq⟩
    · exact (hh ⟨z, hz, heq⟩).elim
  · rintro ⟨hz, heq⟩
    exact ⟨Or.inl hz, heq⟩
theorem crofton_union_countable (S D : Set ℂ) (hD : D.Countable)
    (h : (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount S θ h) = 2 * μH[1] S) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (S ∪ D) θ h) = 2 * μH[1] (S ∪ D) := by
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  simp_rw [projection_integral_union_countable S D hD]
  have hnull := hD.measure_zero (μH[1] : Measure ℂ)
  have heq : μH[1] (S ∪ D) = μH[1] S :=
    le_antisymm ((measure_union_le S D).trans_eq (by rw [hnull, add_zero]))
      (measure_mono Set.subset_union_left)
  rw [h, heq]
end EHP
end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
structure AnalyticArc where
  map : ℂ → ℂ
  left : ℝ
  right : ℝ
  injective : 𝒦      map (𝒠           '' Set.Icc left right)
  analytic : ∀ z ∈ 𝒠           '' Set.Icc left right, AnalyticAt ℂ map z
  derivative_ne_zero : ∀ z ∈ 𝒠           '' Set.Icc left right, deriv map z ≠ 0
def AnalyticArc.param (A : AnalyticArc) (t : ℝ) : ℂ := A.map t
def AnalyticArc.trace (A : AnalyticArc) : Set ℂ := A.param '' Set.Icc A.left A.right
theorem AnalyticArc.continuousOn_param (A : AnalyticArc) :
    ContinuousOn A.param (Set.Icc A.left A.right) := by
  intro t ht
  have h : ContinuousAt (fun r : ℝ => A.map (r : ℂ)) t :=
    (A.analytic t ⟨t, ht, rfl⟩).continuousAt.comp
      (f := fun r : ℝ => (r : ℂ)) (x := t) 𝒤.continuousAt                     
  exact h.continuousWithinAt
theorem AnalyticArc.isCompact_trace (A : AnalyticArc) : IsCompact A.trace :=
  isCompact_Icc.image_of_continuousOn A.continuousOn_param
theorem AnalyticArc.borel_subset_representation (A : AnalyticArc) (S : Set ℂ)
    (hS : MeasurableSet S) (hsub : S ⊆ A.trace) :
    ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Set.Icc A.left A.right ∧ A.param '' T = S := by
  classical
  let I := Set.Icc A.left A.right
  let g : ℝ → ℂ := I.piecewise A.param (fun _ => 0)
  have hgm : Measurable g := A.continuousOn_param.measurable_piecewise
    continuous_const.continuousOn measurableSet_Icc
  let T := I ∩ g ⁻¹' S
  have hTm : MeasurableSet T := measurableSet_Icc.inter (hgm hS)
  refine ⟨T, hTm, 𝒻                 , ?_⟩
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hh := ht.2
    simpa [g, 𝓡            , ht.1] using hh
  · intro hz
    obtain ⟨t, ht, rfl⟩ := hsub hz
    refine ⟨t, ⟨ht, ?_⟩, rfl⟩
    simpa [g, 𝓡            , I, ht] using hz
theorem AnalyticArc.crofton_subset (A : AnalyticArc) (S : Set ℂ)
    (hS : MeasurableSet S) (hsub : S ⊆ A.trace) :
    (∀ θ, AEMeasurable (curveIntersectionCount S θ) volume) ∧
      Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount S θ h) ∧
      (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        curveIntersectionCount S θ h) = 2 * μH[1] S := by
  obtain ⟨T, hTm, hTI, hT⟩ := A.borel_subset_representation S hS hsub
  have hinjT := A.injective.mono (𝓁           hTI)
  have hanT : ∀ z ∈ 𝒠           '' T, AnalyticAt ℂ A.map z :=
    fun z hz => A.analytic z (𝓁           hTI hz)
  rw [← hT]
  exact ⟨projection_count_aemeasurable A.map T hTm hinjT hanT,
    projection_integral_measurable A.map T hTm hinjT hanT,
    crofton_analytic_arc_subset A.map A.left A.right T hTm hTI
      A.injective A.analytic A.derivative_ne_zero⟩
theorem crofton_of_countable_analytic_cover (S : Set ℂ) (hS : MeasurableSet S)
    (A : ℕ → AnalyticArc) (hcover : S ⊆ ⋃ i, (A i).trace) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount S θ h) = 2 * μH[1] S := by
  let T : ℕ → Set ℂ := fun i => S ∩ disjointed (fun j => (A j).trace) i
  have hTm (i : ℕ) : MeasurableSet (T i) :=
    hS.inter (MeasurableSet.disjointed (fun j => (A j).isCompact_trace.measurableSet) i)
  have hdis : Pairwise (fun i j => Disjoint (T i) (T j)) :=
    pairwise_disjoint_mono (disjoint_disjointed (fun j => (A j).trace))
      (fun _ => 𝒥                  )
  have heq : (⋃ i, T i) = S := by
    rw [← 𝓢            , iUnion_disjointed, 𝒬                             hcover]
  have hsub (i : ℕ) : T i ⊆ (A i).trace :=
    𝒥.trans                   (disjointed_subset _ i)
  have hdata (i : ℕ) := (A i).crofton_subset (T i) (hTm i) (hsub i)
  have h := crofton_disjoint_union T hTm hdis (fun i => (hdata i).1)
    (fun i => (hdata i).2.1) (fun i => (hdata i).2.2)
  simpa only [heq] using h
end EHP
end
section
open Polynomial MeasureTheory Filter Metric Topology
open scoped Topology ENNReal NNReal
namespace EHP
theorem abs_normalProjection_le (θ : ℝ) (z : ℂ) : |normalProjection θ z| ≤ ‖z‖ := by
  have hunit : ‖𝒣        (-(θ : ℂ) * 𝒞     )‖ = 1 := by
    simpa only [𝖞              ] using 𝓀                          (-θ)
  exact (Ď                     _).trans_eq (by rw [norm_mul, hunit, one_mul])
theorem AnalyticArc.projection_bound_subset (A : AnalyticArc) (S : Set ℂ)
    (hS : MeasurableSet S) (hsub : S ⊆ A.trace) (θ : ℝ) :
    (∫⁻ h : ℝ, curveIntersectionCount S θ h) ≤ μH[1] S := by
  obtain ⟨T, hTm, hTI, hT⟩ := A.borel_subset_representation S hS hsub
  have hinjT := A.injective.mono (𝓁           hTI)
  have hanT : ∀ z ∈ 𝒠           '' T, AnalyticAt ℂ A.map z :=
    fun z hz => A.analytic z (𝓁           hTI hz)
  rw [← hT]
  change (∫⁻ h : ℝ, curveIntersectionCount ((fun t : ℝ => A.map t) '' T) θ h) ≤
    μH[1] ((fun t : ℝ => A.map t) '' T)
  rw [projection_count_integral_on A.map T hTm hinjT hanT,
    length_image_real_subset A.map A.left A.right T hTm hTI
      A.injective A.analytic A.derivative_ne_zero]
  apply lintegral_mono
  intro t
  exact (𝔍                     (abs_normalProjection_le θ (deriv A.map t))).trans_eq
    (by simp [enorm_eq_nnnorm])
theorem projection_properties_of_countable_analytic_cover
    (S : Set ℂ) (hS : MeasurableSet S) (A : ℕ → AnalyticArc)
    (hcover : S ⊆ ⋃ i, (A i).trace) :
    Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount S θ h) ∧
      ∀ θ, (∫⁻ h : ℝ, curveIntersectionCount S θ h) ≤ μH[1] S := by
  classical
  let T : ℕ → Set ℂ := fun i => S ∩ disjointed (fun j => (A j).trace) i
  have hTm (i : ℕ) : MeasurableSet (T i) :=
    hS.inter (MeasurableSet.disjointed (fun j => (A j).isCompact_trace.measurableSet) i)
  have hdis : Pairwise (fun i j => Disjoint (T i) (T j)) :=
    pairwise_disjoint_mono (disjoint_disjointed (fun j => (A j).trace))
      (fun _ => 𝒥                  )
  have heq : (⋃ i, T i) = S := by
    rw [← 𝓢            , iUnion_disjointed, 𝒬                             hcover]
  have hsub (i : ℕ) : T i ⊆ (A i).trace :=
    𝒥.trans                   (disjointed_subset _ i)
  have hdata (i : ℕ) := (A i).crofton_subset (T i) (hTm i) (hsub i)
  have hsum (θ : ℝ) : (∫⁻ h : ℝ, curveIntersectionCount S θ h) =
      ∑' i, ∫⁻ h : ℝ, curveIntersectionCount (T i) θ h := by
    rw [← heq]
    simp_rw [curveIntersectionCount_iUnion T hdis]
    exact lintegral_tsum (fun i => (hdata i).1 θ)
  constructor
  · simp_rw [hsum]
    exact Measurable.tsum (fun i => (hdata i).2.1)
  · intro θ
    rw [hsum, ← heq, measure_iUnion hdis hTm]
    apply 𝖂                
    intro i
    exact (A i).projection_bound_subset (T i) (hTm i) (hsub i) θ
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem normalProjection_rotated_line (θ h x : ℝ) :
    normalProjection θ
      (𝒣        ((θ : ℂ) * 𝒞     ) * ((x : ℂ) + (h : ℂ) * 𝒞     )) = h := by
  unfold normalProjection
  rw [← mul_assoc, ← 𝔂           ]
  simp
theorem exists_rotated_line_parameter (θ h : ℝ) (z : ℂ)
    (hz : normalProjection θ z = h) :
    ∃ x : ℝ, 𝒣        ((θ : ℂ) * 𝒞     ) *
      ((x : ℂ) + (h : ℂ) * 𝒞     ) = z := by
  let w := 𝒣        (-(θ : ℂ) * 𝒞     ) * z
  have him : w.im = h := hz
  refine ⟨w.re, ?_⟩
  rw [← him, 𝖜             ]
  dsimp [w]
  rw [← mul_assoc, ← 𝔂           ]
  simp
theorem curveIntersectionCount_mono {S T : Set ℂ} (hST : S ⊆ T) (θ h : ℝ) :
    curveIntersectionCount S θ h ≤ curveIntersectionCount T θ h := by
  apply ENat.toENNReal_mono
  exact Set.encard_mono (fun z hz => ⟨hST hz.1, hz.2⟩)
end EHP
end
section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
theorem normalProjection_sub (θ : ℝ) (z w : ℂ) :
    normalProjection θ (z - w) = normalProjection θ z - normalProjection θ w := by
  simp [normalProjection, mul_sub, 𝔷          ]
end EHP
end
section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
def realPart (p : ℂ[X]) : ℝ[X] := 𝔐                 ⟨p.toFinsupp.coeff.mapRange 𝖝       (by simp)⟩
@[simp] theorem realPart_coeff (p : ℂ[X]) (j : ℕ) :
    (realPart p).coeff j = (p.coeff j).re := rfl
theorem realPart_natDegree_le (p : ℂ[X]) : (realPart p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [coeff_eq_zero_of_natDegree_lt hj]
theorem realPart_eval (p : ℂ[X]) (x : ℝ) :
    (realPart p).eval x = (p.eval (x : ℂ)).re := by
  rw [eval_eq_sum_range' ((realPart_natDegree_le p).trans_lt (𝓂             _)),
    eval_eq_sum_range]
  simp only [realPart_coeff, 𝖛          , ← 𝓃              , 𝓧          , 𝓸             , 𝓙             , mul_zero, sub_zero]
def circleSlice (p : ℂ[X]) (u : ℂ) (h : ℝ) : ℝ[X] :=
  let q := p.comp (C u * X + C (u * (h : ℂ) * 𝒞     ))
  realPart q ^ 2 + imaginaryPart q ^ 2 - 1
theorem circleSlice_eval (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (circleSlice p u h).eval x =
      ‖p.eval (u * ((x : ℂ) + (h : ℂ) * 𝒞     ))‖ ^ 2 - 1 := by
  simp only [circleSlice, eval_sub, eval_add, eval_pow, eval_one, realPart_eval, imaginaryPart_eval]
  have H := 𝒺                     
    ((p.comp (C u * X + C (u * (h : ℂ) * 𝒞     ))).eval (x : ℂ))
  simp only [𝓇                ] at H
  have he : (p.comp (C u * X + C (u * (h : ℂ) * 𝒞     ))).eval (x : ℂ) =
      p.eval (u * ((x : ℂ) + (h : ℂ) * 𝒞     )) := by
    simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X]
    congr 1
    ring
  rw [he] at H ⊢
  nlinarith
theorem circleSlice_degree_and_top_coeff (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (u : ℂ) (hu : ‖u‖ = 1) (h : ℝ) :
    (circleSlice p u h).natDegree ≤ 2 * p.natDegree ∧
      (circleSlice p u h).coeff (2 * p.natDegree) = 1 := by
  let q := p.comp (C u * X + C (u * (h : ℂ) * 𝒞     ))
  have hq : q.natDegree ≤ p.natDegree := by
    refine natDegree_comp_le.trans ?_
    have hl : (C u * X + C (u * (h : ℂ) * 𝒞     )).natDegree ≤ 1 := natDegree_linear_le
    simpa only [𝕓       ] using Nat.mul_le_mul_left p.natDegree hl
  have hre : (realPart q).natDegree ≤ p.natDegree := (realPart_natDegree_le q).trans hq
  have him : (imaginaryPart q).natDegree ≤ p.natDegree := (imaginaryPart_natDegree_le q).trans hq
  have hu0 : u ≠ 0 := by intro he; simp only [he, norm_zero, zero_ne_one] at hu
  have htop : q.coeff p.natDegree = u ^ p.natDegree := by
    have H := p.coeff_comp_degree_mul_degree (q := C u * X + C (u * (h : ℂ) * 𝒞     ))
      (by rw [natDegree_linear (b := u * (h : ℂ) * 𝒞     ) hu0]; decide)
    simpa only [natDegree_linear (b := u * (h : ℂ) * 𝒞     ) hu0, 𝕓       ,
      hp.leadingCoeff, leadingCoeff_linear hu0, one_mul] using H
  constructor
  · change (realPart q ^ 2 + imaginaryPart q ^ 2 - 1).natDegree ≤ 2 * p.natDegree
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply (natDegree_add_le _ _).trans
      apply max_le <;> apply natDegree_pow_le.trans <;> omega
    · simp
  · change (realPart q ^ 2 + imaginaryPart q ^ 2 - 1).coeff _ = 1
    rw [coeff_sub, coeff_add, coeff_pow_of_natDegree_le hre,
      coeff_pow_of_natDegree_le him, realPart_coeff, imaginaryPart_coeff, htop,
      coeff_one, if_neg (by omega), sub_zero]
    have H := 𝒺                      (u ^ p.natDegree)
    rw [norm_pow, hu, one_pow, one_pow] at H
    simpa only [𝓇                , ← pow_two] using H
theorem circleSlice_roots_bound (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (u : ℂ) (hu : ‖u‖ = 1) (h : ℝ) :
    {x : ℝ | ‖p.eval (u * ((x : ℂ) + (h : ℂ) * 𝒞     ))‖ = 1}.Finite ∧
    {x : ℝ | ‖p.eval (u * ((x : ℂ) + (h : ℂ) * 𝒞     ))‖ = 1}.ncard ≤
      2 * p.natDegree := by
  classical
  obtain ⟨hdeg, htop⟩ := circleSlice_degree_and_top_coeff p hp hn u hu h
  have hne : circleSlice p u h ≠ 0 := by
    intro he
    simp only [he, coeff_zero, zero_ne_one] at htop
  have hset : {x : ℝ | ‖p.eval (u * ((x : ℂ) + (h : ℂ) * 𝒞     ))‖ = 1} =
      ((circleSlice p u h).roots.toFinset : Set ℝ) := by
    ext x
    simp only [𝓉             , 𝔿          , 𝒭                 , mem_roots hne,
      IsRoot, circleSlice_eval]
    have H := norm_nonneg (p.eval (u * ((x : ℂ) + (h : ℂ) * 𝒞     )))
    constructor <;> intro he <;> nlinarith
  rw [hset]
  refine ⟨𝓱                _, ?_⟩
  rw [𝔫                ]
  exact (𝔇                      _).trans ((card_roots' _).trans hdeg)
theorem lemniscate_intersection_count_le (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (θ h : ℝ) :
    curveIntersectionCount (lemniscate p) θ h ≤ 2 * p.natDegree := by
  let u := 𝒣        ((θ : ℂ) * 𝒞     )
  let g : ℝ → ℂ := fun x => u * ((x : ℂ) + (h : ℂ) * 𝒞     )
  let T := {x : ℝ | ‖p.eval (g x)‖ = 1}
  have hgi : 𝒿               g := by
    intro x y hxy
    exact 𝓍                     (add_right_cancel (mul_left_cancel₀ (Ć                  _) hxy))
  have heq : {z | z ∈ lemniscate p ∧ normalProjection θ z = h} = g '' T := by
    ext z
    constructor
    · rintro ⟨hpz, hproj⟩
      obtain ⟨x, hx⟩ := exists_rotated_line_parameter θ h z hproj
      exact ⟨x, by simpa only [T, g, u, 𝓉             , hx, lemniscate] using hpz, hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, normalProjection_rotated_line θ h x⟩
  obtain ⟨hfinite, hcard⟩ := circleSlice_roots_bound p hp hn u
    (𝓀                          θ) h
  unfold curveIntersectionCount
  rw [heq, hgi.encard_image, ← hfinite.cast_ncard_eq]
  exact_mod_cast hcard
end EHP
end
section
open Polynomial Complex
namespace EHP
theorem derivative_realPart (p : ℂ[X]) :
    (realPart p).derivative = realPart p.derivative := by
  ext j
  simp [coeff_derivative, mul_re]
theorem derivative_imaginaryPart (p : ℂ[X]) :
    (imaginaryPart p).derivative = imaginaryPart p.derivative := by
  ext j
  simp [coeff_derivative, mul_im]
theorem circleSlice_derivative_eval (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (circleSlice p u h).derivative.eval x =
      2 * ((p.eval (u * ((x : ℂ) + (h : ℂ) * I))).re *
          (p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) * u).re +
        (p.eval (u * ((x : ℂ) + (h : ℂ) * I))).im *
          (p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) * u).im) := by
  let q := p.comp (C u * X + C (u * (h : ℂ) * I))
  have he : q.eval (x : ℂ) = p.eval (u * ((x : ℂ) + (h : ℂ) * I)) := by
    simp only [q, eval_comp, eval_add, eval_mul, eval_C, eval_X]
    congr 1
    ring
  have hd : q.derivative.eval (x : ℂ) =
      p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) * u := by
    simp only [q, derivative_comp, derivative_add, derivative_mul, derivative_C,
      derivative_X, zero_mul, mul_one, add_zero, eval_mul, eval_comp, eval_add, eval_C, eval_X,
      zero_add]
    rw [show u * (x : ℂ) + u * (h : ℂ) * I = u * ((x : ℂ) + (h : ℂ) * I) by ring]
    exact mul_comm _ _
  change (realPart q ^ 2 + imaginaryPart q ^ 2 - 1).derivative.eval x = _
  simp only [derivative_sub, derivative_add, derivative_pow, derivative_one,
    derivative_realPart, derivative_imaginaryPart, eval_sub, eval_add, eval_mul,
    eval_C, eval_pow, eval_zero, realPart_eval, imaginaryPart_eval, he, hd]
  norm_num
  ring
theorem circleSlice_tangency_log (p : ℂ[X]) (u : ℂ) (h x : ℝ)
    (hz : ‖p.eval (u * ((x : ℂ) + (h : ℂ) * I))‖ = 1)
    (hd : (circleSlice p u h).derivative.eval x = 0) :
    (I * (p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) /
      p.eval (u * ((x : ℂ) + (h : ℂ) * I))) * u).im = 0 := by
  let v := p.eval (u * ((x : ℂ) + (h : ℂ) * I))
  let k := p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) * u
  have hn : normSq v = 1 := by rw [normSq_eq_norm_sq]; simp only [v, hz, one_pow]
  have he : I * (p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) / v) * u =
      I * (k / v) := by dsimp [k]; ring
  change (I * (p.derivative.eval (u * ((x : ℂ) + (h : ℂ) * I)) / v) * u).im = 0
  rw [he]
  simp only [mul_im, I_re, I_im, zero_mul, one_mul, zero_add, div_re, hn, div_one]
  rw [circleSlice_derivative_eval] at hd
  change 2 * (v.re * k.re + v.im * k.im) = 0 at hd
  nlinarith
theorem normalProjection_zero_of_log_tangency (θ : ℝ) (a b : ℂ)
    (hab : a * b = 1) (ha : (a * exp ((θ : ℂ) * I)).im = 0) :
    normalProjection θ b = 0 := by
  have ha0 : a ≠ 0 := by intro h; simp [h] at hab
  have hb : b = a⁻¹ := by apply (mul_left_cancel₀ ha0); rw [hab, mul_inv_cancel₀ ha0]
  have he : exp (-(θ : ℂ) * I) = (exp ((θ : ℂ) * I))⁻¹ := by
    rw [neg_mul, exp_neg]
  rw [normalProjection, hb, he, ← mul_inv_rev, inv_im, ha]
  simp
end EHP
end
section
open Polynomial
namespace EHP
theorem single_critical_value_centered (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hc : IsCentered p) (v : ℂ)
    (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ → p.eval ζ = v) :
    p = X ^ p.natDegree + C v := by
  have hnpos : 0 < p.natDegree := by omega
  have hn₀ : (p.natDegree : ℂ) ≠ 0 := 𝒷.mpr             hnpos.ne'
  obtain ⟨z₀, hz₀⟩ := single_critical_value p hp hnpos v hv
  have hsub : p - C v = (X - C z₀) ^ p.natDegree := sub_eq_iff_eq_add.mpr hz₀
  change p.coeff (p.natDegree - 1) = 0 at hc
  have hnext : (p - C v).nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by simpa using hnpos), natDegree_sub_C,
      coeff_sub, coeff_C]
    simp [show p.natDegree - 1 ≠ 0 by omega, hc]
  have hh := congrArg 𝕘                 hsub
  rw [hnext, (monic_X_sub_C z₀).nextCoeff_pow, nextCoeff_X_sub_C,
    nsmul_eq_mul] at hh
  have hz : z₀ = 0 := by
    have hmul : (p.natDegree : ℂ) * (-z₀) = 0 := hh.symm
    exact neg_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hn₀)
  simpa [hz] using hz₀
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem exists_tendsto_roots_of_coeff_tendsto (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hP : ∀ k, (P k).Monic)
    (hdeg : ∀ k, (P k).natDegree = p.natDegree)
    (hcoeff : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    {a : ℂ} (ha : p.eval a = 0) :
    ∃ z : ℕ → ℂ, (∀ k, (P k).eval (z k) = 0) ∧ Tendsto z atTop (𝓝 a) := by
  classical
  let e : ℕ → (Fin (p.natDegree + 1) → ℂ) :=
    fun k j => (P k).coeff j - p.coeff j
  let δ : ℕ → ℝ := fun k => ‖e k‖ + 1 / ((k : ℝ) + 1)
  have hδpos : ∀ k, 0 < δ k := by
    intro k
    dsimp [δ]
    positivity
  have he : Tendsto e atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro j
    simpa [e] using (hcoeff j).sub (tendsto_const_nhds (x := p.coeff j))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using he.norm.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hclose : ∀ k j, ‖(P k).coeff j - p.coeff j‖ < δ k := by
    intro k j
    by_cases hj : j < p.natDegree + 1
    · have hle : ‖(P k).coeff j - p.coeff j‖ ≤ ‖e k‖ :=
        norm_le_pi_norm (e k) ⟨j, hj⟩
      exact hle.trans_lt (lt_add_of_pos_right _ (by positivity))
    · have hlt : p.natDegree < j := by omega
      rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg k]; exact hlt),
        coeff_eq_zero_of_natDegree_lt hlt, sub_self, norm_zero]
      exact hδpos k
  have hx : ∀ k, ∃ z ∈ (P k).roots,
      ‖a - z‖ < ((p.natDegree + 1) * δ k) ^ (p.natDegree : ℝ)⁻¹ * max ‖a‖ 1 := by
    intro k
    exact exists_roots_norm_sub_lt_of_norm_coeff_sub_lt (hδpos k) ha hp (hP k)
      (hdeg k) (hclose k) (IsAlgClosed.splits _)
  choose z hz hb using hx
  refine ⟨z, fun k => (mem_roots (hP k).ne_zero).mp (hz k), ?_⟩
  have hn : p.natDegree ≠ 0 := by
    intro h
    have hp1 := (hp.natDegree_eq_zero).mp h
    simp [hp1] at ha
  have hpow : 0 < (p.natDegree : ℝ)⁻¹ := by positivity
  have hbzero : Tendsto
      (fun k => ((p.natDegree + 1) * δ k) ^ (p.natDegree : ℝ)⁻¹ * max ‖a‖ 1)
      atTop (𝓝 0) := by
    have hm : Tendsto (fun k => ((p.natDegree : ℝ) + 1) * δ k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (p.natDegree : ℝ) + 1)).mul hδ
    have h := (Real.continuousAt_rpow_const 0 (p.natDegree : ℝ)⁻¹
      (Or.inr hpow.le)).tendsto.comp hm
    simpa [Real.zero_rpow hpow.ne'] using h.mul_const (max ‖a‖ 1)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun k => norm_nonneg _) (fun k => by simpa [norm_sub_rev] using (hb k).le)
    hbzero
theorem tendsto_eval_of_coeff_tendsto (P : ℕ → ℂ[X]) (p : ℂ[X]) (n : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ n) (hp : p.natDegree ≤ n)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (z : ℕ → ℂ) (a : ℂ) (hz : Tendsto z atTop (𝓝 a)) :
    Tendsto (fun k => (P k).eval (z k)) atTop (𝓝 (p.eval a)) := by
  have he : ∀ k, (P k).eval (z k) =
      ∑ j ∈ 𝒳         (n + 1), (P k).coeff j * z k ^ j :=
    fun k => eval_eq_sum_range' ((hP k).trans_lt (𝓂             n)) _
  simp_rw [he, eval_eq_sum_range' (hp.trans_lt (𝓂             n))]
  exact tendsto_finsetSum _ fun j _ => (hc j).mul (hz.pow j)
def normalizedDerivative (p : ℂ[X]) : ℂ[X] :=
  C (p.natDegree : ℂ)⁻¹ * p.derivative
theorem normalizedDerivative_monic (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    (normalizedDerivative p).Monic := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [normalizedDerivative, Monic, leadingCoeff_mul, hp.leadingCoeff, hnz]
theorem normalizedDerivative_natDegree (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (normalizedDerivative p).natDegree = p.natDegree - 1 := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [normalizedDerivative, natDegree_C_mul (inv_ne_zero hnz), natDegree_derivative]
theorem normalizedDerivative_eval_zero_iff (p : ℂ[X]) (hn : 0 < p.natDegree) (ζ : ℂ) :
    (normalizedDerivative p).eval ζ = 0 ↔ IsCriticalPoint p ζ := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [normalizedDerivative, IsCriticalPoint, hnz]
theorem exists_tendsto_criticalPoints_of_coeff_tendsto (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
    (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    {ζ : ℂ} (hζ : IsCriticalPoint p ζ) :
    ∃ z : ℕ → ℂ, (∀ k, IsCriticalPoint (P k) (z k)) ∧ Tendsto z atTop (𝓝 ζ) := by
  have hkn : ∀ k, 0 < (P k).natDegree := fun k => by rw [hd k]; exact hn
  obtain ⟨z, hz, hlim⟩ := exists_tendsto_roots_of_coeff_tendsto
    (normalizedDerivative p) (fun k => normalizedDerivative (P k))
    (normalizedDerivative_monic p hp hn)
    (fun k => normalizedDerivative_monic (P k) (hP k) (hkn k))
    (fun k => by rw [normalizedDerivative_natDegree _ (hkn k),
      normalizedDerivative_natDegree _ hn, hd k])
    (fun j => by
      simp only [normalizedDerivative, coeff_C_mul, coeff_derivative, hd]
      exact tendsto_const_nhds.mul ((hc (j + 1)).mul tendsto_const_nhds))
    ((normalizedDerivative_eval_zero_iff p hn ζ).mpr hζ)
  exact ⟨z, fun k => (normalizedDerivative_eval_zero_iff (P k) (hkn k) (z k)).mp (hz k),
    hlim⟩
theorem critical_value_bound_of_coeff_tendsto_variable (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
    (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (M : ℕ → ℝ) (m : ℝ) (hlimM : Tendsto M atTop (𝓝 m))
    (hM : ∀ k ζ, IsCriticalPoint (P k) ζ → ‖(P k).eval ζ‖ ≤ M k)
    {ζ : ℂ} (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖ ≤ m := by
  obtain ⟨z, hz, hlim⟩ := exists_tendsto_criticalPoints_of_coeff_tendsto
    p P hp hn hP hd hc hζ
  have he := tendsto_eval_of_coeff_tendsto P p p.natDegree
    (fun k => (hd k).le) le_rfl hc z ζ hlim
  exact le_of_tendsto_of_tendsto he.norm hlimM
    (𝓬                        (fun k => hM k (z k) (hz k)))
theorem eq_power_of_critical_values_vanish (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (M : ℕ → ℝ) (hlimM : Tendsto M atTop (𝓝 0))
    (hM : ∀ k ζ, IsCriticalPoint (P k) ζ → ‖(P k).eval ζ‖ ≤ M k) :
    p = X ^ p.natDegree := by
  have hcrit : ∀ ζ, IsCriticalPoint p ζ → p.eval ζ = 0 := by
    intro ζ hζ
    exact norm_eq_zero.mp (le_antisymm
      (critical_value_bound_of_coeff_tendsto_variable p P hp (by omega) hP hd hc M 0
        hlimM hM hζ) (norm_nonneg _))
  simpa using single_critical_value_centered p hp hn hcenter 0 hcrit
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
def monicFromCoefficients (n : ℕ) (a : Fin n → ℂ) : ℂ[X] :=
  X ^ n + 𝔥            n a
theorem monicFromCoefficients_monic (n : ℕ) (a : Fin n → ℂ) :
    (monicFromCoefficients n a).Monic := by
  apply (monic_X_pow n).add_of_left
  simpa only [degree_X_pow] using 𝓈                      a
theorem monicFromCoefficients_natDegree (n : ℕ) (a : Fin n → ℂ) :
    (monicFromCoefficients n a).natDegree = n := by
  rw [monicFromCoefficients, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa only [degree_X_pow] using 𝓈                      a
theorem monicFromCoefficients_coeff_low (n : ℕ) (a : Fin n → ℂ) (j : Fin n) :
    (monicFromCoefficients n a).coeff j = a j := by
  simp [monicFromCoefficients, coeff_X_pow, j.isLt.ne, 𝓫                               a j.isLt]
theorem monicFromCoefficients_coeff_high (n : ℕ) (a : Fin n → ℂ) (j : ℕ)
    (hj : n ≤ j) :
    (monicFromCoefficients n a).coeff j = if j = n then 1 else 0 := by
  simp [monicFromCoefficients, 𝓩                                a hj, coeff_X_pow]
theorem continuous_monicFromCoefficients_coeff (n j : ℕ) :
    Continuous (fun a : Fin n → ℂ => (monicFromCoefficients n a).coeff j) := by
  by_cases hj : j < n
  · have he : (fun a : Fin n → ℂ => (monicFromCoefficients n a).coeff j) =
        fun a => a ⟨j, hj⟩ := by
      funext a
      exact monicFromCoefficients_coeff_low n a ⟨j, hj⟩
    rw [he]
    exact continuous_apply _
  · have he : (fun a : Fin n → ℂ => (monicFromCoefficients n a).coeff j) =
        fun _ => if j = n then 1 else 0 := by
      funext a
      exact monicFromCoefficients_coeff_high n a j (by omega)
    rw [he]
    exact continuous_const
theorem monicFromCoefficients_centered (n : ℕ) (hn : 0 < n) (a : Fin n → ℂ) :
    IsCentered (monicFromCoefficients n a) ↔ a ⟨n - 1, by omega⟩ = 0 := by
  rw [IsCentered, monicFromCoefficients_natDegree]
  exact congrArg (fun z : ℂ => z = 0)
    (monicFromCoefficients_coeff_low n a ⟨n - 1, by omega⟩) |>.to_iff
theorem monicFromCoefficients_eq_power_iff (n : ℕ) (a : Fin n → ℂ) :
    monicFromCoefficients n a = X ^ n ↔ a = 0 := by
  constructor
  · intro h
    funext j
    have hc := congrArg (fun p : ℂ[X] => p.coeff j) h
    rw [monicFromCoefficients_coeff_low] at hc
    simpa [coeff_X_pow, j.isLt.ne] using hc
  · rintro rfl
    simp [monicFromCoefficients]
theorem monicFromCoefficients_toFn (p : ℂ[X]) (hp : p.Monic) :
    monicFromCoefficients p.natDegree (𝒡            p.natDegree p) = p := by
  ext j
  by_cases hj : j < p.natDegree
  · rw [monicFromCoefficients_coeff_low _ _ ⟨j, hj⟩]
    rfl
  · rw [monicFromCoefficients_coeff_high _ _ j (by omega)]
    by_cases h : j = p.natDegree
    · subst j
      simp [hp.coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [h]
def criticalBoundedCoefficients (n : ℕ) (M : ℝ) : Set (Fin n → ℂ) :=
  {a | IsCentered (monicFromCoefficients n a) ∧
    ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
      ‖(monicFromCoefficients n a).eval ζ‖ ≤ M}
theorem exists_critical_value_lower_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) → ‖a‖ = 1 →
      ∃ ζ : ℂ, IsCriticalPoint (monicFromCoefficients n a) ζ ∧
        ε < ‖(monicFromCoefficients n a).eval ζ‖ := by
  classical
  by_contra! h
  have hex : ∀ k : ℕ, ∃ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) ∧ ‖a‖ = 1 ∧
      ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
        ‖(monicFromCoefficients n a).eval ζ‖ ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    exact h (1 / ((k : ℝ) + 1)) (by positivity)
  choose a hac han hab using hex
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).tendsto_subseq
    (fun k => by simpa [Metric.mem_sphere, dist_zero_right] using han k)
  have hcoeff : ∀ j, Tendsto
      (fun k => (monicFromCoefficients n (a (φ k))).coeff j) atTop
      (𝓝 ((monicFromCoefficients n v).coeff j)) :=
    fun j => (continuous_monicFromCoefficients_coeff n j).tendsto v |>.comp hlim
  have hcenter : IsCentered (monicFromCoefficients n v) := by
    change (monicFromCoefficients n v).coeff ((monicFromCoefficients n v).natDegree - 1) = 0
    rw [monicFromCoefficients_natDegree]
    have hz : ∀ k, (monicFromCoefficients n (a (φ k))).coeff (n - 1) = 0 := by
      intro k
      simpa [IsCentered, monicFromCoefficients_natDegree] using hac (φ k)
    exact tendsto_nhds_unique (hcoeff (n - 1))
      (by simpa only [hz] using (tendsto_const_nhds (x := (0 : ℂ))))
  have heq : monicFromCoefficients n v = X ^ n := by
    have hvanish := eq_power_of_critical_values_vanish
      (monicFromCoefficients n v) (fun k => monicFromCoefficients n (a (φ k)))
      (monicFromCoefficients_monic n v) (by simpa only [monicFromCoefficients_natDegree])
      hcenter (fun k => monicFromCoefficients_monic n (a (φ k)))
      (fun k => by simp only [monicFromCoefficients_natDegree]) hcoeff
      (fun k => 1 / ((φ k : ℝ) + 1))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      (fun k => hab (φ k))
    simpa only [monicFromCoefficients_natDegree] using hvanish
  have hvzero := (monicFromCoefficients_eq_power_iff n v).mp heq
  simp [hvzero] at hv
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
def scaledCoefficients (n : ℕ) (s : ℝ) (a : Fin n → ℂ) : Fin n → ℂ :=
  fun j => (s : ℂ) ^ (n - j.val) * a j
@[simp] theorem scaledCoefficients_zero (n : ℕ) (a : Fin n → ℂ) :
    scaledCoefficients n 0 a = 0 := by
  funext j
  simp [scaledCoefficients, show n - j.val ≠ 0 by omega]
@[simp] theorem scaledCoefficients_one (n : ℕ) (a : Fin n → ℂ) :
    scaledCoefficients n 1 a = a := by
  funext j
  simp [scaledCoefficients]
theorem continuous_scaledCoefficients (n : ℕ) (a : Fin n → ℂ) :
    Continuous (fun s : ℝ => scaledCoefficients n s a) := by
  apply continuous_pi
  intro j
  exact (𝒤.pow                      _).mul continuous_const
theorem scaledCoefficients_centered (n : ℕ) (hn : 0 < n) (s : ℝ) (a : Fin n → ℂ)
    (hc : IsCentered (monicFromCoefficients n a)) :
    IsCentered (monicFromCoefficients n (scaledCoefficients n s a)) := by
  rw [monicFromCoefficients_centered n hn] at hc ⊢
  simp [scaledCoefficients, hc]
theorem monicFromCoefficients_scaled (n : ℕ) (s : ℝ) (hs : s ≠ 0)
    (a : Fin n → ℂ) :
    monicFromCoefficients n (scaledCoefficients n s a) =
      C ((s : ℂ) ^ n) * (monicFromCoefficients n a).comp (C (s : ℂ)⁻¹ * X) := by
  have hsc : (s : ℂ) ≠ 0 := 𝒨.mpr                   hs
  ext j
  rw [coeff_C_mul, comp_C_mul_X_coeff]
  by_cases hj : j < n
  · rw [monicFromCoefficients_coeff_low n (scaledCoefficients n s a) ⟨j, hj⟩,
      monicFromCoefficients_coeff_low n a ⟨j, hj⟩]
    simp only [scaledCoefficients, pow_sub₀ _ hsc hj.le, inv_pow]
    ring
  · rw [monicFromCoefficients_coeff_high n _ j (by omega),
      monicFromCoefficients_coeff_high n _ j (by omega)]
    split_ifs with h
    · subst j
      simp [inv_pow, pow_ne_zero n hsc]
    · simp
theorem scaledCoefficients_critical_bound (n : ℕ) (s : ℝ) (hs : 0 < s)
    (a : Fin n → ℂ) (M : ℝ)
    (hM : ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
      ‖(monicFromCoefficients n a).eval ζ‖ ≤ M) :
    ∀ ζ, IsCriticalPoint (monicFromCoefficients n (scaledCoefficients n s a)) ζ →
      ‖(monicFromCoefficients n (scaledCoefficients n s a)).eval ζ‖ ≤ s ^ n * M := by
  intro ζ hζ
  have hsc : (s : ℂ) ≠ 0 := 𝒨.mpr                   hs.ne'
  rw [IsCriticalPoint, monicFromCoefficients_scaled n s hs.ne',
    derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp] at hζ
  have hcrit : IsCriticalPoint (monicFromCoefficients n a) ((s : ℂ)⁻¹ * ζ) := by
    simpa [IsCriticalPoint, hsc] using hζ
  rw [monicFromCoefficients_scaled n s hs.ne', eval_mul, eval_C, eval_comp,
    eval_mul, eval_C, eval_X, norm_mul, norm_pow, 𝒱             , 𝒩            , abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left (hM _ hcrit) (pow_nonneg hs.le n)
theorem exists_normalized_scaledCoefficients (n : ℕ) (a : Fin n → ℂ) (ha : 1 < ‖a‖) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ‖scaledCoefficients n s a‖ = 1 := by
  have hcont := (continuous_scaledCoefficients n a).norm
  have hm : (1 : ℝ) ∈ Set.Icc (‖scaledCoefficients n 0 a‖) (‖scaledCoefficients n 1 a‖) := by
    simp only [scaledCoefficients_zero, norm_zero, scaledCoefficients_one, Set.mem_Icc]
    exact ⟨by norm_num, ha.le⟩
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    hcont.continuousOn hm
  refine ⟨s, lt_of_le_of_ne hs.1 ?_, hs.2, he⟩
  intro hz
  simp [← hz] at he
theorem norm_le_inv_pow_of_scaled_norm_one (n : ℕ) (s : ℝ) (hs : 0 < s)
    (hs1 : s ≤ 1) (a : Fin n → ℂ) (hnorm : ‖scaledCoefficients n s a‖ = 1) :
    ‖a‖ ≤ (s ^ n)⁻¹ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have hle := norm_le_pi_norm (scaledCoefficients n s a) j
  rw [hnorm] at hle
  have hc : s ^ (n - j.val) * ‖a j‖ ≤ 1 := by
    simpa [scaledCoefficients, norm_mul, norm_pow, 𝒱             , 𝒩            , abs_of_pos hs] using hle
  have hp : s ^ n ≤ s ^ (n - j.val) := pow_le_pow_of_le_one hs.le hs1 (𝓾       _ _)
  rw [inv_eq_one_div]
  apply (le_div_iff₀ (pow_pos hs n)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hp (norm_nonneg (a j))]
theorem exists_norm_bound_of_critical_values (n : ℕ) (hn : 2 ≤ n) (M : ℝ) :
    ∃ B : ℝ, ∀ a ∈ criticalBoundedCoefficients n M, ‖a‖ ≤ B := by
  obtain ⟨ε, hε, hgap⟩ := exists_critical_value_lower_bound n hn
  refine ⟨max 1 (M / ε), ?_⟩
  intro a ha
  by_cases ha1 : ‖a‖ ≤ 1
  · exact ha1.trans (le_max_left _ _)
  · obtain ⟨s, hs, hs1, hnorm⟩ := exists_normalized_scaledCoefficients n a (lt_of_not_ge ha1)
    obtain ⟨ζ, hζ, hζgap⟩ := hgap (scaledCoefficients n s a)
      (scaledCoefficients_centered n (by omega) s a ha.1) hnorm
    have hb := scaledCoefficients_critical_bound n s hs a M ha.2 ζ hζ
    have hεM : ε < s ^ n * M := hζgap.trans_le hb
    have hinv : (s ^ n)⁻¹ ≤ M / ε := by
      apply (le_div_iff₀ hε).mpr
      apply (mul_le_mul_iff_right₀ (pow_pos hs n)).mp
      simpa [mul_assoc, mul_comm, mul_left_comm, pow_ne_zero n hs.ne'] using hεM.le
    exact (norm_le_inv_pow_of_scaled_norm_one n s hs hs1 a hnorm).trans
      (hinv.trans (le_max_right _ _))
end EHP
end
section
open Polynomial
namespace EHP
def deformationQuotient (p : ℂ[X]) : ℂ[X] := p ^ 2 / p.derivative
def deformationRemainder (p : ℂ[X]) : ℂ[X] := p ^ 2 % p.derivative
theorem deformation_division (p : ℂ[X]) :
    p ^ 2 = p.derivative * deformationQuotient p + deformationRemainder p := by
  exact (EuclideanDomain.div_add_mod (p ^ 2) p.derivative).symm
theorem deformationRemainder_natDegree_lt (p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    (deformationRemainder p).natDegree < p.natDegree - 1 := by
  have hd : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
  simpa [deformationRemainder, natDegree_derivative] using natDegree_mod_lt (p ^ 2) hd
end EHP
end
section
open Polynomial
namespace EHP
def universalMonic (n : ℕ) : (MvPolynomial (Fin n) ℂ)[X] :=
  X ^ n + 𝔥            n (fun j => 𝓹           j)
theorem universalMonic_monic (n : ℕ) : (universalMonic n).Monic := by
  apply (monic_X_pow n).add_of_left
  simpa only [degree_X_pow] using 𝓈                      (fun j : Fin n =>
    (𝓹           j : MvPolynomial (Fin n) ℂ))
theorem universalMonic_natDegree (n : ℕ) : (universalMonic n).natDegree = n := by
  rw [universalMonic, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa only [degree_X_pow] using 𝓈                      (fun j : Fin n =>
      (𝓹           j : MvPolynomial (Fin n) ℂ))
theorem universalMonic_specialize (n : ℕ) (a : Fin n → ℂ) :
    (universalMonic n).map (𝒧              a) = monicFromCoefficients n a := by
  ext j
  by_cases hj : j < n
  · simp [universalMonic, monicFromCoefficients, coeff_X_pow, hj.ne, 𝓫                               _ hj]
  · simp [universalMonic, monicFromCoefficients, 𝓩                                _ (by omega : n ≤ j)]
def universalNormalizedDerivative (n : ℕ) : (MvPolynomial (Fin n) ℂ)[X] :=
  C (𝒯           (n : ℂ)⁻¹) * (universalMonic n).derivative
theorem universalNormalizedDerivative_monic (n : ℕ) (hn : 0 < n) :
    (universalNormalizedDerivative n).Monic := by
  apply monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [leadingCoeff_derivative, (universalMonic_monic n).leadingCoeff,
    universalMonic_natDegree, one_mul]
  have hnc : (n : ℂ) ≠ 0 := 𝒷.mpr             hn.ne'
  simpa only [← map_natCast (𝒯           : ℂ →+* MvPolynomial (Fin n) ℂ),
    ← map_mul, inv_mul_cancel₀ hnc, map_one]
theorem universalNormalizedDerivative_specialize (n : ℕ) (a : Fin n → ℂ) :
    (universalNormalizedDerivative n).map (𝒧              a) =
      C (n : ℂ)⁻¹ * (monicFromCoefficients n a).derivative := by
  simp only [universalNormalizedDerivative, 𝔙              , 𝓴            , 𝓠               , ← derivative_map, universalMonic_specialize]
theorem polynomial_mod_C_mul (p q : ℂ[X]) (a : ℂ) (ha : a ≠ 0) :
    p % (C a * q) = p % q := by
  rw [EuclideanDomain.mod_eq_sub_mul_div, EuclideanDomain.mod_eq_sub_mul_div, div_C_mul]
  congr 1
  rw [mul_assoc, mul_left_comm q, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]
def universalTargetRemainder (n : ℕ) (G : ℂ[X]) : (MvPolynomial (Fin n) ℂ)[X] :=
  (G.map 𝒯          ).comp (universalMonic n) %ₘ universalNormalizedDerivative n
theorem universalTargetRemainder_specialize (n : ℕ) (hn : 0 < n)
    (G : ℂ[X]) (a : Fin n → ℂ) :
    (universalTargetRemainder n G).map (𝒧              a) =
      G.comp (monicFromCoefficients n a) % (monicFromCoefficients n a).derivative := by
  rw [universalTargetRemainder, map_modByMonic _ (universalNormalizedDerivative_monic n hn)]
  have hg : (G.map 𝒯          ).map (𝒧              a) = G := by
    ext j
    simp
  rw [𝔗               , hg, universalMonic_specialize,
    universalNormalizedDerivative_specialize]
  have hmon : (C (n : ℂ)⁻¹ * (monicFromCoefficients n a).derivative).Monic := by
    rw [← universalNormalizedDerivative_specialize n a]
    exact (universalNormalizedDerivative_monic n hn).map (𝒧              a)
  rw [modByMonic_eq_mod _ hmon]
  exact polynomial_mod_C_mul _ _ _ (inv_ne_zero (𝒷.mpr             hn.ne'))
theorem analytic_targetRemainder_coeff (n : ℕ) (hn : 0 < n) (G : ℂ[X]) (j : ℕ) :
    AnalyticOnNhd ℂ
      (fun a : Fin n → ℂ =>
        (G.comp (monicFromCoefficients n a) % (monicFromCoefficients n a).derivative).coeff j)
      𝒸     := by
  have h := AnalyticOnNhd.eval_mvPolynomial ((universalTargetRemainder n G).coeff j)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  funext a
  have he := congrArg (fun p : ℂ[X] => p.coeff j)
    (universalTargetRemainder_specialize n hn G a)
  simpa only [coeff_map] using he.symm
end EHP
end
section
open Polynomial
namespace EHP
def universalTargetQuotient (n : ℕ) (G : ℂ[X]) : (MvPolynomial (Fin n) ℂ)[X] :=
  C (𝒯           (n : ℂ)⁻¹) *
    ((G.map 𝒯          ).comp (universalMonic n) /ₘ universalNormalizedDerivative n)
theorem universalTargetQuotient_specialize (n : ℕ) (hn : 0 < n)
    (G : ℂ[X]) (a : Fin n → ℂ) :
    (universalTargetQuotient n G).map (𝒧              a) =
      G.comp (monicFromCoefficients n a) / (monicFromCoefficients n a).derivative := by
  rw [universalTargetQuotient, 𝔙              , 𝓴            , 𝓠               , map_divByMonic _ (universalNormalizedDerivative_monic n hn)]
  have hg : (G.map 𝒯          ).map (𝒧              a) = G := by
    ext j
    simp
  rw [𝔗               , hg, universalMonic_specialize,
    universalNormalizedDerivative_specialize]
  have hmon : (C (n : ℂ)⁻¹ * (monicFromCoefficients n a).derivative).Monic := by
    rw [← universalNormalizedDerivative_specialize n a]
    exact (universalNormalizedDerivative_monic n hn).map (𝒧              a)
  rw [divByMonic_eq_div _ hmon, div_C_mul, inv_inv, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ (𝒷.mpr             hn.ne'), C_1, one_mul]
theorem analytic_universal_eval (n : ℕ) (Q : (MvPolynomial (Fin n) ℂ)[X]) :
    AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ => (Q.map (𝒧              x.1)).eval x.2)
      𝒸     := by
  induction Q using 𝕞                     with
  | add p q hp hq =>
      simpa only [𝕝              , eval_add, Pi.add_apply] using! hp.add hq
  | monomial j a =>
      have ha := AnalyticOnNhd.eval_continuousLinearMap
        (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ) a
      have hz : AnalyticOnNhd ℂ (fun x : (Fin n → ℂ) × ℂ => x.2) 𝒸     :=
        fun x _ => (ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ).analyticAt x
      simpa only [map_monomial, eval_monomial, Pi.pow_apply] using! ha.mul (hz.pow j)
theorem analytic_targetQuotient_eval (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ =>
        (G.comp (monicFromCoefficients n x.1) /
          (monicFromCoefficients n x.1).derivative).eval x.2) 𝒸     := by
  simpa only [universalTargetQuotient_specialize n hn G] using
    analytic_universal_eval n (universalTargetQuotient n G)
end EHP
end
section
open Polynomial Filter Set
open scoped Topology NNReal
namespace EHP
theorem monic_sub_C_of_positive_degree (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (w : ℂ) : (p - C w).Monic :=
  hp.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hn))
theorem norm_le_of_monic_eval_le_one (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (C₀ : ℝ) (hC : 0 ≤ C₀)
    (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀) (z : ℂ) (hz : ‖p.eval z‖ ≤ 1) :
    ‖z‖ ≤ C₀ + 2 := by
  let q := p - C (p.eval z)
  let B : ℝ≥0 := ⟨C₀ + 1, by positivity⟩
  have hq : q.Monic := monic_sub_C_of_positive_degree p hp hn _
  have hd : q.natDegree = p.natDegree := natDegree_sub_C
  have hcoeff (j : ℕ) (hj : j < q.natDegree) : ‖q.coeff j‖₊ ≤ B := by
    apply NNReal.coe_le_coe.mp
    change ‖q.coeff j‖ ≤ C₀ + 1
    have H := hc j (by simpa only [hd] using hj)
    dsimp [q]
    rw [coeff_sub, coeff_C]
    split_ifs with hj0
    · exact (norm_sub_le _ _).trans (add_le_add H hz)
    · simpa only [sub_zero] using H.trans (by linarith)
  have hcb : q.cauchyBound ≤ B + 1 := by
    simp only [cauchyBound, hq.leadingCoeff, nnnorm_one, div_one]
    exact add_le_add (𝕄          (fun j hj => hcoeff j (𝓌.mp             hj))) le_rfl
  have hzroot : q.IsRoot z := by simp [q, IsRoot]
  have H := (hzroot.norm_lt_cauchyBound hq.ne_zero).le.trans hcb
  have HR : ‖z‖ ≤ (B : ℝ) + 1 := by exact_mod_cast H
  change ‖z‖ ≤ (C₀ + 1) + 1 at HR
  linarith
theorem exists_uniform_lemniscate_bound (P : ℕ → ℂ[X]) (p : ℂ[X]) (n : ℕ)
    (hn : 0 < n) (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = n)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) :
    ∃ B : ℝ, 0 < B ∧ ∀ k z, z ∈ lemniscate (P k) → ‖z‖ ≤ B := by
  let a : ℕ → Fin n → ℂ := fun k j => (P k).coeff j
  have ha : Tendsto a atTop (𝓝 (fun j : Fin n => p.coeff j)) :=
    tendsto_pi_nhds.mpr (fun j => hc j)
  obtain ⟨C₀, hC, hbound⟩ := ha.cauchySeq.isBounded_range.exists_pos_norm_le
  refine ⟨C₀ + 2, by linarith, ?_⟩
  intro k z hz
  apply norm_le_of_monic_eval_le_one (P k) (hP k) (by rw [hd k]; exact hn) C₀ hC.le
  · intro j hj
    have hjn : j < n := by rwa [hd k] at hj
    exact (norm_le_pi_norm (a k) ⟨j, hjn⟩).trans (hbound (a k) ⟨k, rfl⟩)
  · exact le_of_eq hz
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem exists_entire_picard_iterates (V : E → E) (hV : Differentiable ℂ V) (a : E) :
    ∃ F : ℕ → ℂ → E,
      (∀ z, F 0 z = a) ∧
      (∀ k, F k 0 = a) ∧
      (∀ k, Differentiable ℂ (F k)) ∧
      (∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z) := by
  let A := {f : ℂ → E // Differentiable ℂ f}
  have hex (f : A) : ∃ g : ℂ → E, g 0 = a ∧ ∀ z, HasDerivAt g (V (f.val z)) z := by
    obtain ⟨g, hg0, hg⟩ := (hV.comp f.property).isExactOn_univ.with_val_at 0 a
    exact ⟨g, hg0, fun z => hg z (𝓦         z)⟩
  choose g hg0 hg using hex
  let next (f : A) : A := ⟨g f, fun z => (hg f z).differentiableAt⟩
  let initial : A := ⟨fun _ => a, differentiable_const a⟩
  let F (k : ℕ) : A := next^[k] initial
  have hnext (k : ℕ) : F (k + 1) = next (F k) := 𝓓                         next k initial
  refine ⟨fun k => (F k).val, (fun z => rfl), ?_, (fun k => (F k).property), ?_⟩
  · intro k
    cases k with
    | zero => rfl
    | succ k =>
      change (F (k + 1)).val 0 = a
      rw [hnext]
      exact hg0 (F k)
  · intro k z
    change HasDerivAt (F (k + 1)).val (V ((F k).val z)) z
    rw [hnext]
    exact hg (F k) z
theorem picard_iterates_range (V : E → E) (a : E) (F : ℕ → ℂ → E)
    (hinit : ∀ z, F 0 z = a) (hzero : ∀ k, F k 0 = a)
    (hderiv : ∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z)
    (r R M : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hsize : M * r ≤ R)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M) :
    ∀ k z, ‖z‖ ≤ r → ‖F k z - a‖ ≤ R := by
  intro k
  induction k with
  | zero => simp [hinit, hR]
  | succ k ih =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) => (hderiv k w).hasDerivWithinAt)
      (fun w hw => hbound (F k w) (ih w (by simpa using hw)))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    rw [hzero, sub_zero] at H
    exact H.trans ((mul_le_mul_of_nonneg_left hz hM).trans hsize)
theorem picard_iterates_difference (V : E → E) (a : E) (F : ℕ → ℂ → E)
    (hinit : ∀ z, F 0 z = a) (hzero : ∀ k, F k 0 = a)
    (hderiv : ∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z)
    (r R M L : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hsize : M * r ≤ R)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M)
    (hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R → ‖V x - V y‖ ≤ L * ‖x - y‖) :
    ∀ k z, ‖z‖ ≤ r → ‖F (k + 1) z - F k z‖ ≤ (M * r) * (L * r) ^ k := by
  have hrange := picard_iterates_range V a F hinit hzero hderiv r R M hr hR hM hsize hbound
  intro k
  induction k with
  | zero =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) => (hderiv 0 w).hasDerivWithinAt)
      (fun w hw => hbound (F 0 w) (hrange 0 w (by simpa using hw)))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    simp only [hzero, sub_zero] at H
    simpa only [hinit, pow_zero, mul_one] using
      H.trans (mul_le_mul_of_nonneg_left hz hM)
  | succ k ih =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) =>
        ((hderiv (k + 1) w).sub (hderiv k w)).hasDerivWithinAt)
      (fun w hw => (hlip (F (k + 1) w) (F k w)
        (hrange (k + 1) w (by simpa using hw)) (hrange k w (by simpa using hw))).trans
        (mul_le_mul_of_nonneg_left (ih w (by simpa using hw)) hL))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    simp only [Pi.sub_apply, hzero, sub_self, sub_zero] at H
    calc
      _ ≤ (L * ((M * r) * (L * r) ^ k)) * ‖z‖ := H
      _ ≤ (L * ((M * r) * (L * r) ^ k)) * r :=
        mul_le_mul_of_nonneg_left hz (by positivity)
      _ = (M * r) * (L * r) ^ (k + 1) := by ring
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem uniform_limit_of_geometric_differences (F : ℕ → ℂ → E) (a : E)
    (hinit : ∀ z, F 0 z = a) (s : Set ℂ) (C q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbound : ∀ k z, z ∈ s → ‖F (k + 1) z - F k z‖ ≤ C * q ^ k) :
    ∃ f : ℂ → E, TendstoUniformlyOn F f atTop s := by
  have hsum : Summable (fun k : ℕ => C * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C
  have HU := tendstoUniformlyOn_tsum_nat hsum hbound
  have HC : TendstoUniformlyOn (fun _ : ℕ => fun _ : ℂ => a) (fun _ => a) atTop s :=
    tendsto_const_nhds.tendstoUniformlyOn_const s
  have H := HC.add HU
  refine ⟨fun z => a + ∑' k, (F (k + 1) z - F k z), ?_⟩
  convert H using 1
  all_goals try with_reducible_and_instances rfl
  funext k z
  simp only [Pi.add_apply]
  rw [ĕ                   (fun i => F i z), hinit]
  abel
theorem exists_holomorphic_ode_of_bounds (V : E → E) (hV : Differentiable ℂ V) (a : E)
    (r R M L : ℝ) (hr : 0 < r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hsize : M * r ≤ R) (hcontract : L * r < 1)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M)
    (hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R → ‖V x - V y‖ ≤ L * ‖x - y‖) :
    ∃ f : ℂ → E, f 0 = a ∧
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, ‖f z - a‖ ≤ R) := by
  obtain ⟨F, hinit, hzero, hhol, hderiv⟩ := exists_entire_picard_iterates V hV a
  have hdiff := picard_iterates_difference V a F hinit hzero hderiv r R M L
    hr.le hR hM hL hsize hbound hlip
  obtain ⟨f, HU⟩ := uniform_limit_of_geometric_differences F a hinit (closedBall (0 : ℂ) r)
    (M * r) (L * r) (mul_nonneg hL hr.le) hcontract
    (fun k z hz => hdiff k z (by simpa using hz))
  have HL := (HU.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hhol' : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball (0 : ℂ) r) :=
    Eventually.of_forall (fun k => (hhol k).differentiableOn)
  have hfhol := HL.differentiableOn hhol' isOpen_ball
  refine ⟨f, ?_, ?_, ?_⟩
  · have H := HU.tendsto_at (mem_closedBall_self hr.le)
    exact tendsto_nhds_unique H (by simpa only [hzero] using
      (tendsto_const_nhds (x := a) : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)))
  · intro z hz
    have HD := (HL.deriv hhol' isOpen_ball).tendsto_at hz
    have HD' := HD.comp (tendsto_add_atTop_nat 1)
    have HV := (hV.continuous.continuousAt.tendsto.comp (HL.tendsto_at hz))
    have he : (fun k : ℕ => deriv (F (k + 1)) z) = fun k => V (F k z) :=
      funext (fun k => (hderiv k z).deriv)
    change Tendsto (fun k : ℕ => deriv (F (k + 1)) z) atTop (𝓝 (deriv f z)) at HD'
    rw [he] at HD'
    have hvalue : deriv f z = V (f z) := tendsto_nhds_unique HD' HV
    rw [← hvalue]
    exact (hfhol.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  · intro z hz
    have H := (HU.tendsto_at hz).sub_const a |>.norm
    apply le_of_tendsto H
    exact Eventually.of_forall (fun k =>
      picard_iterates_range V a F hinit hzero hderiv r R M hr.le hR hM hsize hbound
        k z (by simpa using hz))
theorem exists_holomorphic_ode (V : E → E) (hV : AnalyticOnNhd ℂ V 𝒸    ) (a : E) :
    ∃ r > (0 : ℝ), ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z := by
  obtain ⟨L, s, hs, hLs⟩ := (hV a (𝓦         a)).hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨R₀, hR₀, hRs⟩ := Metric.mem_nhds_iff.mp hs
  let R := R₀ / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hsubset : closedBall a R ⊆ s := by
    apply Set.Subset.trans _ hRs
    exact closedBall_subset_ball (by dsimp [R]; linarith)
  have hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R →
      ‖V x - V y‖ ≤ (L : ℝ) * ‖x - y‖ := by
    intro x y hx hy
    simpa only [dist_eq_norm] using hLs.dist_le_mul x
      (hsubset (by simpa [mem_closedBall, dist_eq_norm] using hx)) y
      (hsubset (by simpa [mem_closedBall, dist_eq_norm] using hy))
  let M : ℝ := L * R + ‖V a‖
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M := by
    intro x hx
    calc
      ‖V x‖ ≤ ‖V x - V a‖ + ‖V a‖ := norm_le_norm_sub_add _ _
      _ ≤ (L : ℝ) * ‖x - a‖ + ‖V a‖ :=
        add_le_add (hlip x a hx (by simpa using hR.le)) le_rfl
      _ ≤ M := add_le_add (mul_le_mul_of_nonneg_left hx L.coe_nonneg) le_rfl
  let r : ℝ := min (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hsize : M * r ≤ R := by
    have H := (le_div_iff₀ (by positivity : 0 < M + 1)).mp (min_le_left
      (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
    change r * (M + 1) ≤ R at H
    nlinarith
  have hcontract : (L : ℝ) * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp (min_le_right
      (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
    change r * (2 * ((L : ℝ) + 1)) ≤ 1 at H
    nlinarith
  have hd : Differentiable ℂ V := differentiableOn_univ.mp hV.differentiableOn
  obtain ⟨f, hf0, hf, _⟩ := exists_holomorphic_ode_of_bounds V hd a r R M L hr hR.le hM
    L.coe_nonneg hsize hcontract hbound hlip
  exact ⟨r, hr, f, hf0, hf⟩
end EHP
end
section
open Metric Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem holomorphic_ode_unique_on_closedBall (V : ℂ → E → E) (f g : ℂ → E)
    (r L : ℝ) (hr : 0 ≤ r) (hL : 0 ≤ L) (hsmall : L * r < 1)
    (hf : ∀ z ∈ closedBall (0 : ℂ) r, HasDerivAt f (V z (f z)) z)
    (hg : ∀ z ∈ closedBall (0 : ℂ) r, HasDerivAt g (V z (g z)) z)
    (hfg : f 0 = g 0)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) r, ‖V z (f z) - V z (g z)‖ ≤ L * ‖f z - g z‖) :
    𝔔     f g (closedBall (0 : ℂ) r) := by
  have hcontf : ContinuousOn f (closedBall (0 : ℂ) r) :=
    fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hcontg : ContinuousOn g (closedBall (0 : ℂ) r) :=
    fun z hz => (hg z hz).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun z => ‖f z - g z‖) (closedBall (0 : ℂ) r) :=
    (hcontf.sub hcontg).norm
  obtain ⟨c, hc, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
    ⟨0, mem_closedBall_self hr⟩ hcont
  have hnormc : ‖c‖ ≤ r := by simpa using hc
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => ((hf z hz).sub (hg z hz)).hasDerivWithinAt)
    (fun z hz => (hbound z hz).trans (mul_le_mul_of_nonneg_left (hmax hz) hL))
    (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr) hc
  simp only [Pi.sub_apply, hfg, sub_self, sub_zero] at H
  have H' : ‖f c - g c‖ ≤ (L * r) * ‖f c - g c‖ := by
    calc
      _ ≤ (L * ‖f c - g c‖) * ‖c‖ := H
      _ ≤ (L * ‖f c - g c‖) * r := mul_le_mul_of_nonneg_left hnormc (by positivity)
      _ = _ := by ring
  have hz : ‖f c - g c‖ = 0 := by nlinarith [norm_nonneg (f c - g c)]
  intro z hzr
  have Hlast := hmax hzr
  change ‖f z - g z‖ ≤ ‖f c - g c‖ at Hlast
  rw [hz] at Hlast
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm Hlast (norm_nonneg _)))
theorem holomorphic_ode_eventually_unique (V : E → E) (a : E)
    (hV : AnalyticAt ℂ V a) (f g : ℂ → E)
    (hf : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt f (V (f z)) z)
    (hg : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt g (V (g z)) z)
    (hf0 : f 0 = a) (hg0 : g 0 = a) : f =ᶠ[𝓝 (0 : ℂ)] g := by
  obtain ⟨L, U, hU, hLip⟩ := hV.hasStrictFDerivAt.exists_lipschitzOnWith
  have hfr : ∀ᶠ z in 𝓝 (0 : ℂ), f z ∈ U :=
    hf.self_of_nhds.continuousAt.tendsto.eventually (by
      change U ∈ 𝓝 (f 0)
      rw [hf0]
      exact hU)
  have hgr : ∀ᶠ z in 𝓝 (0 : ℂ), g z ∈ U :=
    hg.self_of_nhds.continuousAt.tendsto.eventually (by
      change U ∈ 𝓝 (g 0)
      rw [hg0]
      exact hU)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp ((hf.and hg).and (hfr.and hgr))
  let r : ℝ := min (ε / 2) (1 / (2 * ((L : ℝ) + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hre : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have hsmall : (L : ℝ) * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp
      (min_le_right (ε / 2) (1 / (2 * ((L : ℝ) + 1))))
    change r * (2 * ((L : ℝ) + 1)) ≤ 1 at H
    nlinarith
  have hb (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) :=
    hball z (closedBall_subset_ball hre hz)
  have H := holomorphic_ode_unique_on_closedBall (fun _ => V) f g r L hr.le
    L.coe_nonneg hsmall (fun z hz => (hb z hz).1.1) (fun z hz => (hb z hz).1.2)
    (hf0.trans hg0.symm) (fun z hz => by
      simpa only [dist_eq_norm] using hLip.dist_le_mul (f z) (hb z hz).2.1
        (g z) (hb z hz).2.2)
  exact 𝒴                   (closedBall_mem_nhds (0 : ℂ) hr) H
theorem holomorphic_ode_unique (V : E → E) (a : E) (hV : AnalyticAt ℂ V a)
    (f g : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ U, HasDerivAt g (V (g z)) z)
    (hf0 : f 0 = a) (hg0 : g 0 = a) : 𝔔     f g U := by
  have hfhol : AnalyticOnNhd ℂ f U :=
    (show DifferentiableOn ℂ f U from
      fun z hz => (hf z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hghol : AnalyticOnNhd ℂ g U :=
    (show DifferentiableOn ℂ g U from
      fun z hz => (hg z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  apply hfhol.eqOn_of_preconnected_of_eventuallyEq hghol hUc h0
  exact holomorphic_ode_eventually_unique V a hV f g
    (𝒴                   (hU.mem_nhds h0) hf)
    (𝒴                   (hU.mem_nhds h0) hg) hf0 hg0
end EHP
end
section
open Metric
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]
theorem exists_uniform_holomorphic_ode_radius_with_bounds (V : E → E)
    (hV : AnalyticOnNhd ℂ V 𝒸    ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ r > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ a : E, ‖a‖ ≤ B → ∃ f : ℂ → E, f 0 = a ∧
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, ‖f z - a‖ ≤ 1) ∧
      (∀ z ∈ ball (0 : ℂ) r, ‖f z - a‖ ≤ M * ‖z‖) := by
  have hK := isCompact_closedBall (0 : E) (B + 1)
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn
    (hV.continuousOn.mono (𝕅            _))
  obtain ⟨L₀, hL₀⟩ := hK.exists_bound_of_continuousOn
    (hV.fderiv.continuousOn.mono (𝕅            _))
  let M : ℝ := max M₀ 0
  let L : ℝ := max L₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hL : 0 ≤ L := le_max_right _ _
  let r : ℝ := min (1 / (M + 1)) (1 / (2 * (L + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hsize : M * r ≤ 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < M + 1)).mp
      (min_le_left (1 / (M + 1)) (1 / (2 * (L + 1))))
    change r * (M + 1) ≤ 1 at H
    nlinarith
  have hcontract : L * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * (L + 1))).mp
      (min_le_right (1 / (M + 1)) (1 / (2 * (L + 1))))
    change r * (2 * (L + 1)) ≤ 1 at H
    nlinarith
  refine ⟨r, hr, M, hM, fun a ha => ?_⟩
  have hsub (x : E) (hx : ‖x - a‖ ≤ 1) : x ∈ closedBall (0 : E) (B + 1) := by
    simp only [mem_closedBall, dist_zero_right]
    calc
      ‖x‖ ≤ ‖x - a‖ + ‖a‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + B := add_le_add hx ha
      _ = B + 1 := by ring
  have hbound (x : E) (hx : ‖x - a‖ ≤ 1) : ‖V x‖ ≤ M :=
    (hM₀ x (hsub x hx)).trans (le_max_left _ _)
  have hlip (x y : E) (hx : ‖x - a‖ ≤ 1) (hy : ‖y - a‖ ≤ 1) :
      ‖V x - V y‖ ≤ L * ‖x - y‖ := by
    exact (convex_closedBall (0 : E) (B + 1)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hV z (𝓦         _)).differentiableAt)
      (fun z hz => (hL₀ z hz).trans (le_max_left _ _)) (hsub y hy) (hsub x hx)
  obtain ⟨f, hf0, hf, hfb⟩ := exists_holomorphic_ode_of_bounds V
    (differentiableOn_univ.mp hV.differentiableOn) a r 1 M L hr zero_le_one hM hL
    hsize hcontract hbound hlip
  refine ⟨f, hf0, hf, hfb, ?_⟩
  intro z hz
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hf t ht).hasDerivWithinAt)
    (fun t ht => hbound (f t) (hfb t (ball_subset_closedBall ht)))
    (convex_ball (0 : ℂ) r) (mem_ball_self hr) hz
  simpa only [hf0, sub_zero] using H
theorem exists_uniform_holomorphic_ode_radius (V : E → E)
    (hV : AnalyticOnNhd ℂ V 𝒸    ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ r > (0 : ℝ), ∀ a : E, ‖a‖ ≤ B → ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z := by
  obtain ⟨r, hr, _, _, H⟩ := exists_uniform_holomorphic_ode_radius_with_bounds V hV B hB
  refine ⟨r, hr, fun a ha => ?_⟩
  obtain ⟨f, h0, hf, _, _⟩ := H a ha
  exact ⟨f, h0, hf⟩
end EHP
end
section
open Metric Filter Set
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem holomorphic_ode_unique_at (V : E → E) (hV : AnalyticOnNhd ℂ V univ)
    (f g : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (c : ℂ) (hc : c ∈ U)
    (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ U, HasDerivAt g (V (g z)) z)
    (hfg : f c = g c) : EqOn f g U := by
  have hfhol : AnalyticOnNhd ℂ f U :=
    (show DifferentiableOn ℂ f U from
      fun z hz => (hf z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hghol : AnalyticOnNhd ℂ g U :=
    (show DifferentiableOn ℂ g U from
      fun z hz => (hg z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), c + z ∈ U := by
    have ht : Tendsto (fun z : ℂ => c + z) (𝓝 0) (𝓝 c) := by
      have H : Continuous (fun z : ℂ => c + z) := by fun_prop
      simpa only [add_zero] using H.tendsto 0
    exact ht.eventually (hU.mem_nhds hc)
  have hf' : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t => f (c + t)) (V (f (c + z))) z := by
    filter_upwards [hnear] with z hz
    simpa only [one_smul, 𝓔               ] using!
      (hf (c + z) hz).scomp z ((hasDerivAt_id z).const_add c)
  have hg' : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t => g (c + t)) (V (g (c + z))) z := by
    filter_upwards [hnear] with z hz
    simpa only [one_smul, 𝓔               ] using!
      (hg (c + z) hz).scomp z ((hasDerivAt_id z).const_add c)
  have H := holomorphic_ode_eventually_unique V (f c) (hV (f c) (mem_univ _))
    (fun t => f (c + t)) (fun t => g (c + t)) hf' hg'
    (by simp) (by simpa using hfg.symm)
  have ht : Tendsto (fun z : ℂ => z - c) (𝓝 c) (𝓝 0) := by
    have H : Continuous (fun z : ℂ => z - c) := by fun_prop
    simpa only [sub_self] using H.tendsto c
  have H' : f =ᶠ[𝓝 c] g := by
    filter_upwards [H.comp_tendsto ht] with z hz
    change f (c + (z - c)) = g (c + (z - c)) at hz
    have he : c + (z - c) = z := by ring
    simpa only [he] using hz
  exact hfhol.eqOn_of_preconnected_of_eventuallyEq hghol hUc hc H'
theorem glue_holomorphic_ode {ι : Type*} (V : E → E)
    (U : ι → Set ℂ) (hU : ∀ i, IsOpen (U i)) (f : ι → ℂ → E)
    (hf : ∀ i z, z ∈ U i → HasDerivAt (f i) (V (f i z)) z)
    (hcompat : ∀ i j z, z ∈ U i → z ∈ U j → f i z = f j z) :
    ∃ g : ℂ → E, (∀ i, EqOn g (f i) (U i)) ∧
      ∀ z ∈ ⋃ i, U i, HasDerivAt g (V (g z)) z := by
  classical
  let g : ℂ → E := fun z => if h : ∃ i, z ∈ U i then f h.choose z else 0
  have heq (i : ι) (z : ℂ) (hz : z ∈ U i) : g z = f i z := by
    have H : ∃ j, z ∈ U j := ⟨i, hz⟩
    dsimp [g]
    rw [dif_pos H]
    exact hcompat H.choose i z H.choose_spec hz
  refine ⟨g, heq, ?_⟩
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  have H : g =ᶠ[𝓝 z] f i := 𝒴                   ((hU i).mem_nhds hi) (heq i)
  rw [heq i z hi]
  exact (hf i z hi).congr_of_eventuallyEq H
theorem extend_holomorphic_ode_ball (V : E → E) (hV : AnalyticOnNhd ℂ V univ)
    (f : ℂ → E) (r δ B : ℝ) (hr : 0 < r) (hδ : 0 < δ)
    (hf : ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z)
    (hbound : ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B)
    (hex : ∀ a : E, ‖a‖ ≤ B → ∃ g : ℂ → E, g 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) δ, HasDerivAt g (V (g z)) z) :
    ∃ g : ℂ → E, EqOn g f (ball (0 : ℂ) r) ∧
      ∀ z ∈ ball (0 : ℂ) (r + δ), HasDerivAt g (V (g z)) z := by
  classical
  choose G hG0 hG using fun c : ball (0 : ℂ) r => hex (f c) (hbound c c.property)
  let H : ball (0 : ℂ) r → ℂ → E := fun c z => G c (z - c)
  have hH (c : ball (0 : ℂ) r) (z : ℂ) (hz : z ∈ ball (c : ℂ) δ) :
      HasDerivAt (H c) (V (H c z)) z := by
    have hz' : z - c ∈ ball (0 : ℂ) δ := by simpa [dist_eq_norm] using hz
    simpa only [H, one_smul, 𝓔               ] using!
      (hG c (z - c) hz').scomp z ((hasDerivAt_id z).sub_const (c : ℂ))
  have hcenter (c : ball (0 : ℂ) r) : H c c = f c := by simpa [H] using hG0 c
  have hlocal (c : ball (0 : ℂ) r) : EqOn (H c) f (ball (c : ℂ) δ ∩ ball 0 r) :=
    holomorphic_ode_unique_at V hV (H c) f _ (isOpen_ball.inter isOpen_ball)
      ((convex_ball (c : ℂ) δ).inter (convex_ball 0 r)).isPreconnected c
      ⟨mem_ball_self hδ, c.property⟩
      (fun z hz => hH c z hz.1) (fun z hz => hf z hz.2) (hcenter c)
  have hcompat (c d : ball (0 : ℂ) r) (z : ℂ)
      (hc : z ∈ ball (c : ℂ) δ) (hd : z ∈ ball (d : ℂ) δ) : H c z = H d z := by
    let m : ℂ := midpoint ℝ (c : ℂ) (d : ℂ)
    have hdist : dist (c : ℂ) (d : ℂ) < 2 * δ := by
      have := dist_triangle (c : ℂ) z (d : ℂ)
      rw [dist_comm (c : ℂ) z] at this
      simp only [mem_ball] at hc hd
      linarith
    have hmc : m ∈ ball (c : ℂ) δ := by
      simp only [mem_ball, m, dist_midpoint_left, 𝔬                (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
      linarith
    have hmd : m ∈ ball (d : ℂ) δ := by
      simp only [mem_ball, m, dist_midpoint_right, 𝔬                (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
      linarith
    have hmr : m ∈ ball (0 : ℂ) r := (convex_ball (0 : ℂ) r).midpoint_mem c.property d.property
    have he := holomorphic_ode_unique_at V hV (H c) (H d) _
      (isOpen_ball.inter isOpen_ball)
      ((convex_ball (c : ℂ) δ).inter (convex_ball (d : ℂ) δ)).isPreconnected m ⟨hmc, hmd⟩
      (fun w hw => hH c w hw.1) (fun w hw => hH d w hw.2)
      ((hlocal c ⟨hmc, hmr⟩).trans (hlocal d ⟨hmd, hmr⟩).symm)
    exact he ⟨hc, hd⟩
  obtain ⟨g, heq, hg⟩ := glue_holomorphic_ode V (fun c : ball (0 : ℂ) r => ball (c : ℂ) δ)
    (fun _ => isOpen_ball) H hH hcompat
  refine ⟨g, ?_, ?_⟩
  · intro z hz
    exact (heq ⟨z, hz⟩ (mem_ball_self hδ)).trans (hcenter ⟨z, hz⟩)
  · intro z hz
    apply hg z
    obtain ⟨c, hc, hcz⟩ := exists_dist_lt_lt (x := (0 : ℂ)) (z := z) hr hδ (by
      simpa only [mem_ball, dist_comm, add_comm] using hz)
    exact mem_iUnion.mpr ⟨⟨c, by simpa only [mem_ball, dist_comm] using hc⟩,
      by simpa only [mem_ball, dist_comm] using hcz⟩
end EHP
end
section
open Metric Set
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]
theorem exists_holomorphic_ode_on_ball_of_bound (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (a : E) (R B : ℝ) (hR : 0 < R)
    (hbound : ∀ r : ℝ, 0 < r → r ≤ R → ∀ f : ℂ → E, f 0 = a →
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) →
      ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) :
    ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (V (f z)) z := by
  obtain ⟨r₀, hr₀, f₀, hf₀0, hf₀⟩ := exists_holomorphic_ode V hV a
  have hab : ‖a‖ ≤ B := by
    have H := hbound (min r₀ R) (lt_min hr₀ hR) (min_le_right _ _) f₀ hf₀0
      (fun z hz => hf₀ z (ball_subset_ball (min_le_left _ _) hz)) 0
      (mem_ball_self (lt_min hr₀ hR))
    simpa only [hf₀0] using H
  obtain ⟨δ, hδ, hex⟩ := exists_uniform_holomorphic_ode_radius V hV B
    ((norm_nonneg a).trans hab)
  have H (k : ℕ) : ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) (min (((k : ℝ) + 1) * δ) R), HasDerivAt f (V (f z)) z := by
    induction k with
    | zero =>
      obtain ⟨f, hf0, hf⟩ := hex a hab
      refine ⟨f, hf0, fun z hz => hf z ?_⟩
      apply ball_subset_ball (min_le_left δ R)
      simpa only [Nat.cast_zero, zero_add, one_mul] using hz
    | succ k ih =>
      obtain ⟨f, hf0, hf⟩ := ih
      let r : ℝ := min (((k : ℝ) + 1) * δ) R
      have hr : 0 < r := lt_min (mul_pos (by positivity) hδ) hR
      obtain ⟨g, hgf, hg⟩ := extend_holomorphic_ode_ball V hV f r δ B hr hδ hf
        (hbound r hr (min_le_right _ _) f hf0 hf) hex
      refine ⟨g, (hgf (mem_ball_self hr)).trans hf0, fun z hz => hg z ?_⟩
      apply ball_subset_ball (show min (((((k + 1 : ℕ) : ℝ)) + 1) * δ) R ≤ r + δ from ?_) hz
      dsimp [r]
      by_cases hk : ((k : ℝ) + 1) * δ ≤ R
      · rw [min_eq_left hk]
        have H := min_le_left (((((k + 1 : ℕ) : ℝ)) + 1) * δ) R
        push_cast at H ⊢
        nlinarith
      · rw [min_eq_right (le_of_not_ge hk)]
        exact (min_le_right _ _).trans (le_add_of_nonneg_right hδ.le)
  obtain ⟨k, hk⟩ := exists_nat_gt (R / δ)
  have hkR : R ≤ ((k : ℝ) + 1) * δ := by
    have H := (div_lt_iff₀ hδ).mp hk
    nlinarith
  simpa only [min_eq_right hkR] using H k
end EHP
end
section
namespace EHP
theorem holomorphic_linear_ode_zero (A f : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hA : AnalyticAt ℂ A 0)
    (hf : ∀ z ∈ U, HasDerivAt f (A z * f z) z) (hf0 : f 0 = 0) :
    ∀ z ∈ U, f z = 0 := by
  let V : ℂ × ℂ → ℂ × ℂ := fun x => (1, A x.1 * x.2)
  have hV : AnalyticAt ℂ V (0, 0) := by
    have hAfst : AnalyticAt ℂ (fun x : ℂ × ℂ => A x.1) (0, 0) :=
      hA.comp_of_eq ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (0, 0)) rfl
    exact analyticAt_const.prod (hAfst.mul
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (0, 0)))
  have H := holomorphic_ode_unique V (0, 0) hV
    (fun z : ℂ => (z, f z)) (fun z : ℂ => (z, 0)) U hU hUc h0
    (fun z hz => (hasDerivAt_id z).prodMk (hf z hz))
    (fun z _ => by simpa only [V, mul_zero] using!
      (hasDerivAt_id z).prodMk (hasDerivAt_const z (0 : ℂ)))
    (by simp only [hf0]) rfl
  intro z hz
  exact congrArg Prod.snd (H hz)
end EHP
end
section
open Metric Set Filter MeasureTheory Complex
open scoped Topology Real
namespace EHP
theorem parameter_derivative_of_spatial_derivative
    (f g : ℂ → ℂ → ℂ) (U V : Set ℂ) (hU : IsOpen U) (hV : IsOpen V)
    (hf : ∀ β ∈ U, AnalyticOnNhd ℂ (f β) V)
    (hg : ∀ β ∈ U, AnalyticOnNhd ℂ (g β) V)
    (hder : ∀ β ∈ U, ∀ z ∈ V, HasDerivAt (fun t => f t z) (g β z) β)
    (hbound : ∀ β ∈ U, ∃ s ∈ 𝓝 β, ∃ B : ℝ, ∀ t ∈ s, ∀ z ∈ V, ‖g t z‖ ≤ B)
    (β z : ℂ) (hβ : β ∈ U) (hz : z ∈ V) :
    HasDerivAt (fun t => deriv (f t) z) (deriv (g β) z) β := by
  obtain ⟨ρ, hρ, hρV⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hz)
  obtain ⟨s, hs, B, hB⟩ := hbound β hβ
  let k : ℂ → ℂ := fun w => 1 / (w - z) ^ 2
  have hks : ContinuousOn k (sphere z |ρ|) := by
    apply continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
    intro w hw
    apply pow_ne_zero _
    apply sub_ne_zero.mpr
    intro he
    change w = z at he
    subst w
    have hh : (0 : ℝ) = ρ := by
      simpa only [mem_sphere, dist_self, abs_of_pos hρ] using hw
    linarith
  have hsV : sphere z |ρ| ⊆ V := by
    rw [abs_of_pos hρ]
    exact sphere_subset_closedBall.trans hρV
  have hcf (t : ℂ) (ht : t ∈ U) : ContinuousOn (fun w => k w * f t w) (sphere z |ρ|) :=
    hks.mul ((hf t ht).continuousOn.mono hsV)
  have hcg (t : ℂ) (ht : t ∈ U) : ContinuousOn (fun w => k w * g t w) (sphere z |ρ|) :=
    hks.mul ((hg t ht).continuousOn.mono hsV)
  have hI := hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le
    (F := fun t w => k w * f t w) (F' := fun t w => k w * g t w)
    (c := z) (R := ρ) (bound := fun _ => (1 / ρ ^ 2) * B)
    (s := s ∩ U) (inter_mem hs (hU.mem_nhds hβ)) (by
      filter_upwards [hU.mem_nhds hβ] with t ht
      exact ((hcf t ht).comp_continuous (continuous_circleMap z ρ)
        (circleMap_mem_sphere' z ρ)).aestronglyMeasurable)
    (hcf β hβ).circleIntegrable'
    (((hcg β hβ).comp_continuous (continuous_circleMap z ρ)
      (circleMap_mem_sphere' z ρ)).aestronglyMeasurable) (by
      intro w hw t ht
      have hdist : ‖w - z‖ = ρ := by simpa only [mem_sphere, dist_eq_norm, abs_of_pos hρ] using hw
      simp only [norm_mul, k, norm_div, norm_one, norm_pow, hdist]
      exact mul_le_mul_of_nonneg_left (hB t ht.1 w (hsV hw)) (by positivity))
    (circleIntegrable_const _ z ρ) (by
      intro w hw t ht
      exact (hder t ht.2 w (hsV hw)).const_mul (k w))
  let C : ℂ := 2 * (Real.pi : ℂ) * I
  have hC : C ≠ 0 := by simp [C, Real.pi_ne_zero]
  have hIf (t : ℂ) (ht : t ∈ U) :
      (∮ w in C(z, ρ), k w * f t w) = C * deriv (f t) z := by
    simpa only [k, C, smul_eq_mul] using
      ((hf t ht).differentiableOn.mono hρV).deriv_eq_smul_circleIntegral hρ
  have hIg : (∮ w in C(z, ρ), k w * g β w) = C * deriv (g β) z := by
    simpa only [k, C, smul_eq_mul] using
      ((hg β hβ).differentiableOn.mono hρV).deriv_eq_smul_circleIntegral hρ
  have H := hI.2.const_mul C⁻¹
  rw [hIg, ← mul_assoc, inv_mul_cancel₀ hC, one_mul] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hβ] with t ht
  rw [hIf t ht, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]
end EHP
end
section
open Polynomial Metric
namespace EHP
def targetRemainder (G p : ℂ[X]) : ℂ[X] := G.comp p % p.derivative
def targetVectorField (n : ℕ) (G : ℂ[X]) (a : Fin n → ℂ) : Fin n → ℂ :=
  fun j => (targetRemainder G (monicFromCoefficients n a)).coeff j
theorem analytic_targetVectorField (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ (targetVectorField n G) 𝒸     :=
  AnalyticOnNhd.pi (fun j : Fin n => analytic_targetRemainder_coeff n hn G j)
theorem targetRemainder_natDegree_lt (G p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    (targetRemainder G p).natDegree < p.natDegree - 1 := by
  have hd : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
  simpa only [targetRemainder, natDegree_derivative] using natDegree_mod_lt (G.comp p) hd
theorem targetVectorField_top (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X]) (a : Fin n → ℂ) :
    targetVectorField n G a ⟨n - 1, by omega⟩ = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  simpa only [monicFromCoefficients_natDegree] using targetRemainder_natDegree_lt G
    (monicFromCoefficients n a) (by simpa only [monicFromCoefficients_natDegree])
theorem exists_local_polynomial_flow (n : ℕ) (hn : 2 ≤ n) (G p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r →
        HasDerivAt (fun t => (F t).coeff j) ((targetRemainder G (F β)).coeff j) β) := by
  let a₀ : Fin n → ℂ := 𝒡            n p
  have ha₀ : monicFromCoefficients n a₀ = p := by
    subst n
    exact monicFromCoefficients_toFn p hp
  obtain ⟨r, hr, a, ha0, ha⟩ := exists_holomorphic_ode (targetVectorField n G)
    (analytic_targetVectorField n (by omega) G) a₀
  have hcoord (j : Fin n) (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      HasDerivAt (fun t => a t j) (targetVectorField n G (a β) j) β := by
    exact (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt β (ha β hβ)
  have htop (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) : a β ⟨n - 1, by omega⟩ = 0 := by
    have hd0 (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) :
        HasDerivAt (fun t => a t ⟨n - 1, by omega⟩) 0 t := by
      simpa only [targetVectorField_top n hn G] using hcoord ⟨n - 1, by omega⟩ t ht
    have H := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
      (fun t ht => (hd0 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd0 t ht).deriv) hβ (mem_ball_self hr)
    rw [ha0] at H
    have hc0 : a₀ ⟨n - 1, by omega⟩ = 0 := by
      change p.coeff (n - 1) = 0
      simpa only [IsCentered, hd] using hc
    exact H.trans hc0
  refine ⟨r, hr, (fun β => monicFromCoefficients n (a β)), ?_, ?_, ?_⟩
  · simpa only [ha0] using ha₀
  · intro β hβ
    exact ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _,
      (monicFromCoefficients_centered n (by omega) _).mpr (htop β hβ)⟩
  · intro j β hβ
    by_cases hj : j < n
    · simpa only [monicFromCoefficients_coeff_low n _ ⟨j, hj⟩, targetVectorField] using
        hcoord ⟨j, hj⟩ β hβ
    · have hR : (targetRemainder G (monicFromCoefficients n (a β))).coeff j = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have H := targetRemainder_natDegree_lt G (monicFromCoefficients n (a β))
          (by simpa only [monicFromCoefficients_natDegree])
        rw [monicFromCoefficients_natDegree] at H
        omega
      simp only [monicFromCoefficients_coeff_high n _ j (by omega), hR]
      exact hasDerivAt_const β _
end EHP
end
section
open Polynomial
namespace EHP
theorem toFn_monicFromCoefficients (n : ℕ) (a : Fin n → ℂ) :
    𝒡            n (monicFromCoefficients n a) = a := by
  funext j
  exact monicFromCoefficients_coeff_low n a j
theorem coefficient_trajectory_properties (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
    (a : ℂ → Fin n → ℂ) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (h0 : 0 ∈ U) (hcenter : IsCentered (monicFromCoefficients n (a 0)))
    (ha : ∀ β ∈ U, HasDerivAt a (targetVectorField n G (a β)) β) :
    (∀ β ∈ U, IsCentered (monicFromCoefficients n (a β))) ∧
    (∀ j β, β ∈ U → HasDerivAt (fun t => (monicFromCoefficients n (a t)).coeff j)
      ((targetRemainder G (monicFromCoefficients n (a β))).coeff j) β) := by
  have hcoord (j : Fin n) (β : ℂ) (hβ : β ∈ U) :
      HasDerivAt (fun t => a t j) (targetVectorField n G (a β) j) β :=
    (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt β (ha β hβ)
  constructor
  · intro β hβ
    apply (monicFromCoefficients_centered n (by omega) _).mpr
    have hd0 (t : ℂ) (ht : t ∈ U) : HasDerivAt (fun t => a t ⟨n - 1, by omega⟩) 0 t := by
      simpa only [targetVectorField_top n hn G] using hcoord ⟨n - 1, by omega⟩ t ht
    have H := hU.is_const_of_deriv_eq_zero hUc
      (fun t ht => (hd0 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd0 t ht).deriv) hβ h0
    exact H.trans ((monicFromCoefficients_centered n (by omega) _).mp hcenter)
  · intro j β hβ
    by_cases hj : j < n
    · simpa only [monicFromCoefficients_coeff_low n _ ⟨j, hj⟩, targetVectorField] using
        hcoord ⟨j, hj⟩ β hβ
    · have hR : (targetRemainder G (monicFromCoefficients n (a β))).coeff j = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have H := targetRemainder_natDegree_lt G (monicFromCoefficients n (a β))
          (by simpa only [monicFromCoefficients_natDegree])
        rw [monicFromCoefficients_natDegree] at H
        omega
      simp only [monicFromCoefficients_coeff_high n _ j (by omega), hR]
      exact hasDerivAt_const β _
end EHP
end
section
open Polynomial Metric
namespace EHP
def coupledTargetVectorField (n : ℕ) (G : ℂ[X]) (x : (Fin n → ℂ) × ℂ) :
    (Fin n → ℂ) × ℂ :=
  (targetVectorField n G x.1,
    (G.comp (monicFromCoefficients n x.1) /
      (monicFromCoefficients n x.1).derivative).eval x.2)
theorem analytic_coupledTargetVectorField (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ (coupledTargetVectorField n G) 𝒸     := by
  have ha : AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ => targetVectorField n G x.1) 𝒸     :=
    (analytic_targetVectorField n hn G).comp
      (fun x _ => (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ).analyticAt x)
      (𝓪            _ _)
  exact ha.prod (analytic_targetQuotient_eval n hn G)
theorem monicFromCoefficients_toFn_of_degree (p : ℂ[X]) (n : ℕ)
    (hp : p.Monic) (hd : p.natDegree = n) :
    monicFromCoefficients n (𝒡            n p) = p := by
  subst n
  exact monicFromCoefficients_toFn p hp
theorem exists_local_source_trajectory (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
    (F : ℂ → ℂ[X]) (r : ℝ) (hr : 0 < r)
    (hF : ∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) r →
      HasDerivAt (fun t => (F t).coeff j) ((targetRemainder G (F β)).coeff j) β)
    (z : ℂ) :
    ∃ ρ > (0 : ℝ), ρ ≤ r ∧ ∃ φ : ℂ → ℂ, φ 0 = z ∧
      ∀ β ∈ ball (0 : ℂ) ρ,
        HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β := by
  let a : ℂ → Fin n → ℂ := fun β => 𝒡            n (F β)
  have haeq (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      HasDerivAt a (targetVectorField n G (a β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, haeq β hβ] using! hder j β hβ
  obtain ⟨s, hs, γ, hγ0, hγ⟩ := exists_holomorphic_ode (coupledTargetVectorField n G)
    (analytic_coupledTargetVectorField n (by omega) G) (a 0, z)
  let ρ : ℝ := min r s
  have hρ : 0 < ρ := lt_min hr hs
  have hρr : ρ ≤ r := min_le_left _ _
  have hρs : ρ ≤ s := min_le_right _ _
  have heq : 𝔔     a (fun β => (γ β).1) (ball (0 : ℂ) ρ) := by
    apply holomorphic_ode_unique (targetVectorField n G) (a 0)
      (analytic_targetVectorField n (by omega) G (a 0) (𝓦         _))
      a (fun β => (γ β).1) (ball (0 : ℂ) ρ) isOpen_ball
      (convex_ball (0 : ℂ) ρ).isPreconnected (mem_ball_self hρ)
    · intro β hβ
      exact ha β (ball_subset_ball hρr hβ)
    · intro β hβ
      exact (hγ β (ball_subset_ball hρs hβ)).fst
    · rfl
    · simpa only [hγ0]
  refine ⟨ρ, hρ, hρr, (fun β => (γ β).2), ?_, ?_⟩
  · simpa only [hγ0]
  · intro β hβ
    have H := (hγ β (ball_subset_ball hρs hβ)).snd
    change HasDerivAt (fun β => (γ β).2)
      ((G.comp (monicFromCoefficients n (γ β).1) /
        (monicFromCoefficients n (γ β).1).derivative).eval (γ β).2) β at H
    have he : a β = (γ β).1 := heq hβ
    rwa [← he, haeq β (ball_subset_ball hρr hβ)] at H
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem polynomial_family_eval_hasDerivAt (F : ℂ → ℂ[X]) (R : ℂ[X])
    (φ : ℂ → ℂ) (φ' β : ℂ) (N : ℕ)
    (hN : ∀ᶠ t in 𝓝 β, (F t).natDegree < N) (hR : R.natDegree < N)
    (hF : ∀ j < N, HasDerivAt (fun t => (F t).coeff j) (R.coeff j) β)
    (hφ : HasDerivAt φ φ' β) :
    HasDerivAt (fun t => (F t).eval (φ t))
      (R.eval (φ β) + (F β).derivative.eval (φ β) * φ') β := by
  have H := HasDerivAt.fun_sum (u := 𝒳         N)
    (fun j hj => (hF j (𝓌.mp             hj)).mul (hφ.pow j))
  simp only [Pi.mul_apply, Pi.pow_apply] at H
  have he : (∑ j ∈ 𝒳         N,
      (R.coeff j * φ β ^ j + (F β).coeff j * ((j : ℂ) * φ β ^ (j - 1) * φ'))) =
      R.eval (φ β) + (F β).derivative.eval (φ β) * φ' := by
    rw [ę                    , ← eval_eq_sum_range' hR, 𝕠                      , 𝕗                       _ (by simp) N hN.self_of_nhds, Ė            ]
    congr 1
    apply 𝔱             rfl
    intro j hj
    ring
  rw [he] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [hN] with t ht
  exact eval_eq_sum_range' ht (φ t)
theorem polynomial_source_flow_eval (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (G : ℂ[X])
    (β : ℂ) (n : ℕ) (hn : 2 ≤ n)
    (hdegree : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
      ((targetRemainder G (F β)).coeff j) β)
    (hφ : HasDerivAt φ ((G.comp (F β) / (F β).derivative).eval (φ β)) β) :
    HasDerivAt (fun t => (F t).eval (φ t)) (G.eval ((F β).eval (φ β))) β := by
  have hd : (F β).natDegree = n := hdegree.self_of_nhds
  have hR : (targetRemainder G (F β)).natDegree < n + 1 := by
    have H := targetRemainder_natDegree_lt G (F β) (by omega)
    omega
  have H := polynomial_family_eval_hasDerivAt F (targetRemainder G (F β)) φ _ β (n + 1)
    (hdegree.mono (fun t ht => by omega)) hR (fun j _ => hF j) hφ
  convert H using 1
  have he := congrArg (fun p : ℂ[X] => p.eval (φ β))
    (EuclideanDomain.div_add_mod (G.comp (F β)) (F β).derivative)
  simpa only [eval_add, eval_mul, eval_comp, targetRemainder, add_comm] using he.symm
end EHP
end
section
namespace EHP
def mobius (β w : ℂ) : ℂ := w / (1 - β * w)
theorem mobius_denominator_ne_zero {β w : ℂ} (hβ : ‖β‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 - β * w ≠ 0 := by
  intro h
  have hm : β * w = 1 := (sub_eq_zero.mp h).symm
  have hlt : ‖β * w‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg β) hw).trans_lt hβ
  simp [hm] at hlt
theorem mobius_inverse {β w : ℂ} (hw : 1 - β * w ≠ 0) :
    mobius (-β) (mobius β w) = w := by
  have hi : 1 - (-β) * mobius β w = (1 - β * w)⁻¹ := by
    dsimp [mobius]
    field_simp
    ring
  rw [mobius, hi, div_inv_eq_mul, mobius, div_mul_cancel₀ _ hw]
theorem mobius_parameter_hasDerivAt {β w : ℂ} (hw : 1 - β * w ≠ 0) :
    HasDerivAt (fun t : ℂ => mobius t w) (mobius β w ^ 2) β := by
  have h := (hasDerivAt_const β w).div
    ((hasDerivAt_const β (1 : ℂ)).sub ((hasDerivAt_id β).mul_const w)) hw
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  all_goals try rfl
  dsimp [mobius]
  field_simp [hw]
  ring
theorem norm_sq_one_add (z : ℂ) :
    ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
  simp only [← 𝒺                     , 𝓇                , 𝔹          , 𝔺          , 𝔆          , 𝔸          ]
  ring
theorem norm_eq_norm_one_add_iff (β u : ℂ) :
    ‖u‖ = ‖1 + β * u‖ ↔
      (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg u) (norm_nonneg (1 + β * u)),
    norm_sq_one_add, norm_mul, mul_pow]
  constructor <;> intro h <;> nlinarith
theorem moving_circle_eq (β : ℂ) (hβ : ‖β‖ < 1) :
    mobius β '' {w : ℂ | ‖w‖ = 1} =
      {u : ℂ | (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1} := by
  ext u
  constructor
  · rintro ⟨w, hw, rfl⟩
    apply (norm_eq_norm_one_add_iff β (mobius β w)).mp
    have hd := mobius_denominator_ne_zero hβ hw.le
    have he : mobius β w = w * (1 + β * mobius β w) := by
      have hcancel : mobius β w * (1 - β * w) = w := by
        exact div_mul_cancel₀ w hd
      linear_combination hcancel
    calc
      ‖mobius β w‖ = ‖w * (1 + β * mobius β w)‖ := congrArg norm he
      _ = ‖1 + β * mobius β w‖ := by rw [norm_mul, hw, one_mul]
  · intro h
    have he := (norm_eq_norm_one_add_iff β u).mpr h
    have hd : 1 + β * u ≠ 0 := by
      intro hz
      have hu : u = 0 := norm_eq_zero.mp (by simpa [hz] using he)
      simp [hu] at hz
    refine ⟨mobius (-β) u, ?_, ?_⟩
    · dsimp [mobius]
      rw [neg_mul, sub_neg_eq_add, norm_div, he, div_self (norm_ne_zero_iff.mpr hd)]
    · simpa using mobius_inverse (β := -β) (w := u) (by simpa using hd)
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
theorem riccati_solution_eq_mobius (f : ℂ → ℂ) (w : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : ∀ β ∈ ball (0 : ℂ) r, HasDerivAt f (f β ^ 2) β)
    (hf0 : f 0 = w) (hpole : ∀ β ∈ ball (0 : ℂ) r, 1 - β * w ≠ 0) :
    𝔔     f (fun β => mobius β w) (ball (0 : ℂ) r) := by
  apply holomorphic_ode_unique (fun u : ℂ => u ^ 2) w (analyticAt_id.pow 2)
    f (fun β => mobius β w) (ball (0 : ℂ) r) isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hf
  · intro β hβ
    exact mobius_parameter_hasDerivAt (hpole β hβ)
  · exact hf0
  · simp [mobius]
theorem mobius_denominator_ne_zero_of_norm_lt (β w : ℂ)
    (hβ : ‖β‖ < 1 / (‖w‖ + 1)) : 1 - β * w ≠ 0 := by
  have H := (lt_div_iff₀ (by positivity : 0 < ‖w‖ + 1)).mp hβ
  have hnorm : ‖β * w‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg β]
  intro he
  have hm : β * w = 1 := (sub_eq_zero.mp he).symm
  rw [hm, norm_one] at hnorm
  exact lt_irrefl _ hnorm
theorem exists_local_mobius_lift (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) ∧
      ∀ z : ℂ, ∃ ρ > (0 : ℝ), ρ ≤ r ∧ ∃ φ : ℂ → ℂ, φ 0 = z ∧
        (∀ β ∈ ball (0 : ℂ) ρ, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) ∧
        (∀ β ∈ ball (0 : ℂ) ρ, (F β).eval (φ β) = mobius β (p.eval z)) := by
  obtain ⟨r, hr, F, hF0, hF, hder⟩ := exists_local_polynomial_flow n hn (X ^ 2) p hp hd hc
  refine ⟨r, hr, F, hF0, hF, ?_, ?_⟩
  · simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder] using hder
  · intro z
    obtain ⟨s, hs, hsr, φ, hφ0, hφ⟩ := exists_local_source_trajectory n hn (X ^ 2) F r hr
      (fun β hβ => ⟨(hF β hβ).1, (hF β hβ).2.1⟩) hder z
    let ρ : ℝ := min s (1 / (‖p.eval z‖ + 1))
    have hρ : 0 < ρ := by dsimp [ρ]; positivity
    have hρs : ρ ≤ s := min_le_left _ _
    have hρr : ρ ≤ r := hρs.trans hsr
    have heval (β : ℂ) (hβ : β ∈ ball (0 : ℂ) ρ) :
        HasDerivAt (fun t => (F t).eval (φ t)) ((F β).eval (φ β) ^ 2) β := by
      have hb : β ∈ ball (0 : ℂ) r := ball_subset_ball hρr hβ
      have hdeg : ∀ᶠ t in 𝓝 β, (F t).natDegree = n := 𝒴                   (isOpen_ball.mem_nhds hb) (fun t ht => (hF t ht).2.1)
      simpa only [eval_pow, eval_X] using polynomial_source_flow_eval F φ (X ^ 2) β n hn
        hdeg (fun j => hder j β hb) (hφ β (ball_subset_ball hρs hβ))
    refine ⟨ρ, hρ, hρr, φ, hφ0, ?_, ?_⟩
    · intro β hβ
      simpa only [pow_comp, X_comp, deformationQuotient] using
        hφ β (ball_subset_ball hρs hβ)
    · apply riccati_solution_eq_mobius (fun t => (F t).eval (φ t)) (p.eval z) ρ hρ heval
      · simp only [hF0, hφ0]
      · intro β hβ
        apply mobius_denominator_ne_zero_of_norm_lt
        have H : ‖β‖ < ρ := by simpa using hβ
        exact H.trans_le (min_le_right _ _)
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem analytic_targetQuotient_derivative_eval (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ
      (fun x : (Fin n → ℂ) × ℂ =>
        (G.comp (monicFromCoefficients n x.1) /
          (monicFromCoefficients n x.1).derivative).derivative.eval x.2) 𝒸     := by
  have H := analytic_universal_eval n (universalTargetQuotient n G).derivative
  simpa only [← derivative_map, universalTargetQuotient_specialize n hn G] using H
end EHP
end
section
open Polynomial
namespace EHP
theorem polynomial_iterate_derivative_add (m : ℕ) (p q : ℂ[X]) :
    𝒝                 ^[m] (p + q) = 𝒝                 ^[m] p + 𝒝                 ^[m] q := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [𝓓                        , ih, derivative_add]
theorem iterate_derivative_mul_eval_two (p q : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ j < m - 1, (𝒝                 ^[j] p).eval z = 0) :
    (𝒝                 ^[m] (p * q)).eval z =
      (𝒝                 ^[m] p).eval z * q.eval z +
        (m : ℂ) * (𝒝                 ^[m - 1] p).eval z * q.derivative.eval z := by
  classical
  rw [iterate_derivative_mul]
  simp only [eval_finsetSum, eval_smul, eval_mul, nsmul_eq_mul, eval_natCast]
  have hs : ({0, 1} : Finset ℕ) ⊆ 𝒳         (m + 1) := by
    intro j hj
    simp only [𝓏             , 𝓋                ] at hj
    rcases hj with rfl | rfl <;> simp only [𝓌            ] <;> omega
  rw [← 𝔯              hs]
  · simp [𝔃                       , 𝕾                , mul_assoc]
  · intro j hj hnot
    have hjm : j ≤ m := by simpa using hj
    have hj2 : 2 ≤ j := by
      simp only [𝓏             , 𝓋                , not_or] at hnot
      omega
    rw [hp (m - j) (by omega)]
    simp
theorem iterate_derivative_sq_eval (p : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ j, 1 ≤ j → j < m → (𝒝                 ^[j] p).eval z = 0) :
    (𝒝                 ^[m] (p ^ 2)).eval z =
      2 * p.eval z * (𝒝                 ^[m] p).eval z := by
  classical
  rw [pow_two, iterate_derivative_mul]
  simp only [eval_finsetSum, eval_smul, eval_mul, nsmul_eq_mul, eval_natCast]
  have hs : ({0, m} : Finset ℕ) ⊆ 𝒳         (m + 1) := by
    intro j hj
    simp only [𝓏             , 𝓋                ] at hj
    rcases hj with rfl | rfl <;> simp
  rw [← 𝔯              hs]
  · simp only [𝔵            (by omega : (0 : ℕ) ≠ m), 𝔨                 , 𝕏        , 𝔃                       , 𝔤        , one_mul, 𝕇           , 𝕐        , eval_one]
    ring
  · intro j hj hnot
    have hjm : j ≤ m := by simpa using hj
    have hj0 : j ≠ 0 := by
      simp only [𝓏             , 𝓋                , not_or] at hnot
      exact hnot.1
    have hjne : j ≠ m := by
      simp only [𝓏             , 𝓋                , not_or] at hnot
      exact hnot.2
    rw [hp j (by omega) (by omega)]
    simp
theorem deformation_jet_algebra (p : ℂ[X]) (z : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hp : ∀ j, 1 ≤ j → j < m → (𝒝                 ^[j] p).eval z = 0) :
    (𝒝                 ^[m] (deformationRemainder p)).eval z +
        (𝒝                 ^[m + 1] p).eval z * (deformationQuotient p).eval z =
      (2 * p.eval z - (m : ℂ) * (deformationQuotient p).derivative.eval z) *
        (𝒝                 ^[m] p).eval z := by
  have H := congrArg (fun q : ℂ[X] => (𝒝                 ^[m] q).eval z)
    (deformation_division p)
  rw [polynomial_iterate_derivative_add, eval_add,
    iterate_derivative_sq_eval p z m hm hp,
    iterate_derivative_mul_eval_two p.derivative (deformationQuotient p) z m hm] at H
  · have he (j : ℕ) : 𝒝                 ^[j] p.derivative = 𝒝                 ^[j + 1] p := (𝓅                        _ j p).symm
    rw [he m, he (m - 1), 𝓛               hm] at H
    linear_combination -H
  · intro j hj
    have he : 𝒝                 ^[j] p.derivative = 𝒝                 ^[j + 1] p := (𝓅                        _ j p).symm
    rw [he]
    exact hp (j + 1) (by omega) (by omega)
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem polynomial_family_jet_hasDerivAt (F : ℂ → ℂ[X]) (R : ℂ[X])
    (φ : ℂ → ℂ) (φ' β : ℂ) (N m : ℕ)
    (hN : ∀ᶠ t in 𝓝 β, (F t).natDegree < N) (hR : R.natDegree < N)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j) (R.coeff j) β)
    (hφ : HasDerivAt φ φ' β) :
    HasDerivAt (fun t => (𝒝                 ^[m] (F t)).eval (φ t))
      ((𝒝                 ^[m] R).eval (φ β) +
        (𝒝                 ^[m + 1] (F β)).eval (φ β) * φ') β := by
  have hN' : ∀ᶠ t in 𝓝 β, (𝒝                 ^[m] (F t)).natDegree < N := by
    filter_upwards [hN] with t ht
    exact (natDegree_iterate_derivative (F t) m).trans_lt ((𝓾       _ _).trans_lt ht)
  have hR' : (𝒝                 ^[m] R).natDegree < N :=
    (natDegree_iterate_derivative R m).trans_lt ((𝓾       _ _).trans_lt hR)
  have hcoeff (j : ℕ) : HasDerivAt
      (fun t => (𝒝                 ^[m] (F t)).coeff j)
      ((𝒝                 ^[m] R).coeff j) β := by
    simpa only [coeff_iterate_derivative, nsmul_eq_mul] using!
      (hF (j + m)).const_mul ((j + m).descFactorial m : ℂ)
  have H := polynomial_family_eval_hasDerivAt (fun t => 𝒝                 ^[m] (F t))
    (𝒝                 ^[m] R) φ φ' β N hN' hR' (fun j _ => hcoeff j) hφ
  simpa only [𝓓                        ] using H
theorem deformation_jet_hasDerivAt (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (β : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hdegree : ∀ᶠ t in 𝓝 β, (F t).natDegree = n)
    (hF : ∀ j, HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
    (hlower : ∀ j, 1 ≤ j → j < m →
      (𝒝                 ^[j] (F β)).eval (φ β) = 0) :
    HasDerivAt (fun t => (𝒝                 ^[m] (F t)).eval (φ t))
      ((2 * (F β).eval (φ β) - (m : ℂ) * (deformationQuotient (F β)).derivative.eval (φ β)) *
        (𝒝                 ^[m] (F β)).eval (φ β)) β := by
  have hd : (F β).natDegree = n := hdegree.self_of_nhds
  have hR : (deformationRemainder (F β)).natDegree < n + 1 := by
    have H := deformationRemainder_natDegree_lt (F β) (by omega)
    omega
  have H := polynomial_family_jet_hasDerivAt F (deformationRemainder (F β)) φ _ β (n + 1) m
    (hdegree.mono (fun t ht => by omega)) hR hF hφ
  rwa [deformation_jet_algebra (F β) (φ β) m hm hlower] at H
theorem critical_jets_along_source_trajectory (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
    (M : ℕ) (hinit : ∀ j, 1 ≤ j → j ≤ M →
      (𝒝                 ^[j] (F 0)).eval (φ 0) = 0) :
    ∀ m, 1 ≤ m → m ≤ M → ∀ β ∈ U,
      (𝒝                 ^[m] (F β)).eval (φ β) = 0 := by
  let a : ℂ → Fin n → ℂ := fun β => 𝒡            n (F β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha : AnalyticOnNhd ℂ a U := by
    apply AnalyticOnNhd.pi
    intro j
    exact (show DifferentiableOn ℂ (fun t => a t j) U from
      fun β hβ => (hder j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hφa : AnalyticOnNhd ℂ φ U :=
    (show DifferentiableOn ℂ φ U from
      fun β hβ => (hφ β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have heval : AnalyticOnNhd ℂ (fun β => (F β).eval (φ β)) U := by
    have H := (analytic_universal_eval n (universalMonic n)).comp (ha.prod hφa)
      (𝓪            _ _)
    simp only [universalMonic_specialize] at H
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change (monicFromCoefficients n (a β)).eval (φ β) = (F β).eval (φ β)
    rw [haeq β hβ]
  have hQ : AnalyticOnNhd ℂ
      (fun β => (deformationQuotient (F β)).derivative.eval (φ β)) U := by
    have H := (analytic_targetQuotient_derivative_eval n (by omega) (X ^ 2)).comp
      (ha.prod hφa) (𝓪            _ _)
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change ((X ^ 2).comp (monicFromCoefficients n (a β)) /
      (monicFromCoefficients n (a β)).derivative).derivative.eval (φ β) = _
    simp only [haeq β hβ, pow_comp, X_comp, deformationQuotient]
  intro m
  induction m using 𝔢                    with
  | h m ih =>
    intro hm hMm
    have hA : AnalyticAt ℂ
        (fun β => 2 * (F β).eval (φ β) -
          (m : ℂ) * (deformationQuotient (F β)).derivative.eval (φ β)) 0 :=
      ((analyticOnNhd_const.mul heval).sub (analyticOnNhd_const.mul hQ)) 0 h0
    apply holomorphic_linear_ode_zero _ _ U hU hUc h0 hA _ (hinit m hm hMm)
    intro β hβ
    exact deformation_jet_hasDerivAt n hn F φ β m hm
      (𝒴                   (hU.mem_nhds hβ) (fun t ht => (hF t ht).2))
      (fun j => hder j β hβ) (hφ β hβ)
      (fun j hj hjm => ih j hjm hj (by omega) β hβ)
end EHP
end
section
open Polynomial
namespace EHP
theorem critical_multiplicity_along_source_trajectory (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) :
    ∀ β ∈ U, (F 0).derivative.rootMultiplicity (φ 0) ≤
      (F β).derivative.rootMultiplicity (φ β) := by
  let M := (F 0).derivative.rootMultiplicity (φ 0)
  have hinit (j : ℕ) (hj : 1 ≤ j) (hjM : j ≤ M) :
      (𝒝                 ^[j] (F 0)).eval (φ 0) = 0 := by
    have H := isRoot_iterate_derivative_of_lt_rootMultiplicity
      (p := (F 0).derivative) (t := φ 0) (n := j - 1) (by dsimp [M] at hjM; omega)
    change (𝒝                 ^[j - 1] (F 0).derivative).eval (φ 0) = 0 at H
    rw [← 𝓅                       , Nat.succ_eq_add_one, 𝓛               hj] at H
    exact H
  have H := critical_jets_along_source_trajectory n hn F φ U hU hUc h0 hF hder hφ M hinit
  intro β hβ
  by_cases hM : M = 0
  · change M ≤ _
    simp only [hM, 𝔪       ]
  · have hneq : (F β).derivative ≠ 0 := derivative_ne_zero.mpr (by
      rw [(hF β hβ).2]
      omega)
    have Hmult := lt_rootMultiplicity_of_isRoot_iterate_derivative
      (p := (F β).derivative) (t := φ β) (n := M - 1) hneq (fun j hj => by
        change (𝒝                 ^[j] (F β).derivative).eval (φ β) = 0
        rw [← 𝓅                       ]
        exact H (j + 1) (by omega) (by omega) β hβ)
    change M ≤ _
    omega
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
theorem roots_map_of_multiplicity_bounds (p q : ℂ[X]) (f : ℂ → ℂ)
    (hd : p.natDegree = q.natDegree)
    (hinj : 𝒦      f {z | z ∈ p.roots})
    (hm : ∀ z ∈ p.roots, p.rootMultiplicity z ≤ q.rootMultiplicity (f z)) :
    p.roots.map f = q.roots := by
  classical
  apply 𝕱                        
  · apply 𝕮.mpr                 
    intro w
    by_cases hw : w ∈ p.roots.map f
    · obtain ⟨z, hz, rfl⟩ := 𝓊.mp             hw
      rw [𝕳                        f p.roots hinj z hz, count_roots, count_roots]
      exact hm z hz
    · simp only [𝕴                             hw, 𝔪       ]
  · rw [𝔦             , ← (IsAlgClosed.splits p).natDegree_eq_card_roots,
      ← (IsAlgClosed.splits q).natDegree_eq_card_roots, hd]
theorem finite_trajectories_eventually_injective (S : Finset ℂ) (φ : ℂ → ℂ → ℂ)
    (hinit : ∀ z ∈ S, φ z 0 = z) (hcont : ∀ z ∈ S, ContinuousAt (φ z) 0) :
    ∀ᶠ β in 𝓝 (0 : ℂ), 𝒦      (fun z => φ z β) (S : Set ℂ) := by
  classical
  have H : ∀ᶠ β in 𝓝 (0 : ℂ), ∀ z ∈ S, ∀ w ∈ S, φ z β = φ w β → z = w := by
    apply (eventually_all_finset S).mpr
    intro z hz
    apply (eventually_all_finset S).mpr
    intro w hw
    by_cases hzw : z = w
    · exact Eventually.of_forall (fun _ _ => hzw)
    · have Hne := ((hcont z hz).ne_iff_eventually_ne (hcont w hw)).mp
        (by simpa only [hinit z hz, hinit w hw] using hzw)
      filter_upwards [Hne] with β hβ
      exact fun h => False.elim (hβ h)
  exact H
theorem exists_local_mobius_critical_values (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) ∧
      ∀ᶠ β in 𝓝 (0 : ℂ),
        (F β).derivative.roots.map (F β).eval =
          p.derivative.roots.map (fun z => mobius β (p.eval z)) := by
  classical
  obtain ⟨r, hr, F, hF0, hF, hder, hsource⟩ := exists_local_mobius_lift n hn p hp hd hc
  choose ρ hρ hρr φ hφ0 hφ hcomp using hsource
  let S := p.derivative.roots.toFinset
  have hcont (z : ℂ) : ContinuousAt (φ z) 0 := (hφ z 0 (mem_ball_self (hρ z))).continuousAt
  have hinj := finite_trajectories_eventually_injective S φ
    (fun z _ => hφ0 z) (fun z _ => hcont z)
  have hballs : ∀ᶠ β in 𝓝 (0 : ℂ), ∀ z ∈ S, β ∈ ball (0 : ℂ) (ρ z) :=
    (eventually_all_finset S).mpr (fun z _ => ball_mem_nhds (0 : ℂ) (hρ z))
  refine ⟨r, hr, F, hF0, hF, hder, ?_⟩
  filter_upwards [hinj, hballs, ball_mem_nhds (0 : ℂ) hr] with β hinjβ hballsβ hβ
  have hm (z : ℂ) (hz : z ∈ p.derivative.roots) :
      p.derivative.rootMultiplicity z ≤ (F β).derivative.rootMultiplicity (φ z β) := by
    have H := critical_multiplicity_along_source_trajectory n hn F (φ z)
      (ball (0 : ℂ) (ρ z)) isOpen_ball (convex_ball (0 : ℂ) (ρ z)).isPreconnected
      (mem_ball_self (hρ z))
      (fun t ht => ⟨(hF t (ball_subset_ball (hρr z) ht)).1,
        (hF t (ball_subset_ball (hρr z) ht)).2.1⟩)
      (fun j t ht => hder j t (ball_subset_ball (hρr z) ht)) (hφ z)
      β (hballsβ z (by simpa [S] using hz))
    simpa only [hF0, hφ0 z] using H
  have hmap := roots_map_of_multiplicity_bounds p.derivative (F β).derivative
    (fun z => φ z β) (by rw [natDegree_derivative, natDegree_derivative, hd, (hF β hβ).2.1])
    (by simpa only [S, Multiset.coe_toFinset] using hinjβ) hm
  rw [← hmap, 𝓺            ]
  apply 𝕭               rfl
  intro z hz
  exact hcomp z β (hballsβ z (by simpa [S] using hz))
end EHP
end
section
open Polynomial
namespace EHP
def universalCriticalResultant (n : ℕ) (w : ℂ) : MvPolynomial (Fin n) ℂ := 𝓐                 (universalNormalizedDerivative n)
    (universalMonic n - C (𝒯           w)) (n - 1) n
def criticalResultant (n : ℕ) (p : ℂ[X]) (w : ℂ) : ℂ := 𝓐                 (C (n : ℂ)⁻¹ * p.derivative) (p - C w) (n - 1) n
theorem universalCriticalResultant_specialize (n : ℕ) (a : Fin n → ℂ) (w : ℂ) :
    𝒧              a (universalCriticalResultant n w) =
      criticalResultant n (monicFromCoefficients n a) w := by
  have h₁ := universalNormalizedDerivative_specialize n a
  have h₂ : (universalMonic n - C (𝒯           w)).map (𝒧              a) =
      monicFromCoefficients n a - C w := by
    rw [𝕛              , universalMonic_specialize, 𝓴            , 𝓠               ]
  exact (resultant_map_map (universalNormalizedDerivative n)
    (universalMonic n - C (𝒯           w)) (n - 1) n (𝒧              a)).symm.trans
      (congrArg₂ (fun f g : ℂ[X] => 𝓐                 f g (n - 1) n) h₁ h₂)
theorem analytic_criticalResultant (n : ℕ) (w : ℂ) :
    AnalyticOnNhd ℂ (fun a : Fin n → ℂ => criticalResultant n (monicFromCoefficients n a) w)
      𝒸     := by
  simpa only [universalCriticalResultant_specialize] using
    AnalyticOnNhd.eval_mvPolynomial (universalCriticalResultant n w)
theorem criticalResultant_eq_product (n : ℕ) (hn : 1 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (w : ℂ) :
    criticalResultant n p w =
      (p.derivative.roots.map (fun z => p.eval z - w)).prod := by
  have hn0 : 0 < p.natDegree := by omega
  have hnc : (n : ℂ) ≠ 0 := 𝒷.mpr             (by omega)
  have hnorm : C (n : ℂ)⁻¹ * p.derivative = normalizedDerivative p := by
    simp only [normalizedDerivative, hd]
  have hdegree : (p - C w).natDegree ≤ n := by
    simpa only [hd, natDegree_C, Nat.max_zero] using natDegree_sub_le p (C w)
  have H := resultant_eq_prod_eval (normalizedDerivative p) (p - C w) n hdegree
    (IsAlgClosed.splits _)
  rw [normalizedDerivative_natDegree p hn0, hd,
    (normalizedDerivative_monic p hp hn0).leadingCoeff, one_pow, one_mul] at H
  change 𝓐                 (C (n : ℂ)⁻¹ * p.derivative) (p - C w) (n - 1) n = _
  rw [hnorm, H]
  simp only [normalizedDerivative, hd, roots_C_mul _ (inv_ne_zero hnc),
    eval_sub, eval_C]
theorem criticalResultant_eq_zero_of_critical (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (z : ℂ) (hz : IsCriticalPoint p z) :
    criticalResultant n p (p.eval z) = 0 := by
  rw [criticalResultant_eq_product n (by omega) p hp hd]
  apply 𝕧                 
  apply 𝓊.mpr            
  exact ⟨z, (mem_roots (derivative_ne_zero.mpr (by omega))).mpr hz, sub_self _⟩
end EHP
end
section
open Polynomial
namespace EHP
theorem polynomial_flows_unique (n : ℕ) (hn : 1 ≤ n) (G : ℂ[X])
    (F H : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hH : ∀ β ∈ U, (H β).Monic ∧ (H β).natDegree = n)
    (hdF : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((targetRemainder G (F β)).coeff j) β)
    (hdH : ∀ j β, β ∈ U → HasDerivAt (fun t => (H t).coeff j)
      ((targetRemainder G (H β)).coeff j) β)
    (hinit : F 0 = H 0) : 𝔔     F H U := by
  let a : ℂ → Fin n → ℂ := fun β => 𝒡            n (F β)
  let b : ℂ → Fin n → ℂ := fun β => 𝒡            n (H β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have hbeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (b β) = H β :=
    monicFromCoefficients_toFn_of_degree (H β) n (hH β hβ).1 (hH β hβ).2
  have ha (β : ℂ) (hβ : β ∈ U) : HasDerivAt a (targetVectorField n G (a β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, haeq β hβ] using! hdF j β hβ
  have hb (β : ℂ) (hβ : β ∈ U) : HasDerivAt b (targetVectorField n G (b β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, hbeq β hβ] using! hdH j β hβ
  have hba : b 0 = a 0 := by simp only [a, b, hinit]
  have heq := holomorphic_ode_unique (targetVectorField n G) (a 0)
    (analytic_targetVectorField n (by omega) G (a 0) (𝓦         _))
    a b U hU hUc h0 ha hb rfl hba
  intro β hβ
  rw [← haeq β hβ, ← hbeq β hβ, heq hβ]
end EHP
end
section
open Polynomial Metric Filter
open scoped Topology
namespace EHP
theorem analytic_multiset_product (s : Multiset ℂ) (f : ℂ → ℂ → ℂ) (U : Set ℂ)
    (hf : ∀ z ∈ s, AnalyticOnNhd ℂ (f z) U) :
    AnalyticOnNhd ℂ (fun β => (s.map (fun z => f z β)).prod) U := by
  induction s using 𝔘                  with
  | empty => simpa only [𝕬             , 𝕥              ] using
      (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) U)
  | @cons z s ih =>
    have hz := hf z (𝔒                   _ _)
    have hs := ih (fun w hw => hf w (𝔈                     hw))
    simpa only [𝓵             , 𝓰              ] using! hz.mul hs
theorem mobius_flow_local_critical_values (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β) :
    ∀ᶠ β in 𝓝 (0 : ℂ), (F β).derivative.roots.map (F β).eval =
      (F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z)) := by
  obtain ⟨r, hr, H, hH0, hH, hdH, hcv⟩ := exists_local_mobius_critical_values n hn
    (F 0) (hF 0 h0).1 (hF 0 h0).2 hcenter
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let ρ : ℝ := min r ε
  have hρ : 0 < ρ := lt_min hr hε
  have hsubr : ball (0 : ℂ) ρ ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hsubU : ball (0 : ℂ) ρ ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hεU
  have heq := polynomial_flows_unique n (by omega) (X ^ 2) F H
    (ball (0 : ℂ) ρ) isOpen_ball (convex_ball (0 : ℂ) ρ).isPreconnected (mem_ball_self hρ)
    (fun β hβ => hF β (hsubU hβ))
    (fun β hβ => ⟨(hH β (hsubr hβ)).1, (hH β (hsubr hβ)).2.1⟩)
    (fun j β hβ => by
      simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder]
        using (hder j β (hsubU hβ)))
    (fun j β hβ => by
      simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder]
        using (hdH j β (hsubr hβ))) hH0.symm
  filter_upwards [hcv, ball_mem_nhds (0 : ℂ) hρ] with β hcvβ hβ
  rw [heq hβ]
  exact hcvβ
theorem mobius_flow_critical_resultant (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hpole : ∀ β ∈ U, ∀ z ∈ (F 0).derivative.roots, 1 - β * (F 0).eval z ≠ 0)
    (w : ℂ) :
    ∀ β ∈ U, criticalResultant n (F β) w =
      ((F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z) - w)).prod := by
  let a : ℂ → Fin n → ℂ := fun β => 𝒡            n (F β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha : AnalyticOnNhd ℂ a U := by
    apply AnalyticOnNhd.pi
    intro j
    exact (show DifferentiableOn ℂ (fun t => a t j) U from
      fun β hβ => (hder j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hl : AnalyticOnNhd ℂ (fun β => criticalResultant n (F β) w) U := by
    have H := (analytic_criticalResultant n w).comp ha (𝓪            _ _)
    apply AnalyticOnNhd.congr hU H
    intro β hβ
    change criticalResultant n (monicFromCoefficients n (a β)) w = _
    rw [haeq β hβ]
  have hr : AnalyticOnNhd ℂ
      (fun β => ((F 0).derivative.roots.map (fun z => mobius β ((F 0).eval z) - w)).prod) U := by
    apply analytic_multiset_product
    intro z hz
    apply AnalyticOnNhd.sub _ analyticOnNhd_const
    exact (show DifferentiableOn ℂ (fun β => mobius β ((F 0).eval z)) U from
      fun β hβ => (mobius_parameter_hasDerivAt (hpole β hβ z hz)).differentiableAt.differentiableWithinAt
      ).analyticOnNhd hU
  apply hl.eqOn_of_preconnected_of_eventuallyEq hr hUc h0
  have hcv := mobius_flow_local_critical_values n hn F U hU h0 hF hcenter hder
  filter_upwards [hcv, hU.mem_nhds h0] with β hcvβ hβ
  rw [criticalResultant_eq_product n (by omega) (F β) (hF β hβ).1 (hF β hβ).2]
  have H := congrArg (fun s : Multiset ℂ => (s.map (fun v => v - w)).prod) hcvβ
  simpa only [𝓺            , 𝓔               ] using H
theorem critical_value_of_mobius_flow (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hpole : ∀ β ∈ U, ∀ z ∈ (F 0).derivative.roots, 1 - β * (F 0).eval z ≠ 0)
    (β : ℂ) (hβ : β ∈ U) (ζ : ℂ) (hζ : IsCriticalPoint (F β) ζ) :
    ∃ z, IsCriticalPoint (F 0) z ∧ (F β).eval ζ = mobius β ((F 0).eval z) := by
  have H := mobius_flow_critical_resultant n hn F U hU hUc h0 hF hcenter hder hpole
    ((F β).eval ζ) β hβ
  rw [criticalResultant_eq_zero_of_critical n hn (F β) (hF β hβ).1 (hF β hβ).2 ζ hζ] at H
  obtain ⟨z, hz, he⟩ := 𝓊.mp             (𝕦.mp                      H.symm)
  refine ⟨z, (mem_roots (derivative_ne_zero.mpr (by rw [(hF 0 h0).2]; omega))).mp hz, ?_⟩
  exact (sub_eq_zero.mp he).symm
end EHP
end
section
open Polynomial Metric
namespace EHP
theorem mobius_denominator_norm_lower (β v : ℂ) (r : ℝ)
    (hβ : ‖β‖ ≤ r) (hv : ‖v‖ ≤ 1) :
    1 - r ≤ ‖1 - β * v‖ := by
  have H : ‖β * v‖ ≤ r := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hv (norm_nonneg β)).trans (by simpa using hβ)
  have H' := norm_sub_norm_le (1 : ℂ) (β * v)
  simp only [norm_one] at H'
  linarith
theorem mobius_norm_bound (β v : ℂ) (r : ℝ) (hr : r < 1)
    (hβ : ‖β‖ ≤ r) (hv : ‖v‖ ≤ 1) :
    ‖mobius β v‖ ≤ 1 / (1 - r) := by
  have hd := mobius_denominator_norm_lower β v r hβ hv
  have hp : 0 < 1 - r := by linarith
  have hdp : 0 < ‖1 - β * v‖ := hp.trans_le hd
  simp only [mobius, norm_div]
  exact div_le_div₀ zero_le_one hv hp hd
theorem mobius_flow_critical_value_bound (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hinit : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (r : ℝ) (hr : r < 1) (hUr : U ⊆ closedBall (0 : ℂ) r) :
    ∀ β ∈ U, ∀ ζ, IsCriticalPoint (F β) ζ → ‖(F β).eval ζ‖ ≤ 1 / (1 - r) := by
  have hpole (β : ℂ) (hβ : β ∈ U) (z : ℂ) (hz : z ∈ (F 0).derivative.roots) :
      1 - β * (F 0).eval z ≠ 0 := by
    have hcv := hinit z ((mem_roots (derivative_ne_zero.mpr
      (by rw [(hF 0 h0).2]; omega))).mp hz)
    have H := mobius_denominator_norm_lower β ((F 0).eval z) r
      (by simpa using hUr hβ) hcv
    exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - r) H)
  intro β hβ ζ hζ
  obtain ⟨z, hz, he⟩ := critical_value_of_mobius_flow n hn F U hU hUc h0 hF
    hcenter hder hpole β hβ ζ hζ
  rw [he]
  exact mobius_norm_bound β ((F 0).eval z) r hr (by simpa using hUr hβ) (hinit z hz)
theorem exists_mobius_flow_coefficient_bound (n : ℕ) (hn : 2 ≤ n)
    (r : ℝ) (hr : r < 1) :
    ∃ B : ℝ, ∀ (F : ℂ → ℂ[X]) (U : Set ℂ),
      IsOpen U → IsPreconnected U → 0 ∈ U →
      (∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) →
      (∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) →
      (∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1) →
      U ⊆ closedBall (0 : ℂ) r → ∀ β ∈ U, ‖𝒡            n (F β)‖ ≤ B := by
  obtain ⟨B, hB⟩ := exists_norm_bound_of_critical_values n hn (1 / (1 - r))
  refine ⟨B, ?_⟩
  intro F U hU hUc h0 hF hder hinit hUr β hβ
  apply hB
  have heq := monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2.1
  change IsCentered (monicFromCoefficients n (𝒡            n (F β))) ∧ _
  rw [heq]
  exact ⟨(hF β hβ).2.2, mobius_flow_critical_value_bound n hn F U hU hUc h0
    (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) (hF 0 h0).2.2 hder hinit r hr hUr β hβ⟩
end EHP
end
section
open Polynomial
namespace EHP
theorem norm_source_le_coefficients_eval (n : ℕ) (hn : 0 < n) (a : Fin n → ℂ) (z : ℂ) :
    ‖z‖ ≤ ‖a‖ + ‖(monicFromCoefficients n a).eval z‖ + 1 := by
  let p := monicFromCoefficients n a
  let w := p.eval z
  let q := p - C w
  have hp : p.Monic := monicFromCoefficients_monic n a
  have hd : p.natDegree = n := monicFromCoefficients_natDegree n a
  have hq : q.Monic := hp.sub_of_left (degree_lt_degree (by simpa only [natDegree_C, hd]))
  have hqd : q.natDegree = n := by simp only [q, natDegree_sub_C, hd]
  have hroot : q.IsRoot z := by simp [q, w]
  have hc (j : ℕ) (hj : j ∈ 𝒳         q.natDegree) :
      ‖q.coeff j‖₊ ≤ ‖a‖₊ + ‖w‖₊ := by
    have hjn : j < n := by simpa only [𝓌            , hqd] using hj
    have hlow : p.coeff j = a ⟨j, hjn⟩ := monicFromCoefficients_coeff_low n a ⟨j, hjn⟩
    have H : ‖q.coeff j‖ ≤ ‖a‖ + ‖w‖ := by
      calc
        ‖q.coeff j‖ = ‖a ⟨j, hjn⟩ - (C w).coeff j‖ := by simp only [q, coeff_sub, hlow]
        _ ≤ ‖a ⟨j, hjn⟩‖ + ‖(C w).coeff j‖ := norm_sub_le _ _
        _ ≤ ‖a‖ + ‖w‖ := add_le_add (norm_le_pi_norm a ⟨j, hjn⟩) (by
          by_cases hj0 : j = 0
          · simp only [hj0, coeff_C_zero, le_refl]
          · simp only [coeff_C_of_ne_zero hj0, norm_zero, norm_nonneg])
    exact_mod_cast H
  have H : q.cauchyBound ≤ ‖a‖₊ + ‖w‖₊ + 1 := by
    simp only [𝕡                  , hq.leadingCoeff, nnnorm_one, div_one]
    exact add_le_add (𝕄          hc) le_rfl
  have H' := hroot.norm_lt_cauchyBound hq.ne_zero
  exact_mod_cast H'.le.trans H
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem coupled_mobius_flow_properties (n : ℕ) (hn : 2 ≤ n)
    (γ : ℂ → (Fin n → ℂ) × ℂ) (r : ℝ) (hr : 0 < r)
    (hγ : ∀ β ∈ ball (0 : ℂ) r, HasDerivAt γ (coupledTargetVectorField n (X ^ 2) (γ β)) β)
    (hc : IsCentered (monicFromCoefficients n (γ 0).1)) :
    (∀ β ∈ ball (0 : ℂ) r, IsCentered (monicFromCoefficients n (γ β).1)) ∧
    (∀ j β, β ∈ ball (0 : ℂ) r →
      HasDerivAt (fun t => (monicFromCoefficients n (γ t).1).coeff j)
        ((deformationRemainder (monicFromCoefficients n (γ β).1)).coeff j) β) ∧
    (∀ β ∈ ball (0 : ℂ) r,
      HasDerivAt (fun t => (monicFromCoefficients n (γ t).1).eval (γ t).2)
        (((monicFromCoefficients n (γ β).1).eval (γ β).2) ^ 2) β) := by
  obtain ⟨hcen, hder⟩ := coefficient_trajectory_properties n hn (X ^ 2) (fun t => (γ t).1)
    (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hc
    (fun β hβ => (hγ β hβ).fst)
  refine ⟨hcen, ?_, ?_⟩
  · simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder] using hder
  · intro β hβ
    simpa only [eval_pow, eval_X] using
      polynomial_source_flow_eval (fun t => monicFromCoefficients n (γ t).1)
        (fun t => (γ t).2) (X ^ 2) β n hn
        (Eventually.of_forall (fun _ => monicFromCoefficients_natDegree n _))
        (fun j => hder j β hβ) (hγ β hβ).snd
end EHP
end
section
open Polynomial Metric Set
namespace EHP
theorem source_trajectories_eq_of_eq_at (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ ψ : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
    (hψ : ∀ β ∈ U, HasDerivAt ψ ((deformationQuotient (F β)).eval (ψ β)) β)
    (β₀ : ℂ) (hβ₀ : β₀ ∈ U) (heq : φ β₀ = ψ β₀) : EqOn φ ψ U := by
  let a : ℂ → Fin n → ℂ := fun β => 𝒡            n (F β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha (β : ℂ) (hβ : β ∈ U) : HasDerivAt a (targetVectorField n (X ^ 2) (a β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, targetRemainder, pow_comp, X_comp,
      haeq β hβ, deformationRemainder] using! hder j β hβ
  have hφpair (β : ℂ) (hβ : β ∈ U) :
      HasDerivAt (fun t => (a t, φ t))
        (coupledTargetVectorField n (X ^ 2) (a β, φ β)) β := by
    simpa only [coupledTargetVectorField, pow_comp, X_comp, haeq β hβ, deformationQuotient]
      using! (ha β hβ).prodMk (hφ β hβ)
  have hψpair (β : ℂ) (hβ : β ∈ U) :
      HasDerivAt (fun t => (a t, ψ t))
        (coupledTargetVectorField n (X ^ 2) (a β, ψ β)) β := by
    simpa only [coupledTargetVectorField, pow_comp, X_comp, haeq β hβ, deformationQuotient]
      using! (ha β hβ).prodMk (hψ β hβ)
  have H := holomorphic_ode_unique_at (coupledTargetVectorField n (X ^ 2))
    (analytic_coupledTargetVectorField n (by omega) (X ^ 2))
    (fun t => (a t, φ t)) (fun t => (a t, ψ t)) U hU hUc β₀ hβ₀ hφpair hψpair
    (by rw [heq])
  intro β hβ
  exact congrArg Prod.snd (H hβ)
end EHP
end
section
open Polynomial Metric Set
namespace EHP
theorem mobius_denominator_norm_lower_general (β v : ℂ) (r : ℝ) (hβ : ‖β‖ ≤ r) :
    1 - r * ‖v‖ ≤ ‖1 - β * v‖ := by
  have H : ‖β * v‖ ≤ r * ‖v‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hβ (norm_nonneg v)
  have H' := norm_sub_norm_le (1 : ℂ) (β * v)
  simp only [norm_one] at H'
  linarith
theorem mobius_norm_bound_general (β v : ℂ) (r : ℝ) (hr : r * ‖v‖ < 1)
    (hβ : ‖β‖ ≤ r) : ‖mobius β v‖ ≤ ‖v‖ / (1 - r * ‖v‖) := by
  have hd := mobius_denominator_norm_lower_general β v r hβ
  simp only [mobius, norm_div]
  exact div_le_div₀ (norm_nonneg v) le_rfl (by linarith) hd
theorem exists_coupled_mobius_flow_on_ball (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (z : ℂ) (hz : R * ‖p.eval z‖ < 1) :
    ∃ γ : ℂ → (Fin n → ℂ) × ℂ, γ 0 = (𝒡            n p, z) ∧
      ∀ β ∈ ball (0 : ℂ) R, HasDerivAt γ (coupledTargetVectorField n (X ^ 2) (γ β)) β := by
  have hpcoeff := monicFromCoefficients_toFn_of_degree p n hp hd
  obtain ⟨B, hB⟩ := exists_mobius_flow_coefficient_bound n hn R hR1
  let C : ℝ := ‖p.eval z‖ / (1 - R * ‖p.eval z‖)
  apply exists_holomorphic_ode_on_ball_of_bound (coupledTargetVectorField n (X ^ 2))
    (analytic_coupledTargetVectorField n (by omega) (X ^ 2)) (𝒡            n p, z)
    R (max B (B + C + 1)) hR
  intro r hr hrR γ hγ0 hγ
  let F : ℂ → ℂ[X] := fun β => monicFromCoefficients n (γ β).1
  have hF0 : F 0 = p := by simp only [F, hγ0, hpcoeff]
  have hφ0 : (γ 0).2 = z := by simp only [hγ0]
  obtain ⟨hcen, hder, heval⟩ := coupled_mobius_flow_properties n hn γ r hr hγ
    (by simpa only [hγ0, hpcoeff])
  have hF (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β) :=
    ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _, hcen β hβ⟩
  have hcoef := hB F (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
    (mem_ball_self hr) hF hder (by simpa only [hF0])
    ((ball_subset_ball hrR).trans ball_subset_closedBall)
  have hid := riccati_solution_eq_mobius (fun t => (F t).eval (γ t).2) (p.eval z) r hr
    heval (by simp only [hF0, hφ0]) (by
      intro β hβ
      have hb : ‖β‖ ≤ R := (show ‖β‖ < r by simpa using hβ).le.trans hrR
      exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - R * ‖p.eval z‖)
        (mobius_denominator_norm_lower_general β (p.eval z) R hb)))
  intro β hβ
  have haB : ‖(γ β).1‖ ≤ B := by simpa only [F, toFn_monicFromCoefficients] using hcoef β hβ
  have hvB : ‖(F β).eval (γ β).2‖ ≤ C := by
    have he : (F β).eval (γ β).2 = mobius β (p.eval z) := hid hβ
    rw [he]
    exact mobius_norm_bound_general β (p.eval z) R hz
      ((show ‖β‖ < r by simpa using hβ).le.trans hrR)
  apply norm_prod_le_iff.mpr
  refine ⟨haB.trans (le_max_left _ _), ?_⟩
  exact (norm_source_le_coefficients_eval n (by omega) (γ β).1 (γ β).2).trans
    ((add_le_add (add_le_add haB hvB) le_rfl).trans (le_max_right _ _))
theorem mobius_source_trajectory_on_ball (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) :
    ∃ φ : ℂ → ℂ, φ 0 = z ∧
      (∀ β ∈ ball (0 : ℂ) R, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) ∧
      (∀ β ∈ ball (0 : ℂ) R, (F β).eval (φ β) = mobius β ((F 0).eval z)) := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hsub : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
  obtain ⟨γ, hγ0, hγ⟩ := exists_coupled_mobius_flow_on_ball n hn (F 0)
    (hF 0 h0).1 (hF 0 h0).2.1 (hF 0 h0).2.2 hcv R hR hR1 z hz
  let H : ℂ → ℂ[X] := fun β => monicFromCoefficients n (γ β).1
  have hH0 : H 0 = F 0 := by
    simp only [H, hγ0]
    exact monicFromCoefficients_toFn_of_degree (F 0) n (hF 0 h0).1 (hF 0 h0).2.1
  obtain ⟨_, hdH, hval⟩ := coupled_mobius_flow_properties n hn γ R hR hγ
    (by change IsCentered (H 0); rw [hH0]; exact (hF 0 h0).2.2)
  have heq := polynomial_flows_unique n (by omega) (X ^ 2) F H (ball (0 : ℂ) R)
    isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self hR)
    (fun β hβ => ⟨(hF β (hsub hβ)).1, (hF β (hsub hβ)).2.1⟩)
    (fun _ _ => ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _⟩)
    (fun j β hβ => by
      simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder] using hder j β (hsub hβ))
    (by simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder, H] using hdH) hH0.symm
  have hid := riccati_solution_eq_mobius (fun t => (H t).eval (γ t).2) ((F 0).eval z) R
    hR hval (by simp only [hH0, hγ0]) (by
      intro β hβ
      exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - R * ‖(F 0).eval z‖)
        (mobius_denominator_norm_lower_general β ((F 0).eval z) R
          (show ‖β‖ < R by simpa using hβ).le)))
  refine ⟨fun β => (γ β).2, by simp only [hγ0], ?_, ?_⟩
  · intro β hβ
    have Hder : HasDerivAt (fun t => (γ t).2)
        ((deformationQuotient (H β)).eval (γ β).2) β := by
      simpa only [coupledTargetVectorField, pow_comp, X_comp, deformationQuotient, H]
        using (show HasDerivAt (fun t => (γ t).2)
          (coupledTargetVectorField n (X ^ 2) (γ β)).2 β from (hγ β hβ).snd)
    rwa [← heq hβ] at Hder
  · intro β hβ
    rw [heq hβ]
    exact hid hβ
end EHP
end
section
open Metric Set
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
theorem holomorphic_ode_stability (V : E → E) (f g : ℂ → E)
    (R L : ℝ) (hf : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt g (V (g z)) z)
    (hL : ∀ z ∈ ball (0 : ℂ) R, ‖V (f z) - V (g z)‖ ≤ L * ‖f z - g z‖)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
    ‖f β - g β‖ ≤ ‖f 0 - g 0‖ * 𝔏     (‖β‖ * L) := by
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) * β ∈ ball (0 : ℂ) R := by
    simp only [mem_ball, dist_zero_right] at hβ ⊢
    rw [norm_mul, 𝒱             , 𝒩            , abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg β) ht.2).trans_lt hβ
  let u : ℝ → E := fun t => f ((t : ℂ) * β) - g ((t : ℂ) * β)
  have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt u (β • (V (f ((t : ℂ) * β)) - V (g ((t : ℂ) * β)))) t := by
    have htder : HasDerivAt (fun s : ℝ => (s : ℂ) * β) β t := by
      simpa only [𝔓                   , 𝒵              , one_mul]
        using 𝒼.hasDerivAt.mul_const              β
    simpa only [𝓶             , u] using!
      ((hf _ (hpath t ht)).sub (hg _ (hpath t ht))).scomp t htder
  have H := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hu t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (δ := ‖f 0 - g 0‖) (K := ‖β‖ * L) (ε := 0)
    (by simp [u]) (by
      intro t ht
      rw [norm_smul]
      have H := mul_le_mul_of_nonneg_left (hL _ (hpath t ⟨ht.1, ht.2.le⟩)) (norm_nonneg β)
      simpa only [u, mul_assoc, add_zero] using H) 1 (by norm_num)
  simpa only [u, 𝒵              , one_mul, sub_zero, mul_one, gronwallBound_ε0] using H
theorem holomorphic_ode_reverse_stability (V : E → E) (f g : ℂ → E)
    (R L : ℝ) (hf : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt g (V (g z)) z)
    (hL : ∀ z ∈ ball (0 : ℂ) R, ‖V (f z) - V (g z)‖ ≤ L * ‖f z - g z‖)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
    ‖f 0 - g 0‖ ≤ ‖f β - g β‖ * 𝔏     (‖β‖ * L) := by
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (1 - (t : ℂ)) * β ∈ ball (0 : ℂ) R := by
    simp only [mem_ball, dist_zero_right] at hβ ⊢
    rw [norm_mul, ← 𝒵              , ← 𝓳              , 𝒱             , 𝒩            , abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t)]
    exact (mul_le_of_le_one_left (norm_nonneg β) (by linarith [ht.1] : 1 - t ≤ 1)).trans_lt hβ
  let u : ℝ → E := fun t => f ((1 - (t : ℂ)) * β) - g ((1 - (t : ℂ)) * β)
  have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt u ((-β) •
        (V (f ((1 - (t : ℂ)) * β)) - V (g ((1 - (t : ℂ)) * β)))) t := by
    have htder : HasDerivAt (fun s : ℝ => (1 - (s : ℂ)) * β) (-β) t := by
      simpa only [Pi.sub_apply, 𝔓                   , 𝒵              ,
        zero_sub, neg_mul, one_mul]
        using! ((hasDerivAt_const t (1 : ℂ)).sub 𝒼.hasDerivAt             ).mul_const β
    simpa only [𝓶             , u] using!
      ((hf _ (hpath t ht)).sub (hg _ (hpath t ht))).scomp t htder
  have H := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hu t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (δ := ‖f β - g β‖) (K := ‖β‖ * L) (ε := 0)
    (by simp [u]) (by
      intro t ht
      rw [norm_smul, norm_neg]
      have H := mul_le_mul_of_nonneg_left (hL _ (hpath t ⟨ht.1, ht.2.le⟩)) (norm_nonneg β)
      simpa only [u, mul_assoc, add_zero] using H) 1 (by norm_num)
  simpa only [u, 𝒵              , sub_self, zero_mul, sub_zero, mul_one,
    gronwallBound_ε0] using H
variable [CompleteSpace E] [ProperSpace E]
theorem exists_lipschitz_bound_on_bounded_states (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (B : ℝ) :
    ∃ L ≥ (0 : ℝ), ∀ x y : E, ‖x‖ ≤ B → ‖y‖ ≤ B →
      ‖V x - V y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall (0 : E) B).exists_bound_of_continuousOn
    (hV.fderiv.continuousOn.mono (subset_univ _))
  refine ⟨max L₀ 0, le_max_right _ _, ?_⟩
  intro x y hx hy
  exact (convex_closedBall (0 : E) B).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hV z (mem_univ _)).differentiableAt)
    (fun z hz => (hL₀ z hz).trans (le_max_left _ _))
    (by simpa using hy) (by simpa using hx)
end EHP
end
section
open Polynomial Metric Set
open scoped NNReal
namespace EHP
theorem coupled_of_polynomial_source_flows (n : ℕ) (F : ℂ → ℂ[X])
    (φ : ℂ → ℂ) (β : ℂ) (hF : (F β).Monic) (hd : (F β).natDegree = n)
    (hder : ∀ j, HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) :
    HasDerivAt (fun t => (𝒡            n (F t), φ t))
      (coupledTargetVectorField n (X ^ 2) (𝒡            n (F β), φ β)) β := by
  have haeq := monicFromCoefficients_toFn_of_degree (F β) n hF hd
  have ha : HasDerivAt (fun t => 𝒡            n (F t))
      (targetVectorField n (X ^ 2) (𝒡            n (F β))) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, targetRemainder, pow_comp, X_comp,
      haeq, deformationRemainder] using! hder j
  simpa only [coupledTargetVectorField, pow_comp, X_comp, haeq, deformationQuotient]
    using! ha.prodMk hφ
theorem source_family_bilipschitz (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
    ∃ K : ℝ≥0, LipschitzOnWith K (Φ β) {z | R * ‖(F 0).eval z‖ < 1} ∧
      ∀ z w : ℂ, R * ‖(F 0).eval z‖ < 1 → R * ‖(F 0).eval w‖ < 1 →
        ‖z - w‖ ≤ K * ‖Φ β z - Φ β w‖ := by
  obtain ⟨r, hβr, hrR⟩ := exists_between (show ‖β‖ < R by simpa using hβ)
  have hr : 0 < r := (norm_nonneg β).trans_lt hβr
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  let a : ℂ → Fin n → ℂ := fun t => 𝒡            n (F t)
  have ha (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      ContinuousAt a t := by
    apply continuousAt_pi.mpr
    intro j
    exact (hder j t ht).continuousAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (fun t ht => (ha t (hsub ht)).continuousWithinAt)
  let C : ℝ := 1 / (R - r)
  let D : ℝ := max B (B + C + 1)
  let γ : ℂ → ℂ → (Fin n → ℂ) × ℂ := fun z t => (a t, Φ t z)
  have hγ (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) (t : ℂ)
      (ht : t ∈ ball (0 : ℂ) r) :
      HasDerivAt (γ z) (coupledTargetVectorField n (X ^ 2) (γ z t)) t := by
    have htR := (ball_subset_ball hrR.le) ht
    exact coupled_of_polynomial_source_flows n F (fun t => Φ t z) t
      (hF t htR).1 (hF t htR).2 (fun j => hder j t htR) (hΦ z hz t htR)
  have hbound (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) (t : ℂ)
      (ht : t ∈ ball (0 : ℂ) r) : ‖γ z t‖ ≤ D := by
    have htR := (ball_subset_ball hrR.le) ht
    have haB : ‖a t‖ ≤ B := hB t (ball_subset_closedBall ht)
    have hv : r * ‖(F 0).eval z‖ < 1 :=
      (mul_le_mul_of_nonneg_right hrR.le (norm_nonneg _)).trans_lt hz
    have hval : ‖(F t).eval (Φ t z)‖ ≤ C := by
      rw [hcomp z hz t htR]
      refine (mobius_norm_bound_general t ((F 0).eval z) r hv
        (show ‖t‖ < r by simpa using ht).le).trans ?_
      dsimp [C]
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      nlinarith
    have hrecon := monicFromCoefficients_toFn_of_degree (F t) n (hF t htR).1 (hF t htR).2
    have hzB : ‖Φ t z‖ ≤ B + C + 1 := by
      have H := norm_source_le_coefficients_eval n (by omega) (a t) (Φ t z)
      change ‖Φ t z‖ ≤ ‖a t‖ + ‖(monicFromCoefficients n (a t)).eval (Φ t z)‖ + 1 at H
      rw [show monicFromCoefficients n (a t) = F t from hrecon] at H
      exact H.trans (add_le_add (add_le_add haB hval) le_rfl)
    exact norm_prod_le_iff.mpr ⟨haB.trans (le_max_left _ _), hzB.trans (le_max_right _ _)⟩
  obtain ⟨L, hL, hLip⟩ := exists_lipschitz_bound_on_bounded_states
    (coupledTargetVectorField n (X ^ 2))
    (analytic_coupledTargetVectorField n (by omega) (X ^ 2)) D
  have Hnorm (z w t : ℂ) : ‖γ z t - γ w t‖ = ‖Φ t z - Φ t w‖ := by
    simp only [γ, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  refine ⟨⟨𝔏     (‖β‖ * L), (Real.exp_pos _).le⟩, ?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    have H := holomorphic_ode_stability (coupledTargetVectorField n (X ^ 2))
      (γ z) (γ w) r L (hγ z hz) (hγ w hw)
      (fun t ht => hLip _ _ (hbound z hz t ht) (hbound w hw t ht)) β (by simpa using hβr)
    rw [Hnorm z w β, Hnorm z w 0, hΦ0 z hz, hΦ0 w hw] at H
    simp only [dist_eq_norm]
    change ‖Φ β z - Φ β w‖ ≤ 𝔏     (‖β‖ * L) * ‖z - w‖
    simpa only [mul_comm] using H
  · intro z w hz hw
    have H := holomorphic_ode_reverse_stability (coupledTargetVectorField n (X ^ 2))
      (γ z) (γ w) r L (hγ z hz) (hγ w hw)
      (fun t ht => hLip _ _ (hbound z hz t ht) (hbound w hw t ht)) β (by simpa using hβr)
    rw [Hnorm z w β, Hnorm z w 0, hΦ0 z hz, hΦ0 w hw] at H
    change ‖z - w‖ ≤ 𝔏     (‖β‖ * L) * ‖Φ β z - Φ β w‖
    simpa only [mul_comm] using H
end EHP
end
section
open Polynomial Metric Set
namespace EHP
theorem source_family_uniform_state_bound (n : ℕ) (hn : 1 ≤ n)
    (F : ℂ → ℂ[X]) (R r : ℝ) (hrR : r < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hcoeff : ContinuousOn (fun β => 𝒡            n (F β)) (ball (0 : ℂ) R))
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z)) :
    ∃ D : ℝ, ∀ β ∈ closedBall (0 : ℂ) r, ∀ z, R * ‖(F 0).eval z‖ < 1 →
      ‖(𝒡            n (F β), Φ β z)‖ ≤ D := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (hcoeff.mono hsub)
  let C : ℝ := 1 / (R - r)
  refine ⟨max B (B + C + 1), ?_⟩
  intro β hβ z hz
  have hβR := hsub hβ
  have haB := hB β hβ
  have hv : r * ‖(F 0).eval z‖ < 1 :=
    (mul_le_mul_of_nonneg_right hrR.le (norm_nonneg _)).trans_lt hz
  have hval : ‖(F β).eval (Φ β z)‖ ≤ C := by
    rw [hcomp z hz β hβR]
    refine (mobius_norm_bound_general β ((F 0).eval z) r hv
      (by simpa using hβ)).trans ?_
    dsimp [C]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have hzB : ‖Φ β z‖ ≤ B + C + 1 := by
    have H := norm_source_le_coefficients_eval n (by omega) (𝒡            n (F β)) (Φ β z)
    rw [monicFromCoefficients_toFn_of_degree (F β) n (hF β hβR).1 (hF β hβR).2] at H
    exact H.trans (add_le_add (add_le_add haB hval) le_rfl)
  exact norm_prod_le_iff.mpr ⟨haB.trans (le_max_left _ _), hzB.trans (le_max_right _ _)⟩
theorem source_velocity_uniform_bound (n : ℕ) (hn : 1 ≤ n)
    (F : ℂ → ℂ[X]) (R r : ℝ) (hrR : r < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hcoeff : ContinuousOn (fun β => 𝒡            n (F β)) (ball (0 : ℂ) R))
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z)) :
    ∃ B : ℝ, ∀ β ∈ closedBall (0 : ℂ) r, ∀ z, R * ‖(F 0).eval z‖ < 1 →
      ‖(deformationQuotient (F β)).eval (Φ β z)‖ ≤ B := by
  obtain ⟨D, hD⟩ := source_family_uniform_state_bound n hn F R r hrR Φ hF hcoeff hcomp
  have ha := analytic_targetQuotient_eval n (by omega) (X ^ 2)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : (Fin n → ℂ) × ℂ) D).exists_bound_of_continuousOn
    (ha.continuousOn.mono (subset_univ _))
  refine ⟨B, ?_⟩
  intro β hβ z hz
  have hβR := closedBall_subset_ball hrR hβ
  have H := hB (𝒡            n (F β), Φ β z) (by simpa using hD β hβ z hz)
  simpa only [pow_comp, X_comp, deformationQuotient,
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβR).1 (hF β hβR).2] using H
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology NNReal
namespace EHP
theorem analyticOnNhd_of_continuous_differentiable_off_countable
    (f : ℂ → ℂ) (U S : Set ℂ) (hU : IsOpen U) (hS : S.Countable)
    (hc : ContinuousOn f U) (hd : ∀ z ∈ U \ S, DifferentiableAt ℂ f z) :
    AnalyticOnNhd ℂ f U := by
  intro z hz
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz)
  exact (Ą                                                           
    (R := ⟨r, hr.le⟩) hS (hc.mono hsub)
    (fun w hw => hd w ⟨hsub (ball_subset_closedBall hw.1), hw.2⟩) hr).analyticAt
theorem analytic_polynomial_lift (P : ℂ[X]) (hn : 0 < P.natDegree)
    (f g : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hf : ContinuousOn f U)
    (hinj : InjOn f U) (hg : AnalyticOnNhd ℂ g U)
    (hcomp : ∀ z ∈ U, P.eval (f z) = g z) : AnalyticOnNhd ℂ f U := by
  let S : Set ℂ := {z | z ∈ U ∧ P.derivative.eval (f z) = 0}
  have hcrit : {w : ℂ | P.derivative.eval w = 0}.Finite := by
    simpa only [IsRoot] using
      finite_setOfPred_isRoot (derivative_ne_zero.mpr hn.ne' : P.derivative ≠ 0)
  have hS : S.Finite := hcrit.of_injOn (fun z hz => hz.2)
    (hinj.mono (fun z hz => hz.1))
  apply analyticOnNhd_of_continuous_differentiable_off_countable f U S hU hS.countable hf
  intro z hz
  have hne : P.derivative.eval (f z) ≠ 0 := fun H => hz.2 ⟨hz.1, H⟩
  have hp := P.hasStrictDerivAt (f z)
  let inv := hp.localInverse P.eval (P.derivative.eval (f z)) (f z) hne
  have hinv : DifferentiableAt ℂ inv (g z) := by
    rw [← hcomp z hz.1]
    exact (hp.to_localInverse hne).hasDerivAt.differentiableAt
  have hce : f =ᶠ[𝓝 z] fun w => inv (g w) := by
    have H := (hf.continuousAt (hU.mem_nhds hz.1)).tendsto.eventually
      (hp.eventually_left_inverse hne)
    filter_upwards [H, hU.mem_nhds hz.1] with w hw hwU
    rw [hcomp w hwU] at hw
    exact hw.symm
  exact (hinv.comp z (hg z hz.1).differentiableAt).congr_of_eventuallyEq hce
end EHP
end
section
open Polynomial Metric Set
namespace EHP
theorem exists_univalent_source_flow_on_ball (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) :
    ∃ Φ : ℂ → ℂ → ℂ,
      (∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z) ∧
      (∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
        HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β) ∧
      (∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
        (F β).eval (Φ β z) = mobius β ((F 0).eval z)) ∧
      (∀ β ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1}) ∧
      (∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1}) := by
  classical
  have hex (z : ℂ) : ∃ φ : ℂ → ℂ, R * ‖(F 0).eval z‖ < 1 →
      φ 0 = z ∧
      (∀ β ∈ ball (0 : ℂ) R, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) ∧
      (∀ β ∈ ball (0 : ℂ) R, (F β).eval (φ β) = mobius β ((F 0).eval z)) := by
    by_cases hz : R * ‖(F 0).eval z‖ < 1
    · obtain ⟨φ, hφ⟩ := mobius_source_trajectory_on_ball n hn F hF hder hcv R hR hR1 z hz
      exact ⟨φ, fun _ => hφ⟩
    · exact ⟨fun _ => z, fun H => (hz H).elim⟩
  choose φ hφ using hex
  let Φ : ℂ → ℂ → ℂ := fun β z => φ z β
  have hsub : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
  have hF' : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n :=
    fun β hβ => ⟨(hF β (hsub hβ)).1, (hF β (hsub hβ)).2.1⟩
  have hder' := fun j β hβ => hder j β (hsub hβ)
  have hinj (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
      InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1} := by
    intro z hz w hw heq
    have H := source_trajectories_eq_of_eq_at n hn F (φ z) (φ w) (ball (0 : ℂ) R)
      isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected hF' hder'
      (hφ z hz).2.1 (hφ w hw).2.1 β hβ heq
    simpa only [(hφ z hz).1, (hφ w hw).1] using H (mem_ball_self hR)
  refine ⟨Φ, fun z hz => (hφ z hz).1, fun z hz => (hφ z hz).2.1,
    fun z hz => (hφ z hz).2.2, ?_, hinj⟩
  intro β hβ
  obtain ⟨K, hK, _⟩ := source_family_bilipschitz n hn F R hR Φ hF' hder'
    (fun z hz => (hφ z hz).1) (fun z hz => (hφ z hz).2.1)
    (fun z hz => (hφ z hz).2.2) β hβ
  have hU : IsOpen {z : ℂ | R * ‖(F 0).eval z‖ < 1} :=
    isOpen_lt (continuous_const.mul ((F 0).continuous.norm)) continuous_const
  apply analytic_polynomial_lift (F β) (by rw [(hF' β hβ).2]; omega)
    (Φ β) (fun z => mobius β ((F 0).eval z)) _ hU hK.continuousOn (hinj β hβ)
    ?_ (fun z hz => (hφ z hz).2.2 β hβ)
  intro z hz
  change R * ‖(F 0).eval z‖ < 1 at hz
  have hpole : 1 - β * (F 0).eval z ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1 - R * ‖(F 0).eval z‖)
      (mobius_denominator_norm_lower_general β ((F 0).eval z) R
        (show ‖β‖ < R by simpa using hβ).le))
  exact (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (F 0) z (mem_univ _)).div
    (analyticAt_const.sub (analyticAt_const.mul
      (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (F 0) z (mem_univ _)))) hpole
end EHP
end
section
open Polynomial Metric Set
namespace EHP
theorem fiber_rootMultiplicity_eq (p : ℂ[X]) (hn : 0 < p.natDegree) (z v : ℂ)
    (hz : p.eval z = v) :
    (p - C v).rootMultiplicity z = p.derivative.rootMultiplicity z + 1 := by
  have hroot : (p - C v).IsRoot z := by simp only [IsRoot, eval_sub, eval_C, hz, sub_self]
  have hpos := (rootMultiplicity_pos (fiber_polynomial_ne_zero p hn v)).mpr hroot
  have H := derivative_rootMultiplicity_of_root hroot
  simp only [derivative_sub, derivative_C, sub_zero] at H
  omega
theorem mobius_source_fiber_roots (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (hinj : ∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) (v : ℂ) (hv : R * ‖v‖ < 1) :
    (F 0 - C v).roots.map (Φ β) = (F β - C (mobius β v)).roots := by
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hdeg₀ : 0 < (F 0).natDegree := by rw [(hF 0 h0).2]; omega
  have hdegβ : 0 < (F β).natDegree := by rw [(hF β hβ).2]; omega
  have hroot (z : ℂ) (hz : z ∈ (F 0 - C v).roots) : (F 0).eval z = v := by
    have H := (mem_roots (fiber_polynomial_ne_zero (F 0) hdeg₀ v)).mp hz
    simpa only [IsRoot, eval_sub, eval_C, sub_eq_zero] using H
  have hdom (z : ℂ) (hz : z ∈ (F 0 - C v).roots) : R * ‖(F 0).eval z‖ < 1 := by
    rw [hroot z hz]
    exact hv
  apply roots_map_of_multiplicity_bounds
  · rw [natDegree_sub_C, natDegree_sub_C, (hF 0 h0).2, (hF β hβ).2]
  · exact (hinj β hβ).mono (fun z hz => hdom z hz)
  · intro z hz
    have heval : (F β).eval (Φ β z) = mobius β v := by
      rw [hcomp z (hdom z hz) β hβ, hroot z hz]
    rw [fiber_rootMultiplicity_eq (F 0) hdeg₀ z v (hroot z hz),
      fiber_rootMultiplicity_eq (F β) hdegβ (Φ β z) (mobius β v) heval]
    have H := critical_multiplicity_along_source_trajectory n hn F (fun t => Φ t z)
      (ball (0 : ℂ) R) isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected h0
      hF hder (hΦ z (hdom z hz)) β hβ
    rw [hΦ0 z (hdom z hz)] at H
    omega
theorem image_fiber_of_roots_map (p q : ℂ[X]) (hp : 0 < p.natDegree)
    (hq : 0 < q.natDegree) (φ : ℂ → ℂ) (v w : ℂ)
    (hmap : (p - C v).roots.map φ = (q - C w).roots) :
    φ '' {z | p.eval z = v} = {z | q.eval z = w} := by
  ext y
  have hp' := fiber_polynomial_ne_zero p hp v
  have hq' := fiber_polynomial_ne_zero q hq w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzroot : z ∈ (p - C v).roots := (mem_roots hp').mpr (by simpa [IsRoot, sub_eq_zero] using hz)
    have hyroot : φ z ∈ (q - C w).roots := hmap ▸ 𝕪                    φ hzroot
    simpa only [mem_setOf_eq, IsRoot, eval_sub, eval_C, sub_eq_zero] using (mem_roots hq').mp hyroot
  · intro hy
    have hyroot : y ∈ (q - C w).roots := (mem_roots hq').mpr (by simpa [IsRoot, sub_eq_zero] using hy)
    rw [← hmap] at hyroot
    obtain ⟨z, hz, hzy⟩ := 𝓊.mp             hyroot
    refine ⟨z, ?_, hzy⟩
    simpa only [mem_setOf_eq, IsRoot, eval_sub, eval_C, sub_eq_zero] using (mem_roots hp').mp hz
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology NNReal
namespace EHP
theorem derivative_ne_zero_of_lower_lipschitz (f : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (K : ℝ) (z d : ℂ) (hz : z ∈ U) (hd : HasDerivAt f d z)
    (hlower : ∀ w ∈ U, ‖w - z‖ ≤ K * ‖f w - f z‖) : d ≠ 0 := by
  have H : 1 ≤ K * ‖d‖ := by
    apply ge_of_tendsto (hd.tendsto_slope.norm.const_mul K)
    filter_upwards [show U ∈ 𝓝[≠] z from nhdsWithin_le_nhds (hU.mem_nhds hz),
      self_mem_nhdsWithin] with w hw hwz
    have hpos : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz)
    rw [slope_def_field, norm_div, ← mul_div_assoc]
    apply (le_div_iff₀ hpos).mpr
    simpa only [one_mul] using hlower w hw
  intro hd0
  simp only [hd0, norm_zero, mul_zero] at H
  linarith
theorem source_family_derivative_ne_zero (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (hanalytic : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (β z : ℂ) (hβ : β ∈ ball (0 : ℂ) R) (hz : R * ‖(F 0).eval z‖ < 1) :
    deriv (Φ β) z ≠ 0 := by
  obtain ⟨K, _, hlow⟩ := source_family_bilipschitz n hn F R hR Φ hF hder hΦ0 hΦ hcomp β hβ
  apply derivative_ne_zero_of_lower_lipschitz (Φ β) {z | R * ‖(F 0).eval z‖ < 1}
    (isOpen_lt (continuous_const.mul ((F 0).continuous.norm)) continuous_const)
    K z (deriv (Φ β) z) hz (hanalytic β hβ z hz).differentiableAt.hasDerivAt
  exact fun w hw => hlow w z hw hz
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem source_jacobian_hasDerivAt (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (han : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (β z : ℂ) (hβ : β ∈ ball (0 : ℂ) R) (hz : R * ‖(F 0).eval z‖ < 1) :
    HasDerivAt (fun t => deriv (Φ t) z)
      ((deformationQuotient (F β)).derivative.eval (Φ β z) * deriv (Φ β) z) β := by
  let U := ball (0 : ℂ) R
  let V := {z | R * ‖(F 0).eval z‖ < 1}
  let g : ℂ → ℂ → ℂ := fun t w => (deformationQuotient (F t)).eval (Φ t w)
  have hU : IsOpen U := isOpen_ball
  have hV : IsOpen V := isOpen_lt (continuous_const.mul ((F 0).continuous.norm)) continuous_const
  have hg (t : ℂ) (ht : t ∈ U) : AnalyticOnNhd ℂ (g t) V := by
    exact (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (deformationQuotient (F t))).comp
      (han t ht) (mapsTo_univ _ _)
  have hcoeff : ContinuousOn (fun t => 𝒡            n (F t)) U := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro j
    exact (hder j t ht).continuousAt
  have hb (t : ℂ) (ht : t ∈ U) :
      ∃ s ∈ 𝓝 t, ∃ B : ℝ, ∀ u ∈ s, ∀ w ∈ V, ‖g u w‖ ≤ B := by
    obtain ⟨r, htr, hrR⟩ := exists_between (show ‖t‖ < R by simpa [U] using ht)
    obtain ⟨B, hB⟩ := source_velocity_uniform_bound n (by omega) F R r hrR Φ hF hcoeff hcomp
    refine ⟨ball (0 : ℂ) r, isOpen_ball.mem_nhds (by simpa using htr), B, ?_⟩
    exact fun u hu w hw => hB u (ball_subset_closedBall hu) w hw
  have H := parameter_derivative_of_spatial_derivative Φ g U V hU hV han hg
    (fun t ht w hw => hΦ w hw t ht) hb β z hβ hz
  have hgder := ((deformationQuotient (F β)).hasDerivAt (Φ β z)).comp z
    (han β hβ z hz).differentiableAt.hasDerivAt
  simpa only [show deriv (g β) z =
    (deformationQuotient (F β)).derivative.eval (Φ β z) * deriv (Φ β) z from hgder.deriv] using H
theorem source_jacobian_analyticOnNhd (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (han : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) :
    AnalyticOnNhd ℂ (fun t => deriv (Φ t) z) (ball (0 : ℂ) R) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro β hβ
  exact (source_jacobian_hasDerivAt n hn F R Φ hF hder hΦ hcomp han β z hβ hz
    ).differentiableAt.differentiableWithinAt
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem analytic_polynomial_lift_of_regular (P : ℂ[X]) (f g : ℂ → ℂ)
    (U : Set ℂ) (hU : IsOpen U) (hf : ContinuousOn f U)
    (hg : AnalyticOnNhd ℂ g U) (hcomp : ∀ z ∈ U, P.eval (f z) = g z)
    (hregular : ∀ z ∈ U, P.derivative.eval (f z) ≠ 0) : AnalyticOnNhd ℂ f U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro z hz
  have hp := P.hasStrictDerivAt (f z)
  let inv := hp.localInverse P.eval (P.derivative.eval (f z)) (f z) (hregular z hz)
  have hinv : DifferentiableAt ℂ inv (g z) := by
    rw [← hcomp z hz]
    exact (hp.to_localInverse (hregular z hz)).hasDerivAt.differentiableAt
  have he : f =ᶠ[𝓝 z] fun w => inv (g w) := by
    have H := (hf.continuousAt (hU.mem_nhds hz)).tendsto.eventually
      (hp.eventually_left_inverse (hregular z hz))
    filter_upwards [H, hU.mem_nhds hz] with w hw hwU
    rw [hcomp w hwU] at hw
    exact hw.symm
  exact ((hinv.comp z (hg z hz).differentiableAt).congr_of_eventuallyEq he).differentiableWithinAt
theorem exists_normalized_analytic_square_root (J : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hJ : AnalyticOnNhd ℂ J (ball (0 : ℂ) R))
    (hne : ∀ β ∈ ball (0 : ℂ) R, J β ≠ 0) (hJ0 : J 0 = 1) :
    ∃ H : ℂ → ℂ, H 0 = 1 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) R) ∧
      ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = J β ∧ H β ≠ 0 ∧ ‖H β‖ ^ 2 = ‖J β‖ := by
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hsc : IsSimplyConnected (ball (0 : ℂ) R) := by
    have : ContractibleSpace (ball (0 : ℂ) R) := contractibleSpace_ball hR
    change SimplyConnectedSpace (ball (0 : ℂ) R)
    exact inferInstance
  obtain ⟨g, hgc, hgp⟩ := ĉ                                 hsc isOpen_ball hJ.continuousOn
    (by rintro ⟨β, hβ, he⟩; exact hne β hβ he) (by norm_num : (2 : ℕ) ≠ 0)
  have hg0p : g 0 ^ 2 = 1 := by rw [hgp, hJ0]
  have hgn (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) : g β ≠ 0 := by
    intro he
    have H := hgp β
    simp only [he, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at H
    exact hne β hβ H.symm
  have hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) R) := by
    apply analytic_polynomial_lift_of_regular (X ^ 2) g J _ isOpen_ball hgc hJ
    · intro β _
      simpa only [eval_pow, eval_X] using hgp β
    · intro β hβ
      simpa using mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (hgn β hβ)
  refine ⟨fun β => g β / g 0, div_self (hgn 0 h0), hga.div_const (c := g 0), ?_⟩
  intro β hβ
  have hp : (g β / g 0) ^ 2 = J β := by rw [div_pow, hgp, hg0p, div_one]
  refine ⟨hp, div_ne_zero (hgn β hβ) (hgn 0 h0), ?_⟩
  rw [← norm_pow, hp]
theorem exists_source_jacobian_square_root (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (han : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) :
    ∃ H : ℂ → ℂ, H 0 = 1 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) R) ∧
      ∀ β ∈ ball (0 : ℂ) R,
        H β ^ 2 = deriv (Φ β) z ∧ H β ≠ 0 ∧ ‖H β‖ ^ 2 = ‖deriv (Φ β) z‖ := by
  apply exists_normalized_analytic_square_root (fun β => deriv (Φ β) z) R hR
    (source_jacobian_analyticOnNhd n hn F R Φ hF hder hΦ hcomp han z hz)
    (fun β hβ => source_family_derivative_ne_zero n hn F R hR Φ hF hder hΦ0 hΦ hcomp han β z hβ hz)
  have hV : IsOpen {w | R * ‖(F 0).eval w‖ < 1} :=
    isOpen_lt (continuous_const.mul ((F 0).continuous.norm)) continuous_const
  have he : Φ 0 =ᶠ[𝓝 z] fun w => w := by
    filter_upwards [hV.mem_nhds hz] with w hw
    exact hΦ0 w hw
  simpa only [deriv_id''] using he.deriv_eq
end EHP
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Real Topology BigOperators
namespace EHP
def circleFourierCoeff (f : ℂ → ℂ) (r : ℝ) (k : ℤ) : ℂ :=
  fourierCoeffOn (mul_pos (by norm_num : (0 : ℝ) < 2) 𝒽       )
    (fun θ => f (circleMap 0 r θ)) k
theorem circle_parseval (f : ℂ → ℂ) (r : ℝ)
    (hf : ContinuousOn f (sphere (0 : ℂ) |r|)) :
    HasSum (fun k : ℤ => ‖circleFourierCoeff f r k‖ ^ 2)
      (𝒢               (fun z => ‖f z‖ ^ 2) 0 r) := by
  have hc : Continuous (fun θ => f (circleMap 0 r θ)) :=
    hf.comp_continuous (continuous_circleMap 0 r) (circleMap_mem_sphere' 0 r)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hc.continuousOn
  have hlp : MemLp (fun θ => f (circleMap 0 r θ)) 2
      (volume.restrict (Ioc 0 (2 * Real.pi))) := by
    apply MemLp.of_bound hc.aestronglyMeasurable B
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact hB θ ⟨hθ.1.le, hθ.2⟩
  simpa only [circleFourierCoeff, 𝒢              , sub_zero]
    using hasSum_sq_fourierCoeffOn (mul_pos (by norm_num : (0 : ℝ) < 2) 𝒽       ) hlp
theorem fourier_two_pi_one (θ : ℝ) :
    fourier 1 (θ : AddCircle (2 * Real.pi)) = 𝒣        (θ * I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp
  <;> ring
theorem fourier_two_pi_nat (k : ℕ) (θ : ℝ) :
    fourier (k : ℤ) (θ : AddCircle (2 * Real.pi)) = 𝒣        (θ * I) ^ k := by
  induction k with
  | zero => simp [fourier_zero]
  | succ k hk =>
      rw [Nat.cast_add, 𝔤        , fourier_add, hk, fourier_two_pi_one, pow_succ]
theorem circleFourierCoeff_nonneg_formula (f : ℂ → ℂ) (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    circleFourierCoeff f r k = (r : ℂ) ^ k * 𝒢               (fun z => f z / z ^ k) 0 r := by
  have hphase (θ : ℝ) :
      fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi)) =
        (r : ℂ) ^ k / (circleMap 0 r θ) ^ k := by
    rw [fourier_neg, fourier_two_pi_nat, map_pow, ← Ĉ              ]
    simp only [map_mul, conj_ofReal, conj_I, circleMap, zero_add, smul_eq_mul]
    rw [mul_pow, mul_neg, 𝔳           , inv_pow]
    field_simp [hr]
  calc
    circleFourierCoeff f r k = 𝒢               (fun z => ((r : ℂ) ^ k / z ^ k) * f z) 0 r := by
      rw [circleFourierCoeff, fourierCoeffOn_eq_integral, 𝒢              ]
      simp only [sub_zero, one_div, smul_eq_mul]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      simpa only [fourier_coe_apply, sub_zero] using!
        congrArg (fun u : ℂ => u * f (circleMap 0 r θ)) (hphase θ)
    _ = (r : ℂ) ^ k * 𝒢               (fun z => f z / z ^ k) 0 r := by
      rw [← smul_eq_mul, ← 𝔋                       ]
      apply 𝓒                           
      intro z _
      simp only [smul_eq_mul]
      ring
theorem circle_cauchy_coefficient (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) :
    𝒢               (fun z => f z / z ^ k) 0 r =
      iteratedDeriv k f 0 / (k.factorial : ℂ) := by
  rw [Real.circleAverage_eq_circleIntegral hr.ne']
  have he : (∮ z in C(0, r), (z - 0)⁻¹ • (f z / z ^ k)) =
      ∮ z in C(0, r), (1 / (z - 0) ^ (k + 1)) • f z := by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    have hz0 : z ≠ 0 := ne_of_mem_sphere hz hr.ne'
    simp only [sub_zero, smul_eq_mul, pow_succ]
    field_simp
  rw [he, hf.differentiableOn.circleIntegral_one_div_sub_center_pow_smul hr k]
  simp only [smul_eq_mul]
  field_simp
theorem circleFourierCoeff_eq_taylor (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) :
    circleFourierCoeff f r k = (r : ℂ) ^ k * (iteratedDeriv k f 0 / (k.factorial : ℂ)) := by
  rw [circleFourierCoeff_nonneg_formula f r hr.ne', circle_cauchy_coefficient f r hr hf]
theorem circleFourierCoeff_negative_formula (f : ℂ → ℂ) (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    circleFourierCoeff f r (-(k : ℤ)) = ((r : ℂ) ^ k)⁻¹ * 𝒢               (fun z => z ^ k * f z) 0 r := by
  have hphase (θ : ℝ) :
      fourier (k : ℤ) (θ : AddCircle (2 * Real.pi)) =
        ((r : ℂ) ^ k)⁻¹ * (circleMap 0 r θ) ^ k := by
    rw [fourier_two_pi_nat]
    simp only [circleMap, zero_add, mul_pow]
    field_simp [hr]
  calc
    circleFourierCoeff f r (-(k : ℤ)) = 𝒢               (fun z => (((r : ℂ) ^ k)⁻¹ * z ^ k) * f z) 0 r := by
      rw [circleFourierCoeff, fourierCoeffOn_eq_integral, 𝒢              ]
      simp only [sub_zero, one_div, smul_eq_mul, neg_neg]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      simpa only [fourier_coe_apply, sub_zero] using!
        congrArg (fun u : ℂ => u * f (circleMap 0 r θ)) (hphase θ)
    _ = ((r : ℂ) ^ k)⁻¹ * 𝒢               (fun z => z ^ k * f z) 0 r := by
      rw [← smul_eq_mul, ← 𝔋                       ]
      apply 𝓒                           
      intro z _
      simp only [smul_eq_mul]
      ring
theorem circleFourierCoeff_negative_eq_zero (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) (hk : 0 < k) :
    circleFourierCoeff f r (-(k : ℤ)) = 0 := by
  rw [circleFourierCoeff_negative_formula f r hr.ne']
  have hpoly : AnalyticOnNhd ℂ (fun z => z ^ k * f z) (closedBall (0 : ℂ) r) :=
    (analyticOnNhd_id.pow k).mul hf
  have H : 𝒢               (fun z => z ^ k * f z) 0 r = 0 := by
    have H := circleAverage_of_differentiable_on_off_countable
      (f := fun z => z ^ k * f z) (c := (0 : ℂ)) (R := r)
      (s := (∅ : Set ℂ)) countable_empty
      (by simpa only [abs_of_pos hr] using hpoly.continuousOn)
      (by intro z hz; exact (hpoly z (ball_subset_closedBall (by simpa only [abs_of_pos hr] using hz.1))).differentiableAt)
    simpa only [zero_pow hk.ne', zero_mul] using H
  rw [H, mul_zero]
theorem analytic_circle_parseval (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) :
    HasSum (fun k : ℕ => ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k))
      (𝒢               (fun z => ‖f z‖ ^ 2) 0 r) := by
  have H := (circle_parseval f r (by
    rw [abs_of_pos hr]
    exact hf.continuousOn.mono sphere_subset_closedBall)).nat_add_neg_add_one
  apply H.congr
  intro S
  apply 𝔱             rfl
  intro k _
  dsimp only
  rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by norm_cast,
    circleFourierCoeff_negative_eq_zero f r hr hf (k + 1) (by omega),
    norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero,
    circleFourierCoeff_eq_taylor f r hr hf, norm_mul, norm_pow, 𝒱             , 𝒩            , abs_of_pos hr, mul_pow]
  rw [← pow_mul]
  ring
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology Real BigOperators
namespace EHP
theorem square_root_circle_parseval (J H : ℂ → ℂ) (R r : ℝ) (hr : 0 < r)
    (hrR : r < R) (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) R))
    (hpow : ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = J β) :
    HasSum (fun k : ℕ => ‖iteratedDeriv k H 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k))
      (𝒢               (fun β => ‖J β‖) 0 r) := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  have he : 𝒢               (fun β => ‖H β‖ ^ 2) 0 r = 𝒢               (fun β => ‖J β‖) 0 r := by
    apply 𝓒                           
    intro β hβ
    have hb : β ∈ ball (0 : ℂ) R :=
      hsub (sphere_subset_closedBall (by simpa only [abs_of_pos hr] using hβ))
    dsimp only
    rw [← norm_pow, hpow β hb]
  rw [← he]
  exact analytic_circle_parseval H r hr (hH.mono hsub)
theorem source_parameter_parseval (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (han : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) :
    ∃ H : ℂ → ℂ, H 0 = 1 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) R) ∧
      (∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = deriv (Φ β) z) ∧
      (∀ r : ℝ, 0 < r → r < R →
        HasSum (fun k : ℕ => ‖iteratedDeriv k H 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k))
          (𝒢               (fun β => ‖deriv (Φ β) z‖) 0 r)) ∧
      deriv H 0 = (deformationQuotient (F 0)).derivative.eval z / 2 := by
  obtain ⟨H, hH0, hHa, hH⟩ := exists_source_jacobian_square_root n hn F R hR Φ
    hF hder hΦ0 hΦ hcomp han z hz
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  refine ⟨H, hH0, hHa, fun β hβ => (hH β hβ).1,
    fun r hr hrR => square_root_circle_parseval (fun β => deriv (Φ β) z) H R r hr hrR hHa
      (fun β hβ => (hH β hβ).1), ?_⟩
  have hJ0 : deriv (Φ 0) z = 1 := by
    rw [← (hH 0 h0).1, hH0, one_pow]
  have hJ := source_jacobian_hasDerivAt n hn F R Φ hF hder hΦ hcomp han 0 z h0 hz
  rw [hΦ0 z hz, hJ0, mul_one] at hJ
  have hsq := (hHa 0 h0).differentiableAt.hasDerivAt.pow 2
  have he : (fun β => H β ^ 2) =ᶠ[𝓝 (0 : ℂ)] fun β => deriv (Φ β) z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with β hβ
    exact (hH β hβ).1
  have hsqJ := hsq.congr_of_eventuallyEq he.symm
  have hEq := hsqJ.unique hJ
  simp only [hH0, 𝕈          , one_pow, mul_one] at hEq
  exact (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr (by simpa only [mul_comm] using hEq)
end EHP
end
section
open Polynomial Filter Set
open scoped Topology
namespace EHP
theorem tendsto_real_eval_of_coeff_tendsto (P : ℕ → ℝ[X]) (p : ℝ[X]) (d : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (x : ℕ → ℝ) (a : ℝ) (hx : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun k => (P k).eval (x k)) atTop (𝓝 (p.eval a)) := by
  have he : ∀ k, (P k).eval (x k) =
      ∑ j ∈ 𝒳         (d + 1), (P k).coeff j * x k ^ j :=
    fun k => eval_eq_sum_range' ((hP k).trans_lt (𝓂             d)) _
  simp_rw [he, eval_eq_sum_range' (hp.trans_lt (𝓂             d))]
  exact tendsto_finsetSum _ fun j _ => (hc j).mul (hx.pow j)
theorem derivative_zero_of_colliding_real_roots (P : ℕ → ℝ[X]) (p : ℝ[X]) (d : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (x y : ℕ → ℝ) (a : ℝ)
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 a))
    (hzero : ∀ k, (P k).eval (x k) = 0 ∧ (P k).eval (y k) = 0)
    (hne : ∀ k, x k ≠ y k) : p.derivative.eval a = 0 := by
  have hex (k : ℕ) : ∃ c ∈ Ioo (min (x k) (y k)) (max (x k) (y k)),
      (P k).derivative.eval c = 0 := by
    have hlt : min (x k) (y k) < max (x k) (y k) := min_lt_max.mpr (hne k)
    have he : (P k).eval (min (x k) (y k)) = (P k).eval (max (x k) (y k)) := by
      rcases le_total (x k) (y k) with h | h
      · rw [min_eq_left h, max_eq_right h, (hzero k).1, (hzero k).2]
      · rw [min_eq_right h, max_eq_left h, (hzero k).1, (hzero k).2]
    exact exists_hasDerivAt_eq_zero hlt (P k).continuous.continuousOn he
      (fun c _ => (P k).hasDerivAt c)
  choose c hcint hczero using hex
  have hcconv : Tendsto c atTop (𝓝 a) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using hx.min hy) (by simpa using hx.max hy)
      (fun k => (hcint k).1.le) (fun k => (hcint k).2.le)
  have hdP (k : ℕ) : (P k).derivative.natDegree ≤ d :=
    (natDegree_derivative_le _).trans ((𝓾       _ _).trans (hP k))
  have hdp : p.derivative.natDegree ≤ d :=
    (natDegree_derivative_le _).trans ((𝓾       _ _).trans hp)
  have hcoeff (j : ℕ) : Tendsto (fun k => (P k).derivative.coeff j) atTop
      (𝓝 (p.derivative.coeff j)) := by
    simp only [coeff_derivative]
    exact (hc (j + 1)).mul tendsto_const_nhds
  have H := tendsto_real_eval_of_coeff_tendsto (fun k => (P k).derivative)
    p.derivative d hdP hdp hcoeff c a hcconv
  exact tendsto_nhds_unique H (by simpa only [hczero] using
    (tendsto_const_nhds (x := (0 : ℝ))))
end EHP
end
section
open Polynomial Filter Set Metric
open scoped Topology Classical
namespace EHP
theorem real_simple_root_sign_change (p : ℝ[X]) (r : ℝ)
    (hr : p.eval r = 0) (hd : p.derivative.eval r ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : ℝ, r - ε < a ∧ a < r ∧ r < b ∧ b < r + ε ∧ p.eval a * p.eval b < 0 := by
  obtain ⟨q, hq⟩ := (dvd_iff_isRoot (p := p) (a := r)).mpr hr
  have hqr : q.eval r ≠ 0 := by
    have he : p.derivative.eval r = q.eval r := by
      rw [hq]
      simp
    rwa [he] at hd
  have hcont : ContinuousAt (fun x : ℝ => q.eval x * q.eval r) r :=
    q.continuous.continuousAt.mul continuousAt_const
  have hnear : ∀ᶠ x in 𝓝 r, 0 < q.eval x * q.eval r :=
    hcont.eventually (Ioi_mem_nhds (by nlinarith [sq_pos_of_ne_zero hqr]))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let η := min δ ε / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hηδ : η < δ := by have := min_le_left δ ε; dsimp [η]; linarith
  have hηε : η < ε := by have := min_le_right δ ε; dsimp [η]; linarith
  have ha : 0 < q.eval (r - η) * q.eval r := hball (by
    rw [mem_ball, 𝔟        ]
    have he : r - η - r = -η := by ring
    simpa only [he, abs_neg, abs_of_pos hη] using hηδ)
  have hb : 0 < q.eval (r + η) * q.eval r := hball (by
    simpa only [mem_ball, 𝔟        , add_sub_cancel_left, abs_of_pos hη] using hηδ)
  have hab : 0 < q.eval (r - η) * q.eval (r + η) := by
    rcases lt_or_gt_of_ne hqr with hs | hs
    · have ha' : q.eval (r - η) < 0 := by nlinarith
      have hb' : q.eval (r + η) < 0 := by nlinarith
      exact mul_pos_of_neg_of_neg ha' hb'
    · have ha' : 0 < q.eval (r - η) := by nlinarith
      have hb' : 0 < q.eval (r + η) := by nlinarith
      exact mul_pos ha' hb'
  refine ⟨r - η, r + η, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have he : p.eval (r - η) * p.eval (r + η) =
      -(η ^ 2 * (q.eval (r - η) * q.eval (r + η))) := by
    rw [hq]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    ring
  rw [he]
  exact neg_neg_of_pos (mul_pos (sq_pos_of_pos hη) hab)
theorem eventually_exists_real_root_near
    (P : ℕ → ℝ[X]) (p : ℝ[X]) (d : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (r : ℝ) (hr : p.eval r = 0) (hd : p.derivative.eval r ≠ 0)
    (U : Set ℝ) (hU : U ∈ 𝓝 r) :
    ∀ᶠ k in atTop, (P k) ≠ 0 ∧ ∃ x ∈ U, (P k).eval x = 0 := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨a, b, ha, har, hrb, hb', hsign⟩ := real_simple_root_sign_change p r hr hd ε hε
  have hab : a ≤ b := le_of_lt (har.trans hrb)
  have hca := tendsto_real_eval_of_coeff_tendsto P p d hP hp hc (fun _ => a) a tendsto_const_nhds
  have hcb := tendsto_real_eval_of_coeff_tendsto P p d hP hp hc (fun _ => b) b tendsto_const_nhds
  have hneg : ∀ᶠ k in atTop, (P k).eval a * (P k).eval b < 0 :=
    (hca.mul hcb).eventually (Iio_mem_nhds hsign)
  filter_upwards [hneg] with k hk
  have hpk : P k ≠ 0 := by intro he; simp [he] at hk
  have hx : ∃ x ∈ Icc a b, (P k).eval x = 0 := by
    rcases mul_neg_iff.mp hk with ⟨hleft, hright⟩ | ⟨hleft, hright⟩
    · exact intermediate_value_Icc' hab (P k).continuous.continuousOn ⟨hright.le, hleft.le⟩
    · exact intermediate_value_Icc hab (P k).continuous.continuousOn ⟨hleft.le, hright.le⟩
  obtain ⟨x, hx, hz⟩ := hx
  refine ⟨hpk, x, hb ?_, hz⟩
  rw [mem_ball, 𝔟        , abs_lt]
  constructor <;> linarith [hx.1, hx.2]
theorem eventually_real_root_count_in_open_le
    (P : ℕ → ℝ[X]) (p : ℝ[X]) (d : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (S : Finset ℝ) (hs : ∀ r ∈ S, p.eval r = 0 ∧ p.derivative.eval r ≠ 0)
    (U : Set ℝ) (hU : IsOpen U) (hSU : (S : Set ℝ) ⊆ U) :
    ∀ᶠ k in atTop, S.card ≤ ((P k).roots.toFinset.filter (fun x => x ∈ U)).card := by
  classical
  rcases S.eq_empty_or_nonempty with he | ⟨r₀, hr₀⟩
  · simp only [he, ĝ               ]
    exact Eventually.of_forall (fun _ => 𝔪        _)
  obtain ⟨V, hV, hdis⟩ := (𝓱                S).t2_separation
  have H : ∀ᶠ k in atTop, ∀ r ∈ S, (P k) ≠ 0 ∧
      ∃ x ∈ V r ∩ U, (P k).eval x = 0 := by
    apply (eventually_all_finset S).mpr
    intro r hr
    apply eventually_exists_real_root_near P p d hP hp hc r (hs r hr).1 (hs r hr).2
    exact inter_mem ((hV r).2.mem_nhds (hV r).1) (hU.mem_nhds (hSU hr))
  filter_upwards [H] with k hk
  have hpk := (hk r₀ hr₀).1
  choose f hf hz using (fun r : S => (hk r r.property).2)
  let T := (P k).roots.toFinset.filter (fun x => x ∈ U)
  let g : S → T := fun r => ⟨f r, Ě.mpr               
    ⟨𝒭.mpr                  ((mem_roots hpk).mpr (hz r)), (hf r).2⟩⟩
  have hgi : 𝒿               g := by
    intro r s he
    apply Subtype.ext
    by_contra hne
    have hfs : f r = f s := congrArg Subtype.val he
    have hd := hdis r.property s.property hne
    exact 𝔁.mp              hd (hf r).1 (by rw [hfs]; exact (hf s).1)
  have Hcard := 𝔄                         g hgi
  simpa only [𝔮            ] using Hcard
end EHP
end
section
open Metric Set Filter
open scoped Topology
namespace EHP
theorem exists_regular_analytic_real_arc_in (f : ℂ → ℂ) (z : ℂ)
    (hf : AnalyticAt ℂ f z) (hd : deriv f z ≠ 0) (hz : (f z).im = 0)
    (V : Set ℂ) (hV : IsOpen V) (hzV : z ∈ V) :
    ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z ∈ U ∧
      {w : ℂ | w ∈ U ∧ (f w).im = 0} ⊆ A.trace ∧ A.trace ⊆ V ∧
      ∀ t ∈ Icc A.left A.right, f (A.map (t : ℂ)) = t := by
  let H := hf.hasStrictDerivAt.hasStrictFDerivAt_equiv hd
  let e := H.toOpenPartialHomeomorph f
  have he : (e : ℂ → ℂ) = f := rfl
  have hzs : z ∈ e.source := H.mem_toOpenPartialHomeomorph_source
  have hzt : f z ∈ e.target := H.image_mem_toOpenPartialHomeomorph_target
  have hga : AnalyticAt ℂ e.symm (f z) := hf.analyticAt_localInverse hd
  have hgd : deriv e.symm (f z) ≠ 0 := by
    have h : HasDerivAt e.symm (deriv f z)⁻¹ (f z) :=
      (hf.hasStrictDerivAt.to_localInverse hd).hasDerivAt
    rw [h.deriv]
    exact inv_ne_zero hd
  have hzback : e.symm (f z) = z := by simpa only [he] using e.left_inv hzs
  have hback : e.symm ⁻¹' V ∈ 𝓝 (f z) :=
    hga.continuousAt.preimage_mem_nhds (by rw [hzback]; exact hV.mem_nhds hzV)
  have hnhds : (e.target ∩ {w | AnalyticAt ℂ e.symm w} ∩
      {w | deriv e.symm w ≠ 0}) ∩ e.symm ⁻¹' V ∈ 𝓝 (f z) :=
    inter_mem (inter_mem (inter_mem (e.open_target.mem_nhds hzt) hga.eventually_analyticAt)
      (hga.deriv.continuousAt.eventually_ne hgd)) hback
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hnhds
  have hzreal : (((f z).re : ℝ) : ℂ) = f z := 𝔀        (by simp) (by simpa using hz.symm)
  let a := (f z).re - r
  let b := (f z).re + r
  have hinterval : 𝒠           '' Icc a b ⊆
      (e.target ∩ {w | AnalyticAt ℂ e.symm w} ∩ {w | deriv e.symm w ≠ 0}) ∩
        e.symm ⁻¹' V := by
    rintro w ⟨t, ht, rfl⟩
    apply hball
    change dist (t : ℂ) (f z) ≤ r
    rw [← hzreal]
    simp only [dist_eq_norm, ← 𝓳              , 𝒱             , 𝒩            ]
    apply abs_le.mpr
    constructor <;> linarith [ht.1, ht.2]
  let A : AnalyticArc := {
    map := e.symm
    left := a
    right := b
    injective := e.symm.injOn.mono (fun w hw => (hinterval hw).1.1.1)
    analytic := fun w hw => (hinterval hw).1.1.2
    derivative_ne_zero := fun w hw => (hinterval hw).1.2
  }
  have hN : e.source ∩ f ⁻¹' ball (f z) r ∈ 𝓝 z :=
    inter_mem (e.open_source.mem_nhds hzs)
      (hf.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr))
  obtain ⟨U, hUN, hU, hzU⟩ := _root_.mem_nhds_iff.mp hN
  refine ⟨A, U, hU, hzU, ?_, ?_, ?_⟩
  rotate_left
  · rintro w ⟨t, ht, rfl⟩
    exact (hinterval ⟨t, ht, rfl⟩).2
  · intro t ht
    exact e.right_inv (hinterval ⟨t, ht, rfl⟩).1.1.1
  intro w hw
  have hwN := hUN hw.1
  have hwreal : (((f w).re : ℝ) : ℂ) = f w := 𝔀        (by simp) (by simpa using hw.2.symm)
  have hdist : dist (f w) (f z) = |(f w).re - (f z).re| := by
    calc
      dist (f w) (f z) =
          dist (((f w).re : ℝ) : ℂ) (((f z).re : ℝ) : ℂ) :=
        congrArg₂ dist hwreal.symm hzreal.symm
      _ = _ := by simp [dist_eq_norm, ← 𝓳              ]
  have hwr : |(f w).re - (f z).re| < r := by
    simpa only [mem_preimage, mem_ball, hdist] using hwN.2
  refine ⟨(f w).re, ⟨?_, ?_⟩, ?_⟩
  · linarith [(abs_lt.mp hwr).1]
  · linarith [(abs_lt.mp hwr).2]
  · change e.symm (((f w).re : ℝ) : ℂ) = w
    rw [hwreal]
    simpa only [he] using e.left_inv hwN.1
theorem exists_regular_analytic_real_arc (f : ℂ → ℂ) (z : ℂ)
    (hf : AnalyticAt ℂ f z) (hd : deriv f z ≠ 0) (hz : (f z).im = 0) :
    ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z ∈ U ∧
      {w : ℂ | w ∈ U ∧ (f w).im = 0} ⊆ A.trace := by
  obtain ⟨A, U, hU, hzU, hcover, _, _⟩ :=
    exists_regular_analytic_real_arc_in f z hf hd hz univ isOpen_univ (mem_univ z)
  exact ⟨A, U, hU, hzU, hcover⟩
end EHP
end
section
open Polynomial Metric Set Filter Complex
open scoped Topology
namespace EHP
theorem exists_regular_inverse_circle_arc (p : ℂ[X]) (z : ℂ)
    (hz : z ∈ lemniscate p) (hd : p.derivative.eval z ≠ 0) :
    ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z ∈ U ∧
      U ∩ lemniscate p ⊆ A.trace := by
  have hpz : p.eval z ≠ 0 := by
    intro he
    have H : ‖p.eval z‖ = 1 := hz
    simp only [he, norm_zero, zero_ne_one] at H
  let f : ℂ → ℂ := fun w => I * log (p.eval w / p.eval z)
  have hslit : p.eval z / p.eval z ∈ slitPlane := by simp [hpz, slitPlane]
  have hfa : AnalyticAt ℂ f z :=
    analyticAt_const.mul (((AnalyticOnNhd.eval_polynomial p) z (mem_univ _)).div_const.clog hslit)
  have hfd : deriv f z ≠ 0 := by
    have H := (((p.hasDerivAt z).div_const (p.eval z)).clog hslit).const_mul I
    have he : deriv f z = I * (p.derivative.eval z / p.eval z) := by
      simpa only [div_self hpz, div_one] using H.deriv
    rw [he]
    exact mul_ne_zero I_ne_zero (div_ne_zero hd hpz)
  have hreal (w : ℂ) (hw : w ∈ lemniscate p) : (f w).im = 0 := by
    have hw1 : ‖p.eval w‖ = 1 := hw
    have hz1 : ‖p.eval z‖ = 1 := hz
    simp only [f, mul_im, I_re, I_im, zero_mul, one_mul, zero_add,
      log_re, norm_div, hw1, hz1, div_one, 𝕊        ]
  obtain ⟨A, U, hU, hzU, hsub⟩ := exists_regular_analytic_real_arc f z hfa hfd (hreal z hz)
  exact ⟨A, U, hU, hzU, fun w hw => hsub ⟨hw.1, hreal w hw.2⟩⟩
end EHP
end
section
open Polynomial Metric Set Filter Complex
open scoped Topology
namespace EHP
theorem exists_regular_circle_tangent_arc (p : ℂ[X]) (z : ℂ)
    (hz : z ∈ lemniscate p) (hd : p.derivative.eval z ≠ 0) :
    ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z ∈ U ∧
      U ∩ lemniscate p ⊆ A.trace ∧
      ∀ t ∈ Ioo A.left A.right,
        (I * (p.derivative.eval (A.map t) / p.eval (A.map t))) * deriv A.map t = 1 := by
  have hpz : p.eval z ≠ 0 := by
    intro he
    have H : ‖p.eval z‖ = 1 := hz
    simp only [he, norm_zero, zero_ne_one] at H
  let f : ℂ → ℂ := fun w => I * log (p.eval w / p.eval z)
  let V := (fun w => p.eval w / p.eval z) ⁻¹' slitPlane
  have hV : IsOpen V := isOpen_slitPlane.preimage (p.continuous.div_const _)
  have hzV : z ∈ V := by simp [V, hpz, slitPlane]
  have hdf (w : ℂ) (hw : w ∈ V) :
      HasDerivAt f (I * (p.derivative.eval w / p.eval w)) w := by
    have hpw : p.eval w ≠ 0 := by
      have H := slitPlane_ne_zero hw
      exact fun he => H (by simp [he])
    have H := (((p.hasDerivAt w).div_const (p.eval z)).clog hw).const_mul I
    convert H using 1
    all_goals try with_reducible_and_instances rfl
    field_simp [hpw, hpz]
  have hfa : AnalyticAt ℂ f z := analyticAt_const.mul
    (((AnalyticOnNhd.eval_polynomial p) z (mem_univ _)).div_const.clog hzV)
  have hfd : deriv f z ≠ 0 := by
    rw [(hdf z hzV).deriv]
    exact mul_ne_zero I_ne_zero (div_ne_zero hd hpz)
  have hreal (w : ℂ) (hw : w ∈ lemniscate p) : (f w).im = 0 := by
    have hw1 : ‖p.eval w‖ = 1 := hw
    have hz1 : ‖p.eval z‖ = 1 := hz
    simp only [f, mul_im, I_re, I_im, zero_mul, one_mul, zero_add,
      log_re, norm_div, hw1, hz1, div_one, 𝕊        ]
  obtain ⟨A, U, hU, hzU, hcover, hAV, hidentity⟩ :=
    exists_regular_analytic_real_arc_in f z hfa hfd (hreal z hz) V hV hzV
  refine ⟨A, U, hU, hzU, fun w hw => hcover ⟨hw.1, hreal w hw.2⟩, ?_⟩
  intro t ht
  have htcc : t ∈ Icc A.left A.right := ⟨ht.1.le, ht.2.le⟩
  have hAt : A.map (t : ℂ) ∈ V := hAV ⟨t, htcc, rfl⟩
  have H := ((hdf _ hAt).comp (t : ℂ)
    (A.analytic (t : ℂ) ⟨t, htcc, rfl⟩).hasStrictDerivAt.hasDerivAt).comp_ofReal
  have heq : (fun s : ℝ => f (A.map (s : ℂ))) =ᶠ[𝓝 t] (fun s : ℝ => (s : ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hidentity s ⟨hs.1.le, hs.2.le⟩
  have H' := H.congr_of_eventuallyEq heq.symm
  exact H'.unique 𝒼.hasDerivAt             
end EHP
end
section
open Polynomial MeasureTheory Set Metric Filter Complex
open scoped Topology ENNReal
namespace EHP
theorem AnalyticArc.projection_tangent_values_null (A : AnalyticArc) (θ : ℝ)
    (a : ℂ → ℂ)
    (ha : ∀ t ∈ Ioo A.left A.right, a (A.map t) * deriv A.map t = 1) :
    volume (normalProjection θ '' {z | z ∈ A.trace ∧
      (a z * exp ((θ : ℂ) * I)).im = 0}) = 0 := by
  let T := {t : ℝ | t ∈ Ioo A.left A.right ∧ normalProjection θ (deriv A.map t) = 0}
  let g : ℝ → ℝ := fun t => normalProjection θ (A.map t)
  have hnull : volume (g '' T) = 0 := by
    apply image_derivative_zero_null g T
    intro t ht
    have htcc : t ∈ Icc A.left A.right := ⟨ht.1.1.le, ht.1.2.le⟩
    have H := hasStrictDerivAt_im_comp_ofReal
      ((A.analytic (t : ℂ) ⟨t, htcc, rfl⟩).hasStrictDerivAt.const_mul
        (exp (-(θ : ℂ) * I)))
    change HasStrictDerivAt g (normalProjection θ (deriv A.map t)) t at H
    simpa only [ht.2] using H.hasDerivAt
  let E : Set ℝ := {g A.left, g A.right}
  have hE : volume E = 0 := (𝕎         E).countable.measure_zero volume
  apply measure_mono_null (t := E ∪ g '' T) ?_
    (measure_union_null hE hnull)
  rintro h ⟨z, ⟨hz, htan⟩, rfl⟩
  obtain ⟨t, ht, rfl⟩ := hz
  by_cases hl : t = A.left
  · exact Or.inl (by simp [E, g, hl, AnalyticArc.param])
  by_cases hr : t = A.right
  · exact Or.inl (by simp [E, g, hr, AnalyticArc.param])
  have hti : t ∈ Ioo A.left A.right := ⟨lt_of_le_of_ne ht.1 (Ne.symm hl),
    lt_of_le_of_ne ht.2 hr⟩
  exact Or.inr ⟨t, ⟨hti, normalProjection_zero_of_log_tangency θ _ _ (ha t hti) htan⟩, rfl⟩
theorem circle_tangent_offsets_null (p : ℂ[X]) (hn : 0 < p.natDegree) (θ : ℝ) :
    volume (normalProjection θ '' {z | z ∈ lemniscate p ∧
      (I * (p.derivative.eval z / p.eval z) * exp ((θ : ℂ) * I)).im = 0}) = 0 := by
  classical
  let C := p.eval ⁻¹' criticalValues p
  let G := lemniscate p \ C
  let a : ℂ → ℂ := fun z => I * (p.derivative.eval z / p.eval z)
  have hC : C.Finite := critical_fibers_finite p hn
  have hnullC : volume (normalProjection θ '' C) = 0 :=
    (hC.image _).countable.measure_zero volume
  rcases G.eq_empty_or_nonempty with he | hne
  · apply measure_mono_null (t := normalProjection θ '' C) ?_ hnullC
    rintro h ⟨z, hz, rfl⟩
    refine ⟨z, ?_, rfl⟩
    by_contra hnot
    have H : z ∈ G := ⟨hz.1, hnot⟩
    simp only [he, mem_empty_iff_false] at H
  let : Nonempty G := hne.to_subtype
  have hloc (z : G) : ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z.1 ∈ U ∧
      U ∩ lemniscate p ⊆ A.trace ∧
      ∀ t ∈ Ioo A.left A.right, a (A.map t) * deriv A.map t = 1 := by
    apply exists_regular_circle_tangent_arc p z.1 z.2.1
    intro hz
    exact z.2.2 ⟨z.1, hz, rfl⟩
  choose A U hU hzU hcover htan using hloc
  have hGcover : G ⊆ ⋃ z : G, U z := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
  obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof G).indexed_countable_subcover
    U hU hGcover
  let S : ℕ → Set ℝ := fun j => normalProjection θ ''
    {z | z ∈ (A (v j)).trace ∧ (a z * exp ((θ : ℂ) * I)).im = 0}
  have hSj (j : ℕ) : volume (S j) = 0 :=
    (A (v j)).projection_tangent_values_null θ a (htan (v j))
  have hnull : volume (⋃ j, S j) = 0 := measure_iUnion_null hSj
  apply measure_mono_null (t := normalProjection θ '' C ∪ ⋃ j, S j) ?_
    (measure_union_null hnullC hnull)
  rintro h ⟨z, hz, rfl⟩
  by_cases hzC : z ∈ C
  · exact Or.inl ⟨z, hzC, rfl⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hv (show z ∈ G from ⟨hz.1, hzC⟩))
  exact Or.inr (mem_iUnion.mpr ⟨j, ⟨z, ⟨hcover (v j) ⟨hj, hz.1⟩, hz.2⟩, rfl⟩⟩)
theorem ae_circleSlice_simple_real_roots (p : ℂ[X]) (hn : 0 < p.natDegree) (θ : ℝ) :
    ∀ᵐ h : ℝ, ∀ x : ℝ,
      (circleSlice p (exp ((θ : ℂ) * I)) h).eval x = 0 →
      (circleSlice p (exp ((θ : ℂ) * I)) h).derivative.eval x ≠ 0 := by
  filter_upwards [compl_mem_ae_iff.mpr (circle_tangent_offsets_null p hn θ)] with h hh
  intro x hx hd
  let z := exp ((θ : ℂ) * I) * ((x : ℂ) + (h : ℂ) * I)
  have hz : z ∈ lemniscate p := by
    rw [circleSlice_eval] at hx
    change ‖p.eval z‖ = 1
    have H := norm_nonneg (p.eval z)
    change ‖p.eval z‖ ^ 2 - 1 = 0 at hx
    nlinarith
  exact hh ⟨z, ⟨hz, circleSlice_tangency_log p _ h x hz hd⟩,
    normalProjection_rotated_line θ h x⟩
end EHP
end
section
open Polynomial Filter Set Metric
open scoped Topology
namespace EHP
theorem eventually_real_root_count_le (P : ℕ → ℝ[X]) (p : ℝ[X]) (d : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d) (hp0 : p ≠ 0)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ k x, (P k).eval x = 0 → |x| ≤ B)
    (hsimple : ∀ x, p.eval x = 0 → p.derivative.eval x ≠ 0) :
    ∀ᶠ k in atTop, (P k).roots.toFinset.card ≤ p.roots.toFinset.card := by
  classical
  by_contra hnot
  have hfreq : ∃ᶠ k in atTop, p.roots.toFinset.card < (P k).roots.toFinset.card := by
    simpa only [Filter.Frequently, not_lt] using hnot
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hfreq
  let m := p.roots.toFinset.card + 1
  have hex (k : ℕ) : ∃ f : Fin m ↪ ℝ, Set.range f ⊆ (P (φ k)).roots.toFinset := by
    apply Function.Embedding.exists_of_card_le_finset
    simp only [𝔭            ]
    exact hbad k
  choose f hf using hex
  have hzero (k : ℕ) (i : Fin m) : (P (φ k)).eval (f k i) = 0 :=
    isRoot_of_mem_roots (𝒭.mp                  (hf k ⟨i, rfl⟩))
  have hmem (k : ℕ) : (fun i : Fin m => f k i) ∈ closedBall 0 B := by
    rw [mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro i
    simpa only [𝒩            ] using hbound (φ k) (f k i) (hzero k i)
  obtain ⟨v, hv, ψ, hψ, hlim⟩ :=
    (isCompact_closedBall (0 : Fin m → ℝ) B).tendsto_subseq hmem
  have hlimi (i : Fin m) : Tendsto (fun k => f (ψ k) i) atTop (𝓝 (v i)) :=
    (continuous_apply i).tendsto v |>.comp hlim
  have hcoeff (j : ℕ) : Tendsto (fun k => (P (φ (ψ k))).coeff j) atTop
      (𝓝 (p.coeff j)) := (hc j).comp (hφ.comp hψ).tendsto_atTop
  have hvroot (i : Fin m) : p.eval (v i) = 0 := by
    have H := tendsto_real_eval_of_coeff_tendsto (fun k => P (φ (ψ k))) p d
      (fun k => hP _) hp hcoeff (fun k => f (ψ k) i) (v i) (hlimi i)
    exact tendsto_nhds_unique H (by simpa only [hzero] using
      (tendsto_const_nhds (x := (0 : ℝ))))
  have hinj : 𝒿               v := by
    intro i j hij
    by_contra hne
    have hcoll := derivative_zero_of_colliding_real_roots
      (fun k => P (φ (ψ k))) p d (fun k => hP _) hp hcoeff
      (fun k => f (ψ k) i) (fun k => f (ψ k) j) (v i)
      (hlimi i) (by simpa only [hij] using hlimi j)
      (fun k => ⟨hzero (ψ k) i, hzero (ψ k) j⟩)
      (fun k he => hne ((f (ψ k)).injective he))
    exact hsimple (v i) (hvroot i) hcoll
  let g : Fin m → {x // x ∈ p.roots.toFinset} :=
    fun i => ⟨v i, 𝒭.mpr                  ((mem_roots hp0).mpr (hvroot i))⟩
  have hgi : 𝒿               g := by
    intro i j he
    exact hinj (congrArg Subtype.val he)
  have hcard := 𝔄                         g hgi
  simp only [𝔭            , 𝔮            ] at hcard
  dsimp [m] at hcard
  omega
end EHP
end
section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem coeff_comp_eq_sum_of_degree_le (p q : ℂ[X]) (d j : ℕ) (hp : p.natDegree ≤ d) :
    (p.comp q).coeff j = ∑ i ∈ 𝒳         (d + 1), p.coeff i * (q ^ i).coeff j := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (hp.trans_lt (𝓂             d))]
  simp only [sum_comp, mul_comp, C_comp, pow_comp, X_comp, finsetSum_coeff, coeff_C_mul]
theorem tendsto_coeff_comp_fixed (P : ℕ → ℂ[X]) (p q : ℂ[X]) (d : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) (j : ℕ) :
    Tendsto (fun k => ((P k).comp q).coeff j) atTop (𝓝 ((p.comp q).coeff j)) := by
  simp_rw [coeff_comp_eq_sum_of_degree_le _ q d j (hP _),
    coeff_comp_eq_sum_of_degree_le p q d j hp]
  exact tendsto_finsetSum _ (fun i _ => (hc i).mul tendsto_const_nhds)
theorem tendsto_circleSlice_coeff (P : ℕ → ℂ[X]) (p : ℂ[X]) (d : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (u : ℂ) (h : ℝ) (j : ℕ) :
    Tendsto (fun k => (circleSlice (P k) u h).coeff j) atTop
      (𝓝 ((circleSlice p u h).coeff j)) := by
  let q := C u * X + C (u * (h : ℂ) * 𝒞     )
  have hr (i : ℕ) := ċ.tendsto                    ((p.comp q).coeff i) |>.comp
    (tendsto_coeff_comp_fixed P p q d hP hp hc i)
  have hi (i : ℕ) := 𝓥.tendsto                  ((p.comp q).coeff i) |>.comp
    (tendsto_coeff_comp_fixed P p q d hP hp hc i)
  simp only [circleSlice, pow_two, coeff_sub, coeff_add, coeff_mul,
    realPart_coeff, imaginaryPart_coeff]
  apply Filter.Tendsto.sub _ tendsto_const_nhds
  apply Filter.Tendsto.add
  · exact tendsto_finsetSum _ (fun k _ => (hr k.1).mul (hr k.2))
  · exact tendsto_finsetSum _ (fun k _ => (hi k.1).mul (hi k.2))
end EHP
end
section
open Polynomial MeasureTheory Set Filter Complex
open scoped Topology ENNReal
namespace EHP
theorem circleSlice_ne_zero (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (u : ℂ) (hu : ‖u‖ = 1) (h : ℝ) : circleSlice p u h ≠ 0 := by
  have H := (circleSlice_degree_and_top_coeff p hp hn u hu h).2
  intro he
  simp only [he, coeff_zero, zero_ne_one] at H
theorem circle_intersection_count_eq_card (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (θ h : ℝ) :
    curveIntersectionCount (lemniscate p) θ h =
      ((circleSlice p (exp ((θ : ℂ) * I)) h).roots.toFinset.card : ℝ≥0∞) := by
  classical
  let u := exp ((θ : ℂ) * I)
  let g : ℝ → ℂ := fun x => u * ((x : ℂ) + (h : ℂ) * I)
  let T := ((circleSlice p u h).roots.toFinset : Set ℝ)
  have hq0 := circleSlice_ne_zero p hp hn u (norm_exp_ofReal_mul_I θ) h
  have hmem (x : ℝ) : x ∈ T ↔ ‖p.eval (g x)‖ = 1 := by
    simp only [T, 𝔿          , 𝒭                 , mem_roots hq0, IsRoot, circleSlice_eval]
    have H := norm_nonneg (p.eval (g x))
    change ‖p.eval (g x)‖ ^ 2 - 1 = 0 ↔ ‖p.eval (g x)‖ = 1
    constructor <;> intro he <;> nlinarith
  have hgi : 𝒿               g := by
    intro x y hxy
    exact ofReal_injective (add_right_cancel (mul_left_cancel₀ (exp_ne_zero _) hxy))
  have heq : {z | z ∈ lemniscate p ∧ normalProjection θ z = h} = g '' T := by
    ext z
    constructor
    · rintro ⟨hz, hproj⟩
      obtain ⟨x, hx⟩ := exists_rotated_line_parameter θ h z hproj
      refine ⟨x, (hmem x).mpr ?_, hx⟩
      change ‖p.eval (u * ((x : ℂ) + (h : ℂ) * I))‖ = 1
      simpa only [u, hx, lemniscate, 𝓉             ] using hz
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(hmem x).mp hx, normalProjection_rotated_line θ h x⟩
  unfold curveIntersectionCount
  rw [heq, hgi.encard_image]
  rw [← (𝓱                _).cast_ncard_eq]
  simp [𝔫                , u]
theorem ae_eventually_circle_intersection_count_le
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) (θ : ℝ) :
    ∀ᵐ h : ℝ, ∀ᶠ k in atTop,
      curveIntersectionCount (lemniscate (P k)) θ h ≤
        curveIntersectionCount (lemniscate p) θ h := by
  obtain ⟨B, hB, hbound⟩ := exists_uniform_lemniscate_bound P p p.natDegree hn hP hd hc
  let u := exp ((θ : ℂ) * I)
  have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I θ
  have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hn
  filter_upwards [ae_circleSlice_simple_real_roots p hn θ] with h hsimple
  have hdeg (k : ℕ) : (circleSlice (P k) u h).natDegree ≤ 2 * p.natDegree := by
    simpa only [hd k] using (circleSlice_degree_and_top_coeff (P k) (hP k) (hnP k) u hu h).1
  have hrootbound (k : ℕ) (x : ℝ) (hx : (circleSlice (P k) u h).eval x = 0) : |x| ≤ B := by
    let z := u * ((x : ℂ) + (h : ℂ) * I)
    have hz : z ∈ lemniscate (P k) := by
      rw [circleSlice_eval] at hx
      change ‖(P k).eval z‖ = 1
      have H := norm_nonneg ((P k).eval z)
      change ‖(P k).eval z‖ ^ 2 - 1 = 0 at hx
      nlinarith
    have hnorm : ‖z‖ = ‖(x : ℂ) + (h : ℂ) * I‖ := by simp only [z, norm_mul, hu, one_mul]
    have H := abs_re_le_norm ((x : ℂ) + (h : ℂ) * I)
    have H' : |x| ≤ ‖z‖ := by simpa [hnorm] using H
    exact H'.trans (hbound k z hz)
  have H := eventually_real_root_count_le (fun k => circleSlice (P k) u h)
    (circleSlice p u h) (2 * p.natDegree) hdeg
    (circleSlice_degree_and_top_coeff p hp hn u hu h).1 (circleSlice_ne_zero p hp hn u hu h)
    (fun j => tendsto_circleSlice_coeff P p p.natDegree (fun k => (hd k).le) le_rfl hc u h j)
    B hB.le hrootbound hsimple
  filter_upwards [H] with k hk
  rw [circle_intersection_count_eq_card (P k) (hP k) (hnP k),
    circle_intersection_count_eq_card p hp hn]
  exact_mod_cast hk
end EHP
end
section
open Polynomial MeasureTheory Set
open scoped ENNReal
namespace EHP
theorem crofton_polynomial_circle_subset (p : ℂ[X]) (hn : 0 < p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hcircle : S ⊆ lemniscate p) :
    (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount S θ h) = 2 * μH[1] S := by
  classical
  let C := p.eval ⁻¹' criticalValues p
  let G := S \ C
  have hC : C.Finite := critical_fibers_finite p hn
  have hG : MeasurableSet G := hS.diff hC.measurableSet
  have hgood : (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount G θ h) = 2 * μH[1] G := by
    rcases G.eq_empty_or_nonempty with he | hne
    · simp [he, curveIntersectionCount]
    let : Nonempty G := hne.to_subtype
    have hloc (z : G) : ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z.1 ∈ U ∧
        U ∩ lemniscate p ⊆ A.trace := by
      apply exists_regular_inverse_circle_arc p z.1 (hcircle z.2.1)
      intro hz
      exact z.2.2 ⟨z.1, hz, rfl⟩
    choose A U hU hzU hsub using hloc
    have hcover : G ⊆ ⋃ z : G, U z := by
      intro z hz
      exact mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
    obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof G).indexed_countable_subcover U hU hcover
    apply crofton_of_countable_analytic_cover G hG (fun i => A (v i))
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hv hz)
    exact mem_iUnion.mpr ⟨i, hsub (v i) ⟨hi, hcircle hz.1⟩⟩
  have hD : (S ∩ C).Countable := (hC.inter_of_right S).countable
  have heq : G ∪ (S ∩ C) = S := by
    ext z
    simp only [G, mem_union, mem_sdiff, mem_inter_iff]
    tauto
  simpa only [heq] using crofton_union_countable G (S ∩ C) hD hgood
theorem crofton_lemniscate (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (lemniscate p) θ h) = 2 * length p := by
  exact crofton_polynomial_circle_subset p hn (lemniscate p)
    (isClosed_lemniscate p).measurableSet (Subset.refl _)
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem projection_count_ae_union_countable (S D : Set ℂ) (hD : D.Countable) (θ : ℝ) :
    curveIntersectionCount (S ∪ D) θ =ᵐ[volume] curveIntersectionCount S θ := by
  have hnull : volume (normalProjection θ '' D) = 0 :=
    (hD.image _).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with h hh
  unfold curveIntersectionCount
  congr 2
  ext z
  constructor
  · rintro ⟨hz | hz, heq⟩
    · exact ⟨hz, heq⟩
    · exact (hh ⟨z, hz, heq⟩).elim
  · rintro ⟨hz, heq⟩
    exact ⟨Or.inl hz, heq⟩
theorem projection_count_measurable_of_analytic_cover
    (S : Set ℂ) (hS : MeasurableSet S) (A : ℕ → AnalyticArc)
    (hcover : S ⊆ ⋃ i, (A i).trace) (θ : ℝ) :
    AEMeasurable (curveIntersectionCount S θ) volume := by
  let T : ℕ → Set ℂ := fun i => S ∩ disjointed (fun j => (A j).trace) i
  have hTm (i : ℕ) : MeasurableSet (T i) :=
    hS.inter (MeasurableSet.disjointed (fun j => (A j).isCompact_trace.measurableSet) i)
  have hdis : Pairwise (fun i j => Disjoint (T i) (T j)) :=
    pairwise_disjoint_mono (disjoint_disjointed (fun j => (A j).trace))
      (fun _ => 𝒥                  )
  have heq : (⋃ i, T i) = S := by
    rw [← 𝓢            , iUnion_disjointed, 𝒬                             hcover]
  have hsub (i : ℕ) : T i ⊆ (A i).trace :=
    𝒥.trans                   (disjointed_subset _ i)
  have heqf : curveIntersectionCount S θ =
      (fun h => ∑' i, curveIntersectionCount (T i) θ h) := by
    funext h
    rw [← heq, curveIntersectionCount_iUnion T hdis]
  rw [heqf]
  exact AEMeasurable.tsum (fun i => ((A i).crofton_subset (T i) (hTm i) (hsub i)).1 θ)
end EHP
end
section
open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal
namespace EHP
theorem circle_projection_measurability (p : ℂ[X]) (hn : 0 < p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hcircle : S ⊆ lemniscate p) :
    (∀ θ : ℝ, AEMeasurable (curveIntersectionCount S θ) volume) ∧
      Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount S θ h) := by
  classical
  let C := p.eval ⁻¹' criticalValues p
  let G := S \ C
  have hC : C.Finite := critical_fibers_finite p hn
  have hG : MeasurableSet G := hS.diff hC.measurableSet
  have hgood : (∀ θ : ℝ, AEMeasurable (curveIntersectionCount G θ) volume) ∧
      Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount G θ h) := by
    rcases G.eq_empty_or_nonempty with he | hne
    · have hc : curveIntersectionCount G = (fun (_θ _h : ℝ) => (0 : ℝ≥0∞)) := by
        funext θ h
        simp [he, curveIntersectionCount]
      rw [hc]
      simp only [lintegral_zero]
      exact ⟨fun _ => aemeasurable_const, measurable_const⟩
    let : Nonempty G := hne.to_subtype
    have hloc (z : G) : ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z.1 ∈ U ∧
        U ∩ lemniscate p ⊆ A.trace := by
      apply exists_regular_inverse_circle_arc p z.1 (hcircle z.2.1)
      intro hz
      exact z.2.2 ⟨z.1, hz, rfl⟩
    choose A U hU hzU hsub using hloc
    have hcover : G ⊆ ⋃ z : G, U z := by
      intro z hz
      exact mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
    obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof G).indexed_countable_subcover
      U hU hcover
    have hcover' : G ⊆ ⋃ j, (A (v j)).trace := by
      intro z hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hv hz)
      exact mem_iUnion.mpr ⟨j, hsub (v j) ⟨hj, hcircle hz.1⟩⟩
    exact ⟨projection_count_measurable_of_analytic_cover G hG _ hcover',
      (projection_properties_of_countable_analytic_cover G hG _ hcover').1⟩
  have hD : (S ∩ C).Countable := (hC.inter_of_right S).countable
  have heq : G ∪ (S ∩ C) = S := by
    ext z
    simp only [G, mem_union, Set.mem_sdiff, mem_inter_iff]
    tauto
  have hae (θ : ℝ) : curveIntersectionCount S θ =ᵐ[volume] curveIntersectionCount G θ := by
    simpa only [heq] using projection_count_ae_union_countable G (S ∩ C) hD θ
  have hproj (θ : ℝ) : (∫⁻ h : ℝ, curveIntersectionCount S θ h) =
      ∫⁻ h : ℝ, curveIntersectionCount G θ h := lintegral_congr_ae (hae θ)
  exact ⟨fun θ => (hgood.1 θ).congr (hae θ).symm,
    by simpa only [funext hproj] using hgood.2⟩
end EHP
end
section
open Polynomial MeasureTheory Set Metric
open scoped ENNReal NNReal
namespace EHP
theorem curveIntersectionCount_eq_zero_of_projection (S : Set ℂ) (θ h : ℝ)
    (hh : ∀ z ∈ S, normalProjection θ z ≠ h) :
    curveIntersectionCount S θ h = 0 := by
  have he : {z : ℂ | z ∈ S ∧ normalProjection θ z = h} = ∅ := by
    ext z
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    exact hh z
  simp only [curveIntersectionCount, he, Set.encard_empty, ENat.toENNReal_zero]
theorem projection_count_support_closedBall (S : Set ℂ) (a : ℂ) (r θ : ℝ)
    (hS : S ⊆ closedBall a r) :
    𝓻             (curveIntersectionCount S θ) ⊆
      Icc (normalProjection θ a - r) (normalProjection θ a + r) := by
  intro h hh
  by_contra hnot
  apply hh
  apply curveIntersectionCount_eq_zero_of_projection
  intro z hz he
  have hb : ‖z - a‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hS hz
  have hp := (abs_normalProjection_le θ (z - a)).trans hb
  rw [normalProjection_sub, he] at hp
  exact hnot (by have := abs_le.mp hp; constructor <;> linarith)
theorem lemniscate_length_in_closedBall (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (a : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    μH[1] (lemniscate p ∩ closedBall a r) ≤ 𝒜           (2 * Real.pi * p.natDegree * r) := by
  let S := lemniscate p ∩ closedBall a r
  have hS : MeasurableSet S := (isClosed_lemniscate p).measurableSet.inter
    isClosed_closedBall.measurableSet
  have hinner (θ : ℝ) : (∫⁻ h : ℝ, curveIntersectionCount S θ h) ≤
      (2 * p.natDegree : ℝ≥0∞) * 𝒜           (2 * r) := by
    have hsupport := projection_count_support_closedBall S a r θ inter_subset_right
    rw [← setLIntegral_eq_of_support_subset hsupport]
    calc
      (∫⁻ h in Icc (normalProjection θ a - r) (normalProjection θ a + r),
          curveIntersectionCount S θ h) ≤
          ∫⁻ _h in Icc (normalProjection θ a - r) (normalProjection θ a + r),
            (2 * p.natDegree : ℝ≥0∞) := by
        apply lintegral_mono
        intro h
        exact (curveIntersectionCount_mono inter_subset_left θ h).trans
          (lemniscate_intersection_count_le p hp hn θ h)
      _ = _ := by
        rw [setLIntegral_const, 𝒲           ]
        congr 2
        ring
  have houter := setLIntegral_mono' (μ := volume) (s := Icc (0 : ℝ) Real.pi)
    measurableSet_Icc (fun θ _ => hinner θ)
  rw [crofton_polynomial_circle_subset p hn S hS inter_subset_left,
    setLIntegral_const, 𝒲           , sub_zero] at houter
  have he : (2 * p.natDegree : ℝ≥0∞) * 𝒜           (2 * r) * 𝒜           Real.pi =
      2 * 𝒜           (2 * Real.pi * p.natDegree * r) := by
    rw [show (2 * p.natDegree : ℝ≥0∞) = 𝒜           (2 * (p.natDegree : ℝ)) by simp]
    rw [← 𝒰               (by positivity), ← 𝒰               (by positivity),
      show (2 : ℝ≥0∞) = 𝒜           2 by norm_num,
      ← 𝒰               (by positivity)]
    congr 1
    ring
  rw [he] at houter
  have hcancel := mul_le_mul_of_nonneg_left houter
    (show (0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ from zero_le)
  simpa only [← mul_assoc, 𝓄                   (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), one_mul] using hcancel
end EHP
end
section
open MeasureTheory Filter
open scoped ENNReal
namespace EHP
theorem limsup_lintegral_le_of_ae_limsup_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (F : ℕ → α → ℝ≥0∞) (f g : α → ℝ≥0∞)
    (hF : ∀ k, AEMeasurable (F k) μ) (hbound : ∀ k, F k ≤ᵐ[μ] g)
    (hfin : (∫⁻ x, g x ∂μ) ≠ ⊤)
    (hlim : ∀ᵐ x ∂μ, limsup (fun k => F k x) atTop ≤ f x) :
    limsup (fun k => ∫⁻ x, F k x ∂μ) atTop ≤ ∫⁻ x, f x ∂μ := by
  let G : ℕ → α → ℝ≥0∞ := fun k => (hF k).mk (F k)
  have heq (k : ℕ) : F k =ᵐ[μ] G k := (hF k).ae_eq_mk
  have hall : ∀ᵐ x ∂μ, ∀ k, F k x = G k x := ae_all_iff.mpr heq
  have hbound' (k : ℕ) : G k ≤ᵐ[μ] g := by
    filter_upwards [heq k, hbound k] with x hx hb
    rwa [← hx]
  have hint (k : ℕ) : (∫⁻ x, F k x ∂μ) = ∫⁻ x, G k x ∂μ := lintegral_congr_ae (heq k)
  simp_rw [hint]
  apply (limsup_lintegral_le g (fun k => (hF k).measurable_mk) hbound' hfin).trans
  apply lintegral_mono_ae
  filter_upwards [hall, hlim] with x hx hl
  simpa only [hx] using hl
end EHP
end
section
open Polynomial MeasureTheory Set Filter Metric
open scoped Topology ENNReal
namespace EHP
theorem circle_projection_integral_le (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (B θ : ℝ)
    (hb : ∀ z ∈ lemniscate p, ‖z‖ ≤ B) :
    (∫⁻ h : ℝ, curveIntersectionCount (lemniscate p) θ h) ≤
      (2 * p.natDegree : ℝ≥0∞) * 𝒜           (2 * B) := by
  have hs : lemniscate p ⊆ closedBall 0 B := by
    intro z hz
    simpa only [mem_closedBall, dist_zero_right] using hb z hz
  have hsupport := projection_count_support_closedBall (lemniscate p) 0 B θ hs
  rw [← setLIntegral_eq_of_support_subset hsupport]
  calc
    _ ≤ ∫⁻ _h in Icc (normalProjection θ 0 - B) (normalProjection θ 0 + B),
        (2 * p.natDegree : ℝ≥0∞) :=
      lintegral_mono (fun h => lemniscate_intersection_count_le p hp hn θ h)
    _ = _ := by
      rw [setLIntegral_const, 𝒲           ]
      congr 2
      ring
theorem limsup_length_le_of_coeff_tendsto
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) :
    limsup (fun k => length (P k)) atTop ≤ length p := by
  obtain ⟨B, hB, hb⟩ := exists_uniform_lemniscate_bound P p p.natDegree hn hP hd hc
  have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hn
  let C₀ : ℝ≥0∞ := 2 * p.natDegree
  have hC₀ : C₀ ≠ ⊤ := 𝓘               (by norm_num) (by simp)
  let T := Icc (-B) B
  let J (q : ℂ[X]) (θ : ℝ) := ∫⁻ h : ℝ, curveIntersectionCount (lemniscate q) θ h
  have hsupport (k : ℕ) (θ : ℝ) :
      𝓻             (curveIntersectionCount (lemniscate (P k)) θ) ⊆ T := by
    have hs : lemniscate (P k) ⊆ closedBall 0 B := by
      intro z hz
      simpa only [mem_closedBall, dist_zero_right] using hb k z hz
    simpa only [normalProjection, mul_zero, 𝖙           , zero_sub, zero_add] using
      projection_count_support_closedBall (lemniscate (P k)) 0 B θ hs
  have hJ (k : ℕ) : Measurable (J (P k)) :=
    (circle_projection_measurability (P k) (hnP k) _
      (isClosed_lemniscate _).measurableSet (Subset.refl _)).2
  have hinner (θ : ℝ) : limsup (fun k => J (P k) θ) atTop ≤ J p θ := by
    have heq (k : ℕ) : J (P k) θ =
        ∫⁻ h in T, curveIntersectionCount (lemniscate (P k)) θ h :=
      (setLIntegral_eq_of_support_subset (hsupport k θ)).symm
    simp_rw [heq]
    apply (limsup_lintegral_le_of_ae_limsup_le (volume.restrict T)
      (fun k h => curveIntersectionCount (lemniscate (P k)) θ h)
      (curveIntersectionCount (lemniscate p) θ) (fun _ => C₀) ?_ ?_ ?_ ?_).trans
    · exact lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
    · intro k
      exact ((circle_projection_measurability (P k) (hnP k) _
        (isClosed_lemniscate _).measurableSet (Subset.refl _)).1 θ).restrict
    · intro k
      exact Eventually.of_forall (fun h => by
        simpa only [hd k] using lemniscate_intersection_count_le (P k) (hP k) (hnP k) θ h)
    · simp only [lintegral_const, Measure.restrict_apply_univ, T, 𝒲           ]
      exact 𝓘               hC₀ 𝒪                 
    · have H := ae_mono (Measure.restrict_le_self (μ := volume) (s := T))
        (ae_eventually_circle_intersection_count_le P p hp hn hP hd hc θ)
      filter_upwards [H] with h hh
      exact limsup_le_of_le (by isBoundedDefault) hh
  have hbound (k : ℕ) (θ : ℝ) : J (P k) θ ≤ C₀ * 𝒜           (2 * B) := by
    simpa only [hd k] using circle_projection_integral_le (P k) (hP k) (hnP k) B θ (hb k)
  have H := limsup_lintegral_le_of_ae_limsup_le
    (volume.restrict (Icc (0 : ℝ) Real.pi)) (fun k θ => J (P k) θ) (J p)
    (fun _ => C₀ * 𝒜           (2 * B))
    (fun k => (hJ k).aemeasurable)
    (fun k => Eventually.of_forall (hbound k))
    (by
      rw [lintegral_const, Measure.restrict_apply_univ, 𝒲           ]
      exact 𝓘               (𝓘               hC₀ 𝒪                 )
        𝒪                 )
    (Eventually.of_forall hinner)
  have heqP (k : ℕ) : (∫⁻ θ in Icc (0 : ℝ) Real.pi, J (P k) θ) = 2 * length (P k) :=
    crofton_lemniscate (P k) (hnP k)
  have heqp : (∫⁻ θ in Icc (0 : ℝ) Real.pi, J p θ) = 2 * length p :=
    crofton_lemniscate p hn
  simp_rw [heqP, heqp] at H
  rw [𝖍                               (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)] at H
  have H' := mul_le_mul_of_nonneg_left H
    (show (0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ from zero_le)
  simpa only [← mul_assoc, 𝓄                   (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), one_mul] using H'
end EHP
end
section
open Polynomial Filter Set MeasureTheory
open scoped Topology ENNReal Classical
namespace EHP
theorem ae_eventually_circle_intersection_count_ge
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) (θ : ℝ) :
    ∀ᵐ h : ℝ, ∀ᶠ k in atTop,
      curveIntersectionCount (lemniscate p) θ h ≤
        curveIntersectionCount (lemniscate (P k)) θ h := by
  let u := 𝒣        ((θ : ℂ) * 𝒞     )
  have hu : ‖u‖ = 1 := 𝓀                          θ
  have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hn
  filter_upwards [ae_circleSlice_simple_real_roots p hn θ] with h hsimple
  have hdeg (k : ℕ) : (circleSlice (P k) u h).natDegree ≤ 2 * p.natDegree := by
    simpa only [hd k] using (circleSlice_degree_and_top_coeff (P k) (hP k) (hnP k) u hu h).1
  have H := eventually_real_root_count_in_open_le (fun k => circleSlice (P k) u h)
    (circleSlice p u h) (2 * p.natDegree) hdeg
    (circleSlice_degree_and_top_coeff p hp hn u hu h).1
    (fun j => tendsto_circleSlice_coeff P p p.natDegree (fun k => (hd k).le) le_rfl hc u h j)
    (circleSlice p u h).roots.toFinset (fun x hx => by
      have he := isRoot_of_mem_roots (𝒭.mp                  hx)
      exact ⟨he, hsimple x he⟩) univ isOpen_univ (subset_univ _)
  filter_upwards [H] with k hk
  rw [circle_intersection_count_eq_card p hp hn,
    circle_intersection_count_eq_card (P k) (hP k) (hnP k)]
  have hk' : (circleSlice p u h).roots.toFinset.card ≤
      (circleSlice (P k) u h).roots.toFinset.card := by
    simpa only [mem_univ, Ĝ                ] using hk
  exact_mod_cast hk'
theorem length_le_liminf_of_coeff_tendsto
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) :
    length p ≤ liminf (fun k => length (P k)) atTop := by
  have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hn
  let J (q : ℂ[X]) (θ : ℝ) := ∫⁻ h : ℝ, curveIntersectionCount (lemniscate q) θ h
  have hJ (k : ℕ) : Measurable (J (P k)) :=
    (circle_projection_measurability (P k) (hnP k) _
      (isClosed_lemniscate _).measurableSet (Subset.refl _)).2
  have hinner (θ : ℝ) : J p θ ≤ liminf (fun k => J (P k) θ) atTop := by
    apply le_trans ?_ (lintegral_liminf_le' (fun k =>
      (circle_projection_measurability (P k) (hnP k) _
        (isClosed_lemniscate _).measurableSet (Subset.refl _)).1 θ))
    apply lintegral_mono_ae
    filter_upwards [ae_eventually_circle_intersection_count_ge P p hp hn hP hd hc θ] with h hh
    exact le_liminf_of_le (by isBoundedDefault) hh
  have H := (lintegral_mono (μ := volume.restrict (Icc (0 : ℝ) Real.pi)) hinner).trans
    (lintegral_liminf_le hJ)
  have heqP (k : ℕ) : (∫⁻ θ in Icc (0 : ℝ) Real.pi, J (P k) θ) = 2 * length (P k) :=
    crofton_lemniscate (P k) (hnP k)
  have heqp : (∫⁻ θ in Icc (0 : ℝ) Real.pi, J p θ) = 2 * length p :=
    crofton_lemniscate p hn
  simp_rw [heqP, heqp] at H
  rw [𝖎                                         
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)] at H
  have H' := mul_le_mul_of_nonneg_left H
    (show (0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ from zero_le)
  simpa only [← mul_assoc, 𝓄                   (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), one_mul] using H'
theorem tendsto_length_of_coeff_tendsto
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) :
    Tendsto (fun k => length (P k)) atTop (𝓝 (length p)) :=
  tendsto_of_le_liminf_of_limsup_le
    (length_le_liminf_of_coeff_tendsto P p hp hn hP hd hc)
    (limsup_length_le_of_coeff_tendsto P p hp hn hP hd hc)
theorem continuous_length_coefficients (n : ℕ) (hn : 0 < n) :
    Continuous (fun a : Fin n → ℂ => length (monicFromCoefficients n a)) := by
  apply continuous_iff_seqContinuous.mpr
  intro a v hv
  apply tendsto_length_of_coeff_tendsto (fun k => monicFromCoefficients n (a k))
    (monicFromCoefficients n v) (monicFromCoefficients_monic n v)
    (by rwa [monicFromCoefficients_natDegree])
    (fun k => monicFromCoefficients_monic n (a k))
    (fun k => by simp only [monicFromCoefficients_natDegree])
  exact fun j => (continuous_monicFromCoefficients_coeff n j).tendsto v |>.comp hv
end EHP
end
section
open Polynomial
namespace EHP
def affineNormalizedPolynomial (p : ℂ[X]) (a b : ℂ) : ℂ[X] :=
  C (a ^ p.natDegree)⁻¹ * p.comp (C a * X + C b)
theorem affineNormalizedPolynomial_natDegree (p : ℂ[X]) (a b : ℂ) (ha : a ≠ 0) :
    (affineNormalizedPolynomial p a b).natDegree = p.natDegree := by
  simp [affineNormalizedPolynomial, natDegree_C_mul (inv_ne_zero (pow_ne_zero _ ha)),
    natDegree_comp, natDegree_C_mul_X a ha]
theorem affineNormalizedPolynomial_monic (p : ℂ[X]) (hp : p.Monic)
    (a b : ℂ) (ha : a ≠ 0) : (affineNormalizedPolynomial p a b).Monic := by
  have hl : (C a * X + C b : ℂ[X]).leadingCoeff = a := by
    rw [add_comm, leadingCoeff_add_of_degree_lt
      (degree_C_le.trans_lt (by rw [degree_C_mul_X ha]; norm_num)), leadingCoeff_C_mul_X]
  apply monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [leadingCoeff_comp (by simp [natDegree_C_mul_X a ha]), hp.leadingCoeff, hl,
    one_mul, inv_mul_cancel₀ (pow_ne_zero _ ha)]
theorem affineNormalizedPolynomial_eval (p : ℂ[X]) (a b z : ℂ) :
    (affineNormalizedPolynomial p a b).eval z =
      (a ^ p.natDegree)⁻¹ * p.eval (a * z + b) := by
  simp [affineNormalizedPolynomial, eval_comp]
theorem affineNormalizedPolynomial_derivative_eval (p : ℂ[X]) (a b z : ℂ) :
    (affineNormalizedPolynomial p a b).derivative.eval z =
      (a ^ p.natDegree)⁻¹ * a * p.derivative.eval (a * z + b) := by
  simp [affineNormalizedPolynomial, derivative_comp, eval_comp]
  ring
theorem affineNormalizedPolynomial_critical (p : ℂ[X]) (a b z : ℂ) (ha : a ≠ 0) :
    IsCriticalPoint (affineNormalizedPolynomial p a b) z ↔
      IsCriticalPoint p (a * z + b) := by
  simp only [IsCriticalPoint, affineNormalizedPolynomial_derivative_eval, mul_eq_zero,
    inv_eq_zero, pow_ne_zero _ ha, ha, false_or]
end EHP
end
section
open Polynomial Complex Metric Set MeasureTheory
open scoped ENNReal NNReal Pointwise ComplexConjugate
namespace EHP
theorem moving_circle_norm_equation (β u : ℂ) (hβ : ‖β‖ < 1) :
    u ∈ mobius β '' sphere (0 : ℂ) 1 ↔
      ‖((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * u - star β‖ = 1 := by
  have hs : sphere (0 : ℂ) 1 = {w : ℂ | ‖w‖ = 1} := by
    ext w; simp only [mem_sphere, dist_zero_right, mem_ofPred_eq]
  rw [hs, moving_circle_eq β hβ]
  change (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1 ↔ _
  have ht : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
  have he : ‖((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * u - star β‖ ^ 2 - 1 =
      (1 - ‖β‖ ^ 2) * ((1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re - 1) := by
    change ‖((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * u - conj β‖ ^ 2 - 1 = _
    simp only [𝖚           , 𝓇                , 𝔶          , 𝔷          , 𝓧          , 𝓖          , 𝓙             , 𝓸             , Č             , č             , zero_mul, sub_zero, zero_add]
    ring
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1), one_pow]
  constructor
  · intro h
    rw [h, sub_self, mul_zero] at he
    linarith
  · intro h
    rw [h, sub_self] at he
    have H := (mul_eq_zero.mp he.symm).resolve_left (ne_of_gt ht)
    linarith
def circleNormalizedPolynomial (p : ℂ[X]) (β : ℂ) (a : ℝ) : ℂ[X] :=
  affineNormalizedPolynomial p (a : ℂ)⁻¹ 0 - C (star β)
theorem circleNormalizedPolynomial_eval (p : ℂ[X]) (β z : ℂ) (a : ℝ) :
    (circleNormalizedPolynomial p β a).eval z =
      (a : ℂ) ^ p.natDegree * p.eval ((a : ℂ)⁻¹ * z) - star β := by
  simp only [circleNormalizedPolynomial, eval_sub, eval_C, affineNormalizedPolynomial_eval,
    inv_pow, inv_inv, add_zero]
theorem circleNormalizedPolynomial_natDegree (p : ℂ[X]) (β : ℂ) (a : ℝ) (ha : a ≠ 0) :
    (circleNormalizedPolynomial p β a).natDegree = p.natDegree := by
  rw [circleNormalizedPolynomial, natDegree_sub_C,
    affineNormalizedPolynomial_natDegree p _ _ (inv_ne_zero (𝒨.mpr                   ha))]
theorem circleNormalizedPolynomial_monic (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (β : ℂ) (a : ℝ) (ha : a ≠ 0) :
    (circleNormalizedPolynomial p β a).Monic := by
  have hdeg := affineNormalizedPolynomial_natDegree p (a : ℂ)⁻¹ 0
    (inv_ne_zero (𝒨.mpr                   ha))
  change (affineNormalizedPolynomial p (a : ℂ)⁻¹ 0 - C (star β)).leadingCoeff = 1
  rw [leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt
    (natDegree_pos_iff_degree_pos.mp (by simpa only [hdeg] using hn)))]
  exact affineNormalizedPolynomial_monic p hp _ _ (inv_ne_zero (𝒨.mpr                   ha))
theorem circleNormalizedPolynomial_centered (p : ℂ[X]) (hc : IsCentered p)
    (hn : 2 ≤ p.natDegree) (β : ℂ) (a : ℝ) (ha : a ≠ 0) :
    IsCentered (circleNormalizedPolynomial p β a) := by
  unfold IsCentered at hc ⊢
  rw [circleNormalizedPolynomial_natDegree p β a ha]
  simp only [circleNormalizedPolynomial, affineNormalizedPolynomial, map_zero, add_zero, coeff_sub,
    coeff_C_mul, comp_C_mul_X_coeff, hc, zero_mul, mul_zero, coeff_C,
    if_neg (by omega : p.natDegree - 1 ≠ 0), sub_zero]
theorem circleNormalizedPolynomial_lemniscate (p : ℂ[X]) (β : ℂ) (hβ : ‖β‖ < 1)
    (a : ℝ) (ha : 0 < a) (hpow : a ^ p.natDegree = 1 - ‖β‖ ^ 2) :
    lemniscate (circleNormalizedPolynomial p β a) =
      (fun z : ℂ => (a : ℂ) * z) '' (p.eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) := by
  have hac : (a : ℂ) ≠ 0 := 𝒨.mpr                   ha.ne'
  have hpowc : (a : ℂ) ^ p.natDegree = ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast hpow
  ext z
  simp only [mem_lemniscate, circleNormalizedPolynomial_eval, hpowc]
  constructor
  · intro hz
    refine ⟨(a : ℂ)⁻¹ * z, ?_, ?_⟩
    · exact (moving_circle_norm_equation β _ hβ).mpr hz
    · simp only [← mul_assoc, mul_inv_cancel₀ hac, one_mul]
  · rintro ⟨w, hw, rfl⟩
    simpa only [← mul_assoc, inv_mul_cancel₀ hac, one_mul] using
      (moving_circle_norm_equation β (p.eval w) hβ).mp hw
theorem circleNormalizedPolynomial_length (p : ℂ[X]) (β : ℂ) (hβ : ‖β‖ < 1)
    (a : ℝ) (ha : 0 < a) (hpow : a ^ p.natDegree = 1 - ‖β‖ ^ 2) :
    length (circleNormalizedPolynomial p β a) = 𝒜           a * μH[1] (p.eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) := by
  rw [length, circleNormalizedPolynomial_lemniscate p β hβ a ha hpow]
  have he : (fun z : ℂ => (a : ℂ) * z) ''
      (p.eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) =
      (a : ℂ) • (p.eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) := by
    rfl
  rw [he, Measure.hausdorffMeasure_smul₀ zero_le_one (𝒨.mpr                   ha.ne')]
  simp only [NNReal.rpow_one, NNReal.smul_def, smul_eq_mul]
  congr 1
  apply NNReal.eq
  simp only [coe_nnnorm, 𝒱             , 𝒩            , abs_of_pos ha,
    Real.coe_toNNReal a ha.le]
theorem circleNormalizedPolynomial_critical (p : ℂ[X]) (β ζ : ℂ) (a : ℝ) (ha : a ≠ 0) :
    IsCriticalPoint (circleNormalizedPolynomial p β a) ζ ↔
      IsCriticalPoint p ((a : ℂ)⁻¹ * ζ) := by
  have he : IsCriticalPoint (circleNormalizedPolynomial p β a) ζ ↔
      IsCriticalPoint (affineNormalizedPolynomial p (a : ℂ)⁻¹ 0) ζ := by
    simp only [circleNormalizedPolynomial, IsCriticalPoint, derivative_sub,
      derivative_C, sub_zero]
  rw [he, affineNormalizedPolynomial_critical p _ _ _
    (inv_ne_zero (𝒨.mpr                   ha)), add_zero]
def circleNormalizationScale (n : ℕ) (β : ℂ) : ℝ :=
  (1 - ‖β‖ ^ 2) ^ ((n : ℝ)⁻¹)
theorem circleNormalizationScale_spec (n : ℕ) (hn : 0 < n) (β : ℂ) (hβ : ‖β‖ < 1) :
    0 < circleNormalizationScale n β ∧
      circleNormalizationScale n β ^ n = 1 - ‖β‖ ^ 2 := by
  have ht : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
  exact ⟨𝓮                 ht _, Real.rpow_inv_natCast_pow ht.le hn.ne'⟩
theorem circleNormalizedPolynomial_critical_on_unit_circle
    (p : ℂ[X]) (hn : 0 < p.natDegree) (β : ℂ) (hβ : ‖β‖ < 1)
    (hc : ∀ ζ, IsCriticalPoint p ζ → p.eval ζ ∈ mobius β '' sphere (0 : ℂ) 1) :
    ∀ ζ, IsCriticalPoint
      (circleNormalizedPolynomial p β (circleNormalizationScale p.natDegree β)) ζ →
      ‖(circleNormalizedPolynomial p β (circleNormalizationScale p.natDegree β)).eval ζ‖ = 1 := by
  obtain ⟨ha, hapow⟩ := circleNormalizationScale_spec p.natDegree hn β hβ
  intro ζ hζ
  have hz := (circleNormalizedPolynomial_critical p β ζ _ ha.ne').mp hζ
  have H := (moving_circle_norm_equation β _ hβ).mp (hc _ hz)
  rw [circleNormalizedPolynomial_eval]
  have hapowc : (circleNormalizationScale p.natDegree β : ℂ) ^ p.natDegree =
      ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) := by exact_mod_cast hapow
  rw [hapowc]
  exact H
end EHP
end
section
open Polynomial MeasureTheory Set
open scoped ENNReal NNReal
namespace EHP
theorem inverseSpeed_pos (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
    0 < inverseSpeed p w := by
  obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hn.ne' w
  let ζ : p.eval ⁻¹' {w} := ⟨z, hz⟩
  have H : 0 < (‖p.derivative.eval z‖₊ : ℝ≥0∞)⁻¹ := by
    exact 𝖑.mpr            𝖖              
  change 0 < ∑' q : p.eval ⁻¹' {w}, (‖p.derivative.eval q.1‖₊ : ℝ≥0∞)⁻¹
  exact H.trans_le (𝖏            (f := fun q : p.eval ⁻¹' {w} =>
    (‖p.derivative.eval q.1‖₊ : ℝ≥0∞)⁻¹) ζ)
theorem length_pos (p : ℂ[X]) (hn : 0 < p.natDegree) : 0 < length p := by
  rw [length_eq_inverseSpeed_circle p hn,
    lintegral_pos_iff_support (inverseSpeed_measurable p hn)]
  have H : 𝓻             (inverseSpeed p) = univ := by
    ext w
    simp only [𝕽                , mem_univ, iff_true]
    exact (inverseSpeed_pos p hn w).ne'
  rw [H, Measure.restrict_apply_univ, hausdorffMeasure_unitCircle]
  exact 𝓗.mpr               (by positivity)
end EHP
end
section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
theorem deformationQuotient_natDegree (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (deformationQuotient p).natDegree = p.natDegree + 1 := by
  have hpd : p.derivative ≠ 0 := derivative_ne_zero.mpr hn.ne'
  have hl : p.derivative.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hpd
  rw [deformationQuotient, div_def, natDegree_C_mul (inv_ne_zero hl),
    natDegree_divByMonic _ (monic_mul_leadingCoeff_inv hpd),
    natDegree_mul_C (inv_ne_zero hl), natDegree_pow, natDegree_derivative]
  omega
theorem deformationQuotient_leadingCoeff (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) :
    (deformationQuotient p).leadingCoeff = (p.natDegree : ℂ)⁻¹ := by
  have hd : p.derivative.degree ≤ (p ^ 2).degree := by
    apply (degree_lt_degree ?_).le
    rw [natDegree_derivative, natDegree_pow]
    omega
  rw [deformationQuotient, leadingCoeff_div hd, leadingCoeff_pow, hp.leadingCoeff,
    leadingCoeff_derivative, hp.leadingCoeff, one_pow, one_mul, one_div]
end EHP
end
section
open Polynomial Set
namespace EHP
theorem analytic_targetQuotient_coeff (n : ℕ) (hn : 0 < n) (G : ℂ[X]) (j : ℕ) :
    AnalyticOnNhd ℂ
      (fun a : Fin n → ℂ =>
        (G.comp (monicFromCoefficients n a) / (monicFromCoefficients n a).derivative).coeff j)
      univ := by
  have H := AnalyticOnNhd.eval_mvPolynomial ((universalTargetQuotient n G).coeff j)
  convert H using 1
  all_goals try with_reducible_and_instances rfl
  funext a
  have he := congrArg (fun p : ℂ[X] => p.coeff j)
    (universalTargetQuotient_specialize n hn G a)
  simpa only [coeff_map] using he.symm
theorem deformationQuotient_coeff_analytic (n : ℕ) (hn : 0 < n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U)
    (hF : ∀ t ∈ U, (F t).Monic ∧ (F t).natDegree = n)
    (hFa : ∀ j, AnalyticOnNhd ℂ (fun t => (F t).coeff j) U) (j : ℕ) :
    AnalyticOnNhd ℂ (fun t => (deformationQuotient (F t)).coeff j) U := by
  let a : ℂ → Fin n → ℂ := fun t => 𝒡            n (F t)
  have ha : AnalyticOnNhd ℂ a U := AnalyticOnNhd.pi (fun i => hFa i)
  have H := (analytic_targetQuotient_coeff n hn (X ^ 2) j).comp ha (mapsTo_univ _ _)
  apply AnalyticOnNhd.congr hU H
  intro t ht
  have he := monicFromCoefficients_toFn_of_degree (F t) n (hF t ht).1 (hF t ht).2
  change (((X ^ 2).comp (monicFromCoefficients n (𝒡            n (F t)))) /
    (monicFromCoefficients n (𝒡            n (F t))).derivative).coeff j = _
  simp only [he, pow_comp, X_comp, deformationQuotient]
theorem deformationQuotient_family_degree (n : ℕ) (hn : 0 < n)
    (F : ℂ → ℂ[X]) (U : Set ℂ)
    (hF : ∀ t ∈ U, (F t).Monic ∧ (F t).natDegree = n) (t : ℂ) (ht : t ∈ U) :
    (deformationQuotient (F t)).natDegree = n + 1 := by
  rw [deformationQuotient_natDegree _ (by rw [(hF t ht).2]; exact hn), (hF t ht).2]
theorem deformationQuotient_family_top_coeff (n : ℕ) (hn : 0 < n)
    (F : ℂ → ℂ[X]) (U : Set ℂ)
    (hF : ∀ t ∈ U, (F t).Monic ∧ (F t).natDegree = n) (t : ℂ) (ht : t ∈ U) :
    (deformationQuotient (F t)).coeff (n + 1) = (n : ℂ)⁻¹ := by
  rw [← deformationQuotient_family_degree n hn F U hF t ht, coeff_natDegree,
    deformationQuotient_leadingCoeff _ (hF t ht).1 (by rw [(hF t ht).2]; exact hn),
    (hF t ht).2]
end EHP
end
section
open Polynomial Set Filter
open scoped Topology
namespace EHP
def polynomialFamilyDeriv (N : ℕ) (P : ℂ → ℂ[X]) (t : ℂ) : ℂ[X] :=
  ∑ j ∈ 𝒳         (N + 1), monomial j (deriv (fun u => (P u).coeff j) t)
theorem polynomialFamilyDeriv_coeff (N : ℕ) (P : ℂ → ℂ[X]) (t : ℂ) (j : ℕ) :
    (polynomialFamilyDeriv N P t).coeff j =
      if j ≤ N then deriv (fun u => (P u).coeff j) t else 0 := by
  classical
  simp [polynomialFamilyDeriv, coeff_sum, coeff_monomial, 𝕆           ]
theorem polynomialFamilyDeriv_natDegree (N : ℕ) (P : ℂ → ℂ[X]) (t : ℂ) :
    (polynomialFamilyDeriv N P t).natDegree ≤ N := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_monomial_le _).trans (by simpa only [𝓌            , 𝕆           ] using hj)
theorem polynomialFamilyDeriv_analytic (N : ℕ) (P : ℂ → ℂ[X]) (U : Set ℂ)
    (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U) (j : ℕ) :
    AnalyticOnNhd ℂ (fun t => (polynomialFamilyDeriv N P t).coeff j) U := by
  simp only [polynomialFamilyDeriv_coeff]
  split_ifs
  · exact (hP j).deriv
  · exact analyticOnNhd_const
theorem polynomialFamilyDeriv_hasDerivAt (N : ℕ) (P : ℂ → ℂ[X])
    (U : Set ℂ) (hU : IsOpen U)
    (hdeg : ∀ t ∈ U, (P t).natDegree ≤ N)
    (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U)
    (t : ℂ) (ht : t ∈ U) (j : ℕ) :
    HasDerivAt (fun u => (P u).coeff j) (polynomialFamilyDeriv N P t |>.coeff j) t := by
  rw [polynomialFamilyDeriv_coeff]
  split_ifs with hj
  · exact (hP j t ht).differentiableAt.hasDerivAt
  · apply (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds ht] with u hu
    exact coeff_eq_zero_of_natDegree_lt ((hdeg u hu).trans_lt (by omega))
theorem polynomialFamilyDeriv_eval_hasDerivAt (N : ℕ) (P : ℂ → ℂ[X])
    (U : Set ℂ) (hU : IsOpen U)
    (hdeg : ∀ t ∈ U, (P t).natDegree ≤ N)
    (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U)
    (φ : ℂ → ℂ) (φ' t : ℂ) (ht : t ∈ U) (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun u => (P u).eval (φ u))
      ((polynomialFamilyDeriv N P t).eval (φ t) +
        (P t).derivative.eval (φ t) * φ') t := by
  apply polynomial_family_eval_hasDerivAt P (polynomialFamilyDeriv N P t)
    φ φ' t (N + 1)
  · filter_upwards [hU.mem_nhds ht] with u hu
    exact 𝔾              (hdeg u hu)
  · exact 𝔾              (polynomialFamilyDeriv_natDegree N P t)
  · intro j _
    exact polynomialFamilyDeriv_hasDerivAt N P U hU hdeg hP t ht j
  · exact hφ
end EHP
end
section
open Polynomial Set
namespace EHP
def sourceSqrtTransport (Q P : ℂ[X]) : ℂ[X] :=
  Q * P.derivative + C (1 / 2 : ℂ) * Q.derivative * P
theorem sourceSqrtTransport_natDegree (Q P : ℂ[X]) (n m : ℕ)
    (hQ : Q.natDegree ≤ n + 1) (hP : P.natDegree ≤ m) :
    (sourceSqrtTransport Q P).natDegree ≤ n + m := by
  have hQ' : Q.derivative.natDegree ≤ n := by
    have H := natDegree_derivative_le Q
    omega
  apply natDegree_add_le_of_degree_le
  · by_cases hm : m = 0
    · subst m
      rw [eq_C_of_natDegree_le_zero hP, derivative_C, mul_zero, natDegree_zero]
      omega
    · have H := natDegree_mul_le (p := Q) (q := P.derivative)
      have H' := natDegree_derivative_le P
      omega
  · exact (natDegree_mul_le (p := C (1 / 2 : ℂ) * Q.derivative) (q := P)).trans
      (by simpa only [natDegree_C_mul (by norm_num : (1 / 2 : ℂ) ≠ 0)] using
        Nat.add_le_add hQ' hP)
theorem sourceSqrtTransport_coeff (Q P : ℂ[X]) (n m : ℕ)
    (hQ : Q.natDegree ≤ n + 1) (hP : P.natDegree ≤ m) :
    (sourceSqrtTransport Q P).coeff (n + m) =
      Q.coeff (n + 1) * P.coeff m * ((m : ℂ) + ((n : ℂ) + 1) / 2) := by
  have hfirst : (Q * P.derivative).coeff (n + m) =
      Q.coeff (n + 1) * (P.coeff m * (m : ℂ)) := by
    by_cases hm : m = 0
    · subst m
      rw [eq_C_of_natDegree_le_zero hP, derivative_C]
      simp
    · have hPd : P.derivative.natDegree ≤ m - 1 :=
        (natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP 1)
      rw [show n + m = (n + 1) + (m - 1) by omega,
        coeff_mul_add_eq_of_natDegree_le hQ hPd, coeff_derivative, 𝓛               (by omega : 1 ≤ m)]
      have hmcast : ((m - 1 : ℕ) : ℂ) + 1 = (m : ℂ) := by
        exact_mod_cast 𝓛               (by omega : 1 ≤ m)
      rw [hmcast]
  have hQ' : Q.derivative.natDegree ≤ n := by
    have H := natDegree_derivative_le Q
    omega
  rw [sourceSqrtTransport, coeff_add, hfirst, mul_assoc, coeff_C_mul,
    coeff_mul_add_eq_of_natDegree_le hQ' hP, coeff_derivative]
  push_cast
  ring
theorem polynomialFamily_mul_analytic (P Q : ℂ → ℂ[X]) (U : Set ℂ)
    (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U)
    (hQ : ∀ j, AnalyticOnNhd ℂ (fun t => (Q t).coeff j) U) (j : ℕ) :
    AnalyticOnNhd ℂ (fun t => (P t * Q t).coeff j) U := by
  simp only [coeff_mul]
  exact Ğ                           _ (fun k _ => (hP k.1).mul (hQ k.2))
theorem polynomialFamily_derivative_analytic (P : ℂ → ℂ[X]) (U : Set ℂ)
    (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U) (j : ℕ) :
    AnalyticOnNhd ℂ (fun t => (P t).derivative.coeff j) U := by
  simp only [coeff_derivative]
  exact (hP (j + 1)).mul analyticOnNhd_const
theorem sourceSqrtTransport_analytic (Q P : ℂ → ℂ[X]) (U : Set ℂ)
    (hQ : ∀ j, AnalyticOnNhd ℂ (fun t => (Q t).coeff j) U)
    (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U) (j : ℕ) :
    AnalyticOnNhd ℂ (fun t => (sourceSqrtTransport (Q t) (P t)).coeff j) U := by
  have hPd := polynomialFamily_derivative_analytic P U hP
  have hQd := polynomialFamily_derivative_analytic Q U hQ
  simp only [sourceSqrtTransport, coeff_add, mul_assoc, coeff_C_mul]
  exact (polynomialFamily_mul_analytic Q (fun t => (P t).derivative) U hQ hPd j).add
    (analyticOnNhd_const.mul
      (polynomialFamily_mul_analytic (fun t => (Q t).derivative) P U hQd hP j))
def sourceSqrtJet (n : ℕ) (Q : ℂ → ℂ[X]) : ℕ → ℂ → ℂ[X]
  | 0, _ => 1
  | k + 1, t => polynomialFamilyDeriv (n * k) (sourceSqrtJet n Q k) t +
      sourceSqrtTransport (Q t) (sourceSqrtJet n Q k t)
theorem sourceSqrtJet_natDegree (n : ℕ) (Q : ℂ → ℂ[X]) (U : Set ℂ)
    (hQ : ∀ t ∈ U, (Q t).natDegree ≤ n + 1) (k : ℕ) (t : ℂ) (ht : t ∈ U) :
    (sourceSqrtJet n Q k t).natDegree ≤ n * k := by
  induction k with
  | zero => simp [sourceSqrtJet]
  | succ k ih =>
    apply natDegree_add_le_of_degree_le
    · exact (polynomialFamilyDeriv_natDegree (n * k) _ t).trans
        (by simp only [𝕑        ]; omega)
    · simpa only [𝕑        , Nat.add_comm] using
        sourceSqrtTransport_natDegree (Q t) (sourceSqrtJet n Q k t) n (n * k) (hQ t ht) ih
theorem sourceSqrtJet_analytic (n : ℕ) (Q : ℂ → ℂ[X]) (U : Set ℂ)
    (hQ : ∀ j, AnalyticOnNhd ℂ (fun t => (Q t).coeff j) U) (k j : ℕ) :
    AnalyticOnNhd ℂ (fun t => (sourceSqrtJet n Q k t).coeff j) U := by
  induction k generalizing j with
  | zero => exact analyticOnNhd_const
  | succ k ih =>
    simp only [sourceSqrtJet, coeff_add]
    exact (polynomialFamilyDeriv_analytic (n * k) _ U ih j).add
      (sourceSqrtTransport_analytic Q (sourceSqrtJet n Q k) U hQ ih j)
theorem sourceSqrtJet_top_coeff (n : ℕ) (hn : 0 < n) (Q : ℂ → ℂ[X]) (U : Set ℂ)
    (hQ : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
    (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹)
    (k : ℕ) (t : ℂ) (ht : t ∈ U) :
    (sourceSqrtJet n Q k t).coeff (n * k) =
      (ascPochhammer ℂ k).eval (((n : ℂ) + 1) / (2 * n)) := by
  induction k with
  | zero => simp [sourceSqrtJet]
  | succ k ih =>
    have hd : (sourceSqrtJet n Q k t).natDegree ≤ n * k :=
      sourceSqrtJet_natDegree n Q U hQ k t ht
    rw [sourceSqrtJet, coeff_add,
      coeff_eq_zero_of_natDegree_lt
        ((polynomialFamilyDeriv_natDegree (n * k) _ t).trans_lt
          (by nlinarith : n * k < n * (k + 1))), zero_add,
      show n * (k + 1) = n + n * k by ring,
      sourceSqrtTransport_coeff _ _ n (n * k) (hQ t ht) hd,
      hlead t ht, ih, ascPochhammer_succ_eval]
    have hnc : (n : ℂ) ≠ 0 := 𝒷.mpr             hn.ne'
    push_cast
    field_simp
    <;> ring
end EHP
end
section
open Polynomial Set Filter
open scoped Topology
namespace EHP
theorem sourceSqrtJet_iteratedDeriv (n : ℕ) (Q : ℂ → ℂ[X]) (U : Set ℂ)
    (hU : IsOpen U) (hdeg : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
    (hQ : ∀ j, AnalyticOnNhd ℂ (fun t => (Q t).coeff j) U)
    (φ H : ℂ → ℂ)
    (hφ : ∀ t ∈ U, HasDerivAt φ ((Q t).eval (φ t)) t)
    (hH : ∀ t ∈ U, HasDerivAt H ((Q t).derivative.eval (φ t) / 2 * H t) t)
    (k : ℕ) (t : ℂ) (ht : t ∈ U) :
    iteratedDeriv k H t = (sourceSqrtJet n Q k t).eval (φ t) * H t := by
  induction k generalizing t with
  | zero => simp [sourceSqrtJet]
  | succ k ih =>
    have he : iteratedDeriv k H =ᶠ[𝓝 t]
        fun u => (sourceSqrtJet n Q k u).eval (φ u) * H u := by
      filter_upwards [hU.mem_nhds ht] with u hu
      exact ih u hu
    have hp := polynomialFamilyDeriv_eval_hasDerivAt (n * k) (sourceSqrtJet n Q k)
      U hU (sourceSqrtJet_natDegree n Q U hdeg k)
      (sourceSqrtJet_analytic n Q U hQ k) φ ((Q t).eval (φ t)) t ht (hφ t ht)
    rw [iteratedDeriv_succ, he.deriv_eq]
    exact (hp.mul (hH t ht)).deriv.trans (by
      simp only [sourceSqrtJet, sourceSqrtTransport, eval_add, eval_mul, eval_C]
      ring)
def sourceSqrtCoefficient (n : ℕ) (Q : ℂ → ℂ[X]) (k : ℕ) : ℂ[X] :=
  C ((k.factorial : ℂ)⁻¹) * sourceSqrtJet n Q k 0
theorem sourceSqrtCoefficient_eval (n : ℕ) (Q : ℂ → ℂ[X]) (U : Set ℂ)
    (hU : IsOpen U) (h0 : 0 ∈ U) (hdeg : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
    (hQ : ∀ j, AnalyticOnNhd ℂ (fun t => (Q t).coeff j) U)
    (φ H : ℂ → ℂ) (z : ℂ) (hφ0 : φ 0 = z) (hH0 : H 0 = 1)
    (hφ : ∀ t ∈ U, HasDerivAt φ ((Q t).eval (φ t)) t)
    (hH : ∀ t ∈ U, HasDerivAt H ((Q t).derivative.eval (φ t) / 2 * H t) t)
    (k : ℕ) :
    iteratedDeriv k H 0 / (k.factorial : ℂ) = (sourceSqrtCoefficient n Q k).eval z := by
  rw [sourceSqrtJet_iteratedDeriv n Q U hU hdeg hQ φ H hφ hH k 0 h0, hφ0, hH0, mul_one]
  simp only [sourceSqrtCoefficient, eval_mul, eval_C, div_eq_mul_inv, mul_comm]
theorem ascPochhammer_complex_ofReal (k : ℕ) (a : ℝ) :
    (ascPochhammer ℂ k).eval (a : ℂ) = 𝒠           ((ascPochhammer ℝ k).eval a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast
    rfl
def modelSourceCoefficient (n k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval (((n : ℝ) + 1) / (2 * n)) / (k.factorial : ℝ)
theorem modelSourceCoefficient_pos (n k : ℕ) (hn : 0 < n) :
    0 < modelSourceCoefficient n k := by
  unfold modelSourceCoefficient
  exact div_pos (ascPochhammer_pos k _ (by positivity)) (by positivity)
theorem sourceSqrtCoefficient_top_coeff (n : ℕ) (hn : 0 < n)
    (Q : ℂ → ℂ[X]) (U : Set ℂ) (h0 : 0 ∈ U)
    (hdeg : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
    (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹) (k : ℕ) :
    (sourceSqrtCoefficient n Q k).coeff (n * k) = (modelSourceCoefficient n k : ℂ) := by
  rw [sourceSqrtCoefficient, coeff_C_mul, sourceSqrtJet_top_coeff n hn Q U hdeg hlead k 0 h0]
  have ha : ((n : ℂ) + 1) / (2 * n) = ((((n : ℝ) + 1) / (2 * n) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [ha, ascPochhammer_complex_ofReal]
  unfold modelSourceCoefficient
  push_cast
  ring
theorem sourceSqrtCoefficient_natDegree (n : ℕ) (hn : 0 < n)
    (Q : ℂ → ℂ[X]) (U : Set ℂ) (h0 : 0 ∈ U)
    (hdeg : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
    (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹) (k : ℕ) :
    (sourceSqrtCoefficient n Q k).natDegree = n * k := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact (natDegree_C_mul_le _ _).trans (sourceSqrtJet_natDegree n Q U hdeg k 0 h0)
  · rw [sourceSqrtCoefficient_top_coeff n hn Q U h0 hdeg hlead k]
    exact 𝒨.mpr                   (modelSourceCoefficient_pos n k hn).ne'
theorem sourceSqrtCoefficient_leadingCoeff (n : ℕ) (hn : 0 < n)
    (Q : ℂ → ℂ[X]) (U : Set ℂ) (h0 : 0 ∈ U)
    (hdeg : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
    (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹) (k : ℕ) :
    (sourceSqrtCoefficient n Q k).leadingCoeff = (modelSourceCoefficient n k : ℂ) := by
  rw [← coeff_natDegree, sourceSqrtCoefficient_natDegree n hn Q U h0 hdeg hlead k]
  exact sourceSqrtCoefficient_top_coeff n hn Q U h0 hdeg hlead k
end EHP
end
section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem square_root_linear_ode (J H A : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hHa : AnalyticOnNhd ℂ H U) (hpow : ∀ t ∈ U, H t ^ 2 = J t)
    (hne : ∀ t ∈ U, H t ≠ 0)
    (hJ : ∀ t ∈ U, HasDerivAt J (A t * J t) t) (t : ℂ) (ht : t ∈ U) :
    HasDerivAt H (A t / 2 * H t) t := by
  have hD := (hHa t ht).differentiableAt.hasDerivAt
  have he : (fun u => H u ^ 2) =ᶠ[𝓝 t] J := by
    filter_upwards [hU.mem_nhds ht] with u hu
    exact hpow u hu
  have hid := ((hD.pow 2).congr_of_eventuallyEq he.symm).unique (hJ t ht)
  rw [← hpow t ht] at hid
  simp only [𝕈          , pow_one] at hid
  have hder : deriv H t = A t / 2 * H t := by
    apply mul_left_cancel₀ (hne t ht)
    linear_combination (1 / 2 : ℂ) * hid
  rwa [hder] at hD
theorem source_square_root_coefficient (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (han : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1)
    (H : ℂ → ℂ) (hH0 : H 0 = 1) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) R))
    (hpow : ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = deriv (Φ β) z) (k : ℕ) :
    iteratedDeriv k H 0 / (k.factorial : ℂ) =
      (sourceSqrtCoefficient n (fun β => deformationQuotient (F β)) k).eval z := by
  have hn0 : 0 < n := by omega
  have hFa (j : ℕ) : AnalyticOnNhd ℂ (fun t => (F t).coeff j) (ball (0 : ℂ) R) :=
    (show DifferentiableOn ℂ (fun t => (F t).coeff j) (ball (0 : ℂ) R) from
      fun t ht => (hder j t ht).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  have hQa := deformationQuotient_coeff_analytic n hn0 F _ isOpen_ball hF hFa
  have hQd (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      (deformationQuotient (F t)).natDegree ≤ n + 1 :=
    (deformationQuotient_family_degree n hn0 F _ hF t ht).le
  have hHne (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : H t ≠ 0 := by
    intro he
    have hJne := source_family_derivative_ne_zero n hn F R hR Φ
      hF hder hΦ0 hΦ hcomp han t z ht hz
    rw [← hpow t ht, he, zero_pow (by norm_num : 2 ≠ 0)] at hJne
    exact hJne rfl
  have hHd := square_root_linear_ode (fun t => deriv (Φ t) z) H
    (fun t => (deformationQuotient (F t)).derivative.eval (Φ t z)) _
    isOpen_ball hHa hpow hHne
    (fun t ht => source_jacobian_hasDerivAt n hn F R Φ hF hder hΦ hcomp han t z ht hz)
  exact sourceSqrtCoefficient_eval n (fun β => deformationQuotient (F β)) _ isOpen_ball
    (mem_ball_self hR) hQd hQa (fun t => Φ t z) H z (hΦ0 z hz) hH0
    (hΦ z hz) hHd k
end EHP
end
section
open Polynomial MeasureTheory Set
open scoped ENNReal
namespace EHP
theorem polynomial_weighted_length_lt_top (p B : ℂ[X]) (hn : 0 < p.natDegree) :
    (∫⁻ z in lemniscate p, 𝒜           (‖B.eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) < ∞ := by
  obtain ⟨C, hC⟩ := ((isCompact_lemniscate p hn).image (B.continuous.norm.pow 2)).bddAbove
  have hle : (∫⁻ z in lemniscate p, 𝒜           (‖B.eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) ≤
      ∫⁻ _ in lemniscate p, 𝒜           C ∂(μH[1] : Measure ℂ) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (isClosed_lemniscate p).measurableSet] with z hz
    exact 𝔍                     (hC ⟨z, hz, rfl⟩)
  apply hle.trans_lt
  rw [setLIntegral_const]
  exact 𝓎               𝒶                  (length_lt_top p hn)
end EHP
end
section
open Polynomial Metric Set MeasureTheory
open scoped ENNReal
namespace EHP
open Polynomial Complex Metric Set MeasureTheory Filter Topology in
open scoped ComplexConjugate ENNReal NNReal Topology in
theorem sourceSqrtCoefficient_energy (hcut0 : ∀ (p B : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1), 𝒜           (2 * Real.pi * ‖B.leadingCoeff‖ ^ 2) ≤ ∫⁻ z in lemniscate p, 𝒜           (‖B.eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) (p : ℂ[X]) (hp : p.Monic) (hnp : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (n : ℕ) (hn : 0 < n) (Q : ℂ → ℂ[X]) (U : Set ℂ) (h0 : 0 ∈ U)
    (hdeg : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
    (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹) (k : ℕ) :
    𝒜           (2 * Real.pi * modelSourceCoefficient n k ^ 2) ≤
      ∫⁻ z in lemniscate p, 𝒜          
        (‖(sourceSqrtCoefficient n Q k).eval z‖ ^ 2) ∂(μH[1] : Measure ℂ) := by
  have H := hcut0 p (sourceSqrtCoefficient n Q k)
    hp hnp hcv
  rwa [sourceSqrtCoefficient_leadingCoeff n hn Q U h0 hdeg hlead k, 𝒱             , 𝒩            , abs_of_pos (modelSourceCoefficient_pos n k hn)] at H
def sourceCoefficientExcess (p : ℂ[X]) (n : ℕ) (Q : ℂ → ℂ[X]) (k : ℕ) : ℝ :=
  (∫⁻ z in lemniscate p, 𝒜          
    (‖(sourceSqrtCoefficient n Q k).eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)).toReal -
      2 * Real.pi * modelSourceCoefficient n k ^ 2
open Polynomial Complex Metric Set MeasureTheory Filter Topology in
open scoped ComplexConjugate ENNReal NNReal Topology in
theorem sourceCoefficientExcess_nonneg (hcut0 : ∀ (p B : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1), 𝒜           (2 * Real.pi * ‖B.leadingCoeff‖ ^ 2) ≤ ∫⁻ z in lemniscate p, 𝒜           (‖B.eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) (p : ℂ[X]) (hp : p.Monic) (hnp : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (n : ℕ) (hn : 0 < n) (Q : ℂ → ℂ[X]) (U : Set ℂ) (h0 : 0 ∈ U)
    (hdeg : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
    (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹) (k : ℕ) :
    0 ≤ sourceCoefficientExcess p n Q k := by
  apply sub_nonneg.mpr
  have H := 𝔣                (polynomial_weighted_length_lt_top p
    (sourceSqrtCoefficient n Q k) hnp).ne
    ((sourceSqrtCoefficient_energy hcut0) p hp hnp hcv n hn Q U h0 hdeg hlead k)
  simpa only [𝔛                  (by positivity : 0 ≤
    2 * Real.pi * modelSourceCoefficient n k ^ 2)] using H
theorem sourceCoefficientExcess_zero (p : ℂ[X]) (n : ℕ) (Q : ℂ → ℂ[X]) :
    sourceCoefficientExcess p n Q 0 = (length p).toReal - 2 * Real.pi := by
  simp [sourceCoefficientExcess, sourceSqrtCoefficient, sourceSqrtJet,
    modelSourceCoefficient, length]
end EHP
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology Real BigOperators
namespace EHP
theorem measurable_analytic_taylor_coeff {X : Type*} [MeasurableSpace X]
    (J : X → ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β)) (k : ℕ) :
    Measurable (fun x => iteratedDeriv k (J x) 0 / (k.factorial : ℂ)) := by
  let r := R / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r < R := by dsimp [r]; linarith
  have hcircle (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) R := by
    apply (closedBall_subset_ball hrR)
    exact sphere_subset_closedBall (by simpa only [abs_of_pos hr] using
      (circleMap_mem_sphere' (0 : ℂ) r θ))
  have hnz (θ : ℝ) : circleMap 0 r θ ≠ 0 := by
    have H : ‖circleMap 0 r θ‖ = r := by
      simpa only [mem_sphere, dist_zero_right, abs_of_pos hr] using
        (circleMap_mem_sphere' (0 : ℂ) r θ)
    intro he
    rw [he, norm_zero] at H
    linarith
  let g : ℝ → X → ℂ := fun θ x => J x (circleMap 0 r θ) / circleMap 0 r θ ^ k
  have hg : Measurable (𝓜             g) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro x
      exact ((ha x).continuousOn.comp_continuous (continuous_circleMap 0 r) hcircle).div
        ((continuous_circleMap 0 r).pow k) (fun θ => pow_ne_zero k (hnz θ))
    · intro θ
      exact (hm _ (hcircle θ)).div_const _
  have havg : Measurable (fun x => 𝒢               (fun β => J x β / β ^ k) 0 r) := by
    simp only [𝒢              , intervalIntegral.integral_of_le (le_of_lt 𝓆           )]
    have hswap : StronglyMeasurable (𝓜             (fun x θ => g θ x)) := by
      exact (hg.comp measurable_swap).stronglyMeasurable
    exact hswap.integral_prod_right.measurable.const_smul _
  have he (x : X) := circle_cauchy_coefficient (J x) r hr
    ((ha x).mono (closedBall_subset_ball hrR)) k
  convert havg using 1
  funext x
  exact (he x).symm
theorem measurable_analytic_iterated_deriv {X : Type*} [MeasurableSpace X]
    (J : X → ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β)) (k : ℕ) :
    Measurable (fun x => iteratedDeriv k (J x) 0) := by
  have H := (measurable_analytic_taylor_coeff J R hR ha hm k).mul_const (k.factorial : ℂ)
  have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  simpa only [div_mul_cancel₀ _ hfac] using H
theorem measurable_normalized_sqrt_deriv {X : Type*} [MeasurableSpace X]
    (J H : X → ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β))
    (hH : ∀ x, AnalyticOnNhd ℂ (H x) (ball (0 : ℂ) R))
    (hH0 : ∀ x, H x 0 = 1)
    (hpow : ∀ x β, β ∈ ball (0 : ℂ) R → H x β ^ 2 = J x β) (m : ℕ) :
    Measurable (fun x => iteratedDeriv m (H x) 0) := by
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  induction m using 𝔢                    with
  | h m ih =>
    cases m with
    | zero => simpa only [iteratedDeriv_zero, hH0] using (measurable_const : Measurable (fun _ : X => (1 : ℂ)))
    | succ k =>
      have he (x : X) :
          iteratedDeriv (k + 1) (H x) 0 =
          (iteratedDeriv (k + 1) (J x) 0 -
            ∑ i ∈ 𝒳         k, ((k + 1).choose (i + 1) : ℂ) *
              iteratedDeriv (i + 1) (H x) 0 * iteratedDeriv (k + 1 - (i + 1)) (H x) 0) / 2 := by
        have heq : (H x * H x) =ᶠ[𝓝 (0 : ℂ)] J x := by
          filter_upwards [isOpen_ball.mem_nhds h0] with β hβ
          simpa only [Pi.mul_apply, ← pow_two] using hpow x β hβ
        have hmul := iteratedDeriv_mul (n := k + 1)
          ((hH x 0 h0).contDiffAt) ((hH x 0 h0).contDiffAt)
        rw [heq.iteratedDeriv_eq (k + 1), Ĕ                   , ē                    ] at hmul
        simp only [𝕇           , 𝔤        , 𝕐        , iteratedDeriv_zero,
          hH0, mul_one, one_mul, 𝔨                 , 𝕏        ] at hmul
        apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
        linear_combination -hmul
      have hm' : Measurable (fun x =>
          (iteratedDeriv (k + 1) (J x) 0 -
            ∑ i ∈ 𝒳         k, ((k + 1).choose (i + 1) : ℂ) *
              iteratedDeriv (i + 1) (H x) 0 * iteratedDeriv (k + 1 - (i + 1)) (H x) 0) / 2) := by
        apply Measurable.div_const
        apply (measurable_analytic_iterated_deriv J R hR ha hm (k + 1)).sub
        apply ě                   
        intro i hi
        have hi' : i < k := 𝓌.mp             hi
        exact ((ih (i + 1) (by omega)).const_mul _).mul (ih (k + 1 - (i + 1)) (by omega))
      convert hm' using 1
      funext x
      exact he x
end EHP
end
section
open Complex Metric Set MeasureTheory Filter
open scoped Topology Real BigOperators ENNReal NNReal
namespace EHP
theorem ofReal_circleAverage_norm (f : ℂ → ℂ) (r : ℝ)
    (hc : Continuous (fun θ => f (circleMap 0 r θ))) :
    𝒜           (𝒢               (fun β => ‖f β‖) 0 r) =
      (𝒜           (2 * Real.pi))⁻¹ *
        ∫⁻ θ in Ioc 0 (2 * Real.pi), 𝒜           ‖f (circleMap 0 r θ)‖ := by
  rw [𝒢              , smul_eq_mul, 𝒰               (inv_nonneg.mpr 𝓆.le           ), 𝔉                      𝓆           ,
    intervalIntegral.integral_of_le 𝓆.le           ,
    ofReal_integral_eq_lintegral_ofReal (hc.norm.intervalIntegrable 0 (2 * Real.pi)).1]
  exact 𝓬                        (fun θ => norm_nonneg _)
theorem integrated_normalized_sqrt_parseval {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (J H : X → ℂ → ℂ) (R r : ℝ)
    (hr : 0 < r) (hrR : r < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β))
    (hH : ∀ x, AnalyticOnNhd ℂ (H x) (ball (0 : ℂ) R))
    (hH0 : ∀ x, H x 0 = 1)
    (hpow : ∀ x β, β ∈ ball (0 : ℂ) R → H x β ^ 2 = J x β) :
    (𝒜           (2 * Real.pi))⁻¹ *
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ∫⁻ x, 𝒜           ‖J x (circleMap 0 r θ)‖ ∂μ =
    ∑' k : ℕ, 𝒜           (r ^ (2 * k)) *
      ∫⁻ x, 𝒜           (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2) ∂μ := by
  have hR : 0 < R := hr.trans hrR
  have hcircle (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) R := by
    apply (closedBall_subset_ball hrR)
    exact sphere_subset_closedBall (by simpa only [abs_of_pos hr] using
      (circleMap_mem_sphere' (0 : ℂ) r θ))
  have hcont (x : X) : Continuous (fun θ => J x (circleMap 0 r θ)) :=
    (ha x).continuousOn.comp_continuous (continuous_circleMap 0 r) hcircle
  have hjoint : Measurable (𝓜             (fun θ x => J x (circleMap 0 r θ))) :=
    measurable_uncurry_of_continuous_of_measurable hcont (fun θ => hm _ (hcircle θ))
  have hmcoeff (k : ℕ) : Measurable
      (fun x => 𝒜           (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2)) :=
    (((measurable_normalized_sqrt_deriv J H R hR ha hm hH hH0 hpow k).div_const _).norm.pow_const 2).ennreal_ofReal
  have hsum (x : X) :
      𝒜           (𝒢               (fun β => ‖J x β‖) 0 r) =
        ∑' k : ℕ, 𝒜          
          (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k)) := by
    have hs := square_root_circle_parseval (J x) (H x) R r hr hrR (hH x) (hpow x)
    rw [← hs.tsum_eq]
    exact 𝖉                          (fun k => by positivity) hs.summable
  rw [lintegral_lintegral_swap hjoint.norm.ennreal_ofReal.aemeasurable]
  rw [← lintegral_const_mul' _ _ (by
    exact 𝖒.mpr               (ne_of_gt (𝓗.mpr               𝓆           )))]
  calc
    _ = ∫⁻ x, 𝒜           (𝒢               (fun β => ‖J x β‖) 0 r) ∂μ := by
      apply lintegral_congr
      intro x
      exact (ofReal_circleAverage_norm (J x) r (hcont x)).symm
    _ = ∫⁻ x, ∑' k : ℕ, 𝒜           (r ^ (2 * k)) * 𝒜           (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2) ∂μ := by
      apply lintegral_congr
      intro x
      rw [hsum x]
      apply tsum_congr
      intro k
      rw [𝒰               (sq_nonneg _), mul_comm]
    _ = ∑' k : ℕ, 𝒜           (r ^ (2 * k)) *
        ∫⁻ x, 𝒜           (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2) ∂μ := by
      rw [lintegral_tsum (fun k => ((hmcoeff k).const_mul _).aemeasurable)]
      apply tsum_congr
      intro k
      exact lintegral_const_mul _ (hmcoeff k)
end EHP
end
section
open Polynomial Metric Set MeasureTheory
open scoped ENNReal NNReal
namespace EHP
theorem source_flow_lemniscate_image (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (hinj : ∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
    Φ β '' lemniscate (F 0) = (F β).eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1) := by
  have hfib (v : ℂ) (hv : ‖v‖ = 1) :
      Φ β '' {z | (F 0).eval z = v} = {z | (F β).eval z = mobius β v} := by
    apply image_fiber_of_roots_map
    · rw [(hF 0 (mem_ball_self hR)).2]; omega
    · rw [(hF β hβ).2]; omega
    · exact mobius_source_fiber_roots n hn F R hR Φ hF hder hΦ0 hΦ hcomp hinj β hβ v
        (by simpa only [hv, mul_one] using hR1)
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hv : ‖(F 0).eval z‖ = 1 := hz
    refine ⟨(F 0).eval z, by simpa only [mem_sphere, dist_zero_right] using hv, ?_⟩
    exact (hcomp z (by simpa only [hv, mul_one] using hR1) β hβ).symm
  · rintro ⟨v, hv, heq⟩
    have hv' : ‖v‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hv
    have hw : w ∈ {z | (F β).eval z = mobius β v} := heq.symm
    rw [← hfib v hv'] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    refine ⟨z, ?_, rfl⟩
    change ‖(F 0).eval z‖ = 1
    rw [show (F 0).eval z = v from hz, hv']
theorem source_flow_length_formula (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (hanalytic : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (hinj : ∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
    μH[1] ((F β).eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1)) =
      ∫⁻ z in lemniscate (F 0), (‖deriv (Φ β) z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
  rw [← source_flow_lemniscate_image n hn F R hR hR1 Φ hF hder hΦ0 hΦ hcomp hinj β hβ]
  have hdom (z : ℂ) (hz : z ∈ lemniscate (F 0)) : R * ‖(F 0).eval z‖ < 1 := by
    rw [show ‖(F 0).eval z‖ = 1 from hz, mul_one]
    exact hR1
  apply lemniscate_image_length (F 0) (by rw [(hF 0 (mem_ball_self hR)).2]; omega)
    (Φ β) (deriv (Φ β)) ((hinj β hβ).mono hdom)
  · intro z hz
    exact (hanalytic β hβ z (hdom z hz)).hasStrictDerivAt
  · intro z hz
    exact source_family_derivative_ne_zero n hn F R hR Φ hF hder hΦ0 hΦ hcomp
      hanalytic β z hβ (hdom z hz)
end EHP
end
section
open Complex Polynomial Metric Set MeasureTheory Filter
open scoped Topology Real BigOperators ENNReal NNReal
namespace EHP
theorem source_averaged_length_parseval (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (han : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (hinj : ∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1}) :
    ∃ H : lemniscate (F 0) → ℂ → ℂ,
      (∀ z, H z 0 = 1) ∧
      (∀ z, AnalyticOnNhd ℂ (H z) (ball (0 : ℂ) R)) ∧
      (∀ z β, β ∈ ball (0 : ℂ) R → H z β ^ 2 = deriv (Φ β) z) ∧
      (∀ z, deriv (H z) 0 = (deformationQuotient (F 0)).derivative.eval (z : ℂ) / 2) ∧
      (∀ k : ℕ, Measurable (fun z => iteratedDeriv k (H z) 0 / (k.factorial : ℂ))) ∧
      (∀ r : ℝ, 0 < r → r < R →
        (𝒜           (2 * Real.pi))⁻¹ *
          ∫⁻ θ in Ioc 0 (2 * Real.pi),
            μH[1] ((F (circleMap 0 r θ)).eval ⁻¹'
              (mobius (circleMap 0 r θ) '' sphere (0 : ℂ) 1)) =
        ∑' k : ℕ, 𝒜           (r ^ (2 * k)) *
          ∫⁻ z : lemniscate (F 0), 𝒜           (‖iteratedDeriv k (H z) 0 / (k.factorial : ℂ)‖ ^ 2)
            ∂((μH[1] : Measure ℂ).comap Subtype.val)) := by
  have hdom (z : lemniscate (F 0)) : R * ‖(F 0).eval (z : ℂ)‖ < 1 := by
    rw [show ‖(F 0).eval (z : ℂ)‖ = 1 from z.property, mul_one]
    exact hR1
  choose H hH0 hHa hpow hParseval hfirst using
    (fun z : lemniscate (F 0) =>
      source_parameter_parseval n hn F R hR Φ hF hder hΦ0 hΦ hcomp han z (hdom z))
  let J : lemniscate (F 0) → ℂ → ℂ := fun z β => deriv (Φ β) z
  have hJa (z : lemniscate (F 0)) : AnalyticOnNhd ℂ (J z) (ball (0 : ℂ) R) :=
    source_jacobian_analyticOnNhd n hn F R Φ hF hder hΦ hcomp han z (hdom z)
  have hJm (β : ℂ) (_hβ : β ∈ ball (0 : ℂ) R) : Measurable (fun z => J z β) :=
    (measurable_deriv (Φ β)).comp measurable_subtype_coe
  have hmcoeff (k : ℕ) : Measurable (fun z => iteratedDeriv k (H z) 0 / (k.factorial : ℂ)) :=
    (measurable_normalized_sqrt_deriv J H R hR hJa hJm hHa hH0 hpow k).div_const _
  refine ⟨H, hH0, hHa, hpow, hfirst, hmcoeff, ?_⟩
  have hn0 : 0 < (F 0).natDegree := by rw [(hF 0 (mem_ball_self hR)).2]; omega
  have hs : MeasurableSet (lemniscate (F 0)) := (isCompact_lemniscate (F 0) hn0).measurableSet
  let μ : Measure (lemniscate (F 0)) := (μH[1] : Measure ℂ).comap Subtype.val
  have hμfinite : μ univ < ∞ := by
    rw [show μ univ = (μH[1] : Measure ℂ) (Subtype.val '' (univ : Set (lemniscate (F 0)))) from
      comap_subtype_coe_apply hs _ univ]
    simpa only [image_univ, Subtype.range_coe, length] using length_lt_top (F 0) hn0
  letI : IsFiniteMeasure μ := ⟨hμfinite⟩
  intro r hr hrR
  have hcircle (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) R := by
    apply (closedBall_subset_ball hrR)
    exact sphere_subset_closedBall (by simpa only [abs_of_pos hr] using
      (circleMap_mem_sphere' (0 : ℂ) r θ))
  have hl (θ : ℝ) :
      μH[1] ((F (circleMap 0 r θ)).eval ⁻¹'
        (mobius (circleMap 0 r θ) '' sphere (0 : ℂ) 1)) =
      ∫⁻ z : lemniscate (F 0), 𝒜           ‖J z (circleMap 0 r θ)‖ ∂μ := by
    rw [source_flow_length_formula n hn F R hR hR1 Φ hF hder hΦ0 hΦ hcomp han hinj
      _ (hcircle θ)]
    dsimp only [J, μ]
    simpa only [← coe_nnnorm, 𝖌                     ] using!
      (lintegral_subtype_comap (μ := (μH[1] : Measure ℂ)) hs
        (fun z : ℂ => 𝒜           ‖deriv (Φ (circleMap 0 r θ)) z‖)).symm
  have HP := integrated_normalized_sqrt_parseval μ J H R r hr hrR hJa hJm hHa hH0 hpow
  rw [← HP]
  congr 1
  apply lintegral_congr
  exact hl
end EHP
end
section
open Polynomial Metric Set MeasureTheory Complex
open scoped Topology ENNReal
namespace EHP
theorem source_polynomial_coefficient_parseval (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (han : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (hinj : ∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (r : ℝ) (hr : 0 < r) (hrR : r < R) :
    (𝒜           (2 * Real.pi))⁻¹ *
      ∫⁻ θ in Ioc 0 (2 * Real.pi),
        μH[1] ((F (circleMap 0 r θ)).eval ⁻¹'
          (mobius (circleMap 0 r θ) '' sphere (0 : ℂ) 1)) =
    ∑' k : ℕ, 𝒜           (r ^ (2 * k)) *
      ∫⁻ z in lemniscate (F 0), 𝒜          
        (‖(sourceSqrtCoefficient n (fun β => deformationQuotient (F β)) k).eval z‖ ^ 2)
        ∂(μH[1] : Measure ℂ) := by
  obtain ⟨H, hH0, hHa, hpow, _hfirst, _hcoeff, hP⟩ :=
    source_averaged_length_parseval n hn F R hR hR1 Φ hF hder hΦ0 hΦ hcomp han hinj
  rw [hP r hr hrR]
  apply tsum_congr
  intro k
  congr 1
  have hs : MeasurableSet (lemniscate (F 0)) := (isClosed_lemniscate (F 0)).measurableSet
  calc
    _ = ∫⁻ z : lemniscate (F 0), 𝒜          
        (‖(sourceSqrtCoefficient n (fun β => deformationQuotient (F β)) k).eval (z : ℂ)‖ ^ 2)
        ∂((μH[1] : Measure ℂ).comap Subtype.val) := by
      apply lintegral_congr
      intro z
      have hz : R * ‖(F 0).eval (z : ℂ)‖ < 1 := by
        rw [show ‖(F 0).eval (z : ℂ)‖ = 1 from z.property, mul_one]
        exact hR1
      rw [source_square_root_coefficient n hn F R hR Φ hF hder hΦ0 hΦ hcomp han
        z hz (H z) (hH0 z) (hHa z) (hpow z) k]
    _ = _ := by
      simpa only using! (lintegral_subtype_comap (μ := (μH[1] : Measure ℂ)) hs
        (fun z : ℂ => 𝒜          
          (‖(sourceSqrtCoefficient n (fun β => deformationQuotient (F β)) k).eval z‖ ^ 2)))
end EHP
end
section
open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal
namespace EHP
theorem lintegral_unitCircle_Ioc (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ξ in sphere (0 : ℂ) 1, g ξ ∂(μH[1] : Measure ℂ) =
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), g (circleMap 0 1 θ) := by
  letI : Fact (0 < 2 * Real.pi) := ⟨𝓆           ⟩
  rw [lintegral_unitCircle g hg, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  let G : Real.Angle → ℝ≥0∞ := fun θ => g (θ.toCircle : ℂ)
  have H₀ := AddCircle.lintegral_preimage (2 * Real.pi) 0 G
  have Hπ := AddCircle.lintegral_preimage (2 * Real.pi) (-Real.pi) G
  have H := Hπ.trans H₀.symm
  simpa only [G, Real.Angle.toCircle_coe, Circle.coe_exp, circleMap, zero_add, 𝒵              , one_mul, show -Real.pi + 2 * Real.pi = Real.pi by ring] using! H
def unitCircleProbability : Measure ℂ :=
  (𝒜           (2 * Real.pi))⁻¹ • (μH[1] : Measure ℂ).restrict (sphere (0 : ℂ) 1)
theorem unitCircle_measure : μH[1] (sphere (0 : ℂ) 1) = 𝒜           (2 * Real.pi) := by
  have H := lintegral_unitCircle_Ioc (fun _ => (1 : ℝ≥0∞)) measurable_const
  simpa only [setLIntegral_const, one_mul, 𝕃           , sub_zero] using H
instance unitCircleProbability_isProbabilityMeasure : IsProbabilityMeasure unitCircleProbability := by
  constructor
  rw [unitCircleProbability, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    unitCircle_measure, 𝓄                  
      (ne_of_gt (𝓗.mpr               𝓆           )) 𝒪                 ]
theorem lintegral_unitCircleProbability (g : ℂ → ℝ≥0∞) :
    ∫⁻ ξ, g ξ ∂unitCircleProbability = (𝒜           (2 * Real.pi))⁻¹ *
      ∫⁻ ξ in sphere (0 : ℂ) 1, g ξ ∂(μH[1] : Measure ℂ) := by
  rw [unitCircleProbability, lintegral_smul_measure, smul_eq_mul]
theorem map_circleMap_angular_volume :
    Measure.map (circleMap (0 : ℂ) 1) (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) =
      (μH[1] : Measure ℂ).restrict (sphere (0 : ℂ) 1) := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg (continuous_circleMap 0 1).measurable]
  exact (lintegral_unitCircle_Ioc g hg).symm
theorem lintegral_unitCircle_Ioc_ae (g : ℂ → ℝ≥0∞)
    (hg : AEMeasurable g ((μH[1] : Measure ℂ).restrict (sphere (0 : ℂ) 1))) :
    ∫⁻ ξ in sphere (0 : ℂ) 1, g ξ ∂(μH[1] : Measure ℂ) =
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), g (circleMap 0 1 θ) := by
  rw [← map_circleMap_angular_volume] at hg ⊢
  exact lintegral_map' hg (continuous_circleMap 0 1).measurable.aemeasurable
theorem lintegral_unitCircleProbability_angle_ae (g : ℂ → ℝ≥0∞)
    (hg : AEMeasurable g ((μH[1] : Measure ℂ).restrict (sphere (0 : ℂ) 1))) :
    ∫⁻ ξ, g ξ ∂unitCircleProbability = (𝒜           (2 * Real.pi))⁻¹ *
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), g (circleMap 0 1 θ) := by
  rw [lintegral_unitCircleProbability, lintegral_unitCircle_Ioc_ae g hg]
end EHP
end
section
open Metric Set
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end EHP
end
section
open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal ComplexConjugate
namespace EHP
theorem unit_mul_conj (ξ : ℂ) (hξ : ‖ξ‖ = 1) : ξ * conj ξ = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, hξ]
  norm_num
end EHP
end
section
open Polynomial Set MeasureTheory
namespace EHP
theorem continuousOn_length_of_coefficients {X : Type*} [TopologicalSpace X]
    (P : X → ℂ[X]) (S : Set X) (n : ℕ) (hn : 0 < n)
    (hp : ∀ x ∈ S, (P x).Monic) (hd : ∀ x ∈ S, (P x).natDegree = n)
    (hc : ∀ j : ℕ, ContinuousOn (fun x => (P x).coeff j) S) :
    ContinuousOn (fun x => length (P x)) S := by
  have ha : ContinuousOn (fun x => 𝒡            n (P x)) S :=
    continuousOn_pi.mpr (fun j => hc j)
  have H := (continuous_length_coefficients n hn).comp_continuousOn ha
  apply H.congr
  intro x hx
  have he := monicFromCoefficients_toFn (P x) (hp x hx)
  rw [hd x hx] at he
  change length (P x) = length (monicFromCoefficients n (𝒡            n (P x)))
  rw [he]
end EHP
end
section
open Polynomial Complex Metric Set MeasureTheory
open scoped ENNReal NNReal
namespace EHP
theorem normalized_mobius_flow_spec (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) 1) :
    let q := circleNormalizedPolynomial (F β) β (circleNormalizationScale n β)
    q.Monic ∧ q.natDegree = n ∧ IsCentered q ∧
      ∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖ = 1 := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hnorm : ‖β‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hβ
  obtain ⟨ha, hpow⟩ := circleNormalizationScale_spec n (by omega) β hnorm
  dsimp only
  refine ⟨circleNormalizedPolynomial_monic (F β) (hF β hβ).1
      (by rw [(hF β hβ).2.1]; omega) β _ ha.ne',
    (circleNormalizedPolynomial_natDegree (F β) β _ ha.ne').trans (hF β hβ).2.1,
    circleNormalizedPolynomial_centered (F β) (hF β hβ).2.2
      (by rw [(hF β hβ).2.1]; exact hn) β _ ha.ne', ?_⟩
  rw [← (hF β hβ).2.1]
  apply circleNormalizedPolynomial_critical_on_unit_circle (F β)
    (by rw [(hF β hβ).2.1]; omega) β hnorm
  intro ζ hζ
  obtain ⟨w, hw, he⟩ := critical_value_of_mobius_flow n hn F (ball (0 : ℂ) 1)
    isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected h0
    (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) (hF 0 h0).2.2 hder
    (fun t ht w hw => mobius_denominator_ne_zero (by simpa using ht)
      (hcv w ((mem_roots (derivative_ne_zero.mpr (by rw [(hF 0 h0).2.1]; omega))).mp hw)).le)
    β hβ ζ hζ
  refine ⟨(F 0).eval w, ?_, he.symm⟩
  simpa only [mem_sphere, dist_zero_right] using hcv w hw
theorem circleNormalizationScale_circleMap (n : ℕ) (r θ : ℝ) (hr : 0 ≤ r) :
    circleNormalizationScale n (circleMap 0 r θ) =
      (1 - r ^ 2) ^ ((n : ℝ)⁻¹) := by
  have hm : ‖circleMap 0 r θ‖ = r := by
    simpa only [mem_sphere, dist_zero_right, abs_of_nonneg hr] using
      (circleMap_mem_sphere' (0 : ℂ) r θ)
  simp only [circleNormalizationScale, hm]
theorem normalized_angular_average (n : ℕ) (hn : 0 < n) (F : ℂ → ℂ[X])
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (hd : ∀ θ : ℝ, (F (circleMap 0 r θ)).natDegree = n) :
    (𝒜           (2 * Real.pi))⁻¹ *
      ∫⁻ θ in Ioc 0 (2 * Real.pi),
        length (circleNormalizedPolynomial (F (circleMap 0 r θ)) (circleMap 0 r θ)
          (circleNormalizationScale n (circleMap 0 r θ))) = 𝒜           ((1 - r ^ 2) ^ ((n : ℝ)⁻¹)) *
      ((𝒜           (2 * Real.pi))⁻¹ *
        ∫⁻ θ in Ioc 0 (2 * Real.pi), μH[1]
          ((F (circleMap 0 r θ)).eval ⁻¹' (mobius (circleMap 0 r θ) '' sphere (0 : ℂ) 1))) := by
  have hnorm (θ : ℝ) : ‖circleMap 0 r θ‖ = r := by
    simpa only [mem_sphere, dist_zero_right, abs_of_nonneg hr] using
      (circleMap_mem_sphere' (0 : ℂ) r θ)
  have he (θ : ℝ) :
      length (circleNormalizedPolynomial (F (circleMap 0 r θ)) (circleMap 0 r θ)
        (circleNormalizationScale n (circleMap 0 r θ))) = 𝒜           ((1 - r ^ 2) ^ ((n : ℝ)⁻¹)) * μH[1]
        ((F (circleMap 0 r θ)).eval ⁻¹' (mobius (circleMap 0 r θ) '' sphere (0 : ℂ) 1)) := by
    obtain ⟨ha, hpow⟩ := circleNormalizationScale_spec n hn (circleMap 0 r θ)
      (by rw [hnorm]; exact hr1)
    rw [circleNormalizedPolynomial_length _ _ (by rw [hnorm]; exact hr1) _ ha
      (by rw [hd θ]; exact hpow), circleNormalizationScale_circleMap n r θ hr]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ 𝒪                 ]
  exact mul_left_comm _ _ _
end EHP
end
section
open Polynomial Complex Metric Set MeasureTheory
open scoped ENNReal NNReal
namespace EHP
theorem circleNormalizedPolynomial_coeff (p : ℂ[X]) (β : ℂ) (a : ℝ) (j : ℕ) :
    (circleNormalizedPolynomial p β a).coeff j =
      (a : ℂ) ^ p.natDegree * ((a : ℂ)⁻¹ ^ j * p.coeff j) -
        if j = 0 then star β else 0 := by
  simp only [circleNormalizedPolynomial, affineNormalizedPolynomial, map_zero, add_zero,
    coeff_sub, coeff_C_mul, comp_C_mul_X_coeff, inv_pow, inv_inv, coeff_C]
  ring
theorem continuousOn_normalized_mobius_length (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    ContinuousOn (fun ξ : ℂ => length
      (circleNormalizedPolynomial (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ)
        (circleNormalizationScale n ((r : ℂ) * ξ)))) (sphere (0 : ℂ) 1) := by
  let a : ℝ := (1 - r ^ 2) ^ ((n : ℝ)⁻¹)
  have hnorm (ξ : ℂ) (hξ : ξ ∈ sphere (0 : ℂ) 1) : ‖(r : ℂ) * ξ‖ = r := by
    rw [norm_mul, norm_real, 𝒩            , abs_of_nonneg hr,
      show ‖ξ‖ = 1 from by simpa only [mem_sphere, dist_zero_right] using hξ, mul_one]
  have hβ (ξ : ℂ) (hξ : ξ ∈ sphere (0 : ℂ) 1) : (r : ℂ) * ξ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, hnorm ξ hξ] using hr1
  have hscale (ξ : ℂ) (hξ : ξ ∈ sphere (0 : ℂ) 1) :
      circleNormalizationScale n ((r : ℂ) * ξ) = a := by
    simp only [circleNormalizationScale, hnorm ξ hξ, a]
  have hspec (ξ : ℂ) (hξ : ξ ∈ sphere (0 : ℂ) 1) :=
    normalized_mobius_flow_spec n hn F hF hder hcv _ (hβ ξ hξ)
  apply continuousOn_length_of_coefficients _ _ n (by omega)
    (fun ξ hξ => (hspec ξ hξ).1) (fun ξ hξ => (hspec ξ hξ).2.1)
  intro j
  have hcF : ContinuousOn (fun ξ : ℂ => (F ((r : ℂ) * ξ)).coeff j) (sphere (0 : ℂ) 1) :=
    (show ContinuousOn (fun β => (F β).coeff j) (ball (0 : ℂ) 1) from
      fun β h => (hder j β h).continuousAt.continuousWithinAt).comp
      (continuous_const.mul continuous_id).continuousOn hβ
  have hc : ContinuousOn (fun ξ : ℂ =>
      (a : ℂ) ^ n * ((a : ℂ)⁻¹ ^ j * (F ((r : ℂ) * ξ)).coeff j) -
        if j = 0 then star ((r : ℂ) * ξ) else 0) (sphere (0 : ℂ) 1) := by
    split_ifs <;> fun_prop
  apply hc.congr
  intro ξ hξ
  dsimp only
  rw [circleNormalizedPolynomial_coeff, hscale ξ hξ, (hF _ (hβ ξ hξ)).2.1]
theorem aemeasurable_normalized_mobius_length (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    AEMeasurable (fun ξ : ℂ => length
      (circleNormalizedPolynomial (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ)
        (circleNormalizationScale n ((r : ℂ) * ξ))))
      ((μH[1] : Measure ℂ).restrict (sphere (0 : ℂ) 1)) :=
  (continuousOn_normalized_mobius_length n hn F hF hder hcv r hr hr1).aemeasurable
    isClosed_sphere.measurableSet
end EHP
end
section
open Polynomial MeasureTheory Set Metric
open scoped ENNReal NNReal
namespace EHP
theorem norm_eval_eq_root_distance_product (p : ℂ[X]) (hp : p.Monic) (z : ℂ) :
    ‖p.eval z‖ = (p.roots.map (fun a => ‖z - a‖)).prod := by
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hp]
  have he := map_multiset_prod (normHom : ℂ →*₀ ℝ) (p.roots.map (z - ·))
  simpa only [𝓺            , 𝓶             , normHom_apply] using he
theorem pow_le_root_distance_product (s : Multiset ℂ) (z : ℂ) (r : ℝ)
    (hr : 0 ≤ r) (hs : ∀ a ∈ s, r ≤ ‖z - a‖) :
    r ^ s.card ≤ (s.map (fun a => ‖z - a‖)).prod := by
  induction s using 𝔘                  with
  | empty => simp
  | @cons a s ih =>
    simp only [𝕺              , 𝓵             , 𝓰              , pow_succ]
    rw [mul_comm (r ^ s.card) r]
    exact mul_le_mul (hs a (𝔒                   _ _))
      (ih (fun b hb => hs b (𝔈                     hb)))
      (pow_nonneg hr _) (norm_nonneg _)
theorem lemniscate_root_disk_cover_of_separated_roots
    (p : ℂ[X]) (hp : p.Monic) (r : ℝ) (hr : 0 < r) (a b : ℂ)
    (ha : a ∈ p.roots) (hb : b ∈ p.roots)
    (hab : 2 / r ^ (p.natDegree - 1) < ‖a - b‖) :
    lemniscate p ⊆ ⋃ c ∈ p.roots.toFinset, closedBall c r := by
  classical
  intro z hz
  by_contra hnot
  have hdist (c : ℂ) (hc : c ∈ p.roots) : r < ‖z - c‖ := by
    apply lt_of_not_ge
    intro hd
    apply hnot
    exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr
      ⟨𝒭.mpr                  hc, by simpa only [mem_closedBall, dist_eq_norm] using hd⟩⟩
  have hpow : 0 < r ^ (p.natDegree - 1) := pow_pos hr _
  have hfar : ∃ c ∈ p.roots, (r ^ (p.natDegree - 1))⁻¹ < ‖z - c‖ := by
    by_contra H
    push Not at H
    have htriangle : ‖a - b‖ ≤ ‖z - a‖ + ‖z - b‖ := by
      simpa only [dist_eq_norm, norm_sub_rev] using dist_triangle a z b
    have ha' := H a ha
    have hb' := H b hb
    rw [div_eq_mul_inv] at hab
    linarith
  obtain ⟨c, hc, hfar⟩ := hfar
  have hrest := pow_le_root_distance_product (p.roots.erase c) z r hr.le
    (fun d hd => (hdist d (𝕩                      hd)).le)
  rw [𝕸                       hc,
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots] at hrest
  have hprod : ‖p.eval z‖ = ‖z - c‖ *
      ((p.roots.erase c).map (fun d => ‖z - d‖)).prod := by
    rw [norm_eval_eq_root_distance_product p hp]
    conv_lhs => rw [← 𝕷                hc, 𝓵             , 𝓰              ]
  have hlarge : 1 < ‖z - c‖ * r ^ (p.natDegree - 1) := by
    have H := (mul_lt_mul_iff_right₀ hpow).mpr hfar
    simpa only [mul_inv_cancel₀ hpow.ne', mul_comm] using H
  have hle := mul_le_mul_of_nonneg_left hrest (norm_nonneg (z - c))
  have hz' : ‖p.eval z‖ = 1 := hz
  rw [← hprod, hz'] at hle
  exact (not_lt_of_ge hle) hlarge
theorem length_le_of_root_disk_cover (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (r : ℝ) (hr : 0 ≤ r)
    (hcover : lemniscate p ⊆ ⋃ c ∈ p.roots.toFinset, closedBall c r) :
    length p ≤ 𝒜           (2 * Real.pi * p.natDegree ^ 2 * r) := by
  classical
  have hcover' : lemniscate p ⊆
      ⋃ c ∈ p.roots.toFinset, lemniscate p ∩ closedBall c r := by
    intro z hz
    obtain ⟨c, hc⟩ := mem_iUnion.mp (hcover hz)
    obtain ⟨hc, hzball⟩ := mem_iUnion.mp hc
    exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hc, hz, hzball⟩⟩
  have hcard : p.roots.toFinset.card ≤ p.natDegree := by
    exact (𝔇                      _).trans (card_roots' p)
  calc
    length p ≤ μH[1] (⋃ c ∈ p.roots.toFinset, lemniscate p ∩ closedBall c r) :=
      measure_mono hcover'
    _ ≤ ∑ c ∈ p.roots.toFinset, μH[1] (lemniscate p ∩ closedBall c r) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _c ∈ p.roots.toFinset, 𝒜           (2 * Real.pi * p.natDegree * r) := ė                (fun c _ => lemniscate_length_in_closedBall p hp hn c r hr)
    _ ≤ (p.natDegree : ℝ≥0∞) * 𝒜           (2 * Real.pi * p.natDegree * r) := by
      simp only [Ę              , nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) zero_le
    _ = _ := by
      rw [show (p.natDegree : ℝ≥0∞) = 𝒜           (p.natDegree : ℝ) by simp,
        ← 𝒰               (by positivity)]
      congr 1
      ring
theorem length_le_of_separated_roots (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (r : ℝ) (hr : 0 < r) (a b : ℂ)
    (ha : a ∈ p.roots) (hb : b ∈ p.roots)
    (hab : 2 / r ^ (p.natDegree - 1) < ‖a - b‖) :
    length p ≤ 𝒜           (2 * Real.pi * p.natDegree ^ 2 * r) :=
  length_le_of_root_disk_cover p hp hn r hr.le
    (lemniscate_root_disk_cover_of_separated_roots p hp r hr a b ha hb hab)
end EHP
end
section
open Polynomial MeasureTheory Set Metric
open scoped ENNReal NNReal
namespace EHP
theorem root_norm_le_of_centered_diameter (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hc : IsCentered p) (D : ℝ)
    (hD : ∀ a ∈ p.roots, ∀ b ∈ p.roots, ‖a - b‖ ≤ D) :
    ∀ a ∈ p.roots, ‖a‖ ≤ D := by
  intro a ha
  have hsum := (isCentered_iff_sum_roots p hp hn).mp hc
  have he : (p.roots.map (fun b => a - b)).sum = (p.natDegree : ℂ) * a := by
    change (p.roots.map (fun b => (fun _ : ℂ => a) b - id b)).sum = _
    rw [𝔚                ]
    simp only [id_eq, 𝔝               , 𝔑                  , 𝔩            , hsum, sub_zero, nsmul_eq_mul,
      ← (IsAlgClosed.splits p).natDegree_eq_card_roots]
  have hle := (norm_multiset_sum_le (p.roots.map (fun b => a - b))).trans
    (𝕣                       _ D (by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := 𝓊.mp             hx
      obtain ⟨c, hc, rfl⟩ := 𝓊.mp             hb
      exact hD a ha c hc))
  rw [he] at hle
  simp only [norm_mul, norm_natCast, 𝔦             ,
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots, nsmul_eq_mul] at hle
  have hpos : (0 : ℝ) < p.natDegree := by exact_mod_cast hn
  nlinarith
theorem length_superlevel_bounded (n : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) →
      𝒜           δ ≤ length (monicFromCoefficients n a) → ‖a‖ ≤ B := by
  let r := δ / (4 * Real.pi * (n : ℝ) ^ 2)
  let D := 2 / r ^ (n - 1)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 < r := by dsimp [r]; positivity
  have he : 2 * Real.pi * (n : ℝ) ^ 2 * r = δ / 2 := by
    dsimp [r]
    field_simp
    ring
  refine ⟨max D 1 ^ n * n.choose (n / 2), ?_⟩
  intro a hc hlen
  let p := monicFromCoefficients n a
  have hp : p.Monic := monicFromCoefficients_monic n a
  have hd : p.natDegree = n := monicFromCoefficients_natDegree n a
  have hdiam : ∀ z ∈ p.roots, ∀ w ∈ p.roots, ‖z - w‖ ≤ D := by
    intro z hz w hw
    by_contra hnot
    have hlarge : 2 / r ^ (p.natDegree - 1) < ‖z - w‖ := by
      simpa only [hd] using lt_of_not_ge hnot
    have hle := length_le_of_separated_roots p hp (by omega) r hr z w hz hw hlarge
    rw [hd, he] at hle
    have hbad := hlen.trans hle
    have hreal : δ ≤ δ / 2 := (𝖋                         (by positivity)).mp hbad
    linarith
  have hroots := root_norm_le_of_centered_diameter p hp (by omega) hc D hdiam
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have hb := coeff_bdd_of_roots_le (RingHom.id ℂ) hp
    (by simpa only [𝓯             ] using IsAlgClosed.splits p)
    (show p.natDegree ≤ n by omega)
    (by simpa only [𝓯             ] using hroots) j.val
  simpa only [p, 𝓯             , monicFromCoefficients_coeff_low] using hb
end EHP
end
section
open Polynomial MeasureTheory Set Filter Metric
open scoped Topology ENNReal
namespace EHP
theorem upperSemicontinuous_length_coefficients (n : ℕ) (hn : 0 < n) :
    UpperSemicontinuous (fun a : Fin n → ℂ => length (monicFromCoefficients n a)) := by
  apply upperSemicontinuous_iff_isClosed_preimage.mpr
  intro y
  apply isSeqClosed_iff_isClosed.mp
  intro a v ha hv
  have H := limsup_length_le_of_coeff_tendsto
    (fun k => monicFromCoefficients n (a k)) (monicFromCoefficients n v)
    (monicFromCoefficients_monic n v) (by rwa [monicFromCoefficients_natDegree])
    (fun k => monicFromCoefficients_monic n (a k))
    (fun k => by simp only [monicFromCoefficients_natDegree])
    (fun j => (continuous_monicFromCoefficients_coeff n j).tendsto v |>.comp hv)
  have hle : ∀ k, y ≤ length (monicFromCoefficients n (a k)) := ha
  exact (le_limsup_of_frequently_le (Eventually.of_forall hle).frequently).trans H
theorem isClosed_centered_coefficients (n : ℕ) (hn : 0 < n) :
    IsClosed {a : Fin n → ℂ | IsCentered (monicFromCoefficients n a)} := by
  have heq : {a : Fin n → ℂ | IsCentered (monicFromCoefficients n a)} =
      {a | a ⟨n - 1, by omega⟩ = 0} := by
    ext a
    exact monicFromCoefficients_centered n hn a
  rw [heq]
  exact isClosed_eq (continuous_apply _) continuous_const
theorem exists_centered_length_maximizer (n : ℕ) (hn : 0 < n) :
    ∃ a : Fin n → ℂ, IsCentered (monicFromCoefficients n a) ∧
      ∀ b : Fin n → ℂ, IsCentered (monicFromCoefficients n b) →
        length (monicFromCoefficients n b) ≤ length (monicFromCoefficients n a) := by
  let f : (Fin n → ℂ) → ℝ≥0∞ := fun a => length (monicFromCoefficients n a)
  have hf := upperSemicontinuous_length_coefficients n hn
  let δ := (f 0).toReal
  have hdegree : 0 < (monicFromCoefficients n 0).natDegree := by
    rwa [monicFromCoefficients_natDegree]
  have hfinite : f 0 ≠ ⊤ := (length_lt_top _ hdegree).ne
  have hpos : 0 < δ := 𝖅               (length_pos _ hdegree).ne' hfinite
  have hδ : 𝒜           δ = f 0 := 𝓑                  hfinite
  let S : Set (Fin n → ℂ) := {a | IsCentered (monicFromCoefficients n a)} ∩ f ⁻¹' Ici (f 0)
  have hSclosed : IsClosed S :=
    (isClosed_centered_coefficients n hn).inter (hf.isClosed_preimage (f 0))
  obtain ⟨B, hB⟩ := length_superlevel_bounded n hn δ hpos
  have hSbound : S ⊆ closedBall 0 B := by
    intro a ha
    simp only [mem_closedBall, dist_zero_right]
    apply hB a ha.1
    rw [hδ]
    exact ha.2
  have hScompact : IsCompact S := (isCompact_closedBall (0 : Fin n → ℂ) B).of_isClosed_subset
    hSclosed hSbound
  have hzero : (0 : Fin n → ℂ) ∈ S := by
    refine ⟨(monicFromCoefficients_centered n hn 0).mpr rfl, ?_⟩
    change f 0 ≤ f 0
    exact le_rfl
  obtain ⟨a, ha, hmax⟩ := (hf.upperSemicontinuousOn S).exists_isMaxOn ⟨0, hzero⟩ hScompact
  refine ⟨a, ha.1, ?_⟩
  intro b hb
  by_cases hge : f 0 ≤ f b
  · exact hmax ⟨hb, hge⟩
  · exact (le_of_lt (lt_of_not_ge hge)).trans ha.2
theorem exists_length_maximizer (n : ℕ) (hn : 0 < n) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧ IsCentered p ∧
      ∀ q : ℂ[X], q.Monic → q.natDegree = n → length q ≤ length p := by
  obtain ⟨a, ha, hmax⟩ := exists_centered_length_maximizer n hn
  refine ⟨monicFromCoefficients n a, monicFromCoefficients_monic n a,
    monicFromCoefficients_natDegree n a, ha, ?_⟩
  intro q hq hdq
  obtain ⟨hcq, hdcq, hccq, hlcq⟩ := centeredPolynomial_spec q hq (by omega)
  have heq := monicFromCoefficients_toFn_of_degree (centeredPolynomial q) n hcq (by omega)
  have H := hmax (𝒡            n (centeredPolynomial q)) (by simpa only [heq] using hccq)
  simpa only [heq, hlcq] using H
end EHP
end
section
open Polynomial Complex Metric Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ComplexConjugate
namespace EHP
theorem exists_uniform_real_length_bound (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℂ[X], p.Monic → p.natDegree = n → (length p).toReal ≤ C := by
  obtain ⟨q, hq, hdeg, _, hmax⟩ := exists_length_maximizer n hn
  refine ⟨(length q).toReal, 𝓣                 , ?_⟩
  intro p hp hd
  exact 𝔣                (length_lt_top q (by omega)).ne (hmax p hp hd)
end EHP
end
section
open Polynomial Complex Metric Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ComplexConjugate
namespace EHP
def normalizedLengthDeficit (n : ℕ) (F : ℂ → ℂ[X]) (r : ℝ) (ξ : ℂ) : ℝ :=
  (1 - r ^ 2) ^ (-(n : ℝ)⁻¹) *
    ((length (model n)).toReal -
      (length (circleNormalizedPolynomial (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ)
        (circleNormalizationScale n ((r : ℂ) * ξ)))).toReal)
theorem ae_unitCircle_pole_free (p : ℂ[X]) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1) :
    ∀ᵐ ξ ∂unitCircleProbability, ‖ξ‖ = 1 ∧
      ∀ ζ, IsCriticalPoint p ζ → 1 - ξ * p.eval ζ ≠ 0 := by
  letI : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  have hbad := (criticalValues_finite p hn).image conj
  have havoid := hbad.countable.ae_notMem
    ((μH[1] : Measure ℂ).restrict (sphere (0 : ℂ) 1))
  apply Measure.ae_smul_measure
  filter_upwards [havoid, ae_restrict_mem isClosed_sphere.measurableSet] with ξ hξ hu
  refine ⟨by simpa only [mem_sphere, dist_zero_right] using hu, ?_⟩
  intro ζ hζ hpole
  have hprod : ξ * p.eval ζ = 1 := (sub_eq_zero.mp hpole).symm
  have hv : p.eval ζ * conj (p.eval ζ) = 1 := unit_mul_conj _ (hcv ζ hζ)
  have he : ξ = conj (p.eval ζ) := by
    calc
      ξ = ξ * (p.eval ζ * conj (p.eval ζ)) := by rw [hv, mul_one]
      _ = (ξ * p.eval ζ) * conj (p.eval ζ) := by ring
      _ = conj (p.eval ζ) := by rw [hprod, one_mul]
  exact hξ ⟨p.eval ζ, ⟨ζ, hζ, rfl⟩, he.symm⟩
end EHP
end
section
open Polynomial Metric Set MeasureTheory Complex
open scoped Topology ENNReal
namespace EHP
theorem circleMap_radius_mul (r θ : ℝ) :
    circleMap (0 : ℂ) r θ = (r : ℂ) * circleMap 0 1 θ := by
  simp only [circleMap, zero_add, 𝒵              , one_mul]
theorem normalized_coefficient_parseval (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    𝒜           ((1 - r ^ 2) ^ (-(n : ℝ)⁻¹)) *
      (∫⁻ ξ, length (circleNormalizedPolynomial (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ)
        (circleNormalizationScale n ((r : ℂ) * ξ))) ∂unitCircleProbability) =
    ∑' k : ℕ, 𝒜           (r ^ (2 * k)) *
      ∫⁻ z in lemniscate (F 0), 𝒜          
        (‖(sourceSqrtCoefficient n (fun β => deformationQuotient (F β)) k).eval z‖ ^ 2)
        ∂(μH[1] : Measure ℂ) := by
  obtain ⟨R, hrR, hR1⟩ := exists_between hr1
  have hR : 0 < R := hr.trans hrR
  obtain ⟨Φ, hΦ0, hΦ, hcomp, han, hinj⟩ :=
    exists_univalent_source_flow_on_ball n hn F hF hder (fun ζ hζ => (hcv ζ hζ).le) R hR hR1
  have hsub : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
  have hF' : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n :=
    fun β hβ => ⟨(hF β (hsub hβ)).1, (hF β (hsub hβ)).2.1⟩
  have hnorm (θ : ℝ) : ‖circleMap (0 : ℂ) r θ‖ = r := by
    simpa only [mem_sphere, dist_zero_right, abs_of_pos hr] using circleMap_mem_sphere' (0 : ℂ) r θ
  have hP := source_polynomial_coefficient_parseval n hn F R hR hR1 Φ hF'
    (fun j β hβ => hder j β (hsub hβ)) hΦ0 hΦ hcomp han hinj r hr hrR
  rw [lintegral_unitCircleProbability_angle_ae _
    (aemeasurable_normalized_mobius_length n hn F hF hder hcv r hr.le hr1)]
  simp_rw [← circleMap_radius_mul]
  rw [normalized_angular_average n (by omega) F r hr.le hr1
    (fun θ => (hF _ (by simpa only [mem_ball, dist_zero_right, hnorm] using hr1)).2.1), hP]
  have ht : 0 < 1 - r ^ 2 := by nlinarith
  have ha : 0 < (1 - r ^ 2) ^ ((n : ℝ)⁻¹) := 𝓮                 ht _
  rw [Real.rpow_neg ht.le, 𝔉                      ha, ← mul_assoc, 𝓄                   (ne_of_gt (𝓗.mpr               ha)) 𝒪                 , one_mul]
theorem normalized_average_lt_top (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    (∫⁻ ξ, length (circleNormalizedPolynomial (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ)
      (circleNormalizationScale n ((r : ℂ) * ξ))) ∂unitCircleProbability) < ⊤ := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_real_length_bound n (by omega)
  apply lt_of_le_of_lt (show _ ≤ ∫⁻ _ : ℂ, 𝒜           C ∂unitCircleProbability from ?_) ?_
  · apply lintegral_mono_ae
    have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
    filter_upwards [ae_unitCircle_pole_free (F 0) (by rw [(hF 0 h0).2.1]; omega) hcv] with ξ hξ
    have hβ : (r : ℂ) * ξ ∈ ball (0 : ℂ) 1 := by
      simpa only [mem_ball, dist_zero_right, norm_mul, norm_real, 𝒩            ,
        abs_of_nonneg hr, hξ.1, mul_one] using hr1
    obtain ⟨hq, hd, _, _⟩ := normalized_mobius_flow_spec n hn F hF hder hcv _ hβ
    have hf := length_lt_top _ (by rw [hd]; omega)
    exact (𝖆                     hf.ne 𝒪                 ).mp
      (by rw [𝔛                  hC]; exact hbound _ hq hd)
  · simpa only [lintegral_const, measure_univ, mul_one] using 𝒶                 
end EHP
end
section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
theorem ofReal_scaled_difference_balance (s c l : ℝ) (hs : 0 ≤ s)
    (hc : 0 ≤ c) (hl : 0 ≤ l) :
    𝒜           (s * l) + 𝒜           (s * (c - l)) = 𝒜           (s * c) + 𝒜           (s * (l - c)) := by
  by_cases h : l ≤ c
  · rw [𝔌                     (mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr h)),
      add_zero, ← 𝓲               (mul_nonneg hs hl) (mul_nonneg hs (sub_nonneg.mpr h))]
    congr 1
    ring
  · have h' : c ≤ l := le_of_not_ge h
    rw [𝔌                     (mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr h')),
      add_zero, ← 𝓲               (mul_nonneg hs hc) (mul_nonneg hs (sub_nonneg.mpr h'))]
    congr 1
    ring
theorem integrated_scaled_difference_balance {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (L : X → ℝ≥0∞)
    (hL : AEMeasurable L μ) (hfinite : ∀ᵐ x ∂μ, L x ≠ ⊤)
    (s : ℝ) (hs : 0 ≤ s) (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    𝒜           s * (∫⁻ x, L x ∂μ) +
        (∫⁻ x, 𝒜           (s * (c.toReal - (L x).toReal)) ∂μ) = 𝒜           s * c +
        (∫⁻ x, 𝒜           (s * ((L x).toReal - c.toReal)) ∂μ) := by
  have he : ∀ᵐ x ∂μ, 𝒜           s * L x + 𝒜           (s * (c.toReal - (L x).toReal)) = 𝒜           s * c + 𝒜           (s * ((L x).toReal - c.toReal)) := by
    filter_upwards [hfinite] with x hx
    have H := ofReal_scaled_difference_balance s c.toReal (L x).toReal hs
      𝓣                  𝓣                 
    simpa only [𝒰               hs, 𝓑                  hx, 𝓑                  hc] using H
  have H := lintegral_congr_ae he
  have hm : AEMeasurable (fun x => 𝒜           s * L x) μ := aemeasurable_const.mul hL
  rw [lintegral_add_left' hm,
    lintegral_const_mul' _ _ 𝒪                 ,
    lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one] at H
  exact H
end EHP
end
section
open Polynomial Metric Set MeasureTheory Complex
open scoped Topology ENNReal
namespace EHP
def modelCoefficientMass (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, 𝒜           (r ^ (2 * k)) * 𝒜           (2 * Real.pi * modelSourceCoefficient n k ^ 2)
def sourceExcessMass (n : ℕ) (F : ℂ → ℂ[X]) (r : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, 𝒜           (r ^ (2 * k)) * 𝒜           (sourceCoefficientExcess (F 0) n (fun β => deformationQuotient (F β)) k)
def scalarMassRemainder (n : ℕ) (r : ℝ) : ℝ≥0∞ := 𝒜           ((1 - r ^ 2) ^ (-(n : ℝ)⁻¹)) * length (model n) - modelCoefficientMass n r
open Polynomial Complex Metric Set MeasureTheory Filter Topology in
open scoped ComplexConjugate ENNReal NNReal Topology in
theorem mobius_coefficient_excess_nonneg (hcut0 : ∀ (p B : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1), 𝒜           (2 * Real.pi * ‖B.leadingCoeff‖ ^ 2) ≤ ∫⁻ z in lemniscate p, 𝒜           (‖B.eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1) (k : ℕ) :
    0 ≤ sourceCoefficientExcess (F 0) n (fun β => deformationQuotient (F β)) k := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hF' : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n :=
    fun β hβ => ⟨(hF β hβ).1, (hF β hβ).2.1⟩
  exact (sourceCoefficientExcess_nonneg hcut0) (F 0) (hF 0 h0).1
    (by rw [(hF 0 h0).2.1]; omega) (fun ζ hζ => (hcv ζ hζ).le) n (by omega)
    (fun β => deformationQuotient (F β)) (ball (0 : ℂ) 1) h0
    (fun β hβ => (deformationQuotient_family_degree n (by omega) F _ hF' β hβ).le)
    (deformationQuotient_family_top_coeff n (by omega) F _ hF') k
open Polynomial Complex Metric Set MeasureTheory Filter Topology in
open scoped ComplexConjugate ENNReal NNReal Topology in
theorem mobius_coefficient_energy_split (hcut0 : ∀ (p B : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1), 𝒜           (2 * Real.pi * ‖B.leadingCoeff‖ ^ 2) ≤ ∫⁻ z in lemniscate p, 𝒜           (‖B.eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1) (k : ℕ) :
    (∫⁻ z in lemniscate (F 0), 𝒜          
      (‖(sourceSqrtCoefficient n (fun β => deformationQuotient (F β)) k).eval z‖ ^ 2)
      ∂(μH[1] : Measure ℂ)) = 𝒜           (sourceCoefficientExcess (F 0) n (fun β => deformationQuotient (F β)) k) + 𝒜           (2 * Real.pi * modelSourceCoefficient n k ^ 2) := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hf := polynomial_weighted_length_lt_top (F 0)
    (sourceSqrtCoefficient n (fun β => deformationQuotient (F β)) k)
    (by rw [(hF 0 h0).2.1]; omega)
  rw [← 𝓲               ((mobius_coefficient_excess_nonneg hcut0) n hn F hF hcv k) (by positivity)]
  simp only [sourceCoefficientExcess, sub_add_cancel, 𝓑                  hf.ne]
open Polynomial Complex Metric Set MeasureTheory Filter Topology in
open scoped ComplexConjugate ENNReal NNReal Topology in
theorem normalized_average_energy_split (hcut0 : ∀ (p B : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1), 𝒜           (2 * Real.pi * ‖B.leadingCoeff‖ ^ 2) ≤ ∫⁻ z in lemniscate p, 𝒜           (‖B.eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    𝒜           ((1 - r ^ 2) ^ (-(n : ℝ)⁻¹)) *
      (∫⁻ ξ, length (circleNormalizedPolynomial (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ)
        (circleNormalizationScale n ((r : ℂ) * ξ))) ∂unitCircleProbability) =
      sourceExcessMass n F r + modelCoefficientMass n r := by
  rw [normalized_coefficient_parseval n hn F hF hder hcv r hr hr1]
  simp_rw [(mobius_coefficient_energy_split hcut0) n hn F hF hcv, mul_add]
  exact 𝖄            
open Polynomial Complex Metric Set MeasureTheory Filter Topology in
open scoped ComplexConjugate ENNReal NNReal Topology in
theorem mass_balance_before_boundary (hcut0 : ∀ (p B : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1), 𝒜           (2 * Real.pi * ‖B.leadingCoeff‖ ^ 2) ≤ ∫⁻ z in lemniscate p, 𝒜           (‖B.eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    sourceExcessMass n F r + (∫⁻ ξ, 𝒜           (normalizedLengthDeficit n F r ξ)
      ∂unitCircleProbability) ≤ scalarMassRemainder n r +
        (∫⁻ ξ, 𝒜           (-normalizedLengthDeficit n F r ξ) ∂unitCircleProbability) := by
  let L (ξ : ℂ) := length (circleNormalizedPolynomial (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ)
    (circleNormalizationScale n ((r : ℂ) * ξ)))
  let s : ℝ := (1 - r ^ 2) ^ (-(n : ℝ)⁻¹)
  have hm : AEMeasurable L unitCircleProbability :=
    (aemeasurable_normalized_mobius_length n hn F hF hder hcv r hr.le hr1).smul_measure _
  have hlf := normalized_average_lt_top n hn F hF hder hcv r hr.le hr1
  have hfinite : ∀ᵐ ξ ∂unitCircleProbability, L ξ ≠ ⊤ :=
    ae_lt_top' hm hlf.ne |>.mono (fun _ h => h.ne)
  have hsplit := (normalized_average_energy_split hcut0) n hn F hF hder hcv r hr hr1
  have ht : 0 < 1 - r ^ 2 := by nlinarith
  have hs : 0 ≤ s := (𝓮                 ht _).le
  have H := integrated_scaled_difference_balance unitCircleProbability L hm hfinite s hs
    (length (model n)) (length_model_lt_top n (by omega)).ne
  change 𝒜           s * (∫⁻ ξ, L ξ ∂unitCircleProbability) = _ at hsplit
  rw [hsplit] at H
  have hbase : modelCoefficientMass n r ≠ ⊤ := by
    have hsum : sourceExcessMass n F r + modelCoefficientMass n r < ⊤ :=
      hsplit.symm.trans_lt (𝓎               𝒶                  hlf)
    exact (lt_of_le_of_lt (le_add_left le_rfl) hsum).ne
  have he (ξ : ℂ) : s * ((L ξ).toReal - (length (model n)).toReal) =
      -normalizedLengthDeficit n F r ξ := by
    dsimp only [normalizedLengthDeficit, s, L]
    ring
  simp_rw [he] at H
  have Hle : sourceExcessMass n F r +
      (∫⁻ ξ, 𝒜           (normalizedLengthDeficit n F r ξ) ∂unitCircleProbability) +
      modelCoefficientMass n r ≤
        (scalarMassRemainder n r +
          ∫⁻ ξ, 𝒜           (-normalizedLengthDeficit n F r ξ) ∂unitCircleProbability) +
        modelCoefficientMass n r := by
    calc
      _ = 𝒜           s * length (model n) +
          ∫⁻ ξ, 𝒜           (-normalizedLengthDeficit n F r ξ) ∂unitCircleProbability := by
        simpa only [normalizedLengthDeficit, s, L, add_right_comm] using H
      _ ≤ _ := by
        change 𝒜           s * length (model n) + _ ≤
          (𝒜           s * length (model n) - modelCoefficientMass n r + _) + modelCoefficientMass n r
        rw [add_right_comm (𝒜           s * length (model n) - modelCoefficientMass n r)]
        exact add_le_add (show 𝒜           s * length (model n) ≤
          (𝒜           s * length (model n) - modelCoefficientMass n r) +
            modelCoefficientMass n r from le_tsub_add) le_rfl
  exact (𝖘                         hbase).mp Hle
end EHP
end
section
open Polynomial Metric Set MeasureTheory
open scoped Topology ENNReal
namespace EHP
theorem sourceSqrtCoefficient_one (n : ℕ) (Q : ℂ → ℂ[X]) :
    sourceSqrtCoefficient n Q 1 = C (1 / 2 : ℂ) * (Q 0).derivative := by
  simp [sourceSqrtCoefficient, sourceSqrtJet, polynomialFamilyDeriv, sourceSqrtTransport]
theorem modelSourceCoefficient_one (n : ℕ) :
    modelSourceCoefficient n 1 = ((n : ℝ) + 1) / (2 * n) := by
  simp [modelSourceCoefficient, ascPochhammer_succ_eval]
theorem sourceCoefficientExcess_one_eq (p : ℂ[X]) (n : ℕ) (Q : ℂ → ℂ[X]) :
    sourceCoefficientExcess p n Q 1 =
      (∫⁻ z in lemniscate p, 𝒜          
        (‖(C (1 / 2 : ℂ) * (Q 0).derivative).eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)).toReal -
        2 * Real.pi * (((n : ℝ) + 1) / (2 * n)) ^ 2 := by
  rw [sourceCoefficientExcess, sourceSqrtCoefficient_one, modelSourceCoefficient_one]
end EHP
end

end

open Polynomial Complex Metric Set MeasureTheory Filter Topology in
/-- Zhang's mass balance before the boundary at `n = 4`, keeping the coefficients `k = 0, 1`. -/
theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro hW F hF hder hcv μ a S D
  have hW' : ∀ (p B : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
      (hcv : ∀ ζ, EHP.IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1), 𝒜           (2 * Real.pi * ‖B.leadingCoeff‖ ^ 2) ≤
        ∫⁻ z in EHP.lemniscate p, 𝒜           (‖B.eval z‖ ^ 2) ∂(μH[1] : Measure ℂ) :=
    fun p B hp hn hcv => hW p B hp hn hcv
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  refine ⟨(EHP.length_lt_top (F 0) (by rw [(hF 0 h0).2.1]; norm_num)).ne, ?_⟩
  intro r hr hr1
  have H := EHP.mass_balance_before_boundary hW' 4 (by norm_num) F hF hder hcv r hr hr1
  have key : 𝒜           ((Erdos114.lemniscateLength (F 0)).toReal - 2 * Real.pi) + 𝒜           (r ^ 2) * 𝒜           ((∫⁻ z in Erdos114.lemniscate (F 0), 𝒜           (‖(C (1 / 2 : ℂ) * (F 0 ^ 2 / (F 0).derivative).derivative).eval z‖ ^ 2)
          ∂(μH[1] : Measure ℂ)).toReal -
        2 * Real.pi * ((((4 : ℕ) : ℝ) + 1) / (2 * ((4 : ℕ) : ℝ))) ^ 2) ≤
      EHP.sourceExcessMass 4 F r := by
    have hs := 𝖇                (f := fun k : ℕ => 𝒜           (r ^ (2 * k)) * 𝒜           (EHP.sourceCoefficientExcess (F 0) 4
        (fun β => EHP.deformationQuotient (F β)) k)) ({0, 1} : Finset ℕ)
    rw [𝔵            (by norm_num)] at hs
    simp only [mul_zero, pow_zero, 𝖊              , one_mul, mul_one,
      EHP.sourceCoefficientExcess_zero, EHP.sourceCoefficientExcess_one_eq] at hs
    exact hs
  exact (add_le_add key le_rfl).trans H
