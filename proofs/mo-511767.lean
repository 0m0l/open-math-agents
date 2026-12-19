import OMAStatements.S_mo_511767
open MeasureTheory ProbabilityTheory Filter Set Topology OMA.S_mo_511767
open scoped ENNReal NNReal BigOperators
open ENNReal (ofReal)
open Real (toNNReal sin cos log)
namespace OMA_511767
noncomputable local instance : MeasurableSpace Path := borel Path
local instance : BorelSpace Path := ⟨rfl⟩
private abbrev RE:=ℝ≥0∞
private abbrev RN:=ℝ≥0
private abbrev RR:=ℝ
private abbrev CC:=ℂ
private lemma y6 (x:ℝ):‖x‖=|x|:=Real.norm_eq_abs x
private lemma y7 (x:ℝ):0<Real.exp x:=Real.exp_pos x
private lemma y8 (x:ℝ≥0):0≤(x:ℝ):=NNReal.coe_nonneg x
private lemma y9:Continuous Real.toNNReal:=continuous_real_toNNReal
private lemma wa {α:Type*} {l:Filter α} {p:α->Prop} (h:∀ x,p x):∀ᶠ x in l,p x:=Filter.Eventually.of_forall h
private lemma wb {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ:Measure ℝ} {a b:ℝ} {f:ℝ->E} (h:a≤b):∫ x in a..b,f x ∂μ=∫ x in Ioc a b,f x ∂μ:=intervalIntegral.integral_of_le h
private lemma wc {a b:ℝ}:MeasurableSet (Ioc a b):=measurableSet_Ioc
private lemma wd {a b:ℝ}:MeasurableSet (Icc a b):=measurableSet_Icc
private lemma wf {a b:ℝ}:MeasurableSet (Ioo a b):=measurableSet_Ioo
private lemma wg {a b:ℝ} (h:0≤a):ENNReal.ofReal (a*b)=ENNReal.ofReal a*ENNReal.ofReal b:=ENNReal.ofReal_mul h
private lemma wh {a b:ℝ} (h:a≤b):ENNReal.ofReal a≤ENNReal.ofReal b:=ENNReal.ofReal_le_ofReal h
private lemma wi {a:ℝ} (h:0≤a):(ENNReal.ofReal a).toReal=a:=ENNReal.toReal_ofReal h
private lemma wj {a:ℝ}:ENNReal.ofReal a≠⊤:=ENNReal.ofReal_ne_top
private lemma wk {a:ℝ}:ENNReal.ofReal a<⊤:=ENNReal.ofReal_lt_top
private lemma wl {a b:ℝ≥0}:(a:ℝ)≤(b:ℝ)↔a≤b:=NNReal.coe_le_coe
private lemma wm {a b:ℝ≥0}:(a:ℝ)<(b:ℝ)↔a<b:=NNReal.coe_lt_coe
private lemma wn {a:ℝ≥0}:0<(a:ℝ)↔0<a:=NNReal.coe_pos
private lemma wo (a b:ℝ):dist a b=|a-b|:=Real.dist_eq a b
private lemma wp {a:ℝ} (h:0≤a):|a|=a:=abs_of_nonneg h
private lemma wq {a:ℝ} (h:0<a):|a|=a:=abs_of_pos h
private lemma wr (a:ℝ):0≤a^2:=sq_nonneg a
private lemma ws (a:ℝ):0≤|a|:=abs_nonneg a
private lemma wt {α:Type*} [Mul α] [Zero α] [Preorder α] [PosMulMono α] {a b c:α} (h:a≤b) (hc:0≤c):c*a≤c*b:=mul_le_mul_of_nonneg_left h hc
private lemma wu {α:Type*} [Mul α] [Zero α] [Preorder α] [MulPosMono α] {a b c:α} (h:a≤b) (hc:0≤c):a*c≤b*c:=mul_le_mul_of_nonneg_right h hc
private lemma wv {α β:Type*} {mα:MeasurableSpace α} {mβ:MeasurableSpace β} {a:β}:Measurable (fun _:α=>a):=measurable_const
private lemma ww {α:Type*} [Preorder α] {a b:α} (h:a<b):a≤b:=le_of_lt h
private abbrev wx:=Finset.range
private lemma wy {α:Type*} {mα:MeasurableSpace α}:Measurable (id:α->α):=measurable_id
private lemma wz {α β:Type*} [TopologicalSpace α] [TopologicalSpace β] {a:β}:Continuous (fun _:α=>a):=continuous_const
private lemma w0 {α:Type*} [TopologicalSpace α]:Continuous (id:α->α):=continuous_id
private lemma w1 {x:ℝ} (h:0≤x):‖x‖ₑ=ENNReal.ofReal x:=Real.enorm_eq_ofReal h
private lemma w2 {a b:ℝ}:volume (Ioc a b)<⊤:=measure_Ioc_lt_top
private lemma w3 (x:ℝ):‖Complex.exp (x*Complex.I)‖=1:=Complex.norm_exp_ofReal_mul_I x
lemma yo {T:RN} {w:Path} (hw0:w 0=0) :
  BddAbove (insert (0:RR) {a:RR | ∃ t:RN,0 < t/\t ≤ T/\a=(|w t| - 1) / (t:RR)}):=by
 have h4:ContinuousAt (fun t:RN=>w t) 0:=w.continuous.continuousAt
 have h6:∀ᶠ t:RN in 𝓝 0,|w t| < 1:=by
  have h1:Tendsto (fun t:RN=>|w t|) (𝓝 0) (𝓝 |w 0|) :=
   (continuous_abs.tendsto (w 0)).comp h4
  rw [hw0,abs_zero] at h1;exact h1.eventually (gt_mem_nhds zero_lt_one)
 obtain ⟨δ,hδ_pos,hδ⟩:=Metric.eventually_nhds_iff.mp h6
 have h2:BddAbove ((fun t:RN=>|w t|) '' Icc 0 T) :=
  (isCompact_Icc.image (continuous_abs.comp w.continuous)).bddAbove
 obtain ⟨M,hM⟩:=h2;refine ⟨max 0 (max M 1 / δ),?_⟩
 rintro a (rfl | ⟨t,ht_pos,ht_le,rfl⟩)
 · exact le_max_left _ _
 · by_cases ht_lt:(t:RR) < δ
   · have h3:dist t 0 < δ:=by
      rw [NNReal.dist_eq,NNReal.coe_zero,sub_zero,wp (y8 t)];exact ht_lt
     have hwt:|w t| < 1:=hδ h3
     have h0:(|w t| - 1) / (t:RR) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (y8 t)
     exact le_trans h0 (le_max_left _ _)
   · push Not at ht_lt
     have h5:|w t| ≤ M:=hM ⟨t,⟨zero_le,ht_le⟩,rfl⟩
     have h1:(|w t| - 1) / (t:RR) ≤ max M 1 / δ:=by
      calc (|w t| - 1) / (t:RR) ≤ max M 1 / (t:RR) :=
            div_le_div_of_nonneg_right (by linarith [le_max_left M 1]) (y8 t)
        _ ≤ max M 1 / δ :=
            div_le_div_of_nonneg_left (by positivity) hδ_pos ht_lt
     exact le_trans h1 (le_max_right _ _)
lemma yg {T:RN} {w:Path} :
  BddAbove (insert (0:RR) {a:RR | ∃ s t:RN,s < t/\t ≤ T /\
   a=(|w t - w s| - 2) / ((t:RR) - s)}):=by
 have huc:UniformContinuousOn (fun t:RN=>w t) (Icc 0 T) :=
  isCompact_Icc.uniformContinuousOn_of_continuous w.continuous.continuousOn
 rw [Metric.uniformContinuousOn_iff] at huc;obtain ⟨δ,hδ_pos,hδ⟩:=huc 2 (by norm_num)
 have h3:BddAbove ((fun t:RN=>|w t|) '' Icc 0 T) :=
  (isCompact_Icc.image (continuous_abs.comp w.continuous)).bddAbove
 obtain ⟨M,hM⟩:=h3;refine ⟨max 0 (2*max M 1 / δ),?_⟩
 rintro a (rfl | ⟨s,t,hst,ht_le,rfl⟩)
 · exact le_max_left _ _
 · have h0:(0:RR) < (t:RR) - s:=by exact_mod_cast tsub_pos_of_lt hst
   by_cases hlt:(t:RR) - s < δ
   · have h4:dist t s < δ:=by
      rw [NNReal.dist_eq,wq h0]; exact hlt
     have hws:|w t - w s| < 2:=by
      have:=hδ t ⟨zero_le,ht_le⟩ s ⟨zero_le,le_trans (ww hst) ht_le⟩ h4
      rwa [wo] at this
     have h2:(|w t - w s| - 2) / ((t:RR) - s) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (ww h0)
     exact le_trans h2 (le_max_left _ _)
   · push Not at hlt
     have hwt:|w t| ≤ M:=hM ⟨t,⟨zero_le,ht_le⟩,rfl⟩;have hws:|w s| ≤ M:=hM ⟨s,⟨zero_le,le_trans (ww hst) ht_le⟩,rfl⟩
     have hdiff:|w t - w s| ≤ 2*max M 1:=by
      calc |w t - w s| ≤ |w t|+|w s|:=abs_sub _ _
        _ ≤ M+M:=add_le_add hwt hws
        _ ≤ 2*max M 1:=by linarith [le_max_left M 1]
     have h1:(|w t - w s| - 2) / ((t:RR) - s) ≤ 2*max M 1 / δ:=by
      calc (|w t - w s| - 2) / ((t:RR) - s) ≤ (2*max M 1) / ((t:RR) - s) :=
            div_le_div_of_nonneg_right (by linarith) (ww h0)
        _ ≤ 2*max M 1 / δ :=
            div_le_div_of_nonneg_left (by positivity) hδ_pos hlt
     exact le_trans h1 (le_max_right _ _)
theorem y4 (T:RN) (w:Path) (_hT:0 < T) (hw0:w 0=0) :
  IsLeast {L:RR | ∃ K:Path,CappedControl T w K L}
   (envelopeCost T w):=by
 let S1:Set RR:=insert 0 {a:RR | ∃ t:RN,0 < t/\t ≤ T/\a=(|w t| - 1) / (t:RR)};let S2:Set RR:=insert 0 {a:RR | ∃ s t:RN,s < t/\t ≤ T/\a=(|w t - w s| - 2) / ((t:RR) - s)};have hB1:BddAbove S1:=yo hw0;have hB2:BddAbove S2:=yg;set L:RR:=envelopeCost T w;have hb:L=max (sSup S1) (sSup S2):=rfl
 have h6:0 ≤ L:=by
  rw [hb]; exact le_trans (le_csSup hB1 (mem_insert 0 _)) (le_max_left _ _)
 have hh:∀ t:RN,t ≤ T->|w t| - 1 ≤ L*(t:RR):=by
  intro t ht;by_cases ht0:t=0
  · rw [ht0,hw0]; simp
  · have h8:0 < t:=pos_iff_ne_zero.mpr ht0
    have htR:(0:RR) < t:=wn.mpr h8;have he:(|w t| - 1) / (t:RR) ∈ S1:=Or.inr ⟨t,h8,ht,rfl⟩
    have hle:(|w t| - 1) / (t:RR) ≤ L:=by
     rw [hb]; exact le_trans (le_csSup hB1 he) (le_max_left _ _)
    exact (div_le_iff₀ htR).mp hle
 have hg:∀ s t:RN,s ≤ T->t ≤ T->|w t - w s| - 2 ≤ L*|(t:RR) - s|:=by
  intro s t hs ht;rcases lt_trichotomy s t with hst | rfl | hts
  · have h9:(0:RR) < (t:RR) - s:=by exact_mod_cast tsub_pos_of_lt hst
    have he:(|w t - w s| - 2) / ((t:RR) - s) ∈ S2:=Or.inr ⟨s,t,hst,ht,rfl⟩
    have hle:(|w t - w s| - 2) / ((t:RR) - s) ≤ L:=by
     rw [hb]; exact le_trans (le_csSup hB2 he) (le_max_right _ _)
    rw [wq h9]; exact (div_le_iff₀ h9).mp hle
  · simp
  · have h9:(0:RR) < (s:RR) - t:=by exact_mod_cast tsub_pos_of_lt hts
    have he:(|w s - w t| - 2) / ((s:RR) - t) ∈ S2:=Or.inr ⟨t,s,hts,hs,rfl⟩
    have hle:(|w s - w t| - 2) / ((s:RR) - t) ≤ L:=by
     rw [hb]; exact le_trans (le_csSup hB2 he) (le_max_right _ _)
    rw [abs_sub_comm (w t) (w s),abs_sub_comm (t:RR) (s:RR),wq h9];exact (div_le_iff₀ h9).mp hle
 constructor
 ·
  let h4:RN->RN:=fun t=>min t T
  let f:RN->RR:=fun t =>
   min (L*(h4 t:RR))
    (sInf ((fun s:RN=>(1 - w s)+L*|(h4 t:RR) - (s:RR)|) '' Icc 0 T))
  have h7:∀ t:RN,
    BddBelow ((fun s:RN=>(1 - w s)+L*|(h4 t:RR) - (s:RR)|) '' Icc 0 T):=by
   intro t;refine ⟨-1 - w (h4 t),?_⟩
   rintro _ ⟨s,⟨_,hsT⟩,rfl⟩;have h2:=hg s (h4 t) hsT (min_le_right t T)
   have hp:w s - w (h4 t) ≤ |w (h4 t) - w s|:=by
    rw [abs_sub_comm]; exact le_abs_self _
   linarith
  have h5:∀ t:RN,
    ((fun s:RN=>(1 - w s)+L*|(h4 t:RR) - (s:RR)|) '' Icc 0 T).Nonempty:=by
   intro t; exact ⟨_,⟨0,⟨le_refl 0,zero_le⟩,rfl⟩⟩
  have hf:∀ t1 t2:RN,|f t1 - f t2| ≤ L*|(h4 t1:RR) - (h4 t2:RR)|:=by
   have hc:∀ a b:RN,f a - f b ≤ L*|(h4 a:RR) - (h4 b:RR)|:=by
    intro a b
    have h1:f a ≤ L*(h4 b:RR)+L*|(h4 a:RR) - (h4 b:RR)|:=by
     have ha:f a ≤ L*(h4 a:RR):=min_le_left _ _
     have hd:(h4 a:RR) ≤ (h4 b:RR)+|(h4 a:RR) - (h4 b:RR)|:=by
      linarith [le_abs_self ((h4 a:RR) - (h4 b:RR))]
     nlinarith [ha,hd,h6]
    have h2:f a ≤ sInf ((fun s:RN=>(1 - w s)+L*|(h4 b:RR) - (s:RR)|) '' Icc 0 T) +
      L*|(h4 a:RR) - (h4 b:RR)|:=by
     have ha:f a ≤ sInf ((fun s:RN=>(1 - w s)+L*|(h4 a:RR) - (s:RR)|) '' Icc 0 T) :=
      min_le_right _ _
     have hinf:f a - L*|(h4 a:RR) - (h4 b:RR)| ≤
       sInf ((fun s:RN=>(1 - w s)+L*|(h4 b:RR) - (s:RR)|) '' Icc 0 T):=by
      refine le_csInf (h5 b) ?_
      rintro _ ⟨s,hs,rfl⟩
      have hcs:f a ≤ (1 - w s)+L*|(h4 a:RR) - (s:RR)| :=
       le_trans ha (csInf_le (h7 a) ⟨s,hs,rfl⟩)
      have hd:|(h4 a:RR) - (s:RR)| ≤
        |(h4 a:RR) - (h4 b:RR)|+|(h4 b:RR) - (s:RR)| :=
       abs_sub_le (h4 a:RR) (h4 b:RR) (s:RR)
      nlinarith [hcs,hd,h6]
     linarith
    dsimp only [f]
    rcases min_choice (L*(h4 b:RR))
      (sInf ((fun s:RN=>(1 - w s)+L*|(h4 b:RR) - (s:RR)|) '' Icc 0 T)) with h | h <;>
     (rw [h]; linarith)
   intro t1 t2;rw [abs_le];refine ⟨?_,hc t1 t2⟩
   have:=hc t2 t1
   rw [abs_sub_comm] at this;linarith
  have hj:Continuous f:=by
   rw [Metric.continuous_iff];intro t ε hε;refine ⟨ε / (L+1),by positivity,fun s hs=>?_⟩
   rw [wo]
   have hcl:|(h4 s:RR) - (h4 t:RR)| ≤ |(s:RR) - (t:RR)|:=by
    dsimp [h4];have h1:((min s T:RN):RR)=min (s:RR) (T:RR):=rfl;have h2:((min t T:RN):RR)=min (t:RR) (T:RR):=rfl;rw [h1,h2]
    rcases le_total (s:RR) (T:RR) with hsT | hsT <;>
     rcases le_total (t:RR) (T:RR) with htT | htT <;>
     simp only [min_eq_left,min_eq_right,hsT,htT,sub_self,abs_zero]
    · exact le_refl _
    · rw [abs_le]; constructor <;> linarith [le_abs_self ((s:RR) - t),neg_le_abs ((s:RR) - t)]
    · rw [abs_le]; constructor <;> linarith [le_abs_self ((s:RR) - t),neg_le_abs ((s:RR) - t)]
    · exact ws _
   have hk:|(s:RR) - (t:RR)| < ε / (L+1):=by rwa [NNReal.dist_eq] at hs
   calc |f s - f t| ≤ L*|(h4 s:RR) - (h4 t:RR)|:=hf s t
     _ ≤ L*|(s:RR) - (t:RR)|:=wt hcl h6
     _ ≤ (L+1)*|(s:RR) - (t:RR)|:=by nlinarith [ws ((s:RR) - (t:RR))]
     _ < (L+1)*(ε / (L+1)):=mul_lt_mul_of_pos_left hk (by positivity)
     _ = ε:=mul_div_cancel₀ ε (by positivity)
  let K:Path:=⟨f,hj⟩;refine ⟨K,h6,?_,?_,?_⟩
  · change f 0=0
    dsimp only [f];have h0:h4 0=0:=min_eq_left zero_le
    have ho:((fun s:RN=>(1 - w s)+L*|(0:RR) - (s:RR)|) '' Icc 0 T).Nonempty:=by
     have:=h5 0; rwa [h0] at this
    rw [h0,NNReal.coe_zero,mul_zero];apply min_eq_left
    refine le_csInf ho ?_
    rintro _ ⟨s,⟨_,hsT⟩,rfl⟩;dsimp only;have h1:=hh s hsT;rw [zero_sub,abs_neg,wp (y8 s)];linarith [le_abs_self (w s)]
  · intro t ht
    rw [abs_le];change -1 ≤ w t+f t/\w t+f t ≤ 1;have hcl:h4 t=t:=min_eq_left ht;constructor
    · have hge:-1 - w t ≤ f t:=by
       dsimp only [f]
       have hn:((fun s:RN=>(1 - w s)+L*|(t:RR) - (s:RR)|) '' Icc 0 T).Nonempty:=by
        have:=h5 t; rwa [hcl] at this
       rw [hcl];refine le_min ?_ (le_csInf hn ?_)
       · have h1:=hh t ht
         linarith [neg_le_abs (w t)]
       · rintro _ ⟨s,⟨_,hsT⟩,rfl⟩
         dsimp only;have h2:=hg s t hsT ht;have hp:w s - w t ≤ |w t - w s|:=by rw [abs_sub_comm]; exact le_abs_self _
         linarith
      linarith
    · have hle:f t ≤ (1 - w t)+L*|(h4 t:RR) - (t:RR)| :=
       le_trans (min_le_right _ _) (csInf_le (h7 t) ⟨t,⟨zero_le,ht⟩,rfl⟩)
      rw [hcl,sub_self,abs_zero,mul_zero,add_zero] at hle;linarith
  · intro s t hst ht
    change |f t - f s| ≤ L*((t:RR) - s);have hl:h4 t=t:=min_eq_left ht;have hm:h4 s=s:=min_eq_left (le_trans (ww hst) ht);have h9:(0:RR) < (t:RR) - s:=by exact_mod_cast tsub_pos_of_lt hst
    have hi:=hf t s;rwa [hl,hm,wq h9] at hi
 · rintro L' ⟨K,hL'_nn,hK0,hcap,hi⟩
   rw [hb];refine max_le (csSup_le (Set.insert_nonempty 0 _) ?_) (csSup_le (Set.insert_nonempty 0 _) ?_)
   · rintro a (rfl | ⟨t,h8,ht_le,rfl⟩)
     · exact hL'_nn
     · have htR:(0:RR) < t:=wn.mpr h8
       rw [div_le_iff₀ htR];have h1:|w t+K t| ≤ 1:=hcap t ht_le;have h2:|K t - K 0| ≤ L'*((t:RR) - (0:RN)):=hi 0 t h8 ht_le;rw [hK0,sub_zero,NNReal.coe_zero,sub_zero] at h2
       have hd:|w t| ≤ |w t+K t|+|K t|:=by
        have:=abs_add_le (w t+K t) (-K t); simpa using this
       linarith
   · rintro a (rfl | ⟨s,t,hst,ht_le,rfl⟩)
     · exact hL'_nn
     · have h9:(0:RR) < (t:RR) - s:=by exact_mod_cast tsub_pos_of_lt hst
       rw [div_le_iff₀ h9];have h1:|w t+K t| ≤ 1:=hcap t ht_le;have h2:|w s+K s| ≤ 1:=hcap s (le_trans (ww hst) ht_le);have h3:|K t - K s| ≤ L'*((t:RR) - s):=hi s t hst ht_le
       have hd:|w t - w s| ≤ |w t+K t|+|w s+K s|+|K t - K s|:=by
        have heq:w t - w s=(w t+K t) - (w s+K s) - (K t - K s):=by ring
        rw [heq]
        calc |(w t+K t) - (w s+K s) - (K t - K s)|
            ≤ |(w t+K t) - (w s+K s)|+|K t - K s|:=abs_sub _ _
          _ ≤ |w t+K t|+|w s+K s|+|K t - K s|:=by linarith [abs_sub (w t+K t) (w s+K s)]
       linarith
lemma ve (t:RN):Continuous (fun w:Path=>w t) :=
 continuous_eval_const t
lemma qa (t:RN):Measurable (fun w:Path=>w t) :=
 (ve t).measurable
lemma vi (t0:RN) :
  past t0 =
   MeasurableSpace.comap (fun w:Path=>fun s:Set.Iic t0=>w s.val)
    (inferInstance:MeasurableSpace (Set.Iic t0->RR)):=by
 unfold past
 change ⨆ s:Set.Iic t0,MeasurableSpace.comap (fun w:Path=>w s.val) (borel RR) =
  MeasurableSpace.comap (fun w:Path=>fun s:Set.Iic t0=>w s.val)
   (⨆ s:Set.Iic t0,MeasurableSpace.comap (fun f:Set.Iic t0->RR=>f s) inferInstance)
 rw [MeasurableSpace.comap_iSup];congr 1; ext s;rw [MeasurableSpace.comap_comp]
lemma qt (t0:RN):past t0 ≤ borel Path:=by
 unfold past;refine iSup_le fun s=>?_
 rintro _ ⟨U,hU,rfl⟩;exact qa s.val hU
lemma v0 {s t:RN} (hst:s ≤ t) :
  past s ≤ past t:=by
 unfold past;refine iSup_le fun r=>?_
 exact le_iSup_of_le ⟨r.val,le_trans r.2 hst⟩ (le_refl _)
lemma vh :
  borel Path=⨆ t:RN,MeasurableSpace.comap (fun w:Path=>w t) (borel RR):=by
 let h2:MeasurableSpace Path:=⨆ t:RN,MeasurableSpace.comap (fun w:Path=>w t) (borel RR)
 have h1:∀ t:RN,@Measurable Path RR h2 _ (fun w=>w t):=fun t=>by
  have hle:MeasurableSpace.comap (fun w:Path=>w t) (borel RR) ≤ h2 :=
   le_iSup (fun s:RN=>MeasurableSpace.comap (fun w:Path=>w s) (borel RR)) t
  exact fun s hs=>hle _ ⟨s,hs,rfl⟩
 apply le_antisymm
 · rw [borel_eq_generateFrom_of_subbasis (ContinuousMap.compactOpen_eq (X:=RN) (Y:=RR))]
   refine MeasurableSpace.generateFrom_le ?_
   rintro S ⟨K,hK,U,hU,rfl⟩;dsimp only;have hK':IsCompact K:=hK;have hU':IsOpen U:=hU;by_cases hUc:Uᶜ.Nonempty
   · by_cases hKne:K.Nonempty
     · have:TopologicalSpace.SeparableSpace K:=inferInstance
       obtain ⟨D0,hD₀_cnt,hD₀_dense⟩:=TopologicalSpace.exists_countable_dense K;let D:Set RN:=((↑):K->RN) '' D0;have h7:D.Countable:=hD₀_cnt.image _;have h6:D ⊆ K:=by rintro _ ⟨x,_,rfl⟩; exact x.2
       have h3:K ⊆ closure D:=by
        intro x hx;have hx':(⟨x,hx⟩:K) ∈ closure D0:=hD₀_dense ⟨x,hx⟩;rw [mem_closure_iff] at hx' ⊢;intro V hV hxV;obtain ⟨⟨y,hyK⟩,hyV,hyD0⟩:=hx' (((↑):K->RN) ⁻¹' V) (hV.preimage continuous_subtype_val) hxV;exact ⟨y,hyV,⟨⟨y,hyK⟩,hyD0,rfl⟩⟩
       have heq:{f:Path | MapsTo f K U} =
         ⋃ n:ℕ,⋂ t ∈ D,{f:Path | 1 / ((n:RR)+1) ≤ Metric.infDist (f t) Uᶜ}:=by
        ext f;simp only [mem_ofPred_eq,mem_iUnion,mem_iInter]
        have h4:Continuous (fun t:RN=>Metric.infDist (f t) Uᶜ) :=
         (Metric.continuous_infDist_pt Uᶜ).comp f.continuous
        constructor
        · intro hf
          obtain ⟨t0,ht0K,ht₀_min⟩:=hK'.exists_isMinOn hKne h4.continuousOn
          have h8:0 < Metric.infDist (f t0) Uᶜ:=by
           have hne:Metric.infDist (f t0) Uᶜ ≠ 0:=by
            intro h0;have h9:f t0 ∈ Uᶜ:=(hU'.isClosed_compl.mem_iff_infDist_zero hUc).mpr h0;exact h9 (hf ht0K)
           exact lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hne)
          obtain ⟨n,hn⟩:=exists_nat_one_div_lt h8;refine ⟨n,fun t htD=>le_trans (ww hn) (ht₀_min (h6 htD))⟩
        · rintro ⟨n,hn⟩ t htK
          have hge:1 / ((n:RR)+1) ≤ Metric.infDist (f t) Uᶜ:=by
           have hcl:IsClosed {s:RN | 1 / ((n:RR)+1) ≤ Metric.infDist (f s) Uᶜ} :=
            isClosed_le wz h4
           exact hcl.closure_subset_iff.mpr (fun s hs=>hn s hs) (h3 htK)
          have h8:0 < Metric.infDist (f t) Uᶜ:=lt_of_lt_of_le (by positivity) hge
          by_contra hnot
          have h0:Metric.infDist (f t) Uᶜ=0:=Metric.infDist_zero_of_mem hnot;linarith
       rw [heq];refine MeasurableSet.iUnion fun n=>MeasurableSet.biInter h7 fun t _=>?_
       have hm:@Measurable Path RR h2 _ (fun f=>Metric.infDist (f t) Uᶜ) :=
        (Metric.continuous_infDist_pt Uᶜ).measurable.comp (h1 t)
       exact hm isClosed_Ici.measurableSet
     · have hK0:K=∅:=Set.not_nonempty_iff_eq_empty.mp hKne
       rw [hK0];have:{f:Path | MapsTo f ∅ U}=Set.univ:=by ext f; simp [MapsTo]
       rw [this]; exact MeasurableSet.univ
   · have h5:U=Set.univ:=by
      rw [Set.not_nonempty_iff_eq_empty] at hUc;exact compl_empty_iff.mp hUc
     rw [h5];have:{f:Path | MapsTo f K Set.univ}=Set.univ:=by ext f; simp [MapsTo]
     rw [this]; exact MeasurableSet.univ
 · refine iSup_le fun t=>?_
   rintro _ ⟨U,hU,rfl⟩;exact qa t hU
lemma zh {μ ν:Measure Path}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (h3:∀ I:Finset RN,
   μ.map (fun w:Path=>fun t:I=>w t.val) =
   ν.map (fun w:Path=>fun t:I=>w t.val)) :
  μ=ν:=by
 let C:Set (Set Path) :=
  {S | ∃ (I:Finset RN) (A:Set (I->RR)),MeasurableSet A /\
   S=(fun w:Path=>fun t:I=>w t.val) ⁻¹' A}
 have h2:(borel Path)=MeasurableSpace.generateFrom C:=by
  apply le_antisymm
  · rw [vh]
    refine iSup_le fun t=>?_
    rintro _ ⟨B,hB,rfl⟩;refine MeasurableSpace.measurableSet_generateFrom ?_
    refine ⟨{t},(fun f:({t}:Finset RN)->RR=>f ⟨t,Finset.mem_singleton_self t⟩) ⁻¹' B,
     (measurable_pi_apply _) hB,?_⟩
    ext w; rfl
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨I,A,hA,rfl⟩
    have hm:Measurable (fun w:Path=>fun t:I=>w t.val) :=
     measurable_pi_lambda _ fun t=>qa t.val
    exact hm hA
 have hpi:IsPiSystem C:=by
  rintro S1 ⟨I1,A1,hA1,rfl⟩ S2 ⟨I2,A2,hA2,rfl⟩ _;classical
  let I:=I1 ∪ I2;let p1:(I->RR)->(I1->RR):=fun f t=>f ⟨t.val,Finset.mem_union_left I2 t.2⟩;let p2:(I->RR)->(I2->RR):=fun f t=>f ⟨t.val,Finset.mem_union_right I1 t.2⟩
  refine ⟨I,p1 ⁻¹' A1 ∩ p2 ⁻¹' A2,
   ((measurable_pi_lambda _ fun _=>measurable_pi_apply _) hA1).inter
    ((measurable_pi_lambda _ fun _=>measurable_pi_apply _) hA2),?_⟩
  ext w; rfl
 refine Measure.ext_of_generateFrom_of_iUnion C (fun _:ℕ=>Set.univ) h2 hpi
  (Set.iUnion_const _) (fun _=>⟨∅,Set.univ,MeasurableSet.univ,rfl⟩)
  (fun _=>measure_ne_top μ _) ?_
 rintro _ ⟨I,A,hA,rfl⟩
 have h0:Measurable (fun w:Path=>fun t:I=>w t.val) :=
  measurable_pi_lambda _ fun t=>qa t.val
 have h1:=congrArg (fun m=>m A) (h3 I);simpa [Measure.map_apply h0 hA] using h1
lemma zz {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun t (w:Path)=>w t) P) (t0:RN)
  {f:Path->RR} (hf:@Measurable Path RR (past t0) _ f) :
  IndepFun (fun w:Path=>fun t:RN=>w (t0+t) - w t0) f P:=by
 have h0:=hB.toIsPreBrownianReal.indepFun_shift t0;rw [IndepFun_iff_Indep] at h0 ⊢;refine indep_of_indep_of_le_right h0 ?_
 rw [← vi t0];exact hf.comap_le
lemma yy (T:RN) (R:RR) :
  IsClosed {w:Path | ∀ t:RN,t ≤ T->|w t| ≤ R}:=by
 have heq:{w:Path | ∀ t:RN,t ≤ T->|w t| ≤ R} =
   ⋂ t:Set.Iic T,{w:Path | |w t.val| ≤ R}:=by
  ext w; simp
 rw [heq];exact isClosed_iInter fun t=>isClosed_le (continuous_abs.comp (ve t.val)) wz
lemma qo (T:RN) (R:RR) :
  MeasurableSet {w:Path | ∀ t:RN,t ≤ T->|w t| ≤ R} :=
 (yy T R).measurableSet
lemma qz {x B:RR} (_hB:0 ≤ B) (h:|x| ≤ B):x ^ 2 ≤ B ^ 2:=by
 have:=abs_le.mp h; nlinarith
lemma xh (v:RN) (a:RR) {g:RR->RE} (hg:Measurable g) :
  ∫⁻ x,ofReal (Real.exp (-a*x - a ^ 2*(v:RR) / 2))*g (x+a*(v:RR))
   ∂(gaussianReal 0 v) =
  ∫⁻ y,g y ∂(gaussianReal 0 v):=by
 by_cases hv:v=0
 · subst hv
   rw [gaussianReal_zero_var,lintegral_dirac',lintegral_dirac' _ hg]
   · simp
   · exact (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (by fun_prop))).mul
      (hg.comp (measurable_id.add wv))
 · rw [gaussianReal_of_var_ne_zero 0 hv]
   have h2:Measurable (gaussianPDF 0 v):=by
    rw [gaussianPDF_def];exact ENNReal.measurable_ofReal.comp (by rw [gaussianPDFReal_def]; fun_prop)
   have hf1:Measurable (fun x:RR =>
     ofReal (Real.exp (-a*x - a ^ 2*(v:RR) / 2))*g (x+a*(v:RR))) :=
    (ENNReal.measurable_ofReal.comp
     (Real.continuous_exp.measurable.comp (by fun_prop))).mul
     (hg.comp (measurable_id.add wv))
   rw [lintegral_withDensity_eq_lintegral_mul _ h2 hf1,
    lintegral_withDensity_eq_lintegral_mul _ h2 hg]
   have hpt:∀ x:RR,
     gaussianPDF 0 v x *
      (ofReal (Real.exp (-a*x - a ^ 2*(v:RR) / 2))*g (x+a*(v:RR))) =
     gaussianPDF 0 v (x+a*(v:RR))*g (x+a*(v:RR)):=by
    intro x;rw [← mul_assoc,gaussianPDF_def,gaussianPDFReal_def];dsimp only;rw [← wg (by positivity)]
    congr 2;have h0:(0:RR) < (v:RR):=wn.mpr (pos_iff_ne_zero.mpr hv);have h1:(v:RR) ≠ 0:=ne_of_gt h0;rw [mul_assoc,← Real.exp_add];congr 2;field_simp [h1]
    ring
   exact (lintegral_congr hpt).trans
    (lintegral_add_right_eq_self (fun y=>gaussianPDF 0 v y*g y) (a*(v:RR)))
lemma xz (v:RN) :
  ∫ x:RR,x ^ 2 ∂(gaussianReal 0 v)=(v:RR):=by
 have hv:=variance_id_gaussianReal (μ:=(0:RR)) (v:=v);have h0:MemLp (id:RR->RR) 2 (gaussianReal 0 v):=memLp_id_gaussianReal 2;rw [variance_eq_sub h0] at hv;have h1:∫ x:RR,id x ∂(gaussianReal 0 v)=0:=integral_id_gaussianReal;rw [h1] at hv;simpa [Pi.pow_apply,sq] using hv
lemma z0 {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun t w=>w t) P) :
  ∀ (M:ℕ) (s:Fin (M+1)->RN) (_hs0:s 0=0) (_hs_mono:Monotone s)
   (W:Fin M->Path->RR)
   (_hW:∀ j:Fin M,@Measurable Path RR (past (s j.castSucc)) _ (W j))
   (f:(Fin (M+1)->RR)->RE) (_hf:Measurable f),
   ∫⁻ w,ofReal (Real.exp (
     - ∑ j:Fin M,W j w*(w (s j.succ) - w (s j.castSucc))
     - (1 / 2)*∑ j:Fin M,(W j w) ^ 2*((s j.succ:RR) - (s j.castSucc:RR)))) *
    f (fun r=>w (s r) +
     ∑ j:Fin M,if j.succ ≤ r then W j w*((s j.succ:RR) - (s j.castSucc:RR)) else 0) ∂P =
   ∫⁻ w,f (fun r=>w (s r)) ∂P
 | 0,s,_hs0,_hs_mono,_W,_hW,f,_hf=>by
   simp
 | M+1,s,hs0,hs_mono,W,hW,f,hf=>by
   let s':Fin (M+1)->RN:=fun r=>s r.castSucc;let W':Fin M->Path->RR:=fun j=>W j.castSucc;have k1:s' 0=0:=hs0;have hh:Monotone s':=fun a b hab=>hs_mono (Fin.castSucc_le_castSucc_iff.mpr hab)
   have hW':∀ j:Fin M,@Measurable Path RR (past (s' j.castSucc)) _ (W' j) :=
    fun j=>hW j.castSucc
   let t0:RN:=s (Fin.last M).castSucc;let t1:RN:=s (Fin.last (M+1));have hn:t0 ≤ t1:=hs_mono (Fin.le_last _);let Δt:RN:=t1 - t0;have hk:t0+Δt=t1:=add_tsub_cancel_of_le hn;have hΔt_coe:(Δt:RR)=(t1:RR) - (t0:RR):=NNReal.coe_sub hn
   let snoc:(Fin (M+1)->RR)->RR->(Fin (M+2)->RR) :=
    fun y x=>Fin.snoc y (y (Fin.last M)+x)
   have h0:Measurable (fun p:(Fin (M+1)->RR) × RR=>snoc p.1 p.2):=by
    refine measurable_pi_lambda _ fun r=>?_
    refine Fin.lastCases ?_ (fun i=>?_) r
    · simp only [snoc,Fin.snoc_last]
      exact ((measurable_pi_apply (Fin.last M)).comp measurable_fst).add measurable_snd
    · simp only [snoc,Fin.snoc_castSucc]
      exact (measurable_pi_apply i).comp measurable_fst
   let g:(Fin (M+1)->RR)->RE :=
    fun y=>∫⁻ x,f (snoc y x) ∂(gaussianReal 0 Δt)
   have hb:Measurable g :=
    (hf.comp h0).lintegral_prod_right'
   let Z':Path->RR:=fun w=>Real.exp (
    - ∑ j:Fin M,W' j w*(w (s' j.succ) - w (s' j.castSucc))
    - (1 / 2)*∑ j:Fin M,(W' j w) ^ 2*((s' j.succ:RR) - (s' j.castSucc:RR)))
   let Y':Path->(Fin (M+1)->RR):=fun w r =>
    w (s' r)+∑ j:Fin M,
     if j.succ ≤ r then W' j w*((s' j.succ:RR) - (s' j.castSucc:RR)) else 0
   let h4:Path->RR:=W (Fin.last M);let ΔW:Path->RR:=fun w=>w t1 - w t0
   have h5:∀ r:Fin (M+1),
     @Measurable Path RR (past t0) _ (fun w=>w (s' r)):=by
    intro r;have hr:s' r ≤ t0:=hs_mono (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last r))
    have hm:@Measurable Path RR (past (s' r)) _ (fun w=>w (s' r)):=by
     unfold past
     have hle:MeasurableSpace.comap (fun w:Path=>w (s' r)) (borel RR) ≤
       ⨆ u:Set.Iic (s' r),MeasurableSpace.comap (fun w:Path=>w u.val) (borel RR) :=
      le_iSup (fun u:Set.Iic (s' r)=>MeasurableSpace.comap (fun w:Path=>w u.val) (borel RR))
       ⟨s' r,Set.mem_Iic.mpr (le_refl _)⟩
     exact fun A hA=>hle _ ⟨A,hA,rfl⟩
    exact hm.mono (v0 hr) le_rfl
   have h7:∀ j:Fin M,
     @Measurable Path RR (past t0) _ (W' j):=fun j =>
    (hW' j).mono (v0 (hs_mono (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _)))) le_rfl
   have hd:@Measurable Path RR (past t0) _ h4:=hW (Fin.last M)
   have hi:@Measurable Path RR (past t0) _ Z':=by
    let _:MeasurableSpace Path:=past t0;refine Real.continuous_exp.measurable.comp ?_
    refine (Measurable.neg ?_).sub (measurable_const.mul ?_)
    · refine Finset.measurable_sum _ fun j _=>?_
      exact (h7 j).mul ((h5 j.succ).sub (h5 j.castSucc))
    · refine Finset.measurable_sum _ fun j _=>?_
      exact ((h7 j).pow_const 2).mul wv
   have hj:@Measurable Path (Fin (M+1)->RR) (past t0) _ Y':=by
    let _:MeasurableSpace Path:=past t0;refine measurable_pi_lambda _ fun r=>(h5 r).add ?_
    refine Finset.measurable_sum _ fun j _=>?_
    split_ifs
    · exact (h7 j).mul wv
    · exact wv
   have hΔW_eq:ΔW=(fun f:RN->RR=>f Δt) ∘ (fun w:Path=>fun u:RN=>w (t0+u) - w t0):=by
    ext w; simp [ΔW,hk]
   have h9:∀ {β:Type} [MeasurableSpace β] {H:Path->β}
     (_hH:@Measurable Path β (past t0) _ H),
     IndepFun H ΔW P:=by
    intro β _ H hH;have hz:=hB.toIsPreBrownianReal.indepFun_shift t0;rw [IndepFun_iff_Indep] at hz ⊢
    have h1:Indep (MeasurableSpace.comap H inferInstance)
      (MeasurableSpace.comap (fun w:Path=>fun u:RN=>w (t0+u) - w t0) inferInstance) P:=by
     refine indep_of_indep_of_le_left hz.symm ?_
     rw [← vi t0];exact hH.comap_le
    refine indep_of_indep_of_le_right h1 ?_
    rw [hΔW_eq,← MeasurableSpace.comap_comp];exact MeasurableSpace.comap_mono (measurable_pi_apply Δt).comap_le
   have hΔW_law:P.map ΔW=gaussianReal 0 Δt:=by
    have hl:=hB.toIsPreBrownianReal.hasLaw_sub t1 t0
    have hnd:nndist (t1:RR) (t0:RR)=Δt:=by
     ext
     simp only [coe_nndist,wo,hΔt_coe];exact wp (sub_nonneg.mpr (wl.mpr hn))
    have hm:P.map ΔW=gaussianReal 0 (nndist (t1:RR) (t0:RR)):=hl.map_eq;exact hm.trans (congrArg (gaussianReal 0) hnd)
   have hΔW_meas:Measurable ΔW:=(qa t1).sub (qa t0)
   have hq:∀ w:Path,
     ofReal (Real.exp (
      - ∑ j:Fin (M+1),W j w*(w (s j.succ) - w (s j.castSucc))
      - (1 / 2)*∑ j:Fin (M+1),(W j w) ^ 2*((s j.succ:RR) - (s j.castSucc:RR)))) *
     f (fun r=>w (s r) +
      ∑ j:Fin (M+1),if j.succ ≤ r then W j w*((s j.succ:RR) - (s j.castSucc:RR)) else 0) =
     ofReal (Z' w) *
      (ofReal (Real.exp (-h4 w*ΔW w - (h4 w) ^ 2*(Δt:RR) / 2)) *
       f (snoc (Y' w) (ΔW w+h4 w*(Δt:RR)))):=by
    intro w
    have k3 :
      Real.exp (
       - ∑ j:Fin (M+1),W j w*(w (s j.succ) - w (s j.castSucc))
       - (1 / 2)*∑ j:Fin (M+1),(W j w) ^ 2*((s j.succ:RR) - (s j.castSucc:RR))) =
      Z' w*Real.exp (-h4 w*ΔW w - (h4 w) ^ 2*(Δt:RR) / 2):=by
     dsimp only [Z',W',s',h4,ΔW];rw [← Real.exp_add];congr 1;rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc];have h6:(Fin.last M).succ=Fin.last (M+1):=rfl;simp_rw [Fin.succ_castSucc];rw [h6,hΔt_coe];dsimp only [t0,t1];ring
    have k0 :
      (fun r:Fin (M+2)=>w (s r) +
       ∑ j:Fin (M+1),if j.succ ≤ r then W j w*((s j.succ:RR) - (s j.castSucc:RR)) else 0) =
      snoc (Y' w) (ΔW w+h4 w*(Δt:RR)):=by
     ext r;refine Fin.lastCases ?_ (fun i=>?_) r
     · simp only [snoc,Fin.snoc_last,Y',s',W',ΔW,h4,hΔt_coe]
       rw [Fin.sum_univ_castSucc];have h1:∀ j:Fin M,j.succ.castSucc ≤ Fin.last (M+1):=fun _=>Fin.le_last _;have h2:∀ j:Fin M,j.succ ≤ Fin.last M:=fun _=>Fin.le_last _;have h3:(Fin.last M).succ ≤ Fin.last (M+1):=le_refl _;simp only [Fin.succ_castSucc,h1,h2,h3,↓reduceIte];have h6:(Fin.last M).succ=Fin.last (M+1):=rfl;rw [h6];dsimp only [t0,t1];ring
     · simp only [snoc,Fin.snoc_castSucc,Y',s',W']
       rw [Fin.sum_univ_castSucc]
       have k2:¬ (Fin.last M).succ ≤ i.castSucc:=by
        intro h
        have hlt:i.castSucc < (Fin.last M).succ :=
         lt_of_le_of_lt (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i)) Fin.castSucc_lt_succ
        exact not_le_of_gt hlt h
       simp only [k2,↓reduceIte,add_zero,Fin.succ_castSucc,Fin.castSucc_le_castSucc_iff]
    rw [k3,k0,wg (ww (y7 _)),mul_assoc]
   simp_rw [hq];let H:Path->(RR × RR) × (Fin (M+1)->RR):=fun w=>((Z' w,h4 w),Y' w)
   have hg:@Measurable Path ((RR × RR) × (Fin (M+1)->RR)) (past t0) _ H :=
    (hi.prodMk hd).prodMk hj
   have hc:Measurable H:=hg.mono (qt t0) le_rfl;have hx:IndepFun H ΔW P:=h9 hg
   have hv:P.map (fun w=>(H w,ΔW w))=(P.map H).prod (gaussianReal 0 Δt):=by
    rw [← hΔW_law];exact (indepFun_iff_map_prod_eq_prod_map_map hc.aemeasurable hΔW_meas.aemeasurable).mp hx
   let Φ:((RR × RR) × (Fin (M+1)->RR)) × RR->RE:=fun p =>
    ofReal p.1.1.1 *
     (ofReal (Real.exp (-p.1.1.2*p.2 - p.1.1.2 ^ 2*(Δt:RR) / 2)) *
      f (snoc p.1.2 (p.2+p.1.1.2*(Δt:RR))))
   have hΦ_meas:Measurable Φ:=by
    have hm1:Measurable (fun p:((RR × RR) × (Fin (M+1)->RR)) × RR=>ofReal p.1.1.1) :=
     ENNReal.measurable_ofReal.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))
    have hm2:Measurable (fun p:((RR × RR) × (Fin (M+1)->RR)) × RR =>
      ofReal (Real.exp (-p.1.1.2*p.2 - p.1.1.2 ^ 2*(Δt:RR) / 2))):=by
     refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
     have ha:Measurable (fun p:((RR × RR) × (Fin (M+1)->RR)) × RR=>p.1.1.2) :=
      measurable_snd.comp (measurable_fst.comp measurable_fst)
     exact ((ha.neg).mul measurable_snd).sub (((ha.pow_const 2).mul wv).div_const 2)
    have hm3:Measurable (fun p:((RR × RR) × (Fin (M+1)->RR)) × RR =>
      f (snoc p.1.2 (p.2+p.1.1.2*(Δt:RR)))):=by
     have hy:Measurable (fun p:((RR × RR) × (Fin (M+1)->RR)) × RR=>p.1.2) :=
      measurable_snd.comp measurable_fst
     have ha:Measurable (fun p:((RR × RR) × (Fin (M+1)->RR)) × RR=>p.1.1.2) :=
      measurable_snd.comp (measurable_fst.comp measurable_fst)
     exact hf.comp (h0.comp (hy.prodMk (measurable_snd.add (ha.mul wv))))
    exact hm1.mul (hm2.mul hm3)
   have hp :
     ∫⁻ w,ofReal (Z' w) *
      (ofReal (Real.exp (-h4 w*ΔW w - (h4 w) ^ 2*(Δt:RR) / 2)) *
       f (snoc (Y' w) (ΔW w+h4 w*(Δt:RR)))) ∂P =
     ∫⁻ w,ofReal (Z' w)*g (Y' w) ∂P:=by
    have h1:∫⁻ w,Φ (H w,ΔW w) ∂P=∫⁻ p,Φ p ∂(P.map (fun w=>(H w,ΔW w))) :=
     (lintegral_map hΦ_meas (hc.prodMk hΔW_meas)).symm
    rw [hv,lintegral_prod _ hΦ_meas.aemeasurable] at h1
    have hs:∀ q:(RR × RR) × (Fin (M+1)->RR),
      ∫⁻ x,Φ (q,x) ∂(gaussianReal 0 Δt)=ofReal q.1.1*g q.2:=by
     intro q;dsimp only [Φ,g];rw [lintegral_const_mul]
     · congr 1
       exact xh Δt q.1.2
        (hf.comp (h0.comp (measurable_const.prodMk wy)))
     · exact (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (by fun_prop))).mul
        (hf.comp (h0.comp (measurable_const.prodMk (by fun_prop))))
    simp_rw [hs] at h1
    have h2:∫⁻ q,ofReal q.1.1*g q.2 ∂(P.map H) =
      ∫⁻ w,ofReal (Z' w)*g (Y' w) ∂P:=by
     have hm:Measurable (fun q:(RR × RR) × (Fin (M+1)->RR) =>
       ofReal q.1.1*g q.2) :=
      (ENNReal.measurable_ofReal.comp (measurable_fst.comp measurable_fst)).mul
       (hb.comp measurable_snd)
     exact lintegral_map hm hc
    exact h1.trans h2
   rw [hp];have hIH:=z0 hB M s' k1 hh W' hW' g hb;rw [hIH];let X':Path->(Fin (M+1)->RR):=fun w r=>w (s' r)
   have he:@Measurable Path (Fin (M+1)->RR) (past t0) _ X':=by
    let _:MeasurableSpace Path:=past t0;exact measurable_pi_lambda _ h5
   have h8:Measurable X':=he.mono (qt t0) le_rfl;have hw:IndepFun X' ΔW P:=h9 he
   have hu:P.map (fun w=>(X' w,ΔW w))=(P.map X').prod (gaussianReal 0 Δt):=by
    rw [← hΔW_law];exact (indepFun_iff_map_prod_eq_prod_map_map h8.aemeasurable hΔW_meas.aemeasurable).mp hw
   have ho:∫⁻ w,g (X' w) ∂P=∫⁻ w,f (snoc (X' w) (ΔW w)) ∂P:=by
    rw [← lintegral_map hb h8]
    have ht:=lintegral_prod (μ:=P.map X') (ν:=gaussianReal 0 Δt)
     (fun p:(Fin (M+1)->RR) × RR=>f (snoc p.1 p.2)) (hf.comp h0).aemeasurable
    rw [← ht,← hu]
    exact lintegral_map (f:=fun p:(Fin (M+1)->RR) × RR=>f (snoc p.1 p.2))
     (hf.comp h0) (h8.prodMk hΔW_meas)
   rw [ho];congr 1; ext w; congr 1; ext r;refine Fin.lastCases ?_ (fun i=>?_) r
   · simp only [snoc,Fin.snoc_last,X',s',ΔW,t0,t1]
     ring
   · simp only [snoc,Fin.snoc_castSucc,X',s']
lemma v2:∀ {M:ℕ} (f:Fin (M+1)->RR) {a b:Fin (M+1)},a ≤ b ->
  (∑ j:Fin M,if a ≤ j.castSucc/\j.castSucc < b then f j.succ - f j.castSucc else 0) =
   f b - f a
 | 0,f,a,b,_=>by
   have ha:a=0:=Fin.eq_zero a;have hb:b=0:=Fin.eq_zero b;subst ha; subst hb; simp
 | M+1,f,a,b,hab=>by
   rw [Fin.sum_univ_castSucc];refine Fin.lastCases ?_ (fun b'=>?_) b hab
   · intro _
     refine Fin.lastCases ?_ (fun a'=>?_) a
     · simp
     · have hlt:(Fin.last M).castSucc < Fin.last (M+1):=Fin.castSucc_lt_last _
       have hle:a'.castSucc ≤ (Fin.last M).castSucc :=
        Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last a')
       rw [if_pos ⟨hle,hlt⟩];have hih:=v2 (fun r:Fin (M+1)=>f r.castSucc) (Fin.le_last a')
       have heq:(∑ j:Fin M,
         if a'.castSucc ≤ j.castSucc.castSucc/\j.castSucc.castSucc < Fin.last (M+1)
         then f j.castSucc.succ - f j.castSucc.castSucc else 0) =
        ∑ j:Fin M,
         if a' ≤ j.castSucc/\j.castSucc < Fin.last M
         then f j.succ.castSucc - f j.castSucc.castSucc else 0:=by
        refine Finset.sum_congr rfl fun j _=>?_
        have h1:a'.castSucc ≤ j.castSucc.castSucc ↔ a' ≤ j.castSucc :=
         Fin.castSucc_le_castSucc_iff
        have h2:j.castSucc.castSucc < Fin.last (M+1):=Fin.castSucc_lt_last _;have h3:j.castSucc < Fin.last M:=Fin.castSucc_lt_last _;simp only [h1,h2,h3,and_true];rfl
       rw [heq,hih];have h0:(Fin.last M).succ=Fin.last (M+1):=rfl;rw [h0];ring
   · intro hab'
     have h4:a < Fin.last (M+1):=lt_of_le_of_lt hab' (Fin.castSucc_lt_last b');obtain ⟨a',rfl⟩:=Fin.exists_castSucc_eq.mpr (ne_of_lt h4);have h5:a' ≤ b':=Fin.castSucc_le_castSucc_iff.mp hab'
     have h6:¬ (a'.castSucc ≤ (Fin.last M).castSucc/\(Fin.last M).castSucc < b'.castSucc):=by
      intro h;have h1:Fin.last M < b':=Fin.castSucc_lt_castSucc_iff.mp h.2;exact not_lt_of_ge (Fin.le_last b') h1
     rw [if_neg h6,add_zero];have hih:=v2 (fun r:Fin (M+1)=>f r.castSucc) h5
     have heq:(∑ j:Fin M,
       if a'.castSucc ≤ j.castSucc.castSucc/\j.castSucc.castSucc < b'.castSucc
       then f j.castSucc.succ - f j.castSucc.castSucc else 0) =
      ∑ j:Fin M,
       if a' ≤ j.castSucc/\j.castSucc < b'
       then f j.succ.castSucc - f j.castSucc.castSucc else 0:=by
      refine Finset.sum_congr rfl fun j _=>?_
      simp only [Fin.castSucc_le_castSucc_iff,Fin.castSucc_lt_castSucc_iff];rfl
     rw [heq,hih]
structure qm (T:RN) (N:ℕ) where
 τ:Fin (N+1)->RN
 hτ0:τ 0=0
 hτ_mono:Monotone τ
 hτT:τ (Fin.last N)=T
 V:Fin N->Path->RR
 hV_meas:∀ k:Fin N,@Measurable Path RR (past (τ k.castSucc)) _ (V k)
 B:RR
 hB_nn:0 ≤ B
 hV_bd:∀ k w,|V k w| ≤ B
namespace qm
variable {T:RN} {N:ℕ}
noncomputable def eval (c:qm T N) (t:RR) (w:Path):RR :=
 ∑ k:Fin N,if (c.τ k.castSucc:RR) < t/\t ≤ (c.τ k.succ:RR) then c.V k w else 0
noncomputable def driftPath (c:qm T N) (w:Path):Path :=
 ⟨fun t=>∑ k:Fin N,c.V k w*((min t (c.τ k.succ):RN) - (min t (c.τ k.castSucc):RN):RR),
  continuous_finsetSum _ fun _k _=>continuous_const.mul
   ((NNReal.continuous_coe.comp (continuous_id.min wz)).sub
    (NNReal.continuous_coe.comp (continuous_id.min wz)))⟩
noncomputable def shiftMap (c:qm T N) (w:Path):Path :=
 ⟨fun t=>w t+c.driftPath w t,w.continuous.add (c.driftPath w).continuous⟩
noncomputable def mart (c:qm T N) (w:Path):RR :=
 ∑ k:Fin N,c.V k w*(w (c.τ k.succ) - w (c.τ k.castSucc))
noncomputable def energy (c:qm T N) (w:Path):RR :=
 (1 / 2:RR)*∑ k:Fin N,(c.V k w) ^ 2*((c.τ k.succ:RR) - (c.τ k.castSucc:RR))
noncomputable def logLik (c:qm T N) (w:Path):RR :=
 -c.mart w - c.energy w
noncomputable def radon (c:qm T N) (w:Path):RR :=
 Real.exp (c.logLik w)
lemma V_measurable (c:qm T N) (k:Fin N):Measurable (c.V k) :=
 (c.hV_meas k).mono (qt _) le_rfl
lemma driftPath_eval_measurable (c:qm T N) (t:RN) :
  Measurable (fun w:Path=>c.driftPath w t):=by
 change Measurable fun w:Path =>
  ∑ k:Fin N,c.V k w*((min t (c.τ k.succ):RN) - (min t (c.τ k.castSucc):RN):RR)
 exact Finset.measurable_sum _ fun k _=>(c.V_measurable k).mul wv
lemma shiftMap_measurable (c:qm T N):Measurable c.shiftMap:=by
 change @Measurable Path Path (borel Path) (borel Path) c.shiftMap;rw [measurable_iff_comap_le];conv_lhs=>rw [vh]
 rw [MeasurableSpace.comap_iSup];refine iSup_le fun t=>?_
 rw [MeasurableSpace.comap_comp];change MeasurableSpace.comap (fun w:Path=>w t+c.driftPath w t) (borel RR) ≤ borel Path;exact ((qa t).add (c.driftPath_eval_measurable t)).comap_le
lemma mart_measurable (c:qm T N):Measurable c.mart :=
 Finset.measurable_sum _ fun k _ =>
  (c.V_measurable k).mul ((qa _).sub (qa _))
lemma energy_measurable (c:qm T N):Measurable c.energy :=
 measurable_const.mul (Finset.measurable_sum _ fun k _ =>
  ((c.V_measurable k).pow_const 2).mul wv)
lemma logLik_measurable (c:qm T N):Measurable c.logLik :=
 c.mart_measurable.neg.sub c.energy_measurable
lemma radon_measurable (c:qm T N):Measurable c.radon :=
 Real.continuous_exp.measurable.comp c.logLik_measurable
lemma energy_nonneg (c:qm T N) (w:Path):0 ≤ c.energy w:=by
 unfold energy;refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _=>?_)
 have hle:(c.τ k.castSucc:RR) ≤ (c.τ k.succ:RR) :=
  wl.mpr (c.hτ_mono (Fin.castSucc_le_succ k))
 exact mul_nonneg (wr _) (sub_nonneg.mpr hle)
lemma energy_le (c:qm T N) (w:Path) :
  c.energy w ≤ (1 / 2)*c.B ^ 2*(T:RR):=by
 unfold energy
 have h3:∑ k:Fin N,(c.V k w) ^ 2*((c.τ k.succ:RR) - (c.τ k.castSucc:RR)) ≤
   ∑ k:Fin N,c.B ^ 2*((c.τ k.succ:RR) - (c.τ k.castSucc:RR)):=by
  refine Finset.sum_le_sum fun k _=>?_
  have hle:0 ≤ (c.τ k.succ:RR) - (c.τ k.castSucc:RR) :=
   sub_nonneg.mpr (wl.mpr (c.hτ_mono (Fin.castSucc_le_succ k)))
  have hsq:(c.V k w) ^ 2 ≤ c.B ^ 2:=qz c.hB_nn (c.hV_bd k w);exact wu hsq hle
 have h2:∑ k:Fin N,((c.τ k.succ:RR) - (c.τ k.castSucc:RR))=(T:RR):=by
  have h1:=v2 (fun i:Fin (N+1)=>(c.τ i:RR)) (Fin.zero_le (Fin.last N))
  have h0:∀ k:Fin N,(0:Fin (N+1)) ≤ k.castSucc/\k.castSucc < Fin.last N :=
   fun k=>⟨Fin.zero_le _,Fin.castSucc_lt_last k⟩
  simp only [h0,c.hτT,c.hτ0,NNReal.coe_zero,sub_zero] at h1;exact h1
 calc (1 / 2)*∑ k:Fin N,(c.V k w) ^ 2*((c.τ k.succ:RR) - (c.τ k.castSucc:RR))
     ≤ (1 / 2)*∑ k:Fin N,c.B ^ 2*((c.τ k.succ:RR) - (c.τ k.castSucc:RR)) :=
       wt h3 (by positivity)
   _ = (1 / 2)*(c.B ^ 2*∑ k:Fin N,((c.τ k.succ:RR) - (c.τ k.castSucc:RR))):=by
       rw [← Finset.mul_sum]
   _ = (1 / 2)*c.B ^ 2*(T:RR):=by rw [h2]; ring
lemma intervalIntegral_eval (c:qm T N) (w:Path) (t:RN) :
  ∫ s in (0:RR)..(t:RR),c.eval s w=c.driftPath w t:=by
 unfold eval driftPath;rw [wb (y8 t)]
 have h3:∀ k:Fin N,
   IntegrableOn (fun s:RR=>if (c.τ k.castSucc:RR) < s/\s ≤ (c.τ k.succ:RR) then c.V k w else 0)
    (Ioc (0:RR) (t:RR)) volume:=by
  intro k
  have heq:(fun s:RR=>if (c.τ k.castSucc:RR) < s/\s ≤ (c.τ k.succ:RR) then c.V k w else 0) =
    (Ioc (c.τ k.castSucc:RR) (c.τ k.succ:RR)).indicator (fun _=>c.V k w):=by
   ext s; simp [Set.indicator,Set.mem_Ioc]
  rw [heq];exact (integrableOn_const (hs:=w2.ne)).indicator wc
 rw [integral_finsetSum _ fun k _=>h3 k];refine Finset.sum_congr rfl fun k _=>?_
 have heq:(fun s:RR=>if (c.τ k.castSucc:RR) < s/\s ≤ (c.τ k.succ:RR) then c.V k w else 0) =
   (Ioc (c.τ k.castSucc:RR) (c.τ k.succ:RR)).indicator (fun _=>c.V k w):=by
  ext s; simp [Set.indicator,Set.mem_Ioc]
 rw [heq,setIntegral_indicator wc,setIntegral_const,smul_eq_mul,mul_comm];congr 1
 have h2:Ioc (0:RR) (t:RR) ∩ Ioc (c.τ k.castSucc:RR) (c.τ k.succ:RR) =
   Ioc (c.τ k.castSucc:RR) (min (t:RR) (c.τ k.succ:RR)):=by
  rw [Set.Ioc_inter_Ioc,max_eq_right (y8 _)]
 rw [h2,Measure.real,Real.volume_Ioc];have hle_τ:c.τ k.castSucc ≤ c.τ k.succ:=c.hτ_mono (Fin.castSucc_le_succ k);by_cases ht:c.τ k.castSucc ≤ t
 · have h1:0 ≤ min (t:RR) (c.τ k.succ:RR) - (c.τ k.castSucc:RR):=by
    exact sub_nonneg.mpr (le_min (wl.mpr ht) (wl.mpr hle_τ))
   rw [wi h1,min_eq_right ht];rfl
 · push Not at ht
   have h0:min (t:RR) (c.τ k.succ:RR) - (c.τ k.castSucc:RR) ≤ 0:=by
    have:min (t:RR) (c.τ k.succ:RR) ≤ (t:RR):=min_le_left _ _
    have ht':(t:RR) < (c.τ k.castSucc:RR):=wm.mpr ht;linarith
   rw [ENNReal.ofReal_eq_zero.mpr h0,ENNReal.toReal_zero,
    min_eq_left (ww ht),min_eq_left (le_trans (ww ht) hle_τ),sub_self]
lemma eval_sq (c:qm T N) (t:RR) (w:Path) :
  (c.eval t w) ^ 2 =
   ∑ k:Fin N,if (c.τ k.castSucc:RR) < t/\t ≤ (c.τ k.succ:RR) then (c.V k w) ^ 2 else 0:=by
 unfold eval
 have h2:∀ j k:Fin N,j ≠ k ->
   ¬ (((c.τ j.castSucc:RR) < t/\t ≤ (c.τ j.succ:RR)) /\
     ((c.τ k.castSucc:RR) < t/\t ≤ (c.τ k.succ:RR))):=by
  intro j k hjk ⟨hj,hk⟩;rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hle:c.τ j.succ ≤ c.τ k.castSucc:=c.hτ_mono (Fin.succ_le_castSucc_iff.mpr hlt)
    have h3:(c.τ j.succ:RR) ≤ (c.τ k.castSucc:RR):=wl.mpr hle;linarith
  · have hle:c.τ k.succ ≤ c.τ j.castSucc:=c.hτ_mono (Fin.succ_le_castSucc_iff.mpr hgt)
    have h3:(c.τ k.succ:RR) ≤ (c.τ j.castSucc:RR):=wl.mpr hle;linarith
 by_cases hex:∃ k:Fin N,(c.τ k.castSucc:RR) < t/\t ≤ (c.τ k.succ:RR)
 · obtain ⟨k0,hk0⟩:=hex
   have h1:∀ j:Fin N,((c.τ j.castSucc:RR) < t/\t ≤ (c.τ j.succ:RR)) ↔ j=k0:=by
    intro j;constructor
    · intro hj; by_contra hne; exact h2 j k0 hne ⟨hj,hk0⟩
    · rintro rfl; exact hk0
   simp [h1]
 · push Not at hex
   have h0:∀ j:Fin N,¬ ((c.τ j.castSucc:RR) < t/\t ≤ (c.τ j.succ:RR)) :=
    fun j h=>(not_le_of_gt h.1) (by
     have:=hex j h.1; linarith [h.2])
   simp [h0]
lemma eval_sq_le (c:qm T N) (t:RR) (w:Path):(c.eval t w) ^ 2 ≤ c.B ^ 2:=by
 rw [c.eval_sq];by_cases hex:∃ k:Fin N,(c.τ k.castSucc:RR) < t/\t ≤ (c.τ k.succ:RR)
 · obtain ⟨k0,hk0⟩:=hex
   have h1:∀ j:Fin N,((c.τ j.castSucc:RR) < t/\t ≤ (c.τ j.succ:RR)) ↔ j=k0:=by
    intro j; constructor
    · intro hj; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have:=wl.mpr (c.hτ_mono (Fin.succ_le_castSucc_iff.mpr hlt)); linarith [hj.2,hk0.1]
      · have:=wl.mpr (c.hτ_mono (Fin.succ_le_castSucc_iff.mpr hgt)); linarith [hk0.2,hj.1]
    · rintro rfl; exact hk0
   simp only [h1,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte];exact qz c.hB_nn (c.hV_bd k0 w)
 · push Not at hex
   have h0:∀ j:Fin N,¬ ((c.τ j.castSucc:RR) < t/\t ≤ (c.τ j.succ:RR)) :=
    fun j h=>not_lt_of_ge h.2 (hex j h.1)
   simp [h0,wr]
lemma eval_abs_le (c:qm T N) (t:RR) (w:Path):|c.eval t w| ≤ c.B:=by
 have h:=c.eval_sq_le t w;have h1:|c.eval t w| ^ 2 ≤ c.B ^ 2:=by rwa [sq_abs]
 nlinarith [ws (c.eval t w),c.hB_nn]
lemma integral_eval_sq (c:qm T N) (w:Path) :
  (1 / 2:RR)*∫ s in Ioc (0:RR) (T:RR),(c.eval s w) ^ 2=c.energy w:=by
 simp_rw [c.eval_sq];unfold energy;congr 1
 have h2:∀ k:Fin N,
   IntegrableOn (fun s:RR=>if (c.τ k.castSucc:RR) < s/\s ≤ (c.τ k.succ:RR) then (c.V k w) ^ 2 else 0)
    (Ioc (0:RR) (T:RR)) volume:=by
  intro k
  have heq:(fun s:RR=>if (c.τ k.castSucc:RR) < s/\s ≤ (c.τ k.succ:RR) then (c.V k w) ^ 2 else 0) =
    (Ioc (c.τ k.castSucc:RR) (c.τ k.succ:RR)).indicator (fun _=>(c.V k w) ^ 2):=by
   ext s; simp [Set.indicator,Set.mem_Ioc]
  rw [heq];exact (integrableOn_const (hs:=w2.ne)).indicator wc
 rw [integral_finsetSum _ fun k _=>h2 k];refine Finset.sum_congr rfl fun k _=>?_
 have heq:(fun s:RR=>if (c.τ k.castSucc:RR) < s/\s ≤ (c.τ k.succ:RR) then (c.V k w) ^ 2 else 0) =
   (Ioc (c.τ k.castSucc:RR) (c.τ k.succ:RR)).indicator (fun _=>(c.V k w) ^ 2):=by
  ext s; simp [Set.indicator,Set.mem_Ioc]
 rw [heq,setIntegral_indicator wc,setIntegral_const,smul_eq_mul,mul_comm];congr 1
 have h0:Ioc (c.τ k.castSucc:RR) (c.τ k.succ:RR) ⊆ Ioc (0:RR) (T:RR):=by
  intro x hx;refine ⟨lt_of_le_of_lt (y8 _) hx.1,?_⟩
  have h1:c.τ k.succ ≤ T:=(c.hτ_mono (Fin.le_last _)).trans (le_of_eq c.hτT);exact le_trans hx.2 (wl.mpr h1)
 rw [Set.inter_eq_right.mpr h0,Measure.real,Real.volume_Ioc,wi];exact sub_nonneg.mpr (wl.mpr (c.hτ_mono (Fin.castSucc_le_succ k)))
lemma lintegral_radon_mul_finDim {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun t w=>w t) P) (c:qm T N) (I:Finset RN)
  (f:(I->RR)->RE) (hf:Measurable f) :
  ∫⁻ w,ofReal (c.radon w)*f (fun t=>c.shiftMap w t.val) ∂P =
   ∫⁻ w,f (fun t=>w t.val) ∂P:=by
 classical
 let S:Finset RN:=insert 0 (insert T (I ∪ Finset.univ.image c.τ));have h0S:(0:RN) ∈ S:=Finset.mem_insert_self 0 _;have hm:0 < S.card:=Finset.card_pos.mpr ⟨0,h0S⟩;let M:ℕ:=S.card - 1;have hg:S.card=M+1:=(Nat.sub_add_cancel hm).symm;let e:Fin (M+1) ↪o RN:=S.orderEmbOfFin hg;let s:Fin (M+1)->RN:=e;have h4:Monotone s:=e.monotone;have hb:StrictMono s:=e.strictMono;have h9:Set.range s=(S:Set RN):=Finset.range_orderEmbOfFin S hg
 have hs0:s 0=0:=by
  have hc:(0:RN) ∈ Set.range s:=by rw [h9]; exact h0S
  obtain ⟨i,hi⟩:=hc;exact le_antisymm (by rw [← hi]; exact h4 (Fin.zero_le i)) zero_le
 have hτ_in:∀ i:Fin (N+1),∃ r:Fin (M+1),s r=c.τ i:=by
  intro i
  have hc:c.τ i ∈ Set.range s:=by
   rw [h9]
   exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem c.τ (Finset.mem_univ i))))
  exact hc
 let idx:Fin (N+1)->Fin (M+1):=fun i=>Classical.choose (hτ_in i);have h0:∀ i:Fin (N+1),s (idx i)=c.τ i:=fun i=>Classical.choose_spec (hτ_in i)
 have h3:Monotone idx:=by
  intro a b hab;exact hb.le_iff_le.mp (by rw [h0 a,h0 b]; exact c.hτ_mono hab)
 have hh:∀ t:I,∃ r:Fin (M+1),s r=t.val:=by
  intro t
  have hc:t.val ∈ Set.range s:=by
   rw [h9];exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ t.2))
  exact hc
 let idxI:I->Fin (M+1):=fun t=>Classical.choose (hh t);have h7:∀ t:I,s (idxI t)=t.val:=fun t=>Classical.choose_spec (hh t)
 let W:Fin M->Path->RR:=fun j w =>
  ∑ k:Fin N,if idx k.castSucc ≤ j.castSucc/\j.castSucc < idx k.succ then c.V k w else 0
 have he:∀ j:Fin M,@Measurable Path RR (past (s j.castSucc)) _ (W j):=by
  intro j;refine Finset.measurable_sum _ fun k _=>?_
  by_cases h:idx k.castSucc ≤ j.castSucc/\j.castSucc < idx k.succ
  · simp only [if_pos h]
    have hle:c.τ k.castSucc ≤ s j.castSucc:=by
     rw [← h0 k.castSucc]; exact h4 h.1
    exact (c.hV_meas k).mono (v0 hle) le_rfl
  · simp only [if_neg h]; exact wv
 have hs:∀ (j:Fin M) (k1 k2:Fin N),k1 ≠ k2 ->
   ¬ ((idx k1.castSucc ≤ j.castSucc/\j.castSucc < idx k1.succ) /\
     (idx k2.castSucc ≤ j.castSucc/\j.castSucc < idx k2.succ)):=by
  intro j k1 k2 hne ⟨h1,h2⟩;rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle:idx k1.succ ≤ idx k2.castSucc:=h3 (Fin.succ_le_castSucc_iff.mpr hlt)
    exact not_lt_of_ge (le_trans hle h2.1) h1.2
  · have hle:idx k2.succ ≤ idx k1.castSucc:=h3 (Fin.succ_le_castSucc_iff.mpr hgt)
    exact not_lt_of_ge (le_trans hle h1.1) h2.2
 have ht:∀ (j:Fin M) (w:Path),
   (W j w) ^ 2=∑ k:Fin N,
    if idx k.castSucc ≤ j.castSucc/\j.castSucc < idx k.succ then (c.V k w) ^ 2 else 0:=by
  intro j w;dsimp only [W];by_cases hex:∃ k:Fin N,idx k.castSucc ≤ j.castSucc/\j.castSucc < idx k.succ
  · obtain ⟨k₀,hk0⟩:=hex
    have hn:∀ k:Fin N,(idx k.castSucc ≤ j.castSucc/\j.castSucc < idx k.succ) ↔ k=k₀:=by
     intro k; constructor
     · intro hk; by_contra hne; exact hs j k k₀ hne ⟨hk,hk0⟩
     · rintro rfl; exact hk0
    simp [hn]
  · push Not at hex
    have hj:∀ k:Fin N,¬ (idx k.castSucc ≤ j.castSucc/\j.castSucc < idx k.succ) :=
     fun k h=>not_le_of_gt h.2 (hex k h.1)
    simp [hj]
 have ha:∀ w:Path,
   ∑ j:Fin M,W j w*(w (s j.succ) - w (s j.castSucc))=c.mart w:=by
  intro w;dsimp only [W,mart];simp_rw [Finset.sum_mul,ite_mul,zero_mul];rw [Finset.sum_comm];refine Finset.sum_congr rfl fun k _=>?_
  have heq:(∑ j:Fin M,
    if idx k.castSucc ≤ j.castSucc/\j.castSucc < idx k.succ
    then c.V k w*(w (s j.succ) - w (s j.castSucc)) else 0) =
   c.V k w*∑ j:Fin M,
    if idx k.castSucc ≤ j.castSucc/\j.castSucc < idx k.succ
    then w (s j.succ) - w (s j.castSucc) else 0:=by
   rw [Finset.mul_sum];refine Finset.sum_congr rfl fun j _=>by split_ifs <;> ring
  rw [heq,v2 (fun r=>w (s r)) (h3 (Fin.castSucc_le_succ k)),
   h0,h0]
 have h6:∀ w:Path,
   (1 / 2)*∑ j:Fin M,(W j w) ^ 2*((s j.succ:RR) - (s j.castSucc:RR))=c.energy w:=by
  intro w;simp_rw [ht,Finset.sum_mul,ite_mul,zero_mul];rw [Finset.sum_comm];unfold energy;congr 1;refine Finset.sum_congr rfl fun k _=>?_
  have heq:(∑ j:Fin M,
    if idx k.castSucc ≤ j.castSucc/\j.castSucc < idx k.succ
    then (c.V k w) ^ 2*((s j.succ:RR) - (s j.castSucc:RR)) else 0) =
   (c.V k w) ^ 2*∑ j:Fin M,
    if idx k.castSucc ≤ j.castSucc/\j.castSucc < idx k.succ
    then (s j.succ:RR) - (s j.castSucc:RR) else 0:=by
   rw [Finset.mul_sum];refine Finset.sum_congr rfl fun j _=>by split_ifs <;> ring
  rw [heq,v2 (fun r=>(s r:RR)) (h3 (Fin.castSucc_le_succ k)),
   h0,h0]
 have h8:∀ (w:Path) (r:Fin (M+1)),
   (∑ j:Fin M,if j.succ ≤ r then W j w*((s j.succ:RR) - (s j.castSucc:RR)) else 0) =
    c.driftPath w (s r):=by
  intro w r;dsimp only [W,driftPath];simp_rw [Finset.sum_mul,ite_mul,zero_mul]
  have ho:∀ j:Fin M,
    (if j.succ ≤ r then ∑ k:Fin N,
     if idx k.castSucc ≤ j.castSucc/\j.castSucc < idx k.succ
     then c.V k w*((s j.succ:RR) - (s j.castSucc:RR)) else 0 else 0) =
    ∑ k:Fin N,
     if min r (idx k.castSucc) ≤ j.castSucc/\j.castSucc < min r (idx k.succ)
     then c.V k w*((s j.succ:RR) - (s j.castSucc:RR)) else 0:=by
   intro j;by_cases hjr:j.succ ≤ r
   · rw [if_pos hjr]
     have hr:j.castSucc < r:=lt_of_lt_of_le Fin.castSucc_lt_succ hjr;refine Finset.sum_congr rfl fun k _=>?_
     have k0:(idx k.castSucc ≤ j.castSucc/\j.castSucc < idx k.succ) ↔
       (min r (idx k.castSucc) ≤ j.castSucc/\j.castSucc < min r (idx k.succ)):=by
      constructor
      · intro ⟨h1,h2⟩
        exact ⟨le_trans (min_le_right _ _) h1,lt_min hr h2⟩
      · intro ⟨h1,h2⟩
        have hx:j.castSucc < idx k.succ:=lt_of_lt_of_le h2 (min_le_right _ _)
        have hz:idx k.castSucc ≤ j.castSucc:=by
         rcases le_total r (idx k.castSucc) with h | h
         · rw [min_eq_left h] at h1
           exact absurd h1 (not_le_of_gt hr)
         · rwa [min_eq_right h] at h1
        exact ⟨hz,hx⟩
     simp only [k0]
   · rw [if_neg hjr]
     have hu:r ≤ j.castSucc:=by
      have:r < j.succ:=lt_of_not_ge hjr
      exact Fin.le_castSucc_iff.mpr this
     symm
     refine Finset.sum_eq_zero fun k _=>?_
     have hw:¬ (min r (idx k.castSucc) ≤ j.castSucc/\j.castSucc < min r (idx k.succ)):=by
      intro h;have:j.castSucc < r:=lt_of_lt_of_le h.2 (min_le_left _ _)
      exact not_lt_of_ge hu this
     rw [if_neg hw]
  simp_rw [ho];rw [Finset.sum_comm];refine Finset.sum_congr rfl fun k _=>?_
  have heq:(∑ j:Fin M,
    if min r (idx k.castSucc) ≤ j.castSucc/\j.castSucc < min r (idx k.succ)
    then c.V k w*((s j.succ:RR) - (s j.castSucc:RR)) else 0) =
   c.V k w*∑ j:Fin M,
    if min r (idx k.castSucc) ≤ j.castSucc/\j.castSucc < min r (idx k.succ)
    then (s j.succ:RR) - (s j.castSucc:RR) else 0:=by
   rw [Finset.mul_sum];refine Finset.sum_congr rfl fun j _=>by split_ifs <;> ring
  have hd:min r (idx k.castSucc) ≤ min r (idx k.succ) :=
   min_le_min_left r (h3 (Fin.castSucc_le_succ k))
  rw [heq,v2 (fun q=>(s q:RR)) hd]
  have hq:s (min r (idx k.succ))=min (s r) (c.τ k.succ):=by
   rw [h4.map_min,h0]
  have hp:s (min r (idx k.castSucc))=min (s r) (c.τ k.castSucc):=by
   rw [h4.map_min,h0]
  rw [hq,hp]
 let h5:(Fin (M+1)->RR)->RE:=fun y=>f (fun t=>y (idxI t))
 have hl:Measurable h5 :=
  hf.comp (measurable_pi_lambda _ fun t=>measurable_pi_apply (idxI t))
 have hG:=z0 hB M s hs0 h4 W he h5 hl
 have hy:(fun w:Path=>ofReal (c.radon w)*f (fun t=>c.shiftMap w t.val)) =
   fun w=>ofReal (Real.exp (
    - ∑ j:Fin M,W j w*(w (s j.succ) - w (s j.castSucc))
    - (1 / 2)*∑ j:Fin M,(W j w) ^ 2*((s j.succ:RR) - (s j.castSucc:RR)))) *
   h5 (fun r=>w (s r) +
    ∑ j:Fin M,if j.succ ≤ r then W j w*((s j.succ:RR) - (s j.castSucc:RR)) else 0):=by
  ext w;dsimp only [radon,logLik,h5,shiftMap];rw [ha w,h6 w];congr 2; ext t;rw [h8 w (idxI t),h7 t];rfl
 have hv:(fun w:Path=>f (fun t=>w t.val)) =
   fun w=>h5 (fun r=>w (s r)):=by
  ext w; dsimp only [h5]; congr 1; ext t; rw [h7 t]
 rw [hy,hv];exact hG
lemma lintegral_radon {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun t w=>w t) P) (c:qm T N) :
  ∫⁻ w,ofReal (c.radon w) ∂P=1:=by
 have h:=c.lintegral_radon_mul_finDim hB ∅ (fun _=>1) wv;simpa using h
lemma map_shiftMap_withDensity {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun t w=>w t) P) (c:qm T N) :
  (P.withDensity (fun w=>ofReal (c.radon w))).map c.shiftMap=P:=by
 let Q:Measure Path:=P.withDensity (fun w=>ofReal (c.radon w))
 have h3:IsProbabilityMeasure Q:=by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ];exact c.lintegral_radon hB
 have h2:IsProbabilityMeasure (Q.map c.shiftMap) :=
  Measure.isProbabilityMeasure_map c.shiftMap_measurable.aemeasurable
 refine zh fun I=>?_
 ext A hA
 have h0:Measurable (fun w:Path=>fun t:I=>w t.val) :=
  measurable_pi_lambda _ fun t=>qa t.val
 rw [Measure.map_apply h0 hA,Measure.map_apply h0 hA,
  Measure.map_apply c.shiftMap_measurable (h0 hA)]
 change P.withDensity (fun w=>ofReal (c.radon w)) _=_
 rw [withDensity_apply _ (c.shiftMap_measurable (h0 hA)),
  ← lintegral_indicator (c.shiftMap_measurable (h0 hA))]
 have h1:=c.lintegral_radon_mul_finDim hB I (A.indicator (fun _=>(1:RE)))
  (measurable_const.indicator hA)
 have h5:(fun w:Path =>
   (c.shiftMap ⁻¹' ((fun w:Path=>fun t:I=>w t.val) ⁻¹' A)).indicator
    (fun w=>ofReal (c.radon w)) w) =
   fun w=>ofReal (c.radon w) *
    A.indicator (fun _=>(1:RE)) (fun t=>c.shiftMap w t.val):=by
  ext w; by_cases h:(fun t:I=>c.shiftMap w t.val) ∈ A <;> simp [h]
 have h4:∫⁻ w,A.indicator (fun _=>(1:RE)) (fun t=>w t.val) ∂P =
   P ((fun w:Path=>fun t:I=>w t.val) ⁻¹' A):=by
  have heq:(fun w:Path=>A.indicator (fun _=>(1:RE)) (fun t=>w t.val)) =
    ((fun w:Path=>fun t:I=>w t.val) ⁻¹' A).indicator (1:Path->RE):=by
   ext w; by_cases h:(fun t:I=>w t.val) ∈ A <;> simp [h]
  rw [heq,lintegral_indicator_one (h0 hA)]
 rw [h5,h1,h4]
lemma zt {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun t w=>w t) P) (s t:RN) :
  MemLp (fun w:Path=>w t - w s) 2 P:=by
 have hl:=hB.toIsPreBrownianReal.hasLaw_sub t s;have h2:P.map (fun w:Path=>w t - w s)=gaussianReal 0 (nndist (t:RR) (s:RR)):=hl.map_eq
 have h1:Measurable (fun w:Path=>w t - w s) :=
  (qa t).sub (qa s)
 have h0:MemLp (id:RR->RR) 2 (P.map (fun w=>w t - w s)):=by
  rw [h2]; exact memLp_id_gaussianReal 2
 exact (memLp_map_measure_iff h0.aestronglyMeasurable h1.aemeasurable).mp h0
lemma xr {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun t w=>w t) P) (s t:RN) :
  ∫ w:Path,(w t - w s) ∂P=0:=by
 have hl:=hB.toIsPreBrownianReal.hasLaw_sub t s;have h2:P.map (fun w:Path=>w t - w s)=gaussianReal 0 (nndist (t:RR) (s:RR)):=hl.map_eq
 have h0:Measurable (fun w:Path=>w t - w s) :=
  (qa t).sub (qa s)
 have h1:∫ w:Path,(w t - w s) ∂P=∫ x:RR,x ∂(P.map (fun w=>w t - w s)) :=
  (integral_map h0.aemeasurable aestronglyMeasurable_id).symm
 rw [h1,h2,integral_id_gaussianReal]
lemma yb {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun t w=>w t) P) {s t:RN} (hst:s ≤ t) :
  ∫ w:Path,(w t - w s) ^ 2 ∂P=(t:RR) - (s:RR):=by
 have hl:=hB.toIsPreBrownianReal.hasLaw_sub t s;have h2:P.map (fun w:Path=>w t - w s)=gaussianReal 0 (nndist (t:RR) (s:RR)):=hl.map_eq
 have h0:Measurable (fun w:Path=>w t - w s) :=
  (qa t).sub (qa s)
 have h1:∫ w:Path,(w t - w s) ^ 2 ∂P=∫ x:RR,x ^ 2 ∂(P.map (fun w=>w t - w s)) :=
  (integral_map h0.aemeasurable (continuous_pow 2).aestronglyMeasurable).symm
 rw [h1,h2,xz];simp only [coe_nndist,wo];exact wp (sub_nonneg.mpr (wl.mpr hst))
lemma x1 {P:Measure Path} [IsProbabilityMeasure P]
  {f g:Path->RR} {B:RR} (_hB:0 ≤ B) (hf:Measurable f) (h0:∀ w,|f w| ≤ B)
  (hg:MemLp g 2 P):MemLp (fun w=>f w*g w) 2 P:=by
 refine (hg.norm.const_mul B).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  (wa fun w=>?_)
 rw [y6,abs_mul];exact wu (h0 w) (ws _)
lemma vw {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun t w=>w t) P) {s t:RN} (hst:s ≤ t)
  {f:Path->RR} (hf:@Measurable Path RR (past s) _ f) :
  IndepFun f (fun w:Path=>w t - w s) P:=by
 have h0:=zz hB s hf;have hΔ:s+(t - s)=t:=add_tsub_cancel_of_le hst
 have heq:(fun w:Path=>w t - w s) =
   (fun g:RN->RR=>g (t - s)) ∘ (fun w:Path=>fun u:RN=>w (s+u) - w s):=by
  ext w; simp [hΔ]
 rw [heq];exact (h0.comp (measurable_pi_apply (t - s)) wy).symm
lemma integrable_mart {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun t w=>w t) P) (c:qm T N) :
  Integrable c.mart P:=by
 refine integrable_finsetSum _ fun k _=>?_
 have h0:Integrable (fun w:Path=>w (c.τ k.succ) - w (c.τ k.castSucc)) P :=
  (zt hB _ _).integrable one_le_two
 exact h0.bdd_mul (c.V_measurable k).aestronglyMeasurable
  (wa fun w=>by simpa [y6] using c.hV_bd k w)
lemma integrable_energy {P:Measure Path} [IsProbabilityMeasure P] (c:qm T N) :
  Integrable c.energy P:=by
 refine Integrable.of_bound c.energy_measurable.aestronglyMeasurable
  ((1 / 2)*c.B ^ 2*(T:RR)) (wa fun w=>?_)
 rw [y6,wp (c.energy_nonneg w)];exact c.energy_le w
lemma integrable_logLik {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun t w=>w t) P) (c:qm T N) :
  Integrable c.logLik P :=
 (c.integrable_mart hB).neg.sub c.integrable_energy
lemma integrable_radon {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun t w=>w t) P) (c:qm T N) :
  Integrable c.radon P:=by
 refine ⟨c.radon_measurable.aestronglyMeasurable,?_⟩
 have hnn:0 ≤ᵐ[P] c.radon:=wa fun w=>ww (y7 _);rw [hasFiniteIntegral_iff_ofReal hnn,c.lintegral_radon hB];exact ENNReal.one_lt_top
lemma integral_mart_eq_zero {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun t w=>w t) P) (c:qm T N) :
  ∫ w,c.mart w ∂P=0:=by
 unfold mart;rw [integral_finsetSum]
 · refine Finset.sum_eq_zero fun k _=>?_
   have h0:=vw hB (c.hτ_mono (Fin.castSucc_le_succ k)) (c.hV_meas k)
   rw [h0.integral_fun_mul_eq_mul_integral (c.V_measurable k).aestronglyMeasurable
    ((qa _).sub (qa _)).aestronglyMeasurable,
    xr hB,mul_zero]
 · intro k _
   have h1:Integrable (fun w:Path=>w (c.τ k.succ) - w (c.τ k.castSucc)) P :=
    (zt hB _ _).integrable one_le_two
   exact h1.bdd_mul (c.V_measurable k).aestronglyMeasurable
    (wa fun w=>by simpa [y6] using c.hV_bd k w)
lemma integral_mart_sq_eq {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun t w=>w t) P) (c:qm T N) :
  ∫ w,(c.mart w) ^ 2 ∂P=2*∫ w,c.energy w ∂P:=by
 let term:Fin N->Path->RR:=fun k w=>c.V k w*(w (c.τ k.succ) - w (c.τ k.castSucc))
 have h1:∀ k:Fin N,MemLp (term k) 2 P:=fun k =>
  x1 c.hB_nn (c.V_measurable k) (c.hV_bd k)
   (zt hB (c.τ k.castSucc) (c.τ k.succ))
 have h3:∀ w:Path,
   (c.mart w) ^ 2=∑ j:Fin N,∑ k:Fin N,term j w*term k w:=by
  intro w;dsimp only [mart,term];rw [sq,Finset.sum_mul];refine Finset.sum_congr rfl fun j _=>Finset.mul_sum _ _ _
 simp_rw [h3]
 have h2:∀ j k:Fin N,Integrable (fun w=>term j w*term k w) P :=
  fun j k=>(h1 j).integrable_mul (h1 k)
 rw [integral_finsetSum _ fun j _=>integrable_finsetSum _ fun k _=>h2 j k]
 have h5:∀ j k:Fin N,j < k->∫ w,term j w*term k w ∂P=0:=by
  intro j k hjk;have hτjk:c.τ j.succ ≤ c.τ k.castSucc:=c.hτ_mono (Fin.succ_le_castSucc_iff.mpr hjk)
  have hτjj:c.τ j.castSucc ≤ c.τ k.castSucc :=
   le_trans (c.hτ_mono (Fin.castSucc_le_succ j)) hτjk
  have h0:∀ t:RN,t ≤ c.τ k.castSucc ->
    @Measurable Path RR (past (c.τ k.castSucc)) _ (fun w=>w t):=by
   intro t ht
   have hm:@Measurable Path RR (past t) _ (fun w=>w t):=by
    unfold past
    have hle:MeasurableSpace.comap (fun w:Path=>w t) (borel RR) ≤
      ⨆ u:Set.Iic t,MeasurableSpace.comap (fun w:Path=>w u.val) (borel RR) :=
     le_iSup (fun u:Set.Iic t=>MeasurableSpace.comap (fun w:Path=>w u.val) (borel RR))
      ⟨t,Set.mem_Iic.mpr (le_refl _)⟩
    exact fun A hA=>hle _ ⟨A,hA,rfl⟩
   exact hm.mono (v0 ht) le_rfl
  have h4:@Measurable Path RR (past (c.τ k.castSucc)) _
    (fun w=>term j w*c.V k w) :=
   (((c.hV_meas j).mono (v0 hτjj) le_rfl).mul
    ((h0 _ hτjk).sub (h0 _ hτjj))).mul (c.hV_meas k)
  have h7:=vw hB (c.hτ_mono (Fin.castSucc_le_succ k)) h4
  have heq:(fun w=>term j w*term k w) =
    fun w=>(term j w*c.V k w)*(w (c.τ k.succ) - w (c.τ k.castSucc)):=by
   ext w; dsimp only [term]; ring
  rw [heq,h7.integral_fun_mul_eq_mul_integral
   (h4.mono (qt _) le_rfl).aestronglyMeasurable
   ((qa _).sub (qa _)).aestronglyMeasurable,
   xr hB,mul_zero]
 have h9:∀ k:Fin N,
   ∫ w,term k w*term k w ∂P =
    (∫ w,(c.V k w) ^ 2 ∂P)*((c.τ k.succ:RR) - (c.τ k.castSucc:RR)):=by
  intro k
  have h6:@Measurable Path RR (past (c.τ k.castSucc)) _
    (fun w=>(c.V k w) ^ 2):=(c.hV_meas k).pow_const 2
  have h7:=vw hB (c.hτ_mono (Fin.castSucc_le_succ k)) h6
  have h8:IndepFun (fun w=>(c.V k w) ^ 2)
    (fun w=>(w (c.τ k.succ) - w (c.τ k.castSucc)) ^ 2) P :=
   h7.comp wy (measurable_id.pow_const 2)
  have heq:(fun w=>term k w*term k w) =
    fun w=>(c.V k w) ^ 2*(w (c.τ k.succ) - w (c.τ k.castSucc)) ^ 2:=by
   ext w; dsimp only [term]; ring
  rw [heq,h8.integral_fun_mul_eq_mul_integral
   ((c.V_measurable k).pow_const 2).aestronglyMeasurable
   (((qa _).sub (qa _)).pow_const 2).aestronglyMeasurable,
   yb hB (c.hτ_mono (Fin.castSucc_le_succ k))]
 have ha:∑ j:Fin N,∫ w,(∑ k:Fin N,term j w*term k w) ∂P =
   ∑ k:Fin N,(∫ w,(c.V k w) ^ 2 ∂P)*((c.τ k.succ:RR) - (c.τ k.castSucc:RR)):=by
  calc ∑ j:Fin N,∫ w,(∑ k:Fin N,term j w*term k w) ∂P
      = ∑ j:Fin N,∑ k:Fin N,∫ w,term j w*term k w ∂P:=by
        refine Finset.sum_congr rfl fun j _=>integral_finsetSum _ fun k _=>h2 j k
    _ = ∑ j:Fin N,∫ w,term j w*term j w ∂P:=by
        refine Finset.sum_congr rfl fun j _=>?_
        rw [Finset.sum_eq_single j]
        · intro k _ hkj
          rcases lt_or_gt_of_ne hkj with hlt | hgt
          · have heq:(fun w=>term j w*term k w)=fun w=>term k w*term j w:=by
              ext w; ring
            rw [heq]; exact h5 k j hlt
          · exact h5 j k hgt
        · intro h; exact absurd (Finset.mem_univ j) h
    _ = ∑ k:Fin N,(∫ w,(c.V k w) ^ 2 ∂P)*((c.τ k.succ:RR) - (c.τ k.castSucc:RR)):=by
        refine Finset.sum_congr rfl fun k _=>h9 k
 rw [ha];unfold energy;rw [integral_const_mul,← mul_assoc];norm_num;rw [integral_finsetSum]
 · refine Finset.sum_congr rfl fun k _=>(integral_mul_const _ _).symm
 · intro k _
   refine Integrable.of_bound (((c.V_measurable k).pow_const 2).mul wv).aestronglyMeasurable
    (c.B ^ 2*((c.τ k.succ:RR) - (c.τ k.castSucc:RR))) (wa fun w=>?_)
   have hle:0 ≤ (c.τ k.succ:RR) - (c.τ k.castSucc:RR) :=
    sub_nonneg.mpr (wl.mpr (c.hτ_mono (Fin.castSucc_le_succ k)))
   rw [y6,wp (mul_nonneg (wr _) hle)];exact wu (qz c.hB_nn (c.hV_bd k w)) hle
lemma jensen_bound {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun t w=>w t) P) (c:qm T N) {ε:RR}
  (h2:0 < P.real {w:Path | ∀ t:RN,t ≤ T->|c.shiftMap w t| ≤ 1+ε}) :
  log (P.real {w:Path | ∀ t:RN,t ≤ T->|w t| ≤ 1+ε}) ≥
   log (P.real {w:Path | ∀ t:RN,t ≤ T->|c.shiftMap w t| ≤ 1+ε}) -
    (∫ w,c.energy w ∂P +
     Real.sqrt (P.real ({w:Path | ∀ t:RN,t ≤ T->|c.shiftMap w t| ≤ 1+ε}ᶜ) *
      (2*∫ w,c.energy w ∂P))) /
     P.real {w:Path | ∀ t:RN,t ≤ T->|c.shiftMap w t| ≤ 1+ε}:=by
 let S:Set Path:={w:Path | ∀ t:RN,t ≤ T->|w t| ≤ 1+ε};let A:Set Path:=c.shiftMap ⁻¹' S;have hg:MeasurableSet S:=qo T (1+ε);have h3:MeasurableSet A:=c.shiftMap_measurable hg;have hu:A={w:Path | ∀ t:RN,t ≤ T->|c.shiftMap w t| ≤ 1+ε}:=rfl;rw [← hu] at h2 ⊢;let Q:Measure Path:=P.withDensity (fun w=>ofReal (c.radon w))
 have ht:P S=Q A:=by
  have hy:=c.map_shiftMap_withDensity hB;rw [← hy,Measure.map_apply c.shiftMap_measurable hg]
 have ho:P.real S=∫ w in A,c.radon w ∂P:=by
  rw [Measure.real,ht];dsimp only [Q];rw [withDensity_apply _ h3];have hi:IntegrableOn c.radon A P:=(c.integrable_radon hB).integrableOn;have hnn:0 ≤ᵐ[P.restrict A] c.radon:=wa fun w=>ww (y7 _);rw [integral_eq_lintegral_of_nonneg_ae hnn hi.aestronglyMeasurable]
 have h5:P A ≠ 0:=by
  intro h0; simp [Measure.real,h0] at h2
 have hd:P A ≠ ⊤:=measure_ne_top P A;let μ:Measure Path:=(P A)⁻¹ • P.restrict A
 have hμ_prob:IsProbabilityMeasure μ:=by
  constructor
  simp [μ,ENNReal.inv_mul_cancel h5 hd]
 have hμ_int:∀ {f:Path->RR},Integrable f P ->
   Integrable f μ/\∫ w,f w ∂μ=(P.real A)⁻¹*∫ w in A,f w ∂P:=by
  intro f hf;have hz:Integrable f μ:=hf.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr h5);refine ⟨hz,?_⟩
  rw [integral_smul_measure,ENNReal.toReal_inv];rfl
 have hL_μ:=hμ_int (c.integrable_logLik hB);have hR_μ:=hμ_int (c.integrable_radon hB)
 have he:Real.exp (∫ w,c.logLik w ∂μ) ≤ ∫ w,c.radon w ∂μ :=
  convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
   (wa fun _=>trivial) hL_μ.1 hR_μ.1
 rw [hL_μ.2,hR_μ.2] at he
 have hj:P.real A*Real.exp ((P.real A)⁻¹*∫ w in A,c.logLik w ∂P) ≤ P.real S:=by
  rw [ho];have:=wt he (ww h2)
  rwa [← mul_assoc,mul_inv_cancel₀ (ne_of_gt h2),one_mul] at this
 have hw:0 < P.real S :=
  lt_of_lt_of_le (mul_pos h2 (y7 _)) hj
 have hlog:log (P.real A)+(∫ w in A,c.logLik w ∂P) / P.real A ≤ log (P.real S):=by
  have h1:=Real.log_le_log (mul_pos h2 (y7 _)) hj;rw [Real.log_mul (ne_of_gt h2) (ne_of_gt (y7 _)),Real.log_exp] at h1;simpa [div_eq_inv_mul] using h1
 have h6:∫ w in A,c.logLik w ∂P =
   (∫ w in Aᶜ,c.mart w ∂P) - ∫ w in A,c.energy w ∂P:=by
  have hk:∫ w in A,c.logLik w ∂P =
    (∫ w in A,-c.mart w ∂P) - ∫ w in A,c.energy w ∂P :=
   integral_sub (c.integrable_mart hB).neg.integrableOn c.integrable_energy.integrableOn
  rw [hk,integral_neg];have hx:=integral_add_compl h3 (c.integrable_mart hB);rw [c.integral_mart_eq_zero hB] at hx;linarith
 have hn:∫ w in A,c.energy w ∂P ≤ ∫ w,c.energy w ∂P :=
  setIntegral_le_integral c.integrable_energy (wa c.energy_nonneg)
 have hCS:|∫ w in Aᶜ,c.mart w ∂P| ≤
   Real.sqrt (P.real Aᶜ*(2*∫ w,c.energy w ∂P)):=by
  have h1:|∫ w in Aᶜ,c.mart w ∂P| ≤ ∫ w in Aᶜ,|c.mart w| ∂P:=by
   simpa [y6] using norm_integral_le_integral_norm (fun w=>c.mart w)
  have h7:MemLp c.mart 2 P :=
   memLp_finsetSum _ fun k _ =>
    x1 c.hB_nn (c.V_measurable k) (c.hV_bd k)
     (zt hB (c.τ k.castSucc) (c.τ k.succ))
  have hb:MemLp (Aᶜ.indicator (fun _:Path=>(1:RR))) 2 P :=
   (memLp_const (1:RR)).indicator h3.compl
  have h8:Integrable (fun w=>(c.mart w) ^ 2) P:=by
   simpa [sq,y6,abs_sq] using h7.integrable_sq
  have h4:Integrable (fun w=>(Aᶜ.indicator (fun _:Path=>(1:RR)) w) ^ 2) P:=by
   simpa [sq,y6,abs_sq] using hb.integrable_sq
  have ha:∫ w in Aᶜ,|c.mart w| ∂P =
    ∫ w,(Aᶜ.indicator (fun _:Path=>(1:RR)) w)*|c.mart w| ∂P:=by
   rw [← integral_indicator h3.compl];congr 1; ext w; by_cases h:w ∈ Aᶜ <;> simp [h]
  have hI1:∫ w,(Aᶜ.indicator (fun _:Path=>(1:RR)) w) ^ 2 ∂P=P.real Aᶜ:=by
   have heq:(fun w=>(Aᶜ.indicator (fun _:Path=>(1:RR)) w) ^ 2) =
     Aᶜ.indicator (1:Path->RR):=by
    ext w; by_cases h:w ∈ Aᶜ <;> simp [h]
   rw [heq,integral_indicator_one h3.compl]
  have hI2:∫ w,|c.mart w| ^ 2 ∂P=2*∫ w,c.energy w ∂P:=by
   simp_rw [sq_abs];exact c.integral_mart_sq_eq hB
  have hp:0 ≤ P.real Aᶜ:=ENNReal.toReal_nonneg
  have k2:0 ≤ 2*∫ w,c.energy w ∂P :=
   mul_nonneg (by positivity) (integral_nonneg c.energy_nonneg)
  have hl:Integrable (fun w=>Aᶜ.indicator (fun _:Path=>(1:RR)) w*|c.mart w|) P :=
   hb.integrable_mul h7.norm
  have hm:(∫ w,Aᶜ.indicator (fun _:Path=>(1:RR)) w*|c.mart w| ∂P) ^ 2 ≤
    P.real Aᶜ*(2*∫ w,c.energy w ∂P):=by
   by_cases h0:P.real Aᶜ=0
   · have hq:∫ w,Aᶜ.indicator (fun _:Path=>(1:RR)) w*|c.mart w| ∂P=0:=by
      rw [← ha]
      have hP0:P Aᶜ=0:=by
       have:=h0
       rw [Measure.real,ENNReal.toReal_eq_zero_iff] at this;exact this.resolve_right (measure_ne_top P _)
      simp [hP0]
     rw [hq,h0]; simp
   · have hr:0 < P.real Aᶜ:=lt_of_le_of_ne hp (Ne.symm h0)
     set a:=P.real Aᶜ;set b:=∫ w,Aᶜ.indicator (fun _:Path=>(1:RR)) w*|c.mart w| ∂P;set d:=2*∫ w,c.energy w ∂P;let t:RR:=b / a
     have hnn:0 ≤ ∫ w,(t*Aᶜ.indicator (fun _:Path=>(1:RR)) w - |c.mart w|) ^ 2 ∂P :=
      integral_nonneg fun w=>wr _
     have k0:(fun w=>(t*Aᶜ.indicator (fun _:Path=>(1:RR)) w - |c.mart w|) ^ 2) =
       fun w=>(t ^ 2*(Aᶜ.indicator (fun _:Path=>(1:RR)) w) ^ 2 -
        2*t*(Aᶜ.indicator (fun _:Path=>(1:RR)) w*|c.mart w|))+|c.mart w| ^ 2:=by
      ext w; ring
     have hh:Integrable (fun w=>t ^ 2*(Aᶜ.indicator (fun _:Path=>(1:RR)) w) ^ 2 -
       2*t*(Aᶜ.indicator (fun _:Path=>(1:RR)) w*|c.mart w|)) P :=
      (h4.const_mul (t ^ 2)).sub (hl.const_mul (2*t))
     have h9:Integrable (fun w=>|c.mart w| ^ 2) P:=by
      simpa [sq_abs] using h8
     rw [k0,integral_add hh h9,
      integral_sub (h4.const_mul (t ^ 2)) (hl.const_mul (2*t)),
      integral_const_mul,integral_const_mul,hI1,hI2] at hnn
     have hs:t ^ 2*a - 2*t*b+d=d - b ^ 2 / a:=by
      dsimp only [t]; field_simp [ne_of_gt hr]; ring
     rw [hs] at hnn;have:b ^ 2 / a ≤ d:=by linarith
     have:=(div_le_iff₀ hr).mp this
     linarith
  have hv:0 ≤ ∫ w,Aᶜ.indicator (fun _:Path=>(1:RR)) w*|c.mart w| ∂P :=
   integral_nonneg fun w=>mul_nonneg
    (Set.indicator_nonneg (fun _ _=>zero_le_one) w) (ws _)
  calc |∫ w in Aᶜ,c.mart w ∂P|
      ≤ ∫ w in Aᶜ,|c.mart w| ∂P:=h1
    _ = ∫ w,Aᶜ.indicator (fun _:Path=>(1:RR)) w*|c.mart w| ∂P:=ha
    _ ≤ Real.sqrt (P.real Aᶜ*(2*∫ w,c.energy w ∂P)) :=
        Real.le_sqrt_of_sq_le hm
 have hc :
   -(∫ w,c.energy w ∂P+Real.sqrt (P.real Aᶜ*(2*∫ w,c.energy w ∂P))) ≤
    ∫ w in A,c.logLik w ∂P:=by
  rw [h6]
  have hneg:-Real.sqrt (P.real Aᶜ*(2*∫ w,c.energy w ∂P)) ≤ ∫ w in Aᶜ,c.mart w ∂P :=
   (abs_le.mp hCS).1
  linarith
 have k1:=div_le_div_of_nonneg_right hc (ww h2);rw [neg_div] at k1;linarith
end qm
lemma zu {g:RR->RR} (hg:Integrable g volume) :
  Tendsto (fun r:RR=>∫ t:RR,|g t - g (t - r)|) (𝓝 0) (𝓝 0):=by
 rw [Metric.tendsto_nhds_nhds];intro ε hε
 obtain ⟨φ,hφ_supp,hφ_dist,hφ_cont,hφ_int⟩ :=
  hg.exists_hasCompactSupport_integral_sub_le (show 0 < ε / 3 by positivity)
 have hφ_tendsto:Tendsto (fun r:RR=>∫ t:RR,|φ t - φ (t - r)|) (𝓝 0) (𝓝 0):=by
  obtain ⟨R,hR⟩:=hφ_supp.isBounded.subset_closedBall (0:RR);let R':RR:=max R 0+1
  have hbdd_φ:∃ C:RR,0 ≤ C/\∀ t:RR,|φ t| ≤ C:=by
   obtain ⟨C,hC⟩:=hφ_supp.exists_bound_of_continuous hφ_cont
   exact ⟨max C 0,le_max_right _ _,fun t =>
    le_trans (by simpa [y6] using hC t) (le_max_left _ _)⟩
  obtain ⟨C,hC_nn,hC⟩:=hbdd_φ;let h5:RR->RR:=(Icc (-R') R').indicator (fun _=>2*C)
  have h4:Integrable h5 volume :=
   (integrableOn_const (hs:=measure_Icc_lt_top.ne)).integrable_indicator wd
  have h7:Tendsto (fun r:RR=>∫ t:RR,|φ t - φ (t - r)|) (𝓝 0) (𝓝 (∫ t:RR,|(φ t - φ (t - 0))|)):=by
   refine tendsto_integral_filter_of_dominated_convergence h5 ?_ ?_ h4 ?_
   · exact wa fun r =>
      (continuous_abs.comp (hφ_cont.sub (hφ_cont.comp (continuous_id.sub wz)))).aestronglyMeasurable
   · filter_upwards [Metric.ball_mem_nhds (0:RR) zero_lt_one] with r hr
     refine wa fun t=>?_
     rw [y6,abs_abs];have hr1:|r| < 1:=by simpa [Metric.mem_ball,wo] using hr
     by_cases ht:t ∈ Icc (-R') R'
     · simp only [h5,Set.indicator_of_mem ht]
       calc |φ t - φ (t - r)| ≤ |φ t|+|φ (t - r)|:=abs_sub _ _
         _ ≤ C+C:=add_le_add (hC t) (hC (t - r))
         _ = 2*C:=by ring
     · simp only [h5,Set.indicator_of_notMem ht]
       have h1:t ∉ tsupport φ:=by
        intro hmem;have hle:=hR hmem;simp only [Metric.mem_closedBall,dist_zero_right,y6,abs_le] at hle;exact ht ⟨by dsimp [R']; linarith [le_max_left R 0],by dsimp [R']; linarith [le_max_left R 0]⟩
       have h2:t - r ∉ tsupport φ:=by
        intro hmem;have hle:=hR hmem;simp only [Metric.mem_closedBall,dist_zero_right,y6,abs_le] at hle;have hr':=abs_lt.mp hr1;exact ht ⟨by dsimp [R']; linarith [le_max_left R 0],by dsimp [R']; linarith [le_max_left R 0]⟩
       rw [image_eq_zero_of_notMem_tsupport h1,image_eq_zero_of_notMem_tsupport h2,sub_self,abs_zero]
   · refine wa fun t=>?_
     exact (continuous_abs.comp (continuous_const.sub
      (hφ_cont.comp (continuous_const.sub w0)))).tendsto 0
  simpa using h7
 rw [Metric.tendsto_nhds_nhds] at hφ_tendsto;obtain ⟨δ,hδ_pos,hδ⟩:=hφ_tendsto (ε / 3) (by positivity)
 refine ⟨δ,hδ_pos,fun r hr=>?_⟩
 have hφr:∫ t:RR,|φ t - φ (t - r)| < ε / 3:=by
  have:=hδ hr
  rwa [wo,sub_zero,wp (integral_nonneg fun _=>ws _)] at this
 have h0:Integrable (fun t:RR=>g (t - r)) volume :=
  hg.comp_sub_right r
 have hshift_int_φ:Integrable (fun t:RR=>φ (t - r)) volume :=
  hφ_int.comp_sub_right r
 have htri:∫ t:RR,|g t - g (t - r)| ≤
   (∫ t:RR,|g t - φ t|)+(∫ t:RR,|φ t - φ (t - r)|) +
   (∫ t:RR,|φ (t - r) - g (t - r)|):=by
  have h1:Integrable (fun t:RR=>|g t - φ t|) volume:=(hg.sub hφ_int).norm;have h2:Integrable (fun t:RR=>|φ t - φ (t - r)|) volume:=(hφ_int.sub hshift_int_φ).norm;have h3:Integrable (fun t:RR=>|φ (t - r) - g (t - r)|) volume:=(hshift_int_φ.sub h0).norm
  calc ∫ t:RR,|g t - g (t - r)|
      ≤ ∫ t:RR,(|g t - φ t|+|φ t - φ (t - r)|+|φ (t - r) - g (t - r)|):=by
        refine integral_mono (hg.sub h0).norm ((h1.add h2).add h3) fun t=>?_
        have:=abs_sub_le (g t) (φ t) (φ (t - r))
        have:=abs_sub_le (g t) (φ (t - r)) (g (t - r))
        linarith
    _ = (∫ t:RR,|g t - φ t|)+(∫ t:RR,|φ t - φ (t - r)|) +
        (∫ t:RR,|φ (t - r) - g (t - r)|):=by
        have h12:Integrable (fun t:RR=>|g t - φ t|+|φ t - φ (t - r)|) volume:=h1.add h2;rw [integral_add h12 h3,integral_add h1 h2]
 have h6:∫ t:RR,|φ (t - r) - g (t - r)|=∫ t:RR,|g t - φ t|:=by
  rw [integral_sub_right_eq_self (fun t=>|φ t - g t|) r];congr 1; ext t; exact abs_sub_comm _ _
 have h8:∫ t:RR,|g t - φ t| ≤ ε / 3:=by
  simpa [y6] using hφ_dist
 rw [wo,sub_zero,wp (integral_nonneg fun _=>ws _)];linarith
lemma xq {h:RR} (hh:0 < h) (t:RR) (φ:RR->RR)
  (hφ:IntervalIntegrable φ volume 0 h) :
  ∫ θ in (0:RR)..h,φ (t - (θ+(⌊(t - θ) / h⌋:ℤ)*h))=∫ r in (0:RR)..h,φ r:=by
 let q:ℤ:=⌈t / h⌉ - 1;let α:RR:=t - (q:RR)*h
 have hα_pos:0 < α:=by
  have hlt:(q:RR) < t / h:=by
   dsimp only [q];push_cast;linarith [Int.ceil_lt_add_one (t / h)]
  have:(q:RR)*h < t:=(lt_div_iff₀ hh).mp hlt
  linarith
 have hα_le:α ≤ h:=by
  have hge:t / h ≤ (q:RR)+1:=by
   dsimp only [q];push_cast;have:=Int.le_ceil (t / h)
   linarith
  have:t ≤ ((q:RR)+1)*h:=(div_le_iff₀ hh).mp hge
  linarith
 have h1:IntervalIntegrable (fun θ=>φ (α - θ)) volume 0 α:=by
  have h0:=hφ.mono_set (Set.uIcc_subset_uIcc_left (show α ∈ Set.uIcc 0 h by
   rw [Set.uIcc_of_le (ww hh)]; exact ⟨ww hα_pos,hα_le⟩))
  have h5:=h0.comp_sub_left α;simp only [sub_zero,sub_self] at h5;exact h5.symm
 have h2:IntervalIntegrable (fun θ=>φ (h+α - θ)) volume α h:=by
  have h0:Set.uIcc (h+α - h) (h+α - α) ⊆ Set.uIcc 0 h:=by
   rw [show h+α - h=α by ring,show h+α - α=h by ring,
    Set.uIcc_of_le hα_le,Set.uIcc_of_le (ww hh)]
   exact Set.Icc_subset_Icc (ww hα_pos) (le_refl h)
  have h5:=(hφ.mono_set h0).comp_sub_left (h+α);have h7:h+α - (h+α - h)=h:=by ring
  have h6:h+α - (h+α - α)=α:=by ring
  rw [h7,h6] at h5;exact h5.symm
 have h7:∀ θ ∈ Ioc (0:RR) α,t - (θ+(⌊(t - θ) / h⌋:ℤ)*h)=α - θ:=by
  intro θ hθ
  have h4:(q:RR) ≤ (t - θ) / h:=by
   rw [le_div_iff₀ hh]; dsimp only [α] at hθ; linarith [hθ.2]
  have h3:(t - θ) / h < (q:RR)+1:=by
   rw [div_lt_iff₀ hh]; dsimp only [α] at hθ hα_le; linarith [hθ.1]
  have hfl:⌊(t - θ) / h⌋=q:=Int.floor_eq_iff.mpr ⟨h4,h3⟩;rw [hfl]; dsimp only [α]; ring
 have h6:∀ θ ∈ Ioc α h,t - (θ+(⌊(t - θ) / h⌋:ℤ)*h)=h+α - θ:=by
  intro θ hθ
  have h4:((q - 1:ℤ):RR) ≤ (t - θ) / h:=by
   push_cast; rw [le_div_iff₀ hh]; dsimp only [α] at hθ hα_pos; linarith [hθ.2]
  have h3:(t - θ) / h < ((q - 1:ℤ):RR)+1:=by
   push_cast; rw [div_lt_iff₀ hh]; dsimp only [α] at hθ; linarith [hθ.1]
  have hfl:⌊(t - θ) / h⌋=q - 1:=Int.floor_eq_iff.mpr ⟨h4,h3⟩;rw [hfl]; push_cast; dsimp only [α]; ring
 have hb:IntervalIntegrable (fun θ=>φ (t - (θ+(⌊(t - θ) / h⌋:ℤ)*h))) volume 0 α:=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (ww hα_pos)] at h1 ⊢;exact h1.congr_fun (fun θ hθ=>(congrArg φ (h7 θ hθ)).symm) wc
 have ha:IntervalIntegrable (fun θ=>φ (t - (θ+(⌊(t - θ) / h⌋:ℤ)*h))) volume α h:=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hα_le] at h2 ⊢;exact h2.congr_fun (fun θ hθ=>(congrArg φ (h6 θ hθ)).symm) wc
 have h9:∫ θ in (0:RR)..α,φ (t - (θ+(⌊(t - θ) / h⌋:ℤ)*h)) =
   ∫ r in (0:RR)..α,φ r:=by
  rw [wb (ww hα_pos),
   setIntegral_congr_fun wc (fun θ hθ=>congrArg φ (h7 θ hθ)),
   ← wb (ww hα_pos)]
  have h0:=intervalIntegral.integral_comp_sub_left (fun r=>φ r) α (a:=(0:RR)) (b:=α);simp only [sub_self,sub_zero] at h0;exact h0
 have h8:∫ θ in α..h,φ (t - (θ+(⌊(t - θ) / h⌋:ℤ)*h)) =
   ∫ r in α..h,φ r:=by
  rw [wb hα_le,
   setIntegral_congr_fun wc (fun θ hθ=>congrArg φ (h6 θ hθ)),
   ← wb hα_le]
  have h0:=intervalIntegral.integral_comp_sub_left (fun r=>φ r) (h+α) (a:=α) (b:=h);rw [show h+α - h=α by ring,show h+α - α=h by ring] at h0
  exact h0
 rw [← intervalIntegral.integral_add_adjacent_intervals hb ha,h9,h8,
  intervalIntegral.integral_add_adjacent_intervals
   (hφ.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le (ww hh)]; exact ⟨ww hα_pos,hα_le⟩)))
   (hφ.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le (ww hh)]; exact ⟨ww hα_pos,hα_le⟩)))]
lemma z9 {T:RN} {P:Measure Path} [IsProbabilityMeasure P]
  (hT:0 < T) {u:RR->Path->RR} (hu:IsEnergyControl T P u)
  {η:RR} (hη:0 < η) :
  ∃ (N:ℕ) (c:qm T N),
   ∫ w,(∫ t in Ioc (0:RR) (T:RR),(u t w - c.eval t w) ^ 2) ∂P < η:=by
 rcases hu with ⟨hu_meas,hu_adapt,hu_ae,hu_int⟩
 have kw:(0:RR) < (T:RR):=wn.mpr hT;let ν:Measure RR:=volume.restrict (Ioc (0:RR) (T:RR));have hν_fin:IsFiniteMeasure ν:=⟨by simp [ν,Real.volume_Ioc]⟩
 let μ:Measure (RR × Path):=ν.prod P
 have hy:Integrable (fun z:RR × Path=>(u z.1 z.2) ^ 2) μ:=by
  refine ⟨(hu_meas.pow_const 2).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (wa fun z=>wr _)]
  have kx:=lintegral_prod_symm (μ:=ν) (ν:=P)
   (fun z:RR × Path=>ofReal ((u z.1 z.2) ^ 2))
   (ENNReal.measurable_ofReal.comp (hu_meas.pow_const 2)).aemeasurable
  rw [kx]
  have kp:∀ᵐ w ∂P,∫⁻ t,ofReal ((u t w) ^ 2) ∂ν =
    ofReal (2*pathEnergy T u w):=by
   filter_upwards [hu_ae] with w hw
   have jh:IntegrableOn (fun t=>(u t w) ^ 2) (Ioc (0:RR) (T:RR)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (y8 T)).mp hw.1
   have hpe:2*pathEnergy T u w =
     ∫ t in Ioc (0:RR) (T:RR),(u t w) ^ 2:=by
    unfold pathEnergy;rw [wb (y8 T)];ring
   rw [hpe,← ofReal_integral_eq_lintegral_ofReal jh
    (wa fun _=>wr _)]
  rw [lintegral_congr_ae kp];have ji:Integrable (fun w=>2*pathEnergy T u w) P:=hu_int.const_mul 2
  have hnn:0 ≤ᵐ[P] fun w=>2*pathEnergy T u w:=by
   refine wa fun w=>?_
   change 0 ≤ 2*((1 / 2:RR)*∫ t in (0:RR)..(T:RR),(u t w) ^ 2);rw [wb (y8 T)]
   have:0 ≤ ∫ t in Ioc (0:RR) (T:RR),(u t w) ^ 2 :=
    integral_nonneg fun _=>wr _
   linarith
  exact (hasFiniteIntegral_iff_ofReal hnn).mp ji.2
 let h6:ℕ->RR->Path->RR:=fun M t w=>max (-(M:RR)) (min (M:RR) (u t w))
 have ha:Tendsto (fun M:ℕ=>∫ z:RR × Path,(u z.1 z.2 - h6 M z.1 z.2) ^ 2 ∂μ)
   atTop (𝓝 0):=by
  have kd:Tendsto (fun M:ℕ=>∫ z:RR × Path,(u z.1 z.2 - h6 M z.1 z.2) ^ 2 ∂μ)
    atTop (𝓝 (∫ _z:RR × Path,(0:RR) ∂μ)):=by
   refine tendsto_integral_of_dominated_convergence (fun z=>(u z.1 z.2) ^ 2) ?_ hy ?_ ?_
   · intro M
     have hm:Measurable (fun z:RR × Path=>h6 M z.1 z.2) :=
      measurable_const.max (measurable_const.min hu_meas)
     exact ((hu_meas.sub hm).pow_const 2).aestronglyMeasurable
   · intro M
     refine wa fun z=>?_
     rw [y6,wp (wr _)];dsimp only [h6];have kk:(0:RR) ≤ (M:RR):=Nat.cast_nonneg M;rcases le_total (u z.1 z.2) (M:RR) with h1 | h1
     · rw [min_eq_right h1]
       rcases le_total (-(M:RR)) (u z.1 z.2) with h2 | h2
       · rw [max_eq_right h2]; simp [wr]
       · rw [max_eq_left h2]; nlinarith
     · rw [min_eq_left h1,max_eq_right (by linarith)]
       nlinarith
   · refine wa fun z=>?_
     have hev:∀ᶠ M:ℕ in atTop,(u z.1 z.2 - h6 M z.1 z.2) ^ 2=0:=by
      obtain ⟨M0,hM0⟩:=exists_nat_gt |u z.1 z.2|
      filter_upwards [Filter.eventually_ge_atTop M0] with M hM
      have hle:|u z.1 z.2| ≤ (M:RR):=le_trans (ww hM0) (Nat.cast_le.mpr hM);have j6:=abs_le.mp hle;dsimp only [h6];rw [min_eq_right j6.2,max_eq_right j6.1,sub_self,zero_pow two_ne_zero]
     exact tendsto_const_nhds.congr' (hev.mono fun M h=>h.symm)
  simpa using kd
 obtain ⟨M,hM⟩:=(Metric.tendsto_atTop.mp ha (η / 4) (by positivity))
 have km:∫ z:RR × Path,(u z.1 z.2 - h6 M z.1 z.2) ^ 2 ∂μ < η / 4:=by
  have:=hM M (le_refl M)
  rwa [wo,sub_zero,wp (integral_nonneg fun _=>wr _)] at this
 let f:RR->Path->RR:=fun t w=>if 0 < t/\t ≤ (T:RR) then h6 M t w else 0
 have h3:Measurable (fun z:RR × Path=>f z.1 z.2):=by
  have htr:Measurable (fun z:RR × Path=>h6 M z.1 z.2) :=
   measurable_const.max (measurable_const.min hu_meas)
  have jc:MeasurableSet {z:RR × Path | 0 < z.1/\z.1 ≤ (T:RR)} :=
   measurable_fst wc
  exact htr.ite jc wv
 have h4:∀ t w,|f t w| ≤ (M:RR):=by
  intro t w;dsimp only [f,h6];split_ifs
  · rw [abs_le]
    have kk:(0:RR) ≤ (M:RR):=Nat.cast_nonneg M;exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  · simp [Nat.cast_nonneg]
 have k7:∀ t:RN,@Measurable Path RR (past t) _ (f t):=by
  intro t;dsimp only [f,h6];by_cases ht:0 < (t:RR)/\(t:RR) ≤ (T:RR)
  · simp only [if_pos ht]
    exact measurable_const.max (measurable_const.min (hu_adapt t))
  · simp only [if_neg ht]
    exact wv
 have hp:∀ z:RR × Path,z.1 ∈ Ioc (0:RR) (T:RR)->f z.1 z.2=h6 M z.1 z.2:=by
  intro z hz; simp [f,hz.1,hz.2]
 have hb:∀ w:Path,Integrable (fun t:RR=>f t w) volume:=by
  intro w
  have ky:(fun t:RR=>f t w)=(Ioc (0:RR) (T:RR)).indicator (fun t=>h6 M t w):=by
   ext t; simp [f,Set.indicator,Set.mem_Ioc]
  rw [ky]
  have kb:Measurable (fun t:RR=>h6 M t w) :=
   (measurable_const.max (measurable_const.min hu_meas)).comp (measurable_id.prodMk wv)
  have kv:IntegrableOn (fun t:RR=>h6 M t w) (Ioc (0:RR) (T:RR)) volume:=by
   have:IsFiniteMeasure (volume.restrict (Ioc (0:RR) (T:RR))):=hν_fin
   refine Integrable.of_bound kb.aestronglyMeasurable (M:RR) (wa fun t=>?_);rw [y6,abs_le];have kk:(0:RR) ≤ (M:RR):=Nat.cast_nonneg M;exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  exact kv.integrable_indicator wc
 let Ψ:RR->RR:=fun r=>∫ z:RR × Path,(f z.1 z.2 - f (z.1 - r) z.2) ^ 2 ∂μ
 have hΨ_tendsto:Tendsto Ψ (𝓝 0) (𝓝 0):=by
  have hΨ_eq:∀ r:RR,Ψ r=∫ w:Path,(∫ t in Ioc (0:RR) (T:RR),(f t w - f (t - r) w) ^ 2) ∂P:=by
   intro r
   have hf:Measurable (fun z:RR × Path=>(f z.1 z.2 - f (z.1 - r) z.2) ^ 2) :=
    (h3.sub (h3.comp ((measurable_fst.sub wv).prodMk measurable_snd))).pow_const 2
   have ko:Integrable (fun z:RR × Path=>(f z.1 z.2 - f (z.1 - r) z.2) ^ 2) μ:=by
    refine Integrable.of_bound hf.aestronglyMeasurable ((2*(M:RR)) ^ 2)
     (wa fun z=>?_)
    rw [y6,wp (wr _)];have h1:=h4 z.1 z.2;have h2:=h4 (z.1 - r) z.2
    have h7:|f z.1 z.2 - f (z.1 - r) z.2| ≤ 2*(M:RR):=by
     calc |f z.1 z.2 - f (z.1 - r) z.2| ≤ |f z.1 z.2|+|f (z.1 - r) z.2|:=abs_sub _ _
       _ ≤ (M:RR)+(M:RR):=add_le_add h1 h2
       _ = 2*(M:RR):=by ring
    exact qz (by positivity) h7
   exact integral_prod_symm _ ko
  have kd:Tendsto (fun r:RR=>∫ w:Path,(∫ t in Ioc (0:RR) (T:RR),(f t w - f (t - r) w) ^ 2) ∂P)
    (𝓝 0) (𝓝 (∫ _w:Path,(0:RR) ∂P)):=by
   refine tendsto_integral_filter_of_dominated_convergence (fun _=>(2*(M:RR)) ^ 2*(T:RR)) ?_ ?_
    (integrable_const _) ?_
   · refine wa fun r=>?_
     have hf:Measurable (fun z:RR × Path=>(f z.1 z.2 - f (z.1 - r) z.2) ^ 2) :=
      (h3.sub (h3.comp ((measurable_fst.sub wv).prodMk measurable_snd))).pow_const 2
     exact (hf.stronglyMeasurable.integral_prod_left).aestronglyMeasurable
   · refine wa fun r=>wa fun w=>?_
     rw [y6,wp (integral_nonneg fun _=>wr _)]
     have he:Measurable (fun t:RR=>(f t w - f (t - r) w) ^ 2) :=
      ((h3.comp (measurable_id.prodMk wv)).sub
       (h3.comp ((measurable_id.sub wv).prodMk wv))).pow_const 2
     have hv:IntegrableOn (fun t:RR=>(f t w - f (t - r) w) ^ 2) (Ioc (0:RR) (T:RR)) volume:=by
      have:IsFiniteMeasure (volume.restrict (Ioc (0:RR) (T:RR))):=hν_fin
      refine Integrable.of_bound he.aestronglyMeasurable ((2*(M:RR)) ^ 2)
       (wa fun t=>?_)
      rw [y6,wp (wr _)]
      have h7:|f t w - f (t - r) w| ≤ 2*(M:RR):=by
       linarith [abs_sub (f t w) (f (t - r) w),h4 t w,h4 (t - r) w]
      exact qz (by positivity) h7
     calc ∫ t in Ioc (0:RR) (T:RR),(f t w - f (t - r) w) ^ 2
         ≤ ∫ _t in Ioc (0:RR) (T:RR),(2*(M:RR)) ^ 2:=by
           refine setIntegral_mono_on hv (integrableOn_const (hs:=w2.ne))
             wc fun t _=>?_
           have h7:|f t w - f (t - r) w| ≤ 2*(M:RR):=by
             linarith [abs_sub (f t w) (f (t - r) w),h4 t w,h4 (t - r) w]
           exact qz (by positivity) h7
       _ = (2*(M:RR)) ^ 2*(T:RR):=by
           rw [setIntegral_const,Measure.real,Real.volume_Ioc,sub_zero,
             wi (y8 T),smul_eq_mul,mul_comm]
   · refine wa fun w=>?_
     have ht1:=zu (hb w)
     have ht2:Tendsto (fun r:RR=>2*(M:RR)*∫ t:RR,|f t w - f (t - r) w|) (𝓝 0) (𝓝 0):=by
      simpa using ht1.const_mul (2*(M:RR))
     refine squeeze_zero (fun r=>integral_nonneg fun _=>wr _) (fun r=>?_) ht2
     have he:Measurable (fun t:RR=>(f t w - f (t - r) w) ^ 2) :=
      ((h3.comp (measurable_id.prodMk wv)).sub
       (h3.comp ((measurable_id.sub wv).prodMk wv))).pow_const 2
     have hv:IntegrableOn (fun t:RR=>(f t w - f (t - r) w) ^ 2) (Ioc (0:RR) (T:RR)) volume:=by
      have:IsFiniteMeasure (volume.restrict (Ioc (0:RR) (T:RR))):=hν_fin
      refine Integrable.of_bound he.aestronglyMeasurable ((2*(M:RR)) ^ 2)
       (wa fun t=>?_)
      rw [y6,wp (wr _)]
      have h7:|f t w - f (t - r) w| ≤ 2*(M:RR):=by
       linarith [abs_sub (f t w) (f (t - r) w),h4 t w,h4 (t - r) w]
      exact qz (by positivity) h7
     have ho:Integrable (fun t:RR=>|f t w - f (t - r) w|) volume :=
      ((hb w).sub ((hb w).comp_sub_right r)).norm
     calc ∫ t in Ioc (0:RR) (T:RR),(f t w - f (t - r) w) ^ 2
         ≤ ∫ t in Ioc (0:RR) (T:RR),2*(M:RR)*|f t w - f (t - r) w|:=by
           refine setIntegral_mono_on hv (ho.const_mul (2*(M:RR))).integrableOn
             wc fun t _=>?_
           have h7:|f t w - f (t - r) w| ≤ 2*(M:RR):=by
             linarith [abs_sub (f t w) (f (t - r) w),h4 t w,h4 (t - r) w]
           rw [← sq_abs (f t w - f (t - r) w),sq];exact wu h7 (ws _)
       _ = 2*(M:RR)*∫ t in Ioc (0:RR) (T:RR),|f t w - f (t - r) w| :=
           integral_const_mul _ _
       _ ≤ 2*(M:RR)*∫ t:RR,|f t w - f (t - r) w|:=by
           refine wt
             (setIntegral_le_integral ho (wa fun _=>ws _))
             (by positivity)
  have kz:Tendsto Ψ (𝓝 0) (𝓝 0):=by
   have h0:(∫ _w:Path,(0:RR) ∂P)=0:=by simp
   rw [h0] at kd;exact kd.congr fun r=>(hΨ_eq r).symm
  exact kz
 obtain ⟨δ,hδ_pos,hδ⟩:=Metric.tendsto_nhds_nhds.mp hΨ_tendsto (η / 8) (by positivity)
 obtain ⟨n0,hn0⟩:=exists_nat_gt ((T:RR) / δ);let n:ℕ:=max n0 1;have kn:0 < n:=lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _);have h8:(0:RR) < (n:RR):=Nat.cast_pos.mpr kn;let h:RR:=(T:RR) / (n:RR);have h5:0 < h:=div_pos kw h8
 have j2:h < δ:=by
  have hge:(T:RR) / δ < (n:RR):=lt_of_lt_of_le hn0 (Nat.cast_le.mpr (le_max_left _ _));have h1:(T:RR) < (n:RR)*δ:=(div_lt_iff₀ hδ_pos).mp hge;exact (div_lt_iff₀ h8).mpr (by linarith)
 have hΨ_lt:∀ r ∈ Ioc (0:RR) h,Ψ r ≤ η / 8:=by
  intro r hr
  have j5:dist r 0 < δ:=by
   rw [wo,sub_zero,wq hr.1];exact lt_of_le_of_lt hr.2 j2
  have hlt:=hδ j5;rw [wo,sub_zero,wp (integral_nonneg fun _=>wr _)] at hlt;exact ww hlt
 let νh:Measure RR:=volume.restrict (Ioc (0:RR) h);have hνh_fin:IsFiniteMeasure νh:=⟨by simp [νh,Real.volume_Ioc]⟩
 let G:RR × (RR × Path)->RR:=fun p =>
  (f p.2.1 p.2.2 - f (p.1+(⌊(p.2.1 - p.1) / h⌋:ℤ)*h) p.2.2) ^ 2
 have k2:Measurable G:=by
  have kq:Measurable (fun p:RR × (RR × Path) =>
    p.1+(⌊(p.2.1 - p.1) / h⌋:ℤ)*h):=by
   have hm1:Measurable (fun p:RR × (RR × Path)=>(p.2.1 - p.1) / h) :=
    ((measurable_fst.comp measurable_snd).sub measurable_fst).div_const h
   have hm2:Measurable (fun p:RR × (RR × Path)=>((⌊(p.2.1 - p.1) / h⌋:ℤ):RR)) :=
    (measurable_from_top.comp (Int.measurable_floor.comp hm1))
   exact measurable_fst.add (hm2.mul wv)
  have hf1:Measurable (fun p:RR × (RR × Path)=>f p.2.1 p.2.2) :=
   h3.comp measurable_snd
  have hf2:Measurable (fun p:RR × (RR × Path)=>f (p.1+(⌊(p.2.1 - p.1) / h⌋:ℤ)*h) p.2.2) :=
   h3.comp (kq.prodMk (measurable_snd.comp measurable_snd))
  exact (hf1.sub hf2).pow_const 2
 have ka:Integrable G (νh.prod μ):=by
  refine Integrable.of_bound k2.aestronglyMeasurable ((2*(M:RR)) ^ 2)
   (wa fun p=>?_)
  rw [y6,wp (wr _)]
  have h7:|f p.2.1 p.2.2 - f (p.1+(⌊(p.2.1 - p.1) / h⌋:ℤ)*h) p.2.2| ≤ 2*(M:RR):=by
   linarith [abs_sub (f p.2.1 p.2.2) (f (p.1+(⌊(p.2.1 - p.1) / h⌋:ℤ)*h) p.2.2),
    h4 p.2.1 p.2.2,h4 (p.1+(⌊(p.2.1 - p.1) / h⌋:ℤ)*h) p.2.2]
  exact qz (by positivity) h7
 let H:RR × (RR × Path)->RR:=fun p=>(f p.2.1 p.2.2 - f (p.2.1 - p.1) p.2.2) ^ 2
 have ki:Measurable H :=
  ((h3.comp measurable_snd).sub
   (h3.comp (((measurable_fst.comp measurable_snd).sub measurable_fst).prodMk
    (measurable_snd.comp measurable_snd)))).pow_const 2
 have k9:Integrable H (νh.prod μ):=by
  refine Integrable.of_bound ki.aestronglyMeasurable ((2*(M:RR)) ^ 2)
   (wa fun p=>?_)
  rw [y6,wp (wr _)]
  have h7:|f p.2.1 p.2.2 - f (p.2.1 - p.1) p.2.2| ≤ 2*(M:RR):=by
   linarith [abs_sub (f p.2.1 p.2.2) (f (p.2.1 - p.1) p.2.2),
    h4 p.2.1 p.2.2,h4 (p.2.1 - p.1) p.2.2]
  exact qz (by positivity) h7
 have kf:∫ θ in Ioc (0:RR) h,(∫ z:RR × Path,G (θ,z) ∂μ) =
   ∫ r in Ioc (0:RR) h,Ψ r:=by
  calc ∫ θ in Ioc (0:RR) h,(∫ z:RR × Path,G (θ,z) ∂μ)
      = ∫ z:RR × Path,(∫ θ in Ioc (0:RR) h,G (θ,z)) ∂μ :=
        integral_integral_swap ka
    _ = ∫ z:RR × Path,(∫ r in Ioc (0:RR) h,H (r,z)) ∂μ:=by
        refine integral_congr_ae (wa fun z=>?_)
        have hφ_int:IntervalIntegrable (fun r=>(f z.1 z.2 - f (z.1 - r) z.2) ^ 2) volume 0 h:=by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (ww h5)]
          have hm:Measurable (fun r:RR=>(f z.1 z.2 - f (z.1 - r) z.2) ^ 2) :=
            (measurable_const.sub (h3.comp ((measurable_const.sub wy).prodMk wv))).pow_const 2
          have:IsFiniteMeasure (volume.restrict (Ioc (0:RR) h)):=hνh_fin
          refine Integrable.of_bound hm.aestronglyMeasurable ((2*(M:RR)) ^ 2)
            (wa fun r=>?_)
          rw [y6,wp (wr _)]
          have h7:|f z.1 z.2 - f (z.1 - r) z.2| ≤ 2*(M:RR):=by
            linarith [abs_sub (f z.1 z.2) (f (z.1 - r) z.2),h4 z.1 z.2,h4 (z.1 - r) z.2]
          exact qz (by positivity) h7
        have k5:=xq h5 z.1
          (fun r=>(f z.1 z.2 - f (z.1 - r) z.2) ^ 2) hφ_int
        rw [wb (ww h5),
          wb (ww h5)] at k5
        simpa [G,H,sub_sub_cancel] using k5
    _ = ∫ r in Ioc (0:RR) h,Ψ r:=(integral_integral_swap k9).symm
 have ja:∫ θ in Ioc (0:RR) h,(∫ z:RR × Path,G (θ,z) ∂μ) < h*(η / 4):=by
  rw [kf];have hΨ_int:IntegrableOn Ψ (Ioc (0:RR) h) volume:=k9.integral_prod_left
  have hle:∫ r in Ioc (0:RR) h,Ψ r ≤ ∫ _r in Ioc (0:RR) h,(η / 8:RR) :=
   setIntegral_mono_on hΨ_int (integrableOn_const (hs:=w2.ne))
    wc hΨ_lt
  have hx:∫ _r in Ioc (0:RR) h,(η / 8:RR)=h*(η / 8):=by
   rw [setIntegral_const,Measure.real,Real.volume_Ioc,sub_zero,
    wi (ww h5),smul_eq_mul]
  rw [hx] at hle;nlinarith [h5,hη]
 have hex_θ:∃ θ ∈ Ioc (0:RR) h,∫ z:RR × Path,G (θ,z) ∂μ < η / 4:=by
  by_contra hno
  push Not at hno
  have hge:h*(η / 4) ≤ ∫ θ in Ioc (0:RR) h,(∫ z:RR × Path,G (θ,z) ∂μ):=by
   have hx:∫ _θ in Ioc (0:RR) h,(η / 4:RR)=h*(η / 4):=by
    rw [setIntegral_const,Measure.real,Real.volume_Ioc,sub_zero,
     wi (ww h5),smul_eq_mul]
   rw [← hx]
   exact setIntegral_mono_on (integrableOn_const (hs:=w2.ne))
    ka.integral_prod_left wc hno
  linarith
 obtain ⟨θ,hθ,hθ_err⟩:=hex_θ;let kg:RN:=⟨h,ww h5⟩;let θ_nn:RN:=⟨θ,ww hθ.1⟩
 let τ:Fin (n+2)->RN:=fun i =>
  if hi:i.val=0 then 0
  else if hi2:i.val=n+1 then T
  else θ_nn+((i.val - 1:ℕ):RN)*kg
 have hτ0:τ 0=0:=by simp [τ]
 have hτT:τ (Fin.last (n+1))=T:=by simp [τ]
 have hτ_le_T:∀ i:Fin (n+2),τ i ≤ T:=by
  intro i;dsimp only [τ];split_ifs with h1 h2
  · exact zero_le
  · exact le_refl T
  · rw [← wl]
    simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_natCast];have hi_le:i.val ≤ n:=by omega
    have j9:((i.val - 1:ℕ):RR) ≤ (n:RR) - 1:=by
     have:(i.val - 1:ℕ)+1 ≤ n:=by omega
     have kj:((i.val - 1:ℕ):RR)+1 ≤ (n:RR):=by exact_mod_cast this
     linarith
    have hnh:(n:RR)*h=(T:RR):=mul_div_cancel₀ (T:RR) (ne_of_gt h8);have hθcoe:(θ_nn:RR)=θ:=rfl;have j1:(kg:RR)=h:=rfl;rw [hθcoe,j1];nlinarith [hθ.2,h5]
 have hτ_mono:Monotone τ:=by
  intro a b hab;by_cases ha0:a.val=0
  · simp only [τ,dif_pos ha0]; exact zero_le
  · by_cases hbT:b.val=n+1
    · have hb0:b.val ≠ 0:=by omega
      have hτb:τ b=T:=by simp only [τ,dif_neg hb0,dif_pos hbT]
      rw [hτb]; exact hτ_le_T a
    · have haT:a.val ≠ n+1:=by omega
      have hb0:b.val ≠ 0:=by omega
      simp only [τ,dif_neg ha0,dif_neg haT,dif_neg hb0,dif_neg hbT];have hle:a.val - 1 ≤ b.val - 1:=Nat.sub_le_sub_right hab 1;exact add_le_add_right (wu (Nat.cast_le.mpr hle) zero_le) θ_nn
 let V:Fin (n+1)->Path->RR:=fun k w =>
  if k.val=0 then 0 else f (τ k.castSucc) w
 have kh:∀ k:Fin (n+1),@Measurable Path RR (past (τ k.castSucc)) _ (V k):=by
  intro k;dsimp only [V];by_cases hk:k.val=0
  · simp only [if_pos hk]; exact wv
  · simp only [if_neg hk]; exact k7 (τ k.castSucc)
 have j7:∀ k w,|V k w| ≤ (M:RR):=by
  intro k w;dsimp only [V];split_ifs
  · simp [Nat.cast_nonneg]
  · exact h4 _ w
 let c:qm T (n+1) :=
  ⟨τ,hτ0,hτ_mono,hτT,V,kh,(M:RR),Nat.cast_nonneg M,j7⟩
 have k8:∀ w:Path,
   (fun t:RR=>(f t w - c.eval t w) ^ 2) =ᵐ[volume.restrict (Ioc (0:RR) (T:RR))]
   (fun t:RR=>G (θ,(t,w))):=by
  intro w;let bad:Set RR:=(Finset.univ.image (fun i:Fin (n+2)=>(τ i:RR)):Set RR);have k4:volume bad=0:=Set.Finite.measure_zero (Finset.finite_toSet _) volume
  have k3:∀ᵐ t ∂(volume.restrict (Ioc (0:RR) (T:RR))),
    t ∈ Ioc (0:RR) (T:RR)/\t ∉ bad:=by
   filter_upwards [ae_restrict_mem wc,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr k4)] with t ht1 ht2
   exact ⟨ht1,ht2⟩
  filter_upwards [k3] with t ⟨ht_Ioc,ht_notbad⟩
  dsimp only [G];congr 2
  have k0:∀ i:Fin (n+2),t ≠ (τ i:RR):=by
   intro i heq;apply ht_notbad
   rw [heq];exact Finset.mem_coe.mpr (Finset.mem_image_of_mem (fun j:Fin (n+2)=>(τ j:RR)) (Finset.mem_univ i))
  have j4:∃ k:Fin (n+1),(τ k.castSucc:RR) < t/\t < (τ k.succ:RR):=by
   have j8:t < (τ (Fin.last (n+1)):RR) :=
    lt_of_le_of_ne (by simpa [hτT] using ht_Ioc.2) (k0 (Fin.last (n+1)))
   have kt:∃ j:ℕ,∃ hj:j < n+2,t < (τ ⟨j,hj⟩:RR) :=
    ⟨n+1,Nat.lt_succ_self _,j8⟩
   let m:=Nat.find kt;have kc:∃ hm:m < n+2,t < (τ ⟨m,hm⟩:RR):=Nat.find_spec kt;obtain ⟨hm_lt,hm_gt⟩:=kc
   have jf:0 < m:=by
    by_contra h0
    have hm0:m=0:=Nat.eq_zero_of_not_pos h0;have j3:(⟨m,hm_lt⟩:Fin (n+2))=0:=Fin.ext hm0;rw [j3,hτ0,NNReal.coe_zero] at hm_gt;linarith [ht_Ioc.1]
   let k:Fin (n+1):=⟨m - 1,by omega⟩
   have ke:k.succ=⟨m,hm_lt⟩:=Fin.ext (by dsimp [k]; omega)
   have j0:(τ k.castSucc:RR) < t:=by
    have jd:¬ t < (τ k.castSucc:RR):=by
     intro hlt;have je:=Nat.find_min kt (show m - 1 < m by omega)
     exact je ⟨by omega,hlt⟩
    exact lt_of_le_of_ne (le_of_not_gt jd) (Ne.symm (k0 k.castSucc))
   exact ⟨k,j0,ke ▸ hm_gt⟩
  obtain ⟨k,hk_lo,hk_hi⟩:=j4
  have ku:c.eval t w=V k w:=by
   dsimp only [qm.eval,c];rw [Finset.sum_eq_single k]
   · rw [if_pos ⟨hk_lo,ww hk_hi⟩]
   · intro j _ hjk
     have ks:¬ ((τ j.castSucc:RR) < t/\t ≤ (τ j.succ:RR)):=by
      intro ⟨hj1,hj2⟩;rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hle:(τ j.succ:RR) ≤ (τ k.castSucc:RR) :=
         wl.mpr (hτ_mono (Fin.succ_le_castSucc_iff.mpr hlt))
        linarith
      · have hle:(τ k.succ:RR) ≤ (τ j.castSucc:RR) :=
         wl.mpr (hτ_mono (Fin.succ_le_castSucc_iff.mpr hgt))
        linarith
     rw [if_neg ks]
   · intro h; exact absurd (Finset.mem_univ k) h
  rw [ku];by_cases hk0:k.val=0
  · simp only [V,if_pos hk0]
    have k6:k.succ=⟨1,by omega⟩:=Fin.ext (by simp [hk0])
    have hτ1:(τ k.succ:RR)=θ:=by
     rw [k6]; dsimp only [τ];have h10:(⟨1,by omega⟩:Fin (n+2)).val ≠ 0:=by simp
     have h1n:(⟨1,by omega⟩:Fin (n+2)).val ≠ n+1:=by simp; omega
     rw [dif_neg h10,dif_neg h1n];simp only [Nat.sub_self,Nat.cast_zero,zero_mul,add_zero];rfl
    rw [hτ1] at hk_hi
    have hl:((-1:ℤ):RR) ≤ (t - θ) / h:=by
     push_cast; rw [le_div_iff₀ h5]; linarith [ht_Ioc.1,hθ.2]
    have hh:(t - θ) / h < ((-1:ℤ):RR)+1:=by
     push_cast; rw [div_lt_iff₀ h5]; linarith
    have hfl:⌊(t - θ) / h⌋=-1:=Int.floor_eq_iff.mpr ⟨hl,hh⟩;rw [hfl];have jg:θ+((-1:ℤ):RR)*h ≤ 0:=by push_cast; linarith [hθ.2]
    dsimp only [f];rw [if_neg (fun hc=>not_lt_of_ge jg hc.1)]
  · simp only [V,if_neg hk0]
    have hq:k.castSucc.val ≠ n+1:=by
     have hklt:k.val < n+1:=k.isLt;change k.val ≠ n+1; omega
    have hτk:(τ k.castSucc:RR)=θ+((k.val - 1:ℕ):RR)*h:=by
     dsimp only [τ];have h1:k.castSucc.val ≠ 0:=by change k.val ≠ 0; exact hk0
     rw [dif_neg h1,dif_neg hq];change (θ_nn:RR)+((k.val - 1:ℕ):RR)*(kg:RR)=_;rfl
    have hτk_succ_le:(τ k.succ:RR) ≤ θ+((k.val:ℕ):RR)*h:=by
     by_cases hlast:k.succ.val=n+1
     · have hτs:τ k.succ=T:=by
        dsimp only [τ]; rw [dif_neg (by omega),dif_pos hlast]
       rw [hτs];have hkv:k.val=n:=by change k.val+1=n+1 at hlast; omega
       have hnh:(n:RR)*h=(T:RR):=mul_div_cancel₀ (T:RR) (ne_of_gt h8);rw [hkv]; linarith [hθ.1]
     · dsimp only [τ]
       have hs0:k.succ.val ≠ 0:=by change k.val+1 ≠ 0; omega
       rw [dif_neg hs0,dif_neg hlast];have h7:k.succ.val - 1=k.val:=by change k.val+1 - 1=k.val; omega
       rw [h7];change (θ_nn:RR)+((k.val:ℕ):RR)*(kg:RR) ≤ _;exact le_refl _
    rw [hτk] at hk_lo
    have hl:(((k.val - 1:ℕ):ℤ):RR) ≤ (t - θ) / h:=by
     push_cast; rw [le_div_iff₀ h5]; linarith
    have hh:(t - θ) / h < (((k.val - 1:ℕ):ℤ):RR)+1:=by
     push_cast
     have kj:((k.val - 1:ℕ):RR)+1=(k.val:RR):=by
      have:k.val - 1+1=k.val:=Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
      exact_mod_cast this
     rw [kj,div_lt_iff₀ h5]; linarith
    have hfl:⌊(t - θ) / h⌋=((k.val - 1:ℕ):ℤ):=Int.floor_eq_iff.mpr ⟨hl,hh⟩;rw [hfl,hτk]; push_cast; rfl
 refine ⟨n+1,c,?_⟩
 have hd:Measurable (fun z:RR × Path=>c.eval z.1 z.2):=by
  refine Finset.measurable_sum _ fun k _=>?_
  exact (c.V_measurable k |>.comp measurable_snd).ite
   (measurable_fst wc) wv
 have hg:Integrable (fun z:RR × Path=>(u z.1 z.2 - f z.1 z.2) ^ 2) μ:=by
  have hn:Measurable (fun z:RR × Path=>(u z.1 z.2 - f z.1 z.2) ^ 2) :=
   (hu_meas.sub h3).pow_const 2
  have hbd:Integrable (fun z:RR × Path=>2*(u z.1 z.2) ^ 2+2*(M:RR) ^ 2) μ :=
   (hy.const_mul 2).add (integrable_const _)
  refine hbd.mono' hn.aestronglyMeasurable (wa fun z=>?_);rw [y6,wp (wr _)];have hf2:(f z.1 z.2) ^ 2 ≤ (M:RR) ^ 2:=qz (Nat.cast_nonneg M) (h4 z.1 z.2);nlinarith [wr (u z.1 z.2+f z.1 z.2)]
 have h9:Integrable (fun z:RR × Path=>(f z.1 z.2 - c.eval z.1 z.2) ^ 2) μ:=by
  have hn:Measurable (fun z:RR × Path=>(f z.1 z.2 - c.eval z.1 z.2) ^ 2) :=
   (h3.sub hd).pow_const 2
  refine Integrable.of_bound hn.aestronglyMeasurable ((2*(M:RR)) ^ 2)
   (wa fun z=>?_)
  rw [y6,wp (wr _)];have hce:|c.eval z.1 z.2| ≤ (M:RR):=c.eval_abs_le z.1 z.2
  have h7:|f z.1 z.2 - c.eval z.1 z.2| ≤ 2*(M:RR):=by
   linarith [abs_sub (f z.1 z.2) (c.eval z.1 z.2),h4 z.1 z.2,hce]
  exact qz (by positivity) h7
 have k1:Integrable (fun z:RR × Path=>(u z.1 z.2 - c.eval z.1 z.2) ^ 2) μ:=by
  refine ((hg.const_mul 2).add (h9.const_mul 2)).mono'
   ((hu_meas.sub hd).pow_const 2).aestronglyMeasurable
   (wa fun z=>?_)
  rw [y6,wp (wr _)];dsimp only [Pi.add_apply];nlinarith [wr ((u z.1 z.2 - f z.1 z.2) - (f z.1 z.2 - c.eval z.1 z.2))]
 have kl:∫ z:RR × Path,(u z.1 z.2 - f z.1 z.2) ^ 2 ∂μ =
   ∫ z:RR × Path,(u z.1 z.2 - h6 M z.1 z.2) ^ 2 ∂μ:=by
  refine integral_congr_ae ?_
  have hae:∀ᵐ z:RR × Path ∂μ,z.1 ∈ Ioc (0:RR) (T:RR):=by
   have h1:∀ᵐ t:RR ∂ν,t ∈ Ioc (0:RR) (T:RR):=ae_restrict_mem wc;exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h1
  filter_upwards [hae] with z hz
  rw [hp z hz]
 have hGθ_int:Integrable (fun z:RR × Path=>G (θ,z)) μ:=by
  have hn:Measurable (fun z:RR × Path=>G (θ,z)) :=
   k2.comp (measurable_const.prodMk wy)
  refine Integrable.of_bound hn.aestronglyMeasurable ((2*(M:RR)) ^ 2)
   (wa fun z=>?_)
  rw [y6,wp (wr _)]
  have h7:|f z.1 z.2 - f (θ+(⌊(z.1 - θ) / h⌋:ℤ)*h) z.2| ≤ 2*(M:RR):=by
   linarith [abs_sub (f z.1 z.2) (f (θ+(⌊(z.1 - θ) / h⌋:ℤ)*h) z.2),
    h4 z.1 z.2,h4 (θ+(⌊(z.1 - θ) / h⌋:ℤ)*h) z.2]
  exact qz (by positivity) h7
 have kr:∫ z:RR × Path,(f z.1 z.2 - c.eval z.1 z.2) ^ 2 ∂μ =
   ∫ z:RR × Path,G (θ,z) ∂μ:=by
  rw [integral_prod_symm _ h9,integral_prod_symm _ hGθ_int];refine integral_congr_ae (wa fun w=>?_);exact integral_congr_ae (k8 w)
 have jb:∫ w,(∫ t in Ioc (0:RR) (T:RR),(u t w - c.eval t w) ^ 2) ∂P =
   ∫ z:RR × Path,(u z.1 z.2 - c.eval z.1 z.2) ^ 2 ∂μ :=
  (integral_prod_symm _ k1).symm
 rw [jb]
 calc ∫ z:RR × Path,(u z.1 z.2 - c.eval z.1 z.2) ^ 2 ∂μ
     ≤ ∫ z:RR × Path,(2*(u z.1 z.2 - f z.1 z.2) ^ 2+2*(f z.1 z.2 - c.eval z.1 z.2) ^ 2) ∂μ:=by
       refine integral_mono k1 ((hg.const_mul 2).add (h9.const_mul 2)) fun z=>?_
       nlinarith [wr ((u z.1 z.2 - f z.1 z.2) - (f z.1 z.2 - c.eval z.1 z.2))]
   _ = 2*(∫ z:RR × Path,(u z.1 z.2 - f z.1 z.2) ^ 2 ∂μ) +
       2*(∫ z:RR × Path,(f z.1 z.2 - c.eval z.1 z.2) ^ 2 ∂μ):=by
       rw [integral_add (hg.const_mul 2) (h9.const_mul 2),
         integral_const_mul,integral_const_mul]
   _ < 2*(η / 4)+2*(η / 4):=by
       rw [kl,kr]; linarith
   _ = η:=by ring
lemma ys {T:RN} {P:Measure Path} [IsProbabilityMeasure P]
  (hT:0 < T) (hB:IsBrownianReal (fun t w=>w t) P)
  {u:RR->Path->RR} (hu:IsEnergyControl T P u)
  {ε:RR} (hε:0 < ε) :
  -log (P.real {w:Path | ∀ t:RN,t ≤ T->|w t| ≤ 1+ε}) ≤
   ∫ w,pathEnergy T u w ∂P:=by
 set E_u:RR:=∫ w,pathEnergy T u w ∂P
 have kn:0 ≤ E_u:=by
  refine integral_nonneg fun w=>?_
  unfold pathEnergy;rw [wb (y8 T)];exact mul_nonneg (by positivity) (integral_nonneg fun _=>wr _)
 have hc:(0:RR) < (T:RR):=wn.mpr hT;let S:Set Path:={w:Path | ∀ t:RN,t ≤ T->|w t| ≤ 1+ε}
 suffices h:∀ δ:RR,0 < δ->-E_u - δ ≤ log (P.real S) by
  have hle:-E_u ≤ log (P.real S):=by
   by_contra hlt
   push Not at hlt
   have:=h ((-E_u - log (P.real S)) / 2) (by linarith)
   linarith
  linarith
 intro δ hδ
 let F:RR->RR:=fun x =>
  log (1 - x) -
   (((Real.sqrt (2*E_u)+Real.sqrt (x*ε ^ 2 / (T:RR))) ^ 2 / 2) +
    Real.sqrt (x*(Real.sqrt (2*E_u)+Real.sqrt (x*ε ^ 2 / (T:RR))) ^ 2)) / (1 - x)
 have he:ContinuousAt F 0:=by
  have h1:ContinuousAt (fun x:RR=>log (1 - x)) 0 :=
   (Real.continuousAt_log (by norm_num)).comp (continuous_const.sub w0).continuousAt
  have h2:ContinuousAt (fun x:RR=>1 - x) 0 :=
   (continuous_const.sub w0).continuousAt
  have h3:ContinuousAt (fun x:RR=>Real.sqrt (2*E_u)+Real.sqrt (x*ε ^ 2 / (T:RR))) 0 :=
   continuousAt_const.add (Real.continuous_sqrt.continuousAt.comp
    (((continuous_id.mul wz).div_const _).continuousAt))
  have kq:ContinuousAt (fun x:RR =>
    ((Real.sqrt (2*E_u)+Real.sqrt (x*ε ^ 2 / (T:RR))) ^ 2 / 2) +
     Real.sqrt (x*(Real.sqrt (2*E_u)+Real.sqrt (x*ε ^ 2 / (T:RR))) ^ 2)) 0 :=
   ((h3.pow 2).div_const 2).add (Real.continuous_sqrt.continuousAt.comp (continuousAt_id.mul (h3.pow 2)))
  exact h1.sub (kq.div h2 (by norm_num))
 have hF0:F 0=-E_u:=by
  dsimp only [F];simp only [sub_zero,Real.log_one,zero_mul,zero_div,Real.sqrt_zero,add_zero,div_one];rw [Real.sq_sqrt (by linarith)]
  ring
 rw [Metric.continuousAt_iff] at he;obtain ⟨r0,hr₀_pos,hr0⟩:=he δ hδ;let x₀:RR:=min (r0 / 2) (1 / 2);have h8:0 < x₀:=lt_min (by positivity) (by norm_num)
 have kf:x₀ < 1:=lt_of_le_of_lt (min_le_right _ _) (by norm_num)
 have h7:x₀ < r0:=lt_of_le_of_lt (min_le_left _ _) (by linarith)
 let η:RR:=x₀*ε ^ 2 / (T:RR);have hη_pos:0 < η:=by positivity
 obtain ⟨N,c,hc_err⟩:=z9 hT hu hη_pos;let A:Set Path:={w:Path | ∀ t:RN,t ≤ T->|c.shiftMap w t| ≤ 1+ε};have hf:MeasurableSet A:=c.shiftMap_measurable (qo T (1+ε));let D:Path->RR:=fun w=>∫ t in Ioc (0:RR) (T:RR),(u t w - c.eval t w) ^ 2;have k5:∀ w,0 ≤ D w:=fun w=>integral_nonneg fun _=>wr _
 have h6:Integrable D P:=by
  have h9:=hu.1
  have h5:Measurable (fun z:RR × Path=>c.eval z.1 z.2) :=
   Finset.measurable_sum _ fun k _ =>
    ((c.V_measurable k).comp measurable_snd).ite (measurable_fst wc) wv
  let ν:Measure RR:=volume.restrict (Ioc (0:RR) (T:RR));have hν_fin:IsFiniteMeasure ν:=⟨by simp [ν,Real.volume_Ioc]⟩
  have ha:Integrable (fun z:RR × Path=>(u z.1 z.2) ^ 2) (ν.prod P):=by
   refine ⟨(h9.pow_const 2).aestronglyMeasurable,?_⟩
   rw [hasFiniteIntegral_iff_ofReal (wa fun _=>wr _)]
   have kk:=lintegral_prod_symm (μ:=ν) (ν:=P)
    (fun z:RR × Path=>ofReal ((u z.1 z.2) ^ 2))
    (ENNReal.measurable_ofReal.comp (h9.pow_const 2)).aemeasurable
   rw [kk]
   have k8:∀ᵐ w ∂P,∫⁻ t,ofReal ((u t w) ^ 2) ∂ν =
     ofReal (2*pathEnergy T u w):=by
    filter_upwards [hu.2.2.1] with w hw
    have k7:IntegrableOn (fun t=>(u t w) ^ 2) (Ioc (0:RR) (T:RR)) volume :=
     (intervalIntegrable_iff_integrableOn_Ioc_of_le (y8 T)).mp hw.1
    have hpe:2*pathEnergy T u w =
      ∫ t in Ioc (0:RR) (T:RR),(u t w) ^ 2:=by
     unfold pathEnergy;rw [wb (y8 T)]; ring
    rw [hpe,← ofReal_integral_eq_lintegral_ofReal k7
     (wa fun _=>wr _)]
   rw [lintegral_congr_ae k8]
   have hnn:0 ≤ᵐ[P] fun w=>2*pathEnergy T u w :=
    wa fun w=>by
     change 0 ≤ 2*((1 / 2:RR)*∫ t in (0:RR)..(T:RR),(u t w) ^ 2);rw [wb (y8 T)];exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (integral_nonneg fun _=>wr _))
   exact (hasFiniteIntegral_iff_ofReal hnn).mp (hu.2.2.2.const_mul 2).2
  have k2:Integrable (fun z:RR × Path=>(c.eval z.1 z.2) ^ 2) (ν.prod P):=by
   refine Integrable.of_bound (h5.pow_const 2).aestronglyMeasurable (c.B ^ 2)
    (wa fun z=>?_)
   rw [y6,wp (wr _)];exact c.eval_sq_le z.1 z.2
  have hh:Integrable (fun z:RR × Path=>(u z.1 z.2 - c.eval z.1 z.2) ^ 2) (ν.prod P):=by
   refine ((ha.const_mul 2).add (k2.const_mul 2)).mono'
    ((h9.sub h5).pow_const 2).aestronglyMeasurable
    (wa fun z=>?_)
   rw [y6,wp (wr _)];dsimp only [Pi.add_apply];nlinarith [wr (u z.1 z.2+c.eval z.1 z.2)]
  exact hh.integral_prod_right
 have hy:∀ᵐ w ∂P,w ∈ Aᶜ->ε ^ 2 / (T:RR) ≤ D w:=by
  filter_upwards [hu.2.2.1] with w hw hwAc
  by_contra hlt
  push Not at hlt
  apply hwAc
  intro t ht;have hcap:=hw.2 t ht
  have ka:c.driftPath w t=∫ s in (0:RR)..(t:RR),c.eval s w :=
   (c.intervalIntegral_eval w t).symm
  have hdiff:|c.shiftMap w t - (w t+∫ s in (0:RR)..(t:RR),u s w)| ≤ ε:=by
   change |(w t+c.driftPath w t) - (w t+∫ s in (0:RR)..(t:RR),u s w)| ≤ ε;rw [ka]
   have heq:(w t+∫ s in (0:RR)..(t:RR),c.eval s w) -
     (w t+∫ s in (0:RR)..(t:RR),u s w) =
     -(∫ s in (0:RR)..(t:RR),(u s w - c.eval s w)):=by
    have hi:IntervalIntegrable (fun s=>u s w) volume 0 t:=by
     have k4:IntervalIntegrable (fun s=>(u s w) ^ 2) volume 0 t :=
      hw.1.mono_set (Set.uIcc_subset_uIcc_left (by
       rw [Set.uIcc_of_le (y8 T)];exact ⟨y8 t,wl.mpr ht⟩))
     have hg:Measurable (fun s=>u s w) :=
      hu.1.comp (measurable_id.prodMk wv)
     rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (y8 t)] at k4 ⊢
     have:IsFiniteMeasure (volume.restrict (Ioc (0:RR) (t:RR))) :=
      ⟨by simp [Real.volume_Ioc]⟩
     refine (k4.add (integrable_const (1:RR))).mono' hg.aestronglyMeasurable
      (wa fun s=>?_)
     rw [y6]; dsimp only [Pi.add_apply];nlinarith [sq_abs (u s w),wr (|u s w| - 1)]
    have ho:IntervalIntegrable (fun s=>c.eval s w) volume 0 t:=by
     rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (y8 t)]
     have:IsFiniteMeasure (volume.restrict (Ioc (0:RR) (t:RR))) :=
      ⟨by simp [Real.volume_Ioc]⟩
     have hm:Measurable (fun s=>c.eval s w) :=
      Finset.measurable_sum _ fun k _=>measurable_const.ite wc wv
     refine Integrable.of_bound hm.aestronglyMeasurable c.B (wa fun s=>?_);rw [y6];exact c.eval_abs_le s w
    rw [intervalIntegral.integral_sub hi ho]; ring
   rw [heq,abs_neg,wb (y8 t)]
   have h0:IntegrableOn (fun s=>(u s w - c.eval s w) ^ 2) (Ioc (0:RR) (T:RR)) volume:=by
    have hu2:IntegrableOn (fun s=>(u s w) ^ 2) (Ioc (0:RR) (T:RR)) volume :=
     (intervalIntegrable_iff_integrableOn_Ioc_of_le (y8 T)).mp hw.1
    have hm:Measurable (fun s=>u s w - c.eval s w) :=
     (hu.1.comp (measurable_id.prodMk wv)).sub
      (Finset.measurable_sum _ fun k _=>measurable_const.ite wc wv)
    have:IsFiniteMeasure (volume.restrict (Ioc (0:RR) (T:RR))) :=
     ⟨by simp [Real.volume_Ioc]⟩
    refine ((hu2.const_mul 2).add (integrable_const (2*c.B ^ 2))).mono'
     (hm.pow_const 2).aestronglyMeasurable (wa fun s=>?_)
    rw [y6,wp (wr _)];dsimp only [Pi.add_apply];have hce2:(c.eval s w) ^ 2 ≤ c.B ^ 2:=c.eval_sq_le s w;nlinarith [wr (u s w+c.eval s w)]
   have h4:IntegrableOn (fun s=>|u s w - c.eval s w|) (Ioc (0:RR) (T:RR)) volume:=by
    have:IsFiniteMeasure (volume.restrict (Ioc (0:RR) (T:RR))) :=
     ⟨by simp [Real.volume_Ioc]⟩
    refine (h0.add (integrable_const (1:RR))).mono'
     ((hu.1.comp (measurable_id.prodMk wv)).sub
      (Finset.measurable_sum _ fun k _=>measurable_const.ite wc wv)).abs.aestronglyMeasurable
     (wa fun s=>?_)
    rw [y6,abs_abs];dsimp only [Pi.add_apply];nlinarith [sq_abs (u s w - c.eval s w),wr (|u s w - c.eval s w| - 1)]
   have hcs_t:|∫ s in Ioc (0:RR) (t:RR),(u s w - c.eval s w)| ≤
     ∫ s in Ioc (0:RR) (T:RR),|u s w - c.eval s w|:=by
    calc |∫ s in Ioc (0:RR) (t:RR),(u s w - c.eval s w)|
        ≤ ∫ s in Ioc (0:RR) (t:RR),|u s w - c.eval s w|:=by
          simpa [y6] using norm_integral_le_integral_norm (fun s=>u s w - c.eval s w)
      _ ≤ ∫ s in Ioc (0:RR) (T:RR),|u s w - c.eval s w| :=
          setIntegral_mono_set h4 (wa fun _=>ws _)
            (wa (Set.Ioc_subset_Ioc_right (wl.mpr ht)))
   have hamgm:∫ s in Ioc (0:RR) (T:RR),|u s w - c.eval s w| ≤
     ((T:RR) / (2*ε))*D w+ε / 2:=by
    have hpt:∀ s ∈ Ioc (0:RR) (T:RR),
      |u s w - c.eval s w| ≤ ((T:RR) / (2*ε))*(u s w - c.eval s w) ^ 2+ε / (2*(T:RR)):=by
     intro s _
     have hsq:0 ≤ (Real.sqrt ((T:RR) / (2*ε))*|u s w - c.eval s w| -
       Real.sqrt (ε / (2*(T:RR)))) ^ 2:=wr _
     have ks:Real.sqrt ((T:RR) / (2*ε))*Real.sqrt (ε / (2*(T:RR)))=1 / 2:=by
      rw [← Real.sqrt_mul (by positivity)]
      have kl:((T:RR) / (2*ε))*(ε / (2*(T:RR)))=(1 / 2) ^ 2:=by
       field_simp [ne_of_gt hc,ne_of_gt hε]
      rw [kl,Real.sqrt_sq (by norm_num)]
     have h1:Real.sqrt ((T:RR) / (2*ε)) ^ 2=(T:RR) / (2*ε):=Real.sq_sqrt (by positivity)
     have h2:Real.sqrt (ε / (2*(T:RR))) ^ 2=ε / (2*(T:RR)):=Real.sq_sqrt (by positivity)
     have hsq':0 ≤ ((T:RR) / (2*ε))*(u s w - c.eval s w) ^ 2 -
       |u s w - c.eval s w|+ε / (2*(T:RR)):=by
      have k9:(Real.sqrt ((T:RR) / (2*ε))*|u s w - c.eval s w| -
        Real.sqrt (ε / (2*(T:RR)))) ^ 2 =
        Real.sqrt ((T:RR) / (2*ε)) ^ 2*|u s w - c.eval s w| ^ 2 -
        2*(Real.sqrt ((T:RR) / (2*ε))*Real.sqrt (ε / (2*(T:RR))))*|u s w - c.eval s w| +
        Real.sqrt (ε / (2*(T:RR))) ^ 2:=by ring
      rw [k9,h1,h2,ks,sq_abs] at hsq;linarith
     linarith
    have hk:IntegrableOn (fun s=>((T:RR) / (2*ε))*(u s w - c.eval s w) ^ 2+ε / (2*(T:RR)))
      (Ioc (0:RR) (T:RR)) volume :=
     (h0.const_mul _).add (integrableOn_const (hs:=w2.ne))
    calc ∫ s in Ioc (0:RR) (T:RR),|u s w - c.eval s w|
        ≤ ∫ s in Ioc (0:RR) (T:RR),
            (((T:RR) / (2*ε))*(u s w - c.eval s w) ^ 2+ε / (2*(T:RR))) :=
          setIntegral_mono_on h4 hk wc hpt
      _ = ((T:RR) / (2*ε))*D w+ε / 2:=by
          rw [integral_add (h0.const_mul _) (integrableOn_const (hs:=w2.ne)),
            integral_const_mul,setIntegral_const,Measure.real,Real.volume_Ioc,sub_zero,
            wi (y8 T),smul_eq_mul]
          dsimp only [D];have kr:(T:RR) ≠ 0:=ne_of_gt hc;field_simp [kr]
   have hdw:((T:RR) / (2*ε))*D w ≤ ε / 2:=by
    have h1:=wt (ww hlt) (show 0 ≤ (T:RR) / (2*ε) by positivity)
    have h2:((T:RR) / (2*ε))*(ε ^ 2 / (T:RR))=ε / 2:=by
     field_simp [ne_of_gt hc,ne_of_gt hε]
    linarith
   linarith
  have htri:|c.shiftMap w t| ≤ |w t+∫ s in (0:RR)..(t:RR),u s w| +
    |c.shiftMap w t - (w t+∫ s in (0:RR)..(t:RR),u s w)|:=by
   have:=abs_add_le (w t+∫ s in (0:RR)..(t:RR),u s w)
    (c.shiftMap w t - (w t+∫ s in (0:RR)..(t:RR),u s w))
   simpa using this
  linarith
 have k3:P.real Aᶜ ≤ x₀:=by
  have h1:(ε ^ 2 / (T:RR))*P.real Aᶜ ≤ ∫ w,D w ∂P:=by
   have kb:(ε ^ 2 / (T:RR))*P.real Aᶜ=∫ _w in Aᶜ,(ε ^ 2 / (T:RR)) ∂P:=by
    rw [setIntegral_const,smul_eq_mul,mul_comm]
   rw [kb]
   calc ∫ _w in Aᶜ,(ε ^ 2 / (T:RR)) ∂P
       ≤ ∫ w in Aᶜ,D w ∂P:=by
         refine setIntegral_mono_ae_restrict (integrableOn_const (hs:=measure_ne_top P _))
           h6.integrableOn ?_
         filter_upwards [ae_restrict_mem hf.compl,ae_restrict_of_ae hy] with w hwA hw
         exact hw hwA
     _ ≤ ∫ w,D w ∂P:=setIntegral_le_integral h6 (wa k5)
  have h2:(ε ^ 2 / (T:RR))*P.real Aᶜ < (ε ^ 2 / (T:RR))*x₀:=by
   have:(ε ^ 2 / (T:RR))*x₀=η:=by dsimp only [η]; ring
   linarith
  exact ww (lt_of_mul_lt_mul_left h2 (by positivity))
 have kt:P.real A=1 - P.real Aᶜ:=by
  have hsum:=measureReal_add_measureReal_compl (μ:=P) hf;have huniv:P.real Set.univ=1:=by simp [Measure.real]
  linarith
 have hp:1 - x₀ ≤ P.real A:=by linarith
 have hd:0 < P.real A:=by linarith
 have ke:2*∫ w,c.energy w ∂P ≤ (Real.sqrt (2*E_u)+Real.sqrt η) ^ 2:=by
  have hv:2*∫ w,c.energy w ∂P =
    ∫ w,(∫ t in Ioc (0:RR) (T:RR),(c.eval t w) ^ 2) ∂P:=by
   rw [← integral_const_mul];refine integral_congr_ae (wa fun w=>?_);dsimp only;rw [← c.integral_eval_sq w]; ring
  have hq:2*E_u =
    ∫ w,(∫ t in Ioc (0:RR) (T:RR),(u t w) ^ 2) ∂P:=by
   dsimp only [E_u];rw [← integral_const_mul];refine integral_congr_ae (wa fun w=>?_);dsimp only [pathEnergy];rw [wb (y8 T)]; ring
  have kj:∫ w,D w ∂P < η:=hc_err;have ki:0 ≤ ∫ w,D w ∂P:=integral_nonneg k5;by_cases hE0:2*E_u=0
  · have ku:∫ w,(∫ t in Ioc (0:RR) (T:RR),(u t w) ^ 2) ∂P=0:=hq ▸ hE0
    have k6:∀ᵐ w ∂P,∫ t in Ioc (0:RR) (T:RR),(u t w) ^ 2=0:=by
     have k7:Integrable (fun w=>∫ t in Ioc (0:RR) (T:RR),(u t w) ^ 2) P:=by
      have:(fun w=>∫ t in Ioc (0:RR) (T:RR),(u t w) ^ 2) =
        fun w=>2*pathEnergy T u w:=by
       ext w; unfold pathEnergy;rw [wb (y8 T)]; ring
      rw [this]; exact hu.2.2.2.const_mul 2
     exact (integral_eq_zero_iff_of_nonneg (fun w=>integral_nonneg fun _=>wr _) k7).mp ku
    have km:2*∫ w,c.energy w ∂P ≤ ∫ w,D w ∂P:=by
     rw [hv]
     have hb:Integrable (fun w=>∫ t in Ioc (0:RR) (T:RR),(c.eval t w) ^ 2) P:=by
      have:(fun w=>∫ t in Ioc (0:RR) (T:RR),(c.eval t w) ^ 2) =
        fun w=>2*c.energy w:=by
       ext w; rw [← c.integral_eval_sq w]; ring
      rw [this]; exact c.integrable_energy.const_mul 2
     refine integral_mono_ae hb h6 ?_
     filter_upwards [k6,hu.2.2.1] with w hw0 hw
     have ha:IntegrableOn (fun t=>(u t w) ^ 2) (Ioc (0:RR) (T:RR)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (y8 T)).mp hw.1
     have hx:∀ᵐ t ∂(volume.restrict (Ioc (0:RR) (T:RR))),u t w=0:=by
      have kp:=(integral_eq_zero_iff_of_nonneg (fun _=>wr _) ha).mp hw0;filter_upwards [kp] with t ht
      exact sq_eq_zero_iff.mp ht
     dsimp only [D]
     have heq:∫ t in Ioc (0:RR) (T:RR),(u t w - c.eval t w) ^ 2 =
       ∫ t in Ioc (0:RR) (T:RR),(c.eval t w) ^ 2:=by
      refine integral_congr_ae ?_
      filter_upwards [hx] with t ht
      rw [ht,zero_sub,neg_sq]
     linarith
    rw [hE0,Real.sqrt_zero,zero_add,Real.sq_sqrt (ww hη_pos)];linarith
  · have hr:0 < 2*E_u:=lt_of_le_of_ne (by linarith) (Ne.symm hE0)
    let α:RR:=Real.sqrt η / Real.sqrt (2*E_u);have hα_pos:0 < α:=div_pos (Real.sqrt_pos.mpr hη_pos) (Real.sqrt_pos.mpr hr)
    have hstep:2*∫ w,c.energy w ∂P ≤ (1+α)*(2*E_u)+(1+α⁻¹)*∫ w,D w ∂P:=by
     rw [hv,hq,← integral_const_mul,← integral_const_mul]
     have hl:Integrable (fun w=>∫ t in Ioc (0:RR) (T:RR),(u t w) ^ 2) P:=by
      have:(fun w=>∫ t in Ioc (0:RR) (T:RR),(u t w) ^ 2) =
        fun w=>2*pathEnergy T u w:=by
       ext w; unfold pathEnergy;rw [wb (y8 T)]; ring
      rw [this]; exact hu.2.2.2.const_mul 2
     have hb:Integrable (fun w=>∫ t in Ioc (0:RR) (T:RR),(c.eval t w) ^ 2) P:=by
      have:(fun w=>∫ t in Ioc (0:RR) (T:RR),(c.eval t w) ^ 2) =
        fun w=>2*c.energy w:=by
       ext w; rw [← c.integral_eval_sq w]; ring
      rw [this]; exact c.integrable_energy.const_mul 2
     rw [← integral_add (hl.const_mul _) (h6.const_mul _)];refine integral_mono_ae hb ((hl.const_mul _).add (h6.const_mul _)) ?_
     filter_upwards [hu.2.2.1] with w hw
     have hu2:IntegrableOn (fun t=>(u t w) ^ 2) (Ioc (0:RR) (T:RR)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (y8 T)).mp hw.1
     have hc2:IntegrableOn (fun t=>(c.eval t w) ^ 2) (Ioc (0:RR) (T:RR)) volume:=by
      have:IsFiniteMeasure (volume.restrict (Ioc (0:RR) (T:RR))):=⟨by simp [Real.volume_Ioc]⟩
      have hm:Measurable (fun t=>(c.eval t w) ^ 2) :=
       (Finset.measurable_sum _ fun k _=>measurable_const.ite wc wv).pow_const 2
      refine Integrable.of_bound hm.aestronglyMeasurable (c.B ^ 2) (wa fun t=>?_);rw [y6,wp (wr _)];exact c.eval_sq_le t w
     have hd2:IntegrableOn (fun t=>(u t w - c.eval t w) ^ 2) (Ioc (0:RR) (T:RR)) volume:=by
      have hm:Measurable (fun t=>(u t w - c.eval t w) ^ 2) :=
       ((hu.1.comp (measurable_id.prodMk wv)).sub
        (Finset.measurable_sum _ fun k _=>measurable_const.ite wc wv)).pow_const 2
      refine ((hu2.const_mul 2).add (hc2.const_mul 2)).mono' hm.aestronglyMeasurable
       (wa fun t=>?_)
      rw [y6,wp (wr _)];dsimp only [Pi.add_apply];nlinarith [wr (u t w+c.eval t w)]
     dsimp only [D]
     rw [← integral_const_mul,← integral_const_mul,
      ← integral_add (hu2.const_mul _) (hd2.const_mul _)]
     refine setIntegral_mono_on hc2 ((hu2.const_mul _).add (hd2.const_mul _)) wc fun t _=>?_
     have hsq:0 ≤ (Real.sqrt α*u t w+(Real.sqrt α)⁻¹*(u t w - c.eval t w)) ^ 2:=wr _;have h1:Real.sqrt α ^ 2=α:=Real.sq_sqrt (ww hα_pos);have h2:(Real.sqrt α)⁻¹ ^ 2=α⁻¹:=by rw [inv_pow,h1]
     have h3:Real.sqrt α*(Real.sqrt α)⁻¹=1 :=
      mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hα_pos))
     have k9:(Real.sqrt α*u t w+(Real.sqrt α)⁻¹*(u t w - c.eval t w)) ^ 2 =
       Real.sqrt α ^ 2*(u t w) ^ 2 +
       2*(Real.sqrt α*(Real.sqrt α)⁻¹)*(u t w*(u t w - c.eval t w)) +
       (Real.sqrt α)⁻¹ ^ 2*(u t w - c.eval t w) ^ 2:=by ring
     rw [k9,h1,h2,h3] at hsq;nlinarith [hsq]
    have ko:(1+α)*(2*E_u)+(1+α⁻¹)*∫ w,D w ∂P ≤
      (1+α)*(2*E_u)+(1+α⁻¹)*η:=by
     have hpos:0 ≤ 1+α⁻¹:=by positivity
     nlinarith
    have halg:(1+α)*(2*E_u)+(1+α⁻¹)*η =
      (Real.sqrt (2*E_u)+Real.sqrt η) ^ 2:=by
     dsimp only [α];set a:=Real.sqrt (2*E_u);set b:=Real.sqrt η;have h1:a ≠ 0:=ne_of_gt (Real.sqrt_pos.mpr hr);have h2:b ≠ 0:=ne_of_gt (Real.sqrt_pos.mpr hη_pos);have hs1:a ^ 2=2*E_u:=Real.sq_sqrt (ww hr);have hs2:b ^ 2=η:=Real.sq_sqrt (ww hη_pos);rw [← hs1,← hs2];field_simp [h1,h2]
     ring
    linarith
 have hj:=c.jensen_bound hB hd
 have k1:log (1 - x₀) ≤ log (P.real A) :=
  Real.log_le_log (by linarith) hp
 have k0 :
   ∫ w,c.energy w ∂P+Real.sqrt (P.real Aᶜ*(2*∫ w,c.energy w ∂P)) ≤
    (Real.sqrt (2*E_u)+Real.sqrt η) ^ 2 / 2 +
     Real.sqrt (x₀*(Real.sqrt (2*E_u)+Real.sqrt η) ^ 2):=by
  have h1:∫ w,c.energy w ∂P ≤ (Real.sqrt (2*E_u)+Real.sqrt η) ^ 2 / 2:=by linarith
  have h2:Real.sqrt (P.real Aᶜ*(2*∫ w,c.energy w ∂P)) ≤
    Real.sqrt (x₀*(Real.sqrt (2*E_u)+Real.sqrt η) ^ 2):=by
   refine Real.sqrt_le_sqrt ?_
   have kd:0 ≤ 2*∫ w,c.energy w ∂P :=
    mul_nonneg (by positivity) (integral_nonneg c.energy_nonneg)
   exact mul_le_mul k3 ke kd (ww h8)
  linarith
 have hn :
   (∫ w,c.energy w ∂P+Real.sqrt (P.real Aᶜ*(2*∫ w,c.energy w ∂P))) / P.real A ≤
    ((Real.sqrt (2*E_u)+Real.sqrt η) ^ 2 / 2 +
     Real.sqrt (x₀*(Real.sqrt (2*E_u)+Real.sqrt η) ^ 2)) / (1 - x₀):=by
  have hz:0 ≤ (Real.sqrt (2*E_u)+Real.sqrt η) ^ 2 / 2 +
    Real.sqrt (x₀*(Real.sqrt (2*E_u)+Real.sqrt η) ^ 2):=by positivity
  calc (∫ w,c.energy w ∂P+Real.sqrt (P.real Aᶜ*(2*∫ w,c.energy w ∂P))) / P.real A
      ≤ ((Real.sqrt (2*E_u)+Real.sqrt η) ^ 2 / 2 +
          Real.sqrt (x₀*(Real.sqrt (2*E_u)+Real.sqrt η) ^ 2)) / P.real A :=
        div_le_div_of_nonneg_right k0 (ww hd)
    _ ≤ ((Real.sqrt (2*E_u)+Real.sqrt η) ^ 2 / 2 +
          Real.sqrt (x₀*(Real.sqrt (2*E_u)+Real.sqrt η) ^ 2)) / (1 - x₀) :=
        div_le_div_of_nonneg_left hz (by linarith) hp
 have kc:|F x₀ - (-E_u)| < δ:=by
  rw [← hF0,← wo];exact hr0 (by rw [wo,sub_zero,wq h8]; exact h7)
 have kh:-E_u - δ ≤ F x₀:=by linarith [(abs_lt.mp kc).1]
 have kg:F x₀ ≤ log (P.real S):=by
  dsimp only [F,S] at k1 hn hj ⊢
  change log (1 - x₀) -
   (((Real.sqrt (2*E_u)+Real.sqrt η) ^ 2 / 2) +
    Real.sqrt (x₀*(Real.sqrt (2*E_u)+Real.sqrt η) ^ 2)) / (1 - x₀) ≤ _
  linarith
 linarith
theorem yj {T:RN} {P:Measure Path} [IsProbabilityMeasure P]
  (hT:0 < T) (hB:IsBrownianReal (fun t w=>w t) P)
  (h5:0 < P.real {w:Path | ∀ t:RN,t ≤ T->|w t| ≤ 1})
  {u:RR->Path->RR} (hu:IsEnergyControl T P u) :
  -log (P.real {w:Path | ∀ t:RN,t ≤ T->|w t| ≤ 1}) ≤
   ∫ w,pathEnergy T u w ∂P:=by
 let S:ℕ->Set Path:=fun n=>{w:Path | ∀ t:RN,t ≤ T->|w t| ≤ 1+1 / ((n:RR)+1)}
 have h2:(⋂ n:ℕ,S n)={w:Path | ∀ t:RN,t ≤ T->|w t| ≤ 1}:=by
  ext w;simp only [Set.mem_iInter,Set.mem_ofPred_eq,S];constructor
  · intro h t ht
    by_contra hgt
    push Not at hgt
    obtain ⟨n,hn⟩:=exists_nat_one_div_lt (sub_pos.mpr hgt);have:=h n t ht
    linarith
  · intro h n t ht
    have:(0:RR) < 1 / ((n:RR)+1):=by positivity
    linarith [h t ht]
 have h3:Antitone S:=by
  intro m n hmn w hw t ht
  have hle:1 / ((n:RR)+1) ≤ 1 / ((m:RR)+1) :=
   one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  linarith [hw t ht]
 have h4:Tendsto (fun n:ℕ=>P (S n)) atTop (𝓝 (P (⋂ n:ℕ,S n))) :=
  tendsto_measure_iInter_atTop (fun n=>(qo T _).nullMeasurableSet)
   h3 ⟨0,measure_ne_top P _⟩
 rw [h2] at h4
 have h0:Tendsto (fun n:ℕ=>P.real (S n)) atTop
   (𝓝 (P.real {w:Path | ∀ t:RN,t ≤ T->|w t| ≤ 1})) :=
  (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp h4
 have h1:Tendsto (fun n:ℕ=>-log (P.real (S n))) atTop
   (𝓝 (-log (P.real {w:Path | ∀ t:RN,t ≤ T->|w t| ≤ 1}))) :=
  ((Real.continuousAt_log (ne_of_gt h5)).neg).tendsto.comp h0
 refine le_of_tendsto h1 (wa fun n=>?_);exact ys hT hB hu (show (0:RR) < 1 / ((n:RR)+1) by positivity)
noncomputable def ω (n:ℕ):RR:=((n:RR)+1)*Real.pi / 2
noncomputable def eig (n:ℕ):RR:=(ω n) ^ 2 / 2
noncomputable def φ (n:ℕ) (x:RR):RR:=sin (ω n*(x+1))
lemma q7 (n:ℕ):0 < ω n:=by
 unfold ω; positivity
lemma zj (n:ℕ):0 < eig n:=by
 unfold eig; have:=q7 n; positivity
lemma x4 (n:ℕ):φ n (-1)=0:=by
 simp [φ]
lemma y1 (n:ℕ):φ n 1=0:=by
 unfold φ ω
 have h:((n:RR)+1)*Real.pi / 2*(1+1)=((n+1:ℕ):RR)*Real.pi:=by
  push_cast; ring
 rw [h,Real.sin_nat_mul_pi]
lemma qr (n:ℕ) (x:RR):|φ n x| ≤ 1 :=
 Real.abs_sin_le_one _
lemma vs (n:ℕ):Continuous (φ n):=by
 unfold φ; fun_prop
lemma yz (n:ℕ) (x:RR) :
  HasDerivAt (φ n) (ω n*cos (ω n*(x+1))) x:=by
 unfold φ
 have h1:HasDerivAt (fun y:RR=>ω n*(y+1)) (ω n) x:=by
  simpa using ((hasDerivAt_id x).add_const (1:RR)).const_mul (ω n)
 simpa [mul_comm] using h1.sin
lemma xx (n:ℕ) (x:RR) :
  HasDerivAt (fun y=>cos (ω n*(y+1))) (-(ω n*φ n x)) x:=by
 unfold φ
 have h1:HasDerivAt (fun y:RR=>ω n*(y+1)) (ω n) x:=by
  simpa using ((hasDerivAt_id x).add_const (1:RR)).const_mul (ω n)
 simpa [mul_comm,neg_mul] using h1.cos
lemma y5 (n:ℕ) :
  ∫ x in (-1:RR)..1,φ n x=if Even n then 2 / ω n else 0:=by
 have hω:ω n ≠ 0:=ne_of_gt (q7 n)
 have hd:∀ x ∈ Set.uIcc (-1:RR) 1,
   HasDerivAt (fun y=>-cos (ω n*(y+1)) / ω n) (φ n x) x:=by
  intro x _;have h1:=((xx n x).neg).div_const (ω n);exact h1.congr_deriv (by rw [neg_neg,mul_div_cancel_left₀ _ hω])
 have h3:IntervalIntegrable (φ n) volume (-1) 1 :=
  (vs n).intervalIntegrable _ _
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd h3]
 have h1:ω n*(1+1)=((n+1:ℕ):RR)*Real.pi:=by
  unfold ω; push_cast; ring
 have h2:ω n*(-1+1)=0:=by ring
 rw [h1,h2,Real.cos_zero,Real.cos_nat_mul_pi];split_ifs with he
 · obtain ⟨k,rfl⟩:=he
   have h0:(-1:RR) ^ (k+k+1)=-1:=by
    rw [show k+k+1=2*k+1 by omega,pow_succ,pow_mul]; norm_num
   rw [h0]; ring
 · rw [Nat.not_even_iff_odd] at he
   obtain ⟨k,rfl⟩:=he
   have h0:(-1:RR) ^ (2*k+1+1)=1:=by
    rw [show 2*k+1+1=2*(k+1) by omega,pow_mul]; norm_num
   rw [h0]; ring
lemma ym (m n:ℕ) :
  ∫ x in (-1:RR)..1,φ m x*φ n x=if m=n then 1 else 0:=by
 have h4:∀ x:RR,φ m x*φ n x =
   (cos ((ω m - ω n)*(x+1)) - cos ((ω m+ω n)*(x+1))) / 2:=by
  intro x;unfold φ;have h1:=Real.cos_sub (ω m*(x+1)) (ω n*(x+1));have h2:=Real.cos_add (ω m*(x+1)) (ω n*(x+1));have he1:(ω m - ω n)*(x+1)=ω m*(x+1) - ω n*(x+1):=by ring
  have he2:(ω m+ω n)*(x+1)=ω m*(x+1)+ω n*(x+1):=by ring
  rw [he1,he2,h1,h2]; ring
 simp_rw [h4];have h0:0 < ω m+ω n:=add_pos (q7 m) (q7 n)
 have h3:∫ x in (-1:RR)..1,cos ((ω m+ω n)*(x+1))=0:=by
  have hd:∀ x ∈ Set.uIcc (-1:RR) 1,
    HasDerivAt (fun y=>sin ((ω m+ω n)*(y+1)) / (ω m+ω n))
     (cos ((ω m+ω n)*(x+1))) x:=by
   intro x _
   have h1:HasDerivAt (fun y:RR=>(ω m+ω n)*(y+1)) (ω m+ω n) x:=by
    simpa using ((hasDerivAt_id x).add_const (1:RR)).const_mul (ω m+ω n)
   have h2:=h1.sin.div_const (ω m+ω n);exact h2.congr_deriv (by rw [mul_div_cancel_right₀ _ (ne_of_gt h0)])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
   ((by fun_prop:Continuous (fun x:RR=>cos ((ω m+ω n)*(x+1)))).intervalIntegrable (-1) 1)]
  have h1:(ω m+ω n)*(1+1)=((m+n+2:ℕ):RR)*Real.pi:=by
   unfold ω; push_cast; ring
  have h2:(ω m+ω n)*(-1+1)=0:=by ring
  rw [h1,h2,Real.sin_nat_mul_pi,Real.sin_zero]; ring
 rw [intervalIntegral.integral_div,
  intervalIntegral.integral_sub
   ((by fun_prop:Continuous (fun x:RR=>cos ((ω m - ω n)*(x+1)))).intervalIntegrable (-1) 1)
   ((by fun_prop:Continuous (fun x:RR=>cos ((ω m+ω n)*(x+1)))).intervalIntegrable (-1) 1),
  h3,sub_zero]
 by_cases hmn:m=n
 · subst hmn
   simp [sub_self,Real.cos_zero]
 · rw [if_neg hmn]
   have hne:ω m - ω n ≠ 0:=by
    unfold ω;intro heq
    have h5:(m:RR)=(n:RR):=by
     have hpi:Real.pi ≠ 0:=Real.pi_ne_zero;have:((m:RR)+1)*Real.pi=((n:RR)+1)*Real.pi:=by linarith
     exact add_right_cancel (mul_right_cancel₀ hpi this)
    exact hmn (Nat.cast_injective h5)
   have hd:∀ x ∈ Set.uIcc (-1:RR) 1,
     HasDerivAt (fun y=>sin ((ω m - ω n)*(y+1)) / (ω m - ω n))
      (cos ((ω m - ω n)*(x+1))) x:=by
    intro x _
    have h1:HasDerivAt (fun y:RR=>(ω m - ω n)*(y+1)) (ω m - ω n) x:=by
     simpa using ((hasDerivAt_id x).add_const (1:RR)).const_mul (ω m - ω n)
    have h2:=h1.sin.div_const (ω m - ω n);exact h2.congr_deriv (by rw [mul_div_cancel_right₀ _ hne])
   rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop:Continuous (fun x:RR=>cos ((ω m - ω n)*(x+1)))).intervalIntegrable (-1) 1)]
   have h1:(ω m - ω n)*(1+1)=(((m:ℤ) - (n:ℤ):ℤ):RR)*Real.pi:=by
    unfold ω; push_cast; ring
   have h2:(ω m - ω n)*(-1+1)=0:=by ring
   rw [h1,h2,Real.sin_int_mul_pi,Real.sin_zero]; ring
lemma qy (k:ℕ) {s:RR} (hs:0 < s) :
  Summable (fun n:ℕ=>((n:RR)+1) ^ k*Real.exp (-eig n*s)):=by
 let m:ℕ:=k+2;let c:RR:=Real.pi ^ 2*s / 8;have hf:0 < c:=by positivity
 have h6:∀ n:ℕ,eig n*s=c*((n:RR)+1) ^ 2:=by
  intro n; unfold eig ω; dsimp only [c]; ring
 have h8:Summable (fun n:ℕ=>((Nat.factorial m:RR) / c ^ m)*(((n:RR)+1) ^ 2)⁻¹):=by
  refine Summable.mul_left _ ?_
  have h2:Summable (fun n:ℕ=>((n:RR) ^ 2)⁻¹) :=
   Real.summable_nat_pow_inv.mpr (by norm_num:1 < 2)
  have h4:=(summable_nat_add_iff 1).mpr h2;refine h4.congr fun n=>?_
  push_cast; rfl
 refine Summable.of_nonneg_of_le (fun n=>by positivity) (fun n=>?_) h8
 have hnn:0 ≤ eig n*s:=by rw [h6]; positivity
 have hd:=Real.pow_div_factorial_le_exp (eig n*s) hnn m;have h0:0 < Real.exp (eig n*s):=y7 _
 have hb:Real.exp (-eig n*s)=(Real.exp (eig n*s))⁻¹:=by
  rw [neg_mul,Real.exp_neg]
 rw [hb];have hn1:(1:RR) ≤ (n:RR)+1:=by linarith [Nat.cast_nonneg (α:=RR) n]
 have h3:c ^ m*((n:RR)+1) ^ (k+2) ≤ (eig n*s) ^ m:=by
  rw [h6,mul_pow];refine wt ?_ (by positivity)
  rw [← pow_mul];exact pow_le_pow_right₀ hn1 (by dsimp [m]; omega)
 have ha:(Real.exp (eig n*s))⁻¹ ≤ (Nat.factorial m:RR) / (c ^ m*((n:RR)+1) ^ (k+2)):=by
  rw [inv_le_iff_one_le_mul₀ h0]
  have h1:c ^ m*((n:RR)+1) ^ (k+2) / (Nat.factorial m:RR) ≤ Real.exp (eig n*s) :=
   le_trans (div_le_div_of_nonneg_right h3 (by positivity)) hd
  have h2:(Nat.factorial m:RR) / (c ^ m*((n:RR)+1) ^ (k+2))*Real.exp (eig n*s) ≥
    (Nat.factorial m:RR) / (c ^ m*((n:RR)+1) ^ (k+2)) *
     (c ^ m*((n:RR)+1) ^ (k+2) / (Nat.factorial m:RR)) :=
   wt h1 (by positivity)
  have hprod:(Nat.factorial m:RR) / (c ^ m*((n:RR)+1) ^ (k+2)) *
    (c ^ m*((n:RR)+1) ^ (k+2) / (Nat.factorial m:RR))=1:=by
   have hc:(Nat.factorial m:RR) ≠ 0:=by positivity
   have he:c ^ m*((n:RR)+1) ^ (k+2) ≠ 0:=by positivity
   field_simp [hc,he]
  linarith
 have h9:=wt ha (show 0 ≤ ((n:RR)+1) ^ k by positivity)
 refine le_trans h9 (le_of_eq ?_);have h5:(n:RR)+1 ≠ 0:=by positivity
 have h7:c ^ m ≠ 0:=by positivity
 rw [pow_add];field_simp [h5,h7]
 ring
lemma qn (k:ℕ) {s:RR} (hs:0 < s) :
  Summable (fun n:ℕ=>(ω n) ^ k*Real.exp (-eig n*s)):=by
 refine ((qy k hs).mul_left ((Real.pi / 2) ^ k)).congr fun n=>?_
 unfold ω; rw [mul_div_assoc,mul_pow]; ring
noncomputable def qi (s x y:RR):RR :=
 ∑' n:ℕ,Real.exp (-eig n*s)*φ n x*φ n y
noncomputable def qc (T t x:RR):RR :=
 ∑' n:ℕ,(if Even n then 2 / ω n else 0)*Real.exp (-eig n*(T - t))*φ n x
noncomputable def qk (T t x:RR):RR :=
 ∑' n:ℕ,(if Even n then 2 else 0)*Real.exp (-eig n*(T - t))*cos (ω n*(x+1))
noncomputable def vd (T t x:RR):RR :=
 ∑' n:ℕ,-((if Even n then 2*ω n else 0)*Real.exp (-eig n*(T - t))*φ n x)
noncomputable def vn (T t x:RR):RR :=
 ∑' n:ℕ,(if Even n then ω n else 0)*Real.exp (-eig n*(T - t))*φ n x
lemma yp (s y:RR):qi s (-1) y=0:=by
 simp [qi,x4]
lemma yx (s y:RR):qi s 1 y=0:=by
 simp [qi,y1]
lemma zv (s x:RR):qi s x (-1)=0:=by
 simp [qi,x4]
lemma xp (s x:RR):qi s x 1=0:=by
 simp [qi,y1]
lemma x7 (T t:RR):qc T t (-1)=0:=by
 simp [qc,x4]
lemma yv (T t:RR):qc T t 1=0:=by
 simp [qc,y1]
lemma yi {s:RR} (hs:0 < s) (x y:RR) :
  Summable (fun n:ℕ=>Real.exp (-eig n*s)*φ n x*φ n y):=by
 refine Summable.of_norm_bounded (qy 0 hs) fun n=>?_
 rw [y6,abs_mul,abs_mul,wq (y7 _),pow_zero,one_mul]
 calc Real.exp (-eig n*s)*|φ n x| * |φ n y|
     ≤ Real.exp (-eig n*s)*1*1 :=
       mul_le_mul (wt (qr n x) (ww (y7 _)))
         (qr n y) (ws _) (by positivity)
   _ = Real.exp (-eig n*s):=by ring
lemma qg {s:RR} (hs:0 < s) (x:RR):Continuous (fun y:RR=>qi s x y):=by
 refine continuous_tsum (fun n=>by unfold φ; fun_prop) (qy 0 hs) fun n y=>?_
 rw [y6,abs_mul,abs_mul,wq (y7 _),pow_zero,one_mul]
 calc Real.exp (-eig n*s)*|φ n x| * |φ n y|
     ≤ Real.exp (-eig n*s)*1*1 :=
       mul_le_mul (wt (qr n x) (ww (y7 _)))
         (qr n y) (ws _) (by positivity)
   _ = Real.exp (-eig n*s):=by ring
lemma qd {T t:RR} (ht:t < T):Continuous (fun x:RR=>qc T t x):=by
 have hs:0 < T - t:=sub_pos.mpr ht
 refine continuous_tsum (fun n=>by unfold φ; fun_prop)
  ((qy 0 hs).mul_left (4 / Real.pi)) fun n x=>?_
 rw [y6,abs_mul,abs_mul,wq (y7 _),pow_zero,one_mul]
 have h0:|(if Even n then 2 / ω n else 0:RR)| ≤ 4 / Real.pi:=by
  split_ifs
  · rw [wq (div_pos (by norm_num) (q7 n))]
    unfold ω;have hn1:(1:RR) ≤ (n:RR)+1:=by linarith [Nat.cast_nonneg (α:=RR) n]
    have hpi:0 < Real.pi:=Real.pi_pos;have hge:Real.pi / 2 ≤ ((n:RR)+1)*Real.pi / 2:=by nlinarith
    calc 2 / (((n:RR)+1)*Real.pi / 2) ≤ 2 / (Real.pi / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hge
      _ = 4 / Real.pi:=by field_simp [ne_of_gt hpi]; ring
  · rw [abs_zero]; positivity
 calc |(if Even n then 2 / ω n else 0:RR)| * Real.exp (-eig n*(T - t))*|φ n x|
     ≤ (4 / Real.pi)*Real.exp (-eig n*(T - t))*1 :=
       mul_le_mul (wu h0 (ww (y7 _)))
         (qr n x) (ws _) (by positivity)
   _ = 4 / Real.pi*Real.exp (-eig n*(T - t)):=by ring
lemma xf {s:RR} (hs:0 < s) (x:RR) (m:ℕ) :
  ∫ y in (-1:RR)..1,qi s x y*φ m y=Real.exp (-eig m*s)*φ m x:=by
 have hpt:∀ y:RR,qi s x y*φ m y =
   ∑' n:ℕ,(Real.exp (-eig n*s)*φ n x*φ n y)*φ m y:=by
  intro y; unfold qi; rw [tsum_mul_right]
 simp_rw [hpt];rw [wb (by norm_num:(-1:RR) ≤ 1)]
 have h0:∫ y in Ioc (-1:RR) 1,
   (∑' n:ℕ,(Real.exp (-eig n*s)*φ n x*φ n y)*φ m y) =
   ∑' n:ℕ,∫ y in Ioc (-1:RR) 1,(Real.exp (-eig n*s)*φ n x*φ n y)*φ m y:=by
  refine integral_tsum (fun n=>(by unfold φ; fun_prop:Continuous _).aestronglyMeasurable) ?_
  have hbd:∀ n:ℕ,
    ∫⁻ y in Ioc (-1:RR) 1,‖(Real.exp (-eig n*s)*φ n x*φ n y)*φ m y‖ₑ ≤
     ofReal (2*Real.exp (-eig n*s)):=by
   intro n
   calc ∫⁻ y in Ioc (-1:RR) 1,‖(Real.exp (-eig n*s)*φ n x*φ n y)*φ m y‖ₑ
       ≤ ∫⁻ _y in Ioc (-1:RR) 1,ofReal (Real.exp (-eig n*s)):=by
         refine lintegral_mono fun y=>?_
         rw [← ofReal_norm,y6];refine wh ?_
         rw [abs_mul,abs_mul,abs_mul,wq (y7 _)];have h1:=qr n x;have h2:=qr n y;have h3:=qr m y;have he:0 ≤ Real.exp (-eig n*s):=ww (y7 _);have h12:Real.exp (-eig n*s)*|φ n x| ≤ Real.exp (-eig n*s):=by nlinarith
         have h123:Real.exp (-eig n*s)*|φ n x| * |φ n y| ≤ Real.exp (-eig n*s):=by
           nlinarith [ws (φ n y)]
         nlinarith [ws (φ m y)]
     _ = ofReal (Real.exp (-eig n*s))*volume (Ioc (-1:RR) 1):=by
         rw [setLIntegral_const]
     _ = ofReal (2*Real.exp (-eig n*s)):=by
         rw [Real.volume_Ioc,show (1:RR) - (-1)=2 by norm_num,
           ← wg (ww (y7 _)),mul_comm]
  refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hbd) ?_)
  have h5:Summable (fun n:ℕ=>2*Real.exp (-eig n*s)):=by
   simpa using (qy 0 hs).mul_left 2
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n=>by positivity) h5]
  exact wk
 rw [h0]
 have h4:∀ n:ℕ,
   ∫ y in Ioc (-1:RR) 1,(Real.exp (-eig n*s)*φ n x*φ n y)*φ m y =
    if n=m then Real.exp (-eig n*s)*φ n x else 0:=by
  intro n
  have heq:(fun y=>(Real.exp (-eig n*s)*φ n x*φ n y)*φ m y) =
    fun y=>(Real.exp (-eig n*s)*φ n x)*(φ n y*φ m y):=by ext y; ring
  rw [heq,integral_const_mul,← wb (by norm_num:(-1:RR) ≤ 1),
   ym n m]
  split_ifs <;> ring
 simp_rw [h4];rw [tsum_ite_eq]
lemma ze {s:RR} (hs:0 < s) (x:RR) :
  ∫ y in (-1:RR)..1,qi s x y=qc s 0 x:=by
 unfold qi qc;rw [wb (by norm_num:(-1:RR) ≤ 1)]
 have h0:∫ y in Ioc (-1:RR) 1,(∑' n:ℕ,Real.exp (-eig n*s)*φ n x*φ n y) =
   ∑' n:ℕ,∫ y in Ioc (-1:RR) 1,Real.exp (-eig n*s)*φ n x*φ n y:=by
  refine integral_tsum (fun n=>(by unfold φ; fun_prop:Continuous _).aestronglyMeasurable) ?_
  have hbd:∀ n:ℕ,
    ∫⁻ y in Ioc (-1:RR) 1,‖Real.exp (-eig n*s)*φ n x*φ n y‖ₑ ≤
     ofReal (2*Real.exp (-eig n*s)):=by
   intro n
   calc ∫⁻ y in Ioc (-1:RR) 1,‖Real.exp (-eig n*s)*φ n x*φ n y‖ₑ
       ≤ ∫⁻ _y in Ioc (-1:RR) 1,ofReal (Real.exp (-eig n*s)):=by
         refine lintegral_mono fun y=>?_
         rw [← ofReal_norm,y6];refine wh ?_
         rw [abs_mul,abs_mul,wq (y7 _)];have h1:=qr n x;have h2:=qr n y;have he:0 ≤ Real.exp (-eig n*s):=ww (y7 _);have h12:Real.exp (-eig n*s)*|φ n x| ≤ Real.exp (-eig n*s):=by nlinarith
         nlinarith [ws (φ n y)]
     _ = ofReal (2*Real.exp (-eig n*s)):=by
         rw [setLIntegral_const,Real.volume_Ioc,show (1:RR) - (-1)=2 by norm_num,
           ← wg (ww (y7 _)),mul_comm]
  refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hbd) ?_)
  have h3:Summable (fun n:ℕ=>2*Real.exp (-eig n*s)):=by
   simpa using (qy 0 hs).mul_left 2
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n=>by positivity) h3]
  exact wk
 rw [h0];congr 1; ext n
 rw [integral_const_mul,← wb (by norm_num:(-1:RR) ≤ 1),
  y5 n,sub_zero]
 ring
lemma vj {T t s:RR} (hs:0 < s) (hts:t+s < T) (x:RR) :
  ∫ y in (-1:RR)..1,qi s x y*qc T (t+s) y=qc T t x:=by
 have hr:0 < T - (t+s):=sub_pos.mpr hts
 have h1:∀ y:RR,qc T (t+s) y=∫ z in (-1:RR)..1,qi (T - (t+s)) y z:=by
  intro y;rw [ze hr y];unfold qc; simp
 have hpt:∀ y:RR,qi s x y*qc T (t+s) y =
   ∑' n:ℕ,((if Even n then 2 / ω n else 0)*Real.exp (-eig n*(T - (t+s)))) *
    (qi s x y*φ n y):=by
  intro y;unfold qc;rw [← tsum_mul_left];congr 1; ext n; ring
 simp_rw [hpt];rw [wb (by norm_num:(-1:RR) ≤ 1)]
 have h4:∃ C:RR,0 ≤ C/\∀ y:RR,|qi s x y| ≤ C:=by
  refine ⟨∑' n:ℕ,Real.exp (-eig n*s),tsum_nonneg fun _=>ww (y7 _),fun y=>?_⟩
  have h0:=qy 0 hs;simp only [pow_zero,one_mul] at h0;have h1:=norm_tsum_le_tsum_norm (yi hs x y).norm;rw [y6] at h1;refine le_trans h1 (Summable.tsum_le_tsum (fun n=>?_) (yi hs x y).norm h0);rw [y6,abs_mul,abs_mul,wq (y7 _)];have h1x:=qr n x;have h2y:=qr n y;have he:=ww (y7 (-eig n*s));have h12:Real.exp (-eig n*s)*|φ n x| ≤ Real.exp (-eig n*s):=by nlinarith
  nlinarith [ws (φ n y)]
 obtain ⟨C,hC_nn,hC⟩:=h4
 have h6:∫ y in Ioc (-1:RR) 1,
   (∑' n:ℕ,((if Even n then 2 / ω n else 0)*Real.exp (-eig n*(T - (t+s)))) *
    (qi s x y*φ n y)) =
   ∑' n:ℕ,∫ y in Ioc (-1:RR) 1,
    ((if Even n then 2 / ω n else 0)*Real.exp (-eig n*(T - (t+s)))) *
     (qi s x y*φ n y):=by
  refine integral_tsum (fun n=>(continuous_const.mul
   ((qg hs x).mul (vs n))).aestronglyMeasurable) ?_
  have hbd:∀ n:ℕ,
    ∫⁻ y in Ioc (-1:RR) 1,
     ‖((if Even n then 2 / ω n else 0)*Real.exp (-eig n*(T - (t+s)))) *
      (qi s x y*φ n y)‖ₑ ≤
     ofReal (2*(4 / Real.pi)*C*Real.exp (-eig n*(T - (t+s)))):=by
   intro n
   have h5:|(if Even n then 2 / ω n else 0:RR)| ≤ 4 / Real.pi:=by
    split_ifs
    · rw [wq (div_pos (by norm_num) (q7 n))]
      unfold ω;have hn1:(1:RR) ≤ (n:RR)+1:=by linarith [Nat.cast_nonneg (α:=RR) n]
      have hpi:0 < Real.pi:=Real.pi_pos;have hge:Real.pi / 2 ≤ ((n:RR)+1)*Real.pi / 2:=by nlinarith
      calc 2 / (((n:RR)+1)*Real.pi / 2) ≤ 2 / (Real.pi / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hge
        _ = 4 / Real.pi:=by field_simp [ne_of_gt hpi]; ring
    · rw [abs_zero]; positivity
   calc ∫⁻ y in Ioc (-1:RR) 1,
         ‖((if Even n then 2 / ω n else 0)*Real.exp (-eig n*(T - (t+s)))) *
           (qi s x y*φ n y)‖ₑ
       ≤ ∫⁻ _y in Ioc (-1:RR) 1,ofReal ((4 / Real.pi)*C*Real.exp (-eig n*(T - (t+s)))):=by
         refine lintegral_mono fun y=>?_
         rw [← ofReal_norm,y6];refine wh ?_
         rw [abs_mul,abs_mul,abs_mul,wq (y7 _)];have h2:=hC y;have h3:=qr n y;have he:0 ≤ Real.exp (-eig n*(T - (t+s))):=ww (y7 _);have hb:|qi s x y| * |φ n y| ≤ C:=by nlinarith [ws (φ n y)]
         have ha:|(if Even n then 2 / ω n else 0:RR)| * Real.exp (-eig n*(T - (t+s))) ≤
             (4 / Real.pi)*Real.exp (-eig n*(T - (t+s))) :=
           wu h5 he
         have hprod:=mul_le_mul ha hb (by positivity) (by positivity)
         linarith
     _ = ofReal (2*(4 / Real.pi)*C*Real.exp (-eig n*(T - (t+s)))):=by
         rw [setLIntegral_const,Real.volume_Ioc,show (1:RR) - (-1)=2 by norm_num,
           ← wg (by positivity)]
         congr 1; ring
  refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hbd) ?_)
  have h0:Summable (fun n:ℕ=>2*(4 / Real.pi)*C*Real.exp (-eig n*(T - (t+s)))):=by
   simpa using (qy 0 hr).mul_left (2*(4 / Real.pi)*C)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n=>by positivity) h0]
  exact wk
 rw [h6];unfold qc;congr 1; ext n
 rw [integral_const_mul,← wb (by norm_num:(-1:RR) ≤ 1),
  xf hs x n]
 have h7:Real.exp (-eig n*(T - t)) =
   Real.exp (-eig n*(T - (t+s)))*Real.exp (-eig n*s):=by
  rw [← Real.exp_add]; congr 1; ring
 rw [h7]; ring
lemma xy {g:RR->RR} (hg:ContinuousOn g (Icc (-1:RR) 1))
  (he:g (-1)=0) (hb:g 1=0) {ε:RR} (hε:0 < ε) :
  ∃ (K:ℕ) (c:Fin K->RR),
   ∀ x ∈ Icc (-1:RR) 1,|g x - ∑ n:Fin K,c n*φ n.val x| < ε:=by
 have huc:UniformContinuousOn g (Icc (-1:RR) 1) :=
  isCompact_Icc.uniformContinuousOn_of_continuous hg
 rw [Metric.uniformContinuousOn_iff] at huc;obtain ⟨δ0,hδ₀_pos,hδ0⟩:=huc (ε / 2) (by positivity)
 let δ:RR:=min (δ0 / 2) (1 / 4);have hδ_pos:0 < δ:=lt_min (by positivity) (by norm_num)
 have hδ_lt_half:δ < 1 / 2:=lt_of_le_of_lt (min_le_right _ _) (by norm_num)
 have hδ_lt:δ < δ0:=lt_of_le_of_lt (min_le_left _ _) (by linarith)
 let χ:RR->RR:=fun x=>min 1 (min ((x+1) / δ) ((1 - x) / δ));have hχ_cont:Continuous χ:=by unfold χ; fun_prop
 have hχ_bounds:∀ x ∈ Icc (-1:RR) 1,0 ≤ χ x/\χ x ≤ 1:=by
  intro x hx
  refine ⟨le_min (by norm_num) (le_min (div_nonneg (by linarith [hx.1]) (ww hδ_pos))
   (div_nonneg (by linarith [hx.2]) (ww hδ_pos))),min_le_left _ _⟩
 have hχ_one:∀ x ∈ Icc (-1+δ) (1 - δ),χ x=1:=by
  intro x hx;have h1:1 ≤ (x+1) / δ:=(one_le_div hδ_pos).mpr (by linarith [hx.1])
  have h2:1 ≤ (1 - x) / δ:=(one_le_div hδ_pos).mpr (by linarith [hx.2])
  exact min_eq_left (le_min h1 h2)
 let χ2:RR->RR:=fun x =>
  max 0 (min 1 (min ((x+1 - δ / 2) / (δ / 2)) ((1 - δ / 2 - x) / (δ / 2))))
 have hχ₂_cont:Continuous χ2:=by unfold χ2; fun_prop
 have hχ₂_bounds:∀ x:RR,0 ≤ χ2 x/\χ2 x ≤ 1:=fun x =>
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
 have hχ₂_one:∀ x ∈ Icc (-1+δ) (1 - δ),χ2 x=1:=by
  intro x hx;have h1:1 ≤ (x+1 - δ / 2) / (δ / 2):=(one_le_div (by positivity)).mpr (by linarith [hx.1])
  have h2:1 ≤ (1 - δ / 2 - x) / (δ / 2):=(one_le_div (by positivity)).mpr (by linarith [hx.2])
  dsimp only [χ2]; rw [min_eq_left (le_min h1 h2),max_eq_right (by norm_num)]
 have hχ₂_zero_left:∀ x ≤ -1+δ / 2,χ2 x=0:=by
  intro x hx;have h1:(x+1 - δ / 2) / (δ / 2) ≤ 0:=div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have h2:min 1 (min ((x+1 - δ / 2) / (δ / 2)) ((1 - δ / 2 - x) / (δ / 2))) ≤ 0 :=
   le_trans (min_le_right _ _) (le_trans (min_le_left _ _) h1)
  exact max_eq_left h2
 have hχ₂_zero_right:∀ x,1 - δ / 2 ≤ x->χ2 x=0:=by
  intro x hx;have h1:(1 - δ / 2 - x) / (δ / 2) ≤ 0:=div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have h2:min 1 (min ((x+1 - δ / 2) / (δ / 2)) ((1 - δ / 2 - x) / (δ / 2))) ≤ 0 :=
   le_trans (min_le_right _ _) (le_trans (min_le_right _ _) h1)
  exact max_eq_left h2
 have h8:∀ x ∈ Icc (-1:RR) 1,|g x - g x*χ2 x| < ε / 2:=by
  intro x hx;by_cases hmid:x ∈ Icc (-1+δ) (1 - δ)
  · rw [hχ₂_one x hmid,mul_one,sub_self,abs_zero]; positivity
  · have h1m:0 ≤ 1 - χ2 x/\1 - χ2 x ≤ 1:=by
     have:=hχ₂_bounds x; constructor <;> linarith
    have hg_lt:|g x| < ε / 2:=by
     rw [Set.mem_Icc,not_and_or] at hmid;rcases hmid with hleft | hright
     · push Not at hleft
       have hd:dist x (-1) < δ0:=by
        rw [wo,show x - (-1)=x+1 by ring,wp (by linarith [hx.1])]
        linarith
       have:=hδ0 x hx (-1) ⟨le_refl _,by norm_num⟩ hd
       rwa [he,wo,sub_zero] at this
     · push Not at hright
       have hd:dist x 1 < δ0:=by
        rw [wo,abs_sub_comm,wp (by linarith [hx.2])]
        linarith
       have:=hδ0 x hx 1 ⟨by norm_num,le_refl _⟩ hd
       rwa [hb,wo,sub_zero] at this
    have heq:g x - g x*χ2 x=g x*(1 - χ2 x):=by ring
    rw [heq,abs_mul,wp h1m.1];nlinarith [ws (g x)]
 let I:Type:=Icc (-1:RR) 1
 have hφ0_pos:∀ x:RR,-1 < x->x < 1->0 < φ 0 x:=by
  intro x hx1 hx2;unfold φ ω;refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
  · have hpi:0 < Real.pi:=Real.pi_pos; nlinarith
  · have hpi:0 < Real.pi:=Real.pi_pos; nlinarith
 let fFun:RR->RR:=fun x=>if -1+δ / 4 ≤ x/\x ≤ 1 - δ / 4 then g x*χ2 x / φ 0 x else 0
 have hp:∀ x ∈ Icc (-1:RR) 1,fFun x*φ 0 x=g x*χ2 x:=by
  intro x _;dsimp only [fFun];split_ifs with h
  · have hz:=hφ0_pos x (by linarith [h.1]) (by linarith [h.2])
    exact div_mul_cancel₀ _ (ne_of_gt hz)
  · rw [zero_mul]
    rw [not_and_or] at h;rcases h with h1 | h2
    · rw [hχ₂_zero_left x (by linarith),mul_zero]
    · rw [hχ₂_zero_right x (by linarith),mul_zero]
 have h9:Continuous (fun x:I=>fFun x.val):=by
  rw [continuous_iff_continuousAt];intro x;by_cases hmid:-1+δ / 3 < x.val/\x.val < 1 - δ / 3
  · have hev:∀ᶠ y:I in 𝓝 x,fFun y.val=g y.val*χ2 y.val / φ 0 y.val:=by
     have h0:IsOpen {y:I | -1+δ / 4 < y.val/\y.val < 1 - δ / 4} :=
      (isOpen_lt wz continuous_subtype_val).inter
       (isOpen_lt continuous_subtype_val wz)
     have k1:x ∈ {y:I | -1+δ / 4 < y.val/\y.val < 1 - δ / 4} :=
      ⟨by linarith [hmid.1],by linarith [hmid.2]⟩
     filter_upwards [h0.mem_nhds k1] with y hy
     dsimp only [fFun];rw [if_pos ⟨ww hy.1,ww hy.2⟩]
    refine ContinuousAt.congr ?_ (hev.mono fun y h=>h.symm)
    have ho:ContinuousAt (fun y:I=>g y.val) x :=
     (hg.domRestrict).continuousAt
    have hχ_at:ContinuousAt (fun y:I=>χ2 y.val) x :=
     (hχ₂_cont.comp continuous_subtype_val).continuousAt
    have hφ_at:ContinuousAt (fun y:I=>φ 0 y.val) x :=
     ((vs 0).comp continuous_subtype_val).continuousAt
    exact (ho.mul hχ_at).div hφ_at (ne_of_gt (hφ0_pos x.val (by linarith [hmid.1]) (by linarith [hmid.2])))
  · have hev:∀ᶠ y:I in 𝓝 x,fFun y.val=0:=by
     rw [not_and_or] at hmid;rcases hmid with h1 | h2
     · have h0:IsOpen {y:I | y.val < -1+δ / 2} :=
        isOpen_lt continuous_subtype_val wz
       filter_upwards [h0.mem_nhds (by show x.val < -1+δ / 2; linarith)] with y hy
       dsimp only [fFun];split_ifs
       · rw [hχ₂_zero_left y.val (ww hy),mul_zero,zero_div]
       · rfl
     · have h0:IsOpen {y:I | 1 - δ / 2 < y.val} :=
        isOpen_lt wz continuous_subtype_val
       filter_upwards [h0.mem_nhds (by show 1 - δ / 2 < x.val; linarith)] with y hy
       dsimp only [fFun];split_ifs
       · rw [hχ₂_zero_right y.val (ww hy),mul_zero,zero_div]
       · rfl
    exact continuousAt_const.congr (hev.mono fun y h=>h.symm)
 let c0:C(I,RR):=⟨fun x=>cos (Real.pi*(x.val+1) / 2),by fun_prop⟩
 let A:Subalgebra RR C(I,RR):=Algebra.adjoin RR {c0}
 have hv:A.SeparatesPoints:=by
  intro x y hxy;refine ⟨c0,⟨c0,Algebra.subset_adjoin (Set.mem_singleton c0),rfl⟩,?_⟩
  intro heq;have ht:cos (Real.pi*(x.val+1) / 2)=cos (Real.pi*(y.val+1) / 2):=heq
  have hi:Real.pi*(x.val+1) / 2 ∈ Icc 0 Real.pi:=by
   have hpi:0 < Real.pi:=Real.pi_pos;exact ⟨by nlinarith [x.2.1],by nlinarith [x.2.2]⟩
  have hh:Real.pi*(y.val+1) / 2 ∈ Icc 0 Real.pi:=by
   have hpi:0 < Real.pi:=Real.pi_pos;exact ⟨by nlinarith [y.2.1],by nlinarith [y.2.2]⟩
  have harg:=Real.injOn_cos hi hh ht
  have hs:x.val=y.val:=by
   have hpi:Real.pi ≠ 0:=Real.pi_ne_zero;nlinarith [Real.pi_pos]
  exact hxy (Subtype.ext hs)
 have hu:A.topologicalClosure=⊤ :=
  ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hv
 let fC:C(I,RR):=⟨fun x=>fFun x.val,h9⟩
 have h7:fC ∈ closure (A:Set C(I,RR)):=by
  have:fC ∈ A.topologicalClosure:=by rw [hu]; trivial
  exact this
 rw [Metric.mem_closure_iff] at h7;obtain ⟨P,hP_mem,hP_dist⟩:=h7 (ε / 2) (by positivity)
 have h5:∀ q ∈ A,∃ (K:ℕ) (c:Fin K->RR),
   ∀ x:I,q x*φ 0 x.val=∑ n:Fin K,c n*φ n.val x.val:=by
  intro q hq;dsimp only [A] at hq;rw [Algebra.adjoin_singleton_eq_range_aeval] at hq;obtain ⟨p,rfl⟩:=hq
  have hw:∀ k:ℕ,∃ (K:ℕ) (c:Fin K->RR),
    ∀ x:RR,(cos (ω 0*(x+1))) ^ k*φ 0 x=∑ n:Fin K,c n*φ n.val x:=by
   intro k;induction k with
   | zero =>
     refine ⟨1,fun _=>1,fun x=>by simp⟩
   | succ k ih =>
     obtain ⟨K,c,hc⟩:=ih
     refine ⟨K+1,fun j =>
      (if h1:0 < j.val then (1 / 2)*c ⟨j.val - 1,by omega⟩ else 0) +
      (if h2:j.val+1 < K then (1 / 2)*c ⟨j.val+1,h2⟩ else 0),fun x=>?_⟩
     have hm:cos (ω 0*(x+1)) ^ (k+1)*φ 0 x =
       ∑ n:Fin K,c n*(cos (ω 0*(x+1))*φ n.val x):=by
      rw [pow_succ',mul_assoc,hc x,Finset.mul_sum];refine Finset.sum_congr rfl fun n _=>by ring
     rw [hm]
     have hl:∀ n:Fin K,
       cos (ω 0*(x+1))*φ n.val x =
        (1 / 2)*φ (n.val+1) x+(if n.val=0 then 0 else (1 / 2)*φ (n.val - 1) x):=by
      intro n;unfold φ ω
      have hr:=Real.sin_add (((n.val:RR)+1)*Real.pi / 2*(x+1))
       ((1:RR)*Real.pi / 2*(x+1))
      have ha:=Real.sin_sub (((n.val:RR)+1)*Real.pi / 2*(x+1))
       ((1:RR)*Real.pi / 2*(x+1))
      have h1:(((n.val+1:ℕ):RR)+1)*Real.pi / 2*(x+1) =
        ((n.val:RR)+1)*Real.pi / 2*(x+1)+(1:RR)*Real.pi / 2*(x+1):=by
       push_cast; ring
      rw [h1];by_cases hn0:n.val=0
      · simp only [hn0,↓reduceIte,add_zero,Nat.cast_zero,zero_add] at hr ha ⊢
        rw [sub_self,Real.sin_zero] at ha;linarith
      · rw [if_neg hn0]
        have h2:(((n.val - 1:ℕ):RR)+1)*Real.pi / 2*(x+1) =
          ((n.val:RR)+1)*Real.pi / 2*(x+1) - (1:RR)*Real.pi / 2*(x+1):=by
         have:((n.val - 1:ℕ):RR)+1=(n.val:RR):=by
          have k0:n.val - 1+1=n.val:=Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0);exact_mod_cast k0
         rw [this]; ring
        rw [h2]; simp only [Nat.cast_zero,zero_add] at hr ha ⊢;linarith
     simp_rw [hl,mul_add,Finset.sum_add_distrib,add_mul,Finset.sum_add_distrib];congr 1
     · rw [Fin.sum_univ_succ]
       simp only [Fin.val_zero,lt_self_iff_false,↓reduceDIte,zero_mul,zero_add,
        Fin.val_succ,Nat.succ_pos,Nat.add_sub_cancel]
       refine Finset.sum_congr rfl fun n _=>by ring
     · symm
       have h1:(∑ j:Fin (K+1),
         (if h2:j.val+1 < K then (1 / 2)*c ⟨j.val+1,h2⟩ else 0)*φ j.val x) =
         ∑ n:Fin K,if n.val=0 then 0 else c n*((1 / 2)*φ (n.val - 1) x):=by
        cases K with
        | zero=>simp
        | succ K' =>
          conv_lhs=>rw [Fin.sum_univ_castSucc]
          conv_rhs=>rw [Fin.sum_univ_succ]
          have h6:¬ ((Fin.last (K'+1)).val+1 < K'+1):=by simp
          rw [dif_neg h6,zero_mul,add_zero]
          simp only [Fin.val_zero,↓reduceIte,zero_add,Fin.val_succ,Nat.succ_ne_zero,
           Nat.add_sub_cancel]
          conv_lhs=>rw [Fin.sum_univ_castSucc]
          have h4:¬ ((Fin.last K').castSucc.val+1 < K'+1):=by simp
          rw [dif_neg h4,zero_mul,add_zero];refine Finset.sum_congr rfl fun j _=>?_
          have hn:j.castSucc.castSucc.val+1 < K'+1:=by
           have:=j.isLt; simp only [Fin.val_castSucc]; omega
          rw [dif_pos hn]
          have k3:(⟨j.castSucc.castSucc.val+1,hn⟩:Fin (K'+1))=j.succ :=
           Fin.ext (by simp)
          rw [k3];simp only [Fin.val_castSucc];ring
       rw [h1];refine Finset.sum_congr rfl fun n _=>by split_ifs <;> ring
  let deg:ℕ:=p.natDegree+1;choose K_pow c_pow h_pow using hw
  let Kmax:ℕ:=(wx deg).sup K_pow
  refine ⟨Kmax,fun j=>∑ k ∈ wx deg,
   p.coeff k*(if hjk:j.val < K_pow k then c_pow k ⟨j.val,hjk⟩ else 0),fun x=>?_⟩
  have hf:(Polynomial.aeval c0 p) x =
    ∑ k ∈ wx deg,p.coeff k*(cos (ω 0*(x.val+1))) ^ k:=by
   have hev:(Polynomial.aeval c0 p) x=Polynomial.eval (c0 x) p:=by
    induction p using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2=>simp [ih1,ih2]
    | monomial n a=>simp [Polynomial.aeval_monomial,Polynomial.eval_monomial]
   rw [hev,Polynomial.eval_eq_sum_range];refine Finset.sum_congr rfl fun k _=>?_
   congr 2; unfold c0 ω; simp; congr 1; ring
  change (Polynomial.aeval c0 p) x*φ 0 x.val=_;rw [hf,Finset.sum_mul]
  have k2:(∑ k ∈ wx deg,p.coeff k*cos (ω 0*(x.val+1)) ^ k*φ 0 x.val) =
    ∑ k ∈ wx deg,∑ j:Fin Kmax,
     (p.coeff k*(if hjk:j.val < K_pow k then c_pow k ⟨j.val,hjk⟩ else 0))*φ j.val x.val:=by
   refine Finset.sum_congr rfl fun k hk=>?_
   rw [mul_assoc,h_pow k x.val,Finset.mul_sum];have hle:K_pow k ≤ Kmax:=Finset.le_sup (f:=K_pow) hk;symm
   calc ∑ j:Fin Kmax,
         (p.coeff k*if hjk:j.val < K_pow k then c_pow k ⟨j.val,hjk⟩ else 0)*φ j.val x.val
       = ∑ j:Fin Kmax,
         if hjk:j.val < K_pow k then p.coeff k*(c_pow k ⟨j.val,hjk⟩*φ j.val x.val) else 0:=by
         refine Finset.sum_congr rfl fun j _=>by split_ifs <;> ring
     _ = ∑ n:Fin (K_pow k),p.coeff k*(c_pow k n*φ n.val x.val):=by
         rw [← Finset.sum_subset (Finset.filter_subset (fun j:Fin Kmax=>j.val < K_pow k) Finset.univ)
           (fun j _ hj=>by simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hj; exact dif_neg hj)]
         refine Finset.sum_bij (fun j hj=>⟨j.val,(Finset.mem_filter.mp hj).2⟩)
           (fun _ _=>Finset.mem_univ _)
           (fun a _ b _ h=>Fin.ext (by simpa using congrArg Fin.val h))
           (fun n _=>⟨⟨n.val,lt_of_lt_of_le n.isLt hle⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _,n.isLt⟩,Fin.ext rfl⟩)
           (fun j hj=>by simp [(Finset.mem_filter.mp hj).2])
  rw [k2,Finset.sum_comm];refine Finset.sum_congr rfl fun j _=>(Finset.sum_mul _ _ _).symm
 obtain ⟨K,c,hc⟩:=h5 P hP_mem;refine ⟨K,c,fun x hx=>?_⟩
 let xI:I:=⟨x,hx⟩;have h1:|g x - g x*χ2 x| < ε / 2:=h8 x hx
 have h2:|fC xI - P xI| < ε / 2:=by
  have hle:=ContinuousMap.dist_apply_le_dist (f:=fC) (g:=P) xI;rw [wo] at hle;exact lt_of_le_of_lt hle hP_dist
 have h3:|g x*χ2 x - ∑ n:Fin K,c n*φ n.val x| < ε / 2:=by
  rw [← hc xI,← hp x hx]
  have heq:fFun x*φ 0 x - P xI*φ 0 x=(fC xI - P xI)*φ 0 x:=by
   change fFun x*φ 0 x - P xI*φ 0 x=(fFun x - P xI)*φ 0 x; ring
  rw [heq,abs_mul]
  calc |fC xI - P xI| * |φ 0 x| ≤ |fC xI - P xI| * 1 :=
        wt (qr 0 x) (ws _)
    _ < ε / 2:=by linarith
 calc |g x - ∑ n:Fin K,c n*φ n.val x|
     ≤ |g x - g x*χ2 x|+|g x*χ2 x - ∑ n:Fin K,c n*φ n.val x|:=abs_sub_le _ _ _
   _ < ε / 2+ε / 2:=add_lt_add h1 h3
   _ = ε:=by ring
lemma z8 {v:RN} (hv:v ≠ 0) (c:RR) :
  gaussianReal 0 v {c}=0:=by
 rw [gaussianReal_of_var_ne_zero 0 hv,withDensity_apply _ (measurableSet_singleton c)];simp [Measure.restrict_singleton]
lemma x2 {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun t w=>w t) P) {ε T:RN} (hε:0 < ε) (hεT:ε ≤ T)
  {σ:RR} (hσ:σ=1\/σ=-1) (a:RR) :
  P {w:Path | sSup ((fun t:RN=>σ*w t) '' Icc ε T)=a}=0:=by
 let L:RN:=T - ε;have hεL:ε+L=T:=add_tsub_cancel_of_le hεT;let M:Path->RR:=fun w=>sSup ((fun u:RN=>σ*(w (ε+u) - w ε)) '' Icc 0 L);let h0:Path->(RN->RR):=fun w u=>w (ε+u) - w ε
 have h4:@Measurable Path RR (MeasurableSpace.comap h0 inferInstance) _ M:=by
  have:TopologicalSpace.SeparableSpace (Icc (0:RN) L):=inferInstance
  obtain ⟨D0,hD₀_cnt,hD₀_dense⟩:=TopologicalSpace.exists_countable_dense (Icc (0:RN) L);let D:Set RN:=((↑):Icc (0:RN) L->RN) '' D0;have hf:D.Countable:=hD₀_cnt.image _;have he:D ⊆ Icc 0 L:=by rintro _ ⟨x,_,rfl⟩; exact x.2
  have h9:Icc (0:RN) L ⊆ closure D:=by
   intro x hx;have hx':(⟨x,hx⟩:Icc (0:RN) L) ∈ closure D0:=hD₀_dense ⟨x,hx⟩;rw [mem_closure_iff] at hx' ⊢;intro V hV hxV
   obtain ⟨⟨y,hyI⟩,hyV,hyD0⟩:=hx' (((↑):Icc (0:RN) L->RN) ⁻¹' V)
    (hV.preimage continuous_subtype_val) hxV
   exact ⟨y,hyV,⟨⟨y,hyI⟩,hyD0,rfl⟩⟩
  refine measurable_of_Iic fun r=>?_
  have hi:M ⁻¹' Iic r=⋂ d ∈ D,{w:Path | σ*h0 w d ≤ r}:=by
   ext w;simp only [mem_preimage,mem_Iic,mem_iInter,mem_ofPred_eq]
   have h5:Continuous (fun u:RN=>σ*h0 w u) :=
    continuous_const.mul ((w.continuous.comp (continuous_const.add w0)).sub wz)
   have hne:((fun u:RN=>σ*h0 w u) '' Icc 0 L).Nonempty :=
    ⟨σ*h0 w 0,0,⟨le_refl 0,zero_le⟩,rfl⟩
   have hc:BddAbove ((fun u:RN=>σ*h0 w u) '' Icc 0 L) :=
    (isCompact_Icc.image h5).bddAbove
   constructor
   · intro h d hd
     exact le_trans (le_csSup hc ⟨d,he hd,rfl⟩) h
   · intro h
     refine csSup_le hne ?_
     rintro _ ⟨u,huI,rfl⟩;have hcl:IsClosed {s:RN | σ*h0 w s ≤ r}:=isClosed_le h5 wz;exact hcl.closure_subset_iff.mpr (fun d hd=>h d hd) (h9 huI)
  rw [hi];let _:MeasurableSpace Path:=MeasurableSpace.comap h0 inferInstance;refine MeasurableSet.biInter hf fun d _=>?_
  have hmd:@Measurable Path RR (MeasurableSpace.comap h0 inferInstance) _ (fun w=>σ*h0 w d):=by
   refine measurable_const.mul ?_
   intro A hA;exact ⟨(fun f:RN->RR=>f d) ⁻¹' A,measurable_pi_apply d hA,rfl⟩
  exact hmd measurableSet_Iic
 have hwε_past:@Measurable Path RR (past ε) _ (fun w=>σ*w ε):=by
  let _:MeasurableSpace Path:=past ε;refine measurable_const.mul ?_
  unfold past
  have hle:MeasurableSpace.comap (fun w:Path=>w ε) (borel RR) ≤
    ⨆ s:Set.Iic ε,MeasurableSpace.comap (fun w:Path=>w s.val) (borel RR) :=
   le_iSup (fun s:Set.Iic ε=>MeasurableSpace.comap (fun w:Path=>w s.val) (borel RR))
    ⟨ε,Set.mem_Iic.mpr (le_refl ε)⟩
  exact fun A hA=>hle _ ⟨A,hA,rfl⟩
 have h3:IndepFun h0 (fun w:Path=>σ*w ε) P :=
  zz hB ε hwε_past
 have hn:IndepFun (fun w:Path=>σ*w ε) M P:=by
  rw [IndepFun_iff_Indep] at h3 ⊢;exact indep_of_indep_of_le_right h3.symm h4.comap_le
 have h6:Measurable M:=by
  have h8:Measurable h0 :=
   measurable_pi_lambda _ fun u=>(qa (ε+u)).sub (qa ε)
  exact h4.mono h8.comap_le le_rfl
 have hwε_law:P.map (fun w:Path=>σ*w ε)=gaussianReal 0 ε:=by
  have h1:P.map (fun w:Path=>w ε)=gaussianReal 0 ε :=
   (hB.toIsPreBrownianReal.hasLaw_eval ε).map_eq
  rcases hσ with rfl | rfl
  · simpa using h1
  · have heq:(fun w:Path=>(-1:RR)*w ε)=(fun x:RR=>-x) ∘ (fun w:Path=>w ε):=by
     ext w; simp
    rw [heq,← Measure.map_map measurable_neg (qa ε),h1];have hgn:=gaussianReal_map_neg (μ:=(0:RR)) (v:=ε);simpa using hgn
 have hk:P.map (fun w:Path=>(σ*w ε,M w))=(gaussianReal 0 ε).prod (P.map M):=by
  rw [← hwε_law]
  exact (indepFun_iff_map_prod_eq_prod_map_map (measurable_const.mul (qa ε)).aemeasurable
   h6.aemeasurable).mp hn
 have ha:∀ w:Path,sSup ((fun t:RN=>σ*w t) '' Icc ε T)=σ*w ε+M w:=by
  intro w
  have h5:Continuous (fun u:RN=>σ*(w (ε+u) - w ε)) :=
   continuous_const.mul ((w.continuous.comp (continuous_const.add w0)).sub wz)
  have ho:((fun t:RN=>σ*w t) '' Icc ε T) =
    (fun x=>σ*w ε+x) '' ((fun u:RN=>σ*(w (ε+u) - w ε)) '' Icc 0 L):=by
   ext y;simp only [mem_image,mem_Icc];constructor
   · rintro ⟨t,⟨h1,h2⟩,rfl⟩
     refine ⟨σ*(w t - w ε),⟨t - ε,⟨zero_le,tsub_le_tsub_right h2 ε⟩,?_⟩,by ring⟩
     rw [add_tsub_cancel_of_le h1]
   · rintro ⟨_,⟨u,⟨_,huL⟩,rfl⟩,rfl⟩
     refine ⟨ε+u,⟨le_self_add,?_⟩,by ring⟩
     calc ε+u ≤ ε+L:=add_le_add (le_refl ε) huL
       _ = T:=hεL
  rw [ho]
  have hne:((fun u:RN=>σ*(w (ε+u) - w ε)) '' Icc 0 L).Nonempty :=
   ⟨σ*(w (ε+0) - w ε),0,⟨le_refl 0,zero_le⟩,rfl⟩
  have hc:BddAbove ((fun u:RN=>σ*(w (ε+u) - w ε)) '' Icc 0 L) :=
   (isCompact_Icc.image h5).bddAbove
  have hm:sSup ((fun x=>σ*w ε+x) '' ((fun u:RN=>σ*(w (ε+u) - w ε)) '' Icc 0 L)) ≤
    σ*w ε+M w:=by
   refine csSup_le (hne.image _) ?_
   rintro _ ⟨x,hx,rfl⟩;exact add_le_add (le_refl (σ*w ε)) (le_csSup hc hx)
  have hl:σ*w ε+M w ≤
    sSup ((fun x=>σ*w ε+x) '' ((fun u:RN=>σ*(w (ε+u) - w ε)) '' Icc 0 L)):=by
   have hh:BddAbove ((fun x=>σ*w ε+x) '' ((fun u:RN=>σ*(w (ε+u) - w ε)) '' Icc 0 L)) :=
    ⟨σ*w ε+M w,by rintro _ ⟨x,hx,rfl⟩; exact add_le_add (le_refl (σ*w ε)) (le_csSup hc hx)⟩
   have hsub:M w ≤ sSup ((fun x=>σ*w ε+x) '' ((fun u:RN=>σ*(w (ε+u) - w ε)) '' Icc 0 L)) -
     σ*w ε:=by
    refine csSup_le hne ?_
    intro x hx;have:=le_csSup hh ⟨x,hx,rfl⟩
    linarith
   linarith
  exact le_antisymm hm hl
 let E:Set (RR × RR):={p:RR × RR | p.1+p.2=a}
 have h7:MeasurableSet E :=
  isClosed_eq (continuous_fst.add continuous_snd) wz |>.measurableSet
 have hj:{w:Path | sSup ((fun t:RN=>σ*w t) '' Icc ε T)=a} =
   (fun w:Path=>(σ*w ε,M w)) ⁻¹' E:=by
  ext w; simp [E,ha w]
 have hb:Measurable (fun w:Path=>(σ*w ε,M w)) :=
  (measurable_const.mul (qa ε)).prodMk h6
 rw [hj,← Measure.map_apply hb h7,hk,Measure.prod_apply_symm h7]
 have hg:∀ m:RR,gaussianReal 0 ε ((fun x=>(x,m)) ⁻¹' E)=0:=by
  intro m
  have heq:((fun x=>(x,m)) ⁻¹' E)={a - m}:=by
   ext x; simp only [mem_preimage,mem_singleton_iff,E,mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [heq];exact z8 (ne_of_gt hε) (a - m)
 simp [hg]
lemma xl {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun t w=>w t) P) {T:RN} (hT:0 < T)
  {σ:RR} (hσ:σ=1\/σ=-1) {a:RR} (ha:0 < a) :
  P {w:Path | sSup ((fun t:RN=>σ*w t) '' Icc 0 T)=a}=0:=by
 let S:Set Path:={w:Path | sSup ((fun t:RN=>σ*w t) '' Icc 0 T)=a};let Z:Set Path:={w:Path | w 0 ≠ 0};have hZ:P Z=0:=ae_iff.mp hB.toIsPreBrownianReal.eval_zero_ae_eq_zero;let ε:ℕ->RN:=fun k=>T / ((k:RN)+2);have hε_pos:∀ k:ℕ,0 < ε k:=fun k=>div_pos hT (by positivity)
 have hε_le:∀ k:ℕ,ε k ≤ T:=by
  intro k;dsimp only [ε];rw [div_le_iff₀ (by positivity)]
  have h1:(1:RN) ≤ (k:RN)+2:=by
   have:(1:RR) ≤ (k:RR)+2:=by linarith [Nat.cast_nonneg (α:=RR) k]
   exact_mod_cast this
  calc T=T*1:=(mul_one T).symm
    _ ≤ T*((k:RN)+2):=wt h1 zero_le
 have h7:S ⊆ Z ∪ ⋃ k:ℕ,{w:Path | sSup ((fun t:RN=>σ*w t) '' Icc (ε k) T)=a}:=by
  intro w hw;by_cases hw0:w 0=0
  · right
    rw [mem_iUnion];have h3:Continuous (fun t:RN=>σ*w t):=continuous_const.mul w.continuous
    have hev:∀ᶠ t:RN in 𝓝 0,σ*w t < a:=by
     have hlt:σ*w 0 < a:=by rw [hw0,mul_zero]; exact ha
     exact h3.continuousAt.eventually (Iio_mem_nhds hlt)
    obtain ⟨δ,hδ_pos,hδ⟩:=Metric.eventually_nhds_iff.mp hev;obtain ⟨k,hk⟩:=exists_nat_gt ((T:RR) / δ);refine ⟨k,?_⟩
    have hεk_lt:(ε k:RR) < δ:=by
     have h8:(0:RR) < (k:RR)+2:=by positivity
     have hgt:(T:RR) / δ < (k:RR)+2:=by linarith
     have h1:(T:RR) < ((k:RR)+2)*δ:=(div_lt_iff₀ hδ_pos).mp hgt;change (T:RR) / ((k:RR)+2) < δ;exact (div_lt_iff₀ h8).mpr (by linarith)
    have h5:∀ t:RN,t ≤ ε k->σ*w t < a:=by
     intro t ht;apply hδ
     rw [NNReal.dist_eq,NNReal.coe_zero,sub_zero,wp (y8 t)];exact lt_of_le_of_lt (wl.mpr ht) hεk_lt
    have h9:(Icc (0:RN) T).Nonempty:=⟨0,le_refl 0,zero_le⟩;obtain ⟨t0,ht0I,ht₀_max⟩:=isCompact_Icc.exists_isMaxOn h9 h3.continuousOn
    have h4:σ*w t0=a:=by
     have hc:BddAbove ((fun t:RN=>σ*w t) '' Icc 0 T) :=
      (isCompact_Icc.image h3).bddAbove
     have h1:σ*w t0 ≤ a:=by rw [← hw]; exact le_csSup hc ⟨t0,ht0I,rfl⟩
     have h2:a ≤ σ*w t0:=by
      rw [← hw];refine csSup_le ⟨σ*w 0,0,⟨le_refl 0,zero_le⟩,rfl⟩ ?_
      rintro _ ⟨t,ht,rfl⟩;exact ht₀_max ht
     exact le_antisymm h1 h2
    have h0:ε k ≤ t0:=by
     by_contra hlt
     push Not at hlt
     linarith [h5 t0 (ww hlt),h4]
    have h6:BddAbove ((fun t:RN=>σ*w t) '' Icc (ε k) T) :=
     (isCompact_Icc.image h3).bddAbove
    have hb:((fun t:RN=>σ*w t) '' Icc (ε k) T).Nonempty :=
     ⟨σ*w t0,t0,⟨h0,ht0I.2⟩,rfl⟩
    apply le_antisymm
    · refine csSup_le hb ?_
      rintro _ ⟨t,ht,rfl⟩;have hle:σ*w t ≤ σ*w t0:=ht₀_max ⟨zero_le,ht.2⟩;linarith
    · rw [← h4]
      exact le_csSup h6 ⟨t0,⟨h0,ht0I.2⟩,rfl⟩
  · left; exact hw0
 refine measure_mono_null h7 ?_
 rw [measure_union_null_iff];refine ⟨hZ,measure_iUnion_null fun k=>x2 hB (hε_pos k) (hε_le k) hσ a⟩
lemma q5 {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun t w=>w t) P) {T:RN} (hT:0 < T)
  {x₀:RR} (hx0:x₀ ∈ Ioo (-1:RR) 1) :
  P ({w:Path | ∀ t:RN,t ≤ T->|x₀+w t| ≤ 1} \
    {w:Path | ∀ t:RN,t ≤ T->|x₀+w t| < 1})=0:=by
 have h5:{w:Path | ∀ t:RN,t ≤ T->|x₀+w t| ≤ 1} \
   {w:Path | ∀ t:RN,t ≤ T->|x₀+w t| < 1} ⊆
   {w:Path | sSup ((fun t:RN=>(1:RR)*w t) '' Icc 0 T)=1 - x₀} ∪
   {w:Path | sSup ((fun t:RN=>(-1:RR)*w t) '' Icc 0 T)=1+x₀}:=by
  rintro w ⟨hle,hnotlt⟩;simp only [mem_ofPred_eq,not_forall,not_lt] at hnotlt;obtain ⟨t0,ht0,hge⟩:=hnotlt;have h0:|x₀+w t0|=1:=le_antisymm (hle t0 ht0) hge
  have h1:BddAbove ((fun t:RN=>(1:RR)*w t) '' Icc 0 T) :=
   (isCompact_Icc.image (continuous_const.mul w.continuous)).bddAbove
  have h2:BddAbove ((fun t:RN=>(-1:RR)*w t) '' Icc 0 T) :=
   (isCompact_Icc.image (continuous_const.mul w.continuous)).bddAbove
  have h3:((fun t:RN=>(1:RR)*w t) '' Icc 0 T).Nonempty :=
   ⟨(1:RR)*w 0,0,⟨le_refl 0,zero_le⟩,rfl⟩
  have h4:((fun t:RN=>(-1:RR)*w t) '' Icc 0 T).Nonempty :=
   ⟨(-1:RR)*w 0,0,⟨le_refl 0,zero_le⟩,rfl⟩
  rcases eq_or_eq_neg_of_abs_eq h0 with hpos | hneg
  · left
    apply le_antisymm
    · refine csSup_le h3 ?_
      rintro _ ⟨t,ht,rfl⟩;have:=(abs_le.mp (hle t ht.2)).2; linarith
    · have:=le_csSup h1 ⟨t0,⟨zero_le,ht0⟩,rfl⟩
      linarith
  · right
    apply le_antisymm
    · refine csSup_le h4 ?_
      rintro _ ⟨t,ht,rfl⟩;have:=(abs_le.mp (hle t ht.2)).1; linarith
    · have:=le_csSup h2 ⟨t0,⟨zero_le,ht0⟩,rfl⟩
      linarith
 refine measure_mono_null h5 ?_
 rw [measure_union_null_iff]
 exact ⟨xl hB hT (Or.inl rfl) (by linarith [hx0.2]),
  xl hB hT (Or.inr rfl) (by linarith [hx0.1])⟩
lemma xs (v:RN) (c:RR) :
  ∫ x:RR,sin (c*x) ∂(gaussianReal 0 v)=0:=by
 have h0:(gaussianReal 0 v).map (fun x:RR=>-x)=gaussianReal 0 v:=by
  simpa using gaussianReal_map_neg (μ:=(0:RR)) (v:=v)
 have h1:∫ x:RR,sin (c*x) ∂(gaussianReal 0 v) =
   ∫ x:RR,sin (c*(-x)) ∂(gaussianReal 0 v):=by
  conv_lhs=>rw [← h0]
  exact integral_map measurable_neg.aemeasurable (by fun_prop:Continuous _).aestronglyMeasurable
 have h2:(fun x:RR=>sin (c*(-x)))=fun x:RR=>-sin (c*x):=by
  ext x; rw [mul_neg,Real.sin_neg]
 rw [h2,integral_neg] at h1;linarith
lemma xt (v:RN) (c:RR) :
  ∫ x:RR,cos (c*x) ∂(gaussianReal 0 v)=Real.exp (-(v:RR)*c ^ 2 / 2):=by
 have hcf:=charFun_gaussianReal (μ:=(0:RR)) (v:=v) c;rw [charFun_apply_real] at hcf;have hre:=congrArg Complex.re hcf
 have h4:Integrable (fun x:RR=>Complex.exp ((c*x:RR)*Complex.I)) (gaussianReal 0 v):=by
  refine Integrable.of_bound (by fun_prop:Continuous _).aestronglyMeasurable 1
   (wa fun x=>?_)
  rw [w3]
 have h3:(∫ x:RR,Complex.exp ((c*x:RR)*Complex.I) ∂(gaussianReal 0 v)).re =
   ∫ x:RR,cos (c*x) ∂(gaussianReal 0 v):=by
  have h0:=Complex.reCLM.integral_comp_comm h4;change Complex.reCLM (∫ x:RR,Complex.exp ((c*x:RR)*Complex.I) ∂(gaussianReal 0 v))=_;rw [← h0];congr 1; ext x;exact Complex.exp_ofReal_mul_I_re (c*x)
 have h2:(Complex.exp ((c:CC)*(0:RR)*Complex.I - (v:RR)*(c:CC) ^ 2 / 2)).re =
   Real.exp (-(v:RR)*c ^ 2 / 2):=by
  have heq:(c:CC)*(0:RR)*Complex.I - (v:RR)*(c:CC) ^ 2 / 2 =
    ((-(v:RR)*c ^ 2 / 2:RR):CC):=by push_cast; ring
  rw [heq,← Complex.ofReal_exp,Complex.ofReal_re]
 have h1:(fun x:RR=>Complex.exp ((c*x:RR)*Complex.I)) =
   fun x:RR=>Complex.exp ((c:CC)*(x:CC)*Complex.I):=by
  ext x; push_cast; rfl
 rw [← h1,h3,h2] at hre;exact hre
lemma z7 (n:ℕ) (v:RN) (x:RR) :
  ∫ y:RR,φ n (x+y) ∂(gaussianReal 0 v)=Real.exp (-eig n*(v:RR))*φ n x:=by
 have h0:∀ y:RR,φ n (x+y) =
   φ n x*cos (ω n*y)+cos (ω n*(x+1))*sin (ω n*y):=by
  intro y;unfold φ;rw [show ω n*(x+y+1)=ω n*(x+1)+ω n*y by ring,Real.sin_add]
 simp_rw [h0]
 have h2:Integrable (fun y:RR=>φ n x*cos (ω n*y)) (gaussianReal 0 v) :=
  Integrable.of_bound (by fun_prop:Continuous _).aestronglyMeasurable |φ n x|
   (wa fun y=>by
    rw [y6,abs_mul]
    calc |φ n x| * |cos (ω n*y)| ≤ |φ n x| * 1 :=
          wt (Real.abs_cos_le_one _) (ws _)
      _ = |φ n x|:=mul_one _)
 have h1:Integrable (fun y:RR=>cos (ω n*(x+1))*sin (ω n*y)) (gaussianReal 0 v) :=
  Integrable.of_bound (by fun_prop:Continuous _).aestronglyMeasurable |cos (ω n*(x+1))|
   (wa fun y=>by
    rw [y6,abs_mul]
    calc |cos (ω n*(x+1))| * |sin (ω n*y)| ≤ |cos (ω n*(x+1))| * 1 :=
          wt (Real.abs_sin_le_one _) (ws _)
      _ = |cos (ω n*(x+1))|:=mul_one _)
 rw [integral_add h2 h1,integral_const_mul,integral_const_mul,
  xt,xs,mul_zero,add_zero]
 unfold eig;rw [mul_comm];congr 2; ring
lemma ya (T:RN) (x₀ R:RR) :
  IsClosed {w:Path | ∀ t:RN,t ≤ T->|x₀+w t| ≤ R}:=by
 have heq:{w:Path | ∀ t:RN,t ≤ T->|x₀+w t| ≤ R} =
   ⋂ t:Set.Iic T,{w:Path | |x₀+w t.val| ≤ R}:=by
  ext w; simp
 rw [heq]
 exact isClosed_iInter fun t =>
  isClosed_le (continuous_abs.comp (continuous_const.add (ve t.val))) wz
lemma va (T:RN) (x₀ R:RR) :
  MeasurableSet {w:Path | ∀ t:RN,t ≤ T->|x₀+w t| ≤ R} :=
 (ya T x₀ R).measurableSet
noncomputable def qv (T:RN) (N k:ℕ):RN :=
 (k:RN)*(T / ((N+1:ℕ):RN))
noncomputable def zi (T:RN) (n:ℕ) (t:RN) (x:RR):RR :=
 Real.exp (-eig n*((T:RR) - (t:RR)))*φ n x
noncomputable def vm (T:RN) (x₀:RR) (n N:ℕ):ℕ->Path->RR
 | 0,w=>zi T n 0 (x₀+w 0)
 | k+1,w =>
    if ∀ j:ℕ,j ≤ k->|x₀+w (qv T N j)| < 1 then
     zi T n (qv T N (k+1)) (x₀+w (qv T N (k+1)))
    else vm T x₀ n N k w
lemma z5 {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun t w=>w t) P) {T:RN} (hT:0 < T)
  {x₀:RR} (hx0:x₀ ∈ Ioo (-1:RR) 1) (n:ℕ) :
  ∫ w in {w:Path | ∀ t:RN,t ≤ T->|x₀+w t| ≤ 1},φ n (x₀+w T) ∂P =
   Real.exp (-eig n*(T:RR))*φ n x₀:=by
 let A:Set Path:={w:Path | ∀ t:RN,t ≤ T->|x₀+w t| ≤ 1};have k6:MeasurableSet A:=va T x₀ 1;let tGrid (N:ℕ) (k:ℕ):RN:=qv T N k;let F (t:RN) (x:RR):RR:=zi T n t x;let M (N:ℕ) (k:ℕ) (w:Path):RR:=vm T x₀ n N k w
 have h6:∀ N k w,k ≤ N+1->|M N k w| ≤ 1:=by
  intro N k w hk;induction k with
  | zero =>
    simp only [M,vm,zi,NNReal.coe_zero,sub_zero,abs_mul,wq (y7 _)]
    have h1:Real.exp (-eig n*(T:RR)) ≤ 1 :=
     Real.exp_le_one_iff.mpr (by have:=zj n; have:=y8 T; nlinarith)
    have h2:=qr n (x₀+w 0);nlinarith [y7 (-eig n*(T:RR)),ws (φ n (x₀+w 0))]
  | succ k ih =>
    simp only [M,vm];split_ifs
    · simp only [zi,abs_mul,wq (y7 _)]
      have kz:qv T N (k+1) ≤ T:=by
       dsimp only [qv];rw [mul_div_assoc',div_le_iff₀ (by positivity)]
       have:((k+1:ℕ):RN) ≤ ((N+1:ℕ):RN):=Nat.cast_le.mpr hk
       calc ((k+1:ℕ):RN)*T ≤ ((N+1:ℕ):RN)*T :=
             wu this zero_le
         _ = T*((N+1:ℕ):RN):=mul_comm _ _
      have h1:Real.exp (-eig n*((T:RR) - (qv T N (k+1):RR))) ≤ 1:=by
       refine Real.exp_le_one_iff.mpr ?_
       have:=zj n
       have h8:0 ≤ (T:RR) - (qv T N (k+1):RR):=sub_nonneg.mpr (wl.mpr kz);nlinarith
      have h2:=qr n (x₀+w (qv T N (k+1)))
      nlinarith [y7 (-eig n*((T:RR) - (qv T N (k+1):RR))),
       ws (φ n (x₀+w (qv T N (k+1))))]
    · exact ih (Nat.le_of_succ_le hk)
 have hd:∀ N k,Measurable (M N k):=by
  intro N k;induction k with
  | zero =>
    change Measurable fun w:Path=>Real.exp (-eig n*((T:RR) - (0:RN)))*φ n (x₀+w 0);exact measurable_const.mul ((vs n).measurable.comp (measurable_const.add (qa 0)))
  | succ k ih =>
    have j0:MeasurableSet {w:Path | ∀ j:ℕ,j ≤ k->|x₀+w (qv T N j)| < 1}:=by
     have heq:{w:Path | ∀ j:ℕ,j ≤ k->|x₀+w (qv T N j)| < 1} =
       ⋂ j ∈ wx (k+1),{w:Path | |x₀+w (qv T N j)| < 1}:=by
      ext w; simp
     rw [heq];refine Finset.measurableSet_biInter _ fun j _=>?_
     exact (isOpen_lt (continuous_abs.comp (continuous_const.add (ve (qv T N j))))
      wz).measurableSet
    have j2:Measurable (fun w:Path=>zi T n (qv T N (k+1)) (x₀+w (qv T N (k+1)))) :=
     measurable_const.mul ((vs n).measurable.comp
      (measurable_const.add (qa (qv T N (k+1)))))
    exact j2.ite j0 ih
 have k5:∀ N k,k ≤ N->∫ w,M N (k+1) w ∂P=∫ w,M N k w ∂P:=by
  intro N k hk;let Δt:RN:=T / ((N+1:ℕ):RN);let tk:RN:=qv T N k;let tk1:RN:=qv T N (k+1)
  have kb:tk+Δt=tk1:=by
   dsimp only [tk,tk1,qv,Δt];push_cast; ring
  let hb:Set Path:={w:Path | ∀ j:ℕ,j ≤ k->|x₀+w (qv T N j)| < 1}
  have hg:@MeasurableSet Path (past tk) hb:=by
   let _:MeasurableSpace Path:=past tk
   have heq:hb=⋂ j ∈ wx (k+1),{w:Path | |x₀+w (qv T N j)| < 1}:=by
    ext w; simp [hb]
   rw [heq];refine Finset.measurableSet_biInter _ fun j hj=>?_
   have hjk:j ≤ k:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj);have hle:qv T N j ≤ tk:=wu (Nat.cast_le.mpr hjk) zero_le
   have kd:@Measurable Path RR (past tk) _ (fun w=>w (qv T N j)):=by
    have hm:@Measurable Path RR (past (qv T N j)) _ (fun w=>w (qv T N j)):=by
     unfold past
     have h8:=le_iSup
      (fun u:Set.Iic (qv T N j)=>MeasurableSpace.comap (fun w:Path=>w u.val) (borel RR))
      ⟨qv T N j,Set.mem_Iic.mpr (le_refl _)⟩
     exact fun S hS=>h8 _ ⟨S,hS,rfl⟩
    exact hm.mono (v0 hle) le_rfl
   exact (continuous_abs.measurable.comp (measurable_const.add kd)) measurableSet_Iio
  have ka:∀ w:Path,M N (k+1) w - M N k w =
    hb.indicator (fun _=>(1:RR)) w *
     (F tk1 (x₀+w tk+(w tk1 - w tk)) - F tk (x₀+w tk)):=by
   intro w;by_cases hw:w ∈ hb
   · simp only [Set.indicator_of_mem hw,one_mul]
     have kk:M N (k+1) w=F tk1 (x₀+w tk1):=by
      dsimp only [M,vm,F,tk1]; exact if_pos hw
     have hMk:M N k w=F tk (x₀+w tk):=by
      cases k with
      | zero=>simp [M,vm,F,tk,qv]
      | succ k' =>
        have hw':∀ j:ℕ,j ≤ k'->|x₀+w (qv T N j)| < 1 :=
         fun j hj=>hw j (Nat.le_succ_of_le hj)
        dsimp only [M,vm,F,tk]; exact if_pos hw'
     rw [kk,hMk];have:x₀+w tk+(w tk1 - w tk)=x₀+w tk1:=by ring
     rw [this]
   · simp only [Set.indicator_of_notMem hw,zero_mul]
     have kk:M N (k+1) w=M N k w:=by
      dsimp only [M,vm]; exact if_neg hw
     rw [kk,sub_self]
  have kt:Integrable (M N (k+1)) P :=
   Integrable.of_bound (hd N (k+1)).aestronglyMeasurable 1
    (wa fun w=>by rw [y6]; exact h6 N (k+1) w (by omega))
  have ks:Integrable (M N k) P :=
   Integrable.of_bound (hd N k).aestronglyMeasurable 1
    (wa fun w=>by rw [y6]; exact h6 N k w (by omega))
  suffices h0:∫ w,(M N (k+1) w - M N k w) ∂P=0 by
   rw [integral_sub kt ks] at h0; linarith
  simp_rw [ka];let H:Path->RR × RR:=fun w=>(hb.indicator (fun _=>(1:RR)) w,x₀+w tk);let ΔW:Path->RR:=fun w=>w tk1 - w tk
  have hq:@Measurable Path (RR × RR) (past tk) _ H:=by
   let _:MeasurableSpace Path:=past tk
   have h1:@Measurable Path RR (past tk) _ (hb.indicator (fun _=>(1:RR))) :=
    measurable_const.indicator hg
   have h2:@Measurable Path RR (past tk) _ (fun w=>x₀+w tk):=by
    refine measurable_const.add ?_
    unfold past
    have h8:=le_iSup
     (fun u:Set.Iic tk=>MeasurableSpace.comap (fun w:Path=>w u.val) (borel RR))
     ⟨tk,Set.mem_Iic.mpr (le_refl _)⟩
    exact fun S hS=>h8 _ ⟨S,hS,rfl⟩
   exact h1.prodMk h2
  have h9:Measurable H:=hq.mono (qt tk) le_rfl;have hΔW_meas:Measurable ΔW:=(qa tk1).sub (qa tk)
  have kh:IndepFun H ΔW P:=by
   have hp:=hB.toIsPreBrownianReal.indepFun_shift tk;rw [IndepFun_iff_Indep] at hp ⊢
   have h1:Indep (MeasurableSpace.comap H inferInstance)
     (MeasurableSpace.comap (fun w:Path=>fun u:RN=>w (tk+u) - w tk) inferInstance) P:=by
    refine indep_of_indep_of_le_left hp.symm ?_
    rw [← vi tk];exact hq.comap_le
   refine indep_of_indep_of_le_right h1 ?_
   have hΔW_eq:ΔW=(fun f:RN->RR=>f Δt) ∘ (fun w:Path=>fun u:RN=>w (tk+u) - w tk):=by
    ext w; simp [ΔW,kb]
   rw [hΔW_eq,← MeasurableSpace.comap_comp];exact MeasurableSpace.comap_mono (measurable_pi_apply Δt).comap_le
  have hΔW_law:P.map ΔW=gaussianReal 0 Δt:=by
   have hl:=hB.toIsPreBrownianReal.hasLaw_sub tk1 tk
   have hnd:nndist (tk1:RR) (tk:RR)=Δt:=by
    ext
    simp only [coe_nndist,wo]
    have h8:(tk1:RR) - (tk:RR)=(Δt:RR):=by
     have:=congrArg (fun x:RN=>(x:RR)) kb
     push_cast at this; linarith
    rw [h8,wp (y8 Δt)]
   have hm:P.map ΔW=gaussianReal 0 (nndist (tk1:RR) (tk:RR)):=hl.map_eq;exact hm.trans (congrArg (gaussianReal 0) hnd)
  have kq:P.map (fun w=>(H w,ΔW w))=(P.map H).prod (gaussianReal 0 Δt):=by
   rw [← hΔW_law];exact (indepFun_iff_map_prod_eq_prod_map_map h9.aemeasurable hΔW_meas.aemeasurable).mp kh
  let G:(RR × RR) × RR->RR:=fun p=>p.1.1*(F tk1 (p.1.2+p.2) - F tk p.1.2);have he:Continuous G:=by unfold G F zi φ; fun_prop
  have kl:Integrable G ((P.map H).prod (gaussianReal 0 Δt)):=by
   rw [← kq]
   have kx:∀ w:Path,|G (H w,ΔW w)| ≤ 2:=by
    intro w;have kv:G (H w,ΔW w)=M N (k+1) w - M N k w:=(ka w).symm;rw [kv];have h1:=h6 N (k+1) w (by omega)
    have h2:=h6 N k w (by omega)
    linarith [abs_sub (M N (k+1) w) (M N k w)]
   have ke:Integrable (fun w=>G (H w,ΔW w)) P :=
    Integrable.of_bound (he.measurable.comp (h9.prodMk hΔW_meas)).aestronglyMeasurable 2
     (wa fun w=>by rw [y6]; exact kx w)
   exact (integrable_map_measure he.aestronglyMeasurable
    (h9.prodMk hΔW_meas).aemeasurable).mpr ke
  have h1:∫ w,G (H w,ΔW w) ∂P=∫ p,G p ∂((P.map H).prod (gaussianReal 0 Δt)):=by
   rw [← kq];exact (integral_map (h9.prodMk hΔW_meas).aemeasurable he.aestronglyMeasurable).symm
  change ∫ w,G (H w,ΔW w) ∂P=0;rw [h1,integral_prod _ kl];refine integral_eq_zero_of_ae (wa fun q=>?_);dsimp only [G];rw [integral_const_mul]
  have kg:∫ y:RR,(F tk1 (q.2+y) - F tk q.2) ∂(gaussianReal 0 Δt)=0:=by
   have kf:Integrable (fun y:RR=>F tk1 (q.2+y)) (gaussianReal 0 Δt) :=
    Integrable.of_bound (by unfold F zi φ; fun_prop:Continuous _).aestronglyMeasurable
     (Real.exp (-eig n*((T:RR) - (tk1:RR))))
     (wa fun y=>by
      rw [y6]; dsimp only [F,zi]; rw [abs_mul,wq (y7 _)];nlinarith [qr n (q.2+y),y7 (-eig n*((T:RR) - (tk1:RR)))])
   rw [integral_sub kf (integrable_const _)];dsimp only [F,zi];rw [integral_const_mul,integral_const,z7];simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
   have j4:Real.exp (-eig n*((T:RR) - (tk1:RR)))*Real.exp (-eig n*(Δt:RR)) =
     Real.exp (-eig n*((T:RR) - (tk:RR))):=by
    rw [← Real.exp_add]; congr 1
    have h8:(tk1:RR)=(tk:RR)+(Δt:RR):=by
     have:=congrArg (fun x:RN=>(x:RR)) kb; push_cast at this; linarith
    rw [h8]; ring
   rw [← mul_assoc,j4,sub_self]
  rw [kg,mul_zero]; rfl
 have kw:∀ N:ℕ,∫ w,M N (N+1) w ∂P=Real.exp (-eig n*(T:RR))*φ n x₀:=by
  intro N
  have kh:∀ k:ℕ,k ≤ N+1->∫ w,M N k w ∂P=∫ w,M N 0 w ∂P:=by
   intro k hk;induction k with
   | zero=>rfl
   | succ k ih=>rw [k5 N k (Nat.le_of_succ_le_succ hk),ih (Nat.le_of_succ_le hk)]
  rw [kh (N+1) (le_refl _)]
  have ky:(fun w=>M N 0 w) =ᵐ[P] fun _=>Real.exp (-eig n*(T:RR))*φ n x₀:=by
   filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w hw0
   simp [M,vm,zi,hw0]
  rw [integral_congr_ae ky,integral_const];simp [Measure.real]
 have kn:Tendsto (fun N:ℕ=>∫ w,M N (N+1) w ∂P) atTop
   (𝓝 (∫ w,A.indicator (fun w=>φ n (x₀+w T)) w ∂P)):=by
  refine tendsto_integral_of_dominated_convergence (fun _=>(1:RR))
   (fun N=>(hd N (N+1)).aestronglyMeasurable) (integrable_const 1)
   (fun N=>wa fun w=>by rw [y6]; exact h6 N (N+1) w (le_refl _)) ?_
  have hz:=q5 hB hT hx0
  have ho:∀ᵐ w ∂P,
    w ∉ (A \ {w:Path | ∀ t:RN,t ≤ T->|x₀+w t| < 1}) :=
   compl_mem_ae_iff.mpr hz
  filter_upwards [ho,hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w hw_nobd hw0
  have ht:∀ N:ℕ,tGrid N (N+1)=T:=by
   intro N; dsimp only [tGrid,qv];exact mul_div_cancel₀ T (by positivity)
  by_cases hwA:w ∈ A
  ·
   have k1:∀ t:RN,t ≤ T->|x₀+w t| < 1:=by
    by_contra kc; exact hw_nobd ⟨hwA,kc⟩
   rw [Set.indicator_of_mem hwA]
   have hev:∀ N:ℕ,M N (N+1) w=φ n (x₀+w T):=by
    intro N;dsimp only [M,vm]
    have kj:∀ j:ℕ,j ≤ N->|x₀+w (qv T N j)| < 1:=by
     intro j hj;refine k1 (qv T N j) ?_
     dsimp only [qv];rw [mul_div_assoc',div_le_iff₀ (by positivity)]
     have:(j:RN) ≤ ((N+1:ℕ):RN):=Nat.cast_le.mpr (by omega)
     calc (j:RN)*T ≤ ((N+1:ℕ):RN)*T:=wu this zero_le
       _ = T*((N+1:ℕ):RN):=mul_comm _ _
    rw [if_pos kj];have k0:qv T N (N+1)=T:=ht N;rw [k0];simp [zi]
   simp_rw [hev];exact tendsto_const_nhds
  ·
   rw [Set.indicator_of_notMem hwA];simp only [A,mem_ofPred_eq,not_forall,not_le] at hwA;obtain ⟨t0,ht0T,ht₀_gt⟩:=hwA;rw [Metric.tendsto_atTop];intro ε hε
   have huc:UniformContinuousOn (fun t:RN=>x₀+w t) (Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (continuous_const.add w.continuous).continuousOn
   rw [Metric.uniformContinuousOn_iff] at huc;let η1:RR:=min ((|x₀+w t0| - 1) / 2) (ε / (ω n+1));have hη₁_pos:0 < η1:=lt_min (by linarith) (div_pos hε (by have:=q7 n; linarith))
   obtain ⟨δ1,hδ₁_pos,hδ1⟩:=huc η1 hη₁_pos;obtain ⟨N0,hN0⟩:=exists_nat_gt ((T:RR) / δ1);refine ⟨N0,fun N hN=>?_⟩
   have hf:((T / ((N+1:ℕ):RN):RN):RR) < δ1:=by
    have j1:(0:RR) < ((N+1:ℕ):RR):=by positivity
    have hgt:(T:RR) / δ1 < ((N+1:ℕ):RR):=by
     have:(N0:RR) ≤ (N:RR):=Nat.cast_le.mpr hN
     push_cast; linarith
    have h1:(T:RR) < ((N+1:ℕ):RR)*δ1:=(div_lt_iff₀ hδ₁_pos).mp hgt;change (T:RR) / ((N+1:ℕ):RR) < δ1;exact (div_lt_iff₀ j1).mpr (by linarith)
   have h7:∃ j:ℕ,j ≤ N+1/\1 ≤ |x₀+w (tGrid N j)|:=by
    let j:=min (N+1) (Nat.floor ((t0:RR) / ((T:RR) / ((N+1:ℕ):RR))));have k8:j ≤ N+1:=min_le_left _ _
    have h5:0 < (T:RR) / ((N+1:ℕ):RR):=by
     have:=wn.mpr hT; positivity
    have ku:dist (tGrid N j) t0 < δ1:=by
     rw [NNReal.dist_eq]
     have htj:(tGrid N j:RR)=(j:RR)*((T:RR) / ((N+1:ℕ):RR)):=by
      dsimp only [tGrid,qv];simp only [NNReal.coe_mul,NNReal.coe_div,NNReal.coe_natCast]
     rw [htj];by_cases hfl:Nat.floor ((t0:RR) / ((T:RR) / ((N+1:ℕ):RR))) ≤ N+1
     · have k9:j=Nat.floor ((t0:RR) / ((T:RR) / ((N+1:ℕ):RR))):=min_eq_right hfl
       rw [k9];have h1:=Nat.floor_le (div_nonneg (y8 t0) (ww h5));have h2:=Nat.lt_floor_add_one ((t0:RR) / ((T:RR) / ((N+1:ℕ):RR)))
       have hlo:(Nat.floor ((t0:RR) / ((T:RR) / ((N+1:ℕ):RR))):RR) *
         ((T:RR) / ((N+1:ℕ):RR)) ≤ (t0:RR):=(le_div_iff₀ h5).mp h1
       have hhi:(t0:RR) < ((Nat.floor ((t0:RR) / ((T:RR) / ((N+1:ℕ):RR))):RR)+1) *
         ((T:RR) / ((N+1:ℕ):RR)):=(div_lt_iff₀ h5).mp h2
       rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
       have hv:(T:RR) / ((N+1:ℕ):RR)=((T / ((N+1:ℕ):RN):RN):RR):=by
        push_cast; rfl
       linarith [hf,hv]
     · push Not at hfl
       have k9:j=N+1:=min_eq_left (ww hfl);have htN:(tGrid N (N+1):RR)=(T:RR):=congrArg NNReal.toReal (ht N)
       have h1:((N+1:ℕ):RR) < (t0:RR) / ((T:RR) / ((N+1:ℕ):RR)):=by
        have hge:(N+1:ℕ) < Nat.floor ((t0:RR) / ((T:RR) / ((N+1:ℕ):RR))):=hfl;have hle:=Nat.floor_le (div_nonneg (y8 t0) (ww h5))
        have hcast:((N+1:ℕ):RR) < (Nat.floor ((t0:RR) / ((T:RR) / ((N+1:ℕ):RR))):RR) :=
         Nat.cast_lt.mpr hge
        linarith
       have hgtT:(T:RR) < (t0:RR):=by
        have hmul:=(lt_div_iff₀ h5).mp h1
        have:((N+1:ℕ):RR)*((T:RR) / ((N+1:ℕ):RR))=(T:RR) :=
         mul_div_cancel₀ (T:RR) (by positivity)
        linarith
       linarith [wl.mpr ht0T]
    have hu:tGrid N j ≤ T:=by
     dsimp only [tGrid,qv];rw [mul_div_assoc',div_le_iff₀ (by positivity)]
     calc (j:RN)*T ≤ ((N+1:ℕ):RN)*T :=
           wu (Nat.cast_le.mpr k8) zero_le
       _ = T*((N+1:ℕ):RN):=mul_comm _ _
    have k3:=hδ1 (tGrid N j) ⟨zero_le,hu⟩ t0 ⟨zero_le,ht0T⟩ ku;rw [wo] at k3;have hη_le:η1 ≤ (|x₀+w t0| - 1) / 2:=min_le_left _ _
    have km:|x₀+w t0| - |x₀+w (tGrid N j)| ≤ |(x₀+w t0) - (x₀+w (tGrid N j))| :=
     abs_sub_abs_le_abs_sub _ _
    rw [abs_sub_comm] at km;exact ⟨j,k8,by linarith⟩
   let j₀:=Nat.find h7;have h4:j₀ ≤ N+1/\1 ≤ |x₀+w (tGrid N j₀)|:=Nat.find_spec h7
   have hc:0 < j₀:=by
    by_contra h0
    have hj0:j₀=0:=Nat.eq_zero_of_not_pos h0;have hge:=h4.2;rw [hj0] at hge;simp only [tGrid,qv,Nat.cast_zero,zero_mul,hw0,add_zero] at hge;have:|x₀| < 1:=abs_lt.mpr hx0
    linarith
   have k4:∀ k:ℕ,j₀ ≤ k->M N k w=F (tGrid N j₀) (x₀+w (tGrid N j₀)):=by
    intro k hk;induction k with
    | zero=>omega
    | succ k ih =>
      by_cases hkj:k+1=j₀
      · rw [hkj]
        have kp:∀ i:ℕ,i ≤ j₀ - 1->|x₀+w (qv T N i)| < 1:=by
         intro i hi;have hx:=Nat.find_min h7 (show i < j₀ by omega)
         push Not at hx
         exact hx (by omega)
        have h8:j₀=(j₀ - 1)+1:=(Nat.sub_add_cancel hc).symm;conv_lhs=>rw [h8]
        dsimp only [M,vm];rw [if_pos kp,← h8]
      · have hle:j₀ ≤ k:=by omega
        have kc:¬ (∀ i:ℕ,i ≤ k->|x₀+w (qv T N i)| < 1):=by
         intro h; exact not_lt_of_ge h4.2 (h j₀ hle)
        dsimp only [M,vm];rw [if_neg kc];exact ih hle
   rw [wo,sub_zero,k4 (N+1) h4.1]
   have ko:|x₀+w (tGrid N (j₀ - 1))| < 1:=by
    have hx:=Nat.find_min h7 (show j₀ - 1 < j₀ by omega)
    push Not at hx
    exact hx (by omega)
   have hn:dist (tGrid N j₀) (tGrid N (j₀ - 1)) < δ1:=by
    rw [NNReal.dist_eq]
    have h1:(tGrid N j₀:RR) - (tGrid N (j₀ - 1):RR)=((T / ((N+1:ℕ):RN):RN):RR):=by
     dsimp only [tGrid,qv];simp only [NNReal.coe_mul,NNReal.coe_div,NNReal.coe_natCast]
     have j3:((j₀ - 1:ℕ):RR)+1=(j₀:RR):=by
      have:j₀ - 1+1=j₀:=Nat.sub_add_cancel hc
      exact_mod_cast this
     rw [← j3]; ring
    rw [h1,wp (y8 _)];exact hf
   have ha:tGrid N j₀ ≤ T:=by
    dsimp only [tGrid,qv];rw [mul_div_assoc',div_le_iff₀ (by positivity)]
    calc (j₀:RN)*T ≤ ((N+1:ℕ):RN)*T :=
          wu (Nat.cast_le.mpr h4.1) zero_le
      _ = T*((N+1:ℕ):RN):=mul_comm _ _
   have hs:tGrid N (j₀ - 1) ≤ T :=
    le_trans (wu (Nat.cast_le.mpr (Nat.sub_le j₀ 1)) zero_le) ha
   have hr:=hδ1 (tGrid N j₀) ⟨zero_le,ha⟩ (tGrid N (j₀ - 1)) ⟨zero_le,hs⟩ hn;rw [wo] at hr
   have hh:|x₀+w (tGrid N j₀)| - 1 < η1:=by
    have km:|x₀+w (tGrid N j₀)| - |x₀+w (tGrid N (j₀ - 1))| ≤
      |(x₀+w (tGrid N j₀)) - (x₀+w (tGrid N (j₀ - 1)))|:=abs_sub_abs_le_abs_sub _ _
    linarith
   let y:RR:=x₀+w (tGrid N j₀);have k7:1 ≤ |y|:=h4.2
   have hφ_lip:|φ n y| ≤ ω n*(|y| - 1):=by
    have kr:∀ a b:RR,|φ n a - φ n b| ≤ ω n*|a - b|:=by
     intro a b;unfold φ;have:=Real.abs_sin_sub_sin_le (ω n*(a+1)) (ω n*(b+1))
     have heq:ω n*(a+1) - ω n*(b+1)=ω n*(a - b):=by ring
     rw [heq,abs_mul,wq (q7 n)] at this;exact this
    rcases le_total 0 y with hy | hy
    · have h1:|y|=y:=wp hy
      rw [h1] at k7;have h2:=kr y 1;have h3:|y - 1|=y - 1:=wp (by linarith)
      rw [y1 n,sub_zero,h3] at h2;rwa [h1]
    · have h1:|y|=-y:=abs_of_nonpos hy
      rw [h1] at k7;have h2:=kr y (-1)
      have h3:|y - (-1)|=-y - 1:=by
       rw [show y - (-1)=-(-y - 1) by ring,abs_neg,wp (by linarith)]
      rw [x4 n,sub_zero,h3] at h2;rwa [h1]
   dsimp only [F,zi];rw [abs_mul,wq (y7 _)]
   have k2:Real.exp (-eig n*((T:RR) - (tGrid N j₀:RR))) ≤ 1:=by
    refine Real.exp_le_one_iff.mpr ?_
    have:=zj n
    have h8:0 ≤ (T:RR) - (tGrid N j₀:RR):=sub_nonneg.mpr (wl.mpr ha);nlinarith
   have hη_le2:η1 ≤ ε / (ω n+1):=min_le_right _ _
   calc Real.exp (-eig n*((T:RR) - (tGrid N j₀:RR)))*|φ n y|
       ≤ 1*|φ n y|:=wu k2 (ws _)
     _ = |φ n y|:=one_mul _
     _ ≤ ω n*(|y| - 1):=hφ_lip
     _ < ω n*η1:=mul_lt_mul_of_pos_left hh (q7 n)
     _ ≤ (ω n+1)*(ε / (ω n+1)):=by
         have h1:ω n*η1 ≤ ω n*(ε / (ω n+1)) :=
           wt hη_le2 (ww (q7 n))
         have h2:0 ≤ ε / (ω n+1):=div_nonneg (ww hε) (by have:=q7 n; linarith)
         nlinarith
     _ = ε:=mul_div_cancel₀ ε (by have:=q7 n; linarith)
 have ki:Tendsto (fun N:ℕ=>∫ w,M N (N+1) w ∂P) atTop
   (𝓝 (Real.exp (-eig n*(T:RR))*φ n x₀)):=by
  simp_rw [kw]; exact tendsto_const_nhds
 have heq:=tendsto_nhds_unique kn ki;rwa [integral_indicator k6] at heq
lemma vz {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun t w=>w t) P) {T:RN} (hT:0 < T)
  {x₀:RR} (hx0:x₀ ∈ Ioo (-1:RR) 1)
  {g:RR->RR} (hb:Measurable g) (h3:ContinuousOn g (Icc (-1:RR) 1))
  (hf:g (-1)=0) (he:g 1=0) :
  ∫ w in {w:Path | ∀ t:RN,t ≤ T->|x₀+w t| ≤ 1},g (x₀+w T) ∂P =
   ∫ y in (-1:RR)..1,qi (T:RR) x₀ y*g y:=by
 let A:Set Path:={w:Path | ∀ t:RN,t ≤ T->|x₀+w t| ≤ 1};have h5:MeasurableSet A:=va T x₀ 1;have h0:(0:RR) < (T:RR):=wn.mpr hT
 have hi:∃ Mp:RR,0 ≤ Mp/\∀ y ∈ Icc (-1:RR) 1,|qi (T:RR) x₀ y| ≤ Mp:=by
  obtain ⟨Mp,hMp⟩:=(isCompact_Icc.image (continuous_abs.comp (qg h0 x₀))).bddAbove;exact ⟨max Mp 0,le_max_right _ _,fun y hy=>le_trans (hMp ⟨y,hy,rfl⟩) (le_max_left _ _)⟩
 obtain ⟨Mp,hMp_nn,hMp⟩:=hi
 have hj:∃ Mg:RR,0 ≤ Mg/\∀ y ∈ Icc (-1:RR) 1,|g y| ≤ Mg:=by
  obtain ⟨Mg,hMg⟩:=(isCompact_Icc.image_of_continuousOn (continuous_abs.comp_continuousOn h3)).bddAbove;exact ⟨max Mg 0,le_max_right _ _,fun y hy=>le_trans (hMg ⟨y,hy,rfl⟩) (le_max_left _ _)⟩
 obtain ⟨Mg,hMg_nn,hMg⟩:=hj
 have h6:IntegrableOn (fun w:Path=>g (x₀+w T)) A P:=by
  have:IsFiniteMeasure (P.restrict A):=inferInstance
  refine Integrable.of_bound (hb.comp (measurable_const.add (qa T))).aestronglyMeasurable Mg ?_
  filter_upwards [ae_restrict_mem h5] with w hw
  rw [y6];exact hMg _ (abs_le.mp (hw T (le_refl T)))
 have h8:IntervalIntegrable (fun y=>qi (T:RR) x₀ y*g y) volume (-1) 1 :=
  ((qg h0 x₀).continuousOn.mul h3).intervalIntegrable_of_Icc (by norm_num)
 suffices h:∀ ε:RR,0 < ε ->
   |(∫ w in A,g (x₀+w T) ∂P) - ∫ y in (-1:RR)..1,qi (T:RR) x₀ y*g y| < ε by
  by_contra hne
  have hh:0 < |(∫ w in A,g (x₀+w T) ∂P) - ∫ y in (-1:RR)..1,qi (T:RR) x₀ y*g y| :=
   abs_pos.mpr (sub_ne_zero.mpr hne)
  exact lt_irrefl _ (h _ hh)
 intro ε hε;let δ:RR:=ε / (1+2*Mp+1);have hδ_pos:0 < δ:=by positivity
 obtain ⟨K,c,hc⟩:=xy h3 hf he hδ_pos;let S:RR->RR:=fun y=>∑ n:Fin K,c n*φ n.val y
 have h4:Continuous S :=
  continuous_finsetSum _ fun n _=>continuous_const.mul (vs n.val)
 have hg:∫ w in A,S (x₀+w T) ∂P=∫ y in (-1:RR)..1,qi (T:RR) x₀ y*S y:=by
  have h1:∫ w in A,S (x₀+w T) ∂P =
    ∑ n:Fin K,c n*∫ w in A,φ n.val (x₀+w T) ∂P:=by
   dsimp only [S];rw [integral_finsetSum]
   · refine Finset.sum_congr rfl fun n _=>integral_const_mul _ _
   · intro n _
     have:IsFiniteMeasure (P.restrict A):=inferInstance
     refine Integrable.of_bound (by unfold φ; fun_prop:Continuous (fun w:Path=>c n*φ n.val (x₀+w T))).aestronglyMeasurable
      |c n| (wa fun w=>by
       rw [y6,abs_mul];nlinarith [qr n.val (x₀+w T),ws (c n)])
  have h2:∫ y in (-1:RR)..1,qi (T:RR) x₀ y*S y =
    ∑ n:Fin K,c n*∫ y in (-1:RR)..1,qi (T:RR) x₀ y*φ n.val y:=by
   have heq:(fun y=>qi (T:RR) x₀ y*S y) =
     fun y=>∑ n:Fin K,c n*(qi (T:RR) x₀ y*φ n.val y):=by
    ext y; dsimp only [S]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _=>by ring
   rw [heq,intervalIntegral.integral_finsetSum]
   · refine Finset.sum_congr rfl fun n _=>intervalIntegral.integral_const_mul _ _
   · intro n _
     exact (continuous_const.mul ((qg h0 x₀).mul (vs n.val))).intervalIntegrable _ _
  rw [h1,h2];refine Finset.sum_congr rfl fun n _=>?_
  rw [z5 hB hT hx0 n.val,xf h0 x₀ n.val]
 have h7:IntegrableOn (fun w:Path=>S (x₀+w T)) A P:=by
  have:IsFiniteMeasure (P.restrict A):=inferInstance
  obtain ⟨Ms,hMs⟩:=(isCompact_Icc.image (continuous_abs.comp h4)).bddAbove
  refine Integrable.of_bound (h4.measurable.comp (measurable_const.add (qa T))).aestronglyMeasurable
   (max Ms 0) ?_
  filter_upwards [ae_restrict_mem h5] with w hw
  rw [y6];exact le_trans (hMs ⟨x₀+w T,abs_le.mp (hw T (le_refl T)),rfl⟩) (le_max_left _ _)
 have h1:|(∫ w in A,g (x₀+w T) ∂P) - ∫ w in A,S (x₀+w T) ∂P| ≤ δ:=by
  rw [← integral_sub h6 h7]
  calc |∫ w in A,(g (x₀+w T) - S (x₀+w T)) ∂P|
      ≤ ∫ w in A,|g (x₀+w T) - S (x₀+w T)| ∂P:=by
        simpa [y6] using norm_integral_le_integral_norm
          (f:=fun w:Path=>g (x₀+w T) - S (x₀+w T))
    _ ≤ ∫ _w in A,δ ∂P:=by
        refine setIntegral_mono_ae_restrict (h6.sub h7).norm
          (integrableOn_const (hs:=measure_ne_top P _)) ?_
        filter_upwards [ae_restrict_mem h5] with w hw
        exact ww (hc (x₀+w T) (abs_le.mp (hw T (le_refl T))))
    _ = P.real A*δ:=by rw [setIntegral_const,smul_eq_mul]
    _ ≤ 1*δ:=wu (by
        have:P A ≤ P Set.univ:=measure_mono (subset_univ A)
        rw [measure_univ] at this;exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)) (ww hδ_pos)
    _ = δ:=one_mul δ
 have h2:|(∫ y in (-1:RR)..1,qi (T:RR) x₀ y*g y) -
   ∫ y in (-1:RR)..1,qi (T:RR) x₀ y*S y| ≤ 2*Mp*δ:=by
  have h9:IntervalIntegrable (fun y=>qi (T:RR) x₀ y*S y) volume (-1) 1 :=
   ((qg h0 x₀).mul h4).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub h8 h9,
   wb (by norm_num:(-1:RR) ≤ 1)]
  have ha:IntegrableOn (fun y=>qi (T:RR) x₀ y*g y - qi (T:RR) x₀ y*S y)
    (Ioc (-1:RR) 1) volume :=
   (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp (h8.sub h9)
  calc |∫ y in Ioc (-1:RR) 1,(qi (T:RR) x₀ y*g y - qi (T:RR) x₀ y*S y)|
      ≤ ∫ y in Ioc (-1:RR) 1,|qi (T:RR) x₀ y*g y - qi (T:RR) x₀ y*S y|:=by
        simpa [y6] using norm_integral_le_integral_norm
          (f:=fun y:RR=>qi (T:RR) x₀ y*g y - qi (T:RR) x₀ y*S y)
    _ ≤ ∫ _y in Ioc (-1:RR) 1,Mp*δ:=by
        refine setIntegral_mono_on ha.norm (integrableOn_const (hs:=w2.ne))
          wc fun y hy=>?_
        have hd:y ∈ Icc (-1:RR) 1:=⟨ww hy.1,hy.2⟩
        have heq:qi (T:RR) x₀ y*g y - qi (T:RR) x₀ y*S y =
            qi (T:RR) x₀ y*(g y - S y):=by ring
        rw [heq,abs_mul];exact mul_le_mul (hMp y hd) (ww (hc y hd)) (ws _) hMp_nn
    _ = 2*Mp*δ:=by
        rw [setIntegral_const,Measure.real,Real.volume_Ioc,show (1:RR) - (-1)=2 by norm_num,
          wi (by norm_num),smul_eq_mul]; ring
 calc |(∫ w in A,g (x₀+w T) ∂P) - ∫ y in (-1:RR)..1,qi (T:RR) x₀ y*g y|
     ≤ |(∫ w in A,g (x₀+w T) ∂P) - ∫ w in A,S (x₀+w T) ∂P| +
       |(∫ y in (-1:RR)..1,qi (T:RR) x₀ y*S y) -
         ∫ y in (-1:RR)..1,qi (T:RR) x₀ y*g y|:=by
       rw [← hg]; exact abs_sub_le _ _ _
   _ ≤ δ+2*Mp*δ:=by
       have hcomm:|(∫ y in (-1:RR)..1,qi (T:RR) x₀ y*S y) -
           ∫ y in (-1:RR)..1,qi (T:RR) x₀ y*g y| =
           |(∫ y in (-1:RR)..1,qi (T:RR) x₀ y*g y) -
           ∫ y in (-1:RR)..1,qi (T:RR) x₀ y*S y|:=abs_sub_comm _ _
       linarith
   _ < (1+2*Mp+1)*δ:=by nlinarith [hδ_pos]
   _ = ε:=mul_div_cancel₀ ε (by positivity)
lemma q8 {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun t w=>w t) P) {T:RN} (hT:0 < T)
  {x₀:RR} (hx0:x₀ ∈ Ioo (-1:RR) 1) {y:RR} (hy:y ∈ Icc (-1:RR) 1) :
  0 ≤ qi (T:RR) x₀ y:=by
 have h9:(0:RR) < (T:RR):=wn.mpr hT;by_contra hneg
 push Not at hneg
 have h6:Continuous (fun z:RR=>qi (T:RR) x₀ z):=qg h9 x₀
 have h2:y ∈ Ioo (-1:RR) 1:=by
  refine ⟨lt_of_le_of_ne hy.1 ?_,lt_of_le_of_ne hy.2 ?_⟩
  · rintro rfl; rw [zv] at hneg; linarith
  · rintro rfl; rw [xp] at hneg; linarith
 have hev:∀ᶠ z in 𝓝 y,qi (T:RR) x₀ z < 0:=h6.continuousAt.eventually (Iio_mem_nhds hneg);obtain ⟨r0,hr₀_pos,hr0⟩:=Metric.eventually_nhds_iff.mp hev;let r:RR:=min (r0 / 2) (min ((y+1) / 2) ((1 - y) / 2));have h4:0 < r:=lt_min (by positivity) (lt_min (by linarith [h2.1]) (by linarith [h2.2]))
 let g:RR->RR:=fun z=>max 0 (r - |z - y|);have h3:Continuous g:=by unfold g; fun_prop
 have h5:∀ z:RR,0 ≤ g z:=fun z=>le_max_left _ _
 have h8:g (-1)=0:=by
  dsimp only [g];have hle:r ≤ (y+1) / 2:=le_trans (min_le_right _ _) (min_le_left _ _);have h1:|-1 - y|=y+1:=by rw [show -1 - y=-(y+1) by ring,abs_neg,wq (by linarith [h2.1])]
  exact max_eq_left (by linarith)
 have h7:g 1=0:=by
  dsimp only [g];have hle:r ≤ (1 - y) / 2:=le_trans (min_le_right _ _) (min_le_right _ _);have h1:|1 - y|=1 - y:=wq (by linarith [h2.2])
  exact max_eq_left (by linarith)
 have heq:=vz hB hT hx0 h3.measurable h3.continuousOn h8 h7
 have hd:0 ≤ ∫ w in {w:Path | ∀ t:RN,t ≤ T->|x₀+w t| ≤ 1},g (x₀+w T) ∂P :=
  integral_nonneg fun w=>h5 _
 have ha:∫ z in (-1:RR)..1,qi (T:RR) x₀ z*g z < 0:=by
  rw [wb (by norm_num:(-1:RR) ≤ 1)]
  have hnp:∀ z:RR,qi (T:RR) x₀ z*g z ≤ 0:=by
   intro z;by_cases hz:|z - y| < r
   · have hp:qi (T:RR) x₀ z < 0:=hr0 (by
      rw [wo]; exact lt_of_lt_of_le hz (le_trans (min_le_left _ _) (by linarith)))
     exact mul_nonpos_of_nonpos_of_nonneg (ww hp) (h5 z)
   · push Not at hz
     have hg0:g z=0:=max_eq_left (by linarith)
     rw [hg0,mul_zero]
  have h0:Continuous (fun z:RR=>qi (T:RR) x₀ z*g z) :=
   h6.mul h3
  have hg:qi (T:RR) x₀ y*g y < 0:=by
   have hgy:g y=r:=by simp [g,ww h4]
   rw [hgy]; exact mul_neg_of_neg_of_pos hneg h4
  obtain ⟨δ,hδ_pos,hδ⟩:=Metric.eventually_nhds_iff.mp
   (h0.continuousAt.eventually (Iio_mem_nhds (show qi (T:RR) x₀ y*g y < (qi (T:RR) x₀ y*g y) / 2 by linarith)))
  let s:RR:=min (δ / 2) (r / 2);have hf:0 < s:=lt_min (by positivity) (by positivity)
  have he:Ioc (y - s) (y+s) ⊆ Ioc (-1:RR) 1:=by
   intro z hz;have hr1:r ≤ (y+1) / 2:=le_trans (min_le_right _ _) (min_le_left _ _);have hr2:r ≤ (1 - y) / 2:=le_trans (min_le_right _ _) (min_le_right _ _);have hs2:s ≤ r / 2:=min_le_right _ _;exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hle1:∫ z in Ioc (-1:RR) 1,qi (T:RR) x₀ z*g z ≤
    ∫ z in Ioc (y - s) (y+s),qi (T:RR) x₀ z*g z:=by
   have h1:∫ z in Ioc (y - s) (y+s),-(qi (T:RR) x₀ z*g z) ≤
     ∫ z in Ioc (-1:RR) 1,-(qi (T:RR) x₀ z*g z) :=
    setIntegral_mono_set (h0.neg.integrableOn_Ioc)
     (wa fun z=>neg_nonneg.mpr (hnp z))
     (wa he)
   rw [integral_neg,integral_neg] at h1; linarith
  have hle2:∫ z in Ioc (y - s) (y+s),qi (T:RR) x₀ z*g z ≤
    (2*s)*((qi (T:RR) x₀ y*g y) / 2):=by
   calc ∫ z in Ioc (y - s) (y+s),qi (T:RR) x₀ z*g z
       ≤ ∫ _z in Ioc (y - s) (y+s),(qi (T:RR) x₀ y*g y) / 2:=by
         refine setIntegral_mono_on h0.integrableOn_Ioc
           (integrableOn_const (hs:=w2.ne)) wc fun z hz=>?_
         have hc:dist z y < δ:=by
           rw [wo,abs_lt];have hs1:s ≤ δ / 2:=min_le_left _ _;exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
         exact ww (hδ hc)
     _ = (2*s)*((qi (T:RR) x₀ y*g y) / 2):=by
         rw [setIntegral_const,Measure.real,Real.volume_Ioc,
           show y+s - (y - s)=2*s by ring,
           wi (by linarith),smul_eq_mul]
  have hb:(2*s)*((qi (T:RR) x₀ y*g y) / 2) < 0:=by nlinarith
  linarith
 linarith
lemma z4 {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun t w=>w t) P) {T:RN} (hT:0 < T)
  {x₀:RR} (hx0:x₀ ∈ Ioo (-1:RR) 1) :
  (P.restrict {w:Path | ∀ t:RN,t ≤ T->|x₀+w t| ≤ 1}).map (fun w:Path=>x₀+w T) =
   (volume.restrict (Icc (-1:RR) 1)).withDensity (fun y=>ofReal (qi (T:RR) x₀ y)):=by
 let A:Set Path:={w:Path | ∀ t:RN,t ≤ T->|x₀+w t| ≤ 1};have hv:MeasurableSet A:=va T x₀ 1;have h6:(0:RR) < (T:RR):=wn.mpr hT;let μ1:Measure RR:=(P.restrict A).map (fun w:Path=>x₀+w T)
 let μ2:Measure RR:=(volume.restrict (Icc (-1:RR) 1)).withDensity
  (fun y=>ofReal (qi (T:RR) x₀ y))
 have h4:Measurable (fun w:Path=>x₀+w T):=measurable_const.add (qa T)
 have hμ₁_fin:IsFiniteMeasure μ1:=by
  constructor
  rw [Measure.map_apply h4 MeasurableSet.univ,Set.preimage_univ,
   Measure.restrict_apply MeasurableSet.univ]
  exact lt_of_le_of_lt (measure_mono (subset_univ _)) (measure_lt_top P _)
 have hμ₂_fin:IsFiniteMeasure μ2:=by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  have hj:IntegrableOn (fun y=>qi (T:RR) x₀ y) (Icc (-1:RR) 1) volume :=
   (qg h6 x₀).continuousOn.integrableOn_Icc
  have hnn:0 ≤ᵐ[volume.restrict (Icc (-1:RR) 1)] fun y=>qi (T:RR) x₀ y:=by
   filter_upwards [ae_restrict_mem wd] with y hy
   exact q8 hB hT hx0 hy
  exact (hasFiniteIntegral_iff_ofReal hnn).mp hj.2
 have hμ₁_compl:μ1 (Ioo (-1:RR) 1)ᶜ=0:=by
  rw [Measure.map_apply h4 measurableSet_Ioo.compl,
   Measure.restrict_apply (h4 measurableSet_Ioo.compl)]
  have hi:(fun w:Path=>x₀+w T) ⁻¹' (Ioo (-1:RR) 1)ᶜ ∩ A ⊆
    A \ {w:Path | ∀ t:RN,t ≤ T->|x₀+w t| < 1}:=by
   rintro w ⟨hnot,hwA⟩;refine ⟨hwA,fun hlt=>hnot ?_⟩
   exact abs_lt.mp (hlt T (le_refl T))
  exact measure_mono_null hi (q5 hB hT hx0)
 have hμ₂_compl:μ2 (Ioo (-1:RR) 1)ᶜ=0:=by
  rw [withDensity_apply _ measurableSet_Ioo.compl]
  have hw:(volume.restrict (Icc (-1:RR) 1)) (Ioo (-1:RR) 1)ᶜ=0:=by
   rw [Measure.restrict_apply measurableSet_Ioo.compl]
   have hi:(Ioo (-1:RR) 1)ᶜ ∩ Icc (-1:RR) 1 ⊆ ({-1,1}:Set RR):=by
    intro x ⟨h1,h2⟩;simp only [mem_compl_iff,mem_Ioo,not_and_or,not_lt] at h1;rcases h1 with hle | hge
    · left; exact le_antisymm hle h2.1
    · right; exact le_antisymm h2.2 hge
   exact measure_mono_null hi (Set.Finite.measure_zero (Set.toFinite _) volume)
  exact setLIntegral_measure_zero _ _ hw
 have hh:∀ a b:RR,-1 ≤ a->a < b->b ≤ 1->μ1 (Ioo a b)=μ2 (Ioo a b):=by
  intro a b ha hab hb;let g:ℕ->RR->RR:=fun k x=>min 1 (max 0 (((k:RR)+1)*min (x - a) (b - x)));have h3:∀ k,Continuous (g k):=fun k=>by unfold g; fun_prop
  have hc:∀ k x,0 ≤ g k x:=fun k x=>le_min zero_le_one (le_max_left _ _);have hd:∀ k x,g k x ≤ 1:=fun k x=>min_le_left _ _
  have h5:∀ m n:ℕ,m ≤ n->∀ x:RR,g m x ≤ g n x:=by
   intro m n hmn x;dsimp only [g];rcases le_total 0 (min (x - a) (b - x)) with h0 | h0
   · exact min_le_min_left 1 (max_le_max_left 0
      (wu (by exact_mod_cast Nat.add_le_add_right hmn 1) h0))
   · have h1:((m:RR)+1)*min (x - a) (b - x) ≤ 0:=mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
     have h2:((n:RR)+1)*min (x - a) (b - x) ≤ 0:=mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
     rw [max_eq_left h1,max_eq_left h2]
  have h9:∀ x:RR,(⨆ k:ℕ,ofReal (g k x))=(Ioo a b).indicator (1:RR->RE) x:=by
   intro x;by_cases hx:x ∈ Ioo a b
   · rw [Set.indicator_of_mem hx]
     apply le_antisymm
     · exact iSup_le fun k=>ENNReal.ofReal_le_one.mpr (hd k x)
     · have h8:0 < min (x - a) (b - x):=lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
       obtain ⟨k,hk⟩:=exists_nat_gt (1 / min (x - a) (b - x))
       have ht:1 ≤ ((k:RR)+1)*min (x - a) (b - x):=by
        have h1:1 / min (x - a) (b - x) < (k:RR)+1:=by linarith
        exact ww ((div_lt_iff₀ h8).mp h1)
       have hgk:g k x=1:=by
        dsimp only [g]; rw [max_eq_right (le_trans zero_le_one ht),min_eq_left ht]
       exact le_iSup_of_le k (by rw [hgk,ENNReal.ofReal_one]; exact le_refl 1)
   · rw [Set.indicator_of_notMem hx]
     have hnp:min (x - a) (b - x) ≤ 0:=by
      rw [mem_Ioo,not_and_or] at hx;rcases hx with h1 | h2
      · push Not at h1; exact le_trans (min_le_left _ _) (by linarith)
      · push Not at h2; exact le_trans (min_le_right _ _) (by linarith)
     have h0:∀ k:ℕ,g k x=0:=by
      intro k; dsimp only [g]
      have hq:((k:RR)+1)*min (x - a) (b - x) ≤ 0 :=
       mul_nonpos_of_nonneg_of_nonpos (by positivity) hnp
      rw [max_eq_left hq,min_eq_right zero_le_one]
     simp [h0]
  have hu:∀ k:ℕ,∫⁻ y,ofReal (g k y) ∂μ1=∫⁻ y,ofReal (g k y) ∂μ2:=by
   intro k
   have ho:g k (-1)=0:=by
    dsimp only [g];have hnp:min (-1 - a) (b - (-1)) ≤ 0:=le_trans (min_le_left _ _) (by linarith)
    rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnp),min_eq_right zero_le_one]
   have hm:g k 1=0:=by
    dsimp only [g];have hnp:min (1 - a) (b - 1) ≤ 0:=le_trans (min_le_right _ _) (by linarith)
    rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnp),min_eq_right zero_le_one]
   have hp:=vz hB hT hx0 (h3 k).measurable (h3 k).continuousOn ho hm
   have k0:∫⁻ y,ofReal (g k y) ∂μ1 =
     ofReal (∫ w in A,g k (x₀+w T) ∂P):=by
    dsimp only [μ1]
    rw [lintegral_map (f:=fun y=>ofReal (g k y))
     (ENNReal.measurable_ofReal.comp (h3 k).measurable) h4]
    have hl:IntegrableOn (fun w:Path=>g k (x₀+w T)) A P:=by
     have:IsFiniteMeasure (P.restrict A):=inferInstance
     refine Integrable.of_bound ((h3 k).measurable.comp h4).aestronglyMeasurable 1
      (wa fun w=>by
       rw [y6,wp (hc k _)]; exact hd k _)
    exact (ofReal_integral_eq_lintegral_ofReal hl
     (wa fun w=>hc k _)).symm
   have hz:∫⁻ y,ofReal (g k y) ∂μ2 =
     ofReal (∫ y in (-1:RR)..1,qi (T:RR) x₀ y*g k y):=by
    dsimp only [μ2]
    rw [lintegral_withDensity_eq_lintegral_mul _
     (f:=fun y=>ofReal (qi (T:RR) x₀ y))
     (g:=fun y=>ofReal (g k y))
     (ENNReal.measurable_ofReal.comp (qg h6 x₀).measurable)
     (ENNReal.measurable_ofReal.comp (h3 k).measurable)]
    simp only [Pi.mul_apply]
    have hg:(fun y:RR=>ofReal (qi (T:RR) x₀ y)*ofReal (g k y)) =ᵐ[volume.restrict (Icc (-1:RR) 1)]
      fun y=>ofReal (qi (T:RR) x₀ y*g k y):=by
     filter_upwards [ae_restrict_mem wd] with y hy
     exact (wg (q8 hB hT hx0 hy)).symm
    rw [lintegral_congr_ae hg,wb (by norm_num:(-1:RR) ≤ 1)]
    have hf:volume.restrict (Icc (-1:RR) 1)=volume.restrict (Ioc (-1:RR) 1) :=
     Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
    rw [hf]
    have hl:IntegrableOn (fun y=>qi (T:RR) x₀ y*g k y) (Ioc (-1:RR) 1) volume :=
     ((qg h6 x₀).mul (h3 k)).integrableOn_Ioc
    have hnn:0 ≤ᵐ[volume.restrict (Ioc (-1:RR) 1)] fun y=>qi (T:RR) x₀ y*g k y:=by
     filter_upwards [ae_restrict_mem wc] with y hy
     exact mul_nonneg (q8 hB hT hx0 ⟨ww hy.1,hy.2⟩) (hc k y)
    exact (ofReal_integral_eq_lintegral_ofReal hl hnn).symm
   rw [k0,hz,hp]
  have hs:∫⁻ y,(Ioo a b).indicator (1:RR->RE) y ∂μ1 =
    ⨆ k:ℕ,∫⁻ y,ofReal (g k y) ∂μ1:=by
   simp_rw [← h9]
   exact lintegral_iSup (fun k=>ENNReal.measurable_ofReal.comp (h3 k).measurable)
    (fun m n hmn x=>wh (h5 m n hmn x))
  have hr:∫⁻ y,(Ioo a b).indicator (1:RR->RE) y ∂μ2 =
    ⨆ k:ℕ,∫⁻ y,ofReal (g k y) ∂μ2:=by
   simp_rw [← h9]
   exact lintegral_iSup (fun k=>ENNReal.measurable_ofReal.comp (h3 k).measurable)
    (fun m n hmn x=>wh (h5 m n hmn x))
  rw [← lintegral_indicator_one wf,← lintegral_indicator_one wf,
   hs,hr]
  simp_rw [hu]
 have he:∀ a b:RR,μ1 (Ioo a b)=μ2 (Ioo a b):=by
  intro a b
  have h7:∀ (μ:Measure RR),μ (Ioo (-1:RR) 1)ᶜ=0 ->
    μ (Ioo a b)=μ (Ioo a b ∩ Ioo (-1:RR) 1):=by
   intro μ h0
   have heq:Ioo a b=(Ioo a b ∩ Ioo (-1:RR) 1) ∪ (Ioo a b ∩ (Ioo (-1:RR) 1)ᶜ) :=
    (Set.inter_union_compl (Ioo a b) (Ioo (-1:RR) 1)).symm
   have h0':μ (Ioo a b ∩ (Ioo (-1:RR) 1)ᶜ)=0:=measure_mono_null Set.inter_subset_right h0;apply le_antisymm
   · conv_lhs=>rw [heq]
     exact (measure_union_le _ _).trans (by rw [h0',add_zero])
   · exact measure_mono Set.inter_subset_left
  rw [h7 μ1 hμ₁_compl,h7 μ2 hμ₂_compl,Set.Ioo_inter_Ioo];by_cases hlt:max a (-1) < min b 1
  · exact hh (max a (-1)) (min b 1) (le_max_right _ _) hlt (min_le_right _ _)
  · push Not at hlt
    rw [Set.Ioo_eq_empty (not_lt.mpr hlt),measure_empty,measure_empty]
 let C:Set (Set RR):={S | ∃ a b:RR,S=Ioo a b}
 have k1:(inferInstance:MeasurableSpace RR)=MeasurableSpace.generateFrom C:=by
  apply le_antisymm
  · rw [show (inferInstance:MeasurableSpace RR)=borel RR from rfl,Real.borel_eq_generateFrom_Ioo_rat]
    refine MeasurableSpace.generateFrom_le ?_
    rintro S hS;simp only [mem_iUnion,mem_singleton_iff] at hS;obtain ⟨a,b,_,rfl⟩:=hS;exact MeasurableSpace.measurableSet_generateFrom ⟨(a:RR),(b:RR),rfl⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨a,b,rfl⟩; exact wf
 have hpi:IsPiSystem C:=by
  rintro _ ⟨a1,b1,rfl⟩ _ ⟨a2,b2,rfl⟩ _;exact ⟨max a1 a2,min b1 b2,Set.Ioo_inter_Ioo⟩
 refine Measure.ext_of_generateFrom_of_iUnion C (fun n:ℕ=>Ioo (-((n:RR)+1)) ((n:RR)+1))
  k1 hpi ?_ (fun n=>⟨-((n:RR)+1),(n:RR)+1,rfl⟩) (fun _=>measure_ne_top μ1 _) ?_
 · ext x; simp only [mem_iUnion,mem_Ioo,mem_univ,iff_true]
   obtain ⟨n,hn⟩:=exists_nat_gt |x|
   refine ⟨n,?_,?_⟩ <;> linarith [(abs_lt.mp (lt_trans hn (by linarith:(n:RR) < (n:RR)+1))).1,
    (abs_lt.mp (lt_trans hn (by linarith:(n:RR) < (n:RR)+1))).2]
 · rintro _ ⟨a,b,rfl⟩
   exact he a b
lemma xe {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun t w=>w t) P) {T:RN} (hT:0 < T)
  {x₀:RR} (hx0:x₀ ∈ Ioo (-1:RR) 1) {f:RR->RE} (hf:Measurable f) :
  ∫⁻ w in {w:Path | ∀ t:RN,t ≤ T->|x₀+w t| ≤ 1},f (x₀+w T) ∂P =
   ∫⁻ y in Icc (-1:RR) 1,ofReal (qi (T:RR) x₀ y)*f y:=by
 have h1:(0:RR) < (T:RR):=wn.mpr hT;have h0:Measurable (fun w:Path=>x₀+w T):=measurable_const.add (qa T)
 rw [← lintegral_map hf h0,z4 hB hT hx0,
  lintegral_withDensity_eq_lintegral_mul _ (f:=fun y=>ofReal (qi (T:RR) x₀ y))
   (ENNReal.measurable_ofReal.comp (qg h1 x₀).measurable) hf]
 rfl
lemma za {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun t w=>w t) P) {T:RN} (hT:0 < T)
  {x₀:RR} (hx0:x₀ ∈ Ioo (-1:RR) 1) :
  P.real {w:Path | ∀ t:RN,t ≤ T->|x₀+w t| ≤ 1}=qc (T:RR) 0 x₀ /\
   0 < qc (T:RR) 0 x₀/\qc (T:RR) 0 x₀ ≤ 1:=by
 have h3:(0:RR) < (T:RR):=wn.mpr hT;let A:Set Path:={w:Path | ∀ t:RN,t ≤ T->|x₀+w t| ≤ 1};have h5:MeasurableSet A:=va T x₀ 1;have h1:=xe hB hT hx0 (f:=fun _=>(1:RE)) wv;simp only [setLIntegral_one,mul_one] at h1
 have h4:volume.restrict (Icc (-1:RR) 1)=volume.restrict (Ioc (-1:RR) 1) :=
  Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
 rw [h4] at h1
 have h6:IntegrableOn (fun y=>qi (T:RR) x₀ y) (Ioc (-1:RR) 1) volume :=
  (qg h3 x₀).integrableOn_Ioc
 have h8:0 ≤ᵐ[volume.restrict (Ioc (-1:RR) 1)] fun y=>qi (T:RR) x₀ y:=by
  filter_upwards [ae_restrict_mem wc] with y hy
  exact q8 hB hT hx0 ⟨ww hy.1,hy.2⟩
 have h2:∫⁻ y in Ioc (-1:RR) 1,ofReal (qi (T:RR) x₀ y) =
   ofReal (qc (T:RR) 0 x₀):=by
  rw [← ze h3 x₀,wb (by norm_num:(-1:RR) ≤ 1)]
  exact (ofReal_integral_eq_lintegral_ofReal h6 h8).symm
 rw [h2] at h1
 have h7:0 ≤ qc (T:RR) 0 x₀:=by
  rw [← ze h3 x₀,wb (by norm_num:(-1:RR) ≤ 1)]
  exact setIntegral_nonneg wc fun y hy=>q8 hB hT hx0 ⟨ww hy.1,hy.2⟩
 have h0:P.real A=qc (T:RR) 0 x₀:=by
  rw [Measure.real,h1,wi h7]
 have ha:0 < qc (T:RR) 0 x₀:=by
  rw [← h0];have he0:=z5 hB hT hx0 0
  have hφ0_pos:0 < φ 0 x₀:=by
   unfold φ ω;refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
   · have:=Real.pi_pos; nlinarith [hx0.1]
   · have:=Real.pi_pos; nlinarith [hx0.2]
  have h9:0 < Real.exp (-eig 0*(T:RR))*φ 0 x₀ :=
   mul_pos (y7 _) hφ0_pos
  have hle:∫ w in A,φ 0 (x₀+w T) ∂P ≤ P.real A:=by
   have hc:IntegrableOn (fun w:Path=>φ 0 (x₀+w T)) A P:=by
    have:IsFiniteMeasure (P.restrict A):=inferInstance
    exact Integrable.of_bound ((vs 0).measurable.comp
     (measurable_const.add (qa T))).aestronglyMeasurable 1
     (wa fun w=>by rw [y6]; exact qr 0 _)
   calc ∫ w in A,φ 0 (x₀+w T) ∂P
       ≤ ∫ _w in A,(1:RR) ∂P :=
         setIntegral_mono_on hc (integrableOn_const (hs:=measure_ne_top P _)) h5
           fun w _=>(abs_le.mp (qr 0 (x₀+w T))).2
     _ = P.real A:=by rw [setIntegral_const,smul_eq_mul,mul_one]
  linarith
 have hb:qc (T:RR) 0 x₀ ≤ 1:=by
  rw [← h0];have:P A ≤ P Set.univ:=measure_mono (subset_univ A)
  rw [measure_univ] at this;exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
 exact ⟨h0,ha,hb⟩
lemma qs {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun t w=>w t) P) {T t:RR} (ht:t < T)
  {x:RR} (hx:x ∈ Ioo (-1:RR) 1) :
  0 < qc T t x/\qc T t x ≤ 1:=by
 let s:RN:=⟨T - t,ww (sub_pos.mpr ht)⟩;have h0:0 < s:=by exact_mod_cast sub_pos.mpr ht
 have h:=za hB h0 hx
 have heq:qc (s:RR) 0 x=qc T t x:=by
  unfold qc;have h1:(s:RR)=T - t:=rfl;simp [h1]
 rw [heq] at h;exact h.2
lemma zy (s:RN) :
  @MeasurableSet Path (past s) {w:Path | ∀ u:RN,u ≤ s->|w u| ≤ 1}:=by
 have:TopologicalSpace.SeparableSpace (Icc (0:RN) s):=inferInstance
 obtain ⟨D0,hD₀_cnt,hD₀_dense⟩:=TopologicalSpace.exists_countable_dense (Icc (0:RN) s);let D:Set RN:=((↑):Icc (0:RN) s->RN) '' D0;have h2:D.Countable:=hD₀_cnt.image _;have h0:D ⊆ Icc 0 s:=by rintro _ ⟨x,_,rfl⟩; exact x.2
 have h1:Icc (0:RN) s ⊆ closure D:=by
  intro x hx;have hx':(⟨x,hx⟩:Icc (0:RN) s) ∈ closure D0:=hD₀_dense ⟨x,hx⟩;rw [mem_closure_iff] at hx' ⊢;intro V hV hxV
  obtain ⟨⟨y,hyI⟩,hyV,hyD0⟩:=hx' (((↑):Icc (0:RN) s->RN) ⁻¹' V)
   (hV.preimage continuous_subtype_val) hxV
  exact ⟨y,hyV,⟨⟨y,hyI⟩,hyD0,rfl⟩⟩
 have heq:{w:Path | ∀ u:RN,u ≤ s->|w u| ≤ 1}=⋂ d ∈ D,{w:Path | |w d| ≤ 1}:=by
  ext w;simp only [mem_ofPred_eq,mem_iInter];constructor
  · intro h d hd; exact h d (h0 hd).2
  · intro h u hu
    have hcl:IsClosed {t:RN | |w t| ≤ 1}:=isClosed_le (continuous_abs.comp w.continuous) wz;exact hcl.closure_subset_iff.mpr (fun d hd=>h d hd) (h1 ⟨zero_le,hu⟩)
 rw [heq];let _:MeasurableSpace Path:=past s;refine MeasurableSet.biInter h2 fun d hd=>?_
 have hmd:@Measurable Path RR (past s) _ (fun w=>w d):=by
  unfold past
  have hle:=le_iSup
   (fun u:Set.Iic s=>MeasurableSpace.comap (fun w:Path=>w u.val) (borel RR))
   ⟨d,Set.mem_Iic.mpr (h0 hd).2⟩
  exact fun A hA=>hle _ ⟨A,hA,rfl⟩
 exact (continuous_abs.measurable.comp hmd) isClosed_Iic.measurableSet
lemma xv {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun t w=>w t) P) (s:RN) :
  P.map (fun w:Path=>(⟨fun u=>w (s+u) - w s,
   (w.continuous.comp (continuous_const.add w0)).sub wz⟩:Path))=P:=by
 let sh:Path->Path:=fun w =>
  ⟨fun u=>w (s+u) - w s,
   (w.continuous.comp (continuous_const.add w0)).sub wz⟩
 have h4:Measurable sh:=by
  change @Measurable Path Path (borel Path) (borel Path) sh;rw [measurable_iff_comap_le];conv_lhs=>rw [vh]
  rw [MeasurableSpace.comap_iSup];refine iSup_le fun u=>?_
  rw [MeasurableSpace.comap_comp];change MeasurableSpace.comap (fun w:Path=>w (s+u) - w s) (borel RR) ≤ borel Path;exact ((qa (s+u)).sub (qa s)).comap_le
 have:IsProbabilityMeasure (P.map sh):=Measure.isProbabilityMeasure_map h4.aemeasurable
 have hs:IsPreBrownianReal (fun u (w:Path)=>sh w u) P :=
  hB.toIsPreBrownianReal.shift s
 refine zh fun I=>?_
 classical
 let S:Finset RN:=insert 0 I;have hl:0 < S.card:=Finset.card_pos.mpr ⟨0,Finset.mem_insert_self 0 I⟩;let M:ℕ:=S.card - 1;have h9:S.card=M+1:=(Nat.sub_add_cancel hl).symm;let e:Fin (M+1) ↪o RN:=S.orderEmbOfFin h9;let u:Fin (M+1)->RN:=e;have h5:Monotone u:=e.monotone
 have hu0:u 0=0:=by
  have hf:(0:RN) ∈ Set.range u:=by
   rw [Finset.range_orderEmbOfFin S h9]; exact Finset.mem_insert_self 0 I
  obtain ⟨i,hi⟩:=hf;exact le_antisymm (by rw [← hi]; exact h5 (Fin.zero_le i)) zero_le
 have hm:∀ (k:ℕ) (v:Fin (k+1)->RN),v 0=0->Monotone v ->
   P.map (fun w:Path=>fun r:Fin (k+1)=>sh w (v r)) =
   P.map (fun w:Path=>fun r:Fin (k+1)=>w (v r)):=by
  intro k;induction k with
  | zero =>
    intro v hv0 _
    have hh:(fun w:Path=>fun r:Fin 1=>sh w (v r)) =ᵐ[P] fun _ _=>(0:RR):=by
     filter_upwards with w
     ext r; rw [Fin.eq_zero r,hv0]; simp [sh]
    have hg:(fun w:Path=>fun r:Fin 1=>w (v r)) =ᵐ[P] fun _ _=>(0:RR):=by
     filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w hw0
     ext r; rw [Fin.eq_zero r,hv0]; exact hw0
    rw [Measure.map_congr hh,Measure.map_congr hg]
  | succ k ih =>
    intro v hv0 hv_mono;let v':Fin (k+1)->RN:=fun r=>v r.castSucc;have ho:v' 0=0:=hv0;have h8:Monotone v':=fun a b hab=>hv_mono (Fin.castSucc_le_castSucc_iff.mpr hab);have hih:=ih v' ho h8;let t0:RN:=v (Fin.last k).castSucc;let t1:RN:=v (Fin.last (k+1));have hp:t0 ≤ t1:=hv_mono (Fin.le_last _)
    let snoc:(Fin (k+1)->RR) × RR->(Fin (k+2)->RR) :=
     fun p=>Fin.snoc p.1 (p.1 (Fin.last k)+p.2)
    have h0:Measurable snoc:=by
     refine measurable_pi_lambda _ fun r=>?_
     refine Fin.lastCases ?_ (fun i=>?_) r
     · simp only [snoc,Fin.snoc_last]
       exact ((measurable_pi_apply (Fin.last k)).comp measurable_fst).add measurable_snd
     · simp only [snoc,Fin.snoc_castSucc]
       exact (measurable_pi_apply i).comp measurable_fst
    have hb:∀ (B:RN->Path->RR),IsPreBrownianReal B P ->
      (∀ t,Measurable (B t)) ->
      P.map (fun w=>((fun r=>B (v' r) w),B t1 w - B t0 w)) =
      (P.map (fun w r=>B (v' r) w)).prod (gaussianReal 0 (nndist (t1:RR) (t0:RR))):=by
     intro B hBB hBm;have h7:=hBB.indepFun_shift t0
     have hr:IndepFun (fun w r=>B (v' r) w) (fun w=>B t1 w - B t0 w) P:=by
      rw [IndepFun_iff_Indep] at h7 ⊢
      have h1:Indep (MeasurableSpace.comap (fun w r=>B (v' r) w) inferInstance)
        (MeasurableSpace.comap (fun w (t:RN)=>B (t0+t) w - B t0 w) inferInstance) P:=by
       refine indep_of_indep_of_le_left h7.symm ?_
       have hn:(fun w (r:Fin (k+1))=>B (v' r) w) =
         (fun f:Set.Iic t0->RR=>fun r:Fin (k+1) =>
          f ⟨v' r,Set.mem_Iic.mpr (hv_mono (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last r)))⟩) ∘
         (fun w (t:Set.Iic t0)=>B t.val w):=rfl
       rw [hn,← MeasurableSpace.comap_comp];exact MeasurableSpace.comap_mono (measurable_pi_lambda _ fun r=>measurable_pi_apply _).comap_le
      refine indep_of_indep_of_le_right h1 ?_
      have hΔ:(fun w=>B t1 w - B t0 w) =
        (fun f:RN->RR=>f (t1 - t0)) ∘ (fun w (t:RN)=>B (t0+t) w - B t0 w):=by
       ext w; simp [add_tsub_cancel_of_le hp]
      rw [hΔ,← MeasurableSpace.comap_comp];exact MeasurableSpace.comap_mono (measurable_pi_apply (t1 - t0)).comap_le
     have hq:P.map (fun w=>B t1 w - B t0 w)=gaussianReal 0 (nndist (t1:RR) (t0:RR)) :=
      (hBB.hasLaw_sub t1 t0).map_eq
     rw [← hq]
     exact (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_lambda _ fun r=>hBm (v' r)).aemeasurable
      ((hBm t1).sub (hBm t0)).aemeasurable).mp hr
    have h6:∀ t:RN,Measurable (fun w:Path=>sh w t) :=
     fun t=>(qa (s+t)).sub (qa s)
    have h1:P.map (fun w:Path=>((fun r=>sh w (v' r)),sh w t1 - sh w t0)) =
      (P.map (fun w r=>sh w (v' r))).prod (gaussianReal 0 (nndist (t1:RR) (t0:RR))) :=
     hb (fun t w=>sh w t) hs h6
    have h2:P.map (fun w:Path=>((fun r=>w (v' r)),w t1 - w t0)) =
      (P.map (fun w r=>w (v' r))).prod (gaussianReal 0 (nndist (t1:RR) (t0:RR))) :=
     hb (fun t w=>w t) hB.toIsPreBrownianReal qa
    have hk:(fun w:Path=>fun r:Fin (k+2)=>sh w (v r)) =
      snoc ∘ (fun w=>((fun r=>sh w (v' r)),sh w t1 - sh w t0)):=by
     ext w r; refine Fin.lastCases ?_ (fun i=>?_) r
     · simp only [Function.comp_apply,snoc,Fin.snoc_last,v',t0,t1]; ring
     · simp only [Function.comp_apply,snoc,Fin.snoc_castSucc,v']
    have hj:(fun w:Path=>fun r:Fin (k+2)=>w (v r)) =
      snoc ∘ (fun w=>((fun r=>w (v' r)),w t1 - w t0)):=by
     ext w r; refine Fin.lastCases ?_ (fun i=>?_) r
     · simp only [Function.comp_apply,snoc,Fin.snoc_last,v',t0,t1]; ring
     · simp only [Function.comp_apply,snoc,Fin.snoc_castSucc,v']
    have hm1:Measurable (fun w:Path=>((fun r=>sh w (v' r)),sh w t1 - sh w t0)) :=
     (measurable_pi_lambda _ fun r=>h6 (v' r)).prodMk ((h6 t1).sub (h6 t0))
    have hm2:Measurable (fun w:Path=>((fun r=>w (v' r)),w t1 - w t0)) :=
     (measurable_pi_lambda _ fun r=>qa (v' r)).prodMk ((qa t1).sub (qa t0))
    rw [hk,hj,← Measure.map_map h0 hm1,← Measure.map_map h0 hm2,h1,h2,hih]
 have hd:∀ t:I,∃ r:Fin (M+1),u r=t.val:=by
  intro t
  have hf:t.val ∈ Set.range u:=by
   rw [Finset.range_orderEmbOfFin S h9]; exact Finset.mem_insert_of_mem t.2
  exact hf
 let idxI:I->Fin (M+1):=fun t=>Classical.choose (hd t);have hc:∀ t:I,u (idxI t)=t.val:=fun t=>Classical.choose_spec (hd t);let proj:(Fin (M+1)->RR)->(I->RR):=fun f t=>f (idxI t);have h3:Measurable proj:=measurable_pi_lambda _ fun t=>measurable_pi_apply (idxI t)
 have ha:Measurable (fun w:Path=>fun t:I=>w t.val) :=
  measurable_pi_lambda _ fun t=>qa t.val
 have he:Measurable (fun w:Path=>fun r:Fin (M+1)=>sh w (u r)) :=
  measurable_pi_lambda _ fun r=>(qa (s+u r)).sub (qa s)
 have hh:(P.map sh).map (fun w:Path=>fun t:I=>w t.val) =
   (P.map (fun w:Path=>fun r:Fin (M+1)=>sh w (u r))).map proj:=by
  rw [Measure.map_map ha h4,Measure.map_map h3 he];congr 1; ext w t; simp [proj,hc t]
 have hg:P.map (fun w:Path=>fun t:I=>w t.val) =
   (P.map (fun w:Path=>fun r:Fin (M+1)=>w (u r))).map proj:=by
  rw [Measure.map_map h3 (measurable_pi_lambda _ fun r=>qa (u r))];congr 1; ext w t; simp [proj,hc t]
 rw [hh,hg,hm M u hu0 h5]
lemma zq {T s r:RN} {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) (hsr:s < r) (hrT:r < T)
  {H:Path->RE} (hH:@Measurable Path RE (past s) _ H)
  {Φ:RR->RR->RE} (hΦ:Measurable (fun p:RR × RR=>Φ p.1 p.2)) :
  ∫⁻ w in {w:Path | ∀ u:RN,u ≤ T->|w u| ≤ 1},H w*Φ (w s) (w r) ∂P =
   ∫⁻ w in {w:Path | ∀ u:RN,u ≤ s->|w u| ≤ 1},
    (H w*∫⁻ y in Icc (-1:RR) 1,
     ofReal (qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y)*Φ (w s) y) ∂P:=by
 let A_T:Set Path:={w:Path | ∀ u:RN,u ≤ T->|w u| ≤ 1};let A_s:Set Path:={w:Path | ∀ u:RN,u ≤ s->|w u| ≤ 1};have k2:MeasurableSet A_T:=qo T 1;have k1:MeasurableSet A_s:=qo s 1;have k0:@MeasurableSet Path (past s) A_s:=zy s;let L1:RN:=r - s;let L2:RN:=T - r;let L:RN:=T - s;have ha:0 < L1:=tsub_pos_of_lt hsr;have hl:0 < L2:=tsub_pos_of_lt hrT;have k9:s+L1=r:=add_tsub_cancel_of_le (ww hsr)
 have hr:L1+L2=L:=by
  have hsT:s ≤ T:=ww (lt_trans hsr hrT);have kp:r ≤ T:=ww hrT;dsimp only [L1,L2,L];rw [← NNReal.coe_inj]; push_cast;rw [NNReal.coe_sub (ww hsr),NNReal.coe_sub kp,NNReal.coe_sub hsT]; ring
 have kb:s+L=T:=add_tsub_cancel_of_le (ww (lt_trans hsr hrT))
 let sh:Path->Path:=fun w =>
  ⟨fun u=>w (s+u) - w s,
   (w.continuous.comp (continuous_const.add w0)).sub wz⟩
 have hg:Measurable sh:=by
  change @Measurable Path Path (borel Path) (borel Path) sh;rw [measurable_iff_comap_le];conv_lhs=>rw [vh]
  rw [MeasurableSpace.comap_iSup];refine iSup_le fun u=>?_
  rw [MeasurableSpace.comap_comp];change MeasurableSpace.comap (fun w:Path=>w (s+u) - w s) (borel RR) ≤ borel Path;exact ((qa (s+u)).sub (qa s)).comap_le
 have k4:P.map sh=P:=xv hB s;let h0:Path->RE × RR:=fun w=>(A_s.indicator H w,w s)
 have h7:@Measurable Path (RE × RR) (past s) _ h0:=by
  let _:MeasurableSpace Path:=past s;refine (hH.indicator k0).prodMk ?_
  unfold past
  have hle:=le_iSup
   (fun u:Set.Iic s=>MeasurableSpace.comap (fun w:Path=>w u.val) (borel RR))
   ⟨s,Set.mem_Iic.mpr (le_refl s)⟩
  exact fun S hS=>hle _ ⟨S,hS,rfl⟩
 have h3:Measurable h0:=h7.mono (qt s) le_rfl
 have kq:IndepFun h0 sh P:=by
  have h8:=hB.toIsPreBrownianReal.indepFun_shift s;rw [IndepFun_iff_Indep] at h8 ⊢
  have h1:Indep (MeasurableSpace.comap h0 inferInstance)
    (MeasurableSpace.comap (fun w:Path=>fun u:RN=>w (s+u) - w s) inferInstance) P:=by
   refine indep_of_indep_of_le_left h8.symm ?_
   rw [← vi s];exact h7.comap_le
  refine indep_of_indep_of_le_right h1 ?_
  change MeasurableSpace.comap sh (borel Path) ≤ _;rw [vh,MeasurableSpace.comap_iSup];refine iSup_le fun u=>?_
  rw [MeasurableSpace.comap_comp];have heq:((fun w:Path=>w u) ∘ sh)=(fun f:RN->RR=>f u) ∘ (fun w:Path=>fun v:RN=>w (s+v) - w s):=rfl;rw [heq,← MeasurableSpace.comap_comp];exact MeasurableSpace.comap_mono (measurable_pi_apply u).comap_le
 have hk:P.map (fun w=>(h0 w,sh w))=(P.map h0).prod P:=by
  have h:=(indepFun_iff_map_prod_eq_prod_map_map h3.aemeasurable hg.aemeasurable).mp kq;rwa [k4] at h
 let h5:Set (RR × Path):={p:RR × Path | ∀ v:RN,v ≤ L->|p.1+p.2 v| ≤ 1}
 have hb:MeasurableSet h5:=by
  have hcl:IsClosed h5:=by
   have heq:h5=⋂ v:Set.Iic L,{p:RR × Path | |p.1+p.2 v.val| ≤ 1}:=by ext p; simp [h5]
   rw [heq]
   exact isClosed_iInter fun v =>
    isClosed_le (continuous_abs.comp (continuous_fst.add ((ve v.val).comp continuous_snd)))
     wz
  exact hcl.measurableSet
 let Ψ:(RE × RR) × Path->RE:=fun p =>
  p.1.1*(h5.indicator (fun q:RR × Path=>Φ q.1 (q.1+q.2 L1)) (p.1.2,p.2))
 have hΨ_meas:Measurable Ψ:=by
  have h1:Measurable (fun p:(RE × RR) × Path=>p.1.1):=measurable_fst.comp measurable_fst
  have kl:Measurable (fun p:(RE × RR) × Path=>(p.1.2,p.2)) :=
   (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have h2:Measurable (fun q:RR × Path=>Φ q.1 (q.1+q.2 L1)) :=
   hΦ.comp (measurable_fst.prodMk (measurable_fst.add ((qa L1).comp measurable_snd)))
  exact h1.mul ((h2.indicator hb).comp kl)
 have k5:∀ w:Path,
   A_T.indicator (fun w=>H w*Φ (w s) (w r)) w=Ψ (h0 w,sh w):=by
  intro w;dsimp only [Ψ,h0];by_cases hwAs:w ∈ A_s
  · simp only [Set.indicator_of_mem hwAs]
    have ho:w ∈ A_T ↔ (w s,sh w) ∈ h5:=by
     simp only [A_T,h5,mem_ofPred_eq];constructor
     · intro h v hv
       have hvT:s+v ≤ T:=by rw [← kb]; exact add_le_add (le_refl s) hv
       change |w s+(w (s+v) - w s)| ≤ 1;have heq:w s+(w (s+v) - w s)=w (s+v):=by ring
       rw [heq]; exact h (s+v) hvT
     · intro h u hu
       by_cases hus:u ≤ s
       · exact hwAs u hus
       · push Not at hus
         have hvL:u - s ≤ L:=tsub_le_tsub_right hu s;have h1:|w s+(w (s+(u - s)) - w s)| ≤ 1:=h (u - s) hvL
         have heq:w s+(w (s+(u - s)) - w s)=w u:=by
          rw [add_tsub_cancel_of_le (ww hus)]; ring
         rwa [heq] at h1
    by_cases hj:w ∈ A_T
    · rw [Set.indicator_of_mem hj,Set.indicator_of_mem (ho.mp hj)]
      have heq:w s+sh w L1=w r:=by simp [sh,k9]
      rw [heq]
    · rw [Set.indicator_of_notMem hj,Set.indicator_of_notMem (mt ho.mpr hj),mul_zero]
  · have hj:w ∉ A_T:=fun h=>hwAs (fun u hu=>h u (le_trans hu (ww (lt_trans hsr hrT))))
    rw [Set.indicator_of_notMem hj,Set.indicator_of_notMem hwAs,zero_mul]
 have kd:∀ x:RR,x ∈ Ioo (-1:RR) 1 ->
   ∫⁻ W:Path,h5.indicator (fun q:RR × Path=>Φ q.1 (q.1+q.2 L1)) (x,W) ∂P =
    ∫⁻ y in Icc (-1:RR) 1,
     ofReal (qi ((r:RR) - (s:RR)) x y*qc (T:RR) (r:RR) y)*Φ x y:=by
  intro x hx;let A_L1:Set Path:={W:Path | ∀ v:RN,v ≤ L1->|x+W v| ≤ 1}
  have hm:@MeasurableSet Path (past L1) A_L1:=by
   have:TopologicalSpace.SeparableSpace (Icc (0:RN) L1):=inferInstance
   obtain ⟨D0,hD₀_cnt,hD₀_dense⟩:=TopologicalSpace.exists_countable_dense (Icc (0:RN) L1);let D:Set RN:=((↑):Icc (0:RN) L1->RN) '' D0;have kh:D.Countable:=hD₀_cnt.image _;have hs:D ⊆ Icc 0 L1:=by rintro _ ⟨z,_,rfl⟩; exact z.2
   have ht:Icc (0:RN) L1 ⊆ closure D:=by
    intro z hz;have hz':(⟨z,hz⟩:Icc (0:RN) L1) ∈ closure D0:=hD₀_dense ⟨z,hz⟩;rw [mem_closure_iff] at hz' ⊢;intro V hV hzV
    obtain ⟨⟨y,hyI⟩,hyV,hyD0⟩:=hz' (((↑):Icc (0:RN) L1->RN) ⁻¹' V)
     (hV.preimage continuous_subtype_val) hzV
    exact ⟨y,hyV,⟨⟨y,hyI⟩,hyD0,rfl⟩⟩
   have heq:A_L1=⋂ d ∈ D,{W:Path | |x+W d| ≤ 1}:=by
    ext W; simp only [A_L1,mem_ofPred_eq,mem_iInter];constructor
    · intro h d hd; exact h d (hs hd).2
    · intro h v hv
      have hcl:IsClosed {t:RN | |x+W t| ≤ 1} :=
       isClosed_le (continuous_abs.comp (continuous_const.add W.continuous)) wz
      exact hcl.closure_subset_iff.mpr (fun d hd=>h d hd) (ht ⟨zero_le,hv⟩)
   rw [heq];let _:MeasurableSpace Path:=past L1;refine MeasurableSet.biInter kh fun d hd=>?_
   have hmd:@Measurable Path RR (past L1) _ (fun W=>W d):=by
    unfold past
    have hle:=le_iSup
     (fun u:Set.Iic L1=>MeasurableSpace.comap (fun W:Path=>W u.val) (borel RR))
     ⟨d,Set.mem_Iic.mpr (hs hd).2⟩
    exact fun S hS=>hle _ ⟨S,hS,rfl⟩
   exact (continuous_abs.measurable.comp (measurable_const.add hmd)) isClosed_Iic.measurableSet
  let sh1:Path->Path:=fun W =>
   ⟨fun v=>W (L1+v) - W L1,
    (W.continuous.comp (continuous_const.add w0)).sub wz⟩
  have he:Measurable sh1:=by
   change @Measurable Path Path (borel Path) (borel Path) sh1;rw [measurable_iff_comap_le];conv_lhs=>rw [vh]
   rw [MeasurableSpace.comap_iSup];refine iSup_le fun u=>?_
   rw [MeasurableSpace.comap_comp];change MeasurableSpace.comap (fun W:Path=>W (L1+u) - W L1) (borel RR) ≤ borel Path;exact ((qa (L1+u)).sub (qa L1)).comap_le
  let h4:Path->RE × RR:=fun W=>(A_L1.indicator (fun _=>(1:RE)) W,x+W L1)
  have hc:@Measurable Path (RE × RR) (past L1) _ h4:=by
   let _:MeasurableSpace Path:=past L1;refine (measurable_const.indicator hm).prodMk (measurable_const.add ?_);unfold past
   have hle:=le_iSup
    (fun u:Set.Iic L1=>MeasurableSpace.comap (fun W:Path=>W u.val) (borel RR))
    ⟨L1,Set.mem_Iic.mpr (le_refl L1)⟩
   exact fun S hS=>hle _ ⟨S,hS,rfl⟩
  have h9:Measurable h4:=hc.mono (qt L1) le_rfl
  have kn:IndepFun h4 sh1 P:=by
   have h8:=hB.toIsPreBrownianReal.indepFun_shift L1;rw [IndepFun_iff_Indep] at h8 ⊢
   have h1:Indep (MeasurableSpace.comap h4 inferInstance)
     (MeasurableSpace.comap (fun W:Path=>fun u:RN=>W (L1+u) - W L1) inferInstance) P:=by
    refine indep_of_indep_of_le_left h8.symm ?_
    rw [← vi L1];exact hc.comap_le
   refine indep_of_indep_of_le_right h1 ?_
   change MeasurableSpace.comap sh1 (borel Path) ≤ _;rw [vh,MeasurableSpace.comap_iSup];refine iSup_le fun u=>?_
   rw [MeasurableSpace.comap_comp];have heq:((fun W:Path=>W u) ∘ sh1)=(fun f:RN->RR=>f u) ∘ (fun W:Path=>fun v:RN=>W (L1+v) - W L1):=rfl;rw [heq,← MeasurableSpace.comap_comp];exact MeasurableSpace.comap_mono (measurable_pi_apply u).comap_le
  have km:P.map (fun W=>(h4 W,sh1 W))=(P.map h4).prod P:=by
   have h:=(indepFun_iff_map_prod_eq_prod_map_map h9.aemeasurable he.aemeasurable).mp kn;rwa [xv hB L1] at h
  let h6:Set (RR × Path):={p:RR × Path | ∀ v:RN,v ≤ L2->|p.1+p.2 v| ≤ 1}
  have hf:MeasurableSet h6:=by
   have hcl:IsClosed h6:=by
    have heq:h6=⋂ v:Set.Iic L2,{p:RR × Path | |p.1+p.2 v.val| ≤ 1}:=by ext p; simp [h6]
    rw [heq]
    exact isClosed_iInter fun v =>
     isClosed_le (continuous_abs.comp (continuous_fst.add ((ve v.val).comp continuous_snd)))
      wz
   exact hcl.measurableSet
  let Ψ1:(RE × RR) × Path->RE:=fun p =>
   p.1.1*(h6.indicator (fun q:RR × Path=>Φ x q.1) (p.1.2,p.2))
  have hΨ1_meas:Measurable Ψ1 :=
   (measurable_fst.comp measurable_fst).mul
    (((hΦ.comp (measurable_const.prodMk measurable_fst)).indicator hf).comp
     ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have k3:∀ W:Path,
    h5.indicator (fun q:RR × Path=>Φ q.1 (q.1+q.2 L1)) (x,W)=Ψ1 (h4 W,sh1 W):=by
   intro W;dsimp only [Ψ1,h4];by_cases hW1:W ∈ A_L1
   · simp only [Set.indicator_of_mem hW1,one_mul]
     have ho:(x,W) ∈ h5 ↔ (x+W L1,sh1 W) ∈ h6:=by
      simp only [h5,h6,mem_ofPred_eq];constructor
      · intro h v hv
        have hvL:L1+v ≤ L:=by rw [← hr]; exact add_le_add (le_refl L1) hv
        change |x+W L1+(W (L1+v) - W L1)| ≤ 1;have heq:x+W L1+(W (L1+v) - W L1)=x+W (L1+v):=by ring
        rw [heq]; exact h (L1+v) hvL
      · intro h u hu
        by_cases hu1:u ≤ L1
        · exact hW1 u hu1
        · push Not at hu1
          have hv2:u - L1 ≤ L2:=by
           have h1:u ≤ L1+L2:=hr ▸ hu;exact tsub_le_iff_left.mpr h1
          have h2:|x+W L1+(W (L1+(u - L1)) - W L1)| ≤ 1:=h (u - L1) hv2
          have heq:x+W L1+(W (L1+(u - L1)) - W L1)=x+W u:=by
           rw [add_tsub_cancel_of_le (ww hu1)]; ring
          rwa [heq] at h2
     by_cases hWL:(x,W) ∈ h5
     · rw [Set.indicator_of_mem hWL,Set.indicator_of_mem (ho.mp hWL)]
     · rw [Set.indicator_of_notMem hWL,Set.indicator_of_notMem (mt ho.mpr hWL)]
   · have hWL:(x,W) ∉ h5:=fun h =>
      hW1 (fun v hv=>h v (le_trans hv (by rw [← hr]; exact le_self_add)))
     rw [Set.indicator_of_notMem hWL,Set.indicator_of_notMem hW1,zero_mul]
  simp_rw [k3]
  have k8:∫⁻ W,Ψ1 (h4 W,sh1 W) ∂P =
    ∫⁻ q,∫⁻ W2,Ψ1 (q,W2) ∂P ∂(P.map h4):=by
   rw [← lintegral_prod Ψ1 hΨ1_meas.aemeasurable,← km];exact (lintegral_map hΨ1_meas (h9.prodMk he)).symm
  rw [k8]
  have k7:∀ y:RR,y ∈ Ioo (-1:RR) 1 ->
    ∫⁻ W2,h6.indicator (fun q:RR × Path=>Φ x q.1) (y,W2) ∂P =
     ofReal (qc (T:RR) (r:RR) y)*Φ x y:=by
   intro y hy
   have heq:(fun W2:Path=>h6.indicator (fun q:RR × Path=>Φ x q.1) (y,W2)) =
     {W2:Path | ∀ v:RN,v ≤ L2->|y+W2 v| ≤ 1}.indicator (fun _=>Φ x y):=by
    ext W2;by_cases h:∀ v:RN,v ≤ L2->|y+W2 v| ≤ 1
    · rw [Set.indicator_of_mem (show (y,W2) ∈ h6 from h),
       Set.indicator_of_mem (show W2 ∈ {W2:Path | ∀ v:RN,v ≤ L2->|y+W2 v| ≤ 1} from h)]
    · rw [Set.indicator_of_notMem (show (y,W2) ∉ h6 from h),
       Set.indicator_of_notMem (show W2 ∉ {W2:Path | ∀ v:RN,v ≤ L2->|y+W2 v| ≤ 1} from h)]
   rw [heq,lintegral_indicator_const (va L2 y 1)];have ki:=za hB hl hy
   have kj:P {W2:Path | ∀ v:RN,v ≤ L2->|y+W2 v| ≤ 1} =
     ofReal (qc (L2:RR) 0 y):=by
    rw [← ki.1,Measure.real,ENNReal.ofReal_toReal (measure_ne_top P _)]
   have hp:qc (L2:RR) 0 y=qc (T:RR) (r:RR) y:=by
    unfold qc;have ko:(L2:RR)=(T:RR) - (r:RR):=NNReal.coe_sub (ww hrT);simp [ko]
   rw [kj,hp,mul_comm]
  have kk:∫⁻ q,(∫⁻ W2,Ψ1 (q,W2) ∂P) ∂(P.map h4) =
    ∫⁻ W,(∫⁻ W2,Ψ1 (h4 W,W2) ∂P) ∂P :=
   lintegral_map (hΨ1_meas.lintegral_prod_right') h9
  rw [kk]
  have hq:∀ᵐ W ∂P,W ∈ A_L1->x+W L1 ∈ Ioo (-1:RR) 1:=by
   have hbd:=q5 hB ha hx;filter_upwards [compl_mem_ae_iff.mpr hbd] with W hW hWA
   have hlt:∀ v:RN,v ≤ L1->|x+W v| < 1:=by
    by_contra hnot; exact hW ⟨hWA,hnot⟩
   exact abs_lt.mp (hlt L1 (le_refl L1))
  have kf:(fun W:Path=>∫⁻ W2,Ψ1 (h4 W,W2) ∂P) =ᵐ[P]
    A_L1.indicator (fun W=>ofReal (qc (T:RR) (r:RR) (x+W L1))*Φ x (x+W L1)):=by
   filter_upwards [hq] with W hW
   dsimp only [Ψ1,h4];by_cases hWA:W ∈ A_L1
   · simp only [Set.indicator_of_mem hWA,one_mul]
     exact k7 (x+W L1) (hW hWA)
   · simp only [Set.indicator_of_notMem hWA,zero_mul,lintegral_zero]
  rw [lintegral_congr_ae kf,lintegral_indicator (va L1 x 1)]
  have k6:Measurable (fun y:RR=>ofReal (qc (T:RR) (r:RR) y)*Φ x y) :=
   (ENNReal.measurable_ofReal.comp (qd (wm.mpr hrT)).measurable).mul
    (hΦ.comp (measurable_const.prodMk wy))
  rw [xe hB ha hx k6];have hi:(L1:RR)=(r:RR) - (s:RR):=NNReal.coe_sub (ww hsr);rw [hi];refine setLIntegral_congr_fun wd fun y hy=>?_
  rw [← mul_assoc];congr 1;rw [wg (hi ▸ q8 hB ha hx hy)]
 have hn:∫⁻ w in A_T,H w*Φ (w s) (w r) ∂P=∫⁻ w,Ψ (h0 w,sh w) ∂P:=by
  rw [← lintegral_indicator k2];congr 1; ext w; exact k5 w
 rw [hn]
 have kc:∫⁻ w,Ψ (h0 w,sh w) ∂P =
   ∫⁻ w,(∫⁻ W,Ψ (h0 w,W) ∂P) ∂P:=by
  rw [← lintegral_map (hΨ_meas.lintegral_prod_right') h3,
   ← lintegral_prod Ψ hΨ_meas.aemeasurable,← hk]
  exact (lintegral_map hΨ_meas (h3.prodMk hg)).symm
 rw [kc]
 have kg:∀ᵐ w ∂P,w ∈ A_s->w s ∈ Ioo (-1:RR) 1:=by
  by_cases hs0:s=0
  · subst hs0
    filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w hw0 _
    rw [hw0]; norm_num
  · have ka:0 < s:=pos_iff_ne_zero.mpr hs0
    have hbd:=q5 hB ka (x₀:=0) (by norm_num)
    have ke:({w:Path | ∀ t:RN,t ≤ s->|(0:RR)+w t| ≤ 1} \
      {w:Path | ∀ t:RN,t ≤ s->|(0:RR)+w t| < 1}) =
      (A_s \ {w:Path | ∀ t:RN,t ≤ s->|w t| < 1}):=by ext w; simp [A_s]
    rw [ke] at hbd;filter_upwards [compl_mem_ae_iff.mpr hbd] with w hw hAs
    have hlt:∀ t:RN,t ≤ s->|w t| < 1:=by
     by_contra hnot; exact hw ⟨hAs,hnot⟩
    exact abs_lt.mp (hlt s (le_refl s))
 have hh:(fun w:Path=>∫⁻ W,Ψ (h0 w,W) ∂P) =ᵐ[P]
   A_s.indicator (fun w=>H w*∫⁻ y in Icc (-1:RR) 1,
    ofReal (qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y)*Φ (w s) y):=by
  filter_upwards [kg] with w hw
  dsimp only [Ψ,h0];by_cases hwAs:w ∈ A_s
  · simp only [Set.indicator_of_mem hwAs]
    rw [lintegral_const_mul]
    · rw [kd (w s) (hw hwAs)]
    · exact ((hΦ.comp (measurable_fst.prodMk (measurable_fst.add ((qa L1).comp measurable_snd)))).indicator
       hb).comp (measurable_const.prodMk wy)
  · simp only [Set.indicator_of_notMem hwAs,zero_mul,lintegral_zero]
 rw [lintegral_congr_ae hh,lintegral_indicator k1]
lemma x3 {T t:RN} {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) (ht0:0 < t) (htT:t < T)
  {f:RR->RE} (hf:Measurable f) :
  ∫⁻ w in {w:Path | ∀ u:RN,u ≤ T->|w u| ≤ 1},f (w t) ∂P =
   ∫⁻ y in Icc (-1:RR) 1,ofReal (qi (t:RR) 0 y*qc (T:RR) (t:RR) y)*f y:=by
 have h:=zq (T:=T) (s:=0) (r:=t) hB ht0 htT
  (H:=fun _=>1) wv (Φ:=fun _ y=>f y) (hf.comp measurable_snd)
 simp only [one_mul,NNReal.coe_zero,sub_zero] at h;rw [h];have h0:∀ᵐ w ∂P,w 0=0:=hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
 have hA0:{w:Path | ∀ u:RN,u ≤ (0:RN)->|w u| ≤ 1} =ᵐ[P] Set.univ:=by
  filter_upwards [h0] with w hw0
  change (∀ u:RN,u ≤ (0:RN)->|w u| ≤ 1)=True;refine propext (iff_true_intro fun u hu=>?_);rw [le_antisymm hu zero_le,hw0]; norm_num
 rw [Measure.restrict_congr_set hA0,Measure.restrict_univ]
 have h1:(fun w:Path=>∫⁻ y in Icc (-1:RR) 1,
   ofReal (qi (t:RR) (w 0) y*qc (T:RR) (t:RR) y)*f y) =ᵐ[P]
   fun _=>∫⁻ y in Icc (-1:RR) 1,
    ofReal (qi (t:RR) 0 y*qc (T:RR) (t:RR) y)*f y:=by
  filter_upwards [h0] with w hw0
  rw [hw0]
 rw [lintegral_congr_ae h1,lintegral_const,measure_univ,mul_one]
lemma q1 {α β:Type*} [TopologicalSpace α] [MeasurableSpace α]
  [BorelSpace α] [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] [Zero β]
  {f:α->β} {s:Set α} (hf:ContinuousOn f s) (hs:MeasurableSet s) :
  Measurable (s.indicator f):=by
 intro t ht
 have h1:s.indicator f ⁻¹' t =
   (Subtype.val '' ((s.domRestrict f) ⁻¹' t)) ∪ (sᶜ ∩ (fun _:α=>(0:β)) ⁻¹' t):=by
  ext x;by_cases hx:x ∈ s
  · simp only [Set.mem_preimage,Set.indicator_of_mem hx,Set.mem_union,Set.mem_image,
     Set.mem_inter_iff,Set.mem_compl_iff,hx,not_true_eq_false,false_and,or_false]
    constructor
    · intro hfx; exact ⟨⟨x,hx⟩,hfx,rfl⟩
    · rintro ⟨⟨y,hy⟩,hfy,rfl⟩; exact hfy
  · simp [hx]
 rw [h1];have h0:Continuous (s.domRestrict f):=continuousOn_iff_continuous_domRestrict.mp hf;have hm1:MeasurableSet ((s.domRestrict f) ⁻¹' t):=h0.measurable ht
 have hm2:MeasurableSet (Subtype.val '' ((s.domRestrict f) ⁻¹' t)) :=
  (MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr hm1
 exact hm2.union (hs.compl.inter (wv ht))
lemma vo {a:ℕ->RR} {k:ℕ} {C:RR} (_hC:0 ≤ C)
  (ha:∀ n:ℕ,|a n| ≤ C*(ω n) ^ k) {s:RR} (hs:0 < s) (x:RR) :
  Summable (fun n:ℕ=>a n*Real.exp (-eig n*s)*sin (ω n*(x+1))):=by
 refine Summable.of_norm_bounded ((qn k hs).mul_left C) fun n=>?_
 rw [y6,abs_mul,abs_mul,wq (y7 _)];have h1:=ha n;have h2:=Real.abs_sin_le_one (ω n*(x+1));have he:0 ≤ Real.exp (-eig n*s):=ww (y7 _)
 have h3:|a n| * Real.exp (-eig n*s) ≤ C*(ω n) ^ k*Real.exp (-eig n*s) :=
  wu h1 he
 have h4:|a n| * Real.exp (-eig n*s)*|sin (ω n*(x+1))| ≤ |a n| * Real.exp (-eig n*s) :=
  mul_le_of_le_one_right (mul_nonneg (ws _) he) h2
 linarith
lemma zd {a:ℕ->RR} {k:ℕ} {C:RR} (_hC:0 ≤ C)
  (ha:∀ n:ℕ,|a n| ≤ C*(ω n) ^ k) {s:RR} (hs:0 < s) (x:RR) :
  Summable (fun n:ℕ=>a n*Real.exp (-eig n*s)*cos (ω n*(x+1))):=by
 refine Summable.of_norm_bounded ((qn k hs).mul_left C) fun n=>?_
 rw [y6,abs_mul,abs_mul,wq (y7 _)];have h1:=ha n;have h2:=Real.abs_cos_le_one (ω n*(x+1));have he:0 ≤ Real.exp (-eig n*s):=ww (y7 _)
 have h3:|a n| * Real.exp (-eig n*s) ≤ C*(ω n) ^ k*Real.exp (-eig n*s) :=
  wu h1 he
 have h4:|a n| * Real.exp (-eig n*s)*|cos (ω n*(x+1))| ≤ |a n| * Real.exp (-eig n*s) :=
  mul_le_of_le_one_right (mul_nonneg (ws _) he) h2
 linarith
lemma zk {a:ℕ->RR} {k:ℕ} {C:RR} (hC:0 ≤ C)
  (ha:∀ n:ℕ,|a n| ≤ C*(ω n) ^ k) {s:RR} (hs:0 < s) (x:RR) :
  HasDerivAt (fun y:RR=>∑' n:ℕ,a n*Real.exp (-eig n*s)*sin (ω n*(y+1)))
   (∑' n:ℕ,a n*ω n*Real.exp (-eig n*s)*cos (ω n*(x+1))) x:=by
 refine hasDerivAt_tsum
  (g:=fun n y=>a n*Real.exp (-eig n*s)*sin (ω n*(y+1)))
  (g':=fun n y=>a n*ω n*Real.exp (-eig n*s)*cos (ω n*(y+1)))
  (u:=fun n=>C*((ω n) ^ (k+1)*Real.exp (-eig n*s))) (y₀:=0)
  ((qn (k+1) hs).mul_left C)
  (fun n y=>?_) (fun n y=>?_) (vo hC ha hs 0) x
 · have h1:=(yz n y).const_mul (a n*Real.exp (-eig n*s))
   exact h1.congr_deriv (by ring)
 · rw [y6,abs_mul,abs_mul,abs_mul,wq (q7 n),wq (y7 _)]
   have h1:=ha n;have h2:=Real.abs_cos_le_one (ω n*(y+1));have hω:0 ≤ ω n:=ww (q7 n);have he:0 ≤ Real.exp (-eig n*s):=ww (y7 _)
   have h3:|a n| * ω n*Real.exp (-eig n*s) ≤ C*((ω n) ^ (k+1)*Real.exp (-eig n*s)):=by
    rw [← mul_assoc,pow_succ,← mul_assoc];have:|a n| * ω n ≤ C*(ω n) ^ k*ω n:=wu h1 hω
    exact wu this he
   have h4:|a n| * ω n*Real.exp (-eig n*s)*|cos (ω n*(y+1))| ≤
     |a n| * ω n*Real.exp (-eig n*s) :=
    mul_le_of_le_one_right (mul_nonneg (mul_nonneg (ws _) hω) he) h2
   linarith
lemma zm {a:ℕ->RR} {k:ℕ} {C:RR} (hC:0 ≤ C)
  (ha:∀ n:ℕ,|a n| ≤ C*(ω n) ^ k) {s:RR} (hs:0 < s) (x:RR) :
  HasDerivAt (fun y:RR=>∑' n:ℕ,a n*Real.exp (-eig n*s)*cos (ω n*(y+1)))
   (∑' n:ℕ,-(a n*ω n)*Real.exp (-eig n*s)*sin (ω n*(x+1))) x:=by
 refine hasDerivAt_tsum
  (g:=fun n y=>a n*Real.exp (-eig n*s)*cos (ω n*(y+1)))
  (g':=fun n y=>-(a n*ω n)*Real.exp (-eig n*s)*sin (ω n*(y+1)))
  (u:=fun n=>C*((ω n) ^ (k+1)*Real.exp (-eig n*s))) (y₀:=0)
  ((qn (k+1) hs).mul_left C)
  (fun n y=>?_) (fun n y=>?_) (zd hC ha hs 0) x
 · have h1:=(xx n y).const_mul (a n*Real.exp (-eig n*s))
   exact h1.congr_deriv (by unfold φ; ring)
 · rw [y6,abs_mul,abs_mul,abs_neg,abs_mul,wq (q7 n),wq (y7 _)]
   have h1:=ha n;have h2:=Real.abs_sin_le_one (ω n*(y+1));have hω:0 ≤ ω n:=ww (q7 n);have he:0 ≤ Real.exp (-eig n*s):=ww (y7 _)
   have h3:|a n| * ω n*Real.exp (-eig n*s) ≤ C*((ω n) ^ (k+1)*Real.exp (-eig n*s)):=by
    rw [← mul_assoc,pow_succ,← mul_assoc];have:|a n| * ω n ≤ C*(ω n) ^ k*ω n:=wu h1 hω
    exact wu this he
   have h4:|a n| * ω n*Real.exp (-eig n*s)*|sin (ω n*(y+1))| ≤
     |a n| * ω n*Real.exp (-eig n*s) :=
    mul_le_of_le_one_right (mul_nonneg (mul_nonneg (ws _) hω) he) h2
   linarith
lemma zl {a:ℕ->RR} {k:ℕ} {C:RR} (hC:0 ≤ C)
  (ha:∀ n:ℕ,|a n| ≤ C*(ω n) ^ k) {s:RR} (hs:0 < s) (x:RR) :
  HasDerivAt (fun r:RR=>∑' n:ℕ,a n*Real.exp (-eig n*r)*sin (ω n*(x+1)))
   (∑' n:ℕ,-(a n*eig n)*Real.exp (-eig n*s)*sin (ω n*(x+1))) s:=by
 have hs2:0 < s / 2:=by positivity
 refine hasDerivAt_tsum_of_isPreconnected
  (g:=fun n r=>a n*Real.exp (-eig n*r)*sin (ω n*(x+1)))
  (g':=fun n r=>-(a n*eig n)*Real.exp (-eig n*r)*sin (ω n*(x+1)))
  (u:=fun n=>(C / 2)*((ω n) ^ (k+2)*Real.exp (-eig n*(s / 2)))) (y₀:=s)
  ((qn (k+2) hs2).mul_left (C / 2))
  isOpen_Ioi isPreconnected_Ioi (fun n r _=>?_) (fun n r hr=>?_)
  (show s / 2 < s by linarith) (vo hC ha hs x)
  (show s / 2 < s by linarith)
 · have h1:HasDerivAt (fun r:RR=>-eig n*r) (-eig n) r:=by
    simpa using (hasDerivAt_id r).const_mul (-eig n)
   have h2:=(h1.exp.const_mul (a n)).mul_const (sin (ω n*(x+1)));exact h2.congr_deriv (by ring)
 · rw [y6,abs_mul,abs_mul,abs_neg,abs_mul,
    wq (zj n),wq (y7 _)]
   have h1:=ha n;have h2:=Real.abs_sin_le_one (ω n*(x+1))
   have h0:Real.exp (-eig n*r) ≤ Real.exp (-eig n*(s / 2)):=by
    refine Real.exp_le_exp.mpr ?_
    have:=zj n; have hr':s / 2 < r:=hr; nlinarith
   have h5:eig n=(ω n) ^ 2 / 2:=rfl
   have h3:|a n| * eig n*Real.exp (-eig n*r) ≤
     (C / 2)*((ω n) ^ (k+2)*Real.exp (-eig n*(s / 2))):=by
    rw [← mul_assoc]
    have hae:|a n| * eig n ≤ (C / 2)*(ω n) ^ (k+2):=by
     rw [h5,pow_add];have:=wu h1 (show 0 ≤ (ω n) ^ 2 / 2 by positivity)
     linarith
    exact mul_le_mul hae h0 (ww (y7 _))
     (mul_nonneg (by linarith) (pow_nonneg (ww (q7 n)) _))
   have h4:|a n| * eig n*Real.exp (-eig n*r)*|sin (ω n*(x+1))| ≤
     |a n| * eig n*Real.exp (-eig n*r) :=
    mul_le_of_le_one_right (mul_nonneg (mul_nonneg (ws _) (ww (zj n))) (ww (y7 _))) h2
   linarith
lemma v9 {a:ℕ->RR} {k:ℕ} {C:RR} (hC:0 ≤ C)
  (ha:∀ n:ℕ,|a n| ≤ C*(ω n) ^ k) {s0 s:RR} (hs0:0 < s0) (hs:s0 ≤ s) (x:RR) :
  |∑' n:ℕ,a n*Real.exp (-eig n*s)*sin (ω n*(x+1))| ≤
   C*∑' n:ℕ,(ω n) ^ k*Real.exp (-eig n*s0):=by
 have h6:0 < s:=lt_of_lt_of_le hs0 hs;have h7:=vo hC ha h6 x;have h5:=(qn k hs0).mul_left C;have h1:=norm_tsum_le_tsum_norm h7.norm;rw [y6] at h1
 refine le_trans h1 (le_trans (Summable.tsum_le_tsum (fun n=>?_) h7.norm h5)
  (le_of_eq (tsum_mul_left)))
 rw [y6,abs_mul,abs_mul,wq (y7 _)];have h1a:=ha n;have h2:=Real.abs_sin_le_one (ω n*(x+1))
 have h0:Real.exp (-eig n*s) ≤ Real.exp (-eig n*s0):=by
  refine Real.exp_le_exp.mpr ?_; have:=zj n; nlinarith
 have h3:|a n| * Real.exp (-eig n*s) ≤ C*(ω n) ^ k*Real.exp (-eig n*s0) :=
  mul_le_mul h1a h0 (ww (y7 _)) (mul_nonneg hC (pow_nonneg (ww (q7 n)) k))
 have h4:|a n| * Real.exp (-eig n*s)*|sin (ω n*(x+1))| ≤ |a n| * Real.exp (-eig n*s) :=
  mul_le_of_le_one_right (mul_nonneg (ws _) (ww (y7 _))) h2
 linarith
lemma xj {a:ℕ->RR} {k:ℕ} {C:RR} (hC:0 ≤ C)
  (ha:∀ n:ℕ,|a n| ≤ C*(ω n) ^ k) {s0 s:RR} (hs0:0 < s0) (hs:s0 ≤ s) (x:RR) :
  |∑' n:ℕ,a n*Real.exp (-eig n*s)*cos (ω n*(x+1))| ≤
   C*∑' n:ℕ,(ω n) ^ k*Real.exp (-eig n*s0):=by
 have h6:0 < s:=lt_of_lt_of_le hs0 hs;have h7:=zd hC ha h6 x;have h5:=(qn k hs0).mul_left C;have h1:=norm_tsum_le_tsum_norm h7.norm;rw [y6] at h1
 refine le_trans h1 (le_trans (Summable.tsum_le_tsum (fun n=>?_) h7.norm h5)
  (le_of_eq (tsum_mul_left)))
 rw [y6,abs_mul,abs_mul,wq (y7 _)];have h1a:=ha n;have h2:=Real.abs_cos_le_one (ω n*(x+1))
 have h0:Real.exp (-eig n*s) ≤ Real.exp (-eig n*s0):=by
  refine Real.exp_le_exp.mpr ?_; have:=zj n; nlinarith
 have h3:|a n| * Real.exp (-eig n*s) ≤ C*(ω n) ^ k*Real.exp (-eig n*s0) :=
  mul_le_mul h1a h0 (ww (y7 _)) (mul_nonneg hC (pow_nonneg (ww (q7 n)) k))
 have h4:|a n| * Real.exp (-eig n*s)*|cos (ω n*(x+1))| ≤ |a n| * Real.exp (-eig n*s) :=
  mul_le_of_le_one_right (mul_nonneg (ws _) (ww (y7 _))) h2
 linarith
noncomputable def z2 (s x y:RR):RR :=
 ∑' n:ℕ,-(φ n x*eig n)*Real.exp (-eig n*s)*φ n y
noncomputable def xn (s x y:RR):RR :=
 ∑' n:ℕ,(φ n x*ω n)*Real.exp (-eig n*s)*cos (ω n*(y+1))
noncomputable def xc (s x y:RR):RR :=
 ∑' n:ℕ,-(φ n x*ω n*ω n)*Real.exp (-eig n*s)*φ n y
lemma xa (x:RR) (n:ℕ):|φ n x| ≤ 1*(ω n) ^ 0:=by
 simpa using qr n x
lemma v7 (n:ℕ):|(if Even n then 2 / ω n else 0:RR)| ≤ (4 / Real.pi)*(ω n) ^ 0:=by
 rw [pow_zero,mul_one];split_ifs
 · rw [wq (div_pos (by norm_num) (q7 n))]
   unfold ω;have hn1:(1:RR) ≤ (n:RR)+1:=by linarith [Nat.cast_nonneg (α:=RR) n]
   have hpi:0 < Real.pi:=Real.pi_pos;have hge:Real.pi / 2 ≤ ((n:RR)+1)*Real.pi / 2:=by nlinarith
   calc 2 / (((n:RR)+1)*Real.pi / 2) ≤ 2 / (Real.pi / 2) :=
         div_le_div_of_nonneg_left (by norm_num) (by positivity) hge
     _ = 4 / Real.pi:=by field_simp [ne_of_gt hpi]; ring
 · rw [abs_zero]; positivity
lemma yq {s:RR} (hs:0 < s) (x y:RR) :
  HasDerivAt (fun r=>qi r x y) (z2 s x y) s:=by
 have heq:(fun r=>qi r x y) =
   fun r=>∑' n:ℕ,φ n x*Real.exp (-eig n*r)*sin (ω n*(y+1)):=by
  ext r; unfold qi φ; congr 1; ext n; ring
 rw [heq];exact zl zero_le_one (xa x) hs y
lemma xw {s:RR} (hs:0 < s) (x y:RR) :
  HasDerivAt (fun z=>qi s x z) (xn s x y) y:=by
 have heq:(fun z=>qi s x z) =
   fun z=>∑' n:ℕ,φ n x*Real.exp (-eig n*s)*sin (ω n*(z+1)):=by
  ext z; unfold qi φ; congr 1; ext n; ring
 rw [heq];exact zk zero_le_one (xa x) hs y
lemma yn {s:RR} (hs:0 < s) (x y:RR) :
  HasDerivAt (fun z=>xn s x z) (xc s x y) y:=by
 have hbd:∀ n:ℕ,|φ n x*ω n| ≤ 1*(ω n) ^ 1:=by
  intro n; rw [abs_mul,wq (q7 n),pow_one,one_mul];nlinarith [qr n x,q7 n]
 exact zm zero_le_one hbd hs y
lemma y2 (s x y:RR):z2 s x y=(1 / 2)*xc s x y:=by
 unfold z2 xc;rw [← tsum_mul_left];congr 1; ext n; unfold eig; ring
lemma vl {T t:RR} (ht:t < T) (x:RR) :
  HasDerivAt (fun y=>qc T t y) (qk T t x) x:=by
 have hs:0 < T - t:=sub_pos.mpr ht;have h:=zk (show 0 ≤ 4 / Real.pi by positivity) v7 hs x
 refine h.congr_deriv ?_
 unfold qk;congr 1; ext n;split_ifs
 · field_simp [ne_of_gt (q7 n)]
 · ring
lemma vx {T t:RR} (ht:t < T) (x:RR) :
  HasDerivAt (fun y=>qk T t y) (vd T t x) x:=by
 have hs:0 < T - t:=sub_pos.mpr ht
 have hbd:∀ n:ℕ,|(if Even n then (2:RR) else 0)| ≤ 2*(ω n) ^ 0:=by
  intro n; split_ifs <;> simp
 have h:=zm (by norm_num:(0:RR) ≤ 2) hbd hs x
 refine h.congr_deriv ?_
 unfold vd φ;congr 1; ext n;split_ifs <;> ring
lemma yr {T t:RR} (ht:t < T) (x:RR) :
  HasDerivAt (fun r=>qc T r x) (vn T t x) t:=by
 have hs:0 < T - t:=sub_pos.mpr ht;have h1:=zl (show 0 ≤ 4 / Real.pi by positivity) v7 hs x
 have h2:HasDerivAt (fun r:RR=>T - r) (-1) t:=by
  have h3:(fun r:RR=>T - r)=(fun r:RR=>T+(-r)):=by ext r; ring
  rw [h3];exact (hasDerivAt_id t).neg.const_add T
 have h0:=h1.comp t h2
 have heq:(fun r=>qc T r x) =
   (fun s=>∑' n:ℕ,(if Even n then 2 / ω n else 0)*Real.exp (-eig n*s)*sin (ω n*(x+1))) ∘
   (fun r=>T - r):=rfl
 rw [heq];refine h0.congr_deriv ?_
 unfold vn φ;rw [mul_neg_one,← tsum_neg];congr 1; ext n;unfold eig;split_ifs
 · field_simp [ne_of_gt (q7 n)]
 · ring
lemma y3 (T t x:RR):vn T t x+(1 / 2)*vd T t x=0:=by
 unfold vn vd
 have heq:∀ n:ℕ,
   (if Even n then ω n else 0)*Real.exp (-eig n*(T - t))*φ n x +
    (1 / 2)*-((if Even n then 2*ω n else 0)*Real.exp (-eig n*(T - t))*φ n x)=0:=by
  intro n; split_ifs <;> ring
 rw [← tsum_mul_left]
 have h0:(fun n:ℕ=>(1 / 2)*-((if Even n then 2*ω n else 0)*Real.exp (-eig n*(T - t))*φ n x)) =
   fun n=>-((if Even n then ω n else 0)*Real.exp (-eig n*(T - t))*φ n x):=by
  ext n; split_ifs <;> ring
 rw [h0,tsum_neg,add_neg_cancel]
noncomputable def qh (T t x:RR):RR :=
 if t < T/\x ∈ Ioo (-1:RR) 1 then qk T t x / qc T t x else 0
lemma q9 {a:ℕ->RR} {k:ℕ} {C:RR} (hC:0 ≤ C)
  (ha:∀ n:ℕ,|a n| ≤ C*(ω n) ^ k) {s0:RR} (hs0:0 < s0) :
  ContinuousOn (fun p:RR × RR=>∑' n:ℕ,a n*Real.exp (-eig n*p.1)*sin (ω n*(p.2+1)))
   (Ici s0 ×ˢ Set.univ):=by
 have h0:Continuous (fun q:(Ici s0 ×ˢ (Set.univ:Set RR)) =>
   ∑' n:ℕ,a n*Real.exp (-eig n*q.val.1)*sin (ω n*(q.val.2+1))):=by
  refine continuous_tsum (fun n=>by fun_prop) ((qn k hs0).mul_left C) fun n q=>?_
  rw [y6,abs_mul,abs_mul,wq (y7 _)];have h1:=ha n;have h2:=Real.abs_sin_le_one (ω n*(q.val.2+1))
  have h5:Real.exp (-eig n*q.val.1) ≤ Real.exp (-eig n*s0):=by
   refine Real.exp_le_exp.mpr ?_; have:=zj n; have hq1:s0 ≤ q.val.1:=q.2.1; nlinarith
  have h3:|a n| * Real.exp (-eig n*q.val.1) ≤ C*(ω n) ^ k*Real.exp (-eig n*s0) :=
   mul_le_mul h1 h5 (ww (y7 _)) (mul_nonneg hC (pow_nonneg (ww (q7 n)) k))
  have h4:|a n| * Real.exp (-eig n*q.val.1)*|sin (ω n*(q.val.2+1))| ≤
    |a n| * Real.exp (-eig n*q.val.1) :=
   mul_le_of_le_one_right (mul_nonneg (ws _) (ww (y7 _))) h2
  linarith
 exact continuousOn_iff_continuous_domRestrict.mpr h0
lemma zg {a:ℕ->RR} {k:ℕ} {C:RR} (hC:0 ≤ C)
  (ha:∀ n:ℕ,|a n| ≤ C*(ω n) ^ k) {s0:RR} (hs0:0 < s0) :
  ContinuousOn (fun p:RR × RR=>∑' n:ℕ,a n*Real.exp (-eig n*p.1)*cos (ω n*(p.2+1)))
   (Ici s0 ×ˢ Set.univ):=by
 have h0:Continuous (fun q:(Ici s0 ×ˢ (Set.univ:Set RR)) =>
   ∑' n:ℕ,a n*Real.exp (-eig n*q.val.1)*cos (ω n*(q.val.2+1))):=by
  refine continuous_tsum (fun n=>by fun_prop) ((qn k hs0).mul_left C) fun n q=>?_
  rw [y6,abs_mul,abs_mul,wq (y7 _)];have h1:=ha n;have h2:=Real.abs_cos_le_one (ω n*(q.val.2+1))
  have h5:Real.exp (-eig n*q.val.1) ≤ Real.exp (-eig n*s0):=by
   refine Real.exp_le_exp.mpr ?_; have:=zj n; have hq1:s0 ≤ q.val.1:=q.2.1; nlinarith
  have h3:|a n| * Real.exp (-eig n*q.val.1) ≤ C*(ω n) ^ k*Real.exp (-eig n*s0) :=
   mul_le_mul h1 h5 (ww (y7 _)) (mul_nonneg hC (pow_nonneg (ww (q7 n)) k))
  have h4:|a n| * Real.exp (-eig n*q.val.1)*|cos (ω n*(q.val.2+1))| ≤
    |a n| * Real.exp (-eig n*q.val.1) :=
   mul_le_of_le_one_right (mul_nonneg (ws _) (ww (y7 _))) h2
  linarith
 exact continuousOn_iff_continuous_domRestrict.mpr h0
lemma q6 (T:RR) :
  ContinuousOn (fun p:RR × RR=>qc T p.1 p.2) (Iio T ×ˢ Set.univ):=by
 rw [continuousOn_iff_continuous_domRestrict,continuous_iff_continuousAt];rintro ⟨⟨t,x⟩,ht,_⟩;have ht':t < T:=ht;have h2:0 < (T - t) / 2:=by linarith
 have h0:=q9 (show 0 ≤ 4 / Real.pi by positivity) v7 h2
 let mapF:(Iio T ×ˢ (Set.univ:Set RR))->RR × RR:=fun q=>(T - q.val.1,q.val.2);have h3:(T - t,x) ∈ Ioi ((T - t) / 2) ×ˢ (Set.univ:Set RR):=⟨show (T - t) / 2 < T - t by linarith,trivial⟩
 have h1:Ioi ((T - t) / 2) ×ˢ (Set.univ:Set RR) ⊆ Ici ((T - t) / 2) ×ˢ (Set.univ:Set RR) :=
  Set.prod_mono Ioi_subset_Ici_self subset_rfl
 have hca:ContinuousAt (fun p:RR × RR=>∑' n:ℕ,(if Even n then 2 / ω n else 0) *
   Real.exp (-eig n*p.1)*sin (ω n*(p.2+1))) (T - t,x) :=
  (h0.mono h1).continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds h3)
 have h4:ContinuousAt mapF ⟨(t,x),ht,trivial⟩ :=
  (by dsimp [mapF]; fun_prop:Continuous mapF).continuousAt
 exact ContinuousAt.comp (f:=mapF) hca h4
lemma q2 (T:RR) :
  ContinuousOn (fun p:RR × RR=>qk T p.1 p.2) (Iio T ×ˢ Set.univ):=by
 rw [continuousOn_iff_continuous_domRestrict,continuous_iff_continuousAt];rintro ⟨⟨t,x⟩,ht,_⟩;have ht':t < T:=ht;have h2:0 < (T - t) / 2:=by linarith
 have hbd:∀ n:ℕ,|(if Even n then (2:RR) else 0)| ≤ 2*(ω n) ^ 0:=fun n=>by split_ifs <;> simp
 have h0:=zg (by norm_num:(0:RR) ≤ 2) hbd h2
 let mapF:(Iio T ×ˢ (Set.univ:Set RR))->RR × RR:=fun q=>(T - q.val.1,q.val.2);have h3:(T - t,x) ∈ Ioi ((T - t) / 2) ×ˢ (Set.univ:Set RR):=⟨show (T - t) / 2 < T - t by linarith,trivial⟩
 have h1:Ioi ((T - t) / 2) ×ˢ (Set.univ:Set RR) ⊆ Ici ((T - t) / 2) ×ˢ (Set.univ:Set RR) :=
  Set.prod_mono Ioi_subset_Ici_self subset_rfl
 have hca:ContinuousAt (fun p:RR × RR=>∑' n:ℕ,(if Even n then (2:RR) else 0) *
   Real.exp (-eig n*p.1)*cos (ω n*(p.2+1))) (T - t,x) :=
  (h0.mono h1).continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds h3)
 have h4:ContinuousAt mapF ⟨(t,x),ht,trivial⟩ :=
  (by dsimp [mapF]; fun_prop:Continuous mapF).continuousAt
 exact ContinuousAt.comp (f:=mapF) hca h4
lemma yw :
  ContinuousOn (fun p:RR × RR=>qi p.1 0 p.2) (Ioi 0 ×ˢ Set.univ):=by
 rw [continuousOn_iff_continuous_domRestrict,continuous_iff_continuousAt];rintro ⟨⟨s,y⟩,hs,_⟩;have hs':(0:RR) < s:=hs;have h2:0 < s / 2:=by linarith
 have h0:=q9 zero_le_one (xa 0) h2;have h3:(s,y) ∈ Ioi (s / 2) ×ˢ (Set.univ:Set RR):=⟨show s / 2 < s by linarith,trivial⟩
 have h1:Ioi (s / 2) ×ˢ (Set.univ:Set RR) ⊆ Ici (s / 2) ×ˢ (Set.univ:Set RR) :=
  Set.prod_mono Ioi_subset_Ici_self subset_rfl
 have hca:ContinuousAt (fun p:RR × RR=>∑' n:ℕ,φ n 0*Real.exp (-eig n*p.1)*sin (ω n*(p.2+1))) (s,y) :=
  (h0.mono h1).continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds h3)
 have heq:(fun p:RR × RR=>qi p.1 0 p.2) =
   fun p=>∑' n:ℕ,φ n 0*Real.exp (-eig n*p.1)*sin (ω n*(p.2+1)):=by
  ext p; unfold qi φ; congr 1; ext n; ring
 have h5:ContinuousAt (fun p:RR × RR=>qi p.1 0 p.2) (s,y):=heq ▸ hca
 have h4:ContinuousAt (Subtype.val:(Ioi (0:RR) ×ˢ (Set.univ:Set RR))->RR × RR) ⟨(s,y),hs,trivial⟩ :=
  continuous_subtype_val.continuousAt
 exact ContinuousAt.comp (f:=Subtype.val) h5 h4
lemma q0 (T:RR):Measurable (fun p:RR × RR=>qh T p.1 p.2):=by
 have h3:MeasurableSet (Iio T ×ˢ Ioo (-1:RR) 1):=measurableSet_Iio.prod wf
 have heq:(fun p:RR × RR=>qh T p.1 p.2) =
   (Iio T ×ˢ Ioo (-1:RR) 1).indicator (fun p=>qk T p.1 p.2 / qc T p.1 p.2):=by
  ext p; simp [qh,Set.indicator,Set.mem_prod]
 rw [heq];have h2:Iio T ×ˢ Ioo (-1:RR) 1 ⊆ Iio T ×ˢ Set.univ:=Set.prod_mono subset_rfl (subset_univ _)
 have h1:ContinuousOn (fun p:RR × RR=>qk T p.1 p.2) (Iio T ×ˢ Ioo (-1:RR) 1) :=
  (q2 T).mono h2
 have h0:ContinuousOn (fun p:RR × RR=>qc T p.1 p.2) (Iio T ×ˢ Ioo (-1:RR) 1) :=
  (q6 T).mono h2
 have hm1:Measurable ((Iio T ×ˢ Ioo (-1:RR) 1).indicator (fun p:RR × RR=>qk T p.1 p.2)) :=
  q1 h1 h3
 have hm2:Measurable ((Iio T ×ˢ Ioo (-1:RR) 1).indicator (fun p:RR × RR=>qc T p.1 p.2)) :=
  q1 h0 h3
 have h4:(Iio T ×ˢ Ioo (-1:RR) 1).indicator (fun p:RR × RR=>qk T p.1 p.2 / qc T p.1 p.2) =
   fun p=>((Iio T ×ˢ Ioo (-1:RR) 1).indicator (fun p:RR × RR=>qk T p.1 p.2) p) /
    ((Iio T ×ˢ Ioo (-1:RR) 1).indicator (fun p:RR × RR=>qc T p.1 p.2) p):=by
  ext p; by_cases hp:p ∈ Iio T ×ˢ Ioo (-1:RR) 1 <;> simp [hp]
 rw [h4];exact hm1.div hm2
noncomputable def yk (T ε t:RR):RR :=
 ∫ x in (-1:RR)..1,qi t 0 x*qc T t x*log (qc T t x+ε)
noncomputable def qu (T ε t:RR):RR :=
 (1 / 2:RR)*∫ x in (-1:RR)..1,
  qi t 0 x*(qk T t x) ^ 2*((qc T t x+2*ε) / (qc T t x+ε) ^ 2)
lemma qf {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) {T t:RR} (ht:t < T)
  {x:RR} (hx:x ∈ Icc (-1:RR) 1):0 ≤ qc T t x/\qc T t x ≤ 1:=by
 by_cases h1:x=-1
 · subst h1; rw [x7]; exact ⟨le_refl 0,zero_le_one⟩
 · by_cases h2:x=1
   · subst h2; rw [yv]; exact ⟨le_refl 0,zero_le_one⟩
   · have hx':x ∈ Ioo (-1:RR) 1:=⟨lt_of_le_of_ne hx.1 (Ne.symm h1),lt_of_le_of_ne hx.2 h2⟩
     have h:=qs hB ht hx';exact ⟨ww h.1,h.2⟩
lemma yt {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) {T ε t:RR} (ht0:0 < t) (htT:t < T) (hε:0 < ε) :
  HasDerivAt (yk T ε) (qu T ε t) t:=by
 let s:Set RR:=Ioo (t / 2) ((t+T) / 2);have h9:s ∈ 𝓝 t:=isOpen_Ioo.mem_nhds ⟨by linarith,by linarith⟩
 let F:RR->RR->RR:=fun r x=>qi r 0 x*qc T r x*log (qc T r x+ε)
 let F':RR->RR->RR:=fun r x =>
  z2 r 0 x*qc T r x*log (qc T r x+ε) +
  qi r 0 x*vn T r x*log (qc T r x+ε) +
  qi r 0 x*qc T r x*(vn T r x / (qc T r x+ε))
 have hi:∀ x ∈ Icc (-1:RR) 1,∀ r ∈ s,HasDerivAt (fun u=>F u x) (F' r x) r:=by
  intro x hx r hr;have hr0:0 < r:=by linarith [hr.1]
  have hrT:r < T:=by linarith [hr.2]
  have hp:=yq hr0 0 x;have hh:=yr hrT x;have hnn:=(qf hB hrT hx).1;have k6:qc T r x+ε ≠ 0:=by linarith
  have k7:HasDerivAt (fun u=>log (qc T u x+ε)) (vn T r x / (qc T r x+ε)) r :=
   (hh.add_const ε).log k6
  have hw:=(hp.mul hh).mul k7;exact hw.congr_deriv (by dsimp only [Pi.mul_apply,F']; ring)
 have ht:∃ B:RR,∀ x ∈ Icc (-1:RR) 1,∀ r ∈ s,|F' r x| ≤ B:=by
  have hs1:0 < t / 2:=by positivity
  have hs2:0 < (T - t) / 2:=by linarith
  let Bp:=1*∑' n:ℕ,(ω n) ^ 0*Real.exp (-eig n*(t / 2));let Bps:=(1 / 2)*∑' n:ℕ,(ω n) ^ 2*Real.exp (-eig n*(t / 2));let Bht:=1*∑' n:ℕ,(ω n) ^ 1*Real.exp (-eig n*((T - t) / 2));let Blog:=max |log ε| |log (1+ε)|
  refine ⟨Bps*1*Blog+Bp*Bht*Blog+Bp*1*(Bht / ε),fun x hx r hr=>?_⟩
  have hr0:t / 2 ≤ r:=ww hr.1;have hrT:(T - t) / 2 ≤ T - r:=by linarith [hr.2]
  have hu:r < T:=by linarith [hr.2]
  have hm:|qi r 0 x| ≤ Bp:=by
   have heq:qi r 0 x=∑' n:ℕ,φ n 0*Real.exp (-eig n*r)*sin (ω n*(x+1)):=by
    unfold qi φ; congr 1; ext n; ring
   rw [heq];exact v9 zero_le_one (xa 0) hs1 hr0 x
  have hq:|z2 r 0 x| ≤ Bps:=by
   have h3:∀ n:ℕ,|-(φ n 0*eig n)| ≤ (1 / 2)*(ω n) ^ 2:=by
    intro n; rw [abs_neg,abs_mul,wq (zj n)]; unfold eig;have:=qr n 0; have:0 ≤ (ω n) ^ 2 / 2:=by positivity
    nlinarith
   exact v9 (by positivity) h3 hs1 hr0 x
  have hf:|vn T r x| ≤ Bht:=by
   have h3:∀ n:ℕ,|(if Even n then ω n else 0:RR)| ≤ 1*(ω n) ^ 1:=by
    intro n; split_ifs
    · rw [wq (q7 n),pow_one,one_mul]
    · rw [abs_zero,pow_one,one_mul]; exact ww (q7 n)
   exact v9 zero_le_one h3 hs2 hrT x
  have h0:=qf hB hu hx
  have ha:|log (qc T r x+ε)| ≤ Blog:=by
   have h1:log ε ≤ log (qc T r x+ε) :=
    Real.log_le_log hε (by linarith [h0.1])
   have h2:log (qc T r x+ε) ≤ log (1+ε) :=
    Real.log_le_log (by linarith [h0.1]) (by linarith [h0.2])
   rw [abs_le]
   exact ⟨by linarith [neg_le_abs (log ε),le_max_left |log ε| |log (1+ε)|],
       by linarith [le_abs_self (log (1+ε)),le_max_right |log ε| |log (1+ε)|]⟩
  have hj:0 ≤ Bp:=by positivity
  have hk:0 ≤ Bps:=by positivity
  have hl:0 ≤ Bht :=
   mul_nonneg zero_le_one (tsum_nonneg fun n=>mul_nonneg (pow_nonneg (ww (q7 n)) 1) (ww (y7 _)))
  have k5:0 ≤ Blog:=le_trans (ws _) (le_max_left _ _);dsimp only [F']
  have ht1:|z2 r 0 x*qc T r x*log (qc T r x+ε)| ≤ Bps*1*Blog:=by
   rw [abs_mul,abs_mul,wp h0.1];exact mul_le_mul (mul_le_mul hq h0.2 h0.1 hk) ha (ws _) (by positivity)
  have ht2:|qi r 0 x*vn T r x*log (qc T r x+ε)| ≤ Bp*Bht*Blog:=by
   rw [abs_mul,abs_mul];exact mul_le_mul (mul_le_mul hm hf (ws _) hj) ha (ws _) (by positivity)
  have ht3:|qi r 0 x*qc T r x*(vn T r x / (qc T r x+ε))| ≤ Bp*1*(Bht / ε):=by
   rw [abs_mul,abs_mul,abs_div,wp h0.1,wq (show 0 < qc T r x+ε by linarith [h0.1])]
   have k8:|vn T r x| / (qc T r x+ε) ≤ Bht / ε :=
    calc |vn T r x| / (qc T r x+ε) ≤ Bht / (qc T r x+ε) :=
          div_le_div_of_nonneg_right hf (by linarith [h0.1])
      _ ≤ Bht / ε:=div_le_div_of_nonneg_left hl hε (by linarith [h0.1])
   exact mul_le_mul (mul_le_mul hm h0.2 h0.1 hj) k8
    (div_nonneg (ws _) (by linarith [h0.1])) (by positivity)
  calc |z2 r 0 x*qc T r x*log (qc T r x+ε) +
          qi r 0 x*vn T r x*log (qc T r x+ε) +
          qi r 0 x*qc T r x*(vn T r x / (qc T r x+ε))|
      ≤ |z2 r 0 x*qc T r x*log (qc T r x+ε) +
          qi r 0 x*vn T r x*log (qc T r x+ε)| +
        |qi r 0 x*qc T r x*(vn T r x / (qc T r x+ε))|:=abs_add_le _ _
    _ ≤ |z2 r 0 x*qc T r x*log (qc T r x+ε)| +
        |qi r 0 x*vn T r x*log (qc T r x+ε)| +
        |qi r 0 x*qc T r x*(vn T r x / (qc T r x+ε))|:=by
          linarith [abs_add_le (z2 r 0 x*qc T r x*log (qc T r x+ε))
            (qi r 0 x*vn T r x*log (qc T r x+ε))]
    _ ≤ Bps*1*Blog+Bp*Bht*Blog+Bp*1*(Bht / ε):=by linarith
 obtain ⟨B,hB_bd⟩:=ht
 have hb:∀ r ∈ s,ContinuousOn (F r) (Icc (-1:RR) 1):=by
  intro r hr;have hr0:0 < r:=by linarith [hr.1]
  have hrT:r < T:=by linarith [hr.2]
  refine ((qg hr0 0).continuousOn.mul (qd hrT).continuousOn).mul ?_
  refine ContinuousOn.log ((qd hrT).continuousOn.add continuousOn_const) ?_
  intro x hx; linarith [(qf hB hrT hx).1]
 have hg:ContinuousOn (F' t) (Icc (-1:RR) 1):=by
  have hv:Continuous (fun x=>z2 t 0 x):=by
   have h3:∀ n:ℕ,|-(φ n 0*eig n)| ≤ (1 / 2)*(ω n) ^ 2:=by
    intro n; rw [abs_neg,abs_mul,wq (zj n)]; unfold eig;have h1:=qr n 0; have h2:0 ≤ (ω n) ^ 2 / 2:=by positivity
    nlinarith
   have hc:=q9 (by positivity) h3 (show 0 < t / 2 by positivity)
   exact hc.comp_continuous (continuous_const.prodMk w0) fun _=>⟨show t / 2 ≤ t by linarith,trivial⟩
  have hn:Continuous (fun x=>vn T t x):=by
   have h3:∀ n:ℕ,|(if Even n then ω n else 0:RR)| ≤ 1*(ω n) ^ 1:=by
    intro n; split_ifs
    · rw [wq (q7 n),pow_one,one_mul]
    · rw [abs_zero,pow_one,one_mul]; exact ww (q7 n)
   have hc:=q9 zero_le_one h3 (show 0 < (T - t) / 2 by linarith)
   exact hc.comp_continuous (continuous_const.prodMk w0) fun _=>⟨show (T - t) / 2 ≤ T - t by linarith,trivial⟩
  have h6:ContinuousOn (fun x=>log (qc T t x+ε)) (Icc (-1:RR) 1) :=
   ContinuousOn.log ((qd htT).continuousOn.add continuousOn_const)
    fun x hx=>ne_of_gt (by linarith [(qf hB htT hx).1])
  have hs:ContinuousOn (fun x=>vn T t x / (qc T t x+ε)) (Icc (-1:RR) 1) :=
   hn.continuousOn.div ((qd htT).continuousOn.add continuousOn_const)
    fun x hx=>ne_of_gt (by linarith [(qf hB htT hx).1])
  exact (((hv.continuousOn.mul (qd htT).continuousOn).mul h6).add
   (((qg ht0 0).continuousOn.mul hn.continuousOn).mul h6)).add
   (((qg ht0 0).continuousOn.mul (qd htT).continuousOn).mul hs)
 have hy:=(intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
  (μ:=volume) (a:=(-1:RR)) (b:=1) (F:=F) (F':=F') (bound:=fun _=>B)
  h9
  (Filter.Eventually.mono h9 fun r hr=>by
   have ho:Set.uIoc (-1:RR) 1 ⊆ Icc (-1:RR) 1:=by
    rw [Set.uIoc_of_le (by norm_num)]; exact Ioc_subset_Icc_self
   exact ((hb r hr).mono ho).aestronglyMeasurable measurableSet_uIoc)
  ((hb t ⟨by linarith,by linarith⟩).intervalIntegrable_of_Icc (by norm_num))
  (by
   have ho:Set.uIoc (-1:RR) 1 ⊆ Icc (-1:RR) 1:=by
    rw [Set.uIoc_of_le (by norm_num)]; exact Ioc_subset_Icc_self
   exact (hg.mono ho).aestronglyMeasurable measurableSet_uIoc)
  (wa fun x hx r hr=>by
   rw [y6];rw [Set.uIoc_of_le (by norm_num)] at hx
   exact hB_bd x ⟨ww hx.1,hx.2⟩ r hr)
  intervalIntegrable_const
  (wa fun x hx r hr=>by
   rw [Set.uIoc_of_le (by norm_num)] at hx
   exact hi x ⟨ww hx.1,hx.2⟩ r hr)).2
 refine hy.congr_deriv ?_
 have h8:∀ x:RR,F' t x =
   (1 / 2:RR)*(log (qc T t x+ε)*(xc t 0 x*qc T t x - qi t 0 x*vd T t x) -
    (qi t 0 x*qc T t x / (qc T t x+ε))*vd T t x):=by
  intro x;dsimp only [F'];have hp:=y2 t 0 x;have hh:=y3 T t x;have hht:vn T t x=-(1 / 2)*vd T t x:=by linarith
  rw [hp,hht]; ring
 simp_rw [h8];rw [intervalIntegral.integral_const_mul];unfold qu;congr 1
 have he:Continuous (fun x=>xn t 0 x):=by
  have hbd:∀ n:ℕ,|φ n 0*ω n| ≤ 1*(ω n) ^ 1:=by
   intro n; rw [abs_mul,wq (q7 n),pow_one,one_mul];nlinarith [qr n 0,q7 n]
  exact (zg zero_le_one hbd (show 0 < t / 2 by positivity)).comp_continuous
   (continuous_const.prodMk w0) fun _=>⟨show t / 2 ≤ t by linarith,trivial⟩
 have hd:Continuous (fun x=>xc t 0 x):=by
  have hbd:∀ n:ℕ,|-(φ n 0*ω n*ω n)| ≤ 1*(ω n) ^ 2:=by
   intro n; rw [abs_neg,abs_mul,abs_mul,wq (q7 n),sq,one_mul];have h1:=qr n 0;have h2:|φ n 0| * ω n ≤ ω n:=by nlinarith [q7 n]
   nlinarith [q7 n]
  exact (q9 zero_le_one hbd (show 0 < t / 2 by positivity)).comp_continuous
   (continuous_const.prodMk w0) fun _=>⟨show t / 2 ≤ t by linarith,trivial⟩
 have h5:Continuous (fun x=>qk T t x) :=
  (q2 T).comp_continuous (continuous_const.prodMk w0) fun _=>⟨htT,trivial⟩
 have h7:Continuous (fun x=>vd T t x):=by
  have hbd:∀ n:ℕ,|-(if Even n then 2*ω n else 0:RR)| ≤ 2*(ω n) ^ 1:=by
   intro n; split_ifs
   · rw [abs_neg,wq (by have:=q7 n; positivity),pow_one]
   · rw [neg_zero,abs_zero,pow_one]; have:=q7 n; positivity
  have heq:(fun x=>vd T t x)=fun x =>
    ∑' n:ℕ,-(if Even n then 2*ω n else 0:RR)*Real.exp (-eig n*(T - t))*sin (ω n*(x+1)):=by
   ext x; unfold vd φ; congr 1; ext n; ring
  rw [heq]
  exact (q9 (by norm_num:(0:RR) ≤ 2) hbd (show 0 < (T - t) / 2 by linarith)).comp_continuous
   (continuous_const.prodMk w0) fun _=>⟨show (T - t) / 2 ≤ T - t by linarith,trivial⟩
 have h6:ContinuousOn (fun x=>log (qc T t x+ε)) (Icc (-1:RR) 1) :=
  ContinuousOn.log ((qd htT).continuousOn.add continuousOn_const)
   fun x hx=>ne_of_gt (by linarith [(qf hB htT hx).1])
 have h4:∀ x ∈ Set.uIcc (-1:RR) 1,qc T t x+ε ≠ 0:=by
  intro x hx;rw [Set.uIcc_of_le (by norm_num)] at hx
  exact ne_of_gt (by linarith [(qf hB htT hx).1])
 have k4 :
   ∫ x in (-1:RR)..1,log (qc T t x+ε)*(xc t 0 x*qc T t x - qi t 0 x*vd T t x) =
    -∫ x in (-1:RR)..1,(qk T t x / (qc T t x+ε)) *
     (xn t 0 x*qc T t x - qi t 0 x*qk T t x):=by
  have h1:=intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=(-1:RR)) (b:=1)
   (u:=fun x=>log (qc T t x+ε))
   (v:=fun x=>xn t 0 x*qc T t x - qi t 0 x*qk T t x)
   (u':=fun x=>qk T t x / (qc T t x+ε))
   (v':=fun x=>xc t 0 x*qc T t x - qi t 0 x*vd T t x)
   (fun x hx=>((vl htT x).add_const ε).log (h4 x hx))
   (fun x _=>((yn ht0 0 x).mul (vl htT x) |>.sub
    ((xw ht0 0 x).mul (vx htT x))).congr_deriv (by ring))
   ((h5.continuousOn.div ((qd htT).continuousOn.add continuousOn_const)
    fun x hx=>by dsimp only [Pi.add_apply]; exact ne_of_gt (by linarith [(qf hB htT hx).1])).intervalIntegrable_of_Icc (by norm_num))
   (((hd.mul (qd htT)).sub ((qg ht0 0).mul h7)).intervalIntegrable _ _)
  simp only [yv,x7,xp,zv,mul_zero,zero_mul,
   sub_zero,zero_sub] at h1
  exact h1
 have k3 :
   ∫ x in (-1:RR)..1,(qi t 0 x*qc T t x / (qc T t x+ε))*vd T t x =
    -∫ x in (-1:RR)..1,
     (xn t 0 x*qc T t x / (qc T t x+ε) +
      qi t 0 x*ε*qk T t x / (qc T t x+ε) ^ 2)*qk T t x:=by
  have h2:=intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=(-1:RR)) (b:=1)
   (u:=fun x=>qi t 0 x*qc T t x / (qc T t x+ε))
   (v:=fun x=>qk T t x)
   (u':=fun x=>xn t 0 x*qc T t x / (qc T t x+ε) +
    qi t 0 x*ε*qk T t x / (qc T t x+ε) ^ 2)
   (v':=fun x=>vd T t x)
   (fun x hx=>(((xw ht0 0 x).mul (vl htT x)).div
    ((vl htT x).add_const ε) (h4 x hx)).congr_deriv (by
     dsimp only [Pi.mul_apply]; have hne:=h4 x hx; field_simp [hne]; ring))
   (fun x _=>vx htT x)
   ((((he.continuousOn.mul (qd htT).continuousOn).div
     ((qd htT).continuousOn.add continuousOn_const)
     fun x hx=>by dsimp only [Pi.add_apply]; exact ne_of_gt (by linarith [(qf hB htT hx).1])).add
    ((((qg ht0 0).continuousOn.mul continuousOn_const).mul h5.continuousOn).div
     (((qd htT).continuousOn.add continuousOn_const).pow 2)
     fun x hx=>pow_ne_zero 2 (by dsimp only [Pi.add_apply]; exact ne_of_gt (by linarith [(qf hB htT hx).1])))).intervalIntegrable_of_Icc (by norm_num))
   (h7.intervalIntegrable _ _)
  simp only [yv,x7,xp,zv,mul_zero,zero_div,
   zero_mul,sub_zero,zero_sub] at h2
  exact h2
 have k2:IntervalIntegrable
   (fun x=>log (qc T t x+ε)*(xc t 0 x*qc T t x - qi t 0 x*vd T t x))
   volume (-1) 1 :=
  (h6.mul ((hd.mul (qd htT)).sub ((qg ht0 0).mul h7)).continuousOn).intervalIntegrable_of_Icc (by norm_num)
 have k1:IntervalIntegrable
   (fun x=>(qi t 0 x*qc T t x / (qc T t x+ε))*vd T t x)
   volume (-1) 1 :=
  ((((qg ht0 0).continuousOn.mul (qd htT).continuousOn).div
   ((qd htT).continuousOn.add continuousOn_const)
   fun x hx=>by dsimp only [Pi.add_apply]; exact ne_of_gt (by linarith [(qf hB htT hx).1])).mul h7.continuousOn).intervalIntegrable_of_Icc (by norm_num)
 rw [intervalIntegral.integral_sub k2 k1,k4,k3,sub_neg_eq_add]
 have k0:IntervalIntegrable
   (fun x=>(qk T t x / (qc T t x+ε))*(xn t 0 x*qc T t x - qi t 0 x*qk T t x))
   volume (-1) 1 :=
  ((h5.continuousOn.div ((qd htT).continuousOn.add continuousOn_const)
   fun x hx=>by dsimp only [Pi.add_apply]; exact ne_of_gt (by linarith [(qf hB htT hx).1])).mul
   ((he.mul (qd htT)).sub ((qg ht0 0).mul h5)).continuousOn).intervalIntegrable_of_Icc (by norm_num)
 have hz:IntervalIntegrable
   (fun x=>(xn t 0 x*qc T t x / (qc T t x+ε) +
    qi t 0 x*ε*qk T t x / (qc T t x+ε) ^ 2)*qk T t x)
   volume (-1) 1 :=
  ((((he.continuousOn.mul (qd htT).continuousOn).div
    ((qd htT).continuousOn.add continuousOn_const)
    fun x hx=>by dsimp only [Pi.add_apply]; exact ne_of_gt (by linarith [(qf hB htT hx).1])).add
   ((((qg ht0 0).continuousOn.mul continuousOn_const).mul h5.continuousOn).div
    (((qd htT).continuousOn.add continuousOn_const).pow 2)
    fun x hx=>pow_ne_zero 2 (by dsimp only [Pi.add_apply]; exact ne_of_gt (by linarith [(qf hB htT hx).1])))).mul
   h5.continuousOn).intervalIntegrable_of_Icc (by norm_num)
 rw [neg_add_eq_sub,← intervalIntegral.integral_sub hz k0];refine intervalIntegral.integral_congr fun x hx=>?_
 have hne:=h4 x hx;field_simp [hne]
 ring
lemma zs {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) {T t1 t2 ε:RR} (ht1:0 < t1) (ht2:t2 < T) (hε:0 < ε) :
  ContinuousOn (qu T ε) (Icc t1 t2):=by
 have h0:ContinuousOn
   (fun p:RR × RR=>qi p.1 0 p.2*(qk T p.1 p.2) ^ 2 *
    ((qc T p.1 p.2+2*ε) / (qc T p.1 p.2+ε) ^ 2))
   (Icc t1 t2 ×ˢ Icc (-1:RR) 1):=by
  have hp:ContinuousOn (fun p:RR × RR=>qi p.1 0 p.2) (Icc t1 t2 ×ˢ Icc (-1:RR) 1) :=
   yw.mono (Set.prod_mono (fun (t:RR) (ht:t ∈ Icc t1 t2)=>lt_of_lt_of_le ht1 ht.1) (subset_univ _))
  have hh:ContinuousOn (fun p:RR × RR=>qc T p.1 p.2) (Icc t1 t2 ×ˢ Icc (-1:RR) 1) :=
   (q6 T).mono (Set.prod_mono (fun (t:RR) (ht:t ∈ Icc t1 t2)=>lt_of_le_of_lt ht.2 ht2) (subset_univ _))
  have hhx:ContinuousOn (fun p:RR × RR=>qk T p.1 p.2) (Icc t1 t2 ×ˢ Icc (-1:RR) 1) :=
   (q2 T).mono (Set.prod_mono (fun (t:RR) (ht:t ∈ Icc t1 t2)=>lt_of_le_of_lt ht.2 ht2) (subset_univ _))
  refine (hp.mul (hhx.pow 2)).mul ((hh.add continuousOn_const).div ((hh.add continuousOn_const).pow 2) ?_);rintro ⟨t,x⟩ ⟨ht,hx⟩;exact pow_ne_zero 2 (ne_of_gt (by linarith [(qf hB (lt_of_le_of_lt ht.2 ht2) hx).1]))
 unfold qu;refine continuousOn_const.mul ?_
 rw [continuousOn_iff_continuous_domRestrict,continuous_iff_continuousAt];intro ⟨t,ht⟩;have huc:=(isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous h0;rw [Metric.uniformContinuousOn_iff] at huc;rw [Metric.continuousAt_iff];intro η hη;obtain ⟨δ,hδ_pos,hδ⟩:=huc (η / 3) (by positivity)
 refine ⟨δ,hδ_pos,fun ⟨r,hr⟩ hdist=>?_⟩
 change dist (∫ x in (-1:RR)..1,qi r 0 x*(qk T r x) ^ 2 *
  ((qc T r x+2*ε) / (qc T r x+ε) ^ 2))
  (∫ x in (-1:RR)..1,qi t 0 x*(qk T t x) ^ 2 *
  ((qc T t x+2*ε) / (qc T t x+ε) ^ 2)) < η
 rw [wo]
 have h3:IntervalIntegrable
   (fun x=>qi r 0 x*(qk T r x) ^ 2 *
    ((qc T r x+2*ε) / (qc T r x+ε) ^ 2)) volume (-1) 1 :=
  (h0.comp (continuous_const.prodMk w0).continuousOn
   fun x hx=>⟨hr,hx⟩).intervalIntegrable_of_Icc (by norm_num)
 have h2:IntervalIntegrable
   (fun x=>qi t 0 x*(qk T t x) ^ 2 *
    ((qc T t x+2*ε) / (qc T t x+ε) ^ 2)) volume (-1) 1 :=
  (h0.comp (continuous_const.prodMk w0).continuousOn
   fun x hx=>⟨ht,hx⟩).intervalIntegrable_of_Icc (by norm_num)
 rw [← intervalIntegral.integral_sub h3 h2,
  wb (by norm_num:(-1:RR) ≤ 1)]
 let D:RR->RR:=fun x=>qi r 0 x*(qk T r x) ^ 2 *
  ((qc T r x+2*ε) / (qc T r x+ε) ^ 2) -
  qi t 0 x*(qk T t x) ^ 2 *
  ((qc T t x+2*ε) / (qc T t x+ε) ^ 2)
 have h1:IntegrableOn D (Ioc (-1:RR) 1) volume :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp (h3.sub h2)
 calc |∫ x in Ioc (-1:RR) 1,D x|
     ≤ ∫ x in Ioc (-1:RR) 1,|D x|:=by
       simpa [y6] using norm_integral_le_integral_norm (μ:=volume.restrict (Ioc (-1:RR) 1)) (f:=D)
   _ ≤ ∫ _x in Ioc (-1:RR) 1,(η / 3):=by
       refine setIntegral_mono_on h1.norm (integrableOn_const (hs:=w2.ne))
         wc fun x hx=>?_
       have h5:dist r t < δ:=hdist;have h4:dist (r,x) (t,x) < δ:=by simpa [Prod.dist_eq] using h5
       have:=hδ (r,x) ⟨hr,⟨ww hx.1,hx.2⟩⟩ (t,x) ⟨ht,⟨ww hx.1,hx.2⟩⟩ h4
       rw [wo] at this; exact ww this
   _ = 2*(η / 3):=by
       rw [setIntegral_const,Measure.real,Real.volume_Ioc,
         show (1:RR) - (-1)=2 by norm_num,wi (by norm_num),smul_eq_mul]
   _ < η:=by linarith
lemma xm {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) {T:RN} (hT:0 < T) :
  ∫⁻ w in {w:Path | ∀ u:RN,u ≤ T->|w u| ≤ 1},
   ((1 / 2:RE)*∫⁻ t in Ioc (0:RR) (T:RR),
    ofReal ((qh (T:RR) t (w (toNNReal t))) ^ 2)) ∂P ≤
   ofReal (-(qc (T:RR) 0 0*log (qc (T:RR) 0 0))):=by
 let A:Set Path:={w:Path | ∀ u:RN,u ≤ T->|w u| ≤ 1};have hr:MeasurableSet A:=qo T 1;have h8:(0:RR) < (T:RR):=wn.mpr hT
 have h0h:∀ {t1 t₂ ε:RR},0 < t1->t1 < t₂->t₂ < (T:RR)->0 < ε ->
   ∫ t in t1..t₂,qu (T:RR) ε t ≤ log (1+ε)*qc (T:RR) 0 0 - yk (T:RR) ε t1:=by
  intro t1 t₂ ε ht1 ht12 ht2 hε
  have hd:∀ t ∈ Set.uIcc t1 t₂,HasDerivAt (yk (T:RR) ε) (qu (T:RR) ε t) t:=by
   intro t ht;rw [Set.uIcc_of_le (ww ht12)] at ht;exact yt hB (lt_of_lt_of_le ht1 ht.1) (lt_of_le_of_lt ht.2 ht2) hε
  have hb:ContinuousOn (qu (T:RR) ε) (Icc t1 t₂) :=
   zs hB ht1 ht2 hε
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hb.intervalIntegrable_of_Icc (ww ht12))]
  have h09:yk (T:RR) ε t₂ ≤ log (1+ε)*qc (T:RR) 0 0:=by
   unfold yk
   have jh:∫ x in (-1:RR)..1,qi t₂ 0 x*qc (T:RR) t₂ x=qc (T:RR) 0 0:=by
    simpa using vj (T:=(T:RR)) (t:=0) (s:=t₂)
     (lt_trans ht1 ht12) (by linarith) 0
   rw [← jh,← intervalIntegral.integral_const_mul,
    wb (by norm_num:(-1:RR) ≤ 1),
    wb (by norm_num:(-1:RR) ≤ 1)]
   have jp:IntegrableOn (fun x=>qi t₂ 0 x*qc (T:RR) t₂ x*log (qc (T:RR) t₂ x+ε))
     (Ioc (-1:RR) 1) volume:=by
    have k6:ContinuousOn (fun x=>log (qc (T:RR) t₂ x+ε)) (Icc (-1:RR) 1) :=
     ContinuousOn.log ((qd ht2).continuousOn.add continuousOn_const)
      fun x hx=>by linarith [(qf hB ht2 hx).1]
    exact (((qg (lt_trans ht1 ht12) 0).continuousOn.mul
     (qd ht2).continuousOn).mul k6).integrableOn_Icc.mono_set Ioc_subset_Icc_self
   have jo:IntegrableOn (fun x=>log (1+ε)*(qi t₂ 0 x*qc (T:RR) t₂ x))
     (Ioc (-1:RR) 1) volume :=
    (continuous_const.mul ((qg (lt_trans ht1 ht12) 0).mul (qd ht2))).integrableOn_Ioc
   refine setIntegral_mono_on jp jo wc fun x hx=>?_
   have hxI:x ∈ Icc (-1:RR) 1:=⟨ww hx.1,hx.2⟩
   have ki:0 < (⟨t₂,ww (lt_trans ht1 ht12)⟩:RN):=by
    exact_mod_cast lt_trans ht1 ht12
   have h6:0 ≤ qi t₂ 0 x:=q8 hB ki (by norm_num) hxI
   have kr:=qf hB ht2 hxI
   have j3:log (qc (T:RR) t₂ x+ε) ≤ log (1+ε) :=
    Real.log_le_log (by linarith [kr.1]) (by linarith [kr.2])
   rw [mul_comm (log (1+ε))];exact wt j3 (mul_nonneg h6 kr.1)
  linarith
 have jb:∀ ε:RR,0 < ε ->
   Tendsto (fun k:ℕ=>yk (T:RR) ε ((T:RR) / ((k:RR)+2))) atTop
    (𝓝 (qc (T:RR) 0 0*log (qc (T:RR) 0 0+ε))):=by
  intro ε hε;let tseq:ℕ->RN:=fun k=>T / ((k:RN)+2);have h4:∀ k,0 < tseq k:=fun k=>div_pos hT (by positivity)
  have h0:∀ k,tseq k < T:=by
   intro k;dsimp only [tseq];rw [div_lt_iff₀ (by positivity)]
   have h1:(1:RN) < (k:RN)+2:=by
    have:(1:RR) < (k:RR)+2:=by linarith [Nat.cast_nonneg (α:=RR) k]
    exact_mod_cast this
   calc T=T*1:=(mul_one T).symm
     _ < T*((k:RN)+2):=mul_lt_mul_of_pos_left h1 hT
  have kg:∀ k:ℕ,
    yk (T:RR) ε ((T:RR) / ((k:RR)+2)) =
     ∫ w in A,log (qc (T:RR) (tseq k:RR) (w (tseq k))+ε) ∂P:=by
   intro k
   have ky:(tseq k:RR)=(T:RR) / ((k:RR)+2):=by
    dsimp only [tseq]; push_cast; rfl
   rw [← ky];let C:RR:=|log ε|+1
   have kf:∀ y ∈ Icc (-1:RR) 1,0 ≤ log (qc (T:RR) (tseq k:RR) y+ε)+C:=by
    intro y hy
    have h1:log ε ≤ log (qc (T:RR) (tseq k:RR) y+ε) :=
     Real.log_le_log hε (by linarith [(qf hB (wm.mpr (h0 k)) hy).1])
    linarith [neg_le_abs (log ε)]
   let g:RR->RR:=fun y =>
    if y ∈ Icc (-1:RR) 1 then log (qc (T:RR) (tseq k:RR) y+ε)+C else 0
   have k4:∀ y,0 ≤ g y:=fun y=>by
    dsimp only [g]; split_ifs with hy
    · exact kf y hy
    · exact le_refl 0
   have kc:Measurable g:=by
    have hc:ContinuousOn (fun y=>log (qc (T:RR) (tseq k:RR) y+ε)+C) (Icc (-1:RR) 1) :=
     (ContinuousOn.log ((qd (wm.mpr (h0 k))).continuousOn.add continuousOn_const)
      fun y hy=>by dsimp only [Pi.add_apply]; exact ne_of_gt (by linarith [(qf hB (wm.mpr (h0 k)) hy).1])).add continuousOn_const
    have heq:g=(Icc (-1:RR) 1).indicator (fun y=>log (qc (T:RR) (tseq k:RR) y+ε)+C):=by
     ext y; simp [g,Set.indicator]
    rw [heq];exact q1 hc wd
   have h1:=x3 hB (h4 k) (h0 k) (ENNReal.measurable_ofReal.comp kc)
   have k0:IntegrableOn (fun w:Path=>g (w (tseq k))) A P:=by
    have:IsFiniteMeasure (P.restrict A):=inferInstance
    refine Integrable.of_bound (kc.comp (qa (tseq k))).aestronglyMeasurable
     (|log (1+ε)|+C) (wa fun w=>?_)
    rw [y6,wp (k4 _)];dsimp only [g]; split_ifs with hy
    · have hle:log (qc (T:RR) (tseq k:RR) (w (tseq k))+ε) ≤ log (1+ε) :=
       Real.log_le_log (by linarith [(qf hB (wm.mpr (h0 k)) hy).1])
        (by linarith [(qf hB (wm.mpr (h0 k)) hy).2])
      linarith [le_abs_self (log (1+ε))]
    · positivity
   have kn:IntegrableOn (fun y=>qi (tseq k:RR) 0 y*qc (T:RR) (tseq k:RR) y*g y)
     (Icc (-1:RR) 1) volume:=by
    have hc:ContinuousOn (fun y=>qi (tseq k:RR) 0 y*qc (T:RR) (tseq k:RR) y *
      (log (qc (T:RR) (tseq k:RR) y+ε)+C)) (Icc (-1:RR) 1) :=
     ((qg (wn.mpr (h4 k)) 0).continuousOn.mul
      (qd (wm.mpr (h0 k))).continuousOn).mul
      ((ContinuousOn.log ((qd (wm.mpr (h0 k))).continuousOn.add continuousOn_const)
       fun y hy=>by dsimp only [Pi.add_apply]; exact ne_of_gt (by linarith [(qf hB (wm.mpr (h0 k)) hy).1])).add continuousOn_const)
    exact hc.integrableOn_Icc.congr_fun (fun y hy=>by simp only [g,hy,↓reduceIte]) wd
   have hz:∫⁻ w in A,ofReal (g (w (tseq k))) ∂P =
     ofReal (∫ w in A,g (w (tseq k)) ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal k0 (wa fun _=>k4 _)).symm
   have hv:∫⁻ y in Icc (-1:RR) 1,
     ofReal (qi (tseq k:RR) 0 y*qc (T:RR) (tseq k:RR) y)*ofReal (g y) =
     ofReal (∫ y in Icc (-1:RR) 1,qi (tseq k:RR) 0 y*qc (T:RR) (tseq k:RR) y*g y):=by
    have j0:(fun y:RR=>ofReal (qi (tseq k:RR) 0 y*qc (T:RR) (tseq k:RR) y) *
      ofReal (g y)) =ᵐ[volume.restrict (Icc (-1:RR) 1)]
      fun y=>ofReal (qi (tseq k:RR) 0 y*qc (T:RR) (tseq k:RR) y*g y):=by
     filter_upwards [ae_restrict_mem wd] with y hy
     have h6:0 ≤ qi (tseq k:RR) 0 y:=q8 hB (h4 k) (by norm_num) hy
     have k3:=(qf hB (wm.mpr (h0 k)) hy).1;exact (wg (mul_nonneg h6 k3)).symm
    rw [lintegral_congr_ae j0]
    have hnn:0 ≤ᵐ[volume.restrict (Icc (-1:RR) 1)]
      fun y=>qi (tseq k:RR) 0 y*qc (T:RR) (tseq k:RR) y*g y:=by
     filter_upwards [ae_restrict_mem wd] with y hy
     exact mul_nonneg (mul_nonneg (q8 hB (h4 k) (by norm_num) hy)
      (qf hB (wm.mpr (h0 k)) hy).1) (k4 y)
    exact (ofReal_integral_eq_lintegral_ofReal kn hnn).symm
   change ∫⁻ w in A,ofReal (g (w (tseq k))) ∂P =
    ∫⁻ y in Icc (-1:RR) 1,ofReal (qi (tseq k:RR) 0 y*qc (T:RR) (tseq k:RR) y) *
     ofReal (g y) at h1
   rw [hz,hv] at h1;have h0d:0 ≤ ∫ w in A,g (w (tseq k)) ∂P:=integral_nonneg fun _=>k4 _
   have h0c:0 ≤ ∫ y in Icc (-1:RR) 1,qi (tseq k:RR) 0 y*qc (T:RR) (tseq k:RR) y*g y :=
    setIntegral_nonneg wd fun y hy =>
     mul_nonneg (mul_nonneg (q8 hB (h4 k) (by norm_num) hy)
      (qf hB (wm.mpr (h0 k)) hy).1) (k4 y)
   have jy:=(ENNReal.ofReal_eq_ofReal_iff h0d h0c).mp h1
   have k9:P.real A=qc (T:RR) 0 0:=by
    have hu:=za hB hT (x₀:=0) (by norm_num)
    have heq:{w:Path | ∀ u:RN,u ≤ T->|(0:RR)+w u| ≤ 1}=A:=by ext w; simp [A]
    rw [heq] at hu; exact hu.1
   have k5:IntegrableOn (fun w:Path=>log (qc (T:RR) (tseq k:RR) (w (tseq k))+ε)) A P:=by
    have heq:(fun w:Path=>log (qc (T:RR) (tseq k:RR) (w (tseq k))+ε)) =ᵐ[P.restrict A]
      fun w=>g (w (tseq k)) - C:=by
     filter_upwards [ae_restrict_mem hr] with w hw
     have hf:w (tseq k) ∈ Icc (-1:RR) 1:=abs_le.mp (hw (tseq k) (ww (h0 k)));simp only [g,hf,↓reduceIte,add_sub_cancel_right]
    exact (k0.sub (integrableOn_const (hs:=measure_ne_top P _))).congr_fun_ae heq.symm
   have jm:∫ w in A,g (w (tseq k)) ∂P =
     (∫ w in A,log (qc (T:RR) (tseq k:RR) (w (tseq k))+ε) ∂P)+C*qc (T:RR) 0 0:=by
    have heq:(fun w:Path=>g (w (tseq k))) =ᵐ[P.restrict A]
      fun w=>log (qc (T:RR) (tseq k:RR) (w (tseq k))+ε)+C:=by
     filter_upwards [ae_restrict_mem hr] with w hw
     have hf:w (tseq k) ∈ Icc (-1:RR) 1:=abs_le.mp (hw (tseq k) (ww (h0 k)));simp only [g,hf,↓reduceIte]
    rw [integral_congr_ae heq,integral_add k5 (integrableOn_const (hs:=measure_ne_top P _)),
     setIntegral_const,smul_eq_mul,k9,mul_comm]
   have jg:∫ y in Icc (-1:RR) 1,qi (tseq k:RR) 0 y*qc (T:RR) (tseq k:RR) y*g y =
     yk (T:RR) ε (tseq k:RR)+C*qc (T:RR) 0 0:=by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    have heq:∫ y in Ioc (-1:RR) 1,qi (tseq k:RR) 0 y*qc (T:RR) (tseq k:RR) y*g y =
      ∫ y in Ioc (-1:RR) 1,
       (qi (tseq k:RR) 0 y*qc (T:RR) (tseq k:RR) y *
        log (qc (T:RR) (tseq k:RR) y+ε) +
        C*(qi (tseq k:RR) 0 y*qc (T:RR) (tseq k:RR) y)):=by
     refine setIntegral_congr_fun wc fun y hy=>?_
     have hyI:y ∈ Icc (-1:RR) 1:=⟨ww hy.1,hy.2⟩;simp only [g,hyI,↓reduceIte]; ring
    rw [heq]
    have jw:IntegrableOn (fun y=>qi (tseq k:RR) 0 y*qc (T:RR) (tseq k:RR) y *
      log (qc (T:RR) (tseq k:RR) y+ε)) (Ioc (-1:RR) 1) volume:=by
     have k6:ContinuousOn (fun y=>log (qc (T:RR) (tseq k:RR) y+ε)) (Icc (-1:RR) 1) :=
      ContinuousOn.log ((qd (wm.mpr (h0 k))).continuousOn.add continuousOn_const)
       fun y hy=>by linarith [(qf hB (wm.mpr (h0 k)) hy).1]
     exact (((qg (wn.mpr (h4 k)) 0).continuousOn.mul
      (qd (wm.mpr (h0 k))).continuousOn).mul k6).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have jv:IntegrableOn (fun y=>C*(qi (tseq k:RR) 0 y*qc (T:RR) (tseq k:RR) y))
      (Ioc (-1:RR) 1) volume :=
     (continuous_const.mul ((qg (wn.mpr (h4 k)) 0).mul
      (qd (wm.mpr (h0 k))))).integrableOn_Ioc
    rw [integral_add jw jv,integral_const_mul]
    have hph:∫ y in Ioc (-1:RR) 1,qi (tseq k:RR) 0 y*qc (T:RR) (tseq k:RR) y=qc (T:RR) 0 0:=by
     rw [← wb (by norm_num:(-1:RR) ≤ 1)]
     simpa using vj (T:=(T:RR)) (t:=0) (s:=(tseq k:RR))
      (wn.mpr (h4 k)) (by simpa using wm.mpr (h0 k)) 0
    rw [hph,← wb (by norm_num:(-1:RR) ≤ 1)]
    rfl
   linarith
  simp_rw [kg];let Blog:RR:=max |log ε| |log (1+ε)|
  have k9:P.real A=qc (T:RR) 0 0:=by
   have hu:=za hB hT (x₀:=0) (by norm_num)
   have heq:{w:Path | ∀ u:RN,u ≤ T->|(0:RR)+w u| ≤ 1}=A:=by ext w; simp [A]
   rw [heq] at hu; exact hu.1
  have k8:∫ _w in A,log (qc (T:RR) 0 0+ε) ∂P =
    qc (T:RR) 0 0*log (qc (T:RR) 0 0+ε):=by
   rw [setIntegral_const,smul_eq_mul,k9]
  rw [← k8]
  refine tendsto_integral_of_dominated_convergence (fun _=>Blog) ?_
   (integrableOn_const (hs:=measure_ne_top P _)) ?_ ?_
  · intro k
    have hm:Measurable (fun w:Path=>log (qc (T:RR) (tseq k:RR) (w (tseq k))+ε)) :=
     Real.measurable_log.comp (((qd (wm.mpr (h0 k))).measurable.comp
      (qa (tseq k))).add wv)
    exact hm.aestronglyMeasurable
  · intro k
    filter_upwards [ae_restrict_mem hr] with w hw
    rw [y6,abs_le];have hf:w (tseq k) ∈ Icc (-1:RR) 1:=abs_le.mp (hw (tseq k) (ww (h0 k)));have hh:=qf hB (wm.mpr (h0 k)) hf
    have h1:log ε ≤ log (qc (T:RR) (tseq k:RR) (w (tseq k))+ε) :=
     Real.log_le_log hε (by linarith [hh.1])
    have h2:log (qc (T:RR) (tseq k:RR) (w (tseq k))+ε) ≤ log (1+ε) :=
     Real.log_le_log (by linarith [hh.1]) (by linarith [hh.2])
    exact ⟨by linarith [neg_le_abs (log ε),le_max_left |log ε| |log (1+ε)|],
        by linarith [le_abs_self (log (1+ε)),le_max_right |log ε| |log (1+ε)|]⟩
  · filter_upwards [ae_restrict_of_ae hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w hw0
    have kk:Tendsto (fun k:ℕ=>tseq k) atTop (𝓝 0):=by
     have hR:Tendsto (fun k:ℕ=>(T:RR) / ((k:RR)+2)) atTop (𝓝 0):=by
      simpa using tendsto_const_nhds.div_atTop
       (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
     exact NNReal.tendsto_coe.mp (by simpa [tseq] using hR)
    have jd:Tendsto (fun k:ℕ=>w (tseq k)) atTop (𝓝 0):=by
     have:=(w.continuous.tendsto 0).comp kk
     rwa [hw0] at this
    have h02:Tendsto (fun k:ℕ=>((tseq k:RR),w (tseq k))) atTop (𝓝 ((0:RR),(0:RR))) :=
     (NNReal.tendsto_coe.mpr kk).prodMk_nhds jd
    have kt:ContinuousAt (fun p:RR × RR=>qc (T:RR) p.1 p.2) (0,0) :=
     (q6 (T:RR)).continuousAt ((isOpen_Iio.prod isOpen_univ).mem_nhds ⟨h8,trivial⟩)
    have jr:Tendsto (fun k:ℕ=>qc (T:RR) (tseq k:RR) (w (tseq k))+ε) atTop
      (𝓝 (qc (T:RR) 0 0+ε)) :=
     ((kt.tendsto.comp h02).add tendsto_const_nhds)
    have h01:qc (T:RR) 0 0+ε ≠ 0:=by
     have:=(qs hB h8 (x:=0) (by norm_num)).1; linarith
    exact (Real.continuousAt_log h01).tendsto.comp jr
 have j5 :
   ∫⁻ w in A,((1 / 2:RE)*∫⁻ t in Ioc (0:RR) (T:RR),
    ofReal ((qh (T:RR) t (w (toNNReal t))) ^ 2)) ∂P =
    ∫⁻ t in Ioo (0:RR) (T:RR),
     ((1 / 2:RE)*∫⁻ x in Ioo (-1:RR) 1,
      ofReal (qi t 0 x*qc (T:RR) t x*(qh (T:RR) t x) ^ 2)):=by
  have ks:Measurable (fun p:Path × RR=>p.1 (toNNReal p.2)) :=
   (continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))).measurable
  have ho:Measurable (fun p:Path × RR =>
    ofReal ((qh (T:RR) p.2 (p.1 (toNNReal p.2))) ^ 2)) :=
   ENNReal.measurable_ofReal.comp
    (((q0 (T:RR)).comp (measurable_snd.prodMk ks)).pow_const 2)
  have k2:Measurable (fun w:Path =>
    ∫⁻ t in Ioc (0:RR) (T:RR),ofReal ((qh (T:RR) t (w (toNNReal t))) ^ 2)) :=
   Measurable.lintegral_prod_right' ho
  rw [lintegral_const_mul _ k2];rw [lintegral_lintegral_swap ho.aemeasurable];rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have jj:Measurable (fun t:RR =>
    ∫⁻ w in A,ofReal ((qh (T:RR) t (w (toNNReal t))) ^ 2) ∂P) :=
   Measurable.lintegral_prod_left' ho
  rw [← lintegral_const_mul _ jj];refine setLIntegral_congr_fun wf fun t ht=>?_
  congr 1;have hg:0 < toNNReal t:=Real.toNNReal_pos.mpr ht.1
  have kj:toNNReal t < T:=by
   rw [← wm,Real.coe_toNNReal t (ww ht.1)]; exact ht.2
  have ku:(toNNReal t:RR)=t:=Real.coe_toNNReal t (ww ht.1)
  have h0g:Measurable (fun x:RR=>ofReal ((qh (T:RR) t x) ^ 2)) :=
   ENNReal.measurable_ofReal.comp
    (((q0 (T:RR)).comp (measurable_const.prodMk wy)).pow_const 2)
  have h1:=x3 hB hg kj h0g;rw [ku] at h1;rw [h1,Measure.restrict_congr_set Ioo_ae_eq_Icc.symm];refine setLIntegral_congr_fun wf fun x hx=>?_
  have h6:0 ≤ qi t 0 x:=by
   have:=q8 hB hg (x₀:=0) ⟨by norm_num,by norm_num⟩ ⟨ww hx.1,ww hx.2⟩
   rwa [ku] at this
  have k3:0 ≤ qc (T:RR) t x:=(qf hB ht.2 ⟨ww hx.1,ww hx.2⟩).1;exact (wg (mul_nonneg h6 k3)).symm
 rw [j5]
 have ka:∀ {t ε:RR},0 < t->t < (T:RR)->0 < ε->0 ≤ qu (T:RR) ε t:=by
  intro t ε ht0 htT hε;unfold qu;refine mul_nonneg (by positivity) ?_
  rw [wb (by norm_num:(-1:RR) ≤ 1)]
  refine setIntegral_nonneg wc fun x hx=>?_
  have hxI:x ∈ Icc (-1:RR) 1:=⟨ww hx.1,hx.2⟩;have h9:0 < toNNReal t:=Real.toNNReal_pos.mpr ht0
  have h6:0 ≤ qi t 0 x:=by
   have:=q8 hB h9 (x₀:=0) ⟨by norm_num,by norm_num⟩ hxI
   rwa [Real.coe_toNNReal t (ww ht0)] at this
  have k3:=(qf hB htT hxI).1;exact mul_nonneg (mul_nonneg h6 (wr _)) (div_nonneg (by linarith) (wr _))
 have h3:∀ {t ε:RR},0 < t->t < (T:RR)->0 < ε ->
   ofReal (qu (T:RR) ε t) =
    (1 / 2:RE)*∫⁻ x in Ioo (-1:RR) 1,
     ofReal (qi t 0 x*(qk (T:RR) t x) ^ 2 *
      ((qc (T:RR) t x+2*ε) / (qc (T:RR) t x+ε) ^ 2)):=by
  intro t ε ht0 htT hε;unfold qu;rw [wg (by positivity)]
  have h06:ofReal (1 / 2:RR)=(1 / 2:RE):=by
   rw [ENNReal.ofReal_div_of_pos (by norm_num:(0:RR) < 2),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
  rw [h06]; congr 1;rw [wb (by norm_num:(-1:RR) ≤ 1)]
  have hc:ContinuousOn (fun x=>qi t 0 x*(qk (T:RR) t x) ^ 2 *
    ((qc (T:RR) t x+2*ε) / (qc (T:RR) t x+ε) ^ 2)) (Icc (-1:RR) 1):=by
   have h05:Continuous (fun x=>qk (T:RR) t x) :=
    (q2 (T:RR)).comp_continuous (continuous_const.prodMk w0) fun _=>⟨htT,trivial⟩
   refine ((qg ht0 0).continuousOn.mul (h05.continuousOn.pow 2)).mul
    (((qd htT).continuousOn.add continuousOn_const).div
     (((qd htT).continuousOn.add continuousOn_const).pow 2) ?_)
   intro x hx; exact pow_ne_zero 2 (ne_of_gt (by linarith [(qf hB htT hx).1]))
  have jq:IntegrableOn (fun x=>qi t 0 x*(qk (T:RR) t x) ^ 2 *
    ((qc (T:RR) t x+2*ε) / (qc (T:RR) t x+ε) ^ 2)) (Ioc (-1:RR) 1) volume :=
   hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnn:0 ≤ᵐ[volume.restrict (Ioc (-1:RR) 1)]
    fun x=>qi t 0 x*(qk (T:RR) t x) ^ 2 *
     ((qc (T:RR) t x+2*ε) / (qc (T:RR) t x+ε) ^ 2):=by
   filter_upwards [ae_restrict_mem wc] with x hx
   have hxI:x ∈ Icc (-1:RR) 1:=⟨ww hx.1,hx.2⟩;have h9:0 < toNNReal t:=Real.toNNReal_pos.mpr ht0
   have h6:0 ≤ qi t 0 x:=by
    have:=q8 hB h9 (x₀:=0) ⟨by norm_num,by norm_num⟩ hxI
    rwa [Real.coe_toNNReal t (ww ht0)] at this
   have k3:=(qf hB htT hxI).1;exact mul_nonneg (mul_nonneg h6 (wr _)) (div_nonneg (by linarith) (wr _))
  rw [ofReal_integral_eq_lintegral_ofReal jq hnn,Measure.restrict_congr_set Ioo_ae_eq_Ioc]
 have ke:∀ {t₂ ε:RR},0 < t₂->t₂ < (T:RR)->0 < ε ->
   ∫⁻ t in Ioo (0:RR) t₂,ofReal (qu (T:RR) ε t) ≤
    ofReal (log (1+ε)*qc (T:RR) 0 0 -
     qc (T:RR) 0 0*log (qc (T:RR) 0 0+ε)):=by
  intro t₂ ε ht20 ht2T hε;let a:ℕ->RR:=fun k=>(T:RR) / ((k:RR)+2);have h7:∀ k,0 < a k:=fun k=>div_pos h8 (by positivity)
  have kd:Antitone a:=fun i j hij =>
   div_le_div_of_nonneg_left (ww h8) (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 2)
  have kw:Tendsto a atTop (𝓝 0):=by
   simpa [a] using tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨N0,hN0⟩:∃ N0:ℕ,∀ k ≥ N0,a k < t₂:=by
   have h:=(Metric.tendsto_atTop.mp kw) t₂ ht20;obtain ⟨N0,hN0⟩:=h;refine ⟨N0,fun k hk=>?_⟩
   have:=hN0 k hk
   rw [wo,sub_zero,wq (h7 k)] at this;exact this
  have hb:∀ {t1:RR},0 < t1->t1 < t₂->ContinuousOn (qu (T:RR) ε) (Icc t1 t₂) :=
   fun ht1 _=>zs hB ht1 ht2T hε
  have h08:∀ k:ℕ,
    ∫⁻ t in Ioo (a (k+N0)) t₂,ofReal (qu (T:RR) ε t) ≤
     ofReal (log (1+ε)*qc (T:RR) 0 0 - yk (T:RR) ε (a (k+N0))):=by
   intro k;have k1:a (k+N0) < t₂:=hN0 (k+N0) (Nat.le_add_left N0 k)
   have jq:IntegrableOn (qu (T:RR) ε) (Ioc (a (k+N0)) t₂) volume :=
    (hb (h7 _) k1).integrableOn_Icc.mono_set Ioc_subset_Icc_self
   have hnn:0 ≤ᵐ[volume.restrict (Ioc (a (k+N0)) t₂)] qu (T:RR) ε:=by
    filter_upwards [ae_restrict_mem wc] with t ht
    exact ka (lt_trans (h7 _) ht.1) (lt_of_le_of_lt ht.2 ht2T) hε
   rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal jq hnn,
    ← wb (ww k1)]
   exact wh (h0h (h7 _) k1 ht2T hε)
  have kz:∫⁻ t in Ioo (0:RR) t₂,ofReal (qu (T:RR) ε t) =
    ⨆ k:ℕ,∫⁻ t in Ioo (a (k+N0)) t₂,ofReal (qu (T:RR) ε t):=by
   have jk:∀ k:ℕ,Measurable ((Ioo (a (k+N0)) t₂).indicator
     (fun t=>ofReal (qu (T:RR) ε t))):=by
    intro k;have k1:a (k+N0) < t₂:=hN0 (k+N0) (Nat.le_add_left N0 k)
    have k7:ContinuousOn (fun t=>ofReal (qu (T:RR) ε t)) (Ioo (a (k+N0)) t₂) :=
     ENNReal.continuous_ofReal.comp_continuousOn ((hb (h7 _) k1).mono Ioo_subset_Icc_self)
    exact q1 k7 wf
   have h03:Monotone (fun k:ℕ=>(Ioo (a (k+N0)) t₂).indicator
     (fun t=>ofReal (qu (T:RR) ε t))):=by
    intro i j hij t;by_cases ht:t ∈ Ioo (a (i+N0)) t₂
    · have ht':t ∈ Ioo (a (j+N0)) t₂ :=
       ⟨lt_of_le_of_lt (kd (Nat.add_le_add_right hij N0)) ht.1,ht.2⟩
      simp [Set.indicator_of_mem ht,Set.indicator_of_mem ht']
    · simp [Set.indicator_of_notMem ht]
   have hpt:∀ t:RR,(Ioo (0:RR) t₂).indicator (fun t=>ofReal (qu (T:RR) ε t)) t =
     ⨆ k:ℕ,(Ioo (a (k+N0)) t₂).indicator (fun t=>ofReal (qu (T:RR) ε t)) t:=by
    intro t;by_cases ht:t ∈ Ioo (0:RR) t₂
    · simp only [Set.indicator_of_mem ht]
      refine le_antisymm ?_ (iSup_le fun k=>?_)
      · obtain ⟨M,hM⟩:=(Metric.tendsto_atTop.mp kw) t ht.1
        have haM:a (M+N0) < t:=by
         have:=hM (M+N0) (Nat.le_add_right M N0)
         rw [wo,sub_zero,wq (h7 _)] at this; exact this
        have htM:t ∈ Ioo (a (M+N0)) t₂:=⟨haM,ht.2⟩;exact le_iSup_of_le M (by simp [Set.indicator_of_mem htM])
      · by_cases htk:t ∈ Ioo (a (k+N0)) t₂
        · simp [Set.indicator_of_mem htk]
        · simp [Set.indicator_of_notMem htk]
    · simp only [Set.indicator_of_notMem ht]
      symm; refine bot_unique (iSup_le fun k=>?_)
      have ji:t ∉ Ioo (a (k+N0)) t₂:=fun h=>ht ⟨lt_trans (h7 _) h.1,h.2⟩;simp [Set.indicator_of_notMem ji]
   rw [← lintegral_indicator wf];simp_rw [← lintegral_indicator wf];rw [← lintegral_iSup jk h03];congr 1; ext t; exact hpt t
  rw [kz];refine iSup_le fun m=>?_
  have kp:Tendsto (fun k:ℕ =>
    ofReal (log (1+ε)*qc (T:RR) 0 0 - yk (T:RR) ε (a (k+N0)))) atTop
    (𝓝 (ofReal (log (1+ε)*qc (T:RR) 0 0 -
     qc (T:RR) 0 0*log (qc (T:RR) 0 0+ε)))) :=
   ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_const_nhds.sub ((jb ε hε).comp (tendsto_add_atTop_nat N0)))
  refine ge_of_tendsto kp ?_
  filter_upwards [eventually_ge_atTop m] with k hk
  have kl:Ioo (a (m+N0)) t₂ ⊆ Ioo (a (k+N0)) t₂ :=
   fun t ht=>⟨lt_of_le_of_lt (kd (Nat.add_le_add_right hk N0)) ht.1,ht.2⟩
  exact le_trans (lintegral_mono_set kl) (h08 k)
 have km:∀ {t₂:RR},0 < t₂->t₂ < (T:RR) ->
   ∫⁻ t in Ioo (0:RR) t₂,
    ((1 / 2:RE)*∫⁻ x in Ioo (-1:RR) 1,
     ofReal (qi t 0 x*qc (T:RR) t x*(qh (T:RR) t x) ^ 2)) ≤
    ofReal (-(qc (T:RR) 0 0*log (qc (T:RR) 0 0))):=by
  intro t₂ ht20 ht2T;let eps:ℕ->RR:=fun n=>1 / ((n:RR)+1);have h5:∀ n,0 < eps n:=fun n=>div_pos zero_lt_one (by positivity)
  have hj:Antitone eps:=fun i j hij =>
   div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have ha:Tendsto eps atTop (𝓝 0):=by
   have h:Tendsto (fun n:ℕ=>(1:RR) / ((n:RR)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
   exact h
  have hi:∀ {h ε1 ε2:RR},0 < h->0 < ε1->ε1 ≤ ε2 ->
    (h+2*ε2) / (h+ε2) ^ 2 ≤ (h+2*ε1) / (h+ε1) ^ 2:=by
   intro h ε1 ε2 hh h1 h12;rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith))]
   have hdiff:(h+2*ε1)*(h+ε2) ^ 2 - (h+2*ε2)*(h+ε1) ^ 2 =
     (ε2 - ε1)*(h*(ε1+ε2)+2*ε1*ε2):=by ring
   have hε2:0 < ε2:=lt_of_lt_of_le h1 h12
   have hnn:0 ≤ (ε2 - ε1)*(h*(ε1+ε2)+2*ε1*ε2) :=
    mul_nonneg (by linarith) (by positivity)
   linarith
  have j6:∀ {h ε:RR},0 < h->0 < ε->(h+2*ε) / (h+ε) ^ 2 ≤ 1 / h:=by
   intro h ε hh hε;rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) hh]
   nlinarith
  have h00:∀ t ∈ Ioo (0:RR) t₂,
    (1 / 2:RE)*∫⁻ x in Ioo (-1:RR) 1,
      ofReal (qi t 0 x*qc (T:RR) t x*(qh (T:RR) t x) ^ 2) =
     ⨆ n:ℕ,ofReal (qu (T:RR) (eps n) t):=by
   intro t ht;have htT:t < (T:RR):=lt_trans ht.2 ht2T;simp_rw [h3 ht.1 htT (h5 _)];rw [← ENNReal.mul_iSup]; congr 1
   have h0e:∀ n:ℕ,Measurable (fun x:RR =>
     ofReal (qi t 0 x*(qk (T:RR) t x) ^ 2 *
      ((qc (T:RR) t x+2*eps n) / (qc (T:RR) t x+eps n) ^ 2))):=by
    intro n;have h0a:Measurable (fun x:RR=>qi t 0 x):=(qg ht.1 0).measurable;have h07:Measurable (fun x:RR=>qc (T:RR) t x):=(qd htT).measurable
    have h04:Measurable (fun x:RR=>qk (T:RR) t x) :=
     ((q2 (T:RR)).comp_continuous (continuous_const.prodMk w0)
      fun _=>⟨htT,trivial⟩).measurable
    exact ENNReal.measurable_ofReal.comp
     ((h0a.mul (h04.pow_const 2)).mul ((h07.add wv).div ((h07.add wv).pow_const 2)))
   have j1:∀ᵐ x ∂(volume.restrict (Ioo (-1:RR) 1)),
     Monotone (fun n:ℕ=>ofReal (qi t 0 x*(qk (T:RR) t x) ^ 2 *
      ((qc (T:RR) t x+2*eps n) / (qc (T:RR) t x+eps n) ^ 2))):=by
    filter_upwards [ae_restrict_mem wf] with x hx
    intro i j hij;have hxI:x ∈ Icc (-1:RR) 1:=⟨ww hx.1,ww hx.2⟩;have h9:0 < toNNReal t:=Real.toNNReal_pos.mpr ht.1
    have h6:0 ≤ qi t 0 x:=by
     have:=q8 hB h9 (x₀:=0) ⟨by norm_num,by norm_num⟩ hxI
     rwa [Real.coe_toNNReal t (ww ht.1)] at this
    have he:=(qs hB htT hx).1
    refine wh (wt
     (hi he (h5 j) (hj hij)) (mul_nonneg h6 (wr _)))
   rw [← lintegral_iSup' (fun n=>(h0e n).aemeasurable) j1];refine setLIntegral_congr_fun wf fun x hx=>?_
   have hxI:x ∈ Icc (-1:RR) 1:=⟨ww hx.1,ww hx.2⟩;have h9:0 < toNNReal t:=Real.toNNReal_pos.mpr ht.1
   have h6:0 ≤ qi t 0 x:=by
    have:=q8 hB h9 (x₀:=0) ⟨by norm_num,by norm_num⟩ hxI
    rwa [Real.coe_toNNReal t (ww ht.1)] at this
   have he:=(qs hB htT hx).1
   have kx:qi t 0 x*qc (T:RR) t x*(qh (T:RR) t x) ^ 2 =
     qi t 0 x*(qk (T:RR) t x) ^ 2*(1 / qc (T:RR) t x):=by
    simp only [qh,htT,hx,and_self,↓reduceIte];have hne:qc (T:RR) t x ≠ 0:=ne_of_gt he;field_simp [hne]
   rw [kx]
   have jl:Tendsto (fun n:ℕ=>ofReal (qi t 0 x*(qk (T:RR) t x) ^ 2 *
     ((qc (T:RR) t x+2*eps n) / (qc (T:RR) t x+eps n) ^ 2))) atTop
     (𝓝 (ofReal (qi t 0 x*(qk (T:RR) t x) ^ 2*(1 / qc (T:RR) t x)))):=by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have h0b:Tendsto (fun n=>qc (T:RR) t x+2*eps n) atTop (𝓝 (qc (T:RR) t x)):=by
     simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul ha)
    have h0i:Tendsto (fun n=>(qc (T:RR) t x+eps n) ^ 2) atTop (𝓝 ((qc (T:RR) t x) ^ 2)):=by
     simpa using (tendsto_const_nhds.add ha).pow 2
    have jz:Tendsto (fun n=>(qc (T:RR) t x+2*eps n) / (qc (T:RR) t x+eps n) ^ 2)
      atTop (𝓝 (1 / qc (T:RR) t x)):=by
     have hq:=h0b.div h0i (pow_ne_zero 2 (ne_of_gt he))
     have j8:qc (T:RR) t x / (qc (T:RR) t x) ^ 2=1 / qc (T:RR) t x:=by
      field_simp [ne_of_gt he]
     rwa [j8] at hq
    exact tendsto_const_nhds.mul jz
   refine le_antisymm ?_ (iSup_le fun n=>wh
    (wt (j6 he (h5 n)) (mul_nonneg h6 (wr _))))
   exact le_of_tendsto jl (wa fun n=>le_iSup
    (fun k:ℕ=>ofReal (qi t 0 x*(qk (T:RR) t x) ^ 2 *
     ((qc (T:RR) t x+2*eps k) / (qc (T:RR) t x+eps k) ^ 2))) n)
  rw [setLIntegral_congr_fun wf h00]
  have jj:∀ n:ℕ,AEMeasurable (fun t:RR=>ofReal (qu (T:RR) (eps n) t))
    (volume.restrict (Ioo (0:RR) t₂)):=by
   intro n
   have js:(fun t:RR=>ofReal (qu (T:RR) (eps n) t)) =ᵐ[volume.restrict (Ioo (0:RR) t₂)]
     fun t=>(1 / 2:RE)*∫⁻ x in Ioo (-1:RR) 1,
      ofReal (qi t 0 x*(qk (T:RR) t x) ^ 2 *
       ((qc (T:RR) t x+2*eps n) / (qc (T:RR) t x+eps n) ^ 2)):=by
    filter_upwards [ae_restrict_mem wf] with t ht
    exact h3 ht.1 (lt_trans ht.2 ht2T) (h5 n)
   refine AEMeasurable.congr ?_ js.symm
   have ko:Measurable (fun p:RR × RR =>
     (Ioo (0:RR) t₂ ×ˢ Ioo (-1:RR) 1).indicator
      (fun q:RR × RR=>ofReal (qi q.1 0 q.2*(qk (T:RR) q.1 q.2) ^ 2 *
       ((qc (T:RR) q.1 q.2+2*eps n) / (qc (T:RR) q.1 q.2+eps n) ^ 2))) p):=by
    have jf:MeasurableSet (Ioo (0:RR) t₂ ×ˢ Ioo (-1:RR) 1):=measurableSet_Ioo.prod wf
    have hc:ContinuousOn (fun q:RR × RR=>ofReal (qi q.1 0 q.2*(qk (T:RR) q.1 q.2) ^ 2 *
      ((qc (T:RR) q.1 q.2+2*eps n) / (qc (T:RR) q.1 q.2+eps n) ^ 2)))
      (Ioo (0:RR) t₂ ×ˢ Ioo (-1:RR) 1):=by
     have hp:=yw.mono (Set.prod_mono (fun (t:RR) (ht:t ∈ Ioo (0:RR) t₂)=>ht.1) (subset_univ (Ioo (-1:RR) 1)));have hh:=(q6 (T:RR)).mono (Set.prod_mono (fun (t:RR) (ht:t ∈ Ioo (0:RR) t₂)=>lt_trans ht.2 ht2T) (subset_univ (Ioo (-1:RR) 1)));have hhx:=(q2 (T:RR)).mono (Set.prod_mono (fun (t:RR) (ht:t ∈ Ioo (0:RR) t₂)=>lt_trans ht.2 ht2T) (subset_univ (Ioo (-1:RR) 1)))
     refine ENNReal.continuous_ofReal.comp_continuousOn ((hp.mul (hhx.pow 2)).mul
      ((hh.add continuousOn_const).div ((hh.add continuousOn_const).pow 2) ?_))
     rintro ⟨t,x⟩ ⟨ht,hx⟩;exact pow_ne_zero 2 (ne_of_gt (by linarith [(qs hB (lt_trans ht.2 ht2T) hx).1,h5 n]))
    exact q1 hc jf
   have j4:Measurable (fun t:RR=>(1 / 2:RE)*∫⁻ x in Ioo (-1:RR) 1,
     (Ioo (0:RR) t₂ ×ˢ Ioo (-1:RR) 1).indicator
      (fun q:RR × RR=>ofReal (qi q.1 0 q.2*(qk (T:RR) q.1 q.2) ^ 2 *
       ((qc (T:RR) q.1 q.2+2*eps n) / (qc (T:RR) q.1 q.2+eps n) ^ 2))) (t,x)) :=
    measurable_const.mul (Measurable.lintegral_prod_right' ko)
   refine j4.aemeasurable.congr ?_
   filter_upwards [ae_restrict_mem wf] with t ht
   congr 1;refine setLIntegral_congr_fun wf fun x hx=>?_
   simp [Set.indicator_of_mem (Set.mk_mem_prod ht hx)]
  have kb:∀ᵐ t ∂(volume.restrict (Ioo (0:RR) t₂)),
    Monotone (fun n:ℕ=>ofReal (qu (T:RR) (eps n) t)):=by
   filter_upwards [ae_restrict_mem wf] with t ht
   intro i j hij;dsimp only;have htT:t < (T:RR):=lt_trans ht.2 ht2T;rw [h3 ht.1 htT (h5 i),h3 ht.1 htT (h5 j)];refine wt (lintegral_mono_ae ?_) (by positivity)
   filter_upwards [ae_restrict_mem wf] with x hx
   have hxI:x ∈ Icc (-1:RR) 1:=⟨ww hx.1,ww hx.2⟩;have h9:0 < toNNReal t:=Real.toNNReal_pos.mpr ht.1
   have h6:0 ≤ qi t 0 x:=by
    have:=q8 hB h9 (x₀:=0) ⟨by norm_num,by norm_num⟩ hxI
    rwa [Real.coe_toNNReal t (ww ht.1)] at this
   exact wh (wt
    (hi (qs hB htT hx).1 (h5 j) (hj hij))
    (mul_nonneg h6 (wr _)))
  rw [lintegral_iSup' jj kb];refine iSup_le fun m=>?_
  have j7:0 < qc (T:RR) 0 0:=(qs hB h8 (x:=0) (by norm_num)).1
  have kq:Tendsto (fun n:ℕ =>
    ofReal (log (1+eps n)*qc (T:RR) 0 0 -
     qc (T:RR) 0 0*log (qc (T:RR) 0 0+eps n))) atTop
    (𝓝 (ofReal (-(qc (T:RR) 0 0*log (qc (T:RR) 0 0))))):=by
   refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
   have h1:Tendsto (fun n=>log (1+eps n)*qc (T:RR) 0 0) atTop (𝓝 0):=by
    have hl:Tendsto (fun n=>log (1+eps n)) atTop (𝓝 (log 1)) :=
     (Real.continuousAt_log one_ne_zero).tendsto.comp
      (by simpa using tendsto_const_nhds.add ha)
    rw [Real.log_one] at hl;simpa using hl.mul_const (qc (T:RR) 0 0)
   have h2:Tendsto (fun n=>qc (T:RR) 0 0*log (qc (T:RR) 0 0+eps n)) atTop
     (𝓝 (qc (T:RR) 0 0*log (qc (T:RR) 0 0))) :=
    tendsto_const_nhds.mul ((Real.continuousAt_log (ne_of_gt j7)).tendsto.comp
     (by simpa using tendsto_const_nhds.add ha))
   simpa using h1.sub h2
  refine ge_of_tendsto kq ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  have jn:∫⁻ t in Ioo (0:RR) t₂,ofReal (qu (T:RR) (eps m) t) ≤
    ∫⁻ t in Ioo (0:RR) t₂,ofReal (qu (T:RR) (eps n) t) :=
   lintegral_mono_ae (by filter_upwards [kb] with t ht; exact ht hn)
  exact le_trans jn (ke ht20 ht2T (h5 n))
 let b:ℕ->RR:=fun j=>(T:RR)*(1 - 1 / ((j:RR)+2))
 have jt:∀ j,0 < b j:=fun j=>by
  dsimp only [b];refine mul_pos h8 ?_
  have h1:(1:RR) < (j:RR)+2:=by linarith [Nat.cast_nonneg (α:=RR) j]
  have h2:1 / ((j:RR)+2) < 1:=by rw [div_lt_one (by positivity)]; exact h1
  linarith
 have kv:∀ j,b j < (T:RR):=fun j=>by
  dsimp only [b];have hpos:0 < 1 / ((j:RR)+2):=div_pos zero_lt_one (by positivity)
  nlinarith
 have ja:Monotone b:=fun i j hij=>by
  dsimp only [b];refine wt ?_ (ww h8)
  have h1:1 / ((j:RR)+2) ≤ 1 / ((i:RR)+2) :=
   div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 2)
  linarith
 have ju:Tendsto b atTop (𝓝 (T:RR)):=by
  have h1:Tendsto (fun j:ℕ=>(1:RR) / ((j:RR)+2)) atTop (𝓝 0) :=
   tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h2:Tendsto (fun j:ℕ=>(T:RR)*(1 - 1 / ((j:RR)+2))) atTop (𝓝 ((T:RR)*(1 - 0))) :=
   tendsto_const_nhds.mul (tendsto_const_nhds.sub h1)
  simpa [b] using h2
 let G:RR->RE:=fun t=>(1 / 2:RE)*∫⁻ x in Ioo (-1:RR) 1,
  ofReal (qi t 0 x*qc (T:RR) t x*(qh (T:RR) t x) ^ 2)
 have jc:Measurable ((Ioo (0:RR) (T:RR)).indicator G):=by
  have ko:Measurable (fun p:RR × RR =>
    (Ioo (0:RR) (T:RR) ×ˢ Ioo (-1:RR) 1).indicator
     (fun q:RR × RR=>ofReal (qi q.1 0 q.2*qc (T:RR) q.1 q.2*(qh (T:RR) q.1 q.2) ^ 2)) p):=by
   have jf:MeasurableSet (Ioo (0:RR) (T:RR) ×ˢ Ioo (-1:RR) 1):=measurableSet_Ioo.prod wf
   have hc:ContinuousOn (fun q:RR × RR=>ofReal (qi q.1 0 q.2*qc (T:RR) q.1 q.2 *
     (qk (T:RR) q.1 q.2 / qc (T:RR) q.1 q.2) ^ 2)) (Ioo (0:RR) (T:RR) ×ˢ Ioo (-1:RR) 1):=by
    have hp:=yw.mono (Set.prod_mono (fun (t:RR) (ht:t ∈ Ioo (0:RR) (T:RR))=>ht.1) (subset_univ (Ioo (-1:RR) 1)));have hh:=(q6 (T:RR)).mono (Set.prod_mono (fun (t:RR) (ht:t ∈ Ioo (0:RR) (T:RR))=>ht.2) (subset_univ (Ioo (-1:RR) 1)));have hhx:=(q2 (T:RR)).mono (Set.prod_mono (fun (t:RR) (ht:t ∈ Ioo (0:RR) (T:RR))=>ht.2) (subset_univ (Ioo (-1:RR) 1)));refine ENNReal.continuous_ofReal.comp_continuousOn ((hp.mul hh).mul ((hhx.div hh ?_).pow 2));rintro ⟨t,x⟩ ⟨ht,hx⟩;exact ne_of_gt (qs hB ht.2 hx).1
   have j9:(Ioo (0:RR) (T:RR) ×ˢ Ioo (-1:RR) 1).indicator
     (fun q:RR × RR=>ofReal (qi q.1 0 q.2*qc (T:RR) q.1 q.2*(qh (T:RR) q.1 q.2) ^ 2)) =
     (Ioo (0:RR) (T:RR) ×ˢ Ioo (-1:RR) 1).indicator
     (fun q:RR × RR=>ofReal (qi q.1 0 q.2*qc (T:RR) q.1 q.2 *
      (qk (T:RR) q.1 q.2 / qc (T:RR) q.1 q.2) ^ 2)):=by
    ext ⟨t,x⟩;by_cases hf:(t,x) ∈ Ioo (0:RR) (T:RR) ×ˢ Ioo (-1:RR) 1
    · simp only [Set.indicator_of_mem hf,qh,show t < (T:RR) from hf.1.2,
       show x ∈ Ioo (-1:RR) 1 from hf.2,and_self,↓reduceIte]
    · simp [Set.indicator_of_notMem hf]
   rw [j9];exact q1 hc jf
  have kh:(Ioo (0:RR) (T:RR)).indicator G=fun t =>
    (1 / 2:RE)*∫⁻ x in Ioo (-1:RR) 1,
     (Ioo (0:RR) (T:RR) ×ˢ Ioo (-1:RR) 1).indicator
      (fun q:RR × RR=>ofReal (qi q.1 0 q.2*qc (T:RR) q.1 q.2*(qh (T:RR) q.1 q.2) ^ 2)) (t,x):=by
   ext t;by_cases ht:t ∈ Ioo (0:RR) (T:RR)
   · simp only [Set.indicator_of_mem ht,G]; congr 1
     refine setLIntegral_congr_fun wf fun x hx=>?_
     simp [Set.indicator_of_mem (Set.mk_mem_prod ht hx)]
   · simp only [Set.indicator_of_notMem ht]
     have jx:∀ x:RR,(Ioo (0:RR) (T:RR) ×ˢ Ioo (-1:RR) 1).indicator
       (fun q:RR × RR=>ofReal (qi q.1 0 q.2*qc (T:RR) q.1 q.2*(qh (T:RR) q.1 q.2) ^ 2)) (t,x)=0:=by
      intro x; exact Set.indicator_of_notMem (fun h=>ht h.1) _
     simp [jx]
  rw [kh];exact measurable_const.mul (Measurable.lintegral_prod_right' ko)
 have je:∫⁻ t in Ioo (0:RR) (T:RR),G t=⨆ j:ℕ,∫⁻ t in Ioo (0:RR) (b j),G t:=by
  rw [← lintegral_indicator wf];simp_rw [← lintegral_indicator wf]
  have h0f:∀ j:ℕ,Measurable ((Ioo (0:RR) (b j)).indicator G):=by
   intro j
   have heq:(Ioo (0:RR) (b j)).indicator G =
     (Ioo (0:RR) (b j)).indicator ((Ioo (0:RR) (T:RR)).indicator G):=by
    ext t;by_cases ht:t ∈ Ioo (0:RR) (b j)
    · have ht':t ∈ Ioo (0:RR) (T:RR):=⟨ht.1,lt_trans ht.2 (kv j)⟩
      simp [Set.indicator_of_mem ht,Set.indicator_of_mem ht']
    · simp [Set.indicator_of_notMem ht]
   rw [heq]; exact jc.indicator wf
  have j2:Monotone (fun j:ℕ=>(Ioo (0:RR) (b j)).indicator G):=by
   intro i j hij t;by_cases ht:t ∈ Ioo (0:RR) (b i)
   · have ht':t ∈ Ioo (0:RR) (b j):=⟨ht.1,lt_of_lt_of_le ht.2 (ja hij)⟩
     simp [Set.indicator_of_mem ht,Set.indicator_of_mem ht']
   · simp [Set.indicator_of_notMem ht]
  rw [← lintegral_iSup h0f j2];congr 1; ext t;by_cases ht:t ∈ Ioo (0:RR) (T:RR)
  · simp only [Set.indicator_of_mem ht]
    refine le_antisymm ?_ (iSup_le fun j=>?_)
    · obtain ⟨M,hM⟩:=(Metric.tendsto_atTop.mp ju) ((T:RR) - t) (by linarith [ht.2])
      have hlt:t < b M:=by
       have:=hM M (le_refl M)
       rw [wo,abs_lt] at this; linarith
      exact le_iSup_of_le M (by simp [Set.indicator_of_mem (show t ∈ Ioo (0:RR) (b M) from ⟨ht.1,hlt⟩)])
    · by_cases htj:t ∈ Ioo (0:RR) (b j)
      · simp [Set.indicator_of_mem htj]
      · simp [Set.indicator_of_notMem htj]
  · simp only [Set.indicator_of_notMem ht]
    symm; refine bot_unique (iSup_le fun j=>?_)
    have ji:t ∉ Ioo (0:RR) (b j):=fun h=>ht ⟨h.1,lt_trans h.2 (kv j)⟩;simp [Set.indicator_of_notMem ji]
 change ∫⁻ t in Ioo (0:RR) (T:RR),G t ≤ _;rw [je];exact iSup_le fun j=>km (jt j) (kv j)
def qb (T:RN):Set Path :=
 {w:Path | ∀ u:RN,u ≤ T->|w u| ≤ 1}
noncomputable def q3 (P:Measure Path) (T:RN):Measure Path :=
 (P (qb T))⁻¹ • P.restrict (qb T)
lemma zc {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) {T:RN} (hT:0 < T) :
  P.real (qb T)=qc (T:RR) 0 0/\P (qb T)=ofReal (qc (T:RR) 0 0):=by
 have h0:=za hB hT (x₀:=0) (by norm_num)
 have heq:{w:Path | ∀ u:RN,u ≤ T->|(0:RR)+w u| ≤ 1}=qb T:=by
  ext w; simp [qb]
 rw [heq] at h0;refine ⟨h0.1,?_⟩
 rw [← h0.1,Measure.real,ENNReal.ofReal_toReal (measure_ne_top P _)]
lemma v8 {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) {T:RN} (hT:0 < T) :
  IsProbabilityMeasure (q3 P T):=by
 refine ⟨?_⟩
 unfold q3;rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
 have h0:0 < qc (T:RR) 0 0 :=
  (qs hB (wn.mpr hT) (x:=0) (by norm_num)).1
 have hP:=(zc hB hT).2;rw [hP];exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h0).ne' wj
def z3 (T:RN):Set Path :=
 {w:Path | ∫⁻ s in Ioc (0:RR) (T:RR),
  ofReal ((qh (T:RR) s (w (toNNReal s))) ^ 2) < ⊤}
lemma qp {s u:RN} (hu:u ≤ s) :
  @Measurable Path RR (past s) _ (fun w:Path=>w u):=by
 refine measurable_iff_comap_le.mpr ?_
 unfold past;rw [BorelSpace.measurable_eq (α:=RR)];exact le_iSup (fun (t:Iic s)=>MeasurableSpace.comap (fun w:Path=>w t.val) (borel RR)) ⟨u,hu⟩
lemma zn (T:RN) :
  @Measurable (Path × RR) RR (@Prod.instMeasurableSpace Path RR (past T) _) _
   (fun p:Path × RR=>p.1 (min (toNNReal p.2) T)):=by
 let _:MeasurableSpace Path:=past T
 let h7:ℕ->RR->RN:=fun k s =>
  min (toNNReal ((Nat.floor (max s 0*(2:RR) ^ k):RR) / (2:RR) ^ k)) T
 let F:ℕ->Path × RR->RR:=fun k p=>p.1 (h7 k p.2)
 have h5:∀ k:ℕ,Measurable (F k):=by
  intro k;let idx:Path × RR->ℕ:=fun p=>Nat.floor (max p.2 0*(2:RR) ^ k)
  have h9:Measurable idx :=
   Nat.measurable_floor.comp ((measurable_snd.max wv).mul wv)
  let g:ℕ->Path × RR->RR:=fun j p=>p.1 (min (toNNReal ((j:RR) / (2:RR) ^ k)) T)
  have hg:∀ j:ℕ,Measurable (g j):=fun j =>
   (qp (min_le_right _ T)).comp measurable_fst
  have hEq:F k=fun p=>g (idx p) p:=by ext p; rfl
  rw [hEq];intro S hS
  have h8:(fun p=>g (idx p) p) ⁻¹' S=⋃ j:ℕ,(idx ⁻¹' {j}) ∩ (g j ⁻¹' S):=by
   ext p; simp
  rw [h8];exact MeasurableSet.iUnion fun j=>(h9 (measurableSet_singleton j)).inter (hg j hS)
 have h6:∀ p:Path × RR,Tendsto (fun k:ℕ=>F k p) atTop (𝓝 (p.1 (min (toNNReal p.2) T))):=by
  intro ⟨w,s⟩;refine (w.continuous.tendsto _).comp ?_
  refine Tendsto.min ?_ tendsto_const_nhds;refine NNReal.tendsto_coe.mp ?_
  have h3:Tendsto (fun k:ℕ=>(Nat.floor (max s 0*(2:RR) ^ k):RR) / (2:RR) ^ k)
    atTop (𝓝 (max s 0)):=by
   rw [Metric.tendsto_atTop];intro ε hε
   have ha:Tendsto (fun k:ℕ=>(1:RR) / (2:RR) ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
   obtain ⟨K,hK⟩:=(Metric.tendsto_atTop.mp ha) ε hε;refine ⟨K,fun k hk=>?_⟩
   have h0:(0:RR) < (2:RR) ^ k:=by positivity
   have hnn:0 ≤ max s 0*(2:RR) ^ k:=mul_nonneg (le_max_right _ _) (ww h0);have h1:(Nat.floor (max s 0*(2:RR) ^ k):RR) ≤ max s 0*(2:RR) ^ k:=Nat.floor_le hnn;have h2:max s 0*(2:RR) ^ k < (Nat.floor (max s 0*(2:RR) ^ k):RR)+1:=Nat.lt_floor_add_one _
   have hle:(Nat.floor (max s 0*(2:RR) ^ k):RR) / (2:RR) ^ k ≤ max s 0 :=
    (div_le_iff₀ h0).mpr h1
   have hgt:max s 0 - (Nat.floor (max s 0*(2:RR) ^ k):RR) / (2:RR) ^ k < 1 / (2:RR) ^ k:=by
    have:max s 0*(2:RR) ^ k - (Nat.floor (max s 0*(2:RR) ^ k):RR) < 1:=by linarith
    have:=div_lt_div_of_pos_right this h0
    rw [sub_div,mul_div_cancel_right₀ _ (ne_of_gt h0)] at this;exact this
   have hKk:=hK k hk;rw [wo,sub_zero,wq (div_pos one_pos h0)] at hKk;rw [wo,abs_of_nonpos (by linarith),neg_sub]
   linarith
  have h4:(fun k:ℕ=>((toNNReal ((Nat.floor (max s 0*(2:RR) ^ k):RR) / (2:RR) ^ k):RN):RR)) =
    fun k=>(Nat.floor (max s 0*(2:RR) ^ k):RR) / (2:RR) ^ k:=by
   ext k; exact Real.coe_toNNReal _ (by positivity)
  rw [h4];simpa [Real.coe_toNNReal'] using h3
 exact measurable_of_tendsto_metrizable h5 (tendsto_pi_nhds.mpr h6)
lemma zp (T:RN) :
  @MeasurableSet Path (past T) (z3 T):=by
 let _:MeasurableSpace Path:=past T
 have h0:Measurable (fun p:Path × RR =>
   ofReal ((qh (T:RR) p.2 (p.1 (min (toNNReal p.2) T))) ^ 2)) :=
  ENNReal.measurable_ofReal.comp
   (((q0 (T:RR)).comp (measurable_snd.prodMk (zn T))).pow_const 2)
 have h1:Measurable (fun w:Path =>
   ∫⁻ s in Ioc (0:RR) (T:RR),
    ofReal ((qh (T:RR) s (w (min (toNNReal s) T))) ^ 2)) :=
  Measurable.lintegral_prod_right' h0
 have heq:z3 T=(fun w:Path=>∫⁻ s in Ioc (0:RR) (T:RR),
   ofReal ((qh (T:RR) s (w (min (toNNReal s) T))) ^ 2)) ⁻¹' Iio (⊤:RE):=by
  ext w; simp only [z3,Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_Iio]
  have h2:∫⁻ s in Ioc (0:RR) (T:RR),ofReal ((qh (T:RR) s (w (toNNReal s))) ^ 2) =
    ∫⁻ s in Ioc (0:RR) (T:RR),ofReal ((qh (T:RR) s (w (min (toNNReal s) T))) ^ 2):=by
   refine setLIntegral_congr_fun wc fun s hs=>?_
   have hle:toNNReal s ≤ T:=by
    rw [← wl,Real.coe_toNNReal s (ww hs.1)]; exact hs.2
   rw [min_eq_left hle]
  rw [h2]
 rw [heq];have h3:Iio (⊤:RE)=({⊤}:Set RE)ᶜ:=by ext x; simp [lt_top_iff_ne_top]
 rw [h3];exact h1 (measurableSet_singleton (⊤:RE)).compl
lemma ye (T:RN):MeasurableSet (z3 T) :=
 qt T _ (zp T)
lemma v4 {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) {T:RN} (hT:0 < T) :
  ∀ᵐ w ∂(P.restrict (qb T)),w ∈ z3 T:=by
 have hbd:=xm hB hT
 have hlt:∫⁻ w in qb T,
   ((1 / 2:RE)*∫⁻ t in Ioc (0:RR) (T:RR),
    ofReal ((qh (T:RR) t (w (toNNReal t))) ^ 2)) ∂P < ⊤ :=
  lt_of_le_of_lt hbd wk
 filter_upwards [ae_lt_top' (by
  have h0:Measurable (fun p:Path × RR=>p.1 (toNNReal p.2)) :=
   (continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))).measurable
  have hm:Measurable (fun p:Path × RR =>
    ofReal ((qh (T:RR) p.2 (p.1 (toNNReal p.2))) ^ 2)) :=
   ENNReal.measurable_ofReal.comp
    (((q0 (T:RR)).comp (measurable_snd.prodMk h0)).pow_const 2)
  exact (measurable_const.mul (Measurable.lintegral_prod_right' hm)).aemeasurable) hlt.ne] with w hw
 change ∫⁻ t in Ioc (0:RR) (T:RR),ofReal ((qh (T:RR) t (w (toNNReal t))) ^ 2) < ⊤;by_contra htop
 rw [not_lt,top_le_iff] at htop;rw [htop,ENNReal.mul_top (ENNReal.div_ne_zero.mpr ⟨one_ne_zero,ENNReal.ofNat_ne_top⟩)] at hw;exact lt_irrefl ⊤ hw
lemma vv {T:RN} {w:Path} (hw:w ∈ z3 T) :
  IntegrableOn (fun s:RR=>qh (T:RR) s (w (toNNReal s))) (Ioc (0:RR) (T:RR)) volume:=by
 have hm:Measurable (fun s:RR=>qh (T:RR) s (w (toNNReal s))) :=
  (q0 (T:RR)).comp
   (measurable_id.prodMk (w.continuous.measurable.comp continuous_real_toNNReal.measurable))
 refine ⟨hm.aestronglyMeasurable,?_⟩
 rw [HasFiniteIntegral]
 have hle:∀ s:RR,‖qh (T:RR) s (w (toNNReal s))‖ₑ ≤
   (1:RE)+ofReal ((qh (T:RR) s (w (toNNReal s))) ^ 2):=by
  intro s;rw [Real.enorm_eq_ofReal_abs,← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (wr _)];refine wh ?_
  have:(|qh (T:RR) s (w (toNNReal s))| - 1) ^ 2 ≥ 0:=wr _
  have hsq:|qh (T:RR) s (w (toNNReal s))| ^ 2=(qh (T:RR) s (w (toNNReal s))) ^ 2 :=
   sq_abs _
  nlinarith
 calc ∫⁻ s in Ioc (0:RR) (T:RR),‖qh (T:RR) s (w (toNNReal s))‖ₑ
     ≤ ∫⁻ s in Ioc (0:RR) (T:RR),
         ((1:RE)+ofReal ((qh (T:RR) s (w (toNNReal s))) ^ 2)) :=
       lintegral_mono hle
   _ = (∫⁻ _s in Ioc (0:RR) (T:RR),(1:RE)) +
       ∫⁻ s in Ioc (0:RR) (T:RR),ofReal ((qh (T:RR) s (w (toNNReal s))) ^ 2) :=
       lintegral_add_left wv _
   _ < ⊤:=by
       rw [setLIntegral_one,Real.volume_Ioc,sub_zero];exact ENNReal.add_lt_top.mpr ⟨wk,hw⟩
noncomputable def qe (T:RN) (w:Path):Path :=
 open Classical in
 if hw:w ∈ z3 T then
  ⟨fun t:RN=>w t - ∫ s in (0:RR)..(min (t:RR) (T:RR)),
    (Ioc (0:RR) (T:RR)).indicator (fun r=>qh (T:RR) r (w (toNNReal r))) s,by
   have h0:Integrable ((Ioc (0:RR) (T:RR)).indicator
     (fun r=>qh (T:RR) r (w (toNNReal r)))) volume :=
    (integrable_indicator_iff wc).mpr (vv hw)
   have h1:Continuous (fun u:RR=>∫ s in (0:RR)..u,
     (Ioc (0:RR) (T:RR)).indicator (fun r=>qh (T:RR) r (w (toNNReal r))) s) :=
    intervalIntegral.continuous_primitive (fun a b=>h0.intervalIntegrable) 0
   exact w.continuous.sub (h1.comp (NNReal.continuous_coe.min wz))⟩
 else w
noncomputable def zb (T t:RN) (w:Path):RR :=
 w t - ∫ s in Ioc (0:RR) (min (t:RR) (T:RR)),qh (T:RR) s (w (min (toNNReal s) t))
lemma qx {T:RN} {w:Path} (hw:w ∈ z3 T) (t:RN) :
  qe T w t=w t - ∫ s in (0:RR)..(min (t:RR) (T:RR)),
   qh (T:RR) s (w (toNNReal s)):=by
 classical
 simp only [qe,dif_pos hw,ContinuousMap.coe_mk];congr 1;have h0:(0:RR) ≤ min (t:RR) (T:RR):=le_min t.2 T.2;rw [wb h0,wb h0];refine setIntegral_congr_fun wc fun s hs=>?_
 have hs':s ∈ Ioc (0:RR) (T:RR):=⟨hs.1,le_trans hs.2 (min_le_right _ _)⟩;exact Set.indicator_of_mem hs' _
lemma vy {T:RN} {w:Path} (hw:w ∈ z3 T) (t:RN) :
  zb T t w=qe T w t:=by
 rw [zb,qx hw t];congr 1;rw [wb (le_min (y8 t) (y8 T))];refine setIntegral_congr_fun wc fun s hs=>?_
 have hle:toNNReal s ≤ t:=by
  rw [← wl,Real.coe_toNNReal s (ww hs.1)];exact le_trans hs.2 (min_le_left _ _)
 rw [min_eq_left hle]
lemma vt {T t s:RN} (hts:t ≤ s) :
  @Measurable Path RR (past s) _ (zb T t):=by
 let _:MeasurableSpace Path:=past s;have h1:Measurable (fun w:Path=>w t):=qp hts
 have h3:Measurable (fun p:Path × RR=>qh (T:RR) p.2 (p.1 (min (toNNReal p.2) t))):=by
  have h2:=zn t
  have h0:@Prod.instMeasurableSpace Path RR (past t) _ ≤
    @Prod.instMeasurableSpace Path RR (past s) _ :=
   sup_le ((MeasurableSpace.comap_mono (v0 hts)).trans le_sup_left) le_sup_right
  exact (q0 (T:RR)).comp (measurable_snd.prodMk (h2.mono h0 le_rfl))
 exact h1.sub h3.stronglyMeasurable.integral_prod_right'.measurable
lemma yf {T:RN} {w:Path} (hw:w ∈ z3 T) {t1 t2:RN}
  (ht1:T ≤ t1) (ht2:T ≤ t2) :
  qe T w t2 - qe T w t1=w t2 - w t1:=by
 rw [qx hw t2,qx hw t1,
  min_eq_right (wl.mpr ht2),min_eq_right (wl.mpr ht1)]
 ring
lemma vq (T:RN) {t:RN} (ht:t ≤ T) :
  @Measurable Path RR (past T) _ (fun w:Path=>qe T w t):=by
 classical
 let _:MeasurableSpace Path:=past T;have h1:Measurable (fun w:Path=>w t):=qp ht;have h0:Measurable (zb T t):=vt ht
 have heq:(fun w:Path=>qe T w t)=fun w =>
   if w ∈ z3 T then zb T t w else w t:=by
  ext w;by_cases hw:w ∈ z3 T
  · simp only [hw,↓reduceIte,vy hw t]
  · simp [qe,hw]
 rw [heq];exact Measurable.ite (zp T) h0 h1
lemma vg (T:RN):Measurable (qe T):=by
 classical
 refine measurable_iff_comap_le.mpr ?_
 change MeasurableSpace.comap (qe T) (borel Path) ≤ borel Path;conv_lhs=>rw [vh]
 rw [MeasurableSpace.comap_iSup];refine iSup_le fun t=>?_
 rw [MeasurableSpace.comap_comp];refine measurable_iff_comap_le.mp ?_
 have h1:Measurable (fun w:Path=>w t):=qa t
 have h0:Measurable (zb T t) :=
  (vt (le_refl t)).mono (qt t) le_rfl
 have heq:(fun w:Path=>qe T w t)=fun w =>
   if w ∈ z3 T then zb T t w else w t:=by
  ext w;by_cases hw:w ∈ z3 T
  · simp only [hw,↓reduceIte,vy hw t]
  · simp [qe,hw]
 change Measurable (fun w:Path=>qe T w t);rw [heq];exact Measurable.ite (ye T) h0 h1
lemma v6 {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) (t0:RN)
  {α:Type*} [MeasurableSpace α] {f:Path->α}
  (hf:@Measurable Path α (past t0) _ f) :
  IndepFun (fun w:Path=>fun t:RN=>w (t0+t) - w t0) f P:=by
 have h0:=hB.toIsPreBrownianReal.indepFun_shift t0;rw [IndepFun_iff_Indep] at h0 ⊢;refine indep_of_indep_of_le_right h0 ?_
 rw [← vi t0];exact hf.comap_le
lemma xk {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) {Δ:RN} (hΔ:0 < Δ) {δ sgn:RR}
  (hδ:0 < δ) (ki:sgn ^ 2=1) :
  P.real {w:Path | ∃ u:RN,u ≤ Δ/\δ < sgn*w u} ≤ Real.exp (-δ ^ 2 / (2*(Δ:RR))):=by
 have hΔ_pos:(0:RR) < (Δ:RR):=wn.mpr hΔ;let lam:RR:=δ / (Δ:RR);have hh:0 < lam:=div_pos hδ hΔ_pos
 have ka:∀ m:ℕ,
   P.real {w:Path | ∃ j:ℕ,j ≤ 2 ^ m/\δ ≤ sgn*w (((j:RN) / (2 ^ m:RN))*Δ)} ≤
    Real.exp (-δ ^ 2 / (2*(Δ:RR))):=by
  intro m;let N:ℕ:=2 ^ m;have k4:(0:RN) < (N:RN):=by exact_mod_cast (pow_pos (by norm_num:0 < 2) m)
  let t:ℕ->RN:=fun j=>((j:RN) / (N:RN))*Δ
  have hc:∀ j ≤ N,t j ≤ Δ:=by
   intro j hj;dsimp only [t];have h1:(j:RN) / (N:RN) ≤ 1:=(div_le_one k4).mpr (by exact_mod_cast hj)
   calc ((j:RN) / (N:RN))*Δ ≤ 1*Δ:=wu h1 zero_le
     _ = Δ:=one_mul Δ
  have hp:∀ i j,i ≤ j->t i ≤ t j:=fun i j hij =>
   wu (div_le_div_of_nonneg_right (by exact_mod_cast hij) zero_le) zero_le
  let E:ℕ->Set Path:=fun j=>{w:Path | (∀ i < j,sgn*w (t i) < δ)/\δ ≤ sgn*w (t j)}
  have h9:∀ j:ℕ,@MeasurableSet Path (past (t j)) (E j):=by
   intro j;let _:MeasurableSpace Path:=past (t j)
   have heq:E j=(⋂ i ∈ wx j,{w:Path | sgn*w (t i) < δ}) ∩ {w:Path | δ ≤ sgn*w (t j)}:=by
    ext w; simp [E,Finset.mem_range]
   rw [heq]
   refine (MeasurableSet.biInter (Finset.countable_toSet _) fun i hi=>?_).inter
    ((measurable_const.mul (qp (le_refl (t j)))) measurableSet_Ici)
   have hi':i < j:=Finset.mem_range.mp hi;exact (measurable_const.mul (qp (hp i j (ww hi')))) measurableSet_Iio
  have h0:∀ j:ℕ,MeasurableSet (E j):=fun j=>qt (t j) _ (h9 j)
  have ha:∀ ⦃i j:ℕ⦄,i ≠ j->Disjoint (E i) (E j):=by
   intro i j hij;rw [Set.disjoint_left];intro w hi hj;rcases lt_or_gt_of_ne hij with hlt | hgt
   · exact not_lt.mpr hi.2 (hj.1 i hlt)
   · exact not_lt.mpr hj.2 (hi.1 j hgt)
  have hn:{w:Path | ∃ j:ℕ,j ≤ N/\δ ≤ sgn*w (t j)}=⋃ j ∈ wx (N+1),E j:=by
   ext w;simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Finset.mem_range,Nat.lt_succ_iff];constructor
   · rintro ⟨j,hj,hw⟩
     classical
     let k:=Nat.find (⟨j,hw⟩:∃ r,δ ≤ sgn*w (t r));have hs:δ ≤ sgn*w (t k):=Nat.find_spec (⟨j,hw⟩:∃ r,δ ≤ sgn*w (t r));have k8:k ≤ j:=Nat.find_min' _ hw;have k2:∀ i < k,sgn*w (t i) < δ:=fun i hi=>not_le.mp (Nat.find_min _ hi);exact ⟨k,le_trans k8 hj,k2,hs⟩
   · rintro ⟨j,hj,_,hw⟩; exact ⟨j,hj,hw⟩
  have hq:∀ j ≤ N,
    ofReal (Real.exp (lam*δ))*P (E j) ≤
     ∫⁻ w in E j,ofReal (Real.exp (lam*(sgn*w Δ))) ∂P:=by
   intro j hj
   have h6:Measure.map (fun w:Path=>w Δ - w (t j)) P=gaussianReal 0 (Δ - t j):=by
    have hl:=(hB.toIsPreBrownianReal.hasLaw_sub Δ (t j)).map_eq
    have hnd:nndist (Δ:RR) (t j:RR)=Δ - t j:=by
     ext
     simp only [coe_nndist,wo,NNReal.coe_sub (hc j hj)];exact wp (sub_nonneg.mpr (wl.mpr (hc j hj)))
    exact hl.trans (congrArg (gaussianReal 0) hnd)
   have h7:IndepFun
     (fun w:Path=>(E j).indicator (fun u=>ofReal (Real.exp (lam*(sgn*u (t j))))) w)
     (fun w:Path=>ofReal (Real.exp (lam*(sgn*(w Δ - w (t j)))))) P:=by
    have hx:@Measurable Path RE (past (t j)) _
      ((E j).indicator (fun u=>ofReal (Real.exp (lam*(sgn*u (t j)))))):=by
     let _:MeasurableSpace Path:=past (t j)
     exact (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul (measurable_const.mul (qp (le_refl _)))))).indicator (h9 j)
    have km:=(v6 hB (t j) hx).symm
    have hb:Measurable (fun f:RN->RR=>ofReal (Real.exp (lam*(sgn*f (Δ - t j))))) :=
     ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (measurable_const.mul (measurable_pi_apply (Δ - t j)))))
    have ke:=km.comp wy hb
    have kc:(fun w:Path=>ofReal (Real.exp (lam*(sgn*(w (t j+(Δ - t j)) - w (t j)))))) =
      fun w:Path=>ofReal (Real.exp (lam*(sgn*(w Δ - w (t j))))):=by
     ext w; rw [add_tsub_cancel_of_le (hc j hj)]
    simpa [Function.comp_def,kc] using ke
   have he:∫⁻ w in E j,ofReal (Real.exp (lam*(sgn*w Δ))) ∂P =
     (∫⁻ w in E j,ofReal (Real.exp (lam*(sgn*w (t j)))) ∂P) *
      (∫⁻ w,ofReal (Real.exp (lam*(sgn*(w Δ - w (t j))))) ∂P):=by
    rw [← lintegral_indicator (h0 j),← lintegral_indicator (h0 j)]
    have kd:(E j).indicator (fun w:Path=>ofReal (Real.exp (lam*(sgn*w Δ)))) =
      fun w=>((E j).indicator (fun u=>ofReal (Real.exp (lam*(sgn*u (t j))))) w) *
       ofReal (Real.exp (lam*(sgn*(w Δ - w (t j))))):=by
     ext w;by_cases hw:w ∈ E j
     · simp only [Set.indicator_of_mem hw]
       rw [← wg (ww (y7 _)),← Real.exp_add];congr 2; ring
     · simp [Set.indicator_of_notMem hw]
    rw [kd]
    have hm1:Measurable ((E j).indicator (fun u:Path=>ofReal (Real.exp (lam*(sgn*u (t j)))))) :=
     (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (measurable_const.mul (qa (t j)))))).indicator (h0 j)
    have hm2:Measurable (fun w:Path=>ofReal (Real.exp (lam*(sgn*(w Δ - w (t j)))))) :=
     ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (measurable_const.mul ((qa Δ).sub (qa (t j))))))
    exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hm1 hm2 h7
   have hr:(1:RE) ≤ ∫⁻ w,ofReal (Real.exp (lam*(sgn*(w Δ - w (t j))))) ∂P:=by
    have hf:=mgf_gaussianReal h6 (lam*sgn);rw [mgf] at hf
    have h5:∀ w:Path,Real.exp (lam*(sgn*(w Δ - w (t j)))) =
      Real.exp ((lam*sgn)*(w Δ - w (t j))):=fun w=>by congr 1; ring
    simp_rw [h5]
    have k3:Integrable (fun w:Path=>Real.exp ((lam*sgn)*(w Δ - w (t j)))) P:=by
     have h1:Integrable (fun z:RR=>Real.exp ((lam*sgn)*z)) (gaussianReal 0 (Δ - t j)) :=
      integrable_exp_mul_gaussianReal (lam*sgn)
     rw [← h6] at h1
     exact (integrable_map_measure h1.aestronglyMeasurable
      ((qa Δ).sub (qa (t j))).aemeasurable).mp h1
    rw [← ofReal_integral_eq_lintegral_ofReal k3 (wa fun _=>ww (y7 _)),
     hf,← ENNReal.ofReal_one]
    refine wh ?_
    have hnn:0 ≤ (0:RR)*(lam*sgn)+↑(Δ - t j)*(lam*sgn) ^ 2 / 2:=by
     simp only [zero_mul,zero_add]; positivity
    exact Real.one_le_exp hnn
   have kk:ofReal (Real.exp (lam*δ))*P (E j) ≤
     ∫⁻ w in E j,ofReal (Real.exp (lam*(sgn*w (t j)))) ∂P:=by
    calc ofReal (Real.exp (lam*δ))*P (E j)
        = ∫⁻ _w in E j,ofReal (Real.exp (lam*δ)) ∂P:=by rw [setLIntegral_const]
      _ ≤ ∫⁻ w in E j,ofReal (Real.exp (lam*(sgn*w (t j)))) ∂P:=by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem (h0 j)] with w hw
          exact wh (Real.exp_le_exp.mpr (wt hw.2 (ww hh)))
   rw [he]
   calc ofReal (Real.exp (lam*δ))*P (E j)
       = (ofReal (Real.exp (lam*δ))*P (E j))*1:=(mul_one _).symm
     _ ≤ (∫⁻ w in E j,ofReal (Real.exp (lam*(sgn*w (t j)))) ∂P) *
         (∫⁻ w,ofReal (Real.exp (lam*(sgn*(w Δ - w (t j))))) ∂P) :=
       mul_le_mul' kk hr
  have h8:ofReal (Real.exp (lam*δ))*P (⋃ j ∈ wx (N+1),E j) ≤
    ∫⁻ w,ofReal (Real.exp (lam*(sgn*w Δ))) ∂P:=by
   rw [measure_biUnion_finset (fun i _ j _ hij=>ha hij) (fun j _=>h0 j),Finset.mul_sum]
   calc ∑ j ∈ wx (N+1),ofReal (Real.exp (lam*δ))*P (E j)
       ≤ ∑ j ∈ wx (N+1),∫⁻ w in E j,ofReal (Real.exp (lam*(sgn*w Δ))) ∂P :=
         Finset.sum_le_sum fun j hj=>hq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
     _ = ∫⁻ w in ⋃ j ∈ wx (N+1),E j,ofReal (Real.exp (lam*(sgn*w Δ))) ∂P :=
         (lintegral_biUnion_finset (fun i _ j _ hij=>ha hij) (fun j _=>h0 j) _).symm
     _ ≤ ∫⁻ w,ofReal (Real.exp (lam*(sgn*w Δ))) ∂P:=setLIntegral_le_lintegral _ _
  have kg:∫⁻ w,ofReal (Real.exp (lam*(sgn*w Δ))) ∂P =
    ofReal (Real.exp ((Δ:RR)*lam ^ 2 / 2)):=by
   have k7:Measure.map (fun w:Path=>w Δ) P=gaussianReal 0 Δ :=
    (hB.toIsPreBrownianReal.hasLaw_eval Δ).map_eq
   have hf:=mgf_gaussianReal k7 (lam*sgn);rw [mgf] at hf
   have h5:∀ w:Path,Real.exp (lam*(sgn*w Δ)) =
     Real.exp ((lam*sgn)*w Δ):=fun w=>by congr 1; ring
   simp_rw [h5]
   have k3:Integrable (fun w:Path=>Real.exp ((lam*sgn)*w Δ)) P:=by
    have h1:Integrable (fun z:RR=>Real.exp ((lam*sgn)*z)) (gaussianReal 0 Δ) :=
     integrable_exp_mul_gaussianReal (lam*sgn)
    rw [← k7] at h1;exact (integrable_map_measure h1.aestronglyMeasurable (qa Δ).aemeasurable).mp h1
   rw [← ofReal_integral_eq_lintegral_ofReal k3 (wa fun _=>ww (y7 _)),
    hf,zero_mul,zero_add]
   congr 2; rw [mul_pow,ki,mul_one]
  rw [kg,← hn] at h8
  have hd:Real.exp (lam*δ)*P.real {w:Path | ∃ j:ℕ,j ≤ N/\δ ≤ sgn*w (t j)} ≤
    Real.exp ((Δ:RR)*lam ^ 2 / 2):=by
   have h1:=ENNReal.toReal_mono wj h8
   rw [ENNReal.toReal_mul,wi (ww (y7 _)),
    wi (ww (y7 _))] at h1
   exact h1
  have hk:P.real {w:Path | ∃ j:ℕ,j ≤ N/\δ ≤ sgn*w (t j)} ≤
    Real.exp ((Δ:RR)*lam ^ 2 / 2) / Real.exp (lam*δ) :=
   (le_div_iff₀' (y7 _)).mpr hd
  rw [← Real.exp_sub] at hk
  have ht:(Δ:RR)*lam ^ 2 / 2 - lam*δ=-δ ^ 2 / (2*(Δ:RR)):=by
   dsimp only [lam]; field_simp [ne_of_gt hΔ_pos]; ring
  rw [ht] at hk;dsimp only [N,t] at hk;push_cast at hk;exact hk
 let G:ℕ->Set Path:=fun m =>
  {w:Path | ∃ j:ℕ,j ≤ 2 ^ m/\δ ≤ sgn*w (((j:RN) / (2 ^ m:RN))*Δ)}
 have hv:Monotone G:=by
  intro m1 m2 hle w ⟨j,hj,hw⟩;refine ⟨j*2 ^ (m2 - m1),?_,?_⟩
  · calc j*2 ^ (m2 - m1) ≤ 2 ^ m1*2 ^ (m2 - m1):=Nat.mul_le_mul_right _ hj
     _ = 2 ^ m2:=by rw [← pow_add,Nat.add_sub_of_le hle]
  · have kb:(((j*2 ^ (m2 - m1):ℕ):RN) / (2 ^ m2:RN))=((j:RN) / (2 ^ m1:RN)):=by
     have kj:(2 ^ m2:RN)=(2 ^ m1:RN)*(2 ^ (m2 - m1):RN):=by
      rw [← pow_add,Nat.add_sub_of_le hle]
     push_cast;rw [kj,mul_div_mul_right _ _ (by positivity)]
    rwa [kb]
 have kh:{w:Path | ∃ u:RN,u ≤ Δ/\δ < sgn*w u} ⊆ ⋃ m:ℕ,G m:=by
  rintro w ⟨u,hu,hwu⟩;have k0:ContinuousAt (fun r:RN=>sgn*w r) u:=(continuous_const.mul w.continuous).continuousAt;rw [Metric.continuousAt_iff] at k0;obtain ⟨η,hη_pos,hη⟩:=k0 (sgn*w u - δ) (sub_pos.mpr hwu)
  obtain ⟨m,hm⟩:∃ m:ℕ,(Δ:RR) / (2:RR) ^ m < η:=by
   have kl:Tendsto (fun m:ℕ=>(Δ:RR) / (2:RR) ^ m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
   obtain ⟨m,hm⟩:=(Metric.tendsto_atTop.mp kl) η hη_pos;refine ⟨m,?_⟩
   have:=hm m (le_refl m)
   rw [wo,sub_zero,wq (div_pos hΔ_pos (by positivity))] at this
   exact this
  let x:RR:=((u:RR) / (Δ:RR))*(2:RR) ^ m;have hy:0 ≤ x:=by positivity
  have k5:x ≤ (2:RR) ^ m:=by
   dsimp only [x];have h1:(u:RR) / (Δ:RR) ≤ 1:=(div_le_one hΔ_pos).mpr (wl.mpr hu);nlinarith [show (0:RR) < (2:RR) ^ m by positivity]
  let j:ℕ:=Nat.floor x
  have k9:j ≤ 2 ^ m:=by
   have:(j:RR) ≤ (2:RR) ^ m:=le_trans (Nat.floor_le hy) k5
   exact_mod_cast this
  let v:RN:=((j:RN) / (2 ^ m:RN))*Δ
  have ho:dist v u < η:=by
   rw [NNReal.dist_eq];have k1:(v:RR)=((j:RR) / (2:RR) ^ m)*(Δ:RR):=by dsimp only [v]; push_cast; rfl
   rw [k1];have hj1:(j:RR) ≤ x:=Nat.floor_le hy;have hj2:x < (j:RR)+1:=Nat.lt_floor_add_one x;have hz:(0:RR) < (2:RR) ^ m:=by positivity
   have kf:((j:RR) / (2:RR) ^ m)*(Δ:RR) ≤ (u:RR):=by
    have:(j:RR)*(Δ:RR) ≤ (u:RR)*(2:RR) ^ m:=by
     dsimp only [x] at hj1;have:=wu hj1 (ww hΔ_pos)
     have heq:(u:RR) / (Δ:RR)*(2:RR) ^ m*(Δ:RR)=(u:RR)*(2:RR) ^ m:=by
      field_simp [ne_of_gt hΔ_pos]
     linarith
    rw [div_mul_eq_mul_div,div_le_iff₀ hz]; exact this
   have k6:(u:RR) - ((j:RR) / (2:RR) ^ m)*(Δ:RR) < (Δ:RR) / (2:RR) ^ m:=by
    dsimp only [x] at hj2
    have h1:(u:RR)*(2:RR) ^ m / (Δ:RR) < (j:RR)+1:=by
     have heq:(u:RR) / (Δ:RR)*(2:RR) ^ m=(u:RR)*(2:RR) ^ m / (Δ:RR):=by ring
     linarith
    have h2:(u:RR)*(2:RR) ^ m < ((j:RR)+1)*(Δ:RR):=(div_lt_iff₀ hΔ_pos).mp h1;have h3:(u:RR) < ((j:RR)+1)*(Δ:RR) / (2:RR) ^ m:=(lt_div_iff₀ hz).mpr h2
    have h4:((j:RR)+1)*(Δ:RR) / (2:RR) ^ m - ((j:RR) / (2:RR) ^ m)*(Δ:RR) =
      (Δ:RR) / (2:RR) ^ m:=by ring
    linarith
   rw [abs_of_nonpos (by linarith),neg_sub]
   linarith
  have hwv:=hη ho;rw [wo,abs_lt] at hwv;exact Set.mem_iUnion.mpr ⟨m,j,k9,by linarith⟩
 have hg:P {w:Path | ∃ u:RN,u ≤ Δ/\δ < sgn*w u} ≤
   ofReal (Real.exp (-δ ^ 2 / (2*(Δ:RR)))):=by
  calc P {w:Path | ∃ u:RN,u ≤ Δ/\δ < sgn*w u}
      ≤ P (⋃ m:ℕ,G m):=measure_mono kh
    _ = ⨆ m:ℕ,P (G m):=hv.measure_iUnion
    _ ≤ ofReal (Real.exp (-δ ^ 2 / (2*(Δ:RR)))):=by
        refine iSup_le fun m=>?_
        rw [← ENNReal.ofReal_toReal (measure_ne_top P (G m))];exact wh (ka m)
 have hd:=ENNReal.toReal_mono wj hg;rwa [wi (ww (y7 _))] at hd
lemma yl {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) {Δ:RN} (hΔ:0 < Δ) {δ:RR} (hδ:0 < δ) :
  P.real {w:Path | ∃ u:RN,u ≤ Δ/\δ < |w u|} ≤ 2*Real.exp (-δ ^ 2 / (2*(Δ:RR))):=by
 have h1:=xk hB hΔ hδ (sgn:=1) (by norm_num)
 have h2:=xk hB hΔ hδ (sgn:=-1) (by norm_num)
 have h3:{w:Path | ∃ u:RN,u ≤ Δ/\δ < |w u|} ⊆
   {w:Path | ∃ u:RN,u ≤ Δ/\δ < (1:RR)*w u} ∪
   {w:Path | ∃ u:RN,u ≤ Δ/\δ < (-1:RR)*w u}:=by
  rintro w ⟨u,hu,hwu⟩;rcases lt_abs.mp hwu with hpos | hneg
  · exact Or.inl ⟨u,hu,by linarith⟩
  · exact Or.inr ⟨u,hu,by linarith⟩
 have hle:P {w:Path | ∃ u:RN,u ≤ Δ/\δ < |w u|} ≤
   P {w:Path | ∃ u:RN,u ≤ Δ/\δ < (1:RR)*w u} +
   P {w:Path | ∃ u:RN,u ≤ Δ/\δ < (-1:RR)*w u} :=
  le_trans (measure_mono h3) (measure_union_le _ _)
 have h0:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _,measure_ne_top P _⟩) hle;rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at h0;simp only [Measure.real] at h1 h2 ⊢;linarith
lemma vr (u:RR):|Real.exp u - 1 - u| ≤ u ^ 2*Real.exp |u|:=by
 have hge:0 ≤ Real.exp u - 1 - u:=by linarith [Real.add_one_le_exp u]
 rw [wp hge];rcases le_total 0 u with hu | hu
 · rw [wp hu]
   let g:RR->RR:=fun t=>Real.exp t - 1 - t - (t ^ 2 / 2)*Real.exp u;let g':RR->RR:=fun t=>Real.exp t - 1 - t*Real.exp u
   have h2:AntitoneOn g' (Icc 0 u):=by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 u) ?_ ?_ ?_
    · exact ((Real.continuous_exp.sub wz).sub (continuous_id.mul wz)).continuousOn
    · exact ((Real.differentiable_exp.sub (differentiable_const _)).sub
       (differentiable_id.mul (differentiable_const _))).differentiableOn
    · intro t ht
      have hd:HasDerivAt g' (Real.exp t - Real.exp u) t:=by
       have h1:=((Real.hasDerivAt_exp t).sub_const 1).sub ((hasDerivAt_id t).mul_const (Real.exp u));exact h1.congr_deriv (by ring)
      rw [hd.deriv];exact sub_nonpos.mpr (Real.exp_le_exp.mpr (interior_subset ht).2)
   have h4:AntitoneOn g (Icc 0 u):=by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 u) ?_ ?_ ?_
    · exact (((Real.continuous_exp.sub wz).sub w0).sub
       (((continuous_pow 2).div_const 2).mul wz)).continuousOn
    · exact (((Real.differentiable_exp.sub (differentiable_const _)).sub differentiable_id).sub
       (((differentiable_pow 2).div_const 2).mul (differentiable_const _))).differentiableOn
    · intro t ht
      have hd:HasDerivAt g (g' t) t:=by
       have h1:=(((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)).sub
        ((((hasDerivAt_pow 2 t).div_const 2).mul_const (Real.exp u)))
       exact h1.congr_deriv (by dsimp only [g']; ring)
      rw [hd.deriv];have h0:g' 0=0:=by simp [g']
      rw [← h0];exact h2 ⟨le_refl 0,hu⟩ (interior_subset ht) (interior_subset ht).1
   have hgu:g u ≤ g 0:=h4 ⟨le_refl 0,hu⟩ ⟨hu,le_refl u⟩ hu;have hg0:g 0=0:=by simp [g]
   rw [hg0] at hgu;dsimp only [g] at hgu;have hnn:0 ≤ u ^ 2*Real.exp u:=by positivity
   linarith
 · rw [abs_of_nonpos hu]
   let v:RR:=-u;have hv:0 ≤ v:=neg_nonneg.mpr hu;let h:RR->RR:=fun t=>Real.exp (-t) - 1+t - t ^ 2 / 2
   have h3:AntitoneOn h (Icc 0 v):=by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 v) ?_ ?_ ?_
    · exact (((Real.continuous_exp.comp continuous_neg).sub wz).add w0 |>.sub
       ((continuous_pow 2).div_const 2)).continuousOn
    · exact (((Real.differentiable_exp.comp differentiable_neg).sub (differentiable_const _)).add differentiable_id |>.sub
       ((differentiable_pow 2).div_const 2)).differentiableOn
    · intro t _
      have hd:HasDerivAt h (-Real.exp (-t)+1 - t) t:=by
       have h6:HasDerivAt (fun x:RR=>-x) (-1) t:=(hasDerivAt_id t).neg
       have h1:=(((Real.hasDerivAt_exp (-t)).comp t h6).sub_const 1).add (hasDerivAt_id t) |>.sub
        ((hasDerivAt_pow 2 t).div_const 2)
       exact h1.congr_deriv (by ring)
      rw [hd.deriv];linarith [Real.add_one_le_exp (-t)]
   have hhv:h v ≤ h 0:=h3 ⟨le_refl 0,hv⟩ ⟨hv,le_refl v⟩ hv;have hh0:h 0=0:=by simp [h]
   rw [hh0] at hhv;dsimp only [h,v] at hhv;have h5:1 ≤ Real.exp (-u):=Real.one_le_exp (neg_nonneg.mpr hu);have hsq:(-u) ^ 2=u ^ 2:=neg_sq u;rw [neg_neg,hsq] at hhv;nlinarith [wr u]
lemma yh (u:RR):|Real.cosh u - 1| ≤ u ^ 2*Real.exp |u|:=by
 have heq:Real.cosh u - 1=((Real.exp u - 1 - u)+(Real.exp (-u) - 1 - (-u))) / 2:=by
  rw [Real.cosh_eq]; ring
 rw [heq,abs_div,wq (by norm_num:(0:RR) < 2)]
 have h1:=vr u;have h2:=vr (-u);rw [neg_sq,abs_neg] at h2;have htri:=abs_add_le (Real.exp u - 1 - u) (Real.exp (-u) - 1 - (-u));linarith
lemma yu (u:RR):|Real.sinh u - u| ≤ u ^ 2*Real.exp |u|:=by
 have heq:Real.sinh u - u=((Real.exp u - 1 - u) - (Real.exp (-u) - 1 - (-u))) / 2:=by
  rw [Real.sinh_eq]; ring
 rw [heq,abs_div,wq (by norm_num:(0:RR) < 2)]
 have h1:=vr u;have h2:=vr (-u);rw [neg_sq,abs_neg] at h2;have htri:=abs_sub (Real.exp u - 1 - u) (Real.exp (-u) - 1 - (-u));linarith
lemma x6 (θ:RR) :
  ‖Complex.exp (Complex.I*(θ:CC)) - (1+Complex.I*(θ:CC))‖ ≤ θ ^ 2:=by
 have h5:|cos θ - 1| ≤ θ ^ 2 / 2:=by
  have hge:0 ≤ 1 - cos θ:=by linarith [Real.cos_le_one θ]
  have h6:|cos θ - 1|=1 - cos θ:=by rw [abs_sub_comm,wp hge]
  rw [h6]
  suffices ∀ t:RR,0 ≤ t->1 - cos t ≤ t ^ 2 / 2 by
   rcases le_total 0 θ with h | h
   · exact this θ h
   · have:=this (-θ) (neg_nonneg.mpr h)
     rwa [Real.cos_neg,neg_sq] at this
  intro t ht;let f:RR->RR:=fun x=>x ^ 2 / 2 - (1 - cos x)
  have h0:MonotoneOn f (Icc 0 t):=by
   refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
   · exact (((continuous_pow 2).div_const 2).sub (continuous_const.sub Real.continuous_cos)).continuousOn
   · exact (((differentiable_pow 2).div_const 2).sub ((differentiable_const _).sub Real.differentiable_cos)).differentiableOn
   · intro x hx
     have hd:HasDerivAt f (x - sin x) x:=by
      have h1:=((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_const x 1).sub (Real.hasDerivAt_cos x));exact h1.congr_deriv (by ring)
     rw [hd.deriv];exact sub_nonneg.mpr (Real.sin_le (interior_subset hx).1)
  have hft:=h0 ⟨le_refl 0,ht⟩ ⟨ht,le_refl t⟩ ht;simp only [f,zero_pow (by norm_num:2 ≠ 0),zero_div,Real.cos_zero,sub_self] at hft
  linarith
 have h4:|sin θ - θ| ≤ θ ^ 2 / 2:=by
  suffices ∀ t:RR,0 ≤ t->0 ≤ t - sin t/\t - sin t ≤ t ^ 2 / 2 by
   rcases le_total 0 θ with h | h
   · have:=this θ h
     rw [abs_sub_comm,wp this.1]; exact this.2
   · have:=this (-θ) (neg_nonneg.mpr h)
     rw [Real.sin_neg,neg_sq] at this;have heq:sin θ - θ=-θ - -sin θ:=by ring
     rw [heq,wp this.1]; exact this.2
  intro t ht;refine ⟨sub_nonneg.mpr (Real.sin_le ht),?_⟩
  let f:RR->RR:=fun x=>x ^ 2 / 2 - (x - sin x)
  have h0:MonotoneOn f (Icc 0 t):=by
   refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
   · exact (((continuous_pow 2).div_const 2).sub (continuous_id.sub Real.continuous_sin)).continuousOn
   · exact (((differentiable_pow 2).div_const 2).sub (differentiable_id.sub Real.differentiable_sin)).differentiableOn
   · intro x hx
     have hd:HasDerivAt f (x - (1 - cos x)) x:=by
      have h1:=((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_id x).sub (Real.hasDerivAt_sin x));exact h1.congr_deriv (by ring)
     rw [hd.deriv];have hx0:0 ≤ x:=(interior_subset hx).1;let g:RR->RR:=fun y=>y - (1 - cos y)
     have h3:MonotoneOn g (Icc 0 x):=by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
      · exact (continuous_id.sub (continuous_const.sub Real.continuous_cos)).continuousOn
      · exact (differentiable_id.sub ((differentiable_const _).sub Real.differentiable_cos)).differentiableOn
      · intro y _
        have hd2:HasDerivAt g (1 - sin y) y:=by
         have h2:=(hasDerivAt_id y).sub ((hasDerivAt_const y 1).sub (Real.hasDerivAt_cos y));exact h2.congr_deriv (by ring)
        rw [hd2.deriv]; linarith [Real.sin_le_one y]
     have hgx:=h3 ⟨le_refl 0,hx0⟩ ⟨hx0,le_refl x⟩ hx0;simp only [g,Real.cos_zero,sub_self] at hgx;exact hgx
  have hft:=h0 ⟨le_refl 0,ht⟩ ⟨ht,le_refl t⟩ ht;simp only [f,zero_pow (by norm_num:2 ≠ 0),zero_div,Real.sin_zero,sub_self] at hft
  linarith
 have heq:Complex.exp (Complex.I*(θ:CC)) - (1+Complex.I*(θ:CC)) =
   ((cos θ - 1:RR):CC)+Complex.I*((sin θ - θ:RR):CC):=by
  rw [mul_comm Complex.I (θ:CC),Complex.exp_mul_I];push_cast; ring
 rw [heq]
 calc ‖((cos θ - 1:RR):CC)+Complex.I*((sin θ - θ:RR):CC)‖
     ≤ ‖((cos θ - 1:RR):CC)‖+‖Complex.I*((sin θ - θ:RR):CC)‖:=norm_add_le _ _
   _ = |cos θ - 1|+|sin θ - θ|:=by
       rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
         y6,y6]
   _ ≤ θ ^ 2 / 2+θ ^ 2 / 2:=add_le_add h5 h4
   _ = θ ^ 2:=by ring
lemma zw (α ω0 ξ:RR) (v:RN) :
  ∫ z:RR,(sin (α+ω0*z):CC)*Complex.exp (Complex.I*(ξ:CC)*(z:CC)) ∂gaussianReal 0 v =
   Complex.exp (-(ξ ^ 2*(v:RR) / 2:CC))*Complex.exp (-(ω0 ^ 2*(v:RR) / 2:CC)) *
    (((sin α*Real.cosh (ξ*ω0*(v:RR)):RR):CC) +
     Complex.I*((cos α*Real.sinh (ξ*ω0*(v:RR)):RR):CC)):=by
 have hcf:∀ t:RR,∫ z:RR,Complex.exp ((t:CC)*(z:CC)*Complex.I) ∂gaussianReal 0 v =
   Complex.exp (-((t:CC) ^ 2*((v:RR):CC) / 2)):=by
  intro t;have h:=charFun_gaussianReal (μ:=(0:RR)) (v:=v) t;rw [charFun_apply_real] at h;simpa [mul_comm,mul_assoc,mul_left_comm] using h
 have h0:∀ z:RR,(sin (α+ω0*z):CC)*Complex.exp (Complex.I*(ξ:CC)*(z:CC)) =
   (Complex.exp ((α:CC)*Complex.I) / (2*Complex.I))*Complex.exp (((ξ+ω0:RR):CC)*(z:CC)*Complex.I) -
   (Complex.exp (-(α:CC)*Complex.I) / (2*Complex.I))*Complex.exp (((ξ - ω0:RR):CC)*(z:CC)*Complex.I):=by
  intro z
  have hs:(sin (α+ω0*z):CC) =
    (Complex.exp (((α+ω0*z:RR):CC)*Complex.I) -
     Complex.exp (-((α+ω0*z:RR):CC)*Complex.I)) / (2*Complex.I):=by
   rw [Complex.ofReal_sin,Complex.sin];have hI:(2*Complex.I:CC) ≠ 0:=by simp [Complex.I_ne_zero]
   field_simp [hI]; ring_nf; rw [Complex.I_sq]; ring
  rw [hs,sub_div,sub_mul];congr 1
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← Complex.exp_add,← Complex.exp_add]
    congr 2; push_cast; ring
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← Complex.exp_add,← Complex.exp_add]
    congr 2; push_cast; ring
 simp_rw [h0]
 have h5:∀ (c:CC) (t:RR),Integrable (fun z:RR=>c*Complex.exp ((t:CC)*(z:CC)*Complex.I)) (gaussianReal 0 v):=by
  intro c t
  refine Integrable.of_bound (by fun_prop:Continuous (fun z:RR=>c*Complex.exp ((t:CC)*(z:CC)*Complex.I))).aestronglyMeasurable
   ‖c‖ (wa fun z=>?_)
  rw [norm_mul]
  have h1:‖Complex.exp ((t:CC)*(z:CC)*Complex.I)‖=1:=by
   rw [show (t:CC)*(z:CC)*Complex.I=((t*z:RR):CC)*Complex.I by push_cast; ring]
   exact w3 (t*z)
  rw [h1,mul_one]
 rw [integral_sub (h5 _ _) (h5 _ _),integral_const_mul,integral_const_mul,hcf (ξ+ω0),hcf (ξ - ω0)]
 have h1:Complex.exp (-(((ξ+ω0:RR):CC) ^ 2*((v:RR):CC) / 2)) =
   Complex.exp (-(ξ ^ 2*(v:RR) / 2:CC))*Complex.exp (-(ω0 ^ 2*(v:RR) / 2:CC)) *
    Complex.exp (-((ξ*ω0*(v:RR):RR):CC)):=by
  rw [← Complex.exp_add,← Complex.exp_add]; congr 1; push_cast; ring
 have h2:Complex.exp (-(((ξ - ω0:RR):CC) ^ 2*((v:RR):CC) / 2)) =
   Complex.exp (-(ξ ^ 2*(v:RR) / 2:CC))*Complex.exp (-(ω0 ^ 2*(v:RR) / 2:CC)) *
    Complex.exp (((ξ*ω0*(v:RR):RR):CC)):=by
  rw [← Complex.exp_add,← Complex.exp_add]; congr 1; push_cast; ring
 rw [h1,h2]
 have h3:Complex.exp ((α:CC)*Complex.I)=(cos α:CC)+(sin α:CC)*Complex.I:=by
  simpa [Complex.ofReal_cos,Complex.ofReal_sin] using Complex.exp_mul_I (α:CC)
 have h4:Complex.exp (-(α:CC)*Complex.I)=(cos α:CC) - (sin α:CC)*Complex.I:=by
  rw [show -(α:CC)*Complex.I=((-α:RR):CC)*Complex.I by push_cast; ring,Complex.exp_mul_I]
  rw [← Complex.ofReal_cos,← Complex.ofReal_sin,Real.cos_neg,Real.sin_neg];push_cast; ring
 rw [h3,h4,Real.cosh_eq,Real.sinh_eq];push_cast;have hI:(2*Complex.I:CC) ≠ 0:=by simp [Complex.I_ne_zero]
 field_simp [hI]
 ring_nf
 rw [Complex.I_sq];ring
lemma zr {T s:RR} {Δ:RN} (hs:s+(Δ:RR) < T) (x ξ:RR) :
  ∫ z:RR,(qc T (s+(Δ:RR)) (x+z):CC)*Complex.exp (Complex.I*(ξ:CC)*(z:CC)) ∂gaussianReal 0 Δ =
   Complex.exp (-(ξ ^ 2*(Δ:RR) / 2:CC)) *
    ∑' n:ℕ,(((if Even n then 2 / ω n else 0:RR)*Real.exp (-eig n*(T - s)):RR):CC) *
     (((sin (ω n*(x+1))*Real.cosh (ξ*ω n*(Δ:RR)):RR):CC) +
      Complex.I*((cos (ω n*(x+1))*Real.sinh (ξ*ω n*(Δ:RR)):RR):CC)):=by
 have h6:0 < T - (s+(Δ:RR)):=by linarith
 have h3:∀ z:RR,
   (qc T (s+(Δ:RR)) (x+z):CC)*Complex.exp (Complex.I*(ξ:CC)*(z:CC)) =
    ∑' n:ℕ,(((if Even n then 2 / ω n else 0:RR)*Real.exp (-eig n*(T - (s+(Δ:RR)))):RR):CC) *
     ((sin (ω n*(x+1)+ω n*z):CC)*Complex.exp (Complex.I*(ξ:CC)*(z:CC))):=by
  intro z;unfold qc φ;have hsum:=vo (show 0 ≤ 4 / Real.pi by positivity) v7 h6 (x+z)
  rw [Complex.ofReal_tsum,← tsum_mul_right];congr 1; ext n;have ha:ω n*(x+z+1)=ω n*(x+1)+ω n*z:=by ring
  rw [ha]; push_cast; ring
 simp_rw [h3]
 have h4:∀ n:ℕ,∀ z:RR,
   ‖(((if Even n then 2 / ω n else 0:RR)*Real.exp (-eig n*(T - (s+(Δ:RR)))):RR):CC) *
    ((sin (ω n*(x+1)+ω n*z):CC)*Complex.exp (Complex.I*(ξ:CC)*(z:CC)))‖ ≤
    (4 / Real.pi)*((ω n) ^ 0*Real.exp (-eig n*(T - (s+(Δ:RR))))):=by
  intro n z
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,y6,y6,
   abs_mul,wq (y7 _)]
  have he1:‖Complex.exp (Complex.I*(ξ:CC)*(z:CC))‖=1:=by
   rw [show Complex.I*(ξ:CC)*(z:CC)=((ξ*z:RR):CC)*Complex.I by push_cast; ring]
   exact w3 (ξ*z)
  rw [he1,mul_one];have hc:=v7 n;have h8:=Real.abs_sin_le_one (ω n*(x+1)+ω n*z);have h1:=wu hc (ww (y7 (-eig n*(T - (s+(Δ:RR))))))
  have h2:|(if Even n then 2 / ω n else 0:RR)| * Real.exp (-eig n*(T - (s+(Δ:RR)))) *
    |sin (ω n*(x+1)+ω n*z)| ≤
    |(if Even n then 2 / ω n else 0:RR)| * Real.exp (-eig n*(T - (s+(Δ:RR)))) :=
   mul_le_of_le_one_right (mul_nonneg (ws _) (ww (y7 _))) h8
  linarith
 have h7:∑' n:ℕ,∫⁻ z:RR,
   ‖(((if Even n then 2 / ω n else 0:RR)*Real.exp (-eig n*(T - (s+(Δ:RR)))):RR):CC) *
    ((sin (ω n*(x+1)+ω n*z):CC)*Complex.exp (Complex.I*(ξ:CC)*(z:CC)))‖ₑ ∂gaussianReal 0 Δ ≠ ⊤:=by
  have h5:Summable (fun n:ℕ=>(4 / Real.pi)*((ω n) ^ 0*Real.exp (-eig n*(T - (s+(Δ:RR)))))) :=
   (qn 0 h6).mul_left (4 / Real.pi)
  have hle:∑' n:ℕ,∫⁻ z:RR,
    ‖(((if Even n then 2 / ω n else 0:RR)*Real.exp (-eig n*(T - (s+(Δ:RR)))):RR):CC) *
     ((sin (ω n*(x+1)+ω n*z):CC)*Complex.exp (Complex.I*(ξ:CC)*(z:CC)))‖ₑ ∂gaussianReal 0 Δ ≤
    ofReal (∑' n:ℕ,(4 / Real.pi)*((ω n) ^ 0*Real.exp (-eig n*(T - (s+(Δ:RR)))))):=by
   rw [ENNReal.ofReal_tsum_of_nonneg (fun n=>by positivity) h5]
   refine ENNReal.tsum_le_tsum fun n=>?_
   calc ∫⁻ z:RR,‖_‖ₑ ∂gaussianReal 0 Δ
       ≤ ∫⁻ _z:RR,ofReal ((4 / Real.pi)*((ω n) ^ 0*Real.exp (-eig n*(T - (s+(Δ:RR)))))) ∂gaussianReal 0 Δ :=
         lintegral_mono fun z=>by
           rw [← ofReal_norm];exact wh (h4 n z)
     _ = ofReal ((4 / Real.pi)*((ω n) ^ 0*Real.exp (-eig n*(T - (s+(Δ:RR)))))):=by
         rw [lintegral_const,measure_univ,mul_one]
  exact ne_top_of_le_ne_top wj hle
 rw [integral_tsum (fun n=>(by fun_prop:Continuous _).aestronglyMeasurable) h7]
 rw [← tsum_mul_left];congr 1; ext n;rw [integral_const_mul,zw]
 have h0:((Real.exp (-eig n*(T - (s+(Δ:RR)))):RR):CC) *
   Complex.exp (-((ω n:CC) ^ 2*((Δ:RR):CC) / 2)) =
   ((Real.exp (-eig n*(T - s)):RR):CC):=by
  rw [Complex.ofReal_exp,Complex.ofReal_exp,← Complex.exp_add];congr 1; unfold eig; push_cast; ring
 have hre:(((if Even n then 2 / ω n else 0:RR)*Real.exp (-eig n*(T - (s+(Δ:RR)))):RR):CC) =
   ((if Even n then 2 / ω n else 0:RR):CC)*((Real.exp (-eig n*(T - (s+(Δ:RR)))):RR):CC):=by
  push_cast; rfl
 have h9:(((if Even n then 2 / ω n else 0:RR)*Real.exp (-eig n*(T - s)):RR):CC) =
   ((if Even n then 2 / ω n else 0:RR):CC)*((Real.exp (-eig n*(T - s)):RR):CC):=by
  push_cast; rfl
 rw [hre,h9]
 calc ((if Even n then 2 / ω n else 0:RR):CC)*((Real.exp (-eig n*(T - (s+(Δ:RR)))):RR):CC) *
       (Complex.exp (-(ξ ^ 2*(Δ:RR) / 2:CC))*Complex.exp (-((ω n:CC) ^ 2*((Δ:RR):CC) / 2)) *
         (((sin (ω n*(x+1))*Real.cosh (ξ*ω n*(Δ:RR)):RR):CC) +
           Complex.I*((cos (ω n*(x+1))*Real.sinh (ξ*ω n*(Δ:RR)):RR):CC)))
     = Complex.exp (-(ξ ^ 2*(Δ:RR) / 2:CC)) *
         (((if Even n then 2 / ω n else 0:RR):CC) *
           (((Real.exp (-eig n*(T - (s+(Δ:RR)))):RR):CC) *
             Complex.exp (-((ω n:CC) ^ 2*((Δ:RR):CC) / 2)))) *
         (((sin (ω n*(x+1))*Real.cosh (ξ*ω n*(Δ:RR)):RR):CC) +
           Complex.I*((cos (ω n*(x+1))*Real.sinh (ξ*ω n*(Δ:RR)):RR):CC)):=by ring
   _ = Complex.exp (-(ξ ^ 2*(Δ:RR) / 2:CC)) *
         (((if Even n then 2 / ω n else 0:RR):CC)*((Real.exp (-eig n*(T - s)):RR):CC) *
           (((sin (ω n*(x+1))*Real.cosh (ξ*ω n*(Δ:RR)):RR):CC) +
             Complex.I*((cos (ω n*(x+1))*Real.sinh (ξ*ω n*(Δ:RR)):RR):CC))):=by
       rw [h0]; ring
lemma x5 {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) {T:RN} (hT:0 < T)
  {t2 δ:RR} (kt:0 ≤ t2) (ha:t2 < (T:RR)) (hδ0:0 < δ) (hδ1:δ < 1) (ξ:RR) :
  ∃ C > 0,∀ {s:RR} {Δ:RN} {x:RR},
   0 ≤ s->s ≤ t2->0 < Δ->(Δ:RR) ≤ (T:RR)->s+(Δ:RR) < (T:RR) ->
   x ∈ Icc (-1+δ) (1 - δ) ->
   ‖(∫ y in Icc (-1:RR) 1,
     ((qi (Δ:RR) x y*qc (T:RR) (s+(Δ:RR)) y:RR):CC) *
      Complex.exp (Complex.I*(ξ:CC)*((y - x - qh (T:RR) s x*(Δ:RR):RR):CC))) -
    Complex.exp (-(ξ ^ 2*(Δ:RR) / 2:CC))*((qc (T:RR) s x:RR):CC)‖ ≤ C*(Δ:RR) ^ 2:=by
 have jh:(0:RR) < (T:RR):=wn.mpr hT;have kk:0 < (T:RR) - t2:=sub_pos.mpr ha;let K:Set (RR × RR):=Icc 0 t2 ×ˢ Icc (-1+δ) (1 - δ);have kp:IsCompact K:=isCompact_Icc.prod isCompact_Icc;have j8:K.Nonempty:=⟨(0,0),⟨le_refl 0,kt⟩,⟨by linarith,by linarith⟩⟩
 have k6:ContinuousOn (fun p:RR × RR=>qc (T:RR) p.1 p.2) K :=
  (q6 (T:RR)).mono (Set.prod_mono (fun t ht=>lt_of_le_of_lt ht.2 ha) (subset_univ _))
 obtain ⟨⟨s0,x₀⟩,hK0,hmin_is⟩:=kp.exists_isMinOn j8 k6;let kj:RR:=qc (T:RR) s0 x₀
 have h7:0 < kj :=
  (qs hB (lt_of_le_of_lt hK0.1.2 ha) ⟨by linarith [hK0.2.1],by linarith [hK0.2.2]⟩).1
 have kb:∀ {s x:RR},0 ≤ s->s ≤ t2->x ∈ Icc (-1+δ) (1 - δ)->kj ≤ qc (T:RR) s x :=
  fun {s x} hs0 hst2 hx=>hmin_is (show (s,x) ∈ K from ⟨⟨hs0,hst2⟩,hx⟩)
 let M_dx:RR:=2*∑' n:ℕ,(ω n) ^ 0*Real.exp (-eig n*((T:RR) - t2));have hq:0 ≤ M_dx:=by positivity
 have ke:∀ {s x:RR},s ≤ t2->|qk (T:RR) s x| ≤ M_dx:=by
  intro s x hst2;have k0:∀ n:ℕ,|(if Even n then (2:RR) else 0)| ≤ 2*(ω n) ^ 0:=fun n=>by split_ifs <;> simp
  exact xj (by norm_num:(0:RR) ≤ 2) k0 kk (by linarith) x
 let M_b:RR:=M_dx / kj;have ko:0 ≤ M_b:=div_nonneg hq (ww h7)
 have kr:∀ {s x:RR},0 ≤ s->s ≤ t2->x ∈ Icc (-1+δ) (1 - δ)->|qh (T:RR) s x| ≤ M_b:=by
  intro s x hs0 hst2 hx;have hsT:s < (T:RR):=lt_of_le_of_lt hst2 ha;have hv:x ∈ Ioo (-1:RR) 1:=⟨by linarith [hx.1],by linarith [hx.2]⟩
  simp only [qh,hsT,hv,and_self,↓reduceIte,abs_div];have hg:0 < qc (T:RR) s x:=lt_of_lt_of_le h7 (kb hs0 hst2 hx);rw [wq hg]
  calc |qk (T:RR) s x| / qc (T:RR) s x
      ≤ M_dx / qc (T:RR) s x:=div_le_div_of_nonneg_right (ke hst2) (ww hg)
    _ ≤ M_dx / kj:=div_le_div_of_nonneg_left hq h7 (kb hs0 hst2 hx)
 let K_exp:RR:=Real.exp (ξ ^ 2*(T:RR) ^ 2 / ((T:RR) - t2));let S2:RR:=∑' n:ℕ,(ω n) ^ 2*Real.exp (-eig n*(((T:RR) - t2) / 2));let C1:RR:=(8 / Real.pi)*ξ ^ 2*K_exp*S2;have kz:0 ≤ C1:=by positivity
 let C_exit:RR:=32 / δ ^ 4
 let C_alg:RR:=ξ ^ 2*M_b*M_dx+(ξ*M_b) ^ 2+|ξ| * M_dx*(ξ*M_b) ^ 2*(T:RR) +
  C1*(1+|ξ| * M_b*(T:RR)+(ξ*M_b) ^ 2*(T:RR) ^ 2)
 refine ⟨C_exit+C_alg+1,by positivity,fun {s Δ x} hs0 hst2 hΔ hΔT hsΔT hx=>?_⟩
 have hΔ_pos:(0:RR) < (Δ:RR):=wn.mpr hΔ;have hsT:s < (T:RR):=lt_of_le_of_lt hst2 ha;have hv:x ∈ Ioo (-1:RR) 1:=⟨by linarith [hx.1],by linarith [hx.2]⟩
 let b:RR:=qh (T:RR) s x
 let g:RR->CC:=fun y =>
  ((qc (T:RR) (s+(Δ:RR)) y:RR):CC) *
   Complex.exp (Complex.I*(ξ:CC)*((y - x - b*(Δ:RR):RR):CC))
 have hi:Continuous g:=by
  dsimp only [g];have hh:Continuous (fun y=>qc (T:RR) (s+(Δ:RR)) y):=qd hsΔT;exact (Complex.continuous_ofReal.comp hh).mul (by fun_prop)
 have hg_bd:∀ y ∈ Icc (-1:RR) 1,‖g y‖ ≤ 1:=by
  intro y hy;dsimp only [g];rw [norm_mul,Complex.norm_real,y6]
  have he1:‖Complex.exp (Complex.I*(ξ:CC)*((y - x - b*(Δ:RR):RR):CC))‖=1:=by
   rw [show Complex.I*(ξ:CC)*((y - x - b*(Δ:RR):RR):CC) =
     ((ξ*(y - x - b*(Δ:RR)):RR):CC)*Complex.I by push_cast; ring]
   exact w3 _
  rw [he1,mul_one];have hh:=qf hB hsΔT hy;rw [wp hh.1]; exact hh.2
 have h8:∀ y:RR,|qc (T:RR) (s+(Δ:RR)) y| ≤ 1:=by
  intro y;let k:ℤ:=Int.floor ((y+1) / 2);let u:RR:=(y+1) - 2*(k:RR)
  have hu0:0 ≤ u:=by
   have:=Int.floor_le ((y+1) / 2); dsimp only [u,k]; linarith
  have hu2:u < 2:=by
   have:=Int.lt_floor_add_one ((y+1) / 2); dsimp only [u,k]; linarith
  have j0:qc (T:RR) (s+(Δ:RR)) y =
    (if Even k then (1:RR) else -1)*qc (T:RR) (s+(Δ:RR)) (u - 1):=by
   unfold qc φ;rw [← tsum_mul_left];congr 1; ext n;split_ifs with hn hk hk
   · rcases hn with ⟨m,rfl⟩
     have hω2:ω (m+m)*(y+1)=ω (m+m)*(u - 1+1)+((2*m+1:ℕ)*k:ℤ)*Real.pi:=by
      unfold ω; dsimp only [u]; push_cast; ring
     rw [hω2,Real.sin_add_int_mul_pi];rcases hk with ⟨r,hr⟩
     have j3:Even ((2*m+1:ℕ)*k:ℤ):=⟨(2*m+1:ℕ)*r,by rw [hr]; push_cast; ring⟩
     rw [j3.neg_one_zpow]; ring
   · rcases hn with ⟨m,rfl⟩
     have hω2:ω (m+m)*(y+1)=ω (m+m)*(u - 1+1)+((2*m+1:ℕ)*k:ℤ)*Real.pi:=by
      unfold ω; dsimp only [u]; push_cast; ring
     rw [hω2,Real.sin_add_int_mul_pi];have kw:Odd k:=Int.not_even_iff_odd.mp hk;have kv:Odd ((2*m+1:ℕ):ℤ):=⟨m,by push_cast; ring⟩
     rw [(kv.mul kw).neg_one_zpow]; ring
   · ring
   · ring
  rw [j0,abs_mul];have h1:|if Even k then (1:RR) else -1|=1:=by split_ifs <;> norm_num
  rw [h1,one_mul];have kq:=qf hB hsΔT (x:=u - 1) ⟨by linarith,by linarith⟩
  rw [wp kq.1]; exact kq.2
 have he:∀ y:RR,‖g y‖ ≤ 1:=by
  intro y;dsimp only [g];rw [norm_mul,Complex.norm_real,y6]
  have he1:‖Complex.exp (Complex.I*(ξ:CC)*((y - x - b*(Δ:RR):RR):CC))‖=1:=by
   rw [show Complex.I*(ξ:CC)*((y - x - b*(Δ:RR):RR):CC) =
     ((ξ*(y - x - b*(Δ:RR)):RR):CC)*Complex.I by push_cast; ring]
   exact w3 _
  rw [he1,mul_one]; exact h8 y
 let E_exit:Set Path:={w:Path | ∀ u:RN,u ≤ Δ->|x+w u| ≤ 1}
 have k2:MeasurableSet E_exit:=by
  have km:IsClosed E_exit:=by
   have:E_exit=⋂ u:Icc (0:RN) Δ,(fun w:Path=>|x+w u.val|) ⁻¹' Iic 1:=by
    ext w; simp [E_exit,Set.mem_Icc]
   rw [this];exact isClosed_iInter fun u=>isClosed_Iic.preimage ((continuous_const.add (ve u.val)).abs)
  exact km.measurableSet
 have hz:∫ y in Icc (-1:RR) 1,
   ((qi (Δ:RR) x y*qc (T:RR) (s+(Δ:RR)) y:RR):CC) *
    Complex.exp (Complex.I*(ξ:CC)*((y - x - b*(Δ:RR):RR):CC)) =
   ∫ w in E_exit,g (x+w Δ) ∂P:=by
  have jc:=z4 hB hΔ hv
  have k9:∫ w in E_exit,g (x+w Δ) ∂P =
    ∫ y,g y ∂((P.restrict E_exit).map (fun w:Path=>x+w Δ)):=by
   refine (integral_map (measurable_const.add (qa Δ)).aemeasurable
    hi.aestronglyMeasurable).symm
  rw [k9,jc]
  have kh:Measurable (fun y:RR=>ofReal (qi (Δ:RR) x y)) :=
   ENNReal.measurable_ofReal.comp (qg hΔ_pos x).measurable
  rw [integral_withDensity_eq_integral_toReal_smul kh
   (wa fun _=>wk)]
  refine setIntegral_congr_fun wd fun y hy=>?_
  have j1:0 ≤ qi (Δ:RR) x y:=q8 hB hΔ hv hy;rw [wi j1,Complex.real_smul];dsimp only [g]; push_cast; ring
 have kc:∫ w:Path,g (x+w Δ) ∂P=∫ z:RR,g (x+z) ∂gaussianReal 0 Δ:=by
  have jd:P.map (fun w:Path=>w Δ)=gaussianReal 0 Δ :=
   (hB.toIsPreBrownianReal.hasLaw_eval Δ).map_eq
  rw [← jd]
  exact (integral_map (qa Δ).aemeasurable
   (hi.comp (continuous_const.add w0)).aestronglyMeasurable).symm
 have j5:‖(∫ w in E_exit,g (x+w Δ) ∂P) - (∫ z:RR,g (x+z) ∂gaussianReal 0 Δ)‖ ≤
   C_exit*(Δ:RR) ^ 2:=by
  rw [← kc]
  have ka:Integrable (fun w:Path=>g (x+w Δ)) P :=
   Integrable.of_bound (hi.comp (continuous_const.add (ve Δ))).aestronglyMeasurable
    1 (wa fun w=>he _)
  have j6:(∫ w in E_exit,g (x+w Δ) ∂P) - (∫ w,g (x+w Δ) ∂P) =
    -∫ w in E_exitᶜ,g (x+w Δ) ∂P:=by
   have jg:=integral_add_compl k2 ka
   calc (∫ w in E_exit,g (x+w Δ) ∂P) - ∫ w,g (x+w Δ) ∂P
       = (∫ w in E_exit,g (x+w Δ) ∂P) - ((∫ w in E_exit,g (x+w Δ) ∂P)+∫ w in E_exitᶜ,g (x+w Δ) ∂P):=by
         rw [jg]
     _ = -∫ w in E_exitᶜ,g (x+w Δ) ∂P:=by abel
  rw [j6,norm_neg]
  have k5:E_exitᶜ ⊆ {w:Path | ∃ u:RN,u ≤ Δ/\δ < |w u|}:=by
   intro w hw;simp only [E_exit,Set.mem_compl_iff,Set.mem_ofPred_eq,not_forall,not_le] at hw;obtain ⟨u,hu,hgt⟩:=hw;refine ⟨u,hu,?_⟩
   have hxabs:|x| ≤ 1 - δ:=abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
   have htri:|x+w u| ≤ |x|+|w u|:=abs_add_le x (w u);linarith
  have j2:‖∫ w in E_exitᶜ,g (x+w Δ) ∂P‖ ≤ P.real E_exitᶜ:=by
   calc ‖∫ w in E_exitᶜ,g (x+w Δ) ∂P‖
       ≤ ∫ w in E_exitᶜ,‖g (x+w Δ)‖ ∂P:=norm_integral_le_integral_norm _
     _ ≤ ∫ _w in E_exitᶜ,(1:RR) ∂P :=
         setIntegral_mono_on ka.norm.integrableOn (integrableOn_const (hs:=measure_ne_top P _))
           k2.compl fun w _=>he _
     _ = P.real E_exitᶜ:=by rw [setIntegral_const,smul_eq_mul,mul_one]
  have hP_le:P.real E_exitᶜ ≤ 2*Real.exp (-δ ^ 2 / (2*(Δ:RR))):=by
   have hm:=ENNReal.toReal_mono (measure_ne_top P _) (measure_mono k5);exact le_trans hm (yl hB hΔ hδ0)
  have j9:2*Real.exp (-δ ^ 2 / (2*(Δ:RR))) ≤ C_exit*(Δ:RR) ^ 2:=by
   let u:RR:=δ ^ 2 / (2*(Δ:RR));have jb:0 < u:=by positivity
   have kl:u ^ 2 / 4 ≤ Real.exp u:=by
    have h1:1+u / 2 ≤ Real.exp (u / 2):=by linarith [Real.add_one_le_exp (u / 2)]
    have h2:(u / 2) ^ 2 ≤ (Real.exp (u / 2)) ^ 2:=by nlinarith
    have h3:(Real.exp (u / 2)) ^ 2=Real.exp u:=by rw [sq,← Real.exp_add]; congr 1; ring
    linarith
   have ki:-δ ^ 2 / (2*(Δ:RR))=-u:=by dsimp only [u]; ring
   rw [ki,Real.exp_neg];have hinv:(Real.exp u)⁻¹ ≤ (u ^ 2 / 4)⁻¹:=inv_anti₀ (by positivity) kl
   have j0:2*(u ^ 2 / 4)⁻¹=C_exit*(Δ:RR) ^ 2:=by
    dsimp only [u,C_exit]; field_simp [ne_of_gt hδ0,ne_of_gt hΔ_pos]; ring
   linarith
  linarith
 have j4:‖(∫ z:RR,g (x+z) ∂gaussianReal 0 Δ) -
   Complex.exp (-(ξ ^ 2*(Δ:RR) / 2:CC))*((qc (T:RR) s x:RR):CC)‖ ≤ C_alg*(Δ:RR) ^ 2:=by
  have k7:(fun z:RR=>g (x+z))=fun z =>
    Complex.exp (Complex.I*(ξ:CC)*((-b*(Δ:RR):RR):CC)) *
     (((qc (T:RR) (s+(Δ:RR)) (x+z):RR):CC)*Complex.exp (Complex.I*(ξ:CC)*(z:CC))):=by
   ext z; dsimp only [g];rw [mul_left_comm,← Complex.exp_add];congr 2; push_cast; ring
  rw [k7,integral_const_mul,zr hsΔT x ξ];let k3:CC:=Complex.exp (-(ξ ^ 2*(Δ:RR) / 2:CC))
  have hl:‖k3‖ ≤ 1:=by
   dsimp only [k3]
   rw [show -(ξ ^ 2*(Δ:RR) / 2:CC)=((-(ξ ^ 2*(Δ:RR) / 2):RR):CC) by push_cast; ring,
    Complex.norm_exp_ofReal]
   exact Real.exp_le_one_iff.mpr (by nlinarith [wr ξ,hΔ_pos])
  let h0:CC:=Complex.exp (Complex.I*((-(ξ*b*(Δ:RR)):RR):CC))
  have ho:Complex.exp (Complex.I*(ξ:CC)*((-b*(Δ:RR):RR):CC))=h0:=by
   dsimp only [h0]; congr 1; push_cast; ring
  rw [ho]
  let h6:ℕ->CC:=fun n =>
   (((if Even n then 2 / ω n else 0:RR)*Real.exp (-eig n*((T:RR) - s)):RR):CC) *
    (((sin (ω n*(x+1))*(Real.cosh (ξ*ω n*(Δ:RR)) - 1):RR):CC) +
     Complex.I*((cos (ω n*(x+1))*(Real.sinh (ξ*ω n*(Δ:RR)) - ξ*ω n*(Δ:RR)):RR):CC))
  have h9:∀ n:ℕ,‖h6 n‖ ≤
    ((8 / Real.pi)*ξ ^ 2*K_exp*(Δ:RR) ^ 2)*((ω n) ^ 2*Real.exp (-eig n*(((T:RR) - t2) / 2))):=by
   intro n;dsimp only [h6];rw [norm_mul,Complex.norm_real,y6,abs_mul,wq (y7 _)];have hc:=v7 n;rw [pow_zero,mul_one] at hc
   have ks:Real.exp (-eig n*((T:RR) - s))*Real.exp |ξ*ω n*(Δ:RR)| ≤
     K_exp*Real.exp (-eig n*(((T:RR) - t2) / 2)):=by
    rw [← Real.exp_add];dsimp only [K_exp];rw [← Real.exp_add];refine Real.exp_le_exp.mpr ?_
    have ky:|ξ*ω n*(Δ:RR)|=|ξ| * ω n*(Δ:RR):=by
     rw [abs_mul,abs_mul,wq (q7 n),wq hΔ_pos]
    rw [ky]
    have hcs:|ξ| * ω n*(Δ:RR) ≤ eig n*(((T:RR) - t2) / 2)+ξ ^ 2*(Δ:RR) ^ 2 / ((T:RR) - t2):=by
     unfold eig;have hsq:0 ≤ ((((T:RR) - t2) / 2)*ω n - |ξ| * (Δ:RR)) ^ 2:=wr _;have hdiv:=div_nonneg hsq (ww kk);have kg:|ξ| ^ 2=ξ ^ 2:=sq_abs ξ;have hne:((T:RR) - t2) ≠ 0:=ne_of_gt kk
     have je:((((T:RR) - t2) / 2)*ω n - |ξ| * (Δ:RR)) ^ 2 / ((T:RR) - t2) =
       ((ω n) ^ 2 / 2*(((T:RR) - t2) / 2)+ξ ^ 2*(Δ:RR) ^ 2 / ((T:RR) - t2)) -
        |ξ| * ω n*(Δ:RR):=by
      field_simp [hne]; rw [← kg]; ring
     linarith
    have hΔ_sq:ξ ^ 2*(Δ:RR) ^ 2 / ((T:RR) - t2) ≤ ξ ^ 2*(T:RR) ^ 2 / ((T:RR) - t2):=by
     refine div_le_div_of_nonneg_right ?_ (ww kk);have ku:(Δ:RR) ^ 2 ≤ (T:RR) ^ 2:=by nlinarith
     exact wt ku (wr _)
    have hts:(T:RR) - t2 ≤ (T:RR) - s:=by linarith
    have ja:0 ≤ eig n:=ww (zj n);nlinarith
   have kx:‖((sin (ω n*(x+1))*(Real.cosh (ξ*ω n*(Δ:RR)) - 1):RR):CC) +
     Complex.I*((cos (ω n*(x+1))*(Real.sinh (ξ*ω n*(Δ:RR)) - ξ*ω n*(Δ:RR)):RR):CC)‖ ≤
     2*(ξ*ω n*(Δ:RR)) ^ 2*Real.exp |ξ*ω n*(Δ:RR)|:=by
    calc ‖_+_‖
        ≤ ‖((sin (ω n*(x+1))*(Real.cosh (ξ*ω n*(Δ:RR)) - 1):RR):CC)‖ +
          ‖Complex.I*((cos (ω n*(x+1))*(Real.sinh (ξ*ω n*(Δ:RR)) - ξ*ω n*(Δ:RR)):RR):CC)‖ :=
          norm_add_le _ _
      _ = |sin (ω n*(x+1))| * |Real.cosh (ξ*ω n*(Δ:RR)) - 1| +
          |cos (ω n*(x+1))| * |Real.sinh (ξ*ω n*(Δ:RR)) - ξ*ω n*(Δ:RR)|:=by
          rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
            y6,y6,abs_mul,abs_mul]
      _ ≤ 1*((ξ*ω n*(Δ:RR)) ^ 2*Real.exp |ξ*ω n*(Δ:RR)|) +
          1*((ξ*ω n*(Δ:RR)) ^ 2*Real.exp |ξ*ω n*(Δ:RR)|):=by
          refine add_le_add ?_ ?_
          · exact mul_le_mul (Real.abs_sin_le_one _) (yh _) (ws _) zero_le_one
          · exact mul_le_mul (Real.abs_cos_le_one _) (yu _) (ws _) zero_le_one
      _ = 2*(ξ*ω n*(Δ:RR)) ^ 2*Real.exp |ξ*ω n*(Δ:RR)|:=by ring
   calc |(if Even n then 2 / ω n else 0:RR)| * Real.exp (-eig n*((T:RR) - s)) *
         ‖((sin (ω n*(x+1))*(Real.cosh (ξ*ω n*(Δ:RR)) - 1):RR):CC) +
           Complex.I*((cos (ω n*(x+1))*(Real.sinh (ξ*ω n*(Δ:RR)) - ξ*ω n*(Δ:RR)):RR):CC)‖
       ≤ (4 / Real.pi)*Real.exp (-eig n*((T:RR) - s)) *
           (2*(ξ*ω n*(Δ:RR)) ^ 2*Real.exp |ξ*ω n*(Δ:RR)|):=by
         refine mul_le_mul (wu hc (ww (y7 _)))
           kx (norm_nonneg _) (by positivity)
     _ = (8 / Real.pi)*ξ ^ 2*(Δ:RR) ^ 2*(ω n) ^ 2 *
           (Real.exp (-eig n*((T:RR) - s))*Real.exp |ξ*ω n*(Δ:RR)|):=by ring
     _ ≤ (8 / Real.pi)*ξ ^ 2*(Δ:RR) ^ 2*(ω n) ^ 2 *
           (K_exp*Real.exp (-eig n*(((T:RR) - t2) / 2))) :=
         wt ks (by positivity)
     _ = ((8 / Real.pi)*ξ ^ 2*K_exp*(Δ:RR) ^ 2) *
           ((ω n) ^ 2*Real.exp (-eig n*(((T:RR) - t2) / 2))):=by ring
  have hb:Summable (fun n:ℕ =>
    ((8 / Real.pi)*ξ ^ 2*K_exp*(Δ:RR) ^ 2)*((ω n) ^ 2*Real.exp (-eig n*(((T:RR) - t2) / 2)))) :=
   (qn 2 (by positivity)).mul_left _
  have hf:Summable h6:=Summable.of_norm_bounded hb h9;let R1:CC:=∑' n:ℕ,h6 n
  have kf:‖R1‖ ≤ C1*(Δ:RR) ^ 2:=by
   have h1:=norm_tsum_le_tsum_norm hf.norm;have h2:=Summable.tsum_le_tsum h9 hf.norm hb;rw [tsum_mul_left] at h2
   have h3:((8 / Real.pi)*ξ ^ 2*K_exp*(Δ:RR) ^ 2)*S2=C1*(Δ:RR) ^ 2:=by
    dsimp only [C1,S2]; ring
   linarith
  have k8:Summable (fun n:ℕ =>
    (((if Even n then 2 / ω n else 0:RR)*Real.exp (-eig n*((T:RR) - s))*sin (ω n*(x+1)):RR):CC)) :=
   Complex.ofRealCLM.summable (vo (show 0 ≤ 4 / Real.pi by positivity) v7 (sub_pos.mpr hsT) x)
  have k1:Summable (fun n:ℕ =>
    Complex.I*((ξ*(Δ:RR):RR):CC) *
     (((if Even n then (2:RR) else 0)*Real.exp (-eig n*((T:RR) - s))*cos (ω n*(x+1)):RR):CC)):=by
   have k0:∀ n:ℕ,|(if Even n then (2:RR) else 0)| ≤ 2*(ω n) ^ 0:=fun n=>by split_ifs <;> simp
   have hcs:=zd (by norm_num:(0:RR) ≤ 2) k0 (sub_pos.mpr hsT) x
   exact (Complex.ofRealCLM.summable hcs).mul_left _
  have hj :
    ∑' n:ℕ,(((if Even n then 2 / ω n else 0:RR)*Real.exp (-eig n*((T:RR) - s)):RR):CC) *
      (((sin (ω n*(x+1))*Real.cosh (ξ*ω n*(Δ:RR)):RR):CC) +
       Complex.I*((cos (ω n*(x+1))*Real.sinh (ξ*ω n*(Δ:RR)):RR):CC)) =
     ((qc (T:RR) s x:RR):CC)+Complex.I*((ξ*(Δ:RR):RR):CC)*((qk (T:RR) s x:RR):CC)+R1:=by
   have hpt:∀ n:ℕ,
     (((if Even n then 2 / ω n else 0:RR)*Real.exp (-eig n*((T:RR) - s)):RR):CC) *
       (((sin (ω n*(x+1))*Real.cosh (ξ*ω n*(Δ:RR)):RR):CC) +
        Complex.I*((cos (ω n*(x+1))*Real.sinh (ξ*ω n*(Δ:RR)):RR):CC)) =
      ((((if Even n then 2 / ω n else 0:RR)*Real.exp (-eig n*((T:RR) - s))*sin (ω n*(x+1)):RR):CC) +
       Complex.I*((ξ*(Δ:RR):RR):CC) *
        (((if Even n then (2:RR) else 0)*Real.exp (-eig n*((T:RR) - s))*cos (ω n*(x+1)):RR):CC)) +
       h6 n:=by
    intro n; dsimp only [h6];by_cases hn:Even n
    · simp only [hn,↓reduceIte]; push_cast
      have hne:(ω n:CC) ≠ 0:=Complex.ofReal_ne_zero.mpr (ne_of_gt (q7 n));field_simp [hne]; ring
    · simp only [hn,↓reduceIte]; push_cast; ring
   simp_rw [hpt];rw [Summable.tsum_add (k8.add k1) hf,Summable.tsum_add k8 k1,tsum_mul_left];congr 1; congr 1
   · unfold qc φ; rw [Complex.ofReal_tsum]
   · unfold qk; rw [Complex.ofReal_tsum]
  rw [mul_left_comm h0 k3,hj,← mul_sub,norm_mul];let R2:CC:=h0 - (1+Complex.I*((-(ξ*b*(Δ:RR)):RR):CC))
  have hp:‖R2‖ ≤ (ξ*M_b) ^ 2*(Δ:RR) ^ 2:=by
   have h1:=x6 (-(ξ*b*(Δ:RR)));have h2:(-(ξ*b*(Δ:RR))) ^ 2=(ξ*b) ^ 2*(Δ:RR) ^ 2:=by ring
   have h3:(ξ*b) ^ 2 ≤ (ξ*M_b) ^ 2:=by
    rw [mul_pow,mul_pow]
    have hb2:b ^ 2 ≤ M_b ^ 2:=by
     rw [← sq_abs b];have:=kr hs0 hst2 hx
     nlinarith [ws b]
    exact wt hb2 (wr _)
   have h4:(ξ*b) ^ 2*(Δ:RR) ^ 2 ≤ (ξ*M_b) ^ 2*(Δ:RR) ^ 2 :=
    wu h3 (wr _)
   dsimp only [R2,h0]; linarith
  have h5:h0=1 - Complex.I*((ξ*b*(Δ:RR):RR):CC)+R2:=by
   dsimp only [R2]; push_cast; ring
  have hbh:b*qc (T:RR) s x=qk (T:RR) s x:=by
   dsimp only [b]; simp only [qh,hsT,hv,and_self,↓reduceIte];have hg:0 < qc (T:RR) s x:=lt_of_lt_of_le h7 (kb hs0 hst2 hx);exact div_mul_cancel₀ _ (ne_of_gt hg)
  have kn:h0*(((qc (T:RR) s x:RR):CC)+Complex.I*((ξ*(Δ:RR):RR):CC) *
     ((qk (T:RR) s x:RR):CC)+R1) - ((qc (T:RR) s x:RR):CC) =
    ((ξ ^ 2*b*qk (T:RR) s x*(Δ:RR) ^ 2:RR):CC) +
    ((qc (T:RR) s x:RR):CC)*R2 +
    Complex.I*((ξ*(Δ:RR):RR):CC)*((qk (T:RR) s x:RR):CC)*R2 +
    h0*R1:=by
   have h1:(1 - Complex.I*((ξ*b*(Δ:RR):RR):CC)+R2) *
     (((qc (T:RR) s x:RR):CC)+Complex.I*((ξ*(Δ:RR):RR):CC) *
      ((qk (T:RR) s x:RR):CC)) - ((qc (T:RR) s x:RR):CC) =
     Complex.I*((ξ*(Δ:RR):RR):CC)*(((qk (T:RR) s x - b*qc (T:RR) s x:RR):CC)) -
     Complex.I ^ 2*((ξ ^ 2*b*qk (T:RR) s x*(Δ:RR) ^ 2:RR):CC) +
     ((qc (T:RR) s x:RR):CC)*R2 +
     Complex.I*((ξ*(Δ:RR):RR):CC)*((qk (T:RR) s x:RR):CC)*R2:=by
    push_cast; ring
   have h2:h0*(((qc (T:RR) s x:RR):CC)+Complex.I*((ξ*(Δ:RR):RR):CC) *
     ((qk (T:RR) s x:RR):CC)+R1) - ((qc (T:RR) s x:RR):CC) =
     ((1 - Complex.I*((ξ*b*(Δ:RR):RR):CC)+R2) *
      (((qc (T:RR) s x:RR):CC)+Complex.I*((ξ*(Δ:RR):RR):CC) *
       ((qk (T:RR) s x:RR):CC)) - ((qc (T:RR) s x:RR):CC))+h0*R1:=by
    conv_lhs=>rw [mul_add,h5]
    rw [← h5]; ring
   rw [h2,h1,hbh,sub_self,Complex.I_sq]; push_cast; ring
  rw [kn]
  have hd:‖h0‖=1:=by
   dsimp only [h0];rw [mul_comm Complex.I];exact w3 _
  have hhh:=qf hB hsT ⟨ww hv.1,ww hv.2⟩;have j7:=kr hs0 hst2 hx;have kd:=ke (x:=x) hst2
  have ht1:‖((ξ ^ 2*b*qk (T:RR) s x*(Δ:RR) ^ 2:RR):CC)‖ ≤
    ξ ^ 2*M_b*M_dx*(Δ:RR) ^ 2:=by
   rw [Complex.norm_real,y6,abs_mul,abs_mul,abs_mul,wp (wr ξ),
    wp (wr (Δ:RR))]
   have h1:|b| * |qk (T:RR) s x| ≤ M_b*M_dx :=
    mul_le_mul j7 kd (ws _) ko
   have h2:ξ ^ 2*(|b| * |qk (T:RR) s x|) ≤ ξ ^ 2*(M_b*M_dx) :=
    wt h1 (wr _)
   have h3:=wu h2 (wr (Δ:RR));linarith
  have ht2:‖((qc (T:RR) s x:RR):CC)*R2‖ ≤ (ξ*M_b) ^ 2*(Δ:RR) ^ 2:=by
   rw [norm_mul,Complex.norm_real,y6,wp hhh.1]
   calc qc (T:RR) s x*‖R2‖ ≤ 1*((ξ*M_b) ^ 2*(Δ:RR) ^ 2) :=
         mul_le_mul hhh.2 hp (norm_nonneg _) zero_le_one
     _ = (ξ*M_b) ^ 2*(Δ:RR) ^ 2:=one_mul _
  have ht3:‖Complex.I*((ξ*(Δ:RR):RR):CC)*((qk (T:RR) s x:RR):CC)*R2‖ ≤
    |ξ| * M_dx*(ξ*M_b) ^ 2*(T:RR)*(Δ:RR) ^ 2:=by
   rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    y6,y6,abs_mul,wq hΔ_pos]
   have h1:|ξ| * (Δ:RR)*|qk (T:RR) s x| ≤ |ξ| * (T:RR)*M_dx :=
    mul_le_mul (wt hΔT (ws _)) kd (ws _) (by positivity)
   have h2:=mul_le_mul h1 hp (norm_nonneg _) (by positivity)
   linarith
  have ht4:‖h0*R1‖ ≤ C1*(1+|ξ| * M_b*(T:RR)+(ξ*M_b) ^ 2*(T:RR) ^ 2)*(Δ:RR) ^ 2:=by
   rw [norm_mul,hd,one_mul]
   have jf:1 ≤ 1+|ξ| * M_b*(T:RR)+(ξ*M_b) ^ 2*(T:RR) ^ 2:=by
    have:0 ≤ |ξ| * M_b*(T:RR)+(ξ*M_b) ^ 2*(T:RR) ^ 2:=by positivity
    linarith
   calc ‖R1‖ ≤ C1*(Δ:RR) ^ 2:=kf
     _ = C1*1*(Δ:RR) ^ 2:=by ring
     _ ≤ C1*(1+|ξ| * M_b*(T:RR)+(ξ*M_b) ^ 2*(T:RR) ^ 2)*(Δ:RR) ^ 2 :=
         wu (wt jf kz) (wr _)
  have k4:‖((ξ ^ 2*b*qk (T:RR) s x*(Δ:RR) ^ 2:RR):CC) +
    ((qc (T:RR) s x:RR):CC)*R2 +
    Complex.I*((ξ*(Δ:RR):RR):CC)*((qk (T:RR) s x:RR):CC)*R2 +
    h0*R1‖ ≤ C_alg*(Δ:RR) ^ 2:=by
   have htri1:=norm_add_le
    (((ξ ^ 2*b*qk (T:RR) s x*(Δ:RR) ^ 2:RR):CC) +
     ((qc (T:RR) s x:RR):CC)*R2 +
     Complex.I*((ξ*(Δ:RR):RR):CC)*((qk (T:RR) s x:RR):CC)*R2) (h0*R1)
   have htri2:=norm_add_le
    (((ξ ^ 2*b*qk (T:RR) s x*(Δ:RR) ^ 2:RR):CC) +
     ((qc (T:RR) s x:RR):CC)*R2)
    (Complex.I*((ξ*(Δ:RR):RR):CC)*((qk (T:RR) s x:RR):CC)*R2)
   have htri3:=norm_add_le
    ((ξ ^ 2*b*qk (T:RR) s x*(Δ:RR) ^ 2:RR):CC)
    (((qc (T:RR) s x:RR):CC)*R2)
   dsimp only [C_alg]; linarith
  calc ‖k3‖*‖_‖ ≤ 1*(C_alg*(Δ:RR) ^ 2) :=
        mul_le_mul hl k4 (norm_nonneg _) zero_le_one
    _ = C_alg*(Δ:RR) ^ 2:=one_mul _
 rw [hz]
 calc ‖(∫ w in E_exit,g (x+w Δ) ∂P) - Complex.exp (-(ξ ^ 2*(Δ:RR) / 2:CC))*((qc (T:RR) s x:RR):CC)‖
     = ‖((∫ w in E_exit,g (x+w Δ) ∂P) - (∫ z:RR,g (x+z) ∂gaussianReal 0 Δ)) +
         ((∫ z:RR,g (x+z) ∂gaussianReal 0 Δ) -
           Complex.exp (-(ξ ^ 2*(Δ:RR) / 2:CC))*((qc (T:RR) s x:RR):CC))‖:=by ring_nf
   _ ≤ ‖(∫ w in E_exit,g (x+w Δ) ∂P) - (∫ z:RR,g (x+z) ∂gaussianReal 0 Δ)‖ +
       ‖(∫ z:RR,g (x+z) ∂gaussianReal 0 Δ) -
         Complex.exp (-(ξ ^ 2*(Δ:RR) / 2:CC))*((qc (T:RR) s x:RR):CC)‖:=norm_add_le _ _
   _ ≤ C_exit*(Δ:RR) ^ 2+C_alg*(Δ:RR) ^ 2:=add_le_add j5 j4
   _ ≤ (C_exit+C_alg+1)*(Δ:RR) ^ 2:=by nlinarith [wr (Δ:RR)]
lemma zx {Δ:RR} (hΔ:0 < Δ) :
  Continuous (fun q:RR × RR=>qi Δ q.1 q.2):=by
 refine continuous_tsum (fun n=>by unfold φ; fun_prop) (qn 0 hΔ) fun n q=>?_
 rw [y6,abs_mul,abs_mul,wq (y7 _),pow_zero,one_mul];have he:0 ≤ Real.exp (-eig n*Δ):=ww (y7 _)
 exact le_trans (mul_le_of_le_one_right (mul_nonneg he (ws _)) (qr n q.2))
  (mul_le_of_le_one_right he (qr n q.1))
lemma v1 {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) {Δ:RN} (hΔ:0 < Δ)
  {x y:RR} (hx:x ∈ Icc (-1:RR) 1) (hy:y ∈ Icc (-1:RR) 1) :
  0 ≤ qi (Δ:RR) x y:=by
 by_cases h1:x=-1
 · rw [h1,yp]
 · by_cases h2:x=1
   · rw [h2,yx]
   · exact q8 hB hΔ ⟨lt_of_le_of_ne hx.1 (Ne.symm h1),lt_of_le_of_ne hx.2 h2⟩ hy
lemma qw {T s r:RN} {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) (hsr:s < r) (hrT:r < T)
  {f:Path->RR} (hf:Measurable f) {Mf:RR} (hfb:∀ w,|f w| ≤ Mf)
  {g:RR->RR->RR} (hg:Measurable (fun p:RR × RR=>g p.1 p.2)) {Mg:RR} (hgb:∀ x y,|g x y| ≤ Mg) :
  IntegrableOn (fun w:Path=>f w*∫ y in Icc (-1:RR) 1,
   qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*g (w s) y) (qb s) P:=by
 have h1:(0:RR) < (r:RR) - (s:RR):=sub_pos.mpr (wm.mpr hsr);have h0:(r:RR) < (T:RR):=wm.mpr hrT;have hMf:0 ≤ Mf:=le_trans (ws _) (hfb 0);have hMg:0 ≤ Mg:=le_trans (ws _) (hgb 0 0)
 have h3:Measurable (fun p:Path × RR=>qi ((r:RR) - (s:RR)) (p.1 s) p.2) :=
  ((zx h1).comp ((ve s).comp continuous_fst |>.prodMk continuous_snd)).measurable
 have h6:Measurable (fun p:Path × RR =>
   qi ((r:RR) - (s:RR)) (p.1 s) p.2*qc (T:RR) (r:RR) p.2*g (p.1 s) p.2) :=
  (h3.mul ((qd h0).measurable.comp measurable_snd)).mul
   (hg.comp (((qa s).comp measurable_fst).prodMk measurable_snd))
 have:IsFiniteMeasure (P.restrict (qb s)):=inferInstance
 refine Integrable.of_bound (hf.mul h6.stronglyMeasurable.integral_prod_right'.measurable).aestronglyMeasurable
  (Mf*Mg) ?_
 filter_upwards [ae_restrict_mem (qo s 1)] with w hw
 have hws:w s ∈ Icc (-1:RR) 1:=abs_le.mp (hw s (le_refl s))
 have h2:∀ y ∈ Icc (-1:RR) 1,0 ≤ qi ((r:RR) - (s:RR)) (w s) y:=fun y hy=>by
  have:=v1 hB (tsub_pos_of_lt hsr) hws hy
  rwa [NNReal.coe_sub (ww hsr)] at this
 have h5:∫ y in Icc (-1:RR) 1,qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y =
   qc (T:RR) (s:RR) (w s):=by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,← wb (by norm_num:(-1:RR) ≤ 1)]
  have:=vj (T:=(T:RR)) (t:=(s:RR)) (s:=(r:RR) - (s:RR)) h1 (by linarith) (w s)
  simpa [add_sub_cancel] using this
 have h7:IntegrableOn (fun y=>qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*g (w s) y)
   (Icc (-1:RR) 1) volume:=by
  have h8:Measurable (fun y=>qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*g (w s) y) :=
   (((qg h1 (w s)).measurable).mul (qd h0).measurable).mul
    (hg.comp (measurable_const.prodMk wy))
  refine Integrable.mono' (((qg h1 (w s)).mul (qd h0)).integrableOn_Icc.const_mul Mg)
   h8.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem wd] with y hy
  rw [y6,abs_mul,wp (mul_nonneg (h2 y hy) (qf hB h0 hy).1),mul_comm Mg];exact wt (hgb _ _) (mul_nonneg (h2 y hy) (qf hB h0 hy).1)
 have h4:|∫ y in Icc (-1:RR) 1,qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*g (w s) y| ≤ Mg:=by
  calc |∫ y in Icc (-1:RR) 1,_|
      ≤ ∫ y in Icc (-1:RR) 1,|qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*g (w s) y|:=by
        simpa [y6] using norm_integral_le_integral_norm
          (μ:=volume.restrict (Icc (-1:RR) 1))
          (f:=fun y=>qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*g (w s) y)
    _ ≤ ∫ y in Icc (-1:RR) 1,Mg*(qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y):=by
        refine setIntegral_mono_on h7.norm
          (((qg h1 (w s)).mul (qd h0)).integrableOn_Icc.const_mul Mg)
          wd fun y hy=>?_
        rw [abs_mul,wp (mul_nonneg (h2 y hy) (qf hB h0 hy).1),mul_comm Mg];exact wt (hgb _ _) (mul_nonneg (h2 y hy) (qf hB h0 hy).1)
    _ = Mg*qc (T:RR) (s:RR) (w s):=by rw [integral_const_mul,h5]
    _ ≤ Mg*1:=wt (qf hB (lt_trans (wm.mpr hsr) h0) hws).2 hMg
    _ = Mg:=mul_one _
 rw [y6,abs_mul];exact mul_le_mul (hfb w) h4 (ws _) hMf
lemma vf {T s r:RN} {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) (hsr:s < r) (hrT:r < T)
  {H:Path->RR} (hH:@Measurable Path RR (past s) _ H)
  {MH:RR} (hH0:∀ w,0 ≤ H w) (hh:∀ w,H w ≤ MH)
  {Φ:RR->RR->RR} (hΦ:Measurable (fun p:RR × RR=>Φ p.1 p.2))
  {MΦ:RR} (hΦ0:∀ x y,0 ≤ Φ x y) (hΦbd:∀ x y,Φ x y ≤ MΦ) :
  ∫ w in qb T,H w*Φ (w s) (w r) ∂P =
   ∫ w in qb s,H w *
    (∫ y in Icc (-1:RR) 1,
     qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*Φ (w s) y) ∂P:=by
 have h6:(0:RR) < (r:RR) - (s:RR):=sub_pos.mpr (wm.mpr hsr);have h0:(r:RR) < (T:RR):=wm.mpr hrT;have h5:Measurable H:=hH.mono (qt s) le_rfl;have ha:∀ w,|H w| ≤ max MH 0:=fun w=>by rw [wp (hH0 w)]; exact le_trans (hh w) (le_max_left _ _)
 have hΦ_abs:∀ x y,|Φ x y| ≤ max MΦ 0:=fun x y=>by rw [wp (hΦ0 x y)]; exact le_trans (hΦbd x y) (le_max_left _ _)
 have h1:=zq hB hsr hrT
  (H:=fun w=>ofReal (H w)) (ENNReal.measurable_ofReal.comp hH)
  (Φ:=fun x y=>ofReal (Φ x y)) (ENNReal.measurable_ofReal.comp hΦ)
 have h9:IntegrableOn (fun w:Path=>H w*Φ (w s) (w r)) (qb T) P:=by
  have:IsFiniteMeasure (P.restrict (qb T)):=inferInstance
  refine Integrable.of_bound
   (h5.mul (hΦ.comp ((qa s).prodMk (qa r)))).aestronglyMeasurable
   (max MH 0*max MΦ 0) (wa fun w=>?_)
  rw [y6,abs_mul];exact mul_le_mul (ha w) (hΦ_abs _ _) (ws _) (le_max_right _ _)
 have h4:∫⁻ w in qb T,ofReal (H w)*ofReal (Φ (w s) (w r)) ∂P =
   ofReal (∫ w in qb T,H w*Φ (w s) (w r) ∂P):=by
  have heq:∀ w:Path,ofReal (H w)*ofReal (Φ (w s) (w r)) =
    ofReal (H w*Φ (w s) (w r)):=fun w=>(wg (hH0 w)).symm
  simp_rw [heq];exact (ofReal_integral_eq_lintegral_ofReal h9 (wa fun w=>mul_nonneg (hH0 w) (hΦ0 _ _))).symm
 have h7:∀ w ∈ qb s,
   (∫⁻ y in Icc (-1:RR) 1,
     ofReal (qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y)*ofReal (Φ (w s) y)) =
    ofReal (∫ y in Icc (-1:RR) 1,
     qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*Φ (w s) y):=by
  intro w hw;have hws:w s ∈ Icc (-1:RR) 1:=abs_le.mp (hw s (le_refl s))
  have h2:∀ y ∈ Icc (-1:RR) 1,0 ≤ qi ((r:RR) - (s:RR)) (w s) y:=fun y hy=>by
   have:=v1 hB (tsub_pos_of_lt hsr) hws hy; rwa [NNReal.coe_sub (ww hsr)] at this
  have hb:(fun y:RR=>ofReal (qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y) *
    ofReal (Φ (w s) y)) =ᵐ[volume.restrict (Icc (-1:RR) 1)]
    fun y=>ofReal (qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*Φ (w s) y):=by
   filter_upwards [ae_restrict_mem wd] with y hy
   exact (wg (mul_nonneg (h2 y hy) (qf hB h0 hy).1)).symm
  rw [lintegral_congr_ae hb]
  have hc:IntegrableOn (fun y=>qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*Φ (w s) y)
    (Icc (-1:RR) 1) volume:=by
   have hg:Measurable (fun y=>qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*Φ (w s) y) :=
    (((qg h6 (w s)).measurable).mul (qd h0).measurable).mul
     (hΦ.comp (measurable_const.prodMk wy))
   refine Integrable.mono' (((qg h6 (w s)).mul (qd h0)).integrableOn_Icc.const_mul (max MΦ 0))
    hg.aestronglyMeasurable ?_
   filter_upwards [ae_restrict_mem wd] with y hy
   rw [y6,abs_mul,wp (mul_nonneg (h2 y hy) (qf hB h0 hy).1),mul_comm (max MΦ 0)];exact wt (hΦ_abs _ _) (mul_nonneg (h2 y hy) (qf hB h0 hy).1)
  have hd:0 ≤ᵐ[volume.restrict (Icc (-1:RR) 1)]
    fun y=>qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*Φ (w s) y:=by
   filter_upwards [ae_restrict_mem wd] with y hy
   exact mul_nonneg (mul_nonneg (h2 y hy) (qf hB h0 hy).1) (hΦ0 _ _)
  exact (ofReal_integral_eq_lintegral_ofReal hc hd).symm
 have h8:=qw hB hsr hrT h5 ha hΦ hΦ_abs
 have h3:(∫⁻ w in qb s,
   ofReal (H w)*(∫⁻ y in Icc (-1:RR) 1,
    ofReal (qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y)*ofReal (Φ (w s) y)) ∂P) =
   ofReal (∫ w in qb s,H w *
    (∫ y in Icc (-1:RR) 1,qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*Φ (w s) y) ∂P):=by
  have hae:(fun w:Path=>ofReal (H w)*(∫⁻ y in Icc (-1:RR) 1,
    ofReal (qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y)*ofReal (Φ (w s) y)))
    =ᵐ[P.restrict (qb s)]
    fun w=>ofReal (H w*(∫ y in Icc (-1:RR) 1,
     qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*Φ (w s) y)):=by
   filter_upwards [ae_restrict_mem (qo s 1)] with w hw
   rw [h7 w hw,← wg (hH0 w)]
  rw [lintegral_congr_ae hae]
  have hnn:0 ≤ᵐ[P.restrict (qb s)] fun w:Path =>
    H w*(∫ y in Icc (-1:RR) 1,qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*Φ (w s) y):=by
   filter_upwards [ae_restrict_mem (qo s 1)] with w hw
   have hws:w s ∈ Icc (-1:RR) 1:=abs_le.mp (hw s (le_refl s));refine mul_nonneg (hH0 w) (setIntegral_nonneg wd fun y hy=>?_)
   have h2:0 ≤ qi ((r:RR) - (s:RR)) (w s) y:=by
    have:=v1 hB (tsub_pos_of_lt hsr) hws hy; rwa [NNReal.coe_sub (ww hsr)] at this
   exact mul_nonneg (mul_nonneg h2 (qf hB h0 hy).1) (hΦ0 _ _)
  exact (ofReal_integral_eq_lintegral_ofReal h8 hnn).symm
 change (∫⁻ w in qb T,ofReal (H w)*ofReal (Φ (w s) (w r)) ∂P) =
  (∫⁻ w in qb s,ofReal (H w)*(∫⁻ y in Icc (-1:RR) 1,
   ofReal (qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y)*ofReal (Φ (w s) y)) ∂P) at h1
 rw [h4,h3] at h1
 have hf:0 ≤ ∫ w in qb T,H w*Φ (w s) (w r) ∂P :=
  integral_nonneg fun w=>mul_nonneg (hH0 w) (hΦ0 _ _)
 have he:0 ≤ ∫ w in qb s,H w *
   (∫ y in Icc (-1:RR) 1,qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*Φ (w s) y) ∂P:=by
  refine setIntegral_nonneg (qo s 1) fun w hw=>?_
  have hws:w s ∈ Icc (-1:RR) 1:=abs_le.mp (hw s (le_refl s));refine mul_nonneg (hH0 w) (setIntegral_nonneg wd fun y hy=>?_)
  have h2:0 ≤ qi ((r:RR) - (s:RR)) (w s) y:=by
   have:=v1 hB (tsub_pos_of_lt hsr) hws hy; rwa [NNReal.coe_sub (ww hsr)] at this
  exact mul_nonneg (mul_nonneg h2 (qf hB h0 hy).1) (hΦ0 _ _)
 exact (ENNReal.ofReal_eq_ofReal_iff hf he).mp h1
lemma vk {T s r:RN} {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) (hsr:s < r) (hrT:r < T)
  {H:Path->RR} (hH:@Measurable Path RR (past s) _ H)
  {MH:RR} (h9:∀ w,|H w| ≤ MH)
  {Φ:RR->RR->RR} (hΦ:Measurable (fun p:RR × RR=>Φ p.1 p.2))
  {MΦ:RR} (hΦbd:∀ x y,|Φ x y| ≤ MΦ) :
  ∫ w in qb T,H w*Φ (w s) (w r) ∂P =
   ∫ w in qb s,H w *
    (∫ y in Icc (-1:RR) 1,
     qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*Φ (w s) y) ∂P:=by
 have hMH:0 ≤ MH:=le_trans (ws _) (h9 0);have hMΦ:0 ≤ MΦ:=le_trans (ws _) (hΦbd 0 0);let H':Path->RR:=fun w=>H w+MH;let Φ':RR->RR->RR:=fun x y=>Φ x y+MΦ
 have h7:@Measurable Path RR (past s) _ H':=by
  let _:MeasurableSpace Path:=past s; exact hH.add wv
 have hΦ'_m:Measurable (fun p:RR × RR=>Φ' p.1 p.2):=hΦ.add wv;have hb:∀ w,0 ≤ H' w:=fun w=>by linarith [(abs_le.mp (h9 w)).1]
 have ha:∀ w,H' w ≤ 2*MH:=fun w=>by linarith [(abs_le.mp (h9 w)).2]
 have hΦ'0:∀ x y,0 ≤ Φ' x y:=fun x y=>by linarith [(abs_le.mp (hΦbd x y)).1]
 have hΦ'b:∀ x y,Φ' x y ≤ 2*MΦ:=fun x y=>by linarith [(abs_le.mp (hΦbd x y)).2]
 have e1:=vf hB hsr hrT h7 hb ha hΦ'_m hΦ'0 hΦ'b
 have e2:=vf hB hsr hrT h7 hb ha (Φ:=fun _ _=>MΦ)
  wv (fun _ _=>hMΦ) (fun _ _=>le_refl MΦ)
 have e3:=vf hB hsr hrT (H:=fun _=>MH)
  (by let _:MeasurableSpace Path:=past s; exact wv)
  (fun _=>hMH) (fun _=>le_refl MH) hΦ'_m hΦ'0 hΦ'b
 have e4:=vf hB hsr hrT (H:=fun _=>MH)
  (by let _:MeasurableSpace Path:=past s; exact wv)
  (fun _=>hMH) (fun _=>le_refl MH) (Φ:=fun _ _=>MΦ)
  wv (fun _ _=>hMΦ) (fun _ _=>le_refl MΦ)
 have h2:(0:RR) < (r:RR) - (s:RR):=sub_pos.mpr (wm.mpr hsr);have h1:(r:RR) < (T:RR):=wm.mpr hrT;have h6:Measurable H:=hH.mono (qt s) le_rfl;have h4:Measurable H':=h6.add wv
 have h3:∀ (f:Path->RR) (g:RR->RR->RR) (Mf Mg:RR),
   Measurable f->Measurable (fun p:RR × RR=>g p.1 p.2) ->
   (∀ w,|f w| ≤ Mf)->(∀ x y,|g x y| ≤ Mg) ->
   IntegrableOn (fun w:Path=>f w*g (w s) (w r)) (qb T) P:=by
  intro f g Mf Mg hf hg hfb hgb;have:IsFiniteMeasure (P.restrict (qb T)):=inferInstance
  refine Integrable.of_bound (hf.mul (hg.comp ((qa s).prodMk (qa r)))).aestronglyMeasurable
   (Mf*Mg) (wa fun w=>?_)
  rw [y6,abs_mul];exact mul_le_mul (hfb w) (hgb _ _) (ws _) (le_trans (ws _) (hfb 0))
 have h0:∀ w,|H' w| ≤ 2*MH:=fun w=>by rw [wp (hb w)]; exact ha w
 have hΦ'_abs:∀ x y,|Φ' x y| ≤ 2*MΦ:=fun x y=>by rw [wp (hΦ'0 x y)]; exact hΦ'b x y
 have he:∫ w in qb T,H w*Φ (w s) (w r) ∂P =
   (∫ w in qb T,H' w*Φ' (w s) (w r) ∂P) - (∫ w in qb T,H' w*MΦ ∂P) -
   (∫ w in qb T,MH*Φ' (w s) (w r) ∂P)+(∫ w in qb T,MH*MΦ ∂P):=by
  have i1:=h3 H' Φ' (2*MH) (2*MΦ) h4 hΦ'_m h0 hΦ'_abs;have i2:=h3 H' (fun _ _=>MΦ) (2*MH) MΦ h4 wv h0 (fun _ _=>by rw [wp hMΦ])
  have i3:=h3 (fun _=>MH) Φ' MH (2*MΦ) wv hΦ'_m (fun _=>by rw [wp hMH]) hΦ'_abs
  have i4:=h3 (fun _=>MH) (fun _ _=>MΦ) MH MΦ wv wv
   (fun _=>by rw [wp hMH]) (fun _ _=>by rw [wp hMΦ])
  have i12:IntegrableOn (fun w:Path=>H' w*Φ' (w s) (w r) - H' w*MΦ) (qb T) P:=i1.sub i2;have i123:IntegrableOn (fun w:Path=>H' w*Φ' (w s) (w r) - H' w*MΦ - MH*Φ' (w s) (w r)) (qb T) P:=i12.sub i3;rw [← integral_sub i1 i2,← integral_sub i12 i3,← integral_add i123 i4];refine setIntegral_congr_fun (qo T 1) fun w _=>?_
  dsimp only [H',Φ']; ring
 have hd:(∫ w in qb s,H w*(∫ y in Icc (-1:RR) 1,
    qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*Φ (w s) y) ∂P) =
   (∫ w in qb s,H' w*(∫ y in Icc (-1:RR) 1,
    qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*Φ' (w s) y) ∂P) -
   (∫ w in qb s,H' w*(∫ y in Icc (-1:RR) 1,
    qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*MΦ) ∂P) -
   (∫ w in qb s,MH*(∫ y in Icc (-1:RR) 1,
    qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*Φ' (w s) y) ∂P) +
   (∫ w in qb s,MH*(∫ y in Icc (-1:RR) 1,
    qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*MΦ) ∂P):=by
  have i1:=qw hB hsr hrT h4 h0 hΦ'_m hΦ'_abs;have i2:=qw hB hsr hrT h4 h0 (g:=fun _ _=>MΦ) wv (fun _ _=>by rw [wp hMΦ])
  have i3:=qw hB hsr hrT (f:=fun _=>MH) wv (fun _=>by rw [wp hMH]) hΦ'_m hΦ'_abs
  have i4:=qw hB hsr hrT (f:=fun _=>MH) wv (fun _=>by rw [wp hMH])
   (g:=fun _ _=>MΦ) wv (fun _ _=>by rw [wp hMΦ])
  have i12:IntegrableOn (fun w:Path =>
    H' w*(∫ y in Icc (-1:RR) 1,qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*Φ' (w s) y) -
    H' w*(∫ y in Icc (-1:RR) 1,qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*MΦ)) (qb s) P:=i1.sub i2
  have i123:IntegrableOn (fun w:Path =>
    H' w*(∫ y in Icc (-1:RR) 1,qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*Φ' (w s) y) -
    H' w*(∫ y in Icc (-1:RR) 1,qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*MΦ) -
    MH*(∫ y in Icc (-1:RR) 1,qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*Φ' (w s) y)) (qb s) P:=i12.sub i3
  rw [← integral_sub i1 i2,← integral_sub i12 i3,← integral_add i123 i4];refine setIntegral_congr_fun (qo s 1) fun w _=>?_
  have hint_Φ:IntegrableOn (fun y=>qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*Φ (w s) y)
    (Icc (-1:RR) 1) volume:=by
   have hc:Measurable (fun y=>qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*Φ (w s) y) :=
    (((qg h2 (w s)).measurable).mul (qd h1).measurable).mul
     (hΦ.comp (measurable_const.prodMk wy))
   refine Integrable.mono' ((((qg h2 (w s)).mul (qd h1)).abs).integrableOn_Icc.const_mul MΦ)
    hc.aestronglyMeasurable ?_
   filter_upwards [ae_restrict_mem wd] with y _
   rw [y6,abs_mul,mul_comm MΦ];exact wt (hΦbd _ _) (ws _)
  have h8:IntegrableOn (fun y=>qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*MΦ)
    (Icc (-1:RR) 1) volume :=
   (((qg h2 (w s)).mul (qd h1)).mul wz).integrableOn_Icc
  have h5:∫ y in Icc (-1:RR) 1,qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*Φ' (w s) y =
    (∫ y in Icc (-1:RR) 1,qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*Φ (w s) y) +
    (∫ y in Icc (-1:RR) 1,qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*MΦ):=by
   rw [← integral_add hint_Φ h8];refine setIntegral_congr_fun wd fun y _=>?_
   dsimp only [Φ']; ring
  rw [h5]; dsimp only [H']; ring
 rw [he,hd,e1,e2,e3,e4]
lemma v5 {T s r:RN} {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) (hsr:s < r) (hrT:r < T)
  {H:Path->CC} (hH:@Measurable Path CC (past s) _ H)
  {MH:RR} (hd:∀ w,‖H w‖ ≤ MH)
  {Φ:RR->RR->CC} (hΦ:Measurable (fun p:RR × RR=>Φ p.1 p.2))
  {MΦ:RR} (hΦbd:∀ x y,‖Φ x y‖ ≤ MΦ) :
  ∫ w in qb T,H w*Φ (w s) (w r) ∂P =
   ∫ w in qb s,H w *
    (∫ y in Icc (-1:RR) 1,
     ((qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y:RR):CC)*Φ (w s) y) ∂P:=by
 have hMH:0 ≤ MH:=le_trans (norm_nonneg _) (hd 0);have hMΦ:0 ≤ MΦ:=le_trans (norm_nonneg _) (hΦbd 0 0);have he:@Measurable Path RR (past s) _ (fun w=>(H w).re):=Complex.measurable_re.comp hH;have hh:@Measurable Path RR (past s) _ (fun w=>(H w).im):=Complex.measurable_im.comp hH;have hΦ_re:Measurable (fun p:RR × RR=>(Φ p.1 p.2).re):=Complex.measurable_re.comp hΦ;have hΦ_im:Measurable (fun p:RR × RR=>(Φ p.1 p.2).im):=Complex.measurable_im.comp hΦ;have h5:Measurable (fun w=>(H w).re):=he.mono (qt s) le_rfl;have h6:Measurable (fun w=>(H w).im):=hh.mono (qt s) le_rfl;have h2:∀ w,|(H w).re| ≤ MH:=fun w=>le_trans (Complex.abs_re_le_norm _) (hd w);have h3:∀ w,|(H w).im| ≤ MH:=fun w=>le_trans (Complex.abs_im_le_norm _) (hd w);have hΦ_re_bd:∀ x y,|(Φ x y).re| ≤ MΦ:=fun x y=>le_trans (Complex.abs_re_le_norm _) (hΦbd x y);have hΦ_im_bd:∀ x y,|(Φ x y).im| ≤ MΦ:=fun x y=>le_trans (Complex.abs_im_le_norm _) (hΦbd x y);have err:=vk hB hsr hrT he h2 hΦ_re hΦ_re_bd;have eii:=vk hB hsr hrT hh h3 hΦ_im hΦ_im_bd;have eri:=vk hB hsr hrT he h2 hΦ_im hΦ_im_bd;have eir:=vk hB hsr hrT hh h3 hΦ_re hΦ_re_bd;have h4:(0:RR) < (r:RR) - (s:RR):=sub_pos.mpr (wm.mpr hsr);have h1:(r:RR) < (T:RR):=wm.mpr hrT;have ha:Measurable H:=hH.mono (qt s) le_rfl
 have hm:IntegrableOn (fun w:Path=>H w*Φ (w s) (w r)) (qb T) P:=by
  have:IsFiniteMeasure (P.restrict (qb T)):=inferInstance
  refine Integrable.of_bound
   (ha.mul (hΦ.comp ((qa s).prodMk (qa r)))).aestronglyMeasurable
   (MH*MΦ) (wa fun w=>?_)
  rw [norm_mul]; exact mul_le_mul (hd w) (hΦbd _ _) (norm_nonneg _) hMH
 have h7:∀ w:Path,IntegrableOn (fun y:RR =>
   ((qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y:RR):CC)*Φ (w s) y) (Icc (-1:RR) 1) volume:=by
  intro w
  have hn:Measurable (fun y:RR =>
    ((qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y:RR):CC)*Φ (w s) y) :=
   (Complex.measurable_ofReal.comp (((qg h4 (w s)).measurable).mul
    (qd h1).measurable)).mul (hΦ.comp (measurable_const.prodMk wy))
  refine Integrable.mono' ((((qg h4 (w s)).mul (qd h1)).abs).integrableOn_Icc.const_mul MΦ)
   hn.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem wd] with y _
  rw [norm_mul,Complex.norm_real,y6,mul_comm MΦ];exact wt (hΦbd _ _) (ws _)
 have hl:IntegrableOn (fun w:Path=>H w*(∫ y in Icc (-1:RR) 1,
   ((qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y:RR):CC)*Φ (w s) y)) (qb s) P:=by
  have hb:Measurable (fun p:Path × RR=>qi ((r:RR) - (s:RR)) (p.1 s) p.2) :=
   ((zx h4).comp ((ve s).comp continuous_fst |>.prodMk continuous_snd)).measurable
  have hj:Measurable (fun p:Path × RR =>
    ((qi ((r:RR) - (s:RR)) (p.1 s) p.2*qc (T:RR) (r:RR) p.2:RR):CC)*Φ (p.1 s) p.2) :=
   (Complex.measurable_ofReal.comp (hb.mul ((qd h1).measurable.comp measurable_snd))).mul
    (hΦ.comp (((qa s).comp measurable_fst).prodMk measurable_snd))
  have:IsFiniteMeasure (P.restrict (qb s)):=inferInstance
  refine Integrable.of_bound (ha.mul hj.stronglyMeasurable.integral_prod_right'.measurable).aestronglyMeasurable
   (MH*MΦ) ?_
  filter_upwards [ae_restrict_mem (qo s 1)] with w hw
  have hws:w s ∈ Icc (-1:RR) 1:=abs_le.mp (hw s (le_refl s))
  have hk:∀ y ∈ Icc (-1:RR) 1,0 ≤ qi ((r:RR) - (s:RR)) (w s) y:=fun y hy=>by
   have:=v1 hB (tsub_pos_of_lt hsr) hws hy; rwa [NNReal.coe_sub (ww hsr)] at this
  have hi:∫ y in Icc (-1:RR) 1,qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y =
    qc (T:RR) (s:RR) (w s):=by
   rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,← wb (by norm_num:(-1:RR) ≤ 1)]
   have:=vj (T:=(T:RR)) (t:=(s:RR)) (s:=(r:RR) - (s:RR)) h4 (by linarith) (w s)
   simpa [add_sub_cancel] using this
  have hc:‖∫ y in Icc (-1:RR) 1,
    ((qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y:RR):CC)*Φ (w s) y‖ ≤ MΦ:=by
   calc ‖∫ y in Icc (-1:RR) 1,_‖
       ≤ ∫ y in Icc (-1:RR) 1,‖((qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y:RR):CC)*Φ (w s) y‖ :=
         norm_integral_le_integral_norm _
     _ ≤ ∫ y in Icc (-1:RR) 1,MΦ*(qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y):=by
         refine setIntegral_mono_on (h7 w).norm
           (((qg h4 (w s)).mul (qd h1)).integrableOn_Icc.const_mul MΦ)
           wd fun y hy=>?_
         rw [norm_mul,Complex.norm_real,y6,
           wp (mul_nonneg (hk y hy) (qf hB h1 hy).1),mul_comm MΦ]
         exact wt (hΦbd _ _) (mul_nonneg (hk y hy) (qf hB h1 hy).1)
     _ = MΦ*qc (T:RR) (s:RR) (w s):=by rw [integral_const_mul,hi]
     _ ≤ MΦ*1:=wt (qf hB (lt_trans (wm.mpr hsr) h1) hws).2 hMΦ
     _ = MΦ:=mul_one _
  rw [norm_mul]; exact mul_le_mul (hd w) hc (norm_nonneg _) hMH
 have h8:∀ w:Path,
   (∫ y in Icc (-1:RR) 1,((qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y:RR):CC)*Φ (w s) y).re =
    ∫ y in Icc (-1:RR) 1,qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*(Φ (w s) y).re:=fun w=>by
  simpa [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm (h7 w)).symm
 have h9:∀ w:Path,
   (∫ y in Icc (-1:RR) 1,((qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y:RR):CC)*Φ (w s) y).im =
    ∫ y in Icc (-1:RR) 1,qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y*(Φ (w s) y).im:=fun w=>by
  simpa [Complex.imCLM_apply] using (Complex.imCLM.integral_comp_comm (h7 w)).symm
 have h0:∀ (f:Path->RR) (g:RR->RR->RR) (Mf Mg:RR),
   Measurable f->Measurable (fun p:RR × RR=>g p.1 p.2) ->
   (∀ w,|f w| ≤ Mf)->(∀ x y,|g x y| ≤ Mg) ->
   IntegrableOn (fun w:Path=>f w*g (w s) (w r)) (qb T) P:=by
  intro f g Mf Mg hf hg hfb hgb;have:IsFiniteMeasure (P.restrict (qb T)):=inferInstance
  refine Integrable.of_bound (hf.mul (hg.comp ((qa s).prodMk (qa r)))).aestronglyMeasurable
   (Mf*Mg) (wa fun w=>?_)
  rw [y6,abs_mul];exact mul_le_mul (hfb w) (hgb _ _) (ws _) (le_trans (ws _) (hfb 0))
 apply Complex.ext
 · have hL:=(Complex.reCLM.integral_comp_comm hm).symm
   have hR:=(Complex.reCLM.integral_comp_comm hl).symm;simp only [Complex.reCLM_apply,Complex.mul_re,h8,h9] at hL hR
   rw [hL,hR,
    integral_sub (h0 _ _ MH MΦ h5 hΦ_re h2 hΦ_re_bd)
     (h0 _ _ MH MΦ h6 hΦ_im h3 hΦ_im_bd),
    integral_sub (qw hB hsr hrT h5 h2 hΦ_re hΦ_re_bd)
     (qw hB hsr hrT h6 h3 hΦ_im hΦ_im_bd),
    err,eii]
 · have hL:=(Complex.imCLM.integral_comp_comm hm).symm
   have hR:=(Complex.imCLM.integral_comp_comm hl).symm;simp only [Complex.imCLM_apply,Complex.mul_im,h8,h9] at hL hR
   rw [hL,hR,
    integral_add (h0 _ _ MH MΦ h5 hΦ_im h2 hΦ_im_bd)
     (h0 _ _ MH MΦ h6 hΦ_re h3 hΦ_re_bd),
    integral_add (qw hB hsr hrT h5 h2 hΦ_im hΦ_im_bd)
     (qw hB hsr hrT h6 h3 hΦ_re hΦ_re_bd),
    eri,eir]
lemma z1 {T s:RN} {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) (hsT:s < T)
  {H:Path->CC} (hH:@Measurable Path CC (past s) _ H)
  {MH:RR} (h3:∀ w,‖H w‖ ≤ MH) :
  ∫ w in qb T,H w ∂P =
   ∫ w in qb s,H w*((qc (T:RR) (s:RR) (w s):RR):CC) ∂P:=by
 let r:RN:=(s+T) / 2
 have hsr:s < r:=by
  rw [← wm]; dsimp only [r]; push_cast;linarith [wm.mpr hsT]
 have hrT:r < T:=by
  rw [← wm]; dsimp only [r]; push_cast;linarith [wm.mpr hsT]
 have h1:=v5 hB hsr hrT hH h3
  (Φ:=fun _ _=>(1:CC)) wv (MΦ:=1) (fun _ _=>by simp)
 simp only [mul_one] at h1;rw [h1];refine setIntegral_congr_fun (qo s 1) fun w _=>?_
 congr 1;have h0:(0:RR) < (r:RR) - (s:RR):=sub_pos.mpr (wm.mpr hsr)
 have h2:∫ y in Icc (-1:RR) 1,qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y =
   qc (T:RR) (s:RR) (w s):=by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,← wb (by norm_num:(-1:RR) ≤ 1)]
  have:=vj (T:=(T:RR)) (t:=(s:RR)) (s:=(r:RR) - (s:RR)) h0
   (by linarith [wm.mpr hrT]) (w s)
  simpa [add_sub_cancel] using this
 have hof:∫ y in Icc (-1:RR) 1,((qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y:RR):CC) =
   ((∫ y in Icc (-1:RR) 1,qi ((r:RR) - (s:RR)) (w s) y*qc (T:RR) (r:RR) y:RR):CC) :=
  integral_ofReal
 rw [hof,h2]
lemma yd {a b:RR} (hab:a < b) {g:RR->RR} (hg:ContinuousOn g (Icc a b)) :
  Tendsto (fun M:ℕ =>
   ∑ j ∈ wx (M+1),g (a+(j:RR)*((b - a) / ((M:RR)+1)))*((b - a) / ((M:RR)+1)))
   atTop (𝓝 (∫ r in a..b,g r)):=by
 have huc:=isCompact_Icc.uniformContinuousOn_of_continuous hg;rw [Metric.uniformContinuousOn_iff] at huc;rw [Metric.tendsto_atTop];intro ε hε;obtain ⟨η,hη_pos,hη⟩:=huc (ε / (2*(b - a))) (by positivity)
 have hc:Tendsto (fun M:ℕ=>(b - a) / ((M:RR)+1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
 obtain ⟨M0,hM0⟩:=(Metric.tendsto_atTop.mp hc) η hη_pos;refine ⟨M0,fun M hM=>?_⟩
 let N:ℕ:=M+1;have h1:(0:RR) < (N:RR):=by positivity
 let Δ:RR:=(b - a) / (N:RR);have hΔ_pos:0 < Δ:=div_pos (sub_pos.mpr hab) h1
 have hΔ_lt:Δ < η:=by
  have:=hM0 M hM
  rw [wo,sub_zero,wq (by dsimp only [Δ,N] at hΔ_pos; push_cast at hΔ_pos; exact hΔ_pos)] at this
  simpa [Δ,N] using this
 let t:ℕ->RR:=fun j=>a+(j:RR)*Δ
 have h2:∀ j ≤ N,t j ∈ Icc a b:=by
  intro j hj;dsimp only [t];refine ⟨by nlinarith [Nat.cast_nonneg (α:=RR) j],?_⟩
  have hjN:(j:RR) ≤ (N:RR):=by exact_mod_cast hj
  have hmul:(j:RR)*Δ ≤ (N:RR)*Δ:=wu hjN (ww hΔ_pos);have hNΔ:(N:RR)*Δ=b - a:=mul_div_cancel₀ _ (ne_of_gt h1);linarith
 have h0:∀ j < N,Icc (t j) (t (j+1)) ⊆ Icc a b:=fun j hj r hr =>
  ⟨le_trans (h2 j (ww hj)).1 hr.1,le_trans hr.2 (h2 (j+1) hj).2⟩
 have h4:∑ j ∈ wx N,∫ r in t j..t (j+1),g r=∫ r in a..b,g r:=by
  have h:=intervalIntegral.sum_integral_adjacent_intervals (a:=t) (μ:=volume) (f:=g) (n:=N) fun j hj =>
   (hg.mono (h0 j hj)).intervalIntegrable_of_Icc (by dsimp only [t]; push_cast; linarith)
  have ht0:t 0=a:=by simp [t]
  have htN:t N=b:=by dsimp only [t,Δ]; rw [mul_div_cancel₀ _ (ne_of_gt h1)]; ring
  rwa [ht0,htN] at h
 have h3:∀ j:ℕ,g (t j)*Δ=∫ _r in t j..t (j+1),g (t j):=by
  intro j;rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm];congr 1; dsimp only [t]; push_cast; ring
 rw [wo]
 have ha:(∑ j ∈ wx N,g (t j)*Δ) - ∫ r in a..b,g r =
   ∑ j ∈ wx N,∫ r in t j..t (j+1),(g (t j) - g r):=by
  rw [← h4,← Finset.sum_sub_distrib];refine Finset.sum_congr rfl fun j hj=>?_
  have hj':j < N:=Finset.mem_range.mp hj
  rw [h3 j,← intervalIntegral.integral_sub intervalIntegrable_const
   ((hg.mono (h0 j hj')).intervalIntegrable_of_Icc (by dsimp only [t]; push_cast; linarith))]
 have hb:(N:RR)=(M:RR)+1:=by dsimp only [N]; push_cast; rfl
 have h6:(∑ j ∈ wx (M+1),g (a+(j:RR)*((b - a) / ((M:RR)+1)))*((b - a) / ((M:RR)+1))) =
   ∑ j ∈ wx N,g (t j)*Δ:=by
  simp only [N,t,Δ,hb]
 rw [h6,ha]
 calc |∑ j ∈ wx N,∫ r in t j..t (j+1),(g (t j) - g r)|
     ≤ ∑ j ∈ wx N,|∫ r in t j..t (j+1),(g (t j) - g r)|:=Finset.abs_sum_le_sum_abs _ _
   _ ≤ ∑ j ∈ wx N,(ε / (2*(b - a)))*Δ:=by
       refine Finset.sum_le_sum fun j hj=>?_
       have hj':j < N:=Finset.mem_range.mp hj;have h9:t j ≤ t (j+1):=by dsimp only [t]; push_cast; linarith
       rw [wb h9]
       have h5:IntegrableOn (fun r=>g (t j) - g r) (Ioc (t j) (t (j+1))) volume :=
         (continuousOn_const.sub (hg.mono (h0 j hj'))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
       calc |∫ r in Ioc (t j) (t (j+1)),(g (t j) - g r)|
           ≤ ∫ r in Ioc (t j) (t (j+1)),|g (t j) - g r|:=by
             simpa [y6] using norm_integral_le_integral_norm
               (μ:=volume.restrict (Ioc (t j) (t (j+1)))) (f:=fun r=>g (t j) - g r)
         _ ≤ ∫ _r in Ioc (t j) (t (j+1)),(ε / (2*(b - a))):=by
             refine setIntegral_mono_on h5.norm (integrableOn_const (hs:=w2.ne))
               wc fun r hr=>?_
             have hrI:r ∈ Icc a b:=h0 j hj' ⟨ww hr.1,hr.2⟩
             have h8:dist (t j) r < η:=by
               rw [wo,abs_of_nonpos (by linarith [hr.1]),neg_sub]
               have h7:t (j+1) - t j=Δ:=by dsimp only [t]; push_cast; ring
               linarith [hr.2]
             have:=hη (t j) (h2 j (ww hj')) r hrI h8
             rw [wo] at this; exact ww this
         _ = (ε / (2*(b - a)))*Δ:=by
             rw [setIntegral_const,Measure.real,Real.volume_Ioc];have h7:t (j+1) - t j=Δ:=by dsimp only [t]; push_cast; ring
             rw [h7,wi (ww hΔ_pos),smul_eq_mul,mul_comm]
   _ = ε / 2:=by
       rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul];have hNΔ:(N:RR)*Δ=b - a:=mul_div_cancel₀ _ (ne_of_gt h1);have hba:b - a ≠ 0:=ne_of_gt (sub_pos.mpr hab)
       calc (N:RR)*(ε / (2*(b - a))*Δ)=ε / (2*(b - a))*((N:RR)*Δ):=by ring
         _ = ε / (2*(b - a))*(b - a):=by rw [hNΔ]
         _ = ε / 2:=by field_simp [hba]
   _ < ε:=by linarith
lemma zf (s:RN) (R:RR) :
  @MeasurableSet Path (past s) {w:Path | ∀ u:RN,u ≤ s->|w u| ≤ R}:=by
 let _:MeasurableSpace Path:=past s;have:TopologicalSpace.SeparableSpace (Icc (0:RN) s):=inferInstance
 obtain ⟨D0,hD₀_cnt,hD₀_dense⟩:=TopologicalSpace.exists_countable_dense (Icc (0:RN) s);let D:Set RN:=((↑):Icc (0:RN) s->RN) '' D0;have h1:D.Countable:=hD₀_cnt.image _;have h0:D ⊆ Icc 0 s:=by rintro _ ⟨x,_,rfl⟩; exact x.2
 have heq:{w:Path | ∀ u:RN,u ≤ s->|w u| ≤ R}=⋂ u ∈ D,{w:Path | |w u| ≤ R}:=by
  ext w; simp only [Set.mem_ofPred_eq,Set.mem_iInter];constructor
  · intro hw u hu; exact hw u (h0 hu).2
  · intro hw u hu
    have h2:Continuous (fun x:Icc (0:RN) s=>|w x.val|) :=
     (w.continuous.comp continuous_subtype_val).abs
    have hcl:IsClosed {x:Icc (0:RN) s | |w x.val| ≤ R}:=isClosed_Iic.preimage h2;have h3:D0 ⊆ {x:Icc (0:RN) s | |w x.val| ≤ R}:=fun x hx=>hw x.val ⟨x,hx,rfl⟩;have h4:(⟨u,zero_le,hu⟩:Icc (0:RN) s) ∈ closure D0:=hD₀_dense _;exact hcl.closure_subset_iff.mpr h3 h4
 rw [heq]
 exact MeasurableSet.biInter h1 fun u hu =>
  (continuous_abs.measurable.comp (qp (h0 hu).2)) measurableSet_Iic
lemma zo {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) {T t1 t2:RN} (h7:t1 < t2) (hz:t2 < T)
  (ξ:RR) {F:Path->CC} (hF:@Measurable Path CC (past t1) _ F)
  {MF:RR} (k5:∀ w,‖F w‖ ≤ MF) :
  ∫ w in qb T,F w*Complex.exp (Complex.I*(ξ:CC)*((qe T w t2 - qe T w t1:RR):CC)) ∂P =
   Complex.exp (-(ξ ^ 2*((t2:RR) - (t1:RR)) / 2:CC))*∫ w in qb T,F w ∂P:=by
 have hT:0 < T:=lt_of_le_of_lt zero_le hz;have hMF:0 ≤ MF:=le_trans (norm_nonneg _) (k5 0);have hf:Measurable F:=hF.mono (qt t1) le_rfl;have hg:(t1:RR) < (t2:RR):=wm.mpr h7;have h9:(t2:RR) < (T:RR):=wm.mpr hz;have h3:MeasurableSet (qb T):=qo T 1
 have k2:∀ {δ:RR},0 < δ->δ < 1 ->
   ‖(∫ w in qb T,F w*Complex.exp (Complex.I*(ξ:CC)*((qe T w t2 - qe T w t1:RR):CC)) ∂P) -
    Complex.exp (-(ξ ^ 2*((t2:RR) - (t1:RR)) / 2:CC))*∫ w in qb T,F w ∂P‖ ≤
    3*MF*P.real (qb T \ {w:Path | ∀ u:RN,u ≤ t2->|w u| ≤ 1 - δ}):=by
  intro δ hδ0 hδ1;obtain ⟨C_step,hC_pos,hC_step⟩:=x5 hB hT (y8 t2) h9 hδ0 hδ1 ξ;let S_all:RN->Set Path:=fun r=>{w:Path | ∀ u:RN,u ≤ r->|w u| ≤ 1 - δ}
  have k9:∀ r:RN,@MeasurableSet Path (past r) (S_all r):=fun r =>
   zf r (1 - δ)
  have h4:∀ r:RN,MeasurableSet (S_all r):=fun r=>qt r _ (k9 r)
  let h6:ℕ->Path->RR:=fun M w =>
   let N:ℕ:=M+1;let Δ:RN:=(t2 - t1) / (N:RN);∑ j ∈ wx N,qh (T:RR) ((t1+(j:RN)*Δ:RN):RR) (w (t1+(j:RN)*Δ))*(Δ:RR)
  have ji:∀ M:ℕ,
    ‖(∫ w in qb T ∩ S_all t2,F w *
      Complex.exp (Complex.I*(ξ:CC)*((w t2 - w t1 - h6 M w:RR):CC)) ∂P) -
     Complex.exp (-(ξ ^ 2*((t2:RR) - (t1:RR)) / 2:CC))*∫ w in qb T ∩ S_all t1,F w ∂P‖ ≤
     MF*P.real (qb T \ S_all t2)+MF*C_step*((t2:RR) - (t1:RR)) ^ 2 / ((M:RR)+1):=by
   intro M;let N:ℕ:=M+1;have kp:(0:RN) < (N:RN):=by exact_mod_cast Nat.succ_pos M
   let Δ:RN:=(t2 - t1) / (N:RN);have hΔ_pos:0 < Δ:=div_pos (tsub_pos_of_lt h7) kp
   have hΔ_coe:(Δ:RR)=((t2:RR) - (t1:RR)) / (N:RR):=by
    dsimp only [Δ]; rw [NNReal.coe_div,NNReal.coe_sub (ww h7)]; rfl
   have hΔ_le_T:(Δ:RR) ≤ (T:RR):=by
    rw [hΔ_coe];have hN1:(1:RR) ≤ (N:RR):=by exact_mod_cast Nat.succ_pos M
    have h1:((t2:RR) - (t1:RR)) / (N:RR) ≤ (t2:RR) - (t1:RR) :=
     div_le_self (by linarith) hN1
    linarith [y8 t1]
   let s:ℕ->RN:=fun k=>t1+(k:RN)*Δ;have hs0:s 0=t1:=by simp [s]
   have hsN:s N=t2:=by
    dsimp only [s,Δ];rw [mul_div_cancel₀ _ (ne_of_gt kp),add_tsub_cancel_of_le (ww h7)]
   have hc:∀ {i j:ℕ},i ≤ j->s i ≤ s j:=fun {i j} hij =>
    add_le_add (le_refl t1) (wu (Nat.cast_le.mpr hij) zero_le)
   have h8:∀ k:ℕ,s k < s (k+1):=fun k=>by
    dsimp only [s]; push_cast; rw [add_mul,one_mul,← add_assoc];exact lt_add_of_pos_right _ hΔ_pos
   have hb:∀ k ≤ N,s k ≤ t2:=fun k hk=>hsN ▸ hc hk
   have hq:∀ k:ℕ,(s (k+1):RR) - (s k:RR)=(Δ:RR):=fun k=>by
    dsimp only [s]; push_cast; ring
   let Φ:ℕ->Path->CC:=fun k w =>
    F w*Complex.exp (Complex.I*(ξ:CC) *
     ((w (s k) - w t1 - ∑ j ∈ wx k,qh (T:RR) (s j:RR) (w (s j))*(Δ:RR):RR):CC)) *
     Complex.exp (-(ξ ^ 2*((t2:RR) - (s k:RR)) / 2:CC))
   have hΦ_meas:∀ k:ℕ,Measurable (Φ k):=fun k=>by
    have ho:Measurable (fun w:Path=>∑ j ∈ wx k,qh (T:RR) (s j:RR) (w (s j))*(Δ:RR)) :=
     Finset.measurable_sum _ fun j _ =>
      ((q0 (T:RR)).comp (measurable_const.prodMk (qa (s j)))).mul wv
    have k8:Measurable (fun w:Path=>Complex.exp (Complex.I*(ξ:CC) *
      ((w (s k) - w t1 - ∑ j ∈ wx k,qh (T:RR) (s j:RR) (w (s j))*(Δ:RR):RR):CC))) :=
     Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.measurable_ofReal.comp (((qa (s k)).sub (qa t1)).sub ho)))
    exact (hf.mul k8).mul wv
   have hΦ_norm:∀ k ≤ N,∀ w:Path,‖Φ k w‖ ≤ MF:=fun k hk w=>by
    dsimp only [Φ];rw [norm_mul,norm_mul]
    have he1:‖Complex.exp (Complex.I*(ξ:CC) *
      ((w (s k) - w t1 - ∑ j ∈ wx k,qh (T:RR) (s j:RR) (w (s j))*(Δ:RR):RR):CC))‖=1:=by
     rw [show Complex.I*(ξ:CC) *
       ((w (s k) - w t1 - ∑ j ∈ wx k,qh (T:RR) (s j:RR) (w (s j))*(Δ:RR):RR):CC) =
       ((ξ*(w (s k) - w t1 - ∑ j ∈ wx k,qh (T:RR) (s j:RR) (w (s j))*(Δ:RR)):RR):CC)*Complex.I by
        push_cast; ring]
     exact w3 _
    have he2:‖Complex.exp (-(ξ ^ 2*((t2:RR) - (s k:RR)) / 2:CC))‖ ≤ 1:=by
     rw [show -(ξ ^ 2*((t2:RR) - (s k:RR)) / 2:CC) =
       ((-(ξ ^ 2*((t2:RR) - (s k:RR)) / 2):RR):CC) by push_cast; ring,Complex.norm_exp_ofReal]
     have hle:(s k:RR) ≤ (t2:RR):=wl.mpr (hb k hk);exact Real.exp_le_one_iff.mpr (by nlinarith [wr ξ])
    rw [he1,mul_one]
    calc ‖F w‖*‖Complex.exp (-(ξ ^ 2*((t2:RR) - (s k:RR)) / 2:CC))‖
        ≤ MF*1:=mul_le_mul (k5 w) he2 (norm_nonneg _) hMF
      _ = MF:=mul_one MF
   have jk:∀ k < N,
     ‖(∫ w in qb T ∩ S_all (s (k+1)),Φ (k+1) w ∂P) -
      (∫ w in qb T ∩ S_all (s k),Φ k w ∂P)‖ ≤
      MF*P.real ((qb T ∩ S_all (s k)) \ (qb T ∩ S_all (s (k+1)))) +
      MF*C_step*(Δ:RR) ^ 2:=by
    intro k hk;have ky:S_all (s (k+1)) ⊆ S_all (s k):=fun w hw u hu=>hw u (le_trans hu (ww (h8 k)))
    have kf:qb T ∩ S_all (s (k+1)) ⊆ qb T ∩ S_all (s k) :=
     Set.inter_subset_inter_right _ ky
    have ht:Integrable (Φ (k+1)) P :=
     Integrable.of_bound (hΦ_meas (k+1)).aestronglyMeasurable MF
      (wa (hΦ_norm (k+1) hk))
    have j9:‖(∫ w in qb T ∩ S_all (s (k+1)),Φ (k+1) w ∂P) -
      (∫ w in qb T ∩ S_all (s k),Φ (k+1) w ∂P)‖ ≤
      MF*P.real ((qb T ∩ S_all (s k)) \ (qb T ∩ S_all (s (k+1)))):=by
     have k3:Disjoint (qb T ∩ S_all (s (k+1))) ((qb T ∩ S_all (s k)) \ (qb T ∩ S_all (s (k+1)))) :=
      disjoint_sdiff_self_right
     have hn:(qb T ∩ S_all (s (k+1))) ∪ ((qb T ∩ S_all (s k)) \ (qb T ∩ S_all (s (k+1)))) =
       qb T ∩ S_all (s k):=Set.union_sdiff_cancel kf
     have ha:=setIntegral_union k3 ((h3.inter (h4 (s k))).diff (h3.inter (h4 (s (k+1)))))
      ht.integrableOn ht.integrableOn
     rw [hn] at ha
     have k0:(∫ w in qb T ∩ S_all (s (k+1)),Φ (k+1) w ∂P) -
       (∫ w in qb T ∩ S_all (s k),Φ (k+1) w ∂P) =
       -∫ w in (qb T ∩ S_all (s k)) \ (qb T ∩ S_all (s (k+1))),Φ (k+1) w ∂P:=by
      rw [ha]; abel
     rw [k0,norm_neg]
     calc ‖∫ w in (qb T ∩ S_all (s k)) \ (qb T ∩ S_all (s (k+1))),Φ (k+1) w ∂P‖
         ≤ ∫ w in (qb T ∩ S_all (s k)) \ (qb T ∩ S_all (s (k+1))),‖Φ (k+1) w‖ ∂P :=
           norm_integral_le_integral_norm _
       _ ≤ ∫ _w in (qb T ∩ S_all (s k)) \ (qb T ∩ S_all (s (k+1))),MF ∂P :=
           setIntegral_mono_on ht.norm.integrableOn (integrableOn_const (hs:=measure_ne_top P _))
             ((h3.inter (h4 (s k))).diff (h3.inter (h4 (s (k+1)))))
             fun w _=>hΦ_norm (k+1) hk w
       _ = MF*P.real ((qb T ∩ S_all (s k)) \ (qb T ∩ S_all (s (k+1)))):=by
           rw [setIntegral_const,smul_eq_mul,mul_comm]
    have j8:‖(∫ w in qb T ∩ S_all (s k),Φ (k+1) w ∂P) -
      (∫ w in qb T ∩ S_all (s k),Φ k w ∂P)‖ ≤ MF*C_step*(Δ:RR) ^ 2:=by
     let H_step:Path->CC:=(S_all (s k)).indicator (fun w =>
      F w*Complex.exp (Complex.I*(ξ:CC) *
       ((w (s k) - w t1 - ∑ j ∈ wx k,qh (T:RR) (s j:RR) (w (s j))*(Δ:RR):RR):CC)) *
       Complex.exp (-(ξ ^ 2*((t2:RR) - (s (k+1):RR)) / 2:CC)))
     have hl:@Measurable Path CC (past (s k)) _ H_step:=by
      let _:MeasurableSpace Path:=past (s k);have js:Measurable F:=hF.mono (v0 (hs0 ▸ hc (Nat.zero_le k))) le_rfl
      have ho:Measurable (fun w:Path=>∑ j ∈ wx k,qh (T:RR) (s j:RR) (w (s j))*(Δ:RR)) :=
       Finset.measurable_sum _ fun j hj =>
        ((q0 (T:RR)).comp (measurable_const.prodMk
         (qp (hc (ww (Finset.mem_range.mp hj)))))).mul wv
      have jo:Measurable (fun w:Path=>w (s k)):=qp (le_refl _);have jd:Measurable (fun w:Path=>w t1):=qp (hs0 ▸ hc (Nat.zero_le k))
      have k8:Measurable (fun w:Path=>Complex.exp (Complex.I*(ξ:CC) *
        ((w (s k) - w t1 - ∑ j ∈ wx k,qh (T:RR) (s j:RR) (w (s j))*(Δ:RR):RR):CC))) :=
       Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.measurable_ofReal.comp ((jo.sub jd).sub ho)))
      exact ((js.mul k8).mul wv).indicator (k9 (s k))
     have k4:∀ w:Path,‖H_step w‖ ≤ MF:=fun w=>by
      dsimp only [H_step];by_cases hw:w ∈ S_all (s k)
      · rw [Set.indicator_of_mem hw,norm_mul,norm_mul]
        have he1:‖Complex.exp (Complex.I*(ξ:CC) *
          ((w (s k) - w t1 - ∑ j ∈ wx k,qh (T:RR) (s j:RR) (w (s j))*(Δ:RR):RR):CC))‖=1:=by
         rw [show Complex.I*(ξ:CC) *
           ((w (s k) - w t1 - ∑ j ∈ wx k,qh (T:RR) (s j:RR) (w (s j))*(Δ:RR):RR):CC) =
           ((ξ*(w (s k) - w t1 - ∑ j ∈ wx k,qh (T:RR) (s j:RR) (w (s j))*(Δ:RR)):RR):CC)*Complex.I by
            push_cast; ring]
         exact w3 _
        have he2:‖Complex.exp (-(ξ ^ 2*((t2:RR) - (s (k+1):RR)) / 2:CC))‖ ≤ 1:=by
         rw [show -(ξ ^ 2*((t2:RR) - (s (k+1):RR)) / 2:CC) =
           ((-(ξ ^ 2*((t2:RR) - (s (k+1):RR)) / 2):RR):CC) by push_cast; ring,Complex.norm_exp_ofReal]
         exact Real.exp_le_one_iff.mpr (by nlinarith [wr ξ,wl.mpr (hb (k+1) hk)])
        rw [he1,mul_one];exact le_trans (mul_le_mul (k5 w) he2 (norm_nonneg _) hMF) (le_of_eq (mul_one MF))
      · rw [Set.indicator_of_notMem hw,norm_zero]; exact hMF
     let Ψ_step:RR->RR->CC:=fun x y =>
      Complex.exp (Complex.I*(ξ:CC)*((y - x - qh (T:RR) (s k:RR) x*(Δ:RR):RR):CC))
     have hΨ_meas:Measurable (fun p:RR × RR=>Ψ_step p.1 p.2) :=
      Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.measurable_ofReal.comp
       ((measurable_snd.sub measurable_fst).sub
        (((q0 (T:RR)).comp (measurable_const.prodMk measurable_fst)).mul wv))))
     have hΨ_bd:∀ x y:RR,‖Ψ_step x y‖ ≤ 1:=fun x y=>by
      dsimp only [Ψ_step]
      rw [show Complex.I*(ξ:CC)*((y - x - qh (T:RR) (s k:RR) x*(Δ:RR):RR):CC) =
        ((ξ*(y - x - qh (T:RR) (s k:RR) x*(Δ:RR)):RR):CC)*Complex.I by push_cast; ring,
       w3]
     have h5:s (k+1) < T:=lt_of_le_of_lt (hb (k+1) hk) hz;have he:s k < T:=lt_trans (h8 k) h5
     have hI1:∫ w in qb T ∩ S_all (s k),Φ (k+1) w ∂P =
       ∫ w in qb (s k),H_step w *
        (∫ y in Icc (-1:RR) 1,
         ((qi ((s (k+1):RR) - (s k:RR)) (w (s k)) y*qc (T:RR) (s (k+1):RR) y:RR):CC) *
          Ψ_step (w (s k)) y) ∂P:=by
      have k1:∫ w in qb T ∩ S_all (s k),Φ (k+1) w ∂P =
        ∫ w in qb T,H_step w*Ψ_step (w (s k)) (w (s (k+1))) ∂P:=by
       rw [Set.inter_comm,← Measure.restrict_restrict (h4 (s k)),← integral_indicator (h4 (s k))];refine setIntegral_congr_fun h3 fun w _=>?_
       by_cases hw:w ∈ S_all (s k)
       · simp only [Set.indicator_of_mem hw,H_step,Φ]
         have h01:Complex.exp (Complex.I*(ξ:CC) *
           ((w (s (k+1)) - w t1 - ∑ j ∈ wx (k+1),qh (T:RR) (s j:RR) (w (s j))*(Δ:RR):RR):CC)) =
           Complex.exp (Complex.I*(ξ:CC) *
            ((w (s k) - w t1 - ∑ j ∈ wx k,qh (T:RR) (s j:RR) (w (s j))*(Δ:RR):RR):CC)) *
           Ψ_step (w (s k)) (w (s (k+1))):=by
          dsimp only [Ψ_step]; rw [← Complex.exp_add,Finset.sum_range_succ]; congr 1; push_cast; ring
         rw [h01]; ring
       · simp [Set.indicator_of_notMem hw,H_step]
      rw [k1];exact v5 hB (h8 k) h5 hl k4 hΨ_meas hΨ_bd
     have hI2:∫ w in qb T ∩ S_all (s k),Φ k w ∂P =
       ∫ w in qb (s k),H_step w *
        (Complex.exp (-(ξ ^ 2*(Δ:RR) / 2:CC))*((qc (T:RR) (s k:RR) (w (s k)):RR):CC)) ∂P:=by
      have k1:∫ w in qb T ∩ S_all (s k),Φ k w ∂P =
        Complex.exp (-(ξ ^ 2*(Δ:RR) / 2:CC))*∫ w in qb T,H_step w ∂P:=by
       rw [← integral_const_mul,Set.inter_comm,← Measure.restrict_restrict (h4 (s k)),
        ← integral_indicator (h4 (s k))]
       refine setIntegral_congr_fun h3 fun w _=>?_
       by_cases hw:w ∈ S_all (s k)
       · simp only [Set.indicator_of_mem hw,H_step,Φ]
         have jy:Complex.exp (-(ξ ^ 2*((t2:RR) - (s k:RR)) / 2:CC)) =
           Complex.exp (-(ξ ^ 2*(Δ:RR) / 2:CC)) *
           Complex.exp (-(ξ ^ 2*((t2:RR) - (s (k+1):RR)) / 2:CC)):=by
          rw [← Complex.exp_add]; congr 1
          have jj:((s (k+1):RR):CC) - ((s k:RR):CC)=((Δ:RR):CC):=by
           exact_mod_cast hq k
          linear_combination -(ξ:CC) ^ 2*jj / 2
         rw [jy]; ring
       · simp [Set.indicator_of_notMem hw,H_step]
      rw [k1,z1 hB he hl k4,← integral_const_mul];refine setIntegral_congr_fun (qo (s k) 1) fun w _=>by ring
     rw [hI1,hI2]
     have j6:IntegrableOn (fun w:Path=>H_step w *
       (∫ y in Icc (-1:RR) 1,
        ((qi ((s (k+1):RR) - (s k:RR)) (w (s k)) y*qc (T:RR) (s (k+1):RR) y:RR):CC) *
         Ψ_step (w (s k)) y)) (qb (s k)) P:=by
      have hd:(0:RR) < (s (k+1):RR) - (s k:RR):=by rw [hq k]; exact wn.mpr hΔ_pos
      have ki:Measurable (fun p:Path × RR=>qi ((s (k+1):RR) - (s k:RR)) (p.1 (s k)) p.2) :=
       ((zx hd).comp ((ve (s k)).comp continuous_fst |>.prodMk continuous_snd)).measurable
      have kt:Measurable (fun p:Path × RR =>
        ((qi ((s (k+1):RR) - (s k:RR)) (p.1 (s k)) p.2*qc (T:RR) (s (k+1):RR) p.2:RR):CC) *
         Ψ_step (p.1 (s k)) p.2) :=
       (Complex.measurable_ofReal.comp (ki.mul ((qd (wm.mpr h5)).measurable.comp measurable_snd))).mul
        (hΨ_meas.comp (((qa (s k)).comp measurable_fst).prodMk measurable_snd))
      have:IsFiniteMeasure (P.restrict (qb (s k))):=inferInstance
      refine Integrable.of_bound
       ((hl.mono (qt (s k)) le_rfl).mul kt.stronglyMeasurable.integral_prod_right'.measurable).aestronglyMeasurable
       MF ?_
      filter_upwards [ae_restrict_mem (qo (s k) 1)] with w hw
      have hws:w (s k) ∈ Icc (-1:RR) 1:=abs_le.mp (hw (s k) (le_refl _))
      have j4:∀ y ∈ Icc (-1:RR) 1,0 ≤ qi ((s (k+1):RR) - (s k:RR)) (w (s k)) y:=fun y hy=>by
       have:=v1 hB (tsub_pos_of_lt (h8 k)) hws hy
       rwa [NNReal.coe_sub (ww (h8 k))] at this
      have ks:∫ y in Icc (-1:RR) 1,qi ((s (k+1):RR) - (s k:RR)) (w (s k)) y*qc (T:RR) (s (k+1):RR) y =
        qc (T:RR) (s k:RR) (w (s k)):=by
       rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,← wb (by norm_num:(-1:RR) ≤ 1)]
       have:=vj (T:=(T:RR)) (t:=(s k:RR)) (s:=(s (k+1):RR) - (s k:RR)) hd
        (by linarith [wm.mpr h5]) (w (s k))
       simpa [add_sub_cancel] using this
      have ku:IntegrableOn (fun y:RR =>
        ((qi ((s (k+1):RR) - (s k:RR)) (w (s k)) y*qc (T:RR) (s (k+1):RR) y:RR):CC) *
         Ψ_step (w (s k)) y) (Icc (-1:RR) 1) volume:=by
       have jv:Measurable (fun y:RR =>
         ((qi ((s (k+1):RR) - (s k:RR)) (w (s k)) y*qc (T:RR) (s (k+1):RR) y:RR):CC) *
          Ψ_step (w (s k)) y) :=
        (Complex.measurable_ofReal.comp (((qg hd (w (s k))).measurable).mul
         (qd (wm.mpr h5)).measurable)).mul
         (hΨ_meas.comp (measurable_const.prodMk wy))
       refine Integrable.mono' (((qg hd (w (s k))).mul
        (qd (wm.mpr h5))).abs).integrableOn_Icc jv.aestronglyMeasurable ?_
       filter_upwards [ae_restrict_mem wd] with y _
       rw [norm_mul,Complex.norm_real,y6];exact mul_le_of_le_one_right (ws _) (hΨ_bd _ _)
      have kj:‖∫ y in Icc (-1:RR) 1,
        ((qi ((s (k+1):RR) - (s k:RR)) (w (s k)) y*qc (T:RR) (s (k+1):RR) y:RR):CC) *
         Ψ_step (w (s k)) y‖ ≤ 1:=by
       calc ‖∫ y in Icc (-1:RR) 1,_‖
           ≤ ∫ y in Icc (-1:RR) 1,‖((qi ((s (k+1):RR) - (s k:RR)) (w (s k)) y*qc (T:RR) (s (k+1):RR) y:RR):CC) *
               Ψ_step (w (s k)) y‖:=norm_integral_le_integral_norm _
         _ ≤ ∫ y in Icc (-1:RR) 1,qi ((s (k+1):RR) - (s k:RR)) (w (s k)) y*qc (T:RR) (s (k+1):RR) y:=by
             refine setIntegral_mono_on ku.norm
               ((qg hd (w (s k))).mul (qd (wm.mpr h5))).integrableOn_Icc
               wd fun y hy=>?_
             rw [norm_mul,Complex.norm_real,y6,
               wp (mul_nonneg (j4 y hy) (qf hB (wm.mpr h5) hy).1)]
             exact mul_le_of_le_one_right (mul_nonneg (j4 y hy) (qf hB (wm.mpr h5) hy).1) (hΨ_bd _ _)
         _ = qc (T:RR) (s k:RR) (w (s k)):=ks
         _ ≤ 1:=(qf hB (wm.mpr he) hws).2
      rw [norm_mul]; exact le_trans (mul_le_mul (k4 w) kj (norm_nonneg _) hMF) (le_of_eq (mul_one MF))
     have j5:IntegrableOn (fun w:Path=>H_step w *
       (Complex.exp (-(ξ ^ 2*(Δ:RR) / 2:CC))*((qc (T:RR) (s k:RR) (w (s k)):RR):CC))) (qb (s k)) P:=by
      have:IsFiniteMeasure (P.restrict (qb (s k))):=inferInstance
      refine Integrable.of_bound
       ((hl.mono (qt (s k)) le_rfl).mul (measurable_const.mul
        (Complex.measurable_ofReal.comp ((qd (wm.mpr he)).measurable.comp
         (qa (s k)))))).aestronglyMeasurable MF ?_
      filter_upwards [ae_restrict_mem (qo (s k) 1)] with w hw
      have hws:w (s k) ∈ Icc (-1:RR) 1:=abs_le.mp (hw (s k) (le_refl _));have hh:=qf hB (wm.mpr he) hws
      have he1:‖Complex.exp (-(ξ ^ 2*(Δ:RR) / 2:CC))‖ ≤ 1:=by
       rw [show -(ξ ^ 2*(Δ:RR) / 2:CC)=((-(ξ ^ 2*(Δ:RR) / 2):RR):CC) by push_cast; ring,
        Complex.norm_exp_ofReal]
       exact Real.exp_le_one_iff.mpr (by nlinarith [wr ξ,y8 Δ])
      rw [norm_mul,norm_mul,Complex.norm_real,y6,wp hh.1]
      have h2:‖Complex.exp (-(ξ ^ 2*(Δ:RR) / 2:CC))‖*qc (T:RR) (s k:RR) (w (s k)) ≤ 1:=by
       nlinarith [norm_nonneg (Complex.exp (-(ξ ^ 2*(Δ:RR) / 2:CC)))]
      exact le_trans (mul_le_mul (k4 w) h2 (mul_nonneg (norm_nonneg _) hh.1) hMF) (le_of_eq (mul_one MF))
     rw [← integral_sub j6 j5]
     calc ‖∫ w in qb (s k),_ ∂P‖
         ≤ ∫ w in qb (s k),‖H_step w *
             ((∫ y in Icc (-1:RR) 1,
               ((qi ((s (k+1):RR) - (s k:RR)) (w (s k)) y*qc (T:RR) (s (k+1):RR) y:RR):CC) *
                 Ψ_step (w (s k)) y) -
               Complex.exp (-(ξ ^ 2*(Δ:RR) / 2:CC))*((qc (T:RR) (s k:RR) (w (s k)):RR):CC))‖ ∂P:=by
           have jp:∀ w:Path,
               H_step w*(∫ y in Icc (-1:RR) 1,
                 ((qi ((s (k+1):RR) - (s k:RR)) (w (s k)) y*qc (T:RR) (s (k+1):RR) y:RR):CC) *
                   Ψ_step (w (s k)) y) -
               H_step w*(Complex.exp (-(ξ ^ 2*(Δ:RR) / 2:CC))*((qc (T:RR) (s k:RR) (w (s k)):RR):CC)) =
               H_step w*((∫ y in Icc (-1:RR) 1,
                 ((qi ((s (k+1):RR) - (s k:RR)) (w (s k)) y*qc (T:RR) (s (k+1):RR) y:RR):CC) *
                   Ψ_step (w (s k)) y) -
                 Complex.exp (-(ξ ^ 2*(Δ:RR) / 2:CC))*((qc (T:RR) (s k:RR) (w (s k)):RR):CC)):=fun w=>by ring
           simp_rw [jp];exact norm_integral_le_integral_norm _
       _ ≤ ∫ _w in qb (s k),(MF*C_step*(Δ:RR) ^ 2) ∂P:=by
           have ke:IntegrableOn (fun w:Path=>‖H_step w *
               ((∫ y in Icc (-1:RR) 1,
                 ((qi ((s (k+1):RR) - (s k:RR)) (w (s k)) y*qc (T:RR) (s (k+1):RR) y:RR):CC) *
                   Ψ_step (w (s k)) y) -
                 Complex.exp (-(ξ ^ 2*(Δ:RR) / 2:CC))*((qc (T:RR) (s k:RR) (w (s k)):RR):CC))‖)
               (qb (s k)) P:=by
             have k6:=(j6.sub j5).norm;exact k6.congr (wa fun w=>by dsimp only [Pi.sub_apply]; congr 1; ring)
           refine setIntegral_mono_on ke (integrableOn_const (hs:=measure_ne_top P _))
             (qo (s k) 1) fun w _=>?_
           by_cases hw:w ∈ S_all (s k)
           · rw [norm_mul]
             have jh:w (s k) ∈ Icc (-1+δ) (1 - δ):=by
               have h:=abs_le.mp (hw (s k) (le_refl _)); exact ⟨by linarith,by linarith⟩
             have kh:=hC_step (y8 (s k)) (wl.mpr (hb k (ww hk)))
               hΔ_pos hΔ_le_T (by have:=hq k; linarith [wm.mpr h5]) jh
             have kr:(s k:RR)+(Δ:RR)=(s (k+1):RR):=by have:=hq k; linarith
             rw [hq k,← kr];have hmul:=mul_le_mul (k4 w) kh (norm_nonneg _) hMF;linarith
           · have hH0:H_step w=0:=Set.indicator_of_notMem hw _
             rw [hH0,zero_mul,norm_zero];exact mul_nonneg (mul_nonneg hMF (ww hC_pos)) (wr _)
       _ = P.real (qb (s k))*(MF*C_step*(Δ:RR) ^ 2):=by
           rw [setIntegral_const,smul_eq_mul]
       _ ≤ 1*(MF*C_step*(Δ:RR) ^ 2):=by
           have jt:P.real (qb (s k)) ≤ 1:=by
             have h1:P (qb (s k)) ≤ 1:=prob_le_one;have h2:=ENNReal.toReal_mono ENNReal.one_ne_top h1;simpa [Measure.real] using h2
           exact wu jt (mul_nonneg (mul_nonneg hMF (ww hC_pos)) (wr _))
       _ = MF*C_step*(Δ:RR) ^ 2:=one_mul _
    calc ‖(∫ w in qb T ∩ S_all (s (k+1)),Φ (k+1) w ∂P) - (∫ w in qb T ∩ S_all (s k),Φ k w ∂P)‖
        = ‖((∫ w in qb T ∩ S_all (s (k+1)),Φ (k+1) w ∂P) - (∫ w in qb T ∩ S_all (s k),Φ (k+1) w ∂P)) +
            ((∫ w in qb T ∩ S_all (s k),Φ (k+1) w ∂P) - (∫ w in qb T ∩ S_all (s k),Φ k w ∂P))‖:=by ring_nf
      _ ≤ ‖(∫ w in qb T ∩ S_all (s (k+1)),Φ (k+1) w ∂P) - (∫ w in qb T ∩ S_all (s k),Φ (k+1) w ∂P)‖ +
          ‖(∫ w in qb T ∩ S_all (s k),Φ (k+1) w ∂P) - (∫ w in qb T ∩ S_all (s k),Φ k w ∂P)‖:=norm_add_le _ _
      _ ≤ MF*P.real ((qb T ∩ S_all (s k)) \ (qb T ∩ S_all (s (k+1))))+MF*C_step*(Δ:RR) ^ 2 :=
          add_le_add j9 j8
   let I_val:ℕ->CC:=fun k=>∫ w in qb T ∩ S_all (s k),Φ k w ∂P
   have ka:I_val N - I_val 0=∑ k ∈ wx N,(I_val (k+1) - I_val k) :=
    (Finset.sum_range_sub I_val N).symm
   have hIN:I_val N=∫ w in qb T ∩ S_all t2,F w *
     Complex.exp (Complex.I*(ξ:CC)*((w t2 - w t1 - h6 M w:RR):CC)) ∂P:=by
    dsimp only [I_val,Φ]; rw [hsN];refine setIntegral_congr_fun (h3.inter (h4 t2)) fun w _=>?_
    simp [h6,N,Δ,s]
   have hI0:I_val 0=Complex.exp (-(ξ ^ 2*((t2:RR) - (t1:RR)) / 2:CC))*∫ w in qb T ∩ S_all t1,F w ∂P:=by
    dsimp only [I_val,Φ]; rw [hs0,← integral_const_mul];refine setIntegral_congr_fun (h3.inter (h4 t1)) fun w _=>?_
    simp; ring
   have kd:∑ k ∈ wx N,P.real ((qb T ∩ S_all (s k)) \ (qb T ∩ S_all (s (k+1)))) ≤
     P.real (qb T \ S_all t2):=by
    let Dset:ℕ->Set Path:=fun k=>(qb T ∩ S_all (s k)) \ (qb T ∩ S_all (s (k+1)))
    have kz:∀ k,MeasurableSet (Dset k):=fun k =>
     (h3.inter (h4 (s k))).diff (h3.inter (h4 (s (k+1))))
    have j0:∀ i ∈ wx N,∀ j ∈ wx N,i ≠ j->Disjoint (Dset i) (Dset j):=by
     intro i _ j _ hij;rw [Set.disjoint_left];intro w hi hj;rcases lt_or_gt_of_ne hij with hlt | hgt
     · have k6:S_all (s j) ⊆ S_all (s (i+1)):=fun v hv u hu=>hv u (le_trans hu (hc hlt))
       exact hi.2 ⟨hj.1.1,k6 hj.1.2⟩
     · have k6:S_all (s i) ⊆ S_all (s (j+1)):=fun v hv u hu=>hv u (le_trans hu (hc hgt))
       exact hj.2 ⟨hi.1.1,k6 hi.1.2⟩
    have jf:(⋃ k ∈ wx N,Dset k) ⊆ qb T \ S_all t2:=by
     rintro w hw;simp only [Set.mem_iUnion,Finset.mem_range] at hw;obtain ⟨k,hk,hwk⟩:=hw;refine ⟨hwk.1.1,fun hSt2=>hwk.2 ⟨hwk.1.1,fun u hu=>hSt2 u (le_trans hu (hb (k+1) hk))⟩⟩
    have kb:∑ k ∈ wx N,P (Dset k) ≤ P (qb T \ S_all t2):=by
     rw [← measure_biUnion_finset (fun i hi j hj hij=>j0 i hi j hj hij) (fun k _=>kz k)];exact measure_mono jf
    have j3:=ENNReal.toReal_mono (measure_ne_top P _) kb;rw [ENNReal.toReal_sum (fun k _=>measure_ne_top P _)] at j3;exact j3
   rw [← hIN,← hI0,ka]
   calc ‖∑ k ∈ wx N,(I_val (k+1) - I_val k)‖
       ≤ ∑ k ∈ wx N,‖I_val (k+1) - I_val k‖:=norm_sum_le _ _
     _ ≤ ∑ k ∈ wx N,(MF*P.real ((qb T ∩ S_all (s k)) \ (qb T ∩ S_all (s (k+1)))) +
           MF*C_step*(Δ:RR) ^ 2):=Finset.sum_le_sum fun k hk=>jk k (Finset.mem_range.mp hk)
     _ = MF*(∑ k ∈ wx N,P.real ((qb T ∩ S_all (s k)) \ (qb T ∩ S_all (s (k+1))))) +
           (N:RR)*(MF*C_step*(Δ:RR) ^ 2):=by
         rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
     _ ≤ MF*P.real (qb T \ S_all t2)+MF*C_step*((t2:RR) - (t1:RR)) ^ 2 / ((M:RR)+1):=by
         have h1:=wt kd hMF
         have h2:(N:RR)*(MF*C_step*(Δ:RR) ^ 2) =
             MF*C_step*((t2:RR) - (t1:RR)) ^ 2 / ((M:RR)+1):=by
           rw [hΔ_coe]; dsimp only [N]; push_cast;have hne:((M:RR)+1) ≠ 0:=by positivity
           field_simp [hne]
         linarith
  have jb:Tendsto (fun M:ℕ =>
    ∫ w in qb T ∩ S_all t2,F w *
     Complex.exp (Complex.I*(ξ:CC)*((w t2 - w t1 - h6 M w:RR):CC)) ∂P) atTop
    (𝓝 (∫ w in qb T ∩ S_all t2,F w *
     Complex.exp (Complex.I*(ξ:CC)*((qe T w t2 - qe T w t1:RR):CC)) ∂P)):=by
   refine tendsto_integral_of_dominated_convergence (fun _=>MF) ?_ (integrableOn_const (hs:=measure_ne_top P _)) ?_ ?_
   · intro M
     have ho:Measurable (h6 M):=by
      dsimp only [h6]
      exact Finset.measurable_sum _ fun j _ =>
       ((q0 (T:RR)).comp (measurable_const.prodMk (qa _))).mul wv
     exact (hf.mul (Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.measurable_ofReal.comp (((qa t2).sub (qa t1)).sub ho))))).aestronglyMeasurable
   · intro M
     filter_upwards with w
     rw [norm_mul]
     have he1:‖Complex.exp (Complex.I*(ξ:CC)*((w t2 - w t1 - h6 M w:RR):CC))‖=1:=by
      rw [show Complex.I*(ξ:CC)*((w t2 - w t1 - h6 M w:RR):CC) =
        ((ξ*(w t2 - w t1 - h6 M w):RR):CC)*Complex.I by push_cast; ring]
      exact w3 _
     rw [he1,mul_one]; exact k5 w
   · have kn:∀ᵐ w ∂(P.restrict (qb T ∩ S_all t2)),w ∈ z3 T:=by
      have k6:qb T ∩ S_all t2 ⊆ qb T:=Set.inter_subset_left;exact ae_mono (Measure.restrict_mono k6 le_rfl) (v4 hB hT)
     filter_upwards [ae_restrict_mem (h3.inter (h4 t2)),kn] with w hw hgood
     have kv:ContinuousOn (fun r:RR=>qh (T:RR) r (w (toNNReal r))) (Icc (t1:RR) (t2:RR)):=by
      have ju:ContinuousOn (fun r:RR=>(r,w (toNNReal r))) (Icc (t1:RR) (t2:RR)) :=
       (continuous_id.prodMk (w.continuous.comp y9)).continuousOn
      have kg:MapsTo (fun r:RR=>(r,w (toNNReal r))) (Icc (t1:RR) (t2:RR))
        (Iio (T:RR) ×ˢ Ioo (-1:RR) 1):=by
       intro r hr;refine ⟨lt_of_le_of_lt hr.2 h9,?_⟩
       have jm:toNNReal r ≤ t2:=by
        rw [← wl,Real.coe_toNNReal r (le_trans (y8 t1) hr.1)]; exact hr.2
       have jz:=hw.2 (toNNReal r) jm;rw [abs_le] at jz;exact ⟨by linarith,by linarith⟩
      have kx:ContinuousOn (fun p:RR × RR=>qk (T:RR) p.1 p.2 / qc (T:RR) p.1 p.2)
        (Iio (T:RR) ×ˢ Ioo (-1:RR) 1):=by
       have h1:=(q2 (T:RR)).mono (Set.prod_mono subset_rfl (subset_univ (Ioo (-1:RR) 1)));have h2:=(q6 (T:RR)).mono (Set.prod_mono subset_rfl (subset_univ (Ioo (-1:RR) 1)));exact h1.div h2 fun p hp=>ne_of_gt (qs hB hp.1 hp.2).1
      have jr:=kx.comp ju kg;refine jr.congr fun r hr=>?_
      have jn:=kg hr
      simp only [qh,show r < (T:RR) from jn.1,show w (toNNReal r) ∈ Ioo (-1:RR) 1 from jn.2,
       and_self,↓reduceIte,Function.comp_apply]
     have jl:=yd hg kv
     have ko:∀ M:ℕ,h6 M w =
       ∑ j ∈ wx (M+1),
        qh (T:RR) ((t1:RR)+(j:RR)*(((t2:RR) - (t1:RR)) / ((M:RR)+1)))
         (w (toNNReal ((t1:RR)+(j:RR)*(((t2:RR) - (t1:RR)) / ((M:RR)+1))))) *
         (((t2:RR) - (t1:RR)) / ((M:RR)+1)):=by
      intro M; dsimp only [h6];refine Finset.sum_congr rfl fun j _=>?_
      have hΔc:(((t2 - t1) / ((M+1:ℕ):RN):RN):RR)=((t2:RR) - (t1:RR)) / ((M:RR)+1):=by
       rw [NNReal.coe_div,NNReal.coe_sub (ww h7)]; push_cast; rfl
      have htc:((t1+(j:RN)*((t2 - t1) / ((M+1:ℕ):RN)):RN):RR) =
        (t1:RR)+(j:RR)*(((t2:RR) - (t1:RR)) / ((M:RR)+1)):=by
       push_cast; rw [NNReal.coe_sub (ww h7)]
      rw [hΔc,htc,← htc,Real.toNNReal_coe]
     simp_rw [ko]
     have kc:qe T w t2 - qe T w t1 =
       w t2 - w t1 - ∫ r in (t1:RR)..(t2:RR),qh (T:RR) r (w (toNNReal r)):=by
      rw [qx hgood t2,qx hgood t1,
       min_eq_left (ww h9),min_eq_left (ww (lt_trans hg h9))]
      have km:=vv hgood
      have hi1:IntervalIntegrable (fun r=>qh (T:RR) r (w (toNNReal r))) volume 0 (t1:RR) :=
       (intervalIntegrable_iff_integrableOn_Ioc_of_le (y8 t1)).mpr
        (km.mono_set (Ioc_subset_Ioc_right (ww (lt_trans hg h9))))
      have hi2:IntervalIntegrable (fun r=>qh (T:RR) r (w (toNNReal r))) volume (t1:RR) (t2:RR) :=
       (intervalIntegrable_iff_integrableOn_Ioc_of_le (ww hg)).mpr
        (km.mono_set (Ioc_subset_Ioc (y8 t1) (ww h9)))
      have hadd:=intervalIntegral.integral_add_adjacent_intervals hi1 hi2;linarith
     rw [kc]
     have kw:Continuous (fun z:RR=>F w*Complex.exp (Complex.I*(ξ:CC)*((w t2 - w t1 - z:RR):CC))) :=
      continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
       (Complex.continuous_ofReal.comp (continuous_const.sub w0))))
     exact (kw.tendsto _).comp jl
  have jg:‖(∫ w in qb T ∩ S_all t2,F w *
     Complex.exp (Complex.I*(ξ:CC)*((qe T w t2 - qe T w t1:RR):CC)) ∂P) -
    Complex.exp (-(ξ ^ 2*((t2:RR) - (t1:RR)) / 2:CC))*∫ w in qb T ∩ S_all t1,F w ∂P‖ ≤
    MF*P.real (qb T \ S_all t2):=by
   have hL:Tendsto (fun M:ℕ =>
     ‖(∫ w in qb T ∩ S_all t2,F w *
       Complex.exp (Complex.I*(ξ:CC)*((w t2 - w t1 - h6 M w:RR):CC)) ∂P) -
      Complex.exp (-(ξ ^ 2*((t2:RR) - (t1:RR)) / 2:CC))*∫ w in qb T ∩ S_all t1,F w ∂P‖) atTop
     (𝓝 ‖(∫ w in qb T ∩ S_all t2,F w *
       Complex.exp (Complex.I*(ξ:CC)*((qe T w t2 - qe T w t1:RR):CC)) ∂P) -
      Complex.exp (-(ξ ^ 2*((t2:RR) - (t1:RR)) / 2:CC))*∫ w in qb T ∩ S_all t1,F w ∂P‖) :=
    (jb.sub tendsto_const_nhds).norm
   have hR:Tendsto (fun M:ℕ=>MF*P.real (qb T \ S_all t2) +
      MF*C_step*((t2:RR) - (t1:RR)) ^ 2 / ((M:RR)+1)) atTop
     (𝓝 (MF*P.real (qb T \ S_all t2))):=by
    have h0:Tendsto (fun M:ℕ=>MF*C_step*((t2:RR) - (t1:RR)) ^ 2 / ((M:RR)+1)) atTop (𝓝 0) :=
     tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add h0
   exact le_of_tendsto_of_tendsto hL hR (wa ji)
  have hrep1:‖(∫ w in qb T,F w*Complex.exp (Complex.I*(ξ:CC)*((qe T w t2 - qe T w t1:RR):CC)) ∂P) -
    (∫ w in qb T ∩ S_all t2,F w*Complex.exp (Complex.I*(ξ:CC)*((qe T w t2 - qe T w t1:RR):CC)) ∂P)‖ ≤
    MF*P.real (qb T \ S_all t2):=by
   have jc:Integrable (fun w:Path=>F w*Complex.exp (Complex.I*(ξ:CC)*((qe T w t2 - qe T w t1:RR):CC))) P:=by
    refine Integrable.of_bound (hf.mul (Complex.continuous_exp.measurable.comp (measurable_const.mul
     (Complex.measurable_ofReal.comp (((qa t2).comp (vg T)).sub
      ((qa t1).comp (vg T))))))).aestronglyMeasurable MF
     (wa fun w=>?_)
    rw [norm_mul]
    have he1:‖Complex.exp (Complex.I*(ξ:CC)*((qe T w t2 - qe T w t1:RR):CC))‖=1:=by
     rw [show Complex.I*(ξ:CC)*((qe T w t2 - qe T w t1:RR):CC) =
       ((ξ*(qe T w t2 - qe T w t1):RR):CC)*Complex.I by push_cast; ring]
     exact w3 _
    rw [he1,mul_one]; exact k5 w
   have k3:Disjoint (qb T ∩ S_all t2) (qb T \ S_all t2) :=
    Set.disjoint_left.mpr fun _ h1 h2=>h2.2 h1.2
   have hn:(qb T ∩ S_all t2) ∪ (qb T \ S_all t2)=qb T:=Set.inter_union_sdiff _ _;have ha:=setIntegral_union k3 (h3.diff (h4 t2)) jc.integrableOn jc.integrableOn;rw [hn] at ha;rw [ha,add_sub_cancel_left]
   calc ‖∫ w in qb T \ S_all t2,_ ∂P‖
       ≤ ∫ w in qb T \ S_all t2,‖F w*Complex.exp (Complex.I*(ξ:CC)*((qe T w t2 - qe T w t1:RR):CC))‖ ∂P :=
         norm_integral_le_integral_norm _
     _ ≤ ∫ _w in qb T \ S_all t2,MF ∂P :=
         setIntegral_mono_on jc.norm.integrableOn (integrableOn_const (hs:=measure_ne_top P _))
           (h3.diff (h4 t2)) fun w _=>by
             rw [norm_mul]
             have he1:‖Complex.exp (Complex.I*(ξ:CC)*((qe T w t2 - qe T w t1:RR):CC))‖=1:=by
               rw [show Complex.I*(ξ:CC)*((qe T w t2 - qe T w t1:RR):CC) =
                   ((ξ*(qe T w t2 - qe T w t1):RR):CC)*Complex.I by push_cast; ring]
               exact w3 _
             rw [he1,mul_one]; exact k5 w
     _ = MF*P.real (qb T \ S_all t2):=by rw [setIntegral_const,smul_eq_mul,mul_comm]
  have hrep2:‖Complex.exp (-(ξ ^ 2*((t2:RR) - (t1:RR)) / 2:CC))*(∫ w in qb T ∩ S_all t1,F w ∂P) -
    Complex.exp (-(ξ ^ 2*((t2:RR) - (t1:RR)) / 2:CC))*(∫ w in qb T,F w ∂P)‖ ≤
    MF*P.real (qb T \ S_all t2):=by
   rw [← mul_sub,norm_mul]
   have he1:‖Complex.exp (-(ξ ^ 2*((t2:RR) - (t1:RR)) / 2:CC))‖ ≤ 1:=by
    rw [show -(ξ ^ 2*((t2:RR) - (t1:RR)) / 2:CC) =
      ((-(ξ ^ 2*((t2:RR) - (t1:RR)) / 2):RR):CC) by push_cast; ring,Complex.norm_exp_ofReal]
    exact Real.exp_le_one_iff.mpr (by nlinarith [wr ξ])
   have kl:Integrable F P:=Integrable.of_bound hf.aestronglyMeasurable MF (wa k5)
   have k3:Disjoint (qb T ∩ S_all t1) (qb T \ S_all t1) :=
    Set.disjoint_left.mpr fun _ h1 h2=>h2.2 h1.2
   have hn:(qb T ∩ S_all t1) ∪ (qb T \ S_all t1)=qb T:=Set.inter_union_sdiff _ _;have ha:=setIntegral_union k3 (h3.diff (h4 t1)) kl.integrableOn kl.integrableOn;rw [hn] at ha
   have k0:(∫ w in qb T ∩ S_all t1,F w ∂P) - (∫ w in qb T,F w ∂P) =
     -∫ w in qb T \ S_all t1,F w ∂P:=by rw [ha]; abel
   rw [k0,norm_neg]
   have j7:qb T \ S_all t1 ⊆ qb T \ S_all t2 :=
    fun w hw=>⟨hw.1,fun h2=>hw.2 fun u hu=>h2 u (le_trans hu (ww h7))⟩
   have h00:P.real (qb T \ S_all t1) ≤ P.real (qb T \ S_all t2) :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono j7)
   have ja:‖∫ w in qb T \ S_all t1,F w ∂P‖ ≤ MF*P.real (qb T \ S_all t2):=by
    calc ‖∫ w in qb T \ S_all t1,F w ∂P‖
        ≤ ∫ w in qb T \ S_all t1,‖F w‖ ∂P:=norm_integral_le_integral_norm _
      _ ≤ ∫ _w in qb T \ S_all t1,MF ∂P :=
          setIntegral_mono_on kl.norm.integrableOn (integrableOn_const (hs:=measure_ne_top P _))
            (h3.diff (h4 t1)) fun w _=>k5 w
      _ = MF*P.real (qb T \ S_all t1):=by rw [setIntegral_const,smul_eq_mul,mul_comm]
      _ ≤ MF*P.real (qb T \ S_all t2):=wt h00 hMF
   calc ‖Complex.exp (-(ξ ^ 2*((t2:RR) - (t1:RR)) / 2:CC))‖*‖∫ w in qb T \ S_all t1,F w ∂P‖
       ≤ 1*(MF*P.real (qb T \ S_all t2)):=mul_le_mul he1 ja (norm_nonneg _) zero_le_one
     _ = MF*P.real (qb T \ S_all t2):=one_mul _
  calc ‖(∫ w in qb T,F w*Complex.exp (Complex.I*(ξ:CC)*((qe T w t2 - qe T w t1:RR):CC)) ∂P) -
          Complex.exp (-(ξ ^ 2*((t2:RR) - (t1:RR)) / 2:CC))*∫ w in qb T,F w ∂P‖
      = ‖((∫ w in qb T,F w*Complex.exp (Complex.I*(ξ:CC)*((qe T w t2 - qe T w t1:RR):CC)) ∂P) -
          (∫ w in qb T ∩ S_all t2,F w*Complex.exp (Complex.I*(ξ:CC)*((qe T w t2 - qe T w t1:RR):CC)) ∂P)) +
          (((∫ w in qb T ∩ S_all t2,F w*Complex.exp (Complex.I*(ξ:CC)*((qe T w t2 - qe T w t1:RR):CC)) ∂P) -
            Complex.exp (-(ξ ^ 2*((t2:RR) - (t1:RR)) / 2:CC))*∫ w in qb T ∩ S_all t1,F w ∂P) +
          (Complex.exp (-(ξ ^ 2*((t2:RR) - (t1:RR)) / 2:CC))*∫ w in qb T ∩ S_all t1,F w ∂P -
            Complex.exp (-(ξ ^ 2*((t2:RR) - (t1:RR)) / 2:CC))*∫ w in qb T,F w ∂P))‖:=by ring_nf
    _ ≤ ‖(∫ w in qb T,F w*Complex.exp (Complex.I*(ξ:CC)*((qe T w t2 - qe T w t1:RR):CC)) ∂P) -
          (∫ w in qb T ∩ S_all t2,F w*Complex.exp (Complex.I*(ξ:CC)*((qe T w t2 - qe T w t1:RR):CC)) ∂P)‖ +
        (‖(∫ w in qb T ∩ S_all t2,F w*Complex.exp (Complex.I*(ξ:CC)*((qe T w t2 - qe T w t1:RR):CC)) ∂P) -
            Complex.exp (-(ξ ^ 2*((t2:RR) - (t1:RR)) / 2:CC))*∫ w in qb T ∩ S_all t1,F w ∂P‖ +
         ‖Complex.exp (-(ξ ^ 2*((t2:RR) - (t1:RR)) / 2:CC))*∫ w in qb T ∩ S_all t1,F w ∂P -
            Complex.exp (-(ξ ^ 2*((t2:RR) - (t1:RR)) / 2:CC))*∫ w in qb T,F w ∂P‖) :=
        le_trans (norm_add_le _ _) (add_le_add (le_refl _) (norm_add_le _ _))
    _ ≤ 3*MF*P.real (qb T \ S_all t2):=by linarith
 let B:ℕ->Set Path:=fun m=>qb T \ {w:Path | ∀ u:RN,u ≤ t2->|w u| ≤ 1 - 1 / ((m:RR)+2)}
 have j2:Antitone B:=fun i j hij w hw=>by
  refine ⟨hw.1,fun hj=>hw.2 fun u hu=>?_⟩
  have h1:1 / ((j:RR)+2) ≤ 1 / ((i:RR)+2) :=
   div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 2)
  linarith [hj u hu]
 have j1:∀ m:ℕ,MeasurableSet (B m):=fun m =>
  h3.diff (qt t2 _ (zf t2 (1 - 1 / ((m:RR)+2))))
 have kq:(⋂ m:ℕ,B m) ⊆ {w:Path | ∀ u:RN,u ≤ T->|(0:RR)+w u| ≤ 1} \
   {w:Path | ∀ u:RN,u ≤ T->|(0:RR)+w u| < 1}:=by
  intro w hw;simp only [Set.mem_iInter,B,Set.mem_sdiff,Set.mem_ofPred_eq,zero_add] at hw ⊢;refine ⟨(hw 0).1,fun hlt=>?_⟩
  have jq:ContinuousOn (fun u:RN=>|w u|) (Icc 0 t2):=w.continuous.abs.continuousOn;obtain ⟨u0,hu0,hmax⟩:=isCompact_Icc.exists_isMaxOn ⟨0,le_refl 0,zero_le⟩ jq;have jw:|w u0| < 1:=hlt u0 (le_trans hu0.2 (ww hz))
  have jx:Tendsto (fun m:ℕ=>(1:RR) / ((m:RR)+2)) atTop (𝓝 0) :=
   tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨m,hm⟩:=(Metric.tendsto_atTop.mp jx) (1 - |w u0|) (sub_pos.mpr jw);have h1:=hm m (le_refl m);rw [wo,sub_zero,wq (div_pos one_pos (by positivity))] at h1
  exact (hw m).2 fun u hu=>by
   have hle:|w u| ≤ |w u0|:=hmax (show u ∈ Icc 0 t2 from ⟨zero_le,hu⟩);linarith
 have hx:P (⋂ m:ℕ,B m)=0 :=
  measure_mono_null kq (q5 hB hT (x₀:=0) (by norm_num))
 have je:Tendsto (fun m:ℕ=>P.real (B m)) atTop (𝓝 0):=by
  have h1:=tendsto_measure_iInter_atTop (fun m=>(j1 m).nullMeasurableSet) j2
   ⟨0,measure_ne_top P _⟩
  rw [hx] at h1;have h2:=(ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1;simpa [Measure.real,Function.comp_def] using h2
 have k7:‖(∫ w in qb T,F w*Complex.exp (Complex.I*(ξ:CC)*((qe T w t2 - qe T w t1:RR):CC)) ∂P) -
   Complex.exp (-(ξ ^ 2*((t2:RR) - (t1:RR)) / 2:CC))*∫ w in qb T,F w ∂P‖ ≤ 0:=by
  have kk:Tendsto (fun m:ℕ=>3*MF*P.real (B m)) atTop (𝓝 0):=by
   simpa using tendsto_const_nhds.mul je
  refine ge_of_tendsto kk (wa fun m=>?_);have hδ0:0 < 1 / ((m:RR)+2):=div_pos one_pos (by positivity)
  have hδ1:1 / ((m:RR)+2) < 1:=by
   rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α:=RR) m]
  exact k2 hδ0 hδ1
 exact sub_eq_zero.mp (norm_le_zero_iff.mp k7)
lemma yc {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) {T:RN} (hT:0 < T)
  {t1 t2:RN} (h3:t1 ≤ t2) (ξ:RR)
  {F:Path->CC} (hF:@Measurable Path CC (past t1) _ F)
  {MF:RR} (he:∀ w,‖F w‖ ≤ MF) :
  ∫ w in qb T,F w*Complex.exp (Complex.I*(ξ:CC)*((qe T w t2 - qe T w t1:RR):CC)) ∂P =
   Complex.exp (-(ξ ^ 2*((t2:RR) - (t1:RR)) / 2:CC))*∫ w in qb T,F w ∂P:=by
 have hr:Measurable F:=hF.mono (qt t1) le_rfl;by_cases heq:t1=t2
 · subst heq; simp
 have h0:t1 < t2:=lt_of_le_of_ne h3 heq
 have hp:∀ {s1 s2:RN},T ≤ s1->s1 ≤ s2 ->
   ∀ {G:Path->CC},@Measurable Path CC (past s1) _ G->(∃ MG,∀ w,‖G w‖ ≤ MG) ->
   ∫ w in qb T,G w*Complex.exp (Complex.I*(ξ:CC)*((qe T w s2 - qe T w s1:RR):CC)) ∂P =
    Complex.exp (-(ξ ^ 2*((s2:RR) - (s1:RR)) / 2:CC))*∫ w in qb T,G w ∂P:=by
  intro s1 s2 hTs1 hs12 G hG ⟨MG,hGbd⟩
  have hae:(fun w:Path=>G w*Complex.exp (Complex.I*(ξ:CC)*((qe T w s2 - qe T w s1:RR):CC)))
    =ᵐ[P.restrict (qb T)]
    fun w=>G w*Complex.exp (Complex.I*(ξ:CC)*((w s2 - w s1:RR):CC)):=by
   filter_upwards [v4 hB hT] with w hw
   rw [yf hw hTs1 (le_trans hTs1 hs12)]
  have hg:MeasurableSet (qb T):=qo T 1;rw [integral_congr_ae hae];rw [← integral_indicator hg,← integral_indicator hg]
  have h9:(qb T).indicator (fun w:Path=>G w*Complex.exp (Complex.I*(ξ:CC)*((w s2 - w s1:RR):CC))) =
    fun w=>((qb T).indicator G w)*Complex.exp (Complex.I*(ξ:CC)*((w s2 - w s1:RR):CC)):=by
   ext w; by_cases hw:w ∈ qb T <;> simp [hw]
  rw [h9]
  have hk:@MeasurableSet Path (past s1) (qb T) :=
   v0 hTs1 _ (zy T)
  have h8:@Measurable Path CC (past s1) _ ((qb T).indicator G):=by
   let _:MeasurableSpace Path:=past s1;exact hG.indicator hk
  have hy:=(v6 hB s1 h8).symm
  have hψ_m:Measurable (fun f:RN->RR=>Complex.exp (Complex.I*(ξ:CC)*((f (s2 - s1):RR):CC))) :=
   Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.measurable_ofReal.comp
    (measurable_pi_apply (s2 - s1))))
  have hf:=hy.comp wy hψ_m
  have ha:(fun w:Path=>Complex.exp (Complex.I*(ξ:CC)*((w (s1+(s2 - s1)) - w s1:RR):CC))) =
    fun w=>Complex.exp (Complex.I*(ξ:CC)*((w s2 - w s1:RR):CC)):=by
   ext w; rw [add_tsub_cancel_of_le hs12]
  have hi:IndepFun ((qb T).indicator G)
    (fun w:Path=>Complex.exp (Complex.I*(ξ:CC)*((w s2 - w s1:RR):CC))) P:=by
   change IndepFun ((qb T).indicator G)
    (fun w:Path=>Complex.exp (Complex.I*(ξ:CC)*((w (s1+(s2 - s1)) - w s1:RR):CC))) P at hf
   rwa [ha] at hf
  have hm1:AEStronglyMeasurable ((qb T).indicator G) P :=
   ((hG.mono (qt s1) le_rfl).indicator (qo T 1)).aestronglyMeasurable
  have h5:Measurable (fun w:Path=>w s2 - w s1):=(qa s2).sub (qa s1)
  have hm2:AEStronglyMeasurable (fun w:Path=>Complex.exp (Complex.I*(ξ:CC)*((w s2 - w s1:RR):CC))) P :=
   (Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.measurable_ofReal.comp h5))).aestronglyMeasurable
  rw [hi.integral_fun_mul_eq_mul_integral hm1 hm2,mul_comm];congr 1
  have hx:P.map (fun w:Path=>w s2 - w s1)=gaussianReal 0 (s2 - s1):=by
   have hl:=(hB.toIsPreBrownianReal.hasLaw_sub s2 s1).map_eq
   have hnd:nndist (s2:RR) (s1:RR)=s2 - s1:=by
    ext; simp only [coe_nndist,wo,NNReal.coe_sub hs12]
    exact wp (sub_nonneg.mpr (wl.mpr hs12))
   exact hl.trans (congrArg (gaussianReal 0) hnd)
  have hcf:=charFun_gaussianReal (μ:=(0:RR)) (v:=s2 - s1) ξ
  rw [charFun_apply_real,← hx,integral_map h5.aemeasurable
   (by fun_prop:Continuous (fun x:RR=>Complex.exp ((ξ:CC)*(x:CC)*Complex.I))).aestronglyMeasurable] at hcf
  rw [NNReal.coe_sub hs12] at hcf;simpa [mul_comm,mul_assoc,mul_left_comm] using hcf
 have ho:∀ {s1 s2:RN},s1 < s2->s2 ≤ T ->
   ∀ {G:Path->CC},@Measurable Path CC (past s1) _ G->(∃ MG,∀ w,‖G w‖ ≤ MG) ->
   ∫ w in qb T,G w*Complex.exp (Complex.I*(ξ:CC)*((qe T w s2 - qe T w s1:RR):CC)) ∂P =
    Complex.exp (-(ξ ^ 2*((s2:RR) - (s1:RR)) / 2:CC))*∫ w in qb T,G w ∂P:=by
  intro s1 s2 hs12 hs2T G hG ⟨MG,hGbd⟩;rcases lt_or_eq_of_le hs2T with hlt | hs₂_eq
  · exact zo hB hs12 hlt ξ hG hGbd
  · rw [hs₂_eq] at hs12 ⊢
    let r:ℕ->RN:=fun k=>s1+(T - s1)*(1 - 1 / ((k:RN)+2))
    have hn:∀ k:ℕ,s1 < r k:=fun k=>by
     dsimp only [r];refine lt_add_of_pos_right s1 (mul_pos (tsub_pos_of_lt hs12) ?_);rw [tsub_pos_iff_lt,div_lt_one (by positivity)]
     have:(1:RR) < (k:RR)+2:=by linarith [Nat.cast_nonneg (α:=RR) k]
     exact_mod_cast this
    have hm:∀ k:ℕ,r k < T:=fun k=>by
     dsimp only [r]
     have h1:(1:RN) - 1 / ((k:RN)+2) < 1:=by
      refine tsub_lt_self zero_lt_one (div_pos zero_lt_one (by positivity))
     calc s1+(T - s1)*(1 - 1 / ((k:RN)+2))
         < s1+(T - s1)*1:=add_lt_add_of_le_of_lt (le_refl s1) (mul_lt_mul_of_pos_left h1 (tsub_pos_of_lt hs12))
       _ = T:=by rw [mul_one,add_tsub_cancel_of_le (ww hs12)]
    have h4:Tendsto r atTop (𝓝 T):=by
     refine NNReal.tendsto_coe.mp ?_
     have h1:Tendsto (fun k:ℕ=>(1:RR) / ((k:RR)+2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
     have hz:(fun k:ℕ=>(r k:RR))=fun k:ℕ=>(s1:RR)+((T:RR) - (s1:RR))*(1 - 1 / ((k:RR)+2)):=by
      ext k; dsimp only [r]
      have hv:(1:RN) / ((k:RN)+2) ≤ 1:=by
       rw [div_le_one (by positivity)]
       have:(1:RR) ≤ (k:RR)+2:=by linarith [Nat.cast_nonneg (α:=RR) k]
       exact_mod_cast this
      rw [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_sub (ww hs12),NNReal.coe_sub hv];push_cast; rfl
     rw [hz]
     have hu:Tendsto (fun k:ℕ=>(s1:RR)+((T:RR) - (s1:RR))*(1 - 1 / ((k:RR)+2))) atTop
       (𝓝 ((s1:RR)+((T:RR) - (s1:RR))*(1 - 0))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub h1))
     simpa using hu
    have h7:Measurable G:=hG.mono (qt s1) le_rfl
    have h6:Tendsto (fun k:ℕ =>
      ∫ w in qb T,G w*Complex.exp (Complex.I*(ξ:CC)*((qe T w (r k) - qe T w s1:RR):CC)) ∂P) atTop
      (𝓝 (∫ w in qb T,G w*Complex.exp (Complex.I*(ξ:CC)*((qe T w T - qe T w s1:RR):CC)) ∂P)):=by
     refine tendsto_integral_of_dominated_convergence (fun _=>MG) ?_ (integrableOn_const (hs:=measure_ne_top P _)) ?_ ?_
     · intro k
       exact (h7.mul (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.measurable_ofReal.comp (((qa (r k)).comp (vg T)).sub
         ((qa s1).comp (vg T))))))).aestronglyMeasurable
     · intro k
       filter_upwards with w
       rw [norm_mul]
       have he1:‖Complex.exp (Complex.I*(ξ:CC)*((qe T w (r k) - qe T w s1:RR):CC))‖=1:=by
        rw [show Complex.I*(ξ:CC)*((qe T w (r k) - qe T w s1:RR):CC) =
          ((ξ*(qe T w (r k) - qe T w s1):RR):CC)*Complex.I by push_cast; ring]
        exact w3 _
       rw [he1,mul_one]; exact hGbd w
     · filter_upwards with w
       have hc:Continuous (fun z:RR=>G w*Complex.exp (Complex.I*(ξ:CC)*((z - qe T w s1:RR):CC))) :=
        continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
         (Complex.continuous_ofReal.comp (continuous_id.sub wz))))
       exact (hc.tendsto _).comp (((qe T w).continuous.tendsto T).comp h4)
    have hj:Tendsto (fun k:ℕ =>
      Complex.exp (-(ξ ^ 2*((r k:RR) - (s1:RR)) / 2:CC))*∫ w in qb T,G w ∂P) atTop
      (𝓝 (Complex.exp (-(ξ ^ 2*((T:RR) - (s1:RR)) / 2:CC))*∫ w in qb T,G w ∂P)):=by
     have hb:Continuous (fun x:RR=>Complex.exp (-(ξ ^ 2*(x - (s1:RR)) / 2:CC))*∫ w in qb T,G w ∂P) :=
      (Complex.continuous_exp.comp (by fun_prop)).mul wz
     exact (hb.tendsto (T:RR)).comp (NNReal.tendsto_coe.mpr h4)
    have ht:∀ k:ℕ,
      ∫ w in qb T,G w*Complex.exp (Complex.I*(ξ:CC)*((qe T w (r k) - qe T w s1:RR):CC)) ∂P =
       Complex.exp (-(ξ ^ 2*((r k:RR) - (s1:RR)) / 2:CC))*∫ w in qb T,G w ∂P :=
     fun k=>zo hB (hn k) (hm k) ξ hG hGbd
    simp_rw [ht] at h6;exact tendsto_nhds_unique h6 hj
 by_cases h1:T ≤ t1
 · exact hp h1 h3 hF ⟨MF,he⟩
 · have h1':t1 < T:=lt_of_not_ge h1
   by_cases h2:t2 ≤ T
   · exact ho h0 h2 hF ⟨MF,he⟩
   · have h2':T < t2:=lt_of_not_ge h2
     let G:Path->CC:=fun w=>F w*Complex.exp (Complex.I*(ξ:CC)*((qe T w T - qe T w t1:RR):CC))
     have hd:@Measurable Path CC (past T) _ G:=by
      let _:MeasurableSpace Path:=past T
      exact (hF.mono (v0 (ww h1')) le_rfl).mul
       (Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.measurable_ofReal.comp
        ((vq T (le_refl T)).sub (vq T (ww h1'))))))
     have hq:∀ w:Path,‖G w‖ ≤ MF:=fun w=>by
      dsimp only [G]; rw [norm_mul]
      have he1:‖Complex.exp (Complex.I*(ξ:CC)*((qe T w T - qe T w t1:RR):CC))‖=1:=by
       rw [show Complex.I*(ξ:CC)*((qe T w T - qe T w t1:RR):CC) =
         ((ξ*(qe T w T - qe T w t1):RR):CC)*Complex.I by push_cast; ring]
       exact w3 _
      rw [he1,mul_one]; exact he w
     have hh:(fun w:Path=>F w*Complex.exp (Complex.I*(ξ:CC)*((qe T w t2 - qe T w t1:RR):CC))) =
       fun w=>G w*Complex.exp (Complex.I*(ξ:CC)*((qe T w t2 - qe T w T:RR):CC)):=by
      ext w; dsimp only [G]; rw [mul_assoc (F w),← Complex.exp_add]; congr 2; push_cast; ring
     rw [hh,hp (le_refl T) (ww h2') hd ⟨MF,hq⟩,ho h1' (le_refl T) hF ⟨MF,he⟩,
      ← mul_assoc,← Complex.exp_add]
     congr 2; ring
lemma x9 {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) {T:RN} (hT:0 < T) :
  (q3 P T).map (qe T)=P:=by
 have:IsProbabilityMeasure (q3 P T):=v8 hB hT
 have:IsProbabilityMeasure ((q3 P T).map (qe T)) :=
  Measure.isProbabilityMeasure_map (vg T).aemeasurable
 have h4:∀ {t1 t2:RN},t1 ≤ t2->∀ (ξ:RR) {F:Path->CC},
   @Measurable Path CC (past t1) _ F->(∃ MF,∀ w,‖F w‖ ≤ MF) ->
   ∫ w,F w*Complex.exp (Complex.I*(ξ:CC)*((qe T w t2 - qe T w t1:RR):CC)) ∂(q3 P T) =
    Complex.exp (-(ξ ^ 2*((t2:RR) - (t1:RR)) / 2:CC))*∫ w,F w ∂(q3 P T):=by
  intro t1 t2 ht12 ξ F hF ⟨MF,hFbd⟩;unfold q3
  rw [integral_smul_measure,integral_smul_measure,Complex.real_smul,Complex.real_smul,
   yc hB hT ht12 ξ hF hFbd]
  ring
 have h5:∀ {t1 t2:RN},t1 ≤ t2->∀ (ξ:RR) {F:Path->CC},
   @Measurable Path CC (past t1) _ F ->
   ∫ w,F w*Complex.exp (Complex.I*(ξ:CC)*((w t2 - w t1:RR):CC)) ∂P =
    Complex.exp (-(ξ ^ 2*((t2:RR) - (t1:RR)) / 2:CC))*∫ w,F w ∂P:=by
  intro t1 t2 ht12 ξ F hF;have hv:=(v6 hB t1 hF).symm
  have hψ_m:Measurable (fun f:RN->RR=>Complex.exp (Complex.I*(ξ:CC)*((f (t2 - t1):RR):CC))) :=
   Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.measurable_ofReal.comp
    (measurable_pi_apply (t2 - t1))))
  have he:=hv.comp wy hψ_m
  have hc:(fun w:Path=>Complex.exp (Complex.I*(ξ:CC)*((w (t1+(t2 - t1)) - w t1:RR):CC))) =
    fun w=>Complex.exp (Complex.I*(ξ:CC)*((w t2 - w t1:RR):CC)):=by
   ext w; rw [add_tsub_cancel_of_le ht12]
  have hi:IndepFun F (fun w:Path=>Complex.exp (Complex.I*(ξ:CC)*((w t2 - w t1:RR):CC))) P:=by
   change IndepFun F (fun w:Path=>Complex.exp (Complex.I*(ξ:CC)*((w (t1+(t2 - t1)) - w t1:RR):CC))) P at he;rwa [hc] at he
  have h6:Measurable (fun w:Path=>w t2 - w t1):=(qa t2).sub (qa t1)
  rw [hi.integral_fun_mul_eq_mul_integral (hF.mono (qt t1) le_rfl).aestronglyMeasurable
   (Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.measurable_ofReal.comp h6))).aestronglyMeasurable,mul_comm]
  congr 1
  have hs:P.map (fun w:Path=>w t2 - w t1)=gaussianReal 0 (t2 - t1):=by
   have hl:=(hB.toIsPreBrownianReal.hasLaw_sub t2 t1).map_eq
   have hnd:nndist (t2:RR) (t1:RR)=t2 - t1:=by
    ext; simp only [coe_nndist,wo,NNReal.coe_sub ht12]
    exact wp (sub_nonneg.mpr (wl.mpr ht12))
   exact hl.trans (congrArg (gaussianReal 0) hnd)
  have hcf:=charFun_gaussianReal (μ:=(0:RR)) (v:=t2 - t1) ξ
  rw [charFun_apply_real,← hs,integral_map h6.aemeasurable
   (by fun_prop:Continuous (fun x:RR=>Complex.exp ((ξ:CC)*(x:CC)*Complex.I))).aestronglyMeasurable] at hcf
  rw [NNReal.coe_sub ht12] at hcf;simpa [mul_comm,mul_assoc,mul_left_comm] using hcf
 have h1:∀ᵐ w ∂(q3 P T),w ∈ z3 T:=by
  unfold q3;exact Measure.ae_smul_measure (v4 hB hT) _
 have hd:∀ᵐ w ∂(q3 P T),qe T w 0=0:=by
  have hP0:∀ᵐ w ∂(q3 P T),w 0=0 :=
   Measure.ae_smul_measure (ae_restrict_of_ae hB.toIsPreBrownianReal.eval_zero_ae_eq_zero) _
  filter_upwards [h1,hP0] with w hg hw0
  rw [qx hg 0,hw0]; simp
 have hb:∀ (n:ℕ) (t:Fin n->RN) (_ht:Monotone t) (a:Fin n->RR),
   ∫ w,Complex.exp (((∑ i:Fin n,a i*qe T w (t i):RR):CC)*Complex.I) ∂(q3 P T) =
    ∫ w,Complex.exp (((∑ i:Fin n,a i*w (t i):RR):CC)*Complex.I) ∂P:=by
  intro n;induction n with
  | zero=>intro t _ a; simp
  | succ k ih =>
    intro t ht a;cases k with
    | zero =>
      have hf:(fun w:Path=>Complex.exp (((∑ i:Fin 1,a i*qe T w (t i):RR):CC)*Complex.I)) =ᵐ[q3 P T]
        fun w=>(1:CC)*Complex.exp (Complex.I*(a 0:CC)*((qe T w (t 0) - qe T w 0:RR):CC)):=by
       filter_upwards [hd] with w hw0
       simp only [Fin.sum_univ_one,hw0,sub_zero,one_mul]; congr 1; push_cast; ring
      have hh:(fun w:Path=>Complex.exp (((∑ i:Fin 1,a i*w (t i):RR):CC)*Complex.I)) =ᵐ[P]
        fun w=>(1:CC)*Complex.exp (Complex.I*(a 0:CC)*((w (t 0) - w 0:RR):CC)):=by
       filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w hw0
       simp only [Fin.sum_univ_one,hw0,sub_zero,one_mul]; congr 1; push_cast; ring
      rw [integral_congr_ae hf,integral_congr_ae hh,
       h4 (zero_le (a:=t 0)) (a 0) (F:=fun _=>(1:CC))
        (by let _:MeasurableSpace Path:=past 0; exact wv) ⟨1,fun _=>by simp⟩,
       h5 (zero_le (a:=t 0)) (a 0) (F:=fun _=>(1:CC))
        (by let _:MeasurableSpace Path:=past 0; exact wv)]
      simp
    | succ m =>
      let t':Fin (m+1)->RN:=fun j=>t j.castSucc;let a':Fin (m+1)->RR:=fun j=>if j=Fin.last m then a j.castSucc+a (Fin.last (m+1)) else a j.castSucc;have h0:Monotone t':=fun i j hij=>ht (Fin.castSucc_le_castSucc_iff.mpr hij)
      have h3:t' (Fin.last m) ≤ t (Fin.last (m+1)) :=
       ht (Fin.le_last _)
      let FQ:Path->CC:=fun w =>
       Complex.exp (((∑ j:Fin (m+1),a' j*zb T (t' j) w:RR):CC)*Complex.I)
      let FP:Path->CC:=fun w =>
       Complex.exp (((∑ j:Fin (m+1),a' j*w (t' j):RR):CC)*Complex.I)
      have h7:@Measurable Path CC (past (t' (Fin.last m))) _ FQ:=by
       let _:MeasurableSpace Path:=past (t' (Fin.last m));refine Complex.continuous_exp.measurable.comp ((Complex.measurable_ofReal.comp ?_).mul wv)
       exact Finset.measurable_sum _ fun j _ =>
        measurable_const.mul (vt (h0 (Fin.le_last j)))
      have h8:@Measurable Path CC (past (t' (Fin.last m))) _ FP:=by
       let _:MeasurableSpace Path:=past (t' (Fin.last m));refine Complex.continuous_exp.measurable.comp ((Complex.measurable_ofReal.comp ?_).mul wv)
       exact Finset.measurable_sum _ fun j _ =>
        measurable_const.mul (qp (h0 (Fin.le_last j)))
      have hk:∀ w:Path,‖FQ w‖ ≤ 1:=fun w=>le_of_eq (w3 _)
      have hn:∀ X:RN->RR,
        ∑ i:Fin (m+2),a i*X (t i) =
         (∑ j:Fin (m+1),a' j*X (t' j))+a (Fin.last (m+1))*(X (t (Fin.last (m+1))) - X (t' (Fin.last m))):=by
       intro X;rw [Fin.sum_univ_castSucc]
       have ha:∑ j:Fin (m+1),a' j*X (t' j) =
         (∑ j:Fin (m+1),a j.castSucc*X (t j.castSucc))+a (Fin.last (m+1))*X (t' (Fin.last m)):=by
        have hu:∀ j:Fin (m+1),a' j*X (t' j) =
          a j.castSucc*X (t j.castSucc)+if j=Fin.last m then a (Fin.last (m+1))*X (t' (Fin.last m)) else 0:=by
         intro j; dsimp only [a',t']; split_ifs with hj
         · subst hj; ring
         · ring
        simp only [hu,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
       rw [ha]; ring
      have ho:(fun w:Path=>Complex.exp (((∑ i:Fin (m+2),a i*qe T w (t i):RR):CC)*Complex.I)) =ᵐ[q3 P T]
        fun w=>FQ w*Complex.exp (Complex.I*(a (Fin.last (m+1)):CC) *
         ((qe T w (t (Fin.last (m+1))) - qe T w (t' (Fin.last m)):RR):CC)):=by
       filter_upwards [h1] with w hw
       dsimp only [FQ]
       have hr:∑ j:Fin (m+1),a' j*zb T (t' j) w=∑ j:Fin (m+1),a' j*qe T w (t' j) :=
        Finset.sum_congr rfl fun j _=>by rw [vy hw (t' j)]
       rw [hr,← Complex.exp_add,hn (qe T w)];congr 1; push_cast; ring
      have hp:(fun w:Path=>Complex.exp (((∑ i:Fin (m+2),a i*w (t i):RR):CC)*Complex.I)) =
        fun w=>FP w*Complex.exp (Complex.I*(a (Fin.last (m+1)):CC) *
         ((w (t (Fin.last (m+1))) - w (t' (Fin.last m)):RR):CC)):=by
       ext w; dsimp only [FP];rw [← Complex.exp_add,hn w]; congr 1; push_cast; ring
      have hm:FQ =ᵐ[q3 P T] fun w =>
        Complex.exp (((∑ j:Fin (m+1),a' j*qe T w (t' j):RR):CC)*Complex.I):=by
       filter_upwards [h1] with w hw
       dsimp only [FQ];congr 2; exact_mod_cast Finset.sum_congr rfl fun j _=>by rw [vy hw (t' j)]
      rw [integral_congr_ae ho,hp,
       h4 h3 (a (Fin.last (m+1))) h7 ⟨1,hk⟩,
       h5 h3 (a (Fin.last (m+1))) h8,
       integral_congr_ae hm,ih t' h0 a']
 refine zh fun I=>?_
 have hmI:Measurable (fun w:Path=>fun u:I=>w u.val) :=
  measurable_pi_lambda _ fun u=>qa u.val
 have:IsProbabilityMeasure (((q3 P T).map (qe T)).map (fun w:Path=>fun u:I=>w u.val)) :=
  Measure.isProbabilityMeasure_map hmI.aemeasurable
 have:IsProbabilityMeasure (P.map (fun w:Path=>fun u:I=>w u.val)) :=
  Measure.isProbabilityMeasure_map hmI.aemeasurable
 refine Measure.ext_of_charFunDual (funext fun L=>?_)
 rw [charFunDual_apply,charFunDual_apply,
  integral_map hmI.aemeasurable (by fun_prop:Continuous (fun x:I->RR=>Complex.exp ((L x:CC)*Complex.I))).aestronglyMeasurable,
  integral_map hmI.aemeasurable (by fun_prop:Continuous (fun x:I->RR=>Complex.exp ((L x:CC)*Complex.I))).aestronglyMeasurable,
  integral_map (vg T).aemeasurable (by fun_prop:Continuous (fun w:Path=>Complex.exp ((L (fun u:I=>w u.val):CC)*Complex.I))).aestronglyMeasurable]
 let h2:Fin I.card ≃ I:=(I.orderIsoOfFin rfl).toEquiv;let t:Fin I.card->RN:=fun i=>(h2 i).val;have h9:Monotone t:=fun i j hij=>(I.orderIsoOfFin rfl).monotone hij;let a:Fin I.card->RR:=fun i=>L (Pi.single (h2 i) 1)
 have hq:∀ x:I->RR,L x=∑ i:Fin I.card,a i*x (h2 i):=by
  intro x
  have hx:x=∑ u:I,x u • Pi.single u (1:RR):=by
   ext v; simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs=>rw [hx]
  rw [map_sum];simp_rw [map_smul,smul_eq_mul,mul_comm (x _)];exact (Equiv.sum_comp h2 (fun u:I=>L (Pi.single u 1)*x u)).symm
 simp_rw [hq];exact hb I.card t h9 a
noncomputable def z6 (T:RN) (n:ℕ):RR :=
 (T:RR)*(1 - 1 / ((n:RR)+2))
noncomputable def vb (n:ℕ):RR :=
 1 / ((n:RR)+2)
noncomputable def ql (T:RN) (n:ℕ) (s x:RR):RR :=
 qh (T:RR) (min (max s 0) (z6 T n)) (min (max x (-1+vb n)) (1 - vb n))
lemma v3 (n:ℕ):0 < vb n/\vb n ≤ 1 / 2:=by
 unfold vb;refine ⟨div_pos one_pos (by positivity),?_⟩
 exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith [Nat.cast_nonneg (α:=RR) n])
lemma xb {T:RN} (hT:0 < T) (n:ℕ):0 < z6 T n/\z6 T n < (T:RR):=by
 have h0:(0:RR) < (T:RR):=wn.mpr hT;have hδ:=v3 n;unfold z6;refine ⟨mul_pos h0 (by unfold vb at hδ; linarith),?_⟩
 unfold vb at hδ; nlinarith
lemma vp {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) {T:RN} (hT:0 < T) (n:ℕ) :
  Continuous (fun p:RR × RR=>ql T n p.1 p.2):=by
 have ht:=xb hT n;have hδ:=v3 n;let h0:RR × RR->RR × RR:=fun p=>(min (max p.1 0) (z6 T n),min (max p.2 (-1+vb n)) (1 - vb n))
 have h3:Continuous h0 :=
  ((continuous_fst.max wz).min wz).prodMk
   ((continuous_snd.max wz).min wz)
 have h5:∀ p:RR × RR,h0 p ∈ Iio (T:RR) ×ˢ Ioo (-1:RR) 1:=by
  intro p;refine ⟨lt_of_le_of_lt (min_le_right _ _) ht.2,?_,?_⟩
  · have hle:-1+vb n ≤ 1 - vb n:=by linarith
    have hge:-1+vb n ≤ min (max p.2 (-1+vb n)) (1 - vb n) :=
     le_min (le_max_right _ _) hle
    linarith
  · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
 have h4:ContinuousOn (fun q:RR × RR=>qk (T:RR) q.1 q.2 / qc (T:RR) q.1 q.2)
   (Iio (T:RR) ×ˢ Ioo (-1:RR) 1):=by
  have h1:=(q2 (T:RR)).mono (Set.prod_mono subset_rfl (subset_univ (Ioo (-1:RR) 1)));have h2:=(q6 (T:RR)).mono (Set.prod_mono subset_rfl (subset_univ (Ioo (-1:RR) 1)));exact h1.div h2 fun q hq=>ne_of_gt (qs hB hq.1 hq.2).1
 have heq:(fun p:RR × RR=>ql T n p.1 p.2) =
   fun p=>qk (T:RR) (h0 p).1 (h0 p).2 / qc (T:RR) (h0 p).1 (h0 p).2:=by
  ext p;have hm:=h5 p
  simp only [ql,h0,qh,show min (max p.1 0) (z6 T n) < (T:RR) from hm.1,
   show min (max p.2 (-1+vb n)) (1 - vb n) ∈ Ioo (-1:RR) 1 from hm.2,and_self,↓reduceIte]
 rw [heq];exact h4.comp_continuous h3 h5
lemma xi {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) {T:RN} (hT:0 < T) (n:ℕ) :
  ∃ M L:RR,0 ≤ M/\0 ≤ L /\
   (∀ s x:RR,|ql T n s x| ≤ M) /\
   (∀ s x₁ x₂:RR,|ql T n s x₁ - ql T n s x₂| ≤ L*|x₁ - x₂|):=by
 have ht:=xb hT n;have hδ:=v3 n;have hl:0 < (T:RR) - z6 T n:=sub_pos.mpr ht.2;let K:Set (RR × RR):=Icc 0 (z6 T n) ×ˢ Icc (-1+vb n) (1 - vb n);have hm:K.Nonempty:=⟨(0,0),⟨le_refl 0,ww ht.1⟩,⟨by linarith,by linarith⟩⟩
 have hb:ContinuousOn (fun p:RR × RR=>qc (T:RR) p.1 p.2) K :=
  (q6 (T:RR)).mono (Set.prod_mono (fun t ht'=>lt_of_le_of_lt ht'.2 ht.2) (subset_univ _))
 obtain ⟨⟨s0,x₀⟩,hK0,hmin_is⟩:=(isCompact_Icc.prod isCompact_Icc).exists_isMinOn hm hb;let h5:RR:=qc (T:RR) s0 x₀
 have h0:0 < h5 :=
  (qs hB (lt_of_le_of_lt hK0.1.2 ht.2) ⟨by linarith [hK0.2.1],by linarith [hK0.2.2]⟩).1
 let M1:RR:=2*∑' k:ℕ,(ω k) ^ 0*Real.exp (-eig k*((T:RR) - z6 T n));let M2:RR:=2*∑' k:ℕ,(ω k) ^ 1*Real.exp (-eig k*((T:RR) - z6 T n));have h9:0 ≤ M1:=by positivity
 have hh:0 ≤ M2 :=
  mul_nonneg (by norm_num) (tsum_nonneg fun k=>mul_nonneg (pow_nonneg (ww (q7 k)) 1) (ww (y7 _)))
 have h7:∀ {s x:RR},s ≤ z6 T n->|qk (T:RR) s x| ≤ M1:=fun {s x} hs =>
  xj (by norm_num:(0:RR) ≤ 2) (fun k=>by split_ifs <;> simp) hl (by linarith) x
 have hc:∀ {s x:RR},s ≤ z6 T n->|vd (T:RR) s x| ≤ M2:=by
  intro s x hs
  have hf:∀ k:ℕ,|-(if Even k then 2*ω k else 0:RR)| ≤ 2*(ω k) ^ 1:=fun k=>by
   split_ifs
   · rw [abs_neg,wq (by have:=q7 k; positivity),pow_one]
   · rw [neg_zero,abs_zero,pow_one]; have:=q7 k; positivity
  have heq:vd (T:RR) s x =
    ∑' k:ℕ,-(if Even k then 2*ω k else 0:RR)*Real.exp (-eig k*((T:RR) - s))*sin (ω k*(x+1)):=by
   unfold vd φ; congr 1; ext k; ring
  rw [heq];exact v9 (by norm_num:(0:RR) ≤ 2) hf hl (by linarith) x
 let M:RR:=M1 / h5;let L:RR:=(M2+M1 ^ 2) / h5 ^ 2;refine ⟨M,L,div_nonneg h9 (ww h0),div_nonneg (by positivity) (wr _),?_,?_⟩
 · intro s x
   let s':=min (max s 0) (z6 T n);let x':=min (max x (-1+vb n)) (1 - vb n);have h3:s' ∈ Icc 0 (z6 T n):=⟨le_min (le_max_right _ _) (ww ht.1),min_le_right _ _⟩;have he:x' ∈ Icc (-1+vb n) (1 - vb n):=⟨le_min (le_max_right _ _) (by linarith),min_le_right _ _⟩
   have h4:s' < (T:RR):=lt_of_le_of_lt h3.2 ht.2;have hi:x' ∈ Ioo (-1:RR) 1:=⟨by linarith [he.1],by linarith [he.2]⟩
   have hge:h5 ≤ qc (T:RR) s' x':=hmin_is (show (s',x') ∈ K from ⟨h3,he⟩);have h6:0 < qc (T:RR) s' x':=lt_of_lt_of_le h0 hge;change |qh (T:RR) s' x'| ≤ M;simp only [qh,h4,hi,and_self,↓reduceIte,abs_div,wq h6]
   calc |qk (T:RR) s' x'| / qc (T:RR) s' x'
       ≤ M1 / qc (T:RR) s' x':=div_le_div_of_nonneg_right (h7 h3.2) (ww h6)
     _ ≤ M1 / h5:=div_le_div_of_nonneg_left h9 h0 hge
 · intro s x₁ x₂
   let s':=min (max s 0) (z6 T n);let c:RR->RR:=fun x=>min (max x (-1+vb n)) (1 - vb n);have h3:s' ∈ Icc 0 (z6 T n):=⟨le_min (le_max_right _ _) (ww ht.1),min_le_right _ _⟩;have h4:s' < (T:RR):=lt_of_le_of_lt h3.2 ht.2
   have h8:∀ x:RR,c x ∈ Icc (-1+vb n) (1 - vb n):=fun x =>
    ⟨le_min (le_max_right _ _) (by linarith),min_le_right _ _⟩
   have hg:|c x₁ - c x₂| ≤ |x₁ - x₂|:=by
    dsimp only [c]
    have h1:|min (max x₁ (-1+vb n)) (1 - vb n) - min (max x₂ (-1+vb n)) (1 - vb n)| ≤
      |max x₁ (-1+vb n) - max x₂ (-1+vb n)|:=by
     set a:=max x₁ (-1+vb n);set b:=max x₂ (-1+vb n);set c:=(1:RR) - vb n;rcases le_total a c with hac | hca <;> rcases le_total b c with hbc | hcb
     · simp only [min_eq_left hac,min_eq_left hbc,le_refl]
     · simp only [min_eq_left hac,min_eq_right hcb]
       rw [abs_le]; constructor <;> linarith [le_abs_self (a - b),neg_le_abs (a - b)]
     · simp only [min_eq_right hca,min_eq_left hbc]
       rw [abs_le]; constructor <;> linarith [le_abs_self (a - b),neg_le_abs (a - b)]
     · simp only [min_eq_right hca,min_eq_right hcb,sub_self,abs_zero,ws]
    have h2:|max x₁ (-1+vb n) - max x₂ (-1+vb n)| ≤ |x₁ - x₂|:=abs_max_sub_max_le_abs _ _ _;exact le_trans h1 h2
   have hd:∀ x:RR,ql T n s x=qk (T:RR) s' (c x) / qc (T:RR) s' (c x):=by
    intro x;have hx:=h8 x;have hn:c x ∈ Ioo (-1:RR) 1:=⟨by linarith [hx.1],by linarith [hx.2]⟩
    simp only [ql,qh,s',c,h4,hn,and_self,↓reduceIte]
   rw [hd x₁,hd x₂];let f:RR->RR:=fun y=>qk (T:RR) s' y / qc (T:RR) s' y
   have ha:∀ y ∈ Icc (-1+vb n) (1 - vb n),
     ∃ f':RR,HasDerivAt f f' y/\|f'| ≤ L:=by
    intro y hy;have hge:h5 ≤ qc (T:RR) s' y:=hmin_is (show (s',y) ∈ K from ⟨h3,hy⟩);have h6:0 < qc (T:RR) s' y:=lt_of_lt_of_le h0 hge;have hp:qc (T:RR) s' y ≤ 1:=(qf hB h4 ⟨by linarith [hy.1],by linarith [hy.2]⟩).2
    refine ⟨(vd (T:RR) s' y*qc (T:RR) s' y - qk (T:RR) s' y*qk (T:RR) s' y) /
      (qc (T:RR) s' y) ^ 2,(vx h4 y).div (vl h4 y) (ne_of_gt h6),?_⟩
    rw [abs_div,wq (sq_pos_of_pos h6)]
    have ho:|vd (T:RR) s' y*qc (T:RR) s' y - qk (T:RR) s' y*qk (T:RR) s' y| ≤ M2+M1 ^ 2:=by
     have ht1:|vd (T:RR) s' y*qc (T:RR) s' y| ≤ M2:=by
      rw [abs_mul,wq h6];exact le_trans (mul_le_mul (hc h3.2) hp (ww h6) hh) (le_of_eq (mul_one M2))
     have ht2:|qk (T:RR) s' y*qk (T:RR) s' y| ≤ M1 ^ 2:=by
      rw [abs_mul,sq];exact mul_le_mul (h7 h3.2) (h7 h3.2) (ws _) h9
     have htri:=abs_sub (vd (T:RR) s' y*qc (T:RR) s' y) (qk (T:RR) s' y*qk (T:RR) s' y);linarith
    calc |vd (T:RR) s' y*qc (T:RR) s' y - qk (T:RR) s' y*qk (T:RR) s' y| / (qc (T:RR) s' y) ^ 2
        ≤ (M2+M1 ^ 2) / (qc (T:RR) s' y) ^ 2:=div_le_div_of_nonneg_right ho (wr _)
      _ ≤ (M2+M1 ^ 2) / h5 ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h0) (by nlinarith)
   have hk:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=f) (s:=Icc (-1+vb n) (1 - vb n))
    (f':=fun y=>(vd (T:RR) s' y*qc (T:RR) s' y - qk (T:RR) s' y*qk (T:RR) s' y) /
     (qc (T:RR) s' y) ^ 2)
    (C:=L)
    (fun y hy=>by
     have hge:h5 ≤ qc (T:RR) s' y:=hmin_is (show (s',y) ∈ K from ⟨h3,hy⟩)
     exact ((vx h4 y).div (vl h4 y)
      (ne_of_gt (lt_of_lt_of_le h0 hge))).hasDerivWithinAt)
    (fun y hy=>by
     obtain ⟨f',hf',hle⟩:=ha y hy;have hge:h5 ≤ qc (T:RR) s' y:=hmin_is (show (s',y) ∈ K from ⟨h3,hy⟩)
     have hj:=hf'.unique ((vx h4 y).div (vl h4 y)
      (ne_of_gt (lt_of_lt_of_le h0 hge)))
     rw [y6,← hj]; exact hle)
    (convex_Icc _ _) (h8 x₂) (h8 x₁)
   rw [y6,y6] at hk;exact le_trans hk (wt hg (div_nonneg (by positivity) (wr _)))
lemma xg {F:Path->RR->RR}
  (h8:∀ w:Path,Continuous (F w))
  (h6:∀ t:RN,@Measurable Path RR (past t) _ (fun w=>F w (t:RR)))
  (t:RN) :
  @Measurable (Path × RR) RR (@Prod.instMeasurableSpace Path RR (past t) _) _
   (fun p:Path × RR=>F p.1 (min (max p.2 0) (t:RR))):=by
 let _:MeasurableSpace Path:=past t
 let G:ℕ->Path × RR->RR:=fun k p =>
  F p.1 (min (toNNReal ((Nat.floor (max p.2 0*(2:RR) ^ k):RR) / (2:RR) ^ k)) t:RN)
 have h4:∀ k:ℕ,Measurable (G k):=by
  intro k;let idx:Path × RR->ℕ:=fun p=>Nat.floor (max p.2 0*(2:RR) ^ k)
  have ha:Measurable idx :=
   Nat.measurable_floor.comp ((measurable_snd.max wv).mul wv)
  let g:ℕ->Path × RR->RR:=fun j p =>
   F p.1 (min (toNNReal ((j:RR) / (2:RR) ^ k)) t:RN)
  have hg:∀ j:ℕ,Measurable (g j):=fun j =>
   ((h6 (min (toNNReal ((j:RR) / (2:RR) ^ k)) t)).mono (v0 (min_le_right _ t)) le_rfl).comp measurable_fst
  have hEq:G k=fun p=>g (idx p) p:=by ext p; rfl
  rw [hEq];intro S hS;have h9:(fun p=>g (idx p) p) ⁻¹' S=⋃ j:ℕ,(idx ⁻¹' {j}) ∩ (g j ⁻¹' S):=by ext p; simp
  rw [h9];exact MeasurableSet.iUnion fun j=>(ha (measurableSet_singleton j)).inter (hg j hS)
 have h5:∀ p:Path × RR,Tendsto (fun k:ℕ=>G k p) atTop (𝓝 (F p.1 (min (max p.2 0) (t:RR)))):=by
  intro ⟨w,s⟩;refine ((h8 w).tendsto _).comp ?_
  have h3:Tendsto (fun k:ℕ=>(Nat.floor (max s 0*(2:RR) ^ k):RR) / (2:RR) ^ k)
    atTop (𝓝 (max s 0)):=by
   rw [Metric.tendsto_atTop];intro ε hε
   have hb:Tendsto (fun k:ℕ=>(1:RR) / (2:RR) ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
   obtain ⟨K,hK⟩:=(Metric.tendsto_atTop.mp hb) ε hε;refine ⟨K,fun k hk=>?_⟩
   have h0:(0:RR) < (2:RR) ^ k:=by positivity
   have hnn:0 ≤ max s 0*(2:RR) ^ k:=mul_nonneg (le_max_right _ _) (ww h0);have h1:(Nat.floor (max s 0*(2:RR) ^ k):RR) ≤ max s 0*(2:RR) ^ k:=Nat.floor_le hnn;have h2:max s 0*(2:RR) ^ k < (Nat.floor (max s 0*(2:RR) ^ k):RR)+1:=Nat.lt_floor_add_one _;have hle:(Nat.floor (max s 0*(2:RR) ^ k):RR) / (2:RR) ^ k ≤ max s 0:=(div_le_iff₀ h0).mpr h1
   have hgt:max s 0 - (Nat.floor (max s 0*(2:RR) ^ k):RR) / (2:RR) ^ k < 1 / (2:RR) ^ k:=by
    have:max s 0*(2:RR) ^ k - (Nat.floor (max s 0*(2:RR) ^ k):RR) < 1:=by linarith
    have:=div_lt_div_of_pos_right this h0
    rwa [sub_div,mul_div_cancel_right₀ _ (ne_of_gt h0)] at this
   have hKk:=hK k hk;rw [wo,sub_zero,wq (div_pos one_pos h0)] at hKk;rw [wo,abs_of_nonpos (by linarith),neg_sub]; linarith
  have h7:(fun k:ℕ=>((min (toNNReal ((Nat.floor (max s 0*(2:RR) ^ k):RR) / (2:RR) ^ k)) t:RN):RR)) =
    fun k=>min ((Nat.floor (max s 0*(2:RR) ^ k):RR) / (2:RR) ^ k) (t:RR):=by
   ext k; rw [NNReal.coe_min,Real.coe_toNNReal _ (by positivity)]
  change Tendsto (fun k:ℕ=>((min (toNNReal ((Nat.floor (max s 0*(2:RR) ^ k):RR) / (2:RR) ^ k)) t:RN):RR))
   atTop (𝓝 (min (max s 0) (t:RR)))
  rw [h7];exact h3.min tendsto_const_nhds
 exact measurable_of_tendsto_metrizable h4 (tendsto_pi_nhds.mpr h5)
lemma xd {F:RR->Path->RR}
  (h6:∀ w:Path,Continuous (fun t:RR=>F t w))
  (h5:∀ t:RR,Measurable (F t)) :
  Measurable (fun z:RR × Path=>F z.1 z.2):=by
 let G:ℕ->RR × Path->RR:=fun k z=>F ((Int.floor (z.1*(2:RR) ^ k):RR) / (2:RR) ^ k) z.2
 have h3:∀ k:ℕ,Measurable (G k):=by
  intro k;let idx:RR × Path->ℤ:=fun z=>Int.floor (z.1*(2:RR) ^ k);have h8:Measurable idx:=Int.measurable_floor.comp (measurable_fst.mul wv);let g:ℤ->RR × Path->RR:=fun j z=>F ((j:RR) / (2:RR) ^ k) z.2;have hg:∀ j:ℤ,Measurable (g j):=fun j=>(h5 _).comp measurable_snd;have hEq:G k=fun z=>g (idx z) z:=by ext z; rfl
  rw [hEq];intro S hS;have h7:(fun z=>g (idx z) z) ⁻¹' S=⋃ j:ℤ,(idx ⁻¹' {j}) ∩ (g j ⁻¹' S):=by ext z; simp
  rw [h7];exact MeasurableSet.iUnion fun j=>(h8 (measurableSet_singleton j)).inter (hg j hS)
 have h4:∀ z:RR × Path,Tendsto (fun k:ℕ=>G k z) atTop (𝓝 (F z.1 z.2)):=by
  intro ⟨t,w⟩;refine ((h6 w).tendsto t).comp ?_
  rw [Metric.tendsto_atTop];intro ε hε
  have h9:Tendsto (fun k:ℕ=>(1:RR) / (2:RR) ^ k) atTop (𝓝 0) :=
   tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨K,hK⟩:=(Metric.tendsto_atTop.mp h9) ε hε;refine ⟨K,fun k hk=>?_⟩
  have h0:(0:RR) < (2:RR) ^ k:=by positivity
  have h1:(Int.floor (t*(2:RR) ^ k):RR) ≤ t*(2:RR) ^ k:=Int.floor_le _;have h2:t*(2:RR) ^ k < (Int.floor (t*(2:RR) ^ k):RR)+1:=Int.lt_floor_add_one _;have hle:(Int.floor (t*(2:RR) ^ k):RR) / (2:RR) ^ k ≤ t:=(div_le_iff₀ h0).mpr h1
  have hgt:t - (Int.floor (t*(2:RR) ^ k):RR) / (2:RR) ^ k < 1 / (2:RR) ^ k:=by
   have:t*(2:RR) ^ k - (Int.floor (t*(2:RR) ^ k):RR) < 1:=by linarith
   have:=div_lt_div_of_pos_right this h0
   rwa [sub_div,mul_div_cancel_right₀ _ (ne_of_gt h0)] at this
  have hKk:=hK k hk;rw [wo,sub_zero,wq (div_pos one_pos h0)] at hKk;rw [wo,abs_of_nonpos (by linarith),neg_sub]; linarith
 exact measurable_of_tendsto_metrizable h3 (tendsto_pi_nhds.mpr h4)
noncomputable def qj (T:RN) (n:ℕ):ℕ->Path->RR->RR
 | 0,w,t=>w (toNNReal t) - w 0
 | k+1,w,t=>(w (toNNReal t) - w 0) +
    ∫ s in (0:RR)..(max t 0),ql T n s (qj T n k w s)
lemma q4 {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) {T:RN} (hT:0 < T) (n:ℕ) :
  ∀ (k:ℕ) (w:Path),Continuous (qj T n k w):=by
 intro k;induction k with
 | zero =>
   intro w; exact (w.continuous.comp y9).sub wz
 | succ k ih =>
   intro w
   have hcb:Continuous (fun s:RR=>ql T n s (qj T n k w s)) :=
    (vp hB hT n).comp (continuous_id.prodMk (ih w))
   have h0:Continuous (fun u:RR=>∫ s in (0:RR)..u,ql T n s (qj T n k w s)) :=
    intervalIntegral.continuous_primitive (fun a b=>hcb.intervalIntegrable a b) 0
   exact ((w.continuous.comp y9).sub wz).add
    (h0.comp (continuous_id.max wz))
lemma xo {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) {T:RN} (hT:0 < T) (n:ℕ) :
  ∀ (k:ℕ) (t:RN),@Measurable Path RR (past t) _ (fun w=>qj T n k w (t:RR)):=by
 intro k;induction k with
 | zero =>
   intro t;let _:MeasurableSpace Path:=past t
   have heq:(fun w:Path=>qj T n 0 w (t:RR))=fun w=>w t - w 0:=by
    ext w; simp [qj]
   rw [heq];exact (qp (le_refl t)).sub (qp zero_le)
 | succ k ih =>
   intro t;let _:MeasurableSpace Path:=past t;have h1:=xg (q4 hB hT n k) ih t
   have h2:Measurable (fun p:Path × RR=>ql T n p.2 (qj T n k p.1 (min (max p.2 0) (t:RR)))) :=
    (vp hB hT n).measurable.comp (measurable_snd.prodMk h1)
   have h0:Measurable (fun w:Path =>
     ∫ s in Ioc (0:RR) (t:RR),ql T n s (qj T n k w (min (max s 0) (t:RR)))) :=
    h2.stronglyMeasurable.integral_prod_right'.measurable
   have heq:(fun w:Path=>qj T n (k+1) w (t:RR))=fun w =>
     (w t - w 0)+∫ s in Ioc (0:RR) (t:RR),ql T n s (qj T n k w (min (max s 0) (t:RR))):=by
    ext w;simp only [qj,Real.toNNReal_coe,max_eq_left (y8 t)];congr 1;rw [wb (y8 t)];refine setIntegral_congr_fun wc fun s hs=>?_
    rw [max_eq_left (ww hs.1),min_eq_left hs.2]
   rw [heq];exact ((qp (le_refl t)).sub (qp zero_le)).add h0
noncomputable def qq (T:RN) (n:ℕ) (w:Path) (t:RR):RR :=
 limUnder atTop (fun k:ℕ=>qj T n k w t)
lemma xu {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) {T:RN} (hT:0 < T) (n:ℕ) :
  (∀ (w:Path),Continuous (qq T n w)) /\
  (∀ (t:RN),@Measurable Path RR (past t) _ (fun w=>qq T n w (t:RR))) /\
  (∀ (w:Path) (t:RR),0 ≤ t ->
   qq T n w t=(w (toNNReal t) - w 0)+∫ s in (0:RR)..t,ql T n s (qq T n w s)) /\
  (∀ (w:Path) {tstar:RR} (_htstar:0 ≤ tstar) {Y:RR->RR},
   ContinuousOn Y (Icc 0 tstar) ->
   (∀ t ∈ Icc 0 tstar,Y t=(w (toNNReal t) - w 0)+∫ s in (0:RR)..t,ql T n s (Y s)) ->
   ∀ t ∈ Icc 0 tstar,Y t=qq T n w t):=by
 obtain ⟨M,L,hM_nn,hL_nn,hM,hL⟩:=xi hB hT n;have h0:=vp hB hT n
 have hi:∀ (k:ℕ) (w:Path) (t:RR),
   |qj T n (k+1) w t - qj T n k w t| ≤
    M*L ^ k*(max t 0) ^ (k+1) / (Nat.factorial (k+1):RR):=by
  intro k;induction k with
  | zero =>
    intro w t;have hu:0 ≤ max t 0:=le_max_right t 0;simp only [qj,add_sub_cancel_left,pow_zero,mul_one,zero_add,pow_one,Nat.factorial_one,Nat.cast_one,div_one];rw [wb hu]
    have hd:IntegrableOn (fun s=>ql T n s (w (toNNReal s) - w 0)) (Ioc 0 (max t 0)) volume :=
     (h0.comp (continuous_id.prodMk ((w.continuous.comp y9).sub wz))).integrableOn_Ioc
    calc |∫ s in Ioc 0 (max t 0),_|
        ≤ ∫ s in Ioc 0 (max t 0),|ql T n s (w (toNNReal s) - w 0)|:=by
          simpa [y6] using norm_integral_le_integral_norm
            (μ:=volume.restrict (Ioc 0 (max t 0))) (f:=fun s=>ql T n s (w (toNNReal s) - w 0))
      _ ≤ ∫ _s in Ioc 0 (max t 0),M :=
          setIntegral_mono_on hd.norm (integrableOn_const (hs:=w2.ne)) wc fun s _=>hM s _
      _ = M*max t 0:=by
          rw [setIntegral_const,Measure.real,Real.volume_Ioc,sub_zero,wi hu,smul_eq_mul,mul_comm]
  | succ k ih =>
    intro w t;have hu:0 ≤ max t 0:=le_max_right t 0
    have hl:qj T n (k+2) w t - qj T n (k+1) w t =
      ∫ s in (0:RR)..(max t 0),(ql T n s (qj T n (k+1) w s) -
       ql T n s (qj T n k w s)):=by
     change ((w (toNNReal t) - w 0)+∫ s in (0:RR)..(max t 0),ql T n s (qj T n (k+1) w s)) -
       ((w (toNNReal t) - w 0)+∫ s in (0:RR)..(max t 0),ql T n s (qj T n k w s))=_
     rw [add_sub_add_left_eq_sub]
     exact (intervalIntegral.integral_sub
      ((h0.comp (continuous_id.prodMk (q4 hB hT n (k+1) w))).intervalIntegrable _ _)
      ((h0.comp (continuous_id.prodMk (q4 hB hT n k w))).intervalIntegrable _ _)).symm
    rw [hl,wb hu]
    have hd:IntegrableOn (fun s=>ql T n s (qj T n (k+1) w s) -
      ql T n s (qj T n k w s)) (Ioc 0 (max t 0)) volume :=
     ((h0.comp (continuous_id.prodMk (q4 hB hT n (k+1) w))).sub
      (h0.comp (continuous_id.prodMk (q4 hB hT n k w)))).integrableOn_Ioc
    have h5:∫ s in (0:RR)..(max t 0),s ^ (k+1)=(max t 0) ^ (k+2) / ((k+2:ℕ):RR):=by
     rw [integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]; push_cast; ring
    calc |∫ s in Ioc 0 (max t 0),_|
        ≤ ∫ s in Ioc 0 (max t 0),|ql T n s (qj T n (k+1) w s) -
            ql T n s (qj T n k w s)|:=by
          simpa [y6] using norm_integral_le_integral_norm
            (μ:=volume.restrict (Ioc 0 (max t 0)))
            (f:=fun s=>ql T n s (qj T n (k+1) w s) - ql T n s (qj T n k w s))
      _ ≤ ∫ s in Ioc 0 (max t 0),(M*L ^ (k+1) / (Nat.factorial (k+1):RR))*s ^ (k+1):=by
          refine setIntegral_mono_on hd.norm
            ((continuous_const.mul (continuous_pow (k+1))).integrableOn_Ioc) wc fun s hs=>?_
          have h1:=hL s (qj T n (k+1) w s) (qj T n k w s);have h2:=ih w s;rw [max_eq_left (ww hs.1)] at h2;have h3:=wt h2 hL_nn
          have h4:L*(M*L ^ k*s ^ (k+1) / (Nat.factorial (k+1):RR)) =
              (M*L ^ (k+1) / (Nat.factorial (k+1):RR))*s ^ (k+1):=by rw [pow_succ]; ring
          linarith
      _ = (M*L ^ (k+1) / (Nat.factorial (k+1):RR))*((max t 0) ^ (k+2) / ((k+2:ℕ):RR)):=by
          rw [integral_const_mul,← wb hu,h5]
      _ = M*L ^ (k+1)*(max t 0) ^ (k+2) / (Nat.factorial (k+2):RR):=by
          rw [Nat.factorial_succ (k+1),Nat.cast_mul]; ring
 have hc:∀ R:RR,0 ≤ R ->
   Summable (fun k:ℕ=>M*L ^ k*R ^ (k+1) / (Nat.factorial (k+1):RR)):=by
  intro R hR;have hs:=(Real.summable_pow_div_factorial ((L+1)*R)).comp_injective Nat.succ_injective;refine Summable.of_nonneg_of_le (fun k=>by positivity) (fun k=>?_) (hs.mul_left M)
  dsimp only [Function.comp_apply]
  have hw:L ^ k*R ^ (k+1) ≤ ((L+1)*R) ^ (k+1):=by
   rw [mul_pow,pow_succ (L+1) k];have hL1:L ^ k ≤ (L+1) ^ k:=pow_le_pow_left₀ hL_nn (by linarith) k
   have hL2:L ^ k ≤ (L+1) ^ k*(L+1):=by
    have:(1:RR) ≤ L+1:=by linarith
    nlinarith [pow_nonneg (show 0 ≤ L+1 by linarith) k]
   exact wu hL2 (pow_nonneg hR (k+1))
  have k0:M*L ^ k*R ^ (k+1) / (Nat.factorial (k+1):RR) ≤
    M*(((L+1)*R) ^ (k+1) / (Nat.factorial (k+1):RR)):=by
   rw [mul_assoc,mul_div_assoc];exact wt (div_le_div_of_nonneg_right hw (by positivity)) hM_nn
  exact k0
 have h7:∀ (w:Path) (t:RR),Tendsto (fun k:ℕ=>qj T n k w t) atTop (𝓝 (qq T n w t)):=by
  intro w t
  have hh:CauchySeq (fun k:ℕ=>qj T n k w t):=by
   refine cauchySeq_of_summable_dist (Summable.of_nonneg_of_le (fun _=>dist_nonneg) (fun k=>?_)
    (hc (max t 0) (le_max_right _ _)))
   rw [wo,abs_sub_comm]; exact hi k w t
  obtain ⟨lim,hlim⟩:=cauchySeq_tendsto_of_complete hh;have heq:qq T n w t=lim:=hlim.limUnder_eq;rwa [heq]
 have ha:∀ (w:Path) (R:RR),0 ≤ R ->
   TendstoUniformlyOn (fun k t=>qj T n k w t) (qq T n w) atTop (Iic R):=by
  intro w R hR;rw [Metric.tendstoUniformlyOn_iff];intro ε hε;let u:ℕ->RR:=fun k=>M*L ^ k*R ^ (k+1) / (Nat.factorial (k+1):RR);have hj:Summable u:=hc R hR
  have hm:Tendsto (fun N:ℕ=>∑' k:ℕ,u (k+N)) atTop (𝓝 0):=by
   have h1:∀ N:ℕ,∑' k:ℕ,u (k+N)=(∑' k:ℕ,u k) - ∑ k ∈ wx N,u k:=fun N=>by
    have:=hj.sum_add_tsum_nat_add N
    linarith
   simp_rw [h1];simpa using (tendsto_const_nhds (x:=∑' k:ℕ,u k)).sub hj.hasSum.tendsto_sum_nat
  obtain ⟨N,hN⟩:=(Metric.tendsto_atTop.mp hm) ε hε;filter_upwards [Filter.eventually_ge_atTop N] with k hk t ht
  have hq:∀ j:ℕ,|qj T n (j+1) w t - qj T n j w t| ≤ u j:=fun j=>by
   have hle:max t 0 ≤ R:=max_le ht hR
   exact le_trans (hi j w t) (div_le_div_of_nonneg_right
    (wt (pow_le_pow_left₀ (le_max_right _ _) hle _) (by positivity)) (by positivity))
  have hf:dist (qq T n w t) (qj T n k w t) ≤ ∑' j:ℕ,u (j+k):=by
   have hg:∀ m:ℕ,dist (qj T n (m+k) w t) (qj T n k w t) ≤
     ∑ j ∈ wx m,u (j+k):=by
    intro m;induction m with
    | zero=>simp
    | succ m ihm =>
      have hz:m+1+k=(m+k)+1:=by omega
      rw [hz]
      calc dist (qj T n (m+k+1) w t) (qj T n k w t)
          ≤ dist (qj T n (m+k+1) w t) (qj T n (m+k) w t) +
              dist (qj T n (m+k) w t) (qj T n k w t):=dist_triangle _ _ _
        _ ≤ u (m+k)+∑ j ∈ wx m,u (j+k):=by
            rw [wo]; exact add_le_add (hq (m+k)) ihm
        _ = ∑ j ∈ wx (m+1),u (j+k):=by rw [Finset.sum_range_succ,add_comm]
   have ho:Tendsto (fun m:ℕ=>dist (qj T n (m+k) w t) (qj T n k w t)) atTop
     (𝓝 (dist (qq T n w t) (qj T n k w t))) :=
    ((h7 w t).comp (tendsto_add_atTop_nat k)).dist tendsto_const_nhds
   have hn:Tendsto (fun m:ℕ=>∑ j ∈ wx m,u (j+k)) atTop (𝓝 (∑' j:ℕ,u (j+k))) :=
    (hj.comp_injective (add_left_injective k)).hasSum.tendsto_sum_nat
   exact le_of_tendsto_of_tendsto ho hn (wa hg)
  have hb:∑' j:ℕ,u (j+k) < ε:=by
   have h:=hN k hk;rw [wo,sub_zero,wp (tsum_nonneg fun j=>by dsimp only [u]; positivity)] at h
   exact h
  exact lt_of_le_of_lt hf hb
 refine ⟨?_,?_,?_,?_⟩
 ·
  intro w;rw [continuous_iff_continuousAt];intro t;let R:RR:=max t 0+1
  have h6:ContinuousOn (qq T n w) (Iic R) :=
   (ha w R (by positivity)).continuousOn (Filter.Frequently.of_forall fun k =>
    (q4 hB hT n k w).continuousOn)
  exact h6.continuousAt (Iic_mem_nhds (by dsimp only [R]; linarith [le_max_left t 0]))
 ·
  intro t;let _:MeasurableSpace Path:=past t
  exact measurable_of_tendsto_metrizable (fun k=>xo hB hT n k t)
   (tendsto_pi_nhds.mpr fun w=>h7 w (t:RR))
 ·
  intro w t ht
  have hL:Tendsto (fun k:ℕ=>qj T n (k+1) w t) atTop (𝓝 (qq T n w t)) :=
   (h7 w t).comp (tendsto_add_atTop_nat 1)
  have h9:Tendsto (fun k:ℕ=>∫ s in (0:RR)..t,ql T n s (qj T n k w s)) atTop
    (𝓝 (∫ s in (0:RR)..t,ql T n s (qq T n w s))):=by
   simp_rw [wb ht]
   refine tendsto_integral_of_dominated_convergence (fun _=>M)
    (fun k=>(h0.comp (continuous_id.prodMk (q4 hB hT n k w))).aestronglyMeasurable)
    (integrableOn_const (hs:=w2.ne))
    (fun k=>wa fun s=>by rw [y6]; exact hM s _)
    (wa fun s=>((h0.comp (continuous_const.prodMk w0)).tendsto _).comp (h7 w s))
  have hR:Tendsto (fun k:ℕ=>(w (toNNReal t) - w 0) +
    ∫ s in (0:RR)..t,ql T n s (qj T n k w s)) atTop
    (𝓝 ((w (toNNReal t) - w 0)+∫ s in (0:RR)..t,ql T n s (qq T n w s))) :=
   tendsto_const_nhds.add h9
  have he:∀ k:ℕ,qj T n (k+1) w t =
    (w (toNNReal t) - w 0)+∫ s in (0:RR)..t,ql T n s (qj T n k w s):=fun k=>by
   simp [qj,max_eq_left ht]
  simp_rw [he] at hL;exact tendsto_nhds_unique hL hR
 ·
  intro w tstar htstar Y hY_cont hY_eq t ht
  have h8:ContinuousOn (qq T n w) (Icc 0 tstar):=by
   have h6:ContinuousOn (qq T n w) (Iic tstar) :=
    (ha w tstar htstar).continuousOn (Filter.Frequently.of_forall fun k =>
     (q4 hB hT n k w).continuousOn)
   exact h6.mono fun s hs=>hs.2
  have hv:∀ s ∈ Icc 0 tstar,qq T n w s =
    (w (toNNReal s) - w 0)+∫ r in (0:RR)..s,ql T n r (qq T n w r):=by
   intro s hs
   have hL:Tendsto (fun k:ℕ=>qj T n (k+1) w s) atTop (𝓝 (qq T n w s)) :=
    (h7 w s).comp (tendsto_add_atTop_nat 1)
   have h9:Tendsto (fun k:ℕ=>∫ r in (0:RR)..s,ql T n r (qj T n k w r)) atTop
     (𝓝 (∫ r in (0:RR)..s,ql T n r (qq T n w r))):=by
    simp_rw [wb hs.1]
    refine tendsto_integral_of_dominated_convergence (fun _=>M)
     (fun k=>(h0.comp (continuous_id.prodMk (q4 hB hT n k w))).aestronglyMeasurable)
     (integrableOn_const (hs:=w2.ne))
     (fun k=>wa fun r=>by rw [y6]; exact hM r _)
     (wa fun r=>((h0.comp (continuous_const.prodMk w0)).tendsto _).comp (h7 w r))
   have hR:=tendsto_const_nhds (x:=w (toNNReal s) - w 0) |>.add h9
   have he:∀ k:ℕ,qj T n (k+1) w s =
     (w (toNNReal s) - w 0)+∫ r in (0:RR)..s,ql T n r (qj T n k w r):=fun k=>by
    simp [qj,max_eq_left hs.1]
   simp_rw [he] at hL;exact tendsto_nhds_unique hL hR
  obtain ⟨s_max,hs_max,hmax⟩:=isCompact_Icc.exists_isMaxOn ⟨0,le_refl 0,htstar⟩ (hY_cont.sub h8).abs;let B:RR:=|Y s_max - qq T n w s_max|
  have hB_nn:0 ≤ B:=ws _
  have hy:∀ (k:ℕ) (s:RR),s ∈ Icc 0 tstar ->
    |Y s - qq T n w s| ≤ B*(L*s) ^ k / (Nat.factorial k:RR):=by
   intro k;induction k with
   | zero =>
     intro s hs;simp only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one];exact hmax hs
   | succ k ih =>
     intro s hs
     have hl:Y s - qq T n w s =
       ∫ r in (0:RR)..s,(ql T n r (Y r) - ql T n r (qq T n w r)):=by
      rw [hY_eq s hs,hv s hs,add_sub_add_left_eq_sub,← intervalIntegral.integral_sub]
      · exact ((h0.comp_continuousOn (continuousOn_id.prodMk hY_cont)).mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
      · exact ((h0.comp_continuousOn (continuousOn_id.prodMk h8)).mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
     rw [hl,wb hs.1]
     have hd:IntegrableOn (fun r=>ql T n r (Y r) - ql T n r (qq T n w r))
       (Ioc 0 s) volume :=
      (((h0.comp_continuousOn (continuousOn_id.prodMk hY_cont)).sub
       (h0.comp_continuousOn (continuousOn_id.prodMk h8))).mono (Icc_subset_Icc_right hs.2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
     have h5:∫ r in (0:RR)..s,r ^ k=s ^ (k+1) / ((k+1:ℕ):RR):=by
      rw [integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]; push_cast; rfl
     calc |∫ r in Ioc 0 s,_|
         ≤ ∫ r in Ioc 0 s,|ql T n r (Y r) - ql T n r (qq T n w r)|:=by
           simpa [y6] using norm_integral_le_integral_norm
             (μ:=volume.restrict (Ioc 0 s))
             (f:=fun r=>ql T n r (Y r) - ql T n r (qq T n w r))
       _ ≤ ∫ r in Ioc 0 s,(B*L ^ (k+1) / (Nat.factorial k:RR))*r ^ k:=by
           refine setIntegral_mono_on hd.norm ((continuous_const.mul (continuous_pow k)).integrableOn_Ioc)
             wc fun r hr=>?_
           have hrI:r ∈ Icc 0 tstar:=⟨ww hr.1,le_trans hr.2 hs.2⟩;have h1:=hL r (Y r) (qq T n w r);have h2:=ih r hrI;have h3:=wt h2 hL_nn
           have h4:L*(B*(L*r) ^ k / (Nat.factorial k:RR)) =
               (B*L ^ (k+1) / (Nat.factorial k:RR))*r ^ k:=by rw [mul_pow,pow_succ]; ring
           linarith
       _ = (B*L ^ (k+1) / (Nat.factorial k:RR))*(s ^ (k+1) / ((k+1:ℕ):RR)):=by
           rw [integral_const_mul,← wb hs.1,h5]
       _ = B*(L*s) ^ (k+1) / (Nat.factorial (k+1):RR):=by
           rw [mul_pow,Nat.factorial_succ,Nat.cast_mul]; ring
  have hp:Tendsto (fun k:ℕ=>B*(L*t) ^ k / (Nat.factorial k:RR)) atTop (𝓝 0):=by
   have hs:=(Real.summable_pow_div_factorial (L*t)).tendsto_atTop_zero;simpa [mul_div_assoc] using tendsto_const_nhds (x:=B) |>.mul hs
  have hx:|Y t - qq T n w t| ≤ 0:=ge_of_tendsto hp (wa fun k=>hy k t ht);exact sub_eq_zero.mp (abs_nonpos_iff.mp hx)
def vc (T:RN) (n:ℕ):Set (RR × Path) :=
 {z:RR × Path | 0 ≤ z.1/\z.1 ≤ z6 T n /\
  ∀ q:ℚ,0 ≤ q->(q:RR) ≤ z.1->|qq T n z.2 (q:RR)| ≤ 1 - 2*vb n}
noncomputable def vu (T:RN) (t:RR) (w:Path):RR :=
 open Classical in
 ∑' n:ℕ,if (t,w) ∈ vc T n/\(∀ m < n,(t,w) ∉ vc T m) then
  ql T n t (qq T n w t) else 0
lemma x8 {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) {T:RN} (hT:0 < T) :
  Measurable (fun z:RR × Path=>vu T z.1 z.2) /\
  (∀ t:RN,@Measurable Path RR (past t) _ (vu T (t:RR))):=by
 classical
 have h9:=fun n=>xu hB hT n
 have h0:∀ (n:ℕ) (r:RR),0 ≤ r->Measurable (fun w:Path=>qq T n w r):=fun n r hr=>by
  have:=((h9 n).2.1 (toNNReal r)).mono (qt _) le_rfl
  rwa [Real.coe_toNNReal r hr] at this
 have h7:∀ n:ℕ,Measurable (fun z:RR × Path=>qq T n z.2 z.1):=fun n=>by
  refine xd (fun w=>(h9 n).1 w) fun r=>?_
  by_cases hr:0 ≤ r
  · exact h0 n r hr
  · have h4:(fun w:Path=>qq T n w r)=fun _=>0:=by
     ext w
     have hb:∀ k:ℕ,qj T n k w r=0:=fun k=>by
      cases k with
      | zero=>simp [qj,Real.toNNReal_of_nonpos (ww (not_le.mp hr))]
      | succ k=>simp [qj,Real.toNNReal_of_nonpos (ww (not_le.mp hr)),max_eq_right (ww (not_le.mp hr))]
     have he:Tendsto (fun k:ℕ=>qj T n k w r) atTop (𝓝 0):=by
      simp_rw [hb]; exact tendsto_const_nhds
     exact he.limUnder_eq
    rw [h4]; exact wv
 have h3:∀ n:ℕ,MeasurableSet (vc T n):=fun n=>by
  have heq:vc T n =
    {z:RR × Path | 0 ≤ z.1} ∩ {z:RR × Path | z.1 ≤ z6 T n} ∩
    ⋂ q:{q:ℚ // 0 ≤ q},({z:RR × Path | z.1 < (q.val:RR)} ∪
     {z:RR × Path | |qq T n z.2 (q.val:RR)| ≤ 1 - 2*vb n}):=by
   ext ⟨t,w⟩
   simp only [vc,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter,Set.mem_union,
    Subtype.forall,← not_le,or_iff_not_imp_left,not_not,and_assoc]
  rw [heq];refine ((measurable_fst measurableSet_Ici).inter (measurable_fst measurableSet_Iic)).inter ?_
  refine MeasurableSet.iInter fun q=>(measurable_fst measurableSet_Iio).union ?_
  exact (continuous_abs.measurable.comp ((h0 n (q.val:RR) (by exact_mod_cast q.2)).comp measurable_snd)) measurableSet_Iic
 have h5:∀ (n:ℕ) (t:RN),
   @MeasurableSet Path (past t) {w:Path | ((t:RR),w) ∈ vc T n}:=fun n t=>by
  let _:MeasurableSpace Path:=past t;by_cases ht:(t:RR) ≤ z6 T n
  · have heq:{w:Path | ((t:RR),w) ∈ vc T n} =
      ⋂ q:{q:ℚ // 0 ≤ q/\(q:RR) ≤ (t:RR)},
       {w:Path | |qq T n w (q.val:RR)| ≤ 1 - 2*vb n}:=by
     ext w; simp [vc,y8 t,ht]
    rw [heq];refine MeasurableSet.iInter fun q=>?_
    have hc:toNNReal (q.val:RR) ≤ t:=by
     rw [← wl,Real.coe_toNNReal _ (by exact_mod_cast q.2.1)]; exact q.2.2
    have hd:@Measurable Path RR (past t) _ (fun w=>qq T n w (q.val:RR)):=by
     have:=((h9 n).2.1 (toNNReal (q.val:RR))).mono (v0 hc) le_rfl
     rwa [Real.coe_toNNReal _ (by exact_mod_cast q.2.1)] at this
    exact (continuous_abs.measurable.comp hd) measurableSet_Iic
  · have hf:{w:Path | ((t:RR),w) ∈ vc T n}=∅:=by
     ext w; simp [vc,ht]
    rw [hf]; exact MeasurableSet.empty
 let term:ℕ->RR × Path->RR:=fun n z =>
  if z ∈ vc T n/\(∀ m < n,z ∉ vc T m) then ql T n z.1 (qq T n z.2 z.1) else 0
 have h6:∀ z:RR × Path,
   Tendsto (fun N:ℕ=>∑ n ∈ wx N,term n z) atTop (𝓝 (vu T z.1 z.2)):=by
  intro z;by_cases hex:∃ n:ℕ,z ∈ vc T n
  · let n0:=Nat.find hex
    have hn0:z ∈ vc T n0/\∀ m < n0,z ∉ vc T m:=⟨Nat.find_spec hex,fun m hm=>Nat.find_min hex hm⟩
    have h4:∀ n:ℕ,n ≠ n0->term n z=0:=fun n hne=>by
     dsimp only [term];rw [if_neg];rintro ⟨h1,h2⟩;rcases lt_or_gt_of_ne hne with hlt | hgt
     · exact hn0.2 n hlt h1
     · exact h2 n0 hgt hn0.1
    have h8:vu T z.1 z.2=term n0 z:=by
     unfold vu; exact tsum_eq_single n0 h4
    rw [h8];refine tendsto_atTop_of_eventually_const (i₀:=n0+1) fun N hN=>?_
    rw [Finset.sum_eq_single n0 (fun n _ hne=>h4 n hne) (fun hnot=>absurd (Finset.mem_range.mpr hN) hnot)]
  · push Not at hex
    have h4:∀ n:ℕ,term n z=0:=fun n=>by dsimp only [term]; rw [if_neg]; rintro ⟨h1,_⟩; exact hex n h1
    have h8:vu T z.1 z.2=0:=by
     unfold vu; change ∑' n:ℕ,term n z=0; simp_rw [h4]; exact tsum_zero
    rw [h8];simp_rw [h4,Finset.sum_const_zero]; exact tendsto_const_nhds
 refine ⟨?_,?_⟩
 · refine measurable_of_tendsto_metrizable (fun N=>Finset.measurable_sum _ fun n _=>?_)
    (tendsto_pi_nhds.mpr h6)
   have ha:MeasurableSet {z:RR × Path | z ∈ vc T n/\∀ m < n,z ∉ vc T m}:=by
    have heq:{z:RR × Path | z ∈ vc T n/\∀ m < n,z ∉ vc T m} =
      vc T n ∩ ⋂ m ∈ wx n,(vc T m)ᶜ:=by
     ext z; simp [Finset.mem_range]
    rw [heq];exact (h3 n).inter (MeasurableSet.biInter (Finset.countable_toSet _) fun m _=>(h3 m).compl)
   exact Measurable.ite ha
    ((vp hB hT n).measurable.comp (measurable_fst.prodMk (h7 n))) wv
 · intro t
   let _:MeasurableSpace Path:=past t
   refine measurable_of_tendsto_metrizable (fun N=>Finset.measurable_sum _ fun n _=>?_)
    (tendsto_pi_nhds.mpr fun w=>h6 ((t:RR),w))
   have ha:@MeasurableSet Path (past t)
     {w:Path | ((t:RR),w) ∈ vc T n/\∀ m < n,((t:RR),w) ∉ vc T m}:=by
    have heq:{w:Path | ((t:RR),w) ∈ vc T n/\∀ m < n,((t:RR),w) ∉ vc T m} =
      {w:Path | ((t:RR),w) ∈ vc T n} ∩ ⋂ m ∈ wx n,({w:Path | ((t:RR),w) ∈ vc T m})ᶜ:=by
     ext w; simp [Finset.mem_range]
    rw [heq];exact (h5 n t).inter (MeasurableSet.biInter (Finset.countable_toSet _) fun m _=>(h5 m t).compl)
   exact Measurable.ite ha
    ((vp hB hT n).measurable.comp (measurable_const.prodMk ((h9 n).2.1 t))) wv
lemma x0 {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) {T:RN} (hT:0 < T)
  {x:Path} (hh:x ∈ z3 T) (hx0:x 0=0) (hq:∀ u:RN,u ≤ T->|x u| < 1)
  {t:RR} (ht0:0 ≤ t) (htT:t < (T:RR)) :
  vu T t (qe T x)=qh (T:RR) t (x (toNNReal t)):=by
 classical
 have hn:(0:RR) < (T:RR):=wn.mpr hT;have hb:=fun n=>xu hB hT n;have hl:qe T x 0=0:=by rw [qx hh 0,hx0]; simp
 have hj:∀ s ∈ Icc (0:RR) (T:RR),
   x (toNNReal s)=(qe T x (toNNReal s) - qe T x 0) +
    ∫ r in (0:RR)..s,qh (T:RR) r (x (toNNReal r)):=by
  intro s hs;have hle:toNNReal s ≤ T:=by rw [← wl,Real.coe_toNNReal s hs.1]; exact hs.2
  rw [qx hh (toNNReal s),hl,sub_zero,
   Real.coe_toNNReal s hs.1,min_eq_left hs.2]
  ring
 obtain ⟨u0,hu0,hmax⟩:=isCompact_Icc.exists_isMaxOn (⟨0,le_refl 0,zero_le⟩:(Icc (0:RN) T).Nonempty)
  x.continuous.abs.continuousOn
 have hlt1:|x u0| < 1:=hq u0 hu0.2
 have hlim_δ:Tendsto (fun n:ℕ=>vb n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
 obtain ⟨N1,hN1⟩:=(Metric.tendsto_atTop.mp hlim_δ) ((1 - |x u0|) / 2) (by linarith)
 obtain ⟨N2,hN2⟩:=(Metric.tendsto_atTop.mp hlim_δ) (((T:RR) - t) / (T:RR)) (by positivity)
 let n0:ℕ:=max N1 N2
 have hδn0_1:2*vb n0 < 1 - |x u0|:=by
  have:=hN1 n0 (le_max_left _ _)
  rw [wo,sub_zero,wq (v3 n0).1] at this; linarith
 have h4:t ≤ z6 T n0:=by
  have:=hN2 n0 (le_max_right _ _)
  rw [wo,sub_zero,wq (v3 n0).1] at this;unfold z6; unfold vb at this;have hmul:=(lt_div_iff₀ hn).mp this;nlinarith
 have h6:∀ r:RR,r ∈ Icc 0 (z6 T n0) ->
   x (toNNReal r) ∈ Icc (-1+2*vb n0) (1 - 2*vb n0):=by
  intro r hr
  have hrT:toNNReal r ≤ T:=by
   rw [← wl,Real.coe_toNNReal r hr.1]; exact le_trans hr.2 (ww (xb hT n0).2)
  have hle:|x (toNNReal r)| ≤ |x u0|:=hmax (show toNNReal r ∈ Icc 0 T from ⟨zero_le,hrT⟩);rw [abs_le] at hle;exact ⟨by linarith,by linarith⟩
 have h3:∀ s ∈ Icc 0 (z6 T n0),x (toNNReal s)=qq T n0 (qe T x) s:=by
  refine (hb n0).2.2.2 (qe T x) (ww (xb hT n0).1)
   (x.continuous.comp y9).continuousOn fun s hs=>?_
  rw [hj s ⟨hs.1,le_trans hs.2 (ww (xb hT n0).2)⟩];congr 1;refine intervalIntegral.integral_congr fun r hr=>?_
  rw [Set.uIcc_of_le hs.1] at hr;have hrI:r ∈ Icc 0 (z6 T n0):=⟨hr.1,le_trans hr.2 hs.2⟩;have hxI:=h6 r hrI;have hδpos:=(v3 n0).1;unfold ql;rw [max_eq_left hrI.1,min_eq_left hrI.2,max_eq_left (by linarith [hxI.1]),min_eq_left (by linarith [hxI.2])]
 have h9:(t,qe T x) ∈ vc T n0:=by
  refine ⟨ht0,h4,fun q hq0 hqt=>?_⟩
  have hqI:(q:RR) ∈ Icc 0 (z6 T n0):=⟨by exact_mod_cast hq0,le_trans hqt h4⟩
  rw [← h3 (q:RR) hqI];have hxI:=h6 (q:RR) hqI;exact abs_le.mpr ⟨by linarith [hxI.1],by linarith [hxI.2]⟩
 have hex:∃ n:ℕ,(t,qe T x) ∈ vc T n:=⟨n0,h9⟩;let m0:ℕ:=Nat.find hex;have h0:(t,qe T x) ∈ vc T m0:=Nat.find_spec hex;have h7:∀ m < m0,(t,qe T x) ∉ vc T m:=fun m hm=>Nat.find_min hex hm;have hc:m0 ≤ n0:=Nat.find_min' hex h9
 have hf:vu T t (qe T x)=ql T m0 t (qq T m0 (qe T x) t):=by
  unfold vu;rw [tsum_eq_single m0]
  · exact if_pos ⟨h0,h7⟩
  · intro n hne
    rw [if_neg];rintro ⟨h1,h2⟩;rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h7 n hlt h1
    · exact h2 m0 hgt h0
 rw [hf]
 have hδ_mono:vb n0 ≤ vb m0 :=
  div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.add_le_add_right hc 2)
 have h8:∀ s ∈ Icc 0 t,|qq T m0 (qe T x) s| ≤ 1 - 2*vb m0:=by
  intro s hs;by_cases ht_zero:t=0
  · have hs0:s=0:=by linarith [hs.1,hs.2]
    subst hs0;have:=h0.2.2 0 (le_refl 0) (by simpa using ht0)
    simpa using this
  · have hk:0 < t:=lt_of_le_of_ne ht0 (Ne.symm ht_zero)
    have hd:Continuous (fun r:RR=>|qq T m0 (qe T x) r|):=((hb m0).1 (qe T x)).abs
    have hcl:IsClosed {r:RR | |qq T m0 (qe T x) r| ≤ 1 - 2*vb m0} :=
     isClosed_Iic.preimage hd
    have ha:s ∈ closure {r:RR | ∃ q:ℚ,(q:RR)=r/\0 ≤ q/\(q:RR) ≤ t}:=by
     rw [Metric.mem_closure_iff];intro ε hε;let a:RR:=max 0 (s - ε / 2);let b:RR:=min t (s+ε / 2)
     have hab:a < b:=by
      dsimp only [a,b];rw [max_lt_iff,lt_min_iff,lt_min_iff];exact ⟨⟨hk,by linarith [hs.1]⟩,⟨by linarith [hs.2],by linarith⟩⟩
     obtain ⟨q,hqa,hqb⟩:=exists_rat_btwn hab
     have hq0:(0:ℚ) ≤ q:=by
      have:(0:RR) ≤ (q:RR):=le_trans (le_max_left _ _) (ww hqa)
      exact_mod_cast this
     have hqt:(q:RR) ≤ t:=le_trans (ww hqb) (min_le_left _ _);refine ⟨(q:RR),⟨q,rfl,hq0,hqt⟩,?_⟩
     rw [wo,abs_lt];have h1:s - ε / 2 < (q:RR):=lt_of_le_of_lt (le_max_right _ _) hqa;have h2:(q:RR) < s+ε / 2:=lt_of_lt_of_le hqb (min_le_right _ _);exact ⟨by linarith,by linarith⟩
    refine hcl.closure_subset_iff.mpr ?_ ha;rintro r ⟨q,rfl,hq0,hqt⟩;exact h0.2.2 q hq0 hqt
 have h5:∀ s ∈ Icc 0 t,qq T m0 (qe T x) s=qq T n0 (qe T x) s:=by
  refine (hb n0).2.2.2 (qe T x) ht0 ((hb m0).1 (qe T x)).continuousOn fun s hs=>?_
  rw [(hb m0).2.2.1 (qe T x) s hs.1];congr 1;refine intervalIntegral.integral_congr fun r hr=>?_
  rw [Set.uIcc_of_le hs.1] at hr;have he:r ∈ Icc 0 t:=⟨hr.1,le_trans hr.2 hs.2⟩;have hp:r ≤ z6 T m0:=le_trans he.2 h0.2.1;have ho:r ≤ z6 T n0:=le_trans he.2 h4;have hbd:=abs_le.mp (h8 r he);have hδm0_pos:=(v3 m0).1;unfold ql
  rw [max_eq_left he.1,min_eq_left hp,min_eq_left ho,
   max_eq_left (by linarith [hbd.1]),min_eq_left (by linarith [hbd.2]),
   max_eq_left (by linarith [hbd.1]),min_eq_left (by linarith [hbd.2])]
 have hg:qq T m0 (qe T x) t=x (toNNReal t):=by
  rw [h5 t ⟨ht0,le_refl t⟩,← h3 t ⟨ht0,h4⟩]
 rw [hg];have hi:=abs_le.mp (hg ▸ h8 t ⟨ht0,le_refl t⟩);have hδm0_pos:=(v3 m0).1;unfold ql
 rw [max_eq_left ht0,min_eq_left h0.2.1,
  max_eq_left (by linarith [hi.1]),min_eq_left (by linarith [hi.2])]
lemma y0 {P:Measure Path} [IsProbabilityMeasure P]
  (hB:IsBrownianReal (fun u w=>w u) P) {T:RN} (hT:0 < T) :
  ∃ u:RR->Path->RR,IsEnergyControl T P u /\
   ∫ w,pathEnergy T u w ∂P =
    -log (P.real {w:Path | ∀ t:RN,t ≤ T->|w t| ≤ 1}):=by
 have hf:(0:RR) < (T:RR):=wn.mpr hT;have:IsProbabilityMeasure (q3 P T):=v8 hB hT
 have k6:(q3 P T).map (qe T)=P:=x9 hB hT;let u:RR->Path->RR:=vu T;have h0:=x8 hB hT;let QFull:Set Path:=z3 T ∩ {x:Path | x 0=0} ∩ {x:Path | ∀ r:RN,r ≤ T->|x r| < 1}
 have h8:∀ᵐ x ∂(q3 P T),x ∈ QFull:=by
  have h1:∀ᵐ x ∂(q3 P T),x ∈ z3 T :=
   Measure.ae_smul_measure (v4 hB hT) _
  have h2:∀ᵐ x ∂(q3 P T),x 0=0 :=
   Measure.ae_smul_measure (ae_restrict_of_ae hB.toIsPreBrownianReal.eval_zero_ae_eq_zero) _
  have h3:∀ᵐ x ∂(q3 P T),∀ r:RN,r ≤ T->|x r| < 1:=by
   have hu:=q5 hB hT (x₀:=0) (by norm_num)
   have heq:{w:Path | ∀ t:RN,t ≤ T->|(0:RR)+w t| ≤ 1} \
     {w:Path | ∀ t:RN,t ≤ T->|(0:RR)+w t| < 1} =
     qb T \ {w:Path | ∀ r:RN,r ≤ T->|w r| < 1}:=by ext w; simp [qb]
   rw [heq] at hu
   have hy:(P.restrict (qb T)) ({w:Path | ∀ r:RN,r ≤ T->|w r| < 1})ᶜ=0:=by
    have hw:({w:Path | ∀ r:RN,r ≤ T->|w r| < 1})ᶜ ∩ qb T =
      qb T \ {w:Path | ∀ r:RN,r ≤ T->|w r| < 1}:=by rw [Set.sdiff_eq,Set.inter_comm]
    rw [Measure.restrict_apply' (s:=qb T) (qo T 1),hw,hu]
   exact Measure.ae_smul_measure (ae_iff.mpr hy) _
  filter_upwards [h1,h2,h3] with x hx1 hx2 hx3
  exact ⟨⟨hx1,hx2⟩,hx3⟩
 let PathProp:Set Path:={w:Path |
  IntervalIntegrable (fun t=>(u t w) ^ 2) volume 0 (T:RR) /\
  ∀ t:RN,t ≤ T->|w t+(∫ s in (0:RR)..(t:RR),u s w)| ≤ 1}
 have h5:∀ x ∈ QFull,qe T x ∈ PathProp /\
   pathEnergy T u (qe T x) =
    (1 / 2:RR)*∫ t in Ioc (0:RR) (T:RR),(qh (T:RR) t (x (toNNReal t))) ^ 2:=by
  intro x ⟨⟨hgood,hx0⟩,hxlt⟩
  have k5:∀ t ∈ Ico (0:RR) (T:RR),u t (qe T x)=qh (T:RR) t (x (toNNReal t)) :=
   fun t ht=>x0 hB hT hgood hx0 hxlt ht.1 ht.2
  have hl:(fun t:RR=>u t (qe T x)) =ᵐ[volume.restrict (Ioc (0:RR) (T:RR))]
    fun t=>qh (T:RR) t (x (toNNReal t)):=by
   rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm];filter_upwards [ae_restrict_mem wf] with t ht
   exact k5 t ⟨ww ht.1,ht.2⟩
  have h9:IntegrableOn (fun t:RR=>(qh (T:RR) t (x (toNNReal t))) ^ 2) (Ioc (0:RR) (T:RR)) volume:=by
   have hm:Measurable (fun t:RR=>(qh (T:RR) t (x (toNNReal t))) ^ 2) :=
    ((q0 (T:RR)).comp (measurable_id.prodMk (x.continuous.measurable.comp continuous_real_toNNReal.measurable))).pow_const 2
   refine ⟨hm.aestronglyMeasurable,?_⟩
   rw [HasFiniteIntegral]
   have kb:∀ t:RR,‖(qh (T:RR) t (x (toNNReal t))) ^ 2‖ₑ =
     ofReal ((qh (T:RR) t (x (toNNReal t))) ^ 2):=fun t=>by
    rw [w1 (wr _)]
   simp_rw [kb]; exact hgood
  have hh:IntervalIntegrable (fun t:RR=>(u t (qe T x)) ^ 2) volume 0 (T:RR):=by
   rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (y8 T)];exact h9.congr_fun_ae (by filter_upwards [hl] with t ht; rw [ht])
  refine ⟨⟨hh,fun t ht=>?_⟩,?_⟩
  · rw [qx hgood t,min_eq_left (wl.mpr ht)]
    have hr:∫ s in (0:RR)..(t:RR),u s (qe T x) =
      ∫ s in (0:RR)..(t:RR),qh (T:RR) s (x (toNNReal s)):=by
     rw [wb (y8 t),wb (y8 t)];have hw:Ioc (0:RR) (t:RR) ⊆ Ioc (0:RR) (T:RR):=Ioc_subset_Ioc_right (wl.mpr ht);exact integral_congr_ae (ae_mono (Measure.restrict_mono hw le_rfl) hl)
    rw [hr,sub_add_cancel];exact ww (hxlt t ht)
  · unfold pathEnergy
    rw [wb (y8 T)];congr 1;exact integral_congr_ae (by filter_upwards [hl] with t ht; rw [ht])
 have ha:∀ᵐ w ∂P,w ∈ PathProp:=by
  rw [← k6]
  have h6:MeasurableSet PathProp:=by
   have kf:Measurable (fun w:Path=>∫⁻ t in Ioc (0:RR) (T:RR),ofReal ((u t w) ^ 2)) :=
    Measurable.lintegral_prod_right' (ENNReal.measurable_ofReal.comp
     ((h0.1.comp (measurable_snd.prodMk measurable_fst)).pow_const 2))
   have k4:MeasurableSet {w:Path | IntervalIntegrable (fun t=>(u t w) ^ 2) volume 0 (T:RR)}:=by
    have heq:{w:Path | IntervalIntegrable (fun t=>(u t w) ^ 2) volume 0 (T:RR)} =
      (fun w:Path=>∫⁻ t in Ioc (0:RR) (T:RR),ofReal ((u t w) ^ 2)) ⁻¹' ({⊤}ᶜ:Set RE):=by
     ext w
     simp only [Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_compl_iff,Set.mem_singleton_iff,
      intervalIntegrable_iff_integrableOn_Ioc_of_le (y8 T),IntegrableOn,Integrable,HasFiniteIntegral]
     have hm:AEStronglyMeasurable (fun t:RR=>(u t w) ^ 2) (volume.restrict (Ioc 0 (T:RR))) :=
      ((h0.1.comp (measurable_id.prodMk wv)).pow_const 2).aestronglyMeasurable
     have he:∀ t:RR,‖(u t w) ^ 2‖ₑ=ofReal ((u t w) ^ 2):=fun t=>w1 (wr _);simp_rw [he];exact ⟨fun h=>h.2.ne,fun h=>⟨hm,lt_top_iff_ne_top.mpr h⟩⟩
    rw [heq]; exact kf (measurableSet_singleton (⊤:RE)).compl
   have k3:MeasurableSet {w:Path | IntervalIntegrable (fun t=>(u t w) ^ 2) volume 0 (T:RR) /\
     ∀ t:RN,t ≤ T->|w t+(∫ s in (0:RR)..(t:RR),u s w)| ≤ 1}:=by
    have hEq:{w:Path | IntervalIntegrable (fun t=>(u t w) ^ 2) volume 0 (T:RR) /\
      ∀ t:RN,t ≤ T->|w t+(∫ s in (0:RR)..(t:RR),u s w)| ≤ 1} =
      {w:Path | IntervalIntegrable (fun t=>(u t w) ^ 2) volume 0 (T:RR)} ∩
      ⋂ q:{q:ℚ // 0 ≤ q/\(q:RR) ≤ (T:RR)},
       {w:Path | |w (toNNReal (q.val:RR))+∫ s in Ioc (0:RR) (q.val:RR),u s w| ≤ 1}:=by
     ext w;simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter,Subtype.forall];constructor
     · rintro ⟨hi,hbd⟩
       refine ⟨hi,fun q ⟨hq0,hqT⟩=>?_⟩
       have ho:toNNReal (q:RR) ≤ T:=by
        rw [← wl,Real.coe_toNNReal _ (by exact_mod_cast hq0)]; exact hqT
       have h:=hbd (toNNReal (q:RR)) ho
       rwa [Real.coe_toNNReal _ (by exact_mod_cast hq0),
        wb (by exact_mod_cast hq0)] at h
     · rintro ⟨hi,hqbd⟩
       refine ⟨hi,fun t ht=>?_⟩
       have k7:IntegrableOn (fun s:RR=>u s w) (Ioc (0:RR) (T:RR)) volume:=by
        have hsq:=(intervalIntegrable_iff_integrableOn_Ioc_of_le (y8 T)).mp hi;refine ⟨(h0.1.comp (measurable_id.prodMk wv)).aestronglyMeasurable,?_⟩
        rw [HasFiniteIntegral]
        have hle:∀ s:RR,‖u s w‖ₑ ≤ (1:RE)+‖(u s w) ^ 2‖ₑ:=fun s=>by
         rw [Real.enorm_eq_ofReal_abs,w1 (wr _),← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (wr _)]
         refine wh ?_
         have:(|u s w| - 1) ^ 2 ≥ 0:=wr _; have:=sq_abs (u s w); nlinarith
        calc ∫⁻ s in Ioc (0:RR) (T:RR),‖u s w‖ₑ
            ≤ (∫⁻ _s in Ioc (0:RR) (T:RR),(1:RE))+∫⁻ s in Ioc (0:RR) (T:RR),‖(u s w) ^ 2‖ₑ :=
              le_trans (lintegral_mono hle) (le_of_eq (lintegral_add_left wv _))
          _ < ⊤:=by rw [setLIntegral_one,Real.volume_Ioc,sub_zero]; exact ENNReal.add_lt_top.mpr ⟨wk,hsq.2⟩
       let h7:RR->RR:=(Ioc (0:RR) (T:RR)).indicator (fun s=>u s w);have k1:Integrable h7 volume:=(integrable_indicator_iff wc).mpr k7
       have kc:Continuous (fun r:RR=>|w (toNNReal r)+∫ s in (0:RR)..r,h7 s|) :=
        ((w.continuous.comp y9).add
         (intervalIntegral.continuous_primitive (fun a b=>k1.intervalIntegrable) 0)).abs
       have hcl:IsClosed {r:RR | |w (toNNReal r)+∫ s in (0:RR)..r,h7 s| ≤ 1} :=
        isClosed_Iic.preimage kc
       have hk:(t:RR) ∈ closure {r:RR | ∃ q:ℚ,(q:RR)=r/\0 ≤ q/\(q:RR) ≤ (T:RR)}:=by
        rw [Metric.mem_closure_iff];intro ε hε;let a:RR:=max 0 ((t:RR) - ε / 2);let b:RR:=min (T:RR) ((t:RR)+ε / 2)
        have hab:a < b:=by
         dsimp only [a,b]; rw [max_lt_iff,lt_min_iff,lt_min_iff];exact ⟨⟨hf,by linarith [y8 t]⟩,⟨by linarith [wl.mpr ht],by linarith⟩⟩
        obtain ⟨q,hqa,hqb⟩:=exists_rat_btwn hab;have hq0:(0:ℚ) ≤ q:=by exact_mod_cast le_trans (le_max_left _ _) (ww hqa)
        have hqT:(q:RR) ≤ (T:RR):=le_trans (ww hqb) (min_le_left _ _);refine ⟨(q:RR),⟨q,rfl,hq0,hqT⟩,?_⟩
        rw [wo,abs_lt];have h1:=lt_of_le_of_lt (le_max_right _ _) hqa;have h2:=lt_of_lt_of_le hqb (min_le_right _ _);exact ⟨by linarith,by linarith⟩
       have hq:{r:RR | ∃ q:ℚ,(q:RR)=r/\0 ≤ q/\(q:RR) ≤ (T:RR)} ⊆
         {r:RR | |w (toNNReal r)+∫ s in (0:RR)..r,h7 s| ≤ 1}:=by
        rintro r ⟨q,rfl,hq0,hqT⟩;have ho:(0:RR) ≤ (q:RR):=by exact_mod_cast hq0
        have ka:∫ s in (0:RR)..(q:RR),h7 s=∫ s in Ioc (0:RR) (q:RR),u s w:=by
         rw [wb ho]
         exact setIntegral_congr_fun wc fun s hs =>
          Set.indicator_of_mem (show s ∈ Ioc (0:RR) (T:RR) from ⟨hs.1,le_trans hs.2 hqT⟩) _
        change |w (toNNReal (q:RR))+∫ s in (0:RR)..(q:RR),h7 s| ≤ 1;rw [ka]; exact hqbd q ⟨hq0,hqT⟩
       have hy:=hcl.closure_subset_iff.mpr hq hk
       have k9:∫ s in (0:RR)..(t:RR),h7 s=∫ s in (0:RR)..(t:RR),u s w:=by
        rw [wb (y8 t),wb (y8 t)]
        exact setIntegral_congr_fun wc fun s hs =>
         Set.indicator_of_mem (show s ∈ Ioc (0:RR) (T:RR) from ⟨hs.1,le_trans hs.2 (wl.mpr ht)⟩) _
       simpa [k9,Real.toNNReal_coe] using hy
    rw [hEq];refine k4.inter (MeasurableSet.iInter fun q=>?_)
    have k0:Measurable (fun w:Path=>∫ s in Ioc (0:RR) (q.val:RR),u s w) :=
     (h0.1.comp (measurable_snd.prodMk measurable_fst)).stronglyMeasurable.integral_prod_right'.measurable
    exact (continuous_abs.measurable.comp ((qa _).add k0)) measurableSet_Iic
   exact k3
  exact (ae_map_iff (vg T).aemeasurable h6).mpr (by
   filter_upwards [h8] with x hx
   exact (h5 x hx).1)
 have hb:Measurable (pathEnergy T u):=by
  have heq:pathEnergy T u=fun w =>
    (1 / 2:RR)*∫ t in Ioc (0:RR) (T:RR),(u t w) ^ 2:=by
   ext w; unfold pathEnergy; rw [wb (y8 T)]
  rw [heq];exact measurable_const.mul ((h0.1.comp (measurable_snd.prodMk measurable_fst)).pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
 have hd:∀ w:Path,0 ≤ pathEnergy T u w:=fun w=>by
  unfold pathEnergy;rw [wb (y8 T)];exact mul_nonneg (by positivity) (integral_nonneg fun _=>wr _)
 have hn:=zc hB hT;have h4:0 < qc (T:RR) 0 0:=(qs hB hf (x:=0) (by norm_num)).1
 have hp:qc (T:RR) 0 0 ≤ 1:=(qs hB hf (x:=0) (by norm_num)).2
 have hc:∫⁻ w,ofReal (pathEnergy T u w) ∂P ≤
   ofReal (-log (qc (T:RR) 0 0)):=by
  rw [← k6,lintegral_map (f:=fun w=>ofReal (pathEnergy T u w))
   (ENNReal.measurable_ofReal.comp hb) (vg T)]
  have k2:(fun x:Path=>ofReal (pathEnergy T u (qe T x))) =ᵐ[q3 P T]
    fun x=>(1 / 2:RE)*∫⁻ t in Ioc (0:RR) (T:RR),ofReal ((qh (T:RR) t (x (toNNReal t))) ^ 2):=by
   filter_upwards [h8] with x hx
   rw [(h5 x hx).2,wg (by positivity)]
   have k8:ofReal (1 / 2:RR)=(1 / 2:RE):=by
    rw [ENNReal.ofReal_div_of_pos (by norm_num:(0:RR) < 2),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
   rw [k8]; congr 1
   have h9:IntegrableOn (fun t:RR=>(qh (T:RR) t (x (toNNReal t))) ^ 2) (Ioc (0:RR) (T:RR)) volume:=by
    have hm:=((q0 (T:RR)).comp (measurable_id.prodMk (x.continuous.measurable.comp continuous_real_toNNReal.measurable))).pow_const 2;refine ⟨hm.aestronglyMeasurable,?_⟩
    rw [HasFiniteIntegral]
    have he:∀ t:RR,‖(qh (T:RR) t (x (toNNReal t))) ^ 2‖ₑ=ofReal ((qh (T:RR) t (x (toNNReal t))) ^ 2) :=
     fun t=>w1 (wr _)
    simp_rw [he]; exact hx.1.1
   exact ofReal_integral_eq_lintegral_ofReal h9 (wa fun _=>wr _)
  rw [lintegral_congr_ae k2];unfold q3;rw [lintegral_smul_measure,smul_eq_mul,hn.2]
  calc (ofReal (qc (T:RR) 0 0))⁻¹ *
        ∫⁻ x in qb T,((1 / 2:RE)*∫⁻ t in Ioc (0:RR) (T:RR),
          ofReal ((qh (T:RR) t (x (toNNReal t))) ^ 2)) ∂P
      ≤ (ofReal (qc (T:RR) 0 0))⁻¹ *
        ofReal (-(qc (T:RR) 0 0*log (qc (T:RR) 0 0))) :=
        wt (xm hB hT) zero_le
    _ = ofReal (-log (qc (T:RR) 0 0)):=by
        have kd:0 ≤ -log (qc (T:RR) 0 0):=neg_nonneg.mpr (Real.log_nonpos (ww h4) hp);have ke:-(qc (T:RR) 0 0*log (qc (T:RR) 0 0))=qc (T:RR) 0 0*(-log (qc (T:RR) 0 0)):=by ring
        rw [ke,wg (ww h4),← mul_assoc,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h4).ne' wj,one_mul]
 have hg:Integrable (pathEnergy T u) P:=by
  refine ⟨hb.aestronglyMeasurable,?_⟩
  rw [HasFiniteIntegral]
  have he:∀ w:Path,‖pathEnergy T u w‖ₑ=ofReal (pathEnergy T u w) :=
   fun w=>w1 (hd w)
  simp_rw [he];exact lt_of_le_of_lt hc wk
 have hEC:IsEnergyControl T P u:=⟨h0.1,h0.2,ha,hg⟩
 have hv:∫ w,pathEnergy T u w ∂P ≤ -log (P.real (qb T)):=by
  rw [hn.1];have h1:=hc;rw [← ofReal_integral_eq_lintegral_ofReal hg (wa hd)] at h1;have h2:=ENNReal.toReal_mono wj h1
  rw [wi (integral_nonneg hd),
   wi (neg_nonneg.mpr (Real.log_nonpos (ww h4) hp))] at h2
  exact h2
 have hj:0 < P.real (qb T):=by rw [hn.1]; exact h4
 have hz:=yj hT hB hj hEC;refine ⟨u,hEC,le_antisymm hv hz⟩
end OMA_511767
open OMA_511767 in
theorem OMA.solution : type_of% @OMA.S_mo_511767.main := by
 refine ⟨fun T w hT hw0=>y4 T w hT hw0,fun T P _ hT hB=>?_⟩
 have h0:0 < P.real {w:Path | ∀ t:RN,t ≤ T->|w t| ≤ 1}:=by
  have h:=zc hB hT;change 0 < P.real (qb T);rw [h.1];exact (qs hB (wn.mpr hT) (x:=0) (by norm_num)).1
 refine ⟨h0,?_,?_⟩
 · obtain ⟨u,hu,heq⟩:=y0 hB hT
   exact ⟨u,hu,heq.symm⟩
 · rintro a ⟨u,hu,rfl⟩
   exact yj hT hB h0 hu
