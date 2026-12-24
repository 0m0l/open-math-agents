import OMAReductions.R_opg_textbf_convex_fair_partitions_of_convex_polygons_R1
open Finset (sum_congr sum_nonneg sum_comm sum_add_distrib sum_sub_distrib mul_sum sum_mul sum_smul smul_sum sum_le_sum sum_ite_eq sum_ite_eq' sum_eq_single sum_image sum_subset sum_filter sum_const sum_neg_distrib sum_pair sum_bij sum_range_succ single_le_sum abs_sum_le_sum_abs card_image_of_injective card_sdiff mem_filter mem_sdiff univ_nonempty sum_eq_zero sum_lt_sum sum_pos card_univ card_eq_zero sum_attach exists_ne_zero_of_sum_ne_zero sum_le_sum_of_subset_of_nonneg)
namespace P1
open MeasureTheory Set Metric Filter Topology
open OMA.S_opg_textbf_convex_fair_partitions_of_convex_polygons
lemma qs {S:Set Plane} (h:(interior S).Nonempty) :
 ∃ x₀:Plane,∃ r:ℝ,0< r/\closedBall x₀ r⊆S:=by
 obtain ⟨x₀,hx₀⟩:=h;obtain ⟨ε,hε,hball⟩:=isOpen_iff.mp isOpen_interior x₀ hx₀
 refine ⟨x₀,ε/2,by linarith,?_⟩
 exact (closedBall_subset_ball (by linarith)).trans (hball.trans interior_subset)
lemma w6 {C:Set Plane} (hconv:Convex ℝ C)
 (hspan:affineSpan ℝ C=⊤):(interior C).Nonempty:=by
 have hne:C.Nonempty:=by
  by_contra h
  rw[Set.not_nonempty_iff_eq_empty] at h;rw[h] at hspan
  have h0:(0:Plane)∈(affineSpan ℝ (∅:Set Plane):Set Plane):=by rw[hspan];trivial
  simp at h0
 have hdir:(affineSpan ℝ C).direction=⊤:=by rw[hspan,AffineSubspace.direction_top]
 obtain ⟨p₀,hp₀⟩:=hne
 have hsub:Submodule.span ℝ ((fun x=>x - p₀) '' C)=⊤:=by
  rw[← hdir,direction_affineSpan]
  apply le_antisymm
  . apply Submodule.span_le.mpr
    rintro v ⟨x,hx,rfl⟩;exact Submodule.subset_span ⟨x,hx,p₀,hp₀,rfl⟩
  . rw[vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro v ⟨x,hx,y,hy,rfl⟩
    have h1:x - p₀∈Submodule.span ℝ ((fun z=>z - p₀) '' C) :=Submodule.subset_span ⟨x,hx,rfl⟩
    have h2:y - p₀∈Submodule.span ℝ ((fun z=>z - p₀) '' C) :=Submodule.subset_span ⟨y,hy,rfl⟩
    change x -ᵥ y∈Submodule.span ℝ ((fun z=>z - p₀) '' C)
    rw[vsub_eq_sub,show x - y=(x - p₀) - (y - p₀) by abel]
    exact Submodule.sub_mem _ h1 h2
 have hfinrank:Module.finrank ℝ Plane=2:=by simp[Plane]
 have hne_bot:Submodule.span ℝ ((fun x=>x - p₀) '' C)≠ ⊥:=by
  rw[hsub];intro htop
  have h0:Module.finrank ℝ (⊤:Submodule ℝ Plane)=0:=by rw[htop];simp
  rw[finrank_top,hfinrank] at h0;omega
 have hv1_ex:∃ v₁∈(fun x=>x - p₀) '' C,v₁≠ 0:=by
  by_contra! hall
  apply hne_bot
  rw[Submodule.span_eq_bot];exact hall
 obtain ⟨v₁,hv1,hv1_ne⟩:=hv1_ex
 have hv2_ex:∃ v₂∈(fun x=>x - p₀) '' C,v₂ ∉ Submodule.span ℝ ({v₁}:Set Plane):=by
  by_contra! hall
  have hle:Submodule.span ℝ ((fun x=>x - p₀) '' C)≤ Submodule.span ℝ ({v₁}:Set Plane) :=Submodule.span_le.mpr hall
  rw[hsub] at hle;have hfr:=Submodule.finrank_mono hle;rw[finrank_top,hfinrank] at hfr
  have h1:Module.finrank ℝ (Submodule.span ℝ ({v₁}:Set Plane))≤ 1:=by
   simpa using finrank_span_le_card ({v₁}:Set Plane)
  omega
 obtain ⟨v₂,hv2,hv2_not⟩:=hv2_ex;obtain ⟨p₁,hp1,hv1eq⟩:=hv1;obtain ⟨p₂,hp2,hv2eq⟩:=hv2
 let e:(Fin 2->ℝ) →ₗ[ℝ] Plane :=
  { toFun:=fun c=>c 0•v₁+c 1•v₂
    map_add':=fun c d=>by simp[add_smul];abel
    map_smul':=fun r c=>by simp[mul_smul,smul_add] }
 have he_inj:Function.Injective e:=by
  rw[← LinearMap.ker_eq_bot,Submodule.eq_bot_iff];intro c hc;rw[LinearMap.mem_ker] at hc;change c 0•v₁+c 1•v₂=0 at hc
  have hc1:c 1=0:=by
   by_contra h1
   have hv2_eq:v₂=(-(c 0/c 1))•v₁:=by
    have h2:c 1•v₂=(-c 0)•v₁:=by
     rw[neg_smul];exact eq_neg_of_add_eq_zero_right hc
    calc v₂=(c 1)⁻¹•(c 1•v₂):=by rw[smul_smul,inv_mul_cancel₀ h1,one_smul]
      _ = (c 1)⁻¹•((-c 0)•v₁):=by rw[h2]
      _ = (-(c 0/c 1))•v₁:=by rw[smul_smul];congr 1;ring
   apply hv2_not
   rw[hv2_eq];exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton v₁))
  have hc0:c 0=0:=by
   rw[hc1,zero_smul,add_zero,smul_eq_zero] at hc;exact hc.resolve_right hv1_ne
  ext i;fin_cases i <;> assumption
 have he_surj:Function.Surjective e:=by
  rw[← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  rw[LinearMap.finrank_range_of_inj he_inj,hfinrank,Module.finrank_fin_fun]
 let eEquiv:(Fin 2->ℝ) ≃L[ℝ] Plane :=(LinearEquiv.ofBijective e ⟨he_inj,he_surj⟩).toContinuousLinearEquiv
 let U:Set (Fin 2->ℝ):={c | 0< c 0/\0< c 1/\c 0+c 1< 1}
 have hU_open:IsOpen U:=by
  refine IsOpen.inter (isOpen_lt continuous_const (continuous_apply 0))
   (IsOpen.inter (isOpen_lt continuous_const (continuous_apply 1))
    (isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const))
 let f:(Fin 2->ℝ)->Plane:=fun c=>p₀+eEquiv c
 have hf_open:IsOpenMap f :=(Homeomorph.addLeft p₀).isOpenMap.comp eEquiv.toHomeomorph.isOpenMap
 have hsubC:f '' U⊆C:=by
  rintro _ ⟨c,⟨hc0,hc1,hcsum⟩,rfl⟩
  have hmem:(1 - c 0 - c 1)•p₀+c 0•p₁+c 1•p₂∈C:=by
   have hp12:(c 0/(c 0+c 1))•p₁+(c 1/(c 0+c 1))•p₂∈C:=by
    apply hconv hp1 hp2 (by positivity) (by positivity)
    field_simp
   have htot:=hconv hp₀ hp12 (by linarith:0≤ 1 - c 0 - c 1) (by linarith:0≤ c 0+c 1) (by ring)
   convert htot using 1
   have hpos:c 0+c 1≠ 0:=by linarith
   rw[smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hpos,mul_div_cancel₀ _ hpos,add_assoc]
  convert hmem using 1
  change p₀+(c 0•v₁+c 1•v₂)=(1 - c 0 - c 1)•p₀+c 0•p₁+c 1•p₂;have hv1':v₁=p₁ - p₀:=hv1eq.symm;have hv2':v₂=p₂ - p₀:=hv2eq.symm;rw[hv1',hv2',smul_sub,smul_sub,sub_smul,sub_smul,one_smul];abel
 refine ⟨f (fun _ => (1/4:ℝ)),?_⟩
 exact interior_maximal hsubC (hf_open U hU_open) ⟨fun _ => (1/4:ℝ),by norm_num [U],rfl⟩
lemma qo {C:Set Plane} (hconv:Convex ℝ C)
 (hvol:0< volume C):(interior C).Nonempty:=by
 by_cases hspan:affineSpan ℝ C=⊤
 . exact w6 hconv hspan
 . exfalso
   have hzero:volume (affineSpan ℝ C:Set Plane)=0 :=Measure.addHaar_affineSubspace volume (affineSpan ℝ C) hspan;have hle:volume C≤ volume (affineSpan ℝ C:Set Plane) :=measure_mono (subset_affineSpan ℝ C);rw[hzero] at hle;exact (not_le_of_gt hvol) hle
lemma wg {C C':Set Plane} (hC':Convex ℝ C')
 (hclosed:IsClosed C') {x₀:Plane} {r ε:ℝ} (hball:closedBall x₀ r⊆C)
 (hε:0< ε) (hεr:ε< r)
 (hdist:∀ x∈C,∃ y∈C',dist x y< ε) :
 closedBall x₀ (r - ε)⊆C':=by
 intro w hw
 by_contra hw'
 obtain ⟨f,u,hfC',hfu⟩:=geometric_hahn_banach_closed_point hC' hclosed hw';let g:Plane:=(InnerProductSpace.toDual ℝ Plane).symm f
 have hfg:∀ z,f z=inner ℝ g z:=fun z=>by simp[g]
 have hg_ne:g≠ 0:=by
  intro hg0
  obtain ⟨y,hy,_⟩:=hdist x₀ (hball (mem_closedBall_self (by linarith)))
  have h1:=hfC' y hy;rw[hfg] at h1 hfu;rw[hg0,inner_zero_left] at h1 hfu;linarith
 let dir:Plane:=(‖g‖⁻¹)•g
 have hdir_norm:‖dir‖=1:=by
  simp[dir,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg_ne)]
 let x:Plane:=w+ε•dir
 have hxC:x∈C:=by
  apply hball
  rw[mem_closedBall,dist_eq_norm]
  have h1:x - x₀=(w - x₀)+ε•dir:=by simp[x];abel
  rw[h1]
  calc ‖(w - x₀)+ε•dir‖≤ ‖w - x₀‖+‖ε•dir‖:=norm_add_le _ _
    _ ≤ (r - ε)+ε:=by
      have hw1:‖w - x₀‖≤ r - ε:=by simpa[mem_closedBall,dist_eq_norm] using hw
      rw[norm_smul,Real.norm_of_nonneg hε.le,hdir_norm,mul_one];linarith
    _ = r:=by ring
 obtain ⟨y,hyC',hxy⟩:=hdist x hxC
 have hfx_sub:f (x - y)> ε*‖g‖:=by
  have h1:f y< f w:=(hfC' y hyC').trans hfu
  have h2:f x - f w=ε*‖g‖:=by
   rw[hfg,hfg,← inner_sub_right]
   have hxw:x - w=ε•dir:=by simp[x]
   rw[hxw,inner_smul_right,inner_smul_right,real_inner_self_eq_norm_sq]
   field_simp [norm_ne_zero_iff.mpr hg_ne]
  rw[map_sub];linarith
 have hcs:f (x - y)≤ ‖g‖*‖x - y‖:=by
  rw[hfg];exact real_inner_le_norm g (x - y)
 have hxy':‖x - y‖< ε:=by simpa[dist_eq_norm] using hxy
 have hmul:‖g‖*‖x - y‖< ‖g‖*ε:=mul_lt_mul_of_pos_left hxy' (norm_pos_iff.mpr hg_ne);linarith
lemma qz {C C':Set Plane} (hC:Convex ℝ C) {x₀:Plane} {r ε:ℝ}
 (hball:closedBall x₀ r⊆C) (hr:0< r) (hε:0< ε)
 (hdist:∀ y∈C',∃ x∈C,dist y x≤ ε) :
 C'⊆(fun z=>x₀+(1+ε/r)•(z - x₀)) '' C:=by
 intro y hy;obtain ⟨x,hxC,hxy⟩:=hdist y hy;let lam:ℝ:=1+ε/r;let a:ℝ:=r/(r+ε);let b:ℝ:=ε/(r+ε)
 have hab:a+b=1:=by dsimp[a,b];field_simp
 let u:Plane:=x₀+(r/ε)•(y - x)
 have huC:u∈C:=by
  apply hball
  rw[mem_closedBall,dist_eq_norm]
  have h1:u - x₀=(r/ε)•(y - x):=by simp[u]
  rw[h1,norm_smul,Real.norm_of_nonneg (by positivity)]
  have hxy':‖y - x‖≤ ε:=by simpa[dist_eq_norm] using hxy
  calc (r/ε)*‖y - x‖≤ (r/ε)*ε:=mul_le_mul_of_nonneg_left hxy' (by positivity)
    _ = r:=div_mul_cancel₀ r hε.ne'
 refine ⟨a•x+b•u,hC hxC huC (by positivity) (by positivity) hab,?_⟩
 have h1:(a•x+b•u) - x₀=a•(x - x₀)+b•(u - x₀):=by
  calc (a•x+b•u) - x₀=(a•x+b•u) - (a+b)•x₀:=by rw[hab,one_smul]
    _ = a•(x - x₀)+b•(u - x₀):=by rw[add_smul,smul_sub,smul_sub];abel
 have hlam_a:lam*a=1:=by dsimp[lam,a];field_simp
 have hlam_b:lam*b=ε/r:=by dsimp[lam,b];field_simp
 dsimp only
 rw[h1,smul_add,smul_smul,smul_smul];change x₀+((lam*a)•(x - x₀)+(lam*b)•(u - x₀))=y;rw[hlam_a,hlam_b,one_smul]
 have hu0:u - x₀=(r/ε)•(y - x):=by simp[u]
 rw[hu0,smul_smul,div_mul_div_cancel₀ hr.ne',div_self hε.ne',one_smul];abel
lemma q2 {C:Set Plane} (hcomp:IsCompact C) (hconv:Convex ℝ C)
 (hne:C.Nonempty) (u:Plane) :
 ∃ v∈C,∀ w∈C,inner ℝ (u - v) (w - v)≤ 0:=by
 obtain ⟨v,hvC,hvmin⟩:=exists_norm_eq_iInf_of_complete_convex hne hcomp.isComplete hconv u
 refine ⟨v,hvC,fun w hwC=>?_⟩
 have hle:∀ t∈Set.Icc (0:ℝ) 1,‖u - v‖ ^ 2≤ ‖u - ((1 - t)•v+t•w)‖ ^ 2:=by
  intro t ht
  have hmem:(1 - t)•v+t•w∈C:=hconv hvC hwC (by linarith [ht.2]) ht.1 (by ring)
  have h1:‖u - v‖≤ ‖u - ((1 - t)•v+t•w)‖:=by
   rw[hvmin]
   have hbdd:BddBelow (Set.range fun z:C=>‖u - (z:Plane)‖) :=⟨0,by rintro _ ⟨z,rfl⟩;exact norm_nonneg _⟩
   exact ciInf_le hbdd ⟨(1 - t)•v+t•w,hmem⟩
  exact sq_le_sq' (by linarith [norm_nonneg (u - v),norm_nonneg (u - ((1 - t)•v+t•w))]) h1
 by_contra! hpos
 let d:Plane:=w - v
 have hd_ne:d≠ 0:=by
  intro h0;dsimp only[d] at h0;rw[h0,inner_zero_right] at hpos;linarith
 have hd2:0< ‖d‖ ^ 2:=sq_pos_of_pos (norm_pos_iff.mpr hd_ne);let t:ℝ:=min 1 (inner ℝ (u - v) d/‖d‖ ^ 2);have ht0:0< t:=lt_min zero_lt_one (div_pos hpos hd2);have ht1:t≤ 1:=min_le_left _ _
 have hcalc:u - ((1 - t)•v+t•w)=(u - v) - t•d:=by
  simp only[d,sub_smul,one_smul,smul_sub];abel
 have hexp:‖(u - v) - t•d‖ ^ 2=‖u - v‖ ^ 2 - 2*t*inner ℝ (u - v) d+t ^ 2*‖d‖ ^ 2:=by
  rw[norm_sub_sq_real,inner_smul_right,norm_smul,Real.norm_of_nonneg ht0.le];ring
 have hspec:=hle t ⟨ht0.le,ht1⟩;rw[hcalc,hexp] at hspec
 have ht_le:t*‖d‖ ^ 2≤ inner ℝ (u - v) d:=by
  have:t≤ inner ℝ (u - v) d/‖d‖ ^ 2:=min_le_right _ _
  exact (le_div_iff₀ hd2).mp this
 nlinarith
noncomputable def we {C:Set Plane} (hcomp:IsCompact C) (hconv:Convex ℝ C)
 (hne:C.Nonempty) (u:Plane):Plane :=
 (q2 hcomp hconv hne u).choose
lemma zba {C:Set Plane} (hcomp:IsCompact C) (hconv:Convex ℝ C)
 (hne:C.Nonempty) (u:Plane):we hcomp hconv hne u∈C :=
 (q2 hcomp hconv hne u).choose_spec.1
lemma zad {C:Set Plane} (hcomp:IsCompact C) (hconv:Convex ℝ C)
 (hne:C.Nonempty) (u:Plane) {w:Plane} (hw:w∈C) :
 inner ℝ (u - we hcomp hconv hne u) (w - we hcomp hconv hne u)≤ 0 :=
 (q2 hcomp hconv hne u).choose_spec.2 w hw
lemma zbj {C:Set Plane} (hcomp:IsCompact C) (hconv:Convex ℝ C)
 (hne:C.Nonempty) {u v:Plane} (hv:v∈C)
 (hchar:∀ w∈C,inner ℝ (u - v) (w - v)≤ 0) :
 we hcomp hconv hne u=v:=by
 let p:=we hcomp hconv hne u;have hp:=zba hcomp hconv hne u;have h1:=zad hcomp hconv hne u hv;have h2:=hchar p hp
 have hsq:‖p - v‖ ^ 2≤ 0:=by
  have hneg:inner ℝ (u - p) (v - p)=-inner ℝ (u - p) (p - v):=by
   rw[← inner_neg_right];congr 1;abel
  have heq:inner ℝ (p - v) (p - v) =
   inner ℝ (u - v) (p - v)+inner ℝ (u - p) (v - p):=by
   rw[hneg,← sub_eq_add_neg,← inner_sub_left]
   congr 1;abel
  rw[real_inner_self_eq_norm_sq] at heq;linarith
 have hzero:‖p - v‖=0:=by nlinarith [norm_nonneg (p - v)]
 exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
lemma zcj {C:Set Plane} (hcomp:IsCompact C) (hconv:Convex ℝ C)
 (hne:C.Nonempty):LipschitzWith 1 (we hcomp hconv hne):=by
 refine LipschitzWith.of_dist_le_mul fun u₁ u₂=>?_
 simp only[NNReal.coe_one,one_mul,dist_eq_norm];let p₁:=we hcomp hconv hne u₁;let p₂:=we hcomp hconv hne u₂;have h1:=zad hcomp hconv hne u₁ (zba hcomp hconv hne u₂);have h2:=zad hcomp hconv hne u₂ (zba hcomp hconv hne u₁)
 have hdiff:‖p₁ - p₂‖ ^ 2≤ inner ℝ (u₁ - u₂) (p₁ - p₂):=by
  have hA:inner ℝ (u₁ - p₁) (p₂ - p₁)=-inner ℝ (u₁ - p₁) (p₁ - p₂):=by
   rw[← inner_neg_right];congr 1;abel
  have heq:inner ℝ (u₁ - u₂) (p₁ - p₂) - inner ℝ (p₁ - p₂) (p₁ - p₂) =
   -(inner ℝ (u₁ - p₁) (p₂ - p₁)+inner ℝ (u₂ - p₂) (p₁ - p₂)):=by
   rw[hA,neg_add,neg_neg,← sub_eq_add_neg,← inner_sub_left,← inner_sub_left]
   congr 1;abel
  rw[real_inner_self_eq_norm_sq] at heq;linarith
 have hcs:=real_inner_le_norm (u₁ - u₂) (p₁ - p₂)
 by_cases h0:‖p₁ - p₂‖=0
 . rw[h0];exact norm_nonneg _
 . have hpos:0< ‖p₁ - p₂‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
   nlinarith
lemma za2 {C:Set Plane} (hcomp:IsCompact C) (hconv:Convex ℝ C)
 {y:Plane} (hy:y∈frontier C) :
 ∃ u:Plane,‖u‖=1/\∀ x∈C,inner ℝ u (x - y)≤ 0:=by
 have hyC:y∈C:=by rw[hcomp.isClosed.frontier_eq] at hy;exact hy.1
 have hynot:y ∉ interior C:=by rw[hcomp.isClosed.frontier_eq] at hy;exact hy.2
 have hseq:∀ n:ℕ,∃ z:Plane,z ∉ C/\dist z y< (1:ℝ)/(n+1):=by
  intro n
  have hpos:(0:ℝ)< 1/((n:ℝ)+1):=by positivity
  by_contra! hall
  have hsub:ball y (1/((n:ℝ)+1))⊆C:=fun z hz=>by
   by_contra hnot
   exact (not_lt_of_ge (hall z hnot)) hz
  exact hynot (mem_interior.mpr ⟨ball y (1/((n:ℝ)+1)),hsub,isOpen_ball,mem_ball_self hpos⟩)
 choose z hzC hzdist using hseq
 have hunit:∀ n:ℕ,∃ u:Plane,‖u‖=1/\∀ x∈C,inner ℝ u (x - z n)≤ 0:=by
  intro n;obtain ⟨f,c,hfC,hfz⟩:=geometric_hahn_banach_closed_point hconv hcomp.isClosed (hzC n);let g:Plane:=(InnerProductSpace.toDual ℝ Plane).symm f
  have hfg:∀ w,f w=inner ℝ g w:=fun w=>by simp[g]
  have hg_ne:g≠ 0:=by
   intro hg0;have h1:=hfC y hyC;rw[hfg] at h1 hfz;rw[hg0,inner_zero_left] at h1 hfz;linarith
  refine ⟨‖g‖⁻¹•g,by simp[norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg_ne)],?_⟩
  intro x hx;rw[inner_smul_left,RCLike.conj_to_real,inner_sub_right];have h1:=(hfC x hx).trans hfz;rw[hfg,hfg] at h1
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
 choose u hu_norm hu_ineq using hunit;have hcompS:IsCompact (sphere (0:Plane) 1):=isCompact_sphere 0 1
 have hu_mem:∀ n,u n∈sphere (0:Plane) 1:=fun n=>by
  simpa[mem_sphere_zero_iff_norm] using hu_norm n
 obtain ⟨u₀,hu₀S,φ,hφ_mono,hφ_lim⟩:=hcompS.tendsto_subseq hu_mem
 refine ⟨u₀,by simpa[mem_sphere_zero_iff_norm] using hu₀S,fun x hx=>?_⟩
 have hz_lim:Tendsto (fun n=>z (φ n)) atTop (𝓝 y):=by
  rw[Metric.tendsto_atTop];intro ε hε;obtain ⟨N,hN⟩:=exists_nat_one_div_lt hε
  refine ⟨N,fun n hn=>?_⟩
  have h1:N≤ φ n:=hn.trans (hφ_mono.id_le n)
  have h2:(1:ℝ)/((φ n:ℝ)+1)≤ 1/((N:ℝ)+1) :=one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h1 1)
  exact (hzdist (φ n)).trans_le (h2.trans hN.le)
 have hlim:Tendsto (fun n=>inner ℝ (u (φ n)) (x - z (φ n))) atTop (𝓝 (inner ℝ u₀ (x - y))) :=hφ_lim.inner (tendsto_const_nhds.sub hz_lim)
 exact le_of_tendsto hlim (Eventually.of_forall fun n=>hu_ineq (φ n) x hx)
lemma zaf {C₁ C₂:Set Plane} (hcomp₁:IsCompact C₁)
 (hconv₁:Convex ℝ C₁) (hne₁:C₁.Nonempty) (hcomp₂:IsCompact C₂) (hsub:C₁⊆C₂) :
 frontier C₁⊆we hcomp₁ hconv₁ hne₁ '' frontier C₂:=by
 intro y hy
 have hyC₁:y∈C₁:=by rw[hcomp₁.isClosed.frontier_eq] at hy;exact hy.1
 obtain ⟨u,hu_norm,hu_ineq⟩:=za2 hcomp₁ hconv₁ hy
 let S:Set ℝ:={t:ℝ | 0≤ t/\y+t•u∈C₂}
 have hS_ne:S.Nonempty:=⟨0,le_rfl,by simpa using hsub hyC₁⟩
 have hS_bdd:BddAbove S:=by
  obtain ⟨R,hR⟩:=hcomp₂.isBounded.subset_closedBall y
  refine ⟨R,fun t ht=>?_⟩
  have h1:=hR ht.2;rw[mem_closedBall,dist_eq_norm] at h1
  have h2:y+t•u - y=t•u:=by abel
  rw[h2,norm_smul,Real.norm_of_nonneg ht.1,hu_norm,mul_one] at h1;exact h1
 let t₀:=sSup S
 have ht₀_nonneg:0≤ t₀:=le_csSup hS_bdd ⟨le_rfl,by simpa using hsub hyC₁⟩
 have hS_closed:IsClosed S :=isClosed_Ici.inter (hcomp₂.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const)));have ht₀_mem:t₀∈S:=hS_closed.csSup_mem hS_ne hS_bdd;let z:Plane:=y+t₀•u
 have hz_front:z∈frontier C₂:=by
  rw[hcomp₂.isClosed.frontier_eq]
  refine ⟨ht₀_mem.2,?_⟩
  intro hzint;obtain ⟨δ,hδ,hball⟩:=isOpen_iff.mp isOpen_interior z hzint
  have hmem:t₀+δ/2∈S:=by
   refine ⟨by linarith,hball.trans interior_subset ?_⟩
   rw[mem_ball,dist_eq_norm]
   have heq:y+(t₀+δ/2)•u - z=(δ/2)•u:=by
    dsimp only[z];rw[add_smul];abel
   rw[heq,norm_smul,Real.norm_of_nonneg (by linarith),hu_norm,mul_one]
   linarith
  have hle:=le_csSup hS_bdd hmem;linarith
 refine ⟨z,hz_front,?_⟩
 apply zbj hcomp₁ hconv₁ hne₁ hyC₁
 intro w hw
 have h1:z - y=t₀•u:=by simp[z]
 rw[h1,inner_smul_left,RCLike.conj_to_real];exact mul_nonpos_of_nonneg_of_nonpos ht₀_nonneg (hu_ineq w hw)
lemma zap {C₁ C₂:Set Plane} (hcomp₁:IsCompact C₁) (hconv₁:Convex ℝ C₁)
 (hne₁:C₁.Nonempty) (hcomp₂:IsCompact C₂) (hsub:C₁⊆C₂) :
 perimeter C₁≤ perimeter C₂:=by
 unfold perimeter
 calc μH[1] (frontier C₁)
     ≤ μH[1] (we hcomp₁ hconv₁ hne₁ '' frontier C₂) :=
       measure_mono (zaf hcomp₁ hconv₁ hne₁ hcomp₂ hsub)
   _ ≤ ((1:NNReal):ENNReal) ^ (1:ℝ)*μH[1] (frontier C₂) :=
       (zcj hcomp₁ hconv₁ hne₁).hausdorffMeasure_image_le (by norm_num) _
   _ = μH[1] (frontier C₂):=by simp
lemma za8 (x₀:Plane) {R:ℝ} (hR:0< R) :
 perimeter (closedBall x₀ R)< ⊤:=by
 unfold perimeter
 have hfront:frontier (closedBall x₀ R)⊆sphere x₀ R:=frontier_closedBall_subset_sphere
 let γ:ℝ->Plane:=fun θ=>x₀+R•WithLp.toLp 2 ![Real.cos θ,Real.sin θ]
 have hsurj:sphere x₀ R⊆γ '' Set.Icc 0 (2*Real.pi):=by
  intro p hp;rw[mem_sphere,dist_eq_norm] at hp;let v:=p - x₀;have hv:‖v‖=R:=hp;let z:ℂ:=⟨v 0,v 1⟩
  have hz:‖z‖=R:=by
   have hsq:‖v‖ ^ 2=(v 0) ^ 2+(v 1) ^ 2:=by
    rw[EuclideanSpace.norm_sq_eq];simp[Fin.sum_univ_two]
   have hzsq:‖z‖ ^ 2=(v 0) ^ 2+(v 1) ^ 2:=by
    rw[Complex.sq_norm,Complex.normSq_apply];simp[z,sq]
   nlinarith [norm_nonneg z,norm_nonneg v]
  let θ:=if 0≤ z.arg then z.arg else z.arg+2*Real.pi
  have hθ_mem:θ∈Set.Icc 0 (2*Real.pi):=by
   have h1:=Complex.neg_pi_lt_arg z;have h2:=Complex.arg_le_pi z
   dsimp[θ];split_ifs <;> constructor <;> linarith [Real.pi_pos]
  refine ⟨θ,hθ_mem,?_⟩
  have hcos:Real.cos θ=v 0/R:=by
   have hc:=Complex.cos_arg (show z≠ 0 by intro h0;rw[h0,norm_zero] at hz;linarith)
   rw[hz] at hc;dsimp[θ];split_ifs
   . simpa[z] using hc
   . rw[Real.cos_add_two_pi];simpa[z] using hc
  have hsin:Real.sin θ=v 1/R:=by
   have hs:=Complex.sin_arg z;rw[hz] at hs;dsimp[θ];split_ifs
   . simpa[z] using hs
   . rw[Real.sin_add_two_pi];simpa[z] using hs
  ext i
  fin_cases i
  . change x₀ 0+R*Real.cos θ=p 0
    rw[hcos,mul_div_cancel₀ _ hR.ne'];simp[v]
  . change x₀ 1+R*Real.sin θ=p 1
    rw[hsin,mul_div_cancel₀ _ hR.ne'];simp[v]
 have hlip:LipschitzWith ⟨R,hR.le⟩ γ:=by
  refine LipschitzWith.of_dist_le_mul fun a b=>?_
  simp only[dist_eq_norm]
  have hdiff:γ a - γ b=R•WithLp.toLp 2 ![Real.cos a - Real.cos b,Real.sin a - Real.sin b]:=by
   ext i;fin_cases i
   . change (x₀ 0+R*Real.cos a) - (x₀ 0+R*Real.cos b)=R*(Real.cos a - Real.cos b);ring
   . change (x₀ 1+R*Real.sin a) - (x₀ 1+R*Real.sin b)=R*(Real.sin a - Real.sin b);ring
  rw[hdiff,norm_smul,Real.norm_of_nonneg hR.le];change R*‖WithLp.toLp 2 ![Real.cos a - Real.cos b,Real.sin a - Real.sin b]‖≤ R*‖a - b‖
  refine mul_le_mul_of_nonneg_left ?_ hR.le
  have hsq:‖WithLp.toLp 2 ![Real.cos a - Real.cos b,Real.sin a - Real.sin b]‖ ^ 2≤ (a - b) ^ 2:=by
   rw[EuclideanSpace.norm_sq_eq,Fin.sum_univ_two];simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Real.norm_eq_abs,sq_abs]
   have h1:(Real.cos a - Real.cos b) ^ 2+(Real.sin a - Real.sin b) ^ 2 =
    4*(Real.sin ((a - b)/2)) ^ 2:=by
    have hc:Real.cos a - Real.cos b=-2*Real.sin ((a+b)/2)*Real.sin ((a - b)/2) :=Real.cos_sub_cos a b;have hs:Real.sin a - Real.sin b=2*Real.sin ((a - b)/2)*Real.cos ((a+b)/2) :=Real.sin_sub_sin a b;rw[hc,hs];have hpy:=Real.sin_sq_add_cos_sq ((a+b)/2);nlinarith
   rw[h1];have hsin:=Real.abs_sin_le_abs (x:=(a - b)/2)
   have hsq2:(Real.sin ((a - b)/2)) ^ 2≤ ((a - b)/2) ^ 2:=by
    rw[← sq_abs (Real.sin _),← sq_abs ((a - b)/2)];exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
   linarith
  have hab:‖a - b‖=|a - b|:=Real.norm_eq_abs _;rw[hab];nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos a - Real.cos b,Real.sin a - Real.sin b]),abs_nonneg (a - b),sq_abs (a - b)]
 calc μH[1] (frontier (closedBall x₀ R))
     ≤ μH[1] (γ '' Set.Icc 0 (2*Real.pi)):=measure_mono (hfront.trans hsurj)
   _ ≤ _ := hlip.hausdorffMeasure_image_le (by norm_num:(0:ℝ)≤ 1) (Set.Icc 0 (2*Real.pi))
   _ < ⊤:=by
       rw[ENNReal.rpow_one]
       have hIcc_lt:μH[1] (Set.Icc (0:ℝ) (2*Real.pi))< ⊤:=by
         let e:ℝ->(Fin 1->ℝ):=fun x _ => x
         have he:Isometry e:=isometry_iff_dist_eq.mpr fun a b=>by
           simp[e,dist_pi_def]
         have h1:=he.hausdorffMeasure_image (d:=(1:ℝ)) (Or.inl (by norm_num))
           (Set.Icc 0 (2*Real.pi))
         rw[← h1]
         have h2:(μH[(1:ℝ)]:Measure (Fin 1->ℝ))=volume:=by
           simpa using MeasureTheory.hausdorffMeasure_pi_real (ι:=Fin 1)
         rw[h2];exact (isCompact_Icc.image he.continuous).measure_lt_top
       exact ENNReal.mul_lt_top ENNReal.coe_lt_top hIcc_lt
lemma w5 {C:Set Plane} (hcomp:IsCompact C) (hconv:Convex ℝ C)
 (hne:C.Nonempty):perimeter C< ⊤:=by
 obtain ⟨R,hR⟩:=hcomp.isBounded.subset_closedBall (0:Plane);let R':=max R 1;have hsub:C⊆closedBall 0 R':=hR.trans (closedBall_subset_closedBall (le_max_left R 1))
 exact (zap hcomp hconv hne (isCompact_closedBall 0 R') hsub).trans_lt
  (za8 0 (by positivity))
lemma za5 (C:Set Plane) (x₀:Plane) {c:ℝ} (hc:0< c) :
 perimeter ((fun z=>x₀+c•(z - x₀)) '' C)=ENNReal.ofReal c*perimeter C:=by
 let f:Plane->Plane:=fun z=>x₀+c•(z - x₀)
 let g:Plane->Plane:=fun z=>x₀+c⁻¹•(z - x₀)
 have hfg:∀ z,f (g z)=z:=fun z=>by
  simp[f,g,smul_smul,mul_inv_cancel₀ hc.ne']
 have hgf:∀ z,g (f z)=z:=fun z=>by
  simp[f,g,smul_smul,inv_mul_cancel₀ hc.ne']
 let hhomeo:Homeomorph Plane Plane :=
  { toFun:=f,invFun:=g,left_inv:=hgf,right_inv:=hfg,continuous_toFun:=by fun_prop,continuous_invFun:=by fun_prop }
 have hfront:frontier (f '' C)=f '' frontier C:=(hhomeo.image_frontier C).symm;let cNN:NNReal:=⟨c,hc.le⟩;let cinvNN:NNReal:=⟨c⁻¹,inv_nonneg.mpr hc.le⟩
 have hlip_f:LipschitzWith cNN f:=by
  refine LipschitzWith.of_dist_le_mul fun a b=>?_
  simp only[f,cNN,dist_eq_norm]
  have:(x₀+c•(a - x₀)) - (x₀+c•(b - x₀))=c•(a - b):=by
   rw[smul_sub,smul_sub,smul_sub];abel
  rw[this,norm_smul,Real.norm_of_nonneg hc.le];exact le_rfl
 have hlip_g:LipschitzWith cinvNN g:=by
  refine LipschitzWith.of_dist_le_mul fun a b=>?_
  simp only[g,cinvNN,dist_eq_norm]
  have:(x₀+c⁻¹•(a - x₀)) - (x₀+c⁻¹•(b - x₀))=c⁻¹•(a - b):=by
   rw[smul_sub,smul_sub,smul_sub];abel
  rw[this,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hc.le)];exact le_rfl
 unfold perimeter
 rw[hfront]
 apply le_antisymm
 . have h1:=hlip_f.hausdorffMeasure_image_le (by norm_num:(0:ℝ)≤ 1) (frontier C)
   rw[ENNReal.rpow_one] at h1
   have hcast:(cNN:ENNReal)=ENNReal.ofReal c:=by
    rw[ENNReal.ofReal];congr 1;ext;exact (Real.coe_toNNReal c hc.le).symm
   rwa[hcast] at h1
 . have h2:=hlip_g.hausdorffMeasure_image_le (by norm_num:(0:ℝ)≤ 1) (f '' frontier C)
   rw[ENNReal.rpow_one] at h2
   have himg:g '' (f '' frontier C)=frontier C:=by
    ext z;simp[hgf]
   rw[himg] at h2
   have hcastg:(cinvNN:ENNReal)=ENNReal.ofReal c⁻¹:=by
    rw[ENNReal.ofReal];congr 1;ext;exact (Real.coe_toNNReal c⁻¹ (inv_nonneg.mpr hc.le)).symm
   rw[hcastg] at h2
   have hmul:ENNReal.ofReal c*μH[1] (frontier C) ≤
    ENNReal.ofReal c*(ENNReal.ofReal c⁻¹*μH[1] (f '' frontier C)):=by
    gcongr
   calc ENNReal.ofReal c*μH[1] (frontier C)
       ≤ ENNReal.ofReal c*(ENNReal.ofReal c⁻¹*μH[1] (f '' frontier C)):=hmul
     _ = (ENNReal.ofReal c*ENNReal.ofReal c⁻¹)*μH[1] (f '' frontier C):=by rw[mul_assoc]
     _ = μH[1] (f '' frontier C):=by
           rw[← ENNReal.ofReal_mul hc.le,mul_inv_cancel₀ hc.ne',ENNReal.ofReal_one,one_mul]
structure ConvBody (K:Set Plane) (A:ℝ) where
 set:Set Plane
 subset:set⊆K
 isCompact:IsCompact set
 convex:Convex ℝ set
 vol_ge:ENNReal.ofReal A≤ volume set
namespace ConvBody
variable {K:Set Plane} {A:ℝ}
lemma ext {C₁ C₂:ConvBody K A} (h:C₁.set=C₂.set):C₁=C₂:=by
 cases C₁;cases C₂;simp_all
lemma nonempty (hA:0< A) (C:ConvBody K A):C.set.Nonempty:=by
 by_contra h
 rw[Set.not_nonempty_iff_eq_empty] at h
 have h0:volume C.set=0:=by rw[h,measure_empty]
 have hge:=C.vol_ge;rw[h0] at hge;exact not_le_of_gt (ENNReal.ofReal_pos.mpr hA) hge
lemma interior_nonempty (hA:0< A) (C:ConvBody K A):(interior C.set).Nonempty :=qo C.convex ((ENNReal.ofReal_pos.mpr hA).trans_le C.vol_ge)
lemma hausdorffEDist_ne_top (hK:IsCompact K) (hA:0< A) (C₁ C₂:ConvBody K A) :
 hausdorffEDist C₁.set C₂.set≠ ⊤:=by
 obtain ⟨R,hR⟩:=hK.isBounded.subset_closedBall (0:Plane);have htop:ENNReal.ofReal (2*max R 0)< ⊤:=ENNReal.ofReal_lt_top
 refine ne_of_lt (lt_of_le_of_lt ?_ htop)
 rw[hausdorffEDist_def]
 refine max_le (iSup₂_le fun x hx=>?_) (iSup₂_le fun y hy=>?_)
 . obtain ⟨y,hy⟩:=C₂.nonempty hA
   calc infEDist x C₂.set≤ edist x y:=infEDist_le_edist_of_mem hy
     _ = ENNReal.ofReal (dist x y):=edist_dist x y
     _ ≤ ENNReal.ofReal (2*max R 0):=ENNReal.ofReal_le_ofReal (by
         have hx1:=hR (C₁.subset hx);have hy1:=hR (C₂.subset hy);rw[mem_closedBall] at hx1 hy1
         calc dist x y≤ dist x 0+dist 0 y:=dist_triangle x 0 y
           _ = dist x 0+dist y 0:=by rw[dist_comm 0 y]
           _ ≤ R+R:=add_le_add hx1 hy1
           _ ≤ 2*max R 0:=by linarith [le_max_left R 0])
 . obtain ⟨x,hx⟩:=C₁.nonempty hA
   calc infEDist y C₁.set≤ edist y x:=infEDist_le_edist_of_mem hx
     _ = ENNReal.ofReal (dist y x):=edist_dist y x
     _ ≤ ENNReal.ofReal (2*max R 0):=ENNReal.ofReal_le_ofReal (by
         have hx1:=hR (C₁.subset hx);have hy1:=hR (C₂.subset hy);rw[mem_closedBall] at hx1 hy1
         calc dist y x≤ dist y 0+dist 0 x:=dist_triangle y 0 x
           _ = dist y 0+dist x 0:=by rw[dist_comm 0 x]
           _ ≤ R+R:=add_le_add hy1 hx1
           _ ≤ 2*max R 0:=by linarith [le_max_left R 0])
noncomputable abbrev metricSpace (hK:IsCompact K) (hA:0< A):MetricSpace (ConvBody K A) where
 dist C₁ C₂:=hausdorffDist C₁.set C₂.set
 dist_self C:=hausdorffDist_self_zero
 dist_comm C₁ C₂:=hausdorffDist_comm
 dist_triangle C₁ C₂ C₃:=hausdorffDist_triangle (hausdorffEDist_ne_top hK hA C₁ C₂)
 eq_of_dist_eq_zero {C₁ C₂} h:=by
  have hcl:=(hausdorffDist_zero_iff_closure_eq_closure (hausdorffEDist_ne_top hK hA C₁ C₂)).mp h;rw[C₁.isCompact.isClosed.closure_eq,C₂.isCompact.isClosed.closure_eq] at hcl;exact ext hcl
lemma exists_mem_dist_le_of_hausdorffDist_le {C₁ C₂:Set Plane} (hcomp₂:IsCompact C₂)
 (hne₂:C₂.Nonempty) (hne_top:hausdorffEDist C₁ C₂≠ ⊤) {r:ℝ}
 (hr:hausdorffDist C₁ C₂≤ r) :
 ∀ x∈C₁,∃ y∈C₂,dist x y≤ r:=by
 intro x hx;obtain ⟨y,hy,hymin⟩:=hcomp₂.exists_infDist_eq_dist hne₂ x
 refine ⟨y,hy,?_⟩
 rw[← hymin];exact (infDist_le_hausdorffDist_of_mem hx hne_top).trans hr
lemma continuous_perimeterReal (hK:IsCompact K) (hA:0< A) :
 let _ := metricSpace hK hA
 Continuous (fun C:ConvBody K A=>(perimeter C.set).toReal):=by
 let _ := metricSpace hK hA;rw[Metric.continuous_iff];intro C ε hε;obtain ⟨x₀,r,hr,hball⟩:=qs (C.interior_nonempty hA);have hP_lt:perimeter C.set< ⊤:=w5 C.isCompact C.convex (C.nonempty hA);let P:=(perimeter C.set).toReal;have hP_nonneg:0≤ P:=ENNReal.toReal_nonneg;let δ:=min (r/4) (ε*r/(4*(P+1)))
 have hδ:0< δ:=lt_min (by positivity) (by positivity)
 refine ⟨δ,hδ,fun C' hdist=>?_⟩
 change hausdorffDist C'.set C.set< δ at hdist;have hne_top:=hausdorffEDist_ne_top hK hA C' C;have hC'_to_C:∀ y∈C'.set,∃ x∈C.set,dist y x≤ δ :=exists_mem_dist_le_of_hausdorffDist_le C.isCompact (C.nonempty hA) hne_top hdist.le
 have hC_to_C':∀ x∈C.set,∃ y∈C'.set,dist x y< δ:=by
  intro x hx;obtain ⟨y,hy,hymin⟩:=C'.isCompact.exists_infDist_eq_dist (C'.nonempty hA) x
  refine ⟨y,hy,?_⟩
  rw[← hymin]
  have h1:=infDist_le_hausdorffDist_of_mem hx (by rwa[hausdorffEDist_comm])
  rw[hausdorffDist_comm] at h1;exact h1.trans_lt hdist
 have hsub_up:=qz C.convex hball hr hδ hC'_to_C
 have hperim_up:perimeter C'.set≤ ENNReal.ofReal (1+δ/r)*perimeter C.set:=by
  calc perimeter C'.set
      ≤ perimeter ((fun z=>x₀+(1+δ/r)•(z - x₀)) '' C.set) :=
        zap C'.isCompact C'.convex (C'.nonempty hA)
          (C.isCompact.image (by fun_prop)) hsub_up
    _ = ENNReal.ofReal (1+δ/r)*perimeter C.set :=
        za5 C.set x₀ (by positivity)
 have hδ_lt_r:δ< r:=(min_le_left _ _).trans_lt (by linarith)
 have hball':closedBall x₀ (r - δ)⊆C'.set :=wg C'.convex C'.isCompact.isClosed hball hδ hδ_lt_r hC_to_C'
 have hsub_lo:=qz C'.convex hball' (by linarith) hδ
  (fun x hx=>let ⟨y,hy,hxy⟩:=hC_to_C' x hx;⟨y,hy,hxy.le⟩)
 have hperim_lo:perimeter C.set≤ ENNReal.ofReal (1+δ/(r - δ))*perimeter C'.set:=by
  calc perimeter C.set
      ≤ perimeter ((fun z=>x₀+(1+δ/(r - δ))•(z - x₀)) '' C'.set) :=
        zap C.isCompact C.convex (C.nonempty hA)
          (C'.isCompact.image (by fun_prop)) hsub_lo
    _ = ENNReal.ofReal (1+δ/(r - δ))*perimeter C'.set :=
        za5 C'.set x₀ (by positivity)
 have hP'_lt:perimeter C'.set< ⊤:=w5 C'.isCompact C'.convex (C'.nonempty hA);let P':=(perimeter C'.set).toReal
 have hup_real:P'≤ (1+δ/r)*P:=by
  have h1:=ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP_lt.ne) hperim_up
  rw[ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at h1
  exact h1
 have hlo_real:P≤ (1+δ/(r - δ))*P':=by
  have h1:=ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP'_lt.ne) hperim_lo
  rw[ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at h1
  exact h1
 have hδ1:δ≤ r/4:=min_le_left _ _;have hδ2:δ≤ ε*r/(4*(P+1)):=min_le_right _ _
 have hP'diff1:P' - P≤ (δ/r)*P:=by linarith
 have hP'diff2:P - P'≤ (δ/(r - δ))*P':=by linarith
 have hP'le:P'≤ 2*P:=by
  have:δ/r≤ 1:=by rw[div_le_one hr];linarith
  nlinarith
 have hbound1:(δ/r)*P< ε:=by
  have h1:δ*P≤ ε*r/4:=by
   have h2:δ*(4*(P+1))≤ ε*r:=(le_div_iff₀ (by positivity)).mp hδ2
   nlinarith
  have:(δ/r)*P≤ ε/4:=by
   rw[div_mul_eq_mul_div,div_le_div_iff₀ hr (by norm_num:(0:ℝ)< 4)]
   linarith
  linarith
 have hbound2:(δ/(r - δ))*P'< ε:=by
  have hdenom:3*r/4≤ r - δ:=by linarith
  have h1:δ/(r - δ)≤ δ/(3*r/4):=div_le_div_of_nonneg_left hδ.le (by positivity) hdenom
  have h2:δ*(4*(P+1))≤ ε*r:=(le_div_iff₀ (by positivity)).mp hδ2
  have h3:(δ/(3*r/4))*(2*P)≤ (2/3)*ε:=by
   have h3a:δ*(8*P)≤ 2*ε*r:=by nlinarith
   rw[div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
   linarith
  have h4:(δ/(r - δ))*P'≤ (δ/(3*r/4))*(2*P) :=mul_le_mul h1 hP'le ENNReal.toReal_nonneg (by positivity)
  linarith
 rw[Real.dist_eq,abs_lt]
 constructor <;> linarith
lemma zcn (hK:IsCompact K) (hA:0< A) :
 let _ := metricSpace hK hA
 TotallyBounded (Set.univ:Set (ConvBody K A)):=by
 let _ := metricSpace hK hA;rw[Metric.totallyBounded_iff];intro ε hε
 obtain ⟨F,hF_fin,hF_cover⟩:=Metric.totallyBounded_iff.mp hK.totallyBounded (ε/3) (by linarith)
 classical
 let Fset:Finset Plane:=hF_fin.toFinset
 let tag (C:ConvBody K A):Finset Plane :=Fset.filter fun p=>∃ x∈C.set,dist x p< ε/3
 have htag_dist:∀ C:ConvBody K A,∀ x∈C.set,∃ p∈tag C,dist x p< ε/3:=by
  intro C x hx;have hmem:x∈⋃ p∈F,ball p (ε/3):=hF_cover (C.subset hx);simp only[mem_iUnion,mem_ball,exists_prop] at hmem;obtain ⟨p,hpF,hxp⟩:=hmem;exact ⟨p,mem_filter.mpr ⟨hF_fin.mem_toFinset.mpr hpF,x,hx,hxp⟩,hxp⟩
 have hsame_tag:∀ C₁ C₂:ConvBody K A,tag C₁=tag C₂->dist C₁ C₂< ε:=by
  intro C₁ C₂ heq;change hausdorffDist C₁.set C₂.set< ε
  have hle:hausdorffDist C₁.set C₂.set≤ (2/3)*ε:=by
   refine hausdorffDist_le_of_mem_dist (by linarith) ?_ ?_
   . intro x hx
     obtain ⟨p,hp,hxp⟩:=htag_dist C₁ x hx;rw[heq] at hp;obtain ⟨_,y,hy,hyp⟩:=mem_filter.mp hp
     exact ⟨y,hy,(dist_triangle_right x y p).trans (by linarith)⟩
   . intro y hy
     obtain ⟨p,hp,hyp⟩:=htag_dist C₂ y hy;rw[← heq] at hp;obtain ⟨_,x,hx,hxp⟩:=mem_filter.mp hp
     exact ⟨x,hx,(dist_triangle_right y x p).trans (by linarith)⟩
  linarith
 let usedTags:Set (Finset Plane):=Set.range tag
 have hused_fin:usedTags.Finite :=
  (Finset.finite_toSet Fset.powerset).subset fun S hS=>by
   obtain ⟨C,rfl⟩:=hS;exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
 have:Finite usedTags:=hused_fin.to_subtype
 choose rep hrep using fun S:usedTags=>S.2
 refine ⟨Set.range rep,Set.finite_range rep,fun C _ => ?_⟩
 simp only[mem_iUnion,mem_range,mem_ball,exists_prop]
 refine ⟨rep ⟨tag C,⟨C,rfl⟩⟩,⟨⟨tag C,⟨C,rfl⟩⟩,rfl⟩,?_⟩
 exact hsame_tag C (rep ⟨tag C,⟨C,rfl⟩⟩) (hrep ⟨tag C,⟨C,rfl⟩⟩).symm
lemma zdk (hK:IsCompact K) (hA:0< A) :
 let _ := metricSpace hK hA
 CompleteSpace (ConvBody K A):=by
 let _ := metricSpace hK hA
 refine Metric.complete_of_cauchySeq_tendsto fun C hCau=>?_
 let L:Set Plane:=⋂ m:ℕ,closure (⋃ n≥ m,(C n).set)
 have hL_closed:IsClosed L:=isClosed_iInter fun _ => isClosed_closure
 have hL_sub:L⊆K:=by
  intro x hx;have h0:x∈closure (⋃ n≥ 0,(C n).set):=mem_iInter.mp hx 0
  have hsub:(⋃ n≥ 0,(C n).set)⊆K:=iUnion₂_subset fun n _ => (C n).subset
  exact hK.isClosed.closure_subset_iff.mpr hsub h0
 have hL_comp:IsCompact L:=hK.of_isClosed_subset hL_closed hL_sub
 have hclose_to_L:∀ ε> 0,∃ N:ℕ,∀ m≥ N,∀ x∈(C m).set,∃ y∈L,dist x y≤ ε:=by
  intro ε hε
  have hexN:∀ k:ℕ,∃ N:ℕ,∀ a≥ N,∀ b≥ N,hausdorffDist (C a).set (C b).set< ε/(2:ℝ) ^ (k+2):=by
   intro k
   exact Metric.cauchySeq_iff.mp hCau (ε/(2:ℝ) ^ (k+2)) (by positivity)
  choose Nseq hNseq using hexN
  refine ⟨Nseq 0,fun m hm x hx=>?_⟩
  let idx:ℕ->ℕ:=Nat.rec m fun k prev=>max (prev+1) (Nseq (k+1))
  have hidx_mono:StrictMono idx:=strictMono_nat_of_lt_succ fun k=>by
   change idx k< max (idx k+1) (Nseq (k+1));exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hidx_ge:∀ k:ℕ,Nseq k≤ idx k:=by
   intro k;cases k with
   | zero=>exact hm
   | succ k=>exact le_max_right _ _
  have hstep:∀ k:ℕ,∀ p∈(C (idx k)).set,
   ∃ q∈(C (idx (k+1))).set,dist p q≤ ε/(2:ℝ) ^ (k+2):=by
   intro k p hp;have h1:idx k≥ Nseq k:=hidx_ge k;have h2:idx (k+1)≥ Nseq k:=(hidx_ge k).trans (hidx_mono.monotone (Nat.le_succ k));have hhd:=(hNseq k (idx k) h1 (idx (k+1)) h2).le
   exact exists_mem_dist_le_of_hausdorffDist_le (C (idx (k+1))).isCompact
    ((C (idx (k+1))).nonempty hA) (hausdorffEDist_ne_top hK hA _ _) hhd p hp
  let build:(k:ℕ)->{p:Plane // p∈(C (idx k)).set} :=
   Nat.rec ⟨x,hx⟩ fun k prev =>
    ⟨(hstep k prev.1 prev.2).choose,(hstep k prev.1 prev.2).choose_spec.1⟩
  have hbuild_dist:∀ k:ℕ,dist (build k).1 (build (k+1)).1≤ ε/(2:ℝ) ^ (k+2):=fun k =>
   (hstep k (build k).1 (build k).2).choose_spec.2
  have hbuild_cau:CauchySeq (fun k=>(build k).1) :=
   cauchySeq_of_le_geometric (1/2) (ε/4) (by norm_num) fun k=>by
    have h1:=hbuild_dist k
    have h2:ε/(2:ℝ) ^ (k+2)=(ε/4)*(1/2:ℝ) ^ k:=by
     rw[pow_add,one_div_pow];ring
    rwa[h2] at h1
  obtain ⟨y,hy_lim⟩:=cauchySeq_tendsto_of_complete hbuild_cau
  have hyL:y∈L:=by
   rw[mem_iInter];intro M
   apply mem_closure_of_tendsto hy_lim
   filter_upwards [eventually_ge_atTop M] with k hk
   exact mem_biUnion (hk.trans (hidx_mono.id_le k)) (build k).2
  refine ⟨y,hyL,?_⟩
  have hdist_le:∀ k:ℕ,dist x (build k).1≤ ε*(1/2 - (1/2:ℝ) ^ (k+1)):=by
   intro k;induction k with
   | zero=>simp[build]
   | succ k ih =>
    calc dist x (build (k+1)).1
        ≤ dist x (build k).1+dist (build k).1 (build (k+1)).1:=dist_triangle _ _ _
      _ ≤ ε*(1/2 - (1/2:ℝ) ^ (k+1))+ε/(2:ℝ) ^ (k+2) :=
          add_le_add ih (hbuild_dist k)
      _ = ε*(1/2 - (1/2:ℝ) ^ (k+2)):=by
          rw[one_div_pow,one_div_pow,pow_succ (2:ℝ) (k+1)]
          field_simp
          ring
  have hlim_dist:Tendsto (fun k=>dist x (build k).1) atTop (𝓝 (dist x y)) :=tendsto_const_nhds.dist hy_lim
  refine le_of_tendsto hlim_dist (Eventually.of_forall fun k=>?_)
  have h1:=hdist_le k
  have hpos:(0:ℝ)≤ (1/2:ℝ) ^ (k+1):=by positivity
  nlinarith
 have hL_to_C:∀ ε> 0,∃ N:ℕ,∀ m≥ N,∀ y∈L,∃ x∈(C m).set,dist y x≤ ε:=by
  intro ε hε
  obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp hCau (ε/2) (by linarith)
  refine ⟨N,fun m hm y hy=>?_⟩
  have hycl:y∈closure (⋃ n≥ N,(C n).set):=mem_iInter.mp hy N
  obtain ⟨z,hzU,hzy⟩:=Metric.mem_closure_iff.mp hycl (ε/2) (by linarith)
  obtain ⟨n,hnN,hzn⟩:=mem_iUnion₂.mp hzU;have hhd:=(hN n hnN m hm).le
  obtain ⟨x,hxm,hzx⟩:=exists_mem_dist_le_of_hausdorffDist_le (C m).isCompact
   ((C m).nonempty hA) (hausdorffEDist_ne_top hK hA (C n) (C m)) hhd z hzn
  exact ⟨x,hxm,(dist_triangle y z x).trans (by linarith)⟩
 have hL_ne:L.Nonempty:=by
  obtain ⟨N,hN⟩:=hclose_to_L 1 zero_lt_one;obtain ⟨x,hx⟩:=(C N).nonempty hA;obtain ⟨y,hyL,_⟩:=hN N le_rfl x hx;exact ⟨y,hyL⟩
 have hL_conv:Convex ℝ L:=by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab;rw[mem_iInter];intro m;rw[Metric.mem_closure_iff];intro ε hε
  obtain ⟨N,hN⟩:=hL_to_C (ε/2) (by linarith)
  let k:=max m N;obtain ⟨x₁,hx₁,hd₁⟩:=hN k (le_max_right m N) y₁ hy₁;obtain ⟨x₂,hx₂,hd₂⟩:=hN k (le_max_right m N) y₂ hy₂
  refine ⟨a•x₁+b•x₂,mem_biUnion (le_max_left m N) ((C k).convex hx₁ hx₂ ha hb hab),?_⟩
  rw[dist_eq_norm]
  have hdiff:(a•y₁+b•y₂) - (a•x₁+b•x₂)=a•(y₁ - x₁)+b•(y₂ - x₂):=by
   rw[smul_sub,smul_sub];abel
  rw[hdiff]
  calc ‖a•(y₁ - x₁)+b•(y₂ - x₂)‖
      ≤ ‖a•(y₁ - x₁)‖+‖b•(y₂ - x₂)‖:=norm_add_le _ _
    _ = a*‖y₁ - x₁‖+b*‖y₂ - x₂‖:=by
        rw[norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
    _ ≤ a*(ε/2)+b*(ε/2):=by
        rw[dist_eq_norm] at hd₁ hd₂;exact add_le_add (mul_le_mul_of_nonneg_left hd₁ ha) (mul_le_mul_of_nonneg_left hd₂ hb)
    _ = ε/2:=by rw[← add_mul,hab,one_mul]
    _ < ε:=by linarith
 have hL_vol:ENNReal.ofReal A≤ volume L:=by
  let thicken (k:ℕ):Set Plane:={x:Plane | infDist x L≤ (1:ℝ)/(k+1)}
  have hthick_closed:∀ k,IsClosed (thicken k):=fun k =>
   isClosed_le (continuous_infDist_pt L) continuous_const
  have hthick_meas:∀ k,NullMeasurableSet (thicken k) volume:=fun k =>
   (hthick_closed k).measurableSet.nullMeasurableSet
  have hthick_anti:Antitone thicken:=by
   intro i j hij x hx
   have h1:(1:ℝ)/((j:ℝ)+1)≤ 1/((i:ℝ)+1) :=one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
   exact hx.trans h1
  have hthick_fin:volume (thicken 0)≠ ⊤:=by
   obtain ⟨R,hR⟩:=hL_comp.isBounded.subset_closedBall (0:Plane)
   have hsub:thicken 0⊆closedBall 0 (R+2):=by
    intro x hx;obtain ⟨y,hyL,hymin⟩:=hL_comp.exists_infDist_eq_dist hL_ne x
    have hx1:dist x y≤ 1:=by simpa[thicken,hymin] using hx
    have hy1:dist y 0≤ R:=by simpa[mem_closedBall] using hR hyL
    rw[mem_closedBall]
    exact (dist_triangle x y 0).trans (by linarith)
   exact ne_of_lt ((measure_mono hsub).trans_lt measure_closedBall_lt_top)
  have hinter:(⋂ k:ℕ,thicken k)=L:=by
   ext x;simp only[mem_iInter,thicken,mem_ofPred_eq]
   constructor
   . intro hx
     have h0:infDist x L=0:=by
      apply le_antisymm _ infDist_nonneg
      by_contra! hpos
      obtain ⟨k,hk⟩:=exists_nat_one_div_lt hpos;linarith [hx k]
     exact (hL_closed.mem_iff_infDist_zero hL_ne).mpr h0
   . intro hx k
     rw[infDist_zero_of_mem hx];positivity
  have htend:=tendsto_measure_iInter_atTop hthick_meas hthick_anti ⟨0,hthick_fin⟩;rw[hinter] at htend
  refine ge_of_tendsto htend (Eventually.of_forall fun k=>?_)
  obtain ⟨N,hN⟩:=hclose_to_L ((1:ℝ)/(k+1)) (by positivity)
  have hsub:(C N).set⊆thicken k:=by
   intro x hx;obtain ⟨y,hyL,hxy⟩:=hN N le_rfl x hx;exact (infDist_le_dist_of_mem hyL).trans hxy
  exact (C N).vol_ge.trans (measure_mono hsub)
 let Lbody:ConvBody K A:=⟨L,hL_sub,hL_comp,hL_conv,hL_vol⟩
 refine ⟨Lbody,?_⟩
 rw[Metric.tendsto_atTop];intro ε hε
 obtain ⟨N₁,hN₁⟩:=hclose_to_L (ε/2) (by linarith)
 obtain ⟨N₂,hN₂⟩:=hL_to_C (ε/2) (by linarith)
 refine ⟨max N₁ N₂,fun n hn=>?_⟩
 change hausdorffDist (C n).set L< ε
 have hle:hausdorffDist (C n).set L≤ ε/2 :=
  hausdorffDist_le_of_mem_dist (by linarith)
   (hN₁ n ((le_max_left N₁ N₂).trans hn))
   (hN₂ n ((le_max_right N₁ N₂).trans hn))
 linarith
lemma compactSpace (hK:IsCompact K) (hA:0< A) :
 let _ := metricSpace hK hA
 CompactSpace (ConvBody K A):=by
 let _ := metricSpace hK hA;let _ := zdk hK hA
 exact ⟨isCompact_iff_totallyBounded_isComplete.mpr
  ⟨zcn hK hA,isClosed_univ.isComplete⟩⟩
lemma zcq {C₁ C₂:Set Plane} (h₁:Convex ℝ C₁) (h₂:Convex ℝ C₂)
 (hne₁:C₁.Nonempty) (hne₂:C₂.Nonempty) :
 convexHull ℝ (C₁∪C₂) =
  (fun p:(Plane × Plane) × ℝ=>(1 - p.2)•p.1.1+p.2•p.1.2) ''
   ((C₁ ×ˢ C₂) ×ˢ Set.Icc (0:ℝ) 1):=by
 let S:=(fun p:(Plane × Plane) × ℝ=>(1 - p.2)•p.1.1+p.2•p.1.2) ''
  ((C₁ ×ˢ C₂) ×ˢ Set.Icc (0:ℝ) 1)
 apply le_antisymm
 . apply convexHull_min
   . intro x hx
     rcases hx with hx₁ | hx₂
     . obtain ⟨y,hy⟩:=hne₂
       exact ⟨((x,y),0),⟨⟨hx₁,hy⟩,by norm_num⟩,by simp⟩
     . obtain ⟨y,hy⟩:=hne₁
       exact ⟨((y,x),1),⟨⟨hy,hx₂⟩,by norm_num⟩,by simp⟩
   . rintro _ ⟨⟨⟨x₁,y₁⟩,t₁⟩,⟨⟨hx₁,hy₁⟩,ht₁⟩,rfl⟩
      _ ⟨⟨⟨x₂,y₂⟩,t₂⟩,⟨⟨hx₂,hy₂⟩,ht₂⟩,rfl⟩ a b ha hb hab
     let t:=a*t₁+b*t₂
     have ht0:0≤ t:=by nlinarith [ht₁.1,ht₂.1]
     have ht1:t≤ 1:=by nlinarith [ht₁.2,ht₂.2]
     by_cases h0:t=0
     . have hat1:a*t₁=0:=by nlinarith [ht₁.1,ht₂.1]
       have hbt2:b*t₂=0:=by nlinarith [ht₁.1,ht₂.1]
       have hcomb:a•((1 - t₁)•x₁+t₁•y₁)+b•((1 - t₂)•x₂+t₂•y₂) =
        a•x₁+b•x₂:=by
        rw[smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
         mul_sub,mul_sub,mul_one,mul_one,hat1,hbt2,sub_zero,sub_zero,zero_smul,
         zero_smul,add_zero,add_zero]
       rw[hcomb];obtain ⟨y,hy⟩:=hne₂
       exact ⟨((a•x₁+b•x₂,y),0),⟨⟨h₁ hx₁ hx₂ ha hb hab,hy⟩,by norm_num⟩,by simp⟩
     . by_cases h1:t=1
       . have ha1:a*(1 - t₁)=0:=by nlinarith [ht₁.2,ht₂.2]
         have hb1:b*(1 - t₂)=0:=by nlinarith [ht₁.2,ht₂.2]
         have hcomb:a•((1 - t₁)•x₁+t₁•y₁)+b•((1 - t₂)•x₂+t₂•y₂) =
          a•y₁+b•y₂:=by
          rw[smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,ha1,hb1,zero_smul,zero_smul,zero_add,zero_add]
          have hat1:a*t₁=a:=by linarith
          have hbt2:b*t₂=b:=by linarith
          rw[hat1,hbt2]
         rw[hcomb];obtain ⟨x,hx⟩:=hne₁
         exact ⟨((x,a•y₁+b•y₂),1),⟨⟨hx,h₂ hy₁ hy₂ ha hb hab⟩,by norm_num⟩,by simp⟩
       . have ht_pos:0< t:=lt_of_le_of_ne ht0 (Ne.symm h0)
         have h1t_pos:0< 1 - t:=by linarith [lt_of_le_of_ne ht1 h1]
         have ht1_sub:0≤ 1 - t₁:=by linarith [ht₁.2]
         have ht2_sub:0≤ 1 - t₂:=by linarith [ht₂.2]
         have ht1_nn:0≤ t₁:=ht₁.1;have ht2_nn:0≤ t₂:=ht₂.1;let x:=(a*(1 - t₁)/(1 - t))•x₁+(b*(1 - t₂)/(1 - t))•x₂;let y:=(a*t₁/t)•y₁+(b*t₂/t)•y₂
         have hx_mem:x∈C₁:=h₁ hx₁ hx₂ (by positivity) (by positivity) (by
          field_simp [h1t_pos.ne'];dsimp[t];linarith)
         have hy_mem:y∈C₂:=h₂ hy₁ hy₂ (by positivity) (by positivity) (by
          field_simp [ht_pos.ne'];rfl)
         refine ⟨((x,y),t),⟨⟨hx_mem,hy_mem⟩,⟨ht0,ht1⟩⟩,?_⟩
         simp only[x,y,smul_add,smul_smul,mul_div_cancel₀ _ h1t_pos.ne',mul_div_cancel₀ _ ht_pos.ne'];abel
 . rintro _ ⟨⟨⟨x,y⟩,t⟩,⟨⟨hx,hy⟩,ht⟩,rfl⟩
   exact convex_convexHull ℝ (C₁∪C₂)
    (subset_convexHull ℝ _ (Or.inl hx)) (subset_convexHull ℝ _ (Or.inr hy))
    (by linarith [ht.2]) ht.1 (by ring)
lemma ball_pathConnected (hK:IsCompact K) (hKconv:Convex ℝ K) (hA:0< A)
 (C₀:ConvBody K A) {δ:ℝ} (_hδ:0< δ) :
 let _ := metricSpace hK hA
 ∀ C₁∈ball C₀ δ,∀ C₂∈ball C₀ δ,
  ∃ γ:ℝ->ConvBody K A,ContinuousOn γ (Set.Icc 0 1)/\γ 0=C₁/\γ 1=C₂ ∧
   ∀ t∈Set.Icc (0:ℝ) 1,γ t∈ball C₀ δ:=by
 intro _ C₁ hC₁ C₂ hC₂;change hausdorffDist C₁.set C₀.set< δ at hC₁;change hausdorffDist C₂.set C₀.set< δ at hC₂;let r:=max (hausdorffDist C₁.set C₀.set) (hausdorffDist C₂.set C₀.set);have hr_lt:r< δ:=max_lt hC₁ hC₂;have hr_nonneg:0≤ r:=le_trans hausdorffDist_nonneg (le_max_left _ _);let Mset:Set Plane:=convexHull ℝ (C₁.set∪C₂.set);have hM_eq:=zcq C₁.convex C₂.convex (C₁.nonempty hA) (C₂.nonempty hA)
 have hM_comp:IsCompact Mset:=by
  rw[show Mset=_ from hM_eq]
  exact ((C₁.isCompact.prod C₂.isCompact).prod isCompact_Icc).image (by fun_prop)
 have hM_sub:Mset⊆K:=convexHull_min (union_subset C₁.subset C₂.subset) hKconv;have hC1_sub_M:C₁.set⊆Mset:=subset_union_left.trans (subset_convexHull ℝ _);have hC2_sub_M:C₂.set⊆Mset:=subset_union_right.trans (subset_convexHull ℝ _);have hM_vol:ENNReal.ofReal A≤ volume Mset:=C₁.vol_ge.trans (measure_mono hC1_sub_M);let M:ConvBody K A:=⟨Mset,hM_sub,hM_comp,convex_convexHull ℝ _,hM_vol⟩
 have hseg:∀ C:ConvBody K A,C.set⊆Mset->hausdorffDist C.set C₀.set≤ r->
  ∃ γ:ℝ->ConvBody K A,ContinuousOn γ (Set.Icc 0 1)/\γ 0=C/\γ 1=M ∧
   ∀ t∈Set.Icc (0:ℝ) 1,hausdorffDist (γ t).set C₀.set≤ r:=by
  intro C hCM hCr
  let mix (t:ℝ):Set Plane :=(fun p:Plane × Plane=>(1 - t)•p.1+t•p.2) '' (C.set ×ˢ Mset)
  have hmix_sub_M:∀ t∈Set.Icc (0:ℝ) 1,mix t⊆Mset:=by
   rintro t ht _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
   exact M.convex (hCM hx) hy (by linarith [ht.2]) ht.1 (by ring)
  have hC_sub_mix:∀ t∈Set.Icc (0:ℝ) 1,C.set⊆mix t:=by
   intro t ht x hx
   refine ⟨(x,x),⟨hx,hCM hx⟩,?_⟩
   dsimp only
   rw[← add_smul,sub_add_cancel,one_smul]
  have hmix_conv:∀ t∈Set.Icc (0:ℝ) 1,Convex ℝ (mix t):=by
   rintro t ht _ ⟨⟨x₁,y₁⟩,⟨hx₁,hy₁⟩,rfl⟩ _ ⟨⟨x₂,y₂⟩,⟨hx₂,hy₂⟩,rfl⟩ a b ha hb hab
   refine ⟨(a•x₁+b•x₂,a•y₁+b•y₂),⟨C.convex hx₁ hx₂ ha hb hab,M.convex hy₁ hy₂ ha hb hab⟩,?_⟩
   simp only[smul_add,smul_smul];rw[mul_comm (1 - t) a,mul_comm (1 - t) b,mul_comm t a,mul_comm t b];abel
  have hmix_comp:∀ t∈Set.Icc (0:ℝ) 1,IsCompact (mix t):=fun t _ =>
   (C.isCompact.prod hM_comp).image (by fun_prop)
  have hM_to_C0:∀ y∈Mset,∃ z∈C₀.set,dist y z≤ r:=by
   let T:Set Plane:={y:Plane | ∃ z∈C₀.set,dist y z≤ r}
   have hT_conv:Convex ℝ T:=by
    rintro y₁ ⟨z₁,hz₁,h₁⟩ y₂ ⟨z₂,hz₂,h₂⟩ a b ha hb hab
    refine ⟨a•z₁+b•z₂,C₀.convex hz₁ hz₂ ha hb hab,?_⟩
    rw[dist_eq_norm] at h₁ h₂ ⊢
    have hdiff:(a•y₁+b•y₂) - (a•z₁+b•z₂)=a•(y₁ - z₁)+b•(y₂ - z₂):=by
     rw[smul_sub,smul_sub];abel
    rw[hdiff]
    calc ‖a•(y₁ - z₁)+b•(y₂ - z₂)‖
        ≤ ‖a•(y₁ - z₁)‖+‖b•(y₂ - z₂)‖:=norm_add_le _ _
      _ = a*‖y₁ - z₁‖+b*‖y₂ - z₂‖:=by
          rw[norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
      _ ≤ a*r+b*r:=add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
      _ = r:=by rw[← add_mul,hab,one_mul]
   have hsubT:C₁.set∪C₂.set⊆T:=union_subset
    (exists_mem_dist_le_of_hausdorffDist_le C₀.isCompact (C₀.nonempty hA)
     (hausdorffEDist_ne_top hK hA C₁ C₀) (le_max_left _ _))
    (exists_mem_dist_le_of_hausdorffDist_le C₀.isCompact (C₀.nonempty hA)
     (hausdorffEDist_ne_top hK hA C₂ C₀) (le_max_right _ _))
   exact convexHull_min hsubT hT_conv
  let mkBody (t:ℝ):ConvBody K A :=
   if ht:t∈Set.Icc (0:ℝ) 1 then
    ⟨mix t,(hmix_sub_M t ht).trans hM_sub,hmix_comp t ht,hmix_conv t ht,C.vol_ge.trans (measure_mono (hC_sub_mix t ht))⟩
   else C
  obtain ⟨R,hR⟩:=hK.isBounded.subset_closedBall (0:Plane)
  have hlip:∀ s∈Set.Icc (0:ℝ) 1,∀ t∈Set.Icc (0:ℝ) 1,
   dist (mkBody s) (mkBody t)≤ (2*max R 0)*|s - t|:=by
   intro s hs t ht;change hausdorffDist (mkBody s).set (mkBody t).set≤ (2*max R 0)*|s - t|;simp only[mkBody,dif_pos hs,dif_pos ht]
   refine hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
   . rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
     refine ⟨(1 - t)•x+t•y,⟨(x,y),⟨hx,hy⟩,rfl⟩,?_⟩
     rw[dist_eq_norm]
     have hdiff:((1 - s)•x+s•y) - ((1 - t)•x+t•y)=(s - t)•(y - x):=by module
     rw[hdiff,norm_smul,Real.norm_eq_abs,mul_comm]
     gcongr
     have hx1:=hR (C.subset hx);have hy1:=hR (hM_sub hy);rw[mem_closedBall,dist_zero_right] at hx1 hy1
     calc ‖y - x‖≤ ‖y‖+‖x‖:=norm_sub_le y x
       _ ≤ R+R:=add_le_add hy1 hx1
       _ ≤ 2*max R 0:=by linarith [le_max_left R 0]
   . rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
     refine ⟨(1 - s)•x+s•y,⟨(x,y),⟨hx,hy⟩,rfl⟩,?_⟩
     rw[dist_eq_norm]
     have hdiff:((1 - t)•x+t•y) - ((1 - s)•x+s•y)=(t - s)•(y - x):=by module
     rw[hdiff,norm_smul,Real.norm_eq_abs,abs_sub_comm,mul_comm]
     gcongr
     have hx1:=hR (C.subset hx);have hy1:=hR (hM_sub hy);rw[mem_closedBall,dist_zero_right] at hx1 hy1
     calc ‖y - x‖≤ ‖y‖+‖x‖:=norm_sub_le y x
       _ ≤ R+R:=add_le_add hy1 hx1
       _ ≤ 2*max R 0:=by linarith [le_max_left R 0]
  refine ⟨mkBody,?_,?_,?_,?_⟩
  . rw[Metric.continuousOn_iff]
    intro t ht ε hε
    refine ⟨ε/(2*max R 0+1),by positivity,fun s hs hst=>?_⟩
    have h1:=hlip s hs t ht;rw[Real.dist_eq] at hst
    have h2:(2*max R 0)*|s - t|≤ (2*max R 0)*(ε/(2*max R 0+1)) :=mul_le_mul_of_nonneg_left hst.le (by positivity)
    have h3:(2*max R 0)*(ε/(2*max R 0+1))< ε:=by
     rw[mul_div_assoc',div_lt_iff₀ (by positivity)]
     nlinarith [le_max_right R 0]
    exact h1.trans_lt (h2.trans_lt h3)
  . apply ext
    simp only[mkBody,dif_pos (show (0:ℝ)∈Set.Icc 0 1 by norm_num),mix]
    ext z;simp only[mem_image,mem_prod,sub_zero,one_smul,zero_smul,add_zero]
    constructor
    . rintro ⟨⟨x,_⟩,⟨hx,_⟩,rfl⟩;exact hx
    . intro hz;exact ⟨(z,z),⟨hz,hCM hz⟩,rfl⟩
  . apply ext
    simp only[mkBody,dif_pos (show (1:ℝ)∈Set.Icc 0 1 by norm_num),mix]
    ext z;simp only[mem_image,mem_prod,sub_self,zero_smul,one_smul,zero_add]
    constructor
    . rintro ⟨⟨_,y⟩,⟨_,hy⟩,rfl⟩;exact hy
    . intro hz
      obtain ⟨x,hx⟩:=C.nonempty hA;exact ⟨(x,z),⟨hx,hz⟩,rfl⟩
  . intro t ht
    simp only[mkBody,dif_pos ht]
    refine hausdorffDist_le_of_mem_dist hr_nonneg ?_ ?_
    . intro y hy
      exact hM_to_C0 y (hmix_sub_M t ht hy)
    . intro z hz
      have hC0_to_C:∃ x∈C.set,dist z x≤ r:=by
       have hne_top:=hausdorffEDist_ne_top hK hA C₀ C
       have hcomm:hausdorffDist C₀.set C.set≤ r:=by rwa[hausdorffDist_comm]
       exact exists_mem_dist_le_of_hausdorffDist_le C.isCompact (C.nonempty hA) hne_top hcomm z hz
      obtain ⟨x,hx,hzx⟩:=hC0_to_C;exact ⟨x,hC_sub_mix t ht hx,hzx⟩
 obtain ⟨γ₁,hγ₁_cont,hγ₁_0,hγ₁_1,hγ₁_ball⟩:=hseg C₁ hC1_sub_M (le_max_left _ _);obtain ⟨γ₂,hγ₂_cont,hγ₂_0,hγ₂_1,hγ₂_ball⟩:=hseg C₂ hC2_sub_M (le_max_right _ _)
 let γ:ℝ->ConvBody K A:=fun t=>if t≤ (1/2:ℝ) then γ₁ (2*t) else γ₂ (2 - 2*t)
 refine ⟨γ,?_,?_,?_,?_⟩
 ·
  have hleft:ContinuousOn γ (Set.Icc 0 (1/2)):=by
   have heq:EqOn γ (fun t=>γ₁ (2*t)) (Set.Icc 0 (1/2)):=fun t ht=>if_pos ht.2
   exact (hγ₁_cont.comp (continuous_const_mul (2:ℝ)).continuousOn
    (fun t ht=>⟨by linarith [ht.1],by linarith [ht.2]⟩)).congr heq
  have hright:ContinuousOn γ (Set.Icc (1/2) 1):=by
   have heq:EqOn γ (fun t=>γ₂ (2 - 2*t)) (Set.Icc (1/2) 1):=by
    intro t ht;dsimp[γ]
    split_ifs with h
    . have ht_eq:t=1/2:=le_antisymm h ht.1
      subst ht_eq;norm_num [hγ₁_1,hγ₂_1]
    . rfl
   have hcont2:Continuous (fun t:ℝ=>(2:ℝ) - 2*t):=by fun_prop
   exact (hγ₂_cont.comp hcont2.continuousOn
    (fun t ht=>⟨by linarith [ht.2],by linarith [ht.1]⟩)).congr heq
  have hunion:Set.Icc (0:ℝ) 1=Set.Icc 0 (1/2)∪Set.Icc (1/2) 1:=by
   ext t;simp only[mem_Icc,mem_union];constructor <;> intro h
   . by_cases ht:t≤ 1/2
     . exact Or.inl ⟨h.1,ht⟩
     . exact Or.inr ⟨by linarith,h.2⟩
   . rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> constructor <;> linarith
  rw[hunion];intro t ht
  rcases ht with ht1 | ht2
  . by_cases hlt:t< 1/2
    . exact (hleft t ht1).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
       ⟨Iio (1/2),isOpen_Iio,hlt,fun s hs =>
        ⟨hs.2.elim (fun h=>h.1) (fun h=>by linarith [hs.1,h.1]),hs.1.le⟩⟩)
    . have hteq:t=1/2:=le_antisymm ht1.2 (le_of_not_gt hlt)
      subst hteq
      exact continuousWithinAt_union.mpr ⟨hleft _ ht1,hright _ ⟨le_rfl,by norm_num⟩⟩
  . by_cases hgt:1/2< t
    . exact (hright t ht2).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
       ⟨Ioi (1/2),isOpen_Ioi,hgt,fun s hs =>
        ⟨hs.1.le,hs.2.elim (fun h=>by linarith [hs.1,h.2]) (fun h=>h.2)⟩⟩)
    . have hteq:t=1/2:=le_antisymm (le_of_not_gt hgt) ht2.1
      subst hteq
      exact continuousWithinAt_union.mpr ⟨hleft _ ⟨by norm_num,le_rfl⟩,hright _ ht2⟩
 . simp[γ,hγ₁_0]
 . dsimp only[γ];rw[if_neg (by norm_num)];norm_num [hγ₂_0]
 . intro t ht
   change hausdorffDist (γ t).set C₀.set< δ;dsimp[γ]
   split_ifs with h
   . exact (hγ₁_ball (2*t) ⟨by linarith [ht.1],by linarith⟩).trans_lt hr_lt
   . exact (hγ₂_ball (2 - 2*t) ⟨by linarith [ht.2],by linarith⟩).trans_lt hr_lt
end ConvBody
end P1
namespace P2
open MeasureTheory Set Metric Filter Topology Finset
open OMA.S_opg_textbf_convex_fair_partitions_of_convex_polygons
lemma za4 {v:Plane} (hv:v≠ 0) (c:ℝ) :
 volume {z:Plane | inner ℝ z v=c}=0:=by
 let f:Plane →ₗ[ℝ] ℝ:=innerSL ℝ v |>.toLinearMap
 have hne_top:(AffineSubspace.mk' ((c/‖v‖ ^ 2)•v) (LinearMap.ker f):AffineSubspace ℝ Plane)≠ ⊤:=by
  intro htop
  have hdir:(LinearMap.ker f)=⊤:=by
   have:=congrArg AffineSubspace.direction htop
   simpa using this
  have hv_mem:v∈LinearMap.ker f:=hdir ▸ trivial;rw[LinearMap.mem_ker] at hv_mem
  have h1:inner ℝ v v=0:=by simpa[f] using hv_mem
  rw[real_inner_self_eq_norm_sq] at h1;exact hv (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))
 have hsub:{z:Plane | inner ℝ z v=c} ⊆
  (AffineSubspace.mk' ((c/‖v‖ ^ 2)•v) (LinearMap.ker f):Set Plane):=by
  intro z hz;change z∈AffineSubspace.mk' ((c/‖v‖ ^ 2)•v) (LinearMap.ker f);rw[AffineSubspace.mem_mk',vsub_eq_sub,LinearMap.mem_ker];change inner ℝ v (z - (c/‖v‖ ^ 2)•v)=0;rw[inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,real_inner_comm];have hvn:‖v‖ ^ 2≠ 0:=pow_ne_zero 2 (norm_ne_zero_iff.mpr hv);rw[div_mul_cancel₀ c hvn];exact sub_eq_zero.mpr hz
 exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume _ hne_top)
lemma wy {A B:Set Plane} (h0:volume (A∩B)=0)
 (hB:MeasurableSet B):volume (A∪B)=volume A+volume B:=by
 have h1:=measure_union_add_inter (μ:=volume) A hB;rw[h0,add_zero] at h1;exact h1
lemma wz {ι:Type*} [DecidableEq ι] (s:Finset ι)
 (g:ι->Set Plane) (h0:∀ i∈s,volume (g i)=0) :
 volume (⋃ i∈s,g i)=0:=by
 induction s using Finset.induction_on with
 | empty=>simp
 | insert a s ha ih =>
  rw[Finset.set_biUnion_insert]
  exact measure_union_null (h0 a (Finset.mem_insert_self a s))
   (ih fun i hi=>h0 i (Finset.mem_insert_of_mem hi))
lemma qr {ι:Type*} [DecidableEq ι] (s:Finset ι)
 (f:ι->Set Plane)
 (hdisj:∀ i∈s,∀ j∈s,i≠ j->volume (f i∩f j)=0)
 (hmeas:∀ i∈s,MeasurableSet (f i)) :
 volume (⋃ i∈s,f i)=∑ i∈s,volume (f i):=by
 induction s using Finset.induction_on with
 | empty=>simp
 | insert a s ha ih =>
  rw[Finset.set_biUnion_insert,Finset.sum_insert ha]
  have hzero:volume (f a∩⋃ i∈s,f i)=0:=by
   rw[Set.inter_iUnion₂]
   exact wz s (fun i=>f a∩f i) fun i hi =>
    hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h=>ha (h ▸ hi))
  have hmeasU:MeasurableSet (⋃ i∈s,f i) :=Finset.measurableSet_biUnion s fun i hi=>hmeas i (Finset.mem_insert_of_mem hi)
  rw[wy hzero hmeasU,
   ih (fun i hi j hj=>hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
    (fun i hi=>hmeas i (Finset.mem_insert_of_mem hi))]
lemma qh {p:ℕ} [NeZero p] {C:Set Plane} (hC:IsCompact C)
 (x:Fin p->Plane) (w:Fin p->ℝ) :
 IntegrableOn (fun z:Plane =>
  Finset.univ.sup' univ_nonempty fun i:Fin p=>w i - ‖z - x i‖ ^ 2) C volume:=by
 have hcont:Continuous (fun z:Plane =>
  Finset.univ.sup' univ_nonempty fun i:Fin p=>w i - ‖z - x i‖ ^ 2):=by
  have heq:(fun z:Plane =>
   Finset.univ.sup' univ_nonempty fun i:Fin p=>w i - ‖z - x i‖ ^ 2) =
   Finset.univ.sup' univ_nonempty (fun (i:Fin p) (z:Plane)=>w i - ‖z - x i‖ ^ 2):=by
   funext z;rw[Finset.sup'_apply]
  rw[heq]
  exact Continuous.finset_sup' univ_nonempty fun i _ => by fun_prop
 exact hcont.continuousOn.integrableOn_compact hC
def zb {p:ℕ} (C:Set Plane) (x:Fin p->Plane) (w:Fin p->ℝ) (i:Fin p):Set Plane :=
 {z∈C | ∀ j:Fin p,‖z - x i‖ ^ 2 - w i≤ ‖z - x j‖ ^ 2 - w j}
lemma ql {p:ℕ} (C:Set Plane) (x:Fin p->Plane) (w:Fin p->ℝ) (i:Fin p) :
 zb C x w i⊆C:=fun _ hz=>hz.1
lemma w7 {p:ℕ} (C:Set Plane) (x:Fin p->Plane) (w:Fin p->ℝ)
 (i:Fin p) (z:Plane) :
 z∈zb C x w i ↔
  z∈C/\∀ j:Fin p,2*inner ℝ z (x j - x i)≤ (w i - w j)+(‖x j‖ ^ 2 - ‖x i‖ ^ 2):=by
 simp only[zb,mem_ofPred_eq]
 refine and_congr_right fun _ => forall_congr' fun j=>?_
 have h1:‖z - x i‖ ^ 2=‖z‖ ^ 2 - 2*inner ℝ z (x i)+‖x i‖ ^ 2:=norm_sub_sq_real z (x i);have h2:‖z - x j‖ ^ 2=‖z‖ ^ 2 - 2*inner ℝ z (x j)+‖x j‖ ^ 2:=norm_sub_sq_real z (x j);rw[h1,h2,inner_sub_right]
 constructor <;> intro h <;> linarith
lemma qf {p:ℕ} {C:Set Plane} (hC:IsClosed C) (x:Fin p->Plane)
 (w:Fin p->ℝ) (i:Fin p):IsClosed (zb C x w i):=by
 have heq:zb C x w i =
  C∩⋂ j:Fin p,{z:Plane | ‖z - x i‖ ^ 2 - w i≤ ‖z - x j‖ ^ 2 - w j}:=by
  ext z;simp[zb]
 rw[heq]
 exact hC.inter (isClosed_iInter fun j =>
  isClosed_le (by fun_prop) (by fun_prop))
lemma zau {p:ℕ} {C:Set Plane} (hC:IsCompact C) (x:Fin p->Plane)
 (w:Fin p->ℝ) (i:Fin p):IsCompact (zb C x w i) :=
 hC.of_isClosed_subset (qf hC.isClosed x w i) (ql C x w i)
lemma qy {p:ℕ} {C:Set Plane} (hC:Convex ℝ C) (x:Fin p->Plane)
 (w:Fin p->ℝ) (i:Fin p):Convex ℝ (zb C x w i):=by
 intro z₁ hz₁ z₂ hz₂ a b ha hb hab;rw[w7] at hz₁ hz₂ ⊢
 refine ⟨hC hz₁.1 hz₂.1 ha hb hab,fun j=>?_⟩
 rw[inner_add_left,inner_smul_left,inner_smul_left,RCLike.conj_to_real,RCLike.conj_to_real];have h1:=hz₁.2 j;have h2:=hz₂.2 j;have hmul:=add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb);rw[← add_mul,hab,one_mul] at hmul;linarith
lemma zah {p:ℕ} [NeZero p] (C:Set Plane) (x:Fin p->Plane) (w:Fin p->ℝ) :
 (⋃ i:Fin p,zb C x w i)=C:=by
 ext z;simp only[mem_iUnion,zb,mem_ofPred_eq]
 constructor
 . rintro ⟨_,hz,_⟩;exact hz
 . intro hz
   obtain ⟨i,_,hi⟩:=Finset.exists_min_image Finset.univ (fun j:Fin p=>‖z - x j‖ ^ 2 - w j)
    univ_nonempty
   exact ⟨i,hz,fun j=>hi j (Finset.mem_univ j)⟩
lemma qg {p:ℕ} (C:Set Plane) {x:Fin p->Plane}
 (hx:Function.Injective x) (w:Fin p->ℝ) {i j:Fin p} (hij:i≠ j) :
 volume (zb C x w i∩zb C x w j)=0:=by
 have hv:x j - x i≠ 0:=sub_ne_zero.mpr fun h=>hij (hx h.symm)
 have hsub:zb C x w i∩zb C x w j ⊆
  {z:Plane | inner ℝ z (x j - x i)=((w i - w j)+(‖x j‖ ^ 2 - ‖x i‖ ^ 2))/2}:=by
  intro z ⟨hzi,hzj⟩;rw[w7] at hzi hzj;have h1:=hzi.2 j;have h2:=hzj.2 i
  have hneg:inner ℝ z (x i - x j)=-inner ℝ z (x j - x i):=by
   rw[← inner_neg_right];congr 1;abel
  rw[hneg] at h2;change inner ℝ z (x j - x i)=_;linarith
 exact measure_mono_null hsub (za4 hv _)
lemma za1 {p:ℕ} (C:Set Plane) {x:Fin p->Plane}
 (hx:Function.Injective x) (w:Fin p->ℝ) {i j:Fin p} (hij:i≠ j) :
 Disjoint (interior (zb C x w i)) (interior (zb C x w j)):=by
 rw[Set.disjoint_left];intro z hzi hzj;have hopen:IsOpen (interior (zb C x w i)∩interior (zb C x w j)) :=isOpen_interior.inter isOpen_interior;have hpos:0< volume (interior (zb C x w i)∩interior (zb C x w j)) :=hopen.measure_pos volume ⟨z,hzi,hzj⟩
 have hle:volume (interior (zb C x w i)∩interior (zb C x w j)) ≤
  volume (zb C x w i∩zb C x w j) :=
  measure_mono (inter_subset_inter interior_subset interior_subset)
 rw[qg C hx w hij] at hle;exact not_le_of_gt hpos hle
lemma zar {p:ℕ} [NeZero p] {C:Set Plane} (hC:IsCompact C)
 {x:Fin p->Plane} (hx:Function.Injective x) (w:Fin p->ℝ) :
 ∑ i:Fin p,volume (zb C x w i)=volume C:=by
 have h1:=qr Finset.univ (zb C x w)
  (fun i _ j _ hij=>qg C hx w hij)
  (fun i _ => (qf hC.isClosed x w i).measurableSet)
 have hu:(⋃ i∈(Finset.univ:Finset (Fin p)),zb C x w i)=C:=by
  simpa using zah C x w
 rw[hu] at h1;exact h1.symm
lemma zc6 {p:ℕ} (C:Set Plane) (x:Fin p->Plane) (w:Fin p->ℝ) (c:ℝ)
 (i:Fin p) :
 zb C x (fun j=>w j+c) i=zb C x w i:=by
 ext z;simp only[zb,mem_ofPred_eq]
 refine and_congr_right fun _ => forall_congr' fun j=>?_
 constructor <;> intro h <;> linarith
noncomputable def z1 {p:ℕ} [NeZero p] (C:Set Plane) (x:Fin p->Plane)
 (w:Fin p->ℝ):ℝ :=
 (∫ z in C,Finset.univ.sup' univ_nonempty fun i:Fin p=>w i - ‖z - x i‖ ^ 2) -
  ((volume C).toReal/(p:ℝ))*∑ i:Fin p,w i
lemma zcm {p:ℕ} [NeZero p] {C:Set Plane} (hC:IsCompact C)
 (x:Fin p->Plane) (w:Fin p->ℝ) (c:ℝ) :
 z1 C x (fun i=>w i+c)=z1 C x w:=by
 have hp:(p:ℝ)≠ 0:=Nat.cast_ne_zero.mpr (NeZero.ne p)
 have hsup:∀ z:Plane,
  (Finset.univ.sup' univ_nonempty fun i:Fin p=>(w i+c) - ‖z - x i‖ ^ 2) =
  (Finset.univ.sup' univ_nonempty fun i:Fin p=>w i - ‖z - x i‖ ^ 2)+c:=by
  intro z
  apply le_antisymm
  . refine Finset.sup'_le _ _ fun i _ => ?_
    have h1:w i - ‖z - x i‖ ^ 2 ≤
     Finset.univ.sup' univ_nonempty fun j:Fin p=>w j - ‖z - x j‖ ^ 2 :=
     Finset.le_sup' (f:=fun j:Fin p=>w j - ‖z - x j‖ ^ 2) (Finset.mem_univ i)
    linarith
  . obtain ⟨i,_,hi⟩:=Finset.exists_max_image Finset.univ
     (fun j:Fin p=>w j - ‖z - x j‖ ^ 2) univ_nonempty
    have heq:(Finset.univ.sup' univ_nonempty fun j:Fin p=>w j - ‖z - x j‖ ^ 2) =
     w i - ‖z - x i‖ ^ 2 :=
     le_antisymm (Finset.sup'_le _ _ fun j _ => hi j (Finset.mem_univ j))
      (Finset.le_sup' (f:=fun j:Fin p=>w j - ‖z - x j‖ ^ 2) (Finset.mem_univ i))
    rw[heq]
    have h2:=Finset.le_sup' (f:=fun j:Fin p=>(w j+c) - ‖z - x j‖ ^ 2) (Finset.mem_univ i)
    linarith
 have hint:=qh hC x w
 have hintc:IntegrableOn (fun _ : Plane=>c) C volume :=continuousOn_const.integrableOn_compact hC
 unfold z1
 simp_rw[hsup];rw[integral_add hint hintc,setIntegral_const,smul_eq_mul,Measure.real_def];rw[sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 field_simp [hp]
 ring
lemma zby {p:ℕ} [NeZero p] {C:Set Plane} (hC:IsCompact C)
 (x:Fin p->Plane):Continuous (z1 C x):=by
 have h1:Continuous (fun w:Fin p->ℝ =>
  ∫ z in C,Finset.univ.sup' univ_nonempty fun i:Fin p=>w i - ‖z - x i‖ ^ 2):=by
  rw[Metric.continuous_iff];intro w ε hε;let V:=(volume C).toReal;have hV:0≤ V:=ENNReal.toReal_nonneg
  refine ⟨ε/(V+1),by positivity,fun w' hw'=>?_⟩
  have hint1:=qh hC x w';have hint2:=qh hC x w;rw[Real.dist_eq,← integral_sub hint1 hint2]
  have hpt:∀ z:Plane,
   |(Finset.univ.sup' univ_nonempty fun i:Fin p=>w' i - ‖z - x i‖ ^ 2) -
    (Finset.univ.sup' univ_nonempty fun i:Fin p=>w i - ‖z - x i‖ ^ 2)| ≤
    dist w' w:=by
   intro z;rw[abs_le]
   constructor
   . have hle:(Finset.univ.sup' univ_nonempty fun i:Fin p=>w i - ‖z - x i‖ ^ 2) ≤
      (Finset.univ.sup' univ_nonempty fun i:Fin p=>w' i - ‖z - x i‖ ^ 2)+dist w' w:=by
      refine Finset.sup'_le _ _ fun i _ => ?_
      have hi:dist (w' i) (w i)≤ dist w' w:=dist_le_pi_dist w' w i;rw[Real.dist_eq,abs_le] at hi
      have hs:=Finset.le_sup' (f:=fun j:Fin p=>w' j - ‖z - x j‖ ^ 2) (Finset.mem_univ i)
      linarith
     linarith
   . have hle:(Finset.univ.sup' univ_nonempty fun i:Fin p=>w' i - ‖z - x i‖ ^ 2) ≤
      (Finset.univ.sup' univ_nonempty fun i:Fin p=>w i - ‖z - x i‖ ^ 2)+dist w' w:=by
      refine Finset.sup'_le _ _ fun i _ => ?_
      have hi:dist (w' i) (w i)≤ dist w' w:=dist_le_pi_dist w' w i;rw[Real.dist_eq,abs_le] at hi
      have hs:=Finset.le_sup' (f:=fun j:Fin p=>w j - ‖z - x j‖ ^ 2) (Finset.mem_univ i)
      linarith
     linarith
  have hle:|∫ z in C,((Finset.univ.sup' univ_nonempty fun i:Fin p=>w' i - ‖z - x i‖ ^ 2) -
   (Finset.univ.sup' univ_nonempty fun i:Fin p=>w i - ‖z - x i‖ ^ 2))| ≤
   V*dist w' w:=by
   calc |∫ z in C,_|≤ ∫ z in C,|_|:=abs_integral_le_integral_abs
     _ ≤ ∫ _ in C,dist w' w:=by
         refine setIntegral_mono_on (hint1.sub hint2).abs (continuousOn_const.integrableOn_compact hC)
           hC.measurableSet fun z _ => hpt z
     _ = V*dist w' w:=by rw[setIntegral_const,smul_eq_mul,Measure.real_def]
  have hmul:V*dist w' w≤ V*(ε/(V+1)):=mul_le_mul_of_nonneg_left hw'.le hV
  have hlt:V*(ε/(V+1))< ε:=by
   rw[mul_div_assoc',div_lt_iff₀ (by positivity)]
   nlinarith
  exact hle.trans_lt (hmul.trans_lt hlt)
 have h2:Continuous (fun w:Fin p->ℝ=>((volume C).toReal/(p:ℝ))*∑ i:Fin p,w i) :=continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_apply i)
 exact h1.sub h2
lemma zab {p:ℕ} [NeZero p] {C:Set Plane} (hC:IsCompact C)
 (hvol:0< volume C) {x:Fin p->Plane} (hx:Function.Injective x) :
 ∃ w:Fin p->ℝ,(∑ i:Fin p,w i=0) ∧
  ∀ i:Fin p,volume (zb C x w i)=volume C/p:=by
 have hp_pos:(0:ℝ)< p:=Nat.cast_pos.mpr (NeZero.pos p);have hvol_lt:volume C< ⊤:=hC.measure_lt_top;have hV_pos:0< (volume C).toReal:=ENNReal.toReal_pos hvol.ne' hvol_lt.ne;obtain ⟨R,hR⟩:=hC.isBounded.subset_closedBall (0:Plane)
 let Rx:ℝ:=Finset.univ.sup' univ_nonempty fun i:Fin p=>‖x i‖
 let M:ℝ:=(max R 0+max Rx 0) ^ 2
 have hM_bound:∀ z∈C,∀ i:Fin p,‖z - x i‖ ^ 2≤ M:=by
  intro z hz i
  have hz1:‖z‖≤ max R 0:=by
   have:=hR hz;rw[mem_closedBall,dist_zero_right] at this
   exact this.trans (le_max_left R 0)
  have hxi1:‖x i‖≤ max Rx 0 :=(Finset.le_sup' (f:=fun j:Fin p=>‖x j‖) (Finset.mem_univ i)).trans (le_max_left Rx 0)
  have hnorm:‖z - x i‖≤ max R 0+max Rx 0:=(norm_sub_le z (x i)).trans (add_le_add hz1 hxi1);exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
 let E0:=z1 C x 0;let B0:ℝ:=(p:ℝ)*(M+|E0|/(volume C).toReal+1)
 have hB0_pos:0< B0:=by positivity
 let H:Set (Fin p->ℝ):={w | ∑ i:Fin p,w i=0}
 let Box:Set (Fin p->ℝ):=H∩Set.pi Set.univ (fun _ => Set.Icc (-B0) B0)
 have hBox_comp:IsCompact Box:=by
  have hH_closed:IsClosed H :=isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_left hH_closed
 have h0_mem:(0:Fin p->ℝ)∈Box:=by
  refine ⟨by simp[H],fun i _ => ?_⟩
  simp only[Pi.zero_apply,Set.mem_Icc]
  constructor <;> linarith
 obtain ⟨w,hwBox,hwmin⟩:=hBox_comp.exists_isMinOn ⟨0,h0_mem⟩
  (zby hC x).continuousOn
 have hw_glob_H:∀ u∈H,z1 C x w≤ z1 C x u:=by
  intro u hu
  by_cases huBox:u∈Box
  . exact hwmin huBox
  ·
   have hex:∃ k:Fin p,B0< |u k|:=by
    by_contra! hall
    exact huBox ⟨hu,fun i _ => abs_le.mp (hall i)⟩
   obtain ⟨k,hk⟩:=hex;let umax:=Finset.univ.sup' univ_nonempty u
   have humax_ge:B0/(p:ℝ)< umax:=by
    by_cases huk:0≤ u k
    . have h1:B0< u k:=by rwa[abs_of_nonneg huk] at hk
      have h2:u k≤ umax:=Finset.le_sup' (f:=u) (Finset.mem_univ k)
      have h3:B0/(p:ℝ)≤ B0:=div_le_self hB0_pos.le (by exact_mod_cast NeZero.one_le)
      linarith
    . have h1:B0< -u k:=by
       rw[abs_of_neg (lt_of_not_ge huk)] at hk;exact hk
      have hsum:∑ i:Fin p,u i≤ (p:ℝ)*umax+(u k - umax):=by
       have hle:∑ i∈Finset.univ.erase k,u i≤ ((Finset.univ.erase k).card:ℝ)*umax:=by
        calc ∑ i∈Finset.univ.erase k,u i
            ≤ ∑ _ ∈ Finset.univ.erase k,umax :=
              sum_le_sum fun i _ => Finset.le_sup' (f:=u) (Finset.mem_univ i)
          _ = ((Finset.univ.erase k).card:ℝ)*umax:=by simp[nsmul_eq_mul]
       have hadd:=Finset.add_sum_erase Finset.univ u (Finset.mem_univ k)
       have hcard:((Finset.univ.erase k).card:ℝ)=(p:ℝ) - 1:=by
        rw[Finset.card_erase_of_mem (Finset.mem_univ k),card_univ,Fintype.card_fin];have hp1:1≤ p:=NeZero.one_le;rw[Nat.cast_sub hp1,Nat.cast_one]
       rw[hcard] at hle;linarith
      have hu0:∑ i:Fin p,u i=0:=hu;rw[hu0] at hsum
      have hp_gt1:(1:ℝ)≤ (p:ℝ):=by exact_mod_cast NeZero.one_le
      have hpos_umax:0≤ umax:=by
       by_contra! hneg
       have hlt:∑ i:Fin p,u i< ∑ _ : Fin p,(0:ℝ) :=
        Finset.sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
         (Finset.le_sup' (f:=u) (Finset.mem_univ i)).trans_lt hneg
       simp only[Finset.sum_const_zero] at hlt;linarith
      rw[div_lt_iff₀ hp_pos];nlinarith
   obtain ⟨imax,_,himax⟩:=Finset.exists_max_image Finset.univ u univ_nonempty
   have humax_eq:umax=u imax :=
    le_antisymm (Finset.sup'_le _ _ fun j _ => himax j (Finset.mem_univ j))
     (Finset.le_sup' (f:=u) (Finset.mem_univ imax))
   have hint_u:=qh hC x u
   have hEu:(volume C).toReal*(umax - M)≤ z1 C x u:=by
    have hhu:∑ i:Fin p,u i=0:=hu
    unfold z1
    rw[hhu,mul_zero,sub_zero]
    calc (volume C).toReal*(umax - M)
        = ∫ _ in C,(umax - M):=by rw[setIntegral_const,smul_eq_mul,Measure.real_def]
      _ ≤ ∫ z in C,Finset.univ.sup' univ_nonempty fun i:Fin p=>u i - ‖z - x i‖ ^ 2:=by
          refine setIntegral_mono_on (continuousOn_const.integrableOn_compact hC) hint_u hC.measurableSet
            fun z hz=>?_
          have h1:=hM_bound z hz imax
          have h2:=Finset.le_sup' (f:=fun i:Fin p=>u i - ‖z - x i‖ ^ 2) (Finset.mem_univ imax)
          linarith
   have hB0_div:B0/(p:ℝ)=M+|E0|/(volume C).toReal+1:=by
    dsimp[B0];field_simp [hp_pos.ne']
   have hE0_lt:E0< (volume C).toReal*(umax - M):=by
    have h1:|E0|/(volume C).toReal+1< umax - M:=by linarith
    have h2:|E0|+(volume C).toReal< (volume C).toReal*(umax - M):=by
     have:=mul_lt_mul_of_pos_left h1 hV_pos
     rw[mul_add,mul_div_cancel₀ _ hV_pos.ne',mul_one] at this;exact this
    linarith [le_abs_self E0]
   have hw_le_E0:z1 C x w≤ E0:=hwmin h0_mem;linarith
 have hw_glob:∀ u:Fin p->ℝ,z1 C x w≤ z1 C x u:=by
  intro u;let c:=(∑ i:Fin p,u i)/(p:ℝ)
  let u':Fin p->ℝ:=fun i=>u i - c
  have hu'H:u'∈H:=by
   simp only[H,mem_ofPred_eq,u',sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,c]
   field_simp [hp_pos.ne']
   ring
  have hshift:z1 C x u=z1 C x u':=by
   have heq:u=fun i=>u' i+c:=by ext i;simp[u']
   rw[heq,zcm hC x u' c]
  rw[hshift];exact hw_glob_H u' hu'H
 have hge_each:∀ i:Fin p,volume C/p≤ volume (zb C x w i):=by
  intro i
  have hstep_t:∀ t:ℝ,0< t->
   (volume C).toReal/(p:ℝ)≤ (volume (zb C x (Function.update w i (w i+t)) i)).toReal:=by
   intro t ht;let wt:=Function.update w i (w i+t);have hmin:=hw_glob wt
   have hsum_wt:∑ j:Fin p,wt j=(∑ j:Fin p,w j)+t:=by
    have h1:=Finset.add_sum_erase Finset.univ wt (Finset.mem_univ i);have h2:=Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
    have h3:∑ j∈Finset.univ.erase i,wt j=∑ j∈Finset.univ.erase i,w j :=sum_congr rfl fun j hj=>Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
    simp only[wt,Function.update_self] at h1;linarith
   have hint_w:=qh hC x w;have hint_wt:=qh hC x wt
   have hdiff_le:((volume C).toReal/(p:ℝ))*t ≤
    ∫ z in C,((Finset.univ.sup' univ_nonempty fun j:Fin p=>wt j - ‖z - x j‖ ^ 2) -
     (Finset.univ.sup' univ_nonempty fun j:Fin p=>w j - ‖z - x j‖ ^ 2)):=by
    rw[integral_sub hint_wt hint_w]
    unfold z1 at hmin
    rw[hsum_wt] at hmin;linarith
   let Ct:=zb C x wt i;have hCt_meas:MeasurableSet Ct:=(qf hC.isClosed x wt i).measurableSet
   have hbound_ind:∀ z∈C,
    (Finset.univ.sup' univ_nonempty fun j:Fin p=>wt j - ‖z - x j‖ ^ 2) -
     (Finset.univ.sup' univ_nonempty fun j:Fin p=>w j - ‖z - x j‖ ^ 2) ≤
    Ct.indicator (fun _ => t) z:=by
    intro z hz
    by_cases hzCt:z∈Ct
    . rw[Set.indicator_of_mem hzCt]
      have hle:(Finset.univ.sup' univ_nonempty fun j:Fin p=>wt j - ‖z - x j‖ ^ 2) ≤
       (Finset.univ.sup' univ_nonempty fun j:Fin p=>w j - ‖z - x j‖ ^ 2)+t:=by
       refine Finset.sup'_le _ _ fun j _ => ?_
       have hsup:=Finset.le_sup' (f:=fun k:Fin p=>w k - ‖z - x k‖ ^ 2) (Finset.mem_univ j)
       by_cases hji:j=i
       . subst hji;simp only[wt,Function.update_self];linarith
       . simp only[wt,Function.update_of_ne hji];linarith
      linarith
    . rw[Set.indicator_of_notMem hzCt]
      have hnot:∃ j:Fin p,‖z - x j‖ ^ 2 - wt j< ‖z - x i‖ ^ 2 - wt i:=by
       by_contra! hall
       exact hzCt ⟨hz,hall⟩
      obtain ⟨j₀,hj₀⟩:=hnot
      have hle:(Finset.univ.sup' univ_nonempty fun j:Fin p=>wt j - ‖z - x j‖ ^ 2) ≤
       (Finset.univ.sup' univ_nonempty fun j:Fin p=>w j - ‖z - x j‖ ^ 2):=by
       refine Finset.sup'_le _ _ fun j _ => ?_
       by_cases hji:j=i
       . subst hji
         have hj0ne:j₀≠ j:=fun heq=>by subst heq;linarith
         have hwj0:wt j₀=w j₀:=Function.update_of_ne hj0ne _ _
         have hsup:=Finset.le_sup' (f:=fun k:Fin p=>w k - ‖z - x k‖ ^ 2) (Finset.mem_univ j₀)
         linarith
       . simp only[wt,Function.update_of_ne hji]
         exact Finset.le_sup' (f:=fun k:Fin p=>w k - ‖z - x k‖ ^ 2) (Finset.mem_univ j)
      linarith
   have hint_ind:IntegrableOn (Ct.indicator (fun _ => t)) C volume :=(continuousOn_const.integrableOn_compact hC).indicator hCt_meas
   have hint_le:=setIntegral_mono_on (hint_wt.sub hint_w) hint_ind hC.measurableSet hbound_ind
   have hval_ind:∫ z in C,Ct.indicator (fun _ => t) z=(volume Ct).toReal*t:=by
    rw[setIntegral_indicator hCt_meas,inter_eq_right.mpr (ql C x wt i),setIntegral_const,smul_eq_mul,Measure.real_def]
   rw[hval_ind] at hint_le;exact le_of_mul_le_mul_right (hdiff_le.trans hint_le) ht
  let seq (k:ℕ):Set Plane:=zb C x (Function.update w i (w i+1/((k:ℝ)+1))) i
  have hseq_meas:∀ k,NullMeasurableSet (seq k) volume:=fun k =>
   (qf hC.isClosed _ _ _).measurableSet.nullMeasurableSet
  have hseq_anti:Antitone seq:=by
   intro a b hab z ⟨hzC,hzall⟩
   refine ⟨hzC,fun j=>?_⟩
   have h1:=hzall j
   by_cases hji:j=i
   . subst hji;exact le_rfl
   . simp only[Function.update_self,Function.update_of_ne hji] at h1 ⊢
     have hfrac:(1:ℝ)/((b:ℝ)+1)≤ 1/((a:ℝ)+1) :=one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
     linarith
  have hseq_fin:volume (seq 0)≠ ⊤ :=ne_of_lt ((measure_mono (ql C _ _ _)).trans_lt hvol_lt)
  have hinter:(⋂ k:ℕ,seq k)=zb C x w i:=by
   ext z;simp only[mem_iInter,seq,zb,mem_ofPred_eq]
   constructor
   . intro hz
     refine ⟨(hz 0).1,fun j=>?_⟩
     by_cases hji:j=i
     . subst hji;exact le_rfl
     . have hall:∀ k:ℕ,‖z - x i‖ ^ 2 - w i≤ ‖z - x j‖ ^ 2 - w j+1/((k:ℝ)+1):=by
        intro k;have hk:=(hz k).2 j;simp only[Function.update_self,Function.update_of_ne hji] at hk;linarith
       by_contra! hgt
       obtain ⟨k,hk⟩:=exists_nat_one_div_lt (sub_pos.mpr hgt);linarith [hall k]
   . intro ⟨hzC,hzall⟩ k
     refine ⟨hzC,fun j=>?_⟩
     by_cases hji:j=i
     . subst hji;exact le_rfl
     . simp only[Function.update_self,Function.update_of_ne hji]
       have hpos:(0:ℝ)< 1/((k:ℝ)+1):=by positivity
       linarith [hzall j]
  have htend:=tendsto_measure_iInter_atTop hseq_meas hseq_anti ⟨0,hseq_fin⟩;rw[hinter] at htend
  have hge_real:∀ k:ℕ,ENNReal.ofReal ((volume C).toReal/(p:ℝ))≤ volume (seq k):=by
   intro k
   have hk:=hstep_t (1/((k:ℝ)+1)) (by positivity)
   have hfin_k:volume (seq k)≠ ⊤ :=ne_of_lt ((measure_mono (ql C _ _ _)).trans_lt hvol_lt);rw[← ENNReal.ofReal_toReal hfin_k];exact ENNReal.ofReal_le_ofReal hk
  have hlim_ge:=ge_of_tendsto htend (Eventually.of_forall hge_real)
  have hdiv_eq:ENNReal.ofReal ((volume C).toReal/(p:ℝ))=volume C/p:=by
   rw[ENNReal.ofReal_div_of_pos hp_pos,ENNReal.ofReal_toReal hvol_lt.ne,ENNReal.ofReal_natCast]
  rwa[hdiv_eq] at hlim_ge
 refine ⟨w,hwBox.1,fun i=>?_⟩
 have hsum:=zar hC hx w;have hge_i:=hge_each i
 by_contra hne
 have hgt:volume C/p< volume (zb C x w i):=lt_of_le_of_ne hge_i (Ne.symm hne)
 have hsum_gt:∑ j:Fin p,volume C/(p:ENNReal)< ∑ j:Fin p,volume (zb C x w j):=by
  have hfin_lhs:∀ j∈(Finset.univ:Finset (Fin p)),volume C/(p:ENNReal)≠ ⊤:=fun _ _ =>
   ENNReal.div_ne_top hvol_lt.ne (Nat.cast_ne_zero.mpr (NeZero.ne p))
  have hadd1:=Finset.add_sum_erase Finset.univ (fun _ : Fin p=>volume C/(p:ENNReal)) (Finset.mem_univ i)
  have hadd2:=Finset.add_sum_erase Finset.univ (fun j:Fin p=>volume (zb C x w j)) (Finset.mem_univ i)
  have hrest:∑ j∈Finset.univ.erase i,volume C/(p:ENNReal) ≤
   ∑ j∈Finset.univ.erase i,volume (zb C x w j) :=
   sum_le_sum fun j _ => hge_each j
  have hfin_rest:∑ j∈Finset.univ.erase i,volume C/(p:ENNReal)≠ ⊤ :=ENNReal.sum_ne_top.mpr fun j _ => hfin_lhs j (Finset.mem_univ j)
  rw[← hadd1,← hadd2];exact ENNReal.add_lt_add_of_lt_of_le hfin_rest hgt hrest
 have hsum_eq:∑ _ : Fin p,volume C/(p:ENNReal)=volume C:=by
  rw[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr (NeZero.ne p)) (ENNReal.natCast_ne_top p)]
 rw[hsum_eq,hsum] at hsum_gt;exact lt_irrefl _ hsum_gt
lemma w8 {p:ℕ} [NeZero p] {C:Set Plane} (hC:IsCompact C)
 (hCconv:Convex ℝ C) (hvol:0< volume C) {x:Fin p->Plane} (hx:Function.Injective x)
 {w w':Fin p->ℝ} (hw0:∑ i:Fin p,w i=0) (hw'0:∑ i:Fin p,w' i=0)
 (hw:∀ i:Fin p,volume (zb C x w i)=volume C/p)
 (hw':∀ i:Fin p,volume (zb C x w' i)=volume C/p)
 (hint_of_pos:∀ {S:Set Plane},Convex ℝ S->0< volume S->(interior S).Nonempty) :
 w=w':=by
 have hvol_lt:volume C< ⊤:=hC.measure_lt_top;have hp_ne:(p:ENNReal)≠ 0:=Nat.cast_ne_zero.mpr (NeZero.ne p);have hcell_pos:(0:ENNReal)< volume C/p :=ENNReal.div_pos hvol.ne' (ENNReal.natCast_ne_top p)
 let c:ℝ:=Finset.univ.sup' univ_nonempty fun i:Fin p=>w' i - w i
 let wt:Fin p->ℝ:=fun i=>w i+c
 have hwt_ge:∀ i:Fin p,w' i≤ wt i:=fun i=>by
  have hle:=Finset.le_sup' (f:=fun j:Fin p=>w' j - w j) (Finset.mem_univ i)
  dsimp[wt,c];linarith
 have hwt_vol:∀ i:Fin p,volume (zb C x wt i)=volume C/p:=fun i=>by
  rw[zc6];exact hw i
 classical
 let I:Finset (Fin p):=Finset.univ.filter fun i=>wt i=w' i
 have hI_ne:I.Nonempty:=by
  obtain ⟨i₀,_,hi₀⟩:=Finset.exists_max_image Finset.univ (fun j:Fin p=>w' j - w j)
   univ_nonempty
  refine ⟨i₀,mem_filter.mpr ⟨Finset.mem_univ i₀,?_⟩⟩
  have hc_eq:c=w' i₀ - w i₀ :=
   le_antisymm (Finset.sup'_le _ _ fun j _ => hi₀ j (Finset.mem_univ j))
    (Finset.le_sup' (f:=fun j:Fin p=>w' j - w j) (Finset.mem_univ i₀))
  dsimp[wt];linarith
 have hI_univ:I=Finset.univ:=by
  by_contra hne_univ
  let J:Finset (Fin p):=Finset.univ \ I
  have hJ_ne:J.Nonempty:=by
   rw[Finset.nonempty_iff_ne_empty];intro hemp
   apply hne_univ
   exact Finset.Subset.antisymm (Finset.subset_univ I) (Finset.sdiff_eq_empty_iff_subset.mp hemp)
  let U:Set Plane:=⋃ i∈I,zb C x wt i;let W:Set Plane:=⋃ j∈J,zb C x wt j
  have hU_closed:IsClosed U:=isClosed_biUnion_finset fun i _ => qf hC.isClosed x wt i
  have hW_closed:IsClosed W:=isClosed_biUnion_finset fun j _ => qf hC.isClosed x wt j
  have hcover:interior C⊆U∪W:=by
   intro z hz;have hzC:z∈C:=interior_subset hz;rw[← zah C x wt] at hzC;obtain ⟨k,hk⟩:=mem_iUnion.mp hzC
   by_cases hkI:k∈I
   . exact Or.inl (mem_biUnion hkI hk)
   . exact Or.inr (mem_biUnion (mem_sdiff.mpr ⟨Finset.mem_univ k,hkI⟩) hk)
  have hU_meet:(interior C∩U).Nonempty:=by
   obtain ⟨i,hiI⟩:=hI_ne
   obtain ⟨z,hz⟩:=hint_of_pos (qy hCconv x wt i) (by rw[hwt_vol i];exact hcell_pos)
   exact ⟨z,interior_mono (ql C x wt i) hz,mem_biUnion hiI (interior_subset hz)⟩
  have hW_meet:(interior C∩W).Nonempty:=by
   obtain ⟨j,hjJ⟩:=hJ_ne
   obtain ⟨z,hz⟩:=hint_of_pos (qy hCconv x wt j) (by rw[hwt_vol j];exact hcell_pos)
   exact ⟨z,interior_mono (ql C x wt j) hz,mem_biUnion hjJ (interior_subset hz)⟩
  have hconn:IsPreconnected (interior C):=hCconv.interior.isPreconnected
  have hUW_ne:(interior C∩(U∩W)).Nonempty:=by
   by_contra hemp
   rw[Set.not_nonempty_iff_eq_empty] at hemp
   have hcov_compl:interior C⊆Uᶜ∪Wᶜ:=fun z hz=>by
    by_contra hnot
    simp only[mem_union,mem_compl_iff,not_or,not_not] at hnot;exact Set.notMem_empty z (hemp ▸ ⟨hz,hnot.1,hnot.2⟩)
   have hU'_meet:(interior C∩Uᶜ).Nonempty:=by
    obtain ⟨z,hzint,hzW⟩:=hW_meet
    exact ⟨z,hzint,fun hzU=>Set.notMem_empty z (hemp ▸ ⟨hzint,hzU,hzW⟩)⟩
   have hW'_meet:(interior C∩Wᶜ).Nonempty:=by
    obtain ⟨z,hzint,hzU⟩:=hU_meet
    exact ⟨z,hzint,fun hzW=>Set.notMem_empty z (hemp ▸ ⟨hzint,hzU,hzW⟩)⟩
   obtain ⟨z,hzint,hzUc,hzWc⟩ :=hconn Uᶜ Wᶜ hU_closed.isOpen_compl hW_closed.isOpen_compl hcov_compl hU'_meet hW'_meet
   rcases hcover hzint with hzU | hzW
   . exact hzUc hzU
   . exact hzWc hzW
  obtain ⟨z₀,hz₀_int,hz₀U,hz₀W⟩:=hUW_ne;obtain ⟨i₀,hi₀I,hz₀_i₀⟩:=mem_iUnion₂.mp hz₀U;obtain ⟨j₀,hj₀J,hz₀_j₀⟩:=mem_iUnion₂.mp hz₀W
  have hstrict:∀ j∈J,‖z₀ - x i₀‖ ^ 2 - w' i₀< ‖z₀ - x j‖ ^ 2 - w' j:=by
   intro j hjJ;have hi₀_eq:wt i₀=w' i₀:=(mem_filter.mp hi₀I).2
   have hj_gt:w' j< wt j :=
    lt_of_le_of_ne (hwt_ge j) fun h=>(mem_sdiff.mp hjJ).2
     (mem_filter.mpr ⟨Finset.mem_univ j,h.symm⟩)
   have hle:=hz₀_i₀.2 j;linarith
  let G:Set Plane:=interior C ∩
   ⋂ j∈J,{z:Plane | ‖z - x i₀‖ ^ 2 - w' i₀< ‖z - x j‖ ^ 2 - w' j}
  have hG_open:IsOpen G:=isOpen_interior.inter
   (isOpen_biInter_finset fun j _ => isOpen_lt (by fun_prop) (by fun_prop))
  have hz₀G:z₀∈G:=⟨hz₀_int,mem_iInter₂.mpr hstrict⟩;let U':Set Plane:=⋃ i∈I,zb C x w' i
  have hG_sub_U':G⊆U':=by
   intro z ⟨hzint,hzlt⟩;have hzC:z∈C:=interior_subset hzint
   obtain ⟨k,_,hkmin⟩:=Finset.exists_min_image Finset.univ
    (fun m:Fin p=>‖z - x m‖ ^ 2 - w' m) univ_nonempty
   have hkI:k∈I:=by
    by_contra hkNot
    have hkJ:k∈J:=mem_sdiff.mpr ⟨Finset.mem_univ k,hkNot⟩;have h1:‖z - x i₀‖ ^ 2 - w' i₀< ‖z - x k‖ ^ 2 - w' k:=mem_iInter₂.mp hzlt k hkJ;have h2:=hkmin i₀ (Finset.mem_univ i₀);linarith
   exact mem_biUnion hkI ⟨hzC,fun m=>hkmin m (Finset.mem_univ m)⟩
  have hU_sub_U':U⊆U':=by
   intro z hzU;obtain ⟨i,hiI,hzi⟩:=mem_iUnion₂.mp hzU;have hi_eq:wt i=w' i:=(mem_filter.mp hiI).2
   obtain ⟨k,_,hkmin⟩:=Finset.exists_min_image Finset.univ
    (fun m:Fin p=>‖z - x m‖ ^ 2 - w' m) univ_nonempty
   have hkI:k∈I:=by
    by_contra hkNot
    have hkJ:k∈J:=mem_sdiff.mpr ⟨Finset.mem_univ k,hkNot⟩
    have hk_gt:w' k< wt k :=lt_of_le_of_ne (hwt_ge k) fun h=>hkNot (mem_filter.mpr ⟨Finset.mem_univ k,h.symm⟩)
    have h1:=hzi.2 k;have h2:=hkmin i (Finset.mem_univ i);linarith
   exact mem_biUnion hkI ⟨hzi.1,fun m=>hkmin m (Finset.mem_univ m)⟩
  let B:Set Plane:=G∩interior (zb C x wt j₀);have hB_open:IsOpen B:=hG_open.inter isOpen_interior
  have hB_ne:B.Nonempty:=by
   obtain ⟨p₀,hp₀⟩:=hint_of_pos (qy hCconv x wt j₀)
    (by rw[hwt_vol j₀];exact hcell_pos)
   obtain ⟨δ,hδ,hball⟩:=isOpen_iff.mp hG_open z₀ hz₀G;let t:ℝ:=min (1/2) (δ/(2*(‖p₀ - z₀‖+1)))
   have ht0:0< t:=lt_min (by norm_num) (by positivity)
   have ht1:t< 1:=(min_le_left _ _).trans_lt (by norm_num)
   let q:Plane:=(1 - t)•z₀+t•p₀
   have hqG:q∈G:=by
    apply hball
    rw[mem_ball,dist_eq_norm]
    have hdiff:q - z₀=t•(p₀ - z₀):=by dsimp[q];module
    rw[hdiff,norm_smul,Real.norm_of_nonneg ht0.le];have ht_le:t≤ δ/(2*(‖p₀ - z₀‖+1)):=min_le_right _ _;have hmul:=mul_le_mul_of_nonneg_right ht_le (norm_nonneg (p₀ - z₀))
    have hlt:δ/(2*(‖p₀ - z₀‖+1))*‖p₀ - z₀‖< δ:=by
     rw[div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
     nlinarith [norm_nonneg (p₀ - z₀)]
    exact hmul.trans_lt hlt
   have hq_int:q∈interior (zb C x wt j₀):=by
    obtain ⟨r,hr,hrball⟩:=isOpen_iff.mp isOpen_interior p₀ hp₀
    refine mem_interior.mpr ⟨ball q (t*r),?_,isOpen_ball,mem_ball_self (by positivity)⟩
    intro y hy;rw[mem_ball,dist_eq_norm] at hy;let p':Plane:=p₀+t⁻¹•(y - q)
    have hp'S:p'∈zb C x wt j₀:=by
     apply hrball.trans interior_subset
     rw[mem_ball,dist_eq_norm]
     have h1:p' - p₀=t⁻¹•(y - q):=by simp[p']
     rw[h1,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)];rw[inv_mul_lt_iff₀ ht0];exact hy
    have hy_eq:y=(1 - t)•z₀+t•p':=by
     simp only[p',q,smul_add,smul_smul,mul_inv_cancel₀ ht0.ne',one_smul];abel
    rw[hy_eq]
    exact qy hCconv x wt j₀ hz₀_j₀ hp'S (by linarith) ht0.le (by ring)
   exact ⟨q,hqG,hq_int⟩
  have hB_pos:0< volume B:=hB_open.measure_pos volume hB_ne
  have hBU_zero:volume (B∩U)=0:=by
   have hsub:B∩U⊆⋃ i∈I,(zb C x wt j₀∩zb C x wt i):=by
    intro z ⟨⟨_,hzj₀⟩,hzU⟩;obtain ⟨i,hiI,hzi⟩:=mem_iUnion₂.mp hzU;exact mem_biUnion hiI ⟨interior_subset hzj₀,hzi⟩
   refine measure_mono_null hsub ?_
   exact wz I (fun i=>zb C x wt j₀∩zb C x wt i) fun i hiI =>
    qg C hx wt (fun heq=>by subst heq;exact (mem_sdiff.mp hj₀J).2 hiI)
  have hU_vol:volume U=I.card*(volume C/p):=by
   have h1:=qr I (zb C x wt)
    (fun a _ b _ hab=>qg C hx wt hab)
    (fun a _ => (qf hC.isClosed x wt a).measurableSet)
   rw[h1];simp[hwt_vol,sum_const,nsmul_eq_mul]
  have hU'_vol:volume U'=I.card*(volume C/p):=by
   have h1:=qr I (zb C x w')
    (fun a _ b _ hab=>qg C hx w' hab)
    (fun a _ => (qf hC.isClosed x w' a).measurableSet)
   rw[h1];simp[hw',sum_const,nsmul_eq_mul]
  have hadd:volume (B∪U)=volume B+volume U :=wy hBU_zero hU_closed.measurableSet;have hsub_tot:B∪U⊆U':=union_subset (inter_subset_left.trans hG_sub_U') hU_sub_U';have hle:volume B+volume U≤ volume U':=hadd ▸ measure_mono hsub_tot
  have hU_lt_top:volume U≠ ⊤:=by
   rw[hU_vol];exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.div_ne_top hvol_lt.ne hp_ne)
  rw[hU_vol] at hle hU_lt_top;rw[hU'_vol] at hle
  have hlt:I.card*(volume C/p)< volume B+I.card*(volume C/p):=by
   rw[add_comm];exact ENNReal.lt_add_right hU_lt_top hB_pos.ne'
  exact not_le_of_gt hlt hle
 have hall_eq:∀ i:Fin p,w i+c=w' i:=fun i=>by
  have hmem:i∈I:=by rw[hI_univ];exact Finset.mem_univ i
  exact (mem_filter.mp hmem).2
 have hsum_c:(p:ℝ)*c=0:=by
  have h1:=sum_congr rfl fun i (_ : i∈Finset.univ)=>hall_eq i
  rw[sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hw0,hw'0,zero_add] at h1;exact h1
 have hc0:c=0:=(mul_eq_zero.mp hsum_c).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne p));ext i;linarith [hall_eq i]
lemma zbx {p:ℕ} [NeZero p] {C:Set Plane} (hvol:0< volume C)
 {x:Fin p->Plane} {w:Fin p->ℝ} (hw0:∑ i:Fin p,w i=0)
 (hw:∀ i:Fin p,volume (zb C x w i)=volume C/p)
 {R Rx:ℝ} (hCR:C⊆closedBall 0 R) (hxR:∀ i,‖x i‖≤ Rx) (_hR:0≤ R) (_hRx:0≤ Rx) :
 ∀ i:Fin p,|w i|≤ (R+Rx) ^ 2:=by
 have hp_ne:(p:ENNReal)≠ 0:=Nat.cast_ne_zero.mpr (NeZero.ne p);have hcell_pos:(0:ENNReal)< volume C/p :=ENNReal.div_pos hvol.ne' (ENNReal.natCast_ne_top p);obtain ⟨imax,_,himax⟩:=Finset.exists_max_image Finset.univ w univ_nonempty;obtain ⟨imin,_,himin⟩:=Finset.exists_min_image Finset.univ w univ_nonempty
 have hmin_ne:(zb C x w imin).Nonempty:=by
  by_contra h
  rw[Set.not_nonempty_iff_eq_empty] at h;have h0:=hw imin;rw[h,measure_empty] at h0;exact hcell_pos.ne h0
 obtain ⟨z,hzC,hzall⟩:=hmin_ne
 have hdiff:w imax - w imin≤ (R+Rx) ^ 2:=by
  have h1:=hzall imax
  have hz1:‖z‖≤ R:=by simpa[mem_closedBall,dist_zero_right] using hCR hzC
  have hnorm:‖z - x imax‖≤ R+Rx:=(norm_sub_le z (x imax)).trans (add_le_add hz1 (hxR imax));have hsq:‖z - x imax‖ ^ 2≤ (R+Rx) ^ 2:=pow_le_pow_left₀ (norm_nonneg _) hnorm 2;have hsq_nn:0≤ ‖z - x imin‖ ^ 2:=sq_nonneg _;linarith
 have hmin_le0:w imin≤ 0:=by
  by_contra! hpos
  have:0< ∑ i:Fin p,w i :=sum_pos (fun i _ => hpos.trans_le (himin i (Finset.mem_univ i))) univ_nonempty
  linarith
 have hmax_ge0:0≤ w imax:=by
  by_contra! hneg
  have hlt:∑ i:Fin p,w i< ∑ _ : Fin p,(0:ℝ) :=
   Finset.sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
    (himax i (Finset.mem_univ i)).trans_lt hneg
  simp only[Finset.sum_const_zero] at hlt;linarith
 intro i;rw[abs_le];have h1:=himin i (Finset.mem_univ i);have h2:=himax i (Finset.mem_univ i)
 constructor <;> linarith
lemma zbk {D V:Set Plane} (hD:IsCompact D) (hVconv:Convex ℝ V)
 (hsub:D⊆V) (hvol:volume D=volume V) (hD_int:(interior D).Nonempty)
 (hV_lt:volume V< ⊤):D=V:=by
 apply Subset.antisymm hsub
 intro y hyV
 by_contra hyD
 obtain ⟨p₀,hp₀⟩:=hD_int;obtain ⟨r,hr,hball⟩:=isOpen_iff.mp isOpen_interior p₀ hp₀;obtain ⟨δ,hδ,hdisj⟩:=isOpen_iff.mp hD.isClosed.isOpen_compl y hyD;let t:ℝ:=min (1/2) (δ/(2*(‖p₀ - y‖+r+1)))
 have ht0:0< t:=lt_min (by norm_num) (by positivity)
 have ht1:t< 1:=(min_le_left _ _).trans_lt (by norm_num)
 let q:Plane:=(1 - t)•y+t•p₀;let B:Set Plane:=ball q (t*r)
 have hB_sub_V:B⊆V:=by
  intro z hz;rw[mem_ball,dist_eq_norm] at hz;let p':Plane:=p₀+t⁻¹•(z - q)
  have hp'V:p'∈V:=hsub (interior_subset (hball (by
   rw[mem_ball,dist_eq_norm]
   have:p' - p₀=t⁻¹•(z - q):=by simp[p']
   rw[this,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht0.le),inv_mul_lt_iff₀ ht0]
   exact hz)))
  have hz_eq:z=(1 - t)•y+t•p':=by
   simp only[p',q,smul_add,smul_smul,mul_inv_cancel₀ ht0.ne',one_smul];abel
  rw[hz_eq]
  exact hVconv hyV hp'V (by linarith) ht0.le (by ring)
 have hB_disj_D:Disjoint B D:=by
  rw[Set.disjoint_left];intro z hzB hzD
  have hz_y:dist z y< δ:=by
   have h1:dist z q< t*r:=mem_ball.mp hzB
   have h2:dist q y=t*‖p₀ - y‖:=by
    rw[dist_eq_norm]
    have:q - y=t•(p₀ - y):=by dsimp[q];module
    rw[this,norm_smul,Real.norm_of_nonneg ht0.le]
   have h3:t*(‖p₀ - y‖+r)< δ:=by
    have ht_le:t≤ δ/(2*(‖p₀ - y‖+r+1)):=min_le_right _ _
    have hmul:=mul_le_mul_of_nonneg_right ht_le (by positivity:0≤ ‖p₀ - y‖+r)
    have hlt:δ/(2*(‖p₀ - y‖+r+1))*(‖p₀ - y‖+r)< δ:=by
     rw[div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
     nlinarith [norm_nonneg (p₀ - y)]
    exact hmul.trans_lt hlt
   calc dist z y≤ dist z q+dist q y:=dist_triangle z q y
     _ < t*r+t*‖p₀ - y‖:=by linarith
     _ = t*(‖p₀ - y‖+r):=by ring
     _ < δ:=h3
  exact hdisj hz_y hzD
 have hB_pos:0< volume B:=isOpen_ball.measure_pos volume ⟨q,mem_ball_self (by positivity)⟩
 have hadd:volume (B∪D)=volume B+volume D :=measure_union hB_disj_D hD.isClosed.measurableSet;have hle:volume B+volume D≤ volume V:=hadd ▸ measure_mono (union_subset hB_sub_V hsub);rw[hvol] at hle
 have hlt:volume V< volume B+volume V:=by
  rw[add_comm];exact ENNReal.lt_add_right hV_lt.ne hB_pos.ne'
 exact not_le_of_gt hlt hle
end P2
namespace P3
open Finset Function
open scoped Matrix
open OMA.S_opg_textbf_convex_fair_partitions_of_convex_polygons
def zdm (p:ℕ) [NeZero p]:Equiv.Perm (Fin p):=finRotate p
def zdn (p:ℕ) [NeZero p] (g:Fin p):Equiv.Perm (Fin p) :=(zdm p) ^ g.val
lemma zdq (p:ℕ) [NeZero p] :
 Equiv.Perm.sign (zdm p)=(-1:ℤˣ) ^ (p - 1) :=
 sign_finRotate p
lemma zda {p:ℕ} (hp:p.Prime) (g:Fin p) :
 let _ : NeZero p:=⟨hp.ne_zero⟩
 ((Equiv.Perm.sign (zdn p g):ℤ):ZMod p)=1:=by
 let _ : NeZero p:=⟨hp.ne_zero⟩;dsimp only[zdn];rw[map_pow,zdq]
 rcases hp.eq_two_or_odd with rfl | hodd
 . have h1:((-1:ℤ):ZMod 2)=1:=by decide
   simp[Units.val_pow_eq_pow_val,h1]
 . have heven:Even (p - 1):=⟨(p - 1)/2,by omega⟩
   rw[heven.neg_one_pow,one_pow]
   simp
abbrev z2 (p:ℕ):=Equiv.Perm (Fin p) × Finset (Fin (p - 1))
def za {p:ℕ} (v:z2 p) (i:Fin p):ℕ :=(v.2.filter fun c:Fin (p - 1)=>c.val< (v.1.symm i).val).card
lemma zbr {p:ℕ} (v:z2 p) {i j:Fin p}
 (h:(v.1.symm i).val≤ (v.1.symm j).val) :
 za v i≤ za v j :=
 Finset.card_le_card fun c hc=>by
  have ⟨hc1,hc2⟩:=mem_filter.mp hc;exact mem_filter.mpr ⟨hc1,lt_of_lt_of_le hc2 h⟩
lemma z9 {p:ℕ} (v:z2 p) {i j:Fin p} :
 za v i< za v j ↔
  (v.1.symm i).val< (v.1.symm j).val ∧
  ∃ c∈v.2,(v.1.symm i).val≤ c.val/\c.val< (v.1.symm j).val:=by
 constructor
 . intro hlt
   have hpos:(v.1.symm i).val< (v.1.symm j).val:=by
    by_contra! hle
    exact not_le_of_gt hlt (zbr v hle)
   refine ⟨hpos,?_⟩
   have hss:v.2.filter (fun c:Fin (p - 1)=>c.val< (v.1.symm i).val) ⊂
    v.2.filter (fun c:Fin (p - 1)=>c.val< (v.1.symm j).val) :=
    Finset.ssubset_iff_subset_ne.mpr
     ⟨fun c hc=>by
      have ⟨hc1,hc2⟩:=mem_filter.mp hc;exact mem_filter.mpr ⟨hc1,hc2.trans hpos⟩,
      fun heq=>hlt.ne (congrArg Finset.card heq)⟩
   obtain ⟨c,hcj,hci⟩:=Finset.exists_of_ssubset hss;simp only[mem_filter] at hcj hci
   have hnot:¬ c.val< (v.1.symm i).val:=fun h=>hci ⟨hcj.1,h⟩
   exact ⟨c,hcj.1,by omega,hcj.2⟩
 . rintro ⟨hpos,c,hcS,hci,hcj⟩
   apply Finset.card_lt_card
   refine Finset.ssubset_iff_subset_ne.mpr
    ⟨fun d hd=>by
     have ⟨hd1,hd2⟩:=mem_filter.mp hd;exact mem_filter.mpr ⟨hd1,hd2.trans hpos⟩,
     fun heq=>?_⟩
   have hmem:c∈v.2.filter (fun d:Fin (p - 1)=>d.val< (v.1.symm j).val) :=mem_filter.mpr ⟨hcS,hcj⟩
   rw[← heq,mem_filter] at hmem;omega
lemma zbl {p:ℕ} (π:Equiv.Perm (Fin p)) (i:Fin p) :
 za (π,∅) i=0:=by
 simp[za]
lemma z0 {p:ℕ} (v:z2 p) (i:Fin p) :
 za v i≤ v.2.card :=
 Finset.card_filter_le _ _
def permAct {p:ℕ} (g:Equiv.Perm (Fin p)) (v:z2 p):z2 p :=(g*v.1,v.2)
lemma qi {p:ℕ} (g π:Equiv.Perm (Fin p)) (i:Fin p) :
 (g*π).symm (g i)=π.symm i:=by
 apply (g*π).injective
 simp[Equiv.Perm.mul_apply]
lemma qi' {p:ℕ} (g π:Equiv.Perm (Fin p)) (k:Fin p) :
 (g*π).symm k=π.symm (g.symm k):=by
 have:=qi g π (g.symm k)
 simpa using this
lemma zb1 {p:ℕ} (g:Equiv.Perm (Fin p)) (v:z2 p) (i:Fin p) :
 za (permAct g v) (g i)=za v i:=by
 simp only[za,permAct,qi]
lemma qp {p:ℕ} (g:Equiv.Perm (Fin p)) (v:z2 p) (i:Fin p) :
 za (permAct g v) i=za v (g.symm i):=by
 have:=zb1 g v (g.symm i)
 simpa using this
lemma zdo {p:ℕ} {g:Equiv.Perm (Fin p)} {v:z2 p}
 (h:permAct g v=v):g=1:=by
 have h1:g*v.1=v.1:=congrArg Prod.fst h
 exact mul_right_cancel (b:=v.1) (by simpa using h1)
def wd {p:ℕ} (v₁ v₂:z2 p):Prop :=
 (∀ i j:Fin p,za v₁ i< za v₁ j->za v₂ i< za v₂ j) ∧
 (∀ i j:Fin p,za v₂ i=za v₂ j->(v₂.1.symm i).val< (v₂.1.symm j).val->(v₁.1.symm i).val< (v₁.1.symm j).val)
lemma wd.refl {p:ℕ} (v:z2 p):wd v v :=⟨fun _ _ h=>h,fun _ _ _ h=>h⟩
lemma wd.trans {p:ℕ} {v₁ v₂ v₃:z2 p} (h12:wd v₁ v₂) (h23:wd v₂ v₃) :
 wd v₁ v₃:=by
 refine ⟨fun i j hij=>h23.1 i j (h12.1 i j hij),fun i j heq hlt=>?_⟩
 have heq2:za v₂ i=za v₂ j:=by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  . exact (h23.1 i j h).ne heq
  . exact (h23.1 j i h).ne heq.symm
 exact h12.2 i j heq2 (h23.2 i j heq hlt)
lemma wd.blockIdx_eq_of_eq {p:ℕ} {v₁ v₂:z2 p} (h:wd v₁ v₂) {i j:Fin p}
 (heq:za v₂ i=za v₂ j):za v₁ i=za v₁ j:=by
 by_contra hne
 rcases lt_or_gt_of_ne hne with hlt | hgt
 . exact (h.1 i j hlt).ne heq
 . exact (h.1 j i hgt).ne heq.symm
lemma wd.blockIdx_le {p:ℕ} {v₁ v₂:z2 p} (h:wd v₁ v₂) {i j:Fin p}
 (hle:za v₂ i≤ za v₂ j):za v₁ i≤ za v₁ j:=by
 by_contra! hgt
 exact not_lt_of_ge hle (h.1 j i hgt)
lemma wd.permAct {p:ℕ} (g:Equiv.Perm (Fin p)) {v₁ v₂:z2 p} (h:wd v₁ v₂) :
 wd (P3.permAct g v₁) (P3.permAct g v₂):=by
 refine ⟨fun i j hij=>?_,fun i j heq hlt=>?_⟩
 . rw[qp,qp] at hij ⊢
   exact h.1 _ _ hij
 . rw[qp,qp] at heq
   have hinv:∀ (v:z2 p) (k:Fin p),((P3.permAct g v).1.symm k).val=(v.1.symm (g.symm k)).val:=by
    intro v k;simp[P3.permAct,qi']
   rw[hinv,hinv] at hlt ⊢;exact h.2 _ _ heq hlt
def zk {p:ℕ} (v:z2 p):Fin p->Plane :=fun i=>WithLp.toLp 2 ![(za v i:ℝ),((v.1.symm i).val:ℝ)]
lemma zcp {p:ℕ} (g:Equiv.Perm (Fin p)) (v:z2 p) (i:Fin p) :
 zk (permAct g v) (g i)=zk v i:=by
 ext c;fin_cases c
 . change (za (permAct g v) (g i):ℝ)=(za v i:ℝ)
   rw[zb1]
 . change (((permAct g v).1.symm (g i)).val:ℝ)=((v.1.symm i).val:ℝ)
   simp[permAct,qi]
lemma zbw {p k:ℕ} (v:Fin k->z2 p)
 (hchain:∀ a b:Fin k,a≤ b->wd (v a) (v b))
 (lam:Fin k->ℝ) (hlam_nn:∀ a,0≤ lam a) (hlam_sum:∑ a:Fin k,lam a=1) :
 Function.Injective (fun i:Fin p=>∑ a:Fin k,lam a•zk (v a) i):=by
 intro i j hij
 by_contra hne
 have hx:∑ a:Fin k,lam a*(za (v a) i:ℝ) =
  ∑ a:Fin k,lam a*(za (v a) j:ℝ):=by
  have h0:=congrArg (fun q:Plane=>q 0) hij
  simpa[zk,Finset.sum_apply] using h0
 have hy:∑ a:Fin k,lam a*(((v a).1.symm i).val:ℝ) =
  ∑ a:Fin k,lam a*(((v a).1.symm j).val:ℝ):=by
  have h1:=congrArg (fun q:Plane=>q 1) hij
  simpa[zk,Finset.sum_apply] using h1
 let supp:Finset (Fin k):=Finset.univ.filter fun a=>0< lam a
 have hsupp_ne:supp.Nonempty:=by
  by_contra hemp
  rw[Finset.not_nonempty_iff_eq_empty] at hemp
  have h0:∑ a:Fin k,lam a=0:=sum_eq_zero fun a _ => by
   have ha:¬ 0< lam a:=fun hpos=>by
    have:a∈supp:=mem_filter.mpr ⟨Finset.mem_univ a,hpos⟩
    rw[hemp] at this;exact Finset.notMem_empty a this
   linarith [hlam_nn a]
  linarith
 by_cases hdiff:∃ a∈supp,za (v a) i≠ za (v a) j
 . obtain ⟨a₀,ha₀,hne_b⟩:=hdiff
   have ha₀_pos:0< lam a₀:=(mem_filter.mp ha₀).2
   rcases lt_or_gt_of_ne hne_b with hlt | hgt
   . have hle_all:∀ a:Fin k,za (v a) i≤ za (v a) j:=by
      intro a
      rcases le_total a a₀ with ha | ha
      . exact (hchain a a₀ ha).blockIdx_le hlt.le
      . exact ((hchain a₀ a ha).1 i j hlt).le
     have hsum_lt:∑ a:Fin k,lam a*(za (v a) i:ℝ) <
      ∑ a:Fin k,lam a*(za (v a) j:ℝ) :=
      sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hle_all a)) (hlam_nn a))
       ⟨a₀,Finset.mem_univ a₀,mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hlt) ha₀_pos⟩
     exact hsum_lt.ne hx
   . have hle_all:∀ a:Fin k,za (v a) j≤ za (v a) i:=by
      intro a
      rcases le_total a a₀ with ha | ha
      . exact (hchain a a₀ ha).blockIdx_le hgt.le
      . exact ((hchain a₀ a ha).1 j i hgt).le
     have hsum_lt:∑ a:Fin k,lam a*(za (v a) j:ℝ) <
      ∑ a:Fin k,lam a*(za (v a) i:ℝ) :=
      sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hle_all a)) (hlam_nn a))
       ⟨a₀,Finset.mem_univ a₀,mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hgt) ha₀_pos⟩
     exact hsum_lt.ne hx.symm
 . push Not at hdiff
   let amax:=supp.max' hsupp_ne;have hamax_mem:amax∈supp:=Finset.max'_mem supp hsupp_ne;have hamax_pos:0< lam amax:=(mem_filter.mp hamax_mem).2
   have hpos_ne:((v amax).1.symm i).val≠ ((v amax).1.symm j).val:=fun hval =>
    hne ((v amax).1.symm.injective (Fin.ext hval))
   rcases lt_or_gt_of_ne hpos_ne with hlt | hgt
   . have hlt_supp:∀ a∈supp,((v a).1.symm i).val< ((v a).1.symm j).val:=by
      intro a ha;exact (hchain a amax (Finset.le_max' supp a ha)).2 i j (hdiff amax hamax_mem) hlt
     have hle_all:∀ a:Fin k,lam a*(((v a).1.symm i).val:ℝ) ≤
      lam a*(((v a).1.symm j).val:ℝ):=by
      intro a
      by_cases ha:0< lam a
      . exact mul_le_mul_of_nonneg_left
         (Nat.cast_le.mpr (hlt_supp a (mem_filter.mpr ⟨Finset.mem_univ a,ha⟩)).le) ha.le
      . have h0:lam a=0:=le_antisymm (le_of_not_gt ha) (hlam_nn a)
        simp[h0]
     have hsum_lt:∑ a:Fin k,lam a*(((v a).1.symm i).val:ℝ) <
      ∑ a:Fin k,lam a*(((v a).1.symm j).val:ℝ) :=
      sum_lt_sum (fun a _ => hle_all a)
       ⟨amax,Finset.mem_univ amax,mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hlt) hamax_pos⟩
     exact hsum_lt.ne hy
   . have hgt_supp:∀ a∈supp,((v a).1.symm j).val< ((v a).1.symm i).val:=by
      intro a ha;exact (hchain a amax (Finset.le_max' supp a ha)).2 j i (hdiff amax hamax_mem).symm hgt
     have hle_all:∀ a:Fin k,lam a*(((v a).1.symm j).val:ℝ) ≤
      lam a*(((v a).1.symm i).val:ℝ):=by
      intro a
      by_cases ha:0< lam a
      . exact mul_le_mul_of_nonneg_left
         (Nat.cast_le.mpr (hgt_supp a (mem_filter.mpr ⟨Finset.mem_univ a,ha⟩)).le) ha.le
      . have h0:lam a=0:=le_antisymm (le_of_not_gt ha) (hlam_nn a)
        simp[h0]
     have hsum_lt:∑ a:Fin k,lam a*(((v a).1.symm j).val:ℝ) <
      ∑ a:Fin k,lam a*(((v a).1.symm i).val:ℝ) :=
      sum_lt_sum (fun a _ => hle_all a)
       ⟨amax,Finset.mem_univ amax,mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hgt) hamax_pos⟩
     exact hsum_lt.ne hy.symm
structure zn (p:ℕ) where
 v:Fin p->z2 p
 card_eq:∀ r:Fin p,(v r).2.card=r.val
 mono:∀ r₁ r₂:Fin p,r₁≤ r₂->wd (v r₁) (v r₂)
lemma zn.ext {p:ℕ} {σ₁ σ₂:zn p} (h:σ₁.v=σ₂.v):σ₁=σ₂:=by
 cases σ₁;cases σ₂;simp_all
noncomputable instance {p:ℕ}:Fintype (zn p) :=Fintype.ofInjective (fun σ:zn p=>σ.v) (fun _ _ h=>zn.ext h)
def zu {p:ℕ} (g:Equiv.Perm (Fin p)) (σ:zn p):zn p where
 v r:=permAct g (σ.v r)
 card_eq r:=σ.card_eq r
 mono r₁ r₂ h:=(σ.mono r₁ r₂ h).permAct g
def zj {p:ℕ} (v:Fin p->z2 p):Matrix (Fin p) (Fin p) ℝ :=fun r c=>if r.val=0 then 1 else (za (v r) c:ℝ)
lemma zdi {p:ℕ} (g:Equiv.Perm (Fin p)) (v:Fin p->z2 p) :
 zj (fun r=>permAct g (v r))=(zj v).submatrix id g.symm:=by
 ext r c;simp only[zj,Matrix.submatrix_apply,id_eq]
 split_ifs
 . rfl
 . rw[qp]
lemma zc0 {p:ℕ} (g:Equiv.Perm (Fin p)) (v:Fin p->z2 p) :
 (zj (fun r=>permAct g (v r))).det=(Equiv.Perm.sign g:ℝ)*(zj v).det:=by
 rw[zdi,Matrix.det_permute']
 have hs:Equiv.Perm.sign g.symm=Equiv.Perm.sign g:=by
  change Equiv.Perm.sign g⁻¹=Equiv.Perm.sign g;rw[map_inv]
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> rw[h] <;> rfl
 rw[hs]
lemma qt {p:ℕ} [NeZero p] (v:z2 p) {k:ℕ} (hk:k≤ v.2.card) :
 ∃ i:Fin p,za v i=k:=by
 have hp:0< p:=NeZero.pos p
 have hcard:v.2.card≤ p - 1:=by
  calc v.2.card≤ (Finset.univ:Finset (Fin (p - 1))).card:=Finset.card_le_univ _
    _ = p - 1:=Fintype.card_fin _
 by_cases hk0:k=0
 . subst hk0
   refine ⟨v.1 ⟨0,hp⟩,?_⟩
   simp[za]
 . have hcard_pos:0< v.2.card:=by omega
   have hp2:2≤ p:=by omega
   let L:=v.2.sort (·≤ ·);have hL_len:L.length=v.2.card:=Finset.length_sort _;have hL_le:L.Pairwise (·≤ ·):=Finset.pairwise_sort _ _;have hL_nodup:L.Nodup:=Finset.sort_nodup _ _
   have hL_sorted:L.Pairwise (·< ·) :=(hL_le.and hL_nodup).imp fun h=>lt_of_le_of_ne h.1 h.2
   let c:=L[k - 1]'(by omega)
   have hc_mem:c∈v.2:=(Finset.mem_sort (·≤ ·)).mp (List.getElem_mem _)
   refine ⟨v.1 ⟨c.val+1,by omega⟩,?_⟩
   have hfilt:v.2.filter (fun d:Fin (p - 1)=>d.val< c.val+1) =
    (L.take k).toFinset:=by
    ext d;simp only[mem_filter,List.mem_toFinset]
    constructor
    . intro ⟨hdS,hdlt⟩
      have hdL:d∈L:=(Finset.mem_sort (·≤ ·)).mpr hdS;obtain ⟨idx,hidx,hdeq⟩:=List.getElem_of_mem hdL
      have hidx_lt:idx< k:=by
       by_contra! hge
       have hgt:k - 1< idx:=by omega
       have hclt:c< L[idx]'hidx:=List.pairwise_iff_getElem.mp hL_sorted (k - 1) idx (by omega) hidx hgt
       rw[hdeq] at hclt
       have:c.val< d.val:=hclt
       omega
      exact List.mem_take_iff_getElem.mpr ⟨idx,by omega,hdeq⟩
    . intro hd
      obtain ⟨idx,hidx,hdeq⟩:=List.mem_take_iff_getElem.mp hd
      have hidx_len:idx< L.length:=by omega
      have hdS:d∈v.2:=(Finset.mem_sort (·≤ ·)).mp (hdeq ▸ List.getElem_mem hidx_len)
      refine ⟨hdS,?_⟩
      by_cases heq:idx=k - 1
      . subst heq;rw[← hdeq];omega
      . have hlt:idx< k - 1:=by omega
        have hdlt:L[idx]'hidx_len< c:=List.pairwise_iff_getElem.mp hL_sorted idx (k - 1) hidx_len (by omega) hlt
        rw[hdeq] at hdlt
        have:d.val< c.val:=hdlt
        omega
   simp only[za,Equiv.symm_apply_apply];rw[hfilt,List.toFinset_card_of_nodup (Finset.sort_nodup _ _).take,List.length_take,Finset.length_sort];omega
lemma zaa {p:ℕ} [NeZero p] {v₁ v₂:z2 p}
 (hle:wd v₁ v₂) (hcard:v₂.2.card=v₁.2.card+1) :
 ∃ a b:Fin p,za v₁ a=za v₁ b/\za v₂ a+1=za v₂ b ∧
  ∀ i:Fin p,
   za v₂ i =
    if za v₁ i< za v₁ a then za v₁ i
    else if za v₁ a< za v₁ i then za v₁ i+1
    else if za v₂ i≤ za v₂ a then za v₁ a
    else za v₁ a+1:=by
 let r:=v₁.2.card+1
 have hex2:∀ m≤ r,∃ i:Fin p,za v₂ i=m:=fun m hm =>
  qt v₂ (by omega)
 choose rep hrep using hex2
 let f:ℕ->ℕ:=fun m=>if h:m≤ r then za v₁ (rep m h) else 0
 have hf_val:∀ i:Fin p,za v₁ i=f (za v₂ i):=by
  intro i
  have hle_i:za v₂ i≤ r:=(z0 v₂ i).trans (by omega)
  dsimp[f];rw[dif_pos hle_i];exact hle.blockIdx_eq_of_eq (hrep (za v₂ i) hle_i).symm
 have hf_mono:∀ m₁ m₂,m₁≤ m₂->m₂≤ r->f m₁≤ f m₂:=by
  intro m₁ m₂ h12 h2r;dsimp[f];rw[dif_pos (h12.trans h2r),dif_pos h2r]
  exact hle.blockIdx_le (by rw[hrep m₁ (h12.trans h2r),hrep m₂ h2r];exact h12)
 have hf_surj:∀ k≤ v₁.2.card,∃ m≤ r,f m=k:=by
  intro k hk;obtain ⟨i,hi⟩:=qt v₁ hk
  exact ⟨za v₂ i,(z0 v₂ i).trans (by omega),by rw[← hf_val i,hi]⟩
 have hf_zero:f 0=0:=by
  obtain ⟨m,hm,hm0⟩:=hf_surj 0 (Nat.zero_le _)
  have:=hf_mono 0 m (Nat.zero_le m) hm
  omega
 have hf_top:f r=v₁.2.card:=by
  obtain ⟨m,hm,hmr⟩:=hf_surj v₁.2.card le_rfl;have h1:=hf_mono m r hm le_rfl
  have h2:f r≤ v₁.2.card:=by
   dsimp[f];rw[dif_pos le_rfl];exact z0 v₁ _
  omega
 have hf_step:∀ m< r,f (m+1)≤ f m+1:=by
  intro m hm
  by_contra! hgt
  obtain ⟨k,hk_le,hfk⟩:=hf_surj (f m+1) (by
   have h1:f (m+1)≤ v₁.2.card:=by
    dsimp[f];rw[dif_pos (by omega)];exact z0 v₁ _
   omega)
  rcases le_or_gt k m with hkm | hkm
  . have:=hf_mono k m hkm (by omega);omega
  . have:=hf_mono (m+1) k (by omega) hk_le;omega
 have hsum_steps:∑ m∈Finset.range r,(f (m+1) - f m)=r - 1:=by
  have htele:∀ n≤ r,∑ m∈Finset.range n,(f (m+1) - f m)=f n - f 0:=by
   intro n hn;induction n with
   | zero=>simp
   | succ n ih =>
    rw[sum_range_succ,ih (by omega)]
    have h1:=hf_mono 0 n (Nat.zero_le _) (by omega)
    have h2:=hf_mono n (n+1) (Nat.le_succ _) hn;omega
  rw[htele r le_rfl,hf_top,hf_zero];omega
 have hex_m0:∃ m₀< r,f (m₀+1)=f m₀:=by
  by_contra! hall
  have hge1:∀ m∈Finset.range r,1≤ f (m+1) - f m:=by
   intro m hm;have hmr:m< r:=Finset.mem_range.mp hm
   have h1:=hf_mono m (m+1) (Nat.le_succ _) (by omega)
   have h2:=hall m hmr;omega
  have hge:=sum_le_sum hge1;simp only[sum_const,Finset.card_range,smul_eq_mul,mul_one] at hge;omega
 obtain ⟨m₀,hm₀,hfm0⟩:=hex_m0
 have hother:∀ m< r,m≠ m₀->f (m+1)=f m+1:=by
  intro m hm hne
  by_contra hne1
  have h1:=hf_mono m (m+1) (Nat.le_succ _) (by omega)
  have h2:=hf_step m hm
  have h0:f (m+1) - f m=0:=by omega
  have h0':f (m₀+1) - f m₀=0:=by omega
  have hle_sum:∑ j∈Finset.range r,(f (j+1) - f j) ≤
   ∑ j∈(Finset.range r).erase m |>.erase m₀,1:=by
   have hsplit:∑ j∈Finset.range r,(f (j+1) - f j) =
    ∑ j∈((Finset.range r).erase m).erase m₀,(f (j+1) - f j):=by
    have h1e:=Finset.add_sum_erase (Finset.range r) (fun j=>f (j+1) - f j)
     (Finset.mem_range.mpr hm)
    have hm0_in:m₀∈(Finset.range r).erase m :=Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_range.mpr hm₀⟩
    have h2e:=Finset.add_sum_erase ((Finset.range r).erase m) (fun j=>f (j+1) - f j) hm0_in
    omega
   rw[hsplit]
   exact sum_le_sum fun j hj=>by
    have hjr:j< r:=Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))
    have:=hf_step j hjr;omega
  have hcard_er:(((Finset.range r).erase m).erase m₀).card=r - 2:=by
   have hm0_in:m₀∈(Finset.range r).erase m :=Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_range.mpr hm₀⟩;rw[Finset.card_erase_of_mem hm0_in,Finset.card_erase_of_mem (Finset.mem_range.mpr hm),Finset.card_range];omega
  simp only[sum_const,smul_eq_mul,mul_one,hcard_er] at hle_sum;omega
 have hf_formula:∀ m≤ r,f m=if m≤ m₀ then m else m - 1:=by
  intro m hm;induction m with
  | zero=>simp[hf_zero]
  | succ m ih =>
   have ih':=ih (by omega)
   by_cases hlt:m< m₀
   . rw[hother m (by omega) (by omega),ih',if_pos (by omega),if_pos (by omega)]
   . by_cases heq:m=m₀
     . subst heq
       rw[hfm0,ih',if_pos le_rfl,if_neg (by omega)];omega
     . rw[hother m (by omega) heq,ih',if_neg (by omega),if_neg (by omega)];omega
 refine ⟨rep m₀ (by omega),rep (m₀+1) (by omega),?_,?_,?_⟩
 . rw[hf_val,hf_val,hrep m₀ (by omega),hrep (m₀+1) (by omega),hfm0]
 . rw[hrep m₀ (by omega),hrep (m₀+1) (by omega)]
 . intro i
   have hfi:=hf_val i
   have hle_i:za v₂ i≤ r:=(z0 v₂ i).trans (by omega)
   rw[hf_formula (za v₂ i) hle_i] at hfi
   have hfa:za v₁ (rep m₀ (by omega))=m₀:=by
    rw[hf_val,hrep m₀ (by omega),hf_formula m₀ (by omega),if_pos le_rfl]
   have hba:za v₂ (rep m₀ (by omega))=m₀:=hrep m₀ (by omega)
   rw[hfa,hba]
   by_cases h1:za v₂ i< m₀
   . rw[if_pos (by omega:za v₂ i≤ m₀)] at hfi
     rw[if_pos (by omega)]
     omega
   . by_cases h2:za v₂ i=m₀
     . rw[if_pos (by omega:za v₂ i≤ m₀)] at hfi
       rw[if_neg (by omega),if_neg (by omega),if_pos (by omega)]
       exact h2
     . by_cases h3:za v₂ i=m₀+1
       . rw[if_neg (by omega:¬ za v₂ i≤ m₀)] at hfi
         rw[if_neg (by omega),if_neg (by omega),if_neg (by omega)]
         exact h3
       . rw[if_neg (by omega:¬ za v₂ i≤ m₀)] at hfi
         rw[if_neg (by omega),if_pos (by omega)]
         omega
lemma q9 {p:ℕ} [NeZero p] (σ:zn p) :
 (zj σ.v).det≠ 0:=by
 intro hdet0
 have hdetT:(zj σ.v)ᵀ.det=0:=by rwa[Matrix.det_transpose]
 obtain ⟨c,hcne,hcmul⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
 have hcol:∀ j:Fin p,∑ r:Fin p,c r*zj σ.v r j=0:=fun j=>by
  have h:=congrFun hcmul j;simpa[Matrix.mulVec,dotProduct,mul_comm] using h
 have hr0_ex:∃ r₀:Fin p,c r₀≠ 0:=Function.ne_iff.mp hcne;obtain ⟨r₀,hr₀⟩:=hr0_ex
 have hc_pos:∀ k:ℕ,∀ r:Fin p,p - k≤ r.val->1≤ r.val->c r=0:=by
  intro k;induction k with
  | zero=>intro r hr _;omega
  | succ k ih =>
   intro r hr hr1
   by_cases hgt:p - k≤ r.val
   . exact ih r hgt hr1
   . have hreq:r.val=p - (k+1):=by omega
     let r_prev:Fin p:=⟨r.val - 1,by omega⟩
     have hstep_le:wd (σ.v r_prev) (σ.v r):=σ.mono r_prev r (by change r.val - 1≤ r.val;omega)
     have hstep_card:(σ.v r).2.card=(σ.v r_prev).2.card+1:=by
      rw[σ.card_eq r,σ.card_eq r_prev];change r.val=r.val - 1+1;omega
     obtain ⟨a,b,hab_eq,hab_step,_⟩:=zaa hstep_le hstep_card
     have hdiff:∑ s:Fin p,c s*(zj σ.v s b - zj σ.v s a)=0:=by
      have:=congrArg₂ (· - ·) (hcol b) (hcol a)
      simpa only [← sum_sub_distrib,← mul_sub,sub_self] using this
     have hterm:∀ s:Fin p,s≠ r->c s*(zj σ.v s b - zj σ.v s a)=0:=by
      intro s hsne
      by_cases hslt:s.val< r.val
      . have hs_le:s≤ r_prev:=by change s.val≤ r.val - 1;omega
        have heq_ab:zj σ.v s b=zj σ.v s a:=by
         simp only[zj]
         split_ifs
         . rfl
         . exact congrArg Nat.cast ((σ.mono s r_prev hs_le).blockIdx_eq_of_eq hab_eq).symm
        rw[heq_ab,sub_self,mul_zero]
      . have hs_gt:r.val< s.val:=by omega
        have hcs0:c s=0:=ih s (by omega) (by omega)
        rw[hcs0,zero_mul]
     rw[sum_eq_single r (fun s _ hsne=>hterm s hsne) (fun h=>(h (Finset.mem_univ r)).elim)] at hdiff
     have haug_diff:zj σ.v r b - zj σ.v r a=1:=by
      simp only[zj,show r.val≠ 0 by omega,↓reduceIte]
      have:(za (σ.v r) b:ℝ)=(za (σ.v r) a:ℝ)+1:=by exact_mod_cast hab_step.symm
      linarith
     rw[haug_diff,mul_one] at hdiff;exact hdiff
 have hc_all_pos:∀ r:Fin p,1≤ r.val->c r=0:=fun r hr1=>hc_pos p r (by omega) hr1
 have hc0:c ⟨0,NeZero.pos p⟩=0:=by
  have h0:=hcol ⟨0,NeZero.pos p⟩;rw[sum_eq_single ⟨0,NeZero.pos p⟩] at h0
  . simpa[zj] using h0
  . intro s _ hsne
    have hs1:1≤ s.val:=by
     by_contra! h
     exact hsne (Fin.ext (by change s.val=0;omega))
    rw[hc_all_pos s hs1,zero_mul]
  . intro h;exact (h (Finset.mem_univ _)).elim
 by_cases hr0z:r₀.val=0
 . have:r₀=⟨0,NeZero.pos p⟩:=Fin.ext hr0z
   exact hr₀ (this ▸ hc0)
 . exact hr₀ (hc_all_pos r₀ (by omega))
noncomputable def zy {p:ℕ} (σ:zn p):ℤ :=
 if 0< (zj σ.v).det then 1 else -1
lemma q3 {p:ℕ} {σ:zn p} (h:0< (zj σ.v).det) :
 zy σ=1:=if_pos h
lemma q4 {p:ℕ} {σ:zn p} (h:(zj σ.v).det< 0) :
 zy σ=-1:=if_neg (not_lt_of_gt h)
lemma wn {p:ℕ} [NeZero p] {σ₁ σ₂:zn p}
 (hsum:(zj σ₁.v).det+(zj σ₂.v).det=0) :
 zy σ₁+zy σ₂=0:=by
 have hne1:=q9 σ₁
 rcases lt_or_gt_of_ne hne1 with hneg | hpos
 . have hpos2:0< (zj σ₂.v).det:=by linarith
   rw[q4 hneg,q3 hpos2];norm_num
 . have hneg2:(zj σ₂.v).det< 0:=by linarith
   rw[q3 hpos,q4 hneg2];norm_num
lemma zbp {p:ℕ} [NeZero p] (g:Equiv.Perm (Fin p)) (σ:zn p) :
 zy (zu g σ)=(Equiv.Perm.sign g:ℤ)*zy σ:=by
 have hdet:(zj (zu g σ).v).det=(Equiv.Perm.sign g:ℝ)*(zj σ.v).det :=zc0 g σ.v;have hne:=q9 σ
 rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hg | hg
 . rw[hg] at hdet ⊢
   simp only[Units.val_one,Int.cast_one,one_mul] at hdet ⊢;simp[zy,hdet]
 . rw[hg] at hdet ⊢
   simp only[Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_mul,one_mul] at hdet ⊢
   rcases lt_or_gt_of_ne hne with hneg | hpos
   . rw[q4 hneg,q3 (by linarith)];norm_num
   . rw[q3 hpos,q4 (by linarith)]
noncomputable def zbz {p:ℕ} (score:Fin p->ℕ) (hinj:Function.Injective score) :
 Equiv.Perm (Fin p):=by
 let r:Fin p->Fin p:=fun i =>
  ⟨(Finset.univ.filter fun j=>score j< score i).card,by
   have hss:Finset.univ.filter (fun j=>score j< score i) ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,fun h=>by
     have:i∈Finset.univ.filter (fun j=>score j< score i):=h.symm ▸ Finset.mem_univ i
     exact lt_irrefl _ (mem_filter.mp this).2⟩
   simpa using Finset.card_lt_card hss⟩
 have hr_mono:∀ i j:Fin p,score i< score j->(r i).val< (r j).val:=fun i j hij=>by
  dsimp only[r]
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk=>by
   exact mem_filter.mpr ⟨Finset.mem_univ k,(mem_filter.mp hk).2.trans hij⟩,
   fun heq=>by
    have hi:i∈Finset.univ.filter (fun k=>score k< score j) :=mem_filter.mpr ⟨Finset.mem_univ i,hij⟩
    rw[← heq] at hi
    exact lt_irrefl _ (mem_filter.mp hi).2⟩
 have hr_inj:Function.Injective r:=fun i j hij=>by
  by_contra hne
  rcases lt_or_gt_of_ne (fun h=>hne (hinj h)) with hlt | hgt
  . exact (hr_mono i j hlt).ne (congrArg Fin.val hij)
  . exact (hr_mono j i hgt).ne (congrArg Fin.val hij).symm
 exact (Equiv.ofBijective r (Finite.injective_iff_bijective.mp hr_inj)).symm
lemma wx {p:ℕ} (score:Fin p->ℕ) (hinj:Function.Injective score)
 (i j:Fin p) :
 ((zbz score hinj).symm i).val< ((zbz score hinj).symm j).val ↔ score i< score j:=by
 have hmono:∀ a b:Fin p,score a< score b->
  ((zbz score hinj).symm a).val< ((zbz score hinj).symm b).val:=fun a b hab=>by
  show (Finset.univ.filter fun k=>score k< score a).card <
   (Finset.univ.filter fun k=>score k< score b).card
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk=>by
   exact mem_filter.mpr ⟨Finset.mem_univ k,(mem_filter.mp hk).2.trans hab⟩,
   fun heq=>by
    have ha:a∈Finset.univ.filter (fun k=>score k< score b) :=mem_filter.mpr ⟨Finset.mem_univ a,hab⟩
    rw[← heq] at ha
    exact lt_irrefl _ (mem_filter.mp ha).2⟩
 constructor
 . intro hlt
   by_contra! hge
   rcases eq_or_lt_of_le hge with heq | hgt
   . rw[hinj heq] at hlt;exact lt_irrefl _ hlt
   . exact lt_asymm hlt (hmono j i hgt)
 . exact hmono i j
lemma z8 (n k:ℕ) (hk:k≤ n) :
 ((Finset.univ:Finset (Fin n)).filter fun c:Fin n=>c.val< k).card=k:=by
 conv_rhs=>rw[← Finset.card_range k]
 refine Finset.card_bij (fun c _ => c.val) ?_ ?_ ?_
 . intro c hc;exact Finset.mem_range.mpr (mem_filter.mp hc).2
 . intro a _ b _ h;exact Fin.ext h
 . intro m hm
   have hmk:m< k:=Finset.mem_range.mp hm
   exact ⟨⟨m,by omega⟩,mem_filter.mpr ⟨Finset.mem_univ _,hmk⟩,rfl⟩
lemma q7 {p:ℕ} (π:Equiv.Perm (Fin p)) (i:Fin p) :
 za (π,Finset.univ) i=(π.symm i).val:=by
 simp only[za]
 exact z8 (p - 1) (π.symm i).val (by omega)
lemma w9 {p:ℕ} {v_prev v₁ v₂:z2 p}
 (h1:wd v_prev v₁) (h2:wd v_prev v₂)
 (hb:∀ i:Fin p,za v₁ i=za v₂ i):v₁=v₂:=by
 have hord:∀ i j:Fin p,(v₁.1.symm i).val< (v₁.1.symm j).val ↔
  (v₂.1.symm i).val< (v₂.1.symm j).val:=by
  have hdir:∀ (u w:z2 p),wd v_prev u->wd v_prev w->
   (∀ i,za u i=za w i)->
   ∀ i j,(u.1.symm i).val< (u.1.symm j).val->(w.1.symm i).val< (w.1.symm j).val:=by
   intro u w hu hw hbu i j hlt
   have hne:i≠ j:=fun h=>by subst h;exact lt_irrefl _ hlt
   have hle_b:za u i≤ za u j:=zbr u hlt.le
   rcases eq_or_lt_of_le hle_b with heq | hlt_b
   . have heqw:za w i=za w j:=by rw[← hbu i,← hbu j,heq]
     have hp_lt:(v_prev.1.symm i).val< (v_prev.1.symm j).val:=hu.2 i j heq hlt
     by_contra! hge
     have hgt:(w.1.symm j).val< (w.1.symm i).val :=lt_of_le_of_ne hge (fun h=>hne (w.1.symm.injective (Fin.ext h)).symm)
     exact lt_asymm hp_lt (hw.2 j i heqw.symm hgt)
   . rw[hbu i,hbu j] at hlt_b
     exact (z9 w).mp hlt_b |>.1
  intro i j
  exact ⟨hdir v₁ v₂ h1 h2 hb i j,hdir v₂ v₁ h2 h1 (fun k=>(hb k).symm) i j⟩
 have hperm:v₁.1=v₂.1:=by
  have hsymm:v₁.1.symm=v₂.1.symm:=by
   ext i
   have hcard:∀ (π:Equiv.Perm (Fin p)),
    (π.symm i).val=(Finset.univ.filter fun j:Fin p=>(π.symm j).val< (π.symm i).val).card:=by
    intro π
    conv_lhs=>rw[← z8 p (π.symm i).val (by omega)]
    refine Finset.card_bij (fun k _ => π k) ?_ ?_ ?_
    . intro k hk
      exact mem_filter.mpr ⟨Finset.mem_univ _,by simpa using (mem_filter.mp hk).2⟩
    . intro a _ b _ h;exact π.injective h
    . intro j hj
      exact ⟨π.symm j,mem_filter.mpr ⟨Finset.mem_univ _,(mem_filter.mp hj).2⟩,by simp⟩
   rw[hcard v₁.1,hcard v₂.1]
   congr 1;ext j;simp only[mem_filter,Finset.mem_univ,true_and,hord]
  exact Equiv.symm_bijective.injective hsymm
 have hcuts:v₁.2=v₂.2:=by
  ext c
  have hmem:∀ (v:z2 p),c∈v.2 ↔
   za v (v.1 ⟨c.val,by omega⟩)< za v (v.1 ⟨c.val+1,by omega⟩):=by
   intro v;rw[z9];simp only[Equiv.symm_apply_apply]
   constructor
   . intro hc;exact ⟨by omega,c,hc,le_rfl,by omega⟩
   . rintro ⟨_,d,hd,h1d,h2d⟩
     have:d=c:=Fin.ext (by omega)
     rwa[← this]
  rw[hmem v₁,hmem v₂,hperm,hb,hb]
 exact Prod.ext hperm hcuts
noncomputable def zan {p:ℕ} [NeZero p] (v_prev v_next:z2 p)
 (g:ℕ->ℕ):z2 p :=
 let score:Fin p->ℕ:=fun i=>g (za v_next i)*p+(v_prev.1.symm i).val
 have hinj:Function.Injective score:=fun i j hij=>by
  dsimp[score] at hij;have hi:(v_prev.1.symm i).val< p:=(v_prev.1.symm i).isLt;have hj:(v_prev.1.symm j).val< p:=(v_prev.1.symm j).isLt
  have hmod:(v_prev.1.symm i).val=(v_prev.1.symm j).val:=by
   have h1:=congrArg (· % p) hij;simp only[Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at h1;exact h1
  exact v_prev.1.symm.injective (Fin.ext hmod)
 let π:=zbz score hinj
 let C:Finset (Fin (p - 1)):=Finset.univ.filter fun c =>
  g (za v_next (π ⟨c.val,by omega⟩))< g (za v_next (π ⟨c.val+1,by omega⟩))
 (π,C)
lemma zbq {p:ℕ} [NeZero p] {v_prev v_next:z2 p} {m:ℕ}
 (hle_pn:wd v_prev v_next)
 (hcard_n:v_next.2.card=m+1)
 (f g:ℕ->ℕ)
 (hf_eq:∀ i:Fin p,za v_prev i=f (za v_next i))
 (hg_mono:∀ a b,a≤ b->b≤ m+1->g a≤ g b)
 (_hg_zero:g 0=0)
 (hg_top:g (m+1)=m)
 (hg_surj:∀ y≤ m,∃ t≤ m+1,g t=y)
 (hfg:∀ a b,a≤ m+1->b≤ m+1->g a=g b->f a=f b) :
 let v:=zan v_prev v_next g
 (∀ i:Fin p,za v i=g (za v_next i)) ∧
 v.2.card=m/\wd v_prev v/\wd v v_next:=by
 dsimp only[zan]
 set score:Fin p->ℕ:=fun i=>g (za v_next i)*p+(v_prev.1.symm i).val
 have hinj:Function.Injective score:=fun i j hij=>by
  have hi:(v_prev.1.symm i).val< p:=(v_prev.1.symm i).isLt;have hj:(v_prev.1.symm j).val< p:=(v_prev.1.symm j).isLt
  have hmod:(v_prev.1.symm i).val=(v_prev.1.symm j).val:=by
   have h1:=congrArg (· % p) hij;simp only[score,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at h1;exact h1
  exact v_prev.1.symm.injective (Fin.ext hmod)
 set π:=zbz score hinj
 set C:Finset (Fin (p - 1)):=Finset.univ.filter fun c =>
  g (za v_next (π ⟨c.val,by omega⟩))< g (za v_next (π ⟨c.val+1,by omega⟩))
 have hscore_lt:∀ i j:Fin p,score i< score j ↔
  g (za v_next i)< g (za v_next j) ∨
  (g (za v_next i)=g (za v_next j)/\(v_prev.1.symm i).val< (v_prev.1.symm j).val):=by
  intro i j;have hi:(v_prev.1.symm i).val< p:=(v_prev.1.symm i).isLt;have hj:(v_prev.1.symm j).val< p:=(v_prev.1.symm j).isLt;dsimp only[score]
  constructor
  . intro h
    by_cases hlt:g (za v_next i)< g (za v_next j)
    . exact Or.inl hlt
    . by_cases hgt:g (za v_next j)< g (za v_next i)
      . nlinarith
      . have heq:g (za v_next i)=g (za v_next j):=by omega
        exact Or.inr ⟨heq,by nlinarith⟩
  . rintro (hlt | ⟨heq,hlt⟩)
    . nlinarith
    . rw[heq];omega
 let h:Fin p->ℕ:=fun k=>g (za v_next (π k))
 have hh_mono:∀ k₁ k₂:Fin p,k₁.val≤ k₂.val->h k₁≤ h k₂:=by
  intro k₁ k₂ hle
  rcases eq_or_lt_of_le hle with heq | hlt
  . rw[Fin.ext heq]
  . have hs:score (π k₁)< score (π k₂) :=(wx score hinj (π k₁) (π k₂)).mp (by simpa[π] using hlt)
    dsimp only[h]
    rcases (hscore_lt _ _).mp hs with h1 | ⟨h1,_⟩ <;> omega
 have hh_surj:∀ y≤ m,∃ k:Fin p,h k=y:=by
  intro y hy;obtain ⟨t,ht,hgt⟩:=hg_surj y hy
  obtain ⟨i,hi⟩:=qt v_next (k:=t) (by omega)
  exact ⟨π.symm i,by dsimp only[h];rw[Equiv.apply_symm_apply,hi,hgt]⟩
 have hh_le_m:∀ k:Fin p,h k≤ m:=fun k=>by
  have hle:za v_next (π k)≤ m+1:=(z0 v_next _).trans (by rw[hcard_n])
  exact (hg_mono _ _ hle le_rfl).trans_eq hg_top
 have hp_pos:0< p:=NeZero.pos p
 have hh_zero:h ⟨0,hp_pos⟩=0:=by
  obtain ⟨k,hk⟩:=hh_surj 0 (Nat.zero_le _)
  have:=hh_mono ⟨0,hp_pos⟩ k (Nat.zero_le _)
  omega
 have hh_top:h ⟨p - 1,by omega⟩=m:=by
  obtain ⟨k,hk⟩:=hh_surj m le_rfl
  have h1:=hh_mono k ⟨p - 1,by omega⟩ (by change k.val≤ p - 1;have:=k.isLt;omega)
  have h2:=hh_le_m ⟨p - 1,by omega⟩
  omega
 have hh_step:∀ c:Fin (p - 1),h ⟨c.val+1,by omega⟩≤ h ⟨c.val,by omega⟩+1:=by
  intro c
  by_contra! hgt
  obtain ⟨k,hk⟩:=hh_surj (h ⟨c.val,by omega⟩+1) (by
   have:=hh_le_m ⟨c.val+1,by omega⟩;omega)
  rcases le_or_gt k.val c.val with hkc | hkc
  . have:=hh_mono k ⟨c.val,by omega⟩ hkc;omega
  . have:=hh_mono ⟨c.val+1,by omega⟩ k (by change c.val+1≤ k.val;omega);omega
 have hh_eq_card:∀ k:Fin p,
  (C.filter fun c:Fin (p - 1)=>c.val< k.val).card=h k:=by
  intro k
  induction hk_val:k.val generalizing k with
  | zero =>
   have hk0:k=⟨0,hp_pos⟩:=Fin.ext hk_val;subst hk0;simp only[Nat.not_lt_zero,Finset.filter_false,Finset.card_empty];exact hh_zero.symm
  | succ n ih =>
   have hn_lt:n< p - 1:=by have:=k.isLt;omega
   let k':Fin p:=⟨n,by omega⟩
   let cn:Fin (p - 1):=⟨n,hn_lt⟩
   have hsplit:C.filter (fun c:Fin (p - 1)=>c.val< n+1) =
    (if cn∈C then insert cn (C.filter fun c:Fin (p - 1)=>c.val< n)
     else C.filter fun c:Fin (p - 1)=>c.val< n):=by
    split_ifs with hcn
    . ext c;simp only[mem_filter,Finset.mem_insert]
      constructor
      . intro ⟨hcC,hclt⟩
        by_cases heq:c.val=n
        . exact Or.inl (Fin.ext heq)
        . exact Or.inr ⟨hcC,by omega⟩
      . rintro (rfl | ⟨hcC,hclt⟩)
        . exact ⟨hcn,by simp[cn]⟩
        . exact ⟨hcC,by omega⟩
    . ext c;simp only[mem_filter]
      constructor
      . intro ⟨hcC,hclt⟩
        refine ⟨hcC,?_⟩
        by_contra! hge
        have:c=cn:=Fin.ext (by change c.val=n;omega)
        exact hcn (this ▸ hcC)
      . intro ⟨hcC,hclt⟩;exact ⟨hcC,by omega⟩
   have hnotmem:cn ∉ C.filter (fun c:Fin (p - 1)=>c.val< n):=by
    simp[cn]
   have hih:=ih k' rfl
   have hmono_n:=hh_mono k' k (by change n≤ k.val;omega)
   have hstep_n:h k≤ h k'+1:=by
    have:=hh_step cn
    have hk_eq:(⟨cn.val+1,by omega⟩:Fin p)=k:=Fin.ext (by simp[cn,hk_val])
    have hk'_eq:(⟨cn.val,by omega⟩:Fin p)=k':=Fin.ext (by simp[cn,k'])
    rwa[hk_eq,hk'_eq] at this
   rw[hsplit]
   split_ifs with hcn
   . rw[Finset.card_insert_of_notMem hnotmem,hih]
     have hlt_n:h k'< h k:=by
      have hmem:=(mem_filter.mp hcn).2
      have hk_eq:(⟨cn.val+1,by have:=cn.isLt;omega⟩:Fin p)=k:=Fin.ext (by simp[cn,hk_val])
      have hk'_eq:(⟨cn.val,by have:=cn.isLt;omega⟩:Fin p)=k':=Fin.ext (by simp[cn,k'])
      change h ⟨cn.val,by have:=cn.isLt;omega⟩< h ⟨cn.val+1,by have:=cn.isLt;omega⟩ at hmem
      rwa[hk_eq,hk'_eq] at hmem
     omega
   . rw[hih]
     have hle_n:h k≤ h k':=by
      by_contra! hlt_n
      apply hcn
      refine mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      have hk_eq:(⟨cn.val+1,by have:=cn.isLt;omega⟩:Fin p)=k:=Fin.ext (by simp[cn,hk_val])
      have hk'_eq:(⟨cn.val,by have:=cn.isLt;omega⟩:Fin p)=k':=Fin.ext (by simp[cn,k'])
      show h ⟨cn.val,by have:=cn.isLt;omega⟩< h ⟨cn.val+1,by have:=cn.isLt;omega⟩
      rwa[hk_eq,hk'_eq]
     omega
 have hblk:∀ i:Fin p,za (π,C) i=g (za v_next i):=by
  intro i
  change (C.filter fun c:Fin (p - 1)=>c.val< (π.symm i).val).card=_
  rw[hh_eq_card (π.symm i)];simp[h]
 have hcardC:C.card=m:=by
  have hfilt_all:C.filter (fun c:Fin (p - 1)=>c.val< (⟨p - 1,by omega⟩:Fin p).val)=C:=by
   ext c;simp only[mem_filter,and_iff_left_iff_imp];intro _;exact c.isLt
  rw[← hfilt_all,hh_eq_card ⟨p - 1,by omega⟩,hh_top]
 refine ⟨hblk,hcardC,?_,?_⟩
 ·
  refine ⟨fun i j hij=>?_,fun i j heq hlt=>?_⟩
  . rw[hblk i,hblk j]
    rw[hf_eq i,hf_eq j] at hij
    have hi_le:za v_next i≤ m+1:=(z0 v_next i).trans (by rw[hcard_n])
    have hj_le:za v_next j≤ m+1:=(z0 v_next j).trans (by rw[hcard_n])
    have hle_n:za v_next i≤ za v_next j :=(hle_pn.1 i j (by rw[hf_eq,hf_eq];exact hij)).le
    have hgle:=hg_mono _ _ hle_n hj_le
    exact lt_of_le_of_ne hgle fun heqg=>hij.ne (hfg _ _ hi_le hj_le heqg)
  . rw[hblk i,hblk j] at heq
    have hs:=(wx score hinj i j).mp hlt
    rcases (hscore_lt i j).mp hs with h1 | ⟨_,h2⟩
    . omega
    . exact h2
 ·
  refine ⟨fun i j hij=>?_,fun i j heq hlt=>?_⟩
  . rw[hblk i,hblk j] at hij
    by_contra! hge
    have hi_le:za v_next i≤ m+1:=(z0 v_next i).trans (by rw[hcard_n])
    have:=hg_mono _ _ hge hi_le
    omega
  . rw[wx score hinj i j]
    exact (hscore_lt i j).mpr (Or.inr ⟨by rw[heq],hle_pn.2 i j heq hlt⟩)
theorem zb7 {p:ℕ} (hp:p.Prime) (σ₀:zn p) (m:Fin p) :
 ((∑ σ∈Finset.univ.filter (fun σ:zn p=>∀ r:Fin p,r≠ m->σ.v r=σ₀.v r),zy σ:ℤ):ZMod p)=0:=by
 classical
 let _ : NeZero p:=⟨hp.ne_zero⟩;have hp2:2≤ p:=hp.two_le
 set S:=Finset.univ.filter (fun σ:zn p=>∀ r:Fin p,r≠ m->σ.v r=σ₀.v r)
 by_cases hm0:m.val=0
 ·
  have hmeq:m=⟨0,hp.pos⟩:=Fin.ext hm0
  have hsign_eq:∀ σ∈S,zy σ=zy σ₀:=by
   intro σ hσ;have hagree:=(mem_filter.mp hσ).2
   have haug:zj σ.v=zj σ₀.v:=by
    ext r c;simp only[zj]
    split_ifs with hr0
    . rfl
    . have hne:r≠ m:=fun h=>hr0 (h ▸ hm0)
      rw[hagree r hne]
   simp[zy,haug]
  rw[sum_congr rfl hsign_eq,sum_const,nsmul_eq_mul];let r₁:Fin p:=⟨1,hp.one_lt⟩;let v₁:=σ₀.v r₁;have hv1_card:v₁.2.card=1:=σ₀.card_eq r₁;obtain ⟨c₀,hc₀⟩:=Finset.card_eq_one.mp hv1_card;let j:ℕ:=c₀.val+1
  have hj_pos:1≤ j:=by omega
  have hj_lt:j< p:=by omega
  let B₀:Finset (Fin p):=Finset.univ.filter fun i=>(v₁.1.symm i).val< j
  have hblk1:∀ i:Fin p,za v₁ i=if (v₁.1.symm i).val< j then 0 else 1:=by
   intro i;simp only[za,hc₀]
   split_ifs with hlt
   . have hemp:({c₀}:Finset (Fin (p - 1))).filter (fun c=>c.val< (v₁.1.symm i).val)=∅:=by
      ext c;simp only[mem_filter,Finset.mem_singleton,Finset.notMem_empty,iff_false];rintro ⟨rfl,h⟩;omega
     rw[hemp,Finset.card_empty]
   . have hsing:({c₀}:Finset (Fin (p - 1))).filter (fun c=>c.val< (v₁.1.symm i).val)={c₀}:=by
      ext c;simp only[mem_filter,Finset.mem_singleton,and_iff_left_iff_imp];rintro rfl;omega
     rw[hsing,Finset.card_singleton]
  have hB0_card:B₀.card=j:=by
   rw[← z8 p j (by omega)]
   refine Finset.card_bij (fun i _ => v₁.1.symm i) ?_ ?_ ?_
   . intro i hi;exact mem_filter.mpr ⟨Finset.mem_univ _,(mem_filter.mp hi).2⟩
   . intro a _ b _ h;exact v₁.1.symm.injective h
   . intro k hk
     exact ⟨v₁.1 k,mem_filter.mpr ⟨Finset.mem_univ _,by simpa using (mem_filter.mp hk).2⟩,by simp⟩
  have hScard:S.card=Nat.choose p j:=by
   have hch:Nat.choose p j=(Finset.powersetCard j (Finset.univ:Finset (Fin p))).card:=by
    rw[Finset.card_powersetCard,card_univ,Fintype.card_fin]
   rw[hch]
   refine Finset.card_bij (fun σ _ => B₀.image (σ.v m).1.symm) ?_ ?_ ?_
   . intro σ _
     refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩
     rw[card_image_of_injective _ (σ.v m).1.symm.injective,hB0_card]
   ·
    intro σ₁ hσ₁ σ₂ hσ₂ himg;have h1_ag:=(mem_filter.mp hσ₁).2;have h2_ag:=(mem_filter.mp hσ₂).2
    have h1_c0:(σ₁.v m).2=∅:=card_eq_zero.mp (by rw[σ₁.card_eq m,hm0])
    have h2_c0:(σ₂.v m).2=∅:=card_eq_zero.mp (by rw[σ₂.card_eq m,hm0])
    have h1_v1:σ₁.v r₁=v₁:=h1_ag r₁ (by intro h;have:=congrArg Fin.val h;simp[r₁] at this;omega)
    have h2_v1:σ₂.v r₁=v₁:=h2_ag r₁ (by intro h;have:=congrArg Fin.val h;simp[r₁] at this;omega)
    have hle1:wd (σ₁.v m) v₁:=h1_v1 ▸ σ₁.mono m r₁ (by change m.val≤ 1;omega)
    have hle2:wd (σ₂.v m) v₁:=h2_v1 ▸ σ₂.mono m r₁ (by change m.val≤ 1;omega)
    set A:=B₀.image (σ₁.v m).1.symm
    have hA_card:A.card=j:=by
     rw[card_image_of_injective _ (σ₁.v m).1.symm.injective,hB0_card]
    have hAc_card:(Finset.univ \ A).card=p - j:=by
     rw[card_sdiff,Finset.inter_univ,card_univ,Fintype.card_fin,hA_card]
    have hsymm_eq:(σ₁.v m).1.symm=(σ₂.v m).1.symm:=by
     have hblock_eq:∀ (σ:zn p),wd (σ.v m) v₁->
      B₀.image (σ.v m).1.symm=A->
      ∀ i:Fin p,(σ.v m).1.symm i =
       if h:(v₁.1.symm i).val< j then
        A.orderEmbOfFin hA_card ⟨(v₁.1.symm i).val,h⟩
       else
        (Finset.univ \ A).orderEmbOfFin hAc_card ⟨(v₁.1.symm i).val - j,by omega⟩:=by
      intro σ hle hA_eq
      have h0_eq:(fun k:Fin j=>(σ.v m).1.symm (v₁.1 ⟨k.val,by omega⟩)) =
       fun k=>A.orderEmbOfFin hA_card k:=by
       let emb:Fin j ↪o Fin p :=
        OrderEmbedding.ofStrictMono (fun k=>(σ.v m).1.symm (v₁.1 ⟨k.val,by omega⟩))
         (fun a b hab=>by
          have hbi:za v₁ (v₁.1 ⟨a.val,by omega⟩)=za v₁ (v₁.1 ⟨b.val,by omega⟩):=by
           simp[hblk1,a.isLt,b.isLt]
          exact hle.2 _ _ hbi (by simpa using hab))
       have hrange:Set.range emb=(A:Set (Fin p)):=by
        ext x;simp only[Set.mem_range,Finset.mem_coe,← hA_eq,Finset.mem_image,mem_filter,Finset.mem_univ,true_and,B₀]
        constructor
        . rintro ⟨k,rfl⟩
          exact ⟨v₁.1 ⟨k.val,by omega⟩,by simp[k.isLt],rfl⟩
        . rintro ⟨i,hi,rfl⟩
          exact ⟨⟨(v₁.1.symm i).val,hi⟩,by
           change (σ.v m).1.symm (v₁.1 ⟨(v₁.1.symm i).val,by omega⟩)=(σ.v m).1.symm i
           simp⟩
       exact Finset.orderEmbOfFin_unique hA_card (fun k=>by
        have:emb k∈Set.range emb:=⟨k,rfl⟩
        rw[hrange] at this;exact this) emb.strictMono
      have h1_eq:(fun k:Fin (p - j)=>(σ.v m).1.symm (v₁.1 ⟨k.val+j,by omega⟩)) =
       fun k=>(Finset.univ \ A).orderEmbOfFin hAc_card k:=by
       let emb:Fin (p - j) ↪o Fin p :=
        OrderEmbedding.ofStrictMono (fun k=>(σ.v m).1.symm (v₁.1 ⟨k.val+j,by omega⟩))
         (fun a b hab=>by
          have hbi:za v₁ (v₁.1 ⟨a.val+j,by omega⟩) =
           za v₁ (v₁.1 ⟨b.val+j,by omega⟩):=by
           have ha:¬ a.val+j< j:=by omega
           have hb:¬ b.val+j< j:=by omega
           simp[hblk1,ha,hb]
          exact hle.2 _ _ hbi (by
           simp only[Equiv.symm_apply_apply];exact Nat.add_lt_add_right hab j))
       have hrange:Set.range emb=((Finset.univ \ A:Finset (Fin p)):Set (Fin p)):=by
        ext x;simp only[Set.mem_range,Finset.mem_coe,mem_sdiff,Finset.mem_univ,true_and,← hA_eq,Finset.mem_image,mem_filter,B₀]
        constructor
        . rintro ⟨k,rfl⟩
          rintro ⟨i,hi,hix⟩;have heq:=(σ.v m).1.symm.injective hix
          have:=congrArg (fun y=>(v₁.1.symm y).val) heq
          simp only[Equiv.symm_apply_apply] at this;omega
        . intro hx
          let i:=(σ.v m).1 x
          have hge:¬ (v₁.1.symm i).val< j:=fun hlt =>
           hx ⟨i,hlt,by simp[i]⟩
          exact ⟨⟨(v₁.1.symm i).val - j,by omega⟩,by
           have hidx:(⟨(v₁.1.symm i).val - j+j,by omega⟩:Fin p)=v₁.1.symm i :=Fin.ext (by change (v₁.1.symm i).val - j+j=(v₁.1.symm i).val;omega)
           change (σ.v m).1.symm (v₁.1 ⟨(v₁.1.symm i).val - j+j,by omega⟩)=x
           rw[hidx];simp[i]⟩
       exact Finset.orderEmbOfFin_unique hAc_card (fun k=>by
        have:emb k∈Set.range emb:=⟨k,rfl⟩
        rw[hrange] at this;exact this) emb.strictMono
      intro i
      split_ifs with hi
      . have:=congrFun h0_eq ⟨(v₁.1.symm i).val,hi⟩
        simpa using this
      . have:=congrFun h1_eq ⟨(v₁.1.symm i).val - j,by omega⟩
        have hidx:(⟨(v₁.1.symm i).val - j+j,by omega⟩:Fin p)=v₁.1.symm i :=Fin.ext (by change (v₁.1.symm i).val - j+j=(v₁.1.symm i).val;omega)
        simpa[hidx] using this
     ext i;rw[hblock_eq σ₁ hle1 rfl i,hblock_eq σ₂ hle2 himg.symm i]
    have hv0_eq:σ₁.v m=σ₂.v m :=Prod.ext (Equiv.symm_bijective.injective hsymm_eq) (by rw[h1_c0,h2_c0])
    apply zn.ext;funext r
    by_cases hr:r=m
    . subst hr;exact hv0_eq
    . rw[h1_ag r hr,h2_ag r hr]
   ·
    intro A hA;have hA_card:A.card=j:=(Finset.mem_powersetCard.mp hA).2
    have hAc_card:(Finset.univ \ A).card=p - j:=by
     rw[card_sdiff,Finset.inter_univ,card_univ,Fintype.card_fin,hA_card]
    let gA:Fin p->Fin p:=fun i =>
     if h:(v₁.1.symm i).val< j then
      A.orderEmbOfFin hA_card ⟨(v₁.1.symm i).val,h⟩
     else
      (Finset.univ \ A).orderEmbOfFin hAc_card ⟨(v₁.1.symm i).val - j,by omega⟩
    have hgA_inj:Function.Injective gA:=fun a b hab=>by
     dsimp only[gA] at hab
     split_ifs at hab with ha hb hb
     . have heq:=(A.orderEmbOfFin hA_card).injective hab
       exact v₁.1.symm.injective (Fin.ext (by simpa using congrArg Fin.val heq))
     . have h1:A.orderEmbOfFin hA_card ⟨(v₁.1.symm a).val,ha⟩∈A :=Finset.orderEmbOfFin_mem A hA_card _
       have h2:(Finset.univ \ A).orderEmbOfFin hAc_card ⟨(v₁.1.symm b).val - j,by omega⟩ ∈Finset.univ \ A:=Finset.orderEmbOfFin_mem _ hAc_card _
       rw[← hab] at h2;exact ((mem_sdiff.mp h2).2 h1).elim
     . have h1:(Finset.univ \ A).orderEmbOfFin hAc_card ⟨(v₁.1.symm a).val - j,by omega⟩ ∈Finset.univ \ A:=Finset.orderEmbOfFin_mem _ hAc_card _
       have h2:A.orderEmbOfFin hA_card ⟨(v₁.1.symm b).val,hb⟩∈A :=Finset.orderEmbOfFin_mem A hA_card _;rw[hab] at h1;exact ((mem_sdiff.mp h1).2 h2).elim
     . have heq:=((Finset.univ \ A).orderEmbOfFin hAc_card).injective hab
       have hval:=congrArg Fin.val heq
       dsimp at hval
       exact v₁.1.symm.injective (Fin.ext (by omega))
    let π₀:Equiv.Perm (Fin p) :=(Equiv.ofBijective gA (Finite.injective_iff_bijective.mp hgA_inj)).symm
    have hle01:wd (π₀,∅) v₁:=by
     refine ⟨fun i k hik=>by simp[zbl] at hik,fun i k heq hlt=>?_⟩
     change (gA i).val< (gA k).val;rw[hblk1 i,hblk1 k] at heq;dsimp only[gA]
     by_cases hi:(v₁.1.symm i).val< j
     . have hk:(v₁.1.symm k).val< j:=by
        by_contra hk;simp[hi,hk] at heq
       rw[dif_pos hi,dif_pos hk]
       exact (A.orderEmbOfFin hA_card).strictMono (by exact hlt)
     . have hk:¬ (v₁.1.symm k).val< j:=by
        intro hk;simp[hi,hk] at heq
       rw[dif_neg hi,dif_neg hk]
       exact ((Finset.univ \ A).orderEmbOfFin hAc_card).strictMono (by
        change (v₁.1.symm i).val - j< (v₁.1.symm k).val - j;omega)
    let σ:zn p:={
     v:=fun r=>if r=m then (π₀,∅) else σ₀.v r
     card_eq:=fun r=>by
      split_ifs with hr
      . subst hr;simp[hm0]
      . exact σ₀.card_eq r
     mono:=fun a b hab=>by
      split_ifs with ha hb hb
      . exact wd.refl _
      . have hb1:r₁≤ b:=by
         change 1≤ b.val
         have:b.val≠ 0:=fun h=>hb (Fin.ext (by omega))
         omega
        exact hle01.trans (σ₀.mono r₁ b hb1)
      . exfalso;apply ha;exact Fin.ext (by have:a.val≤ b.val:=hab;omega)
      . exact σ₀.mono a b hab
    }
    refine ⟨σ,mem_filter.mpr ⟨Finset.mem_univ _,fun r hr=>by simp[σ,hr]⟩,?_⟩
    ext x;simp only[Finset.mem_image,mem_filter,Finset.mem_univ,true_and,B₀]
    constructor
    . rintro ⟨i,hi,rfl⟩
      have hsymm:(σ.v m).1.symm i=gA i:=by simp[σ,π₀]
      rw[hsymm];dsimp only[gA];rw[dif_pos hi];exact Finset.orderEmbOfFin_mem A hA_card _
    . intro hx
      obtain ⟨k,rfl⟩:∃ k:Fin j,A.orderEmbOfFin hA_card k=x:=by
       have hmem:x∈Set.range (A.orderEmbOfFin hA_card):=by
        rw[Finset.range_orderEmbOfFin];exact hx
       exact hmem
      refine ⟨v₁.1 ⟨k.val,by omega⟩,by simp[k.isLt],?_⟩
      have hsymm:(σ.v m).1.symm (v₁.1 ⟨k.val,by omega⟩)=gA (v₁.1 ⟨k.val,by omega⟩):=by
       simp[σ,π₀]
      rw[hsymm];dsimp only[gA]
      have hlt:(v₁.1.symm (v₁.1 ⟨k.val,by omega⟩)).val< j:=by simp[k.isLt]
      rw[dif_pos hlt]
      congr 1;exact Fin.ext (by simp)
  rw[hScard];push_cast
  have hdvd:p ∣ Nat.choose p j:=hp.dvd_choose_self (by omega) hj_lt
  have hz:((Nat.choose p j:ℕ):ZMod p)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr hdvd;rw[hz,zero_mul]
 . by_cases hmtop:m.val=p - 1
   ·
    suffices hzero:(∑ σ∈S,zy σ:ℤ)=0 by rw[hzero,Int.cast_zero]
    let r_prev:Fin p:=⟨p - 2,by omega⟩
    let v_prev:=σ₀.v r_prev;have hcard_prev:v_prev.2.card=p - 2:=σ₀.card_eq r_prev
    have hsdiff_card:(Finset.univ \ v_prev.2).card=1:=by
     rw[card_sdiff,Finset.inter_univ,card_univ,Fintype.card_fin,hcard_prev];omega
    obtain ⟨c₀,hc₀⟩:=Finset.card_eq_one.mp hsdiff_card
    have hmem_prev:∀ c:Fin (p - 1),c∈v_prev.2 ↔ c≠ c₀:=fun c=>by
     have h1:c∈Finset.univ \ v_prev.2 ↔ c=c₀:=by rw[hc₀,Finset.mem_singleton]
     rw[mem_sdiff] at h1;simp only[Finset.mem_univ,true_and] at h1;tauto
    let a:Fin p:=v_prev.1 ⟨c₀.val,by omega⟩
    let b:Fin p:=v_prev.1 ⟨c₀.val+1,by omega⟩
    have hab_ne:a≠ b:=fun h=>by
     have:=congrArg Fin.val (v_prev.1.injective h)
     dsimp at this;omega
    have hblk_prev_ab:za v_prev a=za v_prev b:=by
     simp only[za,a,b,Equiv.symm_apply_apply]
     congr 1;ext c;simp only[mem_filter,hmem_prev]
     constructor <;> rintro ⟨hne,hlt⟩ <;> refine ⟨hne,?_⟩
     . omega
     . have:c.val≠ c₀.val:=fun h=>hne (Fin.ext h)
       omega
    let sw:Equiv.Perm (Fin p):=Equiv.swap a b
    have hblk_prev_sw:∀ i:Fin p,za v_prev (sw i)=za v_prev i:=by
     intro i
     by_cases hi:i=a
     . subst hi;simp[sw,hblk_prev_ab]
     . by_cases hib:i=b
       . subst hib;simp[sw,hblk_prev_ab]
       . simp[sw,Equiv.swap_apply_of_ne_of_ne hi hib]
    let Φ:∀ σ:zn p,σ∈S->zn p:=fun σ hσ=>{
     v:=fun r=>if r=m then (sw*(σ.v m).1,Finset.univ) else σ.v r
     card_eq:=fun r=>by
      split_ifs with hr
      . subst hr;simp[hmtop]
      . exact σ.card_eq r
     mono:=fun r₁ r₂ h12=>by
      split_ifs with h1 h2 h2
      . exact wd.refl _
      . exfalso;apply h2;exact Fin.ext (by have:r₁.val≤ r₂.val:=h12;omega)
      . have hr1_le:r₁≤ r_prev:=by
         change r₁.val≤ p - 2
         have:r₁.val≠ p - 1:=fun h=>h1 (Fin.ext (by omega))
         omega
        have hσ_prev:σ.v r_prev=v_prev :=(mem_filter.mp hσ).2 r_prev (by intro h;have:=congrArg Fin.val h;simp[r_prev] at this;omega)
        have hσm_univ:(σ.v m).2=Finset.univ:=Finset.eq_univ_of_card _ (by
         rw[σ.card_eq m,Fintype.card_fin,hmtop])
        have hprev_m:wd v_prev (σ.v m) :=hσ_prev ▸ σ.mono r_prev m (by change p - 2≤ m.val;omega)
        have hprev_sw:wd v_prev (sw*(σ.v m).1,Finset.univ):=by
         refine ⟨fun i j hij=>?_,fun i j heq hlt=>?_⟩
         . rw[q7,q7]
           have h1':za v_prev (sw i)< za v_prev (sw j):=by
            rw[hblk_prev_sw,hblk_prev_sw];exact hij
           have h2':=hprev_m.1 (sw i) (sw j) h1';rw[show σ.v m=((σ.v m).1,Finset.univ) from Prod.ext rfl hσm_univ,q7,q7] at h2';simpa[qi',sw] using h2'
         . rw[q7,q7] at heq
           have:=((sw*(σ.v m).1).symm.injective (Fin.ext heq))
           subst this;exact (lt_irrefl _ hlt).elim
        exact (hσ_prev ▸ σ.mono r₁ r_prev hr1_le).trans hprev_sw
      . exact σ.mono r₁ r₂ h12
    }
    have hΦ_mem:∀ σ (hσ:σ∈S),Φ σ hσ∈S:=fun σ hσ =>
     mem_filter.mpr ⟨Finset.mem_univ _,fun r hr=>by
      dsimp only[Φ];rw[if_neg hr];exact (mem_filter.mp hσ).2 r hr⟩
    have hΦ_invol:∀ σ (hσ:σ∈S),Φ (Φ σ hσ) (hΦ_mem σ hσ)=σ:=fun σ hσ=>by
     apply zn.ext;funext r
     dsimp only[Φ]
     by_cases hr:r=m
     . subst hr
       simp only[↓reduceIte]
       have hσr_univ:(σ.v r).2=Finset.univ:=Finset.eq_univ_of_card _ (by
        rw[σ.card_eq r,Fintype.card_fin,hmtop])
       have hsw2:sw*(sw*(σ.v r).1)=(σ.v r).1:=by
        rw[← mul_assoc];simp[sw]
       exact Prod.ext hsw2 hσr_univ.symm
     . simp[hr]
    have hΦ_sign:∀ σ (hσ:σ∈S),-zy σ=zy (Φ σ hσ):=fun σ hσ=>by
     have haug_sw:zj (Φ σ hσ).v=(zj σ.v).submatrix id sw:=by
      ext r c;simp only[zj,Matrix.submatrix_apply,id_eq,Φ]
      by_cases hr0:r.val=0
      . simp[hr0]
      . simp only[hr0,↓reduceIte]
        by_cases hrm:r=m
        . subst hrm
          simp only[↓reduceIte]
          have hσm_univ:(σ.v r).2=Finset.univ:=Finset.eq_univ_of_card _ (by
           rw[σ.card_eq r,Fintype.card_fin,hmtop])
          rw[q7,show σ.v r=((σ.v r).1,Finset.univ) from Prod.ext rfl hσm_univ,q7];simp[qi',sw]
        . simp only[hrm,↓reduceIte]
          have hr_le:r≤ r_prev:=by
           change r.val≤ p - 2
           have:r.val≠ p - 1:=fun h=>hrm (Fin.ext (by omega))
           omega
          have hσ_prev:σ.v r_prev=v_prev :=(mem_filter.mp hσ).2 r_prev (by intro h;have:=congrArg Fin.val h;simp[r_prev] at this;omega)
          have hble:wd (σ.v r) v_prev:=hσ_prev ▸ σ.mono r r_prev hr_le;have hab_r:za (σ.v r) a=za (σ.v r) b :=hble.blockIdx_eq_of_eq hblk_prev_ab
          have hsw_r:za (σ.v r) (sw c)=za (σ.v r) c:=by
           by_cases hc:c=a
           . subst hc;simp[sw,hab_r]
           . by_cases hcb:c=b
             . subst hcb;simp[sw,hab_r]
             . simp[sw,Equiv.swap_apply_of_ne_of_ne hc hcb]
          rw[hsw_r]
     have hdet_sum:(zj σ.v).det+(zj (Φ σ hσ).v).det=0:=by
      rw[haug_sw,Matrix.det_permute',Equiv.Perm.sign_swap hab_ne]
      simp
     linarith [wn hdet_sum]
    have hneg_sum:∑ σ∈S,(-zy σ)=∑ σ∈S,zy σ:=by
     refine sum_bij (fun σ hσ=>Φ σ hσ) hΦ_mem ?_ ?_ hΦ_sign
     . intro σ₁ h₁ σ₂ h₂ heq
       have h1:=hΦ_invol σ₁ h₁;have h2:=hΦ_invol σ₂ h₂
       have h3:Φ (Φ σ₁ h₁) (hΦ_mem σ₁ h₁)=Φ (Φ σ₂ h₂) (hΦ_mem σ₂ h₂):=by
        apply zn.ext;funext r
        change (if r=m then (sw*((Φ σ₁ h₁).v m).1,Finset.univ) else (Φ σ₁ h₁).v r) =(if r=m then (sw*((Φ σ₂ h₂).v m).1,Finset.univ) else (Φ σ₂ h₂).v r);rw[heq]
       exact h1 ▸ h2 ▸ h3
     . intro τ hτ
       exact ⟨Φ τ hτ,hΦ_mem τ hτ,hΦ_invol τ hτ⟩
    rw[sum_neg_distrib] at hneg_sum;omega
   ·
    suffices hzero:(∑ σ∈S,zy σ:ℤ)=0 by rw[hzero,Int.cast_zero]
    have hm1:1≤ m.val:=by omega
    have hmlt:m.val+1< p:=by omega
    let r_prev:Fin p:=⟨m.val - 1,by omega⟩
    let r_next:Fin p:=⟨m.val+1,by omega⟩
    let v_prev:=σ₀.v r_prev;let v_next:=σ₀.v r_next;have hcard_p:v_prev.2.card=m.val - 1:=σ₀.card_eq r_prev;have hcard_n:v_next.2.card=m.val+1:=σ₀.card_eq r_next
    have hle_pn:wd v_prev v_next:=σ₀.mono r_prev r_next (by change m.val - 1≤ m.val+1;omega)
    have hex_n:∀ t≤ m.val+1,∃ i:Fin p,za v_next i=t:=fun t ht =>
     qt v_next (by omega)
    choose rep hrep using hex_n
    let f:ℕ->ℕ:=fun t=>if h:t≤ m.val+1 then za v_prev (rep t h) else 0
    have hf_eq:∀ i:Fin p,za v_prev i=f (za v_next i):=fun i=>by
     have hle_i:za v_next i≤ m.val+1:=(z0 v_next i).trans (by omega)
     dsimp only[f];rw[dif_pos hle_i];exact hle_pn.blockIdx_eq_of_eq (hrep _ hle_i).symm
    have hf_mono:∀ a b,a≤ b->b≤ m.val+1->f a≤ f b:=fun a b hab hb=>by
     dsimp only[f];rw[dif_pos (hab.trans hb),dif_pos hb]
     exact hle_pn.blockIdx_le (by rw[hrep a (hab.trans hb),hrep b hb];exact hab)
    have hf_surj:∀ y≤ m.val - 1,∃ t≤ m.val+1,f t=y:=fun y hy=>by
     obtain ⟨i,hi⟩:=qt v_prev (k:=y) (by rw[hcard_p];exact hy)
     exact ⟨za v_next i,(z0 v_next i).trans (by rw[hcard_n]),by rw[← hf_eq i,hi]⟩
    have hf_le:∀ t≤ m.val+1,f t≤ m.val - 1:=fun t ht=>by
     dsimp only[f];rw[dif_pos ht];exact (z0 v_prev _).trans (by omega)
    have hf_zero:f 0=0:=by
     obtain ⟨t,ht,hft⟩:=hf_surj 0 (Nat.zero_le _)
     have:=hf_mono 0 t (Nat.zero_le _) ht;omega
    have hf_top:f (m.val+1)=m.val - 1:=by
     obtain ⟨t,ht,hft⟩:=hf_surj (m.val - 1) le_rfl;have h1:=hf_mono t (m.val+1) ht le_rfl;have h2:=hf_le (m.val+1) le_rfl;omega
    have hf_step:∀ t≤ m.val,f (t+1)≤ f t+1:=fun t ht=>by
     by_contra! hgt
     obtain ⟨k,hk,hfk⟩:=hf_surj (f t+1) (by have:=hf_le (t+1) (by omega);omega)
     rcases le_or_gt k t with hkt | hkt
     . have:=hf_mono k t hkt (by omega);omega
     . have:=hf_mono (t+1) k (by omega) hk;omega
    let Z:Finset ℕ:=(Finset.range (m.val+1)).filter fun t=>f (t+1)=f t
    have htele:∀ n≤ m.val+1,∑ t∈Finset.range n,(f (t+1) - f t)=f n - f 0:=by
     intro n hn;induction n with
     | zero=>simp
     | succ n ih =>
      rw[sum_range_succ,ih (by omega)]
      have h1:=hf_mono 0 n (Nat.zero_le _) (by omega)
      have h2:=hf_mono n (n+1) (Nat.le_succ _) hn;omega
    have hsum_f:∑ t∈Finset.range (m.val+1),(f (t+1) - f t)=m.val - 1:=by
     rw[htele (m.val+1) le_rfl,hf_top,hf_zero];omega
    have hsum_card:∑ t∈Finset.range (m.val+1),(f (t+1) - f t) =
     ((Finset.range (m.val+1)) \ Z).card:=by
     rw[Finset.card_eq_sum_ones,← Finset.sum_filter_add_sum_filter_not (Finset.range (m.val+1))
      (fun t=>f (t+1)=f t)]
     have h0:∑ t∈(Finset.range (m.val+1)).filter (fun t=>f (t+1)=f t),
      (f (t+1) - f t)=0:=sum_eq_zero fun t ht=>by
      have:=(mem_filter.mp ht).2;omega
     rw[h0,zero_add]
     have hsdiff:(Finset.range (m.val+1)) \ Z =
      (Finset.range (m.val+1)).filter (fun t=>¬ f (t+1)=f t):=by
      ext t;simp only[mem_sdiff,mem_filter,Z];tauto
     rw[hsdiff]
     exact sum_congr rfl fun t ht=>by
      have htr:=Finset.mem_range.mp (mem_filter.mp ht).1;have hne:=(mem_filter.mp ht).2
      have h1:=hf_mono t (t+1) (Nat.le_succ _) (by omega)
      have h2:=hf_step t (by omega)
      omega
    have hZ_sub:Z⊆Finset.range (m.val+1):=Finset.filter_subset _ _
    have hZ_card:Z.card=2:=by
     have hs:((Finset.range (m.val+1)) \ Z).card=(Finset.range (m.val+1)).card - Z.card:=by
      rw[card_sdiff,Finset.inter_eq_left.mpr hZ_sub]
     rw[Finset.card_range] at hs
     have hleZ:Z.card≤ m.val+1:=(Finset.card_le_card hZ_sub).trans (by simp)
     omega
    obtain ⟨u₁,u₂,hu_ne,hZ_eq⟩:=Finset.card_eq_two.mp hZ_card;let k₁:=min u₁ u₂;let k₂:=max u₁ u₂
    have hk_lt:k₁< k₂:=by
     dsimp[k₁,k₂];rcases lt_or_gt_of_ne hu_ne with h | h <;> omega
    have hZ_k:Z={k₁,k₂}:=by
     rw[hZ_eq];dsimp[k₁,k₂]
     rcases le_total u₁ u₂ with h | h
     . rw[min_eq_left h,max_eq_right h]
     . rw[min_eq_right h,max_eq_left h,Finset.pair_comm]
    have hk1_mem:k₁∈Z:=by rw[hZ_k];simp
    have hk2_mem:k₂∈Z:=by rw[hZ_k];simp
    have hk2_le:k₂≤ m.val:=by
     have:=Finset.mem_range.mp (mem_filter.mp hk2_mem).1;omega
    have hf_flat:∀ t≤ m.val,f (t+1)=f t ↔ t=k₁\/t=k₂:=fun t ht=>by
     have:t∈Z ↔ t=k₁\/t=k₂:=by rw[hZ_k,Finset.mem_insert,Finset.mem_singleton]
     simpa[Z,mem_filter,Finset.mem_range,show t< m.val+1 by omega] using this
    have hf_formula:∀ t≤ m.val+1,
     f t=if t≤ k₁ then t else if t≤ k₂ then t - 1 else t - 2:=by
     intro t ht;induction t with
     | zero=>simp[hf_zero]
     | succ t ih =>
      have ih':=ih (by omega)
      by_cases h1:t=k₁
      . have hflat:=(hf_flat t (by omega)).mpr (Or.inl h1)
        rw[hflat,ih',if_pos (by omega),if_neg (by omega),if_pos (by omega)];omega
      . by_cases h2:t=k₂
        . have hflat:=(hf_flat t (by omega)).mpr (Or.inr h2)
          rw[hflat,ih',if_neg (by omega),if_pos (by omega),if_neg (by omega),if_neg (by omega)];omega
        . have hne:f (t+1)≠ f t:=fun h=>by
           rcases (hf_flat t (by omega)).mp h with rfl | rfl <;> contradiction
          have h1m:=hf_mono t (t+1) (Nat.le_succ _) ht
          have h2s:=hf_step t (by omega)
          have hinc:f (t+1)=f t+1:=by omega
          rw[hinc,ih']
          split_ifs <;> omega
    let g₁:ℕ->ℕ:=fun t=>if t≤ k₁ then t else t - 1
    let g₂:ℕ->ℕ:=fun t=>if t≤ k₂ then t else t - 1
    have hg_sum:∀ t≤ m.val+1,g₁ t+g₂ t=f t+t:=fun t ht=>by
     rw[hf_formula t ht];dsimp only[g₁,g₂];split_ifs <;> omega
    have hspec:∀ k≤ m.val,(f (k+1)=f k)->
     let g:=fun t=>if t≤ k then t else t - 1
     let v:=zan v_prev v_next g
     (∀ i:Fin p,za v i=g (za v_next i)) ∧
     v.2.card=m.val/\wd v_prev v/\wd v v_next:=by
     intro k hk hfk
     dsimp only
     refine zbq hle_pn hcard_n f (fun t=>if t≤ k then t else t - 1) hf_eq ?_ ?_ ?_ ?_ ?_
     . intro a b hab _;split_ifs <;> omega
     . simp
     . rw[if_neg (by omega)];omega
     . intro y hy
       by_cases hyk:y≤ k
       . exact ⟨y,by omega,by rw[if_pos hyk]⟩
       . exact ⟨y+1,by omega,by rw[if_neg (by omega)];omega⟩
     . intro a b ha hb hgab
       split_ifs at hgab with ha' hb' hb'
       . subst hgab;rfl
       . have hab:a=k/\b=k+1:=by omega
         rw[hab.1,hab.2,hfk]
       . have hab:b=k/\a=k+1:=by omega
         rw[hab.1,hab.2,hfk]
       . have hab:a=b:=by omega
         rw[hab]
    have hs1:=hspec k₁ (by omega) ((hf_flat k₁ (by omega)).mpr (Or.inl rfl))
    have hs2:=hspec k₂ hk2_le ((hf_flat k₂ hk2_le).mpr (Or.inr rfl))
    let mkChain:∀ (v:z2 p),v.2.card=m.val->wd v_prev v->wd v v_next->zn p :=
     fun v hvc h1 h2=>{
      v:=fun r=>if r=m then v else σ₀.v r
      card_eq:=fun r=>by
       by_cases hr:r=m
       . subst hr;simp[hvc]
       . simp[hr,σ₀.card_eq r]
      mono:=fun a b hab=>by
       split_ifs with ha hb hb
       . exact wd.refl _
       . have hb_ge:r_next≤ b:=by
          change m.val+1≤ b.val
          have:a.val≤ b.val:=hab
          have:b.val≠ m.val:=fun h=>hb (Fin.ext h)
          rw[ha] at *;omega
         exact h2.trans (σ₀.mono r_next b hb_ge)
       . have ha_le:a≤ r_prev:=by
          change a.val≤ m.val - 1
          have:a.val≤ b.val:=hab
          have:a.val≠ m.val:=fun h=>ha (Fin.ext h)
          rw[hb] at *;omega
         exact (σ₀.mono a r_prev ha_le).trans h1
       . exact σ₀.mono a b hab
     }
    let σ₁:=mkChain (zan v_prev v_next g₁) hs1.2.1 hs1.2.2.1 hs1.2.2.2;let σ₂:=mkChain (zan v_prev v_next g₂) hs2.2.1 hs2.2.2.1 hs2.2.2.2
    have hσ1_mem:σ₁∈S:=mem_filter.mpr ⟨Finset.mem_univ _,fun r hr=>by simp[σ₁,mkChain,hr]⟩
    have hσ2_mem:σ₂∈S:=mem_filter.mpr ⟨Finset.mem_univ _,fun r hr=>by simp[σ₂,mkChain,hr]⟩
    have hσ12_ne:σ₁≠ σ₂:=fun heq=>by
     obtain ⟨i,hi⟩:=qt v_next (show k₁+1≤ v_next.2.card by omega)
     have hv_eq:σ₁.v m=σ₂.v m:=congrArg (fun σ:zn p=>σ.v m) heq
     have hb_eq:=congrArg (fun v=>za v i) hv_eq
     simp only[σ₁,σ₂,mkChain,↓reduceIte] at hb_eq;rw[hs1.1 i,hs2.1 i,hi] at hb_eq;dsimp only[g₁,g₂] at hb_eq
     rw[if_neg (by omega),if_pos (by omega)] at hb_eq
     omega
    have hS_eq:S={σ₁,σ₂}:=by
     ext σ;simp only[Finset.mem_insert,Finset.mem_singleton]
     constructor
     . intro hσ
       have hag:=(mem_filter.mp hσ).2
       have hσ_p:σ.v r_prev=v_prev:=hag r_prev (by intro h;have:=congrArg Fin.val h;simp[r_prev] at this;omega)
       have hσ_n:σ.v r_next=v_next:=hag r_next (by intro h;have:=congrArg Fin.val h;simp[r_next] at this)
       have hle_pm:wd v_prev (σ.v m):=hσ_p ▸ σ.mono r_prev m (by change m.val - 1≤ m.val;omega)
       have hle_mn:wd (σ.v m) v_next:=hσ_n ▸ σ.mono m r_next (by change m.val≤ m.val+1;omega)
       have hcard_mn:v_next.2.card=(σ.v m).2.card+1:=by rw[hcard_n,σ.card_eq m]
       obtain ⟨a,b,hab_m,hab_n,hform⟩:=zaa hle_mn hcard_mn
       set k:=za v_next a
       have ha_eq:za (σ.v m) a=k:=by
        have:=hform a
        rw[if_neg (lt_irrefl _),if_neg (lt_irrefl _),if_pos le_rfl] at this;exact this.symm
       have hk_le:k≤ m.val:=by
        have:=z0 v_next b;omega
       have hfk:f (k+1)=f k:=by
        have h1:=hf_eq a;have h2:=hf_eq b;have hab_p:za v_prev a=za v_prev b:=hle_pm.blockIdx_eq_of_eq hab_m;rw[hab_n,← h2,← hab_p,h1]
       have hblk_m:∀ i:Fin p,za (σ.v m) i=if za v_next i≤ k then za v_next i else za v_next i - 1:=by
        intro i;have hi:=hform i;rw[ha_eq] at hi
        split_ifs at hi with h1 h2 h3
        . rw[if_pos (by omega)];omega
        . rw[if_neg (by omega)];omega
        . rw[if_pos (by omega)];omega
        . rw[if_neg (by omega)];omega
       rcases (hf_flat k hk_le).mp hfk with hk_eq | hk_eq
       . left
         have hv_eq:σ.v m=σ₁.v m:=w9 hle_pm (by simpa[σ₁,mkChain] using hs1.2.2.1)
          (fun i=>by simp only[σ₁,mkChain,↓reduceIte,hs1.1 i,hblk_m i,g₁,hk_eq])
         apply zn.ext;funext r
         by_cases hr:r=m
         . subst hr;exact hv_eq
         . rw[hag r hr];simp[σ₁,mkChain,hr]
       . right
         have hv_eq:σ.v m=σ₂.v m:=w9 hle_pm (by simpa[σ₂,mkChain] using hs2.2.2.1)
          (fun i=>by simp only[σ₂,mkChain,↓reduceIte,hs2.1 i,hblk_m i,g₂,hk_eq])
         apply zn.ext;funext r
         by_cases hr:r=m
         . subst hr;exact hv_eq
         . rw[hag r hr];simp[σ₂,mkChain,hr]
     . rintro (rfl | rfl)
       . exact hσ1_mem
       . exact hσ2_mem
    rw[hS_eq,sum_pair hσ12_ne]
    apply wn
    have hupd2:zj σ₂.v=(zj σ₁.v).updateRow m (zj σ₂.v m):=by
     ext r c
     by_cases hr:r=m
     . subst hr;simp
     . simp only[Matrix.updateRow_ne hr,zj]
       split_ifs
       . rfl
       . simp[σ₁,σ₂,mkChain,hr]
    have hupd1:zj σ₁.v=(zj σ₁.v).updateRow m (zj σ₁.v m):=by
     simp
    conv_lhs=>rw[hupd1,hupd2]
    rw[← Matrix.det_updateRow_add]
    have hrow_sum:∀ c:Fin p,(zj σ₁.v m+zj σ₂.v m) c =
     (za v_prev c:ℝ)+(za v_next c:ℝ):=fun c=>by
     simp only[Pi.add_apply,zj,show m.val≠ 0 by omega,↓reduceIte,σ₁,σ₂,mkChain]
     rw[hs1.1 c,hs2.1 c,hf_eq c]
     have hle_c:za v_next c≤ m.val+1:=(z0 v_next c).trans (by omega)
     exact_mod_cast hg_sum (za v_next c) hle_c
    by_cases hm_eq1:m.val=1
    . have hprev_empty:v_prev.2=∅:=card_eq_zero.mp (by rw[hcard_p];omega)
      have hrn_ne:r_next≠ m:=fun h=>by have:=congrArg Fin.val h;simp[r_next] at this
      have hrow_eq:zj σ₁.v m+zj σ₂.v m=zj σ₁.v r_next:=by
       ext c;rw[hrow_sum c]
       have hbp0:za v_prev c=0:=by simp[za,hprev_empty]
       simp only[hbp0,Nat.cast_zero,zero_add,zj,show r_next.val≠ 0 by simp[r_next],↓reduceIte]
       simp[σ₁,mkChain,hrn_ne,v_next]
      rw[hrow_eq]
      exact Matrix.det_zero_of_row_eq hrn_ne.symm
       (by ext c;simp[Matrix.updateRow_self,Matrix.updateRow_ne hrn_ne])
    . have hrp_ne:r_prev≠ m:=fun h=>by have:=congrArg Fin.val h;simp[r_prev] at this;omega
      have hrn_ne:r_next≠ m:=fun h=>by have:=congrArg Fin.val h;simp[r_next] at this
      have hrow_eq:zj σ₁.v m+zj σ₂.v m=zj σ₁.v r_prev+zj σ₁.v r_next:=by
       ext c;rw[hrow_sum c]
       simp only[Pi.add_apply,zj,show r_prev.val≠ 0 by simp[r_prev];omega,show r_next.val≠ 0 by simp[r_next],↓reduceIte,σ₁,mkChain,hrp_ne,hrn_ne,v_prev,v_next]
      rw[hrow_eq,Matrix.det_updateRow_add]
      have hz1:((zj σ₁.v).updateRow m (zj σ₁.v r_prev)).det=0 :=Matrix.det_zero_of_row_eq hrp_ne.symm (by ext c;simp[Matrix.updateRow_self,Matrix.updateRow_ne hrp_ne])
      have hz2:((zj σ₁.v).updateRow m (zj σ₁.v r_next)).det=0 :=Matrix.det_zero_of_row_eq hrn_ne.symm (by ext c;simp[Matrix.updateRow_self,Matrix.updateRow_ne hrn_ne])
      rw[hz1,hz2,add_zero]
def zz {p:ℕ} (g:Equiv.Perm (Fin p)) (u:Fin p->ℝ):Fin p->ℝ :=fun j=>u (g.symm j)
lemma zdh {p:ℕ} (g₁ g₂:Equiv.Perm (Fin p)) (u:Fin p->ℝ) :
 zz (g₁*g₂) u=zz g₁ (zz g₂ u):=by
 ext j;simp[zz,qi']
lemma zcc {p:ℕ} (u:Fin p->ℝ):zz 1 u=u:=by
 ext j;rfl
lemma permActVec_add {p:ℕ} (g:Equiv.Perm (Fin p)) (u v:Fin p->ℝ) :
 zz g (u+v)=zz g u+zz g v:=rfl
lemma zdg {p:ℕ} (g:Equiv.Perm (Fin p)) (u:Fin p->ℝ) :
 zz g (-u)=-zz g u:=rfl
lemma za3 {p:ℕ} (g:Equiv.Perm (Fin p)) (a:ℝ) (u:Fin p->ℝ) :
 zz g (a•u)=a•zz g u:=rfl
lemma zbb {p:ℕ} {ι:Type*} (s:Finset ι) (g:Equiv.Perm (Fin p))
 (u:ι->Fin p->ℝ) :
 zz g (∑ k∈s,u k)=∑ k∈s,zz g (u k):=by
 ext j;simp[zz,Finset.sum_apply]
lemma q5 {p:ℕ} [NeZero p] {M:Type*} [AddCommMonoid M] (f:Fin p->M) :
 ∑ r:Fin p,f r=f ⟨0,NeZero.pos p⟩+∑ r:Fin (p - 1),f ⟨r.val+1,by omega⟩:=by
 have hp:p=(p - 1)+1:=by have:=NeZero.pos p;omega
 let e:Fin ((p - 1)+1) ≃ Fin p:=finCongr hp.symm;rw[← Equiv.sum_comp e f,Fin.sum_univ_succ]
 congr 1
def ze (p:ℕ):zn p where
 v r:=(1,Finset.univ.filter fun c:Fin (p - 1)=>c.val< r.val)
 card_eq r:=z8 (p - 1) r.val (by omega)
 mono r₁ r₂ h12:=by
  have hblk:∀ (r i:Fin p),za (1,Finset.univ.filter fun c:Fin (p - 1)=>c.val< r.val) i =
   min i.val r.val:=fun r i=>by
   have h1:((1:Equiv.Perm (Fin p)).symm i).val=i.val:=rfl;simp only[za,h1]
   have hfilt:(Finset.univ.filter fun c:Fin (p - 1)=>c.val< r.val).filter
    (fun c:Fin (p - 1)=>c.val< i.val) =
    Finset.univ.filter fun c:Fin (p - 1)=>c.val< min i.val r.val:=by
    ext c;simp only[mem_filter,Finset.mem_univ,true_and,lt_min_iff];tauto
   rw[hfilt]
   exact z8 (p - 1) (min i.val r.val) (by omega)
  refine ⟨fun i j hij=>?_,fun i j _ hlt=>hlt⟩
  rw[hblk,hblk] at hij ⊢
  have:r₁.val≤ r₂.val:=h12
  omega
lemma zcr {p:ℕ} (r i:Fin p) :
 za ((ze p).v r) i=min i.val r.val:=by
 have h1:((1:Equiv.Perm (Fin p)).symm i).val=i.val:=rfl;simp only[ze,za,h1]
 have hfilt:(Finset.univ.filter fun c:Fin (p - 1)=>c.val< r.val).filter
  (fun c:Fin (p - 1)=>c.val< i.val) =
  Finset.univ.filter fun c:Fin (p - 1)=>c.val< min i.val r.val:=by
  ext c;simp only[mem_filter,Finset.mem_univ,true_and,lt_min_iff];tauto
 rw[hfilt]
 exact z8 (p - 1) (min i.val r.val) (by omega)
noncomputable def zaz {p:ℕ} (v:z2 p):Fin p->ℝ :=fun i=>(za v i:ℝ) - (∑ j:Fin p,(za v j:ℝ))/(p:ℝ)
lemma zcv {p:ℕ} (g:Equiv.Perm (Fin p)) (v:z2 p) :
 zaz (permAct g v)=zz g (zaz v):=by
 ext i;simp only[zaz,zz,qp]
 congr 2
 exact Equiv.sum_comp g.symm (fun j:Fin p=>(za v j:ℝ))
lemma zcg {p:ℕ} [NeZero p] (v:z2 p) :
 ∑ i:Fin p,zaz v i=0:=by
 simp only[zaz,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];have hp:(p:ℝ)≠ 0:=Nat.cast_ne_zero.mpr (NeZero.ne p)
 field_simp [hp]
 ring
noncomputable def w0 {p:ℕ} (c:Fin (p - 1)->ℝ):Fin p->ℝ :=∑ r:Fin (p - 1),c r•zaz ((ze p).v ⟨r.val+1,by omega⟩)
lemma zdr {p:ℕ} [NeZero p] (c:Fin (p - 1)->ℝ) :
 ∑ i:Fin p,w0 c i=0:=by
 simp only[w0,Finset.sum_apply,Pi.smul_apply,smul_eq_mul];rw[sum_comm]
 exact sum_eq_zero fun r _ => by
  rw[← mul_sum,zcg,mul_zero]
lemma zdt {p:ℕ} (c:Fin (p - 1)->ℝ) (i:Fin (p - 1)) :
 w0 c ⟨i.val+1,by omega⟩ - w0 c ⟨i.val,by omega⟩ =∑ r∈Finset.univ.filter (fun r:Fin (p - 1)=>i.val≤ r.val),c r:=by
 simp only[w0,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← sum_sub_distrib,← mul_sub];rw[sum_filter]
 refine sum_congr rfl fun r _ => ?_
 simp only[zaz,sub_sub_sub_cancel_right,zcr]
 split_ifs with hir
 . have h1:min (i.val+1) (r.val+1)=i.val+1:=by omega
   have h2:min i.val (r.val+1)=i.val:=by omega
   rw[h1,h2];push_cast;ring
 . have h1:min (i.val+1) (r.val+1)=r.val+1:=by omega
   have h2:min i.val (r.val+1)=r.val+1:=by omega
   rw[h1,h2,sub_self,mul_zero]
noncomputable def zs {p:ℕ} (c:Fin (p - 1)->ℝ) (v:z2 p):Fin p->ℝ :=
 if v.2=∅ then -zz v.1 (w0 c) else zaz v
lemma zav {p:ℕ} (c:Fin (p - 1)->ℝ) (g:Equiv.Perm (Fin p)) (v:z2 p) :
 zs c (permAct g v)=zz g (zs c v):=by
 unfold zs
 by_cases h:v.2=∅
 . simp only[permAct,h,↓reduceIte]
   rw[zdg,zdh]
 . simp only[permAct,h,↓reduceIte]
   exact zcv g v
lemma zbn {p:ℕ} [NeZero p] (c:Fin (p - 1)->ℝ) (v:z2 p) :
 ∑ i:Fin p,zs c v i=0:=by
 simp only[zs]
 split_ifs
 . simp only[Pi.neg_apply,sum_neg_distrib,zz]
   rw[Equiv.sum_comp v.1.symm (w0 c),zdr,neg_zero]
 . exact zcg v
theorem zbt {p:ℕ} [NeZero p] (hp2:2≤ p) (c:Fin (p - 1)->ℝ)
 (hc:∀ r:Fin (p - 1),0< c r) (σ:zn p) (lam:Fin p->ℝ)
 (hlam_nn:∀ r:Fin p,0≤ lam r) (hlam_sum:∑ r:Fin p,lam r=1) :
 (∑ r:Fin p,lam r•zs c (σ.v r)=0) ↔
  (∃ π:Equiv.Perm (Fin p),σ=zu π (ze p)) ∧
  lam ⟨0,NeZero.pos p⟩=(1+∑ r:Fin (p - 1),c r)⁻¹ ∧
  ∀ r:Fin (p - 1),lam ⟨r.val+1,by omega⟩=c r/(1+∑ s:Fin (p - 1),c s):=by
 have hS_pos:0< 1+∑ r:Fin (p - 1),c r:=by
  have:0≤ ∑ r:Fin (p - 1),c r:=sum_nonneg fun r _ => (hc r).le
  linarith
 constructor
 . intro hzero
   let r0:Fin p:=⟨0,NeZero.pos p⟩;let π:Equiv.Perm (Fin p):=(σ.v r0).1;let σ':zn p:=zu π.symm σ
   have hσ'0_perm:(σ'.v r0).1=1:=by
    show π⁻¹*π=1;exact inv_mul_cancel π
   have hσ'0_emp:(σ'.v r0).2=∅:=card_eq_zero.mp (σ'.card_eq r0)
   have hzero':∑ r:Fin p,lam r•zs c (σ'.v r)=0:=by
    have h1:∑ r:Fin p,lam r•zs c (σ'.v r) =
     zz π.symm (∑ r:Fin p,lam r•zs c (σ.v r)):=by
     rw[zbb]
     refine sum_congr rfl fun r _ => ?_
     rw[za3,← zav];rfl
    rw[h1,hzero];ext j;simp[zz]
   have hsplit:∑ r:Fin (p - 1),lam ⟨r.val+1,by omega⟩•zaz (σ'.v ⟨r.val+1,by omega⟩) =
    lam r0•w0 c:=by
    have hsplit_sum:∑ r:Fin p,lam r•zs c (σ'.v r) =
     lam r0•zs c (σ'.v r0) +
     ∑ r:Fin (p - 1),lam ⟨r.val+1,by omega⟩•zs c (σ'.v ⟨r.val+1,by omega⟩) :=
     q5 _
    rw[hsplit_sum] at hzero'
    have ht0:zs c (σ'.v r0)=-w0 c:=by
     simp[zs,hσ'0_emp,hσ'0_perm,zcc]
    have htpos:∀ r:Fin (p - 1),zs c (σ'.v ⟨r.val+1,by omega⟩) =
     zaz (σ'.v ⟨r.val+1,by omega⟩):=fun r=>by
     have hne:(σ'.v ⟨r.val+1,by omega⟩).2≠ ∅:=fun h=>by
      have:=σ'.card_eq ⟨r.val+1,by omega⟩
      rw[h,Finset.card_empty] at this;exact Nat.succ_ne_zero r.val this.symm
     simp[zs,hne]
    rw[ht0] at hzero'
    have hzero'':-(lam r0•w0 c) +
     ∑ r:Fin (p - 1),lam ⟨r.val+1,by omega⟩•zaz (σ'.v ⟨r.val+1,by omega⟩)=0:=by
     simpa[htpos] using hzero'
    exact eq_of_sub_eq_zero (by simpa[sub_eq_add_neg,add_comm] using hzero'')
   have hlam0_pos:0< lam r0:=by
    by_contra! hle0
    have hlam0:lam r0=0:=le_antisymm hle0 (hlam_nn r0);rw[hlam0,zero_smul] at hsplit
    let mu:ℝ:=∑ r:Fin (p - 1),lam ⟨r.val+1,by omega⟩*((∑ j:Fin p,(za (σ'.v ⟨r.val+1,by omega⟩) j:ℝ))/(p:ℝ))
    let coef:Fin p->ℝ:=fun r=>if r.val=0 then -mu else lam r
    have hlin:(zj σ'.v)ᵀ.mulVec coef=0:=by
     ext j;simp only[Matrix.mulVec,dotProduct,Matrix.transpose_apply,Pi.zero_apply];rw[q5]
     have h0:zj σ'.v ⟨0,NeZero.pos p⟩ j*coef ⟨0,NeZero.pos p⟩=-mu:=by
      simp[zj,coef]
     have hrest:∑ r:Fin (p - 1),zj σ'.v ⟨r.val+1,by omega⟩ j*coef ⟨r.val+1,by omega⟩ =
      ∑ r:Fin (p - 1),lam ⟨r.val+1,by omega⟩*(za (σ'.v ⟨r.val+1,by omega⟩) j:ℝ):=by
      refine sum_congr rfl fun r _ => ?_
      simp only[zj,coef,Nat.succ_ne_zero,↓reduceIte,mul_comm]
     rw[h0,hrest];have hj:=congrFun hsplit j;simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,zaz,Pi.zero_apply] at hj;simp only[mul_sub,sum_sub_distrib] at hj;linarith
    have hdetT:(zj σ'.v)ᵀ.det≠ 0:=by
     rw[Matrix.det_transpose];exact q9 σ'
    have hcoef0:coef=0:=by
     by_contra hcne
     exact hdetT (Matrix.exists_mulVec_eq_zero_iff.mp ⟨coef,hcne,hlin⟩)
    have hsum0:∑ r:Fin p,lam r=0:=sum_eq_zero fun r _ => by
     by_cases hr0:r.val=0
     . have:r=r0:=Fin.ext hr0;rw[this,hlam0]
     . have:=congrFun hcoef0 r
       simp only[coef,hr0,↓reduceIte,Pi.zero_apply] at this;exact this
    linarith
   let u:Fin p->ℝ:=fun j =>
    ∑ r:Fin (p - 1),lam ⟨r.val+1,by omega⟩*(za (σ'.v ⟨r.val+1,by omega⟩) j:ℝ)
   have hu_diff:∀ i j:Fin p,u j - u i=lam r0*(w0 c j - w0 c i):=fun i j=>by
    have hi:=congrFun hsplit i;have hj:=congrFun hsplit j;simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,zaz] at hi hj;have hsub:=congrArg₂ (· - ·) hj hi;simp only[← sum_sub_distrib,← mul_sub,sub_sub_sub_cancel_right] at hsub;simpa only [u,← sum_sub_distrib,← mul_sub] using hsub
   have hw0_strict:∀ i j:Fin p,i.val< j.val->w0 c i< w0 c j:=by
    have hstep:∀ k:Fin (p - 1),w0 c ⟨k.val,by omega⟩< w0 c ⟨k.val+1,by omega⟩:=fun k=>by
     have hdiff:=zdt c k
     have hpos:0< ∑ r∈Finset.univ.filter (fun r:Fin (p - 1)=>k.val≤ r.val),c r :=sum_pos (fun r _ => hc r) ⟨k,mem_filter.mpr ⟨Finset.mem_univ k,le_rfl⟩⟩
     linarith
    intro i j hij
    induction hj:j.val generalizing j with
    | zero=>omega
    | succ n ih =>
     have hn_lt:n< p - 1:=by have:=j.isLt;omega
     by_cases hin:i.val=n
     . have hst:=hstep ⟨n,hn_lt⟩
       have hi_eq:i=⟨n,by omega⟩:=Fin.ext hin
       have hj_eq:j=⟨n+1,by omega⟩:=Fin.ext hj
       simpa[hi_eq,hj_eq] using hst
     . have h1:=ih ⟨n,by omega⟩ (by change i.val< n;omega) rfl
       have hst:=hstep ⟨n,hn_lt⟩
       have hj_eq:j=⟨n+1,by omega⟩:=Fin.ext hj
       exact h1.trans (by simpa[hj_eq] using hst)
   have hblk_mono:∀ (r:Fin p) (i j:Fin p),i.val< j.val->
    za (σ'.v r) i≤ za (σ'.v r) j:=by
    intro r i j hij
    by_contra! hgt
    have hall:∀ s:Fin p,za (σ'.v s) j≤ za (σ'.v s) i:=fun s=>by
     rcases le_total s r with hs | hs
     . exact (σ'.mono s r hs).blockIdx_le hgt.le
     . exact ((σ'.mono r s hs).1 j i hgt).le
    have hu_le:u j≤ u i:=sum_le_sum fun s _ =>
     mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hall _)) (hlam_nn _)
    have hdiff_pos:0< lam r0*(w0 c j - w0 c i) :=mul_pos hlam0_pos (sub_pos.mpr (hw0_strict i j hij));linarith [hu_diff i j]
   have hperm_one:∀ r:Fin p,(σ'.v r).1=1:=by
    intro r
    have hsymm_mono:∀ i j:Fin p,i.val< j.val->
     ((σ'.v r).1.symm i).val< ((σ'.v r).1.symm j).val:=by
     intro i j hij;have hle:=hblk_mono r i j hij
     rcases eq_or_lt_of_le hle with heq | hlt
     . by_contra! hge
       have hgt:((σ'.v r).1.symm j).val< ((σ'.v r).1.symm i).val :=lt_of_le_of_ne hge (fun h=>(ne_of_lt hij) (congrArg Fin.val ((σ'.v r).1.symm.injective (Fin.ext h)).symm))
       have h0:=(σ'.mono r0 r (Nat.zero_le _)).2 j i heq.symm hgt;rw[hσ'0_perm] at h0;change j.val< i.val at h0;omega
     . exact (z9 (σ'.v r)).mp hlt |>.1
    have hsymm_eq:(σ'.v r).1.symm=1:=by
     ext i
     have hge:∀ k:ℕ,∀ x:Fin p,x.val=k->k≤ ((σ'.v r).1.symm x).val:=by
      intro k;induction k with
      | zero=>intro x _;exact Nat.zero_le _
      | succ k ih =>
       intro x hx
       have h1:=ih ⟨k,by omega⟩ rfl
       have h2:=hsymm_mono ⟨k,by omega⟩ x (by change k< x.val;omega)
       omega
     have hle:∀ k:ℕ,∀ x:Fin p,p - 1 - x.val=k->((σ'.v r).1.symm x).val≤ x.val:=by
      intro k;induction k with
      | zero=>intro x hx;have:=((σ'.v r).1.symm x).isLt;omega
      | succ k ih =>
       intro x hx
       have h1:=ih ⟨x.val+1,by omega⟩ (by change p - 1 - (x.val+1)=k;omega)
       dsimp at h1
       have h2:=hsymm_mono x ⟨x.val+1,by omega⟩ (by change x.val< x.val+1;omega)
       omega
     have h1:=hge i.val i rfl;have h2:=hle (p - 1 - i.val) i rfl;simp only[Equiv.Perm.coe_one,id_eq];omega
    exact Equiv.symm_bijective.injective hsymm_eq
   have hcuts_sub:∀ r₁ r₂:Fin p,r₁≤ r₂->(σ'.v r₁).2⊆(σ'.v r₂).2:=fun r₁ r₂ h12 d hd=>by
    have h1_id:∀ k:Fin p,((1:Equiv.Perm (Fin p)).symm k).val=k.val:=fun _ => rfl
    have hlt1:za (σ'.v r₁) ⟨d.val,by omega⟩< za (σ'.v r₁) ⟨d.val+1,by omega⟩:=by
     rw[z9];simp only[hperm_one,h1_id]
     exact ⟨by omega,d,hd,le_rfl,by omega⟩
    have hlt2:=(σ'.mono r₁ r₂ h12).1 _ _ hlt1;rw[z9] at hlt2;simp only[hperm_one,h1_id] at hlt2;obtain ⟨_,e,he,h1e,h2e⟩:=hlt2
    have:e=d:=Fin.ext (by omega)
    rwa[← this]
   have hblk_diff:∀ (r:Fin p) (i:Fin (p - 1)),
    (za (σ'.v r) ⟨i.val+1,by omega⟩:ℝ) - (za (σ'.v r) ⟨i.val,by omega⟩:ℝ) =
     if i∈(σ'.v r).2 then 1 else 0:=fun r i=>by
    have h1_id:∀ k:Fin p,((1:Equiv.Perm (Fin p)).symm k).val=k.val:=fun _ => rfl
    simp only[za,hperm_one,h1_id]
    have hsplit_c:(σ'.v r).2.filter (fun c:Fin (p - 1)=>c.val< i.val+1) =
     if i∈(σ'.v r).2 then insert i ((σ'.v r).2.filter fun c=>c.val< i.val)
     else (σ'.v r).2.filter fun c=>c.val< i.val:=by
     split_ifs with hi
     . ext c;simp only[mem_filter,Finset.mem_insert]
       constructor
       . intro ⟨hc,hlt⟩
         by_cases heq:c.val=i.val
         . exact Or.inl (Fin.ext heq)
         . exact Or.inr ⟨hc,by omega⟩
       . rintro (rfl | ⟨hc,hlt⟩)
         . exact ⟨hi,by omega⟩
         . exact ⟨hc,by omega⟩
     . ext c;simp only[mem_filter]
       constructor
       . intro ⟨hc,hlt⟩
         refine ⟨hc,?_⟩
         by_contra! hge
         have:c=i:=Fin.ext (by omega)
         exact hi (this ▸ hc)
       . intro ⟨hc,hlt⟩;exact ⟨hc,by omega⟩
    have hnotmem:i ∉ (σ'.v r).2.filter (fun c:Fin (p - 1)=>c.val< i.val):=by simp
    rw[hsplit_c]
    split_ifs with hi
    . rw[Finset.card_insert_of_notMem hnotmem];push_cast;ring
    . ring
   have hDelta:∀ i:Fin (p - 1),
    ∑ s∈Finset.univ.filter (fun s:Fin (p - 1)=>i∈(σ'.v ⟨s.val+1,by omega⟩).2),lam ⟨s.val+1,by omega⟩ =
    lam r0*∑ r∈Finset.univ.filter (fun r:Fin (p - 1)=>i.val≤ r.val),c r:=fun i=>by
    have hd:=hu_diff ⟨i.val,by omega⟩ ⟨i.val+1,by omega⟩
    rw[zdt c i] at hd;rw[← hd];simp only[u,← sum_sub_distrib,← mul_sub,hblk_diff];rw[sum_filter]
    exact sum_congr rfl fun s _ => by split_ifs <;> ring
   let birth:Fin (p - 1)->ℕ:=fun i =>
    (Finset.univ.filter fun s:Fin p=>i ∉ (σ'.v s).2).card
   have hmem_iff_birth:∀ (i:Fin (p - 1)) (s:Fin p),
    i∈(σ'.v s).2 ↔ birth i≤ s.val:=by
    intro i s
    have htop_univ:(σ'.v ⟨p - 1,by omega⟩).2=Finset.univ :=Finset.eq_univ_of_card _ (by rw[σ'.card_eq,Fintype.card_fin])
    have hfilt_eq:(Finset.univ.filter fun t:Fin p=>i ∉ (σ'.v t).2) =
     Finset.univ.filter fun t:Fin p=>t.val< birth i:=by
     set A:=Finset.univ.filter fun t:Fin p=>i ∉ (σ'.v t).2
     have hdown:∀ a b:Fin p,a.val≤ b.val->b∈A->a∈A:=fun a b hab hb=>by
      refine mem_filter.mpr ⟨Finset.mem_univ a,fun ha=>?_⟩
      exact (mem_filter.mp hb).2 (hcuts_sub a b hab ha)
     ext t;simp only[mem_filter,Finset.mem_univ,true_and]
     constructor
     . intro ht
       by_contra! hge
       have hsub:Finset.univ.filter (fun a:Fin p=>a.val≤ t.val)⊆A:=fun a ha =>
        hdown a t (mem_filter.mp ha).2 ht
       have hcard_le:=Finset.card_le_card hsub
       have hcard_lt:(Finset.univ.filter fun a:Fin p=>a.val≤ t.val).card=t.val+1:=by
        have:Finset.univ.filter (fun a:Fin p=>a.val≤ t.val) =
         Finset.univ.filter fun a:Fin p=>a.val< t.val+1:=by
         ext a;simp only[mem_filter,Finset.mem_univ,true_and];omega
        rw[this]
        exact z8 p (t.val+1) (by omega)
       change _ ≤ birth i at hcard_le;omega
     . intro hlt
       by_contra hmem
       have hmem':i∈(σ'.v t).2:=by
        by_contra hni
        exact hmem (mem_filter.mpr ⟨Finset.mem_univ t,hni⟩)
       have hsub:A⊆Finset.univ.filter (fun a:Fin p=>a.val< t.val):=fun a ha=>by
        refine mem_filter.mpr ⟨Finset.mem_univ a,?_⟩
        by_contra! hge
        exact (mem_filter.mp ha).2 (hcuts_sub t a hge hmem')
       have hcard_le:=Finset.card_le_card hsub
       rw[z8 p t.val (by omega)] at hcard_le
       change birth i≤ t.val at hcard_le;omega
    have hnot:i ∉ (σ'.v s).2 ↔ s.val< birth i:=by
     have:=Finset.ext_iff.mp hfilt_eq s
     simpa[mem_filter] using this
    rw[← not_iff_not,not_le];exact hnot
   have hbirth_pos:∀ i:Fin (p - 1),1≤ birth i:=fun i=>by
    have:i ∉ (σ'.v r0).2:=by rw[hσ'0_emp];exact Finset.notMem_empty _
    have:=(hmem_iff_birth i r0).not.mp this
    change ¬ birth i≤ 0 at this;omega
   have hbirth_le:∀ i:Fin (p - 1),birth i≤ p - 1:=fun i=>by
    have htop:i∈(σ'.v ⟨p - 1,by omega⟩).2:=by
     have htop_univ:(σ'.v ⟨p - 1,by omega⟩).2=Finset.univ :=Finset.eq_univ_of_card _ (by rw[σ'.card_eq,Fintype.card_fin])
     rw[htop_univ];exact Finset.mem_univ i
    exact (hmem_iff_birth i ⟨p - 1,by omega⟩).mp htop
   have hbirth_inj:Function.Injective birth:=fun i j hij=>by
    have hbi_pos:=hbirth_pos i;have hbi_le:=hbirth_le i
    let s₁:Fin p:=⟨birth i - 1,by omega⟩
    let s₂:Fin p:=⟨birth i,by omega⟩
    have hcard_sdiff:((σ'.v s₂).2 \ (σ'.v s₁).2).card=1:=by
     rw[card_sdiff,Finset.inter_eq_left.mpr (hcuts_sub s₁ s₂ (by change birth i - 1≤ birth i;omega)),σ'.card_eq s₂,σ'.card_eq s₁]
     change birth i - (birth i - 1)=1;omega
    have hi_mem:i∈(σ'.v s₂).2 \ (σ'.v s₁).2 :=
     mem_sdiff.mpr ⟨(hmem_iff_birth i s₂).mpr le_rfl,fun h=>by have:=(hmem_iff_birth i s₁).mp h;change birth i≤ birth i - 1 at this;omega⟩
    have hj_mem:j∈(σ'.v s₂).2 \ (σ'.v s₁).2 :=
     mem_sdiff.mpr ⟨(hmem_iff_birth j s₂).mpr (by change birth j≤ birth i;omega),fun h=>by have:=(hmem_iff_birth j s₁).mp h;change birth j≤ birth i - 1 at this;omega⟩
    obtain ⟨x,hx⟩:=Finset.card_eq_one.mp hcard_sdiff;rw[hx,Finset.mem_singleton] at hi_mem hj_mem;rw[hi_mem,hj_mem]
   have hbirth_mono:∀ i j:Fin (p - 1),i.val< j.val->birth i< birth j:=fun i j hij=>by
    by_contra! hge
    have hlt_b:birth j< birth i:=lt_of_le_of_ne hge (fun h=>(ne_of_lt hij) (congrArg Fin.val (hbirth_inj h.symm)))
    have hsub_s:Finset.univ.filter (fun s:Fin (p - 1)=>i∈(σ'.v ⟨s.val+1,by omega⟩).2) ⊆
     Finset.univ.filter (fun s:Fin (p - 1)=>j∈(σ'.v ⟨s.val+1,by omega⟩).2):=fun s hs=>by
     refine mem_filter.mpr ⟨Finset.mem_univ s,?_⟩
     rw[hmem_iff_birth]
     have:=(hmem_iff_birth i ⟨s.val+1,by omega⟩).mp (mem_filter.mp hs).2
     change birth i≤ s.val+1 at this;change birth j≤ s.val+1;omega
    have hle_D:∑ s∈Finset.univ.filter (fun s:Fin (p - 1)=>i∈(σ'.v ⟨s.val+1,by omega⟩).2),
     lam ⟨s.val+1,by omega⟩ ≤
     ∑ s∈Finset.univ.filter (fun s:Fin (p - 1)=>j∈(σ'.v ⟨s.val+1,by omega⟩).2),lam ⟨s.val+1,by omega⟩ :=
     sum_le_sum_of_subset_of_nonneg hsub_s fun s _ _ => hlam_nn _
    rw[hDelta i,hDelta j] at hle_D
    have hss_r:Finset.univ.filter (fun r:Fin (p - 1)=>j.val≤ r.val) ⊂
     Finset.univ.filter (fun r:Fin (p - 1)=>i.val≤ r.val) :=
     Finset.ssubset_iff_subset_ne.mpr
      ⟨fun r hr=>mem_filter.mpr ⟨Finset.mem_univ r,le_trans hij.le (mem_filter.mp hr).2⟩,
       fun heq=>by
        have hi_in:i∈Finset.univ.filter (fun r:Fin (p - 1)=>i.val≤ r.val) :=mem_filter.mpr ⟨Finset.mem_univ i,le_rfl⟩
        rw[← heq] at hi_in
        have:=(mem_filter.mp hi_in).2;omega⟩
    have hlt_c:∑ r∈Finset.univ.filter (fun r:Fin (p - 1)=>j.val≤ r.val),c r <
     ∑ r∈Finset.univ.filter (fun r:Fin (p - 1)=>i.val≤ r.val),c r:=by
     rw[← Finset.sum_sdiff hss_r.subset]
     have hpos:0< ∑ r∈(Finset.univ.filter fun r:Fin (p - 1)=>i.val≤ r.val) \
      (Finset.univ.filter fun r:Fin (p - 1)=>j.val≤ r.val),c r :=
      sum_pos (fun r _ => hc r) ⟨i,mem_sdiff.mpr
       ⟨mem_filter.mpr ⟨Finset.mem_univ i,le_rfl⟩,fun h=>by have:=(mem_filter.mp h).2;omega⟩⟩
     linarith
    nlinarith
   have hbirth_eq:∀ i:Fin (p - 1),birth i=i.val+1:=by
    have hge:∀ k:ℕ,∀ i:Fin (p - 1),i.val=k->k+1≤ birth i:=by
     intro k;induction k with
     | zero=>intro i _;exact hbirth_pos i
     | succ k ih =>
      intro i hi
      have h1:=ih ⟨k,by omega⟩ rfl
      have h2:=hbirth_mono ⟨k,by omega⟩ i (by change k< i.val;omega)
      omega
    have hle:∀ k:ℕ,∀ i:Fin (p - 1),(p - 2) - i.val=k->birth i≤ i.val+1:=by
     intro k;induction k with
     | zero=>intro i hi;have:=hbirth_le i;omega
     | succ k ih =>
      intro i hi
      have h1:=ih ⟨i.val+1,by omega⟩ (by change (p - 2) - (i.val+1)=k;omega)
      dsimp at h1
      have h2:=hbirth_mono i ⟨i.val+1,by omega⟩ (by change i.val< i.val+1;omega)
      omega
    intro i;have h1:=hge i.val i rfl;have h2:=hle ((p - 2) - i.val) i rfl;omega
   have hσ'_eq:σ'=ze p:=by
    apply zn.ext;funext r
    apply Prod.ext
    . exact hperm_one r
    . ext d
      rw[hmem_iff_birth d r,hbirth_eq d];simp only[ze,mem_filter,Finset.mem_univ,true_and];omega
   have hσ_eq:σ=zu π (ze p):=by
    rw[← hσ'_eq]
    apply zn.ext;funext r
    apply Prod.ext
    . show (σ.v r).1=π*(π⁻¹*(σ.v r).1)
      simp
    . rfl
   have htail:∀ i:Fin (p - 1),
    ∑ r∈Finset.univ.filter (fun r:Fin (p - 1)=>i.val≤ r.val),lam ⟨r.val+1,by omega⟩ =
    lam r0*∑ r∈Finset.univ.filter (fun r:Fin (p - 1)=>i.val≤ r.val),c r:=fun i=>by
    have hd:=hDelta i
    have hfilt:(Finset.univ.filter fun s:Fin (p - 1)=>i∈(σ'.v ⟨s.val+1,by omega⟩).2) =
     Finset.univ.filter fun s:Fin (p - 1)=>i.val≤ s.val:=by
     ext s;simp only[mem_filter,Finset.mem_univ,true_and,hmem_iff_birth,hbirth_eq];omega
    rwa[hfilt] at hd
   have hlam_ratio:∀ i:Fin (p - 1),lam ⟨i.val+1,by omega⟩=lam r0*c i:=fun i=>by
    by_cases hlast:i.val+1=p - 1
    . have hsing:Finset.univ.filter (fun r:Fin (p - 1)=>i.val≤ r.val)={i}:=by
       ext r;simp only[mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
       constructor
       . intro h;exact Fin.ext (by omega)
       . rintro rfl;exact le_rfl
      have h:=htail i;rw[hsing,Finset.sum_singleton,Finset.sum_singleton] at h;exact h
    . let j:Fin (p - 1):=⟨i.val+1,by omega⟩
      have hsplit_f:Finset.univ.filter (fun r:Fin (p - 1)=>i.val≤ r.val) =
       insert i (Finset.univ.filter fun r:Fin (p - 1)=>j.val≤ r.val):=by
       ext r;simp only[mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,j]
       constructor
       . intro h
         by_cases heq:r.val=i.val
         . exact Or.inl (Fin.ext heq)
         . exact Or.inr (by omega)
       . rintro (rfl | h)
         . exact le_rfl
         . omega
      have hnotmem:i ∉ Finset.univ.filter (fun r:Fin (p - 1)=>j.val≤ r.val):=by
       simp[j]
      have hi:=htail i;have hj:=htail j;rw[hsplit_f,Finset.sum_insert hnotmem,Finset.sum_insert hnotmem] at hi;linarith
   have hlam0_val:lam r0=(1+∑ r:Fin (p - 1),c r)⁻¹:=by
    have h1:∑ r:Fin p,lam r=lam r0*(1+∑ r:Fin (p - 1),c r):=by
     rw[q5]
     have hrest:∑ r:Fin (p - 1),lam ⟨r.val+1,by omega⟩=lam r0*∑ r:Fin (p - 1),c r:=by
      rw[mul_sum]
      exact sum_congr rfl fun r _ => hlam_ratio r
     change lam r0+∑ r:Fin (p - 1),lam ⟨r.val+1,by omega⟩=_
     rw[hrest];ring
    rw[hlam_sum] at h1;exact (eq_inv_of_mul_eq_one_left h1.symm)
   refine ⟨⟨π,hσ_eq⟩,hlam0_val,fun r=>?_⟩
   rw[hlam_ratio r,hlam0_val,div_eq_inv_mul]
 ·
  rintro ⟨⟨π,rfl⟩,hlam0,hlamr⟩;rw[q5]
  have h0:zs c ((zu π (ze p)).v ⟨0,NeZero.pos p⟩)=-zz π (w0 c):=by
   simp[zs,zu,permAct,ze]
  have hpos:∀ r:Fin (p - 1),zs c ((zu π (ze p)).v ⟨r.val+1,by omega⟩) =
   zz π (zaz ((ze p).v ⟨r.val+1,by omega⟩)):=fun r=>by
   have hne:((zu π (ze p)).v ⟨r.val+1,by omega⟩).2≠ ∅:=fun h=>by
    have:=(zu π (ze p)).card_eq ⟨r.val+1,by omega⟩
    rw[h,Finset.card_empty] at this;exact Nat.succ_ne_zero r.val this.symm
   rw[zs,if_neg hne];exact zcv π _
  rw[h0,hlam0]
  have hsum_eq:∑ r:Fin (p - 1),lam ⟨r.val+1,by omega⟩ •
   zs c ((zu π (ze p)).v ⟨r.val+1,by omega⟩) =
   (1+∑ s:Fin (p - 1),c s)⁻¹•zz π (w0 c):=by
   simp only[hpos,hlamr,w0,zbb,za3,smul_sum]
   refine sum_congr rfl fun r _ => ?_
   rw[smul_smul,div_eq_inv_mul]
  rw[hsum_eq,smul_neg,neg_add_cancel]
lemma zb2 {p:ℕ} [NeZero p] (c:Fin (p - 1)->ℝ)
 (hc:∀ r:Fin (p - 1),0< c r) (lam:Fin p->ℝ) (y:ℝ)
 (hsum:∑ r:Fin p,lam r=0)
 (hval:∑ r:Fin p,lam r•zs c ((ze p).v r)+y•(fun _ : Fin p=>(1:ℝ))=0) :
 lam=0/\y=0:=by
 let r0:Fin p:=⟨0,NeZero.pos p⟩
 have hy0:y=0:=by
  have hcoord_sum:=congrArg (fun u:Fin p->ℝ=>∑ i:Fin p,u i) hval
  simp only[Pi.add_apply,sum_add_distrib,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Pi.zero_apply] at hcoord_sum;rw[sum_comm] at hcoord_sum
  have htau0:∑ x:Fin p,∑ i:Fin p,lam x*zs c ((ze p).v x) i=0 :=sum_eq_zero fun x _ => by rw[← mul_sum,zbn,mul_zero]
  rw[htau0,zero_add] at hcoord_sum;have hp:(p:ℝ)≠ 0:=Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hpy:(p:ℝ)*y=0:=by linarith
  exact (mul_eq_zero.mp hpy).resolve_left hp
 rw[hy0,zero_smul,add_zero] at hval;rw[q5] at hval
 have ht0:zs c ((ze p).v r0)=-w0 c:=by
  simp[zs,ze,zcc,r0]
 have htpos:∀ r:Fin (p - 1),zs c ((ze p).v ⟨r.val+1,by omega⟩) =
  zaz ((ze p).v ⟨r.val+1,by omega⟩):=fun r=>by
  have hne:((ze p).v ⟨r.val+1,by omega⟩).2≠ ∅:=fun h=>by
   have:=(ze p).card_eq ⟨r.val+1,by omega⟩
   rw[h,Finset.card_empty] at this;exact Nat.succ_ne_zero r.val this.symm
  simp[zs,hne]
 rw[show (⟨0,NeZero.pos p⟩:Fin p)=r0 from rfl,ht0] at hval
 have hcomb:∑ r:Fin (p - 1),
  (lam ⟨r.val+1,by omega⟩ - lam r0*c r)•zaz ((ze p).v ⟨r.val+1,by omega⟩)=0:=by
  simp only[w0,smul_neg,smul_sum,smul_smul,htpos] at hval;rw[← sum_neg_distrib,← sum_add_distrib] at hval;rw[← hval]
  refine sum_congr rfl fun r _ => ?_
  rw[sub_smul,sub_eq_add_neg,add_comm]
 let mu:ℝ:=∑ r:Fin (p - 1),(lam ⟨r.val+1,by omega⟩ - lam r0*c r) *((∑ j:Fin p,(za ((ze p).v ⟨r.val+1,by omega⟩) j:ℝ))/(p:ℝ))
 let coef:Fin p->ℝ:=fun r =>
  if h:r.val=0 then -mu else lam r - lam r0*c ⟨r.val - 1,by omega⟩
 have hlin:(zj (ze p).v)ᵀ.mulVec coef=0:=by
  ext j;simp only[Matrix.mulVec,dotProduct,Matrix.transpose_apply,Pi.zero_apply];rw[q5]
  have h0:zj (ze p).v ⟨0,NeZero.pos p⟩ j*coef ⟨0,NeZero.pos p⟩=-mu:=by
   simp[zj,coef]
  have hrest:∑ r:Fin (p - 1),zj (ze p).v ⟨r.val+1,by omega⟩ j*coef ⟨r.val+1,by omega⟩ =
   ∑ r:Fin (p - 1),(lam ⟨r.val+1,by omega⟩ - lam r0*c r) *(za ((ze p).v ⟨r.val+1,by omega⟩) j:ℝ):=by
   refine sum_congr rfl fun r _ => ?_
   simp only[zj,coef,Nat.succ_ne_zero,↓reduceDIte,↓reduceIte,Nat.add_sub_cancel,Fin.eta,mul_comm]
  rw[h0,hrest];have hj:=congrFun hcomb j;simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,zaz,Pi.zero_apply,mul_sub,sum_sub_distrib] at hj;linarith
 have hdetT:(zj (ze p).v)ᵀ.det≠ 0:=by
  rw[Matrix.det_transpose];exact q9 (ze p)
 have hcoef0:coef=0:=by
  by_contra hcne
  exact hdetT (Matrix.exists_mulVec_eq_zero_iff.mp ⟨coef,hcne,hlin⟩)
 have hratio:∀ r:Fin (p - 1),lam ⟨r.val+1,by omega⟩=lam r0*c r:=fun r=>by
  have:=congrFun hcoef0 ⟨r.val+1,by omega⟩
  simp only[coef,Nat.succ_ne_zero,↓reduceDIte,Nat.add_sub_cancel,Fin.eta,Pi.zero_apply] at this;linarith
 have hlam0:lam r0=0:=by
  rw[q5] at hsum
  have h1:lam r0*(1+∑ r:Fin (p - 1),c r)=0:=by
   rw[mul_add,mul_one,mul_sum];simpa[hratio,r0] using hsum
  have hS_pos:0< 1+∑ r:Fin (p - 1),c r:=by
   have:0≤ ∑ r:Fin (p - 1),c r:=sum_nonneg fun r _ => (hc r).le
   linarith
  exact (mul_eq_zero.mp h1).resolve_right hS_pos.ne'
 refine ⟨?_,hy0⟩
 ext r
 by_cases hr0:r.val=0
 . have:r=r0:=Fin.ext hr0;rw[this,hlam0];rfl
 . have hr_eq:r=⟨(⟨r.val - 1,by omega⟩:Fin (p - 1)).val+1,by omega⟩:=Fin.ext (by dsimp;omega)
   rw[hr_eq,hratio,hlam0,zero_mul];rfl
end P3
namespace P4
open Finset Function
open scoped Matrix
structure RelPseudo (p d:ℕ) [NeZero p] where
 V:Type
 [finV:Fintype V]
 [decV:DecidableEq V]
 act:ZMod p->V->V
 act_zero:∀ v,act 0 v=v
 act_add:∀ g h v,act (g+h) v=act g (act h v)
 act_free:∀ g v,act g v=v->g=0
 ord:V->ℕ
 ord_act:∀ g v,ord (act g v)=ord v
 top:Finset (Fin (d+1)->V)
 top_mono:∀ σ∈top,StrictMono (ord ∘ σ)
 top_act:∀ g σ,σ∈top->(fun i=>act g (σ i))∈top
 ori:(Fin (d+1)->V)->ZMod p
 ori_act:∀ g σ,σ∈top->ori (fun i=>act g (σ i))=ori σ
 isBdry:(Fin d->V)->Prop
 [decBdry:DecidablePred isBdry]
 isBdry_act:∀ g τ,isBdry τ->isBdry (fun i=>act g (τ i))
 bdry_mod_p:∀ τ:Fin d->V,¬ isBdry τ->
  (∑ σ∈top,∑ i:Fin (d+1),
   if (fun j:Fin d=>σ (i.succAbove j))=τ then ((-1:ZMod p) ^ i.val)*ori σ else 0)=0
instance {p d:ℕ} [NeZero p] (K:RelPseudo p d):Fintype K.V:=K.finV
instance {p d:ℕ} [NeZero p] (K:RelPseudo p d):DecidableEq K.V:=K.decV
instance {p d:ℕ} [NeZero p] (K:RelPseudo p d):DecidablePred K.isBdry:=K.decBdry
namespace RelPseudo
variable {p d:ℕ} [NeZero p] (K:RelPseudo p d)
def faceCoeff (τ:Fin d->K.V):ZMod p :=
 ∑ σ∈K.top,∑ i:Fin (d+1),
  if (fun j:Fin d=>σ (i.succAbove j))=τ then ((-1:ZMod p) ^ i.val)*K.ori σ else 0
lemma act_inj (g:ZMod p):Function.Injective (K.act g):=by
 intro u v huv;have h1:=congrArg (K.act (-g)) huv;rw[← K.act_add,← K.act_add,neg_add_cancel,K.act_zero,K.act_zero] at h1;exact h1
lemma act_symm (g:ZMod p) (v:K.V):K.act (-g) (K.act g v)=v:=by
 rw[← K.act_add,neg_add_cancel,K.act_zero]
lemma act_symm' (g:ZMod p) (v:K.V):K.act g (K.act (-g) v)=v:=by
 rw[← K.act_add,add_neg_cancel,K.act_zero]
lemma top_inj {σ:Fin (d+1)->K.V} (hσ:σ∈K.top):Function.Injective σ :=fun _ _ h=>(K.top_mono σ hσ).injective (congrArg K.ord h)
lemma top_orbit_disjoint {σ:Fin (d+1)->K.V} (hσ:σ∈K.top)
 {g:ZMod p} {i j:Fin (d+1)} (h:K.act g (σ i)=σ j):g=0/\i=j:=by
 have hord:K.ord (σ i)=K.ord (σ j):=by
  rw[← K.ord_act g (σ i),h]
 have hij:i=j:=(K.top_mono σ hσ).injective hord;subst hij;exact ⟨K.act_free g (σ i) h,rfl⟩
lemma strictMono_eq_of_range_eq {k:ℕ} {f₁ f₂:Fin k->K.V}
 (h1:StrictMono (K.ord ∘ f₁)) (h2:StrictMono (K.ord ∘ f₂))
 (hr:Set.range f₁=Set.range f₂):f₁=f₂:=by
 have hord_eq:∀ i:Fin k,K.ord (f₁ i)=K.ord (f₂ i):=by
  have hge:∀ (a b:Fin k->K.V),StrictMono (K.ord ∘ a)->StrictMono (K.ord ∘ b)->
   Set.range a=Set.range b->∀ i:Fin k,K.ord (a i)≤ K.ord (b i):=by
   intro a b ha hb hrab i
   induction hi:i.val generalizing i with
   | zero =>
    obtain ⟨j,hj⟩:∃ j:Fin k,a j=b i:=by
     have:b i∈Set.range a:=hrab ▸ ⟨i,rfl⟩
     exact this
    have hle:K.ord (a i)≤ K.ord (a j):=by
     by_cases hij:i=j
     . rw[hij]
     . exact (ha (show i< j from lt_of_le_of_ne (by change i.val≤ j.val;omega) hij)).le
    rwa[hj] at hle
   | succ n ih =>
    by_contra! hgt
    have hmap:∀ j:Fin k,j.val≤ i.val->∃ t:Fin k,t.val≤ n/\a t=b j:=fun j hj=>by
     obtain ⟨t,ht⟩:∃ t:Fin k,a t=b j:=by
      have:b j∈Set.range a:=hrab ▸ ⟨j,rfl⟩
      exact this
     have hord_lt:K.ord (a t)< K.ord (a i):=by
      rw[ht]
      rcases eq_or_lt_of_le hj with heq | hlt
      . rw[Fin.ext heq];exact hgt
      . exact (hb hlt).trans hgt
     have ht_lt:t.val< i.val:=by
      by_contra! hge_t
      rcases eq_or_lt_of_le hge_t with heq | hlt
      . rw[Fin.ext heq] at hord_lt;exact lt_irrefl _ hord_lt
      . exact lt_asymm hord_lt (ha hlt)
     exact ⟨t,by omega,ht⟩
    let S₁:Finset (Fin k):=Finset.univ.filter fun j=>j.val≤ i.val
    let S₂:Finset (Fin k):=Finset.univ.filter fun t=>t.val≤ n
    have hcard1:S₁.card=i.val+1:=by
     rw[← Finset.card_range (i.val+1)]
     refine Finset.card_bij (fun j _ => j.val) (fun j hj=>Finset.mem_range.mpr (by have:=(mem_filter.mp hj).2;omega))
      (fun _ _ _ _ h=>Fin.ext h) (fun m hm=>⟨⟨m,by have:=Finset.mem_range.mp hm;omega⟩,mem_filter.mpr ⟨Finset.mem_univ _,by change m≤ i.val;have:=Finset.mem_range.mp hm;omega⟩,rfl⟩)
    have hcard2:S₂.card=n+1:=by
     rw[← Finset.card_range (n+1)]
     refine Finset.card_bij (fun t _ => t.val) (fun t ht=>Finset.mem_range.mpr (by have:=(mem_filter.mp ht).2;omega))
      (fun _ _ _ _ h=>Fin.ext h) (fun m hm=>⟨⟨m,by have:=Finset.mem_range.mp hm;omega⟩,mem_filter.mpr ⟨Finset.mem_univ _,by change m≤ n;have:=Finset.mem_range.mp hm;omega⟩,rfl⟩)
    choose φ hφ using hmap
    have hinj:Set.InjOn (fun j=>if h:j.val≤ i.val then φ j h else j) S₁:=by
     intro x hx y hy hxy;have hx':x.val≤ i.val:=(mem_filter.mp hx).2;have hy':y.val≤ i.val:=(mem_filter.mp hy).2;simp only[dif_pos hx',dif_pos hy'] at hxy
     have hb_eq:b x=b y:=by rw[← (hφ x hx').2,← (hφ y hy').2,hxy]
     exact hb.injective (congrArg K.ord hb_eq)
    have himg_sub:S₁.image (fun j=>if h:j.val≤ i.val then φ j h else j)⊆S₂:=by
     intro t ht;obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp ht;have hj':j.val≤ i.val:=(mem_filter.mp hj).2;simp only[dif_pos hj'];exact mem_filter.mpr ⟨Finset.mem_univ _,(hφ j hj').1⟩
    have hle_card:=(Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card himg_sub);omega
  intro i;exact le_antisymm (hge f₁ f₂ h1 h2 hr i) (hge f₂ f₁ h2 h1 hr.symm i)
 funext i
 obtain ⟨j,hj⟩:∃ j:Fin k,f₁ j=f₂ i:=by
  have:f₂ i∈Set.range f₁:=hr ▸ ⟨i,rfl⟩
  exact this
 have hord:K.ord (f₁ j)=K.ord (f₁ i):=by rw[hj,hord_eq i]
 have hij:j=i:=h1.injective hord;rw[hij] at hj;exact hj
lemma faceCoeff_act (g:ZMod p) (τ:Fin d->K.V) :
 K.faceCoeff (fun j=>K.act g (τ j))=K.faceCoeff τ:=by
 unfold faceCoeff
 refine sum_bij (fun σ _ => fun i=>K.act (-g) (σ i)) ?_ ?_ ?_ ?_
 . intro σ hσ;exact K.top_act (-g) σ hσ
 . intro σ₁ _ σ₂ _ h
   funext i;exact K.act_inj (-g) (congrFun h i)
 . intro σ' hσ'
   refine ⟨fun i=>K.act g (σ' i),K.top_act g σ' hσ',?_⟩
   funext i;exact K.act_symm g (σ' i)
 . intro σ hσ
   refine sum_congr rfl fun i _ => ?_
   have hiff:(fun j=>σ (i.succAbove j))=(fun j=>K.act g (τ j)) ↔
    (fun j=>K.act (-g) (σ (i.succAbove j)))=τ:=by
    constructor
    . intro h;funext j;rw[congrFun h j,K.act_symm]
    . intro h;funext j;rw[← congrFun h j,K.act_symm']
   rw[K.ori_act (-g) σ hσ]
   split_ifs with h1 h2 h2
   . rfl
   . exact (h2 (hiff.mp h1)).elim
   . exact (h1 (hiff.mpr h2)).elim
   . rfl
end RelPseudo
def zm (d:ℕ) (ρ:Equiv.Perm (Fin d)):Equiv.Perm (Fin (d+1)) where
 toFun k:=if h:k.val< d then (ρ ⟨k.val,h⟩).castSucc else Fin.last d
 invFun k:=if h:k.val< d then (ρ.symm ⟨k.val,h⟩).castSucc else Fin.last d
 left_inv k:=by
  by_cases h:k.val< d
  . simp only[dif_pos h,Fin.val_castSucc]
    rw[dif_pos (ρ ⟨k.val,h⟩).isLt]
    simp
  . have hk:k=Fin.last d:=Fin.ext (by have:=k.isLt;simp[Fin.last];omega)
    subst hk;simp[Fin.last]
 right_inv k:=by
  by_cases h:k.val< d
  . simp only[dif_pos h,Fin.val_castSucc]
    rw[dif_pos (ρ.symm ⟨k.val,h⟩).isLt]
    simp
  . have hk:k=Fin.last d:=Fin.ext (by have:=k.isLt;simp[Fin.last];omega)
    subst hk;simp[Fin.last]
lemma za6 (d:ℕ) (ρ:Equiv.Perm (Fin d)) :
 Equiv.Perm.sign (zm d ρ)=Equiv.Perm.sign ρ:=by
 induction ρ using Equiv.Perm.swap_induction_on with
 | one =>
  have h1:zm d 1=1:=by
   ext k;simp only[zm,Equiv.coe_fn_mk,Equiv.Perm.coe_one,id_eq]
   split_ifs with h
   . rfl
   . have:=k.isLt;simp[Fin.last];omega
  rw[h1,map_one,map_one]
 | swap_mul f x y hxy ih =>
  have hmul:zm d (Equiv.swap x y*f) =
   Equiv.swap x.castSucc y.castSucc*zm d f:=by
   ext k;simp only[zm,Equiv.coe_fn_mk,Equiv.Perm.mul_apply]
   split_ifs with h
   . by_cases hfx:f ⟨k.val,h⟩=x
     . rw[hfx,Equiv.swap_apply_left,Equiv.swap_apply_left]
     . by_cases hfy:f ⟨k.val,h⟩=y
       . rw[hfy,Equiv.swap_apply_right,Equiv.swap_apply_right]
       . rw[Equiv.swap_apply_of_ne_of_ne hfx hfy,
          Equiv.swap_apply_of_ne_of_ne (fun h'=>hfx (Fin.castSucc_injective d h'))
           (fun h'=>hfy (Fin.castSucc_injective d h'))]
   . rw[Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last x).symm (Fin.castSucc_ne_last y).symm]
  rw[hmul,map_mul,map_mul,ih,Equiv.Perm.sign_swap hxy,Equiv.Perm.sign_swap (fun h=>hxy (Fin.castSucc_injective d h))]
noncomputable def qu {d:ℕ} (j:Fin (d+1)):Equiv.Perm (Fin (d+1)) :=
 Equiv.ofBijective (fun k:Fin (d+1) =>
  if h:k.val< d then j.succAbove ⟨k.val,h⟩ else j)
  (Finite.injective_iff_bijective.mp fun a b hab=>by
   by_cases ha:a.val< d <;> by_cases hb:b.val< d
   . simp only[dif_pos ha,dif_pos hb] at hab
     exact Fin.ext (by simpa using congrArg Fin.val (j.succAbove_right_injective hab))
   . simp only[dif_pos ha,dif_neg hb] at hab
     exact (j.succAbove_ne ⟨a.val,ha⟩ hab).elim
   . simp only[dif_neg ha,dif_pos hb] at hab
     exact (j.succAbove_ne ⟨b.val,hb⟩ hab.symm).elim
   . exact Fin.ext (by have:=a.isLt;have:=b.isLt;omega))
lemma q0 {d:ℕ} (j:Fin (d+1)) (k:Fin d) :
 qu j k.castSucc=j.succAbove k:=by
 simp[qu,k.isLt]
lemma zaw {d:ℕ} (j:Fin (d+1)) :
 qu j (Fin.last d)=j:=by
 simp[qu,Fin.last]
lemma zdc {d:ℕ} (j:Fin (d+1)) :
 Equiv.Perm.sign (qu j)=(-1:ℤˣ) ^ (d - j.val):=by
 induction hk:d - j.val generalizing j with
 | zero =>
  have hj:j=Fin.last d:=Fin.ext (by have:=j.isLt;simp[Fin.last];omega)
  subst hj
  have h1:qu (Fin.last d)=1:=by
   ext k;simp only[qu,Equiv.ofBijective_apply,Equiv.Perm.coe_one,id_eq]
   split_ifs with h
   . simp[Fin.succAbove_last]
   . have:=k.isLt;simp[Fin.last];omega
  rw[h1,map_one,pow_zero]
 | succ n ih =>
  let j':Fin (d+1):=⟨j.val+1,by omega⟩
  have hjne:j≠ j':=fun h=>by have:=congrArg Fin.val h;simp[j'] at this
  have hstep:qu j=Equiv.swap j j'*qu j':=by
   ext k
   by_cases h:k.val< d
   . have hk_eq:k=(⟨k.val,h⟩:Fin d).castSucc:=Fin.ext rfl
     rw[hk_eq,Equiv.Perm.mul_apply,q0,q0]
     by_cases hlt:k.val< j.val
     . have h1:(⟨k.val,h⟩:Fin d).castSucc< j:=hlt
       have h2:(⟨k.val,h⟩:Fin d).castSucc< j':=by change k.val< j.val+1;omega
       rw[Fin.succAbove_of_castSucc_lt _ _ h1,Fin.succAbove_of_castSucc_lt _ _ h2];rw[Equiv.swap_apply_of_ne_of_ne (ne_of_lt h1) (ne_of_lt h2)]
     . by_cases heq:k.val=j.val
       . have h1:j≤ (⟨k.val,h⟩:Fin d).castSucc:=by change j.val≤ k.val;omega
         have h2:(⟨k.val,h⟩:Fin d).castSucc< j':=by change k.val< j.val+1;omega
         rw[Fin.succAbove_of_le_castSucc _ _ h1,Fin.succAbove_of_castSucc_lt _ _ h2];have hleft:(⟨k.val,h⟩:Fin d).castSucc=j:=Fin.ext heq
         have hright:(⟨k.val,h⟩:Fin d).succ=j':=Fin.ext (by simp[j',heq])
         rw[hleft,hright,Equiv.swap_apply_left]
       . have h1:j≤ (⟨k.val,h⟩:Fin d).castSucc:=by change j.val≤ k.val;omega
         have h2:j'≤ (⟨k.val,h⟩:Fin d).castSucc:=by change j.val+1≤ k.val;omega
         rw[Fin.succAbove_of_le_castSucc _ _ h1,Fin.succAbove_of_le_castSucc _ _ h2]
         have hne1:(⟨k.val,h⟩:Fin d).succ≠ j:=fun hh=>by have:=congrArg Fin.val hh;simp at this;omega
         have hne2:(⟨k.val,h⟩:Fin d).succ≠ j':=fun hh=>by have:=congrArg Fin.val hh;simp[j'] at this;omega
         rw[Equiv.swap_apply_of_ne_of_ne hne1 hne2]
   . have hk_eq:k=Fin.last d:=Fin.ext (by have:=k.isLt;simp[Fin.last];omega)
     rw[hk_eq,Equiv.Perm.mul_apply,zaw,zaw,Equiv.swap_apply_right]
  rw[hstep,map_mul,Equiv.Perm.sign_swap hjne,ih j' (by simp[j'];omega)]
  rw[pow_succ']
def zbs {p d:ℕ} [NeZero p] (K:RelPseudo p d) :=
 {A:Finset K.V // A.Nonempty/\∃ σ∈K.top,∀ v∈A,v∈Set.range σ}
noncomputable instance {p d:ℕ} [NeZero p] (K:RelPseudo p d):Fintype (zbs K) :=Subtype.fintype _
noncomputable instance {p d:ℕ} [NeZero p] (K:RelPseudo p d):DecidableEq (zbs K) :=Classical.decEq _
def zp {p d:ℕ} [NeZero p] (K:RelPseudo p d)
 (σ:Fin (d+1)->K.V) (hσ:σ∈K.top) (π:Equiv.Perm (Fin (d+1))) :
 Fin (d+1)->zbs K:=fun k =>
 ⟨(Finset.univ.filter fun j:Fin (d+1)=>j.val≤ k.val).image (fun j=>σ (π j)),
  ⟨σ (π ⟨0,Nat.zero_lt_succ d⟩),Finset.mem_image.mpr
   ⟨⟨0,Nat.zero_lt_succ d⟩,mem_filter.mpr ⟨Finset.mem_univ _,Nat.zero_le _⟩,rfl⟩⟩,
  ⟨σ,hσ,fun v hv=>by
   obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hv
   exact ⟨π j,rfl⟩⟩⟩
lemma zak {p d:ℕ} [NeZero p] (K:RelPseudo p d)
 {σ:Fin (d+1)->K.V} (hσ:σ∈K.top) (π:Equiv.Perm (Fin (d+1))) (k:Fin (d+1)) :
 (zp K σ hσ π k).val.card=k.val+1:=by
 simp only[zp]
 rw[card_image_of_injective _ (fun a b h=>π.injective ((K.top_inj hσ) h))]
 rw[← Finset.card_range (k.val+1)]
 refine Finset.card_bij (fun j _ => j.val)
  (fun j hj=>Finset.mem_range.mpr (by have:=(mem_filter.mp hj).2;omega))
  (fun _ _ _ _ h=>Fin.ext h)
  (fun m hm=>⟨⟨m,by have:=Finset.mem_range.mp hm;omega⟩,mem_filter.mpr ⟨Finset.mem_univ _,by change m≤ k.val;have:=Finset.mem_range.mp hm;omega⟩,rfl⟩)
lemma wj {p d:ℕ} [NeZero p] (K:RelPseudo p d)
 {σ:Fin (d+1)->K.V} (hσ:σ∈K.top) (π:Equiv.Perm (Fin (d+1)))
 (k j:Fin (d+1)) :
 σ (π j)∈(zp K σ hσ π k).val ↔ j.val≤ k.val:=by
 simp only[zp,Finset.mem_image,mem_filter,Finset.mem_univ,true_and]
 constructor
 . rintro ⟨j',hj',heq⟩
   have:=((K.top_inj hσ).comp π.injective) heq
   rwa[← this]
 . intro h;exact ⟨j,h,rfl⟩
lemma zcx {p d:ℕ} [NeZero p] (K:RelPseudo p d)
 {σ₁ σ₂:Fin (d+1)->K.V} (h₁:σ₁∈K.top) (h₂:σ₂∈K.top)
 {π₁ π₂:Equiv.Perm (Fin (d+1))}
 (heq:zp K σ₁ h₁ π₁=zp K σ₂ h₂ π₂):σ₁=σ₂/\π₁=π₂:=by
 have hcomp:∀ k:Fin (d+1),σ₁ (π₁ k)=σ₂ (π₂ k):=by
  intro k
  induction hk:k.val generalizing k with
  | zero =>
   have hk0:k=⟨0,Nat.zero_lt_succ d⟩:=Fin.ext hk;subst hk0;have hset:=congrArg Subtype.val (congrFun heq ⟨0,Nat.zero_lt_succ d⟩)
   have h1:(zp K σ₁ h₁ π₁ ⟨0,Nat.zero_lt_succ d⟩).val={σ₁ (π₁ ⟨0,Nat.zero_lt_succ d⟩)}:=by
    ext x;simp only[zp,Finset.mem_image,mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,Nat.le_zero]
    constructor
    . rintro ⟨j,hj,rfl⟩;congr 2;exact Fin.ext hj
    . rintro rfl;exact ⟨⟨0,Nat.zero_lt_succ d⟩,rfl,rfl⟩
   have h2:(zp K σ₂ h₂ π₂ ⟨0,Nat.zero_lt_succ d⟩).val={σ₂ (π₂ ⟨0,Nat.zero_lt_succ d⟩)}:=by
    ext x;simp only[zp,Finset.mem_image,mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,Nat.le_zero]
    constructor
    . rintro ⟨j,hj,rfl⟩;congr 2;exact Fin.ext hj
    . rintro rfl;exact ⟨⟨0,Nat.zero_lt_succ d⟩,rfl,rfl⟩
   rw[h1,h2] at hset;exact Finset.singleton_injective hset
  | succ n _ =>
   let k':Fin (d+1):=⟨n,by omega⟩
   have hmem1:σ₁ (π₁ k)∈(zp K σ₁ h₁ π₁ k).val:=(wj K h₁ π₁ k k).mpr le_rfl
   have hnot1:σ₁ (π₁ k) ∉ (zp K σ₁ h₁ π₁ k').val:=by
    rw[wj];change ¬ k.val≤ n;omega
   have hset_k:=congrArg Subtype.val (congrFun heq k);have hset_k':=congrArg Subtype.val (congrFun heq k');rw[hset_k] at hmem1;rw[hset_k'] at hnot1;obtain ⟨j,hj_le,hj_eq⟩:=Finset.mem_image.mp hmem1;have hj_le':j.val≤ k.val:=(mem_filter.mp hj_le).2
   have hjk:j=k:=by
    by_contra hne
    have hjn:j.val≤ n:=by have:j.val≠ k.val:=fun hh=>hne (Fin.ext hh);omega
    exact hnot1 (hj_eq ▸ (wj K h₂ π₂ k' j).mpr hjn)
   rw[hjk] at hj_eq;exact hj_eq.symm
 have hrange:Set.range σ₁=Set.range σ₂:=by
  ext v;constructor
  . rintro ⟨i,rfl⟩;exact ⟨π₂ (π₁.symm i),by simpa using (hcomp (π₁.symm i)).symm⟩
  . rintro ⟨i,rfl⟩;exact ⟨π₁ (π₂.symm i),by simpa using hcomp (π₂.symm i)⟩
 have hσ_eq:σ₁=σ₂:=K.strictMono_eq_of_range_eq (K.top_mono σ₁ h₁) (K.top_mono σ₂ h₂) hrange
 refine ⟨hσ_eq,?_⟩
 subst hσ_eq;ext k;exact congrArg Fin.val ((K.top_inj h₁) (hcomp k))
noncomputable def sd {p d:ℕ} [NeZero p] (K:RelPseudo p d)
 (hclosed:∀ τ:Fin d->K.V,¬ K.isBdry τ):RelPseudo p d:=by
 classical
 let actSD:ZMod p->zbs K->zbs K:=fun g A =>
  ⟨A.val.image (K.act g),
   A.2.1.image (K.act g),
   let ⟨σ,hσ,hsub⟩:=A.2.2
   ⟨fun i=>K.act g (σ i),K.top_act g σ hσ,fun v hv=>by
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hv;obtain ⟨i,rfl⟩:=hsub u hu
    exact ⟨i,rfl⟩⟩⟩
 have hact_zero:∀ A,actSD 0 A=A:=fun A=>by
  apply Subtype.ext;ext v
  simp only[actSD,Finset.mem_image,K.act_zero,exists_eq_right]
 have hact_add:∀ g h A,actSD (g+h) A=actSD g (actSD h A):=fun g h A=>by
  apply Subtype.ext;ext v
  simp only[actSD,Finset.mem_image]
  constructor
  . rintro ⟨u,hu,rfl⟩;exact ⟨K.act h u,⟨u,hu,rfl⟩,(K.act_add g h u).symm⟩
  . rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩;exact ⟨u,hu,K.act_add g h u⟩
 have hact_free:∀ g A,actSD g A=A->g=0:=fun g A hA=>by
  obtain ⟨v,hv⟩:=A.2.1;obtain ⟨σ,hσ,hsub⟩:=A.2.2
  have hgv:K.act g v∈A.val:=by
   have hset:=congrArg Subtype.val hA;rw[← hset];exact Finset.mem_image.mpr ⟨v,hv,rfl⟩
  obtain ⟨i,rfl⟩:=hsub v hv;obtain ⟨j,hj⟩:=hsub (K.act g (σ i)) hgv;exact (K.top_orbit_disjoint hσ hj.symm).1
 let topPairs:Finset ({σ // σ∈K.top} × Equiv.Perm (Fin (d+1))):=Finset.univ
 let topSD:Finset (Fin (d+1)->zbs K) :=topPairs.image fun x=>zp K x.1.1 x.1.2 x.2
 have hsd_act:∀ (g:ZMod p) (σ:Fin (d+1)->K.V) (hσ:σ∈K.top) (π:Equiv.Perm (Fin (d+1))),
  (fun k=>actSD g (zp K σ hσ π k))=zp K (fun i=>K.act g (σ i)) (K.top_act g σ hσ) π:=by
  intro g σ hσ π;funext k;apply Subtype.ext;ext v;simp only[actSD,zp,Finset.mem_image,mem_filter,Finset.mem_univ,true_and]
  constructor
  . rintro ⟨_,⟨j,hj,rfl⟩,rfl⟩;exact ⟨j,hj,rfl⟩
  . rintro ⟨j,hj,rfl⟩;exact ⟨σ (π j),⟨j,hj,rfl⟩,rfl⟩
 let oriSD:(Fin (d+1)->zbs K)->ZMod p:=fun s =>
  if h:∃ x:{σ // σ∈K.top} × Equiv.Perm (Fin (d+1)),zp K x.1.1 x.1.2 x.2=s then
   let x:=Classical.choose h
   ((Equiv.Perm.sign x.2:ℤ):ZMod p)*K.ori x.1.1
  else 0
 have horiSD_eval:∀ (σ:Fin (d+1)->K.V) (hσ:σ∈K.top) (π:Equiv.Perm (Fin (d+1))),
  oriSD (zp K σ hσ π)=((Equiv.Perm.sign π:ℤ):ZMod p)*K.ori σ:=by
  intro σ hσ π;have hex:∃ x:{σ // σ∈K.top} × Equiv.Perm (Fin (d+1)),zp K x.1.1 x.1.2 x.2=zp K σ hσ π:=⟨(⟨σ,hσ⟩,π),rfl⟩;dsimp only[oriSD];rw[dif_pos hex];have hspec:=Classical.choose_spec hex;obtain ⟨h1,h2⟩:=zcx K (Classical.choose hex).1.2 hσ hspec;rw[h1,h2]
 exact {
  V:=zbs K
  act:=actSD
  act_zero:=hact_zero
  act_add:=hact_add
  act_free:=hact_free
  ord:=fun A=>A.val.card
  ord_act:=fun g A=>card_image_of_injective _ (K.act_inj g)
  top:=topSD
  top_mono:=fun s hs=>by
   obtain ⟨⟨⟨σ,hσ⟩,π⟩,_,rfl⟩:=Finset.mem_image.mp hs;intro a b hab;change (zp K σ hσ π a).val.card< (zp K σ hσ π b).val.card;rw[zak,zak];exact Nat.add_lt_add_right hab 1
  top_act:=fun g s hs=>by
   obtain ⟨⟨⟨σ,hσ⟩,π⟩,_,rfl⟩:=Finset.mem_image.mp hs;rw[hsd_act g σ hσ π];exact Finset.mem_image.mpr ⟨(⟨_,K.top_act g σ hσ⟩,π),Finset.mem_univ _,rfl⟩
  ori:=oriSD
  ori_act:=fun g s hs=>by
   obtain ⟨⟨⟨σ,hσ⟩,π⟩,_,rfl⟩:=Finset.mem_image.mp hs;rw[hsd_act g σ hσ π,horiSD_eval,horiSD_eval,K.ori_act g σ hσ]
  isBdry:=fun _ => False
  isBdry_act:=fun _ _ h=>h
  bdry_mod_p:=fun τ _ => by
   have hinj_pair:Set.InjOn (fun x:{σ // σ∈K.top} × Equiv.Perm (Fin (d+1)) =>
    zp K x.1.1 x.1.2 x.2) (topPairs:Set _):=fun x _ y _ hxy=>by
    obtain ⟨h1,h2⟩:=zcx K x.1.2 y.1.2 hxy;exact Prod.ext (Subtype.ext h1) h2
   rw[sum_image hinj_pair];rw[sum_comm]
   refine sum_eq_zero fun i _ => ?_
   have hprod:topPairs=Finset.univ ×ˢ Finset.univ:=by ext x;simp[topPairs]
   rw[hprod,Finset.sum_product]
   by_cases hi_last:i.val< d
   ·
    refine sum_eq_zero fun σ _ => ?_
    let i':Fin (d+1):=⟨i.val+1,by omega⟩
    have hii':i≠ i':=fun h=>by have:=congrArg Fin.val h;simp[i'] at this
    let sw:Equiv.Perm (Fin (d+1)):=Equiv.swap i i'
    have hpres:∀ π:Equiv.Perm (Fin (d+1)),
     (fun j:Fin d=>zp K σ.1 σ.2 (π*sw) (i.succAbove j)) =
     (fun j:Fin d=>zp K σ.1 σ.2 π (i.succAbove j)):=by
     intro π;funext j;apply Subtype.ext;ext v;simp only[zp,Finset.mem_image,mem_filter,Finset.mem_univ,true_and,Equiv.Perm.mul_apply];have hj_ne:i.succAbove j≠ i:=i.succAbove_ne j
     constructor
     . rintro ⟨a,ha,rfl⟩
       refine ⟨sw a,?_,rfl⟩
       by_cases hlt:(i.succAbove j).val< i.val
       . have ha_ne1:a≠ i:=fun hh=>by subst hh;omega
         have ha_ne2:a≠ i':=fun hh=>by subst hh;simp[i'] at ha;omega
         rwa[Equiv.swap_apply_of_ne_of_ne ha_ne1 ha_ne2]
       . have hge:i.val+1≤ (i.succAbove j).val:=by
          have:(i.succAbove j).val≠ i.val:=fun hh=>hj_ne (Fin.ext hh)
          omega
         by_cases ha1:a=i
         . subst ha1;simp[sw,i'];omega
         . by_cases ha2:a=i'
           . subst ha2;simp[sw];omega
           . rwa[Equiv.swap_apply_of_ne_of_ne ha1 ha2]
     . rintro ⟨a,ha,rfl⟩
       refine ⟨sw a,?_,by simp[sw]⟩
       by_cases hlt:(i.succAbove j).val< i.val
       . have ha_ne1:a≠ i:=fun hh=>by subst hh;omega
         have ha_ne2:a≠ i':=fun hh=>by subst hh;simp[i'] at ha;omega
         rwa[Equiv.swap_apply_of_ne_of_ne ha_ne1 ha_ne2]
       . have hge:i.val+1≤ (i.succAbove j).val:=by
          have:(i.succAbove j).val≠ i.val:=fun hh=>hj_ne (Fin.ext hh)
          omega
         by_cases ha1:a=i
         . subst ha1;simp[sw,i'];omega
         . by_cases ha2:a=i'
           . subst ha2;simp[sw];omega
           . rwa[Equiv.swap_apply_of_ne_of_ne ha1 ha2]
    have hfactor:∑ π:Equiv.Perm (Fin (d+1)),
     (if (fun j:Fin d=>zp K σ.1 σ.2 π (i.succAbove j))=τ
      then (-1:ZMod p) ^ i.val*oriSD (zp K σ.1 σ.2 π) else 0) =
     (((-1:ZMod p) ^ i.val)*K.ori σ.1) *
      ((∑ π∈Finset.univ.filter (fun π=>(fun j=>zp K σ.1 σ.2 π (i.succAbove j))=τ),(Equiv.Perm.sign π:ℤ):ℤ):ZMod p):=by
     rw[Int.cast_sum,mul_sum,sum_filter]
     refine sum_congr rfl fun π _ => ?_
     split_ifs
     . rw[horiSD_eval];ring
     . ring
    rw[hfactor]
    suffices hz:(∑ π∈Finset.univ.filter (fun π=>(fun j=>zp K σ.1 σ.2 π (i.succAbove j))=τ),(Equiv.Perm.sign π:ℤ))=0 by rw[hz,Int.cast_zero,mul_zero]
    have hneg:∑ π∈Finset.univ.filter (fun π=>(fun j=>zp K σ.1 σ.2 π (i.succAbove j))=τ),
     -(Equiv.Perm.sign π:ℤ) =
     ∑ π∈Finset.univ.filter (fun π=>(fun j=>zp K σ.1 σ.2 π (i.succAbove j))=τ),(Equiv.Perm.sign π:ℤ):=by
     refine sum_bij (fun π _ => π*sw) ?_ ?_ ?_ ?_
     . intro π hπ
       exact mem_filter.mpr ⟨Finset.mem_univ _,by rw[hpres];exact (mem_filter.mp hπ).2⟩
     . intro π₁ _ π₂ _ h;exact mul_right_cancel h
     . intro π hπ
       exact ⟨π*sw,mem_filter.mpr ⟨Finset.mem_univ _,by rw[hpres];exact (mem_filter.mp hπ).2⟩,
        by rw[mul_assoc];simp[sw]⟩
     . intro π _
       rw[map_mul,Equiv.Perm.sign_swap hii']
       simp
    rw[sum_neg_distrib] at hneg;omega
   ·
    have hi_eq:i=Fin.last d:=Fin.ext (by have:=i.isLt;simp[Fin.last];omega)
    subst hi_eq
    by_cases hex:∃ (σ:{σ // σ∈K.top}) (π:Equiv.Perm (Fin (d+1))),(fun j:Fin d=>zp K σ.1 σ.2 π ((Fin.last d).succAbove j))=τ
    . obtain ⟨σ₀,π₀,hτ₀⟩:=hex
      let j₀:Fin (d+1):=π₀ (Fin.last d)
      let τ_K:Fin d->K.V:=fun k=>σ₀.1 (j₀.succAbove k)
      have hmem_range:∀ k:Fin d,∃ r:Fin d,σ₀.1 (π₀ k.castSucc)=τ_K r:=fun k=>by
       have hne:π₀ k.castSucc≠ j₀:=fun h =>
        (Fin.castSucc_ne_last k) (π₀.injective h)
       obtain ⟨r,hr⟩:=Fin.exists_succAbove_eq hne
       exact ⟨r,by simp[τ_K,hr]⟩
      choose ρ_fun hρ_fun using hmem_range
      have hρ_inj:Function.Injective ρ_fun:=fun a b hab=>by
       have h1:σ₀.1 (π₀ a.castSucc)=σ₀.1 (π₀ b.castSucc):=by rw[hρ_fun a,hρ_fun b,hab]
       exact Fin.castSucc_injective d (π₀.injective ((K.top_inj σ₀.2) h1))
      let ρ:Equiv.Perm (Fin d):=Equiv.ofBijective ρ_fun (Finite.injective_iff_bijective.mp hρ_inj);have hρ_eq:∀ k:Fin d,σ₀.1 (π₀ k.castSucc)=τ_K (ρ k):=hρ_fun
      have hmatch_iff:∀ (σ:{σ // σ∈K.top}) (π:Equiv.Perm (Fin (d+1))),
       ((fun k:Fin d=>zp K σ.1 σ.2 π ((Fin.last d).succAbove k))=τ) ↔
       ∃ j:Fin (d+1),(fun k:Fin d=>σ.1 (j.succAbove k))=τ_K ∧
        π=qu j*zm d ρ:=by
       intro σ π
       have hsucc_last:∀ k:Fin d,(Fin.last d).succAbove k=k.castSucc:=fun k=>congrFun Fin.succAbove_last k
       simp only[hsucc_last]
       constructor
       . intro hmatch
         have hsame:(fun k:Fin d=>zp K σ.1 σ.2 π k.castSucc) =
          (fun k:Fin d=>zp K σ₀.1 σ₀.2 π₀ k.castSucc):=by
          rw[hmatch,← hτ₀];funext k;rw[Fin.succAbove_last]
         have hstep:∀ k:Fin d,σ.1 (π k.castSucc)=τ_K (ρ k):=by
          intro k;rw[← hρ_eq k]
          induction hk:k.val generalizing k with
          | zero =>
           have hdpos:0< d:=by have:=k.isLt;omega
           have hk0:k=⟨0,hdpos⟩:=Fin.ext hk
           clear hk;subst hk0
           have hset:=congrArg Subtype.val (congrFun hsame ⟨0,hdpos⟩)
           have h1:(zp K σ.1 σ.2 π (⟨0,hdpos⟩:Fin d).castSucc).val =
            {σ.1 (π (⟨0,hdpos⟩:Fin d).castSucc)}:=by
            ext x;simp only[zp,Finset.mem_image,mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,Fin.val_castSucc,Nat.le_zero]
            constructor
            . rintro ⟨a,ha,rfl⟩
              have ha0:a=(⟨0,hdpos⟩:Fin d).castSucc:=Fin.ext ha;rw[ha0]
            . rintro rfl;exact ⟨⟨0,Nat.zero_lt_succ d⟩,rfl,rfl⟩
           have h2:(zp K σ₀.1 σ₀.2 π₀ (⟨0,hdpos⟩:Fin d).castSucc).val =
            {σ₀.1 (π₀ (⟨0,hdpos⟩:Fin d).castSucc)}:=by
            ext x;simp only[zp,Finset.mem_image,mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,Fin.val_castSucc,Nat.le_zero]
            constructor
            . rintro ⟨a,ha,rfl⟩
              have ha0:a=(⟨0,hdpos⟩:Fin d).castSucc:=Fin.ext ha;rw[ha0]
            . rintro rfl;exact ⟨⟨0,Nat.zero_lt_succ d⟩,rfl,rfl⟩
           rw[h1,h2] at hset;exact Finset.singleton_injective hset
          | succ n _ =>
           let k':Fin d:=⟨n,by omega⟩
           have hmem1:σ.1 (π k.castSucc)∈(zp K σ.1 σ.2 π k.castSucc).val :=(wj K σ.2 π k.castSucc k.castSucc).mpr le_rfl
           have hnot1:σ.1 (π k.castSucc) ∉ (zp K σ.1 σ.2 π k'.castSucc).val:=by
            rw[wj];change ¬ k.val≤ n;omega
           rw[congrArg Subtype.val (congrFun hsame k)] at hmem1;rw[congrArg Subtype.val (congrFun hsame k')] at hnot1;obtain ⟨a,ha_le,ha_eq⟩:=Finset.mem_image.mp hmem1;have ha_le':a.val≤ k.val:=(mem_filter.mp ha_le).2
           have hak:a=k.castSucc:=by
            by_contra hne
            have han:a.val≤ n:=by
             have:a.val≠ k.val:=fun hh=>hne (Fin.ext hh);omega
            exact hnot1 (ha_eq ▸ (wj K σ₀.2 π₀ k'.castSucc a).mpr han)
           rw[hak] at ha_eq;exact ha_eq.symm
         let j:Fin (d+1):=π (Fin.last d)
         have hrange:Set.range (fun k:Fin d=>σ.1 (j.succAbove k))=Set.range τ_K:=by
          ext v;constructor
          . rintro ⟨k,rfl⟩
            have hne:j.succAbove k≠ j:=j.succAbove_ne k
            have hne':π.symm (j.succAbove k)≠ Fin.last d:=fun hh =>
             hne (by simpa[j] using congrArg π hh)
            have hlt:(π.symm (j.succAbove k)).val< d:=by
             have:=(π.symm (j.succAbove k)).isLt
             have:(π.symm (j.succAbove k)).val≠ d:=fun hh=>hne' (Fin.ext hh)
             omega
            let a:Fin d:=⟨(π.symm (j.succAbove k)).val,hlt⟩;have ha_eq:a.castSucc=π.symm (j.succAbove k):=Fin.ext rfl
            refine ⟨ρ a,?_⟩
            rw[← hstep a,ha_eq,Equiv.apply_symm_apply]
          . rintro ⟨k,rfl⟩
            have hne:π (ρ.symm k).castSucc≠ j:=fun hh =>
             Fin.castSucc_ne_last _ (π.injective hh)
            obtain ⟨r,hr⟩:=Fin.exists_succAbove_eq hne
            exact ⟨r,by dsimp only;rw[hr,hstep (ρ.symm k)];simp⟩
         have hmono1:StrictMono (K.ord ∘ fun k:Fin d=>σ.1 (j.succAbove k)) :=(K.top_mono σ.1 σ.2).comp (Fin.strictMono_succAbove j)
         have hmono2:StrictMono (K.ord ∘ τ_K) :=(K.top_mono σ₀.1 σ₀.2).comp (Fin.strictMono_succAbove j₀)
         have hface_eq:(fun k:Fin d=>σ.1 (j.succAbove k))=τ_K :=K.strictMono_eq_of_range_eq hmono1 hmono2 hrange
         refine ⟨j,hface_eq,?_⟩
         ext k
         by_cases hk:k.val< d
         . have hk_eq:k=(⟨k.val,hk⟩:Fin d).castSucc:=Fin.ext rfl
           rw[hk_eq,Equiv.Perm.mul_apply]
           have hext:zm d ρ (⟨k.val,hk⟩:Fin d).castSucc =(ρ ⟨k.val,hk⟩).castSucc:=by simp[zm,hk]
           rw[hext,q0]
           have h1:σ.1 (π (⟨k.val,hk⟩:Fin d).castSucc)=σ.1 (j.succAbove (ρ ⟨k.val,hk⟩)):=by
            rw[hstep,← congrFun hface_eq (ρ ⟨k.val,hk⟩)]
           exact congrArg Fin.val ((K.top_inj σ.2) h1)
         . have hk_eq:k=Fin.last d:=Fin.ext (by have:=k.isLt;simp[Fin.last];omega)
           rw[hk_eq,Equiv.Perm.mul_apply]
           have hext:zm d ρ (Fin.last d)=Fin.last d:=by simp[zm,Fin.last]
           rw[hext,zaw]
       . rintro ⟨j,hface_eq,rfl⟩
         rw[← hτ₀];funext k;rw[Fin.succAbove_last]
         apply Subtype.ext;ext v
         simp only[zp,Finset.mem_image,mem_filter,Finset.mem_univ,true_and,Fin.val_castSucc,Equiv.Perm.mul_apply]
         constructor
         . rintro ⟨a,ha,rfl⟩
           have ha_lt:a.val< d:=by have:=k.isLt;omega
           have ha_eq:a=(⟨a.val,ha_lt⟩:Fin d).castSucc:=Fin.ext rfl;rw[ha_eq]
           have hext:zm d ρ (⟨a.val,ha_lt⟩:Fin d).castSucc =(ρ ⟨a.val,ha_lt⟩).castSucc:=by simp[zm,ha_lt]
           rw[hext,q0,congrFun hface_eq,← hρ_eq];exact ⟨(⟨a.val,ha_lt⟩:Fin d).castSucc,ha,rfl⟩
         . rintro ⟨a,ha,rfl⟩
           have ha_lt:a.val< d:=by have:=k.isLt;omega
           have ha_eq:a=(⟨a.val,ha_lt⟩:Fin d).castSucc:=Fin.ext rfl
           refine ⟨a,ha,?_⟩
           rw[ha_eq]
           have hext:zm d ρ (⟨a.val,ha_lt⟩:Fin d).castSucc =(ρ ⟨a.val,ha_lt⟩).castSucc:=by simp[zm,ha_lt]
           rw[hext,q0,congrFun hface_eq,← hρ_eq]
      have hinner:∀ σ:{σ // σ∈K.top},
       ∑ π:Equiv.Perm (Fin (d+1)),
        (if (fun k:Fin d=>zp K σ.1 σ.2 π ((Fin.last d).succAbove k))=τ
         then (-1:ZMod p) ^ (Fin.last d).val*oriSD (zp K σ.1 σ.2 π) else 0) =
       ((Equiv.Perm.sign ρ:ℤ):ZMod p) *
        ∑ j:Fin (d+1),
         if (fun k:Fin d=>σ.1 (j.succAbove k))=τ_K then
          ((-1:ZMod p) ^ j.val)*K.ori σ.1
         else 0:=by
       intro σ;rw[mul_sum]
       by_cases hexj:∃ j:Fin (d+1),(fun k:Fin d=>σ.1 (j.succAbove k))=τ_K
       . obtain ⟨j,hj⟩:=hexj
         have hj_uniq:∀ j':Fin (d+1),(fun k:Fin d=>σ.1 (j'.succAbove k))=τ_K->j'=j:=by
          intro j' hj'
          by_contra hne
          obtain ⟨r,hr⟩:=Fin.exists_succAbove_eq (show j≠ j' from Ne.symm hne)
          have hmem:σ.1 j∈Set.range τ_K:=⟨r,by rw[← congrFun hj' r,hr]⟩
          obtain ⟨s,hs⟩:=hmem
          have h1:σ.1 (j.succAbove s)=σ.1 j:=by rw[congrFun hj s,hs]
          exact j.succAbove_ne s ((K.top_inj σ.2) h1)
         let π_j:=qu j*zm d ρ;rw[sum_eq_single π_j,sum_eq_single j]
         . rw[if_pos ((hmatch_iff σ π_j).mpr ⟨j,hj,rfl⟩),if_pos hj,horiSD_eval]
           have hsign:((Equiv.Perm.sign π_j:ℤ):ZMod p) =
            ((-1:ZMod p) ^ (d - j.val))*((Equiv.Perm.sign ρ:ℤ):ZMod p):=by
            simp only[π_j,map_mul,zdc,za6,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one];push_cast;rfl
           rw[hsign]
           have hpow:((-1:ZMod p) ^ (Fin.last d).val)*((-1:ZMod p) ^ (d - j.val)) =
            (-1:ZMod p) ^ j.val:=by
            have h1:(Fin.last d).val+(d - j.val)=(d - j.val)+(d - j.val)+j.val:=by
             simp[Fin.last];have:=j.isLt;omega
            rw[← pow_add,h1,pow_add,← two_mul,pow_mul]
            simp
           calc (-1:ZMod p) ^ (Fin.last d).val *
                 ((-1:ZMod p) ^ (d - j.val)*((Equiv.Perm.sign ρ:ℤ):ZMod p)*K.ori σ.1)
               = (((-1:ZMod p) ^ (Fin.last d).val)*((-1:ZMod p) ^ (d - j.val))) *
                 (((Equiv.Perm.sign ρ:ℤ):ZMod p)*K.ori σ.1):=by ring
             _ = ((Equiv.Perm.sign ρ:ℤ):ZMod p)*((-1:ZMod p) ^ j.val*K.ori σ.1):=by
                 rw[hpow];ring
         . intro j' _ hj'ne
           rw[if_neg (fun h=>hj'ne (hj_uniq j' h)),mul_zero]
         . intro h;exact (h (Finset.mem_univ j)).elim
         . intro π' _ hπ'ne
           rw[if_neg];intro hmatch;obtain ⟨j',hj',hπ'eq⟩:=(hmatch_iff σ π').mp hmatch;rw[hj_uniq j' hj'] at hπ'eq;exact hπ'ne hπ'eq
         . intro h;exact (h (Finset.mem_univ π_j)).elim
       . push Not at hexj
         rw[sum_eq_zero,sum_eq_zero]
         . intro j _;rw[if_neg (hexj j),mul_zero]
         . intro π _
           rw[if_neg];intro hmatch;obtain ⟨j,hj,_⟩:=(hmatch_iff σ π).mp hmatch;exact hexj j hj
      simp_rw[hinner];rw[← mul_sum];have hK_bdry:=K.bdry_mod_p τ_K (hclosed τ_K);rw[← sum_attach K.top] at hK_bdry
      have hfin_eq:(Finset.univ:Finset {σ // σ∈K.top})=K.top.attach:=by
       ext x;simp
      rw[hfin_eq,hK_bdry,mul_zero]
    . push Not at hex
      refine sum_eq_zero fun σ _ => sum_eq_zero fun π _ => ?_
      rw[if_neg (hex σ π)]
 }
noncomputable def zb8 {p d:ℕ} [NeZero p] {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 (K:RelPseudo p d) (pos:K.V->E) (A:zbs K):E :=
 (A.val.card:ℝ)⁻¹•∑ v∈A.val,pos v
lemma za0 {p d:ℕ} [NeZero p] {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 (K:RelPseudo p d) (pos:K.V->E) {A B:zbs K} {D:ℝ} (hD:0≤ D)
 (hAB:A.val⊆B.val) (hBcard:B.val.card≤ d+1)
 (hdiam:∀ u∈B.val,∀ v∈B.val,‖pos u - pos v‖≤ D) :
 ‖zb8 K pos B - zb8 K pos A‖≤ ((d:ℝ)/((d:ℝ)+1))*D:=by
 by_cases heq:A.val=B.val
 . have:A=B:=Subtype.ext heq
   subst this;rw[sub_self,norm_zero];positivity
 . have hApos:0< A.val.card:=A.2.1.card_pos
   have hBpos:0< B.val.card:=B.2.1.card_pos
   have hdiff_ne:(B.val \ A.val).Nonempty:=by
    by_contra hemp
    rw[Finset.not_nonempty_iff_eq_empty,Finset.sdiff_eq_empty_iff_subset] at hemp;exact heq (Finset.Subset.antisymm hAB hemp)
   have hdiff_pos:0< (B.val \ A.val).card:=hdiff_ne.card_pos
   have hcard_split:(B.val \ A.val).card+A.val.card=B.val.card:=by
    rw[card_sdiff,Finset.inter_eq_left.mpr hAB]
    have:=Finset.card_le_card hAB;omega
   have hsum_split:∑ v∈B.val,pos v=(∑ v∈B.val \ A.val,pos v)+∑ v∈A.val,pos v:=by
    rw[Finset.sum_sdiff hAB]
   set a:ℝ:=(A.val.card:ℝ)
   set b:ℝ:=(B.val.card:ℝ)
   set c:ℝ:=((B.val \ A.val).card:ℝ)
   have ha_pos:0< a:=Nat.cast_pos.mpr hApos;have hb_pos:0< b:=Nat.cast_pos.mpr hBpos;have hc_pos:0< c:=Nat.cast_pos.mpr hdiff_pos
   have hca:c+a=b:=by
    dsimp only[a,b,c];exact_mod_cast hcard_split
   have hdecomp:zb8 K pos B - zb8 K pos A =
    (c/b)•(c⁻¹•(∑ v∈B.val \ A.val,pos v) - a⁻¹•(∑ v∈A.val,pos v)):=by
    simp only[zb8,hsum_split,smul_add,smul_sub,smul_smul]
    have h1:(c/b)*c⁻¹=b⁻¹:=by field_simp [hb_pos.ne',hc_pos.ne']
    have h2:b⁻¹ - a⁻¹=-((c/b)*a⁻¹):=by
     field_simp [ha_pos.ne',hb_pos.ne'];linarith
    rw[h1,sub_eq_add_neg,add_assoc];change b⁻¹•∑ v∈B.val \ A.val,pos v+(b⁻¹•∑ v∈A.val,pos v+-(a⁻¹•∑ v∈A.val,pos v)) =b⁻¹•∑ v∈B.val \ A.val,pos v - (c/b*a⁻¹)•∑ v∈A.val,pos v;rw[sub_eq_add_neg]
    congr 1
    rw[← sub_eq_add_neg,← sub_smul,h2,neg_smul]
   rw[hdecomp,norm_smul,Real.norm_of_nonneg (div_nonneg hc_pos.le hb_pos.le)]
   have havg_bound:‖c⁻¹•(∑ v∈B.val \ A.val,pos v) - a⁻¹•(∑ v∈A.val,pos v)‖≤ D:=by
    have hrew:c⁻¹•(∑ v∈B.val \ A.val,pos v) - a⁻¹•(∑ v∈A.val,pos v) =
     (c*a)⁻¹•∑ u∈B.val \ A.val,∑ v∈A.val,(pos u - pos v):=by
     simp only[sum_sub_distrib,sum_const,smul_sub]
     have hsum1:∑ x∈B.val \ A.val,A.val.card•pos x=a•∑ x∈B.val \ A.val,pos x:=by
      simp_rw[← Nat.cast_smul_eq_nsmul ℝ];rw[← smul_sum]
     have hsum2:(B.val \ A.val).card•∑ v∈A.val,pos v=c•∑ v∈A.val,pos v:=by
      rw[← Nat.cast_smul_eq_nsmul ℝ]
     rw[hsum1,hsum2,smul_smul,smul_smul]
     have h1:(c*a)⁻¹*a=c⁻¹:=by field_simp [ha_pos.ne',hc_pos.ne']
     have h2:(c*a)⁻¹*c=a⁻¹:=by field_simp [ha_pos.ne',hc_pos.ne']
     rw[h1,h2]
    rw[hrew,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg hc_pos.le ha_pos.le))]
    calc (c*a)⁻¹*‖∑ u∈B.val \ A.val,∑ v∈A.val,(pos u - pos v)‖
        ≤ (c*a)⁻¹*∑ u∈B.val \ A.val,‖∑ v∈A.val,(pos u - pos v)‖:=by
          gcongr;exact norm_sum_le _ _
      _ ≤ (c*a)⁻¹*∑ u∈B.val \ A.val,∑ v∈A.val,‖pos u - pos v‖:=by
          gcongr with u _;exact norm_sum_le _ _
      _ ≤ (c*a)⁻¹*∑ u∈B.val \ A.val,∑ _v∈A.val,D:=by
          gcongr with u hu v hv
          exact hdiam u (mem_sdiff.mp hu).1 v (hAB hv)
      _ = D:=by
          simp only[sum_const,nsmul_eq_mul];change (c*a)⁻¹*(c*(a*D))=D
          field_simp [ha_pos.ne',hc_pos.ne']
   have hratio:c/b≤ (d:ℝ)/((d:ℝ)+1):=by
    have ha1:(1:ℝ)≤ a:=by dsimp only[a];exact_mod_cast hApos
    have hb_le:b≤ (d:ℝ)+1:=by dsimp only[b];exact_mod_cast hBcard
    rw[div_le_div_iff₀ hb_pos (by positivity)]
    nlinarith
   exact mul_le_mul hratio havg_bound (norm_nonneg _) (by positivity)
def zc {V:Type*} {m N:ℕ} (σ:Fin m->V) (t:Fin N) (r:Fin m) :
 Fin (m+1)->V × Fin (N+1):=fun k =>
 if h:k.val≤ r.val then (σ ⟨k.val,by omega⟩,⟨t.val,by omega⟩)
 else (σ ⟨k.val - 1,by omega⟩,⟨t.val+1,by omega⟩)
lemma wi {V:Type*} {m N:ℕ} {σ₁ σ₂:Fin m->V} {t₁ t₂:Fin N}
 {r₁ r₂:Fin m} (h:zc σ₁ t₁ r₁=zc σ₂ t₂ r₂) :
 σ₁=σ₂/\t₁=t₂/\r₁=r₂:=by
 have hm:0< m:=Nat.pos_of_ne_zero (fun hm0=>by subst hm0;exact r₁.elim0)
 have ht:t₁=t₂:=by
  have h0:=congrArg (fun p=>p.2.val) (congrFun h ⟨0,Nat.zero_lt_succ _⟩)
  simp only[zc,Nat.zero_le,↓reduceDIte] at h0;exact Fin.ext h0
 subst ht
 have hr:r₁=r₂:=by
  by_contra hne
  rcases lt_or_gt_of_ne (fun hh=>hne (Fin.ext hh)) with hlt | hgt
  . have hk:=congrArg Prod.snd (congrFun h ⟨r₁.val+1,by omega⟩)
    simp only[zc,show ¬ r₁.val+1≤ r₁.val by omega,show r₁.val+1≤ r₂.val by omega,↓reduceDIte] at hk
    have:=congrArg Fin.val hk;dsimp at this;omega
  . have hk:=congrArg Prod.snd (congrFun h ⟨r₂.val+1,by omega⟩)
    simp only[zc,show ¬ r₂.val+1≤ r₂.val by omega,show r₂.val+1≤ r₁.val by omega,↓reduceDIte] at hk
    have:=congrArg Fin.val hk;dsimp at this;omega
 subst hr
 refine ⟨?_,rfl,rfl⟩
 funext i
 by_cases hi:i.val≤ r₁.val
 . have hk:=congrArg Prod.fst (congrFun h ⟨i.val,by omega⟩)
   simp only[zc,dif_pos hi] at hk;exact hk
 . have hk:=congrArg Prod.fst (congrFun h ⟨i.val+1,by omega⟩)
   simp only[zc,show ¬ i.val+1≤ r₁.val by omega,↓reduceDIte] at hk
   simpa[Nat.add_sub_cancel] using hk
lemma z3 {V:Type*} {d N:ℕ} (σ:Fin (d+1)->V) (t:Fin N) :
 (fun j:Fin (d+1)=>zc σ t ⟨0,Nat.zero_lt_succ d⟩ ((⟨0,Nat.zero_lt_succ _⟩:Fin (d+2)).succAbove j)) =fun j=>(σ j,⟨t.val+1,by omega⟩):=by
 funext j;rw[show (⟨0,Nat.zero_lt_succ (d+1)⟩:Fin (d+2))=0 from rfl,Fin.succAbove_zero];simp only[zc,Fin.val_succ]
 rw[dif_neg (by omega)]
 simp
lemma qb {V:Type*} {d N:ℕ} (σ:Fin (d+1)->V) (t:Fin N) :
 (fun j:Fin (d+1)=>zc σ t (Fin.last d) ((Fin.last (d+1)).succAbove j)) =fun j=>(σ j,⟨t.val,by omega⟩):=by
 funext j;rw[Fin.succAbove_last];simp only[zc,Fin.val_castSucc,Fin.val_last]
 rw[dif_pos (by have:=j.isLt;omega)]
lemma zci {V:Type*} {d N:ℕ} (σ:Fin (d+1)->V) (t:Fin N)
 (r:Fin (d+1)) (hr:1≤ r.val) :
 (fun j:Fin (d+1)=>zc σ t r ((⟨r.val,by omega⟩:Fin (d+2)).succAbove j)) =
 (fun j:Fin (d+1)=>zc σ t ⟨r.val - 1,by omega⟩ ((⟨r.val,by omega⟩:Fin (d+2)).succAbove j)):=by
 funext j;simp only[zc]
 by_cases hj:j.val< r.val
 . have hlt:j.castSucc< (⟨r.val,by omega⟩:Fin (d+2)):=hj
   rw[Fin.succAbove_of_castSucc_lt _ _ hlt]
   simp only[Fin.val_castSucc,show j.val≤ r.val by omega,show j.val≤ r.val - 1 by omega,↓reduceDIte]
 . have hge:(⟨r.val,by omega⟩:Fin (d+2))≤ j.castSucc:=by change r.val≤ j.val;omega
   rw[Fin.succAbove_of_le_castSucc _ _ hge]
   simp only[Fin.val_succ,show ¬ j.val+1≤ r.val by omega,show ¬ j.val+1≤ r.val - 1 by omega,↓reduceDIte]
lemma wk {V:Type*} {d N:ℕ} (σ:Fin (d+1)->V) (t:Fin N)
 (r:Fin (d+1)) (k:Fin (d+2)) (hk:k.val< r.val) :
 (fun j:Fin (d+1)=>zc σ t r (k.succAbove j)) =
  zc (fun a:Fin d=>σ ((⟨k.val,by omega⟩:Fin (d+1)).succAbove a)) t
   ⟨r.val - 1,by have:=r.isLt;omega⟩:=by
 funext j;simp only[zc]
 by_cases hj:j.val< k.val
 . have h1:j.castSucc< k:=hj
   rw[Fin.succAbove_of_castSucc_lt _ _ h1]
   simp only[Fin.val_castSucc,show j.val≤ r.val by omega,show j.val≤ r.val - 1 by omega,↓reduceDIte]
   have h2:(⟨j.val,by omega⟩:Fin d).castSucc< (⟨k.val,by omega⟩:Fin (d+1)):=hj
   rw[Fin.succAbove_of_castSucc_lt _ _ h2];rfl
 . by_cases hjr:j.val≤ r.val - 1
   . have h1:k≤ j.castSucc:=by change k.val≤ j.val;omega
     rw[Fin.succAbove_of_le_castSucc _ _ h1]
     simp only[Fin.val_succ,show j.val+1≤ r.val by omega,dif_pos hjr,↓reduceDIte]
     have h2:(⟨k.val,by omega⟩:Fin (d+1))≤ (⟨j.val,by omega⟩:Fin d).castSucc:=by
      change k.val≤ j.val;omega
     rw[Fin.succAbove_of_le_castSucc _ _ h2];rfl
   . have h1:k≤ j.castSucc:=by change k.val≤ j.val;omega
     rw[Fin.succAbove_of_le_castSucc _ _ h1]
     simp only[Fin.val_succ,show ¬ j.val+1≤ r.val by omega,dif_neg hjr,↓reduceDIte]
     have h2:(⟨k.val,by omega⟩:Fin (d+1))≤ (⟨j.val - 1,by omega⟩:Fin d).castSucc:=by
      change k.val≤ j.val - 1;omega
     rw[Fin.succAbove_of_le_castSucc _ _ h2]
     congr 1;exact congrArg σ (Fin.ext (by dsimp;omega))
lemma wl {V:Type*} {d N:ℕ} (σ:Fin (d+1)->V) (t:Fin N)
 (r:Fin (d+1)) (k:Fin (d+2)) (hk:r.val+1< k.val) :
 (fun j:Fin (d+1)=>zc σ t r (k.succAbove j)) =
  zc (fun a:Fin d=>σ ((⟨k.val - 1,by omega⟩:Fin (d+1)).succAbove a)) t
   ⟨r.val,by have:=k.isLt;omega⟩:=by
 funext j;simp only[zc]
 by_cases hjr:j.val≤ r.val
 . have h1:j.castSucc< k:=by change j.val< k.val;omega
   rw[Fin.succAbove_of_castSucc_lt _ _ h1];simp only[Fin.val_castSucc,dif_pos hjr]
   have h2:(⟨j.val,by omega⟩:Fin d).castSucc< (⟨k.val - 1,by omega⟩:Fin (d+1)):=by
    change j.val< k.val - 1;omega
   rw[Fin.succAbove_of_castSucc_lt _ _ h2];rfl
 . by_cases hjk:j.val< k.val
   . have h1:j.castSucc< k:=hjk
     rw[Fin.succAbove_of_castSucc_lt _ _ h1];simp only[Fin.val_castSucc,dif_neg hjr]
     have h2:(⟨j.val - 1,by omega⟩:Fin d).castSucc< (⟨k.val - 1,by omega⟩:Fin (d+1)):=by
      change j.val - 1< k.val - 1;omega
     rw[Fin.succAbove_of_castSucc_lt _ _ h2];rfl
   . have h1:k≤ j.castSucc:=by change k.val≤ j.val;omega
     rw[Fin.succAbove_of_le_castSucc _ _ h1]
     simp only[Fin.val_succ,show ¬ j.val+1≤ r.val by omega,dif_neg hjr,↓reduceDIte]
     have h2:(⟨k.val - 1,by omega⟩:Fin (d+1))≤ (⟨j.val - 1,by omega⟩:Fin d).castSucc:=by
      change k.val - 1≤ j.val - 1;omega
     rw[Fin.succAbove_of_le_castSucc _ _ h2]
     congr 1;exact congrArg σ (Fin.ext (by dsimp;omega))
noncomputable def zo {p d:ℕ} [NeZero p] (K:RelPseudo p d)
 (N:ℕ) (hN:1≤ N):RelPseudo p (d+1):=by
 classical
 let topTriples:Finset ({σ // σ∈K.top} × Fin N × Fin (d+1)):=Finset.univ
 let topP:Finset (Fin (d+2)->K.V × Fin (N+1)) :=topTriples.image fun x=>zc x.1.1 x.2.1 x.2.2
 let oriP:(Fin (d+2)->K.V × Fin (N+1))->ZMod p:=fun s =>
  if h:∃ x:{σ // σ∈K.top} × Fin N × Fin (d+1),zc x.1.1 x.2.1 x.2.2=s then
   let x:=Classical.choose h
   ((-1:ZMod p) ^ x.2.2.val)*K.ori x.1.1
  else 0
 have horiP_eval:∀ (σ:Fin (d+1)->K.V) (hσ:σ∈K.top) (t:Fin N) (r:Fin (d+1)),
  oriP (zc σ t r)=((-1:ZMod p) ^ r.val)*K.ori σ:=by
  intro σ hσ t r;have hex:∃ x:{σ // σ∈K.top} × Fin N × Fin (d+1),zc x.1.1 x.2.1 x.2.2=zc σ t r:=⟨(⟨σ,hσ⟩,t,r),rfl⟩;dsimp only[oriP];rw[dif_pos hex];obtain ⟨h1,h2,h3⟩:=wi (Classical.choose_spec hex);rw[h1,h3]
 have hstair_act:∀ (g:ZMod p) (σ:Fin (d+1)->K.V) (t:Fin N) (r:Fin (d+1)),
  (fun k=>(K.act g (zc σ t r k).1,(zc σ t r k).2)) =zc (fun i=>K.act g (σ i)) t r:=by
  intro g σ t r;funext k;simp only[zc];split_ifs <;> rfl
 let isBdryP:(Fin (d+1)->K.V × Fin (N+1))->Prop:=fun τ =>
  (∀ k,(τ k).2.val=0)\/(∀ k,(τ k).2.val=N) ∨
  (∃ (τ_K:Fin d->K.V) (t:Fin N) (r:Fin d),K.isBdry τ_K/\τ=zc τ_K t r)
 have hinj_trip:Set.InjOn (fun x:{σ // σ∈K.top} × Fin N × Fin (d+1) =>
  zc x.1.1 x.2.1 x.2.2) (topTriples:Set _):=fun x _ y _ hxy=>by
  obtain ⟨h1,h2,h3⟩:=wi hxy;exact Prod.ext (Subtype.ext h1) (Prod.ext h2 h3)
 exact {
  V:=K.V × Fin (N+1)
  act:=fun g x=>(K.act g x.1,x.2)
  act_zero:=fun x=>Prod.ext (K.act_zero x.1) rfl
  act_add:=fun g h x=>Prod.ext (K.act_add g h x.1) rfl
  act_free:=fun g x hx=>K.act_free g x.1 (congrArg Prod.fst hx)
  ord:=fun x=>K.ord x.1*(N+1)+x.2.val
  ord_act:=fun g x=>by simp[K.ord_act]
  top:=topP
  top_mono:=fun s hs=>by
   obtain ⟨⟨⟨σ,hσ⟩,t,r⟩,_,rfl⟩:=Finset.mem_image.mp hs;intro a b hab
   change K.ord (zc σ t r a).1*(N+1)+(zc σ t r a).2.val <
    K.ord (zc σ t r b).1*(N+1)+(zc σ t r b).2.val
   simp only[zc]
   split_ifs with ha hb hb
   . have hlt:K.ord (σ ⟨a.val,by omega⟩)< K.ord (σ ⟨b.val,by omega⟩) :=K.top_mono σ hσ (show (⟨a.val,by omega⟩:Fin (d+1))< ⟨b.val,by omega⟩ from hab)
     nlinarith
   . have hle:K.ord (σ ⟨a.val,by omega⟩)≤ K.ord (σ ⟨b.val - 1,by omega⟩):=by
      rcases eq_or_lt_of_le (show a.val≤ b.val - 1 by omega) with heq | hlt
      . have:(⟨a.val,by omega⟩:Fin (d+1))=⟨b.val - 1,by omega⟩:=Fin.ext heq
        rw[this]
      . exact (K.top_mono σ hσ hlt).le
     nlinarith
   . omega
   . have hlt:K.ord (σ ⟨a.val - 1,by omega⟩)< K.ord (σ ⟨b.val - 1,by omega⟩) :=
      K.top_mono σ hσ (show (⟨a.val - 1,by omega⟩:Fin (d+1))< ⟨b.val - 1,by omega⟩ by
       change a.val - 1< b.val - 1;omega)
     nlinarith
  top_act:=fun g s hs=>by
   obtain ⟨⟨⟨σ,hσ⟩,t,r⟩,_,rfl⟩:=Finset.mem_image.mp hs;rw[hstair_act];exact Finset.mem_image.mpr ⟨(⟨_,K.top_act g σ hσ⟩,t,r),Finset.mem_univ _,rfl⟩
  ori:=oriP
  ori_act:=fun g s hs=>by
   obtain ⟨⟨⟨σ,hσ⟩,t,r⟩,_,rfl⟩:=Finset.mem_image.mp hs
   change oriP (fun k=>(K.act g (zc σ t r k).1,(zc σ t r k).2))=oriP (zc σ t r)
   rw[hstair_act,horiP_eval _ (K.top_act g σ hσ),horiP_eval _ hσ,K.ori_act g σ hσ]
  isBdry:=isBdryP
  isBdry_act:=fun g τ hτ=>by
   rcases hτ with h0 | hN' | ⟨τ_K,t,r,hbd,rfl⟩
   . exact Or.inl h0
   . exact Or.inr (Or.inl hN')
   . refine Or.inr (Or.inr ⟨fun i=>K.act g (τ_K i),t,r,K.isBdry_act g τ_K hbd,?_⟩)
     funext k;simp only[zc];split_ifs <;> rfl
  bdry_mod_p:=fun τ hnotBdry=>by
   rw[sum_image hinj_trip]
   by_cases hconst:∃ t₀:Fin (N+1),∀ j:Fin (d+1),(τ j).2=t₀
   . obtain ⟨t₀,ht₀⟩:=hconst
     have ht0_pos:0< t₀.val:=by
      by_contra! hle
      exact hnotBdry (Or.inl fun j=>by rw[ht₀ j];omega)
     have ht0_lt:t₀.val< N:=by
      by_contra! hge
      have hlt:=t₀.isLt
      exact hnotBdry (Or.inr (Or.inl fun j=>by rw[ht₀ j];omega))
     let σ_τ:Fin (d+1)->K.V:=fun j=>(τ j).1
     by_cases hσ_mem:σ_τ∈K.top
     . let x₁:{σ // σ∈K.top} × Fin N × Fin (d+1) :=(⟨σ_τ,hσ_mem⟩,⟨t₀.val - 1,by omega⟩,⟨0,Nat.zero_lt_succ d⟩)
       let x₂:{σ // σ∈K.top} × Fin N × Fin (d+1) :=(⟨σ_τ,hσ_mem⟩,⟨t₀.val,ht0_lt⟩,Fin.last d)
       have hx12:x₁≠ x₂:=fun h=>by
        have:=congrArg (fun x=>x.2.1.val) h
        dsimp[x₁,x₂] at this;omega
       have hzero_other:∀ x∈topTriples,x≠ x₁->x≠ x₂->
        (∑ k:Fin (d+2),
         if (fun j=>zc x.1.1 x.2.1 x.2.2 (k.succAbove j))=τ
         then (-1:ZMod p) ^ k.val*oriP (zc x.1.1 x.2.1 x.2.2) else 0)=0:=by
        intro ⟨⟨σ,hσ⟩,t,r⟩ _ hne1 hne2
        refine sum_eq_zero fun k _ => ?_
        rw[if_neg];intro hmatch
        by_cases h1:r.val=0/\k.val=0
        . have hr0:r=⟨0,Nat.zero_lt_succ d⟩:=Fin.ext h1.1
          have hk0:k=⟨0,Nat.zero_lt_succ _⟩:=Fin.ext h1.2;subst hr0;subst hk0;rw[z3] at hmatch
          have ht_eq:t=⟨t₀.val - 1,by omega⟩:=by
           have:=congrArg (fun f=>(f ⟨0,Nat.zero_lt_succ d⟩).2.val) hmatch
           rw[ht₀] at this;dsimp at this;exact Fin.ext (by change t.val=t₀.val - 1;omega)
          have hσ_eq:σ=σ_τ:=by funext j;exact congrArg (fun f=>(f j).1) hmatch
          exact hne1 (Prod.ext (Subtype.ext hσ_eq) (Prod.ext ht_eq rfl))
        . by_cases h2:r.val=d/\k.val=d+1
          . have hrd:r=Fin.last d:=Fin.ext h2.1
            have hkd:k=Fin.last (d+1):=Fin.ext h2.2;subst hrd;subst hkd;rw[qb] at hmatch
            have ht_eq:t=⟨t₀.val,ht0_lt⟩:=by
             have:=congrArg (fun f=>(f ⟨0,Nat.zero_lt_succ d⟩).2.val) hmatch
             rw[ht₀] at this;dsimp at this;exact Fin.ext this
            have hσ_eq:σ=σ_τ:=by funext j;exact congrArg (fun f=>(f j).1) hmatch
            exact hne2 (Prod.ext (Subtype.ext hσ_eq) (Prod.ext ht_eq rfl))
          ·
           have hex_a:∃ a:Fin (d+2),a.val≤ r.val/\a≠ k:=by
            by_cases hr0:r.val=0
            . exact ⟨⟨0,Nat.zero_lt_succ _⟩,by change 0≤ r.val;omega,fun hh=>h1 ⟨hr0,by rw[← hh]⟩⟩
            . by_cases hk0:k.val=0
              . exact ⟨⟨1,by omega⟩,by change 1≤ r.val;omega,fun hh=>by have:=congrArg Fin.val hh;change 1=k.val at this;omega⟩
              . exact ⟨⟨0,Nat.zero_lt_succ _⟩,by change 0≤ r.val;omega,fun hh=>hk0 (by rw[← hh])⟩
           have hex_b:∃ b:Fin (d+2),r.val< b.val/\b≠ k:=by
            by_cases hrd:r.val=d
            . exact ⟨Fin.last (d+1),by simp[Fin.last];omega,fun hh=>h2 ⟨hrd,by rw[← hh];simp[Fin.last]⟩⟩
            . by_cases hkd:k.val=d+1
              . exact ⟨⟨d,by omega⟩,by change r.val< d;have:=r.isLt;omega,fun hh=>by have:=congrArg Fin.val hh;change d=k.val at this;omega⟩
              . exact ⟨Fin.last (d+1),by simp[Fin.last];have:=r.isLt;omega,fun hh=>hkd (by rw[← hh];simp[Fin.last])⟩
           obtain ⟨a,ha_le,ha_ne⟩:=hex_a;obtain ⟨b,hb_gt,hb_ne⟩:=hex_b;obtain ⟨ja,hja⟩:=Fin.exists_succAbove_eq ha_ne;obtain ⟨jb,hjb⟩:=Fin.exists_succAbove_eq hb_ne
           have hta:=congrArg (fun f=>(f ja).2.val) hmatch
           have htb:=congrArg (fun f=>(f jb).2.val) hmatch
           dsimp only at hta htb
           rw[hja,ht₀] at hta;rw[hjb,ht₀] at htb
           simp only[zc,dif_pos ha_le,show ¬ b.val≤ r.val by omega,↓reduceDIte] at hta htb
           omega
       have hsum_pair:∑ x∈topTriples,
        (∑ k:Fin (d+2),
         if (fun j=>zc x.1.1 x.2.1 x.2.2 (k.succAbove j))=τ
         then (-1:ZMod p) ^ k.val*oriP (zc x.1.1 x.2.1 x.2.2) else 0) =
        (∑ k:Fin (d+2),
         if (fun j=>zc x₁.1.1 x₁.2.1 x₁.2.2 (k.succAbove j))=τ
         then (-1:ZMod p) ^ k.val*oriP (zc x₁.1.1 x₁.2.1 x₁.2.2) else 0) +
        (∑ k:Fin (d+2),
         if (fun j=>zc x₂.1.1 x₂.2.1 x₂.2.2 (k.succAbove j))=τ
         then (-1:ZMod p) ^ k.val*oriP (zc x₂.1.1 x₂.2.1 x₂.2.2) else 0):=by
        rw[← sum_subset (show ({x₁,x₂}:Finset _)⊆topTriples from Finset.subset_univ _)]
        . exact sum_pair hx12
        . intro x hx hnot
          simp only[Finset.mem_insert,Finset.mem_singleton,not_or] at hnot;exact hzero_other x hx hnot.1 hnot.2
       rw[hsum_pair]
       have hv1:(∑ k:Fin (d+2),
        if (fun j=>zc x₁.1.1 x₁.2.1 x₁.2.2 (k.succAbove j))=τ
        then (-1:ZMod p) ^ k.val*oriP (zc x₁.1.1 x₁.2.1 x₁.2.2) else 0)=K.ori σ_τ:=by
        rw[sum_eq_single ⟨0,Nat.zero_lt_succ _⟩]
        . have hm1:(fun j=>zc x₁.1.1 x₁.2.1 x₁.2.2 ((⟨0,Nat.zero_lt_succ _⟩:Fin (d+2)).succAbove j))=τ:=by
           dsimp only[x₁];rw[z3];funext j
           apply Prod.ext
           . rfl
           . rw[ht₀ j];exact Fin.ext (by dsimp;omega)
          rw[if_pos hm1,horiP_eval _ hσ_mem];simp[x₁]
        . intro k _ hkne
          rw[if_neg];intro hm;have h0_ne:(⟨0,Nat.zero_lt_succ _⟩:Fin (d+2))≠ k:=hkne.symm;obtain ⟨j0,hj0⟩:=Fin.exists_succAbove_eq h0_ne
          have ht0':=congrArg (fun f=>(f j0).2.val) hm
          dsimp only at ht0'
          rw[hj0,ht₀] at ht0';simp only[x₁,zc,Nat.le_zero,↓reduceDIte] at ht0';omega
        . intro h;exact (h (Finset.mem_univ _)).elim
       have hv2:(∑ k:Fin (d+2),
        if (fun j=>zc x₂.1.1 x₂.2.1 x₂.2.2 (k.succAbove j))=τ
        then (-1:ZMod p) ^ k.val*oriP (zc x₂.1.1 x₂.2.1 x₂.2.2) else 0)=-K.ori σ_τ:=by
        rw[sum_eq_single (Fin.last (d+1))]
        . have hm2:(fun j=>zc x₂.1.1 x₂.2.1 x₂.2.2 ((Fin.last (d+1)).succAbove j))=τ:=by
           dsimp only[x₂];rw[qb];funext j
           apply Prod.ext
           . rfl
           . rw[ht₀ j]
          rw[if_pos hm2,horiP_eval _ hσ_mem]
          have hpow:(-1:ZMod p) ^ (Fin.last (d+1)).val*(-1:ZMod p) ^ (Fin.last d).val=-1:=by
           simp only[Fin.val_last,← pow_add]
           have:d+1+d=2*d+1:=by omega
           rw[this,pow_succ,pow_mul];simp
          calc (-1:ZMod p) ^ (Fin.last (d+1)).val*((-1:ZMod p) ^ (Fin.last d).val*K.ori σ_τ)
              = ((-1:ZMod p) ^ (Fin.last (d+1)).val*(-1:ZMod p) ^ (Fin.last d).val)*K.ori σ_τ:=by ring
            _ = -K.ori σ_τ:=by rw[hpow];ring
        . intro k _ hkne
          rw[if_neg];intro hm;have hlast_ne:Fin.last (d+1)≠ k:=hkne.symm;obtain ⟨j1,hj1⟩:=Fin.exists_succAbove_eq hlast_ne
          have ht1':=congrArg (fun f=>(f j1).2.val) hm
          dsimp only at ht1'
          rw[hj1,ht₀] at ht1'
          simp only[x₂,zc,Fin.val_last,show ¬ d+1≤ d by omega,↓reduceDIte] at ht1'
          omega
        . intro h;exact (h (Finset.mem_univ _)).elim
       rw[hv1,hv2,add_neg_cancel]
     ·
      refine sum_eq_zero fun ⟨⟨σ,hσ⟩,t,r⟩ _ => sum_eq_zero fun k _ => ?_
      rw[if_neg];intro hmatch
      by_cases h1:r.val=0/\k.val=0
      . have hr0:r=⟨0,Nat.zero_lt_succ d⟩:=Fin.ext h1.1
        have hk0:k=⟨0,Nat.zero_lt_succ _⟩:=Fin.ext h1.2;subst hr0;subst hk0;rw[z3] at hmatch
        have:σ=σ_τ:=by funext j;exact congrArg (fun f=>(f j).1) hmatch
        exact hσ_mem (this ▸ hσ)
      . by_cases h2:r.val=d/\k.val=d+1
        . have hrd:r=Fin.last d:=Fin.ext h2.1
          have hkd:k=Fin.last (d+1):=Fin.ext h2.2;subst hrd;subst hkd;rw[qb] at hmatch
          have:σ=σ_τ:=by funext j;exact congrArg (fun f=>(f j).1) hmatch
          exact hσ_mem (this ▸ hσ)
        . have hex_a:∃ a:Fin (d+2),a.val≤ r.val/\a≠ k:=by
           by_cases hr0:r.val=0
           . exact ⟨⟨0,Nat.zero_lt_succ _⟩,by change 0≤ r.val;omega,fun hh=>h1 ⟨hr0,by rw[← hh]⟩⟩
           . by_cases hk0:k.val=0
             . exact ⟨⟨1,by omega⟩,by change 1≤ r.val;omega,fun hh=>by have:=congrArg Fin.val hh;change 1=k.val at this;omega⟩
             . exact ⟨⟨0,Nat.zero_lt_succ _⟩,by change 0≤ r.val;omega,fun hh=>hk0 (by rw[← hh])⟩
          have hex_b:∃ b:Fin (d+2),r.val< b.val/\b≠ k:=by
           by_cases hrd:r.val=d
           . exact ⟨Fin.last (d+1),by simp[Fin.last];omega,fun hh=>h2 ⟨hrd,by rw[← hh];simp[Fin.last]⟩⟩
           . by_cases hkd:k.val=d+1
             . exact ⟨⟨d,by omega⟩,by change r.val< d;have:=r.isLt;omega,fun hh=>by have:=congrArg Fin.val hh;change d=k.val at this;omega⟩
             . exact ⟨Fin.last (d+1),by simp[Fin.last];have:=r.isLt;omega,fun hh=>hkd (by rw[← hh];simp[Fin.last])⟩
          obtain ⟨a,ha_le,ha_ne⟩:=hex_a;obtain ⟨b,hb_gt,hb_ne⟩:=hex_b;obtain ⟨ja,hja⟩:=Fin.exists_succAbove_eq ha_ne;obtain ⟨jb,hjb⟩:=Fin.exists_succAbove_eq hb_ne
          have hta:=congrArg (fun f=>(f ja).2.val) hmatch
          have htb:=congrArg (fun f=>(f jb).2.val) hmatch
          dsimp only at hta htb
          rw[hja,ht₀] at hta;rw[hjb,ht₀] at htb
          simp only[zc,dif_pos ha_le,show ¬ b.val≤ r.val by omega,↓reduceDIte] at hta htb
          omega
   ·
    by_cases hside:∃ (τ_K:Fin d->K.V) (t:Fin N) (r':Fin d),τ=zc τ_K t r'
    . obtain ⟨τ_K,t,r',hτ_eq⟩:=hside
      have hnotK:¬ K.isBdry τ_K:=fun hb=>hnotBdry (Or.inr (Or.inr ⟨τ_K,t,r',hb,hτ_eq⟩))
      have htri:topTriples=Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ):=by
       ext x;simp[topTriples]
      rw[htri,Finset.sum_product]
      have hper_σ:∀ σ:{σ // σ∈K.top},
       ∑ y∈(Finset.univ:Finset (Fin N)) ×ˢ (Finset.univ:Finset (Fin (d+1))),
        (∑ k:Fin (d+2),
         if (fun j=>zc σ.1 y.1 y.2 (k.succAbove j))=τ
         then (-1:ZMod p) ^ k.val*oriP (zc σ.1 y.1 y.2) else 0) =
       -((-1:ZMod p) ^ r'.val) *
        ∑ j:Fin (d+1),
         if (fun a:Fin d=>σ.1 (j.succAbove a))=τ_K then
          ((-1:ZMod p) ^ j.val)*K.ori σ.1
         else 0:=by
       intro σ
       have hτ_dup:(τ ⟨r'.val,by omega⟩).1=(τ ⟨r'.val+1,by omega⟩).1:=by
        rw[hτ_eq];simp[zc]
       rw[Finset.sum_product];rw[sum_eq_single t]
       ·
        have hside_iff:∀ (r:Fin (d+1)) (k:Fin (d+2)),
         (fun a:Fin (d+1)=>zc σ.1 t r (k.succAbove a))=τ ↔
         (∃ hlt:k.val< r.val,r.val=r'.val+1 ∧
          (fun a:Fin d=>σ.1 ((⟨k.val,lt_trans hlt r.isLt⟩:Fin (d+1)).succAbove a))=τ_K) ∨
         (r.val+1< k.val/\r.val=r'.val ∧
          (fun a:Fin d=>σ.1 ((⟨k.val - 1,by have:=k.isLt;omega⟩:Fin (d+1)).succAbove a))=τ_K):=by
         intro r k
         constructor
         . intro hmatch
           by_cases hlt:k.val< r.val
           . rw[wk σ.1 t r k hlt,hτ_eq] at hmatch
             obtain ⟨h1,_,h3⟩:=wi hmatch
             have hr_eq:r.val=r'.val+1:=by
              have:=congrArg Fin.val h3;dsimp at this;omega
             exact Or.inl ⟨hlt,hr_eq,h1⟩
           . by_cases hgt:r.val+1< k.val
             . rw[wl σ.1 t r k hgt,hτ_eq] at hmatch
               obtain ⟨h1,_,h3⟩:=wi hmatch
               have hr_eq:r.val=r'.val:=by
                have:=congrArg Fin.val h3;dsimp at this;exact this
               exact Or.inr ⟨hgt,hr_eq,h1⟩
             ·
              exfalso
              have hord_inj:∀ a b:Fin (d+1),a≠ b->
               (zc σ.1 t r (k.succAbove a)).1≠ (zc σ.1 t r (k.succAbove b)).1:=by
               intro a b hab heq
               have hka_ne:k.succAbove a≠ k.succAbove b:=fun h=>hab (k.succAbove_right_injective h)
               have hka_ne_k:k.succAbove a≠ k:=k.succAbove_ne a;have hkb_ne_k:k.succAbove b≠ k:=k.succAbove_ne b;simp only[zc] at heq
               split_ifs at heq with h1 h2 h2
               . exact hka_ne (Fin.ext (by simpa using congrArg Fin.val ((K.top_inj σ.2) heq)))
               . have:=congrArg Fin.val ((K.top_inj σ.2) heq);dsimp at this
                 have ha_r:(k.succAbove a).val=r.val:=by omega
                 have hb_r:(k.succAbove b).val=r.val+1:=by omega
                 have:k.val=r.val\/k.val=r.val+1:=by omega
                 rcases this with hk1 | hk2
                 . exact hka_ne_k (Fin.ext (by omega))
                 . exact hkb_ne_k (Fin.ext (by omega))
               . have:=congrArg Fin.val ((K.top_inj σ.2) heq);dsimp at this
                 have hb_r:(k.succAbove b).val=r.val:=by omega
                 have ha_r:(k.succAbove a).val=r.val+1:=by omega
                 have:k.val=r.val\/k.val=r.val+1:=by omega
                 rcases this with hk1 | hk2
                 . exact hkb_ne_k (Fin.ext (by omega))
                 . exact hka_ne_k (Fin.ext (by omega))
               . have:=congrArg Fin.val ((K.top_inj σ.2) heq);dsimp at this
                 exact hka_ne (Fin.ext (by omega))
              have hne_idx:(⟨r'.val,by omega⟩:Fin (d+1))≠ ⟨r'.val+1,by omega⟩:=fun h=>by
               have:=congrArg Fin.val h;dsimp at this;omega
              have h1:=hord_inj _ _ hne_idx;rw[congrFun hmatch,congrFun hmatch] at h1;exact h1 hτ_dup
         . rintro (⟨hlt,hr_eq,hface⟩ | ⟨hgt,hr_eq,hface⟩)
           . rw[wk σ.1 t r k hlt,hτ_eq,hface]
             congr 1;exact Fin.ext (by dsimp;omega)
           . rw[wl σ.1 t r k hgt,hτ_eq,hface]
             congr 1;exact Fin.ext hr_eq
        rw[mul_sum]
        let r_hi:Fin (d+1):=⟨r'.val+1,by omega⟩
        let r_lo:Fin (d+1):=⟨r'.val,by omega⟩
        have hr_ne:r_hi≠ r_lo:=fun h=>by have:=congrArg Fin.val h;simp[r_hi,r_lo] at this
        have hsum_r:∑ r:Fin (d+1),
         (∑ k:Fin (d+2),
          if (fun a=>zc σ.1 t r (k.succAbove a))=τ
          then (-1:ZMod p) ^ k.val*oriP (zc σ.1 t r) else 0) =
         (∑ k:Fin (d+2),
          if (fun a=>zc σ.1 t r_hi (k.succAbove a))=τ
          then (-1:ZMod p) ^ k.val*oriP (zc σ.1 t r_hi) else 0) +
         (∑ k:Fin (d+2),
          if (fun a=>zc σ.1 t r_lo (k.succAbove a))=τ
          then (-1:ZMod p) ^ k.val*oriP (zc σ.1 t r_lo) else 0):=by
         rw[← sum_subset (show ({r_hi,r_lo}:Finset _)⊆Finset.univ from Finset.subset_univ _)]
         . exact sum_pair hr_ne
         . intro r _ hnot
           simp only[Finset.mem_insert,Finset.mem_singleton,not_or] at hnot
           refine sum_eq_zero fun k _ => ?_
           rw[if_neg];intro hm
           rcases (hside_iff r k).mp hm with ⟨_,hreq,_⟩ | ⟨_,hreq,_⟩
           . exact hnot.1 (Fin.ext hreq)
           . exact hnot.2 (Fin.ext hreq)
        rw[hsum_r]
        rw[← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j:Fin (d+1)=>j.val≤ r'.val)]
        congr 1
        ·
         have hzero1:∀ k:Fin (d+2),¬ k.val≤ r'.val->
          (if (fun a=>zc σ.1 t r_hi (k.succAbove a))=τ
           then (-1:ZMod p) ^ k.val*oriP (zc σ.1 t r_hi) else 0)=0:=by
          intro k hk;rw[if_neg];intro hm
          rcases (hside_iff r_hi k).mp hm with ⟨hlt,_,_⟩ | ⟨_,heq,_⟩
          . simp[r_hi] at hlt;omega
          . simp[r_hi] at heq
         rw[← sum_subset (Finset.filter_subset (fun k:Fin (d+2)=>k.val≤ r'.val) Finset.univ)
          (fun k _ hnot=>hzero1 k (by simpa[mem_filter] using hnot))]
         refine sum_bij (fun k hk=>⟨k.val,by have:=(mem_filter.mp hk).2;omega⟩) ?_ ?_ ?_ ?_
         . intro k hk;exact mem_filter.mpr ⟨Finset.mem_univ _,(mem_filter.mp hk).2⟩
         . intro k₁ _ k₂ _ heq;exact Fin.ext (by simpa using congrArg Fin.val heq)
         . intro j hj
           refine ⟨j.castSucc,mem_filter.mpr ⟨Finset.mem_univ _,(mem_filter.mp hj).2⟩,Fin.ext rfl⟩
         . intro k hk
           have hkle:k.val≤ r'.val:=(mem_filter.mp hk).2
           have hiff:(fun a=>zc σ.1 t r_hi (k.succAbove a))=τ ↔
            (fun a:Fin d=>σ.1 ((⟨k.val,by omega⟩:Fin (d+1)).succAbove a))=τ_K:=by
            rw[hside_iff]
            constructor
            . rintro (⟨_,_,hf⟩ | ⟨_,heq,_⟩)
              . exact hf
              . simp[r_hi] at heq
            . intro hf;exact Or.inl ⟨by simp[r_hi];omega,rfl,hf⟩
           rw[horiP_eval _ σ.2]
           by_cases h2:(fun a:Fin d=>σ.1 ((⟨k.val,by omega⟩:Fin (d+1)).succAbove a))=τ_K
           . rw[if_pos (hiff.mpr h2),if_pos h2]
             simp only[r_hi,pow_succ];ring
           . rw[if_neg (fun h=>h2 (hiff.mp h)),if_neg h2,mul_zero]
        ·
         have hzero2:∀ k:Fin (d+2),¬ r'.val+1< k.val->
          (if (fun a=>zc σ.1 t r_lo (k.succAbove a))=τ
           then (-1:ZMod p) ^ k.val*oriP (zc σ.1 t r_lo) else 0)=0:=by
          intro k hk;rw[if_neg];intro hm
          rcases (hside_iff r_lo k).mp hm with ⟨_,heq,_⟩ | ⟨hgt,_,_⟩
          . simp[r_lo] at heq
          . simp[r_lo] at hgt;omega
         rw[← sum_subset (Finset.filter_subset (fun k:Fin (d+2)=>r'.val+1< k.val) Finset.univ)
          (fun k _ hnot=>hzero2 k (by simpa[mem_filter] using hnot))]
         refine sum_bij (fun k hk=>⟨k.val - 1,by have:=k.isLt;have:=(mem_filter.mp hk).2;omega⟩) ?_ ?_ ?_ ?_
         . intro k hk
           have:=(mem_filter.mp hk).2
           exact mem_filter.mpr ⟨Finset.mem_univ _,by dsimp;omega⟩
         . intro k₁ hk₁ k₂ hk₂ heq
           have h1:=(mem_filter.mp hk₁).2;have h2:=(mem_filter.mp hk₂).2;have hv:=congrArg Fin.val heq;dsimp at hv
           exact Fin.ext (by omega)
         . intro j hj
           have hjgt:¬ j.val≤ r'.val:=(mem_filter.mp hj).2
           refine ⟨j.succ,mem_filter.mpr ⟨Finset.mem_univ _,by simp;omega⟩,Fin.ext (by simp)⟩
         . intro k hk
           have hkgt:r'.val+1< k.val:=(mem_filter.mp hk).2
           have hiff:(fun a=>zc σ.1 t r_lo (k.succAbove a))=τ ↔
            (fun a:Fin d=>σ.1 ((⟨k.val - 1,by omega⟩:Fin (d+1)).succAbove a))=τ_K:=by
            rw[hside_iff]
            constructor
            . rintro (⟨_,heq,_⟩ | ⟨_,_,hf⟩)
              . simp[r_lo] at heq
              . exact hf
            . intro hf;exact Or.inr ⟨by simp[r_lo];omega,rfl,hf⟩
           rw[horiP_eval _ σ.2]
           by_cases h2:(fun a:Fin d=>σ.1 ((⟨k.val - 1,by omega⟩:Fin (d+1)).succAbove a))=τ_K
           . rw[if_pos (hiff.mpr h2),if_pos h2]
             have hkpow:(-1:ZMod p) ^ k.val=-((-1:ZMod p) ^ (k.val - 1)):=by
              have:k.val=(k.val - 1)+1:=by omega
              conv_lhs=>rw[this,pow_succ]
              ring
             rw[hkpow];simp only[r_lo];ring
           . rw[if_neg (fun h=>h2 (hiff.mp h)),if_neg h2,mul_zero]
       . intro t' _ ht'ne
         refine sum_eq_zero fun r _ => sum_eq_zero fun k _ => ?_
         rw[if_neg];intro hm
         have ht0_t:(τ ⟨0,Nat.zero_lt_succ d⟩).2.val=t.val:=by rw[hτ_eq];simp[zc]
         have hlast_t:(τ (Fin.last d)).2.val=t.val+1:=by
          rw[hτ_eq];simp[zc,Fin.last];rw[dif_neg (by have:=r'.isLt;omega)]
         have h0:=congrArg (fun f=>(f ⟨0,Nat.zero_lt_succ d⟩).2.val) hm
         have h1:=congrArg (fun f=>(f (Fin.last d)).2.val) hm
         dsimp only at h0 h1
         rw[ht0_t] at h0;rw[hlast_t] at h1;simp only[zc] at h0 h1
         split_ifs at h0 <;> split_ifs at h1 <;> exact ht'ne (Fin.ext (by dsimp at h0 h1;omega))
       . intro h;exact (h (Finset.mem_univ t)).elim
      simp_rw[hper_σ];rw[← mul_sum];have hK_bdry:=K.bdry_mod_p τ_K hnotK;rw[← sum_attach K.top] at hK_bdry
      have hfin_eq:(Finset.univ:Finset {σ // σ∈K.top})=K.top.attach:=by ext x;simp
      rw[hfin_eq,hK_bdry,mul_zero]
    ·
     have hsum_eq:∑ x∈topTriples,
      (∑ k:Fin (d+2),
       if (fun j=>zc x.1.1 x.2.1 x.2.2 (k.succAbove j))=τ
       then (-1:ZMod p) ^ k.val*oriP (zc x.1.1 x.2.1 x.2.2) else 0) =
      ∑ σ:{σ // σ∈K.top},∑ t:Fin N,∑ r:Fin (d+1),∑ k:Fin (d+2),
       if (fun j=>zc σ.1 t r (k.succAbove j))=τ
       then (-1:ZMod p) ^ k.val*oriP (zc σ.1 t r) else 0:=by
      have h1:topTriples=Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ):=by ext x;simp[topTriples]
      rw[h1,Finset.sum_product]
      exact sum_congr rfl fun σ _ => Finset.sum_product _ _ _
     rw[hsum_eq]
     refine sum_eq_zero fun σ _ => sum_eq_zero fun t _ => ?_
     have honly_diag:∀ (r:Fin (d+1)) (k:Fin (d+2)),
      (fun j=>zc σ.1 t r (k.succAbove j))=τ->
      (k.val=r.val/\1≤ r.val)\/(k.val=r.val+1/\r.val< d):=by
      intro r k hm
      by_cases hlt:k.val< r.val
      . exfalso;rw[wk σ.1 t r k hlt] at hm
        exact hside ⟨_,t,⟨r.val - 1,by omega⟩,hm.symm⟩
      . by_cases hgt:r.val+1< k.val
        . exfalso;rw[wl σ.1 t r k hgt] at hm
          exact hside ⟨_,t,⟨r.val,by omega⟩,hm.symm⟩
        . by_cases hkr:k.val=r.val
          . by_cases hr0:r.val=0
            . exfalso
              have hr0':r=⟨0,Nat.zero_lt_succ d⟩:=Fin.ext hr0
              have hk0':k=⟨0,Nat.zero_lt_succ _⟩:=Fin.ext (by omega)
              subst hr0';subst hk0';rw[z3] at hm
              exact hconst ⟨⟨t.val+1,by omega⟩,fun j=>by rw[← hm]⟩
            . exact Or.inl ⟨hkr,by omega⟩
          . have hkr1:k.val=r.val+1:=by omega
            by_cases hrd:r.val=d
            . exfalso
              have hrd':r=Fin.last d:=Fin.ext hrd
              have hkd':k=Fin.last (d+1):=Fin.ext (by simp[Fin.last];omega)
              subst hrd';subst hkd';rw[qb] at hm
              exact hconst ⟨⟨t.val,by omega⟩,fun j=>by rw[← hm]⟩
            . exact Or.inr ⟨hkr1,by omega⟩
     rw[sum_comm]
     refine sum_eq_zero fun k _ => ?_
     by_cases hk_mid:1≤ k.val/\k.val≤ d
     . let r₁:Fin (d+1):=⟨k.val,by omega⟩
       let r₂:Fin (d+1):=⟨k.val - 1,by omega⟩
       have hr12:r₁≠ r₂:=fun h=>by have:=congrArg Fin.val h;simp[r₁,r₂] at this;omega
       rw[← sum_subset (show ({r₁,r₂}:Finset _)⊆Finset.univ from Finset.subset_univ _)]
       . rw[sum_pair hr12]
         have hdiag:=zci σ.1 t r₁ hk_mid.1
         have hkeq:(⟨r₁.val,by omega⟩:Fin (d+2))=k:=Fin.ext rfl
         rw[hkeq] at hdiag
         have hr2eq:(⟨r₁.val - 1,by omega⟩:Fin (d+1))=r₂:=Fin.ext rfl
         rw[hr2eq] at hdiag;rw[hdiag,horiP_eval _ σ.2,horiP_eval _ σ.2]
         split_ifs
         . have hpow:(-1:ZMod p) ^ r₁.val+(-1:ZMod p) ^ r₂.val=0:=by
            have:r₁.val=r₂.val+1:=by simp[r₁,r₂];omega
            rw[this,pow_succ];ring
           calc (-1:ZMod p) ^ k.val*((-1:ZMod p) ^ r₁.val*K.ori σ.1) +
                 (-1:ZMod p) ^ k.val*((-1:ZMod p) ^ r₂.val*K.ori σ.1)
               = (-1:ZMod p) ^ k.val*(((-1:ZMod p) ^ r₁.val+(-1:ZMod p) ^ r₂.val)*K.ori σ.1):=by ring
             _ = 0:=by rw[hpow,zero_mul,mul_zero]
         . simp
       . intro r _ hnot
         simp only[Finset.mem_insert,Finset.mem_singleton,not_or] at hnot;rw[if_neg];intro hm
         rcases honly_diag r k hm with ⟨h1,_⟩ | ⟨h1,_⟩
         . exact hnot.1 (Fin.ext h1.symm)
         . exact hnot.2 (Fin.ext (by simp[r₂];omega))
     . refine sum_eq_zero fun r _ => ?_
       rw[if_neg];intro hm
       rcases honly_diag r k hm with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega
 }
lemma w2 {N K:ℕ}
 (P:Fin K->(Fin N->ℝ)->ℝ)
 (haff:∀ (k:Fin K) (i:Fin N) (x:Fin N->ℝ),∃ a b:ℝ,∀ t:ℝ,P k (Function.update x i t)=a*t+b)
 (hne:∀ k:Fin K,∃ y:Fin N->ℝ,P k y≠ 0)
 (x₀:Fin N->ℝ) {ε:ℝ} (hε:0< ε) :
 ∃ x:Fin N->ℝ,(∀ i:Fin N,|x i - x₀ i|< ε)/\∀ k:Fin K,P k x≠ 0:=by
 classical
 induction N with
 | zero =>
  refine ⟨x₀,fun i=>i.elim0,fun k=>?_⟩
  obtain ⟨y,hy⟩:=hne k
  have:x₀=y:=funext fun i=>i.elim0
  rwa[this]
 | succ n ih =>
  let A:Fin K->(Fin n->ℝ)->ℝ:=fun k y =>
   P k (Fin.cons (α:=fun _ => ℝ) 1 y) - P k (Fin.cons (α:=fun _ => ℝ) 0 y)
  let B:Fin K->(Fin n->ℝ)->ℝ:=fun k y=>P k (Fin.cons (α:=fun _ => ℝ) 0 y)
  have hAB:∀ (k:Fin K) (t:ℝ) (y:Fin n->ℝ),
   P k (Fin.cons (α:=fun _ => ℝ) t y)=A k y*t+B k y:=by
   intro k t y
   obtain ⟨a,b,hab⟩:=haff k 0 (Fin.cons (α:=fun _ => ℝ) 0 y)
   have hupd:∀ s:ℝ,Function.update (Fin.cons (α:=fun _ => ℝ) 0 y) 0 s =
    Fin.cons (α:=fun _ => ℝ) s y:=fun s=>by
    funext j
    cases j using Fin.cases with
    | zero=>simp
    | succ i=>simp
   have h0:=hab 0;rw[hupd 0] at h0;have h1:=hab 1;rw[hupd 1] at h1;have ht:=hab t;rw[hupd t] at ht;dsimp only[A,B];rw[h0,h1,ht];ring
  have hA_aff:∀ (k:Fin K) (i:Fin n) (y:Fin n->ℝ),
   ∃ a b:ℝ,∀ s:ℝ,A k (Function.update y i s)=a*s+b:=by
   intro k i y
   obtain ⟨a1,b1,h1⟩:=haff k i.succ (Fin.cons (α:=fun _ => ℝ) 1 y)
   obtain ⟨a0,b0,h0⟩:=haff k i.succ (Fin.cons (α:=fun _ => ℝ) 0 y)
   have hupd:∀ (c s:ℝ),Function.update (Fin.cons (α:=fun _ => ℝ) c y) i.succ s =
    Fin.cons (α:=fun _ => ℝ) c (Function.update y i s):=fun c s=>by
    funext j
    cases j using Fin.cases with
    | zero=>simp[Function.update_of_ne (Fin.succ_ne_zero i).symm]
    | succ m =>
     by_cases hm:m=i
     . subst hm;simp
     . simp[Function.update_of_ne hm,Function.update_of_ne (fun h=>hm (Fin.succ_injective _ h))]
   refine ⟨a1 - a0,b1 - b0,fun s=>?_⟩
   dsimp only[A];rw[← hupd 1 s,← hupd 0 s,h1 s,h0 s];ring
  have hB_aff:∀ (k:Fin K) (i:Fin n) (y:Fin n->ℝ),
   ∃ a b:ℝ,∀ s:ℝ,B k (Function.update y i s)=a*s+b:=by
   intro k i y
   obtain ⟨a0,b0,h0⟩:=haff k i.succ (Fin.cons (α:=fun _ => ℝ) 0 y)
   have hupd:∀ s:ℝ,Function.update (Fin.cons (α:=fun _ => ℝ) 0 y) i.succ s =
    Fin.cons (α:=fun _ => ℝ) 0 (Function.update y i s):=fun s=>by
    funext j
    cases j using Fin.cases with
    | zero=>simp[Function.update_of_ne (Fin.succ_ne_zero i).symm]
    | succ m =>
     by_cases hm:m=i
     . subst hm;simp
     . simp[Function.update_of_ne hm,Function.update_of_ne (fun h=>hm (Fin.succ_injective _ h))]
   exact ⟨a0,b0,fun s=>by dsimp only[B];rw[← hupd s,h0 s]⟩
  let Q:Fin K->(Fin n->ℝ)->ℝ:=fun k =>
   if ∃ y,A k y≠ 0 then A k else B k
  have hQ_aff:∀ (k:Fin K) (i:Fin n) (y:Fin n->ℝ),
   ∃ a b:ℝ,∀ s:ℝ,Q k (Function.update y i s)=a*s+b:=fun k i y=>by
   dsimp only[Q];split_ifs
   . exact hA_aff k i y
   . exact hB_aff k i y
  have hQ_ne:∀ k:Fin K,∃ y:Fin n->ℝ,Q k y≠ 0:=fun k=>by
   dsimp only[Q]
   split_ifs with hA
   . exact hA
   . push Not at hA
     obtain ⟨z,hz⟩:=hne k
     refine ⟨Fin.tail z,?_⟩
     have hcons:Fin.cons (α:=fun _ => ℝ) (z 0) (Fin.tail z)=z:=Fin.cons_self_tail z
     rw[← hcons,hAB,hA (Fin.tail z),zero_mul,zero_add] at hz;exact hz
  obtain ⟨y,hy_dist,hy_ne⟩:=ih Q hQ_aff hQ_ne (Fin.tail x₀)
  let bad:Finset ℝ:=Finset.univ.image fun k:Fin K=>-B k y/A k y
  have hinf:(Set.Ioo (x₀ 0 - ε) (x₀ 0+ε)).Infinite:=Set.Ioo_infinite (by linarith)
  obtain ⟨t,ht_in,ht_notbad⟩:=(hinf.sdiff (bad.finite_toSet)).nonempty
  refine ⟨Fin.cons (α:=fun _ => ℝ) t y,?_,?_⟩
  . intro i
    cases i using Fin.cases with
    | zero =>
     simp only[Fin.cons_zero,abs_lt]
     exact ⟨by linarith [ht_in.1],by linarith [ht_in.2]⟩
    | succ m =>
     simpa[Fin.tail] using hy_dist m
  . intro k
    rw[hAB]
    by_cases hAk:A k y=0
    . have hBk:B k y≠ 0:=by
       have hQk:=hy_ne k;dsimp only[Q] at hQk
       split_ifs at hQk with hAex
       . exact (hQk hAk).elim
       . exact hQk
      rw[hAk,zero_mul,zero_add];exact hBk
    . intro hzero
      apply ht_notbad
      rw[Finset.mem_coe]
      refine Finset.mem_image.mpr ⟨k,Finset.mem_univ k,?_⟩
      field_simp [hAk];linarith
lemma w1 {p d:ℕ} [NeZero p] (K:RelPseudo p d)
 (N:ℕ) (hN:1≤ N) (σ₀:Fin (d+1)->K.V) (hσ₀:σ₀∈K.top) :
 (zo K N hN).faceCoeff (fun j=>(σ₀ j,(⟨0,by omega⟩:Fin (N+1))))=-K.ori σ₀:=by
 classical
 unfold RelPseudo.faceCoeff zo
 dsimp only
 let topTriples:Finset ({σ // σ∈K.top} × Fin N × Fin (d+1)):=Finset.univ
 have hinj_trip:Set.InjOn (fun x:{σ // σ∈K.top} × Fin N × Fin (d+1) =>
  zc x.1.1 x.2.1 x.2.2) (topTriples:Set _):=fun x _ y _ hxy=>by
  obtain ⟨h1,h2,h3⟩:=wi hxy;exact Prod.ext (Subtype.ext h1) (Prod.ext h2 h3)
 rw[sum_image hinj_trip]
 let x₀:{σ // σ∈K.top} × Fin N × Fin (d+1):=(⟨σ₀,hσ₀⟩,⟨0,by omega⟩,Fin.last d)
 rw[sum_eq_single x₀]
 . rw[sum_eq_single (Fin.last (d+1))]
   . have hm:(fun j=>zc x₀.1.1 x₀.2.1 x₀.2.2 ((Fin.last (d+1)).succAbove j)) =
      fun j=>(σ₀ j,(⟨0,by omega⟩:Fin (N+1))):=by
      dsimp only[x₀];rw[qb]
     rw[if_pos hm];have hex:∃ x:{σ // σ∈K.top} × Fin N × Fin (d+1),zc x.1.1 x.2.1 x.2.2=zc x₀.1.1 x₀.2.1 x₀.2.2:=⟨x₀,rfl⟩;rw[dif_pos hex];obtain ⟨h1,_,h3⟩:=wi (Classical.choose_spec hex);rw[h1,h3]
     have hpow:(-1:ZMod p) ^ (Fin.last (d+1)).val*(-1:ZMod p) ^ (Fin.last d).val=-1:=by
      simp only[Fin.val_last,← pow_add]
      have:d+1+d=2*d+1:=by omega
      rw[this,pow_succ,pow_mul];simp
     calc (-1:ZMod p) ^ (Fin.last (d+1)).val*((-1:ZMod p) ^ (Fin.last d).val*K.ori σ₀)
         = ((-1:ZMod p) ^ (Fin.last (d+1)).val*(-1:ZMod p) ^ (Fin.last d).val)*K.ori σ₀:=by ring
       _ = -K.ori σ₀:=by rw[hpow];ring
   . intro k _ hkne
     rw[if_neg];intro hm;obtain ⟨j1,hj1⟩:=Fin.exists_succAbove_eq hkne.symm
     have h1:=congrArg (fun f=>(f j1).2.val) hm
     dsimp only at h1
     rw[hj1] at h1
     simp only[x₀,zc,Fin.val_last,show ¬ d+1≤ d by omega,↓reduceDIte] at h1
     omega
   . intro h;exact (h (Finset.mem_univ _)).elim
 . intro ⟨⟨σ,hσ⟩,t,r⟩ _ hne
   refine sum_eq_zero fun k _ => ?_
   rw[if_neg];intro hm
   have hrd:r=Fin.last d/\k=Fin.last (d+1):=by
    by_contra hnot
    have hex_b:∃ b:Fin (d+2),r.val< b.val/\b≠ k:=by
     by_cases hr:r.val=d
     . exact ⟨Fin.last (d+1),by simp[Fin.last];omega,fun hh =>
        hnot ⟨Fin.ext hr,hh.symm⟩⟩
     . by_cases hk:k.val=d+1
       . exact ⟨⟨d,by omega⟩,by change r.val< d;have:=r.isLt;omega,fun hh=>by have:=congrArg Fin.val hh;change d=k.val at this;omega⟩
       . exact ⟨Fin.last (d+1),by simp[Fin.last];have:=r.isLt;omega,fun hh=>hk (by rw[← hh];simp[Fin.last])⟩
    obtain ⟨b,hb_gt,hb_ne⟩:=hex_b;obtain ⟨jb,hjb⟩:=Fin.exists_succAbove_eq hb_ne
    have htb:=congrArg (fun f=>(f jb).2.val) hm
    dsimp only at htb
    rw[hjb] at htb
    simp only[zc,show ¬ b.val≤ r.val by omega,↓reduceDIte] at htb
    omega
   rcases hrd with ⟨rfl,rfl⟩
   rw[qb] at hm
   have ht0:t=⟨0,by omega⟩:=by
    have:=congrArg (fun f=>(f ⟨0,Nat.zero_lt_succ d⟩).2.val) hm
    dsimp at this;exact Fin.ext this
   have hσ_eq:σ=σ₀:=by funext j;exact congrArg (fun f=>(f j).1) hm
   exact hne (Prod.ext (Subtype.ext hσ_eq) (Prod.ext ht0 rfl))
 . intro h;exact (h (Finset.mem_univ _)).elim
lemma zbh {p d:ℕ} [NeZero p] (K:RelPseudo p d)
 (N:ℕ) (hN:1≤ N) (σ₀:Fin (d+1)->K.V) (hσ₀:σ₀∈K.top) :
 (zo K N hN).faceCoeff (fun j=>(σ₀ j,(⟨N,by omega⟩:Fin (N+1))))=K.ori σ₀:=by
 classical
 unfold RelPseudo.faceCoeff zo
 dsimp only
 let topTriples:Finset ({σ // σ∈K.top} × Fin N × Fin (d+1)):=Finset.univ
 have hinj_trip:Set.InjOn (fun x:{σ // σ∈K.top} × Fin N × Fin (d+1) =>
  zc x.1.1 x.2.1 x.2.2) (topTriples:Set _):=fun x _ y _ hxy=>by
  obtain ⟨h1,h2,h3⟩:=wi hxy;exact Prod.ext (Subtype.ext h1) (Prod.ext h2 h3)
 rw[sum_image hinj_trip]
 let x₀:{σ // σ∈K.top} × Fin N × Fin (d+1) :=(⟨σ₀,hσ₀⟩,⟨N - 1,by omega⟩,⟨0,Nat.zero_lt_succ d⟩)
 rw[sum_eq_single x₀]
 . rw[sum_eq_single ⟨0,Nat.zero_lt_succ _⟩]
   . have hm:(fun j=>zc x₀.1.1 x₀.2.1 x₀.2.2 ((⟨0,Nat.zero_lt_succ _⟩:Fin (d+2)).succAbove j)) =
      fun j=>(σ₀ j,(⟨N,by omega⟩:Fin (N+1))):=by
      dsimp only[x₀];rw[z3];funext j
      apply Prod.ext
      . rfl
      . exact Fin.ext (by dsimp;omega)
     rw[if_pos hm];have hex:∃ x:{σ // σ∈K.top} × Fin N × Fin (d+1),zc x.1.1 x.2.1 x.2.2=zc x₀.1.1 x₀.2.1 x₀.2.2:=⟨x₀,rfl⟩;rw[dif_pos hex];obtain ⟨h1,_,h3⟩:=wi (Classical.choose_spec hex);rw[h1,h3];simp[x₀]
   . intro k _ hkne
     rw[if_neg];intro hm;obtain ⟨j0,hj0⟩:=Fin.exists_succAbove_eq hkne.symm
     have h0:=congrArg (fun f=>(f j0).2.val) hm
     dsimp only at h0
     rw[hj0] at h0;simp only[x₀,zc,Nat.le_zero,↓reduceDIte] at h0;omega
   . intro h;exact (h (Finset.mem_univ _)).elim
 . intro ⟨⟨σ,hσ⟩,t,r⟩ _ hne
   refine sum_eq_zero fun k _ => ?_
   rw[if_neg];intro hm
   have hr0:r=⟨0,Nat.zero_lt_succ d⟩/\k=⟨0,Nat.zero_lt_succ _⟩:=by
    by_contra hnot
    have hex_a:∃ a:Fin (d+2),a.val≤ r.val/\a≠ k:=by
     by_cases hr:r.val=0
     . exact ⟨⟨0,Nat.zero_lt_succ _⟩,by change 0≤ r.val;omega,fun hh=>hnot ⟨Fin.ext hr,hh.symm⟩⟩
     . by_cases hk:k.val=0
       . exact ⟨⟨1,by omega⟩,by change 1≤ r.val;omega,fun hh=>by have:=congrArg Fin.val hh;change 1=k.val at this;omega⟩
       . exact ⟨⟨0,Nat.zero_lt_succ _⟩,by change 0≤ r.val;omega,fun hh=>hk (by rw[← hh])⟩
    obtain ⟨a,ha_le,ha_ne⟩:=hex_a;obtain ⟨ja,hja⟩:=Fin.exists_succAbove_eq ha_ne
    have hta:=congrArg (fun f=>(f ja).2.val) hm
    dsimp only at hta
    rw[hja] at hta;simp only[zc,dif_pos ha_le] at hta
    have:=t.isLt;omega
   rcases hr0 with ⟨rfl,rfl⟩
   rw[z3] at hm
   have htN:t=⟨N - 1,by omega⟩:=by
    have:=congrArg (fun f=>(f ⟨0,Nat.zero_lt_succ d⟩).2.val) hm
    dsimp at this;exact Fin.ext (by change t.val=N - 1;omega)
   have hσ_eq:σ=σ₀:=by funext j;exact congrArg (fun f=>(f j).1) hm
   exact hne (Prod.ext (Subtype.ext hσ_eq) (Prod.ext htN rfl))
 . intro h;exact (h (Finset.mem_univ _)).elim
def zl {p:ℕ} [NeZero p] (g:ZMod p) (u:Fin p->ℝ):Fin p->ℝ :=fun i=>u (((finRotate p) ^ g.val).symm i)
lemma zch {p:ℕ} [NeZero p] (u:Fin p->ℝ):zl 0 u=u:=by
 ext i;simp only[zl,ZMod.val_zero,pow_zero];rfl
lemma zbe (p:ℕ) [NeZero p]:(finRotate p) ^ p=1:=by
 rcases p with _ | _ | q
 . exact (NeZero.ne 0 rfl).elim
 . apply Equiv.Perm.ext;intro i;exact Fin.ext (by omega)
 . apply Equiv.Perm.ext;intro i
   have hpow:∀ (n:ℕ) (x:Fin (q+2)),
    (((finRotate (q+2)) ^ n) x).val=(x.val+n) % (q+2):=by
    intro n;induction n with
    | zero=>intro x;simp[Nat.mod_eq_of_lt x.isLt]
    | succ n ih =>
     intro x;rw[pow_succ',Equiv.Perm.mul_apply,finRotate_apply]
     have hadd:∀ y:Fin (q+2),(y+1).val=(y.val+1) % (q+2):=fun y=>rfl
     rw[hadd,ih x,Nat.mod_add_mod,add_assoc]
   apply Fin.ext
   rw[hpow (q+2) i,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt];rfl
lemma zbv {p:ℕ} [NeZero p] (g h:ZMod p) (u:Fin p->ℝ) :
 zl (g+h) u=zl g (zl h u):=by
 ext i;simp only[zl]
 congr 1
 have hpow:(finRotate p) ^ (g+h).val=(finRotate p) ^ g.val*(finRotate p) ^ h.val:=by
  rw[← pow_add,ZMod.val_add]
  have hmod:∀ n:ℕ,(finRotate p) ^ (n % p)=(finRotate p) ^ n:=fun n=>by
   conv_rhs=>rw[← Nat.div_add_mod n p,pow_add,pow_mul,zbe,one_pow,one_mul]
  exact hmod (g.val+h.val)
 rw[hpow]
 show ((finRotate p) ^ g.val*(finRotate p) ^ h.val)⁻¹ i=((finRotate p) ^ h.val)⁻¹ (((finRotate p) ^ g.val)⁻¹ i)
 rw[mul_inv_rev];rfl
def qv {p:ℕ} {V:Type*} (F:V->Fin p->ℝ) (τ:Fin p->V) :
 Matrix (Fin p) (Fin p) ℝ :=
 fun i j=>F (τ j) i
def zd {p:ℕ} {V:Type*} (F:V->Fin p->ℝ) (ω:Fin (p+1)->V) :
 Matrix (Fin (p+1)) (Fin (p+1)) ℝ :=
 fun i j=>Fin.cases 1 (fun r=>F (ω j) r) i
theorem qn {p:ℕ} [NeZero p] {V:Type*} [Fintype V] [DecidableEq V]
 (act:ZMod p->V->V)
 (hact0:∀ v,act 0 v=v)
 (hact_add:∀ g h v,act (g+h) v=act g (act h v))
 (hact_free:∀ g v,act g v=v->g=0)
 (F:V->Fin p->ℝ)
 (hF_eq:∀ g v,F (act g v)=zl g (F v))
 (faces:Finset (Fin p->V))
 (hfaces_disj:∀ τ∈faces,∀ g i j,act g (τ i)=τ j->g=0/\i=j)
 (simps:Finset (Fin (p+1)->V))
 (hsimps_disj:∀ ω∈simps,∀ g i j,act g (ω i)=ω j->g=0/\i=j)
 {ε:ℝ} (hε:0< ε) :
 ∃ F':V->Fin p->ℝ,
  (∀ g v,F' (act g v)=zl g (F' v)) ∧
  (∀ v i,|F' v i - F v i|< ε) ∧
  (∀ τ∈faces,(qv F' τ).det≠ 0) ∧
  (∀ ω∈simps,(zd F' ω).det≠ 0):=by
 classical
 let rel:V->V->Prop:=fun u v=>∃ g:ZMod p,act g u=v
 let setoidV:Setoid V:={
  r:=rel
  iseqv:=⟨fun v=>⟨0,hact0 v⟩,
   fun ⟨g,hg⟩=>⟨-g,by rw[← hg,← hact_add,neg_add_cancel,hact0]⟩,
   fun ⟨g,hg⟩ ⟨h,hh⟩=>⟨h+g,by rw[hact_add,hg,hh]⟩⟩
 }
 let Orb:=Quotient setoidV;let _ : Fintype Orb:=Quotient.fintype setoidV;let _ : DecidableEq Orb:=Classical.decEq Orb
 let rep:Orb->V:=fun q=>Quotient.out q
 have hrep_quot:∀ q:Orb,Quotient.mk setoidV (rep q)=q:=fun q=>Quotient.out_eq q
 have hshift_ex:∀ v:V,∃ g:ZMod p,act g (rep (Quotient.mk setoidV v))=v:=fun v =>
  Quotient.exact (hrep_quot (Quotient.mk setoidV v))
 choose shift hshift using hshift_ex
 have hshift_act:∀ (g:ZMod p) (v:V),
  Quotient.mk setoidV (act g v)=Quotient.mk setoidV v/\shift (act g v)=g+shift v:=by
  intro g v
  have hq:Quotient.mk setoidV (act g v)=Quotient.mk setoidV v :=Quotient.sound ⟨-g,by rw[← hact_add,neg_add_cancel,hact0]⟩
  refine ⟨hq,?_⟩
  have h1:act (shift (act g v)) (rep (Quotient.mk setoidV v))=act (g+shift v) (rep (Quotient.mk setoidV v)):=by
   rw[← hq,hshift (act g v),hact_add,hq,hshift v]
  have h2:act (shift (act g v) - (g+shift v)) (rep (Quotient.mk setoidV v))=rep (Quotient.mk setoidV v):=by
   rw[sub_eq_add_neg,add_comm,hact_add,h1,← hact_add,neg_add_cancel,hact0]
  exact sub_eq_zero.mp (hact_free _ _ h2)
 let eIdx:Fin (Fintype.card (Orb × Fin p)) ≃ Orb × Fin p:=(Fintype.equivFin (Orb × Fin p)).symm;let N:=Fintype.card (Orb × Fin p)
 let F_of:(Fin N->ℝ)->V->Fin p->ℝ:=fun x v =>
  zl (shift v) (fun i=>x (eIdx.symm (Quotient.mk setoidV v,i)))
 have hF_of_eq:∀ x g v,F_of x (act g v)=zl g (F_of x v):=by
  intro x g v;dsimp only[F_of];rw[(hshift_act g v).1,(hshift_act g v).2,zbv]
 let x₀:Fin N->ℝ:=fun idx=>F (rep (eIdx idx).1) (eIdx idx).2
 have hF_of_x0:F_of x₀=F:=by
  funext v;dsimp only[F_of,x₀]
  have h1:(fun i=>F (rep (eIdx (eIdx.symm (Quotient.mk setoidV v,i))).1)
   (eIdx (eIdx.symm (Quotient.mk setoidV v,i))).2)=F (rep (Quotient.mk setoidV v)):=by
   funext i;simp
  rw[h1,← hF_eq,hshift v]
 let K_tot:=faces.card+simps.card;let eF:Fin faces.card ≃ {τ // τ∈faces}:=(Fintype.equivFinOfCardEq (Fintype.card_coe faces)).symm;let eS:Fin simps.card ≃ {ω // ω∈simps}:=(Fintype.equivFinOfCardEq (Fintype.card_coe simps)).symm
 let P:Fin K_tot->(Fin N->ℝ)->ℝ:=fun k x =>
  if h:k.val< faces.card then
   (qv (F_of x) (eF ⟨k.val,h⟩).1).det
  else
   (zd (F_of x) (eS ⟨k.val - faces.card,by omega⟩).1).det
 have hP_aff:∀ (k:Fin K_tot) (idx:Fin N) (x:Fin N->ℝ),
  ∃ a b:ℝ,∀ t:ℝ,P k (Function.update x idx t)=a*t+b:=by
  intro k idx x
  set q₀:=(eIdx idx).1
  set r₀:=(eIdx idx).2
  have hdet_col_aff:∀ {n:ℕ} (M:ℝ->Matrix (Fin n) (Fin n) ℝ) (j₀:Fin n)
   (hother:∀ t j,j≠ j₀->∀ i,M t i j=M 0 i j)
   (hcol:∀ i,∃ a b:ℝ,∀ t,M t i j₀=a*t+b),
   ∃ a b:ℝ,∀ t,(M t).det=a*t+b:=by
   intro n M j₀ hother hcol;choose ca cb hcab using hcol;let M0:Matrix (Fin n) (Fin n) ℝ:=M 0
   have hMeq:∀ t,M t=M0.updateCol j₀ (fun i=>t*ca i+cb i):=fun t=>by
    ext i j
    by_cases hj:j=j₀
    . subst hj;simp only[Matrix.updateCol_self];rw[hcab i t];ring
    . simp only[Matrix.updateCol_ne hj,M0];exact hother t j hj i
   refine ⟨(M0.updateCol j₀ ca).det,(M0.updateCol j₀ cb).det,fun t=>?_⟩
   rw[hMeq t]
   have hvec:(fun i=>t*ca i+cb i)=(t•ca)+cb:=by ext i;simp
   rw[hvec,Matrix.det_updateCol_add,Matrix.det_updateCol_smul];ring
  dsimp only[P]
  split_ifs with hk
  . set τ:=(eF ⟨k.val,hk⟩).1
    have hτ_disj:=hfaces_disj τ (eF ⟨k.val,hk⟩).2
    by_cases hexj:∃ j₀:Fin p,Quotient.mk setoidV (τ j₀)=q₀
    . obtain ⟨j₀,hj₀⟩:=hexj
      refine hdet_col_aff (fun t=>qv (F_of (Function.update x idx t)) τ) j₀ ?_ ?_
      . intro t j hjne i
        simp only[qv,F_of,zl]
        have hqne:Quotient.mk setoidV (τ j)≠ q₀:=fun hq=>by
         have heq_q:Quotient.mk setoidV (τ j)=Quotient.mk setoidV (τ j₀):=hq.trans hj₀.symm;obtain ⟨g,hg⟩:=Quotient.exact heq_q;exact hjne (hτ_disj g j j₀ hg).2
        have hid_ne:eIdx.symm (Quotient.mk setoidV (τ j),((finRotate p) ^ (shift (τ j)).val).symm i)≠ idx:=fun h=>by
         have:=congrArg (fun z=>(eIdx z).1) h
         simp only[Equiv.apply_symm_apply] at this;exact hqne this
        rw[Function.update_of_ne hid_ne,Function.update_of_ne hid_ne]
      . intro i
        simp only[qv,F_of,zl]
        by_cases heq:eIdx.symm (Quotient.mk setoidV (τ j₀),((finRotate p) ^ (shift (τ j₀)).val).symm i)=idx
        . exact ⟨1,0,fun t=>by rw[heq,Function.update_self];ring⟩
        . exact ⟨0,x (eIdx.symm (Quotient.mk setoidV (τ j₀),((finRotate p) ^ (shift (τ j₀)).val).symm i)),fun t=>by rw[Function.update_of_ne heq];ring⟩
    . push Not at hexj
      refine ⟨0,(qv (F_of x) τ).det,fun t=>?_⟩
      rw[zero_mul,zero_add]
      congr 1;ext i j
      simp only[qv,F_of,zl]
      have hid_ne:eIdx.symm (Quotient.mk setoidV (τ j),((finRotate p) ^ (shift (τ j)).val).symm i)≠ idx:=fun h=>by
       have:=congrArg (fun z=>(eIdx z).1) h
       simp only[Equiv.apply_symm_apply] at this;exact hexj j this
      rw[Function.update_of_ne hid_ne]
  . set ω:=(eS ⟨k.val - faces.card,by omega⟩).1
    have hω_disj:=hsimps_disj ω (eS ⟨k.val - faces.card,by omega⟩).2
    by_cases hexj:∃ j₀:Fin (p+1),Quotient.mk setoidV (ω j₀)=q₀
    . obtain ⟨j₀,hj₀⟩:=hexj
      refine hdet_col_aff (fun t=>zd (F_of (Function.update x idx t)) ω) j₀ ?_ ?_
      . intro t j hjne i
        simp only[zd]
        refine Fin.cases rfl (fun r=>?_) i
        simp only[Fin.cases_succ,F_of,zl]
        have hqne:Quotient.mk setoidV (ω j)≠ q₀:=fun hq=>by
         have heq_q:Quotient.mk setoidV (ω j)=Quotient.mk setoidV (ω j₀):=hq.trans hj₀.symm;obtain ⟨g,hg⟩:=Quotient.exact heq_q;exact hjne (hω_disj g j j₀ hg).2
        have hid_ne:eIdx.symm (Quotient.mk setoidV (ω j),((finRotate p) ^ (shift (ω j)).val).symm r)≠ idx:=fun h=>by
         have:=congrArg (fun z=>(eIdx z).1) h
         simp only[Equiv.apply_symm_apply] at this;exact hqne this
        rw[Function.update_of_ne hid_ne,Function.update_of_ne hid_ne]
      . intro i
        simp only[zd]
        refine Fin.cases ⟨0,1,fun _ => by simp⟩ (fun r=>?_) i
        simp only[Fin.cases_succ,F_of,zl]
        by_cases heq:eIdx.symm (Quotient.mk setoidV (ω j₀),((finRotate p) ^ (shift (ω j₀)).val).symm r)=idx
        . exact ⟨1,0,fun t=>by rw[heq,Function.update_self];ring⟩
        . exact ⟨0,x (eIdx.symm (Quotient.mk setoidV (ω j₀),((finRotate p) ^ (shift (ω j₀)).val).symm r)),fun t=>by rw[Function.update_of_ne heq];ring⟩
    . push Not at hexj
      refine ⟨0,(zd (F_of x) ω).det,fun t=>?_⟩
      rw[zero_mul,zero_add]
      congr 1;ext i j
      simp only[zd]
      refine Fin.cases rfl (fun r=>?_) i
      simp only[Fin.cases_succ,F_of,zl]
      have hid_ne:eIdx.symm (Quotient.mk setoidV (ω j),((finRotate p) ^ (shift (ω j)).val).symm r)≠ idx:=fun h=>by
       have:=congrArg (fun z=>(eIdx z).1) h
       simp only[Equiv.apply_symm_apply] at this;exact hexj j this
      rw[Function.update_of_ne hid_ne]
 have hP_ne:∀ k:Fin K_tot,∃ y:Fin N->ℝ,P k y≠ 0:=by
  intro k;dsimp only[P]
  split_ifs with hk
  . set τ:=(eF ⟨k.val,hk⟩).1
    have hτ_disj:=hfaces_disj τ (eF ⟨k.val,hk⟩).2
    have hq_inj:Function.Injective (fun j:Fin p=>Quotient.mk setoidV (τ j)):=fun a b hab=>by
     obtain ⟨g,hg⟩:=Quotient.exact hab;exact (hτ_disj g a b hg).2
    let y:Fin N->ℝ:=fun idx =>
     if h:∃ j:Fin p,Quotient.mk setoidV (τ j)=(eIdx idx).1 then
      let j:=Classical.choose h
      zl (-shift (τ j)) (Pi.single j (1:ℝ)) (eIdx idx).2
     else 0
    refine ⟨y,?_⟩
    have hmat:qv (F_of y) τ=(1:Matrix (Fin p) (Fin p) ℝ):=by
     ext i j;simp only[qv,F_of]
     have hcol:(fun r=>y (eIdx.symm (Quotient.mk setoidV (τ j),r))) =
      zl (-shift (τ j)) (Pi.single j (1:ℝ)):=by
      funext r;dsimp only[y]
      have hex:∃ j':Fin p,Quotient.mk setoidV (τ j')=(eIdx (eIdx.symm (Quotient.mk setoidV (τ j),r))).1 :=⟨j,by simp⟩
      rw[dif_pos hex]
      have hj_eq:Classical.choose hex=j:=hq_inj (by simpa using Classical.choose_spec hex)
      rw[hj_eq];simp
     rw[hcol,← zbv,add_neg_cancel,zch]
     by_cases hij:i=j
     . subst hij;simp
     . simp[Pi.single_eq_of_ne hij,Matrix.one_apply_ne hij]
    rw[hmat,Matrix.det_one];exact one_ne_zero
  . set ω:=(eS ⟨k.val - faces.card,by omega⟩).1
    have hω_disj:=hsimps_disj ω (eS ⟨k.val - faces.card,by omega⟩).2
    have hq_inj:Function.Injective (fun j:Fin (p+1)=>Quotient.mk setoidV (ω j)):=fun a b hab=>by
     obtain ⟨g,hg⟩:=Quotient.exact hab;exact (hω_disj g a b hg).2
    let target:Fin (p+1)->Fin p->ℝ:=Fin.cases 0 (fun r=>Pi.single r (1:ℝ))
    let y:Fin N->ℝ:=fun idx =>
     if h:∃ j:Fin (p+1),Quotient.mk setoidV (ω j)=(eIdx idx).1 then
      let j:=Classical.choose h
      zl (-shift (ω j)) (target j) (eIdx idx).2
     else 0
    refine ⟨y,?_⟩
    have hFω:∀ j:Fin (p+1),F_of y (ω j)=target j:=fun j=>by
     dsimp only[F_of]
     have hcol:(fun r=>y (eIdx.symm (Quotient.mk setoidV (ω j),r))) =
      zl (-shift (ω j)) (target j):=by
      funext r;dsimp only[y]
      have hex:∃ j':Fin (p+1),Quotient.mk setoidV (ω j')=(eIdx (eIdx.symm (Quotient.mk setoidV (ω j),r))).1 :=⟨j,by simp⟩
      rw[dif_pos hex]
      have hj_eq:Classical.choose hex=j:=hq_inj (by simpa using Classical.choose_spec hex)
      rw[hj_eq];simp
     rw[hcol,← zbv,add_neg_cancel,zch]
    have hupper:(zd (F_of y) ω).BlockTriangular id:=by
     intro i j hij;simp only[id_eq] at hij;simp only[zd]
     refine Fin.cases (fun h=>by exfalso;exact Nat.not_lt_zero _ h) (fun r h=>?_) i hij
     simp only[Fin.cases_succ,hFω]
     refine Fin.cases (by simp[target]) (fun s hlt=>?_) j h
     have hrs:r≠ s:=fun heq=>by subst heq;exact lt_irrefl _ hlt
     simp[target,Pi.single_eq_of_ne hrs]
    rw[Matrix.det_of_isUpperTriangular hupper]
    have hdiag:∀ i:Fin (p+1),zd (F_of y) ω i i=1:=fun i=>by
     simp only[zd]
     refine Fin.cases rfl (fun r=>?_) i
     simp[hFω,target]
    simp[hdiag]
 obtain ⟨x,hx_dist,hx_ne⟩:=w2 P hP_aff hP_ne x₀ hε
 refine ⟨F_of x,hF_of_eq x,?_,?_,?_⟩
 . intro v i
   rw[← hF_of_x0];simp only[F_of,zl];exact hx_dist _
 . intro τ hτ
   let k:Fin K_tot:=⟨(eF.symm ⟨τ,hτ⟩).val,by have:=(eF.symm ⟨τ,hτ⟩).isLt;omega⟩
   have hPk:=hx_ne k;dsimp only[P,k] at hPk;rw[dif_pos (eF.symm ⟨τ,hτ⟩).isLt] at hPk;simpa using hPk
 . intro ω hω
   let k:Fin K_tot:=⟨faces.card+(eS.symm ⟨ω,hω⟩).val,by have:=(eS.symm ⟨ω,hω⟩).isLt;omega⟩
   have hPk:=hx_ne k;dsimp only[P,k] at hPk
   rw[dif_neg (by omega)] at hPk
   have hsub:faces.card+(eS.symm ⟨ω,hω⟩).val - faces.card=(eS.symm ⟨ω,hω⟩).val:=Nat.add_sub_cancel_left _ _;simpa[hsub] using hPk
noncomputable def ww {p d:ℕ} [NeZero p] (K:RelPseudo p d)
 (hclosed:∀ τ,¬ K.isBdry τ):ℕ->Σ' (L:RelPseudo p d),(∀ τ,¬ L.isBdry τ)
 | 0=>⟨K,hclosed⟩
 | m+1=>let P:=ww K hclosed m;⟨sd P.1 P.2,fun _ h=>h⟩
noncomputable abbrev zr {p d:ℕ} [NeZero p] (K:RelPseudo p d)
 (hclosed:∀ τ,¬ K.isBdry τ) (m:ℕ):RelPseudo p d :=
 (ww K hclosed m).1
lemma wq {p d:ℕ} [NeZero p] (K:RelPseudo p d)
 (hclosed:∀ τ,¬ K.isBdry τ) (m:ℕ):∀ τ,¬ (zr K hclosed m).isBdry τ :=
 (ww K hclosed m).2
noncomputable def qx {p d:ℕ} [NeZero p] {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 (K:RelPseudo p d) (hclosed:∀ τ,¬ K.isBdry τ) (pos:K.V->E) :
 ∀ m:ℕ,(zr K hclosed m).V->E
 | 0=>pos
 | m+1=>zb8 (zr K hclosed m) (qx K hclosed pos m)
lemma zc7 {p d:ℕ} [NeZero p] {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 (K:RelPseudo p d) (hclosed:∀ τ,¬ K.isBdry τ)
 (actE:ZMod p->E →ₗ[ℝ] E) (pos:K.V->E)
 (hpos:∀ g v,pos (K.act g v)=actE g (pos v))
 (g:ZMod p) (A:(sd K hclosed).V) :
 zb8 K pos ((sd K hclosed).act g A)=actE g (zb8 K pos A):=by
 change ((A.val.image (K.act g)).card:ℝ)⁻¹•∑ v∈A.val.image (K.act g),pos v =actE g ((A.val.card:ℝ)⁻¹•∑ v∈A.val,pos v)
 rw[card_image_of_injective _ (K.act_inj g),
  sum_image (fun a _ b _ h=>K.act_inj g h),
  map_smul,map_sum]
 congr 1
 exact sum_congr rfl fun v _ => hpos g v
lemma wr {p d:ℕ} [NeZero p] {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 (K:RelPseudo p d) (hclosed:∀ τ,¬ K.isBdry τ)
 (actE:ZMod p->E →ₗ[ℝ] E) (pos:K.V->E)
 (hpos:∀ g v,pos (K.act g v)=actE g (pos v)) :
 ∀ (m:ℕ) (g:ZMod p) (v:(zr K hclosed m).V),
  qx K hclosed pos m ((zr K hclosed m).act g v) =actE g (qx K hclosed pos m v)
 | 0,g,v=>hpos g v
 | m+1,g,v=>zc7 (zr K hclosed m) (wq K hclosed m)
  actE (qx K hclosed pos m) (wr K hclosed actE pos hpos m) g v
lemma zds {p d:ℕ} [NeZero p] {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 (K:RelPseudo p d) (hclosed:∀ τ,¬ K.isBdry τ) (pos:K.V->E)
 {D:ℝ} (hD:0≤ D)
 (hK:∀ σ∈K.top,∀ i j:Fin (d+1),‖pos (σ i) - pos (σ j)‖≤ D) :
 ∀ s∈(sd K hclosed).top,∀ i j:Fin (d+1),‖zb8 K pos (s i) - zb8 K pos (s j)‖≤ ((d:ℝ)/((d:ℝ)+1))*D:=by
 intro s hs i j;obtain ⟨⟨⟨σ,hσ⟩,π⟩,_,rfl⟩:=Finset.mem_image.mp hs
 have hsub_step:∀ a b:Fin (d+1),a.val≤ b.val->
  (zp K σ hσ π a).val⊆(zp K σ hσ π b).val:=fun a b hab v hv=>by
  obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hv;exact Finset.mem_image.mpr ⟨k,mem_filter.mpr ⟨Finset.mem_univ _,(mem_filter.mp hk).2.trans hab⟩,rfl⟩
 have hdiam_all:∀ b:Fin (d+1),∀ u∈(zp K σ hσ π b).val,∀ v∈(zp K σ hσ π b).val,
  ‖pos u - pos v‖≤ D:=by
  intro b u hu v hv;obtain ⟨ku,_,rfl⟩:=Finset.mem_image.mp hu;obtain ⟨kv,_,rfl⟩:=Finset.mem_image.mp hv;exact hK σ hσ (π ku) (π kv)
 rcases le_total i.val j.val with hij | hji
 . rw[norm_sub_rev]
   exact za0 K pos hD (hsub_step i j hij)
    (by rw[zak];have:=j.isLt;omega) (hdiam_all j)
 . exact za0 K pos hD (hsub_step j i hji)
    (by rw[zak];have:=i.isLt;omega) (hdiam_all i)
lemma zcb {p d:ℕ} [NeZero p] {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 (K:RelPseudo p d) (hclosed:∀ τ,¬ K.isBdry τ) (pos:K.V->E)
 {D:ℝ} (hD:0≤ D)
 (hK:∀ σ∈K.top,∀ i j:Fin (d+1),‖pos (σ i) - pos (σ j)‖≤ D) :
 ∀ (m:ℕ),∀ s∈(zr K hclosed m).top,∀ i j:Fin (d+1),
  ‖qx K hclosed pos m (s i) - qx K hclosed pos m (s j)‖ ≤
   ((d:ℝ)/((d:ℝ)+1)) ^ m*D
 | 0=>by
  intro s hs i j;simpa[qx] using hK s hs i j
 | m+1=>by
  have ih:=zcb K hclosed pos hD hK m
  have hstep:=zds (zr K hclosed m) (wq K hclosed m)
   (qx K hclosed pos m) (by positivity) ih
  intro s hs i j
  calc ‖qx K hclosed pos (m+1) (s i) - qx K hclosed pos (m+1) (s j)‖
      ≤ ((d:ℝ)/((d:ℝ)+1))*(((d:ℝ)/((d:ℝ)+1)) ^ m*D):=hstep s hs i j
    _ = ((d:ℝ)/((d:ℝ)+1)) ^ (m+1)*D:=by rw[pow_succ'];ring
noncomputable def zv {p d:ℕ} [NeZero p] (K:RelPseudo p d)
 (hclosed:∀ τ,¬ K.isBdry τ):∀ m:ℕ,(zr K hclosed m).V->K.V->ℝ
 | 0,v,u=>@ite _ (u=v) (K.decV u v) 1 0
 | m+1,A,u=>(A.val.card:ℝ)⁻¹*∑ w∈A.val,zv K hclosed m w u
lemma zax {p d:ℕ} [NeZero p] (K:RelPseudo p d) (hclosed:∀ τ,¬ K.isBdry τ) :
 ∀ (m:ℕ) (w:(zr K hclosed m).V) (u:K.V),0≤ zv K hclosed m w u
 | 0,v,u=>by dsimp only[zv];split_ifs <;> norm_num
 | m+1,A,u=>mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
  (sum_nonneg fun w _ => zax K hclosed m w u)
lemma zao {p d:ℕ} [NeZero p] (K:RelPseudo p d) (hclosed:∀ τ,¬ K.isBdry τ) :
 ∀ (m:ℕ) (w:(zr K hclosed m).V),∑ u:K.V,zv K hclosed m w u=1
 | 0,v=>by
  dsimp only[zr,ww] at v;change ∑ u:K.V,(if u=v then (1:ℝ) else 0)=1
  simp
 | m+1,A=>by
  change ∑ u:K.V,(A.val.card:ℝ)⁻¹*∑ w∈A.val,zv K hclosed m w u=1;rw[← mul_sum,sum_comm];simp_rw[zao K hclosed m];simp only[sum_const,nsmul_eq_mul,mul_one];have hpos:(A.val.card:ℝ)≠ 0:=Nat.cast_ne_zero.mpr A.2.1.card_pos.ne';exact inv_mul_cancel₀ hpos
lemma qa {p d:ℕ} [NeZero p] {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 (K:RelPseudo p d) (hclosed:∀ τ,¬ K.isBdry τ) (pos:K.V->E) :
 ∀ (m:ℕ) (w:(zr K hclosed m).V),qx K hclosed pos m w=∑ u:K.V,zv K hclosed m w u•pos u
 | 0,v=>by
  dsimp only[zr,ww] at v;change pos v=∑ u:K.V,(if u=v then (1:ℝ) else 0)•pos u
  simp
 | m+1,A=>by
  change (A.val.card:ℝ)⁻¹•∑ w∈A.val,qx K hclosed pos m w =∑ u:K.V,((A.val.card:ℝ)⁻¹*∑ w∈A.val,zv K hclosed m w u)•pos u;simp_rw[qa K hclosed pos m];rw[sum_comm,smul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw[← sum_smul,smul_smul]
lemma qm {p d:ℕ} [NeZero p] (K:RelPseudo p d)
 (hclosed:∀ τ,¬ K.isBdry τ) :
 ∀ (m:ℕ),∀ s∈(zr K hclosed m).top,∃ σ∈K.top,∀ (j:Fin (d+1)) (u:K.V),zv K hclosed m (s j) u≠ 0->u∈Set.range σ
 | 0,s,hs=>⟨s,hs,fun j u hu=>by
  dsimp only[zv] at hu
  by_cases h:u=s j
  . exact ⟨j,h.symm⟩
  . exact (hu (if_neg h)).elim⟩
 | m+1,s,hs=>by
  obtain ⟨⟨⟨s_prev,hs_prev⟩,π⟩,_,rfl⟩:=Finset.mem_image.mp hs;obtain ⟨σ,hσ,hsupp⟩:=qm K hclosed m s_prev hs_prev
  refine ⟨σ,hσ,fun j u hu=>?_⟩
  dsimp only[zv] at hu;have hsum_ne:∑ w∈(zp (zr K hclosed m) s_prev hs_prev π j).val,zv K hclosed m w u≠ 0:=right_ne_zero_of_mul hu;obtain ⟨w,hw_mem,hwu⟩:=exists_ne_zero_of_sum_ne_zero hsum_ne;obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hw_mem;exact hsupp (π a) u hwu
noncomputable def wo {p d:ℕ} [NeZero p] (K:RelPseudo p d)
 (hclosed:∀ τ,¬ K.isBdry τ) :
 ∀ (m:ℕ) (σ:Fin (d+1)->K.V),σ∈K.top->{s // s∈(zr K hclosed m).top}
 | 0,σ,hσ=>⟨σ,hσ⟩
 | m+1,σ,hσ =>
  let prev:=wo K hclosed m σ hσ
  ⟨zp (zr K hclosed m) prev.1 prev.2 1,Finset.mem_image.mpr ⟨(prev,1),Finset.mem_univ _,rfl⟩⟩
lemma zde {p d:ℕ} [NeZero p] (K:RelPseudo p d) (hclosed:∀ τ,¬ K.isBdry τ) :
 ∀ (m:ℕ) (σ:Fin (d+1)->K.V) (hσ:σ∈K.top),(zr K hclosed m).ori (wo K hclosed m σ hσ).1=K.ori σ
 | 0,_,_ => rfl
 | m+1,σ,hσ=>by
  set prev:=wo K hclosed m σ hσ
  change (sd (zr K hclosed m) (wq K hclosed m)).ori
   (zp (zr K hclosed m) prev.1 prev.2 1)=K.ori σ
  have heval:(sd (zr K hclosed m) (wq K hclosed m)).ori
   (zp (zr K hclosed m) prev.1 prev.2 1) =
   ((Equiv.Perm.sign (1:Equiv.Perm (Fin (d+1))):ℤ):ZMod p) *
   (zr K hclosed m).ori prev.1:=by
   classical
   unfold sd;dsimp only
   have hex:∃ x:{s // s∈(zr K hclosed m).top} × Equiv.Perm (Fin (d+1)),
    zp (zr K hclosed m) x.1.1 x.1.2 x.2 =
    zp (zr K hclosed m) prev.1 prev.2 1:=⟨(prev,1),rfl⟩
   rw[dif_pos hex]
   obtain ⟨h1,h2⟩:=zcx (zr K hclosed m) (Classical.choose hex).1.2 prev.2
    (Classical.choose_spec hex)
   rw[h1,h2]
  rw[heval,map_one,Units.val_one,Int.cast_one,one_mul];exact zde K hclosed m σ hσ
lemma zdf {p d:ℕ} [NeZero p] (K:RelPseudo p d) (hclosed:∀ τ,¬ K.isBdry τ) :
 ∀ (m:ℕ) (g:ZMod p) (σ:Fin (d+1)->K.V) (hσ:σ∈K.top),
  (fun k=>(zr K hclosed m).act g ((wo K hclosed m σ hσ).1 k)) =(wo K hclosed m (fun i=>K.act g (σ i)) (K.top_act g σ hσ)).1
 | 0,_,_,_ => rfl
 | m+1,g,σ,hσ=>by
  have ih:=zdf K hclosed m g σ hσ;funext k;apply Subtype.ext;ext v;simp only[wo,zr,ww,sd,zp,Finset.mem_image,mem_filter,Finset.mem_univ,true_and,Equiv.Perm.coe_one,id_eq]
  constructor
  . rintro ⟨_,⟨j,hj,rfl⟩,rfl⟩
    exact ⟨j,hj,by rw[← congrFun ih j]⟩
  . rintro ⟨j,hj,rfl⟩
    exact ⟨(wo K hclosed m σ hσ).1 j,⟨j,hj,rfl⟩,congrFun ih j⟩
noncomputable def z6 (d:ℕ) (v:Fin (d+1)->ℝ):Fin (d+1)->ℝ:=fun j =>
 ∑ k∈Finset.univ.filter (fun k:Fin (d+1)=>j.val≤ k.val),v k/((k.val+1:ℕ):ℝ)
lemma zc2 (d:ℕ) {v:Fin (d+1)->ℝ} (hv:∀ j,0< v j) (j:Fin (d+1)) :
 0< z6 d v j :=
 sum_pos
  (fun k _ => div_pos (hv k) (Nat.cast_pos.mpr (Nat.succ_pos k.val)))
  ⟨j,mem_filter.mpr ⟨Finset.mem_univ j,le_rfl⟩⟩
lemma zb5 (d:ℕ) (v:Fin (d+1)->ℝ) :
 ∑ j:Fin (d+1),z6 d v j=∑ k:Fin (d+1),v k:=by
 simp only[z6,sum_filter];rw[sum_comm]
 refine sum_congr rfl fun k _ => ?_
 rw[← sum_filter,sum_const,nsmul_eq_mul]
 have hcard:(Finset.univ.filter fun j:Fin (d+1)=>j.val≤ k.val).card=k.val+1:=by
  rw[← Finset.card_range (k.val+1)]
  refine Finset.card_bij (fun j _ => j.val)
   (fun j hj=>Finset.mem_range.mpr (by have:=(mem_filter.mp hj).2;omega))
   (fun _ _ _ _ h=>Fin.ext h)
   (fun r hr=>⟨⟨r,by have:=Finset.mem_range.mp hr;have:=k.isLt;omega⟩,mem_filter.mpr ⟨Finset.mem_univ _,by change r≤ k.val;have:=Finset.mem_range.mp hr;omega⟩,rfl⟩)
 rw[hcard];have hne:((k.val+1:ℕ):ℝ)≠ 0:=Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
 field_simp [hne]
lemma zcs (d:ℕ) {v:Fin (d+1)->ℝ} (hv:∀ j,0< v j) :
 StrictAnti (z6 d v):=by
 intro a b hab;dsimp only[z6]
 have hsub:Finset.univ.filter (fun k:Fin (d+1)=>b.val≤ k.val) ⊆
  Finset.univ.filter (fun k:Fin (d+1)=>a.val≤ k.val):=fun k hk =>
  mem_filter.mpr ⟨Finset.mem_univ k,le_trans hab.le (mem_filter.mp hk).2⟩
 rw[← Finset.sum_sdiff hsub]
 have hpos:0< ∑ k∈(Finset.univ.filter fun k:Fin (d+1)=>a.val≤ k.val) \
  (Finset.univ.filter fun k:Fin (d+1)=>b.val≤ k.val),
  v k/((k.val+1:ℕ):ℝ) :=
  sum_pos
   (fun k _ => div_pos (hv k) (Nat.cast_pos.mpr (Nat.succ_pos k.val)))
   ⟨a,mem_sdiff.mpr ⟨mem_filter.mpr ⟨Finset.mem_univ a,le_rfl⟩,fun h=>not_le_of_gt hab (mem_filter.mp h).2⟩⟩
 linarith
lemma zdl (d:ℕ):z6 d 0=0:=by
 ext j;simp[z6]
lemma zc3 (d:ℕ):Function.Injective (z6 d):=by
 intro u v huv;funext j;have hne:((j.val+1:ℕ):ℝ)≠ 0:=Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
 by_cases hlast:j.val=d
 . have hsing:Finset.univ.filter (fun k:Fin (d+1)=>j.val≤ k.val)={j}:=by
    ext k;simp only[mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    . intro h;exact Fin.ext (by have:=k.isLt;omega)
    . rintro rfl;exact le_rfl
   have h:=congrFun huv j;simp only[z6,hsing,Finset.sum_singleton] at h;exact (div_left_inj' hne).mp h
 . let j':Fin (d+1):=⟨j.val+1,by have:=j.isLt;omega⟩
   have hsplit:Finset.univ.filter (fun k:Fin (d+1)=>j.val≤ k.val) =
    insert j (Finset.univ.filter fun k:Fin (d+1)=>j'.val≤ k.val):=by
    ext k;simp only[mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,j']
    constructor
    . intro h
      by_cases heq:k.val=j.val
      . exact Or.inl (Fin.ext heq)
      . exact Or.inr (by omega)
    . rintro (rfl | h)
      . exact le_rfl
      . omega
   have hnotmem:j ∉ Finset.univ.filter (fun k:Fin (d+1)=>j'.val≤ k.val):=by
    simp[j']
   have h1:=congrFun huv j;have h2:=congrFun huv j';simp only[z6] at h1 h2;rw[hsplit,Finset.sum_insert hnotmem,Finset.sum_insert hnotmem,h2] at h1;exact (div_left_inj' hne).mp (add_right_cancel h1)
noncomputable def qe (d:ℕ) (v:Fin (d+1)->ℝ):ℕ->Fin (d+1)->ℝ
 | 0=>v
 | m+1=>qe d (z6 d v) m
lemma zc4 (d:ℕ):∀ (m:ℕ) {v:Fin (d+1)->ℝ},(∀ j,0< v j)->
 ∀ j,0< qe d v m j
 | 0,_,hv,j=>hv j
 | m+1,_,hv,j=>zc4 d m (zc2 d hv) j
lemma zb6 (d:ℕ):∀ (m:ℕ) (v:Fin (d+1)->ℝ),
 ∑ j:Fin (d+1),qe d v m j=∑ j:Fin (d+1),v j
 | 0,_ => rfl
 | m+1,v=>(zb6 d m (z6 d v)).trans (zb5 d v)
lemma zcw (d:ℕ):∀ m:ℕ,qe d 0 m=0
 | 0=>rfl
 | m+1=>by simp only[qe,zdl];exact zcw d m
lemma zc5 (d:ℕ):∀ m:ℕ,Function.Injective (fun v=>qe d v m)
 | 0=>fun _ _ h=>h
 | m+1=>fun _ _ h=>zc3 d (zc5 d m h)
lemma qc {p d:ℕ} [NeZero p] (K:RelPseudo p d) (hclosed:∀ τ,¬ K.isBdry τ) :
 ∀ (m:ℕ) (σ₀:Fin (d+1)->K.V) (hσ₀:σ₀∈K.top) (α:Fin (d+1)->ℝ) (u:K.V),
  ∑ j:Fin (d+1),α j*zv K hclosed m ((wo K hclosed m σ₀ hσ₀).1 j) u =
  ∑ i:Fin (d+1),if u=σ₀ i then qe d α m i else 0
 | 0,σ₀,_,α,u=>by
  change ∑ j:Fin (d+1),α j*(if u=σ₀ j then (1:ℝ) else 0) =∑ i:Fin (d+1),if u=σ₀ i then α i else 0
  refine sum_congr rfl fun j _ => by split_ifs <;> ring
 | m+1,σ₀,hσ₀,α,u=>by
  set prev:=wo K hclosed m σ₀ hσ₀
  have hstep:∑ k:Fin (d+1),α k*zv K hclosed (m+1)
   (zp (zr K hclosed m) prev.1 prev.2 1 k) u =
   ∑ r:Fin (d+1),z6 d α r*zv K hclosed m (prev.1 r) u:=by
   calc ∑ k:Fin (d+1),α k*(((zp (zr K hclosed m) prev.1 prev.2 1 k).val.card:ℝ)⁻¹ *
         ∑ w∈(zp (zr K hclosed m) prev.1 prev.2 1 k).val,zv K hclosed m w u)
       = ∑ k:Fin (d+1),∑ j∈Finset.univ.filter (fun j:Fin (d+1)=>j.val≤ k.val),
         (α k/((k.val+1:ℕ):ℝ))*zv K hclosed m (prev.1 j) u:=by
         refine sum_congr rfl fun k _ => ?_
         rw[zak];dsimp only[zp];simp only[Equiv.Perm.coe_one,id_eq]
         rw[sum_image (fun a _ b _ h=>(zr K hclosed m).top_inj prev.2 h),mul_sum,mul_sum]
         refine sum_congr rfl fun j _ => by ring
     _ = ∑ r:Fin (d+1),z6 d α r*zv K hclosed m (prev.1 r) u:=by
         simp only[z6,sum_filter,sum_mul,ite_mul,zero_mul];rw[sum_comm]
  exact hstep.trans (qc K hclosed m σ₀ hσ₀ (z6 d α) u)
lemma wp {p d:ℕ} [NeZero p] (K:RelPseudo p d)
 (hclosed:∀ τ,¬ K.isBdry τ) :
 ∀ (m:ℕ) (σ₀:Fin (d+1)->K.V) (hσ₀:σ₀∈K.top)
  (v:Fin (d+1)->ℝ),(∀ j,0< v j)->(∑ j,v j=1)->
  ∀ (s:Fin (d+1)->(zr K hclosed m).V),s∈(zr K hclosed m).top->∀ (α:Fin (d+1)->ℝ),(∀ j,0≤ α j)->(∑ j,α j=1)->
  ((∀ u:K.V,∑ j:Fin (d+1),α j*zv K hclosed m (s j) u =
   ∑ i:Fin (d+1),if u=σ₀ i then qe d v m i else 0) ↔
   s=(wo K hclosed m σ₀ hσ₀).1/\α=v)
 | 0,σ₀,hσ₀,v,hv_pos,_,s,hs,α,_,_ => by
  dsimp only[zr,ww] at s hs
  constructor
  . intro h
    have hrange:Set.range σ₀⊆Set.range s:=by
     rintro u ⟨i,rfl⟩;have hu:=h (σ₀ i)
     have hrhs:(∑ r:Fin (d+1),if σ₀ i=σ₀ r then qe d v 0 r else 0)=v i:=by
      rw[sum_eq_single i]
      . simp[qe]
      . intro r _ hne;rw[if_neg (fun heq=>hne ((K.top_inj hσ₀) heq).symm)]
      . intro hc;exact (hc (Finset.mem_univ i)).elim
     rw[hrhs] at hu
     have hsum_ne:∑ j:Fin (d+1),α j*zv K hclosed 0 (s j) (σ₀ i)≠ 0:=by
      linarith [hv_pos i]
     obtain ⟨j,_,hjne⟩:=exists_ne_zero_of_sum_ne_zero hsum_ne;have hsd:zv K hclosed 0 (s j) (σ₀ i)≠ 0:=right_ne_zero_of_mul hjne;dsimp only[zv] at hsd
     by_cases heq:σ₀ i=s j
     . exact ⟨j,heq.symm⟩
     . exact (hsd (if_neg heq)).elim
    have hrange_eq:Set.range s=Set.range σ₀:=by
     have hcard1:(Finset.univ.image s).card=d+1:=by
      rw[card_image_of_injective Finset.univ (K.top_inj hs),card_univ,Fintype.card_fin]
     have hcard2:(Finset.univ.image σ₀).card=d+1:=by
      rw[card_image_of_injective Finset.univ (K.top_inj hσ₀),card_univ,Fintype.card_fin]
     have hsub_fin:Finset.univ.image σ₀⊆Finset.univ.image s:=fun u hu=>by
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hu;obtain ⟨j,hj⟩:=hrange ⟨i,rfl⟩;exact Finset.mem_image.mpr ⟨j,Finset.mem_univ j,hj⟩
     have heq_fin:=Finset.eq_of_subset_of_card_le hsub_fin (by omega)
     ext u
     have:=Finset.ext_iff.mp heq_fin u
     simp only[Finset.mem_image,Finset.mem_univ,true_and] at this;exact this.symm
    have hs_eq:s=σ₀:=K.strictMono_eq_of_range_eq (K.top_mono s hs) (K.top_mono σ₀ hσ₀) hrange_eq;subst hs_eq
    refine ⟨rfl,funext fun j=>?_⟩
    have hj:=h (s j);simp only[zv,qe] at hj
    have hlhs:∑ r:Fin (d+1),α r*(if s j=s r then (1:ℝ) else 0)=α j:=by
     rw[sum_eq_single j]
     . simp
     . intro r _ hne;rw[if_neg (fun heq=>hne ((K.top_inj hs) heq).symm),mul_zero]
     . intro hc;exact (hc (Finset.mem_univ j)).elim
    have hrhs:∑ r:Fin (d+1),(if s j=s r then v r else 0)=v j:=by
     rw[sum_eq_single j]
     . simp
     . intro r _ hne;rw[if_neg (fun heq=>hne ((K.top_inj hs) heq).symm)]
     . intro hc;exact (hc (Finset.mem_univ j)).elim
    rw[hlhs,hrhs] at hj;exact hj
  . rintro ⟨rfl,rfl⟩ u
    exact qc K hclosed 0 s hs α u
 | m+1,σ₀,hσ₀,v,hv_pos,hv_sum,s,hs,α,hα_nn,hα_sum=>by
  obtain ⟨⟨⟨s_prev,hs_prev⟩,π⟩,_,rfl⟩:=Finset.mem_image.mp hs
  let β:Fin (d+1)->ℝ:=fun r=>z6 d α (π.symm r)
  have hβ_nn:∀ r,0≤ β r:=fun r =>
   sum_nonneg fun k _ => div_nonneg (hα_nn k) (Nat.cast_nonneg _)
  have hβ_sum:∑ r:Fin (d+1),β r=1:=by
   rw[← Equiv.sum_comp π β];simp only[β,Equiv.symm_apply_apply];exact (zb5 d α).trans hα_sum
  have hpush_eq:∀ u:K.V,
   ∑ k:Fin (d+1),α k*zv K hclosed (m+1) (zp (zr K hclosed m) s_prev hs_prev π k) u =
   ∑ r:Fin (d+1),β r*zv K hclosed m (s_prev r) u:=fun u=>by
   simp only[zv]
   calc ∑ k:Fin (d+1),α k*(((zp (zr K hclosed m) s_prev hs_prev π k).val.card:ℝ)⁻¹ *
         ∑ w∈(zp (zr K hclosed m) s_prev hs_prev π k).val,zv K hclosed m w u)
       = ∑ k:Fin (d+1),∑ j∈Finset.univ.filter (fun j:Fin (d+1)=>j.val≤ k.val),
         (α k/((k.val+1:ℕ):ℝ))*zv K hclosed m (s_prev (π j)) u:=by
         refine sum_congr rfl fun k _ => ?_
         rw[zak];dsimp only[zp]
         rw[sum_image (fun a _ b _ h=>π.injective ((zr K hclosed m).top_inj hs_prev h)),mul_sum,mul_sum]
         refine sum_congr rfl fun j _ => by ring
     _ = ∑ j:Fin (d+1),z6 d α j*zv K hclosed m (s_prev (π j)) u:=by
         simp only[z6,sum_filter,sum_mul,ite_mul,zero_mul];rw[sum_comm]
     _ = ∑ r:Fin (d+1),β r*zv K hclosed m (s_prev r) u:=by
         rw[← Equiv.sum_comp π (fun r=>β r*zv K hclosed m (s_prev r) u)]
         simp only[β,Equiv.symm_apply_apply]
  constructor
  . intro h
    have hprev:∀ u:K.V,∑ r:Fin (d+1),β r*zv K hclosed m (s_prev r) u =
     ∑ i:Fin (d+1),if u=σ₀ i then qe d (z6 d v) m i else 0:=fun u =>
     (hpush_eq u).symm.trans (h u)
    obtain ⟨hs_prev_eq,hβ_eq⟩:=(wp K hclosed m σ₀ hσ₀ (z6 d v)
     (zc2 d hv_pos) ((zb5 d v).trans hv_sum) s_prev hs_prev β hβ_nn hβ_sum).mp hprev
    have hπ_mono:∀ i j:Fin (d+1),i.val< j.val->(π i).val< (π j).val:=by
     intro i j hij
     have hanti_α:z6 d α j≤ z6 d α i:=by
      dsimp only[z6]
      exact sum_le_sum_of_subset_of_nonneg
       (fun k hk=>mem_filter.mpr ⟨Finset.mem_univ k,le_trans hij.le (mem_filter.mp hk).2⟩)
       (fun k _ _ => div_nonneg (hα_nn k) (Nat.cast_nonneg _))
     have hv_le:z6 d v (π j)≤ z6 d v (π i):=by
      have h1:=congrFun hβ_eq (π i);have h2:=congrFun hβ_eq (π j);simp only[β,Equiv.symm_apply_apply] at h1 h2;linarith
     by_contra! hge
     rcases eq_or_lt_of_le hge with heq | hlt
     . exact (ne_of_lt hij) (congrArg Fin.val (π.injective (Fin.ext heq)).symm)
     . exact not_lt_of_ge hv_le (zcs d hv_pos hlt)
    have hπ_one:π=1:=by
     ext i
     have hge:∀ k:ℕ,∀ x:Fin (d+1),x.val=k->k≤ (π x).val:=by
      intro k;induction k with
      | zero=>intro x _;exact Nat.zero_le _
      | succ k ih =>
       intro x hx
       have h1:=ih ⟨k,by omega⟩ rfl
       have h2:=hπ_mono ⟨k,by omega⟩ x (by change k< x.val;omega)
       omega
     have hle:∀ k:ℕ,∀ x:Fin (d+1),d - x.val=k->(π x).val≤ x.val:=by
      intro k;induction k with
      | zero=>intro x hx;have:=(π x).isLt;omega
      | succ k ih =>
       intro x hx
       have h1:=ih ⟨x.val+1,by omega⟩ (by change d - (x.val+1)=k;omega)
       dsimp at h1
       have h2:=hπ_mono x ⟨x.val+1,by omega⟩ (by change x.val< x.val+1;omega)
       omega
     have h1:=hge i.val i rfl;have h2:=hle (d - i.val) i rfl;simp only[Equiv.Perm.coe_one,id_eq];omega
    subst hπ_one
    have hβ_eq':z6 d α=z6 d v:=by
     funext r;exact congrFun hβ_eq r
    have hα_eq:α=v:=zc3 d hβ_eq'
    refine ⟨?_,hα_eq⟩
    simp only[wo]
    congr 1
  . rintro ⟨hs_eq,rfl⟩ u
    rw[hs_eq];exact qc K hclosed (m+1) σ₀ hσ₀ α u
end P4
namespace P5
open Finset Function
open scoped Matrix
open P4 (qv zd)
noncomputable def zw {p:ℕ} {V:Type*} (F:V->Fin p->ℝ) (ω:Fin (p+1)->V) :
 Fin (p+1)->ℝ :=
 (zd F ω)⁻¹.mulVec (Pi.single 0 1)
lemma zbg {p:ℕ} {V:Type*} (F:V->Fin p->ℝ) (ω:Fin (p+1)->V)
 (lam:Fin (p+1)->ℝ) :
 (zd F ω).mulVec lam=Pi.single 0 1 ↔
  (∑ j:Fin (p+1),lam j=1)/\(∑ j:Fin (p+1),lam j•F (ω j)=0):=by
 constructor
 . intro h
   refine ⟨?_,?_⟩
   . have h0:=congrFun h 0
     simpa[Matrix.mulVec,dotProduct,zd] using h0
   . funext r
     have hr:=congrFun h r.succ;simp only[Matrix.mulVec,dotProduct,zd,Fin.cases_succ,Pi.single_eq_of_ne (Fin.succ_ne_zero r)] at hr;simpa[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using hr
 . rintro ⟨hsum,hval⟩
   funext i
   cases i using Fin.cases with
   | zero=>simpa[Matrix.mulVec,dotProduct,zd] using hsum
   | succ r =>
    have hr:=congrFun hval r;simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hr;simpa[Matrix.mulVec,dotProduct,zd,Pi.single_eq_of_ne (Fin.succ_ne_zero r),mul_comm] using hr
lemma qk {p:ℕ} {V:Type*} (F:V->Fin p->ℝ) (ω:Fin (p+1)->V)
 (hdet:(zd F ω).det≠ 0) :
 (∑ j:Fin (p+1),zw F ω j=1) ∧
 (∑ j:Fin (p+1),zw F ω j•F (ω j)=0):=by
 rw[← zbg];dsimp only[zw];rw[Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),Matrix.one_mulVec]
lemma zbu {p:ℕ} {V:Type*} (F:V->Fin p->ℝ) (ω:Fin (p+1)->V)
 (hdet:(zd F ω).det≠ 0) (lam:Fin (p+1)->ℝ)
 (hsum:∑ j:Fin (p+1),lam j=1) (hval:∑ j:Fin (p+1),lam j•F (ω j)=0) :
 lam=zw F ω:=by
 have hmv:(zd F ω).mulVec lam=Pi.single 0 1:=(zbg F ω lam).mpr ⟨hsum,hval⟩
 calc lam=(1:Matrix (Fin (p+1)) (Fin (p+1)) ℝ).mulVec lam:=(Matrix.one_mulVec lam).symm
   _ = ((zd F ω)⁻¹*zd F ω).mulVec lam:=by
       rw[Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)]
   _ = (zd F ω)⁻¹.mulVec ((zd F ω).mulVec lam):=(Matrix.mulVec_mulVec _ _ _).symm
   _ = zw F ω:=by rw[hmv];rfl
lemma wb {p:ℕ} {V:Type*} (F:V->Fin p->ℝ) (ω:Fin (p+1)->V)
 (hdet:(zd F ω).det≠ 0)
 (hface:∀ k:Fin (p+1),(qv F (fun j=>ω (k.succAbove j))).det≠ 0)
 (k:Fin (p+1)):zw F ω k≠ 0:=by
 intro hk0;have ⟨hsum,hval⟩:=qk F ω hdet
 let lam':Fin p->ℝ:=fun j=>zw F ω (k.succAbove j)
 have hsum':∑ j:Fin p,lam' j=1:=by
  have h1:=Fin.sum_univ_succAbove (fun j=>zw F ω j) k
  rw[hk0,zero_add] at h1;exact h1.symm.trans hsum
 have hne:lam'≠ 0:=fun h=>by
  have:∑ j:Fin p,lam' j=0:=by simp[h]
  linarith
 have hmv:(qv F (fun j=>ω (k.succAbove j))).mulVec lam'=0:=by
  funext r;have hr:=congrFun hval r;simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hr
  rw[Fin.sum_univ_succAbove (fun j=>zw F ω j*F (ω j) r) k,hk0,zero_mul,zero_add] at hr
  simpa[Matrix.mulVec,dotProduct,qv,lam',mul_comm] using hr
 exact hface k (Matrix.exists_mulVec_eq_zero_iff.mp ⟨lam',hne,hmv⟩)
noncomputable def zx {p:ℕ} {V:Type*} (F:V->Fin p->ℝ) (ω:Fin (p+1)->V):Prop :=∀ j:Fin (p+1),0< zw F ω j
noncomputable def zh {p:ℕ} {V:Type*} (F:V->Fin p->ℝ) (ω:Fin (p+1)->V):ℤ :=
 open Classical in
 if zx F ω then (if 0< (zd F ω).det then 1 else -1) else 0
lemma zbo {p:ℕ} {V:Type*} (F:V->Fin p->ℝ) (E:Fin (p+2)->V) :
 let u:Fin (p+2)->ℝ:=fun k =>
  ((-1:ℝ) ^ k.val)*(zd F (fun j=>E (k.succAbove j))).det
 (∑ k:Fin (p+2),u k=0)/\(∑ k:Fin (p+2),u k•F (E k)=0):=by
 intro u
 have hrow_id:∀ (r:Fin (p+1)),
  ∑ k:Fin (p+2),(Fin.cases (1:ℝ) (fun i=>F (E k) i) r)*u k=0:=by
  intro r
  let M:Matrix (Fin (p+2)) (Fin (p+2)) ℝ:=fun i j =>
   Fin.cases (Fin.cases (1:ℝ) (fun a=>F (E j) a) r)
    (fun i'=>Fin.cases (1:ℝ) (fun a=>F (E j) a) i') i
  have hdet0:M.det=0 :=
   Matrix.det_zero_of_row_eq (show (0:Fin (p+2))≠ r.succ from (Fin.succ_ne_zero r).symm)
    (by funext j;simp[M])
  rw[Matrix.det_succ_row_zero] at hdet0
  have hsub:∀ k:Fin (p+2),M.submatrix Fin.succ k.succAbove =
   zd F (fun j=>E (k.succAbove j)):=fun k=>by
   ext i j;simp[Matrix.submatrix,M,zd]
  simp_rw[hsub] at hdet0;rw[← hdet0]
  refine sum_congr rfl fun k _ => ?_
  simp only[M,Fin.cases_zero,u];ring
 refine ⟨?_,?_⟩
 . simpa using hrow_id 0
 . funext a
   have ha:=hrow_id a.succ;simp only[Fin.cases_succ] at ha;simpa[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using ha
theorem wu {p:ℕ} {V:Type*} (F:V->Fin p->ℝ) (E:Fin (p+2)->V)
 (hdet:∀ k:Fin (p+2),(zd F (fun j=>E (k.succAbove j))).det≠ 0)
 (hface:∀ (k:Fin (p+2)) (r:Fin (p+1)),(qv F (fun j=>E (k.succAbove (r.succAbove j)))).det≠ 0) :
 (∀ k:Fin (p+2),¬ zx F (fun j=>E (k.succAbove j))) ∨
 (∃ k_pos k_neg:Fin (p+2),k_pos≠ k_neg ∧
  (∀ k:Fin (p+2),zx F (fun j=>E (k.succAbove j)) ↔ k=k_pos\/k=k_neg) ∧
  (((-1:ℤ) ^ k_pos.val)*zh F (fun j=>E (k_pos.succAbove j))=1) ∧
  (((-1:ℤ) ^ k_neg.val)*zh F (fun j=>E (k_neg.succAbove j))=-1)):=by
 classical
 let u:Fin (p+2)->ℝ:=fun k =>
  ((-1:ℝ) ^ k.val)*(zd F (fun j=>E (k.succAbove j))).det
 have hu_ne:∀ k:Fin (p+2),u k≠ 0:=fun k =>
  mul_ne_zero (pow_ne_zero k.val (by norm_num)) (hdet k)
 have hu_sum:∑ k:Fin (p+2),u k=0:=(zbo F E).1;have hu_val:∑ k:Fin (p+2),u k•F (E k)=0:=(zbo F E).2
 let lam₀:Fin (p+2)->ℝ:=fun k =>
  Fin.cases 0 (zw F (fun j=>E ((0:Fin (p+2)).succAbove j))) k
 have hlam0_sum:∑ k:Fin (p+2),lam₀ k=1:=by
  rw[Fin.sum_univ_succ];simp only[lam₀,Fin.cases_zero,Fin.cases_succ,zero_add];exact (qk F _ (hdet 0)).1
 have hlam0_val:∑ k:Fin (p+2),lam₀ k•F (E k)=0:=by
  rw[Fin.sum_univ_succ];simp only[lam₀,Fin.cases_zero,Fin.cases_succ,zero_smul,zero_add];exact (qk F _ (hdet 0)).2
 have hline:∀ lam:Fin (p+2)->ℝ,
  (∑ k:Fin (p+2),lam k=1)->(∑ k:Fin (p+2),lam k•F (E k)=0)->
  ∃ s:ℝ,lam=fun k=>lam₀ k+s*u k:=by
  intro lam hsum hval;let s:ℝ:=(lam 0 - lam₀ 0)/u 0
  refine ⟨s,?_⟩
  let δ:Fin (p+1)->ℝ:=fun j=>lam j.succ - (lam₀ j.succ+s*u j.succ)
  have hδ0:lam 0 - (lam₀ 0+s*u 0)=0:=by
   dsimp only[s];field_simp [hu_ne 0];ring
  have hδ_mv:(zd F (fun j=>E ((0:Fin (p+2)).succAbove j))).mulVec δ=0:=by
   funext i
   cases i using Fin.cases with
   | zero =>
    simp only[Matrix.mulVec,dotProduct,zd,Fin.cases_zero,one_mul,Pi.zero_apply]
    have htot:∑ k:Fin (p+2),(lam k - (lam₀ k+s*u k))=0:=by
     simp only[sum_sub_distrib,sum_add_distrib,← mul_sum,hsum,hlam0_sum,hu_sum,mul_zero,add_zero,sub_self]
    rw[Fin.sum_univ_succ,hδ0,zero_add] at htot;exact htot
   | succ r =>
    simp only[Matrix.mulVec,dotProduct,zd,Fin.cases_succ,Pi.zero_apply]
    have htot:∑ k:Fin (p+2),(lam k - (lam₀ k+s*u k))*F (E k) r=0:=by
     have h1:=congrFun hval r;have h2:=congrFun hlam0_val r;have h3:=congrFun hu_val r;simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h1 h2 h3
     have hsub:∑ k:Fin (p+2),(lam k - (lam₀ k+s*u k))*F (E k) r =
      (∑ k:Fin (p+2),lam k*F (E k) r) -
      ((∑ k:Fin (p+2),lam₀ k*F (E k) r)+s*∑ k:Fin (p+2),u k*F (E k) r):=by
      simp only[sub_mul,add_mul,mul_assoc,sum_sub_distrib,sum_add_distrib,← mul_sum]
     rw[hsub,h1,h2,h3];ring
    rw[Fin.sum_univ_succ,hδ0,zero_mul,zero_add] at htot;simpa[δ,Fin.succAbove_zero,mul_comm] using htot
  have hδ_zero:δ=0:=by
   by_contra hne
   exact hdet 0 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨δ,hne,hδ_mv⟩)
  funext k
  cases k using Fin.cases with
  | zero=>linarith
  | succ j =>
   have:=congrFun hδ_zero j
   dsimp only[δ,Pi.zero_apply] at this;linarith
 let s_of:Fin (p+2)->ℝ:=fun k=>-lam₀ k/u k
 have hsol_at:∀ (k:Fin (p+2)) (j:Fin (p+1)),
  lam₀ (k.succAbove j)+s_of k*u (k.succAbove j) =zw F (fun r=>E (k.succAbove r)) j:=by
  intro k
  have hk0:lam₀ k+s_of k*u k=0:=by dsimp only[s_of];field_simp [hu_ne k];ring
  have hsum_k:∑ j:Fin (p+1),(lam₀ (k.succAbove j)+s_of k*u (k.succAbove j))=1:=by
   have htot:∑ r:Fin (p+2),(lam₀ r+s_of k*u r)=1:=by
    rw[sum_add_distrib,← mul_sum,hlam0_sum,hu_sum,mul_zero,add_zero]
   rw[Fin.sum_univ_succAbove (fun r=>lam₀ r+s_of k*u r) k,hk0,zero_add] at htot
   exact htot
  have hval_k:∑ j:Fin (p+1),(lam₀ (k.succAbove j)+s_of k*u (k.succAbove j))•F (E (k.succAbove j))=0:=by
   have htot:∑ r:Fin (p+2),(lam₀ r+s_of k*u r)•F (E r)=0:=by
    simp only[add_smul,sum_add_distrib,mul_smul,← smul_sum,hlam0_val,hu_val,smul_zero,add_zero]
   rw[Fin.sum_univ_succAbove (fun r=>(lam₀ r+s_of k*u r)•F (E r)) k,hk0,zero_smul,zero_add] at htot
   exact htot
  exact congrFun (zbu F _ (hdet k) _ hsum_k hval_k)
 have hs_inj:Function.Injective s_of:=by
  intro a b hab
  by_contra hne
  obtain ⟨j,hj⟩:=Fin.exists_succAbove_eq (Ne.symm hne);have h1:=hsol_at a j;rw[hj,hab] at h1
  have hb0:lam₀ b+s_of b*u b=0:=by dsimp only[s_of];field_simp [hu_ne b];ring
  rw[hb0] at h1;exact wb F _ (hdet a) (hface a) j h1.symm
 have hhasZero_iff:∀ k:Fin (p+2),
  zx F (fun r=>E (k.succAbove r)) ↔
   (∀ r:Fin (p+2),0< u r->r≠ k->s_of r< s_of k) ∧
   (∀ r:Fin (p+2),u r< 0->r≠ k->s_of k< s_of r):=by
  intro k
  constructor
  . intro hz
    refine ⟨fun r hur hrne=>?_,fun r hur hrne=>?_⟩
    . obtain ⟨j,hj⟩:=Fin.exists_succAbove_eq hrne
      have hpos:0< lam₀ r+s_of k*u r:=by rw[← hj,hsol_at k j];exact hz j
      have hr0:lam₀ r=-s_of r*u r:=by dsimp only[s_of];field_simp [hu_ne r]
      rw[hr0] at hpos;nlinarith
    . obtain ⟨j,hj⟩:=Fin.exists_succAbove_eq hrne
      have hpos:0< lam₀ r+s_of k*u r:=by rw[← hj,hsol_at k j];exact hz j
      have hr0:lam₀ r=-s_of r*u r:=by dsimp only[s_of];field_simp [hu_ne r]
      rw[hr0] at hpos;nlinarith
  . rintro ⟨hpos_r,hneg_r⟩ j
    rw[← hsol_at k j]
    set r:=k.succAbove j
    have hrne:r≠ k:=k.succAbove_ne j
    have hr0:lam₀ r=-s_of r*u r:=by dsimp only[s_of];field_simp [hu_ne r]
    rw[hr0]
    rcases lt_or_gt_of_ne (hu_ne r) with hneg | hpos
    . have:=hneg_r r hneg hrne;nlinarith
    . have:=hpos_r r hpos hrne;nlinarith
 let posSet:Finset (Fin (p+2)):=Finset.univ.filter fun k=>0< u k
 let negSet:Finset (Fin (p+2)):=Finset.univ.filter fun k=>u k< 0
 have hpos_ne:posSet.Nonempty:=by
  by_contra hemp
  rw[Finset.not_nonempty_iff_eq_empty] at hemp
  have hall:∀ k:Fin (p+2),u k< 0:=fun k=>by
   rcases lt_or_gt_of_ne (hu_ne k) with h | h
   . exact h
   . exfalso
     have:k∈posSet:=mem_filter.mpr ⟨Finset.mem_univ k,h⟩
     rw[hemp] at this;exact Finset.notMem_empty k this
  have hlt0:∑ k:Fin (p+2),u k< 0 :=Finset.sum_neg (fun k _ => hall k) ⟨0,Finset.mem_univ 0⟩
  linarith
 have hneg_ne:negSet.Nonempty:=by
  by_contra hemp
  rw[Finset.not_nonempty_iff_eq_empty] at hemp
  have hall:∀ k:Fin (p+2),0< u k:=fun k=>by
   rcases lt_or_gt_of_ne (hu_ne k) with h | h
   . exfalso
     have:k∈negSet:=mem_filter.mpr ⟨Finset.mem_univ k,h⟩
     rw[hemp] at this;exact Finset.notMem_empty k this
   . exact h
  have hgt0:0< ∑ k:Fin (p+2),u k :=sum_pos (fun k _ => hall k) ⟨0,Finset.mem_univ 0⟩
  linarith
 obtain ⟨k_pos,hk_pos_mem,hk_pos_max⟩:=Finset.exists_max_image posSet s_of hpos_ne;obtain ⟨k_neg,hk_neg_mem,hk_neg_min⟩:=Finset.exists_min_image negSet s_of hneg_ne;have huk_pos:0< u k_pos:=(mem_filter.mp hk_pos_mem).2;have huk_neg:u k_neg< 0:=(mem_filter.mp hk_neg_mem).2
 have hkne:k_pos≠ k_neg:=fun h=>by subst h;linarith
 rcases lt_or_gt_of_ne (fun h=>hkne (hs_inj h)) with hlt | hgt
 ·
  right
  refine ⟨k_pos,k_neg,hkne,?_,?_,?_⟩
  . intro k
    rw[hhasZero_iff k]
    constructor
    . rintro ⟨h1,h2⟩
      by_contra hnot
      push Not at hnot
      have hle1:s_of k_pos< s_of k:=h1 k_pos huk_pos hnot.1.symm;have hle2:s_of k< s_of k_neg:=h2 k_neg huk_neg hnot.2.symm
      rcases lt_or_gt_of_ne (hu_ne k) with huk | huk
      . have:=hk_neg_min k (mem_filter.mpr ⟨Finset.mem_univ k,huk⟩);linarith
      . have:=hk_pos_max k (mem_filter.mpr ⟨Finset.mem_univ k,huk⟩);linarith
    . rintro (rfl | rfl)
      . refine ⟨fun r hur hrne=>?_,fun r hur _ => ?_⟩
        . have hle:=hk_pos_max r (mem_filter.mpr ⟨Finset.mem_univ r,hur⟩)
          exact lt_of_le_of_ne hle (fun heq=>hrne (hs_inj heq))
        . have hge:=hk_neg_min r (mem_filter.mpr ⟨Finset.mem_univ r,hur⟩)
          linarith
      . refine ⟨fun r hur _ => ?_,fun r hur hrne=>?_⟩
        . have hle:=hk_pos_max r (mem_filter.mpr ⟨Finset.mem_univ r,hur⟩)
          linarith
        . have hge:=hk_neg_min r (mem_filter.mpr ⟨Finset.mem_univ r,hur⟩)
          exact lt_of_le_of_ne hge (fun heq=>hrne (hs_inj heq.symm))
  . have hz_pos:zx F (fun j=>E (k_pos.succAbove j)):=(hhasZero_iff k_pos).mpr
     ⟨fun r hur hrne=>lt_of_le_of_ne (hk_pos_max r (mem_filter.mpr ⟨Finset.mem_univ r,hur⟩))
      (fun heq=>hrne (hs_inj heq)),
      fun r hur _ => lt_of_lt_of_le hlt (hk_neg_min r (mem_filter.mpr ⟨Finset.mem_univ r,hur⟩))⟩
    simp only[zh,hz_pos,↓reduceIte];dsimp only[u] at huk_pos
    rcases Nat.even_or_odd k_pos.val with hev | hodd
    . rw[hev.neg_one_pow,one_mul] at huk_pos ⊢
      rw[if_pos huk_pos]
    . rw[hodd.neg_one_pow,neg_one_mul] at huk_pos ⊢
      rw[if_neg (by linarith)];norm_num
  . have hz_neg:zx F (fun j=>E (k_neg.succAbove j)):=(hhasZero_iff k_neg).mpr
     ⟨fun r hur _ => lt_of_le_of_lt (hk_pos_max r (mem_filter.mpr ⟨Finset.mem_univ r,hur⟩)) hlt,
      fun r hur hrne=>lt_of_le_of_ne (hk_neg_min r (mem_filter.mpr ⟨Finset.mem_univ r,hur⟩))
       (fun heq=>hrne (hs_inj heq.symm))⟩
    simp only[zh,hz_neg,↓reduceIte];dsimp only[u] at huk_neg
    rcases Nat.even_or_odd k_neg.val with hev | hodd
    . rw[hev.neg_one_pow,one_mul] at huk_neg ⊢
      rw[if_neg (by linarith)]
    . rw[hodd.neg_one_pow,neg_one_mul] at huk_neg ⊢
      rw[if_pos (by linarith)]
 ·
  left
  intro k hz;obtain ⟨h1,h2⟩:=(hhasZero_iff k).mp hz
  by_cases hk1:k=k_pos
  . subst hk1;have:=h2 k_neg huk_neg hkne.symm;linarith
  . by_cases hk2:k=k_neg
    . subst hk2;have:=h1 k_pos huk_pos hkne;linarith
    . have:=h1 k_pos huk_pos (Ne.symm hk1)
      have:=h2 k_neg huk_neg (Ne.symm hk2)
      linarith
lemma w3 {p:ℕ} {V:Type*} (F:V->Fin p->ℝ) (E:Fin (p+2)->V)
 (hdet:∀ k:Fin (p+2),(zd F (fun j=>E (k.succAbove j))).det≠ 0)
 (hface:∀ (k:Fin (p+2)) (r:Fin (p+1)),(qv F (fun j=>E (k.succAbove (r.succAbove j)))).det≠ 0) :
 ∑ k:Fin (p+2),((-1:ℤ) ^ k.val)*zh F (fun j=>E (k.succAbove j))=0:=by
 classical
 rcases wu F E hdet hface with hnone | ⟨k_pos,k_neg,hne,hiff,hpos,hneg⟩
 . refine sum_eq_zero fun k _ => ?_
   simp[zh,hnone k]
 . rw[← sum_subset (show ({k_pos,k_neg}:Finset _)⊆Finset.univ from Finset.subset_univ _)]
   . rw[sum_pair hne,hpos,hneg];norm_num
   . intro k _ hnot
     simp only[Finset.mem_insert,Finset.mem_singleton,not_or] at hnot
     have hnz:¬ zx F (fun j=>E (k.succAbove j)):=by
      rw[hiff k];push Not;exact hnot
     simp[zh,hnz]
noncomputable def zf (A B q:ℝ × ℝ):ℤ :=
 if A.2< B.2 then
  if A.2≤ q.2/\q.2< B.2 ∧
   A.1+((q.2 - A.2)/(B.2 - A.2))*(B.1 - A.1)< q.1 then 1 else 0
 else if B.2< A.2 then
  if B.2≤ q.2/\q.2< A.2 ∧
   B.1+((q.2 - B.2)/(A.2 - B.2))*(A.1 - B.1)< q.1 then -1 else 0
 else 0
lemma zas (A B q₀:ℝ × ℝ) (hAB:A.2< B.2) (hnot:q₀ ∉ segment ℝ A B) :
 ∃ r> 0,∀ q:ℝ × ℝ,|q.1 - q₀.1|< r->|q.2 - q₀.2|< r->
  zf A B q - zf A B q₀ =
   if q.2< q₀.2 then
    (if B.2=q₀.2/\B.1< q₀.1 then 1 else 0) -
    (if A.2=q₀.2/\A.1< q₀.1 then 1 else 0)
   else 0:=by
 have hA_ne:A≠ q₀:=fun h=>hnot (h ▸ left_mem_segment ℝ A B)
 have hB_ne:B≠ q₀:=fun h=>hnot (h ▸ right_mem_segment ℝ A B)
 have hseg_param:∀ s:ℝ,0≤ s->s≤ 1->
  (A.1+s*(B.1 - A.1),A.2+s*(B.2 - A.2))∈segment ℝ A B:=fun s hs0 hs1=>by
  refine ⟨1 - s,s,by linarith,hs0,by ring,?_⟩
  ext <;> dsimp <;> ring
 let xof:ℝ->ℝ:=fun t=>A.1+((t - A.2)/(B.2 - A.2))*(B.1 - A.1)
 have hcont:Continuous xof:=by fun_prop
 have hxA:xof A.2=A.1:=by simp[xof]
 have hxB:xof B.2=B.1:=by
  dsimp only[xof];field_simp [(sub_pos.mpr hAB).ne'];ring
 by_cases hA2:A.2=q₀.2
 . have hA1_ne:A.1≠ q₀.1:=fun h1=>hA_ne (Prod.ext h1 hA2)
   have hδ_pos:0< |A.1 - q₀.1|/2:=by positivity
   obtain ⟨δ,hδ,hclose⟩:=Metric.continuousAt_iff.mp hcont.continuousAt (|A.1 - q₀.1|/2) hδ_pos;let r:=min (min δ (|A.1 - q₀.1|/2)) (B.2 - q₀.2)
   have hr:0< r:=lt_min (lt_min hδ hδ_pos) (by linarith)
   refine ⟨r,hr,fun q hq1 hq2=>?_⟩
   have hq_δ:|q.2 - q₀.2|< δ:=lt_of_lt_of_le hq2 ((min_le_left _ _).trans (min_le_left _ _));have hq_half:|q.1 - q₀.1|< |A.1 - q₀.1|/2:=lt_of_lt_of_le hq1 ((min_le_left _ _).trans (min_le_right _ _))
   have hq_B:q.2< B.2:=by
    have:=lt_of_lt_of_le hq2 (min_le_right _ _)
    rw[abs_lt] at this;linarith
   have hx_close:|xof q.2 - A.1|< |A.1 - q₀.1|/2:=by
    have:=hclose (show dist q.2 q₀.2< δ by simpa[Real.dist_eq] using hq_δ)
    rw[Real.dist_eq,← hA2,hxA] at this;exact this
   have hside:xof q.2< q.1 ↔ A.1< q₀.1:=by
    rw[abs_lt] at hx_close hq_half
    rcases lt_or_gt_of_ne hA1_ne with hlt | hgt
    . rw[abs_of_neg (by linarith)] at hx_close hq_half
      constructor <;> intro _ <;> linarith
    . rw[abs_of_pos (by linarith)] at hx_close hq_half
      constructor <;> intro h <;> linarith
   have hcross0:zf A B q₀=if A.1< q₀.1 then 1 else 0:=by
    unfold zf
    rw[if_pos hAB,hA2]
    have hltB:q₀.2< B.2:=by linarith
    have hx0:A.1+(q₀.2 - q₀.2)/(B.2 - q₀.2)*(B.1 - A.1)=A.1:=by simp
    simp[hltB]
   have hB2_ne:B.2≠ q₀.2:=by linarith
   rw[hcross0]
   by_cases hltq:q.2< q₀.2
   . rw[if_pos hltq]
     have hcrossq:zf A B q=0:=by
      unfold zf
      rw[if_pos hAB,if_neg (fun h=>by linarith [h.1])]
     rw[hcrossq];simp only[hB2_ne,false_and,↓reduceIte,hA2,true_and,zero_sub]
   . rw[if_neg hltq]
     have hcrossq:zf A B q=if A.1< q₀.1 then 1 else 0:=by
      unfold zf
      rw[if_pos hAB]
      have hcond:(A.2≤ q.2/\q.2< B.2/\xof q.2< q.1) ↔ A.1< q₀.1:=by
       constructor
       . intro h;exact hside.mp h.2.2
       . intro h;exact ⟨by linarith,hq_B,hside.mpr h⟩
      by_cases h1:A.1< q₀.1
      . rw[if_pos (hcond.mpr h1),if_pos h1]
      . rw[if_neg (fun h=>h1 (hcond.mp h)),if_neg h1]
     rw[hcrossq,sub_self]
 . by_cases hB2:B.2=q₀.2
   . have hB1_ne:B.1≠ q₀.1:=fun h1=>hB_ne (Prod.ext h1 hB2)
     have hδ_pos:0< |B.1 - q₀.1|/2:=by positivity
     obtain ⟨δ,hδ,hclose⟩:=Metric.continuousAt_iff.mp hcont.continuousAt (|B.1 - q₀.1|/2) hδ_pos;let r:=min (min δ (|B.1 - q₀.1|/2)) (q₀.2 - A.2)
     have hr:0< r:=lt_min (lt_min hδ hδ_pos) (by linarith)
     refine ⟨r,hr,fun q hq1 hq2=>?_⟩
     have hq_δ:|q.2 - q₀.2|< δ:=lt_of_lt_of_le hq2 ((min_le_left _ _).trans (min_le_left _ _));have hq_half:|q.1 - q₀.1|< |B.1 - q₀.1|/2:=lt_of_lt_of_le hq1 ((min_le_left _ _).trans (min_le_right _ _))
     have hq_A:A.2≤ q.2:=by
      have:=lt_of_lt_of_le hq2 (min_le_right _ _)
      rw[abs_lt] at this;linarith
     have hx_close:|xof q.2 - B.1|< |B.1 - q₀.1|/2:=by
      have:=hclose (show dist q.2 q₀.2< δ by simpa[Real.dist_eq] using hq_δ)
      rw[Real.dist_eq,← hB2,hxB] at this;exact this
     have hside:xof q.2< q.1 ↔ B.1< q₀.1:=by
      rw[abs_lt] at hx_close hq_half
      rcases lt_or_gt_of_ne hB1_ne with hlt | hgt
      . rw[abs_of_neg (by linarith)] at hx_close hq_half
        constructor <;> intro _ <;> linarith
      . rw[abs_of_pos (by linarith)] at hx_close hq_half
        constructor <;> intro h <;> linarith
     have hcross0:zf A B q₀=0:=by
      unfold zf
      rw[if_pos hAB,if_neg (fun h=>by linarith [h.2.1])]
     rw[hcross0,sub_zero]
     by_cases hltq:q.2< q₀.2
     . rw[if_pos hltq]
       have hcrossq:zf A B q=if B.1< q₀.1 then 1 else 0:=by
        unfold zf
        rw[if_pos hAB]
        have hcond:(A.2≤ q.2/\q.2< B.2/\xof q.2< q.1) ↔ B.1< q₀.1:=by
         constructor
         . intro h;exact hside.mp h.2.2
         . intro h;exact ⟨hq_A,by linarith,hside.mpr h⟩
        by_cases h1:B.1< q₀.1
        . rw[if_pos (hcond.mpr h1),if_pos h1]
        . rw[if_neg (fun h=>h1 (hcond.mp h)),if_neg h1]
       rw[hcrossq];simp only[hA2,false_and,↓reduceIte,hB2,true_and,sub_zero]
     . rw[if_neg hltq]
       unfold zf
       rw[if_pos hAB,if_neg (fun h=>by linarith [h.2.1])]
   . by_cases hmid:A.2< q₀.2/\q₀.2< B.2
     . have hx0_ne:xof q₀.2≠ q₀.1:=by
        intro hx0
        apply hnot
        let s:=(q₀.2 - A.2)/(B.2 - A.2)
        have hs0:0≤ s:=div_nonneg (by linarith [hmid.1]) (by linarith)
        have hs1:s≤ 1:=(div_le_one (by linarith)).mpr (by linarith [hmid.2])
        have hpt:=hseg_param s hs0 hs1
        have hq_eq:(A.1+s*(B.1 - A.1),A.2+s*(B.2 - A.2))=q₀:=by
         ext
         . exact hx0
         . dsimp only[s];field_simp [(sub_pos.mpr hAB).ne'];ring
        rwa[hq_eq] at hpt
       have hδ_pos:0< |xof q₀.2 - q₀.1|/2:=by positivity
       obtain ⟨δ,hδ,hclose⟩:=Metric.continuousAt_iff.mp hcont.continuousAt (|xof q₀.2 - q₀.1|/2) hδ_pos;let r:=min (min δ (|xof q₀.2 - q₀.1|/2)) (min (q₀.2 - A.2) (B.2 - q₀.2))
       have hr:0< r:=lt_min (lt_min hδ hδ_pos) (lt_min (by linarith [hmid.1]) (by linarith [hmid.2]))
       refine ⟨r,hr,fun q hq1 hq2=>?_⟩
       have hq_δ:|q.2 - q₀.2|< δ:=lt_of_lt_of_le hq2 ((min_le_left _ _).trans (min_le_left _ _));have hq_half:|q.1 - q₀.1|< |xof q₀.2 - q₀.1|/2:=lt_of_lt_of_le hq1 ((min_le_left _ _).trans (min_le_right _ _))
       have hq_mid:A.2≤ q.2/\q.2< B.2:=by
        have h1:=lt_of_lt_of_le hq2 ((min_le_right _ _).trans (min_le_left _ _));have h2:=lt_of_lt_of_le hq2 ((min_le_right _ _).trans (min_le_right _ _))
        rw[abs_lt] at h1 h2;exact ⟨by linarith,by linarith⟩
       have hx_close:|xof q.2 - xof q₀.2|< |xof q₀.2 - q₀.1|/2:=by
        have:=hclose (show dist q.2 q₀.2< δ by simpa[Real.dist_eq] using hq_δ)
        rwa[Real.dist_eq] at this
       have hside:xof q.2< q.1 ↔ xof q₀.2< q₀.1:=by
        rw[abs_lt] at hx_close hq_half
        rcases lt_or_gt_of_ne hx0_ne with hlt | hgt
        . rw[abs_of_neg (by linarith)] at hx_close hq_half
          constructor <;> intro _ <;> linarith
        . rw[abs_of_pos (by linarith)] at hx_close hq_half
          constructor <;> intro h <;> linarith
       have hsame:zf A B q=zf A B q₀:=by
        simp only[zf,if_pos hAB]
        by_cases h1:xof q₀.2< q₀.1
        . rw[if_pos ⟨hq_mid.1,hq_mid.2,hside.mpr h1⟩,if_pos ⟨hmid.1.le,hmid.2,h1⟩]
        . rw[if_neg (fun h=>h1 (hside.mp h.2.2)),if_neg (fun h=>h1 h.2.2)]
       simp only[hsame,sub_self,hB2,hA2,false_and,↓reduceIte,ite_self]
     . have hout:q₀.2< A.2\/B.2< q₀.2:=by
        rcases lt_or_gt_of_ne hA2 with h1 | h1
        . rcases lt_or_gt_of_ne hB2 with h2 | h2
          . exact Or.inr h2
          . exact (hmid ⟨h1,h2⟩).elim
        . exact Or.inl h1
       let r:=min |q₀.2 - A.2| |q₀.2 - B.2|
       have hr:0< r:=lt_min (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hA2)))
        (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hB2)))
       refine ⟨r,hr,fun q _ hq2=>?_⟩
       have h1:=lt_of_lt_of_le hq2 (min_le_left _ _);have h2:=lt_of_lt_of_le hq2 (min_le_right _ _);rw[abs_lt] at h1 h2
       have hzero:∀ p:ℝ × ℝ,(p.2< A.2\/B.2< p.2)->zf A B p=0:=fun p hp=>by
        simp only[zf,if_pos hAB]
        rw[if_neg];rintro ⟨hpa,hpb,_⟩;rcases hp with h | h <;> linarith
       have hqout:q.2< A.2\/B.2< q.2:=by
        rcases hout with h | h
        . rw[abs_of_neg (by linarith)] at h1;exact Or.inl (by linarith)
        . rw[abs_of_pos (by linarith)] at h2;exact Or.inr (by linarith)
       simp only[hzero q hqout,hzero q₀ hout,sub_self,hB2,hA2,false_and,↓reduceIte,ite_self]
lemma zac (A B q₀:ℝ × ℝ) (hnot:q₀ ∉ segment ℝ A B) :
 ∃ r> 0,∀ q:ℝ × ℝ,|q.1 - q₀.1|< r->|q.2 - q₀.2|< r->
  zf A B q - zf A B q₀ =
   if q.2< q₀.2 then
    (if B.2=q₀.2/\B.1< q₀.1 then 1 else 0) -
    (if A.2=q₀.2/\A.1< q₀.1 then 1 else 0)
   else 0:=by
 by_cases hAB:A.2< B.2
 . exact zas A B q₀ hAB hnot
 . by_cases hBA:B.2< A.2
   . have hnot':q₀ ∉ segment ℝ B A:=by rwa[segment_symm]
     have hneg_eq:∀ q:ℝ × ℝ,zf A B q=-zf B A q:=fun q=>by
      simp only[zf,if_neg hAB,if_pos hBA]
      split_ifs <;> norm_num
     obtain ⟨r,hr,hup⟩:=zas B A q₀ hBA hnot'
     refine ⟨r,hr,fun q hq1 hq2=>?_⟩
     rw[hneg_eq q,hneg_eq q₀];have h:=hup q hq1 hq2
     split_ifs at h ⊢ <;> omega
   . have hA_ne:A≠ q₀:=fun h=>hnot (h ▸ left_mem_segment ℝ A B)
     have hB_ne:B≠ q₀:=fun h=>hnot (h ▸ right_mem_segment ℝ A B)
     have hseg_param:∀ s:ℝ,0≤ s->s≤ 1->
      (A.1+s*(B.1 - A.1),A.2+s*(B.2 - A.2))∈segment ℝ A B:=fun s hs0 hs1=>by
      refine ⟨1 - s,s,by linarith,hs0,by ring,?_⟩
      ext <;> dsimp <;> ring
     have hEq:A.2=B.2:=le_antisymm (le_of_not_gt hBA) (le_of_not_gt hAB)
     refine ⟨1,one_pos,fun q _ _ => ?_⟩
     simp only[zf,if_neg hAB,if_neg hBA,sub_self]
     by_cases h2:A.2=q₀.2
     . have hB2:B.2=q₀.2:=hEq.symm.trans h2
       have hside:A.1< q₀.1 ↔ B.1< q₀.1:=by
        have hA1:A.1≠ q₀.1:=fun h=>hA_ne (Prod.ext h h2)
        have hB1:B.1≠ q₀.1:=fun h=>hB_ne (Prod.ext h hB2)
        constructor <;> intro h <;> by_contra! h'
        . have hlt:A.1< B.1:=by linarith
          let s:=(q₀.1 - A.1)/(B.1 - A.1)
          have hs0:0≤ s:=div_nonneg (by linarith) (by linarith)
          have hs1:s≤ 1:=(div_le_one (by linarith)).mpr (by linarith)
          have hpt:=hseg_param s hs0 hs1
          have hq_eq:(A.1+s*(B.1 - A.1),A.2+s*(B.2 - A.2))=q₀:=by
           ext
           . dsimp only[s];field_simp [(sub_pos.mpr hlt).ne'];ring
           . rw[h2,hB2];ring
          exact hnot (hq_eq ▸ hpt)
        . have hlt:B.1< A.1:=by linarith
          let s:=(q₀.1 - A.1)/(B.1 - A.1)
          have hs0:0≤ s:=div_nonneg_of_nonpos (by linarith) (by linarith)
          have hs1:s≤ 1:=by
           rw[div_le_iff_of_neg (by linarith)];linarith
          have hpt:=hseg_param s hs0 hs1
          have hq_eq:(A.1+s*(B.1 - A.1),A.2+s*(B.2 - A.2))=q₀:=by
           ext
           . dsimp only[s];field_simp [(sub_neg.mpr hlt).ne];ring
           . rw[h2,hB2];ring
          exact hnot (hq_eq ▸ hpt)
       by_cases hltq:q.2< q₀.2
       . rw[if_pos hltq]
         by_cases h1:A.1< q₀.1
         . rw[if_pos ⟨hB2,hside.mp h1⟩,if_pos ⟨h2,h1⟩,sub_self]
         . rw[if_neg (fun h=>h1 (hside.mpr h.2)),if_neg (fun h=>h1 h.2),sub_self]
       . rw[if_neg hltq]
     . have hB2:B.2≠ q₀.2:=fun h=>h2 (hEq.trans h)
       simp only[hB2,h2,false_and,↓reduceIte,sub_self,ite_self]
lemma zal {α:Type*} {c d:ℝ} (hcd:c≤ d) (f:ℝ->α)
 (hloc:∀ s∈Set.Icc c d,∃ δ> 0,∀ t∈Set.Icc c d,|t - s|< δ->f t=f s) :
 f c=f d:=by
 let S:Set ℝ:={s∈Set.Icc c d | f s=f c}
 let T:Set ℝ:={s∈Set.Icc c d | f s≠ f c}
 have hS_open:∀ s∈S,∃ δ> 0,∀ t∈Set.Icc c d,|t - s|< δ->t∈S:=by
  intro s hs;obtain ⟨δ,hδ,h⟩:=hloc s hs.1
  exact ⟨δ,hδ,fun t ht hdist=>⟨ht,(h t ht hdist).trans hs.2⟩⟩
 have hT_open:∀ s∈T,∃ δ> 0,∀ t∈Set.Icc c d,|t - s|< δ->t∈T:=by
  intro s hs;obtain ⟨δ,hδ,h⟩:=hloc s hs.1
  exact ⟨δ,hδ,fun t ht hdist=>⟨ht,fun hfc=>hs.2 ((h t ht hdist).symm.trans hfc)⟩⟩
 by_contra hne
 have hS_ne:S.Nonempty:=⟨c,⟨⟨le_rfl,hcd⟩,rfl⟩⟩
 have hS_bdd:BddAbove S:=⟨d,fun s hs=>hs.1.2⟩
 let s₀:=sSup S
 have hs0_in:s₀∈Set.Icc c d :=⟨le_csSup hS_bdd ⟨⟨le_rfl,hcd⟩,rfl⟩,csSup_le hS_ne fun s hs=>hs.1.2⟩
 obtain ⟨δ,hδ,h⟩:=hloc s₀ hs0_in
 obtain ⟨s₁,hs1_in,hs1_gt⟩:=exists_lt_of_lt_csSup hS_ne (show s₀ - δ< s₀ by linarith)
 have hs1_le:s₁≤ s₀:=le_csSup hS_bdd hs1_in
 have hfs0:f s₀=f c:=by
  have h1:=h s₁ hs1_in.1 (by rw[abs_lt];exact ⟨by linarith,by linarith⟩)
  exact h1.symm.trans hs1_in.2
 have hs0_lt_d:s₀< d:=lt_of_le_of_ne hs0_in.2 (fun heq=>hne (heq ▸ hfs0).symm)
 let s₂:=min d (s₀+δ/2)
 have hs2_in:s₂∈Set.Icc c d:=⟨by dsimp[s₂];exact le_min hcd (by linarith [hs0_in.1]),min_le_left _ _⟩
 have hs2_gt:s₀< s₂:=lt_min hs0_lt_d (by linarith)
 have hs2_dist:|s₂ - s₀|< δ:=by
  rw[abs_of_pos (by linarith)]
  have:s₂≤ s₀+δ/2:=min_le_right _ _
  linarith
 have hs2_S:s₂∈S:=⟨hs2_in,(h s₂ hs2_in hs2_dist).trans hfs0⟩;exact not_lt_of_ge (le_csSup hS_bdd hs2_S) hs2_gt
theorem zai {p M:ℕ} [NeZero p] {a b:ℝ} (hab:a< b)
 (A B:Fin M->ℝ × ℝ) (w:Fin M->ZMod p)
 (hbounds:∀ m:Fin M,
  -1< (A m).1/\(A m).1< 1/\-1< (B m).1/\(B m).1< 1 ∧
  a≤ (A m).2/\(A m).2≤ b/\a≤ (B m).2/\(B m).2≤ b)
 (hcycle:∀ q:ℝ × ℝ,a< q.2->q.2< b->
  (∑ m:Fin M,if A m=q then w m else 0) -
  (∑ m:Fin M,if B m=q then w m else 0)=0)
 (hbot_nz:(∑ m:Fin M,if (A m).2=a then w m else 0) -
  (∑ m:Fin M,if (B m).2=a then w m else 0)≠ 0)
 (γ:ℝ->ℝ × ℝ) (hγ_cont:ContinuousOn γ (Set.Icc 0 1))
 (hγ_in:∀ s∈Set.Icc (0:ℝ) 1,(γ s).2∈Set.Icc a b)
 (hγ0:(γ 0).1=-1) (hγ1:(γ 1).1=1) :
 ∃ s∈Set.Icc (0:ℝ) 1,∃ m:Fin M,γ s∈segment ℝ (A m) (B m):=by
 classical
 by_contra hno
 push Not at hno
 let netOut:ℝ × ℝ->ZMod p:=fun q =>
  (∑ m:Fin M,if A m=q then w m else 0) - (∑ m:Fin M,if B m=q then w m else 0)
 let allVerts:Finset (ℝ × ℝ):=Finset.univ.image A∪Finset.univ.image B
 let V_bot:Finset (ℝ × ℝ):=allVerts.filter fun q=>q.2=a
 let V_top:Finset (ℝ × ℝ):=allVerts.filter fun q=>q.2=b
 let W:ℝ × ℝ->ZMod p:=fun q =>
  (∑ m:Fin M,w m*(zf (A m) (B m) q:ZMod p)) +
  (∑ v∈V_bot,netOut v*(zf (v.1,a - 1) v q:ZMod p)) +
  (∑ v∈V_top,(-netOut v)*(zf v (v.1,b+1) q:ZMod p))
 have hall_in_seg:∀ v∈allVerts,(-1< v.1/\v.1< 1)/\∃ m:Fin M,v∈segment ℝ (A m) (B m):=by
  intro v hv
  rcases Finset.mem_union.mp hv with hA | hB
  . obtain ⟨m,_,rfl⟩:=Finset.mem_image.mp hA
    exact ⟨⟨(hbounds m).1,(hbounds m).2.1⟩,m,left_mem_segment ℝ (A m) (B m)⟩
  . obtain ⟨m,_,rfl⟩:=Finset.mem_image.mp hB
    exact ⟨⟨(hbounds m).2.2.1,(hbounds m).2.2.2.1⟩,m,right_mem_segment ℝ (A m) (B m)⟩
 have hW_loc:∀ q₀:ℝ × ℝ,a - 1< q₀.2->q₀.2< b+1->
  (∀ m:Fin M,q₀ ∉ segment ℝ (A m) (B m))->
  (∀ v∈V_bot,q₀ ∉ segment ℝ (v.1,a - 1) v)->
  (∀ v∈V_top,q₀ ∉ segment ℝ v (v.1,b+1))->
  ∃ r> 0,∀ q:ℝ × ℝ,|q.1 - q₀.1|< r->|q.2 - q₀.2|< r->W q=W q₀:=by
  intro q₀ hq0_lo hq0_hi hno_orig hno_bot hno_top
  have h1:∀ m:Fin M,∃ r> 0,∀ q:ℝ × ℝ,|q.1 - q₀.1|< r->|q.2 - q₀.2|< r->
   zf (A m) (B m) q - zf (A m) (B m) q₀ =
    if q.2< q₀.2 then (if (B m).2=q₀.2/\(B m).1< q₀.1 then 1 else 0) -
     (if (A m).2=q₀.2/\(A m).1< q₀.1 then 1 else 0) else 0 :=
   fun m=>zac (A m) (B m) q₀ (hno_orig m)
  choose r1 hr1 hjump1 using h1
  have h2:∀ v:{v // v∈V_bot},∃ r> 0,∀ q:ℝ × ℝ,|q.1 - q₀.1|< r->|q.2 - q₀.2|< r->
   zf (v.1.1,a - 1) v.1 q - zf (v.1.1,a - 1) v.1 q₀ =
    if q.2< q₀.2 then (if v.1.2=q₀.2/\v.1.1< q₀.1 then 1 else 0) -
     (if a - 1=q₀.2/\v.1.1< q₀.1 then 1 else 0) else 0 :=
   fun v=>zac (v.1.1,a - 1) v.1 q₀ (hno_bot v.1 v.2)
  choose r2 hr2 hjump2 using h2
  have h3:∀ v:{v // v∈V_top},∃ r> 0,∀ q:ℝ × ℝ,|q.1 - q₀.1|< r->|q.2 - q₀.2|< r->
   zf v.1 (v.1.1,b+1) q - zf v.1 (v.1.1,b+1) q₀ =
    if q.2< q₀.2 then (if b+1=q₀.2/\v.1.1< q₀.1 then 1 else 0) -
     (if v.1.2=q₀.2/\v.1.1< q₀.1 then 1 else 0) else 0 :=
   fun v=>zac v.1 (v.1.1,b+1) q₀ (hno_top v.1 v.2)
  choose r3 hr3 hjump3 using h3;let radii:Finset ℝ:=insert 1 ((Finset.univ.image r1)∪(Finset.univ.image r2)∪(Finset.univ.image r3));have hradii_ne:radii.Nonempty:=⟨1,Finset.mem_insert_self 1 _⟩;let r:=radii.min' hradii_ne
  have hr_pos:0< r:=by
   refine (Finset.lt_min'_iff radii hradii_ne).mpr fun x hx=>?_
   simp only[radii,Finset.mem_insert,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at hx
   rcases hx with rfl | ((⟨m,rfl⟩ | ⟨v,rfl⟩) | ⟨v,rfl⟩)
   . exact one_pos
   . exact hr1 m
   . exact hr2 v
   . exact hr3 v
  refine ⟨r,hr_pos,fun q hq1 hq2=>?_⟩
  have hr_le1:∀ m:Fin M,r≤ r1 m:=fun m=>Finset.min'_le _ _ (by simp[radii])
  have hr_le2:∀ v:{v // v∈V_bot},r≤ r2 v:=fun v=>Finset.min'_le _ _ (by simp[radii])
  have hr_le3:∀ v:{v // v∈V_top},r≤ r3 v:=fun v=>Finset.min'_le _ _ (by simp[radii])
  suffices hdiff:W q - W q₀=0 from sub_eq_zero.mp hdiff
  have hsplit:W q - W q₀ =
   (∑ m:Fin M,w m*((zf (A m) (B m) q - zf (A m) (B m) q₀:ℤ):ZMod p)) +
   (∑ v∈V_bot.attach,netOut v.1*((zf (v.1.1,a - 1) v.1 q - zf (v.1.1,a - 1) v.1 q₀:ℤ):ZMod p)) +
   (∑ v∈V_top.attach,(-netOut v.1)*((zf v.1 (v.1.1,b+1) q - zf v.1 (v.1.1,b+1) q₀:ℤ):ZMod p)):=by
   dsimp only[W];simp only[Int.cast_sub,mul_sub,sum_sub_distrib]
   rw[sum_attach V_bot (fun x=>netOut x*(zf (x.1,a - 1) x q:ZMod p)),
    sum_attach V_bot (fun x=>netOut x*(zf (x.1,a - 1) x q₀:ZMod p)),
    sum_attach V_top (fun x=>(-netOut x)*(zf x (x.1,b+1) q:ZMod p)),
    sum_attach V_top (fun x=>(-netOut x)*(zf x (x.1,b+1) q₀:ZMod p))]
   ring
  rw[hsplit]
  by_cases hlt:q.2< q₀.2
  ·
   have hs1:(∑ m:Fin M,w m*((zf (A m) (B m) q - zf (A m) (B m) q₀:ℤ):ZMod p)) =
    -∑ v∈allVerts.filter (fun v=>v.2=q₀.2/\v.1< q₀.1),netOut v:=by
    have hrew:∀ m:Fin M,w m*((zf (A m) (B m) q - zf (A m) (B m) q₀:ℤ):ZMod p) =
     (if (B m).2=q₀.2/\(B m).1< q₀.1 then w m else 0) -
     (if (A m).2=q₀.2/\(A m).1< q₀.1 then w m else 0):=fun m=>by
     rw[hjump1 m q (lt_of_lt_of_le hq1 (hr_le1 m)) (lt_of_lt_of_le hq2 (hr_le1 m)),if_pos hlt]
     push_cast;split_ifs <;> ring
    simp_rw[hrew,sum_sub_distrib]
    have hgroup:∀ f:Fin M->ℝ × ℝ,(∀ m,f m∈allVerts)->
     (∑ m:Fin M,if (f m).2=q₀.2/\(f m).1< q₀.1 then w m else 0) =
     ∑ v∈allVerts.filter (fun v=>v.2=q₀.2/\v.1< q₀.1),∑ m:Fin M,if f m=v then w m else 0:=by
     intro f hf;rw[sum_comm]
     refine sum_congr rfl fun m _ => ?_
     by_cases hfm:(f m).2=q₀.2/\(f m).1< q₀.1
     . rw[if_pos hfm,sum_eq_single (f m)]
       . simp
       . intro v _ hne;rw[if_neg hne.symm]
       . intro hnot;exact (hnot (mem_filter.mpr ⟨hf m,hfm⟩)).elim
     . rw[if_neg hfm]
       refine (sum_eq_zero fun v hv=>?_).symm
       rw[if_neg];rintro rfl;exact hfm (mem_filter.mp hv).2
    rw[hgroup B (fun m=>Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m,Finset.mem_univ m,rfl⟩)),hgroup A (fun m=>Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m,Finset.mem_univ m,rfl⟩))]
    simp only[netOut,sum_sub_distrib];ring
   have hs2:(∑ v∈V_bot.attach,netOut v.1 *
    ((zf (v.1.1,a - 1) v.1 q - zf (v.1.1,a - 1) v.1 q₀:ℤ):ZMod p)) =
    ∑ v∈V_bot.filter (fun v=>v.2=q₀.2/\v.1< q₀.1),netOut v:=by
    rw[sum_filter,← sum_attach V_bot]
    refine sum_congr rfl fun v _ => ?_
    rw[hjump2 v q (lt_of_lt_of_le hq1 (hr_le2 v)) (lt_of_lt_of_le hq2 (hr_le2 v)),if_pos hlt];simp only[hq0_lo.ne,false_and,↓reduceIte,sub_zero]
    push_cast;split_ifs <;> ring
   have hs3:(∑ v∈V_top.attach,(-netOut v.1) *
    ((zf v.1 (v.1.1,b+1) q - zf v.1 (v.1.1,b+1) q₀:ℤ):ZMod p)) =
    ∑ v∈V_top.filter (fun v=>v.2=q₀.2/\v.1< q₀.1),netOut v:=by
    rw[sum_filter,← sum_attach V_top]
    refine sum_congr rfl fun v _ => ?_
    rw[hjump3 v q (lt_of_lt_of_le hq1 (hr_le3 v)) (lt_of_lt_of_le hq2 (hr_le3 v)),if_pos hlt];simp only[hq0_hi.ne',false_and,↓reduceIte,zero_sub]
    push_cast;split_ifs <;> ring
   rw[hs1,hs2,hs3]
   by_cases hqa:q₀.2=a
   . have hbot_eq:V_bot.filter (fun v=>v.2=q₀.2/\v.1< q₀.1) =
      allVerts.filter (fun v=>v.2=q₀.2/\v.1< q₀.1):=by
      ext v;simp only[V_bot,mem_filter]
      exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.1.trans hqa⟩,h.2⟩⟩
     have htop_emp:V_top.filter (fun v=>v.2=q₀.2/\v.1< q₀.1)=∅:=by
      ext v;simp only[V_top,mem_filter,Finset.notMem_empty,iff_false];intro h;linarith
     rw[hbot_eq,htop_emp,Finset.sum_empty,add_zero,neg_add_cancel]
   . by_cases hqb:q₀.2=b
     . have htop_eq:V_top.filter (fun v=>v.2=q₀.2/\v.1< q₀.1) =
        allVerts.filter (fun v=>v.2=q₀.2/\v.1< q₀.1):=by
        ext v;simp only[V_top,mem_filter]
        exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.1.trans hqb⟩,h.2⟩⟩
       have hbot_emp:V_bot.filter (fun v=>v.2=q₀.2/\v.1< q₀.1)=∅:=by
        ext v;simp only[V_bot,mem_filter,Finset.notMem_empty,iff_false];intro h;linarith
       rw[htop_eq,hbot_emp,Finset.sum_empty,add_zero,neg_add_cancel]
     . have hbot_emp:V_bot.filter (fun v=>v.2=q₀.2/\v.1< q₀.1)=∅:=by
        ext v;simp only[V_bot,mem_filter,Finset.notMem_empty,iff_false];intro h;exact hqa (h.2.1.symm.trans h.1.2)
       have htop_emp:V_top.filter (fun v=>v.2=q₀.2/\v.1< q₀.1)=∅:=by
        ext v;simp only[V_top,mem_filter,Finset.notMem_empty,iff_false];intro h;exact hqb (h.2.1.symm.trans h.1.2)
       rw[hbot_emp,htop_emp,Finset.sum_empty,add_zero,add_zero]
       suffices hall0:∑ v∈allVerts.filter (fun v=>v.2=q₀.2/\v.1< q₀.1),netOut v=0 by
        rw[hall0,neg_zero]
       refine sum_eq_zero fun v hv=>?_
       have hv2:v.2=q₀.2:=(mem_filter.mp hv).2.1
       have hvin:a≤ v.2/\v.2≤ b:=by
        have hvm:v∈allVerts:=(mem_filter.mp hv).1
        rcases Finset.mem_union.mp hvm with hA | hB
        . obtain ⟨m,_,rfl⟩:=Finset.mem_image.mp hA;exact ⟨(hbounds m).2.2.2.2.1,(hbounds m).2.2.2.2.2.1⟩
        . obtain ⟨m,_,rfl⟩:=Finset.mem_image.mp hB;exact ⟨(hbounds m).2.2.2.2.2.2.1,(hbounds m).2.2.2.2.2.2.2⟩
       exact hcycle v (lt_of_le_of_ne hvin.1 (fun h=>hqa (hv2.symm.trans h.symm)))
        (lt_of_le_of_ne hvin.2 (fun h=>hqb (hv2.symm.trans h)))
  ·
   have hs1:(∑ m:Fin M,w m*((zf (A m) (B m) q - zf (A m) (B m) q₀:ℤ):ZMod p))=0 :=
    sum_eq_zero fun m _ => by
     rw[hjump1 m q (lt_of_lt_of_le hq1 (hr_le1 m)) (lt_of_lt_of_le hq2 (hr_le1 m)),if_neg hlt];simp
   have hs2:(∑ v∈V_bot.attach,netOut v.1 *
    ((zf (v.1.1,a - 1) v.1 q - zf (v.1.1,a - 1) v.1 q₀:ℤ):ZMod p))=0 :=
    sum_eq_zero fun v _ => by
     rw[hjump2 v q (lt_of_lt_of_le hq1 (hr_le2 v)) (lt_of_lt_of_le hq2 (hr_le2 v)),if_neg hlt];simp
   have hs3:(∑ v∈V_top.attach,(-netOut v.1) *
    ((zf v.1 (v.1.1,b+1) q - zf v.1 (v.1.1,b+1) q₀:ℤ):ZMod p))=0 :=
    sum_eq_zero fun v _ => by
     rw[hjump3 v q (lt_of_lt_of_le hq1 (hr_le3 v)) (lt_of_lt_of_le hq2 (hr_le3 v)),if_neg hlt];simp
   rw[hs1,hs2,hs3];ring
 have hW_left:∀ t:ℝ,W (-1,t)=0:=by
  intro t
  have hzero_seg:∀ P Q:ℝ × ℝ,-1< P.1->-1< Q.1->zf P Q (-1,t)=0:=by
   intro P Q hP hQ;simp only[zf]
   split_ifs with h1 h2 h3 h4
   . exfalso
     have hs0:0≤ (t - P.2)/(Q.2 - P.2):=div_nonneg (by linarith [h2.1]) (by linarith)
     have hs1:(t - P.2)/(Q.2 - P.2)≤ 1:=(div_le_one (by linarith)).mpr (by linarith [h2.2.1])
     have hconv:-1< P.1+(t - P.2)/(Q.2 - P.2)*(Q.1 - P.1):=by nlinarith
     linarith [h2.2.2]
   . rfl
   . exfalso
     have hs0:0≤ (t - Q.2)/(P.2 - Q.2):=div_nonneg (by linarith [h4.1]) (by linarith)
     have hs1:(t - Q.2)/(P.2 - Q.2)≤ 1:=(div_le_one (by linarith)).mpr (by linarith [h4.2.1])
     have hconv:-1< Q.1+(t - Q.2)/(P.2 - Q.2)*(P.1 - Q.1):=by nlinarith
     linarith [h4.2.2]
   . rfl
   . rfl
  dsimp only[W]
  have hs1:∑ m:Fin M,w m*(zf (A m) (B m) (-1,t):ZMod p)=0 :=sum_eq_zero fun m _ => by rw[hzero_seg _ _ (hbounds m).1 (hbounds m).2.2.1];simp
  have hs2:∑ v∈V_bot,netOut v*(zf (v.1,a - 1) v (-1,t):ZMod p)=0 :=
   sum_eq_zero fun v hv=>by
    have hv1:=(hall_in_seg v (mem_filter.mp hv).1).1.1;rw[hzero_seg (v.1,a - 1) v hv1 hv1];simp
  have hs3:∑ v∈V_top,(-netOut v)*(zf v (v.1,b+1) (-1,t):ZMod p)=0 :=
   sum_eq_zero fun v hv=>by
    have hv1:=(hall_in_seg v (mem_filter.mp hv).1).1.1;rw[hzero_seg v (v.1,b+1) hv1 hv1];simp
  rw[hs1,hs2,hs3];ring
 have hW_right_bot:W (1,a - 1/2)≠ 0:=by
  have hval:W (1,a - 1/2) =
   (∑ m:Fin M,if (A m).2=a then w m else 0) -
   (∑ m:Fin M,if (B m).2=a then w m else 0):=by
   dsimp only[W]
   have hs1:∑ m:Fin M,w m*(zf (A m) (B m) (1,a - 1/2):ZMod p)=0 :=
    sum_eq_zero fun m _ => by
     have h1:zf (A m) (B m) (1,a - 1/2)=0:=by
      simp only[zf];split_ifs with ha hb hc hd
      . linarith [(hbounds m).2.2.2.2.1,hb.1]
      . rfl
      . linarith [(hbounds m).2.2.2.2.2.2.1,hd.1]
      . rfl
      . rfl
     rw[h1];simp
   have hs3:∑ v∈V_top,(-netOut v)*(zf v (v.1,b+1) (1,a - 1/2):ZMod p)=0 :=
    sum_eq_zero fun v hv=>by
     have hv2:v.2=b:=(mem_filter.mp hv).2
     have h1:zf v (v.1,b+1) (1,a - 1/2)=0:=by
      simp only[zf,hv2,show b< b+1 by linarith,↓reduceIte]
      rw[if_neg];intro h;linarith [h.1]
     rw[h1];simp
   have hs2:∑ v∈V_bot,netOut v*(zf (v.1,a - 1) v (1,a - 1/2):ZMod p) =
    ∑ v∈V_bot,netOut v :=
    sum_congr rfl fun v hv=>by
     have hv2:v.2=a:=(mem_filter.mp hv).2;have hv1:v.1< 1:=(hall_in_seg v (mem_filter.mp hv).1).1.2
     have h1:zf (v.1,a - 1) v (1,a - 1/2)=1:=by
      simp only[zf,hv2,show a - 1< a by linarith,↓reduceIte]
      rw[if_pos];refine ⟨by linarith,by linarith,by simp[hv1]⟩
     rw[h1];simp
   rw[hs1,hs2,hs3,zero_add,add_zero]
   have hgroup:∀ f:Fin M->ℝ × ℝ,(∀ m,f m∈allVerts)->
    (∑ v∈V_bot,∑ m:Fin M,if f m=v then w m else 0) =
    ∑ m:Fin M,if (f m).2=a then w m else 0:=by
    intro f hf;rw[sum_comm]
    refine sum_congr rfl fun m _ => ?_
    by_cases hfm:(f m).2=a
    . rw[if_pos hfm,sum_eq_single (f m)]
      . simp
      . intro v _ hne;rw[if_neg hne.symm]
      . intro hnot;exact (hnot (mem_filter.mpr ⟨hf m,hfm⟩)).elim
    . rw[if_neg hfm]
      refine sum_eq_zero fun v hv=>?_
      rw[if_neg];rintro rfl;exact hfm (mem_filter.mp hv).2
   simp only[netOut,sum_sub_distrib]
   rw[hgroup A (fun m=>Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m,Finset.mem_univ m,rfl⟩)),hgroup B (fun m=>Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m,Finset.mem_univ m,rfl⟩))]
  rw[hval];exact hbot_nz
 have hW_right:∀ t∈Set.Icc (a - 1/2) b,W (1,t)=W (1,a - 1/2):=by
  intro t ht
  have hconst:W (1,a - 1/2)=W (1,t):=by
   refine zal ht.1 (fun s=>W (1,s)) fun s hs=>?_
   have hno_x1:∀ P Q:ℝ × ℝ,P.1< 1->Q.1< 1->(1,s) ∉ segment ℝ P Q:=by
    intro P Q hP hQ ⟨u,v,hu,hv,huv,heq⟩;have h1:=congrArg Prod.fst heq;simp only[Prod.fst_add,Prod.smul_fst,smul_eq_mul] at h1
    rcases eq_or_lt_of_le hu with rfl | hu' <;> nlinarith
   obtain ⟨r,hr,hW⟩:=hW_loc (1,s) (by linarith [hs.1]) (by linarith [hs.2,ht.2])
    (fun m=>hno_x1 _ _ (hbounds m).2.1 (hbounds m).2.2.2.1)
    (fun v hv=>hno_x1 _ _ (hall_in_seg v (mem_filter.mp hv).1).1.2 (hall_in_seg v (mem_filter.mp hv).1).1.2)
    (fun v hv=>hno_x1 _ _ (hall_in_seg v (mem_filter.mp hv).1).1.2 (hall_in_seg v (mem_filter.mp hv).1).1.2)
   exact ⟨r,hr,fun s' _ hs'=>hW (1,s') (by simp[hr]) hs'⟩
  exact hconst.symm
 have hW_γ:W (γ 0)=W (γ 1):=by
  refine zal (by norm_num:(0:ℝ)≤ 1) (fun s=>W (γ s)) fun s hs=>?_
  have hγs_in:=hγ_in s hs
  have hno_bot:∀ v∈V_bot,γ s ∉ segment ℝ (v.1,a - 1) v:=by
   intro v hv ⟨u,w',hu,hw',huw,heq⟩;have h2:=congrArg Prod.snd heq;have hv2:v.2=a:=(mem_filter.mp hv).2;simp only[Prod.snd_add,Prod.smul_snd,smul_eq_mul] at h2;rw[hv2] at h2
   have h3:(γ s).2=a - u:=by linear_combination -h2+a*huw
   have hu0:u=0:=by linarith [hγs_in.1]
   have hw1:w'=1:=by linarith
   have hγv:γ s=v:=by rw[← heq,hu0,hw1];simp
   obtain ⟨m,hm⟩:=(hall_in_seg v (mem_filter.mp hv).1).2;exact hno s hs m (hγv ▸ hm)
  have hno_top:∀ v∈V_top,γ s ∉ segment ℝ v (v.1,b+1):=by
   intro v hv ⟨u,w',hu,hw',huw,heq⟩;have h2:=congrArg Prod.snd heq;have hv2:v.2=b:=(mem_filter.mp hv).2;simp only[Prod.snd_add,Prod.smul_snd,smul_eq_mul] at h2;rw[hv2] at h2
   have h3:(γ s).2=b+w':=by linear_combination -h2+b*huw
   have hw0:w'=0:=by linarith [hγs_in.2]
   have hu1:u=1:=by linarith
   have hγv:γ s=v:=by rw[← heq,hu1,hw0];simp
   obtain ⟨m,hm⟩:=(hall_in_seg v (mem_filter.mp hv).1).2;exact hno s hs m (hγv ▸ hm)
  obtain ⟨r,hr,hW⟩:=hW_loc (γ s) (by linarith [hγs_in.1]) (by linarith [hγs_in.2])
   (fun m=>hno s hs m) hno_bot hno_top
  have hcont_at:ContinuousWithinAt γ (Set.Icc 0 1) s:=hγ_cont s hs;obtain ⟨δ,hδ,hclose⟩:=Metric.continuousWithinAt_iff.mp hcont_at r hr
  refine ⟨δ,hδ,fun t ht hdist=>?_⟩
  have hdt:dist (γ t) (γ s)< r:=hclose ht (by simpa[Real.dist_eq] using hdist)
  have h1:|(γ t).1 - (γ s).1|< r:=by
   calc |(γ t).1 - (γ s).1|=dist (γ t).1 (γ s).1:=(Real.dist_eq _ _).symm
     _ ≤ max (dist (γ t).1 (γ s).1) (dist (γ t).2 (γ s).2):=le_max_left _ _
     _ = dist (γ t) (γ s):=Prod.dist_eq.symm
     _ < r:=hdt
  have h2:|(γ t).2 - (γ s).2|< r:=by
   calc |(γ t).2 - (γ s).2|=dist (γ t).2 (γ s).2:=(Real.dist_eq _ _).symm
     _ ≤ max (dist (γ t).1 (γ s).1) (dist (γ t).2 (γ s).2):=le_max_right _ _
     _ = dist (γ t) (γ s):=Prod.dist_eq.symm
     _ < r:=hdt
  exact hW (γ t) h1 h2
 have h0_eq:W (γ 0)=0:=by
  have:γ 0=(-1,(γ 0).2):=Prod.ext hγ0 rfl
  rw[this,hW_left]
 have h1_eq:W (γ 1)=W (1,a - 1/2):=by
  have:γ 1=(1,(γ 1).2):=Prod.ext hγ1 rfl
  have h1_in:=hγ_in 1 ⟨by norm_num,le_rfl⟩
  rw[this]
  exact hW_right (γ 1).2 ⟨by linarith [h1_in.1],h1_in.2⟩
 exact hW_right_bot (by rw[← h1_eq,← hW_γ,h0_eq])
end P5
namespace P6
open MeasureTheory Set Metric Filter Topology Finset Function
open scoped Matrix Pointwise
open OMA.S_opg_textbf_convex_fair_partitions_of_convex_polygons
open P1 P2 P3 P4 P5
lemma zb0 (C:Set Plane) (x₀:Plane) {c:ℝ} (hc:0< c) :
 volume ((fun z=>x₀+c•(z - x₀)) '' C)=ENNReal.ofReal (c ^ 2)*volume C:=by
 have heq:(fun z:Plane=>x₀+c•(z - x₀)) '' C =
  (x₀ - c•x₀) +ᵥ (c•C):=by
  ext y;simp only[Set.mem_image,Set.mem_vadd_set,Set.mem_smul_set]
  constructor
  . rintro ⟨z,hz,rfl⟩
    exact ⟨c•z,⟨z,hz,rfl⟩,by rw[vadd_eq_add,smul_sub];abel⟩
  . rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨z,hz,by rw[vadd_eq_add,smul_sub];abel⟩
 rw[heq,measure_vadd,Measure.addHaar_smul]
 have hfin:Module.finrank ℝ Plane=2:=by simp[Plane]
 rw[hfin,abs_of_pos (sq_pos_of_pos hc)]
lemma wf {K:Set Plane} {A:ℝ} (hK:IsCompact K) (hA:0< A) :
 let _ := ConvBody.metricSpace hK hA
 Continuous (fun C:ConvBody K A=>(volume C.set).toReal):=by
 let _ := ConvBody.metricSpace hK hA;rw[Metric.continuous_iff];intro C ε hε;obtain ⟨x₀,r,hr,hball⟩:=qs (C.interior_nonempty hA);have hV_lt:volume C.set< ⊤:=C.isCompact.measure_lt_top;let V:=(volume C.set).toReal;have hV_nn:0≤ V:=ENNReal.toReal_nonneg;let M:ℝ:=max V 1;have hM_pos:0< M:=lt_of_lt_of_le one_pos (le_max_right V 1);have hV_le_M:V≤ M:=le_max_left V 1;let δ:ℝ:=min (r/2) (ε*r/(24*M))
 have hδ:0< δ:=lt_min (by positivity) (by positivity)
 refine ⟨δ,hδ,fun C' hC'=>?_⟩
 have hdist:hausdorffDist C'.set C.set< δ:=hC'
 have hC'_to_C:∀ y∈C'.set,∃ x∈C.set,dist y x≤ δ :=
  ConvBody.exists_mem_dist_le_of_hausdorffDist_le C.isCompact (C.nonempty hA)
   (ConvBody.hausdorffEDist_ne_top hK hA C' C) hdist.le
 have hC_to_C'_lt:∀ x∈C.set,∃ y∈C'.set,dist x y< δ:=by
  intro x hx
  obtain ⟨y,hy,hxy⟩:=ConvBody.exists_mem_dist_le_of_hausdorffDist_le C'.isCompact (C'.nonempty hA)
   (ConvBody.hausdorffEDist_ne_top hK hA C C') le_rfl x hx
  exact ⟨y,hy,lt_of_le_of_lt hxy (by rwa[hausdorffDist_comm])⟩
 have hC_to_C':∀ x∈C.set,∃ y∈C'.set,dist x y≤ δ:=fun x hx =>
  let ⟨y,hy,hlt⟩:=hC_to_C'_lt x hx;⟨y,hy,hlt.le⟩
 have hsub_up:=qz C.convex hball hr hδ hC'_to_C
 have hvol_up:volume C'.set≤ ENNReal.ofReal ((1+δ/r) ^ 2)*volume C.set:=by
  calc volume C'.set≤ volume ((fun z=>x₀+(1+δ/r)•(z - x₀)) '' C.set) :=
        measure_mono hsub_up
    _ = ENNReal.ofReal ((1+δ/r) ^ 2)*volume C.set :=
        zb0 C.set x₀ (by positivity)
 have hδ_le_half:δ≤ r/2:=min_le_left _ _
 have hδ_lt_r:δ< r:=by linarith
 have hball':closedBall x₀ (r - δ)⊆C'.set :=wg C'.convex C'.isCompact.isClosed hball hδ hδ_lt_r hC_to_C'_lt
 have hsub_lo:=qz C'.convex hball' (by linarith) hδ hC_to_C'
 have hvol_lo:volume C.set≤ ENNReal.ofReal ((1+δ/(r - δ)) ^ 2)*volume C'.set:=by
  calc volume C.set≤ volume ((fun z=>x₀+(1+δ/(r - δ))•(z - x₀)) '' C'.set) :=
        measure_mono hsub_lo
    _ = ENNReal.ofReal ((1+δ/(r - δ)) ^ 2)*volume C'.set :=
        zb0 C'.set x₀ (by positivity)
 have hV'_lt:volume C'.set< ⊤:=C'.isCompact.measure_lt_top;let V':=(volume C'.set).toReal
 have hup_real:V'≤ (1+δ/r) ^ 2*V:=by
  have h1:=ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV_lt.ne) hvol_up
  rwa[ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at h1
 have hlo_real:V≤ (1+δ/(r - δ)) ^ 2*V':=by
  have h1:=ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV'_lt.ne) hvol_lo
  rwa[ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at h1
 have hδ_eps:δ≤ ε*r/(24*M):=min_le_right _ _;have hδr_pos:0< δ/r:=div_pos hδ hr
 have hδr_le:δ/r≤ 1/2:=(div_le_iff₀ hr).mpr (by linarith)
 have hδr_eps:δ/r*M≤ ε/24:=by
  have h1:δ*M≤ ε*r/24:=by
   have:=(le_div_iff₀ (by positivity:(0:ℝ)< 24*M)).mp hδ_eps
   linarith
  rw[div_mul_eq_mul_div,div_le_iff₀ hr];linarith
 have hdiff_up:V' - V< ε:=by
  have h1:(1+δ/r) ^ 2 - 1=(2+δ/r)*(δ/r):=by ring
  have h2:(2+δ/r)*(δ/r)≤ 3*(δ/r):=by nlinarith
  have h3:V' - V≤ 3*(δ/r)*M:=by nlinarith
  linarith
 have hdiff_lo:V - V'< ε:=by
  have h1:δ/(r - δ)≤ 2*(δ/r):=by
   rw[div_le_iff₀ (by linarith:0< r - δ)]
   have hmul:2*(δ/r)*(r - δ)=2*δ*(r - δ)/r:=by ring
   rw[hmul,le_div_iff₀ hr];nlinarith
  have h2:(1+δ/(r - δ)) ^ 2≤ 1+6*(δ/r):=by
   have hpos:0≤ δ/(r - δ):=by positivity
   have hle1:δ/(r - δ)≤ 1:=by nlinarith
   nlinarith
  have hV'_nn:0≤ V':=ENNReal.toReal_nonneg
  have hsq:(1+δ/r) ^ 2≤ 3:=by nlinarith
  have hV'_le:V'≤ 3*M:=by nlinarith
  have h3:V - V'≤ 6*(δ/r)*V':=by nlinarith
  have h4:6*(δ/r)*V'≤ 18*(δ/r)*M:=by nlinarith
  linarith
 rw[Real.dist_eq,abs_lt]
 exact ⟨by linarith,by linarith⟩
noncomputable def q6 {p:ℕ} [NeZero p] {K:Set Plane} {A:ℝ} (hA:0< A)
 (C:ConvBody K A) (x:Fin p->Plane) (hx:Function.Injective x):Fin p->ℝ :=
 Classical.choose (zab C.isCompact
  ((ENNReal.ofReal_pos.mpr hA).trans_le C.vol_ge) hx)
lemma z7 {p:ℕ} [NeZero p] {K:Set Plane} {A:ℝ} (hA:0< A)
 (C:ConvBody K A) (x:Fin p->Plane) (hx:Function.Injective x) :
 (∑ i:Fin p,q6 hA C x hx i=0) ∧
 (∀ i:Fin p,volume (zb C.set x (q6 hA C x hx) i)=volume C.set/p) :=
 Classical.choose_spec (zab C.isCompact
  ((ENNReal.ofReal_pos.mpr hA).trans_le C.vol_ge) hx)
noncomputable def z5 {p:ℕ} [NeZero p] {K:Set Plane} {A:ℝ} (hA:0< A)
 (C:ConvBody K A) (x:Fin p->Plane) (hx:Function.Injective x) :
 Fin p->ConvBody K (A/p):=fun i =>
 { set:=zb C.set x (q6 hA C x hx) i
   subset:=(ql C.set x _ i).trans C.subset
   isCompact:=zau C.isCompact x _ i
   convex:=qy C.convex x _ i
   vol_ge:=by
    rw[(z7 hA C x hx).2 i];have hp:(0:ℝ)< p:=Nat.cast_pos.mpr (NeZero.pos p);rw[ENNReal.ofReal_div_of_pos hp,ENNReal.ofReal_natCast]
    exact ENNReal.div_le_div_right C.vol_ge (p:ENNReal) }
lemma zca {p:ℕ} [NeZero p] {K:Set Plane} {A:ℝ} (hA:0< A)
 (C:ConvBody K A) (x:Fin p->Plane) (hx:Function.Injective x) (g:Equiv.Perm (Fin p))
 (j:Fin p) :
 z5 hA C (fun i=>x (g.symm i)) (hx.comp g.symm.injective) j =z5 hA C x hx (g.symm j):=by
 let w:=q6 hA C x hx
 let w':Fin p->ℝ:=fun i=>w (g.symm i)
 have hcell:∀ i:Fin p,
  zb C.set (fun r=>x (g.symm r)) w' i=zb C.set x w (g.symm i):=by
  intro i;ext z;simp only[zb,Set.mem_ofPred_eq,w']
  exact ⟨fun ⟨hz,h⟩=>⟨hz,fun r=>by simpa using h (g r)⟩,fun ⟨hz,h⟩=>⟨hz,fun r=>h (g.symm r)⟩⟩
 have hw'_sum:∑ i:Fin p,w' i=0:=by
  simpa[w'] using Equiv.sum_comp g.symm w |>.trans (z7 hA C x hx).1
 have hw'_vol:∀ i:Fin p,
  volume (zb C.set (fun r=>x (g.symm r)) w' i)=volume C.set/p:=fun i=>by
  rw[hcell i];exact (z7 hA C x hx).2 (g.symm i)
 have hw_eq:q6 hA C (fun r=>x (g.symm r)) (hx.comp g.symm.injective)=w' :=
  w8 C.isCompact C.convex ((ENNReal.ofReal_pos.mpr hA).trans_le C.vol_ge)
   (hx.comp g.symm.injective) (z7 hA C _ _).1 hw'_sum
   (z7 hA C _ _).2 hw'_vol qo
 apply ConvBody.ext
 change zb C.set (fun r=>x (g.symm r))
  (q6 hA C (fun r=>x (g.symm r)) (hx.comp g.symm.injective)) j =
  zb C.set x w (g.symm j)
 rw[hw_eq,hcell j]
lemma ws {p:ℕ} [NeZero p] {K:Set Plane} {A:ℝ}
 (hK:IsCompact K) (hA:0< A) :
 let _ := ConvBody.metricSpace hK hA;let _ := ConvBody.metricSpace hK (div_pos hA (Nat.cast_pos.mpr (NeZero.pos p)))
 Continuous (fun q:ConvBody K A × {x:Fin p->Plane // Function.Injective x} =>
  z5 hA q.1 q.2.1 q.2.2):=by
 let _ := ConvBody.metricSpace hK hA;have hAp:0< A/p:=div_pos hA (Nat.cast_pos.mpr (NeZero.pos p));let _ := ConvBody.metricSpace hK hAp;let _ : CompactSpace (ConvBody K (A/p)):=ConvBody.compactSpace hK hAp;rw[continuous_iff_seqContinuous];intro q_seq q hq_lim
 let Q_seq:ℕ->Fin p->ConvBody K (A/p):=fun n =>
  z5 hA (q_seq n).1 (q_seq n).2.1 (q_seq n).2.2
 let Q₀:Fin p->ConvBody K (A/p):=z5 hA q.1 q.2.1 q.2.2
 by_contra hnot
 rw[Metric.tendsto_atTop] at hnot
 push Not at hnot
 obtain ⟨ε,hε,hbad⟩:=hnot
 have hex_sub:∃ φ:ℕ->ℕ,StrictMono φ/\∀ k,ε≤ dist (Q_seq (φ k)) Q₀:=by
  have hstep:∀ N:ℕ,∃ n≥ N,ε≤ dist (Q_seq n) Q₀:=hbad;choose f hf_ge hf_dist using hstep
  let φ:ℕ->ℕ:=Nat.rec (f 0) (fun _ prev=>f (prev+1))
  refine ⟨φ,strictMono_nat_of_lt_succ fun k=>?_,fun k=>?_⟩
  . exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hf_ge (φ k+1))
  . cases k with
    | zero=>exact hf_dist 0
    | succ k=>exact hf_dist (φ k+1)
 obtain ⟨φ,hφ_mono,hφ_dist⟩:=hex_sub
 have hC_lim:Tendsto (fun k=>(q_seq (φ k)).1) atTop (nhds q.1) :=(continuous_fst.continuousAt.tendsto.comp hq_lim).comp hφ_mono.tendsto_atTop
 have hx_lim:Tendsto (fun k=>(q_seq (φ k)).2.1) atTop (nhds q.2.1) :=
  (continuous_subtype_val.continuousAt.tendsto.comp
   (continuous_snd.continuousAt.tendsto.comp hq_lim)).comp hφ_mono.tendsto_atTop
 obtain ⟨R₀,hR₀⟩:=hK.isBounded.subset_closedBall (0:Plane);let R:ℝ:=max R₀ 0;have hKR:K⊆closedBall (0:Plane) R:=hR₀.trans (closedBall_subset_closedBall (le_max_left _ _));obtain ⟨N₀,hN₀⟩:=(Metric.tendsto_atTop.mp hx_lim) 1 one_pos;let Rx:ℝ:=max (‖q.2.1‖+1) (∑ k∈Finset.range (N₀+1),‖(q_seq (φ k)).2.1‖)
 have hRx_nn:0≤ Rx:=le_trans (by positivity) (le_max_left _ _)
 have hx_bdd:∀ (k:ℕ) (i:Fin p),‖(q_seq (φ k)).2.1 i‖≤ Rx:=by
  intro k i;have hi:‖(q_seq (φ k)).2.1 i‖≤ ‖(q_seq (φ k)).2.1‖:=norm_le_pi_norm _ i
  by_cases hk:k< N₀+1
  . exact hi.trans ((single_le_sum (f:=fun m=>‖(q_seq (φ m)).2.1‖)
     (fun m _ => norm_nonneg _) (Finset.mem_range.mpr hk)).trans (le_max_right _ _))
  . have h1:dist ((q_seq (φ k)).2.1) q.2.1< 1:=hN₀ k (by omega)
    have h2:‖(q_seq (φ k)).2.1‖≤ ‖q.2.1‖+1:=by
     have:=norm_sub_norm_le ((q_seq (φ k)).2.1) q.2.1
     rw[← dist_eq_norm] at this;linarith
    exact hi.trans (h2.trans (le_max_left _ _))
 let M:ℝ:=(R+Rx) ^ 2
 let w_seq:ℕ->Fin p->ℝ:=fun k =>
  q6 hA (q_seq (φ k)).1 (q_seq (φ k)).2.1 (q_seq (φ k)).2.2
 have hw_bdd:∀ k:ℕ,w_seq k∈Set.pi Set.univ (fun _ : Fin p=>Set.Icc (-M) M):=fun k i _ => by
  have hvol_pos:0< volume (q_seq (φ k)).1.set :=(ENNReal.ofReal_pos.mpr hA).trans_le (q_seq (φ k)).1.vol_ge;have hspec:=z7 hA (q_seq (φ k)).1 (q_seq (φ k)).2.1 (q_seq (φ k)).2.2
  have hbd:=zbx hvol_pos hspec.1 hspec.2
   ((q_seq (φ k)).1.subset.trans hKR) (hx_bdd k) (le_max_right R₀ 0) hRx_nn i
  exact abs_le.mp hbd
 have hcomp_prod:IsCompact ((Set.univ:Set (Fin p->ConvBody K (A/p))) ×ˢ
  Set.pi Set.univ (fun _ : Fin p=>Set.Icc (-M) M)) :=
  isCompact_univ.prod (isCompact_univ_pi fun _ => isCompact_Icc)
 obtain ⟨⟨D,w_lim⟩,_,ψ,hψ_mono,hψ_lim⟩:=hcomp_prod.tendsto_subseq
  (x:=fun k=>(Q_seq (φ k),w_seq k)) (fun k=>⟨Set.mem_univ _,hw_bdd k⟩)
 have hD_lim:Tendsto (fun m=>Q_seq (φ (ψ m))) atTop (nhds D) :=continuous_fst.continuousAt.tendsto.comp hψ_lim
 have hw_lim:Tendsto (fun m=>w_seq (ψ m)) atTop (nhds w_lim) :=continuous_snd.continuousAt.tendsto.comp hψ_lim
 have hC_sub:Tendsto (fun m=>(q_seq (φ (ψ m))).1) atTop (nhds q.1) :=hC_lim.comp hψ_mono.tendsto_atTop
 have hx_sub:Tendsto (fun m=>(q_seq (φ (ψ m))).2.1) atTop (nhds q.2.1) :=hx_lim.comp hψ_mono.tendsto_atTop
 have hD_sub:∀ i:Fin p,(D i).set⊆zb q.1.set q.2.1 w_lim i:=by
  intro i z hz
  have hDi_lim:Tendsto (fun m=>Q_seq (φ (ψ m)) i) atTop (nhds (D i)) :=(continuous_apply i).continuousAt.tendsto.comp hD_lim
  have hz_seq:∀ m:ℕ,∃ z_m∈(Q_seq (φ (ψ m)) i).set,
   dist z z_m≤ hausdorffDist (D i).set (Q_seq (φ (ψ m)) i).set:=fun m =>
   ConvBody.exists_mem_dist_le_of_hausdorffDist_le (Q_seq (φ (ψ m)) i).isCompact
    ((Q_seq (φ (ψ m)) i).nonempty hAp)
    (ConvBody.hausdorffEDist_ne_top hK hAp (D i) (Q_seq (φ (ψ m)) i)) le_rfl z hz
  choose z_m hz_mem hz_dist using hz_seq
  have hzm_lim:Tendsto z_m atTop (nhds z):=by
   rw[tendsto_iff_dist_tendsto_zero]
   refine squeeze_zero (g:=fun m=>dist (Q_seq (φ (ψ m)) i) (D i))
    (fun _ => dist_nonneg) (fun m=>by
     rw[dist_comm]
     exact (hz_dist m).trans (by rw[hausdorffDist_comm];rfl))
    (tendsto_iff_dist_tendsto_zero.mp hDi_lim)
  have hz_in_C:z∈q.1.set:=by
   have hc_seq:∀ m:ℕ,∃ c_m∈q.1.set,
    dist (z_m m) c_m≤ hausdorffDist (q_seq (φ (ψ m))).1.set q.1.set:=fun m =>
    ConvBody.exists_mem_dist_le_of_hausdorffDist_le q.1.isCompact (q.1.nonempty hA)
     (ConvBody.hausdorffEDist_ne_top hK hA (q_seq (φ (ψ m))).1 q.1) le_rfl (z_m m)
     (ql _ _ _ i (hz_mem m))
   choose c_m hc_mem hc_dist using hc_seq
   have hcm_lim:Tendsto c_m atTop (nhds z):=by
    rw[tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g:=fun m=>dist (q_seq (φ (ψ m))).1 q.1+dist (z_m m) z)
     (fun _ => dist_nonneg) (fun m =>
      (dist_triangle _ (z_m m) z).trans (add_le_add
       (by rw[dist_comm];exact hc_dist m) le_rfl)) ?_
    have h1:=tendsto_iff_dist_tendsto_zero.mp hC_sub;have h2:=tendsto_iff_dist_tendsto_zero.mp hzm_lim;simpa using h1.add h2
   exact q.1.isCompact.isClosed.mem_of_tendsto hcm_lim (Eventually.of_forall hc_mem)
  refine ⟨hz_in_C,fun j=>?_⟩
  have hle_m:∀ m:ℕ,‖z_m m - (q_seq (φ (ψ m))).2.1 i‖ ^ 2 - w_seq (ψ m) i ≤
   ‖z_m m - (q_seq (φ (ψ m))).2.1 j‖ ^ 2 - w_seq (ψ m) j:=fun m=>(hz_mem m).2 j
  have hxi:Tendsto (fun m=>(q_seq (φ (ψ m))).2.1 i) atTop (nhds (q.2.1 i)) :=(continuous_apply i).continuousAt.tendsto.comp hx_sub
  have hxj:Tendsto (fun m=>(q_seq (φ (ψ m))).2.1 j) atTop (nhds (q.2.1 j)) :=(continuous_apply j).continuousAt.tendsto.comp hx_sub
  have hwi:Tendsto (fun m=>w_seq (ψ m) i) atTop (nhds (w_lim i)) :=(continuous_apply i).continuousAt.tendsto.comp hw_lim
  have hwj:Tendsto (fun m=>w_seq (ψ m) j) atTop (nhds (w_lim j)) :=(continuous_apply j).continuousAt.tendsto.comp hw_lim
  have hL:=((hzm_lim.sub hxi).norm.pow 2).sub hwi;have hR:=((hzm_lim.sub hxj).norm.pow 2).sub hwj;exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall hle_m)
 have hD_vol:∀ i:Fin p,volume (D i).set=volume q.1.set/p:=by
  intro i
  have h1:Tendsto (fun m=>(volume (Q_seq (φ (ψ m)) i).set).toReal) atTop
   (nhds (volume (D i).set).toReal) :=
   ((wf hK hAp).continuousAt.tendsto).comp
    ((continuous_apply i).continuousAt.tendsto.comp hD_lim)
  have h2:Tendsto (fun m=>(volume (q_seq (φ (ψ m))).1.set).toReal/(p:ℝ)) atTop
   (nhds ((volume q.1.set).toReal/(p:ℝ))) :=
   (((wf hK hA).continuousAt.tendsto).comp hC_sub).div_const (p:ℝ)
  have heq_m:∀ m:ℕ,(volume (Q_seq (φ (ψ m)) i).set).toReal =
   (volume (q_seq (φ (ψ m))).1.set).toReal/(p:ℝ):=fun m=>by
   change (volume (zb (q_seq (φ (ψ m))).1.set _ _ i)).toReal=_;rw[(z7 hA _ _ _).2 i,ENNReal.toReal_div,ENNReal.toReal_natCast]
  have htoReal_eq:(volume (D i).set).toReal=(volume q.1.set/p).toReal:=by
   have:=tendsto_nhds_unique (by simpa only [heq_m] using h1) h2
   simpa[ENNReal.toReal_div,ENNReal.toReal_natCast] using this
  have hfin1:volume (D i).set≠ ⊤:=(D i).isCompact.measure_lt_top.ne;have hfin2:volume q.1.set/(p:ENNReal)≠ ⊤ :=ENNReal.div_ne_top q.1.isCompact.measure_lt_top.ne (Nat.cast_ne_zero.mpr (NeZero.ne p));exact (ENNReal.toReal_eq_toReal_iff' hfin1 hfin2).mp htoReal_eq
 have hw_lim_vol:∀ i:Fin p,volume (zb q.1.set q.2.1 w_lim i)=volume q.1.set/p:=by
  have hge:∀ i:Fin p,volume q.1.set/p≤ volume (zb q.1.set q.2.1 w_lim i) :=fun i=>(hD_vol i).symm.le.trans (measure_mono (hD_sub i))
  have hsum:=zar q.1.isCompact q.2.2 w_lim;have hvol_lt:volume q.1.set< ⊤:=q.1.isCompact.measure_lt_top;intro i
  by_contra hne
  have hgt:volume q.1.set/p< volume (zb q.1.set q.2.1 w_lim i) :=lt_of_le_of_ne (hge i) (Ne.symm hne)
  have hsum_gt:∑ _ : Fin p,volume q.1.set/(p:ENNReal) <
   ∑ j:Fin p,volume (zb q.1.set q.2.1 w_lim j):=by
   have hfin_rest:∑ _ ∈ Finset.univ.erase i,volume q.1.set/(p:ENNReal)≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ =>
     ENNReal.div_ne_top hvol_lt.ne (Nat.cast_ne_zero.mpr (NeZero.ne p))
   rw[← Finset.add_sum_erase Finset.univ (fun _ : Fin p=>volume q.1.set/(p:ENNReal)) (Finset.mem_univ i),← Finset.add_sum_erase Finset.univ (fun j:Fin p=>volume (zb q.1.set q.2.1 w_lim j)) (Finset.mem_univ i)]
   exact ENNReal.add_lt_add_of_lt_of_le hfin_rest hgt (sum_le_sum fun j _ => hge j)
  have hsum_eq:∑ _ : Fin p,volume q.1.set/(p:ENNReal)=volume q.1.set:=by
   rw[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr (NeZero.ne p)) (ENNReal.natCast_ne_top p)]
  rw[hsum_eq,hsum] at hsum_gt;exact lt_irrefl _ hsum_gt
 have hw_lim_sum:∑ i:Fin p,w_lim i=0:=by
  have hlim_sum:Tendsto (fun m=>∑ i:Fin p,w_seq (ψ m) i) atTop (nhds (∑ i:Fin p,w_lim i)) :=tendsto_finsetSum Finset.univ fun i _ => (continuous_apply i).continuousAt.tendsto.comp hw_lim
  have hzero:∀ m,∑ i:Fin p,w_seq (ψ m) i=0:=fun m=>(z7 hA _ _ _).1
  exact tendsto_nhds_unique hlim_sum (by simpa only [hzero] using tendsto_const_nhds)
 have hw_eq:w_lim=q6 hA q.1 q.2.1 q.2.2 :=
  w8 q.1.isCompact q.1.convex
   ((ENNReal.ofReal_pos.mpr hA).trans_le q.1.vol_ge) q.2.2 hw_lim_sum
   (z7 hA q.1 q.2.1 q.2.2).1 hw_lim_vol
   (z7 hA q.1 q.2.1 q.2.2).2 qo
 have hD_eq:D=Q₀:=by
  funext i
  apply ConvBody.ext
  have hV_lt:volume (zb q.1.set q.2.1 w_lim i)< ⊤ :=(zau q.1.isCompact q.2.1 w_lim i).measure_lt_top
  have heq:=zbk (D i).isCompact (qy q.1.convex q.2.1 w_lim i)
   (hD_sub i) ((hD_vol i).trans (hw_lim_vol i).symm) ((D i).interior_nonempty hAp) hV_lt
  simpa[Q₀,z5,hw_eq] using heq
 rw[hD_eq] at hD_lim;obtain ⟨m,hm⟩:=(Metric.tendsto_atTop.mp hD_lim) ε hε;exact not_lt_of_ge (hφ_dist (ψ m)) (hm m le_rfl)
def zi (p:ℕ) [NeZero p] (g:ZMod p):Equiv.Perm (Fin p) :=(finRotate p) ^ g.val
lemma zae (p:ℕ) [NeZero p]:zi p 0=1:=by
 simp[zi]
lemma zam (p:ℕ) [NeZero p] (g h:ZMod p) :
 zi p (g+h)=zi p g*zi p h:=by
 dsimp only[zi];rw[← pow_add,ZMod.val_add]
 have hmod:∀ n:ℕ,(finRotate p) ^ (n % p)=(finRotate p) ^ n:=fun n=>by
  conv_rhs=>rw[← Nat.div_add_mod n p,pow_add,pow_mul,zbe,one_pow,one_mul]
 exact hmod (g.val+h.val)
lemma za7 (p:ℕ) [NeZero p] (g:ZMod p):zi p g=1 ↔ g=0:=by
 constructor
 . intro hg
   rcases p with _ | _ | q
   . exact (NeZero.ne 0 rfl).elim
   . exact (ZMod.val_eq_zero g).mp (Nat.lt_one_iff.mp g.val_lt)
   . have hpow:∀ (n:ℕ) (x:Fin (q+2)),
      (((finRotate (q+2)) ^ n) x).val=(x.val+n) % (q+2):=by
      intro n;induction n with
      | zero=>intro x;simp[Nat.mod_eq_of_lt x.isLt]
      | succ n ih =>
       intro x;rw[pow_succ',Equiv.Perm.mul_apply,finRotate_apply]
       have hadd:∀ y:Fin (q+2),(y+1).val=(y.val+1) % (q+2):=fun _ => rfl
       rw[hadd,ih x,Nat.mod_add_mod,add_assoc]
     have h0:=congrArg (fun σ:Equiv.Perm (Fin (q+2))=>(σ 0).val) hg
     dsimp only[zi] at h0;rw[hpow g.val 0] at h0;simp only[Fin.val_zero,zero_add,Nat.mod_eq_of_lt g.val_lt,Equiv.Perm.one_apply] at h0;exact (ZMod.val_eq_zero g).mp h0
 . rintro rfl;exact zae p
lemma zbf {p:ℕ} [NeZero p] (hp:p.Prime) (g:ZMod p) :
 ((Equiv.Perm.sign (zi p g):ℤ):ZMod p)=1:=by
 have h:=zda hp ⟨g.val,g.val_lt⟩;simpa[zi,zdn,zdm] using h
noncomputable def wh (q:ℕ) (hp:(q+1).Prime):RelPseudo (q+1) q:=by
 classical
 let toSimp:zn (q+1)->(Fin (q+1)->z2 (q+1)):=fun σ=>σ.v
 have htoSimp_inj:Function.Injective toSimp:=fun _ _ h=>zn.ext h
 let topFN:Finset (Fin (q+1)->z2 (q+1)):=Finset.univ.image toSimp
 let oriFN:(Fin (q+1)->z2 (q+1))->ZMod (q+1):=fun s =>
  if h:∃ σ:zn (q+1),toSimp σ=s then ((zy (Classical.choose h):ℤ):ZMod (q+1)) else 0
 have hori_eval:∀ σ:zn (q+1),oriFN (toSimp σ)=((zy σ:ℤ):ZMod (q+1)):=fun σ=>by
  have hex:∃ σ':zn (q+1),toSimp σ'=toSimp σ:=⟨σ,rfl⟩;dsimp only[oriFN];rw[dif_pos hex,htoSimp_inj (Classical.choose_spec hex)]
 exact {
  V:=z2 (q+1)
  act:=fun g v=>permAct (zi (q+1) g) v
  act_zero:=fun v=>by simp[zae,permAct]
  act_add:=fun g h v=>by simp[zam,permAct,mul_assoc]
  act_free:=fun g v hv=>(za7 (q+1) g).mp (zdo hv)
  ord:=fun v=>v.2.card
  ord_act:=fun _ _ => rfl
  top:=topFN
  top_mono:=fun s hs=>by
   obtain ⟨σ,_,rfl⟩:=Finset.mem_image.mp hs;intro a b hab;change (σ.v a).2.card< (σ.v b).2.card;rw[σ.card_eq,σ.card_eq];exact hab
  top_act:=fun g s hs=>by
   obtain ⟨σ,_,rfl⟩:=Finset.mem_image.mp hs;exact Finset.mem_image.mpr ⟨zu (zi (q+1) g) σ,Finset.mem_univ _,rfl⟩
  ori:=oriFN
  ori_act:=fun g s hs=>by
   obtain ⟨σ,_,rfl⟩:=Finset.mem_image.mp hs
   have hact:(fun i=>permAct (zi (q+1) g) (toSimp σ i)) =toSimp (zu (zi (q+1) g) σ):=rfl
   rw[hact,hori_eval,hori_eval,zbp,Int.cast_mul,zbf hp g,one_mul]
  isBdry:=fun _ => False
  isBdry_act:=fun _ _ h=>h
  bdry_mod_p:=fun τ _ => by
   by_cases hex:∃ (σ₀:zn (q+1)) (m:Fin (q+1)),(fun j:Fin q=>toSimp σ₀ (m.succAbove j))=τ
   . obtain ⟨σ₀,m,hτ⟩:=hex
     rw[sum_image (fun a _ b _ h=>htoSimp_inj h)]
     have hstep:∀ σ:zn (q+1),
      (∑ i:Fin (q+1),
       if (fun j:Fin q=>toSimp σ (i.succAbove j))=τ then
        ((-1:ZMod (q+1)) ^ i.val)*oriFN (toSimp σ)
       else 0) =
      if (∀ r:Fin (q+1),r≠ m->σ.v r=σ₀.v r) then
       ((-1:ZMod (q+1)) ^ m.val)*((zy σ:ℤ):ZMod (q+1))
      else 0:=by
      intro σ
      have honly:∀ i:Fin (q+1),i≠ m->
       (fun j:Fin q=>toSimp σ (i.succAbove j))≠ τ:=by
       intro i him heq
       have hcards:∀ j:Fin q,(i.succAbove j).val=(m.succAbove j).val:=fun j=>by
        have h1:=congrArg (fun f:Fin q->z2 (q+1)=>(f j).2.card) (heq.trans hτ.symm)
        dsimp only[toSimp] at h1;rw[σ.card_eq,σ₀.card_eq] at h1;exact h1
       have hfun:i.succAbove=m.succAbove:=funext fun j=>Fin.ext (hcards j)
       obtain ⟨j,hj⟩:=Fin.exists_succAbove_eq (Ne.symm him)
       have hcontra:m.succAbove j=m:=by rw[← hfun];exact hj
       exact m.succAbove_ne j hcontra
      rw[sum_eq_single m (fun i _ him=>if_neg (honly i him))
       (fun hm=>(hm (Finset.mem_univ m)).elim)]
      have hiff:((fun j:Fin q=>toSimp σ (m.succAbove j))=τ) ↔
       (∀ r:Fin (q+1),r≠ m->σ.v r=σ₀.v r):=by
       rw[← hτ]
       constructor
       . intro h r hr
         obtain ⟨j,hj⟩:=Fin.exists_succAbove_eq hr;have h1:=congrFun h j;dsimp only[toSimp] at h1;rw[hj] at h1;exact h1
       . intro h;funext j
         exact h (m.succAbove j) (m.succAbove_ne j)
      rw[hori_eval σ]
      by_cases hc:∀ r:Fin (q+1),r≠ m->σ.v r=σ₀.v r
      . rw[if_pos (hiff.mpr hc),if_pos hc]
      . rw[if_neg (fun h=>hc (hiff.mp h)),if_neg hc]
     simp_rw[hstep,← sum_filter,← mul_sum]
     have hcast:(∑ σ∈Finset.univ.filter (fun σ:zn (q+1)=>∀ r:Fin (q+1),r≠ m->σ.v r=σ₀.v r),
      ((zy σ:ℤ):ZMod (q+1))) =
      ((∑ σ∈Finset.univ.filter (fun σ:zn (q+1)=>∀ r:Fin (q+1),r≠ m->σ.v r=σ₀.v r),zy σ:ℤ):ZMod (q+1)):=by push_cast;rfl
     rw[hcast,zb7 hp σ₀ m,mul_zero]
   . refine sum_eq_zero fun s hs=>?_
     obtain ⟨σ,_,rfl⟩:=Finset.mem_image.mp hs
     refine sum_eq_zero fun i _ => ?_
     rw[if_neg];intro heq;exact hex ⟨σ,i,heq⟩
 }
lemma zdp (q:ℕ) (hp:(q+1).Prime) (σ:zn (q+1)) :
 (wh q hp).ori σ.v=((zy σ:ℤ):ZMod (q+1)):=by
 classical
 dsimp only[wh];have hex:∃ σ':zn (q+1),σ'.v=σ.v:=⟨σ,rfl⟩;rw[dif_pos hex,zn.ext (Classical.choose_spec hex)]
lemma zdb {p d:ℕ} [NeZero p] (K:RelPseudo p d) (N:ℕ) (hN:1≤ N)
 (σ:Fin (d+1)->K.V) (hσ:σ∈K.top) (t:Fin N) (r:Fin (d+1)) :
 (zo K N hN).ori (zc σ t r)=((-1:ZMod p) ^ r.val)*K.ori σ:=by
 classical
 dsimp only[zo];have hex:∃ x:{σ // σ∈K.top} × Fin N × Fin (d+1),zc x.1.1 x.2.1 x.2.2=zc σ t r :=⟨(⟨σ,hσ⟩,t,r),rfl⟩;rw[dif_pos hex];obtain ⟨h1,_,h3⟩:=wi (Classical.choose_spec hex);rw[h1,h3]
def zaj {p:ℕ} (σ:Equiv.Perm (Fin p)):Equiv.Perm (Fin (p+1)) :=(finRotate (p+1))*(zm p σ)*(finRotate (p+1))⁻¹
lemma zcd {p:ℕ} (σ:Equiv.Perm (Fin p)):zaj σ 0=0:=by
 dsimp only[zaj];rw[Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
 have h1:(finRotate (p+1))⁻¹ (0:Fin (p+1))=Fin.last p:=by
  apply (finRotate (p+1)).injective
  simp
 rw[h1]
 have h2:zm p σ (Fin.last p)=Fin.last p:=by
  simp[zm,Fin.last]
 rw[h2,finRotate_last]
lemma zce {p:ℕ} (σ:Equiv.Perm (Fin p)) (r:Fin p) :
 zaj σ r.succ=(σ r).succ:=by
 have hrot:∀ x:Fin p,finRotate (p+1) x.castSucc=x.succ:=fun x=>by
  apply Fin.ext
  rw[finRotate_apply,Fin.val_add];have h1:(1:Fin (p+1)).val=1 % (p+1):=rfl;rw[h1,Nat.add_mod_mod];exact Nat.mod_eq_of_lt (Nat.succ_lt_succ x.isLt)
 dsimp only[zaj];rw[Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
 have h1:(finRotate (p+1))⁻¹ r.succ=r.castSucc:=by
  apply (finRotate (p+1)).injective
  change finRotate (p+1) ((finRotate (p+1)).symm r.succ)=finRotate (p+1) r.castSucc;rw[Equiv.apply_symm_apply,hrot]
 rw[h1]
 have h2:zm p σ r.castSucc=(σ r).castSucc:=by
  simp[zm]
 rw[h2,hrot]
lemma zcf {p:ℕ} (σ:Equiv.Perm (Fin p)) :
 Equiv.Perm.sign (zaj σ)=Equiv.Perm.sign σ:=by
 simp only[zaj,map_mul,map_inv,mul_inv_cancel_comm,za6]
lemma wc {p:ℕ} [NeZero p] {V:Type*} (act:ZMod p->V->V)
 (F:V->Fin p->ℝ) (hF_eq:∀ g v,F (act g v)=zl g (F v))
 (ω:Fin (p+1)->V) (g:ZMod p) :
 (zd F (fun j=>act g (ω j))).det =(Equiv.Perm.sign (zi p g):ℝ)*(zd F ω).det:=by
 have hmat:zd F (fun j=>act g (ω j)) =
  (zd F ω).submatrix (zaj (zi p g).symm) id:=by
  ext i j
  cases i using Fin.cases with
  | zero=>simp[zd,zcd]
  | succ r =>
   simp only[zd,Fin.cases_succ,Matrix.submatrix_apply,id_eq,zce,hF_eq g (ω j),zl,zi]
 rw[hmat,Matrix.det_permute,zcf]
 have hs:Equiv.Perm.sign (zi p g).symm=Equiv.Perm.sign (zi p g):=by
  change Equiv.Perm.sign ((zi p g)⁻¹)=_;rw[map_inv];exact Int.units_inv_eq_self _
 rw[hs]
lemma za9 {p:ℕ} [NeZero p] {V:Type*} (act:ZMod p->V->V)
 (F:V->Fin p->ℝ) (hF_eq:∀ g v,F (act g v)=zl g (F v))
 (ω:Fin (p+1)->V) (hdet:(zd F ω).det≠ 0) (g:ZMod p) :
 zw F (fun j=>act g (ω j))=zw F ω:=by
 have hdet':(zd F (fun j=>act g (ω j))).det≠ 0:=by
  rw[wc act F hF_eq ω g];exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) hdet
 refine (zbu F _ hdet' (zw F ω) (qk F ω hdet).1 ?_).symm
 funext r;have hval:=congrFun (qk F ω hdet).2 (((finRotate p) ^ g.val).symm r);simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hval ⊢;simpa[hF_eq,zl] using hval
lemma zaq {p:ℕ} [NeZero p] (hp:p.Prime) {V:Type*} (act:ZMod p->V->V)
 (F:V->Fin p->ℝ) (hF_eq:∀ g v,F (act g v)=zl g (F v))
 (ω:Fin (p+1)->V) (hdet:(zd F ω).det≠ 0) (g:ZMod p) :
 ((zh F (fun j=>act g (ω j)):ℤ):ZMod p)=((zh F ω:ℤ):ZMod p):=by
 have hhz:zx F (fun j=>act g (ω j)) ↔ zx F ω:=by
  simp only[zx,za9 act F hF_eq ω hdet g]
 have hdet_eq:=wc act F hF_eq ω g
 have hsgn_eq:(if 0< (zd F (fun j=>act g (ω j))).det then (1:ℤ) else -1) =
  (Equiv.Perm.sign (zi p g):ℤ)*(if 0< (zd F ω).det then (1:ℤ) else -1):=by
  rw[hdet_eq]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (zi p g)) with h1 | hneg
  . rw[h1];simp
  . rw[hneg]
    simp only[Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_one_mul]
    rcases lt_or_gt_of_ne hdet with hlt | hgt
    . rw[if_pos (by linarith),if_neg (by linarith)];norm_num
    . rw[if_neg (by linarith),if_pos hgt]
 classical
 simp only[zh]
 by_cases hz:zx F ω
 . rw[if_pos (hhz.mpr hz),if_pos hz,hsgn_eq,Int.cast_mul,zbf hp g,one_mul]
 . rw[if_neg (fun h=>hz (hhz.mp h)),if_neg hz]
def z4 {p d:ℕ} [NeZero p] (K:RelPseudo p d) :
 Setoid {σ:Fin (d+1)->K.V // σ∈K.top} where
 r a b:=∃ g:ZMod p,(fun i=>K.act g (a.1 i))=b.1
 iseqv:=⟨fun a=>⟨0,by funext i;exact K.act_zero _⟩,
  fun ⟨g,hg⟩=>⟨-g,by funext i;rw[← hg,← K.act_add,neg_add_cancel,K.act_zero]⟩,
  fun ⟨g,hg⟩ ⟨h,hh⟩=>⟨h+g,by funext i;rw[K.act_add,congrFun hg i,congrFun hh i]⟩⟩
def qj {p d:ℕ} [NeZero p] (K:RelPseudo p d) :
 Setoid (Fin d->K.V) where
 r a b:=∃ g:ZMod p,(fun i=>K.act g (a i))=b
 iseqv:=⟨fun a=>⟨0,by funext i;exact K.act_zero _⟩,
  fun ⟨g,hg⟩=>⟨-g,by funext i;rw[← hg,← K.act_add,neg_add_cancel,K.act_zero]⟩,
  fun ⟨g,hg⟩ ⟨h,hh⟩=>⟨h+g,by funext i;rw[K.act_add,congrFun hg i,congrFun hh i]⟩⟩
noncomputable instance {p d:ℕ} [NeZero p] (K:RelPseudo p d) :
 Fintype (Quotient (z4 K)) :=
 open Classical in Quotient.fintype (z4 K)
noncomputable instance {p d:ℕ} [NeZero p] (K:RelPseudo p d) :
 Fintype (Quotient (qj K)) :=
 open Classical in Quotient.fintype (qj K)
noncomputable def zct {p d:ℕ} [NeZero p] (K:RelPseudo p d) :
 Quotient (z4 K) × ZMod p ≃ {σ:Fin (d+1)->K.V // σ∈K.top}:=by
 classical
 let f:Quotient (z4 K) × ZMod p->{σ:Fin (d+1)->K.V // σ∈K.top} :=fun x=>⟨fun i=>K.act x.2 ((Quotient.out x.1).1 i),K.top_act x.2 _ (Quotient.out x.1).2⟩
 refine Equiv.ofBijective f ⟨?_,?_⟩
 . intro ⟨q₁,g₁⟩ ⟨q₂,g₂⟩ h
   have hval:(fun i=>K.act g₁ ((Quotient.out q₁).1 i)) =(fun i=>K.act g₂ ((Quotient.out q₂).1 i)):=congrArg Subtype.val h
   have hrel:(z4 K).r (Quotient.out q₁) (Quotient.out q₂) :=⟨-g₂+g₁,by funext i;rw[K.act_add,congrFun hval i,K.act_symm]⟩
   have hq:q₁=q₂:=by
    rw[← Quotient.out_eq q₁,← Quotient.out_eq q₂];exact Quotient.sound hrel
   subst hq
   have hg0:K.act (-g₂+g₁) ((Quotient.out q₁).1 0)=(Quotient.out q₁).1 0:=by
    rw[K.act_add,congrFun hval 0,K.act_symm]
   have hg:g₁=g₂:=by
    have:=K.act_free (-g₂+g₁) _ hg0
    exact eq_of_sub_eq_zero (by linear_combination this)
   exact Prod.ext rfl hg
 . intro σ
   let q:Quotient (z4 K):=Quotient.mk (z4 K) σ;obtain ⟨g,hg⟩:=Quotient.exact (Quotient.out_eq q);exact ⟨(q,g),Subtype.ext hg⟩
lemma wa {p d:ℕ} [NeZero p] (hd:1≤ d) (P:RelPseudo p d)
 (pred:(Fin d->P.V)->Prop)
 (hpred_act:∀ g τ,pred (fun j=>P.act g (τ j)) ↔ pred τ)
 (f:(Fin d->P.V)->ZMod p)
 (hf_act:∀ g τ,f (fun j=>P.act g (τ j))=f τ) :
 let _ := Classical.decPred pred
 (∑ q:Quotient (z4 P),
  P.ori (Quotient.out q).1 *
   ∑ k:Fin (d+1),
    if pred (fun j=>(Quotient.out q).1 (k.succAbove j)) then
     ((-1:ZMod p) ^ k.val)*f (fun j=>(Quotient.out q).1 (k.succAbove j))
    else 0) =
 ∑ qτ:Quotient (qj P),
  if pred (Quotient.out qτ) then
   P.faceCoeff (Quotient.out qτ)*f (Quotient.out qτ)
  else 0:=by
 classical
 have hrhs:∀ qτ:Quotient (qj P),
  (if pred (Quotient.out qτ) then P.faceCoeff (Quotient.out qτ)*f (Quotient.out qτ) else 0) =
  ∑ q:Quotient (z4 P),∑ g:ZMod p,∑ k:Fin (d+1),
   if pred (Quotient.out qτ) ∧
    (fun j=>P.act g ((Quotient.out q).1 (k.succAbove j)))=Quotient.out qτ then
    P.ori (Quotient.out q).1*(((-1:ZMod p) ^ k.val)*f (Quotient.out qτ))
   else 0:=by
  intro qτ;dsimp only[RelPseudo.faceCoeff];rw[← sum_attach P.top]
  have hcomp:=Equiv.sum_comp (zct P) (fun x:{σ // σ∈P.top} =>
   ∑ i:Fin (d+1),if (fun j:Fin d=>x.1 (i.succAbove j))=Quotient.out qτ then
    ((-1:ZMod p) ^ i.val)*P.ori x.1 else 0)
  change (if pred (Quotient.out qτ) then
   (∑ x:{σ // σ∈P.top},∑ i:Fin (d+1),
    if (fun j:Fin d=>x.1 (i.succAbove j))=Quotient.out qτ then
     ((-1:ZMod p) ^ i.val)*P.ori x.1 else 0)*f (Quotient.out qτ) else 0)=_
  rw[← hcomp,Fintype.sum_prod_type]
  by_cases hp:pred (Quotient.out qτ)
  . rw[if_pos hp,sum_mul]
    refine sum_congr rfl fun q _ => ?_
    rw[sum_mul]
    refine sum_congr rfl fun g _ => ?_
    rw[sum_mul]
    refine sum_congr rfl fun k _ => ?_
    have hori:P.ori (fun i=>P.act g ((Quotient.out q).1 i))=P.ori (Quotient.out q).1 :=P.ori_act g _ (Quotient.out q).2
    change (if (fun j=>P.act g ((Quotient.out q).1 (k.succAbove j)))=Quotient.out qτ then
     ((-1:ZMod p) ^ k.val)*P.ori (fun i=>P.act g ((Quotient.out q).1 i)) else 0) *
     f (Quotient.out qτ)=_
    rw[hori]
    by_cases heq:(fun j=>P.act g ((Quotient.out q).1 (k.succAbove j)))=Quotient.out qτ
    . rw[if_pos heq,if_pos ⟨hp,heq⟩];ring
    . rw[if_neg heq,if_neg (fun h=>heq h.2),zero_mul]
  . rw[if_neg hp]
    refine (sum_eq_zero fun q _ => sum_eq_zero fun g _ =>
     sum_eq_zero fun k _ => if_neg (fun h=>hp h.1)).symm
 simp_rw[hrhs];rw[sum_comm]
 refine sum_congr rfl fun q _ => ?_
 rw[mul_sum]
 conv_rhs =>
  arg 2;ext qτ
  rw[sum_comm]
 rw[sum_comm]
 refine sum_congr rfl fun k _ => ?_
 let τ:Fin d->P.V:=fun j=>(Quotient.out q).1 (k.succAbove j)
 let q₀:Quotient (qj P):=Quotient.mk (qj P) τ;obtain ⟨g₀,hg₀⟩:=Quotient.exact (Quotient.out_eq q₀)
 have hg₀':(fun j=>P.act (-g₀) (τ j))=Quotient.out q₀:=by
  funext j;rw[← congrFun hg₀ j,P.act_symm]
 have huniq:∀ (qτ:Quotient (qj P)) (g:ZMod p),
  (fun j=>P.act g (τ j))=Quotient.out qτ ↔ qτ=q₀/\g=-g₀:=by
  intro qτ g
  constructor
  . intro h
    have hq:qτ=q₀:=by
     rw[← Quotient.out_eq qτ]
     exact Quotient.sound ⟨-g,by funext j;rw[← congrFun h j,P.act_symm]⟩
    subst hq;have h0:=congrFun (h.trans hg₀'.symm) ⟨0,hd⟩
    have hdiff:P.act (g+g₀) (τ ⟨0,hd⟩)=τ ⟨0,hd⟩:=by
     have:=congrArg (P.act g₀) h0
     rw[← P.act_add,← P.act_add,add_neg_cancel,P.act_zero,add_comm] at this;exact this
    have hg0:g+g₀=0:=P.act_free _ _ hdiff;exact ⟨rfl,eq_neg_of_add_eq_zero_left hg0⟩
  . rintro ⟨rfl,rfl⟩;exact hg₀'
 rw[sum_eq_single q₀]
 . rw[sum_eq_single (-g₀)]
   . have hpred_eq:pred (Quotient.out q₀) ↔ pred τ:=by
      rw[← hg₀'];exact hpred_act (-g₀) τ
     have hf_eq:f (Quotient.out q₀)=f τ:=by
      rw[← hg₀'];exact hf_act (-g₀) τ
     by_cases hp:pred τ
     . rw[if_pos hp,if_pos ⟨hpred_eq.mpr hp,hg₀'⟩,hf_eq]
     . rw[if_neg hp,if_neg (fun h=>hp (hpred_eq.mp h.1)),mul_zero]
   . intro g _ hne
     rw[if_neg];rintro ⟨_,heq⟩;exact hne ((huniq q₀ g).mp heq).2
   . intro h;exact (h (Finset.mem_univ _)).elim
 . intro qτ _ hne
   refine sum_eq_zero fun g _ => ?_
   rw[if_neg];rintro ⟨_,heq⟩;exact hne ((huniq qτ g).mp heq).1
 . intro h;exact (h (Finset.mem_univ _)).elim
noncomputable def zq {p:ℕ} [NeZero p] (Q:RelPseudo p p)
 (F:Q.V->Fin p->ℝ):ZMod p :=
 ∑ q:Quotient (z4 Q),Q.ori (Quotient.out q).1*((zh F (Quotient.out q).1:ℤ):ZMod p)
lemma zat {p:ℕ} [NeZero p] (hp:p.Prime) (Q:RelPseudo p p)
 (H:(zo Q 1 le_rfl).V->Fin p->ℝ)
 (hH_eq:∀ g v,H ((zo Q 1 le_rfl).act g v)=zl g (H v))
 (hdet:∀ (E:Fin (p+2)->(zo Q 1 le_rfl).V),E∈(zo Q 1 le_rfl).top->∀ k:Fin (p+2),(zd H (fun j=>E (k.succAbove j))).det≠ 0)
 (hface:∀ (E:Fin (p+2)->(zo Q 1 le_rfl).V),E∈(zo Q 1 le_rfl).top->
  ∀ (k:Fin (p+2)) (r:Fin (p+1)),(qv H (fun j=>E (k.succAbove (r.succAbove j)))).det≠ 0)
 (hside:∀ τ:Fin (p+1)->(zo Q 1 le_rfl).V,
  (∃ (τ_Q:Fin p->Q.V) (t:Fin 1) (r:Fin p),Q.isBdry τ_Q/\τ=zc τ_Q t r)->
  zh H τ=0) :
 zq Q (fun v=>H (v,(1:Fin 2)))=zq Q (fun v=>H (v,(0:Fin 2))):=by
 classical
 let P:=zo Q 1 le_rfl
 have hf_act:∀ (g:ZMod p) (τ:Fin (p+1)->P.V),
  (if (zd H τ).det≠ 0 then ((zh H τ:ℤ):ZMod p) else 0) =
  (if (zd H (fun j=>P.act g (τ j))).det≠ 0 then
   ((zh H (fun j=>P.act g (τ j)):ℤ):ZMod p) else 0):=by
  intro g τ
  have hdet_iff:(zd H (fun j=>P.act g (τ j))).det≠ 0 ↔ (zd H τ).det≠ 0:=by
   rw[wc P.act H hH_eq τ g]
   exact ⟨fun h=>right_ne_zero_of_mul h,fun h=>mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) h⟩
  by_cases hd:(zd H τ).det≠ 0
  . rw[if_pos hd,if_pos (hdet_iff.mpr hd),zaq hp P.act H hH_eq τ hd g]
  . rw[if_neg hd,if_neg (fun h=>hd (hdet_iff.mp h))]
 let f:(Fin (p+1)->P.V)->ZMod p:=fun τ =>
  if (zd H τ).det≠ 0 then ((zh H τ:ℤ):ZMod p) else 0
 have hid:=wa (by omega:1≤ p+1) P (fun _ => True)
  (fun _ _ => Iff.rfl) f (fun g τ=>(hf_act g τ).symm)
 dsimp only at hid
 simp only[↓reduceIte] at hid
 have hlhs0:(∑ q:Quotient (z4 P),
  P.ori (Quotient.out q).1 *
   ∑ k:Fin (p+2),((-1:ZMod p) ^ k.val)*f (fun j=>(Quotient.out q).1 (k.succAbove j)))=0:=by
  refine sum_eq_zero fun q _ => ?_
  have hinner:(∑ k:Fin (p+2),
   ((-1:ZMod p) ^ k.val)*f (fun j=>(Quotient.out q).1 (k.succAbove j)))=0:=by
   have hcast:(∑ k:Fin (p+2),
    ((-1:ZMod p) ^ k.val)*f (fun j=>(Quotient.out q).1 (k.succAbove j))) =
    ((∑ k:Fin (p+2),((-1:ℤ) ^ k.val)*zh H (fun j=>(Quotient.out q).1 (k.succAbove j)):ℤ):ZMod p):=by
    push_cast
    refine sum_congr rfl fun k _ => ?_
    simp only[f,if_pos (hdet _ (Quotient.out q).2 k)]
   rw[hcast,w3 H (Quotient.out q).1 (hdet _ (Quotient.out q).2)
    (hface _ (Quotient.out q).2),Int.cast_zero]
  rw[hinner,mul_zero]
 rw[hlhs0] at hid
 let embBot:Quotient (z4 Q)->Quotient (qj P):=fun q =>
  Quotient.mk (qj P) (fun j=>((Quotient.out q).1 j,(0:Fin 2)))
 let embTop:Quotient (z4 Q)->Quotient (qj P):=fun q =>
  Quotient.mk (qj P) (fun j=>((Quotient.out q).1 j,(1:Fin 2)))
 have hembBot_inj:Function.Injective embBot:=fun q₁ q₂ h=>by
  obtain ⟨g,hg⟩:=Quotient.exact h;rw[← Quotient.out_eq q₁,← Quotient.out_eq q₂]
  exact Quotient.sound ⟨g,funext fun j=>congrArg Prod.fst (congrFun hg j)⟩
 have hembTop_inj:Function.Injective embTop:=fun q₁ q₂ h=>by
  obtain ⟨g,hg⟩:=Quotient.exact h;rw[← Quotient.out_eq q₁,← Quotient.out_eq q₂]
  exact Quotient.sound ⟨g,funext fun j=>congrArg Prod.fst (congrFun hg j)⟩
 have hdisj:Disjoint (Finset.univ.image embBot) (Finset.univ.image embTop):=by
  rw[Finset.disjoint_left];intro x hx1 hx2;obtain ⟨q₁,_,rfl⟩:=Finset.mem_image.mp hx1;obtain ⟨q₂,_,h2⟩:=Finset.mem_image.mp hx2;obtain ⟨g,hg⟩:=Quotient.exact h2;have h0:=congrArg Prod.snd (congrFun hg 0);exact Fin.zero_ne_one h0.symm
 have hbot_mem:∀ τ:Fin (p+1)->P.V,(∀ j,(τ j).2.val=0)->P.faceCoeff τ≠ 0->
  (fun j=>(τ j).1)∈Q.top:=by
  intro τ h0 hnz
  by_contra hnot
  apply hnz
  refine sum_eq_zero fun E hE=>sum_eq_zero fun k _ => ?_
  rw[if_neg];intro hm;obtain ⟨⟨⟨ω,hω⟩,t,r⟩,_,rfl⟩:=Finset.mem_image.mp hE;have ht0:t=0:=Subsingleton.elim t 0;subst ht0
  have hrlast:r=Fin.last p/\k=Fin.last (p+1):=by
   by_contra hne
   have hex_a:∃ a:Fin (p+2),r.val< a.val/\a≠ k:=by
    by_cases hr:r.val=p
    . exact ⟨Fin.last (p+1),by simp[Fin.last];omega,fun hk=>hne ⟨Fin.ext hr,hk.symm⟩⟩
    . by_cases hk:k.val=p+1
      . exact ⟨⟨p,by omega⟩,by change r.val< p;omega,fun h=>by have:=congrArg Fin.val h;change p=k.val at this;omega⟩
      . exact ⟨Fin.last (p+1),by simp[Fin.last];omega,fun h=>hk (by rw[← h];rfl)⟩
   obtain ⟨a,ha_gt,ha_ne⟩:=hex_a;obtain ⟨ja,hja⟩:=Fin.exists_succAbove_eq ha_ne;have hta:=h0 ja
   rw[← congrArg (fun x=>(x ja).2.val) hm] at hta
   dsimp only at hta
   rw[hja] at hta;simp only[zc,dif_neg (not_le_of_gt ha_gt)] at hta;omega
  rcases hrlast with ⟨rfl,rfl⟩
  have hω_eq:ω=fun j=>(τ j).1:=by
   funext j
   have hj:=congrArg (fun x=>(x j).1) hm
   dsimp at hj
   rw[Fin.succAbove_last] at hj
   simp only[zc,Fin.val_castSucc,Fin.val_last,show j.val≤ p by omega,↓reduceDIte] at hj
   exact hj
  exact hnot (hω_eq ▸ hω)
 have htop_mem:∀ τ:Fin (p+1)->P.V,(∀ j,(τ j).2.val=1)->P.faceCoeff τ≠ 0->
  (fun j=>(τ j).1)∈Q.top:=by
  intro τ h1 hnz
  by_contra hnot
  apply hnz
  refine sum_eq_zero fun E hE=>sum_eq_zero fun k _ => ?_
  rw[if_neg];intro hm;obtain ⟨⟨⟨ω,hω⟩,t,r⟩,_,rfl⟩:=Finset.mem_image.mp hE;have ht0:t=0:=Subsingleton.elim t 0;subst ht0
  have hr0:r=0/\k=0:=by
   by_contra hne
   have hex_a:∃ a:Fin (p+2),a.val≤ r.val/\a≠ k:=by
    by_cases hr:r.val=0
    . exact ⟨0,by simp,fun hk=>hne ⟨Fin.ext hr,hk.symm⟩⟩
    . by_cases hk:k.val=0
      . exact ⟨⟨1,by omega⟩,by change 1≤ r.val;omega,fun h=>by have:=congrArg Fin.val h;change 1=k.val at this;omega⟩
      . exact ⟨0,by simp,fun h=>hk (by rw[← h];rfl)⟩
   obtain ⟨a,ha_le,ha_ne⟩:=hex_a;obtain ⟨ja,hja⟩:=Fin.exists_succAbove_eq ha_ne;have hta:=h1 ja
   rw[← congrArg (fun x=>(x ja).2.val) hm] at hta
   dsimp only at hta
   rw[hja] at hta;simp only[zc,dif_pos ha_le] at hta;omega
  rcases hr0 with ⟨rfl,rfl⟩
  have hω_eq:ω=fun j=>(τ j).1:=by
   funext j
   have hj:=congrArg (fun x=>(x j).1) hm
   dsimp at hj
   have h1:(zc ω (0:Fin 1) (0:Fin (p+1)) (Fin.succAbove 0 j)).1=ω j:=by
    rw[Fin.succAbove_zero]
    simp only[zc,Fin.val_succ,Fin.val_zero,show ¬ j.val+1≤ 0 by omega,↓reduceDIte,Nat.add_sub_cancel,Fin.eta]
   exact h1.symm.trans hj
  exact hnot (hω_eq ▸ hω)
 have hsub_sum:(∑ qτ:Quotient (qj P),P.faceCoeff (Quotient.out qτ)*f (Quotient.out qτ)) =
  (∑ qτ∈Finset.univ.image embBot∪Finset.univ.image embTop,P.faceCoeff (Quotient.out qτ)*f (Quotient.out qτ)):=by
  refine (sum_subset (Finset.subset_univ _) fun qτ _ hnot=>?_).symm
  set τ:=Quotient.out qτ
  by_cases hfc:P.faceCoeff τ=0
  . rw[hfc,zero_mul]
  . have hbdry:P.isBdry τ:=by
     by_contra hnb;exact hfc (P.bdry_mod_p τ hnb)
    rcases hbdry with h0 | h1 | hsd
    . exfalso;apply hnot
      have hmem:=hbot_mem τ h0 hfc
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Quotient.mk (z4 Q) ⟨_,hmem⟩,Finset.mem_univ _,?_⟩)
      obtain ⟨g,hg⟩:=Quotient.exact (Quotient.out_eq (Quotient.mk (z4 Q) ⟨fun j=>(τ j).1,hmem⟩))
      rw[← Quotient.out_eq qτ]
      exact Quotient.sound ⟨g,funext fun j=>Prod.ext (congrFun hg j) (Fin.ext (h0 j).symm)⟩
    . exfalso;apply hnot
      have hmem:=htop_mem τ h1 hfc
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨Quotient.mk (z4 Q) ⟨_,hmem⟩,Finset.mem_univ _,?_⟩)
      obtain ⟨g,hg⟩:=Quotient.exact (Quotient.out_eq (Quotient.mk (z4 Q) ⟨fun j=>(τ j).1,hmem⟩))
      rw[← Quotient.out_eq qτ]
      exact Quotient.sound ⟨g,funext fun j=>Prod.ext (congrFun hg j) (Fin.ext (h1 j).symm)⟩
    . have hz0:zh H τ=0:=hside τ hsd
      simp only[f,hz0,Int.cast_zero,ite_self,mul_zero]
 rw[hsub_sum,Finset.sum_union hdisj,sum_image (fun a _ b _ h=>hembBot_inj h),sum_image (fun a _ b _ h=>hembTop_inj h)] at hid
 have hbot_term:∀ q:Quotient (z4 Q),
  P.faceCoeff (Quotient.out (embBot q))*f (Quotient.out (embBot q)) =
  - (Q.ori (Quotient.out q).1*((zh (fun v=>H (v,(0:Fin 2))) (Quotient.out q).1:ℤ):ZMod p)):=by
  intro q;obtain ⟨g,hg⟩:=Quotient.exact (Quotient.out_eq (embBot q))
  have hfc_eq:P.faceCoeff (Quotient.out (embBot q)) =
   P.faceCoeff (fun j=>((Quotient.out q).1 j,(0:Fin 2))):=by
   rw[← hg,P.faceCoeff_act]
  have hf_eq:f (Quotient.out (embBot q))=f (fun j=>((Quotient.out q).1 j,(0:Fin 2))):=by
   rw[← hg];exact hf_act g _
  have hdet_bot:(zd H (fun j=>((Quotient.out q).1 j,(0:Fin 2)))).det≠ 0:=by
   let E:=zc (Quotient.out q).1 (0:Fin 1) (Fin.last p)
   have hE:E∈P.top:=Finset.mem_image.mpr
    ⟨(Quotient.out q,(0:Fin 1),Fin.last p),Finset.mem_univ _,rfl⟩
   have hface_eq:(fun j:Fin (p+1)=>E ((Fin.last (p+1)).succAbove j)) =
    fun j=>((Quotient.out q).1 j,(0:Fin 2)):=by
    funext j;rw[Fin.succAbove_last]
    simp only[E,zc,Fin.val_castSucc,Fin.val_last,show j.val≤ p by omega,↓reduceDIte]
    rfl
   have h1:=hdet E hE (Fin.last (p+1));rwa[hface_eq] at h1
  rw[hfc_eq,hf_eq];have hbot:=w1 Q 1 le_rfl (Quotient.out q).1 (Quotient.out q).2
  change P.faceCoeff (fun j=>((Quotient.out q).1 j,(⟨0,by omega⟩:Fin 2))) *f (fun j=>((Quotient.out q).1 j,(0:Fin 2)))=_
  rw[hbot];simp only[f,if_pos hdet_bot]
  have hz:zh H (fun j=>((Quotient.out q).1 j,(0:Fin 2))) =zh (fun v=>H (v,(0:Fin 2))) (Quotient.out q).1:=rfl
  rw[hz];ring
 have htop_term:∀ q:Quotient (z4 Q),
  P.faceCoeff (Quotient.out (embTop q))*f (Quotient.out (embTop q)) =
  Q.ori (Quotient.out q).1*((zh (fun v=>H (v,(1:Fin 2))) (Quotient.out q).1:ℤ):ZMod p):=by
  intro q;obtain ⟨g,hg⟩:=Quotient.exact (Quotient.out_eq (embTop q))
  have hfc_eq:P.faceCoeff (Quotient.out (embTop q)) =
   P.faceCoeff (fun j=>((Quotient.out q).1 j,(1:Fin 2))):=by
   rw[← hg,P.faceCoeff_act]
  have hf_eq:f (Quotient.out (embTop q))=f (fun j=>((Quotient.out q).1 j,(1:Fin 2))):=by
   rw[← hg];exact hf_act g _
  have hdet_top:(zd H (fun j=>((Quotient.out q).1 j,(1:Fin 2)))).det≠ 0:=by
   let E:=zc (Quotient.out q).1 (0:Fin 1) (0:Fin (p+1))
   have hE:E∈P.top:=Finset.mem_image.mpr
    ⟨(Quotient.out q,(0:Fin 1),(0:Fin (p+1))),Finset.mem_univ _,rfl⟩
   have hface_eq:(fun j:Fin (p+1)=>E ((0:Fin (p+2)).succAbove j)) =
    fun j=>((Quotient.out q).1 j,(1:Fin 2)):=by
    simpa[E] using z3 (Quotient.out q).1 (0:Fin 1)
   have h1:=hdet E hE 0;rwa[hface_eq] at h1
  rw[hfc_eq,hf_eq];have htop:=zbh Q 1 le_rfl (Quotient.out q).1 (Quotient.out q).2
  change P.faceCoeff (fun j=>((Quotient.out q).1 j,(⟨1,by omega⟩:Fin 2))) *f (fun j=>((Quotient.out q).1 j,(1:Fin 2)))=_
  rw[htop];simp only[f,if_pos hdet_top];rfl
 simp_rw[hbot_term,htop_term,sum_neg_distrib] at hid;dsimp only[zq]
 exact eq_of_sub_eq_zero (by linear_combination -hid)
lemma zag {p:ℕ} {V:Type*} [Fintype V] (F₀:V->Fin p->ℝ)
 (ω:Fin (p+1)->V) (hdet:(zd F₀ ω).det≠ 0)
 (hne_sol:∀ j:Fin (p+1),zw F₀ ω j≠ 0) :
 ∃ ε> 0,∀ F:V->Fin p->ℝ,(∀ v i,|F v i - F₀ v i|< ε)->(zd F ω).det≠ 0/\zh F ω=zh F₀ ω:=by
 have hcont_det:Continuous (fun F:V->Fin p->ℝ=>(zd F ω).det):=by
  refine Continuous.matrix_det (continuous_pi fun i=>continuous_pi fun j=>?_)
  cases i using Fin.cases with
  | zero=>exact continuous_const
  | succ r=>exact (continuous_apply r).comp (continuous_apply (ω j))
 have hcont_adj:Continuous (fun F:V->Fin p->ℝ=>(zd F ω).adjugate):=by
  refine continuous_pi fun i=>continuous_pi fun j=>?_
  simp only[Matrix.adjugate_apply]
  refine Continuous.matrix_det (continuous_pi fun a=>continuous_pi fun b=>?_)
  by_cases ha:a=j
  . subst ha
    simp only[Matrix.updateRow_self];exact continuous_const
  . simp only[Matrix.updateRow_ne ha]
    cases a using Fin.cases with
    | zero=>exact continuous_const
    | succ r=>exact (continuous_apply r).comp (continuous_apply (ω b))
 have hsol_formula:∀ F:V->Fin p->ℝ,(zd F ω).det≠ 0->
  zw F ω=fun j=>((zd F ω).det)⁻¹*(zd F ω).adjugate j 0:=by
  intro F hd;funext j
  simp only[zw,Matrix.inv_def,Matrix.mulVec,dotProduct,Matrix.smul_apply,
   Ring.inverse_eq_inv',Pi.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,
   sum_ite_eq',Finset.mem_univ,↓reduceIte]
 have hcont_sol:ContinuousAt (fun F:V->Fin p->ℝ=>zw F ω) F₀:=by
  have hcont_g:ContinuousAt (fun F:V->Fin p->ℝ =>
   fun j=>((zd F ω).det)⁻¹*(zd F ω).adjugate j 0) F₀:=by
   refine continuousAt_pi.mpr fun j=>ContinuousAt.mul (hcont_det.continuousAt.inv₀ hdet) ?_
   exact ((continuous_apply 0).comp ((continuous_apply j).comp hcont_adj)).continuousAt
  refine hcont_g.congr ?_
  have hopen:IsOpen {F:V->Fin p->ℝ | (zd F ω).det≠ 0} :=isOpen_ne.preimage hcont_det
  filter_upwards [hopen.mem_nhds hdet] with F hF
  exact (hsol_formula F hF).symm
 have hdet_open:∀ᶠ F in nhds F₀,
  (zd F ω).det≠ 0/\(0< (zd F ω).det ↔ 0< (zd F₀ ω).det):=by
  rcases lt_or_gt_of_ne hdet with hlt | hgt
  . filter_upwards [(isOpen_Iio.preimage hcont_det).mem_nhds hlt] with F hF
    exact ⟨hF.ne,⟨fun h=>(lt_asymm h hF).elim,fun h=>(lt_asymm h hlt).elim⟩⟩
  . filter_upwards [(isOpen_Ioi.preimage hcont_det).mem_nhds hgt] with F hF
    exact ⟨hF.ne',⟨fun _ => hgt,fun _ => hF⟩⟩
 have hsol_open:∀ j:Fin (p+1),∀ᶠ F in nhds F₀,(0< zw F ω j ↔ 0< zw F₀ ω j):=by
  intro j
  have hcj:ContinuousAt (fun F:V->Fin p->ℝ=>zw F ω j) F₀ :=(continuous_apply j).continuousAt.comp hcont_sol
  rcases lt_or_gt_of_ne (hne_sol j) with hlt | hgt
  . filter_upwards [hcj.preimage_mem_nhds (Iio_mem_nhds hlt)] with F hF
    exact ⟨fun h=>(lt_asymm h hF).elim,fun h=>(lt_asymm h hlt).elim⟩
  . filter_upwards [hcj.preimage_mem_nhds (Ioi_mem_nhds hgt)] with F hF
    exact ⟨fun _ => hgt,fun _ => hF⟩
 have hall:∀ᶠ F in nhds F₀,
  ((zd F ω).det≠ 0/\(0< (zd F ω).det ↔ 0< (zd F₀ ω).det)) ∧
  ∀ j:Fin (p+1),(0< zw F ω j ↔ 0< zw F₀ ω j) :=
  hdet_open.and (eventually_all.mpr hsol_open)
 obtain ⟨ε,hε,hball⟩:=Metric.eventually_nhds_iff.mp hall
 refine ⟨ε,hε,fun F hF=>?_⟩
 have hdist:dist F F₀< ε:=by
  rw[dist_pi_lt_iff hε];intro v;rw[dist_pi_lt_iff hε];intro i;simpa[Real.dist_eq] using hF v i
 obtain ⟨⟨hdetF,hsgn⟩,hsol⟩:=hball hdist
 refine ⟨hdetF,?_⟩
 by_cases hz:zx F₀ ω
 . have hz':zx F ω:=fun j=>(hsol j).mpr (hz j)
   simp only[zh,if_pos hz',if_pos hz]
   by_cases hp:0< (zd F₀ ω).det
   . rw[if_pos (hsgn.mpr hp),if_pos hp]
   . rw[if_neg (fun h=>hp (hsgn.mp h)),if_neg hp]
 . have hz':¬ zx F ω:=fun h=>hz (fun j=>(hsol j).mp (h j))
   simp only[zh,if_neg hz',if_neg hz]
noncomputable def qd (N:ℕ) (j:Fin (N+1)):ℝ :=-1+2*(j.val:ℝ)/(N:ℝ)
lemma zbm {N:ℕ}:qd N ⟨0,Nat.zero_lt_succ N⟩=-1:=by
 simp[qd]
lemma zdd {N:ℕ} (hN:1≤ N):qd N ⟨N,Nat.lt_succ_self N⟩=1:=by
 dsimp only[qd]
 have hN0:(N:ℝ)≠ 0:=Nat.cast_ne_zero.mpr (by omega)
 field_simp [hN0];ring
lemma qq {N:ℕ} (hN:1≤ N) (j:Fin (N+1)):qd N j∈Set.Icc (-1:ℝ) 1:=by
 have hNpos:(0:ℝ)< N:=Nat.cast_pos.mpr (by omega)
 have hjle:(j.val:ℝ)≤ N:=Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)
 refine ⟨?_,?_⟩
 . dsimp only[qd];have:0≤ 2*(j.val:ℝ)/(N:ℝ):=by positivity
   linarith
 . dsimp only[qd]
   have:2*(j.val:ℝ)/(N:ℝ)≤ 2:=by rw[div_le_iff₀ hNpos];linarith
   linarith
def zc1 {p:ℕ} [NeZero p] (g:ZMod p):(Fin p->ℝ) →ₗ[ℝ] (Fin p->ℝ) where
 toFun:=zl g
 map_add' _ _ := rfl
 map_smul' _ _ := rfl
lemma q1 {p d:ℕ} [NeZero p] (K:RelPseudo p d)
 (σ:Fin (d+1)->K.V) (hσ:σ∈K.top) (k:Fin (d+1))
 (g:ZMod p) (i j:Fin d) (h:K.act g (σ (k.succAbove i))=σ (k.succAbove j)) :
 g=0/\i=j:=by
 have ⟨hg,hij⟩:=K.top_orbit_disjoint hσ h;exact ⟨hg,Fin.succAbove_right_injective hij⟩
lemma zdj {p:ℕ} {V:Type*} (F₀:V->Fin p->ℝ) (ω:Fin (p+1)->V)
 (hno:∀ lam:Fin (p+1)->ℝ,(∀ k,0≤ lam k)->∑ k,lam k=1->∑ k,lam k•F₀ (ω k)≠ 0) :
 ∃ ε> 0,∀ F:V->Fin p->ℝ,(∀ v i,|F v i - F₀ v i|< ε)->(zd F ω).det≠ 0->¬ zx F ω:=by
 let Δ:Set (Fin (p+1)->ℝ):={lam | (∀ k,0≤ lam k)/\∑ k,lam k=1}
 have hΔ_sub:Δ⊆Set.pi Set.univ (fun _ : Fin (p+1)=>Set.Icc (0:ℝ) 1):=by
  intro lam ⟨hnn,hsum⟩ k _
  exact ⟨hnn k,by
   have:=single_le_sum (fun j _ => hnn j) (Finset.mem_univ k)
   linarith⟩
 have hΔ_closed:IsClosed Δ:=by
  have h1:IsClosed {lam:Fin (p+1)->ℝ | ∀ k,0≤ lam k}:=by
   rw[show {lam:Fin (p+1)->ℝ | ∀ k,0≤ lam k}=⋂ k,{lam | 0≤ lam k} by ext;simp]
   exact isClosed_iInter fun k=>isClosed_le continuous_const (continuous_apply k)
  have h2:IsClosed {lam:Fin (p+1)->ℝ | ∑ k,lam k=1} :=isClosed_eq (continuous_finsetSum Finset.univ fun k _ => continuous_apply k) continuous_const
  exact h1.inter h2
 have hΔ_comp:IsCompact Δ:=(isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hΔ_closed hΔ_sub
 have hΔ_ne:Δ.Nonempty:=⟨Pi.single 0 1,fun k=>by simp[Pi.single_apply];split_ifs <;> norm_num,by simp⟩
 let g:(Fin (p+1)->ℝ)->ℝ:=fun lam=>∑ i:Fin p,|∑ k:Fin (p+1),lam k*F₀ (ω k) i|
 have hg_cont:Continuous g :=
  continuous_finsetSum Finset.univ fun i _ =>
   (continuous_finsetSum Finset.univ fun k _ => (continuous_apply k).mul continuous_const).abs
 obtain ⟨lam₀,hlam0_mem,hlam0_min⟩:=hΔ_comp.exists_isMinOn hΔ_ne hg_cont.continuousOn
 have hg_pos:0< g lam₀:=by
  have hne:=hno lam₀ hlam0_mem.1 hlam0_mem.2
  obtain ⟨i₀,hi₀⟩:∃ i₀:Fin p,∑ k:Fin (p+1),lam₀ k*F₀ (ω k) i₀≠ 0:=by
   by_contra hall;push Not at hall
   apply hne;funext i
   simpa[Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hall i
  have hpos_i0:0< |∑ k:Fin (p+1),lam₀ k*F₀ (ω k) i₀|:=abs_pos.mpr hi₀
  exact lt_of_lt_of_le hpos_i0
   (single_le_sum (f:=fun i=>|∑ k,lam₀ k*F₀ (ω k) i|)
    (fun i _ => abs_nonneg _) (Finset.mem_univ i₀))
 refine ⟨g lam₀/((p:ℝ)+1),by positivity,fun F hF hdet hz=>?_⟩
 let lam:=zw F ω
 have hlam_mem:lam∈Δ:=⟨fun k=>(hz k).le,(qk F ω hdet).1⟩
 have hval:=(qk F ω hdet).2
 have hle_each:∀ i:Fin p,|∑ k:Fin (p+1),lam k*F₀ (ω k) i|< g lam₀/((p:ℝ)+1):=by
  intro i
  have hi0:∑ k:Fin (p+1),lam k*F (ω k) i=0:=by
   simpa[Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hval i
  have hrew:∑ k:Fin (p+1),lam k*F₀ (ω k) i =
   ∑ k:Fin (p+1),lam k*(F₀ (ω k) i - F (ω k) i):=by
   simp only[mul_sub,sum_sub_distrib,hi0,sub_zero]
  rw[hrew]
  calc |∑ k:Fin (p+1),lam k*(F₀ (ω k) i - F (ω k) i)|
      ≤ ∑ k:Fin (p+1),|lam k*(F₀ (ω k) i - F (ω k) i)|:=abs_sum_le_sum_abs _ _
    _ = ∑ k:Fin (p+1),lam k*|F (ω k) i - F₀ (ω k) i|:=sum_congr rfl fun k _ => by
          rw[abs_mul,abs_of_pos (hz k),abs_sub_comm]
    _ < ∑ k:Fin (p+1),lam k*(g lam₀/((p:ℝ)+1)) :=
          Finset.sum_lt_sum_of_nonempty univ_nonempty fun k _ =>
            mul_lt_mul_of_pos_left (hF (ω k) i) (hz k)
    _ = g lam₀/((p:ℝ)+1):=by rw[← sum_mul,hlam_mem.2,one_mul]
 have hg_lt:g lam< g lam₀:=by
  calc g lam=∑ i:Fin p,|∑ k:Fin (p+1),lam k*F₀ (ω k) i|:=rfl
    _ ≤ ∑ _ : Fin p,(g lam₀/((p:ℝ)+1)):=sum_le_sum fun i _ => (hle_each i).le
    _ = (p:ℝ)*(g lam₀/((p:ℝ)+1)):=by simp
    _ < ((p:ℝ)+1)*(g lam₀/((p:ℝ)+1)):=by
          have hdiv_pos:0< g lam₀/((p:ℝ)+1):=by positivity
          linarith
    _ = g lam₀:=mul_div_cancel₀ _ (by positivity)
 exact not_lt_of_ge (hlam0_min hlam_mem) hg_lt
def zt {m:ℕ} (r:Fin m) (k:Fin (m+1)):Fin m :=
 if h:k.val≤ r.val then ⟨k.val,by omega⟩ else ⟨k.val - 1,by omega⟩
lemma zb4 {V:Type*} {m N:ℕ} (s:Fin m->V) (t:Fin N) (r:Fin m) (k:Fin (m+1)) :
 (zc s t r k).1=s (zt r k):=by
 simp only[zc,zt];split_ifs <;> rfl
lemma q8 {V E:Type*} [AddCommGroup E] [Module ℝ E] {m N:ℕ}
 (s:Fin m->V) (t:Fin N) (r:Fin m) (lam:Fin (m+1)->ℝ) (f:V->E) :
 ∑ k:Fin (m+1),lam k•f (zc s t r k).1 =
 ∑ j:Fin m,(∑ k:Fin (m+1),if zt r k=j then lam k else 0)•f (s j):=by
 simp_rw[zb4,sum_smul,ite_smul,zero_smul];rw[sum_comm]
 refine sum_congr rfl fun k _ => by simp
lemma zbc {m:ℕ} (r j:Fin m) (lam:Fin (m+1)->ℝ) (hj:j.val< r.val) :
 (∑ k:Fin (m+1),if zt r k=j then lam k else 0)=lam j.castSucc:=by
 rw[sum_eq_single j.castSucc]
 . simp[zt,hj.le]
 . intro k _ hne;rw[if_neg];intro h
   apply hne;apply Fin.ext
   dsimp only[zt] at h;split_ifs at h with hk
   . have:=congrArg Fin.val h;dsimp at this;simp[Fin.val_castSucc,this]
   . have:=congrArg Fin.val h;dsimp at this;simp[Fin.val_castSucc];omega
 . intro h;exact (h (Finset.mem_univ _)).elim
lemma zbd {m:ℕ} (r:Fin m) (lam:Fin (m+1)->ℝ) :
 (∑ k:Fin (m+1),if zt r k=r then lam k else 0)=lam r.castSucc+lam r.succ:=by
 have hne:r.castSucc≠ r.succ:=fun h=>by have:=congrArg Fin.val h;simp at this
 rw[← sum_subset (Finset.subset_univ ({r.castSucc,r.succ}:Finset (Fin (m+1))))]
 . rw[sum_pair hne]
   have h1:zt r r.castSucc=r:=Fin.ext (by simp[zt])
   have h2:zt r r.succ=r:=Fin.ext (by simp[zt])
   rw[if_pos h1,if_pos h2]
 . intro k _ hnot
   simp only[Finset.mem_insert,Finset.mem_singleton,not_or] at hnot;rw[if_neg];intro h;dsimp only[zt] at h;split_ifs at h with hk
   . exact hnot.1 (Fin.ext (by have:=congrArg Fin.val h;dsimp at this;simp[Fin.val_castSucc,this]))
   . exact hnot.2 (Fin.ext (by have:=congrArg Fin.val h;dsimp at this;simp[Fin.val_succ];omega))
lemma zcy {m:ℕ} (r j:Fin m) (lam:Fin (m+1)->ℝ) (hj:r.val< j.val) :
 (∑ k:Fin (m+1),if zt r k=j then lam k else 0)=lam j.succ:=by
 rw[sum_eq_single j.succ]
 . simp only[zt,Fin.val_succ,show ¬ j.val+1≤ r.val by omega,↓reduceDIte,Nat.add_sub_cancel,Fin.eta,↓reduceIte]
 . intro k _ hne;rw[if_neg];intro h
   apply hne;apply Fin.ext
   dsimp only[zt] at h;split_ifs at h with hk
   . have:=congrArg Fin.val h;dsimp at this;simp[Fin.val_succ];omega
   . have:=congrArg Fin.val h;dsimp at this;simp[Fin.val_succ];omega
 . intro h;exact (h (Finset.mem_univ _)).elim
set_option maxHeartbeats 600000 in
lemma zbi {q:ℕ} (hp:(q+1).Prime) (m N:ℕ) (hN:1≤ N) :
 let K₀:=wh q hp
 let hclosed:∀ τ,¬ K₀.isBdry τ:=fun _ h=>h
 let Q:=zo (zr K₀ hclosed m) N hN
 ∃ F:Q.V->Fin (q+1)->ℝ,
  (∀ g v,F (Q.act g v)=zl g (F v)) ∧
  (∀ ω∈Q.top,(zd F ω).det≠ 0) ∧
  (∀ ω∈Q.top,∀ k:Fin (q+2),(qv F (fun j=>ω (k.succAbove j))).det≠ 0) ∧
  (∀ w i,F (w,⟨0,Nat.zero_lt_succ N⟩) i< 0) ∧
  (∀ w i,0< F (w,⟨N,Nat.lt_succ_self N⟩) i) ∧
  zq Q F≠ 0:=by
 classical
 let _ : Fact (q+1).Prime:=⟨hp⟩;let K₀:=wh q hp
 let hclosed:∀ τ,¬ K₀.isBdry τ:=fun _ h=>h
 let K:=zr K₀ hclosed m;let Q:=zo K N hN;have hq1:2≤ q+1:=hp.two_le
 have hq_pos:0< q:=by omega
 have hN_pos:(0:ℝ)< N:=Nat.cast_pos.mpr (by omega)
 let v₀:Fin (q+1)->ℝ:=fun _ => ((q+1:ℕ):ℝ)⁻¹
 have hv0_pos:∀ j:Fin (q+1),0< v₀ j:=fun _ => by dsimp[v₀];positivity
 have hv0_sum:∑ j:Fin (q+1),v₀ j=1:=by
  simp only[v₀,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q))
 let μ:Fin (q+1)->ℝ:=qe q v₀ m;have hμ_pos:∀ j:Fin (q+1),0< μ j:=zc4 q m hv0_pos;have hμ_sum:∑ j:Fin (q+1),μ j=1:=(zb6 q m v₀).trans hv0_sum
 let c:Fin q->ℝ:=fun r=>μ r.succ/μ 0
 have hc_pos:∀ r:Fin q,0< c r:=fun r=>div_pos (hμ_pos r.succ) (hμ_pos 0)
 have h1c_eq:1+∑ r:Fin q,c r=(μ 0)⁻¹:=by
  have h0:=(hμ_pos 0).ne'
  have hsp:μ 0+∑ r:Fin q,μ r.succ=1:=by rw[← Fin.sum_univ_succ,hμ_sum]
  calc 1+∑ r:Fin q,c r=(μ 0+∑ r:Fin q,μ r.succ)/μ 0:=by
        simp only[c,← Finset.sum_div,add_div,div_self h0]
    _ = 1/μ 0:=by rw[hsp]
    _ = (μ 0)⁻¹:=one_div _
 let pos0:K₀.V->Fin (q+1)->ℝ:=zs c;let τ_sd:K.V->Fin (q+1)->ℝ:=qx K₀ hclosed pos0 m
 have hτ_eq:∀ (g:ZMod (q+1)) (w:K.V),τ_sd (K.act g w)=zl g (τ_sd w):=by
  intro g w
  have hbase:∀ (g:ZMod (q+1)) (v:K₀.V),
   pos0 (K₀.act g v)=zc1 g (pos0 v):=fun g v=>by
   have h1:=zav c (zi (q+1) g) v;exact h1
  exact wr K₀ hclosed zc1 pos0 hbase m g w
 have hτ_sum0:∀ w:K.V,∑ i:Fin (q+1),τ_sd w i=0:=fun w=>by
  dsimp only[τ_sd];rw[qa K₀ hclosed pos0 m w];simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul];rw[sum_comm]
  refine sum_eq_zero fun u _ => ?_
  rw[← mul_sum];have h0:∑ i:Fin (q+1),pos0 u i=0:=zbn c u;rw[h0,mul_zero]
 let B:ℝ:=1+∑ w:K.V,∑ i:Fin (q+1),|τ_sd w i|
 have hB_pos:0< B:=by
  have:0≤ ∑ w:K.V,∑ i:Fin (q+1),|τ_sd w i| :=sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  linarith
 let δ₀:ℝ:=(4*((q+1:ℕ):ℝ)*(N:ℝ)*B)⁻¹
 have hδ0_pos:0< δ₀:=by positivity
 have hτ_bd:∀ (w:K.V) (i:Fin (q+1)),|δ₀*τ_sd w i|< 1/(2*((q+1:ℕ):ℝ)*(N:ℝ)):=by
  intro w i
  have hleB:|τ_sd w i|< B:=by
   have h1:|τ_sd w i|≤ ∑ j:Fin (q+1),|τ_sd w j| :=single_le_sum (f:=fun j=>|τ_sd w j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
   have h2:∑ j:Fin (q+1),|τ_sd w j|≤ ∑ u:K.V,∑ j:Fin (q+1),|τ_sd u j| :=
    single_le_sum (f:=fun u=>∑ j,|τ_sd u j|)
     (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ w)
   linarith
  rw[abs_mul,abs_of_pos hδ0_pos]
  calc δ₀*|τ_sd w i|< δ₀*B:=mul_lt_mul_of_pos_left hleB hδ0_pos
    _ = 1/(4*((q+1:ℕ):ℝ)*(N:ℝ)):=by
          dsimp only[δ₀];field_simp [hB_pos.ne']
    _ < 1/(2*((q+1:ℕ):ℝ)*(N:ℝ)):=by
          apply one_div_lt_one_div_of_lt (by positivity)
          have:(0:ℝ)< ((q+1:ℕ):ℝ)*(N:ℝ):=by positivity
          linarith
 let yStar:ℝ:=-1+1/(((q+1:ℕ):ℝ)*(N:ℝ))
 let T₀:Q.V->Fin (q+1)->ℝ:=fun x i=>δ₀*τ_sd x.1 i+(qd N x.2 - yStar)
 have hT0_eq:∀ (g:ZMod (q+1)) (x:Q.V),T₀ (Q.act g x)=zl g (T₀ x):=fun g x=>by
  funext i;change δ₀*τ_sd (K.act g x.1) i+(qd N x.2 - yStar)=_;rw[hτ_eq g x.1];rfl
 have hT0_neg:∀ (w:K.V) (i:Fin (q+1)),
  T₀ (w,⟨0,Nat.zero_lt_succ N⟩) i< -1/(2*((q+1:ℕ):ℝ)*(N:ℝ)):=by
  intro w i;have hbd:=(abs_lt.mp (hτ_bd w i)).2
  have hdiff:qd N ⟨0,Nat.zero_lt_succ N⟩ - yStar=-(1/(((q+1:ℕ):ℝ)*(N:ℝ))):=by
   rw[zbm];dsimp only[yStar];ring
  dsimp only[T₀];rw[hdiff,neg_div]
  have h2:1/(((q+1:ℕ):ℝ)*(N:ℝ))=2*(1/(2*((q+1:ℕ):ℝ)*(N:ℝ))):=by ring
  linarith
 have hT0_pos:∀ (w:K.V) (i:Fin (q+1)),
  1< T₀ (w,⟨N,Nat.lt_succ_self N⟩) i:=by
  intro w i;have hbd:=(abs_lt.mp (hτ_bd w i)).1
  have hdiff:qd N ⟨N,Nat.lt_succ_self N⟩ - yStar=2 - 1/(((q+1:ℕ):ℝ)*(N:ℝ)):=by
   rw[zdd hN];dsimp only[yStar];ring
  dsimp only[T₀];rw[hdiff]
  have hle1:1/(((q+1:ℕ):ℝ)*(N:ℝ))≤ 1/2:=by
   rw[one_div_le_one_div (by positivity) (by norm_num)]
   have h1:(2:ℝ)≤ ((q+1:ℕ):ℝ):=by exact_mod_cast hq1
   have h2:(1:ℝ)≤ (N:ℝ):=by exact_mod_cast hN
   nlinarith
  have hhalf:1/(2*((q+1:ℕ):ℝ)*(N:ℝ))=(1/2)*(1/(((q+1:ℕ):ℝ)*(N:ℝ))):=by ring
  linarith
 let σOf:Equiv.Perm (Fin (q+1))->(Fin (q+1)->K₀.V) :=fun π=>(zu π (ze (q+1))).v
 have hσOf_mem:∀ π:Equiv.Perm (Fin (q+1)),σOf π∈K₀.top:=fun π =>
  Finset.mem_image.mpr ⟨zu π (ze (q+1)),Finset.mem_univ _,rfl⟩
 let sOf:Equiv.Perm (Fin (q+1))->(Fin (q+1)->K.V) :=fun π=>(wo K₀ hclosed m (σOf π) (hσOf_mem π)).1
 have hsOf_mem:∀ π,sOf π∈K.top:=fun π=>(wo K₀ hclosed m (σOf π) (hσOf_mem π)).2
 let t0:Fin N:=⟨0,by omega⟩
 let ωOf:Equiv.Perm (Fin (q+1))->(Fin (q+2)->Q.V) :=fun π=>zc (sOf π) t0 (Fin.last q)
 have hωOf_mem:∀ π,ωOf π∈Q.top:=fun π =>
  Finset.mem_image.mpr ⟨(⟨sOf π,hsOf_mem π⟩,t0,Fin.last q),Finset.mem_univ _,rfl⟩
 let lamStar:Fin (q+2)->ℝ:=fun k =>
  if k.val< q then ((q+1:ℕ):ℝ)⁻¹ else (2*((q+1:ℕ):ℝ))⁻¹
 have hlamStar_pos:∀ k:Fin (q+2),0< lamStar k:=fun k=>by
  dsimp only[lamStar];split_ifs <;> positivity
 have hlamStar_sum:∑ k:Fin (q+2),lamStar k=1:=by
  rw[Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  have h1:∑ i:Fin q,lamStar i.castSucc.castSucc=(q:ℝ)*((q+1:ℕ):ℝ)⁻¹:=by
   have:∀ i:Fin q,lamStar i.castSucc.castSucc=((q+1:ℕ):ℝ)⁻¹:=fun i=>by
    dsimp only[lamStar];simp only[Fin.val_castSucc];rw[if_pos i.isLt]
   simp[this]
  have h2:lamStar (Fin.last q).castSucc=(2*((q+1:ℕ):ℝ))⁻¹:=by
   dsimp only[lamStar];rw[if_neg (by simp)]
  have h3:lamStar (Fin.last (q+1))=(2*((q+1:ℕ):ℝ))⁻¹:=by
   dsimp only[lamStar];rw[if_neg (by simp)]
  rw[h1,h2,h3];have hne:((q+1:ℕ):ℝ)≠ 0:=Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q);push_cast at hne ⊢
  field_simp [hne];ring
 have hT0_zero_iff:∀ ω∈Q.top,∀ lam:Fin (q+2)->ℝ,
  (∀ k,0≤ lam k)->(∑ k,lam k=1)->
  (∑ k:Fin (q+2),lam k•T₀ (ω k)=0 ↔
   ∃ π:Equiv.Perm (Fin (q+1)),ω=ωOf π/\lam=lamStar):=by
  intro ω hω lam hlam_nn hlam_sum;obtain ⟨⟨⟨s,hs⟩,t,r⟩,_,rfl⟩:=Finset.mem_image.mp hω
  let α:Fin (q+1)->ℝ:=fun j=>∑ k:Fin (q+2),if zt r k=j then lam k else 0
  have hα_nn:∀ j:Fin (q+1),0≤ α j:=fun j =>
   sum_nonneg fun k _ => by split_ifs;exact hlam_nn k;exact le_rfl
  have hα_sum:∑ j:Fin (q+1),α j=1:=by
   have h:=q8 (E:=ℝ) s t r lam (fun _ => (1:ℝ))
   simp only[smul_eq_mul,mul_one] at h;exact h.symm.trans hlam_sum
  have hy_sum:∑ k:Fin (q+2),lam k*(qd N (zc s t r k).2 - yStar) =
   (2/(N:ℝ))*((t.val:ℝ)+(∑ k∈Finset.univ.filter (fun k:Fin (q+2)=>r.val< k.val),lam k) -
    1/(2*((q+1:ℕ):ℝ))):=by
   have h1:∀ k:Fin (q+2),qd N (zc s t r k).2 - yStar =
    (2/(N:ℝ))*((t.val:ℝ)+(if r.val< k.val then (1:ℝ) else 0) -
     1/(2*((q+1:ℕ):ℝ))):=fun k=>by
    simp only[zc,qd,yStar]
    split_ifs with hle hlt
    . omega
    . have hne:(N:ℝ)≠ 0:=hN_pos.ne'
      field_simp [hne];ring
    . push_cast
      have hne:(N:ℝ)≠ 0:=hN_pos.ne'
      field_simp [hne];ring
    . omega
   simp_rw[h1]
   calc ∑ k:Fin (q+2),lam k*((2/(N:ℝ))*((t.val:ℝ)+(if r.val< k.val then (1:ℝ) else 0) -
           1/(2*((q+1:ℕ):ℝ))))
       = (2/(N:ℝ))*∑ k:Fin (q+2),lam k*((t.val:ℝ)+(if r.val< k.val then (1:ℝ) else 0) -
           1/(2*((q+1:ℕ):ℝ))):=by
           rw[mul_sum];refine sum_congr rfl fun k _ => by ring
     _ = _ := by
           congr 1
           simp only[mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,hlam_sum,one_mul,mul_ite,mul_one,mul_zero,sum_filter]
  constructor
  . intro hzero
    have hy0:∑ k:Fin (q+2),lam k*(qd N (zc s t r k).2 - yStar)=0:=by
     have htot:∑ i:Fin (q+1),(∑ k:Fin (q+2),lam k•T₀ (zc s t r k)) i=0:=by
      rw[hzero];simp
     simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,T₀,mul_add,sum_add_distrib] at htot
     have hτ0:∑ i:Fin (q+1),∑ k:Fin (q+2),lam k*(δ₀*τ_sd (zc s t r k).1 i)=0:=by
      rw[sum_comm]
      refine sum_eq_zero fun k _ => ?_
      simp_rw[← mul_assoc,← mul_sum,hτ_sum0,mul_zero]
     rw[hτ0,zero_add,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at htot;exact (mul_eq_zero.mp htot).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q))
    have hτ_zero:∑ j:Fin (q+1),α j•τ_sd (s j)=0:=by
     dsimp only[α];rw[← q8 s t r lam τ_sd];funext i;have hi:=congrFun hzero i;simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,T₀,mul_add,sum_add_distrib,hy0,add_zero] at hi
     have hmul:δ₀*∑ k:Fin (q+2),lam k*τ_sd (zc s t r k).1 i=0:=by
      rw[mul_sum];convert hi using 2 with k;ring
     simpa[Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using (mul_eq_zero.mp hmul).resolve_left hδ0_pos.ne'
    obtain ⟨σ,hσ,hsupp⟩:=qm K₀ hclosed m s hs;obtain ⟨σ_ch,_,hσ_eq⟩:=Finset.mem_image.mp hσ
    let wt:Fin (q+1)->ℝ:=fun i=>∑ j:Fin (q+1),α j*zv K₀ hclosed m (s j) (σ i)
    have hwt_nn:∀ i,0≤ wt i:=fun i =>
     sum_nonneg fun j _ => mul_nonneg (hα_nn j) (zax K₀ hclosed m (s j) (σ i))
    have hwt_u:∀ u:K₀.V,∑ j:Fin (q+1),α j*zv K₀ hclosed m (s j) u =
     ∑ i:Fin (q+1),if u=σ i then wt i else 0:=by
     intro u
     by_cases hu:u∈Set.range σ
     . obtain ⟨i₀,rfl⟩:=hu
       symm;rw[sum_eq_single i₀]
       . simp[wt]
       . intro i _ hne;rw[if_neg (fun h=>hne (K₀.top_inj hσ h.symm))]
       . intro h;exact (h (Finset.mem_univ _)).elim
     . have h0:∀ j:Fin (q+1),zv K₀ hclosed m (s j) u=0:=fun j=>by
        by_contra hne;exact hu (hsupp j u hne)
       simp only[h0,mul_zero,Finset.sum_const_zero]
       refine (sum_eq_zero fun i _ => if_neg (fun h=>hu ⟨i,h.symm⟩)).symm
    have hwt_sum:∑ i:Fin (q+1),wt i=1:=by
     calc ∑ i:Fin (q+1),wt i
         = ∑ u:K₀.V,∑ i:Fin (q+1),if u=σ i then wt i else 0:=by
             symm;rw[sum_comm];simp
       _ = ∑ u:K₀.V,∑ j:Fin (q+1),α j*zv K₀ hclosed m (s j) u :=
             sum_congr rfl fun u _ => (hwt_u u).symm
       _ = ∑ j:Fin (q+1),α j*∑ u:K₀.V,zv K₀ hclosed m (s j) u:=by
             rw[sum_comm];refine sum_congr rfl fun j _ => (mul_sum _ _ _).symm
       _ = 1:=by simp_rw[zao,mul_one];exact hα_sum
    have hwt_tau:∑ i:Fin (q+1),wt i•zs c (σ_ch.v i)=0:=by
     have h1:∑ i:Fin (q+1),wt i•pos0 (σ i)=∑ j:Fin (q+1),α j•τ_sd (s j):=by
      dsimp only[τ_sd];simp_rw[qa K₀ hclosed pos0 m,smul_sum,smul_smul];rw[sum_comm]
      calc ∑ i:Fin (q+1),wt i•pos0 (σ i)
          = ∑ u:K₀.V,(∑ i:Fin (q+1),if u=σ i then wt i else 0)•pos0 u:=by
              simp_rw[sum_smul,ite_smul,zero_smul];rw[sum_comm];simp
        _ = ∑ u:K₀.V,(∑ j:Fin (q+1),α j*zv K₀ hclosed m (s j) u)•pos0 u :=
              sum_congr rfl fun u _ => by rw[hwt_u u]
        _ = ∑ u:K₀.V,∑ j:Fin (q+1),(α j*zv K₀ hclosed m (s j) u)•pos0 u :=
              sum_congr rfl fun u _ => by rw[sum_smul]
     have hσ_v:σ=σ_ch.v:=hσ_eq.symm;change ∑ i:Fin (q+1),wt i•pos0 (σ_ch.v i)=0;rw[← hσ_v,h1,hτ_zero]
    obtain ⟨⟨π,hπ⟩,hwt0,hwt_succ⟩:=(zbt hq1 c hc_pos σ_ch wt hwt_nn hwt_sum).mp hwt_tau
    have hwt_eq_μ:wt=μ:=by
     funext i
     cases i using Fin.cases with
     | zero =>
      have h0':wt 0=(1+∑ r:Fin q,c r)⁻¹:=hwt0;rw[h0',h1c_eq,inv_inv]
     | succ r =>
      have hs':wt r.succ=c r/(1+∑ s:Fin q,c s):=hwt_succ r;rw[hs',h1c_eq,div_inv_eq_mul];dsimp only[c];exact div_mul_cancel₀ _ (hμ_pos 0).ne'
    have hσ_eq_π:σ=σOf π:=by rw[← hσ_eq,hπ]
    have hpush:∀ u:K₀.V,∑ j:Fin (q+1),α j*zv K₀ hclosed m (s j) u =
     ∑ i:Fin (q+1),if u=σOf π i then qe q v₀ m i else 0:=fun u=>by
     rw[hwt_u u,hwt_eq_μ,hσ_eq_π]
    obtain ⟨hs_eq,hα_eq⟩:=(wp K₀ hclosed m (σOf π) (hσOf_mem π)
     v₀ hv0_pos hv0_sum s hs α hα_nn hα_sum).mp hpush
    rw[hy_sum] at hy0
    have hyeq:(t.val:ℝ)+(∑ k∈Finset.univ.filter (fun k:Fin (q+2)=>r.val< k.val),lam k) =
     1/(2*((q+1:ℕ):ℝ)):=by
     have h2N:(2/(N:ℝ))≠ 0:=by positivity
     linarith [(mul_eq_zero.mp hy0).resolve_left h2N]
    have htail_nn:0≤ ∑ k∈Finset.univ.filter (fun k:Fin (q+2)=>r.val< k.val),lam k :=sum_nonneg fun k _ => hlam_nn k
    have ht_val:t.val=0:=by
     by_contra ht0
     have h1:(1:ℝ)≤ (t.val:ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht0
     have h2:1/(2*((q+1:ℕ):ℝ))< 1:=by
      rw[div_lt_one (by positivity)];norm_cast;omega
     linarith
    have ht_eq:t=⟨0,by omega⟩:=Fin.ext ht_val
    have htail_eq:∑ k∈Finset.univ.filter (fun k:Fin (q+2)=>r.val< k.val),lam k =
     1/(2*((q+1:ℕ):ℝ)):=by
     rw[ht_val,Nat.cast_zero,zero_add] at hyeq;exact hyeq
    have hr_val:r.val=q:=by
     by_contra hrq
     have hr_lt:r.val< q:=Nat.lt_of_le_of_ne (Nat.le_of_lt_succ r.isLt) hrq
     have hlast_in:(Fin.last (q+1))∈Finset.univ.filter (fun k:Fin (q+2)=>r.val< k.val) :=mem_filter.mpr ⟨Finset.mem_univ _,by simp[Fin.last];omega⟩
     have hlast_le:=single_le_sum (f:=lam) (fun k _ => hlam_nn k) hlast_in
     have hα_last:α (Fin.last q)=lam (Fin.last (q+1)):=by
      have h:=zcy r (Fin.last q) lam (by simpa[Fin.last] using hr_lt)
      exact h
     have hval_last:lam (Fin.last (q+1))=((q+1:ℕ):ℝ)⁻¹:=by
      rw[← hα_last,hα_eq]
     have hgt:1/(2*((q+1:ℕ):ℝ))< ((q+1:ℕ):ℝ)⁻¹:=by
      rw[one_div,inv_lt_inv₀ (by positivity) (by positivity)]
      have:(0:ℝ)< ((q+1:ℕ):ℝ):=by positivity
      linarith
     linarith
    have hr_eq:r=Fin.last q:=Fin.ext hr_val
    have hlam_last:lam (Fin.last (q+1))=(2*((q+1:ℕ):ℝ))⁻¹:=by
     have hfilt:Finset.univ.filter (fun k:Fin (q+2)=>r.val< k.val)={Fin.last (q+1)}:=by
      ext k;simp only[mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,hr_val]
      constructor
      . intro hk;exact Fin.ext (by have:=k.isLt;change k.val=q+1;omega)
      . rintro rfl;simp[Fin.last]
     rw[hfilt,Finset.sum_singleton,one_div] at htail_eq;exact htail_eq
    refine ⟨π,?_,?_⟩
    . change zc s t r=ωOf π
      rw[hs_eq,ht_eq,hr_eq]
    . funext k
      dsimp only[lamStar]
      by_cases hk:k.val< q
      . rw[if_pos hk]
        have h1:=congrFun hα_eq ⟨k.val,by omega⟩
        dsimp only[α,v₀] at h1
        rw[zbc r ⟨k.val,by omega⟩ lam (by change k.val< r.val;omega)] at h1
        exact h1
      . rw[if_neg hk]
        by_cases hk2:k.val=q
        . have h1:=congrFun hα_eq r
          dsimp only[α,v₀] at h1;rw[zbd r lam] at h1
          have hk_eq:k=r.castSucc:=Fin.ext (by simp[hr_val,hk2])
          have hk1_eq:r.succ=Fin.last (q+1):=Fin.ext (by simp[hr_val,Fin.last])
          rw[hk_eq];rw[hk1_eq,hlam_last] at h1;have hne:((q+1:ℕ):ℝ)≠ 0:=Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
          have hhalf:((q+1:ℕ):ℝ)⁻¹ - (2*((q+1:ℕ):ℝ))⁻¹=(2*((q+1:ℕ):ℝ))⁻¹:=by
           field_simp [hne];ring
          linarith
        . have hkl:k=Fin.last (q+1):=Fin.ext (by have:=k.isLt;change k.val=q+1;omega)
          rw[hkl,hlam_last]
  . rintro ⟨π,hω_eq,rfl⟩
    obtain ⟨hs_eq,ht_eq,hr_eq⟩:=wi hω_eq;subst hs_eq ht_eq hr_eq
    have hα_eq:α=v₀:=by
     funext j
     by_cases hj:j.val< q
     . rw[show α j=lamStar j.castSucc from zbc (Fin.last q) j lamStar (by simpa using hj)]
       dsimp only[lamStar,v₀];simp only[Fin.val_castSucc,if_pos hj]
     . have hjq:j=Fin.last q:=Fin.ext (by have:=j.isLt;change j.val=q;omega)
       subst hjq
       rw[show α (Fin.last q)=lamStar (Fin.last q).castSucc+lamStar (Fin.last q).succ from
        zbd (Fin.last q) lamStar]
       dsimp only[lamStar,v₀]
       rw[if_neg (by simp),if_neg (by simp)]
       have hne:((q+1:ℕ):ℝ)≠ 0:=Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
       field_simp [hne];ring
    have htail_eq:∑ k∈Finset.univ.filter (fun k:Fin (q+2)=>(Fin.last q).val< k.val),lamStar k =
     1/(2*((q+1:ℕ):ℝ)):=by
     have hfilt:Finset.univ.filter (fun k:Fin (q+2)=>(Fin.last q).val< k.val)={Fin.last (q+1)}:=by
      ext k;simp only[mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,Fin.val_last]
      exact ⟨fun hk=>Fin.ext (by have:=k.isLt;change k.val=q+1;omega),fun h=>by subst h;simp[Fin.last]⟩
     rw[hfilt,Finset.sum_singleton]
     dsimp only[lamStar];rw[if_neg (by simp),one_div]
    have hy0:∑ k:Fin (q+2),lamStar k*(qd N (zc (sOf π) t0 (Fin.last q) k).2 - yStar)=0:=by
     rw[hy_sum,htail_eq];simp[t0]
    have hτ0:∑ j:Fin (q+1),v₀ j•τ_sd (sOf π j)=0:=by
     have hpush:=qc K₀ hclosed m (σOf π) (hσOf_mem π) v₀;dsimp only[τ_sd];simp_rw[qa K₀ hclosed pos0 m,smul_sum,smul_smul];rw[sum_comm]
     have hrew:∀ u:K₀.V,(∑ j:Fin (q+1),(v₀ j*zv K₀ hclosed m (sOf π j) u)•pos0 u) =
      (∑ i:Fin (q+1),if u=σOf π i then μ i else 0)•pos0 u:=fun u=>by
      rw[← sum_smul]
      congr 1
      exact hpush u
     simp_rw[hrew,sum_smul,ite_smul,zero_smul];rw[sum_comm];simp only[sum_ite_eq',Finset.mem_univ,↓reduceIte]
     have h1:=(zbt hq1 c hc_pos (zu π (ze (q+1))) μ
      (fun i=>(hμ_pos i).le) hμ_sum).mpr ⟨⟨π,rfl⟩,
      by change μ 0=(1+∑ r:Fin q,c r)⁻¹;rw[h1c_eq,inv_inv],
      fun r=>by change μ r.succ=c r/(1+∑ s:Fin q,c s);rw[h1c_eq,div_inv_eq_mul];dsimp only[c];exact (div_mul_cancel₀ _ (hμ_pos 0).ne').symm⟩
     exact h1
    funext i;simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,T₀,mul_add,sum_add_distrib,hy0,add_zero]
    have h2:=congrFun ((q8 (sOf π) t0 (Fin.last q) lamStar τ_sd).trans (by
     have hrew:∑ j:Fin (q+1),(∑ k:Fin (q+2),if zt (Fin.last q) k=j then lamStar k else 0)•τ_sd (sOf π j) =∑ j:Fin (q+1),α j•τ_sd (sOf π j):=rfl
     rw[hrew,hα_eq,hτ0])) i
    simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h2
    calc ∑ k:Fin (q+2),lamStar k*(δ₀*τ_sd (zc (sOf π) t0 (Fin.last q) k).1 i)
        = δ₀*∑ k:Fin (q+2),lamStar k*τ_sd (zc (sOf π) t0 (Fin.last q) k).1 i:=by
            rw[mul_sum];refine sum_congr rfl fun k _ => by ring
      _ = δ₀*0:=by rw[h2]
      _ = 0:=mul_zero _
 have hτ_perm:∀ (π:Equiv.Perm (Fin (q+1))) (j:Fin (q+1)),
  τ_sd (sOf π j)=zz π (τ_sd (sOf 1 j)):=by
  intro π j;have hpush_π:=qc K₀ hclosed m (σOf π) (hσOf_mem π) (Pi.single j 1);have hpush_1:=qc K₀ hclosed m (σOf 1) (hσOf_mem 1) (Pi.single j 1)
  have heval:∀ (ρ:Equiv.Perm (Fin (q+1))),
   τ_sd (sOf ρ j)=∑ i:Fin (q+1),qe q (Pi.single j 1) m i•zs c (σOf ρ i):=by
   intro ρ
   rw[show τ_sd (sOf ρ j)=∑ u:K₀.V,zv K₀ hclosed m (sOf ρ j) u•zs c u from
    qa K₀ hclosed (zs c) m (sOf ρ j)]
   have hb:∀ u:K₀.V,zv K₀ hclosed m (sOf ρ j) u =
    ∑ i:Fin (q+1),if u=σOf ρ i then qe q (Pi.single j 1) m i else 0:=fun u=>by
    have h:=qc K₀ hclosed m (σOf ρ) (hσOf_mem ρ) (Pi.single j 1) u;simpa[Pi.single_apply] using h
   simp_rw[hb,sum_smul,ite_smul,zero_smul];rw[sum_comm];simp
  rw[heval π,heval 1,zbb]
  refine sum_congr rfl fun i _ => ?_
  rw[za3]
  congr 1
  have hσ:σOf π i=permAct π (σOf 1 i):=by
   change permAct π ((ze (q+1)).v i)=permAct π (permAct 1 ((ze (q+1)).v i));simp[permAct]
  rw[hσ,zav]
 have hdet_pi:∀ π:Equiv.Perm (Fin (q+1)),
  (zd T₀ (ωOf π)).det=(Equiv.Perm.sign π:ℝ)*(zd T₀ (ωOf 1)).det:=by
  intro π
  have hmat:zd T₀ (ωOf π)=(zd T₀ (ωOf 1)).submatrix (zaj π.symm) id:=by
   ext i k
   cases i using Fin.cases with
   | zero=>simp[zd,zcd]
   | succ r =>
    simp only[zd,Fin.cases_succ,Matrix.submatrix_apply,id_eq,zce,T₀]
    have hfst:∀ (ρ:Equiv.Perm (Fin (q+1))),(ωOf ρ k).1 =
     sOf ρ (if h:k.val≤ q then ⟨k.val,by omega⟩ else Fin.last q):=fun ρ=>by
     simp only[ωOf,zc,Fin.val_last]
     split_ifs with hk
     . rfl
     . dsimp only;congr 1
       apply Fin.ext
       have hk1:k.val=q+1:=by have:=k.isLt;omega
       change k.val - 1=q;omega
    have hsnd:(ωOf π k).2=(ωOf 1 k).2:=by
     simp only[ωOf,zc,Fin.val_last];split_ifs <;> rfl
    rw[hfst π,hfst 1,hsnd,hτ_perm π];rfl
  rw[hmat,Matrix.det_permute,zcf]
  have hs:Equiv.Perm.sign π.symm=Equiv.Perm.sign π:=by
   change Equiv.Perm.sign π⁻¹=_;rw[map_inv];exact Int.units_inv_eq_self _
  rw[hs]
 have hdet_one:(zd T₀ (ωOf 1)).det≠ 0:=by
  intro hdet0;obtain ⟨δ,hδ_ne,hδ_mv⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hδ_sum:∑ k:Fin (q+2),δ k=0:=by
   simpa[Matrix.mulVec,dotProduct,zd] using congrFun hδ_mv 0
  have hδ_val:∑ k:Fin (q+2),δ k•T₀ (ωOf 1 k)=0:=by
   funext i;have hi:=congrFun hδ_mv i.succ;simp only[Matrix.mulVec,dotProduct,zd,Fin.cases_succ,Pi.zero_apply] at hi;simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
   convert hi using 2 with k;exact mul_comm _ _
  have hδ_last:δ (Fin.last (q+1))=0:=by
   have htot:∑ i:Fin (q+1),(∑ k:Fin (q+2),δ k•T₀ (ωOf 1 k)) i=0:=by rw[hδ_val];simp
   simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,T₀,mul_add,sum_add_distrib] at htot
   have hτ0:∑ i:Fin (q+1),∑ k:Fin (q+2),δ k*(δ₀*τ_sd (ωOf 1 k).1 i)=0:=by
    rw[sum_comm]
    refine sum_eq_zero fun k _ => ?_
    simp_rw[← mul_assoc,← mul_sum,hτ_sum0,mul_zero]
   rw[hτ0,zero_add,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at htot;have hy0:∑ k:Fin (q+2),δ k*(qd N (ωOf 1 k).2 - yStar)=0 :=(mul_eq_zero.mp htot).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q))
   have hy_diff:∑ k:Fin (q+2),δ k*(qd N (ωOf 1 k).2 - yStar) =
    (2/(N:ℝ))*δ (Fin.last (q+1)):=by
    rw[Fin.sum_univ_castSucc]
    have hcast:∀ j:Fin (q+1),qd N (ωOf 1 j.castSucc).2 - yStar =
     -1/(((q+1:ℕ):ℝ)*(N:ℝ)):=fun j=>by
     have hjle:j.castSucc.val≤ (Fin.last q).val:=Nat.le_of_lt_succ j.isLt
     have h2:(ωOf 1 j.castSucc).2=⟨0,Nat.zero_lt_succ N⟩:=by
      simp only[ωOf,zc,t0,dif_pos hjle]
     rw[h2,zbm];dsimp only[yStar];ring
    have hlast:qd N (ωOf 1 (Fin.last (q+1))).2 - yStar =
     2/(N:ℝ) - 1/(((q+1:ℕ):ℝ)*(N:ℝ)):=by
     have h2:(ωOf 1 (Fin.last (q+1))).2=⟨1,by omega⟩:=by
      simp only[ωOf,zc,t0,Fin.val_last,show ¬ q+1≤ q by omega,↓reduceDIte]
     rw[h2];dsimp only[qd,yStar];push_cast;ring
    simp_rw[hcast,hlast];rw[← sum_mul]
    have hsum_cast:∑ j:Fin (q+1),δ j.castSucc=-δ (Fin.last (q+1)):=by
     rw[Fin.sum_univ_castSucc] at hδ_sum;linarith
    rw[hsum_cast];ring
   rw[hy_diff] at hy0
   exact (mul_eq_zero.mp hy0).resolve_left (by positivity)
  let β:Fin (q+1)->ℝ:=fun j=>δ j.castSucc
  have hβ_sum:∑ j:Fin (q+1),β j=0:=by
   rw[Fin.sum_univ_castSucc,hδ_last,add_zero] at hδ_sum;exact hδ_sum
  have hβ_τ:∑ j:Fin (q+1),β j•τ_sd (sOf 1 j)=0:=by
   funext i;have hi:=congrFun hδ_val i;simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,T₀] at hi;rw[Fin.sum_univ_castSucc,hδ_last,zero_mul,add_zero] at hi
   have hcast1:∀ j:Fin (q+1),(ωOf 1 j.castSucc).1=sOf 1 j:=fun j=>by
    simp only[ωOf,zc,Fin.val_castSucc,Fin.val_last,dif_pos (Nat.le_of_lt_succ j.isLt)]
   have hcast2:∀ j:Fin (q+1),(ωOf 1 j.castSucc).2=⟨0,Nat.zero_lt_succ N⟩:=fun j=>by
    simp only[ωOf,zc,t0,Fin.val_castSucc,Fin.val_last,dif_pos (Nat.le_of_lt_succ j.isLt)]
   simp_rw[hcast1,hcast2,zbm] at hi;change ∑ j:Fin (q+1),β j*(δ₀*τ_sd (sOf 1 j) i+(-1 - yStar))=0 at hi;simp only[mul_add,sum_add_distrib,← sum_mul,hβ_sum,zero_mul,add_zero] at hi
   have hmul:δ₀*∑ j:Fin (q+1),β j*τ_sd (sOf 1 j) i=0:=by
    rw[mul_sum];convert hi using 2 with j;ring
   simpa[Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using (mul_eq_zero.mp hmul).resolve_left hδ0_pos.ne'
  have hpush_β:∑ i:Fin (q+1),qe q β m i•zs c ((ze (q+1)).v i)=0:=by
   have h1:=qc K₀ hclosed m (σOf 1) (hσOf_mem 1) β
   have hσ1:∀ i,σOf 1 i=(ze (q+1)).v i:=fun i=>by
    change permAct 1 ((ze (q+1)).v i)=_;simp[permAct]
   have hrew:∑ j:Fin (q+1),β j•τ_sd (sOf 1 j) =
    ∑ i:Fin (q+1),qe q β m i•zs c ((ze (q+1)).v i):=by
    dsimp only[τ_sd];simp_rw[qa K₀ hclosed pos0 m,smul_sum,smul_smul];rw[sum_comm]
    calc ∑ u:K₀.V,∑ j:Fin (q+1),(β j*zv K₀ hclosed m (sOf 1 j) u)•pos0 u
        = ∑ u:K₀.V,(∑ j:Fin (q+1),β j*zv K₀ hclosed m (sOf 1 j) u)•pos0 u :=
            sum_congr rfl fun u _ => by rw[sum_smul]
      _ = ∑ u:K₀.V,(∑ i:Fin (q+1),if u=σOf 1 i then qe q β m i else 0)•pos0 u :=
            sum_congr rfl fun u _ => by congr 1;exact h1 u
      _ = ∑ i:Fin (q+1),qe q β m i•pos0 (σOf 1 i):=by
            simp_rw[sum_smul,ite_smul,zero_smul];rw[sum_comm];simp
      _ = _ := sum_congr rfl fun i _ => by rw[hσ1 i]
   rw[← hrew,hβ_τ]
  have hpush_sum:∑ i:Fin (q+1),qe q β m i=0:=(zb6 q m β).trans hβ_sum
  have hbp0:qe q β m=0 :=
   (zb2 (p:=q+1) c hc_pos (qe q β m) 0 hpush_sum
    (by rw[zero_smul,add_zero];exact hpush_β)).1
  have hβ0:β=0:=zc5 q m (hbp0.trans (zcw q m).symm)
  apply hδ_ne;funext k
  cases k using Fin.lastCases with
  | last=>exact hδ_last
  | cast j=>exact congrFun hβ0 j
 have hdet_all:∀ π:Equiv.Perm (Fin (q+1)),(zd T₀ (ωOf π)).det≠ 0:=fun π=>by
  rw[hdet_pi π];exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) hdet_one
 have hsol_all:∀ π:Equiv.Perm (Fin (q+1)),zw T₀ (ωOf π)=lamStar:=fun π =>
  (zbu T₀ (ωOf π) (hdet_all π) lamStar hlamStar_sum
   ((hT0_zero_iff (ωOf π) (hωOf_mem π) lamStar (fun k=>(hlamStar_pos k).le) hlamStar_sum).mpr ⟨π,rfl,rfl⟩)).symm
 let ωSet:Finset (Fin (q+2)->Q.V):=Finset.univ.image ωOf
 have hε_pi:∀ π:Equiv.Perm (Fin (q+1)),∃ ε> 0,∀ F:Q.V->Fin (q+1)->ℝ,
  (∀ v i,|F v i - T₀ v i|< ε)->(zd F (ωOf π)).det≠ 0/\zh F (ωOf π)=zh T₀ (ωOf π) :=
  fun π=>zag T₀ (ωOf π) (hdet_all π) (fun k=>by rw[hsol_all π];exact (hlamStar_pos k).ne')
 choose ε_pi hε_pi_pos hε_pi_spec using hε_pi
 have hε_other:∀ ω:{ω // ω∈Q.top \ ωSet},∃ ε> 0,∀ F:Q.V->Fin (q+1)->ℝ,
  (∀ v i,|F v i - T₀ v i|< ε)->(zd F ω.1).det≠ 0->¬ zx F ω.1:=by
  intro ω;have hmem:ω.1∈Q.top:=(mem_sdiff.mp ω.2).1;have hnot:ω.1 ∉ ωSet:=(mem_sdiff.mp ω.2).2
  refine zdj T₀ ω.1 fun lam hnn hsum h0=>?_
  obtain ⟨π,hπ,_⟩:=(hT0_zero_iff ω.1 hmem lam hnn hsum).mp h0;exact hnot (Finset.mem_image.mpr ⟨π,Finset.mem_univ π,hπ.symm⟩)
 choose ε_oth hε_oth_pos hε_oth_spec using hε_other
 let εs:Finset ℝ:=insert (1/(4*((q+1:ℕ):ℝ)*(N:ℝ)))
  ((Finset.univ.image ε_pi)∪(Finset.univ.image ε_oth))
 have hεs_ne:εs.Nonempty:=⟨_,Finset.mem_insert_self _ _⟩;let ε:=εs.min' hεs_ne
 have hε_pos:0< ε:=by
  refine (Finset.lt_min'_iff εs hεs_ne).mpr fun x hx=>?_
  simp only[εs,Finset.mem_insert,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at hx
  rcases hx with rfl | (⟨π,rfl⟩ | ⟨ω,rfl⟩)
  . positivity
  . exact hε_pi_pos π
  . exact hε_oth_pos ω
 let faces:Finset (Fin (q+1)->Q.V) :=(Q.top.biUnion fun ω=>Finset.univ.image fun k:Fin (q+2)=>fun j:Fin (q+1)=>ω (k.succAbove j))
 obtain ⟨F,hF_eq,hF_close,hF_face,hF_det⟩:=qn Q.act Q.act_zero Q.act_add Q.act_free
  T₀ hT0_eq faces (fun τ hτ=>by
   obtain ⟨ω,hω,hτ'⟩:=Finset.mem_biUnion.mp hτ;obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hτ'
   exact q1 Q ω hω k)
  Q.top (fun ω hω _ _ _ h=>Q.top_orbit_disjoint hω h) hε_pos
 have hF_neg:∀ w i,F (w,⟨0,Nat.zero_lt_succ N⟩) i< 0:=fun w i=>by
  have h1:=(abs_lt.mp (hF_close (w,⟨0,Nat.zero_lt_succ N⟩) i)).2
  have h2:ε≤ 1/(4*((q+1:ℕ):ℝ)*(N:ℝ)):=Finset.min'_le _ _ (by simp[εs])
  have h3:=hT0_neg w i;rw[neg_div] at h3
  have h4:1/(2*((q+1:ℕ):ℝ)*(N:ℝ))=2*(1/(4*((q+1:ℕ):ℝ)*(N:ℝ))):=by ring
  linarith
 have hF_pos:∀ w i,0< F (w,⟨N,Nat.lt_succ_self N⟩) i:=fun w i=>by
  have h1:=(abs_lt.mp (hF_close (w,⟨N,Nat.lt_succ_self N⟩) i)).1
  have h2:ε≤ 1/(4*((q+1:ℕ):ℝ)*(N:ℝ)):=Finset.min'_le _ _ (by simp[εs])
  have h3:=hT0_pos w i
  have h4:1/(4*((q+1:ℕ):ℝ)*(N:ℝ))≤ 1/4:=by
   rw[one_div_le_one_div (by positivity) (by norm_num)]
   have:(1:ℝ)≤ ((q+1:ℕ):ℝ)*(N:ℝ):=by
    have h1:(1:ℝ)≤ ((q+1:ℕ):ℝ):=by exact_mod_cast Nat.succ_pos q
    have h2:(1:ℝ)≤ (N:ℝ):=by exact_mod_cast hN
    nlinarith
   linarith
  linarith
 refine ⟨F,hF_eq,hF_det,fun ω hω k=>hF_face _ (Finset.mem_biUnion.mpr ⟨ω,hω,Finset.mem_image.mpr ⟨k,Finset.mem_univ k,rfl⟩⟩),hF_neg,hF_pos,?_⟩
 have hωOf_act:∀ (g:ZMod (q+1)) (π:Equiv.Perm (Fin (q+1))),
  (fun k=>Q.act g (ωOf π k))=ωOf (zi (q+1) g*π):=by
  intro g π
  have hσ_act:(fun i=>K₀.act g (σOf π i))=σOf (zi (q+1) g*π):=by
   funext i;change permAct (zi (q+1) g) (permAct π ((ze (q+1)).v i))=_;simp[σOf,zu,permAct,mul_assoc]
  have hs_act:(fun j=>K.act g (sOf π j))=sOf (zi (q+1) g*π):=by
   have h1:=zdf K₀ hclosed m g (σOf π) (hσOf_mem π)
   have h2:(wo K₀ hclosed m (fun i=>K₀.act g (σOf π i)) (K₀.top_act g (σOf π) (hσOf_mem π))).1 =
    sOf (zi (q+1) g*π):=by
    dsimp only[sOf]
    congr 1
   exact h1.trans h2
  funext k;simp only[ωOf,zc]
  split_ifs with hk
  . exact Prod.ext (congrFun hs_act _) rfl
  . exact Prod.ext (congrFun hs_act _) rfl
 let embPi:Equiv.Perm (Fin (q+1))->Quotient (z4 Q):=fun π =>
  Quotient.mk (z4 Q) ⟨ωOf π,hωOf_mem π⟩
 let hitOrbs:Finset (Quotient (z4 Q)):=Finset.univ.image embPi;let sgn₁:ZMod (q+1):=((if 0< (zd T₀ (ωOf 1)).det then (1:ℤ) else -1:ℤ):ZMod (q+1));let c₀:ZMod (q+1):=((-1:ZMod (q+1)) ^ q)*((zy (ze (q+1)):ℤ):ZMod (q+1))*sgn₁
 have hc0_ne:c₀≠ 0:=by
  have h1:((-1:ZMod (q+1)) ^ q)≠ 0:=pow_ne_zero q (by intro h;have:=congrArg (·+1) h;simp at this)
  have h2:((zy (ze (q+1)):ℤ):ZMod (q+1))≠ 0:=by
   dsimp only[zy];split_ifs <;> simp
  have h3:sgn₁≠ 0:=by
   dsimp only[sgn₁];split_ifs <;> simp
  exact mul_ne_zero (mul_ne_zero h1 h2) h3
 have hterm_pi:∀ π:Equiv.Perm (Fin (q+1)),
  Q.ori (Quotient.out (embPi π)).1*((zh F (Quotient.out (embPi π)).1:ℤ):ZMod (q+1))=c₀:=by
  intro π;obtain ⟨g,hg⟩:=Quotient.exact (Quotient.out_eq (embPi π));have hori_eq:Q.ori (Quotient.out (embPi π)).1=Q.ori (ωOf π) :=(Q.ori_act g _ (Quotient.out (embPi π)).2).symm.trans (congrArg Q.ori hg)
  have hzs_eq:((zh F (Quotient.out (embPi π)).1:ℤ):ZMod (q+1)) =
   ((zh F (ωOf π):ℤ):ZMod (q+1)) :=
   (zaq hp Q.act F hF_eq _ (hF_det _ (Quotient.out (embPi π)).2) g).symm.trans
    (congrArg (fun ω=>((zh F ω:ℤ):ZMod (q+1))) hg)
  rw[hori_eq,hzs_eq]
  have hF_zs:zh F (ωOf π)=zh T₀ (ωOf π) :=(hε_pi_spec π F (fun v i=>lt_of_lt_of_le (hF_close v i) (Finset.min'_le _ _ (by simp[εs])))).2
  rw[hF_zs]
  have hori_val:Q.ori (ωOf π)=((-1:ZMod (q+1)) ^ q)*((Equiv.Perm.sign π:ℤ):ZMod (q+1)) *
   ((zy (ze (q+1)):ℤ):ZMod (q+1)):=by
   have hQori:Q.ori (ωOf π)=((-1:ZMod (q+1)) ^ q)*K.ori (sOf π):=by
    simpa[ωOf,Fin.last] using zdb K N hN (sOf π) (hsOf_mem π) t0 (Fin.last q)
   rw[hQori,zde K₀ hclosed m (σOf π) (hσOf_mem π)];have hK0ori:K₀.ori (σOf π)=((zy (zu π (ze (q+1))):ℤ):ZMod (q+1)) :=zdp q hp (zu π (ze (q+1)));rw[hK0ori,zbp,Int.cast_mul];ring
  have hzs_val:((zh T₀ (ωOf π):ℤ):ZMod (q+1)) =
   ((Equiv.Perm.sign π:ℤ):ZMod (q+1))*sgn₁:=by
   have hhz:zx T₀ (ωOf π):=fun k=>by rw[hsol_all π];exact hlamStar_pos k
   simp only[zh,if_pos hhz,hdet_pi π]
   rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | hneg
   . rw[h1];simp[sgn₁]
   . rw[hneg]
     simp only[Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_one_mul,sgn₁]
     rcases lt_or_gt_of_ne hdet_one with hlt | hgt
     . rw[if_pos (by linarith),if_neg (by linarith)];simp
     . rw[if_neg (by linarith),if_pos hgt];simp
  rw[hori_val,hzs_val]
  have hsq:(((Equiv.Perm.sign π:ℤ):ZMod (q+1)))*(((Equiv.Perm.sign π:ℤ):ZMod (q+1)))=1:=by
   rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp[h]
  calc (((-1:ZMod (q+1)) ^ q)*((Equiv.Perm.sign π:ℤ):ZMod (q+1)) *
          ((zy (ze (q+1)):ℤ):ZMod (q+1))) *
        (((Equiv.Perm.sign π:ℤ):ZMod (q+1))*sgn₁)
      = c₀*(((Equiv.Perm.sign π:ℤ):ZMod (q+1))*((Equiv.Perm.sign π:ℤ):ZMod (q+1))):=by
          dsimp only[c₀];ring
    _ = c₀:=by rw[hsq,mul_one]
 have hsum_eq:zq Q F=(hitOrbs.card:ZMod (q+1))*c₀:=by
  dsimp only[zq];rw[← sum_subset (Finset.subset_univ hitOrbs)]
  . have hcongr:∑ q_orb∈hitOrbs,
     Q.ori (Quotient.out q_orb).1*((zh F (Quotient.out q_orb).1:ℤ):ZMod (q+1)) =
     ∑ _ ∈ hitOrbs,c₀:=sum_congr rfl fun q_orb hq=>by
     obtain ⟨π,_,rfl⟩:=Finset.mem_image.mp hq;exact hterm_pi π
    rw[hcongr,sum_const,nsmul_eq_mul]
  . intro q_orb _ hnot
    have hnot_ω:(Quotient.out q_orb).1 ∉ ωSet:=by
     intro hmem;obtain ⟨π,_,hπ⟩:=Finset.mem_image.mp hmem
     apply hnot
     refine Finset.mem_image.mpr ⟨π,Finset.mem_univ π,?_⟩
     rw[← Quotient.out_eq q_orb]
     exact Quotient.sound ⟨0,by funext k;rw[Q.act_zero];exact congrFun hπ k⟩
    have hnz:=hε_oth_spec ⟨(Quotient.out q_orb).1,mem_sdiff.mpr ⟨(Quotient.out q_orb).2,hnot_ω⟩⟩
     F (fun v i=>lt_of_lt_of_le (hF_close v i) (Finset.min'_le _ _ (by simp[εs])))
     (hF_det _ (Quotient.out q_orb).2)
    simp[zh,hnz]
 have hcard:hitOrbs.card*(q+1)=(q+1).factorial:=by
  have hfib:∀ y∈hitOrbs,(Finset.univ.filter (fun π:Equiv.Perm (Fin (q+1))=>embPi π=y)).card=q+1:=by
   intro y hy;obtain ⟨π₀,_,rfl⟩:=Finset.mem_image.mp hy
   have hset:Finset.univ.filter (fun π:Equiv.Perm (Fin (q+1))=>embPi π=embPi π₀) =
    Finset.univ.image (fun g:ZMod (q+1)=>zi (q+1) g*π₀):=by
    ext π;simp only[mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    . intro heq
      obtain ⟨g,hg⟩:=Quotient.exact heq;have h1:ωOf (zi (q+1) g*π)=ωOf π₀:=(hωOf_act g π).symm.trans hg;have h2:sOf (zi (q+1) g*π)=sOf π₀:=(wi h1).1
      have h3:σOf (zi (q+1) g*π)=σOf π₀:=by
       have hp1:=qc K₀ hclosed m (σOf (zi (q+1) g*π)) (hσOf_mem _) v₀;have hp2:=qc K₀ hclosed m (σOf π₀) (hσOf_mem _) v₀
       have heq_u:∀ u:K₀.V,(∑ i:Fin (q+1),if u=σOf (zi (q+1) g*π) i then μ i else 0) =
        ∑ i:Fin (q+1),if u=σOf π₀ i then μ i else 0:=fun u=>by
        dsimp only[sOf] at h2
        have hmid:∑ j:Fin (q+1),v₀ j*zv K₀ hclosed m ((wo K₀ hclosed m (σOf (zi (q+1) g*π)) (hσOf_mem _)).1 j) u =
         ∑ j:Fin (q+1),v₀ j*zv K₀ hclosed m ((wo K₀ hclosed m (σOf π₀) (hσOf_mem _)).1 j) u:=by
         rw[h2]
        exact (hp1 u).symm.trans (hmid.trans (hp2 u))
       funext i;have hpos:=hμ_pos i
       have hmem_range:σOf π₀ i∈Set.range (σOf (zi (q+1) g*π)):=by
        by_contra hnot
        have hL:(∑ j:Fin (q+1),if σOf π₀ i=σOf (zi (q+1) g*π) j then μ j else 0)=0 :=sum_eq_zero fun j _ => if_neg (fun h=>hnot ⟨j,h.symm⟩)
        have hR:(∑ j:Fin (q+1),if σOf π₀ i=σOf π₀ j then μ j else 0)=μ i:=by
         rw[sum_eq_single i]
         . simp
         . intro j _ hne;rw[if_neg (fun h=>hne (K₀.top_inj (hσOf_mem π₀) h.symm))]
         . intro h;exact (h (Finset.mem_univ _)).elim
        linarith [heq_u (σOf π₀ i)]
       obtain ⟨j,hj⟩:=hmem_range
       have hcard_eq:j=i:=by
        have h1:=congrArg (fun v:z2 (q+1)=>v.2.card) hj
        dsimp only[σOf] at h1;rw[(zu _ _).card_eq,(zu _ _).card_eq] at h1;exact Fin.ext h1
       exact hcard_eq ▸ hj
      have hperm_eq:zi (q+1) g*π=π₀:=by
       have h0:=congrFun h3 0;have h1:=congrArg Prod.fst h0;simpa[σOf,zu,permAct,ze] using h1
      refine ⟨-g,?_⟩
      have hinv:zi (q+1) (-g)*zi (q+1) g=1:=by
       rw[← zam,neg_add_cancel,zae]
      calc zi (q+1) (-g)*π₀=zi (q+1) (-g)*(zi (q+1) g*π):=by rw[hperm_eq]
        _ = (zi (q+1) (-g)*zi (q+1) g)*π:=(mul_assoc _ _ _).symm
        _ = π:=by rw[hinv,one_mul]
    . rintro ⟨g,rfl⟩
      refine Quotient.sound ⟨-g,?_⟩
      change (fun k=>Q.act (-g) (ωOf (zi (q+1) g*π₀) k))=ωOf π₀
      rw[hωOf_act (-g),← mul_assoc,← zam,neg_add_cancel,zae,one_mul]
   rw[hset,Finset.card_image_of_injective _ (fun g₁ g₂ h=>by
    have h1:zi (q+1) g₁=zi (q+1) g₂:=mul_right_cancel h
    have h2:zi (q+1) (-g₂+g₁)=1:=by
     rw[zam,h1,← zam,neg_add_cancel,zae]
    have h3:=(za7 (q+1) (-g₂+g₁)).mp h2
    exact eq_of_sub_eq_zero (by linear_combination h3))]
   simp[ZMod.card]
  calc hitOrbs.card*(q+1)
      = ∑ _ ∈ hitOrbs,(q+1):=by simp
    _ = ∑ y∈hitOrbs,(Finset.univ.filter (fun π:Equiv.Perm (Fin (q+1))=>embPi π=y)).card :=
          sum_congr rfl fun y hy=>(hfib y hy).symm
    _ = (Finset.univ:Finset (Equiv.Perm (Fin (q+1)))).card :=
          (Finset.card_eq_sum_card_fiberwise (fun π _ => Finset.mem_image.mpr ⟨π,Finset.mem_univ π,rfl⟩)).symm
    _ = (q+1).factorial:=by simp[Fintype.card_perm]
 have hcard_eq:hitOrbs.card=q.factorial:=by
  rw[Nat.factorial_succ,mul_comm (q+1)] at hcard;exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos q) hcard
 rw[hsum_eq,hcard_eq]
 refine mul_ne_zero ?_ hc0_ne
 intro hfac0;have hdvd:(q+1) ∣ q.factorial:=(ZMod.natCast_eq_zero_iff q.factorial (q+1)).mp hfac0;exact (hp.dvd_factorial.mp hdvd).not_gt (Nat.lt_succ_self q)
lemma w4 {q:ℕ} (hp:(q+1).Prime) (m N:ℕ) (hN:1≤ N) :
 let K₀:=wh q hp
 let hclosed:∀ τ,¬ K₀.isBdry τ:=fun _ h=>h
 let Q:=zo (zr K₀ hclosed m) N hN
 ∀ F:Q.V->Fin (q+1)->ℝ,
  (∀ g v,F (Q.act g v)=zl g (F v))->
  (∀ ω∈Q.top,(zd F ω).det≠ 0)->
  (∀ ω∈Q.top,∀ k:Fin (q+2),(qv F (fun j=>ω (k.succAbove j))).det≠ 0)->
  (∀ w i,F (w,⟨0,Nat.zero_lt_succ N⟩) i< 0)->
  (∀ w i,0< F (w,⟨N,Nat.lt_succ_self N⟩) i)->
  zq Q F≠ 0:=by
 classical
 intro K₀ hclosed Q F hF_eq hF_det hF_face hF_neg hF_pos;obtain ⟨T₀,hT0_eq,hT0_det,hT0_face,hT0_neg,hT0_pos,hT0_sum⟩ :=zbi hp m N hN;let P:=zo Q 1 le_rfl
 let H:P.V->Fin (q+1)->ℝ:=fun x=>if x.2=0 then T₀ x.1 else F x.1
 have hH_eq:∀ g x,H (P.act g x)=zl g (H x):=fun g x=>by
  change (if x.2=0 then T₀ (Q.act g x.1) else F (Q.act g x.1)) =zl g (if x.2=0 then T₀ x.1 else F x.1)
  split_ifs
  . exact hT0_eq g x.1
  . exact hF_eq g x.1
 have hε_T0:∀ ω:{ω // ω∈Q.top},∃ ε> 0,∀ G:Q.V->Fin (q+1)->ℝ,
  (∀ v i,|G v i - T₀ v i|< ε)->(zd G ω.1).det≠ 0/\zh G ω.1=zh T₀ ω.1 :=
  fun ω=>zag T₀ ω.1 (hT0_det ω.1 ω.2)
   (wb T₀ ω.1 (hT0_det ω.1 ω.2) (hT0_face ω.1 ω.2))
 choose ε1 hε1_pos hε1_spec using hε_T0
 have hε_F:∀ ω:{ω // ω∈Q.top},∃ ε> 0,∀ G:Q.V->Fin (q+1)->ℝ,
  (∀ v i,|G v i - F v i|< ε)->(zd G ω.1).det≠ 0/\zh G ω.1=zh F ω.1 :=
  fun ω=>zag F ω.1 (hF_det ω.1 ω.2)
   (wb F ω.1 (hF_det ω.1 ω.2) (hF_face ω.1 ω.2))
 choose ε2 hε2_pos hε2_spec using hε_F
 let negVals:Finset ℝ :=
  (Finset.univ.image fun p:(zr K₀ hclosed m).V × Fin (q+1)=>-T₀ (p.1,⟨0,Nat.zero_lt_succ N⟩) p.2) ∪
  (Finset.univ.image fun p:(zr K₀ hclosed m).V × Fin (q+1)=>-F (p.1,⟨0,Nat.zero_lt_succ N⟩) p.2)
 let posVals:Finset ℝ :=
  (Finset.univ.image fun p:(zr K₀ hclosed m).V × Fin (q+1)=>T₀ (p.1,⟨N,Nat.lt_succ_self N⟩) p.2) ∪
  (Finset.univ.image fun p:(zr K₀ hclosed m).V × Fin (q+1)=>F (p.1,⟨N,Nat.lt_succ_self N⟩) p.2)
 let εs:Finset ℝ:=insert 1 ((Finset.univ.image ε1)∪(Finset.univ.image ε2)∪negVals∪posVals);have hεs_ne:εs.Nonempty:=⟨1,Finset.mem_insert_self 1 _⟩;let ε:=εs.min' hεs_ne
 have hε_pos:0< ε:=by
  refine (Finset.lt_min'_iff εs hεs_ne).mpr fun x hx=>?_
  simp only[εs,negVals,posVals,Finset.mem_insert,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at hx
  rcases hx with rfl | (((⟨ω,rfl⟩ | ⟨ω,rfl⟩) | (⟨p,rfl⟩ | ⟨p,rfl⟩)) | (⟨p,rfl⟩ | ⟨p,rfl⟩))
  . exact one_pos
  . exact hε1_pos ω
  . exact hε2_pos ω
  . exact neg_pos.mpr (hT0_neg p.1 p.2)
  . exact neg_pos.mpr (hF_neg p.1 p.2)
  . exact hT0_pos p.1 p.2
  . exact hF_pos p.1 p.2
 let P_simps:Finset (Fin (q+2)->P.V) :=P.top.biUnion fun E=>Finset.univ.image fun k:Fin (q+3)=>fun j:Fin (q+2)=>E (k.succAbove j)
 let P_faces:Finset (Fin (q+1)->P.V) :=P_simps.biUnion fun τ=>Finset.univ.image fun r:Fin (q+2)=>fun j:Fin (q+1)=>τ (r.succAbove j)
 obtain ⟨H',hH'_eq,hH'_close,hH'_face,hH'_det⟩:=qn P.act P.act_zero P.act_add P.act_free
  H hH_eq P_faces (fun τ hτ=>by
   obtain ⟨ω,hω,hτ'⟩:=Finset.mem_biUnion.mp hτ;obtain ⟨r,_,rfl⟩:=Finset.mem_image.mp hτ';obtain ⟨E,hE,hω'⟩:=Finset.mem_biUnion.mp hω;obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hω';intro g i j hij;have ⟨hg,h1⟩:=P.top_orbit_disjoint hE hij
   exact ⟨hg,Fin.succAbove_right_injective (Fin.succAbove_right_injective h1)⟩)
  P_simps (fun ω hω=>by
   obtain ⟨E,hE,hω'⟩:=Finset.mem_biUnion.mp hω;obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hω'
   exact q1 P E hE k)
  hε_pos
 have hH'_neg:∀ (w:(zr K₀ hclosed m).V) (t:Fin 2) (i:Fin (q+1)),
  H' ((w,⟨0,Nat.zero_lt_succ N⟩),t) i< 0:=fun w t i=>by
  have hcl:=(abs_lt.mp (hH'_close ((w,⟨0,Nat.zero_lt_succ N⟩),t) i)).2;dsimp only[H] at hcl
  split_ifs at hcl
  . have hle:ε≤ -T₀ (w,⟨0,Nat.zero_lt_succ N⟩) i :=Finset.min'_le _ _ (by simp[εs,negVals])
    linarith
  . have hle:ε≤ -F (w,⟨0,Nat.zero_lt_succ N⟩) i :=Finset.min'_le _ _ (by simp[εs,negVals])
    linarith
 have hH'_pos:∀ (w:(zr K₀ hclosed m).V) (t:Fin 2) (i:Fin (q+1)),
  0< H' ((w,⟨N,Nat.lt_succ_self N⟩),t) i:=fun w t i=>by
  have hcl:=(abs_lt.mp (hH'_close ((w,⟨N,Nat.lt_succ_self N⟩),t) i)).1;dsimp only[H] at hcl
  split_ifs at hcl
  . have hle:ε≤ T₀ (w,⟨N,Nat.lt_succ_self N⟩) i :=Finset.min'_le _ _ (by simp[εs,posVals])
    linarith
  . have hle:ε≤ F (w,⟨N,Nat.lt_succ_self N⟩) i :=Finset.min'_le _ _ (by simp[εs,posVals])
    linarith
 have hside:∀ τ:Fin (q+2)->P.V,
  (∃ (τ_Q:Fin (q+1)->Q.V) (t:Fin 1) (r:Fin (q+1)),Q.isBdry τ_Q/\τ=zc τ_Q t r)->
  zh H' τ=0:=by
  rintro τ ⟨τ_Q,t,r,hbd,rfl⟩
  have hno:¬ zx H' (zc τ_Q t r):=by
   intro hz
   have hdet_τ:(zd H' (zc τ_Q t r)).det≠ 0:=by
    intro h0
    have hsol0:zw H' (zc τ_Q t r)=0:=by
     funext j;simp[zw,Matrix.inv_def,h0]
    have hz0:=hz 0;rw[hsol0] at hz0;simp at hz0
   have ⟨_,hval⟩:=qk H' (zc τ_Q t r) hdet_τ;have h0:=congrFun hval 0;simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h0
   rcases hbd with h0y | hNy | ⟨_,_,_,hfalse,_⟩
   . have hneg_sum:∑ k:Fin (q+2),zw H' (zc τ_Q t r) k*H' (zc τ_Q t r k) 0< 0:=by
      refine Finset.sum_neg (fun k _ => mul_neg_of_pos_of_neg (hz k) ?_) ⟨0,Finset.mem_univ 0⟩
      have h2:(zc τ_Q t r k).1.2=⟨0,Nat.zero_lt_succ N⟩:=by
       apply Fin.ext;simp only[zc];split_ifs <;> exact h0y _
      rw[show (zc τ_Q t r k)=(((zc τ_Q t r k).1.1,⟨0,Nat.zero_lt_succ N⟩),(zc τ_Q t r k).2) from
       Prod.ext (Prod.ext rfl h2) rfl]
      exact hH'_neg _ _ 0
     linarith
   . have hpos_sum:0< ∑ k:Fin (q+2),zw H' (zc τ_Q t r) k*H' (zc τ_Q t r k) 0:=by
      refine sum_pos (fun k _ => mul_pos (hz k) ?_) ⟨0,Finset.mem_univ 0⟩
      have h2:(zc τ_Q t r k).1.2=⟨N,Nat.lt_succ_self N⟩:=by
       apply Fin.ext;simp only[zc];split_ifs <;> exact hNy _
      rw[show (zc τ_Q t r k)=(((zc τ_Q t r k).1.1,⟨N,Nat.lt_succ_self N⟩),(zc τ_Q t r k).2) from
       Prod.ext (Prod.ext rfl h2) rfl]
      exact hH'_pos _ _ 0
     linarith
   . exact (wq K₀ hclosed m _ hfalse).elim
  simp[zh,hno]
 have hinv:=zat hp Q H' hH'_eq
  (fun E hE k=>hH'_det _ (Finset.mem_biUnion.mpr ⟨E,hE,Finset.mem_image.mpr ⟨k,Finset.mem_univ k,rfl⟩⟩))
  (fun E hE k r=>hH'_face _ (Finset.mem_biUnion.mpr ⟨_,Finset.mem_biUnion.mpr ⟨E,hE,Finset.mem_image.mpr ⟨k,Finset.mem_univ k,rfl⟩⟩,Finset.mem_image.mpr ⟨r,Finset.mem_univ r,rfl⟩⟩))
  hside
 have hsum0:zq Q (fun v=>H' (v,(0:Fin 2)))=zq Q T₀:=by
  refine sum_congr rfl fun q_orb _ => ?_
  congr 1
  have:=(hε1_spec (Quotient.out q_orb) (fun v=>H' (v,(0:Fin 2))) fun v i=>by
   have h1:=hH'_close (v,(0:Fin 2)) i
   have hle:ε≤ ε1 (Quotient.out q_orb):=Finset.min'_le _ _ (by simp[εs])
   simpa[H] using lt_of_lt_of_le h1 hle).2
  rw[this]
 have hsum1:zq Q (fun v=>H' (v,(1:Fin 2)))=zq Q F:=by
  refine sum_congr rfl fun q_orb _ => ?_
  congr 1
  have:=(hε2_spec (Quotient.out q_orb) (fun v=>H' (v,(1:Fin 2))) fun v i=>by
   have h1:=hH'_close (v,(1:Fin 2)) i
   have hle:ε≤ ε2 (Quotient.out q_orb):=Finset.min'_le _ _ (by simp[εs])
   simpa[H] using lt_of_lt_of_le h1 hle).2
  rw[this]
 rw[← hsum1,hinv,hsum0];exact hT0_sum
set_option maxHeartbeats 600000 in
lemma zcu {q:ℕ} (hp:(q+1).Prime) (m N M:ℕ) (hN:1≤ N) (hM:1≤ M) :
 let K₀:=wh q hp
 let hclosed:∀ τ,¬ K₀.isBdry τ:=fun _ h=>h
 let Q:=zo (zr K₀ hclosed m) N hN;let R:=zo Q M hM
 let projYT:R.V->ℝ × ℝ:=fun x=>(qd N x.1.2,(x.2.val:ℝ)/(M:ℝ))
 ∀ F:R.V->Fin (q+1)->ℝ,
  (∀ g v,F (R.act g v)=zl g (F v))->
  (∀ E∈R.top,∀ k:Fin (q+3),(zd F (fun j=>E (k.succAbove j))).det≠ 0)->
  (∀ E∈R.top,∀ (k:Fin (q+3)) (r:Fin (q+2)),(qv F (fun j=>E (k.succAbove (r.succAbove j)))).det≠ 0)->
  (∀ w t i,F ((w,⟨0,Nat.zero_lt_succ N⟩),t) i< 0)->
  (∀ w t i,0< F ((w,⟨N,Nat.lt_succ_self N⟩),t) i)->
  ∀ (γ:ℝ->ℝ × ℝ),ContinuousOn γ (Set.Icc 0 1)->
   (∀ s∈Set.Icc (0:ℝ) 1,(γ s).2∈Set.Icc (0:ℝ) 1)->
   (γ 0).1=-1->(γ 1).1=1->
  ∃ s∈Set.Icc (0:ℝ) 1,∃ E∈R.top,∃ lam:Fin (q+3)->ℝ,
   (∀ k,0≤ lam k)/\(∑ k,lam k=1) ∧
   (∑ k,lam k•F (E k)=0) ∧
   (∑ k,lam k•projYT (E k)=γ s):=by
 classical
 intro K₀ hclosed Q R projYT F hF_eq hF_det hF_face hF_neg hF_pos γ hγ_cont hγ_in hγ0 hγ1
 have hNpos:(0:ℝ)< N:=Nat.cast_pos.mpr (by omega)
 have hMpos:(0:ℝ)< M:=Nat.cast_pos.mpr (by omega)
 let ptOf:(Fin (q+2)->R.V)->ℝ × ℝ:=fun τ=>∑ j:Fin (q+2),zw F τ j•projYT (τ j)
 have hproj_act:∀ (g:ZMod (q+1)) (v:R.V),projYT (R.act g v)=projYT v:=fun _ _ => rfl
 have hpt_act:∀ (g:ZMod (q+1)) (τ:Fin (q+2)->R.V),
  (zd F τ).det≠ 0->ptOf (fun j=>R.act g (τ j))=ptOf τ:=fun g τ hdet=>by
  dsimp only[ptOf];rw[za9 R.act F hF_eq τ hdet g]
  refine sum_congr rfl fun j _ => by rw[hproj_act]
 have hpt_bounds:∀ τ:Fin (q+2)->R.V,(zd F τ).det≠ 0->zx F τ->
  -1< (ptOf τ).1/\(ptOf τ).1< 1/\0≤ (ptOf τ).2/\(ptOf τ).2≤ 1 ∧
  ((ptOf τ).2=0 ↔ ∀ j,(τ j).2.val=0) ∧
  ((ptOf τ).2=1 ↔ ∀ j,(τ j).2.val=M):=by
  intro τ hdet hz;have ⟨hsum,hval⟩:=qk F τ hdet
  have hfst_eq:(ptOf τ).1=∑ j:Fin (q+2),zw F τ j*qd N (τ j).1.2:=by
   simp[ptOf,projYT,Prod.fst_sum]
  have hsnd_eq:(ptOf τ).2=∑ j:Fin (q+2),zw F τ j*((τ j).2.val/(M:ℝ)):=by
   simp[ptOf,projYT,Prod.snd_sum]
  have hgt_neg1:-1< (ptOf τ).1:=by
   rw[hfst_eq]
   have hge:-1≤ ∑ j:Fin (q+2),zw F τ j*qd N (τ j).1.2:=by
    calc -1=∑ j:Fin (q+2),zw F τ j*(-1):=by rw[← sum_mul,hsum,one_mul]
      _ ≤ _ := sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (qq hN (τ j).1.2).1 (hz j).le
   refine lt_of_le_of_ne hge fun heq=>?_
   have hall0:∀ j:Fin (q+2),(τ j).1.2=⟨0,Nat.zero_lt_succ N⟩:=by
    intro j
    have hdiff0:∑ k:Fin (q+2),zw F τ k*(qd N (τ k).1.2+1)=0:=by
     simp only[mul_add,mul_one,sum_add_distrib,hsum];linarith
    have hterm0:zw F τ j*(qd N (τ j).1.2+1)=0 :=
     (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hz k).le
      (by linarith [(qq hN (τ k).1.2).1])).mp hdiff0 j (Finset.mem_univ j)
    have hy0:qd N (τ j).1.2=-1:=by linarith [(mul_eq_zero.mp hterm0).resolve_left (hz j).ne']
    dsimp only[qd] at hy0
    have hval0:((τ j).1.2.val:ℝ)=0:=by
     have:2*((τ j).1.2.val:ℝ)/(N:ℝ)=0:=by linarith
     have h1:2*((τ j).1.2.val:ℝ)=0:=(div_eq_zero_iff.mp this).resolve_right hNpos.ne';linarith
    exact Fin.ext (Nat.cast_eq_zero.mp hval0)
   have h0:=congrFun hval 0;simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h0
   have hneg_sum:∑ j:Fin (q+2),zw F τ j*F (τ j) 0< 0 :=
    Finset.sum_neg (fun j _ => mul_neg_of_pos_of_neg (hz j) (by
     rw[show τ j=(((τ j).1.1,⟨0,Nat.zero_lt_succ N⟩),(τ j).2) from
      Prod.ext (Prod.ext rfl (hall0 j)) rfl]
     exact hF_neg _ _ 0)) ⟨0,Finset.mem_univ 0⟩
   linarith
  have hlt_pos1:(ptOf τ).1< 1:=by
   rw[hfst_eq]
   have hle:∑ j:Fin (q+2),zw F τ j*qd N (τ j).1.2≤ 1:=by
    calc _ ≤ ∑ j:Fin (q+2),zw F τ j*1:=sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (qq hN (τ j).1.2).2 (hz j).le
      _ = 1:=by rw[← sum_mul,hsum,one_mul]
   refine lt_of_le_of_ne hle fun heq=>?_
   have hallN:∀ j:Fin (q+2),(τ j).1.2=⟨N,Nat.lt_succ_self N⟩:=by
    intro j
    have hdiff0:∑ k:Fin (q+2),zw F τ k*(1 - qd N (τ k).1.2)=0:=by
     simp only[mul_sub,mul_one,sum_sub_distrib,hsum];linarith
    have hterm0:zw F τ j*(1 - qd N (τ j).1.2)=0 :=
     (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hz k).le
      (by linarith [(qq hN (τ k).1.2).2])).mp hdiff0 j (Finset.mem_univ j)
    have hy1:qd N (τ j).1.2=1:=by linarith [(mul_eq_zero.mp hterm0).resolve_left (hz j).ne']
    dsimp only[qd] at hy1
    have hvalN:((τ j).1.2.val:ℝ)=N:=by
     have:2*((τ j).1.2.val:ℝ)/(N:ℝ)=2:=by linarith
     have h1:2*((τ j).1.2.val:ℝ)=2*(N:ℝ):=(div_eq_iff hNpos.ne').mp this;linarith
    exact Fin.ext (Nat.cast_injective hvalN)
   have h0:=congrFun hval 0;simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h0
   have hpos_sum:0< ∑ j:Fin (q+2),zw F τ j*F (τ j) 0 :=
    sum_pos (fun j _ => mul_pos (hz j) (by
     rw[show τ j=(((τ j).1.1,⟨N,Nat.lt_succ_self N⟩),(τ j).2) from
      Prod.ext (Prod.ext rfl (hallN j)) rfl]
     exact hF_pos _ _ 0)) ⟨0,Finset.mem_univ 0⟩
   linarith
  have h2_ge:0≤ (ptOf τ).2:=by
   rw[hsnd_eq];exact sum_nonneg fun j _ => mul_nonneg (hz j).le (by positivity)
  have h2_le:(ptOf τ).2≤ 1:=by
   rw[hsnd_eq]
   calc _ ≤ ∑ j:Fin (q+2),zw F τ j*1:=sum_le_sum fun j _ =>
         mul_le_mul_of_nonneg_left ((div_le_one hMpos).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ (τ j).2.isLt))) (hz j).le
     _ = 1:=by rw[← sum_mul,hsum,one_mul]
  have h2_eq0:(ptOf τ).2=0 ↔ ∀ j,(τ j).2.val=0:=by
   rw[hsnd_eq,Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hz j).le (by positivity)]
   constructor
   . intro h j
     have h1:=(mul_eq_zero.mp (h j (Finset.mem_univ j))).resolve_left (hz j).ne';exact Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp h1).resolve_right hMpos.ne')
   . intro h j _;rw[h j];simp
  have h2_eq1:(ptOf τ).2=1 ↔ ∀ j,(τ j).2.val=M:=by
   constructor
   . intro h j
     have hdiff0:∑ k:Fin (q+2),zw F τ k*(1 - ((τ k).2.val:ℝ)/(M:ℝ))=0:=by
      simp only[mul_sub,mul_one,sum_sub_distrib,hsum,← hsnd_eq];linarith
     have hterm0:=(Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hz k).le
      (sub_nonneg.mpr ((div_le_one hMpos).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ (τ k).2.isLt))))).mp
      hdiff0 j (Finset.mem_univ j)
     have h1:((τ j).2.val:ℝ)/(M:ℝ)=1:=by linarith [(mul_eq_zero.mp hterm0).resolve_left (hz j).ne']
     have h2:((τ j).2.val:ℝ)=(M:ℝ):=by simpa using (div_eq_iff hMpos.ne').mp h1
     exact Nat.cast_injective h2
   . intro h;rw[hsnd_eq]
     calc ∑ j:Fin (q+2),zw F τ j*((τ j).2.val/(M:ℝ))
         = ∑ j:Fin (q+2),zw F τ j*1:=sum_congr rfl fun j _ => by rw[h j,div_self hMpos.ne']
       _ = 1:=by rw[← sum_mul,hsum,one_mul]
  exact ⟨hgt_neg1,hlt_pos1,h2_ge,h2_le,h2_eq0,h2_eq1⟩
 let activeOrbs:Finset (Quotient (z4 R)) :=
  Finset.univ.filter fun q_orb =>
   ∃ k:Fin (q+3),zx F (fun j=>(Quotient.out q_orb).1 (k.succAbove j))
 have hpair_ex:∀ q_orb:{q_orb // q_orb∈activeOrbs},
  ∃ kp kn:Fin (q+3),kp≠ kn ∧
   (∀ k:Fin (q+3),zx F (fun j=>(Quotient.out q_orb.1).1 (k.succAbove j)) ↔ k=kp\/k=kn) ∧
   (((-1:ℤ) ^ kp.val)*zh F (fun j=>(Quotient.out q_orb.1).1 (kp.succAbove j))=1) ∧
   (((-1:ℤ) ^ kn.val)*zh F (fun j=>(Quotient.out q_orb.1).1 (kn.succAbove j))=-1):=by
  intro q_orb
  rcases wu F (Quotient.out q_orb.1).1
   (hF_det _ (Quotient.out q_orb.1).2) (hF_face _ (Quotient.out q_orb.1).2) with hno | hex
  . obtain ⟨k,hk⟩:=(mem_filter.mp q_orb.2).2
    exact (hno k hk).elim
  . exact hex
 choose kpos kneg hk_ne hk_iff hk_pos hk_neg using hpair_ex;let eIdx:Fin activeOrbs.card ≃ {q_orb // q_orb∈activeOrbs} :=(Fintype.equivFinOfCardEq (Fintype.card_coe activeOrbs)).symm
 let A:Fin activeOrbs.card->ℝ × ℝ:=fun i =>
  ptOf (fun j=>(Quotient.out (eIdx i).1).1 ((kneg (eIdx i)).succAbove j))
 let B:Fin activeOrbs.card->ℝ × ℝ:=fun i =>
  ptOf (fun j=>(Quotient.out (eIdx i).1).1 ((kpos (eIdx i)).succAbove j))
 let w:Fin activeOrbs.card->ZMod (q+1):=fun i=>R.ori (Quotient.out (eIdx i).1).1
 let f:(Fin (q+2)->R.V)->ZMod (q+1):=fun τ =>
  if (zd F τ).det≠ 0 then ((zh F τ:ℤ):ZMod (q+1)) else 0
 have hf_act:∀ (g:ZMod (q+1)) (τ:Fin (q+2)->R.V),f (fun j=>R.act g (τ j))=f τ:=by
  intro g τ
  have hdet_iff:(zd F (fun j=>R.act g (τ j))).det≠ 0 ↔ (zd F τ).det≠ 0:=by
   rw[wc R.act F hF_eq τ g]
   exact ⟨fun h=>right_ne_zero_of_mul h,fun h=>mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) h⟩
  dsimp only[f]
  by_cases hd:(zd F τ).det≠ 0
  . rw[if_pos (hdet_iff.mpr hd),if_pos hd,zaq hp R.act F hF_eq τ hd g]
  . rw[if_neg (fun h=>hd (hdet_iff.mp h)),if_neg hd]
 have hbridge:∀ (P_pt:ℝ × ℝ->Prop) [DecidablePred P_pt],
  ((∑ i:Fin activeOrbs.card,if P_pt (A i) then w i else 0) -
   (∑ i:Fin activeOrbs.card,if P_pt (B i) then w i else 0)) =
  -(∑ qτ:Quotient (qj R),
   if (zd F (Quotient.out qτ)).det≠ 0/\zx F (Quotient.out qτ)/\P_pt (ptOf (Quotient.out qτ)) then
    R.faceCoeff (Quotient.out qτ)*f (Quotient.out qτ)
   else 0):=by
  intro P_pt hdecP
  let pred:(Fin (q+2)->R.V)->Prop:=fun τ =>
   (zd F τ).det≠ 0/\zx F τ/\P_pt (ptOf τ)
  have hpred_act:∀ (g:ZMod (q+1)) (τ:Fin (q+2)->R.V),
   pred (fun j=>R.act g (τ j)) ↔ pred τ:=by
   intro g τ
   have hdet_iff:(zd F (fun j=>R.act g (τ j))).det≠ 0 ↔ (zd F τ).det≠ 0:=by
    rw[wc R.act F hF_eq τ g]
    exact ⟨fun h=>right_ne_zero_of_mul h,fun h=>mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) h⟩
   constructor
   . rintro ⟨hd',hz',hp'⟩
     have hd:=hdet_iff.mp hd'
     have hz:zx F τ:=by simpa[zx,za9 R.act F hF_eq τ hd g] using hz'
     rw[hpt_act g τ hd] at hp';exact ⟨hd,hz,hp'⟩
   . rintro ⟨hd,hz,hp'⟩
     have hz':zx F (fun j=>R.act g (τ j)):=by simpa[zx,za9 R.act F hF_eq τ hd g] using hz
     rw[← hpt_act g τ hd] at hp';exact ⟨hdet_iff.mpr hd,hz',hp'⟩
  have hid:=wa (by omega:1≤ q+2) R pred hpred_act f hf_act
  dsimp only at hid
  have hid_rhs:(∑ qτ:Quotient (qj R),
   if (zd F (Quotient.out qτ)).det≠ 0/\zx F (Quotient.out qτ)/\P_pt (ptOf (Quotient.out qτ)) then
    R.faceCoeff (Quotient.out qτ)*f (Quotient.out qτ) else 0) =
   ∑ qτ:Quotient (qj R),
    @ite _ (pred (Quotient.out qτ)) (Classical.decPred pred (Quotient.out qτ))
     (R.faceCoeff (Quotient.out qτ)*f (Quotient.out qτ)) 0 :=
   sum_congr rfl fun qτ _ => by congr 1
  rw[hid_rhs,← hid,← sum_sub_distrib,← sum_neg_distrib];dsimp only[A,B,w]
  rw[Equiv.sum_comp eIdx (fun x:{q_orb // q_orb∈activeOrbs} =>
   (if P_pt (ptOf fun j=>(Quotient.out x.1).1 ((kneg x).succAbove j)) then R.ori (Quotient.out x.1).1 else 0) -
   (if P_pt (ptOf fun j=>(Quotient.out x.1).1 ((kpos x).succAbove j)) then R.ori (Quotient.out x.1).1 else 0))]
  rw[← sum_subset (Finset.subset_univ activeOrbs)]
  . rw[← sum_attach activeOrbs]
    refine sum_congr rfl fun q_orb _ => ?_
    set kp:=kpos q_orb
    set kn:=kneg q_orb
    have hinner:(∑ k:Fin (q+3),
     @ite _ (pred (fun j=>(Quotient.out q_orb.1).1 (k.succAbove j)))
      (Classical.decPred pred _)
      (((-1:ZMod (q+1)) ^ k.val)*f (fun j=>(Quotient.out q_orb.1).1 (k.succAbove j))) 0) =
     (if P_pt (ptOf (fun j=>(Quotient.out q_orb.1).1 (kp.succAbove j))) then (1:ZMod (q+1)) else 0) -
     (if P_pt (ptOf (fun j=>(Quotient.out q_orb.1).1 (kn.succAbove j))) then (1:ZMod (q+1)) else 0):=by
     rw[← sum_subset (Finset.subset_univ ({kp,kn}:Finset (Fin (q+3))))]
     . rw[sum_pair (hk_ne q_orb)]
       have hdp:(zd F (fun j=>(Quotient.out q_orb.1).1 (kp.succAbove j))).det≠ 0 :=hF_det _ (Quotient.out q_orb.1).2 kp
       have hdn:(zd F (fun j=>(Quotient.out q_orb.1).1 (kn.succAbove j))).det≠ 0 :=hF_det _ (Quotient.out q_orb.1).2 kn
       have hzp:zx F (fun j=>(Quotient.out q_orb.1).1 (kp.succAbove j)):=(hk_iff q_orb kp).mpr (Or.inl rfl)
       have hzn:zx F (fun j=>(Quotient.out q_orb.1).1 (kn.succAbove j)):=(hk_iff q_orb kn).mpr (Or.inr rfl)
       have hsp:((-1:ZMod (q+1)) ^ kp.val)*f (fun j=>(Quotient.out q_orb.1).1 (kp.succAbove j))=1:=by
        simp only[f,if_pos hdp];have h1:=congrArg (Int.cast:ℤ->ZMod (q+1)) (hk_pos q_orb);simpa using h1
       have hsn:((-1:ZMod (q+1)) ^ kn.val)*f (fun j=>(Quotient.out q_orb.1).1 (kn.succAbove j))=-1:=by
        simp only[f,if_pos hdn];have h1:=congrArg (Int.cast:ℤ->ZMod (q+1)) (hk_neg q_orb);simpa using h1
       have htp:(@ite _ (pred (fun j=>(Quotient.out q_orb.1).1 (kp.succAbove j))) (Classical.decPred pred _)
        (((-1:ZMod (q+1)) ^ kp.val)*f (fun j=>(Quotient.out q_orb.1).1 (kp.succAbove j))) 0) =
        if P_pt (ptOf (fun j=>(Quotient.out q_orb.1).1 (kp.succAbove j))) then 1 else 0:=by
        by_cases hp':P_pt (ptOf (fun j=>(Quotient.out q_orb.1).1 (kp.succAbove j)))
        . rw[if_pos ⟨hdp,hzp,hp'⟩,if_pos hp',hsp]
        . rw[if_neg (fun h=>hp' h.2.2),if_neg hp']
       have htn:(@ite _ (pred (fun j=>(Quotient.out q_orb.1).1 (kn.succAbove j))) (Classical.decPred pred _)
        (((-1:ZMod (q+1)) ^ kn.val)*f (fun j=>(Quotient.out q_orb.1).1 (kn.succAbove j))) 0) =
        if P_pt (ptOf (fun j=>(Quotient.out q_orb.1).1 (kn.succAbove j))) then -1 else 0:=by
        by_cases hn':P_pt (ptOf (fun j=>(Quotient.out q_orb.1).1 (kn.succAbove j)))
        . rw[if_pos ⟨hdn,hzn,hn'⟩,if_pos hn',hsn]
        . rw[if_neg (fun h=>hn' h.2.2),if_neg hn']
       rw[htp,htn]
       split_ifs <;> ring
     . intro k _ hnot
       simp only[Finset.mem_insert,Finset.mem_singleton,not_or] at hnot
       have hnz:¬ zx F (fun j=>(Quotient.out q_orb.1).1 (k.succAbove j)):=by
        rw[hk_iff q_orb k];push Not;exact hnot
       rw[if_neg];rintro ⟨_,hz,_⟩;exact hnz hz
    rw[hinner]
    change (if P_pt (ptOf (fun j=>(Quotient.out q_orb.1).1 (kn.succAbove j))) then R.ori (Quotient.out q_orb.1).1 else 0) -
     (if P_pt (ptOf (fun j=>(Quotient.out q_orb.1).1 (kp.succAbove j))) then R.ori (Quotient.out q_orb.1).1 else 0)=_
    split_ifs <;> ring
  . intro q_orb _ hnot
    have hnone:∀ k:Fin (q+3),¬ zx F (fun j=>(Quotient.out q_orb).1 (k.succAbove j)):=by
     intro k hk;exact hnot (mem_filter.mpr ⟨Finset.mem_univ _,⟨k,hk⟩⟩)
    have h0:(∑ k:Fin (q+3),
     @ite _ (pred (fun j=>(Quotient.out q_orb).1 (k.succAbove j))) (Classical.decPred pred _)
      (((-1:ZMod (q+1)) ^ k.val)*f (fun j=>(Quotient.out q_orb).1 (k.succAbove j))) 0)=0 :=
     sum_eq_zero fun k _ => if_neg (fun h=>hnone k h.2.1)
    rw[h0,mul_zero,neg_zero]
 have hbounds:∀ i:Fin activeOrbs.card,
  -1< (A i).1/\(A i).1< 1/\-1< (B i).1/\(B i).1< 1 ∧
  0≤ (A i).2/\(A i).2≤ 1/\0≤ (B i).2/\(B i).2≤ 1:=by
  intro i
  have hA:=hpt_bounds _ (hF_det _ (Quotient.out (eIdx i).1).2 (kneg (eIdx i)))
   ((hk_iff (eIdx i) (kneg (eIdx i))).mpr (Or.inr rfl))
  have hB:=hpt_bounds _ (hF_det _ (Quotient.out (eIdx i).1).2 (kpos (eIdx i)))
   ((hk_iff (eIdx i) (kpos (eIdx i))).mpr (Or.inl rfl))
  exact ⟨hA.1,hA.2.1,hB.1,hB.2.1,hA.2.2.1,hA.2.2.2.1,hB.2.2.1,hB.2.2.2.1⟩
 have hcycle:∀ q₀:ℝ × ℝ,0< q₀.2->q₀.2< 1->
  (∑ i:Fin activeOrbs.card,if A i=q₀ then w i else 0) -
  (∑ i:Fin activeOrbs.card,if B i=q₀ then w i else 0)=0:=by
  intro q₀ hq0_lo hq0_hi
  rw[hbridge (fun x=>x=q₀),neg_eq_zero]
  refine sum_eq_zero fun qτ _ => ?_
  split_ifs with hc
  . rcases hc with ⟨hdet,hz,hpt_eq⟩
    set τ:=Quotient.out qτ
    have hbd:=hpt_bounds τ hdet hz
    have hnbdry:¬ R.isBdry τ:=by
     have hpt2:(ptOf τ).2=q₀.2:=congrArg Prod.snd hpt_eq
     rintro (h0 | hM' | ⟨τ_Q,t,r,hbdQ,hst⟩)
     . have:=hbd.2.2.2.2.1.mpr h0;linarith
     . have:=hbd.2.2.2.2.2.mpr hM';linarith
     . rcases hbdQ with h0y | hNy | ⟨_,_,_,hfalse,_⟩
       . have ⟨_,hval⟩:=qk F τ hdet
         have h0:=congrFun hval 0;simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h0
         have hneg_sum:∑ j:Fin (q+2),zw F τ j*F (τ j) 0< 0 :=
          Finset.sum_neg (fun j _ => mul_neg_of_pos_of_neg (hz j) (by
           have h2:(τ j).1.2=⟨0,Nat.zero_lt_succ N⟩:=by
            apply Fin.ext;rw[hst];simp only[zc];split_ifs <;> exact h0y _
           rw[show τ j=(((τ j).1.1,⟨0,Nat.zero_lt_succ N⟩),(τ j).2) from
            Prod.ext (Prod.ext rfl h2) rfl]
           exact hF_neg _ _ 0)) ⟨0,Finset.mem_univ 0⟩
         linarith
       . have ⟨_,hval⟩:=qk F τ hdet
         have h0:=congrFun hval 0;simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h0
         have hpos_sum:0< ∑ j:Fin (q+2),zw F τ j*F (τ j) 0 :=
          sum_pos (fun j _ => mul_pos (hz j) (by
           have h2:(τ j).1.2=⟨N,Nat.lt_succ_self N⟩:=by
            apply Fin.ext;rw[hst];simp only[zc];split_ifs <;> exact hNy _
           rw[show τ j=(((τ j).1.1,⟨N,Nat.lt_succ_self N⟩),(τ j).2) from
            Prod.ext (Prod.ext rfl h2) rfl]
           exact hF_pos _ _ 0)) ⟨0,Finset.mem_univ 0⟩
         linarith
       . exact (wq K₀ hclosed m _ hfalse).elim
    have hfc0:R.faceCoeff τ=0:=R.bdry_mod_p τ hnbdry;rw[hfc0,zero_mul]
  . rfl
 have hbot_nz:(∑ i:Fin activeOrbs.card,if (A i).2=0 then w i else 0) -
  (∑ i:Fin activeOrbs.card,if (B i).2=0 then w i else 0)≠ 0:=by
  rw[hbridge (fun x=>x.2=0)]
  let F₀:Q.V->Fin (q+1)->ℝ:=fun v=>F (v,⟨0,Nat.zero_lt_succ M⟩)
  let embBot:Quotient (z4 Q)->Quotient (qj R):=fun qω =>
   Quotient.mk (qj R) (fun j=>((Quotient.out qω).1 j,⟨0,Nat.zero_lt_succ M⟩))
  have hembBot_inj:Function.Injective embBot:=fun q₁ q₂ h=>by
   obtain ⟨g,hg⟩:=Quotient.exact h;rw[← Quotient.out_eq q₁,← Quotient.out_eq q₂]
   exact Quotient.sound ⟨g,funext fun j=>congrArg Prod.fst (congrFun hg j)⟩
  have hbot_mem:∀ τ:Fin (q+2)->R.V,(∀ j,(τ j).2.val=0)->R.faceCoeff τ≠ 0->
   (fun j=>(τ j).1)∈Q.top:=by
   intro τ h0 hnz
   by_contra hnot;apply hnz
   refine sum_eq_zero fun E hE=>sum_eq_zero fun k _ => ?_
   rw[if_neg];intro hm;obtain ⟨⟨⟨ω,hω⟩,t,r⟩,_,rfl⟩:=Finset.mem_image.mp hE
   have hrlast:t.val=0/\r=Fin.last (q+1)/\k=Fin.last (q+2):=by
    by_contra hne
    have hex_a:∃ a:Fin (q+3),(t.val≠ 0\/r.val< a.val)/\a≠ k:=by
     by_cases ht:t.val≠ 0
     . by_cases hk0:k.val=0
       . exact ⟨⟨1,by omega⟩,Or.inl ht,fun h=>by have h1:(1:ℕ)=k.val:=congrArg Fin.val h;omega⟩
       . exact ⟨0,Or.inl ht,fun h=>hk0 (by rw[← h];rfl)⟩
     . push Not at ht
       by_cases hr:r.val=q+1
       . exact ⟨Fin.last (q+2),Or.inr (by simp[Fin.last]),fun hk=>hne ⟨ht,Fin.ext hr,hk.symm⟩⟩
       . by_cases hk:k.val=q+2
         . exact ⟨⟨q+1,by omega⟩,Or.inr (by change r.val< q+1;omega),fun h=>by have h1:q+1=k.val:=congrArg Fin.val h;omega⟩
         . exact ⟨Fin.last (q+2),Or.inr (by simp[Fin.last]),fun h=>hk (by rw[← h];rfl)⟩
    obtain ⟨a,ha_cond,ha_ne⟩:=hex_a;obtain ⟨ja,hja⟩:=Fin.exists_succAbove_eq ha_ne;have hta:=h0 ja
    rw[← congrArg (fun x=>(x ja).2.val) hm] at hta
    dsimp only at hta;rw[hja] at hta
    simp only[zc] at hta
    by_cases ha_le:a.val≤ r.val
    . rw[dif_pos ha_le] at hta;dsimp only at hta;rcases ha_cond with ht | hgt <;> omega
    . rw[dif_neg ha_le] at hta;dsimp only at hta;omega
   rcases hrlast with ⟨_,rfl,rfl⟩
   have hω_eq:ω=fun j=>(τ j).1:=by
    funext j
    have hj:=congrArg (fun x=>(x j).1) hm
    dsimp at hj
    have h1:(zc ω t (Fin.last (q+1)) ((Fin.last (q+2)).succAbove j)).1=ω j:=by
     rw[congrFun (Fin.succAbove_last (n:=q+2)) j];simp only[zc,Fin.val_castSucc,Fin.val_last,Nat.le_of_lt_succ j.isLt,↓reduceDIte,Fin.eta]
    exact h1.symm.trans hj
   exact hnot (hω_eq ▸ hω)
  have hdet_bot:∀ ω∈Q.top,(zd F₀ ω).det≠ 0:=fun ω hω=>by
   let E:=zc ω (⟨0,by omega⟩:Fin M) (Fin.last (q+1))
   have hE:E∈R.top:=Finset.mem_image.mpr
    ⟨(⟨ω,hω⟩,(⟨0,by omega⟩:Fin M),Fin.last (q+1)),Finset.mem_univ _,rfl⟩
   have hface_eq:(fun j:Fin (q+2)=>E ((Fin.last (q+2)).succAbove j)) =
    fun j=>(ω j,⟨0,Nat.zero_lt_succ M⟩):=by
    funext j;rw[congrFun (Fin.succAbove_last (n:=q+2)) j];simp only[E,zc,Fin.val_castSucc,Fin.val_last,Nat.le_of_lt_succ j.isLt,↓reduceDIte,Fin.eta]
   have h1:=hF_det E hE (Fin.last (q+2));rwa[hface_eq] at h1
  have hface_bot:∀ ω∈Q.top,∀ r:Fin (q+2),(qv F₀ (fun j=>ω (r.succAbove j))).det≠ 0:=fun ω hω r=>by
   let E:=zc ω (⟨0,by omega⟩:Fin M) (Fin.last (q+1))
   have hE:E∈R.top:=Finset.mem_image.mpr
    ⟨(⟨ω,hω⟩,(⟨0,by omega⟩:Fin M),Fin.last (q+1)),Finset.mem_univ _,rfl⟩
   have hface_eq:(fun j:Fin (q+1)=>E ((Fin.last (q+2)).succAbove (r.succAbove j))) =
    fun j=>(ω (r.succAbove j),⟨0,Nat.zero_lt_succ M⟩):=by
    funext j;rw[congrFun (Fin.succAbove_last (n:=q+2)) (r.succAbove j)];simp only[E,zc,Fin.val_castSucc,Fin.val_last,Nat.le_of_lt_succ (r.succAbove j).isLt,↓reduceDIte,Fin.eta]
   have h1:=hF_face E hE (Fin.last (q+2)) r;rwa[hface_eq] at h1
  have hsum_eq:(∑ qτ:Quotient (qj R),
   if (zd F (Quotient.out qτ)).det≠ 0/\zx F (Quotient.out qτ)/\(ptOf (Quotient.out qτ)).2=0 then
    R.faceCoeff (Quotient.out qτ)*f (Quotient.out qτ) else 0)=-zq Q F₀:=by
   dsimp only[zq];rw[← sum_subset (Finset.subset_univ (Finset.univ.image embBot))]
   . rw[sum_image (fun a _ b _ h=>hembBot_inj h),← sum_neg_distrib]
     refine sum_congr rfl fun qω _ => ?_
     obtain ⟨g,hg⟩:=Quotient.exact (Quotient.out_eq (embBot qω))
     have hdet0:(zd F (fun j=>((Quotient.out qω).1 j,⟨0,Nat.zero_lt_succ M⟩))).det≠ 0 :=hdet_bot (Quotient.out qω).1 (Quotient.out qω).2
     have hdet_out:(zd F (Quotient.out (embBot qω))).det≠ 0:=by
      have h1:=wc R.act F hF_eq (Quotient.out (embBot qω)) g;rw[hg] at h1
      exact fun h0=>hdet0 (by rw[h1,h0,mul_zero])
     have hfc_eq:R.faceCoeff (Quotient.out (embBot qω))=-Q.ori (Quotient.out qω).1:=by
      rw[← R.faceCoeff_act g,hg];exact w1 Q M hM (Quotient.out qω).1 (Quotient.out qω).2
     have hf_eq:f (Quotient.out (embBot qω))=((zh F₀ (Quotient.out qω).1:ℤ):ZMod (q+1)):=by
      rw[← hf_act g,hg];simp only[f,if_pos hdet0];rfl
     have hhz_iff:zx F (Quotient.out (embBot qω)) ↔ zx F₀ (Quotient.out qω).1:=by
      have hsol:=za9 R.act F hF_eq (Quotient.out (embBot qω)) hdet_out g;rw[hg] at hsol;simp only[zx,← hsol];rfl
     by_cases hz0:zx F₀ (Quotient.out qω).1
     . have hz_out:zx F (Quotient.out (embBot qω)):=hhz_iff.mpr hz0
       have h2_out:(ptOf (Quotient.out (embBot qω))).2=0 :=
        (hpt_bounds _ hdet_out hz_out).2.2.2.2.1.mpr fun j=>by
         have:=congrArg (fun x=>(x j).2.val) hg;exact this
       rw[if_pos ⟨hdet_out,hz_out,h2_out⟩,hfc_eq,hf_eq];ring
     . rw[if_neg (fun h=>hz0 (hhz_iff.mp h.2.1))]
       simp[zh,hz0]
   . intro qτ _ hnot
     split_ifs with hc
     . rcases hc with ⟨hdet,hz,h20⟩
       have hall0:=(hpt_bounds (Quotient.out qτ) hdet hz).2.2.2.2.1.mp h20
       by_cases hfc:R.faceCoeff (Quotient.out qτ)=0
       . rw[hfc,zero_mul]
       . exfalso;apply hnot
         have hmem:=hbot_mem (Quotient.out qτ) hall0 hfc
         refine Finset.mem_image.mpr ⟨Quotient.mk (z4 Q) ⟨_,hmem⟩,Finset.mem_univ _,?_⟩
         obtain ⟨g,hg⟩:=Quotient.exact (Quotient.out_eq (Quotient.mk (z4 Q) ⟨fun j=>((Quotient.out qτ) j).1,hmem⟩))
         have hq_eq:embBot (Quotient.mk (z4 Q) ⟨fun j=>((Quotient.out qτ) j).1,hmem⟩)=qτ:=by
          dsimp only[embBot]
          conv_rhs=>rw[← Quotient.out_eq qτ]
          exact Quotient.sound ⟨g,funext fun j=>Prod.ext (congrFun hg j) (Fin.ext (hall0 j).symm)⟩
         exact hq_eq
     . rfl
  rw[hsum_eq,neg_neg]
  exact w4 hp m N hN F₀ (fun g v=>hF_eq g (v,⟨0,Nat.zero_lt_succ M⟩))
   hdet_bot hface_bot (fun w i=>hF_neg w _ i) (fun w i=>hF_pos w _ i)
 obtain ⟨s,hs,i,hseg⟩:=zai (by norm_num:(0:ℝ)< 1) A B w hbounds hcycle hbot_nz
  γ hγ_cont hγ_in hγ0 hγ1
 obtain ⟨u,v,hu,hv,huv,hpt⟩:=hseg;let E:=(Quotient.out (eIdx i).1).1;have hE:E∈R.top:=(Quotient.out (eIdx i).1).2
 set kn:=kneg (eIdx i)
 set kp:=kpos (eIdx i)
 have hdn:(zd F (fun j=>E (kn.succAbove j))).det≠ 0:=hF_det E hE kn
 have hdp:(zd F (fun j=>E (kp.succAbove j))).det≠ 0:=hF_det E hE kp
 have hzn:zx F (fun j=>E (kn.succAbove j)):=(hk_iff (eIdx i) kn).mpr (Or.inr rfl)
 have hzp:zx F (fun j=>E (kp.succAbove j)):=(hk_iff (eIdx i) kp).mpr (Or.inl rfl)
 let lam:Fin (q+3)->ℝ:=fun k =>
  u*(∑ j:Fin (q+2),if kn.succAbove j=k then zw F (fun r=>E (kn.succAbove r)) j else 0) +
  v*(∑ j:Fin (q+2),if kp.succAbove j=k then zw F (fun r=>E (kp.succAbove r)) j else 0)
 have hlam_nn:∀ k:Fin (q+3),0≤ lam k:=fun k =>
  add_nonneg (mul_nonneg hu (sum_nonneg fun j _ => by split_ifs;exact (hzn j).le;exact le_rfl))
   (mul_nonneg hv (sum_nonneg fun j _ => by split_ifs;exact (hzp j).le;exact le_rfl))
 have hlam_sum_f:∀ {G:Type} [AddCommGroup G] [Module ℝ G] (g:R.V->G),
  ∑ k:Fin (q+3),lam k•g (E k) =
  u•(∑ j:Fin (q+2),zw F (fun r=>E (kn.succAbove r)) j•g (E (kn.succAbove j))) +
  v•(∑ j:Fin (q+2),zw F (fun r=>E (kp.succAbove r)) j•g (E (kp.succAbove j))):=by
  intro G _ _ g;simp only[lam,add_smul,sum_add_distrib]
  congr 1
  . simp_rw[mul_sum,sum_smul,mul_ite,mul_zero,ite_smul,zero_smul]
    rw[sum_comm,smul_sum]
    refine sum_congr rfl fun j _ => by simp[mul_smul]
  . simp_rw[mul_sum,sum_smul,mul_ite,mul_zero,ite_smul,zero_smul]
    rw[sum_comm,smul_sum]
    refine sum_congr rfl fun j _ => by simp[mul_smul]
 refine ⟨s,hs,E,hE,lam,hlam_nn,?_,?_,?_⟩
 . have h:=hlam_sum_f (G:=ℝ) (fun _ => (1:ℝ))
   simp only[smul_eq_mul,mul_one,(qk F _ hdn).1,(qk F _ hdp).1] at h;linarith
 . rw[hlam_sum_f F,(qk F _ hdn).2,(qk F _ hdp).2,smul_zero,smul_zero,add_zero]
 . rw[hlam_sum_f projYT];exact hpt
instance {p:ℕ}:TopologicalSpace (zn p):=⊥
instance {p:ℕ}:DiscreteTopology (zn p):=⟨rfl⟩
abbrev wv (p:ℕ):=zn p × {lam:Fin p->ℝ // (∀ r,0≤ lam r)/\∑ r,lam r=1}
lemma zck (p:ℕ) :
 IsCompact {lam:Fin p->ℝ | (∀ r,0≤ lam r)/\∑ r,lam r=1}:=by
 have hsub:{lam:Fin p->ℝ | (∀ r,0≤ lam r)/\∑ r,lam r=1} ⊆
  Set.pi Set.univ (fun _ : Fin p=>Set.Icc (0:ℝ) 1):=by
  intro lam ⟨hnn,hsum⟩ k _
  exact ⟨hnn k,by have:=single_le_sum (fun j _ => hnn j) (Finset.mem_univ k);linarith⟩
 have hcl:IsClosed {lam:Fin p->ℝ | (∀ r,0≤ lam r)/\∑ r,lam r=1}:=by
  have h1:IsClosed {lam:Fin p->ℝ | ∀ r,0≤ lam r}:=by
   rw[show {lam:Fin p->ℝ | ∀ r,0≤ lam r}=⋂ r,{lam | 0≤ lam r} by ext;simp]
   exact isClosed_iInter fun r=>isClosed_le continuous_const (continuous_apply r)
  have h2:IsClosed {lam:Fin p->ℝ | ∑ r,lam r=1} :=isClosed_eq (continuous_finsetSum Finset.univ fun r _ => continuous_apply r) continuous_const
  exact h1.inter h2
 exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub
instance {p:ℕ}:CompactSpace (wv p):=by
 let _ : CompactSpace {lam:Fin p->ℝ // (∀ r,0≤ lam r)/\∑ r,lam r=1} :=isCompact_iff_compactSpace.mp (zck p);exact inferInstance
noncomputable def zg {p:ℕ} (d:wv p):{x:Fin p->Plane // Function.Injective x} :=
 ⟨fun i=>∑ r:Fin p,d.2.1 r•zk (d.1.v r) i,zbw d.1.v d.1.mono d.2.1 d.2.2.1 d.2.2.2⟩
lemma qw (p:ℕ):Continuous (zg (p:=p)):=by
 refine Continuous.subtype_mk (continuous_pi fun i=>continuous_finsetSum Finset.univ fun r _ => ?_) _
 exact ((continuous_apply r).comp (continuous_subtype_val.comp continuous_snd)).smul
  ((continuous_of_discreteTopology (f:=fun σ:zn p=>zk (σ.v r) i)).comp continuous_fst)
lemma zcz {q:ℕ} (v:z2 (q+1)) :
 ∃ σ:zn (q+1),∃ r:Fin (q+1),σ.v r=v:=by
 classical
 let k:=v.2.card;let A:=v.2;let B:=Finset.univ \ v.2
 have hk_le:k≤ q:=by simpa[k] using Finset.card_le_univ v.2
 have hB_card:B.card=q - k:=by
  rw[card_sdiff,Finset.inter_eq_left.mpr (Finset.subset_univ _),card_univ,Fintype.card_fin];change q+1 - 1 - k=q - k;omega
 let eA:Fin k ↪o Fin q:=A.orderEmbOfFin rfl;let eB:Fin (q - k) ↪o Fin q:=B.orderEmbOfFin hB_card
 let S_of:Fin (q+1)->Finset (Fin q):=fun r =>
  if hr:r.val≤ k then
   (Finset.univ.filter (fun j:Fin k=>j.val< r.val)).image eA
  else
   A∪(Finset.univ.filter (fun j:Fin (q - k)=>j.val< r.val - k)).image eB
 have hS_sub:∀ r₁ r₂:Fin (q+1),r₁≤ r₂->S_of r₁⊆S_of r₂:=by
  intro r₁ r₂ h12 x hx;dsimp only[S_of] at hx ⊢
  by_cases h1:r₁.val≤ k <;> by_cases h2:r₂.val≤ k <;> simp only[h1,h2,↓reduceDIte] at hx ⊢
  . obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hx
    have hj1:=(mem_filter.mp hj).2;exact Finset.mem_image.mpr ⟨j,mem_filter.mpr ⟨Finset.mem_univ _,lt_of_lt_of_le hj1 h12⟩,rfl⟩
  . obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hx
    exact Finset.mem_union_left _ (Finset.orderEmbOfFin_mem A rfl j)
  . exfalso;have:r₁.val≤ r₂.val:=h12;omega
  . rcases Finset.mem_union.mp hx with hxA | hxB
    . exact Finset.mem_union_left _ hxA
    . obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hxB
      have hj1:=(mem_filter.mp hj).2;have hle:r₁.val - k≤ r₂.val - k:=Nat.sub_le_sub_right h12 k
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
       ⟨j,mem_filter.mpr ⟨Finset.mem_univ _,lt_of_lt_of_le hj1 hle⟩,rfl⟩)
 have hS_card:∀ r:Fin (q+1),(S_of r).card=r.val:=by
  intro r;dsimp only[S_of]
  split_ifs with hr
  . rw[card_image_of_injective _ eA.injective,z8 k r.val hr]
  . have hdisj:Disjoint A ((Finset.univ.filter (fun j:Fin (q - k)=>j.val< r.val - k)).image eB):=by
     rw[Finset.disjoint_left];intro x hxA hxB;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hxB;have hmemB:eB j∈B:=Finset.orderEmbOfFin_mem B hB_card j;exact (mem_sdiff.mp hmemB).2 hxA
    rw[Finset.card_union_of_disjoint hdisj,card_image_of_injective _ eB.injective,z8 (q - k) (r.val - k) (by have:=r.isLt;omega)]
    change k+(r.val - k)=r.val;omega
 have hS_k:S_of ⟨k,by omega⟩=v.2:=by
  dsimp only[S_of];rw[dif_pos le_rfl]
  apply Finset.eq_of_subset_of_card_le
  . intro x hx
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hx;exact Finset.orderEmbOfFin_mem A rfl j
  . rw[card_image_of_injective _ eA.injective,z8 k k le_rfl]
 let σ:zn (q+1):={
  v:=fun r=>(v.1,S_of r)
  card_eq:=hS_card
  mono:=fun r₁ r₂ h12=>⟨fun i j hij=>by
   obtain ⟨hpos,c,hcS,hci,hcj⟩:=z9 _ |>.mp hij;exact (z9 _).mpr ⟨hpos,c,hS_sub r₁ r₂ h12 hcS,hci,hcj⟩,
   fun _ _ _ h=>h⟩
 }
 exact ⟨σ,⟨k,by omega⟩,Prod.ext rfl hS_k⟩
lemma zco {q:ℕ} (hp:(q+1).Prime) :
 let K₀:=wh q hp
 let hclosed:∀ τ,¬ K₀.isBdry τ:=fun _ h=>h
 ∀ (m:ℕ) (w:(zr K₀ hclosed m).V),∃ σ∈K₀.top,∀ u:K₀.V,zv K₀ hclosed m w u≠ 0->u∈Set.range σ
 | 0,w=>by
  dsimp only[zr,ww] at w;obtain ⟨σ,r,hr⟩:=zcz w
  refine ⟨σ.v,Finset.mem_image.mpr ⟨σ,Finset.mem_univ _,rfl⟩,fun u hu=>?_⟩
  dsimp only[zv] at hu
  by_cases h:u=w
  . exact ⟨r,hr.trans h.symm⟩
  . exact (hu (if_neg h)).elim
 | m+1,A=>by
  obtain ⟨s,hs,hsub⟩:=A.2.2
  obtain ⟨σ,hσ,hsupp⟩:=qm (wh q hp) (fun _ h=>h) m s hs
  refine ⟨σ,hσ,fun u hu=>?_⟩
  change ((A.val.card:ℝ)⁻¹*∑ w∈A.val,zv (wh q hp) (fun _ h=>h) m w u)≠ 0 at hu
  have hsum_ne:∑ w∈A.val,zv (wh q hp) (fun _ h=>h) m w u≠ 0:=right_ne_zero_of_mul hu
  obtain ⟨w,hwA,hwu⟩:=exists_ne_zero_of_sum_ne_zero hsum_ne;obtain ⟨j,rfl⟩:=hsub w hwA;exact hsupp j u hwu
set_option maxHeartbeats 600000 in
theorem zcl {p:ℕ} (hp:p.Prime)
 (T:{x:Fin p->Plane // Function.Injective x}->Set.Icc (-1:ℝ) 1->Set.Icc (0:ℝ) 1->Fin p->ℝ)
 (hT_cont:Continuous (fun q:{x:Fin p->Plane // Function.Injective x} × Set.Icc (-1:ℝ) 1 × Set.Icc (0:ℝ) 1 =>
  T q.1 q.2.1 q.2.2))
 (hT_eq:∀ (g:ZMod p) (x:{x:Fin p->Plane // Function.Injective x}) y t,
  let _ : NeZero p:=⟨hp.ne_zero⟩
  T ⟨fun i=>x.1 (((finRotate p) ^ g.val).symm i),x.2.comp ((finRotate p) ^ g.val).symm.injective⟩ y t =zl g (T x y t))
 (hT_neg:∀ x t i,T x ⟨-1,by norm_num,by norm_num⟩ t i< 0)
 (hT_pos:∀ x t i,0< T x ⟨1,by norm_num,by norm_num⟩ t i)
 (γ:ℝ->ℝ × ℝ) (hγ_cont:ContinuousOn γ (Set.Icc 0 1))
 (hγ_in:∀ s∈Set.Icc (0:ℝ) 1,(γ s).1∈Set.Icc (-1:ℝ) 1/\(γ s).2∈Set.Icc (0:ℝ) 1)
 (hγ0:(γ 0).1=-1) (hγ1:(γ 1).1=1) :
 ∃ s∈Set.Icc (0:ℝ) 1,∃ d:wv p,
  ∃ hs1:(γ s).1∈Set.Icc (-1:ℝ) 1,∃ hs2:(γ s).2∈Set.Icc (0:ℝ) 1,T (zg d) ⟨(γ s).1,hs1⟩ ⟨(γ s).2,hs2⟩=0:=by
 classical
 obtain ⟨q,rfl⟩:∃ q,p=q+1:=⟨p - 1,(Nat.sub_add_cancel hp.one_lt.le).symm⟩;let S_P:Set {x:Fin (q+1)->Plane // Function.Injective x}:=Set.range (zg (p:=q+1));have hSP_comp:IsCompact S_P:=isCompact_range (qw (q+1))
 have huc:UniformContinuousOn
  (fun z:{x:Fin (q+1)->Plane // Function.Injective x} × Set.Icc (-1:ℝ) 1 × Set.Icc (0:ℝ) 1 =>
   T z.1 z.2.1 z.2.2)
  (S_P ×ˢ Set.univ ×ˢ Set.univ) :=
  (hSP_comp.prod (isCompact_univ.prod isCompact_univ)).uniformContinuousOn_of_continuous hT_cont.continuousOn
 have hDom_ne:(Set.univ:Set (wv (q+1) × Set.Icc (0:ℝ) 1)).Nonempty :=
  ⟨((ze (q+1),⟨Pi.single 0 1,fun r=>by simp[Pi.single_apply];split_ifs <;> norm_num,by simp⟩),⟨0,le_rfl,by norm_num⟩),Set.mem_univ _⟩
 have hη_neg:∀ i:Fin (q+1),∃ η> 0,∀ (d:wv (q+1)) (t:Set.Icc (0:ℝ) 1),
  T (zg d) ⟨-1,by norm_num,by norm_num⟩ t i≤ -η:=by
  intro i
  let g:wv (q+1) × Set.Icc (0:ℝ) 1->ℝ :=fun z=>-T (zg z.1) ⟨-1,by norm_num,by norm_num⟩ z.2 i
  have hg_cont:Continuous g :=
   ((continuous_apply i).comp (hT_cont.comp ((qw (q+1) |>.comp continuous_fst).prodMk
    (continuous_const.prodMk continuous_snd)))).neg
  obtain ⟨z₀,_,hz0_min⟩:=isCompact_univ.exists_isMinOn hDom_ne hg_cont.continuousOn
  exact ⟨g z₀,neg_pos.mpr (hT_neg _ _ i),fun d t=>by have:=hz0_min (Set.mem_univ (d,t));dsimp[g] at this;linarith⟩
 have hη_pos:∀ i:Fin (q+1),∃ η> 0,∀ (d:wv (q+1)) (t:Set.Icc (0:ℝ) 1),
  η≤ T (zg d) ⟨1,by norm_num,by norm_num⟩ t i:=by
  intro i
  let g:wv (q+1) × Set.Icc (0:ℝ) 1->ℝ :=fun z=>T (zg z.1) ⟨1,by norm_num,by norm_num⟩ z.2 i
  have hg_cont:Continuous g :=
   (continuous_apply i).comp (hT_cont.comp ((qw (q+1) |>.comp continuous_fst).prodMk
    (continuous_const.prodMk continuous_snd)))
  obtain ⟨z₀,_,hz0_min⟩:=isCompact_univ.exists_isMinOn hDom_ne hg_cont.continuousOn
  exact ⟨g z₀,hT_pos _ _ i,fun d t=>hz0_min (Set.mem_univ (d,t))⟩
 choose η1 hη1_pos hη1_le using hη_neg;choose η2 hη2_pos hη2_ge using hη_pos;let ηSet:Finset ℝ:=(Finset.univ.image η1)∪(Finset.univ.image η2);have hηSet_ne:ηSet.Nonempty:=⟨η1 0,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩)⟩;let η:ℝ:=ηSet.min' hηSet_ne
 have hη_pos_val:0< η:=(Finset.lt_min'_iff ηSet hηSet_ne).mpr fun x hx=>by
  simp only[ηSet,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at hx
  rcases hx with ⟨i,rfl⟩ | ⟨i,rfl⟩
  . exact hη1_pos i
  . exact hη2_pos i
 let K₀:=wh q hp
 let hclosed:∀ τ,¬ K₀.isBdry τ:=fun _ h=>h
 let posFN:K₀.V->(Fin (q+1)->Plane):=zk;let D:ℝ:=1+∑ σ:zn (q+1),∑ i:Fin (q+1),∑ j:Fin (q+1),‖zk (σ.v i) - zk (σ.v j)‖
 have hD_pos:0< D:=by
  have:0≤ ∑ σ:zn (q+1),∑ i:Fin (q+1),∑ j:Fin (q+1),
   ‖zk (σ.v i) - zk (σ.v j)‖ :=
   sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  linarith
 have hD_bound:∀ σ∈K₀.top,∀ i j:Fin (q+1),‖posFN (σ i) - posFN (σ j)‖≤ D:=by
  intro σ hσ i j;obtain ⟨σ_ch,_,rfl⟩:=Finset.mem_image.mp hσ
  have h1:‖zk (σ_ch.v i) - zk (σ_ch.v j)‖ ≤
   ∑ b:Fin (q+1),‖zk (σ_ch.v i) - zk (σ_ch.v b)‖ :=
   single_le_sum (f:=fun b=>‖zk (σ_ch.v i) - zk (σ_ch.v b)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have h2:∑ b:Fin (q+1),‖zk (σ_ch.v i) - zk (σ_ch.v b)‖ ≤
   ∑ a:Fin (q+1),∑ b:Fin (q+1),‖zk (σ_ch.v a) - zk (σ_ch.v b)‖ :=
   single_le_sum (f:=fun a=>∑ b,‖zk (σ_ch.v a) - zk (σ_ch.v b)‖)
    (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have h3:∑ a:Fin (q+1),∑ b:Fin (q+1),‖zk (σ_ch.v a) - zk (σ_ch.v b)‖ ≤
   ∑ s:zn (q+1),∑ a:Fin (q+1),∑ b:Fin (q+1),‖zk (s.v a) - zk (s.v b)‖ :=
   single_le_sum (f:=fun s:zn (q+1)=>∑ a,∑ b,‖zk (s.v a) - zk (s.v b)‖)
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ σ_ch)
  change ‖zk (σ_ch.v i) - zk (σ_ch.v j)‖≤ D;linarith
 have hex_eps:∀ ε> 0,∃ s:Set.Icc (0:ℝ) 1,∃ d:wv (q+1),
  ∀ i:Fin (q+1),|T (zg d) ⟨(γ s.1).1,(hγ_in s.1 s.2).1⟩ ⟨(γ s.1).2,(hγ_in s.1 s.2).2⟩ i|< ε:=by
  intro ε hε
  obtain ⟨δ,hδ,hδ_uc⟩:=Metric.uniformContinuousOn_iff.mp huc (ε/2) (by positivity)
  have hpow_lim:Tendsto (fun m:ℕ=>((q:ℝ)/((q:ℝ)+1)) ^ m) atTop (nhds 0) :=tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by rw[div_lt_one (by positivity)];linarith)
  obtain ⟨m,hm⟩:=(Metric.tendsto_atTop.mp hpow_lim) (δ/D) (div_pos hδ hD_pos)
  have hm_lt:((q:ℝ)/((q:ℝ)+1)) ^ m*D< δ:=by
   have h1:=hm m le_rfl
   rw[Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at h1
   exact (lt_div_iff₀ hD_pos).mp h1
  let N:ℕ:=Nat.floor (2/δ)+1;have hN:1≤ N:=Nat.succ_le_succ (Nat.zero_le _)
  have hN_lt:2/(N:ℝ)< δ:=by
   have h1:2/δ< (N:ℝ):=by dsimp[N];push_cast;exact Nat.lt_floor_add_one _
   rw[div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
   have h2:=(div_lt_iff₀ hδ).mp h1;linarith
  let M:ℕ:=Nat.floor (1/δ)+1;have hM:1≤ M:=Nat.succ_le_succ (Nat.zero_le _)
  have hM_lt:1/(M:ℝ)< δ:=by
   have h1:1/δ< (M:ℝ):=by dsimp[M];push_cast;exact Nat.lt_floor_add_one _
   rw[div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
   have h2:=(div_lt_iff₀ hδ).mp h1;linarith
  let K:=zr K₀ hclosed m;let Q:=zo K N hN;let R:=zo Q M hM;let embedPos:K.V->(Fin (q+1)->Plane):=qx K₀ hclosed posFN m
  have hembed_in_SP:∀ w:K.V,∃ d:wv (q+1),(zg d).1=embedPos w:=by
   intro w;obtain ⟨σ,hσ,hsupp⟩:=zco hp m w;obtain ⟨σ_ch,_,rfl⟩:=Finset.mem_image.mp hσ
   let wt:Fin (q+1)->ℝ:=fun r=>zv K₀ hclosed m w (σ_ch.v r)
   have hwt_nn:∀ r,0≤ wt r:=fun r=>zax K₀ hclosed m w (σ_ch.v r)
   have hwt_sum:∑ r:Fin (q+1),wt r=1:=by
    rw[← zao K₀ hclosed m w];symm;let Sim:Finset K₀.V:=Finset.univ.image (σ_ch.v:Fin (q+1)->K₀.V);rw[← sum_subset (Finset.subset_univ Sim)]
    . rw[sum_image (fun a _ b _ h=>K₀.top_inj hσ h)]
    . intro u _ hnot
      by_contra hne
      obtain ⟨r,hr⟩:=hsupp u hne;exact hnot (Finset.mem_image.mpr ⟨r,Finset.mem_univ _,hr⟩)
   refine ⟨(σ_ch,⟨wt,hwt_nn,hwt_sum⟩),?_⟩
   dsimp only[zg,embedPos];rw[qa K₀ hclosed posFN m w];funext i;simp only[Finset.sum_apply,Pi.smul_apply];symm;let Sim:Finset K₀.V:=Finset.univ.image (σ_ch.v:Fin (q+1)->K₀.V);rw[← sum_subset (Finset.subset_univ Sim)]
   . rw[sum_image (fun a _ b _ h=>K₀.top_inj hσ h)]
   . intro u _ hnot
     have h0:zv K₀ hclosed m w u=0:=by
      by_contra hne;obtain ⟨r,hr⟩:=hsupp u hne
      exact hnot (Finset.mem_image.mpr ⟨r,Finset.mem_univ _,hr⟩)
     simp[h0]
  let embedPt:K.V->{x:Fin (q+1)->Plane // Function.Injective x}:=fun w =>
   ⟨embedPos w,by obtain ⟨d,hd⟩:=hembed_in_SP w;rw[← hd];exact (zg d).2⟩
  have hembed_SP:∀ w:K.V,embedPt w∈S_P:=fun w=>by
   obtain ⟨d,hd⟩:=hembed_in_SP w;exact ⟨d,Subtype.ext hd⟩
  have hembed_act:∀ (g:ZMod (q+1)) (w:K.V) (i:Fin (q+1)),
   (embedPt (K.act g w)).1 i=(embedPt w).1 (((finRotate (q+1)) ^ g.val).symm i):=by
   intro g w
   let actLin:ZMod (q+1)->(Fin (q+1)->Plane) →ₗ[ℝ] (Fin (q+1)->Plane):=fun g =>
    { toFun:=fun x i=>x (((finRotate (q+1)) ^ g.val).symm i)
      map_add':=fun _ _ => rfl
      map_smul':=fun _ _ => rfl }
   have hbase:∀ (g:ZMod (q+1)) (v:K₀.V),posFN (K₀.act g v)=actLin g (posFN v):=fun g v=>by
    funext i;have h1:=zcp (zi (q+1) g) v ((zi (q+1) g).symm i);rw[Equiv.apply_symm_apply] at h1;exact h1
   have hsd:=wr K₀ hclosed actLin posFN hbase m g w;intro i;exact congrFun hsd i
  have ht_in:∀ t:Fin (M+1),((t.val:ℝ)/(M:ℝ))∈Set.Icc (0:ℝ) 1:=fun t =>
   ⟨by positivity,(div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ t.isLt))⟩
  let F₀:R.V->Fin (q+1)->ℝ:=fun x =>
   T (embedPt x.1.1) ⟨qd N x.1.2,qq hN x.1.2⟩ ⟨(x.2.val:ℝ)/(M:ℝ),ht_in x.2⟩
  have hF0_eq:∀ (g:ZMod (q+1)) (x:R.V),F₀ (R.act g x)=zl g (F₀ x):=fun g x=>by
   have hpt:embedPt (K.act g x.1.1) =
    ⟨fun i=>(embedPt x.1.1).1 (((finRotate (q+1)) ^ g.val).symm i),(embedPt x.1.1).2.comp ((finRotate (q+1)) ^ g.val).symm.injective⟩ :=
    Subtype.ext (funext (hembed_act g x.1.1))
   change T (embedPt (K.act g x.1.1)) _ _ = _;rw[hpt];exact hT_eq g (embedPt x.1.1) _ _
  let ε_pert:ℝ:=min (ε/2) (η/2)
  have hε_pert_pos:0< ε_pert:=lt_min (by positivity) (by positivity)
  let R_simps:Finset (Fin (q+2)->R.V) :=R.top.biUnion fun E=>Finset.univ.image fun k:Fin (q+3)=>fun j:Fin (q+2)=>E (k.succAbove j)
  let R_faces:Finset (Fin (q+1)->R.V) :=R_simps.biUnion fun τ=>Finset.univ.image fun r:Fin (q+2)=>fun j:Fin (q+1)=>τ (r.succAbove j)
  obtain ⟨F',hF'_eq,hF'_close,hF'_face,hF'_det⟩:=qn R.act R.act_zero R.act_add R.act_free
   F₀ hF0_eq R_faces (fun τ hτ=>by
    obtain ⟨ω,hω,hτ'⟩:=Finset.mem_biUnion.mp hτ;obtain ⟨r,_,rfl⟩:=Finset.mem_image.mp hτ';obtain ⟨E,hE,hω'⟩:=Finset.mem_biUnion.mp hω;obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hω';intro g i j hij;have ⟨hg,h1⟩:=R.top_orbit_disjoint hE hij
    exact ⟨hg,Fin.succAbove_right_injective (Fin.succAbove_right_injective h1)⟩)
   R_simps (fun ω hω=>by
    obtain ⟨E,hE,hω'⟩:=Finset.mem_biUnion.mp hω;obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hω'
    exact q1 R E hE k)
   hε_pert_pos
  have hF'_neg:∀ (w:K.V) (t:Fin (M+1)) (i:Fin (q+1)),
   F' ((w,⟨0,Nat.zero_lt_succ N⟩),t) i< 0:=fun w t i=>by
   have hcl:=(abs_lt.mp (hF'_close ((w,⟨0,Nat.zero_lt_succ N⟩),t) i)).2;obtain ⟨d,hd⟩:=hembed_in_SP w;have hpt:embedPt w=zg d:=Subtype.ext hd.symm
   have h0:F₀ ((w,⟨0,Nat.zero_lt_succ N⟩),t) i≤ -η:=by
    have hle:=hη1_le i d ⟨(t.val:ℝ)/(M:ℝ),ht_in t⟩;have hmin:η≤ η1 i:=Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    have hy0:(⟨qd N ⟨0,Nat.zero_lt_succ N⟩,qq hN _⟩:Set.Icc (-1:ℝ) 1) =⟨-1,by norm_num,by norm_num⟩:=Subtype.ext zbm
    dsimp only[F₀];rw[hpt,hy0];linarith
   have hle_pert:ε_pert≤ η/2:=min_le_right _ _;linarith
  have hF'_pos:∀ (w:K.V) (t:Fin (M+1)) (i:Fin (q+1)),
   0< F' ((w,⟨N,Nat.lt_succ_self N⟩),t) i:=fun w t i=>by
   have hcl:=(abs_lt.mp (hF'_close ((w,⟨N,Nat.lt_succ_self N⟩),t) i)).1;obtain ⟨d,hd⟩:=hembed_in_SP w;have hpt:embedPt w=zg d:=Subtype.ext hd.symm
   have h1:η≤ F₀ ((w,⟨N,Nat.lt_succ_self N⟩),t) i:=by
    have hge:=hη2_ge i d ⟨(t.val:ℝ)/(M:ℝ),ht_in t⟩;have hmin:η≤ η2 i:=Finset.min'_le _ _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    have hy1:(⟨qd N ⟨N,Nat.lt_succ_self N⟩,qq hN _⟩:Set.Icc (-1:ℝ) 1) =⟨1,by norm_num,by norm_num⟩:=Subtype.ext (zdd hN)
    dsimp only[F₀];rw[hpt,hy1];linarith
   have hle_pert:ε_pert≤ η/2:=min_le_right _ _;linarith
  obtain ⟨s,hs,E,hE,lam,hlam_nn,hlam_sum,hlam_F,hlam_proj⟩ :=
   zcu hp m N M hN hM F' hF'_eq
    (fun E hE k=>hF'_det _ (Finset.mem_biUnion.mpr ⟨E,hE,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩⟩))
    (fun E hE k r=>hF'_face _ (Finset.mem_biUnion.mpr ⟨_,Finset.mem_biUnion.mpr ⟨E,hE,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩⟩,Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩⟩))
    hF'_neg hF'_pos γ hγ_cont (fun s hs=>(hγ_in s hs).2) hγ0 hγ1
  obtain ⟨⟨⟨ω_Q,hω_Q⟩,tz,rz⟩,_,rfl⟩:=Finset.mem_image.mp hE;obtain ⟨⟨⟨s_K,hs_K⟩,ty,ry⟩,_,rfl⟩:=Finset.mem_image.mp hω_Q
  let lam1:Fin (q+2)->ℝ:=fun a=>∑ k:Fin (q+3),if zt rz k=a then lam k else 0
  let α:Fin (q+1)->ℝ:=fun j=>∑ a:Fin (q+2),if zt ry a=j then lam1 a else 0
  have hlam1_nn:∀ a,0≤ lam1 a:=fun a=>sum_nonneg fun k _ => by split_ifs;exact hlam_nn k;exact le_rfl
  have hα_nn:∀ j,0≤ α j:=fun j=>sum_nonneg fun a _ => by split_ifs;exact hlam1_nn a;exact le_rfl
  have hlam1_sum:∑ a:Fin (q+2),lam1 a=1:=by
   have h:=q8 (E:=ℝ) (zc s_K ty ry) tz rz lam (fun _ => (1:ℝ))
   simp only[smul_eq_mul,mul_one] at h;exact h.symm.trans hlam_sum
  have hα_sum:∑ j:Fin (q+1),α j=1:=by
   have h:=q8 (E:=ℝ) s_K ty ry lam1 (fun _ => (1:ℝ))
   simp only[smul_eq_mul,mul_one] at h;exact h.symm.trans hlam1_sum
  have hconv_eq:∑ k:Fin (q+3),lam k•embedPos (zc (zc s_K ty ry) tz rz k).1.1 =
   ∑ j:Fin (q+1),α j•embedPos (s_K j):=by
   have h1:=q8 (zc s_K ty ry) tz rz lam (fun x:Q.V=>embedPos x.1)
   have h2:=q8 s_K ty ry lam1 embedPos;exact h1.trans h2
  obtain ⟨σ,hσ,hsupp⟩:=qm K₀ hclosed m s_K hs_K;obtain ⟨σ_ch,_,rfl⟩:=Finset.mem_image.mp hσ
  let wt:Fin (q+1)->ℝ:=fun r=>∑ j:Fin (q+1),α j*zv K₀ hclosed m (s_K j) (σ_ch.v r)
  have hwt_nn:∀ r,0≤ wt r:=fun r=>sum_nonneg fun j _ => mul_nonneg (hα_nn j) (zax _ _ _ _ _)
  have hwt_sum:∑ r:Fin (q+1),wt r=1:=by
   have h1:∀ j:Fin (q+1),∑ r:Fin (q+1),zv K₀ hclosed m (s_K j) (σ_ch.v r)=1:=fun j=>by
    rw[← zao K₀ hclosed m (s_K j)];symm;let Sim:Finset K₀.V:=Finset.univ.image (σ_ch.v:Fin (q+1)->K₀.V);rw[← sum_subset (Finset.subset_univ Sim)]
    . rw[sum_image (fun a _ b _ h=>K₀.top_inj hσ h)]
    . intro u _ hnot;by_contra hne;obtain ⟨r,hr⟩:=hsupp j u hne
      exact hnot (Finset.mem_image.mpr ⟨r,Finset.mem_univ _,hr⟩)
   dsimp only[wt];rw[sum_comm];simp_rw[← mul_sum,h1,mul_one];exact hα_sum
  let d:wv (q+1):=(σ_ch,⟨wt,hwt_nn,hwt_sum⟩)
  have hd_eq:(zg d).1=∑ j:Fin (q+1),α j•embedPos (s_K j):=by
   dsimp only[zg,d,wt,embedPos];simp_rw[qa K₀ hclosed posFN m];funext i;simp only[Finset.sum_apply,Pi.smul_apply,sum_smul,mul_smul];rw[sum_comm]
   refine sum_congr rfl fun j _ => ?_
   rw[smul_sum];symm;let Sim:Finset K₀.V:=Finset.univ.image (σ_ch.v:Fin (q+1)->K₀.V);rw[← sum_subset (Finset.subset_univ Sim)]
   . rw[sum_image (fun a _ b _ h=>K₀.top_inj hσ h)]
   . intro u _ hnot;by_contra hne
     have h0:zv K₀ hclosed m (s_K j) u=0:=by
      by_contra hne';obtain ⟨r,hr⟩:=hsupp j u hne'
      exact hnot (Finset.mem_image.mpr ⟨r,Finset.mem_univ _,hr⟩)
     exact hne (by simp[h0])
  have hF0_close:∀ (k:Fin (q+3)) (i:Fin (q+1)),
   |F₀ (zc (zc s_K ty ry) tz rz k) i -
    T (zg d) ⟨(γ s).1,(hγ_in s hs).1⟩ ⟨(γ s).2,(hγ_in s hs).2⟩ i|< ε/2:=by
   intro k i;let xk:=zc (zc s_K ty ry) tz rz k
   have hdist_x:dist (embedPt xk.1.1) (zg d)< δ:=by
    change dist (embedPos xk.1.1) (zg d).1< δ;rw[dist_eq_norm,hd_eq]
    have hxk_in:∃ j₀:Fin (q+1),xk.1.1=s_K j₀ :=⟨zt ry (zt rz k),by simp only[xk,zb4]⟩
    obtain ⟨j₀,hj₀⟩:=hxk_in;rw[hj₀]
    have hdiff:embedPos (s_K j₀) - ∑ j:Fin (q+1),α j•embedPos (s_K j) =
     ∑ j:Fin (q+1),α j•(embedPos (s_K j₀) - embedPos (s_K j)):=by
     simp only[smul_sub,sum_sub_distrib,← sum_smul,hα_sum,one_smul]
    rw[hdiff]
    calc ‖∑ j:Fin (q+1),α j•(embedPos (s_K j₀) - embedPos (s_K j))‖
        ≤ ∑ j:Fin (q+1),‖α j•(embedPos (s_K j₀) - embedPos (s_K j))‖:=norm_sum_le _ _
      _ = ∑ j:Fin (q+1),α j*‖embedPos (s_K j₀) - embedPos (s_K j)‖:=sum_congr rfl fun j _ => by
            rw[norm_smul,Real.norm_of_nonneg (hα_nn j)]
      _ ≤ ∑ j:Fin (q+1),α j*(((q:ℝ)/((q:ℝ)+1)) ^ m*D):=sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (zcb K₀ hclosed posFN hD_pos.le hD_bound m s_K hs_K j₀ j) (hα_nn j)
      _ = ((q:ℝ)/((q:ℝ)+1)) ^ m*D:=by rw[← sum_mul,hα_sum,one_mul]
      _ < δ:=hm_lt
   have hdist_y:dist (⟨qd N xk.1.2,qq hN xk.1.2⟩:Set.Icc (-1:ℝ) 1)
    ⟨(γ s).1,(hγ_in s hs).1⟩< δ:=by
    change |qd N xk.1.2 - (γ s).1|< δ
    have hγ1_eq:(γ s).1=∑ l:Fin (q+3),lam l*qd N (zc (zc s_K ty ry) tz rz l).1.2:=by
     have:=congrArg Prod.fst hlam_proj;simp[Prod.fst_sum] at this;exact this.symm
    have hband:∀ l:Fin (q+3),qd N (zc (zc s_K ty ry) tz rz l).1.2 ∈
     Set.Icc (-1+2*(ty.val:ℝ)/(N:ℝ)) (-1+2*((ty.val:ℝ)+1)/(N:ℝ)):=fun l=>by
     have h1:(zc (zc s_K ty ry) tz rz l).1.2=(zc s_K ty ry (zt rz l)).2:=by
      simp only[zb4]
     rw[h1];simp only[zc,qd]
     split_ifs
     . exact ⟨le_rfl,by have hNpos:(0:ℝ)< N:=Nat.cast_pos.mpr (by omega);gcongr;linarith⟩
     . push_cast;exact ⟨by have hNpos:(0:ℝ)< N:=Nat.cast_pos.mpr (by omega);gcongr;linarith,le_rfl⟩
    have hlo:-1+2*(ty.val:ℝ)/(N:ℝ)≤ (γ s).1:=by
     rw[hγ1_eq];calc _ = ∑ l:Fin (q+3),lam l*(-1+2*(ty.val:ℝ)/(N:ℝ)):=by rw[← sum_mul,hlam_sum,one_mul]
      _ ≤ _ := sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hband l).1 (hlam_nn l)
    have hhi:(γ s).1≤ -1+2*((ty.val:ℝ)+1)/(N:ℝ):=by
     rw[hγ1_eq];calc _ ≤ ∑ l:Fin (q+3),lam l*(-1+2*((ty.val:ℝ)+1)/(N:ℝ)):=sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hband l).2 (hlam_nn l)
      _ = _ := by rw[← sum_mul,hlam_sum,one_mul]
    have hxk_b:=hband k
    have hdiff_eq:(-1+2*((ty.val:ℝ)+1)/(N:ℝ)) - (-1+2*(ty.val:ℝ)/(N:ℝ))=2/(N:ℝ):=by ring
    rw[abs_lt];exact ⟨by linarith [hxk_b.1,hxk_b.2,hdiff_eq,hN_lt],by linarith [hxk_b.1,hxk_b.2,hdiff_eq,hN_lt]⟩
   have hdist_t:dist (⟨(xk.2.val:ℝ)/(M:ℝ),ht_in xk.2⟩:Set.Icc (0:ℝ) 1)
    ⟨(γ s).2,(hγ_in s hs).2⟩< δ:=by
    change |(xk.2.val:ℝ)/(M:ℝ) - (γ s).2|< δ
    have hγ2_eq:(γ s).2=∑ l:Fin (q+3),lam l*((zc (zc s_K ty ry) tz rz l).2.val/(M:ℝ)):=by
     have:=congrArg Prod.snd hlam_proj;simp[Prod.snd_sum] at this;exact this.symm
    have hband:∀ l:Fin (q+3),((zc (zc s_K ty ry) tz rz l).2.val:ℝ)/(M:ℝ) ∈
     Set.Icc ((tz.val:ℝ)/(M:ℝ)) (((tz.val:ℝ)+1)/(M:ℝ)):=fun l=>by
     by_cases h:l.val≤ rz.val <;> simp only[zc,h,↓reduceDIte]
     . exact ⟨le_rfl,div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg M)⟩
     . push_cast;exact ⟨div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg M),le_rfl⟩
    have hlo:(tz.val:ℝ)/(M:ℝ)≤ (γ s).2:=by
     rw[hγ2_eq];calc _ = ∑ l:Fin (q+3),lam l*((tz.val:ℝ)/(M:ℝ)):=by rw[← sum_mul,hlam_sum,one_mul]
      _ ≤ _ := sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hband l).1 (hlam_nn l)
    have hhi:(γ s).2≤ ((tz.val:ℝ)+1)/(M:ℝ):=by
     rw[hγ2_eq];calc _ ≤ ∑ l:Fin (q+3),lam l*(((tz.val:ℝ)+1)/(M:ℝ)):=sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hband l).2 (hlam_nn l)
      _ = _ := by rw[← sum_mul,hlam_sum,one_mul]
    have hxk_b:=hband k
    have hdiff_eq:((tz.val:ℝ)+1)/(M:ℝ) - (tz.val:ℝ)/(M:ℝ)=1/(M:ℝ):=by ring
    rw[abs_lt];exact ⟨by linarith [hxk_b.1,hxk_b.2,hdiff_eq,hM_lt],by linarith [hxk_b.1,hxk_b.2,hdiff_eq,hM_lt]⟩
   have hdist_prod:dist
    ((embedPt xk.1.1,(⟨qd N xk.1.2,qq hN xk.1.2⟩,⟨(xk.2.val:ℝ)/(M:ℝ),ht_in xk.2⟩)) :
     {x:Fin (q+1)->Plane // Function.Injective x} × Set.Icc (-1:ℝ) 1 × Set.Icc (0:ℝ) 1)
    (zg d,(⟨(γ s).1,(hγ_in s hs).1⟩,⟨(γ s).2,(hγ_in s hs).2⟩))< δ:=by
    rw[Prod.dist_eq,Prod.dist_eq];exact max_lt hdist_x (max_lt hdist_y hdist_t)
   have hT_dist:=hδ_uc _ ⟨hembed_SP xk.1.1,Set.mem_univ _,Set.mem_univ _⟩
    _ ⟨⟨d,rfl⟩,Set.mem_univ _,Set.mem_univ _⟩ hdist_prod
   have hi_le:dist (F₀ xk i) (T (zg d) ⟨(γ s).1,(hγ_in s hs).1⟩ ⟨(γ s).2,(hγ_in s hs).2⟩ i) ≤
    dist (F₀ xk) (T (zg d) ⟨(γ s).1,(hγ_in s hs).1⟩ ⟨(γ s).2,(hγ_in s hs).2⟩) :=
    dist_le_pi_dist _ _ i
   rw[Real.dist_eq] at hi_le;exact lt_of_le_of_lt hi_le hT_dist
  refine ⟨⟨s,hs⟩,d,fun i=>?_⟩
  have hi0:∑ k:Fin (q+3),lam k*F' (zc (zc s_K ty ry) tz rz k) i=0:=by
   simpa[Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hlam_F i
  have hdiff:T (zg d) ⟨(γ s).1,(hγ_in s hs).1⟩ ⟨(γ s).2,(hγ_in s hs).2⟩ i =
   ∑ k:Fin (q+3),lam k *
    (T (zg d) ⟨(γ s).1,(hγ_in s hs).1⟩ ⟨(γ s).2,(hγ_in s hs).2⟩ i -
     F' (zc (zc s_K ty ry) tz rz k) i):=by
   simp only[mul_sub,sum_sub_distrib,← sum_mul,hlam_sum,one_mul,hi0,sub_zero]
  rw[hdiff]
  have hbound_k:∀ k:Fin (q+3),
   |T (zg d) ⟨(γ s).1,(hγ_in s hs).1⟩ ⟨(γ s).2,(hγ_in s hs).2⟩ i -
    F' (zc (zc s_K ty ry) tz rz k) i|< ε:=fun k=>by
   have h1:=hF0_close k i;have h2:|F' (zc (zc s_K ty ry) tz rz k) i - F₀ (zc (zc s_K ty ry) tz rz k) i|< ε/2 :=lt_of_lt_of_le (hF'_close _ i) (min_le_left _ _)
   have htri:=abs_sub_le (T (zg d) ⟨(γ s).1,(hγ_in s hs).1⟩ ⟨(γ s).2,(hγ_in s hs).2⟩ i)
    (F₀ (zc (zc s_K ty ry) tz rz k) i) (F' (zc (zc s_K ty ry) tz rz k) i)
   rw[abs_sub_comm] at h1;rw[abs_sub_comm] at h2;linarith
  have hex_pos:∃ k₀:Fin (q+3),0< lam k₀:=by
   by_contra hall;push Not at hall
   have h0:∑ k:Fin (q+3),lam k≤ 0:=Finset.sum_nonpos fun k _ => hall k
   linarith
  obtain ⟨k₀,hk₀⟩:=hex_pos
  calc |∑ k:Fin (q+3),lam k *
          (T (zg d) ⟨(γ s).1,(hγ_in s hs).1⟩ ⟨(γ s).2,(hγ_in s hs).2⟩ i -
            F' (zc (zc s_K ty ry) tz rz k) i)|
      ≤ ∑ k:Fin (q+3),lam k *
          |T (zg d) ⟨(γ s).1,(hγ_in s hs).1⟩ ⟨(γ s).2,(hγ_in s hs).2⟩ i -
            F' (zc (zc s_K ty ry) tz rz k) i|:=by
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun k _ => ?_))
          rw[abs_mul,abs_of_nonneg (hlam_nn k)]
    _ < ∑ k:Fin (q+3),lam k*ε :=
          sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hbound_k k).le (hlam_nn k))
            ⟨k₀,Finset.mem_univ k₀,mul_lt_mul_of_pos_left (hbound_k k₀) hk₀⟩
    _ = ε:=by rw[← sum_mul,hlam_sum,one_mul]
 choose s_seq d_seq hseq using fun n:ℕ=>hex_eps (1/((n:ℝ)+1)) (by positivity)
 obtain ⟨⟨s,d⟩,_,φ,hφ_mono,hφ_lim⟩ :=
  (isCompact_univ:IsCompact (Set.univ:Set (Set.Icc (0:ℝ) 1 × wv (q+1)))).tendsto_subseq
   (x:=fun n=>(s_seq n,d_seq n)) (fun _ => Set.mem_univ _)
 refine ⟨s.1,s.2,d,(hγ_in s.1 s.2).1,(hγ_in s.1 s.2).2,?_⟩
 let g_eval:Set.Icc (0:ℝ) 1 × wv (q+1)->Fin (q+1)->ℝ:=fun z =>
  T (zg z.2) ⟨(γ z.1.1).1,(hγ_in z.1.1 z.1.2).1⟩ ⟨(γ z.1.1).2,(hγ_in z.1.1 z.1.2).2⟩
 have hg_cont:Continuous g_eval:=by
  have hγ_sub:Continuous (fun t:Set.Icc (0:ℝ) 1=>γ t.1):=continuousOn_iff_continuous_domRestrict.mp hγ_cont
  have hmap:Continuous (fun z:Set.Icc (0:ℝ) 1 × wv (q+1) =>
   (zg z.2,((⟨(γ z.1.1).1,(hγ_in z.1.1 z.1.2).1⟩,⟨(γ z.1.1).2,(hγ_in z.1.1 z.1.2).2⟩) :
    Set.Icc (-1:ℝ) 1 × Set.Icc (0:ℝ) 1))) :=
   ((qw (q+1)).comp continuous_snd).prodMk
    ((Continuous.subtype_mk (continuous_fst.comp (hγ_sub.comp continuous_fst)) _).prodMk
     (Continuous.subtype_mk (continuous_snd.comp (hγ_sub.comp continuous_fst)) _))
  exact hT_cont.comp hmap
 have hlim:Tendsto (fun k=>g_eval (s_seq (φ k),d_seq (φ k))) atTop (nhds (g_eval (s,d))) :=hg_cont.continuousAt.tendsto.comp hφ_lim
 funext i
 have hlim_i:Tendsto (fun k=>|g_eval (s_seq (φ k),d_seq (φ k)) i|) atTop (nhds |g_eval (s,d) i|) :=((continuous_apply i).continuousAt.tendsto.comp hlim).abs
 have h0_le:|g_eval (s,d) i|≤ 0:=by
  refine le_of_tendsto_of_tendsto hlim_i
   ((tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop)
   (Eventually.of_forall fun k=>(hseq (φ k) i).le)
 exact abs_eq_zero.mp (le_antisymm h0_le (abs_nonneg _))
noncomputable def wm (K:Set Plane) (y:ℝ):ℝ :=((perimeter K).toReal+2)*((y+1)/2) - 1
def zay (K:Set Plane) (hK:IsCompact K) (A:ℝ) (hA:0< A) (m:ℕ):Prop :=
 let _ := ConvBody.metricSpace hK hA
 ∃ φ:ConvBody K A × Set.Icc (-1:ℝ) 1->ℝ,
  Continuous φ ∧
  (∀ C:ConvBody K A,φ (C,⟨-1,by norm_num,by norm_num⟩)< 0) ∧
  (∀ C:ConvBody K A,0< φ (C,⟨1,by norm_num,by norm_num⟩)) ∧
  (∀ (C:ConvBody K A) (y:Set.Icc (-1:ℝ) 1),φ (C,y)=0->
   ∃ Q:Fin m->Set Plane,
    (∀ i,IsCompact (Q i)/\Convex ℝ (Q i)) ∧
    (∀ i j,i≠ j->Disjoint (interior (Q i)) (interior (Q j))) ∧
    (⋃ i,Q i)=C.set ∧
    (∀ i,volume (Q i)=volume C.set/m) ∧
    (∀ i,perimeter (Q i)=ENNReal.ofReal (wm K y.1)))
lemma zc8 {K:Set Plane} (hK:IsCompact K) (hKconv:Convex ℝ K)
 (A:ℝ) (hA:0< A) :
 zay K hK A hA 1:=by
 let _ := ConvBody.metricSpace hK hA
 let φ:ConvBody K A × Set.Icc (-1:ℝ) 1->ℝ:=fun q =>
  wm K q.2.1 - (perimeter q.1.set).toReal
 refine ⟨φ,?_,?_,?_,?_⟩
 . have h1:Continuous (fun q:ConvBody K A × Set.Icc (-1:ℝ) 1=>wm K q.2.1):=by
    dsimp only[wm];fun_prop
   exact h1.sub ((ConvBody.continuous_perimeterReal hK hA).comp continuous_fst)
 . intro C
   have hnn:0≤ (perimeter C.set).toReal:=ENNReal.toReal_nonneg;dsimp only[φ,wm];linarith
 . intro C
   have hP_lt:perimeter K< ⊤:=w5 hK hKconv ((C.nonempty hA).mono C.subset);have hle:(perimeter C.set).toReal≤ (perimeter K).toReal :=ENNReal.toReal_mono hP_lt.ne (zap C.isCompact C.convex (C.nonempty hA) hK C.subset);dsimp only[φ,wm];linarith
 . intro C y h0
   refine ⟨fun _ => C.set,fun _ => ⟨C.isCompact,C.convex⟩,
    fun i j hij=>(hij (Subsingleton.elim i j)).elim,Set.iUnion_const C.set,
    fun _ => by simp,fun _ => ?_⟩
   have heq:wm K y.1=(perimeter C.set).toReal:=by dsimp[φ] at h0;linarith
   rw[heq,ENNReal.ofReal_toReal (w5 C.isCompact C.convex (C.nonempty hA)).ne]
lemma zb9 {X:Type*} [TopologicalSpace X] {γ₁ γ₂:ℝ->X}
 (h1:ContinuousOn γ₁ (Set.Icc 0 1)) (h2:ContinuousOn γ₂ (Set.Icc 0 1))
 (hjoin:γ₁ 1=γ₂ 0) :
 ContinuousOn (fun t:ℝ=>if t≤ 1/2 then γ₁ (2*t) else γ₂ (2*t - 1)) (Set.Icc 0 1):=by
 have h1':ContinuousOn (fun t:ℝ=>γ₁ (2*t)) (Set.Icc 0 (1/2)) :=h1.comp (continuous_const.mul continuous_id).continuousOn fun t ht=>⟨by linarith [ht.1],by linarith [ht.2]⟩
 have h2':ContinuousOn (fun t:ℝ=>γ₂ (2*t - 1)) (Set.Icc (1/2) 1) :=
  h2.comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
   fun t ht=>⟨by linarith [ht.1],by linarith [ht.2]⟩
 have hunion:Set.Icc (0:ℝ) 1=Set.Icc 0 (1/2)∪Set.Icc (1/2) 1:=by
  ext t;simp only[Set.mem_Icc,Set.mem_union]
  constructor
  . intro ⟨h0,h1⟩;rcases le_total t (1/2) with h | h;exact Or.inl ⟨h0,h⟩;exact Or.inr ⟨h,h1⟩
  . rintro (⟨h0,h⟩ | ⟨h,h1⟩) <;> exact ⟨by linarith,by linarith⟩
 rw[hunion]
 refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
 . refine h1'.congr fun t ht=>if_pos ht.2
 . refine h2'.congr fun t ht=>?_
   by_cases h:t≤ 1/2
   . have ht_eq:t=1/2:=le_antisymm h ht.1
     rw[if_pos h,ht_eq];norm_num;exact hjoin
   . rw[if_neg h]
lemma zb3 {K:Set Plane} (hK:IsCompact K) (hKconv:Convex ℝ K)
 {A:ℝ} (hA:0< A) {p m:ℕ} (hp:p.Prime)
 (hIH:zay K hK (A/p) (div_pos hA (Nat.cast_pos.mpr hp.pos)) m) :
 zay K hK A hA (p*m):=by
 classical
 let _ : NeZero p:=⟨hp.ne_zero⟩;let _ := ConvBody.metricSpace hK hA;have hAp:0< A/p:=div_pos hA (Nat.cast_pos.mpr hp.pos);let _ := ConvBody.metricSpace hK hAp
 by_cases hemp:IsEmpty (ConvBody K A)
 . refine ⟨fun q=>q.2.1,continuous_subtype_val.comp continuous_snd,fun C=>(hemp.false C).elim,fun C=>(hemp.false C).elim,fun C=>(hemp.false C).elim⟩
 have hne_CB:Nonempty (ConvBody K A):=not_isEmpty_iff.mp hemp;obtain ⟨φ,hφ_cont,hφ_neg,hφ_pos,hφ_spec⟩:=hIH;let X:=ConvBody K A × Set.Icc (-1:ℝ) 1
 let evalF:X × wv p->Fin p->ℝ:=fun z i =>
  φ (z5 hA z.1.1 (zg z.2).1 (zg z.2).2 i,z.1.2)
 have heval_cont:Continuous evalF:=by
  refine continuous_pi fun i=>hφ_cont.comp ?_
  have hV:Continuous (fun z:X × wv p=>z5 hA z.1.1 (zg z.2).1 (zg z.2).2) :=
   (ws hK hA).comp
    ((continuous_fst.comp continuous_fst).prodMk ((qw p).comp continuous_snd))
  exact ((continuous_apply i).comp hV).prodMk (continuous_snd.comp continuous_fst)
 let Z:Set X:={q | ∃ d:wv p,evalF (q,d)=0}
 have hZ_closed:IsClosed Z:=by
  have hS_closed:IsClosed {z:X × wv p | evalF z=0}:=isClosed_eq heval_cont continuous_const
  have hX_comp:CompactSpace X:=by
   let _ : CompactSpace (ConvBody K A):=ConvBody.compactSpace hK hA;exact inferInstance
  have hS_comp:IsCompact {z:X × wv p | evalF z=0}:=hS_closed.isCompact
  have hZ_eq:Z=Prod.fst '' {z:X × wv p | evalF z=0}:=by
   ext q;simp only[Z,Set.mem_ofPred_eq,Set.mem_image,Prod.exists,exists_and_right,exists_eq_right]
  rw[hZ_eq];exact (hS_comp.image continuous_fst).isClosed
 have hclaim45:∀ Γ:ℝ->X,ContinuousOn Γ (Set.Icc 0 1)->
  (Γ 0).2.1=-1->(Γ 1).2.1=1->∃ t∈Set.Icc (0:ℝ) 1,Γ t∈Z:=by
  intro Γ hΓ_cont hΓ0 hΓ1
  let Γ_sub:Set.Icc (0:ℝ) 1->X:=fun t=>Γ t.1
  have hΓ_sub:Continuous Γ_sub:=continuousOn_iff_continuous_domRestrict.mp hΓ_cont
  let T:{x:Fin p->Plane // Function.Injective x}->Set.Icc (-1:ℝ) 1->Set.Icc (0:ℝ) 1->Fin p->ℝ :=fun x y t i=>φ (z5 hA (Γ_sub t).1 x.1 x.2 i,y)
  have hT_cont:Continuous (fun q:{x:Fin p->Plane // Function.Injective x} × Set.Icc (-1:ℝ) 1 × Set.Icc (0:ℝ) 1 =>
   T q.1 q.2.1 q.2.2):=by
   refine continuous_pi fun i=>hφ_cont.comp ?_
   have hV:Continuous (fun q:{x:Fin p->Plane // Function.Injective x} × Set.Icc (-1:ℝ) 1 × Set.Icc (0:ℝ) 1 =>
    z5 hA (Γ_sub q.2.2).1 q.1.1 q.1.2) :=
    (ws hK hA).comp
     ((continuous_fst.comp (hΓ_sub.comp (continuous_snd.comp continuous_snd))).prodMk continuous_fst)
   exact ((continuous_apply i).comp hV).prodMk (continuous_fst.comp continuous_snd)
  have hT_eq:∀ (g:ZMod p) (x:{x:Fin p->Plane // Function.Injective x}) y t,
   let _ : NeZero p:=⟨hp.ne_zero⟩
   T ⟨fun i=>x.1 (((finRotate p) ^ g.val).symm i),x.2.comp ((finRotate p) ^ g.val).symm.injective⟩ y t =zl g (T x y t):=by
   intro g x y t _;funext i;dsimp only[T,zl];rw[zca hA (Γ_sub t).1 x.1 x.2 ((finRotate p) ^ g.val) i]
  let γ:ℝ->ℝ × ℝ:=fun s=>((Γ s).2.1,s)
  have hγ_cont:ContinuousOn γ (Set.Icc 0 1) :=(continuous_subtype_val.comp continuous_snd |>.continuousOn.comp hΓ_cont (Set.mapsTo_univ _ _)).prodMk continuousOn_id
  obtain ⟨s,hs,d,hs1,hs2,hzero⟩:=zcl hp T hT_cont hT_eq
   (fun x t i=>hφ_neg _) (fun x t i=>hφ_pos _) γ hγ_cont
   (fun s hs=>⟨(Γ s).2.2,hs⟩) hΓ0 hΓ1
  refine ⟨s,hs,d,?_⟩
  funext i;have hi:=congrFun hzero i;have hy:(⟨(γ s).1,hs1⟩:Set.Icc (-1:ℝ) 1)=(Γ s).2:=Subtype.ext rfl;have ht:(⟨(γ s).2,hs2⟩:Set.Icc (0:ℝ) 1)=⟨s,hs⟩:=Subtype.ext rfl;simpa[evalF,T,Γ_sub,hy,ht] using hi
 have hZ_ne:Z.Nonempty:=by
  obtain ⟨C₀⟩:=hne_CB
  let Γ:ℝ->X:=fun t=>(C₀,⟨-1+2*max 0 (min 1 t),by constructor <;> linarith [le_max_left (0:ℝ) (min 1 t),max_le (by norm_num:(0:ℝ)≤ 1) (min_le_left (1:ℝ) t)]⟩)
  have hΓ_cont:ContinuousOn Γ (Set.Icc 0 1) :=(continuous_const.prodMk (Continuous.subtype_mk (by fun_prop) _)).continuousOn
  obtain ⟨t,_,htZ⟩:=hclaim45 Γ hΓ_cont (by dsimp[Γ];norm_num) (by dsimp[Γ];norm_num)
  exact ⟨Γ t,htZ⟩
 let U_neg:Set X:={q | q ∉ Z/\∃ Γ:ℝ->X,ContinuousOn Γ (Set.Icc 0 1) ∧
  Γ 0=q/\(Γ 1).2.1=-1/\∀ t∈Set.Icc (0:ℝ) 1,Γ t ∉ Z}
 let U_pos:Set X:={q | q ∉ Z/\q ∉ U_neg}
 have hball_conn:∀ (q₀:X) {δ:ℝ} (hδ:0< δ),∀ q₁∈ball q₀ δ,
  ∃ Γ:ℝ->X,ContinuousOn Γ (Set.Icc 0 1)/\Γ 0=q₁/\Γ 1=q₀ ∧
   ∀ t∈Set.Icc (0:ℝ) 1,Γ t∈ball q₀ δ:=by
  intro q₀ δ hδ q₁ hq1;rw[mem_ball,Prod.dist_eq,max_lt_iff] at hq1;obtain ⟨γC,hγC_cont,hγC0,hγC1,hγC_in⟩ :=ConvBody.ball_pathConnected hK hKconv hA q₀.1 hδ q₁.1 hq1.1 q₀.1 (mem_ball_self hδ)
  let γy:ℝ->Set.Icc (-1:ℝ) 1:=fun t =>
   ⟨(1 - max 0 (min 1 t))*q₁.2.1+max 0 (min 1 t)*q₀.2.1,by
    have h0:0≤ max (0:ℝ) (min 1 t):=le_max_left _ _
    have h1:max (0:ℝ) (min 1 t)≤ 1:=max_le (by norm_num) (min_le_left _ _)
    exact ⟨by nlinarith [q₁.2.2.1,q₀.2.2.1],by nlinarith [q₁.2.2.2,q₀.2.2.2]⟩⟩
  refine ⟨fun t=>(γC t,γy t),hγC_cont.prodMk (Continuous.subtype_mk (by fun_prop) _).continuousOn,Prod.ext hγC0 (Subtype.ext (by simp[γy])),Prod.ext hγC1 (Subtype.ext (by simp[γy])),fun t ht=>?_⟩
  rw[mem_ball,Prod.dist_eq,max_lt_iff]
  refine ⟨hγC_in t ht,?_⟩
  change |(1 - max 0 (min 1 t))*q₁.2.1+max 0 (min 1 t)*q₀.2.1 - q₀.2.1|< δ
  have hmt:max (0:ℝ) (min 1 t)=t:=by rw[min_eq_right ht.2,max_eq_right ht.1]
  rw[hmt]
  have hdiff:(1 - t)*q₁.2.1+t*q₀.2.1 - q₀.2.1=(1 - t)*(q₁.2.1 - q₀.2.1):=by ring
  rw[hdiff,abs_mul,abs_of_nonneg (by linarith [ht.2])]
  have hq1_2:|q₁.2.1 - q₀.2.1|< δ:=by simpa[Subtype.dist_eq,Real.dist_eq] using hq1.2
  nlinarith [ht.1,abs_nonneg (q₁.2.1 - q₀.2.1)]
 have hU_neg_open:IsOpen U_neg:=by
  rw[Metric.isOpen_iff];intro q₀ hq0;obtain ⟨δ,hδ,hball_sub⟩:=Metric.isOpen_iff.mp hZ_closed.isOpen_compl q₀ hq0.1
  refine ⟨δ,hδ,fun q₁ hq1=>⟨hball_sub hq1,?_⟩⟩
  obtain ⟨Γ1,hΓ1_cont,hΓ1_0,hΓ1_1,hΓ1_in⟩:=hball_conn q₀ hδ q₁ hq1;obtain ⟨Γ2,hΓ2_cont,hΓ2_0,hΓ2_1,hΓ2_noZ⟩:=hq0.2
  refine ⟨fun t=>if t≤ 1/2 then Γ1 (2*t) else Γ2 (2*t - 1),
   zb9 hΓ1_cont hΓ2_cont (hΓ1_1.trans hΓ2_0.symm),
   by simp[hΓ1_0],by dsimp only;rw[if_neg (by norm_num)];norm_num;exact hΓ2_1,fun t ht=>?_⟩
  dsimp only;split_ifs with h
  . exact hball_sub (hΓ1_in (2*t) ⟨by linarith [ht.1],by linarith⟩)
  . exact hΓ2_noZ (2*t - 1) ⟨by linarith,by linarith [ht.2]⟩
 have hU_pos_open:IsOpen U_pos:=by
  rw[Metric.isOpen_iff];intro q₀ hq0;obtain ⟨δ,hδ,hball_sub⟩:=Metric.isOpen_iff.mp hZ_closed.isOpen_compl q₀ hq0.1
  refine ⟨δ,hδ,fun q₁ hq1=>⟨hball_sub hq1,fun hq1_neg=>hq0.2 ⟨hq0.1,?_⟩⟩⟩
  obtain ⟨Γ1,hΓ1_cont,hΓ1_0,hΓ1_1,hΓ1_in⟩:=hball_conn q₀ hδ q₁ hq1;obtain ⟨Γ2,hΓ2_cont,hΓ2_0,hΓ2_1,hΓ2_noZ⟩:=hq1_neg.2
  let Γ1rev:ℝ->X:=fun t=>Γ1 (1 - t)
  have hΓ1rev_cont:ContinuousOn Γ1rev (Set.Icc 0 1) :=hΓ1_cont.comp (continuous_const.sub continuous_id).continuousOn fun t ht=>⟨by linarith [ht.2],by linarith [ht.1]⟩
  refine ⟨fun t=>if t≤ 1/2 then Γ1rev (2*t) else Γ2 (2*t - 1),
   zb9 hΓ1rev_cont hΓ2_cont (by simp[Γ1rev,hΓ1_0,hΓ2_0]),
   by simp[Γ1rev,hΓ1_1],by dsimp only;rw[if_neg (by norm_num)];norm_num;exact hΓ2_1,fun t ht=>?_⟩
  dsimp only;split_ifs with h
  . exact hball_sub (hΓ1_in (1 - 2*t) ⟨by linarith,by linarith [ht.1]⟩)
  . exact hΓ2_noZ (2*t - 1) ⟨by linarith,by linarith [ht.2]⟩
 let ψ:X->ℝ:=fun q=>if q∈U_neg then -infDist q Z else infDist q Z
 have hψ_cont:Continuous ψ:=by
  rw[continuous_iff_continuousAt];intro q
  by_cases hqZ:q∈Z
  . rw[Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε,hε,fun q' hq'=>?_⟩
    have hψq:ψ q=0:=by
     have hnot:q ∉ U_neg:=fun h=>h.1 hqZ
     simp[ψ,hnot,Metric.infDist_zero_of_mem hqZ]
    rw[hψq,Real.dist_eq,sub_zero]
    have habs:|ψ q'|=infDist q' Z:=by
     dsimp only[ψ];split_ifs
     . rw[abs_neg,abs_of_nonneg infDist_nonneg]
     . rw[abs_of_nonneg infDist_nonneg]
    rw[habs];exact lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hqZ) hq'
  . by_cases hqn:q∈U_neg
    . exact (continuous_infDist_pt Z).neg.continuousAt.congr
       (Filter.eventuallyEq_of_mem (hU_neg_open.mem_nhds hqn) fun x hx=>(if_pos hx).symm)
    . exact (continuous_infDist_pt Z).continuousAt.congr
       (Filter.eventuallyEq_of_mem (hU_pos_open.mem_nhds ⟨hqZ,hqn⟩) fun x hx=>(if_neg hx.2).symm)
 have hnotZ_neg1:∀ C:ConvBody K A,(C,(⟨-1,by norm_num,by norm_num⟩:Set.Icc (-1:ℝ) 1)) ∉ Z:=by
  rintro C ⟨d,hd⟩
  have:=congrFun hd 0
  dsimp only[evalF,Pi.zero_apply] at this;linarith [hφ_neg (z5 hA C (zg d).1 (zg d).2 0)]
 have hnotZ_pos1:∀ C:ConvBody K A,(C,(⟨1,by norm_num,by norm_num⟩:Set.Icc (-1:ℝ) 1)) ∉ Z:=by
  rintro C ⟨d,hd⟩
  have:=congrFun hd 0
  dsimp only[evalF,Pi.zero_apply] at this;linarith [hφ_pos (z5 hA C (zg d).1 (zg d).2 0)]
 refine ⟨ψ,hψ_cont,?_,?_,?_⟩
 . intro C
   let q:X:=(C,⟨-1,by norm_num,by norm_num⟩)
   have hq_neg:q∈U_neg:=⟨hnotZ_neg1 C,fun _ => q,continuousOn_const,rfl,rfl,fun _ _ => hnotZ_neg1 C⟩
   have hpos:0< infDist q Z:=(hZ_closed.notMem_iff_infDist_pos hZ_ne).mp (hnotZ_neg1 C);dsimp only[ψ];rw[if_pos hq_neg];linarith
 . intro C
   let q:X:=(C,⟨1,by norm_num,by norm_num⟩)
   have hq_not_neg:q ∉ U_neg:=by
    rintro ⟨_,Γ,hΓ_cont,hΓ0,hΓ1,hΓ_noZ⟩
    let Γrev:ℝ->X:=fun t=>Γ (1 - t)
    have hΓrev_cont:ContinuousOn Γrev (Set.Icc 0 1) :=hΓ_cont.comp (continuous_const.sub continuous_id).continuousOn fun t ht=>⟨by linarith [ht.2],by linarith [ht.1]⟩
    obtain ⟨t,ht,htZ⟩:=hclaim45 Γrev hΓrev_cont (by simp[Γrev,hΓ1]) (by simp[Γrev,hΓ0,q])
    exact hΓ_noZ (1 - t) ⟨by linarith [ht.2],by linarith [ht.1]⟩ htZ
   have hpos:0< infDist q Z:=(hZ_closed.notMem_iff_infDist_pos hZ_ne).mp (hnotZ_pos1 C);dsimp only[ψ];rw[if_neg hq_not_neg];exact hpos
 . intro C y hψ0
   have hinf0:infDist (C,y) Z=0:=by
    dsimp only[ψ] at hψ0;split_ifs at hψ0 <;> linarith
   have hmemZ:(C,y)∈Z:=by
    by_contra hnot
    exact (lt_irrefl 0) (hinf0 ▸ (hZ_closed.notMem_iff_infDist_pos hZ_ne).mp hnot)
   obtain ⟨d,hd⟩:=hmemZ;let V:Fin p->ConvBody K (A/p):=z5 hA C (zg d).1 (zg d).2
   have hsub_part:∀ i:Fin p,∃ Q:Fin m->Set Plane,
    (∀ j,IsCompact (Q j)/\Convex ℝ (Q j)) ∧
    (∀ j₁ j₂,j₁≠ j₂->Disjoint (interior (Q j₁)) (interior (Q j₂))) ∧
    (⋃ j,Q j)=(V i).set ∧
    (∀ j,volume (Q j)=volume (V i).set/m) ∧
    (∀ j,perimeter (Q j)=ENNReal.ofReal (wm K y.1)) :=
    fun i=>hφ_spec (V i) y (congrFun hd i)
   choose Qsub hQ_cc hQ_disj hQ_union hQ_vol hQ_perim using hsub_part;let e:=finProdFinEquiv (m:=p) (n:=m)
   refine ⟨fun k=>Qsub (e.symm k).1 (e.symm k).2,
    fun k=>hQ_cc _ _,
    fun k₁ k₂ hne=>?_,
    ?_,?_,fun k=>hQ_perim _ _⟩
   . have hne':e.symm k₁≠ e.symm k₂:=fun h=>hne (e.symm.injective h)
     by_cases hi:(e.symm k₁).1=(e.symm k₂).1
     . have hj:(e.symm k₁).2≠ (e.symm k₂).2:=fun h=>hne' (Prod.ext hi h)
       dsimp only;rw[hi];exact hQ_disj _ _ _ hj
     . have hV_disj:Disjoint (interior (V (e.symm k₁).1).set) (interior (V (e.symm k₂).1).set) :=za1 C.set (zg d).2 _ hi
       have hsub1:Qsub (e.symm k₁).1 (e.symm k₁).2⊆(V (e.symm k₁).1).set:=by
        rw[← hQ_union (e.symm k₁).1];exact Set.subset_iUnion _ _
       have hsub2:Qsub (e.symm k₂).1 (e.symm k₂).2⊆(V (e.symm k₂).1).set:=by
        rw[← hQ_union (e.symm k₂).1];exact Set.subset_iUnion _ _
       exact hV_disj.mono (interior_mono hsub1) (interior_mono hsub2)
   . calc (⋃ k:Fin (p*m),Qsub (e.symm k).1 (e.symm k).2)
         = ⋃ idx:Fin p × Fin m,Qsub idx.1 idx.2:=by
             ext z;simp only[Set.mem_iUnion]
             exact ⟨fun ⟨k,hk⟩=>⟨e.symm k,hk⟩,fun ⟨idx,hidx⟩=>⟨e idx,by simpa using hidx⟩⟩
       _ = ⋃ i:Fin p,⋃ j:Fin m,Qsub i j:=by ext z;simp[Prod.exists]
       _ = ⋃ i:Fin p,(V i).set:=by simp_rw[hQ_union]
       _ = C.set:=zah C.set _ _
   . intro k
     rw[hQ_vol,show volume (V (e.symm k).1).set=volume C.set/p from (z7 hA C _ _).2 _,
      ENNReal.div_eq_inv_mul,ENNReal.div_eq_inv_mul,ENNReal.div_eq_inv_mul,Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hp.ne_zero)) (Or.inl (ENNReal.natCast_ne_top _))]
     ring
lemma zc9 {K:Set Plane} (hK:IsCompact K) (hKconv:Convex ℝ K) :
 ∀ n:ℕ,1≤ n->∀ A:ℝ,∀ hA:0< A,zay K hK A hA n:=by
 intro n
 induction n using Nat.strongRecOn with
 | ind n ih =>
  intro hn A hA
  by_cases hn1:n=1
  . subst hn1;exact zc8 hK hKconv A hA
  . have hn2:2≤ n:=by omega
    let p:=n.minFac
    have hp:p.Prime:=Nat.minFac_prime (by omega)
    have hdvd:p ∣ n:=Nat.minFac_dvd n;let m:=n/p;have hpm:p*m=n:=Nat.mul_div_cancel' hdvd
    have hm_ge:1≤ m:=Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp.pos
    have hm_lt:m< n:=Nat.div_lt_self (by omega) hp.one_lt
    have hIH:=ih m hm_lt hm_ge (A/p) (div_pos hA (Nat.cast_pos.mpr hp.pos));rw[← hpm];exact zb3 hK hKconv hA hp hIH
end P6
open MeasureTheory Set Metric OMA.S_opg_textbf_convex_fair_partitions_of_convex_polygons in
theorem OMA.solution:OMA.R_opg_textbf_convex_fair_partitions_of_convex_polygons_R1.H2:=by
 intro S hint n hn _;let K:Set Plane:=convexHull ℝ (S:Set Plane);have hK_comp:IsCompact K:=S.finite_toSet.isCompact_convexHull (𝕜:=ℝ);have hK_conv:Convex ℝ K:=convex_convexHull ℝ (S:Set Plane)
 have hK_vol_pos:0< volume K:=by
  obtain ⟨x₀,r,hr,hball⟩:=P1.qs hint;have hopen:0< volume (ball x₀ r):=Metric.isOpen_ball.measure_pos volume ⟨x₀,mem_ball_self hr⟩;exact lt_of_lt_of_le hopen (measure_mono (Metric.ball_subset_closedBall.trans hball))
 have hK_vol_lt:volume K< ⊤:=hK_comp.measure_lt_top;let A:ℝ:=(volume K).toReal;have hA:0< A:=ENNReal.toReal_pos hK_vol_pos.ne' hK_vol_lt.ne;let K_body:P1.ConvBody K A :=⟨K,Set.Subset.rfl,hK_comp,hK_conv,(ENNReal.ofReal_toReal hK_vol_lt.ne).le⟩;obtain ⟨φ,hφ_cont,hφ_neg,hφ_pos,hφ_spec⟩ :=P6.zc9 hK_comp hK_conv n hn A hA;let _ := P1.ConvBody.metricSpace hK_comp hA
 let f:ℝ->ℝ:=fun y=>φ (K_body,⟨max (-1) (min 1 y),⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩⟩)
 have hf_cont:Continuous f :=hφ_cont.comp (continuous_const.prodMk (Continuous.subtype_mk (by fun_prop) _))
 have hf_neg:f (-1)≤ 0:=by
  have h1:(⟨max (-1:ℝ) (min 1 (-1)),⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩⟩:Set.Icc (-1:ℝ) 1) =⟨-1,by norm_num,by norm_num⟩:=Subtype.ext (by norm_num)
  change φ (K_body,_)≤ 0;rw[h1];exact (hφ_neg K_body).le
 have hf_pos:0≤ f 1:=by
  have h1:(⟨max (-1:ℝ) (min 1 1),⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩⟩:Set.Icc (-1:ℝ) 1) =⟨1,by norm_num,by norm_num⟩:=Subtype.ext (by norm_num)
  change 0≤ φ (K_body,_);rw[h1];exact (hφ_pos K_body).le
 obtain ⟨y,hy_mem,hy0⟩:=intermediate_value_Icc (by norm_num:(-1:ℝ)≤ 1) hf_cont.continuousOn ⟨hf_neg,hf_pos⟩
 have hy_eq:(⟨max (-1:ℝ) (min 1 y),⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩⟩:Set.Icc (-1:ℝ) 1) =⟨y,hy_mem⟩:=Subtype.ext (by dsimp only;rw[min_eq_right hy_mem.2,max_eq_right hy_mem.1])
 have hφ0:φ (K_body,⟨y,hy_mem⟩)=0:=by rwa[← hy_eq]
 obtain ⟨Q,hQ_cc,hQ_disj,hQ_union,hQ_vol,hQ_perim⟩:=hφ_spec K_body ⟨y,hy_mem⟩ hφ0
 exact ⟨Q,hQ_cc,hQ_disj,hQ_union,fun i j=>(hQ_vol i).trans (hQ_vol j).symm,fun i j=>(hQ_perim i).trans (hQ_perim j).symm⟩
