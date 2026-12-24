import OMAStatements.S_mo_166247
open scoped ContDiff BigOperators Topology NNReal ENNReal Matrix Classical
open MeasureTheory Set Filter Topology Real OMA.S_mo_166247
namespace P
noncomputable section
abbrev Z:=ℝ
abbrev ES:=EuclideanSpace Z
abbrev AS:=AmbientSpace
abbrev EP{n:ℕ}(i:Fin n):=EuclideanSpace.proj (𝕜:=Z) i
abbrev CD{E F:Type*}[NormedAddCommGroup E][NormedSpace Z E][NormedAddCommGroup F][NormedSpace Z F]:=ContDiffOn Z (E:=E) (F:=F)
abbrev DA{E F:Type*}[NormedAddCommGroup E][NormedSpace Z E][NormedAddCommGroup F][NormedSpace Z F]:=DifferentiableAt Z (E:=E) (F:=F)
abbrev DO{E F:Type*}[NormedAddCommGroup E][NormedSpace Z E][NormedAddCommGroup F][NormedSpace Z F]:=DifferentiableOn Z (E:=E) (F:=F)
abbrev DF{E F:Type*}[NormedAddCommGroup E][NormedSpace Z E][NormedAddCommGroup F][NormedSpace Z F]:=Differentiable Z (E:=E) (F:=F)
abbrev HF{E F:Type*}[NormedAddCommGroup E][NormedSpace Z E][NormedAddCommGroup F][NormedSpace Z F]:=HasFDerivAt (𝕜:=Z) (E:=E) (F:=F)
abbrev AO{E F:Type*}[NormedAddCommGroup E][NormedSpace Z E][NormedAddCommGroup F][NormedSpace Z F]:=AnalyticOnNhd Z (E:=E) (F:=F)
abbrev AN{E F:Type*}[NormedAddCommGroup E][NormedSpace Z E][NormedAddCommGroup F][NormedSpace Z F]:=AnalyticAt Z (E:=E) (F:=F)
abbrev CO{X Y:Type*}[TopologicalSpace X][TopologicalSpace Y](f:X->Y):=ContinuousOn f
abbrev CT{X Y:Type*}[TopologicalSpace X][TopologicalSpace Y](f:X->Y):=ContinuousAt f
abbrev IC{X:Type*}[TopologicalSpace X](s:Set X):=IsClosed s
abbrev IK{X:Type*}[TopologicalSpace X](s:Set X):=IsCompact s
abbrev MS{α:Type*}[MeasurableSpace α]:=MeasurableSet (α:=α)
abbrev C1{E:Type*}[NormedAddCommGroup E][NormedSpace Z E](v:E):=ContinuousLinearMap.apply Z Z v
lemma Za {E F:Type*} [NormedAddCommGroup E] [NormedSpace Z E]
 [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace Z F] [CompleteSpace F]
 {f:E->F} {f':E ≃L[Z] F} {a:E}
 (s:AN f a) (m:HF f (f':E →L[Z] F) a) :
 ∃(g:F->E) (V:Set F),IsOpen V/\f a∈V/\AO g V/\g (f a)=a/\HF g (f'.symm:F →L[Z] E) (f a)/\(∀ y∈V,f (g y)=y)/\(∀ᶠ x in nhds a,g (f x)=x):=by
 have k:ContDiffAt Z ω f a:=s.contDiffAt
 have l:(ω:WithTop ℕ∞)≠0:=by simp
 let g:F->E:=k.localInverse m l;have n:ContDiffAt Z ω g (f a):=k.to_localInverse m l;have hg_an:AN g (f a):=n.analyticAt
 have b:HasStrictFDerivAt f (f':E →L[Z] F) a:=k.hasStrictFDerivAt l |>.congr_fderiv m.fderiv
 have c:g=b.localInverse f f' a:=rfl
 have p:g (f a)=a:=by rw[c];exact b.localInverse_apply_image
 have e:HF g (f'.symm:F →L[Z] E) (f a):=by rw[c];exact(b.to_localInverse).hasFDerivAt
 have hright:∀ᶠ y in nhds (f a),f (g y)=y:=by rw[c];exact b.eventually_right_inverse
 have hleft:∀ᶠ x in nhds a,g (f x)=x:=by rw[c];exact b.eventually_left_inverse
 have i:∀ᶠ y in nhds (f a),AN g y:=hg_an.eventually_analyticAt;rcases mem_nhds_iff.1 (i.and hright) with⟨V,d,j,q⟩;exact⟨g,V,j,q,fun y hy=>(d hy).1,p,e,fun y hy=>(d hy).2,hleft⟩
lemma Zb {E F:Type*} [NormedAddCommGroup E] [NormedSpace Z E] [NormedAddCommGroup F] [NormedSpace Z F] (p:FormalMultilinearSeries Z E F) (k l:ℕ) :
 ‖p.changeOriginSeries k l‖<=((k+l).choose l:Z)*‖p (k+l)‖:=by
 refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m=>?_
 refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m'=>?_
 rw[FormalMultilinearSeries.changeOriginSeries,sum_apply,sum_apply]
 calc ‖∑ s:{s:Finset (Fin (k+l)) // s.card=l},(p.changeOriginSeriesTerm k l s.1 s.2 m) m'‖
  _ ≤ ∑ s:{s:Finset (Fin (k+l)) // s.card=l},‖(p.changeOriginSeriesTerm k l s.1 s.2 m) m'‖:=norm_sum_le _ _
  _ ≤ ∑ _s:{s:Finset (Fin (k+l)) // s.card=l},
   ‖p (k+l)‖*(∏ i,‖m i‖)*(∏ j,‖m' j‖):=by
   refine Finset.sum_le_sum fun s _ => ?_
   calc ‖(p.changeOriginSeriesTerm k l s.1 s.2 m) m'‖
    _ ≤ ‖p.changeOriginSeriesTerm k l s.1 s.2 m‖*∏ j,‖m' j‖:=(p.changeOriginSeriesTerm k l s.1 s.2 m).le_opNorm m'
    _ ≤ (‖p.changeOriginSeriesTerm k l s.1 s.2‖*∏ i,‖m i‖)*∏ j,‖m' j‖:=mul_le_mul_of_nonneg_right ((p.changeOriginSeriesTerm k l s.1 s.2).le_opNorm m) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = ‖p (k+l)‖*(∏ i,‖m i‖)*(∏ j,‖m' j‖):=by rw[p.norm_changeOriginSeriesTerm k l s.1 s.2]
  _ = ((k+l).choose l:Z)*‖p (k+l)‖*(∏ i,‖m i‖)*(∏ j,‖m' j‖):=by
   rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
   have a:Fintype.card {s:Finset (Fin (k+l)) // s.card=l}=(k+l).choose l:=by rw[Fintype.card_of_subtype (Finset.powersetCard l (Finset.univ:Finset (Fin (k+l)))) (fun s=>by simp),Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
   rw[a];ring
lemma Zc {E F G:Type*} {n:ℕ} [NormedAddCommGroup E] [NormedSpace Z E] [NormedAddCommGroup F] [NormedSpace Z F] [NormedAddCommGroup G] [NormedSpace Z G] (e:F ≃ₗᵢ[Z] G) (q:E [×n]→L[Z] F) :
 ‖e.toLinearIsometry.toContinuousLinearMap.compContinuousMultilinearMap q‖<=‖q‖:=by
 refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg q) fun m=>?_
 change ‖e (q m)‖<=‖q‖*∏ i,‖m i‖;rw[e.norm_map];exact q.le_opNorm m
lemma Zd {E F:Type*} [NormedAddCommGroup E] [NormedSpace Z E] [NormedAddCommGroup F] [NormedSpace Z F] (p:FormalMultilinearSeries Z E F) (l:ℕ) :
 ‖p.derivSeries l‖<=((l+1:ℕ):Z)*‖p (l+1)‖:=by
 dsimp[FormalMultilinearSeries.derivSeries,ContinuousLinearMap.compFormalMultilinearSeries]
 have h1:‖(continuousMultilinearCurryFin1 Z E F).toLinearIsometry.toContinuousLinearMap.compContinuousMultilinearMap
  (p.changeOriginSeries 1 l)‖<=‖p.changeOriginSeries 1 l‖ :=
  Zc (continuousMultilinearCurryFin1 Z E F) _
 have h3:=Zb p 1 l
 have a:(1+l).choose l=l+1:=by rw[add_comm,Nat.choose_succ_self_right]
 rw[a,add_comm 1 l] at h3;exact h1.trans h3
lemma Ze {E F:Type*} [NormedAddCommGroup E] [NormedSpace Z E]
 [NormedAddCommGroup F] [NormedSpace Z F] [CompleteSpace F]
 {f:E->F} {p:FormalMultilinearSeries Z E F} {b:E} {r:ENNReal}
 (x:HasFPowerSeriesOnBall f p b r) :
 ∀ k:ℕ,∃ pk:FormalMultilinearSeries Z E (E [×k]→L[Z] F),HasFPowerSeriesOnBall (iteratedFDeriv Z k f) pk b r/\∀ l:ℕ,‖pk l‖<=((l+k).factorial:Z)/(l.factorial:Z)*‖p (l+k)‖:=by
 intro k
 induction k with
 | zero =>
  let e0:F →L[Z] (E [×0]→L[Z] F):=(continuousMultilinearCurryFin0 Z E F).symm.toLinearIsometry.toContinuousLinearMap;refine⟨e0.compFormalMultilinearSeries p,?_,?_⟩
  · have c:iteratedFDeriv Z 0 f=(e0:F->E [×0]→L[Z] F) ∘ f:=by ext y m;simp[e0,iteratedFDeriv_zero_apply]
    rw[c];exact e0.comp_hasFPowerSeriesOnBall x
  · intro l;dsimp[ContinuousLinearMap.compFormalMultilinearSeries];have q:‖e0.compContinuousMultilinearMap (p l)‖<=‖p l‖:=Zc (continuousMultilinearCurryFin0 Z E F).symm (p l);have s:(l.factorial:Z)≠0:=Nat.cast_ne_zero.2 (Nat.factorial_ne_zero l);simpa[add_zero,div_self s] using q
 | succ k ih =>
  rcases ih with⟨pk,w,a⟩;let eL:(E →L[Z] E [×k]→L[Z] F) →L[Z] (E [×(k+1)]→L[Z] F):=(continuousMultilinearCurryLeftEquiv Z (fun _ : Fin (k+1)=>E) F).symm.toLinearIsometry.toContinuousLinearMap
  refine⟨eL.compFormalMultilinearSeries pk.derivSeries,?_,?_⟩
  · rw[iteratedFDeriv_succ_eq_comp_left];exact eL.comp_hasFPowerSeriesOnBall w.fderiv
  · intro l;dsimp[ContinuousLinearMap.compFormalMultilinearSeries]
    have h1:‖eL.compContinuousMultilinearMap (pk.derivSeries l)‖<=‖pk.derivSeries l‖:=by
     refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg (pk.derivSeries l)) fun m=>?_
     change ‖(continuousMultilinearCurryLeftEquiv Z (fun _ : Fin (k+1)=>E) F).symm ((pk.derivSeries l) m)‖<=‖pk.derivSeries l‖*∏ i,‖m i‖
     rw[LinearIsometryEquiv.norm_map];exact(pk.derivSeries l).le_opNorm m
    have h3:=Zd pk l;have h4:=a (l+1)
    have d:((l+1:ℕ):Z)*(((l+1+k).factorial:Z)/((l+1).factorial:Z)) =
     ((l+(k+1)).factorial:Z)/(l.factorial:Z):=by
     have u:(l+1).factorial=(l+1)*l.factorial:=Nat.factorial_succ l
     have v:l+1+k=l+(k+1):=by omega
     rw[u,v];have e:((l+1:ℕ):Z)≠0:=Nat.cast_ne_zero.2 (Nat.succ_ne_zero l);have j:(l.factorial:Z)≠0:=Nat.cast_ne_zero.2 (Nat.factorial_ne_zero l);push_cast;field_simp[e,j]
    have n:l+1+k=l+(k+1):=by omega
    calc ‖eL.compContinuousMultilinearMap (pk.derivSeries l)‖
     _ ≤ ‖pk.derivSeries l‖:=h1
     _ ≤ ((l+1:ℕ):Z)*‖pk (l+1)‖:=h3
     _ ≤ ((l+1:ℕ):Z)*(((l+1+k).factorial:Z)/((l+1).factorial:Z)*‖p (l+1+k)‖):=mul_le_mul_of_nonneg_left h4 (by positivity)
     _ = (((l+1:ℕ):Z)*(((l+1+k).factorial:Z)/((l+1).factorial:Z)))*‖p (l+(k+1))‖:=by rw[n,mul_assoc]
     _ = ((l+(k+1)).factorial:Z)/(l.factorial:Z)*‖p (l+(k+1))‖:=by rw[d]
lemma Zf {E F:Type*} [NormedAddCommGroup E] [NormedSpace Z E]
 [NormedAddCommGroup F] [NormedSpace Z F] [CompleteSpace F]
 {f:E->F} {m:E} (hf:AN f m) :
 ∃(ρ M B:Z),0 < ρ/\0 < M/\0 < B/\∀ y∈Metric.ball m ρ,∀ k:ℕ,‖iteratedFDeriv Z k f y‖<=M*B^k*(k.factorial:Z):=by
 rcases hf with⟨p,r,h9⟩
 obtain⟨a,u,i⟩:∃ a:ℝ≥0,0 < a/\(a:ENNReal) < r:=by rcases ENNReal.lt_iff_exists_nnreal_btwn.1 h9.r_pos with⟨q,k0,k5⟩;exact⟨q,ENNReal.coe_pos.1 k0,k5⟩
 have s:(a:ENNReal) < p.radius:=lt_of_lt_of_le i h9.r_le;have h6:Summable fun n:ℕ=>‖p n‖*(a:Z)^n:=p.summable_norm_mul_pow s
 obtain⟨b,k6,h0⟩:∃ b:Z,0 < b/\∀ n:ℕ,‖p n‖*(a:Z)^n<=b:=by
  have k7:BddAbove (range fun n:ℕ=>‖p n‖*(a:Z)^n):=h6.tendsto_atTop_zero.bddAbove_range
  rcases k7 with⟨C,hC⟩
  refine⟨max C 1,by positivity,fun n=>(hC ⟨n,rfl⟩).trans (le_max_left _ _)⟩
 have c:(0:Z) < (a:Z):=NNReal.coe_pos.2 u
 refine⟨(a:Z)/4,2*b,2/(a:Z),by positivity,by positivity,by positivity,?_⟩
 intro y hy k;rcases Ze h9 k with⟨pk,g1,w⟩;let v:E:=y - m
 have h5:‖v‖ < (a:Z)/4:=by simpa[v,dist_eq_norm] using Metric.mem_ball.1 hy
 have x:v∈Metric.eball (0:E) r:=by
  rw[Metric.mem_eball,edist_zero_right]
  have h1:(‖v‖₊:ENNReal)<=(a:ENNReal):=by
   exact_mod_cast (h5.le.trans (by linarith:(a:Z)/4<=(a:Z)))
  exact lt_of_le_of_lt h1 i
 have z:HasSum (fun l:ℕ=>pk l (fun _ => v)) (iteratedFDeriv Z k f y):=by
  have:=g1.hasSum x
  rwa[show m+v=y by simp[v]] at this
 have e:∀ l:ℕ,‖pk l (fun _ => v)‖ ≤
  b*(2/(a:Z))^k*(k.factorial:Z)*((1/2:Z)^l):=by
  intro l
  have h1:‖pk l (fun _ => v)‖<=‖pk l‖*‖v‖^l:=by simpa[Finset.prod_const,Finset.card_univ,Fintype.card_fin] using (pk l).le_opNorm (fun _ : Fin l=>v)
  have h2:‖pk l‖<=((l+k).factorial:Z)/(l.factorial:Z)*‖p (l+k)‖:=w l
  have h3:‖p (l+k)‖<=b/(a:Z)^(l+k):=by rw[le_div_iff₀ (pow_pos c _)];exact h0 (l+k)
  have h4:‖v‖^l<=((a:Z)/4)^l:=pow_le_pow_left₀ (norm_nonneg _) h5.le l
  have h7:((l+k).factorial:Z)/(l.factorial:Z) =
   ((l+k).choose k:Z)*(k.factorial:Z):=by
   have hc:=Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k l);rw[Nat.add_sub_cancel] at hc;have k9:(l.factorial:Z)≠0:=Nat.cast_ne_zero.2 (Nat.factorial_ne_zero l);rw[div_eq_iff k9]
   have g0:(((l+k).choose k:Z)*(k.factorial:Z))*(l.factorial:Z) =
    ((l+k).factorial:Z):=by
    exact_mod_cast hc
   exact g0.symm
  have k1:((l+k).choose k:Z)<=(2:Z)^(l+k):=by
   exact_mod_cast Nat.choose_le_two_pow (l+k) k
  have k2:((l+k).choose k:Z)*(k.factorial:Z)*(b/(a:Z)^(l+k))*((a:Z)/4)^l ≤
   b*(2/(a:Z))^k*(k.factorial:Z)*(1/2:Z)^l:=by
   have k3:((l+k).choose k:Z)*(k.factorial:Z)*(b/(a:Z)^(l+k))*((a:Z)/4)^l ≤
    (2:Z)^(l+k)*(k.factorial:Z)*(b/(a:Z)^(l+k))*((a:Z)/4)^l:=by
    gcongr
   refine k3.trans_eq ?_
   have h8:(a:Z)≠0:=c.ne';rw[pow_add,pow_add,div_pow,div_pow,div_pow,one_pow]
   have k4:(4:Z)^l=(2:Z)^l*(2:Z)^l:=by rw[← mul_pow];norm_num
   rw[k4];field_simp[h8]
  calc ‖pk l (fun _ => v)‖
   _ ≤ ‖pk l‖*‖v‖^l:=h1
   _ ≤ (((l+k).factorial:Z)/(l.factorial:Z)*‖p (l+k)‖)*((a:Z)/4)^l:=mul_le_mul h2 h4 (pow_nonneg (norm_nonneg _) _) (by positivity)
   _ ≤ (((l+k).factorial:Z)/(l.factorial:Z)*(b/(a:Z)^(l+k)))*((a:Z)/4)^l:=by
    gcongr
   _ = ((l+k).choose k:Z)*(k.factorial:Z)*(b/(a:Z)^(l+k))*((a:Z)/4)^l:=by rw[h7]
   _ ≤ b*(2/(a:Z))^k*(k.factorial:Z)*(1/2:Z)^l:=k2
 have j:HasSum (fun l:ℕ=>b*(2/(a:Z))^k*(k.factorial:Z)*(1/2:Z)^l)
  (b*(2/(a:Z))^k*(k.factorial:Z)*2) :=
  (hasSum_geometric_two).mul_left _
 have k8:‖iteratedFDeriv Z k f y‖<=b*(2/(a:Z))^k*(k.factorial:Z)*2:=by
  have d:Summable fun l:ℕ=>‖pk l (fun _ => v)‖:=Summable.of_nonneg_of_le (fun _ => norm_nonneg _) e j.summable
  calc ‖iteratedFDeriv Z k f y‖
   _ = ‖∑' l:ℕ,pk l (fun _ => v)‖:=by rw[z.tsum_eq]
   _ ≤ ∑' l:ℕ,‖pk l (fun _ => v)‖:=norm_tsum_le_tsum_norm d
   _ ≤ ∑' l:ℕ,b*(2/(a:Z))^k*(k.factorial:Z)*(1/2:Z)^l:=d.tsum_le_tsum e j.summable
   _ = b*(2/(a:Z))^k*(k.factorial:Z)*2:=j.tsum_eq
 linarith
lemma Zg {m k:ℕ}
 (L:ContinuousMultilinearMap Z (fun _ : Fin k=>ES (Fin m)) Z)
 {C:Z} (d:0<=C)
 (b:∀ idx:Fin k->Fin m,‖L (fun r=>EuclideanSpace.single (idx r) (1:Z))‖<=C) :
 ‖L‖<=(m:Z)^k*C:=by
 refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v=>?_
 have c:∀ r:Fin k,v r=∑ j:Fin m,(v r j)•EuclideanSpace.single j (1:Z):=by intro r;ext i;simp[Finset.sum_apply,Pi.single_apply]
 have a:L v=∑ idx:Fin k->Fin m,
  (∏ r:Fin k,v r (idx r))*L (fun r=>EuclideanSpace.single (idx r) (1:Z)):=by
  have h1:L v=L (fun r=>∑ j∈(Finset.univ:Finset (Fin m)),
   (v r j)•EuclideanSpace.single j (1:Z)):=by
   congr 1;funext r;exact c r
  rw[h1,ContinuousMultilinearMap.map_sum_finset];refine Finset.sum_congr rfl fun idx _ => ?_
  rw[ContinuousMultilinearMap.map_smul_univ,smul_eq_mul]
 rw[a]
 calc ‖∑ idx:Fin k->Fin m,(∏ r:Fin k,v r (idx r))*L (fun r=>EuclideanSpace.single (idx r) (1:Z))‖
  _ ≤ ∑ idx:Fin k->Fin m,‖(∏ r:Fin k,v r (idx r))*L (fun r=>EuclideanSpace.single (idx r) (1:Z))‖:=norm_sum_le _ _
  _ ≤ ∑ _idx:Fin k->Fin m,(∏ r:Fin k,‖v r‖)*C:=by
   refine Finset.sum_le_sum fun idx _ => ?_
   rw[norm_mul,norm_prod];refine mul_le_mul ?_ (b idx) (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
   refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun r _ => ?_
   exact PiLp.norm_apply_le (v r) (idx r)
  _ = ((m:Z)^k*C)*∏ r:Fin k,‖v r‖:=by rw[Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow];ring
lemma Zh {E F:Type*} [NormedAddCommGroup E] [NormedSpace Z E]
 [NormedAddCommGroup F] [NormedSpace Z F]
 {U:Set E} (a:IsOpen U) {f:E->F} (c:CD ∞ f U) (k:ℕ) :
 CD ∞ (iteratedFDeriv Z k f) U:=by
 induction k with
 | zero =>
  let e0:F →L[Z] (E [×0]→L[Z] F):=(continuousMultilinearCurryFin0 Z E F).symm.toLinearIsometry.toContinuousLinearMap
  have b:iteratedFDeriv Z 0 f=(e0:F->E [×0]→L[Z] F) ∘ f:=by ext y m;simp[e0,iteratedFDeriv_zero_apply]
  rw[b];exact e0.contDiff.comp_contDiffOn c
 | succ k ih =>
  let eL:(E →L[Z] E [×k]→L[Z] F) →L[Z] (E [×(k+1)]→L[Z] F):=(continuousMultilinearCurryLeftEquiv Z (fun _ : Fin (k+1)=>E) F).symm.toLinearIsometry.toContinuousLinearMap
  rw[iteratedFDeriv_succ_eq_comp_left]
  exact eL.contDiff.comp_contDiffOn (ih.fderiv_of_isOpen a (le_of_eq (by rw[← WithTop.coe_one,← WithTop.coe_add,top_add])))
lemma Zi {E:Type*}
 [NormedAddCommGroup E] [NormedSpace Z E] [CompleteSpace E]
 {U:Set E} (a:IsOpen U) (h9:Convex Z U) (g5:(0:E)∈closure U)
 {f:E->Z} (c:CD ∞ f U)
 {M B:Z} (hM:0 < M) (hB:0 < B)
 (h5:∀ k:ℕ,∀ y∈U,‖iteratedFDeriv Z k f y‖<=M*B^k*(k.factorial:Z)) :
 ∃ F:E->Z,AO F (Metric.ball 0 (1/(2*B)))/\∀ y∈Metric.ball 0 (1/(2*B))∩U,F y=f y:=by
 have g6:∀ k:ℕ,∃ Lk:E [×k]→L[Z] Z,Tendsto (iteratedFDeriv Z k f) (nhdsWithin 0 U) (nhds Lk) ∧
  ‖Lk‖<=M*B^k*(k.factorial:Z):=by
  intro k
  have s:DO (iteratedFDeriv Z k f) U:=(Zh a c k).differentiableOn (by simp)
  let i:ℝ≥0:=⟨M*B^(k+1)*((k+1).factorial:Z),by positivity⟩
  have u8:LipschitzOnWith i (iteratedFDeriv Z k f) U:=by
   refine h9.lipschitzOnWith_of_nnnorm_fderivWithin_le s fun y hy=>?_
   have ha:fderivWithin Z (iteratedFDeriv Z k f) U y=fderiv Z (iteratedFDeriv Z k f) y:=fderivWithin_of_isOpen a hy;rw[ha]
   have k8:‖fderiv Z (iteratedFDeriv Z k f) y‖=‖iteratedFDeriv Z (k+1) f y‖:=by have h0:=congrFun (iteratedFDeriv_succ_eq_comp_left (𝕜:=Z) (f:=f) (n:=k)) y;simp only[Function.comp_apply] at h0;rw[h0,LinearIsometryEquiv.norm_map]
   change ‖fderiv Z (iteratedFDeriv Z k f) y‖<=(i:Z);rw[k8];exact h5 (k+1) y hy
  have hb:(nhdsWithin (0:E) U).NeBot:=mem_closure_iff_nhdsWithin_neBot.1 g5
  have h6:Cauchy (map (iteratedFDeriv Z k f) (nhdsWithin (0:E) U)):=by
   rw[Metric.cauchy_iff];refine⟨hb.map _,fun ε hε=>?_⟩
   let m:Z:=ε/(2*((i:Z)+1))
   have h8:0 < m:=by positivity
   refine⟨(iteratedFDeriv Z k f) '' (U∩Metric.ball (0:E) m),?_,?_⟩
   · exact image_mem_map (inter_mem_nhdsWithin U (Metric.ball_mem_nhds 0 h8))
   · rintro _ ⟨x,⟨hxU,hxB⟩,rfl⟩ _ ⟨y,⟨hyU,hyB⟩,rfl⟩
     have k9:dist x y < 2*m:=by
      calc dist x y<=dist x 0+dist 0 y:=dist_triangle x 0 y
       _ = dist x 0+dist y 0:=by rw[dist_comm 0 y]
       _ < m+m:=add_lt_add (Metric.mem_ball.1 hxB) (Metric.mem_ball.1 hyB)
       _ = 2*m:=by ring
     have k2:=u8.dist_le_mul x hxU y hyU
     calc dist (iteratedFDeriv Z k f x) (iteratedFDeriv Z k f y)
      _ ≤ (i:Z)*dist x y:=k2
      _ ≤ ((i:Z)+1)*dist x y:=by gcongr;linarith
      _ < ((i:Z)+1)*(2*m):=mul_lt_mul_of_pos_left k9 (by positivity)
      _ = ε:=by dsimp[m];field_simp[(show ((i:Z)+1)≠0 by positivity)]
  rcases CompleteSpace.complete h6 with⟨Lk,hl⟩;have q4:Tendsto (iteratedFDeriv Z k f) (nhdsWithin 0 U) (nhds Lk):=hl;refine⟨Lk,q4,?_⟩
  have k0:Tendsto (fun y=>‖iteratedFDeriv Z k f y‖) (nhdsWithin 0 U) (nhds ‖Lk‖):=q4.norm
  refine le_of_tendsto k0 ?_
  filter_upwards[self_mem_nhdsWithin] with y hy
  exact h5 k y hy
 choose L q2 q3 using g6;let p:FormalMultilinearSeries Z E Z:=fun k=>((k.factorial:Z)⁻¹)•L k
 let j:ℝ≥0:=⟨1/(2*B),by positivity⟩
 have v:(0:ℝ≥0) < j:=by change (0:Z) < 1/(2*B);positivity
 have h3:(j:ENNReal)<=p.radius:=by
  refine p.le_radius_of_bound M fun k=>?_
  have h1:‖p k‖=(k.factorial:Z)⁻¹*‖L k‖:=by rw[show p k=((k.factorial:Z)⁻¹)•L k from rfl,norm_smul,norm_eq_abs,abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg k.factorial))]
  rw[h1]
  have h2:(k.factorial:Z)⁻¹*‖L k‖<=M*B^k:=by
   have g7:(k.factorial:Z)≠0:=Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
   calc (k.factorial:Z)⁻¹*‖L k‖
    _ ≤ (k.factorial:Z)⁻¹*(M*B^k*(k.factorial:Z)):=mul_le_mul_of_nonneg_left (q3 k) (by positivity)
    _ = M*B^k:=by field_simp[g7]
  calc (k.factorial:Z)⁻¹*‖L k‖*(j:Z)^k
   _ ≤ (M*B^k)*(1/(2*B))^k:=mul_le_mul_of_nonneg_right h2 (by positivity)
   _ = M*(1/2:Z)^k:=by rw[mul_assoc,← mul_pow];congr 2;field_simp[hB.ne']
   _ ≤ M*1:=by refine mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) hM.le
   _ = M:=mul_one M
 have g0:0 < p.radius:=lt_of_lt_of_le (ENNReal.coe_pos.2 v) h3;have u7:HasFPowerSeriesOnBall p.sum p 0 (j:ENNReal):=(p.hasFPowerSeriesOnBall g0).mono (ENNReal.coe_pos.2 v) h3;refine⟨p.sum,?_,?_⟩
 · have hc:=u7.analyticOnNhd;refine hc.mono fun y hy=>?_
   rw[Metric.mem_eball,edist_dist];have hd:dist y 0 < (j:Z):=Metric.mem_ball.1 hy;exact(ENNReal.ofReal_lt_coe_iff dist_nonneg).2 hd
 ·
  intro y ⟨g9,u0⟩
  have g4:‖y‖ < 1/(2*B):=by simpa[dist_zero_right] using Metric.mem_ball.1 g9
  have he:B*‖y‖ < 1/2:=by
   have h1:B*‖y‖ < B*(1/(2*B)):=mul_lt_mul_of_pos_left g4 hB
   rwa[show B*(1/(2*B))=1/2 by field_simp[hB.ne']] at h1
  have q:∀ u∈Ioc (0:Z) 1,u•y∈U:=by
   intro u ⟨u1,hk⟩
   rcases eq_or_lt_of_le hk with rfl | hu_lt
   · simpa using u0
   ·
    rcases Metric.isOpen_iff.1 a y u0 with⟨m,h8,q0⟩
    have q5:0 < (u/(1 - u))*m:=by positivity
    rcases Metric.mem_closure_iff.1 g5 ((u/(1 - u))*m) q5 with⟨z,v9,q1⟩;let w:E:=y - ((1 - u)/u)•z
    have u9:w∈U:=by
     apply q0;rw[Metric.mem_ball,dist_eq_norm]
     have v0:w - y=-(((1 - u)/u)•z):=by simp[w]
     rw[v0,norm_neg,norm_smul,norm_of_nonneg (by positivity)]
     have g8:‖z‖ < (u/(1 - u))*m:=by simpa[dist_comm,dist_zero_right] using q1
     calc ((1 - u)/u)*‖z‖ < ((1 - u)/u)*((u/(1 - u))*m) :=
      mul_lt_mul_of_pos_left g8 (by positivity)
      _ = m:=by field_simp[u1.ne',(sub_pos.2 hu_lt).ne']
    have u2:u•w+(1 - u)•z=u•y:=by simp only[w,smul_sub,smul_smul];have v1:u*((1 - u)/u)=1 - u:=mul_div_cancel₀ _ u1.ne';rw[v1,sub_add_cancel]
    rw[← u2]
    exact h9 u9 v9 u1.le (sub_nonneg.2 hu_lt.le) (by ring)
  let g:Z->Z:=fun u=>f (u•y)
  let d:Z →L[Z] E:=ContinuousLinearMap.smulRight (1:Z →L[Z] Z) y
  have e:∀ u:Z,d u=u•y:=fun u=>by simp[d]
  have k3:CD ∞ g (Ioc 0 1):=by
   have h1:g=f ∘ d:=by ext u;simp[g,e]
   rw[h1]
   exact c.comp d.contDiff.contDiffOn (fun u hu=>by simpa[e] using q u hu)
  have h4:∀(ε:Z),0 < ε->ε < 1->∀(k:ℕ) (u:Z),u∈Icc ε 1 →
   iteratedDerivWithin k g (Icc ε 1) u=(iteratedFDeriv Z k f (u•y)) (fun _ => y):=by
   intro ε hε l k u hu;have g1:Icc ε 1⊆Ioc 0 1:=fun t ht=>⟨lt_of_lt_of_le hε ht.1,ht.2⟩
   have hf:UniqueDiffOn Z (Icc ε 1):=uniqueDiffOn_Icc l
   induction k generalizing u with
   | zero =>
    simp[iteratedDerivWithin_zero,iteratedFDeriv_zero_apply,g]
   | succ k ih =>
    rw[iteratedDerivWithin_succ]
    have hg:EqOn (iteratedDerivWithin k g (Icc ε 1))
     (fun t=>(iteratedFDeriv Z k f (t•y)) (fun _ => y)) (Icc ε 1) :=
     fun t ht=>ih t ht
    rw[derivWithin_congr hg (ih u hu)];have v2:u•y∈U:=q u (g1 hu)
    have s:DA (iteratedFDeriv Z k f) (u•y):=((Zh a c k).differentiableOn (by simp)).differentiableAt (a.mem_nhds v2)
    have h0:HasDerivAt (fun t:Z=>iteratedFDeriv Z k f (t•y))
     ((fderiv Z (iteratedFDeriv Z k f) (u•y)) y) u:=by
     have u3:HasDerivAt (fun t:Z=>t•y) y u:=by simpa using (hasDerivAt_id u).smul_const y
     exact s.hasFDerivAt.comp_hasDerivAt u u3
    let ev:(E [×k]→L[Z] Z) →L[Z] Z:=ContinuousMultilinearMap.apply Z (fun _ : Fin k=>E) Z (fun _ => y)
    have k4:HasDerivAt (fun t:Z=>(iteratedFDeriv Z k f (t•y)) (fun _ => y))
     (((fderiv Z (iteratedFDeriv Z k f) (u•y)) y) (fun _ => y)) u :=
     ev.hasFDerivAt.comp_hasDerivAt u h0
    rw[k4.hasDerivWithinAt.derivWithin (hf u hu)];rw[iteratedFDeriv_succ_apply_left];rfl
  have h7:∀ N:ℕ,
   ‖f y - ∑ k∈Finset.range (N+1),p k (fun _ => y)‖<=M*((N+1:ℕ):Z)*(B*‖y‖)^(N+1):=by
   intro N
   have k5:∀ ε:Z,0 < ε->ε < 1 →
    ‖f y - ∑ k∈Finset.range (N+1),
     ((1 - ε)^k/(k.factorial:Z))*((iteratedFDeriv Z k f (ε•y)) (fun _ => y))‖ ≤
     M*((N+1:ℕ):Z)*(B*‖y‖)^(N+1):=by
    intro ε hε l
    have u4:CD ((N:ℕ∞ω)+1) g (Icc ε 1):=by
     have hh:((N:ℕ∞ω)+1)<=(∞:ℕ∞ω):=by
      rw[show ((N:ℕ∞ω)+1)=((N+1:ℕ):ℕ∞ω) by norm_cast]
      exact WithTop.coe_le_coe.2 le_top
     exact(k3.mono (fun t ht=>⟨lt_of_lt_of_le hε ht.1,ht.2⟩)).of_le hh
    have g2:∀ t∈Icc ε 1,
     ‖iteratedDerivWithin (N+1) g (Icc ε 1) t‖<=M*B^(N+1)*((N+1).factorial:Z)*‖y‖^(N+1):=by
     intro t ht;rw[h4 ε hε l (N+1) t ht]
     have h1:‖(iteratedFDeriv Z (N+1) f (t•y)) (fun _ => y)‖ ≤
      ‖iteratedFDeriv Z (N+1) f (t•y)‖*‖y‖^(N+1):=by
      simpa[Finset.prod_const,Finset.card_univ,Fintype.card_fin] using (iteratedFDeriv Z (N+1) f (t•y)).le_opNorm (fun _ : Fin (N+1)=>y)
     have h2:=h5 (N+1) (t•y) (q t ⟨lt_of_lt_of_le hε ht.1,ht.2⟩);exact h1.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg (norm_nonneg _) _))
    have q6:=taylor_mean_remainder_bound l.le u4 (right_mem_Icc.2 l.le) g2
    have v3:taylorWithinEval g N (Icc ε 1) ε 1 =
     ∑ k∈Finset.range (N+1),((1 - ε)^k/(k.factorial:Z))*((iteratedFDeriv Z k f (ε•y)) (fun _ => y)):=by
     rw[taylorWithinEval,taylorWithin,map_sum];refine Finset.sum_congr rfl fun k _ => ?_
     rw[PolynomialModule.comp_single,PolynomialModule.eval_smul,PolynomialModule.eval_single,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,taylorCoeffWithin,pow_zero,one_smul,smul_eq_mul,smul_eq_mul,h4 ε hε l k ε (left_mem_Icc.2 l.le)];ring
    have hi:g 1=f y:=by simp[g]
    rw[hi,v3] at q6;refine q6.trans ?_
    have hn:(1 - ε)^(N+1)<=1:=pow_le_one₀ (by linarith) (by linarith)
    have v4:((N+1).factorial:Z)/(N.factorial:Z)=((N+1:ℕ):Z):=by rw[Nat.factorial_succ,Nat.cast_mul,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N))]
    calc M*B^(N+1)*((N+1).factorial:Z)*‖y‖^(N+1)*(1 - ε)^(N+1)/(N.factorial:Z)
     _ ≤ M*B^(N+1)*((N+1).factorial:Z)*‖y‖^(N+1)*1/(N.factorial:Z):=by
      gcongr
     _ = M*(((N+1).factorial:Z)/(N.factorial:Z))*(B*‖y‖)^(N+1):=by rw[mul_pow];ring
     _ = M*((N+1:ℕ):Z)*(B*‖y‖)^(N+1):=by rw[v4]
   have g3:Tendsto (fun ε:Z=>‖f y - ∑ k∈Finset.range (N+1),((1 - ε)^k/(k.factorial:Z))*((iteratedFDeriv Z k f (ε•y)) (fun _ => y))‖) (nhdsWithin 0 (Ioi 0))
    (nhds ‖f y - ∑ k∈Finset.range (N+1),p k (fun _ => y)‖):=by
    refine(tendsto_const_nhds.sub ?_).norm
    refine tendsto_finsetSum _ fun k _ => ?_
    have u5:Tendsto (fun ε:Z=>(1 - ε)^k/(k.factorial:Z))
     (nhdsWithin 0 (Ioi 0)) (nhds ((k.factorial:Z)⁻¹)):=by
     have h1:Tendsto (fun ε:Z=>(1 - ε)^k/(k.factorial:Z)) (nhds 0)
      (nhds ((1 - (0:Z))^k/(k.factorial:Z))) :=
      (((continuous_const.sub continuous_id).pow k).div_const _).continuousAt.tendsto
     simpa using h1.mono_left nhdsWithin_le_nhds
    have v5:Tendsto (fun ε:Z=>ε•y) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 U):=by
     rw[tendsto_nhdsWithin_iff];refine⟨?_,?_⟩
     · have h1:Tendsto (fun ε:Z=>ε•y) (nhds 0) (nhds ((0:Z)•y)) :=
        (continuous_id.smul continuous_const).continuousAt.tendsto
       simpa using h1.mono_left nhdsWithin_le_nhds
     · have v6:Ioo (0:Z) 1∈nhdsWithin (0:Z) (Ioi 0) :=
        Ioo_mem_nhdsGT zero_lt_one
       filter_upwards[v6] with ε hε
       exact q ε ⟨hε.1,hε.2.le⟩
    have v7:Tendsto (fun ε:Z=>(iteratedFDeriv Z k f (ε•y)) (fun _ => y))
     (nhdsWithin 0 (Ioi 0)) (nhds ((L k) (fun _ => y))):=by
     let ev:(E [×k]→L[Z] Z) →L[Z] Z:=ContinuousMultilinearMap.apply Z (fun _ : Fin k=>E) Z (fun _ => y)
     exact(ev.continuous.tendsto _).comp ((q2 k).comp v5)
    simpa[p,smul_eq_mul] using u5.mul v7
   refine le_of_tendsto g3 ?_
   filter_upwards[Ioo_mem_nhdsGT zero_lt_one] with ε hε
   exact k5 ε hε.1 hε.2
  have q7:HasSum (fun k:ℕ=>p k (fun _ => y)) (p.sum y):=by
   have u6:y∈Metric.eball (0:E) (j:ENNReal):=by rw[Metric.mem_eball,edist_zero_right,← ofReal_norm];exact(ENNReal.ofReal_lt_coe_iff (b:=j) (norm_nonneg y)).2 g4
   simpa using u7.hasSum u6
  have k1:Tendsto (fun N:ℕ=>‖f y - ∑ k∈Finset.range (N+1),p k (fun _ => y)‖)
   atTop (nhds ‖f y - p.sum y‖):=by
   have h1:=q7.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1);exact(tendsto_const_nhds.sub h1).norm
  have k6:Tendsto (fun N:ℕ=>M*((N+1:ℕ):Z)*(B*‖y‖)^(N+1))
   atTop (nhds 0):=by
   have k7:0<=B*‖y‖:=by positivity
   have q8:B*‖y‖ < 1:=by linarith
   have h1:Tendsto (fun n:ℕ=>(n:Z)*(B*‖y‖)^n) atTop (nhds 0):=by have:=tendsto_pow_const_mul_const_pow_of_lt_one (k:=1) k7 q8;simpa using this
   have h2:=(h1.comp (tendsto_add_atTop_nat 1)).const_mul M;simpa[mul_assoc] using h2
  have q9:‖f y - p.sum y‖<=0:=le_of_tendsto_of_tendsto k1 k6 (Eventually.of_forall h7);have hj:f y - p.sum y=0:=norm_le_zero_iff.1 q9;exact(sub_eq_zero.1 hj).symm
abbrev Zj {m:ℕ} (i:Fin m):ES (Fin m):=EuclideanSpace.single i (1:Z)
def Zk {m:ℕ} (a b:Fin m->Z):Set (ES (Fin m)) :=
 {x | ∀ i:Fin m,a i < x i/\x i < b i}
def Zl {m:ℕ} (r:Z):Set (ES (Fin m)) :=
 {x | ∀ i:Fin m,|x i| < r}
def Zm {m:ℕ} (r:Z):Set (ES (Fin m)) :=
 {x | ∀ i:Fin m,|x i| <= r}
def Zn {n:ℕ} (r:Z):Set (ES (Fin (n+1))) :=
 {x | (∀ i:Fin n,|x i.castSucc| < r)/\0 < x (Fin.last n)/\x (Fin.last n) < r}
def Zo {n:ℕ} (r:Z):Set (ES (Fin (n+1))) :=
 {x | (∀ i:Fin n,|x i.castSucc| <= r)/\0<=x (Fin.last n)/\x (Fin.last n)<=r}
lemma Zp {m:ℕ} (r:Z) :
 Zl (m:=m) r=Zk (fun _ => -r) (fun _ => r):=by
 ext x;simp[Zl,Zk,abs_lt]
lemma Zq {n:ℕ} (r:Z) :
 Zn (n:=n) r=Zk (fun i:Fin (n+1)=>if i=Fin.last n then 0 else -r) (fun _ => r):=by
 ext x;simp only[Zn,Zk,mem_ofPred_eq];constructor
 · rintro ⟨ht,hs0,hsr⟩ i;refine Fin.lastCases ?_ ?_ i
   · simp[hs0,hsr]
   · intro j;have a:j.castSucc≠Fin.last n:=Fin.castSucc_ne_last j;simp[a,abs_lt.1 (ht j)]
 · intro h;refine⟨fun j=>abs_lt.2 ?_,?_,?_⟩
   · have a:j.castSucc≠Fin.last n:=Fin.castSucc_ne_last j;simpa[a] using h j.castSucc
   · simpa using (h (Fin.last n)).1
   · simpa using (h (Fin.last n)).2
lemma Zr {m:ℕ} (a b:Fin m->Z):IsOpen (Zk a b):=by
 have c:Zk a b=⋂ i:Fin m,{x:ES (Fin m) | a i < x i/\x i < b i}:=by ext x;simp[Zk]
 rw[c];refine isOpen_iInter_of_finite fun i=>?_
 exact(isOpen_lt continuous_const (EuclideanSpace.proj i).continuous).inter (isOpen_lt (EuclideanSpace.proj i).continuous continuous_const)
lemma Zs {m:ℕ} (r:Z):IsOpen (Zl (m:=m) r):=by rw[Zp];exact Zr _ _
lemma Zt {n:ℕ} (r:Z):IsOpen (Zn (n:=n) r):=by rw[Zq];exact Zr _ _
lemma Zu {m:ℕ} (a b:Fin m->Z):MS (Zk a b):=(Zr a b).measurableSet
lemma Zv {m:ℕ} (r:Z):MS (Zl (m:=m) r):=(Zs r).measurableSet
lemma Zw {n:ℕ} (r:Z):MS (Zn (n:=n) r):=(Zt r).measurableSet
lemma Zx {m:ℕ} (a b:Fin m->Z):Convex Z (Zk a b):=by
 intro x f y j u v k n l i;simp only[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];constructor
 · have h1:u*a i<=u*x i:=mul_le_mul_of_nonneg_left (f i).1.le k;have h2:v*a i<=v*y i:=mul_le_mul_of_nonneg_left (j i).1.le n
   by_cases c:u=0
   · subst c;have d:v=1:=by linarith
     subst d;simpa using (j i).1
   · have e:u*a i < u*x i:=mul_lt_mul_of_pos_left (f i).1 (lt_of_le_of_ne k (Ne.symm c))
     calc a i=u*a i+v*a i:=by linear_combination -a i*l
      _ < u*x i+v*y i:=add_lt_add_of_lt_of_le e h2
 · have h1:u*x i<=u*b i:=mul_le_mul_of_nonneg_left (f i).2.le k;have h2:v*y i<=v*b i:=mul_le_mul_of_nonneg_left (j i).2.le n
   by_cases c:u=0
   · subst c;have d:v=1:=by linarith
     subst d;simpa using (j i).2
   · have e:u*x i < u*b i:=mul_lt_mul_of_pos_left (f i).2 (lt_of_le_of_ne k (Ne.symm c))
     calc u*x i+v*y i < u*b i+v*b i:=add_lt_add_of_lt_of_le e h2
      _ = b i:=by linear_combination b i*l
lemma Zy {m:ℕ} (r:Z):Convex Z (Zl (m:=m) r):=by rw[Zp];exact Zx _ _
lemma Zz {n:ℕ} (r:Z):Convex Z (Zn (n:=n) r):=by rw[Zq];exact Zx _ _
lemma ZA {n:ℕ} {r:Z} (c:0 < r) :
 (0:ES (Fin (n+1)))∈closure (Zn r):=by
 rw[Metric.mem_closure_iff];intro ε d;let t:Z:=min (r/2) (ε/2)
 have a:0 < t:=lt_min (by positivity) (by positivity)
 refine⟨t•Zj (Fin.last n),?_,?_⟩
 · refine⟨fun j=>?_,?_,?_⟩
   · simp[Zj,PiLp.smul_apply,Fin.castSucc_ne_last j,c]
   · simpa[Zj,PiLp.smul_apply,PiLp.single_apply] using a
   · have b:t < r:=(min_le_left _ _).trans_lt (by linarith)
     simpa[Zj,PiLp.smul_apply,PiLp.single_apply] using b
 · rw[dist_zero_left,norm_smul,norm_of_nonneg a.le]
   have h1:‖Zj (m:=n+1) (Fin.last n)‖=1:=by simp[Zj]
   rw[h1,mul_one]
   exact(min_le_right _ _).trans_lt (by linarith)
lemma ZB {m:ℕ} (r:Z):IK (Zm (m:=m) r):=by
 have a:IC (Zm (m:=m) r):=by
  have c:Zm (m:=m) r=⋂ i:Fin m,{x:ES (Fin m) | |x i| <= r}:=by ext x;simp[Zm]
  rw[c];exact isClosed_iInter fun i=>isClosed_le (EuclideanSpace.proj i).continuous.abs continuous_const
 have b:Zm (m:=m) r⊆Metric.closedBall 0 (sqrt m*max r 0):=by
  intro x d;rw[Metric.mem_closedBall,dist_zero_right]
  have e:‖x‖^2<=(sqrt m*max r 0)^2:=by
   rw[EuclideanSpace.norm_sq_eq,mul_pow,sq_sqrt (Nat.cast_nonneg m)]
   calc ∑ i:Fin m,‖x i‖^2
    _ ≤ ∑ _i:Fin m,(max r 0)^2:=by
     refine Finset.sum_le_sum fun i _ => ?_
     rw[norm_eq_abs];exact pow_le_pow_left₀ (abs_nonneg _) ((d i).trans (le_max_left _ _)) 2
    _ = (m:Z)*(max r 0)^2:=by simp
  nlinarith[norm_nonneg x,mul_nonneg (sqrt_nonneg m) (le_max_right r 0)]
 exact(isCompact_closedBall _ _).of_isClosed_subset a b
lemma ZC {n:ℕ} (r:Z):IK (Zo (n:=n) r):=by
 have a:IC (Zo (n:=n) r):=by
  have h1:IC (Zm (m:=n+1) r):=(ZB r).isClosed
  have h2:IC {x:ES (Fin (n+1)) | 0<=x (Fin.last n)}:=isClosed_le continuous_const (EuclideanSpace.proj (Fin.last n)).continuous
  have c:Zo (n:=n) r=Zm r∩{x | 0<=x (Fin.last n)}:=by
   ext x;simp only[Zo,Zm,mem_inter_iff,mem_ofPred_eq];constructor
   · rintro ⟨ht,hs0,hsr⟩;refine⟨fun i=>Fin.lastCases ?_ (fun j=>ht j) i,hs0⟩
     rw[abs_of_nonneg hs0];exact hsr
   · rintro ⟨hb,hs0⟩;refine⟨fun j=>hb j.castSucc,hs0,?_⟩
     have:=hb (Fin.last n);rwa[abs_of_nonneg hs0] at this
  rw[c];exact h1.inter h2
 have b:Zo (n:=n) r⊆Zm r:=by
  intro x ⟨ht,hs0,hsr⟩ i;refine Fin.lastCases ?_ (fun j=>ht j) i
  rw[abs_of_nonneg hs0];exact hsr
 exact(ZB r).of_isClosed_subset a b
lemma ZD {m:ℕ} {r:Z} (d:0 < m) :
 Zl (m:=m) (r/sqrt m)⊆Metric.ball (0:ES (Fin m)) r:=by
 intro x k;rw[Metric.mem_ball,dist_zero_right];have a:(0:Z) < m:=Nat.cast_pos.2 d;have b:0 < sqrt m:=sqrt_pos.2 a
 have f:0 < r:=by
  have h0:0 <= |x ⟨0,d⟩| := abs_nonneg _
  have j:=k ⟨0,d⟩;have e:0 < r/sqrt m:=lt_of_le_of_lt h0 j;exact(div_pos_iff_of_pos_right b).1 e
 have l:‖x‖^2 < r^2:=by
  rw[EuclideanSpace.norm_sq_eq]
  have c:∀ i:Fin m,‖x i‖^2 < (r/sqrt m)^2:=fun i=>by
   rw[norm_eq_abs]
   exact pow_lt_pow_left₀ (k i) (abs_nonneg _) (by norm_num)
  calc ∑ i:Fin m,‖x i‖^2
   _ < ∑ _i:Fin m,(r/sqrt m)^2:=Finset.sum_lt_sum_of_nonempty ⟨⟨0,d⟩,Finset.mem_univ _⟩ fun i _ => c i
   _ = (m:Z)*(r^2/m):=by rw[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,div_pow,sq_sqrt a.le]
   _ = r^2:=mul_div_cancel₀ _ a.ne'
 nlinarith[norm_nonneg x]
def ZE {m:ℕ} (i:Fin m) (f:ES (Fin m)->Z)
 (x:ES (Fin m)):Z :=
 fderiv Z f x (Zj i)
def ZF {m:ℕ}:List (Fin m) →
 (ES (Fin m)->Z)->ES (Fin m)->Z
 | [],f=>f
 | i :: w,f=>ZE i (ZF w f)
lemma ZG {m:ℕ} {f:ES (Fin m)->Z} {x:ES (Fin m)} (d:DA f x) (i:Fin m) :
 ZE i f x=deriv (fun t:Z=>f (x+t•Zj i)) 0:=by
 have a:HasDerivAt (fun t:Z=>x+t•Zj i) (Zj i) 0:=by simpa using ((hasDerivAt_id (0:Z)).smul_const (Zj i)).const_add x
 have c:HF f (fderiv Z f x) (x+(0:Z)•Zj i):=by simpa using d.hasFDerivAt
 have b:HasDerivAt (fun t:Z=>f (x+t•Zj i)) (fderiv Z f x (Zj i)) 0:=c.comp_hasDerivAt 0 a
 exact b.deriv.symm
lemma ZH {m:ℕ} {f g:ES (Fin m)->Z} {x:ES (Fin m)} (a:DA f x) (b:DA g x) (i:Fin m) :
 ZE i (fun y=>f y+g y) x=ZE i f x+ZE i g x:=by
 simp only[ZE,fderiv_fun_add a b,FunLike.coe_add,Pi.add_apply]
lemma ZI {m:ℕ} {f g:ES (Fin m)->Z} {x:ES (Fin m)} (a:DA f x) (b:DA g x) (i:Fin m) :
 ZE i (fun y=>f y - g y) x=ZE i f x - ZE i g x:=by
 simp only[ZE,fderiv_fun_sub a b,FunLike.coe_sub,Pi.sub_apply]
lemma ZJ {m:ℕ} {f:ES (Fin m)->Z} {x:ES (Fin m)} (c:Z) (a:DA f x) (i:Fin m) :
 ZE i (fun y=>c*f y) x=c*ZE i f x:=by
 simp only[ZE,fderiv_const_mul a,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul]
lemma ZK {m:ℕ} {f g:ES (Fin m)->Z} {x:ES (Fin m)} (a:DA f x) (b:DA g x) (i:Fin m) :
 ZE i (fun y=>f y*g y) x=ZE i f x*g x+f x*ZE i g x:=by
 simp only[ZE,fderiv_fun_mul a b,FunLike.coe_add,Pi.add_apply,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul];ring
lemma ZL {m:ℕ} {ι:Type*} (s:Finset ι)
 {f:ι->ES (Fin m)->Z} {x:ES (Fin m)}
 (b:∀ a∈s,DA (f a) x) (i:Fin m) :
 ZE i (fun y=>∑ a∈s,f a y) x=∑ a∈s,ZE i (f a) x:=by
 simp only[ZE,fderiv_fun_sum b,sum_apply]
lemma ZM {m:ℕ} {U:Set (ES (Fin m))} (a:IsOpen U)
 {f:ES (Fin m)->Z} (b:CD ∞ f U) (i:Fin m) :
 CD ∞ (ZE i f) U:=by
 let ev:(ES (Fin m) →L[Z] Z) →L[Z] Z:=C1 (Zj i);change CD ∞ (ev ∘ fderiv Z f) U
 exact ev.contDiff.comp_contDiffOn (b.fderiv_of_isOpen a (le_of_eq (by rw[← WithTop.coe_one,← WithTop.coe_add,top_add])))
lemma ZN {m:ℕ} {U:Set (ES (Fin m))} (a:IsOpen U)
 {f:ES (Fin m)->Z} (b:CD ∞ f U) (w:List (Fin m)) :
 CD ∞ (ZF w f) U:=by
 induction w with
 | nil=>exact b
 | cons i w ih=>exact ZM a ih i
lemma ZO {m:ℕ} {U:Set (ES (Fin m))} (c:IsOpen U)
 {f g:ES (Fin m)->Z} (b:EqOn f g U) {x:ES (Fin m)}
 (d:x∈U) (i:Fin m) :
 ZE i f x=ZE i g x:=by
 have a:f =ᶠ[nhds x] g:=eventuallyEq_iff_exists_mem.2 ⟨U,c.mem_nhds d,b⟩;simp only[ZE,a.fderiv_eq]
lemma ZP {m:ℕ} {U:Set (ES (Fin m))} (k:IsOpen U)
 {f:ES (Fin m)->Z} (n:CD 2 f U)
 {x:ES (Fin m)} (p:x∈U) (i j:Fin m) :
 ZE i (ZE j f) x=ZE j (ZE i f) x:=by
 have l:ContDiffAt Z 2 f x:=n.contDiffAt (k.mem_nhds p)
 have c:=l.isSymmSndFDerivAt (by simp)
 have d:DA (fderiv Z f) x :=
  (n.fderiv_of_isOpen k (by norm_num:(1:ℕ∞ω)+1<=2)).differentiableOn (by simp)
   |>.differentiableAt (k.mem_nhds p)
 have h1:∀ a b:Fin m,ZE a (ZE b f) x=(fderiv Z (fderiv Z f) x (Zj a)) (Zj b):=by intro a b;let ev:(ES (Fin m) →L[Z] Z) →L[Z] Z:=C1 (Zj b);have e:HF (ev ∘ fderiv Z f) (ev.comp (fderiv Z (fderiv Z f) x)) x:=ev.hasFDerivAt.comp x d.hasFDerivAt;change fderiv Z (ev ∘ fderiv Z f) x (Zj a)=_;rw[e.fderiv];rfl
 rw[h1 i j,h1 j i];exact c.eq (Zj i) (Zj j)
lemma ZQ {m:ℕ} {U:Set (ES (Fin m))} (a:IsOpen U)
 {f:ES (Fin m)->Z} (d:CD ∞ f U)
 (w:List (Fin m)) (j:Fin m) {x:ES (Fin m)} (c:x∈U) :
 ZF w (ZE j f) x=ZE j (ZF w f) x:=by
 induction w generalizing x with
 | nil=>rfl
 | cons i w ih =>
  simp only[ZF];have b:EqOn (ZF w (ZE j f)) (ZE j (ZF w f)) U:=fun y hy=>ih hy
  rw[ZO a b c i]
  have h2:CD 2 (ZF w f) U:=(ZN a d w).of_le (by change ((2:ℕ∞):ℕ∞ω)<=((⊤:ℕ∞):ℕ∞ω);exact WithTop.coe_le_coe.2 le_top)
  exact ZP a h2 c i j
lemma ZR {m:ℕ} {U:Set (ES (Fin m))}
 (c:IsOpen U) {f:ES (Fin m)->Z} (i:CD ∞ f U)
 {k:ℕ} (idx:Fin k->Fin m) {x:ES (Fin m)} (e:x∈U) :
 (iteratedFDeriv Z k f x) (fun r=>Zj (idx r))=ZF (List.ofFn idx) f x:=by
 induction k generalizing x with
 | zero =>
  simp[iteratedFDeriv_zero_apply,ZF]
 | succ k ih =>
  rw[List.ofFn_succ,ZF,iteratedFDeriv_succ_apply_left]
  have d:EqOn (fun y=>(iteratedFDeriv Z k f y) (fun r=>Zj (idx r.succ)))
   (ZF (List.ofFn (fun r=>idx r.succ)) f) U :=
   fun y hy=>ih (fun r=>idx r.succ) hy
  rw[← ZO c d e (idx 0)]
  have a:DA (iteratedFDeriv Z k f) x:=((Zh c i k).differentiableOn (by simp)).differentiableAt (c.mem_nhds e)
  let ev:(ES (Fin m) [×k]→L[Z] Z) →L[Z] Z:=ContinuousMultilinearMap.apply Z (fun _ : Fin k=>ES (Fin m)) Z (fun r=>Zj (idx r.succ))
  have b:HF (ev ∘ iteratedFDeriv Z k f)
   (ev.comp (fderiv Z (iteratedFDeriv Z k f) x)) x :=
   ev.hasFDerivAt.comp x a.hasFDerivAt
  change _ = fderiv Z (ev ∘ iteratedFDeriv Z k f) x (Zj (idx 0));rw[b.fderiv];rfl
lemma ZS {m:ℕ} {U:Set (ES (Fin m))} (e:IsOpen U)
 {f:ES (Fin m)->Z} (q:CD 2 f U)
 {x:ES (Fin m)} (p:x∈U) :
 Laplacian.laplacian f x=∑ i:Fin m,ZE i (ZE i f) x:=by
 have c:=congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin m) Z)) x;rw[c];refine Finset.sum_congr rfl fun i _ => ?_
 have k:EuclideanSpace.basisFun (Fin m) Z i=Zj i:=by ext j;simp[Zj,PiLp.single_apply,EuclideanSpace.basisFun_apply]
 rw[k,iteratedFDeriv_succ_apply_left]
 have a:DA (iteratedFDeriv Z 1 f) x:=by
  let e1:(ES (Fin m) →L[Z] Z) →L[Z] (ES (Fin m) [×1]→L[Z] Z):=(continuousMultilinearCurryFin1 Z (ES (Fin m)) Z).symm.toLinearIsometry.toContinuousLinearMap
  have d:iteratedFDeriv Z 1 f=(e1:(ES (Fin m) →L[Z] Z)->_) ∘ fderiv Z f:=by ext y v;change (iteratedFDeriv Z 1 f y) v=fderiv Z f y (v 0);rw[iteratedFDeriv_one_apply]
  rw[d]
  have l:DA (fderiv Z f) x:=((q.fderiv_of_isOpen e (by norm_num:(1:ℕ∞ω)+1<=2)).differentiableOn (by simp)).differentiableAt (e.mem_nhds p)
  exact e1.differentiableAt.comp x l
 have n:EqOn (fun y=>(iteratedFDeriv Z 1 f y) (fun _ => Zj i)) (ZE i f) U:=by intro y _;dsimp only;rw[iteratedFDeriv_one_apply];rfl
 rw[← ZO e n p i];let ev:(ES (Fin m) [×1]→L[Z] Z) →L[Z] Z:=ContinuousMultilinearMap.apply Z (fun _ : Fin 1=>ES (Fin m)) Z (fun _ => Zj i)
 have b:HF (ev ∘ iteratedFDeriv Z 1 f)
  (ev.comp (fderiv Z (iteratedFDeriv Z 1 f) x)) x :=
  ev.hasFDerivAt.comp x a.hasFDerivAt
 change _ = fderiv Z (ev ∘ iteratedFDeriv Z 1 f) x (Zj i);rw[b.fderiv];change ((fderiv Z (iteratedFDeriv Z 1 f) x) (Zj i)) (Fin.tail ![Zj i,Zj i])=((fderiv Z (iteratedFDeriv Z 1 f) x) (Zj i)) (fun _ => Zj i)
 congr 1;ext r;fin_cases r;rfl
def ZT:Z->Z :=
 fun u=>if u<=0 then 1
  else (({ rIn:=1,rOut:=2,rIn_pos:=zero_lt_one,rIn_lt_rOut:=one_lt_two }:ContDiffBump (0:Z)) (1+u))
lemma ZU {u:Z} (a:u<=0):ZT u=1:=by simp[ZT,a]
lemma ZV {u:Z} (c:1<=u):ZT u=0:=by
 have a:¬ u<=0:=by linarith
 simp only[ZT,if_neg a];let b:ContDiffBump (0:Z):=⟨1,2,zero_lt_one,one_lt_two⟩
 exact b.zero_of_le_dist (by
  rw[dist_zero_right,norm_eq_abs,abs_of_nonneg (by linarith)]
  show (2:Z)<=1+u;linarith)
lemma ZW (u:Z):0<=ZT u/\ZT u<=1:=by
 let b:ContDiffBump (0:Z):=⟨1,2,zero_lt_one,one_lt_two⟩;dsimp[ZT]
 split_ifs
 · exact⟨zero_le_one,le_rfl⟩
 · exact⟨b.nonneg,b.le_one⟩
lemma ZX:ContDiff Z ∞ ZT:=by
 let b:ContDiffBump (0:Z):=⟨1,2,zero_lt_one,one_lt_two⟩;rw[contDiff_iff_contDiffAt];intro u
 by_cases hu:u < 0
 · have a:ZT =ᶠ[nhds u] fun _ => (1:Z):=by
    filter_upwards[Iio_mem_nhds hu] with t c
    exact ZU c.le
   exact contDiffAt_const.congr_of_eventuallyEq a
 · have d:-1 < u:=by linarith
   have a:ZT =ᶠ[nhds u] fun t=>b (1+t):=by
    filter_upwards[Ioi_mem_nhds d] with t c
    dsimp[ZT]
    split_ifs with i
    · symm;have f:-1 < t:=mem_Ioi.1 c
      exact b.one_of_mem_closedBall (by
       rw[Metric.mem_closedBall,dist_zero_right,norm_eq_abs,abs_of_nonneg (by linarith)]
       show 1+t<=(1:Z);linarith)
    · rfl
   have e:ContDiffAt Z ∞ (fun t:Z=>b (1+t)) u:=(b.contDiff.comp (contDiff_const.add contDiff_id)).contDiffAt
   exact e.congr_of_eventuallyEq a
lemma ZY:∃ C:Z,0 < C/\∀ u:Z,|deriv ZT u| <= C:=by
 have d:Continuous (fun u:Z => |deriv ZT u|):=(ZX.continuous_deriv (by simp)).abs
 rcases (isCompact_Icc (a:=(0:Z)) (b:=1)).exists_bound_of_continuousOn d.continuousOn with⟨M,j⟩
 refine⟨max M 1,by positivity,fun u=>?_⟩
 by_cases h0:u < 0
 · have c:ZT =ᶠ[nhds u] fun _ => (1:Z):=by
    filter_upwards[Iio_mem_nhds h0] with t i;exact ZU i.le
   rw[c.deriv_eq,deriv_const];simp
 · by_cases h1:1 < u
   · have c:ZT =ᶠ[nhds u] fun _ => (0:Z):=by
      filter_upwards[Ioi_mem_nhds h1] with t i;exact ZV i.le
     rw[c.deriv_eq,deriv_const];simp
   · have f:u∈Icc (0:Z) 1:=⟨not_lt.1 h0,not_lt.1 h1⟩;have e:=j u f;rw[norm_eq_abs,abs_abs] at e;exact e.trans (le_max_left _ _)
def ZZ:Z:=Classical.choose ZY
lemma Z0:0 < ZZ:=(Classical.choose_spec ZY).1
lemma Z1 (u:Z) : |deriv ZT u| <= ZZ:=(Classical.choose_spec ZY).2 u
def Z2 (r₁ r₂ t:Z):Z :=
 let a:=(r₂ - r₁)/2
 ZT ((t - r₁)/a)*ZT ((-t - r₁)/a)
lemma Z3 (r₁ r₂ t:Z):0<=Z2 r₁ r₂ t/\Z2 r₁ r₂ t<=1:=by dsimp[Z2];have h1:=ZW ((t - r₁)/((r₂ - r₁)/2));have h2:=ZW ((-t - r₁)/((r₂ - r₁)/2));exact⟨mul_nonneg h1.1 h2.1,mul_le_one₀ h1.2 h2.1 h2.2⟩
lemma Z4 {r₁ r₂ t:Z} (d:r₁ < r₂) (c : |t| <= r₁):Z2 r₁ r₂ t=1:=by
 have a:0 < (r₂ - r₁)/2:=by linarith
 have b:=abs_le.1 c;dsimp[Z2]
 rw[ZU (div_nonpos_of_nonpos_of_nonneg (by linarith) a.le),ZU (div_nonpos_of_nonpos_of_nonneg (by linarith) a.le),mul_one]
lemma Z5 {r₁ r₂ t:Z} (d:r₁ < r₂) (c:(r₁+r₂)/2 <= |t|):Z2 r₁ r₂ t=0:=by
 have b:0 < (r₂ - r₁)/2:=by linarith
 dsimp[Z2]
 rcases le_or_gt 0 t with ht0 | ht0
 · rw[abs_of_nonneg ht0] at c
   have a:1<=(t - r₁)/((r₂ - r₁)/2):=(one_le_div b).2 (by linarith)
   rw[ZV a,zero_mul]
 · rw[abs_of_neg ht0] at c
   have a:1<=(-t - r₁)/((r₂ - r₁)/2):=(one_le_div b).2 (by linarith)
   rw[ZV a,mul_zero]
lemma Z6 (r₁ r₂:Z):ContDiff Z ∞ (Z2 r₁ r₂):=by
 unfold Z2
 exact(ZX.comp ((contDiff_id.sub contDiff_const).div_const _)).mul (ZX.comp ((contDiff_id.neg.sub contDiff_const).div_const _))
lemma Z7 {r₁ r₂:Z} (u:r₁ < r₂) (t:Z) :
 |deriv (Z2 r₁ r₂) t| <= 4*ZZ/(r₂ - r₁):=by
 set a:=(r₂ - r₁)/2 with hδ_def
 have m:0 < a:=by linarith
 let b:Z->Z:=fun s=>ZT ((s - r₁)/a)
 let c:Z->Z:=fun s=>ZT ((-s - r₁)/a)
 have j:HasDerivAt b (deriv ZT ((t - r₁)/a)*(1/a)) t:=by
  have d:HasDerivAt (fun s:Z=>(s - r₁)/a) (1/a) t:=by simpa using ((hasDerivAt_id t).sub_const r₁).div_const a
  exact(ZX.differentiable (by simp) _).hasDerivAt.comp t d
 have k:HasDerivAt c (deriv ZT ((-t - r₁)/a)*(-1/a)) t:=by
  have d:HasDerivAt (fun s:Z=>(-s - r₁)/a) (-1/a) t:=by simpa using ((hasDerivAt_id t).neg.sub_const r₁).div_const a
  exact(ZX.differentiable (by simp) _).hasDerivAt.comp t d
 have l:HasDerivAt (Z2 r₁ r₂) ((deriv ZT ((t - r₁)/a)*(1/a))*c t+b t*(deriv ZT ((-t - r₁)/a)*(-1/a))) t:=j.mul k;rw[l.deriv];have n:=ZW ((t - r₁)/a);have e:=ZW ((-t - r₁)/a)
 calc |(deriv ZT ((t - r₁)/a)*(1/a))*c t+b t*(deriv ZT ((-t - r₁)/a)*(-1/a))|
  _ ≤ |(deriv ZT ((t - r₁)/a)*(1/a))*c t| +
   |b t*(deriv ZT ((-t - r₁)/a)*(-1/a))| := abs_add_le _ _
  _ = |deriv ZT ((t - r₁)/a)| * (1/a)*c t +
   b t*(|deriv ZT ((-t - r₁)/a)| * (1/a)):=by
   rw[abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg n.1,abs_of_nonneg e.1,abs_of_pos (one_div_pos.2 m),show |-1/a| = 1/a by rw[neg_div,abs_neg,abs_of_pos (one_div_pos.2 m)]]
  _ ≤ ZZ*(1/a)*1+1*(ZZ*(1/a)):=by
   have h1:=Z1 ((t - r₁)/a);have h2:=Z1 ((-t - r₁)/a)
   have p:0<=1/a:=by positivity
   have q:0<=ZZ:=Z0.le
   have f : |deriv ZT ((t - r₁)/a)| * (1/a)*c t ≤
    ZZ*(1/a)*1 :=
    mul_le_mul (mul_le_mul_of_nonneg_right h1 p) e.2 e.1 (by positivity)
   have i:b t*(|deriv ZT ((-t - r₁)/a)| * (1/a)) ≤
    1*(ZZ*(1/a)) :=
    mul_le_mul n.2 (mul_le_mul_of_nonneg_right h2 p) (by positivity) zero_le_one
   exact add_le_add f i
  _ = 4*ZZ/(r₂ - r₁):=by rw[hδ_def];field_simp[(sub_pos.2 u).ne'];ring
def Z8 {m:ℕ} (r₁ r₂:Z) (x:ES (Fin m)):Z:=∏ i:Fin m,Z2 r₁ r₂ (x i)
lemma Z9 {m:ℕ} (r₁ r₂:Z) (x:ES (Fin m)) :
 0<=Z8 r₁ r₂ x/\Z8 r₁ r₂ x<=1:=by
 refine⟨Finset.prod_nonneg fun i _ => (Z3 r₁ r₂ (x i)).1,Finset.prod_le_one (fun i _ => (Z3 r₁ r₂ (x i)).1) (fun i _ => (Z3 r₁ r₂ (x i)).2)⟩
lemma Ya {m:ℕ} {r₁ r₂:Z} (a:r₁ < r₂) {x:ES (Fin m)}
 (b:x∈Zm r₁):Z8 r₁ r₂ x=1 :=
 Finset.prod_eq_one fun i _ => Z4 a (b i)
lemma Yb {m:ℕ} {r₁ r₂:Z} (a:r₁ < r₂) {x:ES (Fin m)}
 (b:∃ i:Fin m,(r₁+r₂)/2 <= |x i|):Z8 r₁ r₂ x=0:=by
 rcases b with⟨i,c⟩;exact Finset.prod_eq_zero (Finset.mem_univ i) (Z5 a c)
lemma Yc {m:ℕ} (r₁ r₂:Z):ContDiff Z ∞ (Z8 (m:=m) r₁ r₂):=by
 unfold Z8
 have b:∀ s:Finset (Fin m),
  ContDiff Z ∞ (fun x:ES (Fin m)=>∏ i∈s,Z2 r₁ r₂ (x i)):=by
  intro s;refine Finset.induction_on s ?_ ?_
  · simpa using (contDiff_const:ContDiff Z ∞ (fun _ : ES (Fin m)=>(1:Z)))
  · intro a s ha ih
    have c:(fun x:ES (Fin m)=>∏ i∈insert a s,Z2 r₁ r₂ (x i)) =
     fun x=>Z2 r₁ r₂ (x a)*∏ i∈s,Z2 r₁ r₂ (x i) :=
     funext fun x=>Finset.prod_insert ha
    rw[c];exact((Z6 r₁ r₂).comp (EuclideanSpace.proj a).contDiff).mul ih
 exact b Finset.univ
lemma Yd {m:ℕ} {r₁ r₂:Z} (f:r₁ < r₂)
 (x:ES (Fin m)) (i:Fin m) :
 |ZE i (Z8 r₁ r₂) x| <= 4*ZZ/(r₂ - r₁):=by
 have c:DA (Z8 r₁ r₂) x:=(Yc r₁ r₂).differentiable (by simp) x
 rw[ZG c i]
 have d:(fun t:Z=>Z8 r₁ r₂ (x+t•Zj i)) =
  fun t:Z=>(∏ j∈Finset.univ.erase i,Z2 r₁ r₂ (x j))*Z2 r₁ r₂ (x i+t):=by
  ext t;dsimp[Z8];rw[← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),mul_comm];congr 1
  · refine Finset.prod_congr rfl fun j hj=>?_
    have e:j≠i:=Finset.ne_of_mem_erase hj;simp[e]
  · simp
 rw[d]
 have hd:HasDerivAt (fun t:Z=>Z2 r₁ r₂ (x i+t)) (deriv (Z2 r₁ r₂) (x i)) 0:=by
  have h1:HasDerivAt (Z2 r₁ r₂) (deriv (Z2 r₁ r₂) (x i)) (x i+0):=by simpa using ((Z6 r₁ r₂).differentiable (by simp) (x i)).hasDerivAt
  have h2:HasDerivAt (fun t:Z=>x i+t) 1 0:=(hasDerivAt_id (0:Z)).const_add (x i)
  have hc:=h1.comp (0:Z) h2;rw[mul_one] at hc;exact hc
 have b:=hd.const_mul (∏ j∈Finset.univ.erase i,Z2 r₁ r₂ (x j));rw[b.deriv,abs_mul]
 have a : |∏ j∈Finset.univ.erase i,Z2 r₁ r₂ (x j)| <= 1:=by
  rw[abs_of_nonneg (Finset.prod_nonneg fun j _ => (Z3 r₁ r₂ (x j)).1)]
  exact Finset.prod_le_one (fun j _ => (Z3 r₁ r₂ (x j)).1) (fun j _ => (Z3 r₁ r₂ (x j)).2)
 calc |∏ j∈Finset.univ.erase i,Z2 r₁ r₂ (x j)| * |deriv (Z2 r₁ r₂) (x i)|
  _ ≤ 1*(4*ZZ/(r₂ - r₁)):=mul_le_mul a (Z7 f (x i)) (abs_nonneg _) zero_le_one
  _ = 4*ZZ/(r₂ - r₁):=one_mul _
def Ye (m:ℕ):ES (Fin m) ≃ᵐ (Fin m->Z):=(EuclideanSpace.equiv (Fin m) Z).toHomeomorph.toMeasurableEquiv
lemma Yf (m:ℕ) :
 MeasurePreserving (Ye m) volume volume :=
 PiLp.volume_preserving_ofLp (Fin m)
def Yg {m:ℕ} (i:Fin (m+1)) :
 ES (Fin (m+1)) ≃ᵐ Z × ES (Fin m) :=
 (Ye (m+1)).trans ((MeasurableEquiv.piFinSuccAbove (fun _ => Z) i).trans ((MeasurableEquiv.refl Z).prodCongr (Ye m).symm))
@[simp] lemma Yh {m:ℕ} (i:Fin (m+1)) (x:ES (Fin (m+1))):(Yg i x).1=x i:=rfl
@[simp] lemma Yi {m:ℕ} (i:Fin (m+1)) (x:ES (Fin (m+1))) (k:Fin m):(Yg i x).2 k=x (i.succAbove k):=rfl
@[simp] lemma Yj {m:ℕ} (i:Fin (m+1)) (t:Z)
 (y:ES (Fin m)):((Yg i).symm (t,y)) i=t:=by
 change (Fin.insertNth (α:=fun _ => Z) i t y.ofLp) i=t
 exact Fin.insertNth_apply_same (α:=fun _ => Z) i t y.ofLp
@[simp] lemma Yk {m:ℕ} (i:Fin (m+1)) (t:Z) (y:ES (Fin m)) (k:Fin m) :
 ((Yg i).symm (t,y)) (i.succAbove k)=y k:=by
 change (Fin.insertNth (α:=fun _ => Z) i t y.ofLp) (i.succAbove k)=y k
 exact Fin.insertNth_apply_succAbove (α:=fun _ => Z) i t y.ofLp k
lemma Yl {m:ℕ} (i:Fin (m+1)) :
 MeasurePreserving (Yg i) volume (volume.prod volume):=by
 have h1:MeasurePreserving (Ye (m+1)) volume volume:=Yf (m+1)
 have h2:MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1)=>Z) i)
  volume (volume.prod volume) :=
  volume_preserving_piFinSuccAbove (fun _ : Fin (m+1)=>Z) i
 have h3:MeasurePreserving (Ye m).symm volume volume:=(Yf m).symm
 have h4:MeasurePreserving ((MeasurableEquiv.refl Z).prodCongr
  (Ye m).symm) (volume.prod volume) (volume.prod volume) :=
  (MeasurePreserving.id volume).prod h3
 exact(h4.comp h2).comp h1
lemma Ym {m:ℕ} {a b:Fin (m+1)->Z} (_hab:∀ j,a j < b j)
 {h:ES (Fin (m+1))->Z}
 (h0:CD 1 h (Zk a b))
 {w:Z} (q0:0 < w) (i:Fin (m+1))
 (q:∀ x∈Zk a b,(x i<=a i+w\/b i - w<=x i)->h x=0)
 (k3:IntegrableOn (ZE i h) (Zk a b) volume) :
 ∫ x in Zk a b,ZE i h x=0:=by
 let e:=Yg i;have k9:=Yl i;let a':Fin m->Z:=fun j=>a (i.succAbove j)
 let b':Fin m->Z:=fun j=>b (i.succAbove j)
 let S:Set (Z × ES (Fin m)):=Ioo (a i) (b i) ×ˢ Zk a' b'
 have h2:e ⁻¹' S=Zk a b:=by
  ext x;simp only[mem_preimage,S,mem_prod,mem_Ioo,Zk,mem_ofPred_eq,e,Yh,Yi,a',b'];constructor
  · rintro ⟨hi_mem,hrest⟩ j
    by_cases hj:j=i
    · subst hj;exact hi_mem
    · rcases Fin.exists_succAbove_eq hj with⟨k,rfl⟩;exact hrest k
  · intro hx;exact⟨hx i,fun k=>hx (i.succAbove k)⟩
 have v:(fun p=>ZE i h (e.symm p)) ∘ (e:ES (Fin (m+1))->_)=ZE i h:=funext fun x=>congrArg (ZE i h) (e.symm_apply_apply x)
 have h6:∫ x in Zk a b,ZE i h x =
  ∫ p in S,ZE i h (e.symm p) ∂(volume.prod volume):=by
  rw[← h2];have h1:=k9.setIntegral_preimage_emb e.measurableEmbedding (fun p=>ZE i h (e.symm p)) S
  rw[← h1]
  exact setIntegral_congr_fun (Zu a b |>.congr h2.symm) fun x _ => (congrFun v x).symm
 rw[h6]
 have g5:IntegrableOn (fun p=>ZE i h (e.symm p)) S (volume.prod volume):=by
  rw[← h2] at k3;refine(k9.integrableOn_comp_preimage e.measurableEmbedding (s:=S) (f:=fun p=>ZE i h (e.symm p))).1 ?_
  rwa[v]
 have h7:∫ p in S,ZE i h (e.symm p) ∂(volume.prod volume) =
  ∫ y in Zk a' b',∫ t in Ioo (a i) (b i),ZE i h (e.symm (t,y)):=by
  have hrest:(volume.prod volume).restrict S =
   (volume.restrict (Ioo (a i) (b i))).prod (volume.restrict (Zk a' b')):=by
   dsimp[S];rw[Measure.prod_restrict]
  rw[hrest]
  exact integral_prod_symm (fun p=>ZE i h (e.symm p)) (by rwa[← hrest])
 rw[h7];refine setIntegral_eq_zero_of_forall_eq_zero fun y hy=>?_
 let φ:Z->Z:=fun t=>h (e.symm (t,y))
 have c:∀ t∈Ioo (a i) (b i),e.symm (t,y)∈Zk a b:=fun t ht=>by rw[← h2,mem_preimage,e.apply_symm_apply];exact⟨ht,hy⟩
 have l:∀ t∈Ioo (a i) (b i),HasDerivAt φ (ZE i h (e.symm (t,y))) t:=by
  intro t ht;have g0:=c t ht
  have g6:DA h (e.symm (t,y)):=(h0.differentiableOn (by simp)).differentiableAt ((Zr a b).mem_nhds g0)
  have k5:HasDerivAt (fun s:Z=>e.symm (s,y)) (Zj i) t:=by
   have u:(fun s:Z=>e.symm (s,y))=fun s:Z=>e.symm (t,y)+(s - t)•Zj i:=by
    ext s j
    by_cases hj:j=i
    · subst hj;simp[e,Zj,PiLp.add_apply,PiLp.smul_apply]
    · rcases Fin.exists_succAbove_eq hj with⟨k,rfl⟩;simp[e,Zj,PiLp.add_apply,PiLp.smul_apply,Fin.succAbove_ne i k]
   rw[u]
   have g1:HasDerivAt (fun s:Z=>s - t) 1 t:=by simpa using (hasDerivAt_id t).sub_const t
   simpa using (g1.smul_const (Zj i)).const_add (e.symm (t,y))
  have g2:HF h (fderiv Z h (e.symm (t,y))) (e.symm (t,y)):=g6.hasFDerivAt;exact g2.comp_hasDerivAt t k5
 by_cases h9:b i - a i<=2*w
 · have g3:∀ t∈Ioo (a i) (b i),φ t=0:=fun t ht=>by
    have k6:(e.symm (t,y)) i<=a i+w\/b i - w<=(e.symm (t,y)) i:=by
     have k0:(e.symm (t,y)) i=t:=Yj i t y;rw[k0]
     by_cases k1:t<=a i+w
     · exact Or.inl k1
     · exact Or.inr (by linarith[ht.1,ht.2])
    exact q (e.symm (t,y)) (c t ht) k6
   refine setIntegral_eq_zero_of_forall_eq_zero fun t ht=>?_
   have k2:φ =ᶠ[nhds t] fun _ => (0:Z):=eventuallyEq_iff_exists_mem.2 ⟨Ioo (a i) (b i),isOpen_Ioo.mem_nhds ht,g3⟩
   have g7:deriv φ t=0:=by rw[k2.deriv_eq,deriv_const]
   rw[← (l t ht).deriv,g7]
 · push Not at h9;let α:Z:=a i+w/2;let β:Z:=b i - w/2
   have n:α < β:=by dsimp[α,β];linarith
   have d:Icc α β⊆Ioo (a i) (b i):=fun t ht=>by dsimp[α,β] at ht;exact⟨by linarith[ht.1],by linarith[ht.2]⟩
   have h4:∀ t∈Ioo (a i) (b i),t ∉ Icc α β->ZE i h (e.symm (t,y))=0:=by
    intro t ht k4
    have h5:Ioo (a i) (a i+w)∪Ioo (b i - w) (b i)∈nhds t:=by
     simp only[mem_Icc,not_and_or,not_le] at k4
     rcases k4 with k1 | hgt
     · exact mem_of_superset (isOpen_Ioo.mem_nhds ⟨ht.1,by dsimp[α] at k1;linarith⟩) subset_union_left
     · exact mem_of_superset (isOpen_Ioo.mem_nhds ⟨by dsimp[β] at hgt;linarith,ht.2⟩) subset_union_right
    have k2:φ =ᶠ[nhds t] fun _ => (0:Z):=by
     filter_upwards[h5] with s hs
     rcases hs with hs1 | hs2
     · exact q (e.symm (s,y)) (c s ⟨hs1.1,by linarith[hs1.2]⟩) (Or.inl (by rw[Yj];linarith[hs1.2]))
     · exact q (e.symm (s,y)) (c s ⟨by linarith[hs2.1],hs2.2⟩) (Or.inr (by rw[Yj];linarith[hs2.1]))
    rw[← (l t ht).deriv,k2.deriv_eq,deriv_const]
   have h1:∫ t in Ioo (a i) (b i),ZE i h (e.symm (t,y)) =
    ∫ t in Icc α β,ZE i h (e.symm (t,y)) :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet d (Eventually.of_forall fun t ht=>h4 t ht.1 ht.2)
   rw[h1,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le n.le]
   have z:CO (fun t=>ZE i h (e.symm (t,y))) (Icc α β):=by
    have g8:CO (ZE i h) (Zk a b):=by let ev:(ES (Fin (m+1)) →L[Z] Z) →L[Z] Z:=C1 (Zj i);exact ev.continuous.comp_continuousOn ((h0.fderiv_of_isOpen (Zr a b) (le_of_eq (zero_add 1))).continuousOn)
    have h3:Continuous (fun t:Z=>e.symm (t,y)):=by
     have u:(fun s:Z=>e.symm (s,y))=fun s:Z=>e.symm (0,y)+s•Zj i:=by
      ext s j
      by_cases hj:j=i
      · subst hj;simp[e,Zj,PiLp.add_apply,PiLp.smul_apply]
      · rcases Fin.exists_succAbove_eq hj with⟨k,rfl⟩;simp[e,Zj,PiLp.add_apply,PiLp.smul_apply,Fin.succAbove_ne i k]
     rw[u];exact continuous_const.add (continuous_id.smul continuous_const)
    exact g8.comp h3.continuousOn (fun t ht=>c t (d ht))
   have g4:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht=>l t (d (by rwa[uIcc_of_le n.le] at ht))) (z.intervalIntegrable_of_Icc n.le)
   rw[g4]
   have k7:φ α=0:=q (e.symm (α,y)) (c α (d (left_mem_Icc.2 n.le))) (Or.inl (by rw[Yj];dsimp[α];linarith))
   have k8:φ β=0:=q (e.symm (β,y)) (c β (d (right_mem_Icc.2 n.le))) (Or.inr (by rw[Yj];dsimp[β];linarith))
   rw[k7,k8,sub_self]
lemma Yn {m:ℕ} {a b:Fin (m+1)->Z} (p:∀ j,a j < b j)
 {f g:ES (Fin (m+1))->Z}
 (q:CD 1 f (Zk a b)) (s:CD 1 g (Zk a b))
 {n:Z} (u:0 < n) (i:Fin (m+1))
 (l:∀ x∈Zk a b,(x i<=a i+n\/b i - n<=x i)->f x*g x=0)
 (e:IntegrableOn (fun x=>ZE i f x*g x) (Zk a b) volume)
 (k:IntegrableOn (fun x=>f x*ZE i g x) (Zk a b) volume) :
 ∫ x in Zk a b,ZE i f x*g x=-∫ x in Zk a b,f x*ZE i g x:=by
 have c:∀ x∈Zk a b,
  ZE i (fun y=>f y*g y) x=ZE i f x*g x+f x*ZE i g x:=fun x hx =>
  ZK ((q.differentiableOn (by simp)).differentiableAt ((Zr a b).mem_nhds hx)) ((s.differentiableOn (by simp)).differentiableAt ((Zr a b).mem_nhds hx)) i
 have d:IntegrableOn (ZE i (fun y=>f y*g y)) (Zk a b) volume:=(e.add k).congr_fun (fun x hx=>(c x hx).symm) (Zu a b)
 have h0:=Ym p (q.mul s) u i l d;rw[setIntegral_congr_fun (Zu a b) c,integral_add e k] at h0;linarith
def Yo (δ t:Z):Z :=
 if |t| <= δ then 0
 else if |t| < 2*δ then (if 0<=t then 1 else -1)*((|t| - δ)^2/(2*δ))
 else (if 0<=t then 1 else -1)*(|t| - 3*δ/2)
def Yp (δ t:Z):Z :=
 if |t| <= δ then 0
 else if |t| < 2*δ then (|t| - δ)/δ
 else 1
lemma Yq {δ t:Z} (a : |t| <= δ):Yo δ t=0:=by simp[Yo,a]
lemma Yr {b:Z} (a:0 < b) (t:Z) :
 0<=Yp b t/\Yp b t<=1:=by
 dsimp[Yp]
 split_ifs with c d
 · exact⟨le_rfl,zero_le_one⟩
 · exact⟨div_nonneg (by linarith) a.le,(div_le_one a).2 (by linarith)⟩
 · exact⟨zero_le_one,le_rfl⟩
lemma Ys {a:Z} (d:0 < a) (t:Z) :
 Yo a t^2<=t^2*Yp a t:=by
 unfold Yo Yp
 split_ifs with l m
 · simp
 · have e:a <= |t| := le_of_not_ge l
   have b:0 <= |t| - a:=by linarith
   have c : |t| - a<=a:=by linarith
   have f : |t| ^ 2=t^2:=sq_abs t
   rw[← f,mul_pow,one_pow,one_mul]
   have j:((|t| - a)^2/(2*a))^2=((|t| - a)^3/(4*a))*((|t| - a)/a):=by field_simp[d.ne'];ring
   rw[j];refine mul_le_mul_of_nonneg_right ?_ (div_nonneg b d.le)
   have i:(|t| - a)^3<=a^3:=pow_le_pow_left₀ b c 3
   calc (|t| - a)^3/(4*a)
    _ ≤ a^3/(4*a):=div_le_div_of_nonneg_right i (by positivity)
    _ = a^2/4:=by field_simp[d.ne']
    _ ≤ a^2:=by nlinarith
    _ ≤ |t| ^ 2:=pow_le_pow_left₀ d.le e 2
 · have e:a <= |t| := le_of_not_ge l
   have b:0 <= |t| - a:=by linarith
   have c : |t| - a<=a:=by linarith
   have f : |t| ^ 2=t^2:=sq_abs t
   rw[← f,mul_pow,neg_one_sq,one_mul]
   have j:((|t| - a)^2/(2*a))^2=((|t| - a)^3/(4*a))*((|t| - a)/a):=by field_simp[d.ne'];ring
   rw[j];refine mul_le_mul_of_nonneg_right ?_ (div_nonneg b d.le)
   have i:(|t| - a)^3<=a^3:=pow_le_pow_left₀ b c 3
   calc (|t| - a)^3/(4*a)
    _ ≤ a^3/(4*a):=div_le_div_of_nonneg_right i (by positivity)
    _ = a^2/4:=by field_simp[d.ne']
    _ ≤ a^2:=by nlinarith
    _ ≤ |t| ^ 2:=pow_le_pow_left₀ d.le e 2
 · rw[mul_pow,one_pow,one_mul,mul_one,← sq_abs t]
   have k:2*a <= |t| := le_of_not_gt m
   exact pow_le_pow_left₀ (by linarith) (by linarith) 2
 · rw[mul_pow,neg_one_sq,one_mul,mul_one,← sq_abs t]
   have k:2*a <= |t| := le_of_not_gt m
   exact pow_le_pow_left₀ (by linarith) (by linarith) 2
lemma Yt {a:Z} (f:0 < a) (t:Z) :
 HasDerivAt (Yo a) (Yp a t) t:=by
 have j:∀ s:Z,a<=s->s<=2*a->Yo a s=(s - a)^2/(2*a):=by
  intro s k4 k5
  have n:0<=s:=by linarith
  have b : |s| = s:=abs_of_nonneg n
  unfold Yo;rw[b]
  by_cases h1:s<=a
  · have y:s=a:=le_antisymm h1 k4;rw[if_pos h1,y];simp
  · rw[if_neg h1]
    by_cases h2:s < 2*a
    · rw[if_pos h2,if_pos n,one_mul]
    · have y:s=2*a:=le_antisymm k5 (le_of_not_gt h2);rw[if_neg h2,if_pos n,one_mul,y];field_simp[f.ne'];ring
 have k:∀ s:Z,-2*a<=s->s<=-a->Yo a s=-((s+a)^2/(2*a)):=by
  intro s k4 k5
  have n:¬ 0<=s:=by linarith
  have b : |s| = -s:=abs_of_neg (by linarith)
  unfold Yo;rw[b]
  by_cases h1:-s<=a
  · have y:s=-a:=le_antisymm k5 (by linarith);rw[if_pos h1,y];simp
  · rw[if_neg h1]
    by_cases h2:-s < 2*a
    · rw[if_pos h2,if_neg n];ring
    · have y:s=-2*a:=le_antisymm (by linarith) k4
      rw[if_neg h2,if_neg n,y];field_simp[f.ne'];ring
 have l:∀ s:Z,2*a<=s->Yo a s=s - 3*a/2:=by
  intro s w
  have n:0<=s:=by linarith
  have b : |s| = s:=abs_of_nonneg n
  unfold Yo;rw[b,if_neg (by linarith),if_neg (by linarith),if_pos n,one_mul]
 have m:∀ s:Z,s<=-2*a->Yo a s=s+3*a/2:=by
  intro s w
  have n:¬ 0<=s:=by linarith
  have b : |s| = -s:=abs_of_neg (by linarith)
  unfold Yo;rw[b,if_neg (by linarith),if_neg (by linarith),if_neg n];ring
 have i:Tendsto (fun u:Z => |u| / (2*a)) (nhdsWithin (0:Z) {0}ᶜ) (nhds 0):=by
  have h0:Tendsto (fun u:Z => |u| / (2*a)) (nhds (0:Z)) (nhds (|(0:Z)| / (2*a))):=(continuous_abs.div_const (2*a)).continuousAt.tendsto
  simpa using h0.mono_left nhdsWithin_le_nhds
 by_cases h1 : |t| < a
 · have c:Yp a t=0:=by simp[Yp,h1.le]
   rw[c]
   have q:Yo a =ᶠ[nhds t] fun _ => (0:Z):=by
    filter_upwards[Ioo_mem_nhds (abs_lt.1 h1).1 (abs_lt.1 h1).2] with s w
    exact Yq (abs_lt.2 w).le
   exact(hasDerivAt_const t (0:Z)).congr_of_eventuallyEq q
 · by_cases h2:t=a
   · rw[h2]
     have c:Yp a a=0:=by simp[Yp,abs_of_pos f]
     rw[c,hasDerivAt_iff_tendsto_slope_zero]
     have d:∀ᶠ u in nhdsWithin (0:Z) {0}ᶜ,
      ‖u⁻¹•(Yo a (a+u) - Yo a a)‖ <= |u| / (2*a):=by
      filter_upwards[nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith:-a < 0) f)] with u z
      have h0:Yo a a=0:=Yq (by rw[abs_of_pos f])
      rw[h0,sub_zero,smul_eq_mul,norm_eq_abs,abs_mul,abs_inv]
      rcases le_or_gt u 0 with hu0 | hu0
      · have e:Yo a (a+u)=0 :=
         Yq (by rw[abs_of_nonneg (by linarith[z.1])];linarith)
        rw[e,abs_zero,mul_zero];positivity
      · have e:Yo a (a+u)=u^2/(2*a):=by simpa using j (a+u) (by linarith) (by linarith[z.2])
        rw[e,abs_of_pos (div_pos (sq_pos_of_pos hu0) (by positivity)),abs_of_pos hu0]
        have:u⁻¹*(u^2/(2*a))=u/(2*a):=by field_simp[hu0.ne',f.ne']
        rw[this]
     exact squeeze_zero_norm' d i
   · by_cases h3:t=-a
     · rw[h3]
       have c:Yp a (-a)=0:=by simp[Yp,abs_neg,abs_of_pos f]
       rw[c,hasDerivAt_iff_tendsto_slope_zero]
       have d:∀ᶠ u in nhdsWithin (0:Z) {0}ᶜ,
        ‖u⁻¹•(Yo a (-a+u) - Yo a (-a))‖ <= |u| / (2*a):=by
        filter_upwards[nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith:-a < 0) f)] with u z
        have h0:Yo a (-a)=0:=Yq (by rw[abs_neg,abs_of_pos f])
        rw[h0,sub_zero,smul_eq_mul,norm_eq_abs,abs_mul,abs_inv]
        rcases le_or_gt 0 u with hu0 | hu0
        · have e:Yo a (-a+u)=0 :=
           Yq (by rw[abs_le];constructor <;> linarith[z.2])
          rw[e,abs_zero,mul_zero];positivity
        · have e:Yo a (-a+u)=-(u^2/(2*a)):=by simpa using k (-a+u) (by linarith[z.1]) (by linarith)
          rw[e,abs_neg,abs_of_pos (div_pos (sq_pos_of_neg hu0) (by positivity)),abs_of_neg hu0]
          have k6:-u≠0:=by linarith
          have:(-u)⁻¹*(u^2/(2*a))=(-u)/(2*a):=by field_simp[k6,f.ne']
          rw[this]
       exact squeeze_zero_norm' d i
     · by_cases h4:a < t/\t < 2*a
       · have c:Yp a t=(t - a)/a:=by
          have b : |t| = t:=abs_of_pos (by linarith[h4.1])
          simp[Yp,b,not_le.2 h4.1,h4.2]
         rw[c]
         have q:Yo a =ᶠ[nhds t] fun s=>(s - a)^2/(2*a):=by
          filter_upwards[Ioo_mem_nhds h4.1 h4.2] with s w
          exact j s w.1.le w.2.le
         have hd:HasDerivAt (fun s:Z=>(s - a)^2/(2*a)) ((t - a)/a) t:=by
          have h1:=(((hasDerivAt_id t).sub_const a).mul ((hasDerivAt_id t).sub_const a)).div_const (2*a)
          have k0:(fun x:Z=>((fun x=>id x - a)*fun x=>id x - a) x/(2*a))=fun s=>(s - a)^2/(2*a):=by ext s;simp[sq]
          have k1:(1*(id t - a)+(id t - a)*1)/(2*a)=(t - a)/a:=by simp only[id_eq];field_simp[f.ne'];ring
          rw[k0,k1] at h1;exact h1
         exact hd.congr_of_eventuallyEq q
       · by_cases h5:-2*a < t/\t < -a
         · have c:Yp a t=(-t - a)/a:=by
            have b : |t| = -t:=abs_of_neg (by linarith[h5.2])
            simp[Yp,b,show ¬ -t<=a by linarith[h5.2],show -t < 2*a by linarith[h5.1]]
           rw[c]
           have q:Yo a =ᶠ[nhds t] fun s=>-((s+a)^2/(2*a)):=by
            filter_upwards[Ioo_mem_nhds h5.1 h5.2] with s w
            exact k s w.1.le w.2.le
           have hd:HasDerivAt (fun s:Z=>-((s+a)^2/(2*a))) ((-t - a)/a) t:=by
            have h1:=((((hasDerivAt_id t).add_const a).mul ((hasDerivAt_id t).add_const a)).div_const (2*a)).neg
            have k0:(-fun x:Z=>((fun x=>id x+a)*fun x=>id x+a) x/(2*a))=fun s=>-((s+a)^2/(2*a)):=by ext s;simp[sq]
            have k1:-((1*(id t+a)+(id t+a)*1)/(2*a))=(-t - a)/a:=by simp only[id_eq];field_simp[f.ne'];ring
            rw[k0,k1] at h1;exact h1
           exact hd.congr_of_eventuallyEq q
         · by_cases h6:t=2*a
           · rw[h6]
             have c:Yp a (2*a)=1:=by
              have b : |2*a| = 2*a:=abs_of_pos (by linarith)
              simp[Yp,b,show ¬ 2*a<=a by linarith]
             rw[c,hasDerivAt_iff_tendsto_slope_zero]
             have d:∀ᶠ u in nhdsWithin (0:Z) {0}ᶜ,
              ‖u⁻¹•(Yo a (2*a+u) - Yo a (2*a)) - 1‖ <= |u| / (2*a):=by
              filter_upwards[self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith:-a < 0) f)] with u hu_ne z
              have p:u≠0:=hu_ne
              have h0:Yo a (2*a)=a/2:=by rw[l (2*a) le_rfl];ring
              rw[h0,smul_eq_mul,norm_eq_abs]
              rcases le_or_gt 0 u with hu0 | hu0
              · have e:Yo a (2*a+u)=a/2+u:=by rw[l (2*a+u) (by linarith)];ring
                rw[e]
                have:u⁻¹*(a/2+u - a/2) - 1=0:=by field_simp[p];ring
                rw[this,abs_zero];positivity
              · have e:Yo a (2*a+u)=(a+u)^2/(2*a):=by
                 have k2:2*a+u - a=a+u:=by ring
                 rw[← k2]
                 exact j (2*a+u) (by linarith[z.1]) (by linarith)
                rw[e]
                have k3:u⁻¹*((a+u)^2/(2*a) - a/2) - 1=u/(2*a):=by field_simp[p,f.ne'];ring
                rw[k3,abs_div,abs_of_pos (by positivity:0 < 2*a)]
             exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' d i)
           · by_cases h7:t=-2*a
             · rw[h7]
               have c:Yp a (-2*a)=1:=by
                have b : |-2*a| = 2*a:=by rw[abs_mul,abs_neg,abs_of_pos (by norm_num:(0:Z) < 2),abs_of_pos f]
                unfold Yp
                rw[b,if_neg (by linarith),if_neg (by linarith)]
               rw[c,hasDerivAt_iff_tendsto_slope_zero]
               have d:∀ᶠ u in nhdsWithin (0:Z) {0}ᶜ,
                ‖u⁻¹•(Yo a (-2*a+u) - Yo a (-2*a)) - 1‖ <= |u| / (2*a):=by
                filter_upwards[self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith:-a < 0) f)] with u hu_ne z
                have p:u≠0:=hu_ne
                have h0:Yo a (-2*a)=-(a/2):=by rw[m (-2*a) le_rfl];ring
                rw[h0,smul_eq_mul,norm_eq_abs]
                rcases le_or_gt u 0 with hu0 | hu0
                · have e:Yo a (-2*a+u)=-(a/2)+u:=by rw[m (-2*a+u) (by linarith)];ring
                  rw[e]
                  have:u⁻¹*(-(a/2)+u - -(a/2)) - 1=0:=by field_simp[p];ring
                  rw[this,abs_zero];positivity
                · have e:Yo a (-2*a+u)=-((-a+u)^2/(2*a)):=by
                   have k2:-2*a+u+a=-a+u:=by ring
                   rw[← k2]
                   exact k (-2*a+u) (by linarith) (by linarith[z.2])
                  rw[e]
                  have k3:u⁻¹*(-((-a+u)^2/(2*a)) - -(a/2)) - 1=-u/(2*a):=by field_simp[p,f.ne'];ring
                  rw[k3,neg_div,abs_neg,abs_div,abs_of_pos (by positivity:0 < 2*a)]
               exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' d i)
             · by_cases h8:2*a < t
               · have c:Yp a t=1:=by
                  have b : |t| = t:=abs_of_pos (by linarith)
                  simp[Yp,b,show ¬ t<=a by linarith,show ¬ t < 2*a by linarith]
                 rw[c]
                 have q:Yo a =ᶠ[nhds t] fun s=>s - 3*a/2:=by
                  filter_upwards[Ioi_mem_nhds h8] with s w
                  exact l s w.le
                 exact((hasDerivAt_id t).sub_const (3*a/2)).congr_of_eventuallyEq q
               · have h9:t < -2*a:=by
                  have v:a <= |t| := le_of_not_gt h1
                  rcases le_or_gt 0 t with ht0 | ht0
                  · rw[abs_of_nonneg ht0] at v;have:a < t:=lt_of_le_of_ne v (Ne.symm h2)
                    have:2*a<=t:=by
                     by_contra hlt;exact h4 ⟨this,not_le.1 hlt⟩
                    exact absurd (lt_of_le_of_ne this (Ne.symm h6)) h8
                  · rw[abs_of_neg ht0] at v
                    have:t < -a:=by
                     have k7:t<=-a:=by linarith
                     exact lt_of_le_of_ne k7 h3
                    have:t<=-2*a:=by
                     by_contra hgt;exact h5 ⟨not_le.1 hgt,this⟩
                    exact lt_of_le_of_ne this h7
                 have c:Yp a t=1:=by
                  have b : |t| = -t:=abs_of_neg (by linarith)
                  simp[Yp,b,show ¬ -t<=a by linarith,show ¬ -t < 2*a by linarith]
                 rw[c]
                 have q:Yo a =ᶠ[nhds t] fun s=>s+3*a/2:=by
                  filter_upwards[Iio_mem_nhds h9] with s w
                  exact m s w.le
                 exact((hasDerivAt_id t).add_const (3*a/2)).congr_of_eventuallyEq q
lemma Yu {a:Z} (b:0 < a):Continuous (Yp a):=by
 have e:Yp a=fun t:Z=>max 0 (min 1 ((|t| - a)/a)):=by
  ext t;dsimp[Yp]
  split_ifs with f i
  · have d:(|t| - a)/a<=0:=div_nonpos_of_nonpos_of_nonneg (by linarith) b.le
    rw[min_eq_right (d.trans zero_le_one),max_eq_left d]
  · have h0:0<=(|t| - a)/a:=div_nonneg (by linarith) b.le
    have c:(|t| - a)/a<=1:=(div_le_one b).2 (by linarith)
    rw[min_eq_right c,max_eq_right h0]
  · have c:1<=(|t| - a)/a:=(one_le_div b).2 (by linarith)
    rw[min_eq_left c,max_eq_right zero_le_one]
 rw[e];exact continuous_const.max (continuous_const.min ((continuous_abs.sub continuous_const).div_const a))
lemma Yv {b:Z} (a:0 < b):ContDiff Z 1 (Yo b):=by
 rw[contDiff_one_iff_deriv];refine⟨fun t=>(Yt a t).differentiableAt,?_⟩
 have c:deriv (Yo b)=Yp b:=funext fun t=>(Yt a t).deriv
 rw[c];exact Yu a
lemma Yw {t:Z} (c:t≠0) :
 Tendsto (fun δ:Z=>Yp δ t) (nhdsWithin 0 (Ioi 0)) (nhds 1):=by
 have b:0 < |t| / 3:=by positivity
 refine tendsto_const_nhds.congr' ?_
 filter_upwards[Ioo_mem_nhdsGT b] with δ a
 have h1:¬ |t| <= δ:=by linarith[a.2]
 have h2:¬ |t| < 2*δ:=by linarith[a.2]
 simp[Yp,h1,h2]
lemma Yx (g:Z->Z) (u:Z):deriv g u=fderiv Z g u 1:=by
 by_cases hd:DA g u
 · have h:=hd.hasDerivAt.hasFDerivAt.fderiv;rw[h];simp
 · rw[deriv_zero_of_not_differentiableAt hd,fderiv_zero_of_not_differentiableAt hd];simp
lemma Yy {a b:Z} (h9:a < b) {g:Z->Z} (hg:CD 1 g (Ioo a b)) (l:IntegrableOn g (Ioo a b) volume)
 (w:IntegrableOn (deriv g) (Ioo a b) volume)
 {t:Z} (ht:t∈Ioo a b) :
 |g t| <= ((1/(b - a))*∫ s in Ioo a b,|g s|)+∫ s in Ioo a b,|deriv g s| := by
 have v:∀ s∈Ioo a b,|g t| <= |g s| + ∫ u in Ioo a b,|deriv g u| := by
  intro s hs
  have d:uIcc s t⊆Ioo a b:=by
   intro u p;rw[mem_uIcc] at p
   rcases p with⟨x,z⟩ | ⟨x,z⟩
   · exact⟨lt_of_lt_of_le hs.1 x,lt_of_le_of_lt z ht.2⟩
   · exact⟨lt_of_lt_of_le ht.1 x,lt_of_le_of_lt z hs.2⟩
  have h7:∀ u∈uIcc s t,DA g u:=fun u p=>(hg.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds (d p))
  have k:CO (deriv g) (uIcc s t):=by
   have h8:CO (fderiv Z g) (Ioo a b):=(hg.fderiv_of_isOpen isOpen_Ioo (le_of_eq (zero_add 1))).continuousOn;have h0:deriv g=fun u=>fderiv Z g u 1:=funext (Yx g)
   rw[h0];exact((C1 (1:Z)).continuous.comp_continuousOn h8).mono d
  have h5:=intervalIntegral.integral_deriv_eq_sub h7 k.intervalIntegrable
  have h6 : |g t - g s| <= ∫ u in Ioo a b,|deriv g u| := by
   rw[← h5]
   have x : |∫ u in s..t,deriv g u| <= |(∫ u in s..t,|deriv g u|)| := by
    simpa[norm_eq_abs] using intervalIntegral.norm_integral_le_abs_of_norm_le (f:=deriv g) (g:=fun u => |deriv g u|) (Eventually.of_forall fun u=>by simp[norm_eq_abs]) k.abs.intervalIntegrable
   have z : |(∫ u in s..t,|deriv g u|)| = ∫ u in Ioc (min s t) (max s t),|deriv g u| := by
    rcases le_total s t with hst | hts
    · rw[min_eq_left hst,max_eq_right hst,intervalIntegral.integral_of_le hst,abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ => abs_nonneg _)]
    · rw[min_eq_right hts,max_eq_left hts,intervalIntegral.integral_symm,abs_neg,intervalIntegral.integral_of_le hts,abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ => abs_nonneg _)]
   have m:Ioc (min s t) (max s t)⊆Ioo a b:=fun u p=>⟨lt_of_lt_of_le (lt_min hs.1 ht.1) p.1.le,lt_of_le_of_lt p.2 (max_lt hs.2 ht.2)⟩
   rw[z] at x;exact x.trans (setIntegral_mono_set w.abs (Eventually.of_forall fun _ => abs_nonneg _) m.eventuallyLE)
  calc |g t| = |(g t - g s)+g s| := by ring_nf
   _ ≤ |g t - g s| + |g s| := abs_add_le _ _
   _ ≤ |g s| + ∫ u in Ioo a b,|deriv g u| := by linarith
 have q:0 < b - a:=sub_pos.2 h9;have c:volume (Ioo a b)=ENNReal.ofReal (b - a):=volume_Ioo
 have e:(volume.real (Ioo a b))=b - a:=by rw[Measure.real,c,ENNReal.toReal_ofReal q.le]
 have j:IntegrableOn (fun _ : Z => |g t|) (Ioo a b) volume:=integrableOn_const (by rw[c];exact ENNReal.ofReal_lt_top.ne)
 have n:IntegrableOn (fun s:Z => |g s| + ∫ u in Ioo a b,|deriv g u|)
  (Ioo a b) volume :=
  l.abs.add (integrableOn_const (by rw[c];exact ENNReal.ofReal_lt_top.ne))
 have i:=setIntegral_mono_on j n measurableSet_Ioo v
 rw[setIntegral_const,smul_eq_mul,e,integral_add l.abs (integrableOn_const (by rw[c];exact ENNReal.ofReal_lt_top.ne)),setIntegral_const,smul_eq_mul,e] at i
 have y:=div_le_div_of_nonneg_right i q.le;rw[mul_div_cancel_left₀ _ q.ne',add_div,mul_div_cancel_left₀ _ q.ne',div_eq_mul_inv,mul_comm _ (b - a)⁻¹,← one_div] at y;exact y
lemma Yz:∀ {m:ℕ} {a b:Fin m->Z} {L:Z}
 (_hL:0 < L) (_hab:∀ i,L<=b i - a i)
 {f:ES (Fin m)->Z}
 (_hf:CD ∞ f (Zk a b))
 (_hint:∀ w:List (Fin m),w.length<=m->IntegrableOn (ZF w f) (Zk a b) volume)
 {x:ES (Fin m)} (_hx:x∈Zk a b),
 |f x| <= (max 1 L⁻¹)^m*∑ S:Finset (Fin m),∫ y in Zk a b,|ZF (S.sort (· ≤ ·)) f y| := by
 intro m
 induction m with
 | zero =>
  intro a b L hL _ f _ _ x _
  have kq:volume (Zk a b)=1:=by
   have k8:Zk a b=univ:=by ext y;simp[Zk]
   rw[k8];have g7:=Yf 0
   have kr:(Ye 0) ⁻¹' (univ.pi fun _ : Fin 0=>(univ:Set Z))=univ:=by ext y;simp
   rw[← kr,g7.measure_preimage (MeasurableSet.univ_pi fun _ => MeasurableSet.univ).nullMeasurableSet,volume_pi_pi]
   simp
  have v8:∀ y:ES (Fin 0),y=x:=fun y=>by ext i;exact Fin.elim0 i
  have ks:∫ y in Zk a b,|f y| = |f x| := by
   have k8:Zk a b=univ:=by ext y;simp[Zk]
   rw[k8,Measure.restrict_univ]
   simp_rw [v8]
   rw[integral_const,smul_eq_mul]
   have:volume.real (univ:Set (ES (Fin 0)))=1:=by rw[Measure.real,← k8,kq];simp
   rw[this,one_mul]
  have kt:(∑ S:Finset (Fin 0),∫ y in Zk a b,|ZF (S.sort (· ≤ ·)) f y|) =
   ∫ y in Zk a b,|f y| := by
   have hq:(Finset.univ:Finset (Finset (Fin 0)))={∅}:=by ext S;simp[Finset.eq_empty_of_isEmpty]
   rw[hq,Finset.sum_singleton];simp[ZF]
  rw[pow_zero,one_mul,kt,ks]
 | succ m ih =>
  intro a b L hL hl f hf hm x hx;let e:=Yg (m:=m) 0;have g7:=Yl (m:=m) 0;let a':Fin m->Z:=fun j=>a j.succ
  let b':Fin m->Z:=fun j=>b j.succ
  let x':ES (Fin m):=(e x).2;have km:x 0∈Ioo (a 0) (b 0):=hx 0
  have kn:x'∈Zk a' b':=fun j=>by simpa[x',e,a',b'] using hx j.succ
  have hs:e.symm (x 0,x')=x:=by have:(x 0,x')=e x:=Prod.ext rfl rfl;rw[this,e.symm_apply_apply]
  let g:Z->Z:=fun t=>f (e.symm (t,x'))
  have k9:∀ t∈Ioo (a 0) (b 0),e.symm (t,x')∈Zk a b:=fun t ht j=>by
   refine Fin.cases ?_ ?_ j
   · simpa[e] using ht
   · intro k;have g0:(0:Fin (m+1)).succAbove k=k.succ:=congrFun Fin.succAbove_zero k;rw[← g0,Yk];exact kn k
  have h6:ContDiff Z ∞ (fun t:Z=>e.symm (t,x')):=by
   have q7:(fun t:Z=>e.symm (t,x'))=fun t:Z=>e.symm (0,x')+t•Zj 0:=by
    ext t j;refine Fin.cases ?_ ?_ j
    · simp[e,Zj,PiLp.add_apply,PiLp.smul_apply]
    · intro k;have g0:(0:Fin (m+1)).succAbove k=k.succ:=congrFun Fin.succAbove_zero k;simp only[e,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Zj,PiLp.single_apply,Fin.succ_ne_zero,if_false,mul_zero,add_zero];rw[← g0,Yk,Yk]
   rw[q7];exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have h7:CD 1 g (Ioo (a 0) (b 0)):=(hf.comp h6.contDiffOn k9).of_le (by simp)
  have q8:∀ t∈Ioo (a 0) (b 0),deriv g t=ZE 0 f (e.symm (t,x')):=by
   intro t ht
   have v9:DA f (e.symm (t,x')):=(hf.differentiableOn (by simp)).differentiableAt ((Zr a b).mem_nhds (k9 t ht))
   have hu:HasDerivAt (fun s:Z=>e.symm (s,x')) (Zj 0) t:=by
    have q7:(fun s:Z=>e.symm (s,x'))=fun s:Z=>e.symm (t,x')+(s - t)•Zj 0:=by
     ext s j;refine Fin.cases ?_ ?_ j
     · simp[e,Zj,PiLp.add_apply,PiLp.smul_apply]
     · intro k;have g0:(0:Fin (m+1)).succAbove k=k.succ:=congrFun Fin.succAbove_zero k;simp only[e,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Zj,PiLp.single_apply,Fin.succ_ne_zero,if_false,mul_zero,add_zero];rw[← g0,Yk,Yk]
    rw[q7]
    have ku:HasDerivAt (fun s:Z=>s - t) 1 t:=by simpa using (hasDerivAt_id t).sub_const t
    simpa using (ku.smul_const (Zj 0)).const_add (e.symm (t,x'))
   have kv:HF f (fderiv Z f (e.symm (t,x'))) (e.symm (t,x')):=v9.hasFDerivAt;exact(kv.comp_hasDerivAt t hu).deriv
  let d:Set (Z × ES (Fin m)):=Ioo (a 0) (b 0) ×ˢ Zk a' b'
  have k5:e ⁻¹' d=Zk a b:=by
   ext z;simp only[mem_preimage,d,mem_prod,mem_Ioo,Zk,mem_ofPred_eq,e,Yh,Yi,Fin.succAbove_zero,a',b'];constructor
   · rintro ⟨h0,hr⟩ j;refine Fin.cases h0 hr j
   · intro hz;exact⟨hz 0,fun k=>hz k.succ⟩
  have h8:∀(F:ES (Fin (m+1))->Z),CD ∞ F (Zk a b)->(∀ w:List (Fin m),w.length<=m->IntegrableOn (ZF (w.map Fin.succ) F) (Zk a b) volume)->∀(α β:Z),a 0 < α->α < β->β < b 0 →
   ∫ t in Ioo α β,|F (e.symm (t,x'))| <= (max 1 L⁻¹)^m*∑ T:Finset (Fin m),∫ z in Zk a b,|ZF ((T.sort (· ≤ ·)).map Fin.succ) F z| := by
   intro F hF g5 α β ko k4 kp;have l:Ioo α β⊆Ioo (a 0) (b 0):=fun t ht=>⟨ko.trans ht.1,ht.2.trans kp⟩
   have k2:(volume.prod volume).restrict d =
    (volume.restrict (Ioo (a 0) (b 0))).prod (volume.restrict (Zk a' b')):=by
    dsimp[d];rw[Measure.prod_restrict]
   have hv:∀ w:List (Fin m),w.length<=m →
    ∀ᵐ t ∂(volume.restrict (Ioo (a 0) (b 0))),IntegrableOn (fun y'=>ZF (w.map Fin.succ) F (e.symm (t,y'))) (Zk a' b') volume:=by
    intro w hw;have h9:=g5 w hw;rw[← k5] at h9;have u9:(fun p=>ZF (w.map Fin.succ) F (e.symm p)) ∘ (e:ES (Fin (m+1))->_)=ZF (w.map Fin.succ) F:=funext fun z=>congrArg _ (e.symm_apply_apply z)
    have h4:IntegrableOn (fun p:Z × ES (Fin m) =>
     ZF (w.map Fin.succ) F (e.symm p)) d (volume.prod volume) :=
     (g7.integrableOn_comp_preimage e.measurableEmbedding (s:=d) (f:=fun p=>ZF (w.map Fin.succ) F (e.symm p))).1 (by rwa[u9])
    rw[IntegrableOn,k2] at h4;exact h4.prod_right_ae
   have v0:∀ᵐ t ∂(volume.restrict (Ioo (a 0) (b 0))),
    ∀ w:List (Fin m),w.length<=m->IntegrableOn (fun y'=>ZF (w.map Fin.succ) F (e.symm (t,y'))) (Zk a' b') volume:=by
    have ha:∀(k:ℕ),k<=m →
     ∀ᵐ t ∂(volume.restrict (Ioo (a 0) (b 0))),∀ idx:Fin k->Fin m,IntegrableOn (fun y'=>ZF ((List.ofFn idx).map Fin.succ) F (e.symm (t,y'))) (Zk a' b') volume:=by
     intro k hk;rw[ae_all_iff];intro idx
     exact hv (List.ofFn idx) (by simp[hk])
    have hb:∀ᵐ t ∂(volume.restrict (Ioo (a 0) (b 0))),
     ∀ k:Fin (m+1),∀ idx:Fin k.1->Fin m,IntegrableOn (fun y'=>ZF ((List.ofFn idx).map Fin.succ) F (e.symm (t,y'))) (Zk a' b') volume:=by
     rw[ae_all_iff];intro k;exact ha k.1 (Nat.lt_succ_iff.1 k.2)
    filter_upwards[hb] with t ht w hw
    have:=ht ⟨w.length,Nat.lt_succ_of_le hw⟩ (fun r=>w.get r)
    simpa[List.ofFn_get] using this
   let h3:ES (Fin m) →ₗ[Z] ES (Fin (m+1)) :=
    { toFun:=fun z'=>WithLp.toLp 2 (Fin.cons (0:Z) z'.ofLp)
      map_add':=fun u v=>by ext k;refine Fin.cases ?_ (fun j=>?_) k <;> simp[PiLp.add_apply]
      map_smul':=fun c u=>by ext k;refine Fin.cases ?_ (fun j=>?_) k <;> simp[PiLp.smul_apply] }
   let ι:ES (Fin m) →L[Z] ES (Fin (m+1)) :=
    h3.mkContinuous 1 fun z'=>by
     rw[one_mul]
     have gl:‖h3 z'‖^2=‖z'‖^2:=by rw[EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ];simp[h3]
     nlinarith[norm_nonneg (h3 z'),norm_nonneg z']
   have k6:∀ t:Z,∀ z':ES (Fin m),
    e.symm (t,z')=e.symm (t,0)+ι z':=fun t z'=>by
    ext k;refine Fin.cases ?_ (fun j=>?_) k
    · simp[e,ι,h3,PiLp.add_apply]
    · have g0:(0:Fin (m+1)).succAbove j=j.succ:=congrFun Fin.succAbove_zero j;simp only[e,ι,h3,PiLp.add_apply];rw[← g0,Yk,Yk];simp
   have q2:∀ j:Fin m,ι (Zj j)=Zj j.succ:=fun j=>by
    ext k;refine Fin.cases ?_ (fun r=>?_) k
    · simp[ι,h3,Zj]
    · simp[ι,h3,Zj,Pi.single_apply,Fin.succ_inj]
   have k0:∀ t∈Ioo (a 0) (b 0),∀ w:List (Fin m),∀ y'∈Zk a' b',
    ZF w (fun z'=>F (e.symm (t,z'))) y'=ZF (w.map Fin.succ) F (e.symm (t,y')):=by
    intro t ht w
    induction w with
    | nil=>intro y' _;rfl
    | cons j w ihw =>
     intro y' g8;simp only[List.map_cons,ZF];have g1:EqOn (ZF w (fun z'=>F (e.symm (t,z')))) (fun z'=>ZF (w.map Fin.succ) F (e.symm (t,z'))) (Zk a' b'):=ihw
     rw[ZO (Zr a' b') g1 g8 j]
     have hy:e.symm (t,y')∈Zk a b:=by rw[← k5,mem_preimage,e.apply_symm_apply];exact⟨ht,g8⟩
     have v9:DA (ZF (w.map Fin.succ) F) (e.symm (t,y')):=((ZN (Zr a b) hF (w.map Fin.succ)).differentiableOn (by simp)).differentiableAt ((Zr a b).mem_nhds hy)
     have g9:HF (fun z':ES (Fin m)=>e.symm (t,z')) ι y':=by
      have q9:(fun z':ES (Fin m)=>e.symm (t,z'))=fun z'=>e.symm (t,0)+ι z':=funext (k6 t)
      rw[q9];exact ι.hasFDerivAt.const_add (e.symm (t,0))
     have ka:=v9.hasFDerivAt.comp y' g9;change fderiv Z (ZF (w.map Fin.succ) F ∘ fun z'=>e.symm (t,z')) y' (Zj j)=_
     rw[ka.fderiv,ContinuousLinearMap.comp_apply,q2 j];rfl
   have hc:∀ᵐ t ∂(volume.restrict (Ioo α β)),
    |F (e.symm (t,x'))| <= (max 1 L⁻¹)^m*∑ T:Finset (Fin m),∫ y' in Zk a' b',|ZF ((T.sort (· ≤ ·)).map Fin.succ) F (e.symm (t,y'))| := by
    have v1:∀ᵐ t ∂(volume.restrict (Ioo α β)),
     ∀ w:List (Fin m),w.length<=m->IntegrableOn (fun y'=>ZF (w.map Fin.succ) F (e.symm (t,y'))) (Zk a' b') volume :=
     ae_restrict_of_ae_restrict_of_subset l v0
    filter_upwards[v1,ae_restrict_mem measurableSet_Ioo] with t hn ho
    have hd:t∈Ioo (a 0) (b 0):=l ho
    have q0:CD ∞ (fun z'=>F (e.symm (t,z'))) (Zk a' b'):=by
     have g6:ContDiff Z ∞ (fun z':ES (Fin m)=>e.symm (t,z')):=by
      have q9:(fun z':ES (Fin m)=>e.symm (t,z'))=fun z'=>e.symm (t,0)+ι z':=funext (k6 t)
      rw[q9];exact contDiff_const.add ι.contDiff
     exact hF.comp g6.contDiffOn (fun z' hz'=>by rw[← k5,mem_preimage,e.apply_symm_apply];exact⟨hd,hz'⟩)
    have v2:∀ w:List (Fin m),w.length<=m →
     IntegrableOn (ZF w (fun z'=>F (e.symm (t,z')))) (Zk a' b') volume:=by
     intro w hw;exact(hn w hw).congr_fun (fun y' g8=>(k0 t hd w y' g8).symm) (Zu a' b')
    have gb:=ih hL (fun j=>hl j.succ) q0 v2 kn
    refine gb.trans_eq ?_
    congr 1;refine Finset.sum_congr rfl fun T _ => ?_
    exact setIntegral_congr_fun (Zu a' b') fun y' g8=>by rw[k0 t hd (T.sort (· ≤ ·)) y' g8]
   have u0:IntegrableOn (fun t:Z => |F (e.symm (t,x'))|) (Ioo α β) volume:=by
    have kb:CO (fun t:Z => |F (e.symm (t,x'))|) (Icc α β):=by
     have q:Icc α β⊆Ioo (a 0) (b 0):=fun t ht=>⟨ko.trans_le ht.1,ht.2.trans_lt kp⟩
     exact(hF.continuousOn.comp h6.continuous.continuousOn (fun t ht=>k9 t (q ht))).abs
    exact(kb.integrableOn_Icc).mono_set Ioo_subset_Icc_self
   have k1:∀ T:Finset (Fin m),
    IntegrableOn (fun t:Z=>∫ y' in Zk a' b',
     |ZF ((T.sort (· ≤ ·)).map Fin.succ) F (e.symm (t,y'))|)
     (Ioo (a 0) (b 0)) volume:=by
    intro T
    have u1:(T.sort (· ≤ ·)).length<=m:=by rw[Finset.length_sort];exact(Finset.card_le_univ T).trans_eq (Fintype.card_fin m)
    have h9:=(g5 (T.sort (· ≤ ·)) u1).abs;rw[← k5] at h9
    have k3:(fun p => |ZF ((T.sort (· ≤ ·)).map Fin.succ) F (e.symm p)|) ∘ (e:ES (Fin (m+1))->_) =
     fun z => |ZF ((T.sort (· ≤ ·)).map Fin.succ) F z| :=
     funext fun z=>congrArg (fun u => |ZF ((T.sort (· ≤ ·)).map Fin.succ) F u|) (e.symm_apply_apply z)
    have h4:IntegrableOn (fun p:Z × ES (Fin m) =>
     |ZF ((T.sort (· ≤ ·)).map Fin.succ) F (e.symm p)|) d (volume.prod volume) :=
     (g7.integrableOn_comp_preimage e.measurableEmbedding (s:=d) (f:=fun p => |ZF ((T.sort (· ≤ ·)).map Fin.succ) F (e.symm p)|)).1 (by rwa[k3])
    rw[IntegrableOn,k2] at h4;exact h4.integral_prod_left
   have u2:IntegrableOn (fun t:Z=>(max 1 L⁻¹)^m*∑ T:Finset (Fin m),∫ y' in Zk a' b',|ZF ((T.sort (· ≤ ·)).map Fin.succ) F (e.symm (t,y'))|)
    (Ioo α β) volume:=by
    refine((integrable_finsetSum Finset.univ fun T _ => (k1 T).mono_set l).const_mul _)
   have kc:=integral_mono_ae u0 u2 hc;refine kc.trans ?_
   rw[integral_const_mul,integral_finsetSum Finset.univ (fun T _ => (k1 T).mono_set l)]
   refine mul_le_mul_of_nonneg_left ?_ (by positivity)
   refine Finset.sum_le_sum fun T _ => ?_
   have h1:∫ t in Ioo α β,∫ y' in Zk a' b',
    |ZF ((T.sort (· ≤ ·)).map Fin.succ) F (e.symm (t,y'))| ≤
    ∫ t in Ioo (a 0) (b 0),∫ y' in Zk a' b',
     |ZF ((T.sort (· ≤ ·)).map Fin.succ) F (e.symm (t,y'))| :=
    setIntegral_mono_set (k1 T) (Eventually.of_forall fun t=>setIntegral_nonneg (Zu a' b') fun _ _ => abs_nonneg _) l.eventuallyLE
   refine h1.trans_eq ?_
   have u1:(T.sort (· ≤ ·)).length<=m:=by rw[Finset.length_sort];exact(Finset.card_le_univ T).trans_eq (Fintype.card_fin m)
   have h9:=(g5 (T.sort (· ≤ ·)) u1).abs;rw[← k5] at h9
   have k3:(fun p => |ZF ((T.sort (· ≤ ·)).map Fin.succ) F (e.symm p)|) ∘ (e:ES (Fin (m+1))->_) =
    fun z => |ZF ((T.sort (· ≤ ·)).map Fin.succ) F z| :=
    funext fun z=>congrArg (fun u => |ZF ((T.sort (· ≤ ·)).map Fin.succ) F u|) (e.symm_apply_apply z)
   have h4:IntegrableOn (fun p:Z × ES (Fin m) =>
    |ZF ((T.sort (· ≤ ·)).map Fin.succ) F (e.symm p)|) d (volume.prod volume) :=
    (g7.integrableOn_comp_preimage e.measurableEmbedding (s:=d) (f:=fun p => |ZF ((T.sort (· ≤ ·)).map Fin.succ) F (e.symm p)|)).1 (by rwa[k3])
   have u3:∫ t in Ioo (a 0) (b 0),∫ y' in Zk a' b',
    |ZF ((T.sort (· ≤ ·)).map Fin.succ) F (e.symm (t,y'))| =
    ∫ p in d,|ZF ((T.sort (· ≤ ·)).map Fin.succ) F (e.symm p)| ∂(volume.prod volume):=by
    rw[k2]
    exact(integral_prod _ (by rwa[← k2])).symm
   rw[u3]
   have h2:=g7.setIntegral_preimage_emb e.measurableEmbedding (fun p => |ZF ((T.sort (· ≤ ·)).map Fin.succ) F (e.symm p)|) d
   rw[k5] at h2;rw[← h2];exact setIntegral_congr_fun (Zu a b) fun z _ => congrFun k3 z
  let h5:Z:=min (x 0 - a 0) (b 0 - x 0);have he:0 < h5:=lt_min (sub_pos.2 km.1) (sub_pos.2 km.2);let succEmb:Fin m ↪ Fin (m+1):=⟨Fin.succ,Fin.succ_injective m⟩
  have k7:∀ T:Finset (Fin m),
   (T.map succEmb).sort (· ≤ ·)=(T.sort (· ≤ ·)).map Fin.succ:=fun T =>
   (Finset.map_sort succEmb T (· ≤ ·) (· ≤ ·) (fun _ _ _ _ => Fin.succ_le_succ_iff.symm)).symm
  have q3:∀ T:Finset (Fin m),
   (insert (0:Fin (m+1)) (T.map succEmb)).sort (· ≤ ·)=0 :: (T.sort (· ≤ ·)).map Fin.succ:=fun T=>by
   have hg:(0:Fin (m+1)) ∉ T.map succEmb:=by simp[succEmb]
   rw[← Finset.cons_eq_insert _ _ hg,Finset.sort_cons (· ≤ ·) (fun b _ => Fin.zero_le b) hg,k7 T]
  have q1:(∑ T:Finset (Fin m),∫ z in Zk a b,|ZF ((T.sort (· ≤ ·)).map Fin.succ) f z|)+(∑ T:Finset (Fin m),∫ z in Zk a b,|ZF ((T.sort (· ≤ ·)).map Fin.succ) (ZE 0 f) z|) =
   ∑ S:Finset (Fin (m+1)),∫ z in Zk a b,|ZF (S.sort (· ≤ ·)) f z| := by
   have kd:(Finset.univ:Finset (Finset (Fin (m+1))))=(Finset.univ.image (fun T:Finset (Fin m)=>T.map succEmb)) ∪
    (Finset.univ.image (fun T:Finset (Fin m)=>insert 0 (T.map succEmb))):=by
    ext S;simp only[Finset.mem_univ,Finset.mem_union,Finset.mem_image,true_and,true_iff];let T:Finset (Fin m):=Finset.univ.filter fun j:Fin m=>j.succ∈S
    by_cases h0:(0:Fin (m+1))∈S
    · right;refine⟨T,?_⟩
      ext z;refine Fin.cases ?_ (fun j=>?_) z
      · simp[h0]
      · simp[T,succEmb]
    · left;refine⟨T,?_⟩
      ext z;refine Fin.cases ?_ (fun j=>?_) z
      · simp[h0,succEmb]
      · simp[T,succEmb]
   have ke:Disjoint (Finset.univ.image (fun T:Finset (Fin m)=>T.map succEmb))
    (Finset.univ.image (fun T:Finset (Fin m)=>insert (0:Fin (m+1)) (T.map succEmb))):=by
    rw[Finset.disjoint_left];intro S gi gj;rcases Finset.mem_image.1 gi with⟨T1,_,rfl⟩;rcases Finset.mem_image.1 gj with⟨T2,_,g1⟩;have kw:(0:Fin (m+1))∈T1.map succEmb:=g1 ▸ Finset.mem_insert_self 0 _;simp[succEmb] at kw
   have kf:Function.Injective (fun T:Finset (Fin m)=>T.map succEmb):=by
    intro T1 T2 g1;ext j;have:=congrArg (fun S=>j.succ∈S) g1
    simpa[succEmb] using this
   have kg:Function.Injective (fun T:Finset (Fin m)=>insert (0:Fin (m+1)) (T.map succEmb)):=by
    intro T1 T2 g1;ext j;have:=congrArg (fun S=>j.succ∈S) g1
    simpa[succEmb] using this
   symm;rw[kd,Finset.sum_union ke,Finset.sum_image (fun _ _ _ _ h=>kf h),Finset.sum_image (fun _ _ _ _ h=>kg h)]
   congr 1
   · refine Finset.sum_congr rfl fun T _ => ?_
     rw[k7 T]
   · refine Finset.sum_congr rfl fun T _ => ?_
     rw[q3 T];refine setIntegral_congr_fun (Zu a b) fun z hz=>?_
     simp only[ZF];rw[ZQ (Zr a b) hf ((T.sort (· ≤ ·)).map Fin.succ) 0 hz]
  have u4:∀ n:ℕ,
   |f x| <= max 1 (b 0 - a 0 - 2*(h5/(n+2:Z)))⁻¹*(max 1 L⁻¹)^m*∑ S:Finset (Fin (m+1)),∫ z in Zk a b,|ZF (S.sort (· ≤ ·)) f z| := by
   intro n;let ε:Z:=h5/(n+2:Z)
   have kz:0 < ε:=by positivity
   have gc:ε < h5:=div_lt_self he (by norm_cast;omega)
   let α:Z:=a 0+ε;let β:Z:=b 0 - ε
   have g2:a 0 < α:=by dsimp[α];linarith
   have g3:β < b 0:=by dsimp[β];linarith
   have g4:x 0∈Ioo α β:=⟨by dsimp[α];linarith[min_le_left (x 0 - a 0) (b 0 - x 0)],
    by dsimp[β];linarith[min_le_right (x 0 - a 0) (b 0 - x 0)]⟩
   have k4:α < β:=g4.1.trans g4.2;have q:Icc α β⊆Ioo (a 0) (b 0):=fun t ht=>⟨g2.trans_le ht.1,ht.2.trans_lt g3⟩
   have l:Ioo α β⊆Ioo (a 0) (b 0):=fun t ht=>q (Ioo_subset_Icc_self ht)
   have hh:IntegrableOn g (Ioo α β) volume:=((h7.continuousOn.mono q).integrableOn_Icc).mono_set Ioo_subset_Icc_self
   have v3:IntegrableOn (deriv g) (Ioo α β) volume:=by
    have gd:CO (fderiv Z g) (Ioo (a 0) (b 0)):=(h7.fderiv_of_isOpen isOpen_Ioo (le_of_eq (zero_add 1))).continuousOn;have kh:deriv g=fun u=>fderiv Z g u 1:=funext (Yx g)
    have hi:CO (deriv g) (Icc α β):=by rw[kh];exact((C1 (1:Z)).continuous.comp_continuousOn gd).mono q
    exact(hi.integrableOn_Icc).mono_set Ioo_subset_Icc_self
   have hj:=Yy k4 (h7.mono l) hh v3 g4
   have ki:g (x 0)=f x:=by dsimp[g];rw[hs]
   rw[ki] at hj
   have q4:∫ t in Ioo α β,|deriv g t| =
    ∫ t in Ioo α β,|ZE 0 f (e.symm (t,x'))| :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht=>by rw[q8 t (l ht)]
   rw[q4] at hj
   have ge:=h8 f hf (fun w hw=>hm (w.map Fin.succ) (by simp;omega)) α β g2 k4 g3
   have v4:∀ w:List (Fin m),w.length<=m →
    IntegrableOn (ZF (w.map Fin.succ) (ZE 0 f)) (Zk a b) volume:=by
    intro w hw
    have gf:=hm (0 :: w.map Fin.succ) (by simp;omega)
    exact gf.congr_fun (fun z hz=>(ZQ (Zr a b) hf (w.map Fin.succ) 0 hz).symm) (Zu a b)
   have gg:=h8 (ZE 0 f) (ZM (Zr a b) hf 0) v4 α β g2 k4 g3
   have kj:β - α=b 0 - a 0 - 2*ε:=by dsimp[α,β];ring
   have u5:1/(β - α)<=max 1 (b 0 - a 0 - 2*ε)⁻¹:=by rw[kj,one_div];exact le_max_right _ _
   have kk:(1:Z)<=max 1 (b 0 - a 0 - 2*ε)⁻¹:=le_max_left _ _
   have u6:0<=(max 1 L⁻¹)^m *
    ∑ T:Finset (Fin m),∫ z in Zk a b,|ZF ((T.sort (· ≤ ·)).map Fin.succ) f z| := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => setIntegral_nonneg (Zu a b) fun _ _ => abs_nonneg _)
   have u7:0<=(max 1 L⁻¹)^m *
    ∑ T:Finset (Fin m),∫ z in Zk a b,|ZF ((T.sort (· ≤ ·)).map Fin.succ) (ZE 0 f) z| := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => setIntegral_nonneg (Zu a b) fun _ _ => abs_nonneg _)
   calc |f x|
    _ ≤ ((1/(β - α))*∫ t in Ioo α β,|g t|)+∫ t in Ioo α β,|ZE 0 f (e.symm (t,x'))| := hj
    _ ≤ (1/(β - α))*((max 1 L⁻¹)^m *
     ∑ T:Finset (Fin m),∫ z in Zk a b,|ZF ((T.sort (· ≤ ·)).map Fin.succ) f z|) +
     (max 1 L⁻¹)^m*∑ T:Finset (Fin m),∫ z in Zk a b,|ZF ((T.sort (· ≤ ·)).map Fin.succ) (ZE 0 f) z| :=
     add_le_add (mul_le_mul_of_nonneg_left ge (one_div_nonneg.2 (sub_pos.2 k4).le)) gg
    _ ≤ max 1 (b 0 - a 0 - 2*ε)⁻¹*((max 1 L⁻¹)^m *
     ∑ T:Finset (Fin m),∫ z in Zk a b,|ZF ((T.sort (· ≤ ·)).map Fin.succ) f z|) +
     max 1 (b 0 - a 0 - 2*ε)⁻¹*((max 1 L⁻¹)^m*∑ T:Finset (Fin m),∫ z in Zk a b,|ZF ((T.sort (· ≤ ·)).map Fin.succ) (ZE 0 f) z|) :=
     add_le_add (mul_le_mul_of_nonneg_right u5 u6) (by simpa using mul_le_mul_of_nonneg_right kk u7)
    _ = max 1 (b 0 - a 0 - 2*ε)⁻¹*(max 1 L⁻¹)^m *
     ((∑ T:Finset (Fin m),∫ z in Zk a b,|ZF ((T.sort (· ≤ ·)).map Fin.succ) f z|)+(∑ T:Finset (Fin m),∫ z in Zk a b,|ZF ((T.sort (· ≤ ·)).map Fin.succ) (ZE 0 f) z|)):=by
     ring
    _ = max 1 (b 0 - a 0 - 2*ε)⁻¹*(max 1 L⁻¹)^m *
     ∑ S:Finset (Fin (m+1)),∫ z in Zk a b,|ZF (S.sort (· ≤ ·)) f z| := by
     rw[q1]
  have v5:0 < b 0 - a 0:=lt_of_lt_of_le hL (hl 0)
  have q5:Tendsto (fun n:ℕ=>b 0 - a 0 - 2*(h5/(n+2:Z)))
   atTop (nhds (b 0 - a 0)):=by
   have h0:Tendsto (fun n:ℕ=>h5/(n+2:Z)) atTop (nhds 0):=tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
   simpa using tendsto_const_nhds.sub (h0.const_mul 2)
  have q6:Tendsto (fun n:ℕ=>max 1 (b 0 - a 0 - 2*(h5/(n+2:Z)))⁻¹*(max 1 L⁻¹)^m*∑ S:Finset (Fin (m+1)),∫ z in Zk a b,|ZF (S.sort (· ≤ ·)) f z|)
   atTop (nhds (max 1 (b 0 - a 0)⁻¹*(max 1 L⁻¹)^m*∑ S:Finset (Fin (m+1)),∫ z in Zk a b,|ZF (S.sort (· ≤ ·)) f z|)) :=
   (((tendsto_const_nhds.max (q5.inv₀ v5.ne')).mul_const _).mul_const _)
  have kx:=ge_of_tendsto q6 (Eventually.of_forall u4);refine kx.trans ?_
  have v6:(b 0 - a 0)⁻¹<=L⁻¹:=inv_anti₀ hL (hl 0);have ga:max (1:Z) (b 0 - a 0)⁻¹<=max 1 L⁻¹:=max_le_max le_rfl v6
  have hp:0<=∑ S:Finset (Fin (m+1)),
   ∫ z in Zk a b,|ZF (S.sort (· ≤ ·)) f z| :=
   Finset.sum_nonneg fun _ _ => setIntegral_nonneg (Zu a b) fun _ _ => abs_nonneg _
  calc max 1 (b 0 - a 0)⁻¹*(max 1 L⁻¹)^m*∑ S:Finset (Fin (m+1)),∫ z in Zk a b,|ZF (S.sort (· ≤ ·)) f z|
   _ ≤ max 1 L⁻¹*(max 1 L⁻¹)^m *
    ∑ S:Finset (Fin (m+1)),∫ z in Zk a b,|ZF (S.sort (· ≤ ·)) f z| := by
    gcongr
   _ = (max 1 L⁻¹)^(m+1) *
    ∑ S:Finset (Fin (m+1)),∫ z in Zk a b,|ZF (S.sort (· ≤ ·)) f z| := by
    rw[pow_succ']
lemma YA {m:ℕ} {a b:Fin m->Z} (_hab:∀ i,a i<=b i) :
 volume (Zk a b)=∏ i:Fin m,ENNReal.ofReal (b i - a i):=by
 have e:=Yf m;let c:Set (Fin m->Z):=univ.pi fun i=>Ioo (a i) (b i)
 have d:(Ye m) ⁻¹' c=Zk a b:=by ext x;simp[c,Zk,Ye]
 rw[← d,e.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet,volume_pi_pi]
 refine Finset.prod_congr rfl fun i _ => ?_
 rw[volume_Ioo]
lemma YB {m:ℕ} {a b:Fin m->Z} (c:∀ i,a i<=b i) :
 volume (Zk a b)≠⊤:=by
 rw[YA c];exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
lemma YC {α:Type*} [MeasurableSpace α] {μ:Measure α}
 {s:Set α} (hs:MS s) (e:μ s≠⊤)
 {g:α->Z} (m:AEStronglyMeasurable g (μ.restrict s))
 (f:IntegrableOn (fun y=>(g y)^2) s μ) :
 IntegrableOn g s μ/\∫ y in s,|g y| ∂μ<=sqrt (μ.real s)*sqrt (∫ y in s,(g y)^2 ∂μ):=by
 have d:IntegrableOn (fun _ : α=>(1:Z)) s μ:=integrableOn_const e
 have i:IntegrableOn g s μ:=by
  refine(f.add d).mono' m ?_
  filter_upwards with y
  rw[norm_eq_abs];dsimp only[Pi.add_apply]
  nlinarith[sq_nonneg (|g y| - 1),sq_abs (g y)]
 refine⟨i,?_⟩
 set V:=μ.real s with hV_def;set I:=∫ y in s,(g y)^2 ∂μ with hI_def;have c:0<=V:=ENNReal.toReal_nonneg;have a:0<=I:=setIntegral_nonneg hs fun _ _ => sq_nonneg _
 have l:∀ t:Z,0<=t->2*t*(∫ y in s,|g y| ∂μ)<=I+t^2*V:=by
  intro t u
  have h3:∀ y∈s,2*t * |g y| <= (g y)^2+t^2:=fun y _ => by
   nlinarith[sq_nonneg (|g y| - t),sq_abs (g y)]
  have k:IntegrableOn (fun y=>(g y)^2+t^2) s μ:=f.add (integrableOn_const e)
  have h1:=setIntegral_mono_on (i.abs.const_mul (2*t)) k hs h3;rw[integral_const_mul,integral_add f (integrableOn_const e),setIntegral_const,smul_eq_mul,mul_comm V (t^2)] at h1;exact h1
 by_cases n:V=0
 · have x:μ s=0:=by have h0:(μ s).toReal=0:=n;rw[ENNReal.toReal_eq_zero_iff] at h0;exact h0.resolve_right e
   have v:∫ y in s,|g y| ∂μ=0:=by rw[Measure.restrict_eq_zero.2 x,integral_zero_measure]
   rw[v,n,sqrt_zero,zero_mul]
 · have b:0 < V:=lt_of_le_of_ne c (Ne.symm n)
   by_cases p:I=0
   · have h4:∀ t:Z,0 < t->∫ y in s,|g y| ∂μ<=t*V/2:=fun t u=>by
      have h:=l t u.le;rw[p,zero_add] at h
      have:=div_le_div_of_nonneg_right h (by positivity:(0:Z)<=2*t)
      have hL:2*t*(∫ y in s,|g y| ∂μ)/(2*t)=∫ y in s,|g y| ∂μ:=mul_div_cancel_left₀ _ (by positivity)
      have hR:t^2*V/(2*t)=t*V/2:=by field_simp[u.ne']
      rwa[hL,hR] at this
     have h0:∫ y in s,|g y| ∂μ<=0:=by
      by_contra hpos
      push Not at hpos
      have u:0 < (∫ y in s,|g y| ∂μ)/V:=div_pos hpos b
      have:=h4 _ u
      have z:(∫ y in s,|g y| ∂μ)/V*V/2=(∫ y in s,|g y| ∂μ)/2:=by field_simp[b.ne']
      rw[z] at this;linarith
     rw[p,sqrt_zero,mul_zero];exact h0
   · have q:0 < I:=lt_of_le_of_ne a (Ne.symm p);let t:Z:=sqrt (I/V);have j:0 < t:=sqrt_pos.2 (div_pos q b);have h:=l t j.le
     have w:t^2*V=I:=by dsimp[t];rw[sq_sqrt (div_nonneg a c),div_mul_cancel₀ _ b.ne']
     rw[w] at h
     have h2:∫ y in s,|g y| ∂μ<=I/t:=by
      have:=div_le_div_of_nonneg_right h (by positivity:(0:Z)<=2*t)
      have hL:2*t*(∫ y in s,|g y| ∂μ)/(2*t)=∫ y in s,|g y| ∂μ:=mul_div_cancel_left₀ _ (by positivity)
      have hR:(I+I)/(2*t)=I/t:=by field_simp[j.ne'];ring
      rwa[hL,hR] at this
     refine h2.trans_eq ?_
     dsimp[t]
     rw[sqrt_div a,div_div_eq_mul_div,
      show I*sqrt V/sqrt I=sqrt V*(I/sqrt I) by ring,
      div_sqrt]
lemma YD {m:ℕ} {a b:Fin m->Z} {L C:Z}
 (z:0 < L) (q:∀ i,L<=b i - a i) (hC:0<=C)
 {f:ES (Fin m)->Z}
 (s:CD ∞ f (Zk a b))
 (c:∀ w:List (Fin m),w.length<=m->IntegrableOn (fun y=>(ZF w f y)^2) (Zk a b) volume)
 (p:∀ w:List (Fin m),w.length<=m->∫ y in Zk a b,(ZF w f y)^2<=C^2)
 {x:ES (Fin m)} (hx:x∈Zk a b) :
 |f x| <= (2*max 1 L⁻¹)^m*sqrt (volume.real (Zk a b))*C:=by
 have k:∀ i,a i<=b i:=fun i=>by linarith[q i]
 have l:volume (Zk a b)≠⊤:=YB k
 have e:∀ w:List (Fin m),w.length<=m->IntegrableOn (ZF w f) (Zk a b) volume:=by intro w hw;have d:CO (ZF w f) (Zk a b):=(ZN (Zr a b) s w).continuousOn;exact(YC (Zu a b) l (d.aestronglyMeasurable (Zu a b)) (c w hw)).1
 have u:=Yz z q s e hx;refine u.trans ?_
 have j:∑ S:Finset (Fin m),∫ y in Zk a b,|ZF (S.sort (· ≤ ·)) f y| ≤
  (2:Z)^m*(sqrt (volume.real (Zk a b))*C):=by
  calc ∑ S:Finset (Fin m),∫ y in Zk a b,|ZF (S.sort (· ≤ ·)) f y|
   _ ≤ ∑ _S:Finset (Fin m),sqrt (volume.real (Zk a b))*C:=by
    refine Finset.sum_le_sum fun S _ => ?_
    have n:(S.sort (· ≤ ·)).length<=m:=by rw[Finset.length_sort];exact(Finset.card_le_univ S).trans_eq (Fintype.card_fin m)
    have d:CO (ZF (S.sort (· ≤ ·)) f) (Zk a b):=(ZN (Zr a b) s _).continuousOn;have v:=(YC (Zu a b) l (d.aestronglyMeasurable (Zu a b)) (c _ n)).2;refine v.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
    calc sqrt (∫ y in Zk a b,(ZF (S.sort (· ≤ ·)) f y)^2)
     _ ≤ sqrt (C^2):=sqrt_le_sqrt (p _ n)
     _ = C:=sqrt_sq hC
   _ = (2:Z)^m*(sqrt (volume.real (Zk a b))*C):=by rw[Finset.sum_const,Finset.card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_two]
 calc (max 1 L⁻¹)^m*∑ S:Finset (Fin m),∫ y in Zk a b,|ZF (S.sort (· ≤ ·)) f y|
  _ ≤ (max 1 L⁻¹)^m*((2:Z)^m*(sqrt (volume.real (Zk a b))*C)):=mul_le_mul_of_nonneg_left j (by positivity)
  _ = (2*max 1 L⁻¹)^m*sqrt (volume.real (Zk a b))*C:=by rw[mul_pow];ring
def YE {m:ℕ} (i:Fin m) (h:Z)
 (f:ES (Fin m)->Z) (x:ES (Fin m)):Z :=
 (f (x+h•Zj i) - f x)/h
def YF {m:ℕ}:List (Fin m × Z) →
 (ES (Fin m)->Z)->ES (Fin m)->Z
 | [],f=>f
 | (i,h) :: ws,f=>YE i h (YF ws f)
def YG {m k:ℕ} (ws:Fin k->Fin m × Z) (S:Finset (Fin k)) :
 ES (Fin m) :=
 ∑ r∈S,(ws r).2•Zj (ws r).1
lemma YH {m:ℕ} {ι:Type*} (s:Finset ι) (i:Fin m) (h:Z) (f:ι->ES (Fin m)->Z) (x:ES (Fin m)) :
 YE i h (fun y=>∑ a∈s,f a y) x=∑ a∈s,YE i h (f a) x:=by
 dsimp[YE];rw[← Finset.sum_sub_distrib,Finset.sum_div]
lemma YI {m:ℕ} (i:Fin m) (h:Z) (f g:ES (Fin m)->Z) (x:ES (Fin m)) :
 YE i h (fun y=>f y*g y) x=YE i h f x*g (x+h•Zj i)+f x*YE i h g x:=by
 dsimp[YE];ring
lemma YJ {m:ℕ} (i:Fin m) (h:Z) (v:ES (Fin m)) (f:ES (Fin m)->Z) (x:ES (Fin m)) :
 YE i h (fun y=>f (y+v)) x=YE i h f (x+v):=by
 dsimp[YE]
 have a:x+h•Zj i+v=x+v+h•Zj i:=by abel
 rw[a]
lemma YK {m:ℕ} {f:ES (Fin m)->Z}
 {x:ES (Fin m)} {i j:Fin m} {h:Z}
 (e:DA f (x+h•Zj i)) (k:DA f x) :
 ZE j (YE i h f) x=YE i h (ZE j f) x:=by
 have a:HF (fun y:ES (Fin m)=>y+h•Zj i)
  (ContinuousLinearMap.id Z _) x :=
  (hasFDerivAt_id x).add_const (h•Zj i)
 have d:DA (fun y=>f (y+h•Zj i)) x:=e.comp x a.differentiableAt
 have c:ZE j (fun y=>f (y+h•Zj i)) x=ZE j f (x+h•Zj i):=by
  have hc:=e.hasFDerivAt.comp x a;change fderiv Z (f ∘ fun y=>y+h•Zj i) x (Zj j)=_
  rw[hc.fderiv];rfl
 have l:ZE j (fun y=>(f (y+h•Zj i) - f y)/h) x =
  (ZE j (fun y=>f (y+h•Zj i)) x - ZE j f x)/h:=by
  have n:(fun y=>(f (y+h•Zj i) - f y)/h)=fun y=>h⁻¹*(f (y+h•Zj i) - f y):=by ext y;ring
  have b:DA (fun y=>f (y+h•Zj i) - f y) x:=d.fun_sub k
  rw[n,ZJ h⁻¹ b,ZI d k];ring
 change ZE j (fun y=>(f (y+h•Zj i) - f y)/h) x=_
 rw[l,c];rfl
lemma YL {m:ℕ}:∀ {k:ℕ} (ws:Fin k->Fin m × Z) (a b:ES (Fin m)->Z) (x:ES (Fin m)),
 YF (List.ofFn ws) (fun y=>a y*b y) x=∑ S:Finset (Fin k),YF ((S.sort (· ≤ ·)).map ws) a x*YF ((Sᶜ.sort (· ≤ ·)).map ws) b (x+YG ws S):=by
 intro k
 induction k with
 | zero =>
  intro ws a b x
  have v:(Finset.univ:Finset (Finset (Fin 0)))={∅}:=by ext S;simp[Finset.eq_empty_of_isEmpty]
  rw[v,Finset.sum_singleton];have u:(∅:Finset (Fin 0))ᶜ=∅:=Finset.eq_empty_of_isEmpty _;simp[YF,YG,u]
 | succ k ih =>
  intro ws a b x;let i:=(ws 0).1;let h:=(ws 0).2;let c:Fin k->Fin m × Z:=fun r=>ws r.succ
  have w:List.ofFn ws=(i,h) :: List.ofFn c:=List.ofFn_succ;rw[w,YF]
  have s:YF (List.ofFn c) (fun y=>a y*b y) =
   fun y=>∑ S:Finset (Fin k),YF ((S.sort (· ≤ ·)).map c) a y*YF ((Sᶜ.sort (· ≤ ·)).map c) b (y+YG c S) :=
   funext fun y=>ih c a b y
  rw[s,YH]
  have h1:∀ S:Finset (Fin k),
   YE i h (fun y=>YF ((S.sort (· ≤ ·)).map c) a y *
    YF ((Sᶜ.sort (· ≤ ·)).map c) b (y+YG c S)) x =
    YF ((S.sort (· ≤ ·)).map c) a x*YE i h (YF ((Sᶜ.sort (· ≤ ·)).map c) b) (x+YG c S) +
    YE i h (YF ((S.sort (· ≤ ·)).map c) a) x*YF ((Sᶜ.sort (· ≤ ·)).map c) b (x+(h•Zj i+YG c S)):=by
   intro S;rw[YI,YJ]
   have h6:x+h•Zj i+YG c S=x+(h•Zj i+YG c S):=by abel
   rw[h6];ring
  simp_rw [h1,Finset.sum_add_distrib]
  let succEmb:Fin k ↪ Fin (k+1):=⟨Fin.succ,Fin.succ_injective k⟩
  have d:∀ S:Finset (Fin k),
   (S.map succEmb).sort (· ≤ ·)=(S.sort (· ≤ ·)).map Fin.succ:=fun S =>
   (Finset.map_sort succEmb S (· ≤ ·) (· ≤ ·) (fun _ _ _ _ => Fin.succ_le_succ_iff.symm)).symm
  have e:∀ S:Finset (Fin k),
   (insert (0:Fin (k+1)) (S.map succEmb)).sort (· ≤ ·)=0 :: (S.sort (· ≤ ·)).map Fin.succ:=fun S=>by
   have l:(0:Fin (k+1)) ∉ S.map succEmb:=by simp[succEmb]
   rw[← Finset.cons_eq_insert _ _ l,Finset.sort_cons (· ≤ ·) (fun b _ => Fin.zero_le b) l,d S]
  have n:∀ S:Finset (Fin k),
   (S.map succEmb)ᶜ=insert (0:Fin (k+1)) (Sᶜ.map succEmb):=by
   intro S;ext z;refine Fin.cases ?_ (fun r=>?_) z <;> simp[succEmb]
  have f:∀ S:Finset (Fin k),
   (insert (0:Fin (k+1)) (S.map succEmb))ᶜ=Sᶜ.map succEmb:=by
   intro S;ext z;refine Fin.cases ?_ (fun r=>?_) z <;> simp[succEmb]
  have p:∀ S:Finset (Fin k),YG ws (S.map succEmb)=YG c S:=by intro S;simp[YG,succEmb,c]
  have j:∀ S:Finset (Fin k),
   YG ws (insert (0:Fin (k+1)) (S.map succEmb))=h•Zj i+YG c S:=by
   intro S
   have l:(0:Fin (k+1)) ∉ S.map succEmb:=by simp[succEmb]
   rw[YG,Finset.sum_insert l];simp[YG,succEmb,c,i,h]
  have h2:(Finset.univ:Finset (Finset (Fin (k+1))))=(Finset.univ.image (fun S:Finset (Fin k)=>S.map succEmb)) ∪
   (Finset.univ.image (fun S:Finset (Fin k)=>insert 0 (S.map succEmb))):=by
   ext T;simp only[Finset.mem_univ,Finset.mem_union,Finset.mem_image,true_and,true_iff];let S:Finset (Fin k):=Finset.univ.filter fun r:Fin k=>r.succ∈T
   by_cases h0:(0:Fin (k+1))∈T
   · right;refine⟨S,?_⟩;ext z;refine Fin.cases ?_ (fun r=>?_) z <;> simp[S,succEmb,h0]
   · left;refine⟨S,?_⟩;ext z;refine Fin.cases ?_ (fun r=>?_) z <;> simp[S,succEmb,h0]
  have h3:Disjoint (Finset.univ.image (fun S:Finset (Fin k)=>S.map succEmb))
   (Finset.univ.image (fun S:Finset (Fin k)=>insert (0:Fin (k+1)) (S.map succEmb))):=by
   rw[Finset.disjoint_left];intro T h8 h9;rcases Finset.mem_image.1 h8 with⟨S1,_,rfl⟩;rcases Finset.mem_image.1 h9 with⟨S2,_,q⟩;have h7:(0:Fin (k+1))∈S1.map succEmb:=q ▸ Finset.mem_insert_self 0 _;simp[succEmb] at h7
  have h4:Function.Injective (fun S:Finset (Fin k)=>S.map succEmb):=fun S1 S2 q=>by ext r;simpa[succEmb] using congrArg (fun T=>r.succ∈T) q
  have h5:Function.Injective (fun S:Finset (Fin k)=>insert (0:Fin (k+1)) (S.map succEmb)) :=
   fun S1 S2 q=>by ext r;simpa[succEmb] using congrArg (fun T=>r.succ∈T) q
  symm;rw[h2,Finset.sum_union h3,Finset.sum_image (fun _ _ _ _ heq=>h4 heq),Finset.sum_image (fun _ _ _ _ heq=>h5 heq)]
  congr 1
  · refine Finset.sum_congr rfl fun S _ => ?_
    rw[n,d,e,p];simp only[List.map_cons,List.map_map,YF];rfl
  · refine Finset.sum_congr rfl fun S _ => ?_
    rw[f,e,d,j];simp only[List.map_cons,List.map_map,YF];rfl
lemma YM {m:ℕ} {U:Set (ES (Fin m))} (e:IsOpen U)
 {f:ES (Fin m)->Z} (i:CD ∞ f U) :
 ∀(ws:List (Fin m × Z)) (x:ES (Fin m)),(∀ sub:List (Fin m × Z),sub.Sublist ws->x+(sub.map fun p=>p.2•Zj p.1).sum∈U)->DA (YF ws f) x:=by
 intro ws
 induction ws with
 | nil =>
  intro y a
  have c:y∈U:=by simpa using a [] List.Sublist.slnil
  exact(i.differentiableOn (by simp)).differentiableAt (e.mem_nhds c)
 | cons q ws' ihd =>
  intro y a
  have h1:DA (YF ws' f) (y+q.2•Zj q.1):=ihd _ fun sub hs=>by simpa[add_assoc] using a (q :: sub) (List.Sublist.cons_cons q hs)
  have h2:DA (YF ws' f) y:=ihd _ fun sub hs=>a sub (List.Sublist.cons q hs)
  have d:DA (fun z=>YF ws' f (z+q.2•Zj q.1)) y:=h1.comp y (differentiableAt_id.add_const _)
  have b:YE q.1 q.2 (YF ws' f) =
   fun z=>(YF ws' f (z+q.2•Zj q.1) - YF ws' f z)*q.2⁻¹ :=
   funext fun z=>div_eq_mul_inv _ _
  rw[YF,b];exact(d.fun_sub h2).mul_const q.2⁻¹
lemma YN {m:ℕ} {U:Set (ES (Fin m))} (d:IsOpen U)
 {f:ES (Fin m)->Z} (e:CD ∞ f U) :
 ∀(ws:List (Fin m × Z)) (j:Fin m) (x:ES (Fin m)),(∀ sub:List (Fin m × Z),sub.Sublist ws->x+(sub.map fun p=>p.2•Zj p.1).sum∈U)->ZE j (YF ws f) x=YF ws (ZE j f) x:=by
 intro ws
 induction ws with
 | nil=>intro j x _;rfl
 | cons p ws ih =>
  intro j x c;rcases p with⟨i,h⟩;simp only[YF]
  have a:∀ sub:List (Fin m × Z),sub.Sublist ws →
   x+(sub.map fun q=>q.2•Zj q.1).sum∈U:=fun sub hs =>
   c sub (List.Sublist.cons (i,h) hs)
  have b:∀ sub:List (Fin m × Z),sub.Sublist ws →
   (x+h•Zj i)+(sub.map fun q=>q.2•Zj q.1).sum∈U:=fun sub hs=>by
   have:=c ((i,h) :: sub) (List.Sublist.cons_cons (i,h) hs);simpa[add_assoc] using this
  rw[YK (YM d e ws _ b) (YM d e ws _ a)];dsimp[YE];rw[ih j (x+h•Zj i) b,ih j x a]
lemma YO {m:ℕ} {U:Set (ES (Fin m))}
 (a:IsOpen U) (h3:Convex Z U)
 {M:Z} (hM:0<=M) :
 ∀(ws:List (Fin m × Z)) (f:ES (Fin m)->Z),CD ∞ f U->(∀ y∈U,|ZF (ws.map Prod.fst) f y| <= M) →
  ∀(x:ES (Fin m)),
   (∀ sub:List (Fin m × Z),sub.Sublist ws->x+(sub.map fun p=>p.2•Zj p.1).sum∈U) →
   |YF ws f x| <= M:=by
 intro ws
 induction ws with
 | nil =>
  intro f _ j x z
  have k2:x∈U:=by simpa using z [] List.Sublist.slnil
  simpa[YF,ZF] using j x k2
 | cons p ws ih =>
  intro f hf j x z;rcases p with⟨i,h⟩;simp only[YF]
  by_cases hh:h=0
  · subst hh;simp[YE,hM]
  ·
   have c:∀(t:Z),t∈uIcc 0 h →
    ∀ sub:List (Fin m × Z),sub.Sublist ws->(x+t•Zj i)+(sub.map fun q=>q.2•Zj q.1).sum∈U:=by
    intro t e sub hs;have k3:x+(sub.map fun q=>q.2•Zj q.1).sum∈U:=z sub (List.Sublist.cons (i,h) hs)
    have k4:x+h•Zj i+(sub.map fun q=>q.2•Zj q.1).sum∈U:=by simpa[add_assoc] using z ((i,h) :: sub) (List.Sublist.cons_cons (i,h) hs)
    let u:Z:=t/h
    have k5:0<=u:=by
     dsimp[u]
     rcases le_or_gt 0 h with hh0 | hh0
     · rw[uIcc_of_le hh0] at e;exact div_nonneg e.1 hh0
     · rw[uIcc_of_ge hh0.le] at e;exact div_nonneg_of_nonpos e.2 hh0.le
    have k6:u<=1:=by
     dsimp[u]
     rcases lt_or_gt_of_ne hh with hh0 | hh0
     · rw[uIcc_of_ge hh0.le] at e
       exact(div_le_iff_of_neg hh0).2 (by linarith[e.1])
     · rw[uIcc_of_le hh0.le] at e;exact(div_le_one hh0).2 e.2
    have h9:(1 - u)•(x+(sub.map fun q=>q.2•Zj q.1).sum)+u•(x+h•Zj i+(sub.map fun q=>q.2•Zj q.1).sum) =
     (x+t•Zj i)+(sub.map fun q=>q.2•Zj q.1).sum:=by
     have k7:u*h=t:=div_mul_cancel₀ t hh;ext k;simp only[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];linear_combination (Zj i k)*k7
    rw[← h9]
    exact h3 k3 k4 (sub_nonneg.2 k6) k5 (by ring)
   let d:Z->Z:=fun t=>YF ws f (x+t•Zj i)
   have b:∀ t∈uIcc 0 h,
    HasDerivAt d (YF ws (ZE i f) (x+t•Zj i)) t:=by
    intro t e;have h1:=c t e;have h5:DA (YF ws f) (x+t•Zj i):=YM a hf ws (x+t•Zj i) h1
    have k0:HasDerivAt (fun s:Z=>x+s•Zj i) (Zj i) t:=by simpa using ((hasDerivAt_id t).smul_const (Zj i)).const_add x
    have k1:=h5.hasFDerivAt.comp_hasDerivAt t k0
    have k8:ZE i (YF ws f) (x+t•Zj i) =
     YF ws (ZE i f) (x+t•Zj i) :=
     YN a hf ws i (x+t•Zj i) h1
    rw[← k8];exact k1
   rcases lt_or_gt_of_ne hh with hneg | hpos
   · have v:CO d (Icc h 0):=fun t e =>
      (b t (by rwa[uIcc_of_ge hneg.le])).continuousAt.continuousWithinAt
     have w:∀ t∈Ioo h 0,
      HasDerivAt d (YF ws (ZE i f) (x+t•Zj i)) t:=fun t e =>
      b t (by rw[uIcc_of_ge hneg.le];exact Ioo_subset_Icc_self e)
     rcases exists_hasDerivAt_eq_slope d _ hneg v w with⟨θ,h8,n⟩
     have h6:YE i h (YF ws f) x=YF ws (ZE i f) (x+θ•Zj i):=by
      have h0:d 0=YF ws f x:=by simp[d]
      have h7:d h=YF ws f (x+h•Zj i):=rfl;dsimp[YE];rw[← h0,← h7]
      have:(d h - d 0)/h=(d 0 - d h)/(0 - h):=by field_simp[hh];ring
      rw[this,← n]
     rw[h6]
     have l:∀ y∈U,|ZF (ws.map Prod.fst) (ZE i f) y| <= M:=fun y hy=>by rw[ZQ a hf (ws.map Prod.fst) i hy];exact j y hy
     exact ih (ZE i f) (ZM a hf i) l (x+θ•Zj i) (c θ (by rw[uIcc_of_ge hneg.le];exact Ioo_subset_Icc_self h8))
   · have v:CO d (Icc 0 h):=fun t e =>
      (b t (by rwa[uIcc_of_le hpos.le])).continuousAt.continuousWithinAt
     have w:∀ t∈Ioo 0 h,
      HasDerivAt d (YF ws (ZE i f) (x+t•Zj i)) t:=fun t e =>
      b t (by rw[uIcc_of_le hpos.le];exact Ioo_subset_Icc_self e)
     rcases exists_hasDerivAt_eq_slope d _ hpos v w with⟨θ,h8,n⟩
     have h6:YE i h (YF ws f) x=YF ws (ZE i f) (x+θ•Zj i):=by
      have h0:d 0=YF ws f x:=by simp[d]
      have h7:d h=YF ws f (x+h•Zj i):=rfl;dsimp[YE];rw[← h0,← h7];simpa[sub_zero] using n.symm
     rw[h6]
     have l:∀ y∈U,|ZF (ws.map Prod.fst) (ZE i f) y| <= M:=fun y hy=>by rw[ZQ a hf (ws.map Prod.fst) i hy];exact j y hy
     exact ih (ZE i f) (ZM a hf i) l (x+θ•Zj i) (c θ (by rw[uIcc_of_le hpos.le];exact Ioo_subset_Icc_self h8))
lemma YP {m:ℕ} {f:ES (Fin m)->Z}
 {x:ES (Fin m)} (e:DA f x) (i:Fin m) :
 Tendsto (fun h:Z=>YE i h f x) (nhdsWithin 0 {0}ᶜ) (nhds (ZE i f x)):=by
 have a:HasDerivAt (fun t:Z=>x+t•Zj i) (Zj i) 0:=by simpa using ((hasDerivAt_id (0:Z)).smul_const (Zj i)).const_add x
 have c:HF f (fderiv Z f x) (x+(0:Z)•Zj i):=by simpa using e.hasFDerivAt
 have b:HasDerivAt (fun t:Z=>f (x+t•Zj i)) (ZE i f x) 0:=c.comp_hasDerivAt 0 a
 have d:=hasDerivAt_iff_tendsto_slope_zero.1 b;refine d.congr' ?_
 filter_upwards[self_mem_nhdsWithin] with h _
 simp[YE,div_eq_inv_mul]
lemma YQ {m:ℕ}
 {s:Set (ES (Fin m))} (w:IsOpen s)
 {f:ES (Fin m)->Z} (hf:CD 1 f s) (i:Fin m)
 {δ C:Z} (h2:0 < δ) (hC:0<=C)
 (d:∀ h:Z,0 < h->h < δ->IntegrableOn (fun x=>(YE i h f x)^2) s volume/\∫ x in s,(YE i h f x)^2<=C) :
 IntegrableOn (fun x=>(ZE i f x)^2) s volume/\∫ x in s,(ZE i f x)^2<=C:=by
 let hn:ℕ->Z:=fun n=>δ/(n+2:Z)
 have a:∀ n,0 < hn n:=fun n=>by dsimp[hn];positivity
 have c:∀ n,hn n < δ:=fun n=>div_lt_self h2 (by norm_cast;omega)
 have e:Tendsto hn atTop (nhdsWithin 0 {0}ᶜ):=by rw[tendsto_nhdsWithin_iff];refine⟨tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),Eventually.of_forall fun n=>(a n).ne'⟩
 let g:ℕ->ES (Fin m)->ENNReal:=fun n x=>ENNReal.ofReal ((YE i (hn n) f x)^2)
 have l:∀ n,AEMeasurable (g n) (volume.restrict s):=fun n=>((d (hn n) (a n) (c n)).1.aestronglyMeasurable.aemeasurable).ennreal_ofReal
 have p:∀ x∈s,
  ENNReal.ofReal ((ZE i f x)^2)=liminf (fun n=>g n x) atTop:=by
  intro x y
  have z:DA f x:=(hf.differentiableOn (by simp)).differentiableAt (w.mem_nhds y)
  have u:Tendsto (fun n=>g n x) atTop (nhds (ENNReal.ofReal ((ZE i f x)^2))):=ENNReal.continuous_ofReal.continuousAt.tendsto.comp (((YP z i).comp e).pow 2)
  exact u.liminf_eq.symm
 have j:∫⁻ x in s,ENNReal.ofReal ((ZE i f x)^2)<=ENNReal.ofReal C:=by
  have q:∫⁻ x in s,ENNReal.ofReal ((ZE i f x)^2) =
   ∫⁻ x in s,liminf (fun n=>g n x) atTop:=by
   refine setLIntegral_congr_fun w.measurableSet fun x y=>p x y
  rw[q];refine(lintegral_liminf_le' l).trans ?_
  refine liminf_le_of_frequently_le' (Frequently.of_forall fun n=>?_)
  have hb:=d (hn n) (a n) (c n);rw[← ofReal_integral_eq_lintegral_ofReal hb.1 (Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hb.2
 have k:CO (fun x=>(ZE i f x)^2) s:=by
  let ev:(ES (Fin m) →L[Z] Z) →L[Z] Z:=C1 (Zj i)
  exact(ev.continuous.comp_continuousOn (hf.fderiv_of_isOpen w (by simp:(0:ℕ∞ω)+1<=1)).continuousOn).pow 2
 have b:IntegrableOn (fun x=>(ZE i f x)^2) s volume:=by
  refine⟨k.aestronglyMeasurable w.measurableSet,?_⟩
  rw[HasFiniteIntegral]
  have v:∀ x,‖(ZE i f x)^2‖ₑ=ENNReal.ofReal ((ZE i f x)^2):=fun x=>by rw[Real.enorm_eq_ofReal (sq_nonneg _)]
  simp_rw [v]
  exact j.trans_lt ENNReal.ofReal_lt_top
 refine⟨b,?_⟩
 have h1:ENNReal.ofReal (∫ x in s,(ZE i f x)^2)<=ENNReal.ofReal C:=by rwa[ofReal_integral_eq_lintegral_ofReal b (Eventually.of_forall fun _ => sq_nonneg _)]
 exact(ENNReal.ofReal_le_ofReal_iff hC).1 h1
lemma YR {m:ℕ} {a b:Fin m->Z}
 {f g:ES (Fin m)->Z} (i:Fin m) {h:Z}
 (n:∀ x:ES (Fin m),(x ∉ Zk a b\/x i<=a i + |h| \/ b i - |h| <= x i)->g x=0)
 (u:IntegrableOn (fun x=>f (x+h•Zj i)*g x) (Zk a b) volume)
 (k:IntegrableOn (fun x=>f x*g x) (Zk a b) volume) :
 ∫ x in Zk a b,YE i h f x*g x=-∫ x in Zk a b,f x*YE i (-h) g x:=by
 by_cases hh:h=0
 · subst hh;simp[YE]
 ·
  have l:∀ x:ES (Fin m),g x≠0 →
   x∈Zk a b/\x+h•Zj i∈Zk a b:=by
   intro x h4
   have y:¬ (x ∉ Zk a b\/x i<=a i + |h| \/ b i - |h| <= x i):=fun hbad=>h4 (n x hbad)
   push Not at y;rcases y with⟨w,h8,h9⟩;refine⟨w,fun j=>?_⟩
   by_cases h5:j=i
   · subst h5
     have c:(x+h•Zj j) j=x j+h:=by simp[Zj,PiLp.add_apply,PiLp.smul_apply]
     rw[c]
     exact⟨by linarith[neg_abs_le h],by linarith[le_abs_self h]⟩
   · have c:(x+h•Zj i) j=x j:=by simp[Zj,PiLp.add_apply,PiLp.smul_apply,h5]
     rw[c];exact w j
  have d:∀ x:ES (Fin m),g (x+(-h)•Zj i)≠0 →
   x∈Zk a b:=by
   intro x h4;have h1:=(l (x+(-h)•Zj i) h4).2
   have v:x+(-h)•Zj i+h•Zj i=x:=by rw[add_assoc,← add_smul,neg_add_cancel,zero_smul,add_zero]
   rwa[v] at h1
  have z:∫ x in Zk a b,f (x+h•Zj i)*g x =
   ∫ x:ES (Fin m),f (x+h•Zj i)*g x:=by
   rw[← integral_indicator (Zu a b)];congr 1;ext x
   by_cases hx:x∈Zk a b
   · simp[indicator_of_mem hx]
   · simp[indicator_of_notMem hx,n x (Or.inl hx)]
  have h0:∫ x in Zk a b,f x*g (x+(-h)•Zj i) =
   ∫ x:ES (Fin m),f x*g (x+(-h)•Zj i):=by
   rw[← integral_indicator (Zu a b)];congr 1;ext x
   by_cases hx:x∈Zk a b
   · simp[indicator_of_mem hx]
   · have h6:g (x+(-h)•Zj i)=0:=by
      by_contra hne;exact hx (d x hne)
     rw[indicator_of_notMem hx,h6,mul_zero]
  have h2:∫ x:ES (Fin m),f (x+h•Zj i)*g x =
   ∫ x:ES (Fin m),f x*g (x+(-h)•Zj i):=by
   have h7:=integral_add_right_eq_self (μ:=volume) (fun x:ES (Fin m)=>f x*g (x+(-h)•Zj i)) (h•Zj i)
   refine Eq.trans ?_ h7
   congr 1;ext x
   have v:x+h•Zj i+(-h)•Zj i=x:=by rw[add_assoc,← add_smul,add_neg_cancel,zero_smul,add_zero]
   rw[v]
  have p:∫ x in Zk a b,f (x+h•Zj i)*g x =
   ∫ x in Zk a b,f x*g (x+(-h)•Zj i):=by
   rw[z,h2,← h0]
  have q:IntegrableOn (fun x=>f x*g (x+(-h)•Zj i)) (Zk a b) volume:=by
   have s:Integrable (fun x:ES (Fin m)=>f (x+h•Zj i)*g x) volume:=by
    have h1:=u.integrable_indicator (Zu a b);refine h1.congr (Eventually.of_forall fun x=>?_)
    by_cases hx:x∈Zk a b
    · simp[indicator_of_mem hx]
    · simp[indicator_of_notMem hx,n x (Or.inl hx)]
   have e:=s.comp_add_right ((-h)•Zj i)
   have h3:(fun x:ES (Fin m)=>f (x+(-h)•Zj i+h•Zj i)*g (x+(-h)•Zj i)) =
    fun x=>f x*g (x+(-h)•Zj i):=by
    ext x;rw[add_assoc,← add_smul,neg_add_cancel,zero_smul,add_zero]
   rw[h3] at e;exact e.integrableOn
  have hL:∫ x in Zk a b,YE i h f x*g x =
   h⁻¹*((∫ x in Zk a b,f (x+h•Zj i)*g x) - (∫ x in Zk a b,f x*g x)):=by
   have c:(fun x=>YE i h f x*g x) =
    fun x=>h⁻¹*(f (x+h•Zj i)*g x - f x*g x):=by
    ext x;dsimp[YE];ring
   rw[c,integral_const_mul,integral_sub u k]
  have hR:∫ x in Zk a b,f x*YE i (-h) g x =
   (-h)⁻¹*((∫ x in Zk a b,f x*g (x+(-h)•Zj i)) - (∫ x in Zk a b,f x*g x)):=by
   have c:(fun x=>f x*YE i (-h) g x) =
    fun x=>(-h)⁻¹*(f x*g (x+(-h)•Zj i) - f x*g x):=by
    ext x;dsimp[YE];ring
   rw[c,integral_const_mul,integral_sub q k]
  rw[hL,hR,p,inv_neg];ring
def YS {m:ℕ} (k:Fin (m+1)) :
 ES (Fin (m+1)) ≃ₗᵢ[Z] ES (Fin (m+1)) :=
 { toFun:=fun x=>WithLp.toLp 2 (fun i=>x (Equiv.swap k (Fin.last m) i))
   invFun:=fun x=>WithLp.toLp 2 (fun i=>x (Equiv.swap k (Fin.last m) i))
   left_inv:=fun x=>by ext i;simp
   right_inv:=fun x=>by ext i;simp
   map_add':=fun x y=>by ext i;simp[PiLp.add_apply]
   map_smul':=fun c x=>by ext i;simp[PiLp.smul_apply]
   norm_map':=fun x=>by
    change ‖WithLp.toLp 2 (fun i=>x (Equiv.swap k (Fin.last m) i))‖=‖x‖
    have a:‖WithLp.toLp 2 (fun i=>x (Equiv.swap k (Fin.last m) i))‖^2=‖x‖^2:=by rw[EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq];exact Equiv.sum_comp (Equiv.swap k (Fin.last m)) (fun i=>‖x i‖^2)
    nlinarith[norm_nonneg x,norm_nonneg (WithLp.toLp 2 (fun i=>x (Equiv.swap k (Fin.last m) i)))] }
def YT {m:ℕ} :
 ES (Fin (m+1)) ≃ₗᵢ[Z] ES (Fin (m+1)) :=
 { toFun:=fun x=>WithLp.toLp 2 (fun i=>if i=Fin.last m then -x i else x i)
   invFun:=fun x=>WithLp.toLp 2 (fun i=>if i=Fin.last m then -x i else x i)
   left_inv:=fun x=>by ext i;simp only[WithLp.ofLp_toLp];split_ifs <;> simp
   right_inv:=fun x=>by ext i;simp only[WithLp.ofLp_toLp];split_ifs <;> simp
   map_add':=fun x y=>by ext i;simp only[WithLp.ofLp_toLp,PiLp.add_apply];split_ifs <;> ring
   map_smul':=fun c x=>by ext i;simp only[WithLp.ofLp_toLp,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply];split_ifs <;> ring
   norm_map':=fun x=>by
    change ‖WithLp.toLp 2 (fun i=>if i=Fin.last m then -x i else x i)‖=‖x‖
    have a:‖WithLp.toLp 2 (fun i=>if i=Fin.last m then -x i else x i)‖^2=‖x‖^2:=by
     rw[EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq];refine Finset.sum_congr rfl fun i _ => ?_
     simp only[WithLp.ofLp_toLp];split_ifs <;> simp
    nlinarith[norm_nonneg x,norm_nonneg (WithLp.toLp 2 (fun i=>if i=Fin.last m then -x i else x i))] }
@[simp] lemma YU {m:ℕ} (x:ES (Fin (m+1))) :
 (YT x) (Fin.last m)=-x (Fin.last m):=by
 change (if Fin.last m=Fin.last m then -x (Fin.last m) else x (Fin.last m))=-x (Fin.last m);simp
@[simp] lemma YV {m:ℕ} (x:ES (Fin (m+1))) (j:Fin m) :
 (YT x) j.castSucc=x j.castSucc:=by
 change (if j.castSucc=Fin.last m then -x j.castSucc else x j.castSucc)=x j.castSucc;simp[Fin.castSucc_ne_last j]
lemma YW {m:ℕ} {r:Z} {y:ES (Fin (m+1))}
 (a:y∈Zl r):YT y∈Zl r:=by
 intro i
 change |if i=Fin.last m then -y i else y i| < r
 split_ifs
 · simpa[abs_neg] using a i
 · exact a i
lemma YX {m:ℕ} (y:ES (Fin (m+1))):YT (YT y)=y:=YT.left_inv y
def YY {m:ℕ} :
 ES (Fin (m+2)) →L[Z] ES (Fin (m+1)) :=
 ({ toFun:=fun y=>WithLp.toLp 2 (fun i:Fin (m+1) =>
     if i=Fin.last m then y (Fin.last (m+1)) else y i.castSucc)
    map_add':=fun u v=>by ext i;simp only[WithLp.ofLp_toLp,PiLp.add_apply];split_ifs <;> rfl
    map_smul':=fun c u=>by ext i;simp only[WithLp.ofLp_toLp,PiLp.smul_apply,RingHom.id_apply];split_ifs <;> rfl } :
  ES (Fin (m+2)) →ₗ[Z] ES (Fin (m+1))).mkContinuous 1 fun y=>by
   change ‖WithLp.toLp 2 (fun i:Fin (m+1)=>if i=Fin.last m then y (Fin.last (m+1)) else y i.castSucc)‖<=1*‖y‖
   rw[one_mul]
   have a:‖WithLp.toLp 2 (fun i:Fin (m+1) =>
    if i=Fin.last m then y (Fin.last (m+1)) else y i.castSucc)‖^2<=‖y‖^2:=by
    rw[EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
    have h1:∑ j:Fin m,‖if j.castSucc=Fin.last m then y (Fin.last (m+1))
     else y j.castSucc.castSucc‖^2=∑ j:Fin m,‖y j.castSucc.castSucc‖^2 :=
     Finset.sum_congr rfl fun j _ => by simp[Fin.castSucc_ne_last j]
    simp only[WithLp.ofLp_toLp,if_true];rw[h1];linarith[sq_nonneg ‖y (Fin.last m).castSucc‖]
   nlinarith[norm_nonneg y,norm_nonneg (WithLp.toLp 2 (fun i:Fin (m+1)=>if i=Fin.last m then y (Fin.last (m+1)) else y i.castSucc))]
def YZ {m:ℕ}:ES (Fin (m+2)) →L[Z] Z:=EuclideanSpace.proj (Fin.last m).castSucc
def Y0 {m:ℕ} :
 ES (Fin (m+2)) →L[Z] ES (Fin (m+1)) :=
 ({ toFun:=fun x=>WithLp.toLp 2 (fun i:Fin (m+1)=>x i.castSucc)
    map_add':=fun u v=>by ext i;simp[PiLp.add_apply]
    map_smul':=fun c u=>by ext i;simp[PiLp.smul_apply] } :
  ES (Fin (m+2)) →ₗ[Z] ES (Fin (m+1))).mkContinuous 1 fun x=>by
   change ‖WithLp.toLp 2 (fun i:Fin (m+1)=>x i.castSucc)‖<=1*‖x‖
   rw[one_mul]
   have a:‖WithLp.toLp 2 (fun i:Fin (m+1)=>x i.castSucc)‖^2<=‖x‖^2:=by
    rw[EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    conv_rhs=>rw[Fin.sum_univ_castSucc]
    simp only[WithLp.ofLp_toLp];linarith[sq_nonneg ‖x (Fin.last (m+1))‖]
   nlinarith[norm_nonneg x,norm_nonneg (WithLp.toLp 2 (fun i:Fin (m+1)=>x i.castSucc))]
def Y1 {m:ℕ} :
 (ES (Fin (m+1)) × Z) →L[Z] ES (Fin (m+2)) :=
 ({ toFun:=fun p=>WithLp.toLp 2 (Fin.snoc (α:=fun _ => Z) p.1.ofLp p.2)
    map_add':=fun u v=>by ext i;refine Fin.lastCases ?_ (fun j=>?_) i <;> simp[PiLp.add_apply]
    map_smul':=fun c u=>by ext i;refine Fin.lastCases ?_ (fun j=>?_) i <;> simp[PiLp.smul_apply] } :
  (ES (Fin (m+1)) × Z) →ₗ[Z] ES (Fin (m+2))).mkContinuous 2 fun p=>by
   change ‖WithLp.toLp 2 (Fin.snoc (α:=fun _ => Z) p.1.ofLp p.2)‖<=2*‖p‖
   have a:‖WithLp.toLp 2 (Fin.snoc (α:=fun _ => Z) p.1.ofLp p.2)‖^2=‖p.1‖^2+‖p.2‖^2:=by rw[EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_castSucc];simp[Fin.snoc_last,Fin.snoc_castSucc]
   have h1:‖p.1‖<=‖p‖:=norm_fst_le p;have h2:‖p.2‖<=‖p‖:=norm_snd_le p
   have b:‖WithLp.toLp 2 (Fin.snoc (α:=fun _ => Z) p.1.ofLp p.2)‖^2<=(2*‖p‖)^2:=by rw[a];have d:‖p.1‖^2<=‖p‖^2:=pow_le_pow_left₀ (norm_nonneg _) h1 2;have e:‖p.2‖^2<=‖p‖^2:=pow_le_pow_left₀ (norm_nonneg _) h2 2;nlinarith[sq_nonneg ‖p‖]
   nlinarith[norm_nonneg (WithLp.toLp 2 (Fin.snoc (α:=fun _ => Z) p.1.ofLp p.2)),norm_nonneg p]
def Y2 {m:ℕ} :
 (ES (Fin (m+1)) × Z) →L[Z] ES (Fin (m+2)) :=
 ({ toFun:=fun p=>WithLp.toLp 2 (fun i:Fin (m+2) =>
     if hlast:i=Fin.last (m+1) then p.1 (Fin.last m)
     else if hmid:i=(Fin.last m).castSucc then p.2
     else p.1 (i.castPred hlast))
    map_add':=fun u v=>by ext i;simp only[WithLp.ofLp_toLp,PiLp.add_apply];split_ifs <;> rfl
    map_smul':=fun c u=>by ext i;simp only[WithLp.ofLp_toLp,PiLp.smul_apply,RingHom.id_apply];split_ifs <;> rfl } :
  (ES (Fin (m+1)) × Z) →ₗ[Z] ES (Fin (m+2))).mkContinuous 2 fun p=>by
   change ‖WithLp.toLp 2 (fun i:Fin (m+2) =>
    if hlast:i=Fin.last (m+1) then p.1 (Fin.last m)
    else if hmid:i=(Fin.last m).castSucc then p.2
    else p.1 (i.castPred hlast))‖<=2*‖p‖
   have d:‖WithLp.toLp 2 (fun i:Fin (m+2) =>
    if hlast:i=Fin.last (m+1) then p.1 (Fin.last m)
    else if hmid:i=(Fin.last m).castSucc then p.2
    else p.1 (i.castPred hlast))‖^2=‖p.1‖^2+‖p.2‖^2:=by
    rw[EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
    have b:∑ j:Fin m,‖(WithLp.toLp 2 (fun i:Fin (m+2) =>
     if hlast:i=Fin.last (m+1) then p.1 (Fin.last m)
     else if hmid:i=(Fin.last m).castSucc then p.2
     else p.1 (i.castPred hlast))) j.castSucc.castSucc‖^2 =
     ∑ j:Fin m,‖p.1 j.castSucc‖^2:=by
     refine Finset.sum_congr rfl fun j _ => ?_
     have h1:j.castSucc.castSucc≠Fin.last (m+1):=Fin.castSucc_ne_last _
     have h2:j.castSucc.castSucc≠(Fin.last m).castSucc:=by intro h;exact Fin.castSucc_ne_last j (Fin.castSucc_inj.1 h)
     simp[h1,h2]
    have a:(Fin.last m).castSucc≠Fin.last (m+1):=Fin.castSucc_ne_last _;rw[b];simp[a];ring
   have h1:‖p.1‖<=‖p‖:=norm_fst_le p;have h2:‖p.2‖<=‖p‖:=norm_snd_le p
   have e:‖WithLp.toLp 2 (fun i:Fin (m+2) =>
    if hlast:i=Fin.last (m+1) then p.1 (Fin.last m)
    else if hmid:i=(Fin.last m).castSucc then p.2
    else p.1 (i.castPred hlast))‖^2<=(2*‖p‖)^2:=by
    rw[d];have f:‖p.1‖^2<=‖p‖^2:=pow_le_pow_left₀ (norm_nonneg _) h1 2;have k:‖p.2‖^2<=‖p‖^2:=pow_le_pow_left₀ (norm_nonneg _) h2 2;nlinarith[sq_nonneg ‖p‖]
   nlinarith[norm_nonneg p,norm_nonneg (WithLp.toLp 2 (fun i:Fin (m+2) =>
    if hlast:i=Fin.last (m+1) then p.1 (Fin.last m)
    else if hmid:i=(Fin.last m).castSucc then p.2
    else p.1 (i.castPred hlast)))]
lemma Y3 {m:ℕ} (x:ES (Fin (m+1))) (t:Z) :
 Y0 (Y1 (x,t))=x:=by
 ext i;simp[Y0,Y1,Fin.snoc_castSucc]
lemma Y4 {m:ℕ} (x:ES (Fin (m+1))) (t:Z) :
 (Y1 (x,t)) (Fin.last (m+1))=t:=by
 simp[Y1,Fin.snoc_last]
lemma Y5 {m:ℕ} (z:ES (Fin (m+2))) :
 Y1 (Y0 z,z (Fin.last (m+1)))=z:=by
 ext i;refine Fin.lastCases ?_ (fun j=>?_) i
 · simp[Y1,Fin.snoc_last]
 · simp[Y1,Y0,Fin.snoc_castSucc]
lemma Y6 {m:ℕ} (u:ES (Fin (m+1))) (t:Z) :
 YY (Y2 (u,t))=u:=by
 ext i;refine Fin.lastCases ?_ (fun j=>?_) i
 · simp[YY,Y2]
 · have h1:j.castSucc≠Fin.last m:=Fin.castSucc_ne_last j;have h2:j.castSucc.castSucc≠Fin.last (m+1):=Fin.castSucc_ne_last _
   have h3:j.castSucc.castSucc≠(Fin.last m).castSucc:=by intro h;exact h1 (Fin.castSucc_inj.1 h)
   simp[YY,Y2,h1,h2,h3]
lemma Y7 {m:ℕ} (u:ES (Fin (m+1))) (t:Z) :
 YZ (Y2 (u,t))=t:=by
 have h1:(Fin.last m).castSucc≠Fin.last (m+1):=Fin.castSucc_ne_last _;simp[YZ,Y2,h1]
lemma Y8 {m:ℕ} (y:ES (Fin (m+2))) :
 Y2 (YY y,YZ y)=y:=by
 ext i;refine Fin.lastCases ?_ (fun j=>?_) i
 · simp[Y2,YY]
 · refine Fin.lastCases ?_ (fun k=>?_) j
   · have h1:(Fin.last m).castSucc≠Fin.last (m+1):=Fin.castSucc_ne_last _;simp[Y2,YZ,h1]
   · have h1:k.castSucc≠Fin.last m:=Fin.castSucc_ne_last k;have h2:k.castSucc.castSucc≠Fin.last (m+1):=Fin.castSucc_ne_last _
     have h3:k.castSucc.castSucc≠(Fin.last m).castSucc:=by intro h;exact h1 (Fin.castSucc_inj.1 h)
     simp[Y2,YY,h1,h2,h3]
structure Y9 {m:ℕ} (D:Set (AS (m+1))) (x₀:AS (m+1)) where
 R:Z
 hR:0 < R
 W:Set (AS (m+1))
 hW_open:IsOpen W
 hx₀_W:x₀∈W
 g:AS (m+1)->Z
 hg_an:AO g W
 hg_deriv_ne:∀ x∈W,fderiv Z g x≠0
 hg_zero_iff:∀ x∈W,x∈frontier D<->g x=0
 Φ₀:ES (Fin (m+1))->AS (m+1)
 Ψ₀:AS (m+1)->ES (Fin (m+1))
 hΦ₀_an:AO Φ₀ (Zl R)
 hΨ₀_an:AO Ψ₀ W
 hΦ₀_zero:Φ₀ 0=x₀
 hΦ₀_maps:MapsTo Φ₀ (Zl R) W
 hΨ₀_maps:MapsTo Ψ₀ W (Zl R)
 hleft:∀ y∈Zl R,Ψ₀ (Φ₀ y)=y
 hright:∀ x∈W,Φ₀ (Ψ₀ x)=x
 hg_comp:∀ y∈Zl R,g (Φ₀ y)=y (Fin.last m)
lemma Xa {m:ℕ} {D:Set (AS (m+1))} (hB:RealAnalyticBoundary D) {b:AS (m+1)} (g2:b∈frontier D) :
 Nonempty (Y9 D b):=by
 rcases hB b g2 with⟨U,g,g8,l,hg_an,k6,h7⟩
 have q0:g b=0:=by have:b∈U∩frontier D:=⟨l,g2⟩;rw[h7] at this;exact this.2
 have k8:∃ k₀:Fin (m+1),ZE k₀ g b≠0:=by
  by_contra hall
  push Not at hall;apply k6;ext v
  have u0:v=∑ j:Fin (m+1),v j•Zj j:=by ext i;simp[Zj,Finset.sum_apply,Pi.single_apply]
  rw[u0,map_sum];simp only[map_smul,smul_eq_mul,zero_apply]
  exact Finset.sum_eq_zero fun j _ => by rw[show fderiv Z g b (Zj j)=ZE j g b from rfl,hall j,mul_zero]
 rcases k8 with⟨k₀,g0⟩;let S:=YS k₀;let Ψ:AS (m+1)->ES (Fin (m+1)):=fun x=>WithLp.toLp 2 (fun i:Fin (m+1)=>if i=Fin.last m then g x else S (x - b) i)
 have p:Ψ b=0:=by
  ext i;dsimp[Ψ]
  split_ifs
  · exact q0
  · simp[S]
 have k2:Ψ=fun x =>
  (∑ j:Fin m,(S (x - b) j.castSucc)•Zj j.castSucc)+g x•Zj (Fin.last m):=by
  ext x i;dsimp[Ψ];simp only[PiLp.add_apply,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,Zj];refine Fin.lastCases ?_ (fun j=>?_) i
  · have q5:∑ r:Fin m,(S (x - b)) r.castSucc*(EuclideanSpace.single r.castSucc (1:Z)) (Fin.last m)=0 :=
     Finset.sum_eq_zero fun r _ => by simp[Fin.castSucc_ne_last r]
    simp[q5]
  · have u4:j.castSucc≠Fin.last m:=Fin.castSucc_ne_last j;simp[u4,Pi.single_apply]
 have h6:AO Ψ U:=by
  rw[k2];intro x hx
  have g3:AN (fun y=>∑ j:Fin m,(S (y - b) j.castSucc)•Zj j.castSucc) x:=by
   refine Finset.analyticAt_fun_sum Finset.univ fun j _ => ?_
   have q1:AN (fun y=>(S (y - b)) j.castSucc) x:=((EP j.castSucc).analyticAt _).comp ((S.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const))
   exact q1.smul analyticAt_const
  exact g3.add ((hg_an x hx).smul analyticAt_const)
 let n:AS (m+1) →ₗ[Z] ES (Fin (m+1)) :=
  { toFun:=fun v=>WithLp.toLp 2 (fun i:Fin (m+1) =>
     if i=Fin.last m then fderiv Z g b v else S v i)
    map_add':=fun u v=>by ext i;simp only[WithLp.ofLp_toLp,PiLp.add_apply,map_add];split_ifs <;> rfl
    map_smul':=fun c v=>by ext i;simp only[WithLp.ofLp_toLp,PiLp.smul_apply,map_smul,RingHom.id_apply,smul_eq_mul];split_ifs <;> rfl }
 let d:Fin m->Z:=fun j=>fderiv Z g b (S (Zj j.castSucc))
 let e:Z:=fderiv Z g b (S (Zj (Fin.last m)))
 have k0:e=ZE k₀ g b:=by
  dsimp[e,ZE];congr 1;ext i;simp[S,YS,Zj,Pi.single_apply]
  by_cases hi:i=k₀
  · subst hi;simp
  · have u5:Equiv.swap k₀ (Fin.last m) i≠Fin.last m:=by intro h;have:=congrArg (Equiv.swap k₀ (Fin.last m)) h;simp at this;exact hi this
    simp[hi,u5]
 have s:e≠0:=k0 ▸ g0
 let f:ES (Fin (m+1)) →ₗ[Z] AS (m+1) :=
  { toFun:=fun u =>
     S (WithLp.toLp 2 (fun i:Fin (m+1) =>
      if i=Fin.last m then (u (Fin.last m) - ∑ j:Fin m,d j*u j.castSucc)/e
      else u i))
    map_add':=fun u v=>by
     rw[← map_add];congr 1;ext i;simp only[WithLp.ofLp_toLp,PiLp.add_apply];split_ifs
     · simp only[mul_add,Finset.sum_add_distrib];ring
     · rfl
    map_smul':=fun a u=>by
     rw[← map_smul];congr 1;ext i;simp only[WithLp.ofLp_toLp,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]
     split_ifs
     · have:∀ j:Fin m,d j*(a*u j.castSucc)=a*(d j*u j.castSucc):=fun _ => by ring
       simp_rw [this,← Finset.mul_sum];ring
     · rfl }
 have g4:∀ v,f (n v)=v:=by
  intro v
  have k3:v=∑ j:Fin m,(S v j.castSucc)•S (Zj j.castSucc) +
   (S v (Fin.last m))•S (Zj (Fin.last m)):=by
   have u6:S v=∑ j:Fin m,(S v j.castSucc)•Zj j.castSucc +
    (S v (Fin.last m))•Zj (Fin.last m):=by
    ext i;simp only[PiLp.add_apply,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,Zj];refine Fin.lastCases ?_ (fun j=>?_) i
    · have h0:∑ r:Fin m,(S v) r.castSucc*(EuclideanSpace.single r.castSucc (1:Z)) (Fin.last m)=0 :=
       Finset.sum_eq_zero fun r _ => by simp[Fin.castSucc_ne_last r]
      simp[h0]
    · simp[Fin.castSucc_ne_last j,Pi.single_apply]
   have:=congrArg S u6;simpa[S,YS,map_add,map_sum,map_smul] using this
  have q6:fderiv Z g b v=∑ j:Fin m,d j*S v j.castSucc+e*S v (Fin.last m):=by
   conv_lhs=>rw[k3]
   simp only[map_add,map_sum,map_smul,smul_eq_mul,d,e];congr 1
   · refine Finset.sum_congr rfl fun j _ => mul_comm _ _
   · exact mul_comm _ _
  dsimp[f,n]
  have q2:WithLp.toLp 2 (fun i:Fin (m+1) =>
   if i=Fin.last m then (fderiv Z g b v - ∑ j:Fin m,d j*(if j.castSucc=Fin.last m then fderiv Z g b v else S v j.castSucc))/e
   else if i=Fin.last m then fderiv Z g b v else S v i)=S v:=by
   ext i;simp only[WithLp.ofLp_toLp]
   split_ifs with hi
   · subst hi
     have u1:∑ j:Fin m,d j*(if j.castSucc=Fin.last m then fderiv Z g b v else S v j.castSucc) =
      ∑ j:Fin m,d j*S v j.castSucc :=
      Finset.sum_congr rfl fun j _ => by simp[Fin.castSucc_ne_last j]
     rw[u1,q6];field_simp[s];ring
   · rfl
  simp only[WithLp.ofLp_toLp,↓reduceIte]
  change S (WithLp.toLp 2 (fun i:Fin (m+1) =>
   if i=Fin.last m then (fderiv Z g b v - ∑ j:Fin m,d j*(if j.castSucc=Fin.last m then fderiv Z g b v else S v j.castSucc))/e
   else if i=Fin.last m then fderiv Z g b v else S v i))=v
  rw[q2];exact S.left_inv v
 have k9:∀ u,n (f u)=u:=by
  intro u
  let w:ES (Fin (m+1)):=WithLp.toLp 2 (fun i:Fin (m+1) =>
   if i=Fin.last m then (u (Fin.last m) - ∑ j:Fin m,d j*u j.castSucc)/e
   else u i)
  have q7:f u=S w:=rfl
  have k1:S w=∑ j:Fin m,(w j.castSucc)•S (Zj j.castSucc) +
   (w (Fin.last m))•S (Zj (Fin.last m)):=by
   have hw:w=∑ j:Fin m,(w j.castSucc)•Zj j.castSucc +
    (w (Fin.last m))•Zj (Fin.last m):=by
    ext i;simp only[PiLp.add_apply,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,Zj];refine Fin.lastCases ?_ (fun j=>?_) i
    · have h0:∑ r:Fin m,w r.castSucc*(EuclideanSpace.single r.castSucc (1:Z)) (Fin.last m)=0 :=
       Finset.sum_eq_zero fun r _ => by simp[Fin.castSucc_ne_last r]
      simp[h0]
    · simp[Fin.castSucc_ne_last j,Pi.single_apply]
   have:=congrArg S hw;simpa[map_add,map_sum,map_smul] using this
  rw[q7];ext i;change (if i=Fin.last m then fderiv Z g b (S w) else S (S w) i)=u i
  split_ifs with hi
  · subst hi;rw[k1,map_add,map_sum];simp only[map_smul,smul_eq_mul]
    have h1:∑ j:Fin m,w j.castSucc*fderiv Z g b (S (Zj j.castSucc)) =
     ∑ j:Fin m,d j*u j.castSucc :=
     Finset.sum_congr rfl fun j _ => by simp[w,d,Fin.castSucc_ne_last j,mul_comm]
    have h2:w (Fin.last m)*fderiv Z g b (S (Zj (Fin.last m))) =
     u (Fin.last m) - ∑ j:Fin m,d j*u j.castSucc:=by
     have g5:w (Fin.last m)=(u (Fin.last m) - ∑ j:Fin m,d j*u j.castSucc)/e:=by simp[w]
     rw[g5];exact div_mul_cancel₀ _ s
    rw[h1,h2];ring
  · have u7:S (S w)=w:=S.left_inv w;rw[u7];simp[w,hi]
 let h9:AS (m+1) ≃L[Z] ES (Fin (m+1)):=(LinearEquiv.ofLinearMap n f (LinearMap.ext k9) (LinearMap.ext g4)).toContinuousLinearEquiv
 have k4:HF Ψ (h9:AS (m+1) →L[Z] ES (Fin (m+1))) b:=by
  rw[k2];have g6:HF g (fderiv Z g b) b:=(hg_an b l).differentiableAt.hasFDerivAt
  have q3:HF (fun x=>∑ j:Fin m,(S (x - b) j.castSucc)•Zj j.castSucc)
   (∑ j:Fin m,((EP j.castSucc).comp S.toContinuousLinearEquiv.toContinuousLinearMap).smulRight (Zj j.castSucc)) b:=by
   refine HasFDerivAt.fun_sum fun j _ => ?_
   have h1:HF (fun x=>(S (x - b)) j.castSucc)
    ((EP j.castSucc).comp S.toContinuousLinearEquiv.toContinuousLinearMap) b:=by
    have u2:HF (fun x:AS (m+1)=>x - b) (ContinuousLinearMap.id Z _) b:=(hasFDerivAt_id b).sub_const b
    have hc:=((EP j.castSucc).comp S.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt.comp b u2;rw[ContinuousLinearMap.comp_id] at hc;exact hc
   exact h1.smul_const (Zj j.castSucc)
  have u3:=q3.fun_add (g6.smul_const (Zj (Fin.last m)))
  have q8:(h9:AS (m+1) →L[Z] ES (Fin (m+1)))=(∑ j:Fin m,((EP j.castSucc).comp S.toContinuousLinearEquiv.toContinuousLinearMap).smulRight (Zj j.castSucc)) +
   (fderiv Z g b).smulRight (Zj (Fin.last m)):=by
   refine ContinuousLinearMap.ext fun v=>?_
   ext i;change (n v) i=_;simp only[n,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp,FunLike.coe_add,Pi.add_apply,ContinuousLinearMap.coe_sum',Finset.sum_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Zj];refine Fin.lastCases ?_ (fun j=>?_) i
   · have h0:∑ r:Fin m,(S v) r.castSucc*(EuclideanSpace.single r.castSucc (1:Z)) (Fin.last m)=0 :=
      Finset.sum_eq_zero fun r _ => by simp[Fin.castSucc_ne_last r]
     simp[h0]
   · simp[Fin.castSucc_ne_last j,Pi.single_apply]
  rw[q8];exact u3
 rcases Za (h6 b l) k4 with
  ⟨Φ₀,V,hV_open,h0_V,hΦ₀_anV,hΦ₀_zero_raw,_,hright_V,hleft_ev⟩
 have g1:(0:ES (Fin (m+1)))∈V:=by rwa[p] at h0_V
 have hΦ₀_zero:Φ₀ 0=b:=by rwa[p] at hΦ₀_zero_raw
 have q4:∀ᶠ x in nhds b,fderiv Z g x≠0:=(hg_an b l).fderiv.continuousAt.eventually_ne k6;have g7:∀ᶠ x in nhds b,x∈U/\fderiv Z g x≠0/\Φ₀ (Ψ x)=x:=Eventually.and (g8.mem_nhds l) (q4.and hleft_ev)
 rcases mem_nhds_iff.1 g7 with
  ⟨W₀,hW₀_sub,hW₀_open,hx₀_W₀⟩
 have h8:CT Φ₀ 0:=(hΦ₀_anV 0 g1).continuousAt
 have q9:V∩Φ₀ ⁻¹' W₀∈nhds (0:ES (Fin (m+1))):=inter_mem (hV_open.mem_nhds g1) (h8.preimage_mem_nhds (by rw[hΦ₀_zero];exact hW₀_open.mem_nhds hx₀_W₀))
 rcases Metric.mem_nhds_iff.1 q9 with⟨ρ,g9,k7⟩;let R:Z:=ρ/sqrt (m+1:ℕ)
 have k5:0 < R:=div_pos g9 (sqrt_pos.2 (by positivity))
 have k:Zl R⊆V∩Φ₀ ⁻¹' W₀:=(ZD (m:=m+1) (Nat.succ_pos m)).trans k7;let W:Set (AS (m+1)):=W₀∩Ψ ⁻¹' (Zl R);have q:W⊆U:=fun x hx=>(hW₀_sub hx.1).1
 have h4:CO Ψ W₀:=(h6.continuousOn).mono fun x hx=>(hW₀_sub hx).1
 have hW_open:IsOpen W:=h4.isOpen_inter_preimage hW₀_open (Zs R)
 have hx₀_W:b∈W:=⟨hx₀_W₀,by rw[mem_preimage,p];intro i;simpa using k5⟩
 refine⟨⟨R,k5,W,hW_open,hx₀_W,g,hg_an.mono q,fun x hx=>(hW₀_sub hx.1).2.1,
  fun x hx=>by have u8:x∈U:=q hx;have h:=Set.ext_iff.1 h7 x;simpa[u8] using h,
  Φ₀,Ψ,
  hΦ₀_anV.mono (fun y hy=>(k hy).1),
  h6.mono q,
  hΦ₀_zero,
  fun y hy=>⟨(k hy).2,by
   rw[mem_preimage,hright_V y (k hy).1];exact hy⟩,
  fun x hx=>hx.2,
  fun y hy=>hright_V y (k hy).1,
  fun x hx=>(hW₀_sub hx.1).2.2,
  fun y hy=>by
   have h1:=congrArg (fun z:ES (Fin (m+1))=>z (Fin.last m)) (hright_V y (k hy).1)
   simpa[Ψ] using h1⟩⟩
lemma Xb {m:ℕ} {D:Set (AS (m+1))}
 {x₁ x₂:AS (m+1)}
 (a:Y9 D x₁) (d:Y9 D x₂)
 {p q:AS (m+1)} (hp:p ∉ frontier D) (hq:q ∉ frontier D)
 (h4:∀ t∈Icc (0:Z) 1,(1 - t)•p+t•q∈a.W)
 (q6:∀ t∈Icc (0:Z) 1,(1 - t)•p+t•q∈d.W) :
 a.g p*a.g q < 0<->d.g p*d.g q < 0:=by
 let V:Set (ES (Fin (m+1))):=Zl a.R∩a.Φ₀ ⁻¹' d.W;have k3:IsOpen V:=a.hΦ₀_an.continuousOn.isOpen_inter_preimage (Zs a.R) d.hW_open;let F:ES (Fin (m+1))->Z:=fun y=>d.g (a.Φ₀ y)
 have h9:AO F V:=fun y hy=>(d.hg_an (a.Φ₀ y) hy.2).comp (a.hΦ₀_an y hy.1)
 have e:∀ y∈V,F y=0<->y (Fin.last m)=0:=fun y hy=>by have h1:F y=0<->a.Φ₀ y∈frontier D:=(d.hg_zero_iff (a.Φ₀ y) hy.2).symm;have h2:a.Φ₀ y∈frontier D<->a.g (a.Φ₀ y)=0:=a.hg_zero_iff (a.Φ₀ y) (a.hΦ₀_maps hy.1);rw[h1,h2,a.hg_comp y hy.1]
 let c:ES (Fin (m+1))->Z:=fun y=>if y (Fin.last m)=0 then ZE (Fin.last m) F y else F y/y (Fin.last m)
 have g0:∀ y∈V,F y=c y*y (Fin.last m):=fun y hy=>by
  dsimp[c]
  split_ifs with h0
  · rw[h0,mul_zero];exact(e y hy).2 h0
  · exact(div_mul_cancel₀ _ h0).symm
 have v2:∀ y∈V,c y≠0:=by
  intro y hy;dsimp[c]
  split_ifs with h0
  ·
   intro hj
   have q7:∀ j:Fin m,ZE j.castSucc F y=0:=by
    intro j;have q8:DA F y:=(h9 y hy).differentiableAt;rw[ZG q8 j.castSucc]
    have g1:(fun t:Z=>F (y+t•Zj j.castSucc)) =ᶠ[nhds (0:Z)] fun _ => (0:Z):=by
     have h5:Continuous (fun t:Z=>y+t•Zj j.castSucc):=continuous_const.add (continuous_id.smul continuous_const)
     have hb:(fun t:Z=>y+t•Zj j.castSucc) ⁻¹' V∈nhds (0:Z):=h5.continuousAt.preimage_mem_nhds (by simpa using k3.mem_nhds hy)
     filter_upwards[hb] with t ht
     refine(e _ ht).2 ?_
     simp[Zj,PiLp.add_apply,PiLp.smul_apply,Pi.single_apply,Fin.castSucc_ne_last j,h0]
    rw[g1.deriv_eq,deriv_const]
   have g4:fderiv Z F y=0:=by
    ext v
    have hc:v=(∑ j:Fin m,v j.castSucc•Zj j.castSucc) +
     v (Fin.last m)•Zj (Fin.last m):=by
     ext i;simp only[PiLp.add_apply,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,Zj];refine Fin.lastCases ?_ (fun j=>?_) i
     · have v3:∑ r:Fin m,v r.castSucc*(EuclideanSpace.single r.castSucc (1:Z)) (Fin.last m)=0 :=
        Finset.sum_eq_zero fun r _ => by simp[Fin.castSucc_ne_last r]
       simp[v3]
     · simp[Fin.castSucc_ne_last j,Pi.single_apply]
    rw[hc,map_add,map_sum];simp only[map_smul,smul_eq_mul,zero_apply]
    have h1:∑ j:Fin m,v j.castSucc*fderiv Z F y (Zj j.castSucc)=0:=Finset.sum_eq_zero fun j _ => by rw[show fderiv Z F y (Zj j.castSucc)=ZE j.castSucc F y from rfl,q7 j,mul_zero]
    have h2:v (Fin.last m)*fderiv Z F y (Zj (Fin.last m))=0:=by rw[show fderiv Z F y (Zj (Fin.last m))=ZE (Fin.last m) F y from rfl,hj,mul_zero]
    rw[h1,h2,add_zero]
   apply d.hg_deriv_ne (a.Φ₀ y) hy.2
   have g5:(fderiv Z a.Φ₀ y).comp (fderiv Z a.Ψ₀ (a.Φ₀ y))=ContinuousLinearMap.id Z _ := by
    have v4:DA a.Φ₀ y:=(a.hΦ₀_an y hy.1).differentiableAt;have v5:DA a.Ψ₀ (a.Φ₀ y):=(a.hΨ₀_an (a.Φ₀ y) (a.hΦ₀_maps hy.1)).differentiableAt
    have g1:(a.Φ₀ ∘ a.Ψ₀) =ᶠ[nhds (a.Φ₀ y)] id:=by
     filter_upwards[a.hW_open.mem_nhds (a.hΦ₀_maps hy.1)] with z hz
     exact a.hright z hz
    have q9:HF a.Φ₀ (fderiv Z a.Φ₀ y) (a.Ψ₀ (a.Φ₀ y)):=by rw[a.hleft y hy.1];exact v4.hasFDerivAt
    have h1:=(q9.comp (a.Φ₀ y) v5.hasFDerivAt).fderiv
    have h2:fderiv Z (a.Φ₀ ∘ a.Ψ₀) (a.Φ₀ y)=ContinuousLinearMap.id Z _ := by rw[g1.fderiv_eq,fderiv_id]
    rw[h1] at h2;exact h2
   have u0:fderiv Z F y=(fderiv Z d.g (a.Φ₀ y)).comp (fderiv Z a.Φ₀ y):=((d.hg_an (a.Φ₀ y) hy.2).differentiableAt.hasFDerivAt.comp y (a.hΦ₀_an y hy.1).differentiableAt.hasFDerivAt).fderiv;ext w
   have hw:w=fderiv Z a.Φ₀ y (fderiv Z a.Ψ₀ (a.Φ₀ y) w):=by
    have:=congrArg (fun L:AS (m+1) →L[Z] AS (m+1)=>L w) g5
    simpa using this.symm
   rw[hw];change (fderiv Z d.g (a.Φ₀ y)).comp (fderiv Z a.Φ₀ y) (fderiv Z a.Ψ₀ (a.Φ₀ y) w)=0;rw[← u0,g4];rfl
  · exact div_ne_zero (fun hF0=>h0 ((e y hy).1 hF0)) h0
 have q3:CO c V:=by
  intro y hy
  by_cases h0:y (Fin.last m)=0
  ·
   rcases Metric.isOpen_iff.1 k3 y hy with⟨r,hr,h3⟩
   have g6:CT (ZE (Fin.last m) F) y:=by let ev:(ES (Fin (m+1)) →L[Z] Z) →L[Z] Z:=C1 (Zj (Fin.last m));exact ev.continuous.continuousAt.comp (h9 y hy).fderiv.continuousAt
   rw[ContinuousWithinAt,Metric.tendsto_nhds];intro ε ho;rcases Metric.tendsto_nhds.1 g6.tendsto ε ho with hmem_pd;rcases Metric.mem_nhds_iff.1 hmem_pd with⟨δ,hk,h7⟩;let ρ:Z:=min (r/2) (δ/2)
   have q4:0 < ρ:=lt_min (by positivity) (by positivity)
   filter_upwards[nhdsWithin_le_nhds (Metric.ball_mem_nhds y q4)] with z hz
   have k4:dist z y < ρ:=Metric.mem_ball.1 hz
   have ka:z∈V:=h3 (Metric.mem_ball.2 (k4.trans_le ((min_le_left _ _).trans (by linarith))))
   have he:c y=ZE (Fin.last m) F y:=by simp[c,h0]
   rw[he]
   by_cases q1:z (Fin.last m)=0
   · have g7:c z=ZE (Fin.last m) F z:=by simp[c,q1]
     rw[g7]
     exact h7 (Metric.mem_ball.2 (k4.trans_le ((min_le_right _ _).trans (by linarith))))
   ·
    let b:ES (Fin (m+1)):=z - (z (Fin.last m))•Zj (Fin.last m)
    have f:∀ s∈uIcc (0:Z) (z (Fin.last m)),
     dist (b+s•Zj (Fin.last m)) y < min r δ:=by
     intro s hs
     have u1:(b+s•Zj (Fin.last m)) - y =
      (z - y)+(s - z (Fin.last m))•Zj (Fin.last m):=by
      dsimp[b];ext i;simp[Zj,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,PiLp.single_apply]
      split_ifs <;> ring
     have hx : |s - z (Fin.last m)| <= |z (Fin.last m)| := by
      rcases le_total 0 (z (Fin.last m)) with hge | hle
      · rw[uIcc_of_le hge] at hs
        rw[abs_of_nonpos (by linarith[hs.2]),abs_of_nonneg hge];linarith[hs.1]
      · rw[uIcc_of_ge hle] at hs
        rw[abs_of_nonneg (by linarith[hs.1]),abs_of_nonpos hle];linarith[hs.2]
     have hl : |z (Fin.last m)| <= dist z y:=by
      have u2:z (Fin.last m)=(z - y) (Fin.last m):=by simp[PiLp.sub_apply,h0]
      rw[u2,dist_eq_norm];simpa[norm_eq_abs] using PiLp.norm_apply_le (z - y) (Fin.last m)
     calc dist (b+s•Zj (Fin.last m)) y
      _ = ‖(z - y)+(s - z (Fin.last m))•Zj (Fin.last m)‖:=by rw[dist_eq_norm,u1]
      _ ≤ ‖z - y‖+‖(s - z (Fin.last m))•Zj (Fin.last m)‖:=norm_add_le _ _
      _ = dist z y + |s - z (Fin.last m)| := by rw[dist_eq_norm,norm_smul,norm_eq_abs,show ‖Zj (m:=m+1) (Fin.last m)‖=1 by simp[Zj],mul_one]
      _ ≤ 2*dist z y:=by linarith
      _ < 2*ρ:=by linarith
      _ ≤ min r δ:=by
       refine le_min ?_ ?_
       · linarith[min_le_left (r/2) (δ/2)]
       · linarith[min_le_right (r/2) (δ/2)]
    let x:Z->Z:=fun s=>F (b+s•Zj (Fin.last m))
    have u3:x 0=0:=by
     have q5:b∈V:=h3 (Metric.mem_ball.2 (by
      have:=f 0 left_mem_uIcc;simpa using this.trans_le (min_le_left r δ)))
     have k6:b (Fin.last m)=0:=by simp[b,Zj,PiLp.sub_apply,PiLp.smul_apply]
     simpa[x] using (e b q5).2 k6
    have q2:x (z (Fin.last m))=F z:=by dsimp[x,b];congr 1;simp
    have k:∀ s∈uIcc (0:Z) (z (Fin.last m)),
     HasDerivAt x (ZE (Fin.last m) F (b+s•Zj (Fin.last m))) s:=by
     intro s hs;have v6:b+s•Zj (Fin.last m)∈V:=h3 (Metric.mem_ball.2 ((f s hs).trans_le (min_le_left r δ)));have q8:DA F (b+s•Zj (Fin.last m)):=(h9 _ v6).differentiableAt
     have v7:HasDerivAt (fun u:Z=>b+u•Zj (Fin.last m)) (Zj (Fin.last m)) s:=by simpa using ((hasDerivAt_id s).smul_const (Zj (Fin.last m))).const_add b
     exact HasFDerivAt.comp_hasDerivAt (l:=F) s q8.hasFDerivAt v7
    have g7:c z=F z/z (Fin.last m):=by simp[c,q1]
    rw[g7]
    rcases lt_or_gt_of_ne q1 with hneg | hpos
    · have h5:CO x (Icc (z (Fin.last m)) 0):=fun s hs =>
       (k s (by rwa[uIcc_of_ge hneg.le])).continuousAt.continuousWithinAt
      have k7:∀ s∈Ioo (z (Fin.last m)) 0,
       HasDerivAt x (ZE (Fin.last m) F (b+s•Zj (Fin.last m))) s:=fun s hs =>
       k s (by rw[uIcc_of_ge hneg.le];exact Ioo_subset_Icc_self hs)
      rcases exists_hasDerivAt_eq_slope x _ hneg h5 k7 with⟨θ,u9,k1⟩
      have g8:F z/z (Fin.last m)=ZE (Fin.last m) F (b+θ•Zj (Fin.last m)):=by
       rw[← q2]
       have:x (z (Fin.last m))/z (Fin.last m)=(x 0 - x (z (Fin.last m)))/(0 - z (Fin.last m)):=by rw[u3];field_simp[q1];ring
       rw[this,← k1]
      rw[g8]
      exact h7 (Metric.mem_ball.2 ((f θ (by rw[uIcc_of_ge hneg.le];exact Ioo_subset_Icc_self u9)).trans_le (min_le_right r δ)))
    · have h5:CO x (Icc 0 (z (Fin.last m))):=fun s hs =>
       (k s (by rwa[uIcc_of_le hpos.le])).continuousAt.continuousWithinAt
      have k7:∀ s∈Ioo 0 (z (Fin.last m)),
       HasDerivAt x (ZE (Fin.last m) F (b+s•Zj (Fin.last m))) s:=fun s hs =>
       k s (by rw[uIcc_of_le hpos.le];exact Ioo_subset_Icc_self hs)
      rcases exists_hasDerivAt_eq_slope x _ hpos h5 k7 with⟨θ,u9,k1⟩
      have g8:F z/z (Fin.last m)=ZE (Fin.last m) F (b+θ•Zj (Fin.last m)):=by
       rw[← q2]
       have:x (z (Fin.last m))/z (Fin.last m)=(x (z (Fin.last m)) - x 0)/(z (Fin.last m) - 0):=by rw[u3,sub_zero,sub_zero]
       rw[this,← k1]
      rw[g8]
      exact h7 (Metric.mem_ball.2 ((f θ (by rw[uIcc_of_le hpos.le];exact Ioo_subset_Icc_self u9)).trans_le (min_le_right r δ)))
  ·
   have g1:c =ᶠ[nhds y] fun z=>F z/z (Fin.last m):=by
    have g9:{z:ES (Fin (m+1)) | z (Fin.last m)≠0}∈nhds y:=(isOpen_ne.preimage (EuclideanSpace.proj (Fin.last m)).continuous).mem_nhds h0
    filter_upwards[g9] with z hz
    simp[c,hz]
   have g2:CT (fun z:ES (Fin (m+1))=>F z/z (Fin.last m)) y:=(h9 y hy).continuousAt.div (EuclideanSpace.proj (Fin.last m)).continuous.continuousAt h0
   exact(g2.congr g1.symm).continuousWithinAt
 let γ:Z->AS (m+1):=fun t=>(1 - t)•p+t•q
 let h:Z->Z:=fun t=>c (a.Ψ₀ (γ t))
 have n:MapsTo (fun t=>a.Ψ₀ (γ t)) (Icc 0 1) V:=fun t ht=>by
  have h1:=h4 t ht;have h2:=q6 t ht
  exact⟨a.hΨ₀_maps h1,by rwa[mem_preimage,a.hright _ h1]⟩
 have k5:CO h (Icc 0 1):=q3.comp (a.hΨ₀_an.continuousOn.comp (((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)).continuousOn h4) n;have k0:∀ t∈Icc (0:Z) 1,h t≠0:=fun t ht=>v2 _ (n ht)
 have g3:0 < h 0*h 1:=by
  by_contra hle
  push Not at hle;have hf:h 0≠0:=k0 0 (left_mem_Icc.2 zero_le_one);have hg:h 1≠0:=k0 1 (right_mem_Icc.2 zero_le_one);have hn:h 0*h 1 < 0:=lt_of_le_of_ne hle (mul_ne_zero hf hg)
  rcases mul_neg_iff.1 hn with⟨hu,hv⟩ | ⟨h0n,h1p⟩
  · have q0:(0:Z)∈Icc (h 1) (h 0):=⟨hv.le,hu.le⟩;rcases intermediate_value_Icc' zero_le_one k5 q0 with⟨t,ht,v0⟩;exact k0 t ht v0
  · have q0:(0:Z)∈Icc (h 0) (h 1):=⟨h0n.le,h1p.le⟩;rcases intermediate_value_Icc zero_le_one k5 q0 with⟨t,ht,v0⟩;exact k0 t ht v0
 have v8:d.g p=h 0*a.g p:=by
  have u4:p∈a.W:=by simpa[γ] using h4 0 (left_mem_Icc.2 zero_le_one)
  have u5:γ 0=p:=by simp[γ]
  have hh:a.Ψ₀ p∈V:=by simpa[u5] using n (left_mem_Icc.2 zero_le_one)
  have hm:=g0 (a.Ψ₀ p) hh;dsimp[F] at hm;rw[a.hright p u4] at hm
  have k8:(a.Ψ₀ p) (Fin.last m)=a.g p:=by have h1:=a.hg_comp (a.Ψ₀ p) (a.hΨ₀_maps u4);rw[a.hright p u4] at h1;exact h1.symm
  rw[k8] at hm;simpa[h,u5] using hm
 have v9:d.g q=h 1*a.g q:=by
  have u6:q∈a.W:=by simpa[γ] using h4 1 (right_mem_Icc.2 zero_le_one)
  have u7:γ 1=q:=by simp[γ]
  have hi:a.Ψ₀ q∈V:=by simpa[u7] using n (right_mem_Icc.2 zero_le_one)
  have hm:=g0 (a.Ψ₀ q) hi;dsimp[F] at hm;rw[a.hright q u6] at hm
  have k8:(a.Ψ₀ q) (Fin.last m)=a.g q:=by have h1:=a.hg_comp (a.Ψ₀ q) (a.hΨ₀_maps u6);rw[a.hright q u6] at h1;exact h1.symm
  rw[k8] at hm;simpa[h,u7] using hm
 have ha:d.g p*d.g q=(h 0*h 1)*(a.g p*a.g q):=by rw[v8,v9];ring
 rw[ha];exact⟨fun hneg=>mul_neg_of_pos_of_neg g3 hneg,fun hneg=>(mul_neg_iff.1 hneg).elim (fun h1=>h1.2) (fun h2=>absurd g3 (not_lt.2 h2.1.le))⟩
def Xc:∀ {n:ℕ},(Fin n->Bool)->Bool
 | 0,_ => false
 | _ + 1,f=>xor (Xc (fun i=>f i.castSucc)) (f (Fin.last _))
lemma Xd {n:ℕ}:Xc (fun _ : Fin n=>false)=false:=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp[Xc,ih]
lemma Xe {α:Type*} (e:α->α->Bool) (l:∀ u v,e u v=e v u) :
 ∀(M N:ℕ) (P:Fin (M+1)->Fin (N+1)->α),
  (∀(i:Fin M) (j:Fin N),
   xor (xor (e (P i.castSucc j.castSucc) (P i.castSucc j.succ))
    (e (P i.castSucc j.succ) (P i.succ j.succ)))
    (xor (e (P i.succ j.succ) (P i.succ j.castSucc)) (e (P i.succ j.castSucc) (P i.castSucc j.castSucc)))=false) →
  xor (xor (Xc fun j:Fin N=>e (P 0 j.castSucc) (P 0 j.succ))
   (Xc fun j:Fin N=>e (P (Fin.last M) j.castSucc) (P (Fin.last M) j.succ)))
   (xor (Xc fun i:Fin M=>e (P i.castSucc 0) (P i.succ 0)) (Xc fun i:Fin M=>e (P i.castSucc (Fin.last N)) (P i.succ (Fin.last N))))=false:=by
 have p:∀(N:ℕ) (u v:Fin (N+1)->α),(∀ j:Fin N,xor (xor (e (u j.castSucc) (u j.succ)) (e (u j.succ) (v j.succ))) (xor (e (v j.succ) (v j.castSucc)) (e (v j.castSucc) (u j.castSucc)))=false) →
  xor (xor (Xc fun j:Fin N=>e (u j.castSucc) (u j.succ))
   (Xc fun j:Fin N=>e (v j.castSucc) (v j.succ)))
   (xor (e (u 0) (v 0)) (e (u (Fin.last N)) (v (Fin.last N))))=false:=by
  intro N
  induction N with
  | zero =>
   intro u v _;simp only[Xc,Fin.last_zero]
   cases e (u 0) (v 0) <;> rfl
  | succ N ih =>
   intro u v c;have d:=ih (fun j=>u j.castSucc) (fun j=>v j.castSucc) (fun j=>c j.castSucc)
   have k:=c (Fin.last N);rw[l (v (Fin.last N).succ) (v (Fin.last N).castSucc),l (v (Fin.last N).castSucc) (u (Fin.last N).castSucc)] at k;simp only[Xc];have f:(0:Fin (N+1)).castSucc=0:=rfl;have n:(Fin.last N).castSucc=(Fin.last N:Fin (N+1)).castSucc:=rfl;have a:(Fin.last N).succ=Fin.last (N+1):=Fin.succ_last N;rw[a] at k;rw[f] at d
   simp_rw [Fin.succ_castSucc] at d ⊢
   have b:∀(B T b_last t_last L Mid R:Bool),((B ^^ T) ^^ (L ^^ Mid))=false->((b_last ^^ R) ^^ (t_last ^^ Mid))=false->(((B ^^ b_last) ^^ (T ^^ t_last)) ^^ (L ^^ R))=false:=by decide
   exact b _ _ _ _ _ _ _ d k
 intro M
 induction M with
 | zero =>
  intro N P _;simp only[Xc,Fin.last_zero]
  cases Xc (fun j:Fin N=>e (P 0 j.castSucc) (P 0 j.succ)) <;> rfl
 | succ M ih =>
  intro N P c;have d:=ih N (fun i=>P i.castSucc) (fun i j=>c i.castSucc j)
  have m:=p N (P (Fin.last M).castSucc) (P (Fin.last M).succ) (fun j=>c (Fin.last M) j)
  have a:(Fin.last M).succ=Fin.last (M+1):=Fin.succ_last M;rw[a] at m;simp only[Xc];have f:(0:Fin (M+1)).castSucc=0:=rfl;rw[f] at d;rw[a]
  simp_rw [Fin.succ_castSucc] at d ⊢
  have b:∀(B Mid T L R l_top r_top:Bool),((B ^^ Mid) ^^ (L ^^ R))=false->((Mid ^^ T) ^^ (l_top ^^ r_top))=false->((B ^^ T) ^^ ((L ^^ l_top) ^^ (R ^^ r_top)))=false:=by decide
  exact b _ _ _ _ _ _ _ d m
lemma Xf {m:ℕ} {D:Set (AS (m+1))} (c:IsOpen D) (z:AS (m+1)) {r:Z} (e:0 < r) :
 ∃ w∈Metric.ball z r,w ∉ frontier D:=by
 by_contra h
 push Not at h;have d:z∈closure D:=(h z (Metric.mem_ball_self e)).1;rcases Metric.mem_closure_iff.1 d r e with⟨w,f,i⟩
 have b:w∈Metric.ball z r:=Metric.mem_ball.2 (by rwa[dist_comm])
 have a:w ∉ interior D:=(h w b).2;rw[c.interior_eq] at a;exact a f
lemma Xg {m:ℕ} {D:Set (AS (m+1))}
 (c:IsOpen D) (d:IsConnected D):IsPathConnected D:=by
 rcases d.nonempty with⟨f,b⟩;refine⟨f,b,fun y hy=>?_⟩
 let S:Set (AS (m+1)):={z∈D | JoinedIn D f z}
 have k:IsOpen S:=by
  rw[Metric.isOpen_iff];intro z ⟨j,v⟩;rcases Metric.isOpen_iff.1 c z j with⟨r,i,a⟩;refine⟨r,i,fun w hw=>⟨a hw,v.trans ?_⟩⟩
  exact((convex_ball z r).isPathConnected ⟨z,Metric.mem_ball_self i⟩).joinedIn z (Metric.mem_ball_self i) w hw |>.mono a
 have l:IsOpen (D \ S):=by
  rw[Metric.isOpen_iff];intro z ⟨j,p⟩;rcases Metric.isOpen_iff.1 c z j with⟨r,i,a⟩;refine⟨r,i,fun w hw=>⟨a hw,fun hwS=>p ⟨j,hwS.2.trans ?_⟩⟩⟩
  exact((convex_ball z r).isPathConnected ⟨z,Metric.mem_ball_self i⟩).joinedIn w hw z (Metric.mem_ball_self i) |>.mono a
 have q:D⊆S∪(D \ S):=fun z hz=>by
  by_cases h:z∈S
  · exact Or.inl h
  · exact Or.inr ⟨hz,h⟩
 have h2:Disjoint S (D \ S):=disjoint_sdiff_self_right;have n:f∈S:=⟨b,JoinedIn.refl b⟩
 have e:¬ (D∩(D \ S)).Nonempty:=by intro x;have s:=d.isPreconnected S (D \ S) k l q ⟨f,b,n⟩ x;rcases s with⟨z,_,h0,h1⟩;exact h1.2 h0
 have u:y∈S:=by
  by_contra hynotS
  exact e ⟨y,hy,hy,hynotS⟩
 exact u.2
lemma Xh {m:ℕ} {D:Set (AS (m+1))} (h4:IsOpen D) (kz:IsConnected D) (ka:Bornology.IsBounded D) (hB:RealAnalyticBoundary D) {u6:AS (m+1)} (qg:u6∈frontier D) (n:Y9 D u6) :
 ¬ (n.Φ₀ '' Zn n.R⊆D/\n.Φ₀ '' (YT '' Zn n.R)⊆D):=by
 classical
 rintro ⟨go,gp⟩;have u9:IK (frontier D):=Metric.isCompact_of_isClosed_isBounded isClosed_frontier (ka.closure.subset frontier_subset_closure)
 have k6:∀ x∈frontier D,∃(c:Y9 D x) (r:Z),
  0 < r/\Metric.ball x r⊆c.W:=by
  intro x hx;rcases Xa hB hx with⟨c⟩;rcases Metric.isOpen_iff.1 c.hW_open x c.hx₀_W with⟨r,hr,qx⟩;exact⟨c,r,hr,qx⟩
 rcases Metric.isOpen_iff.1 n.hW_open u6 n.hx₀_W with⟨qy,kq,ki⟩;let kj:∀ x:frontier D,Z:=fun x=>(Classical.choose_spec (k6 x.1 x.2)).choose
 have q6:∀ x:frontier D,0 < kj x:=fun x=>(Classical.choose_spec (Classical.choose_spec (k6 x.1 x.2))).1
 have qn:frontier D⊆⋃ x:frontier D,Metric.ball x.1 (kj x):=fun x hx=>mem_iUnion.2 ⟨⟨x,hx⟩,Metric.mem_ball_self (q6 ⟨x,hx⟩)⟩
 rcases u9.elim_finite_subcover (fun x:frontier D=>Metric.ball x.1 (kj x)) (fun _ => Metric.isOpen_ball) qn with⟨T,hT_cov⟩
 let ι:=Option T
 let v8:ι->AS (m+1):=fun k=>match k with | none=>u6 | some x=>x.1.1
 let uj:∀ k:ι,v8 k∈frontier D:=fun k=>match k with | none=>qg | some x=>x.1.2
 let ch:∀ k:ι,Y9 D (v8 k):=fun k =>
  match k with | none=>n | some x=>Classical.choose (k6 x.1.1 x.1.2)
 let v9:ι->Z:=fun k=>match k with | none=>qy | some x=>kj x.1
 have gt:∀ k:ι,0 < v9 k:=fun k=>match k with | none=>kq | some x=>q6 x.1
 have k0:∀ k:ι,Metric.ball (v8 k) (v9 k)⊆(ch k).W:=fun k =>
  match k with
  | none=>ki
  | some x=>(Classical.choose_spec (Classical.choose_spec (k6 x.1.1 x.1.2))).2
 let B:ι->Set (AS (m+1)):=fun k=>Metric.ball (v8 k) (v9 k)
 have gb:frontier D⊆⋃ k:ι,B k:=fun x hx=>by rcases mem_iUnion₂.1 (hT_cov hx) with⟨y,uh,ui⟩;exact mem_iUnion.2 ⟨some ⟨y,uh⟩,ui⟩
 have q7:CT n.Φ₀ 0:=(n.hΦ₀_an 0 (fun i=>by simpa using n.hR)).continuousAt
 have gu:n.Φ₀ ⁻¹' B none∈nhds (0:ES (Fin (m+1))):=q7.preimage_mem_nhds (by rw[n.hΦ₀_zero];exact Metric.ball_mem_nhds u6 kq)
 rcases Metric.mem_nhds_iff.1 gu with⟨kr,qk,hl⟩;let ε:Z:=min (n.R/2) (kr/2)
 have z:0 < ε:=lt_min (by linarith[n.hR]) (by positivity)
 have hc:ε < n.R:=(min_le_left _ _).trans_lt (by linarith[n.hR])
 have gc:ε < kr:=(min_le_right _ _).trans_lt (by linarith)
 have k7:∀ s:Z,|s| <= ε->s•Zj (m:=m+1) (Fin.last m)∈Zl n.R:=by
  intro s hs i;simp only[Zj,PiLp.smul_apply,smul_eq_mul,EuclideanSpace.single_apply]
  split_ifs
  · rw[mul_one];exact hs.trans_lt hc
  · rw[mul_zero,abs_zero];exact n.hR
 have ks:∀ s:Z,|s| <= ε->n.Φ₀ (s•Zj (m:=m+1) (Fin.last m))∈B none:=by
  intro s hs;apply hl
  rw[Metric.mem_ball,dist_zero_right,norm_smul,norm_eq_abs,
   show ‖Zj (m:=m+1) (Fin.last m)‖=1 by simp[Zj],mul_one]
  exact hs.trans_lt gc
 let g6:AS (m+1):=n.Φ₀ (ε•Zj (Fin.last m));let q8:AS (m+1):=n.Φ₀ ((-ε)•Zj (Fin.last m))
 have kt:g6∈D:=by
  apply go;refine⟨ε•Zj (Fin.last m),⟨fun j=>?_,?_,?_⟩,rfl⟩
  · simp[Zj,PiLp.smul_apply,EuclideanSpace.single_apply,Fin.castSucc_ne_last j,n.hR]
  · simpa[Zj,PiLp.smul_apply] using z
  · simpa[Zj,PiLp.smul_apply] using hc
 have ku:q8∈D:=by
  apply gp;refine⟨(-ε)•Zj (Fin.last m),⟨ε•Zj (Fin.last m),⟨fun j=>?_,?_,?_⟩,?_⟩,rfl⟩
  · simp[Zj,PiLp.smul_apply,EuclideanSpace.single_apply,Fin.castSucc_ne_last j,n.hR]
  · simpa[Zj,PiLp.smul_apply] using z
  · simpa[Zj,PiLp.smul_apply] using hc
  · ext i;change (if i=Fin.last m then -(ε•Zj (Fin.last m)) i else (ε•Zj (Fin.last m)) i)=_
    split_ifs with hi
    · subst hi;simp[Zj,PiLp.smul_apply]
    · simp[Zj,PiLp.smul_apply,EuclideanSpace.single_apply,hi]
 have gv:JoinedIn D g6 q8:=(Xg h4 kz).joinedIn g6 kt q8 ku;rcases gv with⟨γ,v7⟩;let h6:Z->unitInterval:=fun u=>⟨max 0 (min 1 u),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
 have v0:Continuous h6:=Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
 let Γ:Z->AS (m+1):=fun t =>
  if t<=(1/2:Z) then γ (h6 (2*t))
  else n.Φ₀ (((4*t - 3)*ε)•Zj (Fin.last m))
 have ke:Γ (1/2)=q8:=by
  simp only[Γ,le_refl,if_true]
  have hm:h6 (2*(1/2:Z))=1:=by ext;norm_num[h6]
  rw[hm,γ.target]
 have kk:Γ 0=g6:=by
  simp only[Γ,show (0:Z)<=1/2 by norm_num,if_true]
  have hm:h6 (2*(0:Z))=0:=by ext;norm_num[h6]
  rw[hm,γ.source]
 have hd:Γ 1=g6:=by
  simp only[Γ,show ¬ (1:Z)<=1/2 by norm_num,if_false]
  have h1:(4*(1:Z) - 3)*ε=ε:=by ring
  rw[h1]
 have q9:CO Γ (Icc 0 1):=by
  have h1:CO (fun t:Z=>γ (h6 (2*t))) (Icc 0 (1/2)):=(γ.continuous.comp (v0.comp (continuous_mul_left (2:Z)))).continuousOn
  have h2:CO (fun t:Z=>n.Φ₀ (((4*t - 3)*ε)•Zj (Fin.last m)))
   (Icc (1/2) 1):=by
   refine n.hΦ₀_an.continuousOn.comp ((((continuous_const.mul continuous_id).sub continuous_const).mul continuous_const).smul continuous_const).continuousOn fun t ht=>k7 _ (by rw[abs_le];constructor <;> nlinarith[ht.1,ht.2,z])
  have qo:CO Γ (Icc 0 (1/2)):=h1.congr fun t ht=>by dsimp only[Γ];rw[if_pos ht.2]
  have qp:CO Γ (Icc (1/2) 1) :=
   h2.congr fun t ht=>by
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · rw[ke];dsimp[q8];congr 1
      rw[show (4*(1/2:Z) - 3)*ε=-ε by ring]
    · dsimp only[Γ];rw[if_neg (not_le.2 hgt)]
  have gd:Icc (0:Z) (1/2)∪Icc (1/2) 1=Icc 0 1:=Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
  rw[← gd];exact qo.union_of_isClosed qp isClosed_Icc isClosed_Icc
 rcases ka.subset_closedBall 0 with⟨M_bdd,gq⟩;let k1:AS (m+1):=(max M_bdd 0+2)•Zj 0
 have q4:k1 ∉ closure D:=by
  intro hm;have he:k1∈Metric.closedBall (0:AS (m+1)) M_bdd:=Metric.isClosed_closedBall.closure_subset_iff.2 gq hm;rw[Metric.mem_closedBall,dist_zero_right] at he
  have uk:‖k1‖=max M_bdd 0+2:=by
   dsimp[k1]
   rw[norm_smul,norm_of_nonneg (by linarith[le_max_right M_bdd 0]),
    show ‖Zj (m:=m+1) 0‖=1 by simp[Zj],mul_one]
  linarith[le_max_left M_bdd 0]
 have k4:k1 ∉ frontier D:=fun h=>q4 h.1
 let H:Z × Z->AS (m+1):=fun p=>(1 - p.1)•Γ p.2+p.1•k1
 let sq:Set (Z × Z):=Icc (0:Z) 1 ×ˢ Icc (0:Z) 1;have u0:IK sq:=isCompact_Icc.prod isCompact_Icc;have v6:CO H sq:=(((continuous_const.sub continuous_fst).continuousOn.smul (q9.comp continuous_snd.continuousOn (fun p hp=>hp.2))).add (continuous_fst.continuousOn.smul continuousOn_const))
 let u1:=Option ι
 let hn:u1->Set (AS (m+1)):=fun o =>
  match o with | none=>(frontier D)ᶜ | some k=>B k
 have ho:∀ o:u1,IsOpen (hn o):=fun o =>
  match o with | none=>isClosed_frontier.isOpen_compl | some _ => Metric.isOpen_ball
 have hf:H '' sq⊆⋃ o:u1,hn o:=fun x _ => by
  by_cases hx:x∈frontier D
  · rcases mem_iUnion.1 (gb hx) with⟨k,hk⟩;exact mem_iUnion.2 ⟨some k,hk⟩
  · exact mem_iUnion.2 ⟨none,hx⟩
 rcases lebesgue_number_lemma_of_metric (u0.image_of_continuousOn v6) ho hf with
  ⟨δ₁,hδ₁_pos,hδ₁_leb⟩
 have u2:Γ '' Icc (0:Z) (1/2)⊆D:=by rintro _ ⟨t,ht,rfl⟩;simp only[Γ,ht.2,if_true];exact v7 (h6 (2*t))
 have q5:IK (Γ '' Icc (0:Z) (1/2)):=isCompact_Icc.image_of_continuousOn (q9.mono fun t ht=>⟨ht.1,by linarith[ht.2]⟩)
 have gw:Γ '' Icc (0:Z) (1/2)⊆⋃ _ : Unit,D:=fun x hx=>mem_iUnion.2 ⟨(),u2 hx⟩
 rcases lebesgue_number_lemma_of_metric q5 (fun _ => h4) gw with⟨k5,g9,q0⟩
 let δ:Z:=min δ₁ k5;have q1:0 < δ:=lt_min hδ₁_pos g9;have kl:UniformContinuousOn H sq:=u0.uniformContinuousOn_of_continuous v6;rw[Metric.uniformContinuousOn_iff] at kl
 rcases kl (δ/8) (by positivity) with⟨η,ga,u8⟩
 obtain⟨M,um,g3⟩:∃ M:ℕ,1<=M/\(1:Z)/(2*M+1:ℕ) < η:=by
  rcases exists_nat_gt (1/η) with⟨M,hM⟩;refine⟨max M 1,le_max_right _ _,?_⟩
  have qq:(0:Z) < ((2*max M 1+1:ℕ):Z):=by positivity
  rw[div_lt_iff₀ qq];have h1:1/η < ((max M 1:ℕ):Z):=lt_of_lt_of_le hM (Nat.cast_le.2 (le_max_left M 1))
  have h2:((max M 1:ℕ):Z) < ((2*max M 1+1:ℕ):Z):=by
   exact_mod_cast (show max M 1 < 2*max M 1+1 by omega)
  have h3:=(div_lt_iff₀ ga).1 (h1.trans h2);linarith
 let N:ℕ:=2*M+1
 have e:(0:Z) < (N:Z):=by dsimp[N];positivity
 have g5:∀(i₁ i₂ j₁ j₂:Fin (N+1)),
  |(i₁.1:Z) - (i₂.1:Z)| <= 1 -> |(j₁.1:Z) - (j₂.1:Z)| <= 1 →
  dist (H ((i₁.1:Z)/N,(j₁.1:Z)/N)) (H ((i₂.1:Z)/N,(j₂.1:Z)/N)) < δ/8:=by
  intro i₁ i₂ j₁ j₂ hi hj
  have he:∀ a b:Fin (N+1),((a.1:Z)/N,(b.1:Z)/N)∈sq:=fun a b=>⟨⟨by positivity,(div_le_one e).2 (Nat.cast_le.2 (Nat.le_of_lt_succ a.2))⟩,⟨by positivity,(div_le_one e).2 (Nat.cast_le.2 (Nat.le_of_lt_succ b.2))⟩⟩
  refine u8 _ (he i₁ j₁) _ (he i₂ j₂) ?_
  rw[Prod.dist_eq,max_lt_iff];constructor
  · rw[Real.dist_eq,← sub_div,abs_div,abs_of_pos e]
    calc |(i₁.1:Z) - (i₂.1:Z)| / N<=1/N:=div_le_div_of_nonneg_right hi e.le
     _ < η:=g3
  · rw[Real.dist_eq,← sub_div,abs_div,abs_of_pos e]
    calc |(j₁.1:Z) - (j₂.1:Z)| / N<=1/N:=div_le_div_of_nonneg_right hj e.le
     _ < η:=g3
 have q2:∀ j:Fin (N+1),Γ ((j.1:Z)/N) ∉ frontier D:=by
  intro j
  by_cases ge:(j.1:Z)/N<=1/2
  · have gx:Γ ((j.1:Z)/N)∈D:=by simp only[Γ,ge,if_true];exact v7 _
    intro kb;have k9:=kb.2;rw[h4.interior_eq] at k9;exact k9 gx
  · push Not at ge;have un:(j.1:Z)/N<=1:=(div_le_one e).2 (Nat.cast_le.2 (Nat.le_of_lt_succ j.2))
    have gy : |(4*((j.1:Z)/N) - 3)*ε| <= ε:=by
     rw[abs_mul,abs_of_pos z]
     exact mul_le_of_le_one_left z.le (abs_le.2 ⟨by linarith,by linarith⟩)
    have gf:=k7 _ gy
    have kf:Γ ((j.1:Z)/N)=n.Φ₀ (((4*((j.1:Z)/N) - 3)*ε)•Zj (Fin.last m)):=by dsimp only[Γ];rw[if_neg (not_le.2 ge)]
    rw[kf,n.hg_zero_iff _ (n.hΦ₀_maps gf),n.hg_comp _ gf]
    have g0:(((4*((j.1:Z)/N) - 3)*ε)•Zj (m:=m+1) (Fin.last m)) (Fin.last m)=(4*((j.1:Z)/N) - 3)*ε:=by simp[Zj,PiLp.smul_apply]
    rw[g0];intro qi;have ua:4*((j.1:Z)/N) - 3=0:=(mul_eq_zero.1 qi).resolve_right z.ne'
    have qr:(4*j.1:Z)=(3*N:Z):=by
     have h1:(4*((j.1:Z)/N) - 3)*(N:Z)=0:=by rw[ua,zero_mul]
     have h2:(4*((j.1:Z)/N) - 3)*(N:Z)=4*(j.1:Z) - 3*(N:Z):=by field_simp[e.ne']
     linarith
    have gz:4*j.1=3*N:=by exact_mod_cast qr
    dsimp[N] at gz;omega
 let d:Fin (N+1)->Fin (N+1)->AS (m+1):=fun i j =>
  if i=0 then Γ ((j.1:Z)/N)
  else if i=Fin.last N then k1
  else if j=0\/j=Fin.last N then Classical.choose (Xf h4 (H ((i.1:Z)/N,0)) (by positivity:0 < δ/8))
  else Classical.choose (Xf h4 (H ((i.1:Z)/N,(j.1:Z)/N)) (by positivity:0 < δ/8))
 have w:∀ i j,d i j ∉ frontier D:=by
  intro i j;dsimp[d]
  split_ifs with h1 h2 h3
  · exact q2 j
  · exact k4
  · exact(Classical.choose_spec (Xf h4 (H ((i.1:Z)/N,0)) (by positivity:0 < δ/8))).2
  · exact(Classical.choose_spec (Xf h4 (H ((i.1:Z)/N,(j.1:Z)/N)) (by positivity:0 < δ/8))).2
 have kg:∀ i j,dist (d i j) (H ((i.1:Z)/N,(j.1:Z)/N)) < δ/8:=by
  intro i j;dsimp[d]
  split_ifs with h1 h2 h3
  · subst h1;simp only[Fin.val_zero,Nat.cast_zero,zero_div]
    have u3:H (0,(j.1:Z)/N)=Γ ((j.1:Z)/N):=by simp[H]
    rw[u3,dist_self];positivity
  · subst h2;simp only[Fin.val_last]
    have u3:H ((N:Z)/N,(j.1:Z)/N)=k1:=by simp[H,div_self e.ne']
    rw[u3,dist_self];positivity
  · have qa:H ((i.1:Z)/N,(j.1:Z)/N)=H ((i.1:Z)/N,0):=by
     rcases h3 with rfl | rfl
     · simp
     · simp[H,div_self e.ne',kk,hd]
    rw[qa]
    exact Metric.mem_ball.1 (Classical.choose_spec (Xf h4 (H ((i.1:Z)/N,0)) (by positivity:0 < δ/8))).1
  · exact Metric.mem_ball.1 (Classical.choose_spec (Xf h4 (H ((i.1:Z)/N,(j.1:Z)/N)) (by positivity:0 < δ/8))).1
 have g7:∀ i,d i 0=d i (Fin.last N):=by
  intro i;dsimp[d]
  by_cases h1:i=0
  · simp[h1,div_self e.ne',kk,hd]
  · by_cases h2:i=Fin.last N
    · simp[h1,h2]
    · simp[h1,h2]
 let f:AS (m+1)->AS (m+1)->Bool:=fun p q =>
  decide (∃ k:ι,p∈B k/\q∈B k/\(ch k).g p*(ch k).g q < 0)
 have v1:∀ p q,f p q=f q p:=by
  intro p q;dsimp[f];congr 1;apply propext
  exact⟨fun ⟨k,hp,hq,hneg⟩=>⟨k,hq,hp,by linarith⟩,fun ⟨k,hq,hp,hneg⟩=>⟨k,hp,hq,by linarith⟩⟩
 have h5:∀(k:ι) {p q:AS (m+1)},p ∉ frontier D->q ∉ frontier D->p∈B k->q∈B k →
  f p q=xor (decide ((ch k).g p < 0)) (decide ((ch k).g q < 0)):=by
  intro k p q hp hq kc kd
  have qs:(∃ l:ι,p∈B l/\q∈B l/\(ch l).g p*(ch l).g q < 0) ↔
   (ch k).g p*(ch k).g q < 0:=by
   constructor
   · rintro ⟨l,hpBl,hqBl,hneg⟩
     have gg:∀ t∈Icc (0:Z) 1,(1 - t)•p+t•q∈(ch k).W:=fun t ht=>k0 k (convex_ball _ _ kc kd (sub_nonneg.2 ht.2) ht.1 (by ring))
     have gh:∀ t∈Icc (0:Z) 1,(1 - t)•p+t•q∈(ch l).W:=fun t ht=>k0 l (convex_ball _ _ hpBl hqBl (sub_nonneg.2 ht.2) ht.1 (by ring))
     exact(Xb (ch k) (ch l) hp hq gg gh).2 hneg
   · intro hneg;exact⟨k,kc,kd,hneg⟩
  have gi:(ch k).g p≠0:=fun h0=>hp (((ch k).hg_zero_iff p (k0 k kc)).2 h0)
  have gj:(ch k).g q≠0:=fun h0=>hq (((ch k).hg_zero_iff q (k0 k kd)).2 h0)
  dsimp[f]
  have qt:decide (∃ l:ι,p∈B l/\q∈B l/\(ch l).g p*(ch l).g q < 0) =
   decide ((ch k).g p*(ch k).g q < 0):=by simp[qs]
  rw[qt]
  rcases lt_or_gt_of_ne gi with hpn | hpp <;> rcases lt_or_gt_of_ne gj with hqn | hqp
  · simp[hpn,hqn,not_lt.2 (mul_pos_of_neg_of_neg hpn hqn).le]
  · simp[hpn,not_lt.2 hqp.le,mul_neg_of_neg_of_pos hpn hqp]
  · simp[not_lt.2 hpp.le,hqn,mul_neg_of_pos_of_neg hpp hqn]
  · simp[not_lt.2 hpp.le,not_lt.2 hqp.le,not_lt.2 (mul_pos hpp hqp).le]
 have h9:∀ {p q:AS (m+1)},
  (∀ t∈Icc (0:Z) 1,(1 - t)•p+t•q ∉ frontier D)->f p q=false:=by
  intro p q qj;dsimp[f];rw[decide_eq_false_iff_not];rintro ⟨k,kc,kd,hneg⟩;let φ:Z->Z:=fun t=>(ch k).g ((1 - t)•p+t•q)
  have gk:∀ t∈Icc (0:Z) 1,(1 - t)•p+t•q∈(ch k).W:=fun t ht=>k0 k (convex_ball _ _ kc kd (sub_nonneg.2 ht.2) ht.1 (by ring))
  have u4:CO φ (Icc 0 1):=(ch k).hg_an.continuousOn.comp (((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)).continuousOn gk;have hw:∀ t∈Icc (0:Z) 1,φ t≠0:=fun t ht h0=>qj t ht (((ch k).hg_zero_iff _ (gk t ht)).2 h0)
  have h0:φ 0=(ch k).g p:=by simp[φ]
  have h1:φ 1=(ch k).g q:=by simp[φ]
  rcases mul_neg_iff.1 hneg with⟨gr,gs⟩ | ⟨gr,gs⟩
  · rcases intermediate_value_Icc' zero_le_one u4 (show (0:Z)∈Icc (φ 1) (φ 0) by rw[h0,h1];exact⟨gs.le,gr.le⟩) with⟨t,ht,htz⟩
    exact hw t ht htz
  · rcases intermediate_value_Icc zero_le_one u4 (show (0:Z)∈Icc (φ 0) (φ 1) by rw[h0,h1];exact⟨gr.le,gs.le⟩) with⟨t,ht,htz⟩
    exact hw t ht htz
 have hg:∀(i:Fin N) (j:Fin N),
  xor (xor (f (d i.castSucc j.castSucc) (d i.castSucc j.succ))
   (f (d i.castSucc j.succ) (d i.succ j.succ)))
   (xor (f (d i.succ j.succ) (d i.succ j.castSucc)) (f (d i.succ j.castSucc) (d i.castSucc j.castSucc)))=false:=by
  intro i j;let k8:AS (m+1):=H ((i.1:Z)/N,(j.1:Z)/N)
  have kh:k8∈H '' sq:=⟨((i.1:Z)/N,(j.1:Z)/N),⟨⟨by positivity,(div_le_one e).2 (Nat.cast_le.2 (by omega))⟩,⟨by positivity,(div_le_one e).2 (Nat.cast_le.2 (by omega))⟩⟩,rfl⟩
  have k2:∀(a b:Fin (N+1)),
   |(a.1:Z) - (i.1:Z)| <= 1 -> |(b.1:Z) - (j.1:Z)| <= 1 →
   d a b∈Metric.ball k8 δ₁:=by
   intro a b ha hb;rw[Metric.mem_ball]
   calc dist (d a b) k8
    _ ≤ dist (d a b) (H ((a.1:Z)/N,(b.1:Z)/N))+dist (H ((a.1:Z)/N,(b.1:Z)/N)) k8:=dist_triangle _ _ _
    _ < δ/8+δ/8:=add_lt_add (kg a b) (g5 a i.castSucc b j.castSucc ha hb)
    _ ≤ δ₁:=by linarith[min_le_left δ₁ k5,q1]
  have km:d i.castSucc j.castSucc∈Metric.ball k8 δ₁:=k2 i.castSucc j.castSucc (by simp) (by simp)
  have kn:d i.castSucc j.succ∈Metric.ball k8 δ₁:=k2 i.castSucc j.succ (by simp) (by simp[abs_of_nonneg])
  have ko:d i.succ j.succ∈Metric.ball k8 δ₁:=k2 i.succ j.succ (by simp[abs_of_nonneg]) (by simp[abs_of_nonneg])
  have kp:d i.succ j.castSucc∈Metric.ball k8 δ₁:=k2 i.succ j.castSucc (by simp[abs_of_nonneg]) (by simp)
  rcases hδ₁_leb k8 kh with⟨o,h8⟩
  cases o with
  | none =>
   have k3:∀ u v,u∈Metric.ball k8 δ₁->v∈Metric.ball k8 δ₁->f u v=false:=fun u v hu hv=>h9 fun t ht=>h8 (convex_ball k8 δ₁ hu hv (sub_nonneg.2 ht.2) ht.1 (by ring))
   rw[k3 _ _ km kn,k3 _ _ kn ko,k3 _ _ ko kp,k3 _ _ kp km];rfl
  | some k =>
   rw[h5 k (w _ _) (w _ _) (h8 km) (h8 kn),h5 k (w _ _) (w _ _) (h8 kn) (h8 ko),h5 k (w _ _) (w _ _) (h8 ko) (h8 kp),h5 k (w _ _) (w _ _) (h8 kp) (h8 km)]
   cases decide ((ch k).g (d i.castSucc j.castSucc) < 0) <;>
    cases decide ((ch k).g (d i.castSucc j.succ) < 0) <;>
    cases decide ((ch k).g (d i.succ j.succ) < 0) <;>
    cases decide ((ch k).g (d i.succ j.castSucc) < 0) <;> rfl
 have gl:=Xe f v1 N N d hg
 have hh:Xc (fun j:Fin N=>f (d (Fin.last N) j.castSucc) (d (Fin.last N) j.succ))=false:=by
  have h0:(fun j:Fin N=>f (d (Fin.last N) j.castSucc) (d (Fin.last N) j.succ)) =
   fun _ => false:=by
   ext j
   have hP:∀ k,d (Fin.last N) k=k1:=fun k=>by dsimp[d];simp[Fin.last_eq_zero_iff,show N≠0 by dsimp[N];omega]
   rw[hP,hP]
   exact h9 fun t _ => by simpa[← add_smul] using k4
  rw[h0];exact Xd
 have gm:(Xc fun i:Fin N=>f (d i.castSucc 0) (d i.succ 0)) =
  (Xc fun i:Fin N=>f (d i.castSucc (Fin.last N)) (d i.succ (Fin.last N))):=by
  congr 1;ext i;rw[g7 i.castSucc,g7 i.succ]
 have hy:Xc (fun j:Fin N=>f (d 0 j.castSucc) (d 0 j.succ))=true:=by
  have hz:∀ j:Fin (N+1),d 0 j=Γ ((j.1:Z)/N):=fun j=>by simp[d]
  have v3:∀ j:Fin N,j.1<=M->f (d 0 j.castSucc) (d 0 j.succ)=false:=by
   intro j hj;rw[hz,hz]
   rcases lt_or_eq_of_le hj with hlt | heq
   ·
    have kv:(j.1:Z)/N<=1/2:=by
     rw[div_le_div_iff₀ e (by norm_num:(0:Z) < 2),one_mul]
     exact_mod_cast (show j.1*2<=N by dsimp[N];omega)
    have g1:Γ ((j.1:Z)/N)∈Γ '' Icc (0:Z) (1/2):=⟨(j.1:Z)/N,⟨by positivity,kv⟩,rfl⟩
    rcases q0 _ g1 with⟨_,q3⟩
    have qb:dist (Γ (((j.succ).1:Z)/N)) (Γ ((j.1:Z)/N)) < k5:=by
     have h1:=g5 0 0 j.succ j.castSucc (by simp) (by simp[abs_of_nonneg])
     simp only[H,Fin.val_zero,Nat.cast_zero,zero_div,sub_zero,one_smul,zero_smul,add_zero] at h1
     exact h1.trans_le ((by linarith[q1]:δ/8<=δ).trans (min_le_right δ₁ k5))
    refine h9 fun t ht=>?_
    have gn:(1 - t)•Γ ((j.1:Z)/N)+t•Γ (((j.succ).1:Z)/N)∈D:=q3 (convex_ball _ _ (Metric.mem_ball_self g9) (Metric.mem_ball.2 qb) (sub_nonneg.2 ht.2) ht.1 (by ring))
    intro kb;have k9:=kb.2;rw[h4.interior_eq] at k9;exact k9 gn
   ·
    have g1:Γ (1/2)∈Γ '' Icc (0:Z) (1/2):=⟨1/2,⟨by norm_num,le_rfl⟩,rfl⟩
    rcases q0 _ g1 with⟨_,q3⟩
    have g8:∀ u:Z,u∈Icc (0:Z) 1 -> |u - 1/2| < η →
     Γ u∈Metric.ball (Γ (1/2)) k5:=by
     intro u hu ug
     have h1:=u8 ((0:Z),u) ⟨⟨le_rfl,zero_le_one⟩,hu⟩ ((0:Z),1/2) ⟨⟨le_rfl,zero_le_one⟩,⟨by norm_num,by norm_num⟩⟩ (by rw[Prod.dist_eq,dist_self,Real.dist_eq,max_eq_right (abs_nonneg _)];exact ug)
     simp only[H,sub_zero,one_smul,zero_smul,add_zero] at h1
     exact Metric.mem_ball.2 (h1.trans_le ((by linarith[q1]:δ/8<=δ).trans (min_le_right δ₁ k5)))
    have ub : |(j.1:Z)/N - 1/2| < η:=by
     have u3:(j.1:Z)/N - 1/2=-1/(2*N):=by rw[heq];dsimp[N];push_cast;field_simp[e.ne'];ring
     rw[u3,neg_div,abs_neg,abs_of_pos (by positivity)]
     calc 1/(2*(N:Z))<=1/(N:Z):=by apply div_le_div_of_nonneg_left zero_le_one e (by linarith)
      _ < η:=g3
    have uc : |((j.succ).1:Z)/N - 1/2| < η:=by
     have u3:((j.succ).1:Z)/N - 1/2=1/(2*N):=by simp only[Fin.val_succ,heq];dsimp[N];push_cast;field_simp[e.ne'];ring
     rw[u3,abs_of_pos (by positivity)]
     calc 1/(2*(N:Z))<=1/(N:Z):=by apply div_le_div_of_nonneg_left zero_le_one e (by linarith)
      _ < η:=g3
    have ud:Γ ((j.1:Z)/N)∈Metric.ball (Γ (1/2)) k5:=g8 _ ⟨by positivity,(div_le_one e).2 (Nat.cast_le.2 (by omega))⟩ ub
    have ue:Γ (((j.succ).1:Z)/N)∈Metric.ball (Γ (1/2)) k5:=g8 _ ⟨by positivity,(div_le_one e).2 (Nat.cast_le.2 (by omega))⟩ uc
    refine h9 fun t ht=>?_
    have gn:(1 - t)•Γ ((j.1:Z)/N)+t•Γ (((j.succ).1:Z)/N)∈D:=q3 (convex_ball _ _ ud ue (sub_nonneg.2 ht.2) ht.1 (by ring))
    intro kb;have k9:=kb.2;rw[h4.interior_eq] at k9;exact k9 gn
  have g2:∀ j:Fin (N+1),M+1<=j.1->d 0 j∈B none:=by
   intro j hj;rw[hz]
   have hgt:(1/2:Z) < (j.1:Z)/N:=by
    rw[div_lt_div_iff₀ (by norm_num:(0:Z) < 2) e,one_mul]
    exact_mod_cast (show N < j.1*2 by dsimp[N];omega)
   have qu:(j.1:Z)/N<=1:=(div_le_one e).2 (Nat.cast_le.2 (Nat.le_of_lt_succ j.2));simp only[Γ,not_le.2 hgt,if_false]
   exact ks _ (by
    rw[abs_mul,abs_of_pos z]
    exact mul_le_of_le_one_left z.le (abs_le.2 ⟨by linarith,by linarith⟩))
  let h7:Fin (N+1)->Bool:=fun j=>decide (n.g (d 0 j) < 0)
  have qc:∀(k:ℕ) (hk:k<=N),
   Xc (fun j:Fin k=>f (d 0 ⟨j.1,by omega⟩) (d 0 ⟨j.1+1,by omega⟩))=if k<=M+1 then false else xor (h7 ⟨M+1,by dsimp[N];omega⟩) (h7 ⟨k,by omega⟩):=by
   intro k
   induction k with
   | zero=>intro _;simp[Xc]
   | succ k ih =>
    intro hk;simp only[Xc,Fin.val_castSucc,Fin.val_last]
    rw[ih (by omega)]
    by_cases qm:k<=M
    · have h1:k<=M+1:=by omega
      have h2:k+1<=M+1:=by omega
      rw[if_pos h1,if_pos h2,Bool.false_xor]
      exact v3 ⟨k,by omega⟩ qm
    · push Not at qm
      have uf:M+1<=k:=by omega
      have qd:f (d 0 ⟨k,by omega⟩) (d 0 ⟨k+1,by omega⟩) =
       xor (h7 ⟨k,by omega⟩) (h7 ⟨k+1,by omega⟩) :=
       h5 none (w _ _) (w _ _) (g2 ⟨k,by omega⟩ uf) (g2 ⟨k+1,by omega⟩ (by dsimp;omega))
      rw[qd]
      by_cases qv:k=M+1
      · subst qv
        simp only[le_refl,if_true,show ¬ (M+1+1<=M+1) by omega,if_false,Bool.false_xor]
      · have qe:¬ k<=M+1:=by omega
        have qf:¬ k+1<=M+1:=by omega
        rw[if_neg qe,if_neg qf]
        cases h7 ⟨M+1,by dsimp[N];omega⟩ <;>
         cases h7 ⟨k,by omega⟩ <;>
         cases h7 ⟨k+1,by omega⟩ <;> rfl
  have u5:=qc N le_rfl
  have kw:¬ N<=M+1:=by dsimp[N];omega
  rw[if_neg kw] at u5
  have kx:h7 ⟨M+1,by dsimp[N];omega⟩=true:=by
   dsimp[h7];rw[hz,decide_eq_true_iff]
   have hgt:(1/2:Z) < ((M+1:ℕ):Z)/N:=by
    rw[div_lt_div_iff₀ (by norm_num:(0:Z) < 2) e,one_mul]
    exact_mod_cast (show N < (M+1)*2 by dsimp[N];omega)
   have ul:((M+1:ℕ):Z)/N < 3/4:=by
    rw[div_lt_div_iff₀ e (by norm_num:(0:Z) < 4)]
    exact_mod_cast (show (M+1)*4 < 3*N by dsimp[N];omega)
   have qu:((M+1:ℕ):Z)/N<=1:=by linarith
   simp only[Γ,not_le.2 hgt,if_false]
   have ky : |(4*(((M+1:ℕ):Z)/N) - 3)*ε| <= ε:=by
    rw[abs_mul,abs_of_pos z]
    exact mul_le_of_le_one_left z.le (abs_le.2 ⟨by linarith,by linarith⟩)
   rw[n.hg_comp _ (k7 _ ky)]
   have g0:(((4*(((M+1:ℕ):Z)/N) - 3)*ε)•Zj (m:=m+1) (Fin.last m)) (Fin.last m)=(4*(((M+1:ℕ):Z)/N) - 3)*ε:=by simp[Zj,PiLp.smul_apply]
   rw[g0]
   exact mul_neg_of_neg_of_pos (by linarith) z
  have v4:h7 ⟨N,by omega⟩=false:=by
   dsimp[h7];rw[hz,decide_eq_false_iff_not,not_lt]
   have kf:Γ ((N:Z)/N)=g6:=by rw[div_self e.ne',hd]
   rw[kf];dsimp[g6]
   rw[n.hg_comp _ (k7 ε (by rw[abs_of_pos z]))]
   have g0:(ε•Zj (m:=m+1) (Fin.last m)) (Fin.last m)=ε:=by simp[Zj,PiLp.smul_apply]
   rw[g0];exact z.le
  rw[kx,v4] at u5;exact u5
 rw[hy,hh,gm,Bool.xor_self] at gl
 cases gl
structure Xi {m:ℕ} (D:Set (AS (m+1))) (x₀:AS (m+1)) where
 R:Z
 hR:0 < R
 W:Set (AS (m+1))
 hW_open:IsOpen W
 hx₀_W:x₀∈W
 Φ₀:ES (Fin (m+1))->AS (m+1)
 Ψ₀:AS (m+1)->ES (Fin (m+1))
 hΦ₀_an:AO Φ₀ (Zl R)
 hΨ₀_an:AO Ψ₀ W
 hΦ₀_zero:Φ₀ 0=x₀
 hΦ₀_maps:MapsTo Φ₀ (Zl R) W
 hΨ₀_maps:MapsTo Ψ₀ W (Zl R)
 hleft:∀ y∈Zl R,Ψ₀ (Φ₀ y)=y
 hright:∀ x∈W,Φ₀ (Ψ₀ x)=x
 hmem_D:∀ y∈Zl R,Φ₀ y∈D<->0 < y (Fin.last m)
 hmem_front:∀ y∈Zl R,Φ₀ y∈frontier D<->y (Fin.last m)=0
 hclosed_sub:MapsTo Φ₀ (Zo (R/2)) (closure D)
 A:ES (Fin (m+2))->Fin (m+2)->Fin (m+2)->Z
 hA_symm:∀ y∈Zl R,∀ a b,A y a b=A y b a
 hA_smooth:∀ a b,CD ∞ (fun y=>A y a b) (Zl R)
 lam0:Z
 Lam0:Z
 hlam0:0 < lam0
 hLam0:0 < Lam0
 hA_ellip:∀ y∈Zl R,∀ ξ:Fin (m+2)->Z,lam0*(∑ a,(ξ a)^2)<=∑ a,∑ b,A y a b*ξ a*ξ b/\∑ a,∑ b,A y a b*ξ a*ξ b<=Lam0*(∑ a,(ξ a)^2)
 M_A:Z
 B_A:Z
 hMA:0 < M_A
 hBA:0 < B_A
 hA_cauchy:∀ a b,∀ w:List (Fin (m+2)),∀ y∈Zl R,
  |ZF w (fun z=>A z a b) y| <= M_A*B_A^w.length*(w.length.factorial:Z)
 hweak_pde:∀(U:ES (Fin (m+2))->Z),CD 2 U {z | Y0 z∈D /\ |z (Fin.last (m+1))| < R} →
  (∀ z,Y0 z∈D -> |z (Fin.last (m+1))| < R->Laplacian.laplacian U z=0) →
  let v:ES (Fin (m+2))->Z:=fun y=>U (Y1 (Φ₀ (YY y),YZ y))
  ∀(ζ:ES (Fin (m+2))->Z) (δ:Z),0 < δ->CD 1 ζ (Zn R)->(∀ y∈Zn R,((∃ j:Fin (m+1),R - δ <= |y j.castSucc|)\/y (Fin.last (m+1))<=δ\/R - δ<=y (Fin.last (m+1)))->ζ y=0)->∫ y in Zn R,∑ a:Fin (m+2),∑ b:Fin (m+2),A y a b*ZE b v y*ZE a ζ y=0
lemma Xj {k:ℕ} (L:ES (Fin k) →L[Z] ES (Fin k)) :
 L.det=Matrix.det (fun i j:Fin k=>((L (Zj j)) i:Z)):=by
 let b:=EuclideanSpace.basisFun (Fin k) Z;have a:=LinearMap.det_toMatrix b.toBasis L.toLinearMap;change LinearMap.det L.toLinearMap=_;rw[← a];congr 1
lemma Xk {m:ℕ} {D:Set (AS (m+1))} (g0:IsOpen D) (qx:IsConnected D) (ut:Bornology.IsBounded D) (hB:RealAnalyticBoundary D) {kd:AS (m+1)} (ky:kd∈frontier D) :
 Nonempty (Xi D kd):=by
 rcases Xa hB ky with⟨c⟩
 have u0:∀(S:Set (ES (Fin (m+1)))),IsConnected S->S⊆Zl c.R->(∀ y∈S,y (Fin.last m)≠0) →
  c.Φ₀ '' S⊆D\/Disjoint (c.Φ₀ '' S) (closure D):=by
  intro S qy ke h23;have kz:IsConnected (c.Φ₀ '' S):=qy.image c.Φ₀ (c.hΦ₀_an.continuousOn.mono ke)
  have ga:∀ x∈c.Φ₀ '' S,x ∉ frontier D:=by
   rintro _ ⟨y,uu,rfl⟩ go
   have h0:y (Fin.last m)=0:=by have:=(c.hg_zero_iff (c.Φ₀ y) (c.hΦ₀_maps (ke uu))).1 go;rwa[c.hg_comp y (ke uu)] at this
   exact h23 y uu h0
  have gs:c.Φ₀ '' S⊆D∪(closure D)ᶜ:=fun x hx=>by
   by_cases kq:x∈closure D
   · left
     by_contra hnotD
     apply ga x hx
     exact⟨kq,by rwa[g0.interior_eq]⟩
   · exact Or.inr kq
  by_cases qj:(c.Φ₀ '' S∩D).Nonempty
  · left
    by_contra hnot_sub
    have ud:(c.Φ₀ '' S∩(closure D)ᶜ).Nonempty:=by rw[not_subset] at hnot_sub;rcases hnot_sub with⟨x,gr,uw⟩;exact⟨x,gr,(gs gr).resolve_left uw⟩
    rcases kz.isPreconnected D (closure D)ᶜ g0 isClosed_closure.isOpen_compl gs qj ud with
     ⟨x,_,hxD,hxnotcl⟩
    exact hxnotcl (subset_closure hxD)
  · right;rw[disjoint_left];intro x gr kq;have hxD:x∈D:=(gs gr).resolve_right (not_not.2 kq);exact qj ⟨x,gr,hxD⟩
 have hd:IsConnected (Zn (n:=m) c.R) :=
  (Zz c.R).isConnected ⟨(c.R/2)•Zj (Fin.last m),
   ⟨fun j=>by simp[Zj,PiLp.smul_apply,Fin.castSucc_ne_last j,c.hR],
    by simpa[Zj,PiLp.smul_apply] using half_pos c.hR,
    by simpa[Zj,PiLp.smul_apply] using half_lt_self c.hR⟩⟩
 have hq:Zn (n:=m) c.R⊆Zl c.R:=fun y ⟨ht,hs0,hsr⟩ i=>by
  refine Fin.lastCases ?_ (fun j=>ht j) i
  rw[abs_of_pos hs0];exact hsr
 have gb:IsConnected (YT '' Zn (n:=m) c.R):=hd.image YT YT.continuous.continuousOn
 have gt:YT '' Zn (n:=m) c.R⊆Zl c.R:=by rintro _ ⟨y,d,rfl⟩;exact YW (hq d)
 have ue:=u0 _ hd hq (fun y d=>d.2.1.ne')
 have gc:=u0 _ gb gt (by
  rintro _ ⟨y,d,rfl⟩;rw[YU];linarith[d.2.1])
 have v7:¬ (Disjoint (c.Φ₀ '' Zn c.R) (closure D) ∧
  Disjoint (c.Φ₀ '' (YT '' Zn c.R)) (closure D)):=by
  rintro ⟨hd1,hd2⟩;rcases mem_closure_iff.1 ky.1 c.W c.hW_open c.hx₀_W with⟨z,q9,ux⟩;let y:=c.Ψ₀ z;have k2:y∈Zl c.R:=c.hΨ₀_maps q9;have gu:c.Φ₀ y=z:=c.hright z q9
  have uf:y (Fin.last m)≠0:=by
   intro h0
   have h15:z∈frontier D:=(c.hg_zero_iff z q9).2 (by rw[← gu,c.hg_comp y k2,h0])
   have k1:=h15.2;rw[g0.interior_eq] at k1;exact k1 ux
  rcases lt_or_gt_of_ne uf with hlt | hgt
  · have hr:y∈YT '' Zn c.R:=by
     refine⟨YT y,⟨fun j=>?_,?_,?_⟩,YX y⟩
     · rw[YV];exact k2 j.castSucc
     · rw[YU];linarith
     · rw[YU];linarith[(abs_lt.1 (k2 (Fin.last m))).1]
    exact disjoint_left.1 hd2 ⟨y,hr,gu⟩ (subset_closure ux)
  · have ug:y∈Zn c.R:=⟨fun j=>k2 j.castSucc,hgt,(abs_lt.1 (k2 (Fin.last m))).2⟩
    exact disjoint_left.1 hd1 ⟨y,ug,gu⟩ (subset_closure ux)
 have kg:=Xh g0 qx ut hB ky c
 obtain⟨q,h7,hg,u4,u9,v0,v1,q7,hh,u5,v6⟩ :
  ∃(q h7:ES (Fin (m+1))->ES (Fin (m+1))),AO q (Zl c.R)/\AO h7 c.W/\q 0=kd/\MapsTo q (Zl c.R) c.W/\MapsTo h7 c.W (Zl c.R)/\(∀ y∈Zl c.R,h7 (q y)=y)/\(∀ x∈c.W,q (h7 x)=x)/\(∀ y∈Zl c.R,q y∈D<->0 < y (Fin.last m))/\(∀ y∈Zl c.R,q y∈frontier D<->y (Fin.last m)=0):=by
  rcases ue with hpos_in | hpos_disj
  · have u1:Disjoint (c.Φ₀ '' (YT '' Zn c.R)) (closure D) :=
     gc.resolve_left fun hneg_in=>kg ⟨hpos_in,hneg_in⟩
    refine⟨c.Φ₀,c.Ψ₀,c.hΦ₀_an,c.hΨ₀_an,c.hΦ₀_zero,c.hΦ₀_maps,c.hΨ₀_maps,c.hleft,c.hright,?_,?_⟩
    · intro y d;constructor
      · intro hD
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with h0 | hneg
        · have go:c.Φ₀ y∈frontier D:=(c.hg_zero_iff _ (c.hΦ₀_maps d)).2 (by rw[c.hg_comp y d,h0])
          have k1:=go.2;rw[g0.interior_eq] at k1;exact k1 hD
        · have hr:y∈YT '' Zn c.R:=by
           refine⟨YT y,⟨fun j=>?_,?_,?_⟩,YX y⟩
           · rw[YV];exact d j.castSucc
           · rw[YU];linarith
           · rw[YU];linarith[(abs_lt.1 (d (Fin.last m))).1]
          exact disjoint_left.1 u1 ⟨y,hr,rfl⟩ (subset_closure hD)
      · intro hgt;exact hpos_in ⟨y,⟨fun j=>d j.castSucc,hgt,(abs_lt.1 (d (Fin.last m))).2⟩,rfl⟩
    · intro y d;rw[c.hg_zero_iff _ (c.hΦ₀_maps d),c.hg_comp y d]
  · have hneg_in:c.Φ₀ '' (YT '' Zn c.R)⊆D :=
     gc.resolve_right fun u1=>v7 ⟨hpos_disj,u1⟩
    let q:=c.Φ₀ ∘ YT;let h7:=YT ∘ c.Ψ₀
    refine⟨q,h7,fun y d=>(c.hΦ₀_an _ (YW d)).comp (YT.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt y),
     fun x hx=>(YT.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _).comp (c.hΨ₀_an x hx),
     by simp[q,c.hΦ₀_zero],
     fun y d=>c.hΦ₀_maps (YW d),
     fun x hx=>YW (c.hΨ₀_maps hx),
     fun y d=>by dsimp[q,h7];rw[c.hleft _ (YW d),YX],
     fun x hx=>by dsimp[q,h7];rw[YX,c.hright x hx],
     ?_,?_⟩
    · intro y d;constructor
      · intro hD
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with h0 | hneg
        · have go:q y∈frontier D:=(c.hg_zero_iff _ (c.hΦ₀_maps (YW d))).2
           (by rw[c.hg_comp _ (YW d),YU];linarith)
          have k1:=go.2;rw[g0.interior_eq] at k1;exact k1 hD
        · have qn:YT y∈Zn c.R:=by
           refine⟨fun j=>?_,?_,?_⟩
           · rw[YV];exact d j.castSucc
           · rw[YU];linarith
           · rw[YU];linarith[(abs_lt.1 (d (Fin.last m))).1]
          exact disjoint_left.1 hpos_disj ⟨YT y,qn,rfl⟩ (subset_closure hD)
      · intro hgt;exact hneg_in ⟨YT y,⟨y,⟨fun j=>d j.castSucc,hgt,(abs_lt.1 (d (Fin.last m))).2⟩,rfl⟩,rfl⟩
    · intro y d;dsimp[q];rw[c.hg_zero_iff _ (c.hΦ₀_maps (YW d)),c.hg_comp _ (YW d),YU];exact neg_eq_zero
 let f:ES (Fin (m+2))->ES (Fin (m+2)):=fun y=>Y1 (q (YY y),YZ y)
 let Ψ:ES (Fin (m+2))->ES (Fin (m+2)):=fun z=>Y2 (h7 (Y0 z),z (Fin.last (m+1)))
 let q1:Set (ES (Fin (m+2))) :=
  {z | Y0 z∈c.W /\ |z (Fin.last (m+1))| < c.R}
 have u2:IsOpen q1:=(c.hW_open.preimage Y0.continuous).inter (isOpen_lt (EuclideanSpace.proj (Fin.last (m+1))).continuous.abs continuous_const)
 have g6:∀ r:Z,MapsTo (YY (m:=m)) (Zl r) (Zl r):=by
  intro r y d i
  change |if i=Fin.last m then y (Fin.last (m+1)) else y i.castSucc| < r
  split_ifs
  · exact d (Fin.last (m+1))
  · exact d i.castSucc
 have k8:MapsTo f (Zl c.R) q1:=by
  intro y d;refine⟨?_,?_⟩
  · rw[Y3];exact v0 (g6 c.R d)
  · rw[Y4];exact d (Fin.last m).castSucc
 have h26:MapsTo Ψ q1 (Zl c.R):=by
  intro z ⟨q9,hzT⟩ i
  change |if hlast:i=Fin.last (m+1) then h7 (Y0 z) (Fin.last m)
   else if hmid:i=(Fin.last m).castSucc then z (Fin.last (m+1))
   else h7 (Y0 z) (i.castPred hlast)| < c.R
  split_ifs
  · exact v1 q9 (Fin.last m)
  · exact hzT
  · exact v1 q9 _
 have k4:∀ y∈Zl c.R,Ψ (f y)=y:=fun y d=>by dsimp[f,Ψ];rw[Y3,Y4,q7 _ (g6 c.R d),Y8]
 have g7:∀ z∈q1,f (Ψ z)=z:=fun z ⟨q9,_⟩=>by dsimp[f,Ψ];rw[Y6,Y7,hh _ q9,Y5]
 have g4:AO f (Zl c.R):=fun y d=>(Y1.analyticAt _).comp (((hg _ (g6 c.R d)).comp (YY.analyticAt y)).prod (YZ.analyticAt y))
 have q2:AO Ψ q1:=fun z ⟨q9,_⟩=>(Y2.analyticAt _).comp (((u4 _ q9).comp (Y0.analyticAt z)).prod ((EP (Fin.last (m+1))).analyticAt z))
 let J:ES (Fin (m+2))->Matrix (Fin (m+2)) (Fin (m+2)) Z:=fun y a b=>(fderiv Z f y (Zj b)) a
 let K:ES (Fin (m+2))->Matrix (Fin (m+2)) (Fin (m+2)) Z:=fun y a b=>(fderiv Z Ψ (f y) (Zj b)) a
 have gv:∀ y∈Zl c.R,(fderiv Z Ψ (f y)).comp (fderiv Z f y)=ContinuousLinearMap.id Z _ := by
  intro y d
  have k3:(Ψ ∘ f) =ᶠ[nhds y] id:=by
   filter_upwards[(Zs c.R).mem_nhds d] with w hw;exact k4 w hw
  have h1:=((q2 (f y) (k8 d)).differentiableAt.hasFDerivAt.comp y (g4 y d).differentiableAt.hasFDerivAt).fderiv
  have h2:fderiv Z (Ψ ∘ f) y=ContinuousLinearMap.id Z _ := by rw[k3.fderiv_eq,fderiv_id]
  rwa[h1] at h2
 have h27:∀ y∈Zl c.R,(fderiv Z f y).comp (fderiv Z Ψ (f y))=ContinuousLinearMap.id Z _ := by
  intro y d
  have k3:(f ∘ Ψ) =ᶠ[nhds (f y)] id:=by
   filter_upwards[u2.mem_nhds (k8 d)] with w hw;exact g7 w hw
  have h16:HF f (fderiv Z f y) (Ψ (f y)):=by rw[k4 y d];exact(g4 y d).differentiableAt.hasFDerivAt
  have h1:=(h16.comp (f y) (q2 (f y) (k8 d)).differentiableAt.hasFDerivAt).fderiv
  have h2:fderiv Z (f ∘ Ψ) (f y)=ContinuousLinearMap.id Z _ := by rw[k3.fderiv_eq,fderiv_id]
  rwa[h1] at h2
 have kk:∀ y∈Zl c.R,K y*J y=1:=by
  intro y d;ext a b;rw[Matrix.mul_apply,Matrix.one_apply]
  have hs:fderiv Z f y (Zj b)=∑ k:Fin (m+2),J y k b•Zj k:=by ext r;simp[J,Zj,Finset.sum_apply,Pi.single_apply]
  have h1:(fderiv Z Ψ (f y) (fderiv Z f y (Zj b))) a=(Zj b) a:=by
   have:=congrArg (fun L:ES (Fin (m+2)) →L[Z] ES (Fin (m+2))=>(L (Zj b)) a) (gv y d)
   simpa using this
  rw[hs,map_sum] at h1
  have h1':∑ k:Fin (m+2),J y k b*K y a k=(Zj b) a:=by have h17:(∑ k:Fin (m+2),fderiv Z Ψ (f y) (J y k b•Zj k)) a=EP a (∑ k:Fin (m+2),fderiv Z Ψ (f y) (J y k b•Zj k)):=rfl;rw[h17,map_sum] at h1;simpa[K,map_smul,smul_eq_mul] using h1
  have h2:∑ k:Fin (m+2),J y k b*K y a k=∑ k:Fin (m+2),K y a k*J y k b:=Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw[← h2,h1'];simp[Zj,PiLp.single_apply]
 have g3:∀ y∈Zl c.R,Matrix.det (J y)≠0:=by
  intro y d h0
  have h1:Matrix.det (K y*J y)=1:=by rw[kk y d,Matrix.det_one]
  rw[Matrix.det_mul,h0,mul_zero] at h1;norm_num at h1
 have qk:∀ a b:Fin (m+2),AO (fun y=>J y a b) (Zl c.R):=by intro a b y d;have hu:AN (fderiv Z f) y:=(g4 y d).fderiv;let ev:(ES (Fin (m+2)) →L[Z] ES (Fin (m+2))) →L[Z] Z:=(EuclideanSpace.proj a).comp (ContinuousLinearMap.apply Z _ (Zj b));exact(ev.analyticAt _).comp hu
 have kr:∀ a b:Fin (m+2),AO (fun y=>K y a b) (Zl c.R):=by intro a b y d;have hu:AN (fderiv Z Ψ) (f y):=(q2 (f y) (k8 d)).fderiv;let ev:(ES (Fin (m+2)) →L[Z] ES (Fin (m+2))) →L[Z] Z:=(EuclideanSpace.proj a).comp (ContinuousLinearMap.apply Z _ (Zj b));exact(ev.analyticAt _).comp (hu.comp (g4 y d))
 have v8:AO (fun y=>Matrix.det (J y)) (Zl c.R):=by
  intro y d
  have heq:(fun z=>Matrix.det (J z)) =
   fun z=>∑ σ:Equiv.Perm (Fin (m+2)),(Equiv.Perm.sign σ:Z)*∏ i:Fin (m+2),J z (σ i) i:=by
   ext z;rw[Matrix.det_apply];refine Finset.sum_congr rfl fun σ _ => ?_
   simp[Units.smul_def,zsmul_eq_mul]
  rw[heq];refine Finset.analyticAt_fun_sum Finset.univ fun σ _ => ?_
  refine analyticAt_const.mul ?_
  have gw:∀ s:Finset (Fin (m+2)),
   AN (fun z=>∏ i∈s,J z (σ i) i) y:=by
   intro s;refine Finset.induction_on s ?_ ?_
   · simpa using (analyticAt_const:AN (fun _ => (1:Z)) y)
   · intro i s hi ih;have h1:(fun z=>∏ r∈insert i s,J z (σ r) r)=fun z=>J z (σ i) i*∏ r∈s,J z (σ r) r:=funext fun z=>Finset.prod_insert hi
     rw[h1];exact(qk (σ i) i y d).mul ih
  exact gw Finset.univ
 let hv:Z:=if 0 < Matrix.det (J 0) then 1 else -1
 have v3:(0:ES (Fin (m+2)))∈Zl c.R:=fun i=>by simpa using c.hR
 have u8:∀ y∈Zl c.R,|Matrix.det (J y)| = hv*Matrix.det (J y):=by
  intro y d
  have gx:∀ t∈Icc (0:Z) 1,t•y∈Zl c.R:=fun t ht=>by simpa using (Zy c.R) v3 d (sub_nonneg.2 ht.2) ht.1 (by ring)
  have ql:CO (fun t:Z=>Matrix.det (J (t•y))) (Icc 0 1):=v8.continuousOn.comp (continuous_id.smul continuous_const).continuousOn gx
  have gd:0 < Matrix.det (J 0)*Matrix.det (J y):=by
   by_contra hle;push Not at hle
   have hlt:Matrix.det (J 0)*Matrix.det (J y) < 0:=lt_of_le_of_ne hle (mul_ne_zero (g3 0 v3) (g3 y d))
   rcases mul_neg_iff.1 hlt with⟨qm,uy⟩ | ⟨h0n,hyp⟩
   · rcases intermediate_value_Icc' zero_le_one ql (show (0:Z)∈Icc (Matrix.det (J ((1:Z)•y))) (Matrix.det (J ((0:Z)•y))) by simpa using And.intro uy.le qm.le) with⟨t,ht,uz⟩
     exact g3 (t•y) (gx t ht) uz
   · rcases intermediate_value_Icc zero_le_one ql (show (0:Z)∈Icc (Matrix.det (J ((0:Z)•y))) (Matrix.det (J ((1:Z)•y))) by simpa using And.intro h0n.le hyp.le) with⟨t,ht,uz⟩
     exact g3 (t•y) (gx t ht) uz
  dsimp[hv]
  split_ifs with qm
  · have hyp:0 < Matrix.det (J y):=(mul_pos_iff_of_pos_left qm).1 gd;rw[one_mul,abs_of_pos hyp]
  · have h0n:Matrix.det (J 0) < 0:=lt_of_le_of_ne (not_lt.1 qm) (g3 0 v3)
    have uy:Matrix.det (J y) < 0:=by nlinarith
    rw[neg_one_mul,abs_of_neg uy]
 let h5:ES (Fin (m+2))->Fin (m+2)->Fin (m+2)->Z:=fun y a b=>(hv*Matrix.det (J y))*∑ k:Fin (m+2),K y a k*K y b k
 have ks:∀ a b:Fin (m+2),AO (fun y=>h5 y a b) (Zl c.R):=by
  intro a b y d;refine(analyticAt_const.mul (v8 y d)).mul ?_
  exact Finset.analyticAt_fun_sum Finset.univ fun k _ => (kr a k y d).mul (kr b k y d)
 have kh:∀ p:Fin (m+2) × Fin (m+2),
  ∃(ρ M B:Z),0 < ρ/\0 < M/\0 < B/\∀ y∈Metric.ball (0:ES (Fin (m+2))) ρ,∀ k:ℕ,‖iteratedFDeriv Z k (fun z=>h5 z p.1 p.2) y‖<=M*B^k*(k.factorial:Z) :=
  fun p=>Zf (ks p.1 p.2 0 v3)
 choose ρA MA BA qi ub hc uc using kh;let q3:Z:=Finset.univ.inf' Finset.univ_nonempty ρA;have ki:0 < q3:=(Finset.lt_inf'_iff _).2 fun p _ => qi p
 let ge:Z:=Finset.univ.sup' Finset.univ_nonempty MA;have kl:∀ p,MA p<=ge:=fun p=>Finset.le_sup' MA (Finset.mem_univ p)
 have ka:0 < ge:=lt_of_lt_of_le (ub (0,0)) (kl (0,0));let km:Z:=Finset.univ.sup' Finset.univ_nonempty BA;have kn:∀ p,BA p<=km:=fun p=>Finset.le_sup' BA (Finset.mem_univ p)
 have gy:0 < km:=lt_of_lt_of_le (hc (0,0)) (kn (0,0));let R:Z:=min (c.R/2) (q3/(2*sqrt (m+2:ℕ)))
 have u3:0 < R:=lt_min (half_pos c.hR) (by positivity)
 have h4:R < c.R:=(min_le_left _ _).trans_lt (half_lt_self c.hR);have e:Zl (m:=m+2) R⊆Zl c.R:=fun y d i=>(d i).trans h4
 have g1:Zm (m:=m+2) R⊆Zl c.R:=fun y d i=>(d i).trans_lt h4
 have v9:∀ p:Fin (m+2) × Fin (m+2),
  Zl (m:=m+2) R⊆Metric.ball (0:ES (Fin (m+2))) (ρA p):=by
  intro p y d
  have h1:y∈Zl (q3/sqrt (m+2:ℕ)):=fun i =>
   (d i).trans_le ((min_le_right _ _).trans (by
    have hsq:0 < sqrt (m+2:ℕ):=sqrt_pos.2 (by positivity)
    have:q3/(2*sqrt (m+2:ℕ))<=q3/sqrt (m+2:ℕ):=div_le_div_of_nonneg_left ki.le hsq (by linarith)
    exact this))
  have h2:y∈Metric.ball (0:ES (Fin (m+2))) q3:=ZD (Nat.succ_pos _) h1;exact Metric.ball_subset_ball (Finset.inf'_le ρA (Finset.mem_univ p)) h2
 have q4:IK (Zm (m:=m+2) R):=ZB R
 have gf:(Zm (m:=m+2) R).Nonempty:=⟨0,fun i=>by simpa using u3.le⟩
 have he:CO (fun y => |Matrix.det (J y)|) (Zm R):=(v8.continuousOn.mono g1).abs
 rcases q4.exists_isMinOn gf he with⟨ymin,hl,qg⟩;rcases q4.exists_isMaxOn gf he with⟨ymax,h25,kf⟩
 let v4:Z := |Matrix.det (J ymin)|
 let hn:Z := |Matrix.det (J ymax)|
 have v5:0 < v4:=abs_pos.2 (g3 ymin (g1 hl));have kt:0 < hn:=lt_of_lt_of_le v5 (kf hl)
 have uh:∃ CJ:Z,0 < CJ/\∀ y∈Zm R,∀ a b:Fin (m+2),|J y a b| <= CJ:=by
  have h1:∀ p:Fin (m+2) × Fin (m+2),∃ C:Z,∀ y∈Zm R,|J y p.1 p.2| <= C:=by
   intro p;rcases q4.exists_bound_of_continuousOn ((qk p.1 p.2).continuousOn.mono g1) with⟨C,hC⟩
   exact⟨C,fun y d=>by simpa[norm_eq_abs] using hC y d⟩
  choose C hC using h1
  refine⟨max (Finset.univ.sup' Finset.univ_nonempty C) 1,by positivity,fun y d a b=>(hC (a,b) y d).trans ((Finset.le_sup' C (Finset.mem_univ (a,b))).trans (le_max_left _ _))⟩
 rcases uh with⟨CJ,h36,h10⟩
 have ui:∃ CK:Z,0 < CK/\∀ y∈Zm R,∀ a b:Fin (m+2),|K y a b| <= CK:=by
  have h1:∀ p:Fin (m+2) × Fin (m+2),∃ C:Z,∀ y∈Zm R,|K y p.1 p.2| <= C:=by
   intro p;rcases q4.exists_bound_of_continuousOn ((kr p.1 p.2).continuousOn.mono g1) with⟨C,hC⟩
   exact⟨C,fun y d=>by simpa[norm_eq_abs] using hC y d⟩
  choose C hC using h1
  refine⟨max (Finset.univ.sup' Finset.univ_nonempty C) 1,by positivity,fun y d a b=>(hC (a,b) y d).trans ((Finset.le_sup' C (Finset.mem_univ (a,b))).trans (le_max_left _ _))⟩
 rcases ui with⟨CK,h37,h11⟩;let lam0:Z:=v4/(((m+2:ℕ):Z)^2*CJ^2);let Lam0:Z:=hn*(((m+2:ℕ):Z)^2*CK^2)
 have gg:0 < lam0:=by positivity
 have gh:0 < Lam0:=by positivity
 let uj:Set (AS (m+1)):=c.W∩h7 ⁻¹' Zl R;have gi:IsOpen uj:=u4.continuousOn.isOpen_inter_preimage c.hW_open (Zs R)
 have gz:kd∈uj:=⟨c.hx₀_W,by
  rw[mem_preimage]
  have h28:h7 kd=0:=by rw[← u9,q7 0 (fun i=>by simpa using c.hR)]
  rw[h28];intro i;simpa using u3⟩
 refine⟨⟨R,u3,uj,gi,gz,q,h7,hg.mono (fun y d i=>(d i).trans h4),u4.mono inter_subset_left,u9,
  fun y d=>⟨v0 (fun i=>(d i).trans h4),by
   rw[mem_preimage,q7 y (fun i=>(d i).trans h4)];exact d⟩,
  fun x hx=>hx.2,
  fun y d=>q7 y (fun i=>(d i).trans h4),
  fun x hx=>hh x hx.1,
  fun y d=>u5 y (fun i=>(d i).trans h4),
  fun y d=>v6 y (fun i=>(d i).trans h4),
  ?_,h5,?_,?_,lam0,Lam0,gg,gh,?_,ge,km,ka,gy,?_,?_⟩⟩
 ·
  intro y ⟨ht,hs0,hsr⟩
  have k2:y∈Zl c.R:=fun i=>by
   refine Fin.lastCases ?_ (fun j=>(ht j).trans_lt (by linarith[h4,u3])) i
   rw[abs_of_nonneg hs0];linarith[h4,u3]
  rcases eq_or_lt_of_le hs0 with h0 | hpos
  · exact frontier_subset_closure ((v6 y k2).2 h0.symm)
  · exact subset_closure ((u5 y k2).2 hpos)
 ·
  intro y _ a b;dsimp[h5];congr 1;exact Finset.sum_congr rfl fun k _ => mul_comm _ _
 ·
  intro a b;exact((ks a b).mono e).contDiffOn (Zs R).uniqueDiffOn
 ·
  intro y d ξ;have g8:y∈Zl c.R:=e d;have ho:y∈Zm R:=fun i=>(d i).le
  have qa:∑ a:Fin (m+2),∑ b:Fin (m+2),h5 y a b*ξ a*ξ b =
   |Matrix.det (J y)| * ∑ k:Fin (m+2),(∑ a:Fin (m+2),K y a k*ξ a)^2:=by
   rw[u8 y g8]
   have h1:∀ a b:Fin (m+2),h5 y a b*ξ a*ξ b =
    (hv*Matrix.det (J y))*∑ k:Fin (m+2),(K y a k*ξ a)*(K y b k*ξ b):=by
    intro a b;dsimp[h5];rw[Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
   simp_rw [h1,← Finset.mul_sum]
   congr 1
   trans ∑ k:Fin (m+2),∑ a:Fin (m+2),∑ b:Fin (m+2),(K y a k*ξ a)*(K y b k*ξ b)
   · trans ∑ a:Fin (m+2),∑ k:Fin (m+2),∑ b:Fin (m+2),(K y a k*ξ a)*(K y b k*ξ b)
     · exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
     · exact Finset.sum_comm
   · refine Finset.sum_congr rfl fun k _ => ?_
     rw[sq,Finset.sum_mul_sum]
  rw[qa];let w:Fin (m+2)->Z:=fun k=>∑ a:Fin (m+2),K y a k*ξ a
  have ko:∀(u v:Fin (m+2)->Z),
   (∑ i:Fin (m+2),u i*v i)^2<=(∑ i,(u i)^2)*(∑ i,(v i)^2) :=
   Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
  constructor
  ·
   have qo:∀ b:Fin (m+2),ξ b=∑ k:Fin (m+2),J y k b*w k:=by
    intro b;dsimp[w]
    simp_rw [Finset.mul_sum]
    rw[Finset.sum_comm]
    have h1:∀ a:Fin (m+2),(∑ k:Fin (m+2),J y k b*(K y a k*ξ a)) =
     (K y*J y) a b*ξ a:=by
     intro a;rw[Matrix.mul_apply,Finset.sum_mul]
     refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [h1,kk y g8,Matrix.one_apply]
    simp
   have h41:∑ b:Fin (m+2),(ξ b)^2<=((m+2:ℕ):Z)^2*CJ^2*∑ k:Fin (m+2),(w k)^2:=by
    calc ∑ b:Fin (m+2),(ξ b)^2
     _ = ∑ b:Fin (m+2),(∑ k:Fin (m+2),J y k b*w k)^2:=Finset.sum_congr rfl fun b _ => by rw[qo b]
     _ ≤ ∑ b:Fin (m+2),(∑ k:Fin (m+2),(J y k b)^2)*(∑ k:Fin (m+2),(w k)^2):=Finset.sum_le_sum fun b _ => ko (fun k=>J y k b) w
     _ ≤ ∑ _b:Fin (m+2),(((m+2:ℕ):Z)*CJ^2)*(∑ k:Fin (m+2),(w k)^2):=by
      refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      calc ∑ k:Fin (m+2),(J y k b)^2
       _ ≤ ∑ _k:Fin (m+2),CJ^2:=Finset.sum_le_sum fun k _ => by rw[← sq_abs (J y k b)];exact pow_le_pow_left₀ (abs_nonneg _) (h10 y ho k b) 2
       _ = ((m+2:ℕ):Z)*CJ^2:=by simp
     _ = ((m+2:ℕ):Z)^2*CJ^2*∑ k:Fin (m+2),(w k)^2:=by rw[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
   have ku:v4 <= |Matrix.det (J y)| := qg ho
   have qb:(0:Z) < ((m+2:ℕ):Z)^2*CJ^2:=by positivity
   calc lam0*∑ a:Fin (m+2),(ξ a)^2
    _ = v4*((∑ a:Fin (m+2),(ξ a)^2)/(((m+2:ℕ):Z)^2*CJ^2)):=by dsimp[lam0];ring
    _ ≤ v4*∑ k:Fin (m+2),(w k)^2:=mul_le_mul_of_nonneg_left ((div_le_iff₀ qb).2 (by linarith)) v5.le
    _ ≤ |Matrix.det (J y)| * ∑ k:Fin (m+2),(w k)^2:=mul_le_mul_of_nonneg_right ku (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  ·
   have h18:∑ k:Fin (m+2),(w k)^2<=((m+2:ℕ):Z)^2*CK^2*∑ a:Fin (m+2),(ξ a)^2:=by
    calc ∑ k:Fin (m+2),(w k)^2
     _ ≤ ∑ k:Fin (m+2),(∑ a:Fin (m+2),(K y a k)^2)*(∑ a:Fin (m+2),(ξ a)^2):=Finset.sum_le_sum fun k _ => ko (fun a=>K y a k) ξ
     _ ≤ ∑ _k:Fin (m+2),(((m+2:ℕ):Z)*CK^2)*(∑ a:Fin (m+2),(ξ a)^2):=by
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      calc ∑ a:Fin (m+2),(K y a k)^2
       _ ≤ ∑ _a:Fin (m+2),CK^2:=Finset.sum_le_sum fun a _ => by rw[← sq_abs (K y a k)];exact pow_le_pow_left₀ (abs_nonneg _) (h11 y ho a k) 2
       _ = ((m+2:ℕ):Z)*CK^2:=by simp
     _ = ((m+2:ℕ):Z)^2*CK^2*∑ a:Fin (m+2),(ξ a)^2:=by rw[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
   have ku : |Matrix.det (J y)| <= hn:=kf ho
   calc |Matrix.det (J y)| * ∑ k:Fin (m+2),(w k)^2
    _ ≤ hn*(((m+2:ℕ):Z)^2*CK^2*∑ a:Fin (m+2),(ξ a)^2):=mul_le_mul ku h18 (Finset.sum_nonneg fun _ _ => sq_nonneg _) kt.le
    _ = Lam0*∑ a:Fin (m+2),(ξ a)^2:=by dsimp[Lam0];ring
 ·
  intro a b w y d;let kp:Fin w.length->Fin (m+2):=fun r=>w.get r
  have h19:List.ofFn kp=w:=List.ofFn_get w
  have uk:ZF w (fun z=>h5 z a b) y =
   (iteratedFDeriv Z w.length (fun z=>h5 z a b) y) (fun r=>Zj (kp r)):=by
   rw[ZR (Zs R) (((ks a b).mono e).contDiffOn (Zs R).uniqueDiffOn) kp d,h19]
  rw[uk,← norm_eq_abs]
  have h1:‖(iteratedFDeriv Z w.length (fun z=>h5 z a b) y) (fun r=>Zj (kp r))‖ ≤
   ‖iteratedFDeriv Z w.length (fun z=>h5 z a b) y‖:=by
   have:=(iteratedFDeriv Z w.length (fun z=>h5 z a b) y).le_opNorm (fun r=>Zj (kp r))
   have ul:∏ r:Fin w.length,‖Zj (m:=m+2) (kp r)‖=1:=Finset.prod_eq_one fun r _ => by simp[Zj]
   simpa[ul] using this
  have h2:=uc (a,b) y (v9 (a,b) d) w.length
  have h3:MA (a,b)*BA (a,b)^w.length*(w.length.factorial:Z) ≤
   ge*km^w.length*(w.length.factorial:Z):=by
   have h29:BA (a,b)^w.length<=km^w.length:=pow_le_pow_left₀ (hc (a,b)).le (kn (a,b)) _;have h30:MA (a,b)*BA (a,b)^w.length<=ge*km^w.length:=mul_le_mul (kl (a,b)) h29 (pow_nonneg (hc (a,b)).le _) ka.le;exact mul_le_mul_of_nonneg_right h30 (Nat.cast_nonneg _)
  exact(h1.trans h2).trans h3
 ·
  intro U hp qz v ζ δ hδ gq qf
  let Ω:Set (ES (Fin (m+2))):={z | Y0 z∈D /\ |z (Fin.last (m+1))| < R}
  have k9:IsOpen Ω:=(g0.preimage Y0.continuous).inter (isOpen_lt (EuclideanSpace.proj (Fin.last (m+1))).continuous.abs continuous_const)
  have l:Zn (n:=m+1) R⊆Zl R:=fun y ⟨ht,hs0,hsr⟩ i=>by
   refine Fin.lastCases ?_ (fun j=>ht j) i
   rw[abs_of_pos hs0];exact hsr
  have q8:MapsTo f (Zn R) Ω:=by
   intro y ⟨ht,hs0,hsr⟩;have k2:y∈Zl c.R:=e (l ⟨ht,hs0,hsr⟩);refine⟨?_,?_⟩
   · rw[Y3]
     exact(u5 (YY y) (g6 c.R k2)).2 (by simpa[YY] using hs0)
   · rw[Y4];exact ht (Fin.last m)
  let k0:Set (ES (Fin (m+2))):=f '' Zn R
  have k5:k0=q1∩Ψ ⁻¹' Zn R:=by
   ext z;constructor
   · rintro ⟨y,d,rfl⟩
     exact⟨k8 (e (l d)),by rw[mem_preimage,k4 y (e (l d))];exact d⟩
   · rintro ⟨q9,hzH⟩;exact⟨Ψ z,hzH,g7 z q9⟩
  have h8:IsOpen k0:=by rw[k5];exact q2.continuousOn.isOpen_inter_preimage u2 (Zt R)
  have q5:k0⊆Ω:=by rintro _ ⟨y,d,rfl⟩;exact q8 d
  let q6:Set (ES (Fin (m+2))) :=
   {y | (∀ j:Fin (m+1),|y j.castSucc| <= R - δ)/\δ<=y (Fin.last (m+1))/\y (Fin.last (m+1))<=R - δ}
  have g9:q6⊆Zn R:=fun y ⟨ht,hs1,hs2⟩=>⟨fun j=>(ht j).trans_lt (by linarith),lt_of_lt_of_le hδ hs1,hs2.trans_lt (by linarith)⟩
  have qp:IK q6:=by
   have hcl:IC q6:=by
    have h1:IC {y:ES (Fin (m+2)) | ∀ j:Fin (m+1),|y j.castSucc| <= R - δ}:=by
     have:{y:ES (Fin (m+2)) | ∀ j:Fin (m+1),|y j.castSucc| <= R - δ}=⋂ j:Fin (m+1),{y | |y j.castSucc| <= R - δ}:=by ext y;simp
     rw[this];exact isClosed_iInter fun j=>isClosed_le (EuclideanSpace.proj j.castSucc).continuous.abs continuous_const
    have h2:IC {y:ES (Fin (m+2)) | δ<=y (Fin.last (m+1))}:=isClosed_le continuous_const (EuclideanSpace.proj (Fin.last (m+1))).continuous
    have h3:IC {y:ES (Fin (m+2)) | y (Fin.last (m+1))<=R - δ}:=isClosed_le (EuclideanSpace.proj (Fin.last (m+1))).continuous continuous_const
    exact h1.inter (h2.inter h3)
   exact(ZB R).of_isClosed_subset hcl (fun y d=>fun i=>(l (g9 d) i).le)
  let k6:Set (ES (Fin (m+2))):=f '' q6;have h9:IK k6:=qp.image_of_continuousOn (g4.continuousOn.mono (fun y d=>e (l (g9 d))))
  have g2:k6⊆k0:=image_mono g9
  have ha:∀ y∈Zn R,y ∉ q6->ζ y=0:=by
   intro y d k1;apply qf y d;simp only[q6,mem_ofPred_eq,not_and_or,not_forall,not_le] at k1
   rcases k1 with⟨j,hj⟩ | hs1 | hs2
   · exact Or.inl ⟨j,hj.le⟩
   · exact Or.inr (Or.inl hs1.le)
   · exact Or.inr (Or.inr hs2.le)
  let ψ:ES (Fin (m+2))->Z:=fun z=>if z∈k0 then ζ (Ψ z) else 0
  have g5:∀ z,z ∉ k6->ψ z=0:=by
   intro z k1;dsimp[ψ]
   split_ifs with k7
   · have um:Ψ z∈Zn R:=(k5 ▸ k7).2;have qd:Ψ z ∉ q6:=fun hK=>k1 ⟨Ψ z,hK,g7 z (k5 ▸ k7).1⟩
     exact ha (Ψ z) um qd
   · rfl
  have gj:ContDiff Z 1 ψ:=by
   rw[contDiff_iff_contDiffAt];intro z
   by_cases k7:z∈k0
   · have k3:ψ =ᶠ[nhds z] fun w=>ζ (Ψ w):=by
      filter_upwards[h8.mem_nhds k7] with w hw;simp[ψ,hw]
     have h1:ContDiffAt Z 1 ζ (Ψ z):=gq.contDiffAt ((Zt R).mem_nhds (k5 ▸ k7).2);have h2:ContDiffAt Z 1 Ψ z:=((q2 z (k5 ▸ k7).1).contDiffAt).of_le le_top;exact(h1.comp z h2).congr_of_eventuallyEq k3
   · have hb:z ∉ k6:=fun h=>k7 (g2 h)
     have k3:ψ =ᶠ[nhds z] fun _ => (0:Z):=by
      filter_upwards[h9.isClosed.isOpen_compl.mem_nhds hb] with w hw
      exact g5 w hw
     exact contDiffAt_const.congr_of_eventuallyEq k3
  have kb:∀ y∈Zn R,
   |(fderiv Z f y).det| * (∑ k:Fin (m+2),ZE k U (f y)*ZE k ψ (f y))=∑ a:Fin (m+2),∑ b:Fin (m+2),h5 y a b*ZE b v y*ZE a ζ y:=by
   intro y d;have g8:y∈Zl c.R:=e (l d);have gk:f y∈k0:=⟨y,d,rfl⟩;have qq:f y∈Ω:=q8 d
   have h20:DA v y:=((hp.differentiableOn (by simp)).differentiableAt (k9.mem_nhds qq)).comp y (g4 y g8).differentiableAt
   have un:DA ζ y:=(gq.differentiableOn (by simp)).differentiableAt ((Zt R).mem_nhds d)
   have gl:DA Ψ (f y):=(q2 (f y) (k8 g8)).differentiableAt
   have h31:∀ k:Fin (m+2),ZE k U (f y)=∑ b:Fin (m+2),K y b k*ZE b v y:=by
    intro k
    have k3:U =ᶠ[nhds (f y)] (v ∘ Ψ):=by
     filter_upwards[h8.mem_nhds gk] with z hz
     dsimp[v];change U z=U (f (Ψ z));rw[g7 z (k5 ▸ hz).1]
    have uo:HF v (fderiv Z v y) (Ψ (f y)):=by rw[k4 y g8];exact h20.hasFDerivAt
    have up:fderiv Z U (f y)=(fderiv Z v y).comp (fderiv Z Ψ (f y)):=by rw[k3.fderiv_eq,(uo.comp (f y) gl.hasFDerivAt).fderiv]
    have hs:fderiv Z Ψ (f y) (Zj k)=∑ b:Fin (m+2),K y b k•Zj b:=by ext r;simp[K,Zj,Finset.sum_apply,Pi.single_apply]
    change fderiv Z U (f y) (Zj k)=_;rw[up,ContinuousLinearMap.comp_apply,hs,map_sum]
    refine Finset.sum_congr rfl fun b _ => by simp[ZE]
   have h21:∀ k:Fin (m+2),ZE k ψ (f y)=∑ a:Fin (m+2),K y a k*ZE a ζ y:=by
    intro k
    have k3:ψ =ᶠ[nhds (f y)] (ζ ∘ Ψ):=by
     filter_upwards[h8.mem_nhds gk] with z hz;simp[ψ,hz]
    have qr:HF ζ (fderiv Z ζ y) (Ψ (f y)):=by rw[k4 y g8];exact un.hasFDerivAt
    have up:fderiv Z ψ (f y)=(fderiv Z ζ y).comp (fderiv Z Ψ (f y)):=by rw[k3.fderiv_eq,(qr.comp (f y) gl.hasFDerivAt).fderiv]
    have hs:fderiv Z Ψ (f y) (Zj k)=∑ a:Fin (m+2),K y a k•Zj a:=by ext r;simp[K,Zj,Finset.sum_apply,Pi.single_apply]
    change fderiv Z ψ (f y) (Zj k)=_;rw[up,ContinuousLinearMap.comp_apply,hs,map_sum]
    refine Finset.sum_congr rfl fun a _ => by simp[ZE]
   rw[Xj (fderiv Z f y)]
   have qs : |(Matrix.det fun i j=>((fderiv Z f y) (Zj j)) i)| = hv*Matrix.det (J y):=u8 y g8
   rw[qs]
   simp_rw [h31,h21]
   dsimp[h5]
   have h1:∀ a b:Fin (m+2),hv*Matrix.det (J y)*(∑ k:Fin (m+2),K y a k*K y b k)*ZE b v y*ZE a ζ y =
    (hv*Matrix.det (J y))*∑ k:Fin (m+2),(K y b k*ZE b v y)*(K y a k*ZE a ζ y):=by
    intro a b;rw[Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
   simp_rw [h1,← Finset.mul_sum]
   congr 1
   trans ∑ k:Fin (m+2),∑ a:Fin (m+2),∑ b:Fin (m+2),(K y b k*ZE b v y)*(K y a k*ZE a ζ y)
   · refine Finset.sum_congr rfl fun k _ => ?_
     rw[Finset.sum_mul_sum,Finset.sum_comm]
   · rw[Finset.sum_comm];refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have qt:∫ y in Zn R,∑ a:Fin (m+2),∑ b:Fin (m+2),h5 y a b*ZE b v y*ZE a ζ y =
   ∫ z in k0,∑ k:Fin (m+2),ZE k U z*ZE k ψ z:=by
   have uq:∫ y in Zn R,∑ a:Fin (m+2),∑ b:Fin (m+2),h5 y a b*ZE b v y*ZE a ζ y =
    ∫ y in Zn R,|(fderiv Z f y).det| • (∑ k:Fin (m+2),ZE k U (f y)*ZE k ψ (f y)) :=
    setIntegral_congr_fun (Zw R) fun y d=>(kb y d).symm
   rw[uq]
   have h32:InjOn f (Zn R):=fun y₁ hy₁ y₂ hy₂ hEq=>by have:=congrArg Ψ hEq;rwa[k4 y₁ (e (l hy₁)),k4 y₂ (e (l hy₂))] at this
   have ur:∀ y∈Zn R,HasFDerivWithinAt f (fderiv Z f y) (Zn R) y:=fun y d=>(g4 y (e (l d))).differentiableAt.hasFDerivAt.hasFDerivWithinAt
   exact(integral_image_eq_integral_abs_det_fderiv_smul volume (Zw R) ur h32 (fun z=>∑ k:Fin (m+2),ZE k U z*ZE k ψ z)).symm
  rw[qt];rcases h9.isBounded.subset_closedBall 0 with⟨M_big,h12⟩;let M:Z:=max M_big 0+2
  have h43:0 < M:=by dsimp[M];linarith[le_max_right M_big 0]
  have hf:∀ z∈k6,∀ k:Fin (m+2),|z k| <= M - 2:=by
   intro z hz k
   have h1:‖z‖<=M_big:=by simpa[dist_zero_right] using Metric.mem_closedBall.1 (h12 hz)
   have h2 : |z k| <= ‖z‖:=by simpa[norm_eq_abs] using PiLp.norm_apply_le z k
   dsimp[M];linarith[le_max_left M_big 0]
  let hk:Fin (m+2)->ES (Fin (m+2))->Z:=fun k z=>if z∈k0 then ZE k U z*ψ z else 0
  have q0:∀ k z,z ∉ k6->hk k z=0:=fun k z k1=>by
   dsimp[hk];split_ifs
   · rw[g5 z k1,mul_zero]
   · rfl
  have kv:∀ k:Fin (m+2),ContDiff Z 1 (hk k):=by
   intro k;rw[contDiff_iff_contDiffAt];intro z
   by_cases k7:z∈k0
   · have k3:hk k =ᶠ[nhds z] fun w=>ZE k U w*ψ w:=by
      filter_upwards[h8.mem_nhds k7] with w hw;simp[hk,hw]
     have qu:ContDiffAt Z 1 (ZE k U) z:=by
      let ev:(ES (Fin (m+2)) →L[Z] Z) →L[Z] Z:=C1 (Zj k)
      have kc:CD 1 (fderiv Z U) Ω:=hp.fderiv_of_isOpen k9 (by norm_num:(1:ℕ∞ω)+1<=2)
      exact(ev.contDiff.comp_contDiffOn kc).contDiffAt (k9.mem_nhds (q5 k7))
     exact(qu.mul (gj.contDiffAt)).congr_of_eventuallyEq k3
   · have hb:z ∉ k6:=fun h=>k7 (g2 h)
     have k3:hk k =ᶠ[nhds z] fun _ => (0:Z):=by
      filter_upwards[h9.isClosed.isOpen_compl.mem_nhds hb] with w hw
      exact q0 k w hw
     exact contDiffAt_const.congr_of_eventuallyEq k3
  have gm:∀ k z,z∈k0 →
   ZE k (hk k) z=ZE k (ZE k U) z*ψ z+ZE k U z*ZE k ψ z:=by
   intro k z k7
   have k3:hk k =ᶠ[nhds z] fun w=>ZE k U w*ψ w:=by
    filter_upwards[h8.mem_nhds k7] with w hw;simp[hk,hw]
   have h1:ZE k (hk k) z=ZE k (fun w=>ZE k U w*ψ w) z:=by simp only[ZE,k3.fderiv_eq]
   rw[h1]
   have h33:DA (ZE k U) z:=by
    let ev:(ES (Fin (m+2)) →L[Z] Z) →L[Z] Z:=C1 (Zj k)
    have kc:CD 1 (fderiv Z U) Ω:=hp.fderiv_of_isOpen k9 (by norm_num:(1:ℕ∞ω)+1<=2)
    exact((ev.contDiff.comp_contDiffOn kc).differentiableOn (by simp)).differentiableAt (k9.mem_nhds (q5 k7))
   have h34:DA ψ z:=(gj.differentiable (by simp)) z
   exact ZK h33 h34 k
  have kw:∀ k z,z ∉ k6->ZE k (hk k) z=0:=by
   intro k z k1
   have k3:hk k =ᶠ[nhds z] fun _ => (0:Z):=by
    filter_upwards[h9.isClosed.isOpen_compl.mem_nhds k1] with w hw
    exact q0 k w hw
   rw[ZE,k3.fderiv_eq,fderiv_const_apply];rfl
  have qv:∀ k:Fin (m+2),∫ z in Zl M,ZE k (hk k) z=0:=by
   intro k;rw[Zp]
   have v2:Continuous (ZE k (hk k)):=by
    let ev:(ES (Fin (m+2)) →L[Z] Z) →L[Z] Z:=C1 (Zj k)
    exact ev.continuous.comp ((kv k).continuous_fderiv (by simp))
   have qw:IntegrableOn (ZE k (hk k)) (Zk (fun _ => -M) (fun _ => M)) volume:=(v2.continuousOn.integrableOn_compact (ZB M)).mono_set (fun z hz i=>by rw[abs_le];exact⟨(hz i).1.le,(hz i).2.le⟩)
   refine Ym (fun _ => by linarith) (kv k).contDiffOn zero_lt_one k ?_ qw
   intro z _ h24;apply q0 k z;intro uv;have:=hf z uv k;rw[abs_le] at this
   rcases h24 with h1 | h2 <;> linarith
  have gn:∫ z in Zl M,∑ k:Fin (m+2),ZE k (hk k) z=0:=by
   have us:∀ k:Fin (m+2),IntegrableOn (ZE k (hk k)) (Zl M) volume:=fun k=>by
    let ev:(ES (Fin (m+2)) →L[Z] Z) →L[Z] Z:=C1 (Zj k)
    have v2:Continuous (ZE k (hk k)):=ev.continuous.comp ((kv k).continuous_fderiv (by simp))
    exact(v2.continuousOn.integrableOn_compact (ZB M)).mono_set (fun z hz i=>(hz i).le)
   rw[integral_finsetSum Finset.univ (fun k _ => us k)]
   exact Finset.sum_eq_zero fun k _ => qv k
  have kj:∫ z in k0,∑ k:Fin (m+2),ZE k U z*ZE k ψ z =
   ∫ z in Zl M,∑ k:Fin (m+2),ZE k (hk k) z:=by
   have kx:k6⊆Zl M:=fun z hz k=>lt_of_le_of_lt (hf z hz k) (by linarith)
   have h1:∫ z in k0,∑ k:Fin (m+2),ZE k U z*ZE k ψ z =
    ∫ z in k6,∑ k:Fin (m+2),ZE k U z*ZE k ψ z:=by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero h8.measurableSet.nullMeasurableSet g2 (Eventually.of_forall fun z ⟨k7,hznotK⟩=>?_)
    refine Finset.sum_eq_zero fun k _ => ?_
    have k3:ψ =ᶠ[nhds z] fun _ => (0:Z):=by
     filter_upwards[h9.isClosed.isOpen_compl.mem_nhds hznotK] with w hw
     exact g5 w hw
    have h35:ZE k ψ z=0:=by rw[ZE,k3.fderiv_eq,fderiv_const_apply];rfl
    rw[h35,mul_zero]
   have h2:∫ z in Zl M,∑ k:Fin (m+2),ZE k (hk k) z =
    ∫ z in k6,∑ k:Fin (m+2),ZE k (hk k) z :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (Zv M).nullMeasurableSet kx (Eventually.of_forall fun z ⟨_,hznotK⟩=>Finset.sum_eq_zero fun k _ => kw k z hznotK)
   rw[h1,h2];refine setIntegral_congr_fun h9.measurableSet fun z uv=>?_
   have k7:z∈k0:=g2 uv;have qe:z∈Ω:=q5 k7
   simp_rw [gm _ z k7,Finset.sum_add_distrib,← Finset.sum_mul]
   have h22:∑ k:Fin (m+2),ZE k (ZE k U) z=0:=by rw[← ZS k9 hp qe];exact qz z qe.1 qe.2
   rw[h22,zero_mul,zero_add]
  rw[kj,gn]
lemma Xl {k:ℕ} {R r:Z} (f:r < R)
 {g:ES (Fin k)->Z} (c:CO g (Zl R))
 (d:∀ y∈Zl R,y ∉ Zm r->g y=0) :
 IntegrableOn g (Zl R) volume:=by
 have e:Zm (m:=k) r⊆Zl R:=fun y hy j=>(hy j).trans_lt f
 have a:IntegrableOn g (Zm r) volume:=(c.mono e).integrableOn_compact (ZB r);rw[IntegrableOn]
 have b:Measure.restrict volume (Zl (m:=k) R) =
  Measure.restrict volume (Zm r)+Measure.restrict volume (Zl R \ Zm r):=by
  rw[← Measure.restrict_union disjoint_sdiff_self_right ((Zv R).diff (ZB r).measurableSet),union_diff_cancel e]
 rw[b];refine Integrable.add_measure a ((integrable_zero _ _ _).congr ?_)
 filter_upwards[ae_restrict_mem ((Zv R).diff (ZB r).measurableSet)] with y ⟨i,l⟩
 exact(d y i l).symm
lemma Xm {k:ℕ} {f:ES (Fin k)->Z}
 (d:ContDiff Z 2 f):Continuous (Laplacian.laplacian f):=by
 have c:Laplacian.laplacian f=fun z=>∑ i:Fin k,ZE i (ZE i f) z:=funext fun z=>ZS isOpen_univ d.contDiffOn (mem_univ z)
 rw[c];refine continuous_finset_sum Finset.univ fun i _ => ?_
 have a:ContDiff Z 1 (fderiv Z f):=contDiffOn_univ.1 (d.contDiffOn.fderiv_of_isOpen isOpen_univ (by norm_num:(1:ℕ∞ω)+1<=2))
 have b:ContDiff Z 1 (ZE i f):=(C1 (Zj i)).contDiff.comp a
 exact(C1 (Zj i)).continuous.comp (b.continuous_fderiv (by simp))
lemma Xn {k:ℕ} {U V:Set (ES (Fin k))} (f:IsOpen U) (n:IsOpen V) {x:ES (Fin k)} (a:∀ y∈V,x+y∈U) {u:ES (Fin k)->Z} (j:CD 2 u U) {y:ES (Fin k)} (l:y∈V) :
 Laplacian.laplacian (fun z=>u (x+z)) y=Laplacian.laplacian u (x+y):=by
 have e:CD 2 (fun z=>u (x+z)) V:=j.comp (contDiff_const.add contDiff_id).contDiffOn a
 rw[ZS n e l,ZS f j (a y l)]
 have m:∀ i:Fin k,∀ z∈V,ZE i (fun v=>u (x+v)) z=ZE i u (x+z):=by
  intro i z p
  have b:=(j.differentiableOn (by simp)).differentiableAt (f.mem_nhds (a z p))
  have c:HF (fun v:ES (Fin k)=>x+v) (ContinuousLinearMap.id Z _) z:=(hasFDerivAt_id z).const_add x
  change fderiv Z (u ∘ fun v=>x+v) z (Zj i)=_
  rw[(b.hasFDerivAt.comp z c).fderiv];rfl
 refine Finset.sum_congr rfl fun i _ => ?_
 rw[ZO n (m i) l i]
 have d:CD 1 (ZE i u) U:=(C1 (Zj i)).contDiff.comp_contDiffOn (j.fderiv_of_isOpen f (by norm_num:(1:ℕ∞ω)+1<=2))
 have b:=(d.differentiableOn (by simp)).differentiableAt (f.mem_nhds (a y l))
 have c:HF (fun v:ES (Fin k)=>x+v) (ContinuousLinearMap.id Z _) y:=(hasFDerivAt_id y).const_add x
 change fderiv Z (ZE i u ∘ fun v=>x+v) y (Zj i)=_
 rw[(b.hasFDerivAt.comp y c).fderiv];rfl
lemma Xo {k:ℕ} {f:ES (Fin k)->Z}
 {c:Z} {z:ES (Fin k)} (a:f =ᶠ[nhds z] fun _ => c) (i:Fin k) :
 ZE i f z=0:=by
 rw[ZE,a.fderiv_eq,fderiv_const_apply];rfl
lemma Xp {k:ℕ} {f:ES (Fin k)->Z}
 {c:Z} {z:ES (Fin k)} (b:f =ᶠ[nhds z] fun _ => c) (i:Fin k) :
 ZE i (ZE i f) z=0:=by
 have a:ZE i f =ᶠ[nhds z] fun _ => (0:Z):=by
  filter_upwards[b.eventually_nhds] with w d
  exact Xo d i
 exact Xo a i
def Xq (r:Z):Z:=ZT (8*(r - 5/8))*ZT (8*(3/8 - r))
lemma Xr (r:Z):0<=Xq r/\Xq r<=1:=by
 unfold Xq
 have h1:=ZW (8*(r - 5/8));have h2:=ZW (8*(3/8 - r));exact⟨mul_nonneg h1.1 h2.1,mul_le_one₀ h1.2 h2.1 h2.2⟩
lemma Xs {r:Z} (a:r<=1/4):Xq r=0:=by
 unfold Xq
 rw[ZV (by linarith:(1:Z)<=8*(3/8 - r)),mul_zero]
lemma Xt {r:Z} (a:3/4<=r):Xq r=0:=by
 unfold Xq
 rw[ZV (by linarith:(1:Z)<=8*(r - 5/8)),zero_mul]
lemma Xu {r:Z} (a:3/8<=r) (b:r<=5/8):Xq r=1:=by
 unfold Xq
 rw[ZU (by linarith),ZU (by linarith),mul_one]
lemma Xv:ContDiff Z ∞ Xq:=by
 unfold Xq
 exact(ZX.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul (ZX.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
def Xw (r:Z):Z:=1 - ZT (r - 1)
lemma Xx {r:Z} (a:r<=1):Xw r=0:=by
 unfold Xw;rw[ZU (by linarith),sub_self]
lemma Xy {r:Z} (a:2<=r):Xw r=1:=by
 unfold Xw;rw[ZV (by linarith),sub_zero]
lemma Xz:ContDiff Z ∞ Xw:=contDiff_const.sub (ZX.comp (contDiff_id.sub contDiff_const))
lemma XA {k:ℕ} (i:Fin k) {z:ES (Fin k)} (s:z≠0) :
 HasDerivAt (fun t:Z=>‖z+t•Zj i‖) (z i/‖z‖) 0:=by
 have c:0 < ‖z‖:=norm_pos_iff.2 s
 have d:(fun t:Z=>‖z+t•Zj i‖^2) =
  fun t=>‖z‖^2+2*(z i)*t+t^2:=by
  ext t;rw[EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  have e:∀ j:Fin k,‖(z+t•Zj i) j‖^2 =
   ‖z j‖^2+if j=i then 2*z i*t+t^2 else 0:=by
   intro j;rw[norm_eq_abs,sq_abs,norm_eq_abs,sq_abs]
   by_cases l:j=i
   · subst l;simp[Zj,PiLp.add_apply,PiLp.smul_apply];ring
   · simp[Zj,PiLp.add_apply,PiLp.smul_apply,l]
  simp_rw [e,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring
 have a:HasDerivAt (fun t:Z=>‖z+t•Zj i‖^2) (2*z i) 0:=by
  rw[d]
  have m:HasDerivAt (fun t:Z=>‖z‖^2+2*z i*t) (2*z i) 0:=by simpa using ((hasDerivAt_id (0:Z)).const_mul (2*z i)).const_add (‖z‖^2)
  have p:HasDerivAt (fun t:Z=>t^2) 0 0:=by simpa using hasDerivAt_pow 2 (0:Z)
  simpa[add_zero] using m.fun_add p
 have f:HasDerivAt sqrt (1/(2*sqrt (‖z‖^2))) (‖z+(0:Z)•Zj i‖^2):=by simpa using hasDerivAt_sqrt (sq_pos_of_pos c).ne'
 have b:=f.comp (0:Z) a
 have q:(sqrt ∘ fun t:Z=>‖z+t•Zj i‖^2)=fun t=>‖z+t•Zj i‖:=by ext t;exact sqrt_sq (norm_nonneg _)
 rw[q,sqrt_sq c.le] at b
 have n:1/(2*‖z‖)*(2*z i)=z i/‖z‖:=by field_simp[c.ne']
 rwa[n] at b
lemma XB {k:ℕ} {G:Z->Z} (hG:CD 2 G (Ioi 0))
 {y:ES (Fin k)} (q:y≠0) :
 Laplacian.laplacian (fun z:ES (Fin k)=>G ‖z‖) y=deriv (deriv G) ‖y‖+(((k:Z) - 1)/‖y‖)*deriv G ‖y‖:=by
 let U:Set (ES (Fin k)):={z | z≠0}
 have a:IsOpen U:=isOpen_ne
 have c:CD 2 (fun z:ES (Fin k)=>‖z‖) U:=fun z hz=>((contDiffAt_norm Z hz).of_le (by change ((2:ℕ∞):ℕ∞ω)<=((⊤:ℕ∞):ℕ∞ω);exact WithTop.coe_le_coe.2 le_top)).contDiffWithinAt
 have m:CD 2 (fun z:ES (Fin k)=>G ‖z‖) U:=hG.comp c (fun z hz=>norm_pos_iff.2 hz)
 rw[ZS a m q]
 have n:∀ r:Z,0 < r->DA G r:=fun r hr=>(hG.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds hr)
 have d:∀ r:Z,0 < r->DA (deriv G) r:=by
  intro r hr
  have h9:CD 1 (fderiv Z G) (Ioi 0):=hG.fderiv_of_isOpen isOpen_Ioi (by norm_num:(1:ℕ∞ω)+1<=2)
  have u:deriv G=fun s=>fderiv Z G s 1:=funext (Yx G)
  rw[u]
  exact(((C1 (1:Z)).contDiff.comp_contDiffOn h9).differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds hr)
 have h5:∀(i:Fin k) (z:ES (Fin k)),z∈U →
  ZE i (fun w=>G ‖w‖) z=deriv G ‖z‖*(z i/‖z‖):=by
  intro i z hz
  have k0:DA (fun w=>G ‖w‖) z:=(m.differentiableOn (by simp)).differentiableAt (a.mem_nhds hz)
  rw[ZG k0 i]
  have h1:HasDerivAt G (deriv G ‖z+(0:Z)•Zj i‖) ‖z+(0:Z)•Zj i‖:=by simpa using (n ‖z‖ (norm_pos_iff.2 hz)).hasDerivAt
  have hc:=h1.comp (0:Z) (XA i hz);simpa[Function.comp_def] using hc.deriv
 have h6:∀ i:Fin k,
  ZE i (ZE i (fun w=>G ‖w‖)) y=deriv (deriv G) ‖y‖*(y i/‖y‖)^2+deriv G ‖y‖*(1/‖y‖ - (y i)^2/‖y‖^3):=by
  intro i;rw[ZO a (fun z hz=>h5 i z hz) q i]
  have b:0 < ‖y‖:=norm_pos_iff.2 q
  have e:DA (fun w:ES (Fin k)=>‖w‖) y:=(c.differentiableOn (by simp)).differentiableAt (a.mem_nhds q)
  have j:DA (fun w:ES (Fin k)=>w i) y:=(EP i).differentiableAt
  have h0:DA (fun w:ES (Fin k)=>deriv G ‖w‖*(w i/‖w‖)) y:=by
   have u:(fun w:ES (Fin k)=>deriv G ‖w‖*(w i/‖w‖))=fun w=>deriv G ‖w‖*(w i*‖w‖⁻¹):=funext fun w=>by simp[div_eq_mul_inv]
   rw[u];exact((d ‖y‖ b).comp y e).mul (j.mul (e.inv b.ne'))
  rw[ZG h0 i];have v:=XA i q
  have h2:HasDerivAt (fun t:Z=>deriv G ‖y+t•Zj i‖)
   (deriv (deriv G) ‖y‖*(y i/‖y‖)) 0:=by
   have h1:HasDerivAt (deriv G) (deriv (deriv G) ‖y+(0:Z)•Zj i‖) ‖y+(0:Z)•Zj i‖:=by simpa using (d ‖y‖ b).hasDerivAt
   simpa[Function.comp_def] using h1.comp (0:Z) v
  have l:HasDerivAt (fun t:Z=>(y+t•Zj i) i) 1 0:=by
   have h7:(fun t:Z=>(y+t•Zj i) i)=fun t=>y i+t:=by ext t;simp[Zj,PiLp.add_apply,PiLp.smul_apply]
   rw[h7];exact(hasDerivAt_id (0:Z)).const_add (y i)
  have p:HasDerivAt (fun t:Z=>(y+t•Zj i) i/‖y+t•Zj i‖)
   ((1*‖y‖ - y i*(y i/‖y‖))/‖y‖^2) 0:=by
   simpa[zero_smul,add_zero] using l.fun_div v (by simpa using b.ne')
  have x:=h2.mul p;have k1:(fun t:Z=>deriv G ‖y+t•Zj i‖*((y+t•Zj i) i/‖y+t•Zj i‖))=((fun t:Z=>deriv G ‖y+t•Zj i‖)*fun t:Z=>(y+t•Zj i) i/‖y+t•Zj i‖):=rfl
  rw[k1,x.deriv];simp only[zero_smul,add_zero];field_simp[b.ne']
 simp_rw [h6,Finset.sum_add_distrib,← Finset.mul_sum]
 have b:‖y‖≠0:=(norm_pos_iff.2 q).ne'
 have f:∑ i:Fin k,(y i)^2=‖y‖^2:=by
  rw[EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by rw[norm_eq_abs,sq_abs]
 have h3:∑ i:Fin k,(y i/‖y‖)^2=1:=by
  simp_rw [div_pow,← Finset.sum_div,f]
  exact div_self (pow_ne_zero 2 b)
 have h4:∑ i:Fin k,(1/‖y‖ - (y i)^2/‖y‖^3)=((k:Z) - 1)/‖y‖:=by rw[Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.sum_div,f];field_simp[b]
 rw[h3,h4,mul_one,mul_comm (deriv G ‖y‖)]
lemma XC {k:ℕ} {f:ES (Fin k)->Z} (e:ContDiff Z 2 f) (c:Z) (y:ES (Fin k)) :
 Laplacian.laplacian (fun z=>f (c•z)) y=c^2*Laplacian.laplacian f (c•y):=by
 have b:ContDiff Z 2 (fun z:ES (Fin k)=>c•z):=(contDiff_const (c:=c)).smul contDiff_id
 have l:ContDiff Z 2 (fun z:ES (Fin k)=>f (c•z)):=e.comp b
 rw[ZS isOpen_univ l.contDiffOn (mem_univ y),ZS isOpen_univ e.contDiffOn (mem_univ (c•y)),Finset.mul_sum];refine Finset.sum_congr rfl fun i _ => ?_
 have j:∀ z,ZE i (fun w=>f (c•w)) z=c*ZE i f (c•z):=by
  intro z;have h1:HF (fun w:ES (Fin k)=>c•w) (c•ContinuousLinearMap.id Z _) z:=(hasFDerivAt_id z).const_smul c
  have hc:=(e.differentiable (by simp) (c•z)).hasFDerivAt.comp z h1
  change fderiv Z (f ∘ fun w=>c•w) z (Zj i)=_
  rw[hc.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul];rfl
 have m:ZE i (fun w=>f (c•w))=fun z=>c*ZE i f (c•z):=funext j
 rw[m]
 have d:DA (ZE i f) (c•y):=by
  let ev:(ES (Fin k) →L[Z] Z) →L[Z] Z:=C1 (Zj i)
  have n:ContDiff Z 1 (fderiv Z f):=contDiffOn_univ.1 (e.contDiffOn.fderiv_of_isOpen isOpen_univ (by norm_num:(1:ℕ∞ω)+1<=2))
  exact((ev.contDiff.comp n).differentiable (by simp)) (c•y)
 have h1:HF (fun w:ES (Fin k)=>c•w) (c•ContinuousLinearMap.id Z _) y:=(hasFDerivAt_id y).const_smul c
 have hc:=d.hasFDerivAt.comp y h1;have a:DA (fun w=>ZE i f (c•w)) y:=hc.differentiableAt
 rw[ZJ c a];change c*(fderiv Z (ZE i f ∘ fun w=>c•w) y (Zj i))=_
 rw[hc.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul];change c*(c*ZE i (ZE i f) (c•y))=_;ring
lemma XD {k:ℕ} (hk:0 < k) {ε:Z} (i:0 < ε) :
 let e:Z->Z:=fun r=>Xq (r/ε)
 let j:Z:=∫ s in (0:Z)..ε,s^(k - 1)*e s
 ∃(h_rad G_rad:Z->Z),ContDiff Z ∞ h_rad/\(∀ r:Z,r<=ε/4->h_rad r=j)/\(∀ r:Z,G_rad r=∫ t in r..ε,(t^(k - 1))⁻¹*h_rad t)/\CD 2 G_rad (Ioi 0)/\(∀ r:Z,0 < r->deriv (deriv G_rad) r+(((k:Z) - 1)/r)*deriv G_rad r=e r)/\(∀ r:Z,3*ε/4<=r->G_rad r=0):=by
 intro e j;have b:ContDiff Z ∞ e:=Xv.comp (contDiff_id.div_const ε)
 have m:∀ r,r<=ε/4->e r=0:=fun r hr=>Xs ((div_le_iff₀ i).2 (by linarith))
 have l:∀ r,3*ε/4<=r->e r=0:=fun r hr=>Xt ((le_div_iff₀ i).2 (by linarith))
 let h_rad:Z->Z:=fun r=>∫ s in r..ε,s^(k - 1)*e s
 have c:∀ r:Z,HasDerivAt h_rad (-(r^(k - 1)*e r)) r:=fun r=>by
  have a:Continuous (fun s:Z=>s^(k - 1)*e s):=(continuous_pow (k - 1)).mul b.continuous
  exact intervalIntegral.integral_hasDerivAt_left (a.intervalIntegrable r ε) (a.stronglyMeasurableAtFilter volume (nhds r)) a.continuousAt
 have d:ContDiff Z ∞ h_rad:=by
  have w:ContDiff Z ∞ (fun r:Z=>-(r^(k - 1)*e r)):=((contDiff_id.pow (k - 1)).mul b).neg
  have k3:deriv h_rad=fun r=>-(r^(k - 1)*e r):=funext fun r=>(c r).deriv
  rw[contDiff_infty];intro n
  cases n with
  | zero =>
   rw[Nat.cast_zero,contDiff_zero];exact continuous_iff_continuousAt.2 fun r=>(c r).continuousAt
  | succ n =>
   rw[Nat.cast_add,Nat.cast_one,contDiff_succ_iff_deriv]
   refine⟨fun r=>(c r).differentiableAt,by simp,?_⟩
   rw[k3];exact w.of_le (WithTop.coe_le_coe.2 le_top)
 have p:∀ r:Z,r<=ε/4->h_rad r=j:=fun r hr=>by
  dsimp[h_rad,j];have a:Continuous (fun s:Z=>s^(k - 1)*e s):=(continuous_pow (k - 1)).mul b.continuous
  have k4:=intervalIntegral.integral_add_adjacent_intervals (a.intervalIntegrable (μ:=volume) 0 r) (a.intervalIntegrable (μ:=volume) r ε)
  have k8:∫ s in (0:Z)..r,s^(k - 1)*e s=0:=by
   rw[intervalIntegral.integral_congr (g:=fun _ => (0:Z)) fun s hs=>by
    have h6:s<=ε/4:=by
     rw[mem_uIcc] at hs;rcases hs with⟨_,h2⟩ | ⟨_,h2⟩ <;> linarith
    rw[m s h6,mul_zero]]
   exact intervalIntegral.integral_zero
  linarith
 have y:∀ r:Z,3*ε/4<=r->h_rad r=0:=fun r hr=>by
  dsimp[h_rad]
  rw[intervalIntegral.integral_congr (g:=fun _ => (0:Z)) fun s hs=>by
   have h7:3*ε/4<=s:=by
    rw[mem_uIcc] at hs;rcases hs with⟨v,_⟩ | ⟨v,_⟩ <;> linarith
   rw[l s h7,mul_zero]]
  exact intervalIntegral.integral_zero
 let G_rad:Z->Z:=fun r=>∫ t in r..ε,(t^(k - 1))⁻¹*h_rad t
 have f:∀ r:Z,0 < r->HasDerivAt G_rad (-((r^(k - 1))⁻¹*h_rad r)) r:=fun r hr=>by
  have a:CO (fun t:Z=>(t^(k - 1))⁻¹*h_rad t) (Ioi 0):=((continuousOn_id.pow (k - 1)).inv₀ fun t ht=>pow_ne_zero _ (mem_Ioi.1 ht).ne').mul d.continuous.continuousOn
  have h8:uIcc r ε⊆Ioi 0:=fun t ht=>by
   rw[mem_uIcc] at ht;rcases ht with⟨v,_⟩ | ⟨v,_⟩ <;> exact mem_Ioi.2 (by linarith)
  exact intervalIntegral.integral_hasDerivAt_left (a.mono h8).intervalIntegrable (a.stronglyMeasurableAtFilter isOpen_Ioi r hr) (a.continuousAt (isOpen_Ioi.mem_nhds hr))
 have h9:CD 2 G_rad (Ioi 0):=by
  have z:CD 1 (fun r:Z=>-((r^(k - 1))⁻¹*h_rad r)) (Ioi 0):=(((contDiffOn_id.pow (k - 1)).inv fun r hr=>pow_ne_zero _ (mem_Ioi.1 hr).ne').mul (d.contDiffOn.of_le (WithTop.coe_le_coe.2 le_top))).neg
  intro r hr
  have k5:ContDiffAt Z 2 G_rad r:=by
   rw[show (2:ℕ∞ω)=((1:ℕ):ℕ∞ω)+1 by norm_num,contDiffAt_succ_iff_hasFDerivAt]
   refine⟨fun s=>ContinuousLinearMap.smulRight (1:Z →L[Z] Z) (-((s^(k - 1))⁻¹*h_rad s)),⟨Ioi 0,isOpen_Ioi.mem_nhds hr,fun s hs=>(f s hs).hasFDerivAt⟩,?_⟩
   exact((ContinuousLinearMap.smulRightL Z Z Z (1:Z →L[Z] Z)).contDiff.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt.comp r (z.contDiffAt (isOpen_Ioi.mem_nhds hr))
  exact k5.contDiffWithinAt
 have h0:∀ r:Z,0 < r →
  deriv (deriv G_rad) r+(((k:Z) - 1)/r)*deriv G_rad r=e r:=fun r hr=>by
  have k6:deriv G_rad =ᶠ[nhds r] fun s:Z=>-((s^(k - 1))⁻¹*h_rad s):=by
   filter_upwards[isOpen_Ioi.mem_nhds hr] with s hs;exact(f s hs).deriv
  rw[k6.deriv_eq,(f r hr).deriv]
  have h3:HasDerivAt (fun s:Z=>(s^(k - 1))⁻¹)
   (-(((k - 1:ℕ):Z)*r^(k - 2))/(r^(k - 1))^2) r:=by
   have v:HasDerivAt (fun s:Z=>s^(k - 1)) (((k - 1:ℕ):Z)*r^(k - 1 - 1)) r:=hasDerivAt_pow (k - 1) r
   have h2:=v.inv (pow_ne_zero (k - 1) hr.ne');change HasDerivAt (fun s:Z=>(s^(k - 1))⁻¹) _ r at h2
   simpa[Nat.sub_sub] using h2
  have h4:HasDerivAt (fun s:Z=>-((s^(k - 1))⁻¹*h_rad s)) (-((-(((k - 1:ℕ):Z)*r^(k - 2))/(r^(k - 1))^2)*h_rad r+(r^(k - 1))⁻¹*(-(r^(k - 1)*e r)))) r:=(h3.mul (c r)).neg
  rw[h4.deriv];have x:r^(k - 1)≠0:=pow_ne_zero (k - 1) hr.ne'
  have k2:((k - 1:ℕ):Z)=(k:Z) - 1:=by rw[Nat.cast_sub (by omega:1<=k),Nat.cast_one]
  rw[k2]
  by_cases k7:k=1
  · subst k7;simp
  · have k9:2<=k:=by omega
    have q:r*r^(k - 2)=r^(k - 1):=by rw[← pow_succ',show k - 2+1=k - 1 by omega]
    have u:r^(k - 2)=r^(k - 1)/r:=by rw[← q];field_simp[hr.ne']
    rw[u];field_simp[hr.ne',x];ring
 have h5:∀ r:Z,3*ε/4<=r->G_rad r=0:=fun r hr=>by
  dsimp[G_rad]
  rw[intervalIntegral.integral_congr (g:=fun _ => (0:Z)) fun t ht=>by
   have k0:3*ε/4<=t:=by
    rw[mem_uIcc] at ht;rcases ht with⟨v,_⟩ | ⟨v,_⟩ <;> linarith
   rw[y t k0,mul_zero]]
  exact intervalIntegral.integral_zero
 exact⟨h_rad,G_rad,d,p,fun _ => rfl,h9,h0,h5⟩
lemma XE {k:ℕ} (hk:0 < k) :
 let a:Z->Z:=fun r=>∫ s in r..(2:Z),(s^(k - 1))⁻¹
 ∃ K₀:ES (Fin k)->Z,(∀ z,K₀ z=if ‖z‖<=1/2 then 0 else Xw ‖z‖*a ‖z‖)/\ContDiff Z 2 K₀/\Continuous (Laplacian.laplacian K₀)/\(∀ z:ES (Fin k),(‖z‖ < 1\/2 < ‖z‖)->Laplacian.laplacian K₀ z=0):=by
 intro a
 have b:∀ r:Z,0 < r->HasDerivAt a (-((r^(k - 1))⁻¹)) r:=fun r hr=>by
  have p:CO (fun s:Z=>(s^(k - 1))⁻¹) (Ioi 0):=(continuousOn_id.pow (k - 1)).inv₀ fun s hs=>pow_ne_zero _ (mem_Ioi.1 hs).ne'
  have h6:uIcc r 2⊆Ioi 0:=fun s hs=>by
   rw[mem_uIcc] at hs;rcases hs with⟨h1,_⟩ | ⟨h1,_⟩ <;> exact mem_Ioi.2 (by linarith)
  exact intervalIntegral.integral_hasDerivAt_left (p.mono h6).intervalIntegrable (p.stronglyMeasurableAtFilter isOpen_Ioi r hr) (p.continuousAt (isOpen_Ioi.mem_nhds hr))
 have d:CD 2 a (Ioi 0):=by
  have u:CD 1 (fun r:Z=>-((r^(k - 1))⁻¹)) (Ioi 0):=((contDiffOn_id.pow (k - 1)).inv fun r hr=>pow_ne_zero _ (mem_Ioi.1 hr).ne').neg
  intro r hr
  have k3:ContDiffAt Z 2 a r:=by
   rw[show (2:ℕ∞ω)=((1:ℕ):ℕ∞ω)+1 by norm_num,contDiffAt_succ_iff_hasFDerivAt]
   refine⟨fun s=>ContinuousLinearMap.smulRight (1:Z →L[Z] Z) (-((s^(k - 1))⁻¹)),⟨Ioi 0,isOpen_Ioi.mem_nhds hr,fun s hs=>(b s hs).hasFDerivAt⟩,?_⟩
   exact((ContinuousLinearMap.smulRightL Z Z Z (1:Z →L[Z] Z)).contDiff.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt.comp r (u.contDiffAt (isOpen_Ioi.mem_nhds hr))
  exact k3.contDiffWithinAt
 have q:∀ r:Z,0 < r->deriv (deriv a) r+(((k:Z) - 1)/r)*deriv a r=0:=fun r hr=>by
  have e:deriv a =ᶠ[nhds r] fun s:Z=>-((s^(k - 1))⁻¹):=by
   filter_upwards[isOpen_Ioi.mem_nhds hr] with s hs;exact(b s hs).deriv
  rw[e.deriv_eq,(b r hr).deriv]
  have h4:HasDerivAt (fun s:Z=>(s^(k - 1))⁻¹)
   (-(((k - 1:ℕ):Z)*r^(k - 2))/(r^(k - 1))^2) r:=by
   have h2:=(hasDerivAt_pow (k - 1) r).inv (pow_ne_zero (k - 1) hr.ne');change HasDerivAt (fun s:Z=>(s^(k - 1))⁻¹) _ r at h2
   simpa[Nat.sub_sub] using h2
  have h5:HasDerivAt (fun s:Z=>-(s^(k - 1))⁻¹) (-(-(((k - 1:ℕ):Z)*r^(k - 2))/(r^(k - 1))^2)) r:=h4.neg
  rw[h5.deriv];have h0:r^(k - 1)≠0:=pow_ne_zero (k - 1) hr.ne'
  have k0:((k - 1:ℕ):Z)=(k:Z) - 1:=by rw[Nat.cast_sub (by omega:1<=k),Nat.cast_one]
  rw[k0]
  by_cases k4:k=1
  · subst k4;simp
  · have k7:2<=k:=by omega
    have x:r*r^(k - 2)=r^(k - 1):=by rw[← pow_succ',show k - 2+1=k - 1 by omega]
    have y:r^(k - 2)=r^(k - 1)/r:=by rw[← x];field_simp[hr.ne']
    rw[y];field_simp[hr.ne',h0];ring
 let K₀:ES (Fin k)->Z:=fun z=>if ‖z‖<=1/2 then 0 else Xw ‖z‖*a ‖z‖
 have c:ContDiff Z 2 K₀:=by
  rw[contDiff_iff_contDiffAt];intro z
  by_cases hz:‖z‖ < 1
  · have e:K₀ =ᶠ[nhds z] fun _ => (0:Z):=by
     filter_upwards[continuous_norm.continuousAt.preimage_mem_nhds (Iio_mem_nhds hz)] with w f
     dsimp[K₀];split_ifs
     · rfl
     · rw[Xx (mem_Iio.1 f).le,zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq e
  · push Not at hz
    have h9:0 < ‖z‖:=by linarith
    have e:K₀ =ᶠ[nhds z] fun w=>Xw ‖w‖*a ‖w‖:=by
     filter_upwards[continuous_norm.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by linarith:(1/2:Z) < ‖z‖))] with w f
     dsimp[K₀];rw[if_neg (not_le.2 (mem_Ioi.1 f))]
    have m:ContDiffAt Z 2 (fun w:ES (Fin k)=>‖w‖) z:=(contDiffAt_norm Z (norm_pos_iff.1 h9)).of_le (by change ((2:ℕ∞):ℕ∞ω)<=((⊤:ℕ∞):ℕ∞ω);exact WithTop.coe_le_coe.2 le_top)
    have h1:ContDiffAt Z 2 (fun w:ES (Fin k)=>Xw ‖w‖) z:=(Xz.of_le (by change ((2:ℕ∞):ℕ∞ω)<=((⊤:ℕ∞):ℕ∞ω);exact WithTop.coe_le_coe.2 le_top)).contDiffAt.comp z m
    have h2:ContDiffAt Z 2 (fun w:ES (Fin k)=>a ‖w‖) z:=(d.contDiffAt (isOpen_Ioi.mem_nhds h9)).comp z m
    exact(h1.mul h2).congr_of_eventuallyEq e
 have j:Continuous (Laplacian.laplacian K₀):=Xm c
 have l:∀ z:ES (Fin k),(‖z‖ < 1\/2 < ‖z‖)->Laplacian.laplacian K₀ z=0:=by
  intro z h8
  rcases h8 with hlt | hgt
  · have e:K₀ =ᶠ[nhds z] fun _ => (0:Z):=by
     filter_upwards[continuous_norm.continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt)] with w f
     dsimp[K₀];split_ifs
     · rfl
     · rw[Xx (mem_Iio.1 f).le,zero_mul]
    rw[ZS isOpen_univ c.contDiffOn (mem_univ z)];exact Finset.sum_eq_zero fun i _ => Xp e i
  · have e:K₀ =ᶠ[nhds z] fun w=>a ‖w‖:=by
     filter_upwards[continuous_norm.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hgt)] with w f
     have k5:2 < ‖w‖:=mem_Ioi.1 f
     dsimp[K₀];rw[if_neg (by linarith),Xy k5.le,one_mul]
    have n:IsOpen {w:ES (Fin k) | 2 < ‖w‖}:=isOpen_lt continuous_const continuous_norm
    have h7:CD 2 (fun w:ES (Fin k)=>a ‖w‖) {w | 2 < ‖w‖}:=d.comp (fun w f=>((contDiffAt_norm Z (norm_pos_iff.1 (by have:2 < ‖w‖:=f;linarith))).of_le (by change ((2:ℕ∞):ℕ∞ω)<=((⊤:ℕ∞):ℕ∞ω);exact WithTop.coe_le_coe.2 le_top)).contDiffWithinAt) (fun w f=>by have:2 < ‖w‖:=f;exact mem_Ioi.2 (by linarith))
    have h3:Laplacian.laplacian K₀ z=Laplacian.laplacian (fun w:ES (Fin k)=>a ‖w‖) z:=by
     rw[ZS n (c.contDiffOn.mono (subset_univ _)) hgt,ZS n h7 hgt];refine Finset.sum_congr rfl fun i _ => ?_
     have k1:ZE i K₀ =ᶠ[nhds z] ZE i (fun w:ES (Fin k)=>a ‖w‖):=by
      filter_upwards[e.eventually_nhds] with w f
      have k6:K₀ =ᶠ[nhds w] fun v=>a ‖v‖:=f
      simp only[ZE,k6.fderiv_eq]
     simp only[ZE,k1.fderiv_eq]
    rw[h3,XB d (norm_pos_iff.1 (by linarith))]
    exact q ‖z‖ (by linarith)
 exact⟨K₀,fun _ => rfl,c,j,l⟩
lemma XF {k:ℕ} (hk:0 < k) {ε:Z} (h4:0 < ε) :
 let φ:Z->Z:=fun r=>Xq (r/ε)
 let g3:Z:=∫ y in Zl (m:=k) ε,φ ‖y‖
 0 < g3/\∀(w:ES (Fin k)->Z),CD 2 w (Zl ε)->(∀ y∈Zl ε,Laplacian.laplacian w y=0)->w 0=g3⁻¹*∫ y in Zl (m:=k) ε,w y*φ ‖y‖:=by
 intro φ g3;have k7:ContDiff Z ∞ φ:=Xv.comp (contDiff_id.div_const ε);have u6:∀ r,0<=φ r:=fun r=>(Xr (r/ε)).1
 have hb:∀ r,r<=ε/4->φ r=0:=fun r hr=>Xs ((div_le_iff₀ h4).2 (by linarith))
 have v2:∀ r,3*ε/4<=r->φ r=0:=fun r hr=>Xt ((le_div_iff₀ h4).2 (by linarith))
 let e:Z:=∫ s in (0:Z)..ε,s^(k - 1)*φ s
 rcases XD (k:=k) hk h4 with
  ⟨h_rad,G_rad,hh_smooth,hh_const,hG_def,hG_c2,hG_ode,hG_all⟩
 let kf:Z->Z:=fun r=>∫ s in r..(2:Z),(s^(k - 1))⁻¹
 rcases XE (k:=k) hk with⟨d,q6,h7,f,h3⟩
 have u0:∀(w:ES (Fin k)->Z),CD 2 w (Zl ε)->(∀ y∈Zl ε,Laplacian.laplacian w y=0) →
  (∫ y in Zl ε,w y*φ ‖y‖)+e*(w 0*∫ z in Zl (m:=k) 2,Laplacian.laplacian d z)=0:=by
  intro w u q0
  have kg:∀ δ:Z,0 < δ->δ < ε/16 →
   (∫ y in Zl ε,w y*φ ‖y‖)+e*∫ z in Zl (m:=k) 2,w (δ•z)*Laplacian.laplacian d z=0:=by
   intro δ p gy
   let ψ:ES (Fin k)->Z:=fun y =>
    if ‖y‖<=δ/2 then G_rad (2*δ)
    else G_rad (2*δ)+Xw (‖y‖/δ)*(G_rad ‖y‖ - G_rad (2*δ))
   have q1:∀ y:ES (Fin k),‖y‖<=2*δ →
    ψ y=G_rad (2*δ)+e*(δ*(δ^(k - 1))⁻¹)*d (δ⁻¹•y):=by
    intro y l
    have g4:‖δ⁻¹•y‖=‖y‖/δ:=by rw[norm_smul,norm_of_nonneg (inv_nonneg.2 p.le),inv_mul_eq_div]
    by_cases u7:‖y‖<=δ/2
    · have go:‖δ⁻¹•y‖<=1/2:=by rw[g4];exact(div_le_iff₀ p).2 (by linarith)
      dsimp[ψ];rw[if_pos u7,q6,if_pos go];ring
    · push Not at u7
      have k9:¬ ‖δ⁻¹•y‖<=1/2:=by rw[g4,not_le];exact(lt_div_iff₀ p).2 (by linarith)
      dsimp[ψ];rw[if_neg (not_le.2 u7),q6,if_neg k9,g4]
      have hv:G_rad ‖y‖ - G_rad (2*δ)=e*(δ*(δ^(k - 1))⁻¹)*kf (‖y‖/δ):=by
       rw[hG_def,hG_def];dsimp[kf];have v3:CO (fun t:Z=>(t^(k - 1))⁻¹*h_rad t) (Ioi 0):=((continuousOn_id.pow (k - 1)).inv₀ fun t ht=>pow_ne_zero _ (mem_Ioi.1 ht).ne').mul hh_smooth.continuous.continuousOn
       have u8:IntervalIntegrable (fun t:Z=>(t^(k - 1))⁻¹*h_rad t) volume ‖y‖ (2*δ):=(v3.mono fun t ht=>mem_Ioi.2 (by rw[uIcc_of_le l] at ht;linarith[ht.1])).intervalIntegrable
       have u9:IntervalIntegrable (fun t:Z=>(t^(k - 1))⁻¹*h_rad t) volume (2*δ) ε:=(v3.mono fun t ht=>mem_Ioi.2 (by rw[uIcc_of_le (by linarith)] at ht;linarith[ht.1])).intervalIntegrable
       have gp:=intervalIntegral.integral_add_adjacent_intervals u8 u9
       have gc:(∫ t in ‖y‖..ε,(t^(k - 1))⁻¹*h_rad t) - (∫ t in (2*δ)..ε,(t^(k - 1))⁻¹*h_rad t)=∫ t in ‖y‖..(2*δ),(t^(k - 1))⁻¹*h_rad t:=by linarith
       rw[gc]
       have kh:∫ t in ‖y‖..(2*δ),(t^(k - 1))⁻¹*h_rad t =
        ∫ t in ‖y‖..(2*δ),e*(t^(k - 1))⁻¹ :=
        intervalIntegral.integral_congr fun t ht=>by rw[uIcc_of_le l] at ht;rw[hh_const t (by linarith[ht.2]),mul_comm]
       rw[kh,intervalIntegral.integral_const_mul];have g5:=intervalIntegral.integral_comp_mul_left (fun t:Z=>(t^(k - 1))⁻¹) (a:=‖y‖/δ) (b:=2) p.ne'
       rw[mul_div_cancel₀ _ p.ne',mul_comm δ 2] at g5
       have ki:(fun s:Z=>((δ*s)^(k - 1))⁻¹)=fun s=>(δ^(k - 1))⁻¹*(s^(k - 1))⁻¹:=by ext s;rw[mul_pow,mul_inv]
       rw[ki,intervalIntegral.integral_const_mul,smul_eq_mul] at g5;have kj:=congrArg (fun v=>δ*v) g5
       have hw:δ*(δ⁻¹*∫ x in ‖y‖..2*δ,(x^(k - 1))⁻¹)=∫ x in ‖y‖..2*δ,(x^(k - 1))⁻¹:=by rw[← mul_assoc,mul_inv_cancel₀ p.ne',one_mul]
       rw[hw] at kj;rw[← kj];ring
      rw[hv];ring
   have q2:∀ y:ES (Fin k),2*δ<=‖y‖->ψ y=G_rad ‖y‖:=fun y l=>by
    dsimp[ψ]
    rw[if_neg (by linarith),Xy ((le_div_iff₀ p).2 (by linarith)),one_mul,add_sub_cancel]
   have k1:ContDiff Z 2 (fun z:ES (Fin k)=>δ⁻¹•z):=(contDiff_const (c:=δ⁻¹)).smul contDiff_id
   have h8:ContDiff Z 2 ψ:=by
    rw[contDiff_iff_contDiffAt];intro y
    by_cases hq:‖y‖ < 2*δ
    · have k4:ψ =ᶠ[nhds y] fun z=>G_rad (2*δ)+e*(δ*(δ^(k - 1))⁻¹)*d (δ⁻¹•z):=by
       filter_upwards[continuous_norm.continuousAt.preimage_mem_nhds (Iio_mem_nhds hq)] with z hz
       exact q1 z (mem_Iio.1 hz).le
      have hc:ContDiff Z 2 (fun z:ES (Fin k) =>
       G_rad (2*δ)+e*(δ*(δ^(k - 1))⁻¹)*d (δ⁻¹•z)) :=
       contDiff_const.add (contDiff_const.mul (h7.comp k1))
      exact hc.contDiffAt.congr_of_eventuallyEq k4
    · push Not at hq
      have k9:δ < ‖y‖:=by linarith
      have k4:ψ =ᶠ[nhds y] fun z=>G_rad (2*δ)+Xw (‖z‖/δ)*(G_rad ‖z‖ - G_rad (2*δ)):=by
       filter_upwards[continuous_norm.continuousAt.preimage_mem_nhds (Ioi_mem_nhds k9)] with z hz
       have v4:δ < ‖z‖:=hz
       dsimp[ψ];rw[if_neg (by linarith)]
      have u1:ContDiffAt Z 2 (fun z:ES (Fin k)=>‖z‖) y:=(contDiffAt_norm Z (norm_pos_iff.1 (by linarith))).of_le (by change ((2:ℕ∞):ℕ∞ω)<=((⊤:ℕ∞):ℕ∞ω);exact WithTop.coe_le_coe.2 le_top)
      have h1:ContDiffAt Z 2 (fun z:ES (Fin k)=>Xw (‖z‖/δ)) y:=((Xz.comp (contDiff_id.div_const δ)).of_le (by change ((2:ℕ∞):ℕ∞ω)<=((⊤:ℕ∞):ℕ∞ω);exact WithTop.coe_le_coe.2 le_top)).contDiffAt.comp y u1
      have h2:ContDiffAt Z 2 (fun z:ES (Fin k)=>G_rad ‖z‖) y:=(hG_c2.contDiffAt (isOpen_Ioi.mem_nhds (by linarith:(0:Z) < ‖y‖))).comp y u1
      exact(contDiffAt_const.add (h1.mul (h2.sub contDiffAt_const))).congr_of_eventuallyEq k4
   have hx:∀ y:ES (Fin k),
    Laplacian.laplacian ψ y=φ ‖y‖+e*(δ^k)⁻¹*Laplacian.laplacian d (δ⁻¹•y):=by
    have q3:∀ y:ES (Fin k),‖y‖≠2*δ →
     Laplacian.laplacian ψ y=φ ‖y‖+e*(δ^k)⁻¹*Laplacian.laplacian d (δ⁻¹•y):=by
     intro y ha
     rcases lt_or_gt_of_ne ha with hq | k9
     · rw[hb ‖y‖ (by linarith),zero_add]
       have k4:ψ =ᶠ[nhds y] fun z=>G_rad (2*δ)+e*(δ*(δ^(k - 1))⁻¹)*d (δ⁻¹•z):=by
        filter_upwards[continuous_norm.continuousAt.preimage_mem_nhds (Iio_mem_nhds hq)] with z hz
        exact q1 z (mem_Iio.1 hz).le
       have v5:ContDiff Z 2 (fun z:ES (Fin k) =>
        G_rad (2*δ)+e*(δ*(δ^(k - 1))⁻¹)*d (δ⁻¹•z)) :=
        contDiff_const.add (contDiff_const.mul (h7.comp k1))
       have g8:Laplacian.laplacian ψ y =
        Laplacian.laplacian (fun z=>G_rad (2*δ)+e*(δ*(δ^(k - 1))⁻¹)*d (δ⁻¹•z)) y:=by
        rw[ZS isOpen_univ h8.contDiffOn (mem_univ y),ZS isOpen_univ v5.contDiffOn (mem_univ y)];refine Finset.sum_congr rfl fun i _ => ?_
        have he:ZE i ψ =ᶠ[nhds y] ZE i (fun z=>G_rad (2*δ)+e*(δ*(δ^(k - 1))⁻¹)*d (δ⁻¹•z)):=by
         filter_upwards[k4.eventually_nhds] with z hz
         have v4:ψ =ᶠ[nhds z] fun v=>G_rad (2*δ)+e*(δ*(δ^(k - 1))⁻¹)*d (δ⁻¹•v):=hz
         simp only[ZE,v4.fderiv_eq]
        simp only[ZE,he.fderiv_eq]
       rw[g8]
       have hf:Laplacian.laplacian (fun z=>G_rad (2*δ)+e*(δ*(δ^(k - 1))⁻¹)*d (δ⁻¹•z)) y =
        e*(δ*(δ^(k - 1))⁻¹)*Laplacian.laplacian (fun z=>d (δ⁻¹•z)) y:=by
        have ka:CD 2 (fun z:ES (Fin k)=>d (δ⁻¹•z)) univ:=(h7.comp k1).contDiffOn
        rw[ZS isOpen_univ v5.contDiffOn (mem_univ y),ZS isOpen_univ ka (mem_univ y),Finset.mul_sum];refine Finset.sum_congr rfl fun i _ => ?_
        have gd:∀ z,ZE i (fun w=>G_rad (2*δ)+e*(δ*(δ^(k - 1))⁻¹)*d (δ⁻¹•w)) z =
         e*(δ*(δ^(k - 1))⁻¹)*ZE i (fun w=>d (δ⁻¹•w)) z:=fun z=>by
         have gb:DA (fun w=>d (δ⁻¹•w)) z:=((h7.comp k1).differentiable (by simp)) z
         rw[ZH (differentiableAt_const _) (gb.const_mul _),
          show ZE i (fun _ => G_rad (2*δ)) z=0 by rw[ZE,fderiv_const_apply];rfl,
          zero_add,ZJ _ gb]
        rw[show ZE i (fun w=>G_rad (2*δ)+e*(δ*(δ^(k - 1))⁻¹)*d (δ⁻¹•w))=fun z=>e*(δ*(δ^(k - 1))⁻¹)*ZE i (fun w=>d (δ⁻¹•w)) z from funext gd]
        have ge:DA (ZE i (fun w=>d (δ⁻¹•w))) y:=by
         have gq:=contDiffOn_univ.1 ((h7.comp k1).contDiffOn.fderiv_of_isOpen isOpen_univ (by norm_num:(1:ℕ∞ω)+1<=2))
         exact(((C1 (Zj i)).contDiff.comp gq).differentiable (by simp)) y
        exact ZJ _ ge i
       rw[hf,XC h7 δ⁻¹ y]
       have gf:δ^k=δ*δ^(k - 1):=by rw[← pow_succ',show k - 1+1=k by omega]
       have kr:e*(δ*(δ^(k - 1))⁻¹)*(δ⁻¹)^2=e*(δ^k)⁻¹:=by rw[gf];field_simp[p.ne',pow_ne_zero (k - 1) p.ne']
       rw[← mul_assoc,kr]
     · have gr:Laplacian.laplacian d (δ⁻¹•y)=0:=by
        apply h3;right;rw[norm_smul,norm_of_nonneg (inv_nonneg.2 p.le),inv_mul_eq_div]
        exact(lt_div_iff₀ p).2 (by linarith)
       rw[gr,mul_zero,add_zero]
       have k4:ψ =ᶠ[nhds y] fun z=>G_rad ‖z‖:=by
        filter_upwards[continuous_norm.continuousAt.preimage_mem_nhds (Ioi_mem_nhds k9)] with z hz
        exact q2 z (mem_Ioi.1 hz).le
       have u2:IsOpen {z:ES (Fin k) | 2*δ < ‖z‖}:=isOpen_lt continuous_const continuous_norm
       have kk:CD 2 (fun z:ES (Fin k)=>G_rad ‖z‖) {z | 2*δ < ‖z‖}:=hG_c2.comp (fun z hz=>((contDiffAt_norm Z (norm_pos_iff.1 (by have:2*δ < ‖z‖:=hz;linarith))).of_le (by change ((2:ℕ∞):ℕ∞ω)<=((⊤:ℕ∞):ℕ∞ω);exact WithTop.coe_le_coe.2 le_top)).contDiffWithinAt) (fun z hz=>by have:2*δ < ‖z‖:=hz;exact mem_Ioi.2 (by linarith))
       have g8:Laplacian.laplacian ψ y=Laplacian.laplacian (fun z:ES (Fin k)=>G_rad ‖z‖) y:=by
        rw[ZS u2 (h8.contDiffOn.mono (subset_univ _)) k9,ZS u2 kk k9];refine Finset.sum_congr rfl fun i _ => ?_
        have he:ZE i ψ =ᶠ[nhds y] ZE i (fun z:ES (Fin k)=>G_rad ‖z‖):=by
         filter_upwards[k4.eventually_nhds] with z hz
         have v4:ψ =ᶠ[nhds z] fun v=>G_rad ‖v‖:=hz
         simp only[ZE,v4.fderiv_eq]
        simp only[ZE,he.fderiv_eq]
       rw[g8,XB hG_c2 (norm_pos_iff.1 (by linarith))]
       exact hG_ode ‖y‖ (by linarith)
    intro y
    by_cases ha:‖y‖≠2*δ
    · exact q3 y ha
    · push Not at ha;have gs:Continuous (Laplacian.laplacian ψ):=Xm h8
      have gt:Continuous (fun z:ES (Fin k) =>
       φ ‖z‖+e*(δ^k)⁻¹*Laplacian.laplacian d (δ⁻¹•z)) :=
       (k7.continuous.comp continuous_norm).add (continuous_const.mul (f.comp (continuous_const_smul δ⁻¹)))
      have q9:Tendsto (fun n:ℕ=>((1:Z)+1/(n+2:Z))•y) atTop (nhds y):=by
       have h0:Tendsto (fun n:ℕ=>(1:Z)+1/(n+2:Z)) atTop (nhds 1):=by have:=tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(2:Z)))) (a:=(1:Z));simpa using tendsto_const_nhds.add this
       simpa using h0.smul_const y
      refine tendsto_nhds_unique (gs.continuousAt.tendsto.comp q9) ?_
      have ks:∀ n:ℕ,Laplacian.laplacian ψ (((1:Z)+1/(n+2:Z))•y) =
       φ ‖((1:Z)+1/(n+2:Z))•y‖+e*(δ^k)⁻¹*Laplacian.laplacian d (δ⁻¹•(((1:Z)+1/(n+2:Z))•y)):=fun n=>by
       apply q3
       rw[norm_smul,norm_of_nonneg (by positivity),ha]
       have qa:(0:Z) < 1/(n+2:Z):=by positivity
       nlinarith
      exact(gt.continuousAt.tendsto.comp q9).congr fun n=>(ks n).symm
   have q8:∀ y:ES (Fin k),(∃ i:Fin k,3*ε/4 <= |y i|)->ψ y=0:=by
    intro y ⟨i,hi⟩
    have k2:3*ε/4<=‖y‖:=hi.trans (by simpa[norm_eq_abs] using PiLp.norm_apply_le y i)
    rw[q2 y (by linarith),hG_all ‖y‖ k2]
   have k5:∀ y:ES (Fin k),(∃ j:Fin k,7*ε/8 < |y j|) →
    ψ =ᶠ[nhds y] fun _ => (0:Z):=by
    intro y ⟨j,hj⟩
    filter_upwards[(isOpen_lt continuous_const (EP j).continuous.abs).mem_nhds hj] with z hz
    have v4:7*ε/8 < |z j| := hz
    exact q8 z ⟨j,by linarith⟩
   have k0:∀ y∈Zl (m:=k) ε,y ∉ Zm (7*ε/8) →
    ∀ i:Fin k,ψ y=0/\ZE i ψ y=0/\ZE i (ZE i ψ) y=0:=by
    intro y _ hp i
    have u3:∃ j:Fin k,7*ε/8 < |y j| := by by_contra hall;push Not at hall;exact hp hall
    have k4:=k5 y u3;exact⟨k4.eq_of_nhds,Xo k4 i,Xp k4 i⟩
   have g1:∀ i:Fin k,CD 1 (ZE i w) (Zl ε):=fun i=>(C1 (Zj i)).contDiff.comp_contDiffOn (u.fderiv_of_isOpen (Zs ε) (by norm_num:(1:ℕ∞ω)+1<=2))
   have k8:∀ i:Fin k,CD 1 (ZE i ψ) (Zl ε):=fun i=>(C1 (Zj i)).contDiff.comp_contDiffOn ((h8.contDiffOn.mono (subset_univ _)).fderiv_of_isOpen (Zs ε) (by norm_num:(1:ℕ∞ω)+1<=2))
   have g6:∀ i:Fin k,CO (ZE i (ZE i w)) (Zl ε):=fun i=>(C1 (Zj i)).continuous.comp_continuousOn ((g1 i).fderiv_of_isOpen (Zs ε) (le_of_eq (zero_add 1))).continuousOn
   have g2:∀ i:Fin k,CO (ZE i (ZE i ψ)) (Zl ε):=fun i=>(C1 (Zj i)).continuous.comp_continuousOn ((k8 i).fderiv_of_isOpen (Zs ε) (le_of_eq (zero_add 1))).continuousOn
   have v0:∀ i:Fin k,
    ∫ y in Zl ε,ZE i (ZE i w) y*ψ y=∫ y in Zl ε,w y*ZE i (ZE i ψ) y:=by
    intro i;have q:Zl (m:=k) ε=Zk (fun _ => -ε) (fun _ => ε):=Zp ε
    have g7:∀ y∈Zk (fun _ : Fin k=>-ε) (fun _ => ε),
     (y i<=-ε+ε/16\/ε - ε/16<=y i)->ψ y=0/\ZE i ψ y=0:=by
     intro y _ hs
     have k9:7*ε/8 < |y i| := by
      rcases hs with h1 | h2
      · rw[abs_of_nonpos (by linarith)];linarith
      · rw[abs_of_nonneg (by linarith)];linarith
     have k4:=k5 y ⟨i,k9⟩;exact⟨k4.eq_of_nhds,Xo k4 i⟩
    cases k with
    | zero=>omega
    | succ k' =>
     rw[q]
     have kb:CD 1 ψ (Zl ε):=(h8.contDiffOn.mono (subset_univ _)).of_le (by norm_num)
     have h1:=Yn (m:=k') (a:=fun _ => -ε) (b:=fun _ => ε) (fun _ => by linarith) (q ▸ g1 i) (q ▸ kb) (by positivity:0 < ε/16) i (fun y l hs=>by rw[(g7 y l hs).1,mul_zero])
      (q ▸ Xl (by linarith:7*ε/8 < ε)
       ((g6 i).mul h8.continuous.continuousOn) fun y l hn=>by change ZE i (ZE i w) y*ψ y=0;rw[(k0 y l hn i).1,mul_zero])
      (q ▸ Xl (by linarith:7*ε/8 < ε)
       ((g1 i).continuousOn.mul (k8 i).continuousOn) fun y l hn=>by change ZE i w y*ZE i ψ y=0;rw[(k0 y l hn i).2.1,mul_zero])
     have h2:=Yn (m:=k') (a:=fun _ => -ε) (b:=fun _ => ε) (fun _ => by linarith) ((q ▸ u).of_le (by norm_num)) (q ▸ k8 i) (by positivity:0 < ε/16) i (fun y l hs=>by rw[(g7 y l hs).2,mul_zero])
      (q ▸ Xl (by linarith:7*ε/8 < ε)
       ((g1 i).continuousOn.mul (k8 i).continuousOn) fun y l hn=>by change ZE i w y*ZE i ψ y=0;rw[(k0 y l hn i).2.1,mul_zero])
      (q ▸ Xl (by linarith:7*ε/8 < ε)
       (u.continuousOn.mul (g2 i)) fun y l hn=>by change w y*ZE i (ZE i ψ) y=0;rw[(k0 y l hn i).2.2,mul_zero])
     linarith
   have g0:∫ y in Zl ε,w y*Laplacian.laplacian ψ y=0:=by
    have kl:∀ i:Fin k,IntegrableOn (fun y=>w y*ZE i (ZE i ψ) y) (Zl ε) volume:=fun i =>
     Xl (by linarith:7*ε/8 < ε)
      (u.continuousOn.mul (g2 i)) fun y l hn=>by change w y*ZE i (ZE i ψ) y=0;rw[(k0 y l hn i).2.2,mul_zero]
    have km:∀ i:Fin k,IntegrableOn (fun y=>ZE i (ZE i w) y*ψ y) (Zl ε) volume:=fun i =>
     Xl (by linarith:7*ε/8 < ε)
      ((g6 i).mul h8.continuous.continuousOn) fun y l hn=>by change ZE i (ZE i w) y*ψ y=0;rw[(k0 y l hn i).1,mul_zero]
    have h1:∫ y in Zl ε,w y*Laplacian.laplacian ψ y =
     ∑ i:Fin k,∫ y in Zl ε,w y*ZE i (ZE i ψ) y:=by
     rw[← integral_finsetSum Finset.univ (fun i _ => kl i)]
     refine setIntegral_congr_fun (Zv ε) fun y _ => ?_
     rw[ZS isOpen_univ h8.contDiffOn (mem_univ y),Finset.mul_sum]
    have h2:∑ i:Fin k,∫ y in Zl ε,ZE i (ZE i w) y*ψ y=0:=by
     rw[← integral_finsetSum Finset.univ (fun i _ => km i)]
     refine setIntegral_eq_zero_of_forall_eq_zero fun y l=>?_
     rw[← Finset.sum_mul,← ZS (Zs ε) u l,q0 y l,zero_mul]
    rw[h1,← h2];exact Finset.sum_congr rfl fun i _ => (v0 i).symm
   have u8:IntegrableOn (fun y=>w y*φ ‖y‖) (Zl ε) volume :=
    Xl (by linarith:7*ε/8 < ε)
     (u.continuousOn.mul (k7.continuous.comp continuous_norm).continuousOn) fun y _ hn=>by
      have u3:∃ j:Fin k,7*ε/8 < |y j| := by by_contra hall;push Not at hall;exact hn hall
      rcases u3 with⟨j,hj⟩
      have k2:3*ε/4<=‖y‖:=by
       have : |y j| <= ‖y‖:=by simpa[norm_eq_abs] using PiLp.norm_apply_le y j
       linarith
      rw[v2 ‖y‖ k2,mul_zero]
   have u9:IntegrableOn (fun y=>w y*(e*(δ^k)⁻¹*Laplacian.laplacian d (δ⁻¹•y))) (Zl ε) volume :=
    Xl (by linarith:2*δ < ε)
     (u.continuousOn.mul (continuous_const.mul (f.comp (continuous_const_smul δ⁻¹))).continuousOn) fun y _ hn=>by
      have u3:∃ j:Fin k,2*δ < |y j| := by by_contra hall;push Not at hall;exact hn hall
      rcases u3 with⟨j,hj⟩
      have k9:2 < ‖δ⁻¹•y‖:=by
       rw[norm_smul,norm_of_nonneg (inv_nonneg.2 p.le),inv_mul_eq_div,lt_div_iff₀ p]
       have : |y j| <= ‖y‖:=by simpa[norm_eq_abs] using PiLp.norm_apply_le y j
       linarith
      rw[h3 _ (Or.inr k9),mul_zero,mul_zero]
   have v1:∫ y in Zl ε,w y*Laplacian.laplacian ψ y =
    (∫ y in Zl ε,w y*φ ‖y‖)+∫ y in Zl ε,w y*(e*(δ^k)⁻¹*Laplacian.laplacian d (δ⁻¹•y)):=by
    rw[← integral_add u8 u9]
    exact setIntegral_congr_fun (Zv ε) fun y _ => by rw[hx y,mul_add]
   rw[v1] at g0
   have hg:∫ y in Zl ε,w y*(e*(δ^k)⁻¹*Laplacian.laplacian d (δ⁻¹•y)) =
    e*∫ z in Zl (m:=k) 2,w (δ•z)*Laplacian.laplacian d z:=by
    have v6:Zl (m:=k) (2*δ)⊆Zl ε:=fun y l j=>(l j).trans (by linarith)
    have kc:∫ y in Zl ε,w y*(e*(δ^k)⁻¹*Laplacian.laplacian d (δ⁻¹•y)) =
     ∫ y in Zl (2*δ),w y*(e*(δ^k)⁻¹*Laplacian.laplacian d (δ⁻¹•y)):=by
     refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (Zv ε).nullMeasurableSet v6 (Eventually.of_forall fun y ⟨_,hp⟩=>?_)
     have u3:∃ j:Fin k,2*δ <= |y j| := by by_contra hall;push Not at hall;exact hp hall
     rcases u3 with⟨j,hj⟩
     have k2:2<=‖δ⁻¹•y‖:=by
      rw[norm_smul,norm_of_nonneg (inv_nonneg.2 p.le),inv_mul_eq_div,le_div_iff₀ p]
      have : |y j| <= ‖y‖:=by simpa[norm_eq_abs] using PiLp.norm_apply_le y j
      linarith
     rcases eq_or_lt_of_le k2 with heq2 | hgt2
     · have gu:Laplacian.laplacian d (δ⁻¹•y)=0:=by
        have q9:Tendsto (fun n:ℕ=>((1:Z)+1/(n+2:Z))•(δ⁻¹•y)) atTop (nhds (δ⁻¹•y)):=by
         have h0:Tendsto (fun n:ℕ=>(1:Z)+1/(n+2:Z)) atTop (nhds 1):=by have:=tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(2:Z)))) (a:=(1:Z));simpa using tendsto_const_nhds.add this
         simpa using h0.smul_const (δ⁻¹•y)
        refine tendsto_nhds_unique (f.continuousAt.tendsto.comp q9) ?_
        have kt:∀ n:ℕ,Laplacian.laplacian d (((1:Z)+1/(n+2:Z))•(δ⁻¹•y))=0:=fun n=>by
         apply h3;right
         rw[norm_smul,norm_of_nonneg (by positivity),← heq2]
         have:(0:Z) < 1/(n+2:Z):=by positivity
         linarith
        exact tendsto_const_nhds.congr fun n=>(kt n).symm
       rw[gu,mul_zero,mul_zero]
     · rw[h3 _ (Or.inr hgt2),mul_zero,mul_zero]
    rw[kc]
    have gg:(fun z:ES (Fin k)=>δ•z) '' Zl 2=Zl (2*δ):=by
     ext y;constructor
     · rintro ⟨z,hz,rfl⟩ i;rw[PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos p];nlinarith[hz i]
     · intro l;refine⟨δ⁻¹•y,fun i=>?_,smul_inv_smul₀ p.ne' y⟩
       rw[PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.2 p)]
       exact(inv_mul_lt_iff₀ p).2 (by linarith[l i])
    rw[← gg]
    have gh:InjOn (fun z:ES (Fin k)=>δ•z) (Zl 2):=fun z₁ _ z₂ _ hEq=>by simpa[p.ne'] using congrArg (fun v=>δ⁻¹•v) hEq
    have kn:∀ z∈Zl (m:=k) 2,
     HasFDerivWithinAt (fun v:ES (Fin k)=>δ•v) (δ•ContinuousLinearMap.id Z _) (Zl 2) z:=fun z _ =>
     ((hasFDerivAt_id z).const_smul δ).hasFDerivWithinAt
    rw[integral_image_eq_integral_abs_det_fderiv_smul volume (Zv 2) kn gh]
    have gi : |(δ•ContinuousLinearMap.id Z (ES (Fin k))).det| = δ^k:=by
     have hd:(δ•ContinuousLinearMap.id Z (ES (Fin k))).det=δ^k:=by change LinearMap.det (δ•LinearMap.id)=δ^k;rw[LinearMap.det_smul,LinearMap.det_id,mul_one,finrank_euclideanSpace_fin]
     rw[hd,abs_of_pos (pow_pos p k)]
    simp_rw [gi,smul_eq_mul,inv_smul_smul₀ p.ne']
    have ku:∀ z,δ^k*(w (δ•z)*(e*(δ^k)⁻¹*Laplacian.laplacian d z))=e*(w (δ•z)*Laplacian.laplacian d z):=fun z=>by field_simp[pow_ne_zero k p.ne']
    simp_rw [ku,integral_const_mul]
   rw[hg] at g0;exact g0
  let h6:ℕ->Z:=fun n=>ε/(16*(n+2:Z))
  have k3:∀ n,0 < h6 n:=fun n=>by dsimp[h6];positivity
  have g9:∀ n,h6 n < ε/16:=fun n=>by
   dsimp[h6];rw[div_lt_div_iff₀ (by positivity) (by norm_num:(0:Z) < 16)]
   have:(1:Z) < (n+2:Z):=by norm_cast;omega
   nlinarith
  have v7:Tendsto h6 atTop (nhds 0):=by
   dsimp[h6]
   exact tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num))
  rcases (ZB (m:=k) (ε/2)).exists_bound_of_continuousOn (u.continuousOn.mono (fun y l j=>(l j).trans_lt (by linarith))) with⟨Mw,hMw⟩
  rcases (ZB (m:=k) 2).exists_bound_of_continuousOn f.continuousOn with⟨MK,gz⟩
  have v8:Tendsto (fun n:ℕ=>∫ z in Zl (m:=k) 2,w (h6 n•z)*Laplacian.laplacian d z)
   atTop (nhds (∫ z in Zl (m:=k) 2,w 0*Laplacian.laplacian d z)):=by
   refine tendsto_integral_of_dominated_convergence (fun _ => max Mw 0*max MK 0) ?_ ?_ ?_ ?_
   · intro n
     have kd:CO (fun z=>w (h6 n•z)*Laplacian.laplacian d z) (Zl 2) :=
      (u.continuousOn.comp (continuous_const_smul (h6 n)).continuousOn
       (fun z hz j=>by
        rw[PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (k3 n)]
        have gv : |z j| < 2:=hz j
        have hd:h6 n < ε/16:=g9 n;nlinarith[k3 n,abs_nonneg (z j)])).mul f.continuousOn
     exact kd.aestronglyMeasurable (Zv 2)
   · exact integrableOn_const (by rw[Zp];exact YB (fun _ => by norm_num))
   · intro n
     filter_upwards[ae_restrict_mem (Zv 2)] with z hz
     rw[norm_eq_abs,abs_mul]
     have gj:h6 n•z∈Zm (ε/2):=fun j=>by
      rw[PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (k3 n)]
      have gv : |z j| < 2:=hz j
      have hd:h6 n < ε/16:=g9 n;nlinarith[k3 n,abs_nonneg (z j)]
     have h1 : |w (h6 n•z)| <= max Mw 0:=(show |w (h6 n•z)| <= Mw by simpa[norm_eq_abs] using hMw _ gj).trans (le_max_left _ _)
     have h2 : |Laplacian.laplacian d z| <= max MK 0:=(show |Laplacian.laplacian d z| <= MK by simpa[norm_eq_abs] using gz z (fun j=>(hz j).le)).trans (le_max_left _ _)
     exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
   · filter_upwards[ae_restrict_mem (Zv 2)] with z _
     have kv:(0:ES (Fin k))∈Zl ε:=fun j=>by simpa using h4
     have gw:CT w 0:=u.continuousOn.continuousAt ((Zs ε).mem_nhds kv)
     have gx:Tendsto (fun n:ℕ=>h6 n•z) atTop (nhds 0):=by simpa using v7.smul_const z
     exact(gw.tendsto.comp gx).mul_const _
  have v9:Tendsto (fun n:ℕ=>(∫ y in Zl ε,w y*φ ‖y‖)+e*∫ z in Zl (m:=k) 2,w (h6 n•z)*Laplacian.laplacian d z)
   atTop (nhds ((∫ y in Zl ε,w y*φ ‖y‖)+e*(w 0*∫ z in Zl (m:=k) 2,Laplacian.laplacian d z))):=by
   rw[← integral_const_mul (w 0)];exact tendsto_const_nhds.add (v8.const_mul e)
  have kw:∀ n:ℕ,(∫ y in Zl ε,w y*φ ‖y‖) +
   e*∫ z in Zl (m:=k) 2,w (h6 n•z)*Laplacian.laplacian d z=0 :=
   fun n=>kg (h6 n) (k3 n) (g9 n)
  have ke:Tendsto (fun n:ℕ=>(∫ y in Zl ε,w y*φ ‖y‖)+e*∫ z in Zl (m:=k) 2,w (h6 n•z)*Laplacian.laplacian d z) atTop (nhds 0):=tendsto_const_nhds.congr fun n=>(kw n).symm
  exact tendsto_nhds_unique v9 ke
 have q4:0 < g3:=by
  let k6:ES (Fin k):=(ε/2)•Zj ⟨0,hk⟩
  have hh:k6∈Zl ε:=fun j=>by
   dsimp[k6,Zj]
   by_cases h0:j=⟨0,hk⟩
   · subst h0;simp[abs_of_pos (half_pos h4)];linarith
   · simp[h0,h4]
  have kx:φ ‖k6‖=1:=by
   have hn:‖k6‖=ε/2:=by
    dsimp[k6];rw[norm_smul,norm_of_nonneg (half_pos h4).le,
     show ‖Zj (m:=k) ⟨0,hk⟩‖=1 by simp[Zj],mul_one]
   rw[hn];dsimp[φ]
   rw[show (ε/2)/ε=1/2 by field_simp[h4.ne']]
   exact Xu (by norm_num) (by norm_num)
  have hu:Continuous (fun y:ES (Fin k)=>φ ‖y‖):=k7.continuous.comp continuous_norm
  have hl:k6∈{y:ES (Fin k) | (1/2:Z) < φ ‖y‖}:=by change (1/2:Z) < φ ‖k6‖;rw[kx];norm_num
  have hm:{y:ES (Fin k) | (1/2:Z) < φ ‖y‖}∩Zl ε∈nhds k6:=inter_mem ((isOpen_lt continuous_const hu).mem_nhds hl) ((Zs ε).mem_nhds hh)
  rcases Metric.mem_nhds_iff.1 hm with⟨gn,ga,q7⟩;let u4:Set (ES (Fin k)):=Metric.ball k6 gn;have q5:u4⊆Zl ε:=fun y l=>(q7 l).2
  have ho:0 < volume.real u4:=by rw[Measure.real,ENNReal.toReal_pos_iff];exact⟨Metric.measure_ball_pos volume k6 ga,measure_ball_lt_top⟩
  have u5:IntegrableOn (fun y=>φ ‖y‖) (Zl ε) volume:=(hu.continuousOn.integrableOn_compact (ZB ε)).mono_set (fun y l j=>(l j).le)
  have gk:∫ y in u4,(1/2:Z)<=∫ y in u4,φ ‖y‖:=setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) (u5.mono_set q5) Metric.isOpen_ball.measurableSet fun y l=>(q7 l).1.le
  have qb:∫ y in u4,φ ‖y‖<=g3:=setIntegral_mono_set u5 (Eventually.of_forall fun y=>u6 ‖y‖) q5.eventuallyLE
  rw[setIntegral_const,smul_eq_mul] at gk
  linarith[mul_pos ho (by norm_num:(0:Z) < 1/2)]
 have ko:e*∫ z in Zl (m:=k) 2,Laplacian.laplacian d z=-g3:=by
  have h1:=u0 (fun _ => (1:Z)) contDiffOn_const (fun y l=>by
   rw[ZS (Zs ε) contDiffOn_const l];refine Finset.sum_eq_zero fun i _ => ?_
   have h0:ZE i (fun _ : ES (Fin k)=>(1:Z))=fun _ => 0:=by ext z;rw[ZE,fderiv_const_apply];rfl
   rw[h0,ZE,fderiv_const_apply];rfl)
  simp only[one_mul] at h1;linarith
 refine⟨q4,fun w u q0=>?_⟩
 have gl:=u0 w u q0
 have gm:e*(w 0*∫ z in Zl (m:=k) 2,Laplacian.laplacian d z)=w 0*(e*∫ z in Zl (m:=k) 2,Laplacian.laplacian d z):=by ring
 rw[gm,ko] at gl
 have ky:w 0*g3=∫ y in Zl ε,w y*φ ‖y‖:=by linarith
 rw[← ky];field_simp[q4.ne']
lemma XG {k:ℕ} (hk:0 < k)
 {u:ES (Fin k)->Z} {a:ES (Fin k)} {R:Z} (hR:0 < R)
 (h9:CD 2 u (Metric.ball a R))
 (k1:∀ z∈Metric.ball a R,Laplacian.laplacian u z=0) :
 ∃(r M:Z) (K:ES (Fin k)->Z),0 < r/\0 < M/\ContDiff Z ∞ K/\(∀ z∈Zl (m:=k) M,a+z∈Metric.ball a R)/\(∀ x∈Metric.ball a r,u x=∫ z in Zl (m:=k) M,u (a+z)*K (a+z - x)):=by
 let k2:Z:=sqrt (k:ℕ);have d:0 < k2:=sqrt_pos.2 (Nat.cast_pos.2 hk);let ε:Z:=R/(8*k2+8)
 have c:0 < ε:=by positivity
 have e:Zl (m:=k) (2*ε)⊆Metric.ball (0:ES (Fin k)) (R/2):=by
  intro y l
  have h1:y∈Zl ((R/2)/k2):=fun i=>(l i).trans_le (by
   dsimp[ε]
   rw[mul_div_assoc',div_le_div_iff₀ (by positivity) d]
   nlinarith[hR,d])
  exact ZD hk h1
 have s:Zl (m:=k) ε⊆Metric.ball (0:ES (Fin k)) (R/2):=fun y l=>e (fun i=>(l i).trans (by linarith))
 rcases XF (k:=k) hk c with⟨g0,g2⟩;let φ:Z->Z:=fun r=>Xq (r/ε)
 let h5:Z:=∫ y in Zl (m:=k) ε,φ ‖y‖;have q:ContDiff Z ∞ φ:=Xv.comp (contDiff_id.div_const ε)
 have h6:∀ r,r<=ε/4->φ r=0:=fun r hr=>Xs ((div_le_iff₀ c).2 (by linarith))
 have h0:∀ r,3*ε/4<=r->φ r=0:=fun r hr=>Xt ((le_div_iff₀ c).2 (by linarith))
 let K:ES (Fin k)->Z:=fun w=>h5⁻¹*φ ‖w‖
 have h3:ContDiff Z ∞ K:=by
  rw[contDiff_iff_contDiffAt];intro w
  by_cases k9:‖w‖ < ε/4
  · have g3:K =ᶠ[nhds w] fun _ => (0:Z):=by
     filter_upwards[continuous_norm.continuousAt.preimage_mem_nhds (Iio_mem_nhds k9)] with v hv
     simp[K,h6 ‖v‖ (mem_Iio.1 hv).le]
    exact contDiffAt_const.congr_of_eventuallyEq g3
  · push Not at k9
    exact contDiffAt_const.mul (q.contDiffAt.comp w (contDiffAt_norm Z (norm_pos_iff.1 (by linarith))))
 refine⟨ε/4,2*ε,K,by positivity,by positivity,h3,?_,?_⟩
 · intro z hz;have h1:=e hz;rw[Metric.mem_ball,dist_zero_right] at h1;rw[Metric.mem_ball,dist_eq_norm,add_sub_cancel_left];linarith
 · intro x hx
   have n:‖x - a‖ < ε/4:=by simpa[dist_eq_norm] using Metric.mem_ball.1 hx
   have b:∀ y∈Zl (m:=k) ε,x+y∈Metric.ball a R:=by
    intro y l;have p:=s l;rw[Metric.mem_ball,dist_zero_right] at p
    rw[Metric.mem_ball,dist_eq_norm,show x+y - a=(x - a)+y by abel]
    have g4:ε/4 < R/2:=by
     dsimp[ε]
     rw[div_div,div_lt_div_iff₀ (by positivity) (by norm_num:(0:Z) < 2)]
     nlinarith[hR,d]
    calc ‖(x - a)+y‖<=‖x - a‖+‖y‖:=norm_add_le _ _
     _ < ε/4+R/2:=add_lt_add n p
     _ < R:=by linarith
   have k6:CD 2 (fun y=>u (x+y)) (Zl ε):=h9.comp (contDiff_const.add contDiff_id).contDiffOn b
   have k0:∀ y∈Zl (m:=k) ε,Laplacian.laplacian (fun z=>u (x+z)) y=0:=fun y l=>by rw[Xn Metric.isOpen_ball (Zs ε) b h9 l];exact k1 (x+y) (b y l)
   have k7:u x=h5⁻¹*∫ y in Zl ε,u (x+y)*φ ‖y‖:=by simpa using g2 (fun y=>u (x+y)) k6 k0
   rw[k7,← integral_const_mul]
   have h7:∫ y in Zl ε,h5⁻¹*(u (x+y)*φ ‖y‖) =
    ∫ y in Zl ε,u (x+y)*K y :=
    setIntegral_congr_fun (Zv ε) fun y _ => by dsimp[K];ring
   rw[h7];let f:ES (Fin k)->Z:=fun z=>if z∈Zl (2*ε) then u (a+z)*K (a+z - x) else 0
   have k3:∫ z in Zl (2*ε),u (a+z)*K (a+z - x)=∫ z,f z:=by rw[← integral_indicator (Zv (2*ε))];rfl
   have k4:∫ y in Zl ε,u (x+y)*K y=∫ y,f (y+(x - a)):=by
    rw[← integral_indicator (Zv ε)];congr 1;ext y
    by_cases l:y∈Zl ε
    · have k5:y+(x - a)∈Zl (2*ε):=fun j=>by
       rw[PiLp.add_apply]
       have g5 : |(x - a) j| <= ‖x - a‖:=by simpa[norm_eq_abs] using PiLp.norm_apply_le (x - a) j
       calc |y j+(x - a) j| <= |y j| + |(x - a) j| := abs_add_le _ _
        _ < ε+ε/4:=add_lt_add (l j) (g5.trans_lt n)
        _ < 2*ε:=by linarith[c]
      have k8:a+(y+(x - a))=x+y:=by abel
      simp only[indicator_of_mem l,f,if_pos k5,k8,add_sub_cancel_left]
    · simp only[indicator_of_notMem l,f]
      split_ifs with h2
      · have g6:∃ j:Fin k,ε <= |y j| := by by_contra hall;push Not at hall;exact l hall
        rcases g6 with⟨j,hj⟩
        have h8:3*ε/4<=‖a+(y+(x - a)) - x‖:=by
         rw[show a+(y+(x - a)) - x=y by abel]
         have : |y j| <= ‖y‖:=by simpa[norm_eq_abs] using PiLp.norm_apply_le y j
         linarith
        simp[K,h0 _ h8]
      · rfl
   rw[k3,k4];exact integral_add_right_eq_self (μ:=volume) f (x - a)
lemma XH {k:ℕ} {M:Z} (hM:0 < M)
 {g:ES (Fin k)->Z} (f:CO g (Zm M))
 {K:ES (Fin k)->Z} (hK:ContDiff Z ∞ K) (a:ES (Fin k)) :
 ContDiff Z ∞ (fun x:ES (Fin k)=>∫ z in Zl M,g z*K (a+z - x)):=by
 have h9:∀(n:ℕ) (H:ES (Fin k)->Z),ContDiff Z ∞ H →
  ContDiff Z n (fun x:ES (Fin k)=>∫ z in Zl M,g z*H (a+z - x)):=by
  intro n
  induction n with
  | zero =>
   intro H e;rw[Nat.cast_zero,contDiff_zero,continuous_iff_continuousAt];intro x;rcases (ZB (m:=k) M).exists_bound_of_continuousOn f with⟨Mg,h6⟩;let d:Set (ES (Fin k)):=(fun p:ES (Fin k) × ES (Fin k)=>a+p.2 - p.1) '' (Metric.closedBall x 1 ×ˢ Zm M)
   have c:IK d:=((isCompact_closedBall x 1).prod (ZB M)).image ((continuous_const.add continuous_snd).sub continuous_fst);rcases c.exists_bound_of_continuousOn e.continuous.continuousOn with⟨MH,k5⟩;refine continuousAt_of_dominated (bound:=fun _ => max Mg 0*max MH 0) ?_ ?_ ?_ ?_
   · refine Eventually.of_forall fun y=>?_
     have hc:CO (fun z=>g z*H (a+z - y)) (Zl M):=(f.mono fun z hz j=>(hz j).le).mul (e.continuous.comp ((continuous_const.add continuous_id).sub continuous_const)).continuousOn
     exact hc.aestronglyMeasurable (Zv M)
   · filter_upwards[Metric.closedBall_mem_nhds x zero_lt_one] with y hy
     filter_upwards[ae_restrict_mem (Zv M)] with z hz
     rw[norm_eq_abs,abs_mul]
     have h1 : |g z| <= max Mg 0:=(show |g z| <= Mg by simpa[norm_eq_abs] using h6 z (fun j=>(hz j).le)).trans (le_max_left _ _)
     have h2 : |H (a+z - y)| <= max MH 0:=(show |H (a+z - y)| <= MH by simpa[norm_eq_abs] using k5 _ ⟨(y,z),⟨hy,fun j=>(hz j).le⟩,rfl⟩).trans (le_max_left _ _)
     exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
   · exact integrableOn_const (by rw[Zp];exact YB (fun _ => by linarith))
   · filter_upwards[ae_restrict_mem (Zv M)] with z _
     exact continuousAt_const.mul (e.continuous.continuousAt.comp (continuousAt_const.sub continuousAt_id))
  | succ n ih =>
   intro H e;rw[Nat.cast_add,Nat.cast_one,contDiff_succ_iff_fderiv];let dF:ES (Fin k)->(ES (Fin k) →L[Z] Z):=fun x=>∑ i:Fin k,(-(∫ z in Zl M,g z*ZE i H (a+z - x)))•EuclideanSpace.proj i
   have q:∀ x:ES (Fin k),
    HF (fun y=>∫ z in Zl M,g z*H (a+z - y)) (dF x) x:=by
    intro x;rcases (ZB (m:=k) M).exists_bound_of_continuousOn f with⟨Mg,h6⟩;let d:Set (ES (Fin k)):=(fun p:ES (Fin k) × ES (Fin k)=>a+p.2 - p.1) '' (Metric.closedBall x 1 ×ˢ Zm M)
    have c:IK d:=((isCompact_closedBall x 1).prod (ZB M)).image ((continuous_const.add continuous_snd).sub continuous_fst)
    have b:Continuous (fderiv Z H):=(contDiffOn_univ.1 (e.contDiffOn.fderiv_of_isOpen isOpen_univ (le_of_eq (by rw[← WithTop.coe_one,← WithTop.coe_add,top_add])))).continuous
    rcases c.exists_bound_of_continuousOn b.continuousOn with⟨MD,k6⟩;let F':ES (Fin k)->ES (Fin k)->(ES (Fin k) →L[Z] Z):=fun y z=>-(g z•fderiv Z H (a+z - y))
    have k0:=hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜:=Z) (F:=fun y z=>g z*H (a+z - y)) (F':=F') (bound:=fun _ => max Mg 0*max MD 0) (s:=Metric.ball x 1) (Metric.ball_mem_nhds x zero_lt_one) (Eventually.of_forall fun y=>((f.mono fun z hz j=>(hz j).le).mul (e.continuous.comp ((continuous_const.add continuous_id).sub continuous_const)).continuousOn).aestronglyMeasurable (Zv M)) ((f.mul (e.continuous.comp ((continuous_const.add continuous_id).sub continuous_const)).continuousOn).integrableOn_compact (ZB M) |>.mono_set fun z hz j=>(hz j).le) ((((f.mono fun z hz j=>(hz j).le).smul (b.comp ((continuous_const.add continuous_id).sub continuous_const)).continuousOn).neg).aestronglyMeasurable (Zv M))
     (by
      filter_upwards[ae_restrict_mem (Zv M)] with z hz y hy
      dsimp[F'];rw[norm_neg,norm_smul,norm_eq_abs]
      have h1 : |g z| <= max Mg 0:=(show |g z| <= Mg by simpa[norm_eq_abs] using h6 z (fun j=>(hz j).le)).trans (le_max_left _ _)
      have h2:‖fderiv Z H (a+z - y)‖<=max MD 0:=(k6 _ ⟨(y,z),⟨Metric.ball_subset_closedBall hy,fun j=>(hz j).le⟩,rfl⟩).trans (le_max_left _ _)
      exact mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _))
     (integrableOn_const (by rw[Zp];exact YB (fun _ => by linarith)))
     (by
      filter_upwards[ae_restrict_mem (Zv M)] with z _ y _
      have w:HF (fun v:ES (Fin k)=>a+z - v)
       (-ContinuousLinearMap.id Z _) y:=by
       simpa using (hasFDerivAt_const (a+z) y).fun_sub (hasFDerivAt_id y)
      have hc:HF (fun v:ES (Fin k)=>H (a+z - v))
       ((fderiv Z H (a+z - y)).comp (-ContinuousLinearMap.id Z _)) y :=
       (e.differentiable (by simp) (a+z - y)).hasFDerivAt.comp y w
      have k1:HF (fun v:ES (Fin k)=>g z*H (a+z - v))
       (g z•((fderiv Z H (a+z - y)).comp (-ContinuousLinearMap.id Z _))) y :=
       hc.const_mul (g z)
      have h7:g z•((fderiv Z H (a+z - y)).comp (-ContinuousLinearMap.id Z _))=F' y z:=by ext v;simp[F']
      rwa[h7] at k1)
    have h0:IntegrableOn (F' x) (Zl M) volume:=(((f.smul (b.comp ((continuous_const.add continuous_id).sub continuous_const)).continuousOn).neg).integrableOn_compact (ZB M)).mono_set fun z hz j=>(hz j).le
    have h3:∫ z in Zl M,F' x z=dF x:=by
     refine ContinuousLinearMap.ext fun v=>?_
     rw[ContinuousLinearMap.integral_apply h0];simp only[dF,ContinuousLinearMap.coe_sum',Finset.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
     have k2:∀ z,F' x z v=∑ i:Fin k,(-(g z*ZE i H (a+z - x)))*v i:=by
      intro z
      have hv:v=∑ i:Fin k,v i•Zj i:=by ext j;simp[Zj,Finset.sum_apply,Pi.single_apply]
      dsimp[F']
      conv_lhs=>rw[hv]
      simp only[ContinuousLinearMap.neg_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,map_sum,map_smul,Finset.mul_sum,← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp[ZE];ring
     have h4:∀ i:Fin k,IntegrableOn (fun z=>(-(g z*ZE i H (a+z - x)))*v i) (Zl M) volume:=fun i=>by
      have l:Continuous (ZE i H):=(C1 (Zj i)).continuous.comp b
      exact(((f.mul (l.comp ((continuous_const.add continuous_id).sub continuous_const)).continuousOn).neg).mul_const (v i)).integrableOn_compact (ZB M) |>.mono_set fun z hz j=>(hz j).le
     rw[setIntegral_congr_fun (Zv M) (fun z _ => k2 z),integral_finsetSum Finset.univ (fun i _ => h4 i)]
     refine Finset.sum_congr rfl fun i _ => ?_
     change (∫ z in Zl M,(-(g z*ZE i H (a+z - x)))*v i)=(-(∫ z in Zl M,g z*ZE i H (a+z - x)))*v i;rw[integral_mul_const,integral_neg]
    rwa[h3] at k0
   refine⟨fun x=>(q x).differentiableAt,by simp,?_⟩
   have k4:fderiv Z (fun y=>∫ z in Zl M,g z*H (a+z - y))=dF:=funext fun x=>(q x).fderiv
   rw[k4]
   have u:∀ s:Finset (Fin k),
    ContDiff Z n (fun x=>∑ i∈s,(-(∫ z in Zl M,g z*ZE i H (a+z - x)))•EP i):=by
    intro s;refine Finset.induction_on s ?_ ?_
    · simpa using (contDiff_const:ContDiff Z n (fun _ : ES (Fin k)=>(0:ES (Fin k) →L[Z] Z)))
    · intro i s hi ihs
      have h8:(fun x=>∑ j∈insert i s,
       (-(∫ z in Zl M,g z*ZE j H (a+z - x)))•EP j) =
       fun x=>(-(∫ z in Zl M,g z*ZE i H (a+z - x)))•EP i+∑ j∈s,(-(∫ z in Zl M,g z*ZE j H (a+z - x)))•EP j :=
       funext fun x=>Finset.sum_insert hi
      rw[h8];have h5:ContDiff Z ∞ (ZE i H):=contDiffOn_univ.1 (ZM isOpen_univ e.contDiffOn i);exact((ih (ZE i H) h5).neg.smul contDiff_const).add ihs
   exact u Finset.univ
 rw[contDiff_infty];intro n;exact h9 n K hK
lemma XI {k:ℕ} (hk:0 < k)
 {q:Set (ES (Fin k))} (h5:IsOpen q)
 {u:ES (Fin k)->Z} (d:CD 2 u q)
 (i:∀ x∈q,Laplacian.laplacian u x=0) :
 CD ∞ u q:=by
 intro a s;rcases Metric.isOpen_iff.1 h5 a s with⟨R,hR,b⟩
 rcases XG hk (half_pos hR) (d.mono ((Metric.ball_subset_ball (half_lt_self hR).le).trans b)) (fun z hz=>i z (b (Metric.ball_subset_ball (half_lt_self hR).le hz))) with
  ⟨r',M',K',hr',hM',hK',hbox_sub',hconv'⟩
 have e:∀ z∈Zm (m:=k) M',a+z∈Metric.ball a R:=by
  intro z hz
  have l:Zm (m:=k) M'=closure (Zl M'):=by
   ext y;constructor
   · intro hy;rw[Metric.mem_closure_iff];intro η hη;let t:Z:=max (1/2) (1 - η/(2*(‖y‖+1)))
     have v:0 < t:=lt_of_lt_of_le (by norm_num) (le_max_left _ _)
     have h0:t < 1:=by
      have h6:0 < η/(2*(‖y‖+1)):=by positivity
      exact max_lt (by norm_num) (by linarith)
     refine⟨t•y,fun j=>?_,?_⟩
     · rw[PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos v]
       calc t * |y j| <= t*M':=mul_le_mul_of_nonneg_left (hy j) v.le
        _ < 1*M':=mul_lt_mul_of_pos_right h0 hM'
        _ = M':=one_mul _
     · rw[dist_eq_norm,show y - t•y=(1 - t)•y by rw[sub_smul,one_smul],
        norm_smul,norm_of_nonneg (sub_nonneg.2 h0.le)]
       have h3:1 - t<=η/(2*(‖y‖+1)):=by linarith[le_max_right (1/2:Z) (1 - η/(2*(‖y‖+1)))]
       calc (1 - t)*‖y‖<=(η/(2*(‖y‖+1)))*‖y‖:=mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
        _ < η:=by rw[div_mul_eq_mul_div,div_lt_iff₀ (by positivity)];nlinarith[norm_nonneg y,hη]
   · intro hy j
     have n:IC {w:ES (Fin k) | |w j| <= M'}:=isClosed_le (EuclideanSpace.proj j).continuous.abs continuous_const
     exact n.closure_subset_iff.2 (fun w hw=>(hw j).le) hy
  have p:a+z∈Metric.closedBall a (R/2):=by
   have h1:(fun w=>a+w) '' Zm M'⊆closure ((fun w=>a+w) '' Zl M'):=by rw[l];exact image_closure_subset_closure_image (continuous_const.add continuous_id)
   have h2:closure ((fun w=>a+w) '' Zl M')⊆Metric.closedBall a (R/2):=Metric.isClosed_closedBall.closure_subset_iff.2 (by rintro _ ⟨w,hw,rfl⟩;exact Metric.ball_subset_closedBall (hbox_sub' w hw))
   exact h2 (h1 ⟨z,hz,rfl⟩)
  exact Metric.closedBall_subset_ball (half_lt_self hR) p
 have f:CO (fun z=>u (a+z)) (Zm M'):=d.continuousOn.comp (continuous_const.add continuous_id).continuousOn (fun z hz=>b (e z hz))
 have c:=XH hM' f hK' a
 have h4:u =ᶠ[nhds a] fun x=>∫ z in Zl M',u (a+z)*K' (a+z - x):=by
  filter_upwards[Metric.ball_mem_nhds a hr'] with x hx;exact hconv' x hx
 exact(c.contDiffAt.congr_of_eventuallyEq h4).contDiffWithinAt
lemma XJ {k:ℕ} (hk:0 < k) {R r ρ:Z}
 (hr:0 < r) (k1:r < ρ) (g4:ρ < R)
 {u:ES (Fin k)->Z}
 (v:CD 2 u (Zl R))
 (k8:∀ x∈Zl R,Laplacian.laplacian u x=0) :
 ∫ x in Zl r,∑ i:Fin k,(ZE i u x)^2<=(4*(k:Z)*(4*ZZ)^2/(ρ - r)^2)*∫ x in Zl ρ,(u x)^2:=by
 let c:ES (Fin k)->Z:=Z8 r ρ;have d:ContDiff Z ∞ c:=Yc r ρ;have q:Zm (m:=k) ρ⊆Zl R:=fun x hx i=>(hx i).trans_lt g4
 have e:Zl (m:=k) ρ⊆Zl R:=fun x hx i=>(hx i).trans g4
 have l:Zl (m:=k) ρ=Zk (fun _ => -ρ) (fun _ => ρ):=Zp ρ
 have q1:0 < (ρ - r)/4:=by linarith
 have z:∀ x∈Zk (fun _ : Fin k=>-ρ) (fun _ => ρ),∀ i:Fin k,
  (x i<=-ρ+(ρ - r)/4\/ρ - (ρ - r)/4<=x i)->c x=0:=by
  intro x _ i hs;refine Yb k1 ⟨i,?_⟩
  rcases hs with h1 | h2
  · rw[abs_of_nonpos (by linarith)];linarith
  · rw[abs_of_nonneg (by linarith)];linarith
 have w:CO u (Zm ρ):=v.continuousOn.mono q
 have h0:∀ i:Fin k,CD 1 (ZE i u) (Zl R):=fun i=>(C1 (Zj i)).contDiff.comp_contDiffOn (v.fderiv_of_isOpen (Zs R) (by norm_num:(1:ℕ∞ω)+1<=2))
 have p:∀ i:Fin k,CO (ZE i u) (Zm ρ):=fun i=>(h0 i).continuousOn.mono q
 have k2:∀ i:Fin k,CO (ZE i (ZE i u)) (Zm ρ):=fun i=>((C1 (Zj i)).continuous.comp_continuousOn ((h0 i).fderiv_of_isOpen (Zs R) (le_of_eq (zero_add 1))).continuousOn).mono q
 have h9:∀ i:Fin k,Continuous (ZE i c):=fun i=>(contDiffOn_univ.1 (ZM isOpen_univ d.contDiffOn i)).continuous
 have n:∀ f:ES (Fin k)->Z,CO f (Zm ρ) →
  IntegrableOn f (Zl ρ) volume:=fun f hf =>
  (hf.integrableOn_compact (ZB ρ)).mono_set (fun x hx j=>(hx j).le)
 have h3:∀ i:Fin k,IntegrableOn (fun x=>ZE i (ZE i u) x*(c x^2*u x)) (Zl ρ) volume:=fun i=>n _ ((k2 i).mul ((d.continuous.pow 2).continuousOn.mul w))
 have s:∀ i:Fin k,
  IntegrableOn (fun x=>c x^2*(ZE i u x)^2+2*c x*u x*ZE i u x*ZE i c x) (Zl ρ) volume:=fun i =>
  n _ (((d.continuous.pow 2).continuousOn.mul ((p i).pow 2)).add ((((continuousOn_const.mul d.continuous.continuousOn).mul w).mul (p i)).mul (h9 i).continuousOn))
 have k9:∀ i:Fin k,
  ∫ x in Zl ρ,ZE i (ZE i u) x*(c x^2*u x)=-∫ x in Zl ρ,(c x^2*(ZE i u x)^2+2*c x*u x*ZE i u x*ZE i c x):=by
  intro i
  cases k with
  | zero=>omega
  | succ k' =>
   have k4:CD 1 (fun x=>c x^2*u x) (Zl ρ):=((d.pow 2).contDiffOn.of_le (by simp)).mul ((v.mono e).of_le (by norm_num))
   have h4:∀ x∈Zl ρ,
    ZE i (fun y=>c y^2*u y) x=c x^2*ZE i u x+2*c x*u x*ZE i c x:=by
    intro x hx
    have k0:DA c x:=(d.differentiable (by simp)) x
    have g7:DA u x:=(v.differentiableOn (by simp)).differentiableAt ((Zs R).mem_nhds (e hx))
    have g0:DA (fun y=>c y^2) x:=k0.pow 2
    rw[ZK g0 g7 i];have g1:(fun y=>c y^2)=fun y=>c y*c y:=funext fun y=>sq (c y)
    rw[g1,ZK k0 k0 i];ring
   have k5:IntegrableOn (fun x=>ZE i u x*ZE i (fun y=>c y^2*u y) x) (Zl ρ) volume:=(s i).congr_fun (fun x hx=>by rw[h4 x hx];ring) (Zv ρ)
   have h1:=Yn (m:=k') (a:=fun _ => -ρ) (b:=fun _ => ρ) (fun _ => by linarith) (l ▸ (h0 i).mono e) (l ▸ k4) q1 i (fun x hx hs=>by rw[z x hx i hs];ring) (l ▸ h3 i) (l ▸ k5)
   rw[← l] at h1;rw[h1];congr 1
   exact setIntegral_congr_fun (Zv ρ) fun x hx=>by rw[h4 x hx];ring
 have g5:∫ x in Zl ρ,∑ i:Fin k,
  (c x^2*(ZE i u x)^2+2*c x*u x*ZE i u x*ZE i c x)=0:=by
  have hL:∑ i:Fin k,∫ x in Zl ρ,ZE i (ZE i u) x*(c x^2*u x)=0:=by
   rw[← integral_finsetSum Finset.univ (fun i _ => h3 i)]
   refine setIntegral_eq_zero_of_forall_eq_zero fun x hx=>?_
   rw[← Finset.sum_mul,← ZS (Zs R) v (e hx),k8 x (e hx),zero_mul]
  have hR:∑ i:Fin k,∫ x in Zl ρ,
   (c x^2*(ZE i u x)^2+2*c x*u x*ZE i u x*ZE i c x)=0:=by
   have:∀ i:Fin k,∫ x in Zl ρ,(c x^2*(ZE i u x)^2+2*c x*u x*ZE i u x*ZE i c x)=-(∫ x in Zl ρ,ZE i (ZE i u) x*(c x^2*u x)):=fun i=>by linarith[k9 i]
   simp_rw [this,Finset.sum_neg_distrib,hL,neg_zero]
  rw[integral_finsetSum Finset.univ (fun i _ => s i)]
  exact hR
 have g2:∀ x∈Zl ρ,
  (1/2:Z)*∑ i:Fin k,c x^2*(ZE i u x)^2<=(∑ i:Fin k,(c x^2*(ZE i u x)^2+2*c x*u x*ZE i u x*ZE i c x))+2*(k:Z)*(4*ZZ/(ρ - r))^2*(u x)^2:=by
  intro x _
  have g6:∀ i:Fin k,
   (1/2:Z)*(c x^2*(ZE i u x)^2)<=(c x^2*(ZE i u x)^2+2*c x*u x*ZE i u x*ZE i c x)+2*(4*ZZ/(ρ - r))^2*(u x)^2:=by
   intro i
   have q4:(ZE i c x)^2<=(4*ZZ/(ρ - r))^2:=by rw[← sq_abs (ZE i c x)];exact pow_le_pow_left₀ (abs_nonneg _) (Yd k1 x i) 2
   have q2:(1/2:Z)*(c x^2*(ZE i u x)^2) ≤
    (c x^2*(ZE i u x)^2+2*c x*u x*ZE i u x*ZE i c x)+2*(ZE i c x)^2*(u x)^2:=by
    nlinarith[sq_nonneg (c x*ZE i u x+2*u x*ZE i c x)]
   nlinarith[sq_nonneg (u x)]
  have g8:=Finset.sum_le_sum fun i (_ : i∈Finset.univ)=>g6 i
  rw[← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at g8;linarith
 have k6:IntegrableOn (fun x=>(1/2:Z)*∑ i:Fin k,c x^2*(ZE i u x)^2) (Zl ρ) volume:=n _ (continuousOn_const.mul (continuousOn_finset_sum Finset.univ fun i _ => (d.continuous.pow 2).continuousOn.mul ((p i).pow 2)))
 have h5:IntegrableOn (fun x=>∑ i:Fin k,
  (c x^2*(ZE i u x)^2+2*c x*u x*ZE i u x*ZE i c x)) (Zl ρ) volume :=
  integrable_finsetSum Finset.univ (fun i _ => s i)
 have h7:IntegrableOn (fun x=>(u x)^2) (Zl ρ) volume:=n _ (w.pow 2)
 have h6:IntegrableOn (fun x =>
  (∑ i:Fin k,(c x^2*(ZE i u x)^2+2*c x*u x*ZE i u x*ZE i c x))+2*(k:Z)*(4*ZZ/(ρ - r))^2*(u x)^2) (Zl ρ) volume :=
  h5.add (h7.const_mul _)
 have h8:=setIntegral_mono_on k6 h6 (Zv ρ) g2;rw[integral_const_mul,integral_add h5 (h7.const_mul _),g5,zero_add,integral_const_mul] at h8;have k3:Zl (m:=k) r⊆Zl ρ:=fun x hx i=>(hx i).trans k1
 have q3:∫ x in Zl r,∑ i:Fin k,(ZE i u x)^2 ≤
  ∫ x in Zl ρ,∑ i:Fin k,c x^2*(ZE i u x)^2:=by
  have g3:∫ x in Zl r,∑ i:Fin k,(ZE i u x)^2 =
   ∫ x in Zl r,∑ i:Fin k,c x^2*(ZE i u x)^2 :=
   setIntegral_congr_fun (Zv r) fun x hx=>Finset.sum_congr rfl fun i _ => by dsimp only[c];rw[Ya k1 (fun j=>(hx j).le),one_pow,one_mul]
  rw[g3];exact setIntegral_mono_set (n _ (continuousOn_finset_sum Finset.univ fun i _ => (d.continuous.pow 2).continuousOn.mul ((p i).pow 2))) (Eventually.of_forall fun x=>Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) k3.eventuallyLE
 have k7:(4*ZZ/(ρ - r))^2=(4*ZZ)^2/(ρ - r)^2:=div_pow _ _ 2;rw[k7] at h8
 have q0:2*(2*(k:Z)*((4*ZZ)^2/(ρ - r)^2)*∫ x in Zl ρ,(u x)^2)=(4*(k:Z)*(4*ZZ)^2/(ρ - r)^2)*∫ x in Zl ρ,(u x)^2:=by ring
 linarith
lemma XK {k:ℕ} (hk:0 < k)
 {Ω:Set (ES (Fin k))} (he:IsOpen Ω)
 {u:ES (Fin k)->Z} (u4:CD 2 u Ω)
 (g7:∀ x∈Ω,Laplacian.laplacian u x=0) :
 AO u Ω:=by
 have hg:CD ∞ u Ω:=XI hk he u4 g7;intro k2 hp;rcases Metric.isOpen_iff.1 he k2 hp with⟨hf,ht,q5⟩;let R:Z:=hf/(2*sqrt (k:ℕ)+2)
 have s:0 < R:=by positivity
 let v:ES (Fin k)->Z:=fun y=>u (k2+y)
 have k4:∀ y∈Zl (m:=k) R,k2+y∈Ω:=by
  intro y q;apply q5
  have h1:y∈Zl (hf/sqrt (k:ℕ)):=fun i=>(q i).trans_le (by
   dsimp[R];rw[div_le_div_iff₀ (by positivity) (sqrt_pos.2 (Nat.cast_pos.2 hk))]
   nlinarith[ht,sqrt_pos.2 (Nat.cast_pos.2 hk)])
  have h2:=ZD hk h1;rw[Metric.mem_ball,dist_zero_right] at h2;rwa[Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
 have h6:CD ∞ v (Zl R):=hg.comp (contDiff_const.add contDiff_id).contDiffOn k4
 have u5:∀ y∈Zl (m:=k) R,Laplacian.laplacian v y=0:=fun y q=>by rw[Xn he (Zs R) k4 u4 q];exact g7 (k2+y) (k4 y q)
 have k7:∀ w:List (Fin k),∀ y∈Zl (m:=k) R,Laplacian.laplacian (ZF w v) y=0:=by
  intro w
  induction w with
  | nil=>exact u5
  | cons j w ih =>
   intro y q;dsimp[ZF];have k8:=ZN (Zs R) h6 w;have v4:=ZM (Zs R) k8 j
   rw[ZS (Zs R) (v4.of_le (by change ((2:ℕ∞):ℕ∞ω)<=((⊤:ℕ∞):ℕ∞ω);exact WithTop.coe_le_coe.2 le_top)) q]
   have hh:∀ i:Fin k,ZE i (ZE i (ZE j (ZF w v))) y =
    ZE j (ZE i (ZE i (ZF w v))) y:=fun i=>by
    have h1:∀ z∈Zl R,ZE i (ZE j (ZF w v)) z =
     ZE j (ZE i (ZF w v)) z:=fun z hz =>
     ZP (Zs R) (k8.of_le (by change ((2:ℕ∞):ℕ∞ω)<=((⊤:ℕ∞):ℕ∞ω);exact WithTop.coe_le_coe.2 le_top)) hz i j
    rw[ZO (Zs R) h1 q i]
    exact ZP (Zs R) ((ZM (Zs R) k8 i).of_le (by change ((2:ℕ∞):ℕ∞ω)<=((⊤:ℕ∞):ℕ∞ω);exact WithTop.coe_le_coe.2 le_top)) q i j
   simp_rw [hh]
   rw[← ZL Finset.univ (fun i _ => ((ZM (Zs R) (ZM (Zs R) k8 i) i).differentiableOn (by simp)).differentiableAt ((Zs R).mem_nhds q)) j]
   have hi:EqOn (fun z=>∑ i:Fin k,ZE i (ZE i (ZF w v)) z) (fun _ => 0) (Zl R):=by
    intro z hz;dsimp only
    rw[← ZS (Zs R) (k8.of_le (by change ((2:ℕ∞):ℕ∞ω)<=((⊤:ℕ∞):ℕ∞ω);exact WithTop.coe_le_coe.2 le_top)) hz]
    exact ih z hz
   rw[ZO (Zs R) hi q j,ZE,fderiv_const_apply];rfl
 let e:Z:=sqrt (4*(k:Z)*(4*ZZ)^2)
 have g8:0 < e:=sqrt_pos.2 (by have:=Z0;positivity)
 let d:Z:=3*e
 have hu:0 < d:=by positivity
 let c:Z:=3*R/4
 have h0:c < R:=by dsimp[c];linarith
 have g0:IntegrableOn (fun y=>(v y)^2) (Zl c) volume:=((h6.continuousOn.pow 2).mono (fun y q j=>(q j).trans_lt h0)).integrableOn_compact (ZB c) |>.mono_set (fun y q j=>(q j).le)
 let Kv:Z:=sqrt (∫ y in Zl c,(v y)^2)+1
 have u6:0 < Kv:=by positivity
 have u7:∀(m:ℕ) (w:List (Fin k)),w.length=m →
  ∀(r ρ:Z),0 < r->r < ρ->ρ<=c->∫ y in Zl r,(ZF w v y)^2<=(Kv*(d^m*(m.factorial:Z))/(ρ - r)^m)^2:=by
  intro m
  induction m with
  | zero =>
   intro w hw r ρ hr k3 k6
   cases w with
   | nil =>
    simp only[ZF,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one];have ka:Zl (m:=k) r⊆Zl c:=fun y q j=>(q j).trans (k3.trans_le k6)
    have h1:∫ y in Zl r,(v y)^2<=∫ y in Zl c,(v y)^2:=setIntegral_mono_set g0 (Eventually.of_forall fun _ => sq_nonneg _) ka.eventuallyLE
    have v5:0<=∫ y in Zl c,(v y)^2:=setIntegral_nonneg (Zv c) fun _ _ => sq_nonneg _
    calc ∫ y in Zl r,(v y)^2<=∫ y in Zl c,(v y)^2:=h1
     _ = sqrt (∫ y in Zl c,(v y)^2)^2:=(sq_sqrt v5).symm
     _ ≤ Kv^2:=pow_le_pow_left₀ (sqrt_nonneg _) (by dsimp[Kv];linarith) 2
   | cons _ _ => simp at hw
  | succ m ih =>
   intro w hw r ρ hr k3 k6
   cases w with
   | nil=>simp at hw
   | cons i w' =>
    have hv:w'.length=m:=by simpa using hw
    have q2:CD ∞ (ZF w' v) (Zl R):=ZN (Zs R) h6 w'
    have q3:CD 2 (ZF w' v) (Zl R):=q2.of_le (by change ((2:ℕ∞):ℕ∞ω)<=((⊤:ℕ∞):ℕ∞ω);exact WithTop.coe_le_coe.2 le_top)
    have h8:∫ y in Zl r,(ZE i (ZF w' v) y)^2 ≤
     ∫ y in Zl r,∑ j:Fin k,(ZE j (ZF w' v) y)^2:=by
     have q4:∀ j:Fin k,IntegrableOn (fun y=>(ZE j (ZF w' v) y)^2) (Zl r) volume:=fun j=>(((ZM (Zs R) q2 j).continuousOn.pow 2).mono (fun y q l=>(q l).trans_lt (k3.trans (k6.trans_lt h0)))).integrableOn_compact (ZB r) |>.mono_set (fun y q l=>(q l).le)
     exact setIntegral_mono_on (q4 i) (integrable_finsetSum Finset.univ fun j _ => q4 j) (Zv r) fun y _ => Finset.single_le_sum (f:=fun j=>(ZE j (ZF w' v) y)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have q6:=XJ hk hr k3 (k6.trans_lt h0) q3 (k7 w')
      cases w' with
      | cons _ _ => simp at hv
      | nil =>
       have v6:Zl (m:=k) ρ⊆Zl c:=fun y q j=>(q j).trans_le k6
       have kb:∫ y in Zl ρ,(v y)^2<=Kv^2:=by
        have h1:∫ y in Zl ρ,(v y)^2<=∫ y in Zl c,(v y)^2:=setIntegral_mono_set g0 (Eventually.of_forall fun _ => sq_nonneg _) v6.eventuallyLE
        have v5:0<=∫ y in Zl c,(v y)^2:=setIntegral_nonneg (Zv c) fun _ _ => sq_nonneg _
        calc ∫ y in Zl ρ,(v y)^2<=∫ y in Zl c,(v y)^2:=h1
         _ = sqrt (∫ y in Zl c,(v y)^2)^2:=(sq_sqrt v5).symm
         _ ≤ Kv^2:=pow_le_pow_left₀ (sqrt_nonneg _) (by dsimp[Kv];linarith) 2
       have g9:e^2=4*(k:Z)*(4*ZZ)^2:=sq_sqrt (by have:=Z0;positivity)
       calc ∫ y in Zl r,(ZF [i] v y)^2
        _ ≤ ∫ y in Zl r,∑ j:Fin k,(ZE j v y)^2:=h8
        _ ≤ (4*(k:Z)*(4*ZZ)^2/(ρ - r)^2)*∫ y in Zl ρ,(v y)^2:=q6
        _ ≤ (e^2/(ρ - r)^2)*Kv^2:=by rw[g9];exact mul_le_mul_of_nonneg_left kb (by positivity)
        _ ≤ (Kv*(d^1*((1:ℕ).factorial:Z))/(ρ - r)^1)^2:=by
         have u0:e<=d:=by dsimp[d];linarith
         have kc:0 < ρ - r:=sub_pos.2 k3
         rw[pow_one,Nat.factorial_one,Nat.cast_one,mul_one,pow_one,div_pow,mul_pow,show e^2/(ρ - r)^2*Kv^2=Kv^2*e^2/(ρ - r)^2 by ring]
         gcongr
    · let r':Z:=r+(ρ - r)/((m+1:ℕ):Z)
      have k5:r < r':=by dsimp[r'];linarith[div_pos (sub_pos.2 k3) (by positivity:(0:Z) < ((m+1:ℕ):Z))]
      have h9:r' < ρ:=by
       dsimp[r']
       have h1:(ρ - r)/((m+1:ℕ):Z) < ρ - r:=div_lt_self (sub_pos.2 k3) (by norm_cast;omega)
       linarith
      have q6:=XJ hk hr k5 (h9.trans (k6.trans_lt h0)) q3 (k7 w');have kd:=ih w' hv r' ρ (hr.trans k5) h9 k6
      have g9:e^2=4*(k:Z)*(4*ZZ)^2:=sq_sqrt (by have:=Z0;positivity)
      have g1:0 < ρ - r:=sub_pos.2 k3
      have v7:(((m+1:ℕ):Z)/(m:Z))^m<=3:=by
       have g5:(0:Z) < (m:Z):=Nat.cast_pos.2 hm_pos
       rw[show ((m+1:ℕ):Z)/(m:Z)=1+1/(m:Z) by push_cast;field_simp[g5.ne']]
       calc (1+1/(m:Z))^m
        _ ≤ (exp (1/(m:Z)))^m:=pow_le_pow_left₀ (by positivity) (by linarith[add_one_le_exp (1/(m:Z))]) m
        _ = exp ((m:Z)*(1/(m:Z))):=by rw[← exp_nat_mul]
        _ = exp 1:=by congr 1;field_simp[g5.ne']
        _ ≤ 3:=by linarith[exp_one_lt_d9]
      have v8:r' - r=(ρ - r)/((m+1:ℕ):Z):=by dsimp[r'];ring
      have v9:ρ - r'=(ρ - r)*((m:Z)/((m+1:ℕ):Z)):=by
       dsimp[r']
       have k0:((m+1:ℕ):Z)≠0:=by positivity
       push_cast at k0 ⊢;field_simp[k0];ring
      have ke:(e/(r' - r))*(Kv*(d^m*(m.factorial:Z))/(ρ - r')^m) ≤
       Kv*(d^(m+1)*((m+1).factorial:Z))/(ρ - r)^(m+1):=by
       rw[v8,v9,mul_pow (ρ - r),div_pow (m:Z)]
       have kf:((m+1).factorial:Z)=((m+1:ℕ):Z)*(m.factorial:Z):=by rw[Nat.factorial_succ,Nat.cast_mul]
       rw[kf,pow_succ' d,pow_succ' (ρ - r)];have u1:(m:Z)≠0:=(Nat.cast_pos.2 hm_pos).ne'
       have k0:((m+1:ℕ):Z)≠0:=by positivity
       have hj:(e/((ρ - r)/((m+1:ℕ):Z))) *
        (Kv*(d^m*(m.factorial:Z))/((ρ - r)^m*((m:Z)^m/((m+1:ℕ):Z)^m))) =
        (e*(((m+1:ℕ):Z)/(m:Z))^m)*(Kv*(d^m*(((m+1:ℕ):Z)*(m.factorial:Z)))/((ρ - r)*(ρ - r)^m)):=by
        rw[div_pow];field_simp[g1.ne',u1,k0,pow_ne_zero m u1,pow_ne_zero m k0,pow_ne_zero m g1.ne']
       rw[hj]
       have u0:e*(((m+1:ℕ):Z)/(m:Z))^m<=d:=(mul_le_mul_of_nonneg_left v7 g8.le).trans_eq (by dsimp[d];ring)
       have hl:Kv*(d*d^m*(((m+1:ℕ):Z)*(m.factorial:Z)))/((ρ - r)*(ρ - r)^m)=d*(Kv*(d^m*(((m+1:ℕ):Z)*(m.factorial:Z)))/((ρ - r)*(ρ - r)^m)):=by ring
       rw[hl]
       exact mul_le_mul_of_nonneg_right u0 (by positivity)
      have kg:0<=(e/(r' - r))*(Kv*(d^m*(m.factorial:Z))/(ρ - r')^m):=by have:0 < r' - r:=sub_pos.2 k5;have:0 < ρ - r':=sub_pos.2 h9;positivity
      calc ∫ y in Zl r,(ZE i (ZF w' v) y)^2
       _ ≤ ∫ y in Zl r,∑ j:Fin k,(ZE j (ZF w' v) y)^2:=h8
       _ ≤ (e^2/(r' - r)^2)*∫ y in Zl r',(ZF w' v y)^2:=by rw[g9];exact q6
       _ ≤ (e^2/(r' - r)^2)*(Kv*(d^m*(m.factorial:Z))/(ρ - r')^m)^2:=mul_le_mul_of_nonneg_left kd (by positivity)
       _ = ((e/(r' - r))*(Kv*(d^m*(m.factorial:Z))/(ρ - r')^m))^2:=by rw[← div_pow e (r' - r),← mul_pow]
       _ ≤ (Kv*(d^(m+1)*((m+1).factorial:Z))/(ρ - r)^(m+1))^2:=pow_le_pow_left₀ kg ke 2
 have k1:∀(w₂ w₁:List (Fin k)) (f:ES (Fin k)->Z),
  ZF w₂ (ZF w₁ f)=ZF (w₂ ++ w₁) f:=by
  intro w₂ w₁ f;induction w₂ with
  | nil=>rfl
  | cons j w₂ ih=>simp only[List.cons_append,ZF,ih]
 let p:Z:=max 1 (d/(R/4));have g2:1<=p:=le_max_left _ _;have hx:0 < p:=lt_of_lt_of_le zero_lt_one g2;let h7:Z:=(2*max 1 R⁻¹)^k*sqrt (volume.real (Zl (m:=k) (R/2)))
 have v3:0<=h7:=by positivity
 let u2:Z:=(h7+1)*Kv*(2*p)^k*(k.factorial:Z);let u3:Z:=2*(k:Z)*p
 have q7:0 < u2:=by positivity
 have q8:0 < u3:=by positivity
 have q0:∀(w:List (Fin k)) (y:ES (Fin k)),y∈Zl (R/2) →
  |ZF w v y| <= (h7+1)*Kv*(2*p)^k*(k.factorial:Z)*(2*p)^w.length*(w.length.factorial:Z):=by
  intro w y q;let Cw:Z:=Kv*(2*p)^k*(k.factorial:Z)*(2*p)^w.length*(w.length.factorial:Z)
  have k9:0<=Cw:=by positivity
  have h5:Zl (m:=k) (R/2)=Zk (fun _ => -(R/2)) (fun _ => R/2):=Zp (R/2)
  have q9:CD ∞ (ZF w v) (Zl (R/2)):=(ZN (Zs R) h6 w).mono (fun z hz j=>(hz j).trans (half_lt_self s))
  have ha:=YD (m:=k) (a:=fun _ => -(R/2)) (b:=fun _ => R/2) (L:=R) (C:=Cw) s (fun _ => by linarith) k9 (h5 ▸ q9)
   (fun w₂ _ => by
    rw[← h5,k1]
    exact(((ZN (Zs R) h6 (w₂ ++ w)).continuousOn.pow 2).mono (fun z hz j=>(hz j).trans_lt (half_lt_self s))).integrableOn_compact (ZB (R/2)) |>.mono_set (fun z hz j=>(hz j).le))
   (fun w₂ hw₂=>by
    rw[← h5,k1]
    have g6:(w₂ ++ w).length<=k+w.length:=by simp;omega
    have kj:=u7 (w₂ ++ w).length (w₂ ++ w) rfl (R/2) c (half_pos s) (by dsimp[c];linarith) le_rfl
    have g4:c - R/2=R/4:=by dsimp[c];ring
    have kh:0<=Kv*(d^(w₂ ++ w).length*((w₂ ++ w).length.factorial:Z))/(c - R/2)^(w₂ ++ w).length:=by rw[g4];positivity
    refine kj.trans (pow_le_pow_left₀ kh ?_ 2)
    rw[g4]
    have u8:d^(w₂ ++ w).length/(R/4)^(w₂ ++ w).length<=p^(k+w.length):=by
     rw[← div_pow]
     calc (d/(R/4))^(w₂ ++ w).length<=p^(w₂ ++ w).length :=
      pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
      _ ≤ p^(k+w.length):=pow_le_pow_right₀ g2 g6
    have u9:((w₂ ++ w).length.factorial:Z)<=(2:Z)^(k+w.length)*(k.factorial:Z)*(w.length.factorial:Z):=by
     have h1:(w₂ ++ w).length.factorial<=(k+w.length).factorial:=Nat.factorial_le g6
     have h2:(k+w.length).factorial=(k+w.length).choose k*k.factorial*w.length.factorial:=by have hc:=Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k w.length);rw[Nat.add_sub_cancel_left] at hc;exact hc.symm
     have h3:(k+w.length).choose k<=2^(k+w.length):=Nat.choose_le_two_pow _ _
     have h4:(w₂ ++ w).length.factorial<=2^(k+w.length)*k.factorial*w.length.factorial:=h1.trans (by rw[h2];exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3))
     exact_mod_cast h4
    calc Kv*(d^(w₂ ++ w).length*((w₂ ++ w).length.factorial:Z))/(R/4)^(w₂ ++ w).length
     _ = Kv*(d^(w₂ ++ w).length/(R/4)^(w₂ ++ w).length)*((w₂ ++ w).length.factorial:Z):=by ring
     _ ≤ Kv*p^(k+w.length)*((2:Z)^(k+w.length)*(k.factorial:Z)*(w.length.factorial:Z)):=mul_le_mul (mul_le_mul_of_nonneg_left u8 u6.le) u9 (by positivity) (by positivity)
     _ = Cw:=by dsimp[Cw];rw[pow_add,pow_add,mul_pow,mul_pow];ring)
   (h5 ▸ q)
  rw[← h5] at ha
  calc |ZF w v y| <= h7*Cw:=by simpa[h7,mul_assoc] using ha
   _ ≤ (h7+1)*Cw:=mul_le_mul_of_nonneg_right (by linarith) k9
   _ = (h7+1)*Kv*(2*p)^k*(k.factorial:Z)*(2*p)^w.length*(w.length.factorial:Z):=by dsimp[Cw];ring
 have g3:∀(n:ℕ) (y:ES (Fin k)),y∈Zl (R/2) →
  ‖iteratedFDeriv Z n v y‖<=u2*u3^n*(n.factorial:Z):=by
  intro n y q;have q1:CD ∞ v (Zl (R/2)):=h6.mono (fun z hz j=>(hz j).trans (half_lt_self s))
  have ki:∀ idx:Fin n->Fin k,
   ‖(iteratedFDeriv Z n v y) (fun r=>Zj (idx r))‖<=u2*(2*p)^n*(n.factorial:Z):=by
   intro idx;rw[ZR (Zs (R/2)) q1 idx q,norm_eq_abs];simpa[u2,List.length_ofFn] using q0 (List.ofFn idx) y q
  have hm:=Zg (iteratedFDeriv Z n v y) (by positivity) ki
  refine hm.trans_eq ?_
  dsimp[u3];rw[mul_pow,mul_pow];ring
 have hn:(0:ES (Fin k))∈closure (Zl (R/2)):=subset_closure (fun j=>by simpa using half_pos s)
 rcases Zi (Zs (R/2)) (Zy (R/2)) hn (h6.mono (fun z hz j=>(hz j).trans (half_lt_self s))) q7 q8 g3 with
  ⟨F,hF_an,hF_eq⟩
 have hb:AN F 0:=hF_an 0 (Metric.mem_ball_self (by positivity))
 have hd:AN v 0:=by
  refine hb.congr ?_
  filter_upwards[inter_mem (Metric.ball_mem_nhds 0 (by positivity:0 < 1/(2*u3))) ((Zs (R/2)).mem_nhds (fun j=>by simpa using half_pos s))] with y q
  exact hF_eq y q
 have ho:u=fun x=>v (x - k2):=by ext x;simp[v]
 rw[ho];have v0:AN (fun x:ES (Fin k)=>x - k2) k2:=analyticAt_id.sub analyticAt_const
 exact AnalyticAt.comp (g:=v) (f:=fun x=>x - k2) (by simpa using hd) v0
lemma XL {n:ℕ} {ρ δ₀:Z} (d:0 < δ₀) (_hδ₀_lt:2*δ₀ < ρ)
 {g:ES (Fin (n+1))->Z} (f:CO g (Zn ρ))
 (i:∀ y∈Zn ρ,((∃ j:Fin n,ρ - δ₀ <= |y j.castSucc|)\/y (Fin.last n)<=δ₀\/ρ - δ₀<=y (Fin.last n))->g y=0) :
 IntegrableOn g (Zn ρ) volume:=by
 let K:Set (ES (Fin (n+1))) :=
  {y | (∀ j:Fin n,|y j.castSucc| <= ρ - δ₀)/\δ₀<=y (Fin.last n)/\y (Fin.last n)<=ρ - δ₀}
 have b:K⊆Zn ρ:=fun y ⟨ht,hs1,hs2⟩=>⟨fun j=>(ht j).trans_lt (by linarith),d.trans_le hs1,hs2.trans_lt (by linarith)⟩
 have a:IK K:=by
  have l:IC K:=by
   have h1:IC {y:ES (Fin (n+1)) | ∀ j:Fin n,|y j.castSucc| <= ρ - δ₀}:=by
    rw[show {y:ES (Fin (n+1)) | ∀ j:Fin n,|y j.castSucc| <= ρ - δ₀}=⋂ j:Fin n,{y | |y j.castSucc| <= ρ - δ₀} by ext y;simp]
    exact isClosed_iInter fun j=>isClosed_le (EuclideanSpace.proj j.castSucc).continuous.abs continuous_const
   exact h1.inter ((isClosed_le continuous_const (EuclideanSpace.proj (Fin.last n)).continuous).inter (isClosed_le (EuclideanSpace.proj (Fin.last n)).continuous continuous_const))
  exact(ZC ρ).of_isClosed_subset l fun y hy=>⟨fun j=>(hy.1 j).trans (by linarith),d.le.trans hy.2.1,hy.2.2.trans (by linarith)⟩
 have c:IntegrableOn g K volume:=(f.mono b).integrableOn_compact a;rw[IntegrableOn]
 have e:Measure.restrict volume (Zn (n:=n) ρ) =
  Measure.restrict volume K+Measure.restrict volume (Zn ρ \ K):=by
  rw[← Measure.restrict_union disjoint_sdiff_self_right ((Zw ρ).diff a.measurableSet),union_sdiff_cancel b]
 rw[e];refine Integrable.add_measure c ((integrable_zero _ _ _).congr ?_)
 filter_upwards[ae_restrict_mem ((Zw ρ).diff a.measurableSet)] with y ⟨m,k⟩
 symm;apply i y m;simp only[K,mem_ofPred_eq,not_and_or,not_forall,not_le] at k
 rcases k with⟨j,p⟩ | hs1 | hs2
 · exact Or.inl ⟨j,p.le⟩
 · exact Or.inr (Or.inl hs1.le)
 · exact Or.inr (Or.inr hs2.le)
lemma XM {U:Set Z} (hU:IsOpen U) {f:Z->Z} (hf:DO f U) :
 volume {t∈U | f t=0/\deriv f t≠0}=0:=by
 let S:Set Z:={t∈U | f t=0/\deriv f t≠0}
 have a:S.Countable:=by
  have l:∀ t:S,∃ q:ℚ × ℚ,(q.1:Z) < t.1/\t.1 < (q.2:Z) ∧
   ∀ s∈S,(q.1:Z) < s->s < (q.2:Z)->s=t.1:=by
   intro ⟨t,y,v,e⟩;have hd:HasDerivAt f (deriv f t) t:=(hf.differentiableAt (hU.mem_nhds y)).hasDerivAt;have b:=hasDerivAt_iff_tendsto_slope_zero.1 hd
   have c:∀ᶠ h in nhdsWithin (0:Z) {0}ᶜ,h⁻¹*(f (t+h) - f t)≠0:=by have:=b.eventually_ne e;simpa[slope,vsub_eq_sub,smul_eq_mul] using this
   rcases Metric.mem_nhdsWithin_iff.1 c with⟨ε,h7,m⟩
   rcases exists_rat_btwn (show t - ε < t by linarith) with⟨w,z,i⟩
   rcases exists_rat_btwn (show t < t+ε by linarith) with⟨x,j,h0⟩
   refine⟨(w,x),i,j,fun s hs h1 h2=>?_⟩
   by_contra hne
   have n:s - t∈Metric.ball (0:Z) ε∩({0}:Set Z)ᶜ:=by
    refine⟨Metric.mem_ball.2 ?_,sub_ne_zero.2 hne⟩
    rw[Real.dist_eq,sub_zero,abs_lt];constructor <;> linarith
   have d:=m n;change (s - t)⁻¹*(f (t+(s - t)) - f t)≠0 at d
   have p:t+(s - t)=s:=by ring
   rw[p,hs.2.1,v,sub_self,mul_zero] at d;exact d rfl
  choose q h3 h4 k using l
  have u:Function.Injective q:=fun t₁ t₂ hEq=>by apply Subtype.ext;exact k t₂ t₁.1 t₁.2 (hEq ▸ h3 t₁) (hEq ▸ h4 t₁)
  exact countable_coe_iff.1 u.countable
 exact a.measure_zero volume
lemma XN {n:ℕ} {r:Z}
 {w:ES (Fin (n+1))->Z} (hw:CD 1 w (Zn r)) :
 ∀ᵐ y ∂(volume.restrict (Zn r)),w y=0->∀ a:Fin (n+1),ZE a w y=0:=by
 have h4:∀ a:Fin (n+1),
  ∀ᵐ y ∂(volume.restrict (Zn r)),w y=0->ZE a w y=0:=by
  intro a;rw[ae_restrict_iff' (Zw r)]
  let S:Set (ES (Fin (n+1))):={y∈Zn r | w y=0/\ZE a w y≠0}
  have h5:MS S:=by
   have x:CO (ZE a w) (Zn r):=(C1 (Zj a)).continuous.comp_continuousOn (hw.fderiv_of_isOpen (Zt r) (le_of_eq (zero_add 1))).continuousOn
   have h6:IsOpen {y∈Zn r | w y≠0}:=hw.continuousOn.isOpen_inter_preimage (Zt r) isOpen_ne
   have h0:IsOpen {y∈Zn r | ZE a w y≠0}:=x.isOpen_inter_preimage (Zt r) isOpen_ne
   have g0:S={y∈Zn r | ZE a w y≠0} \ {y∈Zn r | w y≠0}:=by ext y;simp only[S,mem_ofPred_eq,Set.mem_sdiff,not_and,not_not];tauto
   rw[g0];exact h0.measurableSet.diff h6.measurableSet
  have k1:volume S=0:=by
   let e:=Yg (m:=n) a;have g1:=Yl (m:=n) a;have k6:e ⁻¹' (e '' S)=S:=e.preimage_image S
   have f:MS (e '' S):=by rw[show e '' S=e.symm ⁻¹' S from e.image_eq_preimage_symm S];exact e.symm.measurable h5
   rw[← k6,g1.measure_preimage f.nullMeasurableSet,Measure.prod_apply_symm f]
   have k2:∀ y':ES (Fin n),volume ((fun t=>(t,y')) ⁻¹' (e '' S))=0:=by
    intro y';let d:Z:=if a=Fin.last n then 0 else -r;let g:Z->Z:=fun t=>w (e.symm (t,y'))
    by_cases k5:∀ j:Fin n,(e.symm (0,y')) (a.succAbove j)∈Ioo (if a.succAbove j=Fin.last n then 0 else -r) r
    · have k:∀ t∈Ioo d r,e.symm (t,y')∈Zn r:=fun t ht=>by
       rw[Zq];intro i
       by_cases q:i=a
       · subst q;simpa[e,d] using ht
       · rcases Fin.exists_succAbove_eq q with⟨j,rfl⟩
         have k3:e.symm (t,y') (a.succAbove j)=e.symm (0,y') (a.succAbove j):=by simp[e]
         rw[k3];exact k5 j
      have l:∀ t:Z,(fun s:Z=>e.symm (s,y'))=fun s=>e.symm (t,y')+(s - t)•Zj a:=by
       intro t;ext s i
       by_cases q:i=a
       · subst q;simp[e,Zj,PiLp.add_apply,PiLp.smul_apply]
       · rcases Fin.exists_succAbove_eq q with⟨j,rfl⟩;simp[e,Zj,PiLp.add_apply,PiLp.smul_apply,Fin.succAbove_ne a j]
      have h7:DO g (Ioo d r):=by
       intro t ht
       have h8:DA w (e.symm (t,y')):=(hw.differentiableOn (by simp)).differentiableAt ((Zt r).mem_nhds (k t ht))
       have p:HasDerivAt (fun s:Z=>e.symm (s,y')) (Zj a) t:=by rw[l t];simpa using (((hasDerivAt_id t).sub_const t).smul_const (Zj a)).const_add (e.symm (t,y'))
       exact(h8.hasFDerivAt.comp_hasDerivAt t p).differentiableAt.differentiableWithinAt
      have k7:((fun t=>(t,y')) ⁻¹' (e '' S))⊆{t∈Ioo d r | g t=0/\deriv g t≠0}:=by
       intro t ht;rcases ht with⟨z,v,c⟩;change e z=(t,y') at c
       have b:z=e.symm (t,y'):=by rw[← c,e.symm_apply_apply]
       have h2:t∈Ioo d r:=by have h1:=(Zq r) ▸ v.1;have h3:=h1 a;rw[b] at h3;simpa[e,d] using h3
       have u:deriv g t=ZE a w z:=by
        have h8:DA w (e.symm (t,y')):=(hw.differentiableOn (by simp)).differentiableAt ((Zt r).mem_nhds (k t h2))
        have p:HasDerivAt (fun s:Z=>e.symm (s,y')) (Zj a) t:=by rw[l t];simpa using (((hasDerivAt_id t).sub_const t).smul_const (Zj a)).const_add (e.symm (t,y'))
        rw[b];exact(h8.hasFDerivAt.comp_hasDerivAt t p).deriv
       exact⟨h2,by show w (e.symm (t,y'))=0;rw[← b];exact v.2.1,by rw[u];exact v.2.2⟩
      exact measure_mono_null k7 (XM isOpen_Ioo h7)
    · have k8:((fun t=>(t,y')) ⁻¹' (e '' S))=∅:=by
       ext t;simp only[mem_preimage,mem_empty_iff_false,iff_false];rintro ⟨z,v,c⟩;change e z=(t,y') at c;apply k5;intro j
       have b:z=e.symm (t,y'):=by rw[← c,e.symm_apply_apply]
       have h1:=(Zq r) ▸ v.1;have hj:=h1 (a.succAbove j);rw[b] at hj;simpa[e] using hj
      rw[k8,measure_empty]
   simp_rw [k2];simp
  have g2:∀ᵐ y ∂volume,y ∉ S:=by rw[ae_iff];simpa using k1
  filter_upwards[g2] with y hy h9 k0
  by_contra hpd_ne;exact hy ⟨h9,k0,hpd_ne⟩
 filter_upwards[eventually_all.2 h4] with y hy k0 a
 exact hy a k0
lemma XO {n:ℕ} {A:Fin (n+1)->Fin (n+1)->Z} {lam0 Lam0:Z} (hlam0:0 < lam0) (hA_symm:∀ a b,A a b=A b a) (hA_ellip:∀ ξ:Fin (n+1)->Z,lam0*(∑ a,(ξ a)^2)<=∑ a,∑ b,A a b*ξ a*ξ b/\∑ a,∑ b,A a b*ξ a*ξ b<=Lam0*(∑ a,(ξ a)^2))
 (a b:Fin (n+1)) : |A a b| <= Lam0:=by
 have d:∀ c:Fin (n+1),0<=A c c/\A c c<=Lam0:=by
  intro c;let f:Fin (n+1)->Z:=Pi.single c 1;have h:=hA_ellip f
  have l:∑ i:Fin (n+1),(f i)^2=1:=by simp[f,Pi.single_apply]
  have m:∑ i:Fin (n+1),∑ j:Fin (n+1),A i j*f i*f j=A c c:=by simp[f,Pi.single_apply]
  rw[l,m,mul_one,mul_one] at h
  exact⟨by linarith,h.2⟩
 by_cases k:a=b
 · subst k;rw[abs_of_nonneg (d a).1];exact(d a).2
 · have e:∀ s:Z,s=1\/s=-1->0<=A a a+A b b+2*s*A a b:=by
    intro s u;let ξ:Fin (n+1)->Z:=fun i=>if i=a then 1 else if i=b then s else 0
    have h:=(hA_ellip ξ).1;have v:0<=lam0*∑ i:Fin (n+1),(ξ i)^2:=mul_nonneg hlam0.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hq:∑ i:Fin (n+1),∑ j:Fin (n+1),A i j*ξ i*ξ j=A a a+A b b+2*s*A a b:=by
     have p:∀ i:Fin (n+1),∑ j:Fin (n+1),A i j*ξ i*ξ j =
      A i a*ξ i+A i b*ξ i*s:=fun i=>by
      rw[Finset.sum_eq_add a b k (fun j _ hj=>by simp[ξ,hj.1,hj.2]) (fun ha=>(ha (Finset.mem_univ a)).elim) (fun hb=>(hb (Finset.mem_univ b)).elim)]
      simp[ξ,k,Ne.symm k]
     simp_rw [p]
     rw[Finset.sum_eq_add a b k (fun i _ hi=>by simp[ξ,hi.1,hi.2]) (fun ha=>(ha (Finset.mem_univ a)).elim) (fun hb=>(hb (Finset.mem_univ b)).elim)]
     have q:s*s=1:=by rcases u with rfl | rfl <;> norm_num
     simp only[ξ,if_true,if_neg (Ne.symm k),hA_symm b a];linear_combination A b b*q
    linarith
   have hp:=e 1 (Or.inl rfl);have hm:=e (-1) (Or.inr rfl);rw[abs_le];constructor <;> linarith[(d a).2,(d b).2]
lemma XP {α:Type*} [MeasurableSpace α] {μ:Measure α}
 {f g:α->Z} (u:Integrable (fun x=>(f x)^2) μ) (l:Integrable (fun x=>(g x)^2) μ)
 (b:Integrable (fun x=>f x*g x) μ) :
 sqrt (∫ x,(f x+g x)^2 ∂μ)<=sqrt (∫ x,(f x)^2 ∂μ)+sqrt (∫ x,(g x)^2 ∂μ):=by
 have c:0<=∫ x,(f x)^2 ∂μ:=integral_nonneg fun _ => sq_nonneg _
 have j:0<=∫ x,(g x)^2 ∂μ:=integral_nonneg fun _ => sq_nonneg _
 have w:∫ x,f x*g x ∂μ<=sqrt (∫ x,(f x)^2 ∂μ)*sqrt (∫ x,(g x)^2 ∂μ):=by
  by_cases h0:∫ x,(f x)^2 ∂μ=0
  · have p:∀ t:Z,0<=t^2*(∫ x,(g x)^2 ∂μ)+2*t*(∫ x,f x*g x ∂μ):=fun t=>by
     have h1:0<=∫ x,(f x+t*g x)^2 ∂μ:=integral_nonneg fun _ => sq_nonneg _
     have a:(fun x=>(f x+t*g x)^2)=fun x=>(f x)^2+(2*t*(f x*g x)+t^2*(g x)^2):=by ext x;ring
     have e:Integrable (fun x=>2*t*(f x*g x)+t^2*(g x)^2) μ:=(b.const_mul (2*t)).add (l.const_mul (t^2))
     rw[a,integral_add u e,integral_add (b.const_mul (2*t)) (l.const_mul (t^2)),integral_const_mul,integral_const_mul,h0,zero_add] at h1;linarith
    have q:∫ x,f x*g x ∂μ=0:=by
     by_contra hne
     let B:=∫ x,f x*g x ∂μ;let G:=∫ x,(g x)^2 ∂μ;have s:=p (-B/(G+1))
     have m:0 < G+1:=by linarith
     have d:(-B/(G+1))^2*G+2*(-B/(G+1))*B=-B^2*(G+2)/(G+1)^2:=by field_simp[m.ne'];ring
     rw[d] at s
     have v:-B^2*(G+2)/(G+1)^2 < 0:=div_neg_of_neg_of_pos (by nlinarith[sq_pos_of_ne_zero hne,j]) (sq_pos_of_pos m)
     linarith
    rw[q];positivity
  · have i:0 < ∫ x,(f x)^2 ∂μ:=lt_of_le_of_ne c (Ne.symm h0);let t:Z:=-(∫ x,f x*g x ∂μ)/(∫ x,(f x)^2 ∂μ);have h1:0<=∫ x,(t*f x+g x)^2 ∂μ:=integral_nonneg fun _ => sq_nonneg _
    have a:(fun x=>(t*f x+g x)^2)=fun x=>t^2*(f x)^2+(2*t*(f x*g x)+(g x)^2):=by ext x;ring
    have e:Integrable (fun x=>2*t*(f x*g x)+(g x)^2) μ:=(b.const_mul (2*t)).add l
    rw[a,integral_add (u.const_mul (t^2)) e,integral_add (b.const_mul (2*t)) l,integral_const_mul,integral_const_mul] at h1
    have n:(∫ x,f x*g x ∂μ)^2<=(∫ x,(f x)^2 ∂μ)*(∫ x,(g x)^2 ∂μ):=by
     dsimp[t] at h1
     have d:(-(∫ x,f x*g x ∂μ)/∫ x,f x^2 ∂μ)^2*(∫ x,f x^2 ∂μ)+2*(-(∫ x,f x*g x ∂μ)/∫ x,f x^2 ∂μ)*(∫ x,f x*g x ∂μ) =
      -(∫ x,f x*g x ∂μ)^2/(∫ x,f x^2 ∂μ):=by
      field_simp[i.ne'];ring
     rw[← add_assoc,d,neg_div] at h1
     have h2:(∫ x,f x*g x ∂μ)^2/(∫ x,f x^2 ∂μ)<=∫ x,g x^2 ∂μ:=by linarith
     rwa[div_le_iff₀ i,mul_comm] at h2
    have h3:=sqrt_le_sqrt n;rw[sqrt_mul c] at h3
    exact(le_abs_self _).trans (by rwa[sqrt_sq_eq_abs] at h3)
 have a:(fun x=>(f x+g x)^2)=fun x=>(f x)^2+(2*(f x*g x)+(g x)^2):=by ext x;ring
 have k:∫ x,(f x+g x)^2 ∂μ<=(sqrt (∫ x,(f x)^2 ∂μ)+sqrt (∫ x,(g x)^2 ∂μ))^2:=by
  have e:Integrable (fun x=>2*(f x*g x)+(g x)^2) μ:=(b.const_mul 2).add l
  rw[a,integral_add u e,integral_add (b.const_mul 2) l,integral_const_mul];rw[add_sq,sq_sqrt c,sq_sqrt j];linarith
 exact(sqrt_le_sqrt k).trans_eq (sqrt_sq (by positivity))
lemma XQ {α ι:Type*} [MeasurableSpace α] {μ:Measure α} (s:Finset ι) {f:ι->α->Z} (u:∀ i∈s,Integrable (fun x=>(f i x)^2) μ) (e:∀ i∈s,AEStronglyMeasurable (f i) μ) :
 sqrt (∫ x,(∑ i∈s,f i x)^2 ∂μ)<=∑ i∈s,sqrt (∫ x,(f i x)^2 ∂μ):=by
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert a s ha ih =>
  have k:Integrable (fun x=>(f a x)^2) μ:=u a (Finset.mem_insert_self a s)
  have p:AEStronglyMeasurable (f a) μ:=e a (Finset.mem_insert_self a s);have l:∀ i∈s,Integrable (fun x=>(f i x)^2) μ:=fun i hi=>u i (Finset.mem_insert_of_mem hi)
  have m:∀ i∈s,AEStronglyMeasurable (f i) μ:=fun i hi=>e i (Finset.mem_insert_of_mem hi)
  have b:AEStronglyMeasurable (fun x=>∑ i∈s,f i x) μ:=Finset.aestronglyMeasurable_fun_sum s m
  have c:Integrable (fun x=>(∑ i∈s,f i x)^2) μ:=by
   have d:Integrable (fun x=>(s.card:Z)*∑ i∈s,(f i x)^2) μ:=(integrable_finsetSum s l).const_mul _
   refine d.mono' (b.pow 2) (Eventually.of_forall fun x=>?_)
   rw[norm_eq_abs,abs_of_nonneg (sq_nonneg _)];have n:=Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:Z)) (fun i=>f i x)
   simp only[one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at n;exact n
  have j:Integrable (fun x=>f a x*∑ i∈s,f i x) μ:=by
   have d:Integrable (fun x=>(f a x)^2+(∑ i∈s,f i x)^2) μ:=k.add c
   refine d.mono' (p.mul b) (Eventually.of_forall fun x=>?_)
   rw[norm_eq_abs]
   have : |f a x*∑ i∈s,f i x| <= (f a x)^2+(∑ i∈s,f i x)^2:=by rw[abs_le];constructor <;> nlinarith[sq_nonneg (f a x+∑ i∈s,f i x),sq_nonneg (f a x - ∑ i∈s,f i x)]
   exact this
  have q:(fun x=>(∑ i∈insert a s,f i x)^2)=fun x=>(f a x+∑ i∈s,f i x)^2:=funext fun x=>by rw[Finset.sum_insert ha]
  rw[q,Finset.sum_insert ha];exact(XP k c j).trans (add_le_add le_rfl (ih l m))
lemma XR {δ t:Z} (a : |t| <= δ):Yp δ t=0:=by simp[Yp,a]
lemma XS {α:Type*} [LinearOrder α] (s:Finset α) (f:α->Z) :
 ((s.sort (· ≤ ·)).map f).sum=∑ x∈s,f x:=by
 rw[← Multiset.sum_coe,← Multiset.map_coe,Finset.sort_eq,Finset.sum_eq_multiset_sum]
lemma XT {l₁ l₂:List Z} (h:l₁.Sublist l₂) (b:∀ x∈l₂,0<=x) :
 l₁.sum<=l₂.sum:=by
 induction h with
 | slnil=>exact le_rfl
 | cons a _ ih =>
  simp only[List.sum_cons];have ha:0<=a:=b a (List.mem_cons_self ..);linarith[ih fun x hx=>b x (List.mem_cons_of_mem _ hx)]
 | cons_cons a _ ih =>
  simp only[List.sum_cons];linarith[ih fun x hx=>b x (List.mem_cons_of_mem _ hx)]
lemma XU {x y:Z} (c:0<=x) (d:0<=y) :
 sqrt (x+y)<=sqrt x+sqrt y:=by
 have a:x+y<=(sqrt x+sqrt y)^2:=by
  rw[add_sq,sq_sqrt c,sq_sqrt d]
  have b:0<=2*sqrt x*sqrt y:=by positivity
  linarith only [b]
 exact(sqrt_le_sqrt a).trans_eq (sqrt_sq (by positivity))
def XV (n:ℕ) (lam0 Lam0:Z):Z:=max 1 ((2/lam0)*max (((n+1:ℕ):Z)*(4*((n+1:ℕ):Z)^2*Lam0^2/lam0+lam0)*(4*ZZ)^2) (2/lam0))
lemma XW (n:ℕ) {lam0 Lam0:Z}:0 < XV n lam0 Lam0:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
lemma XX {n:ℕ} {r ρ lam0 Lam0 δ:Z}
 (g4:r < ρ) (hlam0:0 < lam0) (hLam0:0 < Lam0) (k9:0 < δ)
 {A:Fin (n+1)->Fin (n+1)->Z}
 (hA_symm:∀ a b,A a b=A b a)
 (hA_ellip:∀ ξ:Fin (n+1)->Z,lam0*(∑ a,(ξ a)^2)<=∑ a,∑ b,A a b*ξ a*ξ b/\∑ a,∑ b,A a b*ξ a*ξ b<=Lam0*(∑ a,(ξ a)^2))
 (y:ES (Fin (n+1))) (wy:Z) (dw F:Fin (n+1)->Z) :
 let c:ES (Fin (n+1))->Z:=Z8 r ρ;let p:Z:=Yp δ wy;let q:Z:=Yo δ wy;let i:Fin (n+1)->Z:=fun a=>c y^2*p*dw a+2*c y*q*ZE a c y
 let c1:Z:=((n+1:ℕ):Z)*(4*((n+1:ℕ):Z)^2*Lam0^2/lam0+lam0)*(4*ZZ)^2;let c2:Z:=2/lam0
 (lam0/2)*(c y^2*p*∑ a:Fin (n+1),(dw a)^2)<=((∑ a:Fin (n+1),∑ b:Fin (n+1),A a b*dw b*i a) - (∑ a:Fin (n+1),F a*i a))+(c1*(1/(ρ - r)^2)*wy^2+c2*∑ a:Fin (n+1),(F a)^2):=by
 intro c p q i c1 c2;have e:=Z9 r ρ y;have d:=Yr k9 wy;have l:=Ys k9 wy
 have m:∑ a:Fin (n+1),∑ b:Fin (n+1),A a b*dw b*i a =
  c y^2*p*(∑ a:Fin (n+1),∑ b:Fin (n+1),A a b*dw b*dw a)+∑ a:Fin (n+1),∑ b:Fin (n+1),2*c y*q*A a b*dw b*ZE a c y:=by
  simp_rw [i,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
 have s:∑ a:Fin (n+1),F a*i a =
  ∑ a:Fin (n+1),c y^2*p*(F a*dw a)+∑ a:Fin (n+1),2*c y*q*F a*ZE a c y:=by
  simp_rw [i,mul_add,Finset.sum_add_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun a _ => by ring
 have g9:lam0*(c y^2*p*∑ a:Fin (n+1),(dw a)^2) ≤
  c y^2*p*∑ a:Fin (n+1),∑ b:Fin (n+1),A a b*dw b*dw a:=by
  have he:=(hA_ellip dw).1
  have g0:∑ a:Fin (n+1),∑ b:Fin (n+1),A a b*dw b*dw a =
   ∑ a:Fin (n+1),∑ b:Fin (n+1),A a b*dw a*dw b:=by
   rw[Finset.sum_comm]
   exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw[hA_symm b a]
  rw[g0];have:=mul_le_mul_of_nonneg_left he (mul_nonneg (sq_nonneg (c y)) d.1);linarith
 have q0:-(∑ a:Fin (n+1),∑ b:Fin (n+1),2*c y*q*A a b*dw b*ZE a c y) ≤
  (lam0/4)*(c y^2*p*∑ b:Fin (n+1),(dw b)^2)+(4*((n+1:ℕ):Z)^2*Lam0^2/lam0)*wy^2*∑ a:Fin (n+1),(ZE a c y)^2:=by
  have k6:∀ a b:Fin (n+1),
   -(2*c y*q*A a b*dw b*ZE a c y)<=(lam0/(4*((n+1:ℕ):Z)))*(c y^2*p*(dw b)^2)+(4*((n+1:ℕ):Z)*Lam0^2/lam0)*wy^2*(ZE a c y)^2:=by
   intro a b
   have k7 : |A a b| <= Lam0:=XO hlam0 hA_symm hA_ellip a b
   rcases eq_or_lt_of_le d.1 with hp0 | hp_pos
   · have g5:q=0:=by nlinarith[l,sq_nonneg q]
     have g1:p=0:=hp0.symm;rw[g5,g1];simp only[mul_zero,zero_mul,neg_zero,zero_add];positivity
   · have h8 : |q| <= |wy| * sqrt p:=by have h1:=sqrt_le_sqrt l;rw[sqrt_sq_eq_abs,sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs] at h1;exact h1
     let α:Z:=lam0/(4*((n+1:ℕ):Z))
     have k:0 < α:=by positivity
     let X:Z:=sqrt p * |c y*dw b|
     let Y:Z:=Lam0 * |wy*ZE a c y|
     have g8:-(2*c y*q*A a b*dw b*ZE a c y)<=2*X*Y:=by
      dsimp[X,Y]
      calc -(2*c y*q*A a b*dw b*ZE a c y)
       _ ≤ |2*c y*q*A a b*dw b*ZE a c y| := neg_le_abs _
       _ = 2 * |q| * |A a b| * |c y*dw b| * |ZE a c y| := by simp only[abs_mul,abs_of_pos (by norm_num:(0:Z) < 2)];ring
       _ ≤ 2*(|wy| * sqrt p)*Lam0 * |c y*dw b| * |ZE a c y| := by
        have h1 : |q| * |A a b| <= (|wy| * sqrt p)*Lam0:=mul_le_mul h8 k7 (abs_nonneg _) (mul_nonneg (abs_nonneg _) (sqrt_nonneg _))
        have h2:=mul_le_mul_of_nonneg_left h1 (by norm_num:(0:Z)<=2)
        have h3:=mul_le_mul_of_nonneg_right h2 (mul_nonneg (abs_nonneg (c y*dw b)) (abs_nonneg (ZE a c y)));linarith
       _ = 2*(sqrt p * |c y*dw b|)*(Lam0 * |wy*ZE a c y|):=by rw[abs_mul wy];ring
     have x:2*X*Y<=α*X^2+α⁻¹*Y^2:=by
      have k8:0<=(sqrt α*X - (sqrt α)⁻¹*Y)^2:=sq_nonneg _;have h4:sqrt α^2=α:=sq_sqrt k.le
      have h9:(sqrt α)⁻¹^2=α⁻¹:=by rw[inv_pow,h4]
      have k0:sqrt α*(sqrt α)⁻¹=1:=mul_inv_cancel₀ (sqrt_pos.2 k).ne'
      have k1:(sqrt α*X - (sqrt α)⁻¹*Y)^2=α*X^2+α⁻¹*Y^2 - 2*X*Y:=by linear_combination X^2*h4+Y^2*h9 - 2*X*Y*k0
      linarith
     have k2:X^2=c y^2*p*(dw b)^2:=by dsimp[X];rw[mul_pow,sq_sqrt d.1,sq_abs,mul_pow];ring
     have k3:Y^2=Lam0^2*wy^2*(ZE a c y)^2:=by dsimp[Y];rw[mul_pow,sq_abs,mul_pow];ring
     have k4:α⁻¹*(Lam0^2*wy^2*(ZE a c y)^2) =
      (4*((n+1:ℕ):Z)*Lam0^2/lam0)*wy^2*(ZE a c y)^2:=by
      dsimp[α];field_simp[hlam0.ne']
     rw[k2,k3,k4] at x;dsimp[α] at x;linarith
  have f:=Finset.sum_le_sum fun a (_ : a∈Finset.univ)=>Finset.sum_le_sum fun b (_ : b∈Finset.univ)=>k6 a b
  simp only[Finset.sum_neg_distrib,Finset.sum_add_distrib] at f
  have h1:∑ _a:Fin (n+1),∑ b:Fin (n+1),(lam0/(4*((n+1:ℕ):Z)))*(c y^2*p*(dw b)^2) =
   (lam0/4)*(c y^2*p*∑ b:Fin (n+1),(dw b)^2):=by
   rw[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,← Finset.mul_sum]
   have g6:((n+1:ℕ):Z)≠0:=by positivity
   field_simp[g6]
  have h2:∑ a:Fin (n+1),∑ _b:Fin (n+1),(4*((n+1:ℕ):Z)*Lam0^2/lam0)*wy^2*(ZE a c y)^2 =
   (4*((n+1:ℕ):Z)^2*Lam0^2/lam0)*wy^2*∑ a:Fin (n+1),(ZE a c y)^2:=by
   simp_rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
   ring
  linarith
 have q1:∑ a:Fin (n+1),c y^2*p*(F a*dw a) ≤
  (lam0/4)*(c y^2*p*∑ a:Fin (n+1),(dw a)^2)+(1/lam0)*∑ a:Fin (n+1),(F a)^2:=by
  have u:∀ a:Fin (n+1),c y^2*p*(F a*dw a) ≤
   (lam0/4)*(c y^2*p*(dw a)^2)+(1/lam0)*(F a)^2:=fun a=>by
   have h1:F a*dw a<=(lam0/4)*(dw a)^2+(1/lam0)*(F a)^2:=by
    have k8:0<=(sqrt lam0/2*dw a - (sqrt lam0)⁻¹*F a)^2:=sq_nonneg _;have j:=sq_sqrt hlam0.le
    have v:(sqrt lam0)⁻¹^2=1/lam0:=by rw[inv_pow,j,one_div]
    have w:sqrt lam0*(sqrt lam0)⁻¹=1:=mul_inv_cancel₀ (sqrt_pos.2 hlam0).ne'
    have k1:(sqrt lam0/2*dw a - (sqrt lam0)⁻¹*F a)^2 =
     (lam0/4)*(dw a)^2+(1/lam0)*(F a)^2 - F a*dw a:=by
     linear_combination ((dw a)^2/4)*j+(F a)^2*v - (F a*dw a)*w
    linarith
   have h5:0<=c y^2*p:=mul_nonneg (sq_nonneg _) d.1
   have z:c y^2*p<=1:=mul_le_one₀ (by nlinarith[e.1,e.2]) d.1 d.2
   have h2:=mul_le_mul_of_nonneg_left h1 h5
   have h3:c y^2*p*((1/lam0)*(F a)^2)<=(1/lam0)*(F a)^2:=mul_le_of_le_one_left (by positivity) z
   linarith
  have f:=Finset.sum_le_sum fun a (_ : a∈Finset.univ)=>u a
  refine f.trans_eq ?_
  rw[Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
 have q2:∑ a:Fin (n+1),2*c y*q*F a*ZE a c y ≤
  lam0*wy^2*(∑ a:Fin (n+1),(ZE a c y)^2)+(1/lam0)*∑ a:Fin (n+1),(F a)^2:=by
  have k5:q^2<=wy^2:=l.trans (mul_le_of_le_one_right (sq_nonneg _) d.2)
  have h6:c y^2<=1:=by nlinarith[e.1,e.2]
  have u:∀ a:Fin (n+1),2*c y*q*F a*ZE a c y ≤
   lam0*wy^2*(ZE a c y)^2+(1/lam0)*(F a)^2:=fun a=>by
   have k8:0<=(sqrt lam0*(c y*q*ZE a c y) - (sqrt lam0)⁻¹*F a)^2:=sq_nonneg _;have j:=sq_sqrt hlam0.le
   have v:(sqrt lam0)⁻¹^2=1/lam0:=by rw[inv_pow,j,one_div]
   have w:sqrt lam0*(sqrt lam0)⁻¹=1:=mul_inv_cancel₀ (sqrt_pos.2 hlam0).ne'
   have k1:(sqrt lam0*(c y*q*ZE a c y) - (sqrt lam0)⁻¹*F a)^2 =
    lam0*(c y^2*q^2*(ZE a c y)^2)+(1/lam0)*(F a)^2 - 2*(c y*q*ZE a c y)*F a:=by
    linear_combination (c y^2*q^2*(ZE a c y)^2)*j+(F a)^2*v - (2*(c y*q*ZE a c y)*F a)*w
   have h2:c y^2*q^2<=wy^2:=(mul_le_of_le_one_left (sq_nonneg q) h6).trans k5
   have h3:lam0*(c y^2*q^2*(ZE a c y)^2)<=lam0*wy^2*(ZE a c y)^2:=by have:=mul_le_mul_of_nonneg_right h2 (sq_nonneg (ZE a c y));nlinarith[hlam0]
   linarith
  have f:=Finset.sum_le_sum fun a (_ : a∈Finset.univ)=>u a
  rw[Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at f;exact f
 have h0:∑ a:Fin (n+1),(ZE a c y)^2 ≤
  ((n+1:ℕ):Z)*(4*ZZ)^2*(1/(ρ - r)^2):=by
  calc ∑ a:Fin (n+1),(ZE a c y)^2
   _ ≤ ∑ _a:Fin (n+1),(4*ZZ/(ρ - r))^2:=Finset.sum_le_sum fun a _ => by rw[← sq_abs (ZE a c y)];exact pow_le_pow_left₀ (abs_nonneg _) (Yd g4 y a) 2
   _ = ((n+1:ℕ):Z)*(4*ZZ)^2*(1/(ρ - r)^2):=by rw[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,div_pow];ring
 have g2:(4*((n+1:ℕ):Z)^2*Lam0^2/lam0+lam0)*wy^2 *
  (∑ a:Fin (n+1),(ZE a c y)^2)<=c1*(1/(ρ - r)^2)*wy^2:=by
  have h7:0<=(4*((n+1:ℕ):Z)^2*Lam0^2/lam0+lam0)*wy^2:=by positivity
  have g3:=mul_le_mul_of_nonneg_left h0 h7;refine g3.trans_eq ?_;dsimp[c1];ring
 rw[m,s]
 have g7:(1/lam0)*(∑ a:Fin (n+1),(F a)^2)+(1/lam0)*(∑ a:Fin (n+1),(F a)^2)=c2*∑ a:Fin (n+1),(F a)^2:=by dsimp[c2];ring
 linarith
lemma XY {n:ℕ} {R r ρ lam0 Lam0:Z} (hr:0 < r) (h0:r < ρ) (v7:ρ < R)
 (hlam0:0 < lam0) (hLam0:0 < Lam0)
 {A:ES (Fin (n+1))->Fin (n+1)->Fin (n+1)->Z}
 (hA_symm:∀ y∈Zl R,∀ a b,A y a b=A y b a)
 (u9:∀ a b,CO (fun y=>A y a b) (Zl R))
 (hA_ellip:∀ y∈Zl R,∀ ξ:Fin (n+1)->Z,lam0*(∑ a,(ξ a)^2)<=∑ a,∑ b,A y a b*ξ a*ξ b/\∑ a,∑ b,A y a b*ξ a*ξ b<=Lam0*(∑ a,(ξ a)^2))
 {w:ES (Fin (n+1))->Z}
 (k3:CO w (Zo ρ))
 (v0:∀ y∈Zo ρ,y (Fin.last n)=0->w y=0)
 (k7:CD 1 w (Zn ρ))
 {F:Fin (n+1)->ES (Fin (n+1))->Z}
 (v1:∀ a,CO (F a) (Zn ρ))
 (hf:∀ a,IntegrableOn (fun y=>(F a y)^2) (Zn ρ) volume)
 (hg:∀(u:ES (Fin (n+1))->Z) (c:Z),0 < c->CD 1 u (Zn ρ)->(∀ y∈Zn ρ,((∃ j:Fin n,ρ - c <= |y j.castSucc|)\/y (Fin.last n)<=c\/ρ - c<=y (Fin.last n))->u y=0)->∫ y in Zn ρ,∑ a:Fin (n+1),∑ b:Fin (n+1),A y a b*ZE b w y*ZE a u y=∫ y in Zn ρ,∑ a:Fin (n+1),F a y*ZE a u y) :
 IntegrableOn (fun y=>∑ a:Fin (n+1),(ZE a w y)^2) (Zn r) volume/\∫ y in Zn r,∑ a:Fin (n+1),(ZE a w y)^2<=XV n lam0 Lam0*((1/(ρ - r)^2)*(∫ y in Zn ρ,(w y)^2)+∫ y in Zn ρ,∑ a:Fin (n+1),(F a y)^2):=by
 let p:ES (Fin (n+1))->Z:=Z8 r ρ;have h9:ContDiff Z ∞ p:=Yc r ρ
 have h3:Zn (n:=n) ρ⊆Zl R:=fun y ⟨ht,hs0,hsr⟩ i=>by
  refine Fin.lastCases ?_ (fun j=>(ht j).trans v7) i
  rw[abs_of_pos hs0];exact hsr.trans v7
 have h7:Zn (n:=n) ρ⊆Zo ρ:=fun y ⟨ht,hs0,hsr⟩=>⟨fun j=>(ht j).le,hs0.le,hsr.le⟩
 have h4:∀ a:Fin (n+1),CO (ZE a w) (Zn ρ):=fun a=>(C1 (Zj a)).continuous.comp_continuousOn (k7.fderiv_of_isOpen (Zt ρ) (le_of_eq (zero_add 1))).continuousOn
 have v8:∀ a:Fin (n+1),Continuous (ZE a p):=fun a=>(contDiffOn_univ.1 (ZM isOpen_univ h9.contDiffOn a)).continuous
 have g3:IntegrableOn (fun y=>(w y)^2) (Zn ρ) volume:=((k3.pow 2).integrableOn_compact (ZC ρ)).mono_set h7
 have k4:IntegrableOn (fun y=>∑ a:Fin (n+1),(F a y)^2) (Zn ρ) volume:=integrable_finsetSum Finset.univ (fun a _ => hf a)
 let d:Z:=XV n lam0 Lam0*((1/(ρ - r)^2)*(∫ y in Zn ρ,(w y)^2)+∫ y in Zn ρ,∑ a:Fin (n+1),(F a y)^2)
 have g1:0<=d:=by
  dsimp[d];have h1:0<=∫ y in Zn ρ,(w y)^2:=setIntegral_nonneg (Zw ρ) fun _ _ => sq_nonneg _
  have h2:0<=∫ y in Zn ρ,∑ a:Fin (n+1),(F a y)^2:=setIntegral_nonneg (Zw ρ) fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC:=XW n (lam0:=lam0) (Lam0:=Lam0);positivity
 have k5:∀ δ:Z,0 < δ->IntegrableOn (fun y=>Yp δ (w y)*∑ a:Fin (n+1),(ZE a w y)^2) (Zn r) volume ∧
  ∫ y in Zn r,Yp δ (w y)*∑ a:Fin (n+1),(ZE a w y)^2<=d:=by
  intro δ g7;let u:ES (Fin (n+1))->Z:=fun y=>p y^2*Yo δ (w y)
  have q1:CD 1 u (Zn ρ):=((h9.pow 2).contDiffOn.of_le (by simp)).mul ((Yv g7).comp_contDiffOn k7)
  have u1:=(ZC (n:=n) ρ).uniformContinuousOn_of_continuous k3;rw[Metric.uniformContinuousOn_iff] at u1;rcases u1 δ g7 with⟨h6,q0,g2⟩;let c:Z:=min (h6/2) ((ρ - r)/8)
  have s:0 < c:=lt_min (half_pos q0) (by linarith)
  have h5:2*c < ρ:=by linarith[min_le_right (h6/2) ((ρ - r)/8)]
  have v:∀ y∈Zn ρ,((∃ j:Fin n,ρ - c <= |y j.castSucc|)\/y (Fin.last n)<=c\/ρ - c<=y (Fin.last n)) →
   (p y=0 \/ |w y| <= δ):=by
   intro y e f
   rcases f with⟨j,hj⟩ | hs1 | hs2
   · left;exact Yb h0 ⟨j.castSucc,by linarith[min_le_right (h6/2) ((ρ - r)/8)]⟩
   · right;let q:ES (Fin (n+1)):=y - (y (Fin.last n))•Zj (Fin.last n)
     have k8:q∈Zo ρ:=⟨fun j=>by
      have:q j.castSucc=y j.castSucc:=by simp[q,Zj,PiLp.sub_apply,PiLp.smul_apply,Fin.castSucc_ne_last]
      rw[this];exact(e.1 j).le,
      by simp[q,Zj,PiLp.sub_apply,PiLp.smul_apply],
      by simp[q,Zj,PiLp.sub_apply,PiLp.smul_apply];linarith⟩
     have u4:q (Fin.last n)=0:=by simp[q,Zj,PiLp.sub_apply,PiLp.smul_apply]
     have v9:dist y q < h6:=by
      rw[dist_eq_norm,show y - q=(y (Fin.last n))•Zj (Fin.last n) by simp[q],norm_smul,norm_of_nonneg e.2.1.le,show ‖Zj (m:=n+1) (Fin.last n)‖=1 by simp[Zj],mul_one]
      linarith[min_le_left (h6/2) ((ρ - r)/8)]
     have u2:=g2 y (h7 e) q k8 v9;rw[Real.dist_eq,v0 q k8 u4,sub_zero] at u2;exact u2.le
   · left;refine Yb h0 ⟨Fin.last n,?_⟩
     rw[abs_of_pos e.2.1];linarith[min_le_right (h6/2) ((ρ - r)/8)]
  have q6:∀ y∈Zn ρ,((∃ j:Fin n,ρ - c <= |y j.castSucc|)\/y (Fin.last n)<=c\/ρ - c<=y (Fin.last n)) →
   u y=0:=fun y e f=>by
   rcases v y e f with hη0 | hwδ
   · simp[u,hη0]
   · simp[u,Yq hwδ]
  have q7:=hg u c s q1 q6
  have q2:∀ a:Fin (n+1),∀ y∈Zn ρ,
   ZE a u y=p y^2*Yp δ (w y)*ZE a w y+2*p y*Yo δ (w y)*ZE a p y:=by
   intro a y e
   have g8:DA p y:=(h9.differentiable (by simp)) y
   have hi:DA w y:=(k7.differentiableOn (by simp)).differentiableAt ((Zt ρ).mem_nhds e)
   have g4:HF (fun z=>Yo δ (w z)) (Yp δ (w y)•fderiv Z w y) y:=(Yt g7 (w y)).comp_hasFDerivAt y hi.hasFDerivAt
   have u5:ZE a (fun z=>Yo δ (w z)) y=Yp δ (w y)*ZE a w y:=by
    change fderiv Z (fun z=>Yo δ (w z)) y (Zj a)=_
    rw[g4.fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul];rfl
   have v2:DA (fun z=>p z^2) y:=g8.pow 2
   have hl:(fun z=>p z^2)=fun z=>p z*p z:=funext fun z=>sq (p z)
   change ZE a (fun z=>p z^2*Yo δ (w z)) y=_
   rw[ZK v2 g4.differentiableAt a,u5,hl,ZK g8 g8 a];ring
  let c1:Z:=((n+1:ℕ):Z)*(4*((n+1:ℕ):Z)^2*Lam0^2/lam0+lam0)*(4*ZZ)^2;let c2:Z:=2/lam0
  have q8:∀ y∈Zn ρ,
   (lam0/2)*(p y^2*Yp δ (w y)*∑ a:Fin (n+1),(ZE a w y)^2)<=((∑ a:Fin (n+1),∑ b:Fin (n+1),A y a b*ZE b w y*ZE a u y) - (∑ a:Fin (n+1),F a y*ZE a u y))+(c1*(1/(ρ - r)^2)*(w y)^2+c2*∑ a:Fin (n+1),(F a y)^2):=fun y e=>by
   have h:=XX h0 hlam0 hLam0 g7 (hA_symm y (h3 e)) (hA_ellip y (h3 e)) y (w y) (fun a=>ZE a w y) (fun a=>F a y)
   simpa only [q2 _ y e] using h
  have k0:∀ a:Fin (n+1),CO (ZE a u) (Zn ρ):=fun a=>(C1 (Zj a)).continuous.comp_continuousOn (q1.fderiv_of_isOpen (Zt ρ) (le_of_eq (zero_add 1))).continuousOn
  have k1:∀ a:Fin (n+1),∀ y∈Zn ρ,((∃ j:Fin n,ρ - c <= |y j.castSucc|)\/y (Fin.last n)<=c\/ρ - c<=y (Fin.last n)) →
   ZE a u y=0:=fun a y e f=>by
   rw[q2 a y e]
   rcases v y e f with hη0 | hwδ
   · simp[hη0]
   · rw[Yq hwδ,XR hwδ];ring
  have q3:IntegrableOn (fun y=>∑ a:Fin (n+1),∑ b:Fin (n+1),A y a b*ZE b w y*ZE a u y) (Zn ρ) volume:=XL s h5 (continuousOn_finsetSum Finset.univ fun a _ => continuousOn_finsetSum Finset.univ fun b _ => (((u9 a b).mono h3).mul (h4 b)).mul (k0 a)) (fun y e f=>Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by rw[k1 a y e f,mul_zero])
  have q4:IntegrableOn (fun y=>∑ a:Fin (n+1),F a y*ZE a u y) (Zn ρ) volume:=XL s h5 (continuousOn_finsetSum Finset.univ fun a _ => (v1 a).mul (k0 a)) (fun y e f=>Finset.sum_eq_zero fun a _ => by rw[k1 a y e f,mul_zero])
  have h8:IntegrableOn (fun y=>p y^2*Yp δ (w y)*∑ a:Fin (n+1),(ZE a w y)^2) (Zn ρ) volume :=
   XL s h5 ((((h9.continuous.pow 2).continuousOn).mul ((Yu g7).comp_continuousOn (k3.mono h7))).mul (continuousOn_finsetSum Finset.univ fun a _ => (h4 a).pow 2))
    (fun y e f=>by
     rcases v y e f with hη0 | hwδ
     · simp[hη0]
     · rw[XR hwδ];ring)
  have k9:IntegrableOn (fun y=>c1*(1/(ρ - r)^2)*(w y)^2+c2*∑ a:Fin (n+1),(F a y)^2) (Zn ρ) volume:=(g3.const_mul _).add (k4.const_mul _)
  have g5:IntegrableOn (fun y=>(∑ a:Fin (n+1),∑ b:Fin (n+1),A y a b*ZE b w y*ZE a u y) - ∑ a:Fin (n+1),F a y*ZE a u y) (Zn ρ) volume:=q3.sub q4
  have k2:=setIntegral_mono_on (h8.const_mul (lam0/2)) (g5.add k9) (Zw ρ) q8;change ∫ y in Zn ρ,(lam0/2)*(p y^2*Yp δ (w y)*∑ a:Fin (n+1),(ZE a w y)^2)<=∫ y in Zn ρ,(((∑ a:Fin (n+1),∑ b:Fin (n+1),A y a b*ZE b w y*ZE a u y) - ∑ a:Fin (n+1),F a y*ZE a u y)+(c1*(1/(ρ - r)^2)*(w y)^2+c2*∑ a:Fin (n+1),(F a y)^2)) at k2;rw[integral_const_mul,integral_add g5 k9,integral_sub q3 q4,q7,sub_self,zero_add,integral_add (g3.const_mul _) (k4.const_mul _),integral_const_mul,integral_const_mul] at k2;have l:Zn (n:=n) r⊆Zn ρ:=fun y ⟨ht,hs0,hsr⟩=>⟨fun j=>(ht j).trans h0,hs0,hsr.trans h0⟩
  have v3:IntegrableOn (fun y=>Yp δ (w y)*∑ a:Fin (n+1),(ZE a w y)^2) (Zn r) volume :=
   (h8.mono_set l).congr_fun (fun y e=>by
    have q9:p y=1:=Ya h0 fun i=>by
     refine Fin.lastCases ?_ (fun j=>(e.1 j).le) i
     rw[abs_of_pos e.2.1];exact e.2.2.le
    dsimp only;rw[q9,one_pow,one_mul]) (Zw r)
  refine⟨v3,?_⟩
  have v4:∫ y in Zn r,Yp δ (w y)*∑ a:Fin (n+1),(ZE a w y)^2 ≤
   ∫ y in Zn ρ,p y^2*Yp δ (w y)*∑ a:Fin (n+1),(ZE a w y)^2:=by
   have v5:∫ y in Zn r,Yp δ (w y)*∑ a:Fin (n+1),(ZE a w y)^2 =
    ∫ y in Zn r,p y^2*Yp δ (w y)*∑ a:Fin (n+1),(ZE a w y)^2 :=
    setIntegral_congr_fun (Zw r) fun y e=>by
     have q9:p y=1:=Ya h0 fun i=>by
      refine Fin.lastCases ?_ (fun j=>(e.1 j).le) i
      rw[abs_of_pos e.2.1];exact e.2.2.le
     rw[q9,one_pow,one_mul]
   rw[v5];exact setIntegral_mono_set h8 (Eventually.of_forall fun y=>mul_nonneg (mul_nonneg (sq_nonneg _) (Yr g7 (w y)).1) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) l.eventuallyLE
  have u6:∫ y in Zn ρ,p y^2*Yp δ (w y)*∑ a:Fin (n+1),(ZE a w y)^2<=d:=by
   have h1:∫ y in Zn ρ,p y^2*Yp δ (w y)*∑ a:Fin (n+1),(ZE a w y)^2 ≤
    (2/lam0)*(c1*(1/(ρ - r)^2)*(∫ y in Zn ρ,(w y)^2)+c2*∫ y in Zn ρ,∑ a:Fin (n+1),(F a y)^2):=by
    have ho:=mul_le_mul_of_nonneg_left k2 (by positivity:0<=2/lam0)
    have hk:(2/lam0)*((lam0/2)*∫ y in Zn ρ,p y^2*Yp δ (w y)*∑ a:Fin (n+1),(ZE a w y)^2) =
     ∫ y in Zn ρ,p y^2*Yp δ (w y)*∑ a:Fin (n+1),(ZE a w y)^2:=by
     field_simp[hlam0.ne']
    linarith
   have g6:(2/lam0)*c1<=XV n lam0 Lam0/\(2/lam0)*c2<=XV n lam0 Lam0:=by
    dsimp[XV,c1,c2]
    exact⟨(mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans (le_max_right _ _),(mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans (le_max_right _ _)⟩
   have v6:0<=(1/(ρ - r)^2)*∫ y in Zn ρ,(w y)^2:=mul_nonneg (by positivity) (setIntegral_nonneg (Zw ρ) fun _ _ => sq_nonneg _)
   have hc:0<=∫ y in Zn ρ,∑ a:Fin (n+1),(F a y)^2:=setIntegral_nonneg (Zw ρ) fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
   have h2:(2/lam0)*(c1*(1/(ρ - r)^2)*(∫ y in Zn ρ,(w y)^2) +
    c2*∫ y in Zn ρ,∑ a:Fin (n+1),(F a y)^2)<=d:=by
    dsimp[d]
    have ha:((2/lam0)*c1)*((1/(ρ - r)^2)*∫ y in Zn ρ,(w y)^2) ≤
     XV n lam0 Lam0*((1/(ρ - r)^2)*∫ y in Zn ρ,(w y)^2) :=
     mul_le_mul_of_nonneg_right g6.1 v6
    have hb:((2/lam0)*c2)*(∫ y in Zn ρ,∑ a:Fin (n+1),(F a y)^2) ≤
     XV n lam0 Lam0*(∫ y in Zn ρ,∑ a:Fin (n+1),(F a y)^2) :=
     mul_le_mul_of_nonneg_right g6.2 hc
    linarith
   exact h1.trans h2
  exact v4.trans u6
 let g0:ℕ->Z:=fun k=>1/(k+1:Z)
 have x:∀ k,0 < g0 k:=fun k=>by dsimp[g0];positivity
 have q5:Tendsto g0 atTop (nhdsWithin 0 (Ioi 0)):=by rw[tendsto_nhdsWithin_iff];exact⟨tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),Eventually.of_forall x⟩
 let g:ℕ->ES (Fin (n+1))->ENNReal:=fun k y=>ENNReal.ofReal (Yp (g0 k) (w y)*∑ a:Fin (n+1),(ZE a w y)^2)
 have u7:∀ k,AEMeasurable (g k) (volume.restrict (Zn r)):=fun k=>((k5 (g0 k) (x k)).1.aestronglyMeasurable.aemeasurable).ennreal_ofReal
 have l:Zn (n:=n) r⊆Zn ρ:=fun y ⟨ht,hs0,hsr⟩=>⟨fun j=>(ht j).trans h0,hs0,hsr.trans h0⟩
 have u8:∀ᵐ y ∂(volume.restrict (Zn r)),
  ENNReal.ofReal (∑ a:Fin (n+1),(ZE a w y)^2)=liminf (fun k=>g k y) atTop:=by
  filter_upwards[XN (k7.mono l)] with y hn
  by_cases hh:w y=0
  · have u3:∑ a:Fin (n+1),(ZE a w y)^2=0 :=
     Finset.sum_eq_zero fun a _ => by rw[hn hh a];ring
    have hm:∀ k,g k y=0:=fun k=>by simp[g,u3]
    simp[u3,hm]
  · have hd:Tendsto (fun k=>g k y) atTop (nhds (ENNReal.ofReal (∑ a:Fin (n+1),(ZE a w y)^2))):=by
     have h1:Tendsto (fun k=>Yp (g0 k) (w y)*∑ a:Fin (n+1),(ZE a w y)^2)
      atTop (nhds (1*∑ a:Fin (n+1),(ZE a w y)^2)) :=
      ((Yw hh).comp q5).mul_const _
     rw[one_mul] at h1;exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
    exact hd.liminf_eq.symm
 have u0:∫⁻ y in Zn r,ENNReal.ofReal (∑ a:Fin (n+1),(ZE a w y)^2) ≤
  ENNReal.ofReal d:=by
  rw[lintegral_congr_ae u8];refine(lintegral_liminf_le' u7).trans ?_
  refine liminf_le_of_frequently_le' (Frequently.of_forall fun k=>?_)
  have hb:=k5 (g0 k) (x k);rw[← ofReal_integral_eq_lintegral_ofReal hb.1 (Eventually.of_forall fun y=>mul_nonneg (Yr (x k) (w y)).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal hb.2
 have g9:CO (fun y=>∑ a:Fin (n+1),(ZE a w y)^2) (Zn r):=(continuousOn_finset_sum Finset.univ fun a _ => (h4 a).pow 2).mono l
 have k6:IntegrableOn (fun y=>∑ a:Fin (n+1),(ZE a w y)^2) (Zn r) volume:=by
  refine⟨g9.aestronglyMeasurable (Zw r),?_⟩
  rw[HasFiniteIntegral];have he:∀ y,‖∑ a:Fin (n+1),(ZE a w y)^2‖ₑ=ENNReal.ofReal (∑ a:Fin (n+1),(ZE a w y)^2):=fun y=>Real.enorm_eq_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp_rw [he]
  exact u0.trans_lt ENNReal.ofReal_lt_top
 refine⟨k6,?_⟩
 have h1:ENNReal.ofReal (∫ y in Zn r,∑ a:Fin (n+1),(ZE a w y)^2)<=ENNReal.ofReal d:=by rwa[ofReal_integral_eq_lintegral_ofReal k6 (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
 exact(ENNReal.ofReal_le_ofReal_iff g1).1 h1
lemma XZ {n:ℕ} {r₁ r₂ h:Z} (u6:0 < r₁) (h6:r₁ < r₂) (q3 : |h| < r₂ - r₁) (i:Fin n) {u:ES (Fin (n+1))->Z} (h0:CD 1 u (Zn r₂)) (g2:IntegrableOn (fun y=>(ZE i.castSucc u y)^2) (Zn r₂) volume) :
 IntegrableOn (fun y=>(YE i.castSucc h u y)^2) (Zn r₁) volume/\∫ y in Zn r₁,(YE i.castSucc h u y)^2<=∫ y in Zn r₂,(ZE i.castSucc u y)^2:=by
 by_cases g3:h=0
 · subst g3;simp only[YE,div_zero,zero_pow two_ne_zero]
   exact⟨integrableOn_zero,by
    rw[integral_zero];exact setIntegral_nonneg (Zw r₂) fun _ _ => sq_nonneg _⟩
 · have d:∀ y∈Zn (n:=n) r₁,∀ t∈uIcc (0:Z) h,
    y+t•Zj i.castSucc∈Zn r₂:=by
    intro y ⟨k,u3,u4⟩ t g8
    have g9 : |t| <= |h| := by
     rw[mem_uIcc] at g8
     rcases g8 with⟨q,x⟩ | ⟨q,x⟩
     · rw[abs_of_nonneg q,abs_of_nonneg (q.trans x)];exact x
     · rw[abs_of_nonpos x,abs_of_nonpos (q.trans x)];linarith
    refine⟨fun j=>?_,?_,?_⟩
    · rw[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      by_cases q4:j=i
      · subst q4;simp only[Zj,PiLp.single_apply,if_true,mul_one]
        calc |y j.castSucc+t| <= |y j.castSucc| + |t| := abs_add_le _ _
         _ < r₁+(r₂ - r₁):=add_lt_add (k j) (g9.trans_lt q3)
         _ = r₂:=by ring
      · have q9:j.castSucc≠i.castSucc:=fun hEq=>q4 (Fin.castSucc_inj.1 hEq)
        simp only[Zj,PiLp.single_apply,if_neg q9,mul_zero,add_zero];exact(k j).trans h6
    · simp only[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Zj,PiLp.single_apply,if_neg (Ne.symm (Fin.castSucc_ne_last i)),mul_zero,add_zero];exact u3
    · simp only[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Zj,PiLp.single_apply,if_neg (Ne.symm (Fin.castSucc_ne_last i)),mul_zero,add_zero];exact u4.trans h6
   have h5:CO (ZE i.castSucc u) (Zn r₂):=(C1 (Zj i.castSucc)).continuous.comp_continuousOn (h0.fderiv_of_isOpen (Zt r₂) (le_of_eq (zero_add 1))).continuousOn;let c:Set Z:=Ioo (min 0 h) (max 0 h)
   have k0:max 0 h - min 0 h = |h| := by
    rcases le_or_gt 0 h with hge | hlt
    · rw[max_eq_right hge,min_eq_left hge,sub_zero,abs_of_nonneg hge]
    · rw[max_eq_left hlt.le,min_eq_right hlt.le,zero_sub,abs_of_neg hlt]
   have g4:volume.real c = |h| := by dsimp[c];rw[volume_real_Ioo_of_le (min_le_max),k0]
   have g5:∀ y∈Zn (n:=n) r₁,
    ENNReal.ofReal ((YE i.castSucc h u y)^2)<=ENNReal.ofReal |h|⁻¹*∫⁻ t in c,ENNReal.ofReal ((ZE i.castSucc u (y+t•Zj i.castSucc))^2):=by
    intro y m;let g:Z->Z:=fun t=>u (y+t•Zj i.castSucc)
    have l:∀ t∈uIcc (0:Z) h,HasDerivAt g (ZE i.castSucc u (y+t•Zj i.castSucc)) t:=by
     intro t k
     have u0:DA u (y+t•Zj i.castSucc):=(h0.differentiableOn (by simp)).differentiableAt ((Zt r₂).mem_nhds (d y m t k))
     have q0:HasDerivAt (fun s:Z=>y+s•Zj i.castSucc) (Zj i.castSucc) t:=by simpa using ((hasDerivAt_id t).smul_const (Zj i.castSucc)).const_add y
     exact u0.hasFDerivAt.comp_hasDerivAt t q0
    have e:CO (fun t=>ZE i.castSucc u (y+t•Zj i.castSucc)) (uIcc 0 h):=h5.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn (d y m)
    have q5:∫ t in (0:Z)..h,ZE i.castSucc u (y+t•Zj i.castSucc)=u (y+h•Zj i.castSucc) - u y:=by
     have q:=intervalIntegral.integral_deriv_eq_sub (f:=g) (a:=0) (b:=h) (fun t k=>(l t k).differentiableAt) (e.congr fun t k=>(l t k).deriv).intervalIntegrable
     have g6:∫ t in (0:Z)..h,deriv g t=∫ t in (0:Z)..h,ZE i.castSucc u (y+t•Zj i.castSucc):=intervalIntegral.integral_congr fun t k=>(l t k).deriv
     rw[← g6,q];simp[g]
    have k7 : |YE i.castSucc h u y| <= |h|⁻¹*∫ t in c,|ZE i.castSucc u (y+t•Zj i.castSucc)| := by
     dsimp[YE];rw[abs_div,← q5,div_eq_inv_mul];refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (abs_nonneg h))
     have q : |∫ t in (0:Z)..h,ZE i.castSucc u (y+t•Zj i.castSucc)| ≤
      |(∫ t in (0:Z)..h,|ZE i.castSucc u (y+t•Zj i.castSucc)|)| := by
      simpa[norm_eq_abs] using intervalIntegral.norm_integral_le_abs_of_norm_le (f:=fun t=>ZE i.castSucc u (y+t•Zj i.castSucc)) (g:=fun t => |ZE i.castSucc u (y+t•Zj i.castSucc)|) (Eventually.of_forall fun t=>by simp[norm_eq_abs]) e.abs.intervalIntegrable
     have x : |(∫ t in (0:Z)..h,|ZE i.castSucc u (y+t•Zj i.castSucc)|)| =
      ∫ t in c,|ZE i.castSucc u (y+t•Zj i.castSucc)| := by
      have k8:∫ t in Ioc (min 0 h) (max 0 h),|ZE i.castSucc u (y+t•Zj i.castSucc)| =
       ∫ t in c,|ZE i.castSucc u (y+t•Zj i.castSucc)| :=
       integral_Ioc_eq_integral_Ioo
      rw[← k8]
      rcases le_total (0:Z) h with hge | hle
      · rw[min_eq_left hge,max_eq_right hge,intervalIntegral.integral_of_le hge,abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ => abs_nonneg _)]
      · rw[min_eq_right hle,max_eq_left hle,intervalIntegral.integral_symm,abs_neg,intervalIntegral.integral_of_le hle,abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ => abs_nonneg _)]
     exact x ▸ q
    have k1:c⊆uIcc 0 h:=fun t k=>⟨k.1.le,k.2.le⟩
    have h7:IntegrableOn (fun t=>(ZE i.castSucc u (y+t•Zj i.castSucc))^2) c volume:=((e.pow 2).integrableOn_compact isCompact_uIcc).mono_set k1
    have u1:=YC (μ:=volume) (s:=c) measurableSet_Ioo (by rw[volume_Ioo];exact ENNReal.ofReal_ne_top) (((e.mono k1).aestronglyMeasurable measurableSet_Ioo)) h7
    have q6:∫ t in c,|ZE i.castSucc u (y+t•Zj i.castSucc)| ≤
     sqrt |h| * sqrt (∫ t in c,(ZE i.castSucc u (y+t•Zj i.castSucc))^2):=by
     have x:=u1.2;rw[g4] at x;exact x
    have k2:(YE i.castSucc h u y)^2 ≤
     |h|⁻¹*∫ t in c,(ZE i.castSucc u (y+t•Zj i.castSucc))^2:=by
     have q1 : |YE i.castSucc h u y| ≤
      |h|⁻¹*(sqrt |h| * sqrt (∫ t in c,(ZE i.castSucc u (y+t•Zj i.castSucc))^2)) :=
      k7.trans (mul_le_mul_of_nonneg_left q6 (inv_nonneg.2 (abs_nonneg h)))
     have q7:=pow_le_pow_left₀ (abs_nonneg _) q1 2;rw[sq_abs,mul_pow,mul_pow,sq_sqrt (abs_nonneg h),sq_sqrt (setIntegral_nonneg measurableSet_Ioo fun _ _ => sq_nonneg _)] at q7
     have u5 : |h|⁻¹^2*(|h| * ∫ t in c,(ZE i.castSucc u (y+t•Zj i.castSucc))^2) =
      |h|⁻¹*∫ t in c,(ZE i.castSucc u (y+t•Zj i.castSucc))^2:=by
      field_simp[abs_pos.2 g3]
     linarith
    rw[← ofReal_integral_eq_lintegral_ofReal h7 (Eventually.of_forall fun _ => sq_nonneg _),← ENNReal.ofReal_mul (inv_nonneg.2 (abs_nonneg h))]
    exact ENNReal.ofReal_le_ofReal k2
   have k4:∫⁻ y in Zn r₁,ENNReal.ofReal ((YE i.castSucc h u y)^2) ≤
    ENNReal.ofReal (∫ y in Zn r₂,(ZE i.castSucc u y)^2):=by
    have q:∫⁻ y in Zn r₁,ENNReal.ofReal ((YE i.castSucc h u y)^2) ≤
     ENNReal.ofReal |h|⁻¹*∫⁻ y in Zn r₁,∫⁻ t in c,ENNReal.ofReal ((ZE i.castSucc u (y+t•Zj i.castSucc))^2):=by
     rw[← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top];exact lintegral_mono_ae ((ae_restrict_iff' (Zw r₁)).2 (Eventually.of_forall g5))
    have h9:AEMeasurable (Function.uncurry fun(y:ES (Fin (n+1))) (t:Z)=>ENNReal.ofReal ((ZE i.castSucc u (y+t•Zj i.castSucc))^2))
     ((volume.restrict (Zn r₁)).prod (volume.restrict c)):=by
     have k9:CO (Function.uncurry fun(y:ES (Fin (n+1))) (t:Z)=>ENNReal.ofReal ((ZE i.castSucc u (y+t•Zj i.castSucc))^2))
      (Zn r₁ ×ˢ c) :=
      ENNReal.continuous_ofReal.comp_continuousOn ((h5.comp (continuous_fst.add (continuous_snd.smul continuous_const)).continuousOn fun p hp=>d p.1 hp.1 p.2 ⟨hp.2.1.le,hp.2.2.le⟩).pow 2)
     rw[Measure.prod_restrict];exact k9.aemeasurable ((Zw r₁).prod measurableSet_Ioo)
    have q2:=lintegral_lintegral_swap h9
    have g7:∀ t∈c,
     ∫⁻ y in Zn r₁,ENNReal.ofReal ((ZE i.castSucc u (y+t•Zj i.castSucc))^2)<=∫⁻ z in Zn r₂,ENNReal.ofReal ((ZE i.castSucc u z)^2):=by
     intro t k
     have k5:(fun y=>y+t•Zj i.castSucc) '' Zn r₁⊆Zn r₂:=by rintro _ ⟨y,m,rfl⟩;exact d y m t ⟨k.1.le,k.2.le⟩
     have u2:∫⁻ y in Zn r₁,ENNReal.ofReal ((ZE i.castSucc u (y+t•Zj i.castSucc))^2) =
      ∫⁻ z in (fun y=>y+t•Zj i.castSucc) '' Zn r₁,ENNReal.ofReal ((ZE i.castSucc u z)^2):=by
      have g0:(fun v=>v+t•Zj i.castSucc) '' Zn r₁ =
       (fun z=>z - t•Zj i.castSucc) ⁻¹' Zn r₁:=by
       ext z;simp only[mem_image,mem_preimage];constructor
       · rintro ⟨y,m,rfl⟩;simpa using m
       · intro hz;exact⟨z - t•Zj i.castSucc,hz,sub_add_cancel _ _⟩
      have k3:MS ((fun v=>v+t•Zj i.castSucc) '' Zn r₁):=by rw[g0];exact((Zt r₁).preimage (continuous_id.sub continuous_const)).measurableSet
      rw[← lintegral_indicator (Zw r₁),← lintegral_indicator k3]
      have g1:(fun y=>(Zn r₁).indicator (fun y=>ENNReal.ofReal ((ZE i.castSucc u (y+t•Zj i.castSucc))^2)) y) =
       fun y=>((fun v=>v+t•Zj i.castSucc) '' Zn r₁).indicator (fun z=>ENNReal.ofReal ((ZE i.castSucc u z)^2)) (y+t•Zj i.castSucc):=by
       ext y;by_cases m:y∈Zn r₁
       · rw[indicator_of_mem m,indicator_of_mem (show y+t•Zj i.castSucc∈(fun v=>v+t•Zj i.castSucc) '' Zn r₁ from ⟨y,m,rfl⟩)]
       · have q8:y+t•Zj i.castSucc ∉ (fun v=>v+t•Zj i.castSucc) '' Zn r₁:=by rintro ⟨w,hw,hEq⟩;exact m (add_right_cancel hEq ▸ hw)
         rw[indicator_of_notMem m,indicator_of_notMem q8]
      rw[g1];exact lintegral_add_right_eq_self _ _
     rw[u2];exact lintegral_mono_set k5
    have x:∫⁻ t in c,∫⁻ y in Zn r₁,ENNReal.ofReal ((ZE i.castSucc u (y+t•Zj i.castSucc))^2) ≤
     ENNReal.ofReal |h| * ∫⁻ z in Zn r₂,ENNReal.ofReal ((ZE i.castSucc u z)^2):=by
     have hle:∫⁻ t in c,∫⁻ y in Zn r₁,ENNReal.ofReal ((ZE i.castSucc u (y+t•Zj i.castSucc))^2) ≤
      ∫⁻ _t in c,∫⁻ z in Zn r₂,ENNReal.ofReal ((ZE i.castSucc u z)^2) :=
      lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall g7))
     rw[setLIntegral_const,volume_Ioo,k0,mul_comm] at hle;exact hle
    have h3:ENNReal.ofReal |h|⁻¹*(ENNReal.ofReal |h| * ∫⁻ z in Zn r₂,ENNReal.ofReal ((ZE i.castSucc u z)^2)) =
     ∫⁻ z in Zn r₂,ENNReal.ofReal ((ZE i.castSucc u z)^2):=by
     rw[← mul_assoc,← ENNReal.ofReal_mul (inv_nonneg.2 (abs_nonneg h)),inv_mul_cancel₀ (abs_pos.2 g3).ne',ENNReal.ofReal_one,one_mul]
    rw[q2] at q;have h4:=q.trans ((mul_le_mul' le_rfl x).trans_eq h3);rwa[← ofReal_integral_eq_lintegral_ofReal g2 (Eventually.of_forall fun _ => sq_nonneg _)] at h4
   have k6:CO (fun y=>(YE i.castSucc h u y)^2) (Zn r₁):=by
    have q:CO (fun y=>u (y+h•Zj i.castSucc)) (Zn r₁):=h0.continuousOn.comp (continuous_id.add continuous_const).continuousOn fun y m=>d y m h right_mem_uIcc
    have x:CO u (Zn r₁):=h0.continuousOn.mono fun y m=>by simpa using d y m 0 left_mem_uIcc
    exact((q.sub x).div_const h).pow 2
   have h8:IntegrableOn (fun y=>(YE i.castSucc h u y)^2) (Zn r₁) volume:=by
    refine⟨k6.aestronglyMeasurable (Zw r₁),?_⟩
    rw[HasFiniteIntegral]
    simp_rw [Real.enorm_eq_ofReal (sq_nonneg _)]
    exact k4.trans_lt ENNReal.ofReal_lt_top
   refine⟨h8,?_⟩
   have q:ENNReal.ofReal (∫ y in Zn r₁,(YE i.castSucc h u y)^2) ≤
    ENNReal.ofReal (∫ y in Zn r₂,(ZE i.castSucc u y)^2):=by
    rwa[ofReal_integral_eq_lintegral_ofReal h8 (Eventually.of_forall fun _ => sq_nonneg _)]
   exact(ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg (Zw r₂) fun _ _ => sq_nonneg _)).1 q
lemma X0 {n:ℕ} {R:Z} (hR:0 < R)
 {g:Fin (n+1)->ES (Fin (n+1))->Z}
 (u8:∀ a,CO (g a) (Zn R))
 (v4:∀(ζ:ES (Fin (n+1))->Z) (δ:Z),0 < δ->CD 1 ζ (Zn R)->(∀ y∈Zn R,((∃ j:Fin n,R - δ <= |y j.castSucc|)\/y (Fin.last n)<=δ\/R - δ<=y (Fin.last n))->ζ y=0)->∫ y in Zn R,∑ a:Fin (n+1),g a y*ZE a ζ y=0) :
 ∀(ws:List (Fin n × Z)) (b:Z),0 < b->b+(ws.map fun p => |p.2|).sum < R->∀(ζ:ES (Fin (n+1))->Z) (e:Z),0 < e->CD 1 ζ (Zn b)->(∀ y∈Zn b,((∃ j:Fin n,b - e <= |y j.castSucc|)\/y (Fin.last n)<=e\/b - e<=y (Fin.last n))->ζ y=0)->∫ y in Zn b,∑ a:Fin (n+1),YF (ws.map fun p=>(p.1.castSucc,p.2)) (g a) y*ZE a ζ y=0:=by
 intro ws
 induction ws with
 | nil =>
  intro b v6 g9 ζ e h6 q0 g0;let hc:Z:=min (e/2) (b/4)
  have v8:0 < hc:=lt_min (half_pos h6) (by linarith)
  let K:Set (ES (Fin (n+1))) :=
   {y | (∀ j:Fin n,|y j.castSucc| <= b - e)/\e<=y (Fin.last n)/\y (Fin.last n)<=b - e}
  have m:K⊆Zn b:=fun y ⟨ht,hs1,hs2⟩=>⟨fun j=>(ht j).trans_lt (by linarith),h6.trans_le hs1,hs2.trans_lt (by linarith)⟩
  have k0:IC K:=by
   have h1:IC {y:ES (Fin (n+1)) | ∀ j:Fin n,|y j.castSucc| <= b - e}:=by
    rw[show {y:ES (Fin (n+1)) | ∀ j:Fin n,|y j.castSucc| <= b - e}=⋂ j:Fin n,{y | |y j.castSucc| <= b - e} by ext y;simp]
    exact isClosed_iInter fun j=>isClosed_le (EuclideanSpace.proj j.castSucc).continuous.abs continuous_const
   exact h1.inter ((isClosed_le continuous_const (EuclideanSpace.proj (Fin.last n)).continuous).inter (isClosed_le (EuclideanSpace.proj (Fin.last n)).continuous continuous_const))
  let d:ES (Fin (n+1))->Z:=fun y=>if y∈Zn b then ζ y else 0
  have s:∀ y,y ∉ K->d y=0:=fun y hnot=>by
   dsimp[d];split_ifs with u
   · apply g0 y u;simp only[K,mem_setOf_eq,not_and_or,not_forall,not_le] at hnot
     rcases hnot with⟨j,hj⟩ | hs1 | hs2
     · exact Or.inl ⟨j,hj.le⟩
     · exact Or.inr (Or.inl hs1.le)
     · exact Or.inr (Or.inr hs2.le)
   · rfl
  have v:ContDiff Z 1 d:=by
   rw[contDiff_iff_contDiffAt];intro y
   by_cases u:y∈Zn b
   · have h5:d =ᶠ[nhds y] ζ:=by
      filter_upwards[(Zt b).mem_nhds u] with z hz;simp[d,hz]
     exact(q0.contDiffAt ((Zt b).mem_nhds u)).congr_of_eventuallyEq h5
   · have w:y ∉ K:=fun h=>u (m h)
     have h5:d =ᶠ[nhds y] fun _ => (0:Z):=by
      filter_upwards[k0.isOpen_compl.mem_nhds w] with z hz;exact s z hz
     exact contDiffAt_const.congr_of_eventuallyEq h5
  have g7:∀ a y,y∈Zn b->ZE a d y=ZE a ζ y:=fun a y u=>by
   have h5:d =ᶠ[nhds y] ζ:=by
    filter_upwards[(Zt b).mem_nhds u] with z hz;simp[d,hz]
   simp only[ZE,h5.fderiv_eq]
  have h3:∀ a y,y ∉ K->ZE a d y=0:=fun a y w=>by
   have h5:d =ᶠ[nhds y] fun _ => (0:Z):=by
    filter_upwards[k0.isOpen_compl.mem_nhds w] with z hz;exact s z hz
   rw[ZE,h5.fderiv_eq,fderiv_const_apply];rfl
  have k1:b < R:=by simpa using g9
  have q1:Zn (n:=n) b⊆Zn R:=fun y ⟨ht,hs0,hsr⟩=>⟨fun j=>(ht j).trans k1,hs0,hsr.trans k1⟩
  have h0:=v4 d (min (e/2) (R - b)) (lt_min (half_pos h6) (sub_pos.2 k1)) v.contDiffOn
   (fun y _ hside=>s y fun w=>by
    rcases hside with⟨j,hj⟩ | hs1 | hs2
    · linarith[w.1 j,min_le_right (e/2) (R - b)]
    · linarith[w.2.1,min_le_left (e/2) (R - b)]
    · linarith[w.2.2,min_le_right (e/2) (R - b)])
  have q7:∫ y in Zn R,∑ a:Fin (n+1),g a y*ZE a d y =
   ∫ y in Zn b,∑ a:Fin (n+1),g a y*ZE a d y:=by
   refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (Zw R).nullMeasurableSet q1 (Eventually.of_forall fun y ⟨_,hnot⟩=>Finset.sum_eq_zero fun a _ => by rw[h3 a y (fun hK=>hnot (m hK)),mul_zero])
  rw[q7] at h0;rw[← h0]
  exact setIntegral_congr_fun (Zw b) fun y u=>Finset.sum_congr rfl fun a _ => by simp only[List.map_nil,YF,g7 a y u]
 | cons q ws ih =>
  rcases q with⟨i,h⟩;intro b v6 g9 ζ e h6 q0 g0;simp only[List.map_cons,List.sum_cons] at g9 ⊢
  by_cases hd:h=0
  · subst hd
    refine setIntegral_eq_zero_of_forall_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => by simp[YF,YE]
  ·
   let c:Z:=b + |h| + (R - (b + |h| + (ws.map fun p => |p.2|).sum))/2
   have hk:0 < R - (b + |h| + (ws.map fun p => |p.2|).sum):=by linarith
   have g6:b + |h| < c:=by dsimp[c];linarith
   have k4:c+(ws.map fun p => |p.2|).sum < R:=by dsimp[c];linarith
   let K:Set (ES (Fin (n+1))) :=
    {y | (∀ j:Fin n,|y j.castSucc| <= b - e)/\e<=y (Fin.last n)/\y (Fin.last n)<=b - e}
   have m:K⊆Zn b:=fun y ⟨ht,hs1,hs2⟩=>⟨fun j=>(ht j).trans_lt (by linarith),h6.trans_le hs1,hs2.trans_lt (by linarith)⟩
   have k0:IC K:=by
    have h1:IC {y:ES (Fin (n+1)) | ∀ j:Fin n,|y j.castSucc| <= b - e}:=by
     rw[show {y:ES (Fin (n+1)) | ∀ j:Fin n,|y j.castSucc| <= b - e}=⋂ j:Fin n,{y | |y j.castSucc| <= b - e} by ext y;simp]
     exact isClosed_iInter fun j=>isClosed_le (EuclideanSpace.proj j.castSucc).continuous.abs continuous_const
    exact h1.inter ((isClosed_le continuous_const (EuclideanSpace.proj (Fin.last n)).continuous).inter (isClosed_le (EuclideanSpace.proj (Fin.last n)).continuous continuous_const))
   let d:ES (Fin (n+1))->Z:=fun y=>if y∈Zn b then ζ y else 0
   have s:∀ y,y ∉ K->d y=0:=fun y hnot=>by
    dsimp[d];split_ifs with u
    · apply g0 y u;simp only[K,mem_setOf_eq,not_and_or,not_forall,not_le] at hnot
      rcases hnot with⟨j,hj⟩ | hs1 | hs2
      · exact Or.inl ⟨j,hj.le⟩
      · exact Or.inr (Or.inl hs1.le)
      · exact Or.inr (Or.inr hs2.le)
    · rfl
   have v:ContDiff Z 1 d:=by
    rw[contDiff_iff_contDiffAt];intro y
    by_cases u:y∈Zn b
    · have h5:d =ᶠ[nhds y] ζ:=by
       filter_upwards[(Zt b).mem_nhds u] with z hz;simp[d,hz]
      exact(q0.contDiffAt ((Zt b).mem_nhds u)).congr_of_eventuallyEq h5
    · have w:y ∉ K:=fun h=>u (m h)
      have h5:d =ᶠ[nhds y] fun _ => (0:Z):=by
       filter_upwards[k0.isOpen_compl.mem_nhds w] with z hz;exact s z hz
      exact contDiffAt_const.congr_of_eventuallyEq h5
   have g7:∀ a y,y∈Zn b->ZE a d y=ZE a ζ y:=fun a y u=>by
    have h5:d =ᶠ[nhds y] ζ:=by
     filter_upwards[(Zt b).mem_nhds u] with z hz;simp[d,hz]
    simp only[ZE,h5.fderiv_eq]
   have h3:∀ a y,y ∉ K->ZE a d y=0:=fun a y w=>by
    have h5:d =ᶠ[nhds y] fun _ => (0:Z):=by
     filter_upwards[k0.isOpen_compl.mem_nhds w] with z hz;exact s z hz
    rw[ZE,h5.fderiv_eq,fderiv_const_apply];rfl
   let k5:ES (Fin (n+1))->Z:=YE i.castSucc (-h) d
   have q2:ContDiff Z 1 k5:=by
    have h1:ContDiff Z 1 (fun y=>d (y+(-h)•Zj i.castSucc)):=v.comp (contDiff_id.add contDiff_const)
    exact(h1.sub v).div_const (-h)
   let h2:Z:=min (e/2) (c - (b + |h|))
   have g1:0 < h2:=lt_min (half_pos h6) (sub_pos.2 g6)
   have h9:∀ y∈Zn c,((∃ j:Fin n,c - h2 <= |y j.castSucc|)\/y (Fin.last n)<=h2\/c - h2<=y (Fin.last n)) →
    k5 y=0:=by
    intro y _ hside
    have v1:y ∉ K:=fun w=>by
     rcases hside with⟨j,hj⟩ | hs1 | hs2
     · linarith[w.1 j,min_le_right (e/2) (c - (b + |h|)),abs_nonneg h]
     · linarith[w.2.1,min_le_left (e/2) (c - (b + |h|))]
     · linarith[w.2.2,min_le_right (e/2) (c - (b + |h|)),abs_nonneg h]
    have u1:y+(-h)•Zj i.castSucc ∉ K:=fun w=>by
     rcases hside with⟨j,hj⟩ | hs1 | hs2
     · have h7:=w.1 j;rw[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at h7
       by_cases q8:j=i
       · subst q8;simp only[Zj,PiLp.single_apply,if_true,mul_one] at h7
         have hl : |y j.castSucc| <= |y j.castSucc+-h| + |h| := by have:=abs_add_le (y j.castSucc+-h) h;simpa using this
         linarith[min_le_right (e/2) (c - (b + |h|))]
       · have q9:j.castSucc≠i.castSucc:=fun hEq=>q8 (Fin.castSucc_inj.1 hEq)
         simp only[Zj,PiLp.single_apply,if_neg q9,mul_zero,add_zero] at h7
         linarith[min_le_right (e/2) (c - (b + |h|)),abs_nonneg h]
     · have h7:=w.2.1;simp only[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Zj,PiLp.single_apply,if_neg (Ne.symm (Fin.castSucc_ne_last i)),mul_zero,add_zero] at h7
       linarith[min_le_left (e/2) (c - (b + |h|))]
     · have h7:=w.2.2;simp only[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Zj,PiLp.single_apply,if_neg (Ne.symm (Fin.castSucc_ne_last i)),mul_zero,add_zero] at h7
       linarith[min_le_right (e/2) (c - (b + |h|)),abs_nonneg h]
    simp only[k5,YE];rw[s y v1,s _ u1];simp
   have v9:=ih c (by linarith[abs_nonneg h]) k4 k5 h2 g1 q2.contDiffOn h9
   let ga:Fin (n+1)->ES (Fin (n+1))->Z:=fun a=>YF (ws.map fun p=>(p.1.castSucc,p.2)) (g a)
   have k2:∀ a,CO (ga a) (Zn c):=by
    intro a
    have u2:∀(l:List (Fin n × Z)) (ρ':Z),ρ'+(l.map fun p => |p.2|).sum < R →
     CO (YF (l.map fun p=>(p.1.castSucc,p.2)) (g a)) (Zn ρ'):=by
     intro l
     induction l with
     | nil=>intro ρ' hρ';exact(u8 a).mono fun y ⟨ht,hs0,hsr⟩=>⟨fun j=>(ht j).trans (by simpa using hρ'),hs0,hsr.trans (by simpa using hρ')⟩
     | cons p l ihl =>
      intro ρ' hρ';simp only[List.map_cons,List.sum_cons] at hρ' ⊢
      have h1:CO (YF (l.map fun q=>(q.1.castSucc,q.2)) (g a)) (Zn (ρ' + |p.2|)):=ihl (ρ' + |p.2|) (by linarith)
      have he:CO (fun y=>YF (l.map fun q=>(q.1.castSucc,q.2)) (g a) (y+p.2•Zj p.1.castSucc))
       (Zn ρ') :=
       h1.comp (continuous_id.add continuous_const).continuousOn fun y ⟨ht,hs0,hsr⟩ =>
        ⟨fun j=>by
         rw[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
         by_cases v7:j=p.1
         · subst v7;simp only[Zj,PiLp.single_apply,if_true,mul_one]
           exact(abs_add_le _ _).trans_lt (by linarith[ht p.1])
         · have q9:j.castSucc≠p.1.castSucc:=fun hEq=>v7 (Fin.castSucc_inj.1 hEq)
           simp only[Zj,PiLp.single_apply,if_neg q9,mul_zero,add_zero];linarith[ht j,abs_nonneg p.2],
         by simp only[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Zj,PiLp.single_apply,if_neg (Ne.symm (Fin.castSucc_ne_last p.1)),mul_zero,add_zero];exact hs0,
         by simp only[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Zj,PiLp.single_apply,if_neg (Ne.symm (Fin.castSucc_ne_last p.1)),mul_zero,add_zero];linarith[abs_nonneg p.2]⟩
      have hg:CO (YF (l.map fun q=>(q.1.castSucc,q.2)) (g a)) (Zn ρ'):=h1.mono fun y ⟨ht,hs0,hsr⟩=>⟨fun j=>by linarith[ht j,abs_nonneg p.2],hs0,by linarith[abs_nonneg p.2]⟩
      exact(he.sub hg).div_const p.2
    exact u2 ws c k4
   have k9:∀ a,CO (fun y=>ga a (y+h•Zj i.castSucc)) (Zn (b+(c - (b + |h|))/2)):=by
    intro a
    exact(k2 a).comp (continuous_id.add continuous_const).continuousOn fun y ⟨ht,hs0,hsr⟩ =>
     ⟨fun j=>by
      rw[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      by_cases q8:j=i
      · subst q8;simp only[Zj,PiLp.single_apply,if_true,mul_one]
        exact(abs_add_le _ _).trans_lt (by linarith[ht j])
      · have q9:j.castSucc≠i.castSucc:=fun hEq=>q8 (Fin.castSucc_inj.1 hEq)
        simp only[Zj,PiLp.single_apply,if_neg q9,mul_zero,add_zero];linarith[ht j,abs_nonneg h],
      by simp only[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Zj,PiLp.single_apply,if_neg (Ne.symm (Fin.castSucc_ne_last i)),mul_zero,add_zero];exact hs0,
      by simp only[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Zj,PiLp.single_apply,if_neg (Ne.symm (Fin.castSucc_ne_last i)),mul_zero,add_zero];linarith[abs_nonneg h]⟩
   have h8:∀ a,Continuous (ZE a d):=fun a=>(C1 (Zj a)).continuous.comp (v.continuous_fderiv (by simp))
   have g8:∀ a,Continuous (ZE a k5):=fun a=>(C1 (Zj a)).continuous.comp (q2.continuous_fderiv (by simp))
   have v0:∀ a:Fin (n+1),
    ∫ y in Zn c,YE i.castSucc h (ga a) y*ZE a d y=-∫ y in Zn c,ga a y*ZE a k5 y:=by
    intro a
    have u3:∀ y,ZE a k5 y=YE i.castSucc (-h) (ZE a d) y:=fun y=>YK (j:=a) (v.differentiable (by simp) _) (v.differentiable (by simp) _)
    have k8:Zn (n:=n) c=Zk (fun k=>if k=Fin.last n then 0 else -c) (fun _ => c):=Zq c
    have u0:∀ y,(y ∉ Zk (fun k=>if k=Fin.last n then 0 else -c) (fun _ => c)\/y i.castSucc<=(if i.castSucc=Fin.last n then 0 else -c) + |h| ∨
     c - |h| <= y i.castSucc)->ZE a d y=0:=fun y hcond=>by
     apply h3 a y;intro w;have g2:y∈Zn b:=m w
     have u6:y∈Zn c:=⟨fun j=>(g2.1 j).trans (by linarith[abs_nonneg h]),g2.2.1,g2.2.2.trans (by linarith[abs_nonneg h])⟩
     rcases hcond with hnot | hlo | hhi
     · exact hnot (k8 ▸ u6)
     · simp only[if_neg (Fin.castSucc_ne_last i)] at hlo;have:=abs_le.1 (w.1 i);linarith
     · have:=abs_le.1 (w.1 i);linarith
    have h4:IK K:=(ZC b).of_isClosed_subset k0 fun y u=>⟨fun j=>(u.1 j).trans (by linarith),h6.le.trans u.2.1,u.2.2.trans (by linarith)⟩
    have x:K⊆Zn c:=fun y u=>⟨fun j=>((m u).1 j).trans (by linarith[abs_nonneg h]),(m u).2.1,(m u).2.2.trans (by linarith[abs_nonneg h])⟩
    have k3:K⊆Zn (b+(c - (b + |h|))/2):=fun y u=>⟨fun j=>((m u).1 j).trans (by linarith[abs_nonneg h]),(m u).2.1,(m u).2.2.trans (by linarith[abs_nonneg h])⟩
    have g4:∀ f:ES (Fin (n+1))->Z,CO f K →
     (∀ y,y ∉ K->f y=0)->IntegrableOn f (Zn c) volume:=fun f hf h0f=>by
     rw[IntegrableOn]
     have q3:Measure.restrict volume (Zn (n:=n) c) =
      Measure.restrict volume K+Measure.restrict volume (Zn c \ K):=by
      rw[← Measure.restrict_union disjoint_sdiff_self_right ((Zw c).diff h4.measurableSet),union_diff_cancel x]
     rw[q3];refine Integrable.add_measure (hf.integrableOn_compact h4) ((integrable_zero _ _ _).congr ?_)
     filter_upwards[ae_restrict_mem ((Zw c).diff h4.measurableSet)] with y ⟨_,hn⟩
     exact(h0f y hn).symm
    have v2:IntegrableOn (fun y=>ga a (y+h•Zj i.castSucc)*ZE a d y) (Zn c) volume:=g4 _ (((k9 a).mono k3).mul (h8 a).continuousOn) fun y hn=>by rw[h3 a y hn,mul_zero]
    have v3:IntegrableOn (fun y=>ga a y*ZE a d y) (Zn c) volume:=g4 _ (((k2 a).mono x).mul (h8 a).continuousOn) fun y hn=>by rw[h3 a y hn,mul_zero]
    have h1:=YR (f:=ga a) (g:=ZE a d) i.castSucc u0 (k8 ▸ v2) (k8 ▸ v3);rw[← k8] at h1;rw[h1];congr 1
    exact setIntegral_congr_fun (Zw c) fun y _ => by rw[u3 y]
   have q4:∀ a:Fin (n+1),IntegrableOn (fun y=>ga a y*ZE a k5 y) (Zn c) volume:=fun a =>
    XL (half_pos g1) (by linarith[min_le_right (e/2) (c - (b + |h|)),abs_nonneg h])
     ((k2 a).mul (g8 a).continuousOn) fun y u hside=>by
      have u4:∃ U:Set (ES (Fin (n+1))),IsOpen U/\y∈U/\∀ z∈U,k5 z=0:=by
       rcases hside with⟨j,hj⟩ | hs1 | hs2
       · refine⟨{z | c - h2 < |z j.castSucc|}∩Zn c,(isOpen_lt continuous_const (EuclideanSpace.proj j.castSucc).continuous.abs).inter (Zt c),⟨show c - h2 < |y j.castSucc| by linarith,u⟩,fun z ⟨hz1,hz2⟩=>h9 z hz2 (Or.inl ⟨j,hz1.le⟩)⟩
       · refine⟨{z | z (Fin.last n) < h2}∩Zn c,(isOpen_lt (EuclideanSpace.proj (Fin.last n)).continuous continuous_const).inter (Zt c),⟨show y (Fin.last n) < h2 by linarith,u⟩,fun z ⟨hz1,hz2⟩=>h9 z hz2 (Or.inr (Or.inl hz1.le))⟩
       · refine⟨{z | c - h2 < z (Fin.last n)}∩Zn c,(isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last n)).continuous).inter (Zt c),⟨show c - h2 < y (Fin.last n) by linarith,u⟩,fun z ⟨hz1,hz2⟩=>h9 z hz2 (Or.inr (Or.inr hz1.le))⟩
      rcases u4 with⟨U,u9,hh,hi⟩
      have h5:k5 =ᶠ[nhds y] fun _ => (0:Z):=by
       filter_upwards[u9.mem_nhds hh] with z hz;exact hi z hz
      have ha:ZE a k5 y=0:=by rw[ZE,h5.fderiv_eq,fderiv_const_apply];rfl
      rw[ha,mul_zero]
   have q5:∀ a:Fin (n+1),IntegrableOn (fun y=>YE i.castSucc h (ga a) y*ZE a d y) (Zn c) volume:=fun a=>by
    have h4:IK K:=(ZC b).of_isClosed_subset k0 fun y u=>⟨fun j=>(u.1 j).trans (by linarith),h6.le.trans u.2.1,u.2.2.trans (by linarith)⟩
    have x:K⊆Zn c:=fun y u=>⟨fun j=>((m u).1 j).trans (by linarith[abs_nonneg h]),(m u).2.1,(m u).2.2.trans (by linarith[abs_nonneg h])⟩
    have k3:K⊆Zn (b+(c - (b + |h|))/2):=fun y u=>⟨fun j=>((m u).1 j).trans (by linarith[abs_nonneg h]),(m u).2.1,(m u).2.2.trans (by linarith[abs_nonneg h])⟩
    rw[IntegrableOn]
    have q3:Measure.restrict volume (Zn (n:=n) c) =
     Measure.restrict volume K+Measure.restrict volume (Zn c \ K):=by
     rw[← Measure.restrict_union disjoint_sdiff_self_right ((Zw c).diff h4.measurableSet),union_diff_cancel x]
    rw[q3];have u7:CO (fun y=>YE i.castSucc h (ga a) y*ZE a d y) K:=((((k9 a).mono k3).sub ((k2 a).mono x)).div_const h).mul (h8 a).continuousOn
    refine Integrable.add_measure (u7.integrableOn_compact h4) ((integrable_zero _ _ _).congr ?_)
    filter_upwards[ae_restrict_mem ((Zw c).diff h4.measurableSet)] with y ⟨_,hn⟩
    rw[h3 a y hn,mul_zero];rfl
   have g5:∫ y in Zn c,∑ a:Fin (n+1),YE i.castSucc h (ga a) y*ZE a d y=0:=by
    rw[integral_finsetSum Finset.univ (fun a _ => q5 a)]
    simp_rw [v0]
    rw[Finset.sum_neg_distrib,← integral_finsetSum Finset.univ (fun a _ => q4 a),v9,neg_zero]
   have g3:Zn (n:=n) b⊆Zn c:=fun y ⟨ht,hs0,hsr⟩=>⟨fun j=>(ht j).trans (by linarith[abs_nonneg h]),hs0,hsr.trans (by linarith[abs_nonneg h])⟩
   have hb:∫ y in Zn c,∑ a:Fin (n+1),YE i.castSucc h (ga a) y*ZE a d y =
    ∫ y in Zn b,∑ a:Fin (n+1),YE i.castSucc h (ga a) y*ZE a d y :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (Zw c).nullMeasurableSet g3 (Eventually.of_forall fun y ⟨_,hn⟩=>Finset.sum_eq_zero fun a _ => by rw[h3 a y (fun hK=>hn (m hK)),mul_zero])
   rw[hb] at g5;rw[← g5]
   exact setIntegral_congr_fun (Zw b) fun y u=>Finset.sum_congr rfl fun a _ => by simp only[YF,ga,g7 a y u]
lemma X1 {n:ℕ} {r₁ r₂:Z} (l:r₁ < r₂)
 {sh:ES (Fin (n+1))} (b:sh (Fin.last n)=0)
 (p:∀ j:Fin n,|sh j.castSucc| < r₂ - r₁)
 {f:ES (Fin (n+1))->Z} (v:∀ y,0<=f y)
 (k:IntegrableOn f (Zn r₂) volume) :
 IntegrableOn (fun y=>f (y+sh)) (Zn r₁) volume/\∫ y in Zn r₁,f (y+sh)<=∫ z in Zn r₂,f z:=by
 have s:∀ y∈Zn (n:=n) r₁,y+sh∈Zn r₂:=fun y ⟨ht,hs0,hsr⟩ =>
  ⟨fun j=>by rw[PiLp.add_apply];exact(abs_add_le _ _).trans_lt (by linarith[ht j,p j]),
   by rw[PiLp.add_apply,b,add_zero];exact hs0,
   by rw[PiLp.add_apply,b,add_zero];exact hsr.trans l⟩
 let a:Set (ES (Fin (n+1))):=(fun y=>y+sh) '' Zn r₁
 have u:a=(fun z=>z - sh) ⁻¹' Zn r₁:=by
  ext z;simp only[a,mem_image,mem_preimage];constructor
  · rintro ⟨y,hy,rfl⟩;simpa using hy
  · intro hz;exact⟨z - sh,hz,sub_add_cancel z sh⟩
 have c:MS a:=by rw[u];exact((Zt r₁).preimage (continuous_id.sub continuous_const)).measurableSet
 have e:a⊆Zn r₂:=by rintro _ ⟨y,hy,rfl⟩;exact s y hy
 have d:(Zn r₁).indicator (fun y=>f (y+sh)) =
  fun y=>a.indicator f (y+sh):=by
  ext y;by_cases hy:y∈Zn r₁
  · simp[indicator_of_mem hy,indicator_of_mem (show y+sh∈a from ⟨y,hy,rfl⟩)]
  · have x:y+sh ∉ a:=by rintro ⟨w,hw,hEq⟩;exact hy (add_right_cancel hEq ▸ hw)
    simp[indicator_of_notMem hy,indicator_of_notMem x]
 have q:Integrable (a.indicator f) volume:=(integrable_indicator_iff c).2 (k.mono_set e)
 have m:Integrable ((Zn r₁).indicator (fun y=>f (y+sh))) volume:=by rw[d];exact q.comp_add_right sh
 have i:IntegrableOn (fun y=>f (y+sh)) (Zn r₁) volume:=(integrable_indicator_iff (Zw r₁)).1 m
 refine⟨i,?_⟩
 have h0:∫ y in Zn r₁,f (y+sh)=∫ z in a,f z:=by rw[← integral_indicator (Zw r₁),d,integral_add_right_eq_self (μ:=volume) (a.indicator f) sh,integral_indicator c]
 rw[h0];exact setIntegral_mono_set k (Eventually.of_forall v) e.eventuallyLE
lemma X2 {q:Z} (a:0<=q) (d:q<=1/2) :
 ∀ m:ℕ,∑ s∈Finset.Icc 1 m,q^s<=2*q:=by
 intro m
 induction m with
 | zero=>simp;linarith
 | succ m ih =>
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp;linarith
  · rw[show Finset.Icc 1 (m+1)=insert (m+1) (Finset.Icc 1 m) by
     ext s;simp only[Finset.mem_Icc,Finset.mem_insert];omega]
    rw[Finset.sum_insert (by simp)]
    have b:∑ s∈Finset.Icc 1 m,q^s+q^(m+1)=q+q*∑ s∈Finset.Icc 1 m,q^s:=by
     have h1:q*∑ s∈Finset.Icc 1 m,q^s=∑ s∈Finset.Icc 1 m,q^(s+1):=by rw[Finset.mul_sum];exact Finset.sum_congr rfl fun s _ => by rw[pow_succ']
     have h2:∑ s∈Finset.Icc 1 m,q^(s+1)=∑ s∈Finset.Icc 2 (m+1),q^s:=by refine Finset.sum_bij (fun s _ => s+1) (fun s hs=>by simp at hs ⊢;omega) (fun _ _ _ _ h=>by omega) (fun t ht=>⟨t - 1,by simp at ht ⊢;omega,by simp at ht;omega⟩) (fun _ _ => rfl)
     have h3:q+∑ s∈Finset.Icc 2 (m+1),q^s=∑ s∈Finset.Icc 1 (m+1),q^s:=by
      rw[show Finset.Icc 1 (m+1)=insert 1 (Finset.Icc 2 (m+1)) by
       ext s;simp only[Finset.mem_Icc,Finset.mem_insert];omega,
       Finset.sum_insert (by simp),pow_one]
     have h4:∑ s∈Finset.Icc 1 (m+1),q^s=q^(m+1)+∑ s∈Finset.Icc 1 m,q^s:=by
      rw[show Finset.Icc 1 (m+1)=insert (m+1) (Finset.Icc 1 m) by
       ext s;simp only[Finset.mem_Icc,Finset.mem_insert];omega,
       Finset.sum_insert (by simp)]
     linarith
    have c:q*∑ s∈Finset.Icc 1 m,q^s<=q*(2*q):=mul_le_mul_of_nonneg_left ih a;nlinarith
lemma X3 {m:ℕ} {U:Set (ES (Fin m))} (e:IsOpen U)
 {f:ES (Fin m)->Z} (i:CD ∞ f U) :
 ∀ {w₁ w₂:List (Fin m)},w₁.Perm w₂->∀ x∈U,ZF w₁ f x=ZF w₂ f x:=by
 intro w₁ w₂ d
 induction d with
 | nil=>intro _ _;rfl
 | cons a _ ih =>
  intro x c;simp only[ZF];exact ZO e ih c a
 | swap a b l =>
  intro x c;simp only[ZF]
  exact ZP e ((ZN e i l).of_le (by change ((2:ℕ∞):ℕ∞ω)<=((⊤:ℕ∞):ℕ∞ω);exact WithTop.coe_le_coe.2 le_top)) c b a
 | trans _ _ ih1 ih2 =>
  intro x c;exact(ih1 x c).trans (ih2 x c)
lemma X4 {n m1:ℕ} {R r₁ r₂:Z}
 (hR:0 < R) (u0:0 < r₁) (u7:r₁ < r₂) (v3:r₂ < R)
 {A:ES (Fin (n+1))->Fin (n+1)->Fin (n+1)->Z}
 (hA_smooth:∀ a b,CD ∞ (fun y=>A y a b) (Zl R))
 {v:ES (Fin (n+1))->Z}
 (k5:CD ∞ v (Zn R))
 (g8:∀(ζ:ES (Fin (n+1))->Z) (δ:Z),0 < δ->CD 1 ζ (Zn R)->(∀ y∈Zn R,((∃ j:Fin n,R - δ <= |y j.castSucc|)\/y (Fin.last n)<=δ\/R - δ<=y (Fin.last n))->ζ y=0)->∫ y in Zn R,∑ a:Fin (n+1),∑ b:Fin (n+1),A y a b*ZE b v y*ZE a ζ y=0)
 (ws:Fin m1->Fin n × Z)
 (u8:(∑ k:Fin m1,|(ws k).2|) < r₂ - r₁)
 (u3:r₂+(∑ k:Fin m1,|(ws k).2|) < R)
 (f:∀ S:Finset (Fin m1),YG (fun k=>((ws k).1.castSucc,(ws k).2)) S (Fin.last n)=0/\∀ j:Fin n,|YG (fun k=>((ws k).1.castSucc,(ws k).2)) S j.castSucc| < r₂ - r₁)
 (k6:CD ∞ (YF (List.ofFn (fun k=>((ws k).1.castSucc,(ws k).2))) v) (Zn r₁))
 (g9:∀ a:Fin (n+1),CO (fun y=>-∑ b:Fin (n+1),∑ S∈(Finset.univ:Finset (Finset (Fin m1))).erase ∅,YF ((S.sort (· ≤ ·)).map (fun k=>((ws k).1.castSucc,(ws k).2))) (fun z=>A z a b) y*ZE b (YF ((Sᶜ.sort (· ≤ ·)).map (fun k=>((ws k).1.castSucc,(ws k).2))) v) (y+YG (fun k=>((ws k).1.castSucc,(ws k).2)) S)) (Zn r₁))
 (ζ:ES (Fin (n+1))->Z) (e:Z) (g2:0 < e)
 (g3:CD 1 ζ (Zn r₁))
 (h3:∀ y∈Zn r₁,((∃ j:Fin n,r₁ - e <= |y j.castSucc|)\/y (Fin.last n)<=e\/r₁ - e<=y (Fin.last n))->ζ y=0) :
 let c:Fin m1->Fin (n+1) × Z:=fun k=>((ws k).1.castSucc,(ws k).2)
 let w:ES (Fin (n+1))->Z:=YF (List.ofFn c) v;let m:Finset (Finset (Fin m1)):=Finset.univ.erase ∅;let F:Fin (n+1)->ES (Fin (n+1))->Z:=fun a y=>-∑ b:Fin (n+1),∑ S∈m,YF ((S.sort (· ≤ ·)).map c) (fun z=>A z a b) y*ZE b (YF ((Sᶜ.sort (· ≤ ·)).map c) v) (y+YG c S)
 ∫ y in Zn r₁,∑ a:Fin (n+1),∑ b:Fin (n+1),A y a b*ZE b w y*ZE a ζ y=∫ y in Zn r₁,∑ a:Fin (n+1),F a y*ZE a ζ y:=by
 intro c w m F
 have k0:List.ofFn c=(List.ofFn ws).map fun p=>(p.1.castSucc,p.2):=by rw[List.map_ofFn];rfl
 have k1:((List.ofFn ws).map fun p => |p.2|).sum=∑ k:Fin m1,|(ws k).2| := by rw[List.map_ofFn,List.sum_ofFn];rfl
 have k8:Zn (n:=n) R⊆Zl R:=fun y ⟨ht,hs0,hsr⟩ i=>by refine Fin.lastCases ?_ (fun j=>ht j) i;rw[abs_of_pos hs0];exact hsr
 have k2:Zn (n:=n) r₁⊆Zl R:=fun y ⟨ht,hs0,hsr⟩ i=>by
  refine Fin.lastCases ?_ (fun j=>(ht j).trans (by linarith)) i
  rw[abs_of_pos hs0];linarith
 have h0:=X0 hR (g:=fun a y=>∑ b:Fin (n+1),A y a b*ZE b v y) (fun a=>continuousOn_finsetSum Finset.univ fun b _ => ((hA_smooth a b).continuousOn.mono k8).mul (ZM (Zt R) k5 b).continuousOn)
  (fun ζ' δ' hδ' hζ'_c1 hζ'_supp=>by
   have:=g8 ζ' δ' hδ' hζ'_c1 hζ'_supp;rw[← this]
   exact setIntegral_congr_fun (Zw R) fun y _ => Finset.sum_congr rfl fun a _ => by rw[Finset.sum_mul])
  (List.ofFn ws) r₁ u0 (by rw[k1];linarith) ζ e g2 g3 h3
 have q1:∀ y∈Zn r₁,∑ a:Fin (n+1),YF ((List.ofFn ws).map fun p=>(p.1.castSucc,p.2)) (fun z=>∑ b:Fin (n+1),A z a b*ZE b v z) y*ZE a ζ y =
  (∑ a:Fin (n+1),∑ b:Fin (n+1),A y a b*ZE b w y*ZE a ζ y) - ∑ a:Fin (n+1),F a y*ZE a ζ y:=by
  intro y hy;rw[← Finset.sum_sub_distrib];refine Finset.sum_congr rfl fun a _ => ?_
  rw[← Finset.sum_mul,← sub_mul];congr 1;rw[← k0]
  have k9:∀(l:List (Fin (n+1) × Z)) (ff:Fin (n+1)->ES (Fin (n+1))->Z) (z:ES (Fin (n+1))),
   YF l (fun u=>∑ b:Fin (n+1),ff b u) z=∑ b:Fin (n+1),YF l (ff b) z:=by
   intro l;induction l with
   | nil=>intro ff z;rfl
   | cons q l ihl =>
    intro ff z;simp only[YF];have:YF l (fun u=>∑ b:Fin (n+1),ff b u)=fun u=>∑ b:Fin (n+1),YF l (ff b) u:=funext (ihl ff)
    rw[this,YH]
  rw[k9]
  have g6:∀ b:Fin (n+1),
   YF (List.ofFn c) (fun z=>A z a b*ZE b v z) y=A y a b*ZE b w y+∑ S∈m,YF ((S.sort (· ≤ ·)).map c) (fun z=>A z a b) y*ZE b (YF ((Sᶜ.sort (· ≤ ·)).map c) v) (y+YG c S):=by
   intro b;rw[YL c (fun z=>A z a b) (ZE b v) y,← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅:Finset (Fin m1)))]
   have h5:∀ S:Finset (Fin m1),∀ sub:List (Fin (n+1) × Z),sub.Sublist ((Sᶜ.sort (· ≤ ·)).map c) →
    y+YG c S+(sub.map fun p=>p.2•Zj p.1).sum∈Zn R:=by
    intro S sub k7
    have g7:∀ p∈sub,p.1≠Fin.last n:=fun p hp=>by have u4:=k7.subset hp;rcases List.mem_map.1 u4 with⟨k,_,rfl⟩;exact Fin.castSucc_ne_last (ws k).1
    have g4:∀ l:List (Fin (n+1) × Z),(∀ p∈l,p.1≠Fin.last n)->(l.map fun p=>p.2•Zj p.1).sum (Fin.last n)=0 ∧
     ∀ j:Fin n,|(l.map fun p=>p.2•Zj p.1).sum j.castSucc| <= (l.map fun p => |p.2|).sum:=by
     intro l hl;induction l with
     | nil=>simp
     | cons p l ihl =>
      have hp:=hl p (List.mem_cons_self ..);have ⟨hlast_l,htan_l⟩:=ihl fun q hq=>hl q (List.mem_cons_of_mem _ hq)
      simp only[List.map_cons,List.sum_cons,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      refine⟨by simp[Zj,PiLp.single_apply,Ne.symm hp,hlast_l],fun j=>?_⟩
      have h1 : |p.2*Zj p.1 j.castSucc| <= |p.2| := by rw[abs_mul];dsimp[Zj];by_cases h:j.castSucc=p.1 <;> simp[h]
      exact(abs_add_le _ _).trans (add_le_add h1 (htan_l j))
    have ⟨hlast_sub,htan_sub⟩:=g4 sub g7
    have u5:(sub.map fun p => |p.2|).sum<=∑ k:Fin m1,|(ws k).2| := by
     have h1:(sub.map fun p => |p.2|).sum<=(((Sᶜ.sort (· ≤ ·)).map c).map fun p => |p.2|).sum:=XT (k7.map fun p:Fin (n+1) × Z => |p.2|) (fun x hx=>by rcases List.mem_map.1 hx with⟨p,_,rfl⟩;exact abs_nonneg p.2)
     have h2:(((Sᶜ.sort (· ≤ ·)).map c).map fun p => |p.2|).sum<=∑ k:Fin m1,|(ws k).2| := by
      rw[List.map_map];change ((Sᶜ.sort (· ≤ ·)).map fun k => |(ws k).2|).sum<=_
      rw[XS Sᶜ (fun k => |(ws k).2|)]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
     exact h1.trans h2
    refine⟨fun j=>?_,?_,?_⟩
    · rw[PiLp.add_apply,PiLp.add_apply]
      calc |y j.castSucc+YG c S j.castSucc+(sub.map fun p=>p.2•Zj p.1).sum j.castSucc|
       _ ≤ |y j.castSucc| + |YG c S j.castSucc| + |(sub.map fun p=>p.2•Zj p.1).sum j.castSucc| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
       _ < r₁+(r₂ - r₁)+∑ k:Fin m1,|(ws k).2| := by linarith[hy.1 j,(f S).2 j,htan_sub j]
       _ < R:=by linarith
    · rw[PiLp.add_apply,PiLp.add_apply,(f S).1,hlast_sub,add_zero,add_zero];exact hy.2.1
    · rw[PiLp.add_apply,PiLp.add_apply,(f S).1,hlast_sub,add_zero,add_zero];linarith[hy.2.2]
   congr 1
   · have g0:((∅:Finset (Fin m1)).sort (· ≤ ·))=[]:=by simp
     have s:((∅:Finset (Fin m1))ᶜ.sort (· ≤ ·)).map c=List.ofFn c:=by
      rw[Finset.compl_empty]
      have g1:((Finset.univ:Finset (Fin m1)).sort (· ≤ ·)).length=m1:=by simp[Finset.length_sort]
      have u6:∀(i:ℕ) (hi:i < ((Finset.univ:Finset (Fin m1)).sort (· ≤ ·)).length),
       ((Finset.univ:Finset (Fin m1)).sort (· ≤ ·)).get ⟨i,hi⟩=⟨i,g1 ▸ hi⟩:=by
       have u2:((Finset.univ:Finset (Fin m1)).sort (· ≤ ·)).Pairwise (· < ·):=by have u9:((Finset.univ:Finset (Fin m1)).sort (· ≤ ·)).Pairwise (· ≤ ·):=Finset.pairwise_sort Finset.univ (· ≤ ·);have v0:((Finset.univ:Finset (Fin m1)).sort (· ≤ ·)).Pairwise (· ≠ ·):=Finset.sort_nodup (r:=(· ≤ ·)) Finset.univ;exact(u9.and v0).imp fun h=>lt_of_le_of_ne h.1 h.2
       have q7:∀(i:ℕ) (hi:i < ((Finset.univ:Finset (Fin m1)).sort (· ≤ ·)).length),
        i<=(((Finset.univ:Finset (Fin m1)).sort (· ≤ ·)).get ⟨i,hi⟩).1:=by
        intro i;induction i with
        | zero=>intro _;exact Nat.zero_le _
        | succ i ihi =>
         intro hi
         have q2:=List.pairwise_iff_get.1 u2 ⟨i,by omega⟩ ⟨i+1,hi⟩ (by simp)
         have:=ihi (by omega)
         exact Nat.succ_le_of_lt (lt_of_le_of_lt this q2)
       have q8:∀(i:ℕ) (hi:i < ((Finset.univ:Finset (Fin m1)).sort (· ≤ ·)).length),
        (((Finset.univ:Finset (Fin m1)).sort (· ≤ ·)).get ⟨i,hi⟩).1<=i:=by
        intro i hi
        by_contra hgt;push Not at hgt
        have q9:∀ d:ℕ,(hd:i+d < ((Finset.univ:Finset (Fin m1)).sort (· ≤ ·)).length) →
         i+1+d<=(((Finset.univ:Finset (Fin m1)).sort (· ≤ ·)).get ⟨i+d,hd⟩).1:=by
         intro d;induction d with
         | zero=>intro hd;simpa using hgt
         | succ d ihd =>
          intro hd
          have q2:=List.pairwise_iff_get.1 u2 ⟨i+d,by omega⟩ ⟨i+d+1,hd⟩ (by simp)
          have:=ihd (by omega)
          exact Nat.succ_le_of_lt (lt_of_le_of_lt this q2)
        have q6:=q9 (m1 - 1 - i) (by omega)
        have v1:=(((Finset.univ:Finset (Fin m1)).sort (· ≤ ·)).get ⟨i+(m1 - 1 - i),by omega⟩).2
        omega
       intro i hi;exact Fin.ext (le_antisymm (q8 i hi) (q7 i hi))
      refine List.ext_get (by simp[g1]) fun i hi1 hi2=>?_
      simp only[List.get_eq_getElem,List.getElem_map,List.getElem_ofFn];congr 1
      have h1:=u6 i (by simpa using hi1)
      simpa only [List.get_eq_getElem] using h1
     rw[g0,s];simp only[List.map_nil,YF,YG,Finset.sum_empty,add_zero];congr 1
     exact(YN (Zt R) k5 (List.ofFn c) b y (by
      intro sub k7;simpa[s,YG] using h5 ∅ sub (s.symm ▸ k7))).symm
   · refine Finset.sum_congr rfl fun S _ => ?_
     congr 1;exact(YN (Zt R) k5 ((Sᶜ.sort (· ≤ ·)).map c) b (y+YG c S) (h5 S)).symm
  simp_rw [g6,Finset.sum_add_distrib]
  dsimp[F];ring
 have h8:∀ a,CO (ZE a ζ) (Zn r₁):=fun a=>(C1 (Zj a)).continuous.comp_continuousOn (g3.fderiv_of_isOpen (Zt r₁) (le_of_eq (zero_add 1))).continuousOn
 have h9:∀ a y,y∈Zn r₁->((∃ j:Fin n,r₁ - e/2 <= |y j.castSucc|)\/y (Fin.last n)<=e/2\/r₁ - e/2<=y (Fin.last n)) →
  ZE a ζ y=0:=fun a y hy hside=>by
  have g5:∃ U:Set (ES (Fin (n+1))),IsOpen U/\y∈U/\∀ z∈U,ζ z=0:=by
   rcases hside with⟨j,hj⟩ | hs1 | hs2
   · refine⟨{z | r₁ - e < |z j.castSucc|}∩Zn r₁,(isOpen_lt continuous_const (EuclideanSpace.proj j.castSucc).continuous.abs).inter (Zt r₁),⟨show r₁ - e < |y j.castSucc| by linarith,hy⟩,fun z ⟨hz1,hz2⟩=>h3 z hz2 (Or.inl ⟨j,hz1.le⟩)⟩
   · refine⟨{z | z (Fin.last n) < e}∩Zn r₁,(isOpen_lt (EuclideanSpace.proj (Fin.last n)).continuous continuous_const).inter (Zt r₁),⟨show y (Fin.last n) < e by linarith,hy⟩,fun z ⟨hz1,hz2⟩=>h3 z hz2 (Or.inr (Or.inl hz1.le))⟩
   · refine⟨{z | r₁ - e < z (Fin.last n)}∩Zn r₁,(isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last n)).continuous).inter (Zt r₁),⟨show r₁ - e < y (Fin.last n) by linarith,hy⟩,fun z ⟨hz1,hz2⟩=>h3 z hz2 (Or.inr (Or.inr hz1.le))⟩
  rcases g5 with⟨U,q0,v6,v7⟩
  have v2:ζ =ᶠ[nhds y] fun _ => (0:Z):=by filter_upwards[q0.mem_nhds v6] with z hz;exact v7 z hz
  rw[ZE,v2.fderiv_eq,fderiv_const_apply];rfl
 let k4:Z:=min (e/2) (r₁/4)
 have h6:0 < k4:=lt_min (half_pos g2) (by linarith)
 have h7:2*k4 < r₁:=by linarith[min_le_right (e/2) (r₁/4)]
 have q3:IntegrableOn (fun y=>∑ a:Fin (n+1),∑ b:Fin (n+1),A y a b*ZE b w y*ZE a ζ y) (Zn r₁) volume :=
  XL h6 h7 (continuousOn_finsetSum Finset.univ fun a _ => continuousOn_finsetSum Finset.univ fun b _ => (((hA_smooth a b).continuousOn.mono k2).mul (ZM (Zt r₁) k6 b).continuousOn).mul (h8 a))
   (fun y hy hside=>Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
    rw[h9 a y hy (by
     rcases hside with⟨j,hj⟩ | hs1 | hs2
     · exact Or.inl ⟨j,by linarith[min_le_left (e/2) (r₁/4)]⟩
     · exact Or.inr (Or.inl (by linarith[min_le_left (e/2) (r₁/4)]))
     · exact Or.inr (Or.inr (by linarith[min_le_left (e/2) (r₁/4)]))),mul_zero])
 have q4:IntegrableOn (fun y=>∑ a:Fin (n+1),F a y*ZE a ζ y) (Zn r₁) volume :=
  XL h6 h7 (continuousOn_finsetSum Finset.univ fun a _ => (g9 a).mul (h8 a))
   (fun y hy hside=>Finset.sum_eq_zero fun a _ => by
    rw[h9 a y hy (by
     rcases hside with⟨j,hj⟩ | hs1 | hs2
     · exact Or.inl ⟨j,by linarith[min_le_left (e/2) (r₁/4)]⟩
     · exact Or.inr (Or.inl (by linarith[min_le_left (e/2) (r₁/4)]))
     · exact Or.inr (Or.inr (by linarith[min_le_left (e/2) (r₁/4)]))),mul_zero])
 have q5:=setIntegral_congr_fun (μ:=volume) (Zw r₁) q1;rw[q5,integral_sub q3 q4] at h0;linarith
lemma X5 {n:ℕ} {R B_w:Z} (hR:0 < R) (k1:0<=B_w)
 {v:ES (Fin (n+1))->Z} (d:CD ∞ v (Zn R))
 (a:Fin (n+1)) :
 ∀(l₁ l₂:List (Fin n)) (e:Z),0 < e->e<=R/16->(∀(ws:Fin l₁.length->Fin n × Z),(∀ r,(ws r).1=l₁.get r)->(∑ r:Fin l₁.length,|(ws r).2|) < e->IntegrableOn (fun y=>(ZE a (YF (List.ofFn (fun r=>((ws r).1.castSucc,(ws r).2))) (ZF (l₂.map Fin.castSucc) v)) y)^2) (Zn (R/4)) volume/\∫ y in Zn (R/4),(ZE a (YF (List.ofFn (fun r=>((ws r).1.castSucc,(ws r).2))) (ZF (l₂.map Fin.castSucc) v)) y)^2<=B_w)->IntegrableOn (fun y=>(ZE a (ZF ((l₁ ++ l₂).map Fin.castSucc) v) y)^2) (Zn (R/4)) volume/\∫ y in Zn (R/4),(ZE a (ZF ((l₁ ++ l₂).map Fin.castSucc) v) y)^2<=B_w:=by
 intro l₁
 induction l₁ with
 | nil =>
  intro l₂ e h6 _ k6
  have h0:=k6 (fun r=>Fin.elim0 r) (fun r=>Fin.elim0 r) (by simpa using h6)
  have g8:List.ofFn (fun r:Fin 0=>(((Fin.elim0 r:Fin n × Z).1.castSucc),(Fin.elim0 r:Fin n × Z).2))=[]:=rfl
  simpa[g8,YF] using h0
 | cons i l₁ ih1 =>
  intro l₂ e h6 u k6
  have k8:∀(ws':Fin l₁.length->Fin n × Z),(∀ r,(ws' r).1=l₁.get r)->(∑ r:Fin l₁.length,|(ws' r).2|) < e/2->IntegrableOn (fun y=>(ZE a (YF (List.ofFn (fun r=>((ws' r).1.castSucc,(ws' r).2))) (ZF ((i :: l₂).map Fin.castSucc) v)) y)^2) (Zn (R/4)) volume ∧
   ∫ y in Zn (R/4),(ZE a (YF (List.ofFn (fun r=>((ws' r).1.castSucc,(ws' r).2))) (ZF ((i :: l₂).map Fin.castSucc) v)) y)^2<=B_w:=by
   intro ws' g3 g4;let b:List (Fin (n+1) × Z):=List.ofFn (fun r=>((ws' r).1.castSucc,(ws' r).2))
   let f:ES (Fin (n+1))->Z:=ZE a (YF b (ZF (l₂.map Fin.castSucc) v))
   have k:∀ y∈Zn (n:=n) (R/4+e/2),∀ sub:List (Fin (n+1) × Z),
    sub.Sublist b->y+(sub.map fun p=>p.2•Zj p.1).sum∈Zn R:=by
    intro y c sub k7
    have h7:∀ p∈sub,p.1≠Fin.last n:=fun p hp=>by rcases List.mem_ofFn.1 (k7.subset hp) with⟨r,rfl⟩;exact Fin.castSucc_ne_last _
    have g9:∀ l:List (Fin (n+1) × Z),(∀ p∈l,p.1≠Fin.last n)->(l.map fun p=>p.2•Zj p.1).sum (Fin.last n)=0 ∧
     ∀ j:Fin n,|(l.map fun p=>p.2•Zj p.1).sum j.castSucc| <= (l.map fun p => |p.2|).sum:=by
     intro l hl;induction l with
     | nil=>simp
     | cons p l ihl =>
      have hp:=hl p (List.mem_cons_self ..);have ⟨hlast_l,htan_l⟩:=ihl fun q hq=>hl q (List.mem_cons_of_mem _ hq)
      simp only[List.map_cons,List.sum_cons,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      refine⟨by simp[Zj,PiLp.single_apply,Ne.symm hp,hlast_l],fun j=>?_⟩
      have h1 : |p.2*Zj p.1 j.castSucc| <= |p.2| := by rw[abs_mul];dsimp[Zj];by_cases h:j.castSucc=p.1 <;> simp[h]
      exact(abs_add_le _ _).trans (add_le_add h1 (htan_l j))
    have ⟨hlast_s,htan_s⟩:=g9 sub h7
    have q2:(sub.map fun p => |p.2|).sum<=∑ r:Fin l₁.length,|(ws' r).2| := by
     have h1:(sub.map fun p => |p.2|).sum<=(b.map fun p => |p.2|).sum:=XT (k7.map fun p:Fin (n+1) × Z => |p.2|) (fun x hx=>by rcases List.mem_map.1 hx with⟨p,_,rfl⟩;exact abs_nonneg p.2)
     have h2:(b.map fun p => |p.2|).sum=∑ r:Fin l₁.length,|(ws' r).2| := by dsimp[b];rw[List.map_ofFn,List.sum_ofFn];rfl
     linarith
    refine⟨fun j=>?_,?_,?_⟩
    · rw[PiLp.add_apply];exact(abs_add_le _ _).trans_lt (by linarith[c.1 j,htan_s j,g4,u])
    · rw[PiLp.add_apply,hlast_s,add_zero];exact c.2.1
    · rw[PiLp.add_apply,hlast_s,add_zero];linarith[c.2.2,u]
   have m:CD ∞ (YF b (ZF (l₂.map Fin.castSucc) v)) (Zn (R/4)):=by
    have h4:∀(l:List (Fin n × Z)) (ρ':Z),ρ'+(l.map fun p => |p.2|).sum < R →
     CD ∞ (YF (l.map fun p=>(p.1.castSucc,p.2)) (ZF (l₂.map Fin.castSucc) v)) (Zn ρ'):=by
     intro l;induction l with
     | nil =>
      intro ρ' w
      exact(ZN (Zt R) d (l₂.map Fin.castSucc)).mono fun y ⟨ht,hs0,hsr⟩=>⟨fun j=>(ht j).trans (by simpa using w),hs0,hsr.trans (by simpa using w)⟩
     | cons p l ihl =>
      intro ρ' w;simp only[List.map_cons,List.sum_cons] at w ⊢
      have h1:=ihl (ρ' + |p.2|) (by linarith)
      have q3:CD ∞ (fun y=>YF (l.map fun q=>(q.1.castSucc,q.2))
       (ZF (l₂.map Fin.castSucc) v) (y+p.2•Zj p.1.castSucc)) (Zn ρ') :=
       h1.comp (contDiff_id.add contDiff_const).contDiffOn fun y ⟨ht,hs0,hsr⟩ =>
        ⟨fun j=>by
         rw[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
         by_cases g5:j=p.1
         · subst g5;simp only[Zj,PiLp.single_apply,if_true,mul_one]
           exact(abs_add_le _ _).trans_lt (by linarith[ht p.1])
         · have k2:j.castSucc≠p.1.castSucc:=fun hEq=>g5 (Fin.castSucc_inj.1 hEq)
           simp only[Zj,PiLp.single_apply,if_neg k2,mul_zero,add_zero];linarith[ht j,abs_nonneg p.2],
         by simp only[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Zj,PiLp.single_apply,if_neg (Ne.symm (Fin.castSucc_ne_last p.1)),mul_zero,add_zero];exact hs0,
         by simp only[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Zj,PiLp.single_apply,if_neg (Ne.symm (Fin.castSucc_ne_last p.1)),mul_zero,add_zero];linarith[abs_nonneg p.2]⟩
      exact(q3.sub (h1.mono fun y ⟨ht,hs0,hsr⟩=>⟨fun j=>by linarith[ht j,abs_nonneg p.2],hs0,by linarith[abs_nonneg p.2]⟩)).div_const p.2
    have q4:b=(List.ofFn ws').map fun p=>(p.1.castSucc,p.2):=by dsimp[b];rw[List.map_ofFn];rfl
    have h8:((List.ofFn ws').map fun p => |p.2|).sum=∑ r:Fin l₁.length,|(ws' r).2| := by rw[List.map_ofFn,List.sum_ofFn];rfl
    rw[q4];exact h4 (List.ofFn ws') (R/4) (by rw[h8];linarith[u])
   have k9:CD ∞ f (Zn (R/4)):=ZM (Zt (R/4)) m a
   have k3:=YQ (Zt (R/4))
    (k9.of_le (by simp)) i.castSucc (half_pos h6) k1 fun h hh_pos hh_lt=>by
     let ws:Fin (i :: l₁).length->Fin n × Z:=Fin.cons (i,h) ws';have k4:∀ r:Fin (i :: l₁).length,(ws r).1=(i :: l₁).get r:=fun r=>Fin.cases rfl (fun r'=>g3 r') r
     have h9:∑ r:Fin (i :: l₁).length,|(ws r).2| < e:=by
      change ∑ r:Fin (l₁.length+1),|(ws r).2| < e
      rw[Fin.sum_univ_succ];simp only[ws,Fin.cons_zero,Fin.cons_succ,abs_of_pos hh_pos];linarith
     have hb:=k6 ws k4 h9
     have h5:List.ofFn (fun r:Fin (i :: l₁).length=>((ws r).1.castSucc,(ws r).2)) =
      (i.castSucc,h) :: b:=by
      rw[List.ofFn_succ];rfl
     have g6:∀ y∈Zn (n:=n) (R/4),
      ZE a (YF (List.ofFn (fun r=>((ws r).1.castSucc,(ws r).2))) (ZF (l₂.map Fin.castSucc) v)) y=YE i.castSucc h f y:=by
      intro y c;rw[h5,YF]
      have g0:y∈Zn (R/4+e/2):=⟨fun j=>by linarith[c.1 j],c.2.1,by linarith[c.2.2]⟩
      have k0:y+h•Zj i.castSucc∈Zn (R/4+e/2) :=
       ⟨fun j=>by
        rw[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
        by_cases g7:j=i
        · rw[g7];simp only[Zj,PiLp.single_apply,if_true,mul_one]
          exact(abs_add_le _ _).trans_lt (by linarith[c.1 i,abs_of_pos hh_pos])
        · have k2:j.castSucc≠i.castSucc:=fun hEq=>g7 (Fin.castSucc_inj.1 hEq)
          simp only[Zj,PiLp.single_apply,if_neg k2,mul_zero,add_zero];linarith[c.1 j],
        by simp only[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Zj,PiLp.single_apply,if_neg (Ne.symm (Fin.castSucc_ne_last i)),mul_zero,add_zero];exact c.2.1,
        by simp only[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Zj,PiLp.single_apply,if_neg (Ne.symm (Fin.castSucc_ne_last i)),mul_zero,add_zero];linarith[c.2.2]⟩
      have q0:=YM (Zt R) (ZN (Zt R) d (l₂.map Fin.castSucc)) b _ (k _ k0);have q1:=YM (Zt R) (ZN (Zt R) d (l₂.map Fin.castSucc)) b _ (k _ g0);exact YK (j:=a) q0 q1
     refine⟨hb.1.congr_fun (fun y c=>by dsimp only;rw[g6 y c]) (Zw (R/4)),?_⟩
     rw[setIntegral_congr_fun (Zw (R/4)) fun y c=>by rw[← g6 y c]]
     exact hb.2
   have s:∀ y∈Zn (n:=n) (R/4),
    ZE i.castSucc f y=ZE a (YF b (ZF ((i :: l₂).map Fin.castSucc) v)) y:=by
    intro y c;dsimp[f]
    rw[ZP (Zt (R/4)) (m.of_le (by change ((2:ℕ∞):ℕ∞ω)<=((⊤:ℕ∞):ℕ∞ω);exact WithTop.coe_le_coe.2 le_top)) c i.castSucc a]
    refine ZO (Zt (R/4)) (fun z hz=>?_) c a
    have g1:z∈Zn (R/4+e/2):=⟨fun j=>by linarith[hz.1 j],hz.2.1,by linarith[hz.2.2]⟩
    exact YN (Zt R) (ZN (Zt R) d (l₂.map Fin.castSucc)) b i.castSucc z (k z g1)
   refine⟨k3.1.congr_fun (fun y c=>by dsimp only;rw[s y c]) (Zw (R/4)),?_⟩
   rw[setIntegral_congr_fun (Zw (R/4)) fun y c=>by rw[← s y c]]
   exact k3.2
  have k5:=ih1 (i :: l₂) (e/2) (half_pos h6) (by linarith) k8
  have g2:((l₁ ++ i :: l₂).map Fin.castSucc).Perm (((i :: l₁) ++ l₂).map Fin.castSucc):=(List.perm_middle).map Fin.castSucc
  have h3:∀ y∈Zn (n:=n) (R/4),
   ZE a (ZF ((l₁ ++ i :: l₂).map Fin.castSucc) v) y=ZE a (ZF (((i :: l₁) ++ l₂).map Fin.castSucc) v) y:=fun y c =>
   ZO (Zt (R/4)) (fun z hz=>X3 (Zt R) d g2 z ⟨fun j=>(hz.1 j).trans (by linarith),hz.2.1,hz.2.2.trans (by linarith)⟩) c a
  refine⟨k5.1.congr_fun (fun y c=>by dsimp only;rw[h3 y c]) (Zw (R/4)),?_⟩
  rw[setIntegral_congr_fun (Zw (R/4)) fun y c=>by rw[← h3 y c]]
  exact k5.2
lemma X6 {m1:ℕ} {M_A B_A R Λ₁ Kv r ρ r₂:Z} (k1:0 < m1) (hMA:0 < M_A) (hBA:0 < B_A) (hR:0 < R) (d:0 < Λ₁) (k3:0 < Kv) (hr:0 < r) (h8:r < ρ) (k2:ρ < R) (u:ρ - r₂=(ρ - r)*(((m1:ℕ):Z)/((m1+1:ℕ):Z))) (h9:2*B_A*R<=Λ₁) (m:((m1+1:ℕ):Z)/((m1:ℕ):Z)<=2) (f:(((m1+1:ℕ):Z)/((m1:ℕ):Z))^m1<=3) :
 ∑ S∈(Finset.univ:Finset (Finset (Fin m1))).erase ∅,
  (M_A*B_A^S.card*(S.card.factorial:Z))*(Kv*Λ₁^Sᶜ.card*(Sᶜ.card.factorial:Z)/(ρ - r₂)^(Sᶜ.card+1)) ≤
  12*M_A*(B_A*R/Λ₁)*(Kv*Λ₁^m1*(m1.factorial:Z)/(ρ - r)^(m1+1)):=by
 let a:Finset (Finset (Fin m1)):=Finset.univ.erase ∅;let Target:Z:=Kv*Λ₁^m1*(m1.factorial:Z)/(ρ - r)^(m1+1);have b:0 < ρ - r:=sub_pos.2 h8;have e:(0:Z) < ((m1:ℕ):Z):=Nat.cast_pos.2 k1
 have k:(0:Z) < ((m1+1:ℕ):Z):=by positivity
 have i:0 < Target:=by positivity
 let c:ℕ->Z:=fun s=>(M_A*B_A^s*(s.factorial:Z))*(Kv*Λ₁^(m1 - s)*((m1 - s).factorial:Z)/(ρ - r₂)^(m1 - s+1))
 have n:∀ S∈a,
  (M_A*B_A^S.card*(S.card.factorial:Z))*(Kv*Λ₁^Sᶜ.card*(Sᶜ.card.factorial:Z)/(ρ - r₂)^(Sᶜ.card+1))=c S.card:=fun S _ => by
  dsimp[c];rw[Finset.card_compl,Fintype.card_fin]
 have y:∑ S∈a,c S.card=∑ s∈Finset.Icc 1 m1,((m1.choose s:ℕ):Z)*c s:=by
  have h2:∀ S∈a,S.card∈Finset.Icc 1 m1:=fun S hS=>by
   rw[Finset.mem_Icc];have k0:S.Nonempty:=Finset.nonempty_iff_ne_empty.2 (Finset.mem_erase.1 hS).1
   exact⟨Finset.one_le_card.2 k0,by simpa using S.card_le_univ⟩
  rw[← Finset.sum_fiberwise_of_maps_to h2];refine Finset.sum_congr rfl fun s hs=>?_
  have h3:a.filter (fun S=>S.card=s)=(Finset.univ:Finset (Fin m1)).powersetCard s:=by
   ext S;simp only[Finset.mem_filter,a,Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_powersetCard,Finset.subset_univ,true_and];constructor
   · exact fun h=>h.2
   · intro h;refine⟨fun h0=>?_,h⟩;subst h0;simp at h;rw[Finset.mem_Icc] at hs;omega
  rw[Finset.sum_congr rfl (fun S hS=>by rw[(Finset.mem_filter.1 hS).2]),Finset.sum_const,h3,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
 have p:∀ s∈Finset.Icc 1 m1,
  ((m1.choose s:ℕ):Z)*c s<=6*M_A*(B_A*R/Λ₁)^s*Target:=by
  intro s hs;rw[Finset.mem_Icc] at hs;have v:s<=m1:=hs.2
  have j:((m1.choose s:ℕ):Z)*(s.factorial:Z)*((m1 - s).factorial:Z)=(m1.factorial:Z):=by
   exact_mod_cast Nat.choose_mul_factorial_mul_factorial v
  have w:Λ₁^(m1 - s)=Λ₁^m1/Λ₁^s:=by rw[eq_div_iff (pow_ne_zero s d.ne'),← pow_add,Nat.sub_add_cancel v]
  have x:(ρ - r)^(m1 - s+1)=(ρ - r)^(m1+1)/(ρ - r)^s:=by rw[eq_div_iff (pow_ne_zero s b.ne'),← pow_add,show m1 - s+1+s=m1+1 by omega]
  have z:(((m1+1:ℕ):Z)/((m1:ℕ):Z))^(m1 - s+1)<=6:=by
   have h6:(1:Z)<=((m1+1:ℕ):Z)/((m1:ℕ):Z):=(one_le_div e).2 (by exact_mod_cast Nat.le_succ m1)
   calc (((m1+1:ℕ):Z)/((m1:ℕ):Z))^(m1 - s+1)
    _ ≤ (((m1+1:ℕ):Z)/((m1:ℕ):Z))^(m1+1):=pow_le_pow_right₀ h6 (by omega)
    _ = (((m1+1:ℕ):Z)/((m1:ℕ):Z))^m1*(((m1+1:ℕ):Z)/((m1:ℕ):Z)):=pow_succ _ _
    _ ≤ 3*2:=mul_le_mul f m (by positivity) (by norm_num)
    _ = 6:=by norm_num
  have l:(ρ - r)^s<=R^s:=pow_le_pow_left₀ b.le (by linarith) s
  dsimp[c];rw[u,mul_pow (ρ - r),div_pow ((m1:ℕ):Z),w,x]
  have h7:((m1.choose s:ℕ):Z)*(M_A*B_A^s*(s.factorial:Z) *
   (Kv*(Λ₁^m1/Λ₁^s)*((m1 - s).factorial:Z)/((ρ - r)^(m1+1)/(ρ - r)^s*(((m1:ℕ):Z)^(m1 - s+1)/((m1+1:ℕ):Z)^(m1 - s+1))))) =
   ((((m1+1:ℕ):Z)/((m1:ℕ):Z))^(m1 - s+1))*M_A*(B_A^s*(ρ - r)^s/Λ₁^s)*Target:=by
   dsimp[Target];rw[div_pow,← j];field_simp[b.ne',e.ne',k.ne',d.ne',pow_ne_zero s d.ne',pow_ne_zero s b.ne',pow_ne_zero (m1+1) b.ne',pow_ne_zero (m1 - s+1) e.ne',pow_ne_zero (m1 - s+1) k.ne']
  rw[h7]
  have q:B_A^s*(ρ - r)^s/Λ₁^s<=(B_A*R/Λ₁)^s:=by
   rw[div_pow,mul_pow]
   exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left l (by positivity)) (by positivity)
  have h1:((((m1+1:ℕ):Z)/((m1:ℕ):Z))^(m1 - s+1))*M_A*(B_A^s*(ρ - r)^s/Λ₁^s) ≤
   6*M_A*(B_A*R/Λ₁)^s :=
   mul_le_mul (mul_le_mul_of_nonneg_right z hMA.le) q (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right h1 i.le
 have h4:B_A*R/Λ₁<=1/2:=by rw[div_le_div_iff₀ d (by norm_num:(0:Z) < 2)];linarith
 have h5:=X2 (by positivity:0<=B_A*R/Λ₁) h4 m1
 rw[Finset.sum_congr rfl n,y]
 calc ∑ s∈Finset.Icc 1 m1,((m1.choose s:ℕ):Z)*c s
  _ ≤ ∑ s∈Finset.Icc 1 m1,6*M_A*(B_A*R/Λ₁)^s*Target:=Finset.sum_le_sum p
  _ = 6*M_A*Target*∑ s∈Finset.Icc 1 m1,(B_A*R/Λ₁)^s:=by rw[Finset.mul_sum];exact Finset.sum_congr rfl fun s _ => by ring
  _ ≤ 6*M_A*Target*(2*(B_A*R/Λ₁)):=mul_le_mul_of_nonneg_left h5 (by positivity)
  _ = 12*M_A*(B_A*R/Λ₁)*Target:=by ring
lemma X7 {n:ℕ} {R:Z} (hR:0 < R)
 {v:ES (Fin (n+1))->Z}
 (i:CO v (Zo (R/2)))
 (k:∀ y∈Zo (R/2),y (Fin.last n)=0->v y=0)
 (u:CD ∞ v (Zn R)) :
 ∀(l:List (Fin n × Z)) (a:Z),0 < a->a+(l.map fun p => |p.2|).sum<=R/2->CO (YF (l.map fun p=>(p.1.castSucc,p.2)) v) (Zo a)/\(∀ y∈Zo a,y (Fin.last n)=0->YF (l.map fun p=>(p.1.castSucc,p.2)) v y=0)/\CD ∞ (YF (l.map fun p=>(p.1.castSucc,p.2)) v) (Zn a):=by
 intro l
 induction l with
 | nil =>
  intro a _ d;simp only[List.map_nil,List.sum_nil,add_zero] at d ⊢;have b:Zo (n:=n) a⊆Zo (R/2):=fun y ⟨ht,hs0,hsr⟩=>⟨fun j=>(ht j).trans d,hs0,hsr.trans d⟩
  have c:Zn (n:=n) a⊆Zn R:=fun y ⟨ht,hs0,hsr⟩=>⟨fun j=>(ht j).trans_le (d.trans (by linarith)),hs0,hsr.trans_le (d.trans (by linarith))⟩
  exact⟨i.mono b,fun y hy h0=>k y (b hy) h0,u.mono c⟩
 | cons p l ihl =>
  intro a d x;simp only[List.map_cons,List.sum_cons] at x ⊢
  rcases ihl (a + |p.2|) (by linarith[abs_nonneg p.2]) (by linarith) with⟨z,hz,w⟩
  have e:∀ y∈Zo (n:=n) a,y+p.2•Zj p.1.castSucc∈Zo (a + |p.2|) :=
   fun y ⟨ht,hs0,hsr⟩ =>
    ⟨fun j=>by
     rw[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
     by_cases f:j=p.1
     · subst f;simp only[Zj,PiLp.single_apply,if_true,mul_one]
       exact(abs_add_le _ _).trans (by linarith[ht p.1])
     · have m:j.castSucc≠p.1.castSucc:=fun hEq=>f (Fin.castSucc_inj.1 hEq)
       simp only[Zj,PiLp.single_apply,if_neg m,mul_zero,add_zero];linarith[ht j,abs_nonneg p.2],
     by simp only[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Zj,PiLp.single_apply,if_neg (Ne.symm (Fin.castSucc_ne_last p.1)),mul_zero,add_zero];exact hs0,
     by simp only[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Zj,PiLp.single_apply,if_neg (Ne.symm (Fin.castSucc_ne_last p.1)),mul_zero,add_zero];linarith[abs_nonneg p.2]⟩
  have q:∀ y∈Zn (n:=n) a,y+p.2•Zj p.1.castSucc∈Zn (a + |p.2|) :=
   fun y ⟨ht,hs0,hsr⟩ =>
    ⟨fun j=>by
     rw[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
     by_cases f:j=p.1
     · subst f;simp only[Zj,PiLp.single_apply,if_true,mul_one]
       exact(abs_add_le _ _).trans_lt (by linarith[ht p.1])
     · have m:j.castSucc≠p.1.castSucc:=fun hEq=>f (Fin.castSucc_inj.1 hEq)
       simp only[Zj,PiLp.single_apply,if_neg m,mul_zero,add_zero];linarith[ht j,abs_nonneg p.2],
     by simp only[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Zj,PiLp.single_apply,if_neg (Ne.symm (Fin.castSucc_ne_last p.1)),mul_zero,add_zero];exact hs0,
     by simp only[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Zj,PiLp.single_apply,if_neg (Ne.symm (Fin.castSucc_ne_last p.1)),mul_zero,add_zero];linarith[abs_nonneg p.2]⟩
  have b:Zo (n:=n) a⊆Zo (a + |p.2|):=fun y ⟨ht,hs0,hsr⟩=>⟨fun j=>by linarith[ht j,abs_nonneg p.2],hs0,by linarith[abs_nonneg p.2]⟩
  have c:Zn (n:=n) a⊆Zn (a + |p.2|):=fun y ⟨ht,hs0,hsr⟩=>⟨fun j=>by linarith[ht j,abs_nonneg p.2],hs0,by linarith[abs_nonneg p.2]⟩
  refine⟨((z.comp (continuous_id.add continuous_const).continuousOn e).sub (z.mono b)).div_const p.2,fun y hy h0=>?_,((w.comp (contDiff_id.add contDiff_const).contDiffOn q).sub (w.mono c)).div_const p.2⟩
  have s:(y+p.2•Zj p.1.castSucc) (Fin.last n)=0:=by simp only[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Zj,PiLp.single_apply,if_neg (Ne.symm (Fin.castSucc_ne_last p.1)),mul_zero,add_zero];exact h0
  simp[YF,YE,hz _ (e y hy) s,hz y (b hy) h0]
lemma X8 {n m1:ℕ} {R r₁ r₂ M_A B_A:Z}
 (hMA:0 < M_A) (hBA:0 < B_A) (h4:r₂ < R)
 {A:ES (Fin (n+1))->Fin (n+1)->Fin (n+1)->Z}
 (hA_smooth:∀ a b,CD ∞ (fun y=>A y a b) (Zl R))
 (hA_cauchy:∀ a b,∀ w:List (Fin (n+1)),∀ y∈Zl R,
  |ZF w (fun z=>A z a b) y| <= M_A*B_A^w.length*(w.length.factorial:Z))
 (ws:Fin m1->Fin n × Z) (d:(∑ k:Fin m1,|(ws k).2|) < r₂ - r₁) :
 let c:Fin m1->Fin (n+1) × Z:=fun k=>((ws k).1.castSucc,(ws k).2)
 (∀ S:Finset (Fin m1),YG c S (Fin.last n)=0/\∀ j:Fin n,|YG c S j.castSucc| < r₂ - r₁) ∧
 (∀(a b:Fin (n+1)) (S:Finset (Fin m1)) (y:ES (Fin (n+1))),
  y∈Zn r₁ →
  |YF ((S.sort (· ≤ ·)).map c) (fun z=>A z a b) y| <= M_A*B_A^S.card*(S.card.factorial:Z)):=by
 intro c;refine⟨fun S=>?_,fun a b S y hy=>?_⟩
 · have u:YG c S (Fin.last n)=0:=by
    dsimp[YG];have e:(∑ k∈S,(c k).2•Zj (c k).1) (Fin.last n)=EP (Fin.last n) (∑ k∈S,(c k).2•Zj (c k).1):=rfl;rw[e,map_sum]
    exact Finset.sum_eq_zero fun k _ => by simp[c,Zj,Fin.castSucc_ne_last]
   refine⟨u,fun j=>?_⟩
   have e:(YG c S) j.castSucc =
    ∑ k∈S,(c k).2*Zj (c k).1 j.castSucc:=by
    dsimp[YG];have h0:(∑ k∈S,(c k).2•Zj (c k).1) j.castSucc=EP j.castSucc (∑ k∈S,(c k).2•Zj (c k).1):=rfl;rw[h0,map_sum];refine Finset.sum_congr rfl fun k _ => ?_
    rw[map_smul,smul_eq_mul];rfl
   rw[e]
   calc |∑ k∈S,(c k).2*Zj (c k).1 j.castSucc|
    _ ≤ ∑ k∈S,|(c k).2*Zj (c k).1 j.castSucc| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k∈S,|(ws k).2| := Finset.sum_le_sum fun k _ => by
     rw[abs_mul];dsimp[c,Zj]
     by_cases v:(ws k).1.castSucc=j.castSucc
     · simp[v]
     · simp[PiLp.single_apply,Ne.symm v]
    _ ≤ ∑ k:Fin m1,|(ws k).2| := Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
    _ < r₂ - r₁:=d
 · have q:((S.sort (· ≤ ·)).map c).length=S.card:=by simp[Finset.length_sort]
   refine YO (Zs R) (Zy R) (by positivity) ((S.sort (· ≤ ·)).map c) (fun z=>A z a b) (hA_smooth a b) (fun z hz=>by simpa[q] using hA_cauchy a b (((S.sort (· ≤ ·)).map c).map Prod.fst) z hz) y ?_
   intro sub h2 i
   have f:∀ l:List (Fin (n+1) × Z),
    |(l.map fun p=>p.2•Zj p.1).sum i| <= (l.map fun p => |p.2|).sum:=by
    intro l;induction l with
    | nil=>simp
    | cons p l ihl =>
     simp only[List.map_cons,List.sum_cons,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
     have h1 : |p.2*Zj p.1 i| <= |p.2| := by rw[abs_mul];dsimp[Zj];by_cases h:i=p.1 <;> simp[h]
     exact(abs_add_le _ _).trans (add_le_add h1 ihl)
   have m:(sub.map fun p => |p.2|).sum<=(((S.sort (· ≤ ·)).map c).map fun p => |p.2|).sum:=XT (h2.map fun p:Fin (n+1) × Z => |p.2|) (fun x hx=>by rcases List.mem_map.1 hx with⟨p,_,rfl⟩;exact abs_nonneg p.2)
   have s:(((S.sort (· ≤ ·)).map c).map fun p => |p.2|).sum<=∑ k:Fin m1,|(ws k).2| := by
    rw[List.map_map]
    have:(S.sort (· ≤ ·)).map ((fun p:Fin (n+1) × Z => |p.2|) ∘ c)=(S.sort (· ≤ ·)).map (fun k => |(ws k).2|):=rfl
    rw[this,XS S (fun k => |(ws k).2|)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
   have h3 : |y i| < r₁:=by
    refine Fin.lastCases ?_ (fun j=>hy.1 j) i
    rw[abs_of_pos hy.2.1];exact hy.2.2
   rw[PiLp.add_apply]
   calc |y i+(sub.map fun p=>p.2•Zj p.1).sum i|
    _ ≤ |y i| + |(sub.map fun p=>p.2•Zj p.1).sum i| := abs_add_le _ _
    _ < r₁+(r₂ - r₁):=add_lt_add h3 ((f sub).trans_lt ((m.trans s).trans_lt d))
    _ < R:=by linarith
lemma X9 {n m1:ℕ} {R r₁ r₂ ρ M_A B_A Kv Λ₁:Z}
 (hMA:0 < M_A) (hBA:0 < B_A) (q0:0 < r₁) (h7:r₁ < r₂) (u0:r₂ < R)
 {A:ES (Fin (n+1))->Fin (n+1)->Fin (n+1)->Z}
 (hA_smooth:∀ a b,CD ∞ (fun y=>A y a b) (Zl R))
 {v:ES (Fin (n+1))->Z}
 (ws:Fin m1->Fin n × Z)
 (q3:r₁+∑ k:Fin m1,|(ws k).2| < R)
 (k0:∀(l:List (Fin n × Z)) (h4:Z),0 < h4->h4+(l.map fun p => |p.2|).sum<=R/2->CO (YF (l.map fun p=>(p.1.castSucc,p.2)) v) (Zo h4)/\(∀ y∈Zo h4,y (Fin.last n)=0->YF (l.map fun p=>(p.1.castSucc,p.2)) v y=0)/\CD ∞ (YF (l.map fun p=>(p.1.castSucc,p.2)) v) (Zn h4))
 (g8:r₂+∑ k:Fin m1,|(ws k).2| <= R/2)
 (e:∀ S:Finset (Fin m1),YG (fun k=>((ws k).1.castSucc,(ws k).2)) S (Fin.last n)=0/\∀ j:Fin n,|YG (fun k=>((ws k).1.castSucc,(ws k).2)) S j.castSucc| < r₂ - r₁)
 (h5:∀(a b:Fin (n+1)) (S:Finset (Fin m1)) (y:ES (Fin (n+1))),
  y∈Zn r₁ →
  |YF ((S.sort (· ≤ ·)).map (fun k=>((ws k).1.castSucc,(ws k).2))) (fun z=>A z a b) y| <= M_A*B_A^S.card*(S.card.factorial:Z))
 (g1:∀ S∈(Finset.univ:Finset (Finset (Fin m1))).erase ∅,
  let k:=Sᶜ.card
  IntegrableOn (fun y=>∑ a:Fin (n+1),(ZE a (YF ((Sᶜ.sort (· ≤ ·)).map (fun k=>((ws k).1.castSucc,(ws k).2))) v) y)^2) (Zn r₂) volume ∧
  sqrt (∫ y in Zn r₂,∑ a:Fin (n+1),(ZE a (YF ((Sᶜ.sort (· ≤ ·)).map (fun k=>((ws k).1.castSucc,(ws k).2))) v) y)^2)<=Kv*Λ₁^k*(k.factorial:Z)/(ρ - r₂)^(k+1)) :
 let d:Fin m1->Fin (n+1) × Z:=fun k=>((ws k).1.castSucc,(ws k).2)
 let m:Finset (Finset (Fin m1)):=Finset.univ.erase ∅;let F:Fin (n+1)->ES (Fin (n+1))->Z:=fun a y=>-∑ b:Fin (n+1),∑ S∈m,YF ((S.sort (· ≤ ·)).map d) (fun z=>A z a b) y*ZE b (YF ((Sᶜ.sort (· ≤ ·)).map d) v) (y+YG d S)
 (∀ a,CO (F a) (Zn r₁)) ∧
 (∀ a,IntegrableOn (fun y=>(F a y)^2) (Zn r₁) volume/\sqrt (∫ y in Zn r₁,(F a y)^2)<=∑ b:Fin (n+1),∑ S∈m,(M_A*B_A^S.card*(S.card.factorial:Z))*(Kv*Λ₁^Sᶜ.card*(Sᶜ.card.factorial:Z)/(ρ - r₂)^(Sᶜ.card+1))):=by
 intro d m F
 have s:∀(a b:Fin (n+1)) (S:Finset (Fin m1)),S∈m →
  let k6:ES (Fin (n+1))->Z:=fun y=>YF ((S.sort (· ≤ ·)).map d) (fun z=>A z a b) y*ZE b (YF ((Sᶜ.sort (· ≤ ·)).map d) v) (y+YG d S)
  CO k6 (Zn r₁) ∧
  IntegrableOn (fun y=>(k6 y)^2) (Zn r₁) volume ∧
  sqrt (∫ y in Zn r₁,(k6 y)^2)<=(M_A*B_A^S.card*(S.card.factorial:Z))*(Kv*Λ₁^Sᶜ.card*(Sᶜ.card.factorial:Z)/(ρ - r₂)^(Sᶜ.card+1)):=by
  intro a b S hS;dsimp only
  have q6:(((Sᶜ.sort (· ≤ ·)).map ws).map fun p => |p.2|).sum<=∑ k:Fin m1,|(ws k).2| := by
   rw[List.map_map];change ((Sᶜ.sort (· ≤ ·)).map fun k => |(ws k).2|).sum<=_
   rw[XS Sᶜ (fun k => |(ws k).2|)]
   exact Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
  have g2:CD ∞ (YF ((Sᶜ.sort (· ≤ ·)).map d) v) (Zn r₂):=by
   have g3:(Sᶜ.sort (· ≤ ·)).map d=((Sᶜ.sort (· ≤ ·)).map ws).map fun p=>(p.1.castSucc,p.2):=by rw[List.map_map];rfl
   rw[g3]
   exact(k0 ((Sᶜ.sort (· ≤ ·)).map ws) r₂ (q0.trans h7) (by linarith)).2.2
  have h3:CO (ZE b (YF ((Sᶜ.sort (· ≤ ·)).map d) v)) (Zn r₂):=(ZM (Zt r₂) g2 b).continuousOn
  have k7:∀ y∈Zn (n:=n) r₁,y+YG d S∈Zn r₂:=fun y ⟨ht,hs0,hsr⟩ =>
   ⟨fun j=>by rw[PiLp.add_apply];exact(abs_add_le _ _).trans_lt (by linarith[ht j,(e S).2 j]),
    by rw[PiLp.add_apply,(e S).1,add_zero];exact hs0,
    by rw[PiLp.add_apply,(e S).1,add_zero];exact hsr.trans h7⟩
  have k2:CO (YF ((S.sort (· ≤ ·)).map d) (fun z=>A z a b)) (Zn r₁):=by
   have q4:∀(l:List (Fin n × Z)) (h4:Z),h4+(l.map fun p => |p.2|).sum < R →
    CO (YF (l.map fun p=>(p.1.castSucc,p.2)) (fun z=>A z a b)) (Zl h4):=by
    intro l;induction l with
    | nil=>intro h4 hρ';exact(hA_smooth a b).continuousOn.mono fun z hz i=>(hz i).trans (by simpa using hρ')
    | cons p l ihl =>
     intro h4 hρ';simp only[List.map_cons,List.sum_cons] at hρ' ⊢
     have h1:=ihl (h4 + |p.2|) (by linarith)
     have q7:CO (fun z=>YF (l.map fun q=>(q.1.castSucc,q.2)) (fun u=>A u a b) (z+p.2•Zj p.1.castSucc)) (Zl h4) :=
      h1.comp (continuous_id.add continuous_const).continuousOn fun z hz i=>by
       rw[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
       have q8 : |p.2*Zj p.1.castSucc i| <= |p.2| := by rw[abs_mul];dsimp[Zj];by_cases h:i=p.1.castSucc <;> simp[h]
       exact(abs_add_le _ _).trans_lt (by linarith[hz i,q8])
     exact(q7.sub (h1.mono fun z hz i=>by linarith[hz i,abs_nonneg p.2])).div_const p.2
   have g3:(S.sort (· ≤ ·)).map d=((S.sort (· ≤ ·)).map ws).map fun p=>(p.1.castSucc,p.2):=by rw[List.map_map];rfl
   rw[g3]
   have q9:(((S.sort (· ≤ ·)).map ws).map fun p => |p.2|).sum<=∑ k:Fin m1,|(ws k).2| := by
    rw[List.map_map];change ((S.sort (· ≤ ·)).map fun k => |(ws k).2|).sum<=_
    rw[XS S (fun k => |(ws k).2|)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
   exact(q4 ((S.sort (· ≤ ·)).map ws) r₁ (by linarith)).mono fun y ⟨ht,hs0,hsr⟩ i=>by refine Fin.lastCases ?_ (fun j=>ht j) i;rw[abs_of_pos hs0];exact hsr
  have h8:CO (fun y=>YF ((S.sort (· ≤ ·)).map d) (fun z=>A z a b) y *
   ZE b (YF ((Sᶜ.sort (· ≤ ·)).map d) v) (y+YG d S)) (Zn r₁) :=
   k2.mul (h3.comp (continuous_id.add continuous_const).continuousOn k7)
  have k3:=g1 S hS
  have h0:IntegrableOn (fun z=>(ZE b (YF ((Sᶜ.sort (· ≤ ·)).map d) v) z)^2) (Zn r₂) volume :=
   k3.1.mono' ((h3.pow 2).aestronglyMeasurable (Zw r₂))
    (Eventually.of_forall fun z=>by rw[norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact Finset.single_le_sum (f:=fun c=>(ZE c (YF ((Sᶜ.sort (· ≤ ·)).map d) v) z)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b))
  have g4:=X1 h7 (e S).1 (e S).2 (fun _ => sq_nonneg _) h0
  let h6:Z:=M_A*B_A^S.card*(S.card.factorial:Z)
  have h9:0<=h6:=by positivity
  have k4:IntegrableOn (fun y=>(YF ((S.sort (· ≤ ·)).map d) (fun z=>A z a b) y *
   ZE b (YF ((Sᶜ.sort (· ≤ ·)).map d) v) (y+YG d S))^2) (Zn r₁) volume:=by
   refine(g4.1.const_mul (h6^2)).mono' ((h8.pow 2).aestronglyMeasurable (Zw r₁)) ?_
   filter_upwards[ae_restrict_mem (Zw r₁)] with y hy
   rw[norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow]
   have g5:(YF ((S.sort (· ≤ ·)).map d) (fun z=>A z a b) y)^2<=h6^2:=by rw[← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (h5 a b S y hy) 2
   exact mul_le_mul_of_nonneg_right g5 (sq_nonneg _)
  refine⟨h8,k4,?_⟩
  have k9:∫ y in Zn r₁,(YF ((S.sort (· ≤ ·)).map d) (fun z=>A z a b) y*ZE b (YF ((Sᶜ.sort (· ≤ ·)).map d) v) (y+YG d S))^2 ≤
   h6^2*∫ z in Zn r₂,∑ c:Fin (n+1),(ZE c (YF ((Sᶜ.sort (· ≤ ·)).map d) v) z)^2:=by
   have h1:∫ y in Zn r₁,(YF ((S.sort (· ≤ ·)).map d) (fun z=>A z a b) y*ZE b (YF ((Sᶜ.sort (· ≤ ·)).map d) v) (y+YG d S))^2 ≤
    h6^2*∫ y in Zn r₁,(ZE b (YF ((Sᶜ.sort (· ≤ ·)).map d) v) (y+YG d S))^2:=by
    rw[← integral_const_mul];refine setIntegral_mono_on k4 (g4.1.const_mul (h6^2)) (Zw r₁) fun y hy=>?_
    rw[mul_pow]
    have g5:(YF ((S.sort (· ≤ ·)).map d) (fun z=>A z a b) y)^2<=h6^2:=by rw[← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (h5 a b S y hy) 2
    exact mul_le_mul_of_nonneg_right g5 (sq_nonneg _)
   have h2:∫ z in Zn r₂,(ZE b (YF ((Sᶜ.sort (· ≤ ·)).map d) v) z)^2 ≤
    ∫ z in Zn r₂,∑ c:Fin (n+1),(ZE c (YF ((Sᶜ.sort (· ≤ ·)).map d) v) z)^2 :=
    setIntegral_mono_on h0 k3.1 (Zw r₂) fun z _ => Finset.single_le_sum (f:=fun c=>(ZE c (YF ((Sᶜ.sort (· ≤ ·)).map d) v) z)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
   exact h1.trans (mul_le_mul_of_nonneg_left (g4.2.trans h2) (sq_nonneg _))
  have q1:=sqrt_le_sqrt k9;rw[sqrt_mul (sq_nonneg _),sqrt_sq h9] at q1;exact q1.trans (mul_le_mul_of_nonneg_left k3.2 h9)
 have k1:∀ a,CO (F a) (Zn r₁):=fun a=>(continuousOn_finsetSum Finset.univ fun b _ => continuousOn_finsetSum m fun S hS=>(s a b S hS).1).neg
 refine⟨k1,fun a=>?_⟩
 let w:Finset (Fin (n+1) × Finset (Fin m1)):=Finset.univ ×ˢ m;let x:Fin (n+1) × Finset (Fin m1)->ES (Fin (n+1))->Z:=fun p y=>YF ((p.2.sort (· ≤ ·)).map d) (fun z=>A z a p.1) y*ZE p.1 (YF ((p.2ᶜ.sort (· ≤ ·)).map d) v) (y+YG d p.2)
 have k8:∀ y,(F a y)^2=(∑ p∈w,x p y)^2:=fun y=>by dsimp[F,w,x];rw[neg_sq,Finset.sum_product]
 have k5:∀ p∈w,Integrable (fun y=>(x p y)^2) (volume.restrict (Zn r₁)):=fun p hp=>(s a p.1 p.2 (Finset.mem_product.1 hp).2).2.1
 have g0:∀ p∈w,AEStronglyMeasurable (x p) (volume.restrict (Zn r₁)):=fun p hp=>(s a p.1 p.2 (Finset.mem_product.1 hp).2).1.aestronglyMeasurable (Zw r₁)
 have g6:IntegrableOn (fun y=>(F a y)^2) (Zn r₁) volume:=by
  have k4:IntegrableOn (fun y=>(w.card:Z)*∑ p∈w,(x p y)^2) (Zn r₁) volume:=(integrable_finsetSum w k5).const_mul _
  refine k4.mono' (((k1 a).pow 2).aestronglyMeasurable (Zw r₁)) (Eventually.of_forall fun y=>?_)
  rw[norm_eq_abs,abs_of_nonneg (sq_nonneg _),k8 y];have q2:=Finset.sum_mul_sq_le_sq_mul_sq w (fun _ => (1:Z)) (fun p=>x p y)
  simp only[one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at q2;exact q2
 refine⟨g6,?_⟩
 have g7:∫ y in Zn r₁,(F a y)^2=∫ y in Zn r₁,(∑ p∈w,x p y)^2:=setIntegral_congr_fun (Zw r₁) fun y _ => k8 y
 rw[g7];refine(XQ w k5 g0).trans ?_
 rw[Finset.sum_product];exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun S hS=>(s a b S hS).2.2
lemma Wa {n:ℕ} {R lam0 Lam0 M_A B_A:Z}
 (hR:0 < R) (hlam0:0 < lam0) (hLam0:0 < Lam0) (hMA:0 < M_A) (hBA:0 < B_A)
 {A:ES (Fin (n+1))->Fin (n+1)->Fin (n+1)->Z}
 (hA_symm:∀ y∈Zl R,∀ a b,A y a b=A y b a)
 (hA_smooth:∀ a b,CD ∞ (fun y=>A y a b) (Zl R))
 (hA_ellip:∀ y∈Zl R,∀ ξ:Fin (n+1)->Z,lam0*(∑ a,(ξ a)^2)<=∑ a,∑ b,A y a b*ξ a*ξ b/\∑ a,∑ b,A y a b*ξ a*ξ b<=Lam0*(∑ a,(ξ a)^2))
 (hA_cauchy:∀ a b,∀ w:List (Fin (n+1)),∀ y∈Zl R,
  |ZF w (fun z=>A z a b) y| <= M_A*B_A^w.length*(w.length.factorial:Z)) :
 ∃ Λ₁:Z,0 < Λ₁/\∀(v:ES (Fin (n+1))->Z),CO v (Zo (R/2))->(∀ y∈Zo (R/2),y (Fin.last n)=0->v y=0)->CD ∞ v (Zn R)->(∀(ζ:ES (Fin (n+1))->Z) (δ:Z),0 < δ->CD 1 ζ (Zn R)->(∀ y∈Zn R,((∃ j:Fin n,R - δ <= |y j.castSucc|)\/y (Fin.last n)<=δ\/R - δ<=y (Fin.last n))->ζ y=0)->∫ y in Zn R,∑ a:Fin (n+1),∑ b:Fin (n+1),A y a b*ZE b v y*ZE a ζ y=0)->∃ Kv:Z,0 < Kv/\∀(w_tan:List (Fin n)) (a:Fin (n+1)),IntegrableOn (fun y=>(ZE a (ZF (w_tan.map Fin.castSucc) v) y)^2) (Zn (R/4)) volume/\∫ y in Zn (R/4),(ZE a (ZF (w_tan.map Fin.castSucc) v) y)^2<=(Kv*Λ₁^w_tan.length*(w_tan.length.factorial:Z)/(R/8)^(w_tan.length+1))^2:=by
 let hi:Z:=XV n lam0 Lam0;have k6:0 < hi:=XW n;let sC:Z:=sqrt hi;have u3:0 < sC:=sqrt_pos.2 k6;let Λ₁:Z:=max (24*sC) (max (2*B_A*R) (24*((n+1:ℕ):Z)^2*sC*M_A*B_A*R)+1)
 have k2:0 < Λ₁:=lt_of_lt_of_le (by positivity) (le_max_left _ _)
 have v6:24*sC<=Λ₁:=le_max_left _ _
 have v7:2*B_A*R<=Λ₁:=(le_max_left _ _).trans ((by linarith:max (2*B_A*R) _ ≤ max (2*B_A*R) _ + 1).trans (le_max_right _ _))
 have v8:24*((n+1:ℕ):Z)^2*sC*M_A*B_A*R<=Λ₁:=(le_max_right _ _).trans ((by linarith:max (2*B_A*R) _ ≤ max (2*B_A*R) _ + 1).trans (le_max_right _ _))
 refine⟨Λ₁,k2,fun v hv_cont hv_zero hv_sm hv_weak=>?_⟩
 let u:Z:=3*R/8
 have q:u < R/2:=by dsimp[u];linarith
 have q7:IntegrableOn (fun y=>(v y)^2) (Zn u) volume:=((hv_cont.pow 2).integrableOn_compact (ZC (R/2))).mono_set fun y ⟨ht,hs0,hsr⟩=>⟨fun j=>(ht j).le.trans q.le,hs0.le,hsr.le.trans q.le⟩
 let Kv:Z:=sC*sqrt (∫ y in Zn u,(v y)^2)+1
 have u4:0 < Kv:=by positivity
 have h9:=X7 hR hv_cont hv_zero hv_sm
 have hk:∀(m:ℕ) (ws:Fin m->Fin n × Z) (r ρ:Z),0 < r->r < ρ->ρ<=u →
  (∑ k:Fin m,|(ws k).2|) < (ρ - r)/(2*((m+1:ℕ):Z)) →
  let h7:Fin m->Fin (n+1) × Z:=fun k=>((ws k).1.castSucc,(ws k).2)
  let w:=YF (List.ofFn h7) v
  IntegrableOn (fun y=>∑ a:Fin (n+1),(ZE a w y)^2) (Zn r) volume/\sqrt (∫ y in Zn r,∑ a:Fin (n+1),(ZE a w y)^2)<=Kv*Λ₁^m*(m.factorial:Z)/(ρ - r)^(m+1):=by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
   cases m with
   | zero =>
    intro ws r ρ hr q0 h6 _;dsimp only;have kk:List.ofFn (fun k:Fin 0=>((ws k).1.castSucc,(ws k).2))=[]:=rfl
    rw[kk];simp only[YF,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,zero_add,pow_one];have u5:Zo (n:=n) ρ⊆Zo (R/2):=fun y ⟨ht,hs0,hsr⟩=>⟨fun j=>(ht j).trans (h6.trans q.le),hs0,hsr.trans (h6.trans q.le)⟩
    have hl:Zn (n:=n) ρ⊆Zn R:=fun y ⟨ht,hs0,hsr⟩=>⟨fun j=>(ht j).trans (h6.trans_lt (by dsimp[u];linarith)),hs0,hsr.trans (h6.trans_lt (by dsimp[u];linarith))⟩
    have u9:Zn (n:=n) R⊆Zl R:=fun y ⟨ht,hs0,hsr⟩ i=>by refine Fin.lastCases ?_ (fun j=>ht j) i;rw[abs_of_pos hs0];exact hsr
    have q8:=XY hr q0 (h6.trans_lt (by dsimp[u];linarith)) hlam0 hLam0 hA_symm (fun a b=>(hA_smooth a b).continuousOn) hA_ellip (hv_cont.mono u5) (fun y hy h0=>hv_zero y (u5 hy) h0) ((hv_sm.mono hl).of_le (by simp)) (fun _ => continuousOn_const)
     (fun _ => by
      have kq:(fun _ : ES (Fin (n+1))=>(0:Z)^2)=fun _ => 0:=funext fun _ => by norm_num
      rw[kq];exact integrableOn_zero)
     (fun ζ δ₀ hδ₀ hζ_c1 hζ_supp=>by
      have h0:=X0 hR (g:=fun a y=>∑ b:Fin (n+1),A y a b*ZE b v y) (fun a=>continuousOn_finsetSum Finset.univ fun b _ => ((hA_smooth a b).continuousOn.mono u9).mul (ZM (Zt R) hv_sm b).continuousOn)
       (fun ζ' δ' hδ' hζ'_c1 hζ'_supp=>by
        have:=hv_weak ζ' δ' hδ' hζ'_c1 hζ'_supp;rw[← this]
        exact setIntegral_congr_fun (Zw R) fun y _ => Finset.sum_congr rfl fun a _ => by rw[Finset.sum_mul])
       [] ρ (hr.trans q0) (by simpa using h6.trans_lt (by dsimp[u];linarith)) ζ δ₀ hδ₀ hζ_c1 hζ_supp
      simp only[List.map_nil,YF] at h0
      have kr:∫ y in Zn ρ,∑ a:Fin (n+1),(0:Z)*ZE a ζ y=0:=by simp only[zero_mul,Finset.sum_const_zero,integral_zero]
      rw[kr,← h0]
      exact setIntegral_congr_fun (Zw ρ) fun y _ => Finset.sum_congr rfl fun a _ => by rw[Finset.sum_mul])
    refine⟨q8.1,?_⟩
    have hj:=q8.2;simp only[zero_pow two_ne_zero,Finset.sum_const_zero,integral_zero,add_zero] at hj;have hm:Zn (n:=n) ρ⊆Zn u:=fun y ⟨ht,hs0,hsr⟩=>⟨fun j=>(ht j).trans_le h6,hs0,hsr.trans_le h6⟩
    have hw:∫ y in Zn ρ,(v y)^2<=∫ y in Zn u,(v y)^2:=setIntegral_mono_set q7 (Eventually.of_forall fun _ => sq_nonneg _) hm.eventuallyLE
    have v0:=sqrt_le_sqrt (hj.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by positivity)) k6.le))
    rw[sqrt_mul k6.le,sqrt_mul (by positivity),sqrt_div zero_le_one,sqrt_one,sqrt_sq (sub_pos.2 q0).le] at v0
    have v9:sC*((1/(ρ - r))*sqrt (∫ y in Zn u,(v y)^2))<=Kv/(ρ - r):=by
     have hb:0 < ρ - r:=sub_pos.2 q0
     rw[show sC*((1/(ρ - r))*sqrt (∫ y in Zn u,(v y)^2))=(sC*sqrt (∫ y in Zn u,(v y)^2))/(ρ - r) by ring]
     exact div_le_div_of_nonneg_right (by dsimp[Kv];linarith) hb.le
    exact v0.trans v9
   | succ m =>
    intro ws r ρ hr q0 h6 k1;dsimp only;let m1:ℕ:=m+1;let h7:Fin m1->Fin (n+1) × Z:=fun k=>((ws k).1.castSucc,(ws k).2)
    let w:ES (Fin (n+1))->Z:=YF (List.ofFn h7) v;let d:Z:=r+(ρ - r)/(2*((m1+1:ℕ):Z));let e:Z:=r+(ρ - r)/((m1+1:ℕ):Z);have k0:0 < ρ - r:=sub_pos.2 q0
    have k9:(0:Z) < ((m1:ℕ):Z):=by positivity
    have k5:(0:Z) < ((m1+1:ℕ):Z):=by positivity
    have l:r < d:=by dsimp[d];linarith[div_pos k0 (by positivity:(0:Z) < 2*((m1+1:ℕ):Z))]
    have h4:d < e:=by
     dsimp[d,e]
     have:(ρ - r)/(2*((m1+1:ℕ):Z)) < (ρ - r)/((m1+1:ℕ):Z):=by rw[div_lt_div_iff₀ (by positivity) k5];nlinarith
     linarith
    have k7:e < ρ:=by
     dsimp[e]
     have:(ρ - r)/((m1+1:ℕ):Z) < ρ - r:=div_lt_self k0 (by norm_cast;omega)
     linarith
    have v1:d - r=(ρ - r)/(2*((m1+1:ℕ):Z)):=by dsimp[d];ring
    have k3:e - d=(ρ - r)/(2*((m1+1:ℕ):Z)):=by dsimp[d,e];ring
    have g1:ρ - e=(ρ - r)*(((m1:ℕ):Z)/((m1+1:ℕ):Z)):=by dsimp[e];push_cast at k5 ⊢;field_simp[k5.ne'];ring
    have g4:((List.ofFn ws).map fun p => |p.2|).sum=∑ k:Fin m1,|(ws k).2| := by rw[List.map_ofFn,List.sum_ofFn];rfl
    have g5:List.ofFn h7=(List.ofFn ws).map fun p=>(p.1.castSucc,p.2):=by rw[List.map_ofFn];rfl
    have g6:d+((List.ofFn ws).map fun p => |p.2|).sum<=R/2:=by rw[g4];linarith[h6,q]
    have u6:(ρ - r)/((m1+1:ℕ):Z)<=(ρ - r)/2:=div_le_div_of_nonneg_left k0.le (by norm_num) (by exact_mod_cast (show 2<=m1+1 by omega))
    have g7:e+∑ k:Fin m1,|(ws k).2| <= R/2:=by
     have h1:e+(e - d)<=ρ:=by dsimp[d,e];linarith[u6]
     linarith[k3,k1,h6,q]
    have q3:d+((List.ofFn ws).map fun p => |p.2|).sum < R:=by linarith
    have q1:((m1+1:ℕ):Z)/((m1:ℕ):Z)<=2:=by
     rw[div_le_iff₀ k9];push_cast;have:(1:Z)<=(m1:Z):=by norm_cast;omega
     linarith
    have g0:(((m1+1:ℕ):Z)/((m1:ℕ):Z))^m1<=3:=by
     rw[show ((m1+1:ℕ):Z)/((m1:ℕ):Z)=1+1/((m1:ℕ):Z) by push_cast;field_simp[k9.ne']]
     calc (1+1/((m1:ℕ):Z))^m1
      _ ≤ (exp (1/((m1:ℕ):Z)))^m1:=pow_le_pow_left₀ (by positivity) (by linarith[add_one_le_exp (1/((m1:ℕ):Z))]) m1
      _ = exp (((m1:ℕ):Z)*(1/((m1:ℕ):Z))):=by rw[← exp_nat_mul]
      _ = exp 1:=by congr 1;field_simp[k9.ne']
      _ ≤ 3:=by linarith[exp_one_lt_d9]
    let h8:Finset (Finset (Fin m1)):=Finset.univ.erase ∅
    have hn:∀ S:Finset (Fin m1),S∈h8 →
     let k:=Sᶜ.card
     IntegrableOn (fun y=>∑ a:Fin (n+1),(ZE a (YF ((Sᶜ.sort (· ≤ ·)).map h7) v) y)^2) (Zn e) volume ∧
     sqrt (∫ y in Zn e,∑ a:Fin (n+1),(ZE a (YF ((Sᶜ.sort (· ≤ ·)).map h7) v) y)^2)<=Kv*Λ₁^k*(k.factorial:Z)/(ρ - e)^(k+1):=by
     intro S hS;dsimp only;let k:=Sᶜ.card
     have kf:k < m1:=by
      have ks:S.Nonempty:=Finset.nonempty_iff_ne_empty.2 (Finset.mem_erase.1 hS).1;have kx:1<=S.card:=Finset.one_le_card.2 ks
      have hc:Sᶜ.card=m1 - S.card:=by rw[Finset.card_compl,Fintype.card_fin]
      omega
     have hd:(Sᶜ.sort (· ≤ ·)).length=k:=Finset.length_sort (· ≤ ·);let g2:Fin k->Fin n × Z:=fun r=>ws ((Sᶜ.sort (· ≤ ·)).get (r.cast hd.symm))
     have ho:List.ofFn (fun r:Fin k=>((g2 r).1.castSucc,(g2 r).2)) =
      (Sᶜ.sort (· ≤ ·)).map h7:=by
      refine List.ext_get (by simp[hd]) fun i hi1 hi2=>?_
      simp[g2,h7]
     have v2:∑ r:Fin k,|(g2 r).2| <= ∑ j:Fin m1,|(ws j).2| := by
      have h1:∑ r:Fin k,|(g2 r).2| = ∑ j∈Sᶜ,|(ws j).2| := by
       rw[← XS Sᶜ (fun j => |(ws j).2|)]
       rw[← List.sum_ofFn (f:=fun r:Fin k => |(g2 r).2|)]
       congr 1
       refine List.ext_get (by simp[hd]) fun i hi1 hi2=>?_
       simp[g2]
      rw[h1];exact Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
     have he:∑ r:Fin k,|(g2 r).2| < (ρ - e)/(2*((k+1:ℕ):Z)):=by
      have kl:((k+1:ℕ):Z)<=((m1:ℕ):Z):=by exact_mod_cast (show k+1<=m1 by omega)
      have hx:(ρ - r)/(2*((m1+1:ℕ):Z))<=(ρ - e)/(2*((k+1:ℕ):Z)):=by
       rw[g1]
       rw[div_le_div_iff₀ (by positivity) (by positivity)]
       have h1:(ρ - r)*(2*((k+1:ℕ):Z))<=(ρ - r)*(2*((m1:ℕ):Z)):=mul_le_mul_of_nonneg_left (by linarith) k0.le
       have h2:(ρ - r)*(((m1:ℕ):Z)/((m1+1:ℕ):Z))*(2*((m1+1:ℕ):Z))=(ρ - r)*(2*((m1:ℕ):Z)):=by field_simp[k5.ne']
       linarith
      exact(v2.trans_lt k1).trans_le hx
     have km:=ih k kf g2 e ρ (hr.trans (l.trans h4)) k7 h6 he;simpa[ho] using km
    let F:Fin (n+1)->ES (Fin (n+1))->Z:=fun a y=>-∑ b:Fin (n+1),∑ S∈h8,YF ((S.sort (· ≤ ·)).map h7) (fun z=>A z a b) y*ZE b (YF ((Sᶜ.sort (· ≤ ·)).map h7) v) (y+YG h7 S)
    rcases X8 hMA hBA (by linarith[h6,q]:e < R) hA_smooth hA_cauchy ws (by rw[k3];exact k1) with⟨hshift_props,hA_dq_bound⟩
    rcases X9 hMA hBA (hr.trans l) h4 (by linarith[h6,q]:e < R) hA_smooth ws (by rw[← g4];exact q3) h9 g7 hshift_props hA_dq_bound hn with⟨hF_cont,hF_L2⟩
    have u7:CD ∞ w (Zn d):=by dsimp[w];rw[g5];exact(h9 (List.ofFn ws) d (hr.trans l) g6).2.2
    have hp:∀(ζ:ES (Fin (n+1))->Z) (δ₀:Z),0 < δ₀->CD 1 ζ (Zn d)->(∀ y∈Zn d,((∃ j:Fin n,d - δ₀ <= |y j.castSucc|)\/y (Fin.last n)<=δ₀\/d - δ₀<=y (Fin.last n))->ζ y=0) →
     ∫ y in Zn d,∑ a:Fin (n+1),∑ b:Fin (n+1),A y a b*ZE b w y*ZE a ζ y=∫ y in Zn d,∑ a:Fin (n+1),F a y*ZE a ζ y:=fun ζ δ₀ hδ₀ hζ_c1 hζ_supp =>
     X4 hR (hr.trans l) h4 (by linarith[h6,q]) hA_smooth hv_sm hv_weak ws (by rwa[k3]) (by linarith[k3,k1,k7,h6,q]) hshift_props u7 hF_cont ζ δ₀ hδ₀ hζ_c1 hζ_supp
    have g3:=h9 (List.ofFn ws) d (hr.trans l) g6;rw[← g5] at g3
    have q8:=XY hr l (by linarith[h6,q]:d < R) hlam0 hLam0 hA_symm (fun a b=>(hA_smooth a b).continuousOn) hA_ellip g3.1 g3.2.1 (g3.2.2.of_le (by simp)) hF_cont (fun a=>(hF_L2 a).1) hp
    refine⟨q8.1,?_⟩
    let h5:Fin m->Fin n × Z:=fun k=>ws k.succ
    let k8:Fin m->Fin (n+1) × Z:=fun k=>((h5 k).1.castSucc,(h5 k).2)
    let k4:ES (Fin (n+1))->Z:=YF (List.ofFn k8) v
    have hf:w=YE (ws 0).1.castSucc (ws 0).2 k4:=by dsimp[w,k4,h7,k8,h5];rw[List.ofFn_succ];rfl
    have q9:∑ k:Fin m,|(h5 k).2| < (ρ - e)/(2*((m+1:ℕ):Z)):=by
     have v9:∑ k:Fin m,|(h5 k).2| <= ∑ k:Fin m1,|(ws k).2| := by rw[Fin.sum_univ_succ];linarith[abs_nonneg (ws 0).2]
     have hx:(ρ - r)/(2*((m1+1:ℕ):Z))<=(ρ - e)/(2*((m+1:ℕ):Z)):=by
      rw[g1];have kg:(m+1:ℕ)=m1:=rfl
      rw[kg,div_le_div_iff₀ (by positivity) (by positivity)]
      have kw:(ρ - r)*(((m1:ℕ):Z)/((m1+1:ℕ):Z))*(2*((m1+1:ℕ):Z))=(ρ - r)*(2*((m1:ℕ):Z)):=by field_simp[k5.ne']
      linarith
     exact(v9.trans_lt k1).trans_le hx
    have g9:=ih m (Nat.lt_succ_self m) h5 e ρ (hr.trans (l.trans h4)) k7 h6 q9
    have q2:CD ∞ k4 (Zn e):=by
     have hz:List.ofFn k8=(List.ofFn h5).map fun p=>(p.1.castSucc,p.2):=by rw[List.map_ofFn];rfl
     have v3:((List.ofFn h5).map fun p => |p.2|).sum=∑ k:Fin m,|(h5 k).2| := by rw[List.map_ofFn,List.sum_ofFn];rfl
     dsimp[k4];rw[hz]
     exact(h9 (List.ofFn h5) e (hr.trans (l.trans h4))
      (by
       have hg:∑ k:Fin m,|(h5 k).2| <= ∑ k:Fin m1,|(ws k).2| := by rw[Fin.sum_univ_succ];linarith[abs_nonneg (ws 0).2]
       rw[v3];linarith[hg,g7])).2.2
    have u0:IntegrableOn (fun y=>(ZE (ws 0).1.castSucc k4 y)^2) (Zn e) volume :=
     g9.1.mono' (((ZM (Zt e) q2 (ws 0).1.castSucc).continuousOn.pow 2).aestronglyMeasurable
      (Zw e)) (Eventually.of_forall fun y=>by rw[norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact Finset.single_le_sum (f:=fun a=>(ZE a k4 y)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
    have kh : |(ws 0).2| < e - d:=by
     rw[k3]
     have kt : |(ws 0).2| <= ∑ k:Fin m1,|(ws k).2| := Finset.single_le_sum (f:=fun k => |(ws k).2|) (fun _ _ => abs_nonneg _) (Finset.mem_univ 0)
     exact kt.trans_lt k1
    have ka:=XZ (hr.trans l) h4 kh (ws 0).1 (q2.of_le (by simp)) u0
    have kb:sqrt (∫ y in Zn d,(w y)^2)<=Kv*Λ₁^m*(m.factorial:Z)/(ρ - e)^m1:=by
     rw[hf]
     have q4:∫ y in Zn e,(ZE (ws 0).1.castSucc k4 y)^2 ≤
      ∫ y in Zn e,∑ a:Fin (n+1),(ZE a k4 y)^2 :=
      setIntegral_mono_on u0 g9.1 (Zw e) fun y _ => Finset.single_le_sum (f:=fun a=>(ZE a k4 y)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
     exact(sqrt_le_sqrt (ka.2.trans q4)).trans g9.2
    have u8:sqrt (∫ y in Zn d,∑ a:Fin (n+1),(F a y)^2) ≤
     ∑ a:Fin (n+1),sqrt (∫ y in Zn d,(F a y)^2):=by
     rw[integral_finsetSum Finset.univ fun a _ => (hF_L2 a).1]
     have kn:∀ s:Finset (Fin (n+1)),sqrt (∑ a∈s,∫ y in Zn d,(F a y)^2) ≤
      ∑ a∈s,sqrt (∫ y in Zn d,(F a y)^2):=fun s=>by
      induction s using Finset.induction_on with
      | empty=>simp
      | @insert a s ha ihs =>
       rw[Finset.sum_insert ha,Finset.sum_insert ha];exact(XU (setIntegral_nonneg (Zw d) fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => setIntegral_nonneg (Zw d) fun _ _ => sq_nonneg _)).trans (add_le_add le_rfl ihs)
     exact kn Finset.univ
    have v4:sqrt (∫ y in Zn r,∑ a:Fin (n+1),(ZE a w y)^2) ≤
     sC*(1/(d - r))*sqrt (∫ y in Zn d,(w y)^2)+sC*∑ a:Fin (n+1),sqrt (∫ y in Zn d,(F a y)^2):=by
     have h1:=sqrt_le_sqrt q8.2;rw[sqrt_mul k6.le] at h1
     have h2:=XU (x:=(1/(d - r)^2)*∫ y in Zn d,(w y)^2) (y:=∫ y in Zn d,∑ a:Fin (n+1),(F a y)^2) (mul_nonneg (by positivity) (setIntegral_nonneg (Zw d) fun _ _ => sq_nonneg _)) (setIntegral_nonneg (Zw d) fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
     rw[sqrt_mul (by positivity),sqrt_div zero_le_one,sqrt_one,sqrt_sq (sub_pos.2 l).le] at h2
     have h3:=mul_le_mul_of_nonneg_left (h2.trans (add_le_add le_rfl u8)) u3.le;linarith
    let Target:Z:=Kv*Λ₁^m1*(m1.factorial:Z)/(ρ - r)^(m1+1)
    have g8:0 < Target:=by positivity
    have hq:sC*(1/(d - r))*sqrt (∫ y in Zn d,(w y)^2)<=Target/2:=by
     have h1:=mul_le_mul_of_nonneg_left kb (by have:=sub_pos.2 l;positivity:0<=sC*(1/(d - r)))
     refine h1.trans ?_
     rw[v1,g1,mul_pow (ρ - r),div_pow ((m1:ℕ):Z)]
     have ko:(m1.factorial:Z)=((m1:ℕ):Z)*(m.factorial:Z):=by rw[show m1=m+1 from rfl,Nat.factorial_succ,Nat.cast_mul]
     have kp:sC*(1/((ρ - r)/(2*((m1+1:ℕ):Z)))) *
      (Kv*Λ₁^m*(m.factorial:Z)/((ρ - r)^m1*(((m1:ℕ):Z)^m1/((m1+1:ℕ):Z)^m1))) =
      (2*sC/Λ₁)*(((m1+1:ℕ):Z)/((m1:ℕ):Z))*((((m1+1:ℕ):Z)/((m1:ℕ):Z))^m1)*Target:=by
      dsimp[Target];rw[ko,show Λ₁^m1=Λ₁*Λ₁^m from pow_succ' Λ₁ m,pow_succ' (ρ - r) m1,div_pow];field_simp[k0.ne',k9.ne',k5.ne',k2.ne',pow_ne_zero m1 k0.ne',pow_ne_zero m1 k9.ne',pow_ne_zero m1 k5.ne']
     rw[kp]
     have hc:(2*sC/Λ₁)*(((m1+1:ℕ):Z)/((m1:ℕ):Z)) *
      ((((m1+1:ℕ):Z)/((m1:ℕ):Z))^m1)<=1/2:=by
      have ku:(((m1+1:ℕ):Z)/((m1:ℕ):Z))*((((m1+1:ℕ):Z)/((m1:ℕ):Z))^m1)<=6:=by
       calc (((m1+1:ℕ):Z)/((m1:ℕ):Z))*((((m1+1:ℕ):Z)/((m1:ℕ):Z))^m1)
        _ ≤ 2*3:=mul_le_mul q1 g0 (by positivity) (by norm_num)
        _ = 6:=by norm_num
      calc (2*sC/Λ₁)*(((m1+1:ℕ):Z)/((m1:ℕ):Z))*((((m1+1:ℕ):Z)/((m1:ℕ):Z))^m1)
       _ = (2*sC/Λ₁)*((((m1+1:ℕ):Z)/((m1:ℕ):Z))*((((m1+1:ℕ):Z)/((m1:ℕ):Z))^m1)):=by ring
       _ ≤ (2*sC/Λ₁)*6:=mul_le_mul_of_nonneg_left ku (by positivity)
       _ = 12*sC/Λ₁:=by ring
       _ ≤ 1/2:=by rw[div_le_div_iff₀ k2 (by norm_num:(0:Z) < 2)];linarith[v6]
     have ky:=mul_le_mul_of_nonneg_right hc g8.le;linarith
    have hs:sC*∑ a:Fin (n+1),sqrt (∫ y in Zn d,(F a y)^2)<=Target/2:=by
     have ki:∑ a:Fin (n+1),sqrt (∫ y in Zn d,(F a y)^2) ≤
      ((n+1:ℕ):Z)^2*∑ S∈h8,(M_A*B_A^S.card*(S.card.factorial:Z))*(Kv*Λ₁^Sᶜ.card*(Sᶜ.card.factorial:Z)/(ρ - e)^(Sᶜ.card+1)):=by
      calc ∑ a:Fin (n+1),sqrt (∫ y in Zn d,(F a y)^2)
       _ ≤ ∑ _a:Fin (n+1),∑ _b:Fin (n+1),∑ S∈h8,
        (M_A*B_A^S.card*(S.card.factorial:Z))*(Kv*Λ₁^Sᶜ.card*(Sᶜ.card.factorial:Z)/(ρ - e)^(Sᶜ.card+1)) :=
        Finset.sum_le_sum fun a _ => (hF_L2 a).2
       _ = ((n+1:ℕ):Z)^2*∑ S∈h8,_ := by simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
     have hh:∑ S∈h8,(M_A*B_A^S.card*(S.card.factorial:Z))*(Kv*Λ₁^Sᶜ.card*(Sᶜ.card.factorial:Z)/(ρ - e)^(Sᶜ.card+1)) ≤
      12*M_A*(B_A*R/Λ₁)*Target :=
      X6 (Nat.succ_pos m) hMA hBA hR k2 u4 hr q0 (by linarith[h6,q]) g1 v7 q1 g0
     calc sC*∑ a:Fin (n+1),sqrt (∫ y in Zn d,(F a y)^2)
      _ ≤ sC*(((n+1:ℕ):Z)^2*(12*M_A*(B_A*R/Λ₁)*Target)):=mul_le_mul_of_nonneg_left (ki.trans (mul_le_mul_of_nonneg_left hh (by positivity))) u3.le
      _ = (12*((n+1:ℕ):Z)^2*sC*M_A*B_A*R/Λ₁)*Target:=by ring
      _ ≤ (1/2)*Target:=mul_le_mul_of_nonneg_right (by rw[div_le_div_iff₀ k2 (by norm_num:(0:Z) < 2)];linarith[v8]) g8.le
      _ = Target/2:=by ring
    exact v4.trans (by linarith[hq,hs])
 refine⟨Kv,u4,fun w_tan a=>?_⟩
 let kv:Z:=(Kv*Λ₁^w_tan.length*(w_tan.length.factorial:Z)/(R/8)^(w_tan.length+1))^2;have hu:0<=kv:=sq_nonneg _
 have u1:0 < (R/8)/(2*((w_tan.length+1:ℕ):Z)):=by positivity
 have u2:(R/8)/(2*((w_tan.length+1:ℕ):Z))<=R/16:=by
  rw[div_le_div_iff₀ (by positivity) (by norm_num:(0:Z) < 16)]
  have:(1:Z)<=((w_tan.length+1:ℕ):Z):=by norm_cast;omega
  nlinarith
 have kc:=X5 hR hu hv_sm a w_tan [] ((R/8)/(2*((w_tan.length+1:ℕ):Z))) u1 u2
  fun ws _ hsum=>by
   have kd:=hk w_tan.length ws (R/4) u (by positivity) (by dsimp[u];linarith) le_rfl (by rw[show u - R/4=R/8 by dsimp[u];ring];exact hsum)
   have ke:CD ∞ (YF (List.ofFn (fun r=>((ws r).1.castSucc,(ws r).2))) v) (Zn (R/4)):=by
    have hz:List.ofFn (fun r=>((ws r).1.castSucc,(ws r).2))=(List.ofFn ws).map fun p=>(p.1.castSucc,p.2):=by rw[List.map_ofFn];rfl
    have hv:((List.ofFn ws).map fun p => |p.2|).sum=∑ r:Fin w_tan.length,|(ws r).2| := by rw[List.map_ofFn,List.sum_ofFn];rfl
    rw[hz]
    exact(h9 (List.ofFn ws) (R/4) (by positivity) (by rw[hv];linarith)).2.2
   have v5:IntegrableOn (fun y=>(ZE a (YF (List.ofFn (fun r=>((ws r).1.castSucc,(ws r).2))) v) y)^2)
    (Zn (R/4)) volume :=
    kd.1.mono' (((ZM (Zt (R/4)) ke a).continuousOn.pow 2).aestronglyMeasurable
     (Zw (R/4))) (Eventually.of_forall fun y=>by rw[norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact Finset.single_le_sum (f:=fun c=>(ZE c (YF (List.ofFn (fun r=>((ws r).1.castSucc,(ws r).2))) v) y)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a))
   refine⟨v5,?_⟩
   have q4:∫ y in Zn (R/4),(ZE a (YF (List.ofFn (fun r=>((ws r).1.castSucc,(ws r).2))) v) y)^2 ≤
    ∫ y in Zn (R/4),∑ c:Fin (n+1),(ZE c (YF (List.ofFn (fun r=>((ws r).1.castSucc,(ws r).2))) v) y)^2 :=
    setIntegral_mono_on v5 kd.1 (Zw (R/4)) fun y _ => Finset.single_le_sum (f:=fun c=>(ZE c (YF (List.ofFn (fun r=>((ws r).1.castSucc,(ws r).2))) v) y)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
   have v0:=pow_le_pow_left₀ (sqrt_nonneg _) kd.2 2
   rw[sq_sqrt (setIntegral_nonneg (Zw (R/4)) fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    show u - R/4=R/8 by dsimp[u];ring] at v0
   exact q4.trans v0
 simpa using kc
lemma Wb {m:ℕ} {U:Set (ES (Fin m))} (j:IsOpen U) :
 ∀ {k:ℕ} (w:Fin k->Fin m) {f g:ES (Fin m)->Z},CD ∞ f U->CD ∞ g U->∀ x∈U,ZF (List.ofFn w) (fun y=>f y*g y) x=∑ S:Finset (Fin k),ZF ((S.sort (· ≤ ·)).map w) f x*ZF ((Sᶜ.sort (· ≤ ·)).map w) g x:=by
 intro k
 induction k with
 | zero =>
  intro w f g _ _ x _
  have s:(Finset.univ:Finset (Finset (Fin 0)))={∅}:=by ext S;simp[Finset.eq_empty_of_isEmpty]
  rw[s,Finset.sum_singleton];have h4:(∅:Finset (Fin 0))ᶜ=∅:=Finset.eq_empty_of_isEmpty _;simp[ZF,h4]
 | succ k ih =>
  intro w f g hf hg x q;let i:=w 0;let w':Fin k->Fin m:=fun r=>w r.succ
  rw[List.ofFn_succ,ZF];rw[ZO j (fun y hy=>ih w' hf hg y hy) q i]
  have n:∀ S:Finset (Fin k),
   DA (fun y=>ZF ((S.sort (· ≤ ·)).map w') f y*ZF ((Sᶜ.sort (· ≤ ·)).map w') g y) x:=fun S =>
   ((ZN j hf _).differentiableOn (by simp)).differentiableAt (j.mem_nhds q) |>.mul (((ZN j hg _).differentiableOn (by simp)).differentiableAt (j.mem_nhds q))
  rw[ZL Finset.univ (fun S _ => n S) i]
  have u:∀ S:Finset (Fin k),
   ZE i (fun y=>ZF ((S.sort (· ≤ ·)).map w') f y *
    ZF ((Sᶜ.sort (· ≤ ·)).map w') g y) x =
    ZF ((S.sort (· ≤ ·)).map w') f x*ZE i (ZF ((Sᶜ.sort (· ≤ ·)).map w') g) x +
    ZE i (ZF ((S.sort (· ≤ ·)).map w') f) x*ZF ((Sᶜ.sort (· ≤ ·)).map w') g x:=fun S=>by
   rw[ZK (((ZN j hf _).differentiableOn (by simp)).differentiableAt (j.mem_nhds q)) (((ZN j hg _).differentiableOn (by simp)).differentiableAt (j.mem_nhds q)) i]
   ring
  simp_rw [u,Finset.sum_add_distrib]
  let succEmb:Fin k ↪ Fin (k+1):=⟨Fin.succ,Fin.succ_injective k⟩
  have a:∀ S:Finset (Fin k),
   (S.map succEmb).sort (· ≤ ·)=(S.sort (· ≤ ·)).map Fin.succ:=fun S =>
   (Finset.map_sort succEmb S (· ≤ ·) (· ≤ ·) (fun _ _ _ _ => Fin.succ_le_succ_iff.symm)).symm
  have c:∀ S:Finset (Fin k),
   (insert (0:Fin (k+1)) (S.map succEmb)).sort (· ≤ ·)=0 :: (S.sort (· ≤ ·)).map Fin.succ:=fun S=>by
   have p:(0:Fin (k+1)) ∉ S.map succEmb:=by simp[succEmb]
   rw[← Finset.cons_eq_insert _ _ p,Finset.sort_cons (· ≤ ·) (fun b _ => Fin.zero_le b) p,a S]
  have e:∀ S:Finset (Fin k),(S.map succEmb)ᶜ=insert (0:Fin (k+1)) (Sᶜ.map succEmb):=fun S=>by ext z;refine Fin.cases ?_ (fun r=>?_) z <;> simp[succEmb]
  have d:∀ S:Finset (Fin k),(insert (0:Fin (k+1)) (S.map succEmb))ᶜ=Sᶜ.map succEmb:=fun S=>by ext z;refine Fin.cases ?_ (fun r=>?_) z <;> simp[succEmb]
  have v:(Finset.univ:Finset (Finset (Fin (k+1))))=(Finset.univ.image (fun S:Finset (Fin k)=>S.map succEmb)) ∪
   (Finset.univ.image (fun S:Finset (Fin k)=>insert 0 (S.map succEmb))):=by
   ext T;simp only[Finset.mem_univ,Finset.mem_union,Finset.mem_image,true_and,true_iff];let S:Finset (Fin k):=Finset.univ.filter fun r:Fin k=>r.succ∈T
   by_cases h0:(0:Fin (k+1))∈T
   · right;refine⟨S,?_⟩;ext z;refine Fin.cases ?_ (fun r=>?_) z <;> simp[S,succEmb,h0]
   · left;refine⟨S,?_⟩;ext z;refine Fin.cases ?_ (fun r=>?_) z <;> simp[S,succEmb,h0]
  have h1:Disjoint (Finset.univ.image (fun S:Finset (Fin k)=>S.map succEmb))
   (Finset.univ.image (fun S:Finset (Fin k)=>insert (0:Fin (k+1)) (S.map succEmb))):=by
   rw[Finset.disjoint_left];intro T h8 h9;rcases Finset.mem_image.1 h8 with⟨S1,_,rfl⟩;rcases Finset.mem_image.1 h9 with⟨S2,_,l⟩;have h5:(0:Fin (k+1))∈S1.map succEmb:=l ▸ Finset.mem_insert_self 0 _;simp[succEmb] at h5
  have h2:Function.Injective (fun S:Finset (Fin k)=>S.map succEmb):=fun S1 S2 l=>by ext r;simpa[succEmb] using congrArg (fun T=>r.succ∈T) l
  have h3:Function.Injective (fun S:Finset (Fin k)=>insert (0:Fin (k+1)) (S.map succEmb)):=fun S1 S2 l=>by ext r;simpa[succEmb] using congrArg (fun T=>r.succ∈T) l
  symm;rw[v,Finset.sum_union h1,Finset.sum_image (fun _ _ _ _ h=>h2 h),Finset.sum_image (fun _ _ _ _ h=>h3 h)]
  congr 1
  · refine Finset.sum_congr rfl fun S _ => ?_
    rw[e,a,c];simp only[List.map_cons,List.map_map,ZF];rfl
  · refine Finset.sum_congr rfl fun S _ => ?_
    rw[d,c,a];simp only[List.map_cons,List.map_map,ZF];rfl
lemma Wc {n:ℕ} {R:Z} (hR:0 < R)
 {A:ES (Fin (n+1))->Fin (n+1)->Fin (n+1)->Z}
 (hA_smooth:∀ a b,CD ∞ (fun y=>A y a b) (Zl R))
 {v:ES (Fin (n+1))->Z} (u:CD ∞ v (Zn R))
 (u2:∀(f:ES (Fin (n+1))->Z) (δ:Z),0 < δ->CD 1 f (Zn R)->(∀ y∈Zn R,((∃ j:Fin n,R - δ <= |y j.castSucc|)\/y (Fin.last n)<=δ\/R - δ<=y (Fin.last n))->f y=0)->∫ y in Zn R,∑ a:Fin (n+1),∑ b:Fin (n+1),A y a b*ZE b v y*ZE a f y=0) :
 ∀ y∈Zn (n:=n) R,∑ a:Fin (n+1),∑ b:Fin (n+1),(ZE a (fun z=>A z a b) y*ZE b v y+A y a b*ZE a (ZE b v) y)=0:=by
 let G:ES (Fin (n+1))->Z:=fun y=>∑ a:Fin (n+1),∑ b:Fin (n+1),(ZE a (fun z=>A z a b) y*ZE b v y+A y a b*ZE a (ZE b v) y)
 have g3:Zn (n:=n) R⊆Zl R:=fun y ⟨ht,hs0,hsr⟩ i=>by refine Fin.lastCases ?_ (fun j=>ht j) i;rw[abs_of_pos hs0];exact hsr
 have d:∀ a b,CD ∞ (fun y=>A y a b) (Zn R):=fun a b=>(hA_smooth a b).mono g3
 have k8:CO G (Zn R):=continuousOn_finset_sum Finset.univ fun a _ => continuousOn_finset_sum Finset.univ fun b _ => ((ZM (Zt R) (d a b) a).continuousOn.mul (ZM (Zt R) u b).continuousOn).add ((d a b).continuousOn.mul (ZM (Zt R) (ZM (Zt R) u b) a).continuousOn)
 intro c hh
 by_contra hne
 let s:Z:=if 0 < G c then 1 else -1
 have q8:0 < s*G c:=by
  dsimp[s];split_ifs with h
  · linarith
  · have:G c < 0:=lt_of_le_of_ne (not_lt.1 h) hne;linarith
 have g4:IsOpen ({y∈Zn R | s*G c/2 < s*G y}):=(continuousOn_const.mul k8).isOpen_inter_preimage (Zt R) (isOpen_lt continuous_const continuous_id)
 have g5:c∈{y∈Zn R | s*G c/2 < s*G y}:=⟨hh,by linarith⟩
 rcases Metric.isOpen_iff.1 g4 c g5 with⟨q6,q0,k0⟩;let h5:Z:=q6/(4*sqrt ((n+1:ℕ):Z)+4)
 have hv:0 < h5:=by positivity
 have h8:∀ y:ES (Fin (n+1)),y - c∈Zm (2*h5)->y∈Metric.ball c q6:=by
  intro y l
  have h1:y - c∈Zl (q6/sqrt ((n+1:ℕ):Z)):=fun i=>(l i).trans_lt (by
   dsimp[h5]
   have hk:0 < sqrt ((n+1:ℕ):Z):=sqrt_pos.2 (by positivity)
   rw[mul_div_assoc',div_lt_div_iff₀ (by positivity) hk];nlinarith[q0,hk])
  have h2:=ZD (Nat.succ_pos n) h1;rwa[Metric.mem_ball,dist_zero_right,← dist_eq_norm,← Metric.mem_ball] at h2
 have q2:∃ δ_b:Z,0 < δ_b/\δ_b<=2*h5/\∀ y:ES (Fin (n+1)),y - c∈Zm δ_b →
  (∀ j:Fin n,|y j.castSucc| <= R - δ_b)/\δ_b<=y (Fin.last n)/\y (Fin.last n)<=R - δ_b:=by
  let k1:Set (ES (Fin (n+1))):=(fun z=>c+z) '' Zm (2*h5)
  have k5:k1⊆Zn R:=by rintro _ ⟨z,hz,rfl⟩;exact(k0 (h8 (c+z) (by simpa using hz))).1
  have k3:IK k1:=(ZB (2*h5)).image (continuous_const.add continuous_id)
  have g0:k1.Nonempty:=⟨c,⟨0,fun i=>by simpa using (by positivity:(0:Z)<=2*h5),add_zero c⟩⟩
  have u3:∃ δ₁ > 0,∀ y∈k1,δ₁<=y (Fin.last n):=by rcases k3.exists_isMinOn g0 (EuclideanSpace.proj (Fin.last n)).continuous.continuousOn with⟨ym,q1,v3⟩;exact⟨ym (Fin.last n),(k5 q1).2.1,fun y l=>v3 l⟩
  have u4:∃ δ₂ > 0,∀ y∈k1,y (Fin.last n)<=R - δ₂:=by
   rcases k3.exists_isMaxOn g0 (EuclideanSpace.proj (Fin.last n)).continuous.continuousOn with⟨ym,q1,v4⟩
   exact⟨R - ym (Fin.last n),sub_pos.2 (k5 q1).2.2,fun y l=>by have v3:y (Fin.last n)<=ym (Fin.last n):=v4 l;linarith⟩
  have q3:∀ j:Fin n,∃ δj > 0,∀ y∈k1,|y j.castSucc| <= R - δj:=fun j=>by
   rcases k3.exists_isMaxOn g0 (EuclideanSpace.proj j.castSucc).continuous.abs.continuousOn with⟨ym,q1,v4⟩
   exact⟨R - |ym j.castSucc|,sub_pos.2 ((k5 q1).1 j),fun y l=>by
    have v3 : |y j.castSucc| <= |ym j.castSucc| := v4 l
    linarith⟩
  rcases u3 with⟨δ₁,v5,h1⟩;rcases u4 with⟨δ₂,v6,h2⟩;choose q7 hu h3 using q3
  let p:Z:=if h:n=0 then R/2 else Finset.univ.inf' (by rw[Finset.univ_nonempty_iff];exact⟨⟨0,Nat.pos_of_ne_zero h⟩⟩) q7
  have k7:0 < p:=by
   dsimp[p];split_ifs with h
   · positivity
   · exact(Finset.lt_inf'_iff _).2 fun j _ => hu j
  let δ_b:Z:=min (2*h5) (min δ₁ (min δ₂ p))
  refine⟨δ_b,lt_min (by positivity) (lt_min v5 (lt_min v6 k7)),min_le_left _ _,fun y l=>?_⟩
  have u5:y∈k1:=⟨y - c,fun i=>(l i).trans (min_le_left _ _),add_sub_cancel c y⟩
  refine⟨fun j=>?_,(min_le_right _ _ |>.trans (min_le_left _ _)).trans (h1 y u5),(h2 y u5).trans (by linarith[min_le_right (2*h5) (min δ₁ (min δ₂ p)),min_le_right δ₁ (min δ₂ p),min_le_left δ₂ p])⟩
  have hw:δ_b<=q7 j:=by
   have hne:n≠0:=(Fin.pos j).ne'
   have hl:p<=q7 j:=by dsimp[p];rw[dif_neg hne];exact Finset.inf'_le q7 (Finset.mem_univ j)
   exact(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans hl))
  linarith[h3 j y u5]
 rcases q2 with⟨δ_b,h4,v7,h7⟩;let f:ES (Fin (n+1))->Z:=fun y=>Z8 (δ_b/4) (δ_b/2) (y - c)
 have x:ContDiff Z ∞ f:=(Yc _ _).comp (contDiff_id.sub contDiff_const)
 have h9:∀ y:ES (Fin (n+1)),y - c ∉ Zm (δ_b/2)->f y=0:=fun y hnot=>by
  have ka:∃ i:Fin (n+1),δ_b/2 < |(y - c) i| := by by_contra hall;push Not at hall;exact hnot hall
  rcases ka with⟨i,hi⟩
  exact Yb (by linarith:δ_b/4 < δ_b/2) ⟨i,by linarith⟩
 have e:∀ y∈Zn R,((∃ j:Fin n,R - δ_b/2 <= |y j.castSucc|)\/y (Fin.last n)<=δ_b/2\/R - δ_b/2<=y (Fin.last n)) →
  f y=0:=fun y _ hside=>h9 y fun hcl=>by
  have hp:=h7 y (fun i=>(hcl i).trans (by linarith))
  rcases hside with⟨j,hj⟩ | hs1 | hs2
  · linarith[hp.1 j]
  · linarith[hp.2.1]
  · linarith[hp.2.2]
 have u6:=u2 f (δ_b/2) (half_pos h4) (x.contDiffOn.of_le (by simp)) e
 have u7:{y:ES (Fin (n+1)) | y - c∈Zm (δ_b/2)}⊆Zn R:=fun y l=>by
  have hp:=h7 y (fun i=>(l i).trans (by linarith))
  exact⟨fun j=>(hp.1 j).trans_lt (by linarith),h4.trans_le hp.2.1,hp.2.2.trans_lt (by linarith)⟩
 have h0:2*(δ_b/4) < R:=by have hp:=h7 c (fun i=>by simp[h4.le]);linarith[hp.2.1,hp.2.2]
 have q9:∀ a b:Fin (n+1),
  ∫ y in Zn R,A y a b*ZE b v y*ZE a f y=-∫ y in Zn R,(ZE a (fun z=>A z a b) y*ZE b v y+A y a b*ZE a (ZE b v) y)*f y:=by
  intro a b;have w:Zn (n:=n) R=Zk (fun k=>if k=Fin.last n then 0 else -R) (fun _ => R):=Zq R
  have u8:CD 1 (fun y=>A y a b*ZE b v y) (Zn R):=((d a b).mul (ZM (Zt R) u b)).of_le (by simp)
  have u9:∀ y∈Zn R,ZE a (fun z=>A z a b*ZE b v z) y =
   ZE a (fun z=>A z a b) y*ZE b v y+A y a b*ZE a (ZE b v) y:=fun y l =>
   ZK (((d a b).differentiableOn (by simp)).differentiableAt ((Zt R).mem_nhds l)) (((ZM (Zt R) u b).differentiableOn (by simp)).differentiableAt ((Zt R).mem_nhds l)) a
  have h6:Continuous (ZE a f):=(contDiffOn_univ.1 (ZM isOpen_univ x.contDiffOn a)).continuous
  have g1:∀ y∈Zn R,((∃ j:Fin n,R - δ_b/4 <= |y j.castSucc|)\/y (Fin.last n)<=δ_b/4\/R - δ_b/4<=y (Fin.last n)) →
   ZE a f y=0:=fun y l hside=>by
   have g2:∃ U,IsOpen U/\y∈U/\∀ z∈U,f z=0:=by
    rcases hside with⟨j,hj⟩ | hs1 | hs2
    · refine⟨{z | R - δ_b/2 < |z j.castSucc|}∩Zn R,(isOpen_lt continuous_const (EuclideanSpace.proj j.castSucc).continuous.abs).inter (Zt R),⟨show R - δ_b/2 < |y j.castSucc| by linarith,l⟩,fun z ⟨hz1,hz2⟩=>e z hz2 (Or.inl ⟨j,hz1.le⟩)⟩
    · refine⟨{z | z (Fin.last n) < δ_b/2}∩Zn R,(isOpen_lt (EuclideanSpace.proj (Fin.last n)).continuous continuous_const).inter (Zt R),⟨show y (Fin.last n) < δ_b/2 by linarith,l⟩,fun z ⟨hz1,hz2⟩=>e z hz2 (Or.inr (Or.inl hz1.le))⟩
    · refine⟨{z | R - δ_b/2 < z (Fin.last n)}∩Zn R,(isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last n)).continuous).inter (Zt R),⟨show R - δ_b/2 < y (Fin.last n) by linarith,l⟩,fun z ⟨hz1,hz2⟩=>e z hz2 (Or.inr (Or.inr hz1.le))⟩
   rcases g2 with⟨U,v9,ha,hb⟩
   have v0:f =ᶠ[nhds y] fun _ => (0:Z):=by filter_upwards[v9.mem_nhds ha] with z hz;exact hb z hz
   rw[ZE,v0.fderiv_eq,fderiv_const_apply];rfl
  have hc:IntegrableOn (fun y=>ZE a (fun z=>A z a b*ZE b v z) y*f y) (Zn R) volume :=
   XL (by positivity:0 < δ_b/4) h0 (((ZM (Zt R) ((d a b).mul (ZM (Zt R) u b)) a).continuousOn).mul x.continuous.continuousOn)
    (fun y l hside=>by
     rw[e y l (by
      rcases hside with⟨j,hj⟩ | hs1 | hs2
      · exact Or.inl ⟨j,by linarith⟩
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))),mul_zero])
  have hd:IntegrableOn (fun y=>A y a b*ZE b v y*ZE a f y) (Zn R) volume:=XL (by positivity:0 < δ_b/4) h0 (((d a b).continuousOn.mul (ZM (Zt R) u b).continuousOn).mul h6.continuousOn) (fun y l hside=>by rw[g1 y l hside,mul_zero])
  have h1:=Yn (m:=n) (a:=fun k=>if k=Fin.last n then 0 else -R) (b:=fun _ => R) (fun k=>by split_ifs <;> linarith) (w ▸ u8) (w ▸ (x.contDiffOn.of_le (by simp))) (half_pos h4) a
   (fun y l hside=>by
    have hm:y∈Zn R:=w.symm ▸ l
    have he:f y=0:=by
     apply e y hm;refine Fin.lastCases ?_ (fun j=>?_) a hside
     · intro hs;simp only[if_true,zero_add] at hs;rcases hs with h1 | h2
       · exact Or.inr (Or.inl h1)
       · exact Or.inr (Or.inr h2)
     · intro hs;simp only[if_neg (Fin.castSucc_ne_last j)] at hs;refine Or.inl ⟨j,?_⟩
       rcases hs with h1 | h2
       · rw[abs_of_nonpos (by linarith)];linarith
       · rw[abs_of_nonneg (by linarith)];linarith
    rw[he,mul_zero])
   (w ▸ hc) (w ▸ hd)
  rw[← w] at h1
  have kb:∫ y in Zn R,ZE a (fun z=>A z a b*ZE b v z) y*f y =
   ∫ y in Zn R,(ZE a (fun z=>A z a b) y*ZE b v y+A y a b*ZE a (ZE b v) y)*f y :=
   setIntegral_congr_fun (Zw R) fun y l=>by rw[u9 y l]
  linarith
 have q4:IntegrableOn (fun y=>G y*f y) (Zn R) volume :=
  XL (by positivity:0 < δ_b/4) h0 (k8.mul x.continuous.continuousOn)
   (fun y l hside=>by
    rw[e y l (by
     rcases hside with⟨j,hj⟩ | hs1 | hs2
     · exact Or.inl ⟨j,by linarith⟩
     · exact Or.inr (Or.inl (by linarith))
     · exact Or.inr (Or.inr (by linarith))),mul_zero])
 have g6:∫ y in Zn R,G y*f y=0:=by
  have k6:∀ a b:Fin (n+1),
   IntegrableOn (fun y=>(ZE a (fun z=>A z a b) y*ZE b v y+A y a b*ZE a (ZE b v) y)*f y) (Zn R) volume :=
   fun a b=>XL (by positivity:0 < δ_b/4) h0 ((((ZM (Zt R) (d a b) a).continuousOn.mul (ZM (Zt R) u b).continuousOn).add ((d a b).continuousOn.mul (ZM (Zt R) (ZM (Zt R) u b) a).continuousOn)).mul x.continuous.continuousOn)
    (fun y l hside=>by
     rw[e y l (by
      rcases hside with⟨j,hj⟩ | hs1 | hs2
      · exact Or.inl ⟨j,by linarith⟩
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))),mul_zero])
  have k9:∀ a b:Fin (n+1),IntegrableOn (fun y=>A y a b*ZE b v y*ZE a f y) (Zn R) volume:=fun a b=>by
   have h6:Continuous (ZE a f):=(contDiffOn_univ.1 (ZM isOpen_univ x.contDiffOn a)).continuous
   refine XL (by positivity:0 < δ_b/4) h0 (((d a b).continuousOn.mul (ZM (Zt R) u b).continuousOn).mul h6.continuousOn) (fun y l hside=>?_)
   have g2:∃ U,IsOpen U/\y∈U/\∀ z∈U,f z=0:=by
    rcases hside with⟨j,hj⟩ | hs1 | hs2
    · refine⟨{z | R - δ_b/2 < |z j.castSucc|}∩Zn R,(isOpen_lt continuous_const (EuclideanSpace.proj j.castSucc).continuous.abs).inter (Zt R),⟨show R - δ_b/2 < |y j.castSucc| by linarith,l⟩,fun z ⟨hz1,hz2⟩=>e z hz2 (Or.inl ⟨j,hz1.le⟩)⟩
    · refine⟨{z | z (Fin.last n) < δ_b/2}∩Zn R,(isOpen_lt (EuclideanSpace.proj (Fin.last n)).continuous continuous_const).inter (Zt R),⟨show y (Fin.last n) < δ_b/2 by linarith,l⟩,fun z ⟨hz1,hz2⟩=>e z hz2 (Or.inr (Or.inl hz1.le))⟩
    · refine⟨{z | R - δ_b/2 < z (Fin.last n)}∩Zn R,(isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last n)).continuous).inter (Zt R),⟨show R - δ_b/2 < y (Fin.last n) by linarith,l⟩,fun z ⟨hz1,hz2⟩=>e z hz2 (Or.inr (Or.inr hz1.le))⟩
   rcases g2 with⟨U,v9,ha,hb⟩
   have v0:f =ᶠ[nhds y] fun _ => (0:Z):=by filter_upwards[v9.mem_nhds ha] with z hz;exact hb z hz
   rw[show ZE a f y=0 by rw[ZE,v0.fderiv_eq,fderiv_const_apply];rfl,mul_zero]
  have hL:∫ y in Zn R,G y*f y=∑ a:Fin (n+1),∑ b:Fin (n+1),
   ∫ y in Zn R,(ZE a (fun z=>A z a b) y*ZE b v y+A y a b*ZE a (ZE b v) y)*f y:=by
   have hn:∀ y,G y*f y=∑ a:Fin (n+1),∑ b:Fin (n+1),
    (ZE a (fun z=>A z a b) y*ZE b v y+A y a b*ZE a (ZE b v) y)*f y:=fun y=>by
    dsimp[G];simp_rw [Finset.sum_mul]
   rw[setIntegral_congr_fun (Zw R) (fun y _ => hn y),integral_finsetSum Finset.univ (fun a _ => integrable_finsetSum Finset.univ fun b _ => k6 a b)]
   exact Finset.sum_congr rfl fun a _ => integral_finsetSum Finset.univ fun b _ => k6 a b
  have kc:∑ a:Fin (n+1),∑ b:Fin (n+1),∫ y in Zn R,A y a b*ZE b v y*ZE a f y=0:=by
   rw[← u6,integral_finsetSum Finset.univ (fun a _ => integrable_finsetSum Finset.univ fun b _ => k9 a b)]
   exact Finset.sum_congr rfl fun a _ => (integral_finsetSum Finset.univ fun b _ => k9 a b).symm
  have ho:∑ a:Fin (n+1),∑ b:Fin (n+1),∫ y in Zn R,(ZE a (fun z=>A z a b) y*ZE b v y+A y a b*ZE a (ZE b v) y)*f y =
   -(∑ a:Fin (n+1),∑ b:Fin (n+1),∫ y in Zn R,A y a b*ZE b v y*ZE a f y):=by
   simp_rw [q9,Finset.sum_neg_distrib,neg_neg]
  rw[hL,ho,kc,neg_zero]
 have hq:0 < ∫ y in Zn R,s*G y*f y:=by
  let q:Set (ES (Fin (n+1))):=(fun z=>c+z) '' Zl (δ_b/4)
  have k2:q=(fun y=>y - c) ⁻¹' Zl (δ_b/4):=by
   ext y;simp only[q,mem_image,mem_preimage];constructor
   · rintro ⟨z,hz,rfl⟩;simpa using hz
   · intro l;exact⟨y - c,l,add_sub_cancel c y⟩
  have u0:IsOpen q:=by rw[k2];exact(Zs (δ_b/4)).preimage (continuous_id.sub continuous_const)
  have g7:q⊆Zn R:=fun y l=>u7 fun i=>((k2 ▸ l) i).le.trans (by linarith)
  have v1:0 < volume.real q:=by
   have v2:volume q=volume (Zl (m:=n+1) (δ_b/4)):=by
    rw[k2]
    have g8:(fun y=>y - c) ⁻¹' Zl (m:=n+1) (δ_b/4)=(fun y=>y+(-c)) ⁻¹' Zl (m:=n+1) (δ_b/4):=by ext y;simp[sub_eq_add_neg]
    rw[g8,measure_preimage_add_right]
   rw[Measure.real,v2,Zp,YA (fun _ => by linarith)]
   rw[ENNReal.toReal_pos_iff]
   refine⟨?_,by rw[← YA (fun _ => by linarith)];exact YB (fun _ => by linarith) |>.lt_top⟩
   rw[pos_iff_ne_zero]
   exact Finset.prod_ne_zero_iff.2 fun _ _ => (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have u1:∀ y∈Zn R,0<=s*G y*f y:=fun y _ => by
   by_cases hcl:y - c∈Zm (δ_b/2)
   · have q5:=k0 (h8 y (fun i=>(hcl i).trans (by linarith)))
     exact mul_nonneg (by linarith[q5.2]) (Z9 (δ_b/4) (δ_b/2) (y - c)).1
   · rw[h9 y hcl,mul_zero]
  have hf:∀ y∈q,s*G c/2<=s*G y*f y:=fun y l=>by
   have hcl:y - c∈Zm (δ_b/4):=fun i=>((k2 ▸ l) i).le
   have hr:f y=1:=Ya (by linarith:δ_b/4 < δ_b/2) hcl
   have q5:=k0 (h8 y (fun i=>(hcl i).trans (by linarith)))
   rw[hr,mul_one];exact q5.2.le
  have g9:volume q≠⊤:=by
   have v2:volume q=volume (Zl (m:=n+1) (δ_b/4)):=by rw[k2,show (fun y=>y - c) ⁻¹' Zl (m:=n+1) (δ_b/4)=(fun y=>y+(-c)) ⁻¹' Zl (m:=n+1) (δ_b/4) by ext y;simp[sub_eq_add_neg],measure_preimage_add_right]
   rw[v2,Zp];exact YB (fun _ => by linarith)
  have k4:IntegrableOn (fun y=>s*G y*f y) (Zn R) volume:=by
   have g8:(fun y=>s*G y*f y)=fun y=>s*(G y*f y):=funext fun y=>by ring
   rw[g8];exact q4.const_mul s
  have h1:∫ y in q,(s*G c/2)<=∫ y in q,s*G y*f y:=setIntegral_mono_on (integrableOn_const g9) (k4.mono_set g7) u0.measurableSet hf
  have h2:∫ y in q,s*G y*f y<=∫ y in Zn R,s*G y*f y:=by
   refine setIntegral_mono_set k4 ?_ g7.eventuallyLE
   filter_upwards[ae_restrict_mem (Zw R)] with y l
   exact u1 y l
  rw[setIntegral_const,smul_eq_mul] at h1;linarith[mul_pos v1 (half_pos q8)]
 have hx:∫ y in Zn R,s*G y*f y=0:=by
  have g8:(fun y=>s*G y*f y)=fun y=>s*(G y*f y):=funext fun y=>by ring
  rw[g8,integral_const_mul,g6,mul_zero]
 linarith
lemma Wd {m:ℕ} {R lam0 M_f B_f:Z}
 (hlam0:0 < lam0) (q2:0 < M_f) (q0:0 < B_f)
 {f:ES (Fin m)->Z} (h7:CD ∞ f (Zl R))
 (e:∀ y∈Zl R,lam0<=f y)
 (h4:∀ w:List (Fin m),∀ y∈Zl R,
  |ZF w f y| <= M_f*B_f^w.length*(w.length.factorial:Z)) :
 let b:Z:=(2*M_f/lam0+2)*B_f
 0 < b/\CD ∞ (fun y=>(f y)⁻¹) (Zl R) ∧
  ∀ w:List (Fin m),∀ y∈Zl R,
   |ZF w (fun z=>(f z)⁻¹) y| <= (1/lam0)*b^w.length*(w.length.factorial:Z):=by
 let b:Z:=(2*M_f/lam0+2)*B_f
 have d:0 < b:=by positivity
 have p:CD ∞ (fun y=>(f y)⁻¹) (Zl R):=h7.inv fun y hy=>(lt_of_lt_of_le hlam0 (e y hy)).ne'
 refine⟨d,p,?_⟩
 have g0:∀(k:ℕ) (w:List (Fin m)),w.length=k->∀ y∈Zl R,
  |ZF w (fun z=>(f z)⁻¹) y| <= (1/lam0)*b^k*(k.factorial:Z):=by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
   intro w hw y hy
   cases k with
   | zero =>
    cases w with
    | nil =>
     simp only[ZF,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one];have n:0 < f y:=lt_of_lt_of_le hlam0 (e y hy);rw[abs_inv,abs_of_pos n,one_div];exact inv_anti₀ hlam0 (e y hy)
    | cons _ _ => simp at hw
   | succ k' =>
    let wf:Fin (k'+1)->Fin m:=fun r=>w.get (r.cast hw.symm)
    have k5:List.ofFn wf=w:=by
     refine List.ext_get (by simp[hw]) fun i hi1 hi2=>?_
     rw[List.get_ofFn];rfl
    have k0:∀ z∈Zl R,(f z)⁻¹*f z=1:=fun z hz=>inv_mul_cancel₀ (lt_of_lt_of_le hlam0 (e z hz)).ne'
    have q:ZF (List.ofFn wf) (fun z=>(f z)⁻¹*f z) y=0:=by
     have k1:∀ z∈Zl R,ZF (List.ofFn wf) (fun u=>(f u)⁻¹*f u) z =
      ZF (List.ofFn wf) (fun _ => (1:Z)) z:=by
      have g1:∀ l:List (Fin m),∀ z∈Zl R,
       ZF l (fun u=>(f u)⁻¹*f u) z=ZF l (fun _ => (1:Z)) z:=fun l=>by
       induction l with
       | nil=>exact k0
       | cons a l ihl=>intro z hz;exact ZO (Zs R) ihl hz a
      exact g1 (List.ofFn wf)
     rw[k1 y hy,List.ofFn_succ,ZF]
     have k2:∀ l:List (Fin m),∃ c:Z,∀ z,ZF l (fun _ : ES (Fin m)=>(1:Z)) z=c:=fun l=>by
      induction l with
      | nil=>exact⟨1,fun _ => rfl⟩
      | cons a l ihl =>
       rcases ihl with⟨c,hc⟩
       exact⟨0,fun z=>by
        have:ZF l (fun _ => (1:Z))=fun _ => c:=funext hc
        rw[ZF,this,ZE,fderiv_const_apply];rfl⟩
     rcases k2 (List.ofFn fun r:Fin k'=>wf r.succ) with⟨c,hc⟩
     rw[show ZF (List.ofFn fun r:Fin k'=>wf r.succ) (fun _ => (1:Z))=fun _ => c from funext hc,ZE,fderiv_const_apply];rfl
    rw[Wb (Zs R) wf p h7 y hy] at q;rw[← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Finset.univ:Finset (Fin (k'+1))))] at q
    have v:((Finset.univ:Finset (Fin (k'+1))).sort (· ≤ ·)).map wf |>.Perm w:=by
     rw[← k5]
     have g7:((Finset.univ:Finset (Fin (k'+1))).sort (· ≤ ·)).length=k'+1:=by simp[Finset.length_sort]
     have h3:((Finset.univ:Finset (Fin (k'+1))).sort (· ≤ ·)).Perm (List.finRange (k'+1)):=by
      refine(List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (List.nodup_finRange _)).2 fun x=>?_
      simp[List.mem_finRange]
     rw[List.ofFn_eq_map];exact h3.map wf
    have h5:ZF (((Finset.univ:Finset (Fin (k'+1))).sort (· ≤ ·)).map wf) (fun z=>(f z)⁻¹) y*ZF (((Finset.univ:Finset (Fin (k'+1)))ᶜ.sort (· ≤ ·)).map wf) f y =
     ZF w (fun z=>(f z)⁻¹) y*f y:=by
     rw[X3 (Zs R) p v y hy,Finset.compl_univ];simp[ZF]
    rw[h5] at q;have n:0 < f y:=lt_of_lt_of_le hlam0 (e y hy)
    have k3:ZF w (fun z=>(f z)⁻¹) y =
     -(f y)⁻¹*∑ S∈(Finset.univ:Finset (Finset (Fin (k'+1)))).erase Finset.univ,ZF ((S.sort (· ≤ ·)).map wf) (fun z=>(f z)⁻¹) y*ZF ((Sᶜ.sort (· ≤ ·)).map wf) f y:=by
     have h1:ZF w (fun z=>(f z)⁻¹) y*f y=-∑ S∈(Finset.univ:Finset (Finset (Fin (k'+1)))).erase Finset.univ,ZF ((S.sort (· ≤ ·)).map wf) (fun z=>(f z)⁻¹) y*ZF ((Sᶜ.sort (· ≤ ·)).map wf) f y:=by linarith
     calc ZF w (fun z=>(f z)⁻¹) y=(ZF w (fun z=>(f z)⁻¹) y*f y)*(f y)⁻¹:=by field_simp[n.ne']
      _ = -(f y)⁻¹*_ := by rw[h1];ring
    rw[k3,abs_mul,abs_neg,abs_inv,abs_of_pos n]
    have h8:(f y)⁻¹<=1/lam0:=by rw[one_div];exact inv_anti₀ hlam0 (e y hy)
    have h9 : |∑ S∈(Finset.univ:Finset (Finset (Fin (k'+1)))).erase Finset.univ,ZF ((S.sort (· ≤ ·)).map wf) (fun z=>(f z)⁻¹) y*ZF ((Sᶜ.sort (· ≤ ·)).map wf) f y| ≤
     lam0*((1/lam0)*b^(k'+1)*((k'+1).factorial:Z)):=by
     let j:Finset (Finset (Fin (k'+1))):=Finset.univ.erase ∅
     have g2:∑ S∈(Finset.univ:Finset (Finset (Fin (k'+1)))).erase Finset.univ,
      |ZF ((S.sort (· ≤ ·)).map wf) (fun z=>(f z)⁻¹) y| *
       |ZF ((Sᶜ.sort (· ≤ ·)).map wf) f y| =
      ∑ T∈j,|ZF ((Tᶜ.sort (· ≤ ·)).map wf) (fun z=>(f z)⁻¹) y| *
       |ZF ((T.sort (· ≤ ·)).map wf) f y| := by
      refine Finset.sum_bij (fun S _ => Sᶜ) (fun S hS=>by
       simp only[j,Finset.mem_erase,Finset.mem_univ,and_true]
       intro h0;exact(Finset.mem_erase.1 hS).1 (by rw[← compl_compl S,h0,Finset.compl_empty]))
       (fun S1 _ S2 _ hEq=>by rw[← compl_compl S1,← compl_compl S2,hEq])
       (fun T hT=>⟨Tᶜ,by
        simp only[Finset.mem_erase,Finset.mem_univ,and_true]
        intro h0;exact(Finset.mem_erase.1 hT).1 (by rw[← compl_compl T,h0,Finset.compl_univ]),
        compl_compl T⟩)
       (fun S _ => by rw[compl_compl])
     calc |∑ S∈(Finset.univ:Finset (Finset (Fin (k'+1)))).erase Finset.univ,ZF ((S.sort (· ≤ ·)).map wf) (fun z=>(f z)⁻¹) y*ZF ((Sᶜ.sort (· ≤ ·)).map wf) f y|
      _ ≤ ∑ S∈(Finset.univ:Finset (Finset (Fin (k'+1)))).erase Finset.univ,
       |ZF ((S.sort (· ≤ ·)).map wf) (fun z=>(f z)⁻¹) y| *
        |ZF ((Sᶜ.sort (· ≤ ·)).map wf) f y| :=
       (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => by rw[abs_mul])
      _ = ∑ T∈j,|ZF ((Tᶜ.sort (· ≤ ·)).map wf) (fun z=>(f z)⁻¹) y| *
       |ZF ((T.sort (· ≤ ·)).map wf) f y| := g2
      _ ≤ ∑ T∈j,((1/lam0)*b^(k'+1 - T.card)*((k'+1 - T.card).factorial:Z)) *
       (M_f*B_f^T.card*(T.card.factorial:Z)):=by
       refine Finset.sum_le_sum fun T hT=>?_
       have g8:1<=T.card:=Finset.one_le_card.2 (Finset.nonempty_iff_ne_empty.2 (Finset.mem_erase.1 hT).1)
       have h6:Tᶜ.card=k'+1 - T.card:=by rw[Finset.card_compl,Fintype.card_fin]
       have h1:=ih (k'+1 - T.card) (by omega) ((Tᶜ.sort (· ≤ ·)).map wf) (by simp[Finset.length_sort,h6]) y hy
       have h2:=h4 ((T.sort (· ≤ ·)).map wf) y hy;simp only[List.length_map,Finset.length_sort] at h2
       exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = ∑ s∈Finset.Icc 1 (k'+1),(((k'+1).choose s:ℕ):Z) *
       (((1/lam0)*b^(k'+1 - s)*((k'+1 - s).factorial:Z))*(M_f*B_f^s*(s.factorial:Z))):=by
       have k6:∀ T∈j,T.card∈Finset.Icc 1 (k'+1):=fun T hT =>
        Finset.mem_Icc.2 ⟨Finset.one_le_card.2 (Finset.nonempty_iff_ne_empty.2 (Finset.mem_erase.1 hT).1),
         by simpa using T.card_le_univ⟩
       rw[← Finset.sum_fiberwise_of_maps_to k6];refine Finset.sum_congr rfl fun s hs=>?_
       have k7:j.filter (fun T=>T.card=s)=(Finset.univ:Finset (Fin (k'+1))).powersetCard s:=by
        ext T;simp only[Finset.mem_filter,j,Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_powersetCard,Finset.subset_univ,true_and];constructor
        · exact fun h=>h.2
        · intro h;refine⟨fun h0=>?_,h⟩;subst h0;simp at h;rw[Finset.mem_Icc] at hs;omega
       rw[Finset.sum_congr rfl (fun T hT=>by rw[(Finset.mem_filter.1 hT).2]),Finset.sum_const,k7,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ = (M_f/lam0)*(b^(k'+1)*((k'+1).factorial:Z)) *
       ∑ s∈Finset.Icc 1 (k'+1),(B_f/b)^s:=by
       rw[Finset.mul_sum];refine Finset.sum_congr rfl fun s hs=>?_
       rw[Finset.mem_Icc] at hs
       have g9:(((k'+1).choose s:ℕ):Z)*(s.factorial:Z)*((k'+1 - s).factorial:Z)=((k'+1).factorial:Z):=by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hs.2
       have g3:b^(k'+1 - s)=b^(k'+1)/b^s:=by rw[eq_div_iff (pow_ne_zero s d.ne'),← pow_add,Nat.sub_add_cancel hs.2]
       rw[g3,div_pow,← g9];field_simp[hlam0.ne',pow_ne_zero s d.ne']
      _ ≤ (M_f/lam0)*(b^(k'+1)*((k'+1).factorial:Z))*(2*(B_f/b)):=by
       have k8:B_f/b<=1/2:=by
        rw[div_le_div_iff₀ d (by norm_num:(0:Z) < 2)]
        have q1:0 < 2*M_f/lam0:=by positivity
        dsimp[b];nlinarith
       exact mul_le_mul_of_nonneg_left (X2 (by positivity) k8 (k'+1)) (by positivity)
      _ ≤ lam0*((1/lam0)*b^(k'+1)*((k'+1).factorial:Z)):=by
       have k9:(M_f/lam0)*(2*(B_f/b))<=1:=by
        have:(M_f/lam0)*(2*(B_f/b))=(2*M_f/lam0)/(2*M_f/lam0+2):=by dsimp[b];field_simp[hlam0.ne',q0.ne',(by positivity:(2*M_f/lam0+2:Z)≠0)]
        rw[this,div_le_one (by positivity)];linarith
       have hL:(M_f/lam0)*(b^(k'+1)*((k'+1).factorial:Z))*(2*(B_f/b))=((M_f/lam0)*(2*(B_f/b)))*(b^(k'+1)*((k'+1).factorial:Z)):=by ring
       have hR:lam0*((1/lam0)*b^(k'+1)*((k'+1).factorial:Z))=1*(b^(k'+1)*((k'+1).factorial:Z)):=by field_simp[hlam0.ne']
       rw[hL,hR];exact mul_le_mul_of_nonneg_right k9 (by positivity)
    have g4:=mul_le_mul h8 h9 (abs_nonneg _) (by positivity)
    refine g4.trans_eq ?_
    field_simp[hlam0.ne']
 exact fun w y hy=>g0 w.length w rfl y hy
lemma We {m:ℕ} {R M₁ B₁ M₂ B₂:Z}
 (d:0 < M₁) (a:0 < B₁) (e:0 < M₂) (i:0 < B₂)
 {f g:ES (Fin m)->Z}
 (j:CD ∞ f (Zl R)) (k:CD ∞ g (Zl R))
 (q:∀ w:List (Fin m),∀ y∈Zl R,|ZF w f y| <= M₁*B₁^w.length*(w.length.factorial:Z))
 (s:∀ w:List (Fin m),∀ y∈Zl R,|ZF w g y| <= M₂*B₂^w.length*(w.length.factorial:Z)) :
 ∀ w:List (Fin m),∀ y∈Zl R,
  |ZF w (fun z=>f z*g z) y| <= (M₁*M₂)*(2*max B₁ B₂)^w.length*(w.length.factorial:Z):=by
 intro w y u;let wf:Fin w.length->Fin m:=fun r=>w.get r
 have c:List.ofFn wf=w:=List.ofFn_get w
 conv_lhs=>rw[← c]
 rw[Wb (Zs R) wf j k y u];let B:Z:=max B₁ B₂;have v:0 < B:=lt_of_lt_of_le a (le_max_left _ _)
 calc |∑ S:Finset (Fin w.length),ZF ((S.sort (· ≤ ·)).map wf) f y*ZF ((Sᶜ.sort (· ≤ ·)).map wf) g y|
  _ ≤ ∑ S:Finset (Fin w.length),|ZF ((S.sort (· ≤ ·)).map wf) f y| * |ZF ((Sᶜ.sort (· ≤ ·)).map wf) g y| := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => by rw[abs_mul])
  _ ≤ ∑ S:Finset (Fin w.length),(M₁*B^S.card*(S.card.factorial:Z))*(M₂*B^Sᶜ.card*(Sᶜ.card.factorial:Z)):=by
   refine Finset.sum_le_sum fun S _ => ?_
   have h1 : |ZF ((S.sort (· ≤ ·)).map wf) f y| <= M₁*B^S.card*(S.card.factorial:Z):=by have:=q ((S.sort (· ≤ ·)).map wf) y u;simp only[List.length_map,Finset.length_sort] at this;exact this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.le (le_max_left _ _) _) d.le) (Nat.cast_nonneg _))
   have h2 : |ZF ((Sᶜ.sort (· ≤ ·)).map wf) g y| <= M₂*B^Sᶜ.card*(Sᶜ.card.factorial:Z):=by have:=s ((Sᶜ.sort (· ≤ ·)).map wf) y u;simp only[List.length_map,Finset.length_sort] at this;exact this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ i.le (le_max_right _ _) _) e.le) (Nat.cast_nonneg _))
   exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  _ ≤ ∑ _S:Finset (Fin w.length),(M₁*M₂)*B^w.length*(w.length.factorial:Z):=by
   refine Finset.sum_le_sum fun S _ => ?_
   have b:S.card+Sᶜ.card=w.length:=by rw[Finset.card_compl,Fintype.card_fin];exact Nat.add_sub_cancel' (by simpa using S.card_le_univ)
   have l:(S.card.factorial:Z)*(Sᶜ.card.factorial:Z)<=(w.length.factorial:Z):=by
    have h1:=Nat.choose_mul_factorial_mul_factorial (show S.card<=w.length by simpa using S.card_le_univ)
    have h2:1<=w.length.choose S.card:=Nat.choose_pos (by simpa using S.card_le_univ)
    have h3:S.card.factorial*Sᶜ.card.factorial<=w.length.factorial:=by
     rw[Finset.card_compl,Fintype.card_fin]
     calc S.card.factorial*(w.length - S.card).factorial
      _ = 1*S.card.factorial*(w.length - S.card).factorial:=by ring
      _ ≤ w.length.choose S.card*S.card.factorial*(w.length - S.card).factorial:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
      _ = w.length.factorial:=h1
    exact_mod_cast h3
   have n:B^S.card*B^Sᶜ.card=B^w.length:=by rw[← pow_add,b]
   have p:M₁*B^S.card*(S.card.factorial:Z)*(M₂*B^Sᶜ.card*(Sᶜ.card.factorial:Z))=(M₁*M₂)*(B^S.card*B^Sᶜ.card)*((S.card.factorial:Z)*(Sᶜ.card.factorial:Z)):=by ring
   rw[p,n]
   exact mul_le_mul_of_nonneg_left l (by positivity)
  _ = (M₁*M₂)*(2*B)^w.length*(w.length.factorial:Z):=by rw[Finset.sum_const,Finset.card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow];ring
lemma Wf {n p_len q0:ℕ} (w_tan:List (Fin n)) (hp:w_tan.length=p_len) (W0:List (Fin (n+1))) (s:W0=List.replicate q0 (Fin.last n) ++ w_tan.map Fin.castSucc) (N:ℕ) (hN:N=p_len+q0) (h5:W0.length=N) (wf:Fin N->Fin (n+1)) (i:List.ofFn wf=W0) (S:Finset (Fin N)):(((Sᶜ.sort (· ≤ ·)).map wf).count (Fin.last n))<=q0 ∧
 ((((Sᶜ.sort (· ≤ ·)).map wf).length - ((Sᶜ.sort (· ≤ ·)).map wf).count (Fin.last n))<=p_len):=by
 have c:((Sᶜ.sort (· ≤ ·)).map wf).Sublist W0:=by
  rw[← i,List.ofFn_eq_map];refine List.Sublist.map wf ?_
  have h6:(Sᶜ.sort (· ≤ ·)).Pairwise (· < ·):=by have z:(Sᶜ.sort (· ≤ ·)).Pairwise (· ≤ ·):=Finset.pairwise_sort Sᶜ (· ≤ ·);have h7:(Sᶜ.sort (· ≤ ·)).Pairwise (· ≠ ·):=Finset.sort_nodup (r:=(· ≤ ·)) Sᶜ;exact(z.and h7).imp fun h=>lt_of_le_of_ne h.1 h.2
  have h2:∀(k:ℕ) (l:List (Fin N)),l.Pairwise (· < ·)->(∀ x∈l,x.1 < k) →
   l.Sublist ((List.finRange N).take k):=by
   intro k;induction k with
   | zero =>
    intro l _ hl
    cases l with
    | nil=>simp
    | cons x _ => exact absurd (hl x (List.mem_cons_self ..)) (Nat.not_lt_zero _)
   | succ k ihk =>
    intro l p hl
    by_cases h1:k < N
    · have d:(List.finRange N).take (k+1)=(List.finRange N).take k ++ [⟨k,h1⟩]:=by rw[List.take_succ_eq_append_getElem (by simp;omega)];simp
      rw[d]
      cases l using List.reverseRecOn with
      | nil=>exact List.nil_sublist _
      | append_singleton l' x =>
       have h3:l'.Pairwise (· < ·):=(List.pairwise_append.1 p).1;have m:∀ y∈l',y < x:=fun y hy=>(List.pairwise_append.1 p).2.2 y hy x (List.mem_singleton_self x)
       have k0:x.1 < k+1:=hl x (by simp)
       by_cases h8:x.1=k
       · have u:x=⟨k,h1⟩:=Fin.ext h8;rw[u]
         exact List.Sublist.append (ihk l' h3 fun y hy=>by have:=m y hy;omega) (List.Sublist.refl _)
       · have e:∀ y∈l' ++ [x],y.1 < k:=fun y hy=>by
          rcases List.mem_append.1 hy with hy' | hy'
          · have:y.1 < x.1:=m y hy';omega
          · rw[List.mem_singleton.1 hy'];omega
         exact(ihk (l' ++ [x]) p e).trans (List.sublist_append_left _ _)
    · have e:∀ x∈l,x.1 < k:=fun x _ => lt_of_lt_of_le x.2 (by omega)
      have d:(List.finRange N).take (k+1)=(List.finRange N).take k:=by rw[List.take_of_length_le (by simp;omega),List.take_of_length_le (by simp;omega)]
      rw[d];exact ihk l p e
  simpa[List.take_of_length_le] using h2 N (Sᶜ.sort (· ≤ ·)) h6 fun x _ => x.2
 have v:W0.count (Fin.last n)=q0:=by
  rw[s,List.count_append,List.count_replicate_self]
  have h0:(w_tan.map Fin.castSucc).count (Fin.last n)=0 :=
   List.count_eq_zero.2 fun hmem=>by rcases List.mem_map.1 hmem with⟨j,_,hj⟩;exact Fin.castSucc_ne_last j hj
  omega
 have w:((Sᶜ.sort (· ≤ ·)).map wf).count (Fin.last n)<=q0:=by rw[← v];exact c.count_le (Fin.last n)
 have q:((Sᶜ.sort (· ≤ ·)).map wf).length - ((Sᶜ.sort (· ≤ ·)).map wf).count (Fin.last n)<=p_len:=by
  have f:=c.filter (fun x:Fin (n+1)=>decide (x≠Fin.last n))
  have b:∀ l:List (Fin (n+1)),
   (l.filter fun x=>decide (x≠Fin.last n)).length=l.length - l.count (Fin.last n):=fun l=>by
   induction l with
   | nil=>rfl
   | cons a l ihl =>
    by_cases h:a=Fin.last n
    · subst h;rw[List.filter_cons,List.length_cons,List.count_cons_self];simp only[ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte];rw[ihl];omega
    · have z:l.count (Fin.last n)<=l.length:=List.count_le_length;rw[List.filter_cons,List.length_cons,List.count_cons_of_ne h];simp only[ne_eq,h,not_false_eq_true,decide_true,↓reduceIte,List.length_cons];rw[ihl];omega
  rw[← b,show p_len=W0.length - W0.count (Fin.last n) by omega,← b]
  exact f.length_le
 exact⟨w,q⟩
lemma Wg {p_len q0 N:ℕ} (hN:N=p_len+q0)
 {M_P B₁ B₂ Target:Z} (z:0 < M_P) (x:0 < B₁) (y:0 < B₂) (v:0 < Target) :
 ∑ S:Finset (Fin N),M_P*(B₁/B₂)*(1/2:Z)^S.card*(S.card.factorial:Z)*((N - S.card+2).factorial:Z)/((p_len+(q0+2)).factorial:Z)*Target<=2*M_P*(B₁/B₂)*Target:=by
 have f:∑ S:Finset (Fin N),(1/2:Z)^S.card*(S.card.factorial:Z)*((N - S.card+2).factorial:Z) =
  ∑ s∈Finset.range (N+1),((N.choose s:ℕ):Z)*((1/2:Z)^s*(s.factorial:Z)*((N - s+2).factorial:Z)):=by
  have i:∀ S:Finset (Fin N),S∈Finset.univ->S.card∈Finset.range (N+1):=fun S _ => Finset.mem_range.2 (Nat.lt_succ_of_le (by simpa using S.card_le_univ))
  rw[← Finset.sum_fiberwise_of_maps_to i];refine Finset.sum_congr rfl fun s _ => ?_
  have j:(Finset.univ:Finset (Finset (Fin N))).filter (fun S=>S.card=s)=(Finset.univ:Finset (Fin N)).powersetCard s:=by ext S;simp[Finset.mem_powersetCard]
  rw[Finset.sum_congr rfl (fun S hS=>by rw[(Finset.mem_filter.1 hS).2]),Finset.sum_const,j,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
 have d:∀ s∈Finset.range (N+1),
  ((N.choose s:ℕ):Z)*((1/2:Z)^s*(s.factorial:Z)*((N - s+2).factorial:Z))<=(1/2:Z)^s*((p_len+(q0+2)).factorial:Z):=by
  intro s u;have k:s<=N:=Nat.lt_succ_iff.1 (Finset.mem_range.1 u)
  have l:(N - s+2).factorial=(N - s+2)*(N - s+1)*(N - s).factorial:=by
   rw[show N - s+2=(N - s+1)+1 from rfl,Nat.factorial_succ,
    show N - s+1=(N - s)+1 from rfl,Nat.factorial_succ];ring
  have w:N.choose s*s.factorial*(N - s).factorial=N.factorial:=Nat.choose_mul_factorial_mul_factorial k
  have b:(p_len+(q0+2)).factorial=(N+2)*(N+1)*N.factorial:=by
   have h1:p_len+(q0+2)=N+2:=by omega
   rw[h1,show N+2=(N+1)+1 from rfl,Nat.factorial_succ,Nat.factorial_succ];ring
  have p:N.choose s*s.factorial*(N - s+2).factorial<=(p_len+(q0+2)).factorial:=by
   rw[l,b]
   have e:N.choose s*s.factorial*((N - s+2)*(N - s+1)*(N - s).factorial)=(N - s+2)*(N - s+1)*(N.choose s*s.factorial*(N - s).factorial):=by ring
   rw[e,w]
   exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  have m:((N.choose s:ℕ):Z)*(s.factorial:Z)*((N - s+2).factorial:Z)<=((p_len+(q0+2)).factorial:Z):=by
   exact_mod_cast p
  have q:((N.choose s:ℕ):Z)*((1/2:Z)^s*(s.factorial:Z)*((N - s+2).factorial:Z))=(1/2:Z)^s*(((N.choose s:ℕ):Z)*(s.factorial:Z)*((N - s+2).factorial:Z)):=by ring
  rw[q];exact mul_le_mul_of_nonneg_left m (by positivity)
 have a:∑ s∈Finset.range (N+1),(1/2:Z)^s<=2:=by
  rw[Finset.sum_range_succ']
  have h1:∑ s∈Finset.range N,(1/2:Z)^(s+1)=∑ s∈Finset.Icc 1 N,(1/2:Z)^s:=Finset.sum_bij (fun s _ => s+1) (fun s u=>by simp at u ⊢;omega) (fun _ _ _ _ h=>by omega) (fun t ht=>⟨t - 1,by simp at ht ⊢;omega,by simp at ht;omega⟩) (fun _ _ => rfl)
  rw[h1,pow_zero]
  linarith[X2 (by norm_num:(0:Z)<=1/2) le_rfl N]
 have c:(0:Z) < ((p_len+(q0+2)).factorial:Z):=by positivity
 have n:∑ S:Finset (Fin N),M_P*(B₁/B₂)*(1/2:Z)^S.card*(S.card.factorial:Z)*((N - S.card+2).factorial:Z)/((p_len+(q0+2)).factorial:Z)*Target =
  M_P*(B₁/B₂)*Target/((p_len+(q0+2)).factorial:Z)*∑ S:Finset (Fin N),(1/2:Z)^S.card*(S.card.factorial:Z)*((N - S.card+2).factorial:Z):=by
  rw[Finset.mul_sum];exact Finset.sum_congr rfl fun S _ => by ring
 rw[n,f]
 calc M_P*(B₁/B₂)*Target/((p_len+(q0+2)).factorial:Z)*∑ s∈Finset.range (N+1),((N.choose s:ℕ):Z)*((1/2:Z)^s*(s.factorial:Z)*((N - s+2).factorial:Z))
  _ ≤ M_P*(B₁/B₂)*Target/((p_len+(q0+2)).factorial:Z) *
   ∑ s∈Finset.range (N+1),(1/2:Z)^s*((p_len+(q0+2)).factorial:Z) :=
   mul_le_mul_of_nonneg_left (Finset.sum_le_sum d) (by positivity)
  _ = M_P*(B₁/B₂)*Target*∑ s∈Finset.range (N+1),(1/2:Z)^s:=by rw[← Finset.sum_mul];field_simp[c.ne']
  _ ≤ M_P*(B₁/B₂)*Target*2:=mul_le_mul_of_nonneg_left a (by positivity)
  _ = 2*M_P*(B₁/B₂)*Target:=by ring
lemma Wh {n:ℕ} {R Kv' B₁ B₂:Z}
 (hR:0 < R) (h5:0 < Kv') (k0:0 < B₁) (p:1<=B₂) (u:B₁<=B₂)
 {v:ES (Fin (n+1))->Z} (z:CD ∞ v (Zn R))
 (k1:∀(q:ℕ) (w_tan:List (Fin n)),
  let W:List (Fin (n+1)):=List.replicate q (Fin.last n) ++ w_tan.map Fin.castSucc
  IntegrableOn (fun y=>(ZF W v y)^2) (Zn (R/4)) volume ∧
  sqrt (∫ y in Zn (R/4),(ZF W v y)^2)<=Kv'*B₁^w_tan.length*B₂^q*((w_tan.length+q).factorial:Z)) :
 let d:Z:=2*((n+1:ℕ):Z)*B₂
 ∃ V:ES (Fin (n+1))->Z,AO V (Metric.ball 0 (1/(2*d)))/\∀ y∈Metric.ball 0 (1/(2*d))∩Zn (R/4),V y=v y:=by
 intro d;have g0:0 < B₂:=lt_of_lt_of_le zero_lt_one p
 have k4:0 < d:=by positivity
 have c:Zn (n:=n) (R/4)⊆Zn R:=fun y ⟨ht,hs0,hsr⟩=>⟨fun j=>(ht j).trans (by linarith),hs0,hsr.trans (by linarith)⟩
 have h6:∀ w:List (Fin (n+1)),IntegrableOn (fun y=>(ZF w v y)^2) (Zn (R/4)) volume ∧
  ∫ y in Zn (R/4),(ZF w v y)^2<=(Kv'*B₂^w.length*(w.length.factorial:Z))^2:=by
  intro w
  have k5:∃(cn:ℕ) (lt:List (Fin n)),cn+lt.length=w.length ∧
   w.Perm (List.replicate cn (Fin.last n) ++ lt.map Fin.castSucc):=by
   induction w with
   | nil=>exact⟨0,[],rfl,List.Perm.refl _⟩
   | cons a l ihl =>
    rcases ihl with⟨cn,lt,g4,h0⟩;refine Fin.lastCases ?_ (fun j=>?_) a
    · exact⟨cn+1,lt,by simp;omega,by simpa[List.replicate_succ] using h0.cons (Fin.last n)⟩
    · exact⟨cn,j :: lt,by simp;omega,(h0.cons j.castSucc).trans (by simpa[List.map_cons] using List.perm_middle.symm)⟩
  rcases k5 with⟨cn,lt,g4,h0⟩;have k3:=k1 cn lt
  have g1:∀ y∈Zn (n:=n) (R/4),
   ZF w v y=ZF (List.replicate cn (Fin.last n) ++ lt.map Fin.castSucc) v y:=fun y hy =>
   X3 (Zt R) z h0 y (c hy)
  refine⟨k3.1.congr_fun (fun y hy=>by dsimp only;rw[g1 y hy]) (Zw (R/4)),?_⟩
  rw[setIntegral_congr_fun (Zw (R/4)) fun y hy=>by rw[g1 y hy]]
  have k6:sqrt (∫ y in Zn (R/4),(ZF (List.replicate cn (Fin.last n) ++ lt.map Fin.castSucc) v y)^2) ≤
   Kv'*B₂^w.length*(w.length.factorial:Z):=by
   refine k3.2.trans ?_
   rw[show lt.length+cn=w.length by omega]
   have g2:B₁^lt.length*B₂^cn<=B₂^w.length:=by
    calc B₁^lt.length*B₂^cn<=B₂^lt.length*B₂^cn :=
     mul_le_mul_of_nonneg_right (pow_le_pow_left₀ k0.le u _) (by positivity)
     _ = B₂^(lt.length+cn):=(pow_add _ _ _).symm
     _ = B₂^w.length:=by rw[show lt.length+cn=w.length by omega]
   calc Kv'*B₁^lt.length*B₂^cn*(w.length.factorial:Z)
    _ = Kv'*(B₁^lt.length*B₂^cn)*(w.length.factorial:Z):=by ring
    _ ≤ Kv'*B₂^w.length*(w.length.factorial:Z):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g2 h5.le) (Nat.cast_nonneg _)
  have g5:=pow_le_pow_left₀ (sqrt_nonneg _) k6 2;rwa[sq_sqrt (setIntegral_nonneg (Zw (R/4)) fun _ _ => sq_nonneg _)] at g5
 let x:Z:=(2*max 1 (R/4)⁻¹)^(n+1)*sqrt (volume.real (Zn (n:=n) (R/4)));let h7:Z:=(x+1)*Kv'*(2*B₂)^(n+1)*((n+1).factorial:Z)
 have k2:0 < h7:=by positivity
 have i:∀(w₂ w₁:List (Fin (n+1))) (f:ES (Fin (n+1))->Z),
  ZF w₂ (ZF w₁ f)=ZF (w₂ ++ w₁) f:=by
  intro w₂ w₁ f;induction w₂ with
  | nil=>rfl
  | cons j w₂ ih=>simp only[List.cons_append,ZF,ih]
 have h9:∀(w:List (Fin (n+1))) (y:ES (Fin (n+1))),y∈Zn (R/4) →
  |ZF w v y| <= h7*(2*B₂)^w.length*(w.length.factorial:Z):=by
  intro w y hy;let Cw:Z:=Kv'*(2*B₂)^(n+1)*((n+1).factorial:Z)*(2*B₂)^w.length*(w.length.factorial:Z);have e:Zn (n:=n) (R/4)=Zk (fun k=>if k=Fin.last n then 0 else -(R/4)) (fun _ => R/4):=Zq (R/4)
  have k9:=YD (m:=n+1) (a:=fun k=>if k=Fin.last n then 0 else -(R/4)) (b:=fun _ => R/4) (L:=R/4) (C:=Cw) (by positivity) (fun k=>by split_ifs <;> linarith) (by positivity) (e ▸ (ZN (Zt R) z w).mono c) (fun w₂ _ => by rw[← e,i];exact(h6 (w₂ ++ w)).1)
   (fun w₂ hw₂=>by
    rw[← e,i]
    have h8:(w₂ ++ w).length<=(n+1)+w.length:=by simp;omega
    refine(h6 (w₂ ++ w)).2.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    have k7:B₂^(w₂ ++ w).length<=B₂^((n+1)+w.length):=pow_le_pow_right₀ p h8
    have k8:((w₂ ++ w).length.factorial:Z)<=(2:Z)^((n+1)+w.length)*((n+1).factorial:Z)*(w.length.factorial:Z):=by
     have h1:(w₂ ++ w).length.factorial<=((n+1)+w.length).factorial:=Nat.factorial_le h8;have h2:=Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (n+1) w.length);rw[Nat.add_sub_cancel_left] at h2;have h3:((n+1)+w.length).choose (n+1)<=2^((n+1)+w.length):=Nat.choose_le_two_pow _ _
     have h4:(w₂ ++ w).length.factorial<=2^((n+1)+w.length)*(n+1).factorial*w.length.factorial:=h1.trans (by rw[← h2];exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3))
     exact_mod_cast h4
    calc Kv'*B₂^(w₂ ++ w).length*((w₂ ++ w).length.factorial:Z)
     _ ≤ Kv'*B₂^((n+1)+w.length)*((2:Z)^((n+1)+w.length)*((n+1).factorial:Z)*(w.length.factorial:Z)):=mul_le_mul (mul_le_mul_of_nonneg_left k7 h5.le) k8 (by positivity) (by positivity)
     _ = Cw:=by dsimp[Cw];rw[pow_add,pow_add,mul_pow,mul_pow];ring)
   (e ▸ hy)
  rw[← e] at k9
  calc |ZF w v y| <= x*Cw:=by simpa[x,mul_assoc] using k9
   _ ≤ (x+1)*Cw:=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
   _ = h7*(2*B₂)^w.length*(w.length.factorial:Z):=by dsimp[h7,Cw];ring
 have s:∀(k:ℕ) (y:ES (Fin (n+1))),y∈Zn (R/4) →
  ‖iteratedFDeriv Z k v y‖<=h7*d^k*(k.factorial:Z):=by
  intro k y hy
  have g3:∀ idx:Fin k->Fin (n+1),
   ‖(iteratedFDeriv Z k v y) (fun r=>Zj (idx r))‖<=h7*(2*B₂)^k*(k.factorial:Z):=fun idx=>by
   rw[ZR (Zt (R/4)) (z.mono c) idx hy,norm_eq_abs];simpa[List.length_ofFn] using h9 (List.ofFn idx) y hy
  refine(Zg (iteratedFDeriv Z k v y) (by positivity) g3).trans_eq ?_
  dsimp[d];rw[mul_pow,mul_pow];ring
 exact Zi (Zt (R/4)) (Zz (R/4)) (ZA (by positivity:0 < R/4)) (z.mono c) k2 k4 s
lemma Wi {n:ℕ} {R lam0 Lam0 M_A B_A:Z}
 (hR:0 < R) (hlam0:0 < lam0) (hLam0:0 < Lam0) (hMA:0 < M_A) (hBA:0 < B_A)
 {A:ES (Fin (n+1))->Fin (n+1)->Fin (n+1)->Z}
 (hA_symm:∀ y∈Zl R,∀ a b,A y a b=A y b a)
 (hA_smooth:∀ a b,CD ∞ (fun y=>A y a b) (Zl R))
 (hA_ellip:∀ y∈Zl R,∀ ξ:Fin (n+1)->Z,lam0*(∑ a,(ξ a)^2)<=∑ a,∑ b,A y a b*ξ a*ξ b/\∑ a,∑ b,A y a b*ξ a*ξ b<=Lam0*(∑ a,(ξ a)^2))
 (hA_cauchy:∀ a b,∀ w:List (Fin (n+1)),∀ y∈Zl R,
  |ZF w (fun z=>A z a b) y| <= M_A*B_A^w.length*(w.length.factorial:Z)) :
 ∃ ρ:Z,0 < ρ/\∀(v:ES (Fin (n+1))->Z),CO v (Zo (R/2))->(∀ y∈Zo (R/2),y (Fin.last n)=0->v y=0)->CD ∞ v (Zn R)->(∀(ζ:ES (Fin (n+1))->Z) (δ:Z),0 < δ->CD 1 ζ (Zn R)->(∀ y∈Zn R,((∃ j:Fin n,R - δ <= |y j.castSucc|)\/y (Fin.last n)<=δ\/R - δ<=y (Fin.last n))->ζ y=0)->∫ y in Zn R,∑ a:Fin (n+1),∑ b:Fin (n+1),A y a b*ZE b v y*ZE a ζ y=0)->∃ V:ES (Fin (n+1))->Z,AO V (Metric.ball 0 ρ)/\∀ y∈Metric.ball 0 ρ∩Zn (R/4),V y=v y:=by
 rcases Wa hR hlam0 hLam0 hMA hBA hA_symm hA_smooth hA_ellip hA_cauchy with
  ⟨Λ₁,hΛ₁_pos,htan_all⟩
 have hq:∀ y∈Zl R,lam0<=A y (Fin.last n) (Fin.last n):=fun y hy=>by
  let g2:Fin (n+1)->Z:=Pi.single (Fin.last n) 1;have h:=(hA_ellip y hy g2).1
  have h1:∑ a:Fin (n+1),(g2 a)^2=1:=by simp[g2,Pi.single_apply]
  have h2:∑ a:Fin (n+1),∑ b:Fin (n+1),A y a b*g2 a*g2 b=A y (Fin.last n) (Fin.last n):=by simp[g2,Pi.single_apply]
  rw[h1,h2,mul_one] at h;exact h
 rcases Wd hlam0 hMA hBA (hA_smooth (Fin.last n) (Fin.last n)) hq (hA_cauchy (Fin.last n) (Fin.last n)) with⟨hB_inv_pos,hc0_sm,hc0_cauchy⟩;let kq:Z:=(2*M_A/lam0+2)*B_A;let c0:ES (Fin (n+1))->Z:=fun y=>(A y (Fin.last n) (Fin.last n))⁻¹
 let P:Fin (n+1)->Fin (n+1)->ES (Fin (n+1))->Z:=fun a b y=>-(c0 y*A y a b)
 let Q:Fin (n+1)->ES (Fin (n+1))->Z:=fun b y=>-(c0 y*∑ a:Fin (n+1),ZE a (fun z=>A z a b) y)
 let h9:Z:=(1/lam0)*max M_A (((n+1:ℕ):Z)*M_A*(2*B_A));let h4:Z:=2*max kq (2*B_A)
 have hr:0 < h9:=by positivity
 have q5:0 < h4:=by positivity
 have hx:∀ a b,CD ∞ (P a b) (Zl R):=fun a b=>(hc0_sm.mul (hA_smooth a b)).neg
 have ka:∀ b,CD ∞ (Q b) (Zl R):=fun b=>(hc0_sm.mul (ContDiffOn.sum fun a _ => ZM (Zs R) (hA_smooth a b) a)).neg
 have v4:∀ a b (w:List (Fin (n+1))) (y:ES (Fin (n+1))),y∈Zl R →
  |ZF w (P a b) y| <= h9*h4^w.length*(w.length.factorial:Z):=by
  intro a b w y hy
  have u7:∀(l:List (Fin (n+1))) (f:ES (Fin (n+1))->Z),
   CD ∞ f (Zl R)->∀ z∈Zl R,ZF l (fun u=>-f u) z=-ZF l f z:=fun l=>by
   induction l with
   | nil=>intro _ _ _ _;rfl
   | cons i l ihl =>
    intro f hf z hz;simp only[ZF]
    rw[ZO (Zs R) (ihl f hf) hz i,
     show (fun u=>-ZF l f u)=fun u=>(-1:Z)*ZF l f u by ext u;ring,
     ZJ (-1) (((ZN (Zs R) hf l).differentiableOn (by simp)).differentiableAt ((Zs R).mem_nhds hz))]
    ring
  rw[u7 w (fun z=>c0 z*A z a b) (hc0_sm.mul (hA_smooth a b)) y hy,abs_neg]
  have hm:=We (by positivity:0 < 1/lam0) hB_inv_pos hMA hBA hc0_sm (hA_smooth a b) hc0_cauchy (hA_cauchy a b) w y hy
  refine hm.trans ?_
  have h1:(1/lam0)*M_A<=h9:=mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have h2:2*max kq B_A<=h4:=by dsimp[h4];gcongr;linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 _) (by positivity) hr.le) (Nat.cast_nonneg _)
 have v5:∀ b (w:List (Fin (n+1))) (y:ES (Fin (n+1))),y∈Zl R →
  |ZF w (Q b) y| <= h9*h4^w.length*(w.length.factorial:Z):=by
  intro b w y hy
  have u7:∀(l:List (Fin (n+1))) (f:ES (Fin (n+1))->Z),
   CD ∞ f (Zl R)->∀ z∈Zl R,ZF l (fun u=>-f u) z=-ZF l f z:=fun l=>by
   induction l with
   | nil=>intro _ _ _ _;rfl
   | cons i l ihl =>
    intro f hf z hz;simp only[ZF]
    rw[ZO (Zs R) (ihl f hf) hz i,
     show (fun u=>-ZF l f u)=fun u=>(-1:Z)*ZF l f u by ext u;ring,
     ZJ (-1) (((ZN (Zs R) hf l).differentiableOn (by simp)).differentiableAt ((Zs R).mem_nhds hz))]
    ring
  let sumA:ES (Fin (n+1))->Z:=fun z=>∑ a:Fin (n+1),ZE a (fun u=>A u a b) z
  have v8:CD ∞ sumA (Zl R):=ContDiffOn.sum fun a _ => ZM (Zs R) (hA_smooth a b) a
  have v9:∀ l:List (Fin (n+1)),∀ z∈Zl R,
   |ZF l sumA z| <= (((n+1:ℕ):Z)*M_A*(2*B_A))*(2*B_A)^l.length*(l.length.factorial:Z):=by
   intro l z hz
   have g0:∀(l':List (Fin (n+1))) (z':ES (Fin (n+1))),z'∈Zl R →
    ZF l' sumA z'=∑ a:Fin (n+1),ZF (l' ++ [a]) (fun u=>A u a b) z':=by
    intro l';induction l' with
    | nil=>intro z' _;rfl
    | cons i l' ihl =>
     intro z' gu;simp only[ZF,List.cons_append]
     rw[ZO (Zs R) ihl gu i,ZL Finset.univ (fun a _ => ((ZN (Zs R) (hA_smooth a b) (l' ++ [a])).differentiableOn (by simp)).differentiableAt ((Zs R).mem_nhds gu)) i]
   rw[g0 l z hz]
   calc |∑ a:Fin (n+1),ZF (l ++ [a]) (fun u=>A u a b) z|
    _ ≤ ∑ a:Fin (n+1),|ZF (l ++ [a]) (fun u=>A u a b) z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a:Fin (n+1),M_A*B_A^(l.length+1)*((l.length+1).factorial:Z):=Finset.sum_le_sum fun a _ => by simpa using hA_cauchy a b (l ++ [a]) z hz
    _ = ((n+1:ℕ):Z)*M_A*B_A^(l.length+1)*((l.length+1).factorial:Z):=by rw[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
    _ ≤ (((n+1:ℕ):Z)*M_A*(2*B_A))*(2*B_A)^l.length*(l.length.factorial:Z):=by
     have u8:((l.length+1).factorial:Z)<=(2:Z)^(l.length+1)*(l.length.factorial:Z):=by
      rw[Nat.factorial_succ,Nat.cast_mul];have qe:l.length+1<=2^(l.length+1):=le_of_lt (Nat.lt_two_pow_self)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast qe) (Nat.cast_nonneg _)
     calc ((n+1:ℕ):Z)*M_A*B_A^(l.length+1)*((l.length+1).factorial:Z)
      _ ≤ ((n+1:ℕ):Z)*M_A*B_A^(l.length+1)*((2:Z)^(l.length+1)*(l.length.factorial:Z)):=mul_le_mul_of_nonneg_left u8 (by positivity)
      _ = (((n+1:ℕ):Z)*M_A*(2*B_A))*(2*B_A)^l.length*(l.length.factorial:Z):=by rw[pow_succ',pow_succ',mul_pow];ring
  rw[u7 w (fun z=>c0 z*sumA z) (hc0_sm.mul v8) y hy,abs_neg]
  have hm:=We (by positivity:0 < 1/lam0) hB_inv_pos (by positivity) (by positivity) hc0_sm v8 hc0_cauchy v9 w y hy
  refine hm.trans ?_
  have h1:(1/lam0)*(((n+1:ℕ):Z)*M_A*(2*B_A))<=h9:=mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (Nat.cast_nonneg _)
 let d:Z:=max (max 1 (Λ₁/(R/8))) (2*h4);have g1:1<=d:=(le_max_left _ _).trans (le_max_left _ _);have k8:0 < d:=lt_of_lt_of_le zero_lt_one g1;have hb:Λ₁/(R/8)<=d:=(le_max_right _ _).trans (le_max_left _ _);have hd:2*h4<=d:=le_max_right _ _;let c:Z:=max (2*d) (8*((n+1:ℕ):Z)^2*h9*d+1)
 have h5:d<=c:=(by linarith:d<=2*d).trans (le_max_left _ _)
 have k2:0 < c:=lt_of_lt_of_le k8 h5;have g8:1<=c:=g1.trans h5
 have kd:8*((n+1:ℕ):Z)^2*h9*d<=c:=(by linarith:8*((n+1:ℕ):Z)^2*h9*d<=_).trans (le_max_right _ _)
 let hs:Z:=2*((n+1:ℕ):Z)*c
 have qb:0 < hs:=by positivity
 let ρ:Z:=1/(2*hs)
 refine⟨ρ,by positivity,fun v hv_cont hv_zero hv_sm hv_weak=>?_⟩
 rcases htan_all v hv_cont hv_zero hv_sm hv_weak with⟨Kv,qd,kk⟩
 have ks:IntegrableOn (fun y=>(v y)^2) (Zn (R/4)) volume:=((hv_cont.pow 2).integrableOn_compact (ZC (R/2))).mono_set fun y ⟨ht,hs0,hsr⟩=>⟨fun j=>(ht j).le.trans (by linarith),hs0.le,hsr.le.trans (by linarith)⟩
 let Kv':Z:=max (Kv/(R/8)) (sqrt (∫ y in Zn (R/4),(v y)^2)+1)
 have g6:0 < Kv':=lt_of_lt_of_le (by positivity) (le_max_left _ _)
 have k5:Zn (n:=n) (R/4)⊆Zn R:=fun y ⟨ht,hs0,hsr⟩=>⟨fun j=>(ht j).trans (by linarith),hs0,hsr.trans (by linarith)⟩
 have k1:Zn (n:=n) (R/4)⊆Zl R:=fun y ⟨ht,hs0,hsr⟩ i=>by refine Fin.lastCases ?_ (fun j=>(ht j).trans (by linarith)) i;rw[abs_of_pos hs0];linarith
 let m:Finset (Fin (n+1) × Fin (n+1)):=Finset.univ.erase (Fin.last n,Fin.last n)
 have v6:∀ y∈Zn (n:=n) R,
  ZE (Fin.last n) (ZE (Fin.last n) v) y=∑ p∈m,P p.1 p.2 y*ZE p.1 (ZE p.2 v) y+∑ b:Fin (n+1),Q b y*ZE b v y:=by
  intro y hy;have h0:=Wc hR hA_smooth hv_sm hv_weak y hy
  have u4:y∈Zl R:=fun i=>by refine Fin.lastCases ?_ (fun j=>hy.1 j) i;rw[abs_of_pos hy.2.1];exact hy.2.2
  have kl:0 < A y (Fin.last n) (Fin.last n):=lt_of_lt_of_le hlam0 (hq y u4)
  have kw:∑ a:Fin (n+1),∑ b:Fin (n+1),A y a b*ZE a (ZE b v) y =
   A y (Fin.last n) (Fin.last n)*ZE (Fin.last n) (ZE (Fin.last n) v) y+∑ p∈m,A y p.1 p.2*ZE p.1 (ZE p.2 v) y:=by
   rw[← Finset.sum_product'];exact(Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last n,Fin.last n))).symm
  have km:∑ a:Fin (n+1),∑ b:Fin (n+1),(ZE a (fun z=>A z a b) y*ZE b v y+A y a b*ZE a (ZE b v) y) =
   (∑ b:Fin (n+1),(∑ a:Fin (n+1),ZE a (fun z=>A z a b) y)*ZE b v y)+∑ a:Fin (n+1),∑ b:Fin (n+1),A y a b*ZE a (ZE b v) y:=by
   simp_rw [Finset.sum_add_distrib];congr 1
   rw[Finset.sum_comm];refine Finset.sum_congr rfl fun b _ => by rw[Finset.sum_mul]
  rw[km,kw] at h0
  have gw:A y (Fin.last n) (Fin.last n)*ZE (Fin.last n) (ZE (Fin.last n) v) y=-(∑ p∈m,A y p.1 p.2*ZE p.1 (ZE p.2 v) y+∑ b:Fin (n+1),(∑ a:Fin (n+1),ZE a (fun z=>A z a b) y)*ZE b v y):=by linarith
  calc ZE (Fin.last n) (ZE (Fin.last n) v) y
   _ = c0 y*(A y (Fin.last n) (Fin.last n)*ZE (Fin.last n) (ZE (Fin.last n) v) y):=by dsimp[c0];field_simp[kl.ne']
   _ = ∑ p∈m,P p.1 p.2 y*ZE p.1 (ZE p.2 v) y +
    ∑ b:Fin (n+1),Q b y*ZE b v y:=by
    rw[gw,mul_neg,mul_add,neg_add,Finset.mul_sum,Finset.mul_sum,← Finset.sum_neg_distrib,← Finset.sum_neg_distrib];congr 1
    · refine Finset.sum_congr rfl fun p _ => by dsimp[P];ring
    · refine Finset.sum_congr rfl fun b _ => by dsimp[Q];ring
 have ke:∀(q:ℕ) (w_tan:List (Fin n)),
  let W:List (Fin (n+1)):=List.replicate q (Fin.last n) ++ w_tan.map Fin.castSucc
  IntegrableOn (fun y=>(ZF W v y)^2) (Zn (R/4)) volume ∧
  sqrt (∫ y in Zn (R/4),(ZF W v y)^2)<=Kv'*d^w_tan.length*c^q*((w_tan.length+q).factorial:Z):=by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
   intro w_tan;dsimp only
   cases q with
   | zero =>
    simp only[List.replicate_zero,List.nil_append,pow_zero,mul_one,add_zero]
    cases w_tan with
    | nil =>
     simp only[List.map_nil,ZF,List.length_nil,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one];refine⟨ks,?_⟩
     exact(by linarith:sqrt (∫ y in Zn (R/4),(v y)^2)<=sqrt (∫ y in Zn (R/4),(v y)^2)+1).trans (le_max_right _ _)
    | cons i w' =>
     have ht:=kk w' i.castSucc;refine⟨ht.1,?_⟩
     have u5:=sqrt_le_sqrt ht.2
     rw[sqrt_sq (by positivity)] at u5
     refine u5.trans ?_
     have kn:(w'.length.factorial:Z)<=((w'.length+1).factorial:Z):=by
      exact_mod_cast Nat.factorial_le (Nat.le_succ _)
     have ko:Kv*Λ₁^w'.length/(R/8)^(w'.length+1)<=Kv'*d^(w'.length+1):=by
      rw[pow_succ' (R/8),pow_succ' d,show Kv*Λ₁^w'.length/((R/8)*(R/8)^w'.length)=(Kv/(R/8))*(Λ₁/(R/8))^w'.length by rw[div_pow Λ₁ (R/8),mul_div_mul_comm]]
      calc (Kv/(R/8))*(Λ₁/(R/8))^w'.length
       _ ≤ Kv'*d^w'.length:=mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity) hb _) (by positivity) g6.le
       _ ≤ Kv'*(d*d^w'.length):=mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) g1) g6.le
     simp only[List.length_cons]
     exact(show Kv*Λ₁^w'.length*(w'.length.factorial:Z)/(R/8)^(w'.length+1)=(Kv*Λ₁^w'.length/(R/8)^(w'.length+1))*(w'.length.factorial:Z) by ring) ▸ mul_le_mul ko kn (Nat.cast_nonneg _) (by positivity)
   | succ q' =>
    cases q' with
    | zero =>
     have ht:=kk w_tan (Fin.last n);simp only[zero_add,List.replicate_one,List.singleton_append,ZF,pow_one];refine⟨ht.1,?_⟩
     have u5:=sqrt_le_sqrt ht.2
     rw[sqrt_sq (by positivity)] at u5
     refine u5.trans ?_
     have kn:(w_tan.length.factorial:Z)<=((w_tan.length+1).factorial:Z):=by
      exact_mod_cast Nat.factorial_le (Nat.le_succ _)
     have ko:Kv*Λ₁^w_tan.length/(R/8)^(w_tan.length+1)<=Kv'*d^w_tan.length*c:=by
      rw[pow_succ' (R/8),show Kv*Λ₁^w_tan.length/((R/8)*(R/8)^w_tan.length)=(Kv/(R/8))*(Λ₁/(R/8))^w_tan.length by rw[div_pow Λ₁ (R/8),mul_div_mul_comm]]
      calc (Kv/(R/8))*(Λ₁/(R/8))^w_tan.length
       _ ≤ Kv'*d^w_tan.length:=mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity) hb _) (by positivity) g6.le
       _ ≤ Kv'*d^w_tan.length*c:=le_mul_of_one_le_right (by positivity) g8
     exact(show Kv*Λ₁^w_tan.length*(w_tan.length.factorial:Z)/(R/8)^(w_tan.length+1)=(Kv*Λ₁^w_tan.length/(R/8)^(w_tan.length+1))*(w_tan.length.factorial:Z) by ring) ▸ mul_le_mul ko kn (Nat.cast_nonneg _) (by positivity)
    | succ q0 =>
     let k:ℕ:=w_tan.length;let W0:List (Fin (n+1)):=List.replicate q0 (Fin.last n) ++ w_tan.map Fin.castSucc;let N:ℕ:=k+q0
     have u9:W0.length=N:=by dsimp[W0,N,k];simp;omega
     let wf:Fin N->Fin (n+1):=fun r=>W0.get (r.cast u9.symm)
     have u0:List.ofFn wf=W0:=by refine List.ext_get (by simp[u9]) fun i hi1 hi2=>?_;simp[wf]
     have k9:∀(l₁ l₂:List (Fin (n+1))) (f:ES (Fin (n+1))->Z),
      ZF (l₁ ++ l₂) f=ZF l₁ (ZF l₂ f):=by
      intro l₁ l₂ f;induction l₁ with
      | nil=>rfl
      | cons a l₁ ihl=>simp only[List.cons_append,ZF,ihl]
     have kf:(List.replicate (q0+2) (Fin.last n) ++ w_tan.map Fin.castSucc).Perm
      (W0 ++ [Fin.last n,Fin.last n]):=by
      have gx:List.replicate (q0+2) (Fin.last n)=List.replicate q0 (Fin.last n) ++ [Fin.last n,Fin.last n]:=by rw[show q0+2=q0+1+1 from rfl,List.replicate_succ',List.replicate_succ',List.append_assoc];rfl
      rw[gx,List.append_assoc];dsimp[W0];rw[List.append_assoc];exact List.Perm.append_left _ (List.perm_append_comm (l₁:=[Fin.last n,Fin.last n]))
     have he:∀ l:List (Fin (n+1)),
      ∃(c_norm:ℕ) (l_tan:List (Fin n)),c_norm=l.count (Fin.last n)/\c_norm+l_tan.length=l.length/\l.Perm (List.replicate c_norm (Fin.last n) ++ l_tan.map Fin.castSucc):=by
      intro l;induction l with
      | nil=>exact⟨0,[],rfl,rfl,List.Perm.refl _⟩
      | cons a l ihl =>
       rcases ihl with⟨cn,lt,kr,qa,v7⟩;refine Fin.lastCases ?_ (fun j=>?_) a
       · refine⟨cn+1,lt,by simp[List.count_cons,kr],by simp;omega,?_⟩
         simpa[List.replicate_succ] using v7.cons (Fin.last n)
       · refine⟨cn,j :: lt,by simp[List.count_cons,Fin.castSucc_ne_last j,kr],by simp;omega,?_⟩
         refine(v7.cons j.castSucc).trans ?_
         simpa[List.map_cons] using List.perm_middle.symm
     have q6:∀ l:List (Fin (n+1)),l.count (Fin.last n)<=q0+1->IntegrableOn (fun y=>(ZF l v y)^2) (Zn (R/4)) volume ∧
      sqrt (∫ y in Zn (R/4),(ZF l v y)^2)<=Kv'*d^(l.length - l.count (Fin.last n))*c^(l.count (Fin.last n))*(l.length.factorial:Z):=by
      intro l qn;rcases he l with⟨cn,lt,kr,qa,v7⟩
      have kg:=ih cn (by omega) lt
      have gr:∀ y∈Zn (n:=n) (R/4),ZF l v y =
       ZF (List.replicate cn (Fin.last n) ++ lt.map Fin.castSucc) v y:=fun y hy =>
       X3 (Zt R) hv_sm v7 y (k5 hy)
      have kx:IntegrableOn (fun y=>(ZF l v y)^2) (Zn (R/4)) volume:=kg.1.congr_fun (fun y hy=>by rw[gr y hy]) (Zw (R/4))
      refine⟨kx,?_⟩
      rw[setIntegral_congr_fun (Zw (R/4)) (fun y hy=>by rw[gr y hy])]
      have ky:lt.length=l.length - l.count (Fin.last n):=by omega
      have kt:lt.length+cn=l.length:=by omega
      have gs:=kg.2;rw[kt,ky] at gs
      exact gs.trans_eq (by rw[kr])
     let h7:Fin (n+1) × Fin (n+1)->Finset (Fin N)->ES (Fin (n+1))->Z:=fun p S y=>ZF ((S.sort (· ≤ ·)).map wf) (P p.1 p.2) y*ZF (((Sᶜ.sort (· ≤ ·)).map wf) ++ [p.1,p.2]) v y
     let h8:Fin (n+1)->Finset (Fin N)->ES (Fin (n+1))->Z:=fun b S y=>ZF ((S.sort (· ≤ ·)).map wf) (Q b) y*ZF (((Sᶜ.sort (· ≤ ·)).map wf) ++ [b]) v y
     have kb:∀ y∈Zn (n:=n) (R/4),
      ZF (List.replicate (q0+2) (Fin.last n) ++ w_tan.map Fin.castSucc) v y=(∑ p∈m,∑ S:Finset (Fin N),h7 p S y)+∑ b:Fin (n+1),∑ S:Finset (Fin N),h8 b S y:=by
      intro y hy;have u4:y∈Zn R:=k5 hy;rw[X3 (Zt R) hv_sm kf y u4,k9]
      have ho:∀(l:List (Fin (n+1))) (f₁ f₂:ES (Fin (n+1))->Z),
       (∀ z∈Zn R,f₁ z=f₂ z)->∀ z∈Zn R,ZF l f₁ z=ZF l f₂ z:=fun l=>by
       induction l with
       | nil=>intro _ _ h z hz;exact h z hz
       | cons a l ihl=>intro f₁ f₂ h z hz;exact ZO (Zt R) (ihl f₁ f₂ h) hz a
      have g0:∀ {ι:Type} (s:Finset ι) (l:List (Fin (n+1))) (ff:ι->ES (Fin (n+1))->Z),(∀ i∈s,CD ∞ (ff i) (Zn R))->∀ z∈Zn R,
       ZF l (fun u=>∑ i∈s,ff i u) z=∑ i∈s,ZF l (ff i) z:=fun s l=>by
       induction l with
       | nil=>intro _ _ _ _;rfl
       | cons a l ihl =>
        intro ff gv z hz;simp only[ZF]
        rw[ZO (Zt R) (ihl ff gv) hz a,ZL s (fun i hi=>((ZN (Zt R) (gv i hi) l).differentiableOn (by simp)).differentiableAt ((Zt R).mem_nhds hz)) a]
      have kh:∀(l:List (Fin (n+1))) (f₁ f₂:ES (Fin (n+1))->Z),CD ∞ f₁ (Zn R)->CD ∞ f₂ (Zn R)->∀ z∈Zn R,
       ZF l (fun u=>f₁ u+f₂ u) z=ZF l f₁ z+ZF l f₂ z:=fun l=>by
       induction l with
       | nil=>intro _ _ _ _ _ _;rfl
       | cons a l ihl =>
        intro f₁ f₂ gi gj z hz;simp only[ZF]
        rw[ZO (Zt R) (ihl f₁ f₂ gi gj) hz a,ZH (((ZN (Zt R) gi l).differentiableOn (by simp)).differentiableAt ((Zt R).mem_nhds hz)) (((ZN (Zt R) gj l).differentiableOn (by simp)).differentiableAt ((Zt R).mem_nhds hz))]
      have k6:Zn (n:=n) R⊆Zl R:=fun z ⟨ht,hs0,hsr⟩ i=>by refine Fin.lastCases ?_ (fun j=>ht j) i;rw[abs_of_pos hs0];exact hsr
      have kz:∀ p∈m,CD ∞ (fun z=>P p.1 p.2 z*ZE p.1 (ZE p.2 v) z) (Zn R):=fun p _ => ((hx p.1 p.2).mono k6).mul (ZM (Zt R) (ZM (Zt R) hv_sm p.2) p.1)
      have ga:∀ b:Fin (n+1),CD ∞ (fun z=>Q b z*ZE b v z) (Zn R):=fun b=>((ka b).mono k6).mul (ZM (Zt R) hv_sm b)
      have gk:=g0 m W0 (fun p z=>P p.1 p.2 z*ZE p.1 (ZE p.2 v) z) kz y u4
      have gl:=g0 Finset.univ W0 (fun b z=>Q b z*ZE b v z) (fun b _ => ga b) y u4
      rw[ho W0 (ZF [Fin.last n,Fin.last n] v) _ v6 y u4,kh W0 _ _ (ContDiffOn.sum kz) (ContDiffOn.sum fun b _ => ga b) y u4,gk,gl]
      congr 1
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw[← u0,Wb (Zt R) wf ((hx p.1 p.2).mono k6) (ZM (Zt R) (ZM (Zt R) hv_sm p.2) p.1) y u4]
        refine Finset.sum_congr rfl fun S _ => by dsimp[h7];rw[k9];rfl
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw[← u0,Wb (Zt R) wf ((ka b).mono k6) (ZM (Zt R) hv_sm b) y u4]
        refine Finset.sum_congr rfl fun S _ => by dsimp[h8];rw[k9];rfl
     have k0:∀ S:Finset (Fin N),(((Sᶜ.sort (· ≤ ·)).map wf).count (Fin.last n))<=q0 ∧
      ((((Sᶜ.sort (· ≤ ·)).map wf).length - ((Sᶜ.sort (· ≤ ·)).map wf).count (Fin.last n))<=k) :=
      fun S=>Wf w_tan rfl W0 rfl N rfl u9 wf u0 S
     let Target:Z:=Kv'*d^k*c^(q0+2)*((k+(q0+2)).factorial:Z)
     have q7:0 < Target:=by positivity
     have g9:∀ p∈m,∀ S:Finset (Fin N),IntegrableOn (fun y=>(h7 p S y)^2) (Zn (R/4)) volume/\CO (h7 p S) (Zn (R/4)) ∧
      sqrt (∫ y in Zn (R/4),(h7 p S y)^2)<=h9*(d/c)*(1/2:Z)^S.card*(S.card.factorial:Z)*((N - S.card+2).factorial:Z)/((k+(q0+2)).factorial:Z)*Target:=by
      intro p hp S;let L:=((Sᶜ.sort (· ≤ ·)).map wf) ++ [p.1,p.2]
      have gm:p.1≠Fin.last n\/p.2≠Fin.last n:=by
       by_contra hall;push Not at hall
       exact(Finset.mem_erase.1 hp).1 (Prod.ext hall.1 hall.2)
      have ki:([p.1,p.2]:List (Fin (n+1))).count (Fin.last n)<=1:=by
       simp only[List.count_cons,List.count_nil,beq_iff_eq]
       rcases gm with h1 | h2
       · rw[if_neg h1];split_ifs <;> omega
       · rw[if_neg h2];split_ifs <;> omega
      have hg:L.count (Fin.last n)<=q0+1:=by dsimp[L];rw[List.count_append];linarith[(k0 S).1,ki]
      have hh:=q6 L hg;have hu:CO (ZF ((S.sort (· ≤ ·)).map wf) (P p.1 p.2)) (Zn (R/4)):=(ZN (Zs R) (hx p.1 p.2) _).continuousOn.mono k1;have g3:CO (ZF L v) (Zn (R/4)):=(ZN (Zt R) hv_sm L).continuousOn.mono k5;let k4:Z:=h9*h4^S.card*(S.card.factorial:Z)
      have g4:0<=k4:=by positivity
      have u1:IntegrableOn (fun y=>(h7 p S y)^2) (Zn (R/4)) volume:=by
       refine(hh.1.const_mul (k4^2)).mono' (((hu.mul g3).pow 2).aestronglyMeasurable (Zw (R/4))) ?_
       filter_upwards[ae_restrict_mem (Zw (R/4))] with y hy
       rw[norm_eq_abs,abs_of_nonneg (sq_nonneg _),show h7 p S y^2=(ZF ((S.sort (· ≤ ·)).map wf) (P p.1 p.2) y)^2*(ZF L v y)^2 by dsimp[h7,L];ring]
       have gb:(ZF ((S.sort (· ≤ ·)).map wf) (P p.1 p.2) y)^2<=k4^2:=by rw[← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (by simpa[Finset.length_sort] using v4 p.1 p.2 ((S.sort (· ≤ ·)).map wf) y (k1 hy)) 2
       exact mul_le_mul_of_nonneg_right gb (sq_nonneg _)
      refine⟨u1,hu.mul g3,?_⟩
      have v0:∫ y in Zn (R/4),(h7 p S y)^2<=k4^2*∫ y in Zn (R/4),(ZF L v y)^2:=by
       rw[← integral_const_mul];refine setIntegral_mono_on u1 (hh.1.const_mul (k4^2)) (Zw (R/4)) fun y hy=>?_
       rw[show h7 p S y^2=(ZF ((S.sort (· ≤ ·)).map wf) (P p.1 p.2) y)^2*(ZF L v y)^2 by dsimp[h7,L];ring]
       have gb:(ZF ((S.sort (· ≤ ·)).map wf) (P p.1 p.2) y)^2<=k4^2:=by rw[← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (by simpa[Finset.length_sort] using v4 p.1 p.2 ((S.sort (· ≤ ·)).map wf) y (k1 hy)) 2
       exact mul_le_mul_of_nonneg_right gb (sq_nonneg _)
      have u5:sqrt (∫ y in Zn (R/4),(h7 p S y)^2) ≤
       k4*(Kv'*d^(L.length - L.count (Fin.last n))*c^(L.count (Fin.last n))*(L.length.factorial:Z)):=by
       calc sqrt (∫ y in Zn (R/4),(h7 p S y)^2)
        _ ≤ sqrt (k4^2*∫ y in Zn (R/4),(ZF L v y)^2):=sqrt_le_sqrt v0
        _ = k4*sqrt (∫ y in Zn (R/4),(ZF L v y)^2):=by rw[sqrt_mul (sq_nonneg _),sqrt_sq g4]
        _ ≤ _ := mul_le_mul_of_nonneg_left hh.2 g4
      refine u5.trans ?_
      have u6:L.length=N - S.card+2:=by dsimp[L];simp[Finset.length_sort,Finset.card_compl,Fintype.card_fin]
      let nL:=L.count (Fin.last n);let tL:=L.length - nL
      have qc:tL+nL=N - S.card+2:=by dsimp[tL,nL];rw[Nat.sub_add_cancel List.count_le_length,u6]
      have q1:h4^S.card*(d^tL*c^nL)<=(d/c)*(1/2:Z)^S.card*(d^k*c^(q0+2)):=by
       let h3:=((Sᶜ.sort (· ≤ ·)).map wf).count (Fin.last n);let h6:=((Sᶜ.sort (· ≤ ·)).map wf).length - h3;let u2:=([p.1,p.2]:List (Fin (n+1))).count (Fin.last n);let v1:=2 - u2
       have q2:nL=h3+u2:=by dsimp[nL,h3,u2,L];exact List.count_append
       have hj:tL=h6+v1:=by
        have h1:h3<=((Sᶜ.sort (· ≤ ·)).map wf).length:=List.count_le_length
        have hk:L.length=((Sᶜ.sort (· ≤ ·)).map wf).length+2:=by dsimp[L];simp
        dsimp only[tL,h6,v1];rw[hk,q2];omega
       let e:=q0 - h3;let x:=k - h6;have v2:h3+e=q0:=Nat.add_sub_cancel' (k0 S).1;have v3:h6+x=k:=Nat.add_sub_cancel' (k0 S).2
       have hl:x+e=S.card:=by
        have g5:((Sᶜ.sort (· ≤ ·)).map wf).length=N - S.card:=by simp[Finset.length_sort,Finset.card_compl,Fintype.card_fin]
        have gn:S.card<=N:=by simpa using S.card_le_univ
        have h1:h3<=N - S.card:=by rw[← g5];exact List.count_le_length
        dsimp[e,x,h6];rw[g5];dsimp[N] at *;omega
       have gc:d^v1*c^u2<=(d/c)*c^2:=by
        have qf:u2=0\/u2=1:=by omega
        rcases qf with h0 | h1
        · have qg:v1=2:=by omega
          rw[h0,qg,pow_zero,mul_one,show (d/c)*c^2=d*c by field_simp[k2.ne']]
          rw[sq];exact mul_le_mul_of_nonneg_left h5 k8.le
        · have qh:v1=1:=by omega
          rw[h1,qh,pow_one,pow_one,show (d/c)*c^2=d*c by field_simp[k2.ne']]
       have hn:h4^S.card<=(1/2:Z)^S.card*(d^x*c^e):=by
        have h1:h4<=(1/2:Z)*d:=by linarith[hd]
        have h2:h4<=(1/2:Z)*c:=h1.trans (mul_le_mul_of_nonneg_left h5 (by norm_num))
        rw[← hl,pow_add,pow_add]
        calc h4^x*h4^e
         _ ≤ ((1/2:Z)*d)^x*((1/2:Z)*c)^e:=mul_le_mul (pow_le_pow_left₀ q5.le h1 _) (pow_le_pow_left₀ q5.le h2 _) (by positivity) (by positivity)
         _ = (1/2:Z)^x*(1/2:Z)^e*(d^x*c^e):=by rw[mul_pow,mul_pow];ring
       calc h4^S.card*(d^tL*c^nL)
        _ = h4^S.card*(d^h6*c^h3)*(d^v1*c^u2):=by rw[hj,q2,pow_add,pow_add];ring
        _ ≤ ((1/2:Z)^S.card*(d^x*c^e))*(d^h6*c^h3)*((d/c)*c^2):=mul_le_mul (mul_le_mul_of_nonneg_right hn (by positivity)) gc (by positivity) (by positivity)
        _ = (d/c)*(1/2:Z)^S.card*((d^h6*d^x)*(c^h3*c^e*c^2)):=by ring
        _ = (d/c)*(1/2:Z)^S.card*(d^k*c^(q0+2)):=by rw[← pow_add,v3,← pow_add,v2,← pow_add]
      have u3:(0:Z) < ((k+(q0+2)).factorial:Z):=by positivity
      dsimp[k4,Target]
      have go:h9*h4^S.card*(S.card.factorial:Z) *
       (Kv'*d^tL*c^nL*(L.length.factorial:Z)) =
       h9*Kv'*(S.card.factorial:Z)*((N - S.card+2).factorial:Z)*(h4^S.card*(d^tL*c^nL)):=by rw[u6];ring
      have kc:h9*(d/c)*(1/2:Z)^S.card*(S.card.factorial:Z)*((N - S.card+2).factorial:Z) /
       ((k+(q0+2)).factorial:Z)*(Kv'*d^k*c^(q0+2)*((k+(q0+2)).factorial:Z)) =
       h9*Kv'*(S.card.factorial:Z)*((N - S.card+2).factorial:Z)*((d/c)*(1/2:Z)^S.card*(d^k*c^(q0+2))):=by
       field_simp[u3.ne']
      change h9*h4^S.card*(S.card.factorial:Z)*(Kv'*d^tL*c^nL*(L.length.factorial:Z))<=_;rw[go,kc]
      exact mul_le_mul_of_nonneg_left q1 (by positivity)
     have q3:∀ b:Fin (n+1),∀ S:Finset (Fin N),IntegrableOn (fun y=>(h8 b S y)^2) (Zn (R/4)) volume/\CO (h8 b S) (Zn (R/4)) ∧
      sqrt (∫ y in Zn (R/4),(h8 b S y)^2)<=h9*(d/c)*(1/2:Z)^S.card*(S.card.factorial:Z)*((N - S.card+2).factorial:Z)/((k+(q0+2)).factorial:Z)*Target:=by
      intro b S;let L:=((Sᶜ.sort (· ≤ ·)).map wf) ++ [b]
      have hg:L.count (Fin.last n)<=q0+1:=by
       dsimp[L];rw[List.count_append]
       have h1:([b]:List (Fin (n+1))).count (Fin.last n)<=1:=by simp only[List.count_cons,List.count_nil,beq_iff_eq];split_ifs <;> omega
       linarith[(k0 S).1,h1]
      have hh:=q6 L hg;have hv:CO (ZF ((S.sort (· ≤ ·)).map wf) (Q b)) (Zn (R/4)):=(ZN (Zs R) (ka b) _).continuousOn.mono k1;have g3:CO (ZF L v) (Zn (R/4)):=(ZN (Zt R) hv_sm L).continuousOn.mono k5;let k4:Z:=h9*h4^S.card*(S.card.factorial:Z)
      have g4:0<=k4:=by positivity
      have u1:IntegrableOn (fun y=>(h8 b S y)^2) (Zn (R/4)) volume:=by
       refine(hh.1.const_mul (k4^2)).mono' (((hv.mul g3).pow 2).aestronglyMeasurable (Zw (R/4))) ?_
       filter_upwards[ae_restrict_mem (Zw (R/4))] with y hy
       rw[norm_eq_abs,abs_of_nonneg (sq_nonneg _),show h8 b S y^2=(ZF ((S.sort (· ≤ ·)).map wf) (Q b) y)^2*(ZF L v y)^2 by dsimp[h8,L];ring]
       have gd:(ZF ((S.sort (· ≤ ·)).map wf) (Q b) y)^2<=k4^2:=by rw[← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (by simpa[Finset.length_sort] using v5 b ((S.sort (· ≤ ·)).map wf) y (k1 hy)) 2
       exact mul_le_mul_of_nonneg_right gd (sq_nonneg _)
      refine⟨u1,hv.mul g3,?_⟩
      have v0:∫ y in Zn (R/4),(h8 b S y)^2<=k4^2*∫ y in Zn (R/4),(ZF L v y)^2:=by
       rw[← integral_const_mul];refine setIntegral_mono_on u1 (hh.1.const_mul (k4^2)) (Zw (R/4)) fun y hy=>?_
       rw[show h8 b S y^2=(ZF ((S.sort (· ≤ ·)).map wf) (Q b) y)^2*(ZF L v y)^2 by dsimp[h8,L];ring]
       have gd:(ZF ((S.sort (· ≤ ·)).map wf) (Q b) y)^2<=k4^2:=by rw[← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (by simpa[Finset.length_sort] using v5 b ((S.sort (· ≤ ·)).map wf) y (k1 hy)) 2
       exact mul_le_mul_of_nonneg_right gd (sq_nonneg _)
      have u5:sqrt (∫ y in Zn (R/4),(h8 b S y)^2) ≤
       k4*(Kv'*d^(L.length - L.count (Fin.last n))*c^(L.count (Fin.last n))*(L.length.factorial:Z)):=by
       calc sqrt (∫ y in Zn (R/4),(h8 b S y)^2)
        _ ≤ sqrt (k4^2*∫ y in Zn (R/4),(ZF L v y)^2):=sqrt_le_sqrt v0
        _ = k4*sqrt (∫ y in Zn (R/4),(ZF L v y)^2):=by rw[sqrt_mul (sq_nonneg _),sqrt_sq g4]
        _ ≤ _ := mul_le_mul_of_nonneg_left hh.2 g4
      refine u5.trans ?_
      have u6:L.length=N - S.card+1:=by dsimp[L];simp[Finset.length_sort,Finset.card_compl,Fintype.card_fin]
      have u8:(L.length.factorial:Z)<=((N - S.card+2).factorial:Z):=by rw[u6];exact_mod_cast Nat.factorial_le (by omega)
      let h3:=((Sᶜ.sort (· ≤ ·)).map wf).count (Fin.last n);let h6:=((Sᶜ.sort (· ≤ ·)).map wf).length - h3;let q8:=([b]:List (Fin (n+1))).count (Fin.last n);let hw:=1 - q8
      have q2:L.count (Fin.last n)=h3+q8:=by dsimp[h3,q8,L];exact List.count_append
      have hj:L.length - L.count (Fin.last n)=h6+hw:=by
       have h1:h3<=((Sᶜ.sort (· ≤ ·)).map wf).length:=List.count_le_length
       have h2:q8<=1:=by dsimp[q8];simp only[List.count_cons,List.count_nil,beq_iff_eq];split_ifs <;> omega
       have hk:L.length=((Sᶜ.sort (· ≤ ·)).map wf).length+1:=by dsimp[L];simp
       dsimp only[h6,hw];rw[hk,q2];omega
      let e:=q0 - h3;let x:=k - h6;have v2:h3+e=q0:=Nat.add_sub_cancel' (k0 S).1;have v3:h6+x=k:=Nat.add_sub_cancel' (k0 S).2
      have hl:x+e=S.card:=by
       have g5:((Sᶜ.sort (· ≤ ·)).map wf).length=N - S.card:=by simp[Finset.length_sort,Finset.card_compl,Fintype.card_fin]
       have gn:S.card<=N:=by simpa using S.card_le_univ
       have h1:h3<=N - S.card:=by rw[← g5];exact List.count_le_length
       have qm:h3<=q0:=(k0 S).1;have ge:h6<=k:=(k0 S).2;have qj:N=k+q0:=rfl;dsimp only[e,x,h6] at ge ⊢;rw[g5] at ge ⊢;omega
      have gp:d^hw*c^q8<=(d/c)*c^2:=by
       have qi:q8=0\/q8=1:=by dsimp[q8];simp only[List.count_cons,List.count_nil,beq_iff_eq];split_ifs <;> omega
       rcases qi with h0 | h1
       · rw[h0,show hw=1 by omega,pow_one,pow_zero,mul_one,
          show (d/c)*c^2=d*c by field_simp[k2.ne']]
         exact le_mul_of_one_le_right k8.le g8
       · rw[h1,show hw=0 by omega,pow_zero,one_mul,pow_one,
          show (d/c)*c^2=d*c by field_simp[k2.ne']]
         exact le_mul_of_one_le_left k2.le g1
      have hn:h4^S.card<=(1/2:Z)^S.card*(d^x*c^e):=by
       have h1:h4<=(1/2:Z)*d:=by linarith[hd]
       have h2:h4<=(1/2:Z)*c:=h1.trans (mul_le_mul_of_nonneg_left h5 (by norm_num))
       rw[← hl,pow_add,pow_add]
       calc h4^x*h4^e
        _ ≤ ((1/2:Z)*d)^x*((1/2:Z)*c)^e:=mul_le_mul (pow_le_pow_left₀ q5.le h1 _) (pow_le_pow_left₀ q5.le h2 _) (by positivity) (by positivity)
        _ = (1/2:Z)^x*(1/2:Z)^e*(d^x*c^e):=by rw[mul_pow,mul_pow];ring
      have q1:h4^S.card*(d^(L.length - L.count (Fin.last n))*c^(L.count (Fin.last n))) ≤
       (d/c)*(1/2:Z)^S.card*(d^k*c^(q0+2)):=by
       calc h4^S.card*(d^(L.length - L.count (Fin.last n))*c^(L.count (Fin.last n)))
        _ = h4^S.card*(d^h6*c^h3)*(d^hw*c^q8):=by rw[hj,q2,pow_add,pow_add];ring
        _ ≤ ((1/2:Z)^S.card*(d^x*c^e))*(d^h6*c^h3)*((d/c)*c^2):=mul_le_mul (mul_le_mul_of_nonneg_right hn (by positivity)) gp (by positivity) (by positivity)
        _ = (d/c)*(1/2:Z)^S.card*(d^k*c^(q0+2)):=by
         have:(d^x*c^e)*(d^h6*c^h3)*c^2=(d^h6*d^x)*(c^h3*c^e*c^2):=by ring
         rw[show (1/2:Z)^S.card*(d^x*c^e)*(d^h6*c^h3)*((d/c)*c^2)=(d/c)*(1/2:Z)^S.card*((d^x*c^e)*(d^h6*c^h3)*c^2) by ring,this,← pow_add,v3,← pow_add,v2,← pow_add]
      have u3:(0:Z) < ((k+(q0+2)).factorial:Z):=by positivity
      dsimp[k4,Target]
      have kc:h9*(d/c)*(1/2:Z)^S.card*(S.card.factorial:Z)*((N - S.card+2).factorial:Z) /
       ((k+(q0+2)).factorial:Z)*(Kv'*d^k*c^(q0+2)*((k+(q0+2)).factorial:Z)) =
       h9*Kv'*(S.card.factorial:Z)*((N - S.card+2).factorial:Z)*((d/c)*(1/2:Z)^S.card*(d^k*c^(q0+2))):=by
       field_simp[u3.ne']
      rw[kc]
      calc h9*h4^S.card*(S.card.factorial:Z)*(Kv'*d^(L.length - L.count (Fin.last n))*c^(L.count (Fin.last n))*(L.length.factorial:Z))
       _ ≤ h9*Kv'*(S.card.factorial:Z)*((N - S.card+2).factorial:Z) *
        (h4^S.card*(d^(L.length - L.count (Fin.last n))*c^(L.count (Fin.last n)))):=by
        have:=mul_le_mul_of_nonneg_left u8 (by positivity:0<=h9*Kv'*(S.card.factorial:Z)*(h4^S.card*(d^(L.length - L.count (Fin.last n))*c^(L.count (Fin.last n)))))
        linarith
       _ ≤ _ := mul_le_mul_of_nonneg_left q1 (by positivity)
     let k3:Finset ((Fin (n+1) × Fin (n+1) ⊕ Fin (n+1)) × Finset (Fin N)):=(m.disjSum Finset.univ) ×ˢ Finset.univ
     let q4:(Fin (n+1) × Fin (n+1) ⊕ Fin (n+1)) × Finset (Fin N)->ES (Fin (n+1))->Z:=fun idx y=>match idx.1 with | Sum.inl p=>h7 p idx.2 y | Sum.inr b=>h8 b idx.2 y
     have q9:∀ y∈Zn (n:=n) (R/4),
      ZF (List.replicate (q0+2) (Fin.last n) ++ w_tan.map Fin.castSucc) v y=∑ idx∈k3,q4 idx y:=fun y hy=>by
      rw[kb y hy];dsimp[k3,q4];rw[Finset.sum_product,Finset.sum_disjSum]
     have kj:∀ idx∈k3,Integrable (fun y=>(q4 idx y)^2) (volume.restrict (Zn (R/4))):=by
      intro idx kp;rcases idx with⟨a,S⟩;have ha:=(Finset.mem_product.1 kp).1
      cases a with
      | inl p=>exact(g9 p (Finset.inl_mem_disjSum.1 ha) S).1
      | inr b=>exact(q3 b S).1
     have ku:∀ idx∈k3,AEStronglyMeasurable (q4 idx) (volume.restrict (Zn (R/4))):=by
      intro idx kp;rcases idx with⟨a,S⟩;have ha:=(Finset.mem_product.1 kp).1
      cases a with
      | inl p=>exact(g9 p (Finset.inl_mem_disjSum.1 ha) S).2.1.aestronglyMeasurable (Zw (R/4))
      | inr b=>exact(q3 b S).2.1.aestronglyMeasurable (Zw (R/4))
     have gf:IntegrableOn (fun y=>(ZF (List.replicate (q0+2) (Fin.last n) ++ w_tan.map Fin.castSucc) v y)^2)
      (Zn (R/4)) volume:=by
      have u1:IntegrableOn (fun y=>(k3.card:Z)*∑ idx∈k3,(q4 idx y)^2) (Zn (R/4)) volume:=(integrable_finsetSum k3 kj).const_mul _
      refine u1.mono' (((ZN (Zt R) hv_sm _).continuousOn.mono k5 |>.pow 2).aestronglyMeasurable (Zw (R/4))) ?_
      filter_upwards[ae_restrict_mem (Zw (R/4))] with y hy
      rw[norm_eq_abs,abs_of_nonneg (sq_nonneg _),q9 y hy];have gt:=Finset.sum_mul_sq_le_sq_mul_sq k3 (fun _ => (1:Z)) (fun idx=>q4 idx y)
      simp only[one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at gt;exact gt
     refine⟨gf,?_⟩
     rw[setIntegral_congr_fun (Zw (R/4)) fun y hy=>by rw[q9 y hy]]
     refine(XQ k3 kj ku).trans ?_
     let k7:Finset (Fin N)->Z:=fun S=>h9*(d/c)*(1/2:Z)^S.card*(S.card.factorial:Z)*((N - S.card+2).factorial:Z)/((k+(q0+2)).factorial:Z)*Target
     have kv:∑ idx∈k3,sqrt (∫ y in Zn (R/4),(q4 idx y)^2) ≤
      (2*((n+1:ℕ):Z)^2)*∑ S:Finset (Fin N),k7 S:=by
      dsimp[k3,q4];rw[Finset.sum_product,Finset.sum_disjSum]
      have qk:∑ p∈m,∑ S:Finset (Fin N),sqrt (∫ y in Zn (R/4),(h7 p S y)^2) ≤
       ((n+1:ℕ):Z)^2*∑ S:Finset (Fin N),k7 S:=by
       calc ∑ p∈m,∑ S:Finset (Fin N),sqrt (∫ y in Zn (R/4),(h7 p S y)^2)
        _ ≤ ∑ _p∈m,∑ S:Finset (Fin N),k7 S:=Finset.sum_le_sum fun p hp=>Finset.sum_le_sum fun S _ => (g9 p hp S).2.2
        _ = (m.card:Z)*∑ S:Finset (Fin N),k7 S:=by rw[Finset.sum_const,nsmul_eq_mul]
        _ ≤ ((n+1:ℕ):Z)^2*∑ S:Finset (Fin N),k7 S:=by
         refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => by positivity)
         have hc:m.card<=(n+1)^2:=by
          calc m.card<=(Finset.univ:Finset (Fin (n+1) × Fin (n+1))).card:=Finset.card_le_card (Finset.erase_subset _ _)
           _ = (n+1)^2:=by simp[sq]
         exact_mod_cast hc
      have ql:∑ b:Fin (n+1),∑ S:Finset (Fin N),sqrt (∫ y in Zn (R/4),(h8 b S y)^2) ≤
       ((n+1:ℕ):Z)^2*∑ S:Finset (Fin N),k7 S:=by
       calc ∑ b:Fin (n+1),∑ S:Finset (Fin N),sqrt (∫ y in Zn (R/4),(h8 b S y)^2)
        _ ≤ ∑ _b:Fin (n+1),∑ S:Finset (Fin N),k7 S:=Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun S _ => (q3 b S).2.2
        _ = ((n+1:ℕ):Z)*∑ S:Finset (Fin N),k7 S:=by rw[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        _ ≤ ((n+1:ℕ):Z)^2*∑ S:Finset (Fin N),k7 S:=by
         refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => by positivity)
         have:(n+1)<=(n+1)^2:=Nat.le_self_pow two_ne_zero _
         exact_mod_cast this
      linarith
     have gg:∑ S:Finset (Fin N),k7 S<=2*h9*(d/c)*Target:=Wg rfl hr k8 k2 q7;refine kv.trans ?_
     calc (2*((n+1:ℕ):Z)^2)*_
      _ ≤ (2*((n+1:ℕ):Z)^2)*(2*h9*(d/c)*Target):=mul_le_mul_of_nonneg_left gg (by positivity)
      _ = (4*((n+1:ℕ):Z)^2*h9*d/c)*Target:=by ring
      _ ≤ 1*Target:=mul_le_mul_of_nonneg_right ((div_le_one k2).2 (by linarith[kd])) q7.le
      _ = Target:=one_mul _
 exact Wh hR g6 k8 g8 h5 hv_sm ke
lemma Wj {m:ℕ} (k:Fin (m+1)) :
 Y0 (Zj k.castSucc:ES (Fin (m+2)))=Zj k:=by
 ext i;simp[Y0,Zj,PiLp.single_apply,Fin.castSucc_inj]
lemma Wk {m:ℕ} :
 Y0 (Zj (Fin.last (m+1)):ES (Fin (m+2)))=0:=by
 ext i;simp[Y0,Zj,Fin.castSucc_ne_last]
lemma Wl {m:ℕ} {D:Set (AS (m+1))} (c:IsOpen D)
 {d:AS (m+1)->Z} {a:Z} (k6:0 < a)
 (j:CD 2 d D)
 (k5:∀ x∈D,Laplacian.laplacian d x=-a*d x) :
 let Ω:Set (ES (Fin (m+2))):={z | Y0 z∈D}
 let U:ES (Fin (m+2))->Z:=fun z=>d (Y0 z)*cosh (sqrt a*z (Fin.last (m+1)))
 IsOpen Ω/\CD 2 U Ω/\∀ z∈Ω,Laplacian.laplacian U z=0:=by
 intro Ω U;have l:IsOpen Ω:=c.preimage Y0.continuous;let b:ES (Fin (m+2))->Z:=fun z=>cosh (sqrt a*z (Fin.last (m+1)))
 let q:ES (Fin (m+2))->Z:=fun z=>sqrt a*sinh (sqrt a*z (Fin.last (m+1)))
 have n:ContDiff Z ∞ b:=contDiff_cosh.comp (contDiff_const.mul (EP (Fin.last (m+1))).contDiff);have h3:CD 2 (fun z=>d (Y0 z)) Ω:=j.comp Y0.contDiff.contDiffOn fun _ hz=>hz
 have k4:CD 2 U Ω:=h3.mul (n.contDiffOn.of_le (WithTop.coe_le_coe.2 (le_top:(2:ℕ∞)<=⊤)))
 have s:∀(i:Fin (m+2)) (z:ES (Fin (m+2))),
  ZE i b z=q z*(Zj i:ES (Fin (m+2))) (Fin.last (m+1)):=by
  intro i z
  have h4:HF (fun w:ES (Fin (m+2))=>sqrt a*w (Fin.last (m+1)))
   (sqrt a•EP (Fin.last (m+1))) z :=
   (EP (Fin.last (m+1))).hasFDerivAt.const_mul (sqrt a)
  have y:HF b
   (sinh (sqrt a*z (Fin.last (m+1)))•(sqrt a•EP (Fin.last (m+1)))) z :=
   (hasDerivAt_cosh _).comp_hasFDerivAt z h4
  change fderiv Z b z (Zj i)=_;rw[y.fderiv];simp only[q,smul_apply,smul_eq_mul];change sinh (sqrt a*z (Fin.last (m+1)))*(sqrt a*(Zj i:ES (Fin (m+2))) (Fin.last (m+1)))=_;ring
 have h8:∀(z:ES (Fin (m+2))),
  ZE (Fin.last (m+1)) q z=a*b z:=by
  intro z
  have h4:HF (fun w:ES (Fin (m+2))=>sqrt a*w (Fin.last (m+1)))
   (sqrt a•EP (Fin.last (m+1))) z :=
   (EP (Fin.last (m+1))).hasFDerivAt.const_mul (sqrt a)
  have y:HF q
   (sqrt a•(cosh (sqrt a*z (Fin.last (m+1)))•(sqrt a•EP (Fin.last (m+1))))) z :=
   ((hasDerivAt_sinh _).comp_hasFDerivAt z h4).const_mul (sqrt a)
  change fderiv Z q z (Zj (Fin.last (m+1)))=_;rw[y.fderiv];simp only[b,smul_apply,smul_eq_mul]
  have h1:(EP (Fin.last (m+1)))
   (Zj (Fin.last (m+1)):ES (Fin (m+2)))=1:=by
   change (Zj (Fin.last (m+1)):ES (Fin (m+2))) (Fin.last (m+1))=1;simp[Zj]
  rw[h1,mul_one];have k8:sqrt a*sqrt a=a:=mul_self_sqrt k6.le;linear_combination cosh (sqrt a*z (Fin.last (m+1)))*k8
 have p:∀(f:AS (m+1)->Z) (z:ES (Fin (m+2))),DA f (Y0 z)->∀ i:Fin (m+2),
  ZE i (fun w=>f (Y0 w)) z=fderiv Z f (Y0 z) (Y0 (Zj i)):=by
  intro f z hf i;have y:HF (fun w=>f (Y0 w)) ((fderiv Z f (Y0 z)).comp Y0) z:=hf.hasFDerivAt.comp z Y0.hasFDerivAt
  change fderiv Z (fun w=>f (Y0 w)) z (Zj i)=_
  rw[y.fderiv,ContinuousLinearMap.comp_apply]
 have h9:∀(k:Fin (m+1)),∀ w∈Ω,
  ZE k.castSucc U w=ZE k d (Y0 w)*b w:=by
  intro k w hw
  have e:DA d (Y0 w):=(j.differentiableOn (by norm_num)).differentiableAt (c.mem_nhds hw)
  have u:DA (fun z=>d (Y0 z)) w:=e.comp w Y0.differentiableAt
  have v:DA b w:=(n.differentiable (by simp)) w
  change ZE k.castSucc (fun z=>d (Y0 z)*b z) w=_
  rw[ZK u v k.castSucc,p d w e k.castSucc,Wj,s]
  have h0:(Zj k.castSucc:ES (Fin (m+2))) (Fin.last (m+1))=0:=by simp[Zj,Ne.symm (Fin.castSucc_ne_last k)]
  rw[h0,mul_zero,mul_zero,add_zero];rfl
 have k0:∀(k:Fin (m+1)),∀ z∈Ω,
  ZE k.castSucc (ZE k.castSucc U) z=ZE k (ZE k d) (Y0 z)*b z:=by
  intro k z hz;rw[ZO l (h9 k) hz k.castSucc]
  have k1:CD 1 (ZE k d) D:=(C1 (Zj k)).contDiff.comp_contDiffOn (j.fderiv_of_isOpen c (by norm_num:(1:WithTop ℕ∞)+1<=2))
  have h5:DA (ZE k d) (Y0 z):=(k1.differentiableOn (by simp)).differentiableAt (c.mem_nhds hz)
  have u:DA (fun w=>ZE k d (Y0 w)) z:=h5.comp z Y0.differentiableAt
  have v:DA b z:=(n.differentiable (by simp)) z
  rw[ZK u v k.castSucc,p (ZE k d) z h5 k.castSucc,Wj,s]
  have h0:(Zj k.castSucc:ES (Fin (m+2))) (Fin.last (m+1))=0:=by simp[Zj,Ne.symm (Fin.castSucc_ne_last k)]
  rw[h0,mul_zero,mul_zero,add_zero];rfl
 have h6:∀ w∈Ω,ZE (Fin.last (m+1)) U w=d (Y0 w)*q w:=by
  intro w hw
  have e:DA d (Y0 w):=(j.differentiableOn (by norm_num)).differentiableAt (c.mem_nhds hw)
  have u:DA (fun z=>d (Y0 z)) w:=e.comp w Y0.differentiableAt
  have v:DA b w:=(n.differentiable (by simp)) w
  change ZE (Fin.last (m+1)) (fun z=>d (Y0 z)*b z) w=_
  rw[ZK u v (Fin.last (m+1)),p d w e (Fin.last (m+1)),Wk,map_zero,zero_mul,zero_add,s];simp[Zj]
 have h7:∀ z∈Ω,ZE (Fin.last (m+1)) (ZE (Fin.last (m+1)) U) z=a*d (Y0 z)*b z:=by
  intro z hz;rw[ZO l h6 hz (Fin.last (m+1))]
  have e:DA d (Y0 z):=(j.differentiableOn (by norm_num)).differentiableAt (c.mem_nhds hz)
  have u:DA (fun w=>d (Y0 w)) z:=e.comp z Y0.differentiableAt
  have k2:ContDiff Z ∞ q:=contDiff_const.mul (contDiff_sinh.comp (contDiff_const.mul (EP (Fin.last (m+1))).contDiff))
  have v:DA q z:=(k2.differentiable (by simp)) z
  rw[ZK u v (Fin.last (m+1)),p d z e (Fin.last (m+1)),Wk,map_zero,zero_mul,zero_add,h8];ring
 refine⟨l,k4,fun z hz=>?_⟩
 rw[ZS l k4 hz,Fin.sum_univ_castSucc,h7 z hz]
 have k3:∑ k:Fin (m+1),ZE k.castSucc (ZE k.castSucc U) z =
  Laplacian.laplacian d (Y0 z)*b z:=by
  rw[ZS c j hz,Finset.sum_mul];exact Finset.sum_congr rfl fun k _ => k0 k z hz
 rw[k3,k5 (Y0 z) hz];ring
lemma Wm {m:ℕ} {D:Set (AS (m+1))} (d:IsOpen D) {a:AS (m+1)->Z} {c:Z} (p:0 < c) (j:CD 2 a D) (e:∀ x∈D,Laplacian.laplacian a x=-c*a x) :
 AO a D:=by
 rcases Wl d p j e with⟨b,l,f⟩
 let q:Set (ES (Fin (m+2))):={z | Y0 z∈D}
 let U:ES (Fin (m+2))->Z:=fun z=>a (Y0 z)*cosh (sqrt c*z (Fin.last (m+1)))
 have k:AO U q:=XK (Nat.succ_pos (m+1)) b l f;let ι:AS (m+1) →L[Z] ES (Fin (m+2)):=Y1.comp (ContinuousLinearMap.inl Z (AS (m+1)) Z)
 have i:a=fun x=>U (ι x):=by ext x;change a x=a (Y0 (Y1 (x,0)))*cosh (sqrt c*(Y1 (x,0)) (Fin.last (m+1)));rw[Y3,Y4,mul_zero,cosh_zero,mul_one]
 rw[i];intro x s
 have n:ι x∈q:=by change Y0 (Y1 (x,0))∈D;rwa[Y3]
 exact(k (ι x) n).comp (ι.analyticAt x)
lemma Wn {m:ℕ} {D:Set (AS (m+1))} (q5:IsOpen D) {f:AS (m+1)} (bd:Xi D f) :
 ∃ r₀:Z,0 < r₀/\∀(φ:AS (m+1)->Z) (h8:Z),0 < h8->CO φ (closure D)->CD 2 φ D->(∀ x∈D,Laplacian.laplacian φ x=-h8*φ x)->EqOn φ 0 (frontier D)->∃ F:AS (m+1)->Z,AO F (Metric.ball f r₀)/\∀ x∈Metric.ball f r₀∩D,F x=φ x:=by
 rcases Wi bd.hR bd.hlam0 bd.hLam0 bd.hMA bd.hBA bd.hA_symm bd.hA_smooth bd.hA_ellip bd.hA_cauchy with⟨ρ₀,hρ₀_pos,hMN⟩;let k:Z:=min ρ₀ (bd.R/4)
 have k0:0 < k:=lt_min hρ₀_pos (by linarith[bd.hR])
 let a:AS (m+1)->ES (Fin (m+2)):=fun x=>Y2 (bd.Ψ₀ x,0)
 have h6:bd.Ψ₀ f=0:=by
  have q6:(0:ES (Fin (m+1)))∈Zl bd.R:=fun i=>by simpa using bd.hR
  have h1:=bd.hleft 0 q6;rwa[bd.hΦ₀_zero] at h1
 have h7:a f=0:=by dsimp[a];rw[h6];exact map_zero Y2
 let g7:ES (Fin (m+1)) →L[Z] ES (Fin (m+2)):=Y2.comp (ContinuousLinearMap.inl Z (ES (Fin (m+1))) Z);have u3:a=fun x=>g7 (bd.Ψ₀ x):=rfl
 have s:AO a bd.W:=fun x hx=>(g7.analyticAt (bd.Ψ₀ x)).comp (bd.hΨ₀_an x hx)
 have k1:IsOpen (bd.W∩a ⁻¹' Metric.ball 0 k):=s.continuousOn.isOpen_inter_preimage bd.hW_open Metric.isOpen_ball
 have k2:f∈bd.W∩a ⁻¹' Metric.ball 0 k:=⟨bd.hx₀_W,by simp[h7,k0]⟩
 rcases Metric.isOpen_iff.1 k1 f k2 with⟨r₀,k7,h3⟩;refine⟨r₀,k7,fun φ h8 hlam hφ_cont hφ_c2 hφ_eig hφ_zero=>?_⟩
 rcases Wl q5 hlam hφ_c2 hφ_eig with⟨g6,g9,h9⟩
 let Ω:Set (ES (Fin (m+2))):={z | Y0 z∈D}
 let U:ES (Fin (m+2))->Z:=fun z=>φ (Y0 z)*cosh (sqrt h8*z (Fin.last (m+1)))
 have q9:CD ∞ U Ω:=XI (Nat.succ_pos (m+1)) g6 g9 h9;let v:ES (Fin (m+2))->Z:=fun y=>U (Y1 (bd.Φ₀ (YY y),YZ y))
 have b:∀ y,v y=φ (bd.Φ₀ (YY y))*cosh (sqrt h8*YZ y):=fun y=>by dsimp[v,U];rw[Y3,Y4]
 have e:MapsTo (YY (m:=m)) (Zo (bd.R/2)) (Zo (bd.R/2)):=by
  intro y ⟨ht,k6,g8⟩;refine⟨fun j=>?_,?_,?_⟩
  · have h1:j.castSucc≠Fin.last m:=Fin.castSucc_ne_last j
    have h2:(YY y) j.castSucc=y j.castSucc.castSucc:=by simp[YY,h1]
    rw[h2];exact ht j.castSucc
  · have h2:(YY y) (Fin.last m)=y (Fin.last (m+1)):=by simp[YY]
    rw[h2];exact k6
  · have h2:(YY y) (Fin.last m)=y (Fin.last (m+1)):=by simp[YY]
    rw[h2];exact g8
 have l:MapsTo (YY (m:=m)) (Zl bd.R) (Zl bd.R):=by
  intro y hy i;refine Fin.lastCases ?_ (fun j=>?_) i
  · have h2:(YY y) (Fin.last m)=y (Fin.last (m+1)):=by simp[YY]
    rw[h2];exact hy (Fin.last (m+1))
  · have h1:j.castSucc≠Fin.last m:=Fin.castSucc_ne_last j
    have h2:(YY y) j.castSucc=y j.castSucc.castSucc:=by simp[YY,h1]
    rw[h2];exact hy j.castSucc.castSucc
 have p:Zo (n:=m) (bd.R/2)⊆Zl bd.R:=fun y ⟨ht,k6,g8⟩ i=>by
  refine Fin.lastCases ?_ (fun j=>(ht j).trans_lt (by linarith[bd.hR])) i
  rw[abs_of_nonneg k6];linarith[bd.hR]
 have c:Zn (n:=m+1) bd.R⊆Zl bd.R:=fun y ⟨ht,k6,g8⟩ i=>by
  refine Fin.lastCases ?_ (fun j=>ht j) i
  rw[abs_of_pos k6];exact g8
 have q0:CO v (Zo (bd.R/2)):=by
  rw[show v=fun y=>φ (bd.Φ₀ (YY y))*cosh (sqrt h8*YZ y) from funext b]
  have k8:CO (fun y=>bd.Φ₀ (YY y)) (Zo (bd.R/2)):=(bd.hΦ₀_an.continuousOn.mono p).comp YY.continuous.continuousOn e
  have k9:MapsTo (fun y=>bd.Φ₀ (YY y)) (Zo (bd.R/2)) (closure D):=fun y hy=>bd.hclosed_sub (e hy)
  exact(hφ_cont.comp k8 k9).mul (continuous_cosh.comp (continuous_const.mul YZ.continuous)).continuousOn
 have q1:∀ y∈Zo (n:=m+1) (bd.R/2),y (Fin.last (m+1))=0->v y=0:=by
  intro y hy h0;rw[b y];have q:YY y∈Zl bd.R:=p (e hy)
  have g0:(YY y) (Fin.last m)=0:=by
   have:(YY y) (Fin.last m)=y (Fin.last (m+1)):=by simp[YY]
   rw[this,h0]
  have u6:bd.Φ₀ (YY y)∈frontier D:=(bd.hmem_front (YY y) q).2 g0;have u4:φ (bd.Φ₀ (YY y))=0:=hφ_zero u6;rw[u4,zero_mul]
 have u0:CD ∞ v (Zn bd.R):=by
  have g1:MapsTo (fun y=>Y1 (bd.Φ₀ (YY y),YZ y)) (Zn bd.R) Ω:=by
   intro y hy;change Y0 (Y1 (bd.Φ₀ (YY y),YZ y))∈D;rw[Y3];have q:YY y∈Zl bd.R:=l (c hy)
   have q2:0 < (YY y) (Fin.last m):=by
    have:(YY y) (Fin.last m)=y (Fin.last (m+1)):=by simp[YY]
    rw[this];exact hy.2.1
   exact(bd.hmem_D (YY y) q).2 q2
  have k3:CD ∞ bd.Φ₀ (Zl bd.R):=fun x hx=>(bd.hΦ₀_an x hx).contDiffAt.contDiffWithinAt
  have q7:CD ∞ (fun y=>bd.Φ₀ (YY y)) (Zn bd.R):=k3.comp YY.contDiff.contDiffOn fun y hy=>l (c hy)
  have g2:CD ∞ (fun y=>Y1 (bd.Φ₀ (YY y),YZ y)) (Zn bd.R):=Y1.contDiff.comp_contDiffOn (q7.prodMk YZ.contDiff.contDiffOn)
  exact q9.comp g2 g1
 have q3:=bd.hweak_pde U (g9.mono fun _ hz=>hz.1) (fun z hz _ => h9 z hz)
 rcases hMN v q0 q1 u0 q3 with⟨V,u1,u2⟩;refine⟨fun x=>V (a x),?_,?_⟩
 · intro x hx;have d:=h3 hx;have g3:a x∈Metric.ball 0 ρ₀:=Metric.ball_subset_ball (min_le_left _ _) d.2;exact(u1 (a x) g3).comp (s x d.1)
 · intro x ⟨hx_ball,hx_D⟩;have d:=h3 hx_ball
   have k4:‖a x‖ < k:=by simpa[Metric.mem_ball,dist_zero_right] using d.2
   have k5:a x∈Metric.ball 0 ρ₀:=Metric.ball_subset_ball (min_le_left _ _) d.2
   have g4:a x∈Zn (bd.R/4):=by
    have u:∀ i:Fin (m+2),|(a x) i| < bd.R/4:=fun i =>
     calc |(a x) i| = ‖(a x) i‖:=(norm_eq_abs _).symm
      _ ≤ ‖a x‖:=PiLp.norm_apply_le (a x) i
      _ < k:=k4
      _ ≤ bd.R/4:=min_le_right _ _
    have w:0 < (a x) (Fin.last (m+1)):=by
     have g5:(a x) (Fin.last (m+1))=(bd.Ψ₀ x) (Fin.last m):=by simp[a,Y2]
     rw[g5];have q4:bd.Ψ₀ x∈Zl bd.R:=bd.hΨ₀_maps d.1
     exact(bd.hmem_D (bd.Ψ₀ x) q4).1 (by rwa[bd.hright x d.1])
    refine⟨fun j=>u j.castSucc,w,?_⟩
    simpa[abs_of_pos w] using u (Fin.last (m+1))
   dsimp only;rw[u2 (a x) ⟨k5,g4⟩,b];dsimp[a];rw[Y6,Y7,bd.hright x d.1,mul_zero,cosh_zero,mul_one]
lemma main_proof:type_of% @OMA.S_mo_166247.main:=by
 intro d hd D e g9 h1 _hD_reg hB φ eigenvalues u5
 cases d with
 | zero=>omega
 | succ m =>
  rcases u5 with⟨hlam0,_,q5,f,_⟩;have v:∀ j,0 < eigenvalues j:=fun j=>lt_of_lt_of_le hlam0 (q5 (Nat.zero_le j))
  have k6:∀ c∈frontier D,∃ r₀:Z,0 < r₀ ∧
   ∀ j:ℕ,∃ F:AS (m+1)->Z,AO F (Metric.ball c r₀)/\∀ x∈Metric.ball c r₀∩D,F x=φ j x:=by
   intro c hc;rcases Xk e g9 h1 hB hc with⟨bd⟩;rcases Wn e bd with⟨r₀,q6,hF⟩;exact⟨r₀,q6,fun j=>hF (φ j) (eigenvalues j) (v j) (f j).1 (f j).2.1 (f j).2.2.1 (f j).2.2.2⟩
  choose a b q4 using fun(c:frontier D)=>k6 c.1 c.2
  have k7:IK (frontier D):=h1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have g1:frontier D⊆⋃ c:frontier D,Metric.ball c.1 (a c/4):=fun x hx=>mem_iUnion.2 ⟨⟨x,hx⟩,Metric.mem_ball_self (by linarith[b ⟨x,hx⟩])⟩
  rcases k7.elim_finite_subcover (fun c:frontier D=>Metric.ball c.1 (a c/4)) (fun _ => Metric.isOpen_ball) g1 with⟨T,hT_cov⟩
  let k:Set (AS (m+1)):=D∪⋃ c∈T,Metric.ball c.1 (a c/4);have g2:IsOpen k:=e.union (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
  have k2:closure D⊆k:=by
   intro x hx
   by_cases g0:x∈D
   · exact Or.inl g0
   · right
     have u4:x∈frontier D:=⟨hx,by rwa[e.interior_eq]⟩
     exact hT_cov u4
  have h3:∀ x∈closure D,∃ δ > 0,Metric.ball x (2*δ)⊆k:=by
   intro x hx;rcases Metric.isOpen_iff.1 g2 x (k2 hx) with⟨η,v0,u6⟩
   exact⟨η/2,half_pos v0,by simpa[mul_div_cancel₀ _ (two_ne_zero:(2:Z)≠0)] using u6⟩
  choose i l k1 using fun(x:closure D)=>h3 x.1 x.2
  have g3:closure D⊆⋃ x:closure D,Metric.ball x.1 (i x):=fun x hx=>mem_iUnion.2 ⟨⟨x,hx⟩,Metric.mem_ball_self (l ⟨x,hx⟩)⟩
  rcases h1.isCompact_closure.elim_finite_subcover (fun x:closure D=>Metric.ball x.1 (i x)) (fun _ => Metric.isOpen_ball) g3 with⟨K_fin,hK_cov⟩
  let ε:Z:=if h:K_fin.Nonempty then K_fin.inf' h i else 1
  have g4:0 < ε:=by
   dsimp[ε];split_ifs with h
   · exact(Finset.lt_inf'_iff h).2 fun x _ => l x
   · exact zero_lt_one
  have h7:Metric.thickening ε D⊆k:=by
   intro y hy;rw[Metric.mem_thickening_iff] at hy;rcases hy with⟨z,v1,v2⟩;have k3:=hK_cov (subset_closure v1);simp only[mem_iUnion] at k3;rcases k3 with⟨c,q8,q9⟩
   have u8:ε<=i c:=by dsimp[ε];rw[dif_pos ⟨c,q8⟩];exact Finset.inf'_le i q8
   have u9:y∈Metric.ball c.1 (2*i c):=by
    rw[Metric.mem_ball] at q9 ⊢
    calc dist y c.1<=dist y z+dist z c.1:=dist_triangle y z c.1
     _ < ε+i c:=add_lt_add v2 q9
     _ ≤ 2*i c:=by linarith
   exact k1 c u9
  refine⟨ε,g4,fun j=>?_⟩
  have k8:AO (φ j) D:=Wm e (v j) (f j).2.1 (f j).2.2.1;choose h2 n q using fun(c:frontier D)=>q4 c j
  have k9:∀(c₁ c₂:frontier D),(Metric.ball c₁.1 (a c₁/4)∩Metric.ball c₂.1 (a c₂/4)).Nonempty →
   ∀ x∈Metric.ball c₁.1 (a c₁)∩Metric.ball c₂.1 (a c₂),h2 c₁ x=h2 c₂ x:=by
   intro c₁ c₂ ⟨z,q1,q2⟩;let O:Set (AS (m+1)):=Metric.ball c₁.1 (a c₁)∩Metric.ball c₂.1 (a c₂);have h5:IsOpen O:=Metric.isOpen_ball.inter Metric.isOpen_ball;have h8:IsPreconnected O:=((convex_ball c₁.1 (a c₁)).inter (convex_ball c₂.1 (a c₂))).isPreconnected
   have h9:∃ p∈frontier D,p∈O:=by
    rw[Metric.mem_ball] at q1 q2
    rcases le_total (a c₁) (a c₂) with hle | hle
    · refine⟨c₁.1,c₁.2,Metric.mem_ball_self (b c₁),?_⟩
      rw[Metric.mem_ball]
      calc dist c₁.1 c₂.1<=dist c₁.1 z+dist z c₂.1:=dist_triangle c₁.1 z c₂.1
       _ = dist z c₁.1+dist z c₂.1:=by rw[dist_comm]
       _ < a c₁/4+a c₂/4:=add_lt_add q1 q2
       _ < a c₂:=by linarith[b c₂]
    · refine⟨c₂.1,c₂.2,?_,Metric.mem_ball_self (b c₂)⟩
      rw[Metric.mem_ball]
      calc dist c₂.1 c₁.1<=dist c₂.1 z+dist z c₁.1:=dist_triangle c₂.1 z c₁.1
       _ = dist z c₂.1+dist z c₁.1:=by rw[dist_comm]
       _ < a c₂/4+a c₁/4:=add_lt_add q2 q1
       _ < a c₁:=by linarith[b c₁]
   rcases h9 with⟨p,q7,u7⟩;have g5:(O∩D).Nonempty:=mem_closure_iff.1 (frontier_subset_closure q7) O h5 u7;rcases g5 with⟨w,u0,v3⟩
   have k4:h2 c₁ =ᶠ[nhds w] h2 c₂:=by
    filter_upwards[(h5.inter e).mem_nhds ⟨u0,v3⟩] with u ⟨u2,u3⟩
    rw[q c₁ u ⟨u2.1,u3⟩,q c₂ u ⟨u2.2,u3⟩]
   exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq ((n c₁).mono inter_subset_left) ((n c₂).mono inter_subset_right) h8 u0 k4
  let F:AS (m+1)->Z:=fun x =>
   if x∈D then φ j x
   else if h:∃ c∈T,x∈Metric.ball c.1 (a c/4) then h2 h.choose x
   else 0
  have h6:EqOn F (φ j) D:=fun x hx=>by simp[F,hx]
  have k0:∀ c∈T,∀ y∈Metric.ball c.1 (a c/4),F y=h2 c y:=by
   intro c q3 y hy
   have k5:y∈Metric.ball c.1 (a c):=Metric.ball_subset_ball (by linarith[b c]) hy
   dsimp[F]
   split_ifs with v4 s
   · exact(q c y ⟨k5,v4⟩).symm
   · have h0:y∈Metric.ball s.choose.1 (a s.choose/4):=s.choose_spec.2
     have g6:y∈Metric.ball s.choose.1 (a s.choose):=Metric.ball_subset_ball (by linarith[b s.choose]) h0
     exact k9 s.choose c ⟨y,h0,hy⟩ y ⟨g6,k5⟩
   · exact(s ⟨c,q3,hy⟩).elim
  have g7:AO F k:=by
   intro x hx
   rcases hx with g0 | hxB
   · have k4:F =ᶠ[nhds x] φ j:=by
      filter_upwards[e.mem_nhds g0] with y hy;exact h6 hy
     exact(k8 x g0).congr k4.symm
   · simp only[mem_iUnion] at hxB;rcases hxB with⟨c,q3,u1⟩
     have k4:F =ᶠ[nhds x] h2 c:=by
      filter_upwards[Metric.isOpen_ball.mem_nhds u1] with y hy;exact k0 c q3 y hy
     have g8:x∈Metric.ball c.1 (a c):=Metric.ball_subset_ball (by linarith[b c]) u1
     exact(n c x g8).congr k4.symm
  exact⟨F,g7.mono h7,h6⟩
end
end P
theorem OMA.solution:type_of% @OMA.S_mo_166247.main:=P.main_proof
