import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Golf: one root-counting lemma for half cells, used for the angle and the height direction.

open Real renaming pi→za,sin→zg,cos→zi,pi_pos→zj
open ENNReal renaming ofReal→zb,toReal_add→zl,toReal_ofReal→zm,toReal_mono→zw
open Finset renaming range→zc,mem_filter→zd,mem_range→ze,sum_range_succ→zh,mem_image→zk
open Complex renaming exp→zf,exp_nat_mul→zo,sin→zp,exp_add→zq,exp_neg→zr,exp_inj_of_neg_pi_lt_of_le_pi→zs,exp_ne_zero→zt,ofReal_injective→zu,ofReal_eq_zero→zv
open Function renaming onFun→zn
open Polynomial MeasureTheory Set Finset
open scoped ENNReal
lemma M {F:ℝ→ℝ} (c:Continuous F) {a w:ℝ} (w0:0< w) {n d:ℕ} {P:ℂ[X]} {q:ℝ→ℂ} (hd:P.natDegree≤ d) (i:InjOn q (Set.Ioo a (a+2*n*w))) (e:∀x,P.eval (q x)=0↔F x=0):2*#{i∈zc n|0< F (a+(2*(i:ℕ)+1)*w)}*zb w≤ volume ({x|0< F x}∩Set.Ioo a (a+2*n*w))+d*zb w:=by
  classical
  by_cases p:P=0
  · have:∀x,F x=0:=fun x=>(e x).1 (by simp [p])
    simp [this]
  let g (k:ℕ):ℝ:=a+k*w
  have g1:Monotone g:=fun x y h=>by
    dsimp only [g]
    gcongr
  let I (k:ℕ):=Set.Ioo (g k) (g (k+1))
  have D:Pairwise (zn Disjoint I):=Monotone.pairwise_disjoint_on_Ioo_succ g1
  let K:={k∈zc (2*n)|0< F (a+(2*(k/2:ℕ)+1)*w)}
  have k:#K=2*#{i∈zc n|0< F (a+(2*(i:ℕ)+1)*w)}:=by
    simp only [K,card_filter]
    clear * -
    induction n with
    | zero=>simp
    | succ n h=>
      rw [mul_add,zh,zh,h,zh,show 2*n/2=n by omega,show (2*n+1)/2=n by omega]
      ring
  have o {k} (h:k∈K):I k⊆Set.Ioo a (a+2*n*w):=by
    have:k+1≤2*n:=ze.1 (zd.1 h).1
    exact Set.Ioo_subset_Ioo (by simp [g];positivity) ((g1 this).trans (by simp [g]))
  have b:#{k∈K|¬∀x∈I k,0< F x}≤ d:=by
    refine (card_le_card_of_forall_subsingleton (fun k y=>∃z∈I k,q z=y) (t:=P.roots.toFinset) (fun k h=>?_) ?_).trans ((P.roots.toFinset_card_le.trans (card_roots' P)).trans hd)
    · obtain ⟨h1,h⟩:=zd.1 h
      push Not at h
      obtain ⟨x,x1,x2⟩:=h
      have m:k≤2*(k/2)+1∧2*(k/2)+1≤ k+1:=by omega
      obtain ⟨y,y1,y2⟩:=mem_closure_iff.1 (show a+(2*(k/2:ℕ)+1)*w∈closure (I k) by
        rw [closure_Ioo (by simp [g,w0.ne'])]
        constructor
        · simpa [g] using g1 m.1
        · simpa [g] using g1 m.2) _ (isOpen_lt continuous_const c) (zd.1 h1).2
      obtain ⟨z,z1,z2⟩:=isPreconnected_Ioo.intermediate_value x1 y2 c.continuousOn ⟨x2,y1.le⟩
      exact ⟨q z,by simp [p,(e z).2 z2],z,z1,rfl⟩
    · rintro y - j ⟨hj,z,hz,rfl⟩ l ⟨hl,x,hx,h⟩
      by_contra t
      rw [i (o (zd.1 hl).1 hx) (o (zd.1 hj).1 hz) h] at hx
      exact Set.disjoint_left.1 (D t) hz hx
  calc _=∑k∈K,zb w:=by simp [k]
    _≤∑k∈K,(volume ({x|0< F x}∩I k)+if ¬∀x∈I k,0< F x then zb w else 0):=sum_le_sum fun k _=>by
      split_ifs with h
      · rw [Set.inter_eq_right.2 (show I k⊆{x|0< F x} from h)]
        simp [I,g,add_mul]
      · exact le_add_self
    _=volume (⋃k∈K,{x|0< F x}∩I k)+#{k∈K|¬∀x∈I k,0< F x}*zb w:=by
      rw [sum_add_distrib,measure_biUnion_finset (fun _ _ _ _ h=>(D h).mono Set.inter_subset_right Set.inter_subset_right) fun k _=>((isOpen_lt continuous_const c).inter isOpen_Ioo).measurableSet,←sum_filter]
      simp
    _≤_:=by
      gcongr
      exact iUnion₂_subset fun k h=>Set.inter_subset_inter_right _ (o h)
noncomputable def U (y r z u k c f h:ℝ):ℝ:=(1:ℝ)^2*y^2*r^2+4/27*f^3*y*z^3+2*h*f*(1:ℝ)*u*y*r+h^2*f^2*(u^2-4/3*z^2)+4*h^3*(1:ℝ)*k*r+4*h^4*f*c-4*h^6
noncomputable def T (α β f θ h:ℝ):ℝ:=U (zg (5*θ+α)) (zg (2*θ+α+β)) (zg (3*θ+α)) (zg (2*θ)) (zi (5*θ+α)) (zi (2*θ)) f h
noncomputable def S (k:ℕ) (φ:ℝ):ℂ[X]:=C (zf (φ*Complex.I)*(-Complex.I/2))*X^(2*k)+C (zf (-φ*Complex.I)*(Complex.I/2))
lemma R (α β f h):2*#{i∈zc 512|0< T α β f (-za+(2*(i:ℕ)+1)*(za/512)) h}*zb (za/512)≤ volume ({θ|0< T α β f θ h}∩Set.Ioo (-za) za)+28*zb (za/512):=by
  have p:=zj
  have r:-za+2*(512:ℕ)*(za/512)=za:=by push_cast;ring
  have s (k φ) (θ:ℝ):(S k φ).eval (zf (θ*Complex.I))=zf (θ*Complex.I)^k*zg (k*θ+φ):=by
    rw [S,two_mul,pow_add]
    simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X]
    rw [←zo]
    push_cast [zp]
    simp only [add_mul,neg_add,zq,neg_mul,zr]
    field_simp
    ring_nf
  have:=M (F:=(T α β f · h)) (a:=-za) (w:=za/512) (n:=512) (d:=28) (q:=fun θ=>zf (θ*Complex.I)) (P:=S 5 α^2*S 2 (α+β)^2+C (4/27*f^3:ℂ)*S 5 α*S 3 α^3+C (2*h*f:ℂ)*X^5*S 2 0*S 5 α*S 2 (α+β)+C (h^2*f^2:ℂ)*X^8*(X^2*S 2 0^2-C (4/3)*S 3 α^2)+C (4*h^3:ℂ)*X^7*S 5 (α+za/2)*S 2 (α+β)+C (4*h^4*f:ℂ)*X^12*S 2 (za/2)-C (4*h^6:ℂ)*X^14) (by unfold T U;fun_prop) (by positivity) ?_ ?_ ?_
  · rwa [r] at this
  · unfold S
    compute_degree
  · rw [r]
    intro x hx y hy e
    simpa using zs (by simpa using hx.1) (by simpa using hx.2.le) (by simpa using hy.1) (by simpa using hy.2.le) e
  · intro θ
    trans zf (θ*Complex.I)^14*T α β f θ h=0
    · simp only [eval_add,eval_sub,eval_mul,eval_C,eval_pow,eval_X,s,←add_assoc,Real.sin_add_pi_div_two,add_zero,T,U]
      push_cast
      ring_nf
    · simp [zt]
lemma L (y r z u k c f):2*#{j∈zc 448|0< U y r z u k c f (-(7/4)+(2*(j:ℕ)+1)*(1/256))}*zb (1/256)≤ volume {h|0< U y r z u k c f h}+6*zb (1/256):=by
  refine (M (F:=U y r z u k c f) (d:=6) (q:=(↑)) (P:=C (y^2*r^2+4/27*f^3*y*z^3:ℂ)+C (2*f*u*y*r:ℂ)*X+C (f^2*(u^2-4/3*z^2):ℂ)*X^2+C (4*k*r:ℂ)*X^3+C (4*f*c:ℂ)*X^4-C 4*X^6) (by unfold U;fun_prop) (by norm_num) (by compute_degree) zu.injOn fun x=>?_).trans (by gcongr;exacts [Set.inter_subset_left,le_rfl])
  rw [←zv,U]
  simp only [eval_add,eval_sub,eval_mul,eval_C,eval_pow,eval_X]
  push_cast
  ring_nf
theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2:=by
  intro α β f s ⟨s1,s2,s3⟩
  have p:=zj
  let V (θ):=volume {h|0< T α β f θ h}
  have m (θ):Continuous (T α β f θ):=by unfold T U;fun_prop
  suffices zb (36/17)<∫⁻θ in Set.Icc 0 za,V θ by
    refine this.trans_eq (lintegral_congr fun θ=>?_)
    refine (lintegral_indicator_one (isOpen_lt continuous_const (m θ)).measurableSet).symm.trans ?_
    simp [Set.indicator_apply,T,U]
  have r (θ h):T α β f (θ-za) h=T α β f θ (-h):=by
    rw [T,show 5*(θ-za)+α=5*θ+α-za-(2:ℕ)*(2*za) by push_cast;ring,show 2*(θ-za)+α+β=2*θ+α+β-2*za by ring,show 3*(θ-za)+α=3*θ+α-za-2*za by ring,show 2*(θ-za)=2*θ-2*za by ring]
    simp only [T,U,Real.sin_sub_two_pi,Real.cos_sub_two_pi,Real.sin_sub_nat_mul_two_pi,Real.cos_sub_nat_mul_two_pi,Real.sin_sub_pi,Real.cos_sub_pi]
    ring
  let H (j:ℕ):ℝ:=-(7/4)+(2*j+1)*(1/256)
  let J:=Set.Ioo (-za) za
  have n {j} (h:j∈zc 448):#(s j)+#(s (447-j))≤#{i∈zc 512|0< T α β f (-za+(2*(i:ℕ)+1)*(za/512)) (H j)}:=by
    have h:=ze.1 h
    have q {i} (h:i∈s (447-j)):=ze.1 (s1 _ (by omega) h)
    rw [←Finset.card_image_of_injective _ (add_left_injective 256),←card_union_of_disjoint]
    · refine card_le_card fun i k=>?_
      rcases Finset.mem_union.1 k with k|k
      · obtain ⟨i,l,rfl⟩:=zk.1 k
        have:=ze.1 (s1 _ h l)
        refine zd.2 ⟨ze.2 (by omega),?_⟩
        convert s2 _ h _ l using 1
        simp only [T,U,H]
        push_cast
        ring_nf
      · refine zd.2 ⟨ze.2 ((q k).trans (by simp)),?_⟩
        rw [show -za+(2*(i:ℝ)+1)*(za/512)=(2*(i:ℝ)+1)*(za/512)-za by ring,r]
        convert s2 _ (by omega) _ k using 1
        simp only [T,U,H]
        push_cast [show j≤447 by omega]
        ring_nf
    · refine Finset.disjoint_left.2 fun i k l=>?_
      obtain ⟨i,-,rfl⟩:=zk.1 k
      have:=q l
      omega
  have N:=Finset.sum_range_reflect (fun j=>#(s j)) 448
  have R1:=sum_le_sum fun j h=>(mul_le_mul_left (mul_le_mul_right (Nat.cast_le.2 (n h)) 2) _).trans (R α β f (H j))
  rw [←sum_mul,←mul_sum,←Nat.cast_sum,sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at R1
  have R2:(∑j∈zc 448,volume ({θ|0< T α β f θ (H j)}∩J))*(2*zb (1/256))≤∫⁻θ in J,(V θ+6*zb (1/256)):=by
    have o (j):MeasurableSet {θ|0< T α β f θ (H j)}:=(isOpen_lt continuous_const (by unfold T U;fun_prop)).measurableSet
    simp only [←Measure.restrict_apply (o _),←lintegral_indicator_one (o _)]
    rw [←lintegral_finsetSum _ fun j _=>measurable_one.indicator (o j),←lintegral_mul_const' _ _ (by finiteness)]
    refine lintegral_mono fun θ=>(le_of_eq ?_).trans (L ..)
    rw [card_filter]
    push_cast
    simp only [Set.indicator_apply,Set.mem_ofPred_eq,Pi.one_apply,H,T]
    ring
  have v (θ):V (θ-za)=V θ:=by
    simp only [V,r]
    exact Measure.measure_preimage_neg volume {h|0< T α β f θ h}
  have w:=(measurePreserving_sub_right volume za).setLIntegral_comp_preimage_emb (measurableEmbedding_subRight _) V (Set.Icc (-za) 0)
  have R3:∫⁻θ in J,V θ≤2*∫⁻θ in Set.Icc 0 za,V θ:=calc
    _≤_:=lintegral_mono_set (t:=Set.Icc (-za) 0∪Set.Icc 0 za) (by
      rw [Set.Icc_union_Icc_eq_Icc (by linarith) p.le]
      exact Set.Ioo_subset_Icc_self)
    _≤_:=lintegral_union_le _ _ _
    _=_:=by
      rw [←w]
      simp [v,two_mul]
  rw [lintegral_add_right _ measurable_const,setLIntegral_const,Real.volume_Ioo] at R2
  by_contra! a
  have q:=calc 2*((51984:ℕ):ℝ≥0∞)*zb (za/512)*(2*zb (1/256))≤_:=mul_le_mul_left ((mul_le_mul_left (mul_le_mul_right (Nat.cast_le.2 (by simp at N;omega)) 2) _).trans R1) _
    _=_:=add_mul ..
    _≤_:=add_le_add_left (R2.trans (add_le_add_left (R3.trans (mul_le_mul_right a 2)) _)) _
  have q:=zw (by finiteness) q
  rw [zl (by finiteness) (by finiteness),zl (by finiteness) (by finiteness)] at q
  simp [p.le] at q
  rw [zm (by positivity),zm (by positivity)] at q
  linarith [Real.pi_gt_d6]
