import OMAStatements.S_burdzy_fleming_viot_lipschitz_nonextinction
import Mathlib
/-!
Problem: https://lefttosolve.com/problem/burdzy-fleming-viot-lipschitz-nonextinction
Upstream: https://sites.math.washington.edu/~burdzy/open_mathjax.php
Credit: @agi2029

The answer is no. There is a bounded connected open set D in R^3 with Lipschitz boundary (with a large
Lipschitz constant) in which three particles jump infinitely often in finite time with positive probability.
So d = 2 (space R^3) and k = 1 (three particles) refute the statement.

Idea. D is a box above a floor that carries a self-similar forest of thin closed pillars around one point,
the origin. Lin and Lu (arXiv:2610.18802) found that a slowly varying density of pillars drives a group of
three particles in one direction (a one-way current); they used it in a domain that is not Lipschitz. Here
the current pushes the group towards the origin along the floor, and the pillars are closed off by tops, so
that D lies above the graph of one Lipschitz function. The whole proof is one explicit function V of the
three positions with four properties (structure Score): its drift is at most -c, it does not increase on
average at a jump, it is continuous up to the walls, and it is comparable to a power of the size of the group.

* Cert, cert_of, currents: the size of the current, from exact integer arithmetic checked by the kernel.
* Par, Lift, Geo: the constants and the geometry of the forest.
* Om, In, Dd: the function that is zero on the walls, the open region, the walls.
* exists_score: the function V exists.
* dynO, polar, tie, Sys.stage: Dynkin's inequality for one stage; every stage ends, never at the origin, and
  never with two particles on the walls at once.
* Sys.main, Sys.disproof: all stages together, for the exact hypotheses of the statement.
* Rm, Rm_lip, Rm_conn, Rm_null: the domain and its properties.
Comments and spaces were removed below to keep the file small.
-/
section
open scoped ENNReal
namespace FV
noncomputable abbrev L1 (ι:Type):=lp (fun _:ι=>ℂ) 1
variable{ι:Type} [DecidableEq ι] {X:Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
noncomputable def bs (i:ι):L1 ι:=lp.single 1 i (1:ℂ)
lemma norm_bs (i:ι):‖bs i‖=1:=by rw[bs,lp.norm_single (by norm_num)]; simp
omit [DecidableEq ι] in
lemma hasSum_norm (f:L1 ι):HasSum (fun i=>‖f i‖) ‖f‖:=by
 have:=lp.hasSum_norm (p:=1) (by simp) f
 simpa using this
lemma hasSum_bs (f:L1 ι):HasSum (fun i=>f i•bs i) f:=by
 have:=lp.hasSum_single (p:=1) (by simp) f
 convert this using 2 with i
 rw[bs,←lp.single_smul]; simp
noncomputable def mk (v:ι→ X) (C:ℝ) (h:∀i,‖v i‖≤C):L1 ι →L[ℂ] X:=
 LinearMap.mkContinuous
  {
   toFun:=fun f=>∑' i,f i•v i
   map_add':=fun f g=>by
    have hs:∀f:L1 ι,Summable fun i=>f i•v i:=fun f=>
     .of_norm_bounded ((hasSum_norm f).summable.mul_right C) fun i=>by rw[norm_smul]; exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)
    rw[←(hs f).tsum_add (hs g)]; exact tsum_congr fun i=>by simp[add_smul]
   map_smul':=fun c f=>by simp only[RingHom.id_apply]; rw[←tsum_const_smul'']; exact tsum_congr fun i=>by simp[mul_smul] }
  C fun f=>by
   have:=(hasSum_norm f).mul_right C
   rw[mul_comm C]
   refine tsum_of_norm_bounded this fun i=>?_
   rw[norm_smul]; exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)
lemma mk_apply (v:ι→ X) (C:ℝ) (h:∀i,‖v i‖≤C) (f:L1 ι):mk v C h f=∑' i,f i•v i:=rfl
lemma mk_bs (v:ι→ X) (C:ℝ) (h:∀i,‖v i‖≤C) (i:ι):mk v C h (bs i)=v i:=by
 rw[mk_apply,tsum_eq_single i]
 ·simp[bs]
 ·intro j hj; simp[bs,Pi.single_eq_of_ne hj]
omit [CompleteSpace X] in
lemma ext_bs {A B:L1 ι →L[ℂ] X} (h:∀i,A (bs i)=B (bs i)):A=B:=by
 ext1 f
 have h1:=(hasSum_bs f).mapL A
 have h2:=(hasSum_bs f).mapL B
 simp only[map_smul,h] at h1 h2
 exact h1.unique h2
omit [CompleteSpace X] in
lemma norm_apply_le (A:L1 ι →L[ℂ] X) {C:ℝ} (h:∀i,‖A (bs i)‖≤C) (f:L1 ι):‖A f‖≤C*‖f‖:=by
 have h1:=(hasSum_bs f).mapL A
 rw[←h1.tsum_eq,mul_comm]
 refine tsum_of_norm_bounded ((hasSum_norm f).mul_right C) fun i=>?_
 rw[map_smul,norm_smul]; exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)
lemma opNorm_le (A:L1 ι →L[ℂ] X) {C:ℝ} (hC:0≤C) (h:∀i,‖A (bs i)‖≤C):‖A‖≤C:=
 A.opNorm_le_bound hC (norm_apply_le A h)
end FV
end
section
namespace FV
abbrev M3:=ℤ×ℤ×ℤ
abbrev I3:=Fin 3×M3
def gt (n:M3) (i:Fin 3):ℤ:=match i with | 0=>n.1 | 1=>n.2.1 | 2=>n.2.2
def st (n:M3) (i:Fin 3) (v:ℤ):M3:=match i with | 0=>(v,n.2.1,n.2.2) | 1=>(n.1,v,n.2.2) | 2=>(n.1,n.2.1,v)
def mv (n:M3) (i j:Fin 3):M3:=st (st n j (gt n j+gt n i)) i 0
def sh (n:M3) (i:Fin 3) (k:ℤ):M3:=st n i (gt n i+k)
abbrev Li:=List (I3×ℚ×ℚ)
noncomputable def cc (c:ℚ×ℚ):ℂ:=(c.1:ℂ)+(c.2:ℂ)*Complex.I
noncomputable def vl (L:Li):L1 I3:=(L.map fun p=>cc p.2•bs p.1).sum
def oth (i:Fin 3):List (Fin 3):=match i with | 0=>[1,2] | 1=>[0,2] | 2=>[0,1]
def hf:ℚ×ℚ:=(1/2,0)
def k0L (p:I3):Li:=
 (oth p.1).flatMap (fun i=>(oth i).map fun j=>((p.1,mv p.2 i j),hf)) ++
 (oth p.1).map fun m=>((m,mv p.2 p.1 m),hf)
def k0L' (p:I3):Li:=if p.2=(0,0,0) then [(p,(3/2,0))] else k0L p
def aL:List (ℤ×ℚ×ℚ):=[(1,1/2,0),(-1,1/2,0),(2,0,1/2),(-2,0,-1/2)]
def k1L (p:I3):Li:=aL.flatMap fun q=>
 ([0,1,2].map fun i=>((p.1,sh p.2 i q.1),(-q.2.1,-q.2.2))) ++
 (oth p.1).flatMap (fun i=>(oth i).map fun j=>((p.1,sh (mv p.2 i j) i q.1),(q.2.1/2,q.2.2/2))) ++
 (oth p.1).map fun m=>((m,sh (mv p.2 p.1 m) p.1 q.1),(q.2.1/2,q.2.2/2))
lemma vl_nil:vl []=0:=by simp[vl]
lemma vl_cons (p:I3×ℚ×ℚ) (L:Li):vl (p :: L)=cc p.2•bs p.1+vl L:=by simp[vl]
lemma vl_append (L M:Li):vl (L ++ M)=vl L+vl M:=by simp[vl]
def nl (L:Li):ℚ:=(L.map fun p=>|p.2.1| + |p.2.2|).sum
lemma norm_cc (c:ℚ×ℚ):‖cc c‖≤((|c.1| + |c.2|:ℚ):ℝ):=by
 unfold cc
 refine(norm_add_le _ _).trans ?_
 rw[norm_mul,Complex.norm_I,mul_one]
 have:∀q:ℚ,‖(q:ℂ)‖ = |(q:ℝ)|:=fun q=>by rw[←Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs]
 rw[this,this]; push_cast; rfl
lemma map_vl_le {X:Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (A:L1 I3 →L[ℂ] X) (L:Li) {C:ℝ}
  (h:∀p∈L,‖A (bs p.1)‖≤C):‖A (vl L)‖≤ nl L*C:=by
 induction L with
 | nil=>simp[vl_nil,nl]
 | cons p L ih=>
  rw[vl_cons,map_add,map_smul]
  have h1:=ih fun q hq=>h q (List.mem_cons_of_mem _ hq)
  have h2:=h p List.mem_cons_self
  have h3:=norm_cc p.2
  refine(norm_add_le _ _).trans ?_
  rw[norm_smul]
  have:(nl (p :: L):ℝ)=((|p.2.1| + |p.2.2|:ℚ):ℝ)+nl L:=by simp[nl]
  rw[this,add_mul]
  exact add_le_add (mul_le_mul h3 h2 (norm_nonneg _) ((norm_nonneg _).trans h3)) h1
lemma norm_vl_le (L:Li):‖vl L‖≤ nl L:=by simpa using map_vl_le (ContinuousLinearMap.id ℂ _) L (C:=1) fun p _=>by simp[norm_bs]
lemma nl_k0 (p:I3):nl (k0L p)=3:=by obtain⟨l,n⟩:=p; fin_cases l<;>simp[k0L,oth,nl,hf]<;>norm_num
lemma nl_k0' (p:I3):nl (k0L' p)≤3:=by
 unfold k0L'; split_ifs
 ·simp[nl]; norm_num[abs_of_pos]
 ·exact(nl_k0 p).le
lemma nl_k1 (p:I3):nl (k1L p)=12:=by obtain⟨l,n⟩:=p; fin_cases l<;>simp[k1L,aL,oth,nl,abs_div]<;>norm_num[abs_of_pos]
noncomputable def K0:L1 I3 →L[ℂ] L1 I3:=mk (fun p=>vl (k0L p)) 3 fun p=>(norm_vl_le _).trans (by rw[nl_k0]; norm_num)
noncomputable def K0':L1 I3 →L[ℂ] L1 I3:=mk (fun p=>vl (k0L' p)) 3 fun p=>(norm_vl_le _).trans (by exact_mod_cast nl_k0' p)
noncomputable def K1:L1 I3 →L[ℂ] L1 I3:=mk (fun p=>vl (k1L p)) 12 fun p=>(norm_vl_le _).trans (by rw[nl_k1]; norm_num)
def sq (n:M3):ℚ:=(n.1:ℚ)^2+(n.2.1:ℚ)^2+(n.2.2:ℚ)^2
def nu (r:ℚ) (n:M3):ℚ:=3*r+sq n/2
lemma sq_nonneg' (n:M3):0≤ sq n:=by unfold sq; positivity
lemma one_le_sq {n:M3} (h:n≠(0,0,0)):1≤ sq n:=by
 obtain⟨a,b,c⟩:=n
 have:(1:ℤ)≤ a^2+b^2+c^2:=by
  by_contra hh
  have h1:a^2+b^2+c^2≤0:=by omega
  have ha:a=0:=by nlinarith[sq_nonneg a,sq_nonneg b,sq_nonneg c]
  have hb:b=0:=by nlinarith[sq_nonneg a,sq_nonneg b,sq_nonneg c]
  have hc:c=0:=by nlinarith[sq_nonneg a,sq_nonneg b,sq_nonneg c]
  exact h (by simp[ha,hb,hc])
 unfold sq; exact_mod_cast this
noncomputable def mult (m:I3→ℂ) (C:ℝ) (h:∀p,‖m p‖≤C):L1 I3 →L[ℂ] L1 I3:=
 mk (fun p=>m p•bs p) C fun p=>by rw[norm_smul,norm_bs,mul_one]; exact h p
lemma mult_bs (m:I3→ℂ) (C:ℝ) (h:∀p,‖m p‖≤C) (p:I3):mult m C h (bs p)=m p•bs p:=mk_bs _ _ _ _
lemma K0_bs (p:I3):K0 (bs p)=vl (k0L p):=mk_bs _ _ _ _
lemma K0'_bs (p:I3):K0' (bs p)=vl (k0L' p):=mk_bs _ _ _ _
lemma K1_bs (p:I3):K1 (bs p)=vl (k1L p):=mk_bs _ _ _ _
end FV
end
section
namespace FV
abbrev Op:=L1 I3 →L[ℂ] L1 I3
lemma nu_pos {r:ℚ} (hr:1≤ r) (n:M3):0<nu r n:=by unfold nu; have:=sq_nonneg' n; linarith
lemma nu_ge {r:ℚ} (n:M3):3*r≤ nu r n:=by unfold nu; have:=sq_nonneg' n; linarith
lemma norm_ratC (q:ℚ):‖(q:ℂ)‖ = |(q:ℝ)|:=by rw[←Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs]
lemma nuinv {r:ℚ} (hr:1≤ r) (n:M3):‖((1/nu r n:ℚ):ℂ)‖≤((1/(3*r):ℚ):ℝ):=by
 rw[norm_ratC,abs_of_pos (by exact_mod_cast one_div_pos.2 (nu_pos hr n))]
 exact_mod_cast one_div_le_one_div_of_le (by linarith) (nu_ge n)
noncomputable def J (r:ℚ) (hr:1≤ r):Op:=mult (fun p=>((1/nu r p.2:ℚ):ℂ)) ((1/(3*r):ℚ):ℝ) fun p=>nuinv hr p.2
lemma J_bs {r:ℚ} (hr:1≤ r) (p:I3):J r hr (bs p)=((1/nu r p.2:ℚ):ℂ)•bs p:=mult_bs _ _ _ _
noncomputable def T0 (r:ℚ) (hr:1≤ r):Op:=(J r hr).comp ((r:ℂ)•K0')
noncomputable def T1 (r:ℚ) (hr:1≤ r):Op:=(J r hr).comp ((r:ℂ)•K1)
noncomputable def TT (r:ℚ) (hr:1≤ r) (ε:ℝ):Op:=T0 r hr+(ε:ℂ)•T1 r hr
lemma J_vl_le {r:ℚ} (hr:1≤ r) (L:Li):‖J r hr ((r:ℂ)•vl L)‖≤ nl L/3:=by
 rw[map_smul,norm_smul]
 have h:=map_vl_le (J r hr) L (C:=((1/(3*r):ℚ):ℝ)) fun p _=>by rw[J_bs,norm_smul,norm_bs,mul_one]; exact nuinv hr _
 have hr0:(0:ℝ)<r:=by exact_mod_cast (by linarith:(0:ℚ)<r)
 rw[norm_ratC,abs_of_pos hr0]
 calc
  (r:ℝ)*_≤ r*(nl L*((1/(3*r):ℚ):ℝ)):=by gcongr
  _=_:=by push_cast; field_simp
lemma T0_bs_le {r:ℚ} (hr:1≤ r) (p:I3):‖T0 r hr (bs p)‖≤1:=by
 have:T0 r hr (bs p)=J r hr ((r:ℂ)•vl (k0L' p)):=by simp[T0,K0'_bs]
 rw[this]
 refine(J_vl_le hr _).trans ?_
 have:(nl (k0L' p):ℝ)≤3:=by exact_mod_cast nl_k0' p
 linarith
lemma T0_bs_zero {r:ℚ} (hr:1≤ r) (l:Fin 3):‖T0 r hr (bs (l,(0,0,0)))‖≤1/2:=by
 have:T0 r hr (bs (l,(0,0,0)))=J r hr ((r:ℂ)•vl (k0L' (l,(0,0,0)))):=by simp[T0,K0'_bs]
 rw[this]
 refine(J_vl_le hr _).trans ?_
 have:(nl (k0L' (l,(0,0,0))):ℝ)=3/2:=by simp[k0L',nl]; norm_num[abs_of_pos]
 linarith
lemma T1_le {r:ℚ} (hr:1≤ r):‖T1 r hr‖≤4:=opNorm_le _ (by norm_num) fun p=>by
 have:T1 r hr (bs p)=J r hr ((r:ℂ)•vl (k1L p)):=by simp[T1,K1_bs]
 rw[this]
 refine(J_vl_le hr _).trans ?_
 rw[nl_k1]; norm_num
lemma T0_le {r:ℚ} (hr:1≤ r):‖T0 r hr‖≤1:=opNorm_le _ (by norm_num) (T0_bs_le hr)
lemma T00_le {r:ℚ} (hr:1≤ r) (hr2:r≤2):‖T0 r hr*T0 r hr‖≤12/13:=opNorm_le _ (by norm_num) fun p=>by
 have:(T0 r hr*T0 r hr) (bs p)=((T0 r hr).comp ((J r hr).comp ((r:ℂ)•ContinuousLinearMap.id ℂ _))) (vl (k0L' p)):=by simp[T0,K0'_bs]
 rw[this]
 have hn:(nl (k0L' p):ℝ)≤3:=by exact_mod_cast nl_k0' p
 refine(map_vl_le _ _ (C:=4/13) fun q _=>?_).trans (by linarith)
 have e:((T0 r hr).comp ((J r hr).comp ((r:ℂ)•ContinuousLinearMap.id ℂ _))) (bs q.1) =
   (((r/nu r q.1.2:ℚ)):ℂ)•T0 r hr (bs q.1):=by
  simp[J_bs,smul_smul,div_eq_mul_inv]
 rw[e,norm_smul,norm_ratC,abs_of_nonneg (by exact_mod_cast (div_pos (by linarith) (nu_pos hr _)).le)]
 by_cases h0:q.1.2=(0,0,0)
 ·have e2:q.1=(q.1.1,(0,0,0)):=by rw[←h0]
  have h1:‖T0 r hr (bs q.1)‖≤1/2:=by rw[e2]; exact T0_bs_zero hr _
  have h2:((r/nu r q.1.2:ℚ):ℝ)=1/3:=by
   have:r/nu r q.1.2=1/3:=by rw[h0]; simp[nu,sq]; field_simp
   rw[this]; norm_num
  rw[h2]; linarith
 ·have h2:((r/nu r q.1.2:ℚ):ℝ)≤4/13:=by
   have:r/nu r q.1.2≤4/13:=by rw[div_le_iff₀ (nu_pos hr _)]; unfold nu; have:=one_le_sq h0; linarith
   have h:=(Rat.cast_le (K:=ℝ)).2 this; push_cast at h ⊢; exact h
  have h3:=T0_bs_le hr q.1
  have h4:(0:ℝ)≤((r/nu r q.1.2:ℚ):ℝ):=by exact_mod_cast (div_pos (by linarith) (nu_pos hr _)).le
  nlinarith[norm_nonneg (T0 r hr (bs q.1))]
section
variable{r:ℚ} (hr:1≤ r) (hr2:r≤2) {ε:ℝ} (h0:0≤ε) (h1:ε≤1/300)
include hr2 h0 h1
lemma TT_le:‖TT r hr ε‖≤2:=by
 have a:=T0_le hr; have b:=T1_le hr
 have c:‖(ε:ℂ)•T1 r hr‖≤ε*4:=by rw[norm_smul,Complex.norm_real,Real.norm_of_nonneg h0]; gcongr
 have:=norm_add_le (T0 r hr) ((ε:ℂ)•T1 r hr)
 unfold TT; linarith
lemma TT2_le:‖TT r hr ε*TT r hr ε‖≤25/26:=by
 have a:=T0_le hr; have b:=T1_le hr; have d:=T00_le hr hr2
 set A:=T0 r hr; set B:=(ε:ℂ)•T1 r hr with hB
 have c:‖B‖≤ε*4:=by rw[hB,norm_smul,Complex.norm_real,Real.norm_of_nonneg h0]; gcongr
 have e:TT r hr ε*TT r hr ε=A*A+(A*B+(B*A+B*B)):=by
  have:TT r hr ε=A+B:=rfl
  rw[this]; noncomm_ring
 rw[e]
 have n1:=norm_add_le (A*A) (A*B+(B*A+B*B))
 have n2:=norm_add_le (A*B) (B*A+B*B)
 have n3:=norm_add_le (B*A) (B*B)
 have m1:=norm_mul_le A B; have m2:=norm_mul_le B A; have m3:=norm_mul_le B B
 have p1:‖A‖*‖B‖≤1*(ε*4):=mul_le_mul a c (norm_nonneg _) (by norm_num)
 have p2:‖B‖*‖A‖≤(ε*4)*1:=mul_le_mul c a (norm_nonneg _) (by positivity)
 have p3:‖B‖*‖B‖≤(ε*4)*(ε*4):=mul_le_mul c c (norm_nonneg _) (by positivity)
 nlinarith
lemma exists_inv:∃U:Op,(1-TT r hr ε)*U=1∧U*(1-TT r hr ε)=1∧‖U‖≤78:=by
 set T:=TT r hr ε
 have hT:=TT_le hr hr2 h0 h1
 have h2:=TT2_le hr hr2 h0 h1
 have hlt:‖T*T‖<1:=h2.trans_lt (by norm_num)
 let G:Op:=∑' n:ℕ,(T*T)^n
 have g1:(1-T*T)*G=1:=mul_neg_geom_series _ hlt
 have g2:G*(1-T*T)=1:=geom_series_mul_neg _ hlt
 have g3:‖G‖≤26:=by
  refine(tsum_geometric_le_of_norm_lt_one _ hlt).trans ?_
  have:‖(1:Op)‖≤1:=ContinuousLinearMap.norm_id_le
  have:(1-‖T*T‖)⁻¹≤26:=by rw[inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  linarith
 refine⟨(1+T)*G,?_,?_,?_⟩
 ·calc
   (1-T)*((1+T)*G)=(1-T*T)*G:=by noncomm_ring
   _=1:=g1
 ·have c:(1+T)*G=G*(1+T):=by
   have hc:(1-T*T)*(1+T)=(1+T)*(1-T*T):=by noncomm_ring
   calc
    (1+T)*G=(G*(1-T*T))*((1+T)*G):=by rw[g2,one_mul]
    _=G*((1-T*T)*(1+T))*G:=by simp only[mul_assoc]
    _=G*(1+T)*((1-T*T)*G):=by rw[hc]; simp only[mul_assoc]
    _=_:=by rw[g1,mul_one]
  calc
   (1+T)*G*(1-T)=G*((1+T)*(1-T)):=by rw[c,mul_assoc]
   _=G*(1-T*T):=by congr 1; noncomm_ring
   _=1:=g2
 ·refine(norm_mul_le _ _).trans ?_
  have:‖1+T‖≤3:=by
   refine(norm_add_le _ _).trans ?_
   have:‖(1:Op)‖≤1:=ContinuousLinearMap.norm_id_le
   linarith
  nlinarith[norm_nonneg G,norm_nonneg (1+T)]
end
end FV
end
section
namespace FV
def cmul (a b:ℚ×ℚ):ℚ×ℚ:=(a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
def csc (t:ℚ) (a:ℚ×ℚ):ℚ×ℚ:=(t*a.1,t*a.2)
lemma cc_cmul (a b:ℚ×ℚ):cc (cmul a b)=cc a*cc b:=by unfold cc cmul; push_cast; ring_nf; rw[Complex.I_sq]; ring
lemma cc_csc (t:ℚ) (a:ℚ×ℚ):cc (csc t a)=(t:ℂ)*cc a:=by unfold cc csc; push_cast; ring
lemma cc_add (a b:ℚ×ℚ):cc (a.1+b.1,a.2+b.2)=cc a+cc b:=by unfold cc; push_cast; ring
def apL (f:I3→ Li) (L:Li):Li:=L.flatMap fun p=>(f p.1).map fun q=>(q.1,cmul p.2 q.2)
lemma vl_map_cmul (c:ℚ×ℚ) (L:Li):vl (L.map fun q=>(q.1,cmul c q.2))=cc c•vl L:=by
 induction L with
 | nil=>simp[vl_nil]
 | cons p L ih=>rw[List.map_cons,vl_cons,vl_cons,ih,smul_add,smul_smul,cc_cmul]
lemma vl_apL (A:Op) (f:I3→ Li) (h:∀p,A (bs p)=vl (f p)) (L:Li):A (vl L)=vl (apL f L):=by
 induction L with
 | nil=>simp[vl_nil,apL]
 | cons p L ih=>
  have:apL f (p :: L)=(f p.1).map (fun q=>(q.1,cmul p.2 q.2)) ++ apL f L:=by simp[apL]
  rw[this,vl_append,vl_map_cmul,vl_cons,map_add,map_smul,ih,h]
def ky (p:I3):ℕ:=(((p.2.1+50).toNat*100+(p.2.2.1+50).toNat)*100+(p.2.2.2+50).toNat)*3+p.1.1
def neg (L:Li):Li:=L.map fun q=>(q.1,cmul (-1,0) q.2)
lemma vl_neg (L:Li):vl (neg L) = - vl L:=by unfold neg; rw[vl_map_cmul]; simp[cc]
def T0L (r:ℚ) (p:I3):Li:=(k0L' p).map fun q=>(q.1,csc (r/nu r q.1.2) q.2)
def T1L (r:ℚ) (p:I3):Li:=(k1L p).map fun q=>(q.1,csc (r/nu r q.1.2) q.2)
lemma J_vl {r:ℚ} (hr:1≤ r) (L:Li):J r hr ((r:ℂ)•vl L)=vl (L.map fun q=>(q.1,csc (r/nu r q.1.2) q.2)):=by
 induction L with
 | nil=>simp[vl_nil]
 | cons p L ih=>
  rw[List.map_cons,vl_cons,vl_cons,smul_add,map_add,ih,cc_csc,map_smul,map_smul,J_bs,smul_smul,smul_smul]
  congr 2; push_cast; ring
lemma T0_vl {r:ℚ} (hr:1≤ r) (L:Li):T0 r hr (vl L)=vl (apL (T0L r) L):=
 vl_apL _ _ (fun p=>by simp only[T0,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,K0'_bs]; exact J_vl hr _) L
lemma T1_vl {r:ℚ} (hr:1≤ r) (L:Li):T1 r hr (vl L)=vl (apL (T1L r) L):=
 vl_apL _ _ (fun p=>by simp only[T1,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,K1_bs]; exact J_vl hr _) L
lemma JD_bound {r:ℚ} (hr:1≤ r) (p:I3):‖cc (0,(gt p.2 p.1:ℚ)/nu r p.2)‖≤1:=by
 refine(norm_cc _).trans ?_
 have h:|(gt p.2 p.1:ℚ)|≤ nu r p.2:=by
  have h1:(gt p.2 p.1:ℚ)^2≤ sq p.2:=by
   obtain⟨l,a,b,c⟩:=p
   fin_cases l<;>simp only[gt,sq]<;>nlinarith[sq_nonneg (a:ℚ),sq_nonneg (b:ℚ),sq_nonneg (c:ℚ)]
  unfold nu; rw[abs_le]; constructor<;>nlinarith[sq_nonneg ((gt p.2 p.1:ℚ)-1),sq_nonneg ((gt p.2 p.1:ℚ)+1)]
 have:|(0:ℚ)| + |(gt p.2 p.1:ℚ)/nu r p.2|≤1:=by
  rw[abs_zero,zero_add,abs_div,abs_of_pos (nu_pos hr _)]
  exact(div_le_one (nu_pos hr _)).2 h
 exact_mod_cast this
noncomputable def JD (r:ℚ) (hr:1≤ r):Op:=mult (fun p=>cc (0,(gt p.2 p.1:ℚ)/nu r p.2)) 1 (JD_bound hr)
def JDL (r:ℚ) (p:I3):Li:=[(p,(0,(gt p.2 p.1:ℚ)/nu r p.2))]
lemma JD_vl {r:ℚ} (hr:1≤ r) (L:Li):JD r hr (vl L)=vl (apL (JDL r) L):=
 vl_apL _ _ (fun p=>by simp[JD,mult_bs,JDL,vl_cons,vl_nil]) L
def tm (n:M3):ℤ:=n.1+n.2.1+n.2.2
noncomputable def P0:Op:=mult (fun p=>if tm p.2=0 then 1 else 0) 1 fun p=>by split_ifs<;>simp
def flt (L:Li):Li:=L.filter fun p=>tm p.1.2=0
lemma P0_vl (L:Li):P0 (vl L)=vl (flt L):=by
 induction L with
 | nil=>simp[vl_nil,flt]
 | cons p L ih=>
  rw[vl_cons,map_add,map_smul,ih]
  unfold flt; rw[List.filter_cons]
  by_cases h:tm p.1.2=0
  ·simp[h,vl_cons,P0,mult_bs]
  ·simp[h,P0,mult_bs]
noncomputable def ZZ:L1 I3 →L[ℂ] ℂ:=mk (fun p=>if p.2=(0,0,0) then 1 else 0) 1 fun p=>by split_ifs<;>simp
lemma ZZ_bs (p:I3):ZZ (bs p)=if p.2=(0,0,0) then 1 else 0:=mk_bs _ _ _ _
def zL (L:Li):ℚ×ℚ:=L.foldr (fun p c=>if p.1.2=(0,0,0) then(p.2.1+c.1,p.2.2+c.2) else c) (0,0)
lemma ZZ_vl (L:Li):ZZ (vl L)=cc (zL L):=by
 induction L with
 | nil=>simp[vl_nil,zL,cc]
 | cons p L ih=>
  rw[vl_cons,map_add,map_smul,ih,ZZ_bs]
  have:zL (p :: L)=if p.1.2=(0,0,0) then(p.2.1+(zL L).1,p.2.2+(zL L).2) else zL L:=rfl
  rw[this]; split_ifs<;>simp[cc_add]
def g1L (r:ℚ):Li:=([0,1,2]:List (Fin 3)).flatMap fun l=>([0,1,2]:List (Fin 3)).flatMap fun i=>aL.map fun q=>
 ((l,sh (0,0,0) i q.1),csc (r/3*(if i=l then -1 else 1/2)/nu r (sh (0,0,0) i q.1)) q.2)
def act (a b c:Fin 3) (p:I3):I3:=(if p.1=a then 0 else if p.1=b then 1 else 2,gt p.2 a,gt p.2 b,gt p.2 c)
def z3b (r c:ℚ) (y:Li):Bool:=(zL y).1*(3*r) == -2*c && (zL y).2 == 0
structure Cert (r c:ℚ) where
 (x1 x2 x3 y1 y2 y3:Li)
 hx1:vl x1=vl (apL (T0L r) x1 ++ g1L r)
 hx2:vl x2=vl (apL (T0L r) x2 ++ apL (T1L r) x1)
 hx3:vl x3=vl (apL (T0L r) x3 ++ flt (apL (T1L r) x2))
 hy1:vl y1=vl (apL (T0L r) y1 ++ apL (JDL r) x1)
 hy2:vl y2=vl (apL (T0L r) y2 ++ (apL (T1L r) y1 ++ apL (JDL r) x2))
 hy3:vl y3=vl (apL (T0L r) y3 ++ (flt (apL (T1L r) y2) ++ apL (JDL r) x3))
 z1:(zL y1 == (0,0))=true
 z2:(zL y2 == (0,0))=true
 z3:z3b r c y3=true
end FV
end
section
namespace FV
section
variable{r:ℚ} (hr:1≤ r)
lemma mv_tm (n:M3) {i j:Fin 3} (h:i≠j):tm (mv n i j)=tm n:=by
 obtain⟨a,b,c⟩:=n
 fin_cases i<;>fin_cases j<;>first | exact absurd rfl h | (simp[mv,st,gt,tm]; done) | (simp[mv,st,gt,tm]; ring)
lemma oth_ne {i j:Fin 3} (h:j∈oth i):i≠j:=by revert h; revert i j; decide
lemma tm_T0L (p:I3):∀q∈T0L r p,tm q.1.2=tm p.2:=by
 intro q hq
 unfold T0L at hq
 obtain⟨q',h',rfl⟩:=List.mem_map.1 hq
 unfold k0L' at h'
 split_ifs at h' with h0
 ·simp at h'; rw[h']
 ·unfold k0L at h'
  rcases List.mem_append.1 h' with h' | h'
  ·obtain⟨i,_,h2⟩:=List.mem_flatMap.1 h'
   obtain⟨j,h3,rfl⟩:=List.mem_map.1 h2
   exact mv_tm _ (oth_ne h3)
  ·obtain⟨m,h3,rfl⟩:=List.mem_map.1 h'
   exact mv_tm _ (oth_ne h3)
lemma P0_const (L:Li) (t:ℤ) (h:∀q∈L,tm q.1.2=t):P0 (vl L)=(if t=0 then(1:ℂ) else 0)•vl L:=by
 rw[P0_vl]
 split_ifs with ht
 ·rw[one_smul]; unfold flt; rw[List.filter_eq_self.2]; intro q hq; simp[h q hq,ht]
 ·rw[zero_smul]; unfold flt; rw[List.filter_eq_nil_iff.2,vl_nil]; intro q hq; simp[h q hq,ht]
lemma P0_bs (p:I3):P0 (bs p)=(if tm p.2=0 then(1:ℂ) else 0)•bs p:=mult_bs _ _ _ _
lemma T0_bs (p:I3):T0 r hr (bs p)=vl (T0L r p):=by
 have:=T0_vl hr [(p,(1,0))]
 simpa[vl_cons,vl_nil,cc,apL,cmul] using this
lemma P0_T0 (f:L1 I3):P0 (T0 r hr f)=T0 r hr (P0 f):=by
 have:P0.comp (T0 r hr)=(T0 r hr).comp P0:=ext_bs fun p=>by
  simp only[ContinuousLinearMap.comp_apply,P0_bs,map_smul,T0_bs]
  exact P0_const _ _ (tm_T0L p)
 exact congrArg (fun A:Op=>A f) this
lemma P0_JD (f:L1 I3):P0 (JD r hr f)=JD r hr (P0 f):=by
 have:P0.comp (JD r hr)=(JD r hr).comp P0:=ext_bs fun p=>by simp only[ContinuousLinearMap.comp_apply,P0_bs,map_smul,JD,mult_bs,smul_smul,mul_comm]
 exact congrArg (fun A:Op=>A f) this
lemma ZZ_P0 (f:L1 I3):ZZ (P0 f)=ZZ f:=by
 have:ZZ.comp P0=ZZ:=ext_bs fun p=>by
  simp only[ContinuousLinearMap.comp_apply,P0_bs,map_smul,ZZ_bs]
  by_cases h:p.2=(0,0,0)
  ·simp[h,tm]
  ·simp[h]
 exact congrArg (fun A:L1 I3 →L[ℂ] ℂ=>A f) this
lemma norm_P0:‖P0‖≤1:=opNorm_le _ (by norm_num) fun p=>by rw[P0_bs,norm_smul,norm_bs]; split_ifs<;>simp
lemma norm_JD:‖JD r hr‖≤1:=opNorm_le _ (by norm_num) fun p=>by rw[JD,mult_bs,norm_smul,norm_bs,mul_one]; exact JD_bound hr p
lemma norm_ZZ:‖ZZ‖≤1:=opNorm_le _ (by norm_num) fun p=>by rw[ZZ_bs]; split_ifs<;>simp
lemma op_le {X:Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {A:L1 I3 →L[ℂ] X} {C D:ℝ} (hA:‖A‖≤C) {f:L1 I3} (hf:‖f‖≤D):‖A f‖≤C*D:=
 (A.le_opNorm f).trans (mul_le_mul hA hf (norm_nonneg _) ((norm_nonneg _).trans hA))
lemma solve_le {T:Op} {U:Op} (h:U*(1-T)=1) (hU:‖U‖≤78) {f g:L1 I3} (e:f-T f=g) {D:ℝ} (hg:‖g‖≤D) :
  ‖f‖≤78*D:=by
 have:f=U g:=by
  have:=congrArg (fun A:Op=>A f) h
  simp only[ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,e] at this
  exact this.symm
 rw[this]; exact op_le hU hg
lemma TT_apply (ε:ℝ) (f:L1 I3):TT r hr ε f=T0 r hr f+(ε:ℂ)•T1 r hr f:=rfl
theorem const_asymp (hr2:r≤2) {c:ℚ} (C:Cert r c):∃B:ℝ,0<B∧∀ε:ℝ,0≤ε→ε≤1/300→∀x φ:L1 I3,
  x-TT r hr ε x=(ε:ℂ)•vl (g1L r)→φ-TT r hr ε φ=JD r hr x →
  ‖(-(3*r/2:ℚ):ℂ)*ZZ φ-(c:ℂ)*(ε:ℂ)^3‖≤B*ε^4:=by
 obtain⟨x1,x2,x3,y1,y2,y3,hx1,hx2,hx3,hy1,hy2,hy3,z1,z2,z3⟩:=C
 have ex1:=hx1
 have ex2:=hx2
 have ex3:=hx3
 have ey1:=hy1
 have ey2:=hy2
 have ey3:=hy3
 simp only[vl_append,←T0_vl hr,←T1_vl hr,←JD_vl hr,←P0_vl] at ex1 ex2 ex3 ey1 ey2 ey3
 have hZ1:ZZ (vl y1)=0:=by rw[ZZ_vl]; simp only[beq_iff_eq] at z1; rw[z1]; simp[cc]
 have hZ2:ZZ (vl y2)=0:=by rw[ZZ_vl]; simp only[beq_iff_eq] at z2; rw[z2]; simp[cc]
 have hr0:(0:ℚ)<r:=by linarith
 have hZ3:(-(3*r/2:ℚ):ℂ)*ZZ (vl y3)=c:=by
  rw[ZZ_vl]
  unfold z3b at z3; simp only[Bool.and_eq_true,beq_iff_eq] at z3
  unfold cc; rw[z3.2]
  have:(-(3*r/2))*(zL y3).1=c:=by linarith[z3.1]
  rw[←this]; push_cast; ring
 generalize vl x1=x1 at *
 generalize vl x2=x2 at *
 generalize vl x3=x3 at *
 generalize vl y1=y1 at *
 generalize vl y2=y2 at *
 generalize vl y3=y3 at *
 set N:=‖x2‖+‖y2‖+1 with hN
 have hN2:‖x2‖≤N:=by have:=norm_nonneg y2; linarith
 have hN3:‖y2‖≤N:=by have:=norm_nonneg x2; linarith
 have hNp:0<N:=by positivity
 refine⟨10^12*N,by positivity,fun ε h0 h1 x φ ex eφ=>?_⟩
 obtain⟨U,-,hU,hUn⟩:=exists_inv hr hr2 h0 h1
 obtain⟨V,-,hV,hVn⟩:=exists_inv hr hr2 (ε:=0) le_rfl (by norm_num)
 have hT00:TT r hr 0=T0 r hr:=by simp[TT]
 rw[hT00] at hV
 have hT1:=T1_le hr
 have hP:=norm_P0
 have hJ:=norm_JD hr
 have hε:‖(ε:ℂ)‖=ε:=by rw[Complex.norm_real,Real.norm_of_nonneg h0]
 have a1:(x-(ε:ℂ)•x1-(ε:ℂ)^2•x2)-TT r hr ε (x-(ε:ℂ)•x1-(ε:ℂ)^2•x2)=(ε:ℂ)^3•T1 r hr x2:=by
  have e1:T0 r hr x1=x1-vl (g1L r):=eq_sub_of_add_eq ex1.symm
  have e2:T0 r hr x2=x2-T1 r hr x1:=eq_sub_of_add_eq ex2.symm
  have e0:TT r hr ε x=x-(ε:ℂ)•vl (g1L r):=by rw[←ex]; abel
  rw[map_sub,map_sub,map_smul,map_smul,e0,TT_apply,TT_apply,e1,e2]
  module
 obtain⟨R,hR⟩:∃R,R=x-(ε:ℂ)•x1-(ε:ℂ)^2•x2:=⟨_,rfl⟩
 rw[←hR] at a1
 have b1:‖R‖≤78*(ε^3*(4*N)):=solve_le hU hUn a1 (by
  rw[norm_smul,norm_pow,hε]; exact mul_le_mul_of_nonneg_left (op_le hT1 hN2) (by positivity))
 have a2:(P0 R-(ε:ℂ)^3•x3)-T0 r hr (P0 R-(ε:ℂ)^3•x3)=(ε:ℂ)•P0 (T1 r hr R):=by
  have e3:T0 r hr x3=x3-P0 (T1 r hr x2):=eq_sub_of_add_eq ex3.symm
  have e4:P0 R-T0 r hr (P0 R)=(ε:ℂ)^3•P0 (T1 r hr x2)+(ε:ℂ)•P0 (T1 r hr R):=by
   rw[←P0_T0,←map_sub]
   have:R-T0 r hr R=(ε:ℂ)^3•T1 r hr x2+(ε:ℂ)•T1 r hr R:=by rw[←a1,TT_apply]; abel
   rw[this,map_add,map_smul,map_smul]
  have e5:T0 r hr (P0 R)=P0 R-((ε:ℂ)^3•P0 (T1 r hr x2)+(ε:ℂ)•P0 (T1 r hr R)):=by rw[←e4]; abel
  rw[map_sub,map_smul,e5,e3]; module
 have b2:‖P0 R-(ε:ℂ)^3•x3‖≤78*(ε*(1*(4*(78*(ε^3*(4*N)))))):=solve_le hV hVn a2 (by
  rw[norm_smul,hε]; exact mul_le_mul_of_nonneg_left (op_le hP (op_le hT1 b1)) h0)
 have a3:(φ-(ε:ℂ)•y1-(ε:ℂ)^2•y2)-TT r hr ε (φ-(ε:ℂ)•y1-(ε:ℂ)^2•y2)=JD r hr R+(ε:ℂ)^3•T1 r hr y2:=by
  have e1:T0 r hr y1=y1-JD r hr x1:=eq_sub_of_add_eq ey1.symm
  have e2:T0 r hr y2=y2-(T1 r hr y1+JD r hr x2):=eq_sub_of_add_eq ey2.symm
  have e0:TT r hr ε φ=φ-JD r hr x:=by rw[←eφ]; abel
  rw[map_sub (TT r hr ε),map_sub (TT r hr ε),map_smul,map_smul,e0,TT_apply,TT_apply,e1,e2,hR,map_sub,map_sub,map_smul,map_smul]
  module
 obtain⟨Q,hQ⟩:∃Q,Q=φ-(ε:ℂ)•y1-(ε:ℂ)^2•y2:=⟨_,rfl⟩
 rw[←hQ] at a3
 have b3:‖Q‖≤78*(1*(78*(ε^3*(4*N)))+ε^3*(4*N)):=solve_le hU hUn a3 (by
  refine(norm_add_le _ _).trans (add_le_add (op_le hJ b1) ?_)
  rw[norm_smul,norm_pow,hε]; exact mul_le_mul_of_nonneg_left (op_le hT1 hN3) (by positivity))
 have a4:(P0 Q-(ε:ℂ)^3•y3)-T0 r hr (P0 Q-(ε:ℂ)^3•y3) =
   JD r hr (P0 R-(ε:ℂ)^3•x3)+(ε:ℂ)•P0 (T1 r hr Q):=by
  have e3:T0 r hr y3=y3-(P0 (T1 r hr y2)+JD r hr x3):=eq_sub_of_add_eq ey3.symm
  have e4:P0 Q-T0 r hr (P0 Q)=JD r hr (P0 R)+(ε:ℂ)^3•P0 (T1 r hr y2)+(ε:ℂ)•P0 (T1 r hr Q):=by
   rw[←P0_T0,←map_sub]
   have:Q-T0 r hr Q=JD r hr R+(ε:ℂ)^3•T1 r hr y2+(ε:ℂ)•T1 r hr Q:=by rw[←a3,TT_apply]; abel
   rw[this,map_add,map_add,map_smul,map_smul,P0_JD]
  have e5:T0 r hr (P0 Q)=P0 Q-(JD r hr (P0 R)+(ε:ℂ)^3•P0 (T1 r hr y2)+(ε:ℂ)•P0 (T1 r hr Q)):=by rw[←e4]; abel
  rw[map_sub,map_smul,e5,e3,map_sub,map_smul]; module
 have b4:‖P0 Q-(ε:ℂ)^3•y3‖≤78*(1*(78*(ε*(1*(4*(78*(ε^3*(4*N))))))) +
   ε*(1*(4*(78*(1*(78*(ε^3*(4*N)))+ε^3*(4*N)))))):=solve_le hV hVn a4 (by
  refine(norm_add_le _ _).trans (add_le_add (op_le hJ b2) ?_)
  rw[norm_smul,hε]; exact mul_le_mul_of_nonneg_left (op_le hP (op_le hT1 b3)) h0)
 have hz:(-(3*r/2:ℚ):ℂ)*ZZ φ-(c:ℂ)*(ε:ℂ)^3=(-(3*r/2:ℚ):ℂ)*ZZ (P0 Q-(ε:ℂ)^3•y3):=by
  rw[map_sub,ZZ_P0,hQ,map_sub,map_sub,map_smul,map_smul,map_smul,hZ1,hZ2,←hZ3]
  simp only[smul_eq_mul]; ring
 rw[hz,norm_mul]
 have h3:‖(-(3*r/2:ℚ):ℂ)‖≤3:=by
  rw[norm_neg,norm_ratC,abs_of_pos (by exact_mod_cast (by linarith:(0:ℚ)<3*r/2))]
  exact_mod_cast (by linarith:3*r/2≤3)
 refine(mul_le_mul h3 (op_le norm_ZZ b4) (norm_nonneg _) (by norm_num)).trans ?_
 have:0≤ε^4*N:=by positivity
 nlinarith
end
end FV
end
section
namespace FV
open Complex
noncomputable def ph (n:M3) (s:Fin 3→ℝ):ℝ:=n.1*s 0+n.2.1*s 1+n.2.2*s 2
noncomputable def En (n:M3) (s:Fin 3→ℝ):ℂ:=exp (ph n s*I)
lemma norm_En (n:M3) (s):‖En n s‖=1:=Complex.norm_exp_ofReal_mul_I _
lemma ph_eq (n:M3) (s):ph n s =∑i,(gt n i:ℝ)*s i:=by simp[ph,Fin.sum_univ_three,gt]
noncomputable def pj (i:Fin 3):(Fin 3→ℝ) →L[ℝ] ℝ:=ContinuousLinearMap.proj i
lemma norm_pj (i:Fin 3):‖pj i‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x=>by rw[one_mul]; exact norm_le_pi_norm x i
noncomputable def FF (a:M3→ℂ) (s:Fin 3→ℝ):ℝ:=∑' n,(a n*En n s).re
lemma hasFDerivAt_term (z:ℂ) (n:M3) (s:Fin 3→ℝ) :
  HasFDerivAt (fun s=>(z*En n s).re) (∑i,((I*(gt n i:ℂ)*z)*En n s).re•pj i) s:=by
 have h1:HasFDerivAt (fun s=>ph n s) (∑i,(gt n i:ℝ)•pj i) s:=by
  have:(fun s=>ph n s)=fun s=>(∑i,(gt n i:ℝ)•pj i) s:=by funext s; rw[ph_eq]; simp[pj]
  rw[this]; exact ContinuousLinearMap.hasFDerivAt _
 have h2:HasDerivAt (fun t:ℝ=>(z*exp (t*I)).re) ((z*(exp (ph n s*I)*I)).re) (ph n s):=by
  have h3:HasDerivAt (fun t:ℝ=>z*exp (t*I)) (z*(exp (ph n s*I)*(1*I))) (ph n s):=
   (((Complex.ofRealCLM.hasDerivAt (x:=ph n s)).mul_const I).cexp).const_mul z
  rw[one_mul] at h3
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ h3
 have h4:=h2.comp_hasFDerivAt s h1
 refine h4.congr_fderiv ?_
 symm
 rw[Finset.smul_sum]
 refine Finset.sum_congr rfl fun i _=>?_
 rw[smul_smul]; congr 1
 have:I*(gt n i:ℂ)*z*En n s=((gt n i:ℝ):ℂ)*(z*(exp (ph n s*I)*I)):=by unfold En; push_cast; ring
 rw[this,Complex.re_ofReal_mul,mul_comm]
lemma summable_FF {a:M3→ℂ} (ha:Summable fun n=>‖a n‖) (s):Summable fun n=>(a n*En n s).re:=
 .of_norm_bounded ha fun n=>by rw[Real.norm_eq_abs]; refine(Complex.abs_re_le_norm _).trans ?_; rw[norm_mul,norm_En,mul_one]
lemma FF_le {a:M3→ℂ} {C:ℝ} (ha:HasSum (fun n=>‖a n‖) C) (s):|FF a s|≤C:=by
 rw[←Real.norm_eq_abs]
 refine tsum_of_norm_bounded ha fun n=>?_
 rw[Real.norm_eq_abs]; refine(Complex.abs_re_le_norm _).trans ?_; rw[norm_mul,norm_En,mul_one]
lemma continuous_FF {a:M3→ℂ} (ha:Summable fun n=>‖a n‖):Continuous (FF a):=by
 refine continuous_tsum (fun n=>?_) ha fun n s=>?_
 ·unfold En ph; fun_prop
 ·rw[Real.norm_eq_abs]; refine(Complex.abs_re_le_norm _).trans ?_; rw[norm_mul,norm_En,mul_one]
lemma hasFDerivAt_FF {a:M3→ℂ} (ha:Summable fun n=>‖a n‖) (h1:∀i,Summable fun n=>‖I*(gt n i:ℂ)*a n‖) (s) :
  HasFDerivAt (FF a) (∑i,FF (fun n=>I*(gt n i:ℂ)*a n) s•pj i) s:=by
 have hu:Summable fun n=>∑i,‖I*(gt n i:ℂ)*a n‖:=summable_sum fun i _=>h1 i
 have key:=hasFDerivAt_tsum hu (fun n s=>hasFDerivAt_term (a n) n s) (fun n s=>by
  refine(norm_sum_le _ _).trans (Finset.sum_le_sum fun i _=>?_)
  rw[norm_smul,Real.norm_eq_abs]
  refine(mul_le_mul (Complex.abs_re_le_norm _) (norm_pj i) (norm_nonneg _) (norm_nonneg _)).trans ?_
  rw[norm_mul,norm_En]; simp) (summable_FF ha s) s
 refine key.congr_fderiv ?_
 have h:HasSum (fun n=>∑i,(I*(gt n i:ℂ)*a n*En n s).re•pj i) (∑i,FF (fun n=>I*(gt n i:ℂ)*a n) s•pj i):=
  hasSum_sum fun i _=>((summable_FF (h1 i) s).hasSum).smul_const (pj i)
 exact h.tsum_eq
structure Dr (f:(Fin 3→ℝ)→ℝ) (f1:Fin 3→(Fin 3→ℝ)→ℝ) (f2:Fin 3→ Fin 3→(Fin 3→ℝ)→ℝ):Prop where
 d1:∀s,HasFDerivAt f (∑i,f1 i s•pj i) s
 d2:∀i s,HasFDerivAt (f1 i) (∑j,f2 i j s•pj j) s
 ct:∀i j,Continuous (f2 i j)
lemma Dr_FF {a:M3→ℂ} (ha:Summable fun n=>‖a n‖) (h1:∀i,Summable fun n=>‖I*(gt n i:ℂ)*a n‖)
  (h2:∀i j,Summable fun n=>‖I*(gt n j:ℂ)*(I*(gt n i:ℂ)*a n)‖) :
  Dr (FF a) (fun i=>FF fun n=>I*(gt n i:ℂ)*a n) (fun i j=>FF fun n=>I*(gt n j:ℂ)*(I*(gt n i:ℂ)*a n)):=
 ⟨hasFDerivAt_FF ha h1,fun i=>hasFDerivAt_FF (h1 i) (h2 i),fun i j=>continuous_FF (h2 i j)⟩
noncomputable def ev (l:Fin 3) (s:Fin 3→ℝ):L1 I3 →L[ℂ] ℂ:=
 mk (fun p=>if p.1=l then En p.2 s else 0) 1 fun p=>by split_ifs<;>simp[norm_En]
lemma ev_bs (l s) (p:I3):ev l s (bs p)=if p.1=l then En p.2 s else 0:=mk_bs _ _ _ _
lemma sec_hasSum (x:L1 I3) (l:Fin 3):Summable fun n=>‖x (l,n)‖:=
 (hasSum_norm x).summable.comp_injective (i:=fun n=>(l,n)) fun a b h=>(Prod.ext_iff.1 h).2
lemma sec_le (x:L1 I3) (l:Fin 3):∑' n,‖x (l,n)‖≤‖x‖:=by
 rw[←(hasSum_norm x).tsum_eq]
 exact tsum_comp_le_tsum_of_inj (hasSum_norm x).summable (fun _=>norm_nonneg _) fun a b h=>(Prod.ext_iff.1 h).2
lemma re_ev (x:L1 I3) (l s):(ev l s x).re=FF (fun n=>x (l,n)) s:=by
 have h1:ev l s x=∑' n,x (l,n)*En n s:=by
  unfold ev; rw[mk_apply]
  have hinj:Function.Injective (fun n:M3=>((l,n):I3)):=fun a b h=>(Prod.ext_iff.1 h).2
  rw[←hinj.tsum_eq]
  ·simp
  ·intro p hp
   rw[Function.mem_support] at hp
   by_cases h:p.1=l
   ·exact⟨p.2,by rw[←h]⟩
   ·simp[h] at hp
 rw[h1,FF]
 exact Complex.reCLM.map_tsum (.of_norm_bounded (sec_hasSum x l) fun n=>by rw[norm_mul,norm_En,mul_one])
end FV
end
section
namespace FV
open scoped RealInnerProductSpace
abbrev Pt:=EuclideanSpace ℝ (Fin 3)
abbrev Cf:=Fin 3→ Pt
noncomputable def ip (g v:Cf):ℝ:=∑i,⟪g i,v i⟫
noncomputable def eb (p:Fin 3×Fin 3):Cf:=Pi.single p.1 (EuclideanSpace.single p.2 1)
lemma ip_eb (g:Cf) (p:Fin 3×Fin 3):ip g (eb p)=g p.1 p.2:=by
 unfold ip eb
 rw[Finset.sum_eq_single p.1]
 ·simp[EuclideanSpace.inner_single_right]
 ·intro j _ hj; simp[Pi.single_eq_of_ne hj]
 ·simp
lemma ip_sum (g v:Cf):ip g v =∑p:Fin 3×Fin 3,g p.1 p.2*v p.1 p.2:=by
 rw[Fintype.sum_prod_type]
 refine Finset.sum_congr rfl fun i _=>?_
 rw[PiLp.inner_apply]; exact Finset.sum_congr rfl fun c _=>by simp[mul_comm]
lemma ip_comm (g v:Cf):ip g v=ip v g:=by rw[ip_sum,ip_sum]; exact Finset.sum_congr rfl fun _ _=>mul_comm _ _
lemma ip_add_left (g g' v:Cf):ip (g+g') v=ip g v+ip g' v:=by simp[ip,inner_add_left,Finset.sum_add_distrib]
lemma ip_smul_left (c:ℝ) (g v:Cf):ip (c•g) v=c*ip g v:=by simp[ip,inner_smul_left,Finset.mul_sum]
lemma ip_add_right (g g' v:Cf):ip v (g+g')=ip v g+ip v g':=by rw[ip_comm,ip_add_left,ip_comm g,ip_comm g']
lemma ip_smul_right (c:ℝ) (g v:Cf):ip v (c•g)=c*ip v g:=by rw[ip_comm,ip_smul_left,ip_comm]
lemma ip_zero_left (v:Cf):ip 0 v=0:=by simp[ip]
lemma ip_self_nonneg (g:Cf):0≤ ip g g:=Finset.sum_nonneg fun _ _=>real_inner_self_nonneg
lemma ip_sum_left {ι:Type*} (s:Finset ι) (g:ι→ Cf) (v:Cf):ip (∑i∈s,g i) v =∑i∈s,ip (g i) v:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp[ip_zero_left]
 | insert a s ha ih=>rw[Finset.sum_insert ha,ip_add_left,ih,Finset.sum_insert ha]
lemma ip_sum_right {ι:Type*} (s:Finset ι) (g:ι→ Cf) (v:Cf):ip v (∑i∈s,g i) =∑i∈s,ip v (g i):=by rw[ip_comm,ip_sum_left]; exact Finset.sum_congr rfl fun i _=>ip_comm _ _
lemma ip_cs (g v:Cf):(ip g v)^2≤ ip g g*ip v v:=by
 rw[ip_sum,ip_sum,ip_sum]
 have:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p:Fin 3×Fin 3=>g p.1 p.2) (fun p=>v p.1 p.2)
 simpa[pow_two] using this
structure HasGL (f:Cf→ℝ) (X:Cf) (g:Cf) (l:ℝ):Prop where
 cd:ContDiffAt ℝ 2 f X
 gr:∀v,fderiv ℝ f X v=ip g v
 lp:1/2 *∑p,fderiv ℝ (fun Y=>fderiv ℝ f Y (eb p)) X (eb p)=l
lemma HasGL.congr {f f':Cf→ℝ} {X g l} (h:HasGL f X g l) (e:f =ᶠ[nhds X] f'):HasGL f' X g l:=by
 refine⟨h.cd.congr_of_eventuallyEq e.symm,fun v=>by rw[←e.fderiv_eq]; exact h.gr v,?_⟩
 rw[←h.lp]; congr 1
 refine Finset.sum_congr rfl fun p _=>?_
 have:(fun Y=>fderiv ℝ f Y (eb p)) =ᶠ[nhds X] fun Y=>fderiv ℝ f' Y (eb p):=e.fderiv.mono fun Y hY=>by simp only; rw[hY]
 rw[this.fderiv_eq]
structure DrAt {ι:Type*} [Fintype ι] [DecidableEq ι] (F:(ι→ℝ)→ℝ) (y:ι→ℝ) (F1:ι→ℝ) (F2:ι→ι→ℝ):Prop where
 cd:ContDiffAt ℝ 2 F y
 d1:∀i,fderiv ℝ F y (Pi.single i 1)=F1 i
 d2:∀i j,fderiv ℝ (fun z=>fderiv ℝ F z (Pi.single i 1)) y (Pi.single j 1)=F2 i j
lemma cd1 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:E→ℝ} {x:E} (h:ContDiffAt ℝ 2 f x) (v:E) :
  DifferentiableAt ℝ (fun y=>fderiv ℝ f y v) x:=
 ((h.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).clm_apply (differentiableAt_const v)
lemma cd_ev {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:E→ℝ} {x:E} (h:ContDiffAt ℝ 2 f x) :
  ∀ᶠ y in nhds x,DifferentiableAt ℝ f y:=
 (h.eventually (by norm_num)).mono fun _ hy=>hy.differentiableAt (by norm_num)
lemma clm_pi {ι:Type*} [Fintype ι] [DecidableEq ι] (A:(ι→ℝ) →L[ℝ] ℝ) (v:ι→ℝ):A v =∑i,v i*A (Pi.single i 1):=by
 conv_lhs=>rw[←Finset.univ_sum_single v]
 rw[map_sum]
 refine Finset.sum_congr rfl fun i _=>?_
 have:(Pi.single i (v i):ι→ℝ)=v i•Pi.single i 1:=by rw[←Pi.single_smul]; simp
 rw[this,map_smul,smul_eq_mul]
theorem HasGL.chain {ι:Type*} [Fintype ι] [DecidableEq ι] {F:(ι→ℝ)→ℝ} {u:ι→ Cf→ℝ} {X:Cf} {g:ι→ Cf} {l:ι→ℝ}
  {F1:ι→ℝ} {F2:ι→ι→ℝ} (hu:∀i,HasGL (u i) X (g i) (l i)) (hF:DrAt F (fun i=>u i X) F1 F2) :
  HasGL (fun Y=>F fun i=>u i Y) X (∑i,F1 i•g i) (∑i,F1 i*l i+1/2 *∑i,∑j,F2 i j*ip (g i) (g j)):=by
 have cu:ContDiffAt ℝ 2 (fun Y i=>u i Y) X:=contDiffAt_pi.2 fun i=>(hu i).cd
 have key:∀Y,(∀i,DifferentiableAt ℝ (u i) Y)→ DifferentiableAt ℝ F (fun i=>u i Y)→∀v,
   fderiv ℝ (fun Y=>F fun i=>u i Y) Y v =∑i,fderiv ℝ (u i) Y v*fderiv ℝ F (fun i=>u i Y) (Pi.single i 1):=by
  intro Y h1 h2 v
  have h3:HasFDerivAt (fun Y i=>u i Y) (ContinuousLinearMap.pi fun i=>fderiv ℝ (u i) Y) Y:=
   hasFDerivAt_pi.2 fun i=>(h1 i).hasFDerivAt
  have h4:HasFDerivAt (fun Y=>F fun i=>u i Y) _ Y:=HasFDerivAt.comp Y (f:=fun Y i=>u i Y) h2.hasFDerivAt h3
  rw[h4.fderiv,ContinuousLinearMap.comp_apply,clm_pi]; rfl
 have du:∀i,DifferentiableAt ℝ (u i) X:=fun i=>(hu i).cd.differentiableAt (by norm_num)
 have dF:DifferentiableAt ℝ F (fun i=>u i X):=hF.cd.differentiableAt (by norm_num)
 refine⟨ContDiffAt.comp X (f:=fun Y i=>u i Y) hF.cd cu,fun v=>?_,?_⟩
 ·rw[key X du dF,ip_sum_left]
  refine Finset.sum_congr rfl fun i _=>?_
  rw[hF.d1,(hu i).gr,ip_smul_left,mul_comm]
 ·have ev:∀ᶠ Y in nhds X,(∀i,DifferentiableAt ℝ (u i) Y)∧DifferentiableAt ℝ F (fun i=>u i Y):=
   (Filter.eventually_all.2 fun i=>cd_ev (hu i).cd).and (cu.continuousAt.eventually (cd_ev hF.cd))
  have key2:∀p,fderiv ℝ (fun Y=>fderiv ℝ (fun Y=>F fun i=>u i Y) Y (eb p)) X (eb p) =
    ∑i,(F1 i*fderiv ℝ (fun Y=>fderiv ℝ (u i) Y (eb p)) X (eb p) +∑j,F2 i j*(g i p.1 p.2*g j p.1 p.2)):=by
   intro p
   have e1:(fun Y=>fderiv ℝ (fun Y=>F fun i=>u i Y) Y (eb p)) =ᶠ[nhds X]
    fun Y=>∑i,fderiv ℝ (u i) Y (eb p)*fderiv ℝ F (fun i=>u i Y) (Pi.single i 1):=ev.mono fun Y hY=>key Y hY.1 hY.2 _
   rw[e1.fderiv_eq]
   have h3:HasFDerivAt (fun Y i=>u i Y) (ContinuousLinearMap.pi fun i=>fderiv ℝ (u i) X) X:=
    hasFDerivAt_pi.2 fun i=>(du i).hasFDerivAt
   have h5:∀i,HasFDerivAt (fun Y=>fderiv ℝ F (fun i=>u i Y) (Pi.single i 1)) _ X:=fun i=>
    HasFDerivAt.comp X (g:=fun z=>fderiv ℝ F z (Pi.single i 1)) (f:=fun Y i=>u i Y) (cd1 hF.cd (Pi.single i 1)).hasFDerivAt h3
   have h6:=HasFDerivAt.fun_sum (u:=Finset.univ) fun i _=>((cd1 (hu i).cd (eb p)).hasFDerivAt).fun_mul (h5 i)
   rw[h6.fderiv,ContinuousLinearMap.sum_apply]
   refine Finset.sum_congr rfl fun i _=>?_
   simp only[ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul]
   rw[clm_pi (fderiv ℝ (fun z=>fderiv ℝ F z (Pi.single i 1)) fun i=>u i X)]
   simp only[ContinuousLinearMap.pi_apply,hF.d1,hF.d2,(hu _).gr,ip_eb]
   rw[Finset.mul_sum,add_comm]; congr 1
   exact Finset.sum_congr rfl fun j _=>by ring
  simp only[key2]
  rw[Finset.sum_comm]
  simp only[Finset.sum_add_distrib,←Finset.mul_sum]
  rw[mul_add]; congr 1
  ·rw[Finset.mul_sum]; refine Finset.sum_congr rfl fun i _=>?_
   rw[←(hu i).lp]; ring
  ·congr 1; refine Finset.sum_congr rfl fun i _=>?_
   rw[Finset.sum_comm]; refine Finset.sum_congr rfl fun j _=>?_
   rw[←Finset.mul_sum,ip_sum]
lemma HasGL.un {f:Cf→ℝ} {X g l} (h:HasGL f X g l) {φ φ1:ℝ→ℝ} {φ2:ℝ} (hc:ContDiffAt ℝ 2 φ (f X))
  (h1:∀ᶠ t in nhds (f X),HasDerivAt φ (φ1 t) t) (h2:HasDerivAt φ1 φ2 (f X)) :
  HasGL (fun Y=>φ (f Y)) X (φ1 (f X)•g) (φ1 (f X)*l+1/2*φ2*ip g g):=by
 have e:(fun y:Fin 1→ℝ=>fderiv ℝ (fun y:Fin 1→ℝ=>φ (y 0)) y ((Pi.single (0:Fin 1) (1:ℝ):Fin 1→ℝ))) =ᶠ[nhds (fun _=>f X)] fun y:Fin 1→ℝ=>φ1 (y 0):=by
  have hc:Filter.Tendsto (fun y:Fin 1→ℝ=>y 0) (nhds (fun _:Fin 1=>f X)) (nhds (f X)):=(continuous_apply (0:Fin 1)).tendsto (fun _=>f X)
  filter_upwards[hc.eventually h1] with y hy
  have h3:=hy.comp_hasFDerivAt y ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 1=>ℝ) (0:Fin 1)).hasFDerivAt)
  have h4:fderiv ℝ (fun y:Fin 1→ℝ=>φ (y 0)) y=φ1 (y 0)•ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 1=>ℝ) (0:Fin 1):=h3.fderiv
  rw[h4]; simp
 have hF:DrAt (fun y:Fin 1→ℝ=>φ (y 0)) (fun _=>f X) (fun _=>φ1 (f X)) (fun _ _=>φ2):=by
  refine⟨?_,fun i=>?_,fun i j=>?_⟩
  ·exact ContDiffAt.comp (fun _:Fin 1=>f X) (g:=φ) hc (contDiff_apply ℝ ℝ (0:Fin 1)).contDiffAt
  ·rw[Subsingleton.elim i 0]; exact e.eq_of_nhds
  ·rw[Subsingleton.elim i 0,Subsingleton.elim j 0,e.fderiv_eq]
   have h3:=h2.comp_hasFDerivAt (fun _:Fin 1=>f X) ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 1=>ℝ) (0:Fin 1)).hasFDerivAt)
   have h4:fderiv ℝ (fun y:Fin 1→ℝ=>φ1 (y 0)) (fun _=>f X)=φ2•ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 1=>ℝ) (0:Fin 1):=h3.fderiv
   rw[h4]; simp
 have:=HasGL.chain (ι:=Fin 1) (u:=fun _=>f) (fun _=>h) hF
 simpa[mul_assoc] using this
lemma HasGL.mul {f f':Cf→ℝ} {X g l g' l'} (h:HasGL f X g l) (h':HasGL f' X g' l') :
  HasGL (fun Y=>f Y*f' Y) X (f X•g'+f' X•g) (f X*l'+f' X*l+ip g g'):=by
 have fd:∀ᶠ Y in nhds X,DifferentiableAt ℝ f Y∧DifferentiableAt ℝ f' Y:=(cd_ev h.cd).and (cd_ev h'.cd)
 have e:∀v,(fun Y=>fderiv ℝ (fun Y=>f Y*f' Y) Y v) =ᶠ[nhds X] fun Y=>f Y*fderiv ℝ f' Y v+f' Y*fderiv ℝ f Y v:=fun v=>
  fd.mono fun Y hY=>by simp only; rw[fderiv_fun_mul hY.1 hY.2]; simp
 refine⟨h.cd.mul h'.cd,fun v=>?_,?_⟩
 ·rw[show fderiv ℝ _ X v=_ from(e v).eq_of_nhds,h.gr,h'.gr,ip_add_left,ip_smul_left,ip_smul_left]
 ·have d:=fd.self_of_nhds
  have key:∀p,fderiv ℝ (fun Y=>fderiv ℝ (fun Y=>f Y*f' Y) Y (eb p)) X (eb p) =
    f X*fderiv ℝ (fun Y=>fderiv ℝ f' Y (eb p)) X (eb p)+f' X*fderiv ℝ (fun Y=>fderiv ℝ f Y (eb p)) X (eb p)+2*(g p.1 p.2*g' p.1 p.2):=fun p=>by
   rw[(e _).fderiv_eq]
   have h1:=(d.1.hasFDerivAt.fun_mul (cd1 h'.cd (eb p)).hasFDerivAt).fun_add (d.2.hasFDerivAt.fun_mul (cd1 h.cd (eb p)).hasFDerivAt)
   rw[h1.fderiv]
   simp only[ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,h.gr,h'.gr,ip_eb]; ring
  simp only[key]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,ip_sum,←h.lp,←h'.lp]; ring
lemma HasGL.add {f f':Cf→ℝ} {X g l g' l'} (h:HasGL f X g l) (h':HasGL f' X g' l') :
  HasGL (fun Y=>f Y+f' Y) X (g+g') (l+l'):=by
 have fd:∀ᶠ Y in nhds X,DifferentiableAt ℝ f Y∧DifferentiableAt ℝ f' Y:=(cd_ev h.cd).and (cd_ev h'.cd)
 have e:∀v,(fun Y=>fderiv ℝ (fun Y=>f Y+f' Y) Y v) =ᶠ[nhds X] fun Y=>fderiv ℝ f Y v+fderiv ℝ f' Y v:=fun v=>
  fd.mono fun Y hY=>by simp only; rw[fderiv_fun_add hY.1 hY.2]; simp
 refine⟨h.cd.add h'.cd,fun v=>?_,?_⟩
 ·rw[show fderiv ℝ _ X v=_ from(e v).eq_of_nhds,h.gr,h'.gr,ip_add_left]
 ·rw[←h.lp,←h'.lp,←mul_add,←Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun p _=>?_
  rw[(e _).fderiv_eq,fderiv_fun_add (cd1 h.cd _) (cd1 h'.cd _)]; simp
lemma HasGL.const (c:ℝ) (X:Cf):HasGL (fun _=>c) X 0 0:=by refine⟨contDiffAt_const,fun v=>by simp[ip_zero_left],by simp⟩
lemma HasGL.cmul {f:Cf→ℝ} {X g l} (h:HasGL f X g l) (c:ℝ):HasGL (fun Y=>c*f Y) X (c•g) (c*l):=by
 have:=(HasGL.const c X).mul h
 simpa[ip_zero_left] using this
lemma HasGL.sub {f f':Cf→ℝ} {X g l g' l'} (h:HasGL f X g l) (h':HasGL f' X g' l') :
  HasGL (fun Y=>f Y-f' Y) X (g-g') (l-l'):=by
 have:=h.add (h'.cmul (-1))
 simpa[sub_eq_add_neg] using this
lemma HasGL.sum {ι:Type*} (s:Finset ι) {f:ι→ Cf→ℝ} {X} {g:ι→ Cf} {l:ι→ℝ} (h:∀i∈s,HasGL (f i) X (g i) (l i)) :
  HasGL (fun Y=>∑i∈s,f i Y) X (∑i∈s,g i) (∑i∈s,l i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using HasGL.const 0 X
 | insert a s ha ih=>
  simp only[Finset.sum_insert ha]
  exact(h a (Finset.mem_insert_self _ _)).add (ih fun i hi=>h i (Finset.mem_insert_of_mem hi))
lemma Dr.at {f f1 f2} (h:Dr f f1 f2) (y:Fin 3→ℝ):DrAt f y (fun i=>f1 i y) (fun i j=>f2 i j y):=by
 have pj1:∀(c:Fin 3→ℝ) i,(∑k,c k•pj k) (Pi.single i 1)=c i:=fun c i=>by simp[pj,Pi.single_apply]
 have e:∀z i,fderiv ℝ f z (Pi.single i 1)=f1 i z:=fun z i=>by rw[(h.d1 z).fderiv,pj1]
 have c1:∀i,ContDiff ℝ 1 (f1 i):=fun i=>by
  rw[contDiff_one_iff_fderiv]
  refine⟨fun z=>(h.d2 i z).differentiableAt,?_⟩
  have:fderiv ℝ (f1 i)=fun z=>∑j,f2 i j z•pj j:=by funext z; exact(h.d2 i z).fderiv
  rw[this]; exact continuous_finset_sum _ fun j _=>(h.ct i j).smul continuous_const
 refine⟨?_,fun i=>e y i,fun i j=>?_⟩
 ·have:ContDiff ℝ 2 f:=by
   rw[show(2:WithTop ℕ∞)=1+1 from rfl,contDiff_succ_iff_fderiv]
   refine⟨fun z=>(h.d1 z).differentiableAt,by simp,?_⟩
   have:fderiv ℝ f=fun z=>∑i,f1 i z•pj i:=by funext z; exact(h.d1 z).fderiv
   rw[this]; exact ContDiff.sum fun i _=>(c1 i).smul contDiff_const
  exact this.contDiffAt
 ·simp only[e]; rw[(h.d2 i y).fderiv,pj1]
end FV
end
section
namespace FV
open Complex
def cp (s:Fin 3→ℝ) (i j:Fin 3):Fin 3→ℝ:=Function.update s i (s j)
noncomputable def aR (t:ℝ):ℝ:=Real.cos t-Real.sin (2*t)
lemma En_mv (n:M3) (s) {i j:Fin 3} (h:i≠j):En (mv n i j) s=En n (cp s i j):=by
 unfold En; congr 3
 obtain⟨a,b,c⟩:=n
 fin_cases i<;>fin_cases j<;>first | exact absurd rfl h | (simp[ph,mv,st,gt,cp,Function.update]; ring)
noncomputable def em (k:ℤ) (t:ℝ):ℂ:=exp ((k:ℂ)*t*I)
lemma En_sh (n:M3) (s) (i:Fin 3) (k:ℤ):En (sh n i k) s=En n s*em k (s i):=by
 unfold En em; rw[←Complex.exp_add]; congr 1
 obtain⟨a,b,c⟩:=n
 fin_cases i<;>(simp[ph,sh,st,gt]; ring)
lemma aR_eq (t:ℝ):(aR t:ℂ)=1/2*em 1 t+1/2*em (-1) t+I/2*em 2 t-I/2*em (-2) t:=by
 unfold aR em
 push_cast
 rw[Complex.cos,Complex.sin]
 have h1:((-1:ℤ):ℂ)*t*I = -t*I:=by push_cast; ring
 have h2:((1:ℤ):ℂ)*t*I=t*I:=by push_cast; ring
 have h3:((2:ℤ):ℂ)*t*I=2*t*I:=by push_cast; ring
 have h4:((-2:ℤ):ℂ)*t*I = -(2*t)*I:=by push_cast; ring
 push_cast at h1 h2 h3 h4 ⊢
 rw[h1,h4,one_mul]
 ring
def GK {R:Type*} [CommRing R] (hlf:R) (A:Fin 3→ R) (w:Fin 3→(Fin 3→ℝ)→ R) (s:Fin 3→ℝ) (l:Fin 3):R:=
 ((oth l).map fun i=>A i*(hlf*((oth i).map fun j=>w l (cp s i j)).sum)).sum+((oth l).map fun i=>hlf*A i*w i (cp s i l)).sum
lemma ev_vl (l s) (L:Li):ev l s (vl L)=(L.map fun q=>cc q.2*if q.1.1=l then En q.1.2 s else 0).sum:=by
 induction L with
 | nil=>simp[vl_nil]
 | cons p L ih=>rw[vl_cons,map_add,ih,map_smul,ev_bs]; simp
lemma ev_K_bs (ε:ℝ) (l s) (p:I3):ev l s (K0 (bs p)+(ε:ℂ)•K1 (bs p)) =
  GK (1/2) (fun i=>1+(ε:ℂ)*aR (s i)) (fun m t=>ev m t (bs p)) s l-(ε:ℂ)*(∑i,(aR (s i):ℂ))*ev l s (bs p):=by
 rw[map_add,map_smul,K0_bs,K1_bs,ev_vl,ev_vl]
 have h01:∀n,En (mv n 0 1) s=En n (cp s 0 1):=fun n=>En_mv n s (by decide)
 have h02:∀n,En (mv n 0 2) s=En n (cp s 0 2):=fun n=>En_mv n s (by decide)
 have h10:∀n,En (mv n 1 0) s=En n (cp s 1 0):=fun n=>En_mv n s (by decide)
 have h12:∀n,En (mv n 1 2) s=En n (cp s 1 2):=fun n=>En_mv n s (by decide)
 have h20:∀n,En (mv n 2 0) s=En n (cp s 2 0):=fun n=>En_mv n s (by decide)
 have h21:∀n,En (mv n 2 1) s=En n (cp s 2 1):=fun n=>En_mv n s (by decide)
 obtain⟨m,n⟩:=p
 simp only[aR_eq]
 fin_cases l<;>fin_cases m <;>
 ·simp[GK,k0L,k1L,oth,aL,hf,cc,ev_bs,En_sh,h01,h02,h10,h12,h20,h21,Fin.sum_univ_three]
  ring
end FV
end
section
namespace FV
open Complex
noncomputable def GKC (A:Fin 3→ℂ) (s:Fin 3→ℝ) (l:Fin 3):L1 I3 →L[ℂ] ℂ:=
 ((oth l).map fun i=>(A i*(1/2))•((oth i).map fun j=>ev l (cp s i j)).sum).sum+((oth l).map fun i=>(1/2*A i)•ev i (cp s i l)).sum
lemma GKC_apply (A s l) (x:L1 I3):GKC A s l x=GK (1/2) A (fun m t=>ev m t x) s l:=by unfold GKC GK; fin_cases l<;>simp[oth]<;>ring
lemma ev_K (ε:ℝ) (l s) (x:L1 I3):ev l s (K0 x+(ε:ℂ)•K1 x) =
  GK (1/2) (fun i=>1+(ε:ℂ)*aR (s i)) (fun m t=>ev m t x) s l-(ε:ℂ)*(∑i,(aR (s i):ℂ))*ev l s x:=by
 have:(ev l s).comp (K0+(ε:ℂ)•K1)=GKC (fun i=>1+(ε:ℂ)*aR (s i)) s l-((ε:ℂ)*(∑i,(aR (s i):ℂ)))•ev l s:=
  ext_bs fun p=>by
   simp only[ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,GKC_apply,smul_eq_mul]
   exact ev_K_bs ε l s p
 have h:=congrArg (fun A:L1 I3 →L[ℂ] ℂ=>A x) this
 simpa only[ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
  ContinuousLinearMap.smul_apply,GKC_apply,smul_eq_mul] using h
noncomputable def al (ε:ℝ) (s:Fin 3→ℝ) (i:Fin 3):ℝ:=1+ε*aR (s i)
lemma re_ev_K (ε:ℝ) (l s) (x:L1 I3):(ev l s (K0 x+(ε:ℂ)•K1 x)).re =
  GK (1/2) (al ε s) (fun m t=>(ev m t x).re) s l-ε*(∑i,aR (s i))*(ev l s x).re:=by
 rw[ev_K]
 have h1:∀i,(1+(ε:ℂ)*aR (s i))=((al ε s i:ℝ):ℂ):=fun i=>by unfold al; push_cast; rfl
 have h2:(ε:ℂ)*(∑i,(aR (s i):ℂ))=((ε *∑i,aR (s i):ℝ):ℂ):=by push_cast; rfl
 have h3:(1/2:ℂ)=((1/2:ℝ):ℂ):=by push_cast; rfl
 simp only[h1]; rw[h2,h3,Complex.sub_re,Complex.re_ofReal_mul]
 congr 1
 unfold GK
 generalize al ε s=A
 fin_cases l<;>simp only[oth,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Complex.add_re,Complex.re_ofReal_mul,Complex.zero_re,mul_assoc]
noncomputable def co (p:I3):L1 I3 →L[ℂ] ℂ:=mk (fun q=>if q=p then 1 else 0) 1 fun q=>by split_ifs<;>simp
lemma co_apply (p:I3) (x:L1 I3):co p x=x p:=by
 rw[co,mk_apply,tsum_eq_single p]
 ·simp
 ·intro q hq; simp[hq]
lemma mult_apply (m:I3→ℂ) (C:ℝ) (h) (x:L1 I3) (p:I3):mult m C h x p=m p*x p:=by
 have:(co p).comp (mult m C h)=m p•co p:=ext_bs fun q=>by
  simp only[ContinuousLinearMap.comp_apply,mult_bs,map_smul,ContinuousLinearMap.smul_apply]
  unfold co; rw[mk_bs]
  by_cases h:q=p
  ·rw[h]
  ·simp[h]
 have h:=congrArg (fun A:L1 I3 →L[ℂ] ℂ=>A x) this
 simpa[co_apply] using h
section
variable{r:ℚ} (hr:1≤ r)
include hr in
lemma norm_gt_mul (n:M3) (i j:Fin 3):|(gt n i:ℝ)*gt n j|≤2*(nu r n:ℝ):=by
 have h0:∀i,(gt n i:ℝ)^2≤(sq n:ℝ):=fun i=>by
  obtain⟨a,b,c⟩:=n
  fin_cases i<;>simp only[gt,sq]<;>push_cast<;>nlinarith[sq_nonneg (a:ℝ),sq_nonneg (b:ℝ),sq_nonneg (c:ℝ)]
 have h1:(nu r n:ℝ)=3*r+sq n/2:=by unfold nu; push_cast; ring
 have h2:(0:ℝ)≤ r:=by exact_mod_cast (by linarith[hr]:(0:ℚ)≤ r)
 rw[h1,abs_le]; constructor<;>nlinarith[h0 i,h0 j,sq_nonneg ((gt n i:ℝ)+gt n j),sq_nonneg ((gt n i:ℝ)-gt n j)]
include hr in
lemma norm_gt_le (n:M3) (i:Fin 3):|(gt n i:ℝ)|≤(nu r n:ℝ):=by
 have h0:(gt n i:ℝ)^2≤(sq n:ℝ):=by
  obtain⟨a,b,c⟩:=n
  fin_cases i<;>simp only[gt,sq]<;>push_cast<;>nlinarith[sq_nonneg (a:ℝ),sq_nonneg (b:ℝ),sq_nonneg (c:ℝ)]
 have h1:(nu r n:ℝ)=3*r+sq n/2:=by unfold nu; push_cast; ring
 have h2:(1:ℝ)≤ r:=by exact_mod_cast hr
 rw[h1,abs_le]; constructor<;>nlinarith[sq_nonneg ((gt n i:ℝ)+1),sq_nonneg ((gt n i:ℝ)-1)]
lemma J_apply (ψ:L1 I3) (p:I3):J r hr ψ p=((1/nu r p.2:ℚ):ℂ)*ψ p:=mult_apply _ _ _ _ _
noncomputable def f0 (ψ:L1 I3) (l:Fin 3) (s:Fin 3→ℝ):ℝ:=(ev l s (J r hr ψ)).re
noncomputable def f1 (ψ:L1 I3) (l i:Fin 3) (s:Fin 3→ℝ):ℝ:=FF (fun n=>I*(gt n i:ℂ)*(J r hr ψ (l,n))) s
noncomputable def f2 (ψ:L1 I3) (l i j:Fin 3) (s:Fin 3→ℝ):ℝ:=FF (fun n=>I*(gt n j:ℂ)*(I*(gt n i:ℂ)*(J r hr ψ (l,n)))) s
lemma nJ (ψ:L1 I3) (l:Fin 3) (n:M3):‖J r hr ψ (l,n)‖=‖ψ (l,n)‖/nu r n:=by rw[J_apply,norm_mul,norm_ratC,abs_of_pos (by exact_mod_cast one_div_pos.2 (nu_pos hr n))]; push_cast; ring
lemma nJ0 (ψ:L1 I3) (l:Fin 3) (n:M3):‖J r hr ψ (l,n)‖≤2*‖ψ (l,n)‖:=by
 rw[nJ,div_le_iff₀ (by exact_mod_cast nu_pos hr n)]
 have:(1:ℝ)≤ nu r n:=by exact_mod_cast (by linarith[nu_ge (r:=r) n]:1≤ nu r n)
 nlinarith[norm_nonneg (ψ (l,n))]
lemma nJ1 (ψ:L1 I3) (l i:Fin 3) (n:M3):‖I*(gt n i:ℂ)*(J r hr ψ (l,n))‖≤2*‖ψ (l,n)‖:=by
 rw[norm_mul,nJ,norm_mul,norm_I,one_mul,←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,mul_div,div_le_iff₀ (by exact_mod_cast nu_pos hr n)]
 have:=norm_gt_le hr n i
 have h0:(0:ℝ)<nu r n:=by exact_mod_cast nu_pos hr n
 nlinarith[norm_nonneg (ψ (l,n))]
lemma nJ2 (ψ:L1 I3) (l i j:Fin 3) (n:M3):‖I*(gt n j:ℂ)*(I*(gt n i:ℂ)*(J r hr ψ (l,n)))‖≤2*‖ψ (l,n)‖:=by
 rw[norm_mul,norm_mul,norm_mul,norm_mul,nJ,norm_I,one_mul,one_mul,←Complex.ofReal_intCast,←Complex.ofReal_intCast,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
  ←mul_assoc,←abs_mul,mul_div,div_le_iff₀ (by exact_mod_cast nu_pos hr n)]
 have:=norm_gt_mul hr n j i
 nlinarith[norm_nonneg (ψ (l,n))]
lemma sm_of {a:M3→ℂ} {ψ:L1 I3} {l:Fin 3} (h:∀n,‖a n‖≤2*‖ψ (l,n)‖):Summable (fun n=>‖a n‖)∧∀s,|FF a s|≤2*‖ψ‖:=by
 have h1:Summable fun n=>‖a n‖:=.of_nonneg_of_le (fun _=>norm_nonneg _) h ((sec_hasSum ψ l).mul_left 2)
 refine⟨h1,fun s=>(FF_le h1.hasSum s).trans ?_⟩
 refine(h1.tsum_le_tsum h ((sec_hasSum ψ l).mul_left 2)).trans ?_
 rw[tsum_mul_left]; have:=sec_le ψ l; linarith
lemma f0_eq (ψ:L1 I3) (l):f0 hr ψ l=FF (fun n=>J r hr ψ (l,n)):=by funext s; exact re_ev _ _ _
lemma f_Dr (ψ:L1 I3) (l):Dr (f0 hr ψ l) (f1 hr ψ l) (f2 hr ψ l):=by
 rw[f0_eq]
 exact Dr_FF (sm_of (nJ0 hr ψ l)).1 (fun i=>(sm_of (nJ1 hr ψ l i)).1) (fun i j=>(sm_of (nJ2 hr ψ l i j)).1)
lemma f0_le (ψ:L1 I3) (l s):|f0 hr ψ l s|≤2*‖ψ‖:=by rw[f0_eq]; exact(sm_of (nJ0 hr ψ l)).2 s
lemma f1_le (ψ:L1 I3) (l i s):|f1 hr ψ l i s|≤2*‖ψ‖:=(sm_of (nJ1 hr ψ l i)).2 s
lemma f2_le (ψ:L1 I3) (l i j s):|f2 hr ψ l i j s|≤2*‖ψ‖:=(sm_of (nJ2 hr ψ l i j)).2 s
lemma f1_own (ψ:L1 I3) (l s):f1 hr ψ l l s=(ev l s (JD r hr ψ)).re:=by
 rw[re_ev]; unfold f1; congr 1; funext n
 rw[JD,mult_apply,J_apply]; unfold cc; push_cast; ring
lemma f2_lap (ψ:L1 I3) (l s):1/2 *∑i,f2 hr ψ l i i s=3*r*f0 hr ψ l s-(ev l s ψ).re:=by
 rw[f0_eq,re_ev]
 unfold f2 FF
 have hs:∀i,Summable fun n=>(I*(gt n i:ℂ)*(I*(gt n i:ℂ)*(J r hr ψ (l,n)))*En n s).re:=fun i=>
  summable_FF (sm_of (nJ2 hr ψ l i i)).1 s
 have h0:=summable_FF (sm_of (nJ0 hr ψ l)).1 s
 have h1:=summable_FF (sec_hasSum ψ l) s
 rw[←Summable.tsum_finsetSum fun i _=>hs i,←tsum_mul_left,←tsum_mul_left,←(h0.mul_left _).tsum_sub h1]
 refine tsum_congr fun n=>?_
 have hν:ψ (l,n)=((nu r n:ℝ):ℂ)*J r hr ψ (l,n):=by
  rw[J_apply]
  have:(nu r n:ℂ)≠0:=by exact_mod_cast (nu_pos hr n).ne'
  push_cast; field_simp
 rw[hν]
 have h2:∀i,I*(gt n i:ℂ)*(I*(gt n i:ℂ)*(J r hr ψ (l,n)))*En n s=((-(gt n i:ℝ)^2:ℝ):ℂ)*(J r hr ψ (l,n)*En n s):=fun i=>by push_cast; linear_combination ((gt n i:ℂ)^2*(J r hr ψ (l,n))*En n s)*Complex.I_mul_I
 simp only[h2,Complex.re_ofReal_mul]
 rw[mul_assoc ((nu r n:ℝ):ℂ),Complex.re_ofReal_mul]
 have h3:(nu r n:ℝ)=3*r+((gt n 0:ℝ)^2+(gt n 1:ℝ)^2+(gt n 2:ℝ)^2)/2:=by unfold nu sq gt; push_cast; ring
 rw[h3,Fin.sum_univ_three]; ring
end
end FV
end
section
namespace FV
abbrev Fr:=ℤ×ℤ×ℕ
abbrev LF:=List (I3×Fr)
def tq (a:Fr):ℚ×ℚ:=((a.1:ℚ)/(a.2.2:ℚ),(a.2.1:ℚ)/(a.2.2:ℚ))
def tQ (L:LF):Li:=L.map fun q=>(q.1,tq q.2)
def fm (a b:Fr):Fr:=(a.1*b.1-a.2.1*b.2.1,a.1*b.2.1+a.2.1*b.1,a.2.2*b.2.2)
def fs (m:ℤ) (e:ℕ) (a:Fr):Fr:=(m*a.1,m*a.2.1,e*a.2.2)
def apF (f:I3→ LF) (L:LF):LF:=L.flatMap fun p=>(f p.1).map fun q=>(q.1,fm p.2 q.2)
def nF (R:ℕ) (n:M3):ℕ:=6*R+(n.1.natAbs*n.1.natAbs+n.2.1.natAbs*n.2.1.natAbs+n.2.2.natAbs*n.2.2.natAbs)
def k0F (p:I3):LF:=if p.2=(0,0,0) then [(p,(3,0,2))] else
 (oth p.1).flatMap (fun i=>(oth i).map fun j=>((p.1,mv p.2 i j),(1,0,2))) ++ (oth p.1).map fun m=>((m,mv p.2 p.1 m),(1,0,2))
def aF:List (ℤ×Fr):=[(1,1,0,2),(-1,1,0,2),(2,0,1,2),(-2,0,-1,2)]
def k1F (p:I3):LF:=aF.flatMap fun q=>
 ([0,1,2].map fun i=>((p.1,sh p.2 i q.1),fs (-1) 1 q.2)) ++
 (oth p.1).flatMap (fun i=>(oth i).map fun j=>((p.1,sh (mv p.2 i j) i q.1),fs 1 2 q.2)) ++
 (oth p.1).map fun m=>((m,sh (mv p.2 p.1 m) p.1 q.1),fs 1 2 q.2)
def T0F (R:ℕ) (p:I3):LF:=(k0F p).map fun q=>(q.1,fs (2*R) (nF R q.1.2) q.2)
def T1F (R:ℕ) (p:I3):LF:=(k1F p).map fun q=>(q.1,fs (2*R) (nF R q.1.2) q.2)
def JF (R:ℕ) (p:I3):LF:=[(p,(0,2*gt p.2 p.1,nF R p.2))]
def g1F (R:ℕ):LF:=([0,1,2]:List (Fin 3)).flatMap fun l=>([0,1,2]:List (Fin 3)).flatMap fun i=>aF.map fun q=>
 ((l,sh (0,0,0) i q.1),fs (if i=l then -(2*R) else R) (3*nF R (sh (0,0,0) i q.1)) q.2)
def flF (L:LF):LF:=L.filter fun p=>tm p.1.2=0
lemma tq_fm (a b:Fr):tq (fm a b)=cmul (tq a) (tq b):=by
 unfold tq fm cmul; push_cast; ext
 ·simp only; rw[div_mul_div_comm,div_mul_div_comm,←sub_div]
 ·simp only; rw[div_mul_div_comm,div_mul_div_comm,←add_div]
lemma tq_fs (m:ℤ) (e:ℕ) (a:Fr):tq (fs m e a)=csc ((m:ℚ)/(e:ℚ)) (tq a):=by unfold tq fs csc; push_cast; ext<;>simp only<;>rw[div_mul_div_comm]
lemma nF_eq (R:ℕ) (n:M3):(nF R n:ℚ)=2*nu R n:=by unfold nF nu sq; push_cast; simp only[Nat.cast_natAbs,Int.cast_abs,abs_mul_abs_self]; ring
lemma tQ_ap (f:I3→ LF) (g:I3→ Li) (h:∀p,tQ (f p)=g p) (L:LF):tQ (apF f L)=apL g (tQ L):=by
 unfold tQ apF apL
 simp only[List.map_flatMap,List.flatMap_map,List.map_map]
 refine List.flatMap_congr fun p _=>?_
 rw[←h]; unfold tQ; rw[List.map_map]
 refine List.map_congr_left fun q _=>?_
 simp[tq_fm]
lemma tQ_append (L M:LF):tQ (L ++ M)=tQ L ++ tQ M:=List.map_append
lemma tQ_fl (L:LF):tQ (flF L)=flt (tQ L):=by unfold tQ flF flt; rw[List.filter_map]; rfl
lemma aF_eq:aF.map (fun q=>(q.1,tq q.2))=aL:=by simp[aF,aL,tq]
lemma tQ_k0 (p:I3):tQ (k0F p)=k0L' p:=by
 unfold k0F k0L' k0L tQ hf
 split_ifs
 ·simp[tq]
 ·simp[tq,List.map_flatMap,Function.comp_def]
lemma tQ_k1 (p:I3):tQ (k1F p)=k1L p:=by
 unfold k1F k1L; rw[←aF_eq,List.flatMap_map]; unfold tQ
 rw[List.map_flatMap]
 refine List.flatMap_congr fun q _=>?_
 have e1:tq (fs (-1) 1 q.2)=(-(tq q.2).1,-(tq q.2).2):=by rw[tq_fs]; simp[csc]
 have e2:tq (fs 1 2 q.2)=((tq q.2).1/2,(tq q.2).2/2):=by rw[tq_fs]; unfold csc; ext<;>simp<;>ring
 simp[List.map_flatMap,Function.comp_def,e1,e2]
lemma sc_eq (R:ℕ) (n:M3):(((2*R:ℤ)):ℚ)/(nF R n:ℚ)=(R:ℚ)/nu R n:=by rw[nF_eq]; push_cast; rw[mul_div_mul_left _ _ (by norm_num)]
lemma tQ_T0 (R:ℕ) (p:I3):tQ (T0F R p)=T0L R p:=by
 unfold T0F T0L; rw[←tQ_k0]; unfold tQ; rw[List.map_map,List.map_map]
 refine List.map_congr_left fun q _=>?_
 simp only[Function.comp,tq_fs,sc_eq]
lemma tQ_T1 (R:ℕ) (p:I3):tQ (T1F R p)=T1L R p:=by
 unfold T1F T1L; rw[←tQ_k1]; unfold tQ; rw[List.map_map,List.map_map]
 refine List.map_congr_left fun q _=>?_
 simp only[Function.comp,tq_fs,sc_eq]
lemma tQ_J (R:ℕ) (p:I3):tQ (JF R p)=JDL R p:=by
 unfold JF JDL tQ tq; simp only[List.map_cons,List.map_nil,nF_eq]; push_cast
 rw[mul_div_mul_left _ _ (by norm_num),zero_div]
lemma tQ_g1 (R:ℕ):tQ (g1F R)=g1L R:=by
 unfold g1F g1L tQ; rw[List.map_flatMap]
 refine List.flatMap_congr fun l _=>?_
 rw[List.map_flatMap]
 refine List.flatMap_congr fun i _=>?_
 rw[←aF_eq,List.map_map,List.map_map]
 refine List.map_congr_left fun q _=>?_
 simp only[Function.comp,tq_fs]
 congr 2
 push_cast; rw[nF_eq]
 split_ifs<;>push_cast<;>field_simp<;>ring
inductive TF | lf | nd (k:ℕ) (p:I3) (x y:ℤ) (d:ℕ) (l r:TF)
noncomputable def TF.ev:TF→ L1 I3 | .lf=>0 | .nd _ p x y d l r=>cc (tq (x,y,d))•bs p+(l.ev+r.ev)
def TF.ok:TF→ Prop | .lf=>True | .nd _ _ _ _ d l r=>d≠0∧l.ok∧r.ok
def TF.ins (k:ℕ) (p:I3) (x y:ℤ) (d:ℕ):TF→ TF
 | .lf=>.nd k p x y d .lf .lf
 | .nd k' p' x' y' d' l r=>
  bif k.blt k' then .nd k' p' x' y' d' (l.ins k p x y d) r else
  bif k'.blt k then .nd k' p' x' y' d' l (r.ins k p x y d) else
  if p=p' then .nd k' p' (x*d'+x'*d) (y*d'+y'*d) (d*d') l r else .nd k' p' x' y' d' l (r.ins k p x y d)
lemma TF.ev_ins (k:ℕ) (p:I3) (x y:ℤ) (d:ℕ) (t:TF) (h:(t.ins k p x y d).ok):t.ok∧d≠0∧(t.ins k p x y d).ev=cc (tq (x,y,d))•bs p+t.ev:=by
 induction t with
 | lf=>exact⟨trivial,h.1,by simp[ins,ev]⟩
 | nd k' p' x' y' d' l r hl hr=>
  unfold ins at h ⊢
  cases h1:k.blt k'<;>simp only[h1,cond_true,cond_false] at h ⊢
  ·cases h2:k'.blt k<;>simp only[h2,cond_true,cond_false] at h ⊢
   ·split_ifs at h ⊢ with h3
    ·have d0:=(Nat.mul_ne_zero_iff.1 h.1)
     refine⟨⟨d0.2,h.2⟩,d0.1,?_⟩
     have a:(d:ℚ)≠0:=by exact_mod_cast d0.1
     have b:(d':ℚ)≠0:=by exact_mod_cast d0.2
     have e:tq (x*d'+x'*d,y*d'+y'*d,d*d')=((tq (x,y,d)).1+(tq (x',y',d')).1,(tq (x,y,d)).2+(tq (x',y',d')).2):=by unfold tq; push_cast; ext<;>simp only<;>field_simp
     simp only[ev]; rw[e,cc_add,h3,add_smul,add_assoc]
    ·obtain⟨a,b,c⟩:=hr h.2.2; refine⟨⟨h.1,h.2.1,a⟩,b,?_⟩; simp only[ev,c]; abel
   ·obtain⟨a,b,c⟩:=hr h.2.2; refine⟨⟨h.1,h.2.1,a⟩,b,?_⟩; simp only[ev,c]; abel
  ·obtain⟨a,b,c⟩:=hl h.2.1; refine⟨⟨h.1,a,h.2.2⟩,b,?_⟩; simp only[ev,c]; abel
def nmF (L:LF):TF:=L.foldr (fun p t=>t.ins (ky p.1) p.1 p.2.1 p.2.2.1 p.2.2.2) .lf
lemma nmF_ev (L:LF) (h:(nmF L).ok):(nmF L).ev=vl (tQ L):=by
 induction L with
 | nil=>simp[nmF,TF.ev,vl_nil,tQ]
 | cons p L ih=>
  obtain⟨a,-,c⟩:=TF.ev_ins _ _ _ _ _ _ h
  have:tQ (p :: L)=(p.1,tq p.2) :: tQ L:=rfl
  rw[this,vl_cons,←ih a]; exact c
def TF.z:TF→ Bool | .lf=>true | .nd _ _ x y d l r=>(x == 0 && (y == 0 && !(d == 0))) && (l.z && r.z)
lemma TF.ev_z {t:TF} (h:t.z=true):t.ok∧t.ev=0:=by
 induction t with
 | lf=>exact⟨trivial,rfl⟩
 | nd k p x y d l r hl hr=>
  simp only[z,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',beq_eq_false_iff_ne] at h
  obtain⟨⟨h1,h2,h3⟩,h4,h5⟩:=h
  exact⟨⟨h3,(hl h4).1,(hr h5).1⟩,by simp[ev,(hl h4).2,(hr h5).2,h1,h2,tq,cc]⟩
def ngF (L:LF):LF:=L.map fun q=>(q.1,fs (-1) 1 q.2)
def ck (x M:LF):Bool:=(nmF (x ++ ngF M)).z
lemma ck_eq {x M:LF} {B:Li} (h:ck x M=true) (e:tQ M=B):vl (tQ x)=vl B:=by
 obtain⟨a,b⟩:=TF.ev_z h
 rw[nmF_ev _ a,tQ_append,vl_append] at b
 have:tQ (ngF M)=neg (tQ M):=by
  unfold tQ ngF neg; rw[List.map_map,List.map_map]
  refine List.map_congr_left fun q _=>?_
  simp only[Function.comp,tq_fs]; unfold csc cmul; simp
 rw[this,vl_neg,e] at b
 exact add_neg_eq_zero.1 b
def syF (L:LF):LF:=L.flatMap fun p=>
 [(p.1,p.2),(act 0 2 1 p.1,p.2),(act 1 0 2 p.1,p.2),(act 1 2 0 p.1,p.2),(act 2 0 1 p.1,p.2),(act 2 1 0 p.1,p.2)]
lemma cert_of (R:ℕ) (r c:ℚ) (hr:(R:ℚ)=r) {x1 x2 x3 y1 y2 y3:LF}
  (hx1:ck x1 (apF (T0F R) x1 ++ g1F R)=true) (hx2:ck x2 (apF (T0F R) x2 ++ apF (T1F R) x1)=true)
  (hx3:ck x3 (apF (T0F R) x3 ++ flF (apF (T1F R) x2))=true) (hy1:ck y1 (apF (T0F R) y1 ++ apF (JF R) x1)=true)
  (hy2:ck y2 (apF (T0F R) y2 ++ (apF (T1F R) y1 ++ apF (JF R) x2))=true)
  (hy3:ck y3 (apF (T0F R) y3 ++ (flF (apF (T1F R) y2) ++ apF (JF R) x3))=true)
  (z1:(zL (tQ y1) == (0,0))=true) (z2:(zL (tQ y2) == (0,0))=true) (z3:z3b r c (tQ y3)=true):Nonempty (Cert r c):=by
 subst hr
 have a0:=fun L=>tQ_ap (T0F R) _ (tQ_T0 R) L
 have a1:=fun L=>tQ_ap (T1F R) _ (tQ_T1 R) L
 have a2:=fun L=>tQ_ap (JF R) _ (tQ_J R) L
 exact⟨⟨tQ x1,tQ x2,tQ x3,tQ y1,tQ y2,tQ y3,ck_eq hx1 (by rw[tQ_append,a0,tQ_g1]),ck_eq hx2 (by rw[tQ_append,a0,a1]),
  ck_eq hx3 (by rw[tQ_append,a0,tQ_fl,a1]),ck_eq hy1 (by rw[tQ_append,a0,a2]),ck_eq hy2 (by rw[tQ_append,tQ_append,a0,a1,a2]),
  ck_eq hy3 (by rw[tQ_append,tQ_append,a0,tQ_fl,a1,a2]),z1,z2,z3⟩⟩
end FV
end
section
namespace FV
def x1A:LF:=syF [((0,-2,0,0),0,1,36),((0,-1,0,0),-1,0,18),((0,0,-2,0),0,-1,36),((0,0,-1,0),1,0,18),((0,0,0,1),1,0,18),((0,0,0,2),0,1,36),((0,1,0,0),-1,0,18),((0,2,0,0),0,-1,36)]
def x2A:LF:=syF [((0,-4,0,0),-1,0,756),((0,-3,0,0),0,-3,484),((0,-2,-2,0),1,0,504),((0,-2,-1,0),0,4,693),((0,-2,0,0),1,0,144),((0,-2,0,1),0,4,693),((0,-2,0,2),-1,0,504),((0,-1,-2,0),0,5,2772),((0,-1,-1,0),-1,0,144),((0,-1,0,0),0,-1,44),((0,-1,0,1),-1,0,144),((0,-1,0,2),0,-5,2772),((0,0,-4,0),1,0,756),((0,0,-3,0),0,3,484),((0,0,-2,-2),-1,0,504),((0,0,-2,-1),0,-1,132),((0,0,-2,0),-1,0,144),((0,0,-2,1),0,-1,132),((0,0,-2,2),1,0,252),((0,0,-1,-1),1,0,144),((0,0,-1,0),0,1,44),((0,0,-1,1),1,0,72),((0,0,-1,2),0,1,132),((0,0,0,1),0,-1,44),((0,0,0,2),-1,0,144),((0,0,0,3),0,-3,484),((0,0,0,4),1,0,756),((0,0,1,1),1,0,144),((0,0,1,2),0,1,132),((0,0,2,2),-1,0,504),((0,1,-2,0),0,5,2772),((0,1,-1,0),-1,0,144),((0,1,0,0),0,1,44),((0,1,0,1),-1,0,144),((0,1,0,2),0,-5,2772),((0,2,-2,0),-1,0,504),((0,2,-1,0),0,-4,693),((0,2,0,0),1,0,144),((0,2,0,1),0,-4,693),((0,2,0,2),1,0,504),((0,3,0,0),0,3,484),((0,4,0,0),-1,0,756)]
def x3A:LF:=syF [((0,-2,0,2),0,-179,110880),((0,-2,1,1),0,19,44352),((0,-1,-1,2),0,19,44352),((0,-1,0,1),0,311,44352),((0,1,-2,1),0,-19,44352),((0,1,-1,0),0,-311,44352),((0,2,-2,0),0,179,110880),((0,2,-1,-1),0,-19,44352)]
def y1A:LF:=syF [((0,-2,0,0),1,0,36),((0,-1,0,0),0,1,9),((0,1,0,0),0,-1,9),((0,2,0,0),1,0,36)]
def y2A:LF:=syF [((0,-4,0,0),0,59,30240),((0,-3,0,0),-27485,0,1920996),((0,-2,-2,0),0,-1,280),((0,-2,-1,0),47,0,6468),((0,-2,0,0),0,-11,576),((0,-2,0,1),47,0,6468),((0,-2,0,2),0,1,280),((0,-1,-2,0),53,0,3234),((0,-1,-1,0),0,1,32),((0,-1,0,0),127,0,6468),((0,-1,0,1),0,1,32),((0,-1,0,2),-53,0,3234),((0,1,-2,0),-53,0,3234),((0,1,-1,0),0,-1,32),((0,1,0,0),127,0,6468),((0,1,0,1),0,-1,32),((0,1,0,2),53,0,3234),((0,2,-2,0),0,-1,280),((0,2,-1,0),47,0,6468),((0,2,0,0),0,11,576),((0,2,0,1),47,0,6468),((0,2,0,2),0,1,280),((0,3,0,0),-27485,0,1920996),((0,4,0,0),0,-59,30240)]
def y3A:LF:=syF [((0,-2,0,2),-24509,0,15523200),((0,-2,1,1),697,0,931392),((0,-1,-1,2),-3631,0,931392),((0,-1,0,1),1853,0,88704),((0,0,0,0),-859,0,11642400),((0,1,-2,1),-3631,0,931392),((0,1,-1,0),1853,0,88704),((0,2,-2,0),-24509,0,15523200),((0,2,-1,-1),697,0,931392)]
set_option maxRecDepth 100000 in
lemma hx1A:ck x1A (apF (T0F 1) x1A ++ g1F 1)=true:=by decide +kernel
set_option maxRecDepth 100000 in
lemma hx2A:ck x2A (apF (T0F 1) x2A ++ apF (T1F 1) x1A)=true:=by decide +kernel
set_option maxRecDepth 100000 in
lemma hx3A:ck x3A (apF (T0F 1) x3A ++ flF (apF (T1F 1) x2A))=true:=by decide +kernel
set_option maxRecDepth 100000 in
lemma hy1A:ck y1A (apF (T0F 1) y1A ++ apF (JF 1) x1A)=true:=by decide +kernel
set_option maxRecDepth 100000 in
lemma hy2A:ck y2A (apF (T0F 1) y2A ++ (apF (T1F 1) y1A ++ apF (JF 1) x2A))=true:=by decide +kernel
set_option maxRecDepth 100000 in
lemma hy3A:ck y3A (apF (T0F 1) y3A ++ (flF (apF (T1F 1) y2A) ++ apF (JF 1) x3A))=true:=by decide +kernel
set_option maxRecDepth 100000 in
lemma z1A:(zL (tQ y1A) == (0,0))=true:=by decide +kernel
set_option maxRecDepth 100000 in
lemma z2A:(zL (tQ y2A) == (0,0))=true:=by decide +kernel
set_option maxRecDepth 100000 in
lemma z3A:z3b 1 (859/1293600) (tQ y3A)=true:=by decide +kernel
lemma certA:Nonempty (Cert 1 (859/1293600)):=cert_of 1 _ _ (by norm_num) hx1A hx2A hx3A hy1A hy2A hy3A z1A z2A z3A
end FV
end
section
namespace FV
def x1B:LF:=syF [((0,-2,0,0),0,1,24),((0,-1,0,0),-1,0,15),((0,0,-2,0),0,-1,24),((0,0,-1,0),1,0,15),((0,0,0,1),1,0,15),((0,0,0,2),0,1,24),((0,1,0,0),-1,0,15),((0,2,0,0),0,-1,24)]
def x2B:LF:=syF [((0,-4,0,0),-1,0,300),((0,-3,0,0),0,-13,1020),((0,-2,-2,0),1,0,240),((0,-2,-1,0),0,7,765),((0,-2,0,0),1,0,84),((0,-2,0,1),0,7,765),((0,-2,0,2),-1,0,240),((0,-1,-2,0),0,11,3060),((0,-1,-1,0),-1,0,105),((0,-1,0,0),0,-169,5100),((0,-1,0,1),-1,0,105),((0,-1,0,2),0,-11,3060),((0,0,-4,0),1,0,300),((0,0,-3,0),0,13,1020),((0,0,-2,-2),-1,0,240),((0,0,-2,-1),0,-13,1020),((0,0,-2,0),-1,0,84),((0,0,-2,1),0,-13,1020),((0,0,-2,2),1,0,120),((0,0,-1,-1),1,0,105),((0,0,-1,0),0,169,5100),((0,0,-1,1),2,0,105),((0,0,-1,2),0,13,1020),((0,0,0,1),0,-169,5100),((0,0,0,2),-1,0,84),((0,0,0,3),0,-13,1020),((0,0,0,4),1,0,300),((0,0,1,1),1,0,105),((0,0,1,2),0,13,1020),((0,0,2,2),-1,0,240),((0,1,-2,0),0,11,3060),((0,1,-1,0),-1,0,105),((0,1,0,0),0,169,5100),((0,1,0,1),-1,0,105),((0,1,0,2),0,-11,3060),((0,2,-2,0),-1,0,240),((0,2,-1,0),0,-7,765),((0,2,0,0),1,0,84),((0,2,0,1),0,-7,765),((0,2,0,2),1,0,240),((0,3,0,0),0,13,1020),((0,4,0,0),-1,0,300)]
def x3B:LF:=syF [((0,-2,0,2),0,-2347,578340),((0,-2,1,1),0,127,192780),((0,-1,-1,2),0,127,192780),((0,-1,0,1),0,41411,2891700),((0,1,-2,1),0,-127,192780),((0,1,-1,0),0,-41411,2891700),((0,2,-2,0),0,2347,578340),((0,2,-1,-1),0,-127,192780)]
def y1B:LF:=syF [((0,-2,0,0),1,0,24),((0,-1,0,0),0,2,15),((0,1,0,0),0,-2,15),((0,2,0,0),1,0,24)]
def y2B:LF:=syF [((0,-4,0,0),0,23,4800),((0,-3,0,0),-1385,0,49572),((0,-2,-2,0),0,-1,120),((0,-2,-1,0),367,0,27540),((0,-2,0,0),0,-13,420),((0,-2,0,1),367,0,27540),((0,-2,0,2),0,1,120),((0,-1,-2,0),419,0,13770),((0,-1,-1,0),0,1,21),((0,-1,0,0),2233,0,45900),((0,-1,0,1),0,1,21),((0,-1,0,2),-419,0,13770),((0,1,-2,0),-419,0,13770),((0,1,-1,0),0,-1,21),((0,1,0,0),2233,0,45900),((0,1,0,1),0,-1,21),((0,1,0,2),419,0,13770),((0,2,-2,0),0,-1,120),((0,2,-1,0),367,0,27540),((0,2,0,0),0,13,420),((0,2,0,1),367,0,27540),((0,2,0,2),0,1,120),((0,3,0,0),-1385,0,49572),((0,4,0,0),0,-23,4800)]
def y3B:LF:=syF [((0,-2,0,2),-6253,0,1735020),((0,-2,1,1),941,0,578340),((0,-1,-1,2),-4973,0,578340),((0,-1,0,1),7537,0,173502),((0,0,0,0),103,0,2168775),((0,1,-2,1),-4973,0,578340),((0,1,-1,0),7537,0,173502),((0,2,-2,0),-6253,0,1735020),((0,2,-1,-1),941,0,578340)]
set_option maxRecDepth 100000 in
lemma hx1B:ck x1B (apF (T0F 2) x1B ++ g1F 2)=true:=by decide +kernel
set_option maxRecDepth 100000 in
lemma hx2B:ck x2B (apF (T0F 2) x2B ++ apF (T1F 2) x1B)=true:=by decide +kernel
set_option maxRecDepth 100000 in
lemma hx3B:ck x3B (apF (T0F 2) x3B ++ flF (apF (T1F 2) x2B))=true:=by decide +kernel
set_option maxRecDepth 100000 in
lemma hy1B:ck y1B (apF (T0F 2) y1B ++ apF (JF 2) x1B)=true:=by decide +kernel
set_option maxRecDepth 100000 in
lemma hy2B:ck y2B (apF (T0F 2) y2B ++ (apF (T1F 2) y1B ++ apF (JF 2) x2B))=true:=by decide +kernel
set_option maxRecDepth 100000 in
lemma hy3B:ck y3B (apF (T0F 2) y3B ++ (flF (apF (T1F 2) y2B) ++ apF (JF 2) x3B))=true:=by decide +kernel
set_option maxRecDepth 100000 in
lemma z1B:(zL (tQ y1B) == (0,0))=true:=by decide +kernel
set_option maxRecDepth 100000 in
lemma z2B:(zL (tQ y2B) == (0,0))=true:=by decide +kernel
set_option maxRecDepth 100000 in
lemma z3B:z3b 2 (-206/240975) (tQ y3B)=true:=by decide +kernel
lemma certB:Nonempty (Cert 2 (-206/240975)):=cert_of 2 _ _ (by norm_num) hx1B hx2B hx3B hy1B hy2B hy3B z1B z2B z3B
end FV
end
section
namespace FV
open Complex
structure Cor (r ε C c:ℝ) where
 W:Fin 3→(Fin 3→ℝ)→ℝ
 W1:Fin 3→ Fin 3→(Fin 3→ℝ)→ℝ
 W2:Fin 3→ Fin 3→ Fin 3→(Fin 3→ℝ)→ℝ
 p:Fin 3→(Fin 3→ℝ)→ℝ
 p1:Fin 3→ Fin 3→(Fin 3→ℝ)→ℝ
 p2:Fin 3→ Fin 3→ Fin 3→(Fin 3→ℝ)→ℝ
 hW:∀l,Dr (W l) (W1 l) (W2 l)
 hp:∀l,Dr (p l) (p1 l) (p2 l)
 bW:∀l s,|W l s-1/3|≤C*ε
 bW1:∀l i s,|W1 l i s|≤C*ε
 bW2:∀l i j s,|W2 l i j s|≤C*ε
 bp:∀l s,|p l s|≤C*ε
 bp1:∀l i s,|p1 l i s|≤C*ε
 bp2:∀l i j s,|p2 l i j s|≤C*ε
 sW:∀s,∑l,W l s=1
 e1:∀l s,1/2 *∑i,W2 l i i s+r*(GK (1/2) (al ε s) W s l-(∑i,al ε s i)*W l s)=0
 e2:∀l s,1/2 *∑i,p2 l i i s+r*(GK (1/2) (al ε s) p s l-(∑i,al ε s i)*p l s)+W1 l l s = - c/3
noncomputable def one0:L1 I3:=bs (0,0,0,0)+bs (1,0,0,0)+bs (2,0,0,0)
lemma K0_split (x:L1 I3):K0 x=K0' x+(1/2*ZZ x)•one0:=by
 have:K0=K0'+(1/2:ℂ)•ZZ.smulRight one0:=ext_bs fun p=>by
  simp only[ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,K0_bs,K0'_bs,ZZ_bs]
  unfold k0L'
  split_ifs with h
  ·obtain⟨l,n⟩:=p
   simp only at h; subst h
   have h2:∀i j:Fin 3,mv (0,0,0) i j=(0,0,0):=by decide
   fin_cases l<;>simp[k0L,oth,h2,vl_cons,vl_nil,hf,cc,one0]<;>module
  ·simp
 have h:=congrArg (fun A:Op=>A x) this
 simp only[ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,smul_smul] at h
 exact h
lemma ev_one0 (l s):ev l s one0=1:=by
 have:En (0,0,0) s=1:=by simp[En,ph]
 unfold one0; fin_cases l<;>simp[ev_bs,this]
noncomputable def Sm:L1 I3 →L[ℂ] L1 M3:=mk (fun p=>bs p.2) 1 fun p=>(norm_bs _).le
lemma Sm_bs (p:I3):Sm (bs p)=bs p.2:=mk_bs _ _ _ _
lemma Sm_vl (L:Li):Sm (vl L)=(L.map fun p=>cc p.2•bs p.1.2).sum:=by
 induction L with
 | nil=>simp[vl_nil]
 | cons p L ih=>rw[vl_cons,map_add,map_smul,ih,Sm_bs]; simp
section
variable{r:ℚ} (hr:1≤ r)
lemma T1_bs (p:I3):T1 r hr (bs p)=vl (T1L r p):=by
 have:=T1_vl hr [(p,(1,0))]
 simpa[vl_cons,vl_nil,cc,apL,cmul] using this
lemma Sm_T0 (l:Fin 3) (n:M3):Sm (T0 r hr (bs (l,n)))=Sm (T0 r hr (bs (0,n))):=by
 rw[T0_bs,T0_bs,Sm_vl,Sm_vl]
 unfold T0L k0L'
 by_cases h:n=(0,0,0)
 ·simp[h]
 ·simp only[h,if_false]
  fin_cases l<;>simp[k0L,oth,hf,csc]<;>abel
lemma Sm_T1 (l:Fin 3) (n:M3):Sm (T1 r hr (bs (l,n)))=Sm (T1 r hr (bs (0,n))):=by
 rw[T1_bs,T1_bs,Sm_vl,Sm_vl]
 unfold T1L
 fin_cases l<;>simp[k1L,aL,oth,csc]<;>abel
lemma ZZ_Sm (x:L1 I3) (h:Sm x=0):ZZ x=0:=by
 let Z':L1 M3 →L[ℂ] ℂ:=mk (fun n=>if n=(0,0,0) then 1 else 0) 1 fun p=>by split_ifs<;>simp
 have:ZZ=Z'.comp Sm:=ext_bs fun p=>by rw[ContinuousLinearMap.comp_apply,Sm_bs,ZZ_bs,show Z'=mk _ _ _ from rfl,mk_bs]
 rw[this,ContinuousLinearMap.comp_apply,h,map_zero]
lemma ev_Sm (x:L1 I3) (h:Sm x=0) (s):∑l,ev l s x=0:=by
 let Z':L1 M3 →L[ℂ] ℂ:=mk (fun n=>En n s) 1 fun p=>(norm_En _ _).le
 have:∑l,ev l s=Z'.comp Sm:=ext_bs fun p=>by
  rw[ContinuousLinearMap.comp_apply,Sm_bs,ContinuousLinearMap.sum_apply]
  rw[show Z'=mk _ _ _ from rfl,mk_bs]
  simp[ev_bs]
 have h2:=congrArg (fun A:L1 I3 →L[ℂ] ℂ=>A x) this
 simpa[h] using h2
lemma Sm_zero (hr2:r≤2) {ε:ℝ} (h0:0≤ε) (h1:ε≤1/300) {x g:L1 I3} (e:x-TT r hr ε x=g) (hg:Sm g=0):Sm x=0:=by
 have hT:∀l n,Sm (TT r hr ε (bs (l,n)))=Sm (TT r hr ε (bs (0,n))):=fun l n=>by rw[TT_apply,TT_apply,map_add,map_add,map_smul,map_smul,Sm_T0,Sm_T1]
 have hS1:‖Sm‖≤1:=opNorm_le _ (by norm_num) fun p=>by rw[Sm_bs,norm_bs]
 let Q:L1 M3 →L[ℂ] L1 M3:=mk (fun n=>Sm (TT r hr ε (bs (0,n)))) (1*(2*1)) fun n=>
  op_le hS1 (op_le (TT_le hr hr2 h0 h1) (norm_bs _).le)
 have c1:Sm.comp (TT r hr ε)=Q.comp Sm:=ext_bs fun p=>by
  rw[ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,Sm_bs]
  rw[show Q=mk _ _ _ from rfl,mk_bs]; exact hT p.1 p.2
 have c2:∀y,Sm (TT r hr ε y)=Q (Sm y):=fun y=>congrArg (fun A:L1 I3 →L[ℂ] L1 M3=>A y) c1
 have n1:∀y,‖Q (Q y)‖≤25/26*‖y‖:=by
  refine norm_apply_le (Q.comp Q) fun n=>?_
  have:(Q.comp Q) (bs n)=Sm ((TT r hr ε*TT r hr ε) (bs (0,n))):=by rw[ContinuousLinearMap.mul_apply,c2,c2,Sm_bs]; rfl
  rw[this]
  have:=op_le hS1 (op_le (TT2_le hr hr2 h0 h1) (norm_bs ((0,n):I3)).le)
  linarith
 have h3:Sm x=Q (Sm x):=by rw[←c2,←sub_eq_zero,←map_sub,e,hg]
 have h4:=n1 (Sm x)
 rw[←h3,←h3] at h4
 exact norm_eq_zero.1 (by nlinarith[norm_nonneg (Sm x)])
def g0L:Li:=([0,1,2]:List (Fin 3)).flatMap fun l=>([0,1,2]:List (Fin 3)).flatMap fun i=>aL.map fun q=>
 ((l,sh (0,0,0) i q.1),csc (1/3*(if i=l then -1 else 1/2)) q.2)
lemma g0_J:J r hr ((r:ℂ)•vl g0L)=vl (g1L r):=by
 rw[J_vl]; congr 1
 unfold g0L g1L
 simp only[List.map_flatMap,List.map_map]
 congr 1; funext l; congr 1; funext i; congr 1; funext q
 simp only[Function.comp,csc]
 congr 2<;>ring
lemma Sm_g1:Sm (vl (g1L r))=0:=by
 rw[Sm_vl]
 simp[g1L,aL,cc,csc]
 module
lemma ev_g0 (l s):(ev l s (vl g0L)).re=1/3*(1/2*((oth l).map fun i=>aR (s i)).sum-aR (s l)):=by
 have h:ev l s (vl g0L)=((1/3*(1/2*((oth l).map fun i=>aR (s i)).sum-aR (s l)):ℝ):ℂ):=by
  rw[ev_vl]
  have h0:∀i k,En (sh (0,0,0) i k) s=em k (s i):=fun i k=>by rw[En_sh]; simp[En,ph]
  fin_cases l<;>simp[g0L,aL,oth,cc,csc,h0,aR_eq]<;>ring
 rw[h,Complex.ofReal_re]
end
end FV
end
section
namespace FV
open Complex
lemma Dr_add_const {f f1 f2} (h:Dr f f1 f2) (c:ℝ):Dr (fun s=>c+f s) f1 f2:=
 ⟨fun s=>(h.d1 s).const_add c,h.d2,h.ct⟩
lemma GK_add (A:Fin 3→ℝ) (w v:Fin 3→(Fin 3→ℝ)→ℝ) (s l) :
  GK (1/2) A (fun m t=>w m t+v m t) s l=GK (1/2) A w s l+GK (1/2) A v s l:=by
 unfold GK; fin_cases l<;>simp[oth]<;>ring
set_option maxHeartbeats 2000000 in
lemma exists_cor {r:ℚ} (hr:1≤ r) (hr2:r≤2) {c:ℚ} (Ce:Cert r c):∃C:ℝ,0<C∧∀ε:ℝ,0<ε→ε≤1/300 →
  ∃k:ℝ,|k-c*ε^3|≤C*ε^4∧Nonempty (Cor r ε C k):=by
 obtain⟨B,hB,hC⟩:=const_asymp hr hr2 Ce
 obtain⟨N,hN⟩:∃N,N=‖vl (g1L r)‖+‖vl g0L‖:=⟨_,rfl⟩
 have hN1:‖vl (g1L r)‖≤N:=by have:=norm_nonneg (vl g0L); linarith
 have hN2:‖vl g0L‖≤N:=by have:=norm_nonneg (vl (g1L r)); linarith
 have hN0:0≤N:=(norm_nonneg _).trans hN1
 refine⟨B+10^7*N+1,by positivity,fun ε h0 h1=>?_⟩
 obtain⟨U,hU,hU',hUn⟩:=exists_inv hr hr2 h0.le h1
 have hap:∀g,U g-TT r hr ε (U g)=g:=fun g=>by
  have:=congrArg (fun A:Op=>A g) hU
  simpa using this
 have hrr:‖(r:ℂ)‖≤2:=by rw[norm_ratC,abs_of_nonneg (by exact_mod_cast (by linarith:(0:ℚ)≤ r))]; exact_mod_cast hr2
 have hε:‖(ε:ℂ)‖=ε:=by rw[Complex.norm_real,Real.norm_of_nonneg h0.le]
 have hK0:‖K0'‖≤3:=opNorm_le _ (by norm_num) fun p=>by rw[K0'_bs]; exact(norm_vl_le _).trans (by exact_mod_cast nl_k0' p)
 have hK1:‖K1‖≤12:=opNorm_le _ (by norm_num) fun p=>by rw[K1_bs]; exact(norm_vl_le _).trans (by rw[nl_k1]; norm_num)
 have hKb:∀y:L1 I3,‖(r:ℂ)•(K0' y+(ε:ℂ)•K1 y)‖≤7*‖y‖:=fun y=>by
  have a:=op_le hK0 (le_refl ‖y‖)
  have b:=op_le hK1 (le_refl ‖y‖)
  have c:‖(ε:ℂ)•K1 y‖≤1/300*(12*‖y‖):=by rw[norm_smul,hε]; exact mul_le_mul h1 b (norm_nonneg _) (by norm_num)
  rw[norm_smul]
  have d:=(norm_add_le (K0' y) ((ε:ℂ)•K1 y)).trans (add_le_add a c)
  refine(mul_le_mul hrr d (norm_nonneg _) (by norm_num)).trans ?_
  nlinarith[norm_nonneg y]
 have hTJ:∀y,TT r hr ε y=J r hr ((r:ℂ)•(K0' y+(ε:ℂ)•K1 y)):=fun y=>by rw[TT_apply,smul_add,map_add,smul_comm (r:ℂ) (ε:ℂ),map_smul _ (ε:ℂ)]; rfl
 obtain⟨x,hx⟩:∃x,x=U ((ε:ℂ)•vl (g1L r)):=⟨_,rfl⟩
 have ex:x-TT r hr ε x=(ε:ℂ)•vl (g1L r):=by rw[hx]; exact hap _
 have nx:‖x‖≤78*(ε*N):=by rw[hx]; refine op_le hUn ?_; rw[norm_smul,hε]; gcongr
 have Sx:Sm x=0:=Sm_zero hr hr2 h0.le h1 ex (by rw[map_smul,Sm_g1,smul_zero])
 obtain⟨ψ,hψ⟩:∃ψ,ψ=(r:ℂ)•(K0' x+(ε:ℂ)•K1 x)+(ε:ℂ)•((r:ℂ)•vl g0L):=⟨_,rfl⟩
 have xJ:x=J r hr ψ:=by rw[hψ,map_add,←hTJ,map_smul,g0_J,←ex]; abel
 have nψ:‖ψ‖≤1000*N*ε:=by
  rw[hψ]
  refine(norm_add_le _ _).trans ?_
  have a:=hKb x
  have b:‖(ε:ℂ)•((r:ℂ)•vl g0L)‖≤ε*(2*N):=by rw[norm_smul,norm_smul,hε]; gcongr
  have:0≤ε*N:=by positivity
  nlinarith
 obtain⟨φ,hφ⟩:∃φ,φ=U (JD r hr x):=⟨_,rfl⟩
 have eφ:φ-TT r hr ε φ=JD r hr x:=by rw[hφ]; exact hap _
 have nφ:‖φ‖≤78*(1*(78*(ε*N))):=by rw[hφ]; exact op_le hUn (op_le (norm_JD hr) nx)
 obtain⟨χ,hχ⟩:∃χ,χ=(r:ℂ)•(K0' φ+(ε:ℂ)•K1 φ)+JD r hr ψ:=⟨_,rfl⟩
 have cJ:JD r hr (J r hr ψ)=J r hr (JD r hr ψ):=by
  have:(JD r hr).comp (J r hr)=(J r hr).comp (JD r hr):=ext_bs fun p=>by simp only[ContinuousLinearMap.comp_apply,J_bs,JD,mult_bs,map_smul,smul_smul,mul_comm]
  exact congrArg (fun A:Op=>A ψ) this
 have φJ:φ=J r hr χ:=by rw[hχ,map_add,←hTJ,←cJ,←xJ,←eφ]; abel
 have nχ:‖χ‖≤100000*N*ε:=by
  rw[hχ]
  refine(norm_add_le _ _).trans ?_
  have a:=hKb φ
  have b:=op_le (norm_JD hr) nψ
  have:0≤ε*N:=by positivity
  nlinarith
 have hbd:∀{a:ℝ},a≤2*(100000*N*ε)→ a≤(B+10^7*N+1)*ε:=fun{a} h=>by
  have:0≤N*ε:=by positivity
  nlinarith
 have nψ2:2*‖ψ‖≤2*(100000*N*ε):=by
  have:0≤N*ε:=by positivity
  nlinarith
 have nχ2:2*‖χ‖≤2*(100000*N*ε):=by linarith
 have hsum:∀s:Fin 3→ℝ,∑i,al ε s i=3+ε *∑i,aR (s i):=fun s=>by simp[al,Fin.sum_univ_three]; ring
 have hrc:∀z:ℂ,((r:ℂ)*z).re=r*z.re:=fun z=>by rw[←Complex.ofReal_ratCast,Complex.re_ofReal_mul]
 have key:∀(y η:L1 I3) (l s),y=J r hr η→ 1/2 *∑i,f2 hr η l i i s +
   r*(GK (1/2) (al ε s) (f0 hr η) s l-(∑i,al ε s i)*f0 hr η l s) =
   (ev l s ((r:ℂ)•(K0' y+(ε:ℂ)•K1 y))).re-(ev l s η).re+r*(1/2*(ZZ y).re):=by
  intro y η l s hy
  rw[f2_lap,hsum]
  have h2:=re_ev_K ε l s y
  have h3:(fun m t=>(ev m t y).re)=f0 hr η:=by funext m t; rw[hy]; rfl
  rw[h3] at h2
  have h4:f0 hr η l s=(ev l s y).re:=by rw[hy]; rfl
  rw[←h4] at h2
  rw[map_smul,smul_eq_mul,hrc]
  have h5:(ev l s (K0 y+(ε:ℂ)•K1 y)).re=(ev l s (K0' y+(ε:ℂ)•K1 y)).re+1/2*(ZZ y).re:=by
   rw[K0_split,map_add,map_add,map_add,map_smul (ev l s) (1/2*ZZ y),ev_one0]
   simp only[Complex.add_re,smul_eq_mul,mul_one]
   have:(1/2*ZZ y).re=1/2*(ZZ y).re:=by
    have:(1/2:ℂ)=((1/2:ℝ):ℂ):=by push_cast; rfl
    rw[this,Complex.re_ofReal_mul]
   rw[this]; ring
  rw[h5] at h2
  linear_combination (-(r:ℝ))*h2
 obtain⟨k,hk⟩:∃k:ℝ,k = -(3*r/2)*(ZZ φ).re:=⟨_,rfl⟩
 refine⟨k,?_,⟨⟨fun l s=>1/3+f0 hr ψ l s,f1 hr ψ,f2 hr ψ,f0 hr χ,f1 hr χ,f2 hr χ,
  fun l=>Dr_add_const (f_Dr hr ψ l) _,f_Dr hr χ,fun l s=>?_,fun l i s=>hbd ((f1_le hr ψ l i s).trans nψ2),
  fun l i j s=>hbd ((f2_le hr ψ l i j s).trans nψ2),fun l s=>hbd ((f0_le hr χ l s).trans nχ2),
  fun l i s=>hbd ((f1_le hr χ l i s).trans nχ2),fun l i j s=>hbd ((f2_le hr χ l i j s).trans nχ2),fun s=>?_,fun l s=>?_,fun l s=>?_⟩⟩⟩
 ·have h:=hC ε h0.le h1 x φ ex eφ
  have h2:k-c*ε^3=((-(3*r/2:ℚ):ℂ)*ZZ φ-(c:ℂ)*(ε:ℂ)^3).re:=by
   have e1:(-(3*r/2:ℚ):ℂ)=((-(3*r/2):ℝ):ℂ):=by push_cast; rfl
   have e2:(c:ℂ)*(ε:ℂ)^3=((c*ε^3:ℝ):ℂ):=by push_cast; rfl
   rw[e1,e2,Complex.sub_re,Complex.re_ofReal_mul,Complex.ofReal_re,hk]
  rw[h2]
  refine(Complex.abs_re_le_norm _).trans (h.trans ?_)
  have:0≤(10^7*N+1)*ε^4:=by positivity
  nlinarith
 ·simp only[add_sub_cancel_left]; exact hbd ((f0_le hr ψ l s).trans nψ2)
 ·rw[Finset.sum_add_distrib]
  have:=congrArg Complex.re (ev_Sm x Sx s)
  rw[Complex.re_sum] at this
  have h2:∑l,f0 hr ψ l s=0:=by
   rw[←Complex.zero_re,←this]; refine Finset.sum_congr rfl fun l _=>?_
   rw[xJ]; rfl
  rw[h2]; simp
 ·have h:=key x ψ l s xJ
  rw[ZZ_Sm x Sx] at h
  have h3:(ev l s ψ).re=(ev l s ((r:ℂ)•(K0' x+(ε:ℂ)•K1 x))).re+ε*(r*(1/3*(1/2*((oth l).map fun i=>aR (s i)).sum-aR (s l)))):=by rw[hψ,map_add,Complex.add_re,map_smul (ev l s) (ε:ℂ),map_smul (ev l s) (r:ℂ) (vl g0L),smul_eq_mul,smul_eq_mul,Complex.re_ofReal_mul,hrc,ev_g0]
  rw[h3] at h
  rw[GK_add]
  have h4:GK (1/2) (al ε s) (fun _ _=>(1/3:ℝ)) s l-(∑i,al ε s i)*(1/3)=ε*(1/3*(1/2*((oth l).map fun i=>aR (s i)).sum-aR (s l))):=by unfold GK al; rw[Fin.sum_univ_three]; fin_cases l<;>simp[oth]<;>ring
  simp only[Complex.zero_re,mul_zero,add_zero] at h
  linear_combination h+r*h4
 ·have h:=key φ χ l s φJ
  have h3:(ev l s χ).re=(ev l s ((r:ℂ)•(K0' φ+(ε:ℂ)•K1 φ))).re+f1 hr ψ l l s:=by rw[hχ,map_add,Complex.add_re,f1_own]
  rw[h3] at h
  rw[hk]; linear_combination h
theorem currents:∃C c0:ℝ,0<C∧0<c0∧∃ε0 > 0,∀ε:ℝ,0<ε→ε≤ε0→∃cu cd:ℝ,
  c0*ε^3≤ cu∧cu≤C*ε∧c0*ε^3≤-cd∧-cd≤C*ε∧Nonempty (Cor 1 ε C cu)∧Nonempty (Cor 2 ε C cd):=by
 obtain⟨C1,hC1,h1⟩:=exists_cor (r:=1) le_rfl (by norm_num) certA.some
 obtain⟨C2,hC2,h2⟩:=exists_cor (r:=2) (by norm_num) le_rfl certB.some
 have mono:∀{r ε C C' k:ℝ},C≤C'→ 0<ε→ Cor r ε C k→ Cor r ε C' k:=fun{r ε C C' k} h h0 X=>
  have hh:C*ε≤C'*ε:=by gcongr
  {
   X with
   bW:=fun l s=>(X.bW l s).trans hh,bW1:=fun l i s=>(X.bW1 l i s).trans hh,bW2:=fun l i j s=>(X.bW2 l i j s).trans hh
   bp:=fun l s=>(X.bp l s).trans hh,bp1:=fun l i s=>(X.bp1 l i s).trans hh,bp2:=fun l i j s=>(X.bp2 l i j s).trans hh }
 refine⟨C1+C2+1,1/10000,by positivity,by norm_num,min (1/300) (1/(10000*(C1+C2+1))),by positivity,fun ε h0 hε=>?_⟩
 have e1:ε≤1/300:=hε.trans (min_le_left _ _)
 have e2:ε*(10000*(C1+C2+1))≤1:=by have:=hε.trans (min_le_right _ _); rwa [le_div_iff₀ (by positivity)] at this
 obtain⟨a,ha,⟨X⟩⟩:=h1 ε h0 e1
 obtain⟨b,hb,⟨Y⟩⟩:=h2 ε h0 e1
 have p3:0<ε^3:=by positivity
 have q1:C1*ε^4≤1/10000*ε^3:=by
  have:C1*ε≤1/10000:=by nlinarith
  calc
   C1*ε^4=(C1*ε)*ε^3:=by ring
   _≤_:=by gcongr
 have q2:C2*ε^4≤1/10000*ε^3:=by
  have:C2*ε≤1/10000:=by nlinarith
  calc
   C2*ε^4=(C2*ε)*ε^3:=by ring
   _≤_:=by gcongr
 have q3:ε^3≤ε:=by
  have:ε^2≤1:=by nlinarith
  nlinarith
 rw[abs_le] at ha hb
 push_cast at ha hb
 have q4:ε≤(C1+C2+1)*ε:=by nlinarith
 refine⟨a,b,by linarith[ha.1],by linarith[ha.2],by linarith[hb.2],by linarith[hb.1],⟨mono (C:=C1) (by linarith) h0 ?_⟩,⟨mono (C:=C2) (by linarith) h0 ?_⟩⟩
 ·simpa using X
 ·simpa using Y
end FV
end
section
namespace FV
structure Vf (v v1 v2 v3:ℝ→ℝ):Prop where
 d1:∀t,HasDerivAt v (v1 t) t
 d2:∀t,HasDerivAt v1 (v2 t) t
 d3:∀t,HasDerivAt v2 (v3 t) t
 ct:Continuous v3
lemma cd2 {f f1 f2:ℝ→ℝ} (h1:∀t,HasDerivAt f (f1 t) t) (h2:∀t,HasDerivAt f1 (f2 t) t) (hc:Continuous f2):ContDiff ℝ 2 f:=by
 have e1:deriv f=f1:=funext fun t=>(h1 t).deriv
 have e2:deriv f1=f2:=funext fun t=>(h2 t).deriv
 rw[show(2:WithTop ℕ∞)=1+1 from rfl,contDiff_succ_iff_deriv]
 refine⟨fun t=>(h1 t).differentiableAt,by simp,?_⟩
 rw[e1,contDiff_one_iff_deriv,e2]
 exact⟨fun t=>(h2 t).differentiableAt,hc⟩
lemma HasGL.un' {f:Cf→ℝ} {X g l} (h:HasGL f X g l) {φ φ1 φ2:ℝ→ℝ} (h1:∀t,HasDerivAt φ (φ1 t) t)
  (h2:∀t,HasDerivAt φ1 (φ2 t) t) (hc:Continuous φ2) :
  HasGL (fun Y=>φ (f Y)) X (φ1 (f X)•g) (φ1 (f X)*l+1/2*φ2 (f X)*ip g g):=
 h.un (cd2 h1 h2 hc).contDiffAt (.of_forall h1) (h2 _)
noncomputable def Av (i:Fin 3) (F:(Fin 3→ℝ)→(Fin 3→ℝ)→ℝ) (s h:Fin 3→ℝ):ℝ:=
 1/2*((oth i).map fun j=>F (cp s i j) (cp h i j)).sum
noncomputable def Ps (W p:Fin 3→(Fin 3→ℝ)→ℝ) (lm:ℝ) (v u:ℝ→ℝ) (s h:Fin 3→ℝ):ℝ:=
 ∑l,(W l s*(lm*s l+v (h l))+p l s*(lm+u (h l)))
lemma kill_id (W p:Fin 3→(Fin 3→ℝ)→ℝ) (lm:ℝ) (v u:ℝ→ℝ) (A:Fin 3→ℝ) (s h:Fin 3→ℝ) :
  ∑i,A i*(Av i (Ps W p lm v u) s h-Ps W p lm v u s h) =
   ∑l,((GK (1/2) A W s l-(∑i,A i)*W l s)*(lm*s l+v (h l)) +
    (GK (1/2) A p s l-(∑i,A i)*p l s)*(lm+u (h l))):=by
 have e:∀(t:Fin 3→ℝ) (i j:Fin 3),cp t i j i=t j:=fun t i j=>by simp[cp]
 have e':∀(t:Fin 3→ℝ) (i j k:Fin 3),k≠i→ cp t i j k=t k:=fun t i j k h=>by simp[cp,h]
 simp only[Fin.sum_univ_three,Av,Ps,GK,oth,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
 rw[e s 0,e s 1,e s 0,e s 2,e s 1,e s 2,e h 0,e h 1,e h 0,e h 2,e h 1,e h 2]
 simp only[e' s 0 1 1 (by decide),e' s 0 1 2 (by decide),e' s 0 2 1 (by decide),e' s 0 2 2 (by decide),e' s 1 0 0 (by decide),e' s 1 0 2 (by decide),
  e' s 1 2 0 (by decide),e' s 1 2 2 (by decide),e' s 2 0 0 (by decide),e' s 2 0 1 (by decide),e' s 2 1 0 (by decide),e' s 2 1 1 (by decide),
  e' h 0 1 1 (by decide),e' h 0 1 2 (by decide),e' h 0 2 1 (by decide),e' h 0 2 2 (by decide),e' h 1 0 0 (by decide),e' h 1 0 2 (by decide),
  e' h 1 2 0 (by decide),e' h 1 2 2 (by decide),e' h 2 0 0 (by decide),e' h 2 0 1 (by decide),e' h 2 1 0 (by decide),e' h 2 1 1 (by decide)]
 ring
structure Crd (L θ:ℝ) (S H:Fin 3→ Cf→ℝ) (X:Cf) (gs gh:Fin 3→ Cf) (m:Fin 3→ℝ):Prop where
 hS:∀i,HasGL (S i) X (gs i) 0
 hH:∀i,HasGL (H i) X (gh i) (-(m i*θ*(L-θ*H i X)/2))
 ss:∀i,ip (gs i) (gs i)=m i
 sh:∀i,ip (gs i) (gh i)=m i*(L-θ*H i X)
 hh:∀i,ip (gh i) (gh i)=m i*(1+(L-θ*H i X)^2)
 ss':∀i j,i≠j→ ip (gs i) (gs j)=0
 sh':∀i j,i≠j→ ip (gs i) (gh j)=0
 hh':∀i j,i≠j→ ip (gh i) (gh j)=0
noncomputable def gPs (L θ:ℝ) (S H:Fin 3→ Cf→ℝ) (X:Cf) (gs gh:Fin 3→ Cf) (W p:Fin 3→(Fin 3→ℝ)→ℝ) (W1 p1:Fin 3→ Fin 3→(Fin 3→ℝ)→ℝ)
 (lm:ℝ) (v v1 v2:ℝ→ℝ):Cf:=∑l,((W l (fun i=>S i X))•(lm•gs l+v1 (H l X)•gh l)+(lm*S l X+v (H l X))•(∑i,W1 l i (fun i=>S i X)•gs i)
  + ((p l (fun i=>S i X))•(((L-θ*H l X)*v2 (H l X)-θ*v1 (H l X))•gh l)+(lm+(L-θ*H l X)*v1 (H l X))•(∑i,p1 l i (fun i=>S i X)•gs i)))
section
variable{L θ:ℝ} {S H:Fin 3→ Cf→ℝ} {X:Cf} {gs gh:Fin 3→ Cf} {m:Fin 3→ℝ} (cr:Crd L θ S H X gs gh m)
include cr
lemma lapS {f f1 f2} (hf:Dr f f1 f2):HasGL (fun Y=>f fun i=>S i Y) X (∑i,f1 i (fun i=>S i X)•gs i)
  (1/2 *∑i,f2 i i (fun i=>S i X)*m i):=by
 have h:=HasGL.chain cr.hS (hf.at fun i=>S i X)
 have e:∀i j,f2 i j (fun i=>S i X)*ip (gs i) (gs j)=if i=j then f2 i i (fun i=>S i X)*m i else 0:=fun i j=>by
  split_ifs with hij
  ·subst hij; rw[cr.ss]
  ·rw[cr.ss' i j hij,mul_zero]
 simp only[e,Finset.sum_ite_eq,Finset.mem_univ,if_true,mul_zero,Finset.sum_const_zero,zero_add] at h
 exact h
lemma lapPs {W p:Fin 3→(Fin 3→ℝ)→ℝ} {W1 p1:Fin 3→ Fin 3→(Fin 3→ℝ)→ℝ} {W2 p2:Fin 3→ Fin 3→ Fin 3→(Fin 3→ℝ)→ℝ} (hW:∀l,Dr (W l) (W1 l) (W2 l)) (hp:∀l,Dr (p l) (p1 l) (p2 l))
  {v v1 v2 v3:ℝ→ℝ} (hv:Vf v v1 v2 v3) (lm:ℝ) :
  HasGL (fun Y=>Ps W p lm v (fun t=>(L-θ*t)*v1 t) (fun i=>S i Y) (fun i=>H i Y)) X (gPs L θ S H X gs gh W p W1 p1 lm v v1 v2)
   (∑l,(W l (fun i=>S i X)*(v1 (H l X)*(-(m l*θ*(L-θ*H l X)/2))+1/2*v2 (H l X)*(m l*(1+(L-θ*H l X)^2)))
    + (lm*S l X+v (H l X))*(1/2 *∑i,W2 l i i (fun i=>S i X)*m i)
    + W1 l l (fun i=>S i X)*(lm*m l+v1 (H l X)*(m l*(L-θ*H l X)))
    + (p l (fun i=>S i X)*(((L-θ*H l X)*v2 (H l X)-θ*v1 (H l X))*(-(m l*θ*(L-θ*H l X)/2)) +
     1/2*((L-θ*H l X)*v3 (H l X)-2*θ*v2 (H l X))*(m l*(1+(L-θ*H l X)^2)))
    + (lm+(L-θ*H l X)*v1 (H l X))*(1/2 *∑i,p2 l i i (fun i=>S i X)*m i)
    + p1 l l (fun i=>S i X)*(((L-θ*H l X)*v2 (H l X)-θ*v1 (H l X))*(m l*(L-θ*H l X)))))):=by
 have hu1:∀t,HasDerivAt (fun t=>(L-θ*t)*v1 t) ((L-θ*t)*v2 t-θ*v1 t) t:=fun t=>by exact((((hasDerivAt_id' t).const_mul θ).const_sub L).fun_mul (hv.d2 t)).congr_deriv (by ring)
 have hu2:∀t,HasDerivAt (fun t=>(L-θ*t)*v2 t-θ*v1 t) ((L-θ*t)*v3 t-2*θ*v2 t) t:=fun t=>by exact((((hasDerivAt_id' t).const_mul θ).const_sub L).fun_mul (hv.d3 t)).fun_sub ((hv.d2 t).const_mul θ) |>.congr_deriv (by ring)
 have cv2:Continuous v2:=continuous_iff_continuousAt.2 fun t=>(hv.d3 t).continuousAt
 have hu3:Continuous fun t=>(L-θ*t)*v3 t-2*θ*v2 t:=by have:=hv.ct; fun_prop
 have cross:∀(a:Fin 3→ℝ) (b c:ℝ) (l:Fin 3),ip (∑i,a i•gs i) (b•gs l+c•gh l)=a l*(b*m l+c*(m l*(L-θ*H l X))):=by
  intro a b c l
  rw[ip_sum_left,Finset.sum_eq_single l]
  ·rw[ip_smul_left,ip_add_right,ip_smul_right,ip_smul_right,cr.ss,cr.sh]
  ·intro i _ hi; rw[ip_smul_left,ip_add_right,ip_smul_right,ip_smul_right,cr.ss' i l hi,cr.sh' i l hi]; ring
  ·simp
 refine HasGL.sum Finset.univ fun l _=>?_
 ·have a1:=(lapS cr (hW l)).mul (((cr.hS l).cmul lm).add ((cr.hH l).un' hv.d1 hv.d2 cv2))
  have a2:=(lapS cr (hp l)).mul ((HasGL.const lm X).add ((cr.hH l).un' hu1 hu2 hu3))
  have a3:=a1.add a2
  rw[cross,zero_add ((_:ℝ)•gh l)] at a3
  have c2:=cross (fun i=>p1 l i fun i=>S i X) 0 ((L-θ*H l X)*v2 (H l X)-θ*v1 (H l X)) l
  rw[zero_smul,zero_add] at c2
  rw[c2,cr.hh] at a3
  convert a3 using 1
  ring
end
end FV
end
section
namespace FV
lemma bmul {a b A B:ℝ} (ha:|a|≤A) (hb:|b|≤B):|a*b|≤A*B:=by rw[abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
lemma badd {a b A B:ℝ} (ha:|a|≤A) (hb:|b|≤B):|a+b|≤A+B:=(abs_add_le _ _).trans (add_le_add ha hb)
lemma bsub {a b A B:ℝ} (ha:|a|≤A) (hb:|b|≤B):|a-b|≤A+B:=by rw[sub_eq_add_neg]; exact badd ha (by rwa [abs_neg])
lemma bsum3 {a:Fin 3→ℝ} {A:ℝ} (h:∀i,|a i|≤A):|∑i,a i|≤3*A:=by rw[Fin.sum_univ_three]; have:=badd (badd (h 0) (h 1)) (h 2); linarith
lemma Dr.unique {f f1 f2 f1' f2'} (h:Dr f f1 f2) (h':Dr f f1' f2'):(∀i s,f1 i s=f1' i s)∧∀i j s,f2 i j s=f2' i j s:=by
 have pj1:∀(c:Fin 3→ℝ) i,(∑k,c k•pj k) (Pi.single i 1)=c i:=fun c i=>by simp[pj,Pi.single_apply]
 have e:∀i s,f1 i s=f1' i s:=fun i s=>by rw[←pj1 (fun i=>f1 i s) i,←pj1 (fun i=>f1' i s) i,(h.d1 s).unique (h'.d1 s)]
 refine⟨e,fun i j s=>?_⟩
 have h3:=h'.d2 i s
 rw[show f1' i=f1 i from funext fun s=>(e i s).symm] at h3
 rw[←pj1 (fun j=>f2 i j s) j,←pj1 (fun j=>f2' i j s) j,(h.d2 i s).unique h3]
lemma Dr.sum {f:Fin 3→(Fin 3→ℝ)→ℝ} {f1:Fin 3→ Fin 3→(Fin 3→ℝ)→ℝ} {f2:Fin 3→ Fin 3→ Fin 3→(Fin 3→ℝ)→ℝ} (h:∀l,Dr (f l) (f1 l) (f2 l)) :
  Dr (fun s=>∑l,f l s) (fun i s=>∑l,f1 l i s) (fun i j s=>∑l,f2 l i j s):=by
 refine⟨fun s=>?_,fun i s=>?_,fun i j=>continuous_finset_sum _ fun l _=>(h l).ct i j⟩
 ·refine(HasFDerivAt.fun_sum fun l _=>(h l).d1 s).congr_fderiv ?_
  rw[Finset.sum_comm]; exact Finset.sum_congr rfl fun i _=>by rw[Finset.sum_smul]
 ·refine(HasFDerivAt.fun_sum fun l _=>(h l).d2 i s).congr_fderiv ?_
  rw[Finset.sum_comm]; exact Finset.sum_congr rfl fun i _=>by rw[Finset.sum_smul]
lemma Dr_const (c:ℝ):Dr (fun _=>c) (fun _ _=>0) (fun _ _ _=>0):=
 ⟨fun s=>by simpa using hasFDerivAt_const c s,fun i s=>by simpa using hasFDerivAt_const (0:ℝ) s,fun _ _=>continuous_const⟩
namespace Cor
variable{r ε C c:ℝ} (K:Cor r ε C c)
lemma sW1 (i s):∑l,K.W1 l i s=0:=by
 have h:=Dr.sum K.hW
 rw[show(fun s=>∑l,K.W l s)=fun _=>1 from funext K.sW] at h
 exact(h.unique (Dr_const 1)).1 i s
lemma sW2 (i j s):∑l,K.W2 l i j s=0:=by
 have h:=Dr.sum K.hW
 rw[show(fun s=>∑l,K.W l s)=fun _=>1 from funext K.sW] at h
 exact(h.unique (Dr_const 1)).2 i j s
end Cor
section
variable{L θ:ℝ} {S H:Fin 3→ Cf→ℝ} {X:Cf} {gs gh:Fin 3→ Cf} {m:Fin 3→ℝ} (cr:Crd L θ S H X gs gh m)
include cr
theorem rate_drift {r ε C c:ℝ} (K:Cor r ε C c) (hC:C*ε≤1/3) (h0C:0≤C*ε) {v v1 v2 v3:ℝ→ℝ} (hv:Vf v v1 v2 v3) (lm:ℝ)
  {κ B1 B2 B3 Λ Sp:ℝ} (hκ:κ≤1) (hθ0:0≤θ) (hθ:θ≤κ) (hm:∀i,|m i-1|≤κ) (hχ:∀i,|L-θ*H i X|≤1)
  (h1:∀i,|v1 (H i X)|≤B1) (h2:∀i,|v2 (H i X)|≤B2) (h3:∀i,|v3 (H i X)|≤B3) (hL:|lm|≤Λ)
  (hSp:∀i j,|(lm*S i X+v (H i X))-(lm*S j X+v (H j X))|≤Sp) :
  ∃l,HasGL (fun Y=>Ps K.W K.p lm v (fun t=>(L-θ*t)*v1 t) (fun i=>S i Y) (fun i=>H i Y)) X (gPs L θ S H X gs gh K.W K.p K.W1 K.p1 lm v v1 v2) l ∧
   |l+r *∑i,al ε (fun i=>S i X) i*(Av i (Ps K.W K.p lm v (fun t=>(L-θ*t)*v1 t)) (fun i=>S i X) (fun i=>H i X) -
     Ps K.W K.p lm v (fun t=>(L-θ*t)*v1 t) (fun i=>S i X) (fun i=>H i X))
    - (∑l,K.W l (fun i=>S i X)*(1/2*v2 (H l X)*(1+(L-θ*H l X)^2))-c/3 *∑l,(lm+(L-θ*H l X)*v1 (H l X)))|
   ≤ 40*κ*(B1+B2+Λ+Sp)+40*(C*ε)*(B2+B3):=by
 refine⟨_,lapPs cr K.hW K.hp hv lm,?_⟩
 rw[kill_id]
 have e1:=fun l=>K.e1 l fun i=>S i X
 have e2:=fun l=>K.e2 l fun i=>S i X
 have s2:=fun i=>K.sW2 i i fun i=>S i X
 have bW:=fun l=>K.bW l fun i=>S i X
 have bW1:=fun l i=>K.bW1 l i fun i=>S i X
 have bW2:=fun l i j=>K.bW2 l i j fun i=>S i X
 have bp:=fun l=>K.bp l fun i=>S i X
 have bp1:=fun l i=>K.bp1 l i fun i=>S i X
 have bp2:=fun l i j=>K.bp2 l i j fun i=>S i X
 generalize (fun i=>S i X)=s at *
 generalize C*ε=e at *
 have hκ0:0≤κ:=hθ0.trans hθ
 have B10:0≤B1:=(abs_nonneg _).trans (h1 0)
 have B20:0≤B2:=(abs_nonneg _).trans (h2 0)
 have B30:0≤B3:=(abs_nonneg _).trans (h3 0)
 have L0:0≤Λ:=(abs_nonneg _).trans hL
 have S0:0≤Sp:=(abs_nonneg _).trans (hSp 0 0)
 set f0:=lm*S 0 X+v (H 0 X)
 have key:(∑l,(K.W l s*(v1 (H l X)*(-(m l*θ*(L-θ*H l X)/2))+1/2*v2 (H l X)*(m l*(1+(L-θ*H l X)^2)))
    + (lm*S l X+v (H l X))*(1/2 *∑i,K.W2 l i i s*m i)
    + K.W1 l l s*(lm*m l+v1 (H l X)*(m l*(L-θ*H l X)))
    + (K.p l s*(((L-θ*H l X)*v2 (H l X)-θ*v1 (H l X))*(-(m l*θ*(L-θ*H l X)/2)) +
     1/2*((L-θ*H l X)*v3 (H l X)-2*θ*v2 (H l X))*(m l*(1+(L-θ*H l X)^2)))
    + (lm+(L-θ*H l X)*v1 (H l X))*(1/2 *∑i,K.p2 l i i s*m i)
    + K.p1 l l s*(((L-θ*H l X)*v2 (H l X)-θ*v1 (H l X))*(m l*(L-θ*H l X))))))
   + r*(∑l,((GK (1/2) (al ε s) K.W s l-(∑i,al ε s i)*K.W l s)*(lm*S l X+v (H l X)) +
    (GK (1/2) (al ε s) K.p s l-(∑i,al ε s i)*K.p l s)*(lm+(L-θ*H l X)*v1 (H l X))))
   - (∑l,K.W l s*(1/2*v2 (H l X)*(1+(L-θ*H l X)^2))-c/3 *∑l,(lm+(L-θ*H l X)*v1 (H l X)))
   =∑l,((K.W l s*(v1 (H l X)*(-(m l*θ*(L-θ*H l X)/2))+1/2*v2 (H l X)*((m l-1)*(1+(L-θ*H l X)^2)))
    + ((lm*S l X+v (H l X))-f0)*(1/2 *∑i,K.W2 l i i s*(m i-1))
    + K.W1 l l s*((m l-1)*(lm+v1 (H l X)*(L-θ*H l X))))
    + (K.p l s*(((L-θ*H l X)*v2 (H l X)-θ*v1 (H l X))*(-(m l*θ*(L-θ*H l X)/2)) +
     1/2*((L-θ*H l X)*v3 (H l X)-2*θ*v2 (H l X))*(m l*(1+(L-θ*H l X)^2)))
    + (lm+(L-θ*H l X)*v1 (H l X))*(1/2 *∑i,K.p2 l i i s*(m i-1))
    + K.p1 l l s*(((L-θ*H l X)*v2 (H l X)-θ*v1 (H l X))*(m l*(L-θ*H l X))))):=by
  simp only[Fin.sum_univ_three] at e1 e2 s2 ⊢
  linear_combination (lm*S 0 X+v (H 0 X))*e1 0+(lm*S 1 X+v (H 1 X))*e1 1+(lm*S 2 X+v (H 2 X))*e1 2 +
   (lm+(L-θ*H 0 X)*v1 (H 0 X))*e2 0+(lm+(L-θ*H 1 X)*v1 (H 1 X))*e2 1+(lm+(L-θ*H 2 X)*v1 (H 2 X))*e2 2
   + 1/2*f0*((m 0-1)*s2 0+(m 1-1)*s2 1+(m 2-1)*s2 2)
 rw[key]
 have hW1:∀l,|K.W l s|≤1:=fun l=>by have:=bW l; rw[abs_le] at this ⊢; constructor<;>linarith[this.1,this.2]
 have hm2:∀i,|m i|≤2:=fun i=>by have:=hm i; rw[abs_le] at this ⊢; constructor<;>linarith[this.1,this.2]
 have hθa:|θ|≤κ:=by rwa [abs_of_nonneg hθ0]
 have hq:∀i,|1+(L-θ*H i X)^2|≤2:=fun i=>by
  have:=bmul (hχ i) (hχ i); rw[←pow_two] at this
  have:=badd (abs_one.le) this; linarith
 have half:|(1/2:ℝ)|≤1/2:=by norm_num
 have hn:∀i,|-(m i*θ*(L-θ*H i X)/2)|≤κ:=fun i=>by
  rw[abs_neg,div_eq_mul_inv]
  have:=bmul (bmul (bmul (hm2 i) hθa) (hχ i)) (show |(2:ℝ)⁻¹|≤1/2 by norm_num); linarith
 refine(bsum3 (A:=1*(B1*κ+1/2*B2*(κ*2))+Sp*(1/2*(3*(e*κ)))+e*(κ*(Λ+B1*1)) +
  (e*((1*B2+κ*B1)*κ+1/2*(1*B3+2*κ*B2)*(2*2))+(Λ+1*B1)*(1/2*(3*(e*κ)))+e*((1*B2+κ*B1)*(2*1)))) fun l=>?_).trans ?_
 ·refine badd (badd (badd (bmul (hW1 l) (badd (bmul (h1 l) (hn l)) (bmul (bmul half (h2 l)) (bmul (hm l) (hq l))))) (bmul (hSp l 0) (bmul half (bsum3 fun i=>bmul (bW2 l i i) (hm i)))))
   (bmul (bW1 l l) (bmul (hm l) (badd hL (bmul (h1 l) (hχ l)))))) (badd (badd (bmul (bp l) (badd (bmul (bsub (bmul (hχ l) (h2 l)) (bmul hθa (h1 l))) (hn l))
   (bmul (bmul half (bsub (bmul (hχ l) (h3 l)) (bmul (bmul (by norm_num) hθa) (h2 l)))) (bmul (hm2 l) (hq l))))) (bmul (badd hL (bmul (hχ l) (h1 l))) (bmul half (bsum3 fun i=>bmul (bp2 l i i) (hm i)))))
   (bmul (bp1 l l) (bmul (bsub (bmul (hχ l) (h2 l)) (bmul hθa (h1 l))) (bmul (hm2 l) (hχ l)))))
 ·have k1:e*κ≤κ:=by nlinarith
  have k2:κ*κ≤κ:=by nlinarith
  have k3:e*κ*κ≤κ:=by nlinarith[mul_nonneg h0C hκ0]
  have t1:e*κ*Sp≤κ*Sp:=mul_le_mul_of_nonneg_right k1 S0
  have t2:e*κ*Λ≤κ*Λ:=mul_le_mul_of_nonneg_right k1 L0
  have t3:e*κ*B1≤κ*B1:=mul_le_mul_of_nonneg_right k1 B10
  have t4:e*κ*B2≤κ*B2:=mul_le_mul_of_nonneg_right k1 B20
  have t5:e*κ*κ*B1≤κ*B1:=mul_le_mul_of_nonneg_right k3 B10
  have u1:=mul_nonneg hκ0 S0
  have u2:=mul_nonneg hκ0 L0
  have u3:=mul_nonneg hκ0 B10
  have u4:=mul_nonneg hκ0 B20
  have u5:=mul_nonneg h0C B20
  have u6:=mul_nonneg h0C B30
  ring_nf at t1 t2 t3 t4 t5 u1 u2 u3 u4 u5 u6 ⊢
  linarith
end
end FV
end
section
namespace FV
noncomputable def sg (t:ℝ):ℝ:=(1+Real.exp t)⁻¹
lemma sg_pos (t:ℝ):0<sg t:=by unfold sg; positivity
lemma sg_lt (t:ℝ):sg t<1:=by unfold sg; exact inv_lt_one_of_one_lt₀ (by linarith[Real.exp_pos t])
lemma sg_d1 (t:ℝ):HasDerivAt sg (-(sg t*(1-sg t))) t:=by
 have h:=((Real.hasDerivAt_exp t).const_add 1).inv (by positivity)
 refine h.congr_deriv ?_
 unfold sg; have:=Real.exp_pos t; field_simp; ring
lemma sg_d2 (t:ℝ):HasDerivAt (fun t=>-(sg t*(1-sg t))) (sg t*(1-sg t)*(1-2*sg t)) t:=by
 refine((sg_d1 t).fun_mul ((sg_d1 t).const_sub 1)).fun_neg.congr_deriv ?_
 ring
lemma sg_cont:Continuous sg:=continuous_iff_continuousAt.2 fun t=>(sg_d1 t).continuousAt
lemma sg_anti:Antitone sg:=fun a b h=>by unfold sg; exact inv_anti₀ (by positivity) (by gcongr)
noncomputable def MM (t:ℝ):ℝ:=sg t*(1-sg t)
lemma MM_pos (t:ℝ):0<MM t:=mul_pos (sg_pos t) (by linarith[sg_lt t])
def Hu (h:Fin 3→ℝ) (t:ℝ):Prop:=(∃a,h a≤ t)∧∃b,t≤ h b
lemma Hu.mem (h:Fin 3→ℝ) (i):Hu h (h i):=⟨⟨i,le_rfl⟩,⟨i,le_rfl⟩⟩
noncomputable def hb (h:Fin 3→ℝ):ℝ:=(∑i,h i)/3
lemma Hu.avg {h k:Fin 3→ℝ} (hk:∀i,Hu h (k i)):Hu h (hb k):=by
 have e:hb k=(k 0+k 1+k 2)/3:=by simp[hb,Fin.sum_univ_three]
 constructor
 ·by_contra hc; push Not at hc
  have:∀i,hb k<k i:=fun i=>by obtain⟨a,ha⟩:=(hk i).1; exact(hc a).trans_le ha
  have a0:=this 0; have a1:=this 1; have a2:=this 2; linarith
 ·by_contra hc; push Not at hc
  have:∀i,k i<hb k:=fun i=>by obtain⟨a,ha⟩:=(hk i).2; exact ha.trans_lt (hc a)
  have a0:=this 0; have a1:=this 1; have a2:=this 2; linarith
lemma Hu.dev {h:Fin 3→ℝ} {dv:ℝ} (hd:∀i j,|sg (h i)-sg (h j)|≤ dv) {t t':ℝ} (ht:Hu h t) (ht':Hu h t'):|sg t-sg t'|≤ dv:=by
 obtain⟨⟨a,ha⟩,⟨b,hb⟩⟩:=ht
 obtain⟨⟨a',ha'⟩,⟨b',hb'⟩⟩:=ht'
 have h1:=sg_anti ha; have h2:=sg_anti hb; have h3:=sg_anti ha'; have h4:=sg_anti hb'
 have h5:=(abs_le.1 (hd a b')).2; have h6:=(abs_le.1 (hd b a')).1
 rw[abs_le]; constructor<;>linarith
lemma cp_same (t:Fin 3→ℝ) (i j:Fin 3):cp t i j i=t j:=by simp[cp]
lemma cp_ne (t:Fin 3→ℝ) (i j k:Fin 3) (h:k≠i):cp t i j k=t k:=by simp[cp,h]
lemma cp_val (t:Fin 3→ℝ) (i j k:Fin 3):∃m,cp t i j k=t m:=by
 by_cases h:k=i
 ·exact⟨j,by rw[h,cp_same]⟩
 ·exact⟨k,cp_ne t i j k h⟩
lemma cp_val2 (t t':Fin 3→ℝ) (i j k:Fin 3):∃m,cp t i j k=t m∧cp t' i j k=t' m:=by
 by_cases h:k=i
 ·exact⟨j,by rw[h,cp_same],by rw[h,cp_same]⟩
 ·exact⟨k,cp_ne t i j k h,cp_ne t' i j k h⟩
lemma Av_eq (i:Fin 3) (F:(Fin 3→ℝ)→(Fin 3→ℝ)→ℝ) (s h):∃j k,oth i=[j,k]∧Av i F s h=1/2*(F (cp s i j) (cp h i j)+F (cp s i k) (cp h i k)):=by fin_cases i<;>exact⟨_,_,rfl,by simp[Av,oth]⟩
lemma Av_le {i:Fin 3} {F:(Fin 3→ℝ)→(Fin 3→ℝ)→ℝ} {s h} {A:ℝ} (hF:∀j,|F (cp s i j) (cp h i j)|≤A):|Av i F s h|≤A:=by
 obtain⟨j,k,-,e⟩:=Av_eq i F s h
 rw[e]
 have:=bmul (show |(1/2:ℝ)|≤1/2 by norm_num) (badd (hF j) (hF k)); linarith
noncomputable def dA (f:Fin 3→ℝ) (i:Fin 3):ℝ:=1/2*((oth i).map f).sum-f i
lemma dA_le {f:Fin 3→ℝ} {Sp:ℝ} (hS:∀i j,|f i-f j|≤Sp) (i):|dA f i|≤Sp:=by
 have:∃j k,dA f i=1/2*((f j-f i)+(f k-f i)):=by
  obtain⟨j,k,e⟩:∃j k,oth i=[j,k]:=by fin_cases i<;>exact⟨_,_,rfl⟩
  exact⟨j,k,by simp[dA,e]; ring⟩
 obtain⟨j,k,e⟩:=this
 rw[e]; have:=bmul (show |(1/2:ℝ)|≤1/2 by norm_num) (badd (hS j i) (hS k i)); linarith
section
variable{r ε C c:ℝ} (K:Cor r ε C c) {lm:ℝ} {v u:ℝ→ℝ} {s h:Fin 3→ℝ} {Sp U:ℝ}
 (hS:∀i j,|(lm*s i+v (h i))-(lm*s j+v (h j))|≤Sp) (hU:∀i,|lm+u (h i)|≤U)
include hS hU
lemma Ps_near:|Ps K.W K.p lm v u s h-1/3 *∑l,(lm*s l+v (h l))|≤3*(C*ε)*(Sp+U):=by
 have key:Ps K.W K.p lm v u s h-1/3 *∑l,(lm*s l+v (h l)) =
   ∑l,((K.W l s-1/3)*((lm*s l+v (h l))-(lm*s 0+v (h 0)))+K.p l s*(lm+u (h l))):=by
  have:=K.sW s
  unfold Ps; simp only[Fin.sum_univ_three] at this ⊢
  linear_combination (lm*s 0+v (h 0))*this
 rw[key]
 have:=bsum3 fun l=>badd (bmul (K.bW l s) (hS l 0)) (bmul (K.bp l s) (hU l))
 linarith
lemma hS_cp (i j:Fin 3):(∀a b,|(lm*cp s i j a+v (cp h i j a))-(lm*cp s i j b+v (cp h i j b))|≤Sp)∧∀a,|lm+u (cp h i j a)|≤U:=by
 refine⟨fun a b=>?_,fun a=>?_⟩
 ·obtain⟨m,e1,e2⟩:=cp_val2 s h i j a
  obtain⟨m',e1',e2'⟩:=cp_val2 s h i j b
  rw[e1,e2,e1',e2']; exact hS _ _
 ·obtain⟨m,e2⟩:=cp_val h i j a
  rw[e2]; exact hU _
lemma dPs (i:Fin 3):|Av i (Ps K.W K.p lm v u) s h-Ps K.W K.p lm v u s h-1/3*dA (fun l=>lm*s l+v (h l)) i|≤6*(C*ε)*(Sp+U):=by
 have a0:=Ps_near K hS hU
 have a1:∀j,|Ps K.W K.p lm v u (cp s i j) (cp h i j)-1/3 *∑l,(lm*cp s i j l+v (cp h i j l))|≤3*(C*ε)*(Sp+U):=fun j=>
  Ps_near K (hS_cp hS hU i j).1 (hS_cp hS hU i j).2
 have a2:=Av_le (i:=i) (F:=fun s h=>Ps K.W K.p lm v u s h-1/3 *∑l,(lm*s l+v (h l))) (s:=s) (h:=h) a1
 have e:Av i (Ps K.W K.p lm v u) s h-Ps K.W K.p lm v u s h-1/3*dA (fun l=>lm*s l+v (h l)) i =
   Av i (fun s h=>Ps K.W K.p lm v u s h-1/3 *∑l,(lm*s l+v (h l))) s h-(Ps K.W K.p lm v u s h-1/3 *∑l,(lm*s l+v (h l))):=by
  fin_cases i<;>simp[Av,oth,dA,Fin.sum_univ_three,cp]<;>ring
 rw[e]; have:=bsub a2 a0; linarith
lemma dPs_le (hC:C*ε≤1/3) (i:Fin 3):|Av i (Ps K.W K.p lm v u) s h-Ps K.W K.p lm v u s h|≤3*(Sp+U):=by
 have a:=dPs K hS hU i
 have b:=dA_le (f:=fun l=>lm*s l+v (h l)) hS i
 have c:=badd a (bmul (show |(1/3:ℝ)|≤1/3 by norm_num) b)
 rw[sub_add_cancel] at c
 have S0:=(abs_nonneg _).trans (hS 0 0)
 have U0:=(abs_nonneg _).trans (hU 0)
 nlinarith
lemma Ps_diff {r' c':ℝ} (K':Cor r' ε C c'):|Ps K'.W K'.p lm v u s h-Ps K.W K.p lm v u s h|≤6*(C*ε)*(Sp+U):=by
 have a:=bsub (Ps_near K' hS hU) (Ps_near K hS hU)
 rw[sub_sub_sub_cancel_right] at a; linarith
end
end FV
end
section
namespace FV
noncomputable def GG (t:Fin 3→ℝ):ℝ:=(∑i,Real.exp (t i)) *∑i,Real.exp (-t i)
noncomputable def YY (k:ℝ) (t:Fin 3→ℝ):ℝ:=Real.exp (k*Real.log (GG t))
lemma GG_pos (t:Fin 3→ℝ):0<GG t:=by unfold GG; simp only[Fin.sum_univ_three]; positivity
lemma YY_pos (k) (t:Fin 3→ℝ):0<YY k t:=Real.exp_pos _
lemma GG_ge (t:Fin 3→ℝ) (i j:Fin 3):Real.exp (t i-t j)≤GG t:=by
 unfold GG
 rw[sub_eq_add_neg,Real.exp_add]
 refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (Finset.sum_nonneg fun _ _=>(Real.exp_pos _).le)
 ·exact Finset.single_le_sum (f:=fun i=>Real.exp (t i)) (fun _ _=>(Real.exp_pos _).le) (Finset.mem_univ i)
 ·exact Finset.single_le_sum (f:=fun i=>Real.exp (-t i)) (fun _ _=>(Real.exp_pos _).le) (Finset.mem_univ j)
lemma YY_ge {k:ℝ} (hk:0≤ k) (t:Fin 3→ℝ) (i j:Fin 3):Real.exp (k * |t i-t j|)≤YY k t:=by
 unfold YY
 refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hk)
 rw[Real.le_log_iff_exp_le (GG_pos t)]
 rcases abs_cases (t i-t j) with⟨h,_⟩ | ⟨h,_⟩
 all_goals rw[h]
 ·exact GG_ge t i j
 ·rw[neg_sub]; exact GG_ge t j i
lemma one_le_YY {k:ℝ} (hk:0≤ k) (t:Fin 3→ℝ):1≤YY k t:=by have:=YY_ge hk t 0 0; rwa [sub_self,abs_zero,mul_zero,Real.exp_zero] at this
lemma GG_cp (t:Fin 3→ℝ) (i j:Fin 3):GG (cp t i j)≤4*GG t:=by
 have h:∀f:ℝ→ℝ,(∀x,0≤ f x)→∑k,f (cp t i j k)≤2 *∑k,f (t k):=fun f hf=>by
  have a:∑k,f (cp t i j k)≤∑k,f (t k)+f (t j):=by
   have:∀k,f (cp t i j k)≤ f (t k)+if k=i then f (t j) else 0:=fun k=>by
    by_cases hk:k=i
    ·rw[hk,cp_same]; simp[hf]
    ·rw[cp_ne _ _ _ _ hk]; simp[hk]
   refine(Finset.sum_le_sum fun k _=>this k).trans ?_
   rw[Finset.sum_add_distrib]; simp
  have b:=Finset.single_le_sum (f:=fun k=>f (t k)) (fun _ _=>hf _) (Finset.mem_univ j)
  linarith
 unfold GG
 have h1:=h Real.exp fun x=>(Real.exp_pos x).le
 have h2:=h (fun x=>Real.exp (-x)) fun x=>(Real.exp_pos _).le
 refine(mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _=>(Real.exp_pos _).le) (by positivity)).trans (le_of_eq (by ring))
lemma YY_cp {k:ℝ} (hk:0≤ k) (hk1:k≤1) (t:Fin 3→ℝ) (i j:Fin 3):YY k (cp t i j)≤(1+3*k)*YY k t:=by
 unfold YY
 have h1:Real.log (GG (cp t i j))≤Real.log 4+Real.log (GG t):=by rw[←Real.log_mul (by norm_num) (GG_pos t).ne']; exact Real.log_le_log (GG_pos _) (GG_cp t i j)
 have h2:Real.exp (k*Real.log 4)≤1+3*k:=by
  have hc:=convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (Real.log 4)) (by linarith:0≤1-k) hk (by ring)
  simp only[smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at hc
  rw[Real.exp_log (by norm_num)] at hc; linarith
 calc
  _≤Real.exp (k*Real.log 4+k*Real.log (GG t)):=Real.exp_le_exp.2 (by nlinarith)
  _=Real.exp (k*Real.log 4)*_:=Real.exp_add _ _
  _≤_:=by gcongr
lemma half_range (t:Fin 3→ℝ):∃i,∀j∈oth i,GG (cp t i j)≤9*Real.sqrt (GG t):=by
 have key:∀i j k:Fin 3,i≠j→ i≠k→ j≠k→(∃a b,2 * |t j-t k|≤ t a-t b)→ GG (cp t i j)≤9*Real.sqrt (GG t):=by
  intro i j k hij hik hjk ⟨a,b,hab⟩
  have e:∀f:ℝ→ℝ,∑l,f (cp t i j l)=2*f (t j)+f (t k):=fun f=>by
   have:(Finset.univ:Finset (Fin 3))={i,j,k}:=by exact(by decide:∀i j k:Fin 3,i≠j→ i≠k→ j≠k→(Finset.univ:Finset (Fin 3))={i,j,k}) i j k hij hik hjk
   rw[this,Finset.sum_insert (by simp[hij,hik]),Finset.sum_insert (by simp[hjk]),Finset.sum_singleton,cp_same,cp_ne _ _ _ _ hij.symm,cp_ne _ _ _ _ hik.symm]; ring
  have e1:GG (cp t i j)=5+2*Real.exp (t j-t k)+2*Real.exp (t k-t j):=by
   unfold GG; rw[e Real.exp,e fun x=>Real.exp (-x)]
   have a1:Real.exp (t j)*Real.exp (-t j)=1:=by rw[←Real.exp_add]; simp
   have a2:Real.exp (t k)*Real.exp (-t k)=1:=by rw[←Real.exp_add]; simp
   rw[sub_eq_add_neg,sub_eq_add_neg,Real.exp_add,Real.exp_add]; linear_combination 4*a1+a2
  have g1:Real.exp (|t j-t k|)≤Real.sqrt (GG t):=by
   refine Real.le_sqrt_of_sq_le ?_
   rw[←Real.exp_nat_mul]
   exact(Real.exp_le_exp.2 (by push_cast; exact hab)).trans (GG_ge t a b)
  have g2:Real.exp (t j-t k)≤Real.exp |t j-t k|:=Real.exp_le_exp.2 (le_abs_self _)
  have g3:Real.exp (t k-t j)≤Real.exp |t j-t k|:=Real.exp_le_exp.2 (by rw[abs_sub_comm]; exact le_abs_self _)
  have g4:1≤Real.exp |t j-t k|:=Real.one_le_exp (abs_nonneg _)
  rw[e1]; linarith
 have symm:∀i j k:Fin 3,i≠j→ i≠k→ j≠k→(∃a b,2 * |t j-t k|≤ t a-t b)→∃i,∀j∈oth i,GG (cp t i j)≤9*Real.sqrt (GG t):=by
  intro i j k hij hik hjk h
  refine⟨i,fun l hl=>?_⟩
  have:l=j∨l=k:=(by decide:∀i j k l:Fin 3,i≠j→ i≠k→ j≠k→ l∈oth i→ l=j∨l=k) i j k l hij hik hjk hl
  rcases this with rfl | rfl
  ·exact key i l k hij hik hjk h
  ·refine key i l j hik hij hjk.symm ?_
   obtain⟨a,b,h⟩:=h; exact⟨a,b,by rwa [abs_sub_comm]⟩
 by_contra hno
 have n0:=fun h=>hno (symm 0 1 2 (by decide) (by decide) (by decide) h)
 have n1:=fun h=>hno (symm 1 0 2 (by decide) (by decide) (by decide) h)
 have n2:=fun h=>hno (symm 2 0 1 (by decide) (by decide) (by decide) h)
 replace n0:∀a b,t a-t b<2 * |t 1-t 2|:=fun a b=>not_le.1 fun h=>n0 ⟨a,b,h⟩
 replace n1:∀a b,t a-t b<2 * |t 0-t 2|:=fun a b=>not_le.1 fun h=>n1 ⟨a,b,h⟩
 replace n2:∀a b,t a-t b<2 * |t 0-t 1|:=fun a b=>not_le.1 fun h=>n2 ⟨a,b,h⟩
 rcases abs_cases (t 1-t 2) with⟨h,_⟩ | ⟨h,_⟩<;>rcases abs_cases (t 0-t 2) with⟨h',_⟩ | ⟨h',_⟩ <;>
  rcases abs_cases (t 0-t 1) with⟨h'',_⟩ | ⟨h'',_⟩<;>rw[h] at n0<;>rw[h'] at n1<;>rw[h''] at n2 <;>
  linarith[n0 0 1,n0 0 2,n0 1 0,n0 1 2,n0 2 0,n0 2 1,n1 0 1,n1 0 2,n1 1 0,n1 1 2,n1 2 0,n1 2 1,n2 0 1,n2 0 2,n2 1 0,n2 1 2,n2 2 0,n2 2 1]
end FV
end
section
namespace FV
structure Co3 (T:Fin 3→ Cf→ℝ) (X:Cf) (g:Fin 3→ Cf) (l:Fin 3→ℝ) (Dm Lm:ℝ):Prop where
 h:∀i,HasGL (T i) X (g i) (l i)
 o:∀i j,i≠j→ ip (g i) (g j)=0
 d:∀i,ip (g i) (g i)≤Dm
 l:∀i,|l i|≤Lm
lemma ip_diag {g:Fin 3→ Cf} (o:∀i j,i≠j→ ip (g i) (g j)=0) (a b:Fin 3→ℝ) :
  ip (∑i,a i•g i) (∑i,b i•g i) =∑i,a i*b i*ip (g i) (g i):=by
 rw[ip_sum_left]; refine Finset.sum_congr rfl fun i _=>?_
 rw[ip_sum_right,Finset.sum_eq_single i]
 ·rw[ip_smul_left,ip_smul_right]; ring
 ·intro j _ hj; rw[ip_smul_left,ip_smul_right,o i j hj.symm]; ring
 ·simp
lemma ip_add_self_le (a b:Cf):ip (a+b) (a+b)≤2*(ip a a+ip b b):=by
 have h:=ip_self_nonneg (a-b)
 rw[sub_eq_add_neg,←neg_one_smul ℝ b] at h
 simp only[ip_add_left,ip_add_right,ip_smul_left,ip_smul_right] at h ⊢
 rw[ip_comm b a] at h ⊢; linarith
lemma ip_abs_le {a b:Cf} {A B:ℝ} (hA:0≤A) (hB:0≤B) (ha:ip a a≤A^2) (hb:ip b b≤B^2):|ip a b|≤A*B:=by
 refine abs_le_of_sq_le_sq ?_ (by positivity)
 refine(ip_cs a b).trans ?_
 rw[mul_pow]; exact mul_le_mul ha hb (ip_self_nonneg _) (by positivity)
lemma hexp1 (c:ℝ) (t:ℝ):HasDerivAt (fun t=>Real.exp (c*t)) (c*Real.exp (c*t)) t:=by have:=((hasDerivAt_id' t).const_mul c).exp; refine this.congr_deriv (by ring)
lemma logsum {T:Fin 3→ Cf→ℝ} {X g l} (h:Co3 T X g l 4 1) (c:ℝ) (hc:c=1∨c = -1):∃g' l',
  HasGL (fun Y=>Real.log (∑i,Real.exp (c*T i Y))) X g' l'∧|l'|≤5∧ip g' g'≤4:=by
 have hc2:c*c=1:=by rcases hc with rfl | rfl<;>norm_num
 have hca:|c| = 1:=by rcases hc with rfl | rfl<;>norm_num
 have h1:=HasGL.sum Finset.univ fun i _=>(h.h i).un' (hexp1 c) (fun t=>(hexp1 c t).const_mul c) (by fun_prop)
 set A:=∑i,Real.exp (c*T i X) with hA
 have hA0:0<A:=Finset.sum_pos (fun _ _=>Real.exp_pos _) Finset.univ_nonempty
 have lg1:∀ᶠ t in nhds A,HasDerivAt Real.log (t⁻¹) t:=(eventually_ne_nhds hA0.ne').mono fun t ht=>Real.hasDerivAt_log ht
 have h2:=h1.un (φ:=Real.log) (φ1:=fun t=>t⁻¹) (Real.contDiffAt_log.2 hA0.ne') lg1 (hasDerivAt_inv hA0.ne')
 refine⟨_,_,h2,?_,?_⟩
 ·have e2:ip (∑i,(c*Real.exp (c*T i X))•g i) (∑i,(c*Real.exp (c*T i X))•g i) =∑i,(c*Real.exp (c*T i X))*(c*Real.exp (c*T i X))*ip (g i) (g i):=ip_diag h.o _ _
  have b1:|∑i,(c*Real.exp (c*T i X)*l i+1/2*(c*(c*Real.exp (c*T i X)))*ip (g i) (g i))|≤3*A:=by
   refine(Finset.abs_sum_le_sum_abs _ _).trans ?_
   rw[hA,Finset.mul_sum]
   refine Finset.sum_le_sum fun i _=>?_
   have p:=Real.exp_pos (c*T i X)
   have:=h.d i; have q:=ip_self_nonneg (g i)
   rw[←mul_assoc c c,hc2,one_mul]
   refine(badd (bmul (bmul hca.le (abs_of_pos p).le) (h.l i)) (bmul (bmul (show |(1/2:ℝ)|≤1/2 by norm_num) (abs_of_pos p).le) (show |ip (g i) (g i)|≤4 by rwa [abs_of_nonneg q]))).trans (by linarith)
  have b2:∑i,(c*Real.exp (c*T i X))*(c*Real.exp (c*T i X))*ip (g i) (g i)≤4*A^2:=by
   have:∀i,(c*Real.exp (c*T i X))*(c*Real.exp (c*T i X))*ip (g i) (g i)≤4*(Real.exp (c*T i X))^2:=fun i=>by
    have e:(c*Real.exp (c*T i X))*(c*Real.exp (c*T i X))=(Real.exp (c*T i X))^2:=by rw[mul_mul_mul_comm,hc2]; ring
    rw[e]; nlinarith[h.d i,pow_pos (Real.exp_pos (c*T i X)) 2]
   refine(Finset.sum_le_sum fun i _=>this i).trans ?_
   rw[←Finset.mul_sum]
   have:=Finset.sum_sq_le_sq_sum_of_nonneg (s:=Finset.univ) (f:=fun i:Fin 3=>Real.exp (c*T i X)) fun i _=>(Real.exp_pos _).le
   linarith
  have b3:0≤∑i,(c*Real.exp (c*T i X))*(c*Real.exp (c*T i X))*ip (g i) (g i):=by rw[←e2]; exact ip_self_nonneg _
  rw[e2]
  have x1:|A⁻¹ *∑i,(c*Real.exp (c*T i X)*l i+1/2*(c*(c*Real.exp (c*T i X)))*ip (g i) (g i))|≤3:=by rw[abs_mul,abs_of_pos (inv_pos.2 hA0),inv_mul_le_iff₀ hA0]; linarith
  have x2:|1/2*(-(A^2)⁻¹) *∑i,(c*Real.exp (c*T i X))*(c*Real.exp (c*T i X))*ip (g i) (g i)|≤2:=by
   have:1/2*(-(A^2)⁻¹) *∑i,(c*Real.exp (c*T i X))*(c*Real.exp (c*T i X))*ip (g i) (g i) = -((A^2)⁻¹*(1/2 *∑i,(c*Real.exp (c*T i X))*(c*Real.exp (c*T i X))*ip (g i) (g i))):=by ring
   rw[this,abs_neg,abs_mul,abs_of_pos (by positivity),abs_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]; linarith
  have:=badd x1 x2; linarith
 ·have e2:ip (∑i,(c*Real.exp (c*T i X))•g i) (∑i,(c*Real.exp (c*T i X))•g i) =∑i,(c*Real.exp (c*T i X))*(c*Real.exp (c*T i X))*ip (g i) (g i):=ip_diag h.o _ _
  rw[ip_smul_left,ip_smul_right,e2]
  have b2:∑i,(c*Real.exp (c*T i X))*(c*Real.exp (c*T i X))*ip (g i) (g i)≤4*A^2:=by
   have:∀i,(c*Real.exp (c*T i X))*(c*Real.exp (c*T i X))*ip (g i) (g i)≤4*(Real.exp (c*T i X))^2:=fun i=>by
    have e:(c*Real.exp (c*T i X))*(c*Real.exp (c*T i X))=(Real.exp (c*T i X))^2:=by rw[mul_mul_mul_comm,hc2]; ring
    rw[e]; nlinarith[h.d i,pow_pos (Real.exp_pos (c*T i X)) 2]
   refine(Finset.sum_le_sum fun i _=>this i).trans ?_
   rw[←Finset.mul_sum]
   have:=Finset.sum_sq_le_sq_sum_of_nonneg (s:=Finset.univ) (f:=fun i:Fin 3=>Real.exp (c*T i X)) fun i _=>(Real.exp_pos _).le
   linarith
  have e3:∀z:ℝ,A⁻¹*(A⁻¹*z)=z/A^2:=fun z=>by field_simp
  rw[e3,div_le_iff₀ (by positivity)]; exact b2
lemma YY_GL {T:Fin 3→ Cf→ℝ} {X g l} (h:Co3 T X g l 4 1) {k:ℝ} (hk:0≤ k) (hk1:k≤1):∃g' l',
  HasGL (fun Y=>YY k fun i=>T i Y) X g' l'∧|l'|≤18*k*YY k (fun i=>T i X)∧ip g' g'≤(4*k*YY k (fun i=>T i X))^2:=by
 obtain⟨g1,l1,h1,b1,c1⟩:=logsum h 1 (.inl rfl)
 obtain⟨g2,l2,h2,b2,c2⟩:=logsum h (-1) (.inr rfl)
 have h3:=(h1.add h2).un' (hexp1 k) (fun t=>(hexp1 k t).const_mul k) (by fun_prop)
 have e:∀t:Fin 3→ℝ,Real.log (∑i,Real.exp (1*t i))+Real.log (∑i,Real.exp (-1*t i))=Real.log (GG t):=fun t=>by
  have a1:0 <∑i,Real.exp (1*t i):=Finset.sum_pos (fun _ _=>Real.exp_pos _) Finset.univ_nonempty
  have a2:0 <∑i,Real.exp (-1*t i):=Finset.sum_pos (fun _ _=>Real.exp_pos _) Finset.univ_nonempty
  rw[←Real.log_mul a1.ne' a2.ne']; unfold GG; simp
 simp only[e] at h3
 have hg:ip (g1+g2) (g1+g2)≤16:=(ip_add_self_le _ _).trans (by linarith)
 have hg0:=ip_self_nonneg (g1+g2)
 have hY:=YY_pos k fun i=>T i X
 have eY:Real.exp (k*Real.log (GG fun i=>T i X))=YY k fun i=>T i X:=rfl
 rw[eY] at h3
 refine⟨_,_,h3,?_,?_⟩
 ·have:=badd (bmul (bmul (abs_of_nonneg hk).le (abs_of_pos hY).le) (badd b1 b2)) (bmul (bmul (show |(1/2:ℝ)|≤1/2 by norm_num) (bmul (abs_of_nonneg hk).le (bmul (abs_of_nonneg hk).le (abs_of_pos hY).le)))
   (show |ip (g1+g2) (g1+g2)|≤16 by rwa [abs_of_nonneg hg0]))
  refine this.trans ?_
  have:k*(k*YY k fun i=>T i X)≤ k*YY k fun i=>T i X:=by nlinarith[mul_nonneg hk hY.le]
  linarith
 ·rw[ip_smul_left,ip_smul_right]
  have:0≤(k*YY k fun i=>T i X)^2:=by positivity
  nlinarith
theorem YY_drift {T:Fin 3→ Cf→ℝ} {X g l} (h:Co3 T X g l 4 1) {k:ℝ} (hk:0≤ k) (hk1:k≤1/1000) {q:Fin 3→ℝ}
  (hq:∀i,1/2≤ q i∧q i≤5) {A:Fin 3→ℝ} (hA:∀i,∃j k',oth i=[j,k']∧A i=1/2*(YY k (cp (fun i=>T i X) i j)+YY k (cp (fun i=>T i X) i k'))) :
  ∃g' l',HasGL (fun Y=>YY k fun i=>T i Y) X g' l'∧l' +∑i,q i*(A i-YY k fun i=>T i X)≤1-(YY k fun i=>T i X)/4:=by
 obtain⟨g',l',h1,b1,-⟩:=YY_GL h hk (by linarith)
 refine⟨g',l',h1,?_⟩
 obtain⟨i0,hi0⟩:=half_range fun i=>T i X
 set t:=fun i=>T i X
 set y:=Real.exp (k/2*Real.log (GG t)) with hy
 have hY:YY k t=y*y:=by rw[hy,←Real.exp_add]; unfold YY; congr 1; ring
 have y1:1≤ y:=by have:=one_le_YY (k:=k/2) (by linarith) t; exact this
 have n9:Real.exp (k*Real.log 9)≤101/100:=by
  have hc:=convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (Real.log 9)) (by linarith:0≤1-k) hk (by ring)
  simp only[smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at hc
  rw[Real.exp_log (by norm_num)] at hc; linarith
 have good:A i0≤101/100*y:=by
  obtain⟨j,k',e,hAi⟩:=hA i0
  have:∀j∈oth i0,YY k (cp t i0 j)≤101/100*y:=fun j hj=>by
   have h2:=hi0 j hj
   have h3:Real.log (GG (cp t i0 j))≤Real.log 9+1/2*Real.log (GG t):=by
    refine(Real.log_le_log (GG_pos _) h2).trans (le_of_eq ?_)
    rw[Real.log_mul (by norm_num) (Real.sqrt_pos.2 (GG_pos t)).ne',Real.log_sqrt (GG_pos t).le]; ring
   calc
    YY k (cp t i0 j)≤Real.exp (k*Real.log 9+k/2*Real.log (GG t)):=Real.exp_le_exp.2 (by nlinarith)
    _=Real.exp (k*Real.log 9)*y:=Real.exp_add _ _
    _≤_:=by gcongr
  have a:=this j (by rw[e]; simp); have b:=this k' (by rw[e]; simp)
  rw[hAi]; linarith
 have oth':∀i,q i*(A i-YY k t)≤15*k*YY k t:=fun i=>by
  obtain⟨j,k',e,hAi⟩:=hA i
  have a:=YY_cp hk (by linarith) t i j; have b:=YY_cp hk (by linarith) t i k'
  have:A i-YY k t≤3*k*YY k t:=by rw[hAi]; linarith
  have p:0≤3*k*YY k t:=by have:=(YY_pos k t).le; positivity
  calc
   q i*(A i-YY k t)≤ q i*(3*k*YY k t):=mul_le_mul_of_nonneg_left this (by linarith[(hq i).1])
   _≤5*(3*k*YY k t):=mul_le_mul_of_nonneg_right (hq i).2 p
   _=_:=by ring
 have g0:q i0*(A i0-YY k t)≤1/2*(101/100*y-y*y)+6/100:=by
  have a:A i0-YY k t≤101/100*y-y*y:=by rw[hY]; linarith
  have b:=mul_le_mul_of_nonneg_left a (by linarith[(hq i0).1]:0≤ q i0)
  refine b.trans ?_
  by_cases hc:101/100*y-y*y≤0
  ·nlinarith[(hq i0).1]
  ·push Not at hc
   have:y≤101/100:=by by_contra hh; push Not at hh; nlinarith
   nlinarith[(hq i0).2]
 have sm:∑i,q i*(A i-YY k t)≤ q i0*(A i0-YY k t)+2*(15*k*YY k t):=by
  rw[←Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have:=Finset.sum_le_card_nsmul (Finset.univ.erase i0) (fun i=>q i*(A i-YY k t)) _ fun i _=>oth' i
  rw[Finset.card_erase_of_mem (Finset.mem_univ _)] at this
  simp only[Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at this
  push_cast at this; linarith
 have l1:=(abs_le.1 b1).2
 have k1:k*YY k t≤1/1000*(y*y):=by rw[hY]; exact mul_le_mul_of_nonneg_right hk1 (by positivity)
 have e4:(YY k fun i=>T i X)=y*y:=hY
 rw[e4] at l1 ⊢
 rw[hY] at sm g0 k1 oth'
 nlinarith[sq_nonneg (y-5/4)]
end FV
end
section
namespace FV
noncomputable def pp (h:Fin 3→ℝ):ℝ:=(h 0-h 1)^2+(h 0-h 2)^2+(h 1-h 2)^2
noncomputable def NN (h:Fin 3→ℝ):ℝ:=MM (hb h)*(pp h/(1+pp h))
lemma pp_nonneg (h):0≤ pp h:=by unfold pp; positivity
lemma MM_d1 (t:ℝ):HasDerivAt MM (-(MM t*(1-2*sg t))) t:=by
 refine((sg_d1 t).fun_mul ((sg_d1 t).const_sub 1)).congr_deriv ?_
 unfold MM; ring
lemma MM_d2 (t:ℝ):HasDerivAt (fun t=>-(MM t*(1-2*sg t))) (MM t*(1-6*MM t)) t:=by
 refine((MM_d1 t).fun_mul (((sg_d1 t).const_mul 2).const_sub 1)).fun_neg.congr_deriv ?_
 unfold MM; ring
lemma MM_cont:Continuous MM:=by unfold MM; have:=sg_cont; fun_prop
lemma MM_le (t:ℝ):MM t≤1/4:=by unfold MM; nlinarith[sq_nonneg (sg t-1/2)]
lemma sqd {T:Fin 3→ Cf→ℝ} {X:Cf} {g:Fin 3→ Cf} {l:Fin 3→ℝ} (h:∀i,HasGL (T i) X (g i) (l i)) (i j:Fin 3) :
  HasGL (fun Y=>(T i Y-T j Y)^2) X ((2*(T i X-T j X))•(g i-g j)) (2*(T i X-T j X)*(l i-l j)+1/2*2*ip (g i-g j) (g i-g j)):=by
 refine((h i).sub (h j)).un' (φ:=fun t=>t^2) (φ1:=fun t=>2*t) (φ2:=fun _=>2) (fun t=>?_) (fun t=>?_) continuous_const
 ·simpa using hasDerivAt_pow 2 t
 ·simpa using(hasDerivAt_id t).const_mul (2:ℝ)
lemma ip_sub_o {a b:Cf} (h:ip a b=0):ip (a-b) (a-b)=ip a a+ip b b:=by
 rw[sub_eq_add_neg,←neg_one_smul ℝ b]
 simp only[ip_add_left,ip_add_right,ip_smul_left,ip_smul_right]
 rw[ip_comm b a,h]; ring
lemma ip_add3_le (a b c:Cf):ip (a+b+c) (a+b+c)≤3*(ip a a+ip b b+ip c c):=by
 have h1:=ip_self_nonneg (a+(-1:ℝ)•b); have h2:=ip_self_nonneg (a+(-1:ℝ)•c); have h3:=ip_self_nonneg (b+(-1:ℝ)•c)
 simp only[ip_add_left,ip_add_right,ip_smul_left,ip_smul_right] at h1 h2 h3 ⊢
 rw[ip_comm b a] at h1 ⊢; rw[ip_comm c a] at h2 ⊢; rw[ip_comm c b] at h3 ⊢; linarith
lemma NN_num {M P r I W lP lM cr K sc:ℝ} (M0:0<M) (P0:0≤P) (hr:r=Real.sqrt P) (hI:I=((1+P)^2)⁻¹) (hW:W=P/(1+P))
  (lP1:54/10-12/100*r≤ lP) (lM1:|lM|≤M) (crs:|cr|≤M*(12*r*I)) (sec:-(96*W*I)≤ sc) (kills:-(15*(M*W))≤K) :
  (P≤1/1000→ 2*M≤(M*(I*lP+sc)+W*lM+cr)+K)∧-(200*M)≤(M*(I*lP+sc)+W*lM+cr)+K:=by
 have r0:0≤ r:=by rw[hr]; exact Real.sqrt_nonneg _
 have rP:r^2=P:=by rw[hr]; exact Real.sq_sqrt P0
 have w01:0≤W∧W≤1∧W≤P:=by rw[hW]; exact⟨by positivity,(div_le_one (by positivity)).2 (by linarith),div_le_self P0 (by linarith)⟩
 have c:=(abs_le.1 crs).1
 have m:=(abs_le.1 lM1).1
 have lm2:-(M*W)≤W*lM:=by nlinarith[w01.1]
 have i1:0<I:=by rw[hI]; positivity
 have i2:I≤1:=by rw[hI]; exact inv_le_one_of_one_le₀ (by nlinarith)
 constructor
 ·intro hPs
  have rs:r≤32/1000:=by rw[hr]; exact Real.sqrt_le_iff.2 ⟨by norm_num,by linarith⟩
  have i4:998/1000≤I:=by rw[hI,le_inv_comm₀ (by norm_num) (by positivity)]; norm_num; nlinarith
  have a1:53/10≤I*lP:=by nlinarith
  have a2:96*W*I≤96/1000:=by nlinarith[w01.1,w01.2.2,mul_nonneg w01.1 i1.le]
  have a3:12*r*I≤4/10:=by nlinarith[mul_nonneg r0 i1.le]
  have a4:=mul_le_mul_of_nonneg_left (show 52/10≤I*lP+sc by linarith) M0.le
  have a5:=mul_le_mul_of_nonneg_left a3 M0.le
  have a6:M*W≤M*(1/1000):=mul_le_mul_of_nonneg_left (w01.2.2.trans hPs) M0.le
  linarith
 ·have r1:r*I≤1:=by
   rw[hI,←rP,mul_inv_le_iff₀ (by positivity)]; nlinarith[sq_nonneg (r-1),sq_nonneg (r^2)]
  have a1:-1≤I*lP:=by nlinarith
  have a2:96*W*I≤96:=by nlinarith[w01.1,w01.2.1,mul_nonneg w01.1 i1.le]
  have a4:=mul_le_mul_of_nonneg_left (show -97≤I*lP+sc by linarith) M0.le
  have a5:=mul_le_mul_of_nonneg_left (show 12*r*I≤12 by linarith) M0.le
  have a6:M*W≤M*1:=mul_le_mul_of_nonneg_left w01.2.1 M0.le
  linarith
set_option maxHeartbeats 1000000 in
theorem NN_drift {T:Fin 3→ Cf→ℝ} {X g l} (h:Co3 T X g l 4 (1/100)) (hd:∀i,9/10≤ ip (g i) (g i)) {q:Fin 3→ℝ}
  (hq:∀i,0≤ q i∧q i≤5) {A:Fin 3→ℝ} (hA:∀i,0≤A i) :
  ∃g' l',HasGL (fun Y=>NN fun i=>T i Y) X g' l' ∧
   (pp (fun i=>T i X)≤1/1000→ 2*MM (hb fun i=>T i X)≤ l' +∑i,q i*(A i-NN fun i=>T i X)) ∧
   -(200*MM (hb fun i=>T i X))≤ l' +∑i,q i*(A i-NN fun i=>T i X):=by
 have hhb:HasGL (fun Y=>hb fun i=>T i Y) X ((1/3:ℝ)•∑i,g i) (1/3 *∑i,l i):=
  ((HasGL.sum Finset.univ fun i _=>h.h i).cmul (1/3)).congr (.of_forall fun Y=>by simp only[hb]; ring)
 have hM:=hhb.un' MM_d1 MM_d2 (by have:=MM_cont; fun_prop)
 have hP:HasGL (fun Y=>pp fun i=>T i Y) X _ _:=((sqd h.h 0 1).add (sqd h.h 0 2)).add (sqd h.h 1 2)
 set P:=pp fun i=>T i X with hPd
 have P0:0≤P:=pp_nonneg _
 have c1:ContDiffAt ℝ 2 (fun t:ℝ=>t/(1+t)) P:=contDiffAt_id.div (contDiffAt_const.add contDiffAt_id) (by show 1+P≠0; positivity)
 have c2:∀ᶠ t in nhds P,HasDerivAt (fun t:ℝ=>t/(1+t)) (((1+t)^2)⁻¹) t:=by
  filter_upwards[eventually_gt_nhds (show(-1:ℝ)<P by linarith)] with t ht
  have:1+t≠0:=by linarith
  refine((hasDerivAt_id' t).div ((hasDerivAt_id' t).const_add 1) this).congr_deriv ?_
  field_simp; ring
 have c3:HasDerivAt (fun t:ℝ=>((1+t)^2)⁻¹) (-2/(1+P)^3) P:=by
  have:1+P≠0:=by positivity
  refine((((hasDerivAt_id' P).const_add 1).fun_pow 2).inv (by positivity)).congr_deriv ?_
  field_simp; ring
 have hw:=hP.un c1 c2 c3
 refine⟨_,_,hM.mul hw,?_⟩
 set M:=MM (hb fun i=>T i X)
 have M0:0<M:=MM_pos _
 have M4:M≤1/4:=MM_le _
 set w1:=(2*(T 0 X-T 1 X))•(g 0-g 1)
 set w2:=(2*(T 0 X-T 2 X))•(g 0-g 2)
 set w3:=(2*(T 1 X-T 2 X))•(g 1-g 2)
 have q1:∀i,0≤ ip (g i) (g i):=fun i=>ip_self_nonneg _
 have gw:ip (w1+w2+w3) (w1+w2+w3)≤96*P:=by
  refine(ip_add3_le _ _ _).trans ?_
  simp only[w1,w2,w3,ip_smul_left,ip_smul_right,ip_sub_o (h.o 0 1 (by decide)),ip_sub_o (h.o 0 2 (by decide)),ip_sub_o (h.o 1 2 (by decide))]
  have e:P=(T 0 X-T 1 X)^2+(T 0 X-T 2 X)^2+(T 1 X-T 2 X)^2:=rfl
  have:=h.d 0; have:=h.d 1; have:=h.d 2
  have a1:=mul_le_mul_of_nonneg_left (show ip (g 0) (g 0)+ip (g 1) (g 1)≤8 by linarith) (sq_nonneg (T 0 X-T 1 X))
  have a2:=mul_le_mul_of_nonneg_left (show ip (g 0) (g 0)+ip (g 2) (g 2)≤8 by linarith) (sq_nonneg (T 0 X-T 2 X))
  have a3:=mul_le_mul_of_nonneg_left (show ip (g 1) (g 1)+ip (g 2) (g 2)≤8 by linarith) (sq_nonneg (T 1 X-T 2 X))
  rw[e]; nlinarith
 have gw0:=ip_self_nonneg (w1+w2+w3)
 set lP:=2*(T 0 X-T 1 X)*(l 0-l 1)+1/2*2*ip (g 0-g 1) (g 0-g 1)+(2*(T 0 X-T 2 X)*(l 0-l 2)+1/2*2*ip (g 0-g 2) (g 0-g 2)) +
  (2*(T 1 X-T 2 X)*(l 1-l 2)+1/2*2*ip (g 1-g 2) (g 1-g 2)) with hlP
 set r:=Real.sqrt P with hr
 have r0:0≤ r:=Real.sqrt_nonneg _
 have rP:r^2=P:=Real.sq_sqrt P0
 have dr:∀i j:Fin 3,(T i X-T j X)^2≤P→|T i X-T j X|≤ r:=fun i j hh=>abs_le_of_sq_le_sq (by rwa [rP]) r0
 have d01:=dr 0 1 (by simp only[hPd,pp]; nlinarith[sq_nonneg (T 0 X-T 2 X),sq_nonneg (T 1 X-T 2 X)])
 have d02:=dr 0 2 (by simp only[hPd,pp]; nlinarith[sq_nonneg (T 0 X-T 1 X),sq_nonneg (T 1 X-T 2 X)])
 have d12:=dr 1 2 (by simp only[hPd,pp]; nlinarith[sq_nonneg (T 0 X-T 2 X),sq_nonneg (T 0 X-T 1 X)])
 have ll:∀i j,|l i-l j|≤1/50:=fun i j=>(bsub (h.l i) (h.l j)).trans (by norm_num)
 have eP:lP=2*(T 0 X-T 1 X)*(l 0-l 1)+2*(T 0 X-T 2 X)*(l 0-l 2)+2*(T 1 X-T 2 X)*(l 1-l 2)+2*(ip (g 0) (g 0)+ip (g 1) (g 1)+ip (g 2) (g 2)):=by rw[hlP,ip_sub_o (h.o 0 1 (by decide)),ip_sub_o (h.o 0 2 (by decide)),ip_sub_o (h.o 1 2 (by decide))]; ring
 have t2:|(2:ℝ)|≤2:=by norm_num
 have eP1:|2*(T 0 X-T 1 X)*(l 0-l 1)+2*(T 0 X-T 2 X)*(l 0-l 2)+2*(T 1 X-T 2 X)*(l 1-l 2)|≤12/100*r:=by refine(badd (badd (bmul (bmul t2 d01) (ll 0 1)) (bmul (bmul t2 d02) (ll 0 2))) (bmul (bmul t2 d12) (ll 1 2))).trans (by linarith)
 have lP1:54/10-12/100*r≤ lP:=by rw[eP]; have:=(abs_le.1 eP1).1; have:=hd 0; have:=hd 1; have:=hd 2; linarith
 have gh1:ip (∑i,g i) (∑i,g i)≤12:=by
  have:=ip_diag h.o (fun _=>1) (fun _=>1); simp only[one_smul,one_mul] at this
  rw[this,Fin.sum_univ_three]; have:=h.d 0; have:=h.d 1; have:=h.d 2; linarith
 have gh0:=ip_self_nonneg (∑i,g i)
 have lb:|1/3 *∑i,l i|≤1/100:=by refine(bmul (show |(1/3:ℝ)|≤1/3 by norm_num) (bsum3 h.l)).trans (by norm_num)
 have s1:|1-2*sg (hb fun i=>T i X)|≤1:=by have:=sg_pos (hb fun i=>T i X); have:=sg_lt (hb fun i=>T i X); rw[abs_le]; constructor<;>linarith
 have s2:|1-6*M|≤1:=by rw[abs_le]; constructor<;>linarith
 have Ma:|M|≤M:=(abs_of_pos M0).le
 set lM:=-(M*(1-2*sg (hb fun i=>T i X)))*(1/3 *∑i,l i)+1/2*(M*(1-6*M))*ip ((1/3:ℝ)•∑i,g i) ((1/3:ℝ)•∑i,g i) with hlM
 have lM1:|lM|≤M:=by
  have e:|ip ((1/3:ℝ)•∑i,g i) ((1/3:ℝ)•∑i,g i)|≤4/3:=by rw[ip_smul_left,ip_smul_right,abs_of_nonneg (by positivity)]; linarith
  have:=badd (bmul (show |-(M*(1-2*sg (hb fun i=>T i X)))|≤M*1 from(abs_neg _).le.trans (bmul Ma s1)) lb) (bmul (bmul (show |(1/2:ℝ)|≤1/2 by norm_num) (bmul Ma s2)) e)
  linarith
 have crs:|ip ((-(M*(1-2*sg (hb fun i=>T i X))))•(1/3:ℝ)•∑i,g i) (((1+P)^2)⁻¹•(w1+w2+w3))|≤M*(12*r*((1+P)^2)⁻¹):=by
  have a1:|ip (∑i,g i) (w1+w2+w3)|≤35/10*(98/10*r):=
   ip_abs_le (by norm_num) (by positivity) (by linarith) (by rw[mul_pow,rP]; linarith)
  rw[ip_smul_left,ip_smul_left,ip_smul_right]
  have a2:=bmul (show |-(M*(1-2*sg (hb fun i=>T i X)))|≤M*1 from(abs_neg _).le.trans (bmul Ma s1))
   (bmul (show |(1/3:ℝ)|≤1/3 by norm_num) (bmul (abs_of_pos (show 0<((1+P)^2)⁻¹ by positivity)).le a1))
  refine a2.trans ?_
  have:0≤M*(r*((1+P)^2)⁻¹):=by positivity
  nlinarith
 have w01:0≤P/(1+P)∧P/(1+P)≤1∧P/(1+P)≤P:=by refine⟨by positivity,(div_le_one (by positivity)).2 (by linarith),div_le_self P0 (by linarith)⟩
 have kills:-(15*(M*(P/(1+P))))≤∑i,q i*(A i-NN fun i=>T i X):=by
  have e:(NN fun i=>T i X)=M*(P/(1+P)):=rfl
  rw[e]
  have z0:0≤M*(P/(1+P)):=mul_nonneg M0.le w01.1
  have:∀i,-(5*(M*(P/(1+P))))≤ q i*(A i-M*(P/(1+P))):=fun i=>by have:=hA i; have:=hq i; nlinarith[mul_nonneg this.1 (hA i)]
  rw[Fin.sum_univ_three]; linarith[this 0,this 1,this 2]
 have i1:0<((1+P)^2)⁻¹:=by positivity
 have cube:-2/(1+P)^3 = -2*((1+P)^2)⁻¹*(1+P)⁻¹:=by field_simp
 have sec:-(96*(P/(1+P))*((1+P)^2)⁻¹)≤1/2*(-2/(1+P)^3)*ip (w1+w2+w3) (w1+w2+w3):=by
  have:1/2*(-2/(1+P)^3)*ip (w1+w2+w3) (w1+w2+w3) = -(((1+P)^2)⁻¹*(1+P)⁻¹*ip (w1+w2+w3) (w1+w2+w3)):=by rw[cube]; ring
  rw[this,neg_le_neg_iff]
  calc
   ((1+P)^2)⁻¹*(1+P)⁻¹*ip (w1+w2+w3) (w1+w2+w3)≤((1+P)^2)⁻¹*(1+P)⁻¹*(96*P):=by gcongr
   _=_:=by rw[div_eq_mul_inv]; ring
 exact NN_num M0 P0 hr rfl rfl lP1 lM1 crs sec kills
end FV
end
section
namespace FV
noncomputable def Bl (Wu pu Wd pd:Fin 3→(Fin 3→ℝ)→ℝ) (lm:ℝ) (v u:ℝ→ℝ) (s h:Fin 3→ℝ):ℝ:=
 Ps Wu pu lm v u s h+sg (hb h)*(Ps Wd pd lm v u s h-Ps Wu pu lm v u s h)
lemma Av_Bl (Wu pu Wd pd:Fin 3→(Fin 3→ℝ)→ℝ) (lm:ℝ) (v u:ℝ→ℝ) (s h:Fin 3→ℝ) (i:Fin 3) :
  Av i (Bl Wu pu Wd pd lm v u) s h-Bl Wu pu Wd pd lm v u s h =
   (1-sg (hb h))*(Av i (Ps Wu pu lm v u) s h-Ps Wu pu lm v u s h)+sg (hb h)*(Av i (Ps Wd pd lm v u) s h-Ps Wd pd lm v u s h)
   + Av i (fun s' h'=>(sg (hb h')-sg (hb h))*(Ps Wd pd lm v u s' h'-Ps Wu pu lm v u s' h')) s h:=by
 obtain⟨j,k,e⟩:∃j k,oth i=[j,k]:=by fin_cases i<;>exact⟨_,_,rfl⟩
 simp only[Av,e,Bl,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; ring
section
variable{L θ:ℝ} {S H:Fin 3→ Cf→ℝ} {X:Cf} {gs gh:Fin 3→ Cf} {m:Fin 3→ℝ} (cr:Crd L θ S H X gs gh m)
include cr
lemma lap_hb:HasGL (fun Y=>hb fun i=>H i Y) X ((1/3:ℝ)•∑i,gh i) (1/3 *∑i,-(m i*θ*(L-θ*H i X)/2)):=by
 have:=(HasGL.sum Finset.univ fun i _=>cr.hH i).cmul (1/3)
 refine this.congr (.of_forall fun Y=>?_)
 simp only[hb]; ring
lemma ip_gh_sum (a:Fin 3→ℝ) (l:Fin 3):ip (gh l) (∑i,a i•gs i)=a l*(m l*(L-θ*H l X)):=by
 rw[ip_sum_right,Finset.sum_eq_single l]
 ·rw[ip_smul_right,ip_comm,cr.sh]
 ·intro i _ hi; rw[ip_smul_right,ip_comm,cr.sh' i l hi,mul_zero]
 ·simp
lemma ip_hb_gPs {r ε C c:ℝ} (K:Cor r ε C c) (hC:C*ε≤1/3) (h0C:0≤C*ε) {v v1 v2:ℝ→ℝ} (lm:ℝ)
  {κ B1 B2 Λ Sp:ℝ} (hκ:κ≤1) (hθ0:0≤θ) (hθ:θ≤κ) (hm:∀i,|m i-1|≤κ) (hχ:∀i,|L-θ*H i X|≤1)
  (h1:∀i,|v1 (H i X)|≤B1) (h2:∀i,|v2 (H i X)|≤B2) (hL:|lm|≤Λ)
  (hSp:∀i j,|(lm*S i X+v (H i X))-(lm*S j X+v (H j X))|≤Sp) :
  ∃z,|ip (∑i,gh i) (gPs L θ S H X gs gh K.W K.p K.W1 K.p1 lm v v1 v2) -
   1/3 *∑l,(lm*(m l*(L-θ*H l X))+v1 (H l X)*(m l*(1+(L-θ*H l X)^2)))|≤ z∧z=200*(C*ε)*(B1+B2+Λ+Sp):=by
 refine⟨_,?_,rfl⟩
 have key:∀l,ip (∑i,gh i) ((K.W l (fun i=>S i X))•(lm•gs l+v1 (H l X)•gh l)+(lm*S l X+v (H l X))•(∑i,K.W1 l i (fun i=>S i X)•gs i)
   + ((K.p l (fun i=>S i X))•(((L-θ*H l X)*v2 (H l X)-θ*v1 (H l X))•gh l)+(lm+(L-θ*H l X)*v1 (H l X))•(∑i,K.p1 l i (fun i=>S i X)•gs i)))
   = K.W l (fun i=>S i X)*(lm*(m l*(L-θ*H l X))+v1 (H l X)*(m l*(1+(L-θ*H l X)^2)))
    + (lm*S l X+v (H l X))*(∑i,K.W1 l i (fun i=>S i X)*(m i*(L-θ*H i X)))
    + (K.p l (fun i=>S i X)*(((L-θ*H l X)*v2 (H l X)-θ*v1 (H l X))*(m l*(1+(L-θ*H l X)^2)))
     + (lm+(L-θ*H l X)*v1 (H l X))*(∑i,K.p1 l i (fun i=>S i X)*(m i*(L-θ*H i X)))):=by
  intro l
  have a1:ip (∑i,gh i) (gs l)=m l*(L-θ*H l X):=by
   rw[ip_sum_left,Finset.sum_eq_single l]
   ·rw[ip_comm,cr.sh]
   ·intro i _ hi; rw[ip_comm,cr.sh' l i hi.symm]
   ·simp
  have a2:ip (∑i,gh i) (gh l)=m l*(1+(L-θ*H l X)^2):=by
   rw[ip_sum_left,Finset.sum_eq_single l]
   ·rw[cr.hh]
   ·intro i _ hi; rw[cr.hh' i l hi]
   ·simp
  have a3:∀a:Fin 3→ℝ,ip (∑i,gh i) (∑i,a i•gs i) =∑i,a i*(m i*(L-θ*H i X)):=fun a=>by rw[ip_sum_left]; exact Finset.sum_congr rfl fun i _=>ip_gh_sum cr a i
  simp only[ip_add_right,ip_smul_right,a1,a2,a3]
 unfold gPs
 rw[ip_sum_right]; simp only[key]
 have s1:=fun i=>K.sW1 i fun i=>S i X
 have bW:=fun l=>K.bW l fun i=>S i X
 have bW1:=fun l i=>K.bW1 l i fun i=>S i X
 have bp:=fun l=>K.bp l fun i=>S i X
 have bp1:=fun l i=>K.bp1 l i fun i=>S i X
 generalize (fun i=>S i X)=s at *
 generalize C*ε=e at *
 have hκ0:0≤κ:=hθ0.trans hθ
 have B10:0≤B1:=(abs_nonneg _).trans (h1 0)
 have B20:0≤B2:=(abs_nonneg _).trans (h2 0)
 have L0:0≤Λ:=(abs_nonneg _).trans hL
 have S0:0≤Sp:=(abs_nonneg _).trans (hSp 0 0)
 have key2:∑l,(K.W l s*(lm*(m l*(L-θ*H l X))+v1 (H l X)*(m l*(1+(L-θ*H l X)^2)))
    + (lm*S l X+v (H l X))*(∑i,K.W1 l i s*(m i*(L-θ*H i X)))
    + (K.p l s*(((L-θ*H l X)*v2 (H l X)-θ*v1 (H l X))*(m l*(1+(L-θ*H l X)^2)))
     + (lm+(L-θ*H l X)*v1 (H l X))*(∑i,K.p1 l i s*(m i*(L-θ*H i X)))))
   - 1/3 *∑l,(lm*(m l*(L-θ*H l X))+v1 (H l X)*(m l*(1+(L-θ*H l X)^2))) =
   ∑l,((K.W l s-1/3)*(lm*(m l*(L-θ*H l X))+v1 (H l X)*(m l*(1+(L-θ*H l X)^2)))
    + ((lm*S l X+v (H l X))-(lm*S 0 X+v (H 0 X)))*(∑i,K.W1 l i s*(m i*(L-θ*H i X)))
    + (K.p l s*(((L-θ*H l X)*v2 (H l X)-θ*v1 (H l X))*(m l*(1+(L-θ*H l X)^2)))
     + (lm+(L-θ*H l X)*v1 (H l X))*(∑i,K.p1 l i s*(m i*(L-θ*H i X))))):=by
  simp only[Fin.sum_univ_three] at s1 ⊢
  linear_combination (lm*S 0 X+v (H 0 X))*((m 0*(L-θ*H 0 X))*s1 0+(m 1*(L-θ*H 1 X))*s1 1+(m 2*(L-θ*H 2 X))*s1 2)
 rw[key2]
 have hm2:∀i,|m i|≤2:=fun i=>by have:=hm i; rw[abs_le] at this ⊢; constructor<;>linarith[this.1,this.2]
 have hθa:|θ|≤κ:=by rwa [abs_of_nonneg hθ0]
 have hq:∀i,|1+(L-θ*H i X)^2|≤2:=fun i=>by
  have:=bmul (hχ i) (hχ i); rw[←pow_two] at this
  have:=badd (abs_one.le) this; linarith
 refine(bsum3 (A:=e*(Λ*(2*1)+B1*(2*2))+Sp*(3*(e*(2*1)))+(e*((1*B2+κ*B1)*(2*2))+(Λ+1*B1)*(3*(e*(2*1))))) fun l=>?_).trans ?_
 ·exact badd (badd (bmul (bW l) (badd (bmul hL (bmul (hm2 l) (hχ l))) (bmul (h1 l) (bmul (hm2 l) (hq l))))) (bmul (hSp l 0) (bsum3 fun i=>bmul (bW1 l i) (bmul (hm2 i) (hχ i)))))
   (badd (bmul (bp l) (bmul (bsub (bmul (hχ l) (h2 l)) (bmul hθa (h1 l))) (bmul (hm2 l) (hq l)))) (bmul (badd hL (bmul (hχ l) (h1 l))) (bsum3 fun i=>bmul (bp1 l i) (bmul (hm2 i) (hχ i)))))
 ·have k1:e*κ*B1≤ e*B1:=by
   have:e*κ≤ e:=by nlinarith
   exact mul_le_mul_of_nonneg_right this B10
  have u1:=mul_nonneg h0C S0
  have u2:=mul_nonneg h0C L0
  have u3:=mul_nonneg h0C B10
  have u4:=mul_nonneg h0C B20
  ring_nf at k1 u1 u2 u3 u4 ⊢
  linarith
end
end FV
end
section
namespace FV
lemma bconv {S a b A:ℝ} (h0:0≤S) (h1:S≤1) (ha:|a|≤A) (hb:|b|≤A):|(1-S)*a+S*b|≤A:=by rw[abs_le] at *; constructor<;>nlinarith
lemma blend_num {lu ld Mu Md σ e κ Q dv E0 B2 lS P Pu Pd cu cd T Mn:ℝ} {q α au ad w σi dl:Fin 3→ℝ}
  (hs0:0≤σ) (hs1:σ≤1) (he0:0≤ e) (he:e≤1/3) (hκ0:0≤κ) (hκ:κ≤1) (hQ:0≤Q) (hdv:0≤ dv)
  (eu:|lu+1 *∑i,α i*(au i-Pu)-Mu|≤E0) (ed:|ld+2 *∑i,α i*(ad i-Pd)-Md|≤E0)
  (mu:|Mu-(Mn-cu/3*T)|≤3*e*B2) (md:|Md-(Mn-cd/3*T)|≤3*e*B2)
  (b0:|Pd-Pu|≤6*e*Q) (hlS:|lS|≤σ*(1-σ)*2) (hP:|P|≤σ*(1-σ)*(134*e*Q))
  (b1:∀i,|au i-Pu-1/3*dl i|≤6*e*Q) (b2:∀i,|ad i-Pd-1/3*dl i|≤6*e*Q)
  (b3:∀i,|au i-Pu|≤3*Q) (b4:∀i,|ad i-Pd|≤3*Q) (b5:∀i,|w i|≤ dv*(6*e*Q))
  (b6:∀i,|dl i|≤Q) (b7:∀i,|σi i-σ|≤ dv) (hσi:∀i,|σi i|≤1) (hal:∀i,|α i-1|≤ e) (hq:∀i,|q i-(1+σi i)*α i|≤κ) :
  |lu+(σ*(ld-lu)+(Pd-Pu)*lS+P) +∑i,q i*((1-σ)*(au i-Pu)+σ*(ad i-Pd)+w i)
   - (Mn-((1-σ)*cu+σ*cd)/3*T+1/3 *∑i,(σi i-σ)*dl i)| ≤
   E0+3*e*B2+9*κ*Q+300*e*(σ*(1-σ)+dv)*Q:=by
 have key:lu+(σ*(ld-lu)+(Pd-Pu)*lS+P) +∑i,q i*((1-σ)*(au i-Pu)+σ*(ad i-Pd)+w i)
   - (Mn-((1-σ)*cu+σ*cd)/3*T+1/3 *∑i,(σi i-σ)*dl i) =
   ((1-σ)*(lu+1 *∑i,α i*(au i-Pu)-Mu)+σ*(ld+2 *∑i,α i*(ad i-Pd)-Md)) +
   ((1-σ)*(Mu-(Mn-cu/3*T))+σ*(Md-(Mn-cd/3*T))) +
   ((Pd-Pu)*lS+P) +
   ∑i,(((α i*((σ*(1-σ))*((au i-Pu-1/3*dl i)-(ad i-Pd-1/3*dl i))) +
    ((σi i-σ)*(α i*((1-σ)*(au i-Pu-1/3*dl i)+σ*(ad i-Pd-1/3*dl i)))+(σi i-σ)*((α i-1)*(1/3*dl i)))) +
    (q i-(1+σi i)*α i)*((1-σ)*(au i-Pu)+σ*(ad i-Pd)))+q i*w i):=by
  simp only[Fin.sum_univ_three]; ring
 rw[key]
 have hα:∀i,|α i|≤2:=fun i=>by have:=hal i; rw[abs_le] at *; constructor<;>linarith[this.1,this.2]
 have hq5:∀i,|q i|≤5:=fun i=>by have a:=badd (hq i) (bmul (badd (abs_one.le) (hσi i)) (hα i)); rw[sub_add_cancel] at a; linarith
 have hM:|σ*(1-σ)|≤σ*(1-σ):=(abs_of_nonneg (mul_nonneg hs0 (by linarith))).le
 have hM0:0≤σ*(1-σ):=mul_nonneg hs0 (by linarith)
 have t:=badd (badd (badd (bconv hs0 hs1 eu ed) (bconv hs0 hs1 mu md)) (badd (bmul b0 hlS) hP))
  (bsum3 fun i=>badd (badd (badd (bmul (hα i) (bmul hM (bsub (b1 i) (b2 i))))
   (badd (bmul (b7 i) (bmul (hα i) (bconv hs0 hs1 (b1 i) (b2 i)))) (bmul (b7 i) (bmul (hal i) (bmul (show |(1/3:ℝ)|≤1/3 by norm_num) (b6 i))))))
   (bmul (hq i) (bconv hs0 hs1 (b3 i) (b4 i)))) (bmul (hq5 i) (b5 i)))
 refine t.trans ?_
 have u1:0≤ e*(σ*(1-σ))*Q:=by positivity
 have u2:0≤ e*dv*Q:=by positivity
 generalize σ*(1-σ)=M at *
 ring_nf at u1 u2 ⊢
 linarith
section
variable{L θ:ℝ} {S H:Fin 3→ Cf→ℝ} {X:Cf} {gs gh:Fin 3→ Cf} {m:Fin 3→ℝ} (cr:Crd L θ S H X gs gh m)
include cr
theorem blend_drift {ε C cu cd:ℝ} (Ku:Cor 1 ε C cu) (Kd:Cor 2 ε C cd) (hC:C*ε≤1/3) (h0C:0≤C*ε) (hε:2 * |ε|≤C*ε)
  {v v1 v2 v3:ℝ→ℝ} (hv:Vf v v1 v2 v3) (lm:ℝ)
  {κ B1 B2 B3 Λ Sp dv:ℝ} (hκ:κ≤1) (hθ0:0≤θ) (hθ:θ≤κ) (hm:∀i,|m i-1|≤κ) (hχ:∀i,|L-θ*H i X|≤1)
  (h1:∀i,|v1 (H i X)|≤B1) (h2:∀i,|v2 (H i X)|≤B2) (h3:∀i,|v3 (H i X)|≤B3) (hL:|lm|≤Λ)
  (hSp:∀i j,|(lm*S i X+v (H i X))-(lm*S j X+v (H j X))|≤Sp)
  (hd:∀i j,|sg (H i X)-sg (H j X)|≤ dv)
  {q:Fin 3→ℝ} (hq:∀i,|q i-(1+sg (H i X))*al ε (fun i=>S i X) i|≤κ) :
  ∃g l,HasGL (fun Y=>Bl Ku.W Ku.p Kd.W Kd.p lm v (fun t=>(L-θ*t)*v1 t) (fun i=>S i Y) (fun i=>H i Y)) X g l ∧
   |l +∑i,q i*(Av i (Bl Ku.W Ku.p Kd.W Kd.p lm v (fun t=>(L-θ*t)*v1 t)) (fun i=>S i X) (fun i=>H i X) -
     Bl Ku.W Ku.p Kd.W Kd.p lm v (fun t=>(L-θ*t)*v1 t) (fun i=>S i X) (fun i=>H i X))
    - (1/6 *∑l,v2 (H l X)*(1+(L-θ*H l X)^2)
     - ((1-sg (hb fun i=>H i X))*cu+sg (hb fun i=>H i X)*cd)/3 *∑l,(lm+(L-θ*H l X)*v1 (H l X))
     + 1/3 *∑i,(sg (H i X)-sg (hb fun i=>H i X))*dA (fun l=>lm*S l X+v (H l X)) i)|
   ≤ 60*κ*(B1+B2+Λ+Sp)+60*(C*ε)*(B2+B3)+300*(C*ε)*(MM (hb fun i=>H i X)+dv)*(B1+B2+Λ+Sp):=by
 obtain⟨lu,hu,eu⟩:=rate_drift cr Ku hC h0C hv lm hκ hθ0 hθ hm hχ h1 h2 h3 hL hSp
 obtain⟨ld,hdd,ed⟩:=rate_drift cr Kd hC h0C hv lm hκ hθ0 hθ hm hχ h1 h2 h3 hL hSp
 have hsg:=(lap_hb cr).un' sg_d1 sg_d2 (by have:=sg_cont; fun_prop)
 refine⟨_,_,hu.add (hsg.mul (hdd.sub hu)),?_⟩
 simp only[Av_Bl]
 obtain⟨z,zu,rfl⟩:=ip_hb_gPs cr Ku hC h0C (v:=v) lm hκ hθ0 hθ hm hχ h1 h2 hL hSp
 obtain⟨z,zd,rfl⟩:=ip_hb_gPs cr Kd hC h0C (v:=v) lm hκ hθ0 hθ hm hχ h1 h2 hL hSp
 have hU:∀i,|lm+(fun t=>(L-θ*t)*v1 t) (H i X)|≤Λ+B1:=fun i=>by have:=badd hL (bmul (hχ i) (h1 i)); rwa [one_mul] at this
 have hhb:ip (∑i,gh i) (∑i,gh i) =∑i,m i*(1+(L-θ*H i X)^2):=by
  rw[ip_sum_left]; refine Finset.sum_congr rfl fun l _=>?_
  rw[ip_sum_right,Finset.sum_eq_single l]
  ·exact cr.hh l
  ·intro i _ hi; exact cr.hh' l i hi.symm
  ·simp
 have eip:∀(g1 g2:Cf) (a b:ℝ),ip (a•b•∑i,gh i) (g1-g2)=a*b*(ip (∑i,gh i) g1-ip (∑i,gh i) g2):=fun g1 g2 a b=>by rw[sub_eq_add_neg,←neg_one_smul ℝ g2,ip_smul_left,ip_smul_left,ip_add_right,ip_smul_right]; ring
 have eip2:ip ((1/3:ℝ)•∑i,gh i) ((1/3:ℝ)•∑i,gh i)=1/9 *∑i,m i*(1+(L-θ*H i X)^2):=by rw[ip_smul_left,ip_smul_right,hhb]; ring
 rw[eip,eip2]
 have hκ0:0≤κ:=hθ0.trans hθ
 have B10:0≤B1:=(abs_nonneg _).trans (h1 0)
 have B20:0≤B2:=(abs_nonneg _).trans (h2 0)
 have B30:0≤B3:=(abs_nonneg _).trans (h3 0)
 have L0:0≤Λ:=(abs_nonneg _).trans hL
 have S0:0≤Sp:=(abs_nonneg _).trans (hSp 0 0)
 have hdv:0≤ dv:=(abs_nonneg _).trans (hd 0 0)
 obtain⟨u,hudef⟩:∃u:ℝ→ℝ,u=fun t=>(L-θ*t)*v1 t:=⟨_,rfl⟩
 have hU':∀i,|lm+u (H i X)|≤Λ+B1:=fun i=>by rw[hudef]; exact hU i
 have hQQ:Sp+(Λ+B1)≤B1+B2+Λ+Sp:=by linarith
 have mono:∀{a t:ℝ},0≤ t→ a≤ t*(Sp+(Λ+B1))→ a≤ t*(B1+B2+Λ+Sp):=fun ht h=>h.trans (mul_le_mul_of_nonneg_left hQQ ht)
 have e6:0≤6*(C*ε):=by linarith
 have hs0:=sg_pos (hb fun i=>H i X)
 have hs1:=sg_lt (hb fun i=>H i X)
 have hM0:0≤ sg (hb fun i=>H i X)*(1-sg (hb fun i=>H i X)):=(MM_pos _).le
 have hq2:∀i,|1+(L-θ*H i X)^2|≤2:=fun i=>by
  have:=bmul (hχ i) (hχ i); rw[←pow_two] at this
  have:=badd (abs_one.le) this; linarith
 have hm2:∀i,|m i|≤2:=fun i=>by have:=hm i; rw[abs_le] at this ⊢; constructor<;>linarith[this.1,this.2]
 have hmain:∀{r c:ℝ} (K:Cor r ε C c),|(∑l,K.W l (fun i=>S i X)*(1/2*v2 (H l X)*(1+(L-θ*H l X)^2))-c/3 *∑l,(lm+(L-θ*H l X)*v1 (H l X))) -
   (1/6 *∑l,v2 (H l X)*(1+(L-θ*H l X)^2)-c/3 *∑l,(lm+(L-θ*H l X)*v1 (H l X)))|≤3*(C*ε)*B2:=fun K=>by
  have e:∀T:ℝ,(∑l,K.W l (fun i=>S i X)*(1/2*v2 (H l X)*(1+(L-θ*H l X)^2))-T) -
   (1/6 *∑l,v2 (H l X)*(1+(L-θ*H l X)^2)-T) =∑l,(K.W l (fun i=>S i X)-1/3)*(1/2*v2 (H l X)*(1+(L-θ*H l X)^2)):=fun T=>by
   simp only[Fin.sum_univ_three]; ring
  rw[e]
  have:=bsum3 fun l=>bmul (K.bW l fun i=>S i X) (bmul (bmul (show |(1/2:ℝ)|≤1/2 by norm_num) (h2 l)) (hq2 l))
  refine this.trans (le_of_eq (by ring))
 rw[←hudef] at eu ed ⊢
 have:=blend_num (e:=C*ε) (κ:=κ) (Q:=B1+B2+Λ+Sp) (dv:=dv) (B2:=B2) (α:=al ε fun i=>S i X) (q:=q) (σi:=fun i=>sg (H i X))
  (dl:=dA fun l=>lm*S l X+v (H l X)) hs0.le hs1.le h0C hC hκ0 hκ (by linarith) hdv eu ed (hmain Ku) (hmain Kd)
  (mono e6 (Ps_diff Ku (u:=u) hSp hU' Kd)) (lS:=(-(sg (hb fun i=>H i X)*(1-sg (hb fun i=>H i X))))*(1/3 *∑i,-(m i*θ*(L-θ*H i X)/2)) +
   1/2*(sg (hb fun i=>H i X)*(1-sg (hb fun i=>H i X))*(1-2*sg (hb fun i=>H i X)))*(1/9 *∑i,m i*(1+(L-θ*H i X)^2))) ?_
  (P:=-(sg (hb fun i=>H i X)*(1-sg (hb fun i=>H i X)))*(1/3)*(ip (∑i,gh i) (gPs L θ S H X gs gh Kd.W Kd.p Kd.W1 Kd.p1 lm v v1 v2)-ip (∑i,gh i) (gPs L θ S H X gs gh Ku.W Ku.p Ku.W1 Ku.p1 lm v v1 v2))) ?_
  (fun i=>mono e6 (dPs Ku (u:=u) hSp hU' i)) (fun i=>mono e6 (dPs Kd (u:=u) hSp hU' i))
  (fun i=>mono (by norm_num) (dPs_le Ku (u:=u) hSp hU' hC i)) (fun i=>mono (by norm_num) (dPs_le Kd (u:=u) hSp hU' hC i))
  (w:=fun i=>Av i (fun s' h'=>(sg (hb h')-sg (hb fun i=>H i X))*(Ps Kd.W Kd.p lm v u s' h'-Ps Ku.W Ku.p lm v u s' h')) (fun i=>S i X) (fun i=>H i X))
  (fun i=>Av_le fun j=>?_) (fun i=>(dA_le (f:=fun l=>lm*S l X+v (H l X)) hSp i).trans (by linarith))
  (fun i=>Hu.dev (h:=fun i=>H i X) hd (Hu.mem _ i) (Hu.avg fun k=>Hu.mem _ k)) (fun i=>by rw[abs_of_pos (sg_pos _)]; exact(sg_lt _).le) (fun i=>?_) hq
 ·refine this.trans ?_
  unfold MM
  have x1:=mul_nonneg h0C B30
  have x2:=mul_nonneg h0C B20
  have x3:=mul_nonneg hκ0 (by linarith:0≤B1+B2+Λ+Sp)
  nlinarith
 ·
  have a1:|1/3 *∑i,-(m i*θ*(L-θ*H i X)/2)|≤1:=by
   have:=bmul (show |(1/3:ℝ)|≤1/3 by norm_num) (bsum3 fun i=>show |-(m i*θ*(L-θ*H i X)/2)|≤1 by
    rw[abs_neg,div_eq_mul_inv]
    have:=bmul (bmul (bmul (hm2 i) (show |θ|≤1 by rw[abs_of_nonneg hθ0]; linarith)) (hχ i)) (show |(2:ℝ)⁻¹|≤1/2 by norm_num); linarith)
   linarith
  have a2:|1/9 *∑i,m i*(1+(L-θ*H i X)^2)|≤4/3:=by have:=bmul (show |(1/9:ℝ)|≤1/9 by norm_num) (bsum3 fun i=>bmul (hm2 i) (hq2 i)); linarith
  have a3:|1-2*sg (hb fun i=>H i X)|≤1:=by rw[abs_le]; constructor<;>linarith
  have hMa:|sg (hb fun i=>H i X)*(1-sg (hb fun i=>H i X))|≤ sg (hb fun i=>H i X)*(1-sg (hb fun i=>H i X)):=(abs_of_nonneg hM0).le
  have:=badd (bmul (show |-(sg (hb fun i=>H i X)*(1-sg (hb fun i=>H i X)))|≤_ from(abs_neg _).le.trans hMa) a1)
   (bmul (bmul (show |(1/2:ℝ)|≤1/2 by norm_num) (bmul hMa a3)) a2)
  linarith
 ·have a1:=bsub zd zu
  rw[sub_sub_sub_cancel_right] at a1
  have hMa:|-(sg (hb fun i=>H i X)*(1-sg (hb fun i=>H i X)))*(1/3)|≤ sg (hb fun i=>H i X)*(1-sg (hb fun i=>H i X))*(1/3):=by rw[abs_mul,abs_neg,abs_of_nonneg hM0]; norm_num
  refine(bmul hMa a1).trans ?_
  have:=mul_nonneg hM0 (mul_nonneg h0C (by linarith:0≤B1+B2+Λ+Sp))
  nlinarith
 ·have hh:=mono e6 (Ps_diff Ku (hS_cp hSp hU' i j).1 (hS_cp hSp hU' i j).2 Kd)
  refine bmul ?_ hh
  refine Hu.dev (h:=fun i=>H i X) hd (Hu.avg fun k=>?_) (Hu.avg fun k=>Hu.mem _ k)
  obtain⟨n,e⟩:=cp_val (fun i=>H i X) i j k
  rw[e]; exact Hu.mem (fun i=>H i X) n
 ·unfold al; rw[add_sub_cancel_left]
  have:|aR (S i X)|≤2:=by unfold aR; have:=bsub (Real.abs_cos_le_one (S i X)) (Real.abs_sin_le_one (2*S i X)); linarith
  have:=bmul (le_refl |ε|) this; linarith
end
end FV
end
section
namespace FV
lemma sg_sub (a b:ℝ):sg a-sg b=sg a*(1-sg b)*(1-Real.exp (a-b)):=by unfold sg; rw[Real.exp_sub]; have:=Real.exp_pos a; have:=Real.exp_pos b; field_simp; ring
lemma sg_ratio {a b:ℝ} (h:a≤ b):sg a≤Real.exp (b-a)*sg b:=by
 unfold sg; rw[Real.exp_sub,←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
 have pa:=Real.exp_pos a; have pb:=Real.exp_pos b
 rw[div_mul_eq_mul_div,le_div_iff₀ pa]; nlinarith[Real.exp_le_exp.2 h]
lemma sg_ratio' {a b:ℝ} (h:a≤ b):1-sg b≤Real.exp (b-a)*(1-sg a):=by
 have e:∀t,1-sg t=Real.exp t/(1+Real.exp t):=fun t=>by unfold sg; have:=Real.exp_pos t; field_simp; ring
 rw[e,e,Real.exp_sub]; have pa:=Real.exp_pos a; have pb:=Real.exp_pos b
 rw[div_mul_div_comm,mul_comm (Real.exp b) (Real.exp a),mul_div_mul_left _ _ pa.ne']
 exact div_le_div_of_nonneg_left pb.le (by positivity) (by have:=Real.exp_le_exp.2 h; linarith)
lemma MM_ratio (a b:ℝ):MM a≤Real.exp |b-a| * MM b:=by
 unfold MM
 have pa:=sg_pos a; have la:=sg_lt a; have pb:=sg_pos b; have lb:=sg_lt b
 rcases le_total a b with h | h
 ·rw[abs_of_nonneg (by linarith)]
  have h1:=sg_ratio h; have h2:=sg_anti h
  have:(1-sg a)≤1-sg b:=by linarith
  calc
   sg a*(1-sg a)≤(Real.exp (b-a)*sg b)*(1-sg b):=mul_le_mul h1 this (by linarith) (by positivity)
   _=_:=by ring
 ·rw[abs_of_nonpos (by linarith),neg_sub]
  have h1:=sg_ratio' h; have h2:=sg_anti h
  calc
   sg a*(1-sg a)≤ sg b*(Real.exp (a-b)*(1-sg b)):=mul_le_mul h2 h1 (by linarith) pb.le
   _=_:=by ring
lemma switch_facts {lo hi:ℝ} {t t':ℝ} (h1:lo≤ t) (h2:t≤ hi) (h1':lo≤ t') (h2':t'≤ hi) :
  0≤ sg lo-sg hi∧sg lo-sg hi≤1∧MM t'≤3*MM t+3*((sg lo-sg hi)*(hi-lo))∧sg lo-sg hi≤8*MM t+(sg lo-sg hi)*(hi-lo) ∧
  MM t*(hi-lo)≤MM t+3*((sg lo-sg hi)*(hi-lo))∧(1/60≤ hi-lo→ MM t≤12000*((sg lo-sg hi)*(hi-lo))):=by
 have hV:0≤ hi-lo:=by linarith
 have d0:0≤ sg lo-sg hi:=by have:=sg_anti (h1.trans h2); linarith
 have key:∀t,lo≤ t→ t≤ hi→ MM t*(1-Real.exp (-((hi-lo)/2)))≤ sg lo-sg hi:=fun t h1 h2=>by
  have pt:=sg_pos t; have lt:=sg_lt t
  have fin:∀x,(hi-lo)/2≤ x→ 1-Real.exp (-((hi-lo)/2))≤1-Real.exp (-x):=fun x hx=>by have:=Real.exp_le_exp.2 (neg_le_neg hx); linarith
  have nn:0≤1-Real.exp (-((hi-lo)/2)):=by have:=Real.exp_le_one_iff.2 (show -((hi-lo)/2)≤0 by linarith); linarith
  rcases le_total ((hi-lo)/2) (hi-t) with h | h
  ·have e:=sg_sub t hi
   have a:=sg_anti h1; have b:=sg_anti h2; have lh:=sg_lt hi
   have:MM t*(1-Real.exp (-((hi-lo)/2)))≤ sg t*(1-sg hi)*(1-Real.exp (t-hi)):=by
    rw[show t-hi = -(hi-t) by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) pt.le) (fin _ h) nn (mul_nonneg pt.le (by linarith))
   linarith
  ·have e:=sg_sub lo t
   have a:=sg_anti h1; have b:=sg_anti h2; have pl:=sg_pos lo
   have:MM t*(1-Real.exp (-((hi-lo)/2)))≤ sg lo*(1-sg t)*(1-Real.exp (lo-t)):=by
    rw[show lo-t = -(t-lo) by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right a (by linarith)) (fin _ (by linarith)) nn (mul_nonneg pl.le (by linarith))
   linarith
 have M0:=MM_pos t; have M0':=MM_pos t'
 have d1:sg lo-sg hi≤1:=by have:=sg_lt lo; have:=sg_pos hi; linarith
 set d:=sg lo-sg hi with hd
 set V:=hi-lo with hVd
 rcases le_total 1 V with hc | hc
 ·have ex:Real.exp (-(V/2))≤2/3:=by
   rw[Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
   have:=Real.add_one_le_exp (V/2); linarith
  have k1:MM t≤3*d:=by nlinarith[key t h1 h2]
  have k2:MM t'≤3*d:=by nlinarith[key t' h1' h2']
  have dV:d≤ d*V:=by nlinarith
  refine⟨d0,d1,by linarith,by linarith,by nlinarith,fun _=>by linarith⟩
 ·have ex:Real.exp (-(V/2))≤1-V/3:=by
   rw[Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by linarith)]
   have h:=Real.quadratic_le_exp_of_nonneg (show 0≤V/2 by linarith)
   refine le_trans ?_ h
   rw[inv_le_comm₀ (by linarith) (by positivity),inv_eq_one_div,div_le_iff₀ (by positivity)]
   nlinarith[mul_nonneg hV (sub_nonneg.2 hc),mul_nonneg (mul_nonneg hV hV) (sub_nonneg.2 hc)]
  have k1:MM t*V≤3*d:=by nlinarith[key t h1 h2]
  have dV0:0≤ d*V:=by positivity
  have e3:Real.exp 1≤3:=by have:=Real.exp_one_lt_d9; linarith
  have r1:MM t'≤3*MM t:=by
   have h:=MM_ratio t' t
   have:Real.exp |t-t'|≤3:=(Real.exp_le_exp.2 (abs_le.2 ⟨by linarith,by linarith⟩)).trans e3
   nlinarith
  have r2:d≤8*MM t:=by
   have e:=sg_sub lo hi
   have a:=sg_ratio h1; have b:=sg_ratio' h2
   have pt:=sg_pos t; have lt:=sg_lt t; have ph:=sg_lt hi
   have e':Real.exp (t-lo)*Real.exp (hi-t)=Real.exp V:=by rw[←Real.exp_add]; congr 1; ring
   have c1:sg lo*(1-sg hi)≤Real.exp V*MM t:=by
    calc
     sg lo*(1-sg hi)≤(Real.exp (t-lo)*sg t)*(Real.exp (hi-t)*(1-sg t)):=mul_le_mul a b (by linarith) (by positivity)
     _=(Real.exp (t-lo)*Real.exp (hi-t))*MM t:=by unfold MM; ring
     _=_:=by rw[e']
   have c2:1-Real.exp (lo-hi)≤1:=by have:=Real.exp_pos (lo-hi); linarith
   have c3:0≤ sg lo*(1-sg hi):=mul_nonneg (sg_pos _).le (by linarith)
   have c4:Real.exp V≤3:=(Real.exp_le_exp.2 hc).trans e3
   have:d≤ sg lo*(1-sg hi):=by rw[hd,e]; nlinarith
   nlinarith
  refine⟨d0,d1,by linarith,by linarith,by nlinarith,fun hv=>?_⟩
  have:MM t*V*V≤3*d*V:=mul_le_mul_of_nonneg_right k1 hV
  have:MM t*(1/3600)≤MM t*(V*V):=mul_le_mul_of_nonneg_left (by nlinarith) M0.le
  nlinarith
lemma dA_add (f g:Fin 3→ℝ) (c:ℝ) (i):dA (fun l=>c*f l+g l) i=c*dA f i+dA g i:=by
 obtain⟨j,k,e⟩:∃j k,oth i=[j,k]:=by fin_cases i<;>exact⟨_,_,rfl⟩
 simp[dA,e]; ring
lemma selection {h w:Fin 3→ℝ} {S:ℝ} {a b:Fin 3} (ha:∀i,h a≤ h i) (hb:∀i,h i≤ h b)
  (hw:∀i j,h i≤ h j→(h j-h i)/2≤ w i-w j) :
  1/3 *∑i,(sg (h i)-S)*dA w i≤-((sg (h a)-sg (h b))*(h b-h a))/12:=by
 have e:1/3 *∑i,(sg (h i)-S)*dA w i = -(1/6)*((sg (h 0)-sg (h 1))*(w 0-w 1)+(sg (h 0)-sg (h 2))*(w 0-w 2)+(sg (h 1)-sg (h 2))*(w 1-w 2)):=by simp[Fin.sum_univ_three,dA,oth]; ring
 have nn:∀i j,0≤(sg (h i)-sg (h j))*(w i-w j):=fun i j=>by
  rcases le_total (h i) (h j) with hh | hh
  ·have:=hw i j hh; exact mul_nonneg (by linarith[sg_anti hh]) (by linarith)
  ·have:=hw j i hh; exact mul_nonneg_of_nonpos_of_nonpos (by linarith[sg_anti hh]) (by linarith)
 have main:(sg (h a)-sg (h b))*((h b-h a)/2)≤(sg (h a)-sg (h b))*(w a-w b):=
  mul_le_mul_of_nonneg_left (hw a b (ha b)) (by linarith[sg_anti (ha b)])
 have sw:∀i j,(sg (h i)-sg (h j))*(w i-w j)=(sg (h j)-sg (h i))*(w j-w i):=fun i j=>by ring
 rw[e]
 have n01:=nn 0 1; have n02:=nn 0 2; have n12:=nn 1 2
 have s01:=sw 0 1; have s02:=sw 0 2; have s12:=sw 1 2
 have:(sg (h a)-sg (h b))*(w a-w b)≤(sg (h 0)-sg (h 1))*(w 0-w 1)+(sg (h 0)-sg (h 2))*(w 0-w 2)+(sg (h 1)-sg (h 2))*(w 1-w 2):=by fin_cases a<;>fin_cases b<;>simp only[Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,sub_self,zero_mul]<;>linarith
 nlinarith
end FV
end
section
namespace FV
structure Par where
 ε:ℝ
 C:ℝ
 cu:ℝ
 cd:ℝ
 Ku:Cor 1 ε C cu
 Kd:Cor 2 ε C cd
 c:ℝ
 L:ℝ
 B:ℝ
 κ:ℝ
 c0:0<c
 cu1:c≤ cu
 cu2:cu≤C*ε
 cd1:c≤-cd
 cd2:-cd≤C*ε
 e0:0<ε
 e1:C*ε≤1/10^14
 e2:2*ε≤C*ε
 L0:0<L
 L1:L≤1/2
 hB:B=c*(1/10^11)*L/100
 hL:∀x,0≤ x→ L*x≤1/10^11+B/100*Real.exp (1/1000*x)
 κ0:0<κ
 κ1:60*κ*3003≤B/100
lemma Cor.mono {r ε C C' k:ℝ} (h:C≤C') (h0:0<ε) (X:Cor r ε C k):Nonempty (Cor r ε C' k):=by
 have hh:C*ε≤C'*ε:=mul_le_mul_of_nonneg_right h h0.le
 exact⟨⟨X.W,X.W1,X.W2,X.p,X.p1,X.p2,X.hW,X.hp,fun l s=>(X.bW l s).trans hh,fun l i s=>(X.bW1 l i s).trans hh,fun l i j s=>(X.bW2 l i j s).trans hh,
  fun l s=>(X.bp l s).trans hh,fun l i s=>(X.bp1 l i s).trans hh,fun l i j s=>(X.bp2 l i j s).trans hh,X.sW,X.e1,X.e2⟩⟩
theorem exists_par:Nonempty Par:=by
 obtain⟨C,c0,hC,hc0,ε0,he0,h⟩:=currents
 set C':=max C 2
 have hC2:(2:ℝ)≤C':=le_max_right _ _
 have hCC:C≤C':=le_max_left _ _
 set ε:=min ε0 (1/10^14/C')
 have e0:0<ε:=lt_min he0 (by positivity)
 obtain⟨cu,cd,a1,a2,a3,a4,⟨Ku⟩,⟨Kd⟩⟩:=h ε e0 (min_le_left _ _)
 obtain⟨Ku'⟩:=Ku.mono hCC e0
 obtain⟨Kd'⟩:=Kd.mono hCC e0
 have hh:C*ε≤C'*ε:=mul_le_mul_of_nonneg_right hCC e0.le
 have e1:C'*ε≤1/10^14:=by
  calc
   C'*ε≤C'*(1/10^14/C'):=mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
   _=_:=by field_simp
 set c:=c0*ε^3
 have c0':0<c:=by positivity
 have c1:c≤1:=by linarith
 set b:=c*(1/10^11)*(1/1000)^2/(2*10^4) with hb
 have b0:0<b:=by positivity
 have b1:b≤1:=by rw[hb]; linarith
 set L:=4*b/10^11 with hLd
 have L0:0<L:=by positivity
 refine⟨⟨ε,C',cu,cd,Ku',Kd',c,L,c*(1/10^11)*L/100,c*(1/10^11)*L/100/100/(60*3003),c0',a1,a2.trans hh,a3,a4.trans hh,e0,e1,
  mul_le_mul_of_nonneg_right hC2 e0.le,L0,by rw[hLd]; linarith,rfl,fun x hx=>?_,by positivity,le_of_eq (by ring)⟩⟩
 have q:=Real.quadratic_le_exp_of_nonneg (show 0≤1/1000*x by positivity)
 have q1:(1/1000*x)^2/2≤Real.exp (1/1000*x):=by linarith
 have s:x≤1/(4*b)+b*x^2:=by rw[div_add' _ _ _ (by positivity),le_div_iff₀ (by positivity)]; nlinarith[sq_nonneg (2*b*x-1)]
 have s1:=mul_le_mul_of_nonneg_left s L0.le
 have s2:L*(1/(4*b)+b*x^2)=1/10^11+c*(1/10^11)*L/100/100*((1/1000*x)^2/2):=by
  rw[mul_add]; congr 1
  ·rw[hLd]; field_simp
  ·rw[hb]; ring
 have s3:=mul_le_mul_of_nonneg_left q1 (show 0≤ c*(1/10^11)*L/100/100 by positivity)
 linarith
noncomputable def dl:ℝ:=1/10^11
noncomputable def vv (t:ℝ):ℝ:=-t+dl*(t+2*Real.log (1+Real.exp (-t)))
noncomputable def vv1 (t:ℝ):ℝ:=-1+dl*(1-2*sg t)
noncomputable def vv2 (t:ℝ):ℝ:=2*dl*MM t
noncomputable def vv3 (t:ℝ):ℝ:=-(2*dl*(MM t*(1-2*sg t)))
lemma vv_Vf:Vf vv vv1 vv2 vv3:=by
 refine⟨fun t=>?_,fun t=>?_,fun t=>?_,?_⟩
 ·have h1:=((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).const_add 1
  have h2:=h1.log (by simp only[Function.comp]; positivity)
  refine((hasDerivAt_neg t).add (((hasDerivAt_id' t).add (h2.const_mul 2)).const_mul dl)).congr_deriv ?_
  unfold vv1 sg; simp only[Function.comp,Real.exp_neg]; have:=Real.exp_pos t; field_simp; ring
 ·refine((((sg_d1 t).const_mul 2).const_sub 1).const_mul dl |>.const_add (-1)).congr_deriv ?_
  unfold vv2 MM; ring
 ·refine((MM_d1 t).const_mul (2*dl)).congr_deriv ?_
  unfold vv3; ring
 ·unfold vv3; have:=MM_cont; have:=sg_cont; fun_prop
lemma vv1_abs (t):|vv1 t|≤2:=by have:=sg_pos t; have:=sg_lt t; unfold vv1 dl; rw[abs_le]; constructor<;>linarith
lemma vv_slope {a b:ℝ} (h:a≤ b):(b-a)/2≤ vv a-vv b∧vv a-vv b≤2*(b-a):=by
 have cv:∀x,HasDerivAt vv (vv1 x) x:=vv_Vf.d1
 rcases h.eq_or_lt with rfl | h
 ·simp
 obtain⟨x,-,hx⟩:=exists_hasDerivAt_eq_slope vv vv1 h (fun x _=>(cv x).continuousAt.continuousWithinAt) (fun x _=>cv x)
 rw[eq_div_iff (by linarith)] at hx
 have:=sg_pos x; have:=sg_lt x
 have a1:vv1 x≤-(1/2):=by unfold vv1 dl; linarith
 have a2:=(abs_le.1 (vv1_abs x)).1
 constructor<;>nlinarith
set_option maxHeartbeats 800000 in
lemma current_term {L θ c e cu cd dv:ℝ} {h:Fin 3→ℝ} (hθ:0≤θ) (hh:∀i,|θ*h i|≤L) (hc:0≤ c) (h1:c≤ cu) (h2:cu≤ e) (h3:c≤-cd) (h4:-cd≤ e)
  (hd:∀i,|sg (h i)-sg (hb h)|≤ dv) :
  -(((1-sg (hb h))*cu+sg (hb h)*cd)/3 *∑l,(L+(L-θ*h l)*vv1 (h l)))≤-(c*dl*L)+e*(20*L*MM (hb h)+4*L*dv):=by
 have L0:0≤L:=(abs_nonneg _).trans (hh 0)
 have dv0:0≤ dv:=(abs_nonneg _).trans (hd 0)
 set S:=sg (hb h) with hS
 have S0:=sg_pos (hb h); have S1:=sg_lt (hb h); rw[←hS] at S0 S1
 have hM:MM (hb h)=S*(1-S):=rfl
 have d0:0<dl:=by unfold dl; norm_num
 have d1:dl≤1:=by unfold dl; norm_num
 have eT:∀l,L+(L-θ*h l)*vv1 (h l)=θ*h l+dl*(L-θ*h l)*(1-2*sg (h l)):=fun l=>by unfold vv1; ring
 simp only[eT]
 set T:=∑l,(θ*h l+dl*(L-θ*h l)*(1-2*sg (h l))) with hT
 have rng:∀l,0≤L-θ*h l∧L-θ*h l≤2*L:=fun l=>by have:=abs_le.1 (hh l); constructor<;>linarith
 have T3:|T|≤9*L:=by
  have:=bsum3 (a:=fun l=>θ*h l+dl*(L-θ*h l)*(1-2*sg (h l))) (A:=3*L) fun l=>by
   have s:=sg_pos (h l); have s':=sg_lt (h l)
   have:=badd (hh l) (bmul (bmul (show |dl|≤1 by rwa [abs_of_pos d0]) (show |L-θ*h l|≤2*L by rw[abs_of_nonneg (rng l).1]; exact(rng l).2)) (show |1-2*sg (h l)|≤1 by rw[abs_le]; constructor<;>linarith))
   linarith
  linarith
 have hbs:θ*h 0+θ*h 1+θ*h 2=3*(θ*hb h):=by simp only[hb,Fin.sum_univ_three]; ring
 have M0:=MM_pos (hb h)
 have ee:0≤ e:=by linarith
 have mm:∀l,|(L-θ*h l)*(sg (h l)-S)|≤2*L*dv:=fun l=>bmul (by rw[abs_of_nonneg (rng l).1]; exact(rng l).2) (hd l)
 have m0:=abs_le.1 (mm 0); have m1:=abs_le.1 (mm 1); have m2:=abs_le.1 (mm 2)
 have hTe:T=3*(θ*hb h)+dl*((3*L-3*(θ*hb h))*(1-2*S)-2*((L-θ*h 0)*(sg (h 0)-S)+(L-θ*h 1)*(sg (h 1)-S)+(L-θ*h 2)*(sg (h 2)-S))):=by rw[hT,Fin.sum_univ_three]; linear_combination (1-dl*(1-2*S))*hbs
 have hz:|θ*hb h|≤L:=by
  have a0:=abs_le.1 (hh 0); have a1:=abs_le.1 (hh 1); have a2:=abs_le.1 (hh 2)
  rw[abs_le]; constructor<;>linarith
 have hz':=abs_le.1 hz
 set z:=θ*hb h
 set E:=(L-θ*h 0)*(sg (h 0)-S)+(L-θ*h 1)*(sg (h 1)-S)+(L-θ*h 2)*(sg (h 2)-S)
 have hE:|E|≤6*L*dv:=by rw[abs_le]; constructor<;>linarith
 have hE':=abs_le.1 hE
 have hT3:=abs_le.1 T3
 have LM:0≤L*MM (hb h):=by positivity
 have Ld:0≤L*dv:=by positivity
 rcases le_total 0 (hb h) with hp | hp
 ·have z0:0≤ z:=mul_nonneg hθ hp
  have S2:S≤1/2:=by
   have:=sg_anti hp; have e:sg 0=1/2:=by unfold sg; norm_num
   rw[e] at this; exact this
  have S3:S≤2*MM (hb h):=by rw[hM]; nlinarith
  have LS:L*S≤L*(2*MM (hb h)):=mul_le_mul_of_nonneg_left S3 L0
  have T1:3*dl*L-12*L*MM (hb h)-12*L*dv≤T:=by
   have x1:(3*L-3*z)*(1-2*S)-2*E≥3*L-3*z-12*L*MM (hb h)-12*L*dv:=by nlinarith[mul_nonneg z0 S0.le]
   have x2:=mul_le_mul_of_nonneg_left x1 d0.le
   have x3:dl*(12*L*MM (hb h)+12*L*dv)≤1*(12*L*MM (hb h)+12*L*dv):=mul_le_mul_of_nonneg_right d1 (by linarith)
   have x4:dl*z≤1*z:=mul_le_mul_of_nonneg_right d1 z0
   rw[hTe]; linarith
  have g1:(1-S)*cu+S*cd=cu-S*(cu-cd):=by ring
  have g2:S*(cu-cd)≤2*MM (hb h)*(2*e):=mul_le_mul S3 (by linarith) (by linarith) (by linarith)
  have g3:0≤S*(cu-cd):=mul_nonneg S0.le (by linarith)
  have g4:S*(cu-cd)*T≤4*e*MM (hb h)*(9*L):=by
   calc
    S*(cu-cd)*T≤S*(cu-cd)*(9*L):=mul_le_mul_of_nonneg_left hT3.2 g3
    _≤_:=mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have g5:cu*(3*dl*L-12*L*MM (hb h)-12*L*dv)≤ cu*T:=mul_le_mul_of_nonneg_left T1 (by linarith)
  have g6:cu*(12*L*MM (hb h)+12*L*dv)≤ e*(12*L*MM (hb h)+12*L*dv):=mul_le_mul_of_nonneg_right h2 (by linarith)
  have g7:c*(3*dl*L)≤ cu*(3*dl*L):=mul_le_mul_of_nonneg_right h1 (by positivity)
  rw[g1]; have:0≤ e*(L*MM (hb h)):=by positivity
  linarith
 ·have z0:z≤0:=mul_nonpos_of_nonneg_of_nonpos hθ hp
  have S2:1/2≤S:=by
   have:=sg_anti hp; have e:sg 0=1/2:=by unfold sg; norm_num
   rw[e] at this; exact this
  have S3:1-S≤2*MM (hb h):=by rw[hM]; nlinarith
  have LS:L*(1-S)≤L*(2*MM (hb h)):=mul_le_mul_of_nonneg_left S3 L0
  have T1:T≤-(3*dl*L)+12*L*MM (hb h)+12*L*dv:=by
   have x1:(3*L-3*z)*(1-2*S)-2*E≤-(3*L-3*z)+24*L*MM (hb h)+12*L*dv:=by nlinarith[mul_nonneg (neg_nonneg.2 z0) (sub_nonneg.2 S1.le)]
   have x2:=mul_le_mul_of_nonneg_left x1 d0.le
   have x3:dl*(24*L*MM (hb h)+12*L*dv)≤1/2*(24*L*MM (hb h)+12*L*dv):=mul_le_mul_of_nonneg_right (by unfold dl; norm_num) (by linarith)
   have x4:0≤ dl*(-z):=mul_nonneg d0.le (by linarith)
   rw[hTe]; linarith
  have g1:(1-S)*cu+S*cd = -((-cd)-(1-S)*(cu-cd)):=by ring
  have g2:(1-S)*(cu-cd)≤2*MM (hb h)*(2*e):=mul_le_mul S3 (by linarith) (by linarith) (by linarith)
  have g3:0≤(1-S)*(cu-cd):=mul_nonneg (by linarith) (by linarith)
  have g4:(1-S)*(cu-cd)*(-T)≤4*e*MM (hb h)*(9*L):=by
   calc
    (1-S)*(cu-cd)*(-T)≤(1-S)*(cu-cd)*(9*L):=mul_le_mul_of_nonneg_left (by linarith[hT3.1]) g3
    _≤_:=mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have g5:(-cd)*T≤(-cd)*(-(3*dl*L)+12*L*MM (hb h)+12*L*dv):=mul_le_mul_of_nonneg_left T1 (by linarith)
  have g6:(-cd)*(12*L*MM (hb h)+12*L*dv)≤ e*(12*L*MM (hb h)+12*L*dv):=mul_le_mul_of_nonneg_right h4 (by linarith)
  have g7:c*(3*dl*L)≤(-cd)*(3*dl*L):=mul_le_mul_of_nonneg_right h3 (by positivity)
  rw[g1]; have:0≤ e*(L*MM (hb h)):=by positivity
  linarith
end FV
end
section
namespace FV
lemma sn1 {M dv Q L e:ℝ} (M0:0≤M) (d0:0≤ dv) (Q0:0≤Q) (f1:dv≤8*M+Q) (L0:0<L) (L1:L≤1/2) (he:0≤ e) (he1:e≤1/10^14) :
  e*(20*L*M+4*L*dv)≤1/10^14*(56*M+4*Q):=by
 have a1:L*M≤1*M:=mul_le_mul_of_nonneg_right (by linarith) M0
 have a2:L*dv≤1*dv:=mul_le_mul_of_nonneg_right (by linarith) d0
 exact mul_le_mul he1 (by linarith) (by positivity) (by norm_num)
lemma sn2 {M Q e:ℝ} (M0:0≤M) (Q0:0≤Q) (he:0≤ e) (he1:e≤1/10^14) :
  60*e*(6*dl*(M+Q)+6*dl*(M+Q))≤1/10^14*(M+Q):=by
 have a:e*(M+Q)≤1/10^14*(M+Q):=mul_le_mul_of_nonneg_right he1 (by linarith)
 have b:=mul_nonneg he (add_nonneg M0 Q0)
 unfold dl; linarith
lemma sn3 {M dv V Q G LR L e:ℝ} (M0:0≤M) (M1:M≤1/4) (d0:0≤ dv) (d1:dv≤1) (V0:0≤V) (Q0:0≤Q) (hQ:Q=dv*V)
  (f1:dv≤8*M+Q) (f2:M*V≤M+3*Q) (L0:0<L) (L1:L≤1/2) (he:0≤ e) (he1:e≤1/10^14) (LR0:0≤LR) (hG:G=LR*(M+dv)) :
  300*e*(M+dv)*(2+6*dl*(M+Q)+L+(LR+2*V))≤300/10^14*(40*M+20*Q+G):=by
 have a:(M+dv)*(2+6*dl*(M+Q)+L+(LR+2*V))≤40*M+20*Q+G:=by
  have a1:(M+dv)*(2+L)≤(9*M+Q)*3:=mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have a2:(M+dv)*(6*dl*(M+Q))≤2*(M+Q):=by
   have:6*dl*(M+Q)≤1*(M+Q):=mul_le_mul_of_nonneg_right (by unfold dl; norm_num) (by linarith)
   have h6:0≤6*dl*(M+Q):=by unfold dl; positivity
   exact mul_le_mul (by linarith) (by linarith) h6 (by norm_num)
  have a3:(M+dv)*(2+6*dl*(M+Q)+L+(LR+2*V))=(M+dv)*(2+L)+(M+dv)*(6*dl*(M+Q))+(G+2*(M*V)+2*Q):=by rw[hG,hQ]; ring
  rw[a3]; linarith
 have h0:0≤(M+dv)*(2+6*dl*(M+Q)+L+(LR+2*V)):=by unfold dl; positivity
 calc
  _=300*(e*((M+dv)*(2+6*dl*(M+Q)+L+(LR+2*V)))):=by ring
  _≤300*(1/10^14*(40*M+20*Q+G)):=by gcongr
  _=_:=by ring
lemma sn4 {M V Q R L B κ Y1 Y2:ℝ} (M0:0≤M) (Q0:0≤Q) (R0:0≤R) (L1:L≤1/2) (Y11:1≤Y1) (Y21:1≤Y2) (yR:R≤1000*Y1) (yV:V≤1000*Y2)
  (κ0:0<κ) (κ1:60*κ*3003≤B/100) (κ2:κ≤1/10^20) :
  60*κ*(2+6*dl*(M+Q)+L+(L*R+2*V))≤B/100*(Y1+Y2)+1/10^14*(M+Q):=by
 have a1:L*R≤1*R:=mul_le_mul_of_nonneg_right (by linarith) R0
 have a2:2+L+(L*R+2*V)≤3003*(Y1+Y2):=by linarith
 have a3:=mul_le_mul_of_nonneg_left a2 (show 0≤60*κ by positivity)
 have a4:=mul_le_mul_of_nonneg_right κ1 (show 0≤Y1+Y2 by linarith)
 have a5:κ*(M+Q)≤1/10^20*(M+Q):=mul_le_mul_of_nonneg_right κ2 (by linarith)
 have a6:60*κ*(2+6*dl*(M+Q)+L+(L*R+2*V))=60*κ*(2+L+(L*R+2*V))+360/10^11*(κ*(M+Q)):=by unfold dl; ring
 rw[a6]; linarith
lemma sn5 {M dv Q R L B LR G Y1:ℝ} (M0:0≤M) (M1:M≤1/4) (d0:0≤ dv) (d1:dv≤1) (f1:dv≤8*M+Q) (hR:LR=L*R) (LR0:0≤LR) (B0:0<B) (Y11:1≤Y1)
  (hLR:LR≤1/10^11+B/100*Y1) (hG:G=LR*(M+dv)):G≤1/10^11*(9*M+Q)+B/80*Y1∧L*(dv*R)≤G∧0≤G:=by
 have a:G≤(1/10^11+B/100*Y1)*(M+dv):=by rw[hG]; exact mul_le_mul_of_nonneg_right hLR (by linarith)
 have b:B/100*Y1*(M+dv)≤B/100*Y1*(5/4):=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
 refine⟨by linarith,?_,by rw[hG]; positivity⟩
 have:=mul_nonneg LR0 M0
 rw[hG,show L*(dv*R)=LR*dv by rw[hR]; ring]; linarith
lemma score_num {M dv V R L c e B κ Y1 Y2:ℝ} (M0:0≤M) (M1:M≤1/4) (d0:0≤ dv) (d1:dv≤1) (V0:0≤V) (R0:0≤R)
  (f1:dv≤8*M+dv*V) (f2:M*V≤M+3*(dv*V)) (L0:0<L) (L1:L≤1/2) (hc:0<c) (he:0≤ e) (he1:e≤1/10^14) (hce:c≤ e)
  (hB:B=c*(1/10^11)*L/100) (Y11:1≤Y1) (Y21:1≤Y2) (hLR:L*R≤1/10^11+B/100*Y1) (yR:R≤1000*Y1) (yV:V≤1000*Y2)
  (κ0:0<κ) (κ1:60*κ*3003≤B/100) :
  6*dl*(M+dv*V)+(-(c*dl*L)+e*(20*L*M+4*L*dv))+(L*(dv*R)-dv*V/12)
   + (60*κ*(2+6*dl*(M+dv*V)+L+(L*R+2*V))+60*e*(6*dl*(M+dv*V)+6*dl*(M+dv*V))+300*e*(M+dv)*(2+6*dl*(M+dv*V)+L+(L*R+2*V)))
   + 1/10^9*(-2*M+202*12000*(dv*V))+B*(2-Y1/4-Y2/4)≤-(B/10)*(1+Y1+Y2):=by
 have B0:0<B:=by rw[hB]; positivity
 have B1:B≤1/10^20:=by
  have:c*L≤(1/10^14)*1:=mul_le_mul (by linarith) (by linarith) L0.le (by norm_num)
  rw[hB]; linarith
 have hcL:c*dl*L=100*B:=by rw[hB]; unfold dl; ring
 have Q0:0≤ dv*V:=by positivity
 have LR0:0≤L*R:=by positivity
 have t1:=sn1 M0 d0 Q0 f1 L0 L1 he he1
 have t2:=sn2 M0 Q0 he he1
 have t3:=sn3 M0 M1 d0 d1 V0 Q0 rfl f1 f2 L0 L1 he he1 LR0 rfl
 have t4:=sn4 (V:=V) M0 Q0 R0 L1 Y11 Y21 yR yV κ0 κ1 (by linarith)
 obtain⟨t5,t6,t7⟩:=sn5 M0 M1 d0 d1 f1 rfl LR0 B0 Y11 hLR rfl
 have y1:B≤B*Y1:=le_mul_of_one_le_right B0.le Y11
 have y2:B≤B*Y2:=le_mul_of_one_le_right B0.le Y21
 rw[hcL]
 have t0:6*dl*(M+dv*V)=6/10^11*(M+dv*V):=by unfold dl; ring
 generalize e*(20*L*M+4*L*dv)=u1 at *
 generalize 60*e*(6*dl*(M+dv*V)+6*dl*(M+dv*V))=u2 at *
 generalize 300*e*(M+dv)*(2+6*dl*(M+dv*V)+L+(L*R+2*V))=u3 at *
 generalize 60*κ*(2+6*dl*(M+dv*V)+L+(L*R+2*V))=u4 at *
 generalize L*R*(M+dv)=G at *
 generalize L*(dv*R)=u5 at *
 rw[t0]; clear t0
 generalize dv*V=Q at *
 clear hB κ1 κ0 hLR f1 f2 hcL he1 hce LR0 yR yV
 have e1:B*(2-Y1/4-Y2/4)=2*B-B*Y1/4-B*Y2/4:=by ring
 have e2:-(B/10)*(1+Y1+Y2) = -(B/10)-B*Y1/10-B*Y2/10:=by ring
 have e3:B/100*(Y1+Y2)=B*Y1/100+B*Y2/100:=by ring
 have e4:B/80*Y1=B*Y1/80:=by ring
 rw[e1,e2]; rw[e3] at t4; rw[e4] at t5
 generalize B*Y1=b1 at *
 generalize B*Y2=b2 at *
 linarith
end FV
end
section
namespace FV
noncomputable def Par.Phi (P:Par) (θ:ℝ) (s h:Fin 3→ℝ):ℝ:=
 Bl P.Ku.W P.Ku.p P.Kd.W P.Kd.p P.L vv (fun t=>(P.L-θ*t)*vv1 t) s h+(-(1/10^9))*NN h+P.B*(YY (1/1000) s+YY (1/1000) h)
lemma Par.B0 (P:Par):0<P.B:=by rw[P.hB]; have:=P.c0; have:=P.L0; positivity
lemma extrema (h:Fin 3→ℝ):∃a b,(∀i,h a≤ h i)∧∀i,h i≤ h b:=by obtain⟨a,ha⟩:=Finite.exists_min h; obtain⟨b,hb⟩:=Finite.exists_max h; exact⟨a,b,ha,hb⟩
lemma Crd.co3S {L θ S H X gs gh m} (cr:Crd L θ S H X gs gh m) {Lm:ℝ} (h0:0≤Lm) (hm:∀i,m i≤4):Co3 S X gs (fun _=>0) 4 Lm:=
 ⟨cr.hS,cr.ss',fun i=>by rw[cr.ss]; exact hm i,fun _=>by rwa [abs_zero]⟩
lemma Crd.co3H {L θ S H X gs gh m} (cr:Crd L θ S H X gs gh m) {Lm:ℝ} (hm:∀i,0≤ m i∧m i≤2) (hχ:∀i,|L-θ*H i X|≤1) (hθ:|θ|≤Lm) :
  Co3 H X gh (fun i=>-(m i*θ*(L-θ*H i X)/2)) 4 Lm:=
 ⟨cr.hH,cr.hh',fun i=>by
  rw[cr.hh]; have:=sq_abs (L-θ*H i X); have:=hχ i; have:=abs_nonneg (L-θ*H i X); have:=hm i
  nlinarith,fun i=>by
  have:=bmul (bmul (show |m i|≤2 by rw[abs_of_nonneg (hm i).1]; exact(hm i).2) hθ) (hχ i)
  rw[abs_neg,abs_div,abs_two]; linarith⟩
lemma nn_part {h:Fin 3→ℝ} {a b:Fin 3} (ha:∀i,h a≤ h i) (hb':∀i,h i≤ h b) {N Q:ℝ} (Q0:0≤Q) (hQ:1/60≤ h b-h a→ MM (hb h)≤12000*Q)
  (n1:pp h≤1/1000→ 2*MM (hb h)≤N) (n2:-(200*MM (hb h))≤N):-(1/10^9)*N≤1/10^9*(-2*MM (hb h)+202*12000*Q):=by
 rcases le_total (pp h) (1/1000) with hp | hp
 ·have:=n1 hp; linarith
 ·have:1/60≤ h b-h a:=by
   by_contra hc; push Not at hc
   have hd:∀i j,(h i-h j)^2≤(1/60)^2:=fun i j=>by
    have:=ha i; have:=ha j; have:=hb' i; have:=hb' j
    exact sq_le_sq' (by linarith) (by linarith)
   have:=hd 0 1; have:=hd 0 2; have:=hd 1 2; unfold pp at hp; linarith
  have:=hQ this; linarith
set_option maxHeartbeats 1600000 in
theorem Par.score (P:Par) {θ:ℝ} {S H:Fin 3→ Cf→ℝ} {X:Cf} {gs gh:Fin 3→ Cf} {m:Fin 3→ℝ} (cr:Crd P.L θ S H X gs gh m)
  (hθ0:0≤θ) (hθ:θ≤P.κ) (hm:∀i,|m i-1|≤P.κ) (hh:∀i,|θ*H i X|≤P.L) {q:Fin 3→ℝ}
  (hq:∀i,|q i-(1+sg (H i X))*al P.ε (fun i=>S i X) i|≤P.κ) :
  ∃g l,HasGL (fun Y=>P.Phi θ (fun i=>S i Y) (fun i=>H i Y)) X g l ∧
   l +∑i,q i*(Av i (P.Phi θ) (fun i=>S i X) (fun i=>H i X)-P.Phi θ (fun i=>S i X) (fun i=>H i X)) ≤
    -(P.B/10)*(1+YY (1/1000) (fun i=>S i X)+YY (1/1000) (fun i=>H i X)):=by
 have L0:=P.L0; have L1:=P.L1; have B0:=P.B0; have e1:=P.e1; have c0:=P.c0; have ε0:=P.e0
 have κ1:P.κ≤1/10^14:=by
  have h1:=P.κ1; have h2:=P.hB; have h3:P.c*P.L≤1/10^14*1:=mul_le_mul (by linarith[P.cu1,P.cu2]) (by linarith) L0.le (by norm_num)
  rw[h2] at h1; linarith
 have hχ:∀i,|P.L-θ*H i X|≤1:=fun i=>by have:=abs_le.1 (hh i); rw[abs_le]; constructor<;>linarith
 have hm':∀i,0≤ m i∧m i≤2:=fun i=>by have:=abs_le.1 (hm i); constructor<;>linarith
 have hal:∀i,|al P.ε (fun i=>S i X) i-1|≤1/10^13:=fun i=>by
  have:|aR (S i X)|≤2:=by
   unfold aR
   have:=badd (Real.abs_cos_le_one (S i X)) ((abs_neg _).le.trans (Real.abs_sin_le_one (2*S i X))); rw[←sub_eq_add_neg] at this; linarith
  have:=bmul (abs_of_pos ε0).le this
  simp only[al,add_sub_cancel_left]; linarith[P.e2]
 have hq':∀i,1/2≤ q i∧q i≤5:=fun i=>by
  have a:=abs_le.1 (hq i); have b:=abs_le.1 (hal i); have:=sg_pos (H i X); have:=sg_lt (H i X)
  constructor<;>nlinarith
 obtain⟨s,hs⟩:∃s:Fin 3→ℝ,s=fun i=>S i X:=⟨_,rfl⟩
 obtain⟨h,hh'⟩:∃h:Fin 3→ℝ,h=fun i=>H i X:=⟨_,rfl⟩
 have hs':∀i,S i X=s i:=fun i=>by rw[hs]
 have hh2:∀i,H i X=h i:=fun i=>by rw[hh']
 obtain⟨a,b,ha,hb'⟩:=extrema h
 obtain⟨a',b',ha',hb''⟩:=extrema s
 have mean:h a≤ hb h∧hb h≤ h b:=by
  have a0:=ha 0; have a1:=ha 1; have a2:=ha 2; have b0:=hb' 0; have b1:=hb' 1; have b2:=hb' 2
  simp only[hb,Fin.sum_univ_three]; constructor<;>linarith
 have fac:=fun t=>switch_facts (t':=t) mean.1 mean.2
 obtain⟨d0,d1,-,f1,f2,f3⟩:=fac (hb h) mean.1 mean.2
 set dv:=sg (h a)-sg (h b) with hdv
 set V:=h b-h a with hV
 set R:=s b'-s a' with hR
 have V0:0≤V:=by linarith[ha b]
 have R0:0≤R:=by linarith[ha' b']
 have Q0:0≤ dv*V:=by positivity
 have M3:∀i,MM (h i)≤3*MM (hb h)+3*(dv*V):=fun i=>(fac (h i) (ha i) (hb' i)).2.2.1
 have hd:∀i j,|sg (h i)-sg (h j)|≤ dv:=fun i j=>by
  have a1:=sg_anti (ha i); have a2:=sg_anti (ha j); have b1:=sg_anti (hb' i); have b2:=sg_anti (hb' j)
  rw[abs_le]; constructor<;>linarith
 have hdS:∀i,|sg (h i)-sg (hb h)|≤ dv:=fun i=>by
  have a1:=sg_anti (ha i); have a2:=sg_anti mean.1; have b1:=sg_anti (hb' i); have b2:=sg_anti mean.2
  rw[abs_le]; constructor<;>linarith
 have hsR:∀i j,|s i-s j|≤R:=fun i j=>by have:=ha' i; have:=ha' j; have:=hb'' i; have:=hb'' j; rw[abs_le]; constructor<;>linarith
 have hvV:∀i j,|vv (h i)-vv (h j)|≤2*V:=fun i j=>by
  have:=ha i; have:=ha j; have:=hb' i; have:=hb' j
  rcases le_total (h i) (h j) with hc | hc
  ·have:=vv_slope hc; rw[abs_le]; constructor<;>linarith
  ·have:=vv_slope hc; rw[abs_le]; constructor<;>linarith
 have M0:=MM_pos (hb h)
 have dl0:0<dl:=by unfold dl; norm_num
 have b2:∀i,|vv2 (h i)|≤6*dl*(MM (hb h)+dv*V):=fun i=>by
  have:=mul_le_mul_of_nonneg_left (M3 i) dl0.le; have:=mul_pos dl0 (MM_pos (h i))
  unfold vv2; rw[abs_of_pos (by linarith)]; linarith
 have b3:∀i,|vv3 (h i)|≤6*dl*(MM (hb h)+dv*V):=fun i=>by
  have:=sg_pos (h i); have:=sg_lt (h i)
  have:=bmul (b2 i) (show |1-2*sg (h i)|≤1 by rw[abs_le]; constructor<;>linarith)
  rw[show vv3 (h i) = -(vv2 (h i)*(1-2*sg (h i))) by unfold vv3 vv2; ring,abs_neg]; linarith
 have hSp:∀i j,|(P.L*s i+vv (h i))-(P.L*s j+vv (h j))|≤P.L*R+2*V:=fun i j=>by
  have:=badd (bmul (abs_of_pos L0).le (hsR i j)) (hvV i j)
  rwa [show P.L*(s i-s j)+(vv (h i)-vv (h j))=(P.L*s i+vv (h i))-(P.L*s j+vv (h j)) by ring] at this
 obtain⟨g1,l1,hg1,D1⟩:=blend_drift cr P.Ku P.Kd (by linarith) (by linarith[P.e2]) (by rw[abs_of_pos ε0]; exact P.e2) vv_Vf P.L (by linarith) hθ0 hθ hm hχ
  (fun i=>vv1_abs (H i X)) (B2:=6*dl*(MM (hb h)+dv*V)) (B3:=6*dl*(MM (hb h)+dv*V)) (by simpa only[hh2] using b2) (by simpa only[hh2] using b3) (abs_of_pos L0).le
  (Sp:=P.L*R+2*V) (by simpa only[hh2,hs'] using hSp) (dv:=dv) (by simpa only[hh2] using hd) hq
 obtain⟨g2,l2,hg2,n1,n2⟩:=NN_drift (cr.co3H hm' hχ (show |θ|≤1/100 by rw[abs_of_nonneg hθ0]; linarith)) (fun i=>by
   rw[cr.hh]; have:=abs_le.1 (hm i); nlinarith[sq_nonneg (P.L-θ*H i X)]) (fun i=>⟨by linarith[(hq' i).1],(hq' i).2⟩)
  (A:=fun i=>Av i (fun _ h=>NN h) (fun i=>S i X) (fun i=>H i X)) (fun i=>by
   obtain⟨j,k,-,e⟩:=Av_eq i (fun _ h=>NN h) (fun i=>S i X) (fun i=>H i X)
   have nn:∀h,0≤NN h:=fun h=>mul_nonneg (MM_pos _).le (by have:=pp_nonneg h; positivity)
   rw[e]; have:=nn (cp (fun i=>H i X) i j); have:=nn (cp (fun i=>H i X) i k); positivity)
 obtain⟨g3,l3,hg3,y1⟩:=YY_drift (cr.co3S zero_le_one fun i=>by linarith[(hm' i).2]) (k:=1/1000) (by norm_num) le_rfl hq'
  (A:=fun i=>Av i (fun s _=>YY (1/1000) s) (fun i=>S i X) (fun i=>H i X)) (fun i=>Av_eq i _ _ _)
 obtain⟨g4,l4,hg4,y2⟩:=YY_drift (cr.co3H hm' hχ (show |θ|≤1 by rw[abs_of_nonneg hθ0]; linarith)) (k:=1/1000) (by norm_num) le_rfl hq'
  (A:=fun i=>Av i (fun _ h=>YY (1/1000) h) (fun i=>S i X) (fun i=>H i X)) (fun i=>Av_eq i _ _ _)
 refine⟨_,_,(hg1.add (hg2.cmul (-(1/10^9)))).add ((hg3.add hg4).cmul P.B),?_⟩
 have split:∀i,Av i (P.Phi θ) (fun i=>S i X) (fun i=>H i X)-P.Phi θ (fun i=>S i X) (fun i=>H i X) =
   (Av i (Bl P.Ku.W P.Ku.p P.Kd.W P.Kd.p P.L vv (fun t=>(P.L-θ*t)*vv1 t)) (fun i=>S i X) (fun i=>H i X) -
    Bl P.Ku.W P.Ku.p P.Kd.W P.Kd.p P.L vv (fun t=>(P.L-θ*t)*vv1 t) (fun i=>S i X) (fun i=>H i X))
   + (-(1/10^9))*(Av i (fun _ h=>NN h) (fun i=>S i X) (fun i=>H i X)-NN fun i=>H i X)
   + P.B*((Av i (fun s _=>YY (1/1000) s) (fun i=>S i X) (fun i=>H i X)-YY (1/1000) fun i=>S i X)
    + (Av i (fun _ h=>YY (1/1000) h) (fun i=>S i X) (fun i=>H i X)-YY (1/1000) fun i=>H i X)):=fun i=>by
  obtain⟨j,k,e⟩:∃j k,oth i=[j,k]:=by fin_cases i<;>exact⟨_,_,rfl⟩
  simp only[Av,e,Par.Phi,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; ring
 simp only[split]
 rw[←hs,←hh'] at *
 have esum:∀x y z w:Fin 3→ℝ,∑i,q i*(x i+(-(1/10^9))*y i+P.B*(z i+w i)) =∑i,q i*x i+(-(1/10^9)) *∑i,q i*y i+P.B*(∑i,q i*z i +∑i,q i*w i):=fun x y z w=>by simp only[Fin.sum_univ_three]; ring
 rw[esum]
 simp only[hh2] at D1
 have np:=nn_part ha hb' Q0 f3 n1 n2
 have cur:=current_term hθ0 (h:=h) (by simpa only[hh2] using hh) c0.le P.cu1 P.cu2 P.cd1 P.cd2 hdS
 have sel:1/3 *∑i,(sg (h i)-sg (hb h))*dA (fun l=>P.L*S l X+vv (h l)) i≤P.L*(dv*R)-dv*V/12:=by
  simp only[hs',dA_add]
  have a1:=selection (S:=sg (hb h)) ha hb' (w:=fun l=>vv (h l)) (fun i j hij=>(vv_slope hij).1)
  have a2:|∑i,(sg (h i)-sg (hb h))*dA s i|≤3*(dv*R):=bsum3 fun i=>bmul (hdS i) (dA_le hsR i)
  have a3:=mul_le_mul_of_nonneg_left (abs_le.1 a2).2 L0.le
  have a4:1/3 *∑i,(sg (h i)-sg (hb h))*(P.L*dA s i+dA (fun l=>vv (h l)) i)=1/3*(P.L *∑i,(sg (h i)-sg (hb h))*dA s i)+1/3 *∑i,(sg (h i)-sg (hb h))*dA (fun l=>vv (h l)) i:=by simp only[Fin.sum_univ_three]; ring
  rw[a4,hdv,hV]; rw[hdv] at a3; linarith
 have cv:1/6 *∑l,vv2 (h l)*(1+(P.L-θ*h l)^2)≤6*dl*(MM (hb h)+dv*V):=by
  have:∀l,vv2 (h l)*(1+(P.L-θ*h l)^2)≤6*dl*(MM (hb h)+dv*V)*2:=fun l=>by
   have h1:=hχ l; rw[hh2] at h1
   have h2:(P.L-θ*h l)^2≤1:=by rw[←sq_abs]; nlinarith[abs_nonneg (P.L-θ*h l)]
   exact mul_le_mul ((le_abs_self _).trans (b2 l)) (by linarith) (by positivity) (by positivity)
  rw[Fin.sum_univ_three]; linarith[this 0,this 1,this 2]
 have Y11:=one_le_YY (show(0:ℝ)≤1/1000 by norm_num) s
 have Y21:=one_le_YY (show(0:ℝ)≤1/1000 by norm_num) h
 have yR:=YY_ge (show(0:ℝ)≤1/1000 by norm_num) s b' a'
 have yV:=YY_ge (show(0:ℝ)≤1/1000 by norm_num) h b a
 rw[abs_of_nonneg R0] at yR; rw[abs_of_nonneg V0] at yV
 have xR:=Real.add_one_le_exp (1/1000*(s b'-s a')); have xV:=Real.add_one_le_exp (1/1000*(h b-h a))
 have num:=score_num M0.le (MM_le (hb h)) d0 d1 V0 R0 f1 f2 L0 L1 c0 (by linarith[P.e2]) e1 (P.cu1.trans P.cu2) P.hB Y11 Y21
  ((P.hL R R0).trans (by have:=mul_le_mul_of_nonneg_left yR (show 0≤P.B/100 by positivity); exact add_le_add le_rfl this)) (by linarith only[yR,xR,hR]) (by linarith only[yV,xV,hV]) P.κ0 P.κ1
 have D2:=(abs_le.1 D1).2
 have y3:=mul_le_mul_of_nonneg_left (add_le_add y1 y2) B0.le
 linarith
end FV
end
section
namespace FV
noncomputable def EE (c4 A θ h:ℝ):ℝ:=c4*(A*(h+2*Real.log (1+Real.exp (-h)))-θ*h^2/2)
noncomputable def EE1 (c4 A θ h:ℝ):ℝ:=c4*(A*(1-2*sg h)-θ*h)
noncomputable def EE2 (c4 A θ h:ℝ):ℝ:=c4*(2*A*MM h-θ)
noncomputable def EE3 (c4 A h:ℝ):ℝ:=-(2*c4*A*(MM h*(1-2*sg h)))
lemma EE_d1 (c4 A θ t:ℝ):HasDerivAt (EE c4 A θ) (EE1 c4 A θ t) t:=by
 have h1:=((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).const_add 1
 have h2:=h1.log (by simp only[Function.comp]; positivity)
 refine(((((hasDerivAt_id' t).add (h2.const_mul 2)).const_mul A).sub (((hasDerivAt_id' t).pow 2).const_mul θ |>.div_const 2)).const_mul c4).congr_deriv ?_
 unfold EE1 sg; simp only[Function.comp,Real.exp_neg]; have:=Real.exp_pos t; field_simp; ring
lemma EE_d2 (c4 A θ t:ℝ):HasDerivAt (EE1 c4 A θ) (EE2 c4 A θ t) t:=by
 refine(((((sg_d1 t).const_mul 2).const_sub 1).const_mul A).sub ((hasDerivAt_id' t).const_mul θ) |>.const_mul c4).congr_deriv ?_
 unfold EE2 MM; ring
lemma EE_d3 (c4 A θ t:ℝ):HasDerivAt (EE2 c4 A θ) (EE3 c4 A t) t:=by
 refine((((MM_d1 t).const_mul (2*A)).sub_const θ).const_mul c4).congr_deriv ?_
 unfold EE3; ring
noncomputable def ff (c4 A θ h:ℝ):ℝ:=Real.exp (EE c4 A θ h)
noncomputable def ff1 (c4 A θ h:ℝ):ℝ:=EE1 c4 A θ h*ff c4 A θ h
noncomputable def ff2 (c4 A θ h:ℝ):ℝ:=(EE2 c4 A θ h+EE1 c4 A θ h^2)*ff c4 A θ h
noncomputable def ff3 (c4 A θ h:ℝ):ℝ:=(EE3 c4 A h+3*(EE1 c4 A θ h*EE2 c4 A θ h)+EE1 c4 A θ h^3)*ff c4 A θ h
lemma ff_d1 (c4 A θ t:ℝ):HasDerivAt (ff c4 A θ) (ff1 c4 A θ t) t:=(EE_d1 c4 A θ t).exp.congr_deriv (by unfold ff1 ff; ring)
lemma ff_Vf (c4 A θ:ℝ):Vf (ff c4 A θ) (ff1 c4 A θ) (ff2 c4 A θ) (ff3 c4 A θ):=by
 refine⟨ff_d1 c4 A θ,fun t=>?_,fun t=>?_,?_⟩
 ·refine((EE_d2 c4 A θ t).mul (ff_d1 c4 A θ t)).congr_deriv ?_
  unfold ff2 ff1; ring
 ·refine(((EE_d3 c4 A θ t).add ((EE_d2 c4 A θ t).pow 2)).mul (ff_d1 c4 A θ t)).congr_deriv ?_
  unfold ff3 ff1; simp only[Pi.add_apply,Pi.pow_apply]; ring
 ·have h0:Continuous (ff c4 A θ):=continuous_iff_continuousAt.2 fun t=>(ff_d1 c4 A θ t).continuousAt
  have h1:Continuous (EE1 c4 A θ):=continuous_iff_continuousAt.2 fun t=>(EE_d2 c4 A θ t).continuousAt
  have h2:Continuous (EE2 c4 A θ):=continuous_iff_continuousAt.2 fun t=>(EE_d3 c4 A θ t).continuousAt
  have h3:Continuous (EE3 c4 A):=by unfold EE3; have:=MM_cont; have:=sg_cont; fun_prop
  unfold ff3; fun_prop
lemma ff_pos (c4 A θ h):0<ff c4 A θ h:=Real.exp_pos _
section
variable{c4 A θ:ℝ} (hc:0<c4) (hc1:c4≤1/2) (hA:0≤A) (hA1:A≤1/2) (hθ:0≤θ) (hθ1:θ≤1)
include hc hA hA1
lemma EE1_abs {h:ℝ} (hh:|θ*h|≤1/2):|EE1 c4 A θ h|≤ c4:=by
 have:=sg_pos h; have:=sg_lt h
 have a:=bmul (show |A|≤1/2 by rwa [abs_of_nonneg hA]) (show |1-2*sg h|≤1 by rw[abs_le]; constructor<;>linarith)
 have b:=bmul (abs_of_pos hc).le (bsub a hh)
 unfold EE1; linarith
include hθ
lemma EE2_abs {h m:ℝ} (hm:MM h≤ m):|EE2 c4 A θ h|≤ c4*(m+θ):=by
 have M0:=MM_pos h
 unfold EE2; refine bmul (abs_of_pos hc).le ?_
 have:A*MM h≤1/2*MM h:=mul_le_mul_of_nonneg_right hA1 M0.le
 have:0≤A*MM h:=by positivity
 rw[abs_le]; constructor<;>linarith
include hc1 hθ1
lemma ff_bounds {h m:ℝ} (hh:|θ*h|≤1/2) (hm:MM h≤ m) (hm1:m≤1):|ff1 c4 A θ h|≤ c4*ff c4 A θ h∧|ff2 c4 A θ h|≤4*c4*(m+θ+c4)*ff c4 A θ h ∧
  |ff3 c4 A θ h|≤4*c4*(m+θ+c4)*ff c4 A θ h:=by
 have f0:=ff_pos c4 A θ h
 have e1:=EE1_abs hc hA hA1 hh
 have e2:=EE2_abs hc hA hA1 hθ hm
 have M0:=MM_pos h
 have m0:0< m:=M0.trans_le hm
 have s0:=sg_pos h; have s1:=sg_lt h
 have e3:|EE3 c4 A h|≤ c4*m:=by
  unfold EE3; rw[abs_neg]
  have:=bmul (bmul (bmul (show |(2:ℝ)|≤2 by norm_num) (abs_of_pos hc).le) (show |A|≤1/2 by rwa [abs_of_nonneg hA])) (bmul (show |MM h|≤ m by rwa [abs_of_pos M0]) (show |1-2*sg h|≤1 by rw[abs_le]; constructor<;>linarith))
  linarith
 have q1:|EE1 c4 A θ h^2|≤ c4*c4:=by rw[pow_two]; exact bmul e1 e1
 have p1:0≤ c4*m:=by positivity
 have p2:0≤ c4*θ:=by positivity
 have p3:0≤ c4*c4:=by positivity
 refine⟨bmul e1 (abs_of_pos f0).le,?_,?_⟩
 ·refine(bmul (badd e2 q1) (abs_of_pos f0).le).trans (mul_le_mul_of_nonneg_right ?_ f0.le); linarith
 ·refine(bmul (badd (badd e3 (bmul (show |(3:ℝ)|≤3 by norm_num) (bmul e1 e2))) (show |EE1 c4 A θ h^3|≤ c4*c4*c4 by rw[pow_succ]; exact bmul q1 e1)) (abs_of_pos f0).le).trans (mul_le_mul_of_nonneg_right ?_ f0.le)
  have r1:c4*(c4*(m+θ))≤1/2*(c4*(m+θ)):=mul_le_mul_of_nonneg_right hc1 (by positivity)
  have r2:c4*c4*c4≤ c4*c4*1:=mul_le_mul_of_nonneg_left (by linarith) p3
  linarith
end
lemma EE_diff {c4 A θ:ℝ} (hc:0<c4) (hA:0≤A) (hA1:A≤1/2) {a b:ℝ} (ha:|θ*a|≤1/2) (hb:|θ*b|≤1/2) :
  |EE c4 A θ a-EE c4 A θ b|≤ c4 * |a-b|:=by
 wlog h:a≤ b generalizing a b
 ·rw[abs_sub_comm,abs_sub_comm a b]; exact this hb ha (by linarith)
 rcases h.eq_or_lt with rfl | h
 ·simp
 obtain⟨x,hx1,hx⟩:=exists_hasDerivAt_eq_slope (EE c4 A θ) _ h (fun x _=>(EE_d1 c4 A θ x).continuousAt.continuousWithinAt) (fun x _=>EE_d1 c4 A θ x)
 rw[eq_div_iff (by linarith)] at hx
 have hxx:|θ*x|≤1/2:=by
  rw[abs_mul] at ha hb ⊢
  have:|x|≤ max |a| |b|:=by
   rw[abs_le]; have:=neg_abs_le a; have:=le_abs_self b; have:=le_max_left |a| |b|; have:=le_max_right |a| |b|
   constructor<;>linarith[hx1.1,hx1.2]
  rcases max_choice |a| |b| with e | e<;>rw[e] at this
  ·exact(mul_le_mul_of_nonneg_left this (abs_nonneg _)).trans ha
  ·exact(mul_le_mul_of_nonneg_left this (abs_nonneg _)).trans hb
 rw[abs_sub_comm,←hx,abs_sub_comm a b,abs_mul]
 exact mul_le_mul_of_nonneg_right (EE1_abs hc hA hA1 hxx) (abs_nonneg _)
lemma exp_diff (a b:ℝ) {G:ℝ} (ha:Real.exp a≤G) (hb:Real.exp b≤G):|Real.exp a-Real.exp b|≤|a-b| * G:=by
 wlog h:a≤ b generalizing a b
 ·rw[abs_sub_comm,abs_sub_comm a b]; exact this b a hb ha (by linarith)
 have e:=Real.add_one_le_exp (a-b)
 have p:=Real.exp_pos b
 have:Real.exp a=Real.exp (a-b)*Real.exp b:=by rw[←Real.exp_add]; congr 1; ring
 rw[abs_of_nonpos (by linarith[Real.exp_le_exp.2 h]),abs_of_nonpos (by linarith)]
 calc
  -(Real.exp a-Real.exp b)=(1-Real.exp (a-b))*Real.exp b:=by rw[sub_mul,←this]; ring
  _≤-(a-b)*Real.exp b:=mul_le_mul_of_nonneg_right (by linarith) p.le
  _≤_:=mul_le_mul_of_nonneg_left hb (by linarith)
noncomputable def Gm (u:Fin 3→ℝ):ℝ:=Real.exp (1/1000*Real.log (∑i,Real.exp (1*(1000*u i))))
lemma Gm_pos (u):0<Gm u:=Real.exp_pos _
lemma sumexp_pos (u:Fin 3→ℝ):0 <∑i,Real.exp (1*(1000*u i)):=Finset.sum_pos (fun _ _=>Real.exp_pos _) Finset.univ_nonempty
lemma Gm_ge (u) (i):Real.exp (u i)≤Gm u:=by
 unfold Gm; refine Real.exp_le_exp.2 ?_
 have:1*(1000*u i)≤Real.log (∑i,Real.exp (1*(1000*u i))):=(Real.le_log_iff_exp_le (sumexp_pos u)).2 (Finset.single_le_sum (f:=fun i=>Real.exp (1*(1000*u i))) (fun _ _=>(Real.exp_pos _).le) (Finset.mem_univ i))
 linarith
lemma exp_small {k x:ℝ} (hk:0≤ k) (hk1:k≤1) (hx:0<x):Real.exp (k*Real.log x)≤1+k*(x-1):=by
 have hc:=convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (Real.log x)) (by linarith:0≤1-k) hk (by ring)
 simp only[smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at hc
 rw[Real.exp_log hx] at hc; linarith
lemma Gm_le_sum (u):Gm u≤2 *∑i,Real.exp (u i):=by
 obtain⟨a,b,-,hb⟩:=extrema u
 have h1:∑i,Real.exp (1*(1000*u i))≤3*Real.exp (1000*u b):=by
  have:∀i,Real.exp (1*(1000*u i))≤Real.exp (1000*u b):=fun i=>Real.exp_le_exp.2 (by linarith[hb i])
  rw[Fin.sum_univ_three]; linarith[this 0,this 1,this 2]
 have h2:Gm u≤Real.exp (1/1000*Real.log 3)*Real.exp (u b):=by
  unfold Gm; rw[←Real.exp_add]; refine Real.exp_le_exp.2 ?_
  have:=Real.log_le_log (sumexp_pos u) h1
  rw[Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at this; linarith
 have h3:=exp_small (k:=1/1000) (x:=3) (by norm_num) (by norm_num) (by norm_num)
 have h4:=Real.exp_pos (u b)
 have h5:=Finset.single_le_sum (f:=fun i=>Real.exp (u i)) (fun _ _=>(Real.exp_pos _).le) (Finset.mem_univ b)
 nlinarith
lemma Gm_cp (u:Fin 3→ℝ) (i j):Gm (cp u i j)≤(1+1/1000)*Gm u:=by
 have h1:∑k,Real.exp (1*(1000*cp u i j k))≤2 *∑k,Real.exp (1*(1000*u k)):=by
  have a:∑k,Real.exp (1*(1000*cp u i j k))≤∑k,(Real.exp (1*(1000*u k))+if k=i then Real.exp (1*(1000*u j)) else 0):=Finset.sum_le_sum fun k _=>by
   by_cases h:k=i
   ·rw[h,cp_same,if_pos rfl]; linarith[Real.exp_pos (1*(1000*u i))]
   ·rw[cp_ne _ _ _ _ h,if_neg h,add_zero]
  rw[Finset.sum_add_distrib,Finset.sum_ite_eq' Finset.univ i,if_pos (Finset.mem_univ _)] at a
  have:=Finset.single_le_sum (f:=fun i=>Real.exp (1*(1000*u i))) (fun _ _=>(Real.exp_pos _).le) (Finset.mem_univ j)
  linarith
 have h2:Gm (cp u i j)≤Real.exp (1/1000*Real.log 2)*Gm u:=by
  unfold Gm; rw[←Real.exp_add]; refine Real.exp_le_exp.2 ?_
  have:=Real.log_le_log (sumexp_pos (cp u i j)) h1
  rw[Real.log_mul (by norm_num) (sumexp_pos u).ne'] at this; linarith
 have h3:=exp_small (k:=1/1000) (x:=2) (by norm_num) (by norm_num) (by norm_num)
 have:=Gm_pos u; nlinarith
lemma Gm_GL {T:Fin 3→ Cf→ℝ} {X g l} (h:Co3 (fun i Y=>1000*T i Y) X g l 4 1):∃g' l',
  HasGL (fun Y=>Gm fun i=>T i Y) X g' l'∧|l'|≤1/100*Gm (fun i=>T i X)∧ip g' g'≤(1/100*Gm (fun i=>T i X))^2:=by
 obtain⟨g1,l1,h1,b1,c1⟩:=logsum h 1 (.inl rfl)
 have h3:=h1.un' (hexp1 (1/1000)) (fun t=>(hexp1 (1/1000) t).const_mul (1/1000)) (by fun_prop)
 have c0:=ip_self_nonneg g1
 have hY:=Gm_pos fun i=>T i X
 have eY:Real.exp (1/1000*Real.log (∑i,Real.exp (1*(1000*T i X))))=Gm fun i=>T i X:=rfl
 rw[eY] at h3
 refine⟨_,_,h3,?_,?_⟩
 ·have:=badd (bmul (bmul (show |(1/1000:ℝ)|≤1/1000 by norm_num) (abs_of_pos hY).le) b1) (bmul (bmul (show |(1/2:ℝ)|≤1/2 by norm_num) (bmul (show |(1/1000:ℝ)|≤1/1000 by norm_num) (bmul (show |(1/1000:ℝ)|≤1/1000 by norm_num) (abs_of_pos hY).le)))
   (show |ip g1 g1|≤4 by rwa [abs_of_nonneg c0]))
  linarith
 ·rw[ip_smul_left,ip_smul_right]; nlinarith[pow_pos hY 2]
lemma GY_drift {G Y:Cf→ℝ} {X gG lG gY lY} (hG:HasGL G X gG lG) (hY:HasGL Y X gY lY) (G0:0<G X) (Y0:1≤Y X) (bG:|lG|≤1/100*G X) (cG:ip gG gG≤(1/100*G X)^2)
  (cY:ip gY gY≤(1/100*Y X)^2) {q AY AGY:Fin 3→ℝ} (hq:∀i,0≤ q i∧q i≤5) (d:lY +∑i,q i*(AY i-Y X)≤1-Y X/4)
  (hAY:∀i,0≤AY i∧AY i≤11/10*Y X) (hA:∀i,AGY i≤(1+1/1000)*G X*AY i) :
  ∃g l,HasGL (fun Z=>G Z*Y Z) X g l∧l +∑i,q i*(AGY i-G X*Y X)≤G X*(1-Y X/5):=by
 refine⟨_,_,hG.mul hY,?_⟩
 have a1:|ip gG gY|≤1/100*G X*(1/100*Y X):=ip_abs_le (by positivity) (by positivity) cG cY
 have a2:∀i,q i*(AGY i-G X*Y X)≤G X*(q i*(AY i-Y X))+1/1000*(5*(G X*(11/10*Y X))):=fun i=>by
  have b1:=mul_le_mul_of_nonneg_left (hA i) (hq i).1
  have b2:q i*(G X*AY i)≤5*(G X*(11/10*Y X)):=mul_le_mul (hq i).2 (mul_le_mul_of_nonneg_left (hAY i).2 G0.le) (mul_nonneg G0.le (hAY i).1) (by norm_num)
  linarith
 have a3:=mul_le_mul_of_nonneg_left d G0.le
 have a4:=mul_le_mul_of_nonneg_left (le_of_abs_le bG) (show 0≤Y X by linarith)
 have a5:=le_of_abs_le a1
 have a6:=a2 0; have a7:=a2 1; have a8:=a2 2
 have a9:0≤G X*Y X:=by positivity
 rw[Fin.sum_univ_three] at a3 ⊢; linarith
end FV
end
section
namespace FV
lemma HasGL.ip_eq {f:Cf→ℝ} {X g l g' l'} (h:HasGL f X g l) (h':HasGL f X g' l'):ip g g=ip g' g':=by rw[←h.gr g,h'.gr g,ip_comm,←h.gr g',h'.gr g']
noncomputable def Par.Pen (P:Par) (β c4 A θ:ℝ) (s h:Fin 3→ℝ):ℝ:=
 Bl P.Ku.W P.Ku.p P.Kd.W P.Kd.p 0 (ff c4 A θ) (fun t=>(P.L-θ*t)*ff1 c4 A θ t) s h
  + β*c4*(Gm (fun i=>EE c4 A θ (h i))*YY (1/1000) s+Gm (fun i=>EE c4 A θ (h i))*YY (1/1000) h)
lemma sg_le_exp (t:ℝ):sg t≤Real.exp (-t):=by unfold sg; rw[Real.exp_neg]; exact inv_anti₀ (Real.exp_pos t) (by linarith)
lemma one_sg_le_exp (t:ℝ):1-sg t≤Real.exp t:=by
 have:1-sg t=Real.exp t*sg t:=by unfold sg; have:=Real.exp_pos t; field_simp; ring
 rw[this]; have:=Real.exp_pos t; have:=sg_lt t; nlinarith
lemma pen_blend {c4 m ν κ e V dv M G t1 mn sel D:ℝ} (hc4:0<c4) (hm:0≤ m) (hν:0≤ν) (hκ:0≤κ) (he:0≤ e) (V0:0≤V) (d0:0≤ dv) (G0:0<G) (e1:e≤1/10^14)
  (hd:dv≤ m) (hM:M≤ m) (hm1:m≤1)
  (h1:t1≤4*c4*(m+ν)*G) (h3:sel≤ dv*(c4*V*G))
  (hD:D≤ t1-mn+sel+(60*κ*(c4*G+4*c4*(m+ν)*G+0+c4*V*G)+60*e*(4*c4*(m+ν)*G+4*c4*(m+ν)*G)+300*e*(M+dv)*(c4*G+4*c4*(m+ν)*G+0+c4*V*G))) (hν1:ν≤ m) :
  D≤ c4*G*(m*(20+2*V)+60*κ*(9+V))-mn:=by
 obtain⟨g,hg⟩:∃g,g=c4*G:=⟨_,rfl⟩
 have g0:0<g:=by rw[hg]; positivity
 have x1:4*c4*(m+ν)*G≤8*m*g:=by have:=mul_le_mul_of_nonneg_left hν1 (show 0≤4*g by positivity); rw[hg] at *; linarith
 have x0:0≤4*c4*(m+ν)*G:=by positivity
 have x2:c4*V*G=V*g:=by rw[hg]; ring
 have mg:0≤ m*g:=by positivity
 have mg1:m*g≤1*g:=mul_le_mul_of_nonneg_right hm1 g0.le
 have Vg:0≤V*g:=by positivity
 rw[x2] at hD h3
 rw[←hg] at hD ⊢
 generalize 4*c4*(m+ν)*G=u at *
 have s1:sel≤ m*(V*g):=h3.trans (mul_le_mul_of_nonneg_right hd Vg)
 have s2:60*κ*(g+u+0+V*g)≤60*κ*((9+V)*g):=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
 have s3:60*e*(u+u)≤ m*g:=by
  have:60*e*(u+u)≤60*(1/10^14)*(16*(m*g)):=mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  linarith
 have s4:300*e*(M+dv)*(g+u+0+V*g)≤ m*((1+V)*g):=by
  have a1:(M+dv)*(g+u+0+V*g)≤(2*m)*((9+V)*g):=mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have a2:300*e*((M+dv)*(g+u+0+V*g))≤300*e*((2*m)*((9+V)*g)):=mul_le_mul_of_nonneg_left a1 (by positivity)
  have a3:e*((2*m)*((9+V)*g))≤1/10^14*((2*m)*((9+V)*g)):=mul_le_mul_of_nonneg_right e1 (by positivity)
  have a4:0≤ m*(V*g):=by positivity
  linarith
 linarith
lemma pen_far {P:Par} {c4 χ1 θ μ:ℝ} {h:Fin 3→ℝ} (hc4:0<c4) (hχ:0<χ1) (hχ1:2*χ1≤P.L) (hh:∀i,|θ*h i|≤P.L-2*χ1)
  (hμc:μ≤P.c/4) (hμχ:μ≤χ1/2) (hs:(sg (hb h)≤μ∧∀i,sg (h i)≤μ)∨(1-sg (hb h)≤μ∧∀i,1-sg (h i)≤μ)) :
  P.c*χ1^2*c4/12 *∑l,ff c4 (P.L-χ1) θ (h l) ≤
   ((1-sg (hb h))*P.cu+sg (hb h)*P.cd)/3 *∑l,(0+(P.L-θ*h l)*ff1 c4 (P.L-χ1) θ (h l)):=by
 have L1:=P.L1; have c0:=P.c0; have u1:=P.cu1; have u2:=P.cu2; have d1:=P.cd1; have d2:=P.cd2; have e1:=P.e1
 have S0:=sg_pos (hb h); have S1:=sg_lt (hb h)
 have μ0:0<μ:=by rcases hs with⟨h,-⟩ | ⟨h,-⟩<;>linarith
 have hχl:∀l,χ1≤P.L-θ*h l:=fun l=>by have:=abs_le.1 (hh l); linarith
 have A0:0≤P.L-χ1:=by linarith
 have fin:∀(T:Fin 3→ℝ) (r:ℝ),P.c/2≤ r→(∀l,χ1*(c4*(χ1/2)*ff c4 (P.L-χ1) θ (h l))≤T l)→ P.c*χ1^2*c4/12 *∑l,ff c4 (P.L-χ1) θ (h l)≤ r/3 *∑l,T l:=fun T r hr hT=>by
  have a:χ1*(c4*(χ1/2)) *∑l,ff c4 (P.L-χ1) θ (h l)≤∑l,T l:=by rw[Finset.mul_sum]; exact Finset.sum_le_sum fun l _=>by have:=hT l; linarith
  have p:0 <∑l,ff c4 (P.L-χ1) θ (h l):=Finset.sum_pos (fun _ _=>ff_pos _ _ _ _) Finset.univ_nonempty
  calc
   P.c*χ1^2*c4/12 *∑l,ff c4 (P.L-χ1) θ (h l)=P.c/2/3*(χ1*(c4*(χ1/2)) *∑l,ff c4 (P.L-χ1) θ (h l)):=by ring
   _≤ r/3 *∑l,T l:=mul_le_mul (by linarith) a (by positivity) (by linarith)
 have small:∀l (x:ℝ),0≤ x→ x≤μ→ c4*(χ1/2)≤ c4*((P.L-χ1)*(1-2*x) - |θ*h l|):=fun l x hx0 hx=>by
  refine mul_le_mul_of_nonneg_left ?_ hc4.le
  have a:=hh l
  have b:(P.L-χ1)*(2*x)≤1/2*(2*μ):=mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  linarith
 rcases hs with⟨hS,hl⟩ | ⟨hS,hl⟩
 ·refine fin _ _ ?_ fun l=>?_
  ·have:sg (hb h)*(P.cu-P.cd)≤μ*1:=mul_le_mul hS (by linarith) (by linarith) μ0.le
   linarith
  ·have a:=small l _ (sg_pos _).le (hl l)
   have b:EE1 c4 (P.L-χ1) θ (h l)≥c4*(χ1/2):=by unfold EE1; refine a.trans (mul_le_mul_of_nonneg_left ?_ hc4.le); linarith[le_abs_self (θ*h l)]
   rw[zero_add]; unfold ff1
   exact mul_le_mul (hχl l) (mul_le_mul_of_nonneg_right b (ff_pos _ _ _ _).le) (by have:=ff_pos c4 (P.L-χ1) θ (h l); positivity) (hχ.le.trans (hχl l))
 ·have e:((1-sg (hb h))*P.cu+sg (hb h)*P.cd)/3 *∑l,(0+(P.L-θ*h l)*ff1 c4 (P.L-χ1) θ (h l)) =
    (-((1-sg (hb h))*P.cu+sg (hb h)*P.cd))/3 *∑l,(P.L-θ*h l)*(-ff1 c4 (P.L-χ1) θ (h l)):=by
   simp only[Fin.sum_univ_three]; ring
  rw[e]
  refine fin _ _ ?_ fun l=>?_
  ·have:(1-sg (hb h))*(P.cu-P.cd)≤μ*1:=mul_le_mul hS (by linarith) (by linarith) μ0.le
   linarith
  ·have a:=small l _ (by linarith[sg_lt (h l)]) (hl l)
   have b:-EE1 c4 (P.L-χ1) θ (h l)≥c4*(χ1/2):=by
    have:-EE1 c4 (P.L-χ1) θ (h l)=c4*((P.L-χ1)*(1-2*(1-sg (h l)))+θ*h l):=by unfold EE1; ring
    rw[this]; refine a.trans (mul_le_mul_of_nonneg_left ?_ hc4.le); linarith[neg_abs_le (θ*h l)]
   unfold ff1; rw[←neg_mul]
   exact mul_le_mul (hχl l) (mul_le_mul_of_nonneg_right b (ff_pos _ _ _ _).le) (by have:=ff_pos c4 (P.L-χ1) θ (h l); positivity) (hχ.le.trans (hχl l))
end FV
end
section
namespace FV
structure Cfg (P:Par) (κ θ:ℝ) (S H:Fin 3→ Cf→ℝ) (X:Cf) (gs gh:Fin 3→ Cf) (m q:Fin 3→ℝ):Prop where
 cr:Crd P.L θ S H X gs gh m
 th0:0≤θ
 th:θ≤κ
 hm:∀i,|m i-1|≤κ
 hq:∀i,|q i-(1+sg (H i X))*al P.ε (fun i=>S i X) i|≤κ
lemma Par.al1 (P:Par) (s:Fin 3→ℝ) (i):|al P.ε s i-1|≤1/10^13:=by
 have:|aR (s i)|≤2:=by
  unfold aR
  have:=badd (Real.abs_cos_le_one (s i)) ((abs_neg _).le.trans (Real.abs_sin_le_one (2*s i))); rw[←sub_eq_add_neg] at this; linarith
 have:=bmul (abs_of_pos P.e0).le this
 simp only[al,add_sub_cancel_left]; linarith[P.e2,P.e1]
section
variable{P:Par} {κ θ:ℝ} {S H:Fin 3→ Cf→ℝ} {X:Cf} {gs gh:Fin 3→ Cf} {m q:Fin 3→ℝ} (cf:Cfg P κ θ S H X gs gh m q)
include cf
lemma Cfg.q_bd (hκ:κ≤1/10) (i):1/2≤ q i∧q i≤5:=by
 have a:=abs_le.1 (cf.hq i); have b:=abs_le.1 (P.al1 (fun i=>S i X) i); have:=sg_pos (H i X); have:=sg_lt (H i X)
 constructor<;>nlinarith
lemma Cfg.m_bd (hκ:κ≤1/10) (i):0≤ m i∧m i≤2:=by have:=abs_le.1 (cf.hm i); constructor<;>linarith
lemma Cfg.chi (hh:∀i,|θ*H i X|≤P.L) (i):|P.L-θ*H i X|≤1:=by have:=abs_le.1 (hh i); have:=P.L1; have:=P.L0; rw[abs_le]; constructor<;>linarith
lemma pen_blend' {c4 χ1 mm:ℝ} (hκ:κ≤1/10) (hc4:0<c4) (hc1:c4≤1/2) (hχ:0<χ1) (hχ1:2*χ1≤P.L) (hh:∀i,|θ*H i X|≤P.L-2*χ1) {a b:Fin 3} (ha:∀i,H a X≤H i X) (hb':∀i,H i X≤H b X)
  (hm1:mm≤1) (hM:∀t,H a X≤ t→ t≤H b X→ MM t≤ mm) (hd:sg (H a X)-sg (H b X)≤ mm) (hν:θ+c4≤ mm) :
  ∃g l,HasGL (fun Y=>Bl P.Ku.W P.Ku.p P.Kd.W P.Kd.p 0 (ff c4 (P.L-χ1) θ) (fun t=>(P.L-θ*t)*ff1 c4 (P.L-χ1) θ t) (fun i=>S i Y) (fun i=>H i Y)) X g l ∧
   l +∑i,q i*(Av i (Bl P.Ku.W P.Ku.p P.Kd.W P.Kd.p 0 (ff c4 (P.L-χ1) θ) (fun t=>(P.L-θ*t)*ff1 c4 (P.L-χ1) θ t)) (fun i=>S i X) (fun i=>H i X) -
     Bl P.Ku.W P.Ku.p P.Kd.W P.Kd.p 0 (ff c4 (P.L-χ1) θ) (fun t=>(P.L-θ*t)*ff1 c4 (P.L-χ1) θ t) (fun i=>S i X) (fun i=>H i X)) ≤
    c4*Gm (fun i=>EE c4 (P.L-χ1) θ (H i X))*(mm*(20+2*(H b X-H a X))+60*κ*(9+(H b X-H a X))) -
    ((1-sg (hb fun i=>H i X))*P.cu+sg (hb fun i=>H i X)*P.cd)/3 *∑l,(0+(P.L-θ*H l X)*ff1 c4 (P.L-χ1) θ (H l X)):=by
 have L0:=P.L0; have L1:=P.L1; have e1:=P.e1; have ε0:=P.e0; have θ0:=cf.th0
 have A0:0≤P.L-χ1:=by linarith
 have A1:P.L-χ1≤1/2:=by linarith
 have κ0:0≤κ:=θ0.trans cf.th
 have hχl:=cf.chi fun i=>(hh i).trans (by linarith)
 have hh':∀i,|θ*H i X|≤1/2:=fun i=>(hh i).trans (by linarith)
 have mean:H a X≤ hb (fun i=>H i X)∧hb (fun i=>H i X)≤H b X:=by
  have a0:=ha 0; have a1:=ha 1; have a2:=ha 2; have b0:=hb' 0; have b1:=hb' 1; have b2:=hb' 2
  simp only[hb,Fin.sum_univ_three]; constructor<;>linarith
 have mm0:0< mm:=(MM_pos _).trans_le (hM _ mean.1 mean.2)
 set V:=H b X-H a X with hV
 set dv:=sg (H a X)-sg (H b X) with hdv
 have V0:0≤V:=by linarith[ha b]
 have d0:0≤ dv:=by linarith[sg_anti (ha b)]
 set G:=Gm (fun i=>EE c4 (P.L-χ1) θ (H i X)) with hG
 have G0:0<G:=Gm_pos _
 have fG:∀i,ff c4 (P.L-χ1) θ (H i X)≤G:=fun i=>Gm_ge (fun i=>EE c4 (P.L-χ1) θ (H i X)) i
 have bds:=fun i=>ff_bounds hc4 hc1 A0 A1 θ0 (by linarith) (hh' i) (hM (H i X) (ha i) (hb' i)) hm1
 have b1:∀i,|ff1 c4 (P.L-χ1) θ (H i X)|≤ c4*G:=fun i=>(bds i).1.trans (mul_le_mul_of_nonneg_left (fG i) hc4.le)
 have b2:∀i,|ff2 c4 (P.L-χ1) θ (H i X)|≤4*c4*(mm+(θ+c4))*G:=fun i=>(bds i).2.1.trans (by rw[←add_assoc]; exact mul_le_mul_of_nonneg_left (fG i) (by positivity))
 have b3:∀i,|ff3 c4 (P.L-χ1) θ (H i X)|≤4*c4*(mm+(θ+c4))*G:=fun i=>(bds i).2.2.trans (by rw[←add_assoc]; exact mul_le_mul_of_nonneg_left (fG i) (by positivity))
 have hdS:∀i,|sg (H i X)-sg (hb fun i=>H i X)|≤ dv:=fun i=>by
  have a1:=sg_anti (ha i); have a2:=sg_anti mean.1; have b1:=sg_anti (hb' i); have b2:=sg_anti mean.2
  rw[abs_le]; constructor<;>linarith
 have hdd:∀i j,|sg (H i X)-sg (H j X)|≤ dv:=fun i j=>by
  have a1:=sg_anti (ha i); have a2:=sg_anti (ha j); have b1:=sg_anti (hb' i); have b2:=sg_anti (hb' j)
  rw[abs_le]; constructor<;>linarith
 have hSp':∀i j,|ff c4 (P.L-χ1) θ (H i X)-ff c4 (P.L-χ1) θ (H j X)|≤ c4*V*G:=fun i j=>by
  refine(exp_diff _ _ (fG i) (fG j)).trans (mul_le_mul_of_nonneg_right ((EE_diff hc4 A0 A1 (hh' i) (hh' j)).trans (mul_le_mul_of_nonneg_left ?_ hc4.le)) G0.le)
  have:=ha i; have:=ha j; have:=hb' i; have:=hb' j
  rw[abs_le]; constructor<;>linarith
 have hSp:∀i j,|(0*S i X+ff c4 (P.L-χ1) θ (H i X))-(0*S j X+ff c4 (P.L-χ1) θ (H j X))|≤ c4*V*G:=fun i j=>by rw[zero_mul,zero_mul,zero_add,zero_add]; exact hSp' i j
 obtain⟨g,l,h1,D⟩:=blend_drift cf.cr P.Ku P.Kd (by linarith) (by linarith[P.e2]) (by rw[abs_of_pos ε0]; exact P.e2) (ff_Vf c4 (P.L-χ1) θ) 0 (by linarith) θ0 cf.th cf.hm hχl
  b1 b2 b3 (Λ:=0) (by rw[abs_zero]) hSp hdd cf.hq
 refine⟨g,l,h1,?_⟩
 have t1:1/6 *∑l,ff2 c4 (P.L-χ1) θ (H l X)*(1+(P.L-θ*H l X)^2)≤4*c4*(mm+(θ+c4))*G:=by
  have:∀l,ff2 c4 (P.L-χ1) θ (H l X)*(1+(P.L-θ*H l X)^2)≤4*c4*(mm+(θ+c4))*G*2:=fun l=>by
   have h1:=hχl l
   have h2:(P.L-θ*H l X)^2≤1:=by rw[←sq_abs]; nlinarith[abs_nonneg (P.L-θ*H l X)]
   exact mul_le_mul ((le_abs_self _).trans (b2 l)) (by linarith) (by positivity) (by positivity)
  rw[Fin.sum_univ_three]; linarith[this 0,this 1,this 2]
 have t3:1/3 *∑i,(sg (H i X)-sg (hb fun i=>H i X))*dA (fun l=>0*S l X+ff c4 (P.L-χ1) θ (H l X)) i≤ dv*(c4*V*G):=by have:=(abs_le.1 (bsum3 fun i=>bmul (hdS i) (dA_le hSp i))).2; linarith
 have D2:=(abs_le.1 D).2
 exact pen_blend hc4 mm0.le (by positivity) κ0 (by linarith[P.e2]) V0 d0 G0 e1 hd (hM _ mean.1 mean.2) hm1 t1 t3 (by linarith) hν
lemma pen_GY {c4 A:ℝ} (hκ:κ≤1/10) (hκ1:θ≤1/10) (hc4:0<c4) (hc1:c4≤1/10000) (hA:0≤A) (hA1:A≤1/2) (hh:∀i,|θ*H i X|≤P.L) :
  ∃g l,HasGL (fun Y=>Gm (fun i=>EE c4 A θ (H i Y))*YY (1/1000) (fun i=>S i Y)+Gm (fun i=>EE c4 A θ (H i Y))*YY (1/1000) (fun i=>H i Y)) X g l ∧
   l +∑i,q i*(Av i (fun s h=>Gm (fun i=>EE c4 A θ (h i))*YY (1/1000) s+Gm (fun i=>EE c4 A θ (h i))*YY (1/1000) h) (fun i=>S i X) (fun i=>H i X)
    - (Gm (fun i=>EE c4 A θ (H i X))*YY (1/1000) (fun i=>S i X)+Gm (fun i=>EE c4 A θ (H i X))*YY (1/1000) (fun i=>H i X))) ≤
   Gm (fun i=>EE c4 A θ (H i X))*(2-(YY (1/1000) (fun i=>S i X)+YY (1/1000) (fun i=>H i X))/5):=by
 have θ0:=cf.th0; have L1:=P.L1
 have hq:=cf.q_bd hκ; have hm:=cf.m_bd hκ
 have hχ:=cf.chi hh
 have cS:Co3 S X gs (fun _=>0) 4 1:=cf.cr.co3S zero_le_one fun i=>by linarith[(hm i).2]
 have cH:=cf.cr.co3H hm hχ (show |θ|≤1 by rw[abs_of_nonneg θ0]; linarith)
 have cE:Co3 (fun i Y=>1000*EE c4 A θ (H i Y)) X (fun i=>(1000:ℝ)•EE1 c4 A θ (H i X)•gh i)
   (fun i=>1000*(EE1 c4 A θ (H i X)*(-(m i*θ*(P.L-θ*H i X)/2))+1/2*EE2 c4 A θ (H i X)*ip (gh i) (gh i))) 4 1:=by
  have e1:∀i,|EE1 c4 A θ (H i X)|≤ c4:=fun i=>EE1_abs hc4 hA hA1 ((hh i).trans L1)
  have e2:∀i,|EE2 c4 A θ (H i X)|≤ c4*(1/4+θ):=fun i=>EE2_abs hc4 hA hA1 θ0 (MM_le _)
  have gb:∀i,|ip (gh i) (gh i)|≤4:=fun i=>by rw[abs_of_nonneg (ip_self_nonneg _)]; exact cH.d i
  refine⟨fun i=>((cf.cr.hH i).un' (EE_d1 c4 A θ) (EE_d2 c4 A θ) (continuous_iff_continuousAt.2 fun t=>(EE_d3 c4 A θ t).continuousAt)).cmul 1000,fun i j hij=>?_,fun i=>?_,fun i=>?_⟩
  ·simp only[ip_smul_left,ip_smul_right,cf.cr.hh' i j hij,mul_zero]
  ·simp only[ip_smul_left,ip_smul_right]
   have a:=bmul (bmul (e1 i) (e1 i)) (gb i)
   have b:c4*c4≤1/10000*(1/10000):=mul_le_mul hc1 hc1 hc4.le (by norm_num)
   have:=(abs_le.1 a).2; linarith
  ·have a:=badd (bmul (e1 i) (cH.l i)) (bmul (bmul (show |(1/2:ℝ)|≤1/2 by norm_num) (e2 i)) (gb i))
   have:=bmul (show |(1000:ℝ)|≤1000 by norm_num) a
   have:c4*θ≤ c4*1:=mul_le_mul_of_nonneg_left (by linarith) hc4.le
   linarith
 obtain⟨gG,lG,hG,bG,cG⟩:=Gm_GL cE
 have part:∀{T:Fin 3→ Cf→ℝ} {g l} (h:Co3 T X g l 4 1) (sel:(Fin 3→ℝ)→(Fin 3→ℝ)→ Fin 3→ℝ) (_:∀s h i j,sel (cp s i j) (cp h i j)=cp (sel s h) i j)
   (_:sel (fun i=>S i X) (fun i=>H i X)=fun i=>T i X),
   ∃g l,HasGL (fun Y=>Gm (fun i=>EE c4 A θ (H i Y))*YY (1/1000) (fun i=>T i Y)) X g l ∧
   l +∑i,q i*(Av i (fun s h=>Gm (fun i=>EE c4 A θ (h i))*YY (1/1000) (sel s h)) (fun i=>S i X) (fun i=>H i X)-Gm (fun i=>EE c4 A θ (H i X))*YY (1/1000) (fun i=>T i X)) ≤
   Gm (fun i=>EE c4 A θ (H i X))*(1-YY (1/1000) (fun i=>T i X)/5):=fun{T g l} h sel hs1 hs2=>by
  obtain⟨g1,l1,k1,d1⟩:=YY_drift h (k:=1/1000) (by norm_num) le_rfl hq (A:=fun i=>Av i (fun s h=>YY (1/1000) (sel s h)) (fun i=>S i X) (fun i=>H i X)) (fun i=>by
   obtain⟨j,k,e,e'⟩:=Av_eq i (fun s h=>YY (1/1000) (sel s h)) (fun i=>S i X) (fun i=>H i X)
   exact⟨j,k,e,by rw[e',hs1,hs1,hs2]⟩)
  obtain⟨g2,l2,k2,-,d2⟩:=YY_GL h (k:=1/1000) (by norm_num) (by norm_num)
  have Y1:=one_le_YY (show(0:ℝ)≤1/1000 by norm_num) fun i=>T i X
  refine GY_drift (G:=fun Y=>Gm (fun i=>EE c4 A θ (H i Y))) (Y:=fun Y=>YY (1/1000) (fun i=>T i Y)) hG k1 (Gm_pos _) Y1 bG cG ?_ (AY:=fun i=>Av i (fun s h=>YY (1/1000) (sel s h)) (fun i=>S i X) (fun i=>H i X)) (fun i=>⟨by linarith[(hq i).1],(hq i).2⟩) d1 (fun i=>?_) (fun i=>?_)
  ·rw[k1.ip_eq k2]; refine d2.trans ?_
   exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  ·obtain⟨j,k,-,e'⟩:=Av_eq i (fun s h=>YY (1/1000) (sel s h)) (fun i=>S i X) (fun i=>H i X)
   rw[e',hs1,hs1,hs2]
   have a1:=YY_cp (show(0:ℝ)≤1/1000 by norm_num) (by norm_num) (fun i=>T i X) i j
   have a2:=YY_cp (show(0:ℝ)≤1/1000 by norm_num) (by norm_num) (fun i=>T i X) i k
   have a3:=YY_pos (1/1000) (cp (fun i=>T i X) i j)
   have a4:=YY_pos (1/1000) (cp (fun i=>T i X) i k)
   constructor<;>linarith
  ·obtain⟨j,k,e,e'⟩:=Av_eq i (fun s h=>YY (1/1000) (sel s h)) (fun i=>S i X) (fun i=>H i X)
   have e2:Av i (fun s h=>Gm (fun i=>EE c4 A θ (h i))*YY (1/1000) (sel s h)) (fun i=>S i X) (fun i=>H i X) =
     1/2*(Gm (fun l=>EE c4 A θ (cp (fun i=>H i X) i j l))*YY (1/1000) (sel (cp (fun i=>S i X) i j) (cp (fun i=>H i X) i j))+Gm (fun l=>EE c4 A θ (cp (fun i=>H i X) i k l))*YY (1/1000) (sel (cp (fun i=>S i X) i k) (cp (fun i=>H i X) i k))):=by
    simp only[Av,e,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; ring
   rw[e2,e']
   have c:∀j,(fun l=>EE c4 A θ (cp (fun i=>H i X) i j l))=cp (fun i=>EE c4 A θ (H i X)) i j:=fun j=>by
    funext l; by_cases hl:l=i
    ·rw[hl,cp_same,cp_same]
    ·rw[cp_ne _ _ _ _ hl,cp_ne _ _ _ _ hl]
   rw[c,c]
   have a1:=mul_le_mul_of_nonneg_right (Gm_cp (fun i=>EE c4 A θ (H i X)) i j) (YY_pos (1/1000) (sel (cp (fun i=>S i X) i j) (cp (fun i=>H i X) i j))).le
   have a2:=mul_le_mul_of_nonneg_right (Gm_cp (fun i=>EE c4 A θ (H i X)) i k) (YY_pos (1/1000) (sel (cp (fun i=>S i X) i k) (cp (fun i=>H i X) i k))).le
   linarith
 obtain⟨g1,l1,h1,d1⟩:=part cS (fun s _=>s) (fun _ _ _ _=>rfl) rfl
 obtain⟨g2,l2,h2,d2⟩:=part cH (fun _ h=>h) (fun _ _ _ _=>rfl) rfl
 refine⟨_,_,h1.add h2,?_⟩
 have split:∀i,Av i (fun s h=>Gm (fun i=>EE c4 A θ (h i))*YY (1/1000) s+Gm (fun i=>EE c4 A θ (h i))*YY (1/1000) h) (fun i=>S i X) (fun i=>H i X)
   = Av i (fun s h=>Gm (fun i=>EE c4 A θ (h i))*YY (1/1000) s) (fun i=>S i X) (fun i=>H i X)+Av i (fun s h=>Gm (fun i=>EE c4 A θ (h i))*YY (1/1000) h) (fun i=>S i X) (fun i=>H i X):=fun i=>by
  obtain⟨j,k,e⟩:∃j k,oth i=[j,k]:=by fin_cases i<;>exact⟨_,_,rfl⟩
  simp only[Av,e,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; ring
 simp only[split]
 rw[Fin.sum_univ_three] at d1 d2 ⊢; linarith
end
end FV
end
section
namespace FV
lemma EE_zero (c4 A θ:ℝ):EE c4 A θ 0=c4*(A*(2*Real.log 2)):=by unfold EE; simp only[neg_zero,Real.exp_zero]; norm_num
set_option maxHeartbeats 4000000 in
theorem Par.pen (P:Par) {χ1:ℝ} (hχ:0<χ1) (hχ1:2*χ1≤P.L):∃C2 κs c4s:ℝ,0<C2∧0<κs∧0<c4s∧c4s≤1/10000∧∀{c4 κ θ:ℝ} {S H:Fin 3→ Cf→ℝ} {X:Cf} {gs gh:Fin 3→ Cf} {m q:Fin 3→ℝ},
  0<c4→ c4≤ c4s→κ≤κs→ Cfg P κ θ S H X gs gh m q→(∀i,|θ*H i X|≤P.L-2*χ1) →
  ∃g l,HasGL (fun Y=>P.Pen (P.c*χ1^2/200) c4 (P.L-χ1) θ (fun i=>S i Y) (fun i=>H i Y)) X g l ∧
   l +∑i,q i*(Av i (P.Pen (P.c*χ1^2/200) c4 (P.L-χ1) θ) (fun i=>S i X) (fun i=>H i X)-P.Pen (P.c*χ1^2/200) c4 (P.L-χ1) θ (fun i=>S i X) (fun i=>H i X)) ≤
   c4*(C2-P.c*χ1^2/3000*(Gm (fun i=>EE c4 (P.L-χ1) θ (H i X))*(1+YY (1/1000) (fun i=>S i X)+YY (1/1000) (fun i=>H i X)))):=by
 have L0:=P.L0; have L1:=P.L1; have e1:=P.e1; have ε0:=P.e0; have c0:=P.c0; have u1:=P.cu1; have u2:=P.cu2; have d1:=P.cd1; have d2:=P.cd2
 set β:=P.c*χ1^2/200 with hβ
 have β0:0<β:=by positivity
 have χs:χ1^2≤χ1:=by nlinarith
 have cx:P.c*χ1^2≤P.c*χ1:=mul_le_mul_of_nonneg_left χs c0.le
 have cx1:P.c*χ1≤P.c*1:=mul_le_mul_of_nonneg_left (by linarith) c0.le
 have cx2:P.c*χ1≤1*χ1:=mul_le_mul_of_nonneg_right (by linarith) hχ.le
 have β1:β≤1/200:=by rw[hβ]; linarith
 set Ys:=(31+1500/(β/60000))*20/β with hYs
 have Ys0:0<Ys:=by positivity
 set Vs:=1000*Ys with hVs
 have Vs0:0<Vs:=by positivity
 set μ:=2*β/(40*(10+Vs)) with hμ
 have μ0:0<μ:=by positivity
 have hμe:μ*(40*(10+Vs))=2*β:=by rw[hμ]; field_simp
 have hμ1:μ≤2*β/400:=by rw[hμ]; exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
 have μc:μ≤P.c/4:=by rw[hβ] at hμ1; linarith
 have μχ:μ≤χ1/2:=by rw[hβ] at hμ1; linarith
 have μ1:μ≤1:=by linarith
 set Hs:=Vs-Real.log μ with hHs
 have Hs0:0≤Hs:=by have:=Real.log_nonpos μ0.le μ1; linarith
 refine⟨18*(32+3*Vs+Ys),μ/120,min (μ/2) (1/(10000*(1+Hs+Vs))),by positivity,by positivity,by positivity,?_,?_⟩
 ·refine(min_le_right _ _).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
 intro c4 κ θ S H X gs gh m q hc4 hc hκ cf hh
 have c4a:c4≤μ/2:=hc.trans (min_le_left _ _)
 have c4b:c4*(10000*(1+Hs+Vs))≤1:=by have:=hc.trans (min_le_right _ _); rwa [le_div_iff₀ (by positivity)] at this
 have c4c:c4≤1/10000:=by nlinarith[mul_nonneg hc4.le (show 0≤Hs+Vs by linarith)]
 have θ0:=cf.th0; have θ1:=cf.th
 have κ0:0≤κ:=θ0.trans θ1
 have A0:0≤P.L-χ1:=by linarith
 have A1:P.L-χ1≤1/2:=by linarith
 obtain⟨a,b,ha,hb'⟩:=extrema fun i=>H i X
 obtain⟨g2,l2,h2,D2⟩:=pen_GY cf (c4:=c4) (A:=P.L-χ1) (by linarith) (by linarith) hc4 c4c A0 A1 fun i=>(hh i).trans (by linarith)
 have B1:=fun mm:ℝ=>pen_blend' cf (mm:=mm) (by linarith) hc4 (by linarith) hχ hχ1 hh ha hb'
 obtain⟨F,hF⟩:∃F,F=Bl P.Ku.W P.Ku.p P.Kd.W P.Kd.p 0 (ff c4 (P.L-χ1) θ) (fun t=>(P.L-θ*t)*ff1 c4 (P.L-χ1) θ t):=⟨_,rfl⟩
 have split:∀i,Av i (P.Pen β c4 (P.L-χ1) θ) (fun i=>S i X) (fun i=>H i X)-P.Pen β c4 (P.L-χ1) θ (fun i=>S i X) (fun i=>H i X) =
   (Av i F (fun i=>S i X) (fun i=>H i X)-F (fun i=>S i X) (fun i=>H i X))+β*c4 *
   (Av i (fun s h=>Gm (fun i=>EE c4 (P.L-χ1) θ (h i))*YY (1/1000) s+Gm (fun i=>EE c4 (P.L-χ1) θ (h i))*YY (1/1000) h) (fun i=>S i X) (fun i=>H i X)
    - (Gm (fun i=>EE c4 (P.L-χ1) θ (H i X))*YY (1/1000) (fun i=>S i X)+Gm (fun i=>EE c4 (P.L-χ1) θ (H i X))*YY (1/1000) (fun i=>H i X))):=fun i=>by
  obtain⟨j,k,e⟩:∃j k,oth i=[j,k]:=by fin_cases i<;>exact⟨_,_,rfl⟩
  simp only[Av,e,Par.Pen,hF,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; ring
 simp only[split]
 have esum:∀x y:Fin 3→ℝ,∑i,q i*(x i+β*c4*y i) =∑i,q i*x i+β*c4 *∑i,q i*y i:=fun x y=>by simp only[Fin.sum_univ_three]; ring
 rw[esum]
 simp only[←hF] at B1
 have hPen:∀{g l},HasGL (fun Y=>F (fun i=>S i Y) (fun i=>H i Y)) X g l→ HasGL (fun Y=>P.Pen β c4 (P.L-χ1) θ (fun i=>S i Y) (fun i=>H i Y)) X (g+(β*c4)•g2) (l+β*c4*l2):=fun{g l} h1=>
  (h1.add (h2.cmul (β*c4))).congr (.of_forall fun Y=>by simp only[Par.Pen,hF])
 set G:=Gm (fun i=>EE c4 (P.L-χ1) θ (H i X)) with hG
 have G0:0<G:=Gm_pos _
 have fG:∀i,ff c4 (P.L-χ1) θ (H i X)≤G:=fun i=>Gm_ge (fun i=>EE c4 (P.L-χ1) θ (H i X)) i
 have Gf:G≤2 *∑i,ff c4 (P.L-χ1) θ (H i X):=Gm_le_sum _
 have Y11:=one_le_YY (show(0:ℝ)≤1/1000 by norm_num) fun i=>S i X
 have Y21:=one_le_YY (show(0:ℝ)≤1/1000 by norm_num) fun i=>H i X
 have yV:=YY_ge (show(0:ℝ)≤1/1000 by norm_num) (fun i=>H i X) b a
 set Y1:=YY (1/1000) (fun i=>S i X)
 set Y2:=YY (1/1000) (fun i=>H i X)
 have V0:0≤H b X-H a X:=by linarith[ha b]
 simp only[abs_of_nonneg V0] at yV
 set V:=H b X-H a X with hV
 have quad:=Real.quadratic_le_exp_of_nonneg (show 0≤1/1000*V by positivity)
 have mean:H a X≤ hb (fun i=>H i X)∧hb (fun i=>H i X)≤H b X:=by
  have a0:=ha 0; have a1:=ha 1; have a2:=ha 2; have b0:=hb' 0; have b1:=hb' 1; have b2:=hb' 2
  simp only[hb,Fin.sum_univ_three]; constructor<;>linarith
 have D2':=mul_le_mul_of_nonneg_left D2 (show 0≤β*c4 by positivity)
 set mn:=((1-sg (hb fun i=>H i X))*P.cu+sg (hb fun i=>H i X)*P.cd)/3 *∑l,(0+(P.L-θ*H l X)*ff1 c4 (P.L-χ1) θ (H l X)) with hmn
 have cG0:0<c4*G:=by positivity
 have ea:P.c*χ1^2/3000=β/15:=by rw[hβ]; ring
 have crude:∃g l,HasGL (fun Y=>F (fun i=>S i Y) (fun i=>H i Y)) X g l∧l +∑i,q i*(Av i F (fun i=>S i X) (fun i=>H i X)-F (fun i=>S i X) (fun i=>H i X))≤ c4*G*(30+3*V):=by
  obtain⟨g,l,h1,D1⟩:=B1 1 le_rfl (fun t _ _=>(MM_le t).trans (by norm_num)) (by linarith[sg_lt (H a X),sg_pos (H b X)]) (by linarith)
  refine⟨g,l,h1,D1.trans ?_⟩
  have mb:|mn|≤1/3*(3*(1*(c4*G))):=by
   refine bmul ?_ (bsum3 fun l=>?_)
   ·have s0:=sg_pos (hb fun i=>H i X); have s1:=sg_lt (hb fun i=>H i X)
    rw[abs_div,abs_of_pos (show(0:ℝ)<3 by norm_num)]
    have:|(1-sg (hb fun i=>H i X))*P.cu+sg (hb fun i=>H i X)*P.cd|≤1:=by rw[abs_le]; constructor<;>nlinarith
    linarith
   ·rw[zero_add]
    exact bmul (cf.chi (fun i=>(hh i).trans (by linarith)) l) ((bmul (EE1_abs hc4 A0 A1 ((hh l).trans (by linarith))) (abs_of_pos (ff_pos _ _ _ _)).le).trans (mul_le_mul_of_nonneg_left (fG l) hc4.le))
  have m1:=(abs_le.1 mb).1
  have m2:60*κ*(9+V)≤1*(9+V):=mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have m3:=mul_le_mul_of_nonneg_left m2 cG0.le
  linarith
 rw[ea]
 have hYpos:0≤Y1+Y2:=by linarith
 by_cases hY:Ys≤Y1+Y2
 ·obtain⟨g,l,h1,D1⟩:=crude
  refine⟨_,_,hPen h1,?_⟩
  have v1:3*V≤β*(Y1+Y2)/20+1500/(β/60000):=by
   have x0:1/1000*V≤(β/60000)*((1/1000*V)^2/2)+1/(2*(β/60000)):=by rw[←sub_le_iff_le_add',le_div_iff₀ (by positivity)]; nlinarith[sq_nonneg ((β/60000)*(1/1000*V)-1)]
   have x1:(β/60000)*((1/1000*V)^2/2)≤(β/60000)*(Y1+Y2):=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
   have x2:1/(2*(β/60000))=1500/(β/60000)/3000:=by field_simp; norm_num
   linarith
  have v2:31+1500/(β/60000)≤β*(Y1+Y2)/20:=by rw[hYs,div_le_iff₀ β0] at hY; linarith
  have v3:30+3*V+β*(2-(Y1+Y2)/5)≤-(β/15*(1+Y1+Y2)):=by
   have:β*2≤β*(Y1+Y2):=mul_le_mul_of_nonneg_left (by linarith) β0.le
   linarith
  have v4:=mul_le_mul_of_nonneg_left v3 cG0.le
  have v5:0≤ c4*(18*(32+3*Vs+Ys)):=by positivity
  linarith
 ·push Not at hY
  have VV:V≤Vs:=by have:=Real.add_one_le_exp (1/1000*V); rw[hVs]; linarith
  have far:((sg (hb fun i=>H i X)≤μ∧∀i,sg (H i X)≤μ)∨(1-sg (hb fun i=>H i X)≤μ∧∀i,1-sg (H i X)≤μ))→(∀t,H a X≤ t→ t≤H b X→ MM t≤μ)→ sg (H a X)-sg (H b X)≤μ →
    ∃g l,HasGL (fun Y=>P.Pen β c4 (P.L-χ1) θ (fun i=>S i Y) (fun i=>H i Y)) X g l∧l+(∑i,q i*(Av i F (fun i=>S i X) (fun i=>H i X)-F (fun i=>S i X) (fun i=>H i X))+β*c4 *∑i,q i *
   (Av i (fun s h=>Gm (fun i=>EE c4 (P.L-χ1) θ (h i))*YY (1/1000) s+Gm (fun i=>EE c4 (P.L-χ1) θ (h i))*YY (1/1000) h) (fun i=>S i X) (fun i=>H i X)-(G*Y1+G*Y2))) ≤
    c4*(18*(32+3*Vs+Ys)-β/15*(G*(1+Y1+Y2))):=fun hs hM hd=>by
   obtain⟨g,l,h1,D1⟩:=B1 μ μ1 hM hd (by linarith)
   refine⟨_,_,hPen h1,?_⟩
   have w1:=pen_far (P:=P) hc4 hχ hχ1 hh μc μχ hs
   rw[←hmn] at w1
   have w2:μ*(20+2*V)+60*κ*(9+V)≤2*β:=by
    have:60*κ*(9+V)≤μ*(9+V):=mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have:μ*(29+3*V)≤μ*(40*(10+Vs)):=mul_le_mul_of_nonneg_left (by linarith) μ0.le
    linarith
   have w3:=mul_le_mul_of_nonneg_left w2 cG0.le
   have w4:P.c*χ1^2*c4/12*(G/2)≤P.c*χ1^2*c4/12 *∑l,ff c4 (P.L-χ1) θ (H l X):=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
   have w5:P.c*χ1^2*c4/12*(G/2)=200/24*β*(c4*G):=by rw[hβ]; ring
   have v5:0≤ c4*(18*(32+3*Vs+Ys)):=by positivity
   have w6:0≤ c4*G*β:=by positivity
   have w7:0≤ c4*G*β*(Y1+Y2):=by positivity
   linarith
  have elog:∀t,t≤Real.log μ→ Real.exp t≤μ:=fun t ht=>by have:=Real.exp_le_exp.2 ht; rwa [Real.exp_log μ0] at this
  rcases le_total Hs (hb fun i=>H i X) with hp | hp
  ·have k1:∀t,H a X≤ t→ sg t≤μ:=fun t ht=>(sg_le_exp t).trans (elog _ (by linarith[mean.2]))
   obtain⟨g,l,h,D⟩:=far (.inl ⟨k1 _ mean.1,fun i=>k1 _ (ha i)⟩) (fun t ht _=>by have:=k1 t ht; have:=sg_pos t; unfold MM; nlinarith) (by linarith[k1 _ le_rfl,sg_pos (H b X)])
   exact⟨g,l,h,by rw[←add_assoc] at D; linarith⟩
  rcases le_total (hb fun i=>H i X) (-Hs) with hn | hn
  ·have k1:∀t,t≤H b X→ 1-sg t≤μ:=fun t ht=>(one_sg_le_exp t).trans (elog _ (by linarith[mean.1]))
   obtain⟨g,l,h,D⟩:=far (.inr ⟨k1 _ mean.2,fun i=>k1 _ (hb' i)⟩) (fun t _ ht=>by have:=k1 t ht; have:=sg_pos t; have:=sg_lt t; unfold MM; nlinarith) (by linarith[k1 _ le_rfl,sg_lt (H a X)])
   exact⟨g,l,h,by rw[←add_assoc] at D; linarith⟩
  ·obtain⟨g,l,h1,D1⟩:=crude
   refine⟨_,_,hPen h1,?_⟩
   have f3:∀i,ff c4 (P.L-χ1) θ (H i X)≤3:=fun i=>by
    have x1:|H i X|≤Hs+Vs:=by have:=ha i; have:=hb' i; rw[abs_le]; constructor<;>linarith[mean.1,mean.2]
    have x2:=(abs_le.1 (EE_diff (c4:=c4) (A:=P.L-χ1) (θ:=θ) hc4 A0 A1 (a:=H i X) (b:=0) ((hh i).trans (by linarith)) (by rw[mul_zero,abs_zero]; norm_num))).2
    rw[sub_zero,EE_zero] at x2
    have x3:c4 * |H i X|≤ c4*(Hs+Vs):=mul_le_mul_of_nonneg_left x1 hc4.le
    have x4:(P.L-χ1)*(2*Real.log 2)≤1/2*2:=mul_le_mul A1 (by linarith[Real.log_two_lt_d9]) (by have:=Real.log_nonneg (show(1:ℝ)≤2 by norm_num); positivity) (by norm_num)
    have x5:=mul_le_mul_of_nonneg_left x4 hc4.le
    have:EE c4 (P.L-χ1) θ (H i X)≤1:=by linarith
    refine(Real.exp_le_exp.2 this).trans ?_; have:=Real.exp_one_lt_d9; linarith
   have G18:G≤18:=by rw[Fin.sum_univ_three] at Gf; linarith[f3 0,f3 1,f3 2]
   have z1:30+3*V+β*(2-(Y1+Y2)/5)+β/15*(1+Y1+Y2)≤32+3*Vs+Ys:=by
    have:β*(Y1+Y2)≤1*(Y1+Y2):=mul_le_mul_of_nonneg_right (by linarith) hYpos
    have:0≤β*(Y1+Y2):=by positivity
    linarith
   have z2:=mul_le_mul_of_nonneg_left z1 cG0.le
   have z3:c4*G*(32+3*Vs+Ys)≤ c4*18*(32+3*Vs+Ys):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left G18 hc4.le) (by positivity)
   linarith
end FV
end
section
namespace FV
def LB (f:Cf→ℝ) (X:Cf) (A l:ℝ):Prop:=0≤A∧∃g,HasGL f X g l∧ip g g≤A^2
def BG (f:Cf→ℝ) (X:Cf) (A:ℝ):Prop:=∃l,LB f X A l∧|l|≤A
lemma ip_tri {a b:Cf} {A B:ℝ} (hA:0≤A) (hB:0≤B) (ha:ip a a≤A^2) (hb:ip b b≤B^2):ip (a+b) (a+b)≤(A+B)^2:=by
 have:=(abs_le.1 (ip_abs_le hA hB ha hb)).2
 simp only[ip_add_left,ip_add_right]; rw[ip_comm b a]; nlinarith
lemma ip_sc {a:Cf} {A c C:ℝ} (ha:ip a a≤A^2) (hc:|c|≤C):ip (c•a) (c•a)≤(C*A)^2:=by
 rw[ip_smul_left,ip_smul_right,←mul_assoc,mul_pow,←pow_two,←sq_abs c]
 exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hc 2) ha (ip_self_nonneg _) (by positivity)
variable{f k:Cf→ℝ} {X:Cf}
lemma BG.congr {f':Cf→ℝ} {A} (h:BG f X A) (e:∀Y,f Y=f' Y):BG f' X A:=by
 have:f=f':=funext e
 rwa [←this]
lemma LB.mono {A B l} (h:LB f X A l) (hA:A≤B):LB f X B l:=by obtain⟨h0,g,h1,h2⟩:=h; exact⟨h0.trans hA,g,h1,h2.trans (pow_le_pow_left₀ h0 hA 2)⟩
lemma BG.mono {A B} (h:BG f X A) (hA:A≤B):BG f X B:=by obtain⟨l,h1,h2⟩:=h; exact⟨l,h1.mono hA,h2.trans hA⟩
lemma BG.nonneg {A} (h:BG f X A):0≤A:=by obtain⟨l,h1,-⟩:=h; exact h1.1
lemma LB.add {A B l l'} (h:LB f X A l) (h':LB k X B l'):LB (fun Y=>f Y+k Y) X (A+B) (l+l'):=by
 obtain⟨a0,g,h1,h2⟩:=h; obtain⟨b0,g',h1',h2'⟩:=h'
 exact⟨by positivity,_,h1.add h1',ip_tri a0 b0 h2 h2'⟩
lemma BG.add {A B} (h:BG f X A) (h':BG k X B):BG (fun Y=>f Y+k Y) X (A+B):=by obtain⟨l,h1,h2⟩:=h; obtain⟨l',h1',h2'⟩:=h'; exact⟨_,h1.add h1',badd h2 h2'⟩
lemma LB.cmul {A l} (h:LB f X A l) (c:ℝ):LB (fun Y=>c*f Y) X (|c| * A) (c*l):=by
 obtain⟨a0,g,h1,h2⟩:=h
 exact⟨by positivity,_,h1.cmul c,ip_sc h2 le_rfl⟩
lemma BG.cmul {A} (h:BG f X A) (c:ℝ):BG (fun Y=>c*f Y) X (|c| * A):=by obtain⟨l,h1,h2⟩:=h; exact⟨_,h1.cmul c,bmul le_rfl h2⟩
lemma BG.sub {A B} (h:BG f X A) (h':BG k X B):BG (fun Y=>f Y-k Y) X (A+B):=by refine((h.add (h'.cmul (-1))).mono (by rw[abs_neg,abs_one,one_mul])).congr fun Y=>by ring
lemma BG.const (c:ℝ):BG (fun _=>c) X 0:=⟨0,⟨le_rfl,0,HasGL.const c _,by simp[ip]⟩,by simp⟩
lemma BG.sum3 {F:Fin 3→ Cf→ℝ} {A:ℝ} (h:∀i,BG (F i) X A):BG (fun Y=>∑i,F i Y) X (3*A):=
 ((((h 0).add (h 1)).add (h 2)).mono (by linarith)).congr fun Y=>by rw[Fin.sum_univ_three]
lemma LB.mul {A B l l' F K} (h:LB f X A l) (h':LB k X B l') (hf:|f X|≤F) (hk:|k X|≤K) :
  ∃r,|r|≤A*B∧LB (fun Y=>f Y*k Y) X (F*B+K*A) (f X*l'+k X*l+r):=by
 obtain⟨a0,g,h1,h2⟩:=h; obtain⟨b0,g',h1',h2'⟩:=h'
 have F0:=(abs_nonneg _).trans hf; have K0:=(abs_nonneg _).trans hk
 exact⟨ip g g',ip_abs_le a0 b0 h2 h2',by positivity,_,h1.mul h1',ip_tri (by positivity) (by positivity) (ip_sc h2' hf) (ip_sc h2 hk)⟩
lemma BG.mul {A B F K} (h:BG f X A) (h':BG k X B) (hf:|f X|≤F) (hk:|k X|≤K):BG (fun Y=>f Y*k Y) X (F*B+K*A+A*B):=by
 have a0:=h.nonneg; have b0:=h'.nonneg
 obtain⟨l,h1,h2⟩:=h; obtain⟨l',h1',h2'⟩:=h'
 obtain⟨r,r1,r2⟩:=h1.mul h1' hf hk
 exact⟨_,r2.mono (by nlinarith),badd (badd (bmul hf h2') (bmul hk h2)) r1⟩
lemma BG.un {A B a b:ℝ} (h:BG f X A) {φ φ1 φ2:ℝ→ℝ} (h1:∀t,HasDerivAt φ (φ1 t) t) (h2:∀t,HasDerivAt φ1 (φ2 t) t) (hc:Continuous φ2)
  (ha:|φ1 (f X)|≤ a) (hb:|φ2 (f X)|≤ b) (hB:a*A+1/2*b*A^2≤B):BG (fun Y=>φ (f Y)) X B:=by
 obtain⟨l,⟨a0,g,k1,k2⟩,k3⟩:=h
 have b0:=(abs_nonneg _).trans hb; have a0':=(abs_nonneg _).trans ha
 have p1:0≤ a*A:=by positivity
 have p2:0≤1/2*b*A^2:=by positivity
 refine⟨_,⟨by linarith,_,k1.un' h1 h2 hc,(ip_sc k2 ha).trans (pow_le_pow_left₀ p1 (by linarith) 2)⟩,?_⟩
 have:=badd (bmul ha k3) (bmul (bmul (show |(1/2:ℝ)|≤1/2 by norm_num) hb) (show |ip g g|≤A^2 by rwa [abs_of_nonneg (ip_self_nonneg _)]))
 linarith
lemma BG.dr {T:Fin 3→ Cf→ℝ} {F F1 F2} (hF:Dr F F1 F2) {A c:ℝ} (hT:∀i,BG (T i) X A) (c1:∀i s,|F1 i s|≤ c) (c2:∀i j s,|F2 i j s|≤ c) :
  BG (fun Y=>F fun i=>T i Y) X (3*(c*A)+9/2*(c*A^2)):=by
 have c0:0≤ c:=(abs_nonneg _).trans (c1 0 0)
 have A0:=(hT 0).nonneg
 choose l hl hl2 using hT
 choose a g hg hg2 using hl
 refine⟨_,⟨by positivity,_,HasGL.chain hg (hF.at fun i=>T i X),?_⟩,?_⟩
 ·have x:=fun i=>ip_sc (hg2 i) (c1 i fun i=>T i X)
  have p:0≤ c*A:=by positivity
  rw[Fin.sum_univ_three]
  refine(ip_tri (by positivity) p (ip_tri p p (x 0) (x 1)) (x 2)).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  have:0≤ c*A^2:=by positivity
  linarith
 ·have x1:=bsum3 fun i=>bmul (c1 i fun i=>T i X) (hl2 i)
  have x2:=bsum3 fun i=>bsum3 fun j=>bmul (c2 i j fun i=>T i X) (show |ip (g i) (g j)|≤A^2 by rw[pow_two]; exact ip_abs_le A0 A0 (hg2 i) (hg2 j))
  have:=badd x1 (bmul (show |(1/2:ℝ)|≤1/2 by norm_num) x2)
  linarith
lemma BG.logsum {T:Fin 3→ Cf→ℝ} {A:ℝ} (hT:∀i,BG (T i) X A):BG (fun Y=>Real.log (∑i,Real.exp (T i Y))) X (A+A^2):=by
 have A0:=(hT 0).nonneg
 choose l hl hl2 using hT
 choose a g hg hg2 using hl
 have h1:=HasGL.sum Finset.univ fun i _=>(hg i).un' Real.hasDerivAt_exp Real.hasDerivAt_exp (by fun_prop)
 set E:=∑i,Real.exp (T i X) with hE
 have E0:0<E:=Finset.sum_pos (fun _ _=>Real.exp_pos _) Finset.univ_nonempty
 have lg1:∀ᶠ t in nhds E,HasDerivAt Real.log (t⁻¹) t:=(eventually_ne_nhds E0.ne').mono fun t ht=>Real.hasDerivAt_log ht
 have h2:=h1.un (φ:=Real.log) (φ1:=fun t=>t⁻¹) (Real.contDiffAt_log.2 E0.ne') lg1 (hasDerivAt_inv E0.ne')
 have p:∀i,0≤Real.exp (T i X):=fun i=>(Real.exp_pos _).le
 have x:=fun i=>ip_sc (hg2 i) (abs_of_nonneg (p i)).le
 have g1:ip (∑i,Real.exp (T i X)•g i) (∑i,Real.exp (T i X)•g i)≤(E*A)^2:=by
  rw[hE,Fin.sum_univ_three,Fin.sum_univ_three]
  refine(ip_tri (by have:=p 0; have:=p 1; positivity) (by have:=p 2; positivity) (ip_tri (by have:=p 0; positivity) (by have:=p 1; positivity) (x 0) (x 1)) (x 2)).trans (le_of_eq (by ring))
 have g2:ip (E⁻¹•∑i,Real.exp (T i X)•g i) (E⁻¹•∑i,Real.exp (T i X)•g i)≤A^2:=by refine(ip_sc g1 (abs_of_pos (inv_pos.2 E0)).le).trans (le_of_eq (by field_simp))
 refine⟨_,⟨by positivity,_,h2,g2.trans (pow_le_pow_left₀ A0 (by nlinarith[sq_nonneg A]) 2)⟩,?_⟩
 have l1:|∑i,(Real.exp (T i X)*l i+1/2*Real.exp (T i X)*ip (g i) (g i))|≤E*(A+1/2*A^2):=by
  refine(Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw[hE,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _=>?_
  have:=badd (bmul (abs_of_nonneg (p i)).le (hl2 i)) (bmul (bmul (show |(1/2:ℝ)|≤1/2 by norm_num) (abs_of_nonneg (p i)).le) (show |ip (g i) (g i)|≤A^2 by rw[abs_of_nonneg (ip_self_nonneg _)]; exact hg2 i))
  linarith
 have l2:|E⁻¹ *∑i,(Real.exp (T i X)*l i+1/2*Real.exp (T i X)*ip (g i) (g i))|≤A+1/2*A^2:=by rw[abs_mul,abs_of_pos (inv_pos.2 E0),inv_mul_le_iff₀ E0]; exact l1
 have l3:|1/2*(-(E^2)⁻¹)*ip (∑i,Real.exp (T i X)•g i) (∑i,Real.exp (T i X)•g i)|≤1/2*A^2:=by
  have n:=ip_self_nonneg (∑i,Real.exp (T i X)•g i)
  have:1/2*(-(E^2)⁻¹)*ip (∑i,Real.exp (T i X)•g i) (∑i,Real.exp (T i X)•g i) = -((E^2)⁻¹*(1/2*ip (∑i,Real.exp (T i X)•g i) (∑i,Real.exp (T i X)•g i))):=by ring
  rw[this,abs_neg,abs_mul,abs_of_pos (by positivity),abs_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]; linarith
 have:=badd l2 l3; linarith
lemma BG.expk {A:ℝ} (h:BG f X A) {c:ℝ} (hc:0≤ c) (h1:c*A≤1/2):BG (fun Y=>Real.exp (c*f Y)) X (Real.exp (c*f X)):=by
 have A0:=h.nonneg
 have p:=Real.exp_pos (c*f X)
 refine h.un (a:=c*Real.exp (c*f X)) (b:=c*(c*Real.exp (c*f X))) (hexp1 c) (fun t=>(hexp1 c t).const_mul c) (by fun_prop) ?_ ?_ ?_
 ·rw[abs_of_nonneg (by positivity)]
 ·rw[abs_of_nonneg (by positivity)]
 ·have e:c*Real.exp (c*f X)*A+1/2*(c*(c*Real.exp (c*f X)))*A^2=Real.exp (c*f X)*(c*A+1/2*(c*A)^2):=by ring
  rw[e]; refine mul_le_of_le_one_right p.le ?_
  have:0≤ c*A:=by positivity
  nlinarith
lemma YY_BG {T:Fin 3→ Cf→ℝ} (hT:∀i,BG (T i) X 2):BG (fun Y=>YY (1/1000) fun i=>T i Y) X (YY (1/1000) fun i=>T i X):=by
 have h1:=BG.logsum hT
 have h2:=BG.logsum (T:=fun i Y=>-1*T i Y) fun i=>((hT i).cmul (-1)).mono (B:=2) (by rw[abs_neg,abs_one]; norm_num)
 have h3:=(h1.add h2).expk (c:=1/1000) (by norm_num) (by norm_num)
 have e:∀t:Fin 3→ℝ,Real.log (∑i,Real.exp (t i))+Real.log (∑i,Real.exp (-1*t i))=Real.log (GG t):=fun t=>by
  have a1:0 <∑i,Real.exp (t i):=Finset.sum_pos (fun _ _=>Real.exp_pos _) Finset.univ_nonempty
  have a2:0 <∑i,Real.exp (-1*t i):=Finset.sum_pos (fun _ _=>Real.exp_pos _) Finset.univ_nonempty
  rw[←Real.log_mul a1.ne' a2.ne']; unfold GG; simp
 simp only[e] at h3; exact h3
lemma Gm_BG {T:Fin 3→ Cf→ℝ} (hT:∀i,BG (T i) X (1/1000)):BG (fun Y=>Gm fun i=>T i Y) X (Gm fun i=>T i X):=
 (BG.logsum (T:=fun i Y=>1*(1000*T i Y)) fun i=>(((hT i).cmul 1000).cmul 1).mono (B:=1) (by norm_num)).expk (by norm_num) (by norm_num)
end FV
end
section
namespace FV
noncomputable def QQ (c4 A θ:ℝ) (s h:Fin 3→ℝ):ℝ:=(1+Gm fun i=>EE c4 A θ (h i))*(1+YY (1/1000) s+YY (1/1000) h)
noncomputable def Par.Psi (P:Par) (η c4 θ:ℝ) (s h:Fin 3→ℝ):ℝ:=
 P.Phi θ s h+η/c4*P.Pen (P.c*(P.L/4)^2/200) c4 (P.L-P.L/4) θ s h
lemma QQ_ge (c4 A θ s h):1≤QQ c4 A θ s h∧1+YY (1/1000) s+YY (1/1000) h≤QQ c4 A θ s h∧(Gm fun i=>EE c4 A θ (h i))*(1+YY (1/1000) s+YY (1/1000) h)≤QQ c4 A θ s h:=by
 have:=Gm_pos fun i=>EE c4 A θ (h i); have:=YY_pos (1/1000) s; have:=YY_pos (1/1000) h
 unfold QQ; refine⟨?_,?_,?_⟩<;>nlinarith
theorem Par.psi (P:Par):∃η a0 κs c4s:ℝ,0<η∧η≤1∧0<a0∧a0≤1∧0<κs∧κs≤1/10^14∧0<c4s∧c4s≤1/10000∧∀{c4 κ θ:ℝ} {S H:Fin 3→ Cf→ℝ} {X:Cf} {gs gh:Fin 3→ Cf} {m q:Fin 3→ℝ},
  0<c4→ c4≤ c4s→κ≤κs→ Cfg P κ θ S H X gs gh m q→(∀i,|θ*H i X|≤P.L/2) →
  ∃g l,HasGL (fun Y=>P.Psi η c4 θ (fun i=>S i Y) (fun i=>H i Y)) X g l ∧
   l +∑i,q i*(Av i (P.Psi η c4 θ) (fun i=>S i X) (fun i=>H i X)-P.Psi η c4 θ (fun i=>S i X) (fun i=>H i X))≤-(a0*QQ c4 (P.L-P.L/4) θ (fun i=>S i X) (fun i=>H i X)):=by
 have L0:=P.L0; have c0:=P.c0; have B0:=P.B0
 obtain⟨C2,κs,c4s,hC2,hκs,hc4s,hc4,main⟩:=P.pen (χ1:=P.L/4) (by linarith) (by linarith)
 have b0:0<P.c*(P.L/4)^2/3000:=by positivity
 set b:=P.c*(P.L/4)^2/3000 with hb
 refine⟨min 1 (P.B/(20*C2)),min 1 (min (P.B/20) (min 1 (P.B/(20*C2))*b)),min (min κs P.κ) (1/10^14),c4s,by positivity,min_le_left _ _,by positivity,min_le_left _ _,by have:=P.κ0; positivity,min_le_right _ _,hc4s,hc4,?_⟩
 intro c4 κ θ S H X gs gh m q h0 h1 hκ cf hh
 set η:=min 1 (P.B/(20*C2)) with hη
 have η0:0<η:=by positivity
 have hκ1:κ≤κs:=hκ.trans ((min_le_left _ _).trans (min_le_left _ _))
 have hκ2:κ≤P.κ:=hκ.trans ((min_le_left _ _).trans (min_le_right _ _))
 obtain⟨g1,l1,k1,d1⟩:=P.score cf.cr cf.th0 (cf.th.trans hκ2) (fun i=>(cf.hm i).trans hκ2) (fun i=>(hh i).trans (by linarith)) fun i=>(cf.hq i).trans hκ2
 obtain⟨g2,l2,k2,d2⟩:=main h0 h1 hκ1 cf fun i=>(hh i).trans (by linarith)
 refine⟨_,_,k1.add (k2.cmul (η/c4)),?_⟩
 have split:∀i,Av i (P.Psi η c4 θ) (fun i=>S i X) (fun i=>H i X)-P.Psi η c4 θ (fun i=>S i X) (fun i=>H i X) =
   (Av i (P.Phi θ) (fun i=>S i X) (fun i=>H i X)-P.Phi θ (fun i=>S i X) (fun i=>H i X))+η/c4*(Av i (P.Pen (P.c*(P.L/4)^2/200) c4 (P.L-P.L/4) θ) (fun i=>S i X) (fun i=>H i X)-P.Pen (P.c*(P.L/4)^2/200) c4 (P.L-P.L/4) θ (fun i=>S i X) (fun i=>H i X)):=fun i=>by
  obtain⟨j,k,e⟩:∃j k,oth i=[j,k]:=by fin_cases i<;>exact⟨_,_,rfl⟩
  simp only[Av,e,Par.Psi,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; ring
 simp only[split]
 have esum:∀x y:Fin 3→ℝ,∑i,q i*(x i+η/c4*y i) =∑i,q i*x i+η/c4 *∑i,q i*y i:=fun x y=>by simp only[Fin.sum_univ_three]; ring
 rw[esum]
 have d3:=mul_le_mul_of_nonneg_left d2 (show 0≤η/c4 by positivity)
 rw[←mul_assoc,div_mul_cancel₀ _ h0.ne'] at d3
 have hη2:η*C2≤P.B/20:=by
  calc
   η*C2≤P.B/(20*C2)*C2:=mul_le_mul_of_nonneg_right (min_le_right _ _) hC2.le
   _=_:=by field_simp
 have G0:=Gm_pos fun i=>EE c4 (P.L-P.L/4) θ (H i X)
 have Y11:=one_le_YY (show(0:ℝ)≤1/1000 by norm_num) fun i=>S i X
 have Y21:=one_le_YY (show(0:ℝ)≤1/1000 by norm_num) fun i=>H i X
 unfold QQ
 set G:=Gm fun i=>EE c4 (P.L-P.L/4) θ (H i X)
 set Y1:=YY (1/1000) fun i=>S i X
 set Y2:=YY (1/1000) fun i=>H i X
 have m1:min 1 (min (P.B/20) (η*b))≤P.B/20:=(min_le_right _ _).trans (min_le_left _ _)
 have m2:min 1 (min (P.B/20) (η*b))≤η*b:=(min_le_right _ _).trans (min_le_right _ _)
 have n1:=mul_le_mul_of_nonneg_right m1 (show 0≤1+Y1+Y2 by linarith)
 have n2:=mul_le_mul_of_nonneg_right m2 (show 0≤G*(1+Y1+Y2) from mul_nonneg G0.le (by linarith))
 have n3:P.B/20≤P.B/20*(1+Y1+Y2):=le_mul_of_one_le_right (by positivity) (by linarith)
 linarith
section
variable{S H:Fin 3→ Cf→ℝ} {X:Cf}
lemma cp_BG {T:Fin 3→ Cf→ℝ} {A} (h:∀i,BG (T i) X A) (i j l:Fin 3):BG (fun Y=>cp (fun a=>T a Y) i j l) X A:=by
 by_cases e:l=i
 ·rw[e]; exact(h j).congr fun Y=>(cp_same (fun a=>T a Y) i j).symm
 ·exact(h l).congr fun Y=>(cp_ne (fun a=>T a Y) i j l e).symm
section
variable{r ε C c:ℝ} (K:Cor r ε C c) (h0:0≤C*ε) (hC:C*ε≤1/100) (hS:∀i,BG (S i) X 2) (hH:∀i,BG (H i) X 2) {lm:ℝ} {v u:ℝ→ℝ} {b b':ℝ}
 (h1:∀l,BG (fun Y=>lm*S l Y+v (H l Y)) X b) (h2:∀l,BG (fun Y=>u (H l Y)) X b) (h3:∀l,|lm+u (H l X)|≤ b)
 (h4:∀i j,|(lm*S i X+v (H i X))-(lm*S j X+v (H j X))|≤ b')
include h0 hC hS h1 h2 h3 h4
lemma Ps_BG:BG (fun Y=>Ps K.W K.p lm v u (fun i=>S i Y) (fun i=>H i Y)) X (25*(b+b')):=by
 have b0:=(h1 0).nonneg
 have b0':0≤ b':=(abs_nonneg _).trans (h4 0 0)
 have w1:∀l,BG (fun Y=>K.W l fun i=>S i Y) X 1:=fun l=>(BG.dr (K.hW l) hS (K.bW1 l) (K.bW2 l)).mono (by linarith)
 have p1:∀l,BG (fun Y=>K.p l fun i=>S i Y) X 1:=fun l=>(BG.dr (K.hp l) hS (K.bp1 l) (K.bp2 l)).mono (by linarith)
 have w2:∀l,|K.W l fun i=>S i X|≤1:=fun l=>by have:=abs_le.1 (K.bW l fun i=>S i X); rw[abs_le]; constructor<;>linarith
 have p2:∀l,|K.p l fun i=>S i X|≤1:=fun l=>(K.bp l _).trans (by linarith)
 have t:∀l,BG (fun Y=>K.W l (fun i=>S i Y)*((lm*S l Y+v (H l Y))-(lm*S 0 Y+v (H 0 Y)))+K.p l (fun i=>S i Y)*(lm+u (H l Y))) X (7*b+b'):=fun l=>
  (((w1 l).mul ((h1 l).sub (h1 0)) (w2 l) (h4 l 0)).add ((p1 l).mul ((BG.const lm).add (h2 l)) (p2 l) (h3 l))).mono (by linarith)
 refine(((h1 0).add (BG.sum3 t)).mono (by linarith)).congr fun Y=>?_
 have:=K.sW fun i=>S i Y
 unfold Ps; simp only[Fin.sum_univ_three] at this ⊢
 linear_combination (-(lm*S 0 Y+v (H 0 Y)))*this
end
lemma sg_BG (hH:∀i,BG (H i) X 2):BG (fun Y=>sg (hb fun i=>H i Y)) X 1:=by
 have h:BG (fun Y=>hb fun i=>H i Y) X 2:=(((BG.sum3 hH).cmul (1/3)).mono (by rw[abs_of_pos (by norm_num)]; norm_num)).congr fun Y=>by unfold hb; ring
 have M4:=MM_le (hb fun i=>H i X); have M0:=MM_pos (hb fun i=>H i X)
 have s0:=sg_pos (hb fun i=>H i X); have s1:=sg_lt (hb fun i=>H i X)
 refine h.un sg_d1 sg_d2 (by have:=sg_cont; fun_prop) (a:=1/4) (b:=1/4) ?_ ?_ (by norm_num)
 ·rw[abs_neg]; change |MM _|≤_; rwa [abs_of_pos M0]
 ·have:=bmul (show |MM (hb fun i=>H i X)|≤1/4 by rwa [abs_of_pos M0]) (show |1-2*sg (hb fun i=>H i X)|≤1 by rw[abs_le]; constructor<;>linarith)
  rw[mul_one] at this; exact this
lemma Bl_near {ε C cu cd:ℝ} (Ku:Cor 1 ε C cu) (Kd:Cor 2 ε C cd) (hC:C*ε≤1/100) {lm:ℝ} {v u:ℝ→ℝ} {b b':ℝ} {s h:Fin 3→ℝ}
  (h3:∀l,|lm+u (h l)|≤ b) (h4:∀i j,|(lm*s i+v (h i))-(lm*s j+v (h j))|≤ b') :
  |Bl Ku.W Ku.p Kd.W Kd.p lm v u s h-1/3 *∑l,(lm*s l+v (h l))|≤1/10*(b+b')∧|Ps Kd.W Kd.p lm v u s h-Ps Ku.W Ku.p lm v u s h|≤ b+b':=by
 have b0:=(abs_nonneg _).trans (h3 0); have b0':=(abs_nonneg _).trans (h4 0 0)
 have a1:=Ps_near Ku h4 h3; have a2:=Ps_near Kd h4 h3
 have e:3*(C*ε)*(b'+b)≤3/100*(b'+b):=mul_le_mul_of_nonneg_right (by linarith) (by linarith)
 have a1':=abs_le.1 (a1.trans e); have a2':=abs_le.1 (a2.trans e)
 have s0:=sg_pos (hb h); have s1:=sg_lt (hb h)
 constructor
 ·have:Bl Ku.W Ku.p Kd.W Kd.p lm v u s h-1/3 *∑l,(lm*s l+v (h l))=(Ps Ku.W Ku.p lm v u s h-1/3 *∑l,(lm*s l+v (h l))) +
   sg (hb h)*((Ps Kd.W Kd.p lm v u s h-1/3 *∑l,(lm*s l+v (h l)))+(-1)*(Ps Ku.W Ku.p lm v u s h-1/3 *∑l,(lm*s l+v (h l)))):=by unfold Bl; ring
  rw[this]
  have:=badd (a1.trans e) (bmul (show |sg (hb h)|≤1 by rw[abs_of_pos s0]; exact s1.le) (badd (a2.trans e) (bmul (show |(-1:ℝ)|≤1 by norm_num) (a1.trans e))))
  linarith
 ·rw[abs_le]; constructor<;>linarith
lemma Bl_BG {ε C cu cd:ℝ} (Ku:Cor 1 ε C cu) (Kd:Cor 2 ε C cd) (h0:0≤C*ε) (hC:C*ε≤1/100) (hS:∀i,BG (S i) X 2) (hH:∀i,BG (H i) X 2) {lm:ℝ} {v u:ℝ→ℝ} {b b':ℝ}
  (h1:∀l,BG (fun Y=>lm*S l Y+v (H l Y)) X b) (h2:∀l,BG (fun Y=>u (H l Y)) X b) (h3:∀l,|lm+u (H l X)|≤ b)
  (h4:∀i j,|(lm*S i X+v (H i X))-(lm*S j X+v (H j X))|≤ b') :
  BG (fun Y=>Bl Ku.W Ku.p Kd.W Kd.p lm v u (fun i=>S i Y) (fun i=>H i Y)) X (200*(b+b')):=by
 have b0:=(h1 0).nonneg; have b0':=(abs_nonneg _).trans (h4 0 0)
 have pu:=Ps_BG Ku h0 hC hS h1 h2 h3 h4
 have pd:=Ps_BG Kd h0 hC hS h1 h2 h3 h4
 have s0:=sg_pos (hb fun i=>H i X); have s1:=sg_lt (hb fun i=>H i X)
 exact(pu.add ((sg_BG hH).mul (pd.sub pu) (show |sg (hb fun i=>H i X)|≤1 by rw[abs_of_pos s0]; exact s1.le) (Bl_near Ku Kd hC h3 h4 (s:=fun i=>S i X) (h:=fun i=>H i X)).2)).mono (by linarith)
lemma Bl_cp {ε C cu cd:ℝ} (Ku:Cor 1 ε C cu) (Kd:Cor 2 ε C cd) (hC:C*ε≤1/100) {lm:ℝ} {v u:ℝ→ℝ} {b b':ℝ} {s h:Fin 3→ℝ}
  (h3:∀l,|lm+u (h l)|≤ b) (h4:∀i j,|(lm*s i+v (h i))-(lm*s j+v (h j))|≤ b') (i j:Fin 3) :
  |Bl Ku.W Ku.p Kd.W Kd.p lm v u (cp s i j) (cp h i j)-Bl Ku.W Ku.p Kd.W Kd.p lm v u s h|≤ b+b':=by
 have b0:=(abs_nonneg _).trans (h3 0); have b0':=(abs_nonneg _).trans (h4 0 0)
 have a1:=abs_le.1 (Bl_near Ku Kd hC h3 h4).1
 have a2:=abs_le.1 (Bl_near Ku Kd hC (hS_cp h4 h3 i j).2 (hS_cp h4 h3 i j).1).1
 have e:∑l,(lm*cp s i j l+v (cp h i j l)) =∑l,(lm*s l+v (h l))+((lm*s j+v (h j))-(lm*s i+v (h i))):=by
  have:∀l,lm*cp s i j l+v (cp h i j l)=(lm*s l+v (h l))+if l=i then((lm*s j+v (h j))-(lm*s i+v (h i))) else 0:=fun l=>by
   by_cases e:l=i
   ·rw[e,cp_same,cp_same,if_pos rfl]; ring
   ·rw[cp_ne _ _ _ _ e,cp_ne _ _ _ _ e,if_neg e,add_zero]
  simp only[this,Finset.sum_add_distrib,Finset.sum_ite_eq' Finset.univ i,Finset.mem_univ,if_true]
 rw[e] at a2
 have:=abs_le.1 (h4 j i)
 rw[abs_le]; constructor<;>linarith
end
end FV
end
section
namespace FV
lemma MM_BG {S:Cf→ℝ} {X} {A:ℝ} (h:BG S X A):BG (fun Y=>MM (S Y)) X (A+A^2):=by
 have A0:=h.nonneg
 have M4:=MM_le (S X); have M0:=MM_pos (S X); have s0:=sg_pos (S X); have s1:=sg_lt (S X)
 refine h.un MM_d1 MM_d2 (by have:=MM_cont; fun_prop) (a:=1) (b:=1) ?_ ?_ (by nlinarith[sq_nonneg A])
 ·rw[abs_neg]; exact(bmul (show |MM (S X)|≤1 by rw[abs_of_pos M0]; linarith) (show |1-2*sg (S X)|≤1 by rw[abs_le]; constructor<;>linarith)).trans (by norm_num)
 ·exact(bmul (show |MM (S X)|≤1 by rw[abs_of_pos M0]; linarith) (show |1-6*MM (S X)|≤1 by rw[abs_le]; constructor<;>linarith)).trans (by norm_num)
section
variable{S H:Fin 3→ Cf→ℝ} {X:Cf}
lemma pp_BG (hH:∀i,BG (H i) X 2):BG (fun Y=>pp (fun i=>H i Y)/(1+pp fun i=>H i Y)) X 6000:=by
 set P:=pp fun i=>H i X with hP
 have P0:0≤P:=pp_nonneg _
 set r:=Real.sqrt P with hr
 have r0:0≤ r:=Real.sqrt_nonneg _
 have rP:r^2=P:=Real.sq_sqrt P0
 have sq1:∀i j:Fin 3,(H i X-H j X)^2≤P→ BG (fun Y=>(H i Y-H j Y)^2) X (8*r+16):=fun i j h=>by
  have:|H i X-H j X|≤ r:=abs_le_of_sq_le_sq (by rwa [rP]) r0
  refine((hH i).sub (hH j)).un (φ:=fun t=>t^2) (φ1:=fun t=>2*t) (φ2:=fun _=>2) (fun t=>?_) (fun t=>?_) continuous_const (a:=2*r) (b:=2) (bmul (by norm_num) this) (by norm_num) (by linarith)
  ·simpa using hasDerivAt_pow 2 t
  ·simpa using(hasDerivAt_id t).const_mul (2:ℝ)
 have h0:BG (fun Y=>pp fun i=>H i Y) X (24*r+48):=by
  have hPe:P=(H 0 X-H 1 X)^2+(H 0 X-H 2 X)^2+(H 1 X-H 2 X)^2:=rfl
  have a:=sq_nonneg (H 0 X-H 1 X); have b:=sq_nonneg (H 0 X-H 2 X); have c:=sq_nonneg (H 1 X-H 2 X)
  exact(((sq1 0 1 (by linarith)).add (sq1 0 2 (by linarith))).add (sq1 1 2 (by linarith))).mono (by linarith)
 obtain⟨l,⟨a0,g,k1,k2⟩,k3⟩:=h0
 have c1:ContDiffAt ℝ 2 (fun t:ℝ=>t/(1+t)) P:=contDiffAt_id.div (contDiffAt_const.add contDiffAt_id) (by show 1+P≠0; positivity)
 have c2:∀ᶠ t in nhds P,HasDerivAt (fun t:ℝ=>t/(1+t)) (((1+t)^2)⁻¹) t:=by
  filter_upwards[eventually_gt_nhds (show(-1:ℝ)<P by linarith)] with t ht
  have:1+t≠0:=by linarith
  refine((hasDerivAt_id' t).div ((hasDerivAt_id' t).const_add 1) this).congr_deriv ?_
  field_simp; ring
 have c3:HasDerivAt (fun t:ℝ=>((1+t)^2)⁻¹) (-2/(1+P)^3) P:=by
  have:1+P≠0:=by positivity
  refine((((hasDerivAt_id' P).const_add 1).fun_pow 2).inv (by positivity)).congr_deriv ?_
  field_simp; ring
 have i1:0<((1+P)^2)⁻¹:=by positivity
 have p1:((1+P)^2)⁻¹*(24*r+48)≤72:=by rw[←rP,inv_mul_le_iff₀ (by positivity)]; nlinarith[sq_nonneg (r-1),sq_nonneg (r^2)]
 have p2:|1/2*(-2/(1+P)^3)*ip g g|≤72*72:=by
  have:1/2*(-2/(1+P)^3)*ip g g = -(((1+P)^3)⁻¹*ip g g):=by field_simp
  have n:=ip_self_nonneg g
  rw[this,abs_neg,abs_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
  refine k2.trans ?_
  have x:1+P≤(1+P)^3:=by nlinarith[sq_nonneg P,mul_nonneg P0 (sq_nonneg P)]
  have y:(24*r+48)^2≤(1+P)*(72*72):=by rw[←rP]; nlinarith[sq_nonneg (r-1)]
  nlinarith
 refine⟨_,⟨by norm_num,_,k1.un c1 c2 c3,?_⟩,?_⟩
 ·refine(ip_sc k2 (abs_of_pos i1).le).trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
 ·have x1:=(bmul (abs_of_pos i1).le k3).trans p1
  have:=badd x1 p2; linarith
lemma NN_BG (hH:∀i,BG (H i) X 2):BG (fun Y=>NN fun i=>H i Y) X 50000:=by
 have h:BG (fun Y=>hb fun i=>H i Y) X 2:=(((BG.sum3 hH).cmul (1/3)).mono (by rw[abs_of_pos (by norm_num)]; norm_num)).congr fun Y=>by unfold hb; ring
 have P0:=pp_nonneg fun i=>H i X
 exact((MM_BG h).mul (pp_BG hH) (show |MM (hb fun i=>H i X)|≤1 by rw[abs_of_pos (MM_pos _)]; linarith[MM_le (hb fun i=>H i X)])
  (show |pp (fun i=>H i X)/(1+pp fun i=>H i X)|≤1 by rw[abs_of_nonneg (by positivity)]; exact(div_le_one (by positivity)).2 (by linarith))).mono (by norm_num)
lemma NN_abs (h):0≤NN h∧NN h≤1:=by
 have P0:=pp_nonneg h; have M0:=MM_pos (hb h); have:=MM_le (hb h)
 have x:0≤ pp h/(1+pp h):=by positivity
 have y:pp h/(1+pp h)≤1:=(div_le_one (by positivity)).2 (by linarith)
 unfold NN; constructor
 ·positivity
 ·nlinarith
lemma spread_le {t:Fin 3→ℝ} (i j:Fin 3):|t i-t j|≤1000*YY (1/1000) t:=by have:=YY_ge (show(0:ℝ)≤1/1000 by norm_num) t i j; have:=Real.add_one_le_exp (1/1000 * |t i-t j|); linarith
variable{P:Par} {θ:ℝ} (θ0:0≤θ) (θ1:θ≤1/10)
include θ0 θ1
lemma vv_u {h:ℝ} (hh:|θ*h|≤P.L/2):|P.L-θ*h|≤1∧|(P.L-θ*h)*vv1 h|≤3:=by
 have:=P.L0; have:=P.L1
 have a:|P.L-θ*h|≤1:=by have:=abs_le.1 hh; rw[abs_le]; constructor<;>linarith
 exact⟨a,(bmul a (vv1_abs h)).trans (by norm_num)⟩
lemma Phi_BG (hS:∀i,BG (S i) X 2) (hH:∀i,BG (H i) X 2) (hh:∀i,|θ*H i X|≤P.L/2) :
  BG (fun Y=>P.Phi θ (fun i=>S i Y) (fun i=>H i Y)) X (10^6*(1+YY (1/1000) (fun i=>S i X)+YY (1/1000) (fun i=>H i X))) ∧
  ∀i j,|P.Phi θ (cp (fun i=>S i X) i j) (cp (fun i=>H i X) i j)-P.Phi θ (fun i=>S i X) (fun i=>H i X)|≤10^6*(1+YY (1/1000) (fun i=>S i X)+YY (1/1000) (fun i=>H i X)):=by
 have L0:=P.L0; have L1:=P.L1; have e1:=P.e1; have e2:=P.e2; have ε0:=P.e0; have B0:=P.B0
 have B1:P.B≤1:=by
  have:P.c*P.L≤1*1:=mul_le_mul (by linarith[P.cu1,P.cu2]) (by linarith) L0.le (by norm_num)
  rw[P.hB]; linarith
 have Y1:=one_le_YY (show(0:ℝ)≤1/1000 by norm_num) fun i=>S i X
 have Y2:=one_le_YY (show(0:ℝ)≤1/1000 by norm_num) fun i=>H i X
 have v2:∀h,|vv2 h|≤1:=fun h=>by have:=MM_pos h; have:=MM_le h; unfold vv2 dl; rw[abs_of_pos (by positivity)]; linarith
 have v3:∀h,|vv3 h|≤1:=fun h=>by
  have:=sg_pos h; have:=sg_lt h
  rw[show vv3 h = -(vv2 h*(1-2*sg h)) by unfold vv3 vv2; ring,abs_neg]
  exact(bmul (v2 h) (show |1-2*sg h|≤1 by rw[abs_le]; constructor<;>linarith)).trans (by norm_num)
 have h1:∀l,BG (fun Y=>P.L*S l Y+vv (H l Y)) X 12:=fun l=>by
  have a:=(hH l).un vv_Vf.d1 vv_Vf.d2 (continuous_iff_continuousAt.2 fun t=>(vv_Vf.d3 t).continuousAt) (vv1_abs _) (v2 _) (B:=6) (by norm_num)
  exact(((hS l).cmul P.L).add a).mono (by rw[abs_of_pos L0]; linarith)
 have h2:∀l,BG (fun Y=>(P.L-θ*H l Y)*vv1 (H l Y)) X 12:=fun l=>by
  have χ:=(vv_u θ0 θ1 (hh l)).1
  have th:|(-θ)|≤1:=by rw[abs_neg,abs_of_nonneg θ0]; linarith
  have d1:∀t,HasDerivAt (fun t=>(P.L-θ*t)*vv1 t) (-θ*vv1 t+(P.L-θ*t)*vv2 t) t:=fun t=>by refine((((hasDerivAt_id' t).const_mul θ).const_sub P.L).mul (vv_Vf.d2 t)).congr_deriv (by ring)
  have d2:∀t,HasDerivAt (fun t=>-θ*vv1 t+(P.L-θ*t)*vv2 t) (-θ*vv2 t+(-θ*vv2 t+(P.L-θ*t)*vv3 t)) t:=fun t=>by refine(((vv_Vf.d2 t).const_mul (-θ)).add ((((hasDerivAt_id' t).const_mul θ).const_sub P.L).mul (vv_Vf.d3 t))).congr_deriv (by ring)
  have c2:Continuous vv2:=continuous_iff_continuousAt.2 fun t=>(vv_Vf.d3 t).continuousAt
  have c3:=vv_Vf.ct
  refine(hH l).un d1 d2 (by fun_prop) (a:=3) (b:=3) ?_ ?_ (by norm_num)
  ·exact(badd (bmul th (vv1_abs _)) (bmul χ (v2 _))).trans (by norm_num)
  ·exact(badd (bmul th (v2 _)) (badd (bmul th (v2 _)) (bmul χ (v3 _)))).trans (by norm_num)
 have h3:∀l,|P.L+(P.L-θ*H l X)*vv1 (H l X)|≤12:=fun l=>(badd (abs_of_pos L0).le (vv_u θ0 θ1 (hh l)).2).trans (by linarith)
 have h4:∀i j,|(P.L*S i X+vv (H i X))-(P.L*S j X+vv (H j X))|≤1000*YY (1/1000) (fun i=>S i X)+2000*YY (1/1000) (fun i=>H i X):=fun i j=>by
  have a:=bmul (show |P.L|≤1 by rw[abs_of_pos L0]; linarith) (spread_le (t:=fun i=>S i X) i j)
  have b:|vv (H i X)-vv (H j X)|≤2 * |H i X-H j X|:=by
   rcases le_total (H i X) (H j X) with hc | hc
   ·have:=vv_slope hc; rw[abs_of_nonneg (by linarith),abs_of_nonpos (by linarith)]; linarith
   ·have:=vv_slope hc; rw[abs_of_nonpos (by linarith),abs_of_nonneg (by linarith)]; linarith
  have c:=spread_le (t:=fun i=>H i X) i j
  rw[show(P.L*S i X+vv (H i X))-(P.L*S j X+vv (H j X))=P.L*(S i X-S j X)+(vv (H i X)-vv (H j X)) by ring]
  have:=badd a (b.trans (mul_le_mul_of_nonneg_left c (by norm_num))); linarith
 constructor
 ·exact(((Bl_BG P.Ku P.Kd (by linarith) (by linarith) hS hH h1 h2 h3 h4).add ((NN_BG hH).cmul (-(1/10^9)))).add (((YY_BG hS).add (YY_BG hH)).cmul P.B)).mono (by
   have:|P.B| * (YY (1/1000) (fun i=>S i X)+YY (1/1000) (fun i=>H i X))≤1*(YY (1/1000) (fun i=>S i X)+YY (1/1000) (fun i=>H i X)):=mul_le_mul_of_nonneg_right (by rwa [abs_of_pos B0]) (by linarith)
   have:|(-(1/10^9):ℝ)| = 1/10^9:=by rw[abs_neg,abs_of_pos (by norm_num)]
   rw[this]; linarith)
 ·intro i j
  have a:=Bl_cp P.Ku P.Kd (by linarith) (u:=fun t=>(P.L-θ*t)*vv1 t) (s:=fun i=>S i X) (h:=fun i=>H i X) h3 h4 i j
  have n1:=NN_abs (cp (fun i=>H i X) i j); have n2:=NN_abs fun i=>H i X
  have y1:=YY_cp (show(0:ℝ)≤1/1000 by norm_num) (by norm_num) (fun i=>S i X) i j; have y1':=YY_pos (1/1000) (cp (fun i=>S i X) i j)
  have y2:=YY_cp (show(0:ℝ)≤1/1000 by norm_num) (by norm_num) (fun i=>H i X) i j; have y2':=YY_pos (1/1000) (cp (fun i=>H i X) i j)
  have b:|NN (cp (fun i=>H i X) i j)-NN fun i=>H i X|≤1:=by rw[abs_le]; constructor<;>linarith
  have c:|YY (1/1000) (cp (fun i=>S i X) i j)-YY (1/1000) (fun i=>S i X)|≤2*YY (1/1000) (fun i=>S i X):=by rw[abs_le]; constructor<;>linarith
  have d:|YY (1/1000) (cp (fun i=>H i X) i j)-YY (1/1000) (fun i=>H i X)|≤2*YY (1/1000) (fun i=>H i X):=by rw[abs_le]; constructor<;>linarith
  have:=badd (badd a (bmul (show |(-(1/10^9):ℝ)|≤1 by rw[abs_neg,abs_of_pos (by norm_num)]; norm_num) b)) (bmul (show |P.B|≤1 by rwa [abs_of_pos B0]) (badd c d))
  refine le_trans (le_of_eq ?_) (this.trans (by linarith))
  unfold Par.Phi; congr 1; ring
lemma Pen_BG {c4 β:ℝ} (hc:0<c4) (hc1:c4≤1/10000) (hβ:0≤β) (hβ1:β≤1) (hS:∀i,BG (S i) X 2) (hH:∀i,BG (H i) X 2) (hh:∀i,|θ*H i X|≤P.L/2) :
  BG (fun Y=>P.Pen β c4 (P.L-P.L/4) θ (fun i=>S i Y) (fun i=>H i Y)) X (c4*(10^6*QQ c4 (P.L-P.L/4) θ (fun i=>S i X) (fun i=>H i X))) ∧
  (∀i j,|P.Pen β c4 (P.L-P.L/4) θ (cp (fun i=>S i X) i j) (cp (fun i=>H i X) i j)-P.Pen β c4 (P.L-P.L/4) θ (fun i=>S i X) (fun i=>H i X)|≤ c4*(10^6*QQ c4 (P.L-P.L/4) θ (fun i=>S i X) (fun i=>H i X))) ∧
  BG (fun Y=>Gm fun i=>EE c4 (P.L-P.L/4) θ (H i Y)) X (Gm fun i=>EE c4 (P.L-P.L/4) θ (H i X)):=by
 have L0:=P.L0; have L1:=P.L1; have e1:=P.e1; have e2:=P.e2; have ε0:=P.e0
 have Y1:=one_le_YY (show(0:ℝ)≤1/1000 by norm_num) fun i=>S i X
 have Y2:=one_le_YY (show(0:ℝ)≤1/1000 by norm_num) fun i=>H i X
 have hQ:=(QQ_ge c4 (P.L-P.L/4) θ (fun i=>S i X) (fun i=>H i X)).2.2
 set A:=P.L-P.L/4 with hAd
 have A0:0≤A:=by linarith
 have A1:A≤1/2:=by linarith
 have hh2:∀i,|θ*H i X|≤1/2:=fun i=>(hh i).trans (by linarith)
 have hE:BG (fun Y=>Gm fun i=>EE c4 A θ (H i Y)) X (Gm fun i=>EE c4 A θ (H i X)):=by
  refine Gm_BG (T:=fun i Y=>EE c4 A θ (H i Y)) fun i=>(hH i).un (EE_d1 c4 A θ) (EE_d2 c4 A θ) (continuous_iff_continuousAt.2 fun t=>(EE_d3 c4 A θ t).continuousAt) (EE1_abs hc A0 A1 (hh2 i)) (EE2_abs hc A0 A1 θ0 (MM_le _)) ?_
  have:c4*θ≤ c4*(1/10):=mul_le_mul_of_nonneg_left θ1 hc.le
  linarith
 set G:=Gm fun i=>EE c4 A θ (H i X) with hG
 have G0:0<G:=Gm_pos _
 have cG:0<c4*G:=by positivity
 have fG:∀i,ff c4 A θ (H i X)≤G:=fun i=>Gm_ge (fun i=>EE c4 A θ (H i X)) i
 have bds:=fun i=>ff_bounds hc (by linarith) A0 A1 θ0 (by linarith) (hh2 i) (MM_le (H i X)) (by norm_num)
 have up:∀i,4*c4*(1/4+θ+c4)*ff c4 A θ (H i X)≤2*(c4*G):=fun i=>by
  have:4*c4*(1/4+θ+c4)*ff c4 A θ (H i X)≤4*c4*(1/2)*G:=mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (fG i) (ff_pos _ _ _ _).le (by positivity)
  linarith
 have b1:∀i,|ff1 c4 A θ (H i X)|≤ c4*G:=fun i=>(bds i).1.trans (mul_le_mul_of_nonneg_left (fG i) hc.le)
 have b2:∀i,|ff2 c4 A θ (H i X)|≤2*(c4*G):=fun i=>(bds i).2.1.trans (up i)
 have b3:∀i,|ff3 c4 A θ (H i X)|≤2*(c4*G):=fun i=>(bds i).2.2.trans (up i)
 have vf:=ff_Vf c4 A θ
 have c2:Continuous (ff2 c4 A θ):=continuous_iff_continuousAt.2 fun t=>(vf.d3 t).continuousAt
 have h1:∀l,BG (fun Y=>0*S l Y+ff c4 A θ (H l Y)) X (20*(c4*G)):=fun l=>
  (((hS l).cmul 0).add ((hH l).un vf.d1 vf.d2 c2 (b1 l) (b2 l) (B:=20*(c4*G)) (by linarith))).mono (by rw[abs_zero]; linarith)
 have χ:∀l,|P.L-θ*H l X|≤1:=fun l=>(vv_u θ0 θ1 (hh l)).1
 have h2:∀l,BG (fun Y=>(P.L-θ*H l Y)*ff1 c4 A θ (H l Y)) X (20*(c4*G)):=fun l=>by
  have th:|(-θ)|≤1:=by rw[abs_neg,abs_of_nonneg θ0]; linarith
  have d1:∀t,HasDerivAt (fun t=>(P.L-θ*t)*ff1 c4 A θ t) (-θ*ff1 c4 A θ t+(P.L-θ*t)*ff2 c4 A θ t) t:=fun t=>by refine((((hasDerivAt_id' t).const_mul θ).const_sub P.L).mul (vf.d2 t)).congr_deriv (by ring)
  have d2:∀t,HasDerivAt (fun t=>-θ*ff1 c4 A θ t+(P.L-θ*t)*ff2 c4 A θ t) (-θ*ff2 c4 A θ t+(-θ*ff2 c4 A θ t+(P.L-θ*t)*ff3 c4 A θ t)) t:=fun t=>by refine(((vf.d2 t).const_mul (-θ)).add ((((hasDerivAt_id' t).const_mul θ).const_sub P.L).mul (vf.d3 t))).congr_deriv (by ring)
  have c3:=vf.ct
  refine(hH l).un d1 d2 (by fun_prop) (a:=3*(c4*G)) (b:=6*(c4*G)) ?_ ?_ (by linarith)
  ·exact(badd (bmul th (b1 l)) (bmul (χ l) (b2 l))).trans (by linarith)
  ·exact(badd (bmul th (b2 l)) (badd (bmul th (b2 l)) (bmul (χ l) (b3 l)))).trans (by linarith)
 have h3:∀l,|0+(P.L-θ*H l X)*ff1 c4 A θ (H l X)|≤20*(c4*G):=fun l=>by rw[zero_add]; exact(bmul (χ l) (b1 l)).trans (by linarith)
 have h4:∀i j,|(0*S i X+ff c4 A θ (H i X))-(0*S j X+ff c4 A θ (H j X))|≤1000*(c4*G*YY (1/1000) (fun i=>H i X)):=fun i j=>by
  rw[zero_mul,zero_mul,zero_add,zero_add]
  refine(exp_diff _ _ (fG i) (fG j)).trans ?_
  have:=mul_le_mul_of_nonneg_right ((EE_diff hc A0 A1 (hh2 i) (hh2 j)).trans (mul_le_mul_of_nonneg_left (spread_le (t:=fun i=>H i X) i j) hc.le)) G0.le
  linarith
 have p1:0<c4*G*YY (1/1000) (fun i=>S i X):=by positivity
 have p2:c4*G≤ c4*G*YY (1/1000) (fun i=>S i X):=le_mul_of_one_le_right cG.le Y1
 have p3:0<c4*G*YY (1/1000) (fun i=>H i X):=by positivity
 have hQ':=mul_le_mul_of_nonneg_left hQ hc.le
 have bc:|β*c4|≤ c4:=by rw[abs_of_nonneg (by positivity)]; exact mul_le_of_le_one_left hc.le hβ1
 have a1:|G|≤G:=(abs_of_pos G0).le
 refine⟨?_,fun i j=>?_,hE⟩
 ·refine((Bl_BG P.Ku P.Kd (by linarith) (by linarith) hS hH h1 h2 h3 h4).add (((hE.mul (YY_BG hS) a1 (abs_of_pos (YY_pos _ _)).le).add (hE.mul (YY_BG hH) a1 (abs_of_pos (YY_pos _ _)).le)).cmul (β*c4))).mono ?_
  have:|β*c4| * (G*YY (1/1000) (fun i=>S i X)+YY (1/1000) (fun i=>S i X)*G+G*YY (1/1000) (fun i=>S i X)+(G*YY (1/1000) (fun i=>H i X)+YY (1/1000) (fun i=>H i X)*G+G*YY (1/1000) (fun i=>H i X))) ≤
   c4*(G*YY (1/1000) (fun i=>S i X)+YY (1/1000) (fun i=>S i X)*G+G*YY (1/1000) (fun i=>S i X)+(G*YY (1/1000) (fun i=>H i X)+YY (1/1000) (fun i=>H i X)*G+G*YY (1/1000) (fun i=>H i X))):=mul_le_mul_of_nonneg_right bc (by positivity)
  linarith
 ·have a:=Bl_cp P.Ku P.Kd (by linarith) (u:=fun t=>(P.L-θ*t)*ff1 c4 A θ t) (s:=fun i=>S i X) (h:=fun i=>H i X) h3 h4 i j
  have cc:(fun l=>EE c4 A θ (cp (fun i=>H i X) i j l))=cp (fun i=>EE c4 A θ (H i X)) i j:=by
   funext l; by_cases hl:l=i
   ·rw[hl,cp_same,cp_same]
   ·rw[cp_ne _ _ _ _ hl,cp_ne _ _ _ _ hl]
  have g1:=Gm_cp (fun i=>EE c4 A θ (H i X)) i j
  have g2:=Gm_pos (cp (fun i=>EE c4 A θ (H i X)) i j)
  have key:∀T:Fin 3→ℝ,|Gm (cp (fun i=>EE c4 A θ (H i X)) i j)*YY (1/1000) (cp T i j)-G*YY (1/1000) T|≤3*(G*YY (1/1000) T):=fun T=>by
   have y1:=YY_cp (show(0:ℝ)≤1/1000 by norm_num) (by norm_num) T i j; have y1':=YY_pos (1/1000) (cp T i j); have y:=YY_pos (1/1000) T
   have:Gm (cp (fun i=>EE c4 A θ (H i X)) i j)*YY (1/1000) (cp T i j)≤((1+1/1000)*G)*((1+3*(1/1000))*YY (1/1000) T):=mul_le_mul g1 y1 y1'.le (by positivity)
   have z:0<Gm (cp (fun i=>EE c4 A θ (H i X)) i j)*YY (1/1000) (cp T i j):=by positivity
   have w:0<G*YY (1/1000) T:=by positivity
   rw[abs_le]; constructor<;>linarith
  have:=badd a (bmul bc (badd (key fun i=>S i X) (key fun i=>H i X)))
  refine le_trans (le_of_eq ?_) (this.trans (by linarith))
  unfold Par.Pen; rw[cc]; congr 1; ring
end
end FV
end
section
namespace FV
noncomputable def Lf (s0 C1 Cn Cp Ψ:ℝ) (D z p:Fin 3→ℝ) (Q H:ℝ):ℝ:=
 Ψ+(z 0*D 0+z 1*D 1+z 2*D 2)+s0*((z 0+z 1+z 2)*Q)+C1*((z 0*z 1+z 0*z 2+z 1*z 2)*Q)+Cn*(H*Q)+Cp*((p 0+p 1+p 2)*Q)
def UL (f:Cf→ℝ) (X:Cf) (b:ℝ):Prop:=∃g l,HasGL f X g l∧l≤ b
lemma UL.add {f k X a b} (h:UL f X a) (h':UL k X b):UL (fun Y=>f Y+k Y) X (a+b):=by obtain⟨g,l,h1,h2⟩:=h; obtain⟨g',l',h1',h2'⟩:=h'; exact⟨_,_,h1.add h1',add_le_add h2 h2'⟩
lemma UL.cmul {f X a} (h:UL f X a) {c:ℝ} (hc:0≤ c):UL (fun Y=>c*f Y) X (c*a):=by obtain⟨g,l,h1,h2⟩:=h; exact⟨_,_,h1.cmul c,mul_le_mul_of_nonneg_left h2 hc⟩
theorem lift_interior {X:Cf} {Ψ Q H:Cf→ℝ} {D z p:Fin 3→ Cf→ℝ} {gz:Fin 3→ Cf} {lz N q:Fin 3→ℝ} {C a0 κ s2 s0 C1 Cn Cp lΨ AH lH:ℝ} {gΨ:Cf}
  (hC:1≤C) (hκ:0≤κ) (hκ1:κ≤1) (hs2:0≤ s2) (Q1:1≤Q X)
  (h1:HasGL Ψ X gΨ lΨ) (h2:lΨ +∑i,q i*D i X≤-(a0*Q X))
  (hD:∀i,BG (D i) X (C*Q X)) (hD':∀i,|D i X|≤C*Q X) (hQ:BG Q X (C*Q X)) (hq:∀i,|q i|≤5)
  (hz:∀i,HasGL (z i) X (gz i) (lz i)) (hz1:∀i j,i≠j→ ip (gz i) (gz j)=0) (hz2:∀i,ip (gz i) (gz i)≤(N i)^2) (hz3:∀i,|lz i-q i|≤κ+C*N i)
  (hz4:∀i,0≤ z i X∧z i X≤2∧z i X≤N i)
  (hp:∀i,∃lp,LB (p i) X s2 lp∧lp≤-N i+κ) (hp1:∀i,|p i X|≤ s2)
  (hH:LB H X AH lH) (hH0:0≤H X) (hH1:lH+C*(AH+H X)≤κ)
  (c0:0≤ s0) (c1:0≤C1) (c2:0≤Cn) (c3:C^2+2*C+3*C*s0+22*C*C1≤Cp) (c4:18*s0+3*κ*C+Cn*κ+Cp*(3*κ+6*s2*C)≤ a0/2) :
  UL (fun Y=>Lf s0 C1 Cn Cp (Ψ Y) (fun i=>D i Y) (fun i=>z i Y) (fun i=>p i Y) (Q Y) (H Y)) X (-(a0/2*Q X)):=by
 have N0:∀i,0≤N i:=fun i=>(hz4 i).1.trans (hz4 i).2.2
 have Q0:0≤Q X:=by linarith
 have CQ:0≤C*Q X:=by positivity
 have zb:∀i,|z i X|≤N i:=fun i=>by rw[abs_of_nonneg (hz4 i).1]; exact(hz4 i).2.2
 have zb2:∀i,|z i X|≤2:=fun i=>by rw[abs_of_nonneg (hz4 i).1]; exact(hz4 i).2.1
 have lzb:∀i,|lz i|≤6+C*N i:=fun i=>by have:=badd (hz3 i) (hq i); rw[sub_add_cancel] at this; linarith
 have zLB:∀i,LB (z i) X (N i) (lz i):=fun i=>⟨N0 i,_,hz i,hz2 i⟩
 obtain⟨lQ,hQ1,hQ2⟩:=hQ
 have t1:∀i,UL (fun Y=>z i Y*D i Y) X (q i*D i X+(κ*C+(C^2+2*C)*N i)*Q X):=fun i=>by
  obtain⟨lD,e1,e2⟩:=hD i
  obtain⟨r,r1,-,g,k1,-⟩:=(zLB i).mul e1 le_rfl le_rfl
  refine⟨g,_,k1,?_⟩
  have a1:=(abs_le.1 (bmul (zb i) e2)).2
  have a2:=(abs_le.1 (bmul (hz3 i) (hD' i))).2
  have a3:=(abs_le.1 r1).2
  linarith
 have t2:UL (fun Y=>(z 0 Y+z 1 Y+z 2 Y)*Q Y) X ((18+3*C*(N 0+N 1+N 2))*Q X):=by
  have s:=((zLB 0).add (zLB 1)).add (zLB 2)
  have sb:=badd (badd (zb 0) (zb 1)) (zb 2)
  obtain⟨r,r1,-,g,k1,-⟩:=s.mul hQ1 le_rfl le_rfl
  refine⟨g,_,k1,?_⟩
  have a1:=(abs_le.1 (bmul sb hQ2)).2
  have a2:=mul_le_mul_of_nonneg_left (abs_le.1 (badd (badd (lzb 0) (lzb 1)) (lzb 2))).2 Q0
  have a3:=(abs_le.1 r1).2
  linarith
 have pr:∀i j,i≠j→ LB (fun Y=>z i Y*z j Y) X (2*N j+2*N i) (z i X*lz j+z j X*lz i):=fun i j hij=>by
  have h:=(hz i).mul (hz j)
  rw[hz1 i j hij,add_zero] at h
  exact⟨by linarith[N0 i,N0 j],_,h,ip_tri (by linarith[N0 j]) (by linarith[N0 i]) (ip_sc (hz2 j) (zb2 i)) (ip_sc (hz2 i) (zb2 j))⟩
 have prl:∀i j,z i X*lz j+z j X*lz i≤(6+2*C)*(N i+N j):=fun i j=>by
  have x:∀i j,z i X*lz j≤6*N i+2*(C*N j):=fun i j=>by
   have a:=mul_le_mul_of_nonneg_left (abs_le.1 (lzb j)).2 (hz4 i).1
   have b:z i X*(C*N j)≤2*(C*N j):=mul_le_mul_of_nonneg_right (hz4 i).2.1 (by have:=N0 j; positivity)
   have c:=(hz4 i).2.2
   linarith
  linarith[x i j,x j i]
 have prv:∀i j,0≤ z i X*z j X∧z i X*z j X≤N i+N j:=fun i j=>by
  have a:=hz4 i; have b:=hz4 j
  have:z i X*z j X≤2*N j:=mul_le_mul a.2.1 b.2.2 b.1 (by norm_num)
  have:z i X*z j X≤N i*2:=mul_le_mul a.2.2 b.2.1 b.1 (N0 i)
  exact⟨mul_nonneg a.1 b.1,by linarith⟩
 have t3:UL (fun Y=>(z 0 Y*z 1 Y+z 0 Y*z 2 Y+z 1 Y*z 2 Y)*Q Y) X ((22*C*(N 0+N 1+N 2))*Q X):=by
  have s:=((pr 0 1 (by decide)).add (pr 0 2 (by decide))).add (pr 1 2 (by decide))
  have v0:=prv 0 1; have v1:=prv 0 2; have v2:=prv 1 2
  have sb:|z 0 X*z 1 X+z 0 X*z 2 X+z 1 X*z 2 X|≤2*(N 0+N 1+N 2):=by rw[abs_of_nonneg (by linarith)]; linarith
  obtain⟨r,r1,-,g,k1,-⟩:=s.mul hQ1 le_rfl le_rfl
  refine⟨g,_,k1,?_⟩
  have a1:=(abs_le.1 (bmul sb hQ2)).2
  have a2:=mul_le_mul_of_nonneg_left (add_le_add (add_le_add (prl 0 1) (prl 0 2)) (prl 1 2)) Q0
  have a3:=(abs_le.1 r1).2
  have NQ:0≤(N 0+N 1+N 2)*Q X:=mul_nonneg (by linarith[N0 0,N0 1,N0 2]) Q0
  have CNQ:1*((N 0+N 1+N 2)*Q X)≤C*((N 0+N 1+N 2)*Q X):=mul_le_mul_of_nonneg_right hC NQ
  linarith
 have t4:UL (fun Y=>H Y*Q Y) X (κ*Q X):=by
  obtain⟨r,r1,-,g,k1,-⟩:=hH.mul hQ1 le_rfl le_rfl
  refine⟨g,_,k1,?_⟩
  have a1:=(abs_le.1 (bmul (abs_of_nonneg hH0).le hQ2)).2
  have a2:=mul_le_mul_of_nonneg_right hH1 Q0
  have a3:=(abs_le.1 r1).2
  linarith
 have t5:UL (fun Y=>(p 0 Y+p 1 Y+p 2 Y)*Q Y) X ((-(N 0+N 1+N 2)+3*κ+6*s2*C)*Q X):=by
  obtain⟨l0,e0,e0'⟩:=hp 0; obtain⟨l1,e1,e1'⟩:=hp 1; obtain⟨l2,e2,e2'⟩:=hp 2
  obtain⟨r,r1,-,g,k1,-⟩:=((e0.add e1).add e2).mul hQ1 le_rfl le_rfl
  refine⟨g,_,k1,?_⟩
  have a1:=(abs_le.1 (bmul (badd (badd (hp1 0) (hp1 1)) (hp1 2)) hQ2)).2
  have a2:=mul_le_mul_of_nonneg_left (add_le_add (add_le_add e0' e1') e2') Q0
  have a3:=(abs_le.1 r1).2
  linarith
 have Cp0:0≤Cp:=le_trans (by positivity) c3
 obtain⟨g,l,k1,k2⟩:=((((UL.add ⟨gΨ,lΨ,h1,le_rfl⟩ (((t1 0).add (t1 1)).add (t1 2))).add (t2.cmul c0)).add (t3.cmul c1)).add (t4.cmul c2)).add (t5.cmul Cp0)
 refine⟨g,l,k1,k2.trans ?_⟩
 rw[Fin.sum_univ_three] at h2
 have NQ:0≤(N 0+N 1+N 2)*Q X:=mul_nonneg (by linarith[N0 0,N0 1,N0 2]) Q0
 have x1:=mul_le_mul_of_nonneg_right c3 NQ
 have x2:=mul_le_mul_of_nonneg_right c4 Q0
 linarith
set_option maxHeartbeats 1600000 in
theorem lift_jump {C s0 C1 Cn Cp s1 s2 Q Q1 Q2 Ψ Ψ1 Ψ2 zi u v H H1 H2 dj dk e1 e2 e3 f1 f2 f3 P P1 P2:ℝ}
  (hC:1≤C) (hQ:1≤Q) (hQ1:0≤Q1∧Q1≤101/100*Q) (hQ2:0≤Q2∧Q2≤101/100*Q) (hs1:0≤ s1) (hs1':s1≤1/100) (hs2:0≤ s2)
  (hzi:|zi-1|≤ s1) (hu:0≤ u∧u≤1+s1) (hv:0≤ v∧v≤1+s1)
  (hDi:|1/2*(Ψ1+Ψ2)-Ψ|≤C*Q) (hdj:|dj|≤C*Q) (hdk:|dk|≤C*Q)
  (he1:|e1|≤101/100*(C*Q)) (he2:|e2|≤101/100*(C*Q)) (he3:|e3|≤101/100*(C*Q)) (hf1:|f1|≤101/100*(C*Q)) (hf2:|f2|≤101/100*(C*Q)) (hf3:|f3|≤101/100*(C*Q))
  (hP:-(3*s2)≤P) (hP1:P1≤0) (hP2:P2≤0) (hH1:0≤H1) (hH2:0≤H2)
  (hHa:101/100*(1/2*(H1+H2))≤H) (hHb:2/5≤ u→ 2/5≤ v→ 101/100*(1/2*(H1+H2))+1/20≤H)
  (c0:0≤ s0) (c0':s0≤1) (c1:13*C≤C1) (c2:20*(6*C+1+C1)≤Cn) (c3:0≤Cp) (c4:s1*C+3*Cp*s2≤ s0/5) :
  1/2*((Ψ1+(u*e1+u*e2+v*e3)+s0*((u+u+v)*Q1)+C1*((u*u+u*v+u*v)*Q1)+Cn*(H1*Q1)+Cp*(P1*Q1)) +
   (Ψ2+(v*f1+u*f2+v*f3)+s0*((v+u+v)*Q2)+C1*((v*u+v*v+u*v)*Q2)+Cn*(H2*Q2)+Cp*(P2*Q2))) ≤
   Ψ+(zi*(1/2*(Ψ1+Ψ2)-Ψ)+u*dj+v*dk)+s0*((zi+u+v)*Q)+C1*((zi*u+zi*v+u*v)*Q)+Cn*(H*Q)+Cp*(P*Q):=by
 obtain⟨u0,u1⟩:=hu; obtain⟨v0,v1⟩:=hv
 have Q0:0≤Q:=by linarith
 have CQ:0≤C*Q:=by positivity
 have C10:0≤C1:=by linarith
 have Cn0:0≤Cn:=by linarith
 have uCQ:0≤ u*(C*Q):=by positivity
 have vCQ:0≤ v*(C*Q):=by positivity
 have z1:=abs_le.1 hzi
 have a0:=(abs_le.1 (bmul hzi hDi)).1
 have b1:∀{w x B:ℝ},0≤ w→|x|≤B→ w*x≤ w*B∧-(w*B)≤ w*x:=fun hw hx=>by have:=abs_le.1 hx; constructor<;>nlinarith
 have a1:=(b1 u0 hdj).2; have a2:=(b1 v0 hdk).2
 have a3:=(b1 u0 he1).1; have a4:=(b1 u0 he2).1; have a5:=(b1 v0 he3).1
 have a6:=(b1 v0 hf1).1; have a7:=(b1 u0 hf2).1; have a8:=(b1 v0 hf3).1
 have m1:∀{w Q'},0≤ w→ Q'≤101/100*Q→ w*Q'≤ w*(101/100*Q):=fun hw h=>mul_le_mul_of_nonneg_left h hw
 have s1':=mul_le_mul_of_nonneg_left (add_le_add (m1 (show 0≤ u+u+v by linarith) hQ1.2) (m1 (show 0≤ v+u+v by linarith) hQ2.2)) c0
 have uv0:0≤ u*v:=by positivity
 have s2':=mul_le_mul_of_nonneg_left (add_le_add (m1 (show 0≤ u*u+u*v+u*v by nlinarith) hQ1.2) (m1 (show 0≤ v*u+v*v+u*v by nlinarith) hQ2.2)) C10
 have s3':=mul_le_mul_of_nonneg_left (add_le_add (m1 hH1 hQ1.2) (m1 hH2 hQ2.2)) Cn0
 have s4:Cp*(P1*Q1)≤0:=mul_nonpos_of_nonneg_of_nonpos c3 (mul_nonpos_of_nonpos_of_nonneg hP1 hQ1.1)
 have s5:Cp*(P2*Q2)≤0:=mul_nonpos_of_nonneg_of_nonpos c3 (mul_nonpos_of_nonpos_of_nonneg hP2 hQ2.1)
 have s6:Cp*(-(3*s2)*Q)≤Cp*(P*Q):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP Q0) c3
 have key:0≤(-(s1*C)-26/10*(C*(u+v)))+s0*((zi+u+v)-101/100*(3/2*(u+v)))+C1*((zi*u+zi*v+u*v)-101/100*(1/2*(u+v)^2+u*v))+Cn*(H-101/100*(1/2*(H1+H2)))-3*Cp*s2:=by
  set w:=u+v with hw
  have w0:0≤ w:=by linarith
  have w2:w≤202/100:=by linarith
  have uvw:u*v≤1/4*w^2:=by rw[hw]; nlinarith[sq_nonneg (u-v)]
  have k1:zi*u+zi*v+u*v-101/100*(1/2*w^2+u*v)≥w*(99/100-51/100*w):=by
   have:(1-s1)*w≤ zi*w:=mul_le_mul_of_nonneg_right (by linarith) w0
   have:99/100*w≤(1-s1)*w:=mul_le_mul_of_nonneg_right (by linarith) w0
   have e:zi*u+zi*v=zi*w:=by rw[hw]; ring
   rw[e]; nlinarith
  have k3:=mul_le_mul_of_nonneg_left k1 C10
  rcases le_total w (3/2) with h | h
  ·have k2:s0*(1/5)≤ s0*((zi+u+v)-101/100*(3/2*w)):=mul_le_mul_of_nonneg_left (by linarith) c0
   have k4:C1*(w*(1/5))≤C1*(w*(99/100-51/100*w)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) w0) C10
   have k5:13*C*(w*(1/5))≤C1*(w*(1/5)):=mul_le_mul_of_nonneg_right c1 (by positivity)
   have k6:0≤Cn*(H-101/100*(1/2*(H1+H2))):=mul_nonneg Cn0 (by linarith)
   linarith
  ·have hb:=hHb (by linarith) (by linarith)
   have k2:s0*(-(1/2))≤ s0*((zi+u+v)-101/100*(3/2*w)):=mul_le_mul_of_nonneg_left (by linarith) c0
   have k4:C1*(-(1/2))≤C1*(w*(99/100-51/100*w)):=mul_le_mul_of_nonneg_left (by nlinarith) C10
   have k6:Cn*(1/20)≤Cn*(H-101/100*(1/2*(H1+H2))):=mul_le_mul_of_nonneg_left (by linarith) Cn0
   have k7:C*w≤C*(202/100):=mul_le_mul_of_nonneg_left w2 (by linarith)
   linarith
 have key':=mul_nonneg key Q0
 linarith
end FV
end
section
namespace FV
lemma QQ_cp {c4 A θ:ℝ} (s h:Fin 3→ℝ) (i j:Fin 3):0≤QQ c4 A θ (cp s i j) (cp h i j)∧QQ c4 A θ (cp s i j) (cp h i j)≤101/100*QQ c4 A θ s h:=by
 have cc:(fun l=>EE c4 A θ (cp h i j l))=cp (fun i=>EE c4 A θ (h i)) i j:=by
  funext l; by_cases hl:l=i
  ·rw[hl,cp_same,cp_same]
  ·rw[cp_ne _ _ _ _ hl,cp_ne _ _ _ _ hl]
 have g1:=Gm_cp (fun i=>EE c4 A θ (h i)) i j
 have g2:=Gm_pos (cp (fun i=>EE c4 A θ (h i)) i j)
 have g3:=Gm_pos (fun i=>EE c4 A θ (h i))
 have y1:=YY_cp (show(0:ℝ)≤1/1000 by norm_num) (by norm_num) s i j; have y1':=YY_pos (1/1000) (cp s i j)
 have y2:=YY_cp (show(0:ℝ)≤1/1000 by norm_num) (by norm_num) h i j; have y2':=YY_pos (1/1000) (cp h i j)
 have y3:=YY_pos (1/1000) s; have y4:=YY_pos (1/1000) h
 unfold QQ; rw[cc]
 constructor
 ·positivity
 ·calc
   _≤((1+1/1000)*(1+Gm fun i=>EE c4 A θ (h i)))*((1+3*(1/1000))*(1+YY (1/1000) s+YY (1/1000) h)):=mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
   _=(1+1/1000)*(1+3*(1/1000))*((1+Gm fun i=>EE c4 A θ (h i))*(1+YY (1/1000) s+YY (1/1000) h)):=by ring
   _≤_:=mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
noncomputable def Par.DD (P:Par) (η c4 θ:ℝ) (i:Fin 3) (s h:Fin 3→ℝ):ℝ:=Av i (P.Psi η c4 θ) s h-P.Psi η c4 θ s h
section
variable{S H:Fin 3→ Cf→ℝ} {X:Cf} {P:Par} {θ η c4:ℝ} (θ0:0≤θ) (θ1:θ≤1/10) (hη:0≤η) (hη1:η≤1) (hc:0<c4) (hc1:c4≤1/10000)
include θ0 θ1 hη hη1 hc hc1
lemma Psi_BG (hS:∀i,BG (S i) X 2) (hH:∀i,BG (H i) X 2) (hh:∀i,|θ*H i X|≤P.L/2) :
  BG (fun Y=>P.Psi η c4 θ (fun i=>S i Y) (fun i=>H i Y)) X (2*10^6*QQ c4 (P.L-P.L/4) θ (fun i=>S i X) (fun i=>H i X)) ∧
  ∀i j,|P.Psi η c4 θ (cp (fun i=>S i X) i j) (cp (fun i=>H i X) i j)-P.Psi η c4 θ (fun i=>S i X) (fun i=>H i X)|≤2*10^6*QQ c4 (P.L-P.L/4) θ (fun i=>S i X) (fun i=>H i X):=by
 have β0:0≤P.c*(P.L/4)^2/200:=by have:=P.c0; positivity
 have β1:P.c*(P.L/4)^2/200≤1:=by
  have L0:=P.L0; have L1:=P.L1; have c0:=P.c0; have:P.c≤1:=by linarith[P.cu1,P.cu2,P.e1]
  have:(P.L/4)^2≤1:=by nlinarith
  have:P.c*(P.L/4)^2≤1*1:=mul_le_mul (by linarith) this (by positivity) (by norm_num)
  linarith
 obtain⟨a1,a2⟩:=Phi_BG θ0 θ1 (P:=P) hS hH hh
 obtain⟨b1,b2,-⟩:=Pen_BG θ0 θ1 (P:=P) hc hc1 β0 β1 hS hH hh
 obtain⟨-,q2,-⟩:=QQ_ge c4 (P.L-P.L/4) θ (fun i=>S i X) (fun i=>H i X)
 have Q0:0≤QQ c4 (P.L-P.L/4) θ (fun i=>S i X) (fun i=>H i X):=by linarith[(QQ_ge c4 (P.L-P.L/4) θ (fun i=>S i X) (fun i=>H i X)).1]
 have e:∀x,|η/c4| * (c4*x)=η*x:=fun x=>by rw[abs_of_nonneg (by positivity)]; field_simp
 have e':=mul_le_mul_of_nonneg_right hη1 Q0
 constructor
 ·exact(a1.add (b1.cmul (η/c4))).mono (by rw[e]; linarith)
 ·intro i j
  have:=badd (a2 i j) (bmul le_rfl (b2 i j) (a:=η/c4))
  rw[e] at this
  refine le_trans (le_of_eq ?_) (this.trans (by linarith))
  unfold Par.Psi; congr 1; ring
lemma DD_BG (hS:∀i,BG (S i) X 2) (hH:∀i,BG (H i) X 2) (hh:∀i,|θ*H i X|≤P.L/2) (i:Fin 3) :
  BG (fun Y=>P.DD η c4 θ i (fun i=>S i Y) (fun i=>H i Y)) X (10^7*QQ c4 (P.L-P.L/4) θ (fun i=>S i X) (fun i=>H i X)) ∧
  |P.DD η c4 θ i (fun i=>S i X) (fun i=>H i X)|≤10^7*QQ c4 (P.L-P.L/4) θ (fun i=>S i X) (fun i=>H i X):=by
 obtain⟨a1,a2⟩:=Psi_BG θ0 θ1 hη hη1 hc hc1 (P:=P) hS hH hh
 have q:=fun j=>QQ_cp (c4:=c4) (A:=P.L-P.L/4) (θ:=θ) (fun i=>S i X) (fun i=>H i X) i j
 have b:=fun j=>(Psi_BG θ0 θ1 hη hη1 hc hc1 (P:=P) (cp_BG hS i j) (cp_BG hH i j) (fun l=>by obtain⟨m,e⟩:=cp_val (fun a=>H a X) i j l; rw[e]; exact hh m)).1
 have Q0:0≤QQ c4 (P.L-P.L/4) θ (fun i=>S i X) (fun i=>H i X):=by linarith[(QQ_ge c4 (P.L-P.L/4) θ (fun i=>S i X) (fun i=>H i X)).1]
 obtain⟨j,k,e⟩:∃j k,oth i=[j,k]:=by fin_cases i<;>exact⟨_,_,rfl⟩
 constructor
 ·refine((((b j).add (b k)).cmul (1/2)).sub a1).mono (B:=10^7*QQ c4 (P.L-P.L/4) θ (fun i=>S i X) (fun i=>H i X)) ?_ |>.congr fun Y=>?_
  ·have:=(q j).2; have:=(q k).2; rw[abs_of_pos (by norm_num)]; linarith
  ·simp only[Par.DD,Av,e,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
 ·have:=bmul (show |(1/2:ℝ)|≤1/2 by norm_num) (badd (a2 i j) (a2 i k))
  refine le_trans (le_of_eq ?_) (this.trans (by linarith))
  simp only[Par.DD,Av,e,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]; congr 1; ring
lemma QQ_BG (hS:∀i,BG (S i) X 2) (hH:∀i,BG (H i) X 2) (hh:∀i,|θ*H i X|≤P.L/2) :
  BG (fun Y=>QQ c4 (P.L-P.L/4) θ (fun i=>S i Y) (fun i=>H i Y)) X (10^7*QQ c4 (P.L-P.L/4) θ (fun i=>S i X) (fun i=>H i X)):=by
 obtain⟨-,-,b⟩:=Pen_BG θ0 θ1 (P:=P) hc hc1 le_rfl zero_le_one hS hH hh
 have g:=Gm_pos fun i=>EE c4 (P.L-P.L/4) θ (H i X)
 have y3:=YY_pos (1/1000) fun i=>S i X; have y4:=YY_pos (1/1000) fun i=>H i X
 refine(((BG.const 1).add b).mul (((BG.const 1).add (YY_BG hS)).add (YY_BG hH)) le_rfl le_rfl).mono ?_
 rw[abs_of_pos (by positivity),abs_of_pos (by positivity)]; unfold QQ
 have:0<(Gm fun i=>EE c4 (P.L-P.L/4) θ (H i X))*(YY (1/1000) (fun i=>S i X)):=by positivity
 have:0<(Gm fun i=>EE c4 (P.L-P.L/4) θ (H i X))*(YY (1/1000) (fun i=>H i X)):=by positivity
 linarith
end
end FV
end
section
namespace FV
lemma glue {f f':ℝ→ℝ} (h:∀u,0<u→ HasDerivAt f (f' u) u) (h0:f 1=0) (h1:f' 1=0) {u:ℝ} (hu:0<u) :
  HasDerivAt (fun u=>if u<1 then f u else 0) (if u<1 then f' u else 0) u:=by
 rcases lt_trichotomy u 1 with h' | rfl | h'
 ·rw[if_pos h']
  refine(h u hu).congr_of_eventuallyEq ?_
  filter_upwards[eventually_lt_nhds h'] with t ht; rw[if_pos ht]
 ·rw[if_neg (lt_irrefl _)]
  have a:=h 1 one_pos; rw[h1] at a
  rw[hasDerivAt_iff_isLittleO] at a ⊢
  simp only[h0,lt_irrefl,if_false,sub_zero,smul_zero] at a ⊢
  refine(Asymptotics.isBigO_of_le _ fun x=>?_).trans_isLittleO a
  split_ifs
  ·exact le_rfl
  ·rw[norm_zero]; exact norm_nonneg _
 ·rw[if_neg (not_lt.2 h'.le)]
  refine(hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq ?_
  filter_upwards[eventually_gt_nhds h'] with t ht; rw[if_neg (not_lt.2 (le_of_lt ht))]
lemma glue_cont {f:ℝ→ℝ} (h:∀u,0<u→ ContinuousAt f u) (h0:f 1=0) {u:ℝ} (hu:0<u):ContinuousAt (fun u=>if u<1 then f u else 0) u:=by
 rcases lt_trichotomy u 1 with h' | rfl | h'
 ·exact(h u hu).congr (by filter_upwards[eventually_lt_nhds h'] with t ht; rw[if_pos ht])
 ·have a:=h 1 one_pos
  rw[Metric.continuousAt_iff] at a ⊢
  intro ε hε; obtain⟨δ,d0,hd⟩:=a ε hε
  refine⟨δ,d0,fun{x} hx=>?_⟩
  have:=hd hx; rw[h0] at this
  simp only[lt_irrefl,if_false]
  split_ifs
  ·exact this
  ·rwa [dist_self]
 ·exact continuousAt_const.congr (by filter_upwards[eventually_gt_nhds h'] with t ht; rw[if_neg (not_lt.2 (le_of_lt ht))])
structure Rf (φ φ1 φ2:ℝ→ℝ):Prop where
 d1:∀u,0<u→ HasDerivAt φ (φ1 u) u
 d2:∀u,0<u→ HasDerivAt φ1 (φ2 u) u
 ct:∀u,0<u→ ContinuousAt φ2 u
lemma Rf.cda {φ φ1 φ2} (h:Rf φ φ1 φ2) {u:ℝ} (hu:0<u):ContDiffAt ℝ 2 φ u:=by
 have key:ContDiffOn ℝ 2 φ (Set.Ioi 0):=by
  have e1:Set.EqOn (deriv φ) φ1 (Set.Ioi 0):=fun x hx=>(h.d1 x hx).deriv
  have e2:Set.EqOn (deriv φ1) φ2 (Set.Ioi 0):=fun x hx=>(h.d2 x hx).deriv
  rw[show(2:WithTop ℕ∞)=1+1 from rfl,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine⟨fun x hx=>(h.d1 x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
  refine ContDiffOn.congr (f:=φ1) ?_ fun x hx=>e1 hx
  rw[show(1:WithTop ℕ∞)=0+1 from rfl,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine⟨fun x hx=>(h.d2 x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
  rw[contDiffOn_zero]
  exact ContinuousOn.congr (fun x hx=>(h.ct x hx).continuousWithinAt) fun x hx=>e2 hx
 exact key.contDiffAt (Ioi_mem_nhds hu)
lemma HasGL.rf {f:Cf→ℝ} {X g l} (h:HasGL f X g l) {φ φ1 φ2:ℝ→ℝ} (hφ:Rf φ φ1 φ2) (h0:0<f X) :
  HasGL (fun Y=>φ (f Y)) X (φ1 (f X)•g) (φ1 (f X)*l+1/2*φ2 (f X)*ip g g):=
 h.un (hφ.cda h0) ((eventually_gt_nhds h0).mono fun t ht=>hφ.d1 t ht) (hφ.d2 _ h0)
noncomputable def La (u:ℝ):ℝ:=if u<1 then -(1/2)*Real.log u+1/2*(u-1)-1/4*(u-1)^2 else 0
noncomputable def La1 (u:ℝ):ℝ:=if u<1 then -((1-u)^2/(2*u)) else 0
noncomputable def La2 (u:ℝ):ℝ:=if u<1 then(1-u^2)/(2*u^2) else 0
lemma La_Rf:Rf La La1 La2:=by
 refine⟨fun u hu=>?_,fun u hu=>?_,fun u hu=>?_⟩
 ·refine glue (f:=fun u=>-(1/2)*Real.log u+1/2*(u-1)-1/4*(u-1)^2) (f':=fun u=>-((1-u)^2/(2*u))) (fun v hv=>?_) (by simp) (by simp) hu
  refine((((Real.hasDerivAt_log hv.ne').const_mul (-(1/2))).add (((hasDerivAt_id' v).sub_const 1).const_mul (1/2))).sub ((((hasDerivAt_id' v).sub_const 1).fun_pow 2).const_mul (1/4))).congr_deriv ?_
  field_simp; ring
 ·refine glue (f:=fun u=>-((1-u)^2/(2*u))) (f':=fun u=>(1-u^2)/(2*u^2)) (fun v hv=>?_) (by simp) (by simp) hu
  refine((((hasDerivAt_id' v).const_sub 1).fun_pow 2).div ((hasDerivAt_id' v).const_mul 2) (by positivity)).fun_neg.congr_deriv ?_
  field_simp; ring
 ·refine glue_cont (f:=fun u=>(1-u^2)/(2*u^2)) (fun v hv=>?_) (by simp) hu
  exact ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
lemma La_nonneg {u:ℝ} (hu:0<u):0≤La u:=by
 unfold La; split_ifs with h
 ·have:=Real.log_le_sub_one_of_pos hu
  have key:∀v∈Set.Ioc (0:ℝ) 1,0≤-(1/2)*Real.log v+1/2*(v-1)-1/4*(v-1)^2:=by
   have an:AntitoneOn (fun v=>-(1/2)*Real.log v+1/2*(v-1)-1/4*(v-1)^2) (Set.Ioc (0:ℝ) 1):=by
    have hd:∀v,0<v→ HasDerivAt (fun v=>-(1/2)*Real.log v+1/2*(v-1)-1/4*(v-1)^2) (-((1-v)^2/(2*v))) v:=fun v hv=>by
     refine((((Real.hasDerivAt_log hv.ne').const_mul (-(1/2))).add (((hasDerivAt_id' v).sub_const 1).const_mul (1/2))).sub ((((hasDerivAt_id' v).sub_const 1).fun_pow 2).const_mul (1/4))).congr_deriv ?_
     field_simp; ring
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) (fun v hv=>(hd v hv.1).continuousAt.continuousWithinAt) (fun v hv=>?_) (fun v hv=>?_)
    ·rw[interior_Ioc] at hv; exact(hd v hv.1).differentiableAt.differentiableWithinAt
    ·rw[interior_Ioc] at hv; rw[(hd v hv.1).deriv]; have:=hv.1; have:0≤(1-v)^2/(2*v):=by positivity
     linarith
   intro v hv
   have:=an hv (Set.right_mem_Ioc.2 one_pos) hv.2
   simpa using this
  exact key u ⟨hu,h.le⟩
 ·exact le_rfl
lemma La_near {u:ℝ} (hu:0<u) (h:u<1):|La u-(-(1/2)*Real.log u)|≤1:=by unfold La; rw[if_pos h,abs_le]; constructor<;>nlinarith
lemma La_le_inv {r:ℝ} (hr:0<r) (h:r^2<1):La (r^2)≤1/r:=by
 unfold La; rw[if_pos h,Real.log_pow]
 have a:=Real.log_le_sub_one_of_pos (show 0<1/r by positivity)
 rw[one_div r,Real.log_inv] at a; push_cast
 have:0≤1/4*(r^2-1)^2:=by positivity
 rw[one_div r]; nlinarith
noncomputable def Bb (u:ℝ):ℝ:=if u<1 then Real.sqrt u*(1-u)^3 else 0
noncomputable def Bb1 (u:ℝ):ℝ:=if u<1 then(1-u)^3/(2*Real.sqrt u)-3*Real.sqrt u*(1-u)^2 else 0
noncomputable def Bb2 (u:ℝ):ℝ:=if u<1 then -((1-u)^3/(4*(u*Real.sqrt u)))-3*(1-u)^2/Real.sqrt u+6*Real.sqrt u*(1-u) else 0
lemma Bb_Rf:Rf Bb Bb1 Bb2:=by
 have sq:∀v:ℝ,0<v→ HasDerivAt Real.sqrt (1/(2*Real.sqrt v)) v:=fun v hv=>Real.hasDerivAt_sqrt hv.ne'
 have pw:∀(n:ℕ) (v:ℝ),HasDerivAt (fun v:ℝ=>(1-v)^n) (n*(1-v)^(n-1) * -1) v:=fun n v=>((hasDerivAt_id' v).const_sub 1).fun_pow n
 refine⟨fun u hu=>?_,fun u hu=>?_,fun u hu=>?_⟩
 ·refine glue (f:=fun u=>Real.sqrt u*(1-u)^3) (f':=fun u=>(1-u)^3/(2*Real.sqrt u)-3*Real.sqrt u*(1-u)^2) (fun v hv=>?_) (by simp) (by simp) hu
  refine((sq v hv).mul (pw 3 v)).congr_deriv ?_
  have:=Real.sqrt_pos.2 hv; field_simp; norm_num; ring
 ·refine glue (f:=fun u=>(1-u)^3/(2*Real.sqrt u)-3*Real.sqrt u*(1-u)^2) (f':=fun u=>-((1-u)^3/(4*(u*Real.sqrt u)))-3*(1-u)^2/Real.sqrt u+6*Real.sqrt u*(1-u)) (fun v hv=>?_) (by simp) (by simp) hu
  have s0:=Real.sqrt_pos.2 hv
  refine(((pw 3 v).div ((sq v hv).const_mul 2) (by positivity)).sub (((sq v hv).const_mul 3).mul (pw 2 v))).congr_deriv ?_
  have e:v=Real.sqrt v^2:=(Real.sq_sqrt hv.le).symm
  generalize Real.sqrt v=w at *
  subst e; field_simp; norm_num; ring
 ·refine glue_cont (f:=fun u=>-((1-u)^3/(4*(u*Real.sqrt u)))-3*(1-u)^2/Real.sqrt u+6*Real.sqrt u*(1-u)) (fun v hv=>?_) (by simp) hu
  have s0:=Real.sqrt_pos.2 hv
  have c:ContinuousAt Real.sqrt v:=Real.continuous_sqrt.continuousAt
  refine((((by fun_prop:ContinuousAt (fun u:ℝ=>(1-u)^3) v).div ((continuousAt_id.mul c).const_mul 4 |>.congr (.of_forall fun _=>rfl)) (by show 4*(v*Real.sqrt v)≠0; positivity)).neg).sub (ContinuousAt.div (by fun_prop) c s0.ne')).add ((c.const_mul 6).mul (by fun_prop))
end FV
end
section
namespace FV
lemma ip_sum_le {ι:Type*} (s:Finset ι) {g:ι→ Cf} {A:ι→ℝ} (h0:∀i∈s,0≤A i) (h:∀i∈s,ip (g i) (g i)≤(A i)^2) :
  ip (∑i∈s,g i) (∑i∈s,g i)≤(∑i∈s,A i)^2:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp[ip_zero_left]
 | insert a s ha ih=>
  rw[Finset.sum_insert ha,Finset.sum_insert ha]
  exact ip_tri (h0 a (Finset.mem_insert_self _ _)) (Finset.sum_nonneg fun i hi=>h0 i (Finset.mem_insert_of_mem hi)) (h a (Finset.mem_insert_self _ _))
   (ih (fun i hi=>h0 i (Finset.mem_insert_of_mem hi)) fun i hi=>h i (Finset.mem_insert_of_mem hi))
lemma LB.sum {ι:Type*} (s:Finset ι) {f:ι→ Cf→ℝ} {X:Cf} {A l:ι→ℝ} (h:∀i∈s,LB (f i) X (A i) (l i)) :
  LB (fun Y=>∑i∈s,f i Y) X (∑i∈s,A i) (∑i∈s,l i):=by
 classical
 have h0:∀i∈s,0≤A i:=fun i hi=>(h i hi).1
 have h1:∀i,∃g,i∈s→ HasGL (f i) X g (l i)∧ip g g≤(A i)^2:=fun i=>by
  by_cases hi:i∈s
  ·obtain⟨-,g,a,b⟩:=h i hi; exact⟨g,fun _=>⟨a,b⟩⟩
  ·exact⟨0,fun h=>absurd h hi⟩
 choose g hg using h1
 exact⟨Finset.sum_nonneg h0,_,HasGL.sum s fun i hi=>(hg i hi).1,ip_sum_le s h0 fun i hi=>(hg i hi).2⟩
noncomputable def iv (R v:ℝ):ℝ:=if v/R^2<1 then 1/Real.sqrt v else 0
lemma iv_nonneg (R v):0≤ iv R v:=by unfold iv; split_ifs<;>positivity
lemma HasGL.el {f:Cf→ℝ} {X g:Cf} {l l':ℝ} (h:HasGL f X g l) (e:l=l'):HasGL f X g l':=e ▸ h
section
variable{f:Cf→ℝ} {X g:Cf} {μ R:ℝ} (hf:HasGL f X g (2*μ)) (hg:ip g g=4*μ*f X) (h0:0<f X) (hμ:1/2≤μ) (hμ2:μ≤2) (hR:0<R) (hR1:R≤1)
include hf hg h0 hμ hμ2 hR hR1
lemma La_LB:LB (fun Y=>La (1/R^2*f Y)) X (2*iv R (f X)) (2*μ/R^2*(if f X/R^2<1 then 1-f X/R^2 else 0))∧0≤La (1/R^2*f X)∧La (1/R^2*f X)≤ iv R (f X):=by
 have u0:0<1/R^2*f X:=by positivity
 have e:1/R^2*f X=f X/R^2:=by ring
 have h:=(hf.cmul (1/R^2)).rf La_Rf u0
 set w:=Real.sqrt (f X) with hw
 have w0:0<w:=Real.sqrt_pos.2 h0
 have w2:f X=w^2:=(Real.sq_sqrt h0.le).symm
 refine⟨⟨by have:=iv_nonneg R (f X); positivity,_,h.el ?_,?_⟩,La_nonneg u0,?_⟩
 ·unfold La1 La2; rw[e]
  split_ifs with hu
  ·rw[ip_smul_left,ip_smul_right,hg]; field_simp; ring
  ·simp
 ·rw[e]; unfold La1 iv
  split_ifs with hu
  ·rw[←hw]
   have x:|-((1-f X/R^2)^2/(2*(f X/R^2)))|≤1/(2*(f X/R^2)):=by
    have a:0<f X/R^2:=by positivity
    rw[abs_neg,abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
   have y:ip g g≤(3*w)^2:=by rw[hg,w2]; nlinarith[sq_nonneg w]
   have y':ip g g≤8*w^2:=by rw[hg,w2]; nlinarith[sq_nonneg w]
   rw[ip_smul_left,ip_smul_right,ip_smul_left,ip_smul_right]
   have z:(-((1-f X/R^2)^2/(2*(f X/R^2))))^2≤(1/(2*(f X/R^2)))^2:=by rw[←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) x 2
   have n:=ip_self_nonneg g
   calc
    _=(-((1-f X/R^2)^2/(2*(f X/R^2))))^2*((1/R^2)^2*ip g g):=by ring
    _≤(1/(2*(f X/R^2)))^2*((1/R^2)^2*(8*w^2)):=mul_le_mul z (mul_le_mul_of_nonneg_left y' (by positivity)) (by positivity) (by positivity)
    _≤(2*(1/w))^2:=by rw[w2]; field_simp; norm_num
  ·simp[ip_zero_left]
 ·unfold iv; split_ifs with hu
  ·have er:1/R^2*f X=(w/R)^2:=by rw[w2]; field_simp
   rw[er]
   refine(La_le_inv (by positivity) (by rw[←er,e]; exact hu)).trans ?_
   rw[one_div_div]; exact div_le_div_of_nonneg_right hR1 w0.le
  ·rw[e]; unfold La; rw[if_neg hu]
lemma Bb_LB:∃l,LB (fun Y=>R*Bb (1/R^2*f Y)) X (if f X/R^2<1 then 10 else 0) l∧1/4*iv R (f X)-(if f X/R^2<1 then 28/R else 0)≤ l ∧
  0≤R*Bb (1/R^2*f X)∧R*Bb (1/R^2*f X)≤(if f X/R^2<1 then 1 else 0):=by
 have u0:0<1/R^2*f X:=by positivity
 have e:1/R^2*f X=f X/R^2:=by ring
 have h:=((hf.cmul (1/R^2)).rf Bb_Rf u0).cmul R
 set w:=Real.sqrt (f X) with hw
 have w0:0<w:=Real.sqrt_pos.2 h0
 have w2:f X=w^2:=(Real.sq_sqrt h0.le).symm
 set v:=w/R with hv
 have v0:0<v:=by positivity
 have er:f X/R^2=v^2:=by rw[w2,hv]; field_simp
 have sv:Real.sqrt (v^2)=v:=Real.sqrt_sq v0.le
 have wv:w=v*R:=by rw[hv]; field_simp
 rw[e] at h
 by_cases hu:f X/R^2<1
 ·have hv1:v<1:=by rw[er] at hu; nlinarith
  have v21:v^2<1:=by rwa [er] at hu
  refine⟨_,⟨?_,_,h,?_⟩,?_,?_,?_⟩
  ·rw[if_pos hu]; norm_num
  ·rw[if_pos hu,er]; unfold Bb1; rw[if_pos v21,sv]
   have n:=ip_self_nonneg g
   have x:|(1-v^2)^3/(2*v)-3*v*(1-v^2)^2|≤7/(2*v):=by
    have a1:(1-v^2)^3≤1:=pow_le_one₀ (by linarith) (by nlinarith)
    have a2:(1-v^2)^2≤1:=pow_le_one₀ (by linarith) (by nlinarith)
    have a3:0≤(1-v^2)^3:=pow_nonneg (by linarith) 3
    have:(1-v^2)^3/(2*v)-3*v*(1-v^2)^2=((1-v^2)^3-6*(v^2*(1-v^2)^2))/(2*v):=by field_simp; ring
    rw[this,abs_div,abs_of_pos (show 0<2*v by positivity)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have a4:v^2*(1-v^2)^2≤1*1:=mul_le_mul v21.le a2 (by positivity) (by norm_num)
    have a5:0≤ v^2*(1-v^2)^2:=by positivity
    rw[abs_le]; constructor<;>linarith
   have z:((1-v^2)^3/(2*v)-3*v*(1-v^2)^2)^2≤(7/(2*v))^2:=by rw[←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) x 2
   have y':ip g g≤8*(v*R)^2:=by rw[hg,w2,wv]; nlinarith[sq_nonneg (v*R)]
   simp only[ip_smul_left,ip_smul_right]
   calc
    _=((1-v^2)^3/(2*v)-3*v*(1-v^2)^2)^2*((1/R)^2*ip g g):=by field_simp
    _≤(7/(2*v))^2*((1/R)^2*(8*(v*R)^2)):=mul_le_mul z (mul_le_mul_of_nonneg_left y' (by positivity)) (by positivity) (by positivity)
    _≤10^2:=by field_simp; norm_num
  ·rw[if_pos hu]; unfold iv; rw[if_pos hu,er,ip_smul_left,ip_smul_right,hg,w2,Real.sqrt_sq w0.le,wv]; unfold Bb1 Bb2; rw[if_pos v21,if_pos v21,sv]
   have L:R*(((1-v^2)^3/(2*v)-3*v*(1-v^2)^2)*(1/R^2*(2*μ))+1/2*(-((1-v^2)^3/(4*(v^2*v)))-3*(1-v^2)^2/v+6*v*(1-v^2))*(1/R^2*(1/R^2*(4*μ*(v*R)^2))))
    = 2*μ/R*((1-v^2)^3/(4*v)-6*v*(1-v^2)^2+6*v*v^2*(1-v^2)):=by field_simp; ring
   rw[L]
   have b1:1/(4*v)-7≤(1-v^2)^3/(4*v)-6*v*(1-v^2)^2+6*v*v^2*(1-v^2):=by
    have a2:(1-v^2)^2≤1:=pow_le_one₀ (by linarith) (by nlinarith)
    have a3:v*(1-v^2)^2≤1*1:=mul_le_mul hv1.le a2 (by positivity) (by norm_num)
    have a4:0≤ v*v^2*(1-v^2):=mul_nonneg (by positivity) (by linarith)
    have a5:1/(4*v)-3/4*v≤(1-v^2)^3/(4*v):=by
     rw[show 1/(4*v)-3/4*v=(1-3*v^2)/(4*v) by field_simp]
     exact div_le_div_of_nonneg_right (by nlinarith[sq_nonneg v,mul_nonneg (sq_nonneg (v^2)) (show 0≤3-v^2 by linarith)]) (by positivity)
    linarith
   have b2:=mul_le_mul_of_nonneg_left b1 (show 0≤2*μ/R by positivity)
   refine le_trans ?_ b2
   have b3:1/4*(1/(v*R))≤2*μ/R*(1/(4*v)):=by
    rw[show 2*μ/R*(1/(4*v))=(2*μ)*(1/4*(1/(v*R))) by field_simp]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
   have b4:2*μ/R*7≤28/R:=by rw[div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) hR.le
   linarith
  ·rw[e,er]; unfold Bb; rw[if_pos v21,sv]; have:0≤(1-v^2)^3:=pow_nonneg (by linarith) 3
   positivity
  ·rw[if_pos hu,e,er]; unfold Bb; rw[if_pos v21,sv]
   have a1:(1-v^2)^3≤1:=pow_le_one₀ (by linarith) (by nlinarith)
   have a3:0≤(1-v^2)^3:=pow_nonneg (by linarith) 3
   have:v*(1-v^2)^3≤1*1:=mul_le_mul hv1.le a1 a3 (by norm_num)
   calc
    R*(v*(1-v^2)^3)≤1*(1*1):=mul_le_mul hR1 this (by positivity) (by norm_num)
    _=1:=by norm_num
 ·refine⟨_,⟨?_,_,h,?_⟩,?_,?_,?_⟩
  ·rw[if_neg hu]
  ·rw[if_neg hu]; unfold Bb1; rw[if_neg hu]; simp[ip_zero_left,ip_smul_left]
  ·unfold iv Bb1 Bb2; simp only[if_neg hu]; simp
  ·rw[e]; unfold Bb; rw[if_neg hu]; simp
  ·rw[if_neg hu,e]; unfold Bb; rw[if_neg hu]; simp
end
end FV
end
section
namespace FV
open scoped RealInnerProductSpace
lemma HasGL.slot {F:EuclideanSpace ℝ (Fin 3)→ℝ} {i:Fin 3} {X g l} (h:HasGL (fun Y=>F (Y i)) X g l) {k:Fin 3} (hk:k≠i):g k=0:=by
 have a:=h.gr (Pi.single k (g k))
 obtain⟨w,hw⟩:∃w:Cf,w=Pi.single k (g k):=⟨_,rfl⟩
 rw[←hw] at a
 have b:fderiv ℝ (fun Y:Cf=>F (Y i)) X w=0:=by
  have d:DifferentiableAt ℝ (fun Y:Cf=>F (Y i)) X:=h.cd.differentiableAt (by norm_num)
  have c:HasDerivAt (fun t:ℝ=>(fun Y:Cf=>F (Y i)) (X+t•w)) (fderiv ℝ (fun Y:Cf=>F (Y i)) X w) 0:=by
   have e:HasDerivAt (fun t:ℝ=>X+t•w) w 0:=by simpa using((hasDerivAt_id (0:ℝ)).smul_const w).const_add X
   have d':HasFDerivAt (fun Y:Cf=>F (Y i)) (fderiv ℝ (fun Y:Cf=>F (Y i)) X) (X+(0:ℝ)•w):=by simpa using d.hasFDerivAt
   exact d'.comp_hasDerivAt (0:ℝ) e
  have e:(fun t:ℝ=>(fun Y:Cf=>F (Y i)) (X+t•w))=fun _=>F (X i):=by funext t; simp[hw,Pi.single_eq_of_ne hk.symm]
  rw[e] at c; exact(c.unique (hasDerivAt_const _ _))
 rw[b,hw] at a
 have:ip g (Pi.single k (g k)) = ⟪g k,g k⟫:=by
  unfold ip; rw[Finset.sum_eq_single k]
  ·simp
  ·intro j _ hj; simp[Pi.single_eq_of_ne hj]
  ·simp
 rw[this] at a; exact inner_self_eq_zero.1 a.symm
lemma slot_orth {g g':Cf} {i j:Fin 3} (hij:i≠j) (h:∀k,k≠i→ g k=0) (h':∀k,k≠j→ g' k=0):ip g g'=0:=by
 unfold ip; refine Finset.sum_eq_zero fun k _=>?_
 by_cases hk:k=i
 ·rw[h' k (by rw[hk]; exact hij),inner_zero_right]
 ·rw[h k hk,inner_zero_left]
structure Fam {ι:Type*} (s:Finset ι) (V:ι→ Cf→ℝ) (X:Cf) (gv:ι→ Cf) (μ:ι→ℝ):Prop where
 h:∀p∈s,HasGL (V p) X (gv p) (2*μ p)
 g:∀p∈s,ip (gv p) (gv p)=4*μ p*V p X
 v0:∀p∈s,0<V p X
 m1:∀p∈s,1/2≤μ p
 m2:∀p∈s,μ p≤2
section
variable{ι:Type*} {s:Finset ι} {V:ι→ Cf→ℝ} {X:Cf} {gv:ι→ Cf} {μ:ι→ℝ} (F:Fam s V X gv μ)
include F
theorem zeta_pack {R a2 c:ℝ} {α:ι→ℝ} (hR:0<R) (hR1:R≤1) (ha:0<a2) (hc:0<c) (hc1:c≤1) (hα:∀p,0≤α p∧α p≤2)
  {H:Cf→ℝ} {lH:ℝ} (hH:LB H X 2 lH) (hlH:|lH|≤1) {r r1 r2:ℝ→ℝ} (d1:∀t,HasDerivAt r (r1 t) t) (d2:∀t,HasDerivAt r1 (r2 t) t) (ct:Continuous r2)
  (b0:0≤ r (H X)∧r (H X)≤3) (b1:|r1 (H X)|≤1) (b2:|r2 (H X)|≤1) :
  ∃g l,HasGL (fun Y=>r (H Y)*(a2 *∑p∈s,α p*(c*La (1/R^2*V p Y)))) X g l∧ip g g≤(16*(a2 *∑p∈s,iv R (V p X)))^2 ∧
   |l-r (H X)*(a2 *∑p∈s,α p*(c*(2*μ p/R^2*(if V p X/R^2<1 then 1-V p X/R^2 else 0))))|≤16*(a2 *∑p∈s,iv R (V p X)) ∧
   0≤ r (H X)*(a2 *∑p∈s,α p*(c*La (1/R^2*V p X)))∧r (H X)*(a2 *∑p∈s,α p*(c*La (1/R^2*V p X)))≤16*(a2 *∑p∈s,iv R (V p X)):=by
 have L:=fun p hp=>La_LB (F.h p hp) (F.g p hp) (F.v0 p hp) (F.m1 p hp) (F.m2 p hp) hR hR1
 set I:=a2 *∑p∈s,iv R (V p X) with hI
 have I0:0≤I:=mul_nonneg ha.le (Finset.sum_nonneg fun p _=>iv_nonneg _ _)
 have cf:∀p,|α p| * (|c| * (2*iv R (V p X)))≤4*iv R (V p X):=fun p=>by
  rw[abs_of_nonneg (hα p).1,abs_of_pos hc]
  have:0≤2*iv R (V p X):=by have:=iv_nonneg R (V p X); positivity
  calc
   α p*(c*(2*iv R (V p X)))≤2*(1*(2*iv R (V p X))):=mul_le_mul (hα p).2 (mul_le_mul_of_nonneg_right hc1 this) (by positivity) (by norm_num)
   _=_:=by ring
 have Z:=(LB.sum s fun p hp=>(((L p hp).1.cmul c).cmul (α p)).mono (cf p)).cmul a2
 rw[abs_of_pos ha,←Finset.mul_sum,show a2*(4 *∑p∈s,iv R (V p X))=4*I by rw[hI]; ring] at Z
 have Z0:0≤ a2 *∑p∈s,α p*(c*La (1/R^2*V p X)):=mul_nonneg ha.le (Finset.sum_nonneg fun p hp=>mul_nonneg (hα p).1 (mul_nonneg hc.le (L p hp).2.1))
 have Z1:a2 *∑p∈s,α p*(c*La (1/R^2*V p X))≤2*I:=by
  rw[hI,←mul_assoc,mul_comm 2 a2,mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ ha.le
  rw[Finset.mul_sum]; refine Finset.sum_le_sum fun p hp=>?_
  have:=(L p hp).2
  exact mul_le_mul (hα p).2 ((mul_le_mul hc1 this.2 this.1 zero_le_one).trans (by rw[one_mul])) (mul_nonneg hc.le this.1) (by norm_num)
 have rB:∃l,LB (fun Y=>r (H Y)) X 2 l∧|l|≤4:=by
  obtain⟨-,g,k1,k2⟩:=hH
  refine⟨_,⟨by norm_num,_,k1.un' d1 d2 ct,(ip_sc k2 b1).trans (by norm_num)⟩,?_⟩
  have:=badd (bmul b1 hlH) (bmul (bmul (show |(1/2:ℝ)|≤1/2 by norm_num) b2) (show |ip g g|≤2^2 by rwa [abs_of_nonneg (ip_self_nonneg _)]))
  linarith
 obtain⟨lr,rL,rl⟩:=rB
 obtain⟨e,e1,-,g,k1,k2⟩:=rL.mul Z (show |r (H X)|≤3 by rw[abs_of_nonneg b0.1]; exact b0.2) (show |a2 *∑p∈s,α p*(c*La (1/R^2*V p X))|≤2*I by rwa [abs_of_nonneg Z0])
 refine⟨g,_,k1,k2.trans (le_of_eq (by ring)),?_,mul_nonneg b0.1 Z0,?_⟩
 ·have:=badd (bmul (show |a2 *∑p∈s,α p*(c*La (1/R^2*V p X))|≤2*I by rwa [abs_of_nonneg Z0]) rl) e1
  refine le_trans (le_of_eq ?_) (this.trans (by linarith)); congr 1; ring
 ·exact(mul_le_mul b0.2 Z1 Z0 (by norm_num)).trans (by linarith)
theorem corr_pack {R a2:ℝ} (hR:0<R) (hR1:R≤1) (ha:0<a2) :
  ∃l,LB (fun Y=>(-64*a2) *∑p∈s,R*Bb (1/R^2*V p Y)) X (640*(a2 *∑p∈s,if V p X/R^2<1 then(1:ℝ) else 0)) l ∧
   l≤-(16*(a2 *∑p∈s,iv R (V p X)))+1792*(a2 *∑p∈s,if V p X/R^2<1 then(1:ℝ) else 0)/R ∧
   (-64*a2) *∑p∈s,R*Bb (1/R^2*V p X)≤0∧-(64*(a2 *∑p∈s,if V p X/R^2<1 then(1:ℝ) else 0))≤(-64*a2) *∑p∈s,R*Bb (1/R^2*V p X):=by
 have L:=fun p=>fun hp:p∈s=>Bb_LB (F.h p hp) (F.g p hp) (F.v0 p hp) (F.m1 p hp) (F.m2 p hp) hR hR1
 have L':∀p,∃l,p∈s→ LB (fun Y=>R*Bb (1/R^2*V p Y)) X (if V p X/R^2<1 then 10 else 0) l∧1/4*iv R (V p X)-(if V p X/R^2<1 then 28/R else 0)≤ l ∧
  0≤R*Bb (1/R^2*V p X)∧R*Bb (1/R^2*V p X)≤(if V p X/R^2<1 then 1 else 0):=fun p=>by
  by_cases hp:p∈s
  ·obtain⟨l,h⟩:=L p hp; exact⟨l,fun _=>h⟩
  ·exact⟨0,fun h=>absurd h hp⟩
 choose l hl using L'
 have Z:=(LB.sum s fun p hp=>(hl p hp).1).cmul (-64*a2)
 set n:=∑p∈s,if V p X/R^2<1 then(1:ℝ) else 0 with hn
 have e10:∑p∈s,(if V p X/R^2<1 then(10:ℝ) else 0)=10*n:=by rw[hn,Finset.mul_sum]; exact Finset.sum_congr rfl fun p _=>by split_ifs<;>ring
 have e28:∑p∈s,(if V p X/R^2<1 then 28/R else 0)=28/R*n:=by rw[hn,Finset.mul_sum]; exact Finset.sum_congr rfl fun p _=>by split_ifs<;>ring
 refine⟨_,Z.mono (by rw[e10,abs_mul,abs_of_pos ha]; norm_num; linarith),?_,?_,?_⟩
 ·have:=Finset.sum_le_sum fun p hp=>(hl p hp).2.1
  rw[Finset.sum_sub_distrib,e28,←Finset.mul_sum] at this
  have:=mul_le_mul_of_nonneg_left this (show 0≤64*a2 by positivity)
  have e:1792*(a2*n)/R=64*a2*(28/R*n):=by ring
  rw[e]; linarith
 ·have:=Finset.sum_nonneg fun p hp=>(hl p hp).2.2.1
  have:=mul_nonneg (show 0≤64*a2 by positivity) this; linarith
 ·have:=mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp=>(hl p hp).2.2.2) (show 0≤64*a2 by positivity)
  linarith
end
lemma pos3 (x:ℝ):HasDerivAt (fun x=>(max x 0)^3) (3*(max x 0)^2) x∧HasDerivAt (fun x=>3*(max x 0)^2) (6*max x 0) x:=by
 rcases lt_trichotomy x 0 with h | rfl | h
 ·have e:∀ᶠ t in nhds x,max t 0=0:=(eventually_lt_nhds h).mono fun t ht=>max_eq_right ht.le
  rw[max_eq_right h.le]
  exact⟨((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq (e.mono fun t ht=>by simp[ht])).congr_deriv (by norm_num),((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq (e.mono fun t ht=>by simp[ht])).congr_deriv (by norm_num)⟩
 ·have key:∀(C:ℝ) (n:ℕ),2≤ n→ HasDerivAt (fun x=>C*(max x 0)^n) 0 0:=fun C n hn=>by
   have a:HasDerivAt (fun x:ℝ=>C*x^n) 0 0:=by have:=(hasDerivAt_pow n (0:ℝ)).const_mul C; simpa[zero_pow (show n-1≠0 by omega)] using this
   rw[hasDerivAt_iff_isLittleO] at a ⊢
   have z:n≠0:=by omega
   simp only[max_self,zero_pow z,mul_zero,sub_zero,smul_zero] at a ⊢
   refine(Asymptotics.isBigO_of_le _ fun x=>?_).trans_isLittleO a
   rw[norm_mul,norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
   rw[norm_pow,norm_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ n
   rw[Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
   exact max_le (le_abs_self _) (abs_nonneg _)
  have a:=key 1 3 (by norm_num); have b:=key 3 2 le_rfl
  simp only[one_mul] at a
  exact⟨a.congr_deriv (by simp),b.congr_deriv (by simp)⟩
 ·have e:∀ᶠ t in nhds x,max t 0=t:=(eventually_gt_nhds h).mono fun t ht=>max_eq_left (le_of_lt ht)
  rw[max_eq_left h.le]
  exact⟨(hasDerivAt_pow 3 x).congr_of_eventuallyEq (e.mono fun t ht=>by simp only[ht]) |>.congr_deriv (by norm_num),
   (((hasDerivAt_pow 2 x).const_mul 3).congr_of_eventuallyEq (e.mono fun t ht=>by simp only[ht])).congr_deriv (by norm_num; ring)⟩
end FV
end
section
namespace FV
lemma sqrt_Rf:Rf Real.sqrt (fun v=>1/(2*Real.sqrt v)) (fun v=>-(1/(4*(v*Real.sqrt v)))):=by
 refine⟨fun v hv=>Real.hasDerivAt_sqrt hv.ne',fun v hv=>?_,fun v hv=>?_⟩
 ·have s0:=Real.sqrt_pos.2 hv
  refine((hasDerivAt_const v (1:ℝ)).div ((Real.hasDerivAt_sqrt hv.ne').const_mul 2) (by positivity)).congr_deriv ?_
  have e:v=Real.sqrt v^2:=(Real.sq_sqrt hv.le).symm
  generalize Real.sqrt v=w at *
  subst e; field_simp; ring
 ·have s0:=Real.sqrt_pos.2 hv
  have c:ContinuousAt Real.sqrt v:=Real.continuous_sqrt.continuousAt
  exact(continuousAt_const.div ((continuousAt_id.mul c).const_mul 4) (by show 4*(v*Real.sqrt v)≠0; positivity)).neg
lemma wq1 {W:ℝ} (W0:0≤W) (W1:W≤1):1-W^3≤3*(1-W):=by nlinarith[mul_nonneg W0 (sub_nonneg.2 W1),mul_nonneg (mul_nonneg W0 W0) (sub_nonneg.2 W1),mul_nonneg (sub_nonneg.2 W1) (sub_nonneg.2 W1)]
lemma wq2 {W:ℝ} (W0:0≤W) (W1:W≤1):3*W^4≤1+W+W^2:=by
 have a:W^2≤W:=by nlinarith
 have b:W^4≤W^2:=by nlinarith[sq_nonneg W]
 linarith
noncomputable def ka (a t:ℝ):ℝ:=(max (1-16/a^2*t^2) 0)^3
noncomputable def ka1 (a t:ℝ):ℝ:=3*(max (1-16/a^2*t^2) 0)^2*(-(32/a^2*t))
noncomputable def ka2 (a t:ℝ):ℝ:=6*max (1-16/a^2*t^2) 0*(-(32/a^2*t))^2+3*(max (1-16/a^2*t^2) 0)^2*(-(32/a^2))
lemma ka_d1 (a t):HasDerivAt (ka a) (ka1 a t) t:=by
 have h:HasDerivAt (fun t=>1-16/a^2*t^2) (-(32/a^2*t)) t:=(((hasDerivAt_pow 2 t).const_mul (16/a^2)).const_sub 1).congr_deriv (by push_cast; ring)
 exact(pos3 _).1.comp t h
lemma ka_d2 (a t):HasDerivAt (ka1 a) (ka2 a t) t:=by
 have h:HasDerivAt (fun t=>1-16/a^2*t^2) (-(32/a^2*t)) t:=(((hasDerivAt_pow 2 t).const_mul (16/a^2)).const_sub 1).congr_deriv (by push_cast; ring)
 have h':HasDerivAt (fun t=>-(32/a^2*t)) (-(32/a^2)) t:=(((hasDerivAt_id' t).const_mul (32/a^2)).fun_neg).congr_deriv (by ring)
 exact(((pos3 _).2.comp t h).mul h').congr_deriv (by simp only[ka2,Function.comp]; ring)
lemma ka_ct (a):Continuous (ka2 a):=by unfold ka2; fun_prop
set_option maxHeartbeats 1000000 in
lemma dist_num {a τ ρ W m l0 q η:ℝ} (ha:0<a) (ha1:a≤1) (hη1:η≤1/10000) (ρ0:0<ρ) (τ0:0≤τ) (τρ:τ≤ρ) (hm:999/1000≤ m∧m≤1001/1000) (q2:-(1/500)≤ q-m∧q-m≤1/500)
  (lϱ:|l0|≤3*η) (W0:0≤W) (W1:W≤1) (hW:1-16/a^2*τ^2≤W) (rel:W=0∨16/a^2*τ^2=1-W) :
  0≤ a^2/48*(1-W^3)∧a^2/48*(1-W^3)≤ a^2/48∧a^2/48*(1-W^3)≤τ^2∧(2*τ*W^2)^2*q≤41/10*(a^2/48*(1-W^3)) ∧
   |2*τ*W^2*(m/(2*ρ)-l0)+(W^2-64/a^2*τ^2*W)*q|≤20 ∧
   (23/25≤2*τ*W^2*(m/(2*ρ)-l0)+(W^2-64/a^2*τ^2*W)*q∨a^2/2000≤ a^2/48*(1-W^3)):=by
 have a48:0<a^2/48:=by positivity
 have W3:W^3≤1:=pow_le_one₀ W0 W1
 have G0:0≤ a^2/48*(1-W^3):=mul_nonneg a48.le (by linarith)
 refine⟨G0,by nlinarith[pow_nonneg W0 3],?_,?_,?_⟩
 ·rcases rel with e | e
  ·have:1≤16/a^2*τ^2:=by rw[e] at hW; linarith only[hW]
   have:=mul_le_mul_of_nonneg_left this a48.le
   have e2:a^2/48*(16/a^2*τ^2)=τ^2/3:=by field_simp; ring
   rw[e]; nlinarith[sq_nonneg τ]
  ·have e2:τ^2=a^2/48*(3*(1-W)):=by rw[←e]; field_simp; ring
   rw[e2]; refine mul_le_mul_of_nonneg_left ?_ a48.le
   exact wq1 W0 W1
 ·rcases rel with e | e
  ·rw[e]; norm_num; positivity
  ·have e2:(2*τ*W^2)^2=a^2/48*(12*(1-W)*W^4):=by
    rw[show(2*τ*W^2)^2=4*τ^2*W^4 by ring,show τ^2=a^2/48*(3*(1-W)) by rw[←e]; field_simp; ring]; ring
   rw[e2,mul_assoc,mul_left_comm (41/10:ℝ)]; refine mul_le_mul_of_nonneg_left ?_ a48.le
   have w4:3*W^4≤1+W+W^2:=wq2 W0 W1
   have w5:0≤12*(1-W)*W^4:=by have:=sub_nonneg.2 W1; positivity
   calc
    12*(1-W)*W^4*q≤12*(1-W)*W^4*(1003/1000):=mul_le_mul_of_nonneg_left (by linarith) w5
    _=1003/1000*4*(1-W)*(3*W^4):=by ring
    _≤1003/1000*4*(1-W)*(1+W+W^2):=mul_le_mul_of_nonneg_left w4 (mul_nonneg (by norm_num) (sub_nonneg.2 W1))
    _=1003/1000*4*(1-W^3):=by ring
    _≤_:=by linarith
 ·have w2:0≤W^2∧W^2≤1:=⟨by positivity,pow_le_one₀ W0 W1⟩
  have m1:0≤2*τ*W^2*(m/(2*ρ))∧2*τ*W^2*(m/(2*ρ))≤2:=by
   have e:2*τ*W^2*(m/(2*ρ))=(τ/ρ)*(W^2*m):=by field_simp
   have t1:τ/ρ≤1:=(div_le_one ρ0).2 τρ
   have t0:0≤τ/ρ:=by positivity
   have u1:W^2*m≤1*2:=mul_le_mul w2.2 (by linarith) (by linarith) (by norm_num)
   have u0:0≤W^2*m:=mul_nonneg w2.1 (by linarith)
   rw[e]; exact⟨by positivity,(mul_le_mul t1 u1 u0 zero_le_one).trans (by norm_num)⟩
  have τW:τ*W≤1:=by
   rcases rel with e | e
   ·rw[e]; norm_num
   ·have:τ^2=a^2/48*(3*(1-W)):=by rw[←e]; field_simp; ring
    have:τ^2≤1:=by rw[this]; nlinarith[sq_nonneg a]
    nlinarith
  have m2:|2*τ*W^2*l0|≤6*η:=by
   have x:|2*τ*W^2|≤2:=by rw[abs_of_nonneg (by positivity)]; nlinarith[mul_nonneg τ0 W0]
   have:=bmul x lϱ; linarith
  have m2':=abs_le.1 m2
  have ex:64/a^2*τ^2*W=4*((1-W)*W):=by
   rcases rel with e | e
   ·rw[e]; ring
   ·rw[show 64/a^2*τ^2*W=4*(16/a^2*τ^2)*W by ring,e]; ring
  rw[ex,mul_sub]
  have ww:0≤(1-W)*W:=mul_nonneg (by linarith) W0
  have ww1:(1-W)*W≤1/4:=by nlinarith[sq_nonneg (W-1/2)]
  constructor
  ·have:|(W^2-4*((1-W)*W))*q|≤1*2:=bmul (by rw[abs_le]; constructor<;>linarith) (by rw[abs_le]; constructor<;>linarith)
   have:=abs_le.1 this
   rw[abs_le]; constructor<;>linarith
  ·by_cases hc:99/100≤W
   ·left
    have y:94/100≤W^2-4*((1-W)*W):=by nlinarith
    have:94/100*(99/100)≤(W^2-4*((1-W)*W))*q:=mul_le_mul y (by linarith) (by norm_num) (by linarith)
    linarith
   ·right
    have:W^3≤(99/100)^3:=pow_le_pow_left₀ W0 (by linarith) 3
    rw[show a^2/2000=a^2/48*(48/2000) by ring]
    exact mul_le_mul_of_nonneg_left (by norm_num at this ⊢; linarith) a48.le
section
variable{ι:Type*} {s:Finset ι} {V:ι→ Cf→ℝ} {X:Cf} {gv:ι→ Cf} {μ:ι→ℝ} (F:Fam s V X gv μ)
include F
set_option maxHeartbeats 1600000 in
theorem dist_pack {a η:ℝ} (ha:0<a) (ha1:a≤1) (hη:0≤η) (hη1:η≤1/10000) (hμ:∀p∈s,|μ p-1|≤1/1000) {p0:ι} (hp0:p0∈s)
  {H:Cf→ℝ} {lH:ℝ} (hH:LB H X 2 lH) (hlH:|lH|≤1) {ϱ ϱ1 ϱ2:ι→ℝ→ℝ} (d1:∀p t,HasDerivAt (ϱ p) (ϱ1 p t) t) (d2:∀p t,HasDerivAt (ϱ1 p) (ϱ2 p t) t) (ct:∀p,Continuous (ϱ2 p))
  (b0:∀p,0≤ϱ p (H X)) (b1:∀p,|ϱ1 p (H X)|≤η) (b2:∀p,|ϱ2 p (H X)|≤η) (hτ:ϱ p0 (H X)≤Real.sqrt (V p0 X))
  (far:∀p∈s,p≠p0→ a^2/16≤(Real.sqrt (V p X)-ϱ p (H X))^2) :
  ∃g l,HasGL (fun Y=>a^2/48*(1 -∑p∈s,ka a (Real.sqrt (V p Y)-ϱ p (H Y)))) X g l ∧
   0≤ a^2/48*(1 -∑p∈s,ka a (Real.sqrt (V p X)-ϱ p (H X)))∧a^2/48*(1 -∑p∈s,ka a (Real.sqrt (V p X)-ϱ p (H X)))≤ a^2/48 ∧
   a^2/48*(1 -∑p∈s,ka a (Real.sqrt (V p X)-ϱ p (H X)))≤(Real.sqrt (V p0 X)-ϱ p0 (H X))^2 ∧
   ip g g≤41/10*(a^2/48*(1 -∑p∈s,ka a (Real.sqrt (V p X)-ϱ p (H X))))∧|l|≤20 ∧
   (23/25≤ l∨a^2/2000≤ a^2/48*(1 -∑p∈s,ka a (Real.sqrt (V p X)-ϱ p (H X)))):=by
 obtain⟨-,gH,h1,h2⟩:=hH
 have T:∀p∈s,HasGL (fun Y=>Real.sqrt (V p Y)-ϱ p (H Y)) X ((1/(2*Real.sqrt (V p X)))•gv p-ϱ1 p (H X)•gH)
   ((1/(2*Real.sqrt (V p X))*(2*μ p)+1/2*(-(1/(4*(V p X*Real.sqrt (V p X)))))*ip (gv p) (gv p))-(ϱ1 p (H X)*lH+1/2*ϱ2 p (H X)*ip gH gH)):=fun p hp=>
  ((F.h p hp).rf sqrt_Rf (F.v0 p hp)).sub (h1.un' (d1 p) (d2 p) (ct p))
 have K:=fun p (hp:p∈s)=>(T p hp).un' (ka_d1 a) (ka_d2 a) (ka_ct a)
 have kz:∀p∈s,p≠p0→ max (1-16/a^2*(Real.sqrt (V p X)-ϱ p (H X))^2) 0=0:=fun p hp hn=>by
  refine max_eq_right ?_
  have:=mul_le_mul_of_nonneg_left (far p hp hn) (show 0≤16/a^2 by positivity)
  have e:16/a^2*(a^2/16)=1:=by field_simp
  linarith
 have sum1:∑p∈s,ka a (Real.sqrt (V p X)-ϱ p (H X))=ka a (Real.sqrt (V p0 X)-ϱ p0 (H X)):=
  Finset.sum_eq_single_of_mem p0 hp0 fun p hp hn=>by unfold ka; rw[kz p hp hn]; norm_num
 have h:=((HasGL.const 1 X).sub (HasGL.sum s K)).cmul (a^2/48)
 rw[Finset.sum_eq_single_of_mem p0 hp0 fun p hp hn=>by unfold ka1; rw[kz p hp hn]; simp,Finset.sum_eq_single_of_mem p0 hp0 fun p hp hn=>by unfold ka1 ka2; rw[kz p hp hn]; simp] at h
 rw[sum1]
 have hV:=F.v0 p0 hp0
 set ρ:=Real.sqrt (V p0 X) with hρ
 have ρ0:0<ρ:=Real.sqrt_pos.2 hV
 have ρ2:V p0 X=ρ^2:=(Real.sq_sqrt hV.le).symm
 set τ:=ρ-ϱ p0 (H X) with hτd
 have τ0:0≤τ:=by linarith
 have τρ:τ≤ρ:=by linarith[b0 p0]
 set gτ:=(1/(2*ρ))•gv p0-ϱ1 p0 (H X)•gH with hgτ
 have hm:=abs_le.1 (hμ p0 hp0)
 have nH:=ip_self_nonneg gH
 have q1:|ip gτ gτ-μ p0|≤1/500:=by
  have e:ip gτ gτ=(1/(2*ρ))*(1/(2*ρ))*ip (gv p0) (gv p0)+(-(ϱ1 p0 (H X))*(2*ip ((1/(2*ρ))•gv p0) gH)+ϱ1 p0 (H X)*(ϱ1 p0 (H X)*ip gH gH)):=by
   rw[hgτ,sub_eq_add_neg,←neg_one_smul ℝ (ϱ1 p0 (H X)•gH)]
   simp only[ip_add_left,ip_add_right,ip_smul_left,ip_smul_right]; rw[ip_comm gH (gv p0)]; ring
  have e1:(1/(2*ρ))*(1/(2*ρ))*ip (gv p0) (gv p0)=μ p0:=by rw[F.g p0 hp0,ρ2]; field_simp; norm_num
  have c1:|ip ((1/(2*ρ))•gv p0) gH|≤2*2:=ip_abs_le (by norm_num) (by norm_num) (by rw[ip_smul_left,ip_smul_right,←mul_assoc,e1]; linarith) h2
  rw[e,e1,add_sub_cancel_left]
  have:=badd (bmul ((abs_neg _).le.trans (b1 p0)) (bmul (show |(2:ℝ)|≤2 by norm_num) c1)) (bmul (b1 p0) (bmul (b1 p0) (show |ip gH gH|≤4 by rw[abs_of_nonneg nH]; linarith)))
  have:η*(η*4)≤η*1:=mul_le_mul_of_nonneg_left (by linarith) hη
  linarith
 have q2:=abs_le.1 q1
 have lϱ:|ϱ1 p0 (H X)*lH+1/2*ϱ2 p0 (H X)*ip gH gH|≤3*η:=by have:=badd (bmul (b1 p0) hlH) (bmul (bmul (show |(1/2:ℝ)|≤1/2 by norm_num) (b2 p0)) (show |ip gH gH|≤4 by rw[abs_of_nonneg nH]; linarith)); linarith
 have lτ:(1/(2*ρ)*(2*μ p0)+1/2*(-(1/(4*(V p0 X*ρ))))*ip (gv p0) (gv p0))=μ p0/(2*ρ):=by rw[F.g p0 hp0,ρ2]; field_simp; norm_num
 rw[lτ] at h
 have eL:=(abs_le.1 lϱ)
 set l0:=ϱ1 p0 (H X)*lH+1/2*ϱ2 p0 (H X)*ip gH gH with hl0
 refine⟨_,_,h,?_⟩
 set W:=max (1-16/a^2*τ^2) 0 with hW
 have W0:0≤W:=le_max_right _ _
 have W1:W≤1:=max_le (by
  have:0≤16/a^2*τ^2:=by positivity
  linarith) zero_le_one
 have eka:ka a τ=W^3:=rfl
 have W3:W^3≤1:=pow_le_one₀ W0 W1
 have a48:0<a^2/48:=by positivity
 have ek1:a^2/48*ka1 a τ = -(2*τ*W^2):=by unfold ka1; rw[←hW]; field_simp; ring
 have ek2:a^2/48*ka2 a τ=128/a^2*τ^2*W-2*W^2:=by unfold ka2; rw[←hW]; field_simp; ring
 have rel:W=0∨16/a^2*τ^2=1-W:=by
  rcases max_choice (1-16/a^2*τ^2) 0 with e | e
  ·right; rw[hW,e]; ring
  ·left; rw[hW,e]
 have eg:ip ((a^2/48)•(0-ka1 a τ•gτ)) ((a^2/48)•(0-ka1 a τ•gτ))=(2*τ*W^2)^2*ip gτ gτ:=by
  have:(a^2/48)•((0:Cf)-ka1 a τ•gτ)=(2*τ*W^2)•gτ:=by rw[zero_sub,smul_neg,smul_smul,ek1,neg_smul,neg_neg]
  rw[this,ip_smul_left,ip_smul_right]; ring
 have el:a^2/48*(0-(ka1 a τ*(μ p0/(2*ρ)-l0)+1/2*ka2 a τ*ip gτ gτ))=2*τ*W^2*(μ p0/(2*ρ)-l0)+(W^2-64/a^2*τ^2*W)*ip gτ gτ:=by
  have:a^2/48*(0-(ka1 a τ*(μ p0/(2*ρ)-l0)+1/2*ka2 a τ*ip gτ gτ)) = -(a^2/48*ka1 a τ)*(μ p0/(2*ρ)-l0)-1/2*(a^2/48*ka2 a τ)*ip gτ gτ:=by ring
  rw[this,ek1,ek2]; ring
 rw[eg,el,eka]
 exact dist_num ha ha1 hη1 ρ0 τ0 τρ ⟨by linarith only[hm.1],by linarith only[hm.2]⟩ q2 lϱ W0 W1 (le_max_left _ _) rel
end
end FV
end
section
namespace FV
noncomputable def hq (b S:ℝ):ℝ:=b*S^(-(1/4):ℝ)
lemma hq_Rf (b:ℝ):Rf (hq b) (fun S=>b*(-(1/4)*S^(-(5/4):ℝ))) (fun S=>b*(5/16*S^(-(9/4):ℝ))):=by
 have key:∀(p:ℝ) (S:ℝ),0<S→ HasDerivAt (fun S:ℝ=>S^p) (p*S^(p-1)) S:=fun p S hS=>Real.hasDerivAt_rpow_const (.inl hS.ne')
 refine⟨fun S hS=>?_,fun S hS=>?_,fun S hS=>?_⟩
 ·refine((key (-(1/4)) S hS).const_mul b).congr_deriv ?_
  rw[show(-(1/4):ℝ)-1 = -(5/4) by norm_num]
 ·refine(((key (-(5/4)) S hS).const_mul (-(1/4))).const_mul b).congr_deriv ?_
  rw[show(-(5/4):ℝ)-1 = -(9/4) by norm_num]; ring
 ·exact continuousAt_const.mul (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (.inl hS.ne')))
theorem triple_pack {G:Fin 3→ Cf→ℝ} {X:Cf} {gg:Fin 3→ Cf} {l:Fin 3→ℝ} {a b C κ:ℝ} (ha:0<a) (hb:0<b) (hC:1≤C) (hCa:C*a≤1/100) (hκ:0≤κ)
  (h:∀i,HasGL (G i) X (gg i) (l i)) (ho:∀i j,i≠j→ ip (gg i) (gg j)=0) (g0:∀i,0≤G i X) (g1:∀i,G i X≤ a^2/48) (g2:∀i,ip (gg i) (gg i)≤41/10*G i X)
  (hl:∀i,|l i|≤20) (alt:∀i,23/25≤ l i∨a^2/2000≤G i X) (pos:0 <∑i,G i X) (small:20*b≤κ*(a^2/2000)^(5/4:ℝ)) :
  ∃AH lH,LB (fun Y=>hq b (∑i,G i Y)) X AH lH∧0≤ hq b (∑i,G i X)∧lH+C*(AH+hq b (∑i,G i X))≤κ:=by
 have hs:=HasGL.sum Finset.univ fun i _=>h i
 have hh:=hs.rf (hq_Rf b) pos
 set S:=∑i,G i X with hS
 have S1:S≤ a^2/16:=by rw[hS,Fin.sum_univ_three]; linarith[g1 0,g1 1,g1 2]
 have gS:ip (∑i,gg i) (∑i,gg i)=ip (gg 0) (gg 0)+ip (gg 1) (gg 1)+ip (gg 2) (gg 2):=by
  simp only[Fin.sum_univ_three,ip_add_left,ip_add_right]
  rw[ho 0 1 (by decide),ho 0 2 (by decide),ho 1 0 (by decide),ho 1 2 (by decide),ho 2 0 (by decide),ho 2 1 (by decide)]; ring
 have gS2:ip (∑i,gg i) (∑i,gg i)≤41/10*S:=by rw[gS,hS,Fin.sum_univ_three]; linarith[g2 0,g2 1,g2 2]
 have gS0:=ip_self_nonneg (∑i,gg i)
 set E:=S^(-(5/4):ℝ) with hE
 have E0:0<E:=Real.rpow_pos_of_pos pos _
 have e9:S^(-(9/4):ℝ)*S=E:=by rw[hE]; nth_rewrite 2 [←Real.rpow_one S]; rw[←Real.rpow_add pos]; norm_num
 have e1:hq b S=b*(E*S):=by unfold hq; rw[hE]; congr 1; nth_rewrite 3 [←Real.rpow_one S]; rw[←Real.rpow_add pos]; norm_num
 have E9:0<S^(-(9/4):ℝ):=Real.rpow_pos_of_pos pos _
 set w:=Real.sqrt S with hw
 have w0:0<w:=Real.sqrt_pos.2 pos
 have w2:w^2=S:=Real.sq_sqrt pos.le
 have wa:w≤ a/4:=by refine Real.sqrt_le_iff.2 ⟨by positivity,by linarith⟩
 have bE:0<b*E:=by positivity
 refine⟨b*E*w,_,⟨by positivity,_,hh,?_⟩,by rw[e1]; positivity,?_⟩
 ·rw[ip_smul_left,ip_smul_right]
  have:b*(-(1/4)*E)*(b*(-(1/4)*E)*ip (∑i,gg i) (∑i,gg i))=1/16*(b*E)^2*ip (∑i,gg i) (∑i,gg i):=by ring
  rw[this,show(b*E*w)^2=(b*E)^2*S by rw[mul_pow,w2]]
  have:=mul_le_mul_of_nonneg_left gS2 (show 0≤1/16*(b*E)^2 by positivity)
  have:0≤(b*E)^2*S:=by positivity
  linarith
 ·rw[e1]
  have u1:1/2*(b*(5/16*S^(-(9/4):ℝ)))*ip (∑i,gg i) (∑i,gg i)≤ b*E*(41/64):=by
   calc
    _≤1/2*(b*(5/16*S^(-(9/4):ℝ)))*(41/10*S):=mul_le_mul_of_nonneg_left gS2 (by positivity)
    _=41/64*b*(S^(-(9/4):ℝ)*S):=by ring
    _=_:=by rw[e9]; ring
  have u2:C*(b*E*w+b*(E*S))≤ b*E*(1/200):=by
   have:C*(w+S)≤1/200:=by
    have:a≤1/100:=by nlinarith
    have:C*w≤C*(a/4):=mul_le_mul_of_nonneg_left wa (by linarith)
    have:C*S≤C*(a*(1/16*(1/100))):=mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    linarith
   calc
    _=b*E*(C*(w+S)):=by ring
    _≤_:=mul_le_mul_of_nonneg_left this bE.le
  have lin:b*(-(1/4)*E) *∑i,l i+1/2*(b*(5/16*S^(-(9/4):ℝ)))*ip (∑i,gg i) (∑i,gg i)+C*(b*E*w+b*(E*S))≤ b*E*(-(1/4) *∑i,l i+41/64+1/200):=by linarith
  refine lin.trans ?_
  have hl':=fun i=>abs_le.1 (hl i)
  by_cases hc:∀i,23/25≤ l i
  ·have:-(1/4) *∑i,l i+41/64+1/200≤0:=by rw[Fin.sum_univ_three]; linarith[hc 0,hc 1,hc 2]
   exact(mul_nonpos_of_nonneg_of_nonpos bE.le this).trans hκ
  ·push Not at hc
   obtain⟨i,hi⟩:=hc
   have hi2:a^2/2000≤G i X:=(alt i).resolve_left (not_le.2 hi)
   have hS2:a^2/2000≤S:=hi2.trans (Finset.single_le_sum (f:=fun i=>G i X) (fun i _=>g0 i) (Finset.mem_univ i))
   have a0:0<a^2/2000:=by positivity
   have hE2:E≤((a^2/2000)^(5/4:ℝ))⁻¹:=by rw[hE,Real.rpow_neg pos.le]; exact inv_anti₀ (Real.rpow_pos_of_pos a0 _) (Real.rpow_le_rpow a0.le hS2 (by norm_num))
   have p0:=Real.rpow_pos_of_pos a0 (5/4)
   have x1:b*E*(-(1/4) *∑i,l i+41/64+1/200)≤ b*E*20:=mul_le_mul_of_nonneg_left (by rw[Fin.sum_univ_three]; linarith[(hl' 0).1,(hl' 1).1,(hl' 2).1]) bE.le
   have x2:b*E≤ b*((a^2/2000)^(5/4:ℝ))⁻¹:=mul_le_mul_of_nonneg_left hE2 hb.le
   have x3:20*b*((a^2/2000)^(5/4:ℝ))⁻¹≤κ:=by rw[←div_eq_mul_inv,div_le_iff₀ p0]; exact small
   linarith
lemma poly_quarter {t:ℝ} (h0:0≤ t) (h1:t≤1):1≤(1-79/500*t)^4*(1+t):=by
 have a:(1-79/500*t)^4*(1+t)-1=t*(1-4*(79/500)*(1+t)+6*(79/500)^2*t*(1+t)-4*(79/500)^3*t^2*(1+t)+(79/500)^4*t^3*(1+t)):=by ring
 have b:0≤1-4*(79/500)*(1+t)+6*(79/500)^2*t*(1+t)-4*(79/500)^3*t^2*(1+t)+(79/500)^4*t^3*(1+t):=by
  have x1:0≤ t*(1-t):=by nlinarith
  have x2:0≤ t^3*(1+t):=by positivity
  have x3:t^2*(1+t)≤2*t^2:=by nlinarith[sq_nonneg t]
  nlinarith[mul_nonneg h0 x1,sq_nonneg (1-t)]
 have:=mul_nonneg h0 b; linarith
lemma quarter {x:ℝ} (h0:1≤ x) (h1:x≤2):x^(-(1/4):ℝ)≤1-79/500*(x-1):=by
 have p:=poly_quarter (t:=x-1) (by linarith) (by linarith)
 have y0:0<1-79/500*(x-1):=by linarith
 have x0:0<x:=by linarith
 rw[Real.rpow_neg x0.le]
 rw[inv_le_comm₀ (Real.rpow_pos_of_pos x0 _) y0]
 have e:(1-79/500*(x-1))⁻¹=(((1-79/500*(x-1))⁻¹)^4)^(1/4:ℝ):=by rw[←Real.rpow_natCast,←Real.rpow_mul (by positivity)]; norm_num
 rw[e]; refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
 rw[inv_pow,inv_le_iff_one_le_mul₀ (by positivity)]
 have:(1+(x-1))=x:=by ring
 rw[this] at p; linarith
theorem triple_jump {b A B:ℝ} (hb:0<b) (hA:0≤A) (hB:0≤B) (hS:0<A+B) :
  0≤ hq b (2*A+B)∧0≤ hq b (A+2*B)∧101/100*(1/2*(hq b (2*A+B)+hq b (A+2*B)))≤ hq b (A+B) ∧
   (A+B≤2*b^4→ 101/100*(1/2*(hq b (2*A+B)+hq b (A+2*B)))+1/20≤ hq b (A+B)):=by
 set S:=A+B with hSd
 have f0:0<S^(-(1/4):ℝ):=Real.rpow_pos_of_pos hS _
 have key:∀x,0≤ x→ x≤S→ hq b (S+x)≤ hq b S*(1-79/500*(x/S)):=fun x hx hx1=>by
  have e:S+x=S*(1+x/S):=by field_simp
  have t1:x/S≤1:=(div_le_one hS).2 hx1
  have t0:0≤ x/S:=by positivity
  have q:=quarter (x:=1+x/S) (by linarith) (by linarith)
  rw[add_sub_cancel_left] at q
  unfold hq; rw[e,Real.mul_rpow hS.le (by linarith),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q f0.le) hb.le
 have k1:=key A hA (by linarith); have k2:=key B hB (by linarith)
 have eA:S+A=2*A+B:=by rw[hSd]; ring
 have eB:S+B=A+2*B:=by rw[hSd]; ring
 rw[eA] at k1; rw[eB] at k2
 have h0:0<hq b S:=mul_pos hb f0
 have sm:hq b (2*A+B)+hq b (A+2*B)≤ hq b S*(921/500):=by
  have:hq b S*(1-79/500*(A/S))+hq b S*(1-79/500*(B/S))=hq b S*(2-79/500*((A+B)/S)):=by ring
  rw[←hSd,div_self hS.ne'] at this; linarith
 refine⟨mul_nonneg hb.le (Real.rpow_nonneg (by linarith) _),mul_nonneg hb.le (Real.rpow_nonneg (by linarith) _),by linarith,fun h=>?_⟩
 have low:84/100≤ hq b S:=by
  have a1:(2*b^4)^(-(1/4):ℝ)≤S^(-(1/4):ℝ):=by
   rw[Real.rpow_neg (by positivity),Real.rpow_neg hS.le]
   exact inv_anti₀ (Real.rpow_pos_of_pos hS _) (Real.rpow_le_rpow hS.le h (by norm_num))
  have a2:(2*b^4)^(-(1/4):ℝ)=2^(-(1/4):ℝ)*b⁻¹:=by
   rw[Real.mul_rpow (by norm_num) (by positivity)]; congr 1
   rw[Real.rpow_neg (by positivity),←Real.rpow_natCast,←Real.rpow_mul hb.le]; norm_num
  have a3:(84/100:ℝ)≤2^(-(1/4):ℝ):=by
   rw[Real.rpow_neg (by norm_num),le_inv_comm₀ (by norm_num) (by positivity)]
   have e:((84/100:ℝ)⁻¹)=(((84/100:ℝ)⁻¹)^4)^(1/4:ℝ):=by rw[←Real.rpow_natCast,←Real.rpow_mul (by norm_num)]; norm_num
   rw[e]; exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have:=mul_le_mul_of_nonneg_left a1 hb.le
  rw[a2] at this
  have e:b*(2^(-(1/4):ℝ)*b⁻¹)=2^(-(1/4):ℝ):=by field_simp
  rw[e] at this; exact a3.trans this
 linarith
end FV
end
section
namespace FV
open Complex
noncomputable def ctr (θ a:ℝ) (m k:ℤ):ℂ:=exp (θ*(a*(m+k*I)))
noncomputable def d2 (θ a:ℝ) (m k:ℤ) (z:ℂ):ℝ:=‖z-ctr θ a m k‖^2/(θ*Real.exp (θ*(a*m)))^2
lemma ctr_norm (θ a m k):‖ctr θ a m k‖=Real.exp (θ*(a*m)):=by unfold ctr; rw[Complex.norm_exp]; congr 1; simp
lemma ctr_period {θ a:ℝ} {M:ℕ} (hM:θ*a*M=2*Real.pi) (m k n:ℤ):ctr θ a m (k+M*n)=ctr θ a m k:=by
 unfold ctr
 have:(θ:ℂ)*(a*(m+((k+M*n:ℤ):ℂ)*I))=θ*(a*(m+k*I))+n*(2*Real.pi*I):=by
  have h:(θ:ℂ)*a*M=2*Real.pi:=by exact_mod_cast hM
  push_cast; linear_combination (n*I:ℂ)*h
 rw[this,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
lemma d2_eq {θ a:ℝ} (hθ:0<θ) (m k:ℤ) {z w:ℂ} (hz:z=exp (θ*w)) :
  d2 θ a m k z=(‖exp (θ*(w-a*(m+k*I)))-1‖/θ)^2:=by
 have e:z-ctr θ a m k=ctr θ a m k*(exp (θ*(w-a*(m+k*I)))-1):=by unfold ctr; rw[hz,mul_sub,←Complex.exp_add,mul_one]; congr 2; ring
 unfold d2; rw[e,norm_mul,ctr_norm]
 have:=Real.exp_pos (θ*(a*m)); field_simp
lemma near_axis {θ a:ℝ} (hθ:0<θ) {M:ℕ} (hM:θ*a*M=2*Real.pi) (m k:ℤ) {z w:ℂ} (hz:z=exp (θ*w)) {r:ℝ} (hr:θ*r≤1/2) (hr0:0≤ r)
  (h:d2 θ a m k z≤ r^2):∃n:ℤ,‖w-a*(m+((k+M*n:ℤ):ℂ)*I)‖≤3/2*r:=by
 rw[d2_eq hθ m k hz] at h
 set q:=(θ:ℂ)*(w-a*(m+k*I)) with hq
 have h1:‖exp q-1‖≤θ*r:=by have:=abs_le_of_sq_le_sq h hr0; rw[abs_of_nonneg (by positivity),div_le_iff₀ hθ] at this; linarith
 have h2:‖exp q-1‖≤1/2:=h1.trans hr
 have h3:=Complex.norm_log_one_add_half_le_self h2
 rw[add_sub_cancel] at h3
 obtain⟨n,hn⟩:=Complex.log_exp_exists q
 refine⟨-n,?_⟩
 have hM':(θ:ℂ)*a*M=2*Real.pi:=by exact_mod_cast hM
 have e:(θ:ℂ)*(w-a*(m+((k+M*(-n):ℤ):ℂ)*I))=log (exp q):=by rw[hn,hq]; push_cast; linear_combination (n*I:ℂ)*hM'
 have:=congrArg norm e
 rw[norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hθ] at this
 have h4:θ*‖w-a*(m+((k+M*(-n):ℤ):ℂ)*I)‖≤θ*(3/2*r):=by rw[this]; linarith
 exact le_of_mul_le_mul_left h4 hθ
lemma d2_near {θ a:ℝ} (hθ:0<θ) (m k:ℤ) {z w:ℂ} (hz:z=exp (θ*w)) {r:ℝ} (hr:θ*r≤1) (h:‖w-a*(m+k*I)‖≤ r) :
  |Real.sqrt (d2 θ a m k z)-‖w-a*(m+k*I)‖|≤θ*r^2:=by
 rw[d2_eq hθ m k hz,Real.sqrt_sq (by positivity)]
 set v:=w-a*(m+k*I) with hv
 have r0:0≤ r:=(norm_nonneg _).trans h
 have nq:‖(θ:ℂ)*v‖=θ*‖v‖:=by rw[norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hθ]
 have q1:‖(θ:ℂ)*v‖≤1:=by rw[nq]; exact(mul_le_mul_of_nonneg_left h hθ.le).trans hr
 have h1:=Complex.norm_exp_sub_one_sub_id_le q1
 have h2:=(abs_norm_sub_norm_le (exp (θ*v)-1) (θ*v)).trans h1
 rw[nq] at h2
 have e:‖exp (θ*v)-1‖/θ-‖v‖=(‖exp (θ*v)-1‖-θ*‖v‖)/θ:=by field_simp
 rw[e,abs_div,abs_of_pos hθ,div_le_iff₀ hθ]
 refine h2.trans ?_
 have:‖v‖^2≤ r^2:=pow_le_pow_left₀ (norm_nonneg _) h 2
 have:=mul_le_mul_of_nonneg_left this (show 0≤θ^2 by positivity)
 rw[mul_pow]; linarith
noncomputable def Bx (K:ℕ):Finset (ℤ×ℤ):=Finset.Icc (-(3*K:ℤ)) (3*K) ×ˢ Finset.Icc (-(3*K:ℤ)) (3*K)
lemma Bx_card {K:ℕ} (hK:1≤K):((Bx K).card:ℝ)≤49*K^2:=by
 have:(Bx K).card=(6*K+1)*(6*K+1):=by
  unfold Bx; rw[Finset.card_product,Int.card_Icc]
  have:(3*(K:ℤ)+1 - -(3*K)).toNat=6*K+1:=by omega
  rw[this]
 rw[this]; have:(1:ℝ)≤K:=by exact_mod_cast hK
 push_cast; nlinarith
noncomputable def gK (K:ℕ) (p:ℤ×ℤ):ℝ:=max (1-((p.1:ℝ)^2+(p.2:ℝ)^2)/K^2) 0
noncomputable def TK (K:ℕ):ℝ:=∑p∈Bx K,gK K p
lemma pp_lip (x y:ℝ):|max (1-x) 0-max (1-y) 0|≤|x-y|:=by
 refine(abs_max_sub_max_le_max _ _ _ _).trans ?_
 rw[sub_self,abs_zero,max_eq_left (abs_nonneg _),show 1-x-(1-y) = -(x-y) by ring,abs_neg]
noncomputable def b1 (a:ℝ) (w:ℂ):ℤ:=⌊w.re/a⌋
noncomputable def b2 (a:ℝ) (w:ℂ):ℤ:=⌊w.im/a⌋
lemma floor_bd {a x:ℝ} (ha:0<a):0≤ x-a * ⌊x/a⌋∧x-a * ⌊x/a⌋≤ a:=by
 have h1:=Int.floor_le (x/a); have h2:=Int.lt_floor_add_one (x/a)
 rw[le_div_iff₀ ha] at h1; rw[div_lt_iff₀ ha] at h2
 constructor<;>linarith
lemma cell {a:ℝ} (ha:0<a) (w:ℂ) (p:ℤ×ℤ):|‖w-a*(((b1 a w+p.1:ℤ):ℂ)+((b2 a w+p.2:ℤ):ℂ)*I)‖-a*Real.sqrt ((p.1:ℝ)^2+(p.2:ℝ)^2)|≤2*a:=by
 have e1:a*Real.sqrt ((p.1:ℝ)^2+(p.2:ℝ)^2)=‖-((a:ℂ)*((p.1:ℂ)+(p.2:ℂ)*I))‖:=by
  rw[norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  congr 1
  have:=Complex.norm_add_mul_I (p.1:ℝ) (p.2:ℝ); push_cast at this; exact this.symm
 rw[e1]
 refine(abs_norm_sub_norm_le _ _).trans ?_
 have e2:w-a*(((b1 a w+p.1:ℤ):ℂ)+((b2 a w+p.2:ℤ):ℂ)*I) - -((a:ℂ)*((p.1:ℂ)+(p.2:ℂ)*I))=((w.re-a*b1 a w:ℝ):ℂ)+((w.im-a*b2 a w:ℝ):ℂ)*I:=by
  have hw:=Complex.re_add_im w
  push_cast; linear_combination -hw
 rw[e2]
 refine(norm_add_le _ _).trans ?_
 have h1:=floor_bd (x:=w.re) ha; have h2:=floor_bd (x:=w.im) ha
 rw[norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
 unfold b1 b2; rw[abs_of_nonneg h1.1,abs_of_nonneg h2.1]; linarith
lemma Bx_dist {K:ℕ} {p:ℤ×ℤ} (hp:p∈Bx K):Real.sqrt ((p.1:ℝ)^2+(p.2:ℝ)^2)≤6*K:=by
 unfold Bx at hp; rw[Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc] at hp
 have a:∀x:ℤ,-(3*K:ℤ)≤ x→ x≤3*K→|(x:ℝ)|≤3*K:=fun x h0 h1=>abs_le.2 ⟨by exact_mod_cast h0,by exact_mod_cast h1⟩
 have h1:=a p.1 hp.1.1 hp.1.2; have h2:=a p.2 hp.2.1 hp.2.2
 refine Real.sqrt_le_iff.2 ⟨by positivity,?_⟩
 rw[←sq_abs (p.1:ℝ),←sq_abs (p.2:ℝ)]; nlinarith[abs_nonneg (p.1:ℝ),abs_nonneg (p.2:ℝ)]
lemma in_box {θ a:ℝ} (hθ:0<θ) (ha:0<a) {M K:ℕ} (hK:4≤K) (hM:θ*a*M=2*Real.pi) (m k:ℤ) {z w:ℂ} (hz:z=exp (θ*w)) (hr:θ*(6/5*(K*a))≤1/2)
  (h:d2 θ a m k z≤(6/5*(K*a))^2):∃p∈Bx K,∃n:ℤ,m=b1 a w+p.1∧k+M*n=b2 a w+p.2:=by
 have k1:(4:ℝ)≤K:=by exact_mod_cast hK
 obtain⟨n,hn⟩:=near_axis hθ hM m k hz hr (by positivity) h
 set v:=w-a*(m+((k+M*n:ℤ):ℂ)*I) with hv
 have r1:v.re=w.re-a*m:=by rw[hv]; simp
 have r2:v.im=w.im-a*((k+M*n:ℤ):ℝ):=by rw[hv]; simp
 have h1:=(Complex.abs_re_le_norm v).trans hn; have h2:=(Complex.abs_im_le_norm v).trans hn
 rw[r1] at h1; rw[r2] at h2
 have g:∀(x:ℝ) (j:ℤ),|x-a*j|≤3/2*(6/5*(K*a))→-(3*K:ℤ)≤ j - ⌊x/a⌋∧j - ⌊x/a⌋≤3*K:=fun x j hj=>by
  have f:=floor_bd (x:=x) ha
  have hj':=abs_le.1 hj
  constructor
  ·have:a*(-(3*K))≤ a*((j:ℝ) - ⌊x/a⌋):=by nlinarith
   have:=le_of_mul_le_mul_left this ha; exact_mod_cast this
  ·have:a*((j:ℝ) - ⌊x/a⌋)≤ a*(3*K):=by nlinarith
   have:=le_of_mul_le_mul_left this ha; exact_mod_cast this
 refine⟨(m-b1 a w,k+M*n-b2 a w),?_,n,by ring,by ring⟩
 unfold Bx; rw[Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
 exact⟨g _ _ h1,g _ _ h2⟩
lemma box_weight {θ a:ℝ} (hθ:0<θ) (ha:0<a) {K:ℕ} (hK:4≤K) (hr:θ*(8*(K*a))≤1) {z w:ℂ} (hz:z=exp (θ*w)) {p:ℤ×ℤ} (hp:p∈Bx K) :
  |max (1-d2 θ a (b1 a w+p.1) (b2 a w+p.2) z/(K*a)^2) 0-gK K p|≤1500*(θ*(K*a))+50/K:=by
 have k1:(4:ℝ)≤K:=by exact_mod_cast hK
 have R0:0<K*a:=by positivity
 have c:=cell ha w p
 have b:=Bx_dist hp
 set S:=Real.sqrt ((p.1:ℝ)^2+(p.2:ℝ)^2) with hS
 have S2:S^2=(p.1:ℝ)^2+(p.2:ℝ)^2:=Real.sq_sqrt (by positivity)
 have S0:0≤S:=Real.sqrt_nonneg _
 set E:=‖w-a*(((b1 a w+p.1:ℤ):ℂ)+((b2 a w+p.2:ℤ):ℂ)*I)‖ with hE
 have c':=abs_le.1 c
 have aS:a*S≤6*(K*a):=by nlinarith
 have a2:2*a≤1/2*(K*a):=by nlinarith
 have E8:E≤8*(K*a):=by linarith
 have E0:0≤E:=norm_nonneg _
 have d:=abs_le.1 (d2_near (a:=a) hθ (b1 a w+p.1) (b2 a w+p.2) hz hr E8)
 rw[←hE] at d
 have dn:0≤ d2 θ a (b1 a w+p.1) (b2 a w+p.2) z:=by unfold d2; positivity
 set D:=Real.sqrt (d2 θ a (b1 a w+p.1) (b2 a w+p.2) z) with hD
 have D2:D^2=d2 θ a (b1 a w+p.1) (b2 a w+p.2) z:=Real.sq_sqrt dn
 have D0:0≤D:=Real.sqrt_nonneg _
 rw[←D2]
 refine(pp_lip _ _).trans ?_
 set R:=K*a with hR
 have e1:θ*(8*R)^2=64*(θ*R)*R:=by ring
 have tR:θ*R*R≤1/8*R:=mul_le_mul_of_nonneg_right (by linarith) R0.le
 have x1:D≤16*R:=by linarith
 have aa:(a*S)^2/R^2=((p.1:ℝ)^2+(p.2:ℝ)^2)/K^2:=by rw[mul_pow,S2,hR]; field_simp
 rw[←aa,←sub_div,abs_div,abs_of_pos (show 0<R^2 by positivity),div_le_iff₀ (by positivity)]
 have y1:|D-a*S|≤64*(θ*R)*R+2*a:=by rw[abs_le]; constructor<;>linarith
 have y2:|D+a*S|≤22*R:=by rw[abs_of_nonneg (by positivity)]; linarith
 have y3:=bmul y1 y2
 rw[show D^2-(a*S)^2=(D-a*S)*(D+a*S) by ring]
 refine y3.trans ?_
 have e2:(50/K)*R^2=50*a*R:=by rw[hR]; field_simp
 have e3:(1500*(θ*R)+50/K)*R^2=1500*(θ*R)*R^2+50/K*R^2:=by ring
 rw[e3,e2]
 have:0≤θ*R*R^2:=by positivity
 have:0≤ a*R:=by positivity
 linarith
end FV
end
section
namespace FV
noncomputable def zc (x:Pt):ℂ:=(x 0:ℂ)+(x 1:ℂ)*Complex.I
noncomputable def nq (x:Pt):ℝ:=(x 0)^2+(x 1)^2
lemma zc_norm (x:Pt):‖zc x‖^2=nq x:=by unfold zc nq; rw[Complex.norm_add_mul_I,Real.sq_sqrt (by positivity)]
lemma nq_pos {x:Pt} (h:zc x≠0):0<nq x:=by rw[←zc_norm]; have:=norm_pos_iff.2 h; positivity
noncomputable def Sf (θ:ℝ) (x:Pt):ℝ:=1/(2*θ)*Real.log (nq x)
noncomputable def Hf (L θ:ℝ) (x:Pt):ℝ:=1/θ*(x 2*(1/Real.sqrt (nq x)))+L/θ
lemma HasGL.coord (i c:Fin 3) (X:Cf):HasGL (fun Y=>Y i c) X (eb (i,c)) 0:=by
 have h:∀X:Cf,HasFDerivAt (fun Y:Cf=>Y i c) ((EuclideanSpace.proj c:Pt →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i)) X:=fun X=>
  ((EuclideanSpace.proj c:Pt →L[ℝ] ℝ).comp (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>Pt) i)).hasFDerivAt
 refine⟨?_,fun v=>?_,?_⟩
 ·exact((EuclideanSpace.proj c:Pt →L[ℝ] ℝ).comp (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>Pt) i)).contDiff.contDiffAt
 ·rw[(h X).fderiv,ip_comm,ip_eb]; rfl
 ·have:∀p,(fun Y:Cf=>fderiv ℝ (fun Y:Cf=>Y i c) Y (eb p))=fun _=>((EuclideanSpace.proj c:Pt →L[ℝ] ℝ).comp (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>Pt) i)) (eb p):=fun p=>funext fun Y=>by rw[(h Y).fderiv]
  simp[this]
lemma ip_ebb (i c c':Fin 3):ip (eb (i,c)) (eb (i,c'))=if c=c' then 1 else 0:=by rw[ip_eb]; unfold eb; simp[EuclideanSpace.single_apply,eq_comm]
lemma HasGL.dil {f:Cf→ℝ} {X g:Cf} {l lam:ℝ} (h:HasGL f (lam•X) g l):HasGL (fun Y=>f (lam•Y)) X (lam•g) (lam^2*l):=by
 have cl:∀Y:Cf,HasFDerivAt (fun Y:Cf=>lam•Y) (lam•ContinuousLinearMap.id ℝ Cf) Y:=fun Y=>(hasFDerivAt_id Y).const_smul lam
 have cs:ContDiff ℝ 2 (fun Y:Cf=>lam•Y):=contDiff_const_smul lam
 have fd:∀ᶠ Y in nhds X,DifferentiableAt ℝ f (lam•Y):=(cs.continuous.tendsto X).eventually (cd_ev h.cd)
 have e:∀Y,DifferentiableAt ℝ f (lam•Y)→∀v,fderiv ℝ (fun Y=>f (lam•Y)) Y v=lam*fderiv ℝ f (lam•Y) v:=fun Y hY v=>by
  have q:fderiv ℝ (fun Y=>f (lam•Y)) Y=(fderiv ℝ f (lam•Y)).comp (lam•ContinuousLinearMap.id ℝ Cf):=(hY.hasFDerivAt.comp Y (cl Y)).fderiv
  rw[q]; simp
 refine⟨h.cd.comp X cs.contDiffAt,fun v=>?_,?_⟩
 ·rw[e X (h.cd.differentiableAt (by norm_num)),h.gr,ip_smul_left]
 ·rw[←h.lp]
  have:∀p,fderiv ℝ (fun Y=>fderiv ℝ (fun Y=>f (lam•Y)) Y (eb p)) X (eb p)=lam^2*fderiv ℝ (fun Y=>fderiv ℝ f Y (eb p)) (lam•X) (eb p):=fun p=>by
   have e2:(fun Y=>fderiv ℝ (fun Y=>f (lam•Y)) Y (eb p)) =ᶠ[nhds X] fun Y=>lam*(fun Z=>fderiv ℝ f Z (eb p)) (lam•Y):=fd.mono fun Y hY=>e Y hY _
   have q:fderiv ℝ (fun Y=>lam*(fun Z=>fderiv ℝ f Z (eb p)) (lam•Y)) X=lam•(fderiv ℝ (fun Z=>fderiv ℝ f Z (eb p)) (lam•X)).comp (lam•ContinuousLinearMap.id ℝ Cf):=(((cd1 h.cd (eb p)).hasFDerivAt.comp X (cl X)).const_mul lam).fderiv
   rw[e2.fderiv_eq,q]; simp; ring
  simp only[this,←Finset.mul_sum]; ring
section
variable{θ L:ℝ} (hθ:0<θ) {X:Cf} {i:Fin 3} (hz:zc (X i)≠0)
lemma nq_GL (i:Fin 3) (X:Cf):HasGL (fun Y=>nq (Y i)) X ((2*X i 0)•eb (i,0)+(2*X i 1)•eb (i,1)) 2:=by
 have sq:∀c:Fin 3,HasGL (fun Y=>(Y i c)^2) X ((2*X i c)•eb (i,c)) 1:=fun c=>by
  refine((HasGL.coord i c X).un' (φ:=fun t=>t^2) (φ1:=fun t=>2*t) (φ2:=fun _=>2) (fun t=>?_) (fun t=>?_) continuous_const).el ?_
  ·simpa using hasDerivAt_pow 2 t
  ·simpa using(hasDerivAt_id t).const_mul (2:ℝ)
  ·rw[ip_ebb,if_pos rfl]; norm_num
 exact((sq 0).add (sq 1)).el (by norm_num)
lemma nq_ip (i:Fin 3) (X:Cf):ip ((2*X i 0)•eb (i,0)+(2*X i 1)•eb (i,1)) ((2*X i 0)•eb (i,0)+(2*X i 1)•eb (i,1))=4*nq (X i):=by simp only[ip_add_left,ip_add_right,ip_smul_left,ip_smul_right,ip_ebb]; unfold nq; norm_num; ring
include hθ hz
lemma Sf_GL:∃g,HasGL (fun Y=>Sf θ (Y i)) X g 0∧ip g g=1/(θ^2*nq (X i))∧g=(1/(2*θ*nq (X i)))•((2*X i 0)•eb (i,0)+(2*X i 1)•eb (i,1)):=by
 have n0:=nq_pos hz
 have lR:Rf Real.log (fun x=>x⁻¹) (fun x=>-(x^2)⁻¹):=⟨fun u hu=>Real.hasDerivAt_log hu.ne',fun u hu=>hasDerivAt_inv hu.ne',fun u hu=>((continuousAt_id.pow 2).inv₀ (by show u^2≠0; positivity)).neg⟩
 have h:=((nq_GL i X).rf lR n0).cmul (1/(2*θ))
 rw[nq_ip] at h
 refine⟨_,h.el (by field_simp; ring),?_,?_⟩
 ·simp only[ip_smul_left,ip_smul_right (g:=(2*X i 0)•eb (i,0)+(2*X i 1)•eb (i,1)),ip_smul_right (g:=(nq (X i))⁻¹•((2*X i 0)•eb (i,0)+(2*X i 1)•eb (i,1))),nq_ip]; field_simp; norm_num
 ·rw[smul_smul]; congr 1; field_simp
lemma Hf_GL:∃g,HasGL (fun Y=>Hf L θ (Y i)) X g (-(1/(θ^2*nq (X i))*θ*(L-θ*Hf L θ (X i))/2))∧ip g g=1/(θ^2*nq (X i))*(1+(L-θ*Hf L θ (X i))^2) ∧
  ip ((1/(2*θ*nq (X i)))•((2*X i 0)•eb (i,0)+(2*X i 1)•eb (i,1))) g=1/(θ^2*nq (X i))*(L-θ*Hf L θ (X i)):=by
 have n0:=nq_pos hz
 set n:=nq (X i) with hn
 set w:=Real.sqrt n with hw
 have w0:0<w:=Real.sqrt_pos.2 n0
 have w2:n=w^2:=(Real.sq_sqrt n0.le).symm
 have iR:Rf (fun v=>1/Real.sqrt v) (fun v=>-(1/(2*(v*Real.sqrt v)))) (fun v=>3/(4*(v^2*Real.sqrt v))):=by
  refine⟨fun v hv=>?_,fun v hv=>?_,fun v hv=>?_⟩
  ·have s0:=Real.sqrt_pos.2 hv
   refine((hasDerivAt_const v (1:ℝ)).div (Real.hasDerivAt_sqrt hv.ne') (by positivity)).congr_deriv ?_
   have e:v=Real.sqrt v^2:=(Real.sq_sqrt hv.le).symm
   generalize Real.sqrt v=w at *
   subst e; field_simp; ring
  ·have s0:=Real.sqrt_pos.2 hv
   refine((hasDerivAt_const v (1:ℝ)).div (((hasDerivAt_id' v).fun_mul (Real.hasDerivAt_sqrt hv.ne')).const_mul 2) (by show 2*(v*Real.sqrt v)≠0; positivity)).neg.congr_deriv ?_
   have e:v=Real.sqrt v^2:=(Real.sq_sqrt hv.le).symm
   generalize Real.sqrt v=w at *
   subst e; field_simp; ring
  ·have s0:=Real.sqrt_pos.2 hv
   have c:ContinuousAt Real.sqrt v:=Real.continuous_sqrt.continuousAt
   exact continuousAt_const.div (((continuousAt_id.pow 2).mul c).const_mul 4) (by show 4*(v^2*Real.sqrt v)≠0; positivity)
 have h:=((((HasGL.coord i 2 X).mul ((nq_GL i X).rf iR n0)).cmul (1/θ)).add (HasGL.const (L/θ) X))
 rw[nq_ip,←hn,←hw] at h
 have e0:ip (eb (i,2)) (-(1/(2*(n*w)))•((2*X i 0)•eb (i,0)+(2*X i 1)•eb (i,1)))=0:=by simp only[ip_smul_right,ip_add_right,ip_ebb,show((2:Fin 3)=0)=False by decide,show((2:Fin 3)=1)=False by decide,if_false]; norm_num
 rw[e0] at h
 have eχ:L-θ*Hf L θ (X i) = -(X i 2/w):=by unfold Hf; rw[←hn,←hw]; field_simp; ring
 rw[eχ]
 set N:=(2*X i 0)•eb (i,0)+(2*X i 1)•eb (i,1) with hN
 have nn:ip N N=4*n:=nq_ip i X
 have n2:ip N (eb (i,2))=0:=by rw[hN]; simp only[ip_smul_left,ip_add_left,ip_ebb,show((0:Fin 3)=2)=False by decide,show((1:Fin 3)=2)=False by decide,if_false]; norm_num
 have n3:ip (eb (i,2)) N=0:=by rw[ip_comm,n2]
 have n4:ip (eb (i,2)) (eb (i,2))=1:=by rw[ip_ebb]; norm_num
 refine⟨_,h.el ?_,?_,?_⟩
 ·rw[w2]; field_simp; ring
 ·rw[add_zero]; simp only[ip_smul_left,ip_smul_right,ip_add_left,ip_add_right,nn,n2,n3,n4]; rw[w2]; field_simp; ring
 ·rw[add_zero]; simp only[ip_smul_left,ip_smul_right,ip_add_left,ip_add_right,nn,n2,n3,n4]; rw[w2]; field_simp; ring
omit hz in
lemma d2_GL (a:ℝ) (m k:ℤ) (X:Cf) (i:Fin 3):∃g,HasGL (fun Y=>d2 θ a m k (zc (Y i))) X g (2/(θ*Real.exp (θ*(a*m)))^2) ∧
  ip g g=4*(1/(θ*Real.exp (θ*(a*m)))^2)*d2 θ a m k (zc (X i)):=by
 set c:=ctr θ a m k with hc
 set D:=(θ*Real.exp (θ*(a*m)))^2 with hD
 have D0:0<D:=by have:=Real.exp_pos (θ*(a*m)); positivity
 have ev:∀x:Pt,‖zc x-c‖^2=nq x+(-2*c.re)*x 0+(-2*c.im)*x 1+‖c‖^2:=fun x=>by rw[←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.normSq_apply]; unfold zc nq; simp; ring
 have h:=(((((nq_GL i X).add ((HasGL.coord i 0 X).cmul (-2*c.re))).add ((HasGL.coord i 1 X).cmul (-2*c.im))).add (HasGL.const (‖c‖^2) X)).cmul (1/D))
 refine⟨_,(h.congr (.of_forall fun Y=>?_)).el (by field_simp; ring),?_⟩
 ·show _=‖zc (Y i)-c‖^2/D; rw[ev]; ring
 ·show _=4*(1/D)*(‖zc (X i)-c‖^2/D)
  rw[ev,add_zero,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]; simp only[ip_smul_left,ip_smul_right,ip_add_left,ip_add_right,ip_ebb]; unfold nq; norm_num; field_simp; ring
end
end FV
end
section
namespace FV
noncomputable def SP (M:ℕ) (F:ℤ→ℤ→ℝ):ℝ:=∑' m:ℤ,∑k∈Finset.range M,F m k
lemma SP_box {M K:ℕ} (hMK:6*K+1≤M) {F:ℤ→ℤ→ℝ} (hF:∀m k n,F m (k+M*n)=F m k) (u v:ℤ)
  (h0:∀m k,(¬∃p∈Bx K,∃n:ℤ,m=u+p.1∧k+M*n=v+p.2)→ F m k=0):SP M F =∑p∈Bx K,F (u+p.1) (v+p.2):=by
 classical
 have M0:0<M:=by omega
 set J:=Finset.Icc (-(3*K:ℤ)) (3*K) with hJ
 have inner:∀m,m-u∈J→∑k∈Finset.range M,F m k =∑j∈J,F m (v+j):=fun m hm=>by
  set φ:ℤ→ℕ:=fun j=>((v+j) % M).toNat with hφ
  have φv:∀j,((φ j:ℕ):ℤ)=(v+j) % M:=fun j=>Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have φF:∀j,F m (φ j)=F m (v+j):=fun j=>by
   rw[φv]; have:=Int.emod_add_mul_ediv (v+j) M; conv_rhs=>rw[←this]
   rw[hF]
  have inj:Set.InjOn φ J:=fun x hx y hy hxy=>by
   have e:(v+x) % M=(v+y) % M:=by rw[←φv,←φv,hxy]
   rw[hJ,Finset.coe_Icc,Set.mem_Icc] at hx hy
   have:(M:ℤ)∣(v+x)-(v+y):=Int.ModEq.dvd (show(v+y) ≡ (v+x) [ZMOD M] from e.symm)
   obtain⟨t,ht⟩:=this
   have:t=0:=by
    by_contra h
    rcases lt_or_gt_of_ne h with h' | h'
    ·have:(M:ℤ)*t≤M*(-1):=mul_le_mul_of_nonneg_left (by omega) (by omega); omega
    ·have:(M:ℤ)*1≤M*t:=mul_le_mul_of_nonneg_left (by omega) (by omega); omega
   rw[this] at ht; omega
  rw[←Finset.sum_congr rfl fun j _=>φF j,←Finset.sum_image (f:=fun k:ℕ=>F m k) inj]
  symm; refine Finset.sum_subset (fun k hk=>?_) fun k _ hk=>h0 m k ?_
  ·obtain⟨j,-,rfl⟩:=Finset.mem_image.1 hk
   have:=Int.emod_lt_of_pos (v+j) (show(0:ℤ)<M by omega); have:=φv j
   exact Finset.mem_range.2 (by omega)
  ·rintro⟨p,hp,n,e1,e2⟩
   refine hk (Finset.mem_image.2 ⟨p.2,(Finset.mem_product.1 hp).2,?_⟩)
   have:(v+p.2) % M=k:=by
    rw[←e2,Int.add_mul_emod_self_left]
    have hk':=Finset.mem_range.1 (by assumption:k∈Finset.range M)
    exact Int.emod_eq_of_lt (by omega) (by omega)
   show((v+p.2) % M).toNat=k
   rw[this]; simp
 unfold SP
 rw[tsum_eq_sum (s:=J.image fun i=>u+i) fun m hm=>?_]
 ·rw[Finset.sum_image fun x _ y _ h=>add_left_cancel h]
  unfold Bx; rw[Finset.sum_product]
  refine Finset.sum_congr rfl fun i hi=>inner _ (by rw[add_sub_cancel_left]; exact hi)
 ·refine Finset.sum_eq_zero fun k _=>h0 m k ?_
  rintro⟨p,hp,n,e1,-⟩
  exact hm (Finset.mem_image.2 ⟨p.1,(Finset.mem_product.1 hp).1,e1.symm⟩)
lemma box_local {θ a:ℝ} (hθ:0<θ) (ha:0<a) {M K:ℕ} (hK:4≤K) (hM:θ*a*M=2*Real.pi) (hr:θ*(6/5*(K*a))≤1/2) {z w:ℂ} (hz:z=Complex.exp (θ*w)) :
  ∀ᶠ z' in nhds z,∀m k,(¬∃p∈Bx K,∃n:ℤ,m=b1 a w+p.1∧k+M*n=b2 a w+p.2)→(K*a)^2≤ d2 θ a m k z':=by
 have k1:(4:ℝ)≤K:=by exact_mod_cast hK
 have R0:0<K*a:=by positivity
 have z0:0<‖z‖:=by rw[hz]; exact norm_pos_iff.2 (Complex.exp_ne_zero _)
 have ρ0:0< min (‖z‖/4) (‖z‖/2*(θ*(1/5*(K*a)))):=by positivity
 filter_upwards[Metric.ball_mem_nhds z ρ0] with z' hz' m k hn
 rw[Metric.mem_ball,dist_eq_norm] at hz'
 have h1:=hz'.trans_le (min_le_left _ _); have h2:=hz'.trans_le (min_le_right _ _)
 by_contra hc; push Not at hc
 have C0:=Real.exp_pos (θ*(a*m))
 set C:=Real.exp (θ*(a*m)) with hC
 have hc':‖z'-ctr θ a m k‖<θ*C*(K*a):=by
  unfold d2 at hc; rw[←hC,div_lt_iff₀ (by positivity),←mul_pow] at hc
  have:=abs_lt_of_sq_lt_sq hc (by positivity); rw[abs_of_nonneg (norm_nonneg _)] at this; linarith
 have t0:‖z‖-‖z'-z‖≤‖z'‖:=by have:=norm_sub_norm_le z z'; rw[norm_sub_rev] at this; linarith
 have t1:‖z'‖-C≤‖z'-ctr θ a m k‖:=by have:=norm_sub_norm_le z' (ctr θ a m k); rwa [ctr_norm] at this
 by_cases hs:‖z‖/2≤C
 ·refine hn (in_box hθ ha hK hM m k hz hr ?_)
  have:‖z-ctr θ a m k‖≤θ*C*(6/5*(K*a)):=by
   have a1:‖z-ctr θ a m k‖≤‖z'-z‖+‖z'-ctr θ a m k‖:=by have:=norm_add_le (z-z') (z'-ctr θ a m k); rw[sub_add_sub_cancel,norm_sub_rev z z'] at this; exact this
   have a2:‖z‖/2*(θ*(1/5*(K*a)))≤C*(θ*(1/5*(K*a))):=mul_le_mul_of_nonneg_right hs (by positivity)
   linarith
  unfold d2; rw[←hC,div_le_iff₀ (by positivity),←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
 ·push Not at hs
  have:θ*C*(K*a)≤5/12*C:=by nlinarith
  linarith
lemma d2_period {θ a:ℝ} {M:ℕ} (hM:θ*a*M=2*Real.pi) (m k n:ℤ) (z:ℂ):d2 θ a m (k+M*n) z=d2 θ a m k z:=by unfold d2; rw[ctr_period hM]
end FV
end
section
namespace FV
lemma TK_ge2 {K:ℕ} (hK:1≤K):(K:ℝ)^2/2≤TK K:=by
 have k1:(1:ℝ)≤K:=by exact_mod_cast hK
 set B:=Finset.Icc (-((K:ℤ)/2)) (K/2) ×ˢ Finset.Icc (-((K:ℤ)/2)) (K/2) with hB
 have sub:B⊆Bx K:=by refine Finset.product_subset_product ?_ ?_<;>exact Finset.Icc_subset_Icc (by omega) (by omega)
 have h1:∑p∈B,(1/2:ℝ)≤TK K:=by
  refine(Finset.sum_le_sum fun p hp=>?_).trans (Finset.sum_le_sum_of_subset_of_nonneg sub fun p _ _=>le_max_right _ _)
  rw[hB,Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc] at hp
  have a:∀x:ℤ,-((K:ℤ)/2)≤ x→ x≤(K:ℤ)/2→(x:ℝ)^2≤(K:ℝ)^2/4:=fun x h0 h1=>by
   have:2*x≤K:=by omega
   have h1:2*(x:ℝ)≤K:=by exact_mod_cast this
   have:-(K:ℤ)≤2*x:=by omega
   have:-(K:ℝ)≤2*(x:ℝ):=by exact_mod_cast this
   nlinarith
  refine le_trans ?_ (le_max_left _ _)
  have:=a p.1 hp.1.1 hp.1.2; have:=a p.2 hp.2.1 hp.2.2
  have:((p.1:ℝ)^2+(p.2:ℝ)^2)/K^2≤1/2:=by rw[div_le_iff₀ (by positivity)]; linarith
  linarith
 refine le_trans ?_ h1
 rw[Finset.sum_const,nsmul_eq_mul,hB,Finset.card_product,Int.card_Icc]
 have:(K:ℝ)≤(((K:ℤ)/2+1 - -((K:ℤ)/2)).toNat:ℝ):=by
  have:K≤((K:ℤ)/2+1 - -((K:ℤ)/2)).toNat:=by omega
  exact_mod_cast this
 push_cast
 have h2:=mul_le_mul this this (by linarith) (by linarith)
 linarith
structure Geo (ε δ:ℝ) where
 K:ℕ
 M:ℕ
 a:ℝ
 θ:ℝ
 τ0:ℝ
 b:ℝ
 hK:4≤K
 MK:6*K+1≤M
 ha:0<a
 hθ:0<θ
 hM:θ*a*M=2*Real.pi
 t0:0<τ0
 t1:τ0≤δ/100
 hb:0<b
 e0:0<ε
 e1:ε≤1/10^14
 d1:δ≤1/10^6
 r1:10^6*(K*a)≤δ
 r2:10^6*(K^3*a^2)≤δ
 w1:10^4*(1500*(θ*(K*a))+50/K)≤δ
 th1:θ≤δ
 th2:10^4*(θ*(K^2*a))≤1
 x1:300*(K*a)*Real.exp (-(1/(48*a^2)))≤ a/10^5
 x2:3*(K*a)*Real.exp (-(1/(64*a^2)))≤ b^2
 x3:20*b≤δ*(a^2/2000)^(5/4:ℝ)
variable{ε δ:ℝ} (G:Geo ε δ)
noncomputable def Geo.R:ℝ:=G.K*G.a
noncomputable def Geo.c:ℝ:=(G.K:ℝ)^2/(2*TK G.K)
noncomputable def Geo.al (m:ℤ):ℝ:=1+ε*aR (G.a*m)
noncomputable def Geo.be (m:ℤ):ℝ:=1/(G.a^2*G.c*G.al m)
noncomputable def Geo.rr (h:ℝ):ℝ:=1+sg h+G.τ0*sg (G.θ*h)
noncomputable def Geo.rr1 (h:ℝ):ℝ:=-MM h-G.τ0*(G.θ*MM (G.θ*h))
noncomputable def Geo.rr2 (h:ℝ):ℝ:=MM h*(1-2*sg h)+G.τ0*(G.θ*(G.θ*(MM (G.θ*h)*(1-2*sg (G.θ*h)))))
noncomputable def Geo.rad (m:ℤ) (h:ℝ):ℝ:=G.R*Real.exp (-(G.be m/G.rr h))
noncomputable def Geo.rad1 (m:ℤ) (h:ℝ):ℝ:=G.R*(Real.exp (-(G.be m/G.rr h))*(G.be m*G.rr1 h/G.rr h^2))
noncomputable def Geo.rad2 (m:ℤ) (h:ℝ):ℝ:=G.R*(Real.exp (-(G.be m/G.rr h))*(G.be m*G.rr1 h/G.rr h^2)*(G.be m*G.rr1 h/G.rr h^2) +
 Real.exp (-(G.be m/G.rr h))*((G.be m*G.rr2 h*G.rr h^2-G.be m*G.rr1 h*(2*G.rr h*G.rr1 h))/(G.rr h^2)^2))
section
include G
lemma Geo.δ0:0<δ:=by linarith[G.t0,G.t1]
lemma Geo.K1:(4:ℝ)≤G.K:=by exact_mod_cast G.hK
lemma Geo.R0:0<G.R:=by have:=G.K1; have:=G.ha; unfold Geo.R; positivity
lemma Geo.R1:G.R≤1/10^12:=by have:=G.r1; have:=G.d1; unfold Geo.R; linarith
lemma Geo.aR:4*G.a≤G.R:=by have:=G.K1; have:=G.ha; unfold Geo.R; nlinarith
lemma Geo.c_bd:0<G.c∧G.c≤1:=by
 have h:=TK_ge2 (K:=G.K) (by have:=G.hK; omega)
 have k:=G.K1
 have T0:0<TK G.K:=lt_of_lt_of_le (by positivity) h
 unfold Geo.c; exact⟨by positivity,(div_le_iff₀ (by positivity)).2 (by linarith)⟩
lemma Geo.aR_bd (s:ℝ):|ε*FV.aR s|≤1/10^13:=by
 have:|FV.aR s|≤2:=by
  unfold FV.aR
  have:=badd (Real.abs_cos_le_one s) ((abs_neg _).le.trans (Real.abs_sin_le_one (2*s))); rw[←sub_eq_add_neg] at this; linarith
 have:=bmul (abs_of_pos G.e0).le this; linarith[G.e1]
lemma Geo.al_bd (m):1/2≤G.al m∧G.al m≤2:=by have:=abs_le.1 (G.aR_bd (G.a*m)); unfold Geo.al; constructor<;>linarith
lemma Geo.be_ge (m):1/(2*G.a^2)≤G.be m:=by
 have:=G.al_bd m; have:=G.c_bd; have:=G.ha
 unfold Geo.be
 refine div_le_div_of_nonneg_left zero_le_one (by
  have:0<G.al m:=by linarith
  have:=G.c_bd.1; positivity) ?_
 have:G.c*G.al m≤1*2:=mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
 nlinarith[sq_nonneg G.a]
lemma Geo.be_pos (m):0<G.be m:=lt_of_lt_of_le (by have:=G.ha; positivity) (G.be_ge m)
lemma Geo.rr_bd (h):1≤G.rr h∧G.rr h≤3∧|G.rr h-(1+sg h)|≤δ/100:=by
 have:=sg_pos h; have:=sg_lt h; have:=sg_pos (G.θ*h); have:=sg_lt (G.θ*h); have:=G.t0; have:=G.t1; have:=G.d1
 have:0≤G.τ0*sg (G.θ*h):=by positivity
 have:G.τ0*sg (G.θ*h)≤G.τ0*1:=mul_le_mul_of_nonneg_left (by linarith) (by linarith)
 unfold Geo.rr; refine⟨by linarith,by linarith,?_⟩
 rw[add_sub_cancel_left,abs_of_nonneg (by assumption)]; linarith
lemma Geo.rr_d1 (h):HasDerivAt G.rr (G.rr1 h) h:=by
 refine(((sg_d1 h).const_add 1).add (((sg_d1 (G.θ*h)).comp h ((hasDerivAt_id' h).const_mul G.θ)).const_mul G.τ0)).congr_deriv ?_
 unfold Geo.rr1 MM; ring
lemma Geo.rr_d2 (h):HasDerivAt G.rr1 (G.rr2 h) h:=by
 refine((MM_d1 h).neg.sub ((((MM_d1 (G.θ*h)).comp h ((hasDerivAt_id' h).const_mul G.θ)).const_mul G.θ).const_mul G.τ0)).congr_deriv ?_
 unfold Geo.rr2; ring
lemma Geo.rr_ct:Continuous G.rr∧Continuous G.rr1∧Continuous G.rr2:=by
 have:=MM_cont; have:=sg_cont
 refine⟨?_,?_,?_⟩
 ·unfold Geo.rr; fun_prop
 ·unfold Geo.rr1; fun_prop
 ·unfold Geo.rr2; fun_prop
lemma Geo.rr1_bd (h):|G.rr1 h|≤1∧|G.rr2 h|≤1∧G.rr1 h≤-(G.τ0*(G.θ*MM (G.θ*h))):=by
 have t:|G.τ0|≤1/10:=by rw[abs_of_pos G.t0]; linarith[G.t1,G.d1]
 have th:|G.θ|≤1:=by rw[abs_of_pos G.hθ]; linarith[G.th1,G.d1]
 have m:∀x,|MM x|≤1/4:=fun x=>by rw[abs_of_pos (MM_pos x)]; exact MM_le x
 have s:∀x,|1-2*sg x|≤1:=fun x=>by have:=sg_pos x; have:=sg_lt x; rw[abs_le]; constructor<;>linarith
 refine⟨?_,?_,?_⟩
 ·unfold Geo.rr1; exact(bsub ((abs_neg _).le.trans (m h)) (bmul t (bmul th (m _)))).trans (by norm_num)
 ·unfold Geo.rr2; exact(badd (bmul (m h) (s h)) (bmul t (bmul th (bmul th (bmul (m _) (s _)))))).trans (by norm_num)
 ·unfold Geo.rr1; linarith[MM_pos h]
lemma Geo.rad_d1 (m h):HasDerivAt (G.rad m) (G.rad1 m h) h:=by
 have r:=(G.rr_bd h).1
 refine((((hasDerivAt_const h (G.be m)).div (G.rr_d1 h) (by linarith)).neg.exp).const_mul G.R).congr_deriv ?_
 unfold Geo.rad1; congr 1; congr 1; ring
lemma Geo.rad_d2 (m h):HasDerivAt (G.rad1 m) (G.rad2 m h) h:=by
 have r:=(G.rr_bd h).1
 have e:HasDerivAt (fun h=>Real.exp (-(G.be m/G.rr h))) (Real.exp (-(G.be m/G.rr h))*(G.be m*G.rr1 h/G.rr h^2)) h:=by
  refine(((hasDerivAt_const h (G.be m)).div (G.rr_d1 h) (by linarith)).neg.exp).congr_deriv ?_
  congr 1; ring
 refine((e.mul ((((G.rr_d2 h).const_mul (G.be m))).div ((G.rr_d1 h).fun_pow 2) (by positivity))).const_mul G.R).congr_deriv ?_
 unfold Geo.rad2; congr 2; push_cast; ring
lemma Geo.rad_ct (m):Continuous (G.rad2 m):=by
 obtain⟨a,b,c⟩:=G.rr_ct
 have r:∀h,G.rr h≠0:=fun h=>by linarith[(G.rr_bd h).1]
 unfold Geo.rad2
 have x:Continuous fun h=>Real.exp (-(G.be m/G.rr h)):=(continuous_const.div a r).neg.rexp
 have y:Continuous fun h=>G.be m*G.rr1 h/G.rr h^2:=(continuous_const.mul b).div (a.pow 2) fun h=>pow_ne_zero 2 (r h)
 exact continuous_const.mul (((x.mul y).mul y).add (x.mul ((((continuous_const.mul c).mul (a.pow 2)).sub ((continuous_const.mul b).mul ((continuous_const.mul a).mul b))).div ((a.pow 2).pow 2) fun h=>pow_ne_zero 2 (pow_ne_zero 2 (r h)))))
lemma Geo.rad_pos (m h):0<G.rad m h:=by have:=G.R0; unfold Geo.rad; positivity
lemma Geo.rad_bd (m h):G.rad m h≤G.a/10^5∧|G.rad1 m h|≤G.a/10^5∧|G.rad2 m h|≤G.a/10^5:=by
 have R0:=G.R0; have b0:=G.be_pos m; have b1:=G.be_ge m; have a0:=G.ha
 have b1:1/(8*G.a^2)≤G.be m:=le_trans (by apply div_le_div_of_nonneg_left<;>nlinarith[sq_pos_of_pos a0]) b1
 obtain⟨r1,r3,-⟩:=G.rr_bd h
 obtain⟨p1,p2,-⟩:=G.rr1_bd h
 have be1:1≤G.be m:=by
  refine le_trans ?_ b1
  have:G.a≤1/10^12:=by have:=G.aR; have:=G.R1; linarith
  rw[le_div_iff₀ (by positivity)]; nlinarith
 have x1:=G.x1
 set β:=G.be m
 set r:=G.rr h
 have r0:0<r:=by linarith
 have r2:1≤ r^2:=one_le_pow₀ r1
 set E:=Real.exp (-(β/r)) with hE
 have E0:0<E:=Real.exp_pos _
 have E1:E≤Real.exp (-(β/3)):=Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_left b0.le r0 r3))
 have E2:Real.exp (-(β/6))≤Real.exp (-(1/(48*G.a^2))):=Real.exp_le_exp.2 (by
  have:1/(48*G.a^2)=1/(8*G.a^2)/6:=by field_simp; norm_num
  rw[this]; linarith)
 have E3:β^2*Real.exp (-(β/3))≤72*Real.exp (-(β/6)):=by
  have q:=Real.quadratic_le_exp_of_nonneg (show 0≤β/6 by positivity)
  have:Real.exp (-(β/3))=Real.exp (-(β/6))*Real.exp (-(β/6)):=by rw[←Real.exp_add]; congr 1; ring
  have p:=Real.exp_pos (-(β/6))
  have i:Real.exp (β/6)*Real.exp (-(β/6))=1:=by rw[←Real.exp_add]; simp
  have:β^2*Real.exp (-(β/6))≤72:=by
   have:=mul_le_mul_of_nonneg_right (show β^2≤72*Real.exp (β/6) by nlinarith) p.le
   rw[mul_assoc,i] at this; linarith
  rw[‹Real.exp (-(β/3))=_›]; nlinarith
 have key:4*(G.R*(E*β^2))≤G.a/10^5:=by
  have x1':300*G.R*Real.exp (-(1/(48*G.a^2)))≤G.a/10^5:=x1
  have:E*β^2≤72*Real.exp (-(1/(48*G.a^2))):=by
   calc
    E*β^2≤Real.exp (-(β/3))*β^2:=mul_le_mul_of_nonneg_right E1 (by positivity)
    _≤72*Real.exp (-(β/6)):=by linarith
    _≤_:=by linarith
  have:=mul_le_mul_of_nonneg_left this R0.le
  have:0<G.R*Real.exp (-(1/(48*G.a^2))):=by positivity
  linarith
 have β2:β≤β^2:=by nlinarith
 have q1:|β*G.rr1 h/r^2|≤β:=by
  rw[abs_div,abs_of_pos (show 0<r^2 by positivity),div_le_iff₀ (by positivity)]
  have:=bmul (abs_of_pos b0).le p1
  nlinarith
 have aE:|E|≤E:=(abs_of_pos E0).le
 have aR:|G.R|≤G.R:=(abs_of_pos R0).le
 have RE:0<G.R*E:=by positivity
 have y1:G.R*(E*1)≤G.R*(E*β^2):=by gcongr; linarith
 have y2:G.R*(E*β)≤G.R*(E*β^2):=by gcongr
 have y3:0<G.R*(E*β^2):=by positivity
 refine⟨?_,?_,?_⟩
 ·unfold Geo.rad; linarith
 ·unfold Geo.rad1; exact(bmul aR (bmul aE q1)).trans (by linarith)
 ·unfold Geo.rad2
  have q2:|(β*G.rr2 h*r^2-β*G.rr1 h*(2*r*G.rr1 h))/(r^2)^2|≤3*β:=by
   rw[abs_div,abs_of_pos (show 0<(r^2)^2 by positivity),div_le_iff₀ (by positivity)]
   have:=bsub (bmul (bmul (abs_of_pos b0).le p2) (abs_of_pos (show 0<r^2 by positivity)).le) (bmul (bmul (abs_of_pos b0).le p1) (bmul (abs_of_pos (show 0<2*r by positivity)).le p1))
   refine this.trans ?_
   have s1:r≤ r^2:=by nlinarith
   have s2:r^2≤(r^2)^2:=by nlinarith
   have:=mul_le_mul_of_nonneg_left (show r^2+2*r≤3*(r^2)^2 by linarith) b0.le
   linarith
  have:=bmul aR (badd (bmul (bmul aE q1) q1) (bmul aE q2))
  refine this.trans ?_
  have:G.R*(E*β*β+E*(3*β))=G.R*(E*β^2)+3*(G.R*(E*β)):=by ring
  rw[this]; linarith
end
end FV
end
section
namespace FV
open Complex (I)
lemma sep {a:ℝ} (ha:0<a) (w:ℂ) {m k m' k':ℤ} (h:(m,k)≠(m',k')):a≤‖w-a*((m:ℂ)+(k:ℂ)*I)‖+‖w-a*((m':ℂ)+(k':ℂ)*I)‖:=by
 have t:=norm_sub_le (w-a*((m':ℂ)+(k':ℂ)*I)) (w-a*((m:ℂ)+(k:ℂ)*I))
 have e:(w-a*((m':ℂ)+(k':ℂ)*I))-(w-a*((m:ℂ)+(k:ℂ)*I))=(a:ℂ)*(((m-m':ℤ):ℝ)+((k-k':ℤ):ℝ)*I):=by push_cast; ring
 rw[e,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le,Complex.norm_add_mul_I] at t
 have:(1:ℝ)≤Real.sqrt (((m-m':ℤ):ℝ)^2+((k-k':ℤ):ℝ)^2):=by
  rw[Real.one_le_sqrt]
  have:(1:ℤ)≤(m-m')^2+(k-k')^2:=by
   by_contra hc
   have h1:=sq_nonneg (m-m'); have h2:=sq_nonneg (k-k')
   have e1:m-m'=0:=by apply pow_eq_zero_iff (two_ne_zero) |>.1; omega
   have e2:k-k'=0:=by apply pow_eq_zero_iff (two_ne_zero) |>.1; omega
   exact h (by rw[Prod.mk.injEq]; constructor<;>omega)
  exact_mod_cast this
 nlinarith
lemma aR_lip (s t:ℝ):|aR s-aR t|≤3 * |s-t|:=by
 have d:∀x,HasDerivAt aR (-Real.sin x-Real.cos (2*x)*2) x:=fun x=>by
  have:=(Real.hasDerivAt_cos x).sub ((Real.hasDerivAt_sin (2*x)).comp x ((hasDerivAt_id' x).const_mul 2))
  refine this.congr_deriv ?_; ring
 have:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=aR) (C:=3) (s:=Set.univ) (x:=t) (y:=s) (fun x _=>(d x).hasDerivWithinAt) (fun x _=>?_) convex_univ trivial trivial
 ·simpa[Real.norm_eq_abs] using this
 ·rw[Real.norm_eq_abs]
  have h2:|Real.cos (2*x)*2|≤1*2:=bmul (Real.abs_cos_le_one _) (by norm_num)
  exact(bsub ((abs_neg _).le.trans (Real.abs_sin_le_one x)) h2).trans (by norm_num)
structure At0 {ε δ:ℝ} (G:Geo ε δ) (lam:ℝ) (x:Pt) (w:ℂ):Prop where
 l0:0<lam
 hw:zc x=Complex.exp (G.θ*w)
 hm:|lam^2/(G.θ^2*nq x)-1|≤δ/10^4
structure At {ε δ:ℝ} (G:Geo ε δ) (lam:ℝ) (x:Pt) (w:ℂ) (h:ℝ):Prop extends At0 G lam x w where
 out:∀m k:ℤ,G.rad m h≤Real.sqrt (d2 G.θ G.a m k (zc x))
variable{ε δ:ℝ} {G:Geo ε δ} {lam:ℝ} {x:Pt} {w:ℂ} {h:ℝ}
noncomputable def Geo.pm (G:Geo ε δ) (w:ℂ) (p:ℤ×ℤ):ℤ:=b1 G.a w+p.1
noncomputable def Geo.pk (G:Geo ε δ) (w:ℂ) (p:ℤ×ℤ):ℤ:=b2 G.a w+p.2
noncomputable def Geo.mu (G:Geo ε δ) (lam:ℝ) (w:ℂ) (p:ℤ×ℤ):ℝ:=lam^2/(G.θ*Real.exp (G.θ*(G.a*G.pm w p)))^2
noncomputable def Geo.dd (G:Geo ε δ) (w:ℂ) (x:Pt) (p:ℤ×ℤ):ℝ:=d2 G.θ G.a (G.pm w p) (G.pk w p) (zc x)
section
variable(A:At0 G lam x w)
include A
lemma At0.nq:nq x=Real.exp (G.θ*w.re)^2:=by rw[←zc_norm,A.hw,Complex.norm_exp]; simp
lemma At0.sf:Sf G.θ x=w.re:=by
 have:=G.hθ
 unfold Sf; rw[A.nq,Real.log_pow,Real.log_exp]; push_cast; field_simp
lemma At0.near {p:ℤ×ℤ} (hp:p∈Bx G.K):|G.a*G.pm w p-w.re|≤4*G.R:=by
 have a0:=G.ha
 obtain⟨h1,h2⟩:=floor_bd (x:=w.re) a0
 have hp1:=(Finset.mem_product.1 hp).1; rw[Finset.mem_Icc] at hp1
 have e1:-(3*(G.K:ℝ))≤(p.1:ℝ):=by exact_mod_cast hp1.1
 have e2:(p.1:ℝ)≤3*(G.K:ℝ):=by exact_mod_cast hp1.2
 have:=G.aR
 unfold Geo.pm b1; push_cast; unfold Geo.R at *
 have:=mul_le_mul_of_nonneg_left e1 a0.le; have:=mul_le_mul_of_nonneg_left e2 a0.le
 rw[abs_le]; constructor<;>nlinarith
lemma At0.mu_bd {p:ℤ×ℤ} (hp:p∈Bx G.K):|G.mu lam w p-1|≤δ/5000:=by
 have t0:=G.hθ; have n:=A.near hp; have:=G.δ0; have:=G.d1; have:=G.R0
 have e:G.mu lam w p=lam^2/(G.θ^2*FV.nq x)*Real.exp (2*(G.θ*(w.re-G.a*G.pm w p))):=by
  unfold Geo.mu; rw[A.nq]
  have:Real.exp (2*(G.θ*(w.re-G.a*G.pm w p)))=Real.exp (G.θ*w.re)^2/Real.exp (G.θ*(G.a*G.pm w p))^2:=by rw[←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_sub]; congr 1; push_cast; ring
  rw[this]; have:=Real.exp_pos (G.θ*w.re); have:=Real.exp_pos (G.θ*(G.a*G.pm w p)); field_simp
 set u:=2*(G.θ*(w.re-G.a*G.pm w p)) with hu
 have tR:1500*10^4*(G.θ*G.R)≤δ:=by
  have:=G.w1; have:(0:ℝ)≤50/G.K:=by positivity
  unfold Geo.R; linarith
 have u1:|u|≤δ/10^5:=by
  rw[hu,abs_mul,abs_mul,abs_two,abs_of_pos t0,abs_sub_comm]
  have:=mul_le_mul_of_nonneg_left n t0.le; linarith
 have e1:|Real.exp u-1|≤2 * |u|:=Real.abs_exp_sub_one_le (by linarith)
 have:=abs_le.1 A.hm
 rw[e]
 have:lam^2/(G.θ^2*FV.nq x)*Real.exp u-1=(lam^2/(G.θ^2*FV.nq x)-1)+lam^2/(G.θ^2*FV.nq x)*(Real.exp u-1):=by ring
 rw[this]
 have b:|lam^2/(G.θ^2*FV.nq x)|≤2:=by rw[abs_le]; constructor<;>linarith
 exact(badd A.hm (bmul b (e1.trans (mul_le_mul_of_nonneg_left u1 zero_le_two)))).trans (by linarith)
lemma At0.dist (p:ℤ×ℤ) (hp:p∈Bx G.K):‖w-G.a*((G.pm w p:ℂ)+(G.pk w p:ℂ)*I)‖-G.a/100≤Real.sqrt (G.dd w x p):=by
 have c:=(abs_le.1 (cell G.ha w p)).2
 have b:=Bx_dist hp
 have a0:=G.ha; have k1:=G.K1; have t0:=G.hθ
 have r8:‖w-G.a*((G.pm w p:ℂ)+(G.pk w p:ℂ)*I)‖≤8*G.R:=by have:=G.aR; unfold Geo.R Geo.pm Geo.pk at *; nlinarith
 have x1:=G.th2
 have x2:64*(G.θ*(G.K^2*G.a))*G.a≤G.a/100:=by nlinarith
 have:=(abs_le.1 (d2_near t0 (G.pm w p) (G.pk w p) A.hw (r:=8*G.R) ?_ r8)).1
 ·unfold Geo.dd; unfold Geo.R at this; have:G.θ*(8*(G.K*G.a))^2=64*(G.θ*(G.K^2*G.a))*G.a:=by ring
  linarith
 ·have:=G.w1; have:(0:ℝ)≤50/G.K:=by positivity
  have:=G.d1; unfold Geo.R; linarith
lemma At0.nearest:∃p0∈Bx G.K,∀p∈Bx G.K,p≠p0→ 45/100*G.a≤Real.sqrt (G.dd w x p):=by
 have ne:(Bx G.K).Nonempty:=⟨(0,0),by unfold Bx; simp⟩
 obtain⟨p0,h0,hmin⟩:=Finset.exists_min_image (Bx G.K) (fun p=>Real.sqrt (G.dd w x p)) ne
 refine⟨p0,h0,fun p hp hne=>?_⟩
 have:Real.sqrt (G.dd w x p0)≤Real.sqrt (G.dd w x p):=hmin p hp
 have:=A.dist p hp; have:=A.dist p0 h0; have:=G.ha
 have:=sep G.ha w (m:=G.pm w p) (k:=G.pk w p) (m':=G.pm w p0) (k':=G.pk w p0) (by
  intro e; apply hne; rw[Prod.mk.injEq] at e; unfold Geo.pm Geo.pk at e
  exact Prod.ext (by omega) (by omega))
 linarith
end
lemma At.v0 (A:At G lam x w h) (p:ℤ×ℤ):0<G.dd w x p:=by
 have:=lt_of_lt_of_le (G.rad_pos (G.pm w p) h) (A.out (G.pm w p) (G.pk w p))
 exact Real.sqrt_pos.1 this
end FV
end
section
namespace FV
variable{ε δ:ℝ} {G:Geo ε δ} {lam:ℝ} {x:Pt} {w:ℂ} {h:ℝ}
noncomputable def Geo.qs (G:Geo ε δ) (lam:ℝ) (w:ℂ) (x:Pt) (h:ℝ):ℝ:=
 G.rr h*(G.a^2 *∑p∈Bx G.K,G.al (G.pm w p)*(G.c*(2*G.mu lam w p/G.R^2*(if G.dd w x p/G.R^2<1 then 1-G.dd w x p/G.R^2 else 0))))
noncomputable def Geo.zs (G:Geo ε δ) (w:ℂ) (x:Pt) (h:ℝ):ℝ:=
 G.rr h*(G.a^2 *∑p∈Bx G.K,G.al (G.pm w p)*(G.c*La (1/G.R^2*G.dd w x p)))
section
variable(A:At G lam x w h)
include A
lemma At.q_est:|G.qs lam w x h-(1+sg h)*(1+ε*aR w.re)|≤δ:=by
 have a0:=G.ha; have R0:=G.R0; have t0:=G.hθ; have d0:=G.δ0; have k1:=G.K1; have d1:=G.d1; have e0:=G.e0; have e1:=G.e1
 have T:=TK_ge2 (K:=G.K) (by have:=G.hK; omega)
 have T0:0<TK G.K:=lt_of_lt_of_le (by positivity) T
 set α:=1+ε*aR w.re with hα
 have αb:|α|≤2:=by have:=abs_le.1 (G.aR_bd w.re); rw[abs_le]; constructor<;>linarith
 set f:ℤ×ℤ→ℝ:=fun p=>G.al (G.pm w p)*G.mu lam w p*max (1-G.dd w x p/G.R^2) 0 with hf
 have e:G.qs lam w x h=G.rr h*((∑p∈Bx G.K,f p)/TK G.K):=by
  unfold Geo.qs; congr 1; rw[Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun p _=>?_
  have:(if G.dd w x p/G.R^2<1 then 1-G.dd w x p/G.R^2 else 0)=max (1-G.dd w x p/G.R^2) 0:=by
   split_ifs with h
   ·rw[max_eq_left (by linarith)]
   ·rw[max_eq_right (by linarith)]
  rw[this,hf]; simp only; unfold Geo.c
  have:G.R=G.K*G.a:=rfl
  generalize max (1-G.dd w x p/G.R^2) 0=t
  rw[this]; have:(0:ℝ)<G.K:=by linarith
  field_simp
 set η:=δ/1000 with hη
 have key:∀p∈Bx G.K,|f p-α*gK G.K p|≤η:=fun p hp=>by
  have m:=A.mu_bd hp; have n:=A.near hp
  have gw:=box_weight t0 a0 G.hK (by
   have:=G.w1; have:(0:ℝ)≤50/G.K:=by positivity
   linarith) A.hw hp
  have gw':|max (1-G.dd w x p/G.R^2) 0-gK G.K p|≤δ/10^4:=gw.trans (by have:=G.w1; linarith)
  have g0:|max (1-G.dd w x p/G.R^2) 0|≤1:=by
   have:=A.v0 p; have:0≤G.dd w x p/G.R^2:=by positivity
   rw[abs_le]; exact⟨by linarith[le_max_right (1-G.dd w x p/G.R^2) 0],max_le (by linarith) zero_le_one⟩
  have l1:|G.al (G.pm w p)-α|≤δ/10^4:=by
   have:G.al (G.pm w p)-α=ε*(aR (G.a*G.pm w p)-aR w.re):=by unfold Geo.al; ring
   rw[this]; refine(bmul (abs_of_pos e0).le ((aR_lip _ _).trans (mul_le_mul_of_nonneg_left n (by norm_num)))).trans ?_
   have r:10^6*G.R≤δ:=G.r1
   have:ε*(3*(4*G.R))≤1*(3*(4*G.R)):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
   linarith
  have m2:|G.mu lam w p|≤2:=by have:=abs_le.1 m; rw[abs_le]; constructor<;>linarith
  have:f p-α*gK G.K p=(G.al (G.pm w p)-α)*G.mu lam w p*max (1-G.dd w x p/G.R^2) 0+α*(G.mu lam w p-1)*max (1-G.dd w x p/G.R^2) 0+α*(max (1-G.dd w x p/G.R^2) 0-gK G.K p):=by rw[hf]; ring
  rw[this]
  refine(badd (badd (bmul (bmul l1 m2) g0) (bmul (bmul αb m) g0)) (bmul αb gw')).trans ?_
  rw[hη]; linarith
 have s:|(∑p∈Bx G.K,f p)/TK G.K-α|≤δ/10:=by
  have:(∑p∈Bx G.K,f p)/TK G.K-α=(∑p∈Bx G.K,(f p-α*gK G.K p))/TK G.K:=by rw[Finset.sum_sub_distrib,←Finset.mul_sum]; unfold TK; unfold TK at T0; field_simp
  rw[this,abs_div,abs_of_pos T0,div_le_iff₀ T0]
  have h1:=(Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum key)
  rw[Finset.sum_const,nsmul_eq_mul] at h1
  have h2:=mul_le_mul_of_nonneg_right (Bx_card (K:=G.K) (by have:=G.hK; omega)) (show 0≤η by positivity)
  have h3:=mul_le_mul_of_nonneg_left T d0.le
  rw[hη] at h1 h2; have:0≤δ*(G.K:ℝ)^2:=by positivity
  linarith
 obtain⟨r1,r2,r3⟩:=G.rr_bd h
 rw[e]
 have:G.rr h*((∑p∈Bx G.K,f p)/TK G.K)-(1+sg h)*α=G.rr h*((∑p∈Bx G.K,f p)/TK G.K-α)+(G.rr h-(1+sg h))*α:=by ring
 rw[this]
 exact(badd (bmul (show |G.rr h|≤3 by rw[abs_le]; constructor<;>linarith) s) (bmul r3 αb)).trans (by linarith)
lemma At.z_split:∃p0∈Bx G.K,(∀p∈Bx G.K,p≠p0→ 45/100*G.a≤Real.sqrt (G.dd w x p)) ∧
  G.rr h/G.be (G.pm w p0)*La (1/G.R^2*G.dd w x p0)≤G.zs w x h∧G.zs w x h≤G.rr h/G.be (G.pm w p0)*La (1/G.R^2*G.dd w x p0)+δ/1000:=by
 obtain⟨p0,h0,far⟩:=A.nearest
 have a0:=G.ha; have R0:=G.R0; have k1:=G.K1; have:=G.c_bd; have r:=G.rr_bd h; have d0:=G.δ0
 refine⟨p0,h0,far,?_⟩
 have La0:∀p,0≤La (1/G.R^2*G.dd w x p):=fun p=>La_nonneg (mul_pos (by positivity) (A.v0 p))
 have e:G.zs w x h=G.rr h/G.be (G.pm w p0)*La (1/G.R^2*G.dd w x p0)+G.rr h*(G.a^2 *∑p∈(Bx G.K).erase p0,G.al (G.pm w p)*(G.c*La (1/G.R^2*G.dd w x p))):=by unfold Geo.zs; rw[←Finset.add_sum_erase _ _ h0]; unfold Geo.be; rw[div_div_eq_mul_div]; ring
 have t0:∀p∈(Bx G.K).erase p0,0≤G.al (G.pm w p)*(G.c*La (1/G.R^2*G.dd w x p)):=fun p _=>by have:=G.al_bd (G.pm w p); exact mul_nonneg (by linarith) (mul_nonneg (by linarith) (La0 p))
 have t1:∀p∈(Bx G.K).erase p0,G.al (G.pm w p)*(G.c*La (1/G.R^2*G.dd w x p))≤6*G.K:=fun p hp=>by
  rw[Finset.mem_erase] at hp
  have f:=far p hp.2 hp.1
  have l:La (1/G.R^2*G.dd w x p)≤3*G.K:=by
   have v:=A.v0 p
   set s:=Real.sqrt (G.dd w x p) with hs
   have s0:0<s:=by linarith
   have:1/G.R^2*G.dd w x p=(s/G.R)^2:=by rw[div_pow,hs,Real.sq_sqrt v.le]; ring
   rw[this]
   by_cases hc:(s/G.R)^2<1
   ·refine(La_le_inv (by positivity) hc).trans ?_
    rw[one_div_div,div_le_iff₀ s0]; unfold Geo.R; nlinarith
   ·unfold La; rw[if_neg hc]; positivity
  have:=G.al_bd (G.pm w p)
  calc
   _≤2*(1*(3*(G.K:ℝ))):=mul_le_mul (by linarith) (mul_le_mul (by linarith) l (La0 p) zero_le_one) (mul_nonneg (by linarith) (La0 p)) zero_le_two
   _=_:=by ring
 have S0:=Finset.sum_nonneg t0
 have S1:=Finset.sum_le_card_nsmul _ _ _ t1
 have cd:(((Bx G.K).erase p0).card:ℝ)≤49*G.K^2:=le_trans (by exact_mod_cast Finset.card_erase_le) (Bx_card (K:=G.K) (by have:=G.hK; omega))
 rw[nsmul_eq_mul] at S1
 have S2:=S1.trans (mul_le_mul_of_nonneg_right cd (by positivity))
 rw[e]
 have r2:=G.r2
 constructor
 ·have:0≤G.rr h*(G.a^2 *∑p∈(Bx G.K).erase p0,G.al (G.pm w p)*(G.c*La (1/G.R^2*G.dd w x p))):=mul_nonneg (by linarith) (by positivity)
  linarith
 ·have:G.rr h*(G.a^2 *∑p∈(Bx G.K).erase p0,G.al (G.pm w p)*(G.c*La (1/G.R^2*G.dd w x p)))≤3*(G.a^2*(49*G.K^2*(6*G.K))):=by
   apply mul_le_mul (by linarith) (by gcongr) (by positivity) (by norm_num)
  have e:3*(G.a^2*(49*(G.K:ℝ)^2*(6*G.K)))=882*(G.K^3*G.a^2):=by ring
  rw[e] at this
  linarith
lemma At.log_near (p:ℤ×ℤ):1/G.R^2*G.dd w x p<1→|La (1/G.R^2*G.dd w x p)-Real.log (G.R/Real.sqrt (G.dd w x p))|≤1:=fun hc=>by
 have v:=A.v0 p; have R0:=G.R0
 have s0:=Real.sqrt_pos.2 v
 have:=La_near (mul_pos (by positivity) v) hc
 have e:-(1/2)*Real.log (1/G.R^2*G.dd w x p)=Real.log (G.R/Real.sqrt (G.dd w x p)):=by
  have:1/G.R^2*G.dd w x p=((G.R/Real.sqrt (G.dd w x p))^2)⁻¹:=by rw[div_pow,Real.sq_sqrt v.le]; field_simp
  rw[this,Real.log_inv,Real.log_pow]; push_cast; ring
 rwa [e] at this
lemma At.small:6*G.a^2≤δ/1000∧G.a^2≤1/1000∧∀m,G.rr h/G.be m≤6*G.a^2∧0<G.rr h/G.be m:=by
 have a0:=G.ha; have k1:=G.K1; have r:=G.rr_bd h; have r2:=G.r2; have d1:=G.d1; have d0:=G.δ0
 have:G.a^2≤G.K^3*G.a^2:=le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
 refine⟨by linarith,by linarith,fun m=>?_⟩
 have b:=G.be_ge m; have b0:=G.be_pos m
 refine⟨?_,by
  have:0<G.rr h:=by linarith
  positivity⟩
 rw[div_le_iff₀ b0]
 have:=mul_le_mul_of_nonneg_left b (show 0≤6*G.a^2 by positivity)
 have e:6*G.a^2*(1/(2*G.a^2))=3:=by field_simp; norm_num
 linarith
lemma At.z_bd:0≤G.zs w x h∧G.zs w x h≤1+δ/100:=by
 obtain⟨p0,h0,-,l1,l2⟩:=A.z_split
 obtain⟨s1,s0,s2⟩:=A.small
 obtain⟨s3,s4⟩:=s2 (G.pm w p0)
 have v:=A.v0 p0; have R0:=G.R0; have d0:=G.δ0; have r:=G.rr_bd h; have b0:=G.be_pos (G.pm w p0)
 have L0:0≤La (1/G.R^2*G.dd w x p0):=La_nonneg (mul_pos (by positivity) v)
 refine⟨(mul_nonneg s4.le L0).trans l1,?_⟩
 by_cases hc:1/G.R^2*G.dd w x p0<1
 ·have n:=(abs_le.1 (A.log_near p0 hc)).2
  have o:=A.out (G.pm w p0) (G.pk w p0)
  have sq0:=Real.sqrt_pos.2 v
  have:Real.log (G.R/Real.sqrt (G.dd w x p0))≤G.be (G.pm w p0)/G.rr h:=by
   rw[Real.log_le_iff_le_exp (by positivity),div_le_iff₀ sq0]
   have:=mul_le_mul_of_nonneg_left o (Real.exp_pos (G.be (G.pm w p0)/G.rr h)).le
   refine le_trans (le_of_eq ?_) this
   unfold Geo.rad; rw[mul_left_comm,←Real.exp_add]; simp
  have:=mul_le_mul_of_nonneg_left (show La (1/G.R^2*G.dd w x p0)≤G.be (G.pm w p0)/G.rr h+1 by linarith) s4.le
  have e:G.rr h/G.be (G.pm w p0)*(G.be (G.pm w p0)/G.rr h+1)=1+G.rr h/G.be (G.pm w p0):=by
   have:0<G.rr h:=by linarith
   field_simp
  linarith
 ·have:La (1/G.R^2*G.dd w x p0)=0:=by unfold La; rw[if_neg hc]
  rw[this] at l2; linarith
lemma At.z_on {p:ℤ×ℤ} (hp:p∈Bx G.K) (on:Real.sqrt (G.dd w x p)=G.rad (G.pm w p) h):|G.zs w x h-1|≤δ/100:=by
 obtain⟨p0,h0,far,l1,l2⟩:=A.z_split
 obtain⟨s1,s0,s2⟩:=A.small
 have a0:=G.ha; have R0:=G.R0; have b:=A.z_bd
 have rb:=(G.rad_bd (G.pm w p) h).1; have d0:=G.δ0
 have pp:p=p0:=by
  by_contra hc
  have:=far p hp hc; rw[on] at this; linarith
 subst pp
 obtain⟨s3,s4⟩:=s2 (G.pm w p)
 have v:=A.v0 p; have b0:=G.be_pos (G.pm w p); have r:=G.rr_bd h
 have r0:0<G.rr h:=by linarith
 have ee:G.dd w x p=G.rad (G.pm w p) h^2:=by rw[←on,Real.sq_sqrt v.le]
 have hc:1/G.R^2*G.dd w x p<1:=by
  rw[ee]; unfold Geo.rad
  have:Real.exp (-(G.be (G.pm w p)/G.rr h))<1:=by
   rw[Real.exp_lt_one_iff]; have:0<G.be (G.pm w p)/G.rr h:=by positivity
   linarith
  have p0:=Real.exp_pos (-(G.be (G.pm w p)/G.rr h))
  have:1/G.R^2*(G.R*Real.exp (-(G.be (G.pm w p)/G.rr h)))^2=Real.exp (-(G.be (G.pm w p)/G.rr h))^2:=by field_simp
  rw[this]; nlinarith
 have n:=(abs_le.1 (A.log_near p hc)).1
 have:Real.log (G.R/Real.sqrt (G.dd w x p))=G.be (G.pm w p)/G.rr h:=by
  rw[on]; unfold Geo.rad
  have:G.R/(G.R*Real.exp (-(G.be (G.pm w p)/G.rr h)))=Real.exp (G.be (G.pm w p)/G.rr h):=by rw[Real.exp_neg]; field_simp
  rw[this,Real.log_exp]
 have:=mul_le_mul_of_nonneg_left (show G.be (G.pm w p)/G.rr h-1≤La (1/G.R^2*G.dd w x p) by linarith) s4.le
 have e:G.rr h/G.be (G.pm w p)*(G.be (G.pm w p)/G.rr h-1)=1-G.rr h/G.be (G.pm w p):=by field_simp
 rw[abs_le]; constructor<;>linarith
lemma At.z_close (hz:2/5≤G.zs w x h):∃p∈Bx G.K,Real.sqrt (G.dd w x p)≤G.b^2:=by
 obtain⟨p0,h0,-,l1,l2⟩:=A.z_split
 obtain⟨s1,s0,s2⟩:=A.small
 obtain⟨s3,s4⟩:=s2 (G.pm w p0)
 have a0:=G.ha; have R0:=G.R0; have v:=A.v0 p0; have b0:=G.be_pos (G.pm w p0); have r:=G.rr_bd h; have d1:=G.d1
 have r0:0<G.rr h:=by linarith
 have sq0:=Real.sqrt_pos.2 v
 refine⟨p0,h0,?_⟩
 have hL:39/100≤G.rr h/G.be (G.pm w p0)*La (1/G.R^2*G.dd w x p0):=by linarith
 have hc:1/G.R^2*G.dd w x p0<1:=by
  by_contra hc
  have:La (1/G.R^2*G.dd w x p0)=0:=by unfold La; rw[if_neg hc]
  rw[this] at hL; linarith
 have n:=(abs_le.1 (A.log_near p0 hc)).2
 have h1:39/100*(G.be (G.pm w p0)/3)≤La (1/G.R^2*G.dd w x p0):=by
  rw[div_mul_eq_mul_div,le_div_iff₀ b0] at hL
  have:G.rr h*La (1/G.R^2*G.dd w x p0)≤3*La (1/G.R^2*G.dd w x p0):=mul_le_mul_of_nonneg_right r.2.1 (La_nonneg (mul_pos (by positivity) v))
  linarith
 have h2:1/(64*G.a^2)≤Real.log (G.R/Real.sqrt (G.dd w x p0))-1+1:=by
  have b1:=G.be_ge (G.pm w p0)
  have e1:1/(2*G.a^2)=32*(1/(64*G.a^2)):=by field_simp; norm_num
  have e2:1≤1/(64*G.a^2):=by rw[le_div_iff₀ (by positivity)]; linarith
  linarith
 rw[sub_add_cancel,Real.le_log_iff_exp_le (by positivity),le_div_iff₀ sq0] at h2
 have x2:=G.x2
 have:Real.sqrt (G.dd w x p0)≤G.R*Real.exp (-(1/(64*G.a^2))):=by rw[Real.exp_neg,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]; linarith
 have:0<G.R*Real.exp (-(1/(64*G.a^2))):=by positivity
 unfold Geo.R at *; linarith
end
end FV
end
section
namespace FV
variable{ε δ:ℝ} (G:Geo ε δ) (L:ℝ)
noncomputable def Geo.zet (x:Pt):ℝ:=G.rr (Hf L G.θ x)*(G.a^2*SP G.M fun m k=>G.al m*(G.c*La (1/G.R^2*d2 G.θ G.a m k (zc x))))
noncomputable def Geo.cor (x:Pt):ℝ:=(-64*G.a^2)*SP G.M fun m k=>G.R*Bb (1/G.R^2*d2 G.θ G.a m k (zc x))
noncomputable def Geo.dis (x:Pt):ℝ:=G.a^2/48*(1-SP G.M fun m k=>ka G.a (Real.sqrt (d2 G.θ G.a m k (zc x))-G.rad m (Hf L G.θ x)))
noncomputable def Geo.NN (w:ℂ) (x:Pt):ℝ:=16*(G.a^2 *∑p∈Bx G.K,iv G.R (G.dd w x p))
variable{G L} {lam:ℝ} {X:Cf} {i:Fin 3} {w:ℂ}
lemma ka_far {a t:ℝ} (ha:0<a) (h:a^2/16≤ t^2):ka a t=0:=by
 unfold ka
 have:1-16/a^2*t^2≤0:=by
  have:1≤16/a^2*t^2:=by rw[div_mul_eq_mul_div,le_div_iff₀ (by positivity)]; linarith
  linarith
 rw[max_eq_right this]; norm_num
lemma Geo.loc {z:ℂ} (hw:z=Complex.exp (G.θ*w)):∀ᶠ z' in nhds z,∀f:ℤ→ℝ→ℝ,(∀m v,G.R^2≤ v→ f m v=0) →
  SP G.M (fun m k=>f m (d2 G.θ G.a m k z')) =∑p∈Bx G.K,f (G.pm w p) (d2 G.θ G.a (G.pm w p) (G.pk w p) z'):=by
 filter_upwards[box_local G.hθ G.ha G.hK G.hM (by
  have:=G.w1; have:(0:ℝ)≤50/G.K:=by positivity
  have:=G.d1; have:=mul_pos G.hθ G.R0; unfold Geo.R at this; linarith) hw] with z' h f hf
 exact SP_box G.MK (F:=fun m k=>f m (d2 G.θ G.a m k z')) (fun m k n=>by rw[d2_period G.hM]) _ _ fun m k hn=>hf m _ (h m k hn)
lemma zc_cont:Continuous zc:=by unfold zc; fun_prop
lemma Geo.ev (hw:zc (lam•X i)=Complex.exp (G.θ*w)):∀ᶠ Y:Cf in nhds X,∀f:ℤ→ℝ→ℝ,(∀m v,G.R^2≤ v→ f m v=0) →
  SP G.M (fun m k=>f m (d2 G.θ G.a m k (zc (lam•Y i)))) =∑p∈Bx G.K,f (G.pm w p) (G.dd w (lam•Y i) p):=by
 have c:Continuous fun Y:Cf=>zc (lam•Y i):=zc_cont.comp ((continuous_apply i).const_smul lam)
 exact(c.tendsto X).eventually (Geo.loc (G:=G) hw)
lemma Geo.v1 {v:ℝ} (h:G.R^2≤ v):¬ 1/G.R^2*v<1:=by have:=G.R0; rw[not_lt,one_div,←div_eq_inv_mul,le_div_iff₀ (by positivity)]; linarith
lemma Geo.zet_ev (hw:zc (lam•X i)=Complex.exp (G.θ*w)):∀ᶠ Y:Cf in nhds X,G.zet L (lam•Y i)=G.zs w (lam•Y i) (Hf L G.θ (lam•Y i)):=by
 filter_upwards[Geo.ev hw] with Y h
 unfold Geo.zet Geo.zs
 rw[h (fun m v=>G.al m*(G.c*La (1/G.R^2*v))) fun m v hv=>by unfold La; rw[if_neg (Geo.v1 hv)]; ring]
lemma Geo.cor_ev (hw:zc (lam•X i)=Complex.exp (G.θ*w)):∀ᶠ Y:Cf in nhds X,G.cor (lam•Y i)=(-64*G.a^2) *∑p∈Bx G.K,G.R*Bb (1/G.R^2*G.dd w (lam•Y i) p):=by
 filter_upwards[Geo.ev hw] with Y h
 unfold Geo.cor
 rw[h (fun m v=>G.R*Bb (1/G.R^2*v)) fun m v hv=>by unfold Bb; rw[if_neg (Geo.v1 hv)]; ring]
lemma Geo.dis_ev (hw:zc (lam•X i)=Complex.exp (G.θ*w)):∀ᶠ Y:Cf in nhds X,G.dis L (lam•Y i) =
  G.a^2/48*(1 -∑p∈Bx G.K,ka G.a (Real.sqrt (G.dd w (lam•Y i) p)-G.rad (G.pm w p) (Hf L G.θ (lam•Y i)))):=by
 filter_upwards[Geo.ev hw] with Y h
 unfold Geo.dis
 rw[h (fun m v=>ka G.a (Real.sqrt v-G.rad m (Hf L G.θ (lam•Y i)))) fun m v hv=>ka_far G.ha ?_]
 have a0:=G.ha; have:=(G.rad_bd m (Hf L G.θ (lam•Y i))).1; have:=G.aR
 have:G.R≤Real.sqrt v:=Real.le_sqrt_of_sq_le hv
 nlinarith
lemma coordS {θ:ℝ} (hθ:0<θ) (hz:zc (lam•X i)≠0):∃gs gh,HasGL (fun Y=>Sf θ (lam•Y i)) X gs 0 ∧
  HasGL (fun Y=>Hf L θ (lam•Y i)) X gh (-(lam^2/(θ^2*nq (lam•X i))*θ*(L-θ*Hf L θ (lam•X i))/2)) ∧
  ip gs gs=lam^2/(θ^2*nq (lam•X i))∧ip gs gh=lam^2/(θ^2*nq (lam•X i))*(L-θ*Hf L θ (lam•X i)) ∧
  ip gh gh=lam^2/(θ^2*nq (lam•X i))*(1+(L-θ*Hf L θ (lam•X i))^2):=by
 obtain⟨g1,h1,h2,h3⟩:=Sf_GL (X:=lam•X) (i:=i) hθ hz
 obtain⟨g2,k1,k2,k3⟩:=Hf_GL (L:=L) (X:=lam•X) (i:=i) hθ hz
 rw[←h3] at k3
 refine⟨_,_,h1.dil.el (mul_zero _),k1.dil.el ?_,?_,?_,?_⟩
 ·simp only[Pi.smul_apply]; ring
 ·rw[ip_smul_left,ip_smul_right,h2]; simp only[Pi.smul_apply]; ring
 ·rw[ip_smul_left,ip_smul_right,k3]; simp only[Pi.smul_apply]; ring
 ·rw[ip_smul_left,ip_smul_right,k2]; simp only[Pi.smul_apply]; ring
section
variable(A:At G lam (lam•X i) w (Hf L G.θ (lam•X i))) (hχ:|L-G.θ*Hf L G.θ (lam•X i)|≤1)
include A
lemma At.z0:zc (lam•X i)≠0:=by rw[A.hw]; exact Complex.exp_ne_zero _
lemma At.fam:∃gv,Fam (Bx G.K) (fun p Y=>G.dd w (lam•Y i) p) X gv (G.mu lam w):=by
 have:=G.d1; have:=G.δ0
 choose g h1 h2 using fun p=>d2_GL G.hθ G.a (G.pm w p) (G.pk w p) (lam•X) i
 refine⟨fun p=>lam•g p,fun p _=>?_,fun p _=>?_,fun p _=>A.v0 p,fun p hp=>?_,fun p hp=>?_⟩
 ·exact(h1 p).dil.el (by unfold Geo.mu; ring)
 ·rw[ip_smul_left,ip_smul_right,h2]; unfold Geo.mu Geo.dd; simp only[Pi.smul_apply]; ring
 all_goals have:=abs_le.1 (A.mu_bd hp); linarith
include hχ
lemma At.hH:∃lH,LB (fun Y=>Hf L G.θ (lam•Y i)) X 2 lH∧|lH|≤1:=by
 obtain⟨gs,gh,-,h2,-,-,h5⟩:=coordS (L:=L) G.hθ A.z0
 have mm:=abs_le.1 A.hm; have:=G.d1; have:=G.th1; have:=G.δ0
 refine⟨_,⟨zero_le_two,gh,h2,?_⟩,?_⟩
 ·rw[h5]; have:(L-G.θ*Hf L G.θ (lam•X i))^2≤1:=by rw[sq_le_one_iff_abs_le_one]; exact hχ
  nlinarith[sq_nonneg (L-G.θ*Hf L G.θ (lam•X i))]
 ·set m:=lam^2/(G.θ^2*FV.nq (lam•X i))
  have:-(m*G.θ*(L-G.θ*Hf L G.θ (lam•X i))/2) = -(1/2)*(m*(G.θ*(L-G.θ*Hf L G.θ (lam•X i)))):=by ring
  rw[this]
  have a1:|m|≤2:=by rw[abs_le]; constructor<;>linarith
  have a2:|G.θ|≤1/2:=by rw[abs_of_pos G.hθ]; linarith
  exact(bmul (show |-(1/2:ℝ)|≤1/2 by norm_num) (bmul a1 (bmul a2 hχ))).trans (by norm_num)
theorem At.zet_pack:∃g l,HasGL (fun Y=>G.zet L (lam•Y i)) X g l∧ip g g≤(G.NN w (lam•X i))^2 ∧
  |l-G.qs lam w (lam•X i) (Hf L G.θ (lam•X i))|≤G.NN w (lam•X i)∧0≤G.zet L (lam•X i)∧G.zet L (lam•X i)≤G.NN w (lam•X i):=by
 obtain⟨gv,F⟩:=A.fam
 obtain⟨lH,hH,hl⟩:=A.hH hχ
 have r:=G.rr_bd (Hf L G.θ (lam•X i)); have r':=G.rr1_bd (Hf L G.θ (lam•X i))
 have a0:=G.ha
 obtain⟨g,l,h1,h2,h3,h4,h5⟩:=zeta_pack F G.R0 (by have:=G.R1; linarith) (a2:=G.a^2) (by positivity) G.c_bd.1 G.c_bd.2 (α:=fun p=>G.al (G.pm w p)) (fun p=>by have:=G.al_bd (G.pm w p); constructor<;>linarith) hH hl (r:=G.rr) G.rr_d1 G.rr_d2 G.rr_ct.2.2
  ⟨by linarith,by linarith⟩ r'.1 r'.2.1
 have e:=Geo.zet_ev (L:=L) (X:=X) A.hw
 have e0:=e.self_of_nhds
 refine⟨g,l,h1.congr (e.mono fun _ h=>h.symm),h2,h3,?_,?_⟩
 ·rw[e0]; exact h4
 ·rw[e0]; exact h5
omit hχ in
theorem At.cor_pack:∃l,LB (fun Y=>G.cor (lam•Y i)) X δ l∧l≤-G.NN w (lam•X i)+δ∧G.cor (lam•X i)≤0∧|G.cor (lam•X i)|≤δ:=by
 obtain⟨gv,F⟩:=A.fam
 have a0:=G.ha; have k1:=G.K1; have R0:=G.R0; have r2:=G.r2; have r1:=G.r1
 obtain⟨l,h1,h2,h3,h4⟩:=FV.corr_pack F G.R0 (by have:=G.R1; linarith) (a2:=G.a^2) (by positivity)
 have e:=Geo.cor_ev (G:=G) (X:=X) A.hw
 have e0:=e.self_of_nhds
 have S0:0≤∑p∈Bx G.K,(if G.dd w (lam•X i) p/G.R^2<1 then(1:ℝ) else 0):=Finset.sum_nonneg fun p _=>by split_ifs<;>norm_num
 have S1:∑p∈Bx G.K,(if G.dd w (lam•X i) p/G.R^2<1 then(1:ℝ) else 0)≤49*G.K^2:=by
  refine(Finset.sum_le_card_nsmul _ _ 1 fun p _=>by split_ifs<;>norm_num).trans ?_
  rw[nsmul_eq_mul,mul_one]; exact Bx_card (by have:=G.hK; omega)
 set S:=∑p∈Bx G.K,(if G.dd w (lam•X i) p/G.R^2<1 then(1:ℝ) else 0)
 have T:G.a^2*S≤G.a^2*(49*G.K^2):=by gcongr
 have T':(G.K:ℝ)^2*G.a^2≤G.K^3*G.a^2:=by gcongr<;>linarith
 have T0:0≤G.a^2*S:=by positivity
 have T1:1792*(G.a^2*S)/G.R≤δ:=by
  rw[div_le_iff₀ R0]; have:1792*(G.a^2*(49*G.K^2))=87808*(G.K*G.a)*G.R:=by unfold Geo.R; ring
  have:=mul_le_mul_of_nonneg_right r1 R0.le
  have:0≤(G.K*G.a)*G.R:=by positivity
  linarith
 refine⟨l,?_,?_,?_,?_⟩
 ·obtain⟨b,g,c,d⟩:=h1
  have:640*(G.a^2*S)≤δ:=by linarith
  exact⟨G.δ0.le,g,c.congr (e.mono fun _ h=>h.symm),d.trans (pow_le_pow_left₀ b this 2)⟩
 ·unfold Geo.NN; linarith
 ·rw[e0]; exact h3
 ·rw[e0,abs_le]; constructor
  ·linarith
  ·linarith[G.δ0]
omit hχ in
lemma At.dis_val:(∀p∈Bx G.K,G.dis L (lam•X i)≤(Real.sqrt (G.dd w (lam•X i) p)-G.rad (G.pm w p) (Hf L G.θ (lam•X i)))^2)∧0≤G.dis L (lam•X i)∧G.dis L (lam•X i)≤G.a^2/48 ∧
  ((∀p∈Bx G.K,G.rad (G.pm w p) (Hf L G.θ (lam•X i))≠Real.sqrt (G.dd w (lam•X i) p))→ 0<G.dis L (lam•X i)):=by
 obtain⟨p0,h0,far⟩:=A.nearest
 have a0:=G.ha
 have e0:=(Geo.dis_ev (G:=G) (L:=L) (X:=X) A.hw).self_of_nhds
 have f:∀p∈Bx G.K,p≠p0→ G.a^2/16≤(Real.sqrt (G.dd w (lam•X i) p)-G.rad (G.pm w p) (Hf L G.θ (lam•X i)))^2:=fun p hp hn=>by have:=far p hp hn; have:=(G.rad_bd (G.pm w p) (Hf L G.θ (lam•X i))).1; nlinarith
 have s:∑p∈Bx G.K,ka G.a (Real.sqrt (G.dd w (lam•X i) p)-G.rad (G.pm w p) (Hf L G.θ (lam•X i)))=ka G.a (Real.sqrt (G.dd w (lam•X i) p0)-G.rad (G.pm w p0) (Hf L G.θ (lam•X i))):=
  Finset.sum_eq_single_of_mem p0 h0 fun p hp hn=>ka_far a0 (f p hp hn)
 rw[e0,s]
 set t:=Real.sqrt (G.dd w (lam•X i) p0)-G.rad (G.pm w p0) (Hf L G.θ (lam•X i)) with ht
 have u0:0≤16/G.a^2*t^2:=by positivity
 have W1:max (1-16/G.a^2*t^2) 0≤1:=max_le (by linarith) zero_le_one
 have W0:0≤ max (1-16/G.a^2*t^2) 0:=le_max_right _ _
 have W2:1-16/G.a^2*t^2≤ max (1-16/G.a^2*t^2) 0:=le_max_left _ _
 set W:=max (1-16/G.a^2*t^2) 0 with hW
 have k:ka G.a t=W^3:=rfl
 have W3:1-W^3≤3*(1-W):=by nlinarith[mul_nonneg W0 (sub_nonneg.2 W1),mul_nonneg (mul_nonneg W0 W0) (sub_nonneg.2 W1),sq_nonneg (1-W)]
 have W4:W^3≤W:=by nlinarith[mul_nonneg W0 (sub_nonneg.2 W1),mul_nonneg (mul_nonneg W0 W0) (sub_nonneg.2 W1)]
 have b:G.a^2/48*(1-W^3)≤ t^2:=by
  have:G.a^2/48*(1-W^3)≤G.a^2/48*(3*(16/G.a^2*t^2)):=by gcongr; linarith
  have e:G.a^2/48*(3*(16/G.a^2*t^2))=t^2:=by field_simp; norm_num
  linarith
 have b2:G.a^2/48*(1-W^3)≤G.a^2/48:=by
  have:0≤W^3:=by positivity
  nlinarith[sq_nonneg G.a]
 rw[k]
 refine⟨fun p hp=>?_,mul_nonneg (by positivity) (by linarith),b2,fun hn=>mul_pos (by positivity) ?_⟩
 ·by_cases hpp:p=p0
  ·rw[hpp]; exact b
  ·have:=f p hp hpp; nlinarith[sq_nonneg G.a]
 ·have t0:t≠0:=fun h=>hn p0 h0 (by linarith)
  have:0<16/G.a^2*t^2:=by positivity
  have:W<1:=by rw[hW,max_lt_iff]; constructor<;>linarith
  linarith
theorem At.dis_pack:∃g l,HasGL (fun Y=>G.dis L (lam•Y i)) X g l∧ip g g≤41/10*G.dis L (lam•X i)∧|l|≤20∧(23/25≤ l∨G.a^2/2000≤G.dis L (lam•X i)):=by
 obtain⟨gv,F⟩:=A.fam
 obtain⟨lH,hH,hl⟩:=A.hH hχ
 obtain⟨p0,h0,far⟩:=A.nearest
 have a0:=G.ha; have a1:G.a≤1/10:=by have:=G.aR; have:=G.R1; linarith
 have d1:=G.d1
 have bd:=fun p=>G.rad_bd (G.pm w p) (Hf L G.θ (lam•X i))
 obtain⟨g,l,h1,h2,h3,h4,h5,h6,h7⟩:=dist_pack F a0 (by linarith) (η:=G.a/10^5) (by positivity) (by linarith) (fun p hp=>(A.mu_bd hp).trans (by linarith)) h0 hH hl (ϱ:=fun p=>G.rad (G.pm w p)) (ϱ1:=fun p=>G.rad1 (G.pm w p)) (ϱ2:=fun p=>G.rad2 (G.pm w p))
  (fun p t=>G.rad_d1 _ t) (fun p t=>G.rad_d2 _ t) (fun p=>G.rad_ct _) (fun p=>(G.rad_pos _ _).le) (fun p=>(bd p).2.1) (fun p=>(bd p).2.2) (A.out _ _) (fun p hp hn=>by
   have:=far p hp hn; have:=(bd p).1
   show G.a^2/16≤(Real.sqrt (G.dd w (lam•X i) p)-G.rad (G.pm w p) (Hf L G.θ (lam•X i)))^2
   nlinarith)
 have e:=Geo.dis_ev (G:=G) (L:=L) (X:=X) A.hw
 have e0:=e.self_of_nhds
 exact⟨g,l,h1.congr (e.mono fun _ h=>h.symm),by rw[e0]; exact h5,h6,by rw[e0]; exact h7⟩
end
end FV
end
section
namespace FV
structure Lift (P:Par) where
 η:ℝ
 a0:ℝ
 c4:ℝ
 δ:ℝ
 s0:ℝ
 C1:ℝ
 Cn:ℝ
 Cp:ℝ
 η0:0<η
 η1:η≤1
 a00:0<a0
 a01:a0≤1
 c40:0<c4
 c41:c4≤1/10000
 d1:δ≤1/10^14
 es0:s0=a0/100
 eC1:C1=13*10^7
 eCn:Cn=20*(6*10^7+1+C1)
 eCp:Cp=(10^7)^2+2*10^7+3*10^7*s0+22*10^7*C1
 c4':18*s0+3*δ*10^7+Cn*δ+Cp*(3*δ+6*δ*10^7)≤ a0/2
 c5:δ/100*10^7+3*Cp*δ≤ s0/5
 psi:∀{κ θ:ℝ} {S H:Fin 3→ Cf→ℝ} {X:Cf} {gs gh:Fin 3→ Cf} {m q:Fin 3→ℝ},κ≤δ→ Cfg P κ θ S H X gs gh m q→(∀i,|θ*H i X|≤P.L/2) →
  ∃g l,HasGL (fun Y=>P.Psi η c4 θ (fun i=>S i Y) (fun i=>H i Y)) X g l ∧
   l +∑i,q i*(Av i (P.Psi η c4 θ) (fun i=>S i X) (fun i=>H i X)-P.Psi η c4 θ (fun i=>S i X) (fun i=>H i X))≤-(a0*QQ c4 (P.L-P.L/4) θ (fun i=>S i X) (fun i=>H i X))
variable{P:Par} (T:Lift P) (G:Geo P.ε T.δ)
noncomputable def Lift.S (X:Cf) (i:Fin 3):ℝ:=Sf G.θ (X i)
noncomputable def Lift.H (X:Cf) (i:Fin 3):ℝ:=Hf P.L G.θ (X i)
noncomputable def Lift.Q (X:Cf):ℝ:=QQ T.c4 (P.L-P.L/4) G.θ (T.S G X) (T.H G X)
noncomputable def Lift.HH (X:Cf):ℝ:=hq G.b (∑i,G.dis P.L (X i))
noncomputable def Lift.WA (X:Cf):ℝ:=Lf T.s0 T.C1 T.Cn T.Cp (P.Psi T.η T.c4 G.θ (T.S G X) (T.H G X)) (fun i=>P.DD T.η T.c4 G.θ i (T.S G X) (T.H G X))
 (fun i=>G.zet P.L (X i)) (fun i=>G.cor (X i)) (T.Q G X) (T.HH G X)
structure Good (X:Cf):Prop where
 z0:∀i,zc (X i)≠0
 sp:∀i j,|nq (X i)/nq (X j)-1|≤T.δ/10^4
 hh:∀i,|G.θ*Hf P.L G.θ (X i)|≤P.L/2
 out:∀i m k,G.rad m (Hf P.L G.θ (X i))≤Real.sqrt (d2 G.θ G.a m k (zc (X i)))
section
variable{T G} {X0:Cf} (g:Good T G X0)
include g
noncomputable def lamd (T:Lift P) (G:Geo P.ε T.δ) (X0:Cf):ℝ:=G.θ*Real.sqrt (nq (X0 0))
lemma Good.l0:0<lamd T G X0:=mul_pos G.hθ (Real.sqrt_pos.2 (nq_pos (g.z0 0)))
lemma Good.lX (i):lamd T G X0•((lamd T G X0)⁻¹•X0) i=X0 i:=by rw[Pi.smul_apply,smul_smul,mul_inv_cancel₀ g.l0.ne',one_smul]
lemma Good.m (i):(lamd T G X0)^2/(G.θ^2*nq (X0 i))=nq (X0 0)/nq (X0 i):=by
 have:=G.hθ; have:=nq_pos (g.z0 i)
 unfold lamd; rw[mul_pow,Real.sq_sqrt (nq_pos (g.z0 0)).le]; field_simp
lemma Good.at (i):∃w,At G (lamd T G X0) (X0 i) w (Hf P.L G.θ (X0 i)):=by
 have t:=G.hθ
 refine⟨Complex.log (zc (X0 i))/G.θ,⟨g.l0,?_,?_⟩,g.out i⟩
 ·rw[mul_div_cancel₀ _ (by exact_mod_cast t.ne'),Complex.exp_log (g.z0 i)]
 ·rw[g.m]; exact g.sp 0 i
lemma Good.chi (i):|P.L-G.θ*Hf P.L G.θ (X0 i)|≤1:=by
 have:=abs_le.1 (g.hh i); have:=P.L0; have:=P.L1
 rw[abs_le]; constructor<;>linarith
lemma Good.crd:∃gs gh,Crd P.L G.θ (fun i Y=>Sf G.θ (lamd T G X0•Y i)) (fun i Y=>Hf P.L G.θ (lamd T G X0•Y i)) ((lamd T G X0)⁻¹•X0) gs gh (fun i=>nq (X0 0)/nq (X0 i)):=by
 have hz:∀i,zc (lamd T G X0•((lamd T G X0)⁻¹•X0) i)≠0:=fun i=>by rw[g.lX]; exact g.z0 i
 choose gs gh h1 h2 h3 h4 h5 using fun i=>coordS (L:=P.L) (θ:=G.θ) G.hθ (hz i)
 have s1:=fun i k (hk:k≠i)=>(h1 i).slot (F:=fun x=>Sf G.θ (lamd T G X0•x)) hk
 have s2:=fun i k (hk:k≠i)=>(h2 i).slot (F:=fun x=>Hf P.L G.θ (lamd T G X0•x)) hk
 simp only[g.lX,g.m] at h2 h3 h4 h5
 exact⟨gs,gh,h1,fun i=>(h2 i).el (by simp only[g.lX]),h3,fun i=>by simp only[g.lX]; exact h4 i,fun i=>by simp only[g.lX]; exact h5 i,fun i j hij=>slot_orth hij (s1 i) (s1 j),fun i j hij=>slot_orth hij (s1 i) (s2 j),fun i j hij=>slot_orth hij (s2 i) (s2 j)⟩
lemma Good.bg (i):BG (fun Y=>Sf G.θ (lamd T G X0•Y i)) ((lamd T G X0)⁻¹•X0) 2∧BG (fun Y=>Hf P.L G.θ (lamd T G X0•Y i)) ((lamd T G X0)⁻¹•X0) 2:=by
 obtain⟨gs,gh,c⟩:=g.crd
 obtain⟨w,A⟩:=g.at i
 rw[←g.lX i] at A
 have χ:=g.chi i; rw[←g.lX i] at χ
 obtain⟨lH,h1,h2⟩:=A.hH χ
 refine⟨⟨0,⟨zero_le_two,_,c.hS i,?_⟩,by norm_num⟩,lH,h1,h2.trans (by norm_num)⟩
 rw[c.ss]; have:=abs_le.1 (g.sp 0 i); have:=T.d1; linarith
lemma Good.Q1:1≤T.Q G X0:=(QQ_ge _ _ _ _ _).1
lemma Good.dd (i):BG (fun Y=>P.DD T.η T.c4 G.θ i (fun i=>Sf G.θ (lamd T G X0•Y i)) (fun i=>Hf P.L G.θ (lamd T G X0•Y i))) ((lamd T G X0)⁻¹•X0) (10^7*T.Q G X0) ∧
  |P.DD T.η T.c4 G.θ i (T.S G X0) (T.H G X0)|≤10^7*T.Q G X0:=by
 have th:G.θ≤1/10:=by have:=G.th1; have:=T.d1; linarith
 have h:=DD_BG (P:=P) G.hθ.le th T.η0.le T.η1 T.c40 T.c41 (fun i=>(g.bg i).1) (fun i=>(g.bg i).2) (fun i=>by rw[g.lX]; exact g.hh i) i
 simp only[g.lX] at h
 exact h
theorem Good.interior (pos:0 <∑i,G.dis P.L (X0 i)):UL (T.WA G) X0 (-(((lamd T G X0)⁻¹)^2*(T.a0/2))):=by
 obtain⟨gs,gh,c⟩:=g.crd
 choose w A using g.at
 have A':∀i,At G (lamd T G X0) (lamd T G X0•((lamd T G X0)⁻¹•X0) i) (w i) (Hf P.L G.θ (lamd T G X0•((lamd T G X0)⁻¹•X0) i)):=fun i=>by rw[g.lX]; exact A i
 have χ:∀i,|P.L-G.θ*Hf P.L G.θ (lamd T G X0•((lamd T G X0)⁻¹•X0) i)|≤1:=fun i=>by rw[g.lX]; exact g.chi i
 have th:G.θ≤1/10:=by have:=G.th1; have:=T.d1; linarith
 have d0:=G.δ0; have d1:=T.d1
 choose gz lz z1 z2 z3 z4 z5 using fun i=>(A' i).zet_pack (χ i)
 choose lp p1 p2 p3 p4 using fun i=>(A' i).cor_pack
 choose gd ld e1 e2 e3 e4 using fun i=>(A' i).dis_pack (χ i)
 have e5:=fun i=>(A' i).dis_val (L:=P.L)
 have cfg:Cfg P T.δ G.θ (fun i Y=>Sf G.θ (lamd T G X0•Y i)) (fun i Y=>Hf P.L G.θ (lamd T G X0•Y i)) ((lamd T G X0)⁻¹•X0) gs gh (fun i=>nq (X0 0)/nq (X0 i))
   (fun i=>G.qs (lamd T G X0) (w i) (X0 i) (Hf P.L G.θ (X0 i))):=by
  refine⟨c,G.hθ.le,G.th1,fun i=>(g.sp 0 i).trans (by linarith),fun i=>?_⟩
  have:=(A i).q_est
  have e:=(A i).sf
  simp only[g.lX]; unfold FV.al; simp only; rw[e]; exact this
 obtain⟨gΨ,lΨ,h1,h2⟩:=T.psi le_rfl cfg fun i=>by rw[g.lX]; exact g.hh i
 simp only[g.lX] at h2
 have Qb:=QQ_BG (P:=P) (S:=fun i Y=>Sf G.θ (lamd T G X0•Y i)) (H:=fun i Y=>Hf P.L G.θ (lamd T G X0•Y i)) (X:=(lamd T G X0)⁻¹•X0) G.hθ.le th T.η0.le T.η1 T.c40 T.c41 (fun i=>(g.bg i).1) (fun i=>(g.bg i).2) (fun i=>by rw[g.lX]; exact g.hh i)
 simp only[g.lX] at Qb z2 z3 z4 z5 p2 p3 p4 e2 e4 e5
 have ca:10^7*G.a≤1/100:=by have:=G.aR; have:=G.R1; linarith
 obtain⟨AH,lH,t1,t2,t3⟩:=triple_pack (G:=fun i Y=>G.dis P.L (lamd T G X0•Y i)) (X:=(lamd T G X0)⁻¹•X0) (C:=10^7) (κ:=T.δ) G.ha G.hb (by norm_num) ca d0.le e1
  (fun i j hij=>slot_orth hij (fun k hk=>(e1 i).slot (F:=fun x=>G.dis P.L (lamd T G X0•x)) hk) (fun k hk=>(e1 j).slot (F:=fun x=>G.dis P.L (lamd T G X0•x)) hk))
  (fun i=>by rw[g.lX]; exact(e5 i).2.1) (fun i=>by rw[g.lX]; exact(e5 i).2.2.1) (fun i=>by rw[g.lX]; exact e2 i) e3 (fun i=>by rw[g.lX]; exact e4 i) (by simp only[g.lX]; exact pos) G.x3
 have key:=lift_interior (X:=(lamd T G X0)⁻¹•X0) (C:=10^7) (a0:=T.a0) (κ:=T.δ) (s2:=T.δ) (s0:=T.s0) (C1:=T.C1) (Cn:=T.Cn) (Cp:=T.Cp)
  (Ψ:=fun Y=>P.Psi T.η T.c4 G.θ (fun i=>Sf G.θ (lamd T G X0•Y i)) (fun i=>Hf P.L G.θ (lamd T G X0•Y i)))
  (Q:=fun Y=>QQ T.c4 (P.L-P.L/4) G.θ (fun i=>Sf G.θ (lamd T G X0•Y i)) (fun i=>Hf P.L G.θ (lamd T G X0•Y i)))
  (H:=fun Y=>hq G.b (∑i,G.dis P.L (lamd T G X0•Y i)))
  (D:=fun i Y=>P.DD T.η T.c4 G.θ i (fun i=>Sf G.θ (lamd T G X0•Y i)) (fun i=>Hf P.L G.θ (lamd T G X0•Y i)))
  (z:=fun i Y=>G.zet P.L (lamd T G X0•Y i)) (p:=fun i Y=>G.cor (lamd T G X0•Y i)) (gz:=gz) (lz:=lz) (N:=fun i=>G.NN (w i) (X0 i))
  (q:=fun i=>G.qs (lamd T G X0) (w i) (X0 i) (Hf P.L G.θ (X0 i))) (gΨ:=gΨ) (lΨ:=lΨ) (AH:=AH) (lH:=lH)
  (by norm_num) d0.le (by linarith) d0.le (by simp only[g.lX]; exact g.Q1) h1 (by simp only[g.lX]; exact h2)
  (fun i=>by have:=(g.dd i).1; simp only[g.lX]; exact this) (fun i=>by have:=(g.dd i).2; simp only[g.lX]; exact this) (by simp only[g.lX]; exact Qb)
  (fun i=>?_) z1 (fun i j hij=>slot_orth hij (fun k hk=>(z1 i).slot (F:=fun x=>G.zet P.L (lamd T G X0•x)) hk) (fun k hk=>(z1 j).slot (F:=fun x=>G.zet P.L (lamd T G X0•x)) hk))
  z2 (fun i=>?_) (fun i=>?_) (fun i=>⟨lp i,p1 i,p2 i⟩) (fun i=>by simp only[g.lX]; exact p4 i) t1 t2 t3 ?_ ?_ ?_ ?_ T.c4'
 ·obtain⟨gg,l,k1,k2⟩:=key
  have k3:=HasGL.dil (lam:=(lamd T G X0)⁻¹) (X:=X0) k1
  simp only[Pi.smul_apply,smul_smul,mul_inv_cancel₀ g.l0.ne',one_smul] at k3
  refine⟨_,_,k3,?_⟩
  rw[←mul_neg]; refine mul_le_mul_of_nonneg_left (k2.trans ?_) (by positivity)
  simp only[g.lX]
  have q1:=g.Q1; have:=T.a00
  have:T.a0/2*1≤T.a0/2*T.Q G X0:=mul_le_mul_of_nonneg_left q1 (by positivity)
  rw[mul_one] at this
  exact neg_le_neg this
 ·have q:=(A i).q_est
  have s0:=sg_pos (Hf P.L G.θ (X0 i)); have s1:=sg_lt (Hf P.L G.θ (X0 i))
  have a:=G.aR_bd (w i).re
  have b:|(1+sg (Hf P.L G.θ (X0 i)))*(1+P.ε*aR (w i).re)|≤2*2:=bmul (by rw[abs_le]; constructor<;>linarith) (by have:=abs_le.1 a; rw[abs_le]; constructor<;>linarith)
  have:=badd q b; rw[sub_add_cancel] at this; linarith
 ·have:=z3 i
  have n0:0≤G.NN (w i) (X0 i):=(z4 i).trans (z5 i)
  linarith
 ·simp only[g.lX]; refine⟨z4 i,?_,z5 i⟩
  have e:=(Geo.zet_ev (G:=G) (L:=P.L) (X:=(lamd T G X0)⁻¹•X0) (i:=i) (A' i).hw).self_of_nhds
  rw[g.lX] at e; rw[e]; have:=(A i).z_bd.2; linarith
 ·rw[T.es0]; have:=T.a00; positivity
 ·rw[T.eC1]; norm_num
 ·rw[T.eCn,T.eC1]; norm_num
 ·rw[T.eCp]
end
end FV
end
section
namespace FV
lemma Geo.on_box {ε δ:ℝ} {G:Geo ε δ} {lam:ℝ} {x:Pt} {w:ℂ} {h:ℝ} (A:At G lam x w h) {m k:ℤ} (on:Real.sqrt (d2 G.θ G.a m k (zc x))=G.rad m h) :
  ∃p∈Bx G.K,Real.sqrt (G.dd w x p)=G.rad (G.pm w p) h:=by
 have a0:=G.ha; have R0:=G.R0
 have b:=(G.rad_bd m h).1; have aR:=G.aR; have r0:=G.rad_pos m h
 have:=Real.sqrt_pos.1 (by rw[on]; exact r0)
 have e:d2 G.θ G.a m k (zc x)=G.rad m h^2:=by rw[←on,Real.sq_sqrt this.le]
 obtain⟨p,hp,n,h1,h2⟩:=in_box G.hθ a0 G.hK G.hM m k A.hw (by
  have:=G.w1; have:(0:ℝ)≤50/G.K:=by positivity
  have:=G.d1; have:=mul_pos G.hθ R0; unfold Geo.R at this; linarith) (by rw[e]; exact pow_le_pow_left₀ r0.le (by unfold Geo.R at *; linarith) 2)
 refine⟨p,hp,?_⟩
 unfold Geo.dd Geo.pm Geo.pk
 rw[←h1,←h2,d2_period G.hM]; exact on
variable{P:Par} {T:Lift P} {G:Geo P.ε T.δ} {X0:Cf}
def cpy (X:Cf) (i j:Fin 3):Cf:=Function.update X i (X j)
lemma cpy_val (X:Cf) (i j k:Fin 3):∃m,cpy X i j k=X m:=by
 by_cases h:k=i
 ·exact⟨j,by rw[h]; simp[cpy]⟩
 ·exact⟨k,by simp[cpy,h]⟩
lemma cpy_S (X:Cf) (i j):T.S G (cpy X i j)=cp (T.S G X) i j:=by
 funext k; unfold Lift.S cpy cp; by_cases h:k=i
 ·subst h; simp
 ·simp[h]
lemma cpy_H (X:Cf) (i j):T.H G (cpy X i j)=cp (T.H G X) i j:=by
 funext k; unfold Lift.H cpy cp; by_cases h:k=i
 ·subst h; simp
 ·simp[h]
lemma cpy_same (X:Cf) (i j):cpy X i j i=X j:=by simp[cpy]
lemma cpy_ne (X:Cf) (i j k) (h:k≠i):cpy X i j k=X k:=by simp[cpy,h]
lemma Good.copy (g:Good T G X0) (i j):Good T G (cpy X0 i j):=by
 refine⟨fun k=>?_,fun k l=>?_,fun k=>?_,fun k=>?_⟩
 ·obtain⟨m,e⟩:=cpy_val X0 i j k; rw[e]; exact g.z0 m
 ·obtain⟨m,e⟩:=cpy_val X0 i j k; obtain⟨n,f⟩:=cpy_val X0 i j l; rw[e,f]; exact g.sp m n
 ·obtain⟨m,e⟩:=cpy_val X0 i j k; rw[e]; exact g.hh m
 ·obtain⟨m,e⟩:=cpy_val X0 i j k; rw[e]; exact g.out m
lemma six {i j k:Fin 3} (hij:i≠j) (hik:i≠k) (hjk:j≠k):(i=0∧j=1∧k=2)∨(i=0∧j=2∧k=1)∨(i=1∧j=0∧k=2)∨(i=1∧j=2∧k=0)∨(i=2∧j=0∧k=1)∨(i=2∧j=1∧k=0):=by revert i j k; decide
lemma jump_perm {i j k:Fin 3} (hij:i≠j) (hik:i≠k) (hjk:j≠k) (f:Fin 3→ℝ):f 0+f 1+f 2=f i+f j+f k:=by rcases six hij hik hjk with⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩<;>ring
section
variable(g:Good T G X0)
include g
lemma Good.one (i):0≤G.zet P.L (X0 i)∧G.zet P.L (X0 i)≤1+T.δ/100∧|G.cor (X0 i)|≤T.δ∧G.cor (X0 i)≤0∧0≤G.dis P.L (X0 i) ∧
  (2/5≤G.zet P.L (X0 i)→ G.dis P.L (X0 i)≤G.b^4) ∧
  ((∃m k,Real.sqrt (d2 G.θ G.a m k (zc (X0 i)))=G.rad m (Hf P.L G.θ (X0 i)))→|G.zet P.L (X0 i)-1|≤T.δ/100∧G.dis P.L (X0 i)=0) ∧
  ((∀m k,G.rad m (Hf P.L G.θ (X0 i))<Real.sqrt (d2 G.θ G.a m k (zc (X0 i))))→ 0<G.dis P.L (X0 i)):=by
 obtain⟨w,A⟩:=g.at i
 have A':At G (lamd T G X0) (lamd T G X0•((lamd T G X0)⁻¹•X0) i) w (Hf P.L G.θ (lamd T G X0•((lamd T G X0)⁻¹•X0) i)):=by rw[g.lX]; exact A
 have e:=(Geo.zet_ev (G:=G) (L:=P.L) (X:=(lamd T G X0)⁻¹•X0) (i:=i) A'.hw).self_of_nhds
 obtain⟨-,-,-,c1,c2⟩:=A'.cor_pack
 obtain⟨d1,d2,-,d3⟩:=A'.dis_val (L:=P.L)
 rw[g.lX] at e c1 c2 d2 d3; simp only[g.lX] at d1
 rw[e]
 refine⟨A.z_bd.1,A.z_bd.2,c2,c1,d2,fun h=>?_,fun⟨m,k,on⟩=>?_,fun h=>d3 fun p _=>(h _ _).ne⟩
 ·obtain⟨p,hp,hl⟩:=A.z_close h
  refine(d1 p hp).trans ?_
  have o:G.rad (G.pm w p) (Hf P.L G.θ (X0 i))≤Real.sqrt (G.dd w (X0 i) p):=A.out (G.pm w p) (G.pk w p); have:=G.rad_pos (G.pm w p) (Hf P.L G.θ (X0 i))
  have e:G.b^4=(G.b^2)^2:=by ring
  rw[e]; refine pow_le_pow_left₀ (sub_nonneg.2 o) ?_ 2; linarith
 ·obtain⟨p,hp,h⟩:=Geo.on_box A on
  refine⟨A.z_on hp h,le_antisymm ((d1 p hp).trans ?_) d2⟩
  rw[h,sub_self]; norm_num
end
end FV
end
section
namespace FV
lemma exists_GL {f:Cf→ℝ} {X:Cf} (h:ContDiffAt ℝ 2 f X):∃g l,HasGL f X g l:=by
 refine⟨fun i=>WithLp.toLp 2 fun c=>fderiv ℝ f X (eb (i,c)),_,h,fun v=>?_,rfl⟩
 have e:v =∑p:Fin 3×Fin 3,v p.1 p.2•eb p:=by
  funext i; ext c
  simp only[Finset.sum_apply,Pi.smul_apply,eb,Fintype.sum_prod_type]
  rw[Finset.sum_eq_single i]
  ·simp[Pi.single_eq_same,EuclideanSpace.single_apply,Pi.single_apply]
  ·intro j _ hj; simp[Pi.single_eq_of_ne hj.symm]
  ·simp
 conv_lhs=>rw[e,map_sum]
 rw[ip_sum]
 exact Finset.sum_congr rfl fun p _=>by rw[map_smul,smul_eq_mul,mul_comm]
lemma min_dir {f:ℝ→ℝ} (h:ContDiffAt ℝ 2 f 0) (hm:IsLocalMin f 0):0≤ deriv (deriv f) 0:=by
 by_contra hc; push Not at hc
 have d0:deriv f 0=0:=hm.deriv_eq_zero
 have hM:=isLocalMax_of_deriv_deriv_neg hc d0 h.continuousAt
 have:f =ᶠ[nhds 0] fun _=>f 0:=by filter_upwards[hm,hM] with x h1 h2; exact le_antisymm h2 h1
 have h2:deriv f =ᶠ[nhds 0] fun _=>0:=by have:=this.deriv; simpa using this
 rw[h2.deriv_eq] at hc; simp at hc
lemma HasGL.min {f:Cf→ℝ} {X g l} (h:HasGL f X g l) (h0:f X=0) (hp:∀ᶠ Y in nhds X,0≤ f Y):0≤ l:=by
 rw[←h.lp]
 refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _=>?_)
 set γ:ℝ→ Cf:=fun t=>X+t•eb p with hγ
 have g0:γ 0=X:=by simp[hγ]
 have dγ:∀t,HasDerivAt γ (eb p) t:=fun t=>by have:=((hasDerivAt_id t).smul_const (eb p)).const_add X; rw[one_smul] at this; exact this
 have cγ:ContDiff ℝ 2 γ:=contDiff_const.add (contDiff_id.smul contDiff_const)
 have tγ:Filter.Tendsto γ (nhds 0) (nhds X):=by have:=cγ.continuous.tendsto 0; rwa [g0] at this
 have cf:ContDiffAt ℝ 2 (f∘γ) 0:=ContDiffAt.comp 0 (by rw[g0]; exact h.cd) cγ.contDiffAt
 have hm:IsLocalMin (f∘γ) 0:=by
  filter_upwards[tγ.eventually hp] with t ht
  show f (γ 0)≤ f (γ t); rw[g0,h0]; exact ht
 have e1:deriv (f∘γ) =ᶠ[nhds 0] fun t=>fderiv ℝ f (γ t) (eb p):=by
  filter_upwards[tγ.eventually (cd_ev h.cd)] with t ht
  exact(ht.hasFDerivAt.comp_hasDerivAt t (dγ t)).deriv
 have:=min_dir cf hm
 rw[e1.deriv_eq] at this
 have hd:HasDerivAt (fun t=>fderiv ℝ f (γ t) (eb p)) (fderiv ℝ (fun Y=>fderiv ℝ f Y (eb p)) X (eb p)) 0:=by
  have k:=(cd1 h.cd (eb p)).hasFDerivAt
  rw[←g0] at k
  have:=k.comp_hasDerivAt 0 (dγ 0)
  rw[g0] at this; exact this
 rwa [hd.deriv] at this
lemma HasGL.exp {u:Cf→ℝ} {X g l} (h:HasGL u X g l):HasGL (fun Y=>Real.exp (u Y)) X (Real.exp (u X)•g) (Real.exp (u X)*(l+1/2*ip g g)):=
 (h.un' (φ:=Real.exp) (φ1:=Real.exp) (φ2:=Real.exp) Real.hasDerivAt_exp Real.hasDerivAt_exp Real.continuous_exp).el (by ring)
end FV
end
section
namespace FV
def Sb (f:Cf→ℝ) (X:Cf) (r η:ℝ):Prop:=∃g l,HasGL f X g l∧r+η*ip g g≤ l
lemma Sb.mono {f X r r' η η'} (h:Sb f X r η) (e:r'≤ r) (e':η'≤η):Sb f X r' η':=by
 obtain⟨g,l,h1,h2⟩:=h
 exact⟨g,l,h1,le_trans (add_le_add e (mul_le_mul_of_nonneg_right e' (ip_self_nonneg g))) h2⟩
lemma Sb.congr {f f':Cf→ℝ} {X r η} (h:Sb f X r η) (e:f =ᶠ[nhds X] f'):Sb f' X r η:=by obtain⟨g,l,h1,h2⟩:=h; exact⟨g,l,h1.congr e,h2⟩
lemma ip_add_self (a b:Cf):ip (a+b) (a+b)=ip a a+2*ip a b+ip b b:=by rw[ip_add_left,ip_add_right,ip_add_right,ip_comm b a]; ring
lemma ip_two (a b:Cf):ip (a+b) (a+b)≤2*ip a a+2*ip b b:=by
 have h:=ip_self_nonneg (a+(-1:ℝ)•b)
 rw[ip_add_self,ip_smul_right,ip_smul_left,ip_smul_right] at h
 rw[ip_add_self]; linarith
lemma Sb.add {f k X a b η} (h:Sb f X a η) (h':Sb k X b η) (h0:0≤η):Sb (fun Y=>f Y+k Y) X (a+b) (η/2):=by
 obtain⟨g,l,h1,h2⟩:=h; obtain⟨g',l',h1',h2'⟩:=h'
 refine⟨_,_,h1.add h1',?_⟩
 have:=mul_le_mul_of_nonneg_left (ip_two g g') h0; linarith
lemma Sb.cmul {f X a η} (h:Sb f X a η) {c:ℝ} (hc:0<c):Sb (fun Y=>c*f Y) X (c*a) (η/c):=by
 obtain⟨g,l,h1,h2⟩:=h
 refine⟨_,_,h1.cmul c,?_⟩
 rw[ip_smul_left,ip_smul_right]
 have:c*a+η/c*(c*(c*ip g g))=c*(a+η*ip g g):=by field_simp
 rw[this]; exact mul_le_mul_of_nonneg_left h2 hc.le
lemma Sb.of_pos {f:Cf→ℝ} {X r η} (hc:ContDiffAt ℝ 2 f X) (hp:∀ᶠ Y in nhds X,0≤ f Y) (h:0<f X→ Sb f X (f X*r) η):Sb f X (f X*r) η:=by
 rcases(hp.self_of_nhds).eq_or_lt with h0 | h0
 ·obtain⟨g,l,h1⟩:=exists_GL hc
  refine⟨g,l,h1,?_⟩
  have hm:IsLocalMin f X:=by filter_upwards[hp] with Y hY; rw[←h0]; exact hY
  have g0:ip g g=0:=by rw[←h1.gr,hm.fderiv_eq_zero]; rfl
  rw[←h0,zero_mul,g0,mul_zero,add_zero]; exact h1.min h0.symm hp
 ·exact h h0
noncomputable def nn (x:Pt):ℝ:=(x 0)^2+(x 1)^2+(x 2)^2
noncomputable def er (X:Cf) (i:Fin 3):Cf:=X i 0•eb (i,0)+X i 1•eb (i,1)+X i 2•eb (i,2)
lemma ip_eb2 (p q:Fin 3×Fin 3):ip (eb p) (eb q)=if p=q then 1 else 0:=by
 rw[ip_eb]; unfold eb
 by_cases h:p.1=q.1
 ·rw[h,Pi.single_eq_same]; simp only[EuclideanSpace.single_apply,Prod.ext_iff,h,true_and,eq_comm]
 ·rw[Pi.single_eq_of_ne (Ne.symm h)]; rw[if_neg fun e=>h (by rw[e])]; rfl
lemma er_ip (X:Cf) (i j:Fin 3):ip (er X i) (er X j)=if i=j then nn (X i) else 0:=by
 unfold er; simp only[ip_add_left,ip_add_right,ip_smul_left,ip_smul_right,ip_eb2,Prod.mk.injEq]
 by_cases h:i=j
 ·subst h; simp[nn]; ring
 ·simp[h]
lemma er_slot (X:Cf) (i:Fin 3) {k:Fin 3} (hk:k≠i):er X i k=0:=by unfold er eb; simp[Pi.single_eq_of_ne hk]
lemma nn_GL (i:Fin 3) (X:Cf):HasGL (fun Y=>nn (Y i)) X ((2:ℝ)•er X i) 3:=by
 have sq:∀c:Fin 3,HasGL (fun Y=>(Y i c)^2) X ((2*X i c)•eb (i,c)) 1:=fun c=>by
  refine((HasGL.coord i c X).un' (φ:=fun t=>t^2) (φ1:=fun t=>2*t) (φ2:=fun _=>2) (fun t=>?_) (fun t=>?_) continuous_const).el ?_
  ·simpa using hasDerivAt_pow 2 t
  ·simpa using(hasDerivAt_id t).const_mul (2:ℝ)
  ·rw[ip_ebb,if_pos rfl]; norm_num
 have h:=((sq 0).add (sq 1)).add (sq 2)
 have e:(2*X i 0)•eb (i,0)+(2*X i 1)•eb (i,1)+(2*X i 2)•eb (i,2)=(2:ℝ)•er X i:=by unfold er; simp only[smul_add,smul_smul]
 rw[e] at h; exact h.el (by norm_num)
structure Sl (X:Cf) (i:Fin 3) (g:Cf):Prop where
 s:∀k,k≠i→ g k=0
 r:ip g (er X i)=0
lemma Sl.smul {X i g} (h:Sl X i g) (c:ℝ):Sl X i (c•g):=⟨fun k hk=>by rw[Pi.smul_apply,h.s k hk,smul_zero],by rw[ip_smul_left,h.r,mul_zero]⟩
lemma Sl.add {X i g g'} (h:Sl X i g) (h':Sl X i g'):Sl X i (g+g'):=⟨fun k hk=>by rw[Pi.add_apply,h.s k hk,h'.s k hk,zero_add],by rw[ip_add_left,h.r,h'.r,zero_add]⟩
lemma Sl.er {X i g} (h:Sl X i g) (v:Fin 3→ℝ):ip g (∑k,v k•er X k)=0:=by
 rw[ip_sum_right]; refine Finset.sum_eq_zero fun k _=>?_
 rw[ip_smul_right]
 by_cases e:k=i
 ·rw[e,h.r,mul_zero]
 ·rw[slot_orth (Ne.symm e) h.s fun j hj=>er_slot X k hj,mul_zero]
lemma lower_sq (a e:Cf):28/31*ip a a-28/3*ip e e≤ ip (a+e) (a+e):=by
 have h:=ip_self_nonneg ((3:ℝ)•a+(31:ℝ)•e)
 rw[ip_add_self] at h; simp only[ip_smul_left,ip_smul_right] at h
 rw[ip_add_self]; linarith
theorem prod_rate {T:Cf→ℝ} {X:Cf} {u:Fin 3→ Cf→ℝ} {a:Fin 3→ Cf} {la ρ:Fin 3→ℝ} {k w:Cf→ℝ} {v:Fin 3→ℝ} {lc ρc:ℝ} {gE:Cf} {lE e:ℝ}
  (hu:∀i,HasGL (u i) X (a i) (la i)) (sl:∀i,Sl X i (a i)) (ru:∀i,ρ i≤ la i+7/16*ip (a i) (a i))
  (hk:HasGL k X (∑i,v i•er X i) lc) (rk:ρc≤ lc+7/16*ip (∑i,v i•er X i) (∑i,v i•er X i))
  (hw:HasGL w X gE lE) (w1:ip gE gE≤ e) (w2:|lE|≤ e)
  (hT:∀ᶠ Y in nhds X,T Y=Real.exp (∑i,u i Y+k Y+w Y)) (T1:T X≤1) :
  Sb T X (T X*(∑i,ρ i+ρc-6*e)) (1/64):=by
 have hs:=((HasGL.sum Finset.univ fun i _=>hu i).add hk).add hw
 have T0:0<T X:=by rw[hT.self_of_nhds]; exact Real.exp_pos _
 have hh:=hs.exp.congr (hT.mono fun _ h=>h.symm)
 rw[←hT.self_of_nhds] at hh
 refine⟨_,_,hh,?_⟩
 set V:=∑i,v i•er X i with hV
 set G0:=∑i,a i+V with hG0
 have o:ip G0 G0 =∑i,ip (a i) (a i)+ip V V:=by
  have c:ip (∑i,a i) V=0:=by rw[ip_sum_left]; exact Finset.sum_eq_zero fun i _=>(sl i).er v
  have d:ip (∑i,a i) (∑i,a i) =∑i,ip (a i) (a i):=by
   rw[ip_sum_left]; refine Finset.sum_congr rfl fun i _=>?_
   rw[ip_sum_right,Finset.sum_eq_single i]
   ·intro j _ hj; exact slot_orth hj.symm (sl i).s (sl j).s
   ·simp
  rw[hG0,ip_add_self,c,d]; ring
 have h1:=lower_sq G0 gE
 set S:=ip (G0+gE) (G0+gE)
 have S0:0≤S:=ip_self_nonneg _
 have key:∑i,ρ i+ρc-6*e+1/64*S≤∑i,la i+lc+lE+1/2*S:=by
  have r:=Finset.sum_le_sum fun i (_:i∈Finset.univ)=>ru i
  rw[Finset.sum_add_distrib,←Finset.mul_sum] at r
  have:=(abs_le.1 w2).1
  have e0:0≤ e:=(abs_nonneg _).trans w2
  rw[o] at h1; linarith
 rw[ip_smul_left,ip_smul_right]
 have k2:=mul_le_mul_of_nonneg_left key T0.le
 have k3:T X*(T X*S)≤T X*S:=mul_le_mul_of_nonneg_left (mul_le_of_le_one_left S0 T1) T0.le
 linarith
end FV
end
section
namespace FV
noncomputable def N1 (Y:Cf):ℝ:=∑i,nn (Y i)
noncomputable def Pm (m:Fin 3→ℝ) (Y:Cf):ℝ:=∑i,m i*(nn (Y i))⁻¹
noncomputable def cut (ε:ℝ) (m:Fin 3→ℝ) (Y:Cf):ℝ:=(max (1-ε*(Pm m Y*N1 Y)) 0)^3
lemma inv_Rf:Rf (fun v:ℝ=>v⁻¹) (fun v=>-(v^2)⁻¹) (fun v=>2*(v^3)⁻¹):=by
 refine⟨fun v hv=>hasDerivAt_inv hv.ne',fun v hv=>?_,fun v hv=>?_⟩
 ·refine((((hasDerivAt_pow 2 v).inv (by positivity))).neg).congr_deriv ?_
  field_simp; norm_num; ring
 ·exact continuousAt_const.mul ((continuousAt_id.pow 3).inv₀ (by show v^3≠0; positivity))
lemma log_Rf:Rf Real.log (fun x=>x⁻¹) (fun x=>-(x^2)⁻¹):=⟨fun u hu=>Real.hasDerivAt_log hu.ne',fun u hu=>hasDerivAt_inv hu.ne',fun u hu=>((continuousAt_id.pow 2).inv₀ (by show u^2≠0; positivity)).neg⟩
lemma nni_GL {X:Cf} {i:Fin 3} (h:0<nn (X i)):HasGL (fun Y=>(nn (Y i))⁻¹) X ((-(2*((nn (X i))^2)⁻¹))•er X i) ((nn (X i))^2)⁻¹:=by
 have k:=(nn_GL i X).rf inv_Rf h
 rw[smul_smul] at k
 rw[show -(2*((nn (X i))^2)⁻¹) = -(nn (X i)^2)⁻¹*2 by ring]
 refine k.el ?_
 rw[ip_smul_left,ip_smul_right,er_ip,if_pos rfl]; field_simp; norm_num
lemma er_comb (X:Cf) (a b:Fin 3→ℝ):ip (∑i,a i•er X i) (∑i,b i•er X i) =∑i,a i*b i*nn (X i):=by
 rw[ip_sum_left]; refine Finset.sum_congr rfl fun i _=>?_
 rw[ip_sum_right,Finset.sum_eq_single i]
 ·rw[ip_smul_left,ip_smul_right,er_ip,if_pos rfl]; ring
 ·intro j _ hj; rw[ip_smul_left,ip_smul_right,er_ip,if_neg hj.symm]; ring
 ·simp
variable{X:Cf} (hn:∀i,0<nn (X i)) {m:Fin 3→ℝ} (hm:∀i,m i=0∨m i=1)
include hn
lemma Q_GL (m:Fin 3→ℝ):HasGL (fun Y=>Pm m Y*N1 Y) X (∑i,(2*Pm m X-2*N1 X*(m i*((nn (X i))^2)⁻¹))•er X i) (5*Pm m X+N1 X *∑i,m i*((nn (X i))^2)⁻¹):=by
 have h1:HasGL (Pm m) X (∑i,(-(2*(m i*((nn (X i))^2)⁻¹)))•er X i) (∑i,m i*((nn (X i))^2)⁻¹):=by
  have:=HasGL.sum Finset.univ fun i _=>(nni_GL (hn i)).cmul (m i)
  simp only[smul_smul] at this
  have e:∀i,m i * -(2*((nn (X i))^2)⁻¹) = -(2*(m i*((nn (X i))^2)⁻¹)):=fun i=>by ring
  simp only[e] at this; exact this
 have h2:HasGL N1 X (∑i,(2:ℝ)•er X i) 9:=(HasGL.sum Finset.univ fun i _=>nn_GL i X).el (by norm_num)
 have h3:=h1.mul h2
 have eg:Pm m X•(∑i,(2:ℝ)•er X i)+N1 X•(∑i,(-(2*(m i*((nn (X i))^2)⁻¹)))•er X i) =∑i,(2*Pm m X-2*N1 X*(m i*((nn (X i))^2)⁻¹))•er X i:=by
  rw[Finset.smul_sum,Finset.smul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _=>?_
  rw[smul_smul,smul_smul,←add_smul]; congr 1; ring
 rw[eg] at h3
 refine h3.el ?_
 rw[er_comb]
 have:∑i,-(2*(m i*((nn (X i))^2)⁻¹))*2*nn (X i) = -4*Pm m X:=by
  unfold Pm; rw[Finset.mul_sum]; refine Finset.sum_congr rfl fun i _=>?_
  have:=hn i; field_simp; ring
 rw[this]; ring
lemma N1_pos:0<N1 X:=Finset.sum_pos (fun i _=>hn i) Finset.univ_nonempty
include hm
lemma Pm_nonneg:0≤Pm m X:=Finset.sum_nonneg fun i _=>by
 have:=hn i; rcases hm i with h | h<;>rw[h]
 ·simp
 ·positivity
lemma Pm_ge {i:Fin 3} (hi:m i=1):(nn (X i))⁻¹≤Pm m X:=by
 have:m i*(nn (X i))⁻¹≤Pm m X:=Finset.single_le_sum (f:=fun i=>m i*(nn (X i))⁻¹) (fun j _=>by
  have:=hn j; rcases hm j with h | h<;>simp only[h]
  ·simp
  ·positivity) (Finset.mem_univ i)
 rwa [hi,one_mul] at this
lemma grad_big (hQ:18≤Pm m X*N1 X):(Pm m X*N1 X)^2*Pm m X/27≤∑i,(2*Pm m X-2*N1 X*(m i*((nn (X i))^2)⁻¹))^2*nn (X i):=by
 have P0:=Pm_nonneg hn hm; have N0:=N1_pos hn
 obtain⟨i,hi,hmin⟩:=Finset.exists_max_image Finset.univ (fun i=>m i*(nn (X i))⁻¹) Finset.univ_nonempty
 have P3:Pm m X≤3*(m i*(nn (X i))⁻¹):=by
  have:=Finset.sum_le_sum fun j (_:j∈Finset.univ)=>hmin j (Finset.mem_univ j)
  simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at this
  exact this.trans (by norm_num)
 have mi:m i=1:=(hm i).resolve_left fun h=>by rw[h] at P3; have:Pm m X=0:=le_antisymm (by linarith) P0; rw[this] at hQ; linarith
 have n0:=hn i
 refine le_trans ?_ (Finset.single_le_sum (f:=fun i=>(2*Pm m X-2*N1 X*(m i*((nn (X i))^2)⁻¹))^2*nn (X i)) (fun j _=>mul_nonneg (sq_nonneg _) (hn j).le) (Finset.mem_univ i))
 simp only[mi,one_mul] at P3 ⊢
 set x:=nn (X i); set P:=Pm m X; set N:=N1 X
 set y:=x⁻¹ with hy
 have y0:0<y:=inv_pos.2 n0
 have e:(x^2)⁻¹=y^2:=by rw[hy,inv_pow]
 have e2:x=y⁻¹:=by rw[hy,inv_inv]
 rw[e,e2]
 have q1:P*N≤3*y*N:=mul_le_mul_of_nonneg_right P3 N0.le
 have q2:P*N*y/3≤2*N*y^2-2*P:=by
  have:=mul_le_mul_of_nonneg_right q1 y0.le
  have:=mul_le_mul_of_nonneg_right hQ y0.le
  nlinarith
 have q3:(P*N*y/3)^2≤(2*P-2*N*y^2)^2:=by
  rw[show(2*P-2*N*y^2)^2=(2*N*y^2-2*P)^2 by ring]
  exact pow_le_pow_left₀ (by positivity) q2 2
 have q4:=mul_le_mul_of_nonneg_right q3 (inv_pos.2 y0).le
 refine le_trans ?_ q4
 have:(P*N*y/3)^2*y⁻¹=(P*N)^2*y/9:=by field_simp; ring
 rw[this]
 have:=mul_le_mul_of_nonneg_left P3 (sq_nonneg (P*N)); linarith
theorem cut_rate {ε:ℝ} (e0:0<ε) (e1:ε≤1/36) (hv:0<1-ε*(Pm m X*N1 X)) :
  ∃(v:Fin 3→ℝ) (lc:ℝ),HasGL (fun Y=>3*Real.log (1-ε*(Pm m Y*N1 Y))) X (∑i,v i•er X i) lc ∧
   -(400*Pm m X)≤ lc+7/16*ip (∑i,v i•er X i) (∑i,v i•er X i):=by
 have P0:=Pm_nonneg hn hm; have N0:=N1_pos hn
 have hq:=Q_GL hn m
 have h1:=(((HasGL.const 1 X).sub (hq.cmul ε)).rf log_Rf hv).cmul 3
 set q:Fin 3→ℝ:=fun i=>2*Pm m X-2*N1 X*(m i*((nn (X i))^2)⁻¹) with hqd
 set V:=1-ε*(Pm m X*N1 X) with hV
 have eg:(3:ℝ)•V⁻¹•(0-ε•∑i,q i•er X i) =∑i,(-(3*V⁻¹*ε)*q i)•er X i:=by
  rw[zero_sub,smul_neg,smul_neg,smul_smul,smul_smul,←neg_smul,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _=>by rw[smul_smul]
 rw[eg] at h1
 refine⟨_,_,h1,?_⟩
 rw[er_comb]
 have eG:∀c:ℝ,∑i,c*q i*(c*q i)*nn (X i)=c^2 *∑i,q i^2*nn (X i):=fun c=>by rw[Finset.mul_sum]; exact Finset.sum_congr rfl fun i _=>by ring
 rw[eG,show(0:Cf)-ε•∑i,q i•er X i=(-ε)•∑i,q i•er X i by rw[neg_smul,zero_sub],ip_smul_left,ip_smul_right,er_comb]
 have eG1:∑i,q i*q i*nn (X i) =∑i,q i^2*nn (X i):=Finset.sum_congr rfl fun i _=>by ring
 rw[eG1]
 set G:=∑i,q i^2*nn (X i) with hG
 have G0:0≤G:=Finset.sum_nonneg fun i _=>mul_nonneg (sq_nonneg _) (hn i).le
 have s2:∑i,m i*((nn (X i))^2)⁻¹≤(Pm m X)^2:=by
  unfold Pm; rw[pow_two,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _=>?_
  have a0:=inv_pos.2 (hn i)
  rcases hm i with h | h
  ·rw[h]; simp
  ·have:=Pm_ge hn hm h; rw[h,one_mul,one_mul,pow_two,mul_inv]; exact mul_le_mul_of_nonneg_left this a0.le
 set P:=Pm m X; set N:=N1 X; set Q:=P*N with hQd
 have l1:5*P+N *∑i,m i*((nn (X i))^2)⁻¹≤(5+Q)*P:=by have:=mul_le_mul_of_nonneg_left s2 N0.le; rw[hQd]; nlinarith
 set LQ:=5*P+N *∑i,m i*((nn (X i))^2)⁻¹
 have goal':3*(V⁻¹*(0-ε*LQ)+1/2 * -(V^2)⁻¹*(-ε*(-ε*G)))+7/16*((-(3*V⁻¹*ε))^2*G) = -(3*(V⁻¹*(ε*LQ)))+39/16*(V⁻¹^2*(ε^2*G)):=by rw[inv_pow]; field_simp; ring
 rw[goal']
 have W0:0<V⁻¹:=inv_pos.2 hv
 set W:=V⁻¹ with hW
 have eQ:ε*LQ≤(5/36+ε*Q)*P:=by
  have:=mul_le_mul_of_nonneg_left l1 e0.le
  have:=mul_le_mul_of_nonneg_right e1 P0; nlinarith
 have Q0:0≤Q:=mul_nonneg P0 N0.le
 rcases le_total (1/2) V with h | h
 ·have W2:W≤2:=by rw[hW]; exact(inv_anti₀ (by norm_num) h).trans (by norm_num)
  have:ε*LQ≤23/36*P:=eQ.trans (mul_le_mul_of_nonneg_right (by linarith) P0)
  have:W*(ε*LQ)≤W*(23/36*P):=mul_le_mul_of_nonneg_left this W0.le
  have:W*(23/36*P)≤2*(23/36*P):=mul_le_mul_of_nonneg_right W2 (by positivity)
  have:0≤W^2*(ε^2*G):=by positivity
  linarith
 ·have eq:1/2≤ε*Q:=by linarith
  have hQ:18≤Q:=by nlinarith
  have g:=grad_big hn hm hQ
  have g2:P/108≤ε^2*G:=by
   have:=mul_le_mul_of_nonneg_left g (sq_nonneg ε)
   have e:ε^2*(Q^2*P/27)=(ε*Q)^2*P/27:=by ring
   have:(1/2)^2*P≤(ε*Q)^2*P:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) eq 2) P0
   rw[e] at *; linarith
  have:ε*LQ≤41/36*P:=eQ.trans (mul_le_mul_of_nonneg_right (by linarith) P0)
  have a1:=mul_le_mul_of_nonneg_left this W0.le
  have a2:=mul_le_mul_of_nonneg_left g2 (sq_nonneg W)
  have a3:0≤P*(39/16/108*W^2-41/12*W+400):=mul_nonneg P0 (by nlinarith[sq_nonneg (W-76)])
  nlinarith
omit hm in
lemma cut_cd (ε:ℝ) (m:Fin 3→ℝ):ContDiffAt ℝ 2 (cut ε m) X:=
 (((HasGL.const 1 X).sub ((Q_GL hn m).cmul ε)).un' (fun t=>(pos3 t).1) (fun t=>(pos3 t).2) (by fun_prop)).cd
lemma cut_supp {ε:ℝ} (e0:0<ε) (hv:0<cut ε m X):0<1-ε*(Pm m X*N1 X)∧Pm m X≤1/(ε*N1 X):=by
 have N0:=N1_pos hn
 have h:0<1-ε*(Pm m X*N1 X):=by by_contra h; push Not at h; unfold cut at hv; rw[max_eq_right h] at hv; norm_num at hv
 refine⟨h,?_⟩
 rw[le_div_iff₀ (by positivity)]; nlinarith
omit hn hm in
lemma cut_exp {ε:ℝ} {Y:Cf} (hv:0<1-ε*(Pm m Y*N1 Y)):cut ε m Y=Real.exp (3*Real.log (1-ε*(Pm m Y*N1 Y))):=by unfold cut; rw[max_eq_left hv.le,show(3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hv]
omit hn hm in
lemma cut_nonneg (ε m) (Y:Cf):0≤ cut ε m Y:=by unfold cut; positivity
lemma cut_le {ε:ℝ} (e0:0<ε):cut ε m X≤1:=by
 unfold cut; refine pow_le_one₀ (le_max_right _ _) (max_le ?_ zero_le_one)
 have:=mul_nonneg e0.le (mul_nonneg (Pm_nonneg hn hm) (N1_pos hn).le); linarith
end FV
end
section
namespace FV
structure FX (X:Cf) (z b:Fin 3→ Cf→ℝ) (cl:Fin 3→ Cf→ℝ) (cl3:Cf→ℝ) (U κ1 κ2 κ3 Ce:ℝ) (core:Fin 3→ Prop):Prop where
 n0:∀i,0<nn (X i)
 z0:∀i Y,0≤ z i Y
 z1:∀i,z i X≤1
 zc:∀i,ContDiffAt ℝ 2 (z i) X
 b0:∀i Y,0≤ b i Y
 b1:∀i,b i X≤1
 bc:∀i,ContDiffAt ℝ 2 (b i) X
 zr:∀i,0<z i X→∃g l,HasGL (fun Y=>Real.log (z i Y)) X g l∧Sl X i g∧(∀p:ℝ,2≤ p→ p≤6→-(κ1*U*(nn (X i))⁻¹)≤ p*l+7/16*(p^2*ip g g)) ∧
  (¬ core i→κ3*U*(nn (X i))⁻¹≤2*l+7/16*(2^2*ip g g))
 br:∀i,0<b i X→∃g l,HasGL (fun Y=>Real.log (b i Y)) X g l∧Sl X i g∧κ2*U*(nn (X i))⁻¹≤ l+7/16*ip g g
 c0:∀i Y,0<cl i Y
 c1:∀i Y,cl i Y≤1
 d0:∀Y,0<cl3 Y
 d1:∀Y,cl3 Y≤1
 cc:∀i,ContDiffAt ℝ 2 (fun Y=>z (i+1) Y^3*z (i+2) Y^3*cl i Y) X
 dc:ContDiffAt ℝ 2 (fun Y=>z 0 Y^2*z 1 Y^2*z 2 Y^2*cl3 Y) X
 cr:∀i,0<z (i+1) X→ 0<z (i+2) X→∃g l,HasGL (fun Y=>Real.log (cl i Y)) X g l∧ip g g≤Ce*((nn (X (i+1)))⁻¹+(nn (X (i+2)))⁻¹)∧|l|≤Ce*((nn (X (i+1)))⁻¹+(nn (X (i+2)))⁻¹)
 dr:(∀i,0<z i X)→∃g l,HasGL (fun Y=>Real.log (cl3 Y)) X g l∧ip g g≤Ce *∑i,(nn (X i))⁻¹∧|l|≤Ce *∑i,(nn (X i))⁻¹
def m1 (i:Fin 3):Fin 3→ℝ:=Pi.single i 1
def m2 (i:Fin 3):Fin 3→ℝ:=fun j=>if j=i then 0 else 1
lemma m1_01 (i j):m1 i j=0∨m1 i j=1:=by unfold m1; by_cases h:j=i<;>simp[h,Pi.single_apply]
lemma m2_01 (i j):m2 i j=0∨m2 i j=1:=by unfold m2; split_ifs<;>simp
lemma m3_01 (_j:Fin 3):(fun _:Fin 3=>(1:ℝ)) _j=0∨(fun _:Fin 3=>(1:ℝ)) _j=1:=Or.inr rfl
noncomputable def Ta (z b:Fin 3→ Cf→ℝ) (ε:ℝ) (i:Fin 3) (Y:Cf):ℝ:=z i Y^6*b (i+1) Y*b (i+2) Y*cut ε (m1 i) Y
noncomputable def Tb (z b cl:Fin 3→ Cf→ℝ) (ε:ℝ) (i:Fin 3) (Y:Cf):ℝ:=z (i+1) Y^3*z (i+2) Y^3*cl i Y*b i Y*cut ε (m2 i) Y
noncomputable def Tc (z:Fin 3→ Cf→ℝ) (cl3:Cf→ℝ) (ε:ℝ) (Y:Cf):ℝ:=z 0 Y^2*z 1 Y^2*z 2 Y^2*cl3 Y*cut ε (fun _=>1) Y
lemma ne12 (i:Fin 3):i+1≠i∧i+2≠i∧i+1≠i+2:=by revert i; decide
lemma cyc (i:Fin 3) (F:Fin 3→ℝ):∑j,F j=F i+F (i+1)+F (i+2):=by fin_cases i<;>simp[Fin.sum_univ_three]<;>ring_nf
lemma cases3 (i j:Fin 3):j=i∨j=i+1∨j=i+2:=by revert i j; decide
lemma pow_exp {t:ℝ} (h:0<t) (n:ℕ):t^n=Real.exp (n*Real.log t):=by rw[Real.exp_nat_mul,Real.exp_log h]
variable{X:Cf} {z b cl:Fin 3→ Cf→ℝ} {cl3:Cf→ℝ} {U κ1 κ2 κ3 Ce:ℝ} {core:Fin 3→ Prop} (F:FX X z b cl cl3 U κ1 κ2 κ3 Ce core)
include F
lemma FX.zev {i:Fin 3} (h:0<z i X):∀ᶠ Y in nhds X,0<z i Y:=(F.zc i).continuousAt.eventually (lt_mem_nhds h)
lemma FX.bev {i:Fin 3} (h:0<b i X):∀ᶠ Y in nhds X,0<b i Y:=(F.bc i).continuousAt.eventually (lt_mem_nhds h)
lemma FX.cev {ε:ℝ} {m:Fin 3→ℝ} (h:0<1-ε*(Pm m X*N1 X)):∀ᶠ Y in nhds X,0<1-ε*(Pm m Y*N1 Y):=
 (((HasGL.const 1 X).sub ((Q_GL F.n0 m).cmul ε)).cd.continuousAt).eventually (lt_mem_nhds h)
theorem FX.t1 {ε:ℝ} (e0:0<ε) (e1:ε≤1/36) (hU:400≤U) (h1:0≤κ1) (h2:κ1+1≤κ2*ε) (i:Fin 3) :
  Sb (Ta z b ε i) X (Ta z b ε i X*(κ2*U/2*((nn (X (i+1)))⁻¹+(nn (X (i+2)))⁻¹))) (1/64):=by
 have cd:ContDiffAt ℝ 2 (Ta z b ε i) X:=((((F.zc i).pow 6).mul (F.bc _)).mul (F.bc _)).mul (cut_cd F.n0 ε _)
 refine Sb.of_pos cd (Filter.Eventually.of_forall fun Y=>mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (F.z0 _ _) _) (F.b0 _ _)) (F.b0 _ _)) (cut_nonneg _ _ _)) fun pos=>?_
 have p1:0<z i X:=(F.z0 i X).lt_of_ne fun h=>by unfold Ta at pos; rw[←h] at pos; norm_num at pos
 have p2:0<b (i+1) X:=(F.b0 _ X).lt_of_ne fun h=>by unfold Ta at pos; rw[←h] at pos; norm_num at pos
 have p3:0<b (i+2) X:=(F.b0 _ X).lt_of_ne fun h=>by unfold Ta at pos; rw[←h] at pos; norm_num at pos
 have p4:0<cut ε (m1 i) X:=(cut_nonneg _ _ X).lt_of_ne fun h=>by unfold Ta at pos; rw[←h] at pos; norm_num at pos
 obtain⟨sv,sP⟩:=cut_supp F.n0 (m1_01 i) e0 p4
 obtain⟨v,lc,hk,rk⟩:=cut_rate F.n0 (m1_01 i) e0 e1 sv
 obtain⟨g,l,a1,a2,a3,-⟩:=F.zr i p1
 obtain⟨g',l',b1,b2,b3⟩:=F.br _ p2
 obtain⟨g'',l'',c1,c2,c3⟩:=F.br _ p3
 obtain⟨n1,n2,n12⟩:=ne12 i
 have a3:=a3 6 (by norm_num) le_rfl
 set u:Fin 3→ Cf→ℝ:=fun j=>if j=i then(fun Y=>6*Real.log (z i Y)) else fun Y=>Real.log (b j Y) with hu
 have R:=prod_rate (T:=Ta z b ε i) (u:=u) (a:=fun j=>if j=i then(6:ℝ)•g else if j=i+1 then g' else g'') (la:=fun j=>if j=i then 6*l else if j=i+1 then l' else l'')
  (ρ:=fun j=>if j=i then -(κ1*U*(nn (X i))⁻¹) else κ2*U*(nn (X j))⁻¹) (e:=0) (w:=fun _=>0) (fun j=>?_) (fun j=>?_) (fun j=>?_) hk rk (HasGL.const 0 X) (by simp[ip_zero_left]) (by simp) ?_ ?_
 ·refine R.mono ?_ le_rfl
  refine mul_le_mul_of_nonneg_left ?_ pos.le
  rw[cyc i,if_pos rfl,if_neg n1,if_neg n2]
  have nP:Pm (m1 i) X=(nn (X i))⁻¹:=by unfold Pm; rw[cyc i]; simp[m1,Pi.single_apply,n1,n2]
  rw[nP] at sP ⊢
  have N0:=N1_pos F.n0
  have w1:(N1 X)⁻¹≤(nn (X (i+1)))⁻¹:=inv_anti₀ (F.n0 _) (Finset.single_le_sum (f:=fun i=>nn (X i)) (fun j _=>(F.n0 j).le) (Finset.mem_univ _))
  have w2:(N1 X)⁻¹≤(nn (X (i+2)))⁻¹:=inv_anti₀ (F.n0 _) (Finset.single_le_sum (f:=fun i=>nn (X i)) (fun j _=>(F.n0 j).le) (Finset.mem_univ _))
  have k2:0<κ2:=by by_contra h; push Not at h; nlinarith
  have q1:(κ1*U+400)*(nn (X i))⁻¹≤κ2*U*(N1 X)⁻¹:=by
   have:(κ1*U+400)*(nn (X i))⁻¹≤(κ2*ε*U)*(1/(ε*N1 X)):=by
    have:=mul_le_mul_of_nonneg_right h2 (by linarith:(0:ℝ)≤U)
    exact mul_le_mul (by linarith) sP (inv_pos.2 (F.n0 i)).le (by have:=e0; positivity)
   refine this.trans (le_of_eq ?_); field_simp
  have k3:0≤κ2*U:=by
   have:(0:ℝ)≤U:=by linarith
   positivity
  have:=mul_le_mul_of_nonneg_left w1 k3
  have:=mul_le_mul_of_nonneg_left w2 k3
  nlinarith
 ·by_cases h:j=i
  ·simp only[hu,if_pos h]; exact a1.cmul 6
  ·simp only[hu,if_neg h]
   rcases cases3 i j with e | e | e
   ·exact absurd e h
   ·subst e; rw[if_pos rfl,if_pos rfl]; exact b1
   ·subst e; rw[if_neg n12.symm,if_neg n12.symm]; exact c1
 ·by_cases h:j=i
  ·simp only[if_pos h]; rw[h]; exact a2.smul 6
  ·simp only[if_neg h]
   rcases cases3 i j with e | e | e
   ·exact absurd e h
   ·subst e; rw[if_pos rfl]; exact b2
   ·subst e; rw[if_neg n12.symm]; exact c2
 ·by_cases h:j=i
  ·simp only[if_pos h]; rw[ip_smul_left,ip_smul_right]; linarith
  ·simp only[if_neg h]
   rcases cases3 i j with e | e | e
   ·exact absurd e h
   ·subst e; rw[if_pos rfl,if_pos rfl]; exact b3
   ·subst e; rw[if_neg n12.symm,if_neg n12.symm]; exact c3
 ·filter_upwards[F.zev p1,F.bev p2,F.bev p3,F.cev sv] with Y y1 y2 y3 y4
  rw[cyc i]; simp only[hu,if_pos,if_neg n1,if_neg n2,add_zero]
  rw[Real.exp_add,Real.exp_add,Real.exp_add,←cut_exp y4,Real.exp_log y2,Real.exp_log y3]
  unfold Ta; rw[pow_exp y1 6]; norm_num
 ·unfold Ta
  have r1:=pow_le_one₀ (n:=6) (F.z0 i X) (F.z1 i)
  exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ r1 (F.b0 _ _) (F.b1 _)) (F.b0 _ _) (F.b1 _)) (cut_nonneg _ _ _) (cut_le F.n0 (m1_01 i) e0)
theorem FX.t2 {ε:ℝ} (e0:0<ε) (e1:ε≤1/36) (hU:400+6*Ce≤U) (hC:0≤Ce) (h1:0≤κ1) (h2:κ1+1≤κ2*ε/2) (i:Fin 3) :
  Sb (Tb z b cl ε i) X (Tb z b cl ε i X*(κ2*U/2*(nn (X i))⁻¹)) (1/64):=by
 have cd:ContDiffAt ℝ 2 (Tb z b cl ε i) X:=((F.cc i).mul (F.bc _)).mul (cut_cd F.n0 ε _)
 refine Sb.of_pos cd (Filter.Eventually.of_forall fun Y=>mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (F.z0 _ _) _) (pow_nonneg (F.z0 _ _) _)) (F.c0 _ _).le) (F.b0 _ _)) (cut_nonneg _ _ _)) fun pos=>?_
 have p1:0<z (i+1) X:=(F.z0 _ X).lt_of_ne fun h=>by unfold Tb at pos; rw[←h] at pos; norm_num at pos
 have p2:0<z (i+2) X:=(F.z0 _ X).lt_of_ne fun h=>by unfold Tb at pos; rw[←h] at pos; norm_num at pos
 have p3:0<b i X:=(F.b0 _ X).lt_of_ne fun h=>by unfold Tb at pos; rw[←h] at pos; norm_num at pos
 have p4:0<cut ε (m2 i) X:=(cut_nonneg _ _ X).lt_of_ne fun h=>by unfold Tb at pos; rw[←h] at pos; norm_num at pos
 obtain⟨sv,sP⟩:=cut_supp F.n0 (m2_01 i) e0 p4
 obtain⟨v,lc,hk,rk⟩:=cut_rate F.n0 (m2_01 i) e0 e1 sv
 obtain⟨g,l,b1,b2,b3⟩:=F.br _ p3
 obtain⟨g',l',a1,a2,a3,-⟩:=F.zr _ p1
 obtain⟨g'',l'',c1,c2,c3,-⟩:=F.zr _ p2
 obtain⟨gE,lE,w1,w2,w3⟩:=F.cr i p1 p2
 obtain⟨n1,n2,n12⟩:=ne12 i
 have a3:=a3 3 (by norm_num) (by norm_num); have c3:=c3 3 (by norm_num) (by norm_num)
 set u:Fin 3→ Cf→ℝ:=fun j=>if j=i then(fun Y=>Real.log (b i Y)) else fun Y=>3*Real.log (z j Y) with hu
 have R:=prod_rate (T:=Tb z b cl ε i) (u:=u) (a:=fun j=>if j=i then g else if j=i+1 then(3:ℝ)•g' else(3:ℝ)•g'') (la:=fun j=>if j=i then l else if j=i+1 then 3*l' else 3*l'')
  (ρ:=fun j=>if j=i then κ2*U*(nn (X i))⁻¹ else -(κ1*U*(nn (X j))⁻¹)) (w:=fun Y=>Real.log (cl i Y)) (fun j=>?_) (fun j=>?_) (fun j=>?_) hk rk w1 w2 w3 ?_ ?_
 ·refine R.mono ?_ le_rfl
  refine mul_le_mul_of_nonneg_left ?_ pos.le
  rw[cyc i,if_pos rfl,if_neg n1,if_neg n2]
  have nP:Pm (m2 i) X=(nn (X (i+1)))⁻¹+(nn (X (i+2)))⁻¹:=by unfold Pm; rw[cyc i]; simp[m2,n1,n2]
  rw[nP] at sP ⊢
  have N0:=N1_pos F.n0
  have w1:(N1 X)⁻¹≤(nn (X i))⁻¹:=inv_anti₀ (F.n0 _) (Finset.single_le_sum (f:=fun i=>nn (X i)) (fun j _=>(F.n0 j).le) (Finset.mem_univ _))
  have k2:0<κ2:=by by_contra h; push Not at h; nlinarith
  have y1:=inv_pos.2 (F.n0 (i+1)); have y2:=inv_pos.2 (F.n0 (i+2))
  set S:=(nn (X (i+1)))⁻¹+(nn (X (i+2)))⁻¹
  have q1:(κ1*U+(400+6*Ce))*S≤κ2*U/2*(N1 X)⁻¹:=by
   have:(κ1*U+(400+6*Ce))*S≤(κ2*ε/2*U)*(1/(ε*N1 X)):=by
    have:=mul_le_mul_of_nonneg_right h2 (by linarith:(0:ℝ)≤U)
    exact mul_le_mul (by linarith) sP (by positivity) (by
     have:(0:ℝ)≤U:=by linarith
     positivity)
   refine this.trans (le_of_eq ?_); field_simp
  have k3:0≤κ2*U/2:=by
   have:(0:ℝ)≤U:=by linarith
   positivity
  have:=mul_le_mul_of_nonneg_left w1 k3
  have e:-(κ1*U*(nn (X (i+1)))⁻¹) + -(κ1*U*(nn (X (i+2)))⁻¹) = -(κ1*U*S):=by ring
  linarith
 ·by_cases h:j=i
  ·simp only[hu,if_pos h]; exact b1
  ·simp only[hu,if_neg h]
   rcases cases3 i j with e | e | e
   ·exact absurd e h
   ·subst e; rw[if_pos rfl,if_pos rfl]; exact a1.cmul 3
   ·subst e; rw[if_neg n12.symm,if_neg n12.symm]; exact c1.cmul 3
 ·by_cases h:j=i
  ·simp only[if_pos h]; rw[h]; exact b2
  ·simp only[if_neg h]
   rcases cases3 i j with e | e | e
   ·exact absurd e h
   ·subst e; rw[if_pos rfl]; exact a2.smul 3
   ·subst e; rw[if_neg n12.symm]; exact c2.smul 3
 ·by_cases h:j=i
  ·simp only[if_pos h]; exact b3
  ·simp only[if_neg h]
   rcases cases3 i j with e | e | e
   ·exact absurd e h
   ·subst e; rw[if_pos rfl,if_pos rfl,ip_smul_left,ip_smul_right]; linarith
   ·subst e; rw[if_neg n12.symm,if_neg n12.symm,ip_smul_left,ip_smul_right]; linarith
 ·filter_upwards[F.zev p1,F.zev p2,F.bev p3,F.cev sv] with Y y1 y2 y3 y4
  rw[cyc i]; simp only[hu,if_pos,if_neg n1,if_neg n2]
  rw[Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_add,←cut_exp y4,Real.exp_log y3,Real.exp_log (F.c0 i Y)]
  unfold Tb; rw[pow_exp y1 3,pow_exp y2 3]; push_cast; ring
 ·unfold Tb
  have r1:=pow_le_one₀ (n:=3) (F.z0 _ X) (F.z1 (i+1)); have r2:=pow_le_one₀ (n:=3) (F.z0 _ X) (F.z1 (i+2))
  exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ r1 (pow_nonneg (F.z0 _ _) _) r2) (F.c0 _ _).le (F.c1 _ _)) (F.b0 _ _) (F.b1 _)) (cut_nonneg _ _ _) (cut_le F.n0 (m2_01 i) e0)
theorem FX.t3 {ε:ℝ} (e0:0<ε) (e1:ε≤1/36) (hU:400+6*Ce≤U) (hC:0≤Ce) (h1:0≤κ1) (h2:κ1+1≤κ3*ε) :
  Sb (Tc z cl3 ε) X (Tc z cl3 ε X*(-((κ1+1)*U/(ε*N1 X)))) (1/64)∧((∃i,¬ core i)→ Sb (Tc z cl3 ε) X 0 (1/64)):=by
 have cd:ContDiffAt ℝ 2 (Tc z cl3 ε) X:=F.dc.mul (cut_cd F.n0 ε _)
 have key:∀r,(0<Tc z cl3 ε X→ Sb (Tc z cl3 ε) X (Tc z cl3 ε X*r) (1/64))→ Sb (Tc z cl3 ε) X (Tc z cl3 ε X*r) (1/64):=fun r=>Sb.of_pos cd (Filter.Eventually.of_forall fun Y=>mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (F.z0 _ _) _) (pow_nonneg (F.z0 _ _) _)) (pow_nonneg (F.z0 _ _) _)) (F.d0 _).le) (cut_nonneg _ _ _))
 have N0:=N1_pos F.n0
 have P3:∀i,0<z i X→ True:=fun _ _=>trivial
 have main:0<Tc z cl3 ε X→ Pm (fun _=>1) X≤1/(ε*N1 X)∧∀ρ:Fin 3→ℝ,(∀i,ρ i = -(κ1*U*(nn (X i))⁻¹)∨(¬ core i∧ρ i=κ3*U*(nn (X i))⁻¹)) →
   Sb (Tc z cl3 ε) X (Tc z cl3 ε X*(∑i,ρ i-(400+6*Ce)*Pm (fun _=>1) X)) (1/64):=by
  intro pos
  have p:∀i,0<z i X:=by
   intro i; refine(F.z0 _ X).lt_of_ne fun h=>?_
   unfold Tc at pos; fin_cases i
   ·have h':z 0 X=0:=h.symm
    rw[h'] at pos; norm_num at pos
   ·have h':z 1 X=0:=h.symm
    rw[h'] at pos; norm_num at pos
   ·have h':z 2 X=0:=h.symm
    rw[h'] at pos; norm_num at pos
  have p4:0<cut ε (fun _=>1) X:=(cut_nonneg _ _ X).lt_of_ne fun h=>by unfold Tc at pos; rw[←h] at pos; norm_num at pos
  obtain⟨sv,sP⟩:=cut_supp F.n0 m3_01 e0 p4
  obtain⟨v,lc,hk,rk⟩:=cut_rate F.n0 m3_01 e0 e1 sv
  choose g l a1 a2 a3 a4 using fun i=>F.zr i (p i)
  obtain⟨gE,lE,w1,w2,w3⟩:=F.dr p
  refine⟨sP,fun ρ hρ=>?_⟩
  have nP:∑i,(nn (X i))⁻¹=Pm (fun _=>1) X:=by unfold Pm; simp
  rw[nP] at w2 w3
  have R:=prod_rate (T:=Tc z cl3 ε) (u:=fun j Y=>2*Real.log (z j Y)) (a:=fun j=>(2:ℝ)•g j) (la:=fun j=>2*l j) (ρ:=ρ) (fun j=>(a1 j).cmul 2) (fun j=>(a2 j).smul 2) (fun j=>?_) hk rk w1 w2 w3 ?_ ?_
  ·exact R.mono (le_of_eq (by ring)) le_rfl
  ·rw[ip_smul_left,ip_smul_right]
   rcases hρ j with h | ⟨h,h'⟩
   ·rw[h]; have:=a3 j 2 le_rfl (by norm_num); linarith
   ·rw[h']; have:=a4 j h; linarith
  ·filter_upwards[F.zev (p 0),F.zev (p 1),F.zev (p 2),F.cev sv] with Y y1 y2 y3 y4
   rw[Fin.sum_univ_three,Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_add,←cut_exp y4,Real.exp_log (F.d0 Y)]
   unfold Tc; rw[pow_exp y1 2,pow_exp y2 2,pow_exp y3 2]; push_cast; ring
  ·unfold Tc
   have r:=fun i=>pow_le_one₀ (n:=2) (F.z0 i X) (F.z1 i)
   exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (r 0) (pow_nonneg (F.z0 _ _) _) (r 1)) (pow_nonneg (F.z0 _ _) _) (r 2)) (F.d0 _).le (F.d1 _)) (cut_nonneg _ _ _) (cut_le F.n0 m3_01 e0)
 have U0:0≤U:=by linarith
 have nP:∑i,(nn (X i))⁻¹=Pm (fun _=>1) X:=by unfold Pm; simp
 have q0:0<Tc z cl3 ε X→(κ1*U+(400+6*Ce))*Pm (fun _=>1) X≤(κ1+1)*U/(ε*N1 X):=fun pos=>by refine(mul_le_mul (show κ1*U+(400+6*Ce)≤(κ1+1)*U by linarith) (main pos).1 (Pm_nonneg F.n0 m3_01) (by positivity)).trans (le_of_eq (by ring))
 refine⟨key _ fun pos=>?_,fun⟨i,hi⟩=>?_⟩
 ·refine((main pos).2 (fun i=>-(κ1*U*(nn (X i))⁻¹)) fun i=>Or.inl rfl).mono (mul_le_mul_of_nonneg_left ?_ pos.le) le_rfl
  rw[Finset.sum_neg_distrib,←Finset.mul_sum,nP]; have:=q0 pos; linarith
 ·rw[←mul_zero (Tc z cl3 ε X)]
  refine key _ fun pos=>?_
  refine((main pos).2 (fun j=>if j=i then κ3*U*(nn (X i))⁻¹ else -(κ1*U*(nn (X j))⁻¹)) fun j=>?_).mono (mul_le_mul_of_nonneg_left ?_ pos.le) le_rfl
  ·by_cases h:j=i
   ·right; rw[if_pos h,h]; exact⟨hi,rfl⟩
   ·left; rw[if_neg h]
  ·obtain⟨n1,n2,n12⟩:=ne12 i
   rw[cyc i,if_pos rfl,if_neg n1,if_neg n2]
   have:=q0 pos
   rw[←nP,cyc i] at this ⊢
   have w1:(N1 X)⁻¹≤(nn (X i))⁻¹:=inv_anti₀ (F.n0 _) (Finset.single_le_sum (f:=fun i=>nn (X i)) (fun j _=>(F.n0 j).le) (Finset.mem_univ _))
   have k3:0≤κ3:=by by_contra h; push Not at h; nlinarith
   have:=mul_le_mul_of_nonneg_left w1 (show 0≤κ3*U by positivity)
   have:(κ1+1)*U/(ε*N1 X)≤κ3*U*(N1 X)⁻¹:=by
    rw[div_le_iff₀ (by positivity)]
    have e:κ3*U*(N1 X)⁻¹*(ε*N1 X)=κ3*ε*U:=by field_simp
    rw[e]; exact mul_le_mul_of_nonneg_right h2 U0
   have y0:=mul_nonneg (mul_nonneg h1 U0) (inv_pos.2 (F.n0 i)).le
   linarith
end FV
end
section
namespace FV
section
variable(ζ β:Pt→ℝ) (k1 k2 k3:Pt→ Pt→ Pt→ℝ)
noncomputable def ta (x y w:Pt):ℝ:=ζ x^6*β y*β w*k1 x y w
noncomputable def tb (x y w:Pt):ℝ:=ζ x^3*ζ y^3*β w*k2 x y w
noncomputable def tc (x y w:Pt):ℝ:=ζ x^2*ζ y^2*ζ w^2*k3 x y w
noncomputable def tt (A:ℝ) (x y w:Pt):ℝ:=(ta ζ β k1 x y w+ta ζ β k1 y w x+ta ζ β k1 w x y)+A*(tb ζ β k2 x y w+tb ζ β k2 y w x+tb ζ β k2 w x y)+A^2*tc ζ k3 x y w
end
structure SF (ζ β:Pt→ℝ) (k1 k2 k3:Pt→ Pt→ Pt→ℝ) (c:ℝ):Prop where
 z0:∀x,0≤ζ x
 b0:∀x,0≤β x
 p1:∀x y w,0≤ k1 x y w
 p2:∀x y w,0≤ k2 x y w
 p3:∀x y w,0≤ k3 x y w
 s1:∀x y w,k1 x y w=k1 x w y
 s2:∀x y w,k2 x y w=k2 y x w
 s3:∀x y w,k3 x y w=k3 y x w
 s4:∀x y w,k3 x y w=k3 x w y
 j1:∀p q d,0<nn p→ 0<nn q→ 0<nn d→ c*k1 p q d≤ k2 p p q
 j2:∀p q d,0<nn p→ 0<nn q→ 0<nn d→ c*k2 p q d≤ k3 p p q
variable{ζ β:Pt→ℝ} {k1 k2 k3:Pt→ Pt→ Pt→ℝ} {c:ℝ} (F:SF ζ β k1 k2 k3 c)
include F
lemma ta_nonneg (x y w):0≤ ta ζ β k1 x y w:=mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (F.z0 _) _) (F.b0 _)) (F.b0 _)) (F.p1 _ _ _)
lemma tb_nonneg (x y w):0≤ tb ζ β k2 x y w:=mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (F.z0 _) _) (pow_nonneg (F.z0 _) _)) (F.b0 _)) (F.p2 _ _ _)
lemma tc_nonneg (x y w):0≤ tc ζ k3 x y w:=mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (F.z0 _) _) (pow_nonneg (F.z0 _) _)) (pow_nonneg (F.z0 _) _)) (F.p3 _ _ _)
lemma tt_nonneg {A:ℝ} (hA:0≤A) (x y w):0≤ tt ζ β k1 k2 k3 A x y w:=by
 unfold tt
 have:=ta_nonneg F x y w; have:=ta_nonneg F y w x; have:=ta_nonneg F w x y
 have:=tb_nonneg F x y w; have:=tb_nonneg F y w x; have:=tb_nonneg F w x y
 have:=tc_nonneg F x y w
 positivity
lemma ta_sw (x y w):ta ζ β k1 x y w=ta ζ β k1 x w y:=by unfold ta; rw[F.s1 x y w]; ring
lemma tb_sw (x y w):tb ζ β k2 x y w=tb ζ β k2 y x w:=by unfold tb; rw[F.s2 x y w]; ring
lemma tt_s1 (A) (x y w):tt ζ β k1 k2 k3 A x y w=tt ζ β k1 k2 k3 A y x w:=by
 have:tc ζ k3 x y w=tc ζ k3 y x w:=by unfold tc; rw[F.s3 x y w]; ring
 unfold tt; rw[this,ta_sw F x y w,ta_sw F y w x,ta_sw F w x y,tb_sw F x y w,tb_sw F y w x,tb_sw F w x y]; ring
lemma tt_s2 (A) (x y w):tt ζ β k1 k2 k3 A x y w=tt ζ β k1 k2 k3 A x w y:=by
 have:tc ζ k3 x y w=tc ζ k3 x w y:=by unfold tc; rw[F.s4 x y w]; ring
 unfold tt; rw[this,ta_sw F x y w,ta_sw F y w x,ta_sw F w x y,tb_sw F x y w,tb_sw F y w x,tb_sw F w x y]; ring
lemma tt_perm (A) (X:Cf) {i j k:Fin 3} (hij:i≠j) (hik:i≠k) (hjk:j≠k):tt ζ β k1 k2 k3 A (X 0) (X 1) (X 2)=tt ζ β k1 k2 k3 A (X i) (X j) (X k):=by
 have s1:=tt_s1 F A; have s2:=tt_s2 F A
 rcases six hij hik hjk with⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
 ·rfl
 ·exact s2 _ _ _
 ·exact s1 _ _ _
 ·rw[s1,s2]
 ·rw[s2,s1]
 ·rw[s1,s2,s1]
lemma dbl {A:ℝ} (hA:0≤A) {d p q:Pt} (nd:0<nn d) (np:0<nn p) (nq:0<nn q) :
  A*c*(ζ p^6*β q*k1 p q d)+A^2*c*(ζ p^4*ζ q^2*k2 p q d)≤ tt ζ β k1 k2 k3 A p p q:=by
 have h1:c*(ζ p^6*β q*k1 p q d)≤ tb ζ β k2 p p q:=by
  have:=mul_le_mul_of_nonneg_left (F.j1 p q d np nq nd) (mul_nonneg (pow_nonneg (F.z0 p) 6) (F.b0 q))
  unfold tb; linarith
 have h3:c*(ζ p^4*ζ q^2*k2 p q d)≤ tc ζ k3 p p q:=by
  have:=mul_le_mul_of_nonneg_left (F.j2 p q d np nq nd) (mul_nonneg (pow_nonneg (F.z0 p) 4) (pow_nonneg (F.z0 q) 2))
  unfold tc; linarith
 have a1:=ta_nonneg F p p q; have a2:=ta_nonneg F p q p; have a3:=ta_nonneg F q p p
 have b1:=tb_nonneg F p q p; have b2:=tb_nonneg F q p p
 have:=mul_le_mul_of_nonneg_left h1 hA; have:=mul_le_mul_of_nonneg_left h3 (sq_nonneg A)
 have:=mul_nonneg hA b1; have:=mul_nonneg hA b2
 unfold tt; linarith
omit F
noncomputable def pc (t:ℝ):ℝ:=(max (1-t) 0)^3
lemma pc_nonneg (t):0≤ pc t:=by unfold pc; positivity
lemma pc_le {t} (h:0≤ t):pc t≤1:=pow_le_one₀ (le_max_right _ _) (max_le (by linarith) zero_le_one)
lemma pc_half {t} (h:t≤1/2):1/8≤ pc t:=by
 unfold pc; rw[max_eq_left (by linarith)]
 have:=pow_le_pow_left₀ (by norm_num) (show 1/2≤1-t by linarith) 3; linarith
lemma pc_zero {t} (h:1≤ t):pc t=0:=by unfold pc; rw[max_eq_right (by linarith)]; norm_num
noncomputable def h1 (ε:ℝ) (x y w:Pt):ℝ:=pc (ε*((nn x)⁻¹*(nn x+nn y+nn w)))
noncomputable def h2 (ε:ℝ) (x y w:Pt):ℝ:=pc (ε/8*(((nn x)⁻¹+(nn y)⁻¹)*(nn x+nn y+nn w)))
noncomputable def h3 (ε:ℝ) (x y w:Pt):ℝ:=pc (ε/64*(((nn x)⁻¹+(nn y)⁻¹+(nn w)⁻¹)*(nn x+nn y+nn w)))
lemma hard_SF {ζ β:Pt→ℝ} (z0:∀x,0≤ζ x) (b0:∀x,0≤β x) {ε:ℝ} (e0:0<ε) (e1:ε≤1/2):SF ζ β (h1 ε) (h2 ε) (h3 ε) (1/8):=by
 refine⟨z0,b0,fun _ _ _=>pc_nonneg _,fun _ _ _=>pc_nonneg _,fun _ _ _=>pc_nonneg _,fun x y w=>?_,fun x y w=>?_,fun x y w=>?_,fun x y w=>?_,fun p q d np nq nd=>?_,fun p q d np nq nd=>?_⟩
 ·unfold h1; congr 1; ring
 ·unfold h2; congr 1; ring
 ·unfold h3; congr 1; ring
 ·unfold h3; congr 1; ring
 ·unfold h1 h2
  rcases le_or_gt 1 (ε*((nn p)⁻¹*(nn p+nn q+nn d))) with h | h
  ·rw[pc_zero h,mul_zero]; exact pc_nonneg _
  ·have hp:=pc_le (t:=ε*((nn p)⁻¹*(nn p+nn q+nn d))) (by positivity)
   refine le_trans (by linarith) (pc_half ?_)
   have e:ε/8*(((nn p)⁻¹+(nn p)⁻¹)*(nn p+nn p+nn q))=ε/4+ε*((nn p)⁻¹*(nn p+nn q+nn d))/4-ε/4*((nn p)⁻¹*nn d):=by field_simp; ring
   rw[e]; have:0≤ε/4*((nn p)⁻¹*nn d):=by positivity
   linarith
 ·unfold h2 h3
  rcases le_or_gt 1 (ε/8*(((nn p)⁻¹+(nn q)⁻¹)*(nn p+nn q+nn d))) with h | h
  ·rw[pc_zero h,mul_zero]; exact pc_nonneg _
  ·have hp:=pc_le (t:=ε/8*(((nn p)⁻¹+(nn q)⁻¹)*(nn p+nn q+nn d))) (by positivity)
   refine le_trans (by linarith) (pc_half ?_)
   have e:ε/64*(((nn p)⁻¹+(nn p)⁻¹+(nn q)⁻¹)*(nn p+nn p+nn q))=ε/64+ε/8*(((nn p)⁻¹+(nn q)⁻¹)*(nn p+nn q+nn d))/4-ε/32*(((nn p)⁻¹+(nn q)⁻¹)*nn d):=by field_simp; ring
   rw[e]; have:0≤ε/32*(((nn p)⁻¹+(nn q)⁻¹)*nn d):=by positivity
   linarith
lemma tt_eq (ζ β:Pt→ℝ) (ε A:ℝ) (Y:Cf):tt ζ β (h1 ε) (h2 ε) (h3 ε) A (Y 0) (Y 1) (Y 2) =∑i,Ta (fun i Y=>ζ (Y i)) (fun i Y=>β (Y i)) ε i Y+A *∑i,Tb (fun i Y=>ζ (Y i)) (fun i Y=>β (Y i)) (fun _ _=>1) (ε/8) i Y +
  A^2*Tc (fun i Y=>ζ (Y i)) (fun _=>1) (ε/64) Y:=by
 have n:N1 Y=nn (Y 0)+nn (Y 1)+nn (Y 2):=by unfold N1; exact Fin.sum_univ_three _
 have p1:∀i,Pm (m1 i) Y=(nn (Y i))⁻¹:=fun i=>by unfold Pm; rw[cyc i]; obtain⟨n1,n2,-⟩:=ne12 i; simp[m1,Pi.single_apply,n1,n2]
 have p2:∀i,Pm (m2 i) Y=(nn (Y (i+1)))⁻¹+(nn (Y (i+2)))⁻¹:=fun i=>by unfold Pm; rw[cyc i]; obtain⟨n1,n2,-⟩:=ne12 i; simp[m2,n1,n2]
 have p3:Pm (fun _=>1) Y=(nn (Y 0))⁻¹+(nn (Y 1))⁻¹+(nn (Y 2))⁻¹:=by unfold Pm; simp[Fin.sum_univ_three]
 have a1:(1:Fin 3)+1=2:=rfl
 have a2:(1:Fin 3)+2=0:=rfl
 have a3:(2:Fin 3)+1=0:=rfl
 have a4:(2:Fin 3)+2=1:=rfl
 simp only[Fin.sum_univ_three,Ta,Tb,Tc,cut,n,p1,p2,p3,zero_add,a1,a2,a3,a4]
 unfold tt ta tb tc h1 h2 h3 pc
 rw[show nn (Y 1)+nn (Y 2)+nn (Y 0)=nn (Y 0)+nn (Y 1)+nn (Y 2) by ring,show nn (Y 2)+nn (Y 0)+nn (Y 1)=nn (Y 0)+nn (Y 1)+nn (Y 2) by ring]
 ring
end FV
end
section
namespace FV
lemma HasGL.uniq {f:Cf→ℝ} {X g g' l l'} (h:HasGL f X g l) (h':HasGL f X g' l'):g=g'∧l=l':=by
 refine⟨?_,by rw[←h.lp,←h'.lp]⟩
 funext i; ext c
 have:=(h.gr (eb (i,c))).symm.trans (h'.gr (eb (i,c)))
 rwa [ip_eb,ip_eb] at this
lemma var_le (w:Fin 3→ℝ) (hw:∑i,w i=1) (v:Fin 3→ Cf) (a:Cf) :
  ∑i,w i*ip (v i) (v i)-ip (∑i,w i•v i) (∑i,w i•v i)≤∑i,w i*ip (v i-a) (v i-a):=by
 set m:=∑i,w i•v i with hm
 have e:∀i,ip (v i-a) (v i-a)=ip (v i) (v i)-2*ip (v i) a+ip a a:=fun i=>by rw[show v i-a=v i+(-1:ℝ)•a by rw[neg_one_smul,sub_eq_add_neg],ip_add_self]; simp only[ip_smul_left,ip_smul_right]; ring
 have s:∑i,w i*ip (v i) a=ip m a:=by rw[hm,ip_sum_left]; exact Finset.sum_congr rfl fun i _=>(ip_smul_left _ _ _).symm
 have:∑i,w i*ip (v i-a) (v i-a) =∑i,w i*ip (v i) (v i)-2*ip m a+ip a a:=by
  simp only[e]; rw[←s,Finset.mul_sum,←Finset.sum_sub_distrib]
  have:ip a a =∑i,w i*ip a a:=by rw[←Finset.sum_mul,hw,one_mul]
  conv_rhs=>rw[this]
  rw[←Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _=>by ring
 rw[this]
 have:=ip_self_nonneg (m+(-1:ℝ)•a)
 rw[ip_add_self] at this; simp only[ip_smul_left,ip_smul_right] at this; linarith
noncomputable def sm (l:Fin 3→ℝ) (r:ℝ):ℝ:=r*Real.log (∑i,Real.exp (l i/r))
noncomputable def sw (l:Fin 3→ℝ) (r:ℝ) (i:Fin 3):ℝ:=Real.exp (l i/r) /∑i,Real.exp (l i/r)
noncomputable def sH (l:Fin 3→ℝ) (r:ℝ):ℝ:=Real.log (∑i,Real.exp (l i/r)) -∑i,sw l r i*(l i/r)
lemma sS_pos (l:Fin 3→ℝ) (r:ℝ):0 <∑i,Real.exp (l i/r):=Finset.sum_pos (fun _ _=>Real.exp_pos _) Finset.univ_nonempty
lemma sw_pos (l r i):0<sw l r i:=div_pos (Real.exp_pos _) (sS_pos l r)
lemma sw_sum (l r):∑i,sw l r i=1:=by unfold sw; rw[←Finset.sum_div,div_self (sS_pos l r).ne']
lemma sw_le (l r) (i j:Fin 3):sw l r i≤Real.exp (-(l j/r-l i/r)):=by
 unfold sw; rw[div_le_iff₀ (sS_pos l r),Real.exp_neg,Real.exp_sub]
 have:=Finset.single_le_sum (f:=fun i:Fin 3=>Real.exp (l i/r)) (fun _ _=>(Real.exp_pos _).le) (Finset.mem_univ j)
 have a:=Real.exp_pos (l i/r); have b:=Real.exp_pos (l j/r)
 calc
  Real.exp (l i/r)=(Real.exp (l j/r)/Real.exp (l i/r))⁻¹*Real.exp (l j/r):=by field_simp
  _≤_:=mul_le_mul_of_nonneg_left this (by positivity)
lemma sH_bd (l r):0≤ sH l r∧sH l r≤2:=by
 set S:=∑i:Fin 3,Real.exp (l i/r) with hS
 have S0:=sS_pos l r
 have e:sH l r =∑i,sw l r i * -Real.log (sw l r i):=by
  unfold sH
  have:∀i,sw l r i * -Real.log (sw l r i)=sw l r i*Real.log S-sw l r i*(l i/r):=fun i=>by
   have:Real.log (sw l r i)=l i/r-Real.log S:=by unfold sw; rw[Real.log_div (Real.exp_pos _).ne' S0.ne',Real.log_exp]
   rw[this]; ring
  simp only[this]; rw[Finset.sum_sub_distrib,←Finset.sum_mul,sw_sum,one_mul]
 have w1:∀i,sw l r i≤1:=fun i=>by rw[←sw_sum l r]; exact Finset.single_le_sum (fun i _=>(sw_pos l r i).le) (Finset.mem_univ i)
 rw[e]; constructor
 ·exact Finset.sum_nonneg fun i _=>mul_nonneg (sw_pos l r i).le (by have:=Real.log_nonpos (sw_pos l r i).le (w1 i); linarith)
 ·have:∀i,sw l r i * -Real.log (sw l r i)≤1/2:=fun i=>by
   have w0:=sw_pos l r i
   set y:=sw l r i
   have q:=Real.add_one_le_exp (-Real.log y-1)
   rw[Real.exp_sub,Real.exp_neg,Real.exp_log w0] at q
   have q2:y * -Real.log y≤1/Real.exp 1:=by
    have:=mul_le_mul_of_nonneg_left q w0.le
    have e2:y*(y⁻¹/Real.exp 1)=1/Real.exp 1:=by field_simp
    rw[e2] at this; linarith
   refine q2.trans ?_
   have:=Real.add_one_le_exp (1:ℝ)
   rw[div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]; linarith
  refine(Finset.sum_le_sum fun i _=>this i).trans ?_
  simp; norm_num
theorem sm_GL {l:Fin 3→ Cf→ℝ} {r:Cf→ℝ} {X:Cf} {gl:Fin 3→ Cf} {ll:Fin 3→ℝ} {gr:Cf} {lr:ℝ} (hl:∀i,HasGL (l i) X (gl i) (ll i)) (hr:HasGL r X gr lr) (r0:0<r X) :
  ∃L,HasGL (fun Y=>sm (fun i=>l i Y) (r Y)) X (∑i,sw (fun i=>l i X) (r X) i•gl i+sH (fun i=>l i X) (r X)•gr) L ∧
   ∀a,L≤∑i,sw (fun i=>l i X) (r X) i*ll i+sH (fun i=>l i X) (r X)*lr +
    1/(2*r X) *∑i,sw (fun i=>l i X) (r X) i*ip ((gl i-gl a)-(l i X/r X-l a X/r X)•gr) ((gl i-gl a)-(l i X/r X-l a X/r X)•gr):=by
 have hi:=hr.rf inv_Rf r0
 have hs:=fun i=>(hl i).mul hi
 set gs:Fin 3→ Cf:=fun i=>l i X•-(r X^2)⁻¹•gr+(r X)⁻¹•gl i with hgs
 set ls:Fin 3→ℝ:=fun i=>l i X*(-(r X^2)⁻¹*lr+1/2*(2*(r X^3)⁻¹)*ip gr gr)+(r X)⁻¹*ll i+ip (gl i) (-(r X^2)⁻¹•gr) with hls
 have hs':∀i,HasGL (fun Y=>l i Y/r Y) X (gs i) (ls i):=fun i=>(hs i).congr (Filter.Eventually.of_forall fun Y=>by simp only[div_eq_mul_inv])
 set s:Fin 3→ℝ:=fun i=>l i X/r X with hsd
 have hS:=HasGL.sum Finset.univ fun i _=>(hs' i).exp
 have S0:=sS_pos (fun i=>l i X) (r X)
 have hL:=hS.rf log_Rf S0
 have hM:=hr.mul hL
 set S:=∑i,Real.exp (l i X/r X) with hSd
 set w:=sw (fun i=>l i X) (r X) with hw
 have ew:∀i,S⁻¹*Real.exp (l i X/r X)=w i:=fun i=>by rw[hw]; unfold sw; rw[←hSd,inv_mul_eq_div]
 have wsum:∑i,w i=1:=sw_sum _ _
 have e1:S⁻¹•∑i,Real.exp (l i X/r X)•gs i =∑i,w i•gs i:=by rw[Finset.smul_sum]; exact Finset.sum_congr rfl fun i _=>by rw[smul_smul,ew]
 have rg:∀i,r X•gs i=gl i-s i•gr:=fun i=>by
  rw[hgs,smul_add,smul_smul,smul_smul,smul_smul,hsd]
  have a:r X*l i X * -(r X^2)⁻¹ = -(l i X/r X):=by field_simp
  have b:r X*(r X)⁻¹=1:=by field_simp
  rw[a,b,one_smul,neg_smul]; simp only[]; abel
 rw[e1] at hM
 have egr:r X•∑i,w i•gs i+Real.log S•gr =∑i,w i•gl i+sH (fun i=>l i X) (r X)•gr:=by
  rw[Finset.smul_sum]
  have:∀i,r X•w i•gs i=w i•gl i-(w i*s i)•gr:=fun i=>by rw[smul_comm,rg,smul_sub,smul_smul]
  simp only[this]; rw[Finset.sum_sub_distrib,←Finset.sum_smul]
  unfold sH; rw[sub_smul]; abel
 rw[egr] at hM
 refine⟨_,hM,fun a=>?_⟩
 have rl:∀i,r X*ls i=ll i-s i*lr-ip gr (gs i):=fun i=>by simp only[hls,hgs,hsd,ip_add_right,ip_smul_right]; rw[ip_comm gr (gl i)]; field_simp; ring
 have v0:=var_le w wsum gs (gs a)
 have q1:S⁻¹ *∑i,Real.exp (l i X/r X)*(ls i+1/2*ip (gs i) (gs i)) =∑i,w i*ls i+1/2 *∑i,w i*ip (gs i) (gs i):=by rw[Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _=>by rw[←ew]; ring
 have q2:(S^2)⁻¹*ip (∑i,Real.exp (l i X/r X)•gs i) (∑i,Real.exp (l i X/r X)•gs i)=ip (∑i,w i•gs i) (∑i,w i•gs i):=by rw[←e1,ip_smul_left,ip_smul_right]; field_simp
 have q3:r X *∑i,w i*ls i =∑i,w i*ll i-(∑i,w i*s i)*lr-ip gr (∑i,w i•gs i):=by
  rw[Finset.mul_sum,Finset.sum_mul,ip_sum_right,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _=>?_
  rw[ip_smul_right]; have:=rl i; linear_combination (w i)*this
 have q4:∑i,w i*ip (gs i-gs a) (gs i-gs a)=(1/(r X)^2) *∑i,w i*ip ((gl i-gl a)-(s i-s a)•gr) ((gl i-gl a)-(s i-s a)•gr):=by
  rw[Finset.mul_sum]; refine Finset.sum_congr rfl fun i _=>?_
  have:(gl i-gl a)-(s i-s a)•gr=r X•(gs i-gs a):=by rw[smul_sub,rg,rg,sub_smul]; abel
  rw[this,ip_smul_left,ip_smul_right]; field_simp
 set T:=∑i,w i*ip ((gl i-gl a)-(s i-s a)•gr) ((gl i-gl a)-(s i-s a)•gr)
 have goal1:r X*(S⁻¹ *∑i,Real.exp (l i X/r X)*(ls i+1/2*ip (gs i) (gs i))+1/2 * -(S^2)⁻¹*ip (∑i,Real.exp (l i X/r X)•gs i) (∑i,Real.exp (l i X/r X)•gs i))+Real.log S*lr+ip gr (∑i,w i•gs i)
   =∑i,w i*ll i+sH (fun i=>l i X) (r X)*lr+r X/2*(∑i,w i*ip (gs i) (gs i)-ip (∑i,w i•gs i) (∑i,w i•gs i)):=by
  have:1/2 * -(S^2)⁻¹*ip (∑i,Real.exp (l i X/r X)•gs i) (∑i,Real.exp (l i X/r X)•gs i) = -(1/2)*ip (∑i,w i•gs i) (∑i,w i•gs i):=by rw[←q2]; ring
  rw[this,q1]; unfold sH; linear_combination q3
 rw[goal1]
 have:=mul_le_mul_of_nonneg_left v0 (show 0≤ r X/2 by positivity)
 rw[q4] at this
 have e5:r X/2*(1/(r X)^2*T)=1/(2*r X)*T:=by field_simp
 rw[e5] at this
 exact add_le_add_right this _
theorem rt_GL {D:Fin 3→ Cf→ℝ} {X:Cf} {g:Fin 3→ Cf} {l:Fin 3→ℝ} (h:∀i,HasGL (D i) X (g i) (l i)) (h0:0 <∑i,D i X^2) :
  ∃gr lr,HasGL (fun Y=>Real.sqrt (∑i,D i Y^2)) X gr lr∧gr =∑i,(D i X/Real.sqrt (∑i,D i X^2))•g i ∧
   lr =∑i,D i X/Real.sqrt (∑i,D i X^2)*l i+1/(2*Real.sqrt (∑i,D i X^2))*(∑i,ip (g i) (g i)-ip gr gr):=by
 have hq:=HasGL.sum Finset.univ fun i _=>(h i).un' (φ:=fun t=>t^2) (φ1:=fun t=>2*t) (φ2:=fun _=>2) (fun t=>by simpa using hasDerivAt_pow 2 t) (fun t=>by simpa using(hasDerivAt_id t).const_mul (2:ℝ)) continuous_const
 have hr:=hq.rf sqrt_Rf h0
 set r:=Real.sqrt (∑i,D i X^2) with hrd
 have r0:0<r:=Real.sqrt_pos.2 h0
 have r2:∑i,D i X^2=r^2:=(Real.sq_sqrt h0.le).symm
 have eg:(1/(2*r))•∑i,(2*D i X)•g i =∑i,(D i X/r)•g i:=by
  rw[Finset.smul_sum]; refine Finset.sum_congr rfl fun i _=>?_
  rw[smul_smul]; congr 1; field_simp
 refine⟨_,_,hr,eg,?_⟩
 have e2:∑i,(2*D i X)•g i=(2*r)•((1/(2*r))•∑i,(2*D i X)•g i):=by rw[smul_smul]; rw[show 2*r*(1/(2*r))=1 by field_simp,one_smul]
 set G:=(1/(2*r))•∑i,(2*D i X)•g i
 rw[e2,ip_smul_left,ip_smul_right,r2,Finset.sum_add_distrib,mul_add,Finset.mul_sum]
 have:∀i,1/(2*r)*(2*D i X*l i)=D i X/r*l i:=fun i=>by field_simp
 simp only[this]
 have:∑i,1/2*2*ip (g i) (g i) =∑i,ip (g i) (g i):=Finset.sum_congr rfl fun i _=>by ring
 rw[this]; field_simp; ring
end FV
end
section
namespace FV
noncomputable def P4 (Y:Cf):ℝ:=∑i,nn (Y i)^4
noncomputable def qf (Y:Cf) (i:Fin 3):ℝ:=nn (Y i)^2*(1/Real.sqrt (P4 Y))
lemma isq_Rf:Rf (fun v=>1/Real.sqrt v) (fun v=>-(1/(2*(v*Real.sqrt v)))) (fun v=>3/(4*(v^2*Real.sqrt v))):=by
 refine⟨fun v hv=>?_,fun v hv=>?_,fun v hv=>?_⟩
 ·have s0:=Real.sqrt_pos.2 hv
  refine((hasDerivAt_const v (1:ℝ)).div (Real.hasDerivAt_sqrt hv.ne') s0.ne').congr_deriv ?_
  have e:v=Real.sqrt v^2:=(Real.sq_sqrt hv.le).symm
  generalize Real.sqrt v=w at *; subst e; field_simp; ring
 ·have s0:=Real.sqrt_pos.2 hv
  refine((hasDerivAt_const v (1:ℝ)).div (((hasDerivAt_id' v).fun_mul (Real.hasDerivAt_sqrt hv.ne')).const_mul 2) (by show 2*(v*Real.sqrt v)≠0; positivity)).neg.congr_deriv ?_
  have e:v=Real.sqrt v^2:=(Real.sq_sqrt hv.le).symm
  generalize Real.sqrt v=w at *
  subst e; field_simp; ring
 ·have s0:=Real.sqrt_pos.2 hv
  exact continuousAt_const.div (((continuousAt_id.pow 2).mul Real.continuous_sqrt.continuousAt).const_mul 4) (by show 4*(v^2*Real.sqrt v)≠0; positivity)
variable{X:Cf} (hn:∀i,0<nn (X i))
include hn
lemma P4_pos:0<P4 X:=Finset.sum_pos (fun i _=>pow_pos (hn i) 4) Finset.univ_nonempty
lemma top_facts {t:Fin 3} (ht:∀i,nn (X i)≤ nn (X t)):nn (X t)≤N1 X∧N1 X≤3*nn (X t)∧nn (X t)^2≤Real.sqrt (P4 X)∧Real.sqrt (P4 X)≤2*nn (X t)^2:=by
 have t0:=hn t
 refine⟨Finset.single_le_sum (f:=fun i=>nn (X i)) (fun j _=>(hn j).le) (Finset.mem_univ t),?_,?_,?_⟩
 ·refine(Finset.sum_le_card_nsmul _ _ _ fun i _=>ht i).trans (by simp)
 ·refine Real.le_sqrt_of_sq_le ?_
  have:=Finset.single_le_sum (f:=fun i=>nn (X i)^4) (fun j _=>(pow_pos (hn j) 4).le) (Finset.mem_univ t)
  unfold P4; calc
   (nn (X t)^2)^2=nn (X t)^4:=by ring
   _≤_:=this
 ·rw[Real.sqrt_le_left (by positivity)]
  refine(Finset.sum_le_card_nsmul _ _ (nn (X t)^4) fun i _=>pow_le_pow_left₀ (hn i).le (ht i) 4).trans ?_
  simp; nlinarith[pow_pos t0 4]
theorem qf_GL (i:Fin 3):∃(v:Fin 3→ℝ) (l:ℝ),HasGL (fun Y=>qf Y i) X (∑k,v k•er X k) l∧ip (∑k,v k•er X k) (∑k,v k•er X k)≤500/N1 X*qf X i∧|l|≤500/N1 X:=by
 obtain⟨t,-,ht⟩:=Finset.exists_max_image Finset.univ (fun i=>nn (X i)) Finset.univ_nonempty
 have ht:=fun i=>ht i (Finset.mem_univ i)
 have Pp:=P4_pos hn
 obtain⟨a1,a2,a3,a4⟩:=top_facts hn ht
 have pw:∀(n:ℕ) (k),HasGL (fun Y=>nn (Y k)^(n+2)) X (((n+2:ℝ)*nn (X k)^(n+1))•(2:ℝ)•er X k) ((n+2:ℝ)*nn (X k)^(n+1)*3+(n+2:ℝ)*(n+1)*nn (X k)^n*(2*nn (X k))):=fun n k=>by
  refine((nn_GL k X).un' (φ:=fun t=>t^(n+2)) (φ1:=fun t=>(n+2:ℝ)*t^(n+1)) (φ2:=fun t=>(n+2:ℝ)*((n+1)*t^n)) (fun t=>?_) (fun t=>?_) (by fun_prop)).el ?_
  ·simpa using hasDerivAt_pow (n+2) t
  ·simpa using(hasDerivAt_pow (n+1) t).const_mul (n+2:ℝ)
  ·rw[ip_smul_left,ip_smul_right,er_ip,if_pos rfl]; ring
 have hP:HasGL P4 X (∑k,(8*nn (X k)^3)•er X k) (∑k,36*nn (X k)^3):=by
  have:=HasGL.sum Finset.univ fun k _=>pw 2 k
  have e1:∀k,(((2:ℕ):ℝ)+2)*nn (X k)^(2+1)*3+(((2:ℕ):ℝ)+2)*(((2:ℕ):ℝ)+1)*nn (X k)^2*(2*nn (X k))=36*nn (X k)^3:=fun k=>by push_cast; ring
  have e2:∀k,((((2:ℕ):ℝ)+2)*nn (X k)^(2+1))•(2:ℝ)•er X k=(8*nn (X k)^3)•er X k:=fun k=>by rw[smul_smul]; congr 1; push_cast; ring
  simp only[e1,e2] at this; exact this
 have h2:=pw 0 i
 have h:=h2.mul (hP.rf isq_Rf Pp)
 set R:=Real.sqrt (P4 X) with hR
 have R2:P4 X=R^2:=(Real.sq_sqrt Pp.le).symm
 set v:Fin 3→ℝ:=fun k=>(if k=i then 4*nn (X i)/R else 0)-nn (X i)^2*(4*nn (X k)^3)/(R^3) with hv
 have eg:nn (X i)^(0+2)•-(1/(2*(P4 X*R)))•∑k,(8*nn (X k)^3)•er X k+(1/R)•(((0:ℕ)+2:ℝ)*nn (X i)^(0+1))•(2:ℝ)•er X i =∑k,v k•er X k:=by
  have R0:0<R:=Real.sqrt_pos.2 Pp
  simp only[hv,sub_smul,Finset.sum_sub_distrib,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw[smul_smul,smul_smul,smul_smul,Finset.smul_sum,add_comm,sub_eq_add_neg,←Finset.sum_neg_distrib,R2]
  congr 1
  ·congr 1; push_cast; ring
  ·refine Finset.sum_congr rfl fun k _=>?_
   rw[smul_smul,←neg_smul]; congr 1; field_simp; ring
 rw[eg] at h
 refine⟨v,_,h,?_,?_⟩
 all_goals
  set m:=nn (X t) with hm
  have m0:0< m:=hn t
  have R0:0<R:=Real.sqrt_pos.2 Pp
  have N0:=N1_pos hn
  have s3:∑k,nn (X k)^3≤3*m^3:=(Finset.sum_le_card_nsmul _ _ (m^3) fun k _=>pow_le_pow_left₀ (hn k).le (ht k) 3).trans (by simp)
  have s7:∑k,nn (X k)^7≤3*m^7:=(Finset.sum_le_card_nsmul _ _ (m^7) fun k _=>pow_le_pow_left₀ (hn k).le (ht k) 7).trans (by simp)
  have s30:0≤∑k,nn (X k)^3:=Finset.sum_nonneg fun k _=>(pow_pos (hn k) 3).le
  have s70:0≤∑k,nn (X k)^7:=Finset.sum_nonneg fun k _=>(pow_pos (hn k) 7).le
  have hi:=ht i; have i0:=hn i
  have u1:nn (X i)/m≤1:=(div_le_one m0).2 hi
  have ee:∀c:ℝ,c≤500/3→ c/m≤500/N1 X:=fun c hc=>by rw[div_le_div_iff₀ m0 N0]; nlinarith
  have pR:∀j:ℕ,1/R^j≤1/(m^2)^j:=fun j=>one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) a3 j)
 ·have q0:0≤ qf X i:=by unfold qf; positivity
  have qe:qf X i=nn (X i)^2/R:=by unfold qf; rw[mul_one_div]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ee 128 (by norm_num)) q0)
  have e1:∑k,v k•er X k=(4*nn (X i)/R)•er X i+(-(4*nn (X i)^2/R^3))•∑k,(nn (X k)^3)•er X k:=by
   simp only[hv,sub_smul,Finset.sum_sub_distrib,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
   rw[sub_eq_add_neg,←Finset.sum_neg_distrib,Finset.smul_sum]; congr 1
   refine Finset.sum_congr rfl fun k _=>?_
   rw[smul_smul,←neg_smul]; congr 1; ring
  rw[e1]
  refine(ip_two _ _).trans ?_
  rw[ip_smul_left,ip_smul_right,er_ip,if_pos rfl,ip_smul_left,ip_smul_right,er_comb]
  have e2:∑k,nn (X k)^3*nn (X k)^3*nn (X k) =∑k,nn (X k)^7:=Finset.sum_congr rfl fun k _=>by ring
  rw[e2]
  have b1:4*nn (X i)/R*(4*nn (X i)/R*nn (X i))≤16/m*qf X i:=by
   calc
    _=16*nn (X i)*(1/R^1)*qf X i:=by rw[qe]; field_simp; ring
    _≤16*m*(1/(m^2)^1)*qf X i:=mul_le_mul_of_nonneg_right (mul_le_mul (by gcongr) (pR 1) (by positivity) (by positivity)) q0
    _=_:=by field_simp
  have b2:-(4*nn (X i)^2/R^3)*(-(4*nn (X i)^2/R^3) *∑k,nn (X k)^7)≤48/m*qf X i:=by
   calc
    _=16*nn (X i)^2*(∑k,nn (X k)^7)*(1/R^5)*qf X i:=by rw[qe]; field_simp; ring
    _≤16*m^2*(3*m^7)*(1/(m^2)^5)*qf X i:=mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (by gcongr) s7 s70 (by positivity)) (pR 5) (by positivity) (by positivity)) q0
    _=_:=by field_simp; ring
  have:(128:ℝ)/m*qf X i=2*(16/m*qf X i)+2*(48/m*qf X i):=by ring
  rw[this]; linarith
 ·refine le_trans ?_ (ee 152 (by norm_num))
  have e3:ip (∑k,(8*nn (X k)^3)•er X k) (∑k,(8*nn (X k)^3)•er X k)=64 *∑k,nn (X k)^7:=by rw[er_comb,Finset.mul_sum]; exact Finset.sum_congr rfl fun k _=>by ring
  have e4:ip ((((0:ℕ)+2:ℝ)*nn (X i)^(0+1))•(2:ℝ)•er X i) (-(1/(2*(P4 X*R)))•∑k,(8*nn (X k)^3)•er X k) = -(16*nn (X i)^5*(1/R^3)):=by
   rw[ip_smul_right,ip_smul_left,ip_smul_left,ip_sum_right,Finset.sum_eq_single i]
   ·rw[ip_smul_right,er_ip,if_pos rfl,R2]; push_cast; field_simp; ring
   ·intro j _ hj; rw[ip_smul_right,er_ip,if_neg hj.symm]; ring
   ·simp
  have e5:∑k,36*nn (X k)^3=36 *∑k,nn (X k)^3:=by rw[Finset.mul_sum]
  rw[e3,e4,e5,R2]
  have e6:nn (X i)^(0+2)*(-(1/(2*(R^2*R)))*(36 *∑k,nn (X k)^3)+1/2*(3/(4*((R^2)^2*R)))*(64 *∑k,nn (X k)^7))+1/R*(((0:ℕ)+2:ℝ)*nn (X i)^(0+1)*3+((0:ℕ)+2:ℝ)*((0:ℕ)+1)*nn (X i)^0*(2*nn (X i))) + -(16*nn (X i)^5*(1/R^3))
   = -(18*nn (X i)^2*(∑k,nn (X k)^3)*(1/R^3))+24*nn (X i)^2*(∑k,nn (X k)^7)*(1/R^5)+10*nn (X i)*(1/R^1) + -(16*nn (X i)^5*(1/R^3)):=by push_cast; field_simp; ring
  rw[e6]
  have c1:18*nn (X i)^2*(∑k,nn (X k)^3)*(1/R^3)≤54/m:=by
   calc
    _≤18*m^2*(3*m^3)*(1/(m^2)^3):=mul_le_mul (mul_le_mul (by gcongr) s3 s30 (by positivity)) (pR 3) (by positivity) (by positivity)
    _=_:=by field_simp; ring
  have c2:24*nn (X i)^2*(∑k,nn (X k)^7)*(1/R^5)≤72/m:=by
   calc
    _≤24*m^2*(3*m^7)*(1/(m^2)^5):=mul_le_mul (mul_le_mul (by gcongr) s7 s70 (by positivity)) (pR 5) (by positivity) (by positivity)
    _=_:=by field_simp; ring
  have c3:10*nn (X i)*(1/R^1)≤10/m:=by
   calc
    _≤10*m*(1/(m^2)^1):=mul_le_mul (by gcongr) (pR 1) (by positivity) (by positivity)
    _=_:=by field_simp
  have c4:16*nn (X i)^5*(1/R^3)≤16/m:=by
   calc
    _≤16*m^5*(1/(m^2)^3):=mul_le_mul (by gcongr) (pR 3) (by positivity) (by positivity)
    _=_:=by field_simp
  have:(152:ℝ)/m=54/m+72/m+10/m+16/m:=by ring
  have d1:0≤18*nn (X i)^2*(∑k,nn (X k)^3)*(1/R^3):=by positivity
  have d2:0≤24*nn (X i)^2*(∑k,nn (X k)^7)*(1/R^5):=by positivity
  have d3:0≤10*nn (X i)*(1/R^1):=by positivity
  have d4:0≤16*nn (X i)^5*(1/R^3):=by positivity
  rw[this,abs_le]; constructor<;>linarith
lemma qf_sq:∑i,qf X i^2=1:=by
 have Pp:=P4_pos hn; have R0:=Real.sqrt_pos.2 Pp
 have:∀i,qf X i^2=nn (X i)^4/P4 X:=fun i=>by unfold qf; rw[mul_pow,div_pow,Real.sq_sqrt Pp.le]; field_simp
 simp only[this]; rw[←Finset.sum_div]; exact div_self Pp.ne'
omit hn in
lemma qf_nonneg (Y i):0≤ qf Y i:=by unfold qf; positivity
lemma qf_bd {t:Fin 3} (ht:∀i,nn (X i)≤ nn (X t)) (i:Fin 3):(nn (X i)/nn (X t))^2/2≤ qf X i∧qf X i≤(nn (X i)/nn (X t))^2:=by
 obtain⟨a1,a2,a3,a4⟩:=top_facts hn ht
 have R0:=Real.sqrt_pos.2 (P4_pos hn); have m0:=hn t; have i0:=hn i
 unfold qf; rw[mul_one_div,div_pow,div_div]
 constructor
 ·exact div_le_div_of_nonneg_left (by positivity) R0 (by linarith)
 ·exact div_le_div_of_nonneg_left (by positivity) (by positivity) a3
end FV
end
section
namespace FV
theorem prod_rate' {T:Cf→ℝ} {X:Cf} {u:Fin 3→ Cf→ℝ} {a:Fin 3→ Cf} {la ρ:Fin 3→ℝ} {w:Cf→ℝ} {gE:Cf} {lE e:ℝ}
  (hu:∀i,HasGL (u i) X (a i) (la i)) (sl:∀i,∀k,k≠i→ a i k=0) (ru:∀i,ρ i≤ la i+7/16*ip (a i) (a i))
  (hw:HasGL w X gE lE) (w1:ip gE gE≤ e) (w2:|lE|≤ e)
  (hT:∀ᶠ Y in nhds X,T Y=Real.exp (∑i,u i Y+w Y)) (T1:T X≤1) :
  Sb T X (T X*(∑i,ρ i-6*e)) (1/64):=by
 have hs:=(HasGL.sum Finset.univ fun i _=>hu i).add hw
 have T0:0<T X:=by rw[hT.self_of_nhds]; exact Real.exp_pos _
 have hh:=hs.exp.congr (hT.mono fun _ h=>h.symm)
 rw[←hT.self_of_nhds] at hh
 refine⟨_,_,hh,?_⟩
 set G0:=∑i,a i with hG0
 have o:ip G0 G0 =∑i,ip (a i) (a i):=by
  rw[hG0,ip_sum_left]; refine Finset.sum_congr rfl fun i _=>?_
  rw[ip_sum_right,Finset.sum_eq_single i]
  ·intro j _ hj; exact slot_orth hj.symm (sl i) (sl j)
  ·simp
 have h1:=lower_sq G0 gE
 set S:=ip (G0+gE) (G0+gE)
 have S0:0≤S:=ip_self_nonneg _
 have key:∑i,ρ i-6*e+1/64*S≤∑i,la i+lE+1/2*S:=by
  have r:=Finset.sum_le_sum fun i (_:i∈Finset.univ)=>ru i
  rw[Finset.sum_add_distrib,←Finset.mul_sum] at r
  have:=(abs_le.1 w2).1
  have e0:0≤ e:=(abs_nonneg _).trans w2
  have:0≤∑i,ip (a i) (a i):=Finset.sum_nonneg fun i _=>ip_self_nonneg _
  rw[o] at h1; linarith
 rw[ip_smul_left,ip_smul_right]
 have k2:=mul_le_mul_of_nonneg_left key T0.le
 have k3:T X*(T X*S)≤T X*S:=mul_le_mul_of_nonneg_left (mul_le_of_le_one_left S0 T1) T0.le
 linarith
def WL (w:Cf→ℝ) (X:Cf) (e:ℝ):Prop:=∃g l,HasGL (fun Y=>Real.log (w Y)) X g l∧ip g g≤ e∧|l|≤ e
structure FS (X:Cf) (z b w1 w2:Fin 3→ Cf→ℝ) (w3:Cf→ℝ) (U κ1 κ2 κ3 Cw ρ ρ3 τ:ℝ) (core:Fin 3→ Prop):Prop where
 n0:∀i,0<nn (X i)
 z0:∀i Y,0≤ z i Y
 z1:∀i,z i X≤1
 zc:∀i,ContDiffAt ℝ 2 (z i) X
 b0:∀i Y,0≤ b i Y
 b1:∀i,b i X≤1
 bc:∀i,ContDiffAt ℝ 2 (b i) X
 zr:∀i,0<z i X→∃g l,HasGL (fun Y=>Real.log (z i Y)) X g l∧(∀k,k≠i→ g k=0)∧(∀p:ℝ,2≤ p→ p≤6→-(κ1*U*(nn (X i))⁻¹)≤ p*l+7/16*(p^2*ip g g)) ∧
  (¬ core i→κ3*U*(nn (X i))⁻¹≤2*l+7/16*(2^2*ip g g))
 br:∀i,0<b i X→∃g l,HasGL (fun Y=>Real.log (b i Y)) X g l∧(∀k,k≠i→ g k=0)∧κ2*U*(nn (X i))⁻¹≤ l+7/16*ip g g
 w1p:∀i Y,0<w1 i Y∧w1 i Y≤1
 w2p:∀i Y,0<w2 i Y∧w2 i Y≤1
 w3p:∀Y,0<w3 Y∧w3 Y≤1
 ca:∀i,ContDiffAt ℝ 2 (w1 i) X
 cc:∀i,ContDiffAt ℝ 2 (fun Y=>z (i+1) Y^3*z (i+2) Y^3*w2 i Y) X
 dc:ContDiffAt ℝ 2 (fun Y=>z 0 Y^2*z 1 Y^2*z 2 Y^2*w3 Y) X
 ar:∀i,0<z i X→ WL (w1 i) X (Cw*U *∑i,(nn (X i))⁻¹)
 cr:∀i,0<z (i+1) X→ 0<z (i+2) X→ WL (w2 i) X (Cw*U *∑i,(nn (X i))⁻¹)
 dr:(∀i,0<z i X)→ WL w3 X (Cw*U *∑i,(nn (X i))⁻¹)
 as:∀i j,j≠i→ w1 i X*(nn (X i))⁻¹≤ρ*(w1 i X*(nn (X j))⁻¹)+τ/N1 X
 cs:∀i,w2 i X*((nn (X (i+1)))⁻¹+(nn (X (i+2)))⁻¹)≤ρ*(w2 i X*(nn (X i))⁻¹)+τ/N1 X
 ds:(∀i,0<z i X)→∀i,w3 X *∑i,(nn (X i))⁻¹≤ρ3*(w3 X*(nn (X i))⁻¹)+τ/N1 X
noncomputable def Sa (z b w1:Fin 3→ Cf→ℝ) (i:Fin 3) (Y:Cf):ℝ:=z i Y^6*b (i+1) Y*b (i+2) Y*w1 i Y
noncomputable def Sc (z b w2:Fin 3→ Cf→ℝ) (i:Fin 3) (Y:Cf):ℝ:=z (i+1) Y^3*z (i+2) Y^3*w2 i Y*b i Y
noncomputable def Sd (z:Fin 3→ Cf→ℝ) (w3:Cf→ℝ) (Y:Cf):ℝ:=z 0 Y^2*z 1 Y^2*z 2 Y^2*w3 Y
variable{X:Cf} {z b w1 w2:Fin 3→ Cf→ℝ} {w3:Cf→ℝ} {U κ1 κ2 κ3 Cw ρ ρ3 τ:ℝ} {core:Fin 3→ Prop} (F:FS X z b w1 w2 w3 U κ1 κ2 κ3 Cw ρ ρ3 τ core)
include F
lemma FS.zev {i:Fin 3} (h:0<z i X):∀ᶠ Y in nhds X,0<z i Y:=(F.zc i).continuousAt.eventually (lt_mem_nhds h)
lemma FS.bev {i:Fin 3} (h:0<b i X):∀ᶠ Y in nhds X,0<b i Y:=(F.bc i).continuousAt.eventually (lt_mem_nhds h)
theorem FS.t1 (hU:0≤U) (h1:0≤κ1) (hC:0≤Cw) (hρ:0≤ρ) (hτ:0≤τ) (h2:2*(6*Cw+(κ1+6*Cw)*ρ)≤κ2) (i:Fin 3) :
  Sb (Sa z b w1 i) X (Sa z b w1 i X*(κ2*U/2*((nn (X (i+1)))⁻¹+(nn (X (i+2)))⁻¹))-(κ1+6*Cw)*U*(τ/N1 X)) (1/64):=by
 have cd:ContDiffAt ℝ 2 (Sa z b w1 i) X:=(((F.zc i).pow 6).mul (F.bc _) |>.mul (F.bc _)).mul (F.ca i)
 obtain⟨n1,n2,n12⟩:=ne12 i
 have q0:0≤ z i X^6*b (i+1) X*b (i+2) X:=mul_nonneg (mul_nonneg (pow_nonneg (F.z0 _ _) _) (F.b0 _ _)) (F.b0 _ _)
 have q1:z i X^6*b (i+1) X*b (i+2) X≤1:=mul_le_one₀ (mul_le_one₀ (pow_le_one₀ (F.z0 i X) (F.z1 i)) (F.b0 _ _) (F.b1 _)) (F.b0 _ _) (F.b1 _)
 have y0:=inv_pos.2 (F.n0 i); have y1:=inv_pos.2 (F.n0 (i+1)); have y2:=inv_pos.2 (F.n0 (i+2)); have N0:=N1_pos F.n0
 have R:Sb (Sa z b w1 i) X (Sa z b w1 i X*(-(κ1*U*(nn (X i))⁻¹)+κ2*U*(nn (X (i+1)))⁻¹+κ2*U*(nn (X (i+2)))⁻¹-6*(Cw*U *∑i,(nn (X i))⁻¹))) (1/64):=by
  refine Sb.of_pos cd (Filter.Eventually.of_forall fun Y=>mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (F.z0 _ _) _) (F.b0 _ _)) (F.b0 _ _)) (F.w1p _ _).1.le) fun pos=>?_
  have p1:0<z i X:=(F.z0 i X).lt_of_ne fun h=>by unfold Sa at pos; rw[←h] at pos; norm_num at pos
  have p2:0<b (i+1) X:=(F.b0 _ X).lt_of_ne fun h=>by unfold Sa at pos; rw[←h] at pos; norm_num at pos
  have p3:0<b (i+2) X:=(F.b0 _ X).lt_of_ne fun h=>by unfold Sa at pos; rw[←h] at pos; norm_num at pos
  obtain⟨g,l,a1,a2,a3,-⟩:=F.zr i p1
  obtain⟨g',l',b1,b2,b3⟩:=F.br _ p2
  obtain⟨g'',l'',c1,c2,c3⟩:=F.br _ p3
  obtain⟨gE,lE,e1,e2,e3⟩:=F.ar i p1
  have a3:=a3 6 (by norm_num) le_rfl
  set u:Fin 3→ Cf→ℝ:=fun j=>if j=i then(fun Y=>6*Real.log (z i Y)) else fun Y=>Real.log (b j Y) with hu
  have R:=prod_rate' (T:=Sa z b w1 i) (u:=u) (a:=fun j=>if j=i then(6:ℝ)•g else if j=i+1 then g' else g'') (la:=fun j=>if j=i then 6*l else if j=i+1 then l' else l'')
   (ρ:=fun j=>if j=i then -(κ1*U*(nn (X i))⁻¹) else κ2*U*(nn (X j))⁻¹) (fun j=>?_) (fun j=>?_) (fun j=>?_) e1 e2 e3 ?_ ?_
  ·refine R.mono (le_of_eq ?_) le_rfl
   rw[cyc i (fun j=>if j=i then -(κ1*U*(nn (X i))⁻¹) else κ2*U*(nn (X j))⁻¹),if_pos rfl,if_neg n1,if_neg n2]
  ·by_cases h:j=i
   ·simp only[hu,if_pos h]; exact a1.cmul 6
   ·simp only[hu,if_neg h]
    rcases cases3 i j with e | e | e
    ·exact absurd e h
    ·subst e; rw[if_pos rfl,if_pos rfl]; exact b1
    ·subst e; rw[if_neg n12.symm,if_neg n12.symm]; exact c1
  ·intro k hk
   by_cases h:j=i
   ·simp only[if_pos h,Pi.smul_apply]; rw[a2 k (h ▸ hk),smul_zero]
   ·simp only[if_neg h]
    rcases cases3 i j with e | e | e
    ·exact absurd e h
    ·subst e; rw[if_pos rfl]; exact b2 k hk
    ·subst e; rw[if_neg n12.symm]; exact c2 k hk
  ·by_cases h:j=i
   ·simp only[if_pos h]; rw[ip_smul_left,ip_smul_right]; linarith
   ·simp only[if_neg h]
    rcases cases3 i j with e | e | e
    ·exact absurd e h
    ·subst e; rw[if_pos rfl,if_pos rfl]; exact b3
    ·subst e; rw[if_neg n12.symm,if_neg n12.symm]; exact c3
  ·filter_upwards[F.zev p1,F.bev p2,F.bev p3] with Y y1 y2 y3
   rw[cyc i]; simp only[hu,if_pos,if_neg n1,if_neg n2]
   rw[Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_log (F.w1p i Y).1,Real.exp_log y2,Real.exp_log y3]
   unfold Sa; rw[pow_exp y1 6]; norm_num
  ·exact mul_le_one₀ q1 (F.w1p i X).1.le (F.w1p i X).2
 refine R.mono ?_ le_rfl
 have s1:=mul_le_mul_of_nonneg_left (F.as i (i+1) n1) q0
 have t0:0≤τ/N1 X:=by positivity
 have s2:Sa z b w1 i X*(nn (X i))⁻¹≤ρ*(Sa z b w1 i X*(nn (X (i+1)))⁻¹)+τ/N1 X:=by
  have:=mul_le_mul_of_nonneg_right q1 t0
  unfold Sa; linarith
 have S0:0≤Sa z b w1 i X:=mul_nonneg q0 (F.w1p i X).1.le
 rw[cyc i]
 set S:=Sa z b w1 i X
 have k0:0≤(κ1+6*Cw)*U:=by positivity
 have s3:=mul_le_mul_of_nonneg_left s2 k0
 have s4:=mul_le_mul_of_nonneg_right h2 (show 0≤U/2*(S*(nn (X (i+1)))⁻¹) by positivity)
 have s5:=mul_le_mul_of_nonneg_right h2 (show 0≤U/2*(S*(nn (X (i+2)))⁻¹) by positivity)
 have s6:0≤(κ1+6*Cw)*ρ*(U*(S*(nn (X (i+2)))⁻¹)):=by positivity
 linarith
theorem FS.t2 (hU:0≤U) (h1:0≤κ1) (hC:0≤Cw) (hρ:0≤ρ) (hτ:0≤τ) (h2:2*(6*Cw+(κ1+6*Cw)*ρ)≤κ2) (i:Fin 3) :
  Sb (Sc z b w2 i) X (Sc z b w2 i X*(κ2*U/2*(nn (X i))⁻¹)-(κ1+6*Cw)*U*(τ/N1 X)) (1/64):=by
 have cd:ContDiffAt ℝ 2 (Sc z b w2 i) X:=(F.cc i).mul (F.bc _)
 obtain⟨n1,n2,n12⟩:=ne12 i
 have q0:0≤ z (i+1) X^3*z (i+2) X^3*b i X:=mul_nonneg (mul_nonneg (pow_nonneg (F.z0 _ _) _) (pow_nonneg (F.z0 _ _) _)) (F.b0 _ _)
 have q1:z (i+1) X^3*z (i+2) X^3*b i X≤1:=mul_le_one₀ (mul_le_one₀ (pow_le_one₀ (F.z0 _ X) (F.z1 _)) (pow_nonneg (F.z0 _ _) _) (pow_le_one₀ (F.z0 _ X) (F.z1 _))) (F.b0 _ _) (F.b1 _)
 have y0:=inv_pos.2 (F.n0 i); have y1:=inv_pos.2 (F.n0 (i+1)); have y2:=inv_pos.2 (F.n0 (i+2)); have N0:=N1_pos F.n0
 have eS:Sc z b w2 i X=z (i+1) X^3*z (i+2) X^3*b i X*w2 i X:=by unfold Sc; ring
 have R:Sb (Sc z b w2 i) X (Sc z b w2 i X*(κ2*U*(nn (X i))⁻¹ + -(κ1*U*(nn (X (i+1)))⁻¹) + -(κ1*U*(nn (X (i+2)))⁻¹)-6*(Cw*U *∑i,(nn (X i))⁻¹))) (1/64):=by
  refine Sb.of_pos cd (Filter.Eventually.of_forall fun Y=>mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (F.z0 _ _) _) (pow_nonneg (F.z0 _ _) _)) (F.w2p _ _).1.le) (F.b0 _ _)) fun pos=>?_
  have p1:0<z (i+1) X:=(F.z0 _ X).lt_of_ne fun h=>by unfold Sc at pos; rw[←h] at pos; norm_num at pos
  have p2:0<z (i+2) X:=(F.z0 _ X).lt_of_ne fun h=>by unfold Sc at pos; rw[←h] at pos; norm_num at pos
  have p3:0<b i X:=(F.b0 _ X).lt_of_ne fun h=>by unfold Sc at pos; rw[←h] at pos; norm_num at pos
  obtain⟨g,l,b1,b2,b3⟩:=F.br _ p3
  obtain⟨g',l',a1,a2,a3,-⟩:=F.zr _ p1
  obtain⟨g'',l'',c1,c2,c3,-⟩:=F.zr _ p2
  obtain⟨gE,lE,e1,e2,e3⟩:=F.cr i p1 p2
  have a3:=a3 3 (by norm_num) (by norm_num); have c3:=c3 3 (by norm_num) (by norm_num)
  set u:Fin 3→ Cf→ℝ:=fun j=>if j=i then(fun Y=>Real.log (b i Y)) else fun Y=>3*Real.log (z j Y) with hu
  have R:=prod_rate' (T:=Sc z b w2 i) (u:=u) (a:=fun j=>if j=i then g else if j=i+1 then(3:ℝ)•g' else(3:ℝ)•g'') (la:=fun j=>if j=i then l else if j=i+1 then 3*l' else 3*l'')
   (ρ:=fun j=>if j=i then κ2*U*(nn (X i))⁻¹ else -(κ1*U*(nn (X j))⁻¹)) (fun j=>?_) (fun j=>?_) (fun j=>?_) e1 e2 e3 ?_ ?_
  ·refine R.mono (le_of_eq ?_) le_rfl
   rw[cyc i (fun j=>if j=i then κ2*U*(nn (X i))⁻¹ else -(κ1*U*(nn (X j))⁻¹)),if_pos rfl,if_neg n1,if_neg n2]
  ·by_cases h:j=i
   ·simp only[hu,if_pos h]; exact b1
   ·simp only[hu,if_neg h]
    rcases cases3 i j with e | e | e
    ·exact absurd e h
    ·subst e; rw[if_pos rfl,if_pos rfl]; exact a1.cmul 3
    ·subst e; rw[if_neg n12.symm,if_neg n12.symm]; exact c1.cmul 3
  ·intro k hk
   by_cases h:j=i
   ·simp only[if_pos h]; exact b2 k (h ▸ hk)
   ·simp only[if_neg h]
    rcases cases3 i j with e | e | e
    ·exact absurd e h
    ·subst e; rw[if_pos rfl,Pi.smul_apply,a2 k hk,smul_zero]
    ·subst e; rw[if_neg n12.symm,Pi.smul_apply,c2 k hk,smul_zero]
  ·by_cases h:j=i
   ·simp only[if_pos h]; exact b3
   ·simp only[if_neg h]
    rcases cases3 i j with e | e | e
    ·exact absurd e h
    ·subst e; rw[if_pos rfl,if_pos rfl,ip_smul_left,ip_smul_right]; linarith
    ·subst e; rw[if_neg n12.symm,if_neg n12.symm,ip_smul_left,ip_smul_right]; linarith
  ·filter_upwards[F.zev p1,F.zev p2,F.bev p3] with Y y1 y2 y3
   rw[cyc i]; simp only[hu,if_pos,if_neg n1,if_neg n2]
   rw[Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_log (F.w2p i Y).1,Real.exp_log y3]
   unfold Sc; rw[pow_exp y1 3,pow_exp y2 3]; push_cast; ring
  ·rw[eS]; exact mul_le_one₀ q1 (F.w2p i X).1.le (F.w2p i X).2
 refine R.mono ?_ le_rfl
 have s1:=mul_le_mul_of_nonneg_left (F.cs i) q0
 have t0:0≤τ/N1 X:=by positivity
 have s2:Sc z b w2 i X*((nn (X (i+1)))⁻¹+(nn (X (i+2)))⁻¹)≤ρ*(Sc z b w2 i X*(nn (X i))⁻¹)+τ/N1 X:=by
  have:=mul_le_mul_of_nonneg_right q1 t0
  rw[eS]; linarith
 have S0:0≤Sc z b w2 i X:=by rw[eS]; exact mul_nonneg q0 (F.w2p i X).1.le
 rw[cyc i]
 set S:=Sc z b w2 i X
 have s3:=mul_le_mul_of_nonneg_left s2 (show 0≤(κ1+6*Cw)*U by positivity)
 have s4:=mul_le_mul_of_nonneg_right h2 (show 0≤U/2*(S*(nn (X i))⁻¹) by positivity)
 linarith
theorem FS.t3 (hU:0≤U) (h1:0≤κ1) (hC:0≤Cw) (hρ:0≤ρ3) (hτ:0≤τ) (h2:(κ1+6*Cw)*ρ3≤κ3) :
  Sb (Sd z w3) X (-((κ1+6*Cw)*U*((3*ρ3*w3 X+τ)/N1 X))) (1/64)∧((∃i,¬ core i)→ Sb (Sd z w3) X (-((κ1+6*Cw)*U*(τ/N1 X))) (1/64)):=by
 have cd:ContDiffAt ℝ 2 (Sd z w3) X:=F.dc
 have N0:=N1_pos F.n0
 have q0:0≤ z 0 X^2*z 1 X^2*z 2 X^2:=mul_nonneg (mul_nonneg (pow_nonneg (F.z0 _ _) _) (pow_nonneg (F.z0 _ _) _)) (pow_nonneg (F.z0 _ _) _)
 have r:=fun i=>pow_le_one₀ (n:=2) (F.z0 i X) (F.z1 i)
 have q1:z 0 X^2*z 1 X^2*z 2 X^2≤1:=mul_le_one₀ (mul_le_one₀ (r 0) (pow_nonneg (F.z0 _ _) _) (r 1)) (pow_nonneg (F.z0 _ _) _) (r 2)
 have S0:0≤Sd z w3 X:=mul_nonneg q0 (F.w3p X).1.le
 have S1:Sd z w3 X≤ w3 X:=mul_le_of_le_one_left (F.w3p X).1.le q1
 have main:∀σ:Fin 3→ℝ,(∀i,σ i = -(κ1*U*(nn (X i))⁻¹)∨(¬ core i∧σ i=κ3*U*(nn (X i))⁻¹)) →
   Sb (Sd z w3) X (Sd z w3 X*(∑i,σ i-6*(Cw*U *∑i,(nn (X i))⁻¹))) (1/64):=by
  intro σ hσ
  refine Sb.of_pos cd (Filter.Eventually.of_forall fun Y=>mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (F.z0 _ _) _) (pow_nonneg (F.z0 _ _) _)) (pow_nonneg (F.z0 _ _) _)) (F.w3p _).1.le) fun pos=>?_
  have p:∀i,0<z i X:=by
   intro i; refine(F.z0 _ X).lt_of_ne fun h=>?_
   unfold Sd at pos; fin_cases i
   ·have h':z 0 X=0:=h.symm
    rw[h'] at pos; norm_num at pos
   ·have h':z 1 X=0:=h.symm
    rw[h'] at pos; norm_num at pos
   ·have h':z 2 X=0:=h.symm
    rw[h'] at pos; norm_num at pos
  choose g l a1 a2 a3 a4 using fun i=>F.zr i (p i)
  obtain⟨gE,lE,e1,e2,e3⟩:=F.dr p
  refine prod_rate' (T:=Sd z w3) (u:=fun j Y=>2*Real.log (z j Y)) (a:=fun j=>(2:ℝ)•g j) (la:=fun j=>2*l j) (ρ:=σ) (fun j=>(a1 j).cmul 2) (fun j k hk=>by rw[Pi.smul_apply,a2 j k hk,smul_zero]) (fun j=>?_) e1 e2 e3 ?_ (S1.trans (F.w3p X).2)
  ·rw[ip_smul_left,ip_smul_right]
   rcases hσ j with h | ⟨h,h'⟩
   ·rw[h]; have:=a3 j 2 le_rfl (by norm_num); linarith
   ·rw[h']; have:=a4 j h; linarith
  ·filter_upwards[F.zev (p 0),F.zev (p 1),F.zev (p 2)] with Y y1 y2 y3
   rw[Fin.sum_univ_three,Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_log (F.w3p Y).1]
   unfold Sd; rw[pow_exp y1 2,pow_exp y2 2,pow_exp y3 2]; push_cast; ring
 have t0:0≤τ/N1 X:=by positivity
 have ds:∀i,Sd z w3 X *∑i,(nn (X i))⁻¹≤ρ3*(Sd z w3 X*(nn (X i))⁻¹)+τ/N1 X:=fun i=>by
  by_cases hz:∀i,0<z i X
  ·have:=mul_le_mul_of_nonneg_left (F.ds hz i) q0; have:=mul_le_mul_of_nonneg_right q1 t0
   unfold Sd; linarith
  ·have:Sd z w3 X=0:=by
    push Not at hz; obtain⟨j,hj⟩:=hz
    have hj:z j X=0:=le_antisymm hj (F.z0 j X)
    have:∏i,z i X=0:=Finset.prod_eq_zero (Finset.mem_univ j) hj
    rw[Fin.prod_univ_three] at this
    have e:Sd z w3 X=(z 0 X*z 1 X*z 2 X)^2*w3 X:=by unfold Sd; ring
    rw[e,this]; ring
   rw[this]; simp only[zero_mul,mul_zero,zero_add]; exact t0
 have K0:0≤(κ1+6*Cw)*U:=by positivity
 refine⟨(main (fun i=>-(κ1*U*(nn (X i))⁻¹)) fun i=>Or.inl rfl).mono ?_ le_rfl,fun⟨i,hi⟩=>(main (fun j=>if j=i then κ3*U*(nn (X i))⁻¹ else -(κ1*U*(nn (X j))⁻¹)) fun j=>?_).mono ?_ le_rfl⟩
 ·rw[Finset.sum_neg_distrib,←Finset.mul_sum]
  obtain⟨t,-,ht⟩:=Finset.exists_max_image Finset.univ (fun i=>nn (X i)) Finset.univ_nonempty
  obtain⟨a1,a2,-,-⟩:=top_facts F.n0 (fun i=>ht i (Finset.mem_univ i))
  have b1:(nn (X t))⁻¹≤3/N1 X:=by rw[inv_eq_one_div,div_le_div_iff₀ (F.n0 t) N0]; linarith
  have b2:Sd z w3 X*(nn (X t))⁻¹≤ w3 X*(3/N1 X):=mul_le_mul S1 b1 (inv_pos.2 (F.n0 t)).le (F.w3p X).1.le
  have b3:=(ds t).trans (add_le_add_left (mul_le_mul_of_nonneg_left b2 hρ) _)
  have b4:=mul_le_mul_of_nonneg_left b3 K0
  have e:(3*ρ3*w3 X+τ)/N1 X=ρ3*(w3 X*(3/N1 X))+τ/N1 X:=by ring
  rw[e]; linarith
 ·by_cases h:j=i
  ·right; rw[if_pos h,h]; exact⟨hi,rfl⟩
  ·left; rw[if_neg h]
 ·obtain⟨n1,n2,n12⟩:=ne12 i
  have d:=mul_le_mul_of_nonneg_left (ds i) K0
  rw[cyc i (fun j=>if j=i then κ3*U*(nn (X i))⁻¹ else -(κ1*U*(nn (X j))⁻¹)),if_pos rfl,if_neg n1,if_neg n2]
  rw[cyc i] at d ⊢
  have y0:=inv_pos.2 (F.n0 i)
  set S:=Sd z w3 X
  have s4:=mul_le_mul_of_nonneg_right h2 (show 0≤U*(S*(nn (X i))⁻¹) by positivity)
  have s5:0≤κ1*U*(S*(nn (X i))⁻¹):=by positivity
  linarith
end FV
end
section
namespace FV
structure PS (S:Cf→ℝ) (X:Cf) (e:ℝ):Prop where
 p:∀Y,0<S Y
 h:∃g l,HasGL S X g l∧ip g g≤ e*S X^2∧|l|≤2*e*S X
lemma PS.one (X) {e:ℝ} (he:0≤ e):PS (fun _=>1) X e:=⟨fun _=>one_pos,0,0,HasGL.const 1 X,by simpa[ip_zero_left] using he,by simpa using he⟩
lemma PS.add {S S' X e} (h:PS S X e) (h':PS S' X e) (he:0≤ e):PS (fun Y=>S Y+S' Y) X e:=by
 obtain⟨p,g,l,a,b,c⟩:=h; obtain⟨p',g',l',a',b',c'⟩:=h'
 refine⟨fun Y=>add_pos (p Y) (p' Y),_,_,a.add a',?_,?_⟩
 ·have s2:Real.sqrt e^2=e:=Real.sq_sqrt he
  have q:=ip_tri (a:=g) (b:=g') (A:=Real.sqrt e*S X) (B:=Real.sqrt e*S' X) (mul_nonneg (Real.sqrt_nonneg _) (p X).le) (mul_nonneg (Real.sqrt_nonneg _) (p' X).le) (by rw[mul_pow,s2]; exact b) (by rw[mul_pow,s2]; exact b')
  rw[←mul_add,mul_pow,s2] at q; exact q
 ·refine(abs_add_le _ _).trans ?_; linarith
lemma PS.exp {u:Cf→ℝ} {X g l} {e:ℝ} (h:HasGL u X g l) (h1:ip g g≤ e) (h2:|l|≤ e):PS (fun Y=>Real.exp (u Y)) X e:=by
 have E:=Real.exp_pos (u X)
 refine⟨fun Y=>Real.exp_pos _,_,_,h.exp,?_,?_⟩
 ·rw[ip_smul_left,ip_smul_right]; have:=mul_le_mul_of_nonneg_left h1 (sq_nonneg (Real.exp (u X))); linarith
 ·rw[abs_mul,abs_of_pos E]
  have:|l+1/2*ip g g|≤2*e:=by have g0:=ip_self_nonneg g; have:=abs_le.1 h2; rw[abs_le]; constructor<;>linarith
  have:=mul_le_mul_of_nonneg_left this E.le; linarith
lemma PS.inv {S X e} (h:PS S X e):WL (fun Y=>(S Y)⁻¹) X (3*e):=by
 obtain⟨p,g,l,a,b,c⟩:=h
 have S0:=p X
 refine⟨_,_,((a.rf log_Rf S0).cmul (-1)).congr (Filter.Eventually.of_forall fun Y=>by simp only[Real.log_inv]; ring),?_,?_⟩
 ·simp only[ip_smul_left,ip_smul_right]
  have:-1*((S X)⁻¹*(-1*((S X)⁻¹*ip g g)))=ip g g/S X^2:=by field_simp
  have g0:=ip_self_nonneg g
  have e0:0≤ e:=by by_contra h; push Not at h; have:=mul_neg_of_neg_of_pos h (pow_pos S0 2); linarith
  rw[this,div_le_iff₀ (by positivity)]; have:=mul_nonneg e0 (sq_nonneg (S X)); linarith
 ·have e1:-1*((S X)⁻¹*l+1/2 * -(S X^2)⁻¹*ip g g) = -(l/S X)+1/2*(ip g g/S X^2):=by field_simp; ring
  have g0:0≤ ip g g/S X^2:=div_nonneg (ip_self_nonneg g) (sq_nonneg _)
  have g1:ip g g/S X^2≤ e:=by rw[div_le_iff₀ (by positivity)]; exact b
  have l1:|l/S X|≤2*e:=by rw[abs_div,abs_of_pos S0,div_le_iff₀ S0]; exact c
  have:=abs_le.1 l1
  rw[e1,abs_le]; constructor<;>linarith
lemma WL.cd {w:Cf→ℝ} {X e} (h:WL w X e) (p:∀Y,0<w Y):ContDiffAt ℝ 2 w X:=by
 obtain⟨g,l,a,-⟩:=h
 exact(a.exp.congr (Filter.Eventually.of_forall fun Y=>Real.exp_log (p Y))).cd
noncomputable def Er (q:ℕ) (ε:ℝ) (x y:Pt):ℝ:=Real.exp (q*(Real.log ε+(Real.log (nn y)-Real.log (nn x))))
noncomputable def Cs (T:ℝ) (s h:Pt→ℝ) (x y:Pt):ℝ:=Real.exp (T*(s x-s y))+Real.exp (T*(h x-h y))
section
variable(q:ℕ) (ε T:ℝ) (s h:Pt→ℝ)
noncomputable def o1 (x y w:Pt):ℝ:=(1+(Er q ε x y+Er q ε x w))⁻¹
noncomputable def o2 (x y w:Pt):ℝ:=(1+((Er q ε x y+Er q ε x w)+(Er q ε y x+Er q ε y w))+(Cs T s h x y+Cs T s h y x))⁻¹
noncomputable def o3 (x y w:Pt):ℝ:=(1+(((Er q ε x y+Er q ε x w)+(Er q ε y x+Er q ε y w))+(Er q ε w x+Er q ε w y))+(((Cs T s h x y+Cs T s h y x)+(Cs T s h x w+Cs T s h w x))+(Cs T s h y w+Cs T s h w y)))⁻¹
end
variable{q:ℕ} {ε T:ℝ} {s h:Pt→ℝ}
lemma Er_pos (x y):0<Er q ε x y:=Real.exp_pos _
lemma Cs_pos (x y):0<Cs T s h x y:=by unfold Cs; positivity
lemma Er_self (e0:0<ε) (e1:ε≤1) (x):Er q ε x x≤1:=by
 unfold Er; rw[sub_self,add_zero,Real.exp_le_one_iff]
 exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (Real.log_nonpos e0.le e1)
lemma Cs_self (x):Cs T s h x x=2:=by unfold Cs; simp; norm_num
lemma o1_bd (x y w):0<o1 q ε x y w∧o1 q ε x y w≤1:=by
 have:=Er_pos (q:=q) (ε:=ε) x y; have:=Er_pos (q:=q) (ε:=ε) x w
 unfold o1; exact⟨by positivity,inv_le_one_of_one_le₀ (by linarith)⟩
lemma o2_bd (x y w):0<o2 q ε T s h x y w∧o2 q ε T s h x y w≤1:=by
 have:=Er_pos (q:=q) (ε:=ε) x y; have:=Er_pos (q:=q) (ε:=ε) x w; have:=Er_pos (q:=q) (ε:=ε) y x; have:=Er_pos (q:=q) (ε:=ε) y w
 have:=Cs_pos (T:=T) (s:=s) (h:=h) x y; have:=Cs_pos (T:=T) (s:=s) (h:=h) y x
 unfold o2; exact⟨by positivity,inv_le_one_of_one_le₀ (by linarith)⟩
lemma o3_bd (x y w):0<o3 q ε T s h x y w∧o3 q ε T s h x y w≤1:=by
 have:=Er_pos (q:=q) (ε:=ε) x y; have:=Er_pos (q:=q) (ε:=ε) x w; have:=Er_pos (q:=q) (ε:=ε) y x; have:=Er_pos (q:=q) (ε:=ε) y w
 have:=Er_pos (q:=q) (ε:=ε) w x; have:=Er_pos (q:=q) (ε:=ε) w y
 have:=Cs_pos (T:=T) (s:=s) (h:=h) x y; have:=Cs_pos (T:=T) (s:=s) (h:=h) y x
 have:=Cs_pos (T:=T) (s:=s) (h:=h) x w; have:=Cs_pos (T:=T) (s:=s) (h:=h) w x
 have:=Cs_pos (T:=T) (s:=s) (h:=h) y w; have:=Cs_pos (T:=T) (s:=s) (h:=h) w y
 unfold o3; exact⟨by positivity,inv_le_one_of_one_le₀ (by linarith)⟩
lemma soft_SF {ζ β:Pt→ℝ} (z0:∀x,0≤ζ x) (b0:∀x,0≤β x) (e0:0<ε) (e1:ε≤1):SF ζ β (o1 q ε) (o2 q ε T s h) (o3 q ε T s h) (1/7):=by
 have cmp:∀A B:ℝ,0<A→ 0<B→ B≤7*A→ 1/7*A⁻¹≤B⁻¹:=fun A B a b h=>by rw[one_div,←mul_inv]; exact inv_anti₀ b h
 refine⟨z0,b0,fun _ _ _=>(o1_bd _ _ _).1.le,fun _ _ _=>(o2_bd _ _ _).1.le,fun _ _ _=>(o3_bd _ _ _).1.le,fun x y w=>?_,fun x y w=>?_,fun x y w=>?_,fun x y w=>?_,fun p r d _ _ _=>?_,fun p r d _ _ _=>?_⟩
 ·unfold o1; congr 1; ring
 ·unfold o2; congr 1; ring
 ·unfold o3; congr 1; ring
 ·unfold o3; congr 1; ring
 all_goals
  have a1:=Er_pos (q:=q) (ε:=ε) p r; have a2:=Er_pos (q:=q) (ε:=ε) p d; have a3:=Er_self (q:=q) e0 e1 p; have a4:=Er_pos (q:=q) (ε:=ε) p p
  have a5:=Er_pos (q:=q) (ε:=ε) r p; have a6:=Er_pos (q:=q) (ε:=ε) r d
  have a7:=Cs_pos (T:=T) (s:=s) (h:=h) p r; have a8:=Cs_pos (T:=T) (s:=s) (h:=h) r p
 ·unfold o1 o2; rw[Cs_self]
  exact cmp _ _ (by positivity) (by positivity) (by linarith)
 ·unfold o2 o3; rw[Cs_self]
  exact cmp _ _ (by positivity) (by positivity) (by linarith)
lemma soft_small {K:ℝ} {x y w:Pt} (e0:0<ε) (e1:ε≤1) (hq:2≤ q) (nx:0<nn x) (ny:0<nn y) (nw:0<nn w) (K0:0<K) (h1:Er q ε x y≤K⁻¹) (h2:Er q ε x w≤K⁻¹) :
  K*(nn x)⁻¹≤(ε^2)⁻¹*(K*(nn y)⁻¹)+3*ε^(q-2)/(nn x+nn y+nn w):=by
 have T0:0≤3*ε^(q-2)/(nn x+nn y+nn w):=by positivity
 rcases le_or_gt (ε^2*nn y) (nn x) with c | c
 ·have:(nn x)⁻¹≤(ε^2)⁻¹*(nn y)⁻¹:=by rw[←mul_inv]; exact inv_anti₀ (by positivity) c
  have:=mul_le_mul_of_nonneg_left this K0.le; linarith
 ·
  have ee:∀t:Pt,0<nn t→ Er q ε x t=(ε*(nn t/nn x))^q:=fun t ht=>by unfold Er; rw[←Real.log_div ht.ne' nx.ne',←Real.log_mul e0.ne' (by positivity),←pow_exp (by positivity)]
  have key:∀t:Pt,0<nn t→ Er q ε x t≤K⁻¹→ nn x≤ε^2*nn t→ nn x+nn y+nn w≤3*nn t→ K*(nn x)⁻¹≤3*ε^(q-2)/(nn x+nn y+nn w):=fun t ht h h' h''=>by
   rw[ee t ht] at h
   have K1:K≤((ε*(nn t/nn x))^q)⁻¹:=by rw[←inv_inv K]; exact inv_anti₀ (by positivity) h
   set r:=nn t/nn x with hr
   have r0:0<r:=by positivity
   have r1:1≤ε^2*r:=by rw[hr,←mul_div_assoc,le_div_iff₀ nx,one_mul]; exact h'
   have e2:(nn x)⁻¹=r*(nn t)⁻¹:=by rw[hr]; field_simp
   have a:((ε*r)^q)⁻¹*r≤ε^(q-2):=by
    obtain⟨n,rfl⟩:∃n,q=n+2:=⟨q-2,by omega⟩
    rw[inv_mul_le_iff₀ (by positivity),Nat.add_sub_cancel]
    have b1:1≤ε*r*ε:=by linarith
    have b2:1≤(ε*r*ε)^(n+1):=one_le_pow₀ b1
    have b3:(ε*r)^(n+2)*ε^n=(ε*r*ε)^(n+1)*r:=by rw[mul_pow (ε*r) ε (n+1),pow_succ (ε*r) (n+1),pow_succ ε n]; ring
    rw[b3]; exact le_mul_of_one_le_left r0.le b2
   calc
    K*(nn x)⁻¹≤((ε*r)^q)⁻¹*(nn x)⁻¹:=mul_le_mul_of_nonneg_right K1 (inv_pos.2 nx).le
    _=((ε*r)^q)⁻¹*r*(nn t)⁻¹:=by rw[e2]; ring
    _≤ε^(q-2)*(nn t)⁻¹:=mul_le_mul_of_nonneg_right a (inv_pos.2 ht).le
    _≤_:=by
     rw[←div_eq_mul_inv,div_le_div_iff₀ ht (by positivity)]; have:0<ε^(q-2):=by positivity
     nlinarith
  have e21:ε^2≤1:=pow_le_one₀ e0.le e1
  have xy:nn x≤ nn y:=c.le.trans (mul_le_of_le_one_left ny.le e21)
  have R0:0≤(ε^2)⁻¹*(K*(nn y)⁻¹):=by positivity
  rcases le_total (nn w) (nn y) with h | h
  ·have:=key y ny h1 c.le (by linarith); linarith
  ·have:=key w nw h2 (c.le.trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))) (by linarith); linarith
end FV
end
section
namespace FV
noncomputable def pz (t:ℝ):ℝ:=max t 0
lemma pz_nonneg (t):0≤ pz t:=le_max_right _ _
noncomputable def kb (a u:ℝ):ℝ:=pz (1-16/a^2*u)^3
lemma kb_far {a u:ℝ} (ha:0<a) (h:a^2/16≤ u):kb a u=0:=by
 unfold kb pz
 have:1≤16/a^2*u:=by rw[div_mul_eq_mul_div,le_div_iff₀ (by positivity)]; linarith
 rw[max_eq_right (by linarith)]; norm_num
noncomputable def Geo.Om {ε δ:ℝ} (G:Geo ε δ) (L hs:ℝ) (x:Pt):ℝ:=
 G.a^2/48*(1-SP G.M fun m k=>kb G.a (d2 G.θ G.a m k (zc x)+(-G.rad m (Hf L G.θ x)^2+G.a^2/(8*hs^3)*pz (Hf L G.θ x-L/(2*G.θ))^3)))-G.a^2/48*pz (-(L/(2*G.θ))-Hf L G.θ x)^3
lemma HasGL.line {f:Cf→ℝ} {X g l} (h:HasGL f X g l) {v:Cf} {c:ℝ} (hf:∀t:ℝ,f (X+t•v)=f X+c*t):ip g v=c:=by
 rw[←h.gr]
 have h1:HasDerivAt (fun t:ℝ=>X+t•v) v 0:=by simpa using((hasDerivAt_id (0:ℝ)).smul_const v).const_add X
 have d:HasFDerivAt f (fderiv ℝ f X) (X+(0:ℝ)•v):=by rw[zero_smul,add_zero]; exact(h.cd.differentiableAt (by norm_num)).hasFDerivAt
 have h2:=d.comp_hasDerivAt (0:ℝ) h1
 have h3:HasDerivAt (fun t:ℝ=>f X+c*t) c 0:=by simpa using((hasDerivAt_id (0:ℝ)).const_mul c).const_add (f X)
 exact h2.unique (h3.congr_of_eventuallyEq (.of_forall hf))
variable{ε δ:ℝ} {G:Geo ε δ} {L hs lam:ℝ} {X:Cf} {i:Fin 3} {w:ℂ}
lemma Geo.a12 (G:Geo ε δ):G.a≤1/10^12:=by have:=G.aR; have:=G.R1; have:=G.ha; linarith
lemma Om_far (hs0:0<hs) (L0:0<L) {x:Pt} (h:L/(2*G.θ)+hs≤Hf L G.θ x):G.Om L hs x=G.a^2/48:=by
 have a0:=G.ha; have t0:=G.hθ; have H0:0<L/(2*G.θ):=by positivity
 have z:(fun m k=>kb G.a (d2 G.θ G.a m k (zc x)+(-G.rad m (Hf L G.θ x)^2+G.a^2/(8*hs^3)*pz (Hf L G.θ x-L/(2*G.θ))^3)))=fun _ _=>0:=by
  funext m k; refine kb_far a0 ?_
  have r:=(G.rad_bd m (Hf L G.θ x)).1; have r0:=G.rad_pos m (Hf L G.θ x)
  have:G.rad m (Hf L G.θ x)^2≤(G.a/10^5)^2:=pow_le_pow_left₀ r0.le r 2
  have d0:0≤ d2 G.θ G.a m k (zc x):=by unfold d2; positivity
  have p:hs^3≤ pz (Hf L G.θ x-L/(2*G.θ))^3:=pow_le_pow_left₀ hs0.le ((by linarith:hs≤Hf L G.θ x-L/(2*G.θ)).trans (le_max_left _ _)) 3
  have p2:=mul_le_mul_of_nonneg_left p (show 0≤G.a^2/(8*hs^3) by positivity)
  have e:G.a^2/(8*hs^3)*hs^3=G.a^2/8:=by field_simp
  have:=sq_pos_of_pos a0; linarith
 unfold Geo.Om; rw[z]
 have:pz (-(L/(2*G.θ))-Hf L G.θ x)=0:=max_eq_right (by linarith)
 rw[this]; unfold SP; simp
lemma At0.crd (A:At0 G lam (lam•X i) w) (hχ:|L-G.θ*Hf L G.θ (lam•X i)|≤1):∃(gh:Cf) (lh:ℝ) (e:Cf) (gv:ℤ×ℤ→ Cf),HasGL (fun Y=>Hf L G.θ (lam•Y i)) X gh lh∧|lh|≤1/100∧9/10≤ ip gh gh∧ip gh gh≤21/10 ∧
  ip e e=1∧99/100≤ ip gh e∧ip gh e≤101/100∧∀p∈Bx G.K,HasGL (fun Y=>G.dd w (lam•Y i) p) X (gv p) (2*G.mu lam w p)∧ip (gv p) (gv p)=4*G.mu lam w p*G.dd w (lam•X i) p∧ip (gv p) e=0 ∧
   99/100≤G.mu lam w p∧G.mu lam w p≤101/100:=by
 have hz:zc (lam•X i)≠0:=by rw[A.hw]; exact Complex.exp_ne_zero _
 have t0:=G.hθ; have t1:=G.th1; have d1:=G.d1; have d0:=G.δ0
 have mm:=abs_le.1 A.hm
 obtain⟨gs,gh,-,h2,-,-,h5⟩:=coordS (L:=L) t0 hz
 choose g k1 k2 using fun p=>d2_GL t0 G.a (G.pm w p) (G.pk w p) (lam•X) i
 set m:=lam^2/(G.θ^2*FV.nq (lam•X i)) with hm
 have n0:=nq_pos hz
 have add2:∀(t:ℝ) (Y:Cf) (c:Fin 3),(lam•(Y+t•eb (i,2)) i) c=(lam•Y i) c+if c=2 then lam*t else 0:=fun t Y c=>by
  unfold eb; simp only[Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul,EuclideanSpace.single_apply,eq_comm (a:=c)]
  split_ifs<;>ring
 have zc2:∀(t:ℝ),zc (lam•(X+t•eb (i,2)) i)=zc (lam•X i):=fun t=>by unfold zc; rw[add2,add2]; simp
 have nq2:∀(t:ℝ),FV.nq (lam•(X+t•eb (i,2)) i)=FV.nq (lam•X i):=fun t=>by rw[←zc_norm,zc2,zc_norm]
 have s:lam/(G.θ*Real.sqrt (FV.nq (lam•X i)))=Real.sqrt m:=by rw[hm,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq A.l0.le,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq t0.le]
 have m1:(99/100)^2≤ m:=by linarith
 have m2:m≤(101/100)^2:=by linarith
 refine⟨gh,_,eb (i,2),fun p=>lam•g p,h2,?_,?_,?_,by rw[ip_ebb,if_pos rfl],?_,?_,fun p hp=>⟨(k1 p).dil.el (by unfold Geo.mu; ring),?_,?_,?_,?_⟩⟩
 ·have:=bmul (show |m*G.θ|≤1/1000 by rw[abs_of_nonneg (by positivity)]; have:=mul_le_mul m2 t1 t0.le (by positivity); linarith) hχ
  rw[abs_neg,abs_div,abs_two]; linarith
 ·rw[h5]; have:=mul_nonneg (show 0≤ m by linarith) (sq_nonneg (L-G.θ*Hf L G.θ (lam•X i))); linarith
 ·rw[h5]; have q:(L-G.θ*Hf L G.θ (lam•X i))^2≤1:=by rw[sq_le_one_iff_abs_le_one]; exact hχ
  have:=mul_le_mul m2 (add_le_add_right q 1) (by positivity) (by positivity); linarith
 ·rw[h2.line (v:=eb (i,2)) (c:=Real.sqrt m)]
  ·exact Real.le_sqrt_of_sq_le m1
  ·intro t; unfold Hf; rw[nq2,add2,if_pos rfl,←s]; have:=Real.sqrt_pos.2 n0; field_simp; ring
 ·rw[h2.line (v:=eb (i,2)) (c:=Real.sqrt m)]
  ·exact Real.sqrt_le_iff.2 ⟨by norm_num,m2⟩
  ·intro t; unfold Hf; rw[nq2,add2,if_pos rfl,←s]; have:=Real.sqrt_pos.2 n0; field_simp; ring
 ·show ip (lam•g p) (lam•g p)=_
  rw[ip_smul_left,ip_smul_right,k2]; unfold Geo.mu Geo.dd; simp only[Pi.smul_apply]; ring
 ·refine((k1 p).dil (lam:=lam) (X:=X)).line fun t=>?_
  simp only[Pi.smul_apply]; rw[zc2,zero_mul,add_zero]
 ·have:=(abs_le.1 (A.mu_bd hp)).1; linarith
 ·have:=(abs_le.1 (A.mu_bd hp)).2; linarith
end FV
end
section
namespace FV
lemma pz3 (x:ℝ):HasDerivAt (fun x=>pz x^3) (3*pz x^2) x∧HasDerivAt (fun x=>3*pz x^2) (6*pz x) x:=pos3 x
lemma pz_ct:Continuous pz:=by unfold pz; fun_prop
lemma om_num {a ρ W k1 k2 F1 F2 μ v lh hh pf Q:ℝ} (a0:0<a) (a1:a≤1/10^12) (Q0:0≤Q) (hQ:Q≤2*(4*μ*v)+2*(k1*(k1*hh))) (v0:0≤ v)
  (hm:99/100≤μ∧μ≤101/100) (h1:9/10≤ hh) (h2:hh≤21/10) (h3:|lh|≤1/100) (k10:0≤ k1) (k11:k1≤2*a^2) (k22:|k2|≤2*a^2)
  (W0:0≤W) (W1:W≤1) (r0:0≤ρ) (r1:ρ≤ a/10^5) (hW:W=0∨v≤(1-W)*a^2/16+ρ^2)
  (p0:0≤ pf) (p1:pf≤2) (hF1:F1=a^2/16*pf^2) (hF2:F2 = -(a^2/8*pf)) :
  |W^2*(2*μ+(k1*lh+1/2*k2*hh))+1/2 * -(32/a^2*W)*Q+(F1*lh+1/2*F2*hh)|≤10∧(W=0∨Q≤1/10)∧F1≤1/10 ∧
  (95/100≤W→ 1≤W^2*(2*μ+(k1*lh+1/2*k2*hh))+1/2 * -(32/a^2*W)*Q+(F1*lh+1/2*F2*hh)):=by
 have a2:0<a^2:=by positivity
 have a3:a^2≤1/10^24:=by have:=pow_le_pow_left₀ a0.le a1 2; linarith
 have r2:ρ^2≤ a^2/10^10:=by have:=pow_le_pow_left₀ r0 r1 2; linarith
 have W2:W^2≤1:=pow_le_one₀ W0 W1
 have W20:0≤W^2:=sq_nonneg W
 have k12:k1^2≤4*a^2*a^2:=by have:=pow_le_pow_left₀ k10 k11 2; linarith
 have GG:Q≤81/10*v+5*k1^2:=by have:=mul_le_mul_of_nonneg_right hm.2 v0; have:=mul_le_mul_of_nonneg_left h2 (mul_nonneg k10 k10); have:=sq_nonneg k1; linarith
 have k13:k1^2≤ a^2/10^10:=by have:=mul_le_mul_of_nonneg_left a3 a2.le; linarith
 have WG:0≤1/2*(32/a^2*W)*Q∧1/2*(32/a^2*W)*Q≤81/10*(W*(1-W))+1/1000:=by
  refine⟨by positivity,?_⟩
  rcases hW with h | h
  ·rw[h]; norm_num
  ·have b:W*Q≤W*(81/10*((1-W)*a^2/16+ρ^2)+5*k1^2):=mul_le_mul_of_nonneg_left (GG.trans (by linarith)) W0
   have b2:W*(81/10*ρ^2+5*k1^2)≤1*(81/10*ρ^2+5*k1^2):=mul_le_mul_of_nonneg_right W1 (by positivity)
   have e:1/2*(32/a^2*W)*Q=(16*(W*Q))/a^2:=by field_simp; ring
   rw[e,div_le_iff₀ a2]; linarith
 have hhb:|hh|≤21/10:=by rw[abs_le]; constructor<;>linarith
 have k3:|k1*lh+1/2*k2*hh|≤1/1000:=by
  have:=badd (bmul (show |k1|≤2*a^2 by rw[abs_of_nonneg k10]; exact k11) h3) (bmul (bmul (show |(1/2:ℝ)|≤1/2 by rw[abs_of_pos]<;>norm_num) k22) hhb)
  linarith
 have pf2:pf^2≤2^2:=pow_le_pow_left₀ p0 p1 2
 have F10:0≤F1:=by rw[hF1]; positivity
 have F11:F1≤ a^2/4:=by rw[hF1]; have:=mul_le_mul_of_nonneg_left pf2 a2.le; linarith
 have F3:|F1*lh+1/2*F2*hh|≤1/1000:=by
  have f2:|F2|≤ a^2/4:=by rw[hF2,abs_neg,abs_of_nonneg (by positivity)]; have:=mul_le_mul_of_nonneg_left p1 a2.le; linarith
  have:=badd (bmul (show |F1|≤ a^2/4 by rw[abs_of_nonneg F10]; exact F11) h3) (bmul (bmul (show |(1/2:ℝ)|≤1/2 by rw[abs_of_pos]<;>norm_num) f2) hhb)
  linarith
 obtain⟨x1,x2⟩:=abs_le.1 k3; obtain⟨y1,y2⟩:=abs_le.1 F3
 have m1:W^2*(197/100)≤W^2*(2*μ+(k1*lh+1/2*k2*hh)):=mul_le_mul_of_nonneg_left (by linarith) W20
 have m2:W^2*(2*μ+(k1*lh+1/2*k2*hh))≤1*3:=mul_le_mul W2 (by linarith) (by linarith) (by norm_num)
 have ww:W*(1-W)≤1/4:=by nlinarith[sq_nonneg (W-1/2)]
 have neg:1/2 * -(32/a^2*W)*Q = -(1/2*(32/a^2*W)*Q):=by ring
 rw[neg]
 obtain⟨z1,z2⟩:=WG
 have m1':0≤W^2*(197/100):=by positivity
 have Qb:W=0∨Q≤1/10:=hW.imp id fun h=>by
  have:(1-W)*a^2≤1*a^2:=mul_le_mul_of_nonneg_right (by linarith only[W0]) a2.le
  linarith only[this,h,GG,k13,r2,a3,a2]
 have fb:F1≤1/10:=by linarith only[F11,a3]
 generalize W^2*(2*μ+(k1*lh+1/2*k2*hh))=P at *
 generalize 1/2*(32/a^2*W)*Q=R at *
 generalize F1*lh+1/2*F2*hh=S at *
 refine⟨by rw[abs_le]; constructor<;>linarith only[m1,m1',m2,z1,z2,ww,y1,y2],Qb,fb,fun hw=>?_⟩
 have w2:(95/100)*W≤W^2:=by rw[pow_two]; exact mul_le_mul_of_nonneg_right hw W0
 have e:W*(1-W)=W-W^2:=by ring
 linarith only[m1,z2,y1,w2,e,hw]
lemma om_floor {a W pf O:ℝ} (a0:0<a) (W0:0≤W) (p0:0≤ pf) (p1:pf≤2) (hO:O=a^2/48*(1-W^3)-a^2/48*pf^3) (hw:W<95/100) (h:O≤ a^2/800):a^2/200≤ a^2/16*pf^2:=by
 have a2:0<a^2:=by positivity
 have w3:W^3≤(95/100)^3:=pow_le_pow_left₀ W0 hw.le 3
 rw[hO] at h
 have q:8/100≤ pf^3:=by
  by_contra hc; push Not at hc
  have:=mul_lt_mul_of_pos_left hc a2; have:=mul_le_mul_of_nonneg_left w3 a2.le; linarith
 have q3:8/100≤ pf^2:=by
  by_contra hc; push Not at hc
  have:pf≤3/10:=by by_contra hh; push Not at hh; have:=mul_self_lt_mul_self (by norm_num) hh; linarith
  have:=mul_le_mul this hc.le (sq_nonneg pf) (by norm_num)
  linarith
 have:=mul_le_mul_of_nonneg_left q3 a2.le; linarith
lemma grad_low {gv gh e:Cf} {A B:ℝ} (A0:0≤A) (he:ip e e=1) (h1:ip gv e=0) (h2:99/100≤ ip gh e) (h3:ip gh gh≤21/10) (B0:0≤B) :
  0≤ ip (A•gv+B•gh) e∧9/10*B^2≤ ip (A•gv+B•gh) (A•gv+B•gh)∧1/10*(A^2*ip gv gv)≤ ip (A•gv+B•gh) (A•gv+B•gh):=by
 set g:=A•gv+B•gh with hg
 have e1:ip g e=B*ip gh e:=by rw[hg,ip_add_left,ip_smul_left,ip_smul_left,h1]; ring
 have a:=ip_cs g e; rw[he,e1,mul_one] at a
 have b:9/10*B^2≤ ip g g:=by
  refine le_trans ?_ a; rw[mul_pow]
  have:=pow_le_pow_left₀ (by norm_num) h2 2
  have:=mul_le_mul_of_nonneg_left this (sq_nonneg B); have:=sq_nonneg B; linarith
 refine⟨by rw[e1]; exact mul_nonneg B0 (by linarith),b,?_⟩
 have c:=ip_two g (-(B•gh))
 have e2:g + -(B•gh)=A•gv:=by rw[hg]; abel
 have e3:ip (-(B•gh)) (-(B•gh))=B^2*ip gh gh:=by rw[←neg_smul,ip_smul_left,ip_smul_right]; ring
 rw[e2,e3,ip_smul_left,ip_smul_right] at c
 have:=mul_le_mul_of_nonneg_left h3 (sq_nonneg B); have:=sq_nonneg B; linarith
end FV
end
section
namespace FV
variable{ε δ:ℝ} {G:Geo ε δ} {L hs lam:ℝ} {X:Cf} {i:Fin 3} {w:ℂ}
noncomputable def Geo.kk (G:Geo ε δ) (L hs:ℝ) (m:ℤ) (t:ℝ):ℝ:=-G.rad m t^2+G.a^2/(8*hs^3)*pz (t-L/(2*G.θ))^3
noncomputable def Geo.kk1 (G:Geo ε δ) (L hs:ℝ) (m:ℤ) (t:ℝ):ℝ:=-(2*G.rad m t*G.rad1 m t)+G.a^2/(8*hs^3)*(3*pz (t-L/(2*G.θ))^2)
noncomputable def Geo.kk2 (G:Geo ε δ) (L hs:ℝ) (m:ℤ) (t:ℝ):ℝ:=-(2*(G.rad1 m t*G.rad1 m t+G.rad m t*G.rad2 m t))+G.a^2/(8*hs^3)*(6*pz (t-L/(2*G.θ)))
noncomputable def Geo.rmin (G:Geo ε δ):ℝ:=G.R*Real.exp (-(2/(G.a^2*G.c)))
lemma Geo.rmin_pos (G:Geo ε δ):0<G.rmin:=by have:=G.R0; unfold Geo.rmin; positivity
lemma Geo.rmin_le (G:Geo ε δ) (m t):G.rmin≤G.rad m t:=by
 have a0:=G.ha; obtain⟨c0,c1⟩:=G.c_bd; obtain⟨al,-⟩:=G.al_bd m; obtain⟨r1,-,-⟩:=G.rr_bd t
 unfold Geo.rmin Geo.rad
 refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) G.R0.le
 refine(div_le_self (G.be_pos m).le r1).trans ?_
 unfold Geo.be; rw[div_le_div_iff₀ (by positivity) (by positivity)]
 have:=mul_le_mul_of_nonneg_left al (show 0≤G.a^2*G.c by positivity); linarith
lemma Geo.kk_d1 (G:Geo ε δ) (L hs m t):HasDerivAt (G.kk L hs m) (G.kk1 L hs m t) t:=by
 have h1:HasDerivAt (fun t=>t-L/(2*G.θ)) 1 t:=(hasDerivAt_id' t).sub_const _
 refine(((G.rad_d1 m t).fun_pow 2).fun_neg.add ((((pz3 _).1.comp t h1)).const_mul (G.a^2/(8*hs^3)))).congr_deriv ?_
 unfold Geo.kk1; push_cast; ring
lemma Geo.kk_d2 (G:Geo ε δ) (L hs m t):HasDerivAt (G.kk1 L hs m) (G.kk2 L hs m t) t:=by
 have h1:HasDerivAt (fun t=>t-L/(2*G.θ)) 1 t:=(hasDerivAt_id' t).sub_const _
 refine((((G.rad_d1 m t).const_mul 2).mul (G.rad_d2 m t)).fun_neg.add ((((pz3 _).2.comp t h1)).const_mul (G.a^2/(8*hs^3)))).congr_deriv ?_
 unfold Geo.kk2; ring
lemma Geo.kk_ct (G:Geo ε δ) (L hs m):Continuous (G.kk2 L hs m):=by
 have a:=G.rad_ct m
 have b:Continuous (G.rad1 m):=continuous_iff_continuousAt.2 fun t=>(G.rad_d2 m t).continuousAt
 have c:Continuous (G.rad m):=continuous_iff_continuousAt.2 fun t=>(G.rad_d1 m t).continuousAt
 have d:=pz_ct
 unfold Geo.kk2; fun_prop
lemma Geo.kk_bd (G:Geo ε δ) {L hs:ℝ} (hs1:1≤ hs) (m:ℤ) {t:ℝ} (ht:t≤L/(2*G.θ)+2*hs) :
  0≤G.kk1 L hs m t∧G.kk1 L hs m t≤2*G.rad m t * |G.rad1 m t| + 3/2*G.a^2/hs∧G.kk1 L hs m t≤2*G.a^2∧|G.kk2 L hs m t|≤2*G.a^2 ∧
   (G.rad m t^2/2≤G.a^2/(8*hs^3)*pz (t-L/(2*G.θ))^3→ 3/4*G.rad m t^2/hs≤G.kk1 L hs m t):=by
 have a0:=G.ha; have hs0:0<hs:=by linarith
 obtain⟨b1,b2,b3⟩:=G.rad_bd m t; have b0:=G.rad_pos m t
 have r1:G.rad1 m t≤0:=by
  have:=(G.rr1_bd t).2.2; have:=G.t0; have:=G.hθ; have:=MM_pos (G.θ*t); have:=G.be_pos m; have:=G.R0
  have h:G.rr1 t≤0:=by
   have:0≤G.τ0*(G.θ*MM (G.θ*t)):=by positivity
   linarith
  unfold Geo.rad1
  refine mul_nonpos_of_nonneg_of_nonpos G.R0.le (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (G.be_pos m).le h) (sq_nonneg _)))
 set p:=pz (t-L/(2*G.θ)) with hp
 have p0:0≤ p:=pz_nonneg _
 have p1:p≤2*hs:=max_le (by linarith) (by linarith)
 set v:=G.a^2/(8*hs^3) with hv
 have v0:0<v:=by positivity
 have e1:v*(3*(2*hs)^2)=3/2*G.a^2/hs:=by rw[hv]; field_simp; ring
 have e2:v*(6*(2*hs))=3/2*G.a^2/hs^2:=by rw[hv]; field_simp; ring
 have q1:v*(3*p^2)≤3/2*G.a^2/hs:=by rw[←e1]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p0 p1 2) (by norm_num)) v0.le
 have q2:v*(6*p)≤3/2*G.a^2/hs^2:=by rw[←e2]; exact mul_le_mul_of_nonneg_left (by linarith) v0.le
 have q3:3/2*G.a^2/hs≤3/2*G.a^2:=div_le_self (by positivity) hs1
 have q4:3/2*G.a^2/hs^2≤3/2*G.a^2:=div_le_self (by positivity) (one_le_pow₀ hs1)
 have q5:0≤ v*(3*p^2):=by positivity
 have q6:0≤ v*(6*p):=by positivity
 have ab:|G.rad1 m t| = -G.rad1 m t:=abs_of_nonpos r1
 have s1:G.rad m t * |G.rad1 m t|≤G.a/10^5*(G.a/10^5):=mul_le_mul b1 b2 (abs_nonneg _) (by positivity)
 have s0:0≤G.rad m t * |G.rad1 m t|:=by positivity
 have ka:G.kk1 L hs m t=2*(G.rad m t * |G.rad1 m t|)+v*(3*p^2):=by unfold Geo.kk1; rw[ab]; ring
 have a2:0<G.a^2:=by positivity
 refine⟨by rw[ka]; linarith,by rw[ka]; linarith,by rw[ka]; linarith only[s1,q1,q3,a2],?_,fun h=>?_⟩
 ·have r:|G.rad m t|≤G.a/10^5:=by rw[abs_of_pos b0]; exact b1
  have:=badd ((abs_neg _).le.trans (bmul abs_two.le (badd (bmul b2 b2) (bmul r b3)))) (show |v*(6*p)|≤3/2*G.a^2 by rw[abs_of_nonneg q6]; linarith)
  unfold Geo.kk2; exact this.trans (by linarith only[a2])
 ·rw[ka]
  have:v*p^3≤ v*p^2*(2*hs):=by have:=mul_le_mul_of_nonneg_left p1 (show 0≤ v*p^2 by positivity); linarith
  have:3/4*G.rad m t^2/hs≤ v*(3*p^2):=by rw[div_le_iff₀ hs0]; linarith
  linarith
lemma dw_d (a:ℝ) (ha:0<a) (u:ℝ):HasDerivAt (fun u=>a^2/48*(1-kb a u)) (pz (1-16/a^2*u)^2) u∧HasDerivAt (fun u=>pz (1-16/a^2*u)^2) (-(32/a^2*pz (1-16/a^2*u))) u:=by
 have h1:HasDerivAt (fun u=>1-16/a^2*u) (-(16/a^2)) u:=(((hasDerivAt_id' u).const_mul (16/a^2)).const_sub 1).congr_deriv (by ring)
 constructor
 ·refine((((pz3 _).1.comp u h1).const_sub 1).const_mul (a^2/48)).congr_deriv ?_
  field_simp; norm_num
 ·refine(((pz3 _).2.comp u h1).const_mul (1/3)).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun u=>?_)
  ·ring
  ·simp only[Function.comp]; ring
lemma fl_d (c H t:ℝ):HasDerivAt (fun t=>-(c*pz (-H-t)^3)) (3*c*pz (-H-t)^2) t∧HasDerivAt (fun t=>3*c*pz (-H-t)^2) (-(6*c*pz (-H-t))) t:=by
 have h1:HasDerivAt (fun t=>-H-t) (-1) t:=(hasDerivAt_id' t).const_sub (-H)
 constructor
 ·exact((((pz3 _).1.comp t h1).const_mul c).fun_neg).congr_deriv (by ring)
 ·refine(((pz3 _).2.comp t h1).const_mul c).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun u=>?_)
  ·ring
  ·simp only[Function.comp]; ring
lemma Om_ev (hs0:0<hs) (A:At0 G lam (lam•X i) w) (cH:ContinuousAt (fun Y:Cf=>Hf L G.θ (lam•Y i)) X) :
  ∃p0∈Bx G.K,∀ᶠ Y:Cf in nhds X,G.Om L hs (lam•Y i)=G.a^2/48*(1-kb G.a (G.dd w (lam•Y i) p0+G.kk L hs (G.pm w p0) (Hf L G.θ (lam•Y i)))) + -(G.a^2/48*pz (-(L/(2*G.θ))-Hf L G.θ (lam•Y i))^3):=by
 classical
 obtain⟨p0,h0,far⟩:=A.nearest
 have a0:=G.ha
 have big:∀m v t,G.a^2/5≤ v→ kb G.a (v+(-G.rad m t^2+G.a^2/(8*hs^3)*pz (t-L/(2*G.θ))^3))=0:=fun m v t h=>by
  refine kb_far a0 ?_
  have:G.rad m t^2≤(G.a/10^5)^2:=pow_le_pow_left₀ (G.rad_pos m t).le (G.rad_bd m t).1 2
  have:0≤G.a^2/(8*hs^3)*pz (t-L/(2*G.θ))^3:=mul_nonneg (by positivity) (pow_nonneg (pz_nonneg _) 3)
  have:=sq_pos_of_pos a0; linarith
 have c:∀p,Continuous fun Y:Cf=>G.dd w (lam•Y i) p:=fun p=>by
  have:Continuous fun Y:Cf=>zc (lam•Y i):=zc_cont.comp ((continuous_apply i).const_smul lam)
  unfold Geo.dd d2; exact((this.sub continuous_const).norm.pow 2).div_const _
 have ev:∀ᶠ Y:Cf in nhds X,∀p∈Bx G.K,p≠p0→ G.a^2/5≤G.dd w (lam•Y i) p:=by
  rw[Filter.eventually_all_finset]; intro p hp
  by_cases h:p=p0
  ·exact .of_forall fun Y hh=>absurd h hh
  ·have:G.a^2/5<G.dd w (lam•X i) p:=by
    have f:=far p hp h
    have:=pow_le_pow_left₀ (by positivity) f 2
    rw[Real.sq_sqrt (by unfold Geo.dd d2; positivity)] at this
    have:=sq_pos_of_pos a0; linarith
   exact((c p).continuousAt.eventually (lt_mem_nhds this)).mono fun Y hY _=>hY.le
 refine⟨p0,h0,?_⟩
 filter_upwards[ev,Geo.ev A.hw] with Y h1 h2
 unfold Geo.Om
 rw[h2 (fun m v=>kb G.a (v+(-G.rad m (Hf L G.θ (lam•Y i))^2+G.a^2/(8*hs^3)*pz (Hf L G.θ (lam•Y i)-L/(2*G.θ))^3))) fun m v hv=>big _ _ _ (by
  have:=G.aR; have:=mul_self_le_mul_self (by positivity) this; have:=sq_pos_of_pos a0; linarith)]
 rw[Finset.sum_eq_single p0 (fun p hp hne=>big _ _ _ (h1 p hp hne)) (fun h=>absurd h0 h)]
 unfold Geo.kk; ring
end FV
end
section
namespace FV
variable{ε δ:ℝ} {G:Geo ε δ} {L hs lam:ℝ} {X:Cf} {i:Fin 3} {w:ℂ}
lemma Om_lo {x:Pt} (h:0≤G.Om L hs x):-(L/(2*G.θ))-1≤Hf L G.θ x∧G.Om L hs x≤G.a^2/48:=by
 have a0:=G.ha
 have kn:∀a u,0≤ kb a u:=fun a u=>pow_nonneg (pz_nonneg _) 3
 have S0:0≤SP G.M fun m k=>kb G.a (d2 G.θ G.a m k (zc x)+(-G.rad m (Hf L G.θ x)^2+G.a^2/(8*hs^3)*pz (Hf L G.θ x-L/(2*G.θ))^3)):=
  tsum_nonneg fun m=>Finset.sum_nonneg fun k _=>kn _ _
 have q0:=pow_nonneg (pz_nonneg (-(L/(2*G.θ))-Hf L G.θ x)) 3
 have a2:0<G.a^2/48:=by positivity
 unfold Geo.Om at h ⊢
 set S:=SP G.M _
 set q:=pz (-(L/(2*G.θ))-Hf L G.θ x) with hq
 constructor
 ·by_contra hc; push Not at hc
  have:1<q:=lt_max_of_lt_left (by linarith)
  have:1<q^3:=one_lt_pow₀ this (by norm_num)
  have:=mul_pos a2 (show 0<q^3-1+S by linarith); linarith
 ·have:=mul_nonneg a2.le S0; have:=mul_nonneg a2.le q0; linarith
theorem Om_near (hs1:1≤ hs) (L0:0<L) (L1:L≤1/2) (th:G.θ*(2*hs)≤1/4) (A:At0 G lam (lam•X i) w) (hhi:Hf L G.θ (lam•X i)≤L/(2*G.θ)+2*hs) (O0:0≤G.Om L hs (lam•X i)) :
  ∃(gh:Cf) (lh:ℝ) (e g:Cf) (l:ℝ),HasGL (fun Y=>Hf L G.θ (lam•Y i)) X gh lh∧|lh|≤1/100∧9/10≤ ip gh gh∧ip gh gh≤21/10∧ip e e=1∧99/100≤ ip gh e ∧
   HasGL (fun Y=>G.Om L hs (lam•Y i)) X g l∧|l|≤10∧ip g g≤1∧0≤ ip g e ∧
   (-(L/(2*G.θ))≤Hf L G.θ (lam•X i)→∃m,ip g e≤101/100*(2*G.rad m (Hf L G.θ (lam•X i)) * |G.rad1 m (Hf L G.θ (lam•X i))| + 3/2*G.a^2/hs)) ∧
   (G.Om L hs (lam•X i)≤G.a^2/800→ G.rmin^4/(10*hs^2)≤ ip g g∧(1≤ l∨G.a^4/50000≤ ip g g)):=by
 have a0:=G.ha; have t0:=G.hθ; have hs0:0<hs:=by linarith
 have H0:0<L/(2*G.θ):=by positivity
 have hlo:=(Om_lo O0).1
 have e0:G.θ*(L/(2*G.θ))=L/2:=by field_simp
 have χ:|L-G.θ*Hf L G.θ (lam•X i)|≤1:=by
  have h1:=mul_le_mul_of_nonneg_left hhi t0.le; have h2:=mul_le_mul_of_nonneg_left hlo t0.le
  rw[mul_add,e0] at h1; rw[mul_sub,mul_neg,e0] at h2
  have:=G.th1; have:=G.d1
  rw[abs_le]; constructor<;>linarith
 obtain⟨gh,lh,e,gv,hh,b1,b2,b3,e1,e2,e3,V⟩:=A.crd χ
 obtain⟨p0,h0,ev⟩:=Om_ev (L:=L) hs0 A hh.cd.continuousAt
 obtain⟨v1,v2,v3,v4,v5⟩:=V p0 h0
 set m:=G.pm w p0 with hm
 set t:=Hf L G.θ (lam•X i) with ht
 set v:=G.dd w (lam•X i) p0 with hv
 have hk:=hh.un' (G.kk_d1 L hs m) (G.kk_d2 L hs m) (G.kk_ct L hs m)
 have hu:=v1.add hk
 have hD:=hu.un' (fun u=>(dw_d G.a a0 u).1) (fun u=>(dw_d G.a a0 u).2) (by have:=pz_ct; fun_prop)
 have hF:=hh.un' (fun t=>(fl_d (G.a^2/48) (L/(2*G.θ)) t).1) (fun t=>(fl_d (G.a^2/48) (L/(2*G.θ)) t).2) (by have:=pz_ct; fun_prop)
 have key:=(hD.add hF).congr (ev.mono fun Y h=>h.symm)
 have val:=ev.self_of_nhds
 simp only[←ht,←hv] at key val
 rw[val] at O0 ⊢
 set W:=pz (1-16/G.a^2*(v+G.kk L hs m t)) with hW
 set pf:=pz (-(L/(2*G.θ))-t) with hpf
 set k1:=G.kk1 L hs m t with hk1
 set k2:=G.kk2 L hs m t with hk2
 obtain⟨k10,k12,k11,k22,k1l⟩:=G.kk_bd (L:=L) hs1 m hhi
 rw[←hk1] at k10 k12 k11 k1l; rw[←hk2] at k22
 have W0:0≤W:=pz_nonneg _
 have p0':0≤ pf:=pz_nonneg _
 have p1:pf≤2:=max_le (by linarith) (by norm_num)
 have a2:0<G.a^2:=by positivity
 have r0:=G.rad_pos m t; have r1:=(G.rad_bd m t).1
 have vv:0≤ v:=by rw[hv]; unfold Geo.dd d2; positivity
 have rise0:0≤G.a^2/(8*hs^3)*pz (t-L/(2*G.θ))^3:=mul_nonneg (by positivity) (pow_nonneg (pz_nonneg _) 3)
 have kv:kb G.a (v+G.kk L hs m t)=W^3:=rfl
 rw[kv] at O0
 have W1:W≤1:=by
  by_contra hc; push Not at hc
  have:1<W^3:=one_lt_pow₀ hc (by norm_num)
  have:=mul_pos (show 0<G.a^2/48 by positivity) (sub_pos.2 this)
  have:=mul_nonneg (show 0≤G.a^2/48 by positivity) (pow_nonneg p0' 3); linarith
 have uW:W=0∨v+G.kk L hs m t=(1-W)*G.a^2/16:=by
  rcases le_total (1-16/G.a^2*(v+G.kk L hs m t)) 0 with h | h
  ·left; exact max_eq_right h
  ·right; have:W=1-16/G.a^2*(v+G.kk L hs m t):=max_eq_left h
   rw[this]; field_simp; ring
 have ek:G.kk L hs m t = -G.rad m t^2+G.a^2/(8*hs^3)*pz (t-L/(2*G.θ))^3:=rfl
 have Q0:=ip_self_nonneg (gv p0+k1•gh)
 have hQ:ip (gv p0+k1•gh) (gv p0+k1•gh)≤2*(4*G.mu lam w p0*v)+2*(k1*(k1*ip gh gh)):=by have:=ip_two (gv p0) (k1•gh); rwa [v2,ip_smul_left,ip_smul_right] at this
 obtain⟨n1,n2,n3,n4⟩:=om_num (F1:=3*(G.a^2/48)*pf^2) (F2:=-(6*(G.a^2/48)*pf)) a0 G.a12 Q0 hQ vv ⟨v4,v5⟩ b2 b3 b1 k10 k11 k22 W0 W1 r0.le r1 (uW.imp id fun h=>by rw[ek] at h; linarith) p0' p1 (by ring) (by ring)
 set F1:=3*(G.a^2/48)*pf^2 with hF1
 have F10:0≤F1:=by positivity
 have eg:W^2•(gv p0+k1•gh)+F1•gh=W^2•gv p0+(W^2*k1+F1)•gh:=by rw[smul_add,smul_smul,add_smul]; abel
 have B0:0≤W^2*k1+F1:=by positivity
 obtain⟨m1,m2,m3⟩:=grad_low (sq_nonneg W) e1 v3 e2 b3 B0
 rw[←eg] at m1 m2 m3
 have W2:W^2≤1:=pow_le_one₀ W0 W1
 refine⟨gh,lh,e,_,_,hh,b1,b2,b3,e1,e2,key,?_,?_,m1,fun hl=>⟨m,?_⟩,fun hO=>?_⟩
 ·exact(le_of_eq (by congr 1)).trans n1
 ·refine(ip_two _ _).trans ?_
  simp only[ip_smul_left,ip_smul_right]
  have x1:W^2*(W^2*ip (gv p0+k1•gh) (gv p0+k1•gh))≤1/10:=by
   rcases n2 with h | h
   ·rw[h]; norm_num
   ·have:=mul_le_mul W2 (mul_le_mul W2 h Q0 zero_le_one) (mul_nonneg (sq_nonneg _) Q0) zero_le_one; linarith
  have x2:F1*(F1*ip gh gh)≤1/10*(1/10*(21/10)):=mul_le_mul n3 (mul_le_mul n3 b3 (by linarith) (by norm_num)) (mul_nonneg F10 (by linarith)) (by norm_num)
  linarith
 ·have z:pf=0:=max_eq_right (by linarith)
  rw[eg,ip_add_left,ip_smul_left,ip_smul_left,v3]
  have f:F1=0:=by rw[hF1,z]; ring
  rw[f]
  have:=mul_le_mul (mul_le_mul W2 k12 k10 zero_le_one) e3 (by linarith) (by rw[one_mul]; exact k10.trans k12)
  linarith
 ·rw[kv] at hO
  have rm:=G.rmin_le m t; have rp:=G.rmin_pos
  have rs:G.rmin≤1:=by have:=G.a12; linarith
  have hs2:1≤ hs^2:=one_le_pow₀ hs1
  have r4:G.rmin^4≤G.rad m t^4:=pow_le_pow_left₀ rp.le rm 4
  have rad1:G.rad m t≤1:=by have:=G.a12; linarith
  rcases le_or_gt (95/100) W with hw | hw
  ·refine⟨?_,Or.inl (le_trans (n4 hw) (le_of_eq (by ring)))⟩
   have w2:(95/100)^2≤W^2:=pow_le_pow_left₀ (by norm_num) hw 2
   have low:G.rad m t^2/2≤ v∨G.rad m t^2/2≤G.a^2/(8*hs^3)*pz (t-L/(2*G.θ))^3:=by
    by_contra hc; push Not at hc
    have hu:0≤ v+G.kk L hs m t:=by
     rcases uW with h | h
     ·rw[h] at hw; norm_num at hw
     ·rw[h]; have:=mul_nonneg (sub_nonneg.2 W1) a2.le; linarith
    rw[ek] at hu; linarith[hc.1,hc.2]
   rcases low with h | h
   ·refine le_trans ?_ m3
    have y1:395/100*(G.rad m t^2/2)≤ ip (gv p0) (gv p0):=by rw[v2]; exact mul_le_mul (by linarith) h (by positivity) (by linarith)
    have y2:=mul_le_mul (mul_le_mul w2 w2 (by norm_num) (sq_nonneg W)) y1 (by positivity) (by positivity)
    have y3:G.rmin^4/(10*hs^2)≤G.rad m t^4/10:=(div_le_div_of_nonneg_left (a:=G.rmin^4) (c:=10) (by positivity) (by norm_num) (by linarith)).trans (by linarith)
    have y4:G.rad m t^4≤G.rad m t^2:=pow_le_pow_of_le_one r0.le rad1 (by norm_num)
    have e5:(W^2)^2*ip (gv p0) (gv p0)=W^2*W^2*ip (gv p0) (gv p0):=by ring
    have y5:=sq_nonneg (G.rad m t)
    rw[e5]; linarith only[y2,y3,y4,y5]
   ·refine le_trans ?_ m2
    have y1:=k1l h
    have y2:(95/100)^2*(3/4*G.rad m t^2/hs)≤W^2*k1+F1:=(mul_le_mul w2 y1 (by positivity) (by positivity)).trans (by linarith)
    have y3:=pow_le_pow_left₀ (by positivity) y2 2
    have e5:((95/100)^2*(3/4*G.rad m t^2/hs))^2=((95/100)^2*(3/4))^2*10*(G.rad m t^4/(10*hs^2)):=by field_simp
    rw[e5] at y3
    have y4:G.rmin^4/(10*hs^2)≤G.rad m t^4/(10*hs^2):=div_le_div_of_nonneg_right r4 (by positivity)
    have:0≤G.rad m t^4/(10*hs^2):=by positivity
    linarith
  ·have fl:=om_floor a0 W0 p0' p1 (O:=G.a^2/48*(1-W^3)-G.a^2/48*pf^3) rfl hw (by linarith)
   have y1:G.a^2/200≤W^2*k1+F1:=by
    have:0≤W^2*k1:=by positivity
    linarith
   have y2:=pow_le_pow_left₀ (by positivity) y1 2
   have y3:G.a^4/50000≤ ip (W^2•(gv p0+k1•gh)+F1•gh) (W^2•(gv p0+k1•gh)+F1•gh):=by
    refine le_trans ?_ m2
    have:(G.a^2/200)^2=G.a^4/40000:=by ring
    have:0<G.a^4:=by positivity
    linarith
   refine⟨le_trans ?_ y3,Or.inr y3⟩
   have y4:G.rmin^4≤(G.a/10^5)^4:=pow_le_pow_left₀ rp.le (rm.trans r1) 4
   have y5:G.rmin^4/(10*hs^2)≤G.rmin^4:=div_le_self (by positivity) (by linarith)
   have:0<G.a^4:=by positivity
   linarith
end FV
end
section
namespace FV
noncomputable def ro (t:ℝ):ℝ:=Real.sqrt (1+t^2)
noncomputable def Yo (H1 ce t:ℝ):ℝ:=sg (ro t-H1)-ce
noncomputable def Yo1 (H1 t:ℝ):ℝ:=-(MM (ro t-H1)*(t/ro t))
noncomputable def Yo2 (H1 t:ℝ):ℝ:=MM (ro t-H1)*(1-2*sg (ro t-H1))*(t/ro t)^2-MM (ro t-H1)*(1/ro t^3)
lemma ro_pos (t):0<ro t:=Real.sqrt_pos.2 (by positivity)
lemma ro_sq (t):ro t^2=1+t^2:=Real.sq_sqrt (by positivity)
lemma ro_ge (t):1≤ ro t∧|t|≤ ro t∧ro t≤|t| + 1:=by
 refine⟨Real.one_le_sqrt.2 (by nlinarith[sq_nonneg t]),Real.abs_le_sqrt (by linarith),Real.sqrt_le_iff.2 ⟨by positivity,?_⟩⟩
 have:=abs_nonneg t; have:=sq_abs t; nlinarith
lemma ro_d1 (t):HasDerivAt ro (t/ro t) t:=by
 have h:HasDerivAt (fun t:ℝ=>1+t^2) (2*t) t:=by simpa using((hasDerivAt_pow 2 t).const_add 1)
 refine(h.sqrt (by positivity)).congr_deriv ?_
 have:=ro_pos t; show 2*t/(2*ro t)=_; field_simp
lemma ro_d2 (t):HasDerivAt (fun t=>t/ro t) (1/ro t^3) t:=by
 have r:=ro_pos t
 refine((hasDerivAt_id' t).fun_div (ro_d1 t) r.ne').congr_deriv ?_
 have:=ro_sq t; field_simp; linarith
lemma ro_ct:Continuous ro:=by unfold ro; fun_prop
lemma Yo_d1 (H1 ce t):HasDerivAt (Yo H1 ce) (Yo1 H1 t) t:=by
 refine(((sg_d1 _).comp t ((ro_d1 t).sub_const H1)).sub_const ce).congr_deriv ?_
 unfold Yo1 MM; ring
lemma Yo_d2 (H1 t):HasDerivAt (Yo1 H1) (Yo2 H1 t) t:=by
 refine((((MM_d1 _).comp t ((ro_d1 t).sub_const H1)).fun_mul (ro_d2 t)).fun_neg).congr_deriv ?_
 unfold Yo2; simp only[Function.comp]; ring
lemma Yo_ct (H1):Continuous (Yo2 H1):=by
 have:=ro_ct; have:=MM_cont; have:=sg_cont
 have h:∀t,ro t≠0:=fun t=>(ro_pos t).ne'
 unfold Yo2
 have e:Continuous fun t=>t/ro t:=continuous_id.div ro_ct h
 have e':Continuous fun t=>1/ro t^3:=continuous_const.div (ro_ct.pow 3) fun t=>pow_ne_zero 3 (h t)
 fun_prop
lemma Yo_bd {H1 ce t:ℝ} (c0:0<ce) (c1:ce≤1/8) (hH:5≤H1) (Y0:0<Yo H1 ce t) :
  (2*ce≤ sg (ro t-H1)→|Yo1 H1 t/Yo H1 ce t|≤2∧|Yo2 H1 t/Yo H1 ce t|≤4) ∧
  (sg (ro t-H1)<2*ce→ 3/5≤|Yo1 H1 t/Yo H1 ce t|∧0≤Yo2 H1 t/Yo H1 ce t) ∧
  (H1≤ t→ Yo1 H1 t/Yo H1 ce t≤-(2/5))∧(t≤-H1→ 2/5≤Yo1 H1 t/Yo H1 ce t):=by
 have r:=ro_pos t; obtain⟨r1,r2,-⟩:=ro_ge t; have r3:=ro_sq t
 set s:=sg (ro t-H1) with hs
 have s0:0<s:=sg_pos _; have s1:s<1:=sg_lt _
 have eM:MM (ro t-H1)=s*(1-s):=rfl
 set Y:=Yo H1 ce t with hY
 have eY:Y=s-ce:=rfl
 have M0:0<s*(1-s):=mul_pos s0 (by linarith)
 have M1:s*(1-s)≤ s:=by nlinarith
 have p1:|t/ro t|≤1:=by rw[abs_div,abs_of_pos r]; exact(div_le_one r).2 r2
 have p2:0≤1/ro t^3∧1/ro t^3≤1:=⟨by positivity,by rw[div_le_one (by positivity)]; exact one_le_pow₀ r1⟩
 have far:H1≤ ro t→ 9/10≤|t/ro t|∧1/ro t^3≤1/100:=fun h=>by
  have h5:5≤ ro t:=hH.trans h
  constructor
  ·rw[abs_div,abs_of_pos r,le_div_iff₀ r]
   refine abs_le_of_sq_le_sq' (a:=9/10*ro t) ?_ (abs_nonneg t) |>.2
   rw[sq_abs]; nlinarith
  ·have:=pow_le_pow_left₀ (by norm_num) h5 3
   exact one_div_le_one_div_of_le (by norm_num) (by linarith)
 have half:H1≤ ro t→ s≤1/2:=fun h=>by
  have:=sg_anti (show(0:ℝ)≤ ro t-H1 by linarith)
  have e:sg 0=1/2:=by unfold sg; norm_num
  linarith
 have side:H1≤ ro t→ 2/5*Y≤ s*(1-s) * |t/ro t|:=fun h=>by
  have a:=half h; have b:=(far h).1
  have:s*(1/2)*(9/10)≤ s*(1-s) * |t/ro t|:=mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) s0.le) b (by norm_num) M0.le
  rw[eY]; linarith
 refine⟨fun h=>⟨?_,?_⟩,fun h=>?_,fun h=>?_,fun h=>?_⟩
 ·rw[abs_div,abs_of_pos Y0,div_le_iff₀ Y0]; unfold Yo1; rw[eM,abs_neg]
  have:=bmul (show |s*(1-s)|≤ s by rw[abs_of_pos M0]; exact M1) p1; linarith
 ·rw[abs_div,abs_of_pos Y0,div_le_iff₀ Y0]; unfold Yo2; rw[eM,←hs]
  have m:|s*(1-s)|≤ s:=by rw[abs_of_pos M0]; exact M1
  have q:|(t/ro t)^2|≤1:=by rw[abs_pow]; exact pow_le_one₀ (abs_nonneg _) p1
  have:=bsub (bmul (bmul m (show |1-2*s|≤1 by rw[abs_le]; constructor<;>linarith)) q) (bmul m (show |1/ro t^3|≤1 by rw[abs_of_nonneg p2.1]; exact p2.2))
  linarith
 ·have h':H1≤ ro t:=by
   by_contra hc; push Not at hc
   have:=sg_anti (show ro t-H1≤0 by linarith)
   have e:sg 0=1/2:=by unfold sg; norm_num
   linarith
  obtain⟨f1,f2⟩:=far h'
  have sm:s≤1/4:=by linarith
  constructor
  ·rw[abs_div,abs_of_pos Y0,le_div_iff₀ Y0]; unfold Yo1; rw[eM,abs_neg,abs_mul,abs_of_pos M0]
   have:s*(3/4)*(9/10)≤ s*(1-s) * |t/ro t|:=mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) s0.le) f1 (by norm_num) M0.le
   rw[eY]; linarith
  ·refine div_nonneg ?_ Y0.le
   unfold Yo2; rw[eM,←hs]
   have q:81/100≤(t/ro t)^2:=by rw[←sq_abs]; have:=pow_le_pow_left₀ (by norm_num) f1 2; linarith
   have:1/2*(81/100)≤(1-2*s)*(t/ro t)^2:=mul_le_mul (by linarith) q (by norm_num) (by linarith)
   have:=mul_nonneg M0.le (show 0≤(1-2*s)*(t/ro t)^2-1/ro t^3 by linarith); linarith
 ·have h':H1≤ ro t:=h.trans ((le_abs_self t).trans r2)
  have a:=side h'; rw[abs_of_nonneg (div_nonneg (by linarith) r.le)] at a
  rw[div_le_iff₀ Y0]; unfold Yo1; rw[eM]; linarith
 ·have h':H1≤ ro t:=(by linarith[neg_le_abs t]:H1≤|t|).trans r2
  have a:=side h'; rw[abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) r.le)] at a
  rw[le_div_iff₀ Y0]; unfold Yo1; rw[eM]; linarith
lemma rate_low {A gh:Cf} {q η y2 lh D:ℝ} (hq:6≤ q) (hη:|η|≤2) (h2:|y2|≤4) (h3:ip gh gh≤21/10) (h4:|lh|≤1/100) :
  q*(D-40)≤ q*(D-1/2*ip A A+(η*lh+1/2*(y2-η^2)*ip gh gh))+7/16*q^2*ip (A+η•gh) (A+η•gh):=by
 have hh0:=ip_self_nonneg gh; have A0:=ip_self_nonneg A
 have η2:η^2≤4:=by have:=pow_le_pow_left₀ (abs_nonneg η) hη 2; rw[sq_abs] at this; linarith
 have a1:=(abs_le.1 (bmul hη h4)).1
 have a2:=(abs_le.1 (bmul h2 (show |ip gh gh|≤21/10 by rw[abs_of_nonneg hh0]; exact h3))).1
 have a3:=mul_le_mul η2 h3 hh0 (by norm_num)
 have b:=ip_self_nonneg ((4:ℝ)•A+(5*η)•gh)
 have t:7/16*q^2*ip (A+η•gh) (A+η•gh)≥1/2*q*ip A A-7/2*q*(η^2*ip gh gh):=by
  have e1:ip (A+η•gh) (A+η•gh)=ip A A+2*(η*ip A gh)+η^2*ip gh gh:=by rw[ip_add_self]; simp only[ip_smul_left,ip_smul_right]; ring
  have b':0≤16*ip A A+40*(η*ip A gh)+25*(η^2*ip gh gh):=by rw[ip_add_self] at b; simp only[ip_smul_left,ip_smul_right] at b; linarith
  rw[e1]
  set a:=ip A A; set c:=η*ip A gh; set d:=η^2*ip gh gh
  have d0:0≤ d:=by positivity
  have Q0:0≤ a+2*c+d:=by have:=ip_self_nonneg (A+η•gh); rwa [e1] at this
  have m:0≤(q-6)*(a+2*c+d):=mul_nonneg (by linarith) Q0
  have key:1/2*a-7/2*d≤7/16*q*(a+2*c+d):=by linarith
  have:=mul_le_mul_of_nonneg_left key (show 0≤ q by linarith); linarith
 have f:q*(η*lh+1/2*(y2-η^2)*ip gh gh)-7/2*q*(η^2*ip gh gh)≥q*(-1/50-21/5-21/5-147/5):=by
  have:-1/50-21/5-21/5-147/5≤(η*lh+1/2*(y2-η^2)*ip gh gh)-7/2*(η^2*ip gh gh):=by linarith
  have:=mul_le_mul_of_nonneg_left this (show 0≤ q by linarith); linarith
 linarith only[t,f,hq]
lemma rate_far {gh:Cf} {q η y2 lh:ℝ} (hq:6≤ q) (hη:3/5≤|η|) (h2:0≤ y2) (h3:9/10≤ ip gh gh) (h4:|lh|≤1/100) :
  q^2/10≤ q*(η*lh+1/2*(y2-η^2)*ip gh gh)+7/16*q^2*ip (η•gh) (η•gh):=by
 have a1:=(abs_le.1 (bmul (le_refl |η|) h4)).1
 rw[ip_smul_left,ip_smul_right]
 have e:η^2 = |η|^2:=(sq_abs η).symm
 have e2:η*(η*ip gh gh) = |η|^2*ip gh gh:=by rw[←e]; ring
 rw[e,e2]
 set n:=|η| with hn
 have b1:9/25≤ n^2:=by have:=pow_le_pow_left₀ (by norm_num) hη 2; linarith
 have b2:n≤5/3*n^2:=by have:=mul_le_mul_of_nonneg_right hη (show 0≤ n by linarith); linarith
 have q1:0≤ q*(1/2*y2*ip gh gh):=by positivity
 have q2:(17/50*q^2)*(n^2*ip gh gh)≤(7/16*q^2-1/2*q)*(n^2*ip gh gh):=mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
 have q3:(17/50*q^2)*(n^2*(9/10))≤(17/50*q^2)*(n^2*ip gh gh):=by gcongr
 have q4:q*n≤ q^2/6*(5/3*n^2):=mul_le_mul (by nlinarith) b2 (by linarith) (by positivity)
 have q5:=mul_le_mul_of_nonneg_left b1 (sq_nonneg q)
 have q6:=mul_le_mul_of_nonneg_left a1 (show 0≤ q by linarith)
 have:=sq_nonneg q; linarith
lemma rate_mid {A gh e:Cf} {q η y2 lh D M:ℝ} (hq:6≤ q) (hη:|η|≤2) (h2:|y2|≤4) (h3:ip gh gh≤21/10) (h4:|lh|≤1/100) (he:ip e e=1) (he1:99/100≤ ip gh e)
  (a0:0≤ ip A e) (hs:2/5≤η∨η≤-(2/5)∧ip A e≤1/10) (hM:1/2*ip A A+9≤M) :
  q*(D-M)+q^2/50≤ q*(D-1/2*ip A A+(η*lh+1/2*(y2-η^2)*ip gh gh))+7/16*q^2*ip (A+η•gh) (A+η•gh):=by
 have hh0:=ip_self_nonneg gh
 have η2:η^2≤4:=by have:=pow_le_pow_left₀ (abs_nonneg η) hη 2; rw[sq_abs] at this; linarith
 have a1:=(abs_le.1 (bmul hη h4)).1
 have a2:=(abs_le.1 (bmul h2 (show |ip gh gh|≤21/10 by rw[abs_of_nonneg hh0]; exact h3))).1
 have a3:=mul_le_mul η2 h3 hh0 (by norm_num)
 have c:=ip_cs (A+η•gh) e; rw[he,mul_one,ip_add_left,ip_smul_left] at c
 have d:1/20≤(ip A e+η*ip gh e)^2:=by
  rcases hs with h | ⟨h,h'⟩
  ·have:=mul_le_mul h he1 (by norm_num) (by linarith)
   have:=pow_le_pow_left₀ (by norm_num) (show 2/5*(99/100)≤ ip A e+η*ip gh e by linarith) 2; linarith
  ·have:=mul_le_mul (show 2/5≤-η by linarith) he1 (by norm_num) (by linarith)
   have:=pow_le_pow_left₀ (by norm_num) (show 2/5*(99/100)-1/10≤-(ip A e+η*ip gh e) by linarith) 2; linarith
 have t:=mul_le_mul_of_nonneg_left (d.trans c) (show 0≤7/16*q^2 by positivity)
 have f:D-M≤D-1/2*ip A A+(η*lh+1/2*(y2-η^2)*ip gh gh):=by linarith
 have:=mul_le_mul_of_nonneg_left f (show 0≤ q by linarith)
 have:=sq_nonneg q; linarith
end FV
end
section
namespace FV
def RT (f:Cf→ℝ) (X:Cf) (κ:ℝ):Prop:=∃(g:Cf) (l Y:ℝ),HasGL f X g l∧0≤ f X∧0≤Y∧κ*f X+Y≤ l∧ip g g≤16*(f X*Y)
lemma RT.zero (X) (κ:ℝ):RT (fun _=>0) X κ:=⟨0,0,0,HasGL.const 0 X,le_rfl,le_rfl,by simp,by simp[ip_zero_left]⟩
lemma RT.add {f f' X κ} (h:RT f X κ) (h':RT f' X κ):RT (fun Y=>f Y+f' Y) X κ:=by
 obtain⟨g,l,Y,a,b,c,d,e⟩:=h; obtain⟨g',l',Y',a',b',c',d',e'⟩:=h'
 refine⟨_,_,Y+Y',a.add a',add_nonneg b b',add_nonneg c c',by linarith,?_⟩
 rw[ip_add_self]
 have k:ip g g'≤8*(f X*Y'+f' X*Y):=by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  refine(ip_cs g g').trans ((mul_le_mul e e' (ip_self_nonneg _) (by positivity)).trans ?_)
  have:=sq_nonneg (f X*Y'-f' X*Y); linarith
 linarith
lemma RT.sum {ι:Type*} (s:Finset ι) {f:ι→ Cf→ℝ} {X κ} (h:∀i∈s,RT (f i) X κ):RT (fun Y=>∑i∈s,f i Y) X κ:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using RT.zero X κ
 | insert a s ha ih=>
  simp only[Finset.sum_insert ha]
  exact(h a (Finset.mem_insert_self a s)).add (ih fun i hi=>h i (Finset.mem_insert_of_mem hi))
lemma RT.cmul {f X κ} (h:RT f X κ) {c:ℝ} (hc:0≤ c):RT (fun Y=>c*f Y) X κ:=by
 obtain⟨g,l,Y,a,b,d,e,k⟩:=h
 refine⟨_,_,c*Y,a.cmul c,mul_nonneg hc b,mul_nonneg hc d,?_,?_⟩
 ·have:=mul_le_mul_of_nonneg_left e hc; linarith
 ·rw[ip_smul_left,ip_smul_right]; have:=mul_le_mul_of_nonneg_left k (mul_nonneg hc hc); linarith
lemma RT.congr {f f' X κ} (h:RT f X κ) (e:f =ᶠ[nhds X] f'):RT f' X κ:=by
 obtain⟨g,l,Y,a,b,c,d,k⟩:=h; have:=e.self_of_nhds
 exact⟨g,l,Y,a.congr e,this ▸ b,c,this ▸ d,this ▸ k⟩
lemma RT.log {f X κ} (h:RT f X κ) (h0:0<f X):∃g l,HasGL (fun Y=>Real.log (f Y)) X g l∧κ≤ l+7/16*ip g g:=by
 obtain⟨g,l,Y,a,b,c,d,k⟩:=h
 refine⟨_,_,a.rf log_Rf h0,?_⟩
 rw[ip_smul_left,ip_smul_right]
 have e:(f X)⁻¹*l+1/2 * -(f X^2)⁻¹*ip g g+7/16*((f X)⁻¹*((f X)⁻¹*ip g g))=(f X*l-ip g g/16)/f X^2:=by field_simp; ring
 rw[e,le_div_iff₀ (by positivity)]
 have:=mul_le_mul_of_nonneg_left d h0.le; linarith
noncomputable def Ev (N:ℕ) (c v:ℝ):ℝ:=pz ((v^N)⁻¹-c)^3
lemma ip_Rf (N:ℕ):Rf (fun v=>(v^N)⁻¹) (fun v=>-(N*((v^N)⁻¹*v⁻¹))) (fun v=>N*(N+1)*((v^N)⁻¹*v⁻¹*v⁻¹)):=by
 have h:∀u:ℝ,0<u→ HasDerivAt (fun v:ℝ=>(v^N)⁻¹) (-(N*((u^N)⁻¹*u⁻¹))) u:=fun u hu=>by
  refine((hasDerivAt_pow N u).fun_inv (by positivity)).congr_deriv ?_
  rcases N with _ | n
  ·simp
  ·push_cast; field_simp; ring
 refine⟨h,fun u hu=>?_,fun u hu=>?_⟩
 ·refine(((h u hu).fun_mul (hasDerivAt_inv hu.ne')).const_mul (N:ℝ)).fun_neg.congr_deriv ?_
  field_simp; ring
 ·have:ContinuousAt (fun v:ℝ=>(v^N)⁻¹) u:=(h u hu).continuousAt
  have i:=continuousAt_inv₀ hu.ne'
  exact continuousAt_const.mul ((this.mul i).mul i)
lemma Ev_Rf (N:ℕ) (c:ℝ):Rf (Ev N c) (fun v=>3*pz ((v^N)⁻¹-c)^2 * -(N*((v^N)⁻¹*v⁻¹)))
  (fun v=>6*pz ((v^N)⁻¹-c) * -(N*((v^N)⁻¹*v⁻¹)) * -(N*((v^N)⁻¹*v⁻¹))+3*pz ((v^N)⁻¹-c)^2*(N*(N+1)*((v^N)⁻¹*v⁻¹*v⁻¹))):=by
 have R:=ip_Rf N
 refine⟨fun u hu=>(pz3 _).1.comp u ((R.d1 u hu).sub_const c),fun u hu=>((pz3 _).2.comp u ((R.d1 u hu).sub_const c)).fun_mul (R.d2 u hu),fun u hu=>?_⟩
 have a:=(R.d1 u hu).continuousAt; have b:=(R.d2 u hu).continuousAt; have c':=R.ct u hu
 have d:ContinuousAt (fun v=>pz ((v^N)⁻¹-c)) u:=pz_ct.continuousAt.comp (a.sub continuousAt_const)
 exact(((continuousAt_const.mul d).mul b).mul b).add ((continuousAt_const.mul (d.pow 2)).mul c')
theorem Ev_RT {V:Cf→ℝ} {X g l} (h:HasGL V X g l) {N:ℕ} {c κ cv:ℝ} (N1:1≤N) (V0:0<V X) (c0:0≤ c) (hc:1≤V X→((V X)^N)⁻¹≤ c) (hl:l≤3) (cv0:0<cv) (hg:cv*V X≤ ip g g) (κ0:0≤κ)
  (hN:6+κ≤N*cv):RT (fun Y=>Ev N c (V Y)) X κ:=by
 have k:=h.rf (Ev_Rf N c) V0
 set v:=V X with hv
 set P:=pz ((v^N)⁻¹-c) with hP
 set p:=(v^N)⁻¹ with hp
 set G:=ip g g with hG
 have P0:0≤P:=pz_nonneg _
 have p0:0<p:=by positivity
 have G0:0≤G:=ip_self_nonneg g
 have ev:Ev N c v=P^3:=rfl
 have Np:(1:ℝ)≤N:=by exact_mod_cast N1
 have i0:0<v⁻¹:=inv_pos.2 V0
 refine⟨_,_,9/16*P*(N*(p*v⁻¹))^2*G,k,(by show 0≤Ev N c v; rw[ev]; positivity),by positivity,?_,?_⟩
 ·show κ*Ev N c v+_≤_
  rw[ev]
  have key:κ*P^3≤3*P^2*(-(N*(p*v⁻¹))*l+1/2*(N*(N+1)*(p*v⁻¹*v⁻¹))*G):=by
   rcases P0.eq_or_lt with h0 | h0
   ·rw[←h0]; norm_num
   have Pp:P≤ p:=max_le (by linarith) p0.le
   have v1:v≤1:=by
    by_contra hh; push Not at hh
    have:P=0:=max_eq_right (by linarith[hc hh.le])
    linarith
   have i1:1≤ v⁻¹:=(one_le_inv₀ V0).2 v1
   have b:N*(p*v⁻¹)*(1/2*((N+1)*cv)-3)≤-(N*(p*v⁻¹))*l+1/2*(N*(N+1)*(p*v⁻¹*v⁻¹))*G:=by
    have b1:=mul_le_mul_of_nonneg_left hl (show 0≤N*(p*v⁻¹) by positivity)
    have b2:=mul_le_mul_of_nonneg_left hg (show 0≤1/2*(N*(N+1)*(p*v⁻¹*v⁻¹)) by positivity)
    have e:1/2*(N*(N+1)*(p*v⁻¹*v⁻¹))*(cv*v)=N*(p*v⁻¹)*(1/2*((N+1)*cv)):=by field_simp
    rw[e] at b2; linarith
   have d:κ/3*P≤N*(p*v⁻¹)*(1/2*((N+1)*cv)-3):=by
    have d1:κ/2≤1/2*((N+1)*cv)-3:=by linarith
    have d2:P≤N*(p*v⁻¹):=by
     have:1*(p*1)≤N*(p*v⁻¹):=by gcongr
     linarith
    have:=mul_le_mul d2 d1 (by positivity) (by positivity)
    have:=mul_nonneg κ0 P0; linarith
   have:=mul_le_mul_of_nonneg_left (d.trans b) (show 0≤3*P^2 by positivity)
   linarith
  have:0≤P*(N*(p*v⁻¹))^2*G:=by positivity
  linarith
 ·show _≤16*(Ev N c v*_)
  rw[ev,ip_smul_left,ip_smul_right]
  refine le_of_eq ?_; ring
end FV
end
section
namespace FV
variable{ε δ:ℝ} {G:Geo ε δ} {L hs lam:ℝ} {X:Cf} {i:Fin 3} {w:ℂ}
noncomputable def Geo.kz (G:Geo ε δ) (L hs t:ℝ):ℝ:=G.R^2/(8*hs^3)*pz (t-L/(2*G.θ))^3
noncomputable def Geo.bb (G:Geo ε δ) (L hs:ℝ) (N:ℕ) (x:Pt):ℝ:=
 SP G.M fun m k=>Ev N (((G.R^2)^N)⁻¹) (d2 G.θ G.a m k (zc x)+G.kz L hs (Hf L G.θ x))
lemma Geo.kz_nonneg (G:Geo ε δ) (hs0:0<hs) (t:ℝ):0≤G.kz L hs t:=mul_nonneg (by have:=G.R0; positivity) (pow_nonneg (pz_nonneg _) 3)
lemma d2_nonneg (θ a:ℝ) (m k:ℤ) (z:ℂ):0≤ d2 θ a m k z:=by unfold d2; positivity
lemma Ev_zero {N:ℕ} {R v:ℝ} (R0:0<R) (h:R^2≤ v):Ev N (((R^2)^N)⁻¹) v=0:=by
 unfold Ev pz
 have:(v^N)⁻¹≤((R^2)^N)⁻¹:=inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h N)
 rw[max_eq_right (by linarith)]; norm_num
lemma Ev_nonneg (N c v):0≤Ev N c v:=pow_nonneg (pz_nonneg _) 3
lemma bb_nonneg (N) (x:Pt):0≤G.bb L hs N x:=tsum_nonneg fun _=>Finset.sum_nonneg fun _ _=>Ev_nonneg _ _ _
lemma bb_far (hs0:0<hs) {N:ℕ} {x:Pt} (h:L/(2*G.θ)+2*hs≤Hf L G.θ x):G.bb L hs N x=0:=by
 have R0:=G.R0
 have z:(fun m k=>Ev N (((G.R^2)^N)⁻¹) (d2 G.θ G.a m k (zc x)+G.kz L hs (Hf L G.θ x)))=fun _ _=>0:=by
  funext m k; refine Ev_zero R0 ?_
  have p:(2*hs)^3≤ pz (Hf L G.θ x-L/(2*G.θ))^3:=pow_le_pow_left₀ (by positivity) ((by linarith:2*hs≤Hf L G.θ x-L/(2*G.θ)).trans (le_max_left _ _)) 3
  have p2:=mul_le_mul_of_nonneg_left p (show 0≤G.R^2/(8*hs^3) by positivity)
  have e:G.R^2/(8*hs^3)*(2*hs)^3=G.R^2:=by field_simp; norm_num
  have:=d2_nonneg G.θ G.a m k (zc x); unfold Geo.kz; linarith
 unfold Geo.bb; rw[z]; unfold SP; simp
lemma bb_ev (hs0:0<hs) (N:ℕ) (A:At0 G lam (lam•X i) w):∀ᶠ Y:Cf in nhds X,G.bb L hs N (lam•Y i) =∑p∈Bx G.K,Ev N (((G.R^2)^N)⁻¹) (G.dd w (lam•Y i) p+G.kz L hs (Hf L G.θ (lam•Y i))):=by
 filter_upwards[Geo.ev A.hw] with Y h2
 exact h2 (fun m v=>Ev N (((G.R^2)^N)⁻¹) (v+G.kz L hs (Hf L G.θ (lam•Y i)))) fun m v hv=>Ev_zero G.R0 (by have:=G.kz_nonneg (L:=L) hs0 (Hf L G.θ (lam•Y i)); linarith)
lemma Om_wall (hs0:0<hs) (A:At0 G lam (lam•X i) w) (O0:0≤G.Om L hs (lam•X i)) {p:ℤ×ℤ} (hp:p∈Bx G.K) :
  G.rad (G.pm w p) (Hf L G.θ (lam•X i))^2≤G.dd w (lam•X i) p+G.a^2/(8*hs^3)*pz (Hf L G.θ (lam•X i)-L/(2*G.θ))^3:=by
 have a0:=G.ha
 set t:=Hf L G.θ (lam•X i) with ht
 have r0:0≤G.a^2/(8*hs^3)*pz (t-L/(2*G.θ))^3:=mul_nonneg (by positivity) (pow_nonneg (pz_nonneg _) 3)
 have e:=(Geo.ev (G:=G) (X:=X) (i:=i) A.hw).self_of_nhds (fun m v=>kb G.a (v+(-G.rad m t^2+G.a^2/(8*hs^3)*pz (t-L/(2*G.θ))^3))) fun m v hv=>kb_far a0 (by
  have:G.rad m t^2≤(G.a/10^5)^2:=pow_le_pow_left₀ (G.rad_pos m t).le (G.rad_bd m t).1 2
  have:=G.aR; have:=mul_self_le_mul_self (by positivity) this; have:=sq_pos_of_pos a0; linarith)
 unfold Geo.Om at O0
 rw[←ht,e] at O0
 have kn:∀a u,0≤ kb a u:=fun a u=>pow_nonneg (pz_nonneg _) 3
 have q0:=pow_nonneg (pz_nonneg (-(L/(2*G.θ))-t)) 3
 have s:=Finset.single_le_sum (f:=fun p=>kb G.a (G.dd w (lam•X i) p+(-G.rad (G.pm w p) t^2+G.a^2/(8*hs^3)*pz (t-L/(2*G.θ))^3))) (fun p _=>kn _ _) hp
 by_contra hc; push Not at hc
 have k1:1<kb G.a (G.dd w (lam•X i) p+(-G.rad (G.pm w p) t^2+G.a^2/(8*hs^3)*pz (t-L/(2*G.θ))^3)):=by
  refine one_lt_pow₀ (lt_max_of_lt_left ?_) (by norm_num)
  have:=mul_pos (show 0<16/G.a^2 by positivity) (sub_pos.2 hc); linarith
 have:=mul_pos (show 0<G.a^2/48 by positivity) (sub_pos.2 (k1.trans_le s))
 have:=mul_nonneg (show 0≤G.a^2/48 by positivity) q0
 linarith
theorem bb_RT (hs1:1≤ hs) (L0:0<L) (L1:L≤1/2) (th:G.θ*(3*hs)≤1/4) (A:At0 G lam (lam•X i) w) (hhi:Hf L G.θ (lam•X i)≤L/(2*G.θ)+3*hs) (O0:0≤G.Om L hs (lam•X i))
  {N:ℕ} {κ:ℝ} (N1:1≤N) (κ0:0≤κ) (hN:6+κ≤N*(G.rmin^2/(10*hs^2))):RT (fun Y=>G.bb L hs N (lam•Y i)) X κ:=by
 have a0:=G.ha; have t0:=G.hθ; have hs0:0<hs:=by linarith
 have R0:=G.R0; have R1:=G.R1
 have hlo:=(Om_lo O0).1
 have e0:G.θ*(L/(2*G.θ))=L/2:=by field_simp
 have χ:|L-G.θ*Hf L G.θ (lam•X i)|≤1:=by
  have h1:=mul_le_mul_of_nonneg_left hhi t0.le; have h2:=mul_le_mul_of_nonneg_left hlo t0.le
  rw[mul_add,e0] at h1; rw[mul_sub,mul_neg,e0] at h2
  have:=G.th1; have:=G.d1
  rw[abs_le]; constructor<;>linarith
 obtain⟨gh,lh,e,gv,hh,b1,b2,b3,e1,e2,e3,V⟩:=A.crd χ
 refine(RT.sum (Bx G.K) fun p hp=>?_).congr ((bb_ev hs0 N A).mono fun Y h=>h.symm)
 obtain⟨v1,v2,v3,v4,v5⟩:=V p hp
 set t:=Hf L G.θ (lam•X i) with ht
 set Kz:=G.R^2/(8*hs^3) with hKz
 have K0:0<Kz:=by positivity
 have hk:=hh.un' (φ:=G.kz L hs) (φ1:=fun t=>Kz*(3*pz (t-L/(2*G.θ))^2)) (φ2:=fun t=>Kz*(6*pz (t-L/(2*G.θ))))
  (fun t=>(((pz3 _).1.comp t ((hasDerivAt_id' t).sub_const _)).const_mul Kz).congr_deriv (by ring))
  (fun t=>(((pz3 _).2.comp t ((hasDerivAt_id' t).sub_const _)).const_mul Kz).congr_deriv (by ring)) (by have:=pz_ct; fun_prop)
 have hV:=v1.add hk
 simp only[←ht] at hV
 set q:=pz (t-L/(2*G.θ)) with hq
 have q0:0≤ q:=pz_nonneg _
 have q1:q≤3*hs:=max_le (by linarith) (by linarith)
 set v:=G.dd w (lam•X i) p with hv
 have vv:0≤ v:=d2_nonneg _ _ _ _ _
 have ek:G.kz L hs t=Kz*q^3:=rfl
 have rp:=G.rmin_pos
 have r2:G.R^2≤1/10^24:=by have:=pow_le_pow_left₀ R0.le R1 2; linarith
 have rR:G.rmin≤G.R:=by unfold Geo.rmin; exact mul_le_of_le_one_right R0.le (Real.exp_le_one_iff.2 (by have:=G.c_bd.1; rw[neg_nonpos]; positivity))
 have rm:G.rmin^2≤ v+Kz*q^3:=by
  have h:=Om_wall hs0 A O0 hp
  have h1:=pow_le_pow_left₀ rp.le (G.rmin_le (G.pm w p) t) 2
  have h2:G.a^2/(8*hs^3)*q^3≤Kz*q^3:=by
   refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity)
   exact pow_le_pow_left₀ a0.le (by linarith[G.aR]) 2
  exact h1.trans (h.trans (by linarith))
 have rm1:G.rmin^2≤1:=(pow_le_pow_left₀ rp.le rR 2).trans (by linarith)
 have hs2:1≤ hs^2:=one_le_pow₀ hs1
 have k1:0≤Kz*(3*q^2):=by positivity
 have Kh:Kz*hs^3=G.R^2/8:=by rw[hKz]; field_simp
 have k11:Kz*(3*q^2)≤1/10:=by
  have:Kz*(3*q^2)≤Kz*(3*(3*hs)^2):=by gcongr
  have h3:Kz*hs^2≤Kz*hs^3:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs1 (by norm_num)) K0.le
  linarith
 have k22:Kz*(6*q)≤1/10:=by
  have:Kz*(6*q)≤Kz*(6*(3*hs)):=by gcongr
  have h3:Kz*hs≤Kz*hs^3:=mul_le_mul_of_nonneg_left (le_self_pow₀ hs1 (by norm_num)) K0.le
  linarith
 have k20:0≤Kz*(6*q):=by positivity
 refine Ev_RT hV N1 (by show 0<v+G.kz L hs t; rw[ek]; have:=pow_pos rp 2; linarith) (by positivity) (fun h=>?_) ?_ (by positivity) ?_ κ0 hN
 ·exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) N)
 ·obtain⟨x1,x2⟩:=abs_le.1 b1
  have a1:=(abs_le.1 (bmul (show |Kz*(3*q^2)|≤1/10 by rw[abs_of_nonneg k1]; exact k11) b1)).2
  have a2:=mul_le_mul k22 b3 (by linarith) (by norm_num)
  linarith
 ·show G.rmin^2/(10*hs^2)*(v+G.kz L hs t)≤_
  rw[ek]
  have g0:=grad_low zero_le_one e1 v3 e2 b3 k1
  rw[one_smul,v2] at g0
  obtain⟨-,g1,g2⟩:=g0
  have cv:G.rmin^2/(10*hs^2)≤1/10:=by rw[div_le_iff₀ (by positivity)]; linarith
  have c0:0<G.rmin^2/(10*hs^2):=by positivity
  have S0:0≤Kz*q^3:=by positivity
  rcases le_total (Kz*q^3) v with h | h
  ·have y1:=mul_le_mul_of_nonneg_right v4 vv
   have y2:=mul_le_mul_of_nonneg_right cv (show 0≤ v+Kz*q^3 by linarith)
   linarith
  ·refine le_trans ?_ g1
   have z1:G.rmin^2/2≤Kz*q^3:=by linarith
   have z2:Kz*q^3≤Kz*q*(9*hs^2):=by
    have:q^2≤(3*hs)^2:=pow_le_pow_left₀ q0 q1 2
    have:=mul_le_mul_of_nonneg_left this (show 0≤Kz*q by positivity); linarith
   have z3:G.rmin^2/(10*hs^2)≤Kz*q*(9/5):=by rw[div_le_iff₀ (by positivity)]; linarith
   have z4:=mul_le_mul z3 (show v+Kz*q^3≤2*(Kz*q^3) by linarith) (by linarith) (by positivity)
   have z5:0≤Kz*q*(Kz*q^3):=by positivity
   linarith
lemma bb_ge (hs0:0<hs) {N:ℕ} (N1:1≤N) (A:At0 G lam (lam•X i) w) (h:Hf L G.θ (lam•X i)≤L/(2*G.θ)+hs) (O0:0≤G.Om L hs (lam•X i)):1≤G.bb L hs N (lam•X i):=by
 have a0:=G.ha; have R0:=G.R0; have R1:=G.R1; have t0:=G.hθ
 have m0:((0:ℤ),(0:ℤ))∈Bx G.K:=by unfold Bx; simp
 rw[(bb_ev (L:=L) hs0 N A).self_of_nhds]
 refine le_trans ?_ (Finset.single_le_sum (f:=fun p=>Ev N (((G.R^2)^N)⁻¹) (G.dd w (lam•X i) p+G.kz L hs (Hf L G.θ (lam•X i)))) (fun p _=>Ev_nonneg _ _ _) m0)
 set t:=Hf L G.θ (lam•X i) with ht
 have c:=(abs_le.1 (cell a0 w (0,0))).2
 have s0:Real.sqrt ((((0:ℤ),(0:ℤ)).1:ℝ)^2+(((0:ℤ),(0:ℤ)).2:ℝ)^2)=0:=by simp
 rw[s0,mul_zero,sub_zero] at c
 have ta:G.θ*(2*G.a)≤1/100:=by have:=G.th1; have:=G.d1; have:=G.a12; have:=mul_le_mul (show G.θ≤1 by linarith) (show 2*G.a≤1/100 by linarith) (by positivity) zero_le_one; linarith
 have n:=(abs_le.1 (d2_near t0 (G.pm w (0,0)) (G.pk w (0,0)) A.hw (r:=2*G.a) (by linarith) c)).2
 have d1:Real.sqrt (G.dd w (lam•X i) (0,0))≤21/10*G.a:=by
  have:G.θ*(2*G.a)^2=G.θ*(2*G.a)*(2*G.a):=by ring
  have:=mul_le_mul_of_nonneg_right ta (show 0≤2*G.a by positivity)
  unfold Geo.dd; have c':‖w-G.a*((G.pm w (0,0):ℂ)+(G.pk w (0,0):ℂ)*Complex.I)‖≤2*G.a:=c
  linarith
 have vv:0≤G.dd w (lam•X i) (0,0):=d2_nonneg _ _ _ _ _
 have d2:G.dd w (lam•X i) (0,0)≤G.R^2*(3/10):=by
  have:=(Real.sqrt_le_left (by positivity)).1 d1
  have q:=G.aR; have:=mul_self_le_mul_self (by positivity) q; have:=sq_nonneg G.a; linarith
 have k1:G.kz L hs t≤G.R^2/8:=by
  have p1:pz (t-L/(2*G.θ))≤ hs:=max_le (by linarith) hs0.le
  have:G.R^2/(8*hs^3)*pz (t-L/(2*G.θ))^3≤G.R^2/(8*hs^3)*hs^3:=by gcongr; exact pz_nonneg _
  have e:G.R^2/(8*hs^3)*hs^3=G.R^2/8:=by field_simp
  unfold Geo.kz; linarith
 set u:=G.dd w (lam•X i) (0,0)+G.kz L hs t with hu
 have u0:0<u:=by
  have h:=Om_wall hs0 A O0 m0
  have:=pow_pos (G.rad_pos (G.pm w (0,0)) t) 2
  have h2:G.a^2/(8*hs^3)*pz (t-L/(2*G.θ))^3≤G.kz L hs t:=by
   unfold Geo.kz; refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) (pow_nonneg (pz_nonneg _) 3)
   exact pow_le_pow_left₀ a0.le (by linarith[G.aR]) 2
  rw[hu]; exact this.trans_le (h.trans (by linarith))
 have R2:0<G.R^2:=by positivity
 have u1:u≤G.R^2*(1/2):=by linarith
 have e:2*((G.R^2)^N)⁻¹≤(u^N)⁻¹:=by
  have h1:u^N≤(G.R^2)^N*(1/2)^N:=by rw[←mul_pow]; exact pow_le_pow_left₀ u0.le u1 N
  have h2:((1:ℝ)/2)^N≤1/2:=pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have h3:=mul_le_mul_of_nonneg_left h2 (show 0≤(G.R^2)^N by positivity)
  have:2*((G.R^2)^N)⁻¹=((G.R^2)^N*(1/2))⁻¹:=by rw[mul_inv]; norm_num; ring
  rw[this]; exact inv_anti₀ (by positivity) (h1.trans h3)
 have f:1≤((G.R^2)^N)⁻¹:=(one_le_inv₀ (by positivity)).2 (pow_le_one₀ R2.le (by have:=pow_le_pow_left₀ R0.le R1 2; linarith))
 unfold Ev
 refine one_le_pow₀ (le_trans ?_ (le_max_left _ _)); linarith
lemma bb_le (hs0:0<hs) {N:ℕ} (A:At0 G lam (lam•X i) w) (O0:0≤G.Om L hs (lam•X i)):G.bb L hs N (lam•X i)≤49*G.K^2*(((G.rmin^2)^N)⁻¹)^3:=by
 have a0:=G.ha; have R0:=G.R0; have rp:=G.rmin_pos
 rw[(bb_ev (L:=L) hs0 N A).self_of_nhds]
 refine(Finset.sum_le_card_nsmul _ _ ((((G.rmin^2)^N)⁻¹)^3) fun p hp=>?_).trans ?_
 ·set t:=Hf L G.θ (lam•X i)
  have h:=Om_wall hs0 A O0 hp
  have h1:=pow_le_pow_left₀ rp.le (G.rmin_le (G.pm w p) t) 2
  have h2:G.a^2/(8*hs^3)*pz (t-L/(2*G.θ))^3≤G.kz L hs t:=by
   unfold Geo.kz; refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) (pow_nonneg (pz_nonneg _) 3)
   exact pow_le_pow_left₀ a0.le (by linarith[G.aR]) 2
  have u:G.rmin^2≤G.dd w (lam•X i) p+G.kz L hs t:=h1.trans (h.trans (by linarith))
  unfold Ev
  refine pow_le_pow_left₀ (pz_nonneg _) (max_le ?_ (by positivity)) 3
  have:=inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) u N)
  have:0≤((G.R^2)^N)⁻¹:=by positivity
  linarith
 ·rw[nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Bx_card (by have:=G.hK; omega)) (by positivity)
end FV
end
section
namespace FV
variable{ε δ:ℝ} {G:Geo ε δ} {L hs:ℝ} {X:Cf} {i:Fin 3}
noncomputable def Geo.m0 (G:Geo ε δ):ℝ:=2*10^6/G.a^4
noncomputable def Geo.cw (G:Geo ε δ):ℝ:=(12*Real.exp (G.m0*(G.a^2/48)))⁻¹
noncomputable def Geo.ff (G:Geo ε δ) (L hs:ℝ) (x:Pt):ℝ:=G.cw*(Real.exp (G.m0*G.Om L hs x)-1)
noncomputable def Geo.CF (G:Geo ε δ):ℝ:=G.m0^2+10*G.m0
noncomputable def Geo.c0 (G:Geo ε δ):ℝ:=G.cw*G.m0
noncomputable def Geo.f0 (G:Geo ε δ):ℝ:=G.cw*(Real.exp (G.m0*(G.a^2/800))-1)
noncomputable def Geo.c1 (G:Geo ε δ) (hs:ℝ):ℝ:=G.c0^2*(G.rmin^4/(10*hs^2))
lemma Geo.m0_pos (G:Geo ε δ):10^6≤G.m0:=by
 have a0:=G.ha; have:=G.a12
 have h:G.a^4≤1:=pow_le_one₀ a0.le (by linarith)
 unfold Geo.m0; rw[le_div_iff₀ (by positivity)]; nlinarith
lemma Geo.cw_pos (G:Geo ε δ):0<G.cw:=by unfold Geo.cw; positivity
lemma Geo.f0_pos (G:Geo ε δ):0<G.f0:=by
 have:=G.m0_pos; have:=G.ha
 exact mul_pos G.cw_pos (sub_pos.2 (Real.one_lt_exp_iff.2 (by positivity)))
lemma Geo.c0_pos (G:Geo ε δ):0<G.c0:=mul_pos G.cw_pos (by linarith[G.m0_pos])
def In (G:Geo ε δ) (L hs:ℝ) (x:Pt):Prop:=0<G.Om L hs x∧(zc x=0→ 0<x 2)
lemma ff_bd (h:0≤G.Om L hs (X i)):0≤G.ff L hs (X i)∧G.ff L hs (X i)≤1/12:=by
 have m:=G.m0_pos; have c:=G.cw_pos
 unfold Geo.ff
 constructor
 ·exact mul_nonneg c.le (sub_nonneg.2 (Real.one_le_exp (by positivity)))
 ·have:=Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Om_lo h).2 (show 0≤G.m0 by linarith))
  have e:G.cw*Real.exp (G.m0*(G.a^2/48))=1/12:=by unfold Geo.cw; have:=Real.exp_pos (G.m0*(G.a^2/48)); field_simp
  have:=mul_le_mul_of_nonneg_left this c.le; linarith
lemma Hf_ev {θ c:ℝ} (hθ:0<θ) (hc:c≤L/θ) (hz:zc (X i)=0→ 0<X i 2) (h:c<Hf L θ (X i)):∀ᶠ Y:Cf in nhds X,c≤Hf L θ (Y i):=by
 by_cases z:zc (X i)=0
 ·have:∀ᶠ Y:Cf in nhds X,0<Y i 2:=(HasGL.coord i 2 X).cd.continuousAt.eventually (lt_mem_nhds (hz z))
  filter_upwards[this] with Y hY
  unfold Hf; have:0≤1/θ*(Y i 2*(1/Real.sqrt (nq (Y i)))):=by positivity
  linarith
 ·obtain⟨g,a,-⟩:=Hf_GL (L:=L) hθ z
  exact(a.cd.continuousAt.eventually (lt_mem_nhds h)).mono fun Y hY=>hY.le
lemma nn_nq {θ:ℝ} (hθ:0<θ) {x:Pt} (hz:zc x≠0) (hχ:|L-θ*Hf L θ x|≤1):0<nq x∧nq x≤ nn x∧nn x≤2*nq x:=by
 have n0:=nq_pos hz
 have s0:=Real.sqrt_pos.2 n0; have s2:=Real.sq_sqrt n0.le
 have e:nn x=nq x+x 2^2:=by unfold nn nq; ring
 have eχ:L-θ*Hf L θ x = -(x 2/Real.sqrt (nq x)):=by unfold Hf; field_simp; ring
 have:x 2^2≤ nq x:=by
  rw[eχ,abs_neg,abs_div,abs_of_pos s0,div_le_one s0] at hχ
  have:=pow_le_pow_left₀ (abs_nonneg _) hχ 2; rwa [sq_abs,s2] at this
 refine⟨n0,by rw[e]; nlinarith[sq_nonneg (x 2)],by rw[e]; linarith⟩
lemma dil_at (G:Geo ε δ) (hz:zc (X i)≠0):∃lam w,0<lam∧lam•(lam⁻¹•X) i=X i∧At0 G lam (lam•(lam⁻¹•X) i) w∧(lam⁻¹)^2=1/(G.θ^2*nq (X i)):=by
 have t:=G.hθ; have n0:=nq_pos hz
 have l0:0<G.θ*Real.sqrt (nq (X i)):=mul_pos t (Real.sqrt_pos.2 n0)
 have e:(G.θ*Real.sqrt (nq (X i)))•((G.θ*Real.sqrt (nq (X i)))⁻¹•X) i=X i:=by rw[Pi.smul_apply,smul_smul,mul_inv_cancel₀ l0.ne',one_smul]
 have s:(G.θ*Real.sqrt (nq (X i)))^2=G.θ^2*nq (X i):=by rw[mul_pow,Real.sq_sqrt n0.le]
 refine⟨_,Complex.log (zc (X i))/G.θ,l0,e,⟨l0,?_,?_⟩,by rw[inv_pow,s,one_div]⟩
 ·rw[e,mul_div_cancel₀ _ (by exact_mod_cast t.ne'),Complex.exp_log hz]
 ·rw[e,s,div_self (by positivity),sub_self,abs_zero]; have:=G.δ0; positivity
lemma HasGL.undil {F:Pt→ℝ} {lam:ℝ} (l0:0<lam) {g l} (h:HasGL (fun Y:Cf=>F (lam•Y i)) (lam⁻¹•X) g l):HasGL (fun Y:Cf=>F (Y i)) X (lam⁻¹•g) ((lam⁻¹)^2*l):=by
 have:=HasGL.dil (lam:=lam⁻¹) (X:=X) h
 refine this.congr (.of_forall fun Y=>?_)
 simp only[Pi.smul_apply,smul_smul,mul_inv_cancel₀ l0.ne',one_smul]
structure Sml (G:Geo ε δ) (L hs:ℝ):Prop where
 L0:0<L
 L1:L≤1/2
 hs1:3≤ hs
 th:G.θ*(3*hs)≤L/4
variable(S:Sml G L hs)
include S
lemma Sml.H0:0<L/(2*G.θ)∧L/(2*G.θ)+3*hs≤L/G.θ:=by
 have t:=G.hθ; have:=S.L0; have:=S.th
 refine⟨by positivity,?_⟩
 have e:L/(2*G.θ)=L/G.θ/2:=by field_simp
 have:3*hs≤L/G.θ/4:=by rw[div_div,le_div_iff₀ (by positivity)]; linarith
 have:0<L/G.θ:=by positivity
 linarith
lemma Sml.chi {x:Pt} (h:0≤G.Om L hs x) (hh:Hf L G.θ x≤L/(2*G.θ)+3*hs):|L-G.θ*Hf L G.θ x|≤1:=by
 have t:=G.hθ; have h1:=mul_le_mul_of_nonneg_left hh t.le; have h2:=mul_le_mul_of_nonneg_left (Om_lo h).1 t.le
 have e0:G.θ*(L/(2*G.θ))=L/2:=by field_simp
 rw[mul_add,e0] at h1; rw[mul_sub,mul_neg,e0] at h2
 have:=G.th1; have:=G.d1; have:=S.th; have:=S.L0; have:=S.L1
 rw[abs_le]; constructor<;>linarith
lemma Sml.zc {x:Pt} (hh:Hf L G.θ x<L/(2*G.θ)+3*hs):FV.zc x≠0:=by
 intro h
 have:Hf L G.θ x=L/G.θ:=by unfold Hf; rw[←zc_norm,h]; simp
 linarith[S.H0.2]
omit S in
lemma ff_dil {lam:ℝ} {w:ℂ} (S:Sml G L hs) (A:At0 G lam (lam•X i) w) (hhi:Hf L G.θ (lam•X i)≤L/(2*G.θ)+2*hs) (O0:0≤G.Om L hs (lam•X i)) :
  ∃(gh:Cf) (lh:ℝ) (e g:Cf) (l:ℝ),HasGL (fun Y=>Hf L G.θ (lam•Y i)) X gh lh∧|lh|≤1/100∧9/10≤ ip gh gh∧ip gh gh≤21/10∧ip e e=1∧99/100≤ ip gh e ∧
   HasGL (fun Y=>G.ff L hs (lam•Y i)) X g l∧|l|≤G.CF∧ip g g≤G.CF∧0≤ ip g e ∧
   (-(L/(2*G.θ))≤Hf L G.θ (lam•X i)→∃m,ip g e≤G.m0/12*(101/100*(2*G.rad m (Hf L G.θ (lam•X i)) * |G.rad1 m (Hf L G.θ (lam•X i))| + 3/2*G.a^2/hs))) ∧
   (G.ff L hs (lam•X i)≤G.f0→ G.c0≤ l∧G.c1 hs≤ ip g g):=by
 have t0:=G.hθ; have a0:=G.ha; have h1:=S.hs1
 have th2:G.θ*(2*hs)≤1/4:=by
  have:=S.th; have:=S.L1; have:G.θ*(2*hs)≤G.θ*(3*hs):=mul_le_mul_of_nonneg_left (by linarith) t0.le
  linarith
 obtain⟨gh,lh,e,g,l,hh,b1,b2,b3,e1,e2,hO,l1,g1,v0,v1,w1⟩:=Om_near (by linarith) S.L0 S.L1 th2 A hhi O0
 have m:=G.m0_pos; have c:=G.cw_pos
 have hf:=(((hO.cmul G.m0).exp).sub (HasGL.const 1 X)).cmul G.cw
 rw[sub_zero,sub_zero,smul_smul,smul_smul,ip_smul_left,ip_smul_right] at hf
 set O:=G.Om L hs (lam•X i) with hOd
 set E:=Real.exp (G.m0*O) with hE
 have E1:1≤E:=Real.one_le_exp (by positivity)
 have E2:G.cw*E≤1/12:=by
  have:=(ff_bd (G:=G) (L:=L) (hs:=hs) (X:=lam•X) (i:=i) O0)
  have h:=Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Om_lo O0).2 (show 0≤G.m0 by linarith))
  have e:G.cw*Real.exp (G.m0*(G.a^2/48))=1/12:=by unfold Geo.cw; have:=Real.exp_pos (G.m0*(G.a^2/48)); field_simp
  have:=mul_le_mul_of_nonneg_left h c.le; linarith
 have k0:0<G.cw*E:=by positivity
 have k1:G.cw*E*G.m0≤G.m0/12:=by have:=mul_le_mul_of_nonneg_right E2 (show 0≤G.m0 by linarith); linarith
 have k2:G.c0≤G.cw*E*G.m0:=by unfold Geo.c0; have:=mul_le_mul_of_nonneg_left E1 (show 0≤G.cw*G.m0 by positivity); linarith
 have k3:0<G.cw*E*G.m0:=by positivity
 have G0:=ip_self_nonneg g
 have el:G.cw*(E*(G.m0*l+1/2*(G.m0*(G.m0*ip g g))))=G.cw*E*G.m0*(l+1/2*G.m0*ip g g):=by ring
 have l3:|l+1/2*G.m0*ip g g|≤10+1/2*G.m0:=by
  refine badd l1 ?_
  rw[abs_of_nonneg (by positivity)]
  have:=mul_le_mul_of_nonneg_left g1 (show 0≤1/2*G.m0 by linarith); linarith
 have q0:=G.f0_pos
 refine⟨gh,lh,e,_,_,hh,b1,b2,b3,e1,e2,hf,?_,?_,?_,fun h=>?_,fun h=>?_⟩
 ·rw[el]
  refine(bmul (show |G.cw*E*G.m0|≤G.m0/12 by rw[abs_of_pos k3]; exact k1) l3).trans ?_
  unfold Geo.CF; nlinarith
 ·simp only[ip_smul_left,ip_smul_right]
  have:=mul_le_mul k1 (mul_le_mul k1 g1 G0 (by linarith)) (mul_nonneg k3.le G0) (by linarith)
  unfold Geo.CF; nlinarith
 ·rw[ip_smul_left]; exact mul_nonneg (by positivity) v0
 ·obtain⟨m',hm⟩:=v1 h
  refine⟨m',?_⟩
  rw[ip_smul_left]
  exact mul_le_mul k1 hm v0 (by linarith)
 ·have hO:O≤G.a^2/800:=by
   by_contra hc; push Not at hc
   have:G.f0<G.ff L hs (lam•X i):=mul_lt_mul_of_pos_left (sub_lt_sub_right (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hc (by linarith))) 1) c
   linarith
  obtain⟨w2,w3⟩:=w1 hO
  constructor
  ·rw[el]
   have:1≤ l+1/2*G.m0*ip g g:=by
    rcases w3 with h | h
    ·have:0≤1/2*G.m0*ip g g:=by positivity
     linarith
    ·have h2:=mul_le_mul_of_nonneg_left h (show 0≤1/2*G.m0 by linarith)
     have:1/2*G.m0*(G.a^4/50000)=20:=by unfold Geo.m0; field_simp; norm_num
     have:=(abs_le.1 l1).1; linarith
   have:=mul_le_mul k2 this zero_le_one k3.le; linarith
  ·simp only[ip_smul_left,ip_smul_right]
   have c0:=G.c0_pos
   have r:0≤G.rmin^4/(10*hs^2):=by have:=G.rmin_pos; positivity
   have:=mul_le_mul k2 (mul_le_mul k2 w2 r k3.le) (by positivity) k3.le
   unfold Geo.c1; linarith
end FV
end
section
namespace FV
variable{ε δ:ℝ} {G:Geo ε δ} {L hs C0 lam:ℝ} {k:ℕ} {X:Cf} {i:Fin 3} {w:ℂ}
lemma sg_half {a:ℝ} (h:2≤ a):sg (a+1)≤ sg a/2:=by
 unfold sg
 have e1:(27:ℝ)/10≤Real.exp 1:=by have:=Real.exp_one_gt_d9; linarith
 have e2:(27:ℝ)/10≤Real.exp a:=e1.trans (Real.exp_le_exp.2 (by linarith))
 have p:=Real.exp_pos a
 rw[Real.exp_add,inv_eq_one_div,inv_eq_one_div,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
 nlinarith
noncomputable def Geo.H1 (G:Geo ε δ) (L C0:ℝ):ℝ:=L/(2*G.θ)-C0
noncomputable def ce (C0 hs:ℝ):ℝ:=sg (C0+hs+1)/2
noncomputable def Geo.yy (G:Geo ε δ) (L hs C0:ℝ) (x:Pt):ℝ:=Yo (G.H1 L C0) (ce C0 hs) (Hf L G.θ x)
noncomputable def Geo.zz (G:Geo ε δ) (L hs C0:ℝ) (k:ℕ) (x:Pt):ℝ:=(G.ff L hs x^3*pz (G.yy L hs C0 x)^3)^k
lemma ce_bd (h0:1≤C0) (h1:3≤ hs):0<ce C0 hs∧ce C0 hs≤1/8:=by
 have:=sg_pos (C0+hs+1)
 have a:=sg_anti (show(2:ℝ)≤C0+hs+1 by linarith)
 have b:=sg_half (le_refl (2:ℝ)); have c:=sg_half (show(2:ℝ)≤3 by norm_num)
 have:sg 2≤1/4:=by
  unfold sg; rw[inv_eq_one_div]; refine one_div_le_one_div_of_le (by norm_num) ?_
  have:=Real.add_one_le_exp (2:ℝ); linarith[Real.quadratic_le_exp_of_nonneg (show(0:ℝ)≤2 by norm_num)]
 unfold ce; constructor<;>linarith
lemma yy_far (h0:1≤C0) (h1:3≤ hs) {x:Pt} (h:L/(2*G.θ)+hs+2≤Hf L G.θ x):G.yy L hs C0 x≤0:=by
 have a:=sg_anti (show C0+hs+1+1≤ ro (Hf L G.θ x)-G.H1 L C0 by
  have:=(ro_ge (Hf L G.θ x)).2.1; have:=le_abs_self (Hf L G.θ x); unfold Geo.H1; linarith)
 have b:=sg_half (show 2≤C0+hs+1 by linarith)
 unfold Geo.yy Yo ce; linarith
lemma bulk {t:ℝ} (h:|t|≤L/(2*G.θ)+hs):2*ce C0 hs≤ sg (ro t-G.H1 L C0):=by
 have a:=sg_anti (show ro t-G.H1 L C0≤C0+hs+1 by have:=(ro_ge t).2.2; unfold Geo.H1; linarith)
 unfold ce; linarith
noncomputable def Geo.Z (G:Geo ε δ):ℝ:=40+G.CF/G.f0
noncomputable def Geo.cz (G:Geo ε δ):ℝ:=G.c0/(40+200*G.Z)
def Geo.core (G:Geo ε δ) (L hs C0:ℝ) (x:Pt):Prop:=G.cz≤G.ff L hs x∧|Hf L G.θ x|≤G.H1 L C0
structure Win (G:Geo ε δ) (L hs C0:ℝ) (k:ℕ):Prop extends Sml G L hs where
 C1:1≤C0
 H5:5≤G.H1 L C0
 k1:1≤ k
 kb:1/2*(G.CF/G.cz^2)+9+201*G.Z≤6*k/50
 sm:G.m0/12*(101/100*(2*(Real.exp (-G.H1 L C0)+G.θ)+3/2*G.a^2/hs))≤G.cz/10
lemma Geo.CF_pos (G:Geo ε δ):0<G.CF:=by have:=G.m0_pos; unfold Geo.CF; positivity
lemma Geo.Z_ge (G:Geo ε δ):40≤G.Z:=by
 have:=G.CF_pos; have:=G.f0_pos; unfold Geo.Z; have:0<G.CF/G.f0:=by positivity
 linarith
lemma Geo.cz_pos (G:Geo ε δ):0<G.cz:=by have:=G.c0_pos; have:=G.Z_ge; unfold Geo.cz; positivity
lemma Geo.cz_le (G:Geo ε δ):G.cz≤G.f0:=by
 have a:=G.c0_pos; have b:=G.f0_pos; have c:=G.CF_pos; have z:=G.Z_ge
 have m:=G.m0_pos; have cw:=G.cw_pos
 have h:G.c0≤G.CF:=by
  have:G.cw≤1:=by
   unfold Geo.cw; refine inv_le_one_of_one_le₀ ?_
   have:=Real.one_le_exp (show 0≤G.m0*(G.a^2/48) by positivity); linarith
  unfold Geo.c0 Geo.CF; nlinarith
 unfold Geo.cz; rw[div_le_iff₀ (by linarith)]
 have e:G.f0*(200*G.Z)=8000*G.f0+200*G.CF:=by unfold Geo.Z; field_simp; ring
 nlinarith
lemma rad1_small (m:ℤ) {h H:ℝ} (hH:H≤ h):2*G.rad m h * |G.rad1 m h|≤2*(Real.exp (-H)+G.θ):=by
 have R0:=G.R0; have R1:=G.R1; have t0:=G.hθ
 have b:=G.rad_bd m h; have r0:=G.rad_pos m h; have:=G.a12
 obtain⟨r1,r3,-⟩:=G.rr_bd h
 have be:=G.be_pos m
 have M:|G.rr1 h|≤Real.exp (-H)+G.θ:=by
  have m1:|MM h|≤Real.exp (-H):=by
   rw[abs_of_pos (MM_pos h)]
   have:=sg_le_exp h; have s0:=sg_pos h; have s1:=sg_lt h
   have:MM h≤ sg h:=by unfold MM; nlinarith
   exact this.trans (‹sg h≤_›.trans (Real.exp_le_exp.2 (by linarith)))
  have m2:|G.τ0*(G.θ*MM (G.θ*h))|≤1*(G.θ*1):=bmul (by rw[abs_of_pos G.t0]; linarith[G.t1,G.d1]) (bmul (abs_of_pos t0).le (by rw[abs_of_pos (MM_pos _)]; linarith[MM_le (G.θ*h)]))
  unfold Geo.rr1; have:=bsub ((abs_neg _).le.trans m1) m2; linarith
 have E0:0≤Real.exp (-H)+G.θ:=by positivity
 have k:|G.rad1 m h|≤Real.exp (-H)+G.θ:=by
  have e:G.rad1 m h=G.R*(G.be m/G.rr h*Real.exp (-(G.be m/G.rr h)))*(G.rr1 h/G.rr h):=by
   unfold Geo.rad1; have:G.rr h≠0:=by linarith
   field_simp
  have u0:0<G.be m/G.rr h:=div_pos be (by linarith)
  have u:G.be m/G.rr h*Real.exp (-(G.be m/G.rr h))≤1:=by rw[Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)]; have:=Real.add_one_le_exp (G.be m/G.rr h); linarith
  have v:|G.rr1 h/G.rr h|≤Real.exp (-H)+G.θ:=by rw[abs_div,abs_of_pos (show 0<G.rr h by linarith)]; exact(div_le_self (abs_nonneg _) r1).trans M
  rw[e]
  have:=bmul (bmul (show |G.R|≤1 by rw[abs_of_pos R0]; linarith) (show |G.be m/G.rr h*Real.exp (-(G.be m/G.rr h))|≤1 by rw[abs_of_nonneg (by positivity)]; exact u)) v
  linarith
 have:=mul_le_mul (show G.rad m h≤1 by linarith[b.1]) k (abs_nonneg _) zero_le_one
 linarith
lemma ip_ss (c:ℝ) (v:Cf):ip (c•v) (c•v)=c^2*ip v v:=by rw[ip_smul_left,ip_smul_right]; ring
theorem zz_dil (W:Win G L hs C0 k) (A:At0 G lam (lam•X i) w) (O0:0<G.Om L hs (lam•X i)) (hz:0<G.zz L hs C0 k (lam•X i)) :
  ∃g l,HasGL (fun Y=>Real.log (G.zz L hs C0 k (lam•Y i))) X g l∧(∀p:ℝ,2≤ p→ p≤6→-(18*k*G.Z)≤ p*l+7/16*(p^2*ip g g)) ∧
   (¬ G.core L hs C0 (lam•X i)→ 1200*k*G.Z≤2*l+7/16*(2^2*ip g g)):=by
 have S:=W.toSml
 have t0:=G.hθ; have h1:=S.hs1; have a0:=G.ha
 have K1:(1:ℝ)≤ k:=by exact_mod_cast W.k1
 obtain⟨c0,c1⟩:=ce_bd W.C1 h1
 have Y0:0<G.yy L hs C0 (lam•X i):=by
  by_contra hc; push Not at hc
  unfold Geo.zz at hz; rw[show pz (G.yy L hs C0 (lam•X i))=0 from max_eq_right hc] at hz
  have:=W.k1; rw[zero_pow (by norm_num),mul_zero,zero_pow (by omega)] at hz; exact lt_irrefl _ hz
 have hhi:Hf L G.θ (lam•X i)<L/(2*G.θ)+hs+2:=by by_contra hc; push Not at hc; exact absurd (yy_far W.C1 h1 hc) (not_le.2 Y0)
 obtain⟨gh,lh,e,gf,lf,hh,b1,b2,b3,e1,e2,hf,l1,g1,v0,v1,w1⟩:=ff_dil S A (by linarith) O0.le
 have φ0:0<G.ff L hs (lam•X i):=by have:=G.m0_pos; exact mul_pos G.cw_pos (sub_pos.2 (Real.one_lt_exp_iff.2 (by positivity)))
 have hY:=hh.un' (Yo_d1 (G.H1 L C0) (ce C0 hs)) (Yo_d2 (G.H1 L C0)) (Yo_ct _)
 have hlo:=(Om_lo O0.le).1
 have hfar:L/(2*G.θ)+hs<Hf L G.θ (lam•X i)→ gf=0∧lf=0:=fun h=>by
  have ev:(fun _:Cf=>G.cw*(Real.exp (G.m0*(G.a^2/48))-1)) =ᶠ[nhds X] fun Y=>G.ff L hs (lam•Y i):=
   (hh.cd.continuousAt.eventually (lt_mem_nhds h)).mono fun Y hY=>by
    show G.cw*(Real.exp (G.m0*(G.a^2/48))-1)=G.cw*(Real.exp (G.m0*G.Om L hs (lam•Y i))-1)
    rw[Om_far (by linarith) S.L0 (le_of_lt hY)]
  exact hf.uniq ((HasGL.const _ X).congr ev)
 set t:=Hf L G.θ (lam•X i) with ht
 set φ:=G.ff L hs (lam•X i) with hφ
 have Yd:0<Yo (G.H1 L C0) (ce C0 hs) t:=Y0
 obtain⟨y1,y2,y3,y4⟩:=Yo_bd c0 c1 W.H5 Yd
 set Y:=Yo (G.H1 L C0) (ce C0 hs) t with hYd
 set η:=Yo1 (G.H1 L C0) t/Y with hη
 set ζ:=Yo2 (G.H1 L C0) t/Y with hζ
 have hlY:HasGL (fun Z=>Real.log (G.yy L hs C0 (lam•Z i))) X (η•gh) (η*lh+1/2*(ζ-η^2)*ip gh gh):=by
  have h:=hY.rf log_Rf Yd
  have eg:Y⁻¹•Yo1 (G.H1 L C0) t•gh=η•gh:=by rw[smul_smul]; congr 1; rw[hη]; ring
  simp only[←hYd,←ht] at h
  rw[eg] at h
  refine h.el ?_
  rw[ip_smul_left,ip_smul_right,hη,hζ]; field_simp; ring
 set AA:=φ⁻¹•gf with hAA
 set D:=φ⁻¹*lf with hD
 have hlf:HasGL (fun Z=>Real.log (G.ff L hs (lam•Z i))) X AA (D-1/2*ip AA AA):=by
  refine(hf.rf log_Rf φ0).el ?_
  rw[hAA,ip_smul_left,ip_smul_right]; simp only[←hφ]; rw[pow_two,mul_inv,hD]; ring
 have tot:HasGL (fun Z=>Real.log (G.zz L hs C0 k (lam•Z i))) X ((3*k:ℝ)•(AA+η•gh)) (3*k*(D-1/2*ip AA AA+(η*lh+1/2*(ζ-η^2)*ip gh gh))):=by
  refine((hlf.add hlY).cmul (3*k)).congr ?_
  filter_upwards[hf.cd.continuousAt.eventually (lt_mem_nhds φ0),hY.cd.continuousAt.eventually (lt_mem_nhds Yd)] with Z z1 z2
  have z2':0<G.yy L hs C0 (lam•Z i):=z2
  unfold Geo.zz; rw[show pz (G.yy L hs C0 (lam•Z i))=G.yy L hs C0 (lam•Z i) from max_eq_left z2'.le]
  rw[Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]; push_cast; ring
 clear_value AA
 have form:∀p:ℝ,p*(3*k*(D-1/2*ip AA AA+(η*lh+1/2*(ζ-η^2)*ip gh gh)))+7/16*(p^2*ip ((3*k:ℝ)•(AA+η•gh)) ((3*k:ℝ)•(AA+η•gh))) =
   (3*k*p)*(D-1/2*ip AA AA+(η*lh+1/2*(ζ-η^2)*ip gh gh))+7/16*(3*k*p)^2*ip (AA+η•gh) (AA+η•gh):=fun p=>by
  rw[ip_ss]; ring
 have Zg:=G.Z_ge; have f0:=G.f0_pos; have CF:=G.CF_pos; have cz:=G.cz_pos; have czl:=G.cz_le; have cc:=G.c0_pos
 have eZ:G.CF/G.f0=G.Z-40:=by unfold Geo.Z; ring
 have Dl:-(G.Z-40)≤D:=by
  rw[←eZ]
  rcases le_or_gt φ G.f0 with h | h
  ·have:=(w1 h).1
   have:0≤D:=mul_nonneg (inv_nonneg.2 φ0.le) (by linarith)
   have:0≤G.CF/G.f0:=by positivity
   linarith
  ·have:|D|≤G.CF/G.f0:=by
    rw[hD,abs_mul,abs_of_pos (inv_pos.2 φ0),←div_eq_inv_mul]
    exact div_le_div₀ CF.le l1 f0 h.le
   linarith[(abs_le.1 this).1]
 refine⟨_,_,tot,fun p p2 p6=>?_,fun nc=>?_⟩
 ·rw[form]
  have q6:6≤3*k*p:=by nlinarith
  have q18:3*k*p≤18*k:=by nlinarith
  by_cases bk:2*ce C0 hs≤ sg (ro t-G.H1 L C0)
  ·obtain⟨n1,n2⟩:=y1 bk
   refine le_trans ?_ (rate_low (A:=AA) (D:=D) q6 n1 n2 b3 b1)
   have:=mul_le_mul_of_nonneg_left (show -G.Z≤D-40 by linarith) (show 0≤3*k*p by linarith)
   have:=mul_le_mul_of_nonneg_right q18 (show 0≤G.Z by linarith); linarith
  ·have tf:L/(2*G.θ)+hs<t:=by
    by_contra hc; push Not at hc
    exact bk (bulk (by rw[abs_le]; constructor<;>linarith))
   obtain⟨z1,z2⟩:=hfar tf
   obtain⟨n1,n2⟩:=y2 (not_le.1 bk)
   have r:=rate_far q6 n1 n2 b2 b1
   have a1:AA=0:=by rw[hAA,z1,smul_zero]
   have d1:D=0:=by rw[hD,z2,mul_zero]
   rw[a1,d1,zero_add,ip_zero_left]
   have:0≤18*k*G.Z:=by positivity
   have:=sq_nonneg (3*k*p); linarith
 ·rw[form]
  have kb:=W.kb
  set q:=3*(k:ℝ)*2 with hq
  have q6:6≤ q:=by linarith
  have ek:6*(k:ℝ)=q:=by rw[hq]; ring
  rw[ek] at kb
  have czz:0<G.CF/G.cz^2:=by positivity
  have goal:1200*k*G.Z=q*(200*G.Z):=by rw[hq]; ring
  rw[goal]
  by_cases bk:2*ce C0 hs≤ sg (ro t-G.H1 L C0)
  ·obtain⟨n1,n2⟩:=y1 bk
   by_cases cl:φ<G.cz
   ·refine le_trans ?_ (rate_low (A:=AA) (D:=D) q6 n1 n2 b3 b1)
    have d1:40+200*G.Z≤D:=by
     have e:40+200*G.Z=G.cz⁻¹*G.c0:=by unfold Geo.cz; field_simp
     rw[e]; exact mul_le_mul (inv_anti₀ φ0 cl.le) (w1 (by linarith)).1 cc.le (inv_pos.2 φ0).le
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
   ·push Not at cl
    have ht1:G.H1 L C0 < |t|:=by by_contra hc; push Not at hc; exact nc ⟨cl,hc⟩
    have A2:ip AA AA≤G.CF/G.cz^2:=by
     rw[hAA,ip_smul_left,ip_smul_right]
     have:φ⁻¹*(φ⁻¹*ip gf gf)=ip gf gf/φ^2:=by field_simp
     rw[this]; exact div_le_div₀ CF.le g1 (by positivity) (pow_le_pow_left₀ cz.le cl 2)
    have H5:=W.H5
    have r:=rate_mid (A:=AA) (e:=e) (D:=D) (M:=1/2*(G.CF/G.cz^2)+9) q6 n1 n2 b3 b1 e1 e2 (by rw[hAA,ip_smul_left]; exact mul_nonneg (inv_nonneg.2 φ0.le) v0) ?_ (by linarith)
    ·refine le_trans ?_ r
     have:=mul_le_mul_of_nonneg_left (show 200*G.Z≤D-(1/2*(G.CF/G.cz^2)+9)+q/50 by linarith) (show 0≤ q by linarith)
     linarith
    ·rcases le_total 0 t with ht2 | ht2
     ·right
      rw[abs_of_nonneg ht2] at ht1
      refine⟨y3 ht1.le,?_⟩
      have:L/(2*G.θ)≥0:=S.H0.1.le
      obtain⟨m,hm⟩:=v1 (by linarith)
      have r1:=rad1_small (G:=G) m ht1.le
      have m0:=G.m0_pos
      have:ip gf e≤G.cz/10:=by
       refine hm.trans (le_trans ?_ W.sm)
       refine mul_le_mul_of_nonneg_left ?_ (by linarith); linarith
      rw[hAA,ip_smul_left,←div_eq_inv_mul,div_le_iff₀ φ0]; linarith
     ·left; rw[abs_of_nonpos ht2] at ht1; exact y4 (by linarith)
  ·have tf:L/(2*G.θ)+hs<t:=by
    by_contra hc; push Not at hc
    exact bk (bulk (by rw[abs_le]; constructor<;>linarith))
   obtain⟨z1,z2⟩:=hfar tf
   obtain⟨n1,n2⟩:=y2 (not_le.1 bk)
   have r:=rate_far q6 n1 n2 b2 b1
   have a1:AA=0:=by rw[hAA,z1,smul_zero]
   have d1:D=0:=by rw[hD,z2,mul_zero]
   rw[a1,d1,zero_add,ip_zero_left]
   have:=mul_le_mul_of_nonneg_left (show 200*G.Z≤ q/10 by linarith) (show 0≤ q by linarith)
   linarith
end FV
end
section
namespace FV
variable{ε δ:ℝ} {G:Geo ε δ} {L hs C0:ℝ} {k N:ℕ} {X:Cf} {i:Fin 3}
noncomputable def Geo.U (G:Geo ε δ):ℝ:=1/G.θ^2
lemma In.nn0 (h:In G L hs (X i)):0<nn (X i):=by
 by_cases z:zc (X i)=0
 ·have:=h.2 z; unfold nn; positivity
 ·have:=nq_pos z; have e:nn (X i)=nq (X i)+X i 2^2:=by unfold nn nq; ring
  rw[e]; positivity
lemma In.ff0 (h:In G L hs (X i)):0<G.ff L hs (X i):=by have:=G.m0_pos; have:=h.1; exact mul_pos G.cw_pos (sub_pos.2 (Real.one_lt_exp_iff.2 (by positivity)))
lemma U_pos (G:Geo ε δ):0<G.U:=by have:=G.hθ; unfold Geo.U; positivity
lemma scale_bd (S:Sml G L hs) (h:In G L hs (X i)) (hh:Hf L G.θ (X i)<L/(2*G.θ)+3*hs) :
  G.U/nn (X i)≤1/(G.θ^2*nq (X i))∧1/(G.θ^2*nq (X i))≤2*(G.U/nn (X i)):=by
 have t:=G.hθ
 obtain⟨n0,n1,n2⟩:=nn_nq (L:=L) t (S.zc hh) (S.chi h.1.le hh.le)
 have m0:=h.nn0
 have e:1/(G.θ^2*nq (X i))=G.U/nq (X i):=by unfold Geo.U; field_simp
 rw[e]
 refine⟨div_le_div_of_nonneg_left (U_pos G).le n0 n1,?_⟩
 rw[←mul_div_assoc,div_le_div_iff₀ n0 m0]
 have:=mul_le_mul_of_nonneg_left n2 (U_pos G).le; linarith
theorem ff_true (S:Sml G L hs) (h:In G L hs (X i)):∃g l,HasGL (fun Y=>G.ff L hs (Y i)) X g l∧(∀k,k≠i→ g k=0)∧ip g g≤2*G.CF*G.U/nn (X i)∧|l|≤2*G.CF*G.U/nn (X i) ∧
  (G.ff L hs (X i)≤G.f0→ min G.c0 (G.c1 hs)*G.U/nn (X i)≤ l∧min G.c0 (G.c1 hs)*G.U/nn (X i)≤ ip g g):=by
 have t:=G.hθ; have h1:=S.hs1; have n0:=h.nn0; have CF:=G.CF_pos; have U0:=U_pos G; have a0:=G.ha
 have H0:=S.H0
 rcases lt_or_ge (Hf L G.θ (X i)) (L/(2*G.θ)+2*hs) with hh | hh
 ·have h3:Hf L G.θ (X i)<L/(2*G.θ)+3*hs:=by linarith
  obtain⟨lam,w,l0,e,A,sc⟩:=dil_at G (S.zc h3)
  obtain⟨s1,s2⟩:=scale_bd S h h3
  obtain⟨gh,lh,e',g,l,-,-,-,-,-,-,hf,l1,g1,-,-,w1⟩:=ff_dil S A (by rw[e]; exact hh.le) (by rw[e]; exact h.1.le)
  have H:=hf.undil l0
  rw[e] at w1
  have G0:=ip_self_nonneg g
  have Λ0:0<(lam⁻¹)^2:=by positivity
  rw[←sc] at s1 s2
  have eg:ip (lam⁻¹•g) (lam⁻¹•g)=(lam⁻¹)^2*ip g g:=ip_ss _ _
  have c0:=G.c0_pos
  have c1:0<G.c1 hs:=by have:=G.rmin_pos; unfold Geo.c1; positivity
  refine⟨_,_,H,fun k hk=>H.slot (F:=G.ff L hs) hk,?_,?_,fun hf=>?_⟩
  ·rw[eg]; have:=mul_le_mul s2 g1 G0 (by positivity); refine this.trans (le_of_eq (by ring))
  ·rw[abs_mul,abs_of_pos Λ0]; have:=mul_le_mul s2 l1 (abs_nonneg _) (by positivity); refine this.trans (le_of_eq (by ring))
  ·obtain⟨w2,w3⟩:=w1 hf
   have m0:0< min G.c0 (G.c1 hs):=lt_min c0 c1
   constructor
   ·have:=mul_le_mul s1 ((min_le_left _ (G.c1 hs)).trans w2) m0.le Λ0.le; refine(le_of_eq (by ring)).trans this
   ·rw[eg]; have:=mul_le_mul s1 ((min_le_right G.c0 _).trans w3) m0.le Λ0.le; refine(le_of_eq (by ring)).trans this
 ·have ev:(fun _:Cf=>G.cw*(Real.exp (G.m0*(G.a^2/48))-1)) =ᶠ[nhds X] fun Y=>G.ff L hs (Y i):=
   (Hf_ev (c:=L/(2*G.θ)+hs) t (by linarith) h.2 (by linarith)).mono fun Y hY=>by
    show G.cw*(Real.exp (G.m0*(G.a^2/48))-1)=G.cw*(Real.exp (G.m0*G.Om L hs (Y i))-1)
    rw[Om_far (by linarith) S.L0 hY]
  have p:0≤2*G.CF*G.U/nn (X i):=by positivity
  refine⟨0,0,(HasGL.const _ X).congr ev,fun _ _=>rfl,by rw[ip_zero_left]; exact p,by rw[abs_zero]; exact p,fun hf=>?_⟩
  exfalso
  have he:G.cw*(Real.exp (G.m0*(G.a^2/48))-1)=G.ff L hs (X i):=ev.self_of_nhds
  rw[←he] at hf
  have m:=G.m0_pos
  have:G.f0<G.cw*(Real.exp (G.m0*(G.a^2/48))-1):=mul_lt_mul_of_pos_left (sub_lt_sub_right (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left (by have:=sq_pos_of_pos a0; linarith) (by linarith))) 1) G.cw_pos
  linarith
lemma zz_le (h:0≤G.Om L hs (X i)) (c:0≤ ce C0 hs):G.zz L hs C0 k (X i)≤1:=by
 obtain⟨f0,f1⟩:=ff_bd h
 have y:pz (G.yy L hs C0 (X i))≤1:=max_le (by unfold Geo.yy Yo; have:=sg_lt (ro (Hf L G.θ (X i))-G.H1 L C0); linarith) zero_le_one
 exact pow_le_one₀ (mul_nonneg (pow_nonneg f0 3) (pow_nonneg (pz_nonneg _) 3)) (mul_le_one₀ (pow_le_one₀ f0 (by linarith)) (pow_nonneg (pz_nonneg _) 3) (pow_le_one₀ (pz_nonneg _) y))
theorem zz_cd (W:Win G L hs C0 k) (h:In G L hs (X i)):ContDiffAt ℝ 2 (fun Y:Cf=>G.zz L hs C0 k (Y i)) X:=by
 have S:=W.toSml; have t:=G.hθ; have h1:=S.hs1; have H0:=S.H0
 rcases lt_or_ge (Hf L G.θ (X i)) (L/(2*G.θ)+3*hs) with hh | hh
 ·obtain⟨g,l,a,-⟩:=ff_true S h
  obtain⟨g',b,-⟩:=Hf_GL (L:=L) t (S.zc hh)
  have c:=(b.un' (Yo_d1 (G.H1 L C0) (ce C0 hs)) (Yo_d2 (G.H1 L C0)) (Yo_ct _)).un' (fun u=>(pz3 u).1) (fun u=>(pz3 u).2) (by have:=pz_ct; fun_prop)
  exact((a.cd.pow 3).mul c.cd).pow k
 ·have ev:(fun _:Cf=>(0:ℝ)) =ᶠ[nhds X] fun Y=>G.zz L hs C0 k (Y i):=
   (Hf_ev (c:=L/(2*G.θ)+hs+2) t (by linarith) h.2 (by linarith)).mono fun Y hY=>by
    show(0:ℝ)=(_*pz (G.yy L hs C0 (Y i))^3)^k
    rw[show pz (G.yy L hs C0 (Y i))=0 from max_eq_right (yy_far W.C1 h1 hY),zero_pow (by norm_num),mul_zero,zero_pow (by have:=W.k1; omega)]
  exact((HasGL.const _ X).congr ev).cd
theorem zz_true (W:Win G L hs C0 k) (h:In G L hs (X i)) (hz:0<G.zz L hs C0 k (X i)) :
  ∃g l,HasGL (fun Y=>Real.log (G.zz L hs C0 k (Y i))) X g l∧(∀k,k≠i→ g k=0)∧(∀p:ℝ,2≤ p→ p≤6→-(36*k*G.Z*G.U*(nn (X i))⁻¹)≤ p*l+7/16*(p^2*ip g g)) ∧
   (¬ G.core L hs C0 (X i)→ 1200*k*G.Z*G.U*(nn (X i))⁻¹≤2*l+7/16*(2^2*ip g g)):=by
 have S:=W.toSml; have h1:=S.hs1
 have hh:Hf L G.θ (X i)<L/(2*G.θ)+3*hs:=by
  by_contra hc; push Not at hc
  unfold Geo.zz at hz
  rw[show pz (G.yy L hs C0 (X i))=0 from max_eq_right (yy_far W.C1 h1 (by linarith)),zero_pow (by norm_num),mul_zero,zero_pow (by have:=W.k1; omega)] at hz
  exact lt_irrefl _ hz
 obtain⟨lam,w,l0,e,A,sc⟩:=dil_at G (S.zc hh)
 obtain⟨s1,s2⟩:=scale_bd S h hh
 obtain⟨g,l,a,b,c⟩:=zz_dil W A (by rw[e]; exact h.1) (by rw[e]; exact hz)
 have H:=HasGL.undil (F:=fun x=>Real.log (G.zz L hs C0 k x)) l0 a
 rw[←sc] at s1 s2; rw[e] at c
 have eg:ip (lam⁻¹•g) (lam⁻¹•g)=(lam⁻¹)^2*ip g g:=ip_ss _ _
 have Λ0:0<(lam⁻¹)^2:=by positivity
 have Zg:=G.Z_ge
 refine⟨_,_,H,fun k' hk=>H.slot (F:=fun x=>Real.log (G.zz L hs C0 k x)) hk,fun p p2 p6=>?_,fun nc=>?_⟩
 ·rw[eg]
  have x:=mul_le_mul_of_nonneg_left (b p p2 p6) Λ0.le
  have y:=mul_le_mul_of_nonneg_right s2 (show 0≤18*k*G.Z by positivity)
  rw[div_eq_mul_inv] at y; linarith
 ·rw[eg]
  have x:=mul_le_mul_of_nonneg_left (c nc) Λ0.le
  have y:=mul_le_mul_of_nonneg_right s1 (show 0≤1200*k*G.Z by positivity)
  rw[div_eq_mul_inv] at y; linarith
noncomputable def Geo.bn (G:Geo ε δ) (N:ℕ):ℝ:=(49*G.K^2*(((G.rmin^2)^N)⁻¹)^3)⁻¹
noncomputable def Geo.bu (G:Geo ε δ) (L hs:ℝ) (N:ℕ) (x:Pt):ℝ:=G.bn N*G.bb L hs N x
lemma bn_pos (G:Geo ε δ) (N:ℕ):0<G.bn N:=by have:=G.rmin_pos; have:=G.K1; unfold Geo.bn; positivity
theorem bu_true (S:Sml G L hs) (h:In G L hs (X i)) {κ:ℝ} (N1:1≤N) (κ0:0≤κ) (hN:6+κ≤N*(G.rmin^2/(10*hs^2))) :
  0≤G.bu L hs N (X i)∧G.bu L hs N (X i)≤1∧ContDiffAt ℝ 2 (fun Y:Cf=>G.bu L hs N (Y i)) X∧(Hf L G.θ (X i)≤L/(2*G.θ)+hs→ G.bn N≤G.bu L hs N (X i)) ∧
  (0<G.bu L hs N (X i)→∃g l,HasGL (fun Y=>Real.log (G.bu L hs N (Y i))) X g l∧(∀k,k≠i→ g k=0)∧κ*G.U*(nn (X i))⁻¹≤ l+7/16*ip g g):=by
 have t:=G.hθ; have h1:=S.hs1; have H0:=S.H0; have b0:=bn_pos G N
 have hs0:0<hs:=by linarith
 have n0:0≤G.bu L hs N (X i):=mul_nonneg b0.le (bb_nonneg _ _)
 rcases lt_or_ge (Hf L G.θ (X i)) (L/(2*G.θ)+3*hs) with hh | hh
 ·obtain⟨lam,w,l0,e,A,sc⟩:=dil_at G (S.zc hh)
  obtain⟨s1,s2⟩:=scale_bd S h hh
  have O0:0≤G.Om L hs (lam•(lam⁻¹•X) i):=by rw[e]; exact h.1.le
  have r:=(bb_RT (N:=N) (κ:=κ) (by linarith) S.L0 S.L1 (by linarith[S.th,S.L1]) A (by rw[e]; exact hh.le) O0 N1 κ0 hN).cmul b0.le
  refine⟨n0,?_,?_,fun hl=>?_,fun pos=>?_⟩
  ·have:=bb_le (L:=L) (N:=N) hs0 A O0; rw[e] at this
   have:=mul_le_mul_of_nonneg_left this b0.le
   refine this.trans (le_of_eq ?_); unfold Geo.bn
   have:=G.rmin_pos; have:=G.K1; exact inv_mul_cancel₀ (by positivity)
  ·obtain⟨g,l,Y,a,-⟩:=r
   exact(HasGL.undil (F:=G.bu L hs N) l0 a).cd
  ·have:=bb_ge (L:=L) hs0 N1 A (by rw[e]; exact hl) O0; rw[e] at this
   have:=mul_le_mul_of_nonneg_left this b0.le; rw[mul_one] at this; exact this
  ·obtain⟨g,l,a,b⟩:=r.log (by rw[e]; exact pos)
   have H:=HasGL.undil (F:=fun x=>Real.log (G.bu L hs N x)) l0 a
   refine⟨_,_,H,fun k' hk=>H.slot (F:=fun x=>Real.log (G.bu L hs N x)) hk,?_⟩
   rw[ip_ss]
   rw[←sc] at s1
   have x:=mul_le_mul_of_nonneg_left b (show 0≤(lam⁻¹)^2 by positivity)
   have y:=mul_le_mul_of_nonneg_right s1 κ0
   rw[div_eq_mul_inv] at y; linarith
 ·have z:G.bu L hs N (X i)=0:=by unfold Geo.bu; rw[bb_far hs0 (by linarith),mul_zero]
  have ev:(fun _:Cf=>(0:ℝ)) =ᶠ[nhds X] fun Y=>G.bu L hs N (Y i):=
   (Hf_ev (c:=L/(2*G.θ)+2*hs) t (by linarith) h.2 (by linarith)).mono fun Y hY=>by show(0:ℝ)=G.bn N*G.bb L hs N (Y i); rw[bb_far hs0 hY,mul_zero]
  refine⟨n0,by rw[z]; norm_num,((HasGL.const _ X).congr ev).cd,fun hl=>by linarith,fun pos=>by rw[z] at pos; exact absurd pos (lt_irrefl _)⟩
end FV
end
section
namespace FV
structure Ph (X:Cf) (φ:Fin 3→ Cf→ℝ) (U C c φ0:ℝ):Prop where
 n0:∀i,0<nn (X i)
 p0:∀i,0<φ i X
 p1:∀i,φ i X≤1/12
 gl:∀i,∃g l,HasGL (φ i) X g l∧(∀k,k≠i→ g k=0)∧ip g g≤C*U/nn (X i)∧|l|≤C*U/nn (X i) ∧
  (φ i X≤φ0→ c*U/nn (X i)≤ l∧c*U/nn (X i)≤ ip g g)
noncomputable def Df (φ:Fin 3→ Cf→ℝ) (i:Fin 3) (Y:Cf):ℝ:=φ i Y*qf Y i
noncomputable def rf (φ:Fin 3→ Cf→ℝ) (Y:Cf):ℝ:=Real.sqrt (∑i,Df φ i Y^2)
noncomputable def Bs (φ:Fin 3→ Cf→ℝ) (C3 C4:ℝ) (Y:Cf):ℝ:=sm (fun i=>1/2*Real.log (nn (Y i))) (rf φ Y)-C3*rf φ Y-C4 *∑i,Df φ i Y
lemma cs3 (e:Fin 3→ℝ) (he:∑i,e i^2=1) (v:Fin 3→ Cf):ip (∑i,e i•v i) (∑i,e i•v i)≤∑i,ip (v i) (v i):=by
 set m:=∑i,e i•v i with hm
 have h:=Finset.sum_nonneg fun i (_:i∈Finset.univ)=>ip_self_nonneg (v i+(-(e i))•m)
 simp only[ip_add_self,ip_smul_left,ip_smul_right] at h
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib] at h
 have e1:∑i,2*(-(e i)*ip (v i) m) = -2*ip m m:=by
  conv_rhs=>rw[hm,ip_sum_left,←hm]
  rw[Finset.mul_sum]; exact Finset.sum_congr rfl fun i _=>by rw[ip_smul_left]; ring
 have e2:∑i,-(e i)*(-(e i)*ip m m)=ip m m:=by
  have:∀i,-(e i)*(-(e i)*ip m m)=e i^2*ip m m:=fun i=>by ring
  simp only[this]; rw[←Finset.sum_mul,he,one_mul]
 rw[e1,e2] at h; linarith
lemma spread {e a:Fin 3→ℝ} {g:Fin 3→ Cf} (V:Fin 3→ Cf) (he:∑i,e i^2=1) (sl:∀i,∀k,k≠i→ g i k=0) :
  ∑i,(1-e i^2)*(a i^2*ip (g i) (g i))≤2*(∑i,ip (a i•g i+V i) (a i•g i+V i)-ip (∑i,e i•(a i•g i+V i)) (∑i,e i•(a i•g i+V i)))+2 *∑i,ip (V i) (V i):=by
 have e3:ip (∑i,e i•a i•g i) (∑i,e i•a i•g i) =∑i,e i^2*(a i^2*ip (g i) (g i)):=by
  rw[ip_sum_left]; refine Finset.sum_congr rfl fun i _=>?_
  rw[ip_sum_right,Finset.sum_eq_single i]
  ·simp only[ip_smul_left,ip_smul_right]; ring
  ·intro j _ hj; simp only[ip_smul_left,ip_smul_right,slot_orth hj.symm (sl i) (sl j)]; ring
  ·simp
 have e4:∀i,a i^2*ip (g i) (g i)=ip (a i•g i) (a i•g i):=fun i=>by rw[ip_smul_left,ip_smul_right]; ring
 have h:=cs3 e he fun i=>a i•g i+(2:ℝ)•V i
 have h':=ip_self_nonneg (∑i,e i•V i)
 have e1:∑i,e i•(a i•g i+V i) =∑i,e i•a i•g i +∑i,e i•V i:=by rw[←Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _=>smul_add _ _ _
 have e2:∑i,e i•(a i•g i+(2:ℝ)•V i) =∑i,e i•a i•g i+(2:ℝ)•∑i,e i•V i:=by rw[Finset.smul_sum,←Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _=>by rw[smul_add,smul_comm (e i) (2:ℝ)]
 rw[e2] at h; rw[e1]
 simp only[sub_mul,one_mul,Finset.sum_sub_distrib]
 rw[←e3]; simp only[e4]
 simp only[ip_add_self,ip_smul_left (c:=(2:ℝ)),ip_smul_right (c:=(2:ℝ)),Finset.sum_add_distrib,←Finset.mul_sum] at h ⊢
 linarith
lemma ip_abs (a b:Cf) {s:ℝ} (s0:0<s):|ip a b|≤ s/2*ip a a+1/(2*s)*ip b b:=by
 have h1:=ip_self_nonneg (s•a+b); have h2:=ip_self_nonneg (s•a+(-1:ℝ)•b)
 rw[ip_add_self] at h1 h2; simp only[ip_smul_left,ip_smul_right] at h1 h2
 have e:s/2*ip a a+1/(2*s)*ip b b=(s*(s*ip a a)+ip b b)/(2*s):=by field_simp
 rw[e,le_div_iff₀ (by positivity),←abs_of_pos (show 0<2*s by positivity),←abs_mul,abs_le]
 constructor<;>linarith
lemma exp_y {x r:ℝ} (x0:0<x) (x1:x≤1) (r0:0<r) (r1:r≤1/12) :
  Real.exp (-(-(1/2*Real.log x)/r))≤ x^6∧Real.exp (-(-(1/2*Real.log x)/r))*(-(1/2*Real.log x)/r)^2≤8*x^3:=by
 have lx:=Real.log_nonpos x0.le x1
 set y:=-(1/2*Real.log x)/r with hy
 have y1:-(6*Real.log x)≤ y:=by rw[hy,le_div_iff₀ r0]; nlinarith
 have y0:0≤ y:=by linarith
 constructor
 ·have:x^6=Real.exp (6*Real.log x):=by rw[show(6:ℝ)=((6:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log x0]
  rw[this]; exact Real.exp_le_exp.2 (by linarith)
 ·have a:Real.exp (-(y/2))≤ x^3:=by
   have:x^3=Real.exp (3*Real.log x):=by rw[show(3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log x0]
   rw[this]; exact Real.exp_le_exp.2 (by linarith)
  have b:y^2*Real.exp (-(y/2))≤8:=by
   have:=Real.quadratic_le_exp_of_nonneg (x:=y/2) (by linarith)
   rw[Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]; nlinarith
  have e:Real.exp (-y)*y^2=(y^2*Real.exp (-(y/2)))*Real.exp (-(y/2)):=by rw[mul_assoc,←Real.exp_add]; rw[show -(y/2) + -(y/2) = -y by ring]; ring
  rw[e]; exact mul_le_mul b a (Real.exp_pos _).le (by norm_num)
variable{X:Cf} {φ:Fin 3→ Cf→ℝ} {U C c φ0:ℝ}
theorem Ph.pack (F:Ph X φ U C c φ0) (hU:1≤U) (hU2:2000/c≤U) (hC:0≤C) (hc:0<c) (h0:0<φ0) {t:Fin 3} (ht:∀i,nn (X i)≤ nn (X t)) :
  ∃(gD:Fin 3→ Cf) (lD:Fin 3→ℝ) (gr:Cf) (lr S:ℝ),(∀i,HasGL (Df φ i) X (gD i) (lD i))∧HasGL (rf φ) X gr lr∧0<rf φ X∧rf φ X≤1/12 ∧
   0≤S∧lr =∑i,Df φ i X/rf φ X*lD i+S/(2*rf φ X)∧(∀i,0≤Df φ i X/rf φ X∧Df φ i X/rf φ X≤1) ∧
   (∀i,ip (gD i) (gD i)≤(2*(500+C))*(U/nn (X t)))∧ip gr gr≤3*(2*(500+C))*(U/nn (X t))∧(∀i,|lD i|≤(2*(500+C))*(U/nn (X t))) ∧
   (∀i,i≠t→(nn (X i)/nn (X t))^3*(U/nn (X t))/rf φ X≤16/c*(S/rf φ X)+(2/φ0+1)*(U/nn (X t))) ∧
   (∀d0,d0<φ0/2→(∀i,Df φ i X≤ d0)→∀s,0≤ s→ 2*d0/φ0≤ s^2→ 500/U≤ s→ 500/U≤ s^2→ 2000/c/U≤ s→ 0<s →
    (∀i,i≠t→(nn (X i)/nn (X t))^3*(U/nn (X t))/rf φ X≤16/c*(S/rf φ X)+(2/φ0+1)*s*(U/nn (X t))) ∧
    (∀i,-((2+2*C)*s*(U/nn (X t)))≤ lD i)∧(c/2-(2+C)*s)*(U/nn (X t))≤ lD t):=by
 have hn:=F.n0
 choose g l h1 h2 h3 h4 h5 using F.gl
 choose v lq k1 k2 k3 using fun i=>qf_GL hn i
 obtain⟨a1,a2,a3,a4⟩:=top_facts hn ht
 have qb:=qf_bd hn ht
 have q0:=qf_nonneg X
 have qs:=qf_sq hn
 have m0:=hn t; have N0:=N1_pos hn
 set m:=nn (X t) with hm
 set κ:=U/m with hκ
 have κ0:0<κ:=by positivity
 have x0:∀i,0<nn (X i)/m:=fun i=>div_pos (hn i) m0
 have x1:∀i,nn (X i)/m≤1:=fun i=>(div_le_one m0).2 (ht i)
 have Uκ:∀i,U/nn (X i)=κ/(nn (X i)/m):=fun i=>by have:=hn i; rw[hκ]; field_simp
 have q1:∀i,qf X i≤1:=fun i=>(qb i).2.trans (pow_le_one₀ (x0 i).le (x1 i))
 have qt:1/2≤ qf X t:=by have:=(qb t).1; rwa [←hm,div_self m0.ne',one_pow] at this
 have N500:500/N1 X≤500/U*κ:=by rw[hκ,div_mul_div_comm,mul_comm U m,mul_div_mul_right _ _ (by linarith:U≠0)]; exact div_le_div_of_nonneg_left (by norm_num) m0 a1
 have N5:500/N1 X≤500*κ:=N500.trans (mul_le_mul_of_nonneg_right (div_le_self (by norm_num) hU) κ0.le)
 have hD:∀i,HasGL (Df φ i) X (qf X i•g i+φ i X•∑k,v i k•er X k) (φ i X*lq i+qf X i*l i+ip (g i) (∑k,v i k•er X k)):=fun i=>by
  have:=(h1 i).mul (k1 i)
  rw[add_comm (φ i X•_)] at this
  exact this
 have D0:∀i,0≤Df φ i X:=fun i=>mul_nonneg (F.p0 i).le (q0 i)
 have Dt:0<Df φ t X:=mul_pos (F.p0 t) (by linarith)
 have S0:0 <∑i,Df φ i X^2:=Finset.sum_pos' (fun i _=>sq_nonneg _) ⟨t,Finset.mem_univ t,by positivity⟩
 obtain⟨gr,lr,r1,r2,r3⟩:=rt_GL hD S0
 have r1':HasGL (rf φ) X gr lr:=r1
 have rd:Real.sqrt (∑i,Df φ i X^2)=rf φ X:=rfl
 rw[rd] at r2 r3
 have r0:0<rf φ X:=Real.sqrt_pos.2 S0
 have rsq:rf φ X^2 =∑i,Df φ i X^2:=Real.sq_sqrt S0.le
 set r:=rf φ X with hr
 set e:Fin 3→ℝ:=fun i=>Df φ i X/r with he
 have es:∑i,e i^2=1:=by simp only[he,div_pow]; rw[←Finset.sum_div,←rsq,div_self (by positivity)]
 have e0:∀i,0≤ e i:=fun i=>div_nonneg (D0 i) r0.le
 have Dr:∀i,Df φ i X≤ r:=fun i=>by
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f:=fun i=>Df φ i X^2) (fun j _=>sq_nonneg _) (Finset.mem_univ i)
 have rle:r≤1/12:=by
  rw[hr]; refine Real.sqrt_le_iff.2 ⟨by norm_num,?_⟩
  have:∀i,Df φ i X^2≤(1/12)^2*qf X i^2:=fun i=>by unfold Df; rw[mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (F.p0 i).le (F.p1 i) 2) (sq_nonneg _)
  refine(Finset.sum_le_sum fun i _=>this i).trans ?_
  rw[←Finset.mul_sum,qs,mul_one]
 have SP:=spread (a:=fun i=>qf X i) (fun i=>φ i X•∑k,v i k•er X k) es h2
 rw[←r2] at SP
 set S:=∑i,ip (qf X i•g i+φ i X•∑k,v i k•er X k) (qf X i•g i+φ i X•∑k,v i k•er X k)-ip gr gr with hSd
 have e1:∀i,e i^2≤1:=fun i=>by rw[←es]; exact Finset.single_le_sum (f:=fun i=>e i^2) (fun j _=>sq_nonneg _) (Finset.mem_univ i)
 have tn:∀i,0≤(1-e i^2)*(qf X i^2*ip (g i) (g i)):=fun i=>mul_nonneg (by linarith[e1 i]) (mul_nonneg (sq_nonneg _) (ip_self_nonneg _))
 have S0':0≤S:=by have:=cs3 e es fun i=>qf X i•g i+φ i X•∑k,v i k•er X k; rw[←r2] at this; linarith
 have VV:∑i,ip (φ i X•∑k,v i k•er X k) (φ i X•∑k,v i k•er X k)≤125*r*(κ/U):=by
  have:125*r*(κ/U)=3*(125/3*r*(κ/U)):=by ring
  rw[this]
  refine(Finset.sum_le_card_nsmul _ _ (125/3*r*(κ/U)) fun i _=>?_).trans (by simp)
  rw[ip_smul_left,ip_smul_right]
  have a:=mul_le_mul_of_nonneg_right N500 (q0 i)
  have a:=(k2 i).trans a
  have p:=F.p0 i
  have b:=mul_le_mul_of_nonneg_left a (mul_nonneg p.le p.le)
  have e:φ i X*φ i X*(500/U*κ*qf X i)=φ i X*(500*(κ/U))*Df φ i X:=by unfold Df; ring
  rw[e] at b
  have ku:0≤κ/U:=by positivity
  have d:=mul_le_mul (mul_le_mul_of_nonneg_right (F.p1 i) (show 0≤500*(κ/U) by positivity)) (Dr i) (D0 i) (by positivity)
  linarith
 have Sge:∀i,(1-e i^2)*(qf X i^2*ip (g i) (g i))≤2*(S+125*r*(κ/U)):=fun i=>by have:=(Finset.single_le_sum (fun j _=>tn j) (Finset.mem_univ i)).trans SP; linarith
 have qg:∀i,qf X i*ip (g i) (g i)≤C*κ:=fun i=>by
  have a:=h3 i; rw[mul_div_assoc,Uκ i] at a
  have q2:qf X i≤ nn (X i)/m:=(qb i).2.trans (by rw[pow_two]; exact mul_le_of_le_one_left (x0 i).le (x1 i))
  calc
   _≤(nn (X i)/m)*(C*(κ/(nn (X i)/m))):=mul_le_mul q2 a (ip_self_nonneg _) (x0 i).le
   _=_:=by have:=x0 i; have:=hn i; field_simp
 have cr:∀i s,0<s→|ip (g i) (∑k,v i k•er X k)|≤(s*C/2+250/(s*U))*κ:=fun i s s0=>by
  have qp:0<qf X i:=lt_of_lt_of_le (by have:=x0 i; positivity) (qb i).1
  refine(ip_abs _ _ (mul_pos s0 qp)).trans ?_
  have a:=mul_le_mul_of_nonneg_left (qg i) (show 0≤ s/2 by positivity)
  have b:=mul_le_mul_of_nonneg_left ((k2 i).trans (mul_le_mul_of_nonneg_right N500 (q0 i))) (show 0≤1/(2*(s*qf X i)) by positivity)
  have e:1/(2*(s*qf X i))*(500/U*κ*qf X i)=250/(s*U)*κ:=by field_simp; norm_num
  rw[e] at b; linarith
 have crs':∀s,500/U≤ s^2→ 0<s→(s*C/2+250/(s*U))*κ≤(1+C)*s*κ:=fun s h s0=>by
  refine mul_le_mul_of_nonneg_right ?_ κ0.le
  have:250/(s*U)=500/U/(2*s):=by field_simp; norm_num
  have b:500/U/(2*s)≤ s/2:=by rw[div_le_iff₀ (by positivity)]; linarith
  have:0≤ s*C:=by positivity
  linarith
 have gD1:∀i,ip (qf X i•g i+φ i X•∑k,v i k•er X k) (qf X i•g i+φ i X•∑k,v i k•er X k)≤(2*(500+C))*κ:=fun i=>by
  refine(ip_two _ _).trans ?_
  rw[ip_smul_left,ip_smul_right,ip_smul_left,ip_smul_right]
  have b:=mul_le_mul_of_nonneg_left (qg i) (q0 i)
  have b':=mul_le_mul_of_nonneg_right (q1 i) (show 0≤C*κ by positivity)
  have d:φ i X*(φ i X*ip (∑k,v i k•er X k) (∑k,v i k•er X k))≤500*κ:=by
   have p:=F.p0 i; have p':=F.p1 i
   have:=(k2 i).trans (mul_le_mul_of_nonneg_right N5 (q0 i))
   have:=mul_le_mul_of_nonneg_left (q1 i) (show 0≤500*κ by positivity)
   have z:=ip_self_nonneg (∑k,v i k•er X k)
   have:φ i X*(φ i X*ip (∑k,v i k•er X k) (∑k,v i k•er X k))≤1*(1*ip (∑k,v i k•er X k) (∑k,v i k•er X k)):=by gcongr<;>linarith
   linarith
  linarith
 have grb:ip gr gr≤3*(2*(500+C))*κ:=by
  have:=Finset.sum_le_sum fun i (_:i∈Finset.univ)=>gD1 i
  simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at this
  push_cast at this; linarith
 have ql:∀i,|qf X i*l i|≤C*(nn (X i)/m)*κ:=fun i=>by
  rw[abs_mul,abs_of_nonneg (q0 i)]
  have a:=h4 i; rw[mul_div_assoc,Uκ i] at a
  calc
   _≤(nn (X i)/m)^2*(C*(κ/(nn (X i)/m))):=mul_le_mul (qb i).2 a (abs_nonneg _) (by positivity)
   _=_:=by have:=x0 i; have:=hn i; field_simp
 have pl:∀i,|φ i X*lq i|≤500/U*κ:=fun i=>by
  rw[abs_mul,abs_of_pos (F.p0 i)]
  have:=(k3 i).trans N500
  have:=mul_le_mul (F.p1 i) this (abs_nonneg _) (by norm_num); have:0≤500/U*κ:=by positivity
  linarith
 have hl:∀i,φ i X≤φ0→ c*(κ/(nn (X i)/m))≤ ip (g i) (g i):=fun i h=>by have:=(h5 i h).2; rwa [mul_div_assoc,Uκ i] at this
 have dich:∀i,i≠t→(nn (X i)/m)^3*κ/r≤16/c*(S/r)+2000/c/U*κ∨φ0<φ t X∨(φ0<φ i X∧φ0*(nn (X i)/m)^2/2≤ r):=by
  intro i hi
  have xi:=x0 i; have xi1:=x1 i
  set x:=nn (X i)/m
  have two:e i^2+e t^2≤1:=by
   rw[←es,←Finset.sum_pair hi (f:=fun i=>e i^2)]
   exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _=>sq_nonneg _
  have fin:c*(x^3*κ)/8≤2*(S+125*r*(κ/U))→ x^3*κ/r≤16/c*(S/r)+2000/c/U*κ:=fun h=>by
   rw[div_le_iff₀ r0]
   have e:(16/c*(S/r)+2000/c/U*κ)*r=8/c*(2*(S+125*r*(κ/U))):=by field_simp; ring
   have e':x^3*κ=8/c*(c*(x^3*κ)/8):=by field_simp
   rw[e,e']; exact mul_le_mul_of_nonneg_left h (by positivity)
  rcases le_total (1/2) (1-e t^2) with h | h
  ·rcases le_or_gt (φ t X) φ0 with hp | hp
   ·left; refine fin (le_trans ?_ (Sge t))
    have a:=hl t hp
    rw[div_self m0.ne',div_one] at a
    have b:(1/2)^2*(c*κ)≤ qf X t^2*ip (g t) (g t):=mul_le_mul (pow_le_pow_left₀ (by norm_num) qt 2) a (by positivity) (sq_nonneg _)
    have d:=mul_le_mul h b (by positivity) (by linarith)
    have:x^3≤1:=pow_le_one₀ xi.le xi1
    have:=mul_le_mul_of_nonneg_right this (show 0≤ c*κ by positivity)
    linarith
   ·right; left; exact hp
  ·rcases le_or_gt (φ i X) φ0 with hp | hp
   ·left; refine fin (le_trans ?_ (Sge i))
    have a:=hl i hp
    have b:(x^2/2)^2*(c*(κ/x))≤ qf X i^2*ip (g i) (g i):=mul_le_mul (pow_le_pow_left₀ (by positivity) (qb i).1 2) a (by positivity) (sq_nonneg _)
    have d:=mul_le_mul (show 1/2≤1-e i^2 by linarith) b (by positivity) (by linarith)
    have:1/2*((x^2/2)^2*(c*(κ/x)))=c*(x^3*κ)/8:=by field_simp; ring
    linarith
   ·right; right; refine⟨hp,le_trans ?_ (Dr i)⟩
    have:=mul_le_mul hp.le (qb i).1 (by positivity) (F.p0 i).le
    unfold Df; linarith
 refine⟨_,_,gr,lr,S,hD,r1',r0,rle,S0',?_,fun i=>⟨e0 i,?_⟩,gD1,grb,fun i=>?_,fun i hi=>?_,fun d0 hd hDd s hs hs1 hs2 hs3 hs4 sp=>⟨fun i hi=>?_,fun i=>?_,?_⟩⟩
 ·rw[r3]; ring
 ·exact(div_le_one r0).2 (Dr i)
 ·refine(abs_add_le _ _).trans ?_
  have a:=ql i; have b:=pl i; have a':=abs_add_le (φ i X*lq i) (qf X i*l i)
  have:500/U*κ≤500*κ:=mul_le_mul_of_nonneg_right (div_le_self (by norm_num) hU) κ0.le
  have:C*(nn (X i)/m)*κ≤C*1*κ:=by gcongr; exact x1 i
  have z:=cr i 1 one_pos
  have:250/(1*U)*κ≤250*κ:=mul_le_mul_of_nonneg_right (by rw[one_mul]; exact div_le_self (by norm_num) hU) κ0.le
  have:0≤C*κ:=by positivity
  linarith
 ·have xi:=x0 i; have xi1:=x1 i
  have w1:2000/c/U*κ≤1*κ:=mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).2 hU2) κ0.le
  set x:=nn (X i)/m
  have p:0≤16/c*(S/r):=by positivity
  have p2:0≤2/φ0*κ:=by positivity
  rcases dich i hi with h | h | ⟨-,h⟩
  ·linarith
  ·have rg:φ0/2≤ r:=by
    refine le_trans ?_ (Dr t); have:=mul_le_mul h.le qt (by norm_num) (F.p0 t).le; unfold Df; linarith
   have:x^3*κ/r≤2/φ0*κ:=by
    rw[div_le_iff₀ r0]
    have a:x^3≤1:=pow_le_one₀ xi.le xi1
    have b:=mul_le_mul_of_nonneg_left rg (show 0≤2/φ0*κ by positivity)
    have:2/φ0*κ*(φ0/2)=κ:=by field_simp
    have:=mul_le_mul_of_nonneg_right a κ0.le; linarith
   linarith
  ·have:x^3*κ/r≤2/φ0*x*κ:=by
    rw[div_le_iff₀ r0]
    have b:=mul_le_mul_of_nonneg_left h (show 0≤2/φ0*x*κ by positivity)
    have:2/φ0*x*κ*(φ0*x^2/2)=x^3*κ:=by field_simp
    linarith
   have:=mul_le_mul_of_nonneg_right xi1 p2
   linarith
 ·have xi:=x0 i; have xi1:=x1 i
  have w1:2000/c/U*κ≤ s*κ:=mul_le_mul_of_nonneg_right hs4 κ0.le
  set x:=nn (X i)/m
  have p:0≤16/c*(S/r):=by positivity
  have p2:0≤2/φ0*s*κ:=by positivity
  have p3:0≤ s*κ:=by positivity
  rcases dich i hi with h | h | ⟨h',h⟩
  ·linarith
  ·exfalso; have:=mul_le_mul h.le qt (by norm_num) (F.p0 t).le; have:=hDd t; unfold Df at this; linarith
  ·have xs:x≤ s:=by
    have a:=mul_le_mul h'.le (qb i).1 (by positivity) (F.p0 i).le
    have b:=hDd i; unfold Df at b
    have:x^2≤ s^2:=by refine le_trans ?_ hs1; rw[le_div_iff₀ h0]; linarith
    exact le_of_sq_le_sq this hs
   have:x^3*κ/r≤2/φ0*x*κ:=by
    rw[div_le_iff₀ r0]
    have b:=mul_le_mul_of_nonneg_left h (show 0≤2/φ0*x*κ by positivity)
    have:2/φ0*x*κ*(φ0*x^2/2)=x^3*κ:=by field_simp
    linarith
   have:2/φ0*x*κ≤2/φ0*s*κ:=by gcongr
   linarith
 ·have crs:=crs' s hs3 sp
  have b:=(abs_le.1 (pl i)).1; have z:=(abs_le.1 ((cr i s sp).trans crs)).1
  have b2:500/U*κ≤ s*κ:=mul_le_mul_of_nonneg_right hs2 κ0.le
  have csk:0≤C*s*κ:=by positivity
  rcases le_or_gt (φ i X) φ0 with hp | hp
  ·have:=mul_nonneg (q0 i) (le_trans (div_nonneg (by positivity) (hn i).le) (h5 i hp).1); linarith
  ·have xi:=x0 i
   have xs:nn (X i)/m≤ s:=by
    have a:=mul_le_mul hp.le (qb i).1 (by positivity) (F.p0 i).le
    have b:=hDd i; unfold Df at b
    have:(nn (X i)/m)^2≤ s^2:=by refine le_trans ?_ hs1; rw[le_div_iff₀ h0]; linarith
    exact le_of_sq_le_sq this hs
   have a:=(abs_le.1 (ql i)).1
   have:C*(nn (X i)/m)*κ≤C*s*κ:=by gcongr
   linarith
 ·have hp:φ t X≤φ0:=by
   by_contra h; push Not at h
   have:=mul_le_mul h.le qt (by norm_num) (F.p0 t).le; have:=hDd t; unfold Df at this; linarith
  have crs:=crs' s hs3 sp
  have b:=(abs_le.1 (pl t)).1; have z:=(abs_le.1 ((cr t s sp).trans crs)).1
  have b2:500/U*κ≤ s*κ:=mul_le_mul_of_nonneg_right hs2 κ0.le
  have a:=(h5 t hp).1; rw[mul_div_assoc] at a
  have:=mul_le_mul qt a (by positivity) (q0 t)
  linarith
end FV
end
section
namespace FV
lemma hl_GL {X:Cf} {i:Fin 3} (h:0<nn (X i)):HasGL (fun Y=>1/2*Real.log (nn (Y i))) X ((nn (X i))⁻¹•er X i) (1/(2*nn (X i))):=by
 have k:=((nn_GL i X).rf log_Rf h).cmul (1/2)
 rw[smul_smul,smul_smul,show 1/2*(nn (X i))⁻¹*2=(nn (X i))⁻¹ by ring] at k
 refine k.el ?_
 rw[ip_smul_left,ip_smul_right,er_ip,if_pos rfl]; field_simp; norm_num
lemma ip_three (v:Fin 3→ Cf) {A:ℝ} (h:∀i,ip (v i) (v i)≤A):ip (∑i,v i) (∑i,v i)≤12*A:=by
 rw[Fin.sum_univ_three]
 have a:=ip_two (v 0+v 1) (v 2); have b:=ip_two (v 0) (v 1)
 have:=ip_self_nonneg (v 2); have:=h 0; have:=h 1; have:=h 2
 have:=ip_self_nonneg (v 0); linarith
lemma scale_num {E K1 C c φ0 s C3 C4 κ U H r S lr L:ℝ} {e lD x:Fin 3→ℝ} {t:Fin 3} (hc:0<c) (h0:0<φ0) (hE:0≤E) (hK:0≤K1) (hC:0≤C) (hs:0≤ s) (κ0:0≤κ) (hU:1≤U) (r0:0<r) (S0:0≤S)
  (C3e:C3=2+16*K1/c) (C40:0≤C4) (H0:0≤H) (H1:H≤2) (he:∀i,0≤ e i∧e i≤1) (hlr:lr =∑i,e i*lD i+S/(2*r)) (x1:∀i,x i≤1)
  (hL:L≤3/2*(κ/U)+H*lr+1/(2*r) *∑i,(if i=t then 0 else x i^3*(K1*κ)))
  (hD:∀i,|lD i|≤E*κ) (tail:∀i,i≠t→ x i^3*κ/r≤8/c*(S/r)+2/φ0*κ) :
  L-C3*lr-C4 *∑i,lD i≤(2+3*C3*E+2*K1/φ0+3*C4*E)*κ ∧
  ((∀i,i≠t→ x i^3*κ/r≤8/c*(S/r)+2/φ0*s*κ)→(∀i,-((1+C)*s*κ)≤ lD i)→(c/2-s)*κ≤ lD t→ 2/U≤ s →
   s*(1+3*C3*(1+C)+2*K1/φ0+C4*(3+2*C))≤C4*c/4→ L-C3*lr-C4 *∑i,lD i≤-(C4*c/4*κ)):=by
 have C30:2≤C3:=by
  rw[C3e]; have:0≤16*K1/c:=by positivity
  linarith
 have R0:0≤S/r:=by positivity
 have sr:S/(2*r)=S/r/2:=by field_simp
 have var:∀q:ℝ,0≤ q→(∀i,i≠t→ x i^3*κ/r≤8/c*(S/r)+2/φ0*q*κ)→ 1/(2*r) *∑i,(if i=t then 0 else x i^3*(K1*κ))≤8*K1/c*(S/r)+2*K1/φ0*q*κ:=by
  intro q q0 h
  have e:∀i,1/(2*r)*(if i=t then 0 else x i^3*(K1*κ))≤ if i=t then 0 else K1/2*(8/c*(S/r)+2/φ0*q*κ):=fun i=>by
   split_ifs with hi
   ·simp
   ·have:=mul_le_mul_of_nonneg_left (h i hi) (show 0≤K1/2 by positivity)
    refine le_trans (le_of_eq ?_) this; field_simp
  have T0:0≤K1/2*(8/c*(S/r)+2/φ0*q*κ):=by positivity
  rw[Finset.mul_sum]
  refine(Finset.sum_le_sum fun i _=>e i).trans ?_
  obtain⟨n1,n2,-⟩:=ne12 t
  rw[cyc t,if_pos rfl,if_neg n1,if_neg n2]
  refine le_of_eq ?_; field_simp; ring
 have m1:(H-C3)*lr≤(C3-H) * -(∑i,e i*lD i)-8*K1/c*(S/r):=by
  rw[hlr,sr,C3e]
  have:(2+16*K1/c-H)*(S/r/2)≥8*K1/c*(S/r):=by
   have:=mul_nonneg (sub_nonneg.2 H1) R0
   have e:16*K1/c=2*(8*K1/c):=by ring
   rw[e]; linarith
  linarith
 have ku:κ/U≤κ:=div_le_self κ0 hU
 have h3:=sub_nonneg.2 (H1.trans C30)
 constructor
 ·have v:=var 1 zero_le_one fun i hi=>(tail i hi).trans (by linarith)
  have a:-(∑i,e i*lD i)≤3*(E*κ):=by
   rw[←Finset.sum_neg_distrib]
   refine(Finset.sum_le_card_nsmul _ _ (E*κ) fun i _=>?_).trans (by simp)
   have b:=(abs_le.1 (hD i)).1; have p:=he i
   have:0≤E*κ:=by positivity
   nlinarith
  have b:-(∑i,lD i)≤3*(E*κ):=by
   rw[←Finset.sum_neg_distrib]
   refine(Finset.sum_le_card_nsmul _ _ (E*κ) fun i _=>?_).trans (by simp)
   have:=(abs_le.1 (hD i)).1; linarith
  have a':=mul_le_mul_of_nonneg_left a h3
  have a2:(C3-H)*(3*(E*κ))≤C3*(3*(E*κ)):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have b':=mul_le_mul_of_nonneg_left b C40
  linarith
 ·intro t1 t2 t3 t4 t5
  have v:=var s hs t1
  have q0:0≤(1+C)*s*κ:=by positivity
  have a:-(∑i,e i*lD i)≤3*((1+C)*s*κ):=by
   rw[←Finset.sum_neg_distrib]
   refine(Finset.sum_le_card_nsmul _ _ ((1+C)*s*κ) fun i _=>?_).trans (by simp)
   have b:=t2 i; have p:=he i; nlinarith
  have b:(c/2-s)*κ-2*((1+C)*s*κ)≤∑i,lD i:=by rw[cyc t]; have:=t2 (t+1); have:=t2 (t+2); linarith
  have a':=mul_le_mul_of_nonneg_left a h3
  have a2:(C3-H)*(3*((1+C)*s*κ))≤C3*(3*((1+C)*s*κ)):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have b':=mul_le_mul_of_nonneg_left b C40
  have ku2:3/2*(κ/U)≤ s*κ:=by
   have:=mul_le_mul_of_nonneg_right t4 κ0
   have e:2/U*κ=2*(κ/U):=by ring
   have:0≤κ/U:=by positivity
   linarith
  have f:=mul_le_mul_of_nonneg_right t5 κ0
  have e2:2*K1/φ0*s*κ=s*(2*K1/φ0)*κ:=by ring
  linarith
set_option maxHeartbeats 1600000 in
theorem scale_drift {C c φ0:ℝ} (hC:0≤C) (hc:0<c) (h0:0<φ0):∃C3 C4 CB cB d0 U0:ℝ,2≤C3∧20*(C3+2)≤C4∧0<CB∧0<cB∧0<d0∧1≤U0 ∧
  ∀U,U0≤U→∀(X:Cf) (φ:Fin 3→ Cf→ℝ),Ph X φ U C c φ0→∃g l,HasGL (Bs φ C3 C4) X g l∧ip g g≤CB*(U/N1 X)∧l≤CB*(U/N1 X) ∧
   ((∀i,Df φ i X≤ d0)→ l≤-(cB*(U/N1 X))):=by
 obtain⟨E,hE⟩:∃E,E=2*(500+C):=⟨_,rfl⟩
 obtain⟨c',hc'⟩:∃c',c'=c/2:=⟨_,rfl⟩
 obtain⟨φ',hφ⟩:∃φ',φ'=2*φ0/(2+φ0):=⟨_,rfl⟩
 obtain⟨C',hCC⟩:∃C',C'=1+2*C:=⟨_,rfl⟩
 have c0':0<c':=by rw[hc']; positivity
 have h0':0<φ':=by rw[hφ]; positivity
 have hCC0:0≤C':=by rw[hCC]; positivity
 have φe:2/φ'=2/φ0+1:=by rw[hφ]; field_simp
 have ce:8/c'=16/c:=by rw[hc']; field_simp; norm_num
 obtain⟨K1,hK1⟩:∃K1,K1=4+48*E:=⟨_,rfl⟩
 obtain⟨C3,hC3⟩:∃C3,C3=2+16*K1/c':=⟨_,rfl⟩
 obtain⟨C4,hC4⟩:∃C4,C4=20*(C3+2):=⟨_,rfl⟩
 have E0:500≤E:=by linarith
 have K0:0<K1:=by linarith
 have C30:2≤C3:=by
  rw[hC3]; have:0≤16*K1/c':=by positivity
  linarith
 have C40:0<C4:=by linarith
 obtain⟨Z,hZ⟩:∃Z,Z=1+3*C3*(1+C')+2*K1/φ'+C4*(3+2*C'):=⟨_,rfl⟩
 have Z0:0<Z:=by rw[hZ]; positivity
 obtain⟨s,hs⟩:∃s,s=C4*c'/(4*Z):=⟨_,rfl⟩
 have s0:0<s:=by rw[hs]; positivity
 obtain⟨A1,hA1⟩:∃A1,A1=2+3*C3*E+2*K1/φ'+3*C4*E:=⟨_,rfl⟩
 have A10:0<A1:=by rw[hA1]; positivity
 obtain⟨A2,hA2⟩:∃A2,A2=48+12*C3^2*E+24*C4^2*E:=⟨_,rfl⟩
 have A20:0<A2:=by rw[hA2]; positivity
 refine⟨C3,C4,3*(A1+A2),C4*c'/4,φ0*s^2/(2*(1+s^2)),1+500/s+500/s^2+2000/c+2000/c/s,C30,hC4.ge,by positivity,by positivity,by positivity,by have:0≤500/s+500/s^2+2000/c+2000/c/s:=(by positivity); linarith,?_⟩
 intro U hU X φ F
 have hn:=F.n0
 have p1:0≤500/s:=by positivity
 have p2:0≤500/s^2:=by positivity
 have p3:0≤2000/c:=by positivity
 have p4:0≤2000/c/s:=by positivity
 have U1:1≤U:=by linarith
 have U2:2000/c≤U:=by linarith
 have Ua:∀a b:ℝ,0<b→ a/b≤U→ a/U≤ b:=fun a b hb h=>by rw[div_le_iff₀ (by linarith)]; rw[div_le_iff₀ hb] at h; linarith
 have Us:500/U≤ s:=Ua _ _ s0 (by linarith)
 have Us2:500/U≤ s^2:=Ua _ _ (by positivity) (by linarith)
 have Us3:2000/c/U≤ s:=Ua _ _ s0 (by linarith)
 obtain⟨t,-,ht⟩:=Finset.exists_max_image Finset.univ (fun i=>nn (X i)) Finset.univ_nonempty
 have ht:=fun i=>ht i (Finset.mem_univ i)
 obtain⟨a1,a2,-,-⟩:=top_facts hn ht
 have m0:=hn t; have N0:=N1_pos hn
 obtain⟨gD,lD,gr,lr,S,hD,hr,r0,rle,S0,hlr,he,gD1,gr1,lD1,tail,small⟩:=F.pack U1 U2 hC hc h0 ht
 rw[←hE] at gD1 gr1 lD1
 obtain⟨L,hM,hL⟩:=sm_GL (l:=fun i Y=>1/2*Real.log (nn (Y i))) (fun i=>hl_GL (hn i)) hr r0
 have hL:=hL t
 set r:=rf φ X with hrd
 set m:=nn (X t) with hm
 set κ:=U/m with hκ
 have κ0:0<κ:=by positivity
 have mκ:1/m=κ/U:=by rw[hκ]; field_simp
 have mκ1:1/m≤κ:=by rw[hκ]; exact div_le_div_of_nonneg_right U1 m0.le
 set w:=sw (fun i=>1/2*Real.log (nn (X i))) r with hw
 set H:=sH (fun i=>1/2*Real.log (nn (X i))) r with hH
 obtain⟨H0,H1⟩:0≤H∧H≤2:=sH_bd _ _
 have w0:∀i,0<w i:=fun i=>sw_pos _ _ i
 have ws:∑i,w i=1:=sw_sum _ _
 have w1:∀i,w i≤1:=fun i=>by rw[←ws]; exact Finset.single_le_sum (fun i _=>(w0 i).le) (Finset.mem_univ i)
 have x0:∀i,0<nn (X i)/m:=fun i=>div_pos (hn i) m0
 have x1:∀i,nn (X i)/m≤1:=fun i=>(div_le_one m0).2 (ht i)
 have ly:∀i,1/2*Real.log m/r-1/2*Real.log (nn (X i))/r = -(1/2*Real.log (nn (X i)/m))/r:=fun i=>by rw[Real.log_div (hn i).ne' m0.ne']; ring
 have wy:∀i,w i≤(nn (X i)/m)^6∧w i*(1/2*Real.log m/r-1/2*Real.log (nn (X i))/r)^2≤8*(nn (X i)/m)^3:=fun i=>by
  obtain⟨e1,e2⟩:=exp_y (x0 i) (x1 i) r0 rle
  have a:w i≤Real.exp (-(1/2*Real.log m/r-1/2*Real.log (nn (X i))/r)):=sw_le _ _ i t
  rw[ly i] at a ⊢
  exact⟨a.trans e1,(mul_le_mul_of_nonneg_right a (sq_nonneg _)).trans e2⟩
 have wn:∀i,w i*(1/nn (X i))≤(nn (X i)/m)^3*(1/m):=fun i=>by
  have hx:=x0 i; have hx1:=x1 i
  have e:1/nn (X i)=1/m/(nn (X i)/m):=by have:=hn i; field_simp
  rw[e]
  set x:=nn (X i)/m
  calc
   _≤ x^6*(1/m/x):=mul_le_mul_of_nonneg_right (wy i).1 (by positivity)
   _=x^3*(1/m)*x^2:=by field_simp
   _≤ x^3*(1/m)*1:=by gcongr; exact pow_le_one₀ hx.le hx1
   _=_:=mul_one _
 have x31:∀i,(nn (X i)/m)^3≤1:=fun i=>pow_le_one₀ (x0 i).le (x1 i)
 have L1:∑i,w i*(1/(2*nn (X i)))≤3/2*(κ/U):=by
  refine(Finset.sum_le_card_nsmul _ _ (1/2*(κ/U)) fun i _=>?_).trans (by simp; linarith)
  have a:=wn i
  have b:=mul_le_mul_of_nonneg_right (x31 i) (show 0≤1/m by positivity)
  have e:w i*(1/(2*nn (X i)))=1/2*(w i*(1/nn (X i))):=by have:=hn i; field_simp
  rw[e,←mκ]; linarith
 have gg:∀i j,i≠j→ ip ((nn (X i))⁻¹•er X i-(nn (X j))⁻¹•er X j) ((nn (X i))⁻¹•er X i-(nn (X j))⁻¹•er X j)=1/nn (X i)+1/nn (X j):=fun i j hij=>by
  rw[show(nn (X i))⁻¹•er X i-(nn (X j))⁻¹•er X j=(nn (X i))⁻¹•er X i+(-(nn (X j))⁻¹)•er X j by rw[neg_smul,sub_eq_add_neg],ip_add_self]
  simp only[ip_smul_left,ip_smul_right,er_ip,if_pos,if_neg hij]
  have:=hn i; have:=hn j; field_simp; ring
 have V1:∑i,w i*ip (((nn (X i))⁻¹•er X i-(nn (X t))⁻¹•er X t)-(1/2*Real.log (nn (X i))/r-1/2*Real.log (nn (X t))/r)•gr) (((nn (X i))⁻¹•er X i-(nn (X t))⁻¹•er X t)-(1/2*Real.log (nn (X i))/r-1/2*Real.log (nn (X t))/r)•gr)
   ≤∑i,(if i=t then 0 else(nn (X i)/m)^3*(K1*κ)):=by
  refine Finset.sum_le_sum fun i _=>?_
  split_ifs with hi
  ·rw[hi]; simp[ip_zero_left]
  ·have hx:=x0 i; have hx1:=x1 i
   set y:=1/2*Real.log (nn (X i))/r-1/2*Real.log (nn (X t))/r with hy
   set v:=(nn (X i))⁻¹•er X i-(nn (X t))⁻¹•er X t with hv
   have a:=ip_two v (-(y•gr))
   rw[←sub_eq_add_neg] at a
   have b:ip (-(y•gr)) (-(y•gr))=y^2*ip gr gr:=by rw[←neg_smul,ip_smul_left,ip_smul_right]; ring
   rw[b,hv,gg i t hi,←hv,←hm] at a
   have c1:=wn i; have c2:=(wy i).2
   have c3:(1/2*Real.log m/r-1/2*Real.log (nn (X i))/r)^2=y^2:=by rw[hy,←hm]; ring
   rw[c3] at c2
   have g0:=ip_self_nonneg gr
   have c4:w i*(1/m)≤(nn (X i)/m)^3*(1/m):=by
    refine mul_le_mul_of_nonneg_right ((wy i).1.trans ?_) (by positivity)
    exact pow_le_pow_of_le_one hx.le hx1 (by norm_num)
   have d:=mul_le_mul_of_nonneg_left a (w0 i).le
   have d2:=mul_le_mul_of_nonneg_right c2 g0
   have d3:(nn (X i)/m)^3*ip gr gr≤(nn (X i)/m)^3*(3*E*κ):=mul_le_mul_of_nonneg_left gr1 (by positivity)
   have d4:(nn (X i)/m)^3*(1/m)≤(nn (X i)/m)^3*κ:=mul_le_mul_of_nonneg_left mκ1 (by positivity)
   rw[hK1]; linarith
 have hL2:L≤3/2*(κ/U)+H*lr+1/(2*r) *∑i,(if i=t then 0 else(nn (X i)/m)^3*(K1*κ)):=by
  have:=mul_le_mul_of_nonneg_left V1 (show 0≤1/(2*r) by positivity)
  linarith
 obtain⟨n1,n2⟩:=scale_num (E:=E) (C:=C') (φ0:=φ') (s:=s) (C4:=C4) (x:=fun i=>nn (X i)/m) (e:=fun i=>Df φ i X/r) (lD:=lD) c0' h0' (by linarith) K0.le hCC0 s0.le κ0.le U1 r0 S0 hC3 C40.le H0 H1 he hlr x1 hL2 lD1 (by rw[ce,φe]; exact tail)
 have hB:=((hM.sub (hr.cmul C3)).sub ((HasGL.sum Finset.univ fun i _=>hD i).cmul C4))
 have uN:κ≤3*(U/N1 X):=by rw[hκ,←mul_div_assoc,div_le_div_iff₀ m0 N0]; nlinarith
 have Nu:U/N1 X≤κ:=div_le_div_of_nonneg_left (by linarith) m0 a1
 have UN0:0<U/N1 X:=by positivity
 refine⟨_,_,hB,?_,?_,fun hd=>?_⟩
 ·have g1:ip (∑i,w i•(nn (X i))⁻¹•er X i) (∑i,w i•(nn (X i))⁻¹•er X i)≤12*κ:=by
   refine ip_three _ fun i=>?_
   simp only[ip_smul_left,ip_smul_right,er_ip,if_pos]
   have a:=wn i
   have e:w i*((nn (X i))⁻¹*(w i*((nn (X i))⁻¹*nn (X i))))=w i*(w i*(1/nn (X i))):=by have:=hn i; field_simp
   rw[e]
   have b:0≤ w i*(1/nn (X i)):=by have:=hn i; have:=w0 i; positivity
   have c:=mul_le_mul_of_nonneg_right (x31 i) (show 0≤1/m by positivity)
   have d:=mul_le_mul_of_nonneg_right (w1 i) b
   linarith
  have g2:=ip_three gD gD1
  set a:=∑i,w i•(nn (X i))⁻¹•er X i
  set b:=∑i,gD i
  have e:a+H•gr-C3•gr-C4•b=(a+(H-C3)•gr)+(-C4)•b:=by rw[sub_smul,neg_smul]; abel
  rw[e]
  have b1:=ip_two (a+(H-C3)•gr) ((-C4)•b); have b2:=ip_two a ((H-C3)•gr)
  simp only[ip_smul_left,ip_smul_right] at b1 b2
  have b3:(H-C3)*((H-C3)*ip gr gr)≤C3^2*(3*E*κ):=by
   rw[←mul_assoc]; refine mul_le_mul ?_ gr1 (ip_self_nonneg _) (by positivity)
   nlinarith
  have b4:-C4*(-C4*ip b b)≤C4^2*(12*(E*κ)):=by
   have:-C4*(-C4*ip b b)=C4^2*ip b b:=by ring
   rw[this]; exact mul_le_mul_of_nonneg_left g2 (sq_nonneg _)
  have f:A2*κ≤(A1+A2)*κ:=mul_le_mul_of_nonneg_right (by linarith) κ0.le
  have f2:=mul_le_mul_of_nonneg_left uN (show 0≤A1+A2 by linarith)
  have:A2*κ=48*κ+12*C3^2*E*κ+24*C4^2*E*κ:=by rw[hA2]; ring
  linarith
 ·refine n1.trans ?_
  rw[←hA1]
  have f:A1*κ≤(A1+A2)*κ:=mul_le_mul_of_nonneg_right (by linarith) κ0.le
  have f2:=mul_le_mul_of_nonneg_left uN (show 0≤A1+A2 by linarith)
  linarith
 ·have dd:φ0*s^2/(2*(1+s^2))<φ0/2:=by rw[div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have de:2*(φ0*s^2/(2*(1+s^2)))/φ0≤ s^2:=by
   have:2*(φ0*s^2/(2*(1+s^2)))/φ0=s^2/(1+s^2):=by field_simp
   rw[this]; exact div_le_self (sq_nonneg s) (by linarith[sq_nonneg s])
  obtain⟨t1,t2,t3⟩:=small _ dd hd s s0.le de Us Us2 Us3 s0
  have sc:(1+C)*s≤ c/4:=by
   have z0:0≤3*C3*(1+C')+2*K1/φ':=by positivity
   have z1:C4*(3+2*C')≤Z:=by linarith only[z0,hZ]
   rw[hs,←mul_div_assoc,div_le_iff₀ (by positivity)]
   have z2:=mul_le_mul_of_nonneg_left z1 (show 0≤ c by positivity)
   have:0≤C4*c:=by positivity
   have:0≤C4*c*C:=by positivity
   rw[hCC] at z2; rw[hc']; linarith only[z2,C40,hc,(show 0≤C4*c by positivity),(show 0≤C4*c*C by positivity)]
  have t2:∀i,-((1+C')*s*κ)≤ lD i:=fun i=>by have:=t2 i; rw[hCC]; linarith
  have t3:(c'/2-s)*κ≤ lD t:=by refine le_trans (mul_le_mul_of_nonneg_right ?_ κ0.le) t3; rw[hc']; linarith
  refine(n2 (by rw[ce,φe]; exact t1) t2 t3 ?_ ?_).trans ?_
  ·exact(div_le_div_of_nonneg_right (by norm_num) (by linarith)).trans Us
  ·rw[←hZ,hs]; refine le_of_eq ?_; field_simp
  ·have:=mul_le_mul_of_nonneg_left Nu (show 0≤C4*c'/4 by positivity); linarith
end FV
end
section
namespace FV
lemma sm_ge (l:Fin 3→ℝ) {r:ℝ} (r0:0<r) (i:Fin 3):l i≤ sm l r:=by
 unfold sm
 have h:=Finset.single_le_sum (f:=fun i:Fin 3=>Real.exp (l i/r)) (fun _ _=>(Real.exp_pos _).le) (Finset.mem_univ i)
 have:=Real.log_le_log (Real.exp_pos _) h
 simp only[Real.log_exp] at this; rwa [div_le_iff₀ r0,mul_comm] at this
lemma sm_le (l:Fin 3→ℝ) {r A:ℝ} (r0:0<r) (h:∀i,l i≤A):sm l r≤A+2*r:=by
 unfold sm
 have h1:∑i,Real.exp (l i/r)≤3*Real.exp (A/r):=
  (Finset.sum_le_card_nsmul _ _ (Real.exp (A/r)) fun i _=>Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h i) r0.le)).trans (by simp)
 have h2:=Real.log_le_log (sS_pos l r) h1
 rw[Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at h2
 have h3:Real.log 3≤2:=by have:=Real.log_le_sub_one_of_pos (show(0:ℝ)<3 by norm_num); linarith
 have:=mul_le_mul_of_nonneg_left (h2.trans (add_le_add_left h3 _)) r0.le
 have e:r*(2+A/r)=A+2*r:=by field_simp; ring
 linarith
variable{ψ:Pt→ℝ}
lemma Df_sum_ge (h0:∀x,0≤ψ x) (Y:Cf):rf (fun i Y=>ψ (Y i)) Y≤∑i,Df (fun i Y=>ψ (Y i)) i Y:=by
 have D0:∀i,0≤Df (fun i Y=>ψ (Y i)) i Y:=fun i=>mul_nonneg (h0 _) (qf_nonneg Y i)
 unfold rf; rw[Real.sqrt_le_left (Finset.sum_nonneg fun i _=>D0 i),Fin.sum_univ_three,Fin.sum_univ_three]
 have:=mul_nonneg (D0 0) (D0 1); have:=mul_nonneg (D0 0) (D0 2); have:=mul_nonneg (D0 1) (D0 2); nlinarith
end FV
end
section
namespace FV
variable{ε δ:ℝ} {G:Geo ε δ} {L hs C0:ℝ} {k N:ℕ} {X:Cf} {i:Fin 3}
noncomputable def Vn (X:Cf):ℝ:=∑i,(nn (X i))⁻¹
lemma Vn_two (n0:∀i,0<nn (X i)) {a b:Fin 3} (hab:a≠b):(nn (X a))⁻¹+(nn (X b))⁻¹≤Vn X:=by
 rw[←Finset.sum_pair hab (f:=fun i=>(nn (X i))⁻¹)]
 exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _=>(inv_pos.2 (n0 i)).le
lemma Er_PS {q:ℕ} {η e:ℝ} (n0:∀i,0<nn (X i)) {a b:Fin 3} (hab:a≠b) (h1:8*(q:ℝ)^2*Vn X≤ e):PS (fun Y=>Er q η (Y a) (Y b)) X e:=by
 have V:=Vn_two n0 hab
 have ia:=inv_pos.2 (n0 a); have ib:=inv_pos.2 (n0 b)
 have h:=((((hl_GL (n0 b)).cmul 2).sub ((hl_GL (n0 a)).cmul 2)).add (HasGL.const (Real.log η) X)).cmul (q:ℝ)
 have h:=h.congr (f':=fun Y=>q*(Real.log η+(Real.log (nn (Y b))-Real.log (nn (Y a))))) (.of_forall fun Y=>by ring)
 refine PS.exp h ?_ ?_
 ·have o:=fun v w=>ip_two v w
  have e0:(2:ℝ)•(nn (X b))⁻¹•er X b-(2:ℝ)•(nn (X a))⁻¹•er X a+0=(2*(nn (X b))⁻¹)•er X b+(-(2*(nn (X a))⁻¹))•er X a:=by rw[add_zero,smul_smul,smul_smul,neg_smul,sub_eq_add_neg]
  rw[ip_ss,e0]
  refine le_trans (mul_le_mul_of_nonneg_left (ip_two _ _) (sq_nonneg _)) ?_
  rw[ip_ss,ip_ss,er_ip,er_ip,if_pos rfl,if_pos rfl]
  have x1:(2*(nn (X b))⁻¹)^2*nn (X b)=4*(nn (X b))⁻¹:=by have:=n0 b; field_simp; norm_num
  have x2:(-(2*(nn (X a))⁻¹))^2*nn (X a)=4*(nn (X a))⁻¹:=by have:=n0 a; field_simp; norm_num
  rw[x1,x2]
  have:=mul_le_mul_of_nonneg_left V (show 0≤8*(q:ℝ)^2 by positivity); linarith
 ·have q1:(q:ℝ)≤(q:ℝ)^2:=by exact_mod_cast Nat.le_self_pow (by norm_num) q
  have x:(2*(1/(2*nn (X b)))-2*(1/(2*nn (X a)))+0)=(nn (X b))⁻¹-(nn (X a))⁻¹:=by have:=n0 a; have:=n0 b; field_simp; ring
  rw[x,abs_mul,abs_of_nonneg (Nat.cast_nonneg q)]
  have y:|(nn (X b))⁻¹-(nn (X a))⁻¹|≤Vn X:=by rw[abs_le]; constructor<;>linarith
  have V0:0≤Vn X:=(abs_nonneg _).trans y
  have:=mul_le_mul q1 y (abs_nonneg _) (sq_nonneg _)
  have:=mul_nonneg (sq_nonneg (q:ℝ)) V0; linarith
def Near (G:Geo ε δ) (L hs:ℝ) (x:Pt):Prop:=Hf L G.θ x<L/(2*G.θ)+3*hs
lemma SH_bd (S:Sml G L hs) (h:In G L hs (X i)) (hh:Near G L hs (X i)):∃gs gh lh,HasGL (fun Y=>Sf G.θ (Y i)) X gs 0∧HasGL (fun Y=>Hf L G.θ (Y i)) X gh lh ∧
  ip gs gs≤4*(G.U*(nn (X i))⁻¹)∧ip gh gh≤4*(G.U*(nn (X i))⁻¹)∧|lh|≤G.U*(nn (X i))⁻¹:=by
 have t:=G.hθ
 have z:=S.zc hh
 obtain⟨s1,s2⟩:=scale_bd S h hh
 obtain⟨gs,a1,a2,-⟩:=Sf_GL (θ:=G.θ) t z
 obtain⟨gh,b1,b2,-⟩:=Hf_GL (L:=L) t z
 have χ:=S.chi h.1.le hh.le
 have χ2:(L-G.θ*Hf L G.θ (X i))^2≤1:=by rw[sq_le_one_iff_abs_le_one]; exact χ
 have n0:=nq_pos z
 set Λ:=1/(G.θ^2*nq (X i)) with hΛ
 have Λ0:0<Λ:=by positivity
 rw[div_eq_mul_inv G.U] at s1 s2
 refine⟨gs,gh,_,a1,b1,by rw[a2]; linarith,?_,?_⟩
 ·rw[b2]; have:=mul_le_mul_of_nonneg_left χ2 Λ0.le; linarith
 ·rw[abs_neg,abs_div,abs_two,abs_mul,abs_mul,abs_of_pos Λ0,abs_of_pos t]
  have th:G.θ≤1/2:=by have:=G.th1; have:=G.d1; linarith
  have x1:Λ*G.θ≤Λ*(1/2):=mul_le_mul_of_nonneg_left th Λ0.le
  have:=mul_le_mul x1 χ (abs_nonneg _) (by positivity); linarith
lemma Cs_PS {T e:ℝ} (S:Sml G L hs) (T1:1≤T) (h:∀i,In G L hs (X i)) {a b:Fin 3} (hab:a≠b) (ha:Near G L hs (X a)) (hb:Near G L hs (X b))
  (h1:8*T^2*(G.U*Vn X)≤ e):PS (fun Y=>Cs T (Sf G.θ) (Hf L G.θ) (Y a) (Y b)) X e:=by
 have V:=mul_le_mul_of_nonneg_left (Vn_two (fun i=>(h i).nn0) hab) (U_pos G).le
 obtain⟨g1,h1',l1,a1,a2,a3,a4,a5⟩:=SH_bd S (h a) ha
 obtain⟨g2,h2',l2,b1,b2,b3,b4,b5⟩:=SH_bd S (h b) hb
 have ia:=inv_pos.2 (h a).nn0; have ib:=inv_pos.2 (h b).nn0; have U0:=U_pos G
 have T2:T≤T^2:=by nlinarith
 have V0:0≤G.U*Vn X:=le_trans (by positivity) V
 have e0:0≤ e:=le_trans (by positivity) h1
 have key:∀{f f':Cf→ℝ} {g g':Cf} {l l':ℝ},HasGL f X g l→ HasGL f' X g' l'→ ip g g≤4*(G.U*(nn (X a))⁻¹)→ ip g' g'≤4*(G.U*(nn (X b))⁻¹)→|l|≤G.U*(nn (X a))⁻¹→|l'|≤G.U*(nn (X b))⁻¹ →
   PS (fun Y=>Real.exp (T*(f Y-f' Y))) X e:=fun{f f' g g' l l'} x1 x2 x3 x4 x5 x6=>by
  refine PS.exp ((x1.sub x2).cmul T) ?_ ?_
  ·rw[ip_ss]
   have:ip (g-g') (g-g')≤8*(G.U*Vn X):=by
    have i1:=ip_two g ((-1:ℝ)•g'); rw[ip_ss] at i1
    rw[show g-g'=g+(-1:ℝ)•g' by rw[neg_one_smul,sub_eq_add_neg]]; linarith
   have:=mul_le_mul_of_nonneg_left this (sq_nonneg T); linarith
  ·rw[abs_mul,abs_of_pos (show 0<T by linarith)]
   have:|l-l'|≤G.U*Vn X:=(bsub x5 x6).trans (by linarith)
   have:=mul_le_mul T2 this (abs_nonneg _) (sq_nonneg T)
   have:=mul_nonneg (sq_nonneg T) V0; linarith
 exact(key a1 b1 a3 b3 (by rw[abs_zero]; positivity) (by rw[abs_zero]; positivity)).add (key a2 b2 a4 b4 a5 b5) e0
section
variable{q:ℕ} {η T e:ℝ} (n0:∀i,0<nn (X i)) (h1:8*(q:ℝ)^2*Vn X≤ e)
include n0 h1
lemma e_nonneg:0≤ e:=le_trans (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _=>(inv_pos.2 (n0 i)).le)) h1
lemma o1_WL {a b c:Fin 3} (ab:a≠b) (ac:a≠c):WL (fun Y=>o1 q η (Y a) (Y b) (Y c)) X (3*e):=
 ((PS.one X (e_nonneg n0 h1)).add ((Er_PS n0 ab h1).add (Er_PS n0 ac h1) (e_nonneg n0 h1)) (e_nonneg n0 h1)).inv
lemma o2_WL (S:Sml G L hs) (T1:1≤T) (h:∀i,In G L hs (X i)) (h2:8*T^2*(G.U*Vn X)≤ e) {a b c:Fin 3} (ab:a≠b) (ac:a≠c) (bc:b≠c) (ha:Near G L hs (X a)) (hb:Near G L hs (X b)) :
  WL (fun Y=>o2 q η T (Sf G.θ) (Hf L G.θ) (Y a) (Y b) (Y c)) X (3*e):=by
 have e0:=e_nonneg n0 h1
 exact(((PS.one X e0).add (((Er_PS n0 ab h1).add (Er_PS n0 ac h1) e0).add ((Er_PS n0 ab.symm h1).add (Er_PS n0 bc h1) e0) e0) e0).add ((Cs_PS S T1 h ab ha hb h2).add (Cs_PS S T1 h ab.symm hb ha h2) e0) e0).inv
lemma o3_WL (S:Sml G L hs) (T1:1≤T) (h:∀i,In G L hs (X i)) (h2:8*T^2*(G.U*Vn X)≤ e) {a b c:Fin 3} (ab:a≠b) (ac:a≠c) (bc:b≠c) (hh:∀i,Near G L hs (X i)) :
  WL (fun Y=>o3 q η T (Sf G.θ) (Hf L G.θ) (Y a) (Y b) (Y c)) X (3*e):=by
 have e0:=e_nonneg n0 h1
 have E:=fun{a b:Fin 3} (h:a≠b)=>Er_PS (η:=η) n0 h h1
 have C:=fun{a b:Fin 3} (h':a≠b)=>Cs_PS S T1 h h' (hh a) (hh b) h2
 exact(((PS.one X e0).add ((((E ab).add (E ac) e0).add ((E ab.symm).add (E bc) e0) e0).add ((E ac.symm).add (E bc.symm) e0) e0) e0).add
  ((((C ab).add (C ab.symm) e0).add ((C ac).add (C ac.symm) e0) e0).add ((C bc).add (C bc.symm) e0) e0) e0).inv
end
end FV
end
section
namespace FV
variable{ε δ:ℝ} {G:Geo ε δ} {L hs C0:ℝ} {k N q:ℕ} {η T Mq κ2:ℝ} {X:Cf} {i:Fin 3}
open Classical in
noncomputable def Geo.ze (G:Geo ε δ) (L hs C0:ℝ) (k:ℕ) (x:Pt):ℝ:=if 0<G.ff L hs x then G.zz L hs C0 k x else 0
lemma ze_nonneg (x:Pt):0≤G.ze L hs C0 k x:=by
 unfold Geo.ze; split_ifs with h
 ·exact pow_nonneg (mul_nonneg (pow_nonneg h.le 3) (pow_nonneg (pz_nonneg _) 3)) k
 ·exact le_rfl
lemma ze_ev (S:Sml G L hs) (h:In G L hs (X i)):(fun Y:Cf=>G.zz L hs C0 k (Y i)) =ᶠ[nhds X] fun Y=>G.ze L hs C0 k (Y i):=by
 obtain⟨g,l,a,-⟩:=ff_true S h
 exact(a.cd.continuousAt.eventually (lt_mem_nhds h.ff0)).mono fun Y hY=>by show _=Geo.ze G L hs C0 k (Y i); unfold Geo.ze; rw[if_pos hY]
noncomputable def eta_t (G:Geo ε δ) (q:ℕ) (η T:ℝ):ℝ:=6*(η^2)⁻¹*Real.exp (-(T*(Real.log 2/G.θ)))+6*η^(q-2)
structure Fo (G:Geo ε δ) (L hs C0:ℝ) (k N q:ℕ) (η T Mq κ2:ℝ):Prop where
 W:Win G L hs C0 k
 Nge:1≤N
 hN:6+κ2≤N*(G.rmin^2/(10*hs^2))
 η0:0<η
 η1:η≤1
 q2:2≤ q
 T1:1≤T
 M0:0≤Mq
 qU:(q:ℝ)^2≤Mq*G.U
 hk:24*(Mq+T^2)≤5*k*G.Z
 h2:2*(6*(24*(Mq+T^2))+(36*k*G.Z+6*(24*(Mq+T^2)))*(2*(η^2)⁻¹))≤κ2
lemma o1_inv (x y w:Pt):Er q η x y≤(o1 q η x y w)⁻¹∧Er q η x w≤(o1 q η x y w)⁻¹:=by
 have:=Er_pos (q:=q) (ε:=η) x y; have:=Er_pos (q:=q) (ε:=η) x w
 unfold o1; rw[inv_inv]; constructor<;>linarith
lemma o2_inv (s h:Pt→ℝ) (x y w:Pt):(Er q η x y≤(o2 q η T s h x y w)⁻¹∧Er q η x w≤(o2 q η T s h x y w)⁻¹)∧(Er q η y x≤(o2 q η T s h x y w)⁻¹∧Er q η y w≤(o2 q η T s h x y w)⁻¹):=by
 have:=Er_pos (q:=q) (ε:=η) x y; have:=Er_pos (q:=q) (ε:=η) x w; have:=Er_pos (q:=q) (ε:=η) y x; have:=Er_pos (q:=q) (ε:=η) y w
 have:=Cs_pos (T:=T) (s:=s) (h:=h) x y; have:=Cs_pos (T:=T) (s:=s) (h:=h) y x
 unfold o2; rw[inv_inv]; refine⟨⟨?_,?_⟩,?_,?_⟩<;>linarith
lemma o3_inv (s h:Pt→ℝ) (X:Cf) {a b:Fin 3} (hab:a≠b):Er q η (X a) (X b)≤(o3 q η T s h (X 0) (X 1) (X 2))⁻¹∧Cs T s h (X a) (X b)≤(o3 q η T s h (X 0) (X 1) (X 2))⁻¹:=by
 have E:=fun a b=>Er_pos (q:=q) (ε:=η) (X a) (X b); have C:=fun a b=>Cs_pos (T:=T) (s:=s) (h:=h) (X a) (X b)
 have e1:=E 0 1; have e2:=E 0 2; have e3:=E 1 0; have e4:=E 1 2; have e5:=E 2 0; have e6:=E 2 1
 have c1:=C 0 1; have c2:=C 0 2; have c3:=C 1 0; have c4:=C 1 2; have c5:=C 2 0; have c6:=C 2 1
 unfold o3; rw[inv_inv]
 have six:(a=0∧b=1)∨(a=0∧b=2)∨(a=1∧b=0)∨(a=1∧b=2)∨(a=2∧b=0)∨(a=2∧b=1):=by revert a b; decide
 rcases six with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩<;>constructor<;>linarith only[e1,e2,e3,e4,e5,e6,c1,c2,c3,c4,c5,c6]
lemma jump_prod (f:Fin 3→ℝ) {j:Fin 3} (h:f j=0):f 0*f 1*f 2=0:=by
 have:∏i,f i=0:=Finset.prod_eq_zero (Finset.mem_univ j) h
 rwa [Fin.prod_univ_three] at this
lemma three_cases (i j:Fin 3):j=i∨j=i+1∨j=i+2:=by revert i j; decide
lemma third {j m:Fin 3} (h:j≠m):∃c:Fin 3,j≠c∧m≠c:=by revert j m; decide
lemma N1_perm (X:Cf) {a b c:Fin 3} (ab:a≠b) (ac:a≠c) (bc:b≠c):nn (X a)+nn (X b)+nn (X c)=N1 X:=by unfold N1; rw[Fin.sum_univ_three,jump_perm ab ac bc fun l=>nn (X l)]
variable(F:Fo G L hs C0 k N q η T Mq κ2)
include F
lemma Fo.tau0:0≤3*η^(q-2)∧2*(3*η^(q-2))≤ eta_t G q η T∧0≤(η^2)⁻¹*Real.exp (-(T*(Real.log 2/G.θ))):=by
 have:=F.η0; unfold eta_t
 have:0<(η^2)⁻¹*Real.exp (-(T*(Real.log 2/G.θ))):=by positivity
 have:0<η^(q-2):=by positivity
 refine⟨by positivity,by linarith,by linarith⟩
lemma Fo.trip (h:∀i,In G L hs (X i)) (hh:∀i,Near G L hs (X i)) {i j:Fin 3} (ij:i≠j) :
  o3 q η T (Sf G.θ) (Hf L G.θ) (X 0) (X 1) (X 2)*(nn (X j))⁻¹≤8*(o3 q η T (Sf G.θ) (Hf L G.θ) (X 0) (X 1) (X 2)*(nn (X i))⁻¹)+eta_t G q η T/2/N1 X:=by
 have S:=F.W.toSml; have t:=G.hθ
 have n0:=fun i=>(h i).nn0
 have N0:=N1_pos n0
 set K:=o3 q η T (Sf G.θ) (Hf L G.θ) (X 0) (X 1) (X 2) with hK
 obtain⟨K0,K1⟩:0<K∧K≤1:=o3_bd _ _ _
 obtain⟨τ0,τ1,E0⟩:=F.tau0
 have τ2:0≤ eta_t G q η T/2/N1 X:=by
  have:0≤ eta_t G q η T:=by linarith
  positivity
 have ni:=n0 i; have nj:=n0 j
 rcases le_or_gt (nn (X i)) (8*nn (X j)) with c | c
 ·have:(nn (X j))⁻¹≤8*(nn (X i))⁻¹:=by
   rw[←div_eq_mul_inv,←one_div,div_le_div_iff₀ nj ni]; linarith
  have:=mul_le_mul_of_nonneg_left this K0.le; linarith
 ·
  have Kc:K≤Real.exp (-(T*(Real.log 2/G.θ))):=by
   have c1:=(o3_inv (q:=q) (η:=η) (T:=T) (Sf G.θ) (Hf L G.θ) X ij).2
   rw[←hK] at c1
   obtain⟨m0,m1,m2⟩:=nn_nq (L:=L) t (S.zc (hh i)) (S.chi (h i).1.le (hh i).le)
   obtain⟨p0,p1,p2⟩:=nn_nq (L:=L) t (S.zc (hh j)) (S.chi (h j).1.le (hh j).le)
   have q4:4*nq (X j)≤ nq (X i):=by linarith
   have lg:Real.log 4+Real.log (nq (X j))≤Real.log (nq (X i)):=by rw[←Real.log_mul (by norm_num) p0.ne']; exact Real.log_le_log (by positivity) q4
   have l4:Real.log 4=2*Real.log 2:=by rw[show(4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
   have s:Real.log 2/G.θ≤Sf G.θ (X i)-Sf G.θ (X j):=by unfold Sf; rw[←mul_sub,one_div,←div_eq_inv_mul,div_le_div_iff₀ t (by positivity)]; nlinarith
   have ex:Real.exp (T*(Real.log 2/G.θ))≤K⁻¹:=by
    refine le_trans ?_ c1; unfold Cs
    have:=Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left s (show 0≤T by linarith[F.T1])); have:=Real.exp_pos (T*(Hf L G.θ (X i)-Hf L G.θ (X j))); linarith
   rw[Real.exp_neg,←inv_inv K]; exact inv_anti₀ (Real.exp_pos _) ex
  obtain⟨m,-,ht⟩:=Finset.exists_max_image Finset.univ (fun i=>nn (X i)) Finset.univ_nonempty
  have ht:=fun i=>ht i (Finset.mem_univ i)
  obtain⟨a1,a2,-,-⟩:=top_facts n0 ht
  have jm:j≠m:=fun e=>by have:=ht i; rw[←e] at this; linarith
  obtain⟨c,c1,c2⟩:∃c:Fin 3,j≠c∧m≠c:=third jm
  have so:=soft_small (K:=K) (x:=X j) (y:=X m) (w:=X c) F.η0 F.η1 F.q2 (n0 j) (n0 m) (n0 c) K0 (o3_inv _ _ X jm).1 (o3_inv _ _ X c1).1
  rw[N1_perm X jm c1 c2] at so
  have e2:(nn (X m))⁻¹≤3/N1 X:=by rw[inv_eq_one_div,div_le_div_iff₀ (n0 m) N0]; linarith
  have x1:(η^2)⁻¹*(K*(nn (X m))⁻¹)≤(η^2)⁻¹*(Real.exp (-(T*(Real.log 2/G.θ)))*(3/N1 X)):=
   mul_le_mul_of_nonneg_left (mul_le_mul Kc e2 (inv_pos.2 (n0 m)).le (Real.exp_pos _).le) (by positivity)
  have x2:0≤K*(nn (X i))⁻¹:=by positivity
  have x3:eta_t G q η T/2/N1 X=(η^2)⁻¹*(Real.exp (-(T*(Real.log 2/G.θ)))*(3/N1 X))+3*η^(q-2)/N1 X:=by unfold eta_t; ring
  linarith
theorem Fo.fs (h:∀i,In G L hs (X i)):FS X (fun i Y=>G.ze L hs C0 k (Y i)) (fun i Y=>G.bu L hs N (Y i)) (fun i Y=>o1 q η (Y i) (Y (i+1)) (Y (i+2)))
  (fun i Y=>o2 q η T (Sf G.θ) (Hf L G.θ) (Y (i+1)) (Y (i+2)) (Y i)) (fun Y=>o3 q η T (Sf G.θ) (Hf L G.θ) (Y 0) (Y 1) (Y 2))
  G.U (36*k*G.Z) κ2 (1200*k*G.Z) (24*(Mq+T^2)) (2*(η^2)⁻¹) 17 (eta_t G q η T) (fun i=>G.core L hs C0 (X i)):=by
 have S:=F.W.toSml; have t:=G.hθ; have U0:=U_pos G
 have n0:=fun i=>(h i).nn0
 have N0:=N1_pos n0
 have V0:0≤Vn X:=Finset.sum_nonneg fun i _=>(inv_pos.2 (n0 i)).le
 obtain⟨τ0,τ1,E0⟩:=F.tau0
 have ev:=fun i=>ze_ev (C0:=C0) (k:=k) S (h i)
 have val:∀i,G.zz L hs C0 k (X i)=G.ze L hs C0 k (X i):=fun i=>(ev i).self_of_nhds
 have M0:=F.M0; have T1:=F.T1; have η0:=F.η0
 have κ20:0≤κ2:=le_trans (by have:=G.Z_ge; positivity) F.h2
 have B:=fun i=>bu_true (N:=N) S (h i) F.Nge κ20 F.hN
 have near:∀i,0<G.ze L hs C0 k (X i)→ Near G L hs (X i):=fun i hz=>by
  rw[←val i] at hz; by_contra hc; unfold Near at hc; push Not at hc
  unfold Geo.zz at hz
  rw[show pz (G.yy L hs C0 (X i))=0 from max_eq_right (yy_far F.W.C1 S.hs1 (by linarith[S.hs1])),zero_pow (by norm_num),mul_zero,zero_pow (by have:=F.W.k1; omega)] at hz
  exact lt_irrefl _ hz
 set e:=8*(Mq+T^2)*G.U*Vn X with he
 have e1:8*(q:ℝ)^2*Vn X≤ e:=by
  have:=mul_le_mul_of_nonneg_right F.qU V0; have:0≤T^2*G.U*Vn X:=by positivity
  rw[he]; linarith
 have e2:8*T^2*(G.U*Vn X)≤ e:=by
  have:0≤Mq*G.U*Vn X:=by positivity
  rw[he]; linarith
 have e3:3*e=24*(Mq+T^2)*G.U *∑i,(nn (X i))⁻¹:=by rw[he]; unfold Vn; ring
 have ts:3*η^(q-2)/N1 X≤ eta_t G q η T/N1 X:=div_le_div_of_nonneg_right (by linarith) N0.le
 have ρ0:0<(η^2)⁻¹:=by positivity
 have wz:∀i:Fin 3,¬ Near G L hs (X i)→∀ᶠ Y in nhds X,G.ze L hs C0 k (Y i)=0:=fun i hn=>by
  have f:L/(2*G.θ)+hs+2≤L/G.θ:=by have:=S.H0.2; have:=S.hs1; linarith
  unfold Near at hn; push Not at hn
  filter_upwards[Hf_ev (c:=L/(2*G.θ)+hs+2) t f (h i).2 (by have:=S.hs1; linarith),ev i] with Y h1 h2
  rw[←h2]; unfold Geo.zz
  rw[show pz (G.yy L hs C0 (Y i))=0 from max_eq_right (yy_far F.W.C1 S.hs1 h1),zero_pow (by norm_num),mul_zero,zero_pow (by have:=F.W.k1; omega)]
 have zcd:∀i,ContDiffAt ℝ 2 (fun Y:Cf=>G.ze L hs C0 k (Y i)) X:=fun i=>(zz_cd F.W (h i)).congr_of_eventuallyEq (ev i).symm
 have w2:∀i,Near G L hs (X (i+1))→ Near G L hs (X (i+2))→ WL (fun Y=>o2 q η T (Sf G.θ) (Hf L G.θ) (Y (i+1)) (Y (i+2)) (Y i)) X (3*e):=fun i a b=>by
  obtain⟨n1,n2,n12⟩:=ne12 i
  exact o2_WL n0 e1 S T1 h e2 n12 n1 n2 a b
 have w3:(∀i,Near G L hs (X i))→ WL (fun Y=>o3 q η T (Sf G.θ) (Hf L G.θ) (Y 0) (Y 1) (Y 2)) X (3*e):=fun a=>
  o3_WL n0 e1 S T1 h e2 (by decide) (by decide) (by decide) a
 have w1:∀i,WL (fun Y:Cf=>o1 q η (Y i) (Y (i+1)) (Y (i+2))) X (3*e):=fun i=>by
  obtain⟨n1,n2,n12⟩:=ne12 i
  exact o1_WL n0 e1 n1.symm n2.symm
 refine⟨n0,fun i Y=>ze_nonneg _,fun i=>?_,zcd,fun i Y=>mul_nonneg (bn_pos G N).le (bb_nonneg _ _),fun i=>(B i).2.1,fun i=>(B i).2.2.1,fun i hz=>?_,fun i hb=>(B i).2.2.2.2 hb,
  fun i Y=>o1_bd _ _ _,fun i Y=>o2_bd _ _ _,fun Y=>o3_bd _ _ _,fun i=>(w1 i).cd (fun Y=>(o1_bd _ _ _).1),fun i=>?_,?_,fun i _=>?_,fun i a b=>?_,fun a=>?_,fun i j ij=>?_,fun i=>?_,fun hz i=>?_⟩
 ·show G.ze L hs C0 k (X i)≤1
  rw[←val i]; exact zz_le (h i).1.le (by unfold ce; have:=sg_pos (C0+hs+1); linarith)
 ·have hz:0<G.ze L hs C0 k (X i):=hz
  rw[←val i] at hz
  obtain⟨g,l,a,b,c,d⟩:=zz_true F.W (h i) hz
  exact⟨g,l,a.congr ((ev i).mono fun Y hY=>by show Real.log (G.zz L hs C0 k (Y i))=_; rw[show G.zz L hs C0 k (Y i)=_ from hY]),b,c,d⟩
 ·by_cases a:Near G L hs (X (i+1))
  ·by_cases b:Near G L hs (X (i+2))
   ·exact(((zcd _).pow 3).mul ((zcd _).pow 3)).mul ((w2 i a b).cd (fun Y=>(o2_bd _ _ _).1))
   ·exact(contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ((wz _ b).mono fun Y hY=>by simp only[hY]; ring)
  ·exact(contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ((wz _ a).mono fun Y hY=>by simp only[hY]; ring)
 ·by_cases a:∀i,Near G L hs (X i)
  ·exact((((zcd _).pow 2).mul ((zcd _).pow 2)).mul ((zcd _).pow 2)).mul ((w3 a).cd (fun Y=>(o3_bd _ _ _).1))
  ·push Not at a; obtain⟨j,hj⟩:=a
   refine(contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ((wz _ hj).mono fun Y hY=>?_)
   have:=jump_prod (fun i=>G.ze L hs C0 k (Y i)) hY
   show G.ze L hs C0 k (Y 0)^2*G.ze L hs C0 k (Y 1)^2*G.ze L hs C0 k (Y 2)^2*_=0
   rw[show G.ze L hs C0 k (Y 0)^2*G.ze L hs C0 k (Y 1)^2*G.ze L hs C0 k (Y 2)^2=(G.ze L hs C0 k (Y 0)*G.ze L hs C0 k (Y 1)*G.ze L hs C0 k (Y 2))^2 by ring,this]; ring
 ·rw[←e3]; exact w1 i
 ·rw[←e3]; exact w2 i (near _ a) (near _ b)
 ·rw[←e3]; exact w3 fun i=>near i (a i)
 ·obtain⟨n1,n2,n12⟩:=ne12 i
  show o1 q η (X i) (X (i+1)) (X (i+2))*_≤_*(o1 q η (X i) (X (i+1)) (X (i+2))*_)+_
  set K:=o1 q η (X i) (X (i+1)) (X (i+2))
  obtain⟨K0,K1⟩:0<K∧K≤1:=o1_bd _ _ _
  have E:∀j,j≠i→ Er q η (X i) (X j)≤K⁻¹:=fun j ij=>by
   rcases three_cases i j with r | r | r
   ·exact absurd r ij
   ·rw[r]; exact(o1_inv _ _ _).1
   ·rw[r]; exact(o1_inv _ _ _).2
  obtain⟨c,c1,c2⟩:=third ij
  have so:=soft_small (K:=K) (x:=X i) (y:=X j) (w:=X c) η0 F.η1 F.q2 (n0 _) (n0 _) (n0 _) K0 (E j ij) (E c c2.symm)
  rw[N1_perm X ij.symm c2 c1] at so
  have:0≤(η^2)⁻¹*(K*(nn (X j))⁻¹):=by have:=inv_pos.2 (n0 j); positivity
  linarith
 ·obtain⟨n1,n2,n12⟩:=ne12 i
  show o2 q η T (Sf G.θ) (Hf L G.θ) (X (i+1)) (X (i+2)) (X i)*_≤_*(o2 q η T (Sf G.θ) (Hf L G.θ) (X (i+1)) (X (i+2)) (X i)*_)+_
  set K:=o2 q η T (Sf G.θ) (Hf L G.θ) (X (i+1)) (X (i+2)) (X i)
  obtain⟨K0,K1⟩:0<K∧K≤1:=o2_bd _ _ _
  obtain⟨⟨a1,a2⟩,a3,a4⟩:(Er q η (X (i+1)) (X (i+2))≤K⁻¹∧Er q η (X (i+1)) (X i)≤K⁻¹)∧(Er q η (X (i+2)) (X (i+1))≤K⁻¹∧Er q η (X (i+2)) (X i)≤K⁻¹):=o2_inv _ _ _ _ _
  have s1:=soft_small (K:=K) η0 F.η1 F.q2 (n0 _) (n0 _) (n0 _) K0 a2 a1
  have s2:=soft_small (K:=K) η0 F.η1 F.q2 (n0 _) (n0 _) (n0 _) K0 a4 a3
  rw[N1_perm X n1 n12 n2.symm] at s1
  rw[N1_perm X n2 n12.symm n1.symm] at s2
  have:2*(3*η^(q-2))/N1 X≤ eta_t G q η T/N1 X:=div_le_div_of_nonneg_right τ1 N0.le
  have x:2*(3*η^(q-2))/N1 X=3*η^(q-2)/N1 X+3*η^(q-2)/N1 X:=by ring
  linarith
 ·have hn:=fun i=>near i (hz i)
  show o3 q η T (Sf G.θ) (Hf L G.θ) (X 0) (X 1) (X 2)*_≤_*(o3 q η T (Sf G.θ) (Hf L G.θ) (X 0) (X 1) (X 2)*_)+_
  obtain⟨n1,n2,n12⟩:=ne12 i
  have a:=F.trip h hn n1.symm; have b:=F.trip h hn n2.symm
  rw[Fin.sum_univ_three,jump_perm n1.symm n2.symm n12 fun l=>(nn (X l))⁻¹]
  have:eta_t G q η T/N1 X=eta_t G q η T/2/N1 X+eta_t G q η T/2/N1 X:=by ring
  linarith
end FV
end
section
namespace FV
variable{ε δ:ℝ} {G:Geo ε δ} {L hs C0:ℝ} {k N q:ℕ} {η T Mq κ2 κs d0:ℝ} {X:Cf} {i:Fin 3}
lemma Sb.comb {u v:Fin 3→ Cf→ℝ} {w:Cf→ℝ} {a b:Fin 3→ℝ} {c:ℝ} (hu:∀i,Sb (u i) X (a i) (1/64)) (hv:∀i,Sb (v i) X (b i) (1/64)) (hw:Sb w X c (1/64)) :
  Sb (fun Y=>(u 0 Y+u 1 Y+u 2 Y)+14*(v 0 Y+v 1 Y+v 2 Y)+14^2*w Y) X ((a 0+a 1+a 2)+14*(b 0+b 1+b 2)+14^2*c) (1/10^6):=by
 have s:∀{u:Fin 3→ Cf→ℝ} {a:Fin 3→ℝ},(∀i,Sb (u i) X (a i) (1/64))→ Sb (fun Y=>u 0 Y+u 1 Y+u 2 Y) X (a 0+a 1+a 2) (1/256):=fun h=>by refine(((h 0).add (h 1) (by norm_num)).add ((h 2).mono le_rfl (η':=1/64/2) (by norm_num)) (by norm_num)).mono le_rfl (by norm_num)
 have A:=(s hu).mono le_rfl (η':=1/256/14) (by norm_num)
 have B:=(s hv).cmul (c:=14) (by norm_num)
 have C:=hw.cmul (c:=14^2) (by norm_num)
 exact(((A.add B (by norm_num)).mono le_rfl (η':=1/10^5) (by norm_num)).add (C.mono le_rfl (η':=1/10^5) (by norm_num)) (by norm_num)).mono le_rfl (by norm_num)
def GP (G:Geo ε δ) (L hs C0 κs:ℝ) (X:Cf):Prop:=(∀i,G.core L hs C0 (X i))∧∀i j,Sf G.θ (X i)-Sf G.θ (X j)≤κs/G.θ∧Hf L G.θ (X i)-Hf L G.θ (X j)≤κs/G.θ
noncomputable def fam (G:Geo ε δ) (L hs C0:ℝ) (k N q:ℕ) (η T:ℝ) (x y w:Pt):ℝ:=
 tt (G.ze L hs C0 k) (G.bu L hs N) (o1 q η) (o2 q η T (Sf G.θ) (Hf L G.θ)) (o3 q η T (Sf G.θ) (Hf L G.θ)) 14 x y w
lemma fam_eq (Y:Cf):fam G L hs C0 k N q η T (Y 0) (Y 1) (Y 2) =
  (fun Y=>(Sa (fun i Y=>G.ze L hs C0 k (Y i)) (fun i Y=>G.bu L hs N (Y i)) (fun i Y=>o1 q η (Y i) (Y (i+1)) (Y (i+2))) 0 Y+Sa (fun i Y=>G.ze L hs C0 k (Y i)) (fun i Y=>G.bu L hs N (Y i)) (fun i Y=>o1 q η (Y i) (Y (i+1)) (Y (i+2))) 1 Y+Sa (fun i Y=>G.ze L hs C0 k (Y i)) (fun i Y=>G.bu L hs N (Y i)) (fun i Y=>o1 q η (Y i) (Y (i+1)) (Y (i+2))) 2 Y) +
  14*(Sc (fun i Y=>G.ze L hs C0 k (Y i)) (fun i Y=>G.bu L hs N (Y i)) (fun i Y=>o2 q η T (Sf G.θ) (Hf L G.θ) (Y (i+1)) (Y (i+2)) (Y i)) 0 Y+Sc (fun i Y=>G.ze L hs C0 k (Y i)) (fun i Y=>G.bu L hs N (Y i)) (fun i Y=>o2 q η T (Sf G.θ) (Hf L G.θ) (Y (i+1)) (Y (i+2)) (Y i)) 1 Y+Sc (fun i Y=>G.ze L hs C0 k (Y i)) (fun i Y=>G.bu L hs N (Y i)) (fun i Y=>o2 q η T (Sf G.θ) (Hf L G.θ) (Y (i+1)) (Y (i+2)) (Y i)) 2 Y) +
  14^2*Sd (fun i Y=>G.ze L hs C0 k (Y i)) (fun Y=>o3 q η T (Sf G.θ) (Hf L G.θ) (Y 0) (Y 1) (Y 2)) Y) Y:=by
 have a1:(1:Fin 3)+1=2:=rfl
 have a2:(1:Fin 3)+2=0:=rfl
 have a3:(2:Fin 3)+1=0:=rfl
 have a4:(2:Fin 3)+2=1:=rfl
 simp only[Sa,Sc,Sd,zero_add,a1,a2,a3,a4]
 unfold fam tt ta tb tc
 ring
variable(F:Fo G L hs C0 k N q η T Mq κ2)
include F
lemma Fo.spread_w3 (ng:¬ GP G L hs C0 κs X) (hc:∀i,G.core L hs C0 (X i)):o3 q η T (Sf G.θ) (Hf L G.θ) (X 0) (X 1) (X 2)≤Real.exp (-(T*(κs/G.θ))):=by
 obtain⟨K0,K1⟩:=o3_bd (q:=q) (ε:=η) (T:=T) (s:=Sf G.θ) (h:=Hf L G.θ) (X 0) (X 1) (X 2)
 have T0:0<T:=by linarith[F.T1]
 have:∃i j,κs/G.θ<Sf G.θ (X i)-Sf G.θ (X j)∨κs/G.θ<Hf L G.θ (X i)-Hf L G.θ (X j):=by by_contra h; push Not at h; exact ng ⟨hc,h⟩
 obtain⟨i,j,h⟩:=this
 by_cases ij:i=j
 ·subst ij
  have k0:κs/G.θ<0:=by rcases h with h | h<;>linarith
  refine K1.trans (Real.one_le_exp ?_); have:=mul_pos_of_neg_of_neg k0 (neg_lt_zero.2 T0); linarith
 ·have c1:=(o3_inv (q:=q) (η:=η) (T:=T) (Sf G.θ) (Hf L G.θ) X ij).2
  have ex:Real.exp (T*(κs/G.θ))≤(o3 q η T (Sf G.θ) (Hf L G.θ) (X 0) (X 1) (X 2))⁻¹:=by
   refine le_trans ?_ c1; unfold Cs
   have p1:=Real.exp_pos (T*(Hf L G.θ (X i)-Hf L G.θ (X j))); have p2:=Real.exp_pos (T*(Sf G.θ (X i)-Sf G.θ (X j)))
   rcases h with h | h
   ·have:=Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h.le T0.le); linarith
   ·have:=Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h.le T0.le); linarith
  rw[Real.exp_neg,←inv_inv (o3 _ _ _ _ _ _ _ _)]; exact inv_anti₀ (Real.exp_pos _) ex
noncomputable def kl (G:Geo ε δ) (k:ℕ) (Mq T:ℝ):ℝ:=36*k*G.Z+6*(24*(Mq+T^2))
lemma Fo.drift (h:∀i,In G L hs (X i)) {E:ℝ} (hE:0≤E) (ng:(∀i,G.core L hs C0 (X i))→ o3 q η T (Sf G.θ) (Hf L G.θ) (X 0) (X 1) (X 2)≤E) (gn:ℝ) (g0:∃i,gn/N1 X ≤
   Sa (fun i Y=>G.ze L hs C0 k (Y i)) (fun i Y=>G.bu L hs N (Y i)) (fun i Y=>o1 q η (Y i) (Y (i+1)) (Y (i+2))) i X*(κ2*G.U/2*((nn (X (i+1)))⁻¹+(nn (X (i+2)))⁻¹))) :
  Sb (fun Y=>fam G L hs C0 k N q η T (Y 0) (Y 1) (Y 2)) X ((gn-10^5*kl G k Mq T*G.U*(E+eta_t G q η T))/N1 X) (1/10^6):=by
 have fs:=F.fs h
 have Z0:=G.Z_ge; have U0:=U_pos G; have M0:=F.M0
 have N0:=N1_pos fs.n0
 obtain⟨τ0,τ1,-⟩:=F.tau0
 have t0:0≤ eta_t G q η T:=by linarith
 have k0:0<kl G k Mq T:=by
  unfold kl; have:(0:ℝ)<T:=by linarith[F.T1]
  positivity
 have ρ0:0≤2*(η^2)⁻¹:=by positivity
 have c0:0≤36*k*G.Z:=by positivity
 have c1:0≤24*(Mq+T^2):=by positivity
 have κ20:0≤κ2:=le_trans (by positivity) F.h2
 have r1:=fun i=>fs.t1 U0.le c0 c1 ρ0 t0 F.h2 i
 have r2:=fun i=>fs.t2 U0.le c0 c1 ρ0 t0 F.h2 i
 have r3:=fs.t3 U0.le c0 c1 (by norm_num) t0 (by have:=F.hk; linarith)
 set w3:=o3 q η T (Sf G.θ) (Hf L G.θ) (X 0) (X 1) (X 2) with hw3
 have r3':Sb (Sd (fun i Y=>G.ze L hs C0 k (Y i)) (fun Y=>o3 q η T (Sf G.θ) (Hf L G.θ) (Y 0) (Y 1) (Y 2))) X (-(kl G k Mq T*G.U*(51*(E+eta_t G q η T)/N1 X))) (1/64):=by
  by_cases hc:∀i,G.core L hs C0 (X i)
  ·have:=ng hc
   refine r3.1.mono (neg_le_neg ?_) le_rfl
   refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ N0.le) (by positivity)
   show 3*17*w3+_≤_; linarith
  ·push Not at hc
   refine(r3.2 hc).mono (neg_le_neg ?_) le_rfl
   refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ N0.le) (by positivity)
   linarith
 have R:=Sb.comb r1 r2 r3'
 refine(R.mono ?_ le_rfl).congr (Filter.Eventually.of_forall fun Y=>(fam_eq Y).symm)
 have sa:∀i,0≤Sa (fun i Y=>G.ze L hs C0 k (Y i)) (fun i Y=>G.bu L hs N (Y i)) (fun i Y=>o1 q η (Y i) (Y (i+1)) (Y (i+2))) i X*(κ2*G.U/2*((nn (X (i+1)))⁻¹+(nn (X (i+2)))⁻¹)):=fun i=>by
  have:=inv_pos.2 (fs.n0 (i+1)); have:=inv_pos.2 (fs.n0 (i+2))
  refine mul_nonneg ?_ (by positivity)
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (fs.z0 _ _) _) (fs.b0 _ _)) (fs.b0 _ _)) (fs.w1p _ _).1.le
 have sc:∀i,0≤Sc (fun i Y=>G.ze L hs C0 k (Y i)) (fun i Y=>G.bu L hs N (Y i)) (fun i Y=>o2 q η T (Sf G.θ) (Hf L G.θ) (Y (i+1)) (Y (i+2)) (Y i)) i X*(κ2*G.U/2*(nn (X i))⁻¹):=fun i=>by
  have:=inv_pos.2 (fs.n0 i)
  refine mul_nonneg ?_ (by positivity)
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (fs.z0 _ _) _) (pow_nonneg (fs.z0 _ _) _)) (fs.w2p _ _).1.le) (fs.b0 _ _)
 have sg:gn/N1 X≤∑i,Sa (fun i Y=>G.ze L hs C0 k (Y i)) (fun i Y=>G.bu L hs N (Y i)) (fun i Y=>o1 q η (Y i) (Y (i+1)) (Y (i+2))) i X*(κ2*G.U/2*((nn (X (i+1)))⁻¹+(nn (X (i+2)))⁻¹)):=by
  obtain⟨i,hi⟩:=g0
  exact hi.trans (Finset.single_le_sum (fun i _=>sa i) (Finset.mem_univ i))
 rw[Fin.sum_univ_three] at sg
 have s0:=sc 0; have s1:=sc 1; have s2:=sc 2
 have e1:eta_t G q η T/N1 X≤(E+eta_t G q η T)/N1 X:=div_le_div_of_nonneg_right (by linarith) N0.le
 have ku:0≤ kl G k Mq T*G.U:=by positivity
 have e2:=mul_le_mul_of_nonneg_left e1 ku
 have e3:0≤ kl G k Mq T*G.U*((E+eta_t G q η T)/N1 X):=le_trans (by positivity) e2
 have ek:36*k*G.Z+6*(24*(Mq+T^2))=kl G k Mq T:=rfl
 rw[ek]
 have e4:(gn-10^5*kl G k Mq T*G.U*(E+eta_t G q η T))/N1 X=gn/N1 X-10^5*(kl G k Mq T*G.U*((E+eta_t G q η T)/N1 X)):=by ring
 have e5:51*(E+eta_t G q η T)/N1 X=51*((E+eta_t G q η T)/N1 X):=by ring
 rw[e4,e5]
 linarith
lemma Fo.nn_first (h:∀i,In G L hs (X i)):0/N1 X ≤
  Sa (fun i Y=>G.ze L hs C0 k (Y i)) (fun i Y=>G.bu L hs N (Y i)) (fun i Y=>o1 q η (Y i) (Y (i+1)) (Y (i+2))) 0 X*(κ2*G.U/2*((nn (X (0+1)))⁻¹+(nn (X (0+2)))⁻¹)):=by
 have fs:=F.fs h
 have:=inv_pos.2 (fs.n0 (0+1)); have:=inv_pos.2 (fs.n0 (0+2)); have:=U_pos G
 have κ20:0≤κ2:=le_trans (by have:=G.Z_ge; have:=F.M0; positivity) F.h2
 rw[zero_div]
 refine mul_nonneg ?_ (by positivity)
 exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (fs.z0 _ _) _) (fs.b0 _ _)) (fs.b0 _ _)) (fs.w1p _ _).1.le
lemma Fo.first (h:∀i,In G L hs (X i)) (hh:∀i,Hf L G.θ (X i)≤L/(2*G.θ)+hs) {z:ℝ} (z0:0<z) (zi:z≤G.ze L hs C0 k (X i)) (hn:∀j,η*nn (X j)≤ nn (X i)) :
  z^6*G.bn N^2/3*κ2*G.U/N1 X≤Sa (fun i Y=>G.ze L hs C0 k (Y i)) (fun i Y=>G.bu L hs N (Y i)) (fun i Y=>o1 q η (Y i) (Y (i+1)) (Y (i+2))) i X*(κ2*G.U/2*((nn (X (i+1)))⁻¹+(nn (X (i+2)))⁻¹)):=by
 have fs:=F.fs h; have S:=F.W.toSml
 have N0:=N1_pos fs.n0
 have U0:=U_pos G
 have κ20:0≤κ2:=le_trans (by have:=G.Z_ge; have:=F.M0; positivity) F.h2
 have b1:=(bu_true (N:=N) S (h (i+1)) F.Nge κ20 F.hN).2.2.2.1 (hh _)
 have b2:=(bu_true (N:=N) S (h (i+2)) F.Nge κ20 F.hN).2.2.2.1 (hh _)
 have bn0:=bn_pos G N
 have er:∀j,Er q η (X i) (X j)≤1:=fun j=>by
  have a:=fs.n0 i; have b:=fs.n0 j; have e:=F.η0
  unfold Er; rw[Real.exp_le_one_iff]
  refine mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ?_
  have:=Real.log_le_log (by positivity) (hn j); rw[Real.log_mul e.ne' b.ne'] at this; linarith
 have w:1/3≤ o1 q η (X i) (X (i+1)) (X (i+2)):=by
  have:=er (i+1); have:=er (i+2); have:=Er_pos (q:=q) (ε:=η) (X i) (X (i+1)); have:=Er_pos (q:=q) (ε:=η) (X i) (X (i+2))
  unfold o1; rw[one_div]; exact inv_anti₀ (by positivity) (by linarith)
 have low:z^6*G.bn N*G.bn N*(1/3)≤Sa (fun i Y=>G.ze L hs C0 k (Y i)) (fun i Y=>G.bu L hs N (Y i)) (fun i Y=>o1 q η (Y i) (Y (i+1)) (Y (i+2))) i X:=by
  have q0:=bn0.le.trans b1; have q1:=bn0.le.trans b2; have q2:=z0.le.trans zi
  unfold Sa; show _≤G.ze L hs C0 k (X i)^6*G.bu L hs N (X (i+1))*G.bu L hs N (X (i+2))*o1 q η (X i) (X (i+1)) (X (i+2))
  gcongr
 have iv:∀j,1/N1 X≤(nn (X j))⁻¹:=fun j=>by rw[one_div]; exact inv_anti₀ (fs.n0 _) (Finset.single_le_sum (f:=fun i=>nn (X i)) (fun j _=>(fs.n0 j).le) (Finset.mem_univ _))
 have i1:=iv (i+1); have i2:=iv (i+2)
 have:κ2*G.U*(1/N1 X)≤κ2*G.U/2*((nn (X (i+1)))⁻¹+(nn (X (i+2)))⁻¹):=by have:=mul_le_mul_of_nonneg_left (add_le_add i1 i2) (show 0≤κ2*G.U/2 by positivity); linarith
 refine le_trans (le_of_eq ?_) (mul_le_mul low this (by positivity) (le_trans (by positivity) low))
 ring
lemma Fo.ex (h:∀i,In G L hs (X i)):∃a,Sb (fun Y=>fam G L hs C0 k N q η T (Y 0) (Y 1) (Y 2)) X a (1/10^6):=
 ⟨_,F.drift h zero_le_one (fun _=>(o3_bd _ _ _).2) 0 ⟨0,F.nn_first h⟩⟩
noncomputable def zlo (C0 hs:ℝ) (k:ℕ) (d0:ℝ):ℝ:=(d0^3*ce C0 hs^3)^k
noncomputable def gco (G:Geo ε δ) (k N:ℕ) (κ2:ℝ):ℝ:=((G.cz^3*(1/8)^3)^k)^6*G.bn N^2/3*κ2
lemma Fo.core_first (h:∀i,In G L hs (X i)) (hc:∀i,G.core L hs C0 (X i)):∃i,gco G k N κ2*G.U/N1 X ≤
   Sa (fun i Y=>G.ze L hs C0 k (Y i)) (fun i Y=>G.bu L hs N (Y i)) (fun i Y=>o1 q η (Y i) (Y (i+1)) (Y (i+2))) i X*(κ2*G.U/2*((nn (X (i+1)))⁻¹+(nn (X (i+2)))⁻¹)):=by
 obtain⟨i,-,ht⟩:=Finset.exists_max_image Finset.univ (fun i=>nn (X i)) Finset.univ_nonempty
 have ht:=fun i=>ht i (Finset.mem_univ i)
 have c0:=G.cz_pos; have hs1:=F.W.hs1; have C1:=F.W.C1
 have hC:G.H1 L C0≤L/(2*G.θ)+hs:=by unfold Geo.H1; linarith
 refine⟨i,F.first h (fun j=>((abs_le.1 (hc j).2).2).trans hC) (by positivity) ?_ fun j=>?_⟩
 ·have f1:=(hc i).1
  unfold Geo.ze; rw[if_pos (c0.trans_le f1)]; unfold Geo.zz
  have y:1/8≤ pz (G.yy L hs C0 (X i)):=by
   refine le_trans ?_ (le_max_left _ _)
   unfold Geo.yy Yo
   have a:=(ro_ge (Hf L G.θ (X i))).2.2; have b:=(hc i).2
   have c:=sg_anti (show ro (Hf L G.θ (X i))-G.H1 L C0≤1 by linarith)
   have d:=(ce_bd C1 hs1).2
   have e:1/4≤ sg 1:=by unfold sg; rw[one_div]; refine inv_anti₀ (by positivity) ?_; have:=Real.exp_one_lt_three; linarith
   linarith
  have f2:=c0.le.trans f1
  gcongr
 ·have:=ht j; have:=F.η1; have:=(h j).nn0
  have:=mul_le_mul_of_nonneg_right F.η1 this.le; linarith
theorem Fo.drift0 (h:∀i,In G L hs (X i)) (ng:¬ GP G L hs C0 κs X) (hco:10^5*kl G k Mq T*Real.exp (-(T*(κs/G.θ)))≤ gco G k N κ2) :
  Sb (fun Y=>fam G L hs C0 k N q η T (Y 0) (Y 1) (Y 2)) X (-(10^5*kl G k Mq T*G.U*eta_t G q η T)/N1 X) (1/10^6):=by
 have fs:=F.fs h; have U0:=U_pos G
 by_cases hc:∀i,G.core L hs C0 (X i)
 ·obtain⟨i,hi⟩:=F.core_first h hc
  refine(F.drift h (Real.exp_pos _).le (fun _=>F.spread_w3 ng hc) _ ⟨i,hi⟩).mono (div_le_div_of_nonneg_right ?_ (N1_pos fs.n0).le) le_rfl
  have:=mul_le_mul_of_nonneg_right hco U0.le; linarith
 ·refine(F.drift h le_rfl (fun a=>absurd a hc) 0 ⟨0,F.nn_first h⟩).mono (le_of_eq ?_) le_rfl
  ring
theorem Fo.drift1 (h:∀i,In G L hs (X i)) (ng:¬ GP G L hs C0 κs X) (hco:zlo C0 hs k d0^6*G.bn N^2/3*κ2+10^5*kl G k Mq T*Real.exp (-(T*(κs/G.θ)))≤ gco G k N κ2)
  (hh:∀i,Hf L G.θ (X i)≤L/(2*G.θ)+hs) (d0p:0<d0) (hi:d0≤G.ff L hs (X i)) (hn:∀j,η*nn (X j)≤ nn (X i)) :
  Sb (fun Y=>fam G L hs C0 k N q η T (Y 0) (Y 1) (Y 2)) X ((zlo C0 hs k d0^6*G.bn N^2/3*κ2*G.U-10^5*kl G k Mq T*G.U*eta_t G q η T)/N1 X) (1/10^6):=by
 have fs:=F.fs h; have U0:=U_pos G
 by_cases hc:∀i,G.core L hs C0 (X i)
 ·obtain⟨i,hi⟩:=F.core_first h hc
  refine(F.drift h (Real.exp_pos _).le (fun _=>F.spread_w3 ng hc) _ ⟨i,hi⟩).mono (div_le_div_of_nonneg_right ?_ (N1_pos fs.n0).le) le_rfl
  have:=mul_le_mul_of_nonneg_right hco U0.le; linarith
 have ce0:0<ce C0 hs:=by unfold ce; have:=sg_pos (C0+hs+1); linarith
 have zi:zlo C0 hs k d0≤G.ze L hs C0 k (X i):=by
  have f0:0<G.ff L hs (X i):=d0p.trans_le hi
  unfold Geo.ze; rw[if_pos f0]; unfold Geo.zz zlo
  have y:ce C0 hs≤ pz (G.yy L hs C0 (X i)):=by
   refine le_trans ?_ (le_max_left _ _)
   have:=bulk (G:=G) (L:=L) (hs:=hs) (C0:=C0) (t:=Hf L G.θ (X i)) (abs_le.2 ⟨by have:=(Om_lo (h i).1.le).1; have:=F.W.toSml.hs1; linarith,hh i⟩)
   unfold Geo.yy Yo; linarith
  gcongr
 have zm0:0<zlo C0 hs k d0:=by unfold zlo; positivity
 refine(F.drift h le_rfl (fun a=>absurd a hc) _ ⟨i,F.first h hh zm0 zi hn⟩).mono (le_of_eq ?_) le_rfl
 ring
end FV
end
section
namespace FV
variable{X:Cf} {i:Fin 3}
lemma HasGL.eg {f:Cf→ℝ} {X g g':Cf} {l:ℝ} (h:HasGL f X g l) (e:g=g'):HasGL f X g' l:=e ▸ h
noncomputable def dt (a:Fin 3→ℝ) (x:Pt):ℝ:=a 0*x 0+a 1*x 1+a 2*x 2
noncomputable def dr (a:Fin 3→ℝ) (i:Fin 3):Cf:=a 0•eb (i,0)+a 1•eb (i,1)+a 2•eb (i,2)
noncomputable def su (a:Fin 3→ℝ) (x:Pt):ℝ:=dt a x*(1/Real.sqrt (nn x))
def db (a b:Fin 3→ℝ):ℝ:=a 0*b 0+a 1*b 1+a 2*b 2
lemma dr_dr (a b:Fin 3→ℝ) (i:Fin 3):ip (dr a i) (dr b i)=db a b:=by unfold dr db; simp only[ip_add_left,ip_add_right,ip_smul_left,ip_smul_right,ip_eb2,Prod.mk.injEq]; simp; ring
lemma dr_er (a:Fin 3→ℝ) (X:Cf) (i:Fin 3):ip (dr a i) (er X i)=dt a (X i):=by unfold dr dt er; simp only[ip_add_left,ip_add_right,ip_smul_left,ip_smul_right,ip_eb2,Prod.mk.injEq]; simp; ring
lemma dt_GL (a:Fin 3→ℝ) (i:Fin 3) (X:Cf):HasGL (fun Y=>dt a (Y i)) X (dr a i) 0:=by
 have:=(((HasGL.coord i 0 X).cmul (a 0)).add ((HasGL.coord i 1 X).cmul (a 1))).add ((HasGL.coord i 2 X).cmul (a 2))
 exact this.el (by ring)
noncomputable def gs' (a:Fin 3→ℝ) (X:Cf) (i:Fin 3):Cf:=(1/Real.sqrt (nn (X i)))•dr a i+(-(su a (X i)*(nn (X i))⁻¹))•er X i
lemma isq_GL (h:0<nn (X i)):HasGL (fun Y=>1/Real.sqrt (nn (Y i))) X ((-(1/Real.sqrt (nn (X i))*(nn (X i))⁻¹))•er X i) 0:=by
 have hh:=((hl_GL h).cmul (-1)).exp
 have e:∀ᶠ Y in nhds X,Real.exp (-1*(1/2*Real.log (nn (Y i))))=1/Real.sqrt (nn (Y i)):=by
  filter_upwards[(nn_GL i X).cd.continuousAt.eventually (lt_mem_nhds h)] with Y hY
  rw[neg_one_mul,Real.exp_neg,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hY,one_div]; congr 2; ring
 have e0:=e.self_of_nhds
 have H:=hh.congr e
 rw[e0] at H
 refine(H.el (l':=0) ?_).eg ?_
 ·rw[ip_ss,ip_ss,er_ip,if_pos rfl]; field_simp; ring
 ·rw[smul_smul,smul_smul]; congr 1; ring
lemma su_GL (a:Fin 3→ℝ) (h:0<nn (X i)):HasGL (fun Y=>su a (Y i)) X (gs' a X i) (-(su a (X i)/nn (X i))):=by
 have H:=(dt_GL a i X).mul (isq_GL h)
 refine(H.el ?_).eg ?_
 ·rw[ip_smul_right,dr_er]; unfold su; ring
 ·unfold gs' su; rw[smul_smul]; module
lemma gs_er (a:Fin 3→ℝ) (h:0<nn (X i)):ip (gs' a X i) (er X i)=0:=by unfold gs'; rw[ip_add_left,ip_smul_left,ip_smul_left,dr_er,er_ip,if_pos rfl]; unfold su; field_simp; ring
lemma gs_gs (a b:Fin 3→ℝ) (h:0<nn (X i)):ip (gs' a X i) (gs' b X i)=(db a b-su a (X i)*su b (X i))/nn (X i):=by
 have e:gs' b X i=(1/Real.sqrt (nn (X i)))•dr b i+(-(su b (X i)*(nn (X i))⁻¹))•er X i:=rfl
 rw[e]
 rw[ip_add_right,ip_smul_right,ip_smul_right,gs_er a h,mul_zero,add_zero]
 unfold gs'; rw[ip_add_left,ip_smul_left,ip_smul_left,dr_dr,ip_comm,dr_er]
 have s:(1/Real.sqrt (nn (X i)))^2=(nn (X i))⁻¹:=by rw[div_pow,one_pow,Real.sq_sqrt h.le,one_div]
 have:dt b (X i)*(1/Real.sqrt (nn (X i)))=su b (X i):=rfl
 linear_combination (db a b)*s-(nn (X i))⁻¹*su a (X i)*this
lemma gs_slot (a:Fin 3→ℝ) {k:Fin 3} (hk:k≠i):gs' a X i k=0:=by unfold gs' dr eb; simp[Pi.single_eq_of_ne hk,er_slot X i hk]
end FV
end
section
namespace FV
variable{X:Cf} {i:Fin 3} {ν:ℝ}
noncomputable def a1:Fin 3→ℝ:=![7/25,0,24/25]
noncomputable def a2:Fin 3→ℝ:=![-(7/25),0,24/25]
def e2:Fin 3→ℝ:=![0,0,1]
lemma db_a:db a1 a1=1∧db a2 a2=1∧db e2 e2=1:=by unfold db a1 a2 e2; simp; norm_num
noncomputable def be (ν:ℝ) (x:Pt):ℝ:=Real.exp (-(ν*su a1 x))+Real.exp (-(ν*su a2 x))
lemma be_pos (ν x):0<be ν x:=by unfold be; positivity
noncomputable def tz (x:Pt):ℝ:=su e2 x
lemma su_sq {a:Fin 3→ℝ} (ha:db a a=1) (h:0<nn (X i)):su a (X i)^2≤1:=by have:=gs_gs a a h; have p:=ip_self_nonneg (gs' a X i); rw[this,ha,le_div_iff₀ h] at p; nlinarith
lemma su_vals {x:Pt} (h:0<nn x):∃y,su a1 x=7/25*y+24/25*tz x∧su a2 x = -(7/25*y)+24/25*tz x∧y^2+tz x^2≤1:=by
 refine⟨x 0*(1/Real.sqrt (nn x)),by unfold tz su dt a1 e2; simp; ring,by unfold tz su dt a2 e2; simp; ring,?_⟩
 have s:(1/Real.sqrt (nn x))^2=1/nn x:=by rw[div_pow,one_pow,Real.sq_sqrt h.le]
 unfold tz su dt e2; simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,zero_mul,one_mul,zero_add]
 rw[mul_pow,mul_pow,s,←add_mul,mul_one_div,div_le_one h]; unfold nn; nlinarith[sq_nonneg (x 1)]
lemma sph_num {y t:ℝ} (h:y^2+t^2≤1) (ht:-(71/100)≤ t) (hy:0≤ y):77/1000≤1-(-(7/25*y)+24/25*t)^2:=by
 have t1:t≤1:=by nlinarith[sq_nonneg y]
 have y1:y≤1:=by nlinarith[sq_nonneg t]
 have a:-(7/25*y)+24/25*t≤24/25:=by linarith
 have b:-(24/25)≤-(7/25*y)+24/25*t:=by
  rcases le_or_gt y (99/100) with h1 | h1
  ·linarith
  ·have:-(15/100)≤ t:=by nlinarith
   linarith
 nlinarith
lemma two_num {V1 V2 Gv:Cf} {E1 E2 S1 S2 n P R Λ:ℝ} (p1:0<E1) (p2:0<E2) (n0:0<n) (ν0:0≤ν) (g1:ip V1 V1=(1-S1^2)/n) (g2:ip V2 V2=(1-S2^2)/n)
  (hP:P=E1*(1-S1^2)+E2*(1-S2^2)) (hR:R=E1*S1+E2*S2) (low:77/2000*(E1+E2)≤P) (up:P≤E1+E2) (r1:-(E1+E2)≤R∧R≤E1+E2)
  (hGv:Gv=E1•-ν•V1+E2•-ν•V2) (hΛ:Λ=E1*(-ν * -(S1/n)+1/2*ip (-ν•V1) (-ν•V1))+E2*(-ν * -(S2/n)+1/2*ip (-ν•V2) (-ν•V2))) :
  ip ((E1+E2)⁻¹•Gv) ((E1+E2)⁻¹•Gv)≤(2*((E1+E2)⁻¹*Λ+1/2 * -((E1+E2)^2)⁻¹*ip Gv Gv)+ip ((E1+E2)⁻¹•Gv) ((E1+E2)⁻¹•Gv))+2*ν/n ∧
  (38/1000*ν^2-2*ν)/n≤2*((E1+E2)⁻¹*Λ+1/2 * -((E1+E2)^2)⁻¹*ip Gv Gv)+ip ((E1+E2)⁻¹•Gv) ((E1+E2)⁻¹•Gv) ∧
  2*((E1+E2)⁻¹*Λ+1/2 * -((E1+E2)^2)⁻¹*ip Gv Gv)+ip ((E1+E2)⁻¹•Gv) ((E1+E2)⁻¹•Gv)≤(ν^2+2*ν)/n:=by
 have B1:0<E1+E2:=by linarith
 have eΛ:2*Λ=(2*ν*R+ν^2*P)/n:=by rw[hΛ,ip_ss,ip_ss,g1,g2,hR,hP]; field_simp; ring
 have cG:ip Gv Gv≤(E1+E2)*(ν^2*P/n):=by
  have c:=ip_self_nonneg (V1+(-1:ℝ)•V2)
  rw[ip_add_self,ip_ss,ip_smul_right] at c
  rw[hGv,ip_add_self,smul_smul,smul_smul,ip_ss,ip_ss,ip_smul_left,ip_smul_right]
  have x:(E1+E2)*(ν^2*P/n)=(E1+E2)*ν^2*(E1*ip V1 V1+E2*ip V2 V2):=by rw[g1,g2,hP]; ring
  have:=mul_nonneg (mul_nonneg (mul_nonneg p1.le p2.le) (sq_nonneg ν)) c
  rw[x]; nlinarith
 have Q:2*(((E1+E2))⁻¹*Λ+1/2 * -((E1+E2)^2)⁻¹*ip Gv Gv)+ip (((E1+E2))⁻¹•Gv) (((E1+E2))⁻¹•Gv)=(2*ν*R+ν^2*P)/(n*(E1+E2)):=by
  rw[ip_ss,inv_pow]
  have:(2*ν*R+ν^2*P)/(n*(E1+E2))=(E1+E2)⁻¹*(2*Λ):=by rw[eΛ]; field_simp
  rw[this]; ring
 have nB:0<n*(E1+E2):=by positivity
 rw[Q]
 refine⟨?_,?_,?_⟩
 ·rw[ip_ss,inv_pow]
  have a:=mul_le_mul_of_nonneg_left cG (show 0≤((E1+E2)^2)⁻¹ by positivity)
  refine a.trans ?_
  have x1:((E1+E2)^2)⁻¹*((E1+E2)*(ν^2*P/n))=ν^2*P/(n*(E1+E2)):=by field_simp
  have x2:2*ν/n=2*ν*(E1+E2)/(n*(E1+E2)):=by field_simp
  rw[x1,x2,←add_div]; refine div_le_div_of_nonneg_right ?_ nB.le
  have:=mul_le_mul_of_nonneg_left r1.1 (show 0≤2*ν by positivity); linarith
 ·rw[div_le_div_iff₀ n0 nB]
  have a:=mul_le_mul_of_nonneg_left r1.1 (show 0≤2*ν by positivity)
  have b:=mul_le_mul_of_nonneg_left low (sq_nonneg ν)
  have c:0≤ν^2*(E1+E2):=by positivity
  have:(38/1000*ν^2-2*ν)*(E1+E2)≤2*ν*R+ν^2*P:=by linarith
  have:=mul_le_mul_of_nonneg_left this n0.le; linarith
 ·rw[div_le_div_iff₀ nB n0]
  have a:=mul_le_mul_of_nonneg_left r1.2 (show 0≤2*ν by positivity)
  have b:=mul_le_mul_of_nonneg_left up (sq_nonneg ν)
  have:2*ν*R+ν^2*P≤(ν^2+2*ν)*(E1+E2):=by linarith
  have:=mul_le_mul_of_nonneg_left this n0.le; linarith
lemma be_GL (n0:0<nn (X i)) (ν0:0≤ν) (ht:-(71/100)≤ tz (X i)):∃g l,HasGL (fun Y=>Real.log (be ν (Y i))) X g l∧Sl X i g∧ip g g≤(2*l+ip g g)+2*ν/nn (X i) ∧
  (38/1000*ν^2-2*ν)/nn (X i)≤2*l+ip g g∧2*l+ip g g≤(ν^2+2*ν)/nn (X i):=by
 have E:=fun a=>((su_GL a n0).cmul (-ν)).exp
 have H:=((E a1).add (E a2))
 have e:(fun Y:Cf=>Real.exp (-ν*su a1 (Y i))+Real.exp (-ν*su a2 (Y i)))=fun Y=>be ν (Y i):=by funext Y; unfold be; rw[neg_mul,neg_mul]
 rw[e] at H
 obtain⟨y,s1,s2,hy⟩:=su_vals n0
 have q1:=su_sq db_a.1 n0; have q2:=su_sq db_a.2.1 n0
 have g1:=gs_gs a1 a1 n0; have g2:=gs_gs a2 a2 n0
 rw[db_a.1] at g1; rw[db_a.2.1] at g2
 have B0:=be_pos ν (X i)
 set S1:=su a1 (X i) with hS1
 set S2:=su a2 (X i) with hS2
 set E1:=Real.exp (-ν*S1) with hE1
 set E2:=Real.exp (-ν*S2) with hE2
 have p1:0<E1:=Real.exp_pos _
 have p2:0<E2:=Real.exp_pos _
 have hb:be ν (X i)=E1+E2:=by rw[←congrFun e X]
 have L:=H.rf log_Rf B0
 set n:=nn (X i) with hn
 set V1:=gs' a1 X i
 set V2:=gs' a2 X i
 set P:=E1*(1-S1^2)+E2*(1-S2^2) with hP
 set R:=E1*S1+E2*S2 with hR
 have low:77/2000*(E1+E2)≤P:=by
  rcases le_total 0 y with h | h
  ·have:=sph_num hy ht h
   rw[←s2] at this
   have w:E1≤E2:=by rw[hE1,hE2,Real.exp_le_exp,s1,s2]; nlinarith
   have:=mul_le_mul_of_nonneg_left this p2.le
   have:=mul_nonneg p1.le (sub_nonneg.2 q1)
   rw[hP]; nlinarith
  ·have:=sph_num (y:=-y) (by rw[neg_sq]; exact hy) ht (by linarith)
   rw[show -(7/25 * -y)+24/25*tz (X i)=S1 by rw[s1]; ring] at this
   have w:E2≤E1:=by rw[hE1,hE2,Real.exp_le_exp,s1,s2]; nlinarith
   have:=mul_le_mul_of_nonneg_left this p1.le
   have:=mul_nonneg p2.le (sub_nonneg.2 q2)
   rw[hP]; nlinarith
 have up:P≤E1+E2:=by have:=mul_nonneg p1.le (sq_nonneg S1); have:=mul_nonneg p2.le (sq_nonneg S2); rw[hP]; linarith
 have R1:|R|≤E1+E2:=by
  have a:=abs_le_one_iff_mul_self_le_one.2 (by rw[←pow_two]; exact q1:S1*S1≤1); have b:=abs_le_one_iff_mul_self_le_one.2 (by rw[←pow_two]; exact q2:S2*S2≤1)
  rw[abs_le] at a b ⊢; constructor<;>(rw[hR]; nlinarith)
 refine⟨_,_,L,?_,?_⟩
 ·refine Sl.smul (Sl.add (Sl.smul (Sl.smul ⟨fun k hk=>gs_slot _ hk,gs_er _ n0⟩ _) _) (Sl.smul (Sl.smul ⟨fun k hk=>gs_slot _ hk,gs_er _ n0⟩ _) _)) _
 ·rw[hb]; exact two_num p1 p2 n0 ν0 (by rw[g1,pow_two]) (by rw[g2,pow_two]) hP hR low up (abs_le.1 R1) rfl rfl
end FV
end
section
namespace FV
variable{X:Cf} {i:Fin 3} {ν t0:ℝ} {m:ℕ}
noncomputable def ba (ν:ℝ) (x:Pt):ℝ:=be ν x*(1/(2*Real.exp ν))
noncomputable def za (ν t0:ℝ) (m:ℕ) (x:Pt):ℝ:=(pz (tz x-t0)^3*(1/8))^m*ba ν x
def acore (ν t0:ℝ) (m:ℕ) (x:Pt):Prop:=0<tz x-t0∧ν^2*(tz x-t0)^2≤1000*(3*m)^2
lemma air_num {V W:Cf} {na n ν κ p Q l' lu:ℝ} (n0:0<n) (hna:2400*κ≤ na) (hκ:1≤κ) (hν:2400*κ+200*na≤ν) (hQ:Q=2*l'+ip W W) (q1:ip W W≤Q+2*ν/n)
  (q2:(38/1000*ν^2-2*ν)/n≤Q) (q3:Q≤(ν^2+2*ν)/n) (hlu:-(na/n)-ip V V/(2*na)≤ lu) :
  (2≤ p→ p≤6→-(1*(ν^2/(100*κ))*n⁻¹)≤ p*(lu+l')+7/16*(p^2*ip (V+W) (V+W))) ∧
  (ip V V*n≤1/1000*ν^2→κ*(ν^2/(100*κ))*n⁻¹≤2*(lu+l')+7/16*(2^2*ip (V+W) (V+W))) ∧
  κ*(ν^2/(100*κ))*n⁻¹≤ l'+7/16*ip W W:=by
 have na0:0<na:=by linarith
 have ν0:0<ν:=by linarith
 obtain⟨m,hm⟩:∃m,m=n⁻¹:=⟨_,rfl⟩
 have m0:0< m:=by rw[hm]; positivity
 have nm:n*m=1:=by rw[hm]; exact mul_inv_cancel₀ n0.ne'
 simp only[div_eq_mul_inv _ n,←hm] at *
 obtain⟨A,hA⟩:∃A,A=ip V V:=⟨_,rfl⟩
 obtain⟨B,hB⟩:∃B,B=ip W W:=⟨_,rfl⟩
 obtain⟨M,hM⟩:∃M,M=ip V W:=⟨_,rfl⟩
 have A0:0≤A:=by rw[hA]; exact ip_self_nonneg _
 have B0:0≤B:=by rw[hB]; exact ip_self_nonneg _
 have gg:ip (V+W) (V+W)=A+2*M+B:=by rw[ip_add_self,hA,hB,hM]
 have c1:0≤4*A+4*M+B:=by have:=ip_self_nonneg ((2:ℝ)•V+W); rw[ip_add_self,ip_ss,ip_smul_left,←hA,←hB,←hM] at this; linarith
 have c2:0≤A+4*M+4*B:=by have:=ip_self_nonneg (V+(2:ℝ)•W); rw[ip_add_self,ip_ss,ip_smul_right,←hA,←hB,←hM] at this; linarith
 have c3:0≤49/9*A+14/3*M+B:=by have:=ip_self_nonneg ((7/3:ℝ)•V+W); rw[ip_add_self,ip_ss,ip_smul_left,←hA,←hB,←hM] at this; linarith
 have G0:0≤A+2*M+B:=by rw[←gg]; exact ip_self_nonneg _
 rw[gg]; rw[←hA] at hlu ⊢; rw[←hB] at hQ q1 ⊢
 have e1:κ*(ν^2/(100*κ))=ν^2/100:=by field_simp
 have mν:0< m*ν:=by positivity
 have mna:0< m*na:=by positivity
 have big:2400*κ*ν+200*na*ν≤ν^2:=by have:=mul_le_mul_of_nonneg_right hν ν0.le; linarith
 have big':200*na*2400≤ν^2:=by have:=mul_le_mul (show 200*na≤ν by linarith) (show 2400≤ν by linarith) (by norm_num) ν0.le; linarith
 have νk:2400*ν≤ν^2:=by have:=mul_le_mul_of_nonneg_right (show 2400≤ν by linarith) ν0.le; linarith
 have A1:A/(2*na)≤A/4800:=div_le_div_of_nonneg_left A0 (by norm_num) (by linarith)
 refine⟨fun p2 p6=>?_,fun nc=>?_,?_⟩
 ·have t1:6*ν+6*na≤1/2*(ν^2/(100*κ)):=by
   rw[←mul_div_assoc,le_div_iff₀ (by positivity)]
   have:(6*ν+6*na)*(100*κ)≤1200*κ*ν:=by have:=mul_le_mul_of_nonneg_right (show na≤ν by linarith) (show 0≤600*κ by linarith); linarith
   have:=mul_pos na0 ν0; linarith
  have t2:6*(ν^2+4*ν)/na≤1/2*(ν^2/(100*κ)):=by
   rw[←mul_div_assoc,div_le_div_iff₀ na0 (by positivity)]
   have x:6*(ν^2+4*ν)≤12*ν^2:=by linarith
   have y:=mul_le_mul_of_nonneg_right x (show 0≤100*κ by positivity)
   have:=mul_le_mul_of_nonneg_left hna (sq_nonneg ν); linarith
  have aA:A≤2*(A+2*M+B)+2*(ν^2+4*ν)*m:=by linarith
  have aA':3*A/na≤(A+2*M+B)+6*(ν^2+4*ν)/na*m:=by
   have:=mul_le_mul_of_nonneg_left aA (show 0≤3/na by positivity)
   have k:3/na≤1/2:=by rw[div_le_iff₀ na0]; linarith
   have:=mul_le_mul_of_nonneg_right k (show 0≤2*(A+2*M+B) by linarith)
   have e:3/na*A=3*A/na:=by ring
   have e':3/na*(2*(A+2*M+B)+2*(ν^2+4*ν)*m)=3/na*(2*(A+2*M+B))+6*(ν^2+4*ν)/na*m:=by ring
   linarith
  have q:0≤(p-2)*(A+2*M+B):=mul_nonneg (by linarith) G0
  have p4:4*(A+2*M+B)≤ p^2*(A+2*M+B):=mul_le_mul_of_nonneg_right (by have:=mul_self_le_mul_self (by norm_num) p2; linarith) G0
  have l1:-(6*na*m)-3*A/na≤ p*lu:=by
   have:=mul_le_mul_of_nonneg_left hlu (show 0≤ p by linarith)
   have h0:0≤ na*m+A/(2*na):=by positivity
   have:=mul_le_mul_of_nonneg_right p6 h0
   have e:6*(A/(2*na))=3*A/na:=by field_simp; ring
   linarith
  have l2:-(6*ν*m)≤ p*l':=by
   have h:-(ν*m)≤ l':=by linarith
   have:=mul_le_mul_of_nonneg_left h (show 0≤ p by linarith)
   have:=mul_le_mul_of_nonneg_right p6 (show 0≤ν*m by positivity)
   linarith
  have w:=mul_le_mul_of_nonneg_right (add_le_add t1 t2) m0.le
  have ex:p*(lu+l')=p*lu+p*l':=by ring
  rw[ex]
  generalize ν^2/(100*κ)=U at w ⊢
  generalize 6*(ν^2+4*ν)/na=R at w aA'
  generalize 3*A/na=S at aA' l1
  generalize p*lu=x1 at l1 ⊢
  generalize p*l'=x2 at l2 ⊢
  linarith only[w,aA',l1,l2,p4,G0]
 ·rw[e1]
  have nc':A≤1/1000*ν^2*m:=by have:=mul_le_mul_of_nonneg_right nc m0.le; rwa [mul_assoc,nm,mul_one] at this
  have big2:=mul_le_mul_of_nonneg_right (add_le_add big' νk) m0.le
  have p0:0<ν^2*m:=by positivity
  linarith
 ·rw[e1]
  have big2:=mul_le_mul_of_nonneg_right νk m0.le
  have p0:0<ν^2*m:=by positivity
  linarith
end FV
end
section
namespace FV
variable{X:Cf} {i:Fin 3} {ν t0 κ:ℝ} {m:ℕ}
lemma ba_nonneg (ν x):0≤ ba ν x:=mul_nonneg (be_pos _ _).le (by positivity)
lemma ba_le (ν0:0≤ν) (h:0<nn (X i)):ba ν (X i)≤1∧Real.exp (-(2*ν))≤ ba ν (X i):=by
 have k:∀a,db a a=1→ Real.exp (-ν)≤Real.exp (-(ν*su a (X i)))∧Real.exp (-(ν*su a (X i)))≤Real.exp ν:=fun a ha=>by
  have q:=su_sq ha h
  have:=abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by rw[←pow_two]; exact q:su a (X i)*su a (X i)≤1))
  constructor<;>rw[Real.exp_le_exp]<;>nlinarith
 obtain⟨a,b⟩:=k a1 db_a.1; obtain⟨c,d⟩:=k a2 db_a.2.1
 have e:=Real.exp_pos ν
 unfold ba be; rw[mul_one_div]
 refine⟨by rw[div_le_one (by positivity)]; linarith,?_⟩
 rw[le_div_iff₀ (by positivity)]
 have:Real.exp (-(2*ν))*(2*Real.exp ν)=2*Real.exp (-ν):=by rw[mul_left_comm,←Real.exp_add]; congr 2; ring
 rw[this]; linarith
lemma za_nonneg (x):0≤ za ν t0 m x:=mul_nonneg (pow_nonneg (mul_nonneg (pow_nonneg (pz_nonneg _) 3) (by norm_num)) _) (ba_nonneg _ _)
lemma tz_le (h:0<nn (X i)):-1≤ tz (X i)∧tz (X i)≤1:=by
 have q:=su_sq db_a.2.2 h
 exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by rw[←pow_two]; exact q:tz (X i)*tz (X i)≤1))
lemma za_le (ν0:0≤ν) (ht:-1≤ t0) (h:0<nn (X i)):za ν t0 m (X i)≤1:=by
 refine mul_le_one₀ (pow_le_one₀ (mul_nonneg (pow_nonneg (pz_nonneg _) 3) (by norm_num)) ?_) (ba_nonneg _ _) (ba_le ν0 h).1
 have:pz (tz (X i)-t0)≤2:=max_le (by linarith[(tz_le h).2]) (by norm_num)
 have:=pow_le_pow_left₀ (pz_nonneg _) this 3; linarith
lemma tz_GL (h:0<nn (X i)):HasGL (fun Y=>tz (Y i)) X (gs' e2 X i) (-(tz (X i)/nn (X i))):=su_GL e2 h
lemma ba_cd (ν0:0≤ν) (h:0<nn (X i)) (ht:-(71/100)≤ tz (X i)):ContDiffAt ℝ 2 (fun Y:Cf=>ba ν (Y i)) X:=by
 obtain⟨g,l,a,-⟩:=be_GL h ν0 ht
 exact((a.exp.congr (.of_forall fun Y=>Real.exp_log (be_pos _ _))).cd).mul contDiffAt_const
lemma za_cd (ν0:0≤ν) (h:0<nn (X i)) (ht:-(71/100)≤ tz (X i)):ContDiffAt ℝ 2 (fun Y:Cf=>za ν t0 m (Y i)) X:=by
 have u:=(tz_GL h).sub (HasGL.const t0 X)
 have u3:=u.un' (fun t=>(pz3 t).1) (fun t=>(pz3 t).2) (by have:=pz_ct; fun_prop)
 exact((u3.cd.mul contDiffAt_const).pow m).mul (ba_cd ν0 h ht)
theorem air_fx (h:∀i,0<nn (X i)) (ht:∀i,-(71/100)≤ tz (X i)) (t00:t0≤0) (t01:-1≤ t0) (hκ:1≤κ) (hna:2400*κ≤3*m) (hν:2400*κ+200*(3*m)≤ν) :
  FX X (fun i Y=>za ν t0 m (Y i)) (fun i Y=>ba ν (Y i)) (fun _ _=>1) (fun _=>1) (ν^2/(100*κ)) 1 κ κ 0 (fun i=>acore ν t0 m (X i)):=by
 have m0:(0:ℝ)<3*m:=by linarith
 have ν0:0<ν:=by linarith
 have L:∀i,∃g l,HasGL (fun Y:Cf=>Real.log (be ν (Y i))) X g l∧Sl X i g∧ip g g≤(2*l+ip g g)+2*ν/nn (X i) ∧
  (38/1000*ν^2-2*ν)/nn (X i)≤2*l+ip g g∧2*l+ip g g≤(ν^2+2*ν)/nn (X i):=fun i=>be_GL (h i) ν0.le (ht i)
 have lb:∀(i:Fin 3) (Y:Cf),Real.log (ba ν (Y i))=Real.log (be ν (Y i))+Real.log (1/(2*Real.exp ν)):=fun i Y=>Real.log_mul (be_pos _ _).ne' (by positivity)
 refine⟨h,fun i Y=>za_nonneg _,fun i=>za_le ν0.le t01 (h i),fun i=>za_cd ν0.le (h i) (ht i),fun i Y=>ba_nonneg _ _,fun i=>(ba_le ν0.le (h i)).1,fun i=>ba_cd ν0.le (h i) (ht i),fun i hz=>?_,fun i _=>?_,
  fun _ _=>one_pos,fun _ _=>le_rfl,fun _=>one_pos,fun _=>le_rfl,fun i=>?_,?_,fun i _ _=>?_,fun _=>?_⟩
 ·obtain⟨g,l,a,b,c,d,e⟩:=L i
  have n0:=h i
  have u0:0<tz (X i)-t0:=by
   by_contra hc; push Not at hc
   have hz:0<za ν t0 m (X i):=hz
   unfold za at hz; rw[show pz (tz (X i)-t0)=0 from max_eq_right hc] at hz
   rw[zero_pow (by norm_num),zero_mul,zero_pow (by rintro rfl; norm_num at m0),zero_mul] at hz; exact lt_irrefl _ hz
  have u:=(tz_GL n0).sub (HasGL.const t0 X)
  have lu:=(u.rf log_Rf u0).cmul (3*m)
  have H:=(lu.add a).add (HasGL.const (m*Real.log (1/8)+Real.log (1/(2*Real.exp ν))) X)
  have ev:∀ᶠ Y in nhds X,0<tz (Y i)-t0:=u.cd.continuousAt.eventually (lt_mem_nhds u0)
  have H:=H.congr (f':=fun Y=>Real.log (za ν t0 m (Y i))) (ev.mono fun Y hY=>by
   show _=Real.log ((pz (tz (Y i)-t0)^3*(1/8))^m*ba ν (Y i))
   rw[show pz (tz (Y i)-t0)=tz (Y i)-t0 from max_eq_left hY.le,Real.log_mul (pow_pos (mul_pos (pow_pos hY 3) (by norm_num)) m).ne' (show ba ν (Y i)≠0 from(mul_pos (be_pos _ _) (by positivity)).ne'),lb,Real.log_pow,Real.log_mul (pow_pos hY 3).ne' (by norm_num),Real.log_pow]
   push_cast; ring)
  rw[sub_zero,add_zero,sub_zero,add_zero] at H
  have sT:Sl X i (gs' e2 X i):=⟨fun k hk=>gs_slot _ hk,gs_er _ n0⟩
  have N:=fun p=>air_num (p:=p) (V:=(3*(m:ℝ))•(tz (X i)-t0)⁻¹•gs' e2 X i) n0 hna hκ hν rfl c d e
   (lu:=3*m*((tz (X i)-t0)⁻¹ * -(tz (X i)/nn (X i))+1/2 * -((tz (X i)-t0)^2)⁻¹*ip (gs' e2 X i) (gs' e2 X i))) (by
    rw[ip_ss,ip_ss]
    have w:(tz (X i)-t0)⁻¹*tz (X i)≤1:=by rw[inv_mul_le_iff₀ u0]; linarith
    have:=mul_le_mul_of_nonneg_left w (show 0≤3*m/nn (X i) by positivity)
    have e:(3*(m:ℝ))^2*(((tz (X i)-t0)⁻¹)^2*ip (gs' e2 X i) (gs' e2 X i))/(2*(3*m))=3*m*(1/2*((tz (X i)-t0)^2)⁻¹*ip (gs' e2 X i) (gs' e2 X i)):=by have:=u0.ne'; field_simp
    rw[e]
    have e':3*m*((tz (X i)-t0)⁻¹ * -(tz (X i)/nn (X i))) = -(3*m/nn (X i)*((tz (X i)-t0)⁻¹*tz (X i))):=by ring
    rw[mul_add,e']; linarith)
  refine⟨_,_,H,(Sl.smul (Sl.smul sT _) _).add b,fun p p2 p6=>(N p).1 p2 p6,fun nc=>(N 2).2.1 ?_⟩
  have nc:¬ (0<tz (X i)-t0∧ν^2*(tz (X i)-t0)^2≤1000*(3*m)^2):=nc
  have nc:=lt_of_not_ge fun q=>nc ⟨u0,q⟩
  rw[ip_ss,ip_ss,gs_gs _ _ n0,db_a.2.2]
  have e1:(3*(m:ℝ))^2*(((tz (X i)-t0)⁻¹)^2*((1-su e2 (X i)*su e2 (X i))/nn (X i)))*nn (X i)=(3*(m:ℝ))^2*(1-su e2 (X i)*su e2 (X i))/(tz (X i)-t0)^2:=by have:=u0.ne'; field_simp
  rw[e1,div_le_iff₀ (by positivity)]
  have:=mul_nonneg (sq_nonneg (3*(m:ℝ))) (mul_self_nonneg (su e2 (X i)))
  linarith
 ·obtain⟨g,l,a,b,c,d,e⟩:=L i
  have k:0≤3*(m:ℝ)/nn (X i):=div_nonneg m0.le (h i).le
  have N:=air_num (p:=2) (V:=0) (lu:=0) (h i) hna hκ hν rfl c d e (by rw[ip_zero_left,zero_div,sub_zero]; linarith)
  have H:=((a.add (HasGL.const (Real.log (1/(2*Real.exp ν))) X)).el (add_zero _)).eg (add_zero _)
  exact⟨g,l,H.congr (.of_forall fun Y=>(lb i Y).symm),b,N.2.2⟩
 ·exact(((za_cd ν0.le (h _) (ht _)).pow 3).mul ((za_cd ν0.le (h _) (ht _)).pow 3)).mul contDiffAt_const
 ·exact((((za_cd ν0.le (h _) (ht _)).pow 2).mul ((za_cd ν0.le (h _) (ht _)).pow 2)).mul ((za_cd ν0.le (h _) (ht _)).pow 2)).mul contDiffAt_const
 ·exact⟨0,0,by simpa using HasGL.const (Real.log 1) X,by simp[ip_zero_left],by simp⟩
 ·exact⟨0,0,by simpa using HasGL.const (Real.log 1) X,by simp[ip_zero_left],by simp⟩
end FV
end
section
namespace FV
variable{X:Cf} {i:Fin 3} {ν t0 ε:ℝ} {m:ℕ}
lemma Sb.comb16 {u v:Fin 3→ Cf→ℝ} {w:Cf→ℝ} {a b:Fin 3→ℝ} {c:ℝ} (hu:∀i,Sb (u i) X (a i) (1/64)) (hv:∀i,Sb (v i) X (b i) (1/64)) (hw:Sb w X c (1/64)) :
  Sb (fun Y=>∑i,u i Y+16 *∑i,v i Y+16^2*w Y) X (∑i,a i+16 *∑i,b i+16^2*c) (1/10^6):=by
 have s:∀{u:Fin 3→ Cf→ℝ} {a:Fin 3→ℝ},(∀i,Sb (u i) X (a i) (1/64))→ Sb (fun Y=>∑i,u i Y) X (∑i,a i) (1/256):=fun h=>by
  simp only[Fin.sum_univ_three]
  refine(((h 0).add (h 1) (by norm_num)).add ((h 2).mono le_rfl (η':=1/64/2) (by norm_num)) (by norm_num)).mono le_rfl (by norm_num)
 have A:=(s hu).mono le_rfl (η':=1/256/16) (by norm_num)
 have B:=(s hv).cmul (c:=16) (by norm_num)
 have C:=hw.cmul (c:=16^2) (by norm_num)
 exact(((A.add B (by norm_num)).mono le_rfl (η':=1/10^5) (by norm_num)).add (C.mono le_rfl (η':=1/10^5) (by norm_num)) (by norm_num)).mono le_rfl (by norm_num)
noncomputable def fair (ν t0:ℝ) (m:ℕ) (ε:ℝ) (x y w:Pt):ℝ:=tt (za ν t0 m) (ba ν) (h1 ε) (h2 ε) (h3 ε) 16 x y w
structure Ai (ν t0:ℝ) (m:ℕ) (ε:ℝ):Prop where
 e0:0<ε
 e1:ε≤1/36
 t00:t0≤0
 t01:-1≤ t0
 hm:2400*(128/ε)≤3*m
 hν:2400*(128/ε)+200*(3*m)≤ν
variable(P:Ai ν t0 m ε)
include P
lemma Ai.ν0:0<ν∧(1:ℝ)≤ m:=by
 have:=P.hm; have:=P.hν; have e:=P.e0
 have:128≤128/ε:=by rw[le_div_iff₀ e]; have:=P.e1; nlinarith
 constructor<;>linarith
lemma Ai.gen (h:∀i,0<nn (X i)) (ht:∀i,-(71/100)≤ tz (X i)) (gn:ℝ) (hg:∃i,gn/N1 X≤Ta (fun i Y=>za ν t0 m (Y i)) (fun i Y=>ba ν (Y i)) ε i X*(ν^2/200*((nn (X (i+1)))⁻¹+(nn (X (i+2)))⁻¹))) :
  Sb (fun Y=>fair ν t0 m ε (Y 0) (Y 1) (Y 2)) X ((gn-3*ν^2)/N1 X) (1/10^6)∧((∃i,¬ acore ν t0 m (X i))→ Sb (fun Y=>fair ν t0 m ε (Y 0) (Y 1) (Y 2)) X (gn/N1 X) (1/10^6)):=by
 have e0:=P.e0; have e1:=P.e1
 obtain⟨ν0,m1⟩:=P.ν0
 obtain⟨κ,hκ⟩:∃κ,κ=128/ε:=⟨_,rfl⟩
 have k1:128≤κ:=by rw[hκ,le_div_iff₀ e0]; nlinarith
 have ke:κ*ε=128:=by rw[hκ]; field_simp
 have F:=air_fx (κ:=κ) (ν:=ν) h ht P.t00 P.t01 (by linarith) (by rw[hκ]; exact P.hm) (by rw[hκ]; exact P.hν)
 obtain⟨U,hU⟩:∃U,U=ν^2/(100*κ):=⟨_,rfl⟩
 have kU:κ*U=ν^2/100:=by rw[hU]; field_simp
 have νk:2400*κ≤ν:=by have:=P.hν; rw[←hκ] at this; linarith
 have U4:400≤U:=by rw[hU,le_div_iff₀ (by positivity)]; nlinarith
 rw[←hU] at F
 have N0:=N1_pos h
 have r1:=fun i=>F.t1 e0 e1 U4 zero_le_one (by rw[ke]; norm_num) i
 have r2:=fun i=>F.t2 (ε:=ε/8) (by positivity) (by linarith) (by linarith) le_rfl zero_le_one (by linarith) i
 have r3:=F.t3 (ε:=ε/64) (by positivity) (by linarith) (by linarith) le_rfl zero_le_one (by linarith)
 have K:κ*U/2=ν^2/200:=by rw[kU]; ring
 rw[K] at r1 r2
 have sa:∀i,0≤Ta (fun i Y=>za ν t0 m (Y i)) (fun i Y=>ba ν (Y i)) ε i X*(ν^2/200*((nn (X (i+1)))⁻¹+(nn (X (i+2)))⁻¹)):=fun i=>by
  have:=inv_pos.2 (h (i+1)); have:=inv_pos.2 (h (i+2))
  refine mul_nonneg ?_ (by positivity)
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (za_nonneg _) _) (ba_nonneg _ _)) (ba_nonneg _ _)) (cut_nonneg _ _ _)
 have sb:∀i,0≤Tb (fun i Y=>za ν t0 m (Y i)) (fun i Y=>ba ν (Y i)) (fun _ _=>1) (ε/8) i X*(ν^2/200*(nn (X i))⁻¹):=fun i=>by
  have:=inv_pos.2 (h i)
  refine mul_nonneg ?_ (by positivity)
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (za_nonneg _) _) (pow_nonneg (za_nonneg _) _)) zero_le_one) (ba_nonneg _ _)) (cut_nonneg _ _ _)
 have sg:gn/N1 X≤∑i,Ta (fun i Y=>za ν t0 m (Y i)) (fun i Y=>ba ν (Y i)) ε i X*(ν^2/200*((nn (X (i+1)))⁻¹+(nn (X (i+2)))⁻¹)):=by obtain⟨i,hi⟩:=hg; exact hi.trans (Finset.single_le_sum (fun i _=>sa i) (Finset.mem_univ i))
 have sb':=Finset.sum_nonneg fun i (_:i∈Finset.univ)=>sb i
 have ev:(fun Y=>_)=fun Y:Cf=>fair ν t0 m ε (Y 0) (Y 1) (Y 2):=funext fun Y=>(tt_eq (za ν t0 m) (ba ν) ε 16 Y).symm
 refine⟨?_,fun hc=>?_⟩
 ·have R:=Sb.comb16 r1 r2 r3.1
  rw[ev] at R
  refine R.mono ?_ le_rfl
  have T1:Tc (fun i Y=>za ν t0 m (Y i)) (fun _=>1) (ε/64) X≤1:=by
   have r:=fun i=>pow_le_one₀ (n:=2) (F.z0 i X) (F.z1 i)
   exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (r 0) (pow_nonneg (F.z0 _ _) _) (r 1)) (pow_nonneg (F.z0 _ _) _) (r 2)) zero_le_one le_rfl) (cut_nonneg _ _ _) (cut_le F.n0 m3_01 (by positivity))
  have q:0≤(1+1)*U/(ε/64*N1 X):=by positivity
  have:=mul_le_mul_of_nonneg_right T1 q
  have e:16^2*((1+1)*U/(ε/64*N1 X))=256/100*ν^2/N1 X:=by
   have:U/ε=ν^2/12800:=by rw[hU,hκ]; field_simp; norm_num
   have e3:16^2*((1+1)*U/(ε/64*N1 X))=32768*(U/ε)/N1 X:=by field_simp; norm_num
   rw[e3,this]; ring
  have w:256/100*ν^2/N1 X≤3*ν^2/N1 X:=div_le_div_of_nonneg_right (by nlinarith[sq_nonneg ν]) N0.le
  rw[sub_div]; linarith
 ·have R:=Sb.comb16 r1 r2 (r3.2 hc)
  rw[ev] at R
  refine R.mono ?_ le_rfl
  linarith
theorem Ai.d0 (h:∀i,0<nn (X i)) (ht:∀i,-(71/100)≤ tz (X i)):Sb (fun Y=>fair ν t0 m ε (Y 0) (Y 1) (Y 2)) X (-(3*ν^2)/N1 X) (1/10^6) ∧
  ((∃i,¬ acore ν t0 m (X i))→ Sb (fun Y=>fair ν t0 m ε (Y 0) (Y 1) (Y 2)) X 0 (1/10^6)):=by
 have:=P.gen h ht 0 ⟨0,?_⟩
 ·rwa [zero_div,zero_sub] at this
 ·have:=inv_pos.2 (h (0+1)); have:=inv_pos.2 (h (0+2))
  rw[zero_div]; refine mul_nonneg ?_ (by positivity)
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (za_nonneg _) _) (ba_nonneg _ _)) (ba_nonneg _ _)) (cut_nonneg _ _ _)
noncomputable def gA (ν u:ℝ) (m:ℕ):ℝ:=((u^3*(1/8))^m*Real.exp (-(2*ν)))^6*Real.exp (-(2*ν))^2*(1/8)*(ν^2/100)
theorem Ai.d1 (h:∀i,0<nn (X i)) (ht:∀i,-(71/100)≤ tz (X i)) {u:ℝ} (u0:0<u) (hu:u≤ tz (X i)-t0) (hc:¬ acore ν t0 m (X i)) (hn:2*ε*N1 X≤ nn (X i)) :
  Sb (fun Y=>fair ν t0 m ε (Y 0) (Y 1) (Y 2)) X (gA ν u m/N1 X) (1/10^6):=by
 refine(P.gen h ht _ ⟨i,?_⟩).2 ⟨i,hc⟩
 have ν0:=P.ν0.1; have e0:=P.e0
 have N0:=N1_pos h
 have E0:=Real.exp_pos (-(2*ν))
 have zi:(u^3*(1/8))^m*Real.exp (-(2*ν))≤ za ν t0 m (X i):=by
  have:u≤ pz (tz (X i)-t0):=hu.trans (le_max_left _ _)
  have:=(ba_le ν0.le (h i)).2
  have pp:=pz_nonneg (tz (X i)-t0)
  unfold za; gcongr
 have b1:=(ba_le ν0.le (h (i+1))).2; have b2:=(ba_le ν0.le (h (i+2))).2
 have nP:Pm (m1 i) X=(nn (X i))⁻¹:=by obtain⟨n1,n2,-⟩:=ne12 i; unfold Pm; rw[cyc i]; simp[m1,Pi.single_apply,n1,n2]
 have c:1/8≤ cut ε (m1 i) X:=by
  have:ε*(Pm (m1 i) X*N1 X)≤1/2:=by rw[nP,←mul_assoc,mul_comm ε,mul_assoc,inv_mul_le_iff₀ (h i)]; linarith
  have:=pc_half this
  exact this
 have low:((u^3*(1/8))^m*Real.exp (-(2*ν)))^6*Real.exp (-(2*ν))*Real.exp (-(2*ν))*(1/8)≤Ta (fun i Y=>za ν t0 m (Y i)) (fun i Y=>ba ν (Y i)) ε i X:=by
  have q0:0≤ ba ν (X (i+1)):=ba_nonneg _ _
  have q1:0≤ ba ν (X (i+2)):=ba_nonneg _ _
  have q2:0≤ za ν t0 m (X i):=za_nonneg _
  unfold Ta; show _≤ za ν t0 m (X i)^6*ba ν (X (i+1))*ba ν (X (i+2))*cut ε (m1 i) X
  gcongr
 have iv:∀j,1/N1 X≤(nn (X j))⁻¹:=fun j=>by rw[one_div]; exact inv_anti₀ (h _) (Finset.single_le_sum (f:=fun i=>nn (X i)) (fun j _=>(h j).le) (Finset.mem_univ _))
 have:ν^2/100*(1/N1 X)≤ν^2/200*((nn (X (i+1)))⁻¹+(nn (X (i+2)))⁻¹):=by have:=mul_le_mul_of_nonneg_left (add_le_add (iv (i+1)) (iv (i+2))) (show 0≤ν^2/200 by positivity); linarith
 refine le_trans (le_of_eq ?_) (mul_le_mul low this (by positivity) (le_trans (by positivity) low))
 unfold gA; ring
end FV
end
section
namespace FV
variable{X:Cf} {i:Fin 3} {t0:ℝ}
noncomputable def ua (t0:ℝ) (x:Pt):ℝ:=pz (tz x-t0)
noncomputable def R2 (Y:Cf):ℝ:=∑i,nn (Y i)^2
noncomputable def As (t0:ℝ) (Y:Cf):ℝ:=(∑i,nn (Y i)*ua t0 (Y i)^3)*(1/Real.sqrt (R2 Y))
lemma sl_GL (h:0<nn (X i)):HasGL (fun Y=>nn (Y i)*ua t0 (Y i)^3) X ((2*ua t0 (X i)^3)•er X i+(3*nn (X i)*ua t0 (X i)^2)•gs' e2 X i)
  (3*ua t0 (X i)^3-3*ua t0 (X i)^2*tz (X i)+3*ua t0 (X i)*(1-tz (X i)^2)):=by
 have u:=(tz_GL h).sub (HasGL.const t0 X)
 have u3:=u.un' (fun t=>(pz3 t).1) (fun t=>(pz3 t).2) (by have:=pz_ct; fun_prop)
 have H:=(nn_GL i X).mul u3
 refine(H.el ?_).eg ?_
 ·simp only[sub_zero]; rw[ip_smul_left,ip_smul_right,ip_comm (er X i) (gs' e2 X i),gs_er _ h,gs_gs _ _ h,db_a.2.2]
  unfold ua tz; field_simp; ring
 ·unfold ua; simp only[sub_zero]; rw[smul_smul,smul_smul,add_comm]; congr 2<;>ring
lemma R2_GL (X:Cf):HasGL R2 X (∑i,(4*nn (X i))•er X i) (10*N1 X):=by
 have h:∀i,HasGL (fun Y=>nn (Y i)^2) X ((4*nn (X i))•er X i) (10*nn (X i)):=fun i=>by
  refine(((nn_GL i X).un' (φ:=fun t=>t^2) (φ1:=fun t=>2*t) (φ2:=fun _=>2) (fun t=>by simpa using hasDerivAt_pow 2 t) (fun t=>by simpa using(hasDerivAt_id t).const_mul 2) continuous_const).el ?_).eg ?_
  ·rw[ip_ss,er_ip,if_pos rfl]; ring
  ·rw[smul_smul]; congr 1; ring
 have:=HasGL.sum Finset.univ fun i _=>h i
 unfold N1 R2; rw[Finset.mul_sum]; exact this
lemma ip_s3 (v:Fin 3→ Cf):ip (∑i,v i) (∑i,v i)≤3 *∑i,ip (v i) (v i):=by
 simp only[Fin.sum_univ_three]
 have a:=ip_self_nonneg (v 0+(-1:ℝ)•v 1); have b:=ip_self_nonneg (v 0+(-1:ℝ)•v 2); have c:=ip_self_nonneg (v 1+(-1:ℝ)•v 2)
 rw[ip_add_self,ip_ss,ip_smul_right] at a b c
 rw[ip_add_self,ip_add_self,ip_add_left]; linarith
lemma as_num {n p t:Fin 3→ℝ} {N R s M W τ:ℝ} (n0:∀i,0<n i) (p0:∀i,0≤ p i) (p2:∀i,p i≤2) (ht:∀i,t i^2≤1) (hp:∀i,p i^3-p i^2*t i=τ*p i^2) (τ0:0≤τ)
  (hN:N =∑i,n i) (hR:R =∑i,n i^2) (s0:0<s) (hs:s^2*R=1) (hM:M =∑i,n i*p i^3) (hW:W =∑i,p i^2) :
  (∑i,(3*τ*p i^2-54*(n i/N)*p i^3))/N≤M*(-(s/(2*R))*(10*N)+1/2*(3*s/(4*R^2)) *∑i,16*n i^3)+s *∑i,(3*p i^3-3*p i^2*t i+3*p i*(1-t i^2))-4*s/R *∑i,p i^3*n i^2 ∧
  M^2≤16*N^2*W∧1/N≤ s∧s≤2/N∧N^2≤3*R∧∑i,n i^3≤N*R:=by
 have N0:0<N:=by rw[hN]; exact Finset.sum_pos (fun i _=>n0 i) Finset.univ_nonempty
 have R0:0<R:=by rw[hR]; exact Finset.sum_pos (fun i _=>pow_pos (n0 i) 2) Finset.univ_nonempty
 have nN:∀i,n i≤N:=fun i=>by rw[hN]; exact Finset.single_le_sum (fun j _=>(n0 j).le) (Finset.mem_univ i)
 have R3:N^2≤3*R:=by
  rw[hN,hR]; simp only[Fin.sum_univ_three]
  linarith[sq_nonneg (n 0-n 1),sq_nonneg (n 0-n 2),sq_nonneg (n 1-n 2)]
 have R1:R≤N^2:=by
  have a:=mul_pos (n0 0) (n0 1); have b:=mul_pos (n0 0) (n0 2); have c:=mul_pos (n0 1) (n0 2)
  rw[hN,hR]; simp only[Fin.sum_univ_three]; linarith
 have sN1:1≤ s*N:=by
  have:=mul_le_mul_of_nonneg_left R1 (sq_nonneg s); rw[hs] at this
  exact(one_le_sq_iff₀ (by positivity)).1 (by rw[mul_pow]; exact this)
 have sN2:s*N≤2:=by
  have:=mul_le_mul_of_nonneg_left R3 (sq_nonneg s)
  refine le_of_sq_le_sq ?_ (by norm_num); rw[mul_pow]; linarith
 have cube:∑i,n i^3≤N*R:=by
  rw[hR,Finset.mul_sum]; refine Finset.sum_le_sum fun i _=>?_
  have:=mul_le_mul_of_nonneg_right (nN i) (sq_nonneg (n i)); linarith
 have p3:∀i,0≤ p i^3:=fun i=>pow_nonneg (p0 i) 3
 have M0:0≤M:=by rw[hM]; exact Finset.sum_nonneg fun i _=>mul_nonneg (n0 i).le (p3 i)
 refine⟨?_,?_,by rw[div_le_iff₀ N0]; exact sN1,by rw[le_div_iff₀ N0]; exact sN2,R3,cube⟩
 ·have a1:0≤1/2*(3*s/(4*R^2)) *∑i,16*n i^3:=mul_nonneg (by positivity) (Finset.sum_nonneg fun i _=>by have:=n0 i; positivity)
  have a2:s/(2*R)*(10*N)≤15*(s/N):=by
   have:s/(2*R)*(10*N)=5*s*N/R:=by field_simp; ring
   rw[this,←mul_div_assoc,div_le_div_iff₀ R0 N0]
   have:=mul_le_mul_of_nonneg_left R3 s0.le; linarith
  have a3:4*s/R *∑i,p i^3*n i^2≤12*(s/N)*M:=by
   have k:4*s/R≤12*(s/N)/N:=by
    rw[←mul_div_assoc,div_div,div_le_div_iff₀ R0 (by positivity)]
    have:=mul_le_mul_of_nonneg_left R3 s0.le; linarith
   have k2:∑i,p i^3*n i^2≤N*M:=by
    rw[hM,Finset.mul_sum]; refine Finset.sum_le_sum fun i _=>?_
    have:=mul_le_mul_of_nonneg_right (nN i) (mul_nonneg (n0 i).le (p3 i)); linarith
   refine(mul_le_mul k k2 (Finset.sum_nonneg fun i _=>mul_nonneg (p3 i) (sq_nonneg _)) (by positivity)).trans (le_of_eq ?_)
   field_simp
  have a4:3*τ*W≤∑i,(3*p i^3-3*p i^2*t i+3*p i*(1-t i^2)):=by
   rw[hW,Finset.mul_sum]; refine Finset.sum_le_sum fun i _=>?_
   have:=hp i; have:=mul_nonneg (p0 i) (sub_nonneg.2 (ht i)); linarith
  have W0:0≤W:=by rw[hW]; exact Finset.sum_nonneg fun i _=>sq_nonneg _
  have e:(∑i,(3*τ*p i^2-54*(n i/N)*p i^3))/N=3*τ*W*(1/N)-54*(M/N)*(1/N):=by rw[hW,hM]; simp only[Fin.sum_univ_three]; ring
  rw[e]
  have b1:1/N≤ s:=by rw[div_le_iff₀ N0]; exact sN1
  have b2:s≤2*(1/N):=by rw[mul_one_div,le_div_iff₀ N0]; exact sN2
  have c1:=mul_le_mul_of_nonneg_left b1 (show 0≤3*τ*W by positivity)
  have c2:=mul_le_mul_of_nonneg_left a4 s0.le
  have c3:=mul_le_mul_of_nonneg_left a2 M0
  have c4:=mul_nonneg M0 a1
  have c5:=mul_le_mul_of_nonneg_left b2 (show 0≤27*(M/N) by positivity)
  have e2:27*(M/N)*s=M*(15*(s/N))+12*(s/N)*M:=by ring
  linarith
 ·have:M≤4 *∑i,n i*p i:=by
   rw[hM,Finset.mul_sum]; refine Finset.sum_le_sum fun i _=>?_
   have q:=pow_le_pow_left₀ (p0 i) (p2 i) 2
   have:=mul_le_mul_of_nonneg_left q (mul_nonneg (n0 i).le (p0 i)); linarith
  have cs:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ n p
  rw[←hR,←hW] at cs
  have:=pow_le_pow_left₀ M0 this 2
  have W0:0≤W:=by rw[hW]; exact Finset.sum_nonneg fun i _=>sq_nonneg _
  have:=mul_le_mul_of_nonneg_right R1 W0
  linarith
theorem As_drift (h:∀i,0<nn (X i)) (t0n:t0≤0) (t01:-1≤ t0) :
  Sb (As t0) X ((∑i,(2*(-t0)*ua t0 (X i)^2-54*(nn (X i)/N1 X)*ua t0 (X i)^3))/N1 X) (-t0/3000):=by
 have N0:=N1_pos h
 have R0:0<R2 X:=Finset.sum_pos (fun i _=>pow_pos (h i) 2) Finset.univ_nonempty
 have HM:=HasGL.sum Finset.univ fun i _=>sl_GL (t0:=t0) (h i)
 have HS:=(R2_GL X).rf isq_Rf R0
 have H:=HM.mul HS
 set V:Fin 3→ Cf:=fun i=>(2*ua t0 (X i)^3)•er X i+(3*nn (X i)*ua t0 (X i)^2)•gs' e2 X i with hV
 set M:=∑i,nn (X i)*ua t0 (X i)^3 with hM
 have sq0:=Real.sqrt_pos.2 R0
 obtain⟨s,hs⟩:∃s,s=1/Real.sqrt (R2 X):=⟨_,rfl⟩
 have s0:0<s:=by rw[hs]; positivity
 have s2:s^2*R2 X=1:=by rw[hs,div_pow,one_pow,Real.sq_sqrt R0.le]; field_simp
 have d1:-(1/(2*(R2 X*Real.sqrt (R2 X)))) = -(s/(2*R2 X)):=by rw[hs]; field_simp
 have d2:3/(4*(R2 X^2*Real.sqrt (R2 X)))=3*s/(4*R2 X^2):=by rw[hs]; field_simp
 have gG:ip (∑i,(4*nn (X i))•er X i) (∑i,(4*nn (X i))•er X i) =∑i,16*nn (X i)^3:=by rw[er_comb]; exact Finset.sum_congr rfl fun i _=>by ring
 have cr:ip (∑i,V i) (∑i,(4*nn (X i))•er X i)=8 *∑i,ua t0 (X i)^3*nn (X i)^2:=by
  rw[ip_sum_left,Finset.mul_sum]; refine Finset.sum_congr rfl fun i _=>?_
  have sT:Sl X i (gs' e2 X i):=⟨fun k hk=>gs_slot _ hk,gs_er _ (h i)⟩
  show ip ((2*ua t0 (X i)^3)•er X i+(3*nn (X i)*ua t0 (X i)^2)•gs' e2 X i) _=_
  rw[ip_add_left,ip_smul_left,ip_smul_left,sT.er,ip_sum_right,Finset.sum_eq_single i]
  ·rw[ip_smul_right,er_ip,if_pos rfl]; ring
  ·intro j _ hj; rw[ip_smul_right,er_ip,if_neg hj.symm,mul_zero]
  ·simp
 rw[d1,d2,gG,←hs] at H
 have p0:∀i,0≤ ua t0 (X i):=fun i=>pz_nonneg _
 have p2:∀i,ua t0 (X i)≤2:=fun i=>max_le (by linarith[(tz_le (h i)).2]) (by norm_num)
 have tt1:∀i,tz (X i)^2≤1:=fun i=>su_sq db_a.2.2 (h i)
 have hp:∀i,ua t0 (X i)^3-ua t0 (X i)^2*tz (X i)=(-t0)*ua t0 (X i)^2:=fun i=>by
  unfold ua; rcases le_total (tz (X i)-t0) 0 with c | c
  ·rw[show pz (tz (X i)-t0)=0 from max_eq_right c]; ring
  ·rw[show pz (tz (X i)-t0)=tz (X i)-t0 from max_eq_left c]; ring
 obtain⟨W,hW⟩:∃W,W =∑i,ua t0 (X i)^2:=⟨_,rfl⟩
 obtain⟨b1,b2,b3,b4,b5,b6⟩:=as_num (N:=N1 X) (R:=R2 X) h p0 p2 tt1 hp (by linarith) rfl rfl s0 s2 hM hW
 have W0:0≤W:=by rw[hW]; exact Finset.sum_nonneg fun i _=>sq_nonneg _
 refine⟨_,_,H,?_⟩
 rw[ip_smul_right,cr]
 have gM:ip (∑i,V i) (∑i,V i)≤300*N1 X*W:=by
  refine(ip_s3 V).trans ?_
  have:∀i,ip (V i) (V i)≤100*(N1 X*ua t0 (X i)^2):=fun i=>by
   show ip ((2*ua t0 (X i)^3)•er X i+(3*nn (X i)*ua t0 (X i)^2)•gs' e2 X i) ((2*ua t0 (X i)^3)•er X i+(3*nn (X i)*ua t0 (X i)^2)•gs' e2 X i)≤_
   rw[ip_add_self,ip_ss,ip_ss,ip_smul_left,ip_smul_right,ip_comm (er X i) (gs' e2 X i),gs_er _ (h i),er_ip,if_pos rfl,gs_gs _ _ (h i),db_a.2.2]
   have n0:=h i
   have nN:nn (X i)≤N1 X:=Finset.single_le_sum (f:=fun i=>nn (X i)) (fun j _=>(h j).le) (Finset.mem_univ i)
   have q:=pow_le_pow_left₀ (p0 i) (p2 i) 2
   have q4:=pow_le_pow_left₀ (p0 i) (p2 i) 4
   have x1:(2*ua t0 (X i)^3)^2*nn (X i)=4*nn (X i)*ua t0 (X i)^2*ua t0 (X i)^4:=by ring
   have x2:(3*nn (X i)*ua t0 (X i)^2)^2*((1-su e2 (X i)*su e2 (X i))/nn (X i))=9*nn (X i)*ua t0 (X i)^2*ua t0 (X i)^2*(1-su e2 (X i)*su e2 (X i)):=by field_simp; ring
   have y0:0≤ nn (X i)*ua t0 (X i)^2:=by positivity
   have k1:=mul_le_mul_of_nonneg_left q4 y0
   have k2:=mul_le_mul_of_nonneg_left q y0
   have k3:0≤ nn (X i)*ua t0 (X i)^2*ua t0 (X i)^2*(su e2 (X i)*su e2 (X i)):=mul_nonneg (by positivity) (mul_self_nonneg _)
   have k4:=mul_le_mul_of_nonneg_right nN (sq_nonneg (ua t0 (X i)))
   rw[x1,x2]; linarith
  have:=Finset.sum_le_sum fun i (_:i∈Finset.univ)=>this i
  rw[←Finset.mul_sum,←Finset.mul_sum,←hW] at this; linarith
 have G0:=ip_self_nonneg (∑i,V i)
 have s3:s^2≤3/N1 X^2:=by rw[le_div_iff₀ (by positivity)]; have:=mul_le_mul_of_nonneg_left b5 (sq_nonneg s); linarith
 have S3:0≤∑i,16*nn (X i)^3:=Finset.sum_nonneg fun i _=>by have:=h i; positivity
 have gg:ip (M•(-(s/(2*R2 X)))•∑i,(4*nn (X i))•er X i+s•∑i,V i) (M•(-(s/(2*R2 X)))•∑i,(4*nn (X i))•er X i+s•∑i,V i)≤3000*(W/N1 X):=by
  refine(ip_two _ _).trans ?_
  rw[ip_ss,ip_ss,ip_ss,gG]
  have c1:s^2*ip (∑i,V i) (∑i,V i)≤900*(W/N1 X):=by refine(mul_le_mul s3 gM G0 (by positivity)).trans (le_of_eq ?_); field_simp; ring
  have c2:(-(s/(2*R2 X)))^2 *∑i,16*nn (X i)^3≤36/N1 X^3:=by
   rw[←Finset.mul_sum]
   have e:(-(s/(2*R2 X)))^2*(16 *∑i,nn (X i)^3)=4*(s^2/R2 X^2) *∑i,nn (X i)^3:=by field_simp; ring
   rw[e]
   have:4*(s^2/R2 X^2) *∑i,nn (X i)^3≤4*(s^2/R2 X^2)*(N1 X*R2 X):=mul_le_mul_of_nonneg_left b6 (by positivity)
   refine this.trans ?_
   have e':4*(s^2/R2 X^2)*(N1 X*R2 X)=4*N1 X/R2 X^2:=by
    have:s^2=1/R2 X:=by rw[eq_div_iff R0.ne']; exact s2
    rw[this]; field_simp
   rw[e',div_le_div_iff₀ (by positivity) (by positivity)]
   have:=pow_le_pow_left₀ (by positivity) b5 2; have:=mul_le_mul_of_nonneg_left this (show 0≤4 by norm_num)
   linarith
  have c3:M^2*((-(s/(2*R2 X)))^2 *∑i,16*nn (X i)^3)≤576*(W/N1 X):=by refine(mul_le_mul b2 c2 (mul_nonneg (sq_nonneg _) S3) (by positivity)).trans (le_of_eq ?_); field_simp; ring
  have:0≤W/N1 X:=by positivity
  linarith
 have key:=mul_le_mul_of_nonneg_left gg (show 0≤-t0/3000 by linarith)
 have e1:(∑i,(3*(-t0)*ua t0 (X i)^2-54*(nn (X i)/N1 X)*ua t0 (X i)^3))/N1 X=(∑i,(2*(-t0)*ua t0 (X i)^2-54*(nn (X i)/N1 X)*ua t0 (X i)^3))/N1 X+(-t0)*(W/N1 X):=by rw[hW]; simp only[Fin.sum_univ_three]; ring
 rw[e1] at b1
 have e2:-(s/(2*R2 X))*(8 *∑i,ua t0 (X i)^3*nn (X i)^2) = -(4*s/R2 X *∑i,ua t0 (X i)^3*nn (X i)^2):=by ring
 rw[e2]; linarith
end FV
end
section
namespace FV
variable{ε δ:ℝ} {G:Geo ε δ} {L hs:ℝ} {X:Cf} {i:Fin 3}
noncomputable def pa (y:ℝ):ℝ:=y*(1/Real.sqrt (1+y^2))
lemma pa_d (y:ℝ):HasDerivAt pa (1/Real.sqrt (1+y^2)*(1/(1+y^2))) y:=by
 have q:0<1+y^2:=by positivity
 have s:=Real.sqrt_pos.2 q
 have sq:=Real.sq_sqrt q.le
 have h:=((((hasDerivAt_pow 2 y).const_add 1).sqrt q.ne').inv s.ne')
 have h:=(hasDerivAt_id y).mul h
 refine(h.congr_of_eventuallyEq (.of_forall fun t=>by simp[pa])).congr_deriv ?_
 simp only[id,Pi.inv_apply]
 field_simp
 rw[sq]; ring
lemma pa_d01 (y:ℝ):0<1/Real.sqrt (1+y^2)*(1/(1+y^2))∧1/Real.sqrt (1+y^2)*(1/(1+y^2))≤1:=by
 have q:1≤1+y^2:=by linarith[sq_nonneg y]
 have s:1≤Real.sqrt (1+y^2):=Real.one_le_sqrt.2 q
 refine⟨by positivity,mul_le_one₀ ?_ (by positivity) ?_⟩<;>rw[div_le_one (by positivity)]<;>assumption
lemma pa_mono:StrictMono pa:=strictMono_of_deriv_pos fun y=>by rw[(pa_d y).deriv]; exact(pa_d01 y).1
lemma pa_up {a b:ℝ} (h:a≤ b):pa b-pa a≤ b-a:=by
 have:=Convex.image_sub_le_mul_sub_of_deriv_le (convex_univ) (f:=pa) (C:=1) (fun y _=>(pa_d y).continuousAt.continuousWithinAt) (fun y _=>(pa_d y).differentiableAt.differentiableWithinAt) (fun y _=>by rw[(pa_d y).deriv]; exact(pa_d01 y).2) a trivial b trivial h
 linarith
lemma pa_low {a b:ℝ} (h:a≤ b) (ha:-(1/2)≤ a) (hb:b≤1/2):1/2*(b-a)≤ pa b-pa a:=by
 refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (-(1/2):ℝ) (1/2)) (f:=pa) (fun y _=>(pa_d y).continuousAt.continuousWithinAt) (fun y _=>(pa_d y).differentiableAt.differentiableWithinAt) (fun y hy=>?_) a ⟨ha,h.trans hb⟩ b ⟨ha.trans h,hb⟩ h
 rw[(pa_d y).deriv]
 have hy:=interior_subset hy
 have y2:y^2≤1/4:=by have:=hy.1; have:=hy.2; nlinarith
 have s:Real.sqrt (1+y^2)≤5/4:=by rw[show(5/4:ℝ)=Real.sqrt ((5/4)^2) from(Real.sqrt_sq (by norm_num)).symm]; exact Real.sqrt_le_sqrt (by linarith)
 have q:0<1+y^2:=by positivity
 have s0:=Real.sqrt_pos.2 q
 have a1:4/5≤1/Real.sqrt (1+y^2):=by rw[le_div_iff₀ s0]; linarith
 have a2:4/5≤1/(1+y^2):=by rw[le_div_iff₀ q]; linarith
 have:=mul_le_mul a1 a2 (by norm_num) (by positivity); linarith
lemma pa_zero:pa 0=0:=by simp[pa]
lemma tz_pa (hz:zc (X i)≠0) (hθ:0<G.θ):tz (X i)=pa (G.θ*Hf L G.θ (X i)-L):=by
 have n0:=nq_pos hz
 have s0:=Real.sqrt_pos.2 n0
 have e:G.θ*Hf L G.θ (X i)-L=X i 2*(1/Real.sqrt (nq (X i))):=by unfold Hf; field_simp; ring
 rw[e]; unfold pa tz su dt e2
 have e1:1+(X i 2*(1/Real.sqrt (nq (X i))))^2=nn (X i)/nq (X i):=by rw[mul_pow,div_pow,one_pow,Real.sq_sqrt n0.le]; unfold nn; field_simp; unfold nq; ring
 have:nn (X i)=nq (X i)+(X i 2)^2:=by unfold nn nq; ring
 have n1:0<nn (X i):=by rw[this]; positivity
 rw[e1,Real.sqrt_div n1.le]
 have:=Real.sqrt_pos.2 n1
 simp; field_simp
noncomputable def tau (G:Geo ε δ) (L hs:ℝ):ℝ:=pa (-(L/2)+G.θ*hs/2)
variable(S:Sml G L hs)
include S
lemma Sml.y0:-(1/4)≤-(L/2)∧-(L/2)+G.θ*hs/2≤-(11/24*L)∧G.θ*(L/(2*G.θ))=L/2∧0<G.θ*hs∧-(L/2)+G.θ*hs≤0:=by
 have:=S.th; have:=S.L1; have:=S.L0; have:=S.hs1; have t:=G.hθ
 exact⟨by linarith,by linarith,by field_simp,by positivity,by linarith⟩
lemma tau_bd:tau G L hs≤-(L/5)∧-(1/4)≤ tau G L hs:=by
 obtain⟨a,b,-,d,-⟩:=S.y0
 have L0:=S.L0
 have h1:=pa_low (a:=-(L/2)+G.θ*hs/2) (b:=0) (by linarith) (by linarith) (by norm_num)
 have h2:=pa_up (a:=-(L/2)+G.θ*hs/2) (b:=0) (by linarith)
 rw[pa_zero] at h1 h2; unfold tau; constructor<;>linarith
lemma tz_axis (h:In G L hs (X i)) (hz:zc (X i)=0):tz (X i)=1:=by
 have x2:=h.2 hz
 have n:nq (X i)=0:=by rw[←zc_norm,hz]; simp
 have e:nn (X i)=(X i 2)^2:=by unfold nq at n; unfold nn; rw[n,zero_add]
 unfold tz su dt e2; rw[e,Real.sqrt_sq x2.le]; simp; field_simp
lemma tz_ge (h:In G L hs (X i)):-(71/100)≤ tz (X i):=by
 by_cases hz:zc (X i)=0
 ·rw[tz_axis S h hz]; norm_num
 ·rw[tz_pa (L:=L) hz G.hθ]
  obtain⟨a,b,c,d,-⟩:=S.y0
  have h1:=mul_le_mul_of_nonneg_left (Om_lo h.1.le).1 G.hθ.le
  rw[mul_sub,mul_neg,c] at h1
  have:=G.th1; have:=G.d1
  have:=pa_mono.monotone (show -1≤G.θ*Hf L G.θ (X i)-L by linarith)
  refine le_trans ?_ this
  unfold pa; rw[show(1:ℝ)+(-1)^2=2 by norm_num,neg_one_mul,neg_le_neg_iff,div_le_iff₀ (by positivity)]
  have:(1.41:ℝ)≤Real.sqrt 2:=Real.le_sqrt_of_sq_le (by norm_num)
  linarith
lemma tz_above (h:In G L hs (X i)) (hh:L/(2*G.θ)+hs≤Hf L G.θ (X i)):G.θ*hs/4≤ tz (X i)-tau G L hs:=by
 obtain⟨a,b,c,d,e⟩:=S.y0
 by_cases hz:zc (X i)=0
 ·rw[tz_axis S h hz]; have:=(tau_bd S).1; have:=S.L0; linarith
 ·rw[tz_pa (L:=L) hz G.hθ]
  have h1:=mul_le_mul_of_nonneg_left hh G.hθ.le
  rw[mul_add,c] at h1
  have h2:=pa_mono.monotone (show -(L/2)+G.θ*hs≤G.θ*Hf L G.θ (X i)-L by linarith)
  have h3:=pa_low (a:=-(L/2)+G.θ*hs/2) (b:=-(L/2)+G.θ*hs) (by linarith) (by linarith) (by linarith)
  unfold tau; linarith
lemma tz_below (hz:zc (X i)≠0) (hh:Hf L G.θ (X i)≤L/(2*G.θ)+hs):tz (X i)-tau G L hs≤G.θ*hs/2:=by
 obtain⟨a,b,c,d,e⟩:=S.y0
 rw[tz_pa (L:=L) hz G.hθ]
 have h1:=mul_le_mul_of_nonneg_left hh G.hθ.le
 rw[mul_add,c] at h1
 have h2:=pa_mono.monotone (show G.θ*Hf L G.θ (X i)-L≤-(L/2)+G.θ*hs by linarith)
 have h3:=pa_up (a:=-(L/2)+G.θ*hs/2) (b:=-(L/2)+G.θ*hs) (by linarith)
 unfold tau; linarith
lemma tz_pos (hz:zc (X i)≠0) (h:0<tz (X i)-tau G L hs):L/(2*G.θ)+hs/2<Hf L G.θ (X i):=by
 obtain⟨a,b,c,d,e⟩:=S.y0
 rw[tz_pa (L:=L) hz G.hθ] at h
 have:=pa_mono.lt_iff_lt.1 (sub_pos.1 (by unfold tau at h; exact h))
 have t:=G.hθ
 by_contra hc; push Not at hc
 have h1:=mul_le_mul_of_nonneg_left hc t.le
 rw[mul_add,c] at h1; linarith
lemma Om_mid (hh:L/(2*G.θ)+hs/2≤Hf L G.θ (X i)):G.a^2/96≤G.Om L hs (X i):=by
 have a0:=G.ha; have hs1:=S.hs1; have hs0:0<hs:=by linarith
 have H0:=S.H0.1
 rcases le_or_gt (L/(2*G.θ)+hs) (Hf L G.θ (X i)) with h | h
 ·rw[Om_far hs0 S.L0 h]; have:0<G.a^2:=by positivity
  linarith
 ·have hz:=S.zc (x:=X i) (by linarith)
  obtain⟨lam,w,l0,e,A,-⟩:=dil_at G hz
  have cH:ContinuousAt (fun Y:Cf=>Hf L G.θ (lam•Y i)) (lam⁻¹•X):=by
   obtain⟨g,H,-⟩:=Hf_GL (L:=L) (X:=lam•(lam⁻¹•X)) (i:=i) G.hθ (by rw[show(lam•(lam⁻¹•X)) i=lam•(lam⁻¹•X) i from rfl,e]; exact hz)
   exact H.dil.cd.continuousAt
  obtain⟨p0,h0,ev⟩:=Om_ev hs0 A cH
  have v:=ev.self_of_nhds
  simp only[e] at v
  rw[v,show pz (-(L/(2*G.θ))-Hf L G.θ (X i))=0 from max_eq_right (by linarith)]
  have dd0:0≤G.dd w (X i) p0:=d2_nonneg _ _ _ _ _
  have r:G.rad (G.pm w p0) (Hf L G.θ (X i))^2≤(G.a/10^5)^2:=pow_le_pow_left₀ (G.rad_pos _ _).le (G.rad_bd _ _).1 2
  have rise:G.a^2/64≤G.a^2/(8*hs^3)*pz (Hf L G.θ (X i)-L/(2*G.θ))^3:=by
   have:hs/2≤ pz (Hf L G.θ (X i)-L/(2*G.θ)):=le_trans (by linarith) (le_max_left _ _)
   have:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) this 3) (show 0≤G.a^2/(8*hs^3) by positivity)
   refine le_trans (le_of_eq ?_) this; field_simp; norm_num
  have k:kb G.a (G.dd w (X i) p0+G.kk L hs (G.pm w p0) (Hf L G.θ (X i)))≤1/2:=by
   have a2:0<G.a^2:=by positivity
   have l:G.a^2/65≤G.dd w (X i) p0+G.kk L hs (G.pm w p0) (Hf L G.θ (X i)):=by unfold Geo.kk; linarith
   have:pz (1-16/G.a^2*(G.dd w (X i) p0+G.kk L hs (G.pm w p0) (Hf L G.θ (X i))))≤49/65:=by
    refine max_le ?_ (by norm_num)
    have:=mul_le_mul_of_nonneg_left l (show 0≤16/G.a^2 by positivity)
    have e:16/G.a^2*(G.a^2/65)=16/65:=by field_simp
    linarith
   have:=pow_le_pow_left₀ (pz_nonneg _) this 3
   unfold kb; linarith
  have:=mul_le_mul_of_nonneg_left k (show 0≤G.a^2/48 by positivity)
  linarith
noncomputable def Geo.fm (G:Geo ε δ):ℝ:=G.cw*(Real.exp (G.m0*(G.a^2/96))-1)
omit S in
lemma fm_pos (G:Geo ε δ):0<G.fm:=by have:=G.m0_pos; have:=G.ha; exact mul_pos G.cw_pos (sub_pos.2 (Real.one_lt_exp_iff.2 (by positivity)))
lemma ff_mid (hh:L/(2*G.θ)+hs/2≤Hf L G.θ (X i)):G.fm≤G.ff L hs (X i):=by
 have:=G.m0_pos; have:=G.cw_pos; have:=Om_mid S hh
 unfold Geo.fm Geo.ff; gcongr
end FV
end
section
namespace FV
variable{ε δ:ℝ} {G:Geo ε δ} {L hs C0:ℝ} {k N q m:ℕ} {η T Mq κ2 κs d0 cp e g1 g2:ℝ} {X:Cf} {i:Fin 3}
noncomputable def hret (G:Geo ε δ) (L hs C0:ℝ) (k N q m:ℕ) (η T cp e g1 g2:ℝ) (Y:Cf):ℝ:=
 fam G L hs C0 k N q η T (Y 0) (Y 1) (Y 2)+g1*fair (cp/G.θ) (tau G L hs) m e (Y 0) (Y 1) (Y 2)+g2*As (tau G L hs) Y
noncomputable def cF (G:Geo ε δ) (hs C0:ℝ) (k N:ℕ) (κ2 d0:ℝ):ℝ:=zlo C0 hs k d0^6*G.bn N^2/3*κ2
noncomputable def err (G:Geo ε δ) (k q:ℕ) (η T Mq:ℝ):ℝ:=10^5*kl G k Mq T*G.U*eta_t G q η T
noncomputable def gAi (G:Geo ε δ) (cp hs:ℝ) (m:ℕ):ℝ:=gA (cp/G.θ) (G.θ*hs/4) m
structure Re (G:Geo ε δ) (L hs C0:ℝ) (k N q m:ℕ) (η T Mq κ2 d0 cp e g1 g2:ℝ):Prop where
 F:Fo G L hs C0 k N q η T Mq κ2
 A:Ai (cp/G.θ) (tau G L hs) m e
 cp0:0<cp
 cp1:cp≤1
 hsm:400*m≤ cp*hs
 thL:G.θ*hs≤L/100
 eL:e≤L/1100
 d0p:0<d0
 d0f:d0<G.fm/2
 ηd:η^2≤12*d0
 g10:0<g1
 g11:g1≤1
 g1F:6*g1≤ cF G hs C0 k N κ2 d0
 g20:0<g2
 g21:g2≤1
 g2A:864*g2≤ g1*gAi G cp hs m
noncomputable def gr (G:Geo ε δ) (L hs C0:ℝ) (k N m:ℕ) (κ2 d0 cp g1 g2:ℝ):ℝ:=
 min (cF G hs C0 k N κ2 d0*G.U/2) (min (g1*gAi G cp hs m/2) (g2*(L/5)*(G.θ*hs/4)^2))
variable(R:Re G L hs C0 k N q m η T Mq κ2 d0 cp e g1 g2)
include R
lemma Re.core_low (hc:acore (cp/G.θ) (tau G L hs) m (X i)) (h:In G L hs (X i)):Hf L G.θ (X i)<L/(2*G.θ)+hs:=by
 by_contra hn; push Not at hn
 have S:=R.F.W.toSml; have t:=G.hθ
 have u:=tz_above S h hn
 obtain⟨-,c⟩:=hc
 have h1:=R.hsm
 have m1:=R.A.ν0.2
 have hs0:0<hs:=by linarith[S.hs1]
 have a:(cp*hs/4)^2≤(cp/G.θ)^2*(tz (X i)-tau G L hs)^2:=by
  rw[←mul_pow]; refine pow_le_pow_left₀ (by have:=R.cp0; positivity) ?_ 2
  have:=mul_le_mul_of_nonneg_left u (show 0≤ cp/G.θ by have:=R.cp0; positivity)
  refine le_trans (le_of_eq ?_) this; field_simp
 have b:=pow_le_pow_left₀ (by positivity) h1 2
 have:0<(m:ℝ)^2:=by positivity
 linarith
lemma Re.core_ff (hc:acore (cp/G.θ) (tau G L hs) m (X i)) (h:In G L hs (X i)):G.fm≤G.ff L hs (X i):=by
 have S:=R.F.W.toSml
 exact ff_mid S (tz_pos S (S.zc (by have:=R.core_low hc h; have:=S.hs1; linarith)) hc.1).le
lemma Re.join {a b c:ℝ}:Sb (fun Y=>fam G L hs C0 k N q η T (Y 0) (Y 1) (Y 2)) X a (1/10^6)→ Sb (fun Y=>fair (cp/G.θ) (tau G L hs) m e (Y 0) (Y 1) (Y 2)) X b (1/10^6) →
  Sb (As (tau G L hs)) X c (-tau G L hs/3000)→ Sb (hret G L hs C0 k N q m η T cp e g1 g2) X (a+g1*b+g2*c) (min (1/10^6) (L/15000)/4):=fun x y z=>by
 have S:=R.F.W.toSml; have L0:=S.L0; obtain⟨τ1,τ2⟩:=tau_bd S
 have m1:min (1/10^6) (L/15000)≤1/10^6:=min_le_left _ _
 have m2:min (1/10^6) (L/15000)≤L/15000:=min_le_right _ _
 have m0:0< min (1/10^6) (L/15000):=lt_min (by norm_num) (by positivity)
 have y':=(y.cmul R.g10).mono le_rfl (η':=min (1/10^6) (L/15000)) (by rw[le_div_iff₀ R.g10]; have:=mul_le_mul m1 R.g11 R.g10.le (by norm_num); linarith)
 have z':=(z.cmul R.g20).mono le_rfl (η':=min (1/10^6) (L/15000)/2) (by
  rw[le_div_iff₀ R.g20]; have:=mul_le_mul m2 R.g21 R.g20.le (by positivity); linarith)
 exact(((x.mono le_rfl m1).add y' m0.le).add z' (by positivity)).mono le_rfl (by linarith)
lemma Re.ex (h:∀i,In G L hs (X i)):∃r,Sb (hret G L hs C0 k N q m η T cp e g1 g2) X r (min (1/10^6) (L/15000)/4):=by
 have S:=R.F.W.toSml
 have n0:=fun i=>(h i).nn0
 obtain⟨τ1,τ2⟩:=tau_bd S
 obtain⟨a,ha⟩:=R.F.ex h
 exact⟨_,R.join ha (R.A.d0 n0 fun i=>tz_ge S (h i)).1 (As_drift n0 (t0:=tau G L hs) (by have:=S.L0; linarith) (by have:=S.L0; linarith))⟩
theorem Re.drift (h:∀i,In G L hs (X i)) (ng:¬ GP G L hs C0 κs X) (hco:cF G hs C0 k N κ2 d0+10^5*kl G k Mq T*Real.exp (-(T*(κs/G.θ)))≤ gco G k N κ2) :
  Sb (hret G L hs C0 k N q m η T cp e g1 g2) X (-(err G k q η T Mq)/N1 X) (min (1/10^6) (L/15000)/4) ∧
  ((∃i,d0<Df (fun i Y=>G.ff L hs (Y i)) i X)→ Sb (hret G L hs C0 k N q m η T cp e g1 g2) X ((gr G L hs C0 k N m κ2 d0 cp g1 g2-err G k q η T Mq)/N1 X) (min (1/10^6) (L/15000)/4)):=by
 have S:=R.F.W.toSml; have t:=G.hθ; have L0:=S.L0; have hs1:=S.hs1; have U0:=U_pos G
 have n0:=fun i=>(h i).nn0
 have N0:=N1_pos n0
 have tz:=fun i=>tz_ge S (h i)
 obtain⟨τ1,τ2⟩:=tau_bd S
 have e0:=R.A.e0
 have join:=fun{a b c:ℝ}=>R.join (X:=X) (a:=a) (b:=b) (c:=c)
 have F0:=R.F.drift0 (κs:=κs) h ng (by have:=R.g1F; have:=R.g10; linarith)
 obtain⟨A0,A1⟩:=R.A.d0 n0 tz
 have As0:=As_drift n0 (t0:=tau G L hs) (by linarith) (by linarith)
 have up0:∀i,0≤ ua (tau G L hs) (X i):=fun i=>pz_nonneg _
 have up2:∀i,ua (tau G L hs) (X i)≤2:=fun i=>max_le (by have:=(tz_le (n0 i)).2; linarith) (by norm_num)
 have nN:∀i,nn (X i)/N1 X≤1:=fun i=>by rw[div_le_one N0]; exact Finset.single_le_sum (f:=fun i=>nn (X i)) (fun j _=>(n0 j).le) (Finset.mem_univ i)
 have nN0:∀i,0≤ nn (X i)/N1 X:=fun i=>div_nonneg (n0 i).le N0.le
 have low:∀i,Hf L G.θ (X i)≤L/(2*G.θ)+hs→ 0≤2*(-tau G L hs)*ua (tau G L hs) (X i)^2-54*(nn (X i)/N1 X)*ua (tau G L hs) (X i)^3:=fun i hi=>by
  have b:=tz_below S (S.zc (by linarith)) hi
  have b':ua (tau G L hs) (X i)≤L/200:=max_le (by have:=R.thL; linarith) (by positivity)
  have x:=mul_le_mul (nN i) b' (up0 i) zero_le_one
  have y:=mul_le_mul_of_nonneg_right (show 54*(nn (X i)/N1 X*ua (tau G L hs) (X i))≤2*(-tau G L hs) by linarith) (sq_nonneg (ua (tau G L hs) (X i)))
  linarith
 have small:∀i,nn (X i)≤2*e*N1 X→ L/5*ua (tau G L hs) (X i)^2≤2*(-tau G L hs)*ua (tau G L hs) (X i)^2-54*(nn (X i)/N1 X)*ua (tau G L hs) (X i)^3:=fun i hi=>by
  have b':nn (X i)/N1 X≤2*e:=by rw[div_le_iff₀ N0]; exact hi
  have x:=mul_le_mul b' (up2 i) (up0 i) (by positivity)
  have:=R.eL
  have y:=mul_le_mul_of_nonneg_right (show 54*(nn (X i)/N1 X*ua (tau G L hs) (X i))≤2*(-tau G L hs)-L/5 by linarith) (sq_nonneg (ua (tau G L hs) (X i)))
  linarith
 have eU:(cp/G.θ)^2≤G.U:=by unfold Geo.U; rw[div_pow]; exact div_le_div_of_nonneg_right (pow_le_one₀ R.cp0.le R.cp1) (by positivity)
 have es:-(10^5*kl G k Mq T*G.U*eta_t G q η T) = -(err G k q η T Mq):=rfl
 rw[es] at F0
 have A0:Sb (fun Y=>fair (cp/G.θ) (tau G L hs) m e (Y 0) (Y 1) (Y 2)) X (-(3*G.U)/N1 X) (1/10^6):=A0.mono (div_le_div_of_nonneg_right (by linarith) N0.le) le_rfl
 have gr0:0≤ gr G L hs C0 k N m κ2 d0 cp g1 g2:=by
  have a:=R.g1F; have b:=R.g10; have c:=R.g2A; have d:=R.g20
  refine le_min ?_ (le_min ?_ (by positivity))
  ·have:0≤ cF G hs C0 k N κ2 d0:=by linarith
   positivity
  ·linarith
 by_cases air:∃l,L/(2*G.θ)+hs<Hf L G.θ (X l)
 ·
  obtain⟨l,hl⟩:=air
  have gain:Sb (hret G L hs C0 k N q m η T cp e g1 g2) X ((gr G L hs C0 k N m κ2 d0 cp g1 g2-err G k q η T Mq)/N1 X) (min (1/10^6) (L/15000)/4):=by
   by_cases big:∃l,L/(2*G.θ)+hs<Hf L G.θ (X l)∧2*e*N1 X≤ nn (X l)
   ·obtain⟨l,hl,hb⟩:=big
    have G1:=R.A.d1 n0 tz (u:=G.θ*hs/4) (by have:=S.y0.2.2.2.1; linarith) (tz_above S (h l) hl.le) (fun hc=>absurd (R.core_low hc (h l)) (not_lt.2 hl.le)) hb
    refine(join F0 G1 As0).mono ?_ le_rfl
    have a:-432≤∑i,(2*(-tau G L hs)*ua (tau G L hs) (X i)^2-54*(nn (X i)/N1 X)*ua (tau G L hs) (X i)^3):=by
     have:∀i,-(432*(nn (X i)/N1 X))≤2*(-tau G L hs)*ua (tau G L hs) (X i)^2-54*(nn (X i)/N1 X)*ua (tau G L hs) (X i)^3:=fun i=>by
      have x:=pow_le_pow_left₀ (up0 i) (up2 i) 3
      have:=mul_le_mul_of_nonneg_left x (nN0 i)
      have:0≤2*(-tau G L hs)*ua (tau G L hs) (X i)^2:=mul_nonneg (by linarith) (sq_nonneg _)
      linarith
     have:=Finset.sum_le_sum fun i (_:i∈Finset.univ)=>this i
     rw[Finset.sum_neg_distrib,←Finset.mul_sum,←Finset.sum_div] at this
     have e1:(∑i,nn (X i))/N1 X=1:=div_self N0.ne'
     rw[e1] at this; linarith
    have a':=mul_le_mul_of_nonneg_left a R.g20.le
    have g:gr G L hs C0 k N m κ2 d0 cp g1 g2≤ g1*gAi G cp hs m/2:=(min_le_right _ _).trans (min_le_left _ _)
    have:=R.g2A
    rw[mul_div_assoc',mul_div_assoc',←add_div,←add_div]
    refine div_le_div_of_nonneg_right ?_ N0.le
    show _≤-_+g1*gAi G cp hs m+_
    linarith
   ·push Not at big
    have nc:∃i,¬ acore (cp/G.θ) (tau G L hs) m (X i):=⟨l,fun hc=>absurd (R.core_low hc (h l)) (not_lt.2 hl.le)⟩
    refine(join F0 (A1 nc) As0).mono ?_ le_rfl
    have a:L/5*(G.θ*hs/4)^2≤∑i,(2*(-tau G L hs)*ua (tau G L hs) (X i)^2-54*(nn (X i)/N1 X)*ua (tau G L hs) (X i)^3):=by
     have nn':∀i∈Finset.univ,0≤2*(-tau G L hs)*ua (tau G L hs) (X i)^2-54*(nn (X i)/N1 X)*ua (tau G L hs) (X i)^3:=fun i _=>by
      rcases le_or_gt (Hf L G.θ (X i)) (L/(2*G.θ)+hs) with c | c
      ·exact low i c
      ·exact le_trans (by positivity) (small i (big i c).le)
     refine le_trans ?_ (Finset.single_le_sum nn' (Finset.mem_univ l))
     refine le_trans ?_ (small l (big l hl).le)
     have:G.θ*hs/4≤ ua (tau G L hs) (X l):=(tz_above S (h l) hl.le).trans (le_max_left _ _)
     have:=pow_le_pow_left₀ (by positivity) this 2
     exact mul_le_mul_of_nonneg_left this (by positivity)
    have a':=mul_le_mul_of_nonneg_left a R.g20.le
    have g:gr G L hs C0 k N m κ2 d0 cp g1 g2≤ g2*(L/5)*(G.θ*hs/4)^2:=(min_le_right _ _).trans (min_le_right _ _)
    rw[mul_zero,add_zero,mul_div_assoc',←add_div]
    refine div_le_div_of_nonneg_right ?_ N0.le
    linarith
  refine⟨gain.mono (div_le_div_of_nonneg_right ?_ N0.le) le_rfl,fun _=>gain⟩
  linarith
 ·push Not at air
  have As1:Sb (As (tau G L hs)) X 0 (-tau G L hs/3000):=As0.mono (div_nonneg (Finset.sum_nonneg fun i _=>low i (air i)) N0.le) le_rfl
  obtain⟨tp,-,ht⟩:=Finset.exists_max_image Finset.univ (fun i=>nn (X i)) Finset.univ_nonempty
  have ht:=fun i=>ht i (Finset.mem_univ i)
  have gain:(∃i,d0<Df (fun i Y=>G.ff L hs (Y i)) i X)→ Sb (hret G L hs C0 k N q m η T cp e g1 g2) X ((gr G L hs C0 k N m κ2 d0 cp g1 g2-err G k q η T Mq)/N1 X) (min (1/10^6) (L/15000)/4):=by
   rintro⟨i,hi⟩
   have hi:d0<G.ff L hs (X i)*qf X i:=hi
   obtain⟨f0,f1⟩:=ff_bd (h i).1.le
   obtain⟨-,q1⟩:=qf_bd n0 ht i
   have r0:0<nn (X i)/nn (X tp):=div_pos (n0 _) (n0 _)
   have r1:nn (X i)/nn (X tp)≤1:=by rw[div_le_one (n0 _)]; exact ht i
   have r2:(nn (X i)/nn (X tp))^2≤1:=pow_le_one₀ r0.le r1
   have qn:=qf_nonneg X i
   have fi:d0≤G.ff L hs (X i):=by have:=mul_le_mul_of_nonneg_left (q1.trans r2) f0; linarith
   have hη:η*nn (X tp)≤ nn (X i):=by
    have:=mul_le_mul_of_nonneg_right f1 qn
    have:η^2≤(nn (X i)/nn (X tp))^2:=by have:=R.ηd; linarith
    have:=le_of_sq_le_sq this r0.le
    rwa [le_div_iff₀ (n0 _)] at this
   have F1:=R.F.drift1 (κs:=κs) h ng hco air R.d0p fi fun j=>(mul_le_mul_of_nonneg_left (ht j) R.F.η0.le).trans hη
   refine(join F1 A0 As1).mono ?_ le_rfl
   have g:gr G L hs C0 k N m κ2 d0 cp g1 g2≤ cF G hs C0 k N κ2 d0*G.U/2:=min_le_left _ _
   have a:=mul_le_mul_of_nonneg_right R.g1F U0.le
   have e1:(zlo C0 hs k d0^6*G.bn N^2/3*κ2*G.U-10^5*kl G k Mq T*G.U*eta_t G q η T)=cF G hs C0 k N κ2 d0*G.U-err G k q η T Mq:=rfl
   rw[e1,mul_zero,add_zero,mul_div_assoc',←add_div]
   refine div_le_div_of_nonneg_right ?_ N0.le
   linarith
  refine⟨?_,gain⟩
  by_cases nc:∃i,¬ acore (cp/G.θ) (tau G L hs) m (X i)
  ·exact(join F0 (A1 nc) As1).mono (by linarith) le_rfl
  ·push Not at nc
   refine(gain ⟨tp,?_⟩).mono (div_le_div_of_nonneg_right (by linarith[gr0]) N0.le) le_rfl
   show d0<G.ff L hs (X tp)*qf X tp
   have a:=(qf_bd n0 ht tp).1
   rw[div_self (n0 tp).ne',one_pow] at a
   have:=mul_le_mul (R.core_ff (nc tp) (h tp)) a (by norm_num) (ff_bd (h tp).1.le).1
   have:=R.d0f; linarith
end FV
end
section
namespace FV
variable{ε δ:ℝ} {G:Geo ε δ} {L hs C0:ℝ} {k N q m:ℕ} {η T Mq κ2 κs d0 cp e g1 g2:ℝ} {X:Cf} {i:Fin 3}
structure Dd (G:Geo ε δ) (L hs:ℝ) (x:Pt):Prop where
 z:zc x≠0
 O:G.Om L hs x=0
lemma Dd.ff0 {x:Pt} (h:Dd G L hs x):G.ff L hs x=0:=by unfold Geo.ff; rw[h.O]; simp
lemma Dd.ze0 {x:Pt} (h:Dd G L hs x):G.ze L hs C0 k x=0:=by unfold Geo.ze; rw[if_neg (by rw[h.ff0]; exact lt_irrefl _)]
lemma Dd.ua0 (S:Sml G L hs) (h:Dd G L hs (X i)):tz (X i)-tau G L hs≤0:=by
 by_contra hc; push Not at hc
 have:=Om_mid S (tz_pos S h.z hc).le
 have:=G.ha; have:0<G.a^2:=by positivity
 rw[h.O] at *; linarith
lemma Dd.bu1 (S:Sml G L hs) (h:Dd G L hs (X i)):G.bu L hs N (X i)≤1:=by
 obtain⟨lam,w,l0,e,A,-⟩:=dil_at G h.z
 have:=bb_le (L:=L) (N:=N) (by linarith[S.hs1]:0<hs) A (by rw[e]; exact h.O.ge)
 rw[e] at this
 have:=mul_le_mul_of_nonneg_left this (bn_pos G N).le
 refine le_trans this (le_of_eq ?_); have:=G.rmin_pos; have:=G.K1; unfold Geo.bn; exact inv_mul_cancel₀ (by positivity)
end FV
end
section
namespace FV
variable{P:Par}
noncomputable def Par.be (P:Par):ℝ:=P.c*(P.L/4)^2/200
lemma Par.be01 (P:Par):0<P.be∧P.be≤1∧P.B≤1:=by
 have:=P.c0; have:=P.L0; have:=P.L1; have:=P.cu1; have:=P.cu2; have:=P.e1
 have c1:P.c≤1:=by linarith
 refine⟨by unfold Par.be; positivity,?_,?_⟩
 ·have:(P.L/4)^2≤1:=pow_le_one₀ (by positivity) (by linarith)
  have:=mul_le_mul c1 this (by positivity) zero_le_one; unfold Par.be; linarith
 ·have:=mul_le_mul c1 (show P.L≤1 by linarith) (by positivity) zero_le_one; rw[P.hB]; linarith
lemma vv_abs {h M:ℝ} (hM:1≤M) (hh:|h|≤M):|vv h|≤3*M:=by
 have h0:|vv 0|≤1:=by
  have l0:=Real.log_two_gt_d9; have l1:=Real.log_two_lt_d9
  have:vv 0=dl*(2*Real.log 2):=by unfold vv; rw[neg_zero,Real.exp_zero]; norm_num
  rw[this]; unfold dl; rw[abs_of_pos (by positivity)]; linarith
 have b:|vv h-vv 0|≤2*M:=by
  obtain⟨a1,a2⟩:=abs_le.1 hh
  rcases le_total h 0 with hc | hc
  ·have:=vv_slope hc; rw[abs_of_nonneg (by linarith)]; linarith
  ·have:=vv_slope hc; rw[abs_of_nonpos (by linarith)]; linarith
 have:=badd b h0; rw[sub_add_cancel] at this; linarith
lemma Gm_ff {c4 A θ:ℝ} (h:Fin 3→ℝ) (i):ff c4 A θ (h i)≤Gm fun i=>EE c4 A θ (h i):=Gm_ge (fun i=>EE c4 A θ (h i)) i
theorem Psi_val {η c4 θ r M:ℝ} {s h:Fin 3→ℝ} (θ0:0≤θ) (θ1:θ≤1/10) (e0:0<η) (e1:η≤1) (c0:0<c4) (c1:c4≤1/10000) (hM:1≤M)
  (hs:∀i,|s i-r|≤M) (hhM:∀i,|h i|≤M) (hh:∀i,|θ*h i|≤P.L/2) :
  P.L*r-7*M+min P.B (η*P.be)/2*QQ c4 (P.L-P.L/4) θ s h≤P.Psi η c4 θ s h∧P.Psi η c4 θ s h≤P.L*r+7*M+4/c4*QQ c4 (P.L-P.L/4) θ s h:=by
 have L0:=P.L0; have L1:=P.L1; have e1':=P.e1; have B0:=P.B0
 obtain⟨b0,b1,B1⟩:=P.be01
 have aL:|P.L|≤1/2:=by rwa [abs_of_pos L0]
 have near:=(Bl_near P.Ku P.Kd (by linarith) (lm:=P.L) (v:=vv) (u:=fun t=>(P.L-θ*t)*vv1 t) (b:=4) (b':=7*M) (s:=s) (h:=h)
  (fun l=>(badd aL (vv_u θ0 θ1 (hh l)).2).trans (by norm_num)) (fun i j=>by
   rw[show(P.L*s i+vv (h i))-(P.L*s j+vv (h j))=P.L*((s i-r)-(s j-r))+(vv (h i)-vv (h j)) by ring]
   exact(badd (bmul aL (bsub (hs i) (hs j))) (bsub (vv_abs hM (hhM i)) (vv_abs hM (hhM j)))).trans (by linarith))).1
 have lin:|1/3 *∑l,(P.L*s l+vv (h l))-P.L*r|≤4*M:=by
  have a:∀l,|P.L*(s l-r)+vv (h l)|≤4*M:=fun l=>(badd (bmul aL (hs l)) (vv_abs hM (hhM l))).trans (by linarith)
  have e:1/3 *∑l,(P.L*s l+vv (h l))-P.L*r=1/3 *∑l,(P.L*(s l-r)+vv (h l)):=by simp only[Fin.sum_univ_three]; ring
  rw[e]; exact(bmul (show |(1/3:ℝ)|≤1/3 by rw[abs_of_pos (by norm_num)]) (bsum3 a)).trans (by linarith)
 have N:=NN_abs h
 set A:=P.L-P.L/4 with hA
 have A0:0≤A:=by linarith
 have A1:A≤1/2:=by linarith
 set F:=Gm fun i=>EE c4 A θ (h i) with hF
 have F0:0<F:=Gm_pos _
 have hh2:∀i,|θ*h i|≤1/2:=fun i=>(hh i).trans (by linarith)
 have f1:∀i,|(P.L-θ*h i)*ff1 c4 A θ (h i)|≤ c4*F:=fun i=>by
  have a:=bmul (vv_u θ0 θ1 (hh i)).1 (bmul (EE1_abs c0 A0 A1 (hh2 i)) (abs_of_pos (ff_pos c4 A θ (h i))).le)
  rw[one_mul] at a
  exact a.trans (mul_le_mul_of_nonneg_left (Gm_ff h i) c0.le)
 have pn:=(Bl_near P.Ku P.Kd (by linarith) (lm:=0) (v:=ff c4 A θ) (u:=fun t=>(P.L-θ*t)*ff1 c4 A θ t) (b:=c4*F) (b':=F) (s:=s) (h:=h)
  (fun l=>by rw[zero_add]; exact f1 l) (fun i j=>by
   have a:=ff_pos c4 A θ (h i); have b:=ff_pos c4 A θ (h j); have c:=Gm_ff (c4:=c4) (A:=A) (θ:=θ) h i; have d:=Gm_ff (c4:=c4) (A:=A) (θ:=θ) h j
   rw[zero_mul,zero_mul,zero_add,zero_add,abs_le]; constructor<;>linarith)).1
 have sF:F≤2 *∑i,ff c4 A θ (h i):=Gm_le_sum _
 have sF':∑i,ff c4 A θ (h i)≤3*F:=by refine(Finset.sum_le_card_nsmul _ _ F fun i _=>Gm_ff h i).trans (by simp)
 simp only[zero_mul,zero_add] at pn
 obtain⟨n1,n2⟩:=abs_le.1 near; obtain⟨l1,l2⟩:=abs_le.1 lin; obtain⟨p1,p2⟩:=abs_le.1 pn
 set Bn:=Bl P.Ku.W P.Ku.p P.Kd.W P.Kd.p 0 (ff c4 A θ) (fun t=>(P.L-θ*t)*ff1 c4 A θ t) s h with hBn
 have cF:c4*F≤1/10000*F:=mul_le_mul_of_nonneg_right c1 F0.le
 have Bn0:0≤Bn:=by linarith
 have Bn1:Bn≤2*F:=by linarith
 obtain⟨Y,hY⟩:∃Y,Y=YY (1/1000) s+YY (1/1000) h:=⟨_,rfl⟩
 have Y2:2≤Y:=by have a:=one_le_YY (show(0:ℝ)≤1/1000 by norm_num) s; have b:=one_le_YY (show(0:ℝ)≤1/1000 by norm_num) h; linarith
 have eQ:QQ c4 A θ s h=(1+F)*(1+Y):=by unfold QQ; rw[hY]; ring
 have ePsi:P.Psi η c4 θ s h=Bl P.Ku.W P.Ku.p P.Kd.W P.Kd.p P.L vv (fun t=>(P.L-θ*t)*vv1 t) s h+(-(1/10^9))*NN h+P.B*Y+η/c4*Bn+η*P.be*(F*Y):=by
  unfold Par.Psi Par.Phi Par.Pen; rw[hY,←hF,←hBn]; unfold Par.be
  have:η/c4*(P.c*(P.L/4)^2/200*c4*(F*YY (1/1000) s+F*YY (1/1000) h))=η*(P.c*(P.L/4)^2/200)*(F*(YY (1/1000) s+YY (1/1000) h)):=by rw[div_mul_eq_mul_div,div_eq_iff c0.ne']; ring
  linear_combination this
 have k0:0≤η/c4*Bn:=by positivity
 have k1:η/c4*Bn≤2/c4*F:=by
  have:η/c4≤1/c4:=div_le_div_of_nonneg_right e1 c0.le
  refine(mul_le_mul this Bn1 Bn0 (by positivity)).trans (le_of_eq (by ring))
 rw[eQ,ePsi]
 have FY:0<F*Y:=by positivity
 constructor
 ·obtain⟨m,hm⟩:∃m,m=min P.B (η*P.be):=⟨_,rfl⟩
  rw[←hm]
  have m1:m≤P.B:=by rw[hm]; exact min_le_left _ _
  have m2:m≤η*P.be:=by rw[hm]; exact min_le_right _ _
  have m0:0< m:=by rw[hm]; exact lt_min B0 (by positivity)
  have a:=mul_le_mul_of_nonneg_right m1 (show 0≤Y by linarith)
  have b:=mul_le_mul_of_nonneg_right m2 FY.le
  have c:(1+F)*(1+Y)≤2*(Y+F*Y):=by have:=mul_nonneg F0.le (show 0≤Y-2 by linarith); linarith
  have d:=mul_le_mul_of_nonneg_left c (show 0≤ m/2 by positivity)
  linarith
 ·have a:P.B*Y≤1*Y:=mul_le_mul_of_nonneg_right B1 (by linarith)
  have b:η*P.be*(F*Y)≤1*(F*Y):=mul_le_mul_of_nonneg_right (mul_le_one₀ e1 b0.le b1) FY.le
  have c:1≤2/c4:=by rw[le_div_iff₀ c0]; linarith
  have d:F≤(1+F)*(1+Y):=by linarith
  have d':=mul_le_mul_of_nonneg_left d (show 0≤2/c4 by positivity)
  have e:Y+F*Y≤(1+F)*(1+Y):=by linarith
  have e':=mul_le_mul c e (by positivity) (by positivity)
  have f:4/c4*((1+F)*(1+Y))=2/c4*((1+F)*(1+Y))+2/c4*((1+F)*(1+Y)):=by ring
  linarith
end FV
end
section
namespace FV
variable{P:Par} {T:Lift P} {G:Geo P.ε T.δ}
lemma pair1 {l c Q Ψ m a b e A B E W:ℝ} (hΨ:l+c*Q≤Ψ) (mc:m≤ c*Q) (m0:0≤ m) (hA:l≤Ψ+A) (hB:l≤Ψ+B) (hE:l≤Ψ+E)
  (a0:0≤ a) (b0:0≤ b) (e0:0≤ e) (a1:a≤1/13) (b1:b≤1/13) (e1:e≤1/13) (W0:0≤W):l+m/13≤Ψ+(a*A+b*B+e*E)+W:=by
 have x:=mul_le_mul_of_nonneg_left hA a0; have y:=mul_le_mul_of_nonneg_left hB b0; have z:=mul_le_mul_of_nonneg_left hE e0
 have w:=mul_le_mul_of_nonneg_left hΨ (show 0≤1-(a+b+e) by linarith)
 have v:=mul_le_mul_of_nonneg_right (show 10/13≤1-(a+b+e) by linarith) (m0.trans mc)
 linarith
lemma pair2 {l Q Ψ m s0 C1 a b e A B E κ:ℝ} (κ0:0≤κ) (hA':|A|≤10^7*Q) (hC1:C1=13*10^7) (Q0:0<Q) (hΨ:l≤Ψ) (ms:m≤ s0*Q) (s00:0≤ s0) (hA:l≤Ψ+A) (hB:|B|≤10^7*Q) (hE:|E|≤10^7*Q) (m0:0≤ m)
  (a0:1/13≤ a) (a1:a≤1+κ) (b0:0≤ b) (e0:0≤ e):l+m/13-κ*(10^7*Q)≤Ψ+(a*A+b*B+e*E)+(s0*((a+b+e)*Q)+C1*((a*b+a*e+b*e)*Q)):=by
 have xw:l-κ*(10^7*Q)≤Ψ+a*A:=by
  have k:0≤κ*(10^7*Q):=by positivity
  rcases le_total a 1 with h | h
  ·have x:=mul_le_mul_of_nonneg_left hA (show 0≤ a by linarith)
   have w:=mul_le_mul_of_nonneg_left hΨ (show 0≤1-a by linarith)
   linarith
  ·have x:=mul_le_mul_of_nonneg_left (abs_le.1 hA').1 (show 0≤ a-1 by linarith)
   have w:=mul_le_mul_of_nonneg_right (show a-1≤κ by linarith) (show 0≤10^7*Q by positivity)
   linarith
 have y:=mul_le_mul_of_nonneg_left (abs_le.1 hB).1 b0; have z:=mul_le_mul_of_nonneg_left (abs_le.1 hE).1 e0
 have s1:=mul_le_mul a0 ms m0 (by linarith)
 have s2:0≤ s0*((b+e)*Q):=by positivity
 have t1:0≤C1*(b*e*Q):=by rw[hC1]; positivity
 have t2:=mul_le_mul_of_nonneg_right a0 (show 0≤13*10^7*((b+e)*Q) by positivity)
 rw[hC1] at *
 linarith
lemma lift_low {l c Q Ψ H s0:ℝ} {D z p:Fin 3→ℝ} {C1 Cn Cp δ κ:ℝ} (κ0:0≤κ) (hQ:1≤Q) (c0:0≤ c) (s00:0≤ s0) (hΨ:l+c*Q≤Ψ) (hA:∀i,l≤Ψ+D i) (hD:∀i,|D i|≤10^7*Q)
  (hz:∀i,0≤ z i∧z i≤1+κ) (hp:∀i,|p i|≤δ) (hC1:C1=13*10^7) (hCn:0≤Cn) (hCp:0≤Cp) (hH:0≤H) :
  l+(min c s0/13-(10^7*κ+3*Cp*δ))*Q+Cn*(H*Q)≤Lf s0 C1 Cn Cp Ψ D z p Q H:=by
 have Q0:0<Q:=by linarith
 have m0:0≤ min c s0:=le_min c0 s00
 have mc:min c s0*Q≤ c*Q:=mul_le_mul_of_nonneg_right (min_le_left _ _) Q0.le
 have ms:min c s0*Q≤ s0*Q:=mul_le_mul_of_nonneg_right (min_le_right _ _) Q0.le
 have mQ:0≤ min c s0*Q:=by positivity
 have a1:0≤Cn*(H*Q):=by positivity
 have a2:-(3*Cp*δ*Q)≤Cp*((p 0+p 1+p 2)*Q):=by
  have h0:=(abs_le.1 (hp 0)).1; have h1:=(abs_le.1 (hp 1)).1; have h2:=(abs_le.1 (hp 2)).1
  have:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (show -(3*δ)≤ p 0+p 1+p 2 by linarith) Q0.le) hCp
  linarith
 have key:∀i j k:Fin 3,i≠j→ i≠k→ j≠k→ l+min c s0/13*Q-κ*(10^7*Q)≤Ψ+(z i*D i+z j*D j+z k*D k)+s0*((z i+z j+z k)*Q)+C1*((z i*z j+z i*z k+z j*z k)*Q):=by
  intro i j k _ _ _
  obtain⟨i0,i1⟩:=hz i; obtain⟨j0,j1⟩:=hz j; obtain⟨k0,k1⟩:=hz k
  have C10:0≤C1:=by rw[hC1]; norm_num
  have hl:l≤Ψ:=by have:=mul_nonneg c0 Q0.le; linarith
  have e:min c s0/13*Q=min c s0*Q/13:=by ring
  rw[e]
  generalize min c s0*Q=m at *
  rcases le_or_gt (z i) (1/13) with hi | hi
  ·rcases le_or_gt (z j) (1/13) with hj | hj
   ·rcases le_or_gt (z k) (1/13) with hk | hk
    ·have:=pair1 hΨ mc mQ (hA i) (hA j) (hA k) i0 j0 k0 hi hj hk (W:=s0*((z i+z j+z k)*Q)+C1*((z i*z j+z i*z k+z j*z k)*Q)) (by positivity)
     have:0≤κ*(10^7*Q):=by positivity
     linarith
    ·have:=pair2 κ0 (hD k) hC1 Q0 hl ms s00 (hA k) (hD i) (hD j) mQ hk.le k1 i0 j0
     linarith
   ·have:=pair2 κ0 (hD j) hC1 Q0 hl ms s00 (hA j) (hD i) (hD k) mQ hj.le j1 i0 k0
    linarith
  ·have:=pair2 κ0 (hD i) hC1 Q0 hl ms s00 (hA i) (hD j) (hD k) mQ hi.le i1 j0 k0
   linarith
 have k:=key 0 1 2 (by decide) (by decide) (by decide)
 unfold Lf; linarith
lemma lift_up {u c Q Ψ H s0:ℝ} {D z p:Fin 3→ℝ} {C1 Cn Cp:ℝ} (hQ:1≤Q) (s00:0≤ s0) (s01:s0≤1) (hΨ:Ψ≤ u+c*Q) (hD:∀i,|D i|≤10^7*Q)
  (hz:∀i,0≤ z i∧z i≤101/100) (hp:∀i,p i≤0) (hC1:C1=13*10^7) (hCn:0≤Cn) (hCp:0≤Cp) (hH:0≤H) :
  Lf s0 C1 Cn Cp Ψ D z p Q H≤ u+(c+10^9+Cn*H)*Q:=by
 have Q0:0<Q:=by linarith
 have d:∀i,z i*D i≤101/100*(10^7*Q):=fun i=>by
  have a:=mul_le_mul_of_nonneg_left (abs_le.1 (hD i)).2 (hz i).1
  have b:=mul_le_mul_of_nonneg_right (hz i).2 (show 0≤10^7*Q by positivity); linarith
 have d0:=d 0; have d1:=d 1; have d2:=d 2
 have a:s0*((z 0+z 1+z 2)*Q)≤4*Q:=by
  have:=mul_le_mul s01 (show(z 0+z 1+z 2)*Q≤4*Q from mul_le_mul_of_nonneg_right (by linarith[(hz 0).2,(hz 1).2,(hz 2).2]) Q0.le) (mul_nonneg (by linarith[(hz 0).1,(hz 1).1,(hz 2).1]) Q0.le) zero_le_one
  linarith
 have b:C1*((z 0*z 1+z 0*z 2+z 1*z 2)*Q)≤52*10^7*Q:=by
  have m:=fun i j=>mul_le_mul (hz i).2 (hz j).2 (hz j).1 (by norm_num)
  have:=mul_le_mul_of_nonneg_right (show z 0*z 1+z 0*z 2+z 1*z 2≤4 by linarith[m 0 1,m 0 2,m 1 2]) Q0.le
  rw[hC1]; linarith
 have e:Cp*((p 0+p 1+p 2)*Q)≤0:=mul_nonpos_of_nonneg_of_nonpos hCp (mul_nonpos_of_nonpos_of_nonneg (by linarith[hp 0,hp 1,hp 2]) Q0.le)
 unfold Lf; linarith
noncomputable def Lift.cQ (T:Lift P):ℝ:=min (min P.B (T.η*P.be)/2) T.s0/26
variable{X0:Cf}
lemma nq_log (g:Good T G X0) (i j):|Sf G.θ (X0 i)-Sf G.θ (X0 j)|≤1/G.θ:=by
 have t:=G.hθ
 have key:∀i j,Sf G.θ (X0 i)-Sf G.θ (X0 j)≤1/G.θ:=fun i j=>by
  have a:=nq_pos (g.z0 i); have b:=nq_pos (g.z0 j)
  have h:=(abs_le.1 (g.sp i j)).2; have:=T.d1
  unfold Sf; rw[←mul_sub,←Real.log_div a.ne' b.ne']
  have:=Real.log_le_sub_one_of_pos (div_pos a b)
  rw[div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) t]; nlinarith
 exact abs_le.2 ⟨by have:=key j i; linarith,key i j⟩
lemma Good.habs (g:Good T G X0) (i):|Hf P.L G.θ (X0 i)|≤1/G.θ:=by
 have t:=G.hθ
 have h:=g.hh i; rw[abs_mul,abs_of_pos t] at h
 rw[le_div_iff₀ t]; have:=P.L1; linarith
theorem Good.val (g:Good T G X0) (hδ:10^5*T.δ+3*T.Cp*T.δ≤T.cQ) :
  P.L*Sf G.θ (X0 0)-7/G.θ+T.cQ*T.Q G X0+T.Cn*(T.HH G X0*T.Q G X0)≤T.WA G X0∧T.WA G X0≤P.L*Sf G.θ (X0 0)+7/G.θ+(4/T.c4+10^9+T.Cn*T.HH G X0)*T.Q G X0:=by
 have t:=G.hθ; have th:G.θ≤1/10:=by have:=G.th1; have:=T.d1; linarith
 have M1:1≤1/G.θ:=by rw[le_div_iff₀ t]; linarith
 have a0:=T.a00; have a1:=T.a01
 have s0:0<T.s0∧T.s0≤1:=by rw[T.es0]; constructor<;>linarith
 have C1:0<T.C1:=by rw[T.eC1]; norm_num
 have Cn:0<T.Cn:=by rw[T.eCn]; positivity
 have Cp:0<T.Cp:=by rw[T.eCp]; have:=s0.1; positivity
 have V:=Psi_val (P:=P) (r:=T.S G X0 0) (s:=T.S G X0) (h:=T.H G X0) t.le th T.η0 T.η1 T.c40 T.c41 M1 (fun i=>nq_log g i 0) g.habs g.hh
 have W:=fun i j=>Psi_val (P:=P) (r:=T.S G X0 0) (s:=cp (T.S G X0) i j) (h:=cp (T.H G X0) i j) t.le th T.η0 T.η1 T.c40 T.c41 M1
  (fun l=>by obtain⟨m,e⟩:=cp_val (T.S G X0) i j l; rw[e]; exact nq_log g m 0) (fun l=>by obtain⟨m,e⟩:=cp_val (T.H G X0) i j l; rw[e]; exact g.habs m) (fun l=>by obtain⟨m,e⟩:=cp_val (T.H G X0) i j l; rw[e]; exact g.hh m)
 have e7:7*(1/G.θ)=7/G.θ:=by ring
 rw[e7] at V
 have mp:0< min P.B (T.η*P.be):=lt_min P.B0 (mul_pos T.η0 P.be01.1)
 have dn:0≤T.δ:=G.δ0.le
 have hA:∀i,P.L*T.S G X0 0-7/G.θ≤P.Psi T.η T.c4 G.θ (T.S G X0) (T.H G X0)+P.DD T.η T.c4 G.θ i (T.S G X0) (T.H G X0):=fun i=>by
  unfold Par.DD
  obtain⟨j,k,-,e⟩:=Av_eq i (P.Psi T.η T.c4 G.θ) (T.S G X0) (T.H G X0)
  have a:=(W i j).1; have b:=(W i k).1
  rw[e7] at a b
  have qa:0≤ min P.B (T.η*P.be)/2*QQ T.c4 (P.L-P.L/4) G.θ (cp (T.S G X0) i j) (cp (T.H G X0) i j):=mul_nonneg (by linarith) (QQ_cp _ _ i j).1
  have qb:0≤ min P.B (T.η*P.be)/2*QQ T.c4 (P.L-P.L/4) G.θ (cp (T.S G X0) i k) (cp (T.H G X0) i k):=mul_nonneg (by linarith) (QQ_cp _ _ i k).1
  rw[e]; linarith
 have H0:0≤T.HH G X0:=mul_nonneg G.hb.le (Real.rpow_nonneg (Finset.sum_nonneg fun i _=>(g.one i).2.2.2.2.1) _)
 have Q1:=g.Q1
 constructor
 ·have:=lift_low (κ:=T.δ/100) (by positivity) Q1 (by linarith) s0.1.le V.1 hA (fun i=>(g.dd i).2) (fun i=>⟨(g.one i).1,(g.one i).2.1⟩) (fun i=>(g.one i).2.2.1) T.eC1 Cn.le Cp.le H0
  refine le_trans ?_ this
  have x:T.cQ≤ min (min P.B (T.η*P.be)/2) T.s0/13-(10^7*(T.δ/100)+3*T.Cp*T.δ):=by unfold Lift.cQ at *; linarith
  have:=mul_le_mul_of_nonneg_right x (show 0≤T.Q G X0 by linarith)
  exact add_le_add (add_le_add le_rfl this) le_rfl
 ·exact lift_up Q1 s0.1.le s0.2 V.2 (fun i=>(g.dd i).2) (fun i=>⟨(g.one i).1,(g.one i).2.1.trans (by have:=T.d1; linarith)⟩) (fun i=>(g.one i).2.2.2.1) T.eC1 Cn.le Cp.le H0
end FV
end
section
namespace FV
variable{ε δ:ℝ} {G:Geo ε δ} {L hs C0:ℝ} {k N q m:ℕ} {η T Mq κ2 κs d0 cp e g1 g2 C3 C4 CB cB K0:ℝ} {X:Cf} {i:Fin 3}
def ScOK (C c φ0 C3 C4 CB cB d0 U0:ℝ):Prop:=
 ∀U,U0≤U→∀(X:Cf) (φ:Fin 3→ Cf→ℝ),Ph X φ U C c φ0→∃g l,HasGL (Bs φ C3 C4) X g l∧ip g g≤CB*(U/N1 X)∧l≤CB*(U/N1 X) ∧
  ((∀i,Df φ i X≤ d0)→ l≤-(cB*(U/N1 X)))
lemma ScOK.mono {C c φ0 C3 C4 CB cB d0 d0' U0:ℝ} (h:ScOK C c φ0 C3 C4 CB cB d0 U0) (hd:d0'≤ d0):ScOK C c φ0 C3 C4 CB cB d0' U0:=fun U hU X φ P=>by
 obtain⟨g,l,a,b,c,d⟩:=h U hU X φ P
 exact⟨g,l,a,b,c,fun x=>d fun i=>(x i).trans hd⟩
noncomputable def BB (G:Geo ε δ) (L hs C3 C4:ℝ):Cf→ℝ:=Bs (fun i Y=>G.ff L hs (Y i)) C3 C4
noncomputable def W2 (G:Geo ε δ) (L hs C0:ℝ) (k N q m:ℕ) (η T cp e g1 g2 C3 C4 K0:ℝ) (Y:Cf):ℝ:=BB G L hs C3 C4 Y+K0*(601-hret G L hs C0 k N q m η T cp e g1 g2 Y)
lemma ff_Ph (S:Sml G L hs) (h:∀i,In G L hs (X i)):Ph X (fun i Y=>G.ff L hs (Y i)) G.U (2*G.CF) (min G.c0 (G.c1 hs)) G.f0:=
 ⟨fun i=>(h i).nn0,fun i=>(h i).ff0,fun i=>(ff_bd (h i).1.le).2,fun i=>ff_true S (h i)⟩
structure Wt (G:Geo ε δ) (L hs C0:ℝ) (k N q m:ℕ) (η T Mq κ2 d0 cp e g1 g2 C3 C4 CB cB K0 κs:ℝ):Prop extends Re G L hs C0 k N q m η T Mq κ2 d0 cp e g1 g2 where
 sc:∃U0,U0≤G.U∧ScOK (2*G.CF) (min G.c0 (G.c1 hs)) G.f0 C3 C4 CB cB d0 U0
 c3:2≤C3
 c4:20*(C3+2)≤C4
 cB0:0<cB
 cBB:cB≤CB
 K00:0<K0
 Kg:8*CB*G.U≤K0*gr G L hs C0 k N m κ2 d0 cp g1 g2
 Ke:4*(K0*err G k q η T Mq)≤ cB*G.U
 hco:cF G hs C0 k N κ2 d0+10^5*kl G k Mq T*Real.exp (-(T*(κs/G.θ)))≤ gco G k N κ2
variable(R:Wt G L hs C0 k N q m η T Mq κ2 d0 cp e g1 g2 C3 C4 CB cB K0 κs)
include R
theorem Wt.drift (h:∀i,In G L hs (X i)) (ng:¬ GP G L hs C0 κs X) {b:ℝ} (b0:0≤ b) (b1:8*b*CB≤ cB) (b2:2*b*K0≤ min (1/10^6) (L/15000)/4) :
  ∃g l,HasGL (W2 G L hs C0 k N q m η T cp e g1 g2 C3 C4 K0) X g l∧l+b*ip g g≤-(cB/2*G.U/N1 X):=by
 have S:=R.F.W.toSml; have U0:=U_pos G
 have n0:=fun i=>(h i).nn0
 have N0:=N1_pos n0
 obtain⟨U1,hU,sc⟩:=R.sc
 obtain⟨gB,lB,hB,s1,s2,s3⟩:=sc G.U hU X _ (ff_Ph S h)
 have K00:=R.K00
 have bK:0≤ b*K0:=by positivity
 obtain⟨D0,D1⟩:=R.toRe.drift (κs:=κs) h ng R.hco
 obtain⟨V,hV⟩:∃V,V=1/N1 X:=⟨_,rfl⟩
 have V0:0<V:=by rw[hV]; positivity
 have CB0:0<CB:=R.cB0.trans_le R.cBB
 have dv:∀x,x/N1 X=x*V:=fun x=>by rw[hV]; ring
 rw[dv] at s1 s2 s3 D0 D1; rw[dv]
 set ηr:=min (1/10^6) (L/15000)/4
 have fin:∀r,Sb (hret G L hs C0 k N q m η T cp e g1 g2) X r ηr→∀x,lB≤ x→ x+2*b*(CB*(G.U*V))-K0*r≤-(cB/2*G.U*V) →
   ∃g l,HasGL (W2 G L hs C0 k N q m η T cp e g1 g2 C3 C4 K0) X g l∧l+b*ip g g≤-(cB/2*G.U*V):=fun r hr x hx hh=>by
  obtain⟨g,l,a,c⟩:=hr
  have H:=hB.add (((HasGL.const 601 X).sub a).cmul K0)
  refine⟨_,_,H,?_⟩
  have g0:=ip_self_nonneg g
  have e1:ip (gB+K0•(0-g)) (gB+K0•(0-g))≤2*ip gB gB+2*(K0^2*ip g g):=by
   refine(ip_two _ _).trans (le_of_eq ?_)
   rw[ip_ss,show(0:Cf)-g=(-1:ℝ)•g by rw[zero_sub,neg_one_smul],ip_ss]; ring
  have e2:=mul_le_mul_of_nonneg_left e1 b0
  have e3:=mul_le_mul_of_nonneg_left s1 (show 0≤2*b by positivity)
  have e4:=mul_le_mul_of_nonneg_left c K00.le
  have e5:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b2 g0) K00.le
  linarith
 have UV:0<G.U*V:=by positivity
 have b1':=mul_le_mul_of_nonneg_right b1 UV.le
 by_cases c:∃i,d0<Df (fun i Y=>G.ff L hs (Y i)) i X
 ·refine fin _ (D1 c) _ s2 ?_
  have k1:=mul_le_mul_of_nonneg_right R.Kg V0.le
  have k2:=mul_le_mul_of_nonneg_right R.Ke V0.le
  have k3:=mul_le_mul_of_nonneg_right R.cBB UV.le
  have k4:=mul_pos R.cB0 UV
  linarith
 ·push Not at c
  refine fin _ D0 _ (s3 c) ?_
  have k2:=mul_le_mul_of_nonneg_right R.Ke V0.le
  linarith
end FV
end
section
namespace FV
variable{ε δ:ℝ} {G:Geo ε δ} {L hs:ℝ}
lemma cube_num {W:ℝ} (h:0≤W):1-W^3≤3*(1-W):=by nlinarith[mul_nonneg (sq_nonneg (1-W)) (show 0≤W+2 by linarith)]
lemma wall_num {a o s r:ℝ} (ha:0<a) (o0:0<o) (hr:0<r) (hr1:r≤ a/10^5) (s0:0≤ s) (h:o≤ a^2/48*(1-kb a (s^2-r^2))):r<s∧o^2/(12*a^2)≤ a^2/48*(1-ka a (s-r)):=by
 have a2:0<a^2:=by positivity
 have k0:0≤ kb a (s^2-r^2):=pow_nonneg (pz_nonneg _) 3
 have u:o≤ s^2-r^2:=by
  have c:=cube_num (pz_nonneg (1-16/a^2*(s^2-r^2)))
  have d:1-16/a^2*(s^2-r^2)≤ pz (1-16/a^2*(s^2-r^2)):=le_max_left _ _
  have:a^2/48*(1-kb a (s^2-r^2))≤ a^2/48*(3*(16/a^2*(s^2-r^2))):=mul_le_mul_of_nonneg_left (by unfold kb; linarith) (by positivity)
  have e:a^2/48*(3*(16/a^2*(s^2-r^2)))=s^2-r^2:=by field_simp; norm_num
  linarith
 have o1:o≤ a^2/48:=h.trans (by nlinarith)
 have rs:r<s:=lt_of_pow_lt_pow_left₀ 2 s0 (by linarith)
 refine⟨rs,?_⟩
 set t:=s-r with ht
 have t0:0<t:=by linarith
 have ut:o≤ t*(t+2*r):=by
  have:t*(t+2*r)=s^2-r^2:=by rw[ht]; ring
  linarith
 set W:=max (1-16/a^2*t^2) 0 with hW
 have W0:0≤W:=le_max_right _ _
 have W1:W≤1:=max_le (by
  have:0≤16/a^2*t^2:=by positivity
  linarith) zero_le_one
 have W3:W^3≤W:=by have:=pow_le_pow_of_le_one W0 W1 (show 1≤3 by norm_num); rwa [pow_one] at this
 have k:ka a t=W^3:=rfl
 rw[k]
 have b:o^2/(12*a^2)≤ a^2/48*(1-W):=by
  rcases le_total (1-16/a^2*t^2) 0 with h | h
  ·rw[hW,max_eq_right h,sub_zero,mul_one,div_le_iff₀ (by positivity)]
   have:=mul_le_mul o1 o1 o0.le (by positivity); nlinarith
  ·rw[hW,max_eq_left h]
   have e:a^2/48*(1-(1-16/a^2*t^2))=t^2/3:=by field_simp; ring
   rw[e,div_le_div_iff₀ (by positivity) (by norm_num)]
   have ta:t≤ a:=by
    have:16/a^2*t^2≤1:=by linarith
    rw[div_mul_eq_mul_div,div_le_one a2] at this
    exact le_of_sq_le_sq (by nlinarith[sq_nonneg t]) ha.le
   have:o≤2*a*t:=ut.trans (by nlinarith)
   have:=pow_le_pow_left₀ o0.le this 2; nlinarith
 exact b.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
theorem wall (hs0:0<hs) (L0:0<L) {x:Pt} (hz:zc x≠0) (hh:|G.θ*Hf L G.θ x|≤L/2) :
  (0≤G.Om L hs x→∀m k,G.rad m (Hf L G.θ x)≤Real.sqrt (d2 G.θ G.a m k (zc x)))∧(0<G.Om L hs x→∀m k,G.rad m (Hf L G.θ x)<Real.sqrt (d2 G.θ G.a m k (zc x))) ∧
  (G.Om L hs x=0→∃m k,Real.sqrt (d2 G.θ G.a m k (zc x))=G.rad m (Hf L G.θ x))∧(∀o,0<o→ o≤G.Om L hs x→ o^2/(12*G.a^2)≤G.dis L x):=by
 have a0:=G.ha; have t0:=G.hθ
 set X:Cf:=fun _=>x with hX
 have hz':zc (X 0)≠0:=hz
 obtain⟨lam,w,l0,e,A,-⟩:=dil_at G hz'
 obtain⟨p0,h0,far⟩:=A.nearest
 rw[e] at A far
 have H2:pz (Hf L G.θ x-L/(2*G.θ))=0:=by refine max_eq_right (sub_nonpos.2 ?_); rw[le_div_iff₀ (by positivity)]; have:=(abs_le.1 hh).2; linarith
 have H1:pz (-(L/(2*G.θ))-Hf L G.θ x)=0:=by refine max_eq_right (sub_nonpos.2 ?_); rw[←neg_div,div_le_iff₀ (by positivity)]; have:=(abs_le.1 hh).1; linarith
 have ev:=(Geo.ev (X:=lam⁻¹•X) (i:=0) (by rw[e]; exact A.hw)).self_of_nhds
 rw[e] at ev
 have aR:=G.aR
 have r1:=fun m=>(G.rad_bd m (Hf L G.θ x)).1; have r0:=fun m=>G.rad_pos m (Hf L G.θ x)
 have rs:∀m,G.rad m (Hf L G.θ x)^2≤(G.a/10^5)^2:=fun m=>pow_le_pow_left₀ (r0 m).le (r1 m) 2
 have a2:=sq_pos_of_pos a0
 have dn:∀p,0≤G.dd w x p:=fun p=>d2_nonneg _ _ _ _ _
 have sq:∀p,Real.sqrt (G.dd w x p)^2=G.dd w x p:=fun p=>Real.sq_sqrt (dn p)
 have O:G.Om L hs x=G.a^2/48*(1-kb G.a (Real.sqrt (G.dd w x p0)^2-G.rad (G.pm w p0) (Hf L G.θ x)^2)):=by
  unfold Geo.Om
  rw[show(fun m k=>kb G.a (d2 G.θ G.a m k (zc x)+(-G.rad m (Hf L G.θ x)^2+G.a^2/(8*hs^3)*pz (Hf L G.θ x-L/(2*G.θ))^3)))=fun m k=>(fun m v=>kb G.a (v-G.rad m (Hf L G.θ x)^2)) m (d2 G.θ G.a m k (zc x)) from by
   funext m k; simp only[H2]; congr 1; ring]
  have E:=ev (fun m v=>kb G.a (v-G.rad m (Hf L G.θ x)^2)) fun m v hv=>kb_far a0 (by
   have:=rs m; have:=mul_self_le_mul_self (by positivity) aR; nlinarith)
  simp only[H1]
  rw[show SP G.M (fun m k=>(fun m v=>kb G.a (v-G.rad m (Hf L G.θ x)^2)) m (d2 G.θ G.a m k (zc x)))=_ from E]
  rw[Finset.sum_eq_single_of_mem p0 h0 fun p hp hn=>kb_far a0 (by
   have:=rs (G.pm w p); have:=pow_le_pow_left₀ (by positivity) (far p hp hn) 2; rw[show(X 0)=x from rfl,sq] at this; change _≤G.dd w (X 0) p at this; linarith),sq]
  unfold Geo.dd; ring
 have D:G.dis L x=G.a^2/48*(1-ka G.a (Real.sqrt (G.dd w x p0)-G.rad (G.pm w p0) (Hf L G.θ x))):=by
  have E:=(Geo.dis_ev (G:=G) (L:=L) (X:=lam⁻¹•X) (i:=0) (by rw[e]; exact A.hw)).self_of_nhds
  rw[e] at E
  rw[show G.dis L x=_ from E,Finset.sum_eq_single_of_mem p0 h0 fun p hp hn=>ka_far a0 (by
   have:=far p hp hn; have:=r1 (G.pm w p); rw[show(X 0)=x from rfl] at *; nlinarith)]
 have out:∀{P:ℝ→ℝ→ Prop},(∀r s,r<s→ P r s)→ P (G.rad (G.pm w p0) (Hf L G.θ x)) (Real.sqrt (G.dd w x p0))→∀m k,P (G.rad m (Hf L G.θ x)) (Real.sqrt (d2 G.θ G.a m k (zc x))):=by
  intro P hP h m k
  rcases lt_or_ge (G.rad m (Hf L G.θ x)) (Real.sqrt (d2 G.θ G.a m k (zc x))) with hc | hc
  ·exact hP _ _ hc
  have b:d2 G.θ G.a m k (zc x)≤(6/5*(G.K*G.a))^2:=by
   have:=pow_le_pow_left₀ (Real.sqrt_nonneg _) hc 2
   rw[Real.sq_sqrt (d2_nonneg _ _ _ _ _)] at this
   refine this.trans (pow_le_pow_left₀ (r0 m).le ?_ 2); have:=r1 m; unfold Geo.R at aR; linarith
  obtain⟨p,hp,n,e1,e2⟩:=in_box t0 a0 G.hK G.hM m k A.hw (by
   have:=G.w1; have:(0:ℝ)≤50/G.K:=by positivity
   have:=G.d1; have:=mul_pos t0 G.R0; unfold Geo.R at this; linarith) b
  have e3:d2 G.θ G.a m k (zc x)=G.dd w x p:=by unfold Geo.dd Geo.pm Geo.pk; rw[←e1,←e2,d2_period G.hM]
  have e4:m=G.pm w p:=e1
  rw[e3,e4] at hc ⊢
  by_cases hpp:p=p0
  ·rw[hpp]; exact h
  ·exact absurd (far p hp hpp) (by have:=r1 (G.pm w p); push Not; exact lt_of_le_of_lt hc (by linarith))
 have s0:=Real.sqrt_nonneg (G.dd w x p0)
 have R0:=r0 (G.pm w p0)
 have pos:0<G.Om L hs x→ G.rad (G.pm w p0) (Hf L G.θ x)<Real.sqrt (G.dd w x p0):=fun h=>(wall_num a0 h R0 (r1 _) s0 O.le).1
 have zero:G.Om L hs x=0→ Real.sqrt (G.dd w x p0)=G.rad (G.pm w p0) (Hf L G.θ x):=fun h=>by
  rw[O] at h
  have k:kb G.a (Real.sqrt (G.dd w x p0)^2-G.rad (G.pm w p0) (Hf L G.θ x)^2)=1:=by have:=(mul_eq_zero.1 h).resolve_left (by positivity); linarith
  unfold kb at k
  have k2:=(pow_eq_one_iff_of_nonneg (pz_nonneg _) (by norm_num)).1 k
  have k3:1-16/G.a^2*(Real.sqrt (G.dd w x p0)^2-G.rad (G.pm w p0) (Hf L G.θ x)^2)=1:=by
   unfold pz at k2
   rcases le_total (1-16/G.a^2*(Real.sqrt (G.dd w x p0)^2-G.rad (G.pm w p0) (Hf L G.θ x)^2)) 0 with h | h
   ·rw[max_eq_right h] at k2; norm_num at k2
   ·rwa [max_eq_left h] at k2
  have k4:16/G.a^2*(Real.sqrt (G.dd w x p0)^2-G.rad (G.pm w p0) (Hf L G.θ x)^2)=0:=by linarith
  have k5:=(mul_eq_zero.1 k4).resolve_left (by positivity)
  exact(pow_left_inj₀ s0 R0.le two_ne_zero).1 (by linarith)
 refine⟨fun h=>out (P:=fun r s=>r≤ s) (fun r s h=>h.le) ?_,fun h=>out (P:=fun r s=>r<s) (fun r s h=>h) (pos h),fun h=>⟨_,_,zero h⟩,fun o o0 ho=>?_⟩
 ·rcases h.eq_or_lt with h | h
  ·exact(zero h.symm).ge
  ·exact(pos h).le
 ·rw[D]; exact(wall_num a0 o0 R0 (r1 _) s0 (ho.trans O.le)).2
end FV
end
section
namespace FV
variable{ε δ:ℝ} {G:Geo ε δ} {L hs C0:ℝ} {k N q m:ℕ} {η T Mq κ2 κs d0 cp e g1 g2 C3 C4 CB cB K0:ℝ} {X:Cf} {i:Fin 3}
def Cl (G:Geo ε δ) (L hs:ℝ) (x:Pt):Prop:=0≤G.Om L hs x∧(zc x=0→ 0<x 2)
lemma In.cl {x:Pt} (h:In G L hs x):Cl G L hs x:=⟨h.1.le,h.2⟩
lemma Dd.cl {x:Pt} (h:Dd G L hs x):Cl G L hs x:=⟨h.O.ge,fun z=>absurd z h.z⟩
lemma Cl.nn0 {x:Pt} (h:Cl G L hs x):0<nn x:=by
 by_cases z:zc x=0
 ·have:=h.2 z; unfold nn; positivity
 ·have:=nq_pos z; have e:nn x=nq x+x 2^2:=by unfold nn nq; ring
  rw[e]; positivity
lemma Cl.or (S:Sml G L hs) {x:Pt} (h:Cl G L hs x):In G L hs x∨Dd G L hs x:=by
 rcases h.1.lt_or_eq with a | a
 ·exact .inl ⟨a,h.2⟩
 ·refine .inr ⟨fun z=>?_,a.symm⟩
  have:Hf L G.θ x=L/G.θ:=by unfold Hf; rw[←zc_norm,z]; simp
  have e:=Om_far (G:=G) (L:=L) (x:=x) (by linarith[S.hs1]:0<hs) S.L0 (by rw[this]; linarith[S.H0.2,S.hs1])
  have:=G.ha; have:0<G.a^2:=by positivity
  rw[e] at a; linarith
lemma Cl.ze1 (h:Cl G L hs (X i)):G.ze L hs C0 k (X i)≤1:=by
 unfold Geo.ze; split_ifs
 ·exact zz_le h.1 (by unfold ce; have:=sg_pos (C0+hs+1); linarith)
 ·norm_num
lemma Cl.bu1 (S:Sml G L hs) (h:Cl G L hs (X i)):G.bu L hs N (X i)≤1:=by
 have hs0:0<hs:=by linarith[S.hs1]
 by_cases z:zc (X i)=0
 ·have:Hf L G.θ (X i)=L/G.θ:=by unfold Hf; rw[←zc_norm,z]; simp
  unfold Geo.bu; rw[bb_far hs0 (by rw[this]; linarith[S.H0.2]),mul_zero]; norm_num
 ·obtain⟨lam,w,l0,e,A,-⟩:=dil_at G z
  have:=bb_le (L:=L) (N:=N) hs0 A (by rw[e]; exact h.1)
  rw[e] at this
  have:=mul_le_mul_of_nonneg_left this (bn_pos G N).le
  refine le_trans this (le_of_eq ?_); have:=G.rmin_pos; have:=G.K1; unfold Geo.bn; exact inv_mul_cancel₀ (by positivity)
lemma tt_le {ζ β:Pt→ℝ} {k1 k2 k3:Pt→ Pt→ Pt→ℝ} {c A:ℝ} (F:SF ζ β k1 k2 k3 c) (A0:0≤A) (hz:∀i,ζ (X i)≤1) (hb:∀i,β (X i)≤1)
  (o1:∀x y w,k1 x y w≤1) (o2:∀x y w,k2 x y w≤1) (o3:∀x y w,k3 x y w≤1):tt ζ β k1 k2 k3 A (X 0) (X 1) (X 2)≤3+3*A+A^2:=by
 have p:=fun i (n:ℕ)=>pow_le_one₀ (n:=n) (F.z0 (X i)) (hz i)
 have p0:=fun i (n:ℕ)=>pow_nonneg (F.z0 (X i)) n
 have b0:=fun i=>F.b0 (X i)
 have a:∀i j l,ta ζ β k1 (X i) (X j) (X l)≤1:=fun i j l=>
  mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (p i 6) (b0 j) (hb j)) (b0 l) (hb l)) (F.p1 _ _ _) (o1 _ _ _)
 have b:∀i j l,tb ζ β k2 (X i) (X j) (X l)≤1:=fun i j l=>
  mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (p i 3) (p0 j 3) (p j 3)) (b0 l) (hb l)) (F.p2 _ _ _) (o2 _ _ _)
 have c:tc ζ k3 (X 0) (X 1) (X 2)≤1:=
  mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (p 0 2) (p0 1 2) (p 1 2)) (p0 2 2) (p 2 2)) (F.p3 _ _ _) (o3 _ _ _)
 have:=mul_le_mul_of_nonneg_left (add_le_add (add_le_add (b 0 1 2) (b 1 2 0)) (b 2 0 1)) A0
 have:=mul_le_mul_of_nonneg_left c (sq_nonneg A)
 have:=a 0 1 2; have:=a 1 2 0; have:=a 2 0 1
 unfold tt; linarith
lemma inv1 {t:ℝ} (h:0≤ t):(1+t)⁻¹≤1:=inv_le_one_of_one_le₀ (by linarith)
lemma As_bd (t0:ℝ) (ht:-1≤ t0) (n0:∀i,0<nn (X i)):0≤As t0 X∧As t0 X≤24:=by
 have u0:∀i,0≤ ua t0 (X i):=fun i=>pz_nonneg _
 have R0:0<R2 X:=Finset.sum_pos (fun i _=>pow_pos (n0 i) 2) Finset.univ_nonempty
 have s0:=Real.sqrt_pos.2 R0
 have t:∀i,nn (X i)*ua t0 (X i)^3≤8*Real.sqrt (R2 X):=fun i=>by
  have a:ua t0 (X i)^3≤2^3:=pow_le_pow_left₀ (u0 i) (max_le (by linarith[(tz_le (n0 i)).2]) (by norm_num)) 3
  have b:nn (X i)≤Real.sqrt (R2 X):=Real.le_sqrt_of_sq_le (Finset.single_le_sum (f:=fun i=>nn (X i)^2) (fun i _=>sq_nonneg _) (Finset.mem_univ i))
  have:=mul_le_mul b a (pow_nonneg (u0 i) 3) s0.le; linarith
 unfold As
 constructor
 ·exact mul_nonneg (Finset.sum_nonneg fun i _=>mul_nonneg (n0 i).le (pow_nonneg (u0 i) 3)) (by positivity)
 ·rw[Fin.sum_univ_three,mul_one_div,div_le_iff₀ s0]; linarith[t 0,t 1,t 2]
theorem hret_bd (R:Re G L hs C0 k N q m η T Mq κ2 d0 cp e g1 g2) (h:∀i,Cl G L hs (X i)):0≤ hret G L hs C0 k N q m η T cp e g1 g2 X∧hret G L hs C0 k N q m η T cp e g1 g2 X≤600:=by
 have S:=R.F.W.toSml
 have n0:=fun i=>(h i).nn0
 have F1:=soft_SF (q:=q) (ε:=η) (T:=T) (s:=Sf G.θ) (h:=Hf L G.θ) (ζ:=G.ze L hs C0 k) (β:=G.bu L hs N) (fun x=>ze_nonneg x) (fun x=>mul_nonneg (bn_pos G N).le (bb_nonneg _ _)) R.F.η0 R.F.η1
 have F2:=hard_SF (ζ:=za (cp/G.θ) (tau G L hs) m) (β:=ba (cp/G.θ)) (fun x=>za_nonneg x) (fun x=>ba_nonneg _ x) R.A.e0 (by have:=R.A.e1; linarith)
 have a0:=tt_nonneg F1 (A:=14) (by norm_num) (X 0) (X 1) (X 2)
 have b0:=tt_nonneg F2 (A:=16) (by norm_num) (X 0) (X 1) (X 2)
 obtain⟨c0,c1⟩:=As_bd (tau G L hs) R.A.t01 n0
 have E:=fun x y=>Er_pos (q:=q) (ε:=η) x y; have C:=fun x y=>Cs_pos (T:=T) (s:=Sf G.θ) (h:=Hf L G.θ) x y
 have a1:=tt_le (X:=X) F1 (A:=14) (by norm_num) (fun i=>(h i).ze1) (fun i=>(h i).bu1 S)
  (fun x y w=>by have:=E x y; have:=E x w; exact inv1 (by positivity))
  (fun x y w=>by have:=E x y; have:=E x w; have:=E y x; have:=E y w; have:=C x y; have:=C y x; exact inv_le_one_of_one_le₀ (by linarith))
  (fun x y w=>by
   have:=E x y; have:=E x w; have:=E y x; have:=E y w; have:=E w x; have:=E w y; have:=C x y; have:=C y x; have:=C x w; have:=C w x; have:=C y w; have:=C w y
   exact inv_le_one_of_one_le₀ (by linarith))
 have nn':∀x:Pt,0≤ nn x:=fun x=>by unfold nn; positivity
 have e0:=R.A.e0
 have b1:=tt_le (X:=X) F2 (A:=16) (by norm_num) (fun i=>za_le R.A.ν0.1.le R.A.t01 (n0 i)) (fun i=>(ba_le R.A.ν0.1.le (n0 i)).1)
  (fun x y w=>by have:=nn' x; have:=nn' y; have:=nn' w; exact pc_le (by positivity))
  (fun x y w=>by have:=nn' x; have:=nn' y; have:=nn' w; exact pc_le (by positivity))
  (fun x y w=>by have:=nn' x; have:=nn' y; have:=nn' w; exact pc_le (by positivity))
 have g1':=R.g10; have g2':=R.g20
 have x1:=mul_nonneg g1'.le b0; have x2:=mul_nonneg g2'.le c0
 have y1:=mul_le_mul R.g11 b1 b0 zero_le_one; have y2:=mul_le_mul R.g21 c1 c0 zero_le_one
 unfold hret fam fair
 constructor
 ·linarith
 ·linarith
theorem BB_bd (hC3:0≤C3) (hC4:0≤C4) (h:∀i,Cl G L hs (X i)) (h':∃i,In G L hs (X i)) :
  1/2*Real.log (N1 X)-1-C3-C4≤BB G L hs C3 C4 X∧BB G L hs C3 C4 X≤1/2*Real.log (N1 X)+1:=by
 have n0:=fun i=>(h i).nn0
 obtain⟨t,-,ht⟩:=Finset.exists_max_image Finset.univ (fun i=>nn (X i)) Finset.univ_nonempty
 replace ht:=fun i=>ht i (Finset.mem_univ i)
 obtain⟨a1,a2,-,-⟩:=top_facts n0 ht
 have f:=fun i=>ff_bd (h i).1
 have qs:=qf_sq n0
 have q0:=fun i=>qf_nonneg X i
 have q1:∀i,qf X i≤1:=fun i=>by
  have:=(Finset.single_le_sum (f:=fun i=>qf X i^2) (fun i _=>sq_nonneg _) (Finset.mem_univ i)).trans qs.le
  exact(sq_le_one_iff₀ (q0 i)).1 this
 set φ:Fin 3→ Cf→ℝ:=fun i Y=>G.ff L hs (Y i) with hφ
 have D0:∀i,0≤Df φ i X:=fun i=>mul_nonneg (f i).1 (q0 i)
 have D1:∀i,Df φ i X≤1/12*qf X i:=fun i=>mul_le_mul_of_nonneg_right (f i).2 (q0 i)
 have r1:rf φ X≤1/12:=by
  unfold rf; rw[show(1/12:ℝ)=Real.sqrt ((1/12)^2) from(Real.sqrt_sq (by norm_num)).symm]
  refine Real.sqrt_le_sqrt ?_
  calc
   ∑i,Df φ i X^2≤∑i,(1/12)^2*qf X i^2:=Finset.sum_le_sum fun i _=>by rw[←mul_pow]; exact pow_le_pow_left₀ (D0 i) (D1 i) 2
   _=(1/12)^2:=by rw[←Finset.mul_sum,qs,mul_one]
 have r0:0<rf φ X:=by
  obtain⟨i,hi⟩:=h'
  refine Real.sqrt_pos.2 (Finset.sum_pos' (fun i _=>sq_nonneg _) ⟨i,Finset.mem_univ i,?_⟩)
  have:0<qf X i:=by unfold qf; have:=P4_pos n0; have:=n0 i; positivity
  exact pow_pos (mul_pos hi.ff0 this) 2
 have S0:0≤∑i,Df φ i X:=Finset.sum_nonneg fun i _=>D0 i
 have S1:∑i,Df φ i X≤1:=by rw[Fin.sum_univ_three]; linarith[D1 0,D1 1,D1 2,q1 0,q1 1,q1 2]
 have Np:=N1_pos n0
 have up:=sm_le (fun i=>1/2*Real.log (nn (X i))) (A:=1/2*Real.log (N1 X)) r0 fun i=>mul_le_mul_of_nonneg_left (Real.log_le_log (n0 i) ((ht i).trans a1)) (by norm_num)
 have lo:=sm_ge (fun i=>1/2*Real.log (nn (X i))) r0 t
 have l3:Real.log (N1 X)≤2+Real.log (nn (X t)):=by
  have:=Real.log_le_log Np a2
  rw[Real.log_mul (by norm_num) (n0 t).ne'] at this
  have:=Real.log_le_sub_one_of_pos (show(0:ℝ)<3 by norm_num); linarith
 have c1:=mul_nonneg hC3 r0.le; have c2:=mul_nonneg hC4 S0
 have c3:=mul_le_mul_of_nonneg_left r1 hC3; have c4:=mul_le_mul_of_nonneg_left S1 hC4
 unfold BB Bs
 constructor
 ·linarith
 ·linarith
end FV
end
section
namespace FV
open Filter Topology
variable{ε δ:ℝ} {G:Geo ε δ} {L hs:ℝ} {x:Pt}
lemma slope_num (G:Geo ε δ) (hs0:0<hs) (L0:0<L):∃c > 0,∀(m:ℤ) (t W pf:ℝ),|t|≤L/(2*G.θ)+1+hs→ 0≤W→ 0≤ pf→ 1-W^3-pf^3=0 →
  c≤W^2*G.kk1 L hs m t+3*(G.a^2/48)*pf^2:=by
 have a0:=G.ha; have t0:=G.hθ
 set B:=L/(2*G.θ)+1+hs with hB
 have B0:0≤B:=by positivity
 obtain⟨t1,-,ht1⟩:=(isCompact_Icc (a:=-B) (b:=B)).exists_isMinOn ⟨0,by constructor<;>linarith⟩ (f:=fun t=>MM (G.θ*t)) (by have:=MM_cont; fun_prop)
 set M:=MM (G.θ*t1)
 have M0:0<M:=MM_pos _
 have hm:∀t,|t|≤B→ M≤MM (G.θ*t):=fun t ht=>ht1 (Set.mem_Icc.2 (abs_le.1 ht))
 have r0:=G.rmin_pos
 have τ:=G.t0
 set u:=G.rmin*(1/(2*G.a^2)*(G.τ0*(G.θ*M))/9) with hu
 have u0:0<u:=by positivity
 refine⟨min (1/4*(2*G.rmin*u)) (G.a^2/64),by positivity,fun m t W pf ht W0 p0 h=>?_⟩
 have rm:=G.rmin_le m t
 have r1:u≤-G.rad1 m t:=by
  obtain⟨b1,b2,-⟩:=G.rr_bd t
  have q:=(G.rr1_bd t).2.2
  have q2:G.τ0*(G.θ*M)≤-G.rr1 t:=by
   have:G.τ0*(G.θ*M)≤G.τ0*(G.θ*MM (G.θ*t)):=by have:=hm t ht; gcongr
   linarith
  have be:=G.be_ge m
  have e:-G.rad1 m t=G.rad m t*(G.be m*(-G.rr1 t)/G.rr t^2):=by unfold Geo.rad1 Geo.rad; ring
  rw[e,hu]
  have:G.rr t^2≤9:=by nlinarith
  have n0:0≤-G.rr1 t:=le_trans (by positivity) q2
  have be0:=G.be_pos m
  have:=G.rad_pos m t
  gcongr
 have k:2*G.rmin*u≤G.kk1 L hs m t:=by
  have:0≤G.a^2/(8*hs^3)*(3*pz (t-L/(2*G.θ))^2):=by positivity
  have:=mul_le_mul rm r1 u0.le (r0.le.trans rm)
  unfold Geo.kk1; linarith
 have k0:0≤2*G.rmin*u:=by positivity
 rcases le_or_gt (1/2) W with w | w
 ·refine(min_le_left _ _).trans ?_
  have:(1/2:ℝ)^2≤W^2:=pow_le_pow_left₀ (by norm_num) w 2
  have:=mul_le_mul this k k0 (sq_nonneg W)
  have:0≤3*(G.a^2/48)*pf^2:=by positivity
  linarith
 ·refine(min_le_right _ _).trans ?_
  have w3:W^3≤(1/2)^3:=pow_le_pow_left₀ W0 w.le 3
  have:1/2≤ pf:=by
   by_contra hc; push Not at hc
   have:=pow_le_pow_left₀ p0 hc.le 3; norm_num at *; linarith
  have:=pow_le_pow_left₀ (by norm_num) this 2
  have:=mul_le_mul_of_nonneg_left this (show 0≤3*(G.a^2/48) by positivity)
  have:0≤W^2*G.kk1 L hs m t:=mul_nonneg (sq_nonneg _) (k0.trans k)
  linarith
lemma comp3 {α:Type*} [TopologicalSpace α] {f1 f2 f3:α→ℝ} {x:α} {F:ℝ→ℝ→ℝ→ℝ} (hF:Continuous fun q:ℝ×ℝ×ℝ=>F q.1 q.2.1 q.2.2)
  (h1:ContinuousAt f1 x) (h2:ContinuousAt f2 x) (h3:ContinuousAt f3 x):ContinuousAt (fun a=>F (f1 a) (f2 a) (f3 a)) x:=
 hF.continuousAt.comp (h1.prodMk (h2.prodMk h3))
lemma back1 {F:Cf→ℝ} {O:Pt→ℝ} {μ:ℝ} {x:Pt} (h:ContinuousAt F (fun _=>μ•x)) (e:∀y,F (fun _=>μ•y)=O y):ContinuousAt O x:=by
 have c2:ContinuousAt (fun y:Pt=>(fun _=>μ•y:Cf)) x:=by fun_prop
 exact(ContinuousAt.comp (g:=F) (f:=fun y:Pt=>(fun _=>μ•y:Cf)) h c2).congr (.of_forall e)
lemma Om_loc (hs0:0<hs) (hz:zc x≠0):∃(lam:ℝ) (m:ℤ) (v:ℝ),0<lam∧(∃w,At0 G lam x w)∧ContinuousAt (G.Om L hs) x ∧
  G.Om L hs x=G.a^2/48*(1-pz (1-16/G.a^2*(v+G.kk L hs m (Hf L G.θ x)))^3) + -(G.a^2/48*pz (-(L/(2*G.θ))-Hf L G.θ x)^3) ∧
  ∀g l,HasGL (fun Y=>G.Om L hs (lam•Y 0)) (fun _=>lam⁻¹•x) g l →
   ip g (eb (0,2))=pz (1-16/G.a^2*(v+G.kk L hs m (Hf L G.θ x)))^2*G.kk1 L hs m (Hf L G.θ x)+3*(G.a^2/48)*pz (-(L/(2*G.θ))-Hf L G.θ x)^2:=by
 obtain⟨lam,w,l0,e,A,sc⟩:=dil_at (i:=0) (X:=fun _:Fin 3=>x) G hz
 have t0:=G.hθ; have a0:=G.ha
 set X0:Cf:=fun _=>lam⁻¹•x with hX0
 have e:lam•X0 0=x:=e
 have A:At0 G lam (lam•X0 0) w:=A
 have n0:=nq_pos hz
 have sc:lam=G.θ*Real.sqrt (nq x):=by
  have h:lam^2=G.θ^2*nq x:=by
   have:(lam⁻¹)^2=1/(G.θ^2*nq x):=sc
   rw[inv_pow,one_div] at this; exact inv_injective this
  rw[←Real.sqrt_sq l0.le,h,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq t0.le]
 have z':zc (lam•X0 0)≠0:=by rwa [e]
 have cH:ContinuousAt (fun Y:Cf=>Hf L G.θ (lam•Y 0)) X0:=by
  obtain⟨g,h,-⟩:=Hf_GL (L:=L) (X:=lam•X0) (i:=0) t0 z'
  exact h.dil.cd.continuousAt
 obtain⟨p0,h0,ev⟩:=Om_ev (L:=L) hs0 A cH
 set m:=G.pm w p0
 have ec:∀y:Pt,lam•((fun _=>lam⁻¹•y:Cf) 0)=y:=fun y=>by show lam•lam⁻¹•y=y; rw[smul_smul,mul_inv_cancel₀ l0.ne',one_smul]
 have cv:Continuous fun Y:Cf=>G.dd w (lam•Y 0) p0:=by
  have:Continuous fun Y:Cf=>zc (lam•Y 0):=zc_cont.comp ((continuous_apply 0).const_smul lam)
  unfold Geo.dd d2; exact((this.sub continuous_const).norm.pow 2).div_const _
 have val:=ev.self_of_nhds
 refine⟨lam,m,G.dd w x p0,l0,⟨w,by rwa [e] at A⟩,?_,?_,fun g l h=>?_⟩
 ·have c1:ContinuousAt (fun Y:Cf=>G.Om L hs (lam•Y 0)) X0:=by
   refine ContinuousAt.congr ?_ (ev.mono fun Y h=>h.symm)
   have ck:Continuous (G.kk L hs m):=continuous_iff_continuousAt.2 fun t=>(G.kk_d1 L hs m t).continuousAt
   have c2:=ck.continuousAt.comp cH
   have c3:=cv.continuousAt (x:=X0)
   have c4:Continuous fun q:ℝ×ℝ×ℝ=>(fun a b c=>G.a^2/48*(1-kb G.a (a+b)) + -(G.a^2/48*pz (-(L/(2*G.θ))-c)^3)) q.1 q.2.1 q.2.2:=by have:=pz_ct; unfold kb; fun_prop
   exact comp3 (F:=fun a b c=>G.a^2/48*(1-kb G.a (a+b)) + -(G.a^2/48*pz (-(L/(2*G.θ))-c)^3)) (f1:=fun Y:Cf=>G.dd w (lam•Y 0) p0) (f2:=fun Y:Cf=>G.kk L hs m (Hf L G.θ (lam•Y 0))) c4 c3 c2 cH
  exact back1 c1 fun y=>congrArg _ (ec y)
 ·rw[e] at val; exact val
 ·
  have lin:∀t:ℝ,zc (lam•(X0+t•eb (0,2)) 0)=zc x∧Hf L G.θ (lam•(X0+t•eb (0,2)) 0)=Hf L G.θ x+t:=fun t=>by
   have ad:∀c,(lam•(X0+t•eb (0,2)) 0) c=x c+if c=2 then lam*t else 0:=fun c=>by
    have:=congrArg (fun y:Pt=>y c) e
    simp only[PiLp.smul_apply,smul_eq_mul] at this
    unfold eb; simp only[Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul,EuclideanSpace.single_apply]
    rw[←this]; split_ifs<;>ring
   have z1:zc (lam•(X0+t•eb (0,2)) 0)=zc x:=by unfold zc; rw[ad,ad]; simp
   refine⟨z1,?_⟩
   have n1:nq (lam•(X0+t•eb (0,2)) 0)=nq x:=by rw[←zc_norm,z1,zc_norm]
   unfold Hf; rw[n1,ad,if_pos rfl]
   have:lam*t*(1/Real.sqrt (nq x))=G.θ*t:=by rw[sc]; have:=Real.sqrt_pos.2 n0; field_simp
   rw[add_mul,this]; field_simp; ring
  have h1:HasDerivAt (fun t:ℝ=>X0+t•eb (0,2)) (eb (0,2)) 0:=by simpa using((hasDerivAt_id (0:ℝ)).smul_const (eb (0,2))).const_add X0
  have X00:X0+(0:ℝ)•eb (0,2)=X0:=by rw[zero_smul,add_zero]
  have d:HasFDerivAt (fun Y=>G.Om L hs (lam•Y 0)) (fderiv ℝ (fun Y=>G.Om L hs (lam•Y 0)) X0) (X0+(0:ℝ)•eb (0,2)):=by rw[X00]; exact(h.cd.differentiableAt (by norm_num)).hasFDerivAt
  have d2:=d.comp_hasDerivAt (0:ℝ) h1
  rw[h.gr] at d2
  set H:=Hf L G.θ x
  set vv:=G.dd w x p0 with hvv
  have ev2:∀ᶠ t:ℝ in 𝓝 0,G.Om L hs (lam•(X0+t•eb (0,2)) 0)=G.a^2/48*(1-kb G.a (vv+G.kk L hs m (H+t))) + -(G.a^2/48*pz (-(L/(2*G.θ))-(H+t))^3):=by
   have c:=h1.continuousAt.tendsto; rw[X00] at c
   filter_upwards[c.eventually ev] with t ht
   rw[ht,(lin t).2]
   have:G.dd w (lam•(X0+t•eb (0,2)) 0) p0=vv:=by rw[hvv]; unfold Geo.dd; rw[(lin t).1]
   rw[this]
  have k0:HasDerivAt (fun t:ℝ=>H+t) 1 0:=(hasDerivAt_id' (0:ℝ)).const_add H
  have k1:=((G.kk_d1 L hs m (H+0)).comp (0:ℝ) k0).const_add vv
  have k2:=(dw_d G.a a0 (vv+G.kk L hs m (H+0))).1.comp (0:ℝ) k1
  have k3:=(fl_d (G.a^2/48) (L/(2*G.θ)) (H+0)).1.comp (0:ℝ) k0
  have k4:=(k2.add k3).congr_of_eventuallyEq (f₁:=fun t:ℝ=>G.Om L hs (lam•(X0+t•eb (0,2)) 0)) ev2
  rw[d2.unique k4]; simp only[add_zero,mul_one]
end FV
end
section
namespace FV
open Filter Topology
variable{ε δ:ℝ} {G:Geo ε δ} {L hs:ℝ} {x:Pt}
lemma ip_J (g:Cf) (μ:ℝ) (k:Pt):ip g (μ•Pi.single 0 k)=μ*(g 0 0*k 0+g 0 1*k 1+g 0 2*k 2):=by
 rw[ip_smul_right,ip_sum,Fintype.sum_prod_type]
 simp[Fin.sum_univ_three]
lemma ip_low {g:Cf} {c:ℝ} {k:Pt} (h1:ip g g≤1) (h2:c≤ g 0 2) (hk:Real.sqrt (nq k)<c*k 2) (c0:0<c):0<g 0 0*k 0+g 0 1*k 1+g 0 2*k 2:=by
 have k2:0<k 2:=by have:=Real.sqrt_nonneg (nq k); by_contra h; push Not at h; have:=mul_nonpos_of_nonneg_of_nonpos c0.le h; linarith
 have a:g 0 0^2+g 0 1^2≤1:=by
  rw[ip_sum,Fintype.sum_prod_type] at h1
  simp only[Fin.sum_univ_three] at h1
  nlinarith[sq_nonneg (g 0 2),sq_nonneg (g 1 0),sq_nonneg (g 1 1),sq_nonneg (g 1 2),sq_nonneg (g 2 0),sq_nonneg (g 2 1),sq_nonneg (g 2 2)]
 have b:-(g 0 0*k 0+g 0 1*k 1)≤Real.sqrt (nq k):=by
  refine Real.le_sqrt_of_sq_le ?_
  unfold nq
  nlinarith[sq_nonneg (g 0 0*k 1-g 0 1*k 0),mul_nonneg (sub_nonneg.2 a) (add_nonneg (sq_nonneg (k 0)) (sq_nonneg (k 1)))]
 have:=mul_le_mul_of_nonneg_right h2 k2.le
 linarith
theorem Dd_der (S:Sml G L hs):∃c > 0,∀x,Dd G L hs x→∃Φ:Pt →L[ℝ] ℝ,HasStrictFDerivAt (G.Om L hs) Φ x∧∀k:Pt,Real.sqrt (nq k)<c*k 2→ 0<Φ k:=by
 have hs1:=S.hs1; have hs0:0<hs:=by linarith
 obtain⟨c,c0,hc⟩:=slope_num G hs0 S.L0
 refine⟨c,c0,fun x hx=>?_⟩
 obtain⟨lam,m,v,l0,⟨w,A⟩,-,val,sl⟩:=Om_loc (G:=G) (L:=L) hs0 hx.z
 have e:lam•((fun _=>lam⁻¹•x:Cf) 0)=x:=by show lam•lam⁻¹•x=x; rw[smul_smul,mul_inv_cancel₀ l0.ne',one_smul]
 have a0:=G.ha; have a2:0<G.a^2:=by positivity
 have hi:Hf L G.θ x<L/(2*G.θ)+hs:=by
  by_contra h; push Not at h
  have:=Om_far (G:=G) hs0 S.L0 h; rw[hx.O] at this; linarith
 have lo:=(Om_lo (G:=G) (L:=L) (hs:=hs) (x:=x) hx.O.ge).1
 have th:=S.th; have L1:=S.L1; have H0:=S.H0.1
 obtain⟨-,-,-,g,l,-,-,-,-,-,-,hg,-,g1,-⟩:=Om_near (G:=G) (L:=L) (hs:=hs) (lam:=lam) (X:=fun _=>lam⁻¹•x) (i:=0) (w:=w) (by linarith) S.L0 S.L1 (by linarith) (by rw[e]; exact A) (by rw[e]; linarith) (by rw[e]; exact hx.O.ge)
 have s1:=sl g l hg
 have s2:c≤ g 0 2:=by
  rw[ip_eb] at s1
  refine(hc m (Hf L G.θ x) _ _ (abs_le.2 ⟨by linarith,by linarith⟩) (pz_nonneg _) (pz_nonneg _) ?_).trans s1.ge
  rw[hx.O] at val
  have:G.a^2/48≠0:=by positivity
  apply mul_left_cancel₀ this
  rw[mul_zero,val]; ring
 set f:Cf→ℝ:=fun Y=>G.Om L hs (lam•Y 0)
 set X0:Cf:=fun _=>lam⁻¹•x with hX0
 let J:Pt →L[ℝ] Cf:=lam⁻¹•ContinuousLinearMap.single ℝ (fun _:Fin 3=>Pt) 0
 have hJ:∀k,J k=lam⁻¹•Pi.single 0 k:=fun k=>rfl
 have d1:HasStrictFDerivAt f (fderiv ℝ f X0) X0:=hg.cd.hasStrictFDerivAt (by norm_num)
 let b:Pt→ Cf:=fun y=>J y+(X0-J x)
 have ha:HasStrictFDerivAt b J x:=J.hasStrictFDerivAt.add_const (X0-J x)
 have xx:b x=X0:=by show J x+(X0-J x)=X0; abel
 rw[←xx] at d1
 have d2:=d1.comp x ha
 rw[xx] at d2
 have ef:(fun y=>f (b y))=G.Om L hs:=by
  funext y
  have:lam•(b y 0)=y:=by
   show lam•((lam⁻¹•Pi.single (M:=fun _:Fin 3=>Pt) 0 y+(X0-lam⁻¹•Pi.single (M:=fun _:Fin 3=>Pt) 0 x)) 0)=y
   simp only[Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.single_eq_same]
   show lam•(lam⁻¹•y+(lam⁻¹•x-lam⁻¹•x))=y
   rw[sub_self,add_zero,smul_smul,mul_inv_cancel₀ l0.ne',one_smul]
  show G.Om L hs (lam•(b y 0))=_
  rw[this]
 rw[ef] at d2
 refine⟨_,d2,fun k hk=>?_⟩
 show 0<fderiv ℝ f X0 (J k)
 rw[hg.gr,hJ,ip_J]
 exact mul_pos (inv_pos.2 l0) (ip_low g1 s2 hk c0)
end FV
end
section
namespace FV
open Filter Topology Set
variable{ε δ:ℝ} {G:Geo ε δ} {L hs:ℝ} {x:Pt}
lemma Hf_up (h2:0≤ x 2):L/G.θ≤Hf L G.θ x:=by
 have:=G.hθ; unfold Hf; have:0≤1/G.θ*(x 2*(1/Real.sqrt (nq x))):=by positivity
 linarith
lemma In.up (S:Sml G L hs) (h2:0<x 2):In G L hs x:=by
 have:=S.H0.2; have:=S.hs1
 refine⟨?_,fun _=>h2⟩
 rw[Om_far (G:=G) (by linarith) S.L0 (by have:=Hf_up (G:=G) (L:=L) h2.le; linarith)]
 have:=G.ha; positivity
lemma In_open (S:Sml G L hs):IsOpen {x | In G L hs x}:=by
 rw[isOpen_iff_mem_nhds]; intro x hx
 by_cases hz:zc x=0
 ·have o:IsOpen {y:Pt | 0<y 2}:=isOpen_lt continuous_const (by fun_prop)
  exact mem_of_superset (o.mem_nhds (hx.2 hz)) fun y hy=>In.up S hy
 ·obtain⟨-,-,-,-,-,c,-⟩:=Om_loc (G:=G) (L:=L) (by linarith[S.hs1]:0<hs) hz
  filter_upwards[c.eventually (lt_mem_nhds hx.1),zc_cont.continuousAt.eventually_ne hz] with y h1 h2
  exact⟨h1,fun h=>absurd h h2⟩
lemma In_low (S:Sml G L hs):∃B > 0,∀x,0≤G.Om L hs x→(zc x=0→ 0≤ x 2)→-(B*Real.sqrt (nq x))≤ x 2:=by
 have t0:=G.hθ; have:=S.H0.1; have:=S.L0
 refine⟨G.θ*(L/(2*G.θ)+1+L/G.θ),by positivity,fun x h h0=>?_⟩
 by_cases hz:zc x=0
 ·have:=h0 hz; rw[←zc_norm,hz]; simpa using this
 ·have n:=Real.sqrt_pos.2 (nq_pos hz)
  have a:=(Om_lo h).1; unfold Hf at a
  have:-(L/(2*G.θ)+1+L/G.θ)≤1/G.θ*(x 2*(1/Real.sqrt (nq x))):=by linarith
  have:=mul_le_mul_of_nonneg_left this (show 0≤G.θ*Real.sqrt (nq x) by positivity)
  have e:G.θ*Real.sqrt (nq x)*(1/G.θ*(x 2*(1/Real.sqrt (nq x))))=x 2:=by field_simp
  rw[e] at this; linarith
lemma nq_cont:Continuous nq:=by unfold nq; fun_prop
lemma In_clo (S:Sml G L hs) (h:x∈closure {x | In G L hs x}) (h0:x≠0):Cl G L hs x:=by
 obtain⟨B,B0,hB⟩:=In_low S
 have c1:-(B*Real.sqrt (nq x))≤ x 2:=by
  have cl:IsClosed {x:Pt | -(B*Real.sqrt (nq x))≤ x 2}:=isClosed_le (by have:=nq_cont; fun_prop) (by fun_prop)
  exact closure_minimal (fun y hy=>hB y hy.1.le fun z=>(hy.2 z).le) cl h
 by_cases hz:zc x=0
 ·have h2:0≤ x 2:=by rw[←zc_norm,hz] at c1; simpa using c1
  rcases h2.lt_or_eq with h2 | h2
  ·exact(In.up S h2).cl
  ·refine absurd ?_ h0
   have:=zc_norm x; rw[hz] at this; unfold nq at this
   have a:x 0=0:=by simp at this; nlinarith[sq_nonneg (x 0),sq_nonneg (x 1)]
   have b:x 1=0:=by simp at this; nlinarith[sq_nonneg (x 0),sq_nonneg (x 1)]
   ext i; fin_cases i
   ·exact a
   ·exact b
   ·exact h2.symm
 ·obtain⟨-,-,-,-,-,c,-⟩:=Om_loc (G:=G) (L:=L) (by linarith[S.hs1]:0<hs) hz
  refine⟨?_,fun h=>absurd h hz⟩
  by_contra hc; push Not at hc
  obtain⟨y,y1,y2⟩:=mem_closure_iff_nhds.1 h _ (c.eventually (gt_mem_nhds hc))
  exact absurd y2.1 (not_lt.2 y1.le)
lemma nq_smul (s:ℝ) (k:Pt):Real.sqrt (nq (s•k)) = |s| * Real.sqrt (nq k):=by
 have:nq (s•k)=s^2*nq k:=by unfold nq; simp only[PiLp.smul_apply,smul_eq_mul]; ring
 rw[this,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
theorem In_cone (S:Sml G L hs):∃c > 0,∀x k,In G L hs x→ Real.sqrt (nq k)<c*k 2→ In G L hs (x+k):=by
 obtain⟨c1,c10,h1⟩:=Dd_der S
 obtain⟨B,B0,hB⟩:=In_low S
 refine⟨min c1 (1/B),by positivity,fun x k hx hk=>?_⟩
 have k2:0<k 2:=by
  have:=Real.sqrt_nonneg (nq k); by_contra h; push Not at h
  have:=mul_nonpos_of_nonneg_of_nonpos (show 0≤ min c1 (1/B) by positivity) h; linarith
 have hk1:Real.sqrt (nq k)<c1*k 2:=hk.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) k2.le)
 have hk2:B*Real.sqrt (nq k)<k 2:=by
  have:=hk.trans_le (mul_le_mul_of_nonneg_right (min_le_right c1 (1/B)) k2.le)
  have:=mul_lt_mul_of_pos_left this B0
  have e:B*(1/B*k 2)=k 2:=by field_simp
  rwa [e] at this
 by_contra hc
 have cp:Continuous fun s:ℝ=>x+s•k:=by fun_prop
 set A:Set ℝ:={s | 0≤ s}∩{s | ¬ In G L hs (x+s•k)}
 have Ac:IsClosed A:=(isClosed_le continuous_const continuous_id).inter ((In_open S).isClosed_compl.preimage cp)
 have An:A.Nonempty:=⟨1,(zero_le_one:(0:ℝ)≤1),by simpa using hc⟩
 have Ab:BddBelow A:=⟨0,fun s hs=>hs.1⟩
 set s:=sInf A
 have sA:s∈A:=Ac.csInf_mem An Ab
 have s0:0<s:=lt_of_le_of_ne sA.1 fun h=>sA.2 (by rw[←h]; simpa using hx)
 have bef:∀t,0≤ t→ t<s→ In G L hs (x+t•k):=fun t h0 ht=>by by_contra h; exact absurd (csInf_le Ab ⟨h0,h⟩) (not_le.2 ht)
 have clo:x+s•k∈closure {x | In G L hs x}:=by
  have:s∈closure (Ico 0 s):=by rw[closure_Ico s0.ne]; exact⟨s0.le,le_rfl⟩
  exact map_mem_closure (f:=fun s:ℝ=>x+s•k) cp this fun t ht=>bef t ht.1 ht.2
 have ne:x+s•k≠0:=fun h=>by
  have hx':x=(-s)•k:=by rw[neg_smul]; exact eq_neg_of_add_eq_zero_left h
  have b:=hB x hx.1.le fun z=>(hx.2 z).le
  rw[hx',nq_smul,abs_neg,abs_of_pos s0] at b
  have:((-s)•k) 2 = -s*k 2:=rfl
  rw[this] at b
  have:=mul_lt_mul_of_pos_left hk2 s0; linarith
 have d:Dd G L hs (x+s•k):=(Cl.or S (In_clo S clo ne)).resolve_left sA.2
 obtain⟨Φ,hΦ,pΦ⟩:=h1 _ d
 have dl:HasDerivAt (fun t:ℝ=>G.Om L hs (x+t•k)) (Φ k) s:=by
  have:HasDerivAt (fun t:ℝ=>x+t•k) k s:=by simpa using((hasDerivAt_id s).smul_const k).const_add x
  exact hΦ.hasFDerivAt.comp_hasDerivAt s this
 have P:=pΦ k hk1
 have sl:=(hasDerivAt_iff_tendsto_slope.1 dl).eventually (lt_mem_nhds P)
 have:∀ᶠ t in 𝓝[<] s,0<slope (fun t:ℝ=>G.Om L hs (x+t•k)) s t:=sl.filter_mono (nhdsWithin_mono _ fun t ht=>ne_of_lt ht)
 obtain⟨t,t1,t2,t3⟩:=(this.and (Ioo_mem_nhdsLT s0)).exists
 ·rw[slope_def_field,d.O,sub_zero] at t1
  have:=(bef t t2.le t3).1
  have:=div_neg_of_pos_of_neg this (sub_neg.2 t3); linarith
end FV
end
section
namespace FV
open Filter Topology Set Metric
abbrev Pn:=EuclideanSpace ℝ (Fin 3)
def Cgd (D:Set Pn) (p v:Pn):Prop:=∃η > 0,∃r > 0,∀y∈D,y∈ball p r→∀k:Pn,(∃t > 0,‖k-t•v‖<η*t)→ y+k∈ball p r→ y+k∈D
lemma Cgd.inter {D E:Set Pn} {p v:Pn} (h:Cgd D p v) (h':Cgd E p v):Cgd (D∩E) p v:=by
 obtain⟨η,η0,r,r0,h⟩:=h
 obtain⟨η',η0',r',r0',h'⟩:=h'
 refine⟨min η η',by positivity,min r r',by positivity,fun y hy hb k ⟨t,t0,hk⟩ hb'=>⟨?_,?_⟩⟩
 ·exact h y hy.1 (ball_subset_ball (min_le_left _ _) hb) k ⟨t,t0,hk.trans_le (by gcongr; exact min_le_left _ _)⟩ (ball_subset_ball (min_le_left _ _) hb')
 ·exact h' y hy.2 (ball_subset_ball (min_le_right _ _) hb) k ⟨t,t0,hk.trans_le (by gcongr; exact min_le_right _ _)⟩ (ball_subset_ball (min_le_right _ _) hb')
lemma Cgd.nhd {D:Set Pn} {p v:Pn} (h:D∈𝓝 p):Cgd D p v:=by
 obtain⟨r,r0,h⟩:=Metric.mem_nhds_iff.1 h
 exact⟨1,one_pos,r,r0,fun y _ _ k _ hb=>h hb⟩
lemma Cgd.congr {D E:Set Pn} {p v:Pn} (h:Cgd D p v) (e:∀ᶠ y in 𝓝 p,y∈D↔y∈E):Cgd E p v:=by
 obtain⟨η,η0,r,r0,h⟩:=h
 obtain⟨r',r0',e⟩:=Metric.mem_nhds_iff.1 e
 refine⟨η,η0,min r r',by positivity,fun y hy hb k hk hb'=>?_⟩
 exact(e (ball_subset_ball (min_le_right _ _) hb')).1 (h y ((e (ball_subset_ball (min_le_right _ _) hb)).2 hy) (ball_subset_ball (min_le_left _ _) hb) k hk (ball_subset_ball (min_le_left _ _) hb'))
lemma Cgd.der {f:Pn→ℝ} {Φ:Pn →L[ℝ] ℝ} {p v:Pn} (h:HasStrictFDerivAt f Φ p) (hv:0<Φ v):Cgd {y | 0<f y} p v:=by
 set η:=min 1 (Φ v/(4*(‖Φ‖+1))) with hη
 have N:=norm_nonneg Φ
 have η0:0<η:=by positivity
 set e:=Φ v/(4*(‖v‖+1)) with he
 have e0:0<e:=by positivity
 have:=h.isLittleO.def e0
 obtain⟨r,r0,hr⟩:=Metric.eventually_nhds_iff_ball.1 this
 refine⟨η,η0,r,r0,fun y hy hb k ⟨t,t0,hk⟩ hb'=>?_⟩
 have a:=hr (y+k,y) (by rw[←ball_prod_same]; exact⟨hb',hb⟩)
 simp only[add_sub_cancel_left,Real.norm_eq_abs] at a
 have a:=(abs_le.1 a).1
 have n1:‖k‖≤ t*(‖v‖+1):=by
  have:‖k‖≤‖k-t•v‖+‖t•v‖:=by simpa using norm_add_le (k-t•v) (t•v)
  rw[norm_smul,Real.norm_of_nonneg t0.le] at this
  have:η*t≤1*t:=by gcongr; exact min_le_left _ _
  linarith
 have n2:t*Φ v-‖Φ‖*(η*t)≤Φ k:=by
  have b:=(abs_le.1 (Φ.le_opNorm (k-t•v))).1
  rw[map_sub,map_smul,smul_eq_mul] at b
  have:=mul_le_mul_of_nonneg_left hk.le N; linarith
 have n3:‖Φ‖*(η*t)≤ t*Φ v/4:=by
  have:‖Φ‖*η≤Φ v/4:=by
   have:η≤Φ v/(4*(‖Φ‖+1)):=min_le_right _ _
   calc
    _≤(‖Φ‖+1)*(Φ v/(4*(‖Φ‖+1))):=by gcongr; linarith
    _=_:=by field_simp
  have:=mul_le_mul_of_nonneg_right this t0.le; linarith
 have n4:e*‖k‖≤ t*Φ v/4:=by
  calc
   _≤ e*(t*(‖v‖+1)):=by gcongr
   _=_:=by rw[he]; field_simp
 have:=mul_pos t0 hv
 show 0<f (y+k)
 have:0<f y:=hy
 linarith
def IK (η:ℝ) (u k:Pn):Prop:=∃t > 0,‖k-t•u‖<η*t
lemma IK.add {η:ℝ} {u k l:Pn} (h:IK η u k) (h':IK η u l):IK η u (k+l):=by
 obtain⟨t,t0,h⟩:=h; obtain⟨s,s0,h'⟩:=h'
 refine⟨t+s,by positivity,?_⟩
 have:k+l-(t+s)•u=(k-t•u)+(l-s•u):=by rw[add_smul]; abel
 rw[this]; exact(norm_add_le _ _).trans_lt (by linarith)
lemma IK.open {η:ℝ} {u:Pn}:IsOpen {k | IK η u k}:=by
 have:{k | IK η u k}=⋃t:Ioi (0:ℝ),{k | ‖k-(t:ℝ)•u‖<η*t}:=by ext k; simp[IK]
 rw[this]; exact isOpen_iUnion fun t=>isOpen_lt (by fun_prop) continuous_const
def Ge' (D:Set Pn) (p:Pn) (r η:ℝ) (u:Pn):Set Pn:={z | ∃d∈D,d∈ball p r∧(z=d∨IK η u (z-d))}
noncomputable def Pj (a:EuclideanSpace ℝ (Fin 2)) (t:ℝ):Pn:=WithLp.toLp 2 (Fin.snoc (α:=fun _=>ℝ) a.ofLp t)
def hh (q:Pn):EuclideanSpace ℝ (Fin 2):=WithLp.toLp 2 fun i=>q i.castSucc
noncomputable def e3:Pn:=EuclideanSpace.single (Fin.last 2) 1
lemma snl2 (a:Fin 2→ℝ) (t:ℝ):Fin.snoc (α:=fun _=>ℝ) a t (2:Fin 3)=t:=Fin.snoc_last (α:=fun _:Fin 3=>ℝ) t a
lemma Pj_hh (q:Pn):Pj (hh q) (q (Fin.last 2))=q:=by ext i; refine Fin.lastCases ?_ (fun j=>?_) i<;>simp[Pj,hh,snl2]
lemma Pj_sub (a b t s):Pj a t-Pj b s=Pj (a-b) (t-s):=by ext i; refine Fin.lastCases ?_ (fun j=>?_) i<;>simp[Pj,snl2]
lemma Pj_e (c t):‖Pj c t-t•e3‖=‖c‖:=by
 rw[EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,Fin.sum_univ_castSucc]
 simp[Pj,e3,snl2]
lemma Pj_ct (a):Continuous (Pj a):=by
 refine(PiLp.continuous_toLp 2 _).comp (continuous_pi fun i=>?_)
 refine Fin.lastCases ?_ (fun j=>?_) i<;>simp[continuous_const,continuous_id',snl2]
theorem chart1 {D:Set Pn} (Do:IsOpen D) {p u:Pn} (hp:p∈frontier D) {η r:ℝ} (η0:0<η) (r0:0<r)
  (h:∀y∈D,y∈ball p r→∀k:Pn,IK η u k→ y+k∈ball p r→ y+k∈D) (Q:Pn ≃ₗᵢ[ℝ] Pn) (hQ:Q u=e3) :
  ∃(a:NNReal) (g:EuclideanSpace ℝ (Fin 2)→ℝ),LipschitzWith a g∧g 0=0∧∀y∈ball p r,y∈D↔g (hh (Q (y-p)))<Q (y-p) (Fin.last 2):=by
 rw[Do.frontier_eq] at hp
 set E:=Ge' D p r η u
 have F1:∀z∈E,∀k,IK η u k→ z+k∈E:=by
  rintro z ⟨d,d1,d2,h⟩ k hk
  refine⟨d,d1,d2,.inr ?_⟩
  rcases h with rfl | h
  ·simpa using hk
  ·have:=h.add hk; rwa [show z-d+k=z+k-d by abel] at this
 have F2:IsOpen E:=by
  rw[isOpen_iff_mem_nhds]
  rintro z ⟨d,d1,d2,h⟩
  rcases h with rfl | h
  ·exact mem_of_superset ((Do.inter isOpen_ball).mem_nhds ⟨d1,d2⟩) fun y hy=>⟨y,hy.1,hy.2,.inl rfl⟩
  ·have:IsOpen {z | IK η u (z-d)}:=IK.open.preimage (continuous_id.sub continuous_const)
   exact mem_of_superset (this.mem_nhds h) fun y hy=>⟨d,d1,d2,.inr hy⟩
 have F3:∀z∈ball p r,z∈E↔z∈D:=fun z hz=>by
  constructor
  ·rintro⟨d,d1,d2,h'⟩
   rcases h' with rfl | h'
   ·exact d1
   ·have:=h d d1 d2 _ h' (by simpa using hz); simpa using this
  ·exact fun hd=>⟨z,hd,hz,.inl rfl⟩
 have F4:p∉E:=fun h=>hp.2 ((F3 p (mem_ball_self r0)).1 h)
 let S:EuclideanSpace ℝ (Fin 2)→ Set ℝ:=fun a=>{t | p+Q.symm (Pj a t)∈E}
 have hu:Q.symm e3=u:=by rw[←hQ,Q.symm_apply_apply]
 have M:∀a b t s,s∈S b→‖a-b‖<η*(t-s)→ t∈S a:=fun a b t s hs hh=>by
  have ts:0<t-s:=by by_contra h; push Not at h; have:=mul_nonpos_of_nonneg_of_nonpos η0.le h; linarith[norm_nonneg (a-b)]
  have k:IK η u (Q.symm (Pj (a-b) (t-s))):=by
   refine⟨t-s,ts,?_⟩
   rw[←hu,←map_smul,←map_sub,LinearIsometryEquiv.norm_map,Pj_e]; exact hh
  have:=F1 _ hs _ k
  rwa [add_assoc,←map_add,←Pj_sub,add_sub_cancel] at this
 have z0:Pj 0 0=0:=by have:=Pj_sub 0 0 0 0; simpa using this.symm
 have n0:(0:ℝ)∉S 0:=fun h=>F4 (by simpa[S,z0] using h)
 have s0:∀t > 0,t∈S 0:=fun t ht=>by
  obtain⟨d,d1,d2⟩:=Metric.mem_closure_iff.1 hp.1 (min r (η*t)) (by positivity)
  refine⟨d,d1,mem_ball'.2 (d2.trans_le (min_le_left _ _)),.inr ⟨t,ht,?_⟩⟩
  have:Pj 0 t=t•e3:=by have:=Pj_e 0 t; rw[norm_zero,norm_eq_zero,sub_eq_zero] at this; exact this
  rw[this,map_smul,hu,show p+t•u-d-t•u=p-d by abel,←dist_eq_norm]
  exact d2.trans_le (min_le_right _ _)
 have ne:∀a,(S a).Nonempty:=fun a=>⟨2+‖a‖/η,M a 0 _ 1 (s0 1 one_pos) (by
  rw[sub_zero,show 2+‖a‖/η-1=1+‖a‖/η by ring,mul_add,mul_div_cancel₀ _ η0.ne']; linarith)⟩
 have lo:∀a,∀t∈S a,-(‖a‖/η)≤ t:=fun a t ht=>by
  by_contra hc; push Not at hc
  refine n0 (M 0 a 0 t ht ?_)
  rw[zero_sub,norm_neg]
  have:=mul_lt_mul_of_pos_left hc η0
  rw[mul_neg,mul_div_cancel₀ _ η0.ne'] at this; linarith
 have bb:∀a,BddBelow (S a):=fun a=>⟨_,lo a⟩
 have iff:∀a t,t∈S a↔sInf (S a)<t:=fun a t=>by
  constructor
  ·intro ht
   have o:IsOpen (S a):=F2.preimage (continuous_const.add (Q.symm.continuous.comp (Pj_ct a)))
   obtain⟨ε,e0,he⟩:=Metric.isOpen_iff.1 o t ht
   have:t-ε/2∈S a:=he (by rw[mem_ball,Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos (by positivity)]; linarith)
   exact(csInf_le (bb a) this).trans_lt (by linarith)
  ·intro ht
   obtain⟨s,h1,h2⟩:=exists_lt_of_csInf_lt (ne a) ht
   exact M a a t s h1 (by rw[sub_self,norm_zero]; exact mul_pos η0 (by linarith))
 refine⟨(1/η).toNNReal,fun a=>sInf (S a),LipschitzWith.of_le_add_mul _ fun a b=>?_,?_,fun y hy=>?_⟩
 ·rw[Real.coe_toNNReal _ (by positivity),dist_eq_norm]
  refine le_of_forall_pos_le_add fun ε e0=>?_
  obtain⟨s,h1,h2⟩:=exists_lt_of_csInf_lt (ne b) (show sInf (S b)<sInf (S b)+ε/2 by linarith)
  have:s+1/η*‖a-b‖+ε/2∈S a:=M a b _ s h1 (by
   rw[show s+1/η*‖a-b‖+ε/2-s=1/η*‖a-b‖+ε/2 by ring,mul_add,←mul_assoc,mul_one_div_cancel η0.ne',one_mul]
   have:=mul_pos η0 e0; linarith)
  exact(csInf_le (bb a) this).trans (by linarith)
 ·have:S 0=Ioi 0:=by
   ext t; constructor
   ·intro ht; by_contra hc; simp only[mem_Ioi,not_lt] at hc
    rcases hc.lt_or_eq with h1 | h1
    ·exact n0 (M 0 0 0 t ht (by rw[sub_self,norm_zero]; exact mul_pos η0 (by linarith)))
    ·rw[h1] at ht; exact n0 ht
   ·exact s0 t
  show sInf (S 0)=0
  rw[this,csInf_Ioi]
 ·rw[←F3 y hy]
  refine Iff.trans ?_ (iff _ _)
  show y∈E↔p+Q.symm (Pj (hh (Q (y-p))) (Q (y-p) (Fin.last 2)))∈E
  rw[Pj_hh,Q.symm_apply_apply,add_sub_cancel]
theorem chart {D:Set Pn} (Do:IsOpen D) {p v:Pn} (hp:p∈frontier D) (h:Cgd D p v) (v0:v≠0) :
  ∃(Q:Pn ≃ₗᵢ[ℝ] Pn) (r:ℝ) (a:NNReal) (g:EuclideanSpace ℝ (Fin 2)→ℝ),0<r∧LipschitzWith a g∧g 0=0 ∧
   ∀y∈ball p r,y∈D↔g (hh (Q (y-p)))<Q (y-p) (Fin.last 2):=by
 obtain⟨η,η0,r,r0,h⟩:=h
 have n0:=norm_pos_iff.2 v0
 set u:=‖v‖⁻¹•v with hu
 have u1:‖u‖=‖e3‖:=by rw[hu,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ n0.ne']; simp[e3]
 obtain⟨a,g,h1,h2,h3⟩:=chart1 Do hp (u:=u) (η:=η/‖v‖) (by positivity) r0 (fun y hy hb k ⟨t,t0,hk⟩ hb'=>h y hy hb k ⟨t/‖v‖,by positivity,by
  rw[hu,smul_smul] at hk; rw[div_eq_mul_inv]; convert hk using 1; ring⟩ hb') (Submodule.reflection (ℝ ∙ (u-e3))ᗮ) (Submodule.reflection_sub u1)
 exact⟨_,r,a,g,r0,h1,h2,h3⟩
open OMA.S_burdzy_fleming_viot_lipschitz_nonextinction in
theorem lip_of {D:Set Pn} (Do:IsOpen D) (h:∀p∈frontier D,∃v≠0,Cgd D p v):HasLipschitzBoundary (d:=2) D:=fun p hp=>by
 obtain⟨v,v0,h⟩:=h p hp
 exact chart Do hp h v0
end FV
end
section
namespace FV
open Filter Topology Set MeasureTheory
open scoped Pointwise
variable{ε δ:ℝ} {G:Geo ε δ} {L hs:ℝ} {x:Pt}
def HS (i:Fin 3) (σ:ℝ):Set Pt:={y | σ*y i<1}
def Rm (G:Geo ε δ) (L hs:ℝ):Set Pt:={x | In G L hs x}∩(HS 0 1∩(HS 0 (-1)∩(HS 1 1∩(HS 1 (-1)∩HS 2 1))))
lemma HS_open (i σ):IsOpen (HS i σ):=isOpen_lt (by fun_prop) continuous_const
lemma HS_good {i:Fin 3} {σ:ℝ} {p v:Pt} (h:σ*p i<1∨σ*v i<0):Cgd (HS i σ) p v:=by
 rcases h with h | h
 ·exact Cgd.nhd ((HS_open i σ).mem_nhds h)
 ·have d:HasStrictFDerivAt (fun y:Pt=>1-σ*y i) (-(σ•(EuclideanSpace.proj i:Pt →L[ℝ] ℝ))) p:=
   (((EuclideanSpace.proj i:Pt →L[ℝ] ℝ).hasStrictFDerivAt (x:=p)).const_mul σ).const_sub 1
  refine(Cgd.der d (v:=v) (by simpa using h)).congr (.of_forall fun y=>?_)
  show 0<1-σ*y i↔σ*y i<1
  constructor<;>intro<;>linarith
lemma Rm_open (S:Sml G L hs):IsOpen (Rm G L hs):=(In_open S).inter ((HS_open _ _).inter ((HS_open _ _).inter ((HS_open _ _).inter ((HS_open _ _).inter (HS_open _ _)))))
lemma Rm_mem:x∈Rm G L hs↔In G L hs x∧|x 0| < 1∧|x 1| < 1∧x 2<1:=by
 simp only[Rm,HS,mem_inter_iff,mem_setOf_eq,abs_lt,one_mul,neg_mul]
 constructor
 ·rintro⟨a,b,c,d,e,f⟩; exact⟨a,⟨by linarith,b⟩,⟨by linarith,d⟩,f⟩
 ·rintro⟨a,⟨b,c⟩,⟨d,e⟩,f⟩; exact⟨a,c,by linarith,e,by linarith,f⟩
lemma Rm_clo (h:x∈closure (Rm G L hs)):x∈closure {x | In G L hs x}∧|x 0|≤1∧|x 1|≤1∧x 2≤1:=by
 refine⟨closure_mono (fun y hy=>hy.1) h,?_⟩
 have cl:IsClosed ({x:Pt | |x 0|≤1}∩({x:Pt | |x 1|≤1}∩{x:Pt | x 2≤1})):=
  (isClosed_le (by fun_prop) continuous_const).inter ((isClosed_le (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_const))
 exact closure_minimal (fun y hy=>by have:=Rm_mem.1 hy; exact⟨this.2.1.le,this.2.2.1.le,this.2.2.2.le⟩) cl h
lemma nn_split (x:Pt):nn x=nq x+x 2^2:=by unfold nn nq; ring
lemma nn_norm (x:Pt):nn x=‖x‖^2:=by rw[EuclideanSpace.norm_sq_eq]; simp[Fin.sum_univ_three,nn]
lemma Rm_bd (S:Sml G L hs):∃ρ,∀x∈Rm G L hs,nn x≤ρ:=by
 obtain⟨B,B0,hB⟩:=In_low S
 refine⟨2+(1+B*2)^2,fun x hx=>?_⟩
 obtain⟨a,b,c,d⟩:=Rm_mem.1 hx
 have q:nq x≤2:=by unfold nq; have:=(sq_lt_one_iff_abs_lt_one _).2 b; have:=(sq_lt_one_iff_abs_lt_one _).2 c; linarith
 have s:Real.sqrt (nq x)≤2:=Real.sqrt_le_iff.2 ⟨by norm_num,by linarith⟩
 have l:=hB x a.1.le fun z=>(a.2 z).le
 have:=mul_le_mul_of_nonneg_left s B0.le
 have:x 2^2≤(1+B*2)^2:=sq_le_sq' (by linarith) (by linarith)
 rw[nn_split]; linarith
lemma Rm_bdd (S:Sml G L hs):Bornology.IsBounded (Rm G L hs):=by
 obtain⟨ρ,h⟩:=Rm_bd S
 refine(Metric.isBounded_iff_subset_closedBall 0).2 ⟨Real.sqrt ρ,fun x hx=>?_⟩
 rw[mem_closedBall_zero_iff]; refine Real.le_sqrt_of_sq_le ?_; rw[←nn_norm]; exact h x hx
lemma cone_open (c:ℝ):IsOpen {k:Pt | Real.sqrt (nq k)<c*k 2}:=isOpen_lt (by have:=nq_cont; fun_prop) (by fun_prop)
lemma In_good (S:Sml G L hs):∃c > 0,∀p v:Pt,Real.sqrt (nq v)<c*v 2→ Cgd {x | In G L hs x} p v:=by
 obtain⟨c,c0,h⟩:=In_cone S
 refine⟨c,c0,fun p v hv=>?_⟩
 obtain⟨η,η0,hη⟩:=Metric.isOpen_iff.1 (cone_open c) v hv
 refine⟨η,η0,1,one_pos,fun y hy _ k ⟨t,t0,hk⟩ _=>h y k hy ?_⟩
 have m:t⁻¹•k∈Metric.ball v η:=by
  rw[mem_ball_iff_norm]
  have:t⁻¹•k-v=t⁻¹•(k-t•v):=by rw[smul_sub,smul_smul,inv_mul_cancel₀ t0.ne',one_smul]
  rw[this,norm_smul,norm_inv,Real.norm_of_nonneg t0.le,inv_mul_lt_iff₀ t0]; linarith
 have q:Real.sqrt (nq (t⁻¹•k))<c*(t⁻¹•k) 2:=hη m
 rw[nq_smul,abs_of_pos (inv_pos.2 t0)] at q
 have e:c*(t⁻¹•k) 2=t⁻¹*(c*k 2):=by show c*(t⁻¹*k 2)=_; ring
 rw[e] at q; exact lt_of_mul_lt_mul_left q (inv_pos.2 t0).le
theorem Rm_lip (S:Sml G L hs):OMA.S_burdzy_fleming_viot_lipschitz_nonextinction.HasLipschitzBoundary (d:=2) (Rm G L hs):=by
 obtain⟨c,c0,hc⟩:=In_good S
 refine lip_of (Rm_open S) fun p hp=>?_
 obtain⟨-,a,b,d⟩:=Rm_clo (frontier_subset_closure hp)
 have sq:∀t:ℝ,|t|≤1→ t^2≤1:=fun t ht=>(sq_le_one_iff_abs_le_one t).2 ht
 have key:∀t:ℝ,|t|≤1→(1*t<1∨1*(-t)<0)∧(-1*t<1∨-1*(-t)<0):=fun t ht=>by
  constructor
  ·rcases lt_or_ge t 1 with h | h
   ·left; linarith
   ·right; linarith
  ·rcases lt_or_ge (-1) t with h | h
   ·left; linarith
   ·right; linarith
 have fin:∀s:ℝ,s≠0→ Cgd {x | In G L hs x} p (!₂[-p 0,-p 1,s])→(1*p 2<1∨1*s<0)→∃v≠0,Cgd (Rm G L hs) p v:=fun s s0 h1 h2=>by
  refine⟨!₂[-p 0,-p 1,s],fun h=>s0 (by have:=congrArg (fun y:Pt=>y 2) h; simpa using this),?_⟩
  exact h1.inter ((HS_good (key _ a).1).inter ((HS_good (key _ a).2).inter ((HS_good (key _ b).1).inter ((HS_good (key _ b).2).inter (HS_good h2)))))
 rcases d.lt_or_eq with d | d
 ·refine fin (3/c) (by positivity) (hc _ _ ?_) (.inl (by linarith))
  have:c*(!₂[-p 0,-p 1,3/c]:Pt) 2=3:=by simp; field_simp
  rw[this]
  refine(Real.sqrt_lt' (by norm_num)).2 ?_
  have:=sq _ a; have:=sq _ b
  unfold nq; simp; linarith
 ·refine fin (-1) (by norm_num) (Cgd.nhd ?_) (.inr (by norm_num))
  have o:IsOpen {y:Pt | 0<y 2}:=isOpen_lt continuous_const (by fun_prop)
  exact mem_of_superset (o.mem_nhds (show 0<p 2 by linarith)) fun y hy=>In.up S hy
noncomputable def ez:Pt:=EuclideanSpace.single 2 1
lemma ez0:ez 0=0:=by simp[ez]
lemma ez1:ez 1=0:=by simp[ez]
lemma ez2:ez 2=1:=by simp[ez]
lemma add_ez (x:Pt) (s:ℝ):(x+s•ez) 0=x 0∧(x+s•ez) 1=x 1∧(x+s•ez) 2=x 2+s:=by simp only[PiLp.add_apply,PiLp.smul_apply,ez0,ez1,ez2,smul_eq_mul,mul_zero,mul_one,add_zero,and_self]
lemma cone_ez {c s:ℝ} (c0:0<c) (s0:0<s):Real.sqrt (nq (s•ez))<c*(s•ez) 2:=by
 have:nq (s•ez)=0:=by unfold nq; simp only[PiLp.smul_apply,ez0,ez1]; simp
 rw[this,Real.sqrt_zero]; simp only[PiLp.smul_apply,ez2,smul_eq_mul,mul_one]; positivity
theorem Rm_conn (S:Sml G L hs):IsConnected (Rm G L hs):=by
 obtain⟨c,c0,hc⟩:=In_cone S
 set U:Set Pt:={y | 0<y 2}∩(HS 0 1∩(HS 0 (-1)∩(HS 1 1∩(HS 1 (-1)∩HS 2 1)))) with hU
 have cH:∀i σ,Convex ℝ (HS i σ):=fun i σ=>by
  have:IsLinearMap ℝ fun y:Pt=>σ*y i:=⟨fun a b=>by simp[mul_add],fun a b=>by simp; ring⟩
  exact convex_halfSpace_lt this 1
 have cU:Convex ℝ U:=by
  have:IsLinearMap ℝ fun y:Pt=>y 2:=⟨fun a b=>by simp,fun a b=>by simp⟩
  exact(convex_halfSpace_gt this 0).inter ((cH _ _).inter ((cH _ _).inter ((cH _ _).inter ((cH _ _).inter (cH _ _)))))
 have UD:U⊆Rm G L hs:=fun y hy=>⟨In.up S hy.1,hy.2⟩
 have Um:∀y:Pt,y∈U↔0<y 2∧|y 0| < 1∧|y 1| < 1∧y 2<1:=fun y=>by
  simp only[hU,HS,mem_inter_iff,mem_setOf_eq,abs_lt,one_mul,neg_mul]
  constructor
  ·rintro⟨a,b,c,d,e,f⟩; exact⟨a,⟨by linarith,b⟩,⟨by linarith,d⟩,f⟩
  ·rintro⟨a,⟨b,c⟩,⟨d,e⟩,f⟩; exact⟨a,c,by linarith,e,by linarith,f⟩
 have o:(0:Pt)+(1/2:ℝ)•ez∈U:=by rw[Um]; obtain⟨h0,h1,h2⟩:=add_ez 0 (1/2); rw[h0,h1,h2]; simp; norm_num
 refine⟨⟨_,UD o⟩,isPreconnected_of_forall ((0:Pt)+(1/2:ℝ)•ez) fun y hy=>?_⟩
 obtain⟨a,b,d,e⟩:=Rm_mem.1 hy
 set T:=max 0 (1/2-y 2)
 have T0:0≤T:=le_max_left _ _
 have T1:1/2-y 2≤T:=le_max_right _ _
 have T2:y 2+T<1:=by rcases max_choice 0 (1/2-y 2) with h | h<;>(rw[show T=_ from h]; linarith)
 set I:Set Pt:=(fun s:ℝ=>y+s•ez) '' Icc 0 T
 have pI:IsPreconnected I:=isPreconnected_Icc.image _ (by fun_prop)
 have top:y+T•ez∈U:=by rw[Um]; obtain⟨h0,h1,h2⟩:=add_ez y T; rw[h0,h1,h2]; exact⟨by linarith,b,d,T2⟩
 refine⟨U∪I,union_subset UD ?_,.inl o,.inr ⟨0,⟨le_rfl,T0⟩,by simp⟩,IsPreconnected.union _ top ⟨T,⟨T0,le_rfl⟩,rfl⟩ cU.isPreconnected pI⟩
 rintro _ ⟨s,⟨s0,s1⟩,rfl⟩
 obtain⟨h0,h1,h2⟩:=add_ez y s
 refine Rm_mem.2 ⟨?_,by rwa [h0],by rwa [h1],by rw[h2]; linarith⟩
 rcases s0.eq_or_lt with h | h
 ·rw[←h]; simpa using a
 ·exact hc y _ a (cone_ez c0 h)
lemma null_dir {s:Set Pt} (sb:Bornology.IsBounded s) (sm:MeasurableSet s) (v:Pt) (h:∀x∈s,∀t > (0:ℝ),x+t•v∉s):volume s=0:=by
 refine Measure.addHaar_eq_zero_of_disjoint_translates volume (fun n:ℕ=>((1:ℝ)/(n+1))•v) ?_ ?_ sm
 ·refine(Metric.isBounded_iff_subset_closedBall 0).2 ⟨‖v‖,?_⟩
  rintro _ ⟨n,rfl⟩
  rw[mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by positivity)).2 (by linarith[(Nat.cast_nonneg n:(0:ℝ)≤ n)]))
 ·have key:∀m n:ℕ,m<n→ Disjoint ({((1:ℝ)/(m+1))•v}+s) ({((1:ℝ)/(n+1))•v}+s):=fun m n hmn=>by
   rw[Set.disjoint_left]
   rintro z hz hz'
   simp only[singleton_add,mem_image] at hz hz'
   obtain⟨x,hx,rfl⟩:=hz; obtain⟨y,hy,e⟩:=hz'
   have t:(0:ℝ)<1/(m+1)-1/(n+1):=sub_pos.2 (one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.succ_lt_succ hmn))
   refine h x hx _ t ?_
   rw[sub_smul]
   have:x+((1/((m:ℝ)+1))•v-(1/((n:ℝ)+1))•v)=y:=by have:=eq_sub_of_add_eq' e; rw[this]; abel
   rwa [this]
  intro m n hmn
  rcases hmn.lt_or_gt with h | h
  ·exact key m n h
  ·exact(key n m h).symm
theorem Rm_null (S:Sml G L hs):volume (frontier (Rm G L hs))=0:=by
 obtain⟨c,c0,hc⟩:=In_cone S
 set F:=frontier (Rm G L hs) with hF
 have Fb:Bornology.IsBounded F:=(Rm_bdd S).closure.subset frontier_subset_closure
 have Fm:MeasurableSet F:=isClosed_frontier.measurableSet
 have pl:∀(i:Fin 3) (a:ℝ),volume (F∩{x | x i=a})=0:=fun i a=>by
  have cl:IsClosed {x:Pt | x i=a}:=isClosed_eq (by fun_prop) continuous_const
  refine null_dir (Fb.subset inter_subset_left) (Fm.inter cl.measurableSet) (EuclideanSpace.single i 1) fun x hx t t0 h=>?_
  have a1:x i=a:=hx.2
  have a2:(x+t•EuclideanSpace.single i (1:ℝ):Pt) i=a:=h.2
  simp at a2; linarith
 have bx:volume (F∩{x | |x 0| < 1∧|x 1| < 1∧x 2<1})=0:=by
  have op:IsOpen ({x:Pt | |x 0| < 1}∩({x:Pt | |x 1| < 1}∩{x:Pt | x 2<1})):=
   (isOpen_lt (by fun_prop) continuous_const).inter ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const))
  refine null_dir (Fb.subset inter_subset_left) (Fm.inter op.measurableSet) ez fun x hx t t0 h=>?_
  have xc:=(Rm_clo (frontier_subset_closure hx.1)).1
  have cn:ContinuousAt (fun d:Pt=>x+t•ez-d) x:=by fun_prop
  have m:x+t•ez-x∈{k:Pt | Real.sqrt (nq k)<c*k 2}:=by rw[add_sub_cancel_left]; exact cone_ez c0 t0
  obtain⟨d,d1,d2⟩:=mem_closure_iff_nhds.1 xc _ (cn.preimage_mem_nhds ((cone_open c).mem_nhds m))
  have i:=hc d _ d2 d1
  rw[add_sub_cancel] at i
  have:x+t•ez∈Rm G L hs:=Rm_mem.2 ⟨i,h.2⟩
  have h1:=h.1; rw[hF,(Rm_open S).frontier_eq] at h1; exact h1.2 this
 refine measure_mono_null (t:=(F∩{x | |x 0| < 1∧|x 1| < 1∧x 2<1})∪((F∩{x | x 0=1})∪((F∩{x | x 0 = -1})∪((F∩{x | x 1=1})∪((F∩{x | x 1 = -1})∪(F∩{x | x 2=1})))))) (fun x hx=>?_) ?_
 ·obtain⟨-,a,b,d⟩:=Rm_clo (frontier_subset_closure hx)
  have k:∀t:ℝ,|t|≤1→|t| < 1∨t=1∨t = -1:=fun t ht=>ht.lt_or_eq.imp id fun h=>(abs_eq zero_le_one).1 h
  simp only[mem_union,mem_inter_iff,mem_setOf_eq,hx,true_and]
  have:=k _ a; have:=k _ b; have:=d.lt_or_eq; tauto
 ·simp only[measure_union_null_iff,bx,pl,and_self]
end FV
end
section
namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal
noncomputable def tent (x:ℝ):ℝ:=max 0 (min x (1-x))
noncomputable def clamp (x:ℝ):ℝ:=max 0 (min x 1)
noncomputable def brK (s t:ℝ):ℝ:=min (clamp s) (clamp t)-clamp s*clamp t
lemma brK_rec (s t:ℝ) :
  brK s t=tent s*tent t+(brK (2*s) (2*t)+brK (2*s-1) (2*t-1))/2:=by
 have h1:∀x:ℝ,x≤0→ clamp x=0:=fun x h=>by simp[clamp,h]
 have h2:∀x:ℝ,0≤ x→ x≤1→ clamp x=x:=fun x h h'=>by simp[clamp,h,h']
 have h3:∀x:ℝ,1≤ x→ clamp x=1:=fun x h=>by simp[clamp,h]
 have t1:∀x:ℝ,x≤0→ tent x=0:=fun x h=>by simp[tent,h]
 have t2:∀x:ℝ,0≤ x→ x≤1/2→ tent x=x:=fun x h h'=>by rw[tent,min_eq_left (by linarith),max_eq_right h]
 have t3:∀x:ℝ,1/2≤ x→ x≤1→ tent x=1-x:=fun x h h'=>by rw[tent,min_eq_right (by linarith),max_eq_right (by linarith)]
 have t4:∀x:ℝ,1≤ x→ tent x=0:=fun x h=>by rw[tent,min_eq_right (by linarith),max_eq_left (by linarith)]
 unfold brK
 rcases le_total s 0 with s0 | s0
 ·rw[h1 s s0,h1 (2*s) (by linarith),h1 (2*s-1) (by linarith),t1 s s0]
  have:∀x,0≤ clamp x:=fun x=>le_max_left _ _
  simp[this]
 rcases le_total t 0 with t0 | t0
 ·rw[h1 t t0,h1 (2*t) (by linarith),h1 (2*t-1) (by linarith),t1 t t0]
  have:∀x,0≤ clamp x:=fun x=>le_max_left _ _
  simp[this]
 rcases le_total 1 s with s1 | s1
 ·rw[h3 s s1,h3 (2*s) (by linarith),h3 (2*s-1) (by linarith),t4 s s1]
  have:∀x,clamp x≤1:=fun x=>max_le zero_le_one (min_le_right _ _)
  simp[this]
 rcases le_total 1 t with t1' | t1'
 ·rw[h3 t t1',h3 (2*t) (by linarith),h3 (2*t-1) (by linarith),t4 t t1']
  have:∀x,clamp x≤1:=fun x=>max_le zero_le_one (min_le_right _ _)
  simp[this]
 rw[h2 s s0 s1,h2 t t0 t1']
 rcases le_total s (1/2) with a | a<;>rcases le_total t (1/2) with b | b
 ·rw[t2 s s0 a,t2 t t0 b,h2 (2*s) (by linarith) (by linarith),h2 (2*t) (by linarith) (by linarith),
   h1 (2*s-1) (by linarith),h1 (2*t-1) (by linarith)]
  rcases le_total s t with h | h
  ·rw[min_eq_left h,min_eq_left (by linarith)]; simp; ring
  ·rw[min_eq_right h,min_eq_right (by linarith)]; simp; ring
 ·rw[t2 s s0 a,t3 t b t1',h2 (2*s) (by linarith) (by linarith),h3 (2*t) (by linarith),
   h1 (2*s-1) (by linarith),h2 (2*t-1) (by linarith) (by linarith),min_eq_left (by linarith),
   min_eq_left (by linarith),min_eq_left (by linarith)]; ring
 ·rw[t3 s a s1,t2 t t0 b,h2 (2*t) (by linarith) (by linarith),h3 (2*s) (by linarith),
   h1 (2*t-1) (by linarith),h2 (2*s-1) (by linarith) (by linarith),min_eq_right (by linarith),
   min_eq_right (by linarith),min_eq_right (by linarith)]; ring
 ·rw[t3 s a s1,t3 t b t1',h2 (2*s-1) (by linarith) (by linarith),
   h2 (2*t-1) (by linarith) (by linarith),
   h3 (2*s) (by linarith),h3 (2*t) (by linarith)]
  rcases le_total s t with h | h
  ·rw[min_eq_left h,min_eq_left (by linarith:2*s-1≤2*t-1)]; simp; ring
  ·rw[min_eq_right h,min_eq_right (by linarith:2*t-1≤2*s-1)]; simp; ring
lemma sum_range_two_mul (f:ℕ→ℝ) (M:ℕ) :
  ∑k∈Finset.range (2*M),f k =∑k∈Finset.range M,(f (2*k)+f (2*k+1)):=by
 induction M with
 | zero=>simp
 | succ M ih=>
  rw[show 2*(M+1)=2*M+1+1 by ring,Finset.sum_range_succ,Finset.sum_range_succ,ih,
   Finset.sum_range_succ]; ring
noncomputable def sch (p:ℕ×ℕ) (t:ℝ):ℝ:=(√2)⁻¹^p.1*tent (2^p.1*t-p.2)
lemma continuous_tent:Continuous tent:=by unfold tent; fun_prop
lemma continuous_sch (p:ℕ×ℕ):Continuous (sch p):=by unfold sch; exact continuous_const.mul (continuous_tent.comp (by fun_prop))
lemma brK_expand (s t:ℝ) (N:ℕ) :
  brK s t =∑n∈Finset.range N,∑k∈Finset.range (2^n),sch (n,k) s*sch (n,k) t
   + (1/2)^N *∑k∈Finset.range (2^N),brK (2^N*s-k) (2^N*t-k):=by
 induction N with
 | zero=>simp
 | succ N ih=>
  rw[Finset.sum_range_succ,ih,add_assoc]
  congr 1
  rw[pow_succ 2 N,mul_comm (2^N) 2,sum_range_two_mul,Finset.mul_sum,Finset.mul_sum,
   ←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _=>?_
  rw[brK_rec]
  have h2:(√2)⁻¹^N*(√2)⁻¹^N=(1/2:ℝ)^N:=by rw[←mul_pow,←mul_inv,Real.mul_self_sqrt (by norm_num)]; norm_num
  have e:sch (N,k) s*sch (N,k) t =
    (1/2)^N*(tent (2^N*s-k)*tent (2^N*t-k)):=by
   rw[←h2]; simp only[sch]; ring
  rw[e]
  push_cast
  rw[show 2^(N+1)*s-2*(k:ℝ)=2*(2^N*s-k) by ring,
   show 2^(N+1)*t-2*(k:ℝ)=2*(2^N*t-k) by ring,
   show 2^(N+1)*s-(2*(k:ℝ)+1)=2*(2^N*s-k)-1 by ring,
   show 2^(N+1)*t-(2*(k:ℝ)+1)=2*(2^N*t-k)-1 by ring]
  ring
lemma clamp_mem (x:ℝ):0≤ clamp x∧clamp x≤1:=
 ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩
lemma tent_nonneg (x:ℝ):0≤ tent x:=le_max_left _ _
lemma sum_tele (a:ℝ) (M:ℕ) :
  ∑k∈Finset.range M,(clamp (a-k)-clamp (a-k-1))≤1:=by
 have:∑k∈Finset.range M,(clamp (a-k)-clamp (a-k-1))=clamp a-clamp (a-M):=by
  induction M with
  | zero=>simp
  | succ M ih=>rw[Finset.sum_range_succ,ih]; push_cast; rw[sub_add_eq_sub_sub]; ring
 rw[this]; linarith[(clamp_mem a).2,(clamp_mem (a-M)).1]
lemma clamp_diff (y:ℝ):tent y≤ clamp y-clamp (y-1) ∧
  clamp y*(1-clamp y)≤ clamp y-clamp (y-1):=by
 unfold tent clamp
 rcases le_total y 0 with h | h
 ·rw[min_eq_left (by linarith),min_eq_left (by linarith),min_eq_left (by linarith),max_eq_left h,
   max_eq_left (by linarith)]; simp
 rcases le_total y 1 with h1 | h1
 ·rw[min_eq_left h1,min_eq_left (by linarith:y-1≤1),max_eq_right h,
   max_eq_left (by linarith:y-1≤0)]
  refine⟨?_,by nlinarith⟩
  rw[sub_zero]; exact max_le h (min_le_left _ _)
 ·rw[min_eq_right h1,min_eq_right (by linarith),max_eq_left (by linarith),max_eq_right zero_le_one]
  have:max 0 (min (y-1) 1)≤1:=max_le zero_le_one (min_le_right _ _)
  constructor<;>linarith
lemma sum_tent_le (a:ℝ) (M:ℕ):∑k∈Finset.range M,tent (a-k)≤1:=
 le_trans (Finset.sum_le_sum fun k _=>(clamp_diff (a-(k:ℝ))).1) (sum_tele a M)
lemma brK_bound (s t:ℝ):0≤ brK s t∧brK s t≤ clamp s*(1-clamp s):=by
 have hs:=clamp_mem s
 have ht:=clamp_mem t
 unfold brK
 rcases le_total (clamp s) (clamp t) with h | h
 ·rw[min_eq_left h]; constructor<;>nlinarith
 ·rw[min_eq_right h]; constructor<;>nlinarith
lemma cov_tendsto (s t:ℝ) :
  Tendsto (fun N=>∑n∈Finset.range N,∑k∈Finset.range (2^n),sch (n,k) s*sch (n,k) t)
   atTop (𝓝 (brK s t)):=by
 have h:Tendsto (fun N:ℕ=>(1/2:ℝ)^N *
   ∑k∈Finset.range (2^N),brK (2^N*s-k) (2^N*t-k)) atTop (𝓝 0):=by
  refine squeeze_zero (fun N=>?_) (fun N=>?_)
   (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num))
  ·exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _=>(brK_bound _ _).1)
  ·refine mul_le_of_le_one_right (by positivity) (le_trans (Finset.sum_le_sum fun k _=>?_)
    (sum_tele (2^N*s) (2^N)))
   exact(brK_bound _ _).2.trans (clamp_diff _).2
 have:=(tendsto_const_nhds (x:=brK s t)).sub h
 rw[sub_zero] at this
 refine this.congr fun N=>?_
 rw[sub_eq_iff_eq_add]; exact brK_expand s t N
end Burdzy
end
section
namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal
abbrev Om1:=ℕ×ℕ→ℝ
noncomputable def P1:Measure Om1:=Measure.infinitePi fun _=>gaussianReal 0 1
instance:IsProbabilityMeasure P1:=by unfold P1; infer_instance
lemma coord_law (p:ℕ×ℕ):HasLaw (fun ω:Om1=>ω p) (gaussianReal 0 1) P1:=
 (measurePreserving_eval_infinitePi (fun _:ℕ×ℕ=>gaussianReal 0 1) p).hasLaw
lemma comb_law (s:Finset (ℕ×ℕ)) (c:ℕ×ℕ→ℝ) :
  HasLaw (fun ω:Om1=>∑p∈s,c p*ω p) (gaussianReal 0 (∑p∈s,c p^2).toNNReal) P1:=by
 have hind:iIndepFun (fun(p:ℕ×ℕ) (ω:Om1)=>c p*ω p) P1:=
  iIndepFun_infinitePi (P:=fun _:ℕ×ℕ=>gaussianReal 0 1) (X:=fun p x=>c p*x)
   (fun p=>by fun_prop)
 have hg:∀p,HasGaussianLaw (fun ω:Om1=>c p*ω p) P1:=fun p=>
  (coord_law p).hasGaussianLaw.fun_smul (c p)
 have hmean:∀p,∫ω:Om1,c p*ω p∂P1=0:=fun p=>by rw[integral_const_mul,(coord_law p).integral_eq,integral_id_gaussianReal,mul_zero]
 have hvar:∀p,Var[fun ω:Om1=>c p*ω p; P1]=c p^2:=fun p=>by rw[variance_const_mul,(coord_law p).variance_eq,variance_id_gaussianReal]; simp
 have hG:HasGaussianLaw (fun ω:Om1=>∑p:s,c p*ω p) P1:=
  iIndepFun.hasGaussianLaw_fun_sum (X:=fun(p:s) (ω:Om1)=>c p*ω p) (fun p=>hg p)
   (hind.precomp Subtype.val_injective)
 have e:(fun ω:Om1=>∑p:s,c p*ω p)=fun ω=>∑p∈s,c p*ω p:=by funext ω; exact Finset.sum_coe_sort s (fun p=>c p*ω p)
 rw[e] at hG
 refine⟨hG.aemeasurable,?_⟩
 rw[hG.map_eq_gaussianReal]
 have m:∫ω:Om1,∑p∈s,c p*ω p∂P1=0:=by rw[integral_finsetSum _ fun p _=>(hg p).integrable]; simp[hmean]
 have v:Var[fun ω:Om1=>∑p∈s,c p*ω p; P1] =∑p∈s,c p^2:=by
  have:=IndepFun.variance_sum (μ:=P1) (X:=fun(p:ℕ×ℕ) (ω:Om1)=>c p*ω p) (s:=s)
   (fun p _=>(hg p).memLp_two) (fun p _ q _ hpq=>hind.indepFun hpq)
  simp only[hvar] at this
  rw[←this]; congr 1; funext ω; simp
 rw[m,v]
lemma limit_law {Ω:Type*} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
  {Z:ℕ→Ω→ℝ} {Y:Ω→ℝ} {v:ℕ→ℝ} {w:ℝ}
  (h:∀N,HasLaw (Z N) (gaussianReal 0 (v N).toNNReal) P) (hv:Tendsto v atTop (𝓝 w))
  (hY:∀ᵐ ω∂P,Tendsto (fun N=>Z N ω) atTop (𝓝 (Y ω))) :
  HasLaw Y (gaussianReal 0 w.toNNReal) P:=by
 have hm:AEMeasurable Y P:=aemeasurable_of_tendsto_metrizable_ae atTop (fun N=>(h N).aemeasurable) hY
 refine⟨hm,?_⟩
 have:=Measure.isProbabilityMeasure_map hm
 refine Measure.ext_of_charFun ?_
 funext t
 have c1:∀N,charFun (P.map (Z N)) t =∫ω,Complex.exp (t*Z N ω*Complex.I)∂P:=fun N=>by rw[charFun_apply_real,integral_map (h N).aemeasurable (by fun_prop)]
 have c2:charFun (P.map Y) t =∫ω,Complex.exp (t*Y ω*Complex.I)∂P:=by rw[charFun_apply_real,integral_map hm (by fun_prop)]
 have l1:Tendsto (fun N=>charFun (P.map (Z N)) t) atTop (𝓝 (charFun (P.map Y) t)):=by
  simp only[c1,c2]
  refine tendsto_integral_of_dominated_convergence (fun _=>1) (fun N=>?_) (integrable_const _)
   (fun N=>ae_of_all _ fun ω=>?_) ?_
  ·have:=(h N).aemeasurable
   exact(AEMeasurable.cexp (by fun_prop)).aestronglyMeasurable
  ·rw[←Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
  ·filter_upwards[hY] with ω hω
   have hc:Continuous fun y:ℝ=>Complex.exp (t*y*Complex.I):=by fun_prop
   exact(hc.tendsto _).comp hω
 have l2:Tendsto (fun N=>charFun (P.map (Z N)) t) atTop
   (𝓝 (charFun (gaussianReal 0 w.toNNReal) t)):=by
  simp only[(h _).map_eq,charFun_gaussianReal]
  have hc:Continuous fun y:ℝ=>
   Complex.exp (t*(0:ℝ)*Complex.I-((y.toNNReal:ℝ):ℂ)*t^2/2):=by fun_prop
  exact(hc.tendsto _).comp hv
 exact tendsto_nhds_unique l1 l2
noncomputable def lev (n:ℕ) (ω:Om1) (t:ℝ):ℝ:=
 ∑k∈Finset.range (2^n),sch (n,k) t*ω (n,k)
noncomputable def rr:ℝ:=√√2
lemma rr_pos:0<rr:=by unfold rr; positivity
lemma rr_sq:rr*rr=√2:=Real.mul_self_sqrt (by positivity)
lemma one_lt_rr:1<rr:=by unfold rr; rw[Real.lt_sqrt zero_le_one,one_pow,Real.lt_sqrt zero_le_one]; norm_num
def Good (ω:Om1):Prop:=∃C:ℝ,∀n,∀k<2^n,|ω (n,k)|≤C*rr^n
lemma lev_bound {n:ℕ} {ω:Om1} {C:ℝ} (hC:0≤C) (h:∀k<2^n,|ω (n,k)|≤C*rr^n)
  (t:ℝ):‖lev n ω t‖≤C*rr⁻¹^n:=by
 have e:∀k∈Finset.range (2^n),‖sch (n,k) t*ω (n,k)‖ ≤
   (C*rr⁻¹^n)*tent (2^n*t-k):=by
  intro k hk
  have h1:=h k (Finset.mem_range.1 hk)
  have h2:=tent_nonneg (2^n*t-k)
  have h3:(√2)⁻¹^n*rr^n=rr⁻¹^n:=by rw[←rr_sq,←mul_pow]; congr 1; have:=rr_pos.ne'; field_simp
  simp only[sch]
  rw[norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h2,
   abs_of_nonneg (by positivity:0≤(√2)⁻¹^n)]
  calc
   _≤(√2)⁻¹^n*tent (2^n*t-k)*(C*rr^n):=by gcongr
   _=C*((√2)⁻¹^n*rr^n)*tent (2^n*t-k):=by ring
   _=_:=by rw[h3]
 refine(norm_sum_le _ _).trans ((Finset.sum_le_sum e).trans ?_)
 rw[←Finset.mul_sum]
 have:=rr_pos
 exact mul_le_of_le_one_right (by positivity) (sum_tent_le _ _)
lemma continuous_lev (n:ℕ) (ω:Om1):Continuous (lev n ω):=by
 unfold lev
 exact continuous_finsetSum _ fun k _=>(continuous_sch _).mul continuous_const
lemma summable_rr (C:ℝ):Summable fun n:ℕ=>C*rr⁻¹^n:=
 (summable_geometric_of_lt_one (by have:=rr_pos; positivity) (inv_lt_one_of_one_lt₀ one_lt_rr)).mul_left C
noncomputable def br (ω:Om1) (t:ℝ):ℝ:=∑' n,lev n ω t
lemma Good.nonneg {ω:Om1} (h:Good ω):∃C:ℝ,0≤C∧∀n,∀k<2^n,|ω (n,k)|≤C*rr^n:=by
 obtain⟨C,hC⟩:=h
 exact⟨C,by simpa using(abs_nonneg _).trans (hC 0 0 (by simp)),hC⟩
lemma Good.cont {ω:Om1} (h:Good ω):Continuous (br ω):=by
 obtain⟨C,hC,h⟩:=h.nonneg
 exact continuous_tsum (continuous_lev · ω) (summable_rr C) fun n t=>lev_bound hC (h n) t
lemma Good.tendsto {ω:Om1} (h:Good ω) (t:ℝ) :
  Tendsto (fun N=>∑n∈Finset.range N,lev n ω t) atTop (𝓝 (br ω t)):=by
 obtain⟨C,hC,h⟩:=h.nonneg
 exact((summable_rr C).of_norm_bounded fun n=>lev_bound hC (h n) t).hasSum.tendsto_sum_nat
lemma ae_good:∀ᵐ ω∂P1,Good ω:=by
 set C:ℝ≥0∞:=∫⁻ x,ENNReal.ofReal (x^8)∂(gaussianReal 0 1) with hC
 have hCt:C≠∞:=by
  have h:Integrable (fun x:ℝ=>x^8) (gaussianReal 0 1):=by
   have:=(memLp_id_gaussianReal (μ:=0) (v:=1) 8).integrable_norm_pow (by norm_num)
   refine this.congr (ae_of_all _ fun x=>?_)
   simp only[id,Real.norm_eq_abs]; exact(by decide:Even 8).pow_abs x
  rw[hC,←ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun x=>by positivity)]
  exact ENNReal.ofReal_ne_top
 have h1:∀(n k:ℕ),P1 {ω | rr^n≤|ω (n,k)|}≤C/ENNReal.ofReal (4^n):=by
  intro n k
  have e8:(rr^n)^8=4^n:=by
   have:rr^8=4:=by
    have h2:√2*√2=2:=Real.mul_self_sqrt (by norm_num)
    calc
     rr^8=(rr*rr)*(rr*rr)*((rr*rr)*(rr*rr)):=by ring
     _=4:=by rw[rr_sq,h2]; norm_num
   rw[←pow_mul,mul_comm,pow_mul,this]
  calc
   _≤P1 {ω | ENNReal.ofReal (4^n)≤ENNReal.ofReal (ω (n,k)^8)}:=by
    refine measure_mono fun ω hω=>ENNReal.ofReal_le_ofReal ?_
    rw[←e8,←(by decide:Even 8).pow_abs (ω (n,k))]
    exact pow_le_pow_left₀ (pow_pos rr_pos n).le hω 8
   _≤(∫⁻ ω,ENNReal.ofReal (ω (n,k)^8)∂P1)/ENNReal.ofReal (4^n):=
    meas_ge_le_lintegral_div (Measurable.aemeasurable (by fun_prop)) (by simp) ENNReal.ofReal_ne_top
   _=_:=by
    congr 1
    rw[hC,←(coord_law (n,k)).map_eq,lintegral_map (by fun_prop) (by fun_prop)]
 have h2:∀n:ℕ,P1 (⋃k∈Finset.range (2^n),{ω | rr^n≤|ω (n,k)|}) ≤
   C*ENNReal.ofReal ((1/2)^n):=by
  intro n
  refine(measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k _=>h1 n k).trans ?_)
  rw[Finset.sum_const,Finset.card_range,nsmul_eq_mul,ENNReal.div_eq_inv_mul,←mul_assoc,mul_comm C]
  gcongr
  rw[←ENNReal.ofReal_inv_of_pos (by positivity),←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  push_cast
  rw[←inv_pow,←mul_pow]; norm_num
 have h3:∑' n,P1 (⋃k∈Finset.range (2^n),{ω | rr^n≤|ω (n,k)|})≠∞:=by
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h2)
  rw[ENNReal.tsum_mul_left]
  refine ENNReal.mul_ne_top hCt ?_
  exact Summable.tsum_ofReal_ne_top (summable_geometric_of_lt_one (by norm_num) (by norm_num))
 filter_upwards[ae_eventually_notMem h3] with ω hω
 obtain⟨N,hN⟩:=eventually_atTop.1 hω
 set S:Finset (ℕ×ℕ):=Finset.range N ×ˢ Finset.range (2^N)
 refine⟨1 +∑p∈S,|ω p|,fun n k hk=>?_⟩
 have hr:1≤ rr^n:=one_le_pow₀ one_lt_rr.le
 have hS:0≤∑p∈S,|ω p|:=Finset.sum_nonneg fun _ _=>abs_nonneg _
 by_cases hn:N≤ n
 ·have:=hN n hn
  simp only[mem_iUnion,Finset.mem_range,not_exists] at this
  have:=this k hk
  simp only[mem_ofPred_eq,not_le] at this
  nlinarith
 ·push Not at hn
  have:|ω (n,k)|≤∑p∈S,|ω p|:=
   Finset.single_le_sum (f:=fun p=>|ω p|) (fun _ _=>abs_nonneg _)
    (Finset.mem_product.2 ⟨Finset.mem_range.2 hn,Finset.mem_range.2
     (hk.trans_le (Nat.pow_le_pow_right (by norm_num) hn.le))⟩)
  nlinarith
lemma comb_br {ι:Type*} (I:Finset ι) (c x:ι→ℝ) :
  HasLaw (fun ω=>∑i∈I,c i*br ω (x i))
   (gaussianReal 0 (∑i∈I,∑j∈I,c i*c j*brK (x i) (x j)).toNNReal) P1:=by
 let S:ℕ→ Finset (ℕ×ℕ):=fun N=>(Finset.range N).biUnion fun n=>
  (Finset.range (2^n)).map ⟨fun k=>(n,k),fun a b h=>(Prod.mk.inj h).2⟩
 have hS:∀(N:ℕ) (f:ℕ×ℕ→ℝ),∑p∈S N,f p =
   ∑n∈Finset.range N,∑k∈Finset.range (2^n),f (n,k):=by
  intro N f
  rw[Finset.sum_biUnion]
  ·exact Finset.sum_congr rfl fun n _=>Finset.sum_map _ _ _
  ·intro a _ b _ hab
   simp only[Function.onFun,Finset.disjoint_left,Finset.mem_map]
   rintro p ⟨k,_,rfl⟩ ⟨k',_,h⟩
   exact hab (Prod.mk.inj h).1.symm
 refine limit_law (Z:=fun N ω=>∑p∈S N,(∑i∈I,c i*sch p (x i))*ω p)
  (v:=fun N=>∑p∈S N,(∑i∈I,c i*sch p (x i))^2)
  (fun N=>comb_law (S N) _) ?_ ?_
 ·have h:=tendsto_finsetSum (a:=fun i=>∑j∈I,c i*c j*brK (x i) (x j)) I fun i _=>
   tendsto_finsetSum (a:=fun j=>c i*c j*brK (x i) (x j)) I fun j _=>
    (cov_tendsto (x i) (x j)).const_mul (c i*c j)
  refine h.congr fun N=>?_
  have e:∀i j,∑n∈Finset.range N,∑k∈Finset.range (2^n),sch (n,k) (x i)*sch (n,k) (x j)
    =∑p∈S N,sch p (x i)*sch p (x j):=
   fun i j=>(hS N (fun p=>sch p (x i)*sch p (x j))).symm
  simp only[e,Finset.mul_sum]
  rw[Finset.sum_congr rfl fun i _=>Finset.sum_comm,Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _=>?_
  rw[sq,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring
 ·filter_upwards[ae_good] with ω hω
  have h:=tendsto_finsetSum (a:=fun i=>c i*br ω (x i)) I fun i _=>
   (hω.tendsto (x i)).const_mul (c i)
  refine h.congr fun N=>?_
  have e:∀i,∑n∈Finset.range N,lev n ω (x i) =∑p∈S N,sch p (x i)*ω p:=
   fun i=>(hS N (fun p=>sch p (x i)*ω p)).symm
  simp only[e,Finset.mul_sum,Finset.sum_mul]
  rw[Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _=>Finset.sum_congr rfl fun i _=>by ring
end Burdzy
end
section
namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal
noncomputable instance:DecidablePred Good:=Classical.decPred _
noncomputable def bm (t:ℝ≥0) (ω:Om1):ℝ:=
 if Good ω then(1+(t:ℝ))*br ω (t/(1+t)) else 0
lemma bm_cont (ω:Om1):Continuous (bm · ω):=by
 unfold bm
 split_ifs with h
 ·have h1:Continuous fun t:ℝ≥0=>(t:ℝ)/(1+t):=
   Continuous.div (by fun_prop) (by fun_prop) fun t=>by positivity
  exact(by fun_prop:Continuous fun t:ℝ≥0=>1+(t:ℝ)).mul (h.cont.comp h1)
 ·exact continuous_const
lemma measurableSet_good:MeasurableSet {ω | Good ω}:=by
 have:{ω | Good ω}=⋃C:ℕ,⋂n:ℕ,⋂k∈Finset.range (2^n),{ω:Om1 | |ω (n,k)|≤C*rr^n}:=by
  ext ω
  simp only[mem_ofPred_eq,mem_iUnion,mem_iInter,Finset.mem_range]
  constructor
  ·rintro⟨C,hC⟩
   obtain⟨N,hN⟩:=exists_nat_ge C
   exact⟨N,fun n k hk=>(hC n k hk).trans (by have:=rr_pos; gcongr)⟩
  ·rintro⟨N,hN⟩; exact⟨N,hN⟩
 rw[this]
 refine MeasurableSet.iUnion fun C=>MeasurableSet.iInter fun n=>Finset.measurableSet_biInter _ fun k _=>?_
 exact measurableSet_le (by fun_prop) measurable_const
lemma measurable_lev (n:ℕ) (t:ℝ):Measurable fun ω=>lev n ω t:=by unfold lev; exact Finset.measurable_sum _ fun k _=>by fun_prop
lemma measurable_bm (t:ℝ≥0):Measurable (bm t):=by
 have h:∀N:ℕ,Measurable fun ω=>if Good ω then
   (1+(t:ℝ)) *∑n∈Finset.range N,lev n ω (t/(1+t)) else 0:=fun N=>
  Measurable.ite measurableSet_good
   ((Finset.measurable_sum _ fun n _=>measurable_lev n _).const_mul _) measurable_const
 refine measurable_of_tendsto_metrizable h (tendsto_pi_nhds.2 fun ω=>?_)
 unfold bm
 split_ifs with hω
 ·exact(hω.tendsto _).const_mul _
 ·exact tendsto_const_nhds
lemma bm_comb (I:Finset ℝ≥0) (c:ℝ≥0→ℝ) :
  HasLaw (fun ω=>∑t∈I,c t*bm t ω)
   (gaussianReal 0 (∑s∈I,∑t∈I,c s*c t*min (s:ℝ) t).toNNReal) P1:=by
 have h:=comb_br I (fun t=>c t*(1+t)) (fun t=>(t:ℝ)/(1+t))
 have e:∑s∈I,∑t∈I,c s*c t*min (s:ℝ) t =
   ∑s∈I,∑t∈I,(c s*(1+s))*(c t*(1+t))*brK ((s:ℝ)/(1+s)) ((t:ℝ)/(1+t)):=by
  refine Finset.sum_congr rfl fun s _=>Finset.sum_congr rfl fun t _=>?_
  have cl:∀r:ℝ≥0,clamp ((r:ℝ)/(1+r))=(r:ℝ)/(1+r):=fun r=>by
   have h0:0≤(r:ℝ)/(1+r):=by positivity
   have h1:(r:ℝ)/(1+r)≤1:=by rw[div_le_one (by positivity)]; linarith
   rw[clamp,min_eq_left h1,max_eq_right h0]
  unfold brK
  rw[cl,cl]
  have hs:(0:ℝ)<1+s:=by positivity
  have ht:(0:ℝ)<1+t:=by positivity
  rcases le_total (s:ℝ) t with hst | hst
  ·have:(s:ℝ)/(1+s)≤ t/(1+t):=by
    rw[div_le_div_iff₀ hs ht]; nlinarith
   rw[min_eq_left hst,min_eq_left this]; field_simp; ring
  ·have:(t:ℝ)/(1+t)≤ s/(1+s):=by
    rw[div_le_div_iff₀ ht hs]; nlinarith
   rw[min_eq_right hst,min_eq_right this]; field_simp; ring
 rw[e]
 refine h.congr ?_
 filter_upwards[ae_good] with ω hω
 refine Finset.sum_congr rfl fun t _=>?_
 simp only[bm,if_pos hω]; ring
theorem bm_pre:IsPreBrownianReal bm P1:=by
 have hl:∀t,HasLaw (bm t) (gaussianReal 0 t) P1:=fun t=>by
  have:=bm_comb {t} (fun _=>1)
  simpa using this
 have h2:∀s t,HasLaw (fun ω=>bm s ω+bm t ω) (gaussianReal 0 (s+t+2*min s t)) P1:=by
  intro s t
  rcases eq_or_ne s t with rfl | hst
  ·have:=bm_comb {s} (fun _=>2)
   simp only[Finset.sum_singleton,min_self] at this
   convert this using 1
   ·funext ω; ring
   ·congr 1
    rw[←NNReal.coe_inj,Real.coe_toNNReal _ (by positivity)]; push_cast; rw[min_self]; ring
  ·have:=bm_comb {s,t} (fun _=>1)
   simp only[Finset.sum_pair hst,one_mul,min_self] at this
   convert this using 1
   congr 1
   rw[←NNReal.coe_inj,Real.coe_toNNReal _ (by positivity)]; push_cast
   rw[min_comm (t:ℝ) s]; ring
 refine IsGaussianProcess.isPreBrownianReal_of_covariance ⟨fun I=>⟨?_⟩⟩ (fun t=>?_) (fun s t hst=>?_)
 ·have hm:Measurable fun ω=>I.restrict (bm · ω):=measurable_pi_lambda _ fun i=>measurable_bm _
  refine isGaussian_of_map_eq_gaussianReal fun L=>?_
  let c:ℝ≥0→ℝ:=fun t=>if h:t∈I then L (Pi.single ⟨t,h⟩ 1) else 0
  have:=bm_comb I c
  refine⟨0,(∑s∈I,∑t∈I,c s*c t*min (s:ℝ) t).toNNReal,?_⟩
  rw[Measure.map_map L.measurable hm,←this.map_eq]
  congr 1
  funext ω
  simp only[Function.comp]
  conv_lhs=>rw[←Finset.univ_sum_single (I.restrict (bm · ω)),map_sum]
  rw[←Finset.sum_coe_sort I]
  refine Finset.sum_congr rfl fun t _=>?_
  have:(Pi.single t (I.restrict (bm · ω) t):I→ℝ)=(bm t ω)•Pi.single t 1:=by rw[←Pi.single_smul]; simp
  rw[this,map_smul,smul_eq_mul,mul_comm]
  simp[c]
 ·rw[(hl t).integral_eq,integral_id_gaussianReal]
 ·have v1:=variance_add (μ:=P1) (X:=bm s) (Y:=bm t) (hl s).hasGaussianLaw.memLp_two
   (hl t).hasGaussianLaw.memLp_two
  have e1:Var[bm s+bm t; P1]=_:=(h2 s t).variance_eq
  rw[e1,(hl s).variance_eq,(hl t).variance_eq,variance_id_gaussianReal,variance_id_gaussianReal,
   variance_id_gaussianReal,min_eq_left hst] at v1
  push_cast at v1; linarith
end Burdzy
end
section
namespace Burdzy
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
abbrev Pth:Type:={w:ℝ≥0→ℝ // Continuous w}
def shift (r:ℝ≥0) (w:Pth):Pth:=
 ⟨fun u=>w.1 (r+u)-w.1 r,(w.2.comp (by fun_prop)).sub continuous_const⟩
def stp (r:ℝ≥0) (w:Pth):Pth:=⟨fun u=>w.1 (min u r),w.2.comp (by fun_prop)⟩
lemma measurable_P {Ω:Type*} [MeasurableSpace Ω] {f:Ω→ Pth} (h:∀t,Measurable fun ω=>(f ω).1 t) :
 Measurable f:=Measurable.subtype_mk (h:=fun ω=>(f ω).2) (measurable_pi_lambda _ h)
lemma measurable_ev (t:ℝ≥0):Measurable fun w:Pth=>w.1 t:=
 (measurable_pi_apply t).comp measurable_subtype_coe
lemma measurable_shift (r:ℝ≥0):Measurable (shift r):=
 measurable_P fun _=>(measurable_ev _).sub (measurable_ev _)
lemma measurable_stp (r:ℝ≥0):Measurable (stp r):=measurable_P fun _=>measurable_ev _
noncomputable def bmP (ω:Om1):Pth:=⟨fun t=>bm t ω,bm_cont ω⟩
lemma measurable_bmP:Measurable bmP:=measurable_P measurable_bm
noncomputable def ν:Measure Pth:=P1.map bmP
instance:IsProbabilityMeasure ν:=Measure.isProbabilityMeasure_map measurable_bmP.aemeasurable
lemma P_ext {μ μ':Measure Pth} (h:μ.map (fun w:Pth=>w.1)=μ'.map (fun w:Pth=>w.1)):μ=μ':=by
 ext A hA
 obtain⟨B,hB,rfl⟩:=hA
 have:=congrArg (fun m=>m B) h
 simpa only[Measure.map_apply measurable_subtype_coe hB] using this
lemma law_of_pre {Ω:Type*} [MeasurableSpace Ω] {Q:Measure Ω} [IsProbabilityMeasure Q] {f:Ω→ Pth}
  (hf:Measurable f) (h:IsPreBrownianReal (fun t ω=>(f ω).1 t) Q):Q.map f=ν:=by
 have key:∀{Ω:Type _} [MeasurableSpace Ω] {Q:Measure Ω} [IsProbabilityMeasure Q] {f:Ω→ Pth},
   Measurable f→ IsPreBrownianReal (fun t ω=>(f ω).1 t) Q →
   IsProjectiveLimit ((Q.map f).map (fun w:Pth=>w.1)) BrownianReal.projectiveFamily:=by
  intro Ω _ Q _ f hf h I
  rw[Measure.map_map (by fun_prop) measurable_subtype_coe,Measure.map_map (by fun_prop) hf]
  exact(h.hasLaw I).map_eq
 have key2:IsProjectiveLimit (ν.map (fun w:Pth=>w.1)) BrownianReal.projectiveFamily:=by
  intro I
  unfold ν
  rw[Measure.map_map (by fun_prop) measurable_subtype_coe,Measure.map_map (by fun_prop) measurable_bmP]
  exact(bm_pre.hasLaw I).map_eq
 exact P_ext ((key hf h).unique key2)
lemma pre_ν:IsPreBrownianReal (fun t (w:Pth)=>w.1 t) ν where
 hasLaw I:=by
  have hm:Measurable fun w:Pth=>I.restrict (fun t=>w.1 t):=
   (by fun_prop:Measurable (I.restrict (π:=fun _=>ℝ))).comp measurable_subtype_coe
  refine⟨hm.aemeasurable,?_⟩
  unfold ν
  rw[Measure.map_map hm measurable_bmP]
  exact(bm_pre.hasLaw I).map_eq
lemma map_shift (r:ℝ≥0):ν.map (shift r)=ν:=law_of_pre (measurable_shift r) (pre_ν.shift r)
lemma indep_stp_shift (r:ℝ≥0):IndepFun (stp r) (shift r) ν:=by
 have h:=(pre_ν.indepFun_shift r).symm
 rw[IndepFun_iff_Indep] at h ⊢
 refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h ?_) ?_
 ·refine measurable_iff_comap_le.1 (@measurable_P Pth (MeasurableSpace.comap _ _) _ fun t=>?_)
  exact(by fun_prop:Measurable fun f:ℝ≥0→ℝ=>f t).comp (comap_measurable _)
 ·refine measurable_iff_comap_le.1 (@measurable_P Pth (MeasurableSpace.comap _ _) _ fun t=>?_)
  exact(by fun_prop:Measurable fun f:Iic r→ℝ=>f ⟨min t r,min_le_right t r⟩).comp (comap_measurable _)
end Burdzy
end
section
namespace FV
noncomputable def fy (A y:ℝ):ℝ:=A*y-y^2/2
lemma fy_mono {A a b:ℝ} (h:a≤ b) (hb:b≤A):fy A a≤ fy A b:=by unfold fy; nlinarith
lemma EE_two {c4 A θ h:ℝ} (hθ:0<θ) (c0:0≤ c4) (A0:0≤A):c4/θ*fy A |θ*h|≤EE c4 A θ h∧EE c4 A θ h≤ c4/θ*fy A |θ*h| + 2*(c4*A):=by
 have e:c4/θ*fy A |θ*h| = c4*(A * |h| - θ*h^2/2):=by unfold fy; rw[sq_abs,abs_mul,abs_of_pos hθ]; field_simp
 have l2:Real.log 2≤1:=by have:=Real.log_two_lt_d9; linarith
 have k:|h|≤ h+2*Real.log (1+Real.exp (-h))∧h+2*Real.log (1+Real.exp (-h))≤|h| + 2:=by
  have p:=Real.exp_pos (-h)
  rcases le_total 0 h with hh | hh
  ·rw[abs_of_nonneg hh]
   have a:=Real.log_nonneg (show 1≤1+Real.exp (-h) by linarith)
   have b:=Real.log_le_log (by positivity) (show 1+Real.exp (-h)≤2 by have:=Real.exp_le_one_iff.2 (show -h≤0 by linarith); linarith)
   constructor<;>linarith
  ·rw[abs_of_nonpos hh]
   have a:=Real.log_le_log p (show Real.exp (-h)≤1+Real.exp (-h) by linarith)
   have b:=Real.log_le_log (by positivity) (show 1+Real.exp (-h)≤2*Real.exp (-h) by have:=Real.one_le_exp (show 0≤-h by linarith); linarith)
   rw[Real.log_mul (by norm_num) p.ne'] at b
   rw[Real.log_exp] at a b
   constructor<;>linarith
 have k1:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k.1 A0) c0
 have k2:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k.2 A0) c0
 rw[e]; unfold EE; constructor<;>linarith
lemma YY_up {t:Fin 3→ℝ} {M:ℝ} (h:∀i j,t i-t j≤M):YY (1/1000) t≤2*Real.exp (M/1000):=by
 have g:GG t≤Real.exp (8+M):=by
  have e:GG t =∑i,∑j,Real.exp (t i-t j):=by
   unfold GG; rw[Finset.sum_mul]; refine Finset.sum_congr rfl fun i _=>?_
   rw[Finset.mul_sum]; refine Finset.sum_congr rfl fun j _=>?_
   rw[←Real.exp_add]; congr 1
  have b:∀i j,Real.exp (t i-t j)≤Real.exp M:=fun i j=>Real.exp_le_exp.2 (h i j)
  rw[e,Real.exp_add]; simp only[Fin.sum_univ_three]
  have:(9:ℝ)≤Real.exp 8:=by have:=Real.add_one_le_exp (8:ℝ); linarith
  have:=mul_le_mul_of_nonneg_right this (Real.exp_pos M).le
  linarith[b 0 0,b 0 1,b 0 2,b 1 0,b 1 1,b 1 2,b 2 0,b 2 1,b 2 2]
 have:=Real.log_le_log (GG_pos t) g
 rw[Real.log_exp] at this
 unfold YY
 have a:Real.exp (1/1000*Real.log (GG t))≤Real.exp (8/1000+M/1000):=Real.exp_le_exp.2 (by linarith)
 rw[Real.exp_add] at a
 have:Real.exp (8/1000)≤2:=by
  have:=Real.exp_one_lt_d9; have h2:Real.exp (8/1000)≤Real.exp (1/2):=Real.exp_le_exp.2 (by norm_num)
  have h3:Real.exp (1/2)*Real.exp (1/2)=Real.exp 1:=by rw[←Real.exp_add]; norm_num
  have:=Real.exp_pos (1/2:ℝ); nlinarith
 exact a.trans (mul_le_mul_of_nonneg_right this (Real.exp_pos _).le)
lemma QQ_h {c4 A θ:ℝ} {s h:Fin 3→ℝ} (hθ:0<θ) (c0:0≤ c4) (A0:0≤A) {y:ℝ} (i) (h1:y≤|θ*h i|) (h2:|θ*h i|≤A):Real.exp (c4*fy A y/θ)≤QQ c4 A θ s h:=by
 have a:=(EE_two (h:=h i) hθ c0 A0).1
 have b:=mul_le_mul_of_nonneg_left (fy_mono h1 h2) (div_nonneg c0 hθ.le)
 have c:=Gm_ge (fun i=>EE c4 A θ (h i)) i
 have d:=(QQ_ge c4 A θ s h).2.2
 have e:Real.exp (c4*fy A y/θ)≤Real.exp (EE c4 A θ (h i)):=Real.exp_le_exp.2 (by rw[mul_div_right_comm]; linarith)
 have g:=Gm_pos fun i=>EE c4 A θ (h i)
 have y1:=YY_pos (1/1000) s; have y2:=YY_pos (1/1000) h
 have:(Gm fun i=>EE c4 A θ (h i))*1≤(Gm fun i=>EE c4 A θ (h i))*(1+YY (1/1000) s+YY (1/1000) h):=mul_le_mul_of_nonneg_left (by linarith) g.le
 linarith
lemma QQ_s {c4 A θ:ℝ} {s h:Fin 3→ℝ} (i j):Real.exp ((s i-s j)/1000)≤QQ c4 A θ s h:=by
 have a:=YY_ge (k:=1/1000) (by norm_num) s i j
 have d:=(QQ_ge c4 A θ s h).2.1
 have y2:=YY_pos (1/1000) h
 have e:Real.exp ((s i-s j)/1000)≤Real.exp (1/1000 * |s i-s j|):=Real.exp_le_exp.2 (by have:=le_abs_self (s i-s j); linarith)
 linarith
lemma QQ_up {c4 A θ:ℝ} {s h:Fin 3→ℝ} (hθ:0<θ) (c0:0≤ c4) (c1:c4≤1/2) (A0:0≤A) (A1:A≤1) {y M:ℝ} (h1:∀i,|θ*h i|≤ y) (h2:y≤A) (hs:∀i j,s i-s j≤M) (hh:∀i j,h i-h j≤M) :
  QQ c4 A θ s h≤95*Real.exp (c4*fy A y/θ+M/1000):=by
 have M0:0≤M:=by have:=hs 0 0; linarith
 have y0:0≤ y:=(abs_nonneg _).trans (h1 0)
 set E:=Real.exp (c4*fy A y/θ)
 have E1:1≤E:=Real.one_le_exp (by
  have:0≤ fy A y:=by unfold fy; nlinarith
  positivity)
 have N1:1≤Real.exp (M/1000):=Real.one_le_exp (by positivity)
 have g:∀i,Real.exp (EE c4 A θ (h i))≤3*E:=fun i=>by
  have a:=(EE_two (h:=h i) hθ c0 A0).2
  have b:=mul_le_mul_of_nonneg_left (fy_mono (h1 i) h2) (div_nonneg c0 hθ.le)
  have c:c4*A≤1/2:=by nlinarith
  have:Real.exp (EE c4 A θ (h i))≤Real.exp (1+c4*fy A y/θ):=Real.exp_le_exp.2 (by rw[mul_div_right_comm]; linarith)
  rw[Real.exp_add] at this
  have:=Real.exp_one_lt_d9
  have:=mul_le_mul_of_nonneg_right (show Real.exp 1≤3 by linarith) (show 0≤E by linarith); linarith
 have G:=Gm_le_sum fun i=>EE c4 A θ (h i)
 rw[Fin.sum_univ_three] at G
 have a:1+(Gm fun i=>EE c4 A θ (h i))≤19*E:=by linarith[g 0,g 1,g 2]
 have b:1+YY (1/1000) s+YY (1/1000) h≤5*Real.exp (M/1000):=by linarith[YY_up hs,YY_up hh]
 have y1:=YY_pos (1/1000) s; have y2:=YY_pos (1/1000) h
 unfold QQ; rw[Real.exp_add]
 refine(mul_le_mul a b (by positivity) (by positivity)).trans (le_of_eq (by ring))
end FV
end
section
namespace FV
variable{P:Par} {T:Lift P} {G:Geo P.ε T.δ} {X0:Cf}
def Gr (f:Cf→ℝ) (X:Cf) (A:ℝ):Prop:=∃l,LB f X A l
section
variable{f k:Cf→ℝ} {X:Cf} {A B:ℝ}
lemma BG.gr (h:BG f X A):Gr f X A:=by obtain⟨l,a,-⟩:=h; exact⟨l,a⟩
lemma Gr.mono (h:Gr f X A) (hA:A≤B):Gr f X B:=by obtain⟨l,a⟩:=h; exact⟨l,a.mono hA⟩
lemma Gr.add (h:Gr f X A) (h':Gr k X B):Gr (fun Y=>f Y+k Y) X (A+B):=by obtain⟨l,a⟩:=h; obtain⟨l',a'⟩:=h'; exact⟨_,a.add a'⟩
lemma Gr.cmul (h:Gr f X A) {c:ℝ} (hc:0≤ c):Gr (fun Y=>c*f Y) X (c*A):=by obtain⟨l,a⟩:=h; have:=a.cmul c; rw[abs_of_nonneg hc] at this; exact⟨_,this⟩
lemma Gr.mul (h:Gr f X A) (h':Gr k X B) {F K:ℝ} (hf:|f X|≤F) (hk:|k X|≤K):Gr (fun Y=>f Y*k Y) X (F*B+K*A):=by obtain⟨l,a⟩:=h; obtain⟨l',a'⟩:=h'; obtain⟨r,-,b⟩:=a.mul a' hf hk; exact⟨_,b⟩
end
theorem Lf_Gr {X:Cf} {Ψ Q H:Cf→ℝ} {D z p:Fin 3→ Cf→ℝ} {s0 C1 Cn Cp A:ℝ} (hA:1≤A) (c0:0≤ s0) (c1:0≤C1) (c2:0≤Cn) (c3:0≤Cp)
  (h1:Gr Ψ X A) (h2:∀i,Gr (D i) X A) (h3:∀i,|D i X|≤A) (h4:∀i,Gr (z i) X A) (h5:∀i,|z i X|≤A) (h6:∀i,Gr (p i) X A) (h7:∀i,|p i X|≤A)
  (h8:Gr Q X A) (h9:|Q X|≤A) (h10:Gr H X A) (h11:|H X|≤A) :
  Gr (fun Y=>Lf s0 C1 Cn Cp (Ψ Y) (fun i=>D i Y) (fun i=>z i Y) (fun i=>p i Y) (Q Y) (H Y)) X ((7+6*s0+15*C1+2*Cn+6*Cp)*A^3):=by
 have A2:A^2≤A^3:=pow_le_pow_right₀ hA (by norm_num)
 have A1:A≤A^3:=by have:=pow_le_pow_right₀ hA (show 1≤3 by norm_num); rwa [pow_one] at this
 have s:∀{u:Fin 3→ Cf→ℝ},(∀i,Gr (u i) X A)→(∀i,|u i X|≤A)→ Gr (fun Y=>(u 0 Y+u 1 Y+u 2 Y)*Q Y) X (6*A^2):=fun hu hu'=>
  ((((hu 0).add (hu 1)).add (hu 2)).mul h8 (badd (badd (hu' 0) (hu' 1)) (hu' 2)) h9).mono (by nlinarith)
 have zz:∀i j,Gr (fun Y=>z i Y*z j Y) X (2*A^2)∧|z i X*z j X|≤A^2:=fun i j=>
  ⟨((h4 i).mul (h4 j) (h5 i) (h5 j)).mono (by nlinarith),(bmul (h5 i) (h5 j)).trans (by nlinarith)⟩
 have t1:Gr (fun Y=>z 0 Y*D 0 Y+z 1 Y*D 1 Y+z 2 Y*D 2 Y) X (6*A^2):=by
  have:=fun i=>(h4 i).mul (h2 i) (h5 i) (h3 i)
  exact(((this 0).add (this 1)).add (this 2)).mono (by nlinarith)
 have t2:=(s h4 h5).cmul c0
 have t3:Gr (fun Y=>(z 0 Y*z 1 Y+z 0 Y*z 2 Y+z 1 Y*z 2 Y)*Q Y) X (9*A^3):=
  ((((zz 0 1).1.add (zz 0 2).1).add (zz 1 2).1).mul h8 (badd (badd (zz 0 1).2 (zz 0 2).2) (zz 1 2).2) h9).mono (by nlinarith)
 have t4:=((h10.mul h8 h11 h9)).cmul c2
 have t5:=(s h6 h7).cmul c3
 refine((((((h1.add t1).add t2).add (t3.cmul c1)).add t4).add t5)).mono ?_
 have e1:=mul_le_mul_of_nonneg_left A2 c0; have e2:=mul_le_mul_of_nonneg_left A2 c2; have e3:=mul_le_mul_of_nonneg_left A2 c3
 have e4:0≤C1*A^3:=by positivity
 linarith
noncomputable def Geo.NB {ε δ:ℝ} (G:Geo ε δ):ℝ:=16*(G.a^2*(49*G.K^2*(1/G.rmin)))
lemma At.NN_bd {ε δ:ℝ} {G:Geo ε δ} {lam h:ℝ} {x:Pt} {w:ℂ} (A:At G lam x w h):0≤G.NN w x∧G.NN w x≤G.NB:=by
 have r:=G.rmin_pos
 have b:∀p,iv G.R (G.dd w x p)≤1/G.rmin:=fun p=>by
  unfold iv; split_ifs
  ·exact one_div_le_one_div_of_le r ((G.rmin_le _ h).trans (A.out _ _))
  ·positivity
 have s0:0≤∑p∈Bx G.K,iv G.R (G.dd w x p):=Finset.sum_nonneg fun p _=>iv_nonneg _ _
 have s:∑p∈Bx G.K,iv G.R (G.dd w x p)≤49*G.K^2*(1/G.rmin):=by
  refine(Finset.sum_le_card_nsmul _ _ _ fun p _=>b p).trans ?_
  rw[nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Bx_card (by have:=G.hK; omega)) (by positivity)
 unfold Geo.NN Geo.NB
 exact⟨by positivity,by gcongr⟩
noncomputable def GA (T:Lift P) (G:Geo P.ε T.δ) (Qm d:ℝ):ℝ:=10^7*Qm+G.NB+1+G.b*d^(-(5/4):ℝ)+G.b*d^(-(1/4):ℝ)
noncomputable def GC (T:Lift P) (G:Geo P.ε T.δ) (Qm d:ℝ):ℝ:=(7+6*T.s0+15*T.C1+2*T.Cn+6*T.Cp)*(GA T G Qm d)^3
lemma Lift.pos (T:Lift P):0<T.s0∧T.s0≤1∧0<T.C1∧0<T.Cn∧0<T.Cp:=by
 have a0:=T.a00; have a1:=T.a01
 have s0:0<T.s0∧T.s0≤1:=by rw[T.es0]; constructor<;>linarith
 have C1:0<T.C1:=by rw[T.eC1]; norm_num
 exact⟨s0.1,s0.2,C1,by rw[T.eCn]; positivity,by rw[T.eCp]; have:=s0.1; positivity⟩
theorem Good.grad (g:Good T G X0) {Qm d:ℝ} (hQ:T.Q G X0≤Qm) (d0:0<d) (hd:d≤∑i,G.dis P.L (X0 i)) :
  ∃gg l,HasGL (T.WA G) X0 gg l∧ip gg gg≤((lamd T G X0)⁻¹)^2*GC T G Qm d^2:=by
 obtain⟨p1,p1',p2,p3,p4⟩:=T.pos
 choose w A using g.at
 have A':∀i,At G (lamd T G X0) (lamd T G X0•((lamd T G X0)⁻¹•X0) i) (w i) (Hf P.L G.θ (lamd T G X0•((lamd T G X0)⁻¹•X0) i)):=fun i=>by rw[g.lX]; exact A i
 have χ:∀i,|P.L-G.θ*Hf P.L G.θ (lamd T G X0•((lamd T G X0)⁻¹•X0) i)|≤1:=fun i=>by rw[g.lX]; exact g.chi i
 have th:G.θ≤1/10:=by have:=G.th1; have:=T.d1; linarith
 have δ0:=G.δ0; have d1:=T.d1; have b0:=G.hb; have Q1:=g.Q1
 choose gz lz z1 z2 z3 z4 z5 using fun i=>(A' i).zet_pack (χ i)
 choose lp p1' p2' p3' p4' using fun i=>(A' i).cor_pack
 choose gd ld e1 e2 e3 e4 using fun i=>(A' i).dis_pack (χ i)
 have e5:=fun i=>(A' i).dis_val (L:=P.L)
 have hh:∀i,|G.θ*Hf P.L G.θ (lamd T G X0•((lamd T G X0)⁻¹•X0) i)|≤P.L/2:=fun i=>by rw[g.lX]; exact g.hh i
 have PB:=(Psi_BG (P:=P) G.hθ.le th T.η0.le T.η1 T.c40 T.c41 (S:=fun i Y=>Sf G.θ (lamd T G X0•Y i)) (H:=fun i Y=>Hf P.L G.θ (lamd T G X0•Y i)) (X:=(lamd T G X0)⁻¹•X0) (fun i=>(g.bg i).1) (fun i=>(g.bg i).2) hh).1
 have Qb:=QQ_BG (P:=P) (S:=fun i Y=>Sf G.θ (lamd T G X0•Y i)) (H:=fun i Y=>Hf P.L G.θ (lamd T G X0•Y i)) (X:=(lamd T G X0)⁻¹•X0) G.hθ.le th T.η0.le T.η1 T.c40 T.c41 (fun i=>(g.bg i).1) (fun i=>(g.bg i).2) hh
 simp only[g.lX] at Qb PB z2 z3 z4 z5 p2' p3' p4' e2 e4 e5
 have r1:0≤G.b*d^(-(5/4):ℝ):=by positivity
 have r2:0≤G.b*d^(-(1/4):ℝ):=by positivity
 have NN:=fun i=>(A i).NN_bd
 have NB0:=(NN 0).1.trans (NN 0).2
 have Qm1:1≤Qm:=Q1.trans hQ
 have dp:=lt_of_lt_of_le d0 hd
 have a7:10^7*T.Q G X0≤GA T G Qm d:=by unfold GA; have:=mul_le_mul_of_nonneg_left hQ (show(0:ℝ)≤10^7 by norm_num); linarith
 have aN:G.NB≤GA T G Qm d:=by unfold GA; linarith
 have a1:1≤GA T G Qm d:=by unfold GA; linarith
 have key:=Lf_Gr (X:=(lamd T G X0)⁻¹•X0) (A:=GA T G Qm d) (s0:=T.s0) (C1:=T.C1) (Cn:=T.Cn) (Cp:=T.Cp)
  (Ψ:=fun Y=>P.Psi T.η T.c4 G.θ (fun i=>Sf G.θ (lamd T G X0•Y i)) (fun i=>Hf P.L G.θ (lamd T G X0•Y i)))
  (Q:=fun Y=>QQ T.c4 (P.L-P.L/4) G.θ (fun i=>Sf G.θ (lamd T G X0•Y i)) (fun i=>Hf P.L G.θ (lamd T G X0•Y i)))
  (H:=fun Y=>hq G.b (∑i,G.dis P.L (lamd T G X0•Y i)))
  (D:=fun i Y=>P.DD T.η T.c4 G.θ i (fun i=>Sf G.θ (lamd T G X0•Y i)) (fun i=>Hf P.L G.θ (lamd T G X0•Y i)))
  (z:=fun i Y=>G.zet P.L (lamd T G X0•Y i)) (p:=fun i Y=>G.cor (lamd T G X0•Y i)) a1 p1.le p2.le p3.le p4.le
  (PB.gr.mono (le_trans (by unfold Lift.Q; have:1≤T.Q G X0:=Q1; unfold Lift.Q at this; unfold Lift.S Lift.H at *; linarith) a7)) (fun i=>(g.dd i).1.gr.mono a7) (fun i=>by have:=(g.dd i).2; simp only[g.lX]; exact this.trans a7)
  (fun i=>⟨_,(NN i).1.trans ((NN i).2.trans aN),_,z1 i,(z2 i).trans (pow_le_pow_left₀ (NN i).1 ((NN i).2.trans aN) 2)⟩) (fun i=>by simp only[g.lX]; rw[abs_of_nonneg (z4 i)]; exact(z5 i).trans ((NN i).2.trans aN))
  (fun i=>⟨_,(p1' i).mono (by linarith)⟩) (fun i=>by simp only[g.lX]; exact(p4' i).trans (by linarith))
  (Qb.gr.mono a7) (by simp only[g.lX]; rw[abs_of_nonneg (by have:1≤T.Q G X0:=Q1; exact zero_le_one.trans this)]; exact le_trans (by have:=Q1; unfold Lift.Q Lift.S Lift.H at *; linarith) a7) ?_ ?_
 ·obtain⟨l,-,gg,k1,k2⟩:=key
  have k3:=HasGL.dil (lam:=(lamd T G X0)⁻¹) (X:=X0) k1
  simp only[Pi.smul_apply,smul_smul,mul_inv_cancel₀ g.l0.ne',one_smul] at k3
  exact⟨_,_,k3,by rw[ip_ss]; exact mul_le_mul_of_nonneg_left k2 (by positivity)⟩
 ·have hs:=HasGL.sum Finset.univ fun i _=>e1 i
  have hv:=hs.rf (hq_Rf G.b) (by simp only[g.lX]; exact dp)
  simp only[g.lX] at hv
  refine⟨_,by linarith,_,hv,?_⟩
  rw[ip_ss]
  set S:=∑i,G.dis P.L (X0 i) with hS
  have so:=fun i j (hij:i≠j)=>slot_orth hij (fun k hk=>(e1 i).slot (F:=fun x=>G.dis P.L (lamd T G X0•x)) hk) (fun k hk=>(e1 j).slot (F:=fun x=>G.dis P.L (lamd T G X0•x)) hk)
  have a0:=G.ha; have a12:=G.a12
  have gS:ip (∑i,gd i) (∑i,gd i)≤1:=by
   simp only[Fin.sum_univ_three,ip_add_left,ip_add_right]
   rw[so 0 1 (by decide),so 0 2 (by decide),so 1 0 (by decide),so 1 2 (by decide),so 2 0 (by decide),so 2 1 (by decide)]
   have:=e2 0; have:=e2 1; have:=e2 2; have:=(e5 0).2.2.1; have:=(e5 1).2.2.1; have:=(e5 2).2.2.1
   have:G.a^2≤1:=pow_le_one₀ a0.le (by linarith)
   linarith
  have s1:S^(-(5/4):ℝ)≤ d^(-(5/4):ℝ):=Real.rpow_le_rpow_of_nonpos d0 hd (by norm_num)
  have s2:0≤S^(-(5/4):ℝ):=Real.rpow_nonneg dp.le _
  have s3:(G.b*(-(1/4)*S^(-(5/4):ℝ)))^2≤GA T G Qm d^2:=by
   rw[←sq_abs,show |G.b*(-(1/4)*S^(-(5/4):ℝ))| = 1/4*(G.b*S^(-(5/4):ℝ)) by rw[show G.b*(-(1/4)*S^(-(5/4):ℝ)) = -(1/4*(G.b*S^(-(5/4):ℝ))) by ring,abs_neg,abs_of_nonneg (by positivity)]]
   refine pow_le_pow_left₀ (by positivity) ?_ 2
   have:=mul_le_mul_of_nonneg_left s1 b0.le; have:0≤G.b*S^(-(5/4):ℝ):=by positivity
   unfold GA; linarith
  have:=mul_le_mul s3 gS (ip_self_nonneg _) (sq_nonneg _); linarith
 ·simp only[g.lX]
  unfold hq
  rw[abs_of_nonneg (mul_nonneg b0.le (Real.rpow_nonneg dp.le _))]
  have:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos d0 hd (show -(1/4:ℝ)≤0 by norm_num)) b0.le
  unfold GA; linarith
end FV
end
section
namespace FV
lemma pzn (n:ℕ) (x:ℝ):HasDerivAt (fun x=>pz x^(n+2)) ((n+2)*pz x^(n+1)) x:=by
 rcases lt_trichotomy x 0 with h | rfl | h
 ·have e:∀ᶠ t in nhds x,pz t=0:=(eventually_lt_nhds h).mono fun t ht=>max_eq_right ht.le
  have e0:pz x=0:=max_eq_right h.le
  rw[e0,zero_pow (by omega),mul_zero]
  exact(hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq (e.mono fun t ht=>by show pz t^(n+2)=0; rw[ht,zero_pow (by omega)])
 ·have e0:pz 0=0:=max_self 0
  rw[e0,zero_pow (by omega),mul_zero,hasDerivAt_iff_isLittleO_nhds_zero]
  have:(fun h:ℝ=>h^(n+2)) =o[nhds 0] fun h=>h:=by have:=Asymptotics.isLittleO_pow_id (𝕜:=ℝ) (show 1<n+2 by omega); exact this
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1 (.of_forall fun h=>?_)) this
  simp only[zero_add,e0,smul_zero,sub_zero,one_mul]
  rw[zero_pow (by omega),sub_zero,norm_pow,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (by unfold pz; rw[Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _)) _
 ·have e:∀ᶠ t in nhds x,pz t=t:=(eventually_gt_nhds h).mono fun t ht=>max_eq_left ht.le
  have e0:pz x=x:=max_eq_left h.le
  rw[e0]
  exact((hasDerivAt_pow (n+2) x).congr_of_eventuallyEq (e.mono fun t ht=>by simp only[ht])).congr_deriv (by push_cast; ring_nf)
noncomputable def ps (t:ℝ):ℝ:=t-3/4*(pz (t+1)^3/3-pz (t+1)^4/12+pz (t-1)^3/3+pz (t-1)^4/12)
noncomputable def ps1 (t:ℝ):ℝ:=1-3/4*(pz (t+1)^2-pz (t+1)^3/3+pz (t-1)^2+pz (t-1)^3/3)
noncomputable def ps2 (t:ℝ):ℝ:=-(3/4*(2*pz (t+1)-pz (t+1)^2+2*pz (t-1)+pz (t-1)^2))
lemma ps_d1 (t:ℝ):HasDerivAt ps (ps1 t) t:=by
 have a:=(hasDerivAt_id' t).add_const (1:ℝ); have b:=(hasDerivAt_id' t).sub_const (1:ℝ)
 have a3:=(pzn 1 (t+1)).comp t a; have a4:=(pzn 2 (t+1)).comp t a
 have b3:=(pzn 1 (t-1)).comp t b; have b4:=(pzn 2 (t-1)).comp t b
 refine((hasDerivAt_id' t).sub (((((a3.div_const 3).sub (a4.div_const 12)).add (b3.div_const 3)).add (b4.div_const 12)).const_mul (3/4))).congr_deriv ?_
 unfold ps1; push_cast; ring
lemma ps_d2 (t:ℝ):HasDerivAt ps1 (ps2 t) t:=by
 have a:=(hasDerivAt_id' t).add_const (1:ℝ); have b:=(hasDerivAt_id' t).sub_const (1:ℝ)
 have a3:=(pzn 0 (t+1)).comp t a; have a4:=(pzn 1 (t+1)).comp t a
 have b3:=(pzn 0 (t-1)).comp t b; have b4:=(pzn 1 (t-1)).comp t b
 refine((((((a3).sub (a4.div_const 3)).add b3).add (b4.div_const 3)).const_mul (3/4)).const_sub 1).congr_deriv ?_
 unfold ps2; push_cast; ring
lemma ps_ct:Continuous ps2:=by have:=pz_ct; unfold ps2; fun_prop
lemma ps_lo {t:ℝ} (h:t≤-1):ps t=t∧ps1 t=1:=by
 have a:pz (t+1)=0:=max_eq_right (by linarith); have b:pz (t-1)=0:=max_eq_right (by linarith)
 unfold ps ps1; rw[a,b]; norm_num
lemma ps_hi {t:ℝ} (h:1≤ t):ps t=0∧ps1 t=0:=by
 have a:pz (t+1)=t+1:=max_eq_left (by linarith); have b:pz (t-1)=t-1:=max_eq_left (by linarith)
 unfold ps ps1; rw[a,b]; constructor<;>ring
lemma ps2_np (t):ps2 t≤0:=by
 rcases le_total t (-1) with h | h
 ·have a:pz (t+1)=0:=max_eq_right (by linarith); have b:pz (t-1)=0:=max_eq_right (by linarith)
  unfold ps2; rw[a,b]; norm_num
 ·have a:pz (t+1)=t+1:=max_eq_left (by linarith)
  rcases le_total t 1 with h' | h'
  ·have b:pz (t-1)=0:=max_eq_right (by linarith)
   unfold ps2; rw[a,b]; nlinarith
  ·have b:pz (t-1)=t-1:=max_eq_left (by linarith)
   unfold ps2; rw[a,b]; nlinarith
lemma ps1_anti:Antitone ps1:=antitone_of_hasDerivAt_nonpos ps_d2 ps2_np
lemma ps1_bd (t):0≤ ps1 t∧ps1 t≤1:=by
 constructor
 ·have:=ps1_anti (le_max_left t 1); rwa [(ps_hi (le_max_right t 1)).2] at this
 ·have:=ps1_anti (min_le_left t (-1)); rwa [(ps_lo (min_le_right t (-1))).2] at this
lemma ps_mono:Monotone ps:=monotone_of_hasDerivAt_nonneg ps_d1 fun t=>(ps1_bd t).1
lemma ps_conc:ConcaveOn ℝ Set.univ ps:=by
 refine Antitone.concaveOn_univ_of_deriv (fun t=>(ps_d1 t).differentiableAt) ?_
 rw[show deriv ps=ps1 from funext fun t=>(ps_d1 t).deriv]; exact ps1_anti
lemma ps_np (t):ps t≤0:=by have:=ps_mono (le_max_left t 1); rwa [(ps_hi (le_max_right t 1)).1] at this
lemma ps_ge (t):min t (-1)≤ ps t:=by have:=ps_mono (min_le_left t (-1)); rwa [(ps_lo (min_le_right t (-1))).1] at this
noncomputable def smin (a b:ℝ):ℝ:=b+ps (a-b)
lemma smin_le (a b):smin a b≤ b:=by unfold smin; linarith[ps_np (a-b)]
lemma smin_ge {a b c:ℝ} (ha:c≤ a) (hb:c+1≤ b):c≤ smin a b:=by
 unfold smin; have:=ps_ge (a-b)
 rcases min_choice (a-b) (-1) with h | h<;>rw[h] at this<;>linarith
lemma ip_conv (a b:Cf) {p:ℝ} (h0:0≤ p) (h1:p≤1):ip (p•a+(1-p)•b) (p•a+(1-p)•b)≤ p*ip a a+(1-p)*ip b b:=by
 have k:=mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (ip_self_nonneg (a-b))
 have e:ip (a-b) (a-b)=ip a a-2*ip a b+ip b b:=by rw[show a-b=a+(-1:ℝ)•b by rw[neg_one_smul]; abel,ip_add_self,ip_smul_right,ip_ss]; ring
 rw[e] at k
 rw[ip_add_self,ip_ss,ip_ss,ip_smul_left,ip_smul_right]; linarith
theorem smin_drift {f k:Cf→ℝ} {X g l g' l'} (h:HasGL f X g l) (h':HasGL k X g' l') {b r:ℝ} (b0:0≤ b) (h1:f X<k X+1→ l+b*ip g g≤ r) (h2:k X-1<f X→ l'+b*ip g' g'≤ r) :
  ∃G L,HasGL (fun Y=>smin (f Y) (k Y)) X G L∧L+b*ip G G≤ r:=by
 have H:=h'.add ((h.sub h').un' ps_d1 ps_d2 ps_ct)
 set p:=ps1 (f X-k X) with hp
 have p0:=(ps1_bd (f X-k X)).1; have p1:=(ps1_bd (f X-k X)).2
 have q:=ps2_np (f X-k X)
 have eg:g'+p•(g-g')=p•g+(1-p)•g':=by rw[smul_sub,sub_smul,one_smul]; abel
 rw[eg] at H
 refine⟨_,_,H,?_⟩
 have c:=mul_le_mul_of_nonneg_left (ip_conv g g' p0 p1) b0
 have s:=mul_nonneg (neg_nonneg.2 q) (ip_self_nonneg (g-g'))
 have a1:p*(l+b*ip g g)≤ p*r:=by
  rcases lt_or_ge (f X) (k X+1) with hc | hc
  ·exact mul_le_mul_of_nonneg_left (h1 hc) p0
  ·rw[hp,(ps_hi (show 1≤ f X-k X by linarith)).2]; simp
 have a2:(1-p)*(l'+b*ip g' g')≤(1-p)*r:=by
  rcases lt_or_ge (k X-1) (f X) with hc | hc
  ·exact mul_le_mul_of_nonneg_left (h2 hc) (by linarith)
  ·rw[hp,(ps_lo (show f X-k X≤-1 by linarith)).2]; simp
 linarith
end FV
end
section
namespace FV
variable{P:Par} {T:Lift P} {G:Geo P.ε T.δ} {hs C0:ℝ} {k N q m:ℕ} {η Tt Mq κ2 κs d0 cp e g1 g2 C3 C4 CB cB K0 w b:ℝ} {X:Cf} {i:Fin 3}
noncomputable def W1 (T:Lift P) (G:Geo P.ε T.δ) (X:Cf):ℝ:=G.θ/P.L*T.WA G X
def GS (T:Lift P) (G:Geo P.ε T.δ) (X:Cf):Prop:=
 (∀i,zc (X i)≠0)∧(∀i j,|nq (X i)/nq (X j)-1| < T.δ/10^4)∧∀i,|G.θ*Hf P.L G.θ (X i)| < P.L/2
open Classical in
noncomputable def WW (T:Lift P) (G:Geo P.ε T.δ) (hs C0:ℝ) (k N q m:ℕ) (η Tt cp e g1 g2 C3 C4 K0:ℝ) (Y:Cf):ℝ:=
 if GS T G Y then smin (W1 T G Y) (W2 G P.L hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 Y) else W2 G P.L hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 Y
lemma GS.good (h:GS T G X) (hs0:0<hs) (c:∀i,Cl G P.L hs (X i)):Good T G X:=
 ⟨h.1,fun i j=>(h.2.1 i j).le,fun i=>(h.2.2 i).le,fun i=>(wall hs0 P.L0 (h.1 i) (h.2.2 i).le).1 (c i).1⟩
lemma GS.cpy (h:GS T G X) (i j):GS T G (cpy X i j):=by
 refine⟨fun k=>?_,fun k l=>?_,fun k=>?_⟩
 ·obtain⟨m,e⟩:=cpy_val X i j k; rw[e]; exact h.1 m
 ·obtain⟨m,e⟩:=cpy_val X i j k; obtain⟨n,f⟩:=cpy_val X i j l; rw[e,f]; exact h.2.1 m n
 ·obtain⟨m,e⟩:=cpy_val X i j k; rw[e]; exact h.2.2 m
lemma Good.size (g:Good T G X):0<nq (X 0)∧nq (X 0)≤N1 X∧N1 X≤7*nq (X 0)∧G.θ*Sf G.θ (X 0)≤1/2*Real.log (N1 X)∧1/2*Real.log (N1 X)≤G.θ*Sf G.θ (X 0)+2:=by
 have t:=G.hθ
 have a:=fun i=>nn_nq t (g.z0 i) (g.chi i)
 have n0:=(a 0).1
 have r:∀i,nq (X i)≤101/100*nq (X 0):=fun i=>by
  have:=(abs_le.1 (g.sp i 0)).2; have:=T.d1
  rw[←div_le_iff₀ n0]; linarith
 have e:N1 X=nn (X 0)+nn (X 1)+nn (X 2):=by unfold N1; rw[Fin.sum_univ_three]
 have lo:nq (X 0)≤N1 X:=by rw[e]; linarith[(a 0).2.1,(a 1).2.1,(a 2).2.1,(a 1).1,(a 2).1]
 have hi:N1 X≤7*nq (X 0):=by rw[e]; linarith[(a 0).2.2,(a 1).2.2,(a 2).2.2,r 1,r 2]
 have es:G.θ*Sf G.θ (X 0)=1/2*Real.log (nq (X 0)):=by unfold Sf; field_simp
 refine⟨n0,lo,hi,?_,?_⟩
 ·rw[es]; have:=Real.log_le_log n0 lo; linarith
 ·rw[es]; have h:=Real.log_le_log (by linarith) hi
  rw[Real.log_mul (by norm_num) n0.ne'] at h
  have:Real.log 7≤4:=by
   have h2:Real.log 7≤Real.log (2^3):=Real.log_le_log (by norm_num) (by norm_num)
   rw[Real.log_pow] at h2; have:=Real.log_two_lt_d9; push_cast at h2; linarith
  linarith
noncomputable def Geo.oc {ε δ:ℝ} (G:Geo ε δ):ℝ:=Real.log (1+G.cz/G.cw)/G.m0
lemma Geo.oc_pos {ε δ:ℝ} (G:Geo ε δ):0<G.oc:=by
 have:=G.cz_pos; have:=G.cw_pos; have:=G.m0_pos
 exact div_pos (Real.log_pos (by
  have:0<G.cz/G.cw:=by positivity
  linarith)) (by linarith)
lemma Geo.oc_le {ε δ L hs:ℝ} {G:Geo ε δ} {x:Pt} (h:G.cz≤G.ff L hs x):G.oc≤G.Om L hs x:=by
 have c:=G.cz_pos; have cw:=G.cw_pos; have m:=G.m0_pos
 unfold Geo.ff at h
 have h1:G.cz/G.cw≤Real.exp (G.m0*G.Om L hs x)-1:=by rw[div_le_iff₀ cw]; linarith
 have h2:=Real.log_le_log (by positivity) (show 1+G.cz/G.cw≤Real.exp (G.m0*G.Om L hs x) by linarith)
 rw[Real.log_exp] at h2
 unfold Geo.oc; rw[div_le_iff₀ (by linarith)]; linarith
noncomputable def Geo.Hm {ε δ:ℝ} (G:Geo ε δ):ℝ:=G.b*(G.oc^2/(12*G.a^2))^(-(1/4):ℝ)
noncomputable def Qg (T:Lift P) (G:Geo P.ε T.δ) (w κs:ℝ):ℝ:=95*Real.exp (T.c4*fy (P.L-P.L/4) (P.L/2-w)/G.θ+κs/G.θ/1000)
structure Jn (T:Lift P) (G:Geo P.ε T.δ) (hs C0:ℝ) (k N q m:ℕ) (η Tt Mq κ2 d0 cp e g1 g2 C3 C4 CB cB K0 κs w:ℝ):Prop extends
  Wt G P.L hs C0 k N q m η Tt Mq κ2 d0 cp e g1 g2 C3 C4 CB cB K0 κs where
 hC:C0=w/G.θ
 w0:0<w
 w1:w≤P.L/4
 k0:0≤κs
 k1:κs≤T.δ/10^5
 hδ:10^5*T.δ+3*T.Cp*T.δ≤T.cQ
 Ee1:4+7/P.L+601*K0≤G.θ/P.L*T.cQ*Real.exp (T.c4*fy (P.L-P.L/4) (P.L/2-w/2)/G.θ)
 Ee2:4+7/P.L+601*K0≤G.θ/P.L*T.cQ*Real.exp (T.δ/(10^9*G.θ))
 Eg:G.θ/P.L*((4/T.c4+10^9+T.Cn*G.Hm)*Qg T G w κs)+7/P.L+3+C3+C4≤K0
lemma Lift.cQ_pos (T:Lift P):0<T.cQ:=by
 have:=T.pos.1; have:=P.B0; have:=mul_pos T.η0 P.be01.1
 unfold Lift.cQ; positivity
variable(J:Jn T G hs C0 k N q m η Tt Mq κ2 d0 cp e g1 g2 C3 C4 CB cB K0 κs w)
include J
lemma Jn.S:Sml G P.L hs:=J.toWt.toRe.F.W.toSml
lemma Jn.hs0:0<hs:=by have:=J.S.hs1; linarith
lemma Jn.W2_bd (c:∀i,Cl G P.L hs (X i)) (c':∃i,In G P.L hs (X i)) :
  1/2*Real.log (N1 X)-1-C3-C4+K0≤W2 G P.L hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 X∧W2 G P.L hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 X≤1/2*Real.log (N1 X)+1+601*K0:=by
 have c3:=J.c3; have c4:=J.c4; have K00:=J.K00
 obtain⟨a1,a2⟩:=BB_bd (C3:=C3) (C4:=C4) (by linarith) (by linarith) c c'
 obtain⟨b1,b2⟩:=hret_bd J.toWt.toRe c
 have x1:=mul_le_mul_of_nonneg_left b2 K00.le; have x2:=mul_nonneg K00.le b1
 unfold W2; constructor<;>linarith
lemma Jn.W1_lo (g:Good T G X):G.θ*Sf G.θ (X 0)-7/P.L+G.θ/P.L*T.cQ*T.Q G X+G.θ/P.L*(T.Cn*(T.HH G X*T.Q G X))≤W1 T G X:=by
 have L0:=P.L0; have t:=G.hθ
 have:=mul_le_mul_of_nonneg_left (g.val J.hδ).1 (show 0≤G.θ/P.L by positivity)
 refine le_trans (le_of_eq ?_) this
 field_simp
lemma Jn.W1_hi (g:Good T G X):W1 T G X≤G.θ*Sf G.θ (X 0)+7/P.L+G.θ/P.L*((4/T.c4+10^9+T.Cn*T.HH G X)*T.Q G X):=by
 have L0:=P.L0; have t:=G.hθ; have:=T.c40
 have:=mul_le_mul_of_nonneg_left (g.val J.hδ).2 (show 0≤G.θ/P.L by positivity)
 refine le_trans this (le_of_eq ?_)
 field_simp
omit J in
lemma HH_nn (g:Good T G X):0≤T.HH G X:=mul_nonneg G.hb.le (Real.rpow_nonneg (Finset.sum_nonneg fun i _=>(g.one i).2.2.2.2.1) _)
theorem Jn.edge (h:GS T G X) (c:∀i,Cl G P.L hs (X i)) (c':∃i,In G P.L hs (X i))
  (near:(∃i,P.L/2-w/2≤|G.θ*Hf P.L G.θ (X i)|)∨∃i j,T.δ/(2*10^4)≤|nq (X i)/nq (X j)-1|) :
  W2 G P.L hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 X+1≤W1 T G X:=by
 have g:=h.good J.hs0 c
 have L0:=P.L0; have t:=G.hθ; have cQ:=T.cQ_pos; have Q1:=g.Q1; have δ0:=G.δ0
 have a:=J.W1_lo g
 have b:=(J.W2_bd c c').2
 have s:=g.size.2.2.2.2
 have H0:0≤G.θ/P.L*(T.Cn*(T.HH G X*T.Q G X)):=by have:=HH_nn g; have:=T.pos.2.2.2.1; positivity
 have F0:0<G.θ/P.L*T.cQ:=by positivity
 rcases near with⟨i,hi⟩ | ⟨i,j,hij⟩
 ·have q:=QQ_h (c4:=T.c4) (A:=P.L-P.L/4) (s:=T.S G X) (h:=T.H G X) t T.c40.le (by linarith) i hi ((g.hh i).trans (by linarith))
  have:=mul_le_mul_of_nonneg_left q F0.le; have:=J.Ee1; unfold Lift.Q at a H0; linarith
 ·have key:∃i j,T.δ/(10^6*G.θ)≤T.S G X i-T.S G X j:=by
   have ni:=nq_pos (g.z0 i); have nj:=nq_pos (g.z0 j)
   have up:=g.sp i j; have d1:=T.d1
   have eS:∀i j,T.S G X i-T.S G X j=Real.log (nq (X i)/nq (X j))/(2*G.θ):=fun i j=>by unfold Lift.S Sf; rw[Real.log_div (nq_pos (g.z0 i)).ne' (nq_pos (g.z0 j)).ne']; field_simp
   set r:=nq (X i)/nq (X j) with hr
   have r0:0<r:=by positivity
   have L1:∀s:ℝ,0<s→ T.δ/(4*10^4)≤ s-1→ s≤2→ T.δ/(8*10^4)≤Real.log s:=fun s s0 h1 h2=>by
    have p:0<T.δ/(4*10^4):=by positivity
    have u:0≤ s-1:=by linarith
    have a:=Real.one_sub_inv_le_log_of_pos s0
    have b:(s-1)/2≤(s-1)/s:=div_le_div_of_nonneg_left u s0 h2
    have c:1-s⁻¹=(s-1)/s:=by field_simp
    linarith
   have fin:∀x,T.δ/(8*10^4)≤ x→ T.δ/(10^6*G.θ)≤ x/(2*G.θ):=fun x hx=>by rw[div_le_div_iff₀ (by positivity) (by positivity)]; have:=mul_le_mul_of_nonneg_right hx t.le; nlinarith
   rcases le_total 1 r with h1 | h1
   ·rw[abs_of_nonneg (by linarith)] at hij up
    exact⟨i,j,by rw[eS]; exact fin _ (L1 r r0 (by linarith) (by linarith))⟩
   ·rw[abs_of_nonpos (by linarith)] at hij up
    have e:nq (X j)/nq (X i)=r⁻¹:=by rw[hr,inv_div]
    have e2:r⁻¹-1=(1-r)*r⁻¹:=by field_simp
    have i1:1≤ r⁻¹:=(one_le_inv₀ r0).2 h1
    have i2:r⁻¹≤2:=by rw[inv_le_comm₀ r0 (by norm_num)]; linarith
    exact⟨j,i,by rw[eS,e]; exact fin _ (L1 _ (by positivity) (by rw[e2]; nlinarith) i2)⟩
  obtain⟨i,j,hij⟩:=key
  have q:=QQ_s (c4:=T.c4) (A:=P.L-P.L/4) (θ:=G.θ) (s:=T.S G X) (h:=T.H G X) i j
  have q':Real.exp (T.δ/(10^9*G.θ))≤Real.exp ((T.S G X i-T.S G X j)/1000):=Real.exp_le_exp.2 (by
   have:T.δ/(10^9*G.θ)=T.δ/(10^6*G.θ)/1000:=by field_simp; norm_num
   rw[this]; linarith)
  have:=mul_le_mul_of_nonneg_left (q'.trans q) F0.le; have:=J.Ee2; unfold Lift.Q at a H0; linarith
theorem Jn.core (c:∀i,Cl G P.L hs (X i)) (c':∃i,In G P.L hs (X i)) (h:GP G P.L hs C0 κs X):GS T G X∧W1 T G X+1≤W2 G P.L hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 X:=by
 have L0:=P.L0; have L1:=P.L1; have t:=G.hθ; have cQ:=T.cQ_pos; have δ0:=G.δ0; have d1:=T.d1; have w0:=J.w0; have w1:=J.w1; have k1:=J.k1; have k0:=J.k0
 obtain⟨h1,h2⟩:=h
 have hH:∀i,|G.θ*Hf P.L G.θ (X i)|≤P.L/2-w:=fun i=>by
  have:=mul_le_mul_of_nonneg_left (h1 i).2 t.le
  rw[abs_mul,abs_of_pos t]; refine this.trans (le_of_eq ?_); unfold Geo.H1; rw[J.hC]; field_simp
 have z:∀i,zc (X i)≠0:=fun i hz=>by
  have e:Hf P.L G.θ (X i)=P.L/G.θ:=by unfold Hf; rw[←zc_norm,hz]; simp
  have:=hH i; rw[e,mul_div_cancel₀ _ t.ne',abs_of_pos L0] at this; linarith
 have r:∀i j,nq (X i)/nq (X j)≤1+4*κs:=fun i j=>by
  have ni:=nq_pos (z i); have nj:=nq_pos (z j)
  have a:=(h2 i j).1
  unfold Sf at a
  have e:1/(2*G.θ)*Real.log (nq (X i))-1/(2*G.θ)*Real.log (nq (X j))=Real.log (nq (X i)/nq (X j))/2/G.θ:=by rw[Real.log_div ni.ne' nj.ne']; field_simp
  rw[e,div_le_div_iff_of_pos_right t] at a
  have b:nq (X i)/nq (X j)≤Real.exp (2*κs):=by rw[←Real.exp_log (show 0<nq (X i)/nq (X j) by positivity)]; exact Real.exp_le_exp.2 (by linarith)
  have:=(abs_le.1 (Real.abs_exp_sub_one_le (x:=2*κs) (by rw[abs_of_nonneg (by linarith)]; linarith))).2
  rw[abs_of_nonneg (by linarith)] at this; linarith
 have gs:GS T G X:=⟨z,fun i j=>by
  have ni:=nq_pos (z i); have nj:=nq_pos (z j)
  have a:=r i j; have b:=r j i
  rw[div_le_iff₀ ni] at b
  have b':1-4*κs≤ nq (X i)/nq (X j):=by
   rw[le_div_iff₀ nj]
   have x:=mul_le_mul_of_nonneg_left b (show 0≤1-4*κs by linarith)
   have y:0≤κs^2*nq (X i):=by positivity
   linarith
  rw[abs_lt]; constructor<;>linarith,fun i=>(hH i).trans_lt (by linarith)⟩
 refine⟨gs,?_⟩
 have g:=gs.good J.hs0 c
 have hi:=J.W1_hi g
 have lo:=(J.W2_bd c c').1
 have s:=g.size.2.2.2.1
 have q:=QQ_up (c4:=T.c4) (A:=P.L-P.L/4) (s:=T.S G X) (h:=T.H G X) (M:=κs/G.θ) t T.c40.le (by linarith[T.c41]) (by linarith) (by linarith) hH (by linarith) (fun i j=>(h2 i j).1) (fun i j=>(h2 i j).2)
 have H:T.HH G X≤G.Hm:=by
  have o:=G.oc_pos; have a0:=G.ha
  have d:=fun i=>(wall J.hs0 L0 (z i) (g.hh i)).2.2.2 G.oc o (Geo.oc_le (h1 i).1)
  have p:0<G.oc^2/(12*G.a^2):=by positivity
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos p ?_ (by norm_num)) G.hb.le
  rw[Fin.sum_univ_three]; linarith[d 0,d 1,d 2]
 have E:=J.Eg
 have Cn:=T.pos.2.2.2.1; have c4:=T.c40; have H0:=HH_nn g; have Q1:=g.Q1
 have x:G.θ/P.L*((4/T.c4+10^9+T.Cn*T.HH G X)*T.Q G X)≤G.θ/P.L*((4/T.c4+10^9+T.Cn*G.Hm)*Qg T G w κs):=by
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ q (by linarith) ?_) (by positivity)
  ·have:=mul_le_mul_of_nonneg_left H Cn.le; linarith
  ·have:=H0.trans H; positivity
 linarith
end FV
end
section
namespace FV
variable{P:Par} {T:Lift P} {G:Geo P.ε T.δ} {hs C0:ℝ} {k N q m:ℕ} {η Tt Mq κ2 κs d0 cp e g1 g2 C3 C4 CB cB K0 w b:ℝ} {X:Cf} {i:Fin 3}
lemma nq_ct:Continuous nq:=by unfold nq; fun_prop
lemma In.ev (S:Sml G P.L hs) (h:In G P.L hs (X i)):∀ᶠ Y:Cf in nhds X,In G P.L hs (Y i):=by
 obtain⟨g,l,a,-⟩:=ff_true S h
 have m:=G.m0_pos; have cw:=G.cw_pos
 have e1:∀ᶠ Y:Cf in nhds X,0<G.Om P.L hs (Y i):=(a.cd.continuousAt.eventually (lt_mem_nhds h.ff0)).mono fun Y hY=>by
  have hY:0<G.cw*(Real.exp (G.m0*G.Om P.L hs (Y i))-1):=hY
  have:=(mul_pos_iff_of_pos_left cw).1 hY
  by_contra hc; push Not at hc
  have:=Real.exp_le_one_iff.2 (show G.m0*G.Om P.L hs (Y i)≤0 from mul_nonpos_of_nonneg_of_nonpos (by linarith) hc)
  linarith
 have c2:ContinuousAt (fun Y:Cf=>Y i 2) X:=(HasGL.coord i 2 X).cd.continuousAt
 have e2:∀ᶠ Y:Cf in nhds X,zc (Y i)=0→ 0<Y i 2:=by
  by_cases z:zc (X i)=0
  ·exact(c2.eventually (lt_mem_nhds (h.2 z))).mono fun Y hY _=>hY
  ·have:ContinuousAt (fun Y:Cf=>zc (Y i)) X:=(zc_cont.comp (continuous_apply i)).continuousAt
   exact(this.eventually_ne z).mono fun Y hY hz=>absurd hz hY
 exact e1.and e2
variable(J:Jn T G hs C0 k N q m η Tt Mq κ2 d0 cp e g1 g2 C3 C4 CB cB K0 κs w)
include J
lemma Jn.out_ev (c:∀i,Cl G P.L hs (X i)) (ng:¬ GS T G X) :
  ∀ᶠ Y:Cf in nhds X,(∀i,Cl G P.L hs (Y i))→(∃i,In G P.L hs (Y i))→ WW T G hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 Y=W2 G P.L hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 Y:=by
 have L0:=P.L0; have t:=G.hθ; have δ0:=G.δ0; have w0:=J.w0
 suffices H:∀ᶠ Y:Cf in nhds X,GS T G Y→(∃i,P.L/2-w/2≤|G.θ*Hf P.L G.θ (Y i)|)∨∃i j,T.δ/(2*10^4)≤|nq (Y i)/nq (Y j)-1| from
  H.mono fun Y hY c c'=>by
   unfold WW; split_ifs with h
   ·have:=J.edge h c c' (hY h)
    unfold smin; rw[(ps_hi (show 1≤W1 T G Y-W2 G P.L hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 Y by linarith)).1,add_zero]
   ·rfl
 by_cases z:∃i,zc (X i)=0
 ·obtain⟨i,hz⟩:=z
  have e:Hf P.L G.θ (X i)=P.L/G.θ:=by unfold Hf; rw[←zc_norm,hz]; simp
  have hc:P.L/(2*G.θ)<Hf P.L G.θ (X i):=by rw[e]; exact div_lt_div_of_pos_left L0 t (by linarith)
  refine(Hf_ev (X:=X) (i:=i) t (div_le_div_of_nonneg_left L0.le t (by linarith)) (c i).2 hc).mono fun Y hY gs=>.inl ⟨i,?_⟩
  have:=mul_le_mul_of_nonneg_left hY t.le
  rw[show G.θ*(P.L/(2*G.θ))=P.L/2 by field_simp] at this
  linarith[le_abs_self (G.θ*Hf P.L G.θ (Y i))]
 ·push Not at z
  have cH:∀i,ContinuousAt (fun Y:Cf=>|G.θ*Hf P.L G.θ (Y i)|) X:=fun i=>by
   obtain⟨g,a,-⟩:=Hf_GL (L:=P.L) t (z i)
   exact((a.cd.continuousAt).const_mul _).abs
  have cn:∀i,ContinuousAt (fun Y:Cf=>nq (Y i)) X:=fun i=>(nq_ct.comp (continuous_apply i)).continuousAt
  have cN:∀i j,ContinuousAt (fun Y:Cf=>|nq (Y i)/nq (Y j)-1|) X:=fun i j=>
   ((((cn i).div (cn j) (nq_pos (z j)).ne').sub continuousAt_const).abs)
  by_cases h1:∃i j,T.δ/10^4≤|nq (X i)/nq (X j)-1|
  ·obtain⟨i,j,h⟩:=h1
   exact((cN i j).eventually (lt_mem_nhds (show T.δ/(2*10^4)<_ from lt_of_lt_of_le (by rw[div_lt_div_iff₀ (by positivity) (by positivity)]; linarith) h))).mono fun Y hY _=>.inr ⟨i,j,hY.le⟩
  ·push Not at h1
   have:∃i,P.L/2≤|G.θ*Hf P.L G.θ (X i)|:=by by_contra hc; push Not at hc; exact ng ⟨z,h1,hc⟩
   obtain⟨i,h⟩:=this
   exact((cH i).eventually (lt_mem_nhds (show P.L/2-w/2<_ by linarith))).mono fun Y hY _=>.inl ⟨i,hY.le⟩
omit J in
lemma GS.ev (h:GS T G X):∀ᶠ Y:Cf in nhds X,GS T G Y:=by
 have t:=G.hθ
 have cH:∀i,ContinuousAt (fun Y:Cf=>|G.θ*Hf P.L G.θ (Y i)|) X:=fun i=>by
  obtain⟨g,a,-⟩:=Hf_GL (L:=P.L) t (h.1 i)
  exact((a.cd.continuousAt).const_mul _).abs
 have cn:∀i,ContinuousAt (fun Y:Cf=>nq (Y i)) X:=fun i=>(nq_ct.comp (continuous_apply i)).continuousAt
 have cN:∀i j,ContinuousAt (fun Y:Cf=>|nq (Y i)/nq (Y j)-1|) X:=fun i j=>
  ((((cn i).div (cn j) (nq_pos (h.1 j)).ne').sub continuousAt_const).abs)
 have cz:∀i,ContinuousAt (fun Y:Cf=>zc (Y i)) X:=fun i=>(zc_cont.comp (continuous_apply i)).continuousAt
 refine(Filter.eventually_all.2 fun i=>(cz i).eventually_ne (h.1 i)).and ((Filter.eventually_all.2 fun i=>Filter.eventually_all.2 fun j=>(cN i j).eventually (gt_mem_nhds (h.2.1 i j))).and (Filter.eventually_all.2 fun i=>(cH i).eventually (gt_mem_nhds (h.2.2 i))))
noncomputable def Vm (P:Par) (T:Lift P) (θ K0:ℝ):ℝ:=P.L/θ*(6+7/P.L+601*K0)
omit J in
lemma Vm_pos (hK:0<K0):0<Vm P T G.θ K0:=by have:=P.L0; have:=G.hθ; unfold Vm; positivity
noncomputable def Dm (T:Lift P) (G:Geo P.ε T.δ) (K0:ℝ):ℝ:=(G.b*T.Cn/Vm P T G.θ K0)^4
lemma Jn.small (g:Good T G X) (c:∀i,Cl G P.L hs (X i)) (c':∃i,In G P.L hs (X i)) (gs:GS T G X) (h:W1 T G X<W2 G P.L hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 X+1) :
  T.Q G X≤Vm P T G.θ K0/T.cQ∧0<Dm T G K0∧Dm T G K0≤∑i,G.dis P.L (X i)∧T.Cn*(T.HH G X*T.Q G X)≤Vm P T G.θ K0:=by
 have L0:=P.L0; have t:=G.hθ; have cQ:=T.cQ_pos; have Q1:=g.Q1; have K00:=J.K00; have b0:=G.hb
 have a:=J.W1_lo g
 have b:=(J.W2_bd c c').2
 have s:=g.size.2.2.2.2
 have H:=HH_nn g; have Cn:=T.pos.2.2.2.1
 have V0:=Vm_pos (P:=P) (T:=T) (G:=G) K00
 have v:T.cQ*T.Q G X+T.Cn*(T.HH G X*T.Q G X)≤Vm P T G.θ K0:=by
  have:G.θ/P.L*(T.cQ*T.Q G X+T.Cn*(T.HH G X*T.Q G X))≤6+7/P.L+601*K0:=by linarith
  have:=mul_le_mul_of_nonneg_left this (show 0≤P.L/G.θ by positivity)
  rw[←mul_assoc,show P.L/G.θ*(G.θ/P.L)=1 by field_simp,one_mul] at this; exact this
 have HQ:0≤T.Cn*(T.HH G X*T.Q G X):=by positivity
 have cQQ:0<T.cQ*T.Q G X:=by positivity
 refine⟨by rw[le_div_iff₀ cQ]; linarith,by unfold Dm; positivity,?_,by linarith⟩
 have dp:0 <∑i,G.dis P.L (X i):=by
  obtain⟨j,hj⟩:=c'
  exact Finset.sum_pos' (fun i _=>(g.one i).2.2.2.2.1) ⟨j,Finset.mem_univ j,(g.one j).2.2.2.2.2.2.2 ((wall J.hs0 L0 (g.z0 j) (g.hh j)).2.1 hj.1)⟩
 set D:=∑i,G.dis P.L (X i) with hD
 have e:T.HH G X=G.b*D^(-(1/4):ℝ):=rfl
 have h2:T.Cn*T.HH G X≤Vm P T G.θ K0:=by
  have:T.Cn*(T.HH G X*1)≤T.Cn*(T.HH G X*T.Q G X):=by gcongr
  linarith
 rw[e] at h2
 have p:0<D^(1/4:ℝ):=Real.rpow_pos_of_pos dp _
 rw[Real.rpow_neg dp.le] at h2
 have h3:G.b*T.Cn/Vm P T G.θ K0≤D^(1/4:ℝ):=by
  rw[div_le_iff₀ V0]
  have:=mul_le_mul_of_nonneg_right h2 p.le
  rw[show T.Cn*(G.b*(D^(1/4:ℝ))⁻¹)*D^(1/4:ℝ)=G.b*T.Cn by field_simp] at this; linarith
 have:=pow_le_pow_left₀ (by positivity) h3 4
 rw[←Real.rpow_natCast (D^(1/4:ℝ)),←Real.rpow_mul dp.le] at this
 norm_num at this; unfold Dm; norm_num; exact this
theorem Jn.drift (c:∀i,In G P.L hs (X i)) (b0:0≤ b) (b1:8*b*CB≤ cB) (b2:2*b*K0≤ min (1/10^6) (P.L/15000)/4)
  (b3:b*(G.θ/P.L)^2*GC T G (Vm P T G.θ K0/T.cQ) (Dm T G K0)^2≤G.θ/P.L*(T.a0/4)) {r:ℝ} (r1:r≤ cB/2*G.U) (r2:r≤T.a0/(4*P.L*G.θ)) (r0:0≤ r) :
  ∃g l,HasGL (WW T G hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0) X g l∧l+b*ip g g≤-(r/N1 X):=by
 have L0:=P.L0; have t:=G.hθ
 have n0:=fun i=>(c i).nn0
 have Np:=N1_pos n0
 have c1:=fun i=>(c i).cl
 have ev:∀ᶠ Y:Cf in nhds X,∀i,In G P.L hs (Y i):=Filter.eventually_all.2 fun i=>(c i).ev J.S
 have d2:¬ GP G P.L hs C0 κs X→∃g l,HasGL (W2 G P.L hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0) X g l∧l+b*ip g g≤-(r/N1 X):=fun ng=>by
  obtain⟨g,l,a,h⟩:=J.toWt.drift c ng b0 b1 b2
  exact⟨g,l,a,h.trans (neg_le_neg (div_le_div_of_nonneg_right r1 Np.le))⟩
 by_cases gs:GS T G X
 ·have g:=gs.good J.hs0 c1
  have evW:(fun Y=>smin (W1 T G Y) (W2 G P.L hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 Y)) =ᶠ[nhds X] WW T G hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0:=gs.ev.mono fun Y hY=>by show _=WW T G hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 Y; unfold WW; rw[if_pos hY]
  have dp:0 <∑i,G.dis P.L (X i):=Finset.sum_pos (fun i _=>(g.one i).2.2.2.2.2.2.2 ((wall J.hs0 L0 (g.z0 i) (g.hh i)).2.1 (c i).1)) Finset.univ_nonempty
  obtain⟨gA,lA,hA,hl⟩:=g.interior dp
  have hW1:HasGL (W1 T G) X _ _:=hA.cmul (G.θ/P.L)
  obtain⟨n1,n2,-,-,-⟩:=g.size
  have d1:W1 T G X<W2 G P.L hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 X+1→ G.θ/P.L*lA+b*ip ((G.θ/P.L)•gA) ((G.θ/P.L)•gA)≤-(r/N1 X):=fun h=>by
   obtain⟨s1,s2,s3,-⟩:=J.small g c1 ⟨0,c 0⟩ gs h
   obtain⟨g',l',hA',hg⟩:=g.grad s1 s2 s3
   rw[←hA.ip_eq hA'] at hg
   set Λ:=((lamd T G X)⁻¹)^2 with hΛ
   have eΛ:Λ=1/(G.θ^2*nq (X 0)):=by rw[hΛ]; unfold lamd; rw[inv_pow,mul_pow,Real.sq_sqrt n1.le,one_div]
   have Λ0:0<Λ:=by rw[eΛ]; positivity
   have x1:=mul_le_mul_of_nonneg_left hl (show 0≤G.θ/P.L by positivity)
   have x2:=mul_le_mul_of_nonneg_left hg (show 0≤ b*(G.θ/P.L)^2 by positivity)
   have x3:=mul_le_mul_of_nonneg_left b3 Λ0.le
   have x4:r/N1 X≤Λ*(G.θ/P.L*(T.a0/4)):=by
    have a0:=T.a00
    have e:Λ*(G.θ/P.L*(T.a0/4))=T.a0/(4*P.L*G.θ)/nq (X 0):=by rw[eΛ]; field_simp
    rw[e]; exact div_le_div₀ (r0.trans r2) r2 n1 n2
   rw[ip_ss]; linarith
  by_cases gp:GP G P.L hs C0 κs X
  ·have lt:=(J.core c1 ⟨0,c 0⟩ gp).2
   obtain⟨_,g',l',hr,-⟩:=J.toWt.toRe.ex c
   obtain⟨U1,hU,sc⟩:=J.sc
   obtain⟨g'',l'',hs',-⟩:=sc G.U hU X _ (ff_Ph J.S c)
   have hB:HasGL (W2 G P.L hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0) X _ _:=hs'.add (((HasGL.const 601 X).sub hr).cmul K0)
   obtain⟨g,l,a,h⟩:=smin_drift hW1 hB b0 d1 (r:=-(r/N1 X)) (fun h=>by linarith)
   exact⟨g,l,a.congr evW,h⟩
  ·obtain⟨gB,lB,hB,h2⟩:=d2 gp
   obtain⟨g,l,a,h⟩:=smin_drift hW1 hB b0 d1 (fun _=>h2)
   exact⟨g,l,a.congr evW,h⟩
 ·have ng:¬ GP G P.L hs C0 κs X:=fun h=>gs (J.core c1 ⟨0,c 0⟩ h).1
  obtain⟨g,l,a,h⟩:=d2 ng
  exact⟨g,l,a.congr ((J.out_ev c1 gs).mp (ev.mono fun Y hY h=>(h (fun i=>(hY i).cl) ⟨0,hY 0⟩).symm)),h⟩
end FV
end
section
namespace FV
lemma exp_pair {x y τ κ:ℝ} (k0:0<κ) (k1:κ≤1) (τ0:0≤τ) (hτ:τ≤κ/10) (hx:x≤τ) (hy:y≤τ) (h:1/2*(x+y)≤-(κ*τ)):1/2*(Real.exp x+Real.exp y)≤1:=by
 have key:∀x y:ℝ,x≤τ→ y≤ x→ 1/2*(x+y)≤-(κ*τ)→ Real.exp x+Real.exp y≤2:=fun x y hx hyx h=>by
  rcases le_total x 0 with x0 | x0
  ·linarith[Real.exp_le_one_iff.2 x0,Real.exp_le_one_iff.2 (hyx.trans x0)]
  have kτ:0≤κ*τ:=by positivity
  have ex:=(abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x:=x) (by rw[abs_of_nonneg x0]; linarith))).2
  have x2:x^2≤τ^2:=pow_le_pow_left₀ x0 hx 2
  have t2:τ*τ≤κ/10*τ:=mul_le_mul_of_nonneg_right hτ τ0
  have t3:τ^2≤1/10*τ:=by nlinarith
  rcases le_total (-1) y with y1 | y1
  ·rcases le_total (-(4*τ)) y with y2 | y2
   ·have ey:=(abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x:=y) (by rw[abs_of_nonpos (by linarith)]; linarith))).2
    have:y^2≤(4*τ)^2:=by rw[←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by rw[abs_of_nonpos (by linarith)]; linarith) 2
    nlinarith
   ·have c:=convexOn_exp.2 (Set.mem_univ (-1:ℝ)) (Set.mem_univ (0:ℝ)) (show 0≤-y by linarith) (show 0≤1+y by linarith) (by ring)
    simp only[smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at c
    rw[show -y * -1=y by ring] at c
    have e1:Real.exp (-1)≤1/2:=by rw[Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; have:=Real.exp_one_gt_d9; norm_num; linarith
    have:=mul_le_mul_of_nonneg_left e1 (show 0≤-y by linarith)
    linarith
  ·have e1:Real.exp (-1)≤1/2:=by
    rw[Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; have:=Real.exp_one_gt_d9; norm_num; linarith
   have:=Real.exp_le_exp.2 y1
   linarith
 rcases le_total y x with c | c
 ·linarith[key x y hx c h]
 ·linarith[key y x hy c (by linarith)]
section
variable{ζ β:Pt→ℝ} {k1 k2 k3:Pt→ Pt→ Pt→ℝ} {c:ℝ} (F:SF ζ β k1 k2 k3 c)
include F
theorem tt_gain {A:ℝ} (A0:0<A) (c0:0<c) (hA:21/10≤A*c) {d p q:Pt} (hd:ζ d=0) (hb:β d≤1) (nd:0<nn d) (np:0<nn p) (nq:0<nn q) :
  21/20*tt ζ β k1 k2 k3 A d p q≤1/2*(tt ζ β k1 k2 k3 A p p q+tt ζ β k1 k2 k3 A q p q):=by
 have h1:=dbl F A0.le nd np nq
 have h2:=dbl F A0.le nd nq np
 rw[tt_s2 F,F.s2 q p] at h2
 have T0:0≤ζ p^6*β q*k1 p q d:=mul_nonneg (mul_nonneg (pow_nonneg (F.z0 _) _) (F.b0 _)) (F.p1 _ _ _)
 have T1:0≤ζ q^6*β p*k1 q p d:=mul_nonneg (mul_nonneg (pow_nonneg (F.z0 _) _) (F.b0 _)) (F.p1 _ _ _)
 have l1:ta ζ β k1 p q d≤ζ p^6*β q*k1 p q d:=by have:=mul_le_mul_of_nonneg_left hb T0; unfold ta; linarith
 have l2:ta ζ β k1 q d p≤ζ q^6*β p*k1 q p d:=by
  rw[ta_sw F]
  have:=mul_le_mul_of_nonneg_left hb T1; unfold ta; linarith
 have I0:=F.p2 p q d
 have l3:tb ζ β k2 p q d≤ζ p^3*ζ q^3*k2 p q d:=by
  have:0≤ζ p^3*ζ q^3*k2 p q d:=mul_nonneg (mul_nonneg (pow_nonneg (F.z0 _) _) (pow_nonneg (F.z0 _) _)) I0
  have:=mul_le_mul_of_nonneg_left hb this; unfold tb; linarith
 have z1:ta ζ β k1 d p q=0:=by unfold ta; rw[hd]; ring
 have z2:tb ζ β k2 d p q=0:=by unfold tb; rw[hd]; ring
 have z3:tb ζ β k2 q d p=0:=by unfold tb; rw[hd]; ring
 have z4:tc ζ k3 d p q=0:=by unfold tc; rw[hd]; ring
 have am:ζ p^3*ζ q^3≤1/2*(ζ p^4*ζ q^2+ζ q^4*ζ p^2):=by have:=mul_nonneg (sq_nonneg (ζ p*ζ q)) (sq_nonneg (ζ p-ζ q)); nlinarith
 have am3:=l3.trans (mul_le_mul_of_nonneg_right am I0)
 have g1:tt ζ β k1 k2 k3 A d p q=ta ζ β k1 p q d+ta ζ β k1 q d p+A*tb ζ β k2 p q d:=by unfold tt; rw[z1,z2,z3,z4]; ring
 rw[g1]
 have Y0:0≤(ζ p^4*ζ q^2+ζ q^4*ζ p^2)*k2 p q d:=mul_nonneg (add_nonneg (mul_nonneg (pow_nonneg (F.z0 _) _) (pow_nonneg (F.z0 _) _)) (mul_nonneg (pow_nonneg (F.z0 _) _) (pow_nonneg (F.z0 _) _))) I0
 have s1:=mul_le_mul_of_nonneg_right hA T0
 have s2:=mul_le_mul_of_nonneg_right hA T1
 have s3:=mul_le_mul_of_nonneg_right hA (mul_nonneg A0.le Y0)
 have s4:=mul_le_mul_of_nonneg_left am3 A0.le
 have s5:=mul_nonneg A0.le Y0
 have e1:A^2*c*(ζ p^4*ζ q^2*k2 p q d)+A^2*c*(ζ q^4*ζ p^2*k2 p q d)=A*c*(A*((ζ p^4*ζ q^2+ζ q^4*ζ p^2)*k2 p q d)):=by ring
 linarith
omit F
theorem tt_gain' {A:ℝ} (F:SF ζ β k1 k2 k3 c) (A0:0<A) (c0:0<c) (hA:21/10≤A*c) {X:Cf} {i j k:Fin 3} (hij:i≠j) (hik:i≠k) (hjk:j≠k)
  (hd:ζ (X i)=0) (hb:β (X i)≤1) (n0:∀i,0<nn (X i)) :
  21/20*tt ζ β k1 k2 k3 A (X 0) (X 1) (X 2)≤1/2*(tt ζ β k1 k2 k3 A (cpy X i j 0) (cpy X i j 1) (cpy X i j 2)+tt ζ β k1 k2 k3 A (cpy X i k 0) (cpy X i k 1) (cpy X i k 2)):=by
 rw[tt_perm F A X hij hik hjk,tt_perm F A (cpy X i j) hij hik hjk,tt_perm F A (cpy X i k) hij hik hjk,cpy_same,cpy_same,cpy_ne _ _ _ _ hij.symm,cpy_ne _ _ _ _ hik.symm,cpy_ne _ _ _ _ hij.symm,cpy_ne _ _ _ _ hik.symm]
 exact tt_gain F A0 c0 hA hd hb (n0 _) (n0 _) (n0 _)
lemma pc_anti {s t:ℝ} (h:s≤ t):pc t≤ pc s:=pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) 3
lemma hard_SF1 {ε:ℝ} (F:SF ζ β (h1 ε) (h2 ε) (h3 ε) c) (e0:0<ε):SF ζ β (h1 ε) (h2 ε) (h3 ε) 1:=by
 refine⟨F.z0,F.b0,F.p1,F.p2,F.p3,F.s1,F.s2,F.s3,F.s4,fun p q d np nq nd=>?_,fun p q d np nq nd=>?_⟩
 ·rw[one_mul]; refine pc_anti ?_
  have e:ε/8*(((nn p)⁻¹+(nn p)⁻¹)*(nn p+nn p+nn q))=ε*((nn p)⁻¹*(nn p+nn q+nn d))-(ε/2+3*ε/4*((nn p)⁻¹*nn q)+ε*((nn p)⁻¹*nn d)):=by field_simp; ring
  rw[e]; have:0≤ε/2+3*ε/4*((nn p)⁻¹*nn q)+ε*((nn p)⁻¹*nn d):=by positivity
  linarith
 ·rw[one_mul]; refine pc_anti ?_
  have e:ε/64*(((nn p)⁻¹+(nn p)⁻¹+(nn q)⁻¹)*(nn p+nn p+nn q))=ε/8*(((nn p)⁻¹+(nn q)⁻¹)*(nn p+nn q+nn d))-(11*ε/64+3*ε/32*((nn p)⁻¹*nn q+(nn q)⁻¹*nn p)+ε/8*(((nn p)⁻¹+(nn q)⁻¹)*nn d)):=by field_simp; ring
  rw[e]; have:0≤11*ε/64+3*ε/32*((nn p)⁻¹*nn q+(nn q)⁻¹*nn p)+ε/8*(((nn p)⁻¹+(nn q)⁻¹)*nn d):=by positivity
  linarith
lemma soft_SF1 {q:ℕ} {ε T:ℝ} {s h:Pt→ℝ} (F:SF ζ β (o1 q ε) (o2 q ε T s h) (o3 q ε T s h) c) (hE:∀x,Er q ε x x≤1/2):SF ζ β (o1 q ε) (o2 q ε T s h) (o3 q ε T s h) (1/6):=by
 have cmp:∀A B:ℝ,0<A→ 0<B→ B≤6*A→ 1/6*A⁻¹≤B⁻¹:=fun A B a b h=>by rw[one_div,←mul_inv]; exact inv_anti₀ b h
 refine⟨F.z0,F.b0,F.p1,F.p2,F.p3,F.s1,F.s2,F.s3,F.s4,fun p r d _ _ _=>?_,fun p r d _ _ _=>?_⟩
 all_goals
  have a1:=Er_pos (q:=q) (ε:=ε) p r; have a2:=Er_pos (q:=q) (ε:=ε) p d; have a3:=hE p; have a4:=Er_pos (q:=q) (ε:=ε) p p
  have a5:=Er_pos (q:=q) (ε:=ε) r p; have a6:=Er_pos (q:=q) (ε:=ε) r d
  have a7:=Cs_pos (T:=T) (s:=s) (h:=h) p r; have a8:=Cs_pos (T:=T) (s:=s) (h:=h) r p
 ·unfold o1 o2; rw[Cs_self]
  exact cmp _ _ (by positivity) (by positivity) (by linarith)
 ·unfold o2 o3; rw[Cs_self]
  exact cmp _ _ (by positivity) (by positivity) (by linarith)
end
theorem As_gain {t0:ℝ} {X:Cf} (hn:∀i,0<nn (X i)) {i j k:Fin 3} (hij:i≠j) (hik:i≠k) (hjk:j≠k) (hi:ua t0 (X i)=0) :
  21/20*As t0 X≤1/2*(As t0 (cpy X i j)+As t0 (cpy X i k)):=by
 have sm:∀(Y:Cf),As t0 Y=(nn (Y i)*ua t0 (Y i)^3+nn (Y j)*ua t0 (Y j)^3+nn (Y k)*ua t0 (Y k)^3)*(1/Real.sqrt (nn (Y i)^2+nn (Y j)^2+nn (Y k)^2)):=fun Y=>by unfold As R2; rw[Fin.sum_univ_three,Fin.sum_univ_three,jump_perm hij hik hjk fun l=>nn (Y l)*ua t0 (Y l)^3,jump_perm hij hik hjk fun l=>nn (Y l)^2]
 rw[sm,sm,sm,cpy_same,cpy_same,cpy_ne _ _ _ _ hij.symm,cpy_ne _ _ _ _ hik.symm,cpy_ne _ _ _ _ hij.symm,cpy_ne _ _ _ _ hik.symm,hi]
 have a0:0≤ nn (X j)*ua t0 (X j)^3:=mul_nonneg (hn j).le (pow_nonneg (pz_nonneg _) 3)
 have b0:0≤ nn (X k)*ua t0 (X k)^3:=mul_nonneg (hn k).le (pow_nonneg (pz_nonneg _) 3)
 set a:=nn (X j)*ua t0 (X j)^3
 set b:=nn (X k)*ua t0 (X k)^3
 have p1:=hn i; have p2:=hn j; have p3:=hn k
 set S:=nn (X j)^2+nn (X k)^2 with hS
 have S0:0<S:=by positivity
 have q:∀T,0<T→ T≤2*S→ 7/10*(1/Real.sqrt S)≤1/Real.sqrt T:=fun T T0 hT=>by
  have:Real.sqrt T≤10/7*Real.sqrt S:=by
   rw[show(10/7:ℝ)=Real.sqrt (100/49) by rw[show(100/49:ℝ)=(10/7)^2 by norm_num,Real.sqrt_sq (by norm_num)],←Real.sqrt_mul (by norm_num)]
   exact Real.sqrt_le_sqrt (by linarith)
  have s0:=Real.sqrt_pos.2 S0; have t0:=Real.sqrt_pos.2 T0
  rw[mul_one_div,div_le_div_iff₀ s0 t0]; linarith
 have q0:1/Real.sqrt (nn (X i)^2+nn (X j)^2+nn (X k)^2)≤1/Real.sqrt S:=
  one_div_le_one_div_of_le (Real.sqrt_pos.2 S0) (Real.sqrt_le_sqrt (by have:=sq_nonneg (nn (X i)); linarith))
 have q1:=q (nn (X j)^2+nn (X j)^2+nn (X k)^2) (by positivity) (by have:=sq_nonneg (nn (X k)); linarith)
 have q2:=q (nn (X k)^2+nn (X j)^2+nn (X k)^2) (by positivity) (by have:=sq_nonneg (nn (X j)); linarith)
 have r1:=mul_le_mul_of_nonneg_left q1 (show 0≤ a+a+b by linarith)
 have r2:=mul_le_mul_of_nonneg_left q2 (show 0≤ b+a+b by linarith)
 have r0:=mul_le_mul_of_nonneg_left q0 (show 0≤ a+b by linarith)
 have z:nn (X i)*0^3+a+b=a+b:=by ring
 rw[z]; linarith
section
variable{ψ:Pt→ℝ}
theorem Bs_gain (h0:∀x,0≤ψ x) {C3 C4:ℝ} (hC3:0≤C3) (hC4:20*(C3+2)≤C4) {X:Cf} (hn:∀i,0<nn (X i)) {i j k:Fin 3} (hij:i≠j) (hik:i≠k) (hjk:j≠k)
  (h1:∀x,ψ x≤1/12) (hi:ψ (X i)=0) (hj:0<ψ (X j)) (hk:0<ψ (X k)) :
  ∃s,0≤ s∧s≤1/6∧Bs (fun i Y=>ψ (Y i)) C3 C4 (cpy X i j)≤Bs (fun i Y=>ψ (Y i)) C3 C4 X+(C3+C4)*s∧Bs (fun i Y=>ψ (Y i)) C3 C4 (cpy X i k)≤Bs (fun i Y=>ψ (Y i)) C3 C4 X+(C3+C4)*s ∧
   1/2*(Bs (fun i Y=>ψ (Y i)) C3 C4 (cpy X i j)+Bs (fun i Y=>ψ (Y i)) C3 C4 (cpy X i k))≤Bs (fun i Y=>ψ (Y i)) C3 C4 X-s/5:=by
 set φ:Fin 3→ Cf→ℝ:=fun i Y=>ψ (Y i) with hφ
 have Pp:=P4_pos hn
 have R0:=Real.sqrt_pos.2 Pp
 have hc:∀l,∀m,0<nn (cpy X i l m):=fun l m=>by obtain⟨a,e⟩:=cpy_val X i l m; rw[e]; exact hn a
 have sumD:∀Y:Cf,∑l,Df φ l Y=Df φ i Y+Df φ j Y+Df φ k Y:=fun Y=>by rw[Fin.sum_univ_three]; exact jump_perm hij hik hjk fun l=>Df φ l Y
 have P4e:∀Y:Cf,P4 Y=nn (Y i)^4+nn (Y j)^4+nn (Y k)^4:=fun Y=>by unfold P4; rw[Fin.sum_univ_three]; exact jump_perm hij hik hjk fun l=>nn (Y l)^4
 have key:∀l,l≠i→ 1/Real.sqrt (P4 X)*(707/1000)≤1/Real.sqrt (P4 (cpy X i l)):=fun l hl=>by
  have Pl:=P4_pos (hc l)
  have:P4 (cpy X i l)≤2*P4 X:=by
   rw[P4e,P4e,cpy_same,cpy_ne _ _ _ _ hij.symm,cpy_ne _ _ _ _ hik.symm]
   have a:=pow_pos (hn i) 4; have b:=pow_pos (hn j) 4; have c:=pow_pos (hn k) 4
   have:l=j∨l=k:=by revert hij hik hjk hl; clear * -; revert i j k l; decide
   rcases this with rfl | rfl<;>linarith
  have s1:Real.sqrt (P4 (cpy X i l))≤1000/707*Real.sqrt (P4 X):=by rw[Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt Pp.le]; linarith
  have s2:=Real.sqrt_pos.2 Pl
  rw[one_div,inv_mul_eq_div,div_le_div_iff₀ R0 s2]; linarith
 set a:=Df φ j X with ha
 set b:=Df φ k X with hb
 have ae:a=ψ (X j)*(nn (X j)^2*(1/Real.sqrt (P4 X))):=rfl
 have be:b=ψ (X k)*(nn (X k)^2*(1/Real.sqrt (P4 X))):=rfl
 have a0:0<a:=by rw[ae]; have:=hn j; positivity
 have b0:0<b:=by rw[be]; have:=hn k; positivity
 have D1:707/1000*(2*a+b)≤∑l,Df φ l (cpy X i j):=by
  rw[sumD]; unfold Df qf; simp only[hφ,cpy_same,cpy_ne _ _ _ _ hij.symm,cpy_ne _ _ _ _ hik.symm]
  have q:=key j hij.symm
  have q1:=mul_le_mul_of_nonneg_left q (show 0≤ψ (X j)*nn (X j)^2 by positivity)
  have q2:=mul_le_mul_of_nonneg_left q (show 0≤ψ (X k)*nn (X k)^2 by positivity)
  rw[ae,be]; linarith
 have D2:707/1000*(a+2*b)≤∑l,Df φ l (cpy X i k):=by
  rw[sumD]; unfold Df qf; simp only[hφ,cpy_same,cpy_ne _ _ _ _ hij.symm,cpy_ne _ _ _ _ hik.symm]
  have q:=key k hik.symm
  have q1:=mul_le_mul_of_nonneg_left q (show 0≤ψ (X j)*nn (X j)^2 by positivity)
  have q2:=mul_le_mul_of_nonneg_left q (show 0≤ψ (X k)*nn (X k)^2 by positivity)
  rw[ae,be]; linarith
 have D3:∑l,Df φ l X=a+b:=by rw[sumD]; unfold Df; simp only[hφ,hi,zero_mul,zero_add]; rfl
 have r0:=Df_sum_ge h0 X; have r1:=Df_sum_ge h0 (cpy X i j); have r2:=Df_sum_ge h0 (cpy X i k)
 change rf φ X≤_ at r0; change rf φ (cpy X i j)≤_ at r1; change rf φ (cpy X i k)≤_ at r2
 have rp:∀Y:Cf,0<Df φ j Y→ 0<rf φ Y:=fun Y h=>Real.sqrt_pos.2 (Finset.sum_pos' (fun l _=>sq_nonneg _) ⟨j,Finset.mem_univ _,by positivity⟩)
 have jp:∀l,0<Df φ j (cpy X i l):=fun l=>by
  have:=P4_pos (hc l); have:=Real.sqrt_pos.2 this; have:=hc l j
  unfold Df qf; simp only[hφ,cpy_ne _ _ _ _ hij.symm] at *; positivity
 obtain⟨t,-,ht⟩:=Finset.exists_max_image Finset.univ (fun i=>1/2*Real.log (nn (X i))) Finset.univ_nonempty
 have M0:=sm_ge (fun l=>1/2*Real.log (nn (X l))) (rp X a0) t
 have M1:∀l,sm (fun m=>1/2*Real.log (nn (cpy X i l m))) (rf φ (cpy X i l))≤1/2*Real.log (nn (X t))+2*rf φ (cpy X i l):=fun l=>
  sm_le _ (rp _ (jp l)) fun m=>by obtain⟨a,e⟩:=cpy_val X i l m; rw[e]; exact ht a (Finset.mem_univ a)
 have m1:=M1 j; have m2:=M1 k
 have z1:=(rp _ (jp j)).le; have z2:=(rp _ (jp k)).le
 unfold Bs
 rw[D3] at r0 ⊢
 have c1:=mul_nonneg hC3 z1; have c2:=mul_nonneg hC3 z2
 have c3:=mul_le_mul_of_nonneg_left r0 hC3
 have c4:=mul_le_mul_of_nonneg_left D1 (show 0≤C4-2 by linarith)
 have c5:=mul_le_mul_of_nonneg_left D2 (show 0≤C4-2 by linarith)
 have c6:=mul_le_mul_of_nonneg_right hC4 (add_pos a0 b0).le
 have c7:=mul_nonneg hC3 (add_pos a0 b0).le
 have q1:∀i,qf X i≤1:=fun i=>by
  have:=(Finset.single_le_sum (f:=fun i=>qf X i^2) (fun i _=>sq_nonneg _) (Finset.mem_univ i)).trans (qf_sq hn).le
  exact(sq_le_one_iff₀ (qf_nonneg X i)).1 this
 have a1:a≤1/12:=(mul_le_mul (h1 (X j)) (q1 j) (qf_nonneg X j) (by norm_num)).trans (by norm_num)
 have b1:b≤1/12:=(mul_le_mul (h1 (X k)) (q1 k) (qf_nonneg X k) (by norm_num)).trans (by norm_num)
 have e1:0≤(C4-2)*(707/1000*(2*a+b)):=mul_nonneg (by linarith) (by positivity)
 have e2:0≤(C4-2)*(707/1000*(a+2*b)):=mul_nonneg (by linarith) (by positivity)
 exact⟨a+b,by positivity,by linarith,by linarith,by linarith,by linarith⟩
end
section
variable{P:Par} {T:Lift P} {G:Geo P.ε T.δ} {X0:Cf} (g:Good T G X0)
include g
theorem Good.gain {i j k:Fin 3} (hij:i≠j) (hik:i≠k) (hjk:j≠k) (hc5:T.δ/100*10^7+3*T.Cp*T.δ≤T.s0/10) (on:∃m k,Real.sqrt (d2 G.θ G.a m k (zc (X0 i)))=G.rad m (Hf P.L G.θ (X0 i)))
  (oj:∀m k,G.rad m (Hf P.L G.θ (X0 j))<Real.sqrt (d2 G.θ G.a m k (zc (X0 j)))) :
  1/2*(T.WA G (cpy X0 i j)+T.WA G (cpy X0 i k))≤T.WA G X0-T.s0/10*T.Q G X0∧T.HH G (cpy X0 i j)≤T.HH G X0∧T.HH G (cpy X0 i k)≤T.HH G X0:=by
 have d1:=T.d1; have d0:=G.δ0
 obtain⟨q1,q1',q2,q3,q4⟩:=T.pos
 have fs:3*(T.s0/10/(3*T.Cp))=T.s0/10/T.Cp:=by field_simp
 have ft:3*T.Cp*(T.δ+T.s0/10/(3*T.Cp))=3*T.Cp*T.δ+T.s0/10:=by field_simp
 have fp:0<T.s0/10/T.Cp:=by positivity
 obtain⟨i0,i1,i2,i3,-,-,i4,-⟩:=g.one i
 obtain⟨j0,j1,j2,j3,j4,j5,-,j6⟩:=g.one j
 obtain⟨k0,k1,k2,k3,k4,k5,-,-⟩:=g.one k
 obtain⟨i5,i6⟩:=i4 on
 have j7:=j6 oj
 have Qj:=QQ_cp (c4:=T.c4) (A:=P.L-P.L/4) (θ:=G.θ) (T.S G X0) (T.H G X0) i j
 have Qk:=QQ_cp (c4:=T.c4) (A:=P.L-P.L/4) (θ:=G.θ) (T.S G X0) (T.H G X0) i k
 have Dj:=fun l=>((g.copy i j).dd l).2
 have Dk:=fun l=>((g.copy i k).dd l).2
 have D:=fun l=>(g.dd l).2
 unfold Lift.Q at Dj Dk
 simp only[cpy_S,cpy_H] at Dj Dk
 have Dj':=fun l=>(Dj l).trans (mul_le_mul_of_nonneg_left Qj.2 (show(0:ℝ)≤10^7 by norm_num))
 have Dk':=fun l=>(Dk l).trans (mul_le_mul_of_nonneg_left Qk.2 (show(0:ℝ)≤10^7 by norm_num))
 obtain⟨t1,t2,t3,t4⟩:=triple_jump (b:=G.b) (A:=G.dis P.L (X0 j)) (B:=G.dis P.L (X0 k)) G.hb j4 k4 (by linarith)
 have eD:P.DD T.η T.c4 G.θ i (T.S G X0) (T.H G X0)=1/2*(P.Psi T.η T.c4 G.θ (cp (T.S G X0) i j) (cp (T.H G X0) i j)+P.Psi T.η T.c4 G.θ (cp (T.S G X0) i k) (cp (T.H G X0) i k))-P.Psi T.η T.c4 G.θ (T.S G X0) (T.H G X0):=by
  unfold Par.DD; congr 1
  obtain⟨j',k',e1,e2⟩:=Av_eq i (P.Psi T.η T.c4 G.θ) (T.S G X0) (T.H G X0)
  rw[e2]
  have:(j'=j∧k'=k)∨(j'=k∧k'=j):=by revert e1; revert hij hik hjk; clear * -; revert i j k j' k'; decide
  rcases this with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·rfl
  ·ring
 have Di:=D i; rw[eD] at Di
 have sH:T.HH G X0=hq G.b (G.dis P.L (X0 j)+G.dis P.L (X0 k)):=by unfold Lift.HH; rw[Fin.sum_univ_three,jump_perm hij hik hjk fun l=>G.dis P.L (X0 l),i6]; congr 1; ring
 have sHj:T.HH G (cpy X0 i j)=hq G.b (2*G.dis P.L (X0 j)+G.dis P.L (X0 k)):=by unfold Lift.HH; rw[Fin.sum_univ_three,jump_perm hij hik hjk fun l=>G.dis P.L (cpy X0 i j l),cpy_same,cpy_ne _ _ _ _ hij.symm,cpy_ne _ _ _ _ hik.symm]; congr 1; ring
 have sHk:T.HH G (cpy X0 i k)=hq G.b (G.dis P.L (X0 j)+2*G.dis P.L (X0 k)):=by unfold Lift.HH; rw[Fin.sum_univ_three,jump_perm hij hik hjk fun l=>G.dis P.L (cpy X0 i k l),cpy_same,cpy_ne _ _ _ _ hij.symm,cpy_ne _ _ _ _ hik.symm]; congr 1; ring
 have key:=lift_jump (C:=10^7) (s0:=T.s0) (C1:=T.C1) (Cn:=T.Cn) (Cp:=T.Cp) (s1:=T.δ/100) (s2:=T.δ+T.s0/10/(3*T.Cp)) (Q:=T.Q G X0) (Q1:=T.Q G (cpy X0 i j)) (Q2:=T.Q G (cpy X0 i k))
  (Ψ:=P.Psi T.η T.c4 G.θ (T.S G X0) (T.H G X0)) (Ψ1:=P.Psi T.η T.c4 G.θ (cp (T.S G X0) i j) (cp (T.H G X0) i j)) (Ψ2:=P.Psi T.η T.c4 G.θ (cp (T.S G X0) i k) (cp (T.H G X0) i k))
  (zi:=G.zet P.L (X0 i)) (u:=G.zet P.L (X0 j)) (v:=G.zet P.L (X0 k)) (H:=T.HH G X0) (H1:=T.HH G (cpy X0 i j)) (H2:=T.HH G (cpy X0 i k))
  (dj:=P.DD T.η T.c4 G.θ j (T.S G X0) (T.H G X0)) (dk:=P.DD T.η T.c4 G.θ k (T.S G X0) (T.H G X0))
  (e1:=P.DD T.η T.c4 G.θ i (cp (T.S G X0) i j) (cp (T.H G X0) i j)) (e2:=P.DD T.η T.c4 G.θ j (cp (T.S G X0) i j) (cp (T.H G X0) i j)) (e3:=P.DD T.η T.c4 G.θ k (cp (T.S G X0) i j) (cp (T.H G X0) i j))
  (f1:=P.DD T.η T.c4 G.θ i (cp (T.S G X0) i k) (cp (T.H G X0) i k)) (f2:=P.DD T.η T.c4 G.θ j (cp (T.S G X0) i k) (cp (T.H G X0) i k)) (f3:=P.DD T.η T.c4 G.θ k (cp (T.S G X0) i k) (cp (T.H G X0) i k))
  (P:=G.cor (X0 i)+G.cor (X0 j)+G.cor (X0 k)-T.s0/10/T.Cp) (P1:=G.cor (X0 j)+G.cor (X0 j)+G.cor (X0 k)) (P2:=G.cor (X0 k)+G.cor (X0 j)+G.cor (X0 k))
  (by norm_num) g.Q1 (by unfold Lift.Q; rw[cpy_S,cpy_H]; exact Qj) (by unfold Lift.Q; rw[cpy_S,cpy_H]; exact Qk) (by positivity) (by linarith) (by positivity) i5 ⟨j0,by linarith⟩ ⟨k0,by linarith⟩ Di (D j) (D k)
  ((Dj' i).trans (le_of_eq (by unfold Lift.Q; ring))) ((Dj' j).trans (le_of_eq (by unfold Lift.Q; ring))) ((Dj' k).trans (le_of_eq (by unfold Lift.Q; ring)))
  ((Dk' i).trans (le_of_eq (by unfold Lift.Q; ring))) ((Dk' j).trans (le_of_eq (by unfold Lift.Q; ring))) ((Dk' k).trans (le_of_eq (by unfold Lift.Q; ring)))
  (by linarith only[fs,(abs_le.1 i2).1,(abs_le.1 j2).1,(abs_le.1 k2).1]) (by linarith) (by linarith) (by rw[sHj]; exact t1) (by rw[sHk]; exact t2) (by rw[sH,sHj,sHk]; exact t3)
  (fun h1 h2=>by rw[sH,sHj,sHk]; exact t4 (by have:=j5 h1; have:=k5 h2; linarith)) (by rw[T.es0]; have:=T.a00; positivity) (by rw[T.es0]; have:=T.a01; linarith) (by rw[T.eC1]) (by rw[T.eCn])
  (by rw[T.eCp,T.es0,T.eC1]; have:=T.a00; positivity) (by rw[ft]; linarith)
 have form:∀Y:Cf,T.WA G Y=P.Psi T.η T.c4 G.θ (T.S G Y) (T.H G Y)+(G.zet P.L (Y i)*P.DD T.η T.c4 G.θ i (T.S G Y) (T.H G Y)+G.zet P.L (Y j)*P.DD T.η T.c4 G.θ j (T.S G Y) (T.H G Y)+G.zet P.L (Y k)*P.DD T.η T.c4 G.θ k (T.S G Y) (T.H G Y)) +
   T.s0*((G.zet P.L (Y i)+G.zet P.L (Y j)+G.zet P.L (Y k))*T.Q G Y)+T.C1*((G.zet P.L (Y i)*G.zet P.L (Y j)+G.zet P.L (Y i)*G.zet P.L (Y k)+G.zet P.L (Y j)*G.zet P.L (Y k))*T.Q G Y)+T.Cn*(T.HH G Y*T.Q G Y)+T.Cp*((G.cor (Y i)+G.cor (Y j)+G.cor (Y k))*T.Q G Y):=fun Y=>by
  clear * - hij hik hjk
  unfold Lift.WA Lf
  rcases six hij hik hjk with⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩<;>ring
 have ee:T.Cp*((G.cor (X0 i)+G.cor (X0 j)+G.cor (X0 k)-T.s0/10/T.Cp)*T.Q G X0)=T.Cp*((G.cor (X0 i)+G.cor (X0 j)+G.cor (X0 k))*T.Q G X0)-T.s0/10*T.Q G X0:=by field_simp
 rw[ee] at key
 refine⟨?_,?_,?_⟩
 rotate_left
 ·rw[sH,sHj]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)) G.hb.le
 ·rw[sH,sHk]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)) G.hb.le
 rw[form (cpy X0 i j),form (cpy X0 i k),form X0,cpy_S,cpy_H,cpy_S,cpy_H,cpy_same,cpy_same,cpy_ne _ _ _ _ hij.symm,cpy_ne _ _ _ _ hik.symm,cpy_ne _ _ _ _ hij.symm,cpy_ne _ _ _ _ hik.symm,eD]
 linarith
end
end FV
end
section
namespace FV
variable{ε δ:ℝ} {G:Geo ε δ} {L hs C0:ℝ} {k N q m:ℕ} {η T Mq κ2 κs d0 cp e g1 g2 C3 C4 CB cB K0:ℝ} {X:Cf} {i:Fin 3}
lemma nn_ct:Continuous nn:=by unfold nn; fun_prop
lemma nn_cc (X:Cf) (i:Fin 3):ContinuousAt (fun Y:Cf=>nn (Y i)) X:=(nn_ct.comp (continuous_apply i)).continuousAt
lemma Dd.low (S:Sml G L hs) (h:Dd G L hs (X i)):Hf L G.θ (X i)<L/(2*G.θ)+hs/2:=by
 by_contra hc; push Not at hc
 have:=Om_mid S hc; rw[h.O] at this; have:=G.ha; have:0<G.a^2:=by positivity
 linarith
lemma ff_cc (S:Sml G L hs) (h:Cl G L hs (X i)):ContinuousAt (fun Y:Cf=>G.ff L hs (Y i)) X:=by
 rcases h.or S with h | h
 ·obtain⟨g,l,a,-⟩:=ff_true S h; exact a.cd.continuousAt
 ·obtain⟨lam,w,l0,e,A,-⟩:=dil_at G h.z
  have:=S.hs1
  obtain⟨-,-,-,g,l,-,-,-,-,-,-,a,-⟩:=ff_dil S A (by rw[e]; linarith[h.low S]) (by rw[e]; exact h.O.ge)
  exact(HasGL.undil (F:=G.ff L hs) l0 a).cd.continuousAt
lemma ax_ev (W:Win G L hs C0 k) (h:In G L hs (X i)) (z:zc (X i)=0):∀ᶠ Y:Cf in nhds X,G.ze L hs C0 k (Y i)=0:=by
 have S:=W.toSml; have t:=G.hθ; have h1:=S.hs1
 have H:Hf L G.θ (X i)=L/G.θ:=by unfold Hf; rw[←zc_norm,z]; simp
 refine(Hf_ev (X:=X) (i:=i) (c:=L/(2*G.θ)+hs+2) t (by linarith[S.H0.2]) h.2 (by rw[H]; linarith[S.H0.2])).mono fun Y hY=>?_
 unfold Geo.ze Geo.zz; split_ifs
 ·rw[show pz (G.yy L hs C0 (Y i))=0 from max_eq_right (yy_far W.C1 h1 hY)]
  have:=W.k1; rw[zero_pow (by norm_num),mul_zero,zero_pow (by omega)]
 ·rfl
lemma Hf_cc {θ:ℝ} (t:0<θ) (z:zc (X i)≠0):ContinuousAt (fun Y:Cf=>Hf L θ (Y i)) X:=by obtain⟨g,a,-⟩:=Hf_GL (L:=L) t z; exact a.cd.continuousAt
lemma Sf_cc {θ:ℝ} (z:zc (X i)≠0):ContinuousAt (fun Y:Cf=>Sf θ (Y i)) X:=by unfold Sf; exact continuousAt_const.mul ((nq_ct.comp (continuous_apply i)).continuousAt.log (nq_pos z).ne')
lemma ze_cc (W:Win G L hs C0 k) (h:Cl G L hs (X i)):ContinuousAt (fun Y:Cf=>G.ze L hs C0 k (Y i)) X:=by
 have S:=W.toSml
 by_cases z:zc (X i)=0
 ·have hi:In G L hs (X i):=(h.or S).resolve_right fun d=>d.z z
  exact continuousAt_const.congr ((ax_ev W hi z).mono fun Y hY=>hY.symm)
 ·have e:(fun Y:Cf=>G.ze L hs C0 k (Y i))=fun Y=>(pz (G.ff L hs (Y i))^3*pz (G.yy L hs C0 (Y i))^3)^k:=by
   funext Y; unfold Geo.ze Geo.zz; split_ifs with c
   ·rw[show pz (G.ff L hs (Y i))=_ from max_eq_left c.le]
   ·rw[show pz (G.ff L hs (Y i))=0 from max_eq_right (not_lt.1 c)]
    have:=W.k1; rw[zero_pow (by norm_num),zero_mul,zero_pow (by omega)]
  rw[e]
  have y:ContinuousAt (fun Y:Cf=>G.yy L hs C0 (Y i)) X:=by
   have H:=Hf_cc (L:=L) G.hθ z
   unfold Geo.yy Yo sg ro
   refine ContinuousAt.sub (ContinuousAt.inv₀ (by fun_prop) (by positivity)) continuousAt_const
  exact(((pz_ct.continuousAt.comp (ff_cc S h)).pow 3).mul ((pz_ct.continuousAt.comp y).pow 3)).pow k
lemma bu_cc (F:Fo G L hs C0 k N q η T Mq κ2) (h:Cl G L hs (X i)):ContinuousAt (fun Y:Cf=>G.bu L hs N (Y i)) X:=by
 have S:=F.W.toSml
 have κ0:0≤κ2:=by refine le_trans ?_ F.h2; have:=F.M0; have:=F.η0; have:=G.Z_ge; positivity
 rcases h.or S with h | h
 ·exact(bu_true S h F.Nge κ0 F.hN).2.2.1.continuousAt
 ·obtain⟨lam,w,l0,e,A,-⟩:=dil_at G h.z
  have h1:=S.hs1; have b0:=bn_pos G N
  obtain⟨g,l,Y,a,-⟩:=(bb_RT (N:=N) (κ:=κ2) (by linarith) S.L0 S.L1 (by linarith[S.th,S.L1]) A (by rw[e]; linarith[h.low S]) (by rw[e]; exact h.O.ge) F.Nge κ0 F.hN).cmul b0.le
  exact(HasGL.undil (F:=G.bu L hs N) l0 a).cd.continuousAt
lemma Er_cc (n0:∀i,0<nn (X i)) (a b:Fin 3):ContinuousAt (fun Y:Cf=>Er q η (Y a) (Y b)) X:=by
 have x:=(nn_cc X a).log (n0 a).ne'; have y:=(nn_cc X b).log (n0 b).ne'
 unfold Er; fun_prop
lemma Cs_cc {θ:ℝ} (t:0<θ) {a b:Fin 3} (ha:zc (X a)≠0) (hb:zc (X b)≠0):ContinuousAt (fun Y:Cf=>Cs T (Sf θ) (Hf L θ) (Y a) (Y b)) X:=by
 have x:=Sf_cc (θ:=θ) ha; have y:=Sf_cc (θ:=θ) hb; have u:=Hf_cc (L:=L) t ha; have v:=Hf_cc (L:=L) t hb
 unfold Cs; fun_prop
lemma o1_cc (n0:∀i,0<nn (X i)) (a b c:Fin 3):ContinuousAt (fun Y:Cf=>o1 q η (Y a) (Y b) (Y c)) X:=by
 have x:=Er_cc (q:=q) (η:=η) n0 a b; have y:=Er_cc (q:=q) (η:=η) n0 a c
 have:=Er_pos (q:=q) (ε:=η) (X a) (X b); have:=Er_pos (q:=q) (ε:=η) (X a) (X c)
 unfold o1; exact ContinuousAt.inv₀ (by fun_prop) (by positivity)
lemma o2_cc {θ:ℝ} (t:0<θ) (n0:∀i,0<nn (X i)) {a b:Fin 3} (c:Fin 3) (ha:zc (X a)≠0) (hb:zc (X b)≠0):ContinuousAt (fun Y:Cf=>o2 q η T (Sf θ) (Hf L θ) (Y a) (Y b) (Y c)) X:=by
 have E:=Er_cc (q:=q) (η:=η) n0; have e:=fun a b=>Er_pos (q:=q) (ε:=η) (X a) (X b)
 have x1:=E a b; have x2:=E a c; have x3:=E b a; have x4:=E b c
 have y1:=Cs_cc (T:=T) (L:=L) t ha hb; have y2:=Cs_cc (T:=T) (L:=L) t hb ha
 have:=e a b; have:=e a c; have:=e b a; have:=e b c
 have:=Cs_pos (T:=T) (s:=Sf θ) (h:=Hf L θ) (X a) (X b); have:=Cs_pos (T:=T) (s:=Sf θ) (h:=Hf L θ) (X b) (X a)
 unfold o2; exact ContinuousAt.inv₀ (by fun_prop) (by positivity)
lemma o3_cc {θ:ℝ} (t:0<θ) (n0:∀i,0<nn (X i)) (z:∀i,zc (X i)≠0) (a b c:Fin 3):ContinuousAt (fun Y:Cf=>o3 q η T (Sf θ) (Hf L θ) (Y a) (Y b) (Y c)) X:=by
 have E:=Er_cc (q:=q) (η:=η) n0; have e:=fun a b=>Er_pos (q:=q) (ε:=η) (X a) (X b)
 have x1:=E a b; have x2:=E a c; have x3:=E b a; have x4:=E b c; have x5:=E c a; have x6:=E c b
 have C:=fun a b=>Cs_cc (T:=T) (L:=L) t (z a) (z b)
 have y1:=C a b; have y2:=C b a; have y3:=C a c; have y4:=C c a; have y5:=C b c; have y6:=C c b
 have:=e a b; have:=e a c; have:=e b a; have:=e b c; have:=e c a; have:=e c b
 have c':=fun a b=>Cs_pos (T:=T) (s:=Sf θ) (h:=Hf L θ) (X a) (X b)
 have:=c' a b; have:=c' b a; have:=c' a c; have:=c' c a; have:=c' b c; have:=c' c b
 unfold o3; exact ContinuousAt.inv₀ (by fun_prop) (by positivity)
lemma fam_cc (F:Fo G L hs C0 k N q η T Mq κ2) (h:∀i,Cl G L hs (X i)):ContinuousAt (fun Y:Cf=>fam G L hs C0 k N q η T (Y 0) (Y 1) (Y 2)) X:=by
 have S:=F.W.toSml; have t:=G.hθ
 have n0:=fun i=>(h i).nn0
 have Z:=fun i=>ze_cc F.W (h i); have B:=fun i=>bu_cc F (h i)
 have ax:∀i,zc (X i)=0→∀ᶠ Y:Cf in nhds X,G.ze L hs C0 k (Y i)=0:=fun i z=>ax_ev F.W (((h i).or S).resolve_right fun d=>d.z z) z
 have A:∀a b c,ContinuousAt (fun Y:Cf=>ta (G.ze L hs C0 k) (G.bu L hs N) (o1 q η) (Y a) (Y b) (Y c)) X:=fun a b c=>
  ((((Z a).pow 6).mul (B b)).mul (B c)).mul (o1_cc n0 a b c)
 have B2:∀a b c,ContinuousAt (fun Y:Cf=>tb (G.ze L hs C0 k) (G.bu L hs N) (o2 q η T (Sf G.θ) (Hf L G.θ)) (Y a) (Y b) (Y c)) X:=fun a b c=>by
  by_cases ha:zc (X a)=0
  ·exact continuousAt_const.congr ((ax a ha).mono fun Y hY=>by show(0:ℝ)=_; simp[tb,hY])
  by_cases hb:zc (X b)=0
  ·exact continuousAt_const.congr ((ax b hb).mono fun Y hY=>by show(0:ℝ)=_; simp[tb,hY])
  exact((((Z a).pow 3).mul ((Z b).pow 3)).mul (B c)).mul (o2_cc t n0 c ha hb)
 have C2:ContinuousAt (fun Y:Cf=>tc (G.ze L hs C0 k) (o3 q η T (Sf G.θ) (Hf L G.θ)) (Y 0) (Y 1) (Y 2)) X:=by
  by_cases z:∃i,zc (X i)=0
  ·obtain⟨i,hz⟩:=z
   refine(continuousAt_const (y:=(0:ℝ))).congr ((ax i hz).mono fun Y hY=>?_)
   fin_cases i<;>simp only[Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] at hY<;>simp[tc,hY]
  ·push Not at z
   exact((((Z 0).pow 2).mul ((Z 1).pow 2)).mul ((Z 2).pow 2)).mul (o3_cc t n0 z 0 1 2)
 unfold fam tt
 exact((((A 0 1 2).add (A 1 2 0)).add (A 2 0 1)).add (continuousAt_const.mul (((B2 0 1 2).add (B2 1 2 0)).add (B2 2 0 1)))).add (continuousAt_const.mul C2)
lemma su_cc (a:Fin 3→ℝ) (h:0<nn (X i)):ContinuousAt (fun Y:Cf=>su a (Y i)) X:=by
 unfold su dt
 have:ContinuousAt (fun Y:Cf=>Real.sqrt (nn (Y i))) X:=(nn_cc X i).sqrt
 have c:∀j:Fin 3,Continuous fun Y:Cf=>Y i j:=fun j=>by fun_prop
 refine ContinuousAt.mul (by fun_prop) (continuousAt_const.div this (Real.sqrt_pos.2 h).ne')
lemma ba_cc (ν:ℝ) (h:0<nn (X i)):ContinuousAt (fun Y:Cf=>ba ν (Y i)) X:=by
 have x:=su_cc (X:=X) a1 h; have y:=su_cc (X:=X) a2 h
 unfold ba be; fun_prop
lemma za_cc (ν t0:ℝ) (h:0<nn (X i)):ContinuousAt (fun Y:Cf=>za ν t0 m (Y i)) X:=by
 have x:ContinuousAt (fun Y:Cf=>tz (Y i)) X:=su_cc (X:=X) e2 h
 have p:=pz_ct.continuousAt.comp (x.sub_const t0)
 exact(((p.pow 3).mul continuousAt_const).pow m).mul (ba_cc ν h)
lemma fair_cc (ν t0:ℝ) (n0:∀i,0<nn (X i)):ContinuousAt (fun Y:Cf=>fair ν t0 m e (Y 0) (Y 1) (Y 2)) X:=by
 have n:=nn_cc X
 have i':∀i,ContinuousAt (fun Y:Cf=>(nn (Y i))⁻¹) X:=fun i=>(n i).inv₀ (n0 i).ne'
 have n1:=n 0; have n2:=n 1; have n3:=n 2; have i1:=i' 0; have i2:=i' 1; have i3:=i' 2
 have pc':Continuous pc:=by unfold pc; fun_prop
 have k1:∀a b c:Fin 3,ContinuousAt (fun Y:Cf=>h1 e (Y a) (Y b) (Y c)) X:=fun a b c=>by
  have:=i' a; have:=n a; have:=n b; have:=n c
  exact pc'.continuousAt.comp (f:=fun Y:Cf=>e*((nn (Y a))⁻¹*(nn (Y a)+nn (Y b)+nn (Y c)))) (by fun_prop)
 have k2:∀a b c:Fin 3,ContinuousAt (fun Y:Cf=>h2 e (Y a) (Y b) (Y c)) X:=fun a b c=>by
  have:=i' a; have:=i' b; have:=n a; have:=n b; have:=n c
  exact pc'.continuousAt.comp (f:=fun Y:Cf=>e/8*(((nn (Y a))⁻¹+(nn (Y b))⁻¹)*(nn (Y a)+nn (Y b)+nn (Y c)))) (by fun_prop)
 have k3:ContinuousAt (fun Y:Cf=>h3 e (Y 0) (Y 1) (Y 2)) X:=
  pc'.continuousAt.comp (f:=fun Y:Cf=>e/64*(((nn (Y 0))⁻¹+(nn (Y 1))⁻¹+(nn (Y 2))⁻¹)*(nn (Y 0)+nn (Y 1)+nn (Y 2)))) (by fun_prop)
 have Z:=fun i=>za_cc (m:=m) ν t0 (n0 i); have B:=fun i=>ba_cc ν (n0 i)
 have A:=fun a b c=>((((Z a).pow 6).mul (B b)).mul (B c)).mul (k1 a b c)
 have B2:=fun a b c=>((((Z a).pow 3).mul ((Z b).pow 3)).mul (B c)).mul (k2 a b c)
 have C2:=((((Z 0).pow 2).mul ((Z 1).pow 2)).mul ((Z 2).pow 2)).mul k3
 unfold fair tt
 exact((((A 0 1 2).add (A 1 2 0)).add (A 2 0 1)).add (continuousAt_const.mul (((B2 0 1 2).add (B2 1 2 0)).add (B2 2 0 1)))).add (continuousAt_const.mul C2)
lemma As_cc (t0:ℝ) (n0:∀i,0<nn (X i)):ContinuousAt (As t0) X:=by
 have n:=nn_cc X
 have R0:0<R2 X:=Finset.sum_pos (fun i _=>pow_pos (n0 i) 2) Finset.univ_nonempty
 have u:∀i,ContinuousAt (fun Y:Cf=>ua t0 (Y i)) X:=fun i=>pz_ct.continuousAt.comp ((su_cc (X:=X) e2 (n0 i)).sub_const t0)
 have r:ContinuousAt R2 X:=tendsto_finset_sum _ fun i _=>(n i).pow 2
 have s:ContinuousAt (fun Y:Cf=>∑i,nn (Y i)*ua t0 (Y i)^3) X:=tendsto_finset_sum _ fun i _=>(n i).mul ((u i).pow 3)
 exact s.mul (continuousAt_const.div r.sqrt (Real.sqrt_pos.2 R0).ne')
lemma hret_cc (R:Re G L hs C0 k N q m η T Mq κ2 d0 cp e g1 g2) (h:∀i,Cl G L hs (X i)):ContinuousAt (hret G L hs C0 k N q m η T cp e g1 g2) X:=by
 have n0:=fun i=>(h i).nn0
 exact((fam_cc R.F h).add (continuousAt_const.mul (fair_cc _ _ n0))).add (continuousAt_const.mul (As_cc _ n0))
lemma BB_cc (S:Sml G L hs) (h:∀i,Cl G L hs (X i)) (h':∃i,In G L hs (X i)):ContinuousAt (BB G L hs C3 C4) X:=by
 have n0:=fun i=>(h i).nn0
 have n:=nn_cc X
 have P0:=P4_pos n0
 have p:ContinuousAt P4 X:=tendsto_finset_sum _ fun i _=>(n i).pow 4
 have qc:∀i,ContinuousAt (fun Y=>qf Y i) X:=fun i=>((n i).pow 2).mul (continuousAt_const.div p.sqrt (Real.sqrt_pos.2 P0).ne')
 have D:∀i,ContinuousAt (Df (fun i Y=>G.ff L hs (Y i)) i) X:=fun i=>(ff_cc S (h i)).mul (qc i)
 have r0:0<rf (fun i Y=>G.ff L hs (Y i)) X:=by
  obtain⟨i,hi⟩:=h'
  refine Real.sqrt_pos.2 (Finset.sum_pos' (fun i _=>sq_nonneg _) ⟨i,Finset.mem_univ i,?_⟩)
  have:0<qf X i:=by unfold qf; have:=n0 i; positivity
  exact pow_pos (mul_pos hi.ff0 this) 2
 have r:ContinuousAt (rf (fun i Y=>G.ff L hs (Y i))) X:=ContinuousAt.sqrt (tendsto_finset_sum _ fun i _=>(D i).pow 2)
 have s:ContinuousAt (fun Y=>sm (fun i=>1/2*Real.log (nn (Y i))) (rf (fun i Y=>G.ff L hs (Y i)) Y)) X:=by
  unfold sm
  have a:ContinuousAt (fun Y=>∑i,Real.exp (1/2*Real.log (nn (Y i))/rf (fun i Y=>G.ff L hs (Y i)) Y)) X:=
   tendsto_finset_sum _ fun i _=>Real.continuous_exp.continuousAt.comp ((continuousAt_const.mul ((n i).log (n0 i).ne')).div r r0.ne')
  exact r.mul (a.log (sS_pos _ _).ne')
 exact(s.sub (continuousAt_const.mul r)).sub (continuousAt_const.mul (tendsto_finset_sum _ fun i _=>D i))
lemma Wt.cc (R:Wt G L hs C0 k N q m η T Mq κ2 d0 cp e g1 g2 C3 C4 CB cB K0 κs) (h:∀i,Cl G L hs (X i)) (h':∃i,In G L hs (X i)):ContinuousAt (W2 G L hs C0 k N q m η T cp e g1 g2 C3 C4 K0) X:=
 (BB_cc R.toRe.F.W.toSml h h').add (continuousAt_const.mul (continuousAt_const.sub (hret_cc R.toRe h)))
end FV
end
section
namespace FV
section
variable{ε δ:ℝ} {G:Geo ε δ} {L hs C0:ℝ} {k N q m:ℕ} {η T Mq κ2 κs d0 cp e g1 g2 C3 C4 CB cB K0:ℝ} {X:Cf} {i:Fin 3}
theorem Re.gain (R:Re G L hs C0 k N q m η T Mq κ2 d0 cp e g1 g2) {i j k':Fin 3} (hij:i≠j) (hik:i≠k') (hjk:j≠k') (hd:Dd G L hs (X i)) (n0:∀i,0<nn (X i)) :
  21/20*hret G L hs C0 k N q m η T cp e g1 g2 X≤1/2*(hret G L hs C0 k N q m η T cp e g1 g2 (cpy X i j)+hret G L hs C0 k N q m η T cp e g1 g2 (cpy X i k')):=by
 have S:=R.F.W.toSml
 have u0:=hd.ua0 S
 have pz0:pz (tz (X i)-tau G L hs)=0:=max_eq_right u0
 have E:∀x,Er q η x x≤1/2:=fun x=>by
  have a0:=G.ha; have m:=G.m0_pos; have η0:=R.F.η0
  have f:G.fm≤1/12:=by
   have h:=Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (show G.a^2/96≤G.a^2/48 by have:=sq_nonneg G.a; linarith) (show 0≤G.m0 by linarith))
   have e:G.cw*Real.exp (G.m0*(G.a^2/48))=1/12:=by unfold Geo.cw; have:=Real.exp_pos (G.m0*(G.a^2/48)); field_simp
   have:=mul_le_mul_of_nonneg_left h G.cw_pos.le; have:=G.cw_pos; unfold Geo.fm; linarith
  have e:Er q η x x=η^q:=by unfold Er; rw[sub_self,add_zero,←pow_exp η0]
  have:=pow_le_pow_of_le_one η0.le R.F.η1 R.F.q2; have:=R.ηd; have:=R.d0f
  rw[e]; linarith
 have a:=tt_gain' (X:=X) (soft_SF1 (soft_SF (q:=q) (ε:=η) (T:=T) (s:=Sf G.θ) (h:=Hf L G.θ) (ζ:=G.ze L hs C0 k) (β:=G.bu L hs N) (fun x=>ze_nonneg x) (fun x=>mul_nonneg (bn_pos G N).le (bb_nonneg _ _)) R.F.η0 R.F.η1) E) (A:=14) (by norm_num) (by norm_num) (by norm_num) hij hik hjk hd.ze0 (hd.bu1 S) n0
 have b:=tt_gain' (X:=X) (hard_SF1 (hard_SF (ζ:=za (cp/G.θ) (tau G L hs) m) (β:=ba (cp/G.θ)) (fun x=>za_nonneg x) (fun x=>ba_nonneg _ x) R.A.e0 (by have:=R.A.e1; linarith)) R.A.e0) (A:=16) (by norm_num) (by norm_num) (by norm_num) hij hik hjk
  (by have m1:=R.A.ν0.2; unfold za; rw[pz0,zero_pow (by norm_num),zero_mul,zero_pow (by rintro rfl; norm_num at m1),zero_mul]) (ba_le R.A.ν0.1.le (n0 i)).1 n0
 have c:=As_gain (t0:=tau G L hs) n0 hij hik hjk pz0
 have b':=mul_le_mul_of_nonneg_left b R.g10.le
 have c':=mul_le_mul_of_nonneg_left c R.g20.le
 unfold hret fam fair; linarith
lemma gain_num {B B1 B2 h h1 h2 s S K:ℝ} (b1:B1≤B+S*s) (b2:B2≤B+S*s) (b3:1/2*(B1+B2)≤B-s/5) (a:21/20*h≤1/2*(h1+h2)) (K0:0<K) (s0:0≤ s) (s1:s≤1/6)
  (S0:0≤S) (x0:0≤ h) (x1:h≤600) (y1:0≤ h1) (y2:0≤ h2) :
  ∃t,0≤ t∧t≤S+600*K∧B1+K*(601-h1)≤B+K*(601-h)+t∧B2+K*(601-h2)≤B+K*(601-h)+t ∧
   1/2*(B1+K*(601-h1)+(B2+K*(601-h2)))≤B+K*(601-h)-t/(20*(1+S)):=by
 have k1:=mul_le_mul_of_nonneg_left a K0.le
 have k2:=mul_nonneg K0.le x0; have k3:=mul_nonneg K0.le y1; have k4:=mul_nonneg K0.le y2
 have k5:=mul_le_mul_of_nonneg_left x1 K0.le
 have k6:=mul_nonneg S0 s0; have k7:=mul_le_mul_of_nonneg_left s1 S0
 refine⟨S*s+K*h,by linarith,by linarith,by linarith,by linarith,?_⟩
 have fin:(S*s+K*h)/(20*(1+S))≤ s/5+K*h/20:=by
  rw[div_le_iff₀ (by linarith)]
  have:=mul_nonneg S0 k2
  linarith
 linarith
lemma BB_gain (c3:2≤C3) (c4:20*(C3+2)≤C4) {i j k':Fin 3} (hij:i≠j) (hik:i≠k') (hjk:j≠k') (hd:Dd G L hs (X i)) (hj:In G L hs (X j)) (hk:In G L hs (X k'))
  (c:∀l,Cl G L hs (X l)) (cc:∀a l,Cl G L hs (cpy X i a l)) :
  ∃s,0≤ s∧s≤1/6∧BB G L hs C3 C4 (cpy X i j)≤BB G L hs C3 C4 X+(C3+C4)*s∧BB G L hs C3 C4 (cpy X i k')≤BB G L hs C3 C4 X+(C3+C4)*s ∧
   1/2*(BB G L hs C3 C4 (cpy X i j)+BB G L hs C3 C4 (cpy X i k'))≤BB G L hs C3 C4 X-s/5:=by
 have n0:=fun l=>(c l).nn0
 have f1:∀Y:Cf,(∀i,Cl G L hs (Y i))→ BB G L hs C3 C4 Y=Bs (fun i Y=>max (min (G.ff L hs (Y i)) (1/12)) 0) C3 C4 Y:=fun Y hY=>by
  have e:∀i,max (min (G.ff L hs (Y i)) (1/12)) 0=G.ff L hs (Y i):=fun i=>by obtain⟨p,q⟩:=ff_bd (hY i).1; rw[min_eq_left q,max_eq_left p]
  unfold BB Bs rf Df; simp only[e]
 have nm:∀l,In G L hs (X l)→ 0< max (min (G.ff L hs (X l)) (1/12)) 0:=fun l h=>lt_max_of_lt_left (lt_min h.ff0 (by norm_num))
 obtain⟨s,s0,s1,b1,b2,b3⟩:=Bs_gain (ψ:=fun x=>max (min (G.ff L hs x) (1/12)) 0) (C3:=C3) (C4:=C4) (fun x=>le_max_right _ _) (by linarith) c4 n0 hij hik hjk (fun x=>max_le (min_le_right _ _) (by norm_num))
  (by simp only[hd.ff0]; norm_num) (nm j hj) (nm k' hk)
 rw[f1 _ c,f1 _ (cc j),f1 _ (cc k')]
 exact⟨s,s0,s1,b1,b2,b3⟩
theorem Wt.gain (R:Wt G L hs C0 k N q m η T Mq κ2 d0 cp e g1 g2 C3 C4 CB cB K0 κs) {i j k':Fin 3} (hij:i≠j) (hik:i≠k') (hjk:j≠k') (hd:Dd G L hs (X i)) (hj:In G L hs (X j)) (hk:In G L hs (X k')) :
  ∃t,0≤ t∧t≤C3+C4+600*K0∧W2 G L hs C0 k N q m η T cp e g1 g2 C3 C4 K0 (cpy X i j)≤W2 G L hs C0 k N q m η T cp e g1 g2 C3 C4 K0 X+t ∧
   W2 G L hs C0 k N q m η T cp e g1 g2 C3 C4 K0 (cpy X i k')≤W2 G L hs C0 k N q m η T cp e g1 g2 C3 C4 K0 X+t ∧
   1/2*(W2 G L hs C0 k N q m η T cp e g1 g2 C3 C4 K0 (cpy X i j)+W2 G L hs C0 k N q m η T cp e g1 g2 C3 C4 K0 (cpy X i k'))≤W2 G L hs C0 k N q m η T cp e g1 g2 C3 C4 K0 X-t/(20*(1+C3+C4)):=by
 have c:∀l,Cl G L hs (X l):=fun l=>by
  have:l=i∨l=j∨l=k':=by clear * - hij hik hjk; revert i j k' l; decide
  rcases this with rfl | rfl | rfl
  ·exact hd.cl
  ·exact hj.cl
  ·exact hk.cl
 have cc:∀a l,Cl G L hs (cpy X i a l):=fun a l=>by obtain⟨b,e⟩:=cpy_val X i a l; rw[e]; exact c b
 have n0:=fun l=>(c l).nn0
 have a:=R.toRe.gain hij hik hjk hd n0
 obtain⟨h0,h1⟩:=hret_bd R.toRe c
 have h2:=(hret_bd R.toRe (cc j)).1; have h3:=(hret_bd R.toRe (cc k')).1
 have c3:=R.c3; have c4:=R.c4; have K00:=R.K00
 obtain⟨s,s0,s1,b1,b2,b3⟩:=BB_gain c3 c4 hij hik hjk hd hj hk c cc
 have G1:=gain_num b1 b2 b3 a K00 s0 s1 (by linarith) h0 h1 h2 h3
 rw[←add_assoc 1 C3 C4] at G1
 unfold W2; exact G1
end
variable{P:Par} {T:Lift P} {G:Geo P.ε T.δ} {hs C0:ℝ} {k N q m:ℕ} {η Tt Mq κ2 κs d0 cp e g1 g2 C3 C4 CB cB K0 w:ℝ} {X:Cf}
lemma ps_tan (t u:ℝ):ps u≤ ps t+ps1 t*(u-t):=by
 rcases lt_trichotomy u t with h | rfl | h
 ·have:=ps_conc.le_slope_of_hasDerivAt (Set.mem_univ u) (Set.mem_univ t) h (ps_d1 t)
  rw[slope_def_field,le_div_iff₀ (by linarith)] at this; linarith
 ·simp
 ·have:=ps_conc.slope_le_of_hasDerivAt (Set.mem_univ t) (Set.mem_univ u) h (ps_d1 t)
  rw[slope_def_field,div_le_iff₀ (by linarith)] at this; linarith
noncomputable def R1 (P:Par) (T:Lift P) (θ K0:ℝ):ℝ:=1+14/P.L+θ/P.L*(101/100*((4/T.c4+10^9)*(Vm P T θ K0/T.cQ)+Vm P T θ K0))
variable(J:Jn T G hs C0 k N q m η Tt Mq κ2 d0 cp e g1 g2 C3 C4 CB cB K0 κs w)
include J
lemma R1_pos:1≤R1 P T G.θ K0:=by
 have L0:=P.L0; have t:=G.hθ; have c:=T.cQ_pos; have:=Vm_pos (P:=P) (T:=T) (G:=G) J.K00; have:=T.c40
 unfold R1; have:0≤14/P.L:=by positivity
 have:0≤G.θ/P.L*(101/100*((4/T.c4+10^9)*(Vm P T G.θ K0/T.cQ)+Vm P T G.θ K0)):=by positivity
 linarith
lemma Jn.gain1 {i j k':Fin 3} (hij:i≠j) (hik:i≠k') (hjk:j≠k') (hd:Dd G P.L hs (X i)) (hj:In G P.L hs (X j)) (c:∀i,Cl G P.L hs (X i)) (gs:GS T G X)
  (h:W1 T G X<W2 G P.L hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 X+1) :
  W1 T G (cpy X i j)≤W1 T G X+R1 P T G.θ K0∧W1 T G (cpy X i k')≤W1 T G X+R1 P T G.θ K0∧1/2*(W1 T G (cpy X i j)+W1 T G (cpy X i k'))≤W1 T G X-G.θ/P.L*(T.s0/10):=by
 have g:=gs.good J.hs0 c
 have L0:=P.L0; have t:=G.hθ; have c4:=T.c40; have Cn:=T.pos.2.2.2.1; have cQ:=T.cQ_pos; have Q1:=g.Q1; have s0:=T.pos.1
 have F0:0<G.θ/P.L:=by positivity
 obtain⟨x1,-,-,x4⟩:=J.small g c ⟨j,hj⟩ gs h
 have cQ':T.cQ≤T.s0/26:=by unfold Lift.cQ; have:=min_le_right (min P.B (T.η*P.be)/2) T.s0; linarith
 obtain⟨a,h1,h2⟩:=g.gain hij hik hjk (by have:=J.hδ; linarith) ((wall J.hs0 P.L0 (g.z0 i) (g.hh i)).2.2.1 hd.O) ((wall J.hs0 P.L0 (g.z0 j) (g.hh j)).2.1 hj.1)
 have lo:=J.W1_lo g
 have n1:0≤G.θ/P.L*T.cQ*T.Q G X:=by positivity
 have n2:0≤G.θ/P.L*(T.Cn*(T.HH G X*T.Q G X)):=by have:=HH_nn g; positivity
 have up:∀l,T.HH G (cpy X i l)≤T.HH G X→ W1 T G (cpy X i l)≤W1 T G X+R1 P T G.θ K0:=fun l hl=>by
  have g':=g.copy i l
  have hi:=J.W1_hi g'
  have s:G.θ*Sf G.θ (cpy X i l 0)≤G.θ*Sf G.θ (X 0)+1:=by
   obtain⟨m,em⟩:=cpy_val X i l 0
   have:=mul_le_mul_of_nonneg_left (abs_le.1 (nq_log g m 0)).2 t.le
   rw[mul_one_div_cancel t.ne'] at this; rw[em]; linarith
  have q:T.Q G (cpy X i l)≤101/100*T.Q G X:=by unfold Lift.Q; rw[cpy_S,cpy_H]; exact(QQ_cp _ _ _ _).2
  have H':=HH_nn g'; have q1:=g'.Q1
  have b1:(4/T.c4+10^9)*T.Q G (cpy X i l)≤101/100*((4/T.c4+10^9)*(Vm P T G.θ K0/T.cQ)):=by
   have:=mul_le_mul_of_nonneg_left (q.trans (mul_le_mul_of_nonneg_left x1 (by norm_num))) (show 0≤4/T.c4+10^9 by positivity)
   linarith
  have b2:T.Cn*T.HH G (cpy X i l)*T.Q G (cpy X i l)≤101/100*Vm P T G.θ K0:=by
   have:=mul_le_mul (mul_le_mul_of_nonneg_left hl Cn.le) q (by linarith) (by have:=HH_nn g; positivity)
   linarith
  have b3:=mul_le_mul_of_nonneg_left (add_le_add b1 b2) F0.le
  unfold R1
  have e1:(14:ℝ)/P.L=7/P.L+7/P.L:=by ring
  linarith
 refine⟨up j h1,up k' h2,?_⟩
 have:=mul_le_mul_of_nonneg_left a F0.le
 have y:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Q1 (show 0≤T.s0/10 by positivity)) F0.le
 unfold W1; linarith
theorem Jn.gain:∃κ Mx:ℝ,0<κ∧κ≤1∧0<Mx∧∀(X:Cf) (i j k':Fin 3),i≠j→ i≠k'→ j≠k'→ Dd G P.L hs (X i)→ In G P.L hs (X j)→ In G P.L hs (X k') →
  ∃t,0≤ t∧t≤Mx∧WW T G hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 (cpy X i j)≤WW T G hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 X+t ∧
   WW T G hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 (cpy X i k')≤WW T G hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 X+t ∧
   1/2*(WW T G hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 (cpy X i j)+WW T G hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 (cpy X i k'))≤WW T G hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 X-κ*t:=by
 have L0:=P.L0; have th:=G.hθ; have s0:=T.pos.1; have c3:=J.c3; have c4:=J.c4; have K00:=J.K00
 have r1:=R1_pos J
 obtain⟨κa,hκa⟩:∃κa,κa=G.θ/P.L*(T.s0/10)/R1 P T G.θ K0:=⟨_,rfl⟩
 obtain⟨κb,hκb⟩:∃κb,κb=1/(20*(1+C3+C4)):=⟨_,rfl⟩
 have a0:0<κa:=by rw[hκa]; positivity
 have b0:0<κb:=by
  rw[hκb]; have:0<1+C3+C4:=by linarith
  positivity
 refine⟨min (min κa κb) 1,R1 P T G.θ K0+(C3+C4+600*K0),lt_min (lt_min a0 b0) one_pos,min_le_right _ _,by linarith,fun X i j k' hij hik hjk hd hj hk=>?_⟩
 have ka:min (min κa κb) 1≤κa:=(min_le_left _ _).trans (min_le_left _ _)
 have kb:min (min κa κb) 1≤κb:=(min_le_left _ _).trans (min_le_right _ _)
 set κ:=min (min κa κb) 1
 have c:∀l,Cl G P.L hs (X l):=fun l=>by
  have:l=i∨l=j∨l=k':=by clear * - hij hik hjk; revert i j k' l; decide
  rcases this with rfl | rfl | rfl
  ·exact hd.cl
  ·exact hj.cl
  ·exact hk.cl
 obtain⟨t2,t0,t1,y1,y2,y3⟩:=J.toWt.gain hij hik hjk hd hj hk
 rw[show t2/(20*(1+C3+C4))=κb*t2 by rw[hκb]; ring] at y3
 have y4:=mul_le_mul_of_nonneg_right kb t0
 by_cases gs:GS T G X
 ·unfold WW; rw[if_pos (gs.cpy i j),if_pos (gs.cpy i k'),if_pos gs]
  set a:=W1 T G X; set b:=W2 G P.L hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 X
  set a1:=W1 T G (cpy X i j); set b1:=W2 G P.L hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 (cpy X i j)
  set a2:=W1 T G (cpy X i k'); set b2:=W2 G P.L hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 (cpy X i k')
  set p:=ps1 (a-b) with hp
  have p0:=(ps1_bd (a-b)).1; have p1:=(ps1_bd (a-b)).2
  have u1:=ps_tan (a-b) (a1-b1); have u2:=ps_tan (a-b) (a2-b2)
  have q1:=mul_le_mul_of_nonneg_left y1 (sub_nonneg.2 p1); have q2:=mul_le_mul_of_nonneg_left y2 (sub_nonneg.2 p1); have q3:=mul_le_mul_of_nonneg_left y3 (sub_nonneg.2 p1)
  have q4:=mul_le_mul_of_nonneg_left y4 (sub_nonneg.2 p1)
  have fin:p*a1≤ p*(a+R1 P T G.θ K0)∧p*a2≤ p*(a+R1 P T G.θ K0)∧p*(1/2*(a1+a2))≤ p*(a-κ*R1 P T G.θ K0):=by
   rcases lt_or_ge a (b+1) with h | h
   ·obtain⟨z1,z2,z3⟩:=J.gain1 hij hik hjk hd hj c gs h
    have e:κa*R1 P T G.θ K0=G.θ/P.L*(T.s0/10):=by rw[hκa]; field_simp
    have:=mul_le_mul_of_nonneg_right ka (show 0≤R1 P T G.θ K0 by linarith)
    exact⟨mul_le_mul_of_nonneg_left z1 p0,mul_le_mul_of_nonneg_left z2 p0,mul_le_mul_of_nonneg_left (by linarith) p0⟩
   ·have:p=0:=(ps_hi (show 1≤ a-b by linarith)).2
    rw[this]; simp
  obtain⟨v1,v2,v3⟩:=fin
  have w1:=mul_nonneg p0 (show 0≤R1 P T G.θ K0 by linarith); have w2:=mul_nonneg (sub_nonneg.2 p1) t0
  refine⟨p*R1 P T G.θ K0+(1-p)*t2,by linarith,?_,?_,?_,?_⟩
  ·have:=mul_le_mul_of_nonneg_right p1 (show 0≤R1 P T G.θ K0 by linarith)
   have:=mul_le_mul_of_nonneg_right (show 1-p≤1 by linarith) t0
   linarith
  all_goals unfold smin; linarith
 ·have le:∀Y,WW T G hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 Y≤W2 G P.L hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 Y:=fun Y=>by
   unfold WW; split_ifs
   ·exact smin_le _ _
   ·exact le_rfl
  have x:=le (cpy X i j); have y:=le (cpy X i k')
  have e:WW T G hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 X=W2 G P.L hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 X:=by unfold WW; rw[if_neg gs]
  rw[e]
  exact⟨t2,t0,by linarith,by linarith,by linarith,by linarith⟩
end FV
end
section
namespace FV
variable{P:Par} {T:Lift P} {G:Geo P.ε T.δ} {hs C0:ℝ} {k N q m:ℕ} {η Tt Mq κ2 κs d0 cp e g1 g2 C3 C4 CB cB K0 w β r:ℝ} {X:Cf} {i:Fin 3}
structure Score (G:Geo ε δ) (L hs:ℝ) (V:Cf→ℝ) (β c c1 c2:ℝ):Prop where
 β0:0<β
 β1:β≤1
 c0:0<c
 c10:0<c1
 c20:0<c2
 pos:∀X,0<V X
 drift:∀X,(∀i,In G L hs (X i))→ N1 X≤1→∃g l,HasGL V X g l∧l≤-c
 jump:∀(X:Cf) (i j k:Fin 3),i≠j→ i≠k→ j≠k→ Dd G L hs (X i)→ In G L hs (X j)→ In G L hs (X k)→ 1/2*(V (cpy X i j)+V (cpy X i k))≤V X
 cont:∀(X:Cf) (i:Fin 3),Dd G L hs (X i)→(∀j,j≠i→ In G L hs (X j))→ ContinuousWithinAt V {Y | ∀i,In G L hs (Y i)} X
 low:∀X,(∀i,Cl G L hs (X i))→(∃i,In G L hs (X i))→ c1*Real.exp (β*(1/2*Real.log (N1 X)))≤V X
 up:∀X,(∀i,Cl G L hs (X i))→(∃i,In G L hs (X i))→ V X≤ c2*Real.exp (β*(1/2*Real.log (N1 X)))
variable(J:Jn T G hs C0 k N q m η Tt Mq κ2 d0 cp e g1 g2 C3 C4 CB cB K0 κs w)
include J
lemma Jn.lo (c:∀i,Cl G P.L hs (X i)) (c':∃i,In G P.L hs (X i)):1/2*Real.log (N1 X)-(3+7/P.L+C3+C4)≤(WW T G hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0) X:=by
 have h:=(J.W2_bd c c').1; have K00:=J.K00; have L0:=P.L0; have:0<7/P.L:=by positivity
 have c3:=J.c3; have c4:=J.c4
 unfold WW; split_ifs with gs
 ·have g:=gs.good J.hs0 c
  have a:=J.W1_lo g
  have t:=G.hθ; have cQ:=T.cQ_pos; have Q1:=g.Q1; have:=HH_nn g; have:=T.pos.2.2.2.1
  have x:0≤G.θ/P.L*T.cQ*T.Q G X:=by positivity
  have y:0≤G.θ/P.L*(T.Cn*(T.HH G X*T.Q G X)):=by positivity
  have s:=g.size.2.2.2.2
  exact smin_ge (by linarith) (by linarith)
 ·linarith
lemma Jn.hi (c:∀i,Cl G P.L hs (X i)) (c':∃i,In G P.L hs (X i)):(WW T G hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0) X≤1/2*Real.log (N1 X)+(1+601*K0):=by
 have h:=(J.W2_bd c c').2
 unfold WW; split_ifs
 ·have:=smin_le (W1 T G X) (W2 G P.L hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 X); linarith
 ·linarith
lemma Jn.cont (hd:Dd G P.L hs (X i)) (ho:∀j,j≠i→ In G P.L hs (X j)):ContinuousWithinAt (WW T G hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0) {Y | ∀i,In G P.L hs (Y i)} X:=by
 have c:∀l,Cl G P.L hs (X l):=fun l=>by
  by_cases h:l=i
  ·rw[h]; exact hd.cl
  ·exact(ho l h).cl
 obtain⟨j,hj⟩:∃j:Fin 3,j≠i:=exists_ne i
 have c':∃i,In G P.L hs (X i):=⟨j,ho j hj⟩
 have C:=J.toWt.cc c c'
 by_cases gs:GS T G X
 ·have g:=gs.good J.hs0 c
  have dp:0 <∑i,G.dis P.L (X i):=Finset.sum_pos' (fun i _=>(g.one i).2.2.2.2.1) ⟨j,Finset.mem_univ j,(g.one j).2.2.2.2.2.2.2 ((wall J.hs0 P.L0 (g.z0 j) (g.hh j)).2.1 (ho j hj).1)⟩
  obtain⟨gA,lA,hA,-⟩:=g.interior dp
  have a:ContinuousAt (W1 T G) X:=continuousAt_const.mul hA.cd.continuousAt
  have ct:Continuous ps:=continuous_iff_continuousAt.2 fun t=>(ps_d1 t).continuousAt
  have s:ContinuousAt (fun Y=>smin (W1 T G Y) (W2 G P.L hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0 Y)) X:=
   C.add (ct.continuousAt.comp (a.sub C))
  exact(s.congr (gs.ev.mono fun Y hY=>by unfold WW; rw[if_pos hY])).continuousWithinAt
 ·refine C.continuousWithinAt.congr_of_eventuallyEq ?_ (by unfold WW; rw[if_neg gs])
  exact(eventually_nhdsWithin_iff.2 ((J.out_ev c gs).mono fun Y hY hA=>hY (fun i=>(hA i).cl) ⟨0,hA 0⟩))
theorem Jn.score:∃V β c c1 c2,Score G P.L hs V β c c1 c2:=by
 have L0:=P.L0; have th:=G.hθ; have K00:=J.K00; have cB0:=J.cB0; have CB0:=cB0.trans_le J.cBB; have a0:=T.a00; have U0:=U_pos G; have c3:=J.c3; have c4:=J.c4
 obtain⟨κ,Mx,k0,k1,M0,gain⟩:=J.gain
 obtain⟨Γ,hΓ⟩:∃Γ,Γ=(G.θ/P.L)^2*GC T G (Vm P T G.θ K0/T.cQ) (Dm T G K0)^2:=⟨_,rfl⟩
 have Γ0:0≤Γ:=by rw[hΓ]; positivity
 have m0:0< min (1/10^6) (P.L/15000):=lt_min (by norm_num) (by positivity)
 obtain⟨β,β0,β1,h1,h2,h3,h4⟩:∃β,0<β∧β≤1∧8*(β/2)*CB≤ cB∧2*(β/2)*K0≤ min (1/10^6) (P.L/15000)/4∧β/2*Γ≤G.θ/P.L*(T.a0/4)∧β*Mx≤κ/10:=by
  have F0:0<G.θ/P.L*(T.a0/4):=by positivity
  refine⟨min (min 1 (cB/(4*CB))) (min (min (min (1/10^6) (P.L/15000)/4/K0) (G.θ/P.L*(T.a0/4)/(Γ+1))) (κ/10/Mx)),?_,?_,?_,?_,?_,?_⟩
  ·exact lt_min (lt_min one_pos (by positivity)) (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
  ·exact(min_le_left _ _).trans (min_le_left _ _)
  ·have:=(min_le_left (min 1 (cB/(4*CB))) (min (min (min (1/10^6) (P.L/15000)/4/K0) (G.θ/P.L*(T.a0/4)/(Γ+1))) (κ/10/Mx))).trans (min_le_right _ _)
   rw[le_div_iff₀ (by positivity)] at this; linarith
  ·have:=(min_le_right (min 1 (cB/(4*CB))) (min (min (min (1/10^6) (P.L/15000)/4/K0) (G.θ/P.L*(T.a0/4)/(Γ+1))) (κ/10/Mx))).trans ((min_le_left _ _).trans (min_le_left _ _))
   rw[le_div_iff₀ K00] at this; linarith
  ·have:=(min_le_right (min 1 (cB/(4*CB))) (min (min (min (1/10^6) (P.L/15000)/4/K0) (G.θ/P.L*(T.a0/4)/(Γ+1))) (κ/10/Mx))).trans ((min_le_left _ _).trans (min_le_right _ _))
   set b:=min (min 1 (cB/(4*CB))) (min (min (min (1/10^6) (P.L/15000)/4/K0) (G.θ/P.L*(T.a0/4)/(Γ+1))) (κ/10/Mx))
   have b0:0≤ b:=(lt_min (lt_min one_pos (by positivity)) (lt_min (lt_min (by positivity) (by positivity)) (by positivity))).le
   rw[le_div_iff₀ (by positivity)] at this
   have:=mul_nonneg b0 Γ0; linarith
  ·have:=(min_le_right (min 1 (cB/(4*CB))) (min (min (min (1/10^6) (P.L/15000)/4/K0) (G.θ/P.L*(T.a0/4)/(Γ+1))) (κ/10/Mx))).trans (min_le_right _ _)
   rwa [le_div_iff₀ M0] at this
 obtain⟨r,r0,r1,r2⟩:∃r,0<r∧r≤ cB/2*G.U∧r≤T.a0/(4*P.L*G.θ):=⟨min (cB/2*G.U) (T.a0/(4*P.L*G.θ)),lt_min (by positivity) (by positivity),min_le_left _ _,min_le_right _ _⟩
 have lo:∀X,(∀i,Cl G P.L hs (X i))→(∃i,In G P.L hs (X i))→ Real.exp (-(β*(3+7/P.L+C3+C4)))*Real.exp (β*(1/2*Real.log (N1 X)))≤Real.exp (β*(WW T G hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0) X):=fun X c c'=>by
  rw[←Real.exp_add]; refine Real.exp_le_exp.2 ?_
  have:=mul_le_mul_of_nonneg_left (J.lo c c') β0.le; linarith
 refine⟨fun X=>Real.exp (β*(WW T G hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0) X),β,β*r*Real.exp (-(β*(3+7/P.L+C3+C4))),Real.exp (-(β*(3+7/P.L+C3+C4))),Real.exp (β*(1+601*K0)),β0,β1,by positivity,by positivity,by positivity,fun X=>Real.exp_pos _,fun X c hN=>?_,fun X i j k' hij hik hjk hd hj hk=>?_,fun X i hd ho=>?_,lo,fun X c c'=>?_⟩
 ·obtain⟨g,l,a,h⟩:=J.drift c (b:=β/2) (by positivity) h1 h2 (by rw[mul_assoc,←hΓ]; exact h3) r1 r2 r0.le
  refine⟨_,_,(a.cmul β).exp,?_⟩
  have Np:=N1_pos fun i=>(c i).nn0
  have l1:=lo X (fun i=>(c i).cl) ⟨0,c 0⟩
  have l2:N1 X≤Real.exp (β*(1/2*Real.log (N1 X))):=by
   have n:=Real.log_nonpos Np.le hN
   calc
    N1 X=Real.exp (Real.log (N1 X)):=(Real.exp_log Np).symm
    _≤_:=Real.exp_le_exp.2 (by nlinarith)
  set E:=Real.exp (β*(WW T G hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0) X)
  have E0:0<E:=Real.exp_pos _
  rw[ip_ss]
  have k:β*l+1/2*(β^2*ip g g)≤-(β*(r/N1 X)):=by have:=mul_le_mul_of_nonneg_left h β0.le; linarith
  refine(mul_le_mul_of_nonneg_left k E0.le).trans ?_
  have s:Real.exp (-(β*(3+7/P.L+C3+C4)))*N1 X≤E:=(mul_le_mul_of_nonneg_left l2 (Real.exp_pos _).le).trans l1
  have s2:=mul_le_mul_of_nonneg_left s (show 0≤β*r/N1 X by positivity)
  have e1:β*r/N1 X*(Real.exp (-(β*(3+7/P.L+C3+C4)))*N1 X)=β*r*Real.exp (-(β*(3+7/P.L+C3+C4))):=by field_simp
  have e2:β*r/N1 X*E=E*(β*(r/N1 X)):=by ring
  rw[e1,e2] at s2; linarith
 ·obtain⟨t,t0,t1,a1,a2,a3⟩:=gain X i j k' hij hik hjk hd hj hk
  have b1:=mul_le_mul_of_nonneg_left a1 β0.le; have b2:=mul_le_mul_of_nonneg_left a2 β0.le; have b3:=mul_le_mul_of_nonneg_left a3 β0.le
  have b4:=mul_le_mul_of_nonneg_left t1 β0.le
  have eE:=exp_pair (x:=β*(WW T G hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0) (cpy X i j)-β*(WW T G hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0) X) (y:=β*(WW T G hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0) (cpy X i k')-β*(WW T G hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0) X) (τ:=β*t) (κ:=κ) k0 k1 (by positivity) (b4.trans h4) (by linarith) (by linarith) (by linarith)
  have E0:=Real.exp_pos (β*(WW T G hs C0 k N q m η Tt cp e g1 g2 C3 C4 K0) X)
  rw[Real.exp_sub,Real.exp_sub] at eE
  have:=mul_le_mul_of_nonneg_right eE E0.le
  refine le_trans (le_of_eq ?_) (this.trans (one_mul _).le)
  field_simp
 ·exact(Real.continuous_exp.continuousAt.comp_continuousWithinAt ((J.cont hd ho).const_mul β))
 ·show _≤_
  rw[←Real.exp_add]; refine Real.exp_le_exp.2 ?_
  have:=mul_le_mul_of_nonneg_left (J.hi c c') β0.le; linarith
end FV
end
section
namespace FV
lemma exists_lift' (P:Par):∃δ c4s cq Cn:ℝ,0<δ∧0<c4s∧δ≤1/10^14∧0<cq∧∀c4,0<c4→ c4≤ c4s→∃T:Lift P,T.δ=δ∧T.c4=c4∧T.cQ=cq∧T.Cn=Cn∧10^5*T.δ+3*T.Cp*T.δ≤T.cQ:=by
 obtain⟨η,a0,κs,c4s,e0,e1,a00,a01,k0,k1,c0,c1,h⟩:=P.psi
 obtain⟨cq,hcq⟩:∃cq,cq=min (min P.B (η*P.be)/2) (a0/100)/26:=⟨_,rfl⟩
 have B0:=P.B0; have be0:=P.be01.1
 have q0:0<cq:=by
  have q1:0< min P.B (η*P.be):=lt_min B0 (by positivity)
  have q2:0< min (min P.B (η*P.be)/2) (a0/100):=lt_min (by positivity) (by positivity)
  rw[hcq]; positivity
 have a2:0<a0/10^30:=by positivity
 have a3:0<cq/10^30:=by positivity
 obtain⟨δ,hδ⟩:∃δ,δ=min κs (min (a0/10^30) (cq/10^30)):=⟨_,rfl⟩
 have dp:0<δ:=by rw[hδ]; exact lt_min k0 (lt_min a2 a3)
 have dk:δ≤κs:=by rw[hδ]; exact min_le_left _ _
 have d0:δ≤ a0/10^30:=by rw[hδ]; exact(min_le_right _ _).trans (min_le_left _ _)
 have d2:δ≤ cq/10^30:=by rw[hδ]; exact(min_le_right _ _).trans (min_le_right _ _)
 refine⟨δ,c4s,cq,20*(6*10^7+1+13*10^7),dp,c0,dk.trans k1,q0,fun c4 h0 h1=>?_⟩
 have Cpb:(10^7:ℝ)^2+2*10^7+3*10^7*(a0/100)+22*10^7*(13*10^7)≤10^18:=by linarith
 have m1:=mul_le_mul_of_nonneg_right Cpb (show 0≤3*δ+6*δ*10^7 by positivity)
 have m2:=mul_le_mul_of_nonneg_right Cpb dp.le
 refine⟨⟨η,a0,c4,δ,a0/100,13*10^7,20*(6*10^7+1+13*10^7),(10^7)^2+2*10^7+3*10^7*(a0/100)+22*10^7*(13*10^7),e0,e1,a00,a01,h0,h1.trans c1,
  dk.trans k1,rfl,rfl,rfl,rfl,by linarith,by linarith,fun hk=>h h0 h1 (hk.trans dk)⟩,rfl,rfl,hcq.symm,rfl,?_⟩
 show 10^5*δ+3*((10^7)^2+2*10^7+3*10^7*(a0/100)+22*10^7*(13*10^7))*δ≤Lift.cQ _
 unfold Lift.cQ; simp only; rw[←hcq]; linarith
noncomputable def Geo.wM {ε δ:ℝ} (G:Geo ε δ) (M:ℕ) (h:G.M≤M):Geo ε δ:=
 have M0:(0:ℝ)<G.M:=by have:=G.MK; exact_mod_cast (by omega:0<G.M)
 have hM:(G.M:ℝ)≤M:=by exact_mod_cast h
 have M1:(0:ℝ)<M:=M0.trans_le hM
 have a0:=G.ha
 have t0:0<2*Real.pi/(G.a*M):=by positivity
 have tt:2*Real.pi/(G.a*M)≤G.θ:=by rw[div_le_iff₀ (by positivity),←G.hM]; have:=mul_le_mul_of_nonneg_left hM (show 0≤G.θ*G.a by have:=G.hθ; positivity); linarith
 {
  G with
  M:=M
  θ:=2*Real.pi/(G.a*M)
  MK:=G.MK.trans h
  hθ:=t0
  hM:=by field_simp
  w1:=le_trans (by have:=mul_le_mul_of_nonneg_right tt (show(0:ℝ)≤G.K*G.a by positivity); linarith) G.w1
  th1:=tt.trans G.th1
  th2:=le_trans (by have:=mul_le_mul_of_nonneg_right tt (show(0:ℝ)≤G.K^2*G.a by positivity); linarith) G.th2 }
lemma exp_neg_inv_le {y:ℝ} (hy:0<y) (n:ℕ):Real.exp (-(1/y))≤ n.factorial*y^n:=by
 have h:=Real.pow_div_factorial_le_exp (1/y) (by positivity) n
 rw[Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by positivity)]
 refine le_trans (le_of_eq ?_) h
 rw[div_pow,one_pow]; field_simp
lemma exists_geo {ε δ:ℝ} (e0:0<ε) (e1:ε≤1/10^14) (d0:0<δ) (d1:δ≤1/10^6):Nonempty (Geo ε δ):=by
 obtain⟨K,hK⟩:=exists_nat_ge (max 4 (10^6/δ))
 have K4:(4:ℝ)≤K:=(le_max_left _ _).trans hK
 have Kd:10^6≤δ*K:=by have:=(le_max_right _ _).trans hK; rwa [div_le_iff₀' d0] at this
 have K0:(0:ℝ)<K:=by linarith
 obtain⟨D,hD⟩:∃D,D=δ^2/400/2000^3/(72*64^4*K):=⟨_,rfl⟩
 have D0:0<D:=by rw[hD]; positivity
 obtain⟨a,a0,a1,a2,a3,a4⟩:∃a:ℝ,0<a∧a≤1/100∧a≤δ/(10^6*K^3)∧a≤1/(10^10*K)∧a≤D:=
  ⟨min (min (1/100) (δ/(10^6*K^3))) (min (1/(10^10*K)) D),by refine lt_min (lt_min ?_ ?_) (lt_min ?_ D0)<;>positivity,(min_le_left _ _).trans (min_le_left _ _),(min_le_left _ _).trans (min_le_right _ _),(min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩
 rw[le_div_iff₀ (by positivity)] at a2 a3
 have K1:(1:ℝ)≤K:=by linarith
 have k2:(K:ℝ)≤K^3:=le_self_pow₀ K1 (by norm_num)
 obtain⟨y,hy⟩:∃y,y=a^2/2000:=⟨_,rfl⟩
 have y0:0<y:=by rw[hy]; positivity
 have y1:y≤1:=by
  rw[hy]; have:a^2≤1:=pow_le_one₀ a0.le (by linarith)
  linarith
 obtain⟨b,hb⟩:∃b,b=δ*y^(5/4:ℝ)/20:=⟨_,rfl⟩
 have yr:0<y^(5/4:ℝ):=Real.rpow_pos_of_pos y0 _
 have b0:0<b:=by rw[hb]; positivity
 have b2:δ^2/400*y^3≤ b^2:=by
  have e:b^2=δ^2/400*(y^(5/4:ℝ))^2:=by rw[hb]; ring
  have r:y^3≤(y^(5/4:ℝ))^2:=by
   rw[←Real.rpow_natCast (y^(5/4:ℝ)),←Real.rpow_mul y0.le,←Real.rpow_natCast y]
   exact Real.rpow_le_rpow_of_exponent_ge y0 y1 (by norm_num)
  rw[e]; exact mul_le_mul_of_nonneg_left r (by positivity)
 obtain⟨M,hM⟩:=exists_nat_ge (max (6*(K:ℝ)+1) (max (2*Real.pi/(a*(δ/(10^8*K)))) (1:ℝ)))
 have M1:(6:ℝ)*K+1≤M:=(le_max_left _ _).trans hM
 have M0:(0:ℝ)<M:=by linarith
 obtain⟨θ,hθ⟩:∃θ,θ=2*Real.pi/(a*M):=⟨_,rfl⟩
 have t0:0<θ:=by rw[hθ]; positivity
 have t1:θ≤δ/(10^8*K):=by
  have:=((le_max_left _ _).trans (le_max_right _ _)).trans hM
  rw[div_le_iff₀ (by positivity)] at this
  rw[hθ,div_le_iff₀ (by positivity)]; linarith
 rw[le_div_iff₀ (by positivity)] at t1
 have Ka:K*a≤1/10^10:=by linarith
 have θK:θ*K≤δ/10^8:=by linarith
 have θ1:θ≤θ*K:=le_mul_of_one_le_right t0.le K1
 refine⟨⟨K,M,a,θ,δ/100,b,by exact_mod_cast K4,by exact_mod_cast M1,a0,t0,by rw[hθ]; field_simp,by positivity,le_rfl,b0,e0,e1,d1,?_,?_,?_,by linarith,?_,?_,?_,?_⟩⟩
 ·have:=mul_le_mul_of_nonneg_left k2 a0.le; linarith
 ·have:K^3*a^2≤K^3*a:=mul_le_mul_of_nonneg_left (pow_le_of_le_one a0.le (by linarith) (by norm_num)) (by positivity)
  linarith
 ·have h1:50/(K:ℝ)≤50*(δ/10^6):=by rw[div_le_iff₀ K0]; linarith
  have h2:θ*(K*a)≤δ/10^8:=by have:=mul_le_mul_of_nonneg_left (show a≤1 by linarith) (show 0≤θ*K by positivity); linarith
  have h3:θ*(K*a)≤θ*K*(1/100):=by have:=mul_le_mul_of_nonneg_left a1 (show 0≤θ*K by positivity); linarith
  linarith
 ·have h2:θ*(K^2*a)=(θ*K)*(K*a):=by ring
  have:=mul_le_mul θK Ka (by positivity) (by positivity)
  rw[h2]; linarith
 ·have:=exp_neg_inv_le (y:=48*a^2) (by positivity) 1
  simp only[Nat.factorial_one,Nat.cast_one,one_mul,pow_one] at this
  have x:=mul_le_mul_of_nonneg_left this (show 0≤300*(K*a) by positivity)
  have z:300*(K*a)*(48*a^2)=a*(300*48*(K*a)*a):=by ring
  have w:300*48*(K*a)*a≤1/10^5:=by have:=mul_le_mul Ka a1 a0.le (by norm_num); linarith
  have:=mul_le_mul_of_nonneg_left w a0.le
  linarith
 ·have:=exp_neg_inv_le (y:=64*a^2) (by positivity) 4
  have f4:((Nat.factorial 4:ℕ):ℝ)=24:=by norm_num[Nat.factorial]
  rw[f4] at this
  refine le_trans (mul_le_mul_of_nonneg_left this (by positivity)) (le_trans ?_ b2)
  have z:3*(K*a)*(24*(64*a^2)^4)=(72*64^4*K)*a^3*a^6:=by ring
  have z2:δ^2/400*y^3=(δ^2/400/2000^3)*a^6:=by rw[hy]; ring
  rw[z,z2]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have a3':a^3≤ a:=pow_le_of_le_one a0.le (by linarith) (by norm_num)
  have:=a3'.trans a4
  rw[hD,le_div_iff₀ (by positivity)] at this; linarith
 ·rw[hb,hy]; linarith
end FV
end
section
namespace FV
open Filter
def Lw (f:ℝ→ℝ) (b:ℝ):Prop:=∃c > 0,∃n:ℕ,∀x,1≤ x→ c*(x^n)⁻¹*Real.exp (-(b*x))≤ f x
lemma Lw.const {c:ℝ} (h:0<c):Lw (fun _=>c) 0:=⟨c,h,0,fun x _=>by simp⟩
lemma Lw.mono {f g:ℝ→ℝ} {b b':ℝ} (h:Lw f b) (hb:b≤ b') (hg:∀x,1≤ x→ f x≤ g x):Lw g b':=by
 obtain⟨c,c0,n,H⟩:=h
 refine⟨c,c0,n,fun x hx=>(le_trans ?_ (H x hx)).trans (hg x hx)⟩
 have x0:0<x:=by linarith
 refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
 have:=mul_le_mul_of_nonneg_right hb x0.le; linarith
lemma Lw.mul {f g:ℝ→ℝ} {b b':ℝ} (h:Lw f b) (h':Lw g b'):Lw (fun x=>f x*g x) (b+b'):=by
 obtain⟨c,c0,n,H⟩:=h; obtain⟨c',c0',n',H'⟩:=h'
 refine⟨c*c',by positivity,n+n',fun x hx=>?_⟩
 have x0:0<x:=by linarith
 refine le_trans (le_of_eq ?_) (mul_le_mul (H x hx) (H' x hx) (by positivity) (le_trans (by positivity) (H x hx)))
 rw[pow_add,mul_inv,show -((b+b')*x) = -(b*x) + -(b'*x) by ring,Real.exp_add]; ring
lemma Lw.pow {f:ℝ→ℝ} {b:ℝ} (h:Lw f b) (n:ℕ):Lw (fun x=>f x^n) (n*b):=by
 induction n with
 | zero=>simpa using Lw.const one_pos
 | succ n ih=>exact(ih.mul h).mono (by push_cast; linarith) fun x _=>by rw[pow_succ]
lemma Lw.min {f g:ℝ→ℝ} {b:ℝ} (h:Lw f b) (h':Lw g b):Lw (fun x=>min (f x) (g x)) b:=by
 obtain⟨c,c0,n,H⟩:=h; obtain⟨c',c0',n',H'⟩:=h'
 refine⟨Min.min c c',lt_min c0 c0',n+n',fun x hx=>?_⟩
 have x0:0<x:=by linarith
 have a1:(x^(n+n'))⁻¹≤(x^n)⁻¹:=inv_anti₀ (by positivity) (pow_le_pow_right₀ hx (by omega))
 have a2:(x^(n+n'))⁻¹≤(x^n')⁻¹:=inv_anti₀ (by positivity) (pow_le_pow_right₀ hx (by omega))
 refine le_min (le_trans ?_ (H x hx)) (le_trans ?_ (H' x hx))
 ·gcongr; exact min_le_left _ _
 ·gcongr; exact min_le_right _ _
lemma Lw.exp (b:ℝ):Lw (fun x=>Real.exp (-(b*x))) b:=⟨1,one_pos,0,fun x _=>by simp⟩
lemma Lw.inv:Lw (fun x=>x⁻¹) 0:=⟨1,one_pos,1,fun x _=>by simp⟩
lemma Lw.id:Lw (fun x=>x) 0:=(Lw.const one_pos).mono le_rfl fun _ h=>h
lemma ev_exp (C:ℝ) (n:ℕ) {a:ℝ} (ha:0<a):∀ᶠ x in atTop,C*x^n≤Real.exp (a*x):=by
 have h:=(Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.const_mul_atTop ha)
 have h2:=(h.const_mul (|C| / a^n)).eventually (ge_mem_nhds (show |C| / a^n*0<1 by norm_num))
 filter_upwards[h2,eventually_ge_atTop 0] with x hx x0
 simp only[Function.comp,id] at hx
 have e:|C| / a^n*((a*x)^n*Real.exp (-(a*x))) = |C| * x^n*Real.exp (-(a*x)):=by rw[mul_pow]; field_simp
 rw[e,Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)] at hx
 exact(mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans hx
lemma Lw.ev {f:ℝ→ℝ} {b E:ℝ} (h:Lw f b) (hE:b<E) (C:ℝ) (m:ℕ):∀ᶠ x in atTop,C*x^m≤Real.exp (E*x)*f x:=by
 obtain⟨c,c0,n,H⟩:=h
 filter_upwards[ev_exp (C/c) (m+n) (sub_pos.2 hE),eventually_ge_atTop 1] with x h1 h2
 have x0:0<x:=by linarith
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (H x h2) (Real.exp_pos _).le)
 have e:Real.exp (E*x)*(c*(x^n)⁻¹*Real.exp (-(b*x)))=c*(x^n)⁻¹*Real.exp ((E-b)*x):=by rw[show(E-b)*x=E*x + -(b*x) by ring,Real.exp_add]; ring
 rw[e]
 refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (by positivity))
 rw[pow_add]; field_simp
lemma sg_low (t:ℝ) (h:0≤ t):Real.exp (-t)/2≤ sg t:=by
 unfold sg; rw[Real.exp_neg,div_eq_mul_inv,←mul_inv]
 have:=Real.one_le_exp h; exact inv_anti₀ (by positivity) (by linarith)
lemma ce_Lw {w hs:ℝ} (w0:0<w) (h:0<hs):Lw (fun x=>ce (w*x) hs) w:=by
 refine((Lw.exp w).mul (Lw.const (c:=Real.exp (-(hs+1))/4) (by positivity))).mono (by linarith) fun x hx=>?_
 have:=sg_low (w*x+hs+1) (by positivity)
 unfold ce
 rw[show -(w*x+hs+1) = -(w*x) + -(hs+1) by ring,Real.exp_add] at this; linarith
lemma gA_Lw {cp hs:ℝ} (m:ℕ) (c0:0<cp) (h:0<hs):Lw (fun x=>gA (cp*x) (hs/4*x⁻¹) m) (16*cp):=by
 have a:=(((Lw.const (c:=hs/4) (by positivity)).mul Lw.inv).pow 3).mul (Lw.const (c:=1/8) (by norm_num))
 have e:=(Lw.exp cp).pow 2
 have b:=(((a.pow m).mul e).pow 6).mul (e.pow 2)
 have r:=(b.mul (Lw.const (c:=1/8) (by norm_num))).mul ((((Lw.const c0).mul Lw.id).pow 2).mul (Lw.const (c:=1/100) (by norm_num)))
 refine r.mono (le_of_eq (by push_cast; ring)) fun x _=>le_of_eq ?_
 unfold gA
 rw[show -(2*(cp*x)) = -(cp*x) + -(cp*x) by ring,Real.exp_add]; ring
end FV
end
section
namespace FV
open Filter
noncomputable def cFx (bn w hs κ2 d0:ℝ) (k:ℕ) (x:ℝ):ℝ:=zlo (w*x) hs k d0^6*bn^2/3*κ2
noncomputable def g1x (bn w hs κ2 d0:ℝ) (k:ℕ) (x:ℝ):ℝ:=min 1 (cFx bn w hs κ2 d0 k x*(1/6))
noncomputable def g2x (bn w hs κ2 d0 cp:ℝ) (k m:ℕ) (x:ℝ):ℝ:=min 1 (g1x bn w hs κ2 d0 k x*gA (cp*x) (hs/4*x⁻¹) m*(1/864))
noncomputable def grx (bn w hs κ2 d0 cp L:ℝ) (k m:ℕ) (x:ℝ):ℝ:=
 min (cFx bn w hs κ2 d0 k x*x^2/2) (min (g1x bn w hs κ2 d0 k x*gA (cp*x) (hs/4*x⁻¹) m/2) (g2x bn w hs κ2 d0 cp k m x*(L/5)*(hs/4*x⁻¹)^2))
section
variable{bn w hs κ2 d0 cp L:ℝ} {k m:ℕ} (b0:0<bn) (w0:0<w) (h0:0<hs) (k0:0<κ2) (d00:0<d0) (c0:0<cp) (L0:0<L)
include b0 w0 h0 k0 d00
lemma cFx_Lw:Lw (cFx bn w hs κ2 d0 k) (18*k*w):=by
 have a:=((((Lw.const (c:=d0^3) (by positivity)).mul ((ce_Lw w0 h0).pow 3)).pow k).pow 6).mul (Lw.const (c:=bn^2/3*κ2) (by positivity))
 refine a.mono (le_of_eq (by push_cast; ring)) fun x _=>le_of_eq ?_
 unfold cFx zlo; ring
lemma g1x_Lw:Lw (g1x bn w hs κ2 d0 k) (18*k*w):=
 ((Lw.const one_pos).mono (by positivity) fun _ _=>le_rfl).min (((cFx_Lw b0 w0 h0 k0 d00).mul (Lw.const (c:=1/6) (by norm_num))).mono (by linarith) fun _ _=>le_rfl)
include c0
lemma g2x_Lw:Lw (g2x bn w hs κ2 d0 cp k m) (18*k*w+16*cp):=
 ((Lw.const one_pos).mono (by positivity) fun _ _=>le_rfl).min ((((g1x_Lw b0 w0 h0 k0 d00).mul (gA_Lw m c0 h0)).mul (Lw.const (c:=1/864) (by norm_num))).mono (by linarith) fun _ _=>le_rfl)
include L0
lemma grx_Lw:Lw (grx bn w hs κ2 d0 cp L k m) (18*k*w+16*cp):=by
 refine Lw.min ?_ (Lw.min ?_ ?_)
 ·exact(((cFx_Lw (k:=k) b0 w0 h0 k0 d00).mul (Lw.id.pow 2)).mul (Lw.const (c:=1/2) (by norm_num))).mono (by push_cast; linarith) fun x _=>le_of_eq (by ring)
 ·exact(((g1x_Lw (k:=k) b0 w0 h0 k0 d00).mul (gA_Lw m c0 h0)).mul (Lw.const (c:=1/2) (by norm_num))).mono (by linarith) fun x _=>le_of_eq (by ring)
 ·exact(((g2x_Lw (k:=k) (m:=m) b0 w0 h0 k0 d00 c0).mul (Lw.const (c:=L/5) (by positivity))).mul (((Lw.const (c:=hs/4) (by positivity)).mul Lw.inv).pow 2)).mono (by push_cast; linarith) fun x _=>le_of_eq (by ring)
omit c0 L0
lemma cFx_small (hk:1≤ k) (h1:3≤ hs) {g:ℝ} (g0:0<g):∀ᶠ x in atTop,cFx bn w hs κ2 d0 k x≤ g:=by
 filter_upwards[ev_exp ((d0^3)^(k*6)*(bn^2/3*κ2)/g) 0 w0,eventually_ge_atTop (1/w)] with x h2 h3
 have hw:1≤ w*x:=by rwa [div_le_iff₀' w0] at h3
 have ce0:=ce_bd hw h1
 have c1:ce (w*x) hs≤Real.exp (-(w*x)):=by
  have a:=sg_le_exp (w*x+hs+1)
  have b:=Real.exp_le_exp.2 (show -(w*x+hs+1)≤-(w*x) by linarith)
  have:=Real.exp_pos (-(w*x))
  unfold ce; linarith
 have c2:ce (w*x) hs^(3*(k*6))≤Real.exp (-(w*x)):=(pow_le_of_le_one ce0.1.le (by linarith) (by omega)).trans c1
 have e:cFx bn w hs κ2 d0 k x=(d0^3)^(k*6)*(bn^2/3*κ2)*ce (w*x) hs^(3*(k*6)):=by unfold cFx zlo; rw[mul_pow,mul_pow]; ring
 rw[e]; refine(mul_le_mul_of_nonneg_left c2 (by positivity)).trans ?_
 rw[Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
 rw[pow_zero,mul_one,div_le_iff₀ g0] at h2; linarith
end
lemma ev_two {E b:ℝ} (h:E<b) (C:ℝ) (n:ℕ):∀ᶠ x in atTop,C*x^n*Real.exp (E*x)≤Real.exp (b*x):=by
 filter_upwards[ev_exp C n (sub_pos.2 h)] with x hx
 have:=mul_le_mul_of_nonneg_right hx (Real.exp_pos (E*x)).le
 rwa [←Real.exp_add,show(b-E)*x+E*x=b*x by ring] at this
lemma eta_x {ε δ:ℝ} (G:Geo ε δ) {η x:ℝ} {q:ℕ} (η0:0<η) (η1:η≤1/2) (hx:G.θ=x⁻¹) (hq:x≤ q) (q2:2≤ q):eta_t G q η 1≤(6*(η^2)⁻¹+24)*Real.exp (-(Real.log 2*x)):=by
 unfold eta_t; rw[hx,div_inv_eq_mul,one_mul]
 have a:η^(q-2)≤4*Real.exp (-(Real.log 2*x)):=by
  refine(pow_le_pow_left₀ η0.le η1 _).trans ?_
  have e:(1/2:ℝ)^(q-2)=4*(1/2)^q:=by
   obtain⟨r,rfl⟩:=Nat.exists_eq_add_of_le q2
   rw[show 2+r-2=r by omega,pow_add]; ring
  have e2:(1/2:ℝ)^q=Real.exp (-(Real.log 2*q)):=by rw[show -(Real.log 2*q)=(q:ℝ) * -(Real.log 2) by ring,Real.exp_nat_mul,Real.exp_neg,Real.exp_log two_pos,one_div]
  rw[e,e2]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
  have:=mul_le_mul_of_nonneg_left hq (Real.log_pos one_lt_two).le; linarith
 linarith
end FV
end
section
namespace FV
open Filter
lemma ScOK.monoC {C c φ0 C3 C4 CB CB' cB d0 U0:ℝ} (h:ScOK C c φ0 C3 C4 CB cB d0 U0) (hd:CB≤CB') (u:0≤U0):ScOK C c φ0 C3 C4 CB' cB d0 U0:=fun U hU X φ P=>by
 obtain⟨g,l,a,b,c,d⟩:=h U hU X φ P
 have:0≤U/N1 X:=div_nonneg (u.trans hU) (N1_pos P.n0).le
 exact⟨g,l,a,b.trans (mul_le_mul_of_nonneg_right hd this),c.trans (mul_le_mul_of_nonneg_right hd this),d⟩
set_option maxHeartbeats 4000000 in
theorem exists_score:∃(P:Par) (δ:ℝ) (G:Geo P.ε δ) (hs:ℝ),Sml G P.L hs∧∃V β c c1 c2,Score G P.L hs V β c c1 c2:=by
 obtain⟨P⟩:=exists_par
 obtain⟨δ,c4s,cq,Cn,δ0,c4s0,δ1,cq0,lift⟩:=exists_lift' P
 have L0:=P.L0; have L1:=P.L1
 obtain⟨G₀⟩:=exists_geo (ε:=P.ε) (δ:=δ) P.e0 (by have:=P.e1; have:=P.e2; linarith) δ0 (by linarith)
 have a0:=G₀.ha; have cz0:=G₀.cz_pos; have Z40:=G₀.Z_ge; have m00:=G₀.m0_pos; have fm0:=fm_pos G₀
 obtain⟨k,hk⟩:=exists_nat_ge (max 1 ((1/2*(G₀.CF/G₀.cz^2)+9+201*G₀.Z)*(50/6)))
 have k1:(1:ℝ)≤ k:=(le_max_left _ _).trans hk
 have kb:1/2*(G₀.CF/G₀.cz^2)+9+201*G₀.Z≤6*k/50:=by have:=(le_max_right _ _).trans hk; linarith
 have k1':1≤ k:=by exact_mod_cast k1
 obtain⟨e,he⟩:∃e,e=min (1/36) (P.L/1100):=⟨_,rfl⟩
 have e0:0<e:=by rw[he]; exact lt_min (by norm_num) (by positivity)
 have e1:e≤1/36:=by rw[he]; exact min_le_left _ _
 have e2:e≤P.L/1100:=by rw[he]; exact min_le_right _ _
 obtain⟨m,hm⟩:=exists_nat_ge (2400*(128/e)/3)
 obtain⟨c4,c40,c41,c42,c43⟩:∃c4,0<c4∧c4≤ c4s∧c4≤δ/10^10∧c4≤1:=⟨min c4s (min (δ/10^10) 1),lt_min c4s0 (lt_min (by positivity) one_pos),min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩
 obtain⟨T,rfl,hTc,hTq,hTn,hT⟩:=lift c4 c40 c41
 obtain⟨w,hw⟩:∃w,w=min (P.L/4) (c4*P.L^2/(300*k)):=⟨_,rfl⟩
 have w0:0<w:=by rw[hw]; exact lt_min (by positivity) (by positivity)
 have w1:w≤P.L/4:=by rw[hw]; exact min_le_left _ _
 have w2:18*k*w≤ c4*P.L^2*(18/300):=by
  have:w≤ c4*P.L^2/(300*k):=by rw[hw]; exact min_le_right _ _
  rw[le_div_iff₀ (by positivity)] at this; linarith
 obtain⟨cp,hcp⟩:∃cp,cp=c4*P.L^2/300:=⟨_,rfl⟩
 have LL:P.L^2≤1:=pow_le_one₀ L0.le (by linarith)
 have cL:c4*P.L^2≤ c4:=mul_le_of_le_one_right c40.le LL
 have cL0:0<c4*P.L^2:=by positivity
 have cp0:0<cp:=by rw[hcp]; positivity
 have cp1:cp≤1:=by rw[hcp]; linarith
 obtain⟨E1,hE1⟩:∃E1,E1=c4*fy (P.L-P.L/4) (P.L/2-w):=⟨_,rfl⟩
 obtain⟨E2,hE2⟩:∃E2,E2=c4*fy (P.L-P.L/4) (P.L/2-w/2):=⟨_,rfl⟩
 obtain⟨E,hE⟩:∃E,E=(E1+E2)/2:=⟨_,rfl⟩
 have E12:E1<E2:=by
  rw[hE1,hE2]; refine mul_lt_mul_of_pos_left ?_ c40
  unfold fy; have:0<w*(P.L/8):=by positivity
  have:=mul_self_nonneg w; linarith
 have E1l:c4*P.L^2*(5/32)≤E1:=by
  have:5/32*P.L^2≤ fy (P.L-P.L/4) (P.L/2-w):=by refine le_trans (le_of_eq ?_) (fy_mono (a:=P.L/4) (by linarith) (by linarith)); unfold fy; ring
  have:=mul_le_mul_of_nonneg_left this c40.le; rw[hE1]; linarith
 have E2u:E2≤ c4*P.L^2/4:=by
  have:fy (P.L-P.L/4) (P.L/2-w/2)≤P.L^2/4:=by refine(fy_mono (b:=P.L/2) (by linarith) (by linarith)).trans (le_of_eq ?_); unfold fy; ring
  have:=mul_le_mul_of_nonneg_left this c40.le; rw[hE2]; linarith
 have E10:0<E1:=by linarith
 have Ea:E1<E:=by linarith
 have Eb:E<E2:=by linarith
 have Ec:E<T.δ/10^9:=by linarith
 have Ed:E<Real.log 2:=by have:=Real.log_two_gt_d9; have:=T.d1; linarith
 have Ee:18*k*w+16*cp<E:=by rw[hcp]; linarith
 obtain⟨hs,hh⟩:∃hs,hs=max 3 (max (400*m/cp) (G₀.m0/12*(101/100)*(3/2*G₀.a^2)*(20/G₀.cz))):=⟨_,rfl⟩
 have hs3:3≤ hs:=by rw[hh]; exact le_max_left _ _
 have h0:0<hs:=by linarith
 have hs2:400*m≤ cp*hs:=by
  have:400*m/cp≤ hs:=by rw[hh]; exact(le_max_left _ _).trans (le_max_right _ _)
  rwa [div_le_iff₀' cp0] at this
 have hs1:G₀.m0/12*(101/100)*(3/2*G₀.a^2/hs)≤G₀.cz/20:=by
  have:G₀.m0/12*(101/100)*(3/2*G₀.a^2)*(20/G₀.cz)≤ hs:=by rw[hh]; exact(le_max_right _ _).trans (le_max_right _ _)
  rw[mul_div_assoc',div_le_iff₀ cz0] at this
  rw[mul_div_assoc',div_le_iff₀ h0]; linarith
 have CF0:0<G₀.CF:=by unfold Geo.CF; positivity
 have cw0:=G₀.cw_pos
 have c00:0<G₀.c0:=by unfold Geo.c0; exact mul_pos cw0 (by linarith)
 have rm0:=G₀.rmin_pos
 have c10:0< min G₀.c0 (G₀.c1 hs):=lt_min c00 (by unfold Geo.c1; positivity)
 have f00:0<G₀.f0:=by unfold Geo.f0; exact mul_pos cw0 (sub_pos.2 (Real.one_lt_exp_iff.2 (by positivity)))
 obtain⟨C3,C4,CB0,cB,d00,U0,C32,C4b,CB0p,cB0,d000,U01,sc0⟩:=scale_drift (C:=2*G₀.CF) (by positivity) c10 f00
 obtain⟨CB,hCB⟩:∃CB,CB=max CB0 cB:=⟨_,rfl⟩
 have cBB:cB≤CB:=by rw[hCB]; exact le_max_right _ _
 obtain⟨d0,hd⟩:∃d0,d0=min d00 (G₀.fm/3):=⟨_,rfl⟩
 have d0p:0<d0:=by rw[hd]; exact lt_min d000 (by positivity)
 have d0f:d0<G₀.fm/2:=by
  have:d0≤G₀.fm/3:=by rw[hd]; exact min_le_right _ _
  linarith
 have sc:ScOK (2*G₀.CF) (min G₀.c0 (G₀.c1 hs)) G₀.f0 C3 C4 CB cB d0 U0:=(ScOK.mono (d0':=d0) (show ScOK _ _ _ _ _ _ _ _ _ from sc0) (by rw[hd]; exact min_le_left _ _)).monoC (by rw[hCB]; exact le_max_left _ _) (by linarith)
 obtain⟨η,hη⟩:∃η,η=min (1/2) d0:=⟨_,rfl⟩
 have η0:0<η:=by rw[hη]; exact lt_min (by norm_num) d0p
 have η1:η≤1/2:=by rw[hη]; exact min_le_left _ _
 have η2:η^2≤12*d0:=by
  have:η≤ d0:=by rw[hη]; exact min_le_right _ _
  have:=pow_le_of_le_one η0.le (by linarith) (two_ne_zero); linarith
 obtain⟨κ2,hκ⟩:∃κ2,κ2=2*(6*(24*((4:ℝ)+1^2))+(36*k*G₀.Z+6*(24*((4:ℝ)+1^2)))*(2*(η^2)⁻¹)):=⟨_,rfl⟩
 have κ0:0<κ2:=by rw[hκ]; positivity
 obtain⟨N,hN⟩:=exists_nat_ge (max 1 ((6+κ2)/(G₀.rmin^2/(10*hs^2))))
 have N1':1≤N:=by exact_mod_cast (le_max_left _ _).trans hN
 have hN2:6+κ2≤N*(G₀.rmin^2/(10*hs^2)):=by have:=(le_max_right _ _).trans hN; rwa [div_le_iff₀ (by positivity)] at this
 have bn0:=bn_pos G₀ N
 have g0:0<gco G₀ k N κ2:=by unfold gco; positivity
 obtain⟨KL,hKL⟩:∃KL,KL=10^5*kl G₀ k 4 1:=⟨_,rfl⟩
 have KL0:0<KL:=by rw[hKL]; unfold kl; positivity
 obtain⟨R,R0,hR⟩:∃R,0≤R∧KL*Real.exp (-(1*R))≤ gco G₀ k N κ2/2:=by
  have h:=ev_exp (KL/(gco G₀ k N κ2/2)) 0 one_pos
  obtain⟨R,h1,h2⟩:=(h.and (eventually_ge_atTop 0)).exists
  refine⟨R,h2,?_⟩
  rw[Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  rw[pow_zero,mul_one,div_le_iff₀ (by positivity)] at h1; linarith
 obtain⟨CE,hCE⟩:∃CE,CE=4+7/P.L+601:=⟨_,rfl⟩
 obtain⟨Cg,hCg⟩:∃Cg,Cg=1/P.L*((4/T.c4+10^9+T.Cn*G₀.Hm)*(95*Real.exp (R/1000))):=⟨_,rfl⟩
 have Hm0:0<G₀.Hm:=by have:=G₀.oc_pos; have:=G₀.hb; unfold Geo.Hm; positivity
 have Cg0:0<Cg:=by
  have:=T.c40; have:0<T.Cn:=by rw[T.eCn,T.eC1]; norm_num
  rw[hCg]; positivity
 have ev:∀ᶠ x in atTop,
   ((12*hs/P.L≤ x∧100*hs/P.L≤ x)∧(1/w≤ x∧20/P.L≤ x)∧((2400*(128/e)+200*(3*m))/cp≤ x∧U0≤ x)∧(R*10^5/T.δ≤ x∧2≤ x)) ∧
   ((8*G₀.m0/G₀.cz*x^0≤Real.exp (P.L/4*x)∧8*G₀.m0/G₀.cz≤ x) ∧
   8*CB*x^2≤Real.exp (E*x)*grx (G₀.bn N) w hs κ2 d0 cp P.L k m x ∧
   4*(KL*(6*(η^2)⁻¹+24))/cB*x^0*Real.exp (E*x)≤Real.exp (Real.log 2*x)) ∧
   cFx (G₀.bn N) w hs κ2 d0 k x≤ gco G₀ k N κ2/2 ∧
   (P.L/cq*CE*x^1*Real.exp (E*x)≤Real.exp (E2*x)∧P.L/cq*CE*x^1*Real.exp (E*x)≤Real.exp (T.δ/10^9*x)) ∧
   (Cg+(7/P.L+3+C3+C4))*x^0*Real.exp (E1*x)≤Real.exp (E*x):=by
  refine((((eventually_ge_atTop _).and (eventually_ge_atTop _)).and (((eventually_ge_atTop _).and (eventually_ge_atTop _)).and (((eventually_ge_atTop _).and (eventually_ge_atTop _)).and ((eventually_ge_atTop _).and (eventually_ge_atTop _)))))).and ?_
  refine(((ev_exp _ 0 (by positivity)).and (eventually_ge_atTop _)).and (((grx_Lw bn0 w0 h0 κ0 d0p cp0 L0).ev Ee _ 2).and (ev_two Ed _ 0))).and ?_
  exact(cFx_small bn0 w0 h0 κ0 d0p k1' hs3 (by positivity)).and (((ev_two Eb _ 1).and (ev_two Ec _ 1)).and (ev_two Ea _ 0))
 have tm:Tendsto (fun M:ℕ=>G₀.a/(2*Real.pi)*(M:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
 obtain⟨M,⟨⟨⟨x1,x2⟩,⟨x3,x4⟩,⟨x5,x6⟩,x7,x8⟩,⟨⟨y1,y2⟩,y3,y4⟩,y5,⟨y6,y7⟩,y8⟩,hM⟩:=((tm.eventually ev).and (eventually_ge_atTop G₀.M)).exists
 clear tm ev lift
 obtain⟨G,hG⟩:∃G,G=G₀.wM M hM:=⟨_,rfl⟩
 obtain⟨x,hxd⟩:∃x,x=G₀.a/(2*Real.pi)*(M:ℝ):=⟨_,rfl⟩
 rw[←hxd] at x1 x2 x3 x4 x5 x6 x7 x8 y1 y2 y3 y4 y5 y6 y7 y8
 have xp:0<x:=by linarith
 have hx:G.θ=x⁻¹:=by rw[hG,hxd]; show 2*Real.pi/(G₀.a*M)=_; rw[mul_inv,inv_div,div_eq_mul_inv,div_eq_mul_inv,mul_inv]; ring
 have ea:G.a=G₀.a:=by rw[hG]; rfl
 have em:G.m0=G₀.m0:=by rw[hG]; rfl
 have eCF:G.CF=G₀.CF:=by rw[hG]; rfl
 have ec0:G.c0=G₀.c0:=by rw[hG]; rfl
 have ec1:G.c1 hs=G₀.c1 hs:=by rw[hG]; rfl
 have ef0:G.f0=G₀.f0:=by rw[hG]; rfl
 have eZ:G.Z=G₀.Z:=by rw[hG]; rfl
 have ecz:G.cz=G₀.cz:=by rw[hG]; rfl
 have efm:G.fm=G₀.fm:=by rw[hG]; rfl
 have erm:G.rmin=G₀.rmin:=by rw[hG]; rfl
 have ebn:G.bn N=G₀.bn N:=by rw[hG]; rfl
 have eHm:G.Hm=G₀.Hm:=by rw[hG]; rfl
 have egc:gco G k N κ2=gco G₀ k N κ2:=by unfold gco; rw[ecz,ebn]
 have ekl:kl G k 4 1=kl G₀ k 4 1:=by unfold kl; rw[eZ]
 have eU:G.U=x^2:=by unfold Geo.U; rw[hx]; simp
 have dv:∀y,y/G.θ=y*x:=fun y=>by rw[hx,div_inv_eq_mul]
 have ecF:cF G hs (w/G.θ) k N κ2 d0=cFx (G₀.bn N) w hs κ2 d0 k x:=by unfold cF cFx; rw[dv,ebn]
 have egA:gAi G cp hs m=gA (cp*x) (hs/4*x⁻¹) m:=by unfold gAi; rw[dv,hx]; congr 1; ring
 have S:Sml G P.L hs:=⟨L0,L1,hs3,by
  rw[hx]; rw[div_le_iff₀ L0] at x1; rw[inv_mul_le_iff₀ xp]; linarith⟩
 have W:Win G P.L hs (w/G.θ) k:=by
  refine⟨S,?_,?_,k1',by rw[eCF,ecz,eZ]; exact kb,?_⟩
  ·rw[dv]; rwa [div_le_iff₀' w0] at x3
  ·unfold Geo.H1; rw[←div_div,dv,dv]; rw[div_le_iff₀ L0] at x4
   have:=mul_le_mul_of_nonneg_right w1 xp.le; linarith
  ·have h1:Real.exp (-G.H1 P.L (w/G.θ))≤G₀.cz/(8*G₀.m0):=by
    have h2:P.L/4*x≤G.H1 P.L (w/G.θ):=by unfold Geo.H1; rw[←div_div,dv,dv]; have:=mul_le_mul_of_nonneg_right w1 xp.le; linarith
    refine(Real.exp_le_exp.2 (neg_le_neg h2)).trans ?_
    rw[Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by positivity),inv_div]; linarith
   have h3:G.θ≤G₀.cz/(8*G₀.m0):=by rw[hx,inv_le_comm₀ xp (by positivity),inv_div]; exact y2
   rw[em,ea,ecz]
   have h4:=mul_le_mul_of_nonneg_left (add_le_add h1 h3) (show 0≤G₀.m0/12*(101/100)*2 by positivity)
   have h5:G₀.m0/12*(101/100)*2*(G₀.cz/(8*G₀.m0)+G₀.cz/(8*G₀.m0))=G₀.cz*(101/2400):=by field_simp; ring
   rw[h5] at h4; linarith
 obtain⟨q,hq⟩:∃q:ℕ,q = ⌈x⌉₊:=⟨_,rfl⟩
 have q1:x≤ q:=by rw[hq]; exact Nat.le_ceil x
 have q3:(q:ℝ)≤ x+1:=by rw[hq]; exact(Nat.ceil_lt_add_one xp.le).le
 have q2:2≤ q:=by exact_mod_cast x8.trans q1
 have F:Fo G P.L hs (w/G.θ) k N q η 1 4 κ2:=by
  refine⟨W,N1',by rw[erm]; exact hN2,η0,by linarith,q2,le_rfl,by norm_num,?_,?_,by rw[eZ,hκ]⟩
  ·rw[eU]; have:=pow_le_pow_left₀ (by linarith) (q3.trans (by linarith:x+1≤2*x)) 2; linarith
  ·rw[eZ]; have:=mul_le_mul k1 Z40 (by norm_num) (by linarith); linarith
 have cF0:0<cFx (G₀.bn N) w hs κ2 d0 k x:=by
  have:0<ce (w*x) hs:=by unfold ce; have:=sg_pos (w*x+hs+1); linarith
  unfold cFx zlo; positivity
 have gA0:0<gA (cp*x) (hs/4*x⁻¹) m:=by unfold gA; positivity
 obtain⟨g1,hg1⟩:∃g1,g1=g1x (G₀.bn N) w hs κ2 d0 k x:=⟨_,rfl⟩
 obtain⟨g2,hg2⟩:∃g2,g2=g2x (G₀.bn N) w hs κ2 d0 cp k m x:=⟨_,rfl⟩
 have g10:0<g1:=by rw[hg1]; exact lt_min one_pos (by positivity)
 have g11:g1≤1:=by rw[hg1]; exact min_le_left _ _
 have g12:6*g1≤ cFx (G₀.bn N) w hs κ2 d0 k x:=by
  have:g1≤ cFx (G₀.bn N) w hs κ2 d0 k x*(1/6):=by rw[hg1]; exact min_le_right _ _
  linarith
 have g20:0<g2:=by rw[hg2]; refine lt_min one_pos ?_; rw[←hg1]; positivity
 have g21:g2≤1:=by rw[hg2]; exact min_le_left _ _
 have g22:864*g2≤ g1*gA (cp*x) (hs/4*x⁻¹) m:=by
  have:g2≤ g1*gA (cp*x) (hs/4*x⁻¹) m*(1/864):=by rw[hg2,hg1]; exact min_le_right _ _
  linarith
 obtain⟨t1,t2⟩:=tau_bd S
 have Re1:Re G P.L hs (w/G.θ) k N q m η 1 4 κ2 d0 cp e g1 g2:=by
  refine⟨F,⟨e0,e1,by linarith,by linarith,by linarith,?_⟩,cp0,cp1,hs2,?_,e2,d0p,by rw[efm]; exact d0f,η2,g10,g11,by rw[ecF]; exact g12,g20,g21,by rw[egA]; exact g22⟩
  ·rw[dv]; rwa [div_le_iff₀' cp0] at x5
  ·rw[hx,inv_mul_le_iff₀ xp]; rw[div_le_iff₀ L0] at x2; linarith
 have K1:1≤Real.exp (E*x):=Real.one_le_exp (by
  have:0<E:=by linarith
  positivity)
 have K0:0<Real.exp (E*x):=Real.exp_pos _
 have Wt1:Wt G P.L hs (w/G.θ) k N q m η 1 4 κ2 d0 cp e g1 g2 C3 C4 CB cB (Real.exp (E*x)) (R*G.θ):=by
  refine⟨Re1,⟨U0,?_,by rw[eCF,ec0,ec1,ef0]; exact sc⟩,C32,C4b,cB0,cBB,K0,?_,?_,?_⟩
  ·rw[eU]; have:=le_self_pow₀ (show 1≤ x by linarith) (two_ne_zero); linarith
  ·rw[eU]
   have:gr G P.L hs (w/G.θ) k N m κ2 d0 cp g1 g2=grx (G₀.bn N) w hs κ2 d0 cp P.L k m x:=by unfold gr grx; rw[ecF,egA,eU,←hg1,←hg2,hx,show x⁻¹*hs/4=hs/4*x⁻¹ by ring]
   rw[this]; exact y3
  ·have h:=eta_x G η0 η1 hx q1 q2
   unfold err; rw[ekl,←hKL,eU]
   have K2:=mul_le_mul_of_nonneg_left h (show 0≤4*(Real.exp (E*x)*(KL*x^2)) by positivity)
   refine le_trans (le_of_eq (by ring)) (K2.trans ?_)
   rw[Real.exp_neg]
   rw[pow_zero,mul_one,div_mul_eq_mul_div,div_le_iff₀ cB0] at y4
   have:=mul_le_mul_of_nonneg_right y4 (show 0≤ x^2*(Real.exp (Real.log 2*x))⁻¹ by positivity)
   refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq ?_))
   field_simp
  ·rw[ecF,egc,ekl,←hKL,mul_div_assoc,div_self G.hθ.ne',mul_one]; linarith
 have K7:4+7/P.L+601*Real.exp (E*x)≤CE*Real.exp (E*x):=by have:=mul_le_mul_of_nonneg_left K1 (show 0≤4+7/P.L by positivity); rw[hCE]; linarith
 have big:∀b,P.L/cq*CE*x^1*Real.exp (E*x)≤Real.exp (b*x)→ 4+7/P.L+601*Real.exp (E*x)≤G.θ/P.L*T.cQ*Real.exp (b*x):=fun b hb=>by
  refine K7.trans ?_
  rw[hTq,hx]
  have:=mul_le_mul_of_nonneg_left hb (show 0≤ x⁻¹/P.L*cq by positivity)
  refine le_trans (le_of_eq ?_) this
  field_simp
 have J:Jn T G hs (w/G.θ) k N q m η 1 4 κ2 d0 cp e g1 g2 C3 C4 CB cB (Real.exp (E*x)) (R*G.θ) w:=by
  refine⟨Wt1,rfl,w0,w1,by have:=G.hθ; positivity,?_,hT,?_,?_,?_⟩
  ·rw[hx,←div_eq_mul_inv,div_le_iff₀ xp]; rw[div_le_iff₀ δ0] at x7; linarith
  ·rw[dv,hTc,←hE2]; exact big _ y6
  ·have:T.δ/(10^9*G.θ)=T.δ/10^9*x:=by rw[←div_div,dv]
   rw[this]; exact big _ y7
  ·have e5:Qg T G w (R*G.θ)=95*Real.exp (R/1000)*Real.exp (E1*x):=by
    unfold Qg; rw[dv,hTc,←hE1,mul_div_assoc,div_self G.hθ.ne',mul_one,Real.exp_add]; ring
   rw[e5,eHm]
   have E1x:1≤Real.exp (E1*x):=Real.one_le_exp (by positivity)
   have e6:G.θ/P.L*((4/T.c4+10^9+T.Cn*G₀.Hm)*(95*Real.exp (R/1000)*Real.exp (E1*x)))=G.θ*(Cg*Real.exp (E1*x)):=by rw[hCg]; ring
   have t1:G.θ≤1:=by rw[hx]; exact inv_le_one_of_one_le₀ (by linarith)
   have e7:=mul_le_mul_of_nonneg_right t1 (show 0≤Cg*Real.exp (E1*x) by positivity)
   have e8:=mul_le_mul_of_nonneg_left E1x (show 0≤7/P.L+3+C3+C4 by
    have:0<7/P.L:=by positivity
    linarith)
   rw[e6]; rw[pow_zero,mul_one] at y8; linarith
 exact⟨P,T.δ,G,hs,S,J.score⟩
end FV
end
section
namespace FV
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open Burdzy (Pth ν pre_ν measurable_ev)
noncomputable def D2 (f:Cf→ℝ) (X:Cf):Cf →L[ℝ] Cf →L[ℝ] ℝ:=fderiv ℝ (fderiv ℝ f) X
noncomputable def Ge (f:Cf→ℝ) (X:Cf):ℝ:=1/2 *∑p,D2 f X (eb p) (eb p)
lemma HasGL.ge {f:Cf→ℝ} {X g l} (h:HasGL f X g l):Ge f X=l:=by
 rw[←h.lp]; unfold Ge D2; congr 1; refine Finset.sum_congr rfl fun p _=>?_
 have d:DifferentiableAt ℝ (fderiv ℝ f) X:=(h.cd.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
 rw[fderiv_clm_apply d (differentiableAt_const _)]; simp
lemma line_d (f:Cf→ℝ) (hf:ContDiff ℝ 2 f) (X u:Cf) (t:ℝ):HasDerivAt (fun t:ℝ=>f (X+t•u)) (fderiv ℝ f (X+t•u) u) t:=by
 have h:HasDerivAt (fun t:ℝ=>X+t•u) u t:=by simpa using((hasDerivAt_id t).smul_const u).const_add X
 exact((hf.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t h
lemma line_dd (f:Cf→ℝ) (hf:ContDiff ℝ 2 f) (X u:Cf) (t:ℝ):HasDerivAt (fun t:ℝ=>fderiv ℝ f (X+t•u) u) (D2 f (X+t•u) u u) t:=by
 have h:HasDerivAt (fun t:ℝ=>X+t•u) u t:=by simpa using((hasDerivAt_id t).smul_const u).const_add X
 have d:=(((hf.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num)) (X+t•u)).hasFDerivAt.comp_hasDerivAt t h
 exact((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt (x:=fderiv ℝ f (X+t•u))).comp_hasDerivAt t d
lemma two_int {φ φ' φ'':ℝ→ℝ} {c:ℝ} (h1:∀t,HasDerivAt φ (φ' t) t) (h2:∀t,HasDerivAt φ' (φ'' t) t) (h:∀t,0≤ t→ t≤1→φ'' t≤ c):φ 1≤φ 0+φ' 0+c/2:=by
 have s1:∀t∈Icc (0:ℝ) 1,φ' t≤φ' 0+c*t:=by
  refine image_le_of_deriv_right_le_deriv_boundary (f':=φ'') (B':=fun _=>c) (fun t _=>(h2 t).continuousAt.continuousWithinAt) (fun t _=>(h2 t).hasDerivWithinAt) (by simp) (by fun_prop) (fun t _=>?_) fun t ht=>h t ht.1 ht.2.le
  exact(((hasDerivAt_id t).const_mul c).const_add _).hasDerivWithinAt.congr_deriv (by simp)
 have s2:∀t∈Icc (0:ℝ) 1,φ t≤φ 0+(φ' 0*t+c/2*t^2):=by
  refine image_le_of_deriv_right_le_deriv_boundary (f':=φ') (B':=fun t=>φ' 0+c*t) (fun t _=>(h1 t).continuousAt.continuousWithinAt) (fun t _=>(h1 t).hasDerivWithinAt) (by simp) (by fun_prop) (fun t _=>?_) fun t ht=>s1 t ⟨ht.1,ht.2.le⟩
  have:=(((hasDerivAt_id t).const_mul (φ' 0)).add ((hasDerivAt_pow 2 t).const_mul (c/2))).const_add (φ 0)
  exact this.hasDerivWithinAt.congr_deriv (by simp; ring)
 have:=s2 1 ⟨zero_le_one,le_rfl⟩; linarith
noncomputable def sz (u:Cf):ℝ:=∑p:Fin 3×Fin 3,(u p.1 p.2)^2
lemma sz_nn (u:Cf):0≤ sz u:=Finset.sum_nonneg fun _ _=>sq_nonneg _
lemma norm_sz (u:Cf):‖u‖^2≤ sz u:=by
 have h:‖u‖≤Real.sqrt (sz u):=by
  refine(pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i=>?_
  rw[EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
  unfold sz; rw[Fintype.sum_prod_type]
  simp only[Real.norm_eq_abs,sq_abs]
  exact Finset.single_le_sum (f:=fun i=>∑c,(u i c)^2) (fun i _=>Finset.sum_nonneg fun _ _=>sq_nonneg _) (Finset.mem_univ i)
 calc
  ‖u‖^2≤(Real.sqrt (sz u))^2:=pow_le_pow_left₀ (norm_nonneg _) h 2
  _=sz u:=Real.sq_sqrt (sz_nn u)
lemma eb_sum (u:Cf):u =∑p:Fin 3×Fin 3,u p.1 p.2•eb p:=by
 funext i; ext c
 simp only[Finset.sum_apply,Pi.smul_apply,WithLp.ofLp_sum,WithLp.ofLp_smul,smul_eq_mul]
 rw[Finset.sum_eq_single (i,c)]
 ·simp[eb]
 ·rintro⟨j,d⟩-h
  by_cases hj:j=i
  ·subst hj; have:d≠c:=fun e=>h (by rw[e])
   simp[eb,Pi.single_apply,this.symm]
  ·simp[eb,Pi.single_apply,Ne.symm hj]
 ·simp
noncomputable def en (f:Cf→ℝ) (p q:Fin 3×Fin 3) (X:Cf):ℝ:=D2 f X (eb p) (eb q)
lemma D2_en (f:Cf→ℝ) (X u:Cf):D2 f X u u =∑p,∑q,u p.1 p.2*u q.1 q.2*en f p q X:=by
 conv_lhs=>rw[eb_sum u]
 simp only[map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
 rw[Finset.sum_comm]
 refine Finset.sum_congr rfl fun p _=>Finset.sum_congr rfl fun q _=>?_
 unfold en; ring
lemma D1_en (f:Cf→ℝ) (X u:Cf):fderiv ℝ f X u =∑p,u p.1 p.2*fderiv ℝ f X (eb p):=by
 conv_lhs=>rw[eb_sum u]
 simp only[map_sum,map_smul,smul_eq_mul]
lemma en_cont {f:Cf→ℝ} (hf:ContDiff ℝ 2 f) (p q):Continuous (en f p q):=
 (((hf.fderiv_right (m:=1) (by norm_num)).continuous_fderiv (by norm_num)).clm_apply continuous_const).clm_apply continuous_const
lemma en_supp {f:Cf→ℝ} (hs:HasCompactSupport f) (p q):HasCompactSupport (en f p q):=
 ((hs.fderiv (𝕜:=ℝ)).fderiv (𝕜:=ℝ)).comp_left (g:=fun A:Cf →L[ℝ] Cf →L[ℝ] ℝ=>A (eb p) (eb q)) (by simp)
lemma near2 {D:Cf→ℝ} (hc:Continuous D) (hs:HasCompactSupport D) {ε:ℝ} (e0:0<ε) :
  ∃K,0≤K∧∀(X u:Cf) (t:ℝ),0≤ t→ t≤1→|D (X+t•u)-D X|≤ε+K*sz u:=by
 obtain⟨M,hM⟩:=hs.exists_bound_of_continuous hc
 have M0:0≤M:=le_trans (norm_nonneg (D 0)) (hM 0)
 obtain⟨δ,d0,hδ⟩:=Metric.uniformContinuous_iff.1 (hs.uniformContinuous_of_continuous hc) ε e0
 obtain⟨K,hK⟩:∃K,K=2*M/δ^2:=⟨_,rfl⟩
 have K0:0≤K:=by rw[hK]; positivity
 refine⟨K,K0,fun X u t t0 t1=>?_⟩
 have s0:=sz_nn u
 by_cases h:‖u‖<δ
 ·have:dist (X+t•u) X<δ:=by
   rw[dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg t0]
   exact(mul_le_of_le_one_left (norm_nonneg _) t1).trans_lt h
  have:=(hδ this).le; rw[Real.dist_eq] at this
  exact this.trans (le_add_of_nonneg_right (by positivity))
 ·push Not at h
  have a1:=hM (X+t•u); have a2:=hM X; rw[Real.norm_eq_abs] at a1 a2
  have a:=(abs_sub (D (X+t•u)) (D X)).trans (add_le_add a1 a2)
  refine a.trans ?_
  have b:1≤ sz u/δ^2:=by rw[one_le_div (by positivity)]; exact(pow_le_pow_left₀ d0.le h 2).trans (norm_sz u)
  have:=mul_le_mul_of_nonneg_left b (show 0≤2*M by positivity)
  have e:K*sz u=2*M*(sz u/δ^2):=by rw[hK]; ring
  rw[e]; linarith
lemma taylor2 {f:Cf→ℝ} (hf:ContDiff ℝ 2 f) (hs:HasCompactSupport f) {ε:ℝ} (e0:0<ε) :
  ∃C,0≤C∧∀X u,f (X+u)≤ f X+fderiv ℝ f X u+1/2*D2 f X u u+(ε+C*sz u)*sz u:=by
 choose K K0 near using fun p:(Fin 3×Fin 3)×(Fin 3×Fin 3)=>near2 (en_cont hf p.1 p.2) (en_supp hs p.1 p.2) (ε:=ε/9) (by positivity)
 obtain⟨C,hC⟩:∃C,C =∑p,K p:=⟨_,rfl⟩
 have KC:∀p,K p≤C:=fun p=>by rw[hC]; exact Finset.single_le_sum (fun p _=>K0 p) (Finset.mem_univ p)
 have C0:0≤C:=(K0 ((0,0),(0,0))).trans (KC _)
 refine⟨9*C,by positivity,fun X u=>?_⟩
 have s0:=sz_nn u
 have B0:0≤ε/9+C*sz u:=by positivity
 have r:=two_int (c:=D2 f X u u+(ε+9*C*sz u)*sz u) (line_d f hf X u) (line_dd f hf X u) fun t t0 t1=>by
  rw[D2_en,D2_en,←sub_le_iff_le_add']
  rw[←Finset.sum_sub_distrib]
  have e:(ε+9*C*sz u)*sz u =∑p:Fin 3×Fin 3,∑q:Fin 3×Fin 3,((u p.1 p.2)^2+(u q.1 q.2)^2)/2*(ε/9+C*sz u):=by
   simp only[←Finset.sum_mul,←Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul,nsmul_eq_mul]
   rw[←Finset.mul_sum]
   change _=((3*3:ℕ)*sz u+(3*3:ℕ)*sz u)/2*_
   push_cast; ring
  rw[e]
  refine Finset.sum_le_sum fun p _=>?_
  rw[←Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun q _=>?_
  have n:=(near (p,q) X u t t0 t1).trans (add_le_add_right (mul_le_mul_of_nonneg_right (KC (p,q)) s0) _)
  have a:|u p.1 p.2*u q.1 q.2|≤((u p.1 p.2)^2+(u q.1 q.2)^2)/2:=by rw[abs_mul]; have:=sq_nonneg (|u p.1 p.2| - |u q.1 q.2|); rw[←sq_abs (u p.1 p.2),←sq_abs (u q.1 q.2)]; linarith
  rw[←mul_sub]
  refine(le_abs_self _).trans ?_
  rw[abs_mul]; exact mul_le_mul a n (abs_nonneg _) (by positivity)
 rw[one_smul,zero_smul,add_zero] at r
 have:0≤(ε+9*C*sz u)*sz u:=by positivity
 linarith
end FV
end
section
namespace FV
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open Burdzy (Pth ν pre_ν measurable_ev shift stp measurable_shift measurable_P map_shift indep_stp_shift measurable_stp)
noncomputable def M4:ℝ:=∫x,x^4∂(gaussianReal 0 1)
lemma M4_nn:0≤M4:=integral_nonneg fun _=>by positivity
lemma g_mem (v:ℝ≥0) (n:ℕ):Integrable (fun x:ℝ=>x^n) (gaussianReal 0 v):=by
 have:=(memLp_id_gaussianReal (μ:=0) (v:=v) n).integrable_norm_pow'
 refine(integrable_norm_iff (by fun_prop)).1 (this.congr (Eventually.of_forall fun x=>by simp))
lemma g_four (v:ℝ≥0):∫x,x^4∂(gaussianReal 0 v)=M4*(v:ℝ)^2:=by
 have h:=gaussianReal_map_const_mul (μ:=0) (v:=1) (√(v:ℝ))
 have e:gaussianReal 0 v=(gaussianReal 0 1).map fun x=>√(v:ℝ)*x:=by rw[h,mul_zero,mul_one]; congr 1; apply NNReal.eq; simp
 rw[e,integral_map (by fun_prop) (by fun_prop)]
 simp only[mul_pow]
 rw[integral_const_mul,mul_comm]; unfold M4
 congr 1
 have h2:√(v:ℝ)^2=v:=Real.sq_sqrt v.2
 rw[show(4:ℕ)=2*2 by rfl,pow_mul,h2]
lemma g_two (v:ℝ≥0):∫x,x^2∂(gaussianReal 0 v)=v:=by
 have h1:=variance_id_gaussianReal (μ:=0) (v:=v)
 rw[variance_eq_integral (by fun_prop)] at h1
 simpa using h1
abbrev Wp:=Fin 3×Fin 3→ Pth
noncomputable abbrev μW:Measure Wp:=Measure.pi fun _=>ν
noncomputable def pos (w:Wp) (t:ℝ≥0):Cf:=fun i=>WithLp.toLp 2 fun c=>(w (i,c)).1 t
noncomputable def shW (r:ℝ≥0) (w:Wp):Wp:=fun p=>shift r (w p)
lemma pos_ap (w:Wp) (t:ℝ≥0) (p:Fin 3×Fin 3):pos w t p.1 p.2=(w p).1 t:=rfl
lemma m_toCf {α:Type*} [MeasurableSpace α] {f:α→ Cf} (h:∀i c,Measurable fun a=>f a i c):Measurable f:=
 measurable_pi_lambda _ fun i=>(WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun c=>h i c)
lemma m_crd {α:Type*} [MeasurableSpace α] (t:ℝ≥0) (p) {f:α→ Wp} (hf:Measurable f):Measurable fun a=>(f a p).1 t:=(measurable_ev t).comp ((measurable_pi_apply p).comp hf)
lemma m_pos (t:ℝ≥0):Measurable fun w=>pos w t:=m_toCf fun i c=>m_crd t (i,c) measurable_id
lemma m_shW (r:ℝ≥0):Measurable (shW r):=measurable_pi_lambda _ fun p=>(measurable_shift r).comp (measurable_pi_apply p)
lemma c_pos (w:Wp):Continuous (pos w):=by
 refine continuous_pi fun i=>?_
 refine(PiLp.continuous_toLp 2 _).comp (continuous_pi fun c=>(w (i,c)).2)
lemma pos_zero_ae:∀ᵐ w∂μW,pos w 0=0:=by
 have h:∀p:Fin 3×Fin 3,∀ᵐ w∂μW,(w p).1 0=0:=fun p=>by
  have:=pre_ν.eval_zero_ae_eq_zero
  exact(measurePreserving_eval (fun _:Fin 3×Fin 3=>ν) p).quasiMeasurePreserving.ae this
 filter_upwards[ae_all_iff.2 h] with w hw
 funext i; ext c; exact hw (i,c)
lemma pos_shift (w:Wp) (r t:ℝ≥0):pos (shW r w) t=pos w (r+t)-pos w r:=by funext i; ext c; rfl
lemma markW (r:ℝ≥0) {F:Cf×Wp→ℝ≥0∞} (hF:Measurable F):∫⁻ w,F (pos w r,shW r w)∂μW=∫⁻ w,∫⁻ w',F (pos w r,w')∂μW∂μW:=by
 have one:ν.map (fun w:Pth=>(stp r w,shift r w))=(ν.map (stp r)).prod ν:=by
  have h:=(indepFun_iff_map_prod_eq_prod_map_map (measurable_stp r).aemeasurable (measurable_shift r).aemeasurable).1 (indep_stp_shift r)
  rwa [map_shift] at h
 have i1:IsProbabilityMeasure (ν.map (stp r)):=Measure.isProbabilityMeasure_map (measurable_stp r).aemeasurable
 have mj:Measurable fun w:Pth=>(stp r w,shift r w):=(measurable_stp r).prodMk (measurable_shift r)
 have i2:IsProbabilityMeasure (ν.map (fun w:Pth=>(stp r w,shift r w))):=Measure.isProbabilityMeasure_map mj.aemeasurable
 have all:(μW.map fun w:Wp=>((fun p=>stp r (w p)),shW r w))=(Measure.pi fun _=>ν.map (stp r)).prod μW:=by
  have e:(fun w:Wp=>((fun p=>stp r (w p)),shW r w))=(MeasurableEquiv.arrowProdEquivProdArrow Pth Pth (Fin 3×Fin 3))∘fun w p=>(stp r (w p),shift r (w p)):=rfl
  have m2:Measurable fun(w:Wp) p=>(stp r (w p),shift r (w p)):=measurable_pi_lambda _ fun p=>mj.comp (measurable_pi_apply p)
  rw[e,←Measure.map_map (MeasurableEquiv.measurable _) m2,Measure.pi_map_pi (fun _=>mj.aemeasurable)]
  simp only[one]
  exact(measurePreserving_arrowProdEquivProdArrow Pth Pth (Fin 3×Fin 3) (fun _=>ν.map (stp r)) (fun _=>ν)).map_eq
 have ms:Measurable fun w:Wp=>(fun p=>stp r (w p)):=measurable_pi_lambda _ fun p=>(measurable_stp r).comp (measurable_pi_apply p)
 have ma:Measurable fun w:Wp=>((fun p=>stp r (w p)),shW r w):=ms.prodMk (m_shW r)
 have mG:Measurable fun q:Wp×Wp=>F (pos q.1 r,q.2):=hF.comp (((m_pos r).comp measurable_fst).prodMk measurable_snd)
 have ps:∀w:Wp,pos (fun p=>stp r (w p)) r=pos w r:=fun w=>by funext i; ext c; show(w (i,c)).1 (min r r)=_; rw[min_self]; rfl
 have law:μW.map (fun w p=>stp r (w p))=Measure.pi fun _=>ν.map (stp r):=Measure.pi_map_pi fun _=>(measurable_stp r).aemeasurable
 calc
  ∫⁻ w,F (pos w r,shW r w)∂μW=∫⁻ w,(fun q:Wp×Wp=>F (pos q.1 r,q.2)) ((fun p=>stp r (w p)),shW r w)∂μW:=by simp only[ps]
  _=∫⁻ q,F (pos q.1 r,q.2)∂((Measure.pi fun _=>ν.map (stp r)).prod μW):=by rw[←all,lintegral_map mG ma]
  _=∫⁻ v,∫⁻ w',F (pos v r,w')∂μW∂(Measure.pi fun _=>ν.map (stp r)):=lintegral_prod _ mG.aemeasurable
  _=_:=by rw[←law,lintegral_map mG.lintegral_prod_right' ms]; simp only[ps]
lemma int_ev (p:Fin 3×Fin 3) (h:ℝ≥0) (n:ℕ):Integrable (fun w:Wp=>(w p).1 h^n) μW∧∫w,(w p).1 h^n∂μW =∫x,x^n∂(gaussianReal 0 h):=by
 have l:μW.map (fun w:Wp=>(w p).1 h)=gaussianReal 0 h:=by
  have a:=(measurePreserving_eval (fun _:Fin 3×Fin 3=>ν) p).map_eq
  have b:=(pre_ν.hasLaw_eval h).map_eq
  rw[←b,←a,Measure.map_map (measurable_ev h) (measurable_pi_apply p)]; rfl
 have m:Measurable fun w:Wp=>(w p).1 h:=m_crd h p measurable_id
 constructor
 ·have:=g_mem h n
  rw[←l] at this
  exact this.comp_measurable m
 ·rw[←l,integral_map m.aemeasurable (by fun_prop)]
lemma int_mul {p q:Fin 3×Fin 3} (pq:p≠q) (h:ℝ≥0):∫w,(w p).1 h*(w q).1 h∂μW=0:=by
 have i:=(iIndepFun_pi (μ:=fun _:Fin 3×Fin 3=>ν) (X:=fun _ (w:Pth)=>w.1 h) fun _=>(measurable_ev h).aemeasurable).indepFun pq
 rw[i.integral_fun_mul_eq_mul_integral (m_crd h p measurable_id).aestronglyMeasurable (m_crd h q measurable_id).aestronglyMeasurable]
 have:=(int_ev p h 1).2
 simp only[pow_one] at this; rw[this,integral_id_gaussianReal,zero_mul]
lemma int_mulI (p q:Fin 3×Fin 3) (h:ℝ≥0):Integrable (fun w:Wp=>(w p).1 h*(w q).1 h) μW:=by
 have a:=(int_ev p h 2).1; have b:=(int_ev q h 2).1
 refine(a.add b).mono' ((m_crd h p measurable_id).mul (m_crd h q measurable_id)).aestronglyMeasurable (Eventually.of_forall fun w=>?_)
 rw[Real.norm_eq_abs,abs_mul]; show _≤(w p).1 h^2+(w q).1 h^2
 have x:=sq_nonneg (|(w p).1 h| - |(w q).1 h|)
 have y:=sq_nonneg (|(w p).1 h|); have z:=sq_nonneg (|(w q).1 h|)
 rw[←sq_abs ((w p).1 h),←sq_abs ((w q).1 h)]; linarith
theorem step {f:Cf→ℝ} (hf:ContDiff ℝ 2 f) (hs:HasCompactSupport f) {ε:ℝ} (e0:0<ε) :
  ∃h0 > 0,∀h:ℝ≥0,0<h→(h:ℝ)<h0→∀X,∫w,f (X+pos w h)∂μW≤ f X+h*(Ge f X+ε):=by
 obtain⟨C,C0,T⟩:=taylor2 hf hs (ε:=ε/18) (by positivity)
 have M0:=M4_nn
 refine⟨ε/(2*(81*C*M4+1)),by positivity,fun h hp hh X=>?_⟩
 rw[lt_div_iff₀ (by positivity)] at hh
 have hp':(0:ℝ)<h:=hp
 have pt:∀w:Wp,f (X+pos w h)≤(f X +∑p,(w p).1 h^1*fderiv ℝ f X (eb p))+(1/2 *∑p,∑q,(w p).1 h*(w q).1 h*en f p q X+(ε/18 *∑p,(w p).1 h^2+9*C *∑p,(w p).1 h^4)):=fun w=>by
  have t:=T X (pos w h)
  rw[D1_en,D2_en] at t
  simp only[pos_ap] at t
  have s:sz (pos w h) =∑p,(w p).1 h^2:=rfl
  have s2:(sz (pos w h))^2≤9 *∑p,(w p).1 h^4:=by
   have cs:=sq_sum_le_card_mul_sum_sq (s:=(Finset.univ:Finset (Fin 3×Fin 3))) (f:=fun p=>(w p).1 h^2)
   rw[s]; refine cs.trans (le_of_eq ?_)
   rw[Finset.card_univ,Fintype.card_prod,Fintype.card_fin]; push_cast
   refine congrArg (fun a=>(9:ℝ)*a) ?_
   ·exact Finset.sum_congr rfl fun p _=>by ring
  have s3:=mul_le_mul_of_nonneg_left s2 C0
  simp only[pow_one]
  rw[←s]; linarith
 have i1:Integrable (fun w:Wp=>∑p,(w p).1 h^1*fderiv ℝ f X (eb p)) μW:=integrable_finset_sum _ fun p _=>(int_ev p h 1).1.mul_const _
 have i2:Integrable (fun w:Wp=>∑p,∑q,(w p).1 h*(w q).1 h*en f p q X) μW:=integrable_finset_sum _ fun p _=>integrable_finset_sum _ fun q _=>(int_mulI p q h).mul_const _
 have i3:Integrable (fun w:Wp=>∑p,(w p).1 h^2) μW:=integrable_finset_sum _ fun p _=>(int_ev p h 2).1
 have i4:Integrable (fun w:Wp=>∑p,(w p).1 h^4) μW:=integrable_finset_sum _ fun p _=>(int_ev p h 4).1
 have mf:Measurable fun w:Wp=>f (X+pos w h):=hf.continuous.measurable.comp ((m_pos h).const_add X)
 obtain⟨M,hM⟩:=hs.exists_bound_of_continuous hf.continuous
 have i0:Integrable (fun w:Wp=>f (X+pos w h)) μW:=Integrable.of_bound mf.aestronglyMeasurable M (Eventually.of_forall fun w=>hM _)
 have ia:=(integrable_const (f X)).add i1 (μ:=μW)
 have ib:=((i2.const_mul (1/2)).add ((i3.const_mul (ε/18)).add (i4.const_mul (9*C))))
 refine(integral_mono i0 (ia.add ib) pt).trans ?_
 rw[integral_add' ia ib,integral_add' (i2.const_mul (1/2)) ((i3.const_mul (ε/18)).add (i4.const_mul (9*C))),integral_add' (integrable_const _) i1,integral_add' (i3.const_mul (ε/18)) (i4.const_mul (9*C))]
 have e1:(∫_:Wp,f X∂μW) +∫w:Wp,(∑p,(w p).1 h^1*fderiv ℝ f X (eb p))∂μW=f X:=by
  rw[integral_finset_sum _ fun p _=>(int_ev p h 1).1.mul_const _]
  have:∀p:Fin 3×Fin 3,∫w:Wp,(w p).1 h^1*fderiv ℝ f X (eb p)∂μW=0:=fun p=>by rw[integral_mul_const,(int_ev p h 1).2]; simp
  simp only[this,Finset.sum_const_zero,add_zero]; rw[integral_const]; simp
 have e2:∫w:Wp,∑p,∑q,(w p).1 h*(w q).1 h*en f p q X∂μW=2*(h*Ge f X):=by
  rw[integral_finset_sum _ fun p _=>integrable_finset_sum _ fun q _=>(int_mulI p q h).mul_const _]
  have:∀p:Fin 3×Fin 3,∫w:Wp,∑q,(w p).1 h*(w q).1 h*en f p q X∂μW=h*en f p p X:=fun p=>by
   rw[integral_finset_sum _ fun q _=>(int_mulI p q h).mul_const _,Finset.sum_eq_single p]
   ·rw[integral_mul_const]; congr 1
    have:=(int_ev p h 2).2; rw[g_two] at this; rw[←this]; congr 1; funext w; ring
   ·intro q _ hq; rw[integral_mul_const,int_mul hq.symm,zero_mul]
   ·simp
  simp only[this]; rw[←Finset.mul_sum]; unfold Ge en; ring
 have e3:∫w:Wp,∑p,(w p).1 h^2∂μW=9*h:=by
  rw[integral_finset_sum _ fun p _=>(int_ev p h 2).1]
  simp only[(int_ev _ h 2).2,g_two,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin]; norm_num
 have e4:∫w:Wp,∑p,(w p).1 h^4∂μW=9*(M4*(h:ℝ)^2):=by
  rw[integral_finset_sum _ fun p _=>(int_ev p h 4).1]
  simp only[(int_ev _ h 4).2,g_four,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin]; norm_num
 rw[e1,integral_const_mul,integral_const_mul,integral_const_mul,e2,e3,e4]
 have:=mul_le_mul_of_nonneg_left hh.le hp'.le
 have:0≤(h:ℝ)^2:=by positivity
 linarith
end FV
end
section
namespace FV
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Manifold ContDiff
open Burdzy (Pth ν pre_ν measurable_ev shift stp measurable_shift measurable_P map_shift indep_stp_shift measurable_stp)
lemma nhd_comp {K U:Set Cf} (hK:IsCompact K) (hU:IsOpen U) (h:K⊆U) {V:Cf→ℝ} (hV:∀X∈U,ContDiffAt ℝ 2 V X) (V0:∀X∈U,0≤V X) :
  ∃f:Cf→ℝ,ContDiff ℝ 2 f∧HasCompactSupport f∧(∀X,0≤ f X)∧∀X∈K,f =ᶠ[𝓝 X] V:=by
 obtain⟨K',c',a,b⟩:=exists_compact_between hK hU h
 obtain⟨χ,h1,h0,h01⟩:=exists_contMDiffMap_one_nhds_of_subset_interior (n:=2) 𝓘(ℝ,Cf) hK.isClosed a
 have cχ:ContDiff ℝ 2 (χ:Cf→ℝ):=contMDiff_iff_contDiff.1 χ.contMDiff
 have z:∀X∉K',χ X*V X=0:=fun X hX=>by rw[h0 X hX,zero_mul]
 refine⟨fun X=>χ X*V X,contDiff_iff_contDiffAt.2 fun X=>?_,HasCompactSupport.intro c' z,fun X=>?_,fun X hX=>?_⟩
 ·by_cases hX:X∈U
  ·exact cχ.contDiffAt.mul (hV X hX)
  ·have:∀ᶠ Y in 𝓝 X,Y∉K':=c'.isClosed.isOpen_compl.mem_nhds fun h=>hX (b h)
   exact(contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq (this.mono fun Y hY=>z Y hY)
 ·by_cases hX:X∈K'
  ·exact mul_nonneg (h01 X).1 (V0 X (b hX))
  ·exact(z X hX).ge
 ·have:=(eventually_nhdsSet_iff_forall.1 h1 X hX)
  exact this.mono fun Y hY=>by show χ Y*V Y=V Y; rw[hY,one_mul]
open Classical in
noncomputable def Gr1 (f:Cf→ℝ) (K:Set Cf) (c:ℝ) (h:ℝ≥0):ℕ→ Cf→ Wp→ℝ≥0∞
 | 0,X,_=>ENNReal.ofReal (f X)
 | n+1,X,w=>if X∈K then Gr1 f K c h n (X+pos w h) (shW h w)+ENNReal.ofReal (c*h) else ENNReal.ofReal (f X)
variable{f:Cf→ℝ} {K:Set Cf} {c:ℝ} {h:ℝ≥0}
lemma Gr1_m (hf:Measurable f) (hK:MeasurableSet K) (n:ℕ):Measurable fun q:Cf×Wp=>Gr1 f K c h n q.1 q.2:=by
 classical
 induction n with
 | zero=>exact(hf.comp measurable_fst).ennreal_ofReal
 | succ n ih=>
  have:(fun q:Cf×Wp=>Gr1 f K c h (n+1) q.1 q.2)=fun q=>if q∈Prod.fst ⁻¹' K then Gr1 f K c h n (q.1+pos q.2 h) (shW h q.2)+ENNReal.ofReal (c*h) else ENNReal.ofReal (f q.1):=by funext q; simp only[Gr1,mem_preimage]
  rw[this]
  refine Measurable.ite (measurable_fst hK) ((ih.comp (Measurable.prodMk (measurable_fst.add ((m_pos h).comp measurable_snd)) ((m_shW h).comp measurable_snd))).add_const _) (hf.comp measurable_fst).ennreal_ofReal
lemma Gr1_le (hf:Measurable f) (f0:∀X,0≤ f X) (hb:∃M,∀X,f X≤M) (hK:MeasurableSet K) (c0:0≤ c)
  (st:∀X∈K,∫w,f (X+pos w h)∂μW≤ f X-c*h) (n:ℕ) (X:Cf):∫⁻ w,Gr1 f K c h n X w∂μW≤ENNReal.ofReal (f X):=by
 induction n generalizing X with
 | zero=>simp[Gr1]
 | succ n ih=>
  by_cases hX:X∈K
  ·simp only[Gr1,if_pos hX]
   have mG:=Gr1_m (c:=c) (h:=h) hf hK n
   have mF:Measurable fun q:Cf×Wp=>Gr1 f K c h n (X+q.1) q.2:=mG.comp ((measurable_fst.const_add X).prodMk measurable_snd)
   rw[lintegral_add_right _ measurable_const,markW h mF]
   have mf:Measurable fun w:Wp=>f (X+pos w h):=hf.comp ((m_pos h).const_add X)
   obtain⟨M,hM⟩:=hb
   have int:Integrable (fun w:Wp=>f (X+pos w h)) μW:=Integrable.of_bound mf.aestronglyMeasurable M (Eventually.of_forall fun w=>by rw[Real.norm_of_nonneg (f0 _)]; exact hM _)
   calc
    _≤∫⁻ w,ENNReal.ofReal (f (X+pos w h))∂μW+∫⁻ _,ENNReal.ofReal (c*h)∂μW:=add_le_add_left (lintegral_mono fun w=>ih _) _
    _=ENNReal.ofReal (∫w,f (X+pos w h)∂μW)+ENNReal.ofReal (c*h):=by rw[ofReal_integral_eq_lintegral_ofReal int (Eventually.of_forall fun w=>f0 _)]; simp
    _=ENNReal.ofReal (∫w,f (X+pos w h)∂μW+c*h):=(ENNReal.ofReal_add (integral_nonneg fun w=>f0 _) (by positivity)).symm
    _≤_:=ENNReal.ofReal_le_ofReal (by linarith[st X hX])
  ·simp[Gr1,if_neg hX]
lemma Gr1_eq (n:ℕ) (X:Cf) (w:Wp) (w0:pos w 0=0):∃k≤ n,Gr1 f K c h n X w=ENNReal.ofReal (f (X+pos w (k*h)))+k*ENNReal.ofReal (c*h) ∧
  (∀j<k,X+pos w (j*h)∈K)∧(k<n→ X+pos w (k*h)∉K):=by
 induction n generalizing X w with
 | zero=>exact⟨0,le_rfl,by simp[Gr1,w0],by simp,by simp⟩
 | succ n ih=>
  by_cases hX:X∈K
  ·have s0:pos (shW h w) 0=0:=by rw[pos_shift,add_zero,sub_self]
   obtain⟨k,hk,a,b,d⟩:=ih (X+pos w h) (shW h w) s0
   have e:∀j:ℕ,X+pos w h+pos (shW h w) (j*h)=X+pos w ((j+1:ℕ)*h):=fun j=>by rw[pos_shift,show h+(j:ℝ≥0)*h=((j+1:ℕ):ℝ≥0)*h by push_cast; ring]; abel
   refine⟨k+1,by omega,?_,fun j hj=>?_,fun hj=>?_⟩
   ·simp only[Gr1,if_pos hX]; rw[a,e]; push_cast; ring
   ·rcases j with _ | j
    ·simpa[w0] using hX
    ·rw[←e]; exact b j (by omega)
   ·rw[←e]; exact d (by omega)
  ·exact⟨0,by omega,by simp[Gr1,if_neg hX,w0],by simp,fun _=>by simpa[w0] using hX⟩
noncomputable def ex (K:Set Cf) (X:Cf) (w:Wp):ℝ≥0:=sInf {t | X+pos w t∉K}
open Classical in
noncomputable def EX (f:Cf→ℝ) (K:Set Cf) (c:ℝ) (X:Cf) (w:Wp):ℝ≥0∞:=
 if∃t,X+pos w t∉K then ENNReal.ofReal (f (X+pos w (ex K X w)))+ENNReal.ofReal (c*ex K X w) else ⊤
lemma hm_lim:Tendsto (fun m:ℕ=>(1:ℝ≥0)/(m+1)) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
lemma EX_le (cf:Continuous f) (hK:IsClosed K) (c0:0<c) (X:Cf) (w:Wp) (w0:pos w 0=0) :
  EX f K c X w≤ liminf (fun m:ℕ=>Gr1 f K c (1/(m+1)) ((m+1)^2) X w) atTop:=by
 choose k hk ek bk dk using fun m:ℕ=>Gr1_eq (f:=f) (K:=K) (c:=c) (h:=1/((m:ℝ≥0)+1)) ((m+1)^2) X w w0
 obtain⟨s,hs⟩:∃s:ℕ→ℝ≥0,s=fun m=>(k m:ℝ≥0)*(1/((m:ℝ≥0)+1)):=⟨_,rfl⟩
 have e:∀m:ℕ,Gr1 f K c (1/((m:ℝ≥0)+1)) ((m+1)^2) X w=ENNReal.ofReal (f (X+pos w (s m)))+ENNReal.ofReal (c*s m):=fun m=>by
  rw[ek m,hs]; congr 1
  rw[←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1; push_cast; ring
 have full:∀m:ℕ,k m=(m+1)^2→ s m=(m:ℝ≥0)+1:=fun m h=>by rw[hs]; simp only[h]; push_cast; field_simp
 simp only[e]
 unfold EX; split_ifs with hx
 ·set S:={t | X+pos w t∉K} with hS
  have So:IsOpen S:=hK.isOpen_compl.preimage (continuous_const.add (c_pos w))
  have lim:Tendsto s atTop (𝓝 (ex K X w)):=by
   rw[tendsto_order]
   constructor
   ·intro a ha
    filter_upwards[(tendsto_natCast_atTop_atTop (R:=ℝ≥0)).eventually_ge_atTop (ex K X w)] with m hm
    refine ha.trans_le ?_
    rcases(hk m).lt_or_eq with h | h
    ·exact csInf_le (OrderBot.bddBelow _) (by have:=dk m h; rw[hs]; exact this)
    ·rw[full m h]; exact hm.trans (le_add_of_nonneg_right zero_le_one)
   ·intro a ha
    obtain⟨t0,h0,h1⟩:=exists_lt_of_csInf_lt hx ha
    obtain⟨u,hu,hu2⟩:=exists_Ico_subset_of_mem_nhds (So.mem_nhds h0) ⟨a,h1⟩
    have d0:0< min u a-t0:=tsub_pos_of_lt (lt_min hu h1)
    filter_upwards[hm_lim.eventually (gt_mem_nhds d0)] with m hm
    set h:=(1:ℝ≥0)/((m:ℝ≥0)+1) with hh
    have hp:0<h:=by positivity
    obtain⟨j,hj⟩:∃j:ℕ,j = ⌈t0/h⌉₊:=⟨_,rfl⟩
    have j1:t0≤ j*h:=by rw[←div_le_iff₀ hp,hj]; exact Nat.le_ceil _
    have j2:(j:ℝ≥0)*h< min u a:=by
     have:(j:ℝ≥0)<t0/h+1:=by rw[hj]; exact Nat.ceil_lt_add_one zero_le
     have:=mul_lt_mul_of_pos_right this hp
     rw[add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at this
     refine this.trans ?_
     rw[add_comm]; exact lt_tsub_iff_right.1 hm
    have:k m≤ j:=by
     by_contra hc; push Not at hc
     exact hu2 ⟨j1,j2.trans_le (min_le_left _ _)⟩ (bk m j hc)
    have:s m≤ j*h:=by rw[hs]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hp.le
    exact this.trans_lt (j2.trans_le (min_le_right _ _))
  have a:Tendsto (fun m=>ENNReal.ofReal (f (X+pos w (s m)))+ENNReal.ofReal (c*s m)) atTop (𝓝 (ENNReal.ofReal (f (X+pos w (ex K X w)))+ENNReal.ofReal (c*ex K X w))):=by
   refine Tendsto.add ?_ ?_
   ·exact ENNReal.tendsto_ofReal (((cf.comp (continuous_const.add (c_pos w))).tendsto _).comp lim)
   ·exact ENNReal.tendsto_ofReal ((NNReal.tendsto_coe.2 lim).const_mul c)
  exact a.liminf_eq.ge
 ·push Not at hx
  have fl:∀m:ℕ,s m=(m:ℝ≥0)+1:=fun m=>full m (by
   rcases(hk m).lt_or_eq with h | h
   ·exact absurd (hx _) (dk m h)
   ·exact h)
  have:Tendsto (fun m:ℕ=>ENNReal.ofReal (c*((m:ℝ)+1))) atTop (𝓝 ⊤):=
   ENNReal.tendsto_ofReal_atTop.comp ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop c0)
  refine this.liminf_eq.ge.trans (liminf_le_liminf (Eventually.of_forall fun m=>?_))
  rw[fl]; push_cast; exact le_add_self
theorem dynK (hf:ContDiff ℝ 2 f) (hs:HasCompactSupport f) (f0:∀X,0≤ f X) (hK:IsCompact K) (c0:0<c) (dr:∀X∈K,Ge f X≤-(2*c)) (X:Cf) :
  ∃H:Wp→ℝ≥0∞,Measurable H∧(∀ᵐ w∂μW,EX f K c X w≤H w)∧∫⁻ w,H w∂μW≤ENNReal.ofReal (f X):=by
 obtain⟨h0,hp,st⟩:=step hf hs c0
 have mf:=hf.continuous.measurable
 have mK:=hK.isClosed.measurableSet
 obtain⟨M,hM⟩:=hs.exists_bound_of_continuous hf.continuous
 have ae:∀ᵐ w∂μW,EX f K c X w≤ liminf (fun m:ℕ=>Gr1 f K c (1/(m+1)) ((m+1)^2) X w) atTop:=by filter_upwards[pos_zero_ae] with w hw using EX_le hf.continuous hK.isClosed c0 X w hw
 have a2:∀m:ℕ,Measurable fun w=>Gr1 f K c (1/((m:ℝ≥0)+1)) ((m+1)^2) X w:=fun m=>by
  have:=Gr1_m (c:=c) (h:=1/((m:ℝ≥0)+1)) mf mK ((m+1)^2)
  exact this.comp (measurable_prodMk_left (x:=X))
 have a3:=lintegral_liminf_le (μ:=μW) (u:=atTop) a2
 refine⟨_,Measurable.liminf a2,ae,a3.trans ?_⟩
 suffices h:∀ᶠ m:ℕ in atTop,∫⁻ w,Gr1 f K c (1/((m:ℝ≥0)+1)) ((m+1)^2) X w∂μW≤ENNReal.ofReal (f X) from liminf_le_of_frequently_le' h.frequently
 have hr:∀ᶠ m:ℕ in atTop,(1:ℝ≥0)/(m+1)<⟨h0,hp.le⟩:=hm_lim.eventually (gt_mem_nhds (show(0:ℝ≥0)<⟨h0,hp.le⟩ from hp))
 filter_upwards[hr] with m hm
 refine Gr1_le mf f0 ⟨M,fun X=>(le_abs_self _).trans (hM X)⟩ mK c0.le (fun Y hY=>?_) _ X
 refine(st _ (by positivity) hm Y).trans ?_
 have:=mul_le_mul_of_nonneg_left (show Ge f Y+c≤-c by linarith[dr Y hY]) (NNReal.coe_nonneg ((1:ℝ≥0)/(m+1)))
 linarith
theorem dynU {U:Set Cf} (hK:IsCompact K) (hU:IsOpen U) (h:K⊆U) {V:Cf→ℝ} (V0:∀X∈U,0≤V X) (c0:0<c) (dr:∀X∈U,∃g l,HasGL V X g l∧l≤-(2*c)) {X:Cf} (hX:X∈K) :
  ∃H:Wp→ℝ≥0∞,Measurable H∧(∀ᵐ w∂μW,EX V K c X w≤H w)∧∫⁻ w,H w∂μW≤ENNReal.ofReal (V X):=by
 obtain⟨f,f1,f2,f3,f4⟩:=nhd_comp hK hU h (fun X hX=>by obtain⟨g,l,a,-⟩:=dr X hX; exact a.cd) V0
 have fe:∀Y∈K,f Y=V Y:=fun Y hY=>(f4 Y hY).self_of_nhds
 obtain⟨H,mH,aH,key⟩:=dynK (K:=K) (c:=c) f1 f2 f3 hK c0 (fun Y hY=>by
  obtain⟨g,l,a,b⟩:=dr Y (h hY)
  rw[(a.congr (f4 Y hY).symm).ge]; exact b) X
 rw[fe X hX] at key
 refine⟨H,mH,?_,key⟩
 filter_upwards[pos_zero_ae,aH] with w hw hH
 refine le_trans (le_of_eq ?_) hH
 unfold EX; split_ifs with hx
 ·
  have:X+pos w (ex K X w)∈K:=by
   by_contra hc
   have So:IsOpen {t | X+pos w t∉K}:=hK.isClosed.isOpen_compl.preimage (continuous_const.add (c_pos w))
   have e0:0<ex K X w:=by
    rcases eq_or_ne (ex K X w) 0 with h0 | h0
    ·rw[h0,hw,add_zero] at hc; exact absurd hX hc
    ·exact pos_iff_ne_zero.2 h0
   obtain⟨u,hu,hu2⟩:=exists_Ioc_subset_of_mem_nhds (So.mem_nhds hc) ⟨0,e0⟩
   obtain⟨v,v1,v2⟩:=exists_between hu
   exact absurd (csInf_le (OrderBot.bddBelow _) (hu2 ⟨v1,v2.le⟩)) (not_le.2 v2)
  rw[fe _ this]
 ·rfl
end FV
end
section
namespace FV
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
def Kp (U:Set Cf) (m:ℕ):Set Cf:=Metric.closedBall 0 m∩{X | 1/((m:ℝ)+1)≤Metric.infDist X Uᶜ}
variable{U:Set Cf} {V:Cf→ℝ} {c:ℝ} {X:Cf}
lemma Kp_cpt (m:ℕ):IsCompact (Kp U m):=(isCompact_closedBall 0 _).inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
lemma Kp_sub (m:ℕ):Kp U m⊆U:=fun X hX=>by
 by_contra h
 have a:=hX.2
 have b:Metric.infDist X Uᶜ=0:=Metric.infDist_zero_of_mem h
 rw[mem_setOf_eq,b] at a; have:0<1/((m:ℝ)+1):=by positivity
 linarith
lemma Kp_ev (hU:IsOpen U) (hn:Uᶜ.Nonempty) {C:Set Cf} (hC:IsCompact C) (h:C⊆U):∀ᶠ m in atTop,C⊆Kp U m:=by
 rcases C.eq_empty_or_nonempty with rfl | ne
 ·exact Eventually.of_forall fun m=>empty_subset _
 obtain⟨R,hR⟩:=hC.isBounded.subset_closedBall 0
 obtain⟨Y,hY,hm⟩:=hC.exists_isMinOn ne (Metric.continuous_infDist_pt Uᶜ).continuousOn
 have d0:0<Metric.infDist Y Uᶜ:=(hU.isClosed_compl.notMem_iff_infDist_pos hn).1 (by simpa using h hY)
 filter_upwards[tendsto_natCast_atTop_atTop.eventually_ge_atTop R,tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds d0)] with m h1 h2 Z hZ
 exact⟨Metric.closedBall_subset_closedBall h1 (hR hZ),h2.le.trans (hm hZ)⟩
lemma ex_lim (hU:IsOpen U) (hn:Uᶜ.Nonempty) (w:Wp) (w0:pos w 0=0) (hX:X∈U) :
  (∃t,X+pos w t∉U)∧X+pos w (ex U X w)∉U∧(∀t<ex U X w,X+pos w t∈U)∧(∃s:ℕ→ℝ≥0,Tendsto s atTop (𝓝 (ex U X w)) ∧
   ∀ᶠ m in atTop,X+pos w (s m)∈U∧EX V (Kp U m) c X w=ENNReal.ofReal (V (X+pos w (s m)))+ENNReal.ofReal (c*s m)) ∨
  ((∀t,X+pos w t∈U)∧(0<c→ Tendsto (fun m=>EX V (Kp U m) c X w) atTop (𝓝 ⊤))):=by
 have cp:Continuous fun t=>X+pos w t:=continuous_const.add (c_pos w)
 have inU:∀t<ex U X w,X+pos w t∈U:=fun t ht=>by by_contra h; exact absurd (csInf_le (OrderBot.bddBelow _) h) (not_le.2 ht)
 have seg:∀T:ℝ≥0,(∀t≤T,X+pos w t∈U)→∀ᶠ m in atTop,∀t≤T,X+pos w t∈Kp U m:=fun T hT=>by
  have ci:IsCompact (Iic T):=by rw[←Icc_bot]; exact isCompact_Icc
  have:=Kp_ev hU hn (ci.image cp:IsCompact ((fun t=>X+pos w t) '' Iic T)) (by rintro _ ⟨t,ht,rfl⟩; exact hT t ht)
  exact this.mono fun m hm t ht=>hm ⟨t,ht,rfl⟩
 have late:∀T:ℝ≥0,∀m,(∀t≤T,X+pos w t∈Kp U m)→(∃t,X+pos w t∉Kp U m)→ T≤ ex (Kp U m) X w:=fun T m h1 h2=>
  le_csInf h2 fun t ht=>by by_contra hc; push Not at hc; exact ht (h1 t hc.le)
 have stay:∀m,X∈Kp U m→ X+pos w (ex (Kp U m) X w)∈Kp U m:=fun m hm=>by
  by_contra hc
  have So:IsOpen {t | X+pos w t∉Kp U m}:=(Kp_cpt m).isClosed.isOpen_compl.preimage cp
  have e0:0<ex (Kp U m) X w:=by
   rcases eq_or_ne (ex (Kp U m) X w) 0 with h0 | h0
   ·rw[h0,w0,add_zero] at hc; exact absurd hm hc
   ·exact pos_iff_ne_zero.2 h0
  obtain⟨u,hu,hu2⟩:=exists_Ioc_subset_of_mem_nhds (So.mem_nhds hc) ⟨0,e0⟩
  obtain⟨v,v1,v2⟩:=exists_between hu
  exact absurd (csInf_le (OrderBot.bddBelow _) (hu2 ⟨v1,v2.le⟩)) (not_le.2 v2)
 have hX0:∀ᶠ m in atTop,X∈Kp U m:=(seg 0 fun t ht=>by rw[le_zero_iff.1 ht,w0,add_zero]; exact hX).mono fun m h=>by simpa[w0] using h 0 le_rfl
 by_cases h:∃t,X+pos w t∉U
 ·refine Or.inl ⟨h,?_,inU,fun m=>ex (Kp U m) X w,?_,?_⟩
  ·have cl:IsClosed {t | X+pos w t∉U}:=hU.isClosed_compl.preimage cp
   exact cl.csInf_mem h (OrderBot.bddBelow _)
  ·rw[tendsto_order]
   refine⟨fun a ha=>?_,fun a ha=>Eventually.of_forall fun m=>?_⟩
   ·obtain⟨b,b1,b2⟩:=exists_between ha
    filter_upwards[seg b fun t ht=>inU t (ht.trans_lt b2)] with m hm
    obtain⟨t,ht⟩:=h
    exact b1.trans_le (late b m hm ⟨t,fun hc=>ht (Kp_sub m hc)⟩)
   ·obtain⟨t,h0,h1⟩:=exists_lt_of_csInf_lt h ha
    exact(csInf_le (OrderBot.bddBelow _) (show X+pos w t∉Kp U m from fun hc=>h0 (Kp_sub m hc))).trans_lt h1
  ·filter_upwards[hX0] with m hm
   obtain⟨t,ht⟩:=h
   refine⟨Kp_sub m (stay m hm),?_⟩
   unfold EX; rw[if_pos ⟨t,fun hc=>ht (Kp_sub m hc)⟩]
 ·push Not at h
  refine Or.inr ⟨h,fun c0=>?_⟩
  rw[ENNReal.tendsto_nhds_top_iff_nnreal]
  intro b
  filter_upwards[seg ((b+1)/⟨c,c0.le⟩) fun t _=>h t] with m hm
  unfold EX; split_ifs with hx
  ·have a:=late _ m hm hx
   have cc:(0:ℝ≥0)<⟨c,c0.le⟩:=c0
   rw[div_le_iff₀ cc] at a
   have a':((b:ℝ)+1)≤ ex (Kp U m) X w*c:=by exact_mod_cast a
   refine lt_of_lt_of_le ?_ le_add_self
   rw[←ENNReal.ofReal_coe_nnreal]
   exact(ENNReal.ofReal_lt_ofReal_iff (by have:=b.2; nlinarith)).2 (by linarith)
  ·exact ENNReal.coe_lt_top
theorem dynO (hU:IsOpen U) (hn:Uᶜ.Nonempty) (V0:∀X∈U,0≤V X) (c0:0<c) (dr:∀X∈U,∃g l,HasGL V X g l∧l≤-(2*c)) (hX:X∈U) :
  ∃H:Wp→ℝ≥0∞,Measurable H∧(∀ᵐ w∂μW,liminf (fun m=>EX V (Kp U m) c X w) atTop≤H w)∧∫⁻ w,H w∂μW≤ENNReal.ofReal (V X):=by
 have ev:∀ᶠ m in atTop,X∈Kp U m:=(Kp_ev hU hn (isCompact_singleton (x:=X)) (by simpa using hX)).mono fun m h=>h rfl
 obtain⟨m0,hm0⟩:=eventually_atTop.1 ev
 choose H mH aH iH using fun m:ℕ=>dynU (Kp_cpt (U:=U) (m0+m)) hU (Kp_sub _) V0 c0 dr (hm0 _ (Nat.le_add_right _ _))
 refine⟨fun w=>liminf (fun m=>H m w) atTop,Measurable.liminf mH,?_,?_⟩
 ·filter_upwards[ae_all_iff.2 aH] with w hw
  rw[←liminf_nat_add _ m0]
  refine liminf_le_liminf (Eventually.of_forall fun m=>?_)
  rw[add_comm]; exact hw m
 ·refine(lintegral_liminf_le (μ:=μW) (u:=atTop) mH).trans ?_
  exact liminf_le_of_frequently_le' (Eventually.of_forall iH).frequently
end FV
end
section
namespace FV
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
lemma ir_Rf:Rf (fun v:ℝ=>(Real.sqrt v)⁻¹) (fun v=>-(1/2)*(v*Real.sqrt v)⁻¹) (fun v=>3/4*(v^2*Real.sqrt v)⁻¹):=by
 have e1:∀v:ℝ,0<v→ HasDerivAt (fun v:ℝ=>(Real.sqrt v)⁻¹) (-(1/2)*(v*Real.sqrt v)⁻¹) v:=fun v hv=>by
  have s:=Real.sqrt_pos.2 hv
  refine((Real.hasDerivAt_sqrt hv.ne').inv s.ne').congr_deriv ?_
  rw[Real.sq_sqrt hv.le]; field_simp
 refine⟨e1,fun v hv=>?_,fun v hv=>?_⟩
 ·have s:=Real.sqrt_pos.2 hv
  have h:=(((hasDerivAt_id v).mul (Real.hasDerivAt_sqrt hv.ne')).inv (mul_pos hv s).ne').const_mul (-(1/2))
  refine h.congr_deriv ?_
  simp only[id,Pi.mul_apply]
  have q:=Real.sq_sqrt hv.le
  field_simp
  have:Real.sqrt v^4=v^2:=by rw[show Real.sqrt v^4=(Real.sqrt v^2)^2 by ring,q]
  nlinarith[q]
 ·have s:=Real.sqrt_pos.2 hv
  exact(((continuousAt_id.pow 2).mul Real.continuous_sqrt.continuousAt).inv₀ (mul_pos (pow_pos hv 2) s).ne').const_mul _
lemma nn_nonneg (x:Pt):0≤ nn x:=by unfold nn; positivity
lemma nn_eq_zero {x:Pt} (h:nn x=0):x=0:=by
 unfold nn at h
 have a:=sq_nonneg (x 0); have b:=sq_nonneg (x 1); have c:=sq_nonneg (x 2)
 ext i; fin_cases i
 ·exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith:(x 0)^2=0)
 ·exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith:(x 1)^2=0)
 ·exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith:(x 2)^2=0)
lemma nn_zero:nn 0=0:=by simp[nn]
lemma nn_cont (i:Fin 3):Continuous fun Y:Cf=>nn (Y i):=continuous_iff_continuousAt.2 fun X=>(nn_GL i X).cd.continuousAt
lemma N1_GL (X:Cf):HasGL N1 X (∑i,(2:ℝ)•er X i) 9:=(HasGL.sum Finset.univ fun i _=>nn_GL i X).el (by norm_num)
lemma N1_cont:Continuous N1:=continuous_iff_continuousAt.2 fun X=>(N1_GL X).cd.continuousAt
def D3 (D:Set Pt):Set Cf:={X | ∀i,X i∈D}
variable{D:Set Pt} {X:Cf}
lemma D3_open (h:IsOpen D):IsOpen (D3 D):=by
 have:D3 D=⋂i,(fun X:Cf=>X i) ⁻¹' D:=by ext X; simp[D3]
 rw[this]; exact isOpen_iInter_of_finite fun i=>h.preimage (continuous_apply i)
noncomputable def XT (D:Set Pt) (X:Cf) (w:Wp):Cf:=X+pos w (ex (D3 D) X w)
theorem polar {ρ:ℝ} (hb:∀x∈D,nn x≤ρ) (h0:(0:Pt)∉D) (hX:X∈D3 D) (i:Fin 3) :
  ∀ᵐ w∂μW,(∃t,X+pos w t∉D3 D)∧XT D X w i≠0:=by
 have ρ0:0≤ρ:=(nn_nonneg _).trans (hb _ (hX 0))
 set R:=3*ρ+1 with hR
 set U:Set Cf:={Y | 0<nn (Y i)∧N1 Y<R} with hU
 have Uo:IsOpen U:=(isOpen_lt continuous_const (nn_cont i)).inter (isOpen_lt N1_cont continuous_const)
 have nR:∀Y∈D3 D,N1 Y<R:=fun Y hY=>by
  unfold N1; have:=hb _ (hY 0); have:=hb _ (hY 1); have:=hb _ (hY 2)
  rw[Fin.sum_univ_three]; linarith
 have Un:Uᶜ.Nonempty:=⟨0,fun h=>by have:=h.1; simp only[Pi.zero_apply,nn_zero] at this; exact lt_irrefl _ this⟩
 have XU:X∈U:=⟨lt_of_le_of_ne (nn_nonneg _) fun h=>h0 (by rw[←nn_eq_zero h.symm]; exact hX i),nR X hX⟩
 set V:Cf→ℝ:=fun Y=>(Real.sqrt (nn (Y i)))⁻¹+(R-N1 Y) with hV
 have dr:∀Y∈U,∃g l,HasGL V Y g l∧l≤-(2*1):=fun Y hY=>by
  refine⟨_,_,((nn_GL i Y).rf ir_Rf hY.1).add ((HasGL.const R Y).sub (N1_GL Y)),?_⟩
  have e:ip ((2:ℝ)•er Y i) ((2:ℝ)•er Y i)=4*nn (Y i):=by rw[ip_smul_left,ip_smul_right,er_ip,if_pos rfl]; ring
  rw[e]
  have s:=Real.sqrt_pos.2 hY.1
  have:=hY.1
  have z:-(1/2)*(nn (Y i)*Real.sqrt (nn (Y i)))⁻¹*3+1/2*(3/4*(nn (Y i)^2*Real.sqrt (nn (Y i)))⁻¹)*(4*nn (Y i))=0:=by field_simp; ring
  linarith
 have V0:∀Y∈U,0≤V Y:=fun Y hY=>by
  have:=hY.2; have:0≤(Real.sqrt (nn (Y i)))⁻¹:=by positivity
  show 0≤_+_; linarith
 obtain⟨H,mH,aH,iH⟩:=dynO Uo Un (V:=V) V0 one_pos dr XU
 have fin:=ae_lt_top mH (iH.trans_lt ENNReal.ofReal_lt_top).ne
 filter_upwards[pos_zero_ae,aH,fin] with w w0 h1 h2
 have h3:=h1.trans_lt h2
 rcases ex_lim (V:=V) (c:=1) Uo Un w w0 XU with⟨ht,a,b,s,s1,s2⟩ | ⟨-,h⟩
 swap
 ·exact absurd ((h one_pos).liminf_eq) h3.ne
 set τ:=ex U X w
 have cp:Continuous fun t=>X+pos w t:=continuous_const.add (c_pos w)
 have nz:0<nn ((X+pos w τ) i):=by
  refine lt_of_le_of_ne (nn_nonneg _) fun hz=>?_
  have t1:Tendsto (fun m=>Real.sqrt (nn ((X+pos w (s m)) i))) atTop (𝓝[>] 0):=by
   refine tendsto_nhdsWithin_iff.2 ⟨?_,s2.mono fun m hm=>Real.sqrt_pos.2 hm.1.1⟩
   have:=(((Real.continuous_sqrt.comp (nn_cont i)).comp cp).tendsto τ).comp s1
   simp only[Function.comp_def,←hz,Real.sqrt_zero] at this; exact this
  have t2:=ENNReal.tendsto_ofReal_atTop.comp t1.inv_tendsto_nhdsGT_zero
  refine h3.ne (top_le_iff.1 (t2.liminf_eq.ge.trans (liminf_le_liminf (s2.mono fun m hm=>?_))))
  rw[hm.2]; refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
  have:=hm.1.2; simp only[Function.comp,Pi.inv_apply]; show _≤_+_; linarith
 have big:X+pos w τ∉D3 D:=fun h=>a ⟨nz,nR _ h⟩
 refine⟨⟨τ,big⟩,fun hz=>?_⟩
 have le:ex (D3 D) X w≤τ:=csInf_le (OrderBot.bddBelow _) big
 unfold XT at hz
 rcases le.lt_or_eq with l | l
 ·have:=(b _ l).1; rw[hz,nn_zero] at this; exact lt_irrefl _ this
 ·rw[l] at hz; rw[hz,nn_zero] at nz; exact lt_irrefl _ nz
end FV
end
section
namespace FV
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open Burdzy (Pth ν pre_ν measurable_ev)
section
variable{α E:Type*} [MeasurableSpace α] [MetricSpace E] [MeasurableSpace E] [BorelSpace E] {f:α→ℝ≥0→ E} {O:Set E}
lemma hit_m (hf:∀t,Measurable fun a=>f a t) (hc:∀a,Continuous (f a)) (hO:IsOpen O) (T:ℝ≥0):MeasurableSet {a | ∃t≤T,f a t∉O}:=by
 have e:{a | ∃t≤T,f a t∉O}={a | ⨅ n:ℕ,Metric.infEDist (f a (min (TopologicalSpace.denseSeq ℝ≥0 n) T)) Oᶜ=0}:=by
  ext a
  have cG:Continuous fun u:ℝ≥0=>Metric.infEDist (f a (min u T)) Oᶜ:=Metric.continuous_infEDist.comp ((hc a).comp (continuous_id.min continuous_const))
  have cl:IsClosed Oᶜ:=hO.isClosed_compl
  simp only[mem_setOf_eq]
  constructor
  ·rintro⟨t,ht,h⟩
   have h1:∀u,(⨅ n:ℕ,Metric.infEDist (f a (min (TopologicalSpace.denseSeq ℝ≥0 n) T)) Oᶜ)≤Metric.infEDist (f a (min u T)) Oᶜ:=by
    have c2:IsClosed {u:ℝ≥0 | (⨅ n:ℕ,Metric.infEDist (f a (min (TopologicalSpace.denseSeq ℝ≥0 n) T)) Oᶜ)≤Metric.infEDist (f a (min u T)) Oᶜ}:=isClosed_le continuous_const cG
    intro u
    have:=c2.closure_subset_iff.2 (show range (TopologicalSpace.denseSeq ℝ≥0)⊆_ by rintro _ ⟨n,rfl⟩; exact iInf_le (fun n:ℕ=>Metric.infEDist (f a (min (TopologicalSpace.denseSeq ℝ≥0 n) T)) Oᶜ) n)
    exact this ((TopologicalSpace.denseRange_denseSeq ℝ≥0) u)
   have h2:=h1 t
   rw[min_eq_left ht,Metric.infEDist_zero_of_mem h] at h2
   exact le_antisymm h2 (zero_le)
  ·intro h
   by_contra hc'; push Not at hc'
   have ci:IsCompact (Iic T):=by rw[←Icc_bot]; exact isCompact_Icc
   obtain⟨t,ht,hm⟩:=ci.exists_isMinOn ⟨T,mem_Iic.2 le_rfl⟩ (Metric.continuous_infEDist (s:=Oᶜ) |>.comp (hc a)).continuousOn
   have p:0<Metric.infEDist (f a t) Oᶜ:=by
    rw[pos_iff_ne_zero]; intro h0
    exact((Metric.mem_iff_infEDist_zero_of_closed cl).2 h0) (hc' t ht)
   have:Metric.infEDist (f a t) Oᶜ≤⨅ n:ℕ,Metric.infEDist (f a (min (TopologicalSpace.denseSeq ℝ≥0 n) T)) Oᶜ:=le_iInf fun n=>hm (mem_Iic.2 (min_le_right _ _))
   rw[h] at this; exact absurd this (not_le.2 p)
 rw[e]
 exact(Measurable.iInf fun n=>Metric.continuous_infEDist.measurable.comp (hf _)) (measurableSet_singleton 0)
lemma exit_m (hf:∀t,Measurable fun a=>f a t) (hc:∀a,Continuous (f a)) (hO:IsOpen O):Measurable fun a=>sInf {t | f a t∉O}:=by
 refine measurable_of_Iic fun T=>?_
 have e:(fun a=>sInf {t | f a t∉O}) ⁻¹' Iic T={a | ∃t≤T,f a t∉O}∪⋂n:ℕ,{a | ∃t≤(n:ℝ≥0),f a t∉O}ᶜ:=by
  ext a
  simp only[mem_preimage,mem_Iic,mem_union,mem_setOf_eq,mem_iInter,mem_compl_iff]
  have cl:IsClosed {t | f a t∉O}:=hO.isClosed_compl.preimage (hc a)
  constructor
  ·intro h
   by_cases ne:{t | f a t∉O}.Nonempty
   ·exact Or.inl ⟨_,h,cl.csInf_mem ne (OrderBot.bddBelow _)⟩
   ·exact Or.inr fun n ⟨t,_,ht⟩=>ne ⟨t,ht⟩
  ·rintro(⟨t,h1,h2⟩ | h)
   ·exact(csInf_le (OrderBot.bddBelow _) h2).trans h1
   ·have:{t | f a t∉O} = ∅:=by
     ext t; simp only[mem_setOf_eq,mem_empty_iff_false,iff_false]
     obtain⟨n,hn⟩:=exists_nat_ge t
     exact fun ht=>h n ⟨t,hn,ht⟩
    rw[this]; simp
 rw[e]
 exact(hit_m hf hc hO T).union (MeasurableSet.iInter fun n=>(hit_m hf hc hO n).compl)
end
noncomputable def p3 (u:Fin 3→ Pth) (t:ℝ≥0):Pt:=WithLp.toLp 2 fun c=>(u c).1 t
lemma p3_c (u:Fin 3→ Pth):Continuous (p3 u):=(PiLp.continuous_toLp 2 _).comp (continuous_pi fun c=>(u c).2)
lemma p3_m:Measurable fun q:(Fin 3→ Pth)×ℝ≥0=>p3 q.1 q.2:=by
 have h:Measurable (Function.uncurry fun(t:ℝ≥0) (u:Fin 3→ Pth)=>p3 u t):=
  measurable_uncurry_of_continuous_of_measurable (fun u=>p3_c u) fun t=>(WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun c=>(measurable_ev t).comp (measurable_pi_apply c))
 exact h.comp measurable_swap
lemma pi_ac {n:ℕ} {μ₁ μ₂:Fin n→ Measure ℝ} [∀i,SigmaFinite (μ₁ i)] [∀i,SigmaFinite (μ₂ i)] (h:∀i,μ₁ i ≪ μ₂ i):Measure.pi μ₁ ≪ Measure.pi μ₂:=by
 induction n with
 | zero=>rw[Measure.pi_of_empty μ₁ (fun i=>i.elim0),Measure.pi_of_empty μ₂ (fun i=>i.elim0)]
 | succ n ih=>
  have a:=measurePreserving_piFinSuccAbove μ₁ 0; have b:=measurePreserving_piFinSuccAbove μ₂ 0
  have c:(μ₁ 0).prod (Measure.pi fun j=>μ₁ (Fin.succAbove 0 j)) ≪ (μ₂ 0).prod (Measure.pi fun j=>μ₂ (Fin.succAbove 0 j)):=(h 0).prod (ih fun i=>h _)
  rw[←a.symm.map_eq,←b.symm.map_eq]
  exact c.map (MeasurableEquiv.measurable _)
lemma gauss_ac {t:ℝ≥0} (ht:t≠0):(Measure.pi fun _:Fin 3=>gaussianReal 0 t) ≪ (volume:Measure (Fin 3→ℝ)):=by exact pi_ac fun _=>gaussianReal_absolutelyContinuous 0 ht
lemma p3_null {t:ℝ≥0} (ht:t≠0) {N:Set Pt} (hN:volume N=0) (x:Pt):∀ᵐ u∂(Measure.pi fun _:Fin 3=>ν),x+p3 u t∉N:=by
 have l:(Measure.pi fun _:Fin 3=>ν).map (fun u c=>(u c).1 t)=Measure.pi fun _:Fin 3=>gaussianReal 0 t:=by
  rw[Measure.pi_map_pi fun _=>(measurable_ev t).aemeasurable]
  congr 1; funext c; exact(pre_ν.hasLaw_eval t).map_eq
 have q1:Measure.QuasiMeasurePreserving (fun(u:Fin 3→ Pth) c=>(u c).1 t) (Measure.pi fun _:Fin 3=>ν) volume:=
  ⟨measurable_pi_lambda _ fun c=>(measurable_ev t).comp (measurable_pi_apply c),by rw[l]; exact gauss_ac ht⟩
 have q2:Measure.QuasiMeasurePreserving (fun u:Fin 3→ Pth=>x+p3 u t) (Measure.pi fun _:Fin 3=>ν) volume:=
  ((measurePreserving_add_left (volume:Measure Pt) x).quasiMeasurePreserving.comp (PiLp.volume_preserving_toLp (Fin 3)).quasiMeasurePreserving).comp q1
 have:∀ᵐ y∂(volume:Measure Pt),y∉N:=measure_eq_zero_iff_ae_notMem.1 hN
 exact q2.ae this
theorem tie {D:Set Pt} {X:Cf} (hD:IsOpen D) (hN:volume (frontier D)=0) (hX:X∈D3 D) {i j:Fin 3} (hij:i≠j) :
  ∀ᵐ w∂μW,(∃t,X i+pos w t i∉D)→ X j+pos w (sInf {t | X i+pos w t i∉D}) j∉frontier D:=by
 classical
 have ind:IndepFun (fun(w:Wp) (c:Fin 3)=>w (i,c)) (fun(w:Wp) (c:Fin 3)=>w (j,c)) μW:=by
  have h:=iIndepFun_pi (μ:=fun _:Fin 3×Fin 3=>ν) (X:=fun _ (w:Pth)=>w) fun _=>aemeasurable_id
  have h2:=h.indepFun_finset (({i}:Finset (Fin 3)) ×ˢ Finset.univ) (({j}:Finset (Fin 3)) ×ˢ Finset.univ) (by
   rw[Finset.disjoint_left]; rintro⟨a,b⟩ h1 h2
   simp only[Finset.mem_product,Finset.mem_singleton,Finset.mem_univ,and_true] at h1 h2
   exact hij (h1.symm.trans h2)) fun p=>measurable_pi_apply p
  exact h2.comp (φ:=fun v (c:Fin 3)=>v ⟨(i,c),by simp⟩) (ψ:=fun v (c:Fin 3)=>v ⟨(j,c),by simp⟩) (measurable_pi_lambda _ fun c=>measurable_pi_apply _) (measurable_pi_lambda _ fun c=>measurable_pi_apply _)
 have mp:∀l:Fin 3,Measurable fun(w:Wp) (c:Fin 3)=>w (l,c):=fun l=>measurable_pi_lambda _ fun c=>measurable_pi_apply _
 have lw:∀l:Fin 3,μW.map (fun(w:Wp) (c:Fin 3)=>w (l,c))=Measure.pi fun _:Fin 3=>ν:=fun l=>by
  have h:=(iIndepFun_pi (μ:=fun _:Fin 3×Fin 3=>ν) (X:=fun _ (w:Pth)=>w) fun _=>aemeasurable_id).precomp (g:=fun c:Fin 3=>(l,c)) (fun a b h=>(Prod.mk.inj h).2)
  have h1:=(iIndepFun_iff_map_fun_eq_pi_map fun c=>(measurable_pi_apply (l,c)).aemeasurable).1 h
  refine h1.trans ?_
  congr 1; funext c; exact(measurePreserving_eval (fun _:Fin 3×Fin 3=>ν) (l,c)).map_eq
 have law:=(indepFun_iff_map_prod_eq_prod_map_map (mp i).aemeasurable (mp j).aemeasurable).1 ind
 rw[lw,lw] at law
 set θ:(Fin 3→ Pth)→ℝ≥0:=fun u=>sInf {t | X i+p3 u t∉D} with hθ
 have mθ:Measurable θ:=exit_m (f:=fun u t=>X i+p3 u t) (fun t=>(p3_m.comp (measurable_id.prodMk measurable_const)).const_add _) (fun u=>continuous_const.add (p3_c u)) hD
 have key:∀ᵐ q∂((Measure.pi fun _:Fin 3=>ν).prod (Measure.pi fun _:Fin 3=>ν)),θ q.1≠0→ X j+p3 q.2 (θ q.1)∉frontier D:=by
  have ms:MeasurableSet {q:(Fin 3→ Pth)×(Fin 3→ Pth) | θ q.1≠0→ X j+p3 q.2 (θ q.1)∉frontier D}:=by
   have a:MeasurableSet {q:(Fin 3→ Pth)×(Fin 3→ Pth) | θ q.1=0}:=(mθ.comp measurable_fst) (measurableSet_singleton 0)
   have b:MeasurableSet {q:(Fin 3→ Pth)×(Fin 3→ Pth) | X j+p3 q.2 (θ q.1)∉frontier D}:=
    ((p3_m.comp (measurable_snd.prodMk (mθ.comp measurable_fst))).const_add (X j)) isClosed_frontier.measurableSet.compl
   convert a.union b using 1
   ext q; simp only[mem_setOf_eq,mem_union]; tauto
  refine(Measure.ae_prod_iff_ae_ae ms).2 (Eventually.of_forall fun u=>?_)
  by_cases h:θ u=0
  ·exact Eventually.of_forall fun v hv=>absurd h hv
  ·filter_upwards[p3_null h hN (X j)] with v hv _ using hv
 have key2:∀ᵐ w∂μW,θ (fun c=>w (i,c))≠0→ X j+p3 (fun c=>w (j,c)) (θ fun c=>w (i,c))∉frontier D:=by
  rw[←law] at key
  exact ae_of_ae_map ((mp i).prodMk (mp j)).aemeasurable key
 filter_upwards[key2,pos_zero_ae] with w h w0 ht
 refine h fun h0=>?_
 have cl:IsClosed {t | X i+pos w t i∉D}:=hD.isClosed_compl.preimage (continuous_const.add ((continuous_apply i).comp (c_pos w)))
 have:=cl.csInf_mem ht (OrderBot.bddBelow _)
 have e:sInf {t | X i+pos w t i∉D}=0:=h0
 rw[e,mem_setOf_eq,w0] at this
 exact this (by simpa using hX i)
end FV
end
section
namespace FV
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
def UU (D:Set Pt):Set Cf:={X | X∈D3 D∧N1 X<1/2}
structure Sys (D:Set Pt) (V:Cf→ℝ) (c v0:ℝ):Prop where
 op:IsOpen D
 bd:∃ρ,∀x∈D,nn x≤ρ
 n0:(0:Pt)∉D
 nu:volume (frontier D)=0
 c0:0<c
 v00:0<v0
 pos:∀X,0<V X
 dr:∀X∈UU D,∃g l,HasGL V X g l∧l≤-(2*c)
 term:∀(X:Cf) (i:Fin 3),X i∈frontier D→ X i≠0→(∀j,j≠i→ X j∈D)→ N1 X<1/2 →
  ContinuousWithinAt V (UU D) X∧∀j k,i≠j→ i≠k→ j≠k→ 1/2*(V (cpy X i j)+V (cpy X i k))≤V X
 edge:∀v<v0,∃d > 0,∀Y∈D3 D,1/2-d<N1 Y→ v≤V Y
 high:∀Y∈D3 D,1/2≤N1 Y→ v0≤V Y
variable{D:Set Pt} {V:Cf→ℝ} {c v0:ℝ} (R:Sys D V c v0) {X:Cf}
def gd (D:Set Pt) (X:Cf) (w:Wp):Prop:=∀t≤ ex (D3 D) X w,N1 (X+pos w t)<1/2
open Classical in
noncomputable def S1 (D:Set Pt) (V:Cf→ℝ) (c v0:ℝ) (X:Cf) (w:Wp):ℝ≥0∞:=
 if gd D X w then ENNReal.ofReal (V (XT D X w))+ENNReal.ofReal (c*ex (D3 D) X w) else ENNReal.ofReal v0
def okS (D:Set Pt) (X:Cf) (w:Wp):Prop:=(∃t,X+pos w t∉D3 D)∧(∀t<ex (D3 D) X w,X+pos w t∈D3 D) ∧
 ∃i,XT D X w i∈frontier D∧XT D X w i≠0∧∀j,j≠i→ XT D X w j∈D
lemma tendsto_cl {s:ℕ→ℝ≥0} {τ:ℝ≥0} {w:Wp} (h1:Tendsto s atTop (𝓝 τ)):Tendsto (fun m=>X+FV.pos w (s m)) atTop (𝓝 (X+FV.pos w τ)):=
 ((continuous_const.add (c_pos w)).tendsto τ).comp h1
include R
lemma Sys.uo:IsOpen (UU D):=(D3_open R.op).inter (isOpen_lt N1_cont continuous_const)
theorem Sys.ok (hX:X∈D3 D):∀ᵐ w∂μW,okS D X w:=by
 obtain⟨ρ,hρ⟩:=R.bd
 have a:=ae_all_iff.2 fun i=>polar hρ R.n0 hX i
 have b:∀ᵐ w∂μW,∀i j:Fin 3,i≠j→(∃t,X i+FV.pos w t i∉D)→ X j+FV.pos w (sInf {t | X i+FV.pos w t i∉D}) j∉frontier D:=by
  refine ae_all_iff.2 fun i=>ae_all_iff.2 fun j=>?_
  by_cases h:i=j
  ·exact Eventually.of_forall fun w hc=>absurd h hc
  ·exact(tie R.op R.nu hX h).mono fun w hw _=>hw
 filter_upwards[a,b,pos_zero_ae] with w ha hb w0
 have he:=(ha 0).1
 have cp:Continuous fun t=>X+FV.pos w t:=continuous_const.add (c_pos w)
 have So:=D3_open R.op
 have cl:IsClosed {t | X+FV.pos w t∉D3 D}:=So.isClosed_compl.preimage cp
 have out:XT D X w∉D3 D:=cl.csInf_mem he (OrderBot.bddBelow _)
 have bef:∀t<ex (D3 D) X w,X+FV.pos w t∈D3 D:=fun t ht=>by by_contra h; exact absurd (csInf_le (OrderBot.bddBelow _) h) (not_le.2 ht)
 have T0:0<ex (D3 D) X w:=by
  rcases eq_or_ne (ex (D3 D) X w) 0 with h0 | h0
  ·unfold XT at out; rw[h0,w0,add_zero] at out; exact absurd hX out
  ·exact pos_iff_ne_zero.2 h0
 have clo:∀i,XT D X w i∈closure D:=fun i=>by
  have:ex (D3 D) X w∈closure (Iio (ex (D3 D) X w)):=by
   have h:=closure_Iio' (a:=ex (D3 D) X w) ⟨0,T0⟩
   exact h.symm ▸ (mem_Iic.2 le_rfl)
  have h:=map_mem_closure (((continuous_apply i).comp cp)) this (t:=D) fun t ht=>bef t ht i
  exact h
 obtain⟨i,hi⟩:∃i,XT D X w i∉D:=by by_contra h; push Not at h; exact out h
 refine⟨he,bef,i,⟨clo i,by rwa [R.op.interior_eq]⟩,(ha i).2,fun j hj=>?_⟩
 have e:sInf {t | X i+FV.pos w t i∉D}=ex (D3 D) X w:=by refine le_antisymm (csInf_le (OrderBot.bddBelow _) hi) (le_csInf ⟨_,hi⟩ fun t ht=>csInf_le (OrderBot.bddBelow _) fun h=>ht (h i))
 have h:=hb i j hj.symm ⟨_,hi⟩
 rw[e] at h
 by_contra hc
 exact h ⟨clo j,by rwa [R.op.interior_eq]⟩
theorem Sys.stage (hX:X∈UU D):∃H:Wp→ℝ≥0∞,Measurable H∧(∀ᵐ w∂μW,S1 D V c v0 X w≤H w)∧∫⁻ w,H w∂μW≤ENNReal.ofReal (V X):=by
 have Un:(UU D)ᶜ.Nonempty:=⟨0,fun h=>R.n0 (h.1 0)⟩
 obtain⟨H,mH,aH,iH⟩:=dynO R.uo Un (fun Y _=>(R.pos Y).le) R.c0 R.dr hX
 refine⟨H,mH,?_,iH⟩
 filter_upwards[aH,R.ok hX.1,pos_zero_ae] with w h1 ⟨he,bef,i,f1,f2,f3⟩ w0
 refine le_trans ?_ h1
 have cl:IsClosed {t | X+FV.pos w t∉D3 D}:=(D3_open R.op).isClosed_compl.preimage (continuous_const.add (c_pos w))
 have out:XT D X w∉D3 D:=cl.csInf_mem he (OrderBot.bddBelow _)
 rcases ex_lim (V:=V) (c:=c) R.uo Un w w0 hX with⟨ht,a,b,s,s1,s2⟩ | ⟨h,-⟩
 swap
 ·exact absurd (h _).1 out
 set τ:=ex (UU D) X w with hτ
 have lim:=tendsto_cl (X:=X) (w:=w) s1
 have τT:τ≤ ex (D3 D) X w:=by by_contra hc; push Not at hc; exact out (b _ hc).1
 have N:N1 (X+FV.pos w τ)≤1/2:=le_of_tendsto ((N1_cont.tendsto _).comp lim) (s2.mono fun m hm=>hm.1.2.le)
 rcases N.lt_or_eq with N | N
 ·have nD:X+FV.pos w τ∉D3 D:=fun h=>a ⟨h,N⟩
  have e:ex (D3 D) X w=τ:=le_antisymm (csInf_le (OrderBot.bddBelow _) nD) τT
  have g:gd D X w:=fun t ht=>by
   rw[e] at ht; rcases ht.lt_or_eq with h | h
   ·exact(b t h).2
   ·rw[h]; exact N
  unfold S1; rw[if_pos g]
  have eZ:XT D X w=X+FV.pos w τ:=by unfold XT; rw[e]
  rw[eZ] at f1 f2 f3 ⊢; rw[e]
  have cw:=(R.term _ i f1 f2 f3 N).1
  have l1:Tendsto (fun m=>V (X+FV.pos w (s m))) atTop (𝓝 (V (X+FV.pos w τ))):=
   cw.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨lim,s2.mono fun m hm=>hm.1⟩)
  have l2:=(ENNReal.tendsto_ofReal l1).add (ENNReal.tendsto_ofReal ((NNReal.tendsto_coe.2 s1).const_mul c))
  refine l2.liminf_eq.ge.trans (liminf_le_liminf (s2.mono fun m hm=>hm.2.ge))
 ·have g:¬ gd D X w:=fun g=>by have:=g τ τT; rw[N] at this; exact lt_irrefl _ this
  unfold S1; rw[if_neg g]
  refine le_of_forall_lt fun x hx=>?_
  obtain⟨y,y1,y2⟩:=exists_between hx
  have yt:y≠⊤:=(y2.trans ENNReal.ofReal_lt_top).ne
  refine y1.trans_le ?_
  have yv:y.toReal<v0:=by rwa [←ENNReal.lt_ofReal_iff_toReal_lt yt]
  obtain⟨d,d0,hd⟩:=R.edge _ yv
  have l3:=((N1_cont.tendsto _).comp lim).eventually (lt_mem_nhds (show 1/2-d<N1 (X+FV.pos w τ) by rw[N]; linarith))
  refine le_liminf_of_le (by isBoundedDefault) ((l3.and s2).mono fun m hm=>?_)
  rw[hm.2.2]; refine le_add_right ?_
  rw[←ENNReal.ofReal_toReal yt]; exact ENNReal.ofReal_le_ofReal (hd _ hm.2.1.1 hm.1)
end FV
end
section
namespace FV
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
variable{D:Set Pt} {V:Cf→ℝ} {c v0:ℝ} {X:Cf}
lemma pos_jm:Measurable fun q:Wp×ℝ≥0=>FV.pos q.1 q.2:=by
 have h:Measurable (Function.uncurry fun(t:ℝ≥0) (w:Wp)=>FV.pos w t):=
  measurable_uncurry_of_continuous_of_measurable (fun w=>c_pos w) fun t=>m_pos t
 exact h.comp measurable_swap
lemma ex_jm {O:Set Cf} (hO:IsOpen O):Measurable fun q:Cf×Wp=>ex O q.1 q.2:=
 exit_m (f:=fun(q:Cf×Wp) t=>q.1+FV.pos q.2 t) (fun t=>measurable_fst.add ((m_pos t).comp measurable_snd)) (fun q=>continuous_const.add (c_pos q.2)) hO
lemma he_jm {O:Set Cf} (hO:IsOpen O):MeasurableSet {q:Cf×Wp | ∃t,q.1+FV.pos q.2 t∉O}:=by
 have h:=fun n:ℕ=>hit_m (f:=fun(q:Cf×Wp) t=>q.1+FV.pos q.2 t) (fun t=>measurable_fst.add ((m_pos t).comp measurable_snd)) (fun q=>continuous_const.add (c_pos q.2)) hO (n:ℝ≥0)
 convert MeasurableSet.iUnion h using 1
 ext q; simp only[mem_setOf_eq,mem_iUnion]
 constructor
 ·rintro⟨t,ht⟩; obtain⟨n,hn⟩:=exists_nat_ge t; exact⟨n,t,hn,ht⟩
 ·rintro⟨n,t,-,ht⟩; exact⟨t,ht⟩
lemma XT_jm (hD:IsOpen D):Measurable fun q:Cf×Wp=>XT D q.1 q.2:=
 measurable_fst.add (pos_jm.comp (measurable_snd.prodMk (ex_jm (D3_open hD))))
lemma gd_jm (hD:IsOpen D):MeasurableSet {q:Cf×Wp | gd D q.1 q.2}:=by
 have Oo:IsOpen {Y:Cf | N1 Y<1/2}:=isOpen_lt N1_cont continuous_const
 have e:{q:Cf×Wp | gd D q.1 q.2}=({q | ∃t,q.1+FV.pos q.2 t∉{Y:Cf | N1 Y<1/2}}∩{q | ex {Y:Cf | N1 Y<1/2} q.1 q.2≤ ex (D3 D) q.1 q.2})ᶜ:=by
  ext q; simp only[mem_setOf_eq,mem_compl_iff,mem_inter_iff,not_and]
  have cl:IsClosed {t | q.1+FV.pos q.2 t∉{Y:Cf | N1 Y<1/2}}:=Oo.isClosed_compl.preimage (continuous_const.add (c_pos q.2))
  constructor
  ·intro h h1 h2
   exact cl.csInf_mem h1 (OrderBot.bddBelow _) (h _ h2)
  ·intro h t ht
   by_contra hc
   exact h ⟨t,hc⟩ ((csInf_le (OrderBot.bddBelow _) hc).trans ht)
 rw[e]
 exact((he_jm Oo).inter (measurableSet_le (ex_jm Oo) (ex_jm (D3_open hD)))).compl
open Classical in
noncomputable def dd (D:Set Pt) (Z:Cf):Fin 3:=if Z 0∉D then 0 else if Z 1∉D then 1 else 2
lemma dd_eq {Z:Cf} {i:Fin 3} (h:Z i∉D) (h2:∀j,j≠i→ Z j∈D):dd D Z=i:=by
 unfold dd
 obtain rfl | rfl | rfl:i=0∨i=1∨i=2:=by omega
 ·rw[if_pos h]
 ·rw[if_neg (not_not.2 (h2 0 (by decide))),if_pos h]
 ·rw[if_neg (not_not.2 (h2 0 (by decide))),if_neg (not_not.2 (h2 1 (by decide)))]
noncomputable def nw (D:Set Pt) (Z:Cf) (r:Fin 2):Cf:=cpy Z (dd D Z) ((dd D Z).succAbove r)
lemma nw_m (hD:IsOpen D):Measurable fun q:Cf×Fin 2=>nw D q.1 q.2:=by
 classical
 have md:Measurable (dd D):=by
  have a:∀i:Fin 3,MeasurableSet {Z:Cf | Z i∉D}:=fun i=>(measurable_pi_apply i hD.measurableSet).compl
  exact Measurable.ite (a 0) measurable_const (Measurable.ite (a 1) measurable_const measurable_const)
 have mc:∀(i:Fin 3) (r:Fin 2),Measurable fun Z:Cf=>cpy Z i (i.succAbove r):=fun i r=>by
  refine measurable_pi_lambda _ fun l=>?_
  by_cases h:l=i
  ·subst h; simpa[cpy] using measurable_pi_apply (l.succAbove r)
  ·simpa[cpy,h] using measurable_pi_apply l
 have big:Measurable fun q:(Fin 3×Fin 2)×Cf=>cpy q.2 q.1.1 (q.1.1.succAbove q.1.2):=measurable_from_prod_countable_right fun p=>mc p.1 p.2
 exact big.comp (((md.comp measurable_fst).prodMk measurable_snd).prodMk measurable_fst)
abbrev Eg:=Wp×Fin 2
noncomputable def μR:Measure (Fin 2):=(2:ℝ≥0∞)⁻¹•Measure.count
instance:IsProbabilityMeasure μR:=⟨by unfold μR; simp[Measure.count_apply]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
noncomputable abbrev κE:Measure Eg:=μW.prod μR
lemma μR_int (f:Fin 2→ℝ≥0∞):∫⁻ r,f r∂μR=2⁻¹*(f 0+f 1):=by unfold μR; rw[lintegral_smul_measure,lintegral_count,tsum_fintype,Fin.sum_univ_two]; rfl
noncomputable def stg (D:Set Pt) (X:Cf) (e:Eg):Cf:=nw D (XT D X e.1) e.2
lemma stg_m (hD:IsOpen D):Measurable fun q:Cf×Eg=>stg D q.1 q.2:=
 (nw_m hD).comp (((XT_jm hD).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd))
open Classical in
noncomputable def Fe (D:Set Pt) (V:Cf→ℝ) (v0:ℝ) (X:Cf):ℝ≥0∞:=if X∈UU D then ENNReal.ofReal (V X) else ENNReal.ofReal v0
variable(R:Sys D V c v0)
include R
lemma Sys.Fe_m:Measurable (Fe D V v0):=by
 classical
 have:ContinuousOn (fun X=>ENNReal.ofReal (V X)) (UU D):=fun X hX=>by
  obtain⟨g,l,h,-⟩:=R.dr X hX
  exact(ENNReal.continuous_ofReal.continuousAt.comp h.cd.continuousAt).continuousWithinAt
 have h:=this.measurable_piecewise (g:=fun _=>ENNReal.ofReal v0) continuousOn_const R.uo.measurableSet
 exact h
lemma Sys.Fe_le {Y:Cf} (h:Y∈D3 D):Fe D V v0 Y≤ENNReal.ofReal (V Y):=by
 unfold Fe; split_ifs with h1
 ·exact le_rfl
 ·exact ENNReal.ofReal_le_ofReal (R.high Y h (not_lt.1 fun h2=>h1 ⟨h,h2⟩))
omit R in
lemma nw_mem {Z:Cf} {i:Fin 3} (h2:∀j,j≠i→ Z j∈D) (h:Z i∉D) (r:Fin 2):nw D Z r∈D3 D:=by
 unfold nw; rw[dd_eq h h2]
 intro l
 by_cases hl:l=i
 ·subst hl; simpa[cpy] using h2 _ (Fin.succAbove_ne _ r)
 ·simpa[cpy,hl] using h2 l hl
noncomputable def Gs (D:Set Pt) (V:Cf→ℝ) (c v0:ℝ) (X:Cf) (e:Eg) (y:ℝ≥0∞):ℝ≥0∞:=
 open Classical in if X∈UU D∧gd D X e.1 then ENNReal.ofReal (c*ex (D3 D) X e.1)+y else ENNReal.ofReal v0
theorem Sys.Gs_int (hX:X∈UU D):∫⁻ e,Gs D V c v0 X e (Fe D V v0 (stg D X e))∂κE≤ENNReal.ofReal (V X):=by
 obtain⟨H,mH,h1,h2⟩:=R.stage hX
 have m:Measurable fun e:Eg=>Gs D V c v0 X e (Fe D V v0 (stg D X e)):=by
  unfold Gs
  refine Measurable.ite ?_ ?_ measurable_const
  ·have:MeasurableSet {e:Eg | gd D X e.1}:=(gd_jm R.op).preimage (measurable_const.prodMk measurable_fst)
   simpa[hX] using this
  ·exact(ENNReal.measurable_ofReal.comp ((((ex_jm (D3_open R.op)).comp (measurable_const.prodMk measurable_fst)).coe_nnreal_real).const_mul c)).add
    (R.Fe_m.comp ((stg_m R.op).comp (measurable_const.prodMk measurable_id)))
 rw[lintegral_prod _ m.aemeasurable]
 refine(lintegral_mono_ae ?_).trans h2
 filter_upwards[h1,R.ok hX.1] with w a ⟨he,bef,i,f1,f2,f3⟩
 refine le_trans ?_ a
 unfold S1 Gs
 by_cases g:gd D X w
 ·simp only[hX,g,and_self,if_true]
  have n:N1 (XT D X w)<1/2:=g _ le_rfl
  have o:XT D X w i∉D:=fun h=>by rw[R.op.frontier_eq] at f1; exact f1.2 h
  have J:=(R.term _ i f1 f2 f3 n).2 (i.succAbove 0) (i.succAbove 1) (Fin.succAbove_ne _ _).symm (Fin.succAbove_ne _ _).symm (fun h=>by simpa using Fin.succAbove_right_injective h)
  rw[μR_int]
  have e:∀r,stg D X (w,r)=cpy (XT D X w) i (i.succAbove r):=fun r=>by unfold stg nw; rw[dd_eq o f3]
  have b:∀r,Fe D V v0 (stg D X (w,r))≤ENNReal.ofReal (V (cpy (XT D X w) i (i.succAbove r))):=fun r=>by have:=R.Fe_le (nw_mem f3 o r); rw[show nw D (XT D X w) r=_ from e r] at this; rwa [e r]
  set A:=ENNReal.ofReal (c*ex (D3 D) X w)
  calc
   _≤2⁻¹*((A+ENNReal.ofReal (V (cpy (XT D X w) i (i.succAbove 0))))+(A+ENNReal.ofReal (V (cpy (XT D X w) i (i.succAbove 1))))):=by gcongr; exacts [b 0,b 1]
   _=2⁻¹*(ENNReal.ofReal (V (cpy (XT D X w) i (i.succAbove 0))+V (cpy (XT D X w) i (i.succAbove 1))))+A:=by
    rw[ENNReal.ofReal_add (R.pos _).le (R.pos _).le]
    have:(2⁻¹:ℝ≥0∞)*(A+A)=A:=by rw[←two_mul,←mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_mul]
    conv_rhs=>rw[←this]
    ring
   _≤_:=by
    gcongr
    rw[show(2⁻¹:ℝ≥0∞)=ENNReal.ofReal (1/2) by rw[one_div,ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num,←ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal J
 ·simp only[hX,g,and_false,if_false]
  simp
end FV
end
section
namespace FV
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
variable{D:Set Pt} {V:Cf→ℝ} {c v0:ℝ} {X:Cf}
abbrev OO:=ℕ→ Eg
noncomputable def PP:Measure OO:=Measure.infinitePi fun _=>κE
instance:IsProbabilityMeasure PP:=by unfold PP; infer_instance
def cs (q:Eg×OO):OO:=fun n=>Nat.casesOn n q.1 q.2
lemma cs_m:Measurable cs:=by
 refine measurable_pi_lambda _ fun n=>?_
 cases n
 ·exact measurable_fst
 ·exact(measurable_pi_apply _).comp measurable_snd
lemma cs_mp:(κE.prod PP).map cs=PP:=by
 symm; unfold PP
 refine(Measure.eq_infinitePi _ fun s t ht=>?_).symm
 classical
 set u:ℕ→ Set Eg:=fun n=>if n∈s then t n else univ with hu
 have mu:∀n,MeasurableSet (u n):=fun n=>by simp only[hu]; split_ifs with h; exacts [ht n,MeasurableSet.univ]
 rw[Measure.map_apply cs_m (MeasurableSet.pi s.countable_toSet fun i _=>ht i)]
 set S:Finset ℕ:=s.preimage Nat.succ (Nat.succ_injective.injOn) with hS
 have e:cs ⁻¹' ((s:Set ℕ).pi t)=u 0 ×ˢ ((S:Set ℕ).pi fun n=>t (n+1)):=by
  ext ⟨a,b⟩
  simp only[mem_preimage,Set.mem_pi,mem_prod,hS,Finset.coe_preimage,Finset.mem_coe]
  constructor
  ·intro h
   refine⟨?_,fun n hn=>h _ hn⟩
   simp only[hu]; split_ifs with h0
   ·exact h 0 h0
   ·trivial
  ·rintro⟨h1,h2⟩ n hn
   cases n with
   | zero=>simp only[hu,hn,if_true] at h1; exact h1
   | succ n=>exact h2 n hn
 rw[e,Measure.prod_prod,Measure.infinitePi_pi _ (fun i _=>ht _)]
 have p1:∀n,κE (u n)=if n∈s then κE (t n) else 1:=fun n=>by simp only[hu]; split_ifs<;>simp
 obtain⟨N,hN⟩:∃N,∀i∈s,i<N:=⟨s.sup id+1,fun i hi=>Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi)⟩
 have q1:(∏i∈s,κE (t i)) =∏i∈Finset.range (N+1),if i∈s then κE (t i) else 1:=by rw[Finset.prod_ite_mem,Finset.inter_eq_right.2 fun i hi=>Finset.mem_range.2 ((hN i hi).trans N.lt_succ_self)]
 have q2:(∏i∈S,κE (t (i+1))) =∏i∈Finset.range N,if i+1∈s then κE (t (i+1)) else 1:=by
  have:∀i,i+1∈s↔i∈S:=fun i=>by simp[hS]
  simp only[this]
  rw[Finset.prod_ite_mem,Finset.inter_eq_right.2 fun i hi=>Finset.mem_range.2 (by have:=hN _ ((this i).2 hi); omega)]
 rw[q1,q2,Finset.prod_range_succ',p1,mul_comm]
lemma lint_cs {f:OO→ℝ≥0∞} (hf:Measurable f):∫⁻ ω,f ω∂PP=∫⁻ e,∫⁻ ω,f (cs (e,ω))∂PP∂κE:=by
 conv_lhs=>rw[←cs_mp]
 rw[lintegral_map hf cs_m]
 exact lintegral_prod _ (hf.comp cs_m).aemeasurable
lemma ae_cs {p:OO→ Prop} (hp:MeasurableSet {ω | p ω}) (h:∀ᵐ e∂κE,∀ᵐ ω∂PP,p (cs (e,ω))):∀ᵐ ω∂PP,p ω:=by
 rw[←cs_mp,ae_map_iff cs_m.aemeasurable hp]
 exact(Measure.ae_prod_iff_ae_ae (hp.preimage cs_m)).2 h
noncomputable def Xn (D:Set Pt) (x:Cf):ℕ→ OO→ Cf
 | 0,_=>x
 | n+1,ω=>stg D (Xn D x n ω) (ω n)
lemma Xn_cs (x:Cf) (e:Eg) (ω:OO):∀n,Xn D x (n+1) (cs (e,ω))=Xn D (stg D x e) n ω
 | 0=>rfl
 | n+1=>by
  show stg D (Xn D x (n+1) (cs (e,ω))) (ω n)=_
  rw[Xn_cs x e ω n]; rfl
lemma Xn_jm (hD:IsOpen D):∀n,Measurable fun q:Cf×OO=>Xn D q.1 n q.2
 | 0=>measurable_fst
 | n+1=>(stg_m hD).comp ((Xn_jm hD n).prodMk ((measurable_pi_apply n).comp measurable_snd))
noncomputable def Jp (D:Set Pt) (V:Cf→ℝ) (c v0:ℝ):ℕ→ Cf→ OO→ℝ≥0∞
 | 0,x,_=>Fe D V v0 x
 | n+1,x,ω=>Gs D V c v0 x (ω 0) (Jp D V c v0 n (stg D x (ω 0)) fun m=>ω (m+1))
variable(R:Sys D V c v0)
include R
lemma Sys.Gs_m {α:Type*} [MeasurableSpace α] {f:α→ Cf} {g:α→ Eg} {y:α→ℝ≥0∞} (hf:Measurable f) (hg:Measurable g) (hy:Measurable y) :
  Measurable fun a=>Gs D V c v0 (f a) (g a) (y a):=by
 unfold Gs
 have k:=hf.prodMk (measurable_fst.comp hg)
 refine Measurable.ite ((R.uo.measurableSet.preimage hf).inter ((gd_jm R.op).preimage k)) ?_ measurable_const
 exact(ENNReal.measurable_ofReal.comp (((ex_jm (D3_open R.op)).comp k).coe_nnreal_real.const_mul c)).add hy
lemma Sys.Jp_m:∀n,Measurable fun q:Cf×OO=>Jp D V c v0 n q.1 q.2
 | 0=>R.Fe_m.comp measurable_fst
 | n+1=>by
  have a:Measurable fun q:Cf×OO=>q.2 0:=(measurable_pi_apply 0).comp measurable_snd
  refine R.Gs_m measurable_fst a ((Sys.Jp_m n).comp (((stg_m R.op).comp (measurable_fst.prodMk a)).prodMk ?_))
  exact measurable_pi_lambda _ fun m=>(measurable_pi_apply (m+1)).comp measurable_snd
lemma Sys.Jp_int:∀n x,∫⁻ ω,Jp D V c v0 n x ω∂PP≤Fe D V v0 x
 | 0,x=>by simp[Jp]
 | n+1,x=>by
  have mj:Measurable fun ω=>Jp D V c v0 (n+1) x ω:=(R.Jp_m (n+1)).comp (measurable_const.prodMk measurable_id)
  rw[lint_cs mj]
  have h:∀e:Eg,∫⁻ ω,Jp D V c v0 (n+1) x (cs (e,ω))∂PP≤Gs D V c v0 x e (Fe D V v0 (stg D x e)):=fun e=>by
   show∫⁻ ω,Gs D V c v0 x e (Jp D V c v0 n (stg D x e) ω)∂PP≤_
   unfold Gs; split_ifs
   ·rw[lintegral_add_left measurable_const]
    have:=Sys.Jp_int n (stg D x e)
    simpa using by gcongr
   ·simp
  refine(lintegral_mono h).trans ?_
  by_cases hx:x∈UU D
  ·refine(R.Gs_int hx).trans ?_; unfold Fe; rw[if_pos hx]
  ·unfold Gs Fe; simp[hx]
omit R in
lemma Jp_low:∀(n:ℕ) (x:Cf) (ω:OO),
  (∀j<n,Xn D x j ω∈UU D∧gd D (Xn D x j ω) (ω j).1)→∑j∈Finset.range n,ENNReal.ofReal (c*ex (D3 D) (Xn D x j ω) (ω j).1)≤Jp D V c v0 n x ω
 | 0,x,ω,_=>by simp
 | n+1,x,ω,h=>by
  have e:ω=cs (ω 0,fun m=>ω (m+1)):=by ext1 m; cases m<;>rfl
  have s:∀j,Xn D x (j+1) ω=Xn D (stg D x (ω 0)) j fun m=>ω (m+1):=fun j=>by
   conv_lhs=>rw[e]
   exact Xn_cs _ _ _ _
  have i:=Jp_low n (stg D x (ω 0)) (fun m=>ω (m+1)) fun j hj=>by have:=h (j+1) (by omega); rwa [s] at this
  rw[Finset.sum_range_succ',add_comm]
  unfold Jp Gs; rw[if_pos (show x∈UU D∧gd D x (ω 0).1 from h 0 (by omega))]
  refine add_le_add le_rfl (le_trans (Finset.sum_le_sum fun j _=>?_) i)
  rw[s]
omit R in
lemma Jp_fail:∀(n:ℕ) (x:Cf) (ω:OO) (j:ℕ),j<n→¬ (Xn D x j ω∈UU D∧gd D (Xn D x j ω) (ω j).1)→ ENNReal.ofReal v0≤Jp D V c v0 n x ω
 | n+1,x,ω,0,_,h=>by
  unfold Jp Gs; rw[if_neg]; exact h
 | n+1,x,ω,j+1,hj,h=>by
  have e:ω=cs (ω 0,fun m=>ω (m+1)):=by ext1 m; cases m<;>rfl
  have s:Xn D x (j+1) ω=Xn D (stg D x (ω 0)) j fun m=>ω (m+1):=by
   conv_lhs=>rw[e]
   exact Xn_cs _ _ _ _
  rw[s] at h
  have i:=Jp_fail n (stg D x (ω 0)) (fun m=>ω (m+1)) j (by omega) h
  unfold Jp Gs; split_ifs
  ·exact i.trans le_add_self
  ·exact le_rfl
theorem Sys.main {x:Cf} (hx:x∈UU D) (hv:V x<v0) :
  ¬∀ᵐ ω∂PP,Tendsto (fun n=>∑j∈Finset.range n,(ex (D3 D) (Xn D x j ω) (ω j).1:ℝ)) atTop atTop:=by
 intro H
 have mm:∀n,Measurable fun ω=>Jp D V c v0 n x ω:=fun n=>(R.Jp_m n).comp (measurable_const.prodMk measurable_id)
 have F:∫⁻ ω,liminf (fun n=>Jp D V c v0 n x ω) atTop∂PP≤ENNReal.ofReal (V x):=by
  refine(lintegral_liminf_le (u:=atTop) mm).trans ?_
  refine liminf_le_of_le (by isBoundedDefault) fun b hb=>?_
  obtain⟨n,hn⟩:=hb.exists
  refine hn.trans ((R.Jp_int n x).trans ?_); unfold Fe; rw[if_pos hx]
 have L:ENNReal.ofReal v0≤∫⁻ ω,liminf (fun n=>Jp D V c v0 n x ω) atTop∂PP:=by
  have:ENNReal.ofReal v0=∫⁻ _,ENNReal.ofReal v0∂PP:=by simp
  rw[this]; refine lintegral_mono_ae ?_
  filter_upwards[H] with ω h
  by_cases g:∀j,Xn D x j ω∈UU D∧gd D (Xn D x j ω) (ω j).1
  ·refine le_liminf_of_le (by isBoundedDefault) ?_
   filter_upwards[h.eventually_ge_atTop (v0/c)] with n hn
   refine le_trans ?_ (Jp_low n x ω fun j _=>g j)
   rw[←ENNReal.ofReal_sum_of_nonneg fun j _=>mul_nonneg R.c0.le (NNReal.coe_nonneg _),←Finset.mul_sum]
   refine ENNReal.ofReal_le_ofReal ?_
   rwa [div_le_iff₀' R.c0] at hn
  ·push Not at g
   obtain⟨j,hj⟩:=g
   refine le_liminf_of_le (by isBoundedDefault) ((eventually_gt_atTop j).mono fun n hn=>Jp_fail n x ω j hn fun h=>hj h.1 h.2)
 exact absurd (L.trans F) (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff R.v00).2 hv))
theorem Sys.all_ok {x:Cf} (hx:x∈D3 D):∀ᵐ ω∂PP,∀n,Xn D x n ω∈D3 D∧okS D (Xn D x n ω) (ω n).1:=by
 let Q:Set (Cf×Wp):={q | q.1∈D3 D}∩({q | ∃t,q.1+FV.pos q.2 t∉D3 D} ∩
  ⋃i:Fin 3,({q | XT D q.1 q.2 i∈frontier D}∩{q | XT D q.1 q.2 i≠0})∩⋂j:Fin 3,{q | j≠i→ XT D q.1 q.2 j∈D})
 have mc:∀i,Measurable fun q:Cf×Wp=>XT D q.1 q.2 i:=fun i=>(measurable_pi_apply i).comp (XT_jm R.op)
 have mQ:MeasurableSet Q:=by
  refine((D3_open R.op).measurableSet.preimage measurable_fst).inter ((he_jm (D3_open R.op)).inter (MeasurableSet.iUnion fun i=>MeasurableSet.inter ((isClosed_frontier.measurableSet.preimage (mc i)).inter ((measurableSet_singleton (0:Pt)).compl.preimage (mc i))) (MeasurableSet.iInter fun j=>?_)))
  by_cases h:j=i
  ·simp[h]
  ·have:{q:Cf×Wp | j≠i→ XT D q.1 q.2 j∈D}=(fun q:Cf×Wp=>XT D q.1 q.2 j) ⁻¹' D:=by ext q; simp[h]
   rw[this]; exact R.op.measurableSet.preimage (mc j)
 have e:∀X w,(X,w)∈Q↔X∈D3 D∧okS D X w:=fun X w=>by
  simp only[Q,okS,mem_inter_iff,mem_setOf_eq,mem_iUnion,mem_iInter]
  constructor
  ·rintro⟨a,b,i,⟨c1,c2⟩,c3⟩
   refine⟨a,b,fun t ht=>?_,i,c1,c2,c3⟩
   by_contra h; exact absurd (csInf_le (OrderBot.bddBelow _) h) (not_le.2 ht)
  ·rintro⟨a,b,-,i,c1,c2,c3⟩; exact⟨a,b,i,⟨c1,c2⟩,c3⟩
 rw[ae_all_iff]
 have key:∀n x,x∈D3 D→∀ᵐ ω∂PP,(Xn D x n ω,(ω n).1)∈Q:=by
  intro n
  have mS:∀x,MeasurableSet {ω:OO | (Xn D x n ω,(ω n).1)∈Q}:=fun x=>
   mQ.preimage (((Xn_jm R.op n).comp (measurable_const.prodMk measurable_id)).prodMk (measurable_fst.comp (measurable_pi_apply n)))
  have fs:∀x∈D3 D,∀ᵐ e∂κE,x∈D3 D∧okS D x e.1:=fun x hx=>
   (Measure.quasiMeasurePreserving_fst.ae (R.ok hx)).mono fun e h=>⟨hx,h⟩
  induction n with
  | zero=>
   intro x hx
   refine ae_cs (mS x) ((fs x hx).mono fun a ha=>Eventually.of_forall fun ω=>(e _ _).2 ha)
  | succ n ih=>
   intro x hx
   refine ae_cs (mS x) ((fs x hx).mono fun a ha=>?_)
   obtain⟨-,-,-,i,f1,-,f3⟩:=ha
   have o:XT D x a.1 i∉D:=fun h=>by rw[R.op.frontier_eq] at f1; exact f1.2 h
   filter_upwards[ih (fun x=>mQ.preimage (((Xn_jm R.op n).comp (measurable_const.prodMk measurable_id)).prodMk (measurable_fst.comp (measurable_pi_apply n)))) (stg D x a) (nw_mem f3 o a.2)] with ω hω
   rw[Xn_cs]; exact hω
 exact fun n=>(key n x hx).mono fun ω h=>(e _ _).1 h
end FV
end
section
namespace FV
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open Burdzy (ν Pth pre_ν)
variable{D:Set Pt} {V:Cf→ℝ} {c v0:ℝ} {X:Cf}
lemma ev_mp (j:ℕ):MeasurePreserving (fun ω:OO=>ω j) PP κE:=measurePreserving_eval_infinitePi _ j
lemma cr_mp (j:ℕ) (p:Fin 3×Fin 3):MeasurePreserving (fun ω:OO=>(ω j).1 p) PP ν:=
 (measurePreserving_eval (fun _=>ν) p).comp (measurePreserving_fst.comp (ev_mp j))
lemma br_ok (j:ℕ) (p:Fin 3×Fin 3):IsBrownianReal (fun t (ω:OO)=>((ω j).1 p).1 t) PP where
 hasLaw I:=(pre_ν.hasLaw I).comp (cr_mp j p).hasLaw
 cont:=Eventually.of_forall fun ω=>((ω j).1 p).2
lemma ii_pull {α β ι:Type*} [Fintype ι] {γ:ι→ Type*} [∀i,MeasurableSpace (γ i)] [MeasurableSpace α] [MeasurableSpace β] {a:Measure α} {b:Measure β}
  [IsProbabilityMeasure a] [IsProbabilityMeasure b] {f:α→β} (m:MeasurePreserving f a b)
  {Z:(i:ι)→β→γ i} (mZ:∀i,Measurable (Z i)) (h:iIndepFun Z b):iIndepFun (fun i ω=>Z i (f ω)) a:=by
 refine(iIndepFun_iff_map_fun_eq_pi_map fun i=>((mZ i).comp m.measurable).aemeasurable).2 ?_
 rw[iIndepFun_iff_map_fun_eq_pi_map fun i=>(mZ i).aemeasurable] at h
 have e:∀i,a.map (fun ω=>Z i (f ω))=b.map (Z i):=fun i=>by rw[←m.map_eq,Measure.map_map (mZ i) m.measurable]; rfl
 rw[show(fun i=>a.map (Z i∘f))=fun i=>b.map (Z i) from funext e,←h]
 rw[←m.map_eq,Measure.map_map (measurable_pi_lambda _ mZ) m.measurable]; rfl
lemma ind_B:iIndepFun (fun(q:ℕ×Fin 3×Fin 3) (ω:OO)=>(ω q.1).1 q.2) PP:=by
 refine iIndepFun_uncurry' (X:=fun(j:ℕ) (p:Fin 3×Fin 3) (ω:OO)=>(ω j).1 p) (fun j p=>(cr_mp j p).measurable) ?_ fun j=>?_
 ·exact iIndepFun_infinitePi (P:=fun _:ℕ=>κE) (X:=fun _ e=>e.1) fun _=>measurable_fst
 ·have h:iIndepFun (fun(p:Fin 3×Fin 3) (w:Wp)=>w p) μW:=iIndepFun_pi (X:=fun _=>id) fun _=>aemeasurable_id
  have m:MeasurePreserving (fun ω:OO=>(ω j).1) PP μW:=measurePreserving_fst.comp (ev_mp j)
  exact ii_pull m measurable_pi_apply h
lemma ind_R:iIndepFun (fun(j:ℕ) (ω:OO)=>(ω j).2) PP:=
 iIndepFun_infinitePi (P:=fun _:ℕ=>κE) (X:=fun _ e=>e.2) fun _=>measurable_snd
lemma ind_BR:IndepFun (fun(ω:OO) j=>(ω j).1) (fun ω j=>(ω j).2) PP:=by
 obtain⟨w0⟩:Nonempty Wp:=(inferInstance:NeZero μW).out |> fun h=>by by_contra hc; rw[not_nonempty_iff] at hc; exact h (Measure.eq_zero_of_isEmpty _)
 let Y:ℕ→ Fin 2→ OO→ Eg:=fun j b ω=>if b=0 then((ω j).1,0) else(w0,(ω j).2)
 let Z:Fin 2→ Eg→ Eg:=fun b e=>if b=0 then(e.1,0) else(w0,e.2)
 have mZ:∀b,Measurable (Z b):=fun b=>by
  simp only[Z]; split_ifs
  ·exact measurable_fst.prodMk measurable_const
  ·exact measurable_const.prodMk measurable_snd
 have mY:∀j b,Measurable (Y j b):=fun j b=>(mZ b).comp (measurable_pi_apply j)
 have iZ:iIndepFun Z κE:=by
  rw[iIndepFun_iff_map_fun_eq_pi_map fun b=>(mZ b).aemeasurable]
  refine(Measure.pi_eq (μ:=fun b=>κE.map (Z b)) fun s hs=>?_).symm
  rw[Measure.map_apply (measurable_pi_lambda _ mZ) (MeasurableSet.univ_pi hs),Fin.prod_univ_two,Measure.map_apply (mZ 0) (hs 0),Measure.map_apply (mZ 1) (hs 1)]
  have e0:Z 0 ⁻¹' s 0=((fun w=>(w,(0:Fin 2))) ⁻¹' s 0) ×ˢ univ:=by ext ⟨a,b⟩; simp[Z]
  have e1:Z 1 ⁻¹' s 1=univ ×ˢ ((fun r=>(w0,r)) ⁻¹' s 1):=by ext ⟨a,b⟩; simp[Z]
  have e2:(fun(e:Eg) b=>Z b e) ⁻¹' (univ.pi s)=((fun w=>(w,(0:Fin 2))) ⁻¹' s 0) ×ˢ ((fun r=>(w0,r)) ⁻¹' s 1):=by ext ⟨a,b⟩; simp[Z,Set.mem_pi,Fin.forall_fin_two]
  rw[e0,e1,e2]; simp only[Measure.prod_prod,measure_univ,mul_one,one_mul]
 have iY:iIndepFun (fun(q:ℕ×Fin 2) ω=>Y q.1 q.2 ω) PP:=by
  refine iIndepFun_uncurry' mY ?_ fun j=>?_
  ·exact iIndepFun_infinitePi (P:=fun _:ℕ=>κE) (X:=fun _ e b=>Z b e) fun _=>measurable_pi_lambda _ mZ
  ·exact ii_pull (ev_mp j) mZ iZ
 have I:=indep_iSup_of_disjoint (fun q:ℕ×Fin 2=>(mY q.1 q.2).comap_le) iY (S:={q | q.2=0}) (T:={q | q.2=1}) (Set.disjoint_left.2 fun q a b=>by have:(0:Fin 2)=1:=a.symm.trans b; exact absurd this (by decide))
 rw[IndepFun_iff_Indep]
 refine indep_of_indep_of_le_left (indep_of_indep_of_le_right I ?_) ?_
 ·refine measurable_iff_comap_le.1 (@measurable_pi_lambda _ _ _ (_) _ _ fun j=>?_)
  have h:Measurable[MeasurableSpace.comap (Y j 1) inferInstance] (Y j 1):=comap_measurable _
  have h2:=h.mono (le_iSup₂ (f:=fun(q:ℕ×Fin 2) (_:q∈{q:ℕ×Fin 2 | q.2=1})=>MeasurableSpace.comap (fun ω=>Y q.1 q.2 ω) inferInstance) (j,1) rfl) le_rfl
  have h3:=(measurable_snd (α:=Wp) (β:=Fin 2)).comp h2
  exact h3
 ·refine measurable_iff_comap_le.1 (@measurable_pi_lambda _ _ _ (_) _ _ fun j=>?_)
  have h:Measurable[MeasurableSpace.comap (Y j 0) inferInstance] (Y j 0):=comap_measurable _
  have h2:=h.mono (le_iSup₂ (f:=fun(q:ℕ×Fin 2) (_:q∈{q:ℕ×Fin 2 | q.2=0})=>MeasurableSpace.comap (fun ω=>Y q.1 q.2 ω) inferInstance) (j,0) rfl) le_rfl
  have h3:=(measurable_fst (α:=Wp) (β:=Fin 2)).comp h2
  exact h3
open OMA.S_burdzy_fleming_viot_lipschitz_nonextinction in
theorem Sys.disproof (R:Sys D V c v0) (hc:IsConnected D) (hb:Bornology.IsBounded D) (hl:HasLipschitzBoundary (d:=2) D)
  {x:Cf} (hx:x∈UU D) (hv:V x<v0):¬ (type_of% @OMA.S_burdzy_fleming_viot_lipschitz_nonextinction.main):=by
 intro M
 have h:=M 2 1 D R.op hc hb hl OO inferInstance PP inferInstance x (fun j i t ω=>FV.pos (ω j).1 t i) (fun j ω=>(ω j).2) (fun j ω=>Xn D x j ω)
  (fun j ω=>ex (D3 D) (Xn D x j ω) (ω j).1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·refine R.main hx hv (h.mono fun ω hω=>?_)
  simpa using NNReal.tendsto_coe_atTop.2 hω
 ·exact fun j i c=>br_ok j (i,c)
 ·have:=ind_B.comp (fun _ (p:Pth)=>p.1) fun _=>measurable_subtype_coe
  exact this
 ·exact fun j=>measurable_snd.comp (measurable_pi_apply j)
 ·exact ind_R
 ·intro j i
  have m:MeasurePreserving (fun ω:OO=>(ω j).2) PP μR:=measurePreserving_snd.comp (ev_mp j)
  have e:=m.measure_preimage (measurableSet_singleton i).nullMeasurableSet
  refine e.trans ?_
  unfold μR; simp; norm_num
 ·have mf:Measurable fun(w:ℕ→ Wp) j i t=>FV.pos (w j) t i:=by
   refine measurable_pi_lambda _ fun j=>measurable_pi_lambda _ fun i=>measurable_pi_lambda _ fun t=>?_
   exact(measurable_pi_apply i).comp ((m_pos t).comp (measurable_pi_apply j))
  exact ind_BR.comp mf measurable_id
 ·exact fun j=>(ex_jm (D3_open R.op)).comp (((Xn_jm R.op j).comp (measurable_const.prodMk measurable_id)).prodMk (measurable_fst.comp (measurable_pi_apply j)))
 ·filter_upwards[R.all_ok hx.1] with ω hω
  refine⟨rfl,fun j=>?_⟩
  obtain⟨a,he,b,i,f1,-,f3⟩:=hω j
  have o:XT D (Xn D x j ω) (ω j).1 i∉D:=fun h=>by rw[R.op.frontier_eq] at f1; exact f1.2 h
  have e:Xn D x (j+1) ω=cpy (XT D (Xn D x j ω) (ω j).1) i (i.succAbove (ω j).2):=by
   show stg D _ _=_
   unfold stg nw; rw[dd_eq o f3]
  refine⟨a,fun s hs i=>b s hs i,i,o,fun l hl=>f3 l hl,?_,fun l hl=>?_⟩
  ·rw[e]; simp only[cpy,Function.update_self]; rfl
  ·rw[e]; simp only[cpy,Function.update_of_ne hl]; rfl
end FV
end
section
namespace FV
open Filter Topology Set MeasureTheory
variable{ε δ:ℝ} {G:Geo ε δ} {L hs:ℝ} {V:Cf→ℝ} {β c c1 c2:ℝ}
lemma nn_le_N1 (X:Cf) (i:Fin 3):nn (X i)≤N1 X:=by unfold N1; exact Finset.single_le_sum (f:=fun i=>nn (X i)) (fun i _=>by unfold nn; positivity) (Finset.mem_univ i)
theorem mkSys (S:Sml G L hs) (H:Score G L hs V β c c1 c2):Sys (Rm G L hs) V (c/2) (c1*Real.exp (β*(1/2*Real.log (1/2)))):=by
 have low:∀Y∈D3 (Rm G L hs),c1*Real.exp (β*(1/2*Real.log (N1 Y)))≤V Y:=fun Y hY=>H.low Y (fun i=>(hY i).1.cl) ⟨0,(hY 0).1⟩
 have c10:=H.c10; have β0:=H.β0
 refine⟨Rm_open S,Rm_bd S,fun h=>?_,Rm_null S,half_pos H.c0,by positivity,H.pos,fun X hX=>?_,fun X i h1 h2 h3 h4=>?_,fun v hv=>?_,fun Y hY h=>?_⟩
 ·have:=h.1.2 (by unfold zc; simp); simp at this
 ·obtain⟨g,l,a,b⟩:=H.drift X (fun i=>(hX.1 i).1) (by linarith[hX.2]); exact⟨g,l,a,by linarith⟩
 ·have d:Dd G L hs (X i):=by
   have q:=nn_le_N1 X i
   have q1:∀c,|X i c| < 1:=fun c=>by
    rw[←sq_lt_one_iff_abs_lt_one]
    have:X i c^2≤ nn (X i):=by unfold nn; fin_cases c<;>simp<;>nlinarith[sq_nonneg (X i 0),sq_nonneg (X i 1),sq_nonneg (X i 2)]
    linarith
   refine(Cl.or S (In_clo S (Rm_clo (frontier_subset_closure h1)).1 h2)).resolve_left fun h=>?_
   rw[(Rm_open S).frontier_eq] at h1
   exact h1.2 (Rm_mem.2 ⟨h,q1 0,q1 1,(abs_lt.1 (q1 2)).2⟩)
  exact⟨(H.cont X i d fun j hj=>(h3 j hj).1).mono fun Y hY i=>(hY.1 i).1,fun j k hij hik hjk=>H.jump X i j k hij hik hjk d (h3 j hij.symm).1 (h3 k hik.symm).1⟩
 ·have ct:ContinuousAt (fun s:ℝ=>c1*Real.exp (β*(1/2*Real.log s))) (1/2):=by
   have:ContinuousAt Real.log (1/2):=Real.continuousAt_log (by norm_num)
   fun_prop
  obtain⟨d,d0,hd⟩:=Metric.eventually_nhds_iff.1 (ct.eventually (lt_mem_nhds hv))
  refine⟨min d (1/4),by positivity,fun Y hY h=>?_⟩
  have m1:=min_le_left d (1/4); have m2:=min_le_right d (1/4)
  refine le_trans ?_ (low Y hY)
  rcases le_or_gt (N1 Y) (1/2) with h' | h'
  ·exact(hd (by rw[Real.dist_eq,abs_lt]; constructor<;>linarith)).le
  ·refine hv.le.trans ?_
   have:=Real.log_le_log (by norm_num) h'.le
   gcongr
 ·refine le_trans ?_ (low Y hY)
  have:=Real.log_le_log (by norm_num) h
  gcongr
theorem start (S:Sml G L hs) (H:Score G L hs V β c c1 c2) {v0:ℝ} (h0:0<v0):∃x∈UU (Rm G L hs),V x<v0:=by
 have β0:=H.β0; have c20:=H.c20
 have N:∀s:ℝ,N1 (fun _:Fin 3=>s•ez)=3*s^2:=fun s=>by unfold N1 nn; simp only[PiLp.smul_apply,ez0,ez1,ez2,Fin.sum_univ_three,smul_eq_mul]; ring
 have t:Tendsto (fun s:ℝ=>c2*Real.exp (β*(1/2*Real.log (3*s^2)))) (𝓝[>] 0) (𝓝 0):=by
  have a:Tendsto (fun s:ℝ=>3*s^2) (𝓝[>] 0) (𝓝[>] 0):=by
   refine tendsto_nhdsWithin_iff.2 ⟨?_,eventually_mem_nhdsWithin.mono fun s (hs:0<s)=>show 0<3*s^2 by positivity⟩
   have:Continuous fun s:ℝ=>3*s^2:=by fun_prop
   simpa using(this.tendsto 0).mono_left nhdsWithin_le_nhds
  have b:=((Real.tendsto_log_nhdsGT_zero.comp a).const_mul_atBot (show(0:ℝ)<1/2 by norm_num)).const_mul_atBot β0
  simpa using(Real.tendsto_exp_atBot.comp b).const_mul c2
 obtain⟨s,h1,h2,h3⟩:=((t.eventually (gt_mem_nhds h0)).and (Ioo_mem_nhdsGT (show(0:ℝ)<1/3 by norm_num))).exists
 obtain⟨a0,a1,a2⟩:=add_ez 0 s
 simp only[zero_add,PiLp.zero_apply] at a0 a1 a2
 have m:s•ez∈Rm G L hs:=Rm_mem.2 ⟨In.up S (by rw[a2]; exact h2),by rw[a0]; simp,by rw[a1]; simp,by rw[a2]; linarith⟩
 refine⟨fun _=>s•ez,⟨fun i=>m,?_⟩,?_⟩
 ·rw[N]; nlinarith
 ·refine(H.up _ (fun i=>m.1.cl) ⟨0,m.1⟩).trans_lt ?_
  rw[N]; exact h1
theorem disproof:¬ (type_of% @OMA.S_burdzy_fleming_viot_lipschitz_nonextinction.main):=by
 obtain⟨P,δ,G,hs,S,V,β,c,c1,c2,H⟩:=exists_score
 have R:=mkSys S H
 obtain⟨x,h1,h2⟩:=start S H R.v00
 exact R.disproof (Rm_conn S) (Rm_bdd S) (Rm_lip S) h1 h2
end FV
end
theorem OMA.disproof : ¬ (type_of% @OMA.S_burdzy_fleming_viot_lipschitz_nonextinction.main) := FV.disproof
