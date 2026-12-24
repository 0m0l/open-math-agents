import FormalConjectures.ErdosProblems.«19»
open Finset Real Function
open Nat (ceil floor)
open Fin (last snoc)
open Sum (inl inr)
open scoped Classical BigOperators Finset
open Finset renaming mem_filter->Y,univ->I,mem_univ->Z0,mem_singleton->Z2,mem_inter->Z4,card_image_of_injective->Z7,mem_image->Z9,disjoint_left->Za,sum_congr->Zb,mem_insert->Zd,card_le_card->Zf,mem_union_left->Zg,filter_subset->Zh,card_union_of_disjoint->Zj,mem_biUnion->Zk,sum_le_sum->Zl,card_erase_of_mem->Zm,card_sdiff_add_card_eq_card->Zn,card_filter_add_card_filter_not->Zo,mem_union_right->Zp,inter_subset_left->Zq,mem_insert_self->Zu,card_pos->Zv,card_union_le->Zw,eq_empty_iff_forall_notMem->Zx,not_disjoint_iff_nonempty_inter->Zy,mem_sdiff->Y0,card_sdiff_add_card_inter->Y1,card_univ->Y2,mem_image_of_mem->Y4,inter_subset_right->Y5,subset_univ->Y6,mem_union->Y9,sum_add_distrib->Yg,mem_erase->Yh,exists_subset_card_eq->Yi,mem_product->Ym,card_insert_of_notMem->Yn,card_filter->Yo,sdiff_subset->Yq,card_pair->Yr,sum_const->Ys,card_image_le->Yt,card_le_univ->Yv,card_product->Yx,mul_sum->Yz,nonempty_iff_ne_empty->W0,mem_insert_of_mem->W3,subset_union_left->W4,card_biUnion_le->W6,pair_comm->Wf,union_subset->Wg,inter_comm->Wj,singleton_subset_iff->Wk,card_biUnion->Wr,sum_filter->Wu,biUnion_subset->Ww,disjoint_iff_inter_eq_empty->Wy,insert_subset->Wz,sdiff_subset_sdiff->J1,card_bij->J3,sum_comm->J4,disjoint_right->J7,card_insert_le->J8,mem_singleton_self->Jc,mem_powerset->Jd,erase_subset->Je,card_eq_zero->Jf,mem_coe->Jg,sum_mul->Jh,sum_nonneg->Jn,sum_sub_distrib->Jo,union_empty->Jr,empty_subset->Jt,card_empty->Jv,mem_powersetCard->Jw,subset_insert->Jz,card_image_of_injOn->Q1,subset_union_right->Q3,inter_univ->Q4,card_singleton->Q5,forall_mem_image->Qa,biUnion_insert->Qe,sum_boole->Qg,sum_union->Qh,sum_insert->Qk,mem_range->Qp,notMem_empty->Qu,filter_congr->Qw,mem_attach->Qy
open _root_ renaming Disjoint->F,mul_le_mul_of_nonneg_left->Z3,DecidableEq->Z5,congrArg->Z8,absurd->Zc,div_le_iff₀->Ze,mul_le_mul_of_nonneg_right->Zi,le_div_iff₀->Zr,DecidablePred->Zs,dif_pos->Zz,mul_comm->Y8,lt_of_lt_of_le->Ya,abs_le->Yb,true_and->Yc,sq_nonneg->Yd,mul_nonneg->Ye,le_max_right->Yj,div_le_div_of_nonneg_right->Yk,sq_pos_of_pos->Yl,le_max_left->Yp,Fintype->W2,mul_assoc->W8,min_le_left->W9,le_trans->We,mul_le_mul->Wi,min_le_right->Wl,pow_pos->Wn,div_le_div_of_nonneg_left->Wq,mul_pos->Wv,max_le_iff->Wx,nsmul_eq_mul->Jk,lt_min->Jl,dif_neg->Jm,pow_nonneg->Jp,le_min_iff->Jq,sub_nonneg->Jx,div_le_one->Jy,lt_of_le_of_lt->Q6,add_le_add->Q7,lt_of_le_of_ne->Q9,add_comm->Qd,le_antisymm->Qf,abs_of_nonneg->Qi,div_nonneg->Qj,add_mul->Qn,div_pos->Qq,mul_add->Qr,abs_sub_le->X0
open Real renaming exp->Z6,sqrt->Y3,exp_add->W5,exp_pos->Wm,exp_le_exp->Wp,sqrt_nonneg->J2,sq_sqrt->Jj,sqrt_le_sqrt->Js,mul_self_sqrt->Q0,sqrt_pos->Q2,exp_neg->Q8,sqrt_sq->Qc
open Fintype renaming card_fin->Zt
open _root_.Nat renaming cast_nonneg->Y7,cast_sub->Yf,sub_one_lt_floor->Yu,cast_sum->Yy,le_ceil->W1,mul_le_mul_left->W7,cast_one->Wh,floor_le->Wt,factorial->J0,cast_add->J5,cast_le->J6,cast_pos->J9,cast_mul->Ji,add_le_add->Qb,cast_zero->Qv,cast_ofNat->Qz,cast_lt->X1
open _root_.Fin renaming lastCases->Yw,ext->Ja,last->Qx,elim0->X2
open _root_.Subtype renaming ext->Jb,val->Ju
open Prod renaming ext->Qo
open _root_.List renaming mem_cons->Qt
namespace E
noncomputable section
abbrev J:=Real
abbrev O:=Finset
abbrev Z1:=SimpleGraph
lemma Di{α β:Type*}[Z5 α][Z5 β](A:O α)(B:O β)(P:α->β->Prop) :∑ a∈A,(B.filter (λ b=>P a b)).card =
  ∑ b∈B,(A.filter (λ a=>P a b)).card:=by
 simp_rw [Yo];exact J4
lemma Hn{n:ℕ}{S T:O (Fin n)}(b:F S T)(P:Fin n × Fin n->Prop) :(((S ×ˢ T).filter P).image (λ p=>({p.1,p.2}:O (Fin n)))).card = ((S ×ˢ T).filter P).card:=by
 refine Q1 (λ p d q c a=>?_);have hp':=Ym.1 (Y.1 (Jg.1 d)).1;have hq':=Ym.1 (Y.1 (Jg.1 c)).1;have h1:p.1∈({q.1,q.2}:O (Fin n)):=a ▸ Zu _ _;have h2:p.2∈({q.1,q.2}:O (Fin n)):=a ▸ W3 (Jc _);rcases Zd.1 h1 with h1 | h1
 .
  rcases Zd.1 h2 with h2 | h2
  . exact Zc (h2 ▸ hq'.1) (J7.1 b hp'.2)
  . exact Qo h1 (Z2.1 h2)
 . exact Zc (Z2.1 h1 ▸ hp'.1) (J7.1 b hq'.2)
lemma B0{α:Type*}[Z5 α]{A B:O α}(h:B⊆A) :((A\B).card:J)=(#A:J)-(#B:J):=by
 have a:((A\B).card:J)+(#B:J)=(#A:J):=by exact_mod_cast Zn h
 linarith only[a]
lemma B8{n:ℕ}(A:O (Fin n)):(#A:J)<=(n:J):=by exact_mod_cast (Yv A).trans_eq (Zt n)
lemma AC{α:Type*}{A B:O α}(h:A⊆B):(#A:J)<=(#B:J):=by exact_mod_cast Zf h
lemma BF{α:Type*}[Z5 α](A B:O α) :((A∪B).card:J)<=(#A:J)+(#B:J):=by exact_mod_cast Zw A B
lemma Bt{α β:Type*}[Z5 α][Z5 β]
  {A:O α} {B:O β} (f:α->β)
  (g:∀ a∈A,f a∈B)
  (i:∀ c∈A,∀ b∈A,f c=f b->c=b):#A<=#B:=
 card_le_card_of_injOn f (λ a j=>Jg.2 (g a (Jg.1 j)))
  (λ c e b d h=>i c (Jg.1 e) b (Jg.1 d) h)
lemma Ig{t ρ m c:J}(e:0<=t)(f:0<=ρ)(h:0<=m)(i:0 < c)(b:2*(ρ*m+t/3)<=c) :2*Z6 (-t^2/(2*(ρ*m+t/3)))<=2*Z6 (-t^2/c):=by
 by_cases a : t=0
 . simp[a]
 .
  have g:0 < t:=Q9 e (Ne.symm a);have d:0 < 2*(ρ*m+t/3):=by positivity
  refine Z3 (Wp.2 ?_) (by norm_num)
  rw[neg_div,neg_div,neg_le_neg_iff];exact Wq (Yd t) d b
lemma F6{a b c d:J}(f:0 < b)(e:0 < d)(h:c*b<=a*d) :-a/b<=-c/d:=by rw[neg_div,neg_div,neg_le_neg_iff,div_le_div_iff₀ e f];exact h
lemma BA(n:ℕ):2*n.choose 2=n*(n-1):=by rw[Nat.choose_two_right,Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
lemma C1(n:ℕ):2*(n.choose 2:J)<=(n:J)^2:=by
 have h:2*n.choose 2<=n*n:=by rw[BA];exact W7 n (Nat.sub_le n 1)
 have h':((2*n.choose 2:ℕ):J)<=((n*n:ℕ):J):=(by exact_mod_cast h);push_cast at h';linarith only[h',sq (n:J)]
lemma CM{α:Type*}(A:O α)(c:J) :∑ _a∈A,c=(#A:J)*c:=by rw[Ys,Jk]
lemma Ax{α:Type*}{A:O α}{f:α->J}{c:J}(h:∀ a∈A,f a<=c):∑ a∈A,f a<=(#A:J)*c:=(Zl h).trans_eq (CM A c)
lemma BE{α:Type*}{A:O α}{f:α->J}{c:J}(h:∀ a∈A,c<=f a):(#A:J)*c<=∑ a∈A,f a:=(CM A c).symm.trans_le (Zl h)
structure Af (n:ℕ) where
 edges:O (O (Fin n))
 card_ge_two:∀ e∈edges,2<=#e
 linear:∀ b∈edges,∀ a∈edges,b≠a->(b∩a).card<=1
section
variable {α:Type*} [Z5 α]
def Aq(M:O (O α)):Prop:=
 ∀ b∈M,∀ a∈M,b≠a->F b a
def A5(M:O (O α)):O α:=M.biUnion id
def AD(E:O (O α))(k:ℕ)(c:O α->Fin k):Prop:=
 ∀ b∈E,∀ a∈E,b≠a->(b∩a).Nonempty->c b≠c a
def BQ(E:O (O α))(k:ℕ):Prop:=
 ∃ a:O α->Fin k,AD E k a
lemma AZ{M:O (O α)}(c:Aq M) :(A5 M).card=∑ e∈M,#e:=Wr λ _ b _ a=>c _ b _ a
lemma F8{E:O (O α)}{k:ℕ}(j:0 < k)(M:Fin k->O (O α))(l:∀ c,Aq (M c))(a:∀ e∈E,∃ c,e∈M c):BQ E k:=⟨λ e=>if h : e∈E then Classical.choose (a e h) else ⟨0,j⟩,λ _ d _ b i g f=>by
  simp only[Zz d,Zz b] at f;exact (Zy.2 g)
   (l _ _ (Classical.choose_spec (a _ d)) _ (f ▸ Classical.choose_spec (a _ b)) i)⟩
end
lemma DS{α:Type*}[Z5 α]{c b:O (O α)}(a:c⊆b)(f:Aq b):Aq c:=λ _ e _ d=>f _ (a e) _ (a d)
def DT{V:Type*}{n:ℕ}(C:Erdos19.EFLConfig V n)(v:V):O (Fin n):=
 I.filter (v∈C.A ·)
def Hk{V:Type*}{n:ℕ}(C:Erdos19.EFLConfig V n):Af n where
 edges:=C.sharedSet.image (DT C)
 card_ge_two:=λ _ h=>by
  obtain⟨v,g,rfl⟩:=Z9.1 h;obtain⟨i,j,a,e,d⟩:=(Y.1 g).2
  exact (Yr a).symm.trans_le (Zf λ _ hx=>by rcases Zd.1 hx with rfl | hx <;> simp_all [DT])
 linear:=λ _ c _ b f=>by obtain⟨u,_,rfl⟩:=Z9.1 c;obtain⟨v,_,rfl⟩:=Z9.1 b;refine card_le_one.2 λ i e j d=>by_contra λ a=>?_;simp only[Z4,DT,Y,Z0,Yc] at e d;exact f (Z8 _ (card_le_one.1 (C.inter_le i j a) u (Z4.2 ⟨e.1,d.1⟩) v (Z4.2 ⟨e.2,d.2⟩)))
lemma CZ{V:Type*}{n:ℕ}(C:Erdos19.EFLConfig V n)(d:BQ (Hk C).edges n) :C.graph.chromaticNumber=n:=by
 refine Qf ?_ C.le_chromaticNumber;obtain⟨r,e⟩:=d
 refine (C.colorable_of_sharedColoring (λ v=>r (DT C v)) λ i u v o m l t j=>
  by_contra λ f=>?_).chromaticNumber_le
 have g:DT C u≠DT C v:=λ h=>by obtain⟨a,b,k,q,p⟩:=l;have c:∀ x,u∈C.A x->v∈C.A x:=λ x y=>(Y.1 (h ▸ Y.2 ⟨Z0 x,y⟩:x∈DT C v)).2;exact f (card_le_one.1 (C.inter_le a b k) u (Z4.2 ⟨q,p⟩) v (Z4.2 ⟨c a q,c b p⟩))
 have c:∀ w,w∈C.A i->C.IsShared w->DT C w∈(Hk C).edges:=λ _ z s=>
  Y4 _ (Y.2 ⟨Zk.2 ⟨i,Z0 _,z⟩,s⟩)
 exact e _ (c u o l) _ (c v m t) g ⟨i,by simp[DT,o,m]⟩ j
namespace Af
variable {n:ℕ} (H:Af n)
def m3(v:Fin n):O (O (Fin n)):=H.edges.filter (v∈·)
def deg(v:Fin n):ℕ:=(H.m3 v).card
def m4:Z1 (Fin n) where
 Adj u v:=u≠v/\({u,v}:O (Fin n))∈H.edges
 symm:=⟨λ _ _ ⟨hne,hm⟩=>⟨hne.symm,by rwa[Wf]⟩⟩
 loopless:=⟨λ _ h=>h.1 rfl⟩
def m5(v:Fin n):O (Fin n):=I.filter (H.m4.Adj v ·)
def m6(v:Fin n):ℕ:=(H.m5 v).card
def m7(W:O (O (Fin n))):ℕ:=∑ e∈W,e.card.choose 2
def vol(n:ℕ)(W:O (O (Fin n))):J:=(m7 W:J)/((n.choose 2:ℕ):J)
def sub(E:O (O (Fin n)))(a:E⊆H.edges):Af n where
 edges:=E
 card_ge_two:=λ e g=>H.card_ge_two e (a g)
 linear:=λ f c d b=>H.linear f (a c) d (a b)
lemma m8(v:Fin n) :(H.m3 v:Set (O (Fin n))).PairwiseDisjoint (·.erase v):=λ f c e b g=>by
 simp only[Jg,m3,Y] at c b;refine Za.2 λ u a d=>?_;rw[Yh] at a d
 exact a.1 (card_le_one.1 (H.linear f c.1 e b.1 g) u
  (Z4.2 ⟨a.2,d.2⟩) v (Z4.2 ⟨c.2,b.2⟩))
lemma m9(v:Fin n):∑ e∈H.m3 v,(#e-1)<=n-1:=by
 rw[Zb rfl (λ _ b=>(Zm (Y.1 b).2).symm :∀ e∈H.m3 v,#e-1=(e.erase v).card),<- Wr (H.m8 v)]
 exact (Zf λ _ a=>by obtain⟨_,_,h⟩:=Zk.1 a;exact Yh.2 ⟨(Yh.1 h).1,Z0 _⟩).trans_eq (by simp)
lemma ma(v:Fin n):H.deg v<=n-1:=by
 have b:=Zl (s:=H.m3 v) (f:=λ _=>1) (g:=λ e=>#e-1)
  λ e a=>by have:=H.card_ge_two e (Y.1 a).1;omega
 simpa[deg] using b.trans (H.m9 v)
lemma mc(v:Fin n) :H.m6 v=((H.m3 v).filter (·.card=2)).card:=by
 unfold m6 m5 m3;refine J3 (λ u _=>({v,u}:O (Fin n))) ?_ ?_ ?_
 . intro u f;obtain⟨i,m⟩:=(Y.1 f).2;exact Y.2 ⟨Y.2 ⟨m,Zu _ _⟩,Yr i⟩
 .
  intro a d c _ b;exact (by simpa using (b ▸ by simp : a∈({v,c} : O (Fin n))) : a=v\/a=c).resolve_left
   (Y.1 d).2.1.symm
 .
  intro e l;simp only[Y] at l;obtain⟨⟨j,k⟩,hc⟩:=l;obtain⟨u,f⟩:=card_eq_one.1 (by rw[Zm k,hc] : (e.erase v).card=1)
  have g:v≠u:=λ h=>(Yh.1 (by rw[f,h];simp : v∈e.erase v)).1 rfl
  have b:({v,u}:O (Fin n))=e:=(by rw[<- insert_erase k,f]);exact⟨u,Y.2 ⟨Z0 _,g,b.symm ▸ j⟩,b⟩
lemma mf(v:Fin n) :2*((H.m3 v).filter λ e=>3<=#e).card+H.m6 v<=n-1:=by rw[H.mc v];simp only[Yo,Yz,<- Yg];refine (Zl λ e a=>?_).trans (H.m9 v);have:=H.card_ge_two e (Y.1 a).1;split_ifs <;> omega
lemma mg{W:O (O (Fin n))}(c:W⊆H.edges)
  {r:ℕ} (b:∀ e∈W,r<=#e) (v:Fin n) :
  (W.filter (v∈·)).card*(r-1)<=n-1:=by
 have d:=Zl (s:=W.filter (v∈·)) (f:=λ _=>r-1) (g:=λ e=>#e-1)
  λ e a=>by have:=b e (Y.1 a).1;omega
 simpa using d.trans <| (sum_le_sum_of_subset λ _ a=>
  Y.2 ⟨c (Y.1 a).1,(Y.1 a).2⟩).trans (H.m9 v)
lemma mh{W:O (O (Fin n))}(i:W⊆H.edges):m7 W<=n.choose 2:=by
 have k:(W:Set (O (Fin n))).PairwiseDisjoint (·.powersetCard 2):=λ f d e c g=>
  Za.2 λ _ b a=>by rw[Jw] at b a;have:=Zf (subset_inter b.1 a.1);have:=H.linear f (i d) e (i c) g;omega
 rw[m7,Zb rfl λ _ _=>(card_powersetCard 2 _).symm,<- Wr k]
 exact (Zf λ _ j=>by obtain⟨_,_,h⟩:=Zk.1 j;exact Jw.2 ⟨Y6 _,(Jw.1 h).2⟩).trans_eq (by simp)
lemma mi{W:O (O (Fin n))}(b:W⊆H.edges):vol n W<=1:=by
 unfold vol;by_cases a : n.choose 2=0
 . simp[a]
 . rw[Jy (by positivity)];exact_mod_cast H.mh b
lemma mj{b a:O (O (Fin n))}(c:F b a) :vol n (b∪a)=vol n b+vol n a:=by unfold vol m7;rw[Qh c,J5,add_div]
lemma mm{W:O (O (Fin n))}(p:W⊆H.edges)
  {α:J} (b:0 < α) (t:4<=α^2*(n:J))
  (l:∀ e∈W,α*(n:J)<=(#e:J)):(#W:J)<=2/α:=by
 by_contra f;push Not at f;set k:=⌊2/α⌋₊+1
 obtain⟨S,h,g⟩:=Yi (show k<=#W by
  have:⌊2/α⌋₊ < #W:=by exact_mod_cast (Wt (by positivity)).trans_lt f
  omega)
 have c:∀ T⊆H.edges,∑ e∈T,#e<=(T.biUnion id).card+T.card.choose 2:=λ T=>by
  induction T using Finset.induction_on with
  | empty=>simp
  | insert a T ha ih=>
   intro i
   have u:(T.biUnion id∩a).card<=#T:=((Zf λ _ o=>by
    obtain⟨e,d,j⟩:=Zk.1 (Z4.1 o).1
    exact Zk.2 ⟨e,d,Z4.2 ⟨j,(Z4.1 o).2⟩⟩).trans W6).trans <|
    (Zl λ e d=>H.linear e (i (W3 d)) a (i (Zu _ _)) (by rintro rfl;exact ha d)).trans_eq (by simp)
   have:=ih ((Jz _ _).trans i);have:=card_union_add_card_inter (T.biUnion id) a;have m:(#T+1).choose 2=T.card.choose 2+#T:=(by rw[Nat.choose_succ_succ,Nat.choose_one_right,Qd]);rw[Qk ha,Qe,id,union_comm,Yn ha,m];omega
 have w:(k:J)*(α*n)<=n+k.choose 2:=by
  have:(∑ e∈S,(#e:J))<=(S.biUnion id).card+k.choose 2:=(by rw[<- g];exact_mod_cast c S (h.trans p));have:(k:J)*(α*n)<=∑ e∈S,(#e:J):=by rw[<- g];exact BE λ e d=>l e (h d)
  linarith [B8 (S.biUnion id)]
 have v:2*(k.choose 2:J)=k*((k:J)-1):=by have:(2*k.choose 2:J)=((k*(k-1):ℕ):J):=(by exact_mod_cast BA k);rwa[Ji,Yf (by omega : 1<=k),Wh] at this
 have s:2 < k*α:=(div_lt_iff₀ b).1 (by simpa[k] using Nat.lt_floor_add_one (2/α))
 have r:((k:J)-1)*α<=2:=(Zr b).1 (by simp[k];exact Wt (by positivity))
 have q:(k:J)*(2*α^2*n-2)<=2*α*n:=by nlinarith [Z3 (show 2*(k:J)*(α*n)<=2*n+k*(k-1) by linarith) b.le,Z3 r (Y7 (α:=J) k)]
 nlinarith [Z3 q b.le,mul_lt_mul_of_pos_right s (by linarith : 0 < 2*α^2*n-2)]
end Af
open Af (vol m7)
structure C5 (n:ℕ) where
 base:Af n
 sing:Fin n->ℕ
structure BO (n:ℕ) where
 edges:O (O (Fin n))
 sVerts:O (Fin n)
 isMatch:Aq edges
 disj:F (A5 edges) sVerts
section
variable {n:ℕ}
def C5.deg(H:C5 n)(v:Fin n):ℕ:=H.base.deg v+H.sing v
def BO.verts(M:BO n):O (Fin n):=A5 M.edges∪M.sVerts
def CE{b:Type*}(a:b->O (Fin n))(U:O (Fin n)):Prop:=∀ i,U⊆a i
def Bk{b:Type*}[Z5 b](a:b->O (Fin n))(U S:O (Fin n)):Prop:=
 (∀ i,(U\a i).card<=1/\U\a i⊆S)/\(∀ u∈U,∀ i j,u∉a i->u∉a j->i=j)
lemma DP{b:Type*}[Z5 b]{a:b->O (Fin n)}
  {U S:O (Fin n)} (h:CE a U):Bk a U S:=
 ⟨λ i=>by rw[sdiff_eq_empty_iff_subset.2 (h i)];simp,λ _ c _ _ d _=>Zc (h _ c) d⟩
def Ab(G:Z1 (Fin n))(A B:O (Fin n)):ℕ:=
 ((A ×ˢ B).filter λ p=>G.Adj p.1 p.2).card
def A7(G:Z1 (Fin n))(v:Fin n):O (Fin n):=I.filter (G.Adj v ·)
def A9(G:Z1 (Fin n))(v:Fin n):ℕ:=(A7 G v).card
def Kf(G R:Z1 (Fin n))(ρ γ:J)(a:O (O (Fin n))):Prop:=
 R<=G/\∀ X∈a,∀ v:Fin n,
  |((A7 R v∩X).card:J)-ρ*((A7 G v∩X).card:J)|<=γ*n/\
  |((A7 R v\X).card:J)-ρ*((A7 G v\X).card:J)|<=γ*n
def DE(G R:Z1 (Fin n))(ρ a:J):Prop:=
 R<=G/\∀ S T:O (Fin n),F S T->a*n<=#S->a*n<=#T ->(Ab R S T:J)<=ρ*Ab G S T+a*#S*#T
def DM(H:Z1 (Fin n))(ρ a:J):Prop:=
 ∀ S T:O (Fin n),F S T->a*n<=#S->a*n<=#T ->(Ab H S T:J)<=(ρ+a)*#S*#T
def Ey(G R:Z1 (Fin n))(ρ a:J):Prop:=
 R<=G/\∀ S T:O (Fin n),F S T->a*n<=#S->a*n<=#T ->ρ*Ab G S T-a*#S*#T<=Ab R S T
def HD(H:Z1 (Fin n))(ρ a:J):Prop:=
 ∀ S T:O (Fin n),F S T->a*n<=#S->a*n<=#T ->(ρ-a)*#S*#T<=Ab H S T
def B5(G:Z1 (Fin n))(a:J):O (Fin n):=
 I.filter λ v=>(1-a)*n<=A9 G v
def AR(G:Z1 (Fin n))(U:O (Fin n)):Z1 (Fin n) where
 Adj u v:=G.Adj u v/\(u∈U\/v∈U)
 symm:=⟨λ _ _ ⟨ha,h⟩=>⟨ha.symm,h.symm⟩⟩
 loopless:=⟨λ _ ⟨ha,_⟩=>G.loopless.irrefl _ ha⟩
def Bv(H:Af n)(R:Z1 (Fin n))(ρ γ b c:J)(a:O (O (Fin n))):Prop:=
 let G':=AR H.m4 (B5 H.m4 c)
 R<=G'/\Kf G' R ρ γ a/\DE G' R ρ b
def LW(H:Af n)(ρ a:J):Prop:=
 let G:=H.m4
 (1-10*a)*n<=(B5 G a).card/\
 (ρ-15*a)*n<=(I.filter λ v:Fin n=>A9 G v=n-1).card
def FC(a:O (Fin n))(γ b:J)(c:O (O (Fin n))):Prop:=
 ∀ S∈c,|((S\a).card:J)-γ*#S|<=b*n
def Dq(a U:O (Fin n)):Prop:=
 2<=(I\U).card/\3*(I\U).card < 4*(a\U).card
lemma Ee{b a:Z1 (Fin n)}(c:b<=a)(S T:O (Fin n)) :Ab b S T<=Ab a S T:=Zf λ _ d=>Y.2 ⟨(Y.1 d).1,c (Y.1 d).2⟩
lemma DQ(G:Z1 (Fin n))(S T:O (Fin n)) :Ab G S T<=#S*#T:=(Zf (Zh _ _)).trans_eq (Yx S T)
lemma Fp(b a:Z1 (Fin n))(v:Fin n) :A7 (b\a) v=A7 b v\A7 a v:=by ext u;simp[A7]
lemma D9{G R:Z1 (Fin n)}{ρ a:J}(e:0<=ρ)(h:DE G R ρ a):DM R ρ a:=λ S T b d c=>by
 have:=h.2 S T b d c
 have:(Ab G S T:J)<=(#S:J)*#T:=by exact_mod_cast (card_filter_le _ _).trans_eq (Yx S T)
 nlinarith
lemma Gu{H:Af n}{R:Z1 (Fin n)}{ρ γ c d e:J}
  {b:O (O (Fin n))} (a:Bv H R ρ γ d e b) (g:γ<=c) :
  Bv H R ρ c d e b:=
 ⟨a.1,⟨a.2.1.1,λ X f v=>
  ⟨(a.2.1.2 X f v).1.trans (by nlinarith [Y7 (α:=J) n]),(a.2.1.2 X f v).2.trans (by nlinarith [Y7 (α:=J) n])⟩⟩,a.2.2⟩
lemma CF{H:Af n}{R e:Z1 (Fin n)}{ρ γ h i α:J}
  {d:O (O (Fin n))} (a:Bv H R ρ γ h i d) (b:e<=R)
  (f:∀ v:Fin n,((A7 R v\A7 e v).card:J)<=α*n) :
  Bv H e ρ (γ+α) h i d:=by
 refine⟨b.trans a.1,⟨b.trans a.2.1.1,λ X j v=>?_⟩,⟨b.trans a.2.2.1,λ S T l p o=>
   (by exact_mod_cast Ee b S T : (Ab e S T:J)<=_).trans
    (a.2.2.2 S T l p o)⟩⟩
 have k:A7 e v⊆A7 R v:=λ _ g=>Y.2 ⟨Z0 _,b (Y.1 g).2⟩
 have c:∀{A B:O (Fin n)} {m:J},B⊆A->A\B⊆A7 R v\A7 e v ->
   |(#A:J)-m|<=γ*n->|(#B:J)-m|<=(γ+α)*n:=λ{A B _} hBA hAB hm=>by
  have:=B0 hBA;have:=(AC hAB).trans (f v);rw[Yb] at hm ⊢;constructor <;> linarith [Y7 (α:=J) (A\B).card]
 exact⟨c (inter_subset_inter_right k) (λ u g=>by simp_all;tauto) (a.2.1.2 X j v).1,c (J1 k Subset.rfl) (λ u g=>by simp_all;tauto) (a.2.1.2 X j v).2⟩
end
abbrev Ar:=@Z3
abbrev AS:=@Zi
abbrev DB:=@Zl
abbrev Hx:=@Jn
abbrev Fg:=@Ye
abbrev JK:=@add_one_le_exp
lemma Fh(x:J):0<=Z6 x:=(Wm x).le
lemma Fw{i a:Type*}[AddCommMonoid a]{s:O i}{f g:i->a}(h:∀ x∈s,f x=g x) :∑ x∈s,f x=∑ x∈s,g x:=Zb rfl h
structure Az (Ω:Type*) [W2 Ω] where
 w:Ω->J
 w_nonneg:∀ a,0<=w a
 sum_w:∑ a:Ω,w a=1
namespace Az
variable {Ω:Type*} [W2 Ω] (P:Az Ω)
def expect(f:Ω->J):J:=∑ w:Ω,P.w w*f w
def prob(E:Ω->Prop):J:=∑ w∈I.filter E,P.w w
lemma mo(E : Ω->Prop) : P.prob E=P.expect (λ w=>if E w then (1:J) else 0):=by unfold prob expect;rw[Wu];exact Fw λ w _=>by by_cases h : E w <;> simp[h]
lemma mq(E:Ω->Prop):0<=P.prob E:=Hx λ w _=>P.w_nonneg w
lemma mr(E:Ω->Prop):P.prob E<=1:=(sum_le_univ_sum_of_nonneg P.w_nonneg).trans_eq P.sum_w
lemma mu{a E₂:Ω->Prop}(h:∀ w,a w->E₂ w):P.prob a<=P.prob E₂:=sum_le_sum_of_subset_of_nonneg (λ _ x=>Y.2 ⟨Z0 _,h _ (Y.1 x).2⟩) λ _ _ _=>P.w_nonneg _
lemma mv(c:J):P.expect (λ _=>c)=c:=by simp[expect,<- Jh,P.sum_w]
lemma mw(f g:Ω->J):P.expect (λ w=>f w+g w)=P.expect f+P.expect g:=by simp[expect,Qr,Yg]
lemma expect_sub(f g:Ω->J):P.expect (λ w=>f w-g w)=P.expect f-P.expect g:=by simp[expect,mul_sub,Jo]
lemma my(c:J)(f:Ω->J):P.expect (λ w=>c*f w)=c*P.expect f:=by simp[expect,Yz,mul_left_comm]
lemma mz{a:Type*}(s:O a)(f:a->Ω->J):P.expect (λ w=>∑ i∈s,f i w)=∑ i∈s,P.expect (f i):=by simp_rw [expect,Yz];exact J4
lemma na{f g:Ω->J}(h:∀ w,f w<=g w):P.expect f<=P.expect g:=DB λ w _=>Ar (h w) (P.w_nonneg w)
lemma mExp{X:Ω->J}{a l B:J}(c:0<=l)(b:P.expect (λ w=>Z6 (l*X w))<=Z6 B) :P.prob (λ w=>a<=X w)<=Z6 (-l*a+B):=by
 rw[W5,neg_mul,Q8,<- div_eq_inv_mul,Zr (Wm _),prob,Jh]
 exact ((DB λ w h=>Ar (Wp.2 (Ar (Y.1 h).2 c)) (P.w_nonneg w)).trans
  (sum_le_univ_sum_of_nonneg λ w=>Fg (P.w_nonneg w) (Fh _))).trans b
lemma nc{a:Type*}(s:O a)(A:a->Ω->Prop):P.prob (λ w=>∃ i∈s,A i w)<=∑ i∈s,P.prob (A i):=by
 simp_rw [P.mo,<- P.mz];refine P.na λ w=>?_
 have b j : (0:J)<=if A j w then 1 else 0:=by split_ifs <;> norm_num
 split_ifs with h
 . obtain⟨i,c,d⟩:=h;exact (if_pos d).symm.trans_le (single_le_sum (λ j _=>b j) c)
 . exact Hx λ j _=>b j
lemma exists_not_of_prob_lt_one{E:Ω->Prop}(a:P.prob E<1):∃ w:Ω,¬E w:=by by_contra h;push Not at h;linarith [show P.prob E=1 by simp[prob,h,P.sum_w]]
lemma exists_not_of_sum_prob_lt_one{b:Type*}(s:O b)(A:b->Ω->Prop)(a:∑ i∈s,P.prob (A i)<1) :∃ w:Ω,∀ i∈s,¬A i w:=by simpa using P.exists_not_of_prob_lt_one ((P.nc s A).trans_lt a)
end Az
def BB(p:J)(c:0<=p)(a:p<=1):Az Bool where
 w b:=if b then p else 1-p
 w_nonneg b:=by cases b <;> simp <;> linarith
 sum_w:=by simp
def CN(k:ℕ)(a:0<k):Az (Fin k) where
 w _:=1/(k:J)
 w_nonneg _:=by positivity
 sum_w:=by simp[Nat.cast_ne_zero.2 a.ne']
section
variable {α:Type*} [Z5 α] [W2 α] {β:α->Type*} [∀ a,W2 (β a)] (P:∀ a,Az (β a))
def AA:Az (∀ a,β a) where
 w w:=∏ a:α,(P a).w (w a)
 w_nonneg w:=prod_nonneg λ a _=>(P a).w_nonneg (w a)
 sum_w:=by rw[<- Fintype.prod_sum];exact prod_eq_one λ a _=>(P a).sum_w
lemma Dz(g:∀ a,β a->J):(AA P).expect (λ w=>∏ a:α,g a (w a))=∏ a:α,(P a).expect (g a):=by simp only[Az.expect,AA,<- prod_mul_distrib];exact (Fintype.prod_sum λ a x=>(P a).w x*g a x).symm
lemma Gw(b:α)(g:β b->J):(AA P).expect (λ w=>g (w b))=(P b).expect g:=by
 let G:∀ a,β a->J:=λ a x=>if h : a=b then g (h ▸ x) else 1;rw[show (λ w : ∀ a,β a=>g (w b))=λ w=>∏ a,G a (w a) from funext λ w=>by rw[prod_eq_single_of_mem b (Z0 _) λ _ _ h=>Jm h];simp,Dz,prod_eq_single_of_mem b (Z0 _) λ _ _ h=>by rw[show G _=λ _=>1 from funext λ _=>Jm h,(P _).mv]]
 simp[G]
end
def AL(m:ℕ)(p:Fin m->J)(b:∀ i,0<=p i)(a:∀ i,p i<=1):Az (Fin m->Bool):=
 AA λ i=>BB (p i) (b i) (a i)
def It(m k:ℕ)(a:0<k):Az (Fin m->Fin k):=AA λ _:Fin m=>CN k a
lemma Is{m}{b:Fin (m+1)->Type*}[∀ i,W2 (b i)](P:∀ i,Az (b i))(g:(∀ i,b i)->J) :(AA P).expect g=(AA λ i:Fin m=>P i.castSucc).expect λ w'=>(P (last m)).expect λ x=>g (snoc w' x):=by
 let e:(∀ i,b i)≃(∀ i:Fin m,b i.castSucc)×b (last m):=⟨λ w=>(Fin.init w,w (last m)),λ q=>snoc q.1 q.2,Fin.snoc_init_self,λ⟨_,_⟩=>Qo (by simp) (by simp)⟩
 unfold Az.expect;rw[<- Equiv.sum_comp e.symm,Fintype.sum_prod_type];refine Fw λ w' _=>?_;rw[Yz];exact Fw λ x _=>by simp[e,AA,Fin.prod_univ_castSucc];ring
lemma KV{m}{p c:Fin m->J}(d:∀ i,0<=p i)(a:∀ i,p i<=1)
  {l B:J} (f:∀ i,0<=1+p i*(Z6 (l*c i)-1)) (e:∑ i,p i*(Z6 (l*c i)-1)<=B) :
  (AL m p d a).expect (λ w=>Z6 (l*∑ i,c i*if w i then 1 else 0))<=Z6 B:=by
 simp_rw [Yz,exp_sum];rw[AL,Dz (β:=λ _=>Bool) _ (λ i b=>Z6 (l*(c i*if b then 1 else 0)))]
 exact (prod_le_prod (g:=λ i=>Z6 (p i*(Z6 (l*c i)-1)))
  (λ i _=>by simp[Az.expect,BB];linarith [f i]) λ i _=>by
   simp[Az.expect,BB];linarith [JK (p i*(Z6 (l*c i)-1))]).trans (by rw[<- exp_sum];exact Wp.2 e)
lemma IH{f c:J->J}(e:0<=f 0)(a:∀ t,HasDerivAt f (c t) t)(d:∀ t,0<=t->0<=c t){x:J}(b:0<=x):0<=f x:=e.trans <| monotoneOn_of_deriv_nonneg (convex_Ici 0) (λ t _=>(a t).continuousAt.continuousWithinAt)
 (λ t _=>(a t).differentiableAt.differentiableWithinAt) (λ t ht=>by rw[(a t).deriv];exact d t (by rw[interior_Ici] at ht;exact ht.le)) (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 b) b
lemma Lv{y u:J}(b:0<=y)(a:y<=1):Z6 (y*u)<=(1-y)+y*Z6 u:=by simpa using convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ u) (Jx.2 a) b (by ring)
lemma Kq{x s:J}(a:0<=x)(d:x<=s)(e:s<3):Z6 x-1<=x*(1+s/(2*(1-s/3))):=by
 have c:0<=(6+4*x+x^2)*Z6 (-x)-(6-2*x):=IH (by norm_num) (λ u=>(((((hasDerivAt_id' u).const_mul 4).const_add 6).add (hasDerivAt_pow 2 u)).mul
  (hasDerivAt_neg u).exp).sub (((hasDerivAt_id' u).const_mul 2).const_sub 6))
  (λ u hu=>by have:=AS (quadratic_le_exp_of_nonneg hu) (Fh (-u));simp[<- W5] at this;norm_num;linarith) a
 have b:=AS c (Fh x);simp only[sub_mul,W8,<- W5,neg_add_cancel,exp_zero,mul_one,zero_mul] at b;rw[Qr,mul_one,mul_div_assoc',<- sub_le_iff_le_add',le_div_iff₀' (by linarith : 0<2*(1-s/3))];nlinarith [JK x]
lemma Lw{u t C:J}(b:0<u)(c:0<t)(d:0<C) :
  let s:=t/(u+t/3);0<s/\s<3/\-(s/C)*(u+t)+(s/C)*u*(1+s/(2*(1-s/3)))=-t^2/(2*C*(u+t/3)):=by
 refine⟨Qq c (by linarith),(div_lt_iff₀ (by linarith)).2 (by linarith),?_⟩
 have a:u+t/3≠0:=by linarith
 rw[show 1-t/(u+t/3)/3=u/(u+t/3) by field_simp [a];ring];field_simp [b.ne',d.ne',a];ring
section
variable {m:ℕ} {p:Fin m->J} (hp0:∀ i,0<=p i) (hp1:∀ i,p i<=1)
 {c:Fin m->J} (hc0:∀ i,0<=c i) {C:J} (hC:0<C) (hcC:∀ i,c i<=C) {t:J} (ht:0<t)
include hc0 hC hcC ht
lemma CL :
    let μ:=∑ i:Fin m,c i*p i
    (AL m p hp0 hp1).prob (λ w=>μ+t<=∑ i : Fin m,c i*if w i then 1 else 0)<=Z6 (-t^2/(2*C*(μ+t/3))):=by
 intro u;have d:0<=u:=Hx λ i _=>Fg (hc0 i) (hp0 i)
 by_cases b : u=0
 .
   exact (le_of_eq (sum_eq_zero λ w hw=>by_contra λ h=>by
    linarith [(Y.1 hw).2,show ∑ i,c i*(if w i then (1:J) else 0)=0 from sum_eq_zero λ i _=>
     (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg λ j _=>Fg (hc0 j) (hp0 j)).1 b i (Z0 i))).elim
      (by simp[·]) λ hi=>by cases hb : w i <;> [simp;exact Zc (prod_eq_zero (Z0 i) (by simp[BB,hb,hi])) h]])).trans (Fh _)
 .
   obtain⟨f,e,id⟩:=Lw (Q9 d (Ne.symm b)) ht hC;set s:=t/(u+t/3);set l:=s/C;set r:=1+s/(2*(1-s/3));have a:0<=l:=(Qq f hC).le
   exact ((AL m p hp0 hp1).mExp a (KV (B:=l*u*r) hp0 hp1
    (λ i=>by nlinarith [hp0 i,one_le_exp (Fg a (hc0 i))])
    ((DB (g:=λ i=>p i*(l*c i*r)) λ i _=>Ar (Kq (Fg a (hc0 i)) ((Ar (hcC i) a).trans_eq (div_mul_cancel₀ s hC.ne')) e) (hp0 i)).trans_eq <| by dsimp [u];rw[Yz,Jh];exact Fw λ _ _=>by ring))).trans_eq (Z8 Z6 id)
lemma DR :
    let μ:=∑ i:Fin m,c i*p i
    (AL m p hp0 hp1).prob (λ w=>t<=|(∑ i : Fin m,c i*if w i then (1:J) else 0)-μ|)<=2*Z6 (-t^2/(2*C*(μ+t/3))):=by
 intro u;let P:=AL m p hp0 hp1;let X (w:Fin m->Bool):=∑ i,c i*if w i then (1:J) else 0
 have k:P.prob (λ w=>t<=|X w-u|)<=P.prob (λ w=>u+t<=X w)+P.prob (λ w=>X w<=u-t):=by
  simp_rw [P.mo,<- P.mw]
  exact P.na λ w=>by split_ifs with h <;> first|linarith|(rcases le_abs.1 h with h|h <;> linarith)
 have j:P.prob (λ w=>X w<=u-t)<=Z6 (-t^2/(2*C*(u+t/3))):=by
  have e:0<=u:=Hx λ i _=>Fg (hc0 i) (hp0 i)
  by_cases d : u=0
  . exact (le_of_eq (sum_eq_zero λ w hw=>by linarith [(Y.1 hw).2,show 0<=X w from Hx λ i _=>Fg (hc0 i) (by split_ifs <;> norm_num)])).trans (Fh _)
  .
    have a:0<u:=Q9 e (Ne.symm d);set l:=t/(C*u);have b:0<=l:=(Qq ht (Wv hC a)).le;refine (P.mu (E₂:=λ w=>-(u-t)<=-X w) λ _ h=>by linarith).trans <| (P.mExp (B:=-l*u+l^2*C*u/2) b ?_).trans (Wp.2 ?_)
    .
      simp_rw [mul_neg,<- neg_mul]
      exact KV hp0 hp1 (λ i=>by nlinarith [hp0 i,hp1 i,Wm ((-l)*c i)]) <|
       (DB (g:=λ i=>p i*(-(l*c i)+l^2*C*c i/2)) λ i _=>Ar (by
        have:=IH (f:=λ v=>v^2/2-(Z6 (-v)-1+v)) (by norm_num)
         (λ v=>((hasDerivAt_pow 2 v).div_const 2).sub ((((hasDerivAt_neg v).exp).sub_const 1).add (hasDerivAt_id' v)))
         (λ v _=>by norm_num;linarith [JK (-v)]) (Fg b (hc0 i))
        rw[neg_mul];nlinarith [Ar (hcC i) (Fg (Yd l) (hc0 i))]) (hp0 i)).trans_eq <| by
        dsimp [u];rw[Yz,Yz,sum_div,<- Yg];exact Fw λ _ _=>by ring
    .
      rw[show -l*-(u-t)+(-l*u+l^2*C*u/2)=-t^2/(2*C*u) by dsimp [l];field_simp [hC.ne',a.ne'];ring]
      exact F6 (by positivity) (by positivity) (by nlinarith [Yd t,Wv hC ht])
 linarith [CL hp0 hp1 hc0 hC hcC ht]
end
lemma M4{j:Type*}[W2 j](P:Az j){Z:j->J}{a c:J}(n:0<=c)(m:∀ w,a<=Z w/\Z w<=a+c)(l:J) :P.expect (λ w=>Z6 (l*(Z w-P.expect Z)))<=Z6 (l^2*c^2/8):=by
 by_cases q : c=0
 . subst q;simp[show Z=λ _=>a from funext λ w=>by linarith [m w],P.mv]
 have k:0<c:=Q9 n (Ne.symm q);let b w:=(Z w-a)/c;set p:=P.expect b;set u:=l*c;have e w:0<=b w/\b w<=1:=⟨Qj (by linarith [m w]) k.le,(Jy k).2 (by linarith [m w])⟩
 have y:0<=p:=Hx λ w _=>Fg (P.w_nonneg w) (e w).1;have p1:p<=1:=(P.na λ w=>(e w).2).trans_eq (P.mv 1)
 have z:(1-p)+p*Z6 u<=Z6 (p*u+u^2/8):=by
  let d t:=1-p+p*Z6 t;let g t:=t^2/8+p*t-log (d t);let g' t:=t/4+p-p*Z6 t/d t;have i t:0<d t:=(by dsimp [d];rcases eq_or_lt_of_le y with h0|h;rw[<- h0];norm_num;nlinarith [Wm t]);have x t:HasDerivAt d (p*Z6 t) t:=((hasDerivAt_exp t).const_mul p).const_add (1-p)
  have v t:HasDerivAt g (g' t) t:=(by dsimp [g'];norm_num;ring : ((2:ℕ):J)*t^(2-1)/8+p*1-p*Z6 t/d t=g' t) ▸ (((hasDerivAt_pow 2 t).div_const 8).add ((hasDerivAt_id' t).const_mul p)).sub ((x t).log (i t).ne')
  have dg' t:HasDerivAt g' _ t:=(((hasDerivAt_id' t).div_const 4).add_const p).sub (((hasDerivAt_exp t).const_mul p).div (x t) (i t).ne')
  have r:Monotone g':=monotone_of_deriv_nonneg (λ t=>(dg' t).differentiableAt) λ t=>by rw[(dg' t).deriv,show 1/4-(p*Z6 t*d t-p*Z6 t*(p*Z6 t))/d t^2=(d t-2*(p*Z6 t))^2/(4*d t^2) by field_simp [(i t).ne'];ring];positivity
  have s:g' 0=0:=by simp[g',d]
  have gu:0<=g u:=(le_total 0 u).elim (IH (by simp[g,d]) v λ t ht=>s ▸ r ht) λ hu=>by simpa using IH (f:=λ t=>g (-t)) (by simp[g,d]) (λ t=>(v (-t)).comp t (hasDerivAt_neg t)) (λ t ht=>by linarith [s ▸ r (neg_nonpos.2 ht)]) (neg_nonneg.2 hu)
  exact (exp_log (i u)).symm.trans_le (Wp.2 (by dsimp [g] at gu;linarith))
 have o w:Z w=a+c*b w:=by dsimp [b];field_simp [k.ne'];ring
 have ez:P.expect Z=a+c*p:=by rw[show Z=_ from funext o,P.mw,P.mv,P.my]
 rw[show (λ w=>Z6 (l*(Z w-P.expect Z)))=λ w=>Z6 (-(p*u))*Z6 (b w*u) from funext λ w=>by rw[<- W5,o,ez];congr 1;dsimp [u];ring,P.my]
 exact (Ar (((P.na (g:=λ w=>1+(Z6 u-1)*b w) λ w=>(Lv (e w).1 (e w).2).trans_eq (by ring)).trans_eq <| by rw[P.mw,P.mv,P.my];ring).trans z) (Fh _)).trans_eq (by rw[<- W5];congr 1;dsimp [u];ring)
lemma LM:∀{m:ℕ} {b:Fin m->Type*} [∀ i,W2 (b i)] (P:∀ i,Az (b i)) (f:(∀ i,b i)->J) (c:Fin m->J) (_:∀ i,0<=c i) (_:∀ w i x,|f (update w i x)-f w|<=c i) (l:J),(AA P).expect (λ w=>Z6 (l*(f w-(AA P).expect f)))<=Z6 (l^2*(∑ i,(c i)^2)/8):=by
 intro m;induction m with
 | zero=>intro b _ P f _ _ _ l;have h w:f w=(AA P).expect f:=(by rw[show f=λ _=>f w from funext λ _=>Z8 f (Subsingleton.elim _ _),Az.mv]);simp[h,Az.mv]
 | succ m ih=>
  intro b _ P f c e d l;let L:=last m;let Q:=P L;let P':=AA λ i:Fin m=>P i.castSucc;let g (w':∀ i:Fin m,b i.castSucc):=Q.expect λ x=>f (snoc w' x);obtain⟨r⟩:Nonempty (b L):=by by_contra h;have:=Q.sum_w;simp[not_nonempty_iff.1 h] at this
  have n w':Q.expect (λ x=>Z6 (l*(f (snoc w' x)-g w')))<=Z6 (l^2*(c L)^2/8):=by
   let h x:=f (snoc w' x);obtain⟨a,_,p⟩:=exists_mem_eq_inf' ⟨r,Z0 r⟩ h;refine M4 Q (Z:=h) (a:=I.inf' ⟨r,Z0 r⟩ h) (e _) (λ x=>⟨inf'_le h (Z0 x),?_⟩) l;have j:update (snoc w' a) L x=snoc w' x:=funext λ i=>Yw (by simp[L]) (λ _=>by simp[L,Fin.castSucc_ne_last]) i
   rw[p];linarith [(Yb.1 (by simpa[h,j] using d (snoc w' a) L x)).2]
  have o w' i x:|g (update w' i x)-g w'|<=c i.castSucc:=by
   change |Q.expect _-Q.expect _|<=_;rw[<- Q.expect_sub]
   exact ((abs_sum_le_sum_abs _ _).trans_eq (Fw λ y _=>by rw[abs_mul,Qi (Q.w_nonneg y)])).trans <|
    (Q.na λ y=>by dsimp only;rw[Fin.snoc_update];exact d (snoc w' y) i.castSucc x).trans_eq (Q.mv _)
  have k:(AA P).expect f=P'.expect g:=Is P f
  rw[Is,k];refine ((P'.na λ w'=>
   (le_of_eq (by rw[<- Q.my];congr 1;ext x;rw[<- W5];congr 1;ring)).trans
    ((Ar (n w') (Fh _)).trans_eq (Y8 _ _))).trans_eq (P'.my _ _)).trans <|
   (Ar (ih (P ·.castSucc) g (c ·.castSucc) (e ·.castSucc) o l) (Fh _)).trans_eq (by rw[<- W5,Fin.sum_univ_castSucc];congr 1;ring)
section
variable {m:ℕ} {β:Fin m->Type*} [∀ i,W2 (β i)] (P:∀ i,Az (β i)) (f:(∀ i,β i)->J) (c:Fin m->J)
 (hc:∀ i,0<=c i) (hdiff:∀(w:∀ i,β i) (i:Fin m) (x:β i),|f (update w i x)-f w|<=c i)
 {t:J} (ht:0<t) {S:J} (hS:0<S) (hSc:∑ i:Fin m,(c i)^2<=S)
include hc hdiff ht hS hSc
lemma CD:(AA P).prob (λ w=>f w<=(AA P).expect f-t)<=Z6 (-2*t^2/S):=by
 let Q:=AA P;set u:=Q.expect f;set l:=4*t/S;have b : 0<=l:=by positivity
 refine (Q.mu (E₂:=λ w=>t<=u-f w) λ _ h=>by linarith).trans <|
  (Q.mExp (X:=λ w=>u-f w) (a:=t) (B:=l^2*S/8) b (by
   simp_rw [show ∀ w,l*(u-f w)=(-l)*(f w-u) from λ _=>by ring]
   exact (LM P f c hc hdiff (-l)).trans (Wp.2 (by rw[neg_sq];nlinarith [Yd l])))).trans_eq (Z8 Z6 ?_)
 dsimp [l];field_simp [hS.ne'];ring
lemma EH:(AA P).prob (λ w=>(AA P).expect f+t<=f w)<=Z6 (-2*t^2/S):=by
 have h:=CD P (-f ·) c hc (λ w i x=>by rw[show -f (update w i x)- -f w=-(f (update w i x)-f w) by ring,abs_neg];exact hdiff w i x) ht hS hSc
 rw[show (AA P).expect (-f ·)=-(AA P).expect f by simpa[neg_one_mul] using (AA P).my (-1) f] at h
 exact ((AA P).mu λ _ h=>by linarith).trans h
end
def FF{m:ℕ}(w:Fin m->(Fin m->Bool)->J):Prop:=
 ∀(i:Fin m) (a b:Fin m->Bool),(∀ j:Fin m,j < i->a j=b j)->w i a=w i b
abbrev Kr(m:ℕ){p:J}(b:0<=p)(a:p<=1):=AL m (λ _=>p) (λ _=>b) (λ _=>a)
lemma LR:∀{m:ℕ} {p:J} (d:0<=p) (c:p<=1) (w:Fin m->(Fin m->Bool)->J) (_:FF w) {W:J} (_:0<W) (_:∀ i x,0<=w i x) (_:∀ i x,w i x<=W) {l:J} (_:0<l),(Kr m d c).expect (λ x=>Z6 (l*(∑ i,if x i then w i x else 0)-((Z6 (l*W)-1)/W)*(∑ i,p*w i x)))<=1:=by
 intro m;induction m with
 | zero=>intro _ _ _ _ _ _ _ _ _ _ _;simp[Az.mv]
 | succ m ih=>
  intro p d c w o W e n g l r;let L:=last m;let M:=Kr m d c;let B:=BB p d c
  have f (x':Fin m->Bool) b (j:Fin (m+1)) (h:j.1 < m):snoc (α:=λ _=>Bool) x' b j=x' ⟨j.1,h⟩:=by conv_lhs=>rw[show j=(⟨j.1,h⟩:Fin m).castSucc from Ja rfl];rw[Fin.snoc_castSucc]
  have q (i:Fin (m+1)) x' a b:w i (snoc x' a)=w i (snoc x' b):=o i _ _ λ j hj=>by rw[f _ _ _ (Ya hj (Fin.is_le i)),f]
  let w' (i:Fin m) x':=w i.castSucc (snoc x' false);let v x':=w L (snoc x' false);set k:=(Z6 (l*W)-1)/W
  have s x' : B.expect (λ b=>Z6 (l*(if b then v x' else 0)-k*(p*v x')))<=1:=by
   set x:=v x';set a:=k*(p*x)
   have t:Z6 (l*x)-1<=k*x:=by have h:=Lv (u:=l*W) (Qj (n L (snoc x' false)) e.le) ((Jy e).2 (g L (snoc x' false)));rw[show x/W*(l*W)=l*x by field_simp [e.ne'],show 1-x/W+x/W*Z6 (l*W)=1+k*x by dsimp [k];field_simp [e.ne'];ring] at h;linarith
   simp only[Az.expect,B,BB,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true,mul_zero,zero_sub];rw[show p*Z6 (l*x-a)+(1-p)*Z6 (-a)=Z6 (-a)*(1+p*(Z6 (l*x)-1)) by rw[sub_eq_add_neg,W5];ring]
   exact (Ar (show 1+p*(Z6 (l*x)-1)<=Z6 a by nlinarith [JK a]) (Fh _)).trans_eq (by rw[<- W5];simp)
  rw[Kr,AL,Is]
  exact (M.na λ x'=>(le_of_eq (by
   rw[<- B.my];congr 1;ext b;rw[<- W5,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
   simp_rw [Fin.snoc_castSucc,Fin.snoc_last,λ i:Fin m=>q i.castSucc x' b false];rw[q (last m) x' b false];congr 1;dsimp [w',v,L];ring)).trans
   ((Ar (s x') (Fh _)).trans_eq (mul_one _))).trans <|
   ih d c w' (λ i _ _ h=>o i.castSucc _ _ λ j hj=>by rw[f _ _ _ (lt_trans hj i.isLt),f];exact h _ hj)
    e (λ _ _=>n _ _) (λ _ _=>g _ _) r
lemma F5{m:ℕ}{p:J}(c:0<=p)(b:p<=1)(w:Fin m->(Fin m->Bool)->J)(d:FF w)
   {W B:J} (e:0<W) (r:0<=B) (j:∀ i a,0<=w i a) (h:∀ i a,w i a<=W)
   (f:∀ a,∑ i:Fin m,p*w i a<=B) :
   (AL m (λ _=>p) (λ _=>c) (λ _=>b)).prob
    (λ a=>2*B<=∑ i : Fin m,if a i then w i a else 0)<=Z6 (-B/(4*W)):=by
 let P:=Kr m c b;let X x:=∑ i,if x i then w i x else 0;set l:=1/(2*W);set k:=(Z6 (l*W)-1)/W;have g : 0<l:=by positivity
 have q:k<=3/(4*W):=by
  have:=Kq (x:=(1/2:J)) (s:=1/2) (by norm_num) le_rfl (by norm_num)
  rw[show k=(Z6 (1/2:J)-1)/W by dsimp [k,l];congr 2;field_simp [e.ne']]
  exact (Yk (show Z6 (1/2:J)-1<=3/4 by linarith) e.le).trans_eq (by ring)
 have n:P.expect (λ x=>Z6 (l*X x))<=Z6 (k*B):=by
  rw[<- mul_one (Z6 (k*B)),<- div_le_iff₀' (Wm _),div_eq_inv_mul,<- Q8,<- P.my];have o:0<=k:=Qj (by linarith [one_le_exp (Fg g.le e.le)]) e.le
  exact (P.na λ x=>by rw[<- W5];exact Wp.2 (by nlinarith [f x])).trans (LR c b w d e j h g)
 exact (P.mExp (X:=X) g.le n).trans (Wp.2 (by have : -l*(2*B)+3/(4*W)*B=-B/(4*W):=(by dsimp [l];field_simp [e.ne'];ring);nlinarith))
lemma FG{c:Type*}[W2 c](P:Az c)
   {M:ℕ} (K:Fin M->c->Bool) {p:Fin M->J} (b:∀ i,0<=p i)
   (a:∀ S:O (Fin M),P.prob (λ w=>∀ i∈S,K i w=true)<=∏ i∈S,p i) {t:J} (o:0<t) :
   let μ:=∑ i:Fin M,p i
   P.prob (λ w=>μ+t<=∑ i : Fin M,if K i w then (1:J) else 0)<=Z6 (-t^2/(2*(μ+t/3))):=by
 intro u;let X w:=∑ i,if K i w then (1:J) else 0;let E (S:O (Fin M)) w:=∀ i∈S,K i w=true;have m:0<=u:=Hx λ i _=>b i
 by_cases l : u=0
 .
  exact (((P.mu (E₂:=λ w=>∃ i∈I,K i w=true) λ w h=>by_contra λ hn=>by push Not at hn;linarith [show X w=0 from sum_eq_zero λ i _=>by simp[hn i (Z0 i)]]).trans
   (P.nc I _)).trans (sum_nonpos λ i _=>by simpa[(sum_eq_zero_iff_of_nonneg λ j _=>b j).1 l i (Z0 i)] using a {i})).trans (Fh _)
 .
  obtain⟨d,n,id⟩:=Lw (Q9 m (Ne.symm l)) o zero_lt_one;set s:=t/(u+t/3);set y:=Z6 s-1;have k : 0<=y:=by linarith [one_le_exp d.le]
  have q w : Z6 (s*X w)=∑ S,y^#S*(if E S w then (1:J) else 0):=by
   dsimp [X];rw[Yz,exp_sum]
   simp_rw [show ∀ i,Z6 (s*if K i w then (1:J) else 0)=1+if K i w then y else 0 from λ i=>by cases K i w <;> simp[y]]
   rw[prod_one_add,powerset_univ];refine Fw λ S _=>?_
   by_cases h : E S w
   . rw[if_pos h,mul_one,prod_congr rfl λ i e=>if_pos (h i e),prod_const]
   . rw[if_neg h,mul_zero];simp only[E,not_forall] at h;obtain⟨i,e,r⟩:=h;exact prod_eq_zero e (by simp[r])
  refine (P.mExp (X:=X) (B:=s*u*(1+s/(2*(1-s/3)))) d.le (by
   simp_rw [q];rw[P.mz]
   exact ((DB (g:=λ S=>y^#S*∏ i∈S,p i) λ S _=>by
    rw[P.my,show (P.expect λ w=>if E S w then (1:J) else 0)=P.prob (E S) by convert (P.mo (E S)).symm]
    exact Ar (a S) (Jp k _)).trans_eq (by symm;rw[prod_one_add,powerset_univ];exact Fw λ S _=>by rw[prod_mul_distrib,prod_const,Y8])).trans <|
    ((prod_le_prod (f:=λ i=>1+p i*y) (g:=λ i=>Z6 (p i*y)) (λ i _=>by nlinarith [b i,k]) λ i _=>by linarith [JK (p i*y)]).trans_eq (by rw[<- exp_sum,<- Jh])).trans <|
     Wp.2 (by nlinarith [Ar (Kq d.le le_rfl n) m]))).trans_eq (Z8 Z6 (by simpa using id))
abbrev Ah n:=Z1 (Fin n)
abbrev A6 n:=O (Fin n)
abbrev Cj n:=O (O (Fin n))
abbrev Bg{α:Type*}[W2 α](p:α->Prop)[Zs p]:O α:=I.filter p
section
variable {α β:Type*}
lemma An{s:O α}{p:α->Prop}[Zs p]{a}:a∈s.filter p↔a∈s/\p a:=Y
lemma D8[Z5 β]{s:O α}{f:α->β}{b}:b∈s.image f↔∃ a∈s,f a=b:=Z9
lemma Ff[Z5 α]{s t:O α}{a}:a∈s\t↔a∈s/\a∉t:=Y0
lemma DZ{s t:O α}:F s t↔∀ ⦃a⦄,a∈s->a∉t:=Za
lemma Du{s t:O α}(h:s⊆t):#s<=#t:=Zf h
lemma C6[Z5 β]{s:O α}{f:α->β}(h:Injective f):#(s.image f)=#s:=Z7 s h
lemma Fv[Z5 α]{s t:O α}(h:F s t):#(s∪t)=#s+#t:=Zj h
lemma KU[Z5 α](s a b:O α):(#s:J)<=#(s\(a∪b))+#a+#b:=by exact_mod_cast (show #s<=#(s\(a∪b))+#a+#b by have:=le_card_sdiff (a∪b) s;have:=Zw a b;omega)
lemma HT[Z5 α]{u v a b:α}(h:({u,v}:O α)={a,b}):u=a/\v=b\/u=b/\v=a:=by simp only[Finset.ext_iff,Zd,Z2] at h;have:=h u;have:=h v;have:=h a;have:=h b;grind
end
lemma HW{n:ℕ}:#(I:A6 n)=n:=by rw[Y2,Zt]
lemma GZ{a b:ℕ}(h:(a:J)<=b):a<=b:=by exact_mod_cast h
def Ap{n:ℕ}(G:Z1 (Fin n))(M:O (O (Fin n))):Prop:=
 Aq M/\∀ e∈M,∃ u v:Fin n,e={u,v}/\G.Adj u v
def AK{n:ℕ}(M:O (O (Fin n))):Z1 (Fin n) where
 Adj u v:=u≠v/\({u,v}:O (Fin n))∈M
 symm:=⟨λ _ _ ⟨h,m⟩=>⟨h.symm,by rwa[Wf]⟩⟩
 loopless:=⟨λ _ ⟨h,_⟩=>h rfl⟩
def Aj{n:ℕ}(G:Z1 (Fin n)):O (O (Fin n)):=
 (I.powersetCard 2).filter (λ e=>∃ u v:Fin n,e={u,v}/\G.Adj u v)
lemma AY{n:ℕ}{G:Z1 (Fin n)}{e:O (Fin n)} :e∈Aj G↔∃ u v:Fin n,e={u,v}/\G.Adj u v:=⟨λ h=>(An.1 h).2,λ⟨u,v,e,h⟩=>An.2 ⟨Jw.2 ⟨Y6 _,e ▸ Yr h.ne⟩,u,v,e,h⟩⟩
lemma B4{n:ℕ}{G:Z1 (Fin n)}{u v:Fin n} :({u,v}:O (Fin n))∈Aj G↔G.Adj u v:=by rw[AY];exact⟨λ⟨_,_,e,h⟩=>(HT e).elim (λ⟨a,b⟩=>a ▸ b ▸ h) λ⟨a,b⟩=>a ▸ b ▸ h.symm,λ h=>⟨u,v,rfl,h⟩⟩
abbrev HV{n}{G:Ah n}{e}:=@AY n G e
abbrev GY{n}{G:Ah n}{u v}:=@B4 n G u v
lemma GF{n:ℕ}{G:Ah n}{M:Cj n}(a:Ap G M):AK M<=G:=λ _ _ ⟨_,m⟩=>GY.1 (HV.2 (a.2 _ m))
lemma Ez{n:ℕ}{H:Af n}{G:Z1 (Fin n)}
 {M:O (O (Fin n))} (c:G<=H.m4) (b:Ap G M) :
 M⊆H.edges:=λ e a=>by obtain⟨_,_,rfl,h⟩:=b.2 e a;exact (c h).2
lemma AT{n:ℕ}{G:Z1 (Fin n)}{u v:Fin n} :v∈A7 G u↔G.Adj u v:=by simp[A7]
abbrev Bh{n}{G:Ah n}{u v}:=@AT n G u v
lemma Ir{n:ℕ}{P Q:Fin n->Prop}{c:Zs λ u=>P u\/Q u}{e:Zs P}{d:Zs Q}(h:∀ u,¬ (P u/\Q u)):#(@Bg _ _ (λ u=>P u\/Q u) c)=#(@Bg _ _ P e)+#(@Bg _ _ Q d):=by rw[<- Fv (DZ.2 λ u a b=>h u ⟨(An.1 a).2,(An.1 b).2⟩)];congr 1;ext;simp[Bg]
lemma JJ{n:ℕ}{G:Ah n}{v:Fin n}{P Q:Fin n->Prop}[Zs P][Zs Q](b:∀ u,G.Adj v u↔P u\/Q u)(a:∀ u,¬ (P u/\Q u)):A9 G v=#(Bg P)+#(Bg Q):=by rw[A9,show A7 G v=Bg λ u=>P u\/Q u by ext;simp[Bh,b,Bg],Ir a]
lemma AI{n:ℕ}{M:O (O (Fin n))}(d:Aq M)(v:Fin n):A9 (AK M) v<=1:=by rw[A9,card_le_one];intro _ b _ a;have b:=Bh.1 b;have a:=Bh.1 a;by_contra c;exact DZ.1 (d _ b.2 _ a.2 λ e=>(HT e).elim (λ h=>c h.2) λ h=>a.1 h.1) (Zu v _) (Zu v _)
lemma BM{n:ℕ}{G:Ah n}{M:Cj n}(c:Ap G M)(v:Fin n) :A9 (AK M) v=if v∈A5 M then 1 else 0:=by
 split_ifs with hv
 .
  apply Qf (AI c.1 v);obtain⟨e,m,d⟩:=Zk.1 hv;obtain⟨a,b,rfl,h⟩:=c.2 e m;exact (Zd.1 d).elim (λ x=>Zv.2 ⟨b,Bh.2 ⟨x ▸ h.ne,x ▸ m⟩⟩)
   λ x=>Zv.2 ⟨a,Bh.2 ⟨Z2.1 x ▸ h.ne.symm,Z2.1 x ▸ Wf a b ▸ m⟩⟩
 . rw[A9,Jf,Zx];exact λ u f=>hv (Zk.2 ⟨{v,u},(Bh.1 f).2,Zu v _⟩)
lemma KT{n:ℕ}{G H:Ah n}(a:H<=G)(v:Fin n):A9 (G\H) v=A9 G v-A9 H v:=by rw[A9,show A7 (G\H) v=A7 G v\A7 H v by ext;simp[Bh,SimpleGraph.sdiff_adj],card_sdiff_of_subset λ _ h=>Bh.2 (a (Bh.1 h))];rfl
lemma B7{n:ℕ}{G:Z1 (Fin n)}
  {M:O (O (Fin n))} (a:Ap G M) (v:Fin n) :
  A9 (G\AK M) v=A9 G v-(if v∈A5 M then 1 else 0):=by
 rw[KT (GF a),BM a]
lemma Lu{n:ℕ}(G:Ah n)(A B:A6 n):Ab G A B=∑ a∈A,#(A7 G a∩B):=by rw[Ab,Yo,sum_product];exact Zb rfl λ _ _=>by rw[<- Yo];congr 1;ext;simp[Bh,and_comm]
lemma Hw{α β:Type*}[Z5 α][Z5 β](A:O α)(B:O β)(c:α->β->Prop)(h:∀ S⊆A,#S<=#(B.filter λ b=>∃ a∈S,c a b)) :∃ f:A->β,Injective f/\∀ a:A,f a∈B/\c a.1 (f a):=by
 obtain⟨g,e,d⟩:=(all_card_le_biUnion_card_iff_exists_injective λ a:A=>B.filter (c a.1)).1 λ s=>by
  rw[show s.biUnion (λ a:A=>B.filter (c a.1))=B.filter (λ b=>∃ a∈s.image Ju,c a b) by
    ext;simp only[Zk,An,D8];exact⟨λ⟨a,ha,h1,h2⟩=>⟨h1,a.1,⟨a,ha,rfl⟩,h2⟩,λ⟨h1,_,⟨a,ha,rfl⟩,h2⟩=>⟨a,ha,h1,h2⟩⟩,
   <- C6 Subtype.val_injective]
  exact h _ (image_subset_iff.2 λ a _=>a.2)
 exact⟨g,e,λ a=>An.1 (d a)⟩
lemma AF{n:ℕ}(G:Z1 (Fin n))(A B:O (Fin n))(g:F A B)(d:∀ S⊆A,#S<=(B.filter (λ b=>∃ a∈S,G.Adj a b)).card) :∃ M:O (O (Fin n)),Ap G M/\(∀ e∈M,∃ a∈A,∃ b∈B,e={a,b})/\A⊆A5 M/\A5 M⊆A∪B/\#M=#A:=by
 obtain⟨f,q,k⟩:=Hw A B G.Adj λ S s=>by convert d S s
 let M:=A.attach.image λ a=>({a.1,f a}:A6 n);have c:∀ a b:A,a.1≠f b:=λ a b h=>DZ.1 g a.2 (h ▸ (k b).1);have i:∀ e∈M,∃ a∈A,∃ b∈B,e={a,b}:=Qa.2 λ a _=>⟨a.1,a.2,f a,(k a).1,rfl⟩
 refine⟨M,⟨?_,Qa.2 λ a _=>⟨a.1,f a,rfl,(k a).2⟩⟩,i,λ a j=>Zk.2 ⟨{a,f ⟨a,j⟩},D8.2 ⟨⟨a,j⟩,Qy _ _,rfl⟩,Zu _ _⟩,λ _ p=>by obtain⟨e,m,o⟩:=Zk.1 p;obtain⟨a,j,b,r,rfl⟩:=i e m;exact (Zd.1 o).elim (· ▸ Zg B j) λ h=>Zp A (Z2.1 h ▸ r),?_⟩
 . intro _ u _ t l;obtain⟨a,_,rfl⟩:=D8.1 u;obtain⟨b,_,rfl⟩:=D8.1 t;refine DZ.2 λ _ x y=>?_;simp only[Zd,Z2] at x y;have:=c a b;have:=c b a;rcases x with rfl | rfl <;> rcases y with h | h <;> first | exact l (by rw[Jb h]) | exact l (by rw[q h]) | grind
 . rw[C6 λ a b e=>(HT e).elim (λ h=>Jb h.1) λ h=>Zc h.1 (c a b),card_attach]
lemma K6{n:ℕ}{G:Ah n}{A B:A6 n}(d:F A B)(f:#A=#B)
  {M:Cj n} (c:Ap G M) (i:A5 M⊆A∪B) (b:#M=#A):A5 M=A∪B:=by
 refine eq_of_subset_of_card_le i ?_;rw[Fv d,AZ c.1,Zb rfl (g:=λ _=>2) λ e h=>by obtain⟨_,_,rfl,a⟩:=c.2 e h;exact Yr a.ne]
 simp[b,f];omega
lemma F7{n:ℕ}{κ:Type*}[Z5 κ](hn:0 < n)(H:Z1 (Fin n))(C:O κ)(d:Fin n->O κ)(U:O (Fin n)){δ:J}(a3:0 < δ)(a2:7*δ*(n:J)<=(#C:J))(a4:∀ w:Fin n,A9 H w<=#C-(d w).card)(a1:(#U:J)<=δ*(n:J))(o:∀ u v:Fin n,H.Adj u v->u∈U\/v∈U)(k:∀ w:Fin n,((d w).card:J)<=δ*(n:J))(a0:∀ c∈C,((I.filter (λ w:Fin n=>c∈d w)).card:J)<=δ*(n:J)) :∃ φ:O (Fin n)->κ,(∀ e∈Aj H,φ e∈C)/\(∀ u v:Fin n,H.Adj u v->φ {u,v}∉d u/\φ {u,v}∉d v)/\(∀ z∈Aj H,∀ r∈Aj H,z≠r->(z∩r).Nonempty->φ z≠φ r):=by
 obtain⟨c0,_⟩:=(Zv (s:=C)).1 (J9 (α:=J).1 (by have : (0 : J) < n:=J9.2 hn;nlinarith))
 let E (S:A6 n):=(Aj H).filter λ e=>∃ w∈S,w∈e
 have hb:∀ S⊆U,∃ f:A6 n->κ,(∀ e∈E S,f e∈C/\∀ w∈e,f e∉d w)/\∀ x∈E S,∀ y∈E S,x≠y->(x∩y).Nonempty->f x≠f y:=by
  intro S;induction S using Finset.induction with
  | empty=>intro _;exact⟨λ _=>c0,by simp[E],by simp[E]⟩
  | @insert u S hu' ih=>
   intro hU;obtain⟨p,j,hp⟩:=ih ((Jz u S).trans hU);let us w:=((E S).filter (w∈·)).image p
   have hE:∀ e∈E S,∀ w∈e,w∉S->∃ s∈S,e={w,s}/\H.Adj w s:=λ e m w we l=>by obtain⟨eG,s,hs,se⟩:=An.1 m;obtain⟨a,b,rfl,q⟩:=HV.1 eG;simp only[Zd,Z2] at we se;rcases we with rfl | rfl <;> rcases se with rfl | rfl <;> first | exact Zc hs l | exact⟨s,hs,rfl,q⟩ | exact⟨s,hs,Wf _ _,q.symm⟩
   have hu:∀ w∉S,#(us w)<=#((A7 H w).filter (·∈S)):=λ w l=>
    (Q1 λ x i y h2 eq=>by_contra λ ne=>by rw[Jg,An] at i h2;exact hp x i.1 y h2.1 ne ⟨w,Z4.2 ⟨i.2,h2.2⟩⟩ eq).trans_le
    ((Du (t:=((A7 H w).filter (·∈S)).image ({w,·})) λ e m=>by obtain⟨s,hs,rfl,q⟩:=hE e (An.1 m).1 w (An.1 m).2 l;exact D8.2 ⟨s,An.2 ⟨Bh.2 q,hs⟩,rfl⟩).trans Yt)
   let A:=(A7 H u).filter (·∉S);let K:=d u∪us u;let B:=C\K
   have hB:#A<=#B:=by have:=hu u hu';have:=le_card_sdiff K C;have:=Zw (d u) (us u);have:=Zo (s:=A7 H u) (p:=(·∈S));have:=a4 u;dsimp [A,B,K,A9] at *;omega
   let ad v c:=c∉d v/\c∉us v;have hS:(#S:J)<=δ*n:=(AC ((Jz u S).trans hU)).trans a1;have hR:∀ w∉S,(#(us w):J)<=δ*n:=λ w l=>We (by exact_mod_cast (hu w l).trans (Du λ _ h=>(An.1 h).2)) hS
   have dA:∀ v∈A,3*δ*n<=#(B.filter (ad v)):=λ v hv=>by
    rw[show B.filter (ad v)=C\(K∪(d v∪us v)) by ext;simp[B,K,ad,not_or,and_assoc]]
    linarith [KU C K (d v∪us v),BF (d u) (us u),BF (d v) (us v),a2,k u,k v,hR u hu',hR v (An.1 hv).2]
   have dB:∀ c∈B,(#A:J)-2*δ*n<=#(A.filter (ad · c)):=λ c hc=>by
    let b1:=A.filter (c∈d ·);let b2:=A.filter (c∈us ·);let f9 s:=b2.filter λ v=>({v,s}:A6 n)∈E S/\p {v,s}=c
    have a5:#b2<=#S:=((Du (t:=S.biUnion f9) λ v hv=>by
     obtain⟨e,m,j⟩:=D8.1 (An.1 hv).2;obtain⟨s,hs,rfl,_⟩:=hE e (An.1 m).1 v (An.1 m).2 (An.1 (An.1 hv).1).2
     exact Zk.2 ⟨s,hs,An.2 ⟨hv,(An.1 m).1,j⟩⟩).trans W6).trans
     ((sum_le_card_nsmul S _ 1 λ s hs=>card_le_one.2 λ x i y h2=>
      (HT (by_contra λ ne=>hp _ (An.1 i).2.1 _ (An.1 h2).2.1 ne ⟨s,by simp⟩ ((An.1 i).2.2.trans (An.1 h2).2.2.symm))).elim
       And.left λ h=>Zc (h.1 ▸ hs) (An.1 (An.1 (An.1 i).1).1).2).trans (by simp))
    rw[show A.filter (ad · c)=A\(b1∪b2) by ext;simp[b1,b2,ad];grind]
    linarith [KU A b1 b2,(AC (A:=b1) λ _ h=>An.2 ⟨Z0 _,(An.1 h).2⟩).trans (a0 c (Ff.1 hc).1),We (by exact_mod_cast a5 : (#b2:J)<=#S) hS]
   obtain⟨f,hi,hf⟩:=Hw A B ad λ T hT=>by
    rcases T.eq_empty_or_nonempty with rfl | ⟨a,q⟩;· simp
    let N:=B.filter λ b=>∃ a∈T,ad a b;convert (show #T<=#N by
     by_contra h;push Not at h;have:=Du hT;have:=card_sdiff_of_subset (show N⊆B from Zh _ _);obtain⟨b,hb⟩:(B\N).Nonempty:=Zv.1 (by omega);rw[Ff] at hb
     have i:=(dA a (hT q)).trans (AC (B:=N) λ _ x=>An.2 ⟨(An.1 x).1,a,q,(An.1 x).2⟩);have h2:=(dB b hb.1).trans (AC (B:=A\T) λ _ x=>Ff.2 ⟨(An.1 x).1,λ ht=>hb.2 (An.2 ⟨hb.1,_,ht,(An.1 x).2⟩)⟩)
     rw[B0 hT] at h2;have h3:(#N:J) < #T:=(by exact_mod_cast h);nlinarith [i,h2,h3,a3])
   have nw:∀ e∈E (insert u S),e∉E S->∃ v:A,e={u,v.1}:=λ e i h0=>by
    obtain⟨eG,w,wI,we⟩:=An.1 i;rw[(Zd.1 wI).resolve_right λ h=>h0 (An.2 ⟨eG,w,h,we⟩)] at we;obtain⟨a,b,rfl,q⟩:=HV.1 eG
    have mk:∀ x,({u,x}:A6 n)={a,b}->H.Adj u x->∃ v:A,({a,b}:A6 n)={u,v.1}:=λ x eq hx=>
     ⟨⟨x,An.2 ⟨Bh.2 hx,λ hv=>h0 (An.2 ⟨eG,x,hv,eq ▸ by simp⟩)⟩⟩,eq.symm⟩
    rcases Zd.1 we with rfl | h2;exact mk b rfl q;exact mk a (Z2.1 h2 ▸ Wf _ _) (Z2.1 h2 ▸ q.symm)
   let g e:=if h : ∃ v : A,e={u,v.1} then f h.choose else p e
   have po:∀ e∈E S,g e=p e:=λ e m=>Jm λ⟨v,eq⟩=>by obtain⟨_,w,l,we⟩:=An.1 (eq ▸ m);exact (Zd.1 we).elim (λ h=>Zc (h ▸ l) hu') λ h=>(An.1 v.2).2 (Z2.1 h ▸ l)
   have pn:∀ v:A,g {u,v.1}=f v:=λ v=>by have h:∃ w:A,({u,v.1}:A6 n)={u,w.1}:=⟨v,rfl⟩;rw[show g {u,v.1}=f h.choose from Zz h];congr 1;apply Jb;exact (HT h.choose_spec.symm).elim And.right λ x=>Zc x.1 (Bh.1 (An.1 v.2).1).ne
   have mx:∀ x∈E S,∀ v:A,(x∩{u,v.1}).Nonempty->p x≠f v:=λ x i v ⟨_,l⟩ eq=>by
    rw[Z4] at l;rcases Zd.1 l.2 with rfl | h2
    . exact (Ff.1 (hf v).1).2 (Zp _ (D8.2 ⟨x,An.2 ⟨i,l.1⟩,eq⟩))
    . exact (hf v).2.2 (D8.2 ⟨x,An.2 ⟨i,Z2.1 h2 ▸ l.1⟩,eq⟩)
   refine⟨g,λ e m=>?_,λ x i y h2 ne hn=>?_⟩
   .
     by_cases h0 : e∈E S
     . exact po e h0 ▸ j e h0
     . obtain⟨v,rfl⟩:=nw e m h0;rw[pn];exact⟨(Ff.1 (hf v).1).1,λ w l=>(Zd.1 l).elim (λ h=>h ▸ λ x=>(Ff.1 (hf v).1).2 (Zg _ x)) (λ h=>Z2.1 h ▸ (hf v).2.1)⟩
   .
     by_cases o1 : x∈E S <;> by_cases o2 : y∈E S
     . rw[po x o1,po y o2];exact hp x o1 y o2 ne hn
     . obtain⟨v,rfl⟩:=nw y h2 o2;rw[po x o1,pn];exact mx x o1 v hn
     . obtain⟨v,rfl⟩:=nw x i o1;rw[pn,po y o2];exact (mx y o2 v (by rwa[Wj])).symm
     . obtain⟨a,rfl⟩:=nw x i o1;obtain⟨b,rfl⟩:=nw y h2 o2;rw[pn,pn];exact λ eq=>ne (by rw[hi eq])
 obtain⟨f,j,hp⟩:=hb U Subset.rfl
 have a6:E U=Aj H:=subset_antisymm (Zh _ _) λ e m=>by obtain⟨a,b,rfl,q⟩:=HV.1 m;exact An.2 ⟨m,(o a b q).elim (⟨a,·,by simp⟩) (⟨b,·,by simp⟩)⟩
 rw[a6] at j hp;exact⟨f,λ e h=>(j e h).1,λ x y h=>⟨(j _ (GY.2 h)).2 x (by simp),(j _ (GY.2 h)).2 y (by simp)⟩,hp⟩
lemma HU{n:ℕ}{G:Ah n}{S B:A6 n}{a:Fin n}(c:a∈S) :(#(A7 G a∩B):J)<=#(B.filter λ b=>∃ x∈S,G.Adj x b):=AC λ _ h=>by rw[Z4,Bh] at h;exact An.2 ⟨h.2,a,c,h.1⟩
lemma KS{n:ℕ}(G:Ah n){S B:A6 n}{ρ e d:J}(j:S.Nonempty)(i:∀ a∈S,d<=#(A7 G a∩B))(g:(Ab G S (B.filter λ b=>∃ a∈S,G.Adj a b):J)<=(ρ+e)*#S*#(B.filter λ b=>∃ a∈S,G.Adj a b)) :d<=(ρ+e)*#(B.filter λ b=>∃ a∈S,G.Adj a b):=by
 set N:=B.filter λ b=>∃ a∈S,G.Adj a b
 have c:d*#S<=Ab G S N:=by rw[Lu,Yy,Y8];refine BE λ a f=>(i a f).trans (AC λ _ h=>by rw[Z4,Bh] at h;exact Z4.2 ⟨Bh.2 h.1,An.2 ⟨h.2,a,f,h.1⟩⟩)
 nlinarith only[c,g,(J9 (α:=J)).2 j.card_pos]
lemma FY{n:ℕ}(H:Z1 (Fin n))(A B:O (Fin n))
   {ρ g:J} (o:0 < g) (k:g < ρ) (c:F A B) (i:DM H ρ g)
   (l:g*(n:J)<=ρ*(#A:J))
   (d:∀ v∈A,2*ρ*(#A:J)<=((A7 H v∩B).card:J)) :
   ∃ M:O (O (Fin n)),Ap H M/\(∀ e∈M,∃ a∈A,∃ b∈B,e={a,b})/\A⊆A5 M/\A5 M⊆A∪B/\#M=#A:=by
 refine AF H A B c λ S j=>?_;rcases S.eq_empty_or_nonempty with rfl | ⟨m,f⟩;· simp
 set N:=B.filter λ b=>∃ a∈S,H.Adj a b;have q:=(d m (j f)).trans (HU f)
 by_cases h : (#S:J) < g*n;· exact GZ (by linarith)
 .
  push Not at h;have r:=KS H ⟨m,f⟩ (λ a p=>d a (j p)) (i S N (c.mono j (Zh _ _)) h (by linarith))
  exact GZ ((AC j).trans (by nlinarith))
lemma FX{n:ℕ}(G:Z1 (Fin n))(U:O (Fin n))
    {ρ r:J} (f:0 < ρ) (a4:ρ<=1) (a5:0 < r) (d:r<=ρ/20)
    (a3:Even #U) (g:100000/ρ^4<=(#U:J))
    (a6:∀ S⊆U,∀ T⊆U,F S T ->r*(#U:J)<=(#S:J)->r*(#U:J)<=(#T:J) ->(Ab G S T:J)<=(ρ+r)*(#S:J)*(#T:J))
    (z:∀ v∈U,(3/4:J)*ρ*(#U:J)<=((A7 G v∩U).card:J)) :
    ∃ M:O (O (Fin n)),Ap G M/\A5 M=U:=by
 obtain⟨h,_⟩:=a3;have hm : #U=2*h:=by omega
 have hm':100000<=(#U:J)*ρ^4:=(Ze (Wn f 4)).1 g;have hU:(100000:J)<=#U:=by nlinarith only[hm',(pow_le_one₀ f.le a4 : ρ^4<=1),Wn f 4]
 have hp:0 < h:=by have : 2<=#U:=GZ (by push_cast;linarith only[hU]);omega
 have hr:(h:J)=#U/2:=by have : (#U:J)=2*h:=(by exact_mod_cast hm);linarith only[this]
 have _:=a5;have U0 : 0 < (#U:J):=by linarith only[hU]
 set t:J:=ρ*#U/24;set x:J:=ρ^2*#U/144;have t0:0 < t:=by dsimp [t];positivity
 have tx:-2*t^2/h=-x:=by dsimp [t,x];rw[hr];field_simp [U0.ne'];ring
 have h2:(#U:J)*2*Z6 (-x) < 1:=by
  have x0:0 < x:=(by dsimp [x];positivity);have h3:=Real.sum_le_exp_of_nonneg x0.le 3;simp[sum_range_succ,J0] at h3
  have:4*(#U:J)<=x^2:=(by dsimp [x];nlinarith only[hU,hm']);rw[Q8,mul_inv_lt_iff₀ (Wm x),one_mul];linarith only[this,h3,x0]
 let eU:=U.equivFinOfCardEq hm;let p (i:Fin h):=(eU.symm ⟨2*i.val,by omega⟩).1;let q (i:Fin h):=(eU.symm ⟨2*i.val+1,by omega⟩).1
 let s (w:Fin h->Bool) i:=if w i then p i else q i;let l w:=I.image (s w);let e (w:Fin h->Bool) i:=!(w i)
 have hx : ∀ i j (b1 b2 : Bool),(if b1 then p i else q i)=(if b2 then p j else q j)->i=j/\b1=b2:=λ i j b1 b2 h=>by
  cases b1 <;> cases b2 <;> simp only[p,q,ite_true,ite_false,Bool.false_eq_true] at h <;>
   have:=Z8 Fin.val (eU.symm.injective (Jb h)) <;> dsimp only at this <;> first|exact⟨Ja (by omega),rfl⟩|omega
 have hi:∀ w,Injective (s w):=λ _ _ _ h=>(hx _ _ _ _ h).1;have m:∀ w,l w⊆U:=λ _=>image_subset_iff.2 λ _ _=>by dsimp [s];split_ifs <;> exact (eU.symm _).2
 have u:∀ w,#(l w)=h:=λ w=>by rw[C6 (hi w),HW]
 have hd':∀ w,F (l w) (l (e w)):=λ w=>DZ.2 λ _ h1 h2=>by obtain⟨i,_,rfl⟩:=D8.1 h1;obtain⟨j,_,h⟩:=D8.1 h2;obtain⟨rfl,hb⟩:=hx i j _ _ h.symm;cases h : w i <;> simp[e,h] at hb
 have hu':∀ w,l w∪l (e w)=U:=λ w=>eq_of_subset_of_card_le (Wg (m w) (m _)) (by rw[Fv (hd' w),u,u];omega)
 let Pi:Fin h->Az Bool:=λ _=>BB (1/2) (by norm_num) (by norm_num);let P:=AA Pi
 let fv v w:J:=∑ i : Fin h,if G.Adj v (s w i) then 1 else 0
 have fe:∀ v w,fv v w=#(A7 G v∩l w):=λ v w=>by
  rw[show A7 G v∩l w=(Bg λ i=>G.Adj v (s w i)).image (s w) by ext;simp[Bh,l,Bg];grind,C6 (hi w),Yo,Yy]
  exact Zb rfl λ _ _=>by split_ifs <;> simp
 have fs:∀ v w,fv v w+fv v (e w)=#(A7 G v∩U):=λ v w=>by rw[fe,fe,<- J5,<- Fv ((hd' w).mono Y5 Y5),<- inter_union_distrib_left,hu' w]
 have Ef:∀ v,P.expect (fv v)=(#(A7 G v∩U):J)/2:=λ v=>by
  have iv:Involutive e:=λ _=>funext λ _=>Bool.not_not _;let sw:(Fin h->Bool) ≃ _:=⟨e,e,iv,iv⟩
  have h1:P.expect (λ w=>fv v (e w))=P.expect (fv v):=by
   change ∑ w,P.w w*fv v (e w)=_
   exact (Zb rfl λ w _=>Z8 (·*fv v (e w)) (show P.w w=P.w (sw w) by dsimp [P,Pi,AA,sw,e,BB];exact prod_congr rfl λ i _=>by cases w i <;> norm_num)).trans (Equiv.sum_comp sw λ w=>P.w w*fv v w)
  have h2:P.expect (fv v)+P.expect (λ w=>fv v (e w))=#(A7 G v∩U):=by rw[<- P.mw,show (λ w=>fv v w+fv v (e w))=λ _=>_ from funext (fs v),P.mv]
  linarith only[h1,h2]
 have df:∀ v w k b,|fv v (update w k b)-fv v w|<=1:=λ v w k b=>by dsimp [fv];rw[<- Jo,sum_eq_single k (λ i _ ne=>by simp[s,ne]) (by simp)];split_ifs <;> norm_num
 have sc:∑ _:Fin h,(1:J)^2<=h:=by simp
 let o:Fin n × Bool->(Fin h->Bool)->Prop:=λ⟨v,b⟩ w=>cond b (fv v w) (fv v (e w)) < ρ*#U/3
 have hl:∑ p∈U ×ˢ (I:O Bool),P.prob (o p) < 1:=(Ax (c:=Z6 (-x)) λ⟨v,b⟩ h'=>by
  have hv:=(Ym.1 h').1;have eV:=Ef v;dsimp [P] at eV;cases b
  .
    exact (P.mu λ w h=>by dsimp [t,o] at h ⊢;linarith only[fs v w,eV,z v hv,h]).trans
     (tx ▸ EH Pi (fv v) (λ _=>1) (λ _=>zero_le_one) (df v) t0 (J9.2 hp) sc)
  .
    exact (P.mu λ w h=>by dsimp [t,o] at h ⊢;linarith only[eV,z v hv,h]).trans
     (tx ▸ CD Pi (fv v) (λ _=>1) (λ _=>zero_le_one) (df v) t0 (J9.2 hp) sc)).trans_lt
  (by rw[Yx,Y2,Fintype.card_bool];push_cast;exact h2)
 obtain⟨w,hw⟩:=P.exists_not_of_sum_prob_lt_one (U ×ˢ I) o hl;let A:=l w;let B:=l (e w)
 have hg:∀ v∈U,ρ*#U/3<=#(A7 G v∩A)/\ρ*#U/3<=#(A7 G v∩B):=λ v hv=>
  ⟨by rw[<- fe];exact not_lt.1 (hw (v,true) (Ym.2 ⟨hv,Z0 _⟩)),
   by rw[<- fe];exact not_lt.1 (hw (v,false) (Ym.2 ⟨hv,Z0 _⟩))⟩
 have st:∀{X y9},X⊆U->y9⊆U->F X y9->(∀ x∈X,ρ*#U/3<=#(A7 G x∩y9)) ->X.Nonempty->r*#U<=#X->(3/10:J)*#U<=#(y9.filter λ y=>∃ x∈X,G.Adj x y):=λ{X y9} hX hY hXY hXd ⟨x0,hx0⟩ hXb=>by
   have h1:=KS G ⟨x0,hx0⟩ hXd (a6 X hX _ ((Zh _ _).trans hY) (hXY.mono_right (Zh _ _)) hXb (by nlinarith only[(hXd x0 hx0).trans (HU hx0),d,hU]))
   nlinarith only[h1,d,f,Y7 (α:=J) #(y9.filter λ y=>∃ x∈X,G.Adj x y)]
 obtain⟨M,hM,_,_,hV,a8⟩:=AF G A B (hd' w) λ S hS=>by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a0,a2⟩;· simp
  set N:=B.filter λ b=>∃ a∈S,G.Adj a b
  by_cases sS : (#S:J) < r*#U
  . exact GZ (by nlinarith only[sS,(hg a0 (m w (hS a2))).2.trans (HU a2),d,hU])
  .
    push Not at sS;set T:=B\N;rcases T.eq_empty_or_nonempty with a7 | ⟨b0,a1⟩
    . have:=Du hS;have:=Du (sdiff_eq_empty_iff_subset.1 a7);have:#A=#B:=(u w).trans (u _).symm;omega
    .
      set NT:=A.filter λ a=>∃ b∈T,G.Adj b a;have hN:F NT S:=DZ.2 λ a h1 h2=>by obtain⟨b,hb,ha⟩:=(An.1 h1).2;exact (Ff.1 hb).2 (An.2 ⟨(Ff.1 hb).1,a,h2,ha.symm⟩)
      have hL:(#S:J)+#NT<=h:=by exact_mod_cast ((Fv hN.symm).symm.trans_le (Du (Wg hS (Zh _ _)))).trans_eq (u w)
      by_cases sT : (#T:J) < r*#U
      .
       have hT:(#T:J)+#N=h:=by exact_mod_cast (Zn (Zh _ B)).trans (u _)
       exact GZ (by nlinarith only[hL,hT,sT,(hg b0 (m _ (Ff.1 a1).1)).1.trans (HU a1),d,hU])
      . push Not at sT;have N3:=st (hS.trans (m w)) (m _) ((hd' w).mono_left hS) (λ a ha=>(hg a (m w (hS ha))).2) ⟨a0,a2⟩ sS;have a9:=st (Yq.trans (m _)) (m w) ((hd' w).symm.mono_left Yq) (λ b hb=>(hg b (m _ (Ff.1 hb).1)).1) ⟨b0,a1⟩ sT;exact GZ (by linarith only[hL,a9,N3,hr])
 exact⟨M,hM,hu' w ▸ K6 (hd' w) ((u w).trans (u _).symm) hM hV a8⟩
lemma Ct{n:ℕ}(A B:O (Fin n))(c:F A B)(m:#A=#B) :∀(d:ℕ) (G:Z1 (Fin n)),(∀ u v,G.Adj u v->(u∈A/\v∈B)\/(u∈B/\v∈A)) ->(∀ a∈A,(A7 G a∩B).card=d) ->(∀ b∈B,(A7 G b∩A).card=d) ->∃ M:Fin d->O (O (Fin n)),(∀ i,Ap G (M i)/\A5 (M i)=A∪B)/\(∀ i j,i≠j->F (M i) (M j))/\(∀ u v,G.Adj u v↔∃ i,(AK (M i)).Adj u v):=by
 intro d;induction d with
 | zero=>
  intro G l o _;refine⟨X2,λ i=>i.elim0,λ i=>i.elim0,λ u v=>⟨λ f=>False.elim ?_,λ⟨i,_⟩=>i.elim0⟩⟩;rcases l u v f with ⟨z,w⟩ | ⟨z,w⟩
  . have:=Zv.2 ⟨v,Z4.2 ⟨Bh.2 f,w⟩⟩;rw[o u z] at this;omega
  . have:=Zv.2 ⟨u,Z4.2 ⟨Bh.2 f.symm,z⟩⟩;rw[o v w] at this;omega
 | succ d ih=>
  intro G l o hB
  obtain⟨r,p,_,_,a0,c0⟩:=AF G A B c λ S hS=>by
   set N:=B.filter λ b=>∃ a∈S,G.Adj a b
   have h1:(d+1)*#S=Ab G S N:=by rw[Lu,Zb rfl λ a f=>by rw[show A7 G a∩N=A7 G a∩B by ext;simp[N,Bh];exact λ h _=>⟨a,f,h⟩,o a (hS f)],Ys,smul_eq_mul,Y8]
   have h2:Ab G S N<=(d+1)*#N:=by
    rw[Ab,Yo,sum_product_right];exact (Zl (g:=λ b=>#(A7 G b∩A)) λ b _=>by rw[<- Yo];exact Du λ a f=>by rw[An] at f;exact Z4.2 ⟨Bh.2 f.2.symm,hS f.1⟩).trans_eq
     (by rw[Zb rfl λ b l=>hB b (An.1 l).1,Ys,smul_eq_mul,Y8])
   exact Nat.le_of_mul_le_mul_left (h1.le.trans h2) (Nat.succ_pos d)
  have v0:=K6 c m p a0 c0;let G':=G\AK r
  have sd:∀ X k:A6 n,F X k->X⊆A∪B->(∀ u v,G.Adj u v->(u∈X/\v∈k)\/(u∈k/\v∈X)) ->(∀ x∈X,#(A7 G x∩k)=d+1)->∀ x∈X,#(A7 G' x∩k)=d:=λ X k hd hX bi fX x t=>by have sY:A7 G x⊆k:=λ y hy=>(bi x y (Bh.1 hy)).elim And.right λ h=>Zc h.1 (DZ.1 hd t);rw[inter_eq_left.2 (show A7 G' x⊆k from λ _ h=>sY (Bh.2 (Bh.1 h).1))];change A9 G' x=d;rw[B7 p x,v0,if_pos (hX t)];have:A9 G x=d+1:=(by rw[A9,<- inter_eq_left.2 sY,fX x t]);omega
  obtain⟨M',q,Md,Mc⟩:=ih G' (λ _ _ h=>l _ _ h.1) (sd A B c W4 l o) (sd B A c.symm Q3 (λ _ _ h=>(l _ _ h).symm) hB);have d0:∀ j,F r (M' j):=λ j=>DZ.2 λ e h0 h'=>by obtain⟨_,_,rfl,h⟩:=(q j).1.2 e h';exact h.2 ⟨h.1.ne,h0⟩
  refine⟨Fin.cons r M',Fin.cases ⟨p,v0⟩ λ j=>⟨⟨(q j).1.1,λ e he=>let ⟨u,v,e,h⟩:=(q j).1.2 e he;⟨u,v,e,h.1⟩⟩,(q j).2⟩,Fin.cases (Fin.cases (Zc rfl) λ s _=>d0 s) λ i'=>Fin.cases (λ _=>(d0 i').symm) λ s h=>Md i' s λ e=>h (Z8 Fin.succ e),λ u v=>⟨λ h=>?_,λ⟨i,hi⟩=>by cases i using Fin.cases with | zero=>exact GF p hi | succ j=>exact ((Mc u v).2 ⟨j,hi⟩).1⟩⟩
  by_cases hm : (AK r).Adj u v;· exact⟨0,by simpa using hm⟩
  . obtain⟨j,hj⟩:=(Mc u v).1 ⟨h,hm⟩;exact⟨j.succ,by simpa using hj⟩
section
open Sum (inl inr)
lemma Ed{n:ℕ}(G:Z1 (Fin n))(A B:O (Fin n))(a0:F A B)(a1:#A=#B)(r:ℕ)(m:∀ X⊆A,∀ c⊆B,r*#A<=Ab G (A\X) (B\c)+r*#X+r*#c) :∃ W:Z1 (Fin n),W<=G/\(∀ u v,W.Adj u v->(u∈A/\v∈B)\/(u∈B/\v∈A))/\(∀ a∈A,(A7 W a∩B).card=r)/\(∀ b∈B,(A7 W b∩A).card=r):=by
 let l:=(A ×ˢ B).filter λ p=>G.Adj p.1 p.2;have gP:∀ g:l,g.1.1∈A/\g.1.2∈B:=λ g=>Ym.1 (An.1 g.2).1
 let w:((A × Fin r) ⊕ l)->((B × Fin r) ⊕ l)->Prop
  | inl (a,_),inr e=>e.1.1=a.1 | inr e,inl (b,_)=>e.1.2=b.1 | inr e,inr e'=>e=e' | inl _,inl _=>False
 have sc:∀{T P:A6 n},P⊆T->#(Bg λ x:T=>x.1∈P)=#P:=λ h=>by rw[<- C6 Subtype.val_injective];congr 1;ext;simp[Bg];exact λ x=>h x
 obtain⟨f,fi,o⟩:=Hw (I:O ((A × Fin r) ⊕ l)) (I:O ((B × Fin r) ⊕ l)) w λ S _=>by
  let SA:=Bg (λ p:A × Fin r=>inl p∈S);let SE:=Bg (λ g:l=>inr g∈S)
  have:#S=#SA+#SE:=by rw[show S=SA.image inl∪SE.image inr by ext x;cases x <;> simp[SA,SE,Bg],Fv (DZ.2 λ _ a b=>by rcases D8.1 a with ⟨_,_,rfl⟩;simp at b),C6 Sum.inl_injective,C6 Sum.inr_injective]
  let X':=SA.image (·.1.1);let c:=SE.image (·.1.2);have hX:X'⊆A:=image_subset_iff.2 λ p _=>p.1.2;have hY:c⊆B:=image_subset_iff.2 λ g _=>(gP g).2
  have:#SA<=r*#X':=(Du (t:=Bg (λ a:A=>a.1∈X') ×ˢ (I:O (Fin r))) λ _ h=>
   Ym.2 ⟨An.2 ⟨Z0 _,Y4 _ h⟩,Z0 _⟩).trans_eq (by rw[Yx,sc hX,HW,Y8])
  let YB:=Bg (λ b:B=>b.1∈c) ×ˢ (I:O (Fin r));let EC:=Bg λ g:l=>g.1.1∈X'/\g.1.2∈B\c
  have a4:#EC=Ab G X' (B\c):=by rw[Ab,<- C6 Subtype.val_injective];congr 1;ext ⟨a,b⟩;simp[EC,l,Bg];exact λ ha hb _ _=>⟨hX ha,hb⟩
  have hN:r*#c+#SE+Ab G X' (B\c)<=#(Bg λ v:(B × Fin r) ⊕ l=>∃ u∈S,w u v):=by
   have d2:F SE EC:=DZ.2 λ g a b=>(Ff.1 (An.1 b).2.2).2 (Y4 _ a)
   have:=Du (s:=YB.image inl∪(SE∪EC).image inr) (t:=Bg λ v=>∃ u∈S,w u v) (Wg
    (image_subset_iff.2 λ⟨_,_⟩ h=>by obtain⟨g,d,gb⟩:=D8.1 (An.1 (Ym.1 h).1).2;exact An.2 ⟨Z0 _,inr g,(An.1 d).2,gb⟩)
    (image_subset_iff.2 λ g d=>(Y9.1 d).elim (λ h=>An.2 ⟨Z0 _,inr g,(An.1 h).2,rfl⟩)
     λ h=>by obtain⟨p,hp,pg⟩:=D8.1 (An.1 h).2.1;exact An.2 ⟨Z0 _,inl p,(An.1 hp).2,pg.symm⟩))
   rw[Fv (DZ.2 λ _ a b=>by rcases D8.1 a with ⟨_,_,rfl⟩;simp at b),C6 Sum.inl_injective,C6 Sum.inr_injective,Yx,sc hY,HW,Fv d2,a4,Y8 #c r] at this;omega
  have hm:=m (A\X') Yq c hY;rw[Finset.sdiff_sdiff_eq_self hX,card_sdiff_of_subset hX] at hm;have:r*(#A-#X')+r*#X'=r*#A:=(by rw[<- Nat.mul_add,Nat.sub_add_cancel (Du hX)]);dsimp [Bg] at hN;omega
 have ij:Injective λ x=>f ⟨x,Z0 _⟩:=λ _ _ h=>Z8 Ju (fi h);let e:((A × Fin r) ⊕ l) ≃ ((B × Fin r) ⊕ l):=Equiv.ofBijective _ ⟨ij,(Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by simp[a1]))).1 ij⟩
 have ea:∀ x,w x (e x):=λ x=>(o ⟨x,Z0 _⟩).2;have eS:∀{x y},e.symm y=x->e x=y:=λ h=>h ▸ e.apply_symm_apply _;let E:=Bg λ g:l=>(e (inr g)).isLeft
 have Er:∀ g:l,g∉E->e (inr g)=inr g:=λ g d=>by
  cases h : e (inr g) with | inl _=>exact Zc (An.2 ⟨Z0 _,by simp[h]⟩) d | inr _=>have:=ea (inr g);rw[h] at this;exact Z8 inr this.symm
 let W:Ah n:={Adj:=λ u v=>(∃ g∈E,g.1=(u,v))\/(∃ g∈E,g.1=(v,u)),symm:=⟨λ _ _ h=>h.symm⟩,loopless:=⟨λ u h=>by rcases h with ⟨g,_,h⟩ | ⟨g,_,h⟩ <;> exact G.loopless.irrefl u (by have:=(An.1 g.2).2;rwa[h] at this)⟩ }
 have Wa:∀ a∈A,∀ b∈B,W.Adj a b↔∃ g∈E,g.1=(a,b):=λ _ _ b hb=>
  ⟨λ h=>h.resolve_right λ⟨g,_,d⟩=>DZ.1 a0 (by have:=(gP g).1;rwa[d] at this) hb,Or.inl⟩
 have a2:∀{X c:A6 n} (q:(X × Fin r) ⊕ l ≃ (c × Fin r) ⊕ l) (p:l->Fin n × Fin n),Injective p->(∀ g,(p g).2∈c)->(∀ x∈X,∀ y∈c,W.Adj x y↔∃ g∈E,p g=(x,y)) ->(∀ x i,∃ g∈E,q (inl (x,i))=inr g/\(p g).1=x.1)->(∀ g∈E,∃ x i,q (inl (x,i))=inr g/\(p g).1=x.1) ->∀ x:X,#(A7 W x.1∩c)=r:=λ{X c} q p hp hY hw f1 f2 x=>by
  rw[show A7 W x.1∩c=(E.filter λ g=>(p g).1=x.1).image λ g=>(p g).2 by
    ext y;simp only[Z4,Bh,D8,An]
    exact⟨λ⟨a,b⟩=>by obtain⟨g,d,e⟩:=(hw x.1 x.2 y b).1 a;exact⟨g,⟨d,Z8 Prod.fst e⟩,Z8 Prod.snd e⟩,λ⟨g,⟨d,a⟩,b⟩=>⟨(hw x.1 x.2 y (b ▸ hY g)).2 ⟨g,d,Qo a b⟩,b ▸ hY g⟩⟩,
   Q1 λ _ h1 _ k h=>hp (Qo ((An.1 (Jg.1 h1)).2.trans (An.1 (Jg.1 k)).2.symm) h),
   <- C6 (Sum.inr_injective (α:=c × Fin r)),
   show (E.filter λ g=>(p g).1=x.1).image inr=I.image λ i : Fin r=>q (inl (x,i)) by
    ext z;simp only[D8,An,Z0,Yc]
    exact⟨λ⟨g,⟨d,h1⟩,hz⟩=>by obtain⟨x',i,o,a3⟩:=f2 g d;exact⟨i,by rw[show x=x' from Jb (h1.symm.trans a3),o,hz]⟩,λ⟨i,hi⟩=>by obtain⟨g,d,o,h1⟩:=f1 x i;exact⟨g,⟨d,h1⟩,o.symm.trans hi⟩⟩,
   C6 λ _ _ h=>(Prod.mk.inj (Sum.inl.inj (q.injective h))).2,HW]
 refine⟨W,λ _ _ h=>by rcases h with ⟨g,_,e⟩ | ⟨g,_,e⟩ <;> (have:=(An.1 g.2).2;rw[e] at this);exact this;exact this.symm,λ _ _ h=>by rcases h with ⟨g,_,e⟩ | ⟨g,_,e⟩ <;> (have:=gP g;rw[e] at this);exact Or.inl this;exact Or.inr this.symm,λ a ha=>a2 e Ju Subtype.val_injective (λ g=>(gP g).2) Wa
   (λ x i=>by have h:=ea (inl (x,i));cases o : e (inl (x,i)) with | inl _=>rw[o] at h;cases h | inr g=>exact⟨g,(by_contra λ hn=>by cases e.injective (o.trans (Er g hn).symm)),rfl,by rwa[o] at h⟩)
   (λ g d=>by
    cases hs : e.symm (inr g) with
    | inr g'=>have k:=eS hs;have:=ea (inr g');rw[k] at this;subst this;have:=(An.1 d).2;simp[k] at this
    | inl p=>have k:=eS hs;exact⟨p.1,p.2,k,by have:=ea (inl p);rwa[k] at this⟩) ⟨a,ha⟩,
  λ b hb=>a2 e.symm (Prod.swap ∘ Ju) (Prod.swap_injective.comp Subtype.val_injective) (λ g=>(gP g).1)
   (λ y hy x hx=>by rw[SimpleGraph.adj_comm,Wa x hx y hy];simp[Prod.ext_iff,and_comm])
   (λ y j=>by
    cases hs : e.symm (inl (y,j)) with
    | inl p=>have k:=eS hs;have h:=ea (inl p);rw[k] at h;cases h
    | inr g=>have k:=eS hs;have h:=ea (inr g);rw[k] at h;exact⟨g,An.2 ⟨Z0 _,by simp[k]⟩,rfl,h⟩)
   (λ g d=>by cases k : e (inr g) with | inr _=>have:=(An.1 d).2;simp[k] at this | inl p=>exact⟨p.1,p.2,k ▸ e.symm_apply_apply _,by have:=ea (inr g);rwa[k] at this⟩) ⟨b,hb⟩⟩
end
lemma LL{n:ℕ}(G:Ah n)(ev:∀ v,Even (A9 G v))(ne:∃ u v,G.Adj u v) :∃ d:Fin n->Fin n->Prop,(∃ u v,d u v)/\(∀ u v,d u v->G.Adj u v)/\(∀ u v,¬ (d u v/\d v u))/\∀ v,#(Bg (d v))=#(Bg (d · v)):=by
 let o L:=∃ p:List (Fin n),p.length=L/\p.Nodup/\p.IsChain G.Adj;have f:o 2:=by obtain⟨u,v,h⟩:=ne;exact⟨[u,v],rfl,by simp[h.ne],by simp[h]⟩
 have bd:∀ L,o L->L<=n:=λ _ ⟨p,hL,k,_⟩=>by have:=List.toFinset_card_of_nodup k ▸ Yv p.toFinset;rw[Zt] at this;omega
 have m2:2∈(range (n+1)).filter o:=An.2 ⟨Qp.2 (by have:=bd 2 f;omega),f⟩
 obtain⟨L,Lm,Lx⟩:=exists_max_image ((range (n+1)).filter o) id ⟨2,m2⟩;obtain⟨p,g,k,l⟩:=(An.1 Lm).2
 match p,g,k,l with
 | [],g,_,_ | [_],g,_,_=>have:2<=L:=Lx 2 m2;simp at g;omega
 | w :: w1 :: t',g,k,l=>
  rw[List.isChain_cons_cons] at l
  obtain⟨u,un,u1⟩:∃ u∈A7 G w,u≠w1:=by have:1<=A9 G w:=Zv.2 ⟨w1,Bh.2 l.1⟩;obtain⟨r,_⟩:=ev w;by_contra h;push Not at h;have:=(Du λ u hu=>Z2.2 (h u hu)).trans_eq (Q5 w1);change A9 G w<=1 at this;omega
  have s:=Bh.1 un
  have t:u∈w :: w1 :: t':=by_contra λ hn=>by
   have e:o (L+1):=⟨u :: w :: w1 :: t',by rw[List.length_cons,g],List.nodup_cons.2 ⟨hn,k⟩,List.isChain_cons_cons.2 ⟨s.symm,List.isChain_cons_cons.2 l⟩⟩
   have:L+1<=L:=Lx (L+1) (An.2 ⟨Qp.2 (by have:=bd _ e;omega),e⟩);omega
  obtain⟨p1,z,rfl⟩:=List.append_of_mem (by simp[s.ne.symm,u1] at t;exact t : u∈t')
  let a:=w :: w1 :: p1 ++ [u];have cs : a <+: w :: w1 :: (p1 ++ u :: z):=⟨z,by simp[a]⟩
  set m:=a.length;have a0 : 3<=m:=by dsimp [m,a];simp
  have:NeZero m:=⟨by omega⟩;let c (i:Fin m):=a[i.val]
  have q:Injective c:=λ _ _ h=>Ja ((List.Nodup.getElem_inj_iff (k.sublist cs.sublist)).1 h)
  have ca:∀ i:Fin m,G.Adj (c i) (c (i+1)):=λ i=>by
   have e:(i+1).val=(i.val+1) % m:=by rw[Fin.val_add,show (1 : Fin m).val=1 from Nat.mod_eq_of_lt (by omega : 1 < m)]
   dsimp [c];by_cases lt : i.val+1 < m
   . convert List.isChain_iff_getElem.1 ((List.isChain_append.1 (cs.choose_spec ▸ List.isChain_cons_cons.2 l)).1) i.val lt using 2;exact e.trans (Nat.mod_eq_of_lt lt)
   .
     have hi:i.val=m-1:=by omega
     rw[show a[i.val]=u by simp[a,m,hi],show a[(i+1).val]=w by simp[a,e,show i.val+1=m by omega]];exact s.symm
  let d x y:=∃ i:Fin m,c i=x/\c (i+1)=y;refine⟨d,⟨c 0,c 1,0,rfl,by simp⟩,by rintro _ _ ⟨i,rfl,rfl⟩;exact ca i,?_,λ v=>?_⟩
  .
    rintro _ _ ⟨⟨i,rfl,rfl⟩,⟨j,e,f⟩⟩;have:=Z8 Fin.val (add_left_cancel (show i+(2 : Fin m)=i+0 by rw[show (2 : Fin m)=1+1 from rfl,<- add_assoc,<- q e,q f,add_zero]))
    simp[Nat.mod_eq_of_lt (by omega : 2 < m)] at this
  .
    trans #(Bg (c ·=v))
    . rw[<- C6 (q.comp (add_left_injective 1))];congr 1;ext;simp[Bg,d,eq_comm]
    . rw[<- C6 (q.comp (sub_left_injective (b:=(1:Fin m))))];congr 1;ext;simp[Bg,d];exact⟨λ⟨i,e,f⟩=>⟨i-1,f,by simp[e]⟩,λ⟨i,e,f⟩=>⟨i+1,f,by simp[e]⟩⟩
lemma LK{n:ℕ}:∀(b:ℕ) (G:Ah n),#(Aj G)<=b->(∀ v,Even (A9 G v)) ->∃ d:Fin n->Fin n->Prop,(∀ u v,G.Adj u v↔d u v\/d v u)/\(∀ u v,¬ (d u v/\d v u))/\∀ v,#(Bg (d v))=#(Bg (d · v)):=by
 intro b;induction b using Nat.strong_induction_on with
 | h b ih=>
  intro G le k;by_cases ne : ∃ u v,G.Adj u v
  .
   obtain⟨a,⟨i,g,j⟩,CG,Ca,Cb⟩:=LL G k ne
   let c:Ah n:={Adj:=λ u v=>a u v\/a v u,symm:=⟨λ _ _ h=>h.symm⟩,loopless:=⟨λ u h=>h.elim (G.loopless.irrefl u ∘ CG u u) (G.loopless.irrefl u ∘ CG u u)⟩ }
   have o:c<=G:=λ u v h=>h.elim (CG u v) (λ h=>(CG v u h).symm);have p:∀ v,A9 c v=2*#(Bg (a v)):=λ v=>by rw[JJ (λ _=>Iff.rfl) (Ca v),<- Cb v];omega
   let G':=G\c
   have x:#(Aj G') < b:=(card_lt_card <| Finset.ssubset_iff_subset_ne.2
    ⟨λ e s=>by obtain⟨u,v,rfl,h⟩:=HV.1 s;exact GY.2 h.1,λ eq=>by have q : ({i,g} : A6 n)∈Aj G':=eq ▸ GY.2 (CG i g j);exact (GY.1 q).2 (Or.inl j)⟩).trans_le le
   obtain⟨m,l,t,w⟩:=ih #(Aj G') x G' le_rfl λ v=>by rw[KT o v,p v];obtain⟨r,_⟩:=k v;have l':A9 c v<=A9 G v:=Du λ _ h=>Bh.2 (o (Bh.1 h));rw[p v] at l';exact⟨r-#(Bg (a v)),by omega⟩
   have f:∀ u v,¬ (m u v/\(a u v\/a v u)):=λ u v ⟨h1,h2⟩=>((l u v).2 (Or.inl h1)).2 h2;let d u v:=m u v\/a u v;refine⟨d,λ u v=>?_,?_,λ v=>by dsimp [d];rw[Ir λ u h=>f v u ⟨h.1,Or.inl h.2⟩,Ir λ u h=>f u v ⟨h.1,Or.inl h.2⟩,w v,Cb v]⟩
   . have:=l u v;have:=CG u v;have:a v u->G.Adj u v:=λ h=>(CG v u h).symm;dsimp [G',c,d] at *;rw[SimpleGraph.sdiff_adj] at *;tauto
   .
     rintro u v ⟨h1|h1,h2|h2⟩
     . exact t u v ⟨h1,h2⟩
     . exact f u v ⟨h1,Or.inr h2⟩
     . exact f v u ⟨h2,Or.inr h1⟩
     . exact Ca u v ⟨h1,h2⟩
  . push Not at ne;exact⟨λ _ _=>False,λ u v=>⟨λ h=>Zc h (ne u v),λ h=>h.elim False.elim False.elim⟩,λ _ _ h=>h.1,λ _=>rfl⟩
lemma Ej{n k:ℕ}(G:Z1 (Fin n))(l:∀ v:Fin n,A9 G v=2*k) :∃ g:Fin k->Z1 (Fin n),(∀ i,g i<=G)/\(∀ i v,A9 (g i) v=2)/\(∀ i j,i≠j->∀ u v,¬ ((g i).Adj u v/\(g j).Adj u v))/\(∀ u v,G.Adj u v↔∃ i,(g i).Adj u v):=by
 obtain⟨c,o,t,db⟩:=LK #(Aj G) G le_rfl (λ v=>⟨k,by rw[l v];omega⟩)
 have ho:∀ v,#(Bg (c v))=k:=λ v=>by have:=JJ (o v) (t v);rw[l v,<- db v] at this;omega
 let b (v:Fin n):Fin (2*n):=⟨v,by omega⟩;let a (v:Fin n) : Fin (2*n):=⟨n+v,by omega⟩
 have s:Injective b:=λ _ _ h=>Ja (Fin.mk.inj h);have r:Injective a:=λ _ _ h=>Ja (Nat.add_left_cancel (Fin.mk.inj h));have p:∀ u v,b u≠a v:=λ _ _ h=>by have:=Z8 Fin.val h;dsimp [b,a] at this;omega
 let A:=I.image b;let B:=I.image a;let q:=λ{f:Fin n->Fin (2*n)} x=>Y4 f (Z0 x)
 let w:Ah (2*n):={Adj:=λ x y=>(∃ u v,x=b u/\y=a v/\c u v)\/(∃ u v,y=b u/\x=a v/\c u v),symm:=⟨λ _ _ h=>h.symm⟩,loopless:=⟨λ _ h=>by rcases h with ⟨u,v,h1,h2,_⟩ | ⟨u,v,h1,h2,_⟩ <;> exact p u v (h1.symm.trans h2)⟩ }
 have eB:∀ u v,w.Adj (b u) (a v)↔c u v:=λ u v=>
  ⟨λ h=>h.elim (λ⟨_,_,hu,hv,hd⟩=>by rwa[s hu,r hv]) λ⟨_,v',_,h,_⟩=>Zc h (p u v'),λ h=>Or.inl ⟨u,v,rfl,rfl,h⟩⟩
 have dA:∀{H':Ah (2*n)},H'<=w->∀ u,A7 H' (b u)=(Bg λ v=>H'.Adj (b u) (a v)).image a:=λ z u=>by ext y;simp[Bh,Bg];exact⟨λ h=>(z h).elim (λ⟨_,v,_,hy,_⟩=>⟨v,hy ▸ h,hy.symm⟩) λ⟨_,v,_,h,_⟩=>Zc h (p u v),λ⟨_,h,e⟩=>e ▸ h⟩
 have dB:∀{H':Ah (2*n)},H'<=w->∀ v,A7 H' (a v)=(Bg λ u=>H'.Adj (b u) (a v)).image b:=λ z v=>by ext x;simp[Bh,Bg];exact⟨λ h=>(z h).elim (λ⟨u,_,h,_,_⟩=>Zc h.symm (p u v)) λ⟨u,_,hx,_,_⟩=>⟨u,(hx ▸ h).symm,hx.symm⟩,λ⟨_,h,e⟩=>e ▸ h.symm⟩
 obtain⟨M,m,Md,Mc⟩:=Ct A B
  (DZ.2 λ _ ha hb=>by obtain⟨u,_,rfl⟩:=D8.1 ha;obtain⟨v,_,h⟩:=D8.1 hb;exact p u v h.symm) (by rw[C6 s,C6 r]) k w
  (λ _ _ h=>by rcases h with ⟨_,_,rfl,rfl,_⟩ | ⟨_,_,rfl,rfl,_⟩ <;> [left;right] <;> exact⟨q _,q _⟩)
  (Qa.2 λ u _=>by rw[dA le_rfl,inter_eq_left.2 (image_subset_image (Y6 _)),C6 r];convert ho u using 2;ext;simp[Bg,eB])
  (Qa.2 λ v _=>by rw[dB le_rfl,inter_eq_left.2 (image_subset_image (Y6 _)),C6 s];convert (db v).symm.trans (ho v) using 2;ext;simp[Bg,eB])
 let dM i u v:=(AK (M i)).Adj (b u) (a v);have d:∀ i u v,dM i u v->c u v:=λ i u v h=>(eB u v).1 (GF (m i).1 h)
 let g i:Ah n:={Adj:=λ u v=>dM i u v\/dM i v u,symm:=⟨λ _ _ h=>h.symm⟩,loopless:=⟨λ u h=>G.loopless.irrefl u ((o u u).2 (Or.inl (h.elim (d i u u) (d i u u))))⟩ }
 have Fl:∀ i,g i<=G:=λ i _ _ h=>h.elim (λ h=>(o _ _).2 (Or.inl (d i _ _ h))) λ h=>(o _ _).2 (Or.inr (d i _ _ h));refine⟨g,Fl,λ i v=>?_,λ i j hne u v ⟨hi,hj⟩=>?_,λ u v=>⟨λ h=>?_,λ⟨i,hi⟩=>Fl i hi⟩⟩
 . have o1:=BM (m i).1 (b v);rw[(m i).2,if_pos (Zg _ (q _)),A9,dA (GF (m i).1),C6 r] at o1;have i1:=BM (m i).1 (a v);rw[(m i).2,if_pos (Zp _ (q _)),A9,dB (GF (m i).1),C6 s] at i1;rw[JJ (λ _=>Iff.rfl) λ u h=>t v u ⟨d i v u h.1,d i u v h.2⟩,o1,i1]
 .
   rcases hi with hi | hi <;> rcases hj with hj | hj <;>
    first|exact DZ.1 (Md i j hne) hi.2 hj.2|exact t u v ⟨d i u v hi,d j v u hj⟩|exact t v u ⟨d i v u hi,d j u v hj⟩
 .
   rcases (o u v).1 h with hd | hd
   . obtain⟨i,hi⟩:=(Mc (b u) (a v)).1 (Or.inl ⟨u,v,rfl,rfl,hd⟩);exact⟨i,Or.inl hi⟩
   . obtain⟨i,hi⟩:=(Mc (b v) (a u)).1 (Or.inl ⟨v,u,rfl,rfl,hd⟩);exact⟨i,Or.inr hi⟩
lemma Eh{n:ℕ}(G:Z1 (Fin n))(A B:O (Fin n)) :Ab G A B=Ab G B A:=J3 (λ p _=>(p.2,p.1))
 (λ _ h=>by rw[Y,Ym] at h ⊢;exact⟨⟨h.1.2,h.1.1⟩,h.2.symm⟩)
 (λ _ _ _ _ h=>Qo (Prod.mk.inj h).2 (Prod.mk.inj h).1)
 (λ q h=>⟨(q.2,q.1),by rw[Y,Ym] at h ⊢;exact⟨⟨h.1.2,h.1.1⟩,h.2.symm⟩,rfl⟩)
lemma Ce{n:ℕ}(G:Z1 (Fin n))(A B:O (Fin n)) :Ab G A B=∑ a∈A,(A7 G a∩B).card:=by rw[Ab,Yo,sum_product];refine Zb rfl λ a _=>?_;rw[card_eq_sum_ones,<- Wu];refine Zb ?_ λ _ _=>rfl;ext b;simp[A7,and_comm]
lemma EA{n:ℕ}(G:Z1 (Fin n))(A B:O (Fin n)) :Ab G A B=∑ b∈B,(A7 G b∩A).card:=by rw[Eh,Ce]
lemma CV{n:ℕ}{G:Z1 (Fin n)}
  {A B:O (Fin n)} (b:F A B) (f:#A=#B)
  {M:O (O (Fin n))} (g:Ap G M)
  (a:A5 M⊆A∪B) (d:#M=#A) :
  A5 M=A∪B:=by
 refine eq_of_subset_of_card_le a ?_;rw[Zj b,AZ g.1,Zb rfl λ e h=>(by obtain⟨u,v,rfl,c⟩:=g.2 e h;exact Yr c.ne : #e=2),Ys,smul_eq_mul];omega
abbrev D7 n k:=Fin n->Fin n->Option (Fin k)
section
variable {α:Type*}
lemma Ci{s:O α}{p:α->Prop}[Zs p]{a}:a∈s.filter p↔a∈s/\p a:=Y
lemma FE[Z5 α]{s t:O α}{a}:a∈s\t↔a∈s/\a∉t:=Y0
lemma Gb{s t:O α}:F s t↔∀ ⦃a⦄,a∈s->a∉t:=Za
lemma HS{s t:O α}(h:s⊆t):#s<=#t:=Zf h
lemma Ds{R:α->α->Prop}{a b:α}{l}:(a :: b :: l).IsChain R↔R a b/\(b :: l).IsChain R:=List.isChain_cons_cons
lemma Fu{a:α}{l:List α}:(a :: l).Nodup↔a∉l/\l.Nodup:=List.nodup_cons
end
section
variable {n k:ℕ}
lemma G9{M:Cj n}{e:O (Fin n)}(h:e∈M):e⊆A5 M:=subset_biUnion_of_mem id h
lemma Lt{u v a b:Fin n}(h:({u,v}:O _)={a,b}):u=a/\v=b\/u=b/\v=a:=by simp only[Finset.ext_iff,Zd,Z2] at h;have:=h u;have:=h v;have:=h a;have:=h b;grind
lemma HQ{M:Cj n}{e:O (Fin n)}(i:Aq M)(d:∀ f∈M,F e f) :Aq (insert e M):=λ _ a _ g b=>
 (Zd.1 a).elim (λ h=>(Zd.1 g).elim (λ j=>Zc (h.trans j.symm) b) (h ▸ d _))
  λ a=>(Zd.1 g).elim (λ h=>h ▸ (d _ a).symm) (i _ a _ · b)
lemma HR{R S:Fin n->Fin n->Prop}:∀{l:List (Fin n)},l.IsChain R->(∀ a b e d,l=e ++ a :: b :: d->R a b->S a b)->l.IsChain S
 | [],_,_ | [_],_,_=>by simp
 | a :: b :: t,h,f=>by rw[Ds] at h ⊢;exact⟨f a b [] t rfl h.1,HR h.2 λ x y e d g=>f x y (a :: e) d (by simp[g])⟩
lemma KQ{z y1 y2:Fin n}:∀{l1 l2 t1 t2:List (Fin n)},(l1 ++ z :: y1 :: t1).Nodup->l1 ++ z :: y1 :: t1=l2 ++ z :: y2 :: t2->y1=y2
 | [],[],_,_,_,h=>by simp_all
 | [],_ :: _,_,_,d,h=>by simp at h;simp[h.2] at d
 | _ :: _,[],_,_,d,h=>by simp at h;simp[h.1] at d
 | _ :: _,_ :: _,_,_,d,h=>KQ (Fu.1 d).2 (List.cons.inj h).2
def BK(G:Ah n)(c:D7 n k):Prop:=
 (∀ u v a,c u v=some a->G.Adj u v)/\(∀ u v,c u v=c v u)/\∀ u d b a,c u d=some a->c u b=some a->d=b
def AQ(c:D7 n k)(u:Fin n)(a:Fin k):Prop:=∀ w,c u w≠some a
variable {G:Ah n} {c:D7 n k}
lemma Ga(e:BK G c)(u:Fin n)(f:#((A7 G u).filter λ w=>(c u w).isSome) < k) :∃ a:Fin k,AQ c u a:=by
 by_contra h;simp only[AQ,not_exists,not_forall,not_not] at h
 have:=(HS (s:=I.image some) (t:=((A7 G u).filter λ w=>(c u w).isSome).image (c u)) λ _ d=>by
  obtain⟨a,_,rfl⟩:=Z9.1 d;obtain⟨w,b⟩:=h a
  exact Z9.2 ⟨w,Ci.2 ⟨AT.2 (e.1 u w a b),by simp[b]⟩,b⟩).trans Yt
 rw[Z7 _ (Option.some_injective _),Y2,Zt] at this;omega
def Hu(c:D7 n k)(d:BK G c)(a b:Fin k):Ah n where
 Adj u v:=c u v=some a\/c u v=some b
 symm:=⟨λ u v h=>by rwa[d.2.1 v u]⟩
 loopless:=⟨λ u h=>h.elim (λ h=>G.loopless.irrefl u (d.1 u u a h)) (λ h=>G.loopless.irrefl u (d.1 u u b h))⟩
lemma M3(l:BK G c){a b:Fin k}{x j i:Fin n}(hx:AQ c x a)(a1:j≠x)(a0:i≠x)(a4:j≠i)(a3:AQ c j a\/AQ c j b)(a2:AQ c i a\/AQ c i b) :¬ ((Hu c l a b).Reachable x j/\(Hu c l a b).Reachable x i):=by
 set K:=Hu c l a b
 have hf:∀ v m u2,(AQ c v a\/AQ c v b)->K.Adj v m->K.Adj v u2->m=u2:=λ v _ _ f h1 h2=>
  f.elim (λ f=>l.2.2 v _ _ b (h1.resolve_left (f _)) (h2.resolve_left (f _)))
   (λ f=>l.2.2 v _ _ a (h1.resolve_right (f _)) (h2.resolve_right (f _)))
 have he:∀{p q z t y},(AQ c y a\/AQ c y b)->(p :: q :: z :: t).Nodup->(p :: q :: z :: t).IsChain K.Adj->q=y->False:=λ f d ch eq=>by subst eq;rw[Ds,Ds] at ch;have:=hf _ _ _ f ch.1.symm ch.2.1;simp_all
 have hg:∀ r1 h p q,(p :: q :: r1).Nodup->(p :: q :: h).Nodup->(p :: q :: r1).IsChain K.Adj->(p :: q :: h).IsChain K.Adj ->(q :: r1).getLast?=some j->(q :: h).getLast?=some i->False:=by
  intro r1;induction r1 with
  | nil=>rintro (_ | ⟨z,t⟩) _ _ _ s _ e e1 e2;simp_all;exact he a3 s e (by simpa using e1)
  | cons z1 t1 ih=>
   rintro (_|⟨z2,t2⟩) p q d1 s g e e1 e2
   . exact he a2 d1 g (by simpa using e2)
   .
     rw[Ds,Ds] at g e;have hz:z1=z2:=by rcases g.1.symm with h1 | h1 <;> rcases g.2.1 with h2 | h2 <;> rcases e.2.1 with h3 | h3 <;> grind [l.2.2,Fu]
     subst hz;exact ih t2 q z1 (Fu.1 d1).2 (Fu.1 s).2 (Ds.2 g.2) (Ds.2 e.2) (by simpa using e1) (by simpa using e2)
 have hs:∀{y},y≠x->K.Reachable x y->∃ u r,(x :: u :: r).Nodup/\(x :: u :: r).IsChain K.Adj/\(u :: r).getLast?=some y:=λ{y} hne ⟨w⟩=>by
   let p:=w.toPath;have o : p.1.support.getLast?=some y:=by rw[List.getLast?_eq_some_getLast p.1.support_ne_nil,p.1.getLast_support]
   cases ht : p.1.support.tail with
   | nil=>rw[<- p.1.cons_tail_support,ht] at o;simp at o;exact Zc o.symm hne
   | cons u r=>
    have hp:p.1.support=x :: u :: r:=(by rw[<- p.1.cons_tail_support,ht]);exact⟨u,r,hp ▸ p.2.support_nodup,hp ▸ p.1.isChain_adj_support,by rw[hp] at o;simpa using o⟩
 rintro⟨r1,h⟩;obtain⟨m,r1,d1,g,l1⟩:=hs a1 r1;obtain⟨u2,h,s,e,l2⟩:=hs a0 h;have:=hf x m u2 (Or.inl hx) (Ds.1 g).1 (Ds.1 e).1;subst this;exact hg r1 h x m d1 s g e l1 l2
def D6(a b:Fin k)(o:Option (Fin k)):Option (Fin k):=if o=some a then some b else if o=some b then some a else o
lemma Kp(a b:Fin k)(o:Option (Fin k)):D6 a b (D6 a b o)=o:=by unfold D6;split_ifs <;> grind
def Es(c:D7 n k)(d:BK G c)(a b:Fin k)(x:Fin n):D7 n k:=
 λ u v=>if (Hu c d a b).Reachable x u then D6 a b (c u v) else c u v
lemma LQ(f:BK G c)(a b:Fin k)(x:Fin n):BK G (Es c f a b x):=by
 set K:=Hu c f a b;refine⟨λ u v d h=>by dsimp [Es,D6] at h;split_ifs at h <;> exact f.1 u v _ (by assumption),λ u v=>?_,λ u l m d g j=>?_⟩
 .
   dsimp [Es];rw[f.2.1 u v]
   by_cases h : K.Adj u v
   .
     have i:K.Reachable x u↔K.Reachable x v:=⟨(·.trans h.reachable),(·.trans h.symm.reachable)⟩
     by_cases r : K.Reachable x u <;> [rw[if_pos r,if_pos (i.1 r)];rw[if_neg r,if_neg (mt i.2 r)]]
   .
     have s:D6 a b (c v u)=c v u:=by dsimp [D6];rw[<- f.2.1 u v];split_ifs with g j <;> [exact Zc (Or.inl g) h;exact Zc (Or.inr j) h;rfl]
     split_ifs <;> simp[s]
 .
   dsimp [Es] at g j;split_ifs at g j
   .
     have e:=Z8 (D6 a b) (g.trans j.symm);simp[Kp] at e
     cases h : c u l with | none=>simp[h,D6] at g | some d'=>exact f.2.2 u l m d' h (e ▸ h)
   . exact f.2.2 u l m d g j
lemma KR(d:BK G c)(a b:Fin k)(x u v:Fin n):Es c d a b x u v=none↔c u v=none:=by dsimp [Es,D6];split_ifs <;> simp_all
lemma JG(f:BK G c){a b:Fin k}{x u:Fin n}(g:(Hu c f a b).Reachable x u)(d:Fin k) :AQ (Es c f a b x) u d↔∀ w,c u w≠D6 a b (some d):=forall_congr' λ _=>by dsimp [Es];rw[if_pos g];exact⟨λ h e=>h (by rw[e,Kp]),λ h e=>h (by simpa[Kp] using Z8 (D6 a b) e)⟩
def DD(c:D7 n k)(u v:Fin n)(b:Fin k):D7 n k:=λ x y=>if (x=u/\y=v)\/(x=v/\y=u) then some b else c x y
lemma K5(f:BK G c){u v:Fin n}(g:G.Adj u v){b:Fin k}(j:AQ c u b)(i:AQ c v b) :BK G (DD c u v b)/\∀ x y,c x y≠none->DD c u v b x y≠none:=by
 refine⟨⟨λ x y d h=>?_,λ x y=>by dsimp [DD];split_ifs <;> first | rfl | exact f.2.1 _ _ | grind,λ x o l d e a=>?_⟩,λ x y h=>by dsimp [DD];split_ifs <;> [simp;exact h]⟩
 .
   dsimp [DD] at h;split_ifs at h with m
   . rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> [exact g;exact g.symm]
   . exact f.1 x y d h
 .
   dsimp [DD] at e a;split_ifs at e with m1 <;> split_ifs at a with m2
   . have:=g.ne;grind
   . cases e;rcases m1 with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> [exact Zc a (j _);exact Zc a (i _)]
   . cases a;rcases m2 with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> [exact Zc e (j _);exact Zc e (i _)]
   . exact f.2.2 x o l d e a
def JI(G:Ah n)(c:D7 n k)(u e:Fin n)(w:List (Fin n)):Prop:=
 w.Nodup/\(∀ x∈w,G.Adj u x)/\w.getLast?=some e/\w.IsChain λ a b=>∃ d,c u a=some d/\AQ c b d
lemma Ht:∀(t:List (Fin n)) {c:D7 n k},BK G c->∀{u g x:Fin n},c u g=none ->JI G c u g (x :: t)->∀{b:Fin k},AQ c u b->AQ c x b ->∃ j:D7 n k,BK G j/\j u g≠none/\∀ a1 a2,c a1 a2≠none->j a1 a2≠none
 | [],c,hc,u,g,x,_,hf,b,hu,hx=>
  by
  have:x=g:=Option.some.inj (by simpa using hf.2.2.1);subst this
  obtain⟨hv,hd⟩:=K5 hc (hf.2.1 x (by simp)) hu hx;exact⟨DD c u x b,hv,by simp[DD],hd⟩
 | y :: t,c,hc,u,g,x,hn,hf,b,hu,hx=>
  by
  have nd:=Fu.1 hf.1;have ch:=Ds.1 hf.2.2.2;obtain⟨d,l,w⟩:=ch.1;obtain⟨a3,a0⟩:=K5 hc (hf.2.1 x (by simp)) hu hx
  set o:=DD c u x b
  have v:AQ o u d:=λ z a=>by
   dsimp [o,DD] at a;split_ifs at a with m
   . exact hu x ((Option.some.inj a).symm ▸ l)
   . exact m (Or.inl ⟨rfl,hc.2.2 u z x d a l⟩)
  have e:∀ z∈y :: t,o u z=c u z/\∀ f,o z f=c z f:=λ z a=>by
   have:z≠x:=λ h=>nd.1 (h ▸ a);have:=(hf.2.1 z (List.mem_cons_of_mem _ a)).ne;have:=(hf.2.1 x (by simp)).ne
   exact⟨if_neg (by grind),λ _=>if_neg (by grind)⟩
  obtain⟨j,s,r,h3⟩:=Ht t a3 ((e g (List.mem_of_getLast? (by simpa using hf.2.2.1))).1.trans hn)
   ⟨nd.2,λ z a=>hf.2.1 z (List.mem_cons_of_mem _ a),by simpa using hf.2.2.1,HR ch.2 λ q p _ _ hs ⟨d',s,r⟩=>⟨d',(e q (hs ▸ by simp)).1.trans s,λ f i=>r f ((e p (hs ▸ by simp)).2 f ▸ i)⟩⟩
   v λ f i=>w f ((e y (by simp)).2 f ▸ i)
  exact⟨j,s,r,λ q p h=>h3 q p (a0 q p h)⟩
lemma KP(l:BK G c){u s:Fin n}(ha:G.Adj u s)(hn:c u s=none)(aj:∃ a:Fin k,AQ c u a)(al:∀ w,G.Adj u w->∃ d:Fin k,AQ c w d) :∃ c':D7 n k,BK G c'/\c' u s≠none/\∀ x y,c x y≠none->c' x y≠none:=by
 let j m:=∃ w:List (Fin n),w.length=m/\JI G c u s w;have a7:j 1:=⟨[s],rfl,List.nodup_singleton _,by simp[ha],rfl,List.isChain_singleton _⟩
 have aa:∀ m,j m->m<=n:=λ _ ⟨w,hL,nd,_⟩=>by have:=List.toFinset_card_of_nodup nd ▸ Yv w.toFinset;rw[Zt] at this;omega
 obtain⟨m,hm,af⟩:=exists_max_image ((range (n+1)).filter j) id ⟨1,Ci.2 ⟨Qp.2 (by have:=aa 1 a7;omega),a7⟩⟩
 obtain⟨w,ag,g⟩:=(Ci.1 hm).2
 cases w with
 | nil=>cases g.2.2.1
 | cons wl wt=>
  obtain⟨a,r⟩:=aj;obtain⟨b,p⟩:=al wl (g.2.1 wl (by simp))
  by_cases o : AQ c u b;· exact Ht wt l hn g o p
  have ac:a≠b:=λ h=>o (h ▸ r);unfold AQ at o;push Not at o;obtain⟨z,i⟩:=o
  have ad:z∈wl :: wt:=by_contra λ ae=>by
   have a6:j (m+1):=⟨z :: wl :: wt,by simp[<- ag],Fu.2 ⟨ae,g.1⟩,λ x hx=>(Qt.1 hx).elim (· ▸ l.1 u _ b i) (g.2.1 x),by simpa using g.2.2.1,Ds.2 ⟨⟨b,i,p⟩,g.2.2.2⟩⟩
   have:=af (m+1) (Ci.2 ⟨Qp.2 (by have:=aa _ a6;omega),a6⟩);simp at this
  obtain⟨w1,w2,e⟩:=List.append_of_mem ad
  cases w2 with
  | nil=>have:z=s:=Option.some.inj (by have:=g.2.2.1;rw[e] at this;simpa using this);rw[this,hn] at i;cases i
  | cons y t=>
   have a0:=(List.isChain_append.1 (e ▸ g.2.2.2)).2.1;have a2:AQ c y b:=by obtain⟨_,h1,h2⟩:=(Ds.1 a0).1;rwa[<- Option.some.inj (h1.symm.trans i)]
   have ai:y≠wl:=λ h=>by
    cases w1 with
    | nil=>simp at e;exact p u (by rw[l.2.1,e.1];exact i)
    | cons _ _=>have nd:=e ▸ g.1;simp at e;rw[<- e.1,<- h] at nd;simp at nd
   have am:=M3 l r (g.2.1 y (e ▸ by simp)).ne.symm (g.2.1 wl (by simp)).ne.symm ai (Or.inr a2) (Or.inr p)
   set K:=Hu c l a b;set c1:=Es c l a b u;have a1:∀ v,c1 u v=D6 a b (c u v):=λ _=>if_pos (.refl u);have q:∀{x d},¬ K.Reachable u x->AQ c x d->AQ c1 x d:=λ ak f w' a3=>by dsimp [c1,Es] at a3;rw[if_neg ak] at a3;exact f w' a3
   have a5:∀ x' y',x'≠z->(∃ d,c u x'=some d/\AQ c y' d)->∃ d,c1 u x'=some d/\AQ c1 y' d:=λ x' y' hne ⟨d,h1,h2⟩=>by
    have a9:d≠a:=λ h=>r x' (h ▸ h1);have a8:d≠b:=λ h=>hne (l.2.2 u x' z b (h ▸ h1) i);refine⟨d,by rw[a1,h1];simp[D6,a9,a8],?_⟩
    by_cases hr : K.Reachable u y'
    . exact (JG l hr d).2 (by simp only[D6,Option.some.injEq,a9,a8,↓reduceIte];exact h2)
    . exact q hr h2
   obtain⟨h',t',an,ah⟩:∃ h' t',JI G c1 u s (h' :: t')/\AQ c1 h' b:=by
    by_cases hr : K.Reachable u y
    .
      refine⟨wl,wt,⟨g.1,g.2.1,g.2.2.1,HR g.2.2.2 λ a' b' _ _ hs hR=>?_⟩,q (λ h=>am ⟨hr,h⟩) p⟩
      by_cases ab : a'=z
      . subst ab;have:=KQ (hs ▸ g.1) (hs.symm.trans e);subst this;exact⟨a,by rw[a1,i];simp[D6,ac.symm],(JG l hr a).2 (by simp only[D6,↓reduceIte];exact a2)⟩
      . exact a5 a' b' ab hR
    .
      have a4:=(List.nodup_append.1 (e ▸ g.1)).2.1
      exact⟨y,t,⟨(Fu.1 a4).2,λ x hx=>g.2.1 x (e ▸ by simp[hx]),
       by have:=g.2.2.1;rw[e,List.getLast?_append_of_ne_nil _ (by simp)] at this;simpa using this,
       HR (Ds.1 a0).2 λ a' b' _ _ hs=>a5 a' b' λ hz=>(Fu.1 a4).1 (hz ▸ hs ▸ by simp)⟩,q hr a2⟩
   obtain⟨c',h1,h2,h3⟩:=Ht t' (LQ l a b u) ((KR l a b u u s).2 hn) an
    ((JG l (.refl u) b).2 (by simp only[D6,Option.some.injEq,ac.symm,↓reduceIte];exact r)) ah
   exact⟨c',h1,h2,λ a' b' h=>h3 a' b' (mt (KR l a b u a' b').1 h)⟩
lemma Ix(hk:0 < k)(G:Ah n)(P:Fin n->Fin n->Prop)(c0:D7 n k)(aa:BK G c0)(ab:∀ u v,G.Adj u v->¬ P u v->(c0 u v).isSome)(hf:∀ c:D7 n k,BK G c->∀ u v,G.Adj u v->P u v->c u v=none ->((∃ a,AQ c u a)/\(∀ w,G.Adj u w->∃ d,AQ c w d))\/((∃ a,AQ c v a)/\(∀ w,G.Adj v w->∃ d,AQ c w d))) :∃ q:O (Fin n)->Fin k,AD (Aj G) k q:=by
 let uc (c:D7 n k):=(I ×ˢ I).filter λ p=>G.Adj p.1 p.2/\c p.1 p.2=none
 have hb:∀ m (c:D7 n k),BK G c->(∀ u v,G.Adj u v->¬ P u v->(c u v).isSome)->#(uc c)<=m ->∃ c':D7 n k,BK G c'/\∀ u v,G.Adj u v->(c' u v).isSome:=by
  intro m;induction m using Nat.strong_induction_on with
  | h m ih=>
   intro c g hP ad;rcases (uc c).eq_empty_or_nonempty with a4 | ⟨⟨u,v0⟩,hp⟩
   . exact⟨c,g,λ u v h=>by_contra λ a8=>Qu (u,v) (a4 ▸ Ci.2 ⟨Z0 _,h,Option.not_isSome_iff_eq_none.1 a8⟩)⟩
   .
     obtain⟨_,ha,o⟩:=Ci.1 hp
     obtain⟨i,l,s,b⟩:∃ i:D7 n k,BK G i/\i u v0≠none/\∀ x y,c x y≠none->i x y≠none:=by
      rcases hf c g u v0 ha (by_contra λ a9=>by have:=hP u v0 ha a9;simp[o] at this) o with ⟨hu,h⟩ | ⟨hv,h⟩
      . exact KP g ha o hu h
      . obtain⟨i,l,s,b⟩:=KP g ha.symm (by rw[g.2.1];exact o) hv h;exact⟨i,l,by rwa[l.2.1],b⟩
     have ac:#(uc i) < #(uc c):=card_lt_card (Finset.ssubset_iff_subset_ne.2
      ⟨λ p j=>by rw[Ci] at j ⊢;exact⟨j.1,j.2.1,by_contra λ o=>b p.1 p.2 o j.2.2⟩,λ f=>s (Ci.1 (f ▸ hp)).2.2⟩)
     exact ih #(uc i) (by omega) i l (λ x y h o=>Option.isSome_iff_ne_none.2 (b x y (Option.isSome_iff_ne_none.1 (hP x y h o)))) le_rfl
 obtain⟨c,g,r⟩:=hb #(uc c0) c0 aa ab le_rfl;let q (e:O (Fin n)):Fin k:=if h : ∃ d u v,e={u,v}/\c u v=some d then h.choose else ⟨0,hk⟩
 have hq:∀ u v d,c u v=some d->q {u,v}=d:=λ u v d t=>by have hx:∃ d' x y,({u,v}:O _)={x,y}/\c x y=some d':=⟨d,u,v,rfl,t⟩;rw[show q {u,v}=hx.choose from Zz hx];obtain⟨x,y,f,a2⟩:=hx.choose_spec;rcases Lt f with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> [exact Option.some.inj (a2.symm.trans t);exact Option.some.inj (a2.symm.trans (g.2.1 u v ▸ t))]
 refine⟨q,λ e1 a1 e2 a0 hne ⟨w,hw⟩ f=>?_⟩;obtain⟨u1,v1,rfl,h1⟩:=AY.1 a1;obtain⟨u2,v2,rfl,h2⟩:=AY.1 a0;obtain⟨d1,b⟩:=Option.isSome_iff_exists.1 (r u1 v1 h1);obtain⟨d2,a3⟩:=Option.isSome_iff_exists.1 (r u2 v2 h2);rw[hq u1 v1 d1 b,hq u2 v2 d2 a3] at f;subst f
 have hi:∀ u v,c u v=some d1->w∈({u,v}:O _)->∃ z,({u,v}:O _)={w,z}/\c w z=some d1:=λ u v h a7=>
  (Zd.1 a7).elim (λ e=>⟨v,e ▸ rfl,e ▸ h⟩) λ e=>⟨u,Z2.1 e ▸ Wf _ _,Z2.1 e ▸ g.2.1 u v ▸ h⟩
 obtain⟨z1,a1,a6⟩:=hi _ _ b (Z4.1 hw).1;obtain⟨z2,a0,a5⟩:=hi _ _ a3 (Z4.1 hw).2;exact hne (by rw[a1,a0,g.2.2 w z1 z2 d1 a6 a5])
end
lemma CX{n D:ℕ}(G:Z1 (Fin n))(a:∀ v:Fin n,A9 G v<=D) :∃ c:O (Fin n)->Fin (D+1),AD (Aj G) (D+1) c:=Ix (Nat.succ_pos D) G (λ _ _=>True) (λ _ _=>none)
 ⟨(λ _ _ _ h=>by cases h),λ _ _=>rfl,(λ _ _ _ _ h _=>by cases h)⟩ (λ _ _ _ h=>Zc trivial h)
 λ _ b u _ _ _ _=>Or.inl ⟨Ga b u (Q6 (card_filter_le _ _) (Nat.lt_succ_of_le (a u))),λ w _=>Ga b w (Q6 (card_filter_le _ _) (Nat.lt_succ_of_le (a w)))⟩
lemma LJ{n D:ℕ}(hD:0 < D)(G:Ah n)(b:Fin n)(o:A9 G b<=D)(f:∀ v,v≠b->A9 G v < D) :∃ q:O (Fin n)->Fin D,AD (Aj G) D q:=by
 let i:Ah n:={ Adj:=λ u v=>G.Adj u v/\u≠b/\v≠b,symm:=⟨λ _ _ ⟨h,k,j⟩=>⟨h.symm,j,k⟩⟩,loopless:=⟨λ u ⟨h,_⟩=>G.loopless.irrefl u h⟩ }
 obtain⟨p,y⟩:=CX (D:=D-1) i λ v=>by
  by_cases hv : v=b
  .
    subst hv;have:A9 i v=0:=by rw[A9,Jf,Zx];exact λ u s=>(AT.1 s).2.1 rfl
    omega
  . have:A9 i v<=A9 G v:=HS λ u s=>AT.2 (AT.1 s).1;have:=f v hv;omega
 let g u v:Option (Fin D):=if i.Adj u v then some ⟨(p {u,v}).val,by have:=(p {u,v}).isLt;omega⟩ else none
 have a0:BK G g:=by
  refine⟨λ u v _ h=>by dsimp [g] at h;split_ifs at h with a;exact a.1,λ u v=>?_,λ u v1 v2 _ k j=>?_⟩
  .
    dsimp [g];by_cases h : i.Adj u v
    . rw[if_pos h,if_pos h.symm];congr 1;apply Ja;exact Z8 (λ x=>(p x).val) (Wf u v)
    . rw[if_neg h,if_neg λ hs=>h hs.symm]
  .
    dsimp [g] at k j;split_ifs at k with s1;split_ifs at j with s2;by_contra e;exact y _ (B4.2 s1) _ (B4.2 s2)
     (λ he=>by rcases Lt he with ⟨_,h⟩ | ⟨h,_⟩ <;> [exact e h;exact s2.1.ne h]) ⟨u,by simp⟩
     (Ja (by simpa using Z8 Fin.val (Option.some.inj (k.trans j.symm))))
 refine Ix hD G (λ u v=>u=b\/v=b) g a0 (λ u v h e=>by push Not at e;simp[g,i,h,e.1,e.2]) λ c t u v ha hP e=>?_
 have l:=λ w (r:G.Adj b w)=>Ga t w (Q6 (card_filter_le _ _) (f w r.ne.symm))
 have m:∀ w,G.Adj b w->c b w=none->∃ d,AQ c b d:=λ w r e=>
  Ga t b <| Ya (card_lt_card <| Finset.ssubset_iff_subset_ne.2
   ⟨Zh _ _,λ z=>by have : w∈A7 G b:=AT.2 r;rw[<- z] at this;simp[e] at this⟩) o
 rcases hP with rfl | rfl <;> [exact Or.inl ⟨m v ha e,l⟩;exact Or.inr ⟨m u ha.symm (by rw[t.2.1];exact e),l⟩]
lemma JH{n:ℕ}(G:Ah n)(S:O (Fin n)) :∃ M:Cj n,Ap G M/\A5 M⊆S/\∀ a∈S\A5 M,∀ b∈S\A5 M,¬ G.Adj a b:=by
 let o:=((Aj G).filter (·⊆S)).powerset.filter Aq;obtain⟨M,p,i⟩:=exists_max_image o Finset.card ⟨∅,Ci.2 ⟨Jd.2 (Jt _),by simp[Aq]⟩⟩
 have c:=Jd.1 (Ci.1 p).1;have f:=(Ci.1 p).2;refine⟨M,⟨f,λ e d=>AY.1 (Ci.1 (c d)).1⟩,λ _ r=>by obtain⟨e,d,m⟩:=Zk.1 r;exact (Ci.1 (c d)).2 m,λ a k b l j=>?_⟩
 rw[FE] at k l;have g:({a,b}:O _)∉M:=λ h=>k.2 (Zk.2 ⟨{a,b},h,Zu _ _⟩)
 have:=i (insert {a,b} M) (Ci.2 ⟨Jd.2
  (Wz (Ci.2 ⟨B4.2 j,Wz k.1 (Wk.2 l.1)⟩) c),
  HQ f λ e d=>Gb.2 λ _ s q=>
   (Zd.1 s).elim (λ h=>k.2 (Zk.2 ⟨e,d,h ▸ q⟩)) (λ h=>l.2 (Zk.2 ⟨e,d,Z2.1 h ▸ q⟩))⟩)
 rw[Yn g] at this;omega
lemma Fo{n:ℕ}(z:4<=n)(H:Af n)
    {e:O (Fin n)} (he:e∈H.edges) (ba:4<=#e) :
    (∃ M':O (O (Fin n)),Aq M'/\M'⊆H.edges/\e∈M'/\(∀ f∈M',f≠e->#f=2)/\(∀ v:Fin n,H.deg v=n-1->v∈A5 M')/\((I.filter (λ v:Fin n=>H.deg v=n-2))\A5 M').card<=5)\/
    BQ H.edges n:=by
 let G:=H.m4;let k:=(I:O (Fin n)).filter (H.deg ·=n-1);let U2:=(I:O (Fin n)).filter (H.deg ·=n-2);let R:=I\(e∪k)
 have a4:∀ v,((H.m3 v).filter λ e=>3<=#e).card+H.m6 v=H.deg v:=λ v=>by rw[Af.deg,H.mc,<- Zo (s:=H.m3 v) (p:=λ e=>3<=#e)];congr 2;ext f;simp only[Ci,Af.m3];exact and_congr_right λ h=>by have:=H.card_ge_two f h.1;omega
 have am:∀ v,A9 G v<=n-1:=λ v=>by have:=HS (s:=A7 G v) (t:=I.erase v) λ u hu=>Yh.2 ⟨(AT.1 hu).ne.symm,Z0 u⟩;rwa[Zm (Z0 v),Y2,Zt] at this
 have ah:∀ u∈k,∀ v,u≠v->G.Adj u v:=λ u hu v ae=>by
  have:=(Ci.1 hu).2;have:=H.mf u;have:=a4 u;have j:H.m5 u=I.erase u:=eq_of_subset_of_card_le (λ w hw=>Yh.2 ⟨(Ci.1 hw).2.1.symm,Z0 w⟩)
   (by simp;change n<=H.m6 u+1;omega)
  exact (Ci.1 (j.symm ▸ Yh.2 ⟨ae.symm,Z0 v⟩)).2
 have af:∀ v∈e,H.deg v<=n-3:=λ v i=>by
  have hi:e∈H.m3 v:=Ci.2 ⟨he,i⟩;have:=H.m9 v;have:=add_sum_erase (H.m3 v) (#·-1) hi
  have:#((H.m3 v).erase e)<=∑ f∈(H.m3 v).erase e,(#f-1):=by simpa using Zl (s:=(H.m3 v).erase e) (f:=λ _=>1) (g:=(#·-1)) λ f c=>by have:=H.card_ge_two f (Ci.1 (mem_of_mem_erase c)).1;omega
  have:#((H.m3 v).erase e)=H.deg v-1:=(by rw[Zm hi];rfl);omega
 have ad:F k e:=Gb.2 λ v h1 h2=>by have:=(Ci.1 h1).2;have:=af v h2;omega
 have b8:∀ v∈U2,n-3<=A9 G v:=λ v i=>by have:=(Ci.1 i).2;have:=H.mf v;have:=a4 v;change n-3<=H.m6 v;omega
 have aa:∀ A B,A⊆k->F A B->(Even #A\/B.Nonempty)->∃ M,Ap G M/\A⊆A5 M/\A5 M⊆A∪B:=λ A B av an hp=>by
  obtain⟨M,hM,a3,ax⟩:=JH G A;have a6:#(A\A5 M)<=1:=card_le_one.2 λ x hx y hy=>by_contra λ z=>ax x hx y hy (ah x (av (FE.1 hx).1) y z);rcases (A\A5 M).eq_empty_or_nonempty with o | ⟨a,ha⟩
  . exact⟨M,hM,sdiff_eq_empty_iff_subset.1 o,a3.trans W4⟩
  .
    have b9:#(A5 M)=2*#M:=by
     rw[AZ hM.1,Zb rfl (g:=λ _=>2) λ f c=>by obtain⟨_,_,rfl,h⟩:=hM.2 f c;exact Yr h.ne];simp[Y8]
    obtain⟨b,hb⟩:=hp.resolve_left λ⟨t,ht⟩=>by have : #(A\A5 M)=1:=Qf a6 (Zv.2 ⟨a,ha⟩);rw[card_sdiff_of_subset a3,b9] at this;omega
    have a2:=FE.1 ha;have ap:A5 (insert {a,b} M)={a,b}∪A5 M:=Qe
    have b7:F ({a,b}:O _) (A5 M):=Gb.2 λ _ h1 h2=>
     (Zd.1 h1).elim (λ h=>a2.2 (h ▸ h2)) (λ h=>Gb.1 an (a3 h2) (Z2.1 h ▸ hb))
    refine⟨insert {a,b} M,⟨HQ hM.1 λ _ c=>b7.mono_right (G9 c),λ f c=>(Zd.1 c).elim (λ h=>⟨a,b,h,ah a (av a2.1) b λ h=>Gb.1 an a2.1 (h ▸ hb)⟩) (hM.2 f)⟩,λ v i=>ap ▸ if hvm : v∈A5 M then Zp _ hvm else Zg _ (card_le_one.1 a6 v (FE.2 ⟨i,hvm⟩) a ha ▸ Zu _ _),λ v i=>by
      rcases Y9.1 (ap ▸ i) with h | h
      . rcases Zd.1 h with rfl | h <;> [exact Zg _ a2.1;exact Zp _ (Z2.1 h ▸ hb)]
      . exact Zg _ (a3 h)⟩
 by_cases hp : Even #k\/R.Nonempty
 .
   left;obtain⟨d,l,ak,ag⟩:=aa k R Subset.rfl (Gb.2 λ _ h1 hR=>(FE.1 hR).2 (Zp _ h1)) hp;obtain⟨m,au,ar,aj⟩:=JH G (U2\A5 d);have a9:F (A5 d) (A5 m):=disjoint_sdiff.mono_right ar
   have r:Ap G (d∪m):=⟨λ _ h1 _ h2 z=>by
    rcases Y9.1 h1 with h1 | h1 <;> rcases Y9.1 h2 with h2 | h2
    . exact l.1 _ h1 _ h2 z
    . exact a9.mono (G9 h1) (G9 h2)
    . exact (a9.mono (G9 h2) (G9 h1)).symm
    . exact au.1 _ h1 _ h2 z,λ f c=>(Y9.1 c).elim (l.2 f) (au.2 f)⟩
   have ac:A5 (d∪m)=A5 d∪A5 m:=union_biUnion;have b6:F (A5 (d∪m)) e:=ac ▸ disjoint_union_left.2
    ⟨Gb.2 λ _ i a0=>(Y9.1 (ag i)).elim (λ h=>Gb.1 ad h a0) (λ h=>(FE.1 h).2 (Zg _ a0)),Gb.2 λ v i a0=>by have:=af v a0;have:=(Ci.1 (FE.1 (ar i)).1).2;omega⟩
   have aq:A5 (insert e (d∪m))=e∪(A5 d∪A5 m):=(by rw[<- ac];exact Qe);refine⟨insert e (d∪m),HQ r.1 λ _ c=>(b6.mono_left (G9 c)).symm,Wz he (Ez le_rfl r),Zu _ _,λ f c z=>by obtain⟨_,_,rfl,h⟩:=r.2 f ((Zd.1 c).resolve_left z);exact Yr h.ne,λ _ i=>aq ▸ Zp _ (Zg _ (ak (Ci.2 ⟨Z0 _,i⟩))),?_⟩
   change #(U2\A5 (insert e (d∪m)))<=5;have a5:U2\A5 (insert e (d∪m))⊆(U2\A5 d)\A5 m:=λ v i=>by simp[aq] at i ⊢;tauto
   rcases ((U2\A5 d)\A5 m).eq_empty_or_nonempty with o | ⟨x,hx⟩
   . simp[subset_empty.1 (o ▸ a5)]
   .
     have:=(HS (a5.trans λ v i=>FE.2 ⟨Z0 _,λ z=>aj x hx v i (AT.1 z)⟩)).trans_eq
      (by rw[card_sdiff_of_subset (Y6 _),Y2,Zt];rfl : #(I\A7 G x)=n-A9 G x)
     have:=b8 x (FE.1 (FE.1 hx).1).1;omega
 .
   right;push Not at hp;obtain⟨w0,b0⟩:k.Nonempty:=by_contra λ h0=>hp.1 (by rw[not_nonempty_iff_eq_empty.1 h0];exact⟨0,rfl⟩)
   have ao:e∪k=I:=eq_univ_iff_forall.2 λ v=>sdiff_eq_empty_iff_subset.1 hp.2 (Z0 v)
   have b3:∀ f∈H.edges,f≠e->#f=2:=λ f c a1=>by
    have:=H.card_ge_two f c;by_contra h2;have:=H.linear f c e he a1;have:2<=#(f∩k):=(by have:=Zw (f∩e) (f∩k);rw[<- inter_union_distrib_left,ao,Q4] at this;omega);obtain⟨u1,h1,u2,aw,ai⟩:=one_lt_card.1 (by omega : 1 < #(f∩k));rw[Z4] at h1 aw
    have:=H.linear f c {u1,u2} (ah u1 h1.2 u2 ai).2 λ h=>by have:=Z8 Finset.card h;rw[Yr ai] at this;omega
    have:=(Yr ai).symm.trans_le (HS (s:={u1,u2}) (t:=f∩{u1,u2})
     (Wz (Z4.2 ⟨h1.1,by simp⟩) (Wk.2 (Z4.2 ⟨aw.1,by simp⟩))));omega
   obtain⟨d,l,ay,ag⟩:=aa (k.erase w0) ∅ (Je _ _) (disjoint_empty_right _)
    (Or.inl (by rw[Zm b0,Nat.even_iff];have:=(Nat.even_iff.not).1 hp.1;omega))
   have ab:A5 d=k.erase w0:=subset_antisymm (by simpa using ag) ay
   let G':=G\AK d
   obtain⟨q',b2⟩:=LJ (by omega : 0 < n-1) G' w0 (by rw[B7 l];have:=am w0;omega) λ v b1=>by
    rw[B7 l]
    by_cases al : v∈k
    . rw[if_pos (ab ▸ Yh.2 ⟨b1,al⟩)];have:=am v;omega
    .
      have:=af v ((Y9.1 (ao.symm ▸ Z0 v)).resolve_right al);have:A9 G v<=H.deg v:=by change H.m6 v<=H.deg v;rw[H.mc v];exact card_filter_le _ _
      omega
   let q f:Fin n:=if f∈insert e d then ⟨n-1,by omega⟩ else ⟨(q' f).val,by have:=(q' f).isLt;omega⟩
   have az:Aq (insert e d):=HQ l.1 λ _ c=>((ab ▸ ad.mono_left (Je _ _)).mono_left (G9 c)).symm
   have hr:∀ f∈H.edges,f∉insert e d->f∈Aj G':=λ f c a7=>by obtain⟨u,v,ae,rfl⟩:=card_eq_two.1 (b3 f c λ h=>a7 (h ▸ Zu _ _));exact B4.2 ⟨⟨ae,c⟩,λ h=>a7 (W3 h.2)⟩
   refine⟨q,λ f1 b5 f2 b4 a1 a8 j=>?_⟩;simp only[q] at j;split_ifs at j with h1 h2 h2
   . exact (Zy.2 a8) (az _ h1 _ h2 a1)
   . simp only[Fin.mk.injEq] at j;have:=(q' f2).isLt;omega
   . simp only[Fin.mk.injEq] at j;have:=(q' f1).isLt;omega
   . exact b2 _ (hr _ b5 h1) _ (hr _ b4 h2) a1 a8 (Ja (by simpa using j))
abbrev Fe n:=O (A6 n)
abbrev JF n:=O (Fe n)
abbrev AP:=@Zf
abbrev G7:=@Zj
abbrev EQ:=@BE
abbrev Bx:=@Ze
abbrev DA:=@Y7 J _
section
variable {a:Type*} {s t:O a} {p:a->Prop} [Zs p] {x:a}
lemma Bq(h:x∈s.filter p):x∈s:=(Y.1 h).1
lemma DK(h:x∈s.filter p):p x:=(Y.1 h).2
lemma Bu[Z5 a](h:x∈s\t):x∈s:=(Y0.1 h).1
lemma EK[Z5 a](h:x∈s\t):x∉t:=(Y0.1 h).2
lemma Lr[Z5 a](u v:O a):(#u:J)<=#(u\v)+#v:=by exact_mod_cast card_le_card_sdiff_add_card
end
lemma DY{u v:ℕ}(h:u<=v):(u:J)<=v:=J6.2 h
lemma Iq{u v:ℕ}(h:(u:J)<=v):u<=v:=J6.1 h
lemma EP{a:ℕ}(h:1<=a):((a-1:ℕ):J)=(a:J)-1:=by rw[Yf h,Wh]
def G8{n}(H:Af n)(e f:A6 n):Fe n:=
 H.1.filter λ g=>g≠e/\g≠f/\(g∩e).Nonempty/\(g∩f).Nonempty
def Li{n}(H:Af n)(e f:A6 n):Prop:=
 e∈H.1/\f∈H.1/\e≠f/\(e∩f).Nonempty/\#(G8 H e f)+2<=n
def CP{n:ℕ}(E:O (O (Fin n))):Prop:=
 ∃ a:O (Fin n)->Fin n,AD E n a/\∀ c:Fin n,#(E.filter λ e=>a e=c)<=2
def FD{n}(E:Fe n)(P:JF n):Prop:=
 (∀ K∈P,K⊆E/\#K=2/\Aq K)/\(P:Set (Fe n)).PairwiseDisjoint id
lemma Kn{n}{E:Fe n}{P:JF n}(h:FD E P):#(P.biUnion id)=2*#P:=by rw[Wr h.2,Zb rfl λ K hK=>by exact (h.1 K hK).2.1];simp[Y8]
lemma Lp{n}{E:Fe n}{P:JF n}(e:FD E P){a b:A6 n}(j:a∈E)(i:b∈E)(c:a∉P.biUnion id)(d:b∉P.biUnion id)(f:a≠b)(g:F a b) :FD E (insert {a,b} P)/\#(insert {a,b} P)=#P+1:=⟨⟨λ L hL=>(Zd.1 hL).elim (λ h=>h ▸ ⟨Wz j (Wk.2 i),Yr f,λ _ x _ y xy=>by simp only[Zd,Z2] at x y;rcases x with rfl|rfl <;> rcases y with rfl|rfl <;> simp_all [g.symm]⟩) (e.1 L),
 by
  rw[coe_insert];exact e.2.insert λ L hL _=>Za.2 λ _ h1 h2=>
  (Zd.1 h1).elim (λ h=>c (Zk.2 ⟨L,hL,h ▸ h2⟩)) (λ h=>d (Zk.2 ⟨L,hL,Z2.1 h ▸ h2⟩))⟩,
 Yn λ h=>c (Zk.2 ⟨{a,b},h,Zu _ _⟩)⟩
lemma Km{n}{E:Fe n}(p:0<n){P:JF n}(j:FD E P)(r:#E<=n+#P):CP E:=by
 let M:=P.biUnion id;have f:M⊆E:=Ww.2 λ K hK=>(j.1 K hK).1;let C:JF n:=P∪(E\M).image ({·})
 have l:#C<=n:=(Zw _ _).trans <| (Nat.add_le_add_left Yt _).trans <| by
  rw[card_sdiff_of_subset f];have:#M=2*#P:=Kn j;have:=AP f;omega
 have i K (hK:K∈C):Aq K/\#K<=2:=(Y9.1 hK).elim (λ h=>⟨(j.1 K h).2.2,(j.1 K h).2.1.le⟩)
  λ h=>by obtain⟨e,_,rfl⟩:=Z9.1 h;exact⟨λ _ a _ b q=>Zc ((Z2.1 a).trans (Z2.1 b).symm) q,by simp⟩
 have m e (he:e∈E):∃ K∈C,e∈K:=if hM : e∈M then
  let ⟨K,hK,h⟩:=Zk.1 hM;⟨K,Zg _ hK,h⟩
  else ⟨{e},Zp _ (Y4 _ (Y0.2 ⟨he,hM⟩)),Jc e⟩
 let g e h:=(m e h).choose;have d e (h:e∈E):g e h∈C/\e∈g e h:=(m e h).choose_spec;let c e:Fin n:=if h : e∈E then ⟨(C.equivFin ⟨g e h,(d e h).1⟩).1,(C.equivFin _).2.trans_le l⟩ else ⟨0,p⟩
 have o {a b} ha hb (h:c a=c b):g a ha=g b hb:=by simp only[c,Zz ha,Zz hb,Fin.mk.injEq] at h;exact Subtype.mk.inj (C.equivFin.injective (Ja h))
 exact⟨c,λ a h1 b h2 q h0 heq=>Zy.2 h0 ((i _ (d a h1).1).1 _ (d a h1).2 _ (o h1 h2 heq ▸ (d b h2).2) q),λ k=>(E.filter (c ·=k)).eq_empty_or_nonempty.elim (λ h=>by simp[h]) λ⟨x,hx⟩=>
   (AP λ e he=>o (Bq he) (Bq hx) ((DK he).trans (DK hx).symm) ▸ (d e (Bq he)).2).trans (i _ (d x (Bq hx)).1).2⟩
lemma Lq{n}(H:Af n)(w:0<n)(a0:n<#H.1)(J:Fe n)(hR:∀ a∈J,∀ b∈J,(a∩b).Nonempty)(j:∀ U:Fe n,#U<2*(#H.1-n)->∃ a∈J\U,∃ b∈J\U,Li H a b):CP H.1:=by
 set t:=#H.1-n
 have i:∀ m,m<=t->∃ Q,#Q=m/\FD H.1 Q/\#(Q.biUnion id\J)<=m:=by
  intro m hm;induction m with
  | zero=>exact⟨∅,by simp[FD]⟩
  | succ m ih=>
   obtain⟨Q,s,f,q3⟩:=ih (by omega);obtain⟨a,p,b,o,u⟩:=j (Q.biUnion id) (by rw[Kn f];omega)
   let S:=H.1\(G8 H a b∪{a,b})
   obtain⟨z,c⟩:(S\(Q.biUnion id\J)).Nonempty:=Zv.1 <| by
    have:#H.1-#(G8 H a b∪{a,b})<=#S:=le_card_sdiff _ _;have:=Zw (G8 H a b) {a,b};have:=card_le_two (a:=a) (b:=b);have:=u.2.2.2.2;have:=le_card_sdiff (Q.biUnion id\J) S;omega
   have v:F a z\/F b z:=or_iff_not_imp_left.2 λ ha=>by_contra λ i=>
    EK (Bu c) (Zg _ (Y.2 ⟨Bu (Bu c),λ h=>EK (Bu c) (by simp[h]),λ h=>EK (Bu c) (by simp[h]),
     by rw[Wj];exact Zy.1 ha,by rw[Wj];exact Zy.1 i⟩))
   obtain⟨x,g,r,q,l⟩:∃ x∈J,x∈H.1/\x∉Q.biUnion id/\F x z:=v.elim (λ d=>⟨a,Bu p,u.1,EK p,d⟩) (λ d=>⟨b,Bu o,u.2.1,EK o,d⟩);have k:z∉J:=λ h=>Zy.2 (hR _ g _ h) l;obtain⟨y,hc⟩:=Lp f r (Bu (Bu c)) q (λ h=>EK c (Y0.2 ⟨h,k⟩)) (λ h=>k (h ▸ g)) l
   exact⟨insert {x,z} Q,by omega,y,(AP (t:=insert z (Q.biUnion id\J)) λ e he=>by
    rw[Y0,Qe] at he;exact (Y9.1 he.1).elim (λ hK=>(Zd.1 hK).elim (λ h=>Zc (h ▸ g) he.2) λ h=>(Z2.1 h).symm ▸ Zu _ _)
     λ hQ'=>W3 (Y0.2 ⟨hQ',he.2⟩)).trans ((J8 _ _).trans (by omega))⟩
 obtain⟨Q,s,f,_⟩:=i t le_rfl;exact Km w f (by omega)
lemma Ko{n k:ℕ}{d:J}(d0:0<d)(m:d<=1/100)(j0:10<=d*Y3 n)(j:1000<=Y3 n)(kl:(k:J)^2-k+2<=n)(t:Y3 n-1<=k)(hr:(k:J)<=Y3 n+1)(H:Af n)(sz:∀ e∈H.1,(1-d)*Y3 n<=#e)
  {e f:A6 n} (he:e∈H.1) (hf:f∈H.1) (q:e≠f) (el:#e<=k) (fl:#f<=k) {w:Fin n} (r:w∈e) (o:w∈f)
  (hc:(#e<=k-1\/#f<=k-1)\/(#((H.1.filter (#·<=k-1)).filter (w∈·)):J)<=1/(3*d)):Li H e f:=by
 refine⟨he,hf,q,⟨w,Z4.2 ⟨r,o⟩⟩,?_⟩
 have cm:#(G8 H e f)+2<=(#e-1)*(#f-1)+H.deg w:=by
  let N1:=(G8 H e f).filter (w∈·);let z:=(G8 H e f).filter (w∉·)
  have i:#N1+2<=H.deg w:=by
   have:=AP (show {e,f}∪N1⊆H.m3 w from Wg (Wz (Y.2 ⟨he,r⟩) (Wk.2 (Y.2 ⟨hf,o⟩))) λ _ g=>Y.2 ⟨Bq (Bq g),(Y.1 g).2⟩);rw[G7 (Za.2 λ _ a b=>by simp only[N1,G8,Zd,Z2,Y] at a b;rcases a with rfl|rfl <;> tauto),Yr q] at this
   unfold Af.deg;omega
  have y:#z<=(#e-1)*(#f-1):=by
   have l g (hg:g∈z):∃ p∈(e.erase w)×ˢ(f.erase w),p.1∈g/\p.2∈g:=by obtain⟨_,_,_,⟨u,x⟩,⟨v,hv⟩⟩:=Y.1 (Bq hg);have nw:=DK hg;rw[Z4] at x hv;exact⟨(u,v),Ym.2 ⟨Yh.2 ⟨λ h=>nw (h ▸ x.1),x.2⟩,Yh.2 ⟨λ h=>nw (h ▸ hv.1),hv.2⟩⟩,x.1,hv.1⟩
   let pk g:=if h : g∈z then (l g h).choose else (w,w);rw[<- Zm r,<- Zm o,<- Yx];exact Bt pk (λ g hg=>by dsimp only[pk];rw[Zz hg];exact (l g hg).choose_spec.1)
    λ g1 i g2 y heq=>by_contra λ hn=>by dsimp only[pk] at heq;rw[Zz i,Zz y] at heq;set p:=(l g1 i).choose;have p1:=(l g1 i).choose_spec;have p2:=(l g2 y).choose_spec;rw[<- heq] at p2;obtain⟨u1,v1⟩:=Ym.1 p1.1;rw[Yh] at u1 v1;have pq:p.1=p.2:=card_le_one.1 (H.3 g1 (Bq (Bq i)) g2 (Bq (Bq y)) hn) p.1 (Z4.2 ⟨p1.2.1,p2.2.1⟩) p.2 (Z4.2 ⟨p1.2.2,p2.2.2⟩);exact u1.1 (card_le_one.1 (H.3 e he f hf q) p.1 (Z4.2 ⟨u1.2,pq ▸ v1.2⟩) w (Z4.2 ⟨r,o⟩))
  have:#N1+#z=#(G8 H e f):=Zo _;omega
 set s:=Y3 n;have sq : s*s=n:=Q0 (DA n);have k2 : 2<=k:=Iq (by push_cast;linarith);have k1 : 1<=k:=by omega
 let σ (S:Fe n):J:=∑ g∈S,((#g-1:ℕ):J);have sl S (hS:S⊆H.1) (c:J) (h:∀ g∈S,c<=#g):(#S:J)*(c-1)<=σ S:=EQ λ g hg=>by rw[EP (by have:=H.2 g (hS hg);omega)];linarith [h g hg]
 have ns:σ (H.m3 w)<=n-1:=by dsimp [σ];rw[<- Yy,<- EP (Iq (by push_cast;nlinarith only[j,sq]))];exact DY (H.m9 w)
 by_cases sm : #e<=k-1\/#f<=k-1
 .
   have hp:(#e-1)*(#f-1)<=(k-1)*(k-2):=by rcases sm with h|h <;> [rw[Y8];skip] <;> exact Nat.mul_le_mul (by omega) (by omega)
   have dw:(H.deg w:J)<=3/2*s:=by have h:=(sl (H.m3 w) (Zh _ _) ((1-d)*s) λ g hg=>sz g (Bq hg)).trans ns;unfold Af.deg;nlinarith only[h,show 2/3*s<=(1-d)*s-1 by nlinarith only[m,j],sq,j,DA #(H.m3 w)]
   have i:=DY (cm.trans (Nat.add_le_add_right hp _));push_cast [EP k1,Yf k2] at i;exact Iq (by push_cast;nlinarith only[i,dw,kl,t,j])
 .
   have ml:=hc.resolve_left sm;push Not at sm;let A:=(H.1.filter (#·<=k-1)).filter (w∈·);let B:=H.m3 w\A;have as:A⊆H.m3 w:=λ _ g=>Y.2 ⟨Bq (Bq g),(Y.1 g).2⟩;have de:(#B:J)+#A=H.deg w:=by exact_mod_cast Zn as
   have al:=sl A (λ _ h=>Bq (Bq h)) ((1-d)*s) λ g hg=>sz g (Bq (Bq hg));have bl:=sl B (λ _ h=>Bq (Bu h)) k λ g hg=>DY (by_contra λ h=>EK hg (Y.2 ⟨Y.2 ⟨Bq (Bu hg),by omega⟩,(Y.1 (Bu hg)).2⟩))
   have me:(#A:J)*((k:J)-1-((1-d)*s-1))<=2/3*(k-1):=(Z3 (c:=2*d*(k-1)) (by nlinarith only[d0,m,j0,t,hr]) (DA #A)).trans <|
     (Zi ml (by nlinarith only[d0,t,j])).trans_eq (by field_simp [d0.ne'])
   have dl:(H.deg w:J)<=n-((k:J)-1)^2:=le_of_mul_le_mul_right
    ((by nlinarith only[de,(sum_sdiff as).trans_le ns,al,bl,me] : (H.deg w:J)*(k-1)<=n-1+2/3*(k-1)).trans
     (by nlinarith only[kl,t,j,Ye (show 0<=(k:J)-2 by linarith) (show 0<=n-((k:J)^2-k+2) by linarith)])) (by linarith)
   rw[show #e=k by omega,show #f=k by omega] at cm
   have i:=DY cm;push_cast [EP k1] at i;exact Iq (by push_cast;nlinarith only[i,dl])
lemma H9{δ:J}(j:0 < δ)(aa:δ<=1/25000000) :∃ a4:ℕ,∀ n ≥ a4,∀ H:Af n,(∀ e∈H.edges,(1-δ)*Y3 n<=(#e:J))->CP H.edges:=by
 refine⟨max 1000000 (Nat.ceil (100/δ^4)),λ n hn H sz=>?_⟩;set d:=δ;set s:=Y3 n;set sd:=Y3 d;have j0:1000000<=n:=We (Yp _ _) hn;have j1:100/d^4<=n:=(W1 _).trans (DY (We (Yj _ _) hn));have z:d<=1/100:=by linarith
 have j3:sd<=1/5000:=(sqrt_le_left (by norm_num)).2 (by linarith)
 have u:(1000:J)<=s:=(le_sqrt (by norm_num) (DA n)).2 (by have:=DY j0;push_cast at this;linarith)
 have o:0<s:=(by linarith);have a1 : 0<sd:=Q2.2 j;have sq : s*s=n:=Q0 (DA n)
 have j5:10<=d^2*s:=by rw[Y8,<- Bx (by positivity),le_sqrt (by positivity) (DA n),div_pow,<- pow_mul];norm_num;exact j1
 have j6:10<=d*s:=by nlinarith only[j5,j,z,Ye j.le o.le]
 by_cases a6 : #H.1<=n
 . exact Km (by omega) (P:=∅) (by simp[FD]) (by simpa using a6)
 set t:=#H.1-n;obtain⟨P,a3,pm⟩:=exists_max_image ((H.1.powersetCard 2).powerset.filter (FD H.1)) card ⟨∅,Y.2 ⟨Jd.2 (Jt _),by simp[FD]⟩⟩
 have hP:FD H.1 P:=DK a3
 by_cases ac : t<=#P
 . exact Km (by omega) hP (by omega)
 let M:=P.biUnion id;have ad:#M=2*#P:=Kn hP
 have em a (l:a∈H.1\M) b (p:b∈H.1\M):(a∩b).Nonempty:=if q : a=b then
  q ▸ by rw[inter_self];exact Zv.1 (by have:=H.2 _ (Bu l);omega)
 else by_contra λ h=>by obtain⟨hi,hc⟩:=Lp hP (Bu l) (Bu p) (EK l) (EK p) q (Wy.2 (not_nonempty_iff_eq_empty.1 h));have:=pm _ (Y.2 ⟨Jd.2 (Wz (Jw.2 ⟨Wz (Bu l) (Wk.2 (Bu p)),Yr q⟩) (Jd.1 (Bq a3))),hi⟩);omega
 have pc S (hS:S⊆H.1) (hSc:4*t<=#S) (hu:∀ a∈S,∀ b∈S,a≠b->(a∩b).Nonempty->Li H a b):CP H.1:=
  have a0:S\M⊆H.1\M:=J1 hS Subset.rfl
  Lq H (by omega) (by omega) (S\M) (λ _ l _ p=>em _ (a0 l) _ (a0 p)) λ U hU=>by
   obtain⟨a,l,b,p,q⟩:=one_lt_card.1 (by have:=le_card_sdiff M S;have:=le_card_sdiff U (S\M);omega : 1<#((S\M)\U))
   exact⟨a,l,b,p,hu a (Bu (Bu l)) b (Bu (Bu p)) q (em a (a0 (Bu l)) b (a0 (Bu p)))⟩
 have ek:∃ m:ℕ,n<=m^2+m+1:=⟨n,by nlinarith⟩
 let k:=Nat.find ek;have k0 : n<=k^2+k+1:=Nat.find_spec ek;have k2 : (n:J)<=k^2+k+1:=by exact_mod_cast k0
 have k1:1<=k:=by by_contra h;simp[show k=0 by omega] at k0;omega
 have kl:(k:J)^2-k+2<=n:=by
  have h:=DY (by have:=Nat.find_min ek (by omega : k-1<k);omega : (k-1)^2+(k-1)+2<=n)
  push_cast [EP k1] at h;linarith
 have kr:s-1<=k:=by linarith [(sqrt_le_left (by positivity)).2 (by nlinarith only[k2,DA k] : (n:J)<=((k:J)+1)^2)]
 have kh:(k:J)<=s+1:=by linarith [(le_sqrt (by linarith) (DA n)).2 (by nlinarith only[kl,kr,u] : ((k:J)-1)^2<=n)]
 let X:=H.1.filter (#·<=k-1);let i:=H.1.filter (#·=k);let A:=X∪i;let B:=H.1.filter (k+1<=#·);have da:F X i:=disjoint_filter.2 λ _ _ l p=>by omega
 have db:F A B:=Za.2 λ _ l p=>by simp only[A,X,i,B,Y9,Y] at l p;omega
 have pt:A∪B=H.1:=by ext e;simp only[A,X,i,B,Y9,Y];exact⟨by tauto,λ h=>by have : #e<=k-1\/#e=k\/k+1<=#e:=(by omega);tauto⟩
 have cp:#H.1=#X+#i+#B:=by rw[<- pt,G7 db,G7 da]
 have ab:(t:J)<=3*#i/s+2*d*#X:=by
  have ht:∑ e∈H.1,(#e:J)*(#e-1)<=(n:J)*(n-1):=by
   have r:=DY (show ∑ e∈H.1,#e*(#e-1)<=n*(n-1) by
    rw[<- BA n,Zb rfl λ e _=>(BA #e).symm,<- Yz]
    exact W7 2 (H.mh Subset.rfl))
   rwa[Yy,Zb rfl λ e he=>by rw[Ji,EP (by have:=H.2 e he;omega)],Ji,EP (by omega)] at r
  rw[<- pt,Qh db,Qh da] at ht;have a9:s<=d^2*n:=by have hm:=Zi j5 o.le;rw[W8,sq] at hm;linarith
  have l1:(#X:J)*((1-2*d)*(n-1))<=∑ e∈X,(#e:J)*(#e-1):=EQ λ e he=>by have l:=sz e (Bq he);have p : ((1-d)*s)*((1-d)*s-1)=(1-2*d+d^2)*n-(1-d)*s:=(by linear_combination (1-d)^2*sq);nlinarith only[l,p,show 0<=(1-d)*s-1 by nlinarith only[z,u],j,z,a9,u]
  have l2:(#i:J)*((1-3/s)*(n-1))<=∑ e∈i,(#e:J)*(#e-1):=EQ λ e he=>by
   rw[DK he];have l:(1-3/s)*n=n-3*s:=by field_simp [o.ne'];nlinarith only[sq]
   nlinarith only[k2,kh,u,l,Jx.2 (div_le_one_of_le₀ (by linarith : (3:J)<=s) o.le)]
  have l3:(#B:J)*(n-1)<=∑ e∈B,(#e:J)*(#e-1):=EQ λ e he=>by have : (k:J)+1<=#e:=(by exact_mod_cast DK he);nlinarith only[this,k2,DA k]
  have le:=le_of_mul_le_mul_right (by linarith : ((#X:J)*(1-2*d)+#i*(1-3/s)+#B)*(n-1)<=(n:J)*(n-1)) (by nlinarith only[u,sq] : (0:J)<n-1)
  have te:(t:J)=(#X:J)+#i+#B-n:=by dsimp [t];rw[cp,Yf (by omega)];push_cast;ring
  linarith [show (#i:J)*(1-3/s)=#i-3*#i/s by ring]
 by_cases am : #X<=300
 .
   have hA e (h:e∈A):#e<=k:=(Y9.1 h).elim (λ h=>by have:=DK h;omega) λ h=>(DK h).le
   refine pc A (pt ▸ W4) ?_ λ a v b y q ⟨w,hw⟩=>
    Ko j z j6 u kl kr kh H sz (pt ▸ Zg _ v) (pt ▸ Zg _ y) q
     (hA _ v) (hA _ y) (Z4.1 hw).1 (Z4.1 hw).2 <|
     Or.inr <| (DY ((card_filter_le X _).trans am)).trans ((Zr (by linarith : (0:J)<3*d)).2 (by push_cast;linarith))
   have h3:3*(#i:J)/s<=2*d*#i:=(Bx o).2 (by nlinarith only[j6,DA #i])
   have a8:(#A:J)=#X+#i:=(by rw[G7 da];push_cast;rfl);exact Iq (by push_cast;nlinarith only[ab,h3,a8,z,DA #A])
 push Not at am
 by_cases ap : (#i:J)<=s*#X/15
 .
   refine pc X (Zh _ _) ?_ λ a v b y q ⟨w,hw⟩=>
    Ko j z j6 u kl kr kh H sz (Bq v) (Bq y) q
     (by have:=DK v;omega) (by have:=DK y;omega) (Z4.1 hw).1 (Z4.1 hw).2 (Or.inl (Or.inl (Y.1 v).2))
   have h3:3*(#i:J)/s<=#X/5:=(Bx o).2 (by nlinarith only[ap])
   exact Iq (by push_cast;nlinarith only[ab,h3,z,DA #X])
 push Not at ap;have a2:20*s<=#i:=by have a5 : (300:J)<=#X:=DY am.le;nlinarith only[a5,ap,u]
 have t2:2*(t:J)<10*#i/s:=by
  rw[lt_div_iff₀ o];have hm:3*(#i:J)/s*s=3*#i:=by field_simp [o.ne']
  have p:2*d*(#X:J)*s<2*#i:=by nlinarith only[mul_lt_mul_of_pos_left (show (#X:J)*s<15*#i by linarith) (by linarith : 0<2*d),z,DA #i]
  nlinarith only[ab,hm,p,u]
 have dc (f9:Fe n) (V:A6 n):∑ x∈V,#(f9.filter (x∈·))=∑ e∈f9,#(e∩V):=by simp_rw [Yo];rw[J4];exact Zb rfl λ e _=>by rw[<- Yo];congr 1;ext x;simp[and_comm]
 let U:=I.filter λ x:Fin n=>1/(4*d)<=(#(X.filter (x∈·)):J)
 have vb:(#U:J)<=8*d*#X*s:=by
  have l:(#U:J)/(4*d)<=((∑ e∈X,#e:ℕ):J):=by rw[div_eq_mul_one_div];exact (EQ λ _ x=>(Y.1 x).2).trans (by rw[<- Yy];exact DY ((dc X U).trans_le (Zl λ _ _=>AP Zq)))
  have h3:((∑ e∈X,#e:ℕ):J)<=2*s*#X:=by rw[Yy];exact (Ax λ e he=>by have:=DY (by have:=DK he;omega : #e<=k);linarith).trans_eq (Y8 _ _)
  exact ((Bx (by linarith : 0<4*d)).1 (l.trans h3)).trans_eq (by ring)
 let W:=i.filter λ e=>Y3 (d*n)<=#(e∩U)
 have as:(#W:J)<=#i/20:=by
  have l:(#W:J)*(sd*s)<=(#U:J)*(2*s):=by
   rw[<- sqrt_mul j.le];refine ((EQ λ _ he=>(Y.1 he).2).trans_eq (by rw[<- Yy,<- dc W U,Yy])).trans (Ax λ x _=>?_)
   have r:=DY (H.mg (W:=W) (λ _ h=>Bq (Bq h)) (r:=k) (λ _ h=>(DK (Bq h)).ge) x);rw[Ji,EP k1,EP (by omega : 1<=n)] at r;nlinarith only[r,kr,u,sq,DA #(W.filter (x∈·))]
  have h4:(#W:J)<=16*sd*#X*s:=le_of_mul_le_mul_right (by
   have:(16*sd*(#X:J)*s)*(sd*s)=16*d*#X*s*s:=by linear_combination 16*(#X:J)*s*s*Q0 j.le
   nlinarith only[l,vb,this,o]) (Wv a1 o)
  nlinarith only[h4,j3,ap,a1,DA #i]
 let G:=i\(W∪M)
 have gc:5*s+2*t<=#G:=by
  have m2:(#M:J)<=2*t:=by exact_mod_cast (by omega : #M<=2*t)
  have l:10*(#i:J)/s<=#i/20:=(Bx o).2 (by nlinarith only[u,DA #i])
  linarith [Lr i (W∪M),BF W M]
 have gs:G⊆H.1\M:=λ _ h=>Y0.2 ⟨Bq (Bu h),λ hm=>EK h (Zp _ hm)⟩;refine Lq H (by omega) (by omega) G (λ _ l _ p=>em _ (gs l) _ (gs p)) λ T hT=>?_
 let j9:=G\T;have si:5*s<=#j9:=by have p : (#T:J)<=2*t:=(by exact_mod_cast (show #T<=2*t by omega));linarith [Lr G T]
 have sg:(n:J)<((∑ w∈I\U,#(j9.filter (w∈·)):ℕ):J):=by
  rw[dc j9 (I\U),show ∑ e∈j9,#(e∩(I\U))=∑ e∈j9,#(e\U) from Zb rfl λ _ _=>Z8 card (by ext;simp),Yy]
  have ge:=EQ (A:=j9) (f:=λ e=>(#(e\U):J)) (c:=s/2) λ e he=>by have g:=Bu he;have nb:(#(e∩U):J)<Y3 (d*n):=by_contra λ h=>EK g (Zg _ (Y.2 ⟨Bu g,not_lt.1 h⟩));have hc:(#(e\U):J)+#(e∩U)=k:=(by rw[<- DK (Bu g)];exact_mod_cast Y1 e U);rw[sqrt_mul j.le] at nb;nlinarith only[nb,hc,kr,j3,u]
  nlinarith only[ge,si,u,sq]
 obtain⟨w,wm,w2⟩:∃ w∈I\U,1<#(j9.filter (w∈·)):=by_contra λ hn=>by
  push Not at hn;have l:∑ w∈I\U,#(j9.filter (w∈·))<=n:=(Zl λ w hw=>hn w hw).trans (by simp;exact (Yv _).trans_eq (Zt n))
  linarith [DY l]
 obtain⟨a,v,b,y,a7⟩:=one_lt_card.1 w2
 refine⟨a,Bq v,b,Bq y,Ko j z j6 u kl kr kh H sz
  (Bq (Bu (Bu (Bq v)))) (Bq (Bu (Bu (Bq y)))) a7 (DK (Bu (Bu (Bq v)))).le (DK (Bu (Bu (Bq y)))).le (Y.1 v).2 (Y.1 y).2 <| Or.inr <| ?_⟩
 exact (by_contra λ h=>EK wm (Y.2 ⟨Z0 w,not_lt.1 h⟩):(#(X.filter (w∈·)):J)<1/(4*d)).le.trans
  (Wq zero_le_one (by linarith) (by linarith))
lemma GD{C k M:ℕ}{b:J}(g:2<=C)(e:k<=M)(h:(M:J)<=b*(C-1)):Z6 (-b)<=(1-1/(C:J))^k:=by
 have i:(2:J)<=C:=(by exact_mod_cast g);have c:(0:J) < C:=by linarith
 have d:0 < (C:J)-1:=(by linarith);have a:0 < 1-1/(C:J):=by rw[sub_pos,div_lt_one c];linarith
 have f:Z6 (-(1:J)/(C-1))<=1-1/(C:J):=by
  rw[neg_div,Q8,inv_le_comm₀ (Wm _) a,show (1-1/(C:J))⁻¹=1+1/(C-1) by field_simp [c.ne',d.ne'];ring]
  linarith [add_one_le_exp (1/((C:J)-1))]
 refine (Wp.2 ?_).trans ((exp_nat_mul _ M).symm ▸ (pow_le_pow_left₀ (Wm _).le f M).trans
  (pow_le_pow_of_le_one a.le (by linarith [Qq zero_lt_one c]) e))
 rw[show (M:J)*(-(1 : J)/(C-1))=-(M:J)/(C-1) by ring,Zr d];linarith
lemma Iw:(32/100:J)<=Z6 (-(9/8))/\(1/10:J)<=Z6 (-(9/4)):=by
 have b:Z6 (1/8)<=8/7:=by have h:=add_one_le_exp (-(1/8 : J));rw[Q8] at h;rw[<- inv_le_inv₀ (by norm_num) (Wm _)];linarith
 have a:(32/100:J)<=Z6 (-(9/8)):=by
  rw[Q8,le_inv_comm₀ (by norm_num) (Wm _),show (9/8 : J)=1+1/8 by norm_num,W5]
  have:=exp_one_lt_d9;nlinarith [Wm (1/8:J)]
 exact⟨a,by rw[show -(9/4 : J)=-(9/8)+-(9/8) by norm_num,W5];nlinarith⟩
lemma Iv{x:J}(a:0 < x):Z6 (-x) < 6/x^3:=by have h:=sum_le_exp_of_nonneg a.le 4;simp[sum_range_succ,J0] at h;rw[Q8,lt_div_iff₀ (Wn a 3),inv_mul_eq_div,div_lt_iff₀ (Wm x)];nlinarith [Yd x]
lemma KO{e:Type*}[Z5 e](T:O e)(p:e->J)(g:∀ j∈T,0<=p j)(f:∀ j∈T,p j<=1){α:J}(b:0<=α) :(1-#T*α)*∏ j∈T,p j+α*∑ j∈T,∏ i∈T.erase j,p i<=∏ j∈T,(p j+α*(1-p j)):=by
 induction T using Finset.induction_on with
 | empty=>simp
 | @insert t S ht ih=>
  have d:=λ j a=>g j (W3 a);have c:=λ j a=>f j (W3 a)
  have k:∑ j∈insert t S,∏ i∈(insert t S).erase j,p i=(∏ j∈S,p j)+p t*∑ j∈S,∏ i∈S.erase j,p i:=by rw[Qk ht,erase_insert ht,Yz];congr 1;exact Zb rfl λ j a=>by rw[erase_insert_of_ne (ne_of_mem_of_not_mem a ht).symm,prod_insert λ h=>ht (mem_of_mem_erase h)]
  rw[Yn ht,J5,Wh,prod_insert ht,prod_insert ht,k]
  calc
   _=p t*((1-#S*α)*∏ j∈S,p j+α*∑ j∈S,∏ i∈S.erase j,p i)+α*(1-p t)*∏ j∈S,p j:=by ring
   _ <=p t*∏ j∈S,(p j+α*(1-p j))+α*(1-p t)*∏ j∈S,(p j+α*(1-p j)):=
    Q7 (Z3 (ih d c) (g t (Zu _ _)))
     (Z3 (prod_le_prod d λ j a=>by nlinarith only[b,c j a])
      (Ye b (Jx.2 (f t (Zu _ _)))))
   _ = _:=by ring
lemma KN{β:Type*}[W2 β][Z5 β]{C:ℕ}(hC:0 < C)(W:O β){k:ℕ}(B:Fin k->O β)(c:Fin k->Fin C)(m:Injective c)(S:O (Fin k)) :(AA λ _:β=>CN C hC).prob (λ a=>∀ i∈S,∃ z∈B i∩W,a z=c i)<=
   ∏ i∈S,(1-(1-1/(C:J))^#(B i∩W)):=by
 let P:=AA λ _:β=>CN C hC;have o:(0:J) < C:=J9.2 hC;let α:J:=1/C;have v : 0<=α:=(by positivity);have g:0<=1-α:=by rw[Jx,Jy o];exact_mod_cast hC
 have a0:∀ z (E:(β->Fin C)->Prop),P.prob E=∑ q:Fin C,P.prob λ a=>a z=q/\E a:=λ z E=>by simp_rw [Az.mo];rw[<- P.mz];congr 1;ext a;by_cases h : E a <;> simp[h]
 induction W using Finset.induction_on generalizing S with
 | empty=>
  change P.prob _<=_;simp only[inter_empty,Qu,false_and,exists_false,Jv,pow_zero,sub_self];rcases S.eq_empty_or_nonempty with rfl | ⟨a3,b⟩
  . simp[Az.prob,P.sum_w]
  . rw[Az.mo,prod_eq_zero b rfl];exact (sum_eq_zero λ _ _=>by rw[if_neg λ h=>h a3 b,mul_zero]).le
 | @insert z W' hz ih=>
  let Q (R:O (Fin k)) (a:β->Fin C):=∀ i∈R,∃ w∈B i∩W',a w=c i;let E (a:β->Fin C):=∀ i∈S,∃ w∈B i∩insert z W',a w=c i
  have a5:∀ R q,P.prob (λ a=>a z=q/\Q R a)=α*P.prob (Q R):=λ R q=>by
   have hs:∀ s,P.prob (λ a=>a z=s/\Q R a)=P.prob (λ a=>a z=q/\Q R a):=λ s=>by
    let r:=Equiv.piCongrRight λ u : β=>if u=z then Equiv.swap s q else Equiv.refl _
    simp_rw [Az.mo];unfold Az.expect;rw[<- Equiv.sum_comp r]
    refine Zb rfl λ a _=>?_;dsimp only
    rw[show P.w (r a)=P.w a by simp[P,AA,CN],show (r a z=s/\Q R (r a))↔(a z=q/\Q R a) from and_congr (by simp[r,Equiv.swap_apply_eq_iff])
      (forall₂_congr λ i _=>exists_congr λ w=>and_congr_right λ t=>by simp[r,show w≠z from λ h=>hz (h ▸ (Z4.1 t).2)])]
   have ht:=a0 z (Q R);rw[Zb rfl (λ s _=>hs s),Ys,Y2,Zt,Jk] at ht;dsimp only[α];rw[ht];field_simp [o.ne']
  let T:={i∈S|z∈B i};let p i:J:=1-(1-α)^#(B i∩W');have a1:∀ i,0<=p i:=λ i=>Jx.2 (pow_le_one₀ g (by linarith))
  have y:∀ q l,l⊆S->(∀ i∈l,z∈B i->c i≠q)->P.prob (λ a=>a z=q/\E a)<=α*∏ i∈l,p i:=λ q l a8 a7=>by
   have h1:P.prob (λ a=>a z=q/\E a)<=P.prob (λ a=>a z=q/\Q l a):=P.mu λ a ⟨hzq,hall⟩=>⟨hzq,λ i d=>by
     obtain⟨w,t,x⟩:=hall i (a8 d);rw[Z4,Zd] at t;rcases t.2 with rfl | hwW
     . exact Zc (x.symm.trans hzq) (a7 i d t.1)
     . exact⟨w,Z4.2 ⟨t.1,hwW⟩,x⟩⟩
   rw[a5 l q] at h1;exact h1.trans (Z3 (ih l) v)
  let Tc:=T.image c;have a2:#Tc=#T:=Z7 T m
  have f:∑ q:Fin C,P.prob (λ a=>a z=q/\E a)<=(1-#T*α)*∏ i∈S,p i+α*∑ j∈T,∏ i∈S.erase j,p i:=by
   rw[<- sum_add_sum_compl Tc,Qd];refine Q7 ?_ (by rw[sum_image (λ _ _ _ _ h=>m h),Yz];exact Zl λ j _=>y (c j) (S.erase j) (Je _ _) λ i d _ h=>(Yh.1 d).1 (m h))
   calc
    _<=#Tcᶜ*(α*∏ i∈S,p i):=
      Ax λ q hq=>y q S Subset.rfl λ i d a6 e=>(mem_compl.1 hq) (Z9.2 ⟨i,Y.2 ⟨d,a6⟩,e⟩)
    _ = _:=by rw[card_compl,Zt,a2,Yf (a2 ▸ (Yv Tc).trans_eq (Zt C))];dsimp only[α];field_simp [o.ne']
  have n:T⊆S:=Zh _ _;let A:=∏ i∈S\T,p i
  have a4:∏ i∈S,(1-(1-α)^#(B i∩insert z W'))=A*∏ i∈T,(p i+α*(1-p i)):=by
   rw[<- prod_sdiff n];congr 1 <;> refine prod_congr rfl λ i d=>?_
   . rw[Wj,insert_inter_of_notMem λ h=>(Y0.1 d).2 (Y.2 ⟨(Y0.1 d).1,h⟩),Wj]
   . rw[Wj,insert_inter_of_mem (Y.1 d).2,Wj,Yn λ h=>hz (Z4.1 h).2,pow_succ'];dsimp only[p];ring
  rw[<- prod_sdiff n,Zb rfl λ j hj=>show ∏ i∈S.erase j,p i=A*∏ i∈T.erase j,p i by
    rw[<- prod_union (disjoint_sdiff.symm.mono_right (Je _ _))];congr 1;ext i
    simp only[Yh,Y9,Y0];have:=@n i;have:i=j->i∈T:=(· ▸ hj);tauto,<- Yz] at f
  calc
   P.prob E=_:=a0 z E
   _ <=_:=f
   _ = A*((1-#T*α)*∏ j∈T,p j+α*∑ j∈T,∏ i∈T.erase j,p i):=by ring
   _ <=A*∏ j∈T,(p j+α*(1-p j)):=Z3
     (KO T p (λ j _=>a1 j) (λ j _=>by linarith [Jp g #(B j∩W')]) v) (prod_nonneg λ i _=>a1 i)
   _ = _:=a4.symm
lemma JE{V:Type*}[W2 V][Z5 V]{Q:ℕ}(G:Z1 V)[DecidableRel G.Adj] :∀ m (φ:V->Option (Fin Q)),(∀ u v c,G.Adj u v->φ u=some c->φ v≠some c) ->(∀ v,φ v=none->(#(I.filter (G.Adj v)):ℤ)-(#(I.filter λ c:Fin Q=>2<=#{u∈I.filter (G.Adj v) | φ u=some c}):ℤ) < Q) ->#(I.filter (φ ·=none))<=m->∃ z:V->Fin Q,∀ u v,G.Adj u v->z u≠z v:=by
 let N (v:V):=I.filter (G.Adj v);let o (f:V->Option (Fin Q)) (v:V):=I.filter λ c:Fin Q=>2<=#{u∈N v | f u=some c}
 intro m;induction m with
 | zero=>
  intro φ d _ h0
  have s:∀ v,(φ v).isSome:=λ v=>Option.isSome_iff_ne_none.2 λ h=>by have:0 < #(I.filter (φ ·=none)):=Zv.2 ⟨v,Y.2 ⟨Z0 _,h⟩⟩;omega
  exact⟨λ v=>(φ v).get (s v),λ u v g he=>
   d u v _ g (Option.some_get (s u)).symm ((Option.some_get (s v)).symm.trans (Z8 some he.symm))⟩
 | succ m ih=>
  intro φ d n a0;rcases (I.filter (φ ·=none)).eq_empty_or_nonempty with y | ⟨v,hv⟩
  . exact ih φ d n (by rw[y,Jv];omega)
  .
   have p:φ v=none:=(Y.1 hv).2;let U:=I.filter λ c:Fin Q=>1<=#{u∈N v | φ u=some c}
   have hU:#U+#(o φ v)<=#(N v):=by
    rw[Yo,Yo,<- Yg]
    calc
     _<=∑ c:Fin Q,#{u∈N v | φ u=some c}:=Zl λ c _=>by split_ifs <;> omega
     _ = #(I.biUnion λ c:Fin Q=>{u∈N v | φ u=some c}):=
      (Wr λ _ _ _ _ h=>Za.2 λ _ h1 h2=>h (Option.some.inj ((Y.1 h1).2.symm.trans (Y.1 h2).2))).symm
     _ <=#(N v):=Zf (Ww.2 λ _ _=>Zh _ _)
   obtain⟨q,hq⟩:=Zv.1 (show 0 < #(I\U) by rw[card_sdiff_of_subset (Y6 _),Y2,Zt];have:=n v p;change (#(N v):ℤ)-(#(o φ v):ℤ) < Q at this;omega)
   have r:∀ u,G.Adj v u->φ u≠some q:=λ u g e=>
    (Y0.1 hq).2 (Y.2 ⟨Z0 _,Zv.2 ⟨u,Y.2 ⟨Y.2 ⟨Z0 _,g⟩,e⟩⟩⟩)
   let a:=update φ v (some q);refine ih a (λ u w c g e i=>?_) (λ w i=>?_) ?_
   .
    by_cases l : u=v <;> by_cases j : w=v <;> simp[a,l,j] at e i
    . exact g.ne (l.trans j.symm)
    . subst l;exact r w g (e ▸ i)
    . subst j;exact r u g.symm (i ▸ e)
    . exact d u w c g e i
   .
    have t:w≠v:=λ h=>by subst h;simp[a] at i
    have hm:#(o φ w)<=#(o a w):=Zf λ c hc=>Y.2 ⟨Z0 _,(Y.1 hc).2.trans (Zf λ u e=>by
     obtain⟨x,b⟩:=Y.1 e;have k : u≠v:=λ h=>by rw[h,p] at b;cases b
     exact Y.2 ⟨x,by simp[a,k,b]⟩)⟩
    have:=n w (by simpa[a,t] using i);dsimp only[N,o] at hm ⊢;omega
   . rw[show I.filter (a ·=none)=(I.filter (φ ·=none)).erase v by ext u;by_cases k : u=v <;> simp[a,k],Zm hv];omega
set_option maxHeartbeats 800000 in
lemma JD{ζ:J}(q:0 < ζ)(a0:ζ<=1)
  {V:Type} [W2 V] [Z5 V] {l:ℕ} (a3:(10:J)^18<=ζ^6*l)
  (au:Fintype.card V<=l^2) (G:Z1 V) [DecidableRel G.Adj]
  (a9:∀ v,#(I.filter (G.Adj v))<=l)
  (bb:∀ v,(#{p∈I.filter (G.Adj v) ×ˢ I.filter (G.Adj v)|G.Adj p.1 p.2}:J)<=(1-ζ)*l*(l-1)) :
  ∃ Q:ℕ,0 < Q/\(Q:J)<=(1-ζ/360)*l/\∃ ψ:V->Fin Q,∀ u v,G.Adj u v->ψ u≠ψ v:=by
 let N (v:V):=I.filter (G.Adj v);have b4:(10:J)^18<=ζ^3*l:=by nlinarith only[a3,pow_le_pow_of_le_one q.le a0 (show 3<=6 by omega),q]
 have d:(10:J)^18<=l:=(by nlinarith only[a3,pow_le_one₀ q.le a0 (n:=6)]);have ag:(10:J)^5<=ζ^2*l:=by nlinarith only[a3,pow_le_pow_of_le_one q.le a0 (show 2<=6 by omega),d]
 have bw:10^5<=l:=(by rify;linarith only[d]);let C:=9*l/10
 have b2:2<=C:=(by omega);have ac:0 < C:=by omega
 have ad:(0:J) < C:=J9.2 ac;have ai:(899/1000:J)*l<=C:=by have h : 9*l<=10*C+9:=(by omega);rify at h;linarith only[h,d]
 have b6:(C:J)<=(9/10:J)*l:=by have h : 10*C<=9*l:=(by omega);rify at h;linarith only[h]
 let U:=CN C ac;let P:=AA λ _:V=>U;let Hi:=I.filter λ v:V=>(1-ζ/4)*l < #(N v);let sv (v:V) (ω:V->Fin C):=#(I.filter λ c:Fin C=>2<=#{u∈N v | ω u=c/\∀ w,G.Adj u w->ω w≠c});let a2 v ω:=(sv v ω:J) < (ζ/350)*l;set x1:J:=(2/10000:J)*ζ^2*l;set x2:J:=(7/100000:J)*ζ*l
 have bc:∀ v∈Hi,P.prob (a2 v)<=Z6 (-x1)+Z6 (-x2):=λ v hv=>by
  have aq:(1-ζ/4)*l < #(N v):=(Y.1 hv).2;let o:=N v;let Wc:=(I:O V)\o;let eN:=o.equivFin;let g i:=(eN.symm i).1;have ao:Injective g:=λ _ _ h=>eN.symm.injective (Jb h);let NA:={p∈(I:O (Fin #o)).offDiag|¬ G.Adj (g p.1) (g p.2)}
  have bs:(48/100:J)*ζ*(l:J)^2<=#NA:=by
   have h1:#NA+#{p∈o ×ˢ o|G.Adj p.1 p.2}=#o*#o-#o:=by
    have ap:{p∈o ×ˢ o | G.Adj p.1 p.2}={p∈(I:O (Fin #o)).offDiag | G.Adj (g p.1) (g p.2)}.image λ p=>(g p.1,g p.2):=by
     ext ⟨a,b⟩;simp only[Y,Ym,Z9,mem_offDiag,Z0,Yc,Prod.mk.injEq]
     exact⟨λ⟨⟨ha,hb⟩,h⟩=>⟨(eN ⟨a,ha⟩,eN ⟨b,hb⟩),⟨λ e=>h.ne (by simpa[g] using Z8 g e),by simpa[g]⟩,by simp[g],by simp[g]⟩,
      by rintro⟨⟨x,y⟩,⟨_,h⟩,rfl,rfl⟩;exact⟨⟨(eN.symm x).2,(eN.symm y).2⟩,h⟩⟩
    rw[ap,Z7 _ (λ _ _ h=>Qo (ao (Prod.mk.inj h).1) (ao (Prod.mk.inj h).2)),Qd,Zo,offDiag_card,Y2,Zt]
   rify [Nat.le_mul_self #o] at h1
   have be:((1-ζ/4)*l)*((1-ζ/4)*l-1)<=(#o:J)*#o-#o:=by nlinarith only[aq,show 0<=(1-ζ/4)*l-1 by nlinarith only[a0,d]]
   nlinarith only[h1,be,bb v,ag,show (10 : J)^5<=ζ*l by nlinarith only[ag,q,a0],q,a0,d,Yd ζ]
  let Pi:=AA λ _:Fin #o=>U;let Po:=AA λ _:Wc=>U;let jn (τ:Fin #o->Fin C) (m:Wc->Fin C) (u:V):=if h : u∈o then τ (eN ⟨u,h⟩) else m ⟨u,Y0.2 ⟨Z0 _,h⟩⟩
  have bq:P.prob (a2 v)=Pi.expect λ τ=>Po.prob λ m=>a2 v (jn τ m):=by
   have hm:#o+#Wc=Fintype.card V:=by rw[<- Zj disjoint_sdiff,union_sdiff_of_subset (Y6 o),Y2]
   have hw:∀ τ m,P.w (jn τ m)=Pi.w τ*Po.w m:=λ τ m=>by simp only[P,Pi,Po,AA,U,CN,prod_const,Y2,Fintype.card_coe,Zt,<- pow_add,hm]
   rw[Az.mo];unfold Az.expect
   rw[<- Equiv.sum_comp (Equiv.mk (λ p:(Fin #o->Fin C) × (Wc->Fin C)=>jn p.1 p.2)
     (λ ω=>(λ i=>ω (g i),λ j=>ω j.1))
     (λ⟨τ,m⟩=>Qo (funext λ i=>by simp[jn,g,(eN.symm i).2]) (funext λ j=>by simp[jn,(Y0.1 j.2).2]))
     (λ ω=>funext λ u=>by dsimp only[jn];split_ifs <;> simp[g])),Fintype.sum_prod_type]
   refine Zb rfl λ τ _=>?_;dsimp only;rw[Az.mo];unfold Az.expect;rw[Yz];exact Zb rfl λ m _=>by simp only[Equiv.coe_fn_mk,hw τ m];ring
  let hit (p:Fin #o × Fin #o) c (τ:Fin #o->Fin C):=I.filter (τ ·=c)={p.1,p.2};let ok (τ:Fin #o->Fin C) c:=∃ p∈NA,hit p c τ;let Mv (τ:Fin #o->Fin C):J:=#(I.filter (ok τ))
  have bt:(8/100:J)*ζ*l<=Pi.expect Mv:=by
   have bj : ∀ τ,2*Mv τ=∑ p∈NA,∑ c : Fin C,if hit p c τ then (1 : J) else 0:=λ τ=>by
    rw[J4]
    have ht : ∀ c : Fin C,(∑ p∈NA,if hit p c τ then (1 : J) else 0)=if ok τ c then 2 else 0:=λ c=>by
     rw[<- Wu,Ys,Jk,mul_one]
     by_cases hg : ok τ c
     .
      rw[if_pos hg];obtain⟨⟨a,b⟩,hNAab,hs⟩:=hg;obtain⟨hO,a6⟩:=Y.1 hNAab;have ar:a≠b:=(mem_offDiag.1 hO).2.2
      have hf:{p∈NA|hit p c τ}={(a,b),(b,a)}:=by
       ext ⟨x,y⟩;simp only[NA,hit,Y,mem_offDiag,Z0,Yc,Zd,Z2,Prod.mk.injEq];rw[hs];constructor
       . rintro⟨⟨b8,_⟩,he⟩;have hx:=Finset.ext_iff.1 he x;have hy:=Finset.ext_iff.1 he y;simp only[Zd,Z2,true_or,or_true,iff_true] at hx hy;rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact Zc rfl b8 | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩
       .
        rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
        . exact⟨⟨ar,a6⟩,rfl⟩
        . exact⟨⟨ar.symm,λ e=>a6 e.symm⟩,Wf _ _⟩
      rw[hf,Yr λ h=>ar (Prod.mk.inj h).1];norm_num
     . rw[if_neg hg,filter_eq_empty_iff.2 λ p hp h=>hg ⟨p,hp,h⟩,Jv,Qv]
    rw[Zb rfl λ c _=>ht c,<- Wu,Ys,Jk];dsimp only[Mv];ring
   have bf:∀(a b:Fin #o),a≠b->∀ c,Pi.prob (hit (a,b) c)=(1/(C:J))^2*(1-1/(C:J))^(#o-2):=λ a b aw c=>by
    let S:O (Fin #o):={a,b};let f k (x:Fin C):J:=if k∈S then (if x=c then 1 else 0) else (if x≠c then 1 else 0);have b3 : U.expect (λ x=>if x=c then (1 : J) else 0)=1/C:=by simp[Az.expect,U,CN,div_eq_inv_mul]
    have am : U.expect (λ x=>if x≠c then (1 : J) else 0)=1-1/C:=by rw[show (λ x=>if x≠c then (1 : J) else 0)=λ x=>1-if x=c then 1 else 0 by ext x;split_ifs <;> simp_all,U.expect_sub,U.mv,b3]
    rw[Az.mo]
    trans Pi.expect λ τ=>∏ k:Fin #o,f k (τ k)
    .
     congr 1;ext τ;by_cases h : hit (a,b) c τ
     .
      rw[if_pos h];refine (prod_eq_one λ k _=>?_).symm;have hk:τ k=c↔k∈S:=by simpa[S] using Finset.ext_iff.1 h k
      by_cases hm : k∈S <;> simp[f,hm,hk]
     . rw[if_neg h];simp only[hit,Finset.ext_iff,Y,Z0,Yc] at h;push Not at h;obtain⟨k,hk⟩:=h;exact (prod_eq_zero (Z0 k) (by by_cases hm : k∈S <;> simp only[f,hm,ite_true,ite_false] <;> simp[S,hm] at hk <;> simp[hk])).symm
    . dsimp only[Pi];rw[Dz (β:=λ _=>Fin C) (λ _=>U) f,<- prod_mul_prod_compl S,prod_congr rfl (g:=λ _=>1/(C:J)) λ k hk=>by simp only[f,if_pos hk,b3],prod_const,Yr aw,prod_congr rfl (g:=λ _=>1-1/(C:J)) λ k hk=>by simp only[f,if_neg (mem_compl.1 hk),am],prod_const,card_compl,Zt,Yr aw]
   have bu:2*Pi.expect Mv=(#NA:J)*(1/C)*(1-1/(C:J))^(#o-2):=by
    rw[<- Pi.my 2 Mv];simp_rw [bj];rw[Pi.mz];refine (Zb rfl (g:=λ _=>(1/(C:J))*(1-1/(C:J))^(#o-2)) λ p hp=>?_).trans (by rw[Ys,Jk];ring)
    rw[Pi.mz,Zb rfl λ c _=>by
     convert (Pi.mo (hit p c)).symm.trans (bf p.1 p.2 (mem_offDiag.1 (Y.1 hp).1).2.2 c),
     Ys,Y2,Zt,Jk];field_simp [ad.ne']
   have bd:(32/100:J)<=(1-1/(C:J))^(#o-2):=Iw.1.trans (GD b2 (M:=l) (by have:=a9 v;change #o<=l at this;omega) (by nlinarith only[ai,d]))
   have br:(48/90:J)*ζ*l<=(#NA:J)*(1/C):=(by rw[mul_one_div,Zr ad];nlinarith only[bs,b6,q,d]);nlinarith only[bu,Wi br bd (by norm_num) (by positivity),q,d]
  let a5 τ:=Mv τ<=(6/100:J)*ζ*l
  have bo:Pi.prob a5<=Z6 (-x1):=by
   have bk:∀ τ i x,|Mv (update τ i x)-Mv τ|<=2:=λ τ i x=>by
    have a7:∀ z t,(∀ k≠i,z k=t k)->Mv z<=Mv t+2:=λ z t h=>by
     have a4:I.filter (ok z)⊆I.filter (ok t)∪{z i,t i}:=λ c hc=>
      if hm : c∈({z i,t i} : O _) then Zp _ hm else by
       simp only[Zd,Z2,not_or] at hm;have ap:∀ k,z k=c↔t k=c:=λ k=>if hk : k=i then by subst hk;simp[Ne.symm hm.1,Ne.symm hm.2] else by rw[h k hk]
       exact Zg _ (Y.2 ⟨Z0 _,by simp only[ok,hit,<- ap];exact (Y.1 hc).2⟩)
     dsimp only[Mv];exact_mod_cast (Zf a4).trans ((Zw _ _).trans (Nat.add_le_add_left card_le_two _))
    exact Yb.2 ⟨by linarith only[a7 τ (update τ i x) λ k hk=>(update_of_ne hk x τ).symm],
     by linarith only[a7 (update τ i x) τ λ k hk=>update_of_ne hk x τ]⟩
   set t1:J:=(2/100:J)*ζ*l
   calc
    Pi.prob a5<=Pi.prob λ τ=>Mv τ<=Pi.expect Mv-t1:=Pi.mu λ τ aj=>by dsimp only[a5,t1] at *;linarith only[aj,bt]
    _ <=Z6 (-2*t1^2/(4*l)):=CD (λ _:Fin #o=>U) Mv (λ _=>2) (λ _=>by norm_num) bk (by positivity) (by positivity)
      (by have h : (#o : J)<=l:=(by exact_mod_cast a9 v);simp only[Ys,Y2,Zt,Jk];linarith only[h])
    _ = Z6 (-x1):=by congr 1;dsimp only[t1,x1];field_simp [(by linarith only[d] : (l:J)≠0)];ring
  have bn:∀ τ,¬ a5 τ->Po.prob (λ m=>a2 v (jn τ m))<=Z6 (-x2):=λ τ aj=>by
   let GC:=I.filter (ok τ);set k:=#GC;have an:(6/100:J)*ζ*l < k:=lt_of_not_ge aj;have bi:0 < k:=by rify;linarith only[an,show (0 : J) < (6/100 : J)*ζ*l by positivity]
   let eG:=GC.equivFin;let a1 (r:Fin k):=(eG.symm r).1;have ay:Injective a1:=λ _ _ h=>eG.symm.injective (Jb h);have b0:∀ r,ok τ (a1 r):=λ r=>(Y.1 (eG.symm r).2).2;let B (r:Fin k):=I.filter λ j:Wc=>∃ u:Fin #o,τ u=a1 r/\G.Adj (g u) j.1
   have bv:∀ r,#(B r)<=2*l:=λ r=>by
    obtain⟨⟨af,ae⟩,_,hs⟩:=b0 r;let D (u:V):=I.filter λ j:Wc=>G.Adj u j.1
    have ax:∀ u,#(D u)<=l:=λ u=>
     (Bt Ju (λ j hj=>Y.2 ⟨Z0 _,(Y.1 hj).2⟩) (λ _ _ _ _ h=>Jb h)).trans (a9 u)
    have a4:B r⊆D (g af)∪D (g ae):=λ j hj=>by
     obtain⟨u,b9,ha⟩:=(Y.1 hj).2;rcases Zd.1 (hs ▸ Y.2 ⟨Z0 _,b9⟩:u∈({af,ae}:O _)) with rfl | h2
     . exact Zg _ (Y.2 ⟨Z0 _,ha⟩)
     . rw[Z2.1 h2] at ha;exact Zp _ (Y.2 ⟨Z0 _,ha⟩)
    have:=(Zf a4).trans ((Zw _ _).trans (Qb (ax _) (ax _)));omega
   let K (r:Fin k) (m:Wc->Fin C):=decide (∃ j∈B r,m j=a1 r);let Ks m:=I.filter (K · m=true)
   have hsv':∀ m,k-#(Ks m)<=sv v (jn τ m):=λ m=>by
    have a4:(I.filter (¬ K · m=true)).image a1⊆I.filter λ c:Fin C=>
      2<=#{u∈o | jn τ m u=c/\∀ w,G.Adj u w->jn τ m w≠c}:=λ c hc=>by
     obtain⟨r,hr,rfl⟩:=Z9.1 hc;obtain⟨⟨a,b⟩,hNAab,hs⟩:=b0 r;obtain⟨hO,a6⟩:=Y.1 hNAab;have bg:∀ j∈B r,m j≠a1 r:=by simpa[K] using (Y.1 hr).2
     have h2:#((I.filter (τ ·=a1 r)).image g)=2:=(Z7 _ ao).trans (by rw[hs,Yr (mem_offDiag.1 hO).2.2])
     refine Y.2 ⟨Z0 _,h2 ▸ Zf λ u hu=>?_⟩;obtain⟨x,hx,rfl⟩:=Z9.1 hu;have ak:τ x=a1 r:=(Y.1 hx).2;refine Y.2 ⟨(eN.symm x).2,by simp[jn,g,(eN.symm x).2,ak],λ w ha aa=>?_⟩
     by_cases ab : w∈o
     .
      simp only[jn,Zz ab] at aa;have h1:∀ y,τ y=a1 r->y=a\/y=b:=λ y hy=>by simpa using (hs ▸ Y.2 ⟨Z0 _,hy⟩ : y∈({a,b} : O _))
      have ha':G.Adj (g x) (g (eN ⟨w,ab⟩)):=(by simpa[g] using ha);rcases h1 x ak with rfl | rfl <;> rcases h1 _ aa with h2 | h2 <;> rw[h2] at ha'
      . exact G.loopless.irrefl _ ha'
      . exact a6 ha'
      . exact a6 ha'.symm
      . exact G.loopless.irrefl _ ha'
     . simp only[jn,Jm ab] at aa;exact bg ⟨w,Y0.2 ⟨Z0 _,ab⟩⟩ (Y.2 ⟨Z0 _,x,ak,ha⟩) aa
    have bz:#(Ks m)+#(I.filter (¬ K · m=true))=k:=(Zo _).trans (by simp)
    have a7:#(I.filter (¬ K · m=true))<=sv v (jn τ m):=(Z7 _ ay).symm.trans_le (Zf a4);omega
   have am:∀ S:O (Fin k),Po.prob (λ m=>∀ r∈S,K r m=true)<=∏ _r∈S,(9/10:J):=λ S=>by
    rw[show Po.prob (λ m=>∀ r∈S,K r m=true)=Po.prob (λ m=>∀ r∈S,∃ j∈B r∩I,m j=a1 r) by unfold Az.prob;congr 1;ext m;simp[K]]
    refine (KN ac I B a1 ay S).trans (prod_le_prod (λ _ _=>Jx.2 (pow_le_one₀ (by rw[Jx,Jy ad];exact_mod_cast ac) (by linarith only[Qq zero_lt_one ad]))) λ r _=>?_)
    rw[Q4];linarith only[Iw.2.trans (GD b2 (M:=2*l) (bv r) (by push_cast;nlinarith only[ai,d]))]
   set Mu:J:=(9/10:J)*k;set t2:J:=(5/100:J)*k;have az:=FG Po K (p:=λ _=>(9/10 : J)) (λ _=>by norm_num) am (by positivity : 0 < t2)
   rw[show (∑ _r : Fin k,(9/10 : J))=Mu by simp[Mu,Y8]] at az
   refine (Po.mu λ m bh=>?_).trans (az.trans (Wp.2 ?_))
   .
    rw[show (∑ r : Fin k,if K r m then (1 : J) else 0)=#(Ks m) by rw[Yo,Yy];exact Zb rfl λ r _=>by cases K r m <;> simp]
    have av:=hsv' m;rify [show #(Ks m)<=k from (card_filter_le _ _).trans_eq (by simp)] at av;dsimp only[a2,Mu,t2] at *;linarith only[bh,av,an]
   .
    rw[show -t2^2/(2*(Mu+t2/3))=-(15/11000 : J)*k by dsimp only[Mu,t2];field_simp [Nat.cast_ne_zero.2 bi.ne'];ring]
    dsimp only[x2];linarith only[an]
  rw[bq]
  calc
   Pi.expect (λ τ=>Po.prob λ m=>a2 v (jn τ m))
    <=Pi.expect (λ τ=>(if a5 τ then (1 : J) else 0)+Z6 (-x2)):=Pi.na λ τ=>by
     by_cases h : a5 τ
     . rw[if_pos h];linarith only[Po.mr (λ m=>a2 v (jn τ m)),Wm (-x2)]
     . rw[if_neg h,zero_add];exact bn τ h
   _ = Pi.prob a5+Z6 (-x2):=by rw[Pi.mw,<- Az.mo,Pi.mv]
   _ <=Z6 (-x1)+Z6 (-x2):=by linarith only[bo]
 have b5:∑ v∈Hi,P.prob (a2 v) < 1:=by
  have a8:(0:J) < l:=by linarith only[d]
  have bm:(l:J)^2*(6/x1^3) < 1/2:=by rw[show (l:J)^2*(6/x1^3)=75*10^10/(ζ^6*l) by dsimp only[x1];field_simp [q.ne',a8.ne'];ring,div_lt_iff₀ (by positivity)];linarith only[a3]
  have bl:(l:J)^2*(6/x2^3) < 1/2:=by rw[show (l:J)^2*(6/x2^3)=(6*10^15/343 : J)/(ζ^3*l) by dsimp only[x2];field_simp [q.ne',a8.ne'];ring,div_lt_iff₀ (by positivity)];linarith only[b4]
  calc
   _<=(#Hi:J)*(Z6 (-x1)+Z6 (-x2)):=Ax bc
   _ <=(l:J)^2*(Z6 (-x1)+Z6 (-x2)):=Zi (by exact_mod_cast (Yv Hi).trans au) (by positivity)
   _ < (l:J)^2*(6/x1^3+6/x2^3):=mul_lt_mul_of_pos_left (add_lt_add (Iv (by positivity)) (Iv (by positivity))) (Yl a8)
   _ < 1:=by linarith only[bm,bl]
 obtain⟨ω,b7⟩:=P.exists_not_of_sum_prob_lt_one Hi a2 b5;let s:=⌊(ζ/350)*l⌋₊;let Q:=l+1-s;have al:(s:J)<=(ζ/350)*l:=Wt (by positivity)
 have bx:s<=l:=(by rify;nlinarith only[al,a0,d]);have b1:(Q:J)=l+1-s:=by dsimp only[Q];rw[Yf (by omega),J5,Wh]
 have c0:C<=Q:=by have : 10*s<=l:=(by rify;nlinarith only[al,a0,d]);dsimp only[C,Q];omega
 have bp:(Q:J)<=(1-ζ/360)*l:=by
  have:ζ^6<=ζ:=by simpa using pow_le_pow_of_le_one q.le a0 (show 1<=6 by omega)
  nlinarith only[b1,Yu ((ζ/350)*l),show (10 : J)^6<=ζ*l by nlinarith only[a3,this,d]]
 let cC (c:Fin C):Fin Q:=⟨c.val,by omega⟩
 have ah:Injective cC:=λ _ _ h=>Ja (Fin.mk.inj h);let φ (u:V):Option (Fin Q):=if ∀ w : V,G.Adj u w->ω w≠ω u then some (cC (ω u)) else none;refine⟨Q,by dsimp only[Q];omega,bp,JE G _ φ (λ u v c ha hu hv=>?_) (λ v _=>?_) le_rfl⟩
 . dsimp only[φ] at hu hv;split_ifs at hu hv with h1 h2;exact h1 v ha (ah (Option.some.inj (hu.trans hv.symm))).symm
 .
  by_cases hv : v∈Hi
  .
   have a7:sv v ω<=#(I.filter λ c:Fin Q=>2<=#{u∈N v | φ u=some c}):=Bt cC (λ c hc=>Y.2 ⟨Z0 _,(Y.1 hc).2.trans (Zf λ u hu=>by obtain⟨ba,h1,h2⟩:=Y.1 hu;exact Y.2 ⟨ba,by simp only[φ,h1];rw[if_pos h2]⟩)⟩) (λ _ _ _ _ h=>ah h)
   have hs':=(Nat.floor_le_of_le (not_lt.1 (b7 v hv))).trans a7;have:=a9 v;dsimp only[N,Q] at hs' ⊢;omega
  .
   have aq:(#(N v):J)<=(1-ζ/4)*l:=not_lt.1 λ h=>hv (Y.2 ⟨Z0 _,h⟩);have:#(N v) < Q:=by rify;nlinarith only[aq,b1,al,q,d]
   dsimp only[N] at this;omega
set_option maxHeartbeats 600000 in
lemma F4{ζ:J}(d:0 < ζ)(c:ζ < 1) :∃(a8:J) (_:0 < a8) (aq ar:ℕ),∀ α,0 < α->α<=a8 ->∀ r ≥ aq,∀ n ≥ ar,(r:J)<=(1-ζ)*Y3 n ->∀ H:Af n,(∀ e∈H.edges,r<=#e/\(#e:J)<=(1+α)*r) ->∃ Q:ℕ,(Q:J)<=(1-ζ/500)*n/\BQ H.edges Q:=by
 let ζ':=(4/5:J)*ζ;have o:0 < ζ':=(by positivity);have k:ζ'<=1:=by dsimp only[ζ'];linarith only[c]
 refine⟨ζ/20000,by positivity,max 100 ⌈20000/ζ⌉₊,⌈4*(10 : J)^18/ζ'^6⌉₊,λ α a5 ah r hr n hn b3 H a1=>?_⟩
 have aa:100<=r:=We (Yp _ _) hr;have ac:20000<=ζ*r:=by linarith only[(Ze d).1 ((W1 _).trans (by exact_mod_cast We (Yj _ _) hr : (⌈20000/ζ⌉₊ : J)<=r))]
 have z:4*(10:J)^18<=ζ'^6*n:=by linarith only[(Ze (Wn o 6)).1 ((W1 _).trans (by exact_mod_cast hn : (⌈4*(10 : J)^18/ζ'^6⌉₊ : J)<=n))]
 have m:(10:J)^5<=ζ^2*n:=by
  have:ζ'^6<=ζ'^2:=pow_le_pow_of_le_one o.le k (by omega)
  dsimp only[ζ'] at this z;nlinarith only[z,this,Yd ζ,Y7 (α:=J) n]
 have i:(1000:J)<=n:=(by nlinarith only[m,d,c,Yd ζ]);have q:(100:J)<=r:=by exact_mod_cast aa
 have a2:(0:J) < r-1:=(by linarith only[q]);let V:={e:O (Fin n) // e∈H.edges}
 let L:Z1 V:=⟨λ a b=>a≠b/\(a.1∩b.1).Nonempty,⟨λ _ _ ⟨j,h⟩=>⟨j.symm,by rwa[Wj]⟩⟩,⟨λ _ ⟨j,_⟩=>j rfl⟩⟩
 let l (a:V):=I.filter (L.Adj a);let g:J:=(1+α)*r*(n-r)/(r-1);let Δ:=⌈g⌉₊;have a7:(r:J)^2<=(1-ζ)^2*n:=(by have:=pow_le_pow_left₀ (Y7 r) b3 2;rwa[mul_pow,Jj (Y7 n)] at this);have a6:(r:J)<=n/4:=by have : (1-ζ)^2<=1:=(by nlinarith only[d,c]);nlinarith only[a7,this,q,i]
 have a9:(3/4:J)*n<=g:=by
  dsimp only[g];rw[Zr a2];have:(r:J)-1<=(1+α)*r:=by nlinarith only[a5,q]
  nlinarith only[this,a6,q,i]
 have ae:g<=(1+ζ/5000)*n:=by dsimp only[g];rw[Ze a2];linarith only[Wi (by nlinarith only[ah,q] : (1+α)*r<=(1+ζ/20000)*r) (by linarith only[q] : (n:J)-r<=n) (by linarith only[a6,i]) (by positivity),Zi (by nlinarith only[ac,c] : (1+ζ/20000)*r<=(1+ζ/5000)*(r-1)) (by linarith only[i] : (0 : J)<=n)]
 have a0:(3/4:J)*n<=Δ:=a9.trans (W1 g)
 have ax:Fintype.card V<=Δ^2:=by
  rw[Fintype.card_coe];have aj:=(W7 _ ((by decide : 10<=(100 : ℕ).choose 2).trans (Nat.choose_le_choose 2 aa))).trans
   (((sum_const_nat λ _ _=>rfl).symm.trans_le (Zl λ e he=>Nat.choose_le_choose 2 (a1 e he).1)).trans (H.mh Subset.rfl))
  rify at aj ⊢;nlinarith only[aj,C1 n,a0,Y7 (α:=J) (n.choose 2)]
 have ai:∀ S:O V,#S*(r-1)<=∑ f∈S.image Ju,(#f-1):=λ S=>
  (sum_const_nat λ _ _=>rfl).symm.trans_le ((Zl λ b _=>by have:=(a1 b.1 b.2).1;omega).trans_eq
   (sum_image (f:=λ f:O (Fin n)=>#f-1) λ _ _ _ _ h=>Jb h).symm)
 have an:∀ a:V,#(l a)<=Δ:=λ a=>by
  have ad:#(l a)*(r-1)<=#a.1*(n-#a.1):=by
   let i9 u:=(H.m3 u).erase a.1
   have b8:(l a).image Ju⊆a.1.biUnion i9:=λ f hf=>by obtain⟨b,hb,rfl⟩:=Z9.1 hf;obtain⟨j,u,hu⟩:=(Y.1 hb).2;exact Zk.2 ⟨u,(Z4.1 hu).1,Yh.2 ⟨λ h=>j (Jb h.symm),Y.2 ⟨b.2,(Z4.1 hu).2⟩⟩⟩
   have hd:(a.1:Set (Fin n)).PairwiseDisjoint i9:=λ ap ag ao af j=>Za.2 λ f h1 h2=>by obtain⟨b9,ak⟩:=Yh.1 h1;obtain⟨_,ba⟩:=Yh.1 h2;exact j (card_le_one.1 (H.linear f (Y.1 ak).1 a.1 a.2 b9) ap (Z4.2 ⟨(Y.1 ak).2,ag⟩) ao (Z4.2 ⟨(Y.1 ba).2,af⟩))
   calc
    #(l a)*(r-1)<=∑ f∈a.1.biUnion i9,(#f-1):=(ai _).trans (sum_le_sum_of_subset b8)
    _ = ∑ u∈a.1,∑ f∈i9 u,(#f-1):=sum_biUnion hd
    _ <=∑ _u∈a.1,(n-#a.1):=Zl λ u hu=>by have:=H.m9 u;have:=add_sum_erase (H.m3 u) (λ f=>#f-1) (Y.2 ⟨a.2,hu⟩);have:=H.card_ge_two a.1 a.2;dsimp only[i9];omega
    _ = #a.1*(n-#a.1):=by simp
  rify [show 1<=r by omega,(Yv a.1).trans_eq (Zt n)] at ad
  have b5:(#a.1:J)*(n-#a.1)<=(1+α)*r*(n-r):=(Zi (a1 a.1 a.2).2 (by linarith only[B8 a.1])).trans
    (Z3 (by have:=(a1 a.1 a.2).1;rify at this;linarith only[this]) (by positivity))
  exact_mod_cast (show (#(l a) : J)<=g by dsimp only[g];rw[Zr a2];linarith only[ad,b5]).trans (W1 g)
 have bb:∀ a b:V,L.Adj a b->(#(l a∩l b):J)<=(1-ζ')*(Δ-1):=λ a b ha=>by
  obtain⟨w,hw⟩:=ha.2;rw[Z4] at hw;let N1:={t∈l a∩l b|w∈t.1};let N2:={t∈l a∩l b|w∉t.1}
  have az:(#N1:J)<=(ζ/10000:J)*n:=by
   have am:#N1*(r-1)<=n:=(ai N1).trans <| (sum_le_sum_of_subset λ f hf=>by obtain⟨t,ht,rfl⟩:=Z9.1 hf;exact Y.2 ⟨t.2,(Y.1 ht).2⟩).trans <|
    (H.m9 w).trans (Nat.sub_le _ _)
   rify [show 1<=r by omega] at am;exact ((Zr a2).2 am).trans ((Ze a2).2 (by nlinarith only[ac,q,i,c]))
  have al:#N2<=#a.1*#b.1:=by
   have ab:∀ t∈N2,∃ p∈a.1 ×ˢ b.1,p.1∈t.1/\p.2∈t.1/\p.1≠p.2:=λ t ht=>by obtain⟨be,b7⟩:=Y.1 ht;obtain⟨hA,hB⟩:=Z4.1 be;obtain⟨u,hu⟩:=(Y.1 hA).2.2;obtain⟨v,hv⟩:=(Y.1 hB).2.2;rw[Z4] at hu hv;refine⟨(u,v),Ym.2 ⟨hu.1,hv.1⟩,hu.2,hv.2,λ s=>b7 ?_⟩;dsimp only at s;exact (card_le_one.1 (H.linear a.1 a.2 b.1 b.2 λ h=>ha.1 (Jb h)) u (Z4.2 ⟨hu.1,s ▸ hv.1⟩) w (Z4.2 hw)) ▸ hu.2
   rw[<- Yx];exact Bt (λ t=>if h : t∈N2 then (ab t h).choose else (w,w))
    (λ t ht=>by rw[Zz ht];exact (ab t ht).choose_spec.1)
    (λ a4 y a3 x s=>by
     rw[Zz y,Zz x] at s;have s1:=(ab a4 y).choose_spec;have s2:=(ab a3 x).choose_spec;rw[<- s] at s2;by_contra j
     exact s1.2.2.2 (card_le_one.1 (H.linear a4.1 a4.2 a3.1 a3.2 λ h=>j (Jb h)) _ (Z4.2 ⟨s1.2.1,s2.2.1⟩) _ (Z4.2 ⟨s1.2.2.1,s2.2.2.1⟩)))
  have ay:(#N2:J)<=(1+α)^2*(1-ζ)^2*n:=by
   rify at al;have h2:=Wi (a1 a.1 a.2).2 (a1 b.1 b.2).2 (Y7 _) (by positivity)
   have h3:=Z3 a7 (Yd (1+α));nlinarith only[al,h2,h3]
  have au:(1-ζ/200:J)*n<=Δ-1:=by
   have hnr':(n:J)-r<=g:=by dsimp only[g];rw[Zr a2];have : (r:J)-1<=(1+α)*r:=(by nlinarith only[a5,q]);nlinarith only[this,a6,i]
   have h1:(300*(r:J))^2<=(ζ*n)^2:=by have : (1-ζ)^2<=1:=(by nlinarith only[d,c]);nlinarith only[a7,this,m,Y7 (α:=J) n]
   have b4:300*(r:J)<=ζ*n:=by nlinarith only[h1,show 0 < 300*(r:J)+ζ*n by positivity]
   nlinarith only[hnr',W1 g,b4,m,d,c,i]
  have hsp':(#(l a∩l b):J)=#N1+#N2:=by exact_mod_cast (Zo _).symm
  have b6:(ζ/10000:J)+(1+α)^2*(1-ζ)^2<=(1-ζ')*(1-ζ/200):=by
   have h3:=Wi (by nlinarith only[a5,ah,d,c] : (1+α)^2<=1+ζ/5000) (by nlinarith only[d,c] : (1-ζ)^2<=1-ζ) (Yd _) (by positivity)
   dsimp only[ζ'];nlinarith only[h3,d,c]
  linarith only[hsp',az,ay,Zi b6 (by linarith only[i] : (0 : J)<=n),Z3 au (by linarith only[k] : 0<=1-ζ')]
 obtain⟨Q,bc,bd,ψ,b2⟩:=JD o k (by nlinarith only[z,a0,Wn o 6]) ax L an λ a=>by
  have av:(#{p∈l a ×ˢ l a|L.Adj p.1 p.2}:J)=∑ b∈l a,(#(l a∩l b):J):=by rw[<- Yy];congr 1;rw[Yo,sum_product];exact Zb rfl λ b _=>by rw[<- Yo];congr 1;ext t;simp[l]
  change (#{p∈l a ×ˢ l a|L.Adj p.1 p.2}:J)<=_;rw[av]
  calc
   _<=(#(l a):J)*((1-ζ')*(Δ-1)):=Ax λ b hb=>bb a b (Y.1 hb).2
   _ <=Δ*((1-ζ')*(Δ-1)):=Zi (by exact_mod_cast an a) (Ye (by linarith only[k]) (by linarith only[a0,i]))
   _ = _:=by ring
 refine⟨Q,bd.trans ((Z3 (by linarith only[Nat.ceil_lt_add_one (by linarith only[a9,i] : 0<=g),ae] : (Δ:J)<=(1+ζ/5000)*n+1) (by linarith only[k])).trans
  (by dsimp only[ζ'];nlinarith only[m,d,c,i])),
  λ e=>if h : e∈H.edges then ψ ⟨e,h⟩ else ⟨0,bc⟩,λ b1 y b0 x j aw s=>?_⟩
 simp only[Zz y,Zz x] at s;exact b2 ⟨b1,y⟩ ⟨b0,x⟩ ⟨λ h=>j (Z8 Ju h),aw⟩ s
abbrev CI:=@Ax
lemma CQ{a b:J}(d:0<=a)(c:0<=b):0<=a*b:=Ye d c
def Aw(p:Prop)[Decidable p]:J:=if p then 1 else 0
lemma Db p [Decidable p]:0<=Aw p:=by dsimp [Aw];split_ifs <;> norm_num
lemma LZ p [Decidable p]:Aw p<=1:=by dsimp [Aw];split_ifs <;> norm_num
lemma FK{α:Type*}(s:O α)(p:α->Prop)[Zs p]:∑ x∈s,Aw (p x)=#(s.filter p):=by dsimp [Aw];rw[Qg]
lemma B6{a b c:J}(h:a<=b)(d:0<=c):a*c<=b*c:=Zi h d
lemma Cy{a b c:J}(h:a<=b)(d:0<=c):c*a<=c*b:=Z3 h d
lemma D5{α:Type*}{s:O α}{f g:α->J}(h:∀ x∈s,f x=g x):∑ x∈s,f x=∑ x∈s,g x:=Zb rfl h
abbrev A0:=@Y
abbrev CH:=@Z9
abbrev AX:=@Z4
abbrev BC:=@Y9
abbrev AV:=@Z0
abbrev BN:=@Zk
abbrev Ip:=@Z7
abbrev DX{a:ℕ}:(0:J)<=a:=Y7 a
lemma Ln{x:J}(h:0<=x):Y3 (Y3 x)^4=x:=by rw[show Y3 (Y3 x)^4=(Y3 (Y3 x)^2)^2 by ring,Jj (J2 _),Jj h]
def Ck{m:ℕ}(A:Fin m->Fin m->J)(a:Fin m->Bool):J:=
 ∑ j,if a j then ∑ i∈I.filter (·.val < j.val),A i j*Aw (a i) else 0
lemma AN(k:ℕ){x:J}(a:0 < x) :Z6 (-x)<=(k.factorial:J)/x^k:=by
 have h:x^k/k.factorial<=Z6 x:=(single_le_sum (f:=λ i=>x^i/(i.factorial:J)) (λ _ _=>by positivity)
  (Qp.2 (Nat.lt_succ_self k))).trans (sum_le_exp_of_nonneg a.le _)
 rw[Q8,Zr (Wn a k),inv_mul_eq_div,Ze (Wm x)];linarith [(Ze (by positivity : (0 : J) < k.factorial)).1 h]
lemma HP{x:J}(a:0<=x):|Z6 (-x)-(1-x)|<=x^2:=by
 have c:=B6 (by linarith [add_one_le_exp x] : 1+x<=Z6 x) (by nlinarith [Yd (x-1/2)] : 0<=1-x+x^2)
 have b:1<=(1-x+x^2)*Z6 x:=by nlinarith [c,Jp a 3]
 exact Yb.2 ⟨by linarith [add_one_le_exp (-x),Yd x],by rw[Q8];linarith [(inv_le_iff_one_le_mul₀ (Wm x)).2 b]⟩
lemma GB{b:Type*}[W2 b](P:Az b){E A B:b->Prop}(h:∀ a,E a->A a\/B a):P.prob E<=P.prob A+P.prob B:=by
 refine (P.mu h).trans ?_
 simp_rw [P.mo];rw[<- P.mw]
 exact P.na λ a=>by by_cases d : A a <;> by_cases c : B a <;> simp[d,c]
lemma LY{m:ℕ}(S:O (Fin m)) :(#S:J)*(#S-1)/2=∑ j:Fin m,∑ i∈I.filter (·.val < j.val),Aw (i∈S/\j∈S):=by
 let a (x:Fin m):=Aw (x∈S);let b (p:Fin m->Fin m->Prop) [∀ i j,Decidable (p i j)]:=∑ j,∑ i,if p i j then a i*a j else 0;have c:∑ x,a x=#S:=by dsimp [a];rw[FK];simp
 have g:(∑ j,∑ i,a i*a j)=#S*#S:=by simp[<- Jh,<- Yz,c]
 have f:b (·.val < ·.val)=b (λ i j=>j.val < i.val):=by dsimp [b];rw[J4];exact D5 λ _ _=>D5 λ _ _=>by simp[Y8]
 have e:b (·.val < ·.val)+b (λ i j=>j.val < i.val)+∑ j,a j=∑ j,∑ i,a i*a j:=by
  rw[show ∑ j,a j=b (·=·) from D5 λ j _=>by simp[a,Aw]];dsimp [b];simp_rw [<- Yg]
  refine D5 λ j _=>D5 λ i _=>?_;rcases lt_trichotomy i.val j.val with h | h | h
  . simp[Fin.ext_iff,h,h.ne,not_lt.2 h.le]
  . simp[Ja h]
  . simp[Fin.ext_iff,h,h.ne',not_lt.2 h.le]
 have d:∑ j,∑ i∈I.filter (·.val < j.val),Aw (i∈S/\j∈S)=b (·.val < ·.val):=D5 λ j _=>by rw[Wu];exact D5 λ i _=>by simp only[a,Aw];split_ifs <;> simp_all
 linarith [c,g,f,e,d]
lemma Lo{N M:ℕ}(a:Fin M->O (Fin N))(A:O (Fin N))(f:Fin M->J)(c:∀ i,0<=f i) :∑ i,Aw (a i∩A).Nonempty*f i<=∑ u∈A,∑ i,Aw (u∈a i)*f i:=by
 rw[J4];refine DB λ i _=>?_;rw[<- Jh];refine B6 ?_ (c i);dsimp [Aw];split_ifs with h
 . obtain⟨u,b⟩:=h;simpa[Aw,(AX.1 b).1] using single_le_sum (f:=λ u=>Aw (u∈a i)) (λ _ _=>Db _) (AX.1 b).2
 . exact Jn λ _ _=>Db _
lemma Io{m:ℕ}{p:J}(d:0<=p)(q:p<=1)(A:Fin m->Fin m->J)(y:∀ i j,0<=A i j)(W B:J)(x:0 < W)(hB:0<=B)(G:(Fin m->Bool)->Prop)(a0:∀ a,G a->∀ j,∑ i,A i j*Aw (a i)<=W)(a1:∀ a,G a->∑ i,(p*∑ j,A i j)*Aw (a i)<=B) :(AL m (λ _=>p) (λ _=>d) (λ _=>q)).prob (λ a=>G a/\2*B<=Ck A a)<=Z6 (-B/(4*W)):=by
 let e (j:Fin m) (a:Fin m->Bool):=∑ i∈I.filter (·.val < j.val),A i j*Aw (a i);let rw' j a:=min W (e j a);let g (j:Fin m) a:=∑ k∈I.filter (·.val<=j.val),p*rw' k a;let w j a:=if g j a<=B then rw' j a else 0;have o j a:0<=e j a:=Jn λ i _=>CQ (y i j) (Db _);have n j a:0<=rw' j a:=le_min x.le (o j a)
 have l j c b (h:∀ i:Fin m,i.val < j.val->c i=b i):rw' j c=rw' j b:=by dsimp [rw',e];congr 1;exact D5 λ i v=>by rw[h i (A0.1 v).2]
 have z:FF w:=λ j c b h=>by dsimp [w];rw[show g j c=g j b from D5 λ k u=>by rw[l k c b λ i v=>h i (Ya v (A0.1 u).2)],l j c b h]
 have t a:∑ j,p*w j a<=B:=by
  simp only[w,mul_ite,mul_zero,<- Wu];rcases (I.filter λ j:Fin m=>g j a<=B).eq_empty_or_nonempty with h | h;· simp[h,hB]
  obtain⟨a2,f,s⟩:=exists_max_image _ Fin.val h;exact (sum_le_sum_of_subset_of_nonneg (λ k u=>A0.2 ⟨AV _,s k u⟩) λ k _ _=>CQ d (n k a)).trans (A0.1 f).2
 refine (Az.mu _ λ a ⟨hG,h0⟩=>?_).trans
  (F5 d q w z x hB
   (λ j a=>by dsimp [w];split_ifs;exact n j a;exact le_rfl)
   (λ j a=>by dsimp [w];split_ifs;exact W9 _ _;exact x.le) t)
 have r j:w j a=e j a:=by
  have hr k:rw' k a=e k a:=min_eq_right ((sum_le_univ_sum_of_nonneg λ i=>CQ (y i k) (Db _)).trans (a0 a hG k))
  have hc:g j a<=B:=
   calc
     g j a=∑ k∈I.filter (·.val<=j.val),p*e k a:=D5 λ k _=>by rw[hr k]
    _ <=∑ k,p*e k a:=sum_le_univ_sum_of_nonneg λ k=>CQ d (o k a)
    _ <=∑ k,∑ i,p*(A i k*Aw (a i)):=DB λ k _=>by rw[Yz];exact sum_le_univ_sum_of_nonneg λ i=>CQ d (CQ (y i k) (Db _))
    _ = ∑ i,(p*∑ k,A i k)*Aw (a i):=by rw[J4];exact D5 λ i _=>by simp_rw [<- W8];rw[<- Jh,<- Yz]
    _ <=B:=a1 a hG
  simp[w,hc,hr]
 simpa only[Ck,r] using h0
lemma KM{m:ℕ}{p:J}(c:0<=p)(b:p<=1)(A:Fin m->Fin m->J)(s:∀ i j,0<=A i j)(W B:J)(q:0 < W)(r:0<=B)(G:(Fin m->Bool)->Prop)(g:∀ a,G a->∀ j,∑ i,A i j*Aw (a i)<=W)(k:∀ a,G a->∑ i,(p*∑ j,A i j)*Aw (a i)<=B) :(AL m (λ _=>p) (λ _=>c) (λ _=>b)).prob (λ a=>G a/\4*B<=∑ i,∑ j,if i≠j then A i j*Aw (a i)*Aw (a j) else 0)<=2*Z6 (-B/(4*W)):=by
 let P:=AL m (λ _=>p) (λ _=>c) (λ _=>b);let e:=Involutive.toPerm (λ(a:Fin m->Bool) i=>a i.rev) λ _=>funext λ _=>by simp
 have d a i:e a i=a i.rev:=rfl;let A' (i j:Fin m):=A i.rev j.rev
 have l a : (∑ i,∑ j,if i≠j then A i j*Aw (a i)*Aw (a j) else 0)=Ck A a+Ck A' (e a):=by
  have o (B' : Fin m->Fin m->J) τ : Ck B' τ=∑ j,∑ i,if i.val < j.val then B' i j*Aw (τ i)*Aw (τ j) else 0:=D5 λ j _=>by dsimp [Aw];by_cases h : τ j=true <;> simp[h,Wu]
  have n : Ck A' (e a)=∑ j,∑ i,if j.val < i.val then A i j*Aw (a i)*Aw (a j) else 0:=by
   rw[o];refine Fintype.sum_equiv Fin.revPerm _ _ λ j=>Fintype.sum_equiv Fin.revPerm _ _ λ i=>?_;have:i.val < j.val↔j.rev.val < i.rev.val:=by simp[Fin.val_rev];omega
   simp[A',d,this]
  rw[o,n,J4,<- Yg]
  refine D5 λ j _=>by
   rw[<- Yg];refine D5 λ i _=>?_;rcases lt_trichotomy i.val j.val with h | h | h
   . simp[Fin.ext_iff,h,h.ne,not_lt.2 h.le]
   . simp[Ja h]
   . simp[Fin.ext_iff,h,h.ne',not_lt.2 h.le]
 have u:=Io c b A s W B q r G g k
 have t:P.prob (λ a=>G a/\2*B<=Ck A' (e a))<=Z6 (-B/(4*W)):=by
  rw[show P.prob (λ a=>G a/\2*B<=Ck A' (e a))=P.prob (λ a=>G (e a)/\2*B<=Ck A' a) by
   simp_rw [P.mo]
   exact Fintype.sum_equiv e _ _ λ a=>by
    dsimp [Az.expect];rw[show P.w (e a)=P.w a from Fintype.prod_equiv Fin.revPerm _ _ λ _=>rfl,show e (e a)=a from e.left_inv a]]
  exact Io c b A' (λ _ _=>s _ _) W B q r (λ a=>G (e a))
   (λ a f j=>(Fintype.sum_equiv Fin.revPerm _ _ λ i=>by simp[A',d]).trans_le (g (e a) f j.rev))
   (λ a f=>(Fintype.sum_equiv Fin.revPerm _ _ λ i=>by
    simp only[A',d,Fin.revPerm_apply];congr 1
    . congr 1;exact Fintype.sum_equiv Fin.revPerm _ _ λ _=>rfl
    . simp).trans_le (k (e a) f))
 refine (GB P (A:=λ a=>G a/\2*B<=Ck A a) (B:=λ a=>G a/\2*B<=Ck A' (e a))
  λ a ⟨f,hge⟩=>by rw[l] at hge;by_cases h : 2*B<=Ck A a;exact Or.inl ⟨f,h⟩;exact Or.inr ⟨f,by linarith⟩).trans ?_
 linarith [u,t]
lemma LH{N m r D:ℕ}(hr:2<=r)(hD:2<=D)(E:Fin m->O (Fin N))(a8:∀ i:Fin m,1<=(E i).card/\(E i).card<=r)(ae:∀ i j:Fin m,i≠j->(E i∩E j).card<=1) :∃(k:ℕ) (f:Fin N ↪ Fin k) (H:Af k) (d:Fin m ↪ O (Fin k)),N<=k/\k<=N+2*m*r*(D+r+2)/\(∀ e∈H.edges,#e=r)/\(∀ i:Fin m,d i∈H.edges)/\(∀ i:Fin m,∀ v:Fin N,f v∈d i↔v∈E i)/\(∀ e∈H.edges,(∃ v:Fin N,f v∈e)↔∃ i:Fin m,d i=e)/\(∀ v:Fin N,H.deg (f v)=(I.filter (λ i:Fin m=>v∈E i)).card)/\(∀ u:Fin k,(∀ v:Fin N,f v≠u)->D-1<=H.deg u/\H.deg u<=D):=by
 obtain⟨q,ag,al,a7⟩:=Nat.exists_prime_lt_and_le_two_mul (D+r+2) (by omega)
 have:Fact (Nat.Prime q):=⟨ag⟩;let k:=N+m*r*q;let l:Fin N ⊕ (Fin m × Fin r × ZMod q) ≃ Fin k:=Fintype.equivFinOfCardEq (by simp[k];ring)
 let f:Fin N ↪ Fin k:=⟨λ v=>l (Sum.inl v),λ _ _ h=>Sum.inl.inj (l.injective h)⟩;let pt (i:Fin m) (a:Fin r) (y:ZMod q):=l (Sum.inr (i,a,y));have g {i₁ i₂ a₁ a₂ y₁ y₂} (h:pt i₁ a₁ y₁=pt i₂ a₂ y₂):i₁=i₂/\a₁=a₂/\y₁=y₂:=by simpa using Sum.inr.inj (l.injective h)
 have a4 {a b:ℕ} (ha:a < q) (hb:b < q) (h:(a:ZMod q)=b):a=b:=by simpa[ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] using Z8 ZMod.val h
 let z i:=(E i).image f∪(range (r-#(E i))).image λ y : ℕ=>pt i ⟨0,by omega⟩ y
 let pV (p:Fin m × Fin (D-1) × ZMod q):=I.image λ a:Fin r=>pt p.1 a ((p.2.1.val:ZMod q)*a.val+p.2.2)
 have ac i:#(z i)=r:=by
  rw[Zj (Za.2 λ _ h1 h2=>by obtain⟨_,_,rfl⟩:=CH.1 h1;obtain⟨_,_,h⟩:=CH.1 h2;cases l.injective h),Ip _ f.injective,Q1 λ a ha b hb h=>a4 (by simp at ha;omega) (by simp at hb;omega) (g h).2.2,card_range]
  have:=(a8 i).2;omega
 have a5 p:#(pV p)=r:=by rw[Ip _ λ _ _ h=>(g h).2.1];simp
 have ad i j (h:i≠j):#(z i∩z j)<=1:=(AP (t:=(E i∩E j).image f) λ x hx=>by
   simp only[z,Z4,Y9,Z9] at hx ⊢;rcases hx with ⟨⟨v,hv,rfl⟩ | ⟨_,_,rfl⟩,⟨w,hw,h'⟩ | ⟨_,_,h'⟩⟩
   . exact⟨v,⟨hv,f.injective h' ▸ hw⟩,rfl⟩
   . cases l.injective h'
   . cases l.injective h'
   . exact (h (g h').1.symm).elim).trans (Yt.trans (ae i j h))
 have a6 i p:#(z i∩pV p)<=1:=(AP (t:={pt p.1 ⟨0,by omega⟩ p.2.2}) λ x hx=>by
   simp only[z,pV,Z4,Y9,Z9,Z2] at hx ⊢;rcases hx with ⟨⟨_,_,h1⟩ | ⟨_,_,h1⟩,_,_,rfl⟩;· cases l.injective h1
   . obtain⟨_,ha,_⟩:=g h1;subst ha;simp).trans (by simp)
 have aa:∀ a2 a1:Fin m × Fin (D-1) × ZMod q,a2≠a1->#(pV a2∩pV a1)<=1:=by
  rintro⟨i,t,b⟩ ⟨i',t',b'⟩ a0;rw[card_le_one];intro x h1 y h2;simp only[pV,Z4,Z9,Z0,Yc] at h1 h2;obtain⟨⟨a,rfl⟩,a',h1⟩:=h1;obtain⟨⟨c,rfl⟩,c',h2⟩:=h2;obtain⟨rfl,rfl,z1⟩:=g h1;obtain⟨_,rfl,z2⟩:=g h2
  by_cases ht : t=t'
  . subst ht;exact Zc (by rw[(add_left_cancel z1).symm]) a0
  .
    have af:((t'.val:ZMod q)-t.val)≠0:=λ h0=>ht (Ja (a4 (by omega) (by omega) (sub_eq_zero.1 h0)).symm)
    rw[Ja (a4 (by omega) (by omega) (sub_eq_zero.1 ((mul_eq_zero.1 (show ((t'.val:ZMod q)-t.val)*((a'.val:ZMod q)-c'.val)=0 by linear_combination z1-z2)).resolve_left af)))]
 have a0 {s t:O (Fin k)} (ht:#t=r) (h:#(s∩t)<=1):s≠t:=λ e=>by rw[e,inter_self,ht] at h;omega
 have aj:Injective z:=λ i j h=>by_contra λ h'=>a0 (ac j) (ad i j h') h;have ai:Injective pV:=λ p q h=>by_contra λ h'=>a0 (a5 q) (aa p q h') h;let eL:=I.image z;let eP:=I.image pV;let o:=eL∪eP;have a9:∀ e∈o,#e=r:=λ e he=>by rcases BC.1 he with h | h <;> obtain⟨_,_,rfl⟩:=CH.1 h;exact ac _;exact a5 _
 let H:Af k:=⟨o,λ e he=>by rw[a9 e he];omega,λ ao h1 an h2 a3=>by
  rcases BC.1 h1 with h1 | h1 <;> rcases BC.1 h2 with h2 | h2 <;> obtain⟨_,_,rfl⟩:=CH.1 h1 <;> obtain⟨_,_,rfl⟩:=CH.1 h2
  . exact ad _ _ λ h=>a3 (by rw[h])
  . exact a6 _ _
  . rw[Wj];exact a6 _ _
  . exact aa _ _ λ h=>a3 (by rw[h])⟩
 let d:Fin m ↪ O (Fin k):=⟨z,aj⟩;have ab p v:f v∉pV p:=λ h=>by obtain⟨_,_,h⟩:=CH.1 h;cases l.injective h
 have n i v:f v∈z i↔v∈E i:=by simp only[z,Y9,Z9,f.injective.eq_iff,exists_eq_right];exact⟨λ h=>h.elim id λ⟨_,_,h⟩=>(by cases l.injective h),Or.inl⟩
 have ak:F eL eP:=Za.2 λ _ h1 h2=>by obtain⟨i,_,rfl⟩:=CH.1 h1;obtain⟨p,_,h⟩:=CH.1 h2;exact a0 (a5 p) (a6 i p) h.symm
 refine⟨k,f,H,d,by omega,by have:=W7 (m*r) a7;dsimp [k];linarith,a9,λ i=>Zg _ (Y4 _ (AV i)),n,?_,?_,?_⟩
 .
   intro e he;refine⟨λ⟨v,hv⟩=>?_,λ⟨i,hi⟩=>let ⟨v,hv⟩:=Zv.1 (by have:=(a8 i).1;omega);⟨v,hi ▸ (n i v).2 hv⟩⟩
   rcases BC.1 he with h | h <;> obtain⟨x,_,rfl⟩:=CH.1 h;exact⟨x,rfl⟩;exact Zc hv (ab x v)
 .
   intro v
   rw[show H.deg (f v)=#((I.filter (v∈E ·)).image d) from Z8 card (by
    ext e;dsimp [Af.m3,H];simp only[o,eL,eP,Y,Y9,Z9,Z0,Yc]
    exact⟨by rintro⟨⟨i,rfl⟩|⟨p,rfl⟩,hm⟩;exact⟨i,(n i v).1 hm,rfl⟩;exact Zc hm (ab p v),
     by rintro⟨i,hi,rfl⟩;exact⟨Or.inl ⟨i,rfl⟩,(n i v).2 hi⟩⟩),Ip _ d.injective]
 .
   intro u hu
   obtain⟨i,a,y,rfl⟩:∃ i a y,u=pt i a y:=by
    rcases h:l.symm u with v | ⟨i,a,y⟩
    . exact Zc (l.symm_apply_eq.1 h).symm (hu v)
    . exact⟨i,a,y,l.symm_apply_eq.1 h⟩
   set P0:=pt i a y
   have ap:#(eL.filter (P0∈·))<=1:=(AP (t:={z i}) λ e he=>by
     obtain⟨ah,hm⟩:=A0.1 he;obtain⟨j,_,rfl⟩:=CH.1 ah;simp only[z,Y9,Z9,Z2] at hm ⊢;rcases hm with ⟨_,_,hx⟩ | ⟨_,_,hx⟩
     . cases l.injective hx
     . rw[(g hx).1]).trans (by simp)
   have am:#(eP.filter (P0∈·))=D-1:=by
    rw[show eP.filter (P0∈·)=(I:O (Fin (D-1))).image λ t=>pV (i,t,y-(t.val:ZMod q)*a.val) by
      ext e;simp only[eP,Y,Z9,Z0,Yc,Prod.exists]
      refine⟨by rintro⟨⟨j,t,b,rfl⟩,hm⟩;simp only[pV,Z9,Z0,Yc] at hm;obtain⟨a',h⟩:=hm;obtain⟨rfl,rfl,hb⟩:=g h;exact⟨t,by rw[eq_sub_of_add_eq' hb]⟩,
       by rintro⟨t,rfl⟩;exact⟨⟨i,t,_,rfl⟩,CH.2 ⟨a,AV _,by simp[P0]⟩⟩⟩,
     Ip _ λ _ _ h=>(Prod.mk.inj (Prod.mk.inj (ai h)).2).1,Y2,Zt]
   have:H.deg P0=#(eL.filter (P0∈·))+#(eP.filter (P0∈·)):=by change #(o.filter (P0∈·))=_;rw[filter_union,Zj (ak.mono (Zh _ _) (Zh _ _))]
   omega
set_option maxHeartbeats 1600000 in
lemma Lf{N r M:ℕ}(hr:2<=r){H:Af N}{V:O (Fin N)}(e:Fin M->O (Fin N))(eH:∀ i,e i∈H.edges)(eV:∀ i,e i⊆V)(ec:∀ i,#(e i)=r)(ei:Injective e){D o δ cs:J}(hD:16<=D)(bu:0<=o)(aa:o<=1/10)(x:0 < δ)(bv:δ<=1/(100*(r:J)^2))(an:0 < cs)(b4:cs<=1/2)(dg:∀ v∈V,(1-o)*D<=#(I.filter (v∈e ·))/\(#(I.filter (v∈e ·)):J)<=(1+o)*D)(f9:O (O (Fin N)))(ci:∀ S∈f9,S⊆V)(ch:∀ S∈f9,cs*D<=#S)(bz:(6*(#V:J)+4*#f9)*Z6 (-(δ^3*cs/(12*r))*Y3 (Y3 D)) < 1) :∃ M₁⊆I.image e,Aq M₁/\(∀ S∈f9,|(#(S\A5 M₁):J)-Z6 (-δ)*#S|<=(o*δ+40*(r:J)^2*δ^2)*#S)/\(∀ v∈V\A5 M₁,
    |(#(((I.image e).filter (·⊆V\A5 M₁)).filter (v∈·)):J)-Z6 (-((r:J)-1)*δ)*D|<=
     ((1+2*r*δ)*o+120*(r:J)^3*δ^2)*Z6 (-((r:J)-1)*δ)*D):=by
 set R:J:=(r:J);set p:=δ/D;set K:=Y3 (Y3 D);set c0:=δ^3*cs/(12*R);set eS:=o*δ+40*R^2*δ^2;set eD:=(1+2*R*δ)*o+120*R^3*δ^2;set E1:=Z6 (-(R-1)*δ);have D0:0 < D:=by linarith only[hD]
 have r2:(2:J)<=R:=by dsimp [R];exact_mod_cast hr
 have r0:0 < R:=by linarith only[r2]
 have b5:R*δ<=1/200:=by nlinarith only[(Zr (by positivity : 0 < 100*R^2)).1 bv,r2,x]
 have ab:δ<=1/400:=by nlinarith only[b5,r2,x]
 have p0:0<=p:=Qj x.le D0.le;have p1:p<=1:=(Jy D0).2 (by linarith only[ab,hD])
 have pD:D*p=δ:=by dsimp [p];field_simp [D0.ne']
 have K0:0 < K:=Q2.2 (Q2.2 D0);have K4:K^4=D:=Ln D0.le;have K2:2<=K:=by by_contra h;push Not at h;have : K^2 < 4:=(by nlinarith only[h,K0]);nlinarith only[this,K4,hD]
 have br:K^2<=D:=(pow_le_pow_right₀ (by linarith only[K2]) (by norm_num : 2<=4)).trans_eq K4
 have KD:K<=D:=(by nlinarith only[K2] : K<=K^2).trans br
 have ck:0 < c0:=by positivity
 let P:=AL M (λ _=>p) (λ _=>p0) (λ _=>p1);let dX v (l:Fin M->Bool):J:=∑ i,Aw (v∈e i)*Aw (l i);let M1 (l:Fin M->Bool):=(I.filter λ i=>l i=true/\∀ j,j≠i->l j=true->F (e i) (e j)).image e;let z l:=A5 (M1 l);let L S (l:Fin M->Bool):J:=∑ i,(#(e i∩S):J)*Aw (l i);let Gd l:=∀ u∈V,dX u l<=K;let E:=I.image e;let Hv v:=E.filter (v∈·);let Nv v:=(Hv v).biUnion (·.erase v);let B1 v l:=K < dX v l;let B2 S l:=Gd l/\(eS*#S < |(#(S\z l):J)-Z6 (-δ)*#S|\/3*δ*#S < L S l);let B3 v l:=Gd l/\L (Nv v) l<=3*δ*#(Nv v)/\v∉z l/\eD*E1*D < |(#((E.filter (·⊆V\z l)).filter (v∈·)):J)-E1*D|/\|(#(Nv v\z l):J)-Z6 (-δ)*#(Nv v)|<=eS*#(Nv v)
 have bq {t M0 μ D0':J} (hM:0 < M0) (a1:0<=μ) (ht:0 < t) (hD':2*M0*(μ+t/3)<=D0') (hsq:c0*K*D0'<=t^2) :Z6 (-t^2/(2*M0*(μ+t/3)))<=Z6 (-c0*K):=by
  apply Wp.2;rw[neg_div,neg_mul,neg_le_neg_iff,Zr (Wv (Wv (by norm_num) hM) (by linarith only[a1,ht]))]
  exact (Cy hD' (Wv ck K0).le).trans hsq
 have bn {A:O (Fin N)} (hA:A⊆V) {l} (hG:Gd l):∑ i,Aw (e i∩A).Nonempty*Aw (l i)<=#A*K:=(Lo e A _ λ _=>Db _).trans (CI λ u hu=>hG u (hA hu))
 have hDg' {A:O (Fin N)} (hA:A⊆V):∑ i,Aw (e i∩A).Nonempty<=#A*((1+o)*D):=by have h:=Lo e A (λ _=>1) λ _=>zero_le_one;simp only[mul_one] at h;exact h.trans (CI λ u hu=>by rw[FK];exact (dg u (hA hu)).2)
 have bw v (hv:v∈V):P.prob (B1 v)<=Z6 (-c0*K):=by
  let c i:=Aw (v∈e i);have ap:∑ i,c i*p=(#(I.filter (v∈e ·)):J)*p:=(by rw[<- Jh,FK]);have a1:∑ i,c i*p<=1/2:=by rw[ap];nlinarith only[(B6 (dg v hv).2 p0).trans_eq (by rw[W8,pD]),aa,ab,x]
  let t:=K-∑ i,c i*p;have ht : K/2<=t:=(by dsimp [t];linarith only[a1,K2]);have af:=CL (λ _=>p0) (λ _=>p1) (c:=c) (λ _=>Db _) zero_lt_one (λ _=>LZ _) (by linarith only[ht,K2] : 0 < t)
  refine (P.mu λ l h=>by dsimp [B1,t,c,dX,Aw] at h ⊢;linarith only[h]).trans (af.trans ?_)
  refine bq zero_lt_one (by rw[ap];positivity) (by linarith only[ht,K2]) (D0':=2*K) (by dsimp [t];linarith only[a1,K2]) ?_
  have az:c0<=1/8:=by dsimp [c0];rw[Ze (by positivity)];nlinarith only[pow_le_one₀ (n:=3) x.le (by linarith only[ab] : δ<=1),an,b4,r2,x]
  nlinarith only[B6 az (by positivity : 0<=K*(2*K)),ht,K2]
 have b6 S (hSV:S⊆V) (hSz:cs*D<=#S):P.prob (B2 S)<=4*Z6 (-c0*K):=by
  have ad:(0:J) < #S:=Ya (by positivity) hSz
  let c i:J:=#(e i∩S);let W i j:=Aw ((e i∩e j).Nonempty/\(e i∩S).Nonempty);let Q (l:Fin M->Bool):=∑ i,∑ j,if i≠j then W i j*Aw (l i)*Aw (l j) else 0
  have ar l:(#S:J)-L S l<=#(S\z l)/\(#(S\z l):J)<=#S-L S l+R*Q l:=by
   let X:=I.filter (l ·=true);let ae i:=∀ j,j≠i->l j=true->F (e i) (e j);let Gd':=X.filter ae;let B:=X.filter (¬ ae ·)
   have bi:(#(S∩z l):J)=∑ i∈Gd',c i:=by
    have hd:Set.PairwiseDisjoint (Gd':Set (Fin M)) (e ·∩S):=λ i hi j hj a4=>
     ((A0.1 hi).2 j a4.symm (A0.1 (A0.1 hj).1).2).mono Zq Zq
    rw[show S∩z l=Gd'.biUnion (e ·∩S) by
      ext v;simp only[z,A5,M1,Gd',X,ae,Z4,Zk,Z9,Y,Z0,Yc]
      exact⟨λ⟨hS,_,⟨i,hi,rfl⟩,hvi⟩=>⟨i,hi,hvi,hS⟩,λ⟨i,hi,hvi,hS⟩=>⟨hS,e i,⟨i,hi,rfl⟩,hvi⟩⟩,Wr hd];push_cast;rfl
   have ba:(#(S\z l):J)+#(S∩z l)=#S:=by exact_mod_cast Y1 S (z l)
   have hL:L S l=(∑ i∈Gd',c i)+∑ i∈B,c i:=by rw[show L S l=∑ i∈X,c i by simp only[L,c,X,Aw,mul_ite,mul_one,mul_zero,<- Wu],<- sum_filter_add_sum_filter_not X ae]
   have aw i j : 0<=(if i≠j then W i j*Aw (l i)*Aw (l j) else 0):=by split_ifs;exact CQ (CQ (Db _) (Db _)) (Db _);exact le_rfl
   have bt:∑ i∈B,c i<=R*Q l:=by
    dsimp [Q];rw[Yz];refine (DB λ i hi=>?_).trans (sum_le_univ_sum_of_nonneg λ i=>CQ r0.le (Jn λ j _=>aw i j))
    by_cases ac : (e i∩S).Nonempty
    .
      have ah:=(A0.1 hi).2;dsimp [ae] at ah;push Not at ah;obtain⟨j,a4,a5,c3⟩:=ah
      have c7 : (1 : J)<=∑ j,if i≠j then W i j*Aw (l i)*Aw (l j) else 0:=by refine We ?_ (single_le_sum (λ j _=>aw i j) (AV j));simp only[W,Aw,a4.symm,(A0.1 (A0.1 hi).1).2,a5,Zy.1 c3,ac,ne_eq,not_false_eq_true,and_self,↓reduceIte,mul_one];exact le_rfl
      have hc:c i<=R:=(by dsimp [c,R];exact_mod_cast (AP Zq).trans_eq (ec i));nlinarith only[c7,hc,r0]
    . dsimp [c];rw[not_nonempty_iff_eq_empty.1 ac,Jv,Qv];exact CQ r0.le (Jn λ j _=>aw i j)
   exact⟨by linarith only[bi,ba,hL,(Jn λ _ _=>DX : 0<=∑ i∈B,c i)],by linarith only[bi,ba,hL,bt]⟩
  have a1:(1-o)*δ*#S<=∑ i,c i*p/\∑ i,c i*p<=(1+o)*δ*#S:=by
   have hc:∑ i,(#(e i∩S):J)=∑ v∈S,(#(I.filter (v∈e ·)):J):=by exact_mod_cast (Zb rfl λ i _=>by rw[Wj,<- filter_mem_eq_inter]).trans (by convert Di I S λ i v=>v∈e i)
   dsimp only[c];rw[<- Jh,hc];exact⟨Eq.trans_le (by rw[<- pD];ring) (B6 (BE λ v hv=>(dg v (hSV hv)).1) p0),(B6 (CI λ v hv=>(dg v (hSV hv)).2) p0).trans_eq (by rw[<- pD];ring)⟩
  have hL0':(1+o)*δ*#S+δ^2*#S<=3*δ*#S:=by nlinarith only[aa,ab,CQ x.le ad.le]
  let a9 l:=δ^2*#S<=|L S l-∑ i,c i*p|
  have bs:P.prob a9<=2*Z6 (-c0*K):=by
   let t:=δ^2*#S;have af:=DR (λ _=>p0) (λ _=>p1) (c:=c) (λ _=>DX) r0
    (λ i=>by dsimp [c,R];exact_mod_cast (AP Zq).trans_eq (ec i)) (by positivity : 0 < t)
   refine (P.mu λ _ h=>h).trans (af.trans (Cy ?_ (by norm_num)))
   refine bq r0 (Jn λ _ _=>CQ DX p0) (by positivity) (D0':=6*R*δ*#S)
    (by dsimp [t];nlinarith only[a1.2,hL0',CQ (Yd δ) ad.le,r0]) ?_
   have ak:c0*K*(6*R*δ*#S)=(1/2)*δ^4*(cs*K)*#S:=(by dsimp [c0];field_simp [r0.ne'];ring);nlinarith only[ak,(Cy KD an.le).trans hSz,show t^2=δ^4*(#S:J)^2 by dsimp [t];ring,Jp x.le 4,ad]
  let G l:=Gd l/\L S l<=3*δ*#S;let Wb:=R*K;let Bb:=4*R*δ^2*#S
  have hQ:P.prob (λ l=>G l/\4*Bb<=Q l)<=2*Z6 (-c0*K):=by
   refine (KM p0 p1 W (λ _ _=>Db _) Wb Bb (Wv r0 K0) (by positivity) G
    (λ l hG j=>(DB λ i _=>B6 (show W i j<=Aw (e i∩e j).Nonempty by dsimp [W,Aw];split_ifs with h1 h2;exact le_rfl;exact (h2 h1.1).elim;exact zero_le_one;exact le_rfl) (Db _)).trans
     (by simpa[Wb,R,ec j] using bn (eV j) hG.1)) λ l hG=>?_).trans (Cy (Wp.2 ?_) (by norm_num))
   .
     have hi i:p*∑ j,W i j<=R*(1+o)*δ*c i:=by
      have b2:∑ j,W i j<=c i*(R*((1+o)*D)):=by
       by_cases ac : (e i∩S).Nonempty
       . exact (by simp only[W,ac,and_true];simpa only[Wj (e i),ec i,R] using hDg' (eV i) :∑ j,W i j<=R*((1+o)*D)).trans (by simpa using B6 (by dsimp [c];exact_mod_cast Zv.2 ac : (1 : J)<=c i) (by positivity))
       . rw[sum_eq_zero λ j _=>by dsimp [W,Aw];exact if_neg λ h=>ac h.2];positivity
      exact (Cy b2 p0).trans_eq (by rw[<- pD];ring)
     exact ((DB λ i _=>B6 (hi i) (Db _)).trans_eq (by dsimp [L,c];rw[Yz];exact D5 λ _ _=>by ring)).trans
      ((Cy (c:=R*(1+o)*δ) hG.2 (by positivity)).trans (by rw[show R*(1+o)*δ*(3*δ*#S)=3*(1+o)*(R*δ^2*#S) by ring];dsimp [Bb];nlinarith only[aa,show 0<=R*δ^2*#S by positivity]))
   .
     rw[neg_div,neg_mul,neg_le_neg_iff,Zr (by positivity : 0 < 4*Wb)]
     have cl:cs*K^2<=#S:=(Cy br an.le).trans hSz;exact (show c0*K*(4*Wb)=(δ/3)*(cs*K^2)*δ^2 by dsimp [c0,Wb];field_simp [r0.ne'];ring).trans_le
      ((by gcongr;linarith only[ab,r2] : _<=(4*R)*#S*δ^2).trans_eq (by dsimp [Bb];ring))
  have hu:=GB P (A:=a9) (B:=λ l=>G l/\4*Bb<=Q l) (E:=B2 S) λ l ⟨hGd,hbad⟩=>by
   by_cases hL : a9 l;· exact Or.inl hL
   right;dsimp [a9] at hL;push Not at hL;rw[abs_lt] at hL;have a8:L S l<=3*δ*#S:=by linarith only[hL.2,a1.2,hL0']
   refine⟨⟨hGd,a8⟩,by_contra λ b0=>?_⟩;push Not at b0;rcases hbad with c8 | hLb
   .
     have bf:=Yb.1 (HP x.le);have cj:R*Q l<=16*R^2*δ^2*#S:=by dsimp [Bb] at b0;nlinarith only[b0,r0]
     have bp:2*(δ^2*#S)+16*R^2*δ^2*#S<=40*R^2*δ^2*#S:=by nlinarith only[show (4 : J)<=R^2 by nlinarith only[r2],CQ (Yd δ) ad.le]
     have b3:|(#(S\z l):J)-Z6 (-δ)*#S|<=eS*#S:=by
      dsimp [eS];exact Yb.2 ⟨by linarith only[(ar l).1,hL.2,a1.2,B6 bf.2 ad.le,bp,show 0<=16*R^2*δ^2*#S by positivity],
       by linarith only[(ar l).2,hL.1,a1.1,B6 bf.1 ad.le,cj,bp]⟩
     linarith only[c8,b3]
   . linarith only[hLb,a8]
  linarith only[hu,bs,hQ]
 have au v (hv:v∈V):Nv v⊆V/\cs*D<=#(Nv v)/\P.prob (B3 v)<=Z6 (-c0*K):=by
  let s:=Hv v;let y:=Nv v;have bj:y⊆V:=λ u hu=>by obtain⟨f,q,a3⟩:=BN.1 hu;obtain⟨i,_,rfl⟩:=CH.1 (A0.1 q).1;exact eV i (mem_of_mem_erase a3)
  have bm f (q:f∈s):f∈H.edges:=(by obtain⟨i,_,rfl⟩:=CH.1 (A0.1 q).1;exact eH i);have ax:Set.PairwiseDisjoint (s:Set (O (Fin N))) (·.erase v):=(H.m8 v).subset λ f q=>A0.2 ⟨bm f q,(A0.1 q).2⟩
  have ay f (q:f∈s):#(f.erase v)=r-1:=(by obtain⟨c5,a2⟩:=A0.1 q;obtain⟨i,_,rfl⟩:=CH.1 c5;rw[Zm a2,ec i]);have b1:#y=(r-1)*#s:=by rw[show y=s.biUnion (·.erase v) from rfl,Wr ax,Zb rfl ay,Ys,smul_eq_mul,Y8]
  have ag:(1-o)*D<=#s/\(#s:J)<=(1+o)*D:=by
   have:s=(I.filter (v∈e ·)).image e:=by ext f;simp only[s,Hv,E,Y,Z9,Z0,Yc];exact⟨λ⟨⟨a,ha⟩,a2⟩=>⟨a,ha ▸ a2,ha⟩,λ⟨a,a2,ha⟩=>⟨⟨a,ha⟩,ha ▸ a2⟩⟩
   rw[this,Ip _ ei];exact dg v hv
  have ca:cs*D<=#y:=by rw[b1,Ji];nlinarith only[(by exact_mod_cast (by omega : 1<=r-1) : (1 : J)<=((r-1 : ℕ) : J)),ag.1,aa,b4,D0]
  refine⟨bj,ca,?_⟩;let w i (f:O (Fin N)):=(e i∩f.erase v).Nonempty;let Av i j:J:=#(s.filter λ f=>w i f/\w j f)
  have aq i:#(s.filter (w i))<=#(e i∩y):=by
   rw[show e i∩y=s.biUnion λ f=>e i∩f.erase v by ext u;simp only[y,Nv,Z4,Zk];exact⟨λ⟨a,f,q,b⟩=>⟨f,q,a,b⟩,λ⟨f,q,a,b⟩=>⟨a,f,q,b⟩⟩,Wr λ _ h1 _ h2 a4=>(ax h1 h2 a4).mono Y5 Y5]
   exact (by simp : #(s.filter (w i))=∑ _f∈s.filter (w i),1).trans_le
    ((DB λ _ q=>Zv.2 (A0.1 q).2).trans (sum_le_sum_of_subset (Zh _ _)))
  have bo i j:Av i j=∑ f∈s.filter (w j),Aw (w i f):=(by rw[FK,filter_filter];exact Z8 Nat.cast (Z8 card (Qw λ _ _=>and_comm)));have bg f (q:f∈s):f.erase v⊆V:=λ u hu=>bj (BN.2 ⟨f,q,hu⟩)
  have av:((r-1:ℕ):J)<=R:=(by dsimp [R];exact_mod_cast Nat.sub_le r 1);let G l:=Gd l/\L y l<=3*δ*#y;let Wd:=R^2*K;let Bd:=12*R^2*δ^2*D
  have c2:P.prob (λ l=>G l/\2*Bd<=Ck Av l)<=Z6 (-c0*K):=by
   refine (Io p0 p1 Av (λ _ _=>DX) Wd Bd (by positivity) (by positivity) G (λ l hG j=>?_) (λ l hG=>?_)).trans (Wp.2 ?_)
   .
     rw[show ∑ i,Av i j*Aw (l i)=∑ f∈s.filter (w j),∑ i,Aw (w i f)*Aw (l i) by simp_rw [bo,Jh];rw[J4]]
     have h3:=CI λ f (q:f∈s.filter (w j))=>(bn (bg f (A0.1 q).1) hG.1).trans (by rw[ay f (A0.1 q).1])
     have b2:(#(s.filter (w j)):J)<=R:=(by dsimp [R];exact_mod_cast (aq j).trans ((AP Zq).trans_eq (ec j)));exact h3.trans (by dsimp [Wd];rw[sq,W8];exact Wi b2 (B6 av K0.le) (by positivity) r0.le)
   .
     have h2 i:p*∑ j,Av i j<=R*(1+o)*δ*#(e i∩y):=by
      have hA:∑ j,Av i j<=(#(e i∩y):J)*(R*((1+o)*D)):=by
       rw[show ∑ j,Av i j=∑ f∈s.filter (w i),∑ j,Aw (w j f) by simp_rw [show ∀ j,Av i j=Av j i from λ j=>Z8 Nat.cast (Z8 card (Qw λ _ _=>and_comm)),bo];rw[J4]]
       exact (CI (c:=R*((1+o)*D)) λ f q=>(hDg' (bg f (A0.1 q).1)).trans
        (by rw[ay f (A0.1 q).1];exact B6 av (by positivity))).trans (by gcongr;exact_mod_cast aq i)
      exact (Cy hA p0).trans_eq (by rw[<- pD];ring)
     have cb:(#y:J)<=R*((1+o)*D):=(by rw[b1,Ji];exact Wi av ag.2 DX r0.le);exact ((DB λ i _=>B6 (h2 i) (Db _)).trans_eq (by dsimp [L];rw[Yz];exact D5 λ _ _=>by ring)).trans
      ((Cy (c:=R*(1+o)*δ) (hG.2.trans (Cy cb (by positivity))) (by positivity)).trans
       (by rw[show R*(1+o)*δ*(3*δ*(R*((1+o)*D)))=3*(1+o)^2*(R^2*δ^2*D) by ring];dsimp [Bd];nlinarith only[show (1+o)^2<=4 by nlinarith only[bu,aa],show 0<=R^2*δ^2*D by positivity]))
   .
     rw[neg_div,show Bd/(4*Wd)=3*δ^2*K^3 by dsimp [Bd,Wd];rw[<- K4];field_simp [r0.ne',K0.ne'];ring]
     have az:c0<=δ^2:=by dsimp [c0];rw[Ze (by positivity)];nlinarith only[show δ*cs<=1 by nlinarith only[ab,b4,x,an],r2,Yd δ]
     nlinarith only[az,show K<=3*K^3 by nlinarith only[K2,show (4 : J)<=K^2 by nlinarith only[K2]],Yd δ,K0]
  refine (P.mu (E₂:=λ l=>G l/\2*Bd<=Ck Av l) λ l ⟨hG,a8,hvo,hbD,hgN⟩=>⟨⟨hG,a8⟩,?_⟩).trans c2;by_contra hQ;push Not at hQ;set a0:=z l;set d':=(#((E.filter (·⊆V\a0)).filter (v∈·)):J);set d:=(#s:J)
  have hd:d-(#y-(#(y\a0):J))<=d'/\d'<=d-(#y-(#(y\a0):J))+Ck Av l:=by
   let k (f:O (Fin N)):=#(f.erase v∩a0)
   have c6:d'=∑ f∈s,Aw (k f=0):=by rw[FK];dsimp [d'];congr 2;ext f;simp only[s,Hv,k,Y,Jf,Zx,Z4,Yh,not_and];refine⟨λ⟨⟨hE,hS⟩,a2⟩=>⟨⟨hE,a2⟩,λ u ⟨_,a3⟩=>(Y0.1 (hS a3)).2⟩,λ⟨⟨hE,a2⟩,hk0⟩=>⟨⟨hE,λ u a3=>Y0.2 ⟨by obtain⟨i,_,rfl⟩:=CH.1 hE;exact eV i a3,λ aj=>if huv : u=v then hvo (huv ▸ aj) else hk0 u ⟨huv,a3⟩ aj⟩⟩,a2⟩⟩
   have c1:∑ f∈s,(k f:J)=#y-(#(y\a0):J):=by
    have hn:∑ f∈s,k f=#(y∩a0):=by rw[show y∩a0=s.biUnion λ f=>f.erase v∩a0 by ext u;simp only[y,Nv,Z4,Zk];exact⟨λ⟨⟨f,q,a⟩,b⟩=>⟨f,q,a,b⟩,λ⟨f,q,a,b⟩=>⟨⟨f,q,a⟩,b⟩⟩,Wr λ _ h1 _ h2 a4=>(ax h1 h2 a4).mono Zq Zq]
    have hs:(#(y\a0):J)+#(y∩a0)=#y:=(by exact_mod_cast Y1 y a0);linarith only[hs,show ∑ f∈s,(k f:J)=#(y∩a0) by exact_mod_cast hn]
   have c4 f (q:f∈s):k f<=#(I.filter λ i=>l i=true/\w i f):=by
    let T:=I.filter λ i=>l i=true/\w i f/\e i≠f
    exact (((AP (t:=T.biUnion λ i=>e i∩f.erase v) λ u hu=>by
     obtain⟨a3,aj⟩:=AX.1 hu;obtain⟨g,be,b8⟩:=BN.1 aj;obtain⟨i,hi,rfl⟩:=CH.1 be
     exact BN.2 ⟨i,A0.2 ⟨AV _,(A0.1 hi).2.1,⟨u,AX.2 ⟨b8,a3⟩⟩,λ h=>hvo (BN.2 ⟨e i,be,h ▸ (A0.1 q).2⟩)⟩,AX.2 ⟨b8,a3⟩⟩).trans W6).trans
     ((DB λ i hi=>(AP (inter_subset_inter Subset.rfl (Je _ _))).trans
      (H.linear _ (eH i) _ (bm f q) (A0.1 hi).2.2.2)).trans_eq (by simp : ∑ _∈T,1=#T))).trans
     (AP λ i hi=>by simp only[T,Y,Z0,Yc] at hi ⊢;exact⟨hi.1,hi.2.1⟩)
   have hm {a b:ℕ} (h:a<=b):(a:J)*(a-1)/2<=b*(b-1)/2:=by
    have:(a:J)<=b:=(by exact_mod_cast h);rcases a with _ | a
    . rcases b with _ | b <;> [simp;(simp;positivity)]
    . push_cast at this ⊢;nlinarith only[this]
   have af:∑ f∈s,(k f:J)*(k f-1)/2<=Ck Av l:=(DB λ f q=>(hm (c4 f q)).trans_eq (LY _)).trans_eq <| by
     rw[J4];refine D5 λ j _=>?_;rw[J4]
     by_cases a5 : l j=true
     .
       simp only[a5,↓reduceIte];exact D5 λ i _=>by
        by_cases ao : l i=true
        . simp only[ao,a5,Av,w,Aw,Y,Z0,Yc,↓reduceIte,mul_one,Qg]
        . simp only[ao,Bool.false_eq_true,Aw,Y,Z0,Yc,false_and,↓reduceIte,mul_zero,sum_const_zero]
     . simp only[a5,Bool.false_eq_true,Aw,Y,Z0,Yc,false_and,and_false,↓reduceIte,sum_const_zero]
   have bc:=DB λ f (_:f∈s)=>(by cases k f <;> simp[Aw] : (1 : J)-k f<=Aw (k f=0))
   have bd:=DB λ f (_:f∈s)=>(by rcases k f with _ | _ | m <;> simp[Aw];nlinarith only[DX (a:=m)]:Aw (k f=0)<=1-k f+(k f:J)*(k f-1)/2)
   rw[c6];simp only[Yg,Jo,Ys,Jk,mul_one,c1] at bc bd;exact⟨by linarith only[bc],by linarith only[bd,af]⟩
  have bk:(#y:J)=(R-1)*d:=by rw[b1,Ji,Yf (by omega : 1<=r),Wh]
  have bl:=Yb.1 hgN;have a7:=Yb.1 (HP x.le);have a6:=Yb.1 (HP (CQ (by linarith only[r2] : (0 : J)<=R-1) x.le))
  rw[show -((R-1)*δ)=-(R-1)*δ by ring] at a6
  have bh:=Yb.1 (show |1-(R-1)*(1-Z6 (-δ))-E1|<=R^2*δ^2 by dsimp [E1];exact Yb.2 ⟨by nlinarith only[a7.1,a7.2,a6.1,a6.2,r2,x],by nlinarith only[a7.1,a7.2,a6.1,a6.2,r2,x]⟩)
  have am:(9/10:J)<=E1:=(by dsimp [E1];linarith only[add_one_le_exp (-(R-1)*δ),b5,x]);have ai:d<=(11/10:J)*D:=by nlinarith only[ag.2,aa,D0]
  have c9:(R-1)*d<=R*((11/10:J)*D):=Wi (by linarith only) ai DX r0.le
  have b9:eS*#y+R^2*δ^2*d+2*Bd<=(2*R*δ*o+120*R^3*δ^2)*E1*D:=by
   rw[bk];dsimp [eS,Bd];have ha:(11/10:J)*R*o*δ*D<=2*R*δ*o*E1*D:=by nlinarith only[am,show 0<=R*o*δ*D by positivity]
   have h1':44*R^3+(11/10:J)*R^2+24*R^2<=120*R^3*E1:=by nlinarith only[show R^2<=R^3 by nlinarith only[r2],am,Jp r0.le 3]
   linarith only[Cy c9 (by positivity : 0<=o*δ+40*R^2*δ^2),Cy ai (by positivity : 0<=R^2*δ^2),ha,B6 h1' (show 0<=δ^2*D by positivity)]
  have ak:d-(#y-Z6 (-δ)*#y)=(1-(R-1)*(1-Z6 (-δ)))*d:=by rw[bk];ring
  have b3:|d'-E1*D|<=eD*E1*D:=by
   dsimp [eD];exact Yb.2 ⟨by linarith only[hd.1,bl.1,B6 bh.1 (DX (a:=#s)),Cy ag.1 (by linarith only[am]),b9,ak,show 0<=R^2*δ^2*d by positivity,show 0<=2*Bd by dsimp [Bd];positivity],
    by linarith only[hd.2,bl.2,B6 bh.2 (DX (a:=#s)),Cy ag.2 (by linarith only[am]),b9,hQ,ak]⟩
  linarith only[b3,hbD]
 let A1 l:=∃ v∈V,B1 v l;let A2 l:=∃ S∈f9,B2 S l;let A3 l:=∃ v∈V,B2 (Nv v) l;let A4 l:=∃ v∈V,B3 v l
 have cc:P.prob (λ l=>A1 l\/A2 l\/A3 l\/A4 l) < 1:=by linarith only[GB P (A:=A1) (B:=λ l=>A2 l\/A3 l\/A4 l) λ _ h=>h,GB P (A:=A2) (B:=λ l=>A3 l\/A4 l) λ _ h=>h,GB P (A:=A3) (B:=A4) λ _ h=>h,bz,(P.nc V B1).trans (CI λ v hv=>bw v hv),(P.nc f9 B2).trans (CI λ S hS=>b6 S (ci S hS) (ch S hS)),(P.nc V λ v=>B2 (Nv v)).trans (CI λ v hv=>b6 (Nv v) (au v hv).1 (au v hv).2.1),(P.nc V B3).trans (CI λ v hv=>(au v hv).2.2)]
 obtain⟨l,hg⟩:=P.exists_not_of_prob_lt_one cc;dsimp [A1,A2,A3,A4] at hg;push Not at hg;obtain⟨cg,cf,ce,cd⟩:=hg;have al:Gd l:=λ u hu=>not_lt.1 (cg u hu);refine⟨M1 l,λ f q=>by obtain⟨i,_,rfl⟩:=CH.1 q;exact Y4 _ (AV i),λ cn h1 cm h2 a4=>?_,λ S hS=>by have h:=cf S hS;dsimp [B2] at h;push Not at h;exact (h al).1,λ v hv=>?_⟩
 . obtain⟨i,hi,rfl⟩:=CH.1 h1;obtain⟨j,hj,rfl⟩:=CH.1 h2;exact (A0.1 hi).2.2 j (λ h=>a4 (by rw[h])) (A0.1 hj).2.1
 . obtain⟨b7,bx⟩:=Y0.1 hv;have hN:=ce v b7;dsimp [B2] at hN;push Not at hN;have h3:=cd v b7;dsimp [B3] at h3;push Not at h3;by_contra bb;push Not at bb;exact not_le_of_gt (h3 al (hN al).2 bx bb) (hN al).1
set_option maxHeartbeats 400000 in
lemma Gx{r:ℕ}(hr:2<=r){γ s:J}(l:0 < γ)(k:γ < 1)(d:0 < s)(n:s<=1) :∃(b:J) (_:0 < b) (b6:ℕ),∀(N D:ℕ),b6<=D->(N:J)<=(D:J)^10 ->∀(H:Af N),(∀ e∈H.edges,#e=r) ->(∀ v:Fin N,(1-b)*(D:J)<=(H.deg v:J)/\(H.deg v:J)<=(1+b)*(D:J)) ->∀(f9:O (O (Fin N))),(#f9:J)<=(D:J)^10 ->∃ M:O (O (Fin N)),M⊆H.edges/\Aq M/\∀ S∈f9,|((S\A5 M).card:J)-γ*(#S:J)|<=s*max (#S:J) (D:J):=by
 set R:=(r:J);have a7 : 2<=R:=(by dsimp [R];exact_mod_cast hr);have c2 : 0 < R:=by linarith only[a7]
 set L:=log (1/γ);have a9 : 0 < L:=log_pos ((one_lt_div l).2 k);have y : Z6 (-L)=γ:=by rw[Q8,exp_log (by positivity),one_div,inv_inv]
 set Eg:=Z6 (2*R*L);have az:0 < Eg:=Wm _;set w:=120*R^3;set Mb:=max 1 (max (100*R^2*L) (max (1000*Eg*w*L^2*(L+1)/s) (1000*R^2*L^2/s)));set T:=⌈Mb⌉₊;have ah:Mb<=T:=W1 Mb;simp only[Mb,Wx] at ah;obtain⟨ax,bk,bj,bi⟩:=ah;have a1 : (0 : J) < T:=by linarith only[ax]
 set δ:=L/T;have o : 0 < δ:=(by positivity);have ad : δ<=1/(100*R^2):=by rw[div_le_div_iff₀ a1 (by positivity)];linarith only[bk]
 set b:=s/(1000*Eg*(L+1));set j:=Eg*(b+w*L^2/T)
 have ac:j<=s/(500*(L+1)):=by
  have h2:w*L^2/T<=b:=by dsimp [b];rw[div_le_div_iff₀ a1 (by positivity)];linarith only[(Ze d).1 bj]
  exact (Cy (by linarith only[h2] : b+w*L^2/T<=2*b) az.le).trans_eq (by dsimp [b];field_simp [az.ne',(by linarith only[a9] : L+1≠0)];ring)
 have ao:j<=1/10:=ac.trans (by rw[Ze (by positivity)];nlinarith only[n,a9])
 set Df:=γ^(r-1);have bs : 0 < Df:=(by positivity);set cs:=γ*s/8;have ag : 0 < cs:=(by positivity);have b4 : cs<=1/2:=by dsimp [cs];nlinarith only[l,k,d,n]
 set c0:=δ^3*cs/(12*R);set a5:=(J0 44:J);set m:=c0^44*Df^11;have b5 : 0 < m:=by positivity
 set th:=max (16/Df) (10*a5/m+1);refine⟨b,by positivity,max 2 ⌈th⌉₊,λ N D b0 bl H bh b3 f9 bq=>?_⟩
 let g:=@A5 (Fin N) _;have a2:(0:J) < D:=by exact_mod_cast (Ya (by norm_num : 0 < 2) ((Yp _ _).trans b0))
 have ap:th<=D:=(W1 _).trans (J6.2 ((Yj _ _).trans b0));let Fb:=f9.filter λ S=>(s/4)*D<=#S;let c (t:ℕ):=Z6 (2*R*t*δ)*(b+t*(w*δ^2));have q:(T:J)*δ=L:=by dsimp [δ];field_simp [a1.ne']
 have ab t (ht:t<=T):c t<=j:=by
  have:(t:J)<=T:=(by exact_mod_cast ht);dsimp [c,j,Eg]
  rw[show 2*R*L=2*R*T*δ by rw[<- q];ring,show w*L^2/T=T*(w*δ^2) by dsimp [δ];field_simp [a1.ne']];gcongr
 set η:=2*(j*δ+40*R^2*δ^2);have bz : 0<=j:=by dsimp [j,w];positivity
 have a6:0<=η:=by dsimp [η];positivity
 have p:(T:J)*η<=s/4:=by
  have ha:j*L<=s/500:=(B6 ac a9.le).trans (by rw[div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith only[d,a9])
  have hb:40*R^2*L^2/T<=s/25:=by rw[div_le_div_iff₀ a1 (by norm_num)];linarith only[(Ze d).1 bi]
  linarith only[show (T:J)*η=2*(j*L+40*R^2*L^2/T) by dsimp [η,δ];field_simp [a1.ne'],ha,hb,d]
 have aa:η<=1/4:=by nlinarith only[p,ax,a6,n]
 have b9:Z6 (-2*η)<=1-η:=by have:=(Yb.1 (HP (by positivity : 0<=2*η))).2;rw[<- neg_mul] at this;nlinarith only[this,a6,aa]
 have bo:∀ t ≤ T,∃ M⊆H.edges,Aq M/\(∀ S∈Fb,Z6 (-(t:J)*(δ+2*η))*#S<=#(S\g M)/\(#(S\g M):J)<=Z6 (-(t:J)*(δ-η))*#S)/\(∀ v∈I\g M,let Et:=H.edges.filter (·⊆I\g M);let z:=Z6 (-t*(R-1)*δ)*D
    (1-c t)*z<=#(Et.filter (v∈·))/\(#(Et.filter (v∈·)):J)<=(1+c t)*z):=by
  intro t;induction t with
  | zero=>intro _;exact⟨∅,Jt _,by simp[Aq],λ S _=>by simp[g,A5],λ v _=>by simpa[g,A5,c,Af.deg,Af.m3] using b3 v⟩
  | succ t ih=>
   intro c1;obtain⟨M,am,an,a4,bm⟩:=ih (by omega)
   set Vt:=I\g M;set Ft:=Fb.image (·\g M);set z:=Z6 (-t*(R-1)*δ)*D;let t1:J:=((t+1:ℕ):J);have ak:(t:J)<=T:=by exact_mod_cast (by omega : t<=T)
   have hDg':Df*D<=z:=by
    have h1:Z6 (-(T*(R-1)*δ))=Df:=by rw[show -(T*(R-1)*δ)=((r-1 : ℕ) : J)*(-L) by rw[Yf (by omega : 1<=r),Wh,<- q];ring,exp_nat_mul,y]
    exact B6 (h1 ▸ Wp.2 (by linarith only[B6 ak (CQ (by linarith only[a7] : (0 : J)<=R-1) o.le)])) a2.le
   have br:z<=D:=(B6 (exp_le_one_iff.2 (by nlinarith only[CQ (DX (a:=t)) (CQ (by linarith only[a7] : (0 : J)<=R-1) o.le)])) a2.le).trans_eq (one_mul _)
   have bp:∀ S'∈Ft,cs*z<=#S':=λ S' al=>by
    obtain⟨S,hS,rfl⟩:=CH.1 al;have c6:(1/2:J)<=Z6 (-2*(t*η)):=by linarith only[add_one_le_exp (-2*((t:J)*η)),B6 ak a6,p,n]
    have c4:γ<=Z6 (-t*δ):=by rw[<- y];exact Wp.2 (by linarith only[B6 ak o.le,q])
    exact ((by have:=Cy br ag.le;dsimp [cs] at this ⊢;linarith only[this] : cs*z<=(1/2)*γ*((s/4)*D)).trans
     ((by gcongr;exact (A0.1 hS).2 : _<=Z6 (-2*(t*η))*Z6 (-t*δ)*#S).trans_eq (by rw[<- W5];congr 2;ring))).trans (a4 S hS).1
   let Et:=H.edges.filter (·⊆Vt);let eE:=Et.equivFin;let ed i:=(eE.symm i).1;have af:Injective ed:=λ _ _ h=>eE.symm.injective (Jb h);have ay:I.image ed=Et:=by ext e;simp only[Z9,Z0,Yc];exact⟨λ⟨i,h⟩=>h ▸ (eE.symm i).2,λ he=>⟨eE ⟨e,he⟩,by simp[ed]⟩⟩
   have b1:16<=z:=by linarith only[hDg',(Ze bs).1 ((Yp _ _).trans ap)]
   have bb:(6*(#Vt:J)+4*#Ft)*Z6 (-c0*Y3 (Y3 z)) < 1:=by
    set K:=Y3 (Y3 z);have c5 : 0 < K:=(by positivity);have bn : K^4=z:=Ln (by linarith only[b1])
    have c3:m*(D:J)^11<=(c0*K)^44:=by rw[mul_pow,show K^44=(K^4)^11 by ring,bn];exact (show m*(D:J)^11=c0^44*(Df*D)^11 by dsimp [m];ring).trans_le (by gcongr)
    have b8:Z6 (-c0*K)<=a5/(m*(D:J)^11):=(show Z6 (-c0*K)=Z6 (-(c0*K)) by rw[neg_mul]).trans_le ((AN 44 (by positivity)).trans (by gcongr))
    have bg:6*(#Vt:J)+4*#Ft<=10*(D:J)^10:=by linarith only[B8 Vt,bl,(by exact_mod_cast Yt.trans (card_filter_le _ _) : (#Ft:J)<=#f9),bq]
    have bd:10*(D:J)^10*(a5/(m*(D:J)^11)) < 1:=by
     rw[show 10*(D:J)^10*(a5/(m*(D:J)^11))=(10*a5/m)/D by field_simp [b5.ne',a2.ne'],div_lt_one a2]
     linarith only[(Yj _ _).trans ap]
    linarith only[Wi bg b8 (Wm _).le (by positivity),bd]
   obtain⟨f,bu,bv,bx,bw⟩:=Lf hr ed (λ i=>(A0.1 (eE.symm i).2).1) (λ i=>(A0.1 (eE.symm i).2).2)
    (λ i=>bh _ (A0.1 (eE.symm i).2).1) af b1 (by dsimp [c,w];positivity) ((ab t (by omega)).trans ao) o ad ag b4
    (λ v hv=>by
     have hf:Et.filter (v∈·)=(I.filter (v∈ed ·)).image ed:=by ext e;simp only[Y,Z9,Z0,Yc];exact⟨λ⟨he,hve⟩=>⟨eE ⟨e,he⟩,by simpa[ed] using hve,by simp[ed]⟩,λ⟨i,hvi,h⟩=>⟨h ▸ (eE.symm i).2,h ▸ hvi⟩⟩
     simpa[Et,hf,Ip _ af] using bm v hv)
    Ft (λ S' al=>by obtain⟨S,_,rfl⟩:=CH.1 al;exact J1 (Y6 _) Subset.rfl) bp bb
   have h1s':f⊆Et:=ay ▸ bu;have aw:F (g M) (g f):=Za.2 λ u hM h1=>by obtain⟨e,he,ba⟩:=BN.1 h1;exact (Y0.1 ((A0.1 (h1s' he)).2 ba)).2 hM
   set M':=M∪f;have hVM':g M'=g M∪g f:=union_biUnion;have hVt':Vt\g f=I\g M':=hVM'.symm ▸ sdiff_sdiff_left;refine⟨M',Wg am λ e he=>(A0.1 (h1s' he)).1,λ aj h1 ai h2 au=>?_,λ S hS=>?_,λ v hv=>?_⟩
   .
     rcases BC.1 h1 with h1 | h1 <;> rcases BC.1 h2 with h2 | h2
     . exact an aj h1 ai h2 au
     . exact aw.mono (subset_biUnion_of_mem id h1) (subset_biUnion_of_mem id h2)
     . exact aw.symm.mono (subset_biUnion_of_mem id h1) (subset_biUnion_of_mem id h2)
     . exact bv aj h1 ai h2 au
   .
     let A:=S\g M;rw[show S\g M'=A\g f from hVM'.symm ▸ sdiff_sdiff_left.symm];have a0:=Yb.1 (bx A (Y4 _ hS))
     have aq:=B6 (show c t*δ+40*R^2*δ^2<=η*Z6 (-δ) by
      dsimp [η];linarith only[B6 (by linarith only[add_one_le_exp (-δ),ad,(show 1/(100*R^2)<=1/2 by rw[div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith only[a7])] : (1/2 : J)<=Z6 (-δ))
       (by positivity : 0<=j*δ+40*R^2*δ^2),B6 (ab t (by omega)) o.le]) (DX (a:=#A))
     have bf:Z6 (-t1*(δ+2*η))=Z6 (-2*η)*Z6 (-δ)*Z6 (-(t:J)*(δ+2*η)):=(by rw[<- W5,<- W5];congr 1;dsimp [t1];push_cast;ring);have be:Z6 (-t1*(δ-η))=Z6 η*Z6 (-δ)*Z6 (-(t:J)*(δ-η)):=by rw[<- W5,<- W5];congr 1;dsimp [t1];push_cast;ring
     refine⟨(by rw[bf];ring : _=Z6 (-2*η)*Z6 (-δ)*(Z6 (-(t:J)*(δ+2*η))*#S)).trans_le
      ((Wi (B6 b9 (Wm _).le) (a4 S hS).1 (by positivity) (CQ (by linarith only[aa]) (Wm _).le)).trans (by linarith only[a0.1,aq])),
      ((by linarith only[a0.2,aq] : _<=(1+η)*Z6 (-δ)*#A).trans
      (by gcongr;linarith only[add_one_le_exp η];exact (a4 S hS).2 : _<=Z6 η*Z6 (-δ)*(Z6 (-(t:J)*(δ-η))*#S))).trans_eq (by rw[be];ring)⟩
   .
     have a0:=bw v (by change v∈Vt\g f;rwa[hVt'])
     have bc:H.edges.filter (·⊆I\g M')=(I.image ed).filter (·⊆Vt\g f):=by rw[ay,hVt'];ext e;simp only[Et,Y];exact⟨λ⟨h1,h2⟩=>⟨⟨h1,h2.trans (hVt' ▸ Yq)⟩,h2⟩,λ⟨⟨h1,_⟩,h2⟩=>⟨h1,h2⟩⟩
     dsimp only;rw[bc];have bt:Z6 (-(R-1)*δ)*z=Z6 (-t1*(R-1)*δ)*D:=by dsimp [z,t1];rw[<- W8,<- W5];congr 2;push_cast;ring
     rw[W8 _ (Z6 (-(R-1)*δ)),bt,Yb] at a0
     have b2:(1+2*R*δ)*c t+120*R^3*δ^2<=c (t+1):=by
      have h3:c (t+1)=Z6 (2*R*δ)*c t+Z6 (2*R*t1*δ)*(w*δ^2):=by dsimp [c,t1];rw[show 2*R*((t+1 : ℕ) : J)*δ=2*R*δ+2*R*t*δ by push_cast;ring,W5];push_cast;ring
      have h4:=B6 (by linarith only[add_one_le_exp (2*R*δ)] : 1+2*R*δ<=Z6 (2*R*δ)) (by dsimp [c,w];positivity : 0<=c t)
      have h5:w*δ^2<=Z6 (2*R*t1*δ)*(w*δ^2):=by simpa using B6 (one_le_exp (by positivity : (0 : J)<=2*R*t1*δ)) (by positivity)
      dsimp [w] at h3 h5 ⊢;linarith only[h3,h4,h5]
     have hm:=B6 b2 (by positivity : 0<=Z6 (-t1*(R-1)*δ)*D)
     exact⟨by linarith only[a0.1,hm],by linarith only[a0.2,hm]⟩
 obtain⟨M,am,an,a4,_⟩:=bo T le_rfl;refine⟨M,am,an,λ S hS=>?_⟩
 by_cases a8 : (s/4)*D<=#S
 .
   have h1:=a4 S (A0.2 ⟨hS,a8⟩);let x:=(T:J)*η;rw[show Z6 (-(T:J)*(δ+2*η))=γ*Z6 (-2*x) by rw[<- y,<- W5];congr 1;dsimp [x];linarith only[q],show Z6 (-(T:J)*(δ-η))=γ*Z6 x by rw[<- y,<- W5];congr 1;dsimp [x];linarith only[q]] at h1
   have b7:Z6 x<=1+2*x:=by
    have ae:=B6 (by linarith only[add_one_le_exp (-x)] : 1-x<=Z6 (-x)) (Wm x).le
    rw[<- W5,neg_add_cancel,exp_zero] at ae;nlinarith only[ae,show 0<=x by positivity,show x<=1/2 by dsimp [x];linarith only[p,n]]
   have a3:=Cy (Yp (#S:J) D) d.le
   exact Yb.2 ⟨by linarith only[(B6 (show γ-s<=γ*Z6 (-2*x) by nlinarith only[add_one_le_exp (-2*x),p,l,k,d]) (DX (a:=#S))).trans h1.1,a3],
    by linarith only[h1.2.trans (B6 (show γ*Z6 x<=γ+s by nlinarith only[b7,p,l,k,d]) (DX (a:=#S))),a3]⟩
 . push Not at a8;have av:(#(S\g M):J)<=#S:=AC Yq;have a3:=Cy (Yj (#S:J) D) d.le;have ar:(0:J)<=#(S\g M):=DX;exact Yb.2 ⟨by nlinarith only[a8,av,ar,l,k,a3,a2],by nlinarith only[a8,av,ar,l,k,a3,a2]⟩
lemma Iu{m n D:ℕ}(b:m*m+1<=n)(c:Y3 n<=D):m<=D/\(n:J)<=(D:J)^2:=by have a:=pow_le_pow_left₀ (J2 _) c 2;rw[Jj (Y7 n)] at a;exact⟨by rify at b ⊢;nlinarith only[a,b,Y7 (α:=J) m,Y7 (α:=J) D],a⟩
lemma FJ{N r K:ℕ}(H:Af N)(a:1<=r)(c:∀ e∈H.edges,#e=r)(b:∀ u,H.deg u<=K):#H.edges<=N*K:=by
 have f:#H.edges*r=∑ u:Fin N,H.deg u:=by
  rw[<- sum_const_nat c];exact (Zb rfl λ e _=>show #e=#{u : Fin N | u∈e} by congr 1;ext;simp).trans
   (by convert Di H.edges I (λ e u=>u∈e);simp only[Af.deg,Af.m3];congr 1;ext;simp)
 have d:∑ u:Fin N,H.deg u<=N*K:=(Zl λ u _=>b u).trans (by simp)
 have:=W7 #H.edges a;omega
lemma EO{α β:Type*}[Z5 α][Z5 β]
  {s:O α} {f:{a // a∈s}->β} (c:Injective f)
  {Q:β->Prop} [Zs Q] {P:α->Prop} [Zs P]
  (h:∀ x,Q (f x)↔P x.1):#{b∈s.attach.image f|Q b}=#{a∈s|P a}:=by
 rw[filter_image,Z7 _ c,<- Z7 _ Subtype.val_injective];congr 1;ext a;simp[h,and_comm]
structure Kl {n} (H:Af n) (s:Fin n->ℕ) (r D:ℕ) where
 N:ℕ
 emb:Fin n ↪ Fin N
 H₁:Af N
 l:({e // e∈H.edges} ⊕ Σ w:Fin n,Fin (s w)) ↪ O (Fin N)
 hN:N<=n+2*(∑ w,(H.deg w+s w))*r*(D+r+2)
 hc:∀ e∈H₁.edges,#e=r
 hm:∀ k,l k∈H₁.edges
 he:∀ k w,emb w∈l k↔w∈Sum.elim Ju (λ p=>{p.1}) k
 hmt:∀ f∈H₁.edges,(∃ w,emb w∈f)->∃ k,l k=f
 hdO:∀ w,H₁.deg (emb w)=H.deg w+s w
 hdD:∀ u,(∀ w,emb w≠u)->D-1<=H₁.deg u/\H₁.deg u<=D
lemma Kl.N_le{n r D:ℕ}{H:Af n}{s}(P:Kl H s r D){A B:ℕ}(b:∑ w,(H.deg w+s w)<=A)(a:D+r+2<=B):P.N<=n+2*A*r*B:=P.hN.trans (by gcongr)
lemma Fd{n r D:ℕ}(hr:2<=r)(hD:2<=D)(H:Af n)(s:Fin n->ℕ)(t:∀ e∈H.edges,#e<=r):Nonempty (Kl H s r D):=by
 let l:={e // e∈H.edges} ⊕ Σ w:Fin n,Fin (s w);let m:=Fintype.card l;let d:=Fintype.equivFin l;let E k:O (Fin n):=Sum.elim Ju (λ p=>{p.1}) (d.symm k)
 have c:∀ k,1<=#(E k)/\#(E k)<=r:=λ k=>by
  dsimp only[E];cases d.symm k with
  | inl e=>exact⟨by dsimp;have:=H.card_ge_two e.1 e.2;omega,t e.1 e.2⟩
  | inr p=>simp;omega
 have g:∀ b a,b≠a->#(E b∩E a)<=1:=λ b a u=>by
  dsimp only[E];cases h1 : d.symm b with
  | inl e₁=>
   cases h2 : d.symm a with
   | inl e₂=>exact H.linear e₁.1 e₁.2 e₂.1 e₂.2 λ h=>u (d.symm.injective (by rw[h1,h2];exact Z8 Sum.inl (Jb h)))
   | inr _=>exact (Zf Y5).trans (by simp)
  | inr _=>exact (Zf Zq).trans (by simp)
 have j:∀ w,#(I.filter λ k:Fin m=>w∈E k)=H.deg w+s w:=λ w=>by
  rw[Yo,<- Equiv.sum_comp d];dsimp only[E];simp_rw [d.symm_apply_apply];rw[Fintype.sum_sum_type,Fintype.sum_sigma];refine congrArg₂ (·+·) ?_ (by simp)
  exact (Finset.sum_coe_sort H.edges λ e=>if w∈e then 1 else 0).trans (Yo _ _).symm
 have a0:m<=∑ w:Fin n,(H.deg w+s w):=by
  calc
   m=∑ _k:Fin m,1:=by simp
   _ <=∑ k:Fin m,#(I.filter λ w:Fin n=>w∈E k):=Zl λ k _=>by rw[filter_mem_eq_inter,univ_inter];exact (c k).1
   _ = ∑ w:Fin n,#(I.filter λ k:Fin m=>w∈E k):=by convert Di I I (λ k w=>w∈E k)
   _ = _:=Zb rfl λ w _=>j w
 obtain⟨o,z,q,l0,_,hN,hc,hm,he,v,x,y⟩:=LH hr hD E c g;exact⟨⟨o,z,q,d.toEmbedding.trans l0,hN.trans (by gcongr),hc,λ k=>hm _,λ k w=>by simpa[E] using he (d k) w,λ f hf h=>let ⟨i,hi⟩:=(v f hf).1 h;⟨d.symm i,by simpa using hi⟩,λ w=>by rw[x w,j w],y⟩⟩
structure LP {N₁ D:ℕ} (r:ℕ) (H₁:Af N₁)
  (Vld:Fin D->Fin N₁->Prop) (Alw:O (Fin N₁)->Fin D->Prop) [∀ e i,Decidable (Alw e i)] where
 N:ℕ
 H:Af N
 eL:{e // e∈H₁.edges} ↪ Fin N
 eR:{p:Fin D × Fin N₁ // Vld p.1 p.2} ↪ Fin N
 eg:{q:{e // e∈H₁.edges} × Fin D // Alw q.1.1 q.2} ↪ O (Fin N)
 hN:N<=#H₁.edges+D*N₁
 hc:∀ f∈H.edges,#f=r+1
 hm:∀ q,eg q∈H.edges
 hex:∀ f∈H.edges,∃ q,eg q=f
 hL:∀ e q,eL e∈eg q↔q.1.1=e
 hR:∀ p q,eR p∈eg q↔q.1.2=p.1.1/\p.1.2∈q.1.1.1
 hvc:∀ v,(∃ e,eL e=v)\/∃ p,eR p=v
 hdL:∀ e,H.deg (eL e)=#(I.filter (Alw e.1))
 hdR:∀ p,H.deg (eR p)=#{e∈H₁.m3 p.1.2|Alw e p.1.1}
def JC{t D r:ℕ}(hr:2<=r)(o:Af t)(a3:∀ e∈o.edges,#e=r)(a2:Fin D->Fin t->Prop)(a1:O (Fin t)->Fin D->Prop)[∀ e i,Decidable (a1 e i)](a8:∀ e∈o.edges,∀ i,a1 e i->∀ u∈e,a2 i u):LP r o a2 a1:=
 let E1:={e // e∈o.edges};let Cl:={p:Fin D × Fin t // a2 p.1 p.2};let VP:={q:E1 × Fin D // a1 q.1.1 q.2};let V:=E1 ⊕ Cl;let N:=Fintype.card V;let z:=Fintype.equivFin V;let l (q:VP):O V:=insert (.inl q.1.1) (q.1.1.1.attach.image λ u=>.inr ⟨(q.1.2,u.1),a8 _ q.1.1.2 q.1.2 q.2 u.1 u.2⟩);let k q:=(l q).image z;let eL:E1 ↪ Fin N:=⟨λ e=>z (.inl e),λ _ _ h=>Sum.inl.inj (z.injective h)⟩;let eR:Cl ↪ Fin N:=⟨λ p=>z (.inr p),λ _ _ h=>Sum.inr.inj (z.injective h)⟩;have a0:∀ e q,Sum.inl e∈l q↔q.1.1=e:=λ e q=>by simp[l,eq_comm]
 have s:∀ p q,Sum.inr p∈l q↔q.1.2=p.1.1/\p.1.2∈q.1.1.1:=λ p q=>by simp only[l,Zd,Z9,Qy,Yc,reduceCtorEq,false_or,Sum.inr.injEq];exact⟨λ⟨⟨u,hu⟩,h⟩=>⟨Z8 (λ x:Cl=>x.1.1) h,(Z8 (λ x:Cl=>x.1.2) h) ▸ hu⟩,λ⟨hi,hu⟩=>⟨⟨p.1.2,hu⟩,Jb (Qo hi rfl)⟩⟩
 have hL:∀ e q,eL e∈k q↔q.1.1=e:=λ e q=>z.injective.mem_finset_image.trans (a0 e q);have hR:∀ p q,eR p∈k q↔q.1.2=p.1.1/\p.1.2∈q.1.1.1:=λ p q=>z.injective.mem_finset_image.trans (s p q)
 have a6:∀ q:VP,#(l q)=r+1:=λ q=>by rw[Yn (by simp),Z7 _ λ _ _ h=>Jb (Z8 (λ x:Cl=>x.1.2) (Sum.inr.inj h)),card_attach,a3 _ q.1.1.2]
 have a4:∀ j g:VP,j≠g->#(l j∩l g)<=1:=λ j g w=>card_le_one.2 λ x hx y hy=>by
  obtain⟨x1,x2⟩:=Z4.1 hx;obtain⟨y1,y2⟩:=Z4.1 hy;have hi:∀{e p},Sum.inl e∈l j->Sum.inl e∈l g->Sum.inr p∈l j->Sum.inr p∈l g->False:=λ a b c d=>w (Jb (Qo (((a0 _ _).1 a).trans ((a0 _ _).1 b).symm) (((s _ _).1 c).1.trans ((s _ _).1 d).1.symm)))
  cases x <;> cases y
  . exact Z8 Sum.inl (((a0 _ _).1 x1).symm.trans ((a0 _ _).1 y1))
  . exact (hi x1 x2 y1 y2).elim
  . exact (hi y1 y2 x1 x2).elim
  .
   obtain⟨i1,u1⟩:=(s _ _).1 x1;obtain⟨i2,u2⟩:=(s _ _).1 x2;obtain⟨j1,v1⟩:=(s _ _).1 y1;obtain⟨_,v2⟩:=(s _ _).1 y2
   exact Z8 Sum.inr (Jb (Qo (i1.symm.trans j1)
    (card_le_one.1 (o.linear _ j.1.1.2 _ g.1.1.2 λ h=>w (Jb (Qo (Jb h) (i1.trans i2.symm))))
     _ (Z4.2 ⟨u1,u2⟩) _ (Z4.2 ⟨v1,v2⟩))))
 have a5:Injective k:=λ j g h=>by by_contra w;have h1:=a4 j g w;rw[image_injective z.injective h,inter_self,a6 g] at h1;omega
 have hc:∀ f∈I.image k,#f=r+1:=λ f hf=>by obtain⟨q,_,rfl⟩:=Z9.1 hf;rw[Z7 _ z.injective,a6 q]
 let H:Af N:=⟨I.image k,λ f hf=>by rw[hc f hf];omega,λ aa n a9 m w=>by obtain⟨j,_,rfl⟩:=Z9.1 n;obtain⟨g,_,rfl⟩:=Z9.1 m;rw[<- image_inter _ _ z.injective,Z7 _ z.injective];exact a4 j g λ h=>w (by rw[h])⟩
 have a7:∀ v,H.deg v=#(I.filter λ q:VP=>v∈k q):=λ v=>by unfold Af.deg Af.m3 H;rw[filter_image,Z7 _ a5]
 {
  N,H,eL,eR,eg:=⟨k,a5⟩,hc,hL,hR,hN:=by dsimp only[N,V];rw[Fintype.card_sum,Fintype.card_coe];exact Nat.add_le_add_left ((Fintype.card_subtype_le _).trans_eq (by simp)) _,hm:=λ q=>Y4 k (Z0 q),hex:=λ f hf=>let ⟨q,_,h⟩:=Z9.1 hf;⟨q,h⟩,hvc:=λ v=>by obtain⟨e | p,rfl⟩:=z.surjective v;exact .inl ⟨e,rfl⟩;exact .inr ⟨p,rfl⟩,hdL:=λ e=>by
   rw[a7];simp_rw [hL];refine J3 (λ q _=>q.1.2)
    (λ q h=>Y.2 ⟨Z0 _,Z8 Ju (Y.1 h).2 ▸ q.2⟩)
    (λ _ n _ m h=>Jb (Qo ((Y.1 n).2.trans (Y.1 m).2.symm) h))
    (λ i hi=>⟨⟨(e,i),(Y.1 hi).2⟩,by simp,rfl⟩),
  hdR:=λ p=>by
   rw[a7];simp_rw [hR];refine J3 (λ q _=>q.1.1.1)
    (λ q h=>let ⟨h1,h2⟩:=(Y.1 h).2;Y.2 ⟨Y.2 ⟨q.1.1.2,h2⟩,h1 ▸ q.2⟩)
    (λ _ n _ m h=>Jb (Qo (Jb h) ((Y.1 n).2.1.trans (Y.1 m).2.1.symm)))
    (λ e he=>let ⟨hI,ha⟩:=Y.1 he;let ⟨h1,hu⟩:=Y.1 hI;⟨⟨(⟨e,h1⟩,p.1.1),ha⟩,by simp[hu],rfl⟩) }
lemma JY{n k r:ℕ}(hk:0 < k)(H:Af n)(y:∀ e∈H.edges,#e<=r)(w:O (Fin n)->O (Fin k))(C:O (Fin k))(a4:∀ e∈H.edges,∀ v∈e,H.deg v*r < #(C\w e))(S:O (O (Fin n)))(i:S⊆H.edges) :∃ a:O (Fin n)->Fin k,(∀ e∈S,a e∈C/\a e∉w e)/\(∀ c∈S,∀ b∈S,c≠b->a c=a b->F c b):=by
 induction S using Finset.induction_on with
 | empty=>exact⟨λ _=>⟨0,hk⟩,by simp,by simp⟩
 | @insert e S heS ih=>
  have j:=i (Zu e S);have hS:S⊆H.edges:=λ _ hx=>i (W3 hx);have d:∀{f},f∈S->f≠e:=λ h he=>heS (he ▸ h);obtain⟨a,a0,z⟩:=ih hS;let U:={f∈S|(e∩f).Nonempty}.image a
  have a5:#U < #(C\w e):=by
   obtain⟨t,x,q⟩:=exists_max_image e H.deg (Zv.1 (by have:=H.card_ge_two e j;omega))
   refine Q6 (Yt.trans ?_) (a4 e j t x)
   calc
    #{f∈S | (e∩f).Nonempty}<=#(e.biUnion H.m3):=Zf λ f l=>by
     obtain⟨hfS,u,hu⟩:=Y.1 l;exact Zk.2 ⟨u,(Z4.1 hu).1,Y.2 ⟨hS hfS,(Z4.1 hu).2⟩⟩
    _ <=∑ _∈e,H.deg t:=W6.trans (Zl λ v hv=>q v hv)
    _ <=H.deg t*r:=by rw[Ys,smul_eq_mul,Y8];exact W7 _ (y e j)
  obtain⟨c0,a3⟩:=sdiff_nonempty.2 λ h=>a5.not_ge (Zf h);obtain⟨a6,a1⟩:=Y0.1 a3
  have m:∀ f∈S,a f=c0->F e f:=λ f l a2=>Wy.2 <| by_contra λ h=>
   a1 (Z9.2 ⟨f,Y.2 ⟨l,W0.2 h⟩,a2⟩)
  refine⟨λ f=>if f=e then c0 else a f,λ f l=>?_,λ c p b o g s=>?_⟩
  .
   rcases Zd.1 l with rfl | hfS
   . simpa using Y0.1 a6
   . simp[d hfS,a0 f hfS]
  .
   rcases Zd.1 p with rfl | h₁S <;> rcases Zd.1 o with rfl | h₂S
   . exact Zc rfl g
   . exact m b h₂S (by simpa[g.symm] using s.symm)
   . exact (m c h₁S (by simpa[g] using s)).symm
   . simp[d h₁S,d h₂S] at s;exact z _ h₁S _ h₂S g s
set_option maxHeartbeats 800000 in
lemma Fn{r:ℕ}(hr:2<=r){γ κ:J}(aj:0 < γ)(ai:γ < 1)(c0:0 < κ)(bz:κ<=1) :∃(c:J) (_:0 < c) (bx:ℕ),∀(n D:ℕ),bx<=n->Y3 n<=D->D<=n ->∀(o:C5 n),(∀ e∈o.base.edges,#e<=r) ->(∀ w:Fin n,(1-c)*D<=o.deg w/\(o.deg w:J)<=(1+c)*D) ->∀(FV:O (O (Fin n))),(#FV:J)<=(n:J)^3 ->∀(M:Fin D->O (O (Fin n))),(∀ i,Aq (M i)) ->(∀ i j,i≠j->F (M i) (M j)) ->(∀ i,F (M i) o.base.edges) ->(∀ i,(#(A5 (M i)):J)<=c*D) ->(∀ e∈o.base.edges,(#(I.filter λ i:Fin D=>(e∩A5 (M i)).Nonempty):J)<=c*D) ->(∀ w:Fin n,(#(I.filter λ i:Fin D=>w∈A5 (M i)):J)<=c*D) ->∃ N:Fin D->BO n,(∀ i,M i⊆(N i).edges/\(N i).edges\M i⊆o.base.edges)/\(∀ i j,i≠j->F (N i).edges (N j).edges)/\(∀ w:Fin n,#(I.filter λ i:Fin D=>w∈(N i).sVerts)<=o.sing w)/\(∀ i,FC (N i).verts γ κ FV)/\(∀ w:Fin n,(#{e∈o.base.m3 w|∀ i,e∉(N i).edges}:J)<=γ*o.base.deg w+κ*D)/\(∀ w:Fin n,((o.deg w:J)-#{e∈o.base.m3 w|∃ i,e∈(N i).edges} -
      #(I.filter λ i:Fin D=>w∈(N i).sVerts))<=γ*o.deg w+κ*D):=by
 have a8:0 < κ/4:=(by linarith only[c0]);obtain⟨ad,c1,De,c3⟩:=Gx (by omega : 2<=r+1) aj ai a8 (by linarith only[bz])
 let c:J:=min (min (ad/4) (κ/16)) (1/20);have y:0 < c:=Jl (Jl (by positivity) (by positivity)) (by norm_num)
 have hβe':4*c<=ad:=(by linarith only[((W9 _ _).trans (W9 _ _) : c<=ad/4)]);have ak:16*c<=κ:=by linarith only[((W9 _ _).trans (Wl _ _) : c<=κ/16)]
 have a9:c<=1/20:=Wl _ _;let Dm:=max (max De (⌈2/c⌉₊+10)) (max (100*r) 100);refine⟨c,y,Dm*Dm+1,λ n D hn cy bw o ce af FV cw M cr ct bd bs cs cq=>?_⟩;let B:=o.base;let VM i:=A5 (M i);obtain⟨am,av⟩:=Iu hn cy;have bh:100<=D:=(Yj _ _).trans ((Yj _ _).trans am);have cz:100*r<=D:=(Yp _ _).trans ((Yj _ _).trans am);have d:(0:J) < D:=(by norm_cast;omega);have an:(1:J)<=D:=by norm_cast;omega
 have a0:(2:J)<=c*D:=((Ze y).1 ((W1 _).trans (by exact_mod_cast (by have:=(Yj _ _).trans ((Yp _ _).trans am);omega : ⌈2/c⌉₊<=D)))).trans_eq (Y8 _ _)
 let De':=⌈(1+c)*D⌉₊;have az:(1+c)*D<=De':=W1 _;have c7:2<=De':=by rify;linarith only[az,an,a0,show (1+c)*D=D+c*D by ring]
 have ay:(De':J)<=(1+c)*D+1:=(Nat.ceil_lt_add_one (by positivity)).le
 obtain⟨P⟩:=Fd hr c7 B o.sing ce
 have b8:∀ u,(1-c)*D<=P.H₁.deg u/\(P.H₁.deg u:J)<=(1+2*c)*D:=λ u=>by
  by_cases hu : ∃ w,P.emb w=u
  . obtain⟨w,rfl⟩:=hu;rw[P.hdO w];exact⟨(af w).1,(af w).2.trans (by nlinarith only[y,d])⟩
  .
   push Not at hu;obtain⟨h1,h2⟩:=P.hdD u hu;rify [show 1<=De' by omega] at h1;rify at h2
   exact⟨by linarith only[h1,az,a0],by linarith only[h2,ay,a0]⟩
 let t i:=(VM i).image P.emb;let S:=JC hr P.H₁ P.hc (λ i u=>u∉t i) (λ e i=>F e (t i)) (λ _ _ _ z _ hu=>Za.1 z hu)
 have cj:∀ v,(1-ad)*D<=S.H.deg v/\(S.H.deg v:J)<=(1+ad)*D:=λ v=>by
  rcases S.hvc v with ⟨f,rfl⟩ | ⟨⟨⟨i,u⟩,hu⟩,rfl⟩
  .
   rw[S.hdL f];let B1:=I.filter λ i:Fin D=>¬ F f.1 (t i)
   have hex:∀ i,¬ F f.1 (t i)->∃ w∈VM i,P.emb w∈f.1:=λ i hi=>
    let ⟨_,h⟩:=Zy.1 hi;let ⟨w,hw,e⟩:=Z9.1 (Z4.1 h).2;⟨w,hw,e ▸ (Z4.1 h).1⟩
   have c5:(#B1:J)<=c*D:=by
    by_cases hmt : ∃ w,P.emb w∈f.1
    .
     obtain⟨k,hk⟩:=P.hmt f.1 f.2 hmt;cases k with
     | inl e=>exact (AC λ i hi=>let ⟨w,hw,hf⟩:=hex i (Y.1 hi).2;Y.2 ⟨Z0 _,w,Z4.2 ⟨(P.he (.inl e) w).1 (hk ▸ hf),hw⟩⟩).trans (cs e.1 e.2)
     | inr p=>exact (AC λ i hi=>let ⟨w,hw,hf⟩:=hex i (Y.1 hi).2;Y.2 ⟨Z0 _,Z2.1 ((P.he (.inr p) w).1 (hk ▸ hf)) ▸ hw⟩).trans (cq p.1)
    . rw[show B1=∅ from Zx.2 λ i hi=>let ⟨w,_,hf⟩:=hex i (Y.1 hi).2;hmt ⟨w,hf⟩];simp;positivity
   have x:#(I.filter λ i:Fin D=>F f.1 (t i))+#B1=D:=(Zo _).trans (by simp);rify at x
   exact⟨by nlinarith only[x,c5,hβe',y,d],by nlinarith only[x,c1,d,Y7 (α:=J) #B1]⟩
  .
   rw[S.hdR ⟨(i,u),hu⟩];dsimp only;let a1:={e∈P.H₁.m3 u|¬ F e (t i)}
   have c2:#a1<=#(t i):=by
    have cf:(a1:Set (O (Fin P.N))).PairwiseDisjoint λ e=>e.erase u∩t i:=λ _ a3 _ a2 s=>(P.H₁.m8 u (Zh _ _ a3) (Zh _ _ a2) s).mono Zq Zq
    exact (by simp : #a1=∑ _∈a1,1).trans_le <| (Zl λ e he=>by
     obtain⟨w,hw⟩:=Zy.1 (Y.1 he).2
     exact Zv.2 ⟨w,Z4.2 ⟨Yh.2 ⟨λ h=>hu (h ▸ (Z4.1 hw).2),(Z4.1 hw).1⟩,(Z4.1 hw).2⟩⟩).trans <|
     (Wr cf).symm.trans_le (Zf (Ww.2 λ _ _=>Y5))
   have cg:(#a1:J)<=c*D:=(show (#a1:J)<=#(VM i) by exact_mod_cast c2.trans_eq (Z7 _ P.emb.injective)).trans (bs i)
   have x:#{e∈P.H₁.m3 u|F e (t i)}+#a1=P.H₁.deg u:=Zo _;rify at x;exact⟨by nlinarith only[x,cg,(b8 u).1,hβe',y,d],by nlinarith only[x,(b8 u).2,hβe',y,d,Y7 (α:=J) #a1]⟩
 have co:(S.N:J)<=(D:J)^10:=by
  have cp:P.N<=10*r*n*D^2:=by
   have h1:=P.N_le (A:=2*n*D) (B:=2*D)
    ((Zl λ w _=>show o.deg w<=2*D by rify;exact (af w).2.trans (by nlinarith only[a9,d])).trans_eq (by simp;ring))
    (by have : 2*De'<=3*D:=(by rify;nlinarith only[ay,a9,d,a0]);omega)
   linarith only[h1,Nat.le_mul_of_pos_right n (show 0 < r*D^2 by nlinarith only[hr,bh])]
  have cu:=FJ (K:=2*D) P.H₁ (by omega) P.hc λ u=>by rify;exact (b8 u).2.trans (by nlinarith only[a9,d])
  have ax:S.N<=30*r*n*D^3:=by nlinarith only[S.hN,cu,cp]
  rify at ax;have d0:30*(r:J)<=D:=by norm_cast;omega
  calc
   (S.N:J)<=30*r*n*(D:J)^3:=ax
   _ <=D*(D:J)^2*(D:J)^3:=by gcongr
   _ = (D:J)^6:=by ring
   _ <=(D:J)^10:=pow_le_pow_right₀ an (by omega)
 let pE (e:{e // e∈B.edges}):{f // f∈P.H₁.edges}:=⟨P.l (.inl e),P.hm _⟩;let pS w (j:Fin (o.sing w)):{f // f∈P.H₁.edges}:=⟨P.l (.inr ⟨w,j⟩),P.hm _⟩;have au:Injective pE:=λ _ _ h=>Sum.inl.inj (P.l.injective (Z8 Ju h));have ar:∀ w,Injective (pS w):=λ _ _ _ h=>eq_of_heq (Sigma.mk.inj (Sum.inr.inj (P.l.injective (Z8 Ju h)))).2;have ah:∀ w j,P.emb w∈(pS w j).1:=λ w j=>(P.he (.inr ⟨w,j⟩) w).2 (Jc _);have aa:∀{i w},w∉VM i->P.emb w∉t i:=λ hw h=>let ⟨_,hv,he⟩:=Z9.1 h;hw (P.emb.injective he ▸ hv);let sV i (A:O (Fin n)):=(A\VM i).attach.image λ w=>S.eR ⟨(i,P.emb w.1),aa (Y0.1 w.2).2⟩;let sB w:=(B.m3 w).attach.image λ e=>S.eL (pE ⟨e.1,(Y.1 e.2).1⟩);let sS w:=(I:O (Fin (o.sing w))).image λ j=>S.eL (pS w j);let sT w:=sB w∪sS w;let A1:=((I:O (Fin D)) ×ˢ FV).image λ p=>sV p.1 p.2;let A2:=(I:O (Fin n)).image sB;let A3:=(I:O (Fin n)).image sT;let Fa:=A1∪A2∪A3
 have cv:(#Fa:J)<=(D:J)^10:=by
  have hc:#Fa<=D*#FV+2*n:=((Zw _ _).trans (Nat.add_le_add_right (Zw _ _) _)).trans <| by
    have:#A1<=D*#FV:=Yt.trans (by simp);have : #A2<=n:=Yt.trans (by simp)
    have:#A3<=n:=Yt.trans (by simp);omega
  rify at hc
  have c6:(#FV:J)<=(D:J)^6:=cw.trans ((pow_le_pow_left₀ (Y7 n) av 3).trans_eq (by ring))
  calc
   (#Fa:J)<=D*(D:J)^6+2*(D:J)^2:=by linarith only[hc,Z3 c6 d.le,av]
   _ <=3*(D:J)^9:=by linarith only[pow_le_pow_right₀ an (show 7<=9 by omega),pow_le_pow_right₀ an (show 2<=9 by omega),show (D:J)*(D:J)^6=(D:J)^7 by ring]
   _ <=(D:J)^10:=by rw[show (D:J)^10=D*(D:J)^9 by ring];gcongr;norm_cast;omega
 obtain⟨Ns,bq,br,bc⟩:=c3 S.N D ((Yp _ _).trans ((Yp _ _).trans am)) co S.H S.hc cj Fa cv;let Vn:=A5 Ns;let m (f:{e // e∈P.H₁.edges}) i:=∃ z:F f.1 (t i),S.eg ⟨(f,i),z⟩∈Ns
 have bb:∀ i a5 a4,m a5 i->m a4 i->a5≠a4->F a5.1 a4.1:=λ i a5 a4 h1 h2 s=>by
  obtain⟨ag,h1⟩:=h1;obtain⟨b9,h2⟩:=h2;exact Za.2 λ u b3 cd=>Za.1 (br _ h1 _ h2 λ h=>s (Z8 (λ q=>q.1.1) (S.eg.injective h)))
   ((S.hR ⟨(i,u),Za.1 ag b3⟩ ⟨(a5,i),ag⟩).2 ⟨rfl,b3⟩) ((S.hR ⟨(i,u),Za.1 ag b3⟩ ⟨(a4,i),b9⟩).2 ⟨rfl,cd⟩)
 have bp:∀ f a7 a6,m f a7->m f a6->a7=a6:=λ f a7 a6 h1 h2=>by
  obtain⟨ag,h1⟩:=h1;obtain⟨b9,h2⟩:=h2;by_contra s;exact Za.1 (br _ h1 _ h2 λ h=>s (Z8 (λ q=>q.1.2) (S.eg.injective h)))
   ((S.hL f ⟨(f,a7),ag⟩).2 rfl) ((S.hL f ⟨(f,a6),b9⟩).2 rfl)
 let al i:={e∈B.edges|∃ h:e∈B.edges,m (pE ⟨e,h⟩) i}
 let N i:BO n:=
  {
   edges:=M i∪al i,sVerts:=I.filter λ w:Fin n=>∃ j:Fin (o.sing w),m (pS w j) i,isMatch:=λ ac a3 ab a2 s=>by
    have bt:∀ a∈M i,∀ b∈al i,F a b:=λ a ha b hb=>by obtain⟨cm,_,z,_⟩:=Y.1 hb;exact Za.2 λ w c9 c8=>Za.1 z ((P.he (.inl ⟨b,cm⟩) w).2 c8) (Y4 P.emb (Zk.2 ⟨a,ha,c9⟩))
    rcases Y9.1 a3 with h1 | h1 <;> rcases Y9.1 a2 with h2 | h2
    . exact cr i ac h1 ab h2 s
    . exact bt ac h1 ab h2
    . exact (bt ab h2 ac h1).symm
    .
     obtain⟨ci,_,bf⟩:=Y.1 h1;obtain⟨ch,_,be⟩:=Y.1 h2;exact Za.2 λ w cc cb=>Za.1 (bb i _ _ bf be λ h=>s (Z8 Ju (au h)))
      ((P.he (.inl ⟨ac,ci⟩) w).2 cc) ((P.he (.inl ⟨ab,ch⟩) w).2 cb)
   disj:=Za.2 λ w b1 hwS=>by
    obtain⟨j,bu⟩:=(Y.1 hwS).2;obtain⟨e,b6,ae⟩:=Zk.1 b1;rcases Y9.1 b6 with b7 | heB
    . exact Za.1 bu.choose (ah w j) (Y4 P.emb (Zk.2 ⟨e,b7,ae⟩))
    .
     obtain⟨c4,_,cx⟩:=Y.1 heB
     exact Za.1 (bb i _ _ cx bu λ h=>Sum.inl_ne_inr (P.l.injective (Z8 Ju h))) ((P.he (.inl ⟨e,c4⟩) w).2 ae) (ah w j) }
 have b5:∀ f,S.eL f∈Vn↔∃ i,m f i:=λ f=>by
  simp only[Vn,A5,Zk];constructor
  . rintro⟨g,hg,b2⟩;obtain⟨⟨⟨f',i⟩,z⟩,rfl⟩:=S.hex g (bq hg);obtain rfl:f'=f:=(S.hL f ⟨(f',i),z⟩).1 b2;exact⟨i,z,hg⟩
  . rintro⟨i,z,hg⟩;exact⟨S.eg ⟨(f,i),z⟩,hg,(S.hL f ⟨(f,i),z⟩).2 rfl⟩
 have bn:∀ e (he:e∈B.edges),S.eL (pE ⟨e,he⟩)∈Vn↔∃ i,e∈(N i).edges:=λ e he=>by rw[b5];exact⟨λ⟨i,h⟩=>⟨i,Zp _ (Y.2 ⟨he,he,h⟩)⟩,λ⟨i,hi⟩=>(Y9.1 hi).elim (λ hM=>Zc hM (J7.1 (bd i) he)) (λ hB=>⟨i,(Y.1 hB).2.2⟩)⟩
 have bg:∀ w,Injective λ e:{e // e∈B.m3 w}=>S.eL (pE ⟨e.1,(Y.1 e.2).1⟩):=λ _ _ _ h=>Jb (Subtype.mk.inj (au (S.eL.injective h)));have ba:∀ w,Injective λ j:Fin (o.sing w)=>S.eL (pS w j):=λ w _ _ h=>ar w (S.eL.injective h);have bm:∀ w,#(sB w)=B.deg w:=λ w=>(Z7 _ (bg w)).trans card_attach
 have bk:∀ w,#(sS w∩Vn)=#(I.filter λ i:Fin D=>w∈(N i).sVerts):=λ w=>by
  rw[<- filter_mem_eq_inter,filter_image,Z7 _ (ba w)];have hex:∀ j∈I.filter λ j=>S.eL (pS w j)∈Vn,∃ i,m (pS w j) i:=λ j hj=>(b5 _).1 (Y.1 hj).2;refine J3 (λ j hj=>(hex j hj).choose)
   (λ j hj=>Y.2 ⟨Z0 _,Y.2 ⟨Z0 _,j,(hex j hj).choose_spec⟩⟩)
   (λ ap a3 ao a2 e=>by_contra λ hn=>Za.1 (bb _ _ _ (hex ap a3).choose_spec (e ▸ (hex ao a2).choose_spec) λ h=>hn (ar w h)) (ah w ap) (ah w ao))
   (λ i hi=>let ⟨j,hE⟩:=(Y.1 (Y.1 hi).2).2;have hj:j∈I.filter λ j=>S.eL (pS w j)∈Vn:=Y.2 ⟨Z0 _,(b5 _).2 ⟨i,hE⟩⟩;⟨j,hj,bp _ _ i (hex j hj).choose_spec hE⟩)
 have aq:∀ a:J,a<=(1+c)*D->κ/4*max a D<=κ*D:=λ a ha=>by have:max a D<=4*D:=max_le (by nlinarith only[ha,a9,d]) (by linarith only[d]);nlinarith only[this,a8]
 refine⟨N,λ i=>⟨W4,λ e he=>(Zh _ _) ((Y9.1 (Y0.1 he).1).resolve_left (Y0.1 he).2)⟩,λ i j s=>Za.2 λ e h1 h2=>by
   rcases Y9.1 h1 with h1 | h1 <;> rcases Y9.1 h2 with h2 | h2
   . exact Za.1 (ct i j s) h1 h2
   . exact Za.1 (bd i) h1 (Zh _ _ h2)
   . exact Za.1 (bd j) h2 (Zh _ _ h1)
   . obtain⟨_,_,bf⟩:=Y.1 h1;obtain⟨_,_,be⟩:=Y.1 h2;exact s (bp _ i j bf be),
  λ w=>(bk w).symm.trans_le ((Zf Zq).trans_eq ((Z7 _ (ba w)).trans (by simp))),?_,?_,?_⟩
 .
  intro i A hA;have bo:Injective λ w:{w // w∈A\VM i}=>S.eR ⟨(i,P.emb w.1),aa (Y0.1 w.2).2⟩:=λ _ _ h=>Jb (P.emb.injective (Z8 (λ p=>p.1.2) (S.eR.injective h)))
  have ck:∀ w:{w // w∈A\VM i},S.eR ⟨(i,P.emb w.1),aa (Y0.1 w.2).2⟩∈Vn↔w.1∈(N i).verts:=λ⟨w,hw⟩=>by
   have hv:=aa (Y0.1 hw).2;simp only[Vn,A5,Zk];constructor
   .
    rintro⟨g,hg,b2⟩;obtain⟨⟨⟨f,i'⟩,z⟩,rfl⟩:=S.hex g (bq hg);obtain⟨rfl,b0⟩:=(S.hR ⟨(i,P.emb w),hv⟩ ⟨(f,i'),z⟩).1 b2
    obtain⟨k,hk⟩:=P.hmt f.1 f.2 ⟨w,b0⟩;cases k with
    | inl e=>exact Zg _ (Zk.2 ⟨e.1,Zp _ (Y.2 ⟨e.2,e.2,by have : f=pE e:=Jb hk.symm;subst this;exact⟨z,hg⟩⟩),(P.he (.inl e) w).1 (hk ▸ b0)⟩)
    | inr p=>
       have hp:w=p.1:=Z2.1 ((P.he (.inr p) w).1 (hk ▸ b0));cases p;dsimp only at hp;subst hp
       exact Zp _ (Y.2 ⟨Z0 _,_,by have : f=pS w _:=Jb hk.symm;subst this;exact⟨z,hg⟩⟩)
   .
    intro ca;rcases Y9.1 ca with b1 | hwS
    .
     obtain⟨e,b6,ae⟩:=Zk.1 b1;rcases Y9.1 b6 with b7 | heB
     . exact Zc (Zk.2 ⟨e,b7,ae⟩) (Y0.1 hw).2
     . obtain⟨he,_,z,hg⟩:=Y.1 heB;exact⟨S.eg ⟨(pE ⟨e,he⟩,i),z⟩,hg,(S.hR ⟨(i,P.emb w),hv⟩ _).2 ⟨rfl,(P.he (.inl ⟨e,he⟩) w).2 ae⟩⟩
    . obtain⟨j,z,hg⟩:=(Y.1 hwS).2;exact⟨S.eg ⟨(pS w j,i),z⟩,hg,(S.hR ⟨(i,P.emb w),hv⟩ _).2 ⟨rfl,ah w j⟩⟩
  have cn:#(A\(N i).verts)=#(sV i A\Vn):=by rw[sdiff_eq_filter (s₁:=sV i A),EO bo (P:=(·∉(N i).verts)) λ w=>(ck w).not];congr 1;ext w;simp only[Y0,Y];exact⟨λ⟨hA,hwn⟩=>⟨⟨hA,λ hm=>hwn (Zg _ (biUnion_subset_biUnion_of_subset_left _ W4 hm))⟩,hwn⟩,λ⟨⟨hA,_⟩,hwn⟩=>⟨hA,hwn⟩⟩
  have h1:=Y1 A (VM i);rify at h1;have h2:=(AC (A:=A∩VM i) Y5).trans (bs i);have hc:=Yb.1 (bc (sV i A) (Zg _ (Zg _ (Z9.2 ⟨(i,A),Ym.2 ⟨Z0 _,hA⟩,rfl⟩))));rw[<- cn,Z7 _ bo,card_attach] at hc;have bj:max (#(A\VM i):J) D<=n:=max_le (B8 _) (by exact_mod_cast bw)
  have bv:(D:J)<=n:=(by exact_mod_cast bw);have bi:=Y7 (α:=J) #(A∩VM i)
  exact Yb.2 ⟨by nlinarith only[hc.1,h1,h2,bi,bj,aj,ai,a8,ak,bv,d],by nlinarith only[hc.2,h1,h2,bi,bj,aj,ai,a8,ak,bv,d]⟩
 .
  intro w
  have hu:#{e∈B.m3 w|∀ i,e∉(N i).edges}=#(sB w\Vn):=by rw[sdiff_eq_filter,EO (bg w) (P:=λ e=>∀ i,e∉(N i).edges) λ e=>(bn e.1 (Y.1 e.2).1).not.trans not_exists]
  have hc:=(Yb.1 (bc (sB w) (Zg _ (Zp _ (Y4 _ (Z0 w)))))).2;rw[<- hu,bm w] at hc;linarith only[hc,aq _ ((by exact_mod_cast Nat.le_add_right _ (o.sing w) : (B.deg w:J)<=o.deg w).trans (af w).2)]
 .
  intro w
  have aw:F (sB w) (sS w):=Za.2 λ _ h1 h2=>by obtain⟨_,_,rfl⟩:=Z9.1 h1;obtain⟨_,_,h'⟩:=Z9.1 h2;exact Sum.inl_ne_inr (P.l.injective (Z8 Ju (S.eL.injective h'.symm)))
  have bl:#(sT w)=o.deg w:=by rw[Zj aw,bm w,Z7 _ (ba w)];simp[C5.deg,B]
  have cl:#(sB w∩Vn)=#{e∈B.m3 w|∃ i,e∈(N i).edges}:=by rw[<- filter_mem_eq_inter];exact EO (bg w) λ e=>bn e.1 (Y.1 e.2).1
  have b4:=Y1 (sT w) Vn;rw[bl,union_inter_distrib_right,Zj (aw.mono Zq Zq),cl,bk w] at b4;rify at b4;have hc:=(Yb.1 (bc (sT w) (Zp _ (Y4 _ (Z0 w))))).2;rw[bl] at hc;linarith only[b4,hc,aq _ (af w).2]
set_option maxHeartbeats 800000 in
lemma DC{r:ℕ}(hr:2<=r) :∃ b1:ℕ,∀(n a k:ℕ),b1<=n->Y3 n<=a->a<=n->2*a<=k->k<=4*n ->∀(H:Af n),(∀ e∈H.edges,#e<=r)->(∀ v:Fin n,H.deg v<=a) ->∀(f9:O (Fin n)->O (Fin k)),(∀ e∈H.edges,#(f9 e)<=a/5) ->∃ a1:O (Fin n)->Fin k,(∀ e∈H.edges,a1 e∉f9 e)/\(∀ x∈H.edges,∀ t∈H.edges,x≠t->a1 x=a1 t->F x t):=by
 have al:(0:J) < r:=(by norm_cast;omega);have ao:(2:J)<=r:=by exact_mod_cast hr
 have aa:(0:J) < 1/(20*(r:J)):=(by positivity);have ad:1/(20*(r:J)) < 1:=(div_lt_one (by positivity)).2 (by linarith only[ao])
 obtain⟨a7,a4,De,b5⟩:=Gx (by omega : 2<=r+1) aa ad aa ad.le
 let Dm:=max (max De (⌈2/a7⌉₊+10)) (max (1000*r*r) 1000);refine⟨Dm*Dm+1,λ n a k hn bq c1 bv bw H aq an f9 az=>?_⟩;obtain⟨ac,b3⟩:=Iu hn bq;have bb:1000<=a:=(Yj _ _).trans ((Yj _ _).trans ac);have ah:1000*r*r<=a:=(Yp _ _).trans ((Yj _ _).trans ac);let m:=a+a/3;let o:=a/2;let i:=a+a/10;have c0:m+o<=k:=(by dsimp only[m,o];omega);let y:Fin m ↪ Fin k:=⟨λ c=>⟨c.val,by omega⟩,λ _ _ h=>Ja (Fin.mk.inj h)⟩
 let a0:O (Fin k):=(I:O (Fin o)).image λ j=>⟨m+j.val,by omega⟩
 have ba:F (I.image y) a0:=Za.2 λ _ h1 h2=>by obtain⟨_,_,rfl⟩:=Z9.1 h1;obtain⟨_,_,br⟩:=Z9.1 h2;have:=Fin.mk.inj br;omega
 have bt:#a0=o:=by rw[Z7 _ (λ _ _ h=>Ja (by have:=Fin.mk.inj h;omega))];simp
 obtain⟨b⟩:=Fd hr (by omega : 2<=a) H (λ v=>a-H.deg v) aq
 have b0:∀ u,b.H₁.deg u<=a:=λ u=>by
  by_cases hu : ∃ v,b.emb v=u
  . obtain⟨v,rfl⟩:=hu;rw[b.hdO v];have:=an v;omega
  . push Not at hu;exact (b.hdD u hu).2
 have b4:∀ e':O (Fin b.N),∃ L:O (Fin m),#L=i/\∀ e:{e // e∈H.edges},b.l (.inl e)=e'->∀ c∈L,y c∉f9 e.1:=λ e'=>by
  by_cases am : ∃ e : {e // e∈H.edges},b.l (.inl e)=e'
  .
   obtain⟨e0,bj⟩:=am
   have bk:i<=#(I.filter λ c:Fin m=>y c∉f9 e0.1):=by
    have hb:#(I.filter (y ·∈f9 e0.1))<=#(f9 e0.1):=by rw[<- Z7 _ y.injective];exact Zf λ _ hc=>let ⟨_,ha,e⟩:=Z9.1 hc;e ▸ (Y.1 ha).2
    have ht:=Zo (s:=(I:O (Fin m))) (y ·∈f9 e0.1);simp only[Y2,Zt] at ht;have:=az e0.1 e0.2;dsimp only[i,m] at *;omega
   obtain⟨L,bp,a9⟩:=Yi bk;exact⟨L,a9,λ e h c hc=>by rw[Sum.inl.inj (b.l.injective (h.trans bj.symm))];exact (Y.1 (bp hc)).2⟩
  .
   push Not at am;obtain⟨L,_,a9⟩:=Yi (by simp[i,m];omega : i<=#(I:O (Fin m)))
   exact⟨L,a9,λ e h=>Zc h (am e)⟩
 choose L_of a9 hLo using b4
 let S:=JC hr b.H₁ b.hc (λ _ _=>True) (λ e c=>c∈L_of e) (λ _ _ _ _ _ _=>trivial);have ag:∀ e,S.H.deg (S.eL e)=i:=λ e=>by rw[S.hdL e];convert a9 e.1;ext c;simp
 have af:∀ v,S.H.deg v<=i:=λ v=>by
  rcases S.hvc v with ⟨e,rfl⟩ | ⟨p,rfl⟩
  . exact (ag e).le
  . rw[S.hdR p];dsimp only[i];exact (Zf (Zh _ _)).trans ((b0 p.1.2).trans (Nat.le_add_right _ _))
 obtain⟨d⟩:=Fd (by omega : 2<=r+1) (by omega : 2<=i) S.H (λ v=>i-S.H.deg v) (λ e he=>(S.hc e he).le)
 have z:a<=i:=Nat.le_add_right _ _;have ab:(0:J) < i:=(by norm_cast;omega);have a5:(1:J)<=i:=by norm_cast;omega
 have bs:(a:J)<=i:=(by exact_mod_cast z);have ap:(n:J)<=(i:J)^2:=b3.trans (by gcongr)
 have b6:∀ u,(1-a7)*i<=d.H₁.deg u/\(d.H₁.deg u:J)<=(1+a7)*i:=by
  have h1:(1:J)<=a7*i:=by have a8:⌈2/a7⌉₊<=i:=(by have:=((Yj _ _).trans ((Yp _ _).trans ac)).trans z;omega);linarith only[(Ze a4).1 ((W1 _).trans (by exact_mod_cast a8 : (⌈2/a7⌉₊ : J)<=i))]
  intro u;by_cases hu : ∃ v,d.emb v=u
  . obtain⟨v,rfl⟩:=hu;rw[d.hdO v,Nat.add_sub_of_le (af v)];exact⟨by nlinarith only[a4,ab],by nlinarith only[a4,ab]⟩
  .
   push Not at hu;obtain⟨aw,ax⟩:=d.hdD u hu;rify [show 1<=i by omega] at aw;rify at ax
   exact⟨by linarith only[aw,h1],by nlinarith only[ax,a4,ab]⟩
 have bo:(d.N:J)<=(i:J)^10:=by
  have bu:r+2<=a:=(by nlinarith only[ah,hr]);have aj:50*(r:J)<=i:=by norm_cast;nlinarith only[ah,hr,z]
  have bz:(b.N:J)<=(i:J)^5:=by
   have h1:=b.N_le (A:=n*a) (B:=2*a) (by rw[Zb rfl λ v _=>Nat.add_sub_of_le (an v)];simp) (by omega)
   rify at h1
   calc
    (b.N:J)<=n+4*r*n*(a:J)^2:=by linarith only[h1]
    _ <=(i:J)^2+4*r*(i:J)^2*(i:J)^2:=by gcongr
    _ <=(1+4*(r:J))*(i:J)^4:=by nlinarith only[pow_le_pow_right₀ a5 (show 2<=4 by omega)]
    _ <=i*(i:J)^4:=by gcongr;linarith only[aj,ao]
    _ = (i:J)^5:=by ring
  have bx:(S.N:J)<=3*(i:J)^6:=by
   have h1:S.N<=3*a*b.N:=by nlinarith only[S.hN,FJ b.H₁ (by omega) b.hc b0,(by dsimp only[m];omega : m<=2*a)]
   rify at h1;calc (S.N:J)<=3*a*b.N:=h1
    _ <=3*i*(i:J)^5:=by gcongr
    _ = 3*(i:J)^6:=by ring
  have h2:=d.N_le (A:=S.N*i) (B:=2*i) (by rw[Zb rfl λ v _=>Nat.add_sub_of_le (af v)];simp) (by omega)
  rify at h2
  calc
   (d.N:J)<=S.N*(1+4*(r+1)*(i:J)^2):=by linarith only[h2]
   _ <=(3*(i:J)^6)*(12*r*(i:J)^2):=by
     gcongr;nlinarith only[pow_le_pow_right₀ a5 (show 0<=2 by omega),Yd (i:J),ao]
   _ = 36*r*(i:J)^8:=by ring
   _ <=i*(i:J)^8:=by gcongr;linarith only[aj,al]
   _ = (i:J)^9:=by ring
   _ <=(i:J)^10:=pow_le_pow_right₀ a5 (by omega)
 let pE (e:{e // e∈H.edges}):{f // f∈b.H₁.edges}:=⟨b.l (.inl e),b.hm _⟩;let vN e:=d.emb (S.eL (pE e));have b2:Injective vN:=λ _ _ h=>Sum.inl.inj (b.l.injective (Z8 Ju (S.eL.injective (d.emb.injective h))));let Sv v:=(H.m3 v).attach.image λ e=>vN ⟨e.1,(Y.1 e.2).1⟩;obtain⟨Ns,bl,bm,bn⟩:=b5 d.N i (((Yp _ _).trans ((Yp _ _).trans ac)).trans z) bo d.H₁ d.hc b6
  ((I:O (Fin n)).image Sv) ((show (#((I:O (Fin n)).image Sv) : J)<=n by exact_mod_cast Yt.trans (by simp)).trans (ap.trans (pow_le_pow_right₀ a5 (by omega))))
 let Vn:=A5 Ns
 have a8:∀ e:{e // e∈H.edges},vN e∈Vn->∃ c,∃ hc:c∈L_of (pE e).1,d.l (.inl ⟨S.eg ⟨(pE e,c),hc⟩,S.hm _⟩)∈Ns:=λ e hvc=>by
  obtain⟨f,bh,ak⟩:=Zk.1 hvc;obtain⟨k,rfl⟩:=d.hmt f (bl bh) ⟨S.eL (pE e),ak⟩
  cases k with
  | inl g=>
   obtain⟨⟨⟨e',c⟩,hc⟩,hq⟩:=S.hex g.1 g.2;have be:e'=pE e:=(S.hL _ ⟨(e',c),hc⟩).1 (hq.symm ▸ (d.he (.inl g) _).1 ak);subst be;exact⟨c,hc,by rwa[show (⟨S.eg ⟨(pE e,c),hc⟩,S.hm _⟩ : {f // f∈S.H.edges})=g from Jb hq]⟩
  | inr p=>have h0:S.H.deg p.1=i:=(Z2.1 ((d.he (.inr p) _).1 ak)) ▸ ag (pE e);have:=p.2.isLt;omega
 let Hl:=H.sub {e∈H.edges|¬ ∃ h:e∈H.edges,vN ⟨e,h⟩∈Vn} (Zh _ _)
 have b9:∀ v,Hl.deg v*r < o-a/5:=λ v=>by
  have ay:Injective λ e:{e // e∈H.m3 v}=>vN ⟨e.1,(Y.1 e.2).1⟩:=λ _ _ h=>Jb (Subtype.mk.inj (b2 h))
  have bg:Hl.deg v=#(Sv v\Vn):=by
   rw[sdiff_eq_filter,EO ay (P:=λ e=>¬ ∃ h:e∈H.edges,vN ⟨e,h⟩∈Vn)
    λ e=>⟨λ h ⟨_,h'⟩=>h h',λ h h'=>h ⟨(Y.1 e.2).1,h'⟩⟩]
   unfold Af.deg Af.m3 Hl Af.sub;congr 1;ext e;simp only[Y];tauto
  have hc:=(Yb.1 (bn (Sv v) (Y4 _ (Z0 v)))).2;have hdL:(#(H.m3 v):J)<=i:=(by exact_mod_cast (an v).trans z);rw[<- bg,Z7 _ ay,card_attach,max_eq_right hdL] at hc
  have av:=Zi (show (Hl.deg v:J)<=1/(10*(r:J))*i by linarith only[hc,Z3 hdL aa.le,show 1/(20*(r:J))*i+1/(20*(r:J))*i=1/(10*(r:J))*i by ring]) al.le
  rw[show 1/(10*(r:J))*i*r=(i:J)/10 by field_simp [al.ne']] at av
  have ai:i < 10*(o-a/5):=by dsimp only[i,o];omega
  rify [show a/5<=o by dsimp only[o];omega] at ai ⊢;linarith only[av,ai]
 obtain⟨a6,ae,b8⟩:=JY (by omega : 0 < k) Hl (λ e he=>aq e (Zh _ _ he)) f9 a0 (λ e he v _=>by have:=b9 v;have:=Y1 a0 (f9 e);have:=Zf (Y5 (s₁:=a0) (s₂:=f9 e));have:=az e (Zh _ _ he);omega) Hl.edges Subset.rfl
 let a1 e:=if h : ∃ he : e∈H.edges,vN ⟨e,he⟩∈Vn then y (a8 ⟨e,h.1⟩ h.2).choose else a6 e
 have ar:∀ c e,e∈H.edges->¬ (∃ h:e∈H.edges,vN ⟨e,h⟩∈Vn)->y c≠a6 e:=λ c e he bf bi=>
  Za.1 ba (Y4 _ (Z0 c)) (bi ▸ (ae e (Y.2 ⟨he,bf⟩)).1)
 refine⟨a1,λ e he=>?_,λ x a3 t a2 au hc=>?_⟩
 .
  dsimp only[a1];split_ifs with h
  . exact hLo _ ⟨e,he⟩ rfl _ (a8 ⟨e,he⟩ h.2).choose_spec.1
  . exact (ae e (Y.2 ⟨he,h⟩)).2
 .
  dsimp only[a1] at hc;split_ifs at hc with ha1 ha2 ha2
  .
   have b7:=y.injective hc;have s1:=(a8 ⟨x,a3⟩ ha1.2).choose_spec;have s2:=(a8 ⟨t,a2⟩ ha2.2).choose_spec
   exact Za.2 λ w bd bc=>Za.1 (bm _ s1.2 _ s2.2 λ h=>
     au (Z8 Ju (Sum.inl.inj (b.l.injective (Z8 Ju (Z8 (λ q=>q.1.1) (S.eg.injective (Z8 Ju (Sum.inl.inj (d.l.injective h))))))))))
    ((d.he (.inl _) _).2 ((S.hR ⟨(_,b.emb w),trivial⟩ _).2 ⟨rfl,(b.he (.inl ⟨x,a3⟩) w).2 bd⟩))
    ((d.he (.inl _) _).2 ((S.hR ⟨(_,b.emb w),trivial⟩ _).2 ⟨b7.symm,(b.he (.inl ⟨t,a2⟩) w).2 bc⟩))
  . exact Zc hc (ar _ t a2 ha2)
  . exact Zc hc.symm (ar _ x a3 ha1)
  . exact b8 x (Y.2 ⟨a3,ha1⟩) t (Y.2 ⟨a2,ha2⟩) au hc
abbrev BH n:=O (A6 n)
abbrev Bf:=@AC
abbrev Do:=@BF
abbrev Kk:=@B0
abbrev Bj:=@Wv
abbrev EJ:=@Wn
abbrev AO:=@Za
abbrev G6:=@disjoint_sdiff_self_right
abbrev Ij{α}[W2 α]:=@Z0 α _
abbrev Bm:=@List.mem_toFinset
abbrev EM:=@List.toFinset_append
abbrev GX:=@List.nodup_append
abbrev Fr:=@List.length_drop
abbrev HJ:=@List.mem_of_mem_take
abbrev HL:=@List.drop_sublist
abbrev Ki:=@List.take_sublist
abbrev HK:=@List.getElem_append_right
abbrev IG:=@List.getElem_drop
abbrev CC{α}{s:O α}{p:α->Prop}[Zs p]:=@Zh α p _ s
abbrev AG:=@Yq
abbrev EI:=@W4
abbrev Kh:=@Q3
abbrev Ho:=@Wg
abbrev Im{α}[Z5 α]{a:α}{s:O α}:=@Je α _ a s
abbrev Cx:=@Zr
abbrev DW:=@div_le_div_iff₀
abbrev Gy:=@pow_le_pow_left₀
abbrev GW:=@le_sqrt_of_sq_le
abbrev HI:=@le_of_mul_le_mul_right
abbrev Da:=@Yd
abbrev HG:=@Wk
abbrev Ag:=@Y0
abbrev Ek:=@Yh
lemma B9{α}{s:O α}{p:α->Prop}[Zs p]{a}(h:a∈s.filter p):a∈s:=(A0.1 h).1
lemma Dk{α}[Z5 α]{s t:O α}{a}(h:a∈s\t):a∉t:=(Ag.1 h).2
lemma G3{α}[Z5 α]{a:α}{s t:O α}:a∈s->a∈s∪t:=Zg t
lemma D3{α}[Z5 α]{a:α}{s t:O α}:a∈t->a∈s∪t:=Zp s
lemma G4{α β}[Z5 β](f:α->β){a:α}{s:O α}:a∈s->f a∈s.image f:=Y4 f
lemma D4(k:ℕ):(0:J)<=k:=Y7 k
lemma CB{a b:ℕ}(h:a<=b):(a:J)<=b:=J6.2 h
lemma DV{a:ℕ}(h:0 < a):(0:J) < a:=J9.2 h
lemma LX{a b:ℕ}(h:a < b):(a:J) < b:=X1.2 h
lemma LO{a:ℕ}(h:(0:J) < a):0 < a:=J9.1 h
lemma IZ{a b:ℕ}(h:(a:J) < b):a < b:=X1.1 h
lemma Kj{a b:ℕ}(h:(a:J)<=b):a<=b:=J6.1 h
lemma Lk{a:ℕ}(h:2<=a):(2:J)<=a:=by exact_mod_cast h
abbrev HN{n}(H:Af n)(r:ℕ):=H.edges.filter λ e=>#e<=r
abbrev HO{n}(H:Af n)(r:ℕ):=H.edges.filter λ e=>r < #e
abbrev G5{n}(H:Af n)(t:J):=H.edges.filter λ e=>t<=#e
def Bn{n Q}(E:BH n)(c:A6 n->Fin Q):Prop:=∀ b∈E,∀ a∈E,b≠a->c b=c a->F b a
def AH{n}(S:BH n)(e:A6 n):BH n:=S.filter λ f=>(e∩f).Nonempty
def AU{n}(L:List (A6 n))(j:ℕ)(e:A6 n):BH n:=AH (L.take j).toFinset e
def Am{n Q}(E:BH n)(a:A6 n->Fin Q)(c:Fin Q):BH n:=E.filter λ e=>a e=c
def At{n Q}(E:BH n)(a:A6 n->Fin Q)(c:Fin Q):J:=#(A5 (Am E a c))
def Cv{n k}(E:BH n)(a:A6 n->Fin k)(α:J):Prop:=∀ c,#(Am E a c)<=1\/At E a c<=α*n
lemma DU{n Q}{E:BH n}{c:A6 n->Fin Q}:Bn E c↔AD E Q c:=⟨λ h _ a _ b d f e=>Zy.2 f (h _ a _ b d e),λ h _ a _ b d e=>not_not.1 λ g=>h _ a _ b d (Zy.1 g) e⟩
lemma IX{n Q}{S:BH n}{d:A6 n->Fin Q}(h:Bn S d)(c):Aq (Am S d c):=λ _ a _ b e=>h _ (B9 a) _ (B9 b) e ((A0.1 a).2.trans (A0.1 b).2.symm)
lemma Ik{x:J}{n:ℕ}(h:ceil x<=n):x<=n:=(W1 x).trans (CB h)
lemma Dn{a b:J}{n:ℕ}(c:0 < b)(h:ceil (a/b)<=n):a<=n*b:=(Bx c).1 (Ik h)
lemma Il(x:J):x-1<=(floor x:J):=by linarith only[Nat.lt_floor_add_one x]
lemma DJ{α β}[Z5 β](A:O α)(f:α->β):(#(A.image f):J)<=#A:=CB Yt
lemma Ih{α}[Z5 α](A B:O α):(#A:J)-#B<=#(A\B):=by have h:=Kk (Zq (s₁:=A) (s₂:=B));rw[sdiff_inter_self_left] at h;linarith only[h,Bf (Y5 (s₁:=A) (s₂:=B))]
lemma IV{α}[Z5 α]{Q}(A:O (Fin Q))(B:O α)(f:α->Fin Q) :(Q:J)-#A-#B<=#((I\A)\B.image f):=by have h:=Ih (I:O (Fin Q)) A;simp only[Y2,Zt] at h;linarith only[Ih (I\A) (B.image f),h,DJ B f]
lemma K3{n k}{S:BH n}{B:J}(c:0<=B)(b:#S<=k)(a:∀ e∈S,(#e:J)<=B):(#(A5 S):J)<=k*B:=(show (#(A5 S) : J)<=∑ e∈S,(#e:J) by exact_mod_cast W6).trans ((Ax a).trans (AS (CB b) c))
lemma Fc{n Q}{A B:BH n}{d c:A6 n->Fin Q}(j:Bn A d)(i:Bn B c)(p : ∀ e∈B,c e∉(AH A e).image d) : Bn (A∪B) λ e=>if e∈A then d e else c e:=by
 have g:∀ a∈A,∀ b∈B,d a=c b->F a b:=λ a s b r f=>
  by_contra λ h=>p b r (Z9.2 ⟨a,A0.2 ⟨s,Wj a b ▸ Zy.1 h⟩,f⟩)
 intro l u k t q f;by_cases o : l∈A <;> by_cases m : k∈A <;> simp only[o,m,↓reduceIte] at f
 . exact j _ o _ m q f
 . exact g _ o _ (by simp_all) f
 . exact (g _ m _ (by simp_all) f.symm).symm
 . exact i _ (by simp_all) _ (by simp_all) q f
lemma CO{n Q}{E:BH n}{a:A6 n->Fin Q}{c}(h:∀ e∈E,a e≠c):Am E a c=∅:=filter_eq_empty_iff.2 h
lemma DO{n Q}{A B:BH n}(d:F A B)(b a:A6 n->Fin Q)(c) :Am (A∪B) (λ e=>if e∈A then b e else a e) c=Am A b c∪Am B a c:=by ext e;by_cases h : e∈A <;> simp[Am,h,λ f=>AO.1 d f]
lemma FI{n Q}{A B:BH n}(d:F A B)(b a:A6 n->Fin Q)(c) :At (A∪B) (λ e=>if e∈A then b e else a e) c<=At A b c+At B a c:=by unfold At;rw[DO d];simpa[A5,union_biUnion] using Do (A5 (Am A b c)) (A5 (Am B a c))
lemma El{n Q}{E:BH n}{a:A6 n->Fin Q}{α B:J}(h:Cv E a α)(b:α*n<=B)(j:0<=B)
 {c} (f:∀ e∈E,a e=c->(#e:J)<=B):At E a c<=B:=by
 rcases h c with i | hc
 .
  rcases (Am E a c).eq_empty_or_nonempty with g | ⟨e,d⟩
  . simpa[At,g,A5] using j
  .
   rw[At,(eq_of_subset_of_card_le (HG.2 d) (by simpa using i)).symm,show A5 ({e} : BH n)=e by simp[A5]]
   exact f e (B9 d) (A0.1 d).2
 . exact hc.trans b
lemma JB{n Q}{E:BH n}{a:A6 n->Fin Q}{α:J}(f:Cv E a α){e}(c:e∈E)(b:α*n < #e) :#(Am E a (a e))=1:=by
 rcases f (a e) with g | hc
 . exact Qf g (Zv.2 ⟨e,A0.2 ⟨c,rfl⟩⟩)
 . linarith only[b,hc,show (#e:J)<=At E a (a e) from Bf λ _ d=>BN.2 ⟨e,A0.2 ⟨c,rfl⟩,d⟩]
lemma HF{n}{A B:BH n}(h:A⊆B):vol n A<=vol n B:=Yk (CB (sum_le_sum_of_subset h)) (D4 _)
lemma G0{n}(H:Af n){A B:BH n}(c:A⊆H.edges)(b:B⊆H.edges)(a:F A B) :vol n A+vol n B<=1:=by rw[<- Af.mj a];exact H.mi (Ho c b)
lemma Fs{n r}{W:BH n}(c:1<=r)(d:2<=n)(a:∀ e∈W,r<=#e) :(#W:J)*(r*((r:J)-1))<=vol n W*n^2:=by
 have f:#W*(r*(r-1))<=2*m7 W:=by unfold m7;rw[Yz,<- smul_eq_mul,<- Ys];exact Zl λ e b=>by rw[BA];exact Nat.mul_le_mul (a e b) (Nat.sub_le_sub_right (a e b) 1)
 exact (by simpa[Yf c] using CB f : (#W:J)*(r*((r:J)-1))<=2*m7 W).trans
  (by unfold vol;rw[div_mul_eq_mul_div,Cx (DV (Nat.choose_pos d))];nlinarith only[C1 n,D4 (m7 W)])
lemma HM{n}(H:Af n){A B:A6 n}(p:F A B){S:BH n}(l:S⊆H.edges)(b:∀ e∈S,(e∩A).Nonempty)(d:∀ e∈S,(e∩B).Nonempty):#S<=#A*#B:=by
 rcases S.eq_empty_or_nonempty with rfl | ⟨c,a⟩;· simp
 let v:=(b c a).choose;rw[<- Yx];refine Bt (λ e=>if h : e∈S then ((b e h).choose,(d e h).choose) else (v,v))
  (λ e j=>by simp only[Zz j];exact Ym.2 ⟨(AX.1 (b e j).choose_spec).2,(AX.1 (d e j).choose_spec).2⟩)
  λ _ g _ f i=>by simp only[Zz g,Zz f,Prod.mk.injEq] at i;have G3:=AX.1 (b _ g).choose_spec;have k:=AX.1 (d _ g).choose_spec;have D3:=AX.1 (i.1 ▸ (b _ f).choose_spec);have m:=AX.1 (i.2 ▸ (d _ f).choose_spec);by_contra o;exact AO.1 p G3.2 (card_le_one.1 (H.linear _ (l g) _ (l f) o) _ (AX.2 ⟨G3.1,D3.1⟩) _ (AX.2 ⟨k.1,m.1⟩) ▸ k.2)
lemma IW{α}(L:List α){k}(a:k<=L.length)(j):L.take (k+j)=L.take k ++ (L.drop k).take j:=by
 conv_lhs=>rw[<- List.take_append_drop k L]
 rw[List.take_append,List.take_of_length_le (by rw[List.length_take_of_le a];omega),List.length_take_of_le a,Nat.add_sub_cancel_left]
lemma Fq{α}[Z5 α]{L:List α}(a:L.Nodup)(k) :(L.take k).toFinset∪(L.drop k).toFinset=L.toFinset/\F (L.take k).toFinset (L.drop k).toFinset:=by rw[<- List.take_append_drop k L,GX] at a;exact⟨by rw[<- EM,List.take_append_drop],AO.2 λ e c b=>a.2.2 e (Bm.1 c) e (Bm.1 b) rfl⟩
lemma HH{n}{L P:List (A6 n)}{k}(c:L.Nodup)(h:k<=L.length)(i:P.Nodup)(d:P.toFinset=(L.take k).toFinset) :P.length=k/\(P ++ L.drop k).Nodup/\(P ++ L.drop k).toFinset=L.toFinset/\(P ++ L.drop k).length=L.length/\∀ j (l:j < (P ++ L.drop k).length) (m:j < L.length),k<=j->AU (P ++ L.drop k) j (P ++ L.drop k)[j]=AU L j L[j]:=by
 have e:P.length=k:=by have:=Z8 Finset.card d;rwa[List.toFinset_card_of_nodup i,List.toFinset_card_of_nodup (c.sublist (Ki k L)),List.length_take_of_le h] at this
 have g:=Fq c k
 refine⟨e,GX.2 ⟨i,c.sublist (HL _ _),λ _ a _ b q=>by subst q;exact AO.1 g.2 (d ▸ Bm.2 a) (Bm.2 b)⟩,
  by rw[EM,d];exact g.1,by simp[e];omega,λ j l m f=>?_⟩
 unfold AU
 rw[show (P ++ L.drop k)[j]=L[j] by rw[HK (by omega),IG];congr 1;omega,show ((P ++ L.drop k).take j).toFinset=(L.take j).toFinset by rw[show (P ++ L.drop k).take j=P ++ (L.drop k).take (j-k) by rw[List.take_append,List.take_of_length_le (by omega),e],show L.take j=L.take k ++ (L.drop k).take (j-k) by simpa[Nat.add_sub_cancel' f] using IW L h (j-k),EM,EM,d]]
lemma EN{n}(L:List (A6 n))(f:L.Nodup)(p:A6 n->Bool) :(L.filter p).Nodup/\(L.filter p).toFinset=L.toFinset.filter (λ e=>p e=true)/\∀ j (b:j < (L.filter p).length),∃(i:ℕ) (c:i < L.length),L[i]=(L.filter p)[j]/\AU (L.filter p) j (L.filter p)[j]⊆AU L i L[i]:=by
 have m:∀(l:List (A6 n)) j (b:j < (l.filter p).length),∃(i:ℕ) (_:i < l.length),l[i]=(l.filter p)[j]/\∀ x∈(l.filter p).take j,x∈l.take i:=λ l=>by
  induction l with
  | nil=>intro j b;simp at b
  | cons a t ih=>
   intro j b;cases h : p a <;> simp only[List.filter_cons,h,Bool.false_eq_true,↓reduceIte] at b ⊢
   . obtain⟨i,c,g,s⟩:=ih j b;exact⟨i+1,Nat.succ_lt_succ c,g,λ x d=>List.mem_cons_of_mem a (s x d)⟩
   .
    cases j with
    | zero=>exact⟨0,Nat.succ_pos _,rfl,by simp⟩
    | succ k=>
     obtain⟨i,c,g,s⟩:=ih k (Nat.lt_of_succ_lt_succ b)
     exact⟨i+1,Nat.succ_lt_succ c,g,λ x d=>(Qt.1 d).elim (· ▸ List.mem_cons_self) λ h=>List.mem_cons_of_mem a (s x h)⟩
 refine⟨f.filter p,by ext e;simp,λ j b=>?_⟩
 obtain⟨i,c,g,s⟩:=m L j b;exact⟨i,c,g,λ _ h=>A0.2 ⟨Bm.2 (s _ (Bm.1 (B9 h))),g ▸ (A0.1 h).2⟩⟩
lemma Hq{n}{L:List (A6 n)}{k j}(a:k<=L.length){e:A6 n}:AU (L.drop k) j e⊆AU L (k+j) e:=λ _ h=>
 A0.2 ⟨Bm.2 (by rw[IW L a j];exact List.mem_append_right _ (Bm.1 (B9 h))),(A0.1 h).2⟩
lemma F9{n}{L:List (A6 n)}{k j}{e:A6 n}{a S U:BH n}(d:a⊆AU L (k+j) e)(c:S⊆(L.take k).toFinset∪U)(b:F a (AH S e)):(#a:J)+#(AH S e)<=#(AU L (k+j) e)+#U:=by
 rw[<- J5,<- Zj b]
 exact (Bf (Ho (d.trans EI) λ _ h=>(BC.1 (c (B9 h))).elim
  (λ f=>G3 (A0.2 ⟨Bm.2 ((List.take_sublist_take_left (by omega : k<=k+j)).subset (Bm.1 f)),(A0.1 h).2⟩)) D3)).trans (Do _ _)
lemma JA{n}{L:List (A6 n)}{k j}{S U:BH n}(b:k<=L.length)(a:j < (L.drop k).length)(d:F (L.drop k).toFinset S)(e:S⊆(L.take k).toFinset∪U) :(#(AU (L.drop k) j (L.drop k)[j]) : J)+#(AH S (L.drop k)[j])<=#(AU L (k+j) (L[k+j]'(by rw[Fr] at a;omega)))+#U:=by
 have c : L[k+j]'(by rw[Fr] at a;omega)=(L.drop k)[j]:=IG.symm
 rw[c];exact F9 (Hq b) e (d.mono (λ _ h=>Bm.2 (HJ (Bm.1 (B9 h)))) CC)
lemma IY{n}(H:Af n){e:A6 n}(he:e∈H.edges){α₁ α₂ τ:J}(u:0 < α₁)(o:0<=α₂)(hr:1+α₂ < #e)
 {F₁ F₂:BH n} (hd:F F₁ F₂) (m:F₁⊆AH (H.edges.erase e) e) (l:F₂⊆AH (H.edges.erase e) e)
 (z:∀ f∈F₁,(1+α₁)*#e<=#f) (y:∀ f∈F₂,(#e:J)/(1+α₂)<=#f) (a1:(1-τ)*n<=(#F₁:J)+#F₂) :
 (#F₁:J)<=(τ+(1+α₂)*(1+α₂*#e)/((#e:J)-1-α₂))*n/α₁:=by
 set r:=#e;set d:=(r:J)-1-α₂;set i:J:=(#F₁:J);set g:J:=(#F₂:J);have k:(0:J) < r:=by linarith only[hr,o]
 have t:∀ f∈F₁∪F₂,f∈H.edges/\f≠e/\(e∩f).Nonempty:=λ _ j=>by obtain⟨a,b⟩:=A0.1 (Ho m l j);exact⟨(Ek.1 a).2,(Ek.1 a).1,b⟩
 have hs:∑ f∈F₁∪F₂,(#f-1)<=r*(n-r):=by
  have a0:Set.PairwiseDisjoint ((F₁∪F₂:BH n):Set (A6 n)) λ f=>(e∩f) ×ˢ (f\e):=λ _ a _ b x=>
   AO.2 λ p q v=>by simp only[Ym,AX,Ag] at q v;exact q.2.2 (card_le_one.1 (H.linear _ (t _ (Jg.1 a)).1 _ (t _ (Jg.1 b)).1 x) _ (AX.2 ⟨q.1.2,v.1.2⟩) _ (AX.2 ⟨q.2.1,v.2.1⟩) ▸ q.1.1)
  calc
    ∑ f∈F₁∪F₂,(#f-1)=#((F₁∪F₂).biUnion λ f=>(e∩f) ×ˢ (f\e)):=by
     rw[Wr a0];exact Zb rfl λ f j=>by obtain⟨hH,x,hi⟩:=t f j;have u:#(e∩f)=1:=Qf (H.linear e he f hH x.symm) (Zv.2 hi);have s:=Y1 f e;rw[Wj] at s;rw[Yx,u,one_mul];omega
   _ <=#(e ×ˢ (I\e)):=AP λ p w=>by obtain⟨_,_,h⟩:=BN.1 w;simp only[Ym,AX,Ag,Ij,Yc] at h ⊢;exact⟨h.1.1,h.2.2⟩
   _ = r*(n-r):=by rw[Yx,card_sdiff,Q4,Y2,Zt]
 have hr':∑ f∈F₁,((#f:J)-1)+∑ f∈F₂,((#f:J)-1)<=r*((n:J)-r):=by
  have h:=CB hs;rw[Qh hd,J5,Yy,Yy,Ji,Yf ((Yv e).trans_eq (Zt n))] at h
  have c:∀ f9⊆F₁∪F₂,∑ f∈f9,((#f-1:ℕ):J)=∑ f∈f9,((#f:J)-1):=λ _ hF=>
   Zb rfl λ f j=>by have:=H.card_ge_two f (t f (hF j)).1;rw[Yf (by omega),Wh]
  rwa[c F₁ EI,c F₂ Kh] at h
 have hc:((1+α₁)*r-1)*i+(r/(1+α₂)-1)*g<=r*((n:J)-r):=by linarith only[hr',BE (A:=F₁) (f:=λ f=>(#f:J)-1) (c:=(1+α₁)*r-1) λ f j=>by linarith only[z f j],BE (A:=F₂) (f:=λ f=>(#f:J)-1) (c:=r/(1+α₂)-1) λ f j=>by linarith only[y f j]]
 have hm':i+g<=(1+α₂)*r*n/d:=by
  have h:((r:J)/(1+α₂)-1)*(i+g)<=r*n:=by nlinarith only[hc,(div_le_self k.le (by linarith only[o] : (1 : J)<=1+α₂)).trans (by nlinarith only[u,k] : (r:J)<=(1+α₁)*r),D4 #F₁,Da (r:J)]
  rw[show (r:J)/(1+α₂)-1=d/(1+α₂) by dsimp [d];field_simp;ring,div_mul_eq_mul_div,Bx (by linarith only[o])] at h
  exact (Cx (by linarith only[hr])).2 (by linarith only[h])
 have w:(1+α₁)*i+g/(1+α₂)<=n+(1+α₂)*n/d:=HI (by nlinarith only[hc,hm',Da (r:J),show g/(1+α₂)*r=r/(1+α₂)*g by ring,show (1+α₂)*n/d*r=(1+α₂)*r*n/d by ring]) k
 rw[Cx u,Y8];nlinarith only[a1,w,show 1-1/(1+α₂)<=α₂ from (show 1-1/(1+α₂)=α₂/(1+α₂) by field_simp;ring).le.trans (div_le_self o (by linarith only[o])),hm',D4 #F₁,D4 #F₂,o,show (1-1/(1+α₂))*g=g-g/(1+α₂) by ring,show (τ+(1+α₂)*(1+α₂*r)/d)*n=τ*n+(1+α₂)*n/d+α₂*((1+α₂)*r*n/d) by ring]
set_option maxHeartbeats 600000 in
lemma Ii{τ K:J}(g:0 < τ)(ac:τ < 1)(hK:1<=K)(c0:0 < 1-τ-7*Y3 (Y3 τ)/K) :∃ al:ℕ,∀(n:ℕ) (H:Af n),(∀ e∈H.edges,al<=#e) ->∃ L:List (A6 n),L.Nodup/\L.toFinset=H.edges/\((∀ j (hj:j < L.length),(#(AU L j L[j]):J)<=(1-τ)*n)\/∃(k:ℕ) (_:k<=L.length) (r:ℕ) (W:BH n),W⊆(L.take k).toFinset/\2<=r/\(∀ e∈W,r<=#e/\(#e:J)<=(1+3*Y3 (Y3 τ)*K^4)*r)/\(1-τ-7*Y3 (Y3 τ)/K)^2/(1+3*Y3 (Y3 τ)*K^4)<=vol n W/\(∀ j (hj:j < L.length),k<=j->(#(AU L j L[j]):J)<=(1-τ)*n)/\(∀ f∈(L.take k).toFinset,r<=#f)):=by
 let s:=Y3 τ;let q:=Y3 s;let A:=1+K*s;let C:=1+3*q*K^4;let B:=1-τ-7*q/K;let D:=1-τ-2*s/K;have v:0 < s:=Q2.2 g;have af:0 < q:=Q2.2 v;have a5:s < 1:=by simpa only[sqrt_one] using sqrt_lt_sqrt g.le ac
 have b9:q < 1:=by simpa only[sqrt_one] using sqrt_lt_sqrt v.le a5
 have ap:q^2=s:=Jj v.le;have ao:s^2=τ:=Jj g.le;have a0:τ<=s:=by nlinarith only[v,a5,ao]
 have a4:s<=q:=by nlinarith only[af,b9,ap]
 have i:0 < K:=by linarith only[hK]
 have a7:=le_self_pow₀ hK (by norm_num : 4≠0);have ae : (1 : J)<=K^4:=one_le_pow₀ hK
 have b1:0<=A:=by positivity
 have az:0 < C:=by positivity
 refine⟨ceil (100*K^4/τ)+100,λ n H b7=>?_⟩;let GK:ℕ->Prop:=λ k=>∃ L:List (A6 n),L.Nodup/\L.toFinset=H.edges/\k<=L.length/\∀ j (hj:j < L.length),k<=j->(#(AU L j L[j]):J)<=(1-τ)*n;have ah:∃ k,GK k:=⟨H.edges.toList.length,H.edges.toList,nodup_toList _,toList_toFinset _,le_rfl,λ _ hj h=>Zc h (not_le_of_gt hj)⟩;set k:=Nat.find ah;obtain⟨L,a6,a1,hk,aj⟩:GK k:=Nat.find_spec ah
 by_cases c2 : k=0;· exact⟨L,a6,a1,Or.inl λ j hj=>aj j hj (by omega)⟩
 set y:=(L.take k).toFinset;have w:y⊆H.edges:=(a1 ▸ (Fq a6 k).1) ▸ EI;have bu:#y=k:=by rw[List.toFinset_card_of_nodup (a6.sublist (Ki k L)),List.length_take_of_le hk]
 obtain⟨c,m,z⟩:=exists_min_image y Finset.card (Zv.1 (by omega))
 set r:=#c;have c1:=b7 c (w m);have d : (100 : J)<=r:=CB (show 100<=r by omega)
 have hK':100*K^4<=r*τ:=Dn g (by omega)
 have ba:r<=n:=(Yv c).trans_eq (Zt n);have a9 : (0 : J) < n:=DV (by omega)
 have aa:∀ e∈y,(1-τ)*n < #(AH (y.erase e) e):=λ e he=>by
  by_contra bc;push Not at bc;let t:=(y.erase e).toList;let P:=t ++ [e];have ag:t.length=k-1:=by simp[t,Zm he,bu]
  have bv:P.Nodup:=GX.2 ⟨nodup_toList _,List.nodup_singleton _,λ _ a _ b h=>by subst h;exact (Ek.1 (mem_toList.1 a)).1 (List.mem_singleton.1 b)⟩
  obtain⟨_,b3,an,bz,b5⟩:=HH a6 hk bv (show P.toFinset=y by simp[P,t,insert_erase he])
  refine Nat.find_min ah (show k-1 < k by omega) ⟨P ++ L.drop k,b3,an.trans a1,by omega,λ j hj bd=>?_⟩
  rcases eq_or_lt_of_le bd with rfl | hlt
  .
    have hq:P ++ L.drop k=t ++ e :: L.drop k:=List.append_assoc ..;have hg:(P ++ L.drop k)[k-1]=e:=by simp only[hq,HK (by rw[ag]),ag,Nat.sub_self,List.getElem_cons_zero]
    rwa[show AU (P ++ L.drop k) (k-1) (P ++ L.drop k)[k-1]=AH (y.erase e) e by rw[AU,hg];simp[hq,List.take_left' ag,t]]
  . rw[b5 j hj (by omega) (by omega)];exact aj j (by omega) (by omega)
 let W:=y.filter λ f=>(#f:J)<=C*r;let FS:=AH (y.erase c) c;let X:=FS.filter λ e=>(#e:J)<=A*r;have a3:FS⊆y:=CC.trans Im;have a8:FS⊆AH (H.edges.erase c) c:=filter_subset_filter _ (erase_subset_erase _ w)
 have bo:D*n<=#X:=by
  have ay:(#(FS\X):J)=#FS-#X:=Kk CC;have hf:=IY H (w m) (α₁:=K*s) (α₂:=0) (τ:=τ) (F₁:=FS\X) (F₂:=X) (by positivity) le_rfl (by linarith only[d])
   disjoint_sdiff_self_left (AG.trans a8) (CC.trans a8) (λ _ h=>by by_contra hl;exact Dk h (A0.2 ⟨AG h,by linarith only[hl]⟩))
   (λ f h=>by simp only[add_zero,div_one];exact CB (z f (a3 (CC h)))) (by linarith only[ay,aa c m])
  have bh:(τ+(1+0)*(1+0*r)/((r:J)-1-0))/(K*s)<=2*s/K:=by
   simp only[add_zero,zero_mul,sub_zero,one_mul];rw[DW (by positivity) i]
   nlinarith only[(Bx (by linarith only[d])).2 (by nlinarith only[hK',ae,d,g] : (1 : J)<=τ*((r:J)-1)),ao,i]
  have bm:(#(FS\X):J)<=(2*s/K)*n:=hf.trans (by rw[mul_div_right_comm];exact AS bh a9.le)
  linarith only[ay,aa c m,bm]
 have bp:∀ e∈X,(#(AH (y.erase e) e\W):J)<=(6*q/K)*n:=λ e a2=>by
  have ai:=a3 (B9 a2);have ab:=CB (z e ai);have av:=(A0.1 a2).2
  have ad:(#e:J)/2<=(#e:J)-1-K*s:=by nlinarith only[show K*s*τ<=K^4 by nlinarith only[a7,show s*τ<=1 by nlinarith only[a5,ac,g,v],i],hK',g,ab,d]
  let N:=AH (y.erase e) e;let F₁:=N.filter λ f=>(1+K^3*q)*#e<=#f;have ax:N⊆AH (H.edges.erase e) e:=filter_subset_filter _ (erase_subset_erase _ w);have hf:=IY H (w ai) (α₁:=K^3*q) (α₂:=K*s) (τ:=τ) (F₁:=F₁) (F₂:=N\F₁) (by positivity) (by positivity)
   (by linarith only[ad,ab,d]) G6 (CC.trans ax) (AG.trans ax) (λ _ h=>(A0.1 h).2)
   (λ f h=>(Bx (by positivity)).2 (by nlinarith only[av,CB (z f (Im (B9 (AG h)))),b1]))
   (by linarith only[(Kk CC:(#(N\F₁) : J)=#N-#F₁),aa e ai])
  have b8:N\W⊆F₁:=λ f h=>by
   have b4:C*r < #f:=by by_contra hl;exact Dk h (A0.2 ⟨Im (B9 (AG h)),by linarith only[hl]⟩)
   have h1:(1+K^3*q)*A<=C:=by nlinarith only[a4,a7,pow_le_pow_right₀ hK (show 3<=4 by norm_num),show q*s<=q by nlinarith only[af,a5],af,i]
   exact A0.2 ⟨AG h,by nlinarith only[b4,av,h1,d,show 0<=1+K^3*q by positivity]⟩
  have bl:(τ+A*(1+K*s*#e)/((#e:J)-1-K*s))/(K^3*q)<=6*q/K:=by
   have aw:(0:J) < #e:=(by linarith only[ab,d]);have h1:A*(1+K*s*#e)/((#e:J)-1-K*s)<=2*A*(1/#e+K*s):=(Wq (by positivity) (by positivity) ad).trans_eq (by field_simp)
   have hi:(1:J)/#e<=K*s/10:=(Bx aw).2 (by nlinarith only[hK',ae,ab,show τ<=K*s by nlinarith only[hK,a0,v],g,aw])
   have b2:τ+A*(1+K*s*#e)/((#e:J)-1-K*s)<=6*K^2*s:=by nlinarith only[h1,show 2*A*(1/(#e:J)+K*s)<=11/5*A*(K*s) by nlinarith only[hi,b1],show K<=K^2 by nlinarith only[hK],show (K*s)^2<=K^2*s by nlinarith only[Da K,v,a5],a0,v,hK]
   rw[DW (by positivity) i];nlinarith only[b2,i,show 6*q*(K^3*q)=6*K^3*s by rw[<- ap];ring]
  exact (Bf b8).trans (hf.trans (by rw[mul_div_right_comm];exact AS bl a9.le))
 let x:=(W\FS).erase c
 have bn:∀ e∈X,B*n-A*r^2<=#(AH x e):=λ e a2=>by
  have au:=B9 a2;obtain⟨ar,o,am⟩:=A0.1 (a8 au);have be:c∩e={o}:=(eq_of_subset_of_card_le (HG.2 am) (by rw[Q5];exact H.linear c (w m) e (Ek.1 ar).2 (Ek.1 ar).1.symm)).symm
  let NF:=AH (FS.erase e) e;let l:=NF.filter λ f=>o∈f;let p:=NF\l;have ak:NF⊆y:=CC.trans (Im.trans a3)
  have bx:(#l:J)<=n/((r:J)-1):=by
   have h1:=H.mg (W:=l) (CC.trans (ak.trans w)) (λ _ hf=>z _ (ak (B9 hf))) o;rw[filter_true_of_mem λ _ hf=>(A0.1 hf).2] at h1;have hc:=CB (h1.trans (Nat.sub_le n 1));rw[Ji,Yf (by omega : 1<=r),Wh] at hc
   exact (Cx (by linarith only[d])).2 hc
  have bw:(#p:J)<=A*r^2:=by
   have bi:F (e.erase o) (c.erase o):=AO.2 λ _ a b=>(Ek.1 a).1 (Z2.1 (be ▸ AX.2 ⟨(Ek.1 b).2,(Ek.1 a).2⟩))
   have aq:∀{f S'},f∈p->(S'∩f).Nonempty->(f∩S'.erase o).Nonempty:=λ h ⟨u,hu⟩=>
    ⟨u,AX.2 ⟨(AX.1 hu).2,Ek.2 ⟨λ q=>Dk h (A0.2 ⟨AG h,q ▸ (AX.1 hu).2⟩),(AX.1 hu).1⟩⟩⟩
   have hc:=HM H bi (S:=p) (AG.trans (ak.trans w)) (λ _ h=>aq h (A0.1 (AG h)).2) (λ _ h=>aq h (A0.1 (a8 (Im (B9 (AG h))))).2);nlinarith only[show (#p:J)<=(#e:J)*r by exact_mod_cast hc.trans (Nat.mul_le_mul card_erase_le card_erase_le),(A0.1 a2).2,d]
  let N:=AH (y.erase e) e
  have bk:(#N:J)<=#(AH x e)+1+#(N\W)+#l+#p:=by have h4:=Do (AH x e) {c};simp only[Q5,Wh] at h4;linarith only[Bf (show N⊆AH x e∪{c}∪(N\W)∪NF from λ _ h=>by simp only[N,x,NF,AH,BC,Z2,Ag,A0,Ek] at h ⊢;tauto),Do (AH x e∪{c}∪(N\W)) NF,Do (AH x e∪{c}) (N\W),h4,(Kk CC:(#p:J)=#NF-#l)]
  have hi:(2:J)/((r:J)-1)<=q/K:=(DW (by linarith only[d]) i).2 (by nlinarith only[a7,hK',d,a0.trans a4,i,g])
  have b6:(#l:J)+1<=(q/K)*n:=(show (#l:J)+1<=(2/((r:J)-1))*n by linarith only[bx,(one_le_div (by linarith only[d])).2 (by linarith only[CB ba] : (r:J)-1<=n),show (2/((r:J)-1))*n=n/((r:J)-1)+n/((r:J)-1) by ring]).trans (AS hi a9.le)
  linarith only[bk,aa e (a3 au),bp e a2,b6,bw,show B*n=(1-τ)*n-6*q/K*n-(q/K)*n by dsimp [B];ring]
 have bt:∀ f∈x,(#(AH X f):J)<=C*r^2:=λ f hf=>by
  obtain⟨bg,bq⟩:=Ek.1 hf;obtain⟨hW,bb⟩:=Ag.1 bq;have hd:F c f:=Wy.2 (by by_contra hi;exact bb (A0.2 ⟨Ek.2 ⟨bg,B9 hW⟩,W0.2 hi⟩))
  have hc:(#(AH X f):J)<=(#f:J)*r:=by
   exact_mod_cast HM H hd.symm (S:=AH X f) (CC.trans (CC.trans (a3.trans w)))
    (λ _ h=>by simpa[Wj] using (A0.1 h).2) (λ _ h=>by simpa[Wj] using (A0.1 (a8 (B9 (B9 h)))).2)
  nlinarith only[hc,(A0.1 hW).2,d]
 have bj:(#X:J)*(B*n-A*r^2)<=(#x:J)*(C*r^2):=by
  have h:∑ e∈X,#(AH x e)=∑ f∈x,#(AH X f):=by simp_rw [AH,Yo];rw[J4];exact Zb rfl λ _ _=>Zb rfl λ _ _=>by simp[Wj]
  exact (BE bn).trans ((show ∑ e∈X,(#(AH x e) : J)=∑ f∈x,(#(AH X f) : J) by simpa only[Yy] using Z8 ((↑) : ℕ->J) h) ▸ Ax bt)
 have b0:A<=C:=by nlinarith only[Wi a7 a4 v.le (Jp i.le 4),show 0<=q*K^4 by positivity]
 have bs:(#x:J)+#X<=#W:=by
  exact_mod_cast (Zj (AO.2 λ _ a b=>Dk (Ek.1 a).2 (B9 b):F x X)).symm.trans_le
   (AP (Ho (Im.trans AG) λ _ h=>A0.2 ⟨a3 (B9 h),(A0.1 h).2.trans (AS b0 (D4 r))⟩))
 have hv:B^2/C<=vol n W:=by
  have br:D*B*(n:J)^2<=(#W:J)*(C*r^2):=by have h1:(#X:J)*(B*n)<=((#x:J)+#X)*(C*r^2):=(by nlinarith only[bj,Ar (AS b0 (Da (r:J))) (D4 #X)]);nlinarith only[h1,AS bs (show 0<=C*(r:J)^2 by positivity),AS bo (show 0<=B*n by positivity)]
  have bf:B<=D*(1-1/(r:J)):=by
   have hi:1/(r:J)<=q/K:=(DW (by linarith only[d]) i).2 (by nlinarith only[a7,hK',a0.trans a4,d,i])
   have hm:=Wi (show D<=1 by linarith only[g,show 0<=2*s/K by positivity]) hi (by positivity) (by norm_num)
   nlinarith only[hm,Yk (by linarith only[a4] : 2*s<=2*q) i.le,show 0<=q/K by positivity,show 2*q/K=2*(q/K) by ring,show 7*q/K=7*(q/K) by ring]
  rw[Bx az];refine HI ?_ (EJ a9 2)
  have s1:B^2*(n:J)^2<=C*((#W:J)*(r*((r:J)-1))):=by
   rw[<- show (r:J)^2*(1-1/(r:J))=r*((r:J)-1) by field_simp]
   nlinarith only[AS bf (show 0<=B*(n:J)^2 by positivity),AS br (show 0<=1-1/(r:J) by rw[Jx,Jy (by linarith only[d])];linarith only[d])]
  nlinarith only[s1,Fs (W:=W) (by omega : 1<=r) (by omega : 2<=n) λ _ h=>z _ (B9 h),az]
 exact⟨L,a6,a1,Or.inr ⟨k,hk,r,W,Zh _ _,by omega,λ e h=>⟨z e (B9 h),(A0.1 h).2⟩,hv,aj,z⟩⟩
lemma GA{n r Q}{α:J}(i:0 < α)(t:1<=r)(d:0 < n)(H:Af n){S:BH n}(o:S⊆H.edges)(j:∀ e∈S,r+1<=#e){a:A6 n->Fin Q}(p:Bn S a) :(#(I.filter λ c:Fin Q=>α*n<=At S a c):J)<=n/(α*r):=by
 let C:=I.filter λ c : Fin Q=>α*n<=At S a c;have b:=DV (by omega : 0 < r)
 have k:∀ c∈C,α*r*n<=2*(m7 (Am S a c):J):=λ c g=>by
  have h:r*#(A5 (Am S a c))<=2*m7 (Am S a c):=by rw[AZ (IX p c)];unfold m7;rw[Yz,Yz];exact Zl λ e f=>by have:=j e (B9 f);rw[BA,Y8];exact W7 _ (by omega)
  nlinarith only[show (r:J)*At S a c<=2*m7 (Am S a c) by dsimp [At];exact_mod_cast h,(A0.1 g).2,b]
 have m:∑ c∈C,m7 (Am S a c)<=n.choose 2:=by
  have h:=H.mh (W:=C.biUnion (Am S a)) λ _ f=>by obtain⟨_,_,g⟩:=BN.1 f;exact o (B9 g)
  unfold m7 at h ⊢;rwa[sum_biUnion λ _ _ _ _ d=>AO.2 λ _ s q=>d ((A0.1 s).2.symm.trans (A0.1 q).2)] at h
 have l:(#C:J)*(α*r*n)<=(n:J)^2:=by linarith only[BE k,show ∑ c∈C,2*(m7 (Am S a c) : J)=2*∑ c∈C,(m7 (Am S a c) : J) by rw[Yz],(show ∑ c∈C,(m7 (Am S a c) : J)<=n.choose 2 by rw[<- Yy];exact CB m),C1 n]
 rw[Cx (Bj i b)];exact HI (by nlinarith only[l]) (DV d)
lemma Le{n}{α:J}(r:0 < α)(hn:0 < n){M:BH n}(x:Aq M)(p:M.Nonempty) :∃(k:ℕ) (_:1<=k) (f:A6 n->Fin k),(((k-1:ℕ):J)<=2/α)/\Cv M f α:=by
 have hr:∀ M:BH n,Aq M->M.Nonempty->∃(k:ℕ) (_:1<=k) (f:A6 n->Fin k),((k-1:ℕ):J)*(α*n/2)<=#(A5 M)/\Cv M f α:=λ M=>by
  induction hc:#M using Nat.strong_induction_on generalizing M with
  | _ m ih=>
   intro x p
   have hB:∃ B⊆M,B.Nonempty/\(#B<=1\/(#(A5 B):J)<=α*n)/\((M\B).Nonempty->α*n/2 < #(A5 B)):=by
    by_cases w : ∃ e∈M,α*n/2 < #e
    . obtain⟨e,y,z⟩:=w;exact⟨{e},HG.2 y,singleton_nonempty e,Or.inl (by simp),λ _=>by simpa[A5] using z⟩
    .
      push Not at w;let V:=M.powerset.filter λ B=>(#(A5 B):J)<=α*n;obtain⟨d,g⟩:=p;have hv:{d}∈V:=A0.2 ⟨Jd.2 (HG.2 g),by simpa[A5] using (w d g).trans (by linarith only[Bj r (DV hn)])⟩
      obtain⟨B,t,v⟩:=exists_max_image V Finset.card ⟨{d},hv⟩;have c:=Jd.1 (B9 t);refine⟨B,c,Zv.1 (by have:=v {d} hv;rw[Q5] at this;omega),Or.inr (A0.1 t).2,λ⟨e,he⟩=>?_⟩
      have z:α*n < #(A5 (insert e B)):=by by_contra hl;push Not at hl;have:=v (insert e B) (A0.2 ⟨Jd.2 (Wz (AG he) c),hl⟩);rw[Yn (Dk he)] at this;omega
      linarith only[z,w e (AG he),show (#(A5 (insert e B)) : J)<=(#e:J)+#(A5 B) by simpa[A5] using Do e (A5 B)]
   obtain⟨B,c,a1,u,a2⟩:=hB;rcases (M\B).eq_empty_or_nonempty with y | hne'
   . exact⟨1,le_rfl,λ _=>⟨0,by omega⟩,by simp,λ i=>by simpa only[At,show Am M (λ _=>(⟨0,by omega⟩ : Fin 1)) i=B by rw[Subset.antisymm (sdiff_eq_empty_iff_subset.1 y) c];ext e;simp[Am,Fin.eq_zero i]] using u⟩
   .
     obtain⟨l,a3,f',q,o⟩:=ih #(M\B) (by have:=Zn c;have:=Zv.2 a1;omega) (M\B) rfl (DS AG x) hne'
     let f:A6 n->Fin (l+1):=λ e=>if e∈B then Qx l else (f' e).castSucc
     have s:F (A5 B) (A5 (M\B)):=AO.2 λ _ h1 h2=>by obtain⟨_,a,va⟩:=BN.1 h1;obtain⟨_,b,vb⟩:=BN.1 h2;exact AO.1 (x _ (c a) _ (AG b) λ h=>Dk b (h ▸ a)) va vb
     have a0:(#(A5 B):J)+#(A5 (M\B))=#(A5 M):=by exact_mod_cast (by unfold A5 at s ⊢;rw[<- Zj s,<- union_biUnion,union_sdiff_of_subset c] :#(A5 B)+#(A5 (M\B))=#(A5 M))
     refine⟨l+1,by omega,f,by rw[show ((l+1-1 : ℕ) : J)=((l-1 : ℕ) : J)+1 by exact_mod_cast (by omega : l=(l-1)+1)];nlinarith only[a2 hne',q,a0],Yw ?_ λ j=>?_⟩
     . simpa only[At,show Am M f (Qx l)=B by ext e;by_cases h : e∈B <;> simp[Am,f,h,Fin.castSucc_ne_last,λ ha=>c ha]] using u
     . simpa only[At,show Am M f j.castSucc=Am (M\B) f' j by ext e;by_cases h : e∈B <;> simp[Am,f,h,Ne.symm (Fin.castSucc_ne_last _),Fin.castSucc_inj]] using o j
 obtain⟨k,hk,f,q,o⟩:=hr M x p;exact⟨k,hk,f,(Cx r).2 (by nlinarith only[q,B8 (A5 M),DV hn]),o⟩
lemma Ha{n r Q}{α:J}(o:0 < α)(hr:1<=r)(H:Af n)(z:∀ e∈H.edges,r+1<=#e)(t:BQ H.edges Q):∃(Q':ℕ) (s:A6 n->Fin Q'),(Q':J)<=Q+2*n/(α^2*r)/\Bn H.edges s/\Cv H.edges s α:=by
 obtain⟨g,a1⟩:=t;have v:=DU.2 a1;rcases Nat.eq_zero_or_pos n with rfl | hn0
 . exact⟨Q,g,by simp,v,λ _=>Or.inl (by simp[Am,Zx.2 λ e p=>by have:=H.card_ge_two e p;have:=Yv e;rw[Zt] at this;omega])⟩
 let m:O (Fin Q):=I.filter λ c=>α*n < At H.edges g c;have a2:(#m:J)<=n/(α*r):=(Bf λ c h=>A0.2 ⟨Ij c,(A0.1 h).2.le⟩).trans (GA o hr hn0 H Subset.rfl z v)
 have a0:∀ c:Fin Q,∃(d:ℕ) (_:1<=d) (l:A6 n->Fin d),(c∉m->d=1)/\(c∈m->((d-1:ℕ):J)<=2/α)/\Cv (Am H.edges g c) l α:=λ c=>by
  by_cases j : c∈m
  .
    obtain⟨d,q,l,hl,w⟩:=Le o hn0 (IX v c) (W0.2 λ hm=>by have u:=(A0.1 j).2;simp[At,hm,A5] at u;linarith only[u,Bj o (DV hn0)])
    exact⟨d,q,l,λ h=>Zc j h,λ _=>hl,w⟩
  .
    refine⟨1,le_rfl,λ _=>⟨0,by omega⟩,λ _=>rfl,λ h=>Zc h j,λ i=>Or.inr ?_⟩
    have hl:At H.edges g c<=α*n:=by by_contra u;exact j (A0.2 ⟨Ij c,by linarith only[u]⟩)
    rwa[At,show Am (Am H.edges g c) (λ _=>(⟨0,by omega⟩ : Fin 1)) i=Am H.edges g c by ext e;simp[Am,Fin.eq_zero i]]
 choose d hk l hs hb w using a0;let k:=Fintype.equivFin (Σ c:Fin Q,Fin (d c))
 refine⟨Fintype.card (Σ c:Fin Q,Fin (d c)),λ e=>k ⟨g e,l (g e) e⟩,?_,λ _ a _ b hn j=>v _ a _ b hn (Sigma.mk.inj (k.injective j)).1,λ y=>?_⟩
 .
   have hq:Fintype.card (Σ c:Fin Q,Fin (d c))=Q+∑ c∈m,(d c-1):=by
    rw[Fintype.card_sigma];simp only[Zt];rw[show ∑ c : Fin Q,d c=∑ c : Fin Q,(1+(d c-1)) from Zb rfl λ c _=>by have:=hk c;omega,Yg,Ys,Y2,Zt,smul_eq_mul,mul_one]
    congr 1;exact (sum_subset (Y6 _) λ c _ j=>by simp[hs c j]).symm
   have a3:=DV (by omega : 0 < r);rw[hq,J5,Yy]
   linarith only[show (#m:J)*(2/α)<=2*n/(α^2*r) from (AS a2 (by positivity)).trans_eq (by field_simp),Ax (A:=m) (f:=λ c=>((d c-1:ℕ):J)) (c:=2/α) hb]
 .
   obtain⟨⟨c,i⟩,rfl⟩:∃ x,k x=y:=⟨k.symm y,k.apply_symm_apply y⟩
   have hf:Am H.edges (λ e=>k ⟨g e,l (g e) e⟩) (k ⟨c,i⟩)=Am (Am H.edges g c) (l c) i:=by ext e;simp only[Am,A0,k.injective.eq_iff,Sigma.mk.inj_iff];exact⟨λ⟨p,q,h2⟩=>by subst q;exact⟨⟨p,rfl⟩,eq_of_heq h2⟩,λ⟨⟨p,q⟩,h2⟩=>by subst q h2;exact⟨p,rfl,HEq.rfl⟩⟩
   simpa only[At,hf] using w c i
lemma Gz{α₁ α₂:J}(k:0 < α₁)(i:0 < α₂) :∃ z:ℕ,2<=z/\∀ r ≥ z,∃ ae:ℕ,∀(n Q:ℕ),ae<=n->0 < Q ->∀(H:Af n) (L:List (A6 n)),L.Nodup->L.toFinset=H.edges->(∀ e∈H.edges,r<=#e) ->∀(C:A6 n->O (Fin Q)),(∀ j (hj:j < L.length),(#(AU L j L[j]):J)+α₁*n<=#(C L[j])) ->∃ d:A6 n->Fin Q,(∀ e∈H.edges,d e∈C e)/\Bn H.edges d/\Cv H.edges d α₂:=by
 refine⟨ceil (5/(α₁*α₂))+3,by omega,λ r hr=>⟨ceil (17/(α₁*α₂))+ceil (16/α₂^2)+4,λ n Q hn hQ H L aj s af C hC=>?_⟩⟩
 have a8:0 < n:=by omega
 have a9:=DV a8;let o:=G5 H ((α₂/2)*n)
 have ab:(#o:J) < α₁*n/2:=by
  have hl:(#o:J)<=4/α₂:=(H.mm CC (by positivity) (by nlinarith only[Dn (Yl i) (show ceil (16/α₂^2)<=n by omega)])
   λ _ h=>(A0.1 h).2).trans_eq (by field_simp;norm_num)
  nlinarith only[hl,Dn (Bj k i) (show ceil (17/(α₁*α₂))<=n by omega),i,show 4/α₂*α₂=4 by field_simp]
 have aq:∀ e∈o,#o < #(C e):=λ e p=>by obtain⟨j,hj,rfl⟩:=List.mem_iff_getElem.1 (Bm.1 (s.symm ▸ B9 p));exact IZ (by nlinarith only[hC j hj,ab,D4 #(AU L j L[j]),k,a9])
 have an:∀ S⊆o,∃ f:A6 n->Fin Q,(∀ e∈S,f e∈C e)/\Set.InjOn f S:=λ S=>by
  induction S using Finset.induction_on with
  | empty=>intro _;exact⟨λ _=>⟨0,hQ⟩,by simp,by simp⟩
  | insert f S hf ih=>
   intro hs;obtain⟨g,aw,hi⟩:=ih ((Jz _ _).trans hs);obtain⟨c,ay,aa⟩:=exists_mem_notMem_of_card_lt_card ((Yt (f:=g) |>.trans (AP ((Jz _ _).trans hs))).trans_lt (aq f (hs (Zu _ _))));refine⟨λ e=>if e=f then c else g e,λ e p=>by rcases Zd.1 p with rfl | h;simpa;simp[show e≠f from λ q=>hf (q ▸ h),aw e h],?_⟩
   intro x hx y hy h;dsimp at h;split_ifs at h with a b c
   . simp[a,b]
   . exact Zc (h ▸ G4 g ((Zd.1 hy).resolve_left b)) aa
   . exact Zc (h.symm ▸ G4 g ((Zd.1 hx).resolve_left a)) aa
   . exact hi ((Zd.1 hx).resolve_left a) ((Zd.1 hy).resolve_left c) h
 obtain⟨cb,ao,ac⟩:=an o Subset.rfl;let Cu:=o.image cb;let v:=L.filter λ e=>decide (e∉o);obtain⟨ai,a3,ak⟩:=EN L aj λ e=>decide (e∉o)
 have ag:∀ m ≤ v.length,∃ d:A6 n->Fin Q,(∀ e∈(v.take m).toFinset,d e∈C e/\d e∉Cu)/\Bn (v.take m).toFinset d/\∀ c,At (v.take m).toFinset d c<=α₂*n:=λ m=>by
  induction m with
  | zero=>intro _;exact⟨λ _=>⟨0,hQ⟩,by simp,by simp[Bn],λ _=>by simp[At,Am,A5];positivity⟩
  | succ m ih=>
   intro u;obtain⟨d,au,hP,hB⟩:=ih (by omega);set f:=v[m]'(by omega);set S:=(v.take m).toFinset
   have a5:=List.take_succ_eq_append_getElem (l:=v) (Nat.lt_of_succ_le u);have a0:(v.take (m+1)).toFinset=S∪{f}:=(by rw[a5,EM];simp[S,f]);have a2:f∉S:=λ h=>by have:=ai.sublist (Ki (m+1) v);rw[a5,GX] at this;exact this.2.2 _ (Bm.1 h) _ (List.mem_singleton_self _) rfl
   have ad:S⊆H.edges:=λ _ h=>s ▸ B9 (a3 ▸ Bm.2 (HJ (Bm.1 h)));obtain⟨j,hj,hg,am⟩:=ak m (Nat.lt_of_succ_le u)
   have al:(#f:J) < (α₂/2)*n:=by have h:=A0.1 (a3 ▸ Bm.2 (List.getElem_mem (Nat.lt_of_succ_le u)));by_contra p;exact (by simpa using h.2 : f∉o) (A0.2 ⟨s ▸ h.1,by linarith only[p]⟩)
   let w:=(AH S f).image d;let t:O (Fin Q):=I.filter λ c=>(α₂/2)*n<=At S d c
   have av:(#t:J) < α₁*n/2:=by
    set r':=r-1;have ah:=DV (by omega : 0 < r')
    have hl:(#t:J)<=2*n/(α₂*r'):=(GA (r:=r') (α:=α₂/2) (by positivity) (by omega) a8 H ad (λ _ h=>by have:=af _ (ad h);omega) hP).trans_eq (by field_simp)
    have hf:2/(α₂*r') < α₁/2:=(div_lt_div_iff₀ (Bj i ah) (by norm_num)).2 (by nlinarith only[Dn (Bj k i) (show ceil (5/(α₁*α₂))<=r' by omega)])
    nlinarith only[hl,hf,a9,mul_div_right_comm (2:J) n (α₂*r')]
   have ar:(#(AU L j L[j]):J)+α₁*n<=#(C f):=(by rw[show C f=C L[j] from Z8 C hg.symm];exact hC j hj);obtain⟨c0,ax,a4⟩:=exists_mem_notMem_of_card_lt_card (IZ (show (#(Cu∪w∪t) : J) < #(C f) by linarith only[Do (Cu∪w) t,Do Cu w,DJ o cb,ab,(DJ (AH S f) d).trans (Bf am),av,ar]))
   let col':=λ e=>if e∈S then d e else c0;have hd : F S {f}:=disjoint_singleton_right.2 a2;refine⟨col',λ e p=>by rw[a0] at p;rcases BC.1 p with h | h;simp[col',h,au e h];rw[Z2.1 h];exact⟨by simp[col',a2,ax],λ u=>by simp only[col',if_neg a2] at u;exact a4 (G3 (G3 u))⟩,a0 ▸ Fc hP (by simp[Bn]) (λ _ h u=>by rw[Z2.1 h] at u;exact a4 (G3 (D3 u))),λ c=>?_⟩
   rcases eq_or_ne c c0 with rfl | hn
   .
     have hs:At S d c < (α₂/2)*n:=by by_contra h;exact a4 (D3 (A0.2 ⟨Ij _,by linarith only[h]⟩))
     linarith only[a0 ▸ FI hd d (λ _=>c) c,show At {f} (λ _=>c) c=#f by simp[At,Am,A5],al,hs]
   . dsimp [At];rw[a0,DO hd,CO λ _ _=>hn.symm,Jr];exact hB c
 obtain⟨cs,a1,a6,a7⟩:=ag v.length le_rfl;have ap:v.toFinset=H.edges\o:=by rw[a3,s];ext e;simp
 rw[List.take_length,ap] at a1 a6 a7;have hu:o∪(H.edges\o)=H.edges:=union_sdiff_of_subset CC;refine⟨λ e=>if e∈o then cb e else cs e,λ e p=>by by_cases h : e∈o;simp[h,ao e h];simp[h,(a1 e (Ag.2 ⟨p,h⟩)).1],hu ▸ Fc (λ _ a _ b hn hc=>Zc (ac a b hc) hn) a6 (λ e p u=>(a1 e p).2 (image_subset_image CC u)),λ c=>?_⟩
 by_cases hc : c∈Cu
 . left;rw[<- hu,DO G6,show Am (H.edges\o) cs c=∅ from CO λ e p hq=>(a1 e p).2 (hq ▸ hc),Jr];exact card_le_one.2 λ _ a _ b=>ac (B9 a) (B9 b) ((A0.1 a).2.trans (A0.1 b).2.symm)
 . right;dsimp [At];rw[<- hu,DO G6,show Am o cb c=∅ from CO λ e p hq=>hc (hq ▸ G4 cb p),empty_union];exact a7 c
lemma KK{γ:J}(d:0 < γ)(p:γ < 1) :∃ f:ℕ,2<=f/\∀ c ≥ f,∀ g ≥ c,∃ m:ℕ,∀ n ≥ m,∀ H:Af n,(∀ e∈H.edges,c<=#e/\#e<=g)->∃(Q:ℕ) (i:A6 n->Fin Q),(Q:J)<=γ*n/\Bn H.edges i/\Cv H.edges i γ:=by
 refine⟨ceil (8/γ^3)+6,by omega,λ c a6 g a7=>?_⟩
 obtain⟨o,q⟩:=DC (r:=g) (by omega)
 refine⟨max o (max (c*c) (max (ceil (16/γ)) 100)),λ n hn H j=>?_⟩;simp only[Wx] at hn;rcases hn with ⟨a1,a0,z,a8⟩;set r':=c-1;let D : ℕ:=n/r'+1;have l:=DV (by omega : 0 < n);have hr':=DV (by omega : 0 < r')
 have w:Y3 n<=D:=(sqrt_le_left (D4 D)).2 (by
  have y:n<=r'*D:=by have:=Nat.lt_div_mul_add (a:=n) (b:=r') (by omega);dsimp [D];nlinarith
  have h2:r'<=D:=by have:=(Nat.le_div_iff_mul_le (by omega : 0 < r')).2 ((Nat.mul_le_mul (Nat.sub_le c 1) (Nat.sub_le c 1)).trans a0);dsimp [D];omega
  have h3:=CB (y.trans (Nat.mul_le_mul_right D h2));push_cast at h3;nlinarith only[h3])
 have x:D<=n:=by have:=Nat.div_le_div_left (a:=n) (show 2<=r' by omega) (by omega);dsimp [D];omega
 have u:∀ v:Fin n,H.deg v<=D:=λ v=>by have y:H.deg v*r'<=n:=(H.mg Subset.rfl (λ e he=>(j e he).1) v).trans (Nat.sub_le n 1);have:=(Nat.le_div_iff_mul_le (by omega : 0 < r')).2 y;dsimp [D];omega
 obtain⟨c0,_,a3⟩:=q n D (2*D) a1 w x le_rfl (by omega) H (λ e h=>(j e h).2) u (λ _=>∅) (λ _ _=>by simp)
 obtain⟨Q',i,a2,hP,hB⟩:=Ha (r:=r') d (by omega) H (λ e h=>by have:=(j e h).1;omega) ⟨c0,DU.1 a3⟩
 refine⟨Q',i,?_,hP,hB⟩;have k:=Dn (EJ d 3) (show ceil (8/γ^3)<=r' by omega)
 have a4:2*(n:J)/(γ^2*r')<=γ*n/4:=(DW (Bj (Yl d) hr') (by norm_num)).2 (by nlinarith only[k,l])
 have t:((n/r':ℕ):J)<=n/r':=(Cx hr').2 (by exact_mod_cast Nat.div_mul_le_self n r')
 have s:2/(r':J)<=γ/4:=(DW hr' (by norm_num)).2 (by nlinarith only[k,AS (pow_le_one₀ d.le p.le (n:=2)) (Ye d.le hr'.le),show (r':J)*γ^3=γ^2*(γ*r') by ring])
 have a5:((2*D:ℕ):J)=2*((n/r':ℕ):J)+2:=by dsimp [D];push_cast;ring
 nlinarith only[a2,a4,t,Dn d z,a5,s,l,show 2/(r':J)*n=2*(n/r') by ring]
lemma KL{n d j Q}{A B:BH n}(w:F A B)(hQ:d+j<=Q)(f:A6 n->Fin d)(i:A6 n->Fin j) :
 let g:A6 n->Fin Q:=λ e=>if e∈A then ⟨(f e).val,by omega⟩ else ⟨d+(i e).val,by omega⟩
 (Bn A f->Bn B i->Bn (A∪B) g)/\(∀ c:Fin Q,(h:c.val < d)->Am (A∪B) g c=Am A f ⟨c.val,h⟩)/\
 (∀ c : Fin Q,(p:d<=c.val)->(o:c.val < d+j)->Am (A∪B) g c=Am B i ⟨c.val-d,by omega⟩)/\
 (∀ c:Fin Q,d+j<=c.val->Am (A∪B) g c=∅)/\(∀ α,Cv A f α->Cv B i α->Cv (A∪B) g α):=by
 intro g
 have z:Bn A f->Bn B i->Bn (A∪B) g:=λ p o l a k b t m=>by
  by_cases x : l∈A <;> by_cases y : k∈A <;> simp only[g,x,y,↓reduceIte] at m
  . exact p _ x _ y t (Ja (Fin.mk.inj m))
  . have:=Fin.mk.inj m;have:=(f l).isLt;omega
  . have:=Fin.mk.inj m;have:=(f k).isLt;omega
  . exact o _ (by simp_all) _ (by simp_all) t (Ja (by have:=Fin.mk.inj m;omega))
 have p:∀ c:Fin Q,(h:c.val < d)->Am (A∪B) g c=Am A f ⟨c.val,h⟩:=λ c m=>by ext e;by_cases h : e∈A <;> simp[Am,g,h,Fin.ext_iff];intro _;omega
 have o : ∀ c : Fin Q,(p : d<=c.val)->(o : c.val < d+j)->Am (A∪B) g c=Am B i ⟨c.val-d,by omega⟩:=λ c a1 a0=>by
  ext e;by_cases h : e∈A
  . simp[Am,g,h,Fin.ext_iff,AO.1 w h];have:=(f e).isLt;omega
  . simp[Am,g,h,Fin.ext_iff];intro _;omega
 have u:∀ c:Fin Q,d+j<=c.val->Am (A∪B) g c=∅:=λ c m=>CO λ e _ v=>by
  have q:=Z8 Fin.val v;dsimp [g] at q;split_ifs at q <;> dsimp at q
  . have:=(f e).isLt;omega
  . have:=(i e).isLt;omega
 refine⟨z,p,o,u,λ α s r c=>?_⟩
 by_cases a : c.val < d;· dsimp [At];rw[p c a];exact s ⟨c.val,a⟩
 by_cases b : c.val < d+j;· dsimp [At];rw[o c (by omega) b];exact r ⟨c.val-d,by omega⟩
 left;rw[u c (by omega)];simp
def In{n}(H:Af n)(b:ℕ)(d a β:J):Prop:=
 ∃(Q:ℕ) (col:A6 n->Fin Q) (Cm:O (Fin Q)),(Q:J)<=(1-d)*n/\AD H.edges Q col/\(∀ e∈G5 H (β*n/4),#(Am H.edges col (col e))=1)/\(#Cm:J)<=a*n/\(∀ e∈HN H b,col e∈Cm)/\(∀ c∈Cm,At H.edges col c<=a*n)/\(∀ c:Fin Q,c∉Cm->(∀ e∈G5 H (β*n/4),col e≠c)->At H.edges col c<=β*n)
lemma Ll{n d j o:ℕ}{x f β:J}(g:0 < f)(l:f<=x/10)(m:β<=f/10)(q:(d:J) < β*n/4)(H:Af n){w:A6 n->Fin o}(s:(o:J)<=f*n)(z:Bn (HN H d) w)(a0:Cv (HN H d) w f)
 {k:A6 n->Fin j} (a4:(j:J)<=(1-(5/4:J)*x)*n) (a2:Bn (HO H d) k)
 (a3:∀ e∈G5 H (β*n/4),#(Am (HO H d) k (k e))=1)
 (a1:∀ c:Fin j,(∀ e∈G5 H (β*n/4),k e≠c)->At (HO H d) k c<=β*n):In H d x f β:=by
 let p:=HO H d;let y:=HN H d;let Hg:=G5 H (β*n/4);have hd:F p y:=AO.2 λ _ a b=>by have:=(A0.1 a).2;have:=(A0.1 b).2;omega
 have u:p∪y=H.edges:=by ext e;simp only[p,y,BC,A0];exact⟨by rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h,λ h=>by by_cases h' : #e<=d;exact Or.inr ⟨h,h'⟩;exact Or.inl ⟨h,by omega⟩⟩
 obtain⟨hP,h1,h2,_,_⟩:=KL hd le_rfl k w;let Q:=j+o;let i : A6 n->Fin Q:=λ e=>if e∈p then ⟨(k e).val,by omega⟩ else ⟨j+(w e).val,by omega⟩
 let Cm:O (Fin Q):=I.image λ c : Fin o=>(⟨j+c.val,by omega⟩ : Fin Q)
 have t:∀ e∈Hg,e∈p:=λ _ h=>A0.2 ⟨B9 h,IZ (Ya q (A0.1 h).2)⟩;refine⟨Q,i,Cm,by dsimp [Q];rw[J5];nlinarith only[a4,s,l,D4 n],DU.1 (u ▸ hP a2 z),?_,?_,?_,?_,?_⟩
 .
  intro e h;have v : i e=⟨(k e).val,by omega⟩:=by dsimp [i];rw[if_pos (t e h)]
  rw[<- u,h1 (i e) (by rw[v];exact (k e).isLt)];simpa[v] using a3 e h
 . rw[Z7 _ λ _ _ h=>Ja (by have:=Fin.mk.inj h;omega)];simpa using s
 . intro e h;dsimp [i];rw[if_neg (J7.1 hd h)];exact G4 _ (Ij _)
 .
  intro c v;obtain⟨a,_,rfl⟩:=Z9.1 v;rw[At,<- u,h2 ⟨j+a.val,_⟩ (by dsimp;omega) (by dsimp;omega),show (⟨j+a.val-j,by omega⟩ : Fin o)=a from Ja (by dsimp;omega)]
  exact El a0 le_rfl (Ye g.le (D4 n)) λ _ h _=>by nlinarith only[CB (A0.1 h).2,q,m,g,D4 n]
 .
  intro c hm hh;have r:c.val < j:=by by_contra hg;exact hm (Z9.2 ⟨⟨c.val-j,by omega⟩,Ij _,Ja (by dsimp;omega)⟩)
  rw[At,<- u,h1 c r];exact a1 ⟨c.val,r⟩ λ e h hq=>hh e h (by dsimp [i];rw[if_pos (t e h)];exact Ja (by simpa using Z8 Fin.val hq))
set_option maxHeartbeats 1500000 in
lemma IU
    {d δ:J} (g:0 < d) (k:d<=1/100)
    (v:0 < δ) (c6:δ<=min (d^20/2) (1/(10:J)^10)) :
    ∃(c4:J) (_:0 < c4),
    ∀{σ:J},0 < σ->σ<=c4 ->
    ∀{y:J},0 < y->y<=σ/10 ->
    ∃ ah:ℕ,2<=ah/\∀ ae ≥ ah,
    ∀{β:J},0 < β->β<=y/10 ->
    ∃ ai:ℕ,ae<=ai/\∀ s ≥ ai,
    ∃ ar:ℕ,∀ n ≥ ar,∀ H:Af n,(∀ e∈H.edges,ae < #e) ->
      let c8:=H.edges.filter (λ e=>#e<=s);let ab:=H.edges.filter (λ e=>β*(n:J)/4<=(#e:J))
      (∃(Q:ℕ) (w:O (Fin n)->Fin Q) (C_med:O (Fin Q)),(Q:J)<=(1-σ)*(n:J)/\AD H.edges Q w/\(∀ e∈ab,(H.edges.filter (λ f=>w f=w e)).card=1)/\(C_med.card:J)<=y*(n:J)/\(∀ e∈c8,w e∈C_med)/\(∀ c∈C_med,((A5 (H.edges.filter (λ e=>w e=c))).card:J)<=y*(n:J))/\(∀ c:Fin Q,c∉C_med->(∀ e∈ab,w e≠c) ->((A5 (H.edges.filter (λ e=>w e=c))).card:J)<=β*(n:J)))\/
      (∃(c0:O (O (Fin n))) (w:O (Fin n)->Fin n) (C_med:O (Fin n)),c0⊆H.edges/\(∀ e∈c0,(1-δ)*Y3 (n:J)<=(#e:J)/\(#e:J)<=(1+δ)*Y3 (n:J))/\1-δ<=vol n c0/\AD H.edges n w/\(∀ c:Fin n,(∃ e∈ab,w e=c) ->((A5 (H.edges.filter (λ f=>w f=c))).card:J)<=δ*(n:J))/\(C_med.card:J)<=d*(n:J)/\(∀ e∈c8,w e∈C_med)/\(∀ c∈C_med,((A5 (H.edges.filter (λ e=>w e=c))).card:J)<=y*(n:J))/\(∀ c:Fin n,c∉C_med->(∀ e∈ab,w e≠c) ->((A5 (H.edges.filter (λ e=>w e=c))).card:J)<=β*(n:J))):=by
 have al:=c6.trans (Wl _ _);have c5:=c6.trans (W9 _ _);have a0:δ < 1/1000:=al.trans_lt (by norm_num)
 have af:δ^3<=δ:=by nlinarith only[pow_le_one₀ v.le (by linarith only[a0] : δ<=1) (n:=2),v]
 obtain⟨e1,ez,ea,fx,ct⟩:=F4 v (by linarith only[a0])
 obtain⟨dz,ey,e9,fw,cs⟩:=F4 (ζ:=4/5) (by norm_num) (by norm_num)
 obtain⟨ne,d9⟩:=H9 v (al.trans (by norm_num))
 let a7:=Y3 (Y3 (1-d/3));let aq:=Y3 (Y3 (1-1/2000:J));have dj:a7<=1:=sqrt_le_one.2 (sqrt_le_one.2 (by linarith only[g]))
 have bj:aq<=1:=sqrt_le_one.2 (sqrt_le_one.2 (by norm_num))
 obtain⟨fp,cw⟩:=Ii (τ:=1-d/3) (K:=d⁻¹^2) (by linarith only[k]) (by linarith only[g])
  (by have:=(one_le_inv₀ g).2 (by linarith only[k]);nlinarith only[this])
  (by rw[show 7*a7/(d⁻¹^2)=7*a7*d^2 by field_simp];nlinarith only[dj,g,k,Da d])
 obtain⟨fn,cu⟩:=Ii (τ:=1-1/2000) (K:=20000) (by norm_num) (by norm_num) (by norm_num) (by dsimp [aq] at bj;linarith only[bj])
 let am:=min (min e1 dz) (δ^3);have dr:0 < am:=Jl (Jl ez ey) (EJ v 3);refine⟨min ((am/100)^4) (min (δ/100000) (1/100000)),Jl (EJ (by positivity) 4) (Jl (by positivity) (by norm_num)),λ{σ} hσ0 hσl {y} hγ₁0 hγ₁l=>?_⟩
 have ex:=hσl.trans (W9 _ _);have b0:=hσl.trans ((Wl _ _).trans (W9 _ _));have t:=hσl.trans ((Wl _ _).trans (Wl _ _));let x:=Y3 (Y3 (3*σ));have cy : 0 < x:=Q2.2 (Q2.2 (by positivity))
 have bp:x<=am/50:=(sqrt_le_left (by positivity)).2 ((sqrt_le_left (Da _)).2 (by linarith only[ex,show (0 : J)<=(am/100)^4 by positivity,show ((am/50)^2)^2=16*(am/100)^4 by ring]))
 have ad:x<=δ^3/50:=by linarith only[bp,dr,show am<=δ^3 from Wl _ _]
 obtain⟨fo,cv⟩:=Ii (τ:=3*σ) (K:=1) (by positivity) (by linarith only[t]) le_rfl (by linarith only[t,ad,af,a0])
 obtain⟨rm,_,ef⟩:=KK hγ₁0 (by linarith only[hγ₁l,t])
 obtain⟨fr,_,d8⟩:=Gz (α₁:=d/3) (α₂:=y/2) (by positivity) (by positivity)
 let cb:=max fp (max fo (max fn (max rm (max fr 2))));refine⟨cb,by simp[cb],λ ae hr₁ {β} hβ0 hβl=>?_⟩
 simp only[cb,Wx] at hr₁;rcases hr₁ with ⟨gw,gv,gu,et,h1g,_⟩;obtain⟨fq,_,d7⟩:=Gz (α₁:=σ/4) (α₂:=β/5) (by positivity) (by positivity)
 let dh:=max ae (max (2*ea+2) (max (2*e9+2) (max fq (max (ceil (100000/(β^2*δ))) 100))));refine⟨dh,Yp _ _,λ s c7=>?_⟩;simp only[dh,Wx] at c7;rcases c7 with ⟨cx,fj,fi,df,eu,gs⟩;obtain⟨nm,d2⟩:=ef ae et s cx;obtain⟨fv,d5⟩:=d8 ae h1g;obtain⟨fu,b2⟩:=d7 s df
 let ar:=max fx (max fw (max ne (max nm (max fv (max fu (max (ceil (10000/(β*σ))) (max (ceil (1000/β^2))
  (max (ceil (100/d)) (max (ceil ((16*(s:J)+1)/β)) (max (ceil ((4*(s:J)/d^10)^2)) (max (ceil (100/δ^2)) 1000)))))))))))
 refine⟨ar,λ n hn H bh=>?_⟩;dsimp only;simp only[ar,Wx] at hn;rcases hn with ⟨d1,d0,hne,ee,cz,b1,es,er,ep,eo,en,em,f3⟩;have bc:(1000:J)<=n:=CB f3;have p : (0 : J) < n:=by linarith only[bc]
 have bu:=Dn (Bj hβ0 hσ0) es;have cg:=Dn (Yl hβ0) er;have ei:1<=d*n/100:=by nlinarith only[Dn g ep]
 have ce:(s:J) < β*n/4:=by nlinarith only[Dn hβ0 eo]
 clear ar dh cb et h1g cx df es er ep eo ef d8 d7;let Md:=HN H s;let Lg:=HO H s;let Hg:=G5 H (β*n/4);have ag:(1:J)<=σ*n/100:=by nlinarith only[bu,show β<=1 by linarith only[hβl,hγ₁l,t],hσ0,hβ0,p]
 have ba:(#Hg:J)<=σ*n/100:=(show (#Hg:J)<=8/β from (H.mm (α:=β/4) CC (by positivity) (by nlinarith only[cg]) λ _ h=>by linarith only[(A0.1 h).2]).trans_eq (by field_simp;norm_num)).trans ((DW hβ0 (by norm_num)).2 (by nlinarith only[bu]))
 have dt:(#Hg:J)<=d*n/100:=by nlinarith only[ba,b0,c5,show d^20<=d by nlinarith only[pow_le_one₀ g.le (by linarith only[k] : d<=1) (n:=19),g,pow_succ' d 19],p]
 have b8:∀ e∈H.edges,e∉Hg->(#e:J)<=β*n/4:=λ e h nh=>by by_contra hg;exact nh (A0.2 ⟨h,by linarith only[hg]⟩)
 have cf:∀ e∈H.edges,e∉Md->s < #e:=λ e h hm=>by by_contra hl;exact hm (A0.2 ⟨h,by omega⟩)
 have dw:F Hg Md:=AO.2 λ _ a b=>by linarith only[CB (A0.1 b).2,(A0.1 a).2,ce]
 obtain⟨Qm,cm,ds,dl,dm⟩:=d2 n ee (H.sub Md CC) λ e h=>⟨by have:=bh e (B9 h);omega,(A0.1 h).2⟩;clear d2
 let H':=H.edges\Hg;obtain⟨a9,n1,ck,c1⟩:=cw n (H.sub H' AG) λ e h=>by have:=bh e (AG h);omega
 dsimp only[Af.sub] at ck;clear cw
 have bx:∀(Ls:List (A6 n)) (B:J),Ls.Nodup->Ls.toFinset=H'->(∀ j (hj:j < Ls.length),(#(AU Ls j Ls[j]):J)<=B) ->B+#Hg<=(1-2*σ)*n->In H s σ y β:=λ Ls B g5 ej ga go=>by
  let La:=Hg.toList ++ Ls;let lh:=Hg.toList.length;have g7:La.Nodup:=GX.2 ⟨nodup_toList _,g5,λ _ a _ b q=>by subst q;exact Dk (ej ▸ Bm.2 b) (mem_toList.1 a)⟩
  have gf:La.toFinset=H.edges:=by dsimp [La];rw[EM,toList_toFinset,ej];exact union_sdiff_of_subset CC
  have f6:∀ j (hj:j < La.length),(#(AU La j La[j]):J)<=(1-2*σ)*n:=λ j hj=>by
   by_cases hl : j < lh
   . nlinarith only[Bf (show AU La j La[j]⊆Hg from λ _ h=>mem_toList.1 (HJ (by simpa[La,List.take_append_of_le_length (by omega : j<=lh)] using Bm.1 (B9 h)))),ba,t,p]
   .
     have hj':j-lh < Ls.length:=by dsimp [La,lh] at hj ⊢;rw[List.length_append] at hj;omega
     have hg:La[j]=Ls[j-lh]:=HK (by omega)
     have hs:AU La j La[j]⊆Hg∪AU Ls (j-lh) Ls[j-lh]:=λ _ h=>by
      obtain⟨ht,hi⟩:=A0.1 h;rw[show La.take j=Hg.toList ++ Ls.take (j-lh) by dsimp [La,lh];rw[List.take_append,List.take_of_length_le (by omega)],EM,toList_toFinset,BC] at ht
      exact ht.elim G3 λ h2=>D3 (A0.2 ⟨h2,hg ▸ hi⟩)
     linarith only[(Bf hs).trans (Do _ _),ga _ hj',go]
  obtain⟨dk,dn,br⟩:=EN La g7 λ e=>decide (s < #e);let Ql:=floor ((1-(5/4:J)*σ)*n);have dc:=Il ((1-(5/4:J)*σ)*n);obtain⟨cl,_,g9,eh⟩:=b2 n Ql b1 (LO (by nlinarith only[dc,t,bc]))
   (H.sub Lg CC) (La.filter λ e=>decide (s < #e)) dk (by dsimp [Af.sub];rw[dn,gf];ext e;simp[Lg])
   (λ _ h=>by have:=(A0.1 h).2;omega) (λ _=>I) λ j hj=>by obtain⟨i,hi,_,hs⟩:=br j hj;simp only[Y2,Zt];linarith only[(Bf hs).trans (f6 i hi),dc,ag,Bj hσ0 p]
  exact Ll hγ₁0 hγ₁l hβl ce H ds dl dm (Wt (by nlinarith only[t,p])) g9
   (λ e h=>JB eh (A0.2 ⟨B9 h,IZ (Ya ce (A0.1 h).2)⟩) (by linarith only[(A0.1 h).2,Bj hβ0 p]))
   (λ c hh=>El eh (by nlinarith only[hβ0,p]) (by positivity) λ e h hc=>(b8 e (B9 h) λ q=>hh e q hc).trans (by nlinarith only[hβ0,p]))
 rcases c1 with ff | ⟨a3,bq,bn,bz,fm,_,e5,e6,o1,ew⟩
 . exact Or.inl (bx a9 _ n1 ck ff (by nlinarith only[ba,k,t,p]))
 let D1:=a9.drop a3;let A1:=(a9.take a3).toFinset;let G1:=D1.toFinset;have p1:A1∪G1=H'/\F A1 G1:=by have:=Fq n1 a3;rwa[ck] at this
 have ak:A1⊆H.edges:=λ _ h=>AG (p1.1 ▸ G3 h)
 have ch:1+3*a7*(d⁻¹^2)^4<=4/d^8:=by
  rw[show (d⁻¹^2)^4=(d^8)⁻¹ by field_simp,Cx (EJ g 8),show (1+3*a7*(d^8)⁻¹)*d^8=d^8+3*a7 by field_simp]
  linarith only[dj,pow_le_one₀ g.le (by linarith only[k] : d<=1) (n:=8)]
 have e7:∀ e∈bz,(#e:J)<=bn/d^10:=λ e h=>(e5 e h).2.trans ((AS (ch.trans (show (4 : J)/d^8<=1/d^10 from (DW (EJ g 8) (EJ g 10)).2 (by nlinarith only[Gy g.le k 2,EJ g 8,show d^10=d^2*d^8 by ring]))) (D4 bn)).trans_eq (by ring))
 have cr:δ < vol n bz:=by
  have hn':d/4<=1-(1-d/3)-7*a7/(d⁻¹^2):=by rw[show 7*a7/(d⁻¹^2)=7*a7*d^2 by field_simp];nlinarith only[dj,g,k,Da d]
  have gb:d^10/64<=_:=(show d^10/64=(d/4)^2/(4/d^8) by field_simp;ring).le.trans (div_le_div₀ (Da _) (Gy (by positivity) hn' 2) (by positivity) ch)
  linarith only[c5,show d^20/2 < d^10/64 by nlinarith only[Gy g.le k 10,EJ g 10,show (1/100 : J)^10 < 1/32 by norm_num,show d^20=d^10*d^10 by ring],gb,e6]
 obtain⟨u,n2,dv,c2⟩:=cv n (H.sub A1 ak) λ e h=>by have:=bh e (ak h);omega
 dsimp only[Af.sub] at dv;clear cv
 have bw:(∀ j (hj:j < u.length),(#(AU u j u[j]):J)<=(1-3*σ)*n)->In H s σ y β:=λ gp=>by
  obtain⟨gx,g6,gd,dx,f5⟩:=HH n1 bq n2 dv;refine bx (u ++ D1) ((1-3*σ)*n) g6 (gd.trans ck) (λ j hj=>?_) (by linarith only[ba,p,hσ0])
  by_cases hl : j < u.length
  . rw[show AU (u ++ D1) j (u ++ D1)[j]=AU u j u[j] by unfold AU;rw[List.take_append_of_le_length (by omega),List.getElem_append_left hl]];exact gp j hl
  . have h1:j < a9.length:=dx ▸ hj;rw[f5 j hj h1 (by omega)];exact (o1 j h1 (by omega)).trans (by nlinarith only[k,t,p])
 rcases c2 with fe | ⟨z,d3,l,a8,e4,f1,be,fl,o2,e8⟩
 . exact Or.inl (bw fe)
 let D2:=u.drop z;let T2:=(u.take z).toFinset;let G2:=D2.toFinset;let A2:=T2∪Hg;let H3:=A2\a8;have p2:T2∪G2=A1/\F T2 G2:=by have:=Fq n2 z;rwa[dv] at this
 have b6:T2⊆A1:=p2.1 ▸ EI;have ay:G2⊆A1:=p2.1 ▸ Kh;have aj:a8⊆H.edges:=e4.trans (b6.trans ak)
 have c9:1-δ^3<=vol n a8:=by
  have fh:3*σ<=x:=by nlinarith only[show 3*σ<=Y3 (3*σ) by nlinarith only[t,Jj (show (0 : J)<=3*σ by positivity),J2 (3*σ)],sqrt_le_one.2 (show (3*σ : J)<=1 by linarith only[t]),Jj (J2 (3*σ)),cy]
  have bi:=Gy (show 0<=1-8*x by linarith only[ad,af,a0]) (show 1-8*x<=1-3*σ-7*x/1 by linarith only[fh]) 2
  exact ((Cx (show (0 : J) < 1+3*x*(1 : J)^4 by positivity)).2 ((by nlinarith only[ad,cy,Jp v.le 3,Da (8*x)] : (1-δ^3)*(1+3*x*(1 : J)^4)<=(1-8*x)^2).trans bi)).trans fl
 by_cases ca : (n:J)/(1-4*σ) < (l:J)^2
 .
   refine Or.inl (bw λ j hj=>?_);by_cases hl : j < z
   .
     have eg:=(div_lt_iff₀ (by linarith only[t])).1 ca;have di:=Lk f1
     have g0:(#T2:J)*(l*((l:J)-1))<=n^2:=by nlinarith only[Fs (by omega : 1<=l) (by omega : 2<=n) e8,H.mi (b6.trans ak),Da (n:J)]
     have bi:(1/σ)^2<=n:=by rw[div_pow,one_pow,Bx (Yl hσ0)];nlinarith only[bu,show β<=σ by linarith only[hβl,hγ₁l,hσ0],Bj p hσ0]
     have g2:(l:J)<=σ*(l:J)^2:=by nlinarith only[(Bx hσ0).1 ((GW bi).trans ((sqrt_le_left (D4 l)).2 (by nlinarith only[eg,hσ0,p]))),di]
     exact (Bf (show AU u j u[j]⊆T2 from λ _ h=>Bm.2 ((List.take_sublist_take_left (by omega : j<=z)).subset (Bm.1 (B9 h))))).trans
      (HI (by nlinarith only[g0,Ar (show (n:J)<=(1-3*σ)*(l*((l:J)-1)) by nlinarith only[eg,g2,t]) p.le]) (Bj (by linarith only[di] : (0 : J) < l) (by linarith only[di] : (0 : J) < (l:J)-1)))
   . exact o2 j hj (by omega)
 push Not at ca;clear bx bw
 have fs:(l:J)<=β*n/4:=by
  have h2:(l:J)^2<=(β*n/4)^2:=by nlinarith only[ca,(Bx (by linarith only[t])).2 (by nlinarith only[t,p] : (n:J)<=2*n*(1-4*σ)),cg,p]
  nlinarith only[h2,Bj hβ0 p,D4 l]
 have bm:A2⊆H.edges:=Ho (b6.trans ak) CC;have ev:∀ e∈A2,l<=#e:=λ e h=>(BC.1 h).elim (e8 e) λ h2=>Kj (fs.trans (A0.1 h2).2);have bb:H3⊆H.edges:=AG.trans bm;have du:vol n H3<=δ^3:=by linarith only[G0 H aj bb G6,c9]
 obtain⟨aw,n3,cj,c3⟩:=cu n (H.sub H3 bb) λ e h=>by have:=bh e (bb h);omega
 dsimp only[Af.sub] at cj;clear cu
 have g3:∀ j (hj:j < aw.length),(#(AU aw j aw[j]):J)<=(1/2000:J)*n:=by
  rcases c3 with hg | ⟨_,_,_,W',fc,_,_,fb,_,_⟩
  . intro j hj;simpa[show (1-(1-1/2000 : J))=1/2000 by norm_num] using hg j hj
  .
    exfalso;have fy:=(HF λ _ h=>cj ▸ Bm.2 (HJ (Bm.1 (fc h)))).trans du;have hd':1+3*aq*(20000:J)^4<=(10:J)^18:=by norm_num at bj ⊢;linarith only[bj]
    have h1:=div_le_div₀ (by positivity) (Gy (by norm_num) (show (1/10000 : J)<=1-(1-1/2000 : J)-7*aq/20000 by linarith only[bj]) 2) (by positivity) hd'
    dsimp [aq] at h1;linarith only[fy,h1,fb,(Gy v.le al 3).trans_lt (by norm_num : (1/(10 : J)^10)^3 < 1/(10 : J)^26),show (1 : J)/(10 : J)^26<=(1/10000 : J)^2/(10 : J)^18 by norm_num]
 clear c3;have bd:F A2 G2:=disjoint_union_left.2 ⟨p2.2,G6.mono_right (ay.trans (p1.1 ▸ EI))⟩;have cp:F A2 G1:=disjoint_union_left.2 ⟨p1.2.mono_left b6,G6.mono_right (p1.1 ▸ Kh)⟩;have co:F G2 G1:=p1.2.mono_left ay
 have bg:A2∪G2∪G1=H.edges:=by
  calc
    (T2∪Hg)∪G2∪G1=Hg∪((T2∪G2)∪G1):=by ext e;simp[or_comm,or_left_comm,or_assoc]
   _ = H.edges:=by rw[p2.1,p1.1];exact union_sdiff_of_subset CC
 by_cases bf : (l:J) < (1-δ)*Y3 n
 .
   clear d9 e7 cr e5 e6 ew en em hne cz d5 dt ei ch;let a4:=a8\Md;let a2:=H3\Md;let a6:=A2\Md
   have cc:a4∪a2=a6/\F a4 a2:=⟨by
    ext e;simp only[a4,a2,a6,H3,BC,Ag]
    by_cases h : e∈a8
    . simp[h,show e∈A2 from EI (e4 h)]
    . simp[h],G6.mono AG AG⟩
   have f7:∃(Q' ac:ℕ) (c':A6 n->Fin Q') (aa:A6 n->Fin ac),((Q'+ac:ℕ):J)<=(1-2*σ)*n/\Bn a4 c'/\Cv a4 c' (β/5)/\Bn a2 aa/\Cv a2 aa (β/5):=by
    have ec:∀ c:J,1<=(c+δ/1000)*n->(a4.Nonempty->∃ Qs:ℕ,(Qs:J)<=c*n/\BQ a4 Qs) ->∃(Q':ℕ) (c':A6 n->Fin Q'),(Q':J)<=(c+δ/1000)*n/\Bn a4 c'/\Cv a4 c' (β/5):=λ c hc hs=>by
     rcases a4.eq_empty_or_nonempty with hm | hne
     . exact⟨1,λ _=>⟨0,by omega⟩,by simpa using hc,by simp[hm,Bn],λ _=>Or.inl (by simp[Am,hm])⟩
     .
       obtain⟨Qs,gk,gh⟩:=hs hne;obtain⟨Q',c',bl,ax,an⟩:=Ha (r:=s) (α:=β/5) (by positivity) (by omega)
        (H.sub a4 (AG.trans aj)) (λ e h=>cf e (aj (AG h)) (Dk h)) gh
       have hf:2/((β/5)^2*s)<=δ/1000:=(DW (Bj (Yl (by positivity)) (DV (by omega))) (by norm_num)).2 (by nlinarith only[Dn (Bj (Yl hβ0) v) eu])
       exact⟨Q',c',by linarith only[bl,gk,AS hf p.le,show 2/((β/5)^2*s)*n=2*n/((β/5)^2*s) by ring],ax,an⟩
    have dg:∀ e∈a4,l<=#e/\(#e:J)<=(1+3*x)*l:=λ e h=>⟨(be e (AG h)).1,by simpa[x] using (be e (AG h)).2⟩
    have d4:a4.Nonempty->max ea e9<=l:=λ⟨e0,b9⟩=>by
     have:s < 2*l:=IZ (by push_cast;nlinarith only[LX (cf e0 (aj (AG b9)) (Dk b9)),(dg e0 b9).2,show 3*x<=1 by linarith only[ad,af,a0],D4 l])
     omega
    by_cases cd : (l:J) < (1/5 : J)*Y3 n
    .
      obtain⟨Q',c',bl,ax,an⟩:=ec (1-4/5/500) (by nlinarith only[bc,v]) λ hne=>
       cs (3*x) (by positivity) (by linarith only[bp,dr,show am<=dz from (W9 _ _).trans (Wl _ _)]) l ((Yj _ _).trans (d4 hne)) n d0 (by linarith only[cd]) (H.sub a4 (AG.trans aj)) dg
      let ac:=ceil ((n:J)/1500)+1;have gm:(n:J)/1500<=ac:=(by dsimp [ac];push_cast;linarith only[W1 ((n:J)/1500)]);have gl:(ac:J)<=n/1500+2:=by dsimp [ac];push_cast;linarith only[Nat.ceil_lt_add_one (show (0 : J)<=n/1500 by positivity)]
      obtain⟨dk,dn,br⟩:=EN aw n3 λ e=>decide (e∉Md);obtain⟨aa,_,bv,b4⟩:=b2 n ac b1 (by omega) (H.sub a2 (AG.trans bb)) (aw.filter λ e=>decide (e∉Md)) dk
       (by dsimp [Af.sub];rw[dn,cj];ext e;simp[a2]) (λ e h=>(cf e (bb (AG h)) (Dk h)).le) (λ _=>I)
       λ j hj=>by obtain⟨i,hi,_,hs⟩:=br j hj;simp only[Y2,Zt];nlinarith only[(Bf hs).trans (g3 i hi),gm,t,p]
      exact⟨Q',ac,c',aa,by rw[J5];nlinarith only[bl,gl,ag,t,a0,p],ax,an,bv,b4⟩
    .
      push Not at cd
      obtain⟨Q',c',bl,ax,an⟩:=ec (1-δ/500) (by nlinarith only[bc,a0]) λ hne=>
       ct (3*x) (by positivity) (by linarith only[bp,dr,show am<=e1 from (W9 _ _).trans (W9 _ _)]) l ((Yp _ _).trans (d4 hne)) n d1 bf.le (H.sub a4 (AG.trans aj)) dg
      have fg:(#a2:J)<=30*δ^3*n:=by
       have f0:(n:J)/25<=(l:J)^2:=by have:=Gy (by positivity) cd 2;rw[mul_pow,Jj p.le] at this;nlinarith only[this]
       have g1:(n:J)/30<=l*((l:J)-1):=by nlinarith only[f0,cd,GW (by linarith only[bc] : (30 : J)^2<=n)]
       exact HI (by nlinarith only[Fs (W:=a2) (by omega : 1<=l) (by omega : 2<=n) λ e h=>ev e (AG (AG h)),(HF AG:vol n a2<=vol n H3).trans du,Ar g1 (D4 #a2),Da (n:J)]) p
      let e3:=a2.equivFin;let aa : A6 n->Fin (#a2+1):=λ e=>if h : e∈a2 then (e3 ⟨e,h⟩).castSucc else Qx _;have ek:∀ a∈a2,∀ b∈a2,aa a=aa b->a=b:=λ _ a _ b hc=>by simp only[aa,Zz a,Zz b,Fin.castSucc_inj] at hc;exact Z8 Ju (e3.injective hc)
      refine⟨Q',#a2+1,c',aa,?_,ax,an,λ _ a _ b hn hc=>Zc (ek _ a _ b hc) hn,λ _=>Or.inl (card_le_one.2 λ _ a _ b=>ek _ (B9 a) _ (B9 b) ((A0.1 a).2.trans (A0.1 b).2.symm))⟩;push_cast;nlinarith only[bl,fg,AS (show 30*δ^3<=δ/2000 by nlinarith only[(Gy v.le al 2).trans_eq (by norm_num : (1/(10 : J)^10)^2=1/10^20),v]) p.le,ag,b0,p]
   obtain⟨Q',ac,c',aa,fd,ax,an,bv,b4⟩:=f7;let cq:=floor ((1-(3/2:J)*σ)*n);have bo:=Il ((1-(3/2:J)*σ)*n);have gn:Q'+ac<=cq:=Kj (by linarith only[fd,bo,ag])
   obtain⟨f4,_,_,_,d6⟩:=KL cc.2 gn c' aa;let o:A6 n->Fin cq:=λ e=>if e∈a4 then ⟨(c' e).val,by omega⟩ else ⟨Q'+(aa e).val,by omega⟩
   let Ch:=Hg.image o;let Gg:=G2∪G1;let ap:=Gg\Md;have cn:F a6 ap:=(disjoint_union_right.2 ⟨bd,cp⟩).mono AG AG
   have b7:a6∪ap=Lg:=by
    rw[<- union_sdiff_distrib,show A2∪Gg=H.edges by rw[<- union_assoc];exact bg]
    ext e;simp only[Lg,Md,Ag,A0,not_and,not_le];exact⟨λ⟨h,h2⟩=>⟨h,h2 h⟩,λ⟨h,h2⟩=>⟨h,λ _=>h2⟩⟩
   let ao:=D2 ++ D1;obtain⟨ft,gr,fk⟩:=EN ao (GX.2 ⟨n2.sublist (HL _ _),n1.sublist (HL _ _),λ _ a _ b q=>by subst q;exact AO.1 co (Bm.2 a) (Bm.2 b)⟩) λ e=>decide (e∉Md)
   let az:=ao.filter λ e=>decide (e∉Md);have fgl':az.toFinset=ap:=(by rw[gr,show ao.toFinset=Gg from EM];ext e;simp[ap]);obtain⟨a1,au,bs,bt⟩:=b2 n cq b1 (LO (by nlinarith only[bo,t,bc]))
    (H.sub ap λ _ h=>B9 (b7 ▸ D3 h)) az ft fgl' (λ _ h=>by have:=(A0.1 (b7 ▸ D3 h)).2;omega)
    (λ e=>(I\Ch)\(AH a6 e).image o) λ j hj=>by
     obtain⟨i,hi,hq,ed⟩:=fk j hj;set e:=az[j];have da:F (AU az j e) (AH a6 e):=cn.symm.mono (λ _ h=>fgl' ▸ Bm.2 (HJ (Bm.1 (B9 h)))) CC
     have gc:(#(AU az j e):J)+#(AH a6 e)<=(1-3*σ)*n+#Hg:=by
      by_cases hl : i < D2.length
      .
        have hj':z+i < u.length:=by dsimp [D2] at hl;rw[Fr] at hl;omega
        have dp:u[z+i]=e:=(by rw[<- hq];dsimp [ao,D2];rw[List.getElem_append_left hl,IG]);have hF:AU az j e⊆AU u (z+i) e:=λ _ h=>Hq d3 (by have h1:=ed h;unfold AU at h1 ⊢;rw[List.take_append_of_le_length (by omega)] at h1;rwa[<- hq])
        linarith only[F9 hF (AG:a6⊆(u.take z).toFinset∪Hg) da,dp ▸ o2 (z+i) hj' (by omega)]
      .
        set m:=i-D2.length;have gy:D2.length=u.length-z:=Fr;have hi':a3+m < a9.length:=by dsimp [ao,D2,D1] at hi ⊢;rw[List.length_append,Fr,Fr] at hi;omega
        have dp:a9[a3+m]=e:=by rw[<- hq];dsimp [ao,D1];rw[HK (by omega),IG]
        have hF:AU az j e⊆AU a9 (a3+m) e:=λ _ h=>by
         obtain⟨ht,hi⟩:=A0.1 (ed h);rw[show ao.take i=D2 ++ D1.take m by dsimp [ao];rw[List.take_append,List.take_of_length_le (by omega)],EM,BC] at ht
         exact ht.elim (λ h2=>A0.2 ⟨Bm.2 ((List.take_sublist_take_left (by omega : a3<=a3+m)).subset (Bm.1 (ay h2))),by rwa[<- hq]⟩) λ h1=>Hq bq (A0.2 ⟨h1,by rwa[<- hq]⟩)
        nlinarith only[F9 hF (AG.trans (union_subset_union b6 Subset.rfl) : a6⊆(a9.take a3).toFinset∪Hg) da,dp ▸ o1 _ hi' (by omega),k,t,p]
     linarith only[IV Ch (AH a6 e) o,gc,DJ Hg o,ba,bo,ag]
   let a5:A6 n->Fin cq:=λ e=>if e∈a6 then o e else a1 e
   refine Or.inl (Ll hγ₁0 hγ₁l hβl ce H ds dl dm (by nlinarith only[Wt (show 0<=(1-(3/2 : J)*σ)*n by nlinarith only[t,p]),hσ0,p])
    (b7 ▸ Fc (cc.1 ▸ f4 ax bv) bs λ e h=>Dk (au e h)) ?_ ?_)
   .
     intro e h;have ha:e∈a6:=Ag.2 ⟨D3 h,AO.1 dw h⟩;change #(Am Lg a5 (a5 e))=1;rw[<- b7,show a5 e=o e by simp[a5,ha],DO cn,show Am ap a1 (o e)=∅ from CO λ f hf hq=>Dk (AG (au f hf)) (hq ▸ G4 o h),Jr]
     exact JB (cc.1 ▸ d6 _ an b4) ha (by linarith only[(A0.1 h).2,Bj hβ0 p])
   .
     intro c hh;change At Lg a5 c<=β*n;have h1:At Lg a5 c<=At a6 o c+At ap a1 c:=b7 ▸ FI cn o a1 c;have gj:At a6 o c<=β*n/4:=El (cc.1 ▸ d6 _ an b4) (by nlinarith only[hβ0,p]) (by positivity) λ e h hc=>b8 e (bm (AG h)) λ q=>hh e q (by rw[if_pos h];exact hc)
     have cg:At ap a1 c<=β*n/4:=El bt (by nlinarith only[hβ0,p]) (by positivity) λ e h _=>b8 e (B9 (b7 ▸ D3 h)) λ q=>AO.1 cn (Ag.2 ⟨D3 q,AO.1 dw q⟩) h
     linarith only[h1,gj,cg,Bj hβ0 p]
 .
   right;push Not at bf;clear ct cs fj fi eu d1 d0 g3 n3 cj du bb ds dl dm ee ag ch
   have e2:∀ e∈a8,(1-δ)*Y3 n<=#e/\(#e:J)<=(1+δ)*Y3 n:=λ e h=>by
    refine⟨bf.trans (CB (be e h).1),(be e h).2.trans ((Ar (GW ca) (by positivity)).trans ?_)⟩
    have gg:(1+3*x*(1:J)^4)/Y3 (1-4*σ)<=1+δ:=(Bx (Q2.2 (by linarith only[t]))).2 (by nlinarith only[GW (by nlinarith only[b0,v,a0] : (1-δ/2)^2<=1-4*σ),ad,af,v,a0])
    rw[sqrt_div p.le];exact (AS gg (J2 _)).trans_eq' (by ring)
   have fa:∀ e∈H.edges,(#e:J)<=δ*n/2:=λ e h=>by
    by_cases hw : e∈a8
    .
      have h5:(1+δ)*Y3 n<=(δ/2)*(Y3 n*Y3 n):=by nlinarith only[(Bx v).1 (GW (show (10/δ)^2<=n from (Ik em).trans_eq' (by ring))),a0,J2 (n:J)]
      rw[Q0 p.le] at h5;linarith only[(e2 e hw).2,h5]
    .
      have fz:vol n {e}<=δ^3:=by linarith only[G0 H aj (HG.2 h) (disjoint_singleton_right.2 hw),c9]
      have g4:(#e:J)*((#e:J)-1)<=vol n {e}*n^2:=by have:=H.card_ge_two e h;simpa using Fs (W:={e}) (by omega : 1<=#e) (by omega : 2<=n) λ _ hf=>by rw[Z2.1 hf]
      have bi:(#e:J)^2/2<=δ^3*n^2:=(by nlinarith only[g4,fz,Lk (H.card_ge_two e h),Da (n:J)]);have g8:(#e:J)^2<=(δ*n/2)^2:=by nlinarith only[bi,AS (show 2*δ^3<=δ^2/4 by nlinarith only[a0,Da δ]) (Da (n:J))]
      exact (sqrt_le_left (by positivity)).2 g8 |>.trans' (by rw[Qc (D4 #e)])
   obtain⟨o,dy,db⟩:=d9 n hne (H.sub A2 bm) λ e h=>bf.trans (CB (ev e h));let Ch:=Hg.image o
   obtain⟨Cm,dd,de⟩:=Yi (by
    have h1:=Y1 (I:O (Fin n)) Ch;simp only[Y2,Zt,univ_inter] at h1;have:floor (d*n)+#Ch<=n:=Kj (by push_cast;nlinarith only[Wt (show 0<=d*n by positivity),DJ Hg o,dt,k,p])
    omega:floor (d*n)<=#(I\Ch))
   have eb:Md⊆G1:=by
    obtain⟨e0,b9⟩:(bz∩a8).Nonempty:=W0.2 λ hm=>by linarith only[G0 H (fm.trans ak) aj (Wy.2 hm),cr,c9,af]
    have f2:2*(s:J)<=bn:=(by nlinarith only[(Cx (EJ g 10)).1 (bf.trans ((CB (be e0 (AX.1 b9).2).1).trans (e7 e0 (AX.1 b9).1))),(Bx (EJ g 10)).1 (GW (Ik en)),a0,EJ g 10]);intro e he;rcases BC.1 (p1.1.symm ▸ Ag.2 ⟨B9 he,AO.1 dw.symm he⟩:e∈A1∪G1) with gq | h1g
    . linarith only[CB (A0.1 he).2,CB (ew e gq),f2,DV (by omega : 0 < s)]
    . exact h1g
   obtain⟨a1,au,bs,bt⟩:=b2 n n b1 (by omega) (H.sub G2 (ay.trans ak)) D2 (n2.sublist (HL _ _)) rfl
    (λ e h=>(cf e (ak (ay h)) λ hm=>AO.1 co h (eb hm)).le) (λ e=>(I\Ch)\(AH A2 e).image o) λ j hj=>by linarith only[IV Ch (AH A2 D2[j]) o,JA d3 hj bd.symm (Subset.rfl:A2⊆(u.take z).toFinset∪Hg),o2 (z+j) (by dsimp [D2] at hj;rw[Fr] at hj;omega) (by omega),DJ Hg o,ba,Bj hσ0 p]
   let a5:A6 n->Fin n:=λ e=>if e∈A2 then o e else a1 e;obtain⟨av,b3,f8,f9⟩:=d5 n n cz (by omega) (H.sub G1 λ _ h=>AG (p1.1 ▸ D3 h)) D1 (n1.sublist (HL _ _)) rfl
    (λ _ h=>by have:=bh _ (AG (p1.1 ▸ D3 h));omega) (λ e=>Cm\(AH (A2∪G2) e).image a5) λ j hj=>by have hS:A2∪G2⊆(a9.take a3).toFinset∪Hg:=Ho (Ho (b6.trans EI) Kh) (ay.trans EI);linarith only[Ih Cm ((AH (A2∪G2) D1[j]).image a5),DJ (AH (A2∪G2) D1[j]) a5,JA bq hj (disjoint_union_right.2 ⟨cp.symm,co.symm⟩) hS,o1 (a3+j) (by dsimp [D1] at hj;rw[Fr] at hj;omega) (by omega),show d*n-1<=#Cm by rw[de];exact Il (d*n),dt,ei,Bj g p]
   have b5:F (A2∪G2) G1:=disjoint_union_left.2 ⟨cp,co⟩;let w:A6 n->Fin n:=λ e=>if e∈A2∪G2 then a5 e else av e
   have v1:∀ c,c∉Ch->At A2 o c<=β*n/2:=λ c dq=>
    (K3 (by positivity) (db c) λ e h=>b8 e (bm (B9 h)) λ q=>dq ((A0.1 h).2 ▸ G4 o q)).trans_eq (by ring)
   have v2:∀ c,At G2 a1 c<=β*n/4:=λ c=>El bt (by nlinarith only[hβ0,p]) (by positivity) λ e h _=>b8 e (ak (ay h)) λ q=>AO.1 bd (D3 q) h
   refine⟨a8,w,Cm,aj,e2,by linarith only[c9,af],DU.1 (bg ▸ Fc (Fc (DU.2 dy) bs λ e h=>Dk (au e h)) f8 λ e h=>Dk (b3 e h)),?_,by rw[de];exact Wt (by positivity),?_,?_,?_⟩
   .
     rintro c ⟨e,bk,rfl⟩;have el:=G4 o bk;change At H.edges w (w e)<=δ*n;unfold At;rw[<- bg,show w e=o e by simp[w,a5,show e∈A2 from D3 bk],DO b5,DO bd,show Am G2 a1 (o e)=∅ from CO λ f hf hq=>Dk (AG (au f hf)) (hq ▸ el),show Am G1 av (o e)=∅ from CO λ f hf hq=>Dk (dd (AG (b3 f hf))) (hq ▸ el),Jr,Jr]
     exact (K3 (by positivity) (db (o e)) λ f hf=>fa f (bm (B9 hf))).trans_eq (by ring)
   . intro e h;have hg:=eb h;dsimp [w];rw[if_neg (J7.1 b5 hg)];exact AG (b3 e hg)
   .
     intro c hc;change At H.edges w c<=y*n;have ci:=(FI b5 a5 av c).trans (Q7 (FI bd o a1 c) le_rfl);rw[bg] at ci;have gi:At G1 av c<=y/2*n:=El f9 le_rfl (by positivity) λ e h _=>(b8 e (AG (p1.1 ▸ D3 h)) λ q=>AO.1 cp (D3 q) h).trans (by nlinarith only[hβl,hγ₁0,p])
     nlinarith only[ci,v1 c (Dk (dd hc)),v2 c,gi,hβl,hγ₁0,p]
   .
     intro c hm hh;have dq:c∉Ch:=λ h=>by obtain⟨e,bk,rfl⟩:=Z9.1 h;exact hh e bk (by simp[w,a5,show e∈A2 from D3 bk])
     change At H.edges w c<=β*n
     have ci:At H.edges w c<=At A2 o c+At G2 a1 c:=by unfold At;rw[<- bg,DO b5,show Am G1 av c=∅ from CO λ e he hq=>hm (hq ▸ AG (b3 e he)),Jr];exact FI bd o a1 c
     linarith only[ci,v1 c dq,v2 c,Bj hβ0 p]
abbrev A8:=@A7
abbrev Bw:=@Aj
abbrev Bp:=@A5
abbrev H8:=@Aq
abbrev Ex:=@Ap
abbrev IS:=@Wy
abbrev IQ:=@W0
abbrev IR:=@Zh
abbrev F2:=@Z8
abbrev Ie:=@Zu
abbrev L8:=@Jc
abbrev Go:=@W1
abbrev KI:=@CE
abbrev IT:=@W6
abbrev If:=@Yt
abbrev H7:=@Zt
abbrev GV:=@Y1
abbrev Bz:=@B4
abbrev Be:=@Yb
abbrev FR:=@disjoint_union_left
abbrev GR:=@disjoint_union_right
abbrev Ad:=@AT
abbrev FQ:=@Zd
abbrev FP:=@Z2
abbrev BL:=@Zg
abbrev Cw:=@Zp
abbrev Dp:=@Y4
abbrev Ib:=@subset_biUnion_of_mem
abbrev FA:=@It
lemma BX{α}[W2 α]{x:α}:x∈(I:O α):=Z0 x
lemma F1(k:ℕ):(0:J)<=k:=Y7 k
lemma JX{n}(A:A6 n):#A<=n:=(Yv A).trans_eq (H7 n)
def IB{n}(R:Ah n)(U:A6 n):=U.image (A8 R ·∩U)∪U.image (A8 R ·\U)
def FT{n}(R:Ah n)(E:Cj n):Ah n where
 Adj u v:=R.Adj u v/\{u,v}∉E
 symm:=⟨λ _ _ ⟨h,hn⟩=>⟨h.symm,λ m=>hn (by rwa[Wf])⟩⟩
 loopless:=⟨λ u ⟨h,_⟩=>R.loopless.irrefl u h⟩
def Dx{n ℓ}(R:Ah n)(M:Fin ℓ->Cj n):=FT R (I.biUnion M)
lemma EG{n}{R:Ah n}{E}:FT R E<=R:=λ _ _ h=>h.1
lemma GS{n}{R:Ah n}{E}{ρ a:J}(h:DM R ρ a):DM (FT R E) ρ a:=λ S T d c b=>(J6.2 (Ee EG S T)).trans (h S T d c b)
lemma EF{a b:ℕ}(h:(a:J)<=b):a<=b:=J6.1 h
lemma FO{a b:ℕ}(h:(a:J) < b):a < b:=X1.1 h
lemma C4{a b:ℕ}(h:a<=b):(a:J)<=b:=J6.2 h
lemma FW{x:J}{n:ℕ}(h:⌈x⌉₊<=n):x<=n:=(Go x).trans (C4 h)
lemma Gn{α}[Z5 α](A B C:O α):A\(B∪C)=(A\B)\C:=by ext;simp;tauto
lemma Hj{α}[Z5 α](A B C:O α):A∩(B\C)=(A∩B)\C:=by ext;simp;tauto
lemma Fm{n}(A B:A6 n):A∩(I\B)=A\B:=by ext;simp
lemma FB{n ℓ}(R:Ah n)(M:Fin ℓ->Cj n)(c:∀ i,Ex R (M i))(u:Fin n)(B:A6 n):(#(A8 R u∩B):J)<=#(A8 (Dx R M) u∩B)+ℓ:=by
 have d:(A8 R u∩B)\(A8 (Dx R M) u∩B) ⊆
  I.biUnion λ i=>A8 (AK (M i)) u:=λ v a=>by
  simp only[Ag,AX,Ad,Dx,FT,BN,Z0,Yc] at a;have⟨i,b⟩:∃ i,({u,v}:A6 n)∈M i:=(by by_contra h;exact a.2 ⟨⟨a.1.1,h⟩,a.1.2⟩);exact BN.2 ⟨i,BX,Ad.2 ⟨R.ne_of_adj a.1.1,b⟩⟩
 have e:#((A8 R u∩B)\(A8 (Dx R M) u∩B))<=ℓ:=(AP d).trans <| IT.trans <| (Zl λ i _=>AI (c i).1 u).trans (by simp);have:=Zn (show A8 (Dx R M) u∩B⊆A8 R u∩B from
  inter_subset_inter_right λ v a=>Ad.2 (Ad.1 a).1)
 exact_mod_cast (by omega : #(A8 R u∩B)<=#(A8 (Dx R M) u∩B)+ℓ)
lemma L7{c:J}{n:ℕ}(b:0<=c)(h:⌈c^6⌉₊<=n):c<=(n:J)^(1/6:J):=by have a:=rpow_le_rpow (Jp b 6) (FW h) (by norm_num : (0 : J)<=1/6);rw[<- rpow_natCast,<- rpow_mul b] at a;simpa using a
lemma JV{n:ℕ}(a:(0:J) < n):(n:J)^(1/6:J)*√n=(n:J)^(2/3:J):=by rw[sqrt_eq_rpow,<- rpow_add a];norm_num
lemma GU{α}[Z5 α](A B:O α):(#A:J)-#B<=#(A\B):=by
 have:=GV A B;have:=AP (Y5 (s₁:=A) (s₂:=B));have : (#A:J)<=#(A\B)+#B:=by exact_mod_cast (by omega : #A<=#(A\B)+#B)
 linarith only[this]
lemma Ep{n}(A:A6 n):(#(I\A):J)=n-#A:=by rw[B0 (Y6 A)];simp
lemma JW{α β}[W2 α][W2 β][Z5 α][Z5 β](f:α->β)(b:Injective f)(P:β->Prop)[Zs P][Zs λ a=>P (f a)]:(#(I.filter λ a=>P (f a)):J)<=#(I.filter P):=C4 (Bt f (λ _ c=>A0.2 ⟨BX,(A0.1 c).2⟩) λ _ _ _ _=>(b ·))
lemma GQ{n}(A B:Cj n):A5 (A∪B)=A5 A∪A5 B:=union_biUnion
lemma L9{n}{f R:Ah n}(c:f<=R){M}(d:Ex f M):Ex R M:=⟨d.1,λ e g=>let ⟨a,b,h1,h2⟩:=d.2 e g;⟨a,b,h1,c h2⟩⟩
lemma Ic{n}{A B:Cj n}(j:H8 A)(i:H8 B)(f:F (Bp A) (Bp B)):H8 (A∪B):=λ h e g d c=>by
 rcases BC.1 e with a | a <;> rcases BC.1 d with b | b
 . exact j _ a _ b c
 . exact f.mono (Ib id a) (Ib id b)
 . exact f.symm.mono (Ib id a) (Ib id b)
 . exact i _ a _ b c
lemma Ea{n}{H:Af n}{R:Ah n}{ρ γ i a:J}{d}(b:0<=ρ)(k:Bv H R ρ γ i a d){X}(j:X∈d){u}(h:u∈B5 H.m4 a):ρ*(#X-a*n)-γ*n<=#(A8 R u∩X)/\ρ*(#(I\X)-a*n)-γ*n<=#(A8 R u\X):=by
 have g:A7 (AR H.m4 (B5 H.m4 a)) u=A7 H.m4 u:=by ext v;simp[A7,AR,h]
 have c:(1-a)*n<=#(A8 H.m4 u):=(A0.1 h).2;have e : (#(A8 H.m4 u∪X) : J)+#(A8 H.m4 u∩X)=#(A8 H.m4 u)+#X:=by exact_mod_cast card_union_add_card_inter _ X
 have f:=k.2.1.2 X j u;rw[g] at f;have m : (#X:J)-a*n<=#(A8 H.m4 u∩X):=by linarith only[c,B8 (A8 H.m4 u∪X),e]
 have l:(#(I\X):J)-a*n<=#(A8 H.m4 u\X):=by linarith only[c,GU (A8 H.m4 u) X,Ep X]
 exact⟨by linarith only[Ar m b,(Be.1 f.1).1],by linarith only[Ar l b,(Be.1 f.2).1]⟩
lemma Kd{α}[Z5 α]{k}(A:Fin k->O α)(c:∀ i,i.1 < #(A i)):∃ f:Fin k->α,Injective f/\∀ i,f i∈A i:=by
 induction k with
 | zero=>exact⟨X2,λ i=>i.elim0,λ i=>i.elim0⟩
 | succ k ih=>
  have⟨f,m,l⟩:=ih (A ∘ Fin.castSucc) λ i=>c i.castSucc;have⟨x,g⟩ : (A (Qx k)\I.image f).Nonempty:=by rw[<- Zv];have:=GV (A (Qx k)) (I.image f);have : #(A (Qx k)∩I.image f)<=k:=(AP Y5).trans (If.trans_eq (by simp));have:=c (Qx k);simp at this;omega
  have⟨b,a⟩:=Ag.1 g;refine⟨Fin.snoc f x,λ i j=>?_,λ i=>Yw (by simpa using b) (λ j=>by simpa using l j) i⟩;refine Yw ?_ (λ e=>?_) i <;> refine Yw ?_ (λ d=>?_) j <;> intro h
  . rfl
  . simp at h;exact Zc (h ▸ Dp f (Z0 d)) a
  . simp at h;exact Zc (h.symm ▸ Dp f (Z0 e)) a
  . exact F2 Fin.castSucc (m (by simpa using h))
lemma L6{n k}(R:Ah n)(P:Fin k->Cj n->Prop)(b:∀ ℓ (hℓ:ℓ < k) (M:Fin ℓ->Cj n),(∀ i,Ex R (M i))->∃ N,Ex (Dx R M) N/\P ⟨ℓ,hℓ⟩ N):∃ M:Fin k->Cj n,(∀ i,Ex R (M i))/\(∀ i j,i≠j->F (M i) (M j))/\∀ i,P i (M i):=by
 induction k with
 | zero=>exact⟨X2,λ i=>i.elim0,λ i=>i.elim0,λ i=>i.elim0⟩
 | succ k ih=>
  have⟨M,p,f,q⟩:=ih (P ∘ Fin.castSucc) fun ℓ hℓ=>b ℓ (Nat.lt_succ_of_lt hℓ);have⟨N,o,d⟩:=b k (Nat.lt_succ_self k) M p;have m a:F (M a) N:=AO.2 λ e s r=>
   let ⟨_,_,hxy,ha⟩:=o.2 e r;ha.2 (BN.2 ⟨a,BX,hxy ▸ s⟩)
  refine⟨Fin.snoc M N,λ i=>Yw (by simpa using L9 EG o) (λ j=>by simpa using p j) i,λ i j=>?_,λ i=>Yw (by rw[Fin.snoc_last];exact d) (λ j=>by simpa using q j) i⟩
  refine Yw ?_ (λ l=>?_) i <;> refine Yw ?_ (λ g=>?_) j <;> intro c
  . exact Zc rfl c
  . simpa using (m g).symm
  . simpa using m l
  . simpa using f l g λ h=>c (F2 Fin.castSucc h)
lemma Ka{n k:ℕ}{ρ q d:J}(m:0 < ρ)(z:0 < q)(p:q<=ρ/2)(y:q*n<=ρ*d){R:Ah n}(hR:DM R ρ q)(U:A6 n)(c:Fin k->A6 n)(hA:∀ i,2*ρ*#(U\c i)<=d)(a0:∀ i,∀ w∈U\c i,d+k<=#(A8 R w\(U∪c i))):∃ M:Fin k->Cj n,(∀ i,Ex R (M i))/\(∀ i,F (Bp (M i)) (c i))/\(∀ i j,i≠j->F (M i) (M j))/\KI (λ i=>c i∪Bp (M i)) U:=by
 have⟨M,hM,a1,t⟩:=L6 R (λ i N=>F (Bp N) (c i)/\U⊆c i∪Bp N) fun ℓ hℓ M hM=>by
  let e:Fin k:=⟨ℓ,hℓ⟩;let A:=U\c e;let B:=I\(U∪c e);have v : F A B:=AO.2 λ _ ha hb=>(Ag.1 hb).2 (BL _ (Ag.1 ha).1);have l w (hw:w∈A) : d<=#(A8 (Dx R M) w∩B):=by have hd:=FB R M hM w B;rw[Fm] at hd;linarith only[hd,a0 e w hw,C4 hℓ.le]
  have⟨N,r,g,f⟩:∃ N,Ex (Dx R M) N/\A⊆Bp N/\Bp N⊆A∪B:=by
   by_cases o : q*n<=ρ*#A
   .
    have⟨N,r,_,g,f,_⟩:=FY (Dx R M) A B z (by linarith only[m,p])
     v (GS hR) o λ w hw=>(hA e).trans (l w hw)
    exact⟨N,r,g,f⟩
   .
    have a2:(#A:J)<=d:=le_of_mul_le_mul_left ((lt_of_not_ge o).le.trans y) m;have⟨N,r,_,g,f,_⟩:=AF (Dx R M) A B v λ S hS=>by
     rcases S.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
     . simp
     . exact (AP hS).trans <| (EF (a2.trans (l a (hS ha)))).trans <| AP λ b hb=>A0.2 ⟨(AX.1 hb).2,a,ha,Ad.1 (AX.1 hb).1⟩
    exact⟨N,r,g,f⟩
  refine⟨N,r,AO.2 λ x hx s=>?_,λ u hu=>?_⟩
  . rcases BC.1 (f hx) with h | h;exact (Ag.1 h).2 s;exact (Ag.1 h).2 (Cw _ s)
  . by_cases hc : u∈c e;exact BL _ hc;exact Cw _ (g (Ag.2 ⟨hu,hc⟩))
 exact⟨M,hM,λ i=>(t i).1,a1,λ i=>(t i).2⟩
lemma Kc{n k:ℕ}{ρ ξ o:J}(a3:0 < ρ)(af:ρ<=1)(a0:0 < o)(a1:o<=ρ/20)(ak:ξ<=o){R:Ah n}(hR:DM R ρ ξ){U S:A6 n}(aq:S⊆U)(P:Prop)(d:Fin k->A6 n)(hk:∀ i,k < #(U\d i))(ai:∀ i,100000/ρ^4+1<=#(U\d i))(ag:∀ i,ξ*n+o<=o*#(U\d i))(ah:∀ i,∀ w∈U\d i,3/4*ρ*#(U\d i)+1+k<=#(A8 R w∩(U\d i)))(a8:P->∀ i,∀ u∈U\d i,k < #(A8 R u\(U∪d i)))(aj:¬ P->∀ i,k < #(S\d i)):∃ N:Fin k->Cj n,(∀ i,Ex R (N i))/\(∀ i,F (Bp (N i)) (d i))/\(∀ i j,i≠j->F (N i) (N j))/\(P->KI (λ i=>d i∪Bp (N i)) U)/\(¬ P->Bk (λ i=>d i∪Bp (N i)) U S):=by
 let C i:=U\d i;have⟨u,ab,p,an⟩ : ∃ u : Fin k->Fin n,Injective u/\(∀ i,u i∈C i)/\(¬ P->∀ i,u i∈S):=by
  by_cases s : P
  . have⟨u,hi,hm⟩:=Kd C λ i=>i.2.trans (hk i);exact⟨u,hi,hm,(Zc s ·)⟩
  . have⟨u,hi,hm⟩:=Kd (λ i=>S\d i) λ i=>i.2.trans (aj s i);exact⟨u,hi,λ i=>Ag.2 ⟨aq (Ag.1 (hm i)).1,(Ag.1 (hm i)).2⟩,λ _ i=>(Ag.1 (hm i)).1⟩
 have⟨v,y⟩:∃ v:Fin k->Fin n,P->∀ i,v i∈A8 R (u i)\(U∪d i):=by
  by_cases s : P
  . have hne i:=Zv.1 (Nat.zero_lt_of_lt (a8 s i (u i) (p i)));exact⟨λ i=>(hne i).choose,λ _ i=>(hne i).choose_spec⟩
  . exact⟨u,(Zc · s)⟩
 let V i:=if Odd #(C i) then (C i).erase (u i) else C i;have z i : V i⊆C i:=by dsimp only[V];split_ifs;exact Je _ _;exact Subset.rfl
 have a6 i:(#(C i):J)-1<=#(V i)/\(#(V i):J)<=#(C i):=⟨by dsimp only[V];split_ifs;rw[Zm (p i),Yf (Zv.2 ⟨_,p i⟩),Wh];linarith,Bf (z i)⟩;have⟨M',a7,l,q⟩:=L6 R (λ i M=>Bp M=V i) fun ℓ hℓ M hM=>by
  let c:Fin k:=⟨ℓ,hℓ⟩;refine FX (Dx R M) (V c) a3 af a0 a1
   (by dsimp only[V];split_ifs with ho;rw[Zm (p c)];have⟨m,hm⟩:=ho;exact⟨m,by omega⟩;exact Nat.not_odd_iff_even.1 ho)
   (by linarith only[ai c,(a6 c).1]) (λ A _ B _ hd hA hB=>?_) (λ w hw=>?_)
  . have a4:ξ*n<=o*#(V c):=(by nlinarith only[ag c,(a6 c).1,a0]);exact (GS (E:=I.biUnion M) hR A B hd (a4.trans hA) (a4.trans hB)).trans (by gcongr)
  .
    have hs:A8 R w∩C c⊆(A8 R w∩V c)∪{u c}:=λ x r=>by
     rcases eq_or_ne x (u c) with rfl | hne;exact Cw _ (L8 _);refine BL _ (AX.2 ⟨(AX.1 r).1,?_⟩);dsimp only[V];split_ifs;exact Yh.2 ⟨hne,(AX.1 r).2⟩;exact (AX.1 r).2
    have t:(#(A8 R w∩C c):J)<=#(A8 R w∩V c)+1:=(by simpa using (Bf hs).trans (Do _ _));nlinarith only[ah c w (z c hw),t,FB R M hM w (V c),C4 hℓ.le,(a6 c).2,a3]
 let N i:=if P/\Odd #(C i) then insert ({u i,v i} : A6 n) (M' i) else M' i;have ad i e (he:e∈M' i) : e⊆U:=λ x r=>(Ag.1 (z i (q i ▸ BN.2 ⟨e,he,r⟩))).1;have g a b (s:P) : ({u a,v a} : A6 n)∉M' b:=λ hm=>(Ag.1 (y s a)).2 (BL _ (ad b _ hm (by simp)));have ae i : Bp (insert ({u i,v i} : A6 n) (M' i))={u i,v i}∪V i:=by rw[<- q i];simp[A5]
 refine⟨N,λ i=>?_,λ i=>?_,λ i j hne=>?_,λ s i w a2=>?_,λ ac=>?_⟩
 .
   dsimp only[N];split_ifs with h
   .
     have ap:=Ad.1 (Ag.1 (y h.1 i)).1;refine⟨?_,λ e he=>by rcases FQ.1 he with rfl | hm;exact⟨_,_,rfl,ap⟩;exact (a7 i).2 e hm⟩;rw[insert_eq];refine Ic (by simp[Aq]) (a7 i).1 (AO.2 λ x r hm=>?_);rw[show Bp ({({u i,v i} : A6 n)} : Cj n)={u i,v i} by simp[A5]] at r;simp only[FQ,FP] at r;rcases r with rfl | rfl
     . rw[q i] at hm;dsimp only[V] at hm;rw[if_pos h.2] at hm;exact notMem_erase _ _ hm
     . have⟨e,he,al⟩:=BN.1 hm;exact (Ag.1 (y h.1 i)).2 (BL _ (ad i e he al))
   . exact a7 i
 .
   dsimp only[N];split_ifs with h
   .
     rw[ae i,FR];refine⟨AO.2 λ x r a9=>?_,disjoint_sdiff_self_left.mono_left (z i)⟩;simp only[FQ,FP] at r;rcases r with rfl | rfl
     . exact (Ag.1 (p i)).2 a9
     . exact (Ag.1 (y h.1 i)).2 (Cw _ a9)
   . rw[q i];exact disjoint_sdiff_self_left.mono_left (z i)
 .
   dsimp only[N];have am (s:P):({u i,v i}:A6 n)≠{u j,v j}:=λ ao=>by
    have:u i∈({u j,v j}:A6 n):=ao ▸ Ie _ _;simp only[FQ,FP] at this;rcases this with h | h
    . exact hne (ab h)
    . exact (Ag.1 (y s j)).2 (BL _ (h ▸ (Ag.1 (p i)).1))
   split_ifs with t h2 h2
   . rw[disjoint_insert_left,disjoint_insert_right,FQ];exact⟨not_or.2 ⟨am t.1,g i j t.1⟩,g j i t.1,l i j hne⟩
   . exact disjoint_insert_left.2 ⟨g i j t.1,l i j hne⟩
   . exact disjoint_insert_right.2 ⟨g j i h2.1,l i j hne⟩
   . exact l i j hne
 .
   by_cases a5 : w∈d i;exact BL _ a5
   refine Cw _ ?_;dsimp only[N]
   by_cases ho : Odd #(C i)
   . rw[if_pos ⟨s,ho⟩,ae i];dsimp only[V];rw[if_pos ho];rcases eq_or_ne w (u i) with rfl | hne;exact BL _ (Ie _ _);exact Cw _ (Yh.2 ⟨hne,Ag.2 ⟨a2,a5⟩⟩)
   . rw[if_neg (λ h=>ho h.2),q i];dsimp only[V];rw[if_neg ho];exact Ag.2 ⟨a2,a5⟩
 .
   have f i:U\(d i∪Bp (N i))⊆{u i}:=λ w hw=>by
    have⟨a2,aa⟩:=Ag.1 hw;have t : w∉V i:=λ h=>aa (Cw _ (by dsimp only[N];rw[if_neg (λ h'=>ac h'.1),q i];exact h));have h2 : w∈C i:=Ag.2 ⟨a2,λ h=>aa (BL _ h)⟩;dsimp only[V] at t;split_ifs at t;· by_contra h;exact t (Yh.2 ⟨mt FP.2 h,h2⟩)
    . exact Zc h2 t
   refine⟨λ i=>⟨(AP (f i)).trans (by simp),(f i).trans (Wk.2 (an ac i))⟩,λ w hw i j hi hj=>ab ((FP.1 (f i (Ag.2 ⟨hw,hi⟩))).symm.trans (FP.1 (f j (Ag.2 ⟨hw,hj⟩))))⟩
lemma Kb{m K}(f : 0 < K)(j : Fin K)(E : (Fin m->Bool)->Prop) : (FA m K f).prob (λ a=>E (λ i=>decide (a i=j)))=(AL m (λ _=>1/(K : J)) (λ _=>by positivity) (λ _=>div_le_one_of_le₀ (by exact_mod_cast f) (F1 K))).prob E:=by
 have k:(0:J) < K:=by exact_mod_cast f
 let e (a:Fin m->Fin K) i:=decide (a i=j);let p : J:=1/K;unfold Az.prob;rw[<- sum_fiberwise_of_maps_to (g:=e) (t:=I.filter E) λ a d=>A0.2 ⟨BX,(A0.1 d).2⟩];refine Zb rfl λ b n=>?_;rw[show (I.filter λ a=>E (e a)).filter (λ a=>e a=b)=I.filter (λ a=>e a=b) by ext a;simp only[A0,Z0,Yc];exact⟨(·.2),λ h=>⟨h.symm ▸ (A0.1 n).2,h⟩⟩]
 have o : ∑ a with e a=b,(FA m K f).w a=∑ a : Fin m->Fin K,∏ i,if decide (a i=j)=b i then p else 0:=by
  rw[<- sum_filter_add_sum_filter_not I (λ a=>e a=b) λ a=>∏ i,if decide (a i=j)=b i then p else 0,sum_eq_zero (s:=I.filter λ a=>¬ e a=b) λ a d=>by have⟨i,l⟩:∃ i,decide (a i=j)≠b i:=(by by_contra h;push Not at h;exact (A0.1 d).2 (funext h));exact prod_eq_zero (Z0 i) (if_neg l),add_zero]
  exact Zb rfl λ a d=>by dsimp only[FA,It,AA,CN];exact prod_congr rfl λ i _=>by rw[if_pos (congrFun (A0.1 d).2 i)]
 rw[o,<- Fintype.prod_sum λ i c=>if decide (c=j)=b i then p else 0];refine prod_congr rfl λ i _=>?_;dsimp only[AL,AA,BB];cases b i
 .
   rw[show (∑ c : Fin K,if decide (c=j)=false then p else 0)=((I.erase j).card : J)*p by rw[<- CM,<- Wu];refine Zb (by ext c;simp) λ _ _=>rfl]
   rw[Zm (Z0 j),Y2,H7,Yf f,Wh];dsimp only[p];simp;field_simp [k.ne']
 . simp[p,sum_ite_eq']
lemma JU{m K}(f:0 < K){e}[W2 e](a:e->(Fin m->Fin K)->Prop){b:J}(h:∀ q,(FA m K f).prob (a q)<=b)(g:(Fintype.card e:J)*b < 1):∃ d:Fin m->Fin K,∀ q,¬ a q d:=by have⟨d,c⟩:=(FA m K f).exists_not_of_prob_lt_one <| ((FA m K f).nc I a).trans_lt <| ((Ax λ q _=>h q).trans_eq (by simp)).trans_lt g;push Not at c;exact⟨d,λ q=>c q (Z0 q)⟩
lemma LS{m K}(e : 0 < K)(j : Fin K)(c : Fin m->J)(d : ∀ i,0<=c i){C t : J}(k : 0 < C)(a : ∀ i,c i<=C)(g : 0 < t) : (FA m K e).prob (λ f=>t < |(∑ i,c i*if decide (f i=j) then 1 else 0)-∑ i,c i*(1/K)|)<=2*Z6 (-t^2/(2*C*((∑ i,c i*(1/K))+t/3))):=by rw[Kb e j λ b=>t < |(∑ i,c i*if b i then 1 else 0)-∑ i,c i*(1/K)|];exact ((AL _ _ _ _).mu λ _ h=>h.le).trans (DR _ _ d k a g)
lemma LN{m K}(e:0 < K)(j:Fin K)(c:Fin m->J)(d:∀ i,0<=c i){C B:J}(k:0 < C)(a:∀ i,c i<=C)(g:0 < B-∑ i,c i*(1/K)) :
 let μ:=∑ i,c i*(1/K);let t:=B-μ;(FA m K e).prob (λ f=>B < ∑ i,c i*if decide (f i=j) then 1 else 0)<=Z6 (-t^2/(2*C*(μ+t/3))):=by
 intro μ t;rw[Kb e j λ b=>B < ∑ i,c i*if b i then 1 else 0];exact ((AL _ _ _ _).mu (E₂:=λ b=>μ+t<=∑ i,c i*if b i then 1 else 0)
  λ _ h=>by dsimp only[t];linarith only[h]).trans (CL _ _ d k a g)
lemma Ia{α}(E : O α)(f : α->J)(P : α->Prop)[Zs P] : ∑ i : Fin #E,(if P (E.equivFin.symm i).1 then f (E.equivFin.symm i).1 else 0)=∑ e∈E.filter P,f e:=by
 rw[<- Wu];exact sum_bij (λ i _=>(E.equivFin.symm i).1) (λ i h=>A0.2 ⟨(E.equivFin.symm i).2,(A0.1 h).2⟩)
  (λ _ _ _ _ h=>E.equivFin.symm.injective (Jb h))
  (λ e h=>⟨E.equivFin ⟨e,(A0.1 h).1⟩,A0.2 ⟨BX,by simpa using (A0.1 h).2⟩,by simp⟩)
  λ _ _=>rfl
def Gq(K a:ℕ)(j:Fin K):ℕ:=a/K+if j.1 < a % K then 1 else 0
lemma L5{K}(c:0 < K)(a:ℕ):∑ j:Fin K,Gq K a j=a:=by
 simp only[Gq,Yg,Ys,Y2,H7,smul_eq_mul,Qg,Nat.cast_id]
 have b:#{j:Fin K|j.1 < a % K}=a % K:=by
  trans #(I:O (Fin (a % K)))
  .
   exact J3 (λ j h=>⟨j.1,(A0.1 h).2⟩) (λ _ _=>BX) (λ _ _ _ _ h=>Ja (Fin.mk.inj h))
    λ x _=>⟨⟨x.1,x.2.trans (Nat.mod_lt a c)⟩,A0.2 ⟨BX,x.2⟩,rfl⟩
  . simp
 rw[b,Nat.div_add_mod]
lemma Lc{K}(c:0 < K)(a:ℕ)(j:Fin K):(a:J)/K-1<=Gq K a j/\(Gq K a j:J)<=a/K+1:=by
 have b:(0:J) < K:=by exact_mod_cast c
 have e:((a/K:ℕ):J)<=a/K:=(Cx b).2 (by exact_mod_cast Nat.div_mul_le_self a K);have d : (a:J)/K < ((a/K : ℕ) : J)+1:=(div_lt_iff₀ b).2 <| by
  have:(a:J) < (((a/K+1)*K:ℕ):J):=(by exact_mod_cast (by rw[Qn,one_mul,Y8];exact Nat.lt_mul_div_succ a c));push_cast at this;linarith only[this]
 dsimp only[Gq];split_ifs <;> push_cast <;> constructor <;> linarith only[e,d]
lemma Ke{n m}{o:Fin m->Cj n}(s:∀ a,H8 (o a)){w:Fin n}{S:Cj n}{T:O (Fin m)}(g:∀ e∈S,w∈e/\∃ a∈T,e∈o a):#S<=#T:=by
 rcases T.eq_empty_or_nonempty with rfl | ⟨j,_⟩
 . simp[Zx.2 λ e l=>by have⟨_,_,r,_⟩:=g e l;simp at r]
 .
  refine Bt (λ e=>if h : ∃ a∈T,e∈o a then h.choose else j)
   (λ e l=>by have h:=(g e l).2;rw[Zz h];exact h.choose_spec.1) λ f c d b i=>by have k:=(g f c).2;have q:=(g d b).2;rw[Zz k,Zz q] at i;by_contra p;exact AO.1 (s k.choose _ k.choose_spec.2 _ (i ▸ q.choose_spec.2) p) (g f c).1 (g d b).1
lemma LV{ρ r γ z ξ:J}{n k:ℕ}(H:Af n)(R:Ah n)(a9:Cj n)(S:A6 n)(o:Fin k->A6 n)(b:0 < ρ)(p:ρ<=1)(a2:0 < r)(l:r<=1/10000)(a:0 < γ)(g:γ<=ρ*r/10000)(y:z<=γ^2*ρ*r/10000)(a7:0 < ξ)(a6:ξ<=γ*ρ^2/1000)(al:ξ<=γ*ρ/10000)(c:(0:J) < n)(ah:1<=γ*ρ*r*n/10000)(am:100000/ρ^4+1<=γ*n/200)(hk:(k:J)<=z*n) :
 let U:=B5 H.m4 r;U∈a9->Bv H R ρ (10*γ) ξ r a9->S⊆U->((1-2*r)*n < #U->γ*n<=#S) ->
 (∀ i,FC (o i) γ z (IB R U∪{U,S})) ->
 ∃ N:Fin k->Cj n,(∀ i,Ex R (N i))/\(∀ i,F (Bp (N i)) (o i))/\(∀ i j,i≠j->F (N i) (N j))/\((#U:J)<=(1-2*r)*n->KI (λ i=>o i∪Bp (N i)) U)/\((1-2*r)*n < #U->Bk (λ i=>o i∪Bp (N i)) U S):=by
 intro U ad x au ao a5;have hR:=D9 b.le x.2.2;have v : γ<=1:=by nlinarith only[g,b,p,a2,l]
 have e:z<=γ*ρ*r/10000:=by have:γ^2<=γ:=(by nlinarith only[a,v]);nlinarith only[y,this,Bj b a2]
 have q:z<=γ*ρ/10000:=by nlinarith only[e,l,Bj a b]
 have s:z<=γ^2/10000:=by linarith only[y,Ar (show ρ*r<=1 by nlinarith only[b,p,a2,l]) (Yd γ)]
 have f:z<=γ/10000:=by nlinarith only[s,a,v]
 have ab i:γ*#U-z*n<=#(U\o i)/\(#(U\o i):J)<=γ*#U+z*n:=by have h:=Be.1 (a5 i U (by simp));exact⟨by linarith only[h.1],by linarith only[h.2]⟩
 have ak i u (hu:u∈U):=(Be.1 (a5 i _ (BL _ (Cw _ (Dp _ hu))))).1;by_cases m : (#U:J)<=n/100
 .
  have⟨M,h1,h2,h3,h4⟩:=Ka (d:=96/100*γ*ρ*n) b a7
   (by nlinarith only[a6,v,b,p])
   (by have : 0<=γ*ρ^2*n:=(by positivity);nlinarith only[a6,this,c])
   hR U o (λ i=>by have : (#(U\o i) : J)<=48/100*γ*n:=(by nlinarith only[(ab i).2,m,a,f,c]);nlinarith only[this,b])
   λ i u hu=>by
    have a0:=(Ag.1 hu).1;rw[Gn];have ae : 98/100*ρ*n<=#(A8 R u\U):=by have:=(Ea b.le x ad a0).2;have:=Ep U;have:=AS g c.le;nlinarith only[‹_<=(#(A8 R u\U):J)›,‹(#(I\U):J)=_›,this,m,l,b,p,c]
    nlinarith only[ak i u a0,Ar ae a.le,hk,AS q c.le]
  exact⟨M,h1,h2,h3,λ _=>h4,λ aa=>Zc m (by nlinarith only[aa,l,c])⟩
 .
  push Not at m;have t:1<=γ*ρ*n/10000:=(by nlinarith only[ah,l,show 0 < γ*ρ*n by positivity]);have ag : 1<=γ*n/10000:=(by nlinarith only[t,p,Bj a c]);have ac i : γ*n/150<=#(U\o i):=(by nlinarith only[(ab i).1,m,a,f,c]);let ξ':=200*ξ/γ;have a3 : 0 < ξ':=(by positivity);have⟨N,h1,h2,h3,h4,h5⟩:=Kc b p a3
   (by dsimp only[ξ'];rw[div_le_div_iff₀ a (by norm_num)];linarith only[al,Ye a.le b.le])
   (by dsimp only[ξ'];rw[Cx a];nlinarith only[v,a7])
   hR au ((#U:J)<=(1-2*r)*n) o
   (λ i=>FO (by nlinarith only[hk,ac i,f,a,c]))
   (λ i=>by linarith only[am,ac i,Bj a c])
   (λ i=>by have : ξ*n=ξ'*(γ*n/200):=(by dsimp only[ξ'];field_simp [a.ne']);nlinarith only[this,ac i,ag,a3,Bj a c])
   (λ i w hw=>by
    have aj:=(Ag.1 hw).1;rw[Hj];have av : 95/100*ρ*#U<=#(A8 R w∩U):=by have h2:ρ*(r*n)<=ρ*n/10000:=(by nlinarith only[l,Bj b c]);have h3 : γ*n<=ρ*n/10^8:=(by nlinarith only[g,h2,c]);nlinarith only[(Ea b.le x ad aj).1,h2,h3,m,b]
    have aq:=(Be.1 (a5 i _ (BL _ (BL _ (Dp _ aj))))).1;have a4 : γ*ρ*n/100<=γ*ρ*#U:=(by nlinarith only[m,Bj a b]);have a1 : z*n<=γ*ρ*n/10000:=(by nlinarith only[q,c]);have ar:=Ar (ab i).2 (show 0<=3/4*ρ by positivity);have af : 3/4*ρ*(z*n)<=3/4*(γ*ρ*n/10000):=(by nlinarith only[f,Bj b c]);nlinarith only[aq,Ar av a.le,ar,af,a4,a1,t,hk])
   (λ an i u hu=>by
    have a0:=(Ag.1 hu).1;rw[Gn];have ae:=Ar (show (ρ*r-10*γ)*n<=#(A8 R u\U) by nlinarith only[(Ea b.le x ad a0).2,Ep U,an,b]) a.le
    have ai:10*γ^2*n<=γ*ρ*r*n/1000:=(by nlinarith only[g,Bj a c]);have a1 : z*n<=γ*ρ*r*n/10000:=(by nlinarith only[e,c]);exact FO (by nlinarith only[ak i u a0,ae,ai,a1,hk,show 0 < γ*ρ*r*n by positivity]))
   (λ a8 i=>by push Not at a8;have ap:=(Be.1 (a5 i S (by simp))).1;exact FO (by nlinarith only[ap,Ar (ao a8) a.le,s,hk,Yl a,c,sq γ]))
  exact⟨N,h1,h2,h3,h4,λ aa=>h5 (not_le_of_gt aa)⟩
set_option maxHeartbeats 800000 in
lemma Dj{ρ ε γ ξ:J}(l:0 < ρ)(a0:ρ<=1)(ag:0 < ε)(af:ε<=1/10000)(b9:0 < γ)(v:γ<=ρ*ε/10000)(ae:0 < ξ)(a3:ξ<=ρ^2/10000) :∃ b8:ℕ,∀(n k:ℕ),b8<=n->(k:J)<=γ*(n:J) ->∀(H:Af n) (R:Z1 (Fin n)) (a1:O (O (Fin n))) (S:O (Fin n)),
      let U:=B5 H.m4 ε
      U∈a1->I∈a1 ->
      Bv H R ρ (10*γ) ξ ε a1 ->
      S⊆U->((1-10*ε)*(n:J) < (#U:J)->(γ+ε)*(n:J) < (#S:J)) ->
    ∀(g:Fin k->O (Fin n)),(∀ i:Fin k,((g i).card:J)<=γ*(n:J)\/(((g i∩U).card:J)<=ε*(n:J)/\U∪g i∈a1/\U\g i∈a1/\¬ Dq (g i) U)) ->∃ q:Fin k->O (O (Fin n)),(∀ i,Ap R (q i))/\(∀ i,F (A5 (q i)) (g i))/\(∀ i j,i≠j->F (q i) (q j))/\((#U:J)<=(1-10*ε)*(n:J)->CE (λ i=>g i∪A5 (q i)) U)/\((1-10*ε)*(n:J) < (#U:J)->Bk (λ i=>g i∪A5 (q i)) U S):=by
 refine⟨max (⌈200*(100000/ρ^4+1)⌉₊+200) (⌈10000/(ρ*ε)⌉₊+10),?_⟩;intro n k hn hk H R a1 S U ax _ y b6 bf g ai;simp only[Wx] at hn;have⟨bq,bp⟩:=hn;have a8 : (200 : J)<=n:=by exact_mod_cast (by omega : 200<=n)
 have p:(0:J) < n:=by linarith only[a8]
 have ak:γ<=1/10000:=by nlinarith only[b9,v,l,a0,ag,af]
 have ap:1<=ρ*ε*n/10000:=by linarith only[(Bx (by positivity)).1 (FW (by omega : ⌈10000/(ρ*ε)⌉₊<=n))]
 have m:ρ*ε*n<=ρ*n/10000:=by nlinarith only[af,Bj l p]
 have r:γ*n<=ρ*n/10^8:=by linarith only[AS v p.le,m]
 have ah:1<=ρ*n/10^8:=by linarith only[ap,m]
 have bd:100000/ρ^4+1<=n/200:=by linarith only[FW (by omega : ⌈200*(100000/ρ^4+1)⌉₊<=n)]
 have hR:=D9 l.le y.2.2;have al w c : (#(A8 R w\U) : J)-#(g c)<=#(A8 R w\(U∪g c)):=by rw[Gn];exact GU _ _
 let ad (i:Fin k):=(#(U\g i):J)<=n/100;let SI:=I.filter ad;let LI:=I.filter (¬ ad ·);let eS:=SI.equivFin.symm;let o:=LI.equivFin.symm;have ab:(#SI:J)<=γ*n:=(C4 ((Yv _).trans_eq (H7 k))).trans hk;have ac:(#LI:J)<=γ*n:=(C4 ((Yv _).trans_eq (H7 k))).trans hk;have⟨Ms,ay,bh,bg,an⟩:=Ka (d:=ρ*n/7)
  l ae (by nlinarith only[a3,l,a0]) (by nlinarith only[a3,l,p]) hR U (λ i=>g (eS i).1)
  (λ i=>by have hc : (#(U\g (eS i).1) : J)<=n/100:=(A0.1 (eS i).2).2;nlinarith only[hc,l,p])
  λ i w hw=>by
   let c:=(eS i).1;have b4:(#(U\g c):J)<=n/100:=(A0.1 (eS i).2).2;have a2:=(Ag.1 hw).1;rcases ai c with a4 | ⟨av,aw,_,a7⟩
   . have bm:(#U:J)<=n/50:=(by nlinarith only[GU U (g c),b4,a4,ak,p]);nlinarith only[al w c,(Ea l.le y ax a2).2,Ep U,bm,a4,ab,m,r,l,p]
   .
     have bb:(#(g c\U):J)<=3/4*n:=by
      unfold Dq at a7;push Not at a7;by_cases h2 : 2<=#(I\U)
      . have:(4:J)*#(g c\U)<=3*n:=(by exact_mod_cast (a7 h2).trans (W7 3 (JX _)));linarith only[this]
      . have:(#(g c\U):J)<=1:=(by exact_mod_cast (AP (J1 (Y6 (g c)) Subset.rfl)).trans (by omega : #(I\U)<=1));linarith only[this,a8]
     have bc:(#(g c):J)<=(3/4+ε)*n:=by have:(#(g c):J)=#(g c\U)+#(g c∩U):=(by exact_mod_cast (GV (g c) U).symm);linarith only[this,bb,av]
     have bo:(n:J)/6<=#(I\(U∪g c)):=by have h2:(#(U∪g c):J)<=#(U\g c)+#(g c):=(by rw[<- sdiff_union_self_eq_union];exact Do _ _);rw[Ep];nlinarith only[h2,b4,bc,af,p]
     nlinarith only[(Ea l.le y aw a2).2,bo,ab,m,r,l,p]
 let Rr:=Dx R Ms;have aj (j:Fin #LI) : (n:J)/100 < #(U\g (o j).1):=by have:=(A0.1 (o j).2).2;dsimp only[ad] at this;linarith only[this]
 have⟨Ml,b7,bk,bj,bi,az⟩:=Kc
  l a0 (show 0 < 200*ξ by positivity) (by nlinarith only[a3,l,a0]) (by linarith only[ae])
  (R:=Rr) (GS hR) b6 ((#U:J)<=(1-10*ε)*n) (λ j=>g (o j).1)
  (λ j=>FO (by nlinarith only[ac,aj j,ak,p])) (λ j=>by linarith only[bd,aj j,p])
  (λ j=>by nlinarith only[aj j,a8,ae])
  (λ j w hw=>by
   dsimp only[Rr];have a2:=(Ag.1 hw).1;have hd:=FB R Ms ay w (U\g (o j).1);have ao:=Ar (aj j).le l.le;rcases ai (o j).1 with a4 | ⟨_,_,bn,_⟩
   . have b1:=GU (A8 R w∩U) (g (o j).1);rw[<- Hj] at b1;nlinarith only[hd,b1,(Ea l.le y ax a2).1,Ar (Bf (Yq (s:=U) (t:=g (o j).1))) l.le,ao,a4,ab,ac,m,r,ah]
   . nlinarith only[hd,(Ea l.le y bn a2).1,ao,ab,ac,m,r,ah])
  (λ a9 j u hu=>by
   have b0:=(Ag.1 hu).1;have hd:=FB R Ms ay u (I\(U∪g (o j).1));rw[Fm,Fm] at hd;have z : γ*n<=ρ*ε*n/10000:=(by nlinarith only[v,p]);have bl : ρ*ε*n/2<=#(A8 Rr u\(U∪g (o j).1)):=by
    dsimp only[Rr];rcases ai (o j).1 with a4 | ⟨_,aw,_,a7⟩
    . nlinarith only[hd,al u (o j).1,(Ea l.le y ax b0).2,Ep U,a9,a4,ab,z,l]
    .
      have b5:10*ε*n<=#(I\U):=(by linarith only[Ep U,a9]);have be : 2<=#(I\U):=EF (by push_cast;nlinarith only[b5,ap,l,a0,ag,p]);unfold Dq at a7;push Not at a7;have:=a7 be;have ba : 2*ε*n<=#(I\(U∪g (o j).1)):=by
       rw[show I\(U∪g (o j).1)=(I\U)\(g (o j).1\U) by ext;simp;tauto];have:=GV (I\U) (g (o j).1\U);have:=AP (Y5 (s₁:=I\U) (s₂:=g (o j).1\U));have : (#(I\U) : J)<=4*#((I\U)\(g (o j).1\U)):=(by exact_mod_cast (by omega : #(I\U)<=4*_));linarith only[this,b5]
      nlinarith only[hd,(Ea l.le y aw b0).2,ba,ab,z,l]
   exact FO (by linarith only[bl,ac,z,show 0 < ρ*ε*n by positivity]))
  (λ aa j=>by
   push Not at aa;have av:(#(g (o j).1∩U):J)<=ε*n:=by
    rcases ai (o j).1 with a4 | ⟨h,_⟩
    . exact (Bf Zq).trans (a4.trans (AS (by nlinarith only[v,l,a0,ag]) p.le))
    . exact h
   have:=GV S (g (o j).1);have:=AP (show S∩g (o j).1⊆g (o j).1∩U from λ _ hx=>AX.2 ⟨(AX.1 hx).2,b6 (AX.1 hx).1⟩);have : (#S:J)<=#(S\g (o j).1)+#(g (o j).1∩U):=(by exact_mod_cast (by omega : #S<=_));exact FO (by linarith only[bf aa,av,this,ac]))
 let f i (x:i∉SI):=o.symm ⟨i,A0.2 ⟨BX,by simp[SI] at x;simp[x]⟩⟩;have hf i x : (o (f i x)).1=i:=by simp[f]
 let N i:=if x : i∈SI then Ms (eS.symm ⟨i,x⟩) else Ml (f i x);have am a b : F (Ms a) (Ml b):=AO.2 λ e h1 h2=>
  let ⟨_,_,hxy,ha⟩:=(b7 b).2 e h2;ha.2 (BN.2 ⟨a,BX,hxy ▸ h1⟩)
 refine⟨N,λ i=>?_,λ i=>?_,λ a6 a5 b3=>?_,λ a9 i=>?_,λ aa=>?_⟩
 . dsimp only[N];split_ifs;exact ay _;exact L9 EG (b7 _)
 .
   dsimp only[N];split_ifs with x
   . simpa[eS.apply_symm_apply] using bh (eS.symm ⟨i,x⟩)
   . simpa[hf i x] using bk (f i x)
 .
   dsimp only[N];split_ifs with h1 h2 h2
   . exact bg _ _ λ h=>b3 (F2 Ju (eS.symm.injective h))
   . exact am _ _
   . exact (am _ _).symm
   . exact bj _ _ λ h=>b3 (F2 Ju (o.symm.injective h))
 .
   dsimp only[N];split_ifs with x
   . simpa[eS.apply_symm_apply] using an (eS.symm ⟨i,x⟩)
   . simpa[hf i x] using bi a9 (f i x)
 .
   have b2:=az (not_le_of_gt aa);have aq i (x:i∈SI) : U⊆g i∪Bp (N i):=(by dsimp only[N];rw[Zz x];simpa[eS.apply_symm_apply] using an (eS.symm ⟨i,x⟩));refine⟨λ i=>?_,λ w a2 a6 a5 h1 h2=>?_⟩
   .
     by_cases x : i∈SI
     . rw[sdiff_eq_empty_iff_subset.2 (aq i x)];exact⟨by simp,Jt _⟩
     . have:=b2.1 (f i x);dsimp only[N];rw[Jm x];simpa[hf i x] using this
   . have au:a6∉SI:=λ hm=>h1 (aq a6 hm a2);have ar : a5∉SI:=λ hm=>h2 (aq a5 hm a2);dsimp only[N] at h1 h2;rw[Jm au] at h1;rw[Jm ar] at h2;exact F2 Ju (o.symm.injective (b2.2 w a2 (f a6 au) (f a5 ar) (by simpa[hf a6 au] using h1) (by simpa[hf a5 ar] using h2)))
lemma LU{n K D:ℕ}{a:J}(E:Cj n)(p:0 < K)(y:(1:J)<=K)(z:(0:J) < D)(a2:0 < a)(a1:a<=1/100)(l:(1000:J)<=n)(a7:(n:J)^(2/3:J)<=D)(a8:100*(K:J)^2/a^2<=(n:J)^(1/6:J))(af:(10^12:J)*K<=(n:J)^(1/6:J))(a6:∀ w:Fin n,(#{e∈E|w∈e}:J)<=2*D):∃ f:A6 n->Fin K,∀ w j,|(#{e∈E|w∈e/\f e=j}:J)-#{e∈E|w∈e}/K|<=a*D/K:=by
 let d:=(n:J)^(1/6 : J);let g:=E.equivFin;let t:=a*D/K;have m : (0 : J) < n:=by linarith only[l]
 have v w : ∑ i : Fin #E,(if w∈(g.symm i).1 then (1 : J) else 0)=#{e∈E|w∈e}:=by dsimp only[g];rw[Ia E (λ _=>1) (w∈·),CM,mul_one]
 let a0 (q:Fin n × Fin K) (ω:Fin #E->Fin K):=t < |(∑ i,(if q.1∈(g.symm i).1 then (1 : J) else 0)*if decide (ω i=q.2) then 1 else 0)-∑ i,(if q.1∈(g.symm i).1 then (1 : J) else 0)*(1/K)|;have⟨k,s⟩:=JU p a0 (b:=2*Z6 (-d/10)) (λ⟨w,j⟩=>by
  let c i:=if w∈(g.symm i).1 then (1 : J) else 0;refine (LS p j c (λ i=>by dsimp only[c];split_ifs <;> norm_num) (by norm_num : (0 : J) < 1)
   (λ i=>by dsimp only[c];split_ifs <;> norm_num) (by positivity)).trans ?_
  refine Ar (Wp.2 ?_) (by norm_num)
  have a9:∑ i,c i*(1/(K:J))<=2*D/K:=by rw[<- Jh,v w];exact (AS (a6 w) (by positivity)).trans_eq (by ring)
  have a5:2*1*((∑ i,c i*(1/(K:J)))+t/3)<=6*D/K:=by have:t<=(D:J)/K:=Yk (by nlinarith only[a1,z]) (F1 K);have : (0 : J)<=D/K:=(by positivity);linarith only[a9,‹t<=_›,this,show 2*(D:J)/K=2*(D/K) by ring,show 6*(D:J)/K=6*(D/K) by ring]
  have ad:0 < 2*1*((∑ i,c i*(1/(K:J)))+t/3):=Bj (by norm_num) (add_pos_of_nonneg_of_pos (Jn λ i _=>Ye (by dsimp only[c];split_ifs <;> norm_num) (by positivity)) (by positivity));have a4 : 1<=(a^2/(6*K))*d:=by rw[div_mul_eq_mul_div,one_le_div (by positivity)];nlinarith only[(Bx (Yl a2)).1 a8,y]
  have r:d<=√n:=(by rw[sqrt_eq_rpow];exact rpow_le_rpow_of_exponent_le (by linarith only[l]) (by norm_num));have ae : d*d<=D:=(by nlinarith only[r,JV m,a7,rpow_nonneg m.le (1/6 : J)]);have a3 : d/10<=t^2/(2*1*((∑ i,c i*(1/(K:J)))+t/3)):=by refine We ?_ (Wq (Yd t) ad a5);rw[show t^2/(6*(D:J)/K)=(a^2/(6*K))*D by dsimp only[t];field_simp [z.ne',(by positivity : (0 : J) < K).ne']];nlinarith only[Ar ae (show 0<=a^2/(6*K) by positivity),a4,rpow_nonneg m.le (1/6 : J)]
  rw[neg_div];linarith only[a3]) (by
  let x:=d/10;have u : 0 < x:=(by positivity);have o:=AN 7 u;rw[<- neg_div] at o;have ab : x^6=(n:J)/10^6:=(by dsimp only[x,d];rw[div_pow,<- rpow_natCast,<- rpow_mul m.le];norm_num);have aa : (n:J)*K*(2*(J0 7:J)) < x^7:=by
   have h2:(2*(J0 7:J))*10^6*K < x:=by dsimp only[x];have:(2*(J0 7:J))*10^7 < 10^12:=(by norm_num [J0]);nlinarith only[this,af,y]
   calc
     (n:J)*K*(2*(J0 7:J))=(n:J)/10^6*((2*(J0 7:J))*10^6*K):=by ring
    _ < (n:J)/10^6*x:=mul_lt_mul_of_pos_left h2 (by positivity)
    _ = x^7:=by rw[<- ab];ring
  simp only[Fintype.card_prod,H7,Ji];refine (Ar (Ar o (by norm_num)) (by positivity)).trans_lt ?_
  rw[mul_div_assoc',mul_div_assoc',div_lt_one (Wn u 7)];linarith only[aa])
 let f e:=if h : e∈E then k (g ⟨e,h⟩) else ⟨0,p⟩;refine⟨f,λ w j=>?_⟩;have h1:=s (w,j);dsimp only[a0] at h1;push Not at h1;have ac : ∑ i : Fin #E,(if w∈(g.symm i).1 then (1 : J) else 0)*(if decide (k i=j) then 1 else 0)=#{e∈E | w∈e/\f e=j}:=by
  have h2 : ∑ i : Fin #E,(if w∈(g.symm i).1 then (1 : J) else 0)*(if decide (k i=j) then 1 else 0)=∑ i : Fin #E,if w∈(g.symm i).1/\f (g.symm i).1=j then (1 : J) else 0:=Zb rfl λ i _=>by simp only[f,Zz (g.symm i).2,g.apply_symm_apply];by_cases ha : w∈(g.symm i).1 <;> by_cases hb : k i=j <;> simp[ha,hb]
  rw[h2];dsimp only[g];rw[Ia E (λ _=>1) λ e=>w∈e/\f e=j,CM,mul_one]
 rwa[ac,<- Jh,v w,mul_one_div] at h1
set_option maxHeartbeats 1200000 in
lemma KJ{r:ℕ}(hr:2<=r){ρ ε γ:J}(b8:0 < ρ)(bt:ρ<=1)(b9:0 < ε)(bv:ε<=1/10000)(a4:0 < γ)(b0:γ<=ρ*ε/10000) :∃(a2 d:J) (_:0 < a2) (_:0 < d) (d9:ℕ),∀(n D:ℕ),d9<=n->(n:J)^(2/3:J)<=(D:J)->D<=n ->∀(H:Af n) (R:Z1 (Fin n)) (ae:O (O (Fin n))) (S:O (Fin n)),
        let U:=B5 H.m4 ε
        U∈ae->I∈ae ->
        Bv H R ρ γ a2 ε ae ->
        S⊆U->((1-2*ε)*(n:J) < (#U:J)->(D:J)+γ*(n:J)<=(#S:J)) ->
      ∀(y:C5 n),y.base.edges⊆H.edges ->F y.base.edges (Aj R) ->(∀ e∈y.base.edges,#e<=r) ->(∀ w:Fin n,(1-d)*(D:J)<=(y.deg w:J)/\(y.deg w:J)<=(1+d)*(D:J)) ->
      ∀(M:Fin D->O (O (Fin n))),(∀ i,M i⊆H.edges)->(∀ i,Aq (M i)) ->(∀ i j,i≠j->F (M i) (M j)) ->(∀ i,F (M i) y.base.edges) ->(∀ i,F (M i) (Aj R)) ->(∀ i,((A5 (M i)).card:J)<=d*(D:J)) ->(∀ e∈y.base.edges,((I.filter (λ i:Fin D=>(e∩A5 (M i)).Nonempty)).card:J)<=d*(D:J)) ->(∀ w:Fin n,((I.filter (λ i:Fin D=>w∈A5 (M i))).card:J)<=d*(D:J)) ->
      ∃ N:Fin D->BO n,(∀ i,M i⊆(N i).edges/\(N i).edges\M i⊆y.base.edges∪Aj R)/\(∀ i j,i≠j->F (N i).edges (N j).edges)/\(∀ w:Fin n,(I.filter (λ i:Fin D=>w∈(N i).sVerts)).card<=y.sing w)/\(∀ w:Fin n,(((Aj R).filter (λ e=>w∈e/\∃ i,e∈(N i).edges)).card:J)<=γ*(D:J))/\(∀ w:Fin n,(((y.base.m3 w).filter (λ e=>∀ i,e∉(N i).edges)).card:J)<=γ*(D:J))/\((#U:J)<=(1-2*ε)*(n:J)->CE (λ i=>(N i).verts) U)/\((1-2*ε)*(n:J) < (#U:J)->Bk (λ i=>(N i).verts) U S):=by
 let γ':=γ/4;have a8 : 0 < γ':=by positivity
 have bi:γ'<=ρ*ε/10000:=by dsimp only[γ'];linarith only[b0,a4]
 let κ:=γ'^2*ρ*ε/10000;have al : 0 < κ:=by positivity
 let a2:=min (γ'*ρ^2/1000) (γ'*ρ/10000);have ao : 0 < a2:=Jl (by positivity) (by positivity);have ai : ρ*ε<=1:=by nlinarith only[b8,bt,b9,bv]
 have bw:γ<=1:=by nlinarith only[b0,ai]
 have av:γ' < 1:=by dsimp only[γ'];linarith only[bw,a4]
 have bu:κ<=1:=by dsimp only[κ];nlinarith only[pow_le_one₀ (n:=2) a8.le av.le,ai,Yd γ']
 have az:κ<=γ/10:=by have:γ'^2<=γ':=(by nlinarith only[a8,av]);dsimp only[κ,γ'] at *;nlinarith only[this,ai,a4,Bj b8 b9]
 let K:=⌈2/κ⌉₊;have ax : 2/κ<=K:=Go _;have d8 : (2 : J)<=K:=((Cx al).2 (by linarith only[bu])).trans ax;have au : (1 : J)<=K:=by linarith only[d8]
 have b6:0 < K:=Nat.ceil_pos.2 (by positivity);have⟨b1,cf,da,dm⟩:=Fn hr a8 av al bu;let d:=min (min (b1/(4*(K:J))) (γ/100)) (1/(100*(K:J)));have l : 0 < d:=Jl (Jl (by positivity) (by positivity)) (by positivity);have ab : 4*(K:J)*d<=b1:=by have h:d<=b1/(4*(K:J)):=(W9 _ _).trans (W9 _ _);linarith only[(Cx (show (0 : J) < 4*K by positivity)).1 h]
 have aa:8*d<=γ/10:=by have h : d<=γ/100:=(W9 _ _).trans (Wl _ _);linarith only[h,a4]
 have a0:d<=1/100:=(Wl _ _).trans (by rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith only[au]);have c5 : 8*d<=b1:=by nlinarith only[ab,l,d8]
 let C0:=max (100*(K:J)^2/d^2) (10^12*(K:J));let bg:=max ⌈200*(100000/ρ^4+1)/γ'⌉₊ ⌈10000/(γ'*ρ*ε)⌉₊;refine⟨a2,d,ao,l,max (max da bg) (⌈C0^6⌉₊+1),?_⟩;intro n D hn c4 bf H R ae S U ee _ ds eg dn y _ c3 co aj M _ en d1 bd d2 dr cn br;simp only[bg,Wx] at hn;have⟨⟨e3,ed,ec⟩,hc0⟩:=hn;let bj:=(n:J)^(1/6 : J);have d7 : C0<=bj:=L7 (by positivity) (by omega);have d3 : (1000 : J)*(K:J)^6<=n:=by have m:(10^12*(K:J))^6<=n:=(pow_le_pow_left₀ (by positivity) (Yj _ _) 6).trans (FW (x:=C0^6) (by omega));nlinarith only[m,show (0 : J)<=(K:J)^6 by positivity]
 simp only[C0,Wx] at d7;have⟨d6,d5⟩:=d7;have a1:(1000:J)<=n:=by linarith only[d3,one_le_pow₀ au (n:=6)]
 have ct:(0:J) < n:=by linarith only[a1]
 have be:4*(K:J)*√n<=D:=by nlinarith only[d5,JV ct,c4,J2 n,au]
 have ce:(0:J) < D:=Ya (by positivity) be;have⟨col,dk⟩:=LU y.base.edges b6 au ce l a0 a1 c4 d6 d5 λ w=>by have:(#{e∈y.base.edges|w∈e}:J)<=y.deg w:=C4 (Nat.le_add_right _ _);nlinarith only[this,(aj w).2,a0,ce]
 let bp j:={e∈y.base.edges | col e=j};have ak j : bp j⊆y.base.edges:=IR _ _;let sp j w:=Gq K (y.sing w) j;let Hp j : C5 n:=⟨y.base.sub (bp j) (ak j),sp j⟩;let bs j:=Gq K D j;let j9 t:=I.filter λ j : Fin K=>j.1 < t;let k t:=∑ j∈j9 t,bs j;have cd : j9 K=I:=filter_true_of_mem λ j _=>j.2;have a3 : k K=D:=by dsimp only[k];rw[cd];exact L5 b6 D
 have d4 t (ht:t < K):j9 (t+1)=insert ⟨t,ht⟩ (j9 t):=by ext j;simp only[j9,A0,Z0,Yc,FQ,Fin.ext_iff];omega
 have cg t (ht:t < K):k (t+1)=k t+bs ⟨t,ht⟩:=by dsimp only[k];rw[d4 t ht,Qk (by simp[j9]),Qd]
 have ah t₁ t₂ (h:t₁<=t₂):k t₁<=k t₂:=sum_le_sum_of_subset λ j hj=>A0.2 ⟨BX,(A0.1 hj).2.trans_le h⟩;let q:=(D:J)/K;have c6 : 1<=d*q:=by have m:100*(K:J)^2<=bj*d^2:=(Bx (Yl l)).1 d6;have u : bj<=√n:=(by rw[sqrt_eq_rpow];exact rpow_le_rpow_of_exponent_le (by linarith only[a1]) (by norm_num));have h3 : bj<=q:=(Cx (by positivity)).2 (by nlinarith only[be,u,au]);have h4 : d^2<=d:=(by nlinarith only[l,a0]);nlinarith only[m,Ar h3 (Yd d),AS h4 (show 0<=q by positivity),au]
 have de:q+1<=κ*n:=by
  have ev:q<=κ*n/2:=(Bx (by positivity)).2 <| by
   linarith only[Ar ax (show 0<=κ*n/2 by positivity),C4 bf,show κ*n/2*(2/κ)=n by field_simp [al.ne']]
  have eo:(K:J)<=n/1000:=(by linarith only[d3,le_self_pow₀ au (show 6≠0 by norm_num)]);nlinarith only[ev,(Bx al).1 ax,eo,al]
 have e9 (j:Fin K):√n<=bs j/\(bs j:J)<=κ*n/\q/2<=bs j/\∀ w,(1-8*d)*bs j<=(Hp j).deg w/\((Hp j).deg w:J)<=(1+8*d)*bs j:=by
  have hD:q-1<=bs j/\(bs j:J)<=q+1:=Lc b6 D j;have dw : √n<=bs j:=by have m:4*√n<=q:=(Cx (by positivity)).2 (by linarith only[be]);have u : 1<=√n:=(by simpa using Js (show (1 : J)<=n by linarith only[a1]));linarith only[hD.1,m,u]
  have bh:q/2<=bs j:=(by nlinarith only[hD.1,c6,a0,show 0<=q by positivity]);refine⟨dw,by linarith only[hD.2,de],bh,λ w=>?_⟩;have cc : ((Hp j).base.deg w : J)=#{e∈y.base.edges | w∈e/\col e=j}:=by congr 1;unfold Af.deg Af.m3 Hp Af.sub bp;congr 1;ext;simp only[A0];tauto
  have cq:(y.sing w:J)/K-1<=sp j w/\(sp j w:J)<=y.sing w/K+1:=Lc b6 (y.sing w) j;have dx : ((Hp j).deg w : J)=(Hp j).base.deg w+sp j w:=J5 _ _;have et : (1-d)*q<=(y.base.deg w:J)/K+y.sing w/K:=by have h:=Yk (aj w).1 (F1 K);rwa[show (y.deg w:J)=y.base.deg w+y.sing w from J5 _ _,add_div,mul_div_assoc] at h
  have es:(y.base.deg w:J)/K+y.sing w/K<=(1+d)*q:=by have h:=Yk (aj w).2 (F1 K);rwa[show (y.deg w:J)=y.base.deg w+y.sing w from J5 _ _,add_div,mul_div_assoc] at h
  have cy:-(d*q)<=((Hp j).base.deg w:J)-(y.base.deg w:J)/K/\((Hp j).base.deg w:J)-(y.base.deg w:J)/K<=d*q:=by have h:=Be.1 (dk w j);rw[<- cc,mul_div_assoc] at h;exact h
  have dt:4*d*q<=8*d*bs j:=(by nlinarith only[bh,l]);constructor <;> linarith only[dx,cy.1,cy.2,cq.1,cq.2,et,es,hD.1,hD.2,c6,dt]
 have ew:1<=γ'*ρ*ε*n/10000:=by linarith only[(Bx (by positivity)).1 (FW ec)]
 have ck:100000/ρ^4+1<=γ'*n/200:=by linarith only[(Bx a8).1 (FW ed)]
 let i9 t:=I.filter λ c : Fin D=>c.1 < k t;let bU t:=(j9 t).biUnion bp;let Ru (N:Fin D->BO n) t w:=(Bw R).filter λ e=>w∈e/\∃ c∈i9 t,e∈(N c).edges;let Uc (N:Fin D->BO n) t w:=(bU t).filter λ e=>w∈e/\∀ c∈i9 t,e∉(N c).edges;have ch : ∀ t ≤ K,∃ N : Fin D->BO n,(∀ c∈i9 t,M c⊆(N c).edges/\(N c).edges\M c⊆bU t∪Bw R)/\(∀ f∈i9 t,∀ g∈i9 t,f≠g->F (N f).edges (N g).edges)/\(∀ w,#{c∈i9 t | w∈(N c).sVerts}<=∑ j∈j9 t,sp j w)/\(∀ w,(#(Ru N t w) : J)<=γ*k t)/\(∀ w,(#(Uc N t w) : J)<=γ*k t)/\((#U:J)<=(1-2*ε)*n->∀ c∈i9 t,U⊆(N c).verts)/\((1-2*ε)*n < #U->(∀ c∈i9 t,#(U\(N c).verts)<=1/\U\(N c).verts⊆S)/\(∀ w∈U,∀ f∈i9 t,∀ g∈i9 t,w∉(N f).verts->w∉(N g).verts->f=g)):=by
  intro t;induction t with
  | zero=>intro _;refine⟨λ _=>⟨∅,∅,by simp[Aq],by simp[A5]⟩,?_⟩;simp[i9,k,j9,bU,Ru,Uc]
  | succ t ih=>
   intro dv;have c7:t < K:=(by omega);have⟨Np,bk,e2,df,cr,e0,e1,bz⟩:=ih (by omega);let j : Fin K:=⟨t,c7⟩;let dj:=bs j;have cv : k (t+1)=k t+dj:=cg t c7;have ex : k t+dj<=D:=(by rw[<- cv];exact (ah (t+1) K dv).trans_eq a3);let Rt:=FT R ((i9 t).biUnion λ c=>(Np c).edges);have eh : Bv H Rt ρ (10*γ') a2 ε ae:=Gu (CF ds EG (α:=γ) λ w=>by
     have hs:A8 R w\A8 Rt w⊆(Ru Np t w).biUnion (·.erase w):=λ v hv=>by simp only[Ag,Ad,Rt,FT,BN,not_and,not_not] at hv;have⟨c,hc,e7⟩:=hv.2 hv.1;exact BN.2 ⟨{w,v},A0.2 ⟨Bz.2 hv.1,Ie _ _,c,hc,e7⟩,Yh.2 ⟨(R.ne_of_adj hv.1).symm,by simp⟩⟩
     have hl:#(A8 R w\A8 Rt w)<=#(Ru Np t w):=(AP hs).trans <| IT.trans <| (Zl λ e he=>show #(e.erase w)<=1 by obtain⟨_,_,rfl,ha⟩:=AY.1 (A0.1 he).1;rw[Zm (A0.1 he).2.1,Yr (R.ne_of_adj ha)]).trans (by simp)
     have hn':(k t:J)<=n:=C4 (((ah t K (by omega)).trans_eq a3).trans bf);exact (C4 hl).trans ((cr w).trans (by gcongr))) (by dsimp only[γ'];linarith only[a4])
   let Dt:=(i9 t).biUnion λ c=>U\(Np c).verts;let St:=S\Dt;have ef (hU:(1-2*ε)*n < #U) : γ'*n<=#St:=by
    have ep:#(i9 t)<=k t:=(AP (show i9 t⊆(I:O (Fin (k t))).image (λ x=>⟨x.1,x.2.trans_le ((ah t K (by omega)).trans_eq a3)⟩) from
     λ c hc=>Z9.2 ⟨⟨c.1,(A0.1 hc).2⟩,BX,rfl⟩)).trans (If.trans (by simp))
    have cc:(#Dt:J)<=D:=C4 ((IT.trans ((Zl λ c hc=>((bz hU).1 c hc).1).trans (by simpa using ep))).trans ((ah t K (by omega)).trans_eq a3));dsimp only[γ'];linarith only[dn hU,GU S Dt,cc]
   let z (a:Fin dj):Fin D:=⟨k t+a.1,by omega⟩;have bb : Injective z:=λ a b h=>Ja (by have:=Fin.mk.inj h;omega);let FV:=IB Rt U∪{U,St};have eu : (#FV:J)<=(n:J)^3:=by have d0:#U<=n:=JX U;have h0 : #FV<=n+n+2:=(Zw _ _).trans <| Qb ((Zw _ _).trans <| Qb (If.trans d0) (If.trans d0)) ((J8 _ _).trans (by simp));have m : (#FV:J)<=((n+n+2 : ℕ) : J):=C4 h0;push_cast at m;nlinarith only[m,a1,show (n:J)<=n^2 by nlinarith only[a1]]
   have⟨dh,ci,di,an⟩:=e9 j;have ba : d*D<=b1*dj:=by have m:4*(K:J)*d*(q/2)<=b1*dj:=(AS ab (by positivity)).trans (Ar di cf.le);rw[show 4*(K:J)*d*(q/2)=2*d*D by dsimp only[q];field_simp [(by positivity : (0 : J) < K).ne'];ring] at m;nlinarith only[m,l,ce]
   have⟨Nr,b3,dz,dc,dy,dd,db⟩:=dm n dj e3 dh (by exact_mod_cast (show dj<=D by omega).trans bf)
     (Hp j) (λ e he=>co e (ak j he))
     (λ w=>⟨by nlinarith only[(an w).1,c5,F1 dj],by nlinarith only[(an w).2,c5,F1 dj]⟩)
     FV eu (λ a=>M (z a)) (λ _=>en _) (λ _ _ b2=>d1 _ _ λ h=>b2 (bb h))
     (λ _=>(bd _).mono_right (ak j)) (λ _=>(dr _).trans ba)
     (λ e he=>(JW z bb λ i=>(e∩Bp (M i)).Nonempty).trans ((cn e (ak j he)).trans ba))
     (λ w=>(JW z bb λ i=>w∈Bp (M i)).trans ((br w).trans ba))
   have⟨Na,bq,bc,eb,ea,dl⟩:=LV H Rt ae St (λ a=>(Nr a).verts) b8 bt b9 bv a8 bi le_rfl ao (W9 _ _) (Wl _ _)
     ct ew ck ci ee eh (Yq.trans eg) ef dy
   let Nb a:BO n:=⟨(Nr a).edges∪Na a,(Nr a).sVerts,Ic (Nr a).isMatch (bq a).1 ((bc a).symm.mono_left EI),by rw[GQ];exact FR.2 ⟨(Nr a).disj,(bc a).mono_right Q3⟩⟩;have am a : (Nb a).verts=(Nr a).verts∪Bp (Na a):=(by unfold BO.verts;dsimp only[Nb];rw[GQ,union_right_comm]);let Nn (c:Fin D):=if h : c.1 < k t then Np c else if h' : c.1 < k (t+1) then Nb ⟨c.1-k t,by omega⟩ else Np c;have o c (hc:c∈i9 t) : Nn c=Np c:=(by dsimp only[Nn];rw[Zz (A0.1 hc).2]);have cm a : Nn (z a)=Nb a:=by dsimp only[Nn];rw[Jm (by dsimp only[z];omega),Zz (by dsimp only[z];omega)];congr 1;exact Ja (by dsimp only[z];omega)
   have s c (hc:c∈i9 (t+1)) (hcn:c∉i9 t):∃ a,c=z a/\Nn c=Nb a:=by have m:=(A0.1 hc).2;have u : ¬ c.1 < k t:=λ h=>hcn (A0.2 ⟨BX,h⟩);exact⟨⟨c.1-k t,by omega⟩,Ja (by dsimp only[z];omega),by dsimp only[Nn];rw[Jm u,Zz m]⟩
   have cj j' (c8:j'∈j9 t):F (bp j) (bp j'):=AO.2 λ e m u=>by have:t=j'.1:=F2 Fin.val ((A0.1 m).2.symm.trans (A0.1 u).2);have:=(A0.1 c8).2;omega
   have a9 a:Na a⊆Bw R:=λ e he=>let ⟨_,_,hxy,ha⟩:=(bq a).2 e he;hxy ▸ Bz.2 (EG ha);have aw a : F (Nr a).edges (Bw R):=AO.2 λ e m u=>by
    by_cases hm : e∈M (z a);exact AO.1 (d2 _) hm u
    exact AO.1 c3 (ak j ((b3 a).2 (Ag.2 ⟨m,hm⟩))) u
   have c2 f (hc₁:f∈i9 t) a:F (Np f).edges (Nb a).edges:=by
    rw[GR];refine⟨AO.2 λ e m u=>?_,J7.2 λ e u m=>let ⟨_,_,hxy,ha⟩:=(bq a).2 e u;ha.2 (BN.2 ⟨f,hc₁,hxy ▸ m⟩)⟩;by_cases bm : e∈M f <;> by_cases b4 : e∈M (z a)
    . exact AO.1 (d1 _ _ λ h=>by have:=Fin.mk.inj h;have:=(A0.1 hc₁).2;omega) bm b4
    . exact AO.1 (bd _) bm (ak j ((b3 a).2 (Ag.2 ⟨u,b4⟩)))
    .
      rcases BC.1 ((bk f hc₁).2 (Ag.2 ⟨m,bm⟩)) with h | h
      . have⟨j',_,hj⟩:=BN.1 h;exact AO.1 (bd _) b4 (ak j' hj)
      . exact AO.1 (d2 _) b4 h
    .
      have cu:=(b3 a).2 (Ag.2 ⟨u,b4⟩);rcases BC.1 ((bk f hc₁).2 (Ag.2 ⟨m,bm⟩)) with h | h
      . have⟨j',c8,hj⟩:=BN.1 h;exact AO.1 (cj j' c8) cu hj
      . exact AO.1 c3 (ak j cu) h
   have cl w:(#((Bw R).filter λ e=>w∈e/\∃ a,e∈Na a):J)<=γ*dj:=by
    let ER:=(Bw R).filter λ e=>w∈e/\∃ a,e∈Na a;let Ec:=((Hp j).base.m3 w).filter λ e=>∃ a,e∈(Nr a).edges;let Av:=I.filter λ a : Fin dj=>w∈(Nr a).verts;let As:=I.filter λ a : Fin dj=>w∈(Nr a).sVerts;have m : #ER<=#{a : Fin dj | w∉(Nr a).verts}:=Ke (λ a=>(bq a).1) λ e he=>by have⟨_,a5,a,ha⟩:=A0.1 he;exact⟨a5,a,A0.2 ⟨BX,λ hc=>AO.1 (bc a) (BN.2 ⟨e,ha,a5⟩) hc⟩,ha⟩
    have u:#Ec<=#(Av\As):=Ke (λ a=>(Nr a).isMatch) λ e he=>by have⟨e6,a,ha⟩:=A0.1 he;have a5:=(A0.1 e6).2;have cp:w∈Bp (Nr a).edges:=BN.2 ⟨e,ha,a5⟩;exact⟨a5,a,Ag.2 ⟨A0.2 ⟨BX,BL _ cp⟩,λ hs=>AO.1 (Nr a).disj cp (A0.1 hs).2⟩,ha⟩
    have:=Zn (show As⊆Av from λ a ha=>A0.2 ⟨BX,Cw _ (A0.1 ha).2⟩);have : #Av+#{a : Fin dj | w∉(Nr a).verts}=dj:=(by rw[Zo];simp);have hc : (#ER:J)+(#Ec+#As)<=dj:=(by exact_mod_cast (by omega : #ER+(#Ec+#As)<=dj));have bx:=db w;dsimp only[γ'] at bx;have bl : (0 : J)<=dj:=F1 dj;have e4 : (1-γ/10)*dj<=(Hp j).deg w:=(by nlinarith only[(an w).1,aa,bl]);have e5 : ((Hp j).deg w : J)<=(1+γ/10)*dj:=(by nlinarith only[(an w).2,aa,bl]);have h6 : γ/4*((Hp j).deg w : J)<=11/40*γ*dj:=by have:γ/4*(1+γ/10)<=11/40*γ:=(by nlinarith only[a4,bw]);nlinarith only[Ar e5 (show 0<=γ/4 by positivity),this,bl]
    nlinarith only[hc,bx,e4,h6,az,a4,bl]
   have cx:(k (t+1):J)=k t+dj:=(by exact_mod_cast cv);have er : i9 t⊆i9 (t+1):=λ c hc=>A0.2 ⟨BX,by have:=(A0.1 hc).2;omega⟩;refine⟨Nn,λ c hc=>?_,λ f af g b5 b2=>?_,λ w=>?_,λ w=>?_,λ w=>?_,λ hU c hc=>?_,λ hU=>?_⟩
   .
     by_cases p : c∈i9 t
     . rw[o c p];exact⟨(bk c p).1,(bk c p).2.trans (union_subset_union (biUnion_subset_biUnion_of_subset_left bp λ x hx=>A0.2 ⟨BX,Nat.lt_succ_of_lt (A0.1 hx).2⟩) Subset.rfl)⟩
     .
       obtain⟨a,rfl,ag⟩:=s c hc p;rw[ag];refine⟨(b3 a).1.trans EI,λ e he=>?_⟩;have⟨ca,dg⟩:=Ag.1 he;rcases BC.1 ca with hr | ha
       . exact BL _ (BN.2 ⟨j,A0.2 ⟨BX,Nat.lt_succ_self t⟩,(b3 a).2 (Ag.2 ⟨hr,dg⟩)⟩)
       . exact Cw _ (a9 a ha)
   .
     by_cases m : f∈i9 t <;> by_cases u : g∈i9 t
     . rw[o f m,o g u];exact e2 f m g u b2
     . obtain⟨a6,rfl,aq⟩:=s g b5 u;rw[o f m,aq];exact c2 f m a6
     . obtain⟨a7,rfl,ar⟩:=s f af m;rw[ar,o g u];exact (c2 g u a7).symm
     .
       obtain⟨a7,rfl,ar⟩:=s f af m;obtain⟨a6,rfl,aq⟩:=s g b5 u;rw[ar,aq];have hne':a7≠a6:=λ h=>b2 (F2 z h);rw[FR];constructor <;> rw[GR]
       . exact⟨dz _ _ hne',(aw _).mono_right (a9 _)⟩
       . exact⟨(aw _).symm.mono_left (a9 _),eb _ _ hne'⟩
   .
     rw[d4 t c7,Qk (by simp[j9]),Qd (sp _ _)];have hs : {c∈i9 (t+1) | w∈(Nn c).sVerts}⊆{c∈i9 t | w∈(Np c).sVerts}∪(I.filter λ a : Fin dj=>w∈(Nr a).sVerts).image z:=λ c hc=>by
      have⟨af,bo⟩:=A0.1 hc;by_cases p : c∈i9 t;· rw[o c p] at bo;exact BL _ (A0.2 ⟨p,bo⟩)
      . obtain⟨a,rfl,ag⟩:=s c af p;rw[ag] at bo;exact Cw _ (Dp z (A0.2 ⟨BX,bo⟩))
     exact ((AP hs).trans (Zw _ _)).trans (Qb (df w) (If.trans (dc w)))
   .
     have hs:Ru Nn (t+1) w⊆Ru Np t w∪(Bw R).filter λ e=>w∈e/\∃ a,e∈Na a:=λ e he=>by
      have⟨cb,a5,c,af,bn⟩:=A0.1 he;by_cases p : c∈i9 t;· rw[o c p] at bn;exact BL _ (A0.2 ⟨cb,a5,c,p,bn⟩)
      . obtain⟨a,rfl,ag⟩:=s c af p;rw[ag] at bn;rcases BC.1 bn with hr | ha;exact Zc cb (AO.1 (aw a) hr);exact Cw _ (A0.2 ⟨cb,a5,a,ha⟩)
     rw[cx,Qr];linarith only[(Bf hs).trans (Do _ _),cr w,cl w]
   .
     have hs:Uc Nn (t+1) w⊆Uc Np t w∪((Hp j).base.m3 w).filter λ e=>∀ a,e∉(Nr a).edges:=λ e he=>by
      have⟨ca,a5,c1⟩:=A0.1 he;have⟨x,hx,c9⟩:=BN.1 ca;by_cases du : x.1 < t
      . exact BL _ (A0.2 ⟨BN.2 ⟨x,A0.2 ⟨BX,du⟩,c9⟩,a5,λ c hc hm=>c1 c (er hc) (by rwa[o c hc])⟩)
      .
        rw[show x=j from Ja (by dsimp only[j];have:=(A0.1 hx).2;omega)] at c9;exact Cw _ (A0.2 ⟨A0.2 ⟨c9,a5⟩,λ a ha=>
         c1 (z a) (A0.2 ⟨BX,by dsimp only[z];omega⟩) (by rw[cm a];exact BL _ ha)⟩)
     have e8:(#(((Hp j).base.m3 w).filter λ e=>∀ a,e∉(Nr a).edges):J)<=γ*dj:=by have m:=dd w;dsimp only[γ'] at m;have u : ((Hp j).base.deg w : J)<=(Hp j).deg w:=C4 (Nat.le_add_right _ _);have h3 : ((Hp j).deg w : J)<=2*dj:=(by nlinarith only[(an w).2,a0,F1 dj]);nlinarith only[m,u,h3,az,a4,F1 dj]
     rw[cx,Qr];linarith only[(Bf hs).trans (Do _ _),e0 w,e8]
   .
     by_cases p : c∈i9 t;rw[o c p];exact e1 hU c p
     obtain⟨a,rfl,ag⟩:=s c hc p;rw[ag,am];exact ea hU a
   .
     have c0:=bz hU;have ay:=dl hU;have cw w (ap:w∈U) f (hc₁:f∈i9 t) a (m:w∉(Np f).verts) (u:w∉(Nb a).verts) : False:=by
      rw[am] at u;exact (Ag.1 ((ay.1 a).2 (Ag.2 ⟨ap,u⟩))).2 (BN.2 ⟨f,hc₁,Ag.2 ⟨ap,m⟩⟩)
     refine⟨λ c hc=>?_,λ w ap f af g b5 m u=>?_⟩
     .
       by_cases p : c∈i9 t;rw[o c p];exact c0.1 c p
       obtain⟨a,rfl,ag⟩:=s c hc p;rw[ag,am];exact⟨(ay.1 a).1,(ay.1 a).2.trans Yq⟩
     .
       by_cases ad : f∈i9 t <;> by_cases ac : g∈i9 t
       . rw[o f ad] at m;rw[o g ac] at u;exact c0.2 w ap f ad g ac m u
       . obtain⟨a6,rfl,aq⟩:=s g b5 ac;rw[o f ad] at m;rw[aq] at u;exact (cw w ap f ad a6 m u).elim
       . obtain⟨a7,rfl,ar⟩:=s f af ad;rw[ar] at m;rw[o g ac] at u;exact (cw w ap g ac a7 u m).elim
       . obtain⟨a7,rfl,ar⟩:=s f af ad;obtain⟨a6,rfl,aq⟩:=s g b5 ac;rw[ar,am] at m;rw[aq,am] at u;exact F2 z (ay.2 w ap a7 a6 m u)
 have⟨N,ej,el,dp,em,ei,ek,dq⟩:=ch K le_rfl;have b7 : i9 K=I:=filter_true_of_mem λ c _=>a3.symm ▸ c.2;have cz : bU K=y.base.edges:=by dsimp only[bU];rw[cd];ext e;simp only[BN,Z0,Yc,bp,A0];exact⟨λ⟨_,h,_⟩=>h,λ he=>⟨col e,he,rfl⟩⟩
 have cs:(k K:J)=D:=by exact_mod_cast a3
 have hI c:c∈i9 K:=by simp[b7]
 refine⟨N,λ i=>by simpa[b7,cz] using ej i (hI i),λ i j b2=>el i (hI i) j (hI j) b2,λ w=>by simpa[b7,cd,sp,L5 b6] using dp w,λ w=>by simpa[Ru,b7,cs] using em w,λ w=>by
   have h:=ei w;dsimp only[Uc] at h;rw[cz,cs] at h;rwa[show (y.base.m3 w).filter (λ e=>∀ i,e∉(N i).edges)=y.base.edges.filter λ e=>w∈e/\∀ c∈i9 K,e∉(N c).edges by ext;simp[b7,Af.m3,and_assoc]],
  λ hU i=>ek hU i (hI i),λ hU=>let ⟨m,u⟩:=dq hU;⟨λ i=>m i (hI i),λ w hw i j hi hj=>u w hw i (hI i) j (hI j) hi hj⟩⟩
set_option maxHeartbeats 800000 in
lemma Kg{r:ℕ}(hr:2<=r){ρ ε γ:J}(a8:0 < ρ)(a7:ρ<=1)(aa:0 < ε)(a9:ε<=1/10000)(d:0 < γ)(a0:γ<=ρ*ε/10000) :∃(o:J) (_:0 < o) (ba:ℕ),∀(n D z:ℕ),ba<=n->(n:J)^(2/3:J)<=(D:J)->D<=n ->γ*(D:J)/2<=(z:J)->(z:J)<=γ*(D:J) ->∀(H:Af n) (R:Z1 (Fin n)) (S:O (Fin n)),
       let U:=B5 H.m4 ε
       Bv H R ρ (10*γ) o ε ({I,U}:O (O (Fin n))) ->
       S⊆U->((1-10*ε)*(n:J) < (#U:J)->(γ+ε)*(n:J) < (#S:J)) ->
      ∀(M:Fin z->O (O (Fin n))),(∀ c,M c⊆H.edges)->(∀ c,Aq (M c)) ->(∀ g f,g≠f->F (M g) (M f)) ->(∀ c,F (M c) (Aj R)) ->(∀ c,((A5 (M c)).card:J)<=γ*(n:J)/2) ->
      ∀(k:Af n),k.edges⊆H.edges ->F k.edges (Aj R) ->(∀ c,F k.edges (M c)) ->(∀ e∈k.edges,#e<=r) ->(∀ w:Fin n,(k.deg w:J)<=γ^2*(D:J)/20) ->(∀ e∈k.edges,((I.filter (λ c:Fin z=>(e∩A5 (M c)).Nonempty)).card:J)<=γ^2*(D:J)/100) ->
      ∃ N:Fin z->O (O (Fin n)),(∀ c,M c⊆N c/\Aq (N c))/\(∀ g f,g≠f->F (N g) (N f))/\(∀ c,N c\M c⊆k.edges∪Aj R)/\(∀ e∈k.edges,∃ c:Fin z,e∈N c)/\((#U:J)<=(1-10*ε)*(n:J)->CE (λ c=>A5 (N c)) U)/\((1-10*ε)*(n:J) < (#U:J)->Bk (λ c=>A5 (N c)) U S):=by
 let o:=ρ^2/10000;have a2 : 0 < o:=by positivity
 have⟨nh,b1⟩:=Dj a8 a7 aa a9 d a0 a2 le_rfl;have⟨nl,b0⟩:=DC hr;let t:=⌈4/γ⌉₊;have ar : 0 < t:=Nat.ceil_pos.2 (by positivity);have bd : 4/γ<=t:=Go _;refine⟨o,a2,max (max nh nl) (max (⌈(20/γ^2)^6⌉₊+1) (⌈1000*(r:J)^2/γ^2⌉₊+1000)),?_⟩;intro n D C hn bq an bs bt H R S U bu cf bl M _ cg ch ci bm Hr _ bp am ad ah ag;simp only[Wx] at hn;have⟨⟨c4,c3⟩,h1n,h2n⟩:=hn;have a1 : (1000 : J)<=n:=by exact_mod_cast (by omega : 1000<=n)
 have s:(0:J) < n:=by linarith only[a1]
 have au:(0:J) < r:=by exact_mod_cast (by omega : 0 < r)
 have ai:γ<=1:=by nlinarith only[a0,a8,a7,aa,a9]
 let m:=⌈γ^2*D/20⌉₊;have bc : (t:J)<=9/(2*γ):=by have h1:=(Nat.ceil_lt_add_one (show (0 : J)<=4/γ by positivity)).le;have h2 : 1<=1/(2*γ):=(Cx (by positivity)).2 (by nlinarith only[a0,a8,a7,aa,a9]);linarith only[h1,h2,show 4/γ+1/(2*γ)=9/(2*γ) by field_simp [d.ne'];ring]
 have ab:√n<=m:=by
  have h1:=L7 (c:=20/γ^2) (n:=n) (by positivity) (by omega);have h3 : (20/γ^2)*√n<=D:=(by nlinarith only[h1,JV s,bq,J2 n]);exact (show √n<=γ^2*D/20 by linarith only[Ar h3 (Yd γ),show γ^2*(20/γ^2*√n)=20*√n by field_simp [d.ne']]).trans (Go _)
 have ao:(m:J)<=γ^2*D/20+1:=(Nat.ceil_lt_add_one (by positivity)).le;have br : m<=n:=EF (by nlinarith only[ao,C4 an,pow_le_one₀ (n:=2) d.le ai,a1]);have aj : (30 : J)<=√n:=by have:=Js (show (900 : J)<=n by linarith only[a1]);rwa[show (900 : J)=30^2 by norm_num,Qc (by norm_num)] at this
 have b7:2*m<=C/t:=by
  have h1:γ^2*D/9<=(C:J)/t:=(Cx (by positivity)).2 <| by
   linarith only[Ar bc (show 0<=γ^2*D/9 by positivity),bs,show γ^2*D/9*(9/(2*γ))=γ*D/2 by field_simp [d.ne']]
  have b2:(C:J)/t-1<=(C/t:ℕ):=by have hc:(C:J) < ((C/t:ℕ)+1)*t:=(by exact_mod_cast (by rw[Qn,one_mul,Y8];exact Nat.lt_mul_div_succ C ar));linarith only[(div_lt_iff₀ (show (0 : J) < t by positivity)).2 hc]
  exact EF (by push_cast;linarith only[h1,b2,ab,ao,aj])
 let kb:=C/t;have ae : (C:J)<=γ*n:=bt.trans (Ar (C4 an) d.le);have cj : C<=n:=EF (by nlinarith only[ae,ai,s]);let bE (j:Fin t) : Fin kb ↪ Fin C:=⟨λ a=>⟨j.1*kb+a.1,by have:(j.1+1)*kb<=C:=(Nat.mul_le_mul_right kb (show j.1+1<=t by omega)).trans (by rw[Y8];exact Nat.div_mul_le_self C t);rw[Qn,one_mul] at this;omega⟩,λ a b h=>Ja (by have:=Fin.mk.inj h;omega)⟩
 have b5 j₁ j₂ a₁ a₂ (heq:bE j₁ a₁=bE j₂ a₂):j₁=j₂/\a₁=a₂:=by have hv:j₁.1*kb+a₁.1=j₂.1*kb+a₂.1:=F2 Fin.val heq;have hj : j₁.1=j₂.1:=(by by_contra h;rcases lt_or_gt_of_ne h with h | h <;> nlinarith only[hv,a₁.2,a₂.2,h]);exact⟨Ja hj,Ja (by nlinarith only[hv,hj])⟩
 have bg (j:Fin t):∃ a4:A6 n->Fin kb,(∀ e∈Hr.edges,F e (Bp (M (bE j (a4 e)))))/\AD Hr.edges kb a4:=by
  let f9 e:=I.filter λ a:Fin kb=>(e∩Bp (M (bE j a))).Nonempty;have⟨a4,c2,c1⟩:=b0 n m kb c3
   ab br b7 ((Nat.div_le_self C t).trans (by omega)) Hr ad (λ v=>EF ((ah v).trans (Go _))) f9 λ e he=>by have h1:(#(f9 e):J)<=γ^2*D/100:=(JW (bE j) (bE j).injective λ c=>(e∩Bp (M c)).Nonempty).trans (ag e he);have : #(f9 e)*5<=m:=EF (by push_cast;linarith only[h1,Go (γ^2*D/20)]);omega
  exact⟨a4,λ e he=>IS.2 (by by_contra l;exact c2 e he (A0.2 ⟨BX,IQ.2 l⟩)),λ ac y a5 u l a6 bh=>Zc (IS.1 (c1 ac y a5 u l bh)) (IQ.1 a6)⟩
 choose ψ hψd hψp using bg;let eR:=Hr.edges.equivFin
 let d0:Fin C:=⟨0,by have : 1<=m:=EF (by push_cast;linarith only[aj,ab]);have:=b7.trans (Nat.div_le_self C t);omega⟩;let φ (σ:Fin #Hr.edges->Fin t) e:=if h : e∈Hr.edges then bE (σ (eR ⟨e,h⟩)) (ψ (σ (eR ⟨e,h⟩)) e) else d0;have⟨σ,ap⟩ : ∃ σ,∀ c : Fin C,(#(Bp {e∈Hr.edges|φ σ e=c}) : J)<=γ*n/2:=by
  let b9 (q:Fin t × Fin kb) (ω:Fin #Hr.edges->Fin t):=γ*n/2 < ∑ i,(if ψ q.1 (eR.symm i).1=q.2 then (#(eR.symm i).1 : J) else 0)*if decide (ω i=q.1) then 1 else 0;have⟨σ,ap⟩:=JU ar b9 (b:=Z6 (-(γ*n)/(16*r))) (λ⟨j,a⟩=>by
   let c i:=if ψ j (eR.symm i).1=a then (#(eR.symm i).1 : J) else 0;let μ:=∑ i,c i*(1/(t:J));let ta:=γ*n/2-μ;have b3 : μ<=γ*n/4:=by
    have hm:H8 {e∈Hr.edges | ψ j e=a}:=λ ac y a5 u l=>
     IS.2 (by by_contra a6;exact hψp j _ (A0.1 y).1 _ (A0.1 u).1 l (IQ.2 a6) ((A0.1 y).2.trans (A0.1 u).2.symm))
    have c0:∑ i,c i<=n:=by dsimp only[c,eR];rw[Ia Hr.edges (λ e=>(#e:J)) (ψ j ·=a)];exact_mod_cast (AZ hm ▸ JX _)
    dsimp only[μ];rw[<- Jh];refine (AS c0 (by positivity)).trans ?_;rw[mul_one_div,Bx (show (0 : J) < t by positivity)];nlinarith only[(Bx d).1 bd,s]
   have aq:γ*n/4<=ta:=(by dsimp only[ta];linarith only[b3]);refine (LN ar j c (λ i=>by dsimp only[c];split_ifs <;> positivity) au
    (λ i=>by dsimp only[c];split_ifs;exact_mod_cast ad _ (eR.symm i).2;positivity)
    (by change 0 < ta;linarith only[aq,Bj d s])).trans (Wp.2 ?_)
   have bb:0<=μ:=Jn λ i _=>Ye (by dsimp only[c];split_ifs <;> positivity) (by positivity);have c9 : 0 < 2*(r:J)*(μ+ta/3):=Bj (by positivity) (by linarith only[bb,aq,Bj d s]);have ca : 2*(r:J)*(μ+ta/3)<=r*(γ*n):=(by nlinarith only[au,show μ+ta/3<=γ*n/2 by dsimp only[ta];linarith only[b3,Bj d s]]);refine F6 c9 (by positivity) ?_;have be : (γ*n)^2/16<=ta^2:=(by nlinarith only[aq,Bj d s]);change γ*n*(2*(r:J)*(μ+ta/3))<=ta^2*(16*r);linarith only[Ar ca (Ye d.le s.le),AS be (show (0 : J)<=16*r by positivity),show γ*n*((r:J)*(γ*n))=(γ*n)^2/16*(16*r) by ring]) (by
   have bz:(Fintype.card (Fin t × Fin kb):J)<=n:=by simpa[Fintype.card_prod] using C4 ((show t*kb<=C by rw[Y8];exact Nat.div_mul_le_self C t).trans cj)
   have b4:(0:J) < γ*n/(16*r):=(by positivity);have ak:=AN 2 b4;rw[<- neg_div] at ak;have bi : 1000*(r:J)^2/γ^2 < n:=(Go _).trans_lt (by exact_mod_cast (by omega : ⌈1000*(r:J)^2/γ^2⌉₊ < n));refine (AS bz (Wm _).le).trans_lt <| (Ar ak s.le).trans_lt ?_;rw[mul_div_assoc',div_lt_one (Wn b4 2)];have h1 : 512*(r:J)^2 < γ^2*n:=(by nlinarith only[(div_lt_iff₀ (Yl d)).1 bi,Yl au]);have h2 : 2*(n:J) < γ^2*n*n/(256*(r:J)^2):=(lt_div_iff₀ (by positivity)).2 (by nlinarith only[mul_lt_mul_of_pos_right h1 s]);norm_num [J0];linarith only[h2,show (γ*n/(16*r))^2=γ^2*n*n/(256*(r:J)^2) by ring])
  refine⟨σ,λ c=>?_⟩
  by_cases aw : ∃ j a,bE j a=c
  .
    obtain⟨j,a,rfl⟩:=aw;have h1:=ap (j,a);dsimp only[b9] at h1;push Not at h1;refine ((C4 IT).trans_eq (by push_cast;rfl)).trans ((le_of_eq ?_).trans h1);have h2 : ∑ i : Fin #Hr.edges,(if ψ j (eR.symm i).1=a then (#(eR.symm i).1 : J) else 0)*(if decide (σ i=j) then 1 else 0)=∑ i : Fin #Hr.edges,if φ σ (eR.symm i).1=bE j a then (#(eR.symm i).1 : J) else 0:=Zb rfl λ i _=>by
      simp only[φ,Zz (eR.symm i).2,eR.apply_symm_apply]
      by_cases av : σ i=j;· subst av;by_cases ce : ψ (σ i) (eR.symm i).1=a <;> simp[ce]
      . rw[if_neg λ h=>av (b5 _ _ _ _ h).1];simp[av]
    rw[h2];dsimp only[eR,id];exact (Ia Hr.edges (λ e=>(#e:J)) (φ σ ·=bE j a)).symm
  .
    push Not at aw;have c6:{e∈Hr.edges | φ σ e=c}=∅:=Zx.2 λ e he=>by
     have⟨af,a3⟩:=A0.1 he;dsimp only[φ] at a3;rw[Zz af] at a3;exact aw _ _ a3
    simp[c6,A5];positivity
 let φ0:=φ σ;let Me c:=M c∪{e∈Hr.edges | φ0 e=c};have bn c : H8 (Me c):=Ic (cg c) (λ ac y a5 u l=>by have⟨b8,ay⟩:=A0.1 y;have⟨az,ax⟩:=A0.1 u;dsimp only[φ0,φ] at ay ax;rw[Zz b8] at ay;rw[Zz az] at ax;have⟨c5,cc⟩:=b5 _ _ _ _ (ay.trans ax.symm);rw[IS];by_contra a6;exact hψp (σ (eR ⟨a5,az⟩)) _ b8 _ az l (IQ.2 a6) (by simpa[c5] using cc))
  (AO.2 λ x bx bw=>by have⟨e,he,bv⟩:=BN.1 bw;have⟨af,a3⟩:=A0.1 he;dsimp only[φ0,φ] at a3;rw[Zz af] at a3;exact AO.1 (a3 ▸ hψd _ e af) bv bx)
 have⟨Na,b6,bk,cd,cb,bj⟩:=b1 n C c4 ae
   H R ({I,U}:Cj n) S (W3 (L8 U)) (Ie _ _)
   bu cf bl (λ c=>A5 (Me c)) λ c=>Or.inl (by rw[GQ];linarith only[Do (Bp (M c)) (Bp {e∈Hr.edges|φ0 e=c}),bm c,ap c])
 let N c:=Me c∪Na c;have p c : Na c⊆Bw R:=λ e he=>let ⟨_,_,hxy,ha⟩:=(b6 c).2 e he;hxy ▸ Bz.2 ha;refine⟨N,λ c=>⟨EI.trans EI,Ic (bn c) (b6 c).1 (bk c).symm⟩,λ g f l=>?_,λ c e he=>?_,λ e he=>⟨φ0 e,BL _ (Cw _ (A0.2 ⟨he,rfl⟩))⟩,λ hU c=>by dsimp only;rw[GQ];exact cb hU c,λ hU=>by simpa[show (λ c=>A5 (Me c)∪A5 (Na c))=λ c=>A5 (N c) from funext λ _=>(GQ _ _).symm] using bj hU⟩
 .
   have bo:F (Me g) (Me f):=by
    dsimp only[Me];rw[FR,GR,GR];exact⟨⟨ch g f l,(am g).symm.mono_right (IR _ _)⟩,⟨(am f).mono_left (IR _ _),AO.2 λ e h1 h2=>l ((A0.1 h1).2.symm.trans (A0.1 h2).2)⟩⟩
   have al c:F (Me c) (Bw R):=FR.2 ⟨ci c,bp.mono_left (IR _ _)⟩;dsimp only[N];rw[FR];constructor <;> rw[GR]
   . exact⟨bo,(al g).mono_right (p f)⟩
   . exact⟨(al f).symm.mono_left (p g),cd g f l⟩
 .
   have⟨c7,bf⟩:=Ag.1 he;rcases BC.1 c7 with c8 | heA
   . rcases BC.1 c8 with hm | hh;exact Zc hm bf;exact BL _ (A0.1 hh).1
   . exact Cw _ (p c heA)
abbrev H6:=@List.pairwise_cons
abbrev GP:=@List.forall_mem_cons
abbrev GO:=@List.forall_mem_map
def BJ{n:ℕ}(G:Z1 (Fin n))(p a:J):Prop:=
 HD G p a/\DM G p a
lemma Eo{n}{G:Z1 (Fin n)}{p c} :BJ G p c↔∀ S T,F S T->c*n<=#S->c*n<=#T ->
  |(Ab G S T:J)-p*#S*#T|<=c*#S*#T:=
 ⟨λ h S T d a b=>Yb.2 ⟨by linarith [h.1 S T d a b],by linarith [h.2 S T d a b]⟩,
 λ h=>⟨λ S T d a b=>by linarith [(Yb.1 (h S T d a b)).1],λ S T d a b=>by linarith [(Yb.1 (h S T d a b)).2]⟩⟩
lemma BZ{n:ℕ}{G:Z1 (Fin n)}{p e c:J}(h:BJ G p e)(f:e<=c):BJ G p c:=Eo.2 λ S T d a b=>(Eo.1 h S T d (We (by gcongr) a) (We (by gcongr) b)).trans (by gcongr)
lemma Dy{n:ℕ}{G:Z1 (Fin n)}{p₁ c e:J}(h:BJ G p₁ e)(f:|p₁-c|<=e):BJ G c (2*e):=by
 have⟨l,u⟩:=Yb.1 f;have : e<=2*e:=by linarith [abs_nonneg (p₁-c)]
 exact Eo.2 λ S T d a b=>
  let q:=Yb.1 (Eo.1 h S T d (We (by gcongr) a) (We (by gcongr) b))
  have s:(0:J)<=#S*#T:=by positivity
  Yb.2 ⟨by nlinarith only[q.1,l,s],by nlinarith only[q.2,u,s]⟩
lemma Co{n:ℕ}{G b:Z1 (Fin n)}{p e α:J}(g:0<=e)(i:0 < α)(l:BJ G p e)(a:∀ v:Fin n,(((A7 G v\A7 b v).card+(A7 b v\A7 G v).card:ℕ):J)<=
     α*(n:J)) :
    BJ b p (e+Y3 α):=
 Eo.2 λ S T d m k=>by
  let N:=@A7 n;have f:(0:J)<=n:=Y7 _;have c:=J2 α
  have j A B (h:∀ v,(#(N A v\N B v):J)<=α*n) :(Ab A S T:J)-Ab B S T<=Y3 α*#S*#T:=by
   refine (?_ : _<=α*n*#S).trans ((show α*n*#S=Y3 α*#S*(Y3 α*n) by linear_combination -n*#S*Q0 i.le).trans_le
    (Z3 (by nlinarith only[g,k,f]) (by positivity)))
   simp_rw [Ce,Yy];rw[<- Jo]
   refine (Ax λ s _=>?_).trans_eq (Y8 _ _)
   linarith [(AC (A:=N A s∩T) (B:=(N B s∩T)∪(N A s\N B s))
    λ x=>by simp;tauto).trans (BF _ _),h s]
  have q:=Yb.1 (Eo.1 l S T d (by nlinarith only[m,c,f]) (by nlinarith only[k,c,f]))
  exact Yb.2 ⟨by linarith [j G b λ v=>(J6.2 (Nat.le_add_right _ _)).trans (a v),q.1],
   by linarith [j b G λ v=>(J6.2 (Nat.le_add_left _ _)).trans (a v),q.2]⟩
lemma DN(n:ℕ):(4:J)^n<=Z6 (2*(n:J)):=by
 simpa[Y8,exp_nat_mul] using pow_le_pow_left₀ (by norm_num) (show (4 : J)<=Z6 2 by rw[show (2 : J)=1+1 by norm_num,W5];nlinarith only[add_one_le_exp (1 : J),Wm 1]) n
lemma EL{α:Type*}[Z5 α] :∀(N:ℕ) (i b:List (O α)),i.length+b.length<=N ->(i.map Finset.card).sum=(b.map Finset.card).sum ->∃ P:List (O α × O α),P.length<=i.length+b.length/\(∀ p∈P,p.1.card=p.2.card)/\(∀ p∈P,∃ A∈i,p.1⊆A)/\(∀ p∈P,∃ B∈b,p.2⊆B)/\(i.Pairwise F->(P.map Prod.fst).Pairwise F/\∀ x,(∃ p∈P,x∈p.1)↔∃ A∈i,x∈A)/\(b.Pairwise F->(P.map Prod.snd).Pairwise F/\∀ x,(∃ p∈P,x∈p.2)↔∃ B∈b,x∈B):=by
 have v (L:List (O α)) (s:(L.map card).sum=0) x A (h:A∈L):x∉A:=λ hx=>by have:=List.le_sum_of_mem (List.mem_map_of_mem (f:=card) h);have:=Zv.2 ⟨x,hx⟩;omega
 intro N;induction N with
 | zero=>intro i b h _;cases i <;> cases b <;> simp at h ⊢
 | succ N ih=>
  intro i b hl o;rcases i with _ | ⟨A,g⟩;· exact⟨[],by simp;exact λ _=>v b o.symm⟩
  rcases b with _ | ⟨B,n⟩;· exact⟨[],by simp[v (A :: g) o];exact λ _ _ x X m=>v (A :: g) o x X (by simp[m])⟩
  wlog hab : #A<=#B generalizing A g B n with H
  .
    obtain⟨P,l,e,r,t,z,dA⟩:=H B n A g (by omega) o.symm (by omega)
    exact⟨P.map Prod.swap,by simpa[Qd] using l,GO.2 λ q h=>(e q h).symm,GO.2 t,GO.2 r,λ w=>let ⟨d,c⟩:=dA w;⟨by simpa[comp_def] using d,λ x=>by simpa only[List.mem_map,exists_exists_and_eq_and,Prod.fst_swap] using c x⟩,λ w=>let ⟨d,c⟩:=z w;⟨by simpa[comp_def] using d,λ x=>by simpa only[List.mem_map,exists_exists_and_eq_and,Prod.snd_swap] using c x⟩⟩
  obtain⟨k,a,j⟩:=Yi hab;have:=Zn a;obtain⟨P',l,e,t,r,dA,z⟩:=ih g ((B\k) :: n) (by simp at hl ⊢;omega) (by simp at o ⊢;omega)
  refine⟨(A,k) :: P',by simp at l ⊢;omega,GP.2 ⟨j.symm,e⟩,GP.2 ⟨⟨A,by simp,Subset.rfl⟩,λ p h=>let ⟨X,m,s⟩:=t p h;⟨X,by simp[m],s⟩⟩,GP.2 ⟨⟨B,by simp,a⟩,λ p h=>let ⟨y9,hY,s⟩:=r p h
    (Qt.1 hY).elim (λ e=>⟨B,by simp,(e ▸ s).trans Yq⟩) λ y=>⟨y9,by simp[y],s⟩⟩,
   λ w=>by
    rw[H6] at w;obtain⟨d,c⟩:=dA w.2
    exact⟨H6.2 ⟨GO.2 λ p u=>let ⟨X,m,s⟩:=t p u;(w.1 X m).mono_right s,d⟩,λ x=>by simp[c x]⟩,
   λ w=>by
    rw[H6] at w;obtain⟨d,c⟩:=z (H6.2 ⟨λ _ m=>(w.1 _ m).mono_left Yq,w.2⟩)
    exact⟨H6.2 ⟨GO.2 λ p u=>let ⟨y9,hY,s⟩:=r p u
     (Qt.1 hY).elim (λ e=>disjoint_sdiff_self_right.mono_right (e ▸ s)) λ y=>(w.1 y9 y).mono a s,d⟩,
     λ x=>by have:=@a x;simp[c x];tauto⟩⟩
set_option maxHeartbeats 600000 in
lemma CU{ρ η:J}(z:0 < ρ)(ag:ρ<=1)(ah:0 < η)(d:η<=ρ/64) :∃ a5:ℕ,∀(n:ℕ),a5<=n ->∀(H:Z1 (Fin n)) (U:O (Fin n)),Even #U->(n:J)/2<=(#U:J) ->(∀ u∈U,(ρ/4)*(n:J)<=((A7 H u∩U).card:J)) ->HD H (ρ/8) η ->∃ M:O (O (Fin n)),Ap H M/\A5 M=U:=by
 refine⟨⌈10^8/ρ^4⌉₊+100,λ n hn H U aa _ a9 a6=>?_⟩;let N:=A7 H;have p : (0 : J) < n:=by exact_mod_cast (by omega : 0 < n)
 obtain⟨m,hm⟩:=aa;let eU : Fin m ⊕ Fin m ≃ U:=Fintype.equivOfCardEq (by simp[hm])
 let pk (c:Fin m->Bool) i:=(eU (if c i then Sum.inl i else Sum.inr i)).1
 have a2 {a b i j} (h:pk a i=pk b j):i=j/\a i=b j:=by have:=eU.injective (Jb h);cases h₁ : a i <;> cases h₂ : b j <;> simp[h₁,h₂] at this <;> exact⟨this,rfl⟩
 let k c:=I.image (pk c);let l (c:Fin m->Bool) i:=!c i;have o c:#(k c)=m:=by simp[k,Z7 _ λ _ _ h=>(a2 h).1]
 have r c:k c⊆U:=image_subset_iff.2 λ _ _=>(eU _).2
 have e c:F (k c) (k (l c)):=Za.2 λ _ hA hB=>by obtain⟨i,_,rfl⟩:=Z9.1 hA;obtain⟨j,_,h⟩:=Z9.1 hB;obtain⟨rfl,h2⟩:=a2 h;cases h3 : c j <;> simp[l,h3] at h2
 have a0 c:k c∪k (l c)=U:=eq_of_subset_of_card_le (Wg (r _) (r _)) (by rw[Zj (e _),o,o,hm])
 let P:=AA λ _ : Fin m=>BB (1/2 : J) (by norm_num) (by norm_num)
 have a4 (g:(Fin m->Bool)->J):P.expect (λ c=>g (l c))=P.expect g:=Fintype.sum_equiv (Involutive.toPerm l λ _=>by ext;simp[l]) _ _ λ c=>by dsimp [P,AA];congr 1;exact prod_congr rfl λ i _=>by cases c i <;> norm_num [BB,l]
 let q w c:=(#(N w∩k c):J) < (ρ/10)*n
 have hp w (hw:w∈U):P.prob (q w)<=Z6 (-ρ^2*n/400):=by
  let f c:J:=#(N w∩k c)
  have af:P.expect f=#(N w∩U)/2:=by
   have:=P.mw f (λ c=>f (l c))
   rw[show (λ c=>f c+f (l c))=λ _=>(#(N w∩U) : J) from funext λ c=>by
    dsimp [f];exact_mod_cast (by rw[<- Zj ((e c).mono Y5 Y5),<- inter_union_distrib_left,a0]),
    P.mv,a4] at this;linarith only[this]
  have hd c i x:|f (update c i x)-f c|<=1:=by
   have hs a b (he:∀ j≠i,a j=b j):f a<=f b+1:=by
    dsimp [f];exact_mod_cast (Zf (t:=insert (pk a i) (N w∩k b)) λ y hy=>by
     obtain⟨yN,j,_,rfl⟩:=by simpa[k] using hy
     exact if hj : j=i then hj ▸ Zu _ _
      else W3 (Z4.2 ⟨yN,Z9.2 ⟨j,Z0 _,by simp[pk,he j hj]⟩⟩)).trans (J8 _ _)
   exact Yb.2 ⟨by linarith only[hs c _ λ j h=>(update_of_ne h x c).symm],by linarith only[hs _ c λ j h=>update_of_ne h x c]⟩
  refine (P.mu λ c h=>by linarith only[a9 w hw,af,show f c < (ρ/10)*n from h]).trans
   ((CD _ f (λ _=>1) (λ _=>zero_le_one) hd (t:=(ρ/40)*n) (by positivity) (S:=n/2) (by positivity) (by
    have:(m+m:J)<=n:=by exact_mod_cast hm ▸ (Yv U).trans_eq (Zt n)
    simp;linarith only[this])).trans_eq (by congr 1;field_simp [p.ne'];ring))
 let E c:=∃ w∈U,q w c
 obtain⟨c,a1⟩:=P.exists_not_of_sum_prob_lt_one (I:O Bool) (λ b c=>if b then E c else E (l c)) (by
  rw[Fintype.sum_bool];simp only[↓reduceIte,Bool.false_eq_true];rw[show P.prob (λ c=>E (l c))=P.prob E by simp_rw [P.mo];convert a4 λ c=>if E c then 1 else 0]
  let x:=ρ^2*n/400;have hE:P.prob E<=n*Z6 (-x):=(P.nc U q).trans ((Ax λ w hw=>(hp w hw).trans_eq (by congr 1;dsimp [x];ring)).trans (Zi (B8 U) (exp_nonneg _)))
  have hx:0 < x:=(by positivity);have he:=AN 2 hx;norm_num [J0] at he
  have h8:10^8<=n*ρ^4:=(Ze (Wn z 4)).1 ((W1 (10^8/ρ^4)).trans (by exact_mod_cast (by omega : ⌈10^8/ρ^4⌉₊<=n)))
  have h2:2*(n*(2/x^2)) < 1:=by
   rw[show 2*(n*(2/x^2))=4*n/x^2 by ring,div_lt_one (Wn hx 2)]
   nlinarith only[h8,p,show x^2=ρ^4*n*n/160000 by dsimp [x];ring]
  linarith only[hE,Z3 he p.le,h2])
 let A:=k c;let B:=k (l c);have a8:∀ w∈U,(ρ/10)*n<=#(N w∩A):=by simpa[E,q] using a1 true (Z0 _)
 have a7:∀ w∈U,(ρ/10)*n<=#(N w∩B):=by simpa[E,q] using a1 false (Z0 _)
 have hh:∀ S⊆A,#S<=#(B.filter λ b=>∃ a∈S,H.Adj a b):=λ S v=>by
  set NB:=B.filter λ b=>∃ a∈S,H.Adj a b
  by_cases h0 : S=∅;· simp[h0]
  by_cases hs : (#S:J)<=(ρ/10)*n
  .
    obtain⟨a,ha⟩:=W0.2 h0
    exact_mod_cast hs.trans ((a7 a (r _ (v ha))).trans
     (AC (B:=NB) λ b hb=>A0.2 ⟨(Z4.1 hb).2,a,ha,AT.1 (Z4.1 hb).1⟩))
  push Not at hs;by_contra hl;push Not at hl;set T:=B\NB;have hT:#T+#NB=#B:=Zn (Zh _ B);have hS:=Zn v;have ai:#A=#B:=(o c).trans (o (l c)).symm
  by_cases s : (#T:J)<=(ρ/10)*n
  .
    obtain⟨b,hb⟩:=Zv.1 (show 0 < #T by have:=Zf v;omega);obtain⟨a3,ab⟩:=Y0.1 hb
    have h1:=(a8 b (r _ a3)).trans (AC (B:=A\S) λ a ha=>
     Y0.2 ⟨(Z4.1 ha).2,λ ac=>ab (A0.2 ⟨a3,a,ac,(AT.1 (Z4.1 ha).1).symm⟩)⟩)
    have:(#(A\S):J) < #T:=by exact_mod_cast (show #(A\S) < #T by omega)
    linarith only[s,h1,this]
  push Not at s
  obtain⟨⟨a,b⟩,hab⟩:=Zv.1 (by exact_mod_cast (show (0 : J) < Ab H S T by nlinarith only[a6 S T ((e c).mono v Yq) (by nlinarith only[hs,d,p]) (by nlinarith only[s,d,p]),Wv (show 0 < ρ/8-η by linarith only[z,d]) (Wv (lt_trans (by positivity) hs) (lt_trans (by positivity) s))]))
  simp only[Y,Ym,T,Y0] at hab;exact hab.1.2.2 (A0.2 ⟨hab.1.2.1,a,hab.1.1,hab.2⟩)
 obtain⟨M,hM,_,_,ad,ae⟩:=AF H A B (e c) hh;exact⟨M,hM,(CV (e c) (by rw[o,o]) hM ad ae).trans (a0 c)⟩
def Bi{n:ℕ}(d:Fin n->ℕ):ℕ:=
 let M:=I.sup d;if M=0 then 0 else 2*M-if ∃ v,0 < d v/\d v < M then 1 else 0
lemma K1{n:ℕ}(hn:0 < n)(d:Fin n->ℕ)(r:ℕ)(hr:1<=r)(aa:0 < ∑ v,d v)(ac:2*I.sup d<=∑ v,d v)(a2:Even (∑ v,d v)) :∃ X:O (Fin n),Even #X/\2<=#X/\#X<=2*r/\(∀ v∈X,1<=d v)/\
   let d' v:=if v∈X then d v-1 else d v
   2*I.sup d'<=∑ v,d v-#X/\(Bi d'+1<=Bi d\/(Bi d'<=Bi d/\#X=2*r)):=by
 set D:=∑ v,d v;set M:=I.sup d;let b:=I.filter (d ·=M);let a (X:O (Fin n)) v:=if v∈X then d v-1 else d v;have e v:d v<=M:=le_sup (f:=d) (Z0 v);have a1:1<=M:=by by_contra h;rw[show D=0 from sum_eq_zero λ v _=>by have:=e v;omega] at aa;omega
 have j v (c:v∈b):1<=d v:=by have:=(A0.1 c).2;omega
 have m:b.Nonempty:=let ⟨v,_,c⟩:=exists_mem_eq_sup (s:=I) ⟨⟨0,hn⟩,Z0 _⟩ d;⟨v,A0.2 ⟨Z0 v,c.symm⟩⟩;have p:∑ v∈b,d v=#b*M:=by rw[Zb rfl λ v c=>(A0.1 c).2,Ys,smul_eq_mul]
 have a9:#b*M<=D:=p ▸ sum_le_sum_of_subset (Y6 b);have t (f:Fin n->ℕ):Bi f<=2*I.sup f:=by dsimp [Bi];split_ifs <;> omega
 have ad:2*M-1<=Bi d:=by dsimp [Bi];split_ifs <;> omega
 have k X (hX:X⊆b) (hne:X.Nonempty) :I.sup (a X)<=M/\(2<=M->Bi (a X)<=2*M-1)/\Bi (a X)<=Bi d:=by
  have i:I.sup (a X)<=M:=Finset.sup_le λ v _=>by dsimp [a];split_ifs <;> have:=e v <;> omega
  have o (g:2<=M):Bi (a X)<=2*M-1:=by
   by_cases he : I.sup (a X)=M
   . obtain⟨x,hx⟩:=hne;dsimp [Bi];rw[he,if_neg (by omega),if_pos ⟨x,by dsimp [a];rw[if_pos hx,(A0.1 (hX hx)).2];omega⟩]
   . have:=t (a X);omega
  refine⟨i,o,?_⟩
  by_cases g : 2<=M;· have:=o g;omega
  have:Bi d=2:=(by dsimp [Bi];rw[show I.sup d=M from rfl];split_ifs with y o <;> [omega;(obtain⟨_,_,_⟩:=o;omega);omega]);have:=t (a X);omega
 have l (hz:∀ w∉b,d w=0):D=#b*M:=by rw[<- p];exact (sum_subset (Y6 b) λ v _ c=>hz v c).symm
 by_cases ab : 2*r < #b
 .
   obtain⟨X,a0,u⟩:=Yi (show 2*r<=#b by omega)
   obtain⟨i,_,a7⟩:=k X a0 (Zv.1 (by omega))
   refine⟨X,⟨r,by omega⟩,by omega,by omega,λ v c=>j v (a0 c),?_,Or.inr ⟨a7,u⟩⟩
   change 2*I.sup (a X)<=D-#X
   by_cases y : M=1
   .
     have:D=#b:=by rw[l λ v c=>by simp[b] at c;have:=e v;omega,y,mul_one]
     obtain⟨q,_⟩:=a2;omega
   .
     have:2*M+#X<=#b*M:=by nlinarith only[ab,u,hr,show 2<=M by omega]
     omega
 by_cases hp : Odd #b/\∀ w∉b,d w=0
 .
   obtain⟨⟨q,hq⟩,hz⟩:=hp;have hD:=l hz;have ae:2<=#b:=by nlinarith only[ac,hD,a1]
   have g:2<=M:=by by_contra h;rw[show M=1 by omega,mul_one] at hD;obtain⟨s,_⟩:=a2;omega
   obtain⟨v0,a6⟩:=m;let X:=b.erase v0;have u:#X=#b-1:=Zm a6;obtain⟨i,a5,_⟩:=k X (Je _ _) (Zv.1 (by omega))
   refine⟨X,⟨q,by omega⟩,by omega,by omega,λ v c=>j v (Je _ _ c),?_,Or.inl ?_⟩
   .
     have:2*M+#b<=#b*M+1:=by nlinarith only[g,show 3<=#b by omega]
     change 2*I.sup (a X)<=D-#X;omega
   .
     have:=a5 g
     have:Bi d=2*M:=by dsimp [Bi];rw[show I.sup d=M from rfl];split_ifs with y o <;> [omega;(obtain⟨v,_,_⟩:=o;have:=hz v (by simp[b];omega);omega);rfl]
     change Bi (a X)+1<=Bi d;omega
 have:=Zv.2 m
 obtain⟨X,a4,⟨q,hq⟩,hX1,hXu,hDg⟩ :∃ X,b⊆X/\Even #X/\(∀ v∈X,1<=d v)/\#X<=#b+1/\#b*M+(#X-#b)<=D:=by
  by_cases a3 : Even #b
  . exact⟨b,Subset.rfl,a3,j,by omega,by simpa using a9⟩
  .
    have ho:=Nat.not_even_iff_odd.1 a3
    obtain⟨w,z,a8⟩:∃ w,w∉b/\1<=d w:=by by_contra h;push Not at h;exact hp ⟨ho,λ w hw=>by have:=h w hw;omega⟩
    obtain⟨q,_⟩:=ho;have:=Yn z;have y:=sum_le_sum_of_subset (f:=d) (Y6 (insert w b));rw[Qk z,p] at y;exact⟨insert w b,Jz _ _,⟨q+1,by omega⟩,λ v c=>(Zd.1 c).elim (· ▸ a8) (j v),by omega,by omega⟩
 have:=Zf a4
 have i:I.sup (a X)<=M-1:=Finset.sup_le λ v _=>by
  dsimp [a];split_ifs with c;· have:=e v;omega
  . have:=e v;have:d v≠M:=λ h=>c (a4 (A0.2 ⟨Z0 v,h⟩));omega
 have:=t (a X);refine⟨X,⟨q,hq⟩,by omega,by omega,hX1,?_,Or.inl (by change Bi (a X)+1<=Bi d;omega)⟩
 change 2*I.sup (a X)<=D-#X
 by_cases o : #X=2;· omega
 have:2*M+#b<=#b*M+2:=by nlinarith only[a1,show 2<=#b by omega]
 omega
set_option maxHeartbeats 800000 in
lemma Eb{ρ η ν:J}(o:0 < ρ)(y:ρ<=1)(ab:0 < η)(a9:η<=ρ/512)(aa:0 < ν)(z:ν<=ρ^3/10^6) :∃ au:ℕ,∀(n q:ℕ),au<=n->Even n ->ρ*(n:J)<=(q:J)->q<=n ->∀(G:Z1 (Fin n)),(∀ v,A9 G v<=q) ->(∀ v,(q:J)-ν*(n:J)<=(A9 G v:J)) ->(∀ w,2*(q-A9 G w)<=∑ v:Fin n,(q-A9 G v)) ->BJ G ((q:J)/(n:J)) η ->∃(k:ℕ) (M:Fin k->O (O (Fin n))),(k:J)<=(30*ν/ρ)*(n:J)/\k<=q/\(∀ i,Ap G (M i))/\(∀ i j,i≠j->F (M i) (M j))/\
        let G':Z1 (Fin n):=
         {
          Adj:=λ u v=>G.Adj u v/\∀ i:Fin k,{u,v}∉M i
          symm:=⟨λ u v ⟨h,hn⟩=>⟨h.symm,λ i hm=>hn i (by rwa[Wf])⟩⟩
          loopless:=⟨λ u ⟨h,_⟩=>G.loopless.irrefl u h⟩ }
        (∀ v,A9 G' v=q-k)/\
        BJ G' (((q-k:ℕ):J)/(n:J)) (2*(η+Y3 (30*ν/ρ))):=by
 set s:=30*ν/ρ
 obtain⟨b2,b6⟩:=CU o y (η:=η+Y3 s) (by positivity) (by
  linarith only[a9,o,show Y3 s<=ρ/180 by simpa[Qc (by positivity : 0<=ρ/180)] using Js ((Ze o).2 (by nlinarith only[z,Wn o 3] : 30*ν<=(ρ/180)^2*ρ))])
 refine⟨max b2 (⌈1000/ρ⌉₊+100),λ n q hn ak a2 bh G ag aq b9 bd=>?_⟩;let N:=@A7 n;let dg:=@A9 n;have hn' : ⌈1000/ρ⌉₊+100<=n:=(Yj _ _).trans hn;have x : (0 : J) < n:=by exact_mod_cast (by omega : 0 < n)
 have a1:(1000:J)<=ρ*n:=((Ze o).1 ((W1 _).trans (by exact_mod_cast (by omega : ⌈1000/ρ⌉₊<=n)))).trans_eq (Y8 _ _)
 have a8:s<=ρ/100:=(Ze o).2 (by nlinarith only[z,o,y,Yd ρ]);have av : ν<=ρ/100:=by nlinarith only[z,o,y,Yd ρ]
 let rs:=⌊(ρ/16)*n⌋₊;let r2:=2*rs;have ah : (ρ/20)*n<=r2:=(by dsimp [r2];push_cast;linarith only[Yu ((ρ/16)*n),a1])
 have b4:(r2:J)<=(ρ/8)*n:=(by dsimp [r2];push_cast;linarith only[Wt (show (0 : J)<=(ρ/16)*n by positivity)]);let M0:=⌊ν*n⌋₊;let D0:=∑ v : Fin n,(q-dg G v)
 have al v:((q-dg G v:ℕ):J)<=ν*n:=by rw[Yf (ag v)];linarith only[aq v]
 have bf:(D0:J)<=ν*n^2:=by rw[Yy];have:=Ax (A:=(I:O (Fin n))) λ v _=>al v;simp only[Y2,Zt] at this;nlinarith only[this]
 let r (L:List _):=L.foldr (λ M H=>H\AK M) G
 have a4:∀ L u v,(r L).Adj u v↔G.Adj u v/\∀ m∈L,{u,v}∉m:=by
  intro L;induction L with
  | nil=>simp[r]
  | cons M L ih=>
   intro u v;change (r L\AK M).Adj u v↔_;simp only[SimpleGraph.sdiff_adj,AK,ih,Qt,forall_eq_or_imp];exact⟨λ⟨⟨g,l⟩,m⟩=>⟨g,λ hm=>m ⟨G.ne_of_adj g,hm⟩,l⟩,λ⟨g,m,l⟩=>⟨⟨g,l⟩,λ⟨_,hm⟩=>m hm⟩⟩
 have aj:∀ L,(∀ m∈L,Ap G m)->∀ v,#(N G v\N (r L) v)<=L.length:=by
  intro L;induction L with
  | nil=>simp[r]
  | cons M L ih=>
   intro hL v;rw[GP] at hL
   have:=Zf (s:=N G v\N (r (M :: L)) v) (t:=(N G v\N (r L) v)∪N (AK M) v) λ w hw=>by dsimp [N,r] at hw ⊢;rw[Fp] at hw;simp only[Y0,Y9] at hw ⊢;tauto
   have:#(N (AK M) v)<=1:=AI hL.1.1 v;have:=Zw (N G v\N (r L) v) (N (AK M) v);have:=ih hL.2 v;simp only[List.length_cons];omega
 have ai L (hL:∀ m∈L,Ap G m) (hk:(L.length:J)<=s*n):BJ (r L) ((q:J)/n) (η+Y3 s):=Co ab.le (by positivity) bd λ v=>by
   rw[show #(N (r L) v\N G v)=0 from Jf.2 (sdiff_eq_empty_iff_subset.2 λ w hw=>
    AT.2 ((a4 L v w).1 (AT.1 hw)).1),add_zero]
   exact (J6.2 (aj L hL v)).trans hk
 let p L v:=(q-L.length)-dg (r L) v;let ar L:=(∀ m∈L,Ap G m)/\List.Pairwise F L;have af:(0:J) < r2:=(by linarith only[ah,a1]);have b0 : (2 : J)*M0*ρ<=10*ν*n:=(by nlinarith only[Wt (by positivity : (0 : J)<=ν*n),o,y,aa,x])
 have az:(D0:J)*ρ<=20*ν*n*r2:=by nlinarith only[bf,ah,o,aa,x]
 have b3:∀ Dr L,ar L->(∀ v,dg (r L) v<=q-L.length) ->∑ v,p L v=Dr->2*I.sup (p L)<=Dr->Even Dr ->L.length*r2+Bi (p L)*r2+Dr<=2*M0*r2+D0 ->∃ L',(L'.length:J)<=s*n/\ar L'/\∀ v,dg (r L') v=q-L'.length:=by
  intro Dr;induction Dr using Nat.strong_induction_on with
  | h Dr ih=>
   intro L ⟨hL,a7⟩ ae a3 bk be a0
   have a5:(L.length:J)<=s*n:=by
    have h1:(L.length:J)*r2<=2*M0*r2+D0:=by exact_mod_cast (by omega : L.length*r2<=2*M0*r2+D0)
    dsimp [s];rw[div_mul_eq_mul_div,Zr o];exact le_of_mul_le_mul_right (by nlinarith only[Zi h1 o.le,b0,az,af]) af
   by_cases h0 : Dr=0
   . refine⟨L,a5,⟨hL,a7⟩,λ v=>?_⟩;have b7:p L v<=Dr:=a3 ▸ single_le_sum (f:=p L) (λ _ _=>Nat.zero_le _) (Z0 v);dsimp [p] at b7;have:=ae v;omega
   obtain⟨X,ao,bj,ba,ap,b1,b5⟩:=K1 (by exact_mod_cast x) (p L) rs (by have : 0 < 2*rs:=(by exact_mod_cast af);omega) (by omega) (by rwa[a3]) (by rwa[a3])
   rw[a3] at b1;let U:=(I:O (Fin n))\X;have an:(#X:J)<=(ρ/8)*n:=(show (#X:J)<=r2 by exact_mod_cast ba).trans b4
   have am u (_:u∈U):(ρ/4)*n<=#(N (r L) u∩U):=by
    have bg:(dg G u:J)<=#(N (r L) u∩U)+L.length+#X:=by
     exact_mod_cast ((Zf (t:=(N (r L) u∩U)∪(N G u\N (r L) u)∪X) λ w hw=>by simp[U];tauto).trans
      ((Zw _ _).trans (Nat.add_le_add_right (Zw _ _) _))).trans
      (Nat.add_le_add_right (Nat.add_le_add_left (aj L hL u) _) _)
    nlinarith only[bg,aq u,a2,a5,a8,an,av,x]
   have bb:#U+#X=n:=(by simpa[U] using Zn (Y6 X));obtain⟨Mn,a6,bc⟩:=b6 n (We (Yp _ _) hn) (r L) U
    (by obtain⟨a,_⟩:=ak;obtain⟨b,_⟩:=ao;exact⟨a-b,by omega⟩)
    (by have aw : (#U : J)+#X=n:=(by exact_mod_cast bb);nlinarith only[aw,an,y,x])
    am λ S T d hS hT=>by nlinarith only[(ai L hL a5).1 S T d hS hT,(Zr x).2 a2,o,show (0 : J)<=#S*#T by positivity]
   have b8 v : dg (r (Mn :: L)) v=dg (r L) v-if v∈X then 0 else 1:=by change dg (r L\AK Mn) v=_;dsimp [dg];rw[B7 a6,bc];by_cases hv : v∈X <;> simp[U,hv]
   have bi:L.length+1<=q:=by exact_mod_cast (show (L.length:J)+1<=q by nlinarith only[a5,a8,a2,a1,x])
   set d':=λ v=>if v∈X then p L v-1 else p L v
   have ac v:p (Mn :: L) v=d' v/\dg (r (Mn :: L)) v<=q-(Mn :: L).length:=by
    dsimp [p,d'];rw[b8 v];have:=ae v;split_ifs with hv
    . have:=ap v hv;dsimp [p] at this;omega
    .
      have:1<=dg (r L) v:=by
       exact_mod_cast (by linarith only[a1] : (1 : J)<=(ρ/4)*n).trans ((am v (Y0.2 ⟨Z0 v,hv⟩)).trans (AC Zq))
      omega
   have hd':p (Mn :: L)=d':=funext λ v=>(ac v).1
   have ax:∑ v,d' v+#X=Dr:=by
    rw[<- a3,show #X=∑ v : Fin n,if v∈X then 1 else 0 by simp,<- Yg]
    exact Zb rfl λ v _=>by dsimp [d'];split_ifs with hv <;> [have:=ap v hv;skip] <;> omega
   refine ih (Dr-#X) (by omega) (Mn :: L)
    ⟨GP.2 ⟨⟨a6.1,λ f hf=>let ⟨a,b,e,ha⟩:=a6.2 f hf;⟨a,b,e,((a4 L a b).1 ha).1⟩⟩,hL⟩,
    H6.2 ⟨λ m hm=>Za.2 λ e h1 h2=>by obtain⟨a,b,rfl,ha⟩:=a6.2 e h1;exact ((a4 L a b).1 ha).2 m hm h2,a7⟩⟩
    (λ v=>(ac v).2) (by rw[hd'];omega) (by rwa[hd']) (by obtain⟨c,_⟩:=be;obtain⟨b,_⟩:=ao;exact⟨c-b,by omega⟩)
    (by rw[hd',List.length_cons];rcases b5 with h | ⟨h,hX⟩ <;> [nlinarith only[a0,h,Nat.sub_le Dr #X];nlinarith only[a0,h,hX,ax,show Dr-#X+r2=Dr by omega]])
 have ay:Even D0:=by
  have h1:D0+2*#G.edgeFinset=n*q:=by
   rw[<- SimpleGraph.sum_degrees_eq_twice_card_edges,show ∑ v,G.degree v=∑ v,dg G v from Zb rfl λ _ _=>Z8 card (by ext;simp[A7]),<- Yg]
   simpa using Zb (s₁:=(I:O (Fin n))) rfl λ v _=>Nat.sub_add_cancel (ag v)
  obtain⟨a,ha⟩:=ak;have : n*q=a*q+a*q:=by rw[ha,Qn]
  exact⟨a*q-#G.edgeFinset,by omega⟩
 obtain⟨L,a0,⟨hL,a7⟩,hrg⟩:=b3 D0 [] ⟨by simp,List.Pairwise.nil⟩ (λ v=>by simpa[r] using ag v) rfl
  (by obtain⟨w,_,hw⟩:=exists_mem_eq_sup (s:=I) ⟨⟨0,by exact_mod_cast x⟩,Z0 _⟩ (p []);exact hw ▸ b9 w)
  ay (by have : Bi (p [])<=2*M0:=(by dsimp [Bi];split_ifs <;> omega : Bi (p [])<=2*I.sup (p [])).trans (W7 2 (Finset.sup_le λ v _=>Nat.le_floor (al v)));simp only[List.length_nil,zero_mul,zero_add];exact Nat.add_le_add_right (Nat.mul_le_mul_right _ this) D0)
 have ad:L.length<=q:=by exact_mod_cast (show (L.length:J)<=q by nlinarith only[a0,a8,a2,x])
 have hw:=List.pairwise_iff_getElem.1 a7;refine⟨L.length,λ i=>L[i.val],a0,ad,λ i=>hL _ (List.getElem_mem i.isLt),λ i j h=>(lt_or_gt_of_ne (Fin.val_ne_of_ne h)).elim (hw _ _ i.isLt j.isLt) λ h=>(hw _ _ j.isLt i.isLt h).symm,?_⟩
 suffices ∀ G':Z1 (Fin n),r L=G' ->(∀ v,dg G' v=q-L.length)/\BJ G' (((q-L.length:ℕ):J)/n) (2*(η+Y3 s)) from
  this _ (by ext u v;rw[a4];simp[List.forall_mem_iff_getElem,Fin.forall_iff])
 rintro _ rfl;refine⟨hrg,Dy (ai L hL a0) ?_⟩;rw[Yf ad,sub_div,sub_sub_cancel,Qi (by positivity)]
 nlinarith only[(Ze x).2 a0,Jj (show 0<=s by positivity),J2 s,a8,y,ab]
abbrev Cc n:=O (A6 n)
abbrev Aa{n}:=@A7 n
abbrev Ak{n}:=@A9 n
abbrev Bc{n}:=@Aj n
abbrev AJ{n}:=@Ab n
abbrev Ai{a}[Z5 a]:=@A5 a _
abbrev F0{n}:=@Ap n
abbrev H5{n}:=@AK n
abbrev Gm{n}:=@BJ n
abbrev Bo{a}[W2 a](p:a->Prop)[Zs p]:=I.filter p
abbrev GN{n}(G:Ah n)(A B:A6 n):=∀ u v,G.Adj u v->(u∈A/\v∈B)\/(u∈B/\v∈A)
abbrev L4{n t}(g:Fin n->Fin t->Bool) j:=
 let A:=Bo (g · j=true);let B:=Bo (g · j=false);F A B/\A∪B=I/\#A=n/2/\#B=n/2
abbrev IA{n t}(G:Ah n)(g:Fin n->Fin t->Bool)(d:ℕ)(a:J):=∀ v x,|(#((Aa G v).filter (g ·=x)):J)-d/(2:J)^t|<=a/(2:J)^t*n
abbrev GJ:=@Yk
abbrev Ba:=@Y7 J _
abbrev E8:=@AY
abbrev EZ{n}:=Fin.castSucc_injective n
abbrev KH:=@Fin.castSucc_ne_last
abbrev FN:=@Wr
abbrev Fk{n}:=card_fin n
abbrev E9:=@Equiv.symm_apply_apply
abbrev EE{u v:J}:=W9 u v
abbrev ED{u v:J}:=Wl u v
abbrev CT{u v:ℕ}:=Yp u v
abbrev DI{u v:ℕ}:=Yj u v
abbrev I6:=@W3
abbrev CW:=@Zq
abbrev BY:=@Y5
abbrev I8:=@Yr
abbrev Fz:=@Zn
abbrev H4:=@Wi
section
variable {a b:Type*} {n k:ℕ} {s t:O a} {x:a}
lemma Dh{u v:ℕ}(h:u<=v):(u:J)<=v:=J6.2 h
lemma EX{u v:ℕ}(h:(u:J)<=v):u<=v:=J6.1 h
lemma Ev{u:ℕ}(h:0 < u):(0:J) < u:=J9.2 h
lemma JR{p : Prop}[Decidable p] : (0:J)<=if p then 1 else 0:=by split_ifs <;> norm_num
lemma F3{u v:J}(c:0 < v)(h:⌈u/v⌉₊<=k):u<=v*k:=by have:=(Ze c).1 ((W1 _).trans (Dh h));linarith
lemma K9{u v:J}(c:0<=v)(h:u<=v^2):Y3 u<=v:=(Js h).trans_eq (Qc c)
lemma BV{G:Ah n}{v}:Ak G v=#(Aa G v):=rfl
lemma Fy(G:Ah n)(A B:A6 n):AJ G A B=∑ u∈A,#(Aa G u∩B):=Ce G A B
lemma KE(G:Ah n)(A B:A6 n):AJ G A B=∑ u∈B,#(Aa G u∩A):=EA G A B
lemma KF(G:Ah n)(A B:A6 n):AJ G A B=AJ G B A:=Eh G A B
lemma HC:#(I:O (Fin n->Bool))=2^n:=by simp
lemma CA[AddCommMonoid b]{f g:a->b}(h:∀ z∈s,f z=g z):∑ z∈s,f z=∑ z∈s,g z:=Zb rfl h
lemma JP:x∈({x}:O a):=Jc x
lemma I9[Z5 b](f:a->b)(c:Injective f):#(s.image f)=#s:=Z7 s c
lemma Fi(c:J):∑ _∈s,c=#s*c:=CM s c
variable [Z5 a]
lemma JQ{y}:y∈insert y s:=Zu y s
lemma Fj(h:x∈s):x∈s∪t:=Zg t h
lemma I5(h:x∈t):x∈s∪t:=Zp s h
lemma L3{u v w:O a}(h:s⊆u∪v∪w):(#s:J)<=#u+#v+#w:=(Bf h).trans ((Do _ _).trans (Q7 (Do _ _) le_rfl))
lemma JT(A B:O (O a)):Ai (A∪B)=Ai A∪Ai B:=union_biUnion
end
def Gj(α:Type*)[W2 α][Nonempty α]:Az α where
 w _:=(1:J)/Fintype.card α
 w_nonneg _:=by positivity
 sum_w:=by rw[Fi,Y2];exact mul_one_div_cancel (by exact_mod_cast (Fintype.card_pos (α:=α)).ne')
lemma I3{d:Type*}[W2 d](P:Az d)(c a:d->Prop) :P.prob (λ w=>c w\/a w)<=P.prob c+P.prob a:=by
 simpa[sum_pair (by decide : (true:Bool)≠false)] using
  (P.mu λ w (h:c w\/a w)=>h.elim (λ h=>⟨true,by simp,h⟩) (λ h=>⟨false,by simp,h⟩)).trans
   (P.nc ({true,false} : O Bool) λ b w=>if b then c w else a w)
lemma EY{a:Type*}[W2 a](P:Az a)(E:a->Prop)[Zs E] :P.expect (λ w=>if E w then (1:J) else 0)=P.prob E:=by rw[P.mo];congr 1;ext w;by_cases h : E w <;> simp[h]
lemma Iz{n:ℕ}{G:Ah n}{p z:J} :Gm G p z<->∀ S T:A6 n,F S T->z*n<=#S->z*n<=#T->|(AJ G S T:J)-p*#S*#T|<=z*#S*#T:=⟨λ⟨l,u⟩ S T d hS hT=>Yb.2 ⟨by linarith [l S T d hS hT],by linarith [u S T d hS hT]⟩,λ h=>⟨λ S T d hS hT=>by linarith [(Yb.1 (h S T d hS hT)).1],λ S T d hS hT=>by linarith [(Yb.1 (h S T d hS hT)).2]⟩⟩
lemma Fx{c x b:J}(d:0<=c)(a:0 < x)(h:2*c < b*x^2):c*Z6 (-x) < b:=by refine (Ar (AN 2 a) d).trans_lt ?_;rw[show (J0 2:J)=2 by norm_num [J0],mul_div_assoc',div_lt_iff₀ (Wn a 2)];linarith
lemma EW{m:ℕ}{d:Fin m->Type*}{f:(∀ i,d i)->J}{c:Fin m->J}(h:∀ i b a,(∀ k≠i,b k=a k)->f b<=f a+c i)(w i x) :
  |f (update w i x)-f w|<=c i:=
 Yb.2 ⟨by linarith [h i w (update w i x) λ k hk=>(update_of_ne hk x w).symm],
  by linarith [h i (update w i x) w λ k hk=>update_of_ne hk x w]⟩
lemma I4{m:ℕ}{β:Fin m->Type*}[∀ i,W2 (β i)](P:∀ i,Az (β i))(f:(∀ i,β i)->J)(c:Fin m->J)(g:∀ i,0<=c i)(d:∀ w i x,|f (update w i x)-f w|<=c i)
  {μ t e S:J} (b:0 < t) (j:0 < S) (a:∑ i,c i^2<=S)
  (k:|(AA P).expect f-μ|<=e) :
  (AA P).prob (λ w=>t+e < |f w-μ|)<=2*Z6 (-2*t^2/S):=
 (((AA P).mu (E₂:=λ w=>f w<=(AA P).expect f-t\/(AA P).expect f+t<=f w) λ w h=>by
  have h1:=le_abs.1 (show t<=|f w-(AA P).expect f| by linarith [X0 (f w) ((AA P).expect f) μ])
  rcases h1 with h1 | h1 <;> [right;left] <;> linarith).trans (I3 _ _ _)).trans
  (by linarith [CD P f c g d b j a,EH P f c g d b j a])
lemma Gt{m:ℕ}{α:Type*}[Z5 α]{f:Fin m->α}(b:Injective f)
  {p:Fin m->Prop} [Zs p] {T:O α} (c:∀ i,p i->f i∈T) :
  ∑ i,(if p i then (1:J) else 0)^2<=#T:=by
 calc
  ∑ i,(if p i then (1:J) else 0)^2=(#((Bo p).image f):J):=by
   rw[I9 _ b,<- Qg];exact CA λ i _=>by split_ifs <;> norm_num
  _<=#T:=Bf λ e he=>by obtain⟨i,a,rfl⟩:=Z9.1 he;exact c i (Y.1 a).2
lemma Ew{n:ℕ}{G:Ah n}{A B:A6 n}(c:F A B)(d:GN G A B) :(∀ a∈A,Aa G a⊆B)/\(∀ b∈B,Aa G b⊆A):=⟨λ a ha b h=>(d a b (Ad.1 h)).elim (·.2) λ h=>Zc h.1 (Za.1 c ha),λ b hb' a h=>(d b a (Ad.1 h)).elim (λ h=>Zc h.1 (J7.1 c hb')) (·.2)⟩
def Em{n k:ℕ}(G:Ah n)(M:Fin k->Cc n):Ah n where
 Adj u v:=G.Adj u v/\∀ i,{u,v}∉M i
 symm:=⟨λ _ _ ⟨h,hn⟩=>⟨h.symm,λ i hm=>hn i (by rwa[Wf])⟩⟩
 loopless:=⟨λ u ⟨h,_⟩=>G.loopless.irrefl u h⟩
lemma I7{n k:ℕ}{G:Ah n}{M:Fin k->Cc n}(f:∀ i,F0 G (M i))(v:Fin n) :Aa G v\Aa (Em G M) v=I.biUnion λ i=>Aa (H5 (M i)) v:=by
 ext w;simp only[Y0,Zk,AV,Yc,Ad,Em,H5];refine⟨λ⟨hG,hn⟩=>?_,λ⟨i,_,d⟩=>by obtain⟨a,b,e,c⟩:=(f i).2 _ d;exact⟨Bz.1 (e ▸ Bz.2 c),λ h=>h.2 i d⟩⟩
 obtain⟨i,d⟩:∃ i,({v,w}:A6 n)∈M i:=by by_contra h;push Not at h;exact hn ⟨hG,h⟩
 exact⟨i,hG.ne,d⟩
abbrev En{n k:ℕ}(G:Ah n)(M:Fin k->Cc n):Prop:=(∀ c,F0 G (M c))/\(∀ b a,b≠a->F (M b) (M a))/\(∀ e∈Bc G,∃ c,e∈M c)
lemma IC{n:ℕ}(G:Ah n):∑ v,Ak G v=2*#(Bc G):=by
 rw[CA λ v _=>show Ak G v=G.degree v by rw[BV,SimpleGraph.degree];congr 1;ext w;simp[Ad],SimpleGraph.sum_degrees_eq_twice_card_edges]
 congr 1;have b (u v:Fin n):(s(u,v):Sym2 (Fin n)).toFinset={u,v}:=by ext;simp[Sym2.mem_toFinset]
 exact J3 (λ e _=>e.toFinset)
  (λ e h=>by obtain⟨u,v⟩:=e;rw[b];exact Bz.2 (SimpleGraph.mem_edgeFinset.1 h))
  (λ _ _ _ _ h=>Sym2.ext λ x=>by simpa[Sym2.mem_toFinset] using Z8 (x∈·) h)
  (λ e h=>by obtain⟨u,v,rfl,a⟩:=E8.1 h;exact⟨s(u,v),SimpleGraph.mem_edgeFinset.2 a,b u v⟩)
lemma Gk{n a b:ℕ}{G:Ah n}(s:a<=b)(f:Fin a->Cc n)(l:∀ i,F0 G (f i))(m:∀ i j,i≠j->F (f i) (f j))(o:Fin (b-a)->Cc n)(d:En (Em G f) o):∃ M:Fin b->Cc n,En G M:=⟨λ c=>if hc : c.val < a then f ⟨c.val,hc⟩ else o ⟨c.val-a,by omega⟩,λ c=>by
  dsimp only;split_ifs with hc
  . exact l _
  . exact⟨(d.1 _).1,λ e he=>let ⟨u,v,e',g⟩:=(d.1 _).2 e he;⟨u,v,e',g.1⟩⟩,
 λ c1 c2 hne=>by
  dsimp only;split_ifs with h1 h2 h2
  . exact m _ _ λ h=>hne (Ja (Fin.mk.inj h))
  . exact Za.2 λ e h1' h2'=>by obtain⟨_,_,rfl,g⟩:=(d.1 _).2 e h2';exact g.2 _ h1'
  . exact Za.2 λ e h1' h2'=>by obtain⟨_,_,rfl,g⟩:=(d.1 _).2 e h1';exact g.2 _ h2'
  . exact d.2.1 _ _ λ h=>hne (Ja (by have:=Fin.mk.inj h;omega)),
 λ e he=>by
  obtain⟨u,v,rfl,r⟩:=E8.1 he
  by_cases k : ∃ i,({u,v} : A6 n)∈f i
  . obtain⟨i,q⟩:=k;exact⟨⟨i.val,by omega⟩,by simp[i.isLt,q]⟩
  .
   push Not at k;obtain⟨j,p⟩:=d.2.2 {u,v} (Bz.2 ⟨r,k⟩)
   exact⟨⟨a+j.val,by omega⟩,by dsimp only;rw[Jm (by omega)];convert p using 2;exact Ja (by dsimp;omega)⟩⟩
lemma KC{t:ℕ}(m:0 < t)(x:Fin t->Bool)(j:Fin t) :∑ y∈Bo λ y:Fin t->Bool=>y j≠x j,(1:J)/(#(Bo λ k=>y k≠x k):J)=((2:J)^t-1)/t:=by
 let f (y:Fin t->Bool):=#(Bo λ k=>y k≠x k)
 have n (i:Fin t):∑ y∈Bo λ y=>y i≠x i,(1:J)/f y=∑ y∈Bo λ y=>y j≠x j,(1:J)/f y:=by
  let a:=Equiv.swap i j;let b (y:Fin t->Bool) k:=xor (x k) (xor (y (a k)) (x (a k)));have g y k:(b y k≠x k)<->(y (a k)≠x (a k)):=(by dsimp [b];cases y (a k) <;> cases x (a k) <;> cases x k <;> decide);have l y:b (b y)=y:=funext λ k=>by dsimp [b];rw[Equiv.swap_apply_self];cases y k <;> cases x k <;> cases x (a k) <;> decide
  exact sum_bij (λ y _=>b y) (λ y hy=>Y.2 ⟨AV _,(g y j).2 (by simpa[a] using (Y.1 hy).2)⟩)
   (λ _ _ _ _ h=>by simpa[l] using Z8 b h)
   (λ y hy=>⟨b y,Y.2 ⟨AV _,(g y i).2 (by simpa[a] using (Y.1 hy).2)⟩,l y⟩)
   λ y _=>by
    congr 2;exact J3 (λ k _=>a k) (λ k d=>Y.2 ⟨AV _,(g y (a k)).2 (by simpa[a] using (Y.1 d).2)⟩)
     (λ _ _ _ _ h=>a.injective h) (λ k d=>⟨a k,Y.2 ⟨AV _,(g y k).1 (Y.1 d).2⟩,Equiv.swap_apply_self i j k⟩)
 have e:∑ i:Fin t,∑ y∈Bo λ y=>y i≠x i,(1:J)/f y=(2:J)^t-1:=by
  rw[CA λ i _=>Wu _ _,J4,CA λ y _=>show ∑ i,(if y i≠x i then (1:J)/f y else 0)=if y≠x then 1 else 0 by
   rw[<- Wu,Fi];by_cases c : y=x
   . subst c;simp
   . rw[if_pos c];obtain⟨k,d⟩:=Function.ne_iff.1 c;exact mul_one_div_cancel (Ev (Zv.2 ⟨k,Y.2 ⟨AV k,d⟩⟩)).ne',
   <- Wu,Fi,mul_one,show I.filter (λ y:Fin t->Bool=>y≠x)=I.erase x by ext;simp[ne_comm],Zm (AV x),HC,Yf Nat.one_le_two_pow]
  norm_num
 rw[CA λ i _=>n i,Fi,Fk] at e;rw[eq_div_iff (Ev m).ne'];linarith
set_option maxHeartbeats 800000 in
lemma JS{t:ℕ}{b:J}(a6:0 < b) :∃ a3:ℕ,∀(n d:ℕ),a3<=n->Even n->∀ G:Ah n,(∀ v,Ak G v=d) ->∃ g:Fin n->Fin t->Bool,(∀ j,L4 g j)/\IA G g d b:=by
 let K:=2^t;have l : (0:J) < K:=(by positivity);refine⟨⌈100*(K:J)^5/b^4⌉₊+100,λ n d hn ⟨m,hm⟩ G hr=>?_⟩
 have p:(0:J) < n:=Ev (by omega)
 have a1:100*(K:J)^5<=b^4*n:=F3 (by positivity) (by omega)
 let Ai:Fin m ⊕ Fin m ≃ Fin n:=Fintype.equivOfCardEq (by simp[hm])
 let a (w:Fin m->Fin t->Bool) v:Fin t->Bool:=match Ai.symm v with | .inl i=>w i | .inr i=>λ j=>!(w i j)
 have a2 w j:L4 (a w) j:=by
  let A:=Bo (a w · j=true);let B:=Bo (a w · j=false)
  have hd:F A B:=Za.2 λ v h1 h2=>Bool.noConfusion ((Y.1 h1).2.symm.trans (Y.1 h2).2);have hu:A∪B=I:=(by ext v;simp only[Y9,Y,AV,Yc,iff_true,A,B];cases a w v j <;> simp);let τ v:=Ai (Sum.swap (Ai.symm v));have s v : τ (τ v)=v:=by simp[τ]
  have r v:a w (τ v) j=!(a w v j):=(by dsimp [a,τ];rw[E9];cases Ai.symm v <;> simp);have a7:#A=#B:=J3 (λ v _=>τ v) (λ v hv=>Y.2 ⟨AV _,by rw[r,(Y.1 hv).2];rfl⟩)
   (λ _ _ _ _ h=>by simpa[s] using Z8 τ h) (λ v hv=>⟨τ v,Y.2 ⟨AV _,by rw[r,(Y.1 hv).2];rfl⟩,s v⟩)
  have:=G7 hd;rw[hu,Fk] at this;exact⟨hd,hu,by change #A=n/2;omega,by change #B=n/2;omega⟩
 let Pi (_:Fin m):=Gj (Fin t->Bool);let P:=AA Pi;let o (c:Fin t->Bool) (w:Fin m->Fin t->Bool) i j:=xor (w i j) (c j)
 have a4 c (g:(Fin m->Fin t->Bool)->J):P.expect (λ w=>g (o c w))=P.expect g:=by
  have hi w:o c (o c w)=w:=funext λ i=>funext λ j=>by dsimp [o];cases w i j <;> cases c j <;> decide
  exact sum_bij (λ w _=>o c w) (λ _ _=>AV _) (λ _ _ _ _ h=>by simpa[hi] using Z8 (o c) h) (λ w _=>⟨o c w,AV _,hi w⟩) λ _ _=>rfl
 let z (q:Fin n × (Fin t->Bool)) w:=b/K*n < |(#((Aa G q.1).filter (a w ·=q.2)):J)-d/K|
 have hq (q:Fin n × (Fin t->Bool)):P.prob (z q)<=2*Z6 (-(b^2/K^2)*n):=by
  rcases q with ⟨v,x⟩;let f (y:Fin t->Bool) w:J:=#((Aa G v).filter (a w ·=y))
  have a5:P.expect (f x)=d/K:=by
   have hs y:P.expect (f y)=P.expect (f x):=by
    rw[<- a4 λ j=>xor (x j) (y j)];congr 1;ext w;dsimp [f];congr 2;ext u;simp only[Y];refine and_congr_right λ _=>?_;dsimp [a,o]
    cases Ai.symm u <;> (simp only[funext_iff];exact forall_congr' λ k=>by cases w _ k <;> cases x k <;> cases y k <;> decide)
   have a0:∑ y:Fin t->Bool,P.expect (f y)=d:=by
    rw[<- P.mz,show (λ w=>∑ y,f y w)=λ _=>(d:J) from funext λ w=>by dsimp [f];rw[<- Yy,<- card_eq_sum_card_fiberwise (f:=a w) (t:=I) λ _ _=>AV _];exact_mod_cast hr v,P.mv]
   rw[CA λ y _=>hs y,Fi,HC] at a0;rw[eq_div_iff l.ne'];linarith
  have hd:=EW (f:=f x) (c:=λ _ : Fin m=>(2:J)) λ i w1 w2 heq=>by
   have hs:(Aa G v).filter (a w1 ·=x)⊆{Ai (.inl i),Ai (.inr i)}∪(Aa G v).filter (a w2 ·=x):=λ u hu=>by
    have⟨hN,hS⟩:=Y.1 hu
    by_cases h1 : Ai.symm u=.inl i
    . exact Fj (by rw[<- Ai.apply_symm_apply u,h1];exact JQ)
    by_cases h2 : Ai.symm u=.inr i
    . exact Fj (by rw[<- Ai.apply_symm_apply u,h2];exact I6 JP)
    exact I5 (Y.2 ⟨hN,by rcases h : Ai.symm u with j | j <;> simpa[a,h,heq j (by rintro rfl;simp_all)] using hS⟩)
   have h2:#({Ai (.inl i),Ai (.inr i)}:A6 n)<=2:=(J8 _ _).trans (by simp)
   dsimp [f];exact_mod_cast (AP hs).trans ((Zw _ _).trans (by omega))
  simpa only[add_zero] using (I4 Pi (f x) (λ _=>2) (λ _=>by norm_num) hd (μ:=d/K) (t:=b/K*n) (e:=0) (by positivity) (S:=2*n) (by positivity)
   (by simp;exact_mod_cast (by omega : m*4<=2*n)) (by rw[a5,sub_self,abs_zero])).trans_eq (by congr 2;field_simp [p.ne',l.ne'])
 have⟨w,hw⟩:=P.exists_not_of_sum_prob_lt_one (I:O (Fin n × (Fin t->Bool))) z (by
  refine (CI λ q _=>hq q).trans_lt ?_;rw[show (#(I:O (Fin n × (Fin t->Bool))):J)*(2*Z6 (-(b^2/K^2)*n))=(2*n*K)*Z6 (-((b^2/K^2)*n)) by simp[K];ring]
  refine Fx (by positivity) (by positivity) ?_
  rw[show 1*((b^2/K^2)*n)^2=(b^4*n)*n/K^4 by ring,lt_div_iff₀ (Wn l 4)]
  nlinarith only[mul_lt_mul_of_pos_right (show 4*(K:J)^5 < b^4*n by nlinarith only[a1,Wn l 5]) p,Wn l 4,p])
 exact⟨a w,a2 w,λ v x=>by have h:=not_lt.1 (hw (v,x) (AV _));dsimp [K] at h;push_cast at h;exact h⟩
set_option maxHeartbeats 1200000 in
lemma GM{t:ℕ}(ht:2<=t){p z s:J}(am:0 < p)(ao:0 < z)(an:z<=1)(ay:0 < s) :∃ ah:ℕ,∀(n d:ℕ),ah<=n->p*n<=d->∀(G:Ah n) (g:Fin n->Fin t->Bool),HD G ((d:J)/n) (min s (p/4))->IA G g d z ->∃ B:Fin t->Ah n,(∀ j,B j<=G)/\(∀ j u v,(B j).Adj u v->g u j≠g v j)/\(∀ j1 j2,j1≠j2->∀ u v,¬((B j1).Adj u v/\(B j2).Adj u v))/\(∀ j v,|(Ak (B j) v:J)-(1-1/(2:J)^t)/t*d|<=2*z*n)/\∀ j,∀ X⊆Bo (g · j=true),∀ l⊆Bo (g · j=false),s*n<=#X->s*n<=#l->(d:J)/(2*t*n)*#X*#l<=AJ (B j) X l:=by
 have a1:(0:J) < t:=Ev (by omega)
 refine⟨max (⌈10^4*(t:J)/z^4⌉₊+100) (⌈10^4*(t:J)^2/(p^2*s^2)⌉₊+100),λ n d hn hD G g hL hsd=>?_⟩;have m:(0:J) < n:=Ev (by have:=CT.trans hn;omega)
 have aq:10^4*(t:J)<=z^4*n:=F3 (by positivity) (by have:=CT.trans hn;omega)
 have ap:10^4*(t:J)^2<=p^2*s^2*n:=F3 (by positivity) (by have:=DI.trans hn;omega)
 let dc (e:A6 n):=Bo λ j:Fin t=>∃ u∈e,∃ v∈e,g u j≠g v j;let cE:=(Bc G).filter λ e=>(dc e).Nonempty;let mC:=#cE;let o:cE ≃ Fin mC:=cE.equivFin;have hi:Injective λ i:Fin mC=>(o.symm i).1:=λ _ _ h=>o.symm.injective (Jb h)
 have a5 u v:dc {u,v}=Bo λ j:Fin t=>g u j≠g v j:=by ext j;simp only[dc,Y,AV,Yc,Zd,Z2];exact⟨by rintro⟨a,rfl | rfl,b,rfl | rfl,h⟩;exacts [Zc rfl h,h,h.symm,Zc rfl h],λ h=>⟨u,Or.inl rfl,v,Or.inr rfl,h⟩⟩
 let Ω (i:Fin mC):Type:=dc (o.symm i).1;let Pi (i:Fin mC):Az (Ω i):=@Gj (Ω i) _ (Y.1 (o.symm i).2).2.to_subtype;let P:=AA Pi
 let M (w:∀ i,Ω i) (j:Fin t):Ah n:=
  {
   Adj u v:=∃ h:({u,v}:A6 n)∈cE,(w (o ⟨{u,v},h⟩)).1=j
   symm:=⟨λ u v ⟨h,he⟩=>by have h' : ({v,u} : A6 n)∈cE:=Wf u v ▸ h;exact⟨h',by rwa[show (⟨{v,u},h'⟩ : cE)=⟨{u,v},h⟩ from Jb (Wf v u)]⟩⟩
   loopless:=⟨λ u ⟨h,_⟩=>by obtain⟨a,b,a3,ha⟩:=E8.1 (Y.1 h).1;have:=a3 ▸ I8 ha.ne;simp at this⟩ }
 have ab w j:M w j<=G:=λ _ _ ⟨h,_⟩=>Bz.1 (Y.1 h).1
 have ad w j u v (h:(M w j).Adj u v):g u j≠g v j:=by have h2:=(w (o ⟨{u,v},h.1⟩)).2;simp only[E9] at h2;have r:=a5 u v ▸ h.2 ▸ h2;exact (Y.1 r).2
 have aw w j1 j2 (h:j1≠j2) u v:¬((M w j1).Adj u v/\(M w j2).Adj u v):=λ⟨a,b⟩=>h (a.2.symm.trans b.2)
 have hp {u v} (hG : G.Adj u v) j : P.prob (λ w=>(M w j).Adj u v)=if g u j≠g v j then (1:J)/#(dc {u,v}) else 0:=by
  by_cases a2 : g u j≠g v j
  .
   rw[if_pos a2];have hj:j∈dc {u,v}:=a5 u v ▸ Y.2 ⟨AV j,a2⟩;have r:({u,v}:A6 n)∈cE:=Y.2 ⟨Bz.2 hG,⟨j,hj⟩⟩;let i0:=o ⟨{u,v},r⟩;have hs : (o.symm i0).1={u,v}:=by simp[i0]
   rw[show P.prob (λ w=>(M w j).Adj u v)=P.prob (λ w=>(w i0).1=j) from Z8 P.prob (funext λ _=>propext ⟨(·.2),(⟨r,·⟩)⟩),<- EY P λ w=>(w i0).1=j];dsimp only[P];rw[Gw Pi i0 λ a : Ω i0=>if a.1=j then (1:J) else 0,EY];dsimp only[Az.prob,Pi,Gj,Ω];rw[Zb (show _=({⟨j,hs.symm ▸ hj⟩} : O _) by ext a;simp[Subtype.ext_iff]) λ _ _=>rfl,sum_singleton];simp[hs]
  .
   rw[if_neg a2,show P.prob (λ w=>(M w j).Adj u v)=P.prob (λ _=>False) from
      Z8 P.prob (funext λ w=>propext (iff_false_intro λ h=>a2 (ad w j u v h))),Az.prob];simp
 let BD (q:Fin t × Fin n) w:=2*z*n < |(Ak (M w q.1) q.2:J)-(1-1/(2:J)^t)/t*d|
 let BP (q:Fin t × A6 n × A6 n) w:=q.2.1⊆Bo (g · q.1=true)/\q.2.2⊆Bo (g · q.1=false)/\s*n<=#q.2.1/\s*n<=#q.2.2/\(AJ (M w q.1) q.2.1 q.2.2:J) < d/(2*t*n)*#q.2.1*#q.2.2
 have av q:P.prob (BD q)<=2*Z6 (-2*z^2*n):=by
  rcases q with ⟨j,v⟩;let f (w:∀ i,Ω i):J:=Ak (M w j) v
  have ac:P.expect f=∑ u∈(Aa G v).filter (g · j≠g v j),(1:J)/#(Bo λ k=>g u k≠g v k):=by
   rw[show f=λ w=>∑ u∈Aa G v,if (M w j).Adj v u then (1:J) else 0 from funext λ w=>by
    dsimp [f];rw[BV,show Aa (M w j) v=(Aa G v).filter λ u=>(M w j).Adj v u by ext u;simp only[Ad,Y];exact⟨λ h=>⟨ab w j h,h⟩,(·.2)⟩,<- Qg],
    P.mz,CA λ u hu=>by rw[EY,hp (Ad.1 hu) j],<- Wu]
   exact Zb (by ext u;simp[ne_comm]) λ u _=>by rw[a5];congr 3;ext k;simp[ne_comm]
  have ai:|P.expect f-(1-1/(2:J)^t)/t*d|<=z*n:=by
   rw[ac];let Sj:=Bo λ x:Fin t->Bool=>x j≠g v j;let r (x:Fin t->Bool):=#(Bo λ k=>x k≠g v k)
   rw[<- sum_fiberwise_of_maps_to (g:=g) (t:=Sj) λ u hu=>Y.2 ⟨AV _,(Y.1 hu).2⟩,CA λ x hx=>by
     rw[show ((Aa G v).filter (g · j≠g v j)).filter (g ·=x)=(Aa G v).filter (g ·=x) by
       ext u;simp only[Y];exact⟨λ h=>⟨h.1.1,h.2⟩,λ h=>⟨⟨h.1,h.2.symm ▸ (Y.1 hx).2⟩,h.2⟩⟩,
      CA λ u hu=>by rw[(Y.1 hu).2],Fi],
    show (1-1/(2:J)^t)/t*d=∑ x∈Sj,((d:J)/(2:J)^t)*(1/r x) by
     rw[<- Yz,KC (by omega) (g v) j];field_simp [a1.ne',(by positivity : (2:J)^t≠0)],<- Jo]
   refine (abs_sum_le_sum_abs _ _).trans ((CI (c:=z/(2:J)^t*n) λ x hx=>?_).trans ?_)
   . dsimp only[r];rw[<- sub_mul,abs_mul,Qi (one_div_nonneg.2 (Ba _))];exact (Ar (div_le_one_of_le₀ (Nat.one_le_cast.2 (Zv.2 ⟨j,Y.2 ⟨AV j,(Y.1 hx).2⟩⟩)) (Ba _)) (abs_nonneg _)).trans (by rw[mul_one];exact hsd v x)
   . exact (AS (by exact_mod_cast (Yv Sj).trans_eq HC : (#Sj:J)<=(2:J)^t) (by positivity)).trans_eq (by field_simp [(by positivity : (2:J)^t≠0)])
  let c (i:Fin mC):J:=if v∈(o.symm i).1 then 1 else 0
  have hd:=EW (f:=f) (c:=c) λ i w1 w2 heq=>by
   dsimp only[c,f];by_cases a0 : v∈(o.symm i).1
   .
    rw[if_pos a0,BV,BV]
    have hs:Aa (M w1 j) v⊆Aa (M w2 j) v∪(o.symm i).1.erase v:=λ u hu=>by
     have⟨r,h1⟩:=Ad.1 hu
     by_cases hk : o ⟨{v,u},r⟩=i
     . exact I5 (Yh.2 ⟨((M w1 j).ne_of_adj ⟨r,h1⟩).symm,(by rw[<- hk,E9] : ({v,u} : A6 n)=(o.symm i).1) ▸ I6 JP⟩)
     . exact Fj (Ad.2 ⟨r,(heq _ hk).symm ▸ h1⟩)
    have ax:#((o.symm i).1.erase v)=1:=(by obtain⟨a,b,a3,ha⟩:=E8.1 (Y.1 (o.symm i).2).1;rw[Zm a0,a3,I8 ha.ne]);exact_mod_cast (AP hs).trans ((Zw _ _).trans (by omega))
   . rw[if_neg a0,add_zero];exact Bf λ u hu=>by have⟨r,h1⟩:=Ad.1 hu;exact Ad.2 ⟨r,(heq (o ⟨{v,u},r⟩) λ h=>a0 (by rw[<- h,E9];simp)).symm ▸ h1⟩
  have hS:∑ i,c i^2<=n:=(Gt hi (T:=I.image λ u : Fin n=>({v,u} : A6 n)) λ i a0=>by
   obtain⟨a,b,a3,_⟩:=E8.1 (Y.1 (o.symm i).2).1;rw[a3] at a0 ⊢
   exact (Zd.1 a0).elim (λ h=>h ▸ Dp _ (AV b)) λ hb=>by rw[Z2.1 hb,Wf];exact Dp _ (AV a)).trans (Dh (Yt.trans_eq Fk))
  dsimp only[BD];rw[show 2*z*n=z*n+z*n by ring]
  exact (I4 Pi f c (λ _=>JR) hd (by positivity) m hS ai).trans_eq (by congr 2;field_simp [m.ne'])
 have au q:P.prob (BP q)<=Z6 (-(p^2*s^2/(8*t^2))*n^2):=by
  rcases q with ⟨j,X,l⟩
  by_cases hc : X⊆Bo (g · j=true)/\l⊆Bo (g · j=false)/\s*n<=#X/\s*n<=#l
  .
   have⟨a8,a7,aa,a9⟩:=hc;have hX:F X l:=Za.2 λ v h1 h2=>Bool.noConfusion ((Y.1 (a8 h1)).2.symm.trans (Y.1 (a7 h2)).2);let f (w:∀ i,Ω i):J:=AJ (M w j) X l;let E:=(X ×ˢ l).filter λ q=>G.Adj q.1 q.2
   have ac:3/(4*t)*((d:J)/n)*#X*#l<=P.expect f:=by
    rw[show f=λ w=>∑ q∈E,if (M w j).Adj q.1 q.2 then (1:J) else 0 from funext λ w=>by
     dsimp [f];rw[show AJ (M w j) X l=#(E.filter λ q=>(M w j).Adj q.1 q.2) by unfold AJ Ab;congr 1;ext q;simp only[E,Y];exact⟨λ⟨hP,h⟩=>⟨⟨hP,ab w j h⟩,h⟩,λ⟨⟨hP,_⟩,h⟩=>⟨hP,h⟩⟩,<- Qg],
     P.mz]
    have hG:(3/4:J)*((d:J)/n)*#X*#l<=AJ G X l:=by have h1:=hL X l hX ((AS EE m.le).trans aa) ((AS EE m.le).trans a9);nlinarith only[h1,show min s (p/4)<=1/4*((d:J)/n) by linarith [ED (u:=s) (v:=p/4),(Zr m).2 hD],Ye (Ba #X) (Ba #l)]
    have hs : (AJ G X l:J)/t<=∑ q∈E,P.expect λ w=>if (M w j).Adj q.1 q.2 then (1:J) else 0:=by
     rw[show (AJ G X l:J)/t=#E*(1/t) by unfold AJ Ab;ring]
     refine EQ λ q hq=>?_;have⟨hP,ar⟩:=Y.1 hq;have⟨hx,hy⟩:=Ym.1 hP;have a2:g q.1 j≠g q.2 j:=by rw[(Y.1 (a8 hx)).2,(Y.1 (a7 hy)).2];simp
     rw[EY,hp ar j,if_pos a2];exact Wq (by norm_num) (Ev (Zv.2 ⟨j,a5 _ _ ▸ Y.2 ⟨AV j,a2⟩⟩)) (Dh ((Yv _).trans_eq Fk))
    linarith [(GJ hG a1.le).trans hs,show (3/4:J)*((d:J)/n)*#X*#l/t=3/(4*t)*((d:J)/n)*#X*#l by ring]
   let c (i:Fin mC):J:=if ∃ x∈X,∃ y∈l,({x,y} : A6 n)=(o.symm i).1 then 1 else 0
   have hd:=EW (f:=f) (c:=c) λ i w1 w2 heq=>by
    dsimp only[c,f,AJ,Ab];by_cases a6 : ∃ x∈X,∃ y∈l,({x,y} : A6 n)=(o.symm i).1
    .
     rw[if_pos a6];have⟨x0,ak,y0,aj,ae⟩:=a6;refine (Dh ((AP (t:=insert (x0,y0) _) λ q hq=>?_).trans (J8 _ _))).trans_eq (by push_cast;rfl)
     simp only[Y,Ym] at hq;have⟨⟨hx,hy⟩,r,h1⟩:=hq
     by_cases hk : o ⟨{q.1,q.2},r⟩=i
     .
      have he:({q.1,q.2}:A6 n)={x0,y0}:=by rw[ae,<- hk,E9]
      rw[show q=(x0,y0) from Qo
       ((Zd.1 (he ▸ JQ:q.1∈({x0,y0}:A6 n))).elim id λ h=>Zc (Z2.1 h ▸ aj) (Za.1 hX hx))
       ((Zd.1 (he ▸ I6 JP:q.2∈({x0,y0}:A6 n))).elim (λ h=>Zc hy (Za.1 hX (h ▸ ak))) Z2.1)]
      exact JQ
     . exact I6 (by simp only[Y,Ym];exact⟨⟨hx,hy⟩,r,(heq _ hk).symm ▸ h1⟩)
    . rw[if_neg a6,add_zero];refine Bf λ q hq=>?_;simp only[Y,Ym] at hq ⊢;have⟨⟨hx,hy⟩,r,h1⟩:=hq;exact⟨⟨hx,hy⟩,r,(heq (o ⟨{q.1,q.2},r⟩) λ h=>a6 ⟨q.1,hx,q.2,hy,by rw[<- h,E9]⟩).symm ▸ h1⟩
   have hS:∑ i,c i^2<=(#X:J)*#l:=(Gt hi (T:=(X ×ˢ l).image λ q=>({q.1,q.2}:A6 n)) λ i ⟨x,hx,y,hy,hxy⟩=>
    Z9.2 ⟨(x,y),Ym.2 ⟨hx,hy⟩,hxy⟩).trans (by exact_mod_cast Yt.trans_eq (Yx X l))
   have a4:=Wv (Ya (by positivity) aa) (Ya (by positivity) a9)
   refine (P.mu λ w h=>by linarith [h.2.2.2.2,show (d:J)/(2*t*n)*#X*#l=3/(4*t)*((d:J)/n)*#X*#l-1/(4*t)*((d:J)/n)*#X*#l by ring]).trans
    ((CD Pi f c (λ _=>JR) hd (t:=1/(4*t)*((d:J)/n)*#X*#l)
     (by rw[W8];exact Wv (by have : (0:J) < d:=Ya (by positivity) hD;positivity) a4) (S:=(#X:J)*#l) a4 hS).trans (Wp.2 ?_))
   rw[show -2*(1/(4*t)*((d:J)/n)*#X*#l)^2/((#X:J)*#l)=-(((d:J)/n)^2/(8*t^2)*(#X*#l)) by field_simp [a4.ne',a1.ne'];ring]
   linarith [H4 (GJ (pow_le_pow_left₀ am.le ((Zr m).2 hD) 2) (show (0:J)<=8*t^2 by positivity)) (H4 aa a9 (by positivity) (Ba _)) (by positivity) (by positivity),show p^2/(8*t^2)*(s*n*(s*n))=p^2*s^2/(8*t^2)*n^2 by ring]
  . exact (P.mu (E₂:=λ _=>False) λ _ h=>Zc ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩ hc).trans (by simp[Az.prob];positivity)
 have ag:P.prob (λ w=>∃ q∈(I:O (Fin t × Fin n)),BD q w) < 1/2:=by
  refine (P.nc _ _).trans_lt ((CI λ q _=>av q).trans_lt ?_);rw[show (#(I:O (Fin t × Fin n)):J)*(2*Z6 (-2*z^2*n))=(2*t*n)*Z6 (-(2*z^2*n)) by simp;ring]
  exact Fx (by positivity) (by positivity) (by nlinarith only[mul_lt_mul_of_pos_right (show 100*(t:J) < z^4*n by linarith) m,a1,m,show (1/2:J)*(2*z^2*n)^2=2*(z^4*n)*n by ring])
 have af:P.prob (λ w=>∃ q∈(I:O (Fin t × A6 n × A6 n)),BP q w) < 1/2:=by
  refine (P.nc _ _).trans_lt ((CI λ q _=>au q).trans_lt ?_)
  have al:(4:J)^n*Z6 (-(p^2*s^2/(8*t^2))*n^2)<=Z6 (-(10*n)):=by
   refine (AS (DN n) (exp_nonneg _)).trans ?_;rw[<- W5];refine Wp.2 ?_;have h1:(100:J)<=p^2*s^2/(8*t^2)*n:=by rw[div_mul_eq_mul_div,Zr (by positivity)];nlinarith only[ap,Yl a1]
   nlinarith only[AS h1 m.le,m]
  refine (show (#(I:O (Fin t × A6 n × A6 n)):J)*Z6 (-(p^2*s^2/(8*t^2))*n^2)<=t*Z6 (-(10*n)) by rw[show (#(I:O (Fin t × A6 n × A6 n)):J)=t*(4:J)^n by simp[<- mul_pow],W8];exact Ar al a1.le).trans_lt ?_
  exact Fx (by positivity) (by positivity) (by nlinarith only[aq,pow_le_one₀ ao.le an (n:=4),m,a1,show (1:J)<=n by have:=CT.trans hn;exact_mod_cast (by omega : 1<=n)])
 have⟨w,hw⟩:=P.exists_not_of_prob_lt_one ((I3 P _ _).trans_lt ((add_lt_add ag af).trans_eq (by norm_num)))
 push Not at hw;exact⟨M w,ab w,ad w,aw w,λ j v=>not_lt.1 (hw.1 (j,v) (AV _)),λ j X a8 l a7 hX hY=>not_lt.1 λ hlt=>hw.2 (j,X,l) (AV _) ⟨a8,a7,hX,hY,hlt⟩⟩
lemma ID{n:ℕ}(B:Ah n)(A c:A6 n)(w:F A c)(i:A∪c=I)(hc:#A=#c)(p:GN B A c)
  {r:ℕ} {Dl dsp cd:J} (hD:0<=Dl) (a0:0 < cd) (y:dsp<=cd*Dl)
  (k:∀ v,(r:J)+Dl<=Ak B v) (z:∀ v,(Ak B v:J)<=r+Dl+dsp)
  (f:∀ X⊆A,∀ y9⊆c,Dl<=#X->Dl<=#y9->cd*#X*#y9<=AJ B X y9) :
  ∃ H:Ah n,H<=B/\∀ v,Ak H v=r:=by
 have⟨m,l⟩:=Ew w p
 have⟨H,a1,a2,a4,a3⟩:=Ed B A c w hc r λ X hXA y9 hYB=>by
  by_cases d : #A<=#X+#y9
  . have:=W7 r d;rw[Qr] at this;omega
  push Not at d;have o:=Fz hXA;have a6:=Fz hYB
  have j {U V W:A6 n} (hN:∀ u∈U,Aa B u⊆V) (hW:(#W:J)<=Dl):r*#U<=∑ u∈U,#(Aa B u∩(V\W)):=by
   rw[show r*#U=∑ _∈U,r by simp[Y8]]
   refine Zl λ u i=>?_;rw[show Aa B u∩(V\W)=Aa B u\W by ext x;simp only[Z4,Y0];exact⟨λ h=>⟨h.1,h.2.2⟩,λ h=>⟨h.1,hN u i h.1,h.2⟩⟩]
   have:=Y1 (Aa B u) W;have:=AP (BY (s₁:=Aa B u) (s₂:=W));exact EX (by linarith [k u,show (Ak B u:J)<=#(Aa B u\W)+#W by rw[BV];exact_mod_cast (by omega : #(Aa B u)<=#(Aa B u\W)+#W)])
  by_cases g : (#y9:J)<=Dl
  . have:=j (U:=A\X) (V:=c) (W:=y9) (λ a ha=>m a (Y0.1 ha).1) g;rw[<- Fy] at this;nlinarith only[this,o]
  by_cases e : (#X:J)<=Dl
  . have:=j (U:=c\y9) (V:=A) (W:=X) (λ b hb=>l b (Y0.1 hb).1) e;rw[<- KE] at this;nlinarith only[this,a6,hc]
  push Not at g e
  have hsp' {U V W:A6 n} (hN:∀ u∈U,Aa B u⊆V):∑ u∈U,Ak B u=∑ u∈U,#(Aa B u∩(V\W))+∑ u∈U,#(Aa B u∩W):=by rw[<- Yg];exact CA λ u i=>by rw[<- G7 (disjoint_sdiff_self_left.mono BY BY),BV];congr 1;ext x;simp only[Y9,Z4,Y0];have:=@hN u i x;tauto
  have a7:=hsp' (U:=A\X) (V:=c) (W:=y9) λ a ha=>m a (Y0.1 ha).1;have a5:=hsp' (U:=y9) (V:=A) (W:=X) λ b hb=>l b (hYB hb);rw[<- Fy,<- Fy] at a7;rw[<- KE,<- KE] at a5;have t:(#(A\X):J)+#X=#A:=by exact_mod_cast o
  exact EX (by
   push_cast
   nlinarith only[show (AJ B (A\X) (c\y9):J)+∑ b∈y9,(Ak B b:J)=(∑ a∈A\X,(Ak B a:J))+AJ B X y9 by exact_mod_cast (by omega : AJ B (A\X) (c\y9)+∑ b∈y9,Ak B b=(∑ a∈A\X,Ak B a)+AJ B X y9),EQ (A:=A\X) λ a _=>k a,CI (A:=y9) λ b _=>z b,f X hXA y9 hYB e.le g.le,t,Ye hD (by linarith [show (#X:J)+#y9 < #A by exact_mod_cast d] : (0:J)<=#(A\X)-#y9),AS (y.trans (Ar e.le a0.le)) (Ba #y9)])
 have⟨s,q⟩:=Ew w a2
 exact⟨H,a1,λ v=>(Y9.1 (i.symm ▸ AV v)).elim
  (λ hA=>by rw[BV,<- inter_eq_left.2 (s v hA)];exact a4 v hA)
  (λ hB=>by rw[BV,<- inter_eq_left.2 (q v hB)];exact a3 v hB)⟩
set_option maxHeartbeats 800000 in
lemma GI{n r:ℕ}(H:Ah n)(a0:∀ v,Ak H v<=r)(a9:100000*(n:J) < (r:J)^2)(M:Cc n)(hM:Aq M)(ag:∀ e∈M,#e=2) :∃ p:Fin 4->Cc n,(∀ s,p s⊆M)/\(∀ s1 s2,s1≠s2->F (p s1) (p s2))/\(∀ e∈M,∃ s,e∈p s)/\∀ s u,(#(Aa H u∩Ai (p s)):J)<=3/8*r:=by
 have aa:(0:J) < r:=(by by_contra h;nlinarith only[h,a9,Ba r,Ba n]);let m:=#M;let j:M ≃ Fin m:=M.equivFin;let Pi (_:Fin m):=Gj (Fin 4);let P:=AA Pi
 let k (w:Fin m->Fin 4) s:=M.filter λ e=>∃ h:e∈M,w (j ⟨e,h⟩)=s;let o (q:Fin n × Fin 4) w:=(3/8:J)*r < #(Aa H q.1∩Ai (k w q.2))
 have hq (q:Fin n × Fin 4):P.prob (o q)<=Z6 (-(r:J)/64):=by
  rcases q with ⟨u,s⟩;let f a w:J:=#(Aa H u∩Ai (k w a))
  have ah:P.expect (f s)<=r/4:=by
   have hs a:P.expect (f a)=P.expect (f s):=by
    refine (sum_bij (λ w _ i=>w i+(a-s)) (λ _ _=>AV _) (λ _ _ _ _ h=>funext λ i=>add_right_cancel (congrFun h i))
     (λ w _=>⟨λ i=>w i-(a-s),AV _,funext λ i=>sub_add_cancel _ _⟩) λ w _=>?_).symm
    congr 1;dsimp [f];congr 4;ext e;simp only[k,Y];exact and_congr_right λ h=>⟨λ⟨_,d⟩=>⟨h,by rw[d];abel⟩,λ⟨_,d⟩=>⟨h,add_right_cancel (b:=a-s) (by rw[d];abel)⟩⟩
   have h4:=(P.mz I f).symm.trans_le ((P.na λ w=>by
    dsimp [f];rw[<- Yy,<- FN λ a1 _ a2 _ hne=>Za.2 λ v h1 x=>by
     obtain⟨e1,ae,a7⟩:=Zk.1 (Z4.1 h1).2;obtain⟨e2,ad,a6⟩:=Zk.1 (Z4.1 x).2;obtain⟨ac,_,z⟩:=Y.1 ae;obtain⟨ab,_,a8⟩:=Y.1 ad
     exact hne (z.symm.trans ((show e1=e2 from by_contra λ h=>Za.1 (hM e1 ac e2 ab h) a7 a6) ▸ a8))]
    exact Dh ((AP (Ww.2 λ _ _=>CW)).trans (a0 u))).trans_eq (P.mv _))
   rw[CA λ a _=>hs a,Fi,Fk,Qz] at h4;linarith
  let c (i:Fin m):J:=#((j.symm i).1∩Aa H u)
  have hd:=EW (f:=f s) (c:=c) λ i w1 w2 heq=>(Bf λ v hv=>by
   obtain⟨y,a5⟩:=Z4.1 hv;obtain⟨e,d,a4⟩:=Zk.1 a5;obtain⟨l,_,a3⟩:=Y.1 d
   by_cases hj : j ⟨e,l⟩=i
   . exact I5 (Z4.2 ⟨by rwa[<- hj,E9],y⟩)
   . exact Fj (Z4.2 ⟨y,Zk.2 ⟨e,Y.2 ⟨l,l,(heq _ hj).symm ▸ a3⟩,a4⟩⟩)).trans (Do _ _)
  have af:∑ i,c i^2<=2*r:=by
   have z:∑ i,c i<=r:=by
    dsimp [c];rw[<- Yy,<- FN λ i1 _ i2 _ hne=>
     (hM _ (j.symm i1).2 _ (j.symm i2).2 λ h=>hne (j.symm.injective (Jb h))).mono CW CW]
    exact Dh ((AP (Ww.2 λ _ _=>BY)).trans (a0 u))
   refine (Zl (g:=λ i=>2*c i) λ i _=>?_).trans (by rw[<- Yz];linarith)
   have x:c i<=2:=(by dsimp [c];exact_mod_cast (AP CW).trans_eq (ag _ (j.symm i).2));nlinarith only[x,Ba #((j.symm i).1∩Aa H u)]
  exact (P.mu λ w h=>by dsimp [o] at h;linarith).trans
   ((EH Pi (f s) c (λ _=>Ba _) hd (t:=r/8) (by positivity) (S:=2*r) (by positivity) af).trans_eq (by congr 1;field_simp [aa.ne'];ring))
 obtain⟨w,hw⟩:=P.exists_not_of_sum_prob_lt_one (I:O (Fin n × Fin 4)) o (by
  refine (CI λ q _=>hq q).trans_lt ?_;rw[show (#(I:O (Fin n × Fin 4)):J)*Z6 (-(r:J)/64)=(4*n)*Z6 (-((r:J)/64)) by simp;ring]
  exact Fx (by positivity) (by positivity) (by rw[show 1*((r:J)/64)^2=(r:J)^2/4096 by ring,lt_div_iff₀ (by norm_num)];linarith))
 exact⟨k w,λ _=>Zh _ M,λ _ _ hne=>Za.2 λ _ h1 x=>hne ((Y.1 h1).2.2.symm.trans (Y.1 x).2.2),λ e d=>⟨w (j ⟨e,d⟩),Y.2 ⟨d,d,rfl⟩⟩,λ s u=>not_lt.1 (hw (u,s) (AV _))⟩
set_option maxHeartbeats 1200000 in
lemma IF{n r k:ℕ}(A Bs:A6 n)(hd:F A Bs)(hu:A∪Bs=I)(hc:#A=#Bs)(B H G':Ah n)(ai:H<=B)(av:GN B A Bs)(a9:∀ v,Ak H v=r)(a4:∀ v,Ak G' v=k)(ad:∀ u v,¬(H.Adj u v/\G'.Adj u v))
  {cd Dl:J} (bm:0 < cd) (bh:∀ v,(Ak B v:J)<=r+2*Dl)
  (bi:∀ X⊆A,∀ y9⊆Bs,Dl<=#X->Dl<=#y9->cd*#X*#y9<=AJ B X y9)
  (b6:100000*(n:J) < (r:J)^2) (au:Dl<=r/2)
  (bl:8*((k:J)+1)<=r/8) (ay:2*Dl+8*((k:J)+1) < cd*(r/2)) :
  ∃ M:Fin (r+k)->Cc n,En (H ⊔ G') M:=by
 let R':=H ⊔ G';let m (S:A6 n):Ah n:={ Adj u v:=G'.Adj u v/\u∈S/\v∈S,symm:=⟨λ _ _ ⟨h,a,b⟩=>⟨h.symm,b,a⟩⟩,loopless:=⟨λ u ⟨h,_⟩=>G'.loopless.irrefl u h⟩ }
 have ak {S T:A6 n} (d:F S T) (u:S∪T=I):2*#(Bc (m S))+AJ G' S T=#S*k:=by rw[<- IC,Fy,<- sum_subset (Y6 S) λ v _ hv=>by rw[BV,Jf,Zx];exact λ w hw=>hv (Ad.1 hw).2.1,CA λ s y=>show Ak (m S) s=#(Aa G' s∩S) by rw[BV];congr 1;ext w;simp only[Z4,Ad,m];exact⟨λ h=>⟨h.1,h.2.2⟩,λ h=>⟨h.1,y,h.2⟩⟩,<- Yg,CA λ s _=>show #(Aa G' s∩S)+#(Aa G' s∩T)=k by rw[<- G7 (d.mono BY BY),<- inter_union_distrib_left,u,Q4];exact a4 s,Ys,smul_eq_mul]
 have b9:#(Bc (m A))=#(Bc (m Bs)):=by have h1:=ak hd hu;have h2:=ak hd.symm (by rw[union_comm,hu]);rw[KF] at h2;rw[hc] at h1;omega
 have al (S:A6 n):∃ L:List (Cc n),L.length=4*(k+1)/\L.Pairwise F/\(∀ M∈L,F0 (m S) M/\∀ u,(#(Aa H u∩Ai M):J)<=3/8*r)/\(∀ e,e∈Bc (m S)<->∃ M∈L,e∈M)/\(L.map Finset.card).sum=#(Bc (m S)):=by
  let E:=Bc (m S);have⟨φ,b4⟩:=CX (m S) λ v=>(AP λ w hw=>Ad.2 ((Ad (G:=m S)).1 hw).1).trans_eq (a4 v)
  have ao (c:Fin (k+1)):Aq (E.filter (φ ·=c)):=λ e1 h1 e2 h2 hne=>
    Za.2 λ v hv1 hv2=>b4 e1 (Y.1 h1).1 e2 (Y.1 h2).1 hne ⟨v,Z4.2 ⟨hv1,hv2⟩⟩ ((Y.1 h1).2.trans (Y.1 h2).2.symm)
  choose ps hps hpd hpc hpdeg using λ c=>GI H (λ v=>(a9 v).le) b6 _ (ao c)
    λ e x=>by obtain⟨a,b,rfl,o⟩:=E8.1 (Y.1 x).1;exact I8 o.ne
  let il:=(I:O (Fin (k+1) × Fin 4)).toList
  have a1:∀ p1 p2:Fin (k+1) × Fin 4,p1≠p2->F (ps p1.1 p1.2) (ps p2.1 p2.2):=λ⟨c1,s1⟩ ⟨c2,s2⟩ hne=>by
    by_cases h : c1=c2
    . subst h;exact hpd c1 s1 s2 λ y=>hne (by rw[y])
    . exact Za.2 λ e h1 h2=>h ((Y.1 (hps c1 s1 h1)).2.symm.trans (Y.1 (hps c2 s2 h2)).2)
  refine⟨il.map λ p=>ps p.1 p.2,by simp[il,Y8],by rw[List.pairwise_map];exact (nodup_toList _).imp λ h=>a1 _ _ h,λ M hM=>by obtain⟨⟨c,s⟩,_,rfl⟩:=List.mem_map.1 hM;exact⟨⟨DS (hps c s) (ao c),λ e x=>E8.1 (Y.1 (hps c s x)).1⟩,hpdeg c s⟩,λ e=>⟨λ x=>let ⟨s,y⟩:=hpc (φ e) e (Y.2 ⟨x,rfl⟩);⟨ps (φ e) s,List.mem_map.2 ⟨(φ e,s),mem_toList.2 (AV _),rfl⟩,y⟩,λ⟨_,hM,heM⟩=>by obtain⟨⟨c,s⟩,_,rfl⟩:=List.mem_map.1 hM;exact (Y.1 (hps c s heM)).1⟩,
    by
      rw[List.map_map,<- List.sum_toFinset _ (nodup_toList _),show il.toFinset=I by ext;simp[il]]
      change ∑ p:Fin (k+1) × Fin 4,#(ps p.1 p.2)=#E;rw[<- FN λ p1 _ p2 _ hne=>a1 p1 p2 hne];congr 1;ext e;simp only[Zk,AV,Yc]
      exact⟨λ⟨⟨c,s⟩,x⟩=>(Y.1 (hps c s x)).1,λ x=>let ⟨s,y⟩:=hpc (φ e) e (Y.2 ⟨x,rfl⟩);⟨(φ e,s),y⟩⟩⟩
 have⟨LA,lA,pA,oA,cA,sA⟩:=al A;have⟨LB,lB,pB,oB,cB,sB⟩:=al Bs;have⟨P,bq,be,bg,bf,dA,dB⟩:=EL (LA.length+LB.length) LA LB le_rfl (by rw[sA,sB,b9])
 have⟨p1,c1⟩:=dA pA;have⟨p2,c2⟩:=dB pB;let p:=P.length;have b7 : p<=8*(k+1):=(by dsimp [p];omega);have bj:p<=r:=EX (by linarith [show (p:J)<=8*((k:J)+1) by exact_mod_cast b7])
 have ac {S M} {L:List (Cc n)} (hLo:∀ X∈L,F0 (m S) X/\∀ u,(#(Aa H u∩Ai X):J)<=3/8*r) (hM:∃ X∈L,M⊆X) :F0 (m S) M/\∀ u,(#(Aa H u∩Ai M):J)<=3/8*r:=by have⟨X,hX,y⟩:=hM;exact⟨⟨DS y (hLo X hX).1.1,λ e x=>(hLo X hX).1.2 e (y x)⟩,λ u=>(Bf (inter_subset_inter Subset.rfl (biUnion_subset_biUnion_of_subset_left _ y))).trans ((hLo X hX).2 u)⟩
 have qA (i:Fin p):=ac oA (bg _ (List.getElem_mem i.isLt));have qB (i:Fin p):=ac oB (bf _ (List.getElem_mem i.isLt))
 have a6 {S:A6 n} {M} (hM:F0 (m S) M):Ai M⊆S/\#(Ai M)=2*#M:=⟨λ v hv=>by have⟨e,x,b5⟩:=Zk.1 hv;obtain⟨a,b,rfl,o⟩:=hM.2 e x;exact (Zd.1 b5).elim (· ▸ o.2.1) (λ z=>Z2.1 z ▸ o.2.2),
   by rw[AZ hM.1,CA λ e x=>show #e=2 by obtain⟨a,b,rfl,o⟩:=hM.2 e x;exact I8 o.ne,Ys,smul_eq_mul,Y8]⟩
 have⟨nA,nB⟩:=Ew hd λ u v h=>av u v (ai h)
 have ax:∀(l:ℕ) (hl:l<=p),∃ C:Fin l->Cc n,(∀ i,F0 H (C i))/\(∀ i j,i≠j->F (C i) (C j))/\∀ i,Ai (C i)=(A\Ai (P[i.val]'(Ya i.isLt hl)).1)∪(Bs\Ai (P[i.val]'(Ya i.isLt hl)).2):=by
  intro l;induction l with
  | zero=>intro _;exact⟨X2,λ i=>i.elim0,λ i=>i.elim0,λ i=>i.elim0⟩
  | succ l ih=>
    intro b8;have⟨C,hC,aj,ab⟩:=ih (by omega)
    let i0:Fin p:=⟨l,by omega⟩;let Hc:=Em H C;let A':=A\Ai P[l].1;let B':=Bs\Ai P[l].2
    have⟨a8,bo⟩:=a6 (qA i0).1;have⟨a7,bn⟩:=a6 (qB i0).1;have b2:#A'=#B':=(by have:=Fz a8;have:=Fz a7;have:=be _ (List.getElem_mem i0.isLt);dsimp [A',B',i0] at *;omega);have ae:F A' B':=hd.mono AG AG
    have aq v:#(Aa H v\Aa Hc v)<=l:=by rw[I7 hC];exact W6.trans ((Zl λ i _=>AI (hC i).1 v).trans (by simp))
    have an {V W:A6 n} {v} (hNV:Aa H v⊆V) (hW:(#(Aa H v∩W):J)<=3/8*r):(r:J)/2<=#(Aa Hc v∩(V\W)):=by
     have h3:=L3 (s:=Aa H v) (u:=Aa Hc v∩(V\W)) (v:=Aa H v\Aa Hc v) (w:=Aa H v∩W) λ w hw=>by have:=@hNV w hw;simp only[Y9,Z4,Y0];tauto
     linarith [show (#(Aa H v):J)=r by exact_mod_cast a9 v,show (#(Aa H v\Aa Hc v):J)<=8*((k:J)+1) by exact_mod_cast (aq v).trans (by omega : l<=8*(k+1))]
    have hH:∀ S⊆A',#S<=#(B'.filter λ b=>∃ a∈S,Hc.Adj a b):=λ S hSA'=>by
     let NB:=B'.filter λ b=>∃ a∈S,Hc.Adj a b;change #S<=#NB
     by_cases ap : S=∅
     . simp[ap]
     by_cases a0 : (#S:J)<=r/2
     . have⟨a,a5⟩:=W0.2 ap;exact EX (a0.trans ((an (nA a (Y0.1 (hSA' a5)).1) ((qB i0).2 a)).trans (Bf (B:=NB) λ b z=>Y.2 ⟨(Z4.1 z).2,a,a5,Ad.1 (Z4.1 z).1⟩)))
     push Not at a0;by_contra ag;push Not at ag;let T:=B'\NB;have bp:#T+#NB=#B':=Fz (Zh _ B');have br:=Fz hSA'
     by_cases a3 : (#T:J)<=r/2
     .
       have⟨b,ah⟩:=Zv.1 (show 0 < #T by have:=AP hSA';omega)
       have h1:=(an (nB b (Y0.1 (Y0.1 ah).1).1) ((qA i0).2 b)).trans (Bf (B:=A'\S) λ a o=>
        Y0.2 ⟨(Z4.1 o).2,λ a5=>(Y0.1 ah).2 (Y.2 ⟨(Y0.1 ah).1,a,a5,(Ad.1 (Z4.1 o).1).symm⟩)⟩)
       linarith [show (#(A'\S):J) < #T by exact_mod_cast (show #(A'\S) < #T by omega)]
     push Not at a3
     have az:(AJ B S T:J)-AJ Hc S T<=#S*(2*Dl+l):=by
       rw[Fy,Fy,Yy,Yy,<- Jo];refine CI λ a _=>?_;have h3:=L3 (s:=Aa B a∩T) (u:=Aa Hc a∩T) (v:=Aa B a\Aa H a) (w:=Aa H a\Aa Hc a) λ b z=>by simp only[Z4,Y9,Y0] at z ⊢;tauto
       linarith [B0 (show Aa H a⊆Aa B a from λ w hw=>Ad.2 (ai (Ad.1 hw))),show (#(Aa H a):J)=r by exact_mod_cast a9 a,show (#(Aa B a):J)<=r+2*Dl from bh a,Dh (aq a)]
     have ba:(0:J) < AJ Hc S T:=by nlinarith only[bi S (hSA'.trans AG) T (AG.trans AG) (au.trans a0.le) (au.trans a3.le),az,Ar a3.le (show (0:J)<=cd*#S by positivity),ay,show (l:J)<=8*((k:J)+1) by exact_mod_cast (show l<=8*(k+1) by omega),Q6 (by positivity) a0]
     have⟨⟨a,b⟩,hab⟩:=Zv.1 (show 0 < AJ Hc S T by exact_mod_cast ba)
     simp only[Y,Ym] at hab;exact (Y0.1 hab.1.2).2 (Y.2 ⟨(Y0.1 hab.1.2).1,a,hab.1.1,hab.2⟩)
    have⟨Cn,a2,_,_,b0,b1⟩:=AF Hc A' B' ae λ S hS=>by convert hH S hS
    refine⟨λ i=>if hi : i.val < l then C ⟨i.val,hi⟩ else Cn,λ i=>by
       dsimp only;split_ifs with hi
       . exact hC _
       . exact⟨a2.1,λ e x=>let ⟨a,b,e',o⟩:=a2.2 e x;⟨a,b,e',o.1⟩⟩,
     λ i j hne=>by
       dsimp only;split_ifs with hi hj hj
       . exact aj _ _ λ h=>hne (Ja (Fin.mk.inj h))
       . exact Za.2 λ e h1 h2=>by obtain⟨_,_,rfl,o⟩:=a2.2 e h2;exact o.2 _ h1
       . exact Za.2 λ e h1 h2=>by obtain⟨_,_,rfl,o⟩:=a2.2 e h1;exact o.2 _ h2
       . exact Zc (Ja (by omega)) hne,
     λ i=>by
       dsimp only;split_ifs with hi
       . exact ab _
       . rw[show P[i.val]'(Ya i.isLt b8)=P[l]'(by omega) by congr 1;omega];exact CV ae b2 a2 b0 b1⟩
 have⟨C,hC,aj,ab⟩:=ax p le_rfl;let Ma (i:Fin p):=P[i.val].1∪P[i.val].2∪C i
 have hO (i:Fin p):F0 R' (Ma i)/\Ai (Ma i)=I:=by
  have a8:=(a6 (qA i).1).1;have a7:=(a6 (qB i).1).1
  have am {M1 M2:Cc n} (h1:Aq M1) (h2:Aq M2) (d:F (Ai M1) (Ai M2)):Aq (M1∪M2):=λ e1 he1 e2 he2 hne=>by
    have y {M:Cc n} {e} (h:e∈M):e⊆Ai M:=subset_biUnion_of_mem id h;rcases Y9.1 he1 with h | h <;> rcases Y9.1 he2 with g | g
    exacts [h1 _ h _ g hne,d.mono (y h) (y g),d.symm.mono (y h) (y g),h2 _ h _ g hne]
  refine⟨⟨am (am (qA i).1.1 (qB i).1.1 (hd.mono a8 a7)) (hC i).1 (by
     rw[JT,disjoint_union_left,ab i,disjoint_union_right,disjoint_union_right]
     exact⟨⟨disjoint_sdiff_self_right,hd.mono a8 AG⟩,⟨hd.symm.mono a7 AG,disjoint_sdiff_self_right⟩⟩),
    λ e x=>(Y9.1 x).elim (λ h12=>(Y9.1 h12).elim
     (λ o=>let ⟨u,v,e',h⟩:=(qA i).1.2 e o;⟨u,v,e',Or.inr h.1⟩)
     (λ z=>let ⟨u,v,e',h⟩:=(qB i).1.2 e z;⟨u,v,e',Or.inr h.1⟩))
     (λ hc'=>let ⟨u,v,e',h⟩:=(hC i).2 e hc';⟨u,v,e',Or.inl h⟩)⟩,
    by dsimp [Ma];rw[JT,JT,ab i];ext v;simp only[Y9,Y0,AV,iff_true];have:=Y9.1 (hu.symm ▸ AV v);tauto⟩
 have hD (i j:Fin p) (hne:i≠j):F (Ma i) (Ma j):=by
  have a1 {f:Cc n × Cc n->Cc n} (h:(P.map f).Pairwise F):F (f P[i.val]) (f P[j.val]):=by
    have h1:=List.pairwise_iff_getElem.1 h;rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with ag | hgt
    . have:=h1 i.val j.val (by simp[p]) (by simp[p]) ag;rwa[List.getElem_map,List.getElem_map] at this
    . have:=h1 j.val i.val (by simp[p]) (by simp[p]) hgt;rw[List.getElem_map,List.getElem_map] at this;exact this.symm
  refine Za.2 λ e h1 h2=>?_
  have ar {t1 t2:Fin p} (h1':e∈P[t1.val].1∪P[t1.val].2) (hCt:e∈C t2):False:=by
    obtain⟨a,b,rfl,aa⟩:∃ a b,e={a,b}/\G'.Adj a b:=(Y9.1 h1').elim
     (λ h=>let ⟨a,b,e',o⟩:=(qA t1).1.2 _ h;⟨a,b,e',o.1⟩)
     (λ h=>let ⟨a,b,e',o⟩:=(qB t1).1.2 _ h;⟨a,b,e',o.1⟩)
    have⟨_,_,af,z⟩:=(hC t2).2 _ hCt;exact ad a b ⟨Bz.1 (af ▸ Bz.2 z),aa⟩
  have aw {t1 t2:Fin p} (h1':e∈P[t1.val].1) (h2':e∈P[t2.val].2):False:=by obtain⟨a,b,rfl,o⟩:=(qA t1).1.2 _ h1';have⟨_,_,af,z⟩:=(qB t2).1.2 _ h2';exact Za.1 hd o.2.1 ((Bz (G:=m Bs)).1 (af ▸ Bz.2 z)).2.1
  rcases Y9.1 h1 with h1 | h1 <;> rcases Y9.1 h2 with h2 | h2
  .
    rcases Y9.1 h1 with h1 | h1 <;> rcases Y9.1 h2 with h2 | h2
    exacts [Za.1 (a1 p1) h1 h2,aw h1 h2,aw h2 h1,Za.1 (a1 p2) h1 h2]
  . exact ar h1 h2
  . exact ar h2 h1
  . exact Za.1 (aj i j hne) h1 h2
 let Rr:=Em R' Ma
 have hB':GN Rr A Bs:=λ u v ⟨hR,hn⟩=>
  hR.elim (λ hH=>av u v (ai hH)) λ aa=>by
    rcases Y9.1 (hu.symm ▸ AV u) with hu' | hu' <;> rcases Y9.1 (hu.symm ▸ AV v) with hv' | hv'
    . have⟨q,hq,hm⟩:=(c1 _).2 ((cA _).1 (Bz.2 ⟨aa,hu',hv'⟩));obtain⟨i,hi,rfl⟩:=List.mem_iff_getElem.1 hq;exact Zc (Fj (Fj hm)) (hn ⟨i,hi⟩)
    . exact Or.inl ⟨hu',hv'⟩
    . exact Or.inr ⟨hu',hv'⟩
    . have⟨q,hq,hm⟩:=(c2 _).2 ((cB _).1 (Bz.2 ⟨aa,hu',hv'⟩));obtain⟨i,hi,rfl⟩:=List.mem_iff_getElem.1 hq;exact Zc (Fj (I5 hm)) (hn ⟨i,hi⟩)
 have hR' v:Ak Rr v=r+k-p:=by
  have bb:Ak R' v=r+k:=by
    rw[BV,show Aa R' v=Aa H v∪Aa G' v by ext w;simp[Ad,R'],G7 (Za.2 λ w h1 h2=>ad v w ⟨Ad.1 h1,Ad.1 h2⟩)]
    exact congrArg₂ (·+·) (a9 v) (a4 v)
  have bk:#(Aa R' v\Aa Rr v)=p:=by rw[I7 λ i=>(hO i).1,FN (t:=λ i=>Aa (H5 (Ma i)) v) λ i1 _ i2 _ hne=>Za.2 λ w h1 h2=>Za.1 (hD i1 i2 hne) (Ad.1 h1).2 (Ad.1 h2).2];exact (CA λ i _=>by simpa[BV,(hO i).2] using BM (hO i).1 v).trans (by simp)
  have:=Fz (show Aa Rr v⊆Aa R' v from λ w hw=>Ad.2 (Ad.1 hw).1);rw[BV] at bb ⊢;omega
 have⟨bd,bc⟩:=Ew hd hB';have⟨Mb,mO,b3,mC⟩:=Ct A Bs hd hc (r+k-p) Rr hB'
  (λ a o=>by rw[inter_eq_left.2 (bd a o)];exact hR' a) (λ b z=>by rw[inter_eq_left.2 (bc b z)];exact hR' b)
 exact Gk (by omega) Ma (λ i=>(hO i).1) hD Mb ⟨λ j=>(mO j).1,b3,λ e x=>by obtain⟨u,v,rfl,o⟩:=E8.1 x;exact let ⟨j,hj⟩:=(mC u v).1 o;⟨j,hj.2⟩⟩
set_option maxHeartbeats 1200000 in
lemma IE{p:J}(x:0 < p)(a3:p<=1) :∃(z:J) (_:0 < z) (ao:ℕ),∀(n d:ℕ),ao<=n->Even n->Even d->p*n<=d->d < n ->∀ G:Ah n,(∀ v,Ak G v=d)->Gm G ((d:J)/n) z->∃ M:Fin d->Cc n,En G M:=by
 have⟨t,aq,he,hb⟩:∃ t:ℕ,24<=t/\Even t/\(10^9:J)*(t:J)^2/p^2<=(2:J)^t:=by
  let s:=max 12 ⌈(10^9:J)/p^2⌉₊
  have b9 k (hk:12<=k):4*k^3<=4^k:=by
   induction k,hk using Nat.le_induction with
   | base=>norm_num
   | succ k h ih=>have:=Nat.mul_le_mul h h;rw[pow_succ' 4];exact (W7 4 (by nlinarith only[h,this] : (k+1)^3<=4*k^3)).trans (W7 4 ih)
  refine⟨2*s,by dsimp [s];omega,⟨s,by omega⟩,?_⟩
  have bh:4*(s:J)^3<=(2:J)^(2*s):=by rw[pow_mul,show (2:J)^2=4 by norm_num];exact_mod_cast b9 s CT
  rw[Ji,Qz];linarith [AS ((W1 _).trans (Dh (show ⌈(10^9:J)/p^2⌉₊<=s from DI))) (show (0:J)<=4*(s:J)^2 by positivity),show (10^9:J)*(2*s)^2/p^2=10^9/p^2*(4*s^2) by ring,show (s:J)*(4*s^2)=4*s^3 by ring]
 have b:(0:J) < t:=Ev (by omega)
 have l:(24:J)<=t:=(by exact_mod_cast aq);let q:J:=p^4/(10^10*(t:J)^3);have ak : 0 < q:=by positivity
 have b1:q<=1:=(Jy (by positivity)).2 (by nlinarith only[pow_le_one₀ x.le a3 (n:=4),one_le_pow₀ (by linarith : (1:J)<=t) (n:=3)])
 let eM:J:=16*t/p*q;have aj : 0 < eM:=(by positivity);have⟨n1,av⟩:=JS (t:=t) ak
 have⟨n2,au⟩:=GM (t:=t) (by omega) x ak b1 aj
 refine⟨min eM (p/4),Jl aj (by positivity),max (max n1 n2) (⌈10^12*(t:J)^3/p^4⌉₊+1000),λ n d hn o hde hl hh G hr hq=>?_⟩
 have aw:(0:J) < n:=Ev (by have:=DI.trans hn;omega)
 have ar:10^12*(t:J)^3<=p^4*n:=F3 (by positivity) (by have:=DI.trans hn;omega)
 have hd0':(0:J) < d:=Ya (by positivity) hl
 have⟨g,af,ae⟩:=av n d (CT.trans (CT.trans hn)) o G hr;have⟨B,an,b8,hj,hg,a4⟩:=au n d (DI.trans (CT.trans hn)) hl G g hq.1 ae;let Dl:J:=eM*n;let y:J:=(1-1/(2:J)^t)/t*d-2*q*n-Dl;let r:=⌊y⌋₊;let U:J:=p^2/t^2*d;let V:J:=p^2/t^2*n;have a6:0<=Dl:=(by positivity);have b5:0 < U:=by positivity
 have bg:U<=V:=Ar (Dh hh.le) (by positivity)
 have ba:U<=(d:J)/t:=by linarith [AS ((div_le_div_iff₀ (by positivity) b).2 (by nlinarith only[pow_le_one₀ x.le a3 (n:=2),l]) : p^2/(t:J)^2<=1/t) hd0'.le,show 1/(t:J)*d=d/t by ring]
 have bb:(1:J)/(2:J)^t*d<=U/10^9:=by linarith [AS ((div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith [(Ze (Wn x 2)).1 hb]) : (1:J)/(2:J)^t<=p^2/(10^9*t^2)) hd0'.le,show p^2/(10^9*(t:J)^2)*d=U/10^9 by dsimp [U];ring]
 have a0:(100:J)<=q*n:=by dsimp [q];rw[div_mul_eq_mul_div,Zr (by positivity)];nlinarith only[ar,Wn b 3]
 have am:Dl<=16/10^10*U:=by
  rw[show Dl=16*p^2/(10^10*t^2)*(p*n) by dsimp [Dl,eM,q];field_simp [x.ne',b.ne']]
  linarith [Ar hl (show (0:J)<=16*p^2/(10^10*t^2) by positivity),show 16*p^2/(10^10*(t:J)^2)*d=16/10^10*U by dsimp [U];ring]
 have ah:p*Dl=16*(t*(q*n)):=(by dsimp [Dl,eM];field_simp [x.ne']);have ad:(t:J)*(q*n)<=U/10^10:=by nlinarith only[am,ah,a3,a6]
 have bf:q*n<=U/10^10:=(by nlinarith only[ad,l,a0]);have bc:(t:J)<=U/10^12:=by nlinarith only[a0,ad,b]
 have a7:p/(2*t)<=(d:J)/(2*t*n):=(div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith [AS hl (show (0:J)<=2*t by positivity),show p*(2*t*n)=p*n*(2*t) by ring])
 have ac:(1/2:J)*((d:J)/t)<=y:=by dsimp [y];linarith [div_le_self (show (0:J)<=1/(2:J)^t*d by positivity) (by linarith : (1:J)<=t),show (1-1/(2:J)^t)/t*d=d/t-(1/(2:J)^t*d)/t by ring]
 have ax:(1/3:J)*((d:J)/t)<=r:=by linarith [Yu y]
 have hb' j:GN (B j) (Bo (g · j=true)) (Bo (g · j=false)):=λ u v h=>by have:=b8 j u v h;simp only[Y,AV,Yc];cases m : g u j <;> cases l : g v j <;> simp_all
 choose H hHs hHr using λ j : Fin t=>by
  have⟨hd,hu,ab,aa⟩:=af j;exact ID (B j) _ _ hd hu (ab.trans aa.symm) (hb' j) (r:=r) (Dl:=Dl) (dsp:=4*q*n+1) (cd:=(d:J)/(2*t*n))
   a6 (by positivity) (by linarith [AS a7 a6,show p/(2*t)*Dl=8*q*n by dsimp [Dl,eM];field_simp [x.ne',b.ne'];ring])
   (λ v=>by linarith [Wt (We (by positivity) ac),(Yb.1 (hg j v)).1])
   (λ v=>by linarith [Yu y,(Yb.1 (hg j v)).2]) (a4 j)
 have al j1 j2 (o:j1≠j2) u v:¬((H j1).Adj u v/\(H j2).Adj u v):=λ⟨m,l⟩=>hj j1 j2 o u v ⟨hHs j1 m,hHs j2 l⟩;have hm:(t:J)*y=(1-1/(2:J)^t)*d-2*t*q*n-t*Dl:=(by dsimp [y];field_simp [b.ne']);have ap:t*r<=d:=EX (by push_cast;linarith [Ar (Wt (We (by positivity) ac)) b.le,show (0:J)<=1/(2:J)^t*d+2*t*q*n+t*Dl by positivity,show (1-1/(2:J)^t)*d=d-1/(2:J)^t*d by ring])
 let k:=d-t*r;have az:Even k:=by have⟨a,ha⟩:=hde;have⟨s,hs⟩:=he;exact⟨a-s*r,by dsimp [k];rw[hs,Qn] at *;omega⟩
 let Gr:Ah n:={ Adj u v:=G.Adj u v/\∀ j,¬(H j).Adj u v,symm:=⟨λ _ _ ⟨h,hn⟩=>⟨h.symm,λ j h'=>hn j h'.symm⟩⟩,loopless:=⟨λ u ⟨h,_⟩=>G.loopless.irrefl u h⟩ }
 have hg' v:Ak Gr v=k:=by
  have ae:#(Aa G v\Aa Gr v)=t*r:=by
   rw[show Aa G v\Aa Gr v=I.biUnion λ j=>Aa (H j) v by
     ext w;simp only[Y0,Zk,AV,Yc,Ad];exact⟨λ⟨hG,hn⟩=>by by_contra h;push Not at h;exact hn ⟨hG,h⟩,λ⟨j,hj⟩=>⟨an j (hHs j hj),λ h=>h.2 j hj⟩⟩,
    FN λ j1 _ j2 _ o=>Za.2 λ w m l=>al j1 j2 o v w ⟨Ad.1 m,Ad.1 l⟩]
   exact (CA λ j _=>hHr j v).trans (by simp)
  have:=Fz (show Aa Gr v⊆Aa G v from λ w hw=>Ad.2 (Ad.1 hw).1);have:=hr v;rw[BV] at this ⊢;dsimp [k];omega
 have⟨m2,ai⟩:=az;have a8 : k=2*m2:=(by omega);have⟨f9,a5,b6,a9,b7⟩:=Ej Gr λ v=>(hg' v).trans a8
 let G' (j:Fin t):Ah n:={ Adj u v:=∃ i:Fin m2,i.val % t=j.val/\(f9 i).Adj u v,symm:=⟨λ _ _ ⟨i,hm,h⟩=>⟨i,hm,h.symm⟩⟩,loopless:=⟨λ u ⟨i,_,h⟩=>(f9 i).loopless.irrefl u h⟩ };let kj (j:Fin t):=2*#(Bo λ i:Fin m2=>i.val % t=j.val)
 have b0 j v:Ak (G' j) v=kj j:=by
  let i9:=Bo λ i:Fin m2=>i.val % t=j.val;rw[BV,show Aa (G' j) v=i9.biUnion λ i=>Aa (f9 i) v by ext;simp[Ad,G',i9],FN λ i1 _ i2 _ o=>Za.2 λ w m l=>a9 i1 i2 o v w ⟨Ad.1 m,Ad.1 l⟩]
  exact (CA λ i _=>b6 i v).trans (by simp[kj,i9,Y8])
 have bd:(k:J)/t<=U/10^7:=(Ze b).2 (by linarith [Ar (Yu y).le b.le,show (k:J)=d-t*r by dsimp [k];rw[Yf ap,Ji],Ar am b.le,show U<=t*U by nlinarith only[b5,l],show (t:J)*(y-1)=t*y-t by ring,show U/10^7*t=t*U/10^7 by ring])
 have ay j:(kj j:J)<=(k:J)/t+2:=by
  have hc:#(Bo λ i:Fin m2=>i.val % t=j.val)<=m2/t+1:=(Bt (λ i : Fin m2=>(⟨i.val/t,by have:=Nat.div_le_div_right (c:=t) i.isLt.le;omega⟩ : Fin (m2/t+1))) (λ _ _=>AV _) λ i1 m i2 l heq=>
    Ja (by have hd : i1.val/t=i2.val/t:=Z8 Fin.val heq;have h1':=(Y.1 m).2;have h2':=(Y.1 l).2;have:=Nat.div_add_mod i1.val t;have:=Nat.div_add_mod i2.val t;rw[hd] at *;omega)).trans (by simp)
  have a4:kj j*t<=k+2*t:=(by dsimp [kj];rw[W8];have:=Nat.mul_le_mul_right t hc;have:=Nat.div_mul_le_self m2 t;rw[Qn,one_mul] at *;omega);exact le_of_mul_le_mul_right (by linarith [show (kj j:J)*t<=k+2*t by exact_mod_cast a4,show ((k:J)/t+2)*t=k+2*t by field_simp [b.ne']]) b
 choose Mj hMj using λ j : Fin t=>by
  have⟨hd,hu,ab,aa⟩:=af j;have be:8*((kj j:J)+1)<=U/10^5:=(by linarith [ay j]);have ag:=(Ar (GJ hl b.le) (by norm_num : (0:J)<=1/3)).trans ax
  exact IF _ _ hd hu (ab.trans aa.symm) (B j) (H j) (G' j) (hHs j) (hb' j) (hHr j) (b0 j)
   (λ u v ⟨m,⟨i,_,l⟩⟩=>(a5 i l).2 j m) (by positivity)
   (λ v=>by linarith [Yu y,(Yb.1 (hg j v)).2,show 8*q*n<=Dl by nlinarith only[ah,a3,l,a0,a6]])
   (a4 j)
   (by nlinarith only[pow_le_pow_left₀ (by positivity) ag 2,show ((1/3:J)*(p*n/t))^2=V*n/9 by dsimp [V];ring,show (10^12:J)<=V by linarith,aw])
   (by linarith) (by linarith)
   (by linarith [H4 a7 (GJ ag (by norm_num : (0:J)<=2)) (by positivity) (by positivity),show p/(2*t)*((1/3:J)*(p*n/t)/2)=V/12 by dsimp [V];ring])
 have hsd':∑ j:Fin t,(r+kj j)=d:=by
  rw[Yg,Ys,Fk,smul_eq_mul,show ∑ j : Fin t,kj j=k by
   dsimp [kj];rw[<- Yz,a8];congr 1
   simpa[Fin.ext_iff] using (card_eq_sum_card_fiberwise (s:=(I:O (Fin m2))) (t:=(I:O (Fin t)))
    (f:=λ i=>⟨i.val % t,Nat.mod_lt _ (by omega)⟩) λ _ _=>AV _).symm]
  dsimp [k];omega
 let eS:(Σ j:Fin t,Fin (r+kj j)) ≃ Fin d:=Fintype.equivFinOfCardEq (by simp[Fintype.card_sigma,hsd'])
 refine⟨λ c=>Mj (eS.symm c).1 (eS.symm c).2,λ c=>⟨((hMj _).1 _).1,λ e he=>let ⟨u,v,e',ha⟩:=((hMj _).1 _).2 e he;⟨u,v,e',ha.elim (λ m=>an _ (hHs _ m)) λ⟨i,_,l⟩=>(a5 i l).1⟩⟩,λ c1 c2 o=>by
   dsimp only;have hne':eS.symm c1≠eS.symm c2:=λ h=>o (eS.symm.injective h);rcases m:eS.symm c1 with ⟨j1,a1⟩;rcases l:eS.symm c2 with ⟨j2,a2⟩;rw[m,l] at hne';dsimp only
   by_cases hj : j1=j2
   . subst hj;exact (hMj j1).2.1 a1 a2 λ h=>hne' (by rw[h])
   .
    exact Za.2 λ e he1 he2=>by
     obtain⟨u,v,rfl,b4⟩:=((hMj _).1 _).2 e he1;have⟨_,_,b2,b3⟩:=((hMj _).1 _).2 _ he2;rcases b4 with m | ⟨i1,hm1,m⟩ <;> rcases Bz.1 (b2 ▸ Bz.2 b3) with l | ⟨i2,ai,l⟩
     exacts [al _ _ hj u v ⟨m,l⟩,(a5 i2 l).2 _ m,(a5 i1 m).2 _ l,a9 i1 i2 (λ h=>hj (Ja (by rw[<- hm1,<- ai,h]))) u v ⟨m,l⟩],
  λ e he=>by
   obtain⟨u,v,rfl,hG⟩:=E8.1 he
   by_cases hH : ∃ j,(H j).Adj u v
   . have⟨j,hj⟩:=hH;have⟨a,ha⟩:=(hMj j).2.2 _ (Bz.2 (Or.inl hj));exact⟨eS ⟨j,a⟩,by dsimp only;rw[E9];exact ha⟩
   .
    push Not at hH;have⟨i,hi⟩:=(b7 u v).1 ⟨hG,hH⟩;let j : Fin t:=⟨i.val % t,Nat.mod_lt _ (by omega)⟩
    have⟨a,ha⟩:=(hMj j).2.2 _ (Bz.2 (Or.inr ⟨i,rfl,hi⟩));exact⟨eS ⟨j,a⟩,by dsimp only;rw[E9];exact ha⟩⟩
set_option maxHeartbeats 800000 in
lemma HB{p:J}(f:0 < p)(a5:p<=1) :∃(c:J) (_:0 < c) (a2:ℕ),∀(n d:ℕ),a2<=n->Even n->p*n<=d->d < n ->∀ G:Ah n,(∀ v,Ak G v=d)->Gm G ((d:J)/n) c->∃ M:Fin d->Cc n,En G M:=by
 have⟨b,m,a1,o⟩:=IE (show 0 < p/2 by positivity) (by linarith)
 let c:=min (b/4) (p/128);have e : 0 < c:=Jl (by positivity) (by positivity)
 have a8:c<=b/4:=EE;have a3:c<=p/128:=ED;have⟨a0,a4⟩:=CU f a5 e (a3.trans (by linarith))
 refine⟨c,e,max (max a1 a0) (⌈100/min (b^2) p⌉₊+100),λ n d hn hne hl hh G hr y=>?_⟩;have a:(0:J) < n:=Ev (by have:=DI.trans hn;omega)
 have g:100<=min (b^2) p*n:=F3 (Jl (Yl m) f) (by have:=DI.trans hn;omega)
 by_cases r : Even d
 . exact o n d (CT.trans (CT.trans hn)) hne r (by linarith) hh G hr (BZ y (by linarith))
 .
  have k:1<=d:=EX (by push_cast;nlinarith only[g,ED (u:=b^2) (v:=p),hl,a])
  have s:Even (d-1):=by have⟨q,y⟩:=Nat.not_even_iff_odd.1 r;exact⟨q,by omega⟩
  have⟨z,l,t⟩:=a4 n (DI.trans (CT.trans hn)) G I (by simpa using hne) (by simp)
   (λ u _=>by simp only[Q4];rw[<- BV,hr u];linarith)
   λ S T d' hS hT=>by nlinarith only[y.1 S T d' hS hT,(Zr a).2 hl,f,Ye (Ba #S) (Ba #T)]
  let G':=G\H5 z
  have x:Gm G' (((d-1:ℕ):J)/n) b:=by
   have h1:Gm G' ((d:J)/n) (c+Y3 (1/n)):=Co e.le (by positivity) y λ v=>by
    dsimp [G'];rw[Fp,show (Aa G v\Aa (H5 z) v)\Aa G v=∅ by ext;simp,Jv,add_zero]
    exact (Dh ((AP λ w hw=>by_contra λ h=>(Y0.1 hw).2 (Y0.2 ⟨(Y0.1 hw).1,h⟩)).trans (AI l.1 v))).trans_eq (by rw[Wh];field_simp [a.ne'])
   have a9:Y3 ((1:J)/n)<=b/4:=K9 (by positivity) (by rw[Ze a];nlinarith only[g,EE (u:=b^2) (v:=p),a,Yl m])
   have aa:(1:J)/n<=Y3 (1/n):=le_sqrt_of_sq_le (by rw[sq];exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by have:=DI.trans hn;exact_mod_cast (by omega : 1<=n)) a.le))
   refine BZ (Dy h1 ?_) (by linarith)
   rw[Yf k,Wh,sub_div,sub_sub_cancel,Qi (by positivity)];linarith
  have⟨M',a6⟩:=o n (d-1) (CT.trans (CT.trans hn)) hne s
   (by rw[Yf k,Wh];nlinarith only[g,ED (u:=b^2) (v:=p),hl,a]) (by omega) G'
   (λ v=>by simpa[G',Ak,H5,t,hr v] using B7 l v) x
  have a7:G'=Em G (λ _:Fin 1=>z):=(by ext u v;exact⟨λ⟨hG,h⟩=>⟨hG,λ _ hm=>h ⟨hG.ne,hm⟩⟩,λ⟨hG,h⟩=>⟨hG,λ⟨_,hm⟩=>h 0 hm⟩⟩);exact Gk k (λ _:Fin 1=>z) (λ _=>l) (λ i j h=>Zc (Subsingleton.elim i j) h) M' (a7 ▸ a6)
lemma Hd{n:ℕ}(G:Ah n)(A B:A6 n)(v:Fin n) :AJ G (A.erase v) B<=AJ G A B/\AJ G A B<=AJ G (A.erase v) B+#B:=by
 rw[Fy,Fy];by_cases a : v∈A
 . rw[<- add_sum_erase _ _ a];have:=AP (BY (s₁:=Aa G v) (s₂:=B));omega
 . rw[erase_eq_of_notMem a];exact⟨le_rfl,Nat.le_add_right _ _⟩
set_option maxHeartbeats 1200000 in
lemma FZ{ρ:J}(aa:0 < ρ)(b4:ρ<=1) :∃(a5 a4:J) (_:0 < a5) (_:0 < a4) (b3:ℕ),∀(n Δ:ℕ),b3<=n->ρ*(n:J)<=(Δ:J)->Δ<=n ->∀(G:Z1 (Fin n)),(∀ v,A9 G v<=Δ) ->(∀ v,(Δ:J)-a4*(n:J)<=(A9 G v:J)) ->Δ<=(I.filter (λ v:Fin n=>A9 G v < Δ)).card ->BJ G ((Δ:J)/(n:J)) a5 ->∃ M:Fin Δ->O (O (Fin n)),(∀ c,Ap G (M c))/\(∀ ae ad,ae≠ad->F (M ae) (M ad))/\(∀ e∈Aj G,∃ c:Fin Δ,e∈M c):=by
 have⟨zf,bw,nf,hf⟩:=HB (p:=ρ/4) (by positivity) (by linarith)
 let ee:=min (zf/4) (ρ/2/512);let t:=min ((ρ/2)^3/10^6) ((zf/4)^2*(ρ/2)/30);have bh:0 < ee:=Jl (by positivity) (by positivity)
 have b7:0 < t:=Jl (by positivity) (by positivity)
 have bv:ee<=zf/4:=EE;have b5:ee<=ρ/2/512:=ED;have ab:t<=(ρ/2)^3/10^6:=EE;have bu:t<=(zf/4)^2*(ρ/2)/30:=ED;have⟨nr,hr⟩:=Eb (ρ:=ρ/2) (η:=ee) (ν:=t) (by positivity) (by linarith) bh b5 b7 ab
 let j:=ee/2;let l:=min (t/2) (ρ/1000);have a2:0 < j:=(by positivity);have a0:0 < l:=Jl (by positivity) (by positivity)
 have z:l<=t/2:=EE;have a6:l<=ρ/1000:=ED;refine⟨j,l,a2,a0,max (max nf nr) (⌈10000/min (j^2) l⌉₊+100),?_⟩
 have au:∀(m D:ℕ),max nf nr<=m->0 < m->Even m->ρ/2*m<=D->D<=m ->∀ H:Ah m,(∀ v,Ak H v<=D)->(∀ v,(D:J)-t*m<=Ak H v) ->(∀ w,2*(D-Ak H w)<=∑ v,(D-Ak H v))->Gm H ((D:J)/m) ee->∃ M:Fin D->Cc m,En H M:=by
  intro m D hm bc ap a3 a9 H bn bm b6 bl;have⟨k,Mp,bf,ar,ag,ah,hR,hQ⟩:=hr m D (DI.trans hm) ap a3 a9 H bn bm b6 bl;let H':=Em H Mp
  have bd:D-k < m:=by rw[<- hR ⟨0,bc⟩];exact (AP λ w hw=>Yh.2 ⟨(H'.ne_of_adj (Ad.1 hw)).symm,AV w⟩).trans_lt (by rw[Zm (AV _),Fk];omega)
  have be:ρ/4*m<=((D-k:ℕ):J):=by rw[Yf ar];linarith [bf.trans (AS ((Ze (by positivity)).2 (by nlinarith only[ab,aa,b4,Yd (ρ/2)]) : 30*t/(ρ/2)<=ρ/4) (Ba m))]
  have⟨Mf,bj⟩:=hf m (D-k) (CT.trans hm) ap be bd H' hR (BZ hQ (by linarith [K9 (by positivity) ((Ze (by positivity)).2 (by linarith) : 30*t/(ρ/2)<=(zf/4)^2)]))
  exact Gk ar Mp ag ah Mf bj
 intro n D hn a3 a9 G aj ai b1 b2;have bb:100<=n:=We (by omega) (DI.trans hn)
 have f:(0:J) < n:=Ev (by omega)
 have ao:10000<=min (j^2) l*n:=F3 (Jl (Yl a2) a0) (by have:=DI.trans hn;omega)
 let L:=Bo λ v:Fin n=>Ak G v < D;have c0:D<=∑ v:Fin n,(D-Ak G v):=b1.trans (by simpa using (Zl λ v hv=>show 1<=D-Ak G v by have:=(Y.1 hv).2;omega).trans (sum_le_sum_of_subset (Y6 L)))
 have av v:((D-Ak G v:ℕ):J)<=l*n:=by rw[Yf (aj v)];linarith [ai v]
 by_cases o : Even n
 .
  exact au n D (CT.trans hn) (by omega) o (by linarith) a9 G aj
   (λ v=>by linarith [ai v,show l*n<=t*n by nlinarith only[z,a0,f]])
   (λ w=>by
    have:2*(D-Ak G w)<=D:=EX (by push_cast;nlinarith only[av w,a6,a3,f])
    omega)
   (BZ b2 (by dsimp [j];linarith))
 .
  have bi:Even (n+1):=by have⟨q,hq⟩:=Nat.not_even_iff_odd.1 o;exact⟨q+1,by omega⟩
  let t0:=⌊2*l*n⌋₊;let s:=D-t0;let N:J:=((n+1:ℕ):J);have hN:N=n+1:=(by simp[N]);have bx:(10:J)<=l*n:=by nlinarith only[ao,ED (u:=j^2) (v:=l),f]
  have ba:t0<=D:=EX (by nlinarith only[Wt (show (0:J)<=2*l*n by positivity),a6,a3,f])
  have b9 v:D-Ak G v<=t0:=EX (by linarith [av v,Yu (2*l*(n:J))])
  have⟨S,az,ay⟩:=Yi (show s<=#L by have : D<=#L:=b1;dsimp [s];omega)
  let i:Fin (n+1):=Qx n;let g:Fin (n+1)->Fin (n+1)->Prop:=Yw (Yw False (·∈S)) λ u=>Yw (u∈S) (G.Adj u)
  let b:Ah (n+1):=
   {
    Adj:=g
    symm:=⟨Yw (Yw id λ _=>by simp[g]) λ u=>Yw (by simp[g]) λ _ h=>by simp only[g,Fin.lastCases_castSucc] at h ⊢;exact h.symm⟩
    loopless:=⟨Yw (by simp[g]) λ u=>by simp[g]⟩ }
  have af (u v:Fin n):b.Adj u.castSucc v.castSucc<->G.Adj u v:=by simp[b,g]
  have a7:Ak b i=s:=by
   rw[BV,<- ay,show Aa b i=S.image Fin.castSucc by ext y;refine Yw (by simp[Ad,b,g,i]) (λ u=>by simp[Ad,b,g,i,EZ.eq_iff]) y]
   exact I9 _ EZ
  have a8 (u : Fin n) : Ak b u.castSucc=Ak G u+if u∈S then 1 else 0:=by
   have hN' : Aa b u.castSucc=(Aa G u).image Fin.castSucc∪if u∈S then {i} else ∅:=by ext y;refine Yw (by split_ifs <;> simp_all [Ad,b,g,i]) (λ v=>by split_ifs <;> simp[Ad,b,g,i,EZ.eq_iff]) y
   rw[BV,BV,hN',G7 (Za.2 λ y h1 r=>by
    obtain⟨w,_,rfl⟩:=Z9.1 h1;split_ifs at r
    . exact KH w (Z2.1 r)
    . exact Qu _ r),I9 _ EZ];split_ifs <;> simp
  have gH x:Ak b x<=D:=Yw (by rw[a7];dsimp [s];omega) (λ u=>by
   rw[a8];split_ifs with hS
   . have:=(Y.1 (az hS)).2;omega
   . have:=aj u;omega) x
  have gL x:(D:J)-t*N<=Ak b x:=Yw
   (by rw[a7,Yf ba,hN];nlinarith only[Wt (show (0:J)<=2*l*n by positivity),z,a0,f])
   (λ u=>by rw[a8,J5,hN];nlinarith only[ai u,z,a0,f,Ba (if u∈S then 1 else 0)]) x
  have gD' w:2*(D-Ak b w)<=∑ x,(D-Ak b x):=by
   have bz:∑ u:Fin n,(D-Ak b u.castSucc)+s=∑ u:Fin n,(D-Ak G u):=by
    rw[<- ay,show #S=∑ u : Fin n,if u∈S then 1 else 0 by simp,<- Yg]
    exact CA λ u _=>by
     rw[a8 u];split_ifs with h
     . have:=(Y.1 (az h)).2;omega
     . omega
   have ht:2*t0<=∑ x,(D-Ak b x):=(by rw[Fin.sum_univ_castSucc,a7];dsimp [s] at *;omega);exact Yw (by rw[a7];dsimp [s];omega) (λ u=>by rw[a8];have:=b9 u;split_ifs <;> omega) w
  have gQ:Gm b ((D:J)/N) ee:=Iz.2 λ A B hd hAb hBb=>by
   have b0:(0:J) < N:=(by positivity);let d (X:A6 (n+1)):=Bo λ u:Fin n=>u.castSucc∈X
   have a1 (X:A6 (n+1)):(d X).image Fin.castSucc=X.erase i:=by
    ext x;simp only[d,Z9,Y,AV,Yc,Yh];exact Yw ⟨by rintro⟨_,_,h⟩;exact Zc h (KH _),λ h=>Zc rfl h.1⟩
     (λ u=>⟨by rintro⟨a,ha,h⟩;exact⟨KH _,EZ h ▸ ha⟩,λ h=>⟨u,h.2,rfl⟩⟩) x
   have he1':j<=1:=(by dsimp [j];linarith);have ac:(100:J)<=j^2*n:=by nlinarith only[ao,EE (u:=j^2) (v:=l),f]
   have c4:(100:J)<=j*n:=by nlinarith only[ac,he1',a2,f]
   have hP (X:A6 (n+1)) (hX:ee*N<=#X) :(#X:J)-1<=#(d X)/\(#(d X):J)<=#X/\j*n<=#(d X)/\(100:J)<=j*#X:=by
    have hc:#(d X)=#(X.erase i):=by rw[<- I9 _ EZ,a1]
    have bg:(#X:J)-1<=#(d X):=by
     rw[hc];by_cases h : i∈X
     . rw[Zm h,Yf (Zv.2 ⟨i,h⟩),Wh]
     . rw[erase_eq_of_notMem h];linarith
    have aq:(#(d X):J)<=#X:=hc ▸ Dh card_erase_le;rw[hN] at hX;have ax:j*n<=#(d X):=(by dsimp [j] at *;linarith);exact⟨bg,aq,ax,by nlinarith only[ax,aq,a2,ac]⟩
   let A':=d A;let B':=d B;have⟨br,al,bs,bt⟩:=hP A hAb;have⟨bo,ak,bp,bq⟩:=hP B hBb;have c6:=Iz.1 b2 A' B' (Za.2 λ u h1 r=>Za.1 hd (Y.1 h1).2 (Y.1 r).2) bs bp
   have c5:|(AJ b A B:J)-AJ G A' B'|<=#A+#B:=by
    have hGq':AJ G A' B'=AJ b (A.erase i) (B.erase i):=J3 (λ q _=>(q.1.castSucc,q.2.castSucc))
     (λ q hq=>by simp only[Y,Ym] at hq ⊢;exact⟨⟨a1 A ▸ Dp _ hq.1.1,a1 B ▸ Dp _ hq.1.2⟩,(af _ _).2 hq.2⟩)
     (λ _ _ _ _ h=>Qo (EZ (Prod.mk.inj h).1) (EZ (Prod.mk.inj h).2))
     (λ q hq=>by simp only[Y,Ym] at hq;have⟨u,hu,an⟩:=Z9.1 (a1 A ▸ hq.1.1);have⟨v,hv,am⟩:=Z9.1 (a1 B ▸ hq.1.2);exact⟨(u,v),by simp only[Y,Ym];exact⟨⟨hu,hv⟩,(af u v).1 (an ▸ am ▸ hq.2)⟩,Qo an am⟩)
    have h1:=Hd b A B i;have r:=Hd b B (A.erase i) i;rw[KF b B _,KF b (B.erase i) _] at r
    exact Yb.2 ⟨by linarith [Dh (hGq' ▸ r.1.trans h1.1),Ba #A,Ba #B],
     by linarith [show (AJ b A B:J)<=AJ G A' B'+(#A+#B) by exact_mod_cast (by have:=card_erase_le (s:=A) (a:=i);rw[hGq'];omega : AJ b A B<=AJ G A' B'+(#A+#B))]⟩
   have c3:|((D:J)/n)*#A'*#B'-((D:J)/N)*#A*#B|<=2*(#A+#B):=by
    have aw:=div_le_one_of_le₀ (Dh a9) f.le;have hM:=H4 al ak (Ba _) (Ba _)
    have b8:((D:J)/n-(D:J)/N)*(#A*#B)<=#A:=by
     rw[show (D:J)/n-(D:J)/N=((D:J)/n)/N by rw[hN];field_simp [f.ne',(by positivity : (n:J)+1≠0)];ring]
     linarith [H4 (GJ aw b0.le) (Ar (B8 B) (Ba #A)) (by positivity) (by positivity),show 1/N*((#A:J)*N)=#A by field_simp [b0.ne'],show ((D:J)/n)/N*(#A*#B)=((D:J)/n)/N*((#A:J)*#B) by ring]
    refine Yb.2 ⟨?_,?_⟩
    . nlinarith only[Wq (Ba D) f (Dh (Nat.le_succ n)),show (#A:J)*#B-#A'*#B'<=#A+#B by nlinarith only[br,bo,al,ak,Ba #A,Ba #B],hM,aw,Ba #A,Ba #B,Ye (Ba #A) (Ba #B)]
    . nlinarith only[b8,hM,show (0:J)<=(D:J)/n by positivity,Ba #A,Ba #B]
   have hA':j*#A'*#B'<=j*#A*#B:=by rw[W8,W8];exact Ar (H4 al ak (Ba _) (Ba _)) a2.le
   dsimp only[j] at *
   linarith [show 3*((#A:J)+#B)<=ee/2*#A*#B by nlinarith only[bt,bq,Ba #A,Ba #B],X0 (AJ b A B:J) (AJ G A' B') (((D:J)/N)*#A*#B),X0 (AJ G A' B':J) (((D:J)/n)*#A'*#B') (((D:J)/N)*#A*#B)]
  have⟨Mp,ag,ah,bk⟩:=au (n+1) D (We (CT.trans hn) (Nat.le_succ n)) (Nat.succ_pos n) bi
   (by rw[show ((n+1 : ℕ):J)=n+1 from hN];nlinarith only[a3,aa,show (100:J)<=n by exact_mod_cast bb]) (by omega) b gH gL gD' gQ
  refine⟨λ c=>(Bc G).filter λ e=>e.image Fin.castSucc∈Mp c,λ c=>⟨λ e1 h1 e2 r o=>Za.2 λ v z a6=>Za.1
    ((ag c).1 _ (Y.1 h1).2 _ (Y.1 r).2 λ h=>o (by ext x;simpa[Z9,EZ.eq_iff] using Z8 (x.castSucc∈·) h))
    (Dp _ z) (Dp _ a6),λ e he=>E8.1 (Y.1 he).1⟩,
   λ c1 c2 o=>Za.2 λ e h1 r=>Za.1 (ah c1 c2 o) (Y.1 h1).2 (Y.1 r).2,
   λ e he=>by obtain⟨u,v,rfl,hG⟩:=E8.1 he;have⟨c,hc⟩:=bk {u.castSucc,v.castSucc} (Bz.2 ((af u v).2 hG));exact⟨c,Y.2 ⟨he,by simpa using hc⟩⟩⟩
abbrev Ac:=@A9
abbrev Ay:=@Ab
abbrev Dw:=@Ym
lemma Cz{α}[W2 α]{x:α}:x∈(I:O α):=Z0 x
lemma CR(k:ℕ):(0:J)<=k:=Y7 k
lemma E6{a b:ℕ}(h:a<=b):(a:J)<=b:=J6.2 h
lemma FM{α}[Z5 α](A B:O α):(#A:J)<=#(A\B)+#B:=by exact_mod_cast card_le_card_sdiff_add_card (s:=A) (t:=B)
lemma Hy{n}(G:Ah n)(v):(Ac G v:J)<=n:=B8 (A8 G v)
lemma Hz{n}(G:Ah n)(S T:A6 n):(Ay G S T:J)<=#S*#T:=by exact_mod_cast DQ G S T
lemma K7{n}{v a b:Fin n}(c:a≠v)(e:({v,a}:A6 n)={v,b}):a=b:=(Zd.1 (e ▸ (by simp : a∈({v,a} : A6 n)))).elim (Zc · c) Z2.1
lemma I1{d}[W2 d](P:Az d)(a E₂:d->Prop):P.prob (λ c=>a c\/E₂ c)<=P.prob a+P.prob E₂:=by simpa[sum_pair (by decide : true≠false)] using (P.mu λ _ h=>h.elim (⟨true,by simp,·⟩) (⟨false,by simp,·⟩)).trans (P.nc {true,false} λ b c=>if b then a c else E₂ c)
def Ei{n:ℕ}(b a:Z1 (Fin n)):Z1 (Fin n) where
 Adj u v:=b.Adj u v\/a.Adj u v
 symm:=⟨λ _ _ h=>h.elim (λ d=>Or.inl d.symm) (λ c=>Or.inr c.symm)⟩
 loopless:=⟨λ u h=>h.elim (b.loopless.irrefl u) (a.loopless.irrefl u)⟩
abbrev CS:=@Ei
lemma JO{n}{b a:Ah n}(c:∀ u v,¬ (b.Adj u v/\a.Adj u v))(v):Ac (CS b a) v=Ac b v+Ac a v:=by simpa[Ac,A9,show A8 (CS b a) v=A8 b v∪A8 a v by ext w;simp[Ad,Ei]] using Zj (AO.2 λ w e d=>c v w ⟨Ad.1 e,Ad.1 d⟩)
lemma K8{n}{b a:Ah n}(c:∀ u v,¬ (b.Adj u v/\a.Adj u v))(S T:A6 n):Ay (CS b a) S T=Ay b S T+Ay a S T:=by
 change #((S ×ˢ T).filter λ p=>(CS b a).Adj p.1 p.2)=_+_
 rw[show (S ×ˢ T).filter (λ p=>(CS b a).Adj p.1 p.2)=(S ×ˢ T).filter (λ p=>b.Adj p.1 p.2) ∪
   (S ×ˢ T).filter (λ p=>a.Adj p.1 p.2) by ext p;simp only[BC,A0];dsimp [CS,Ei];tauto,
  Zj (AO.2 λ p e d=>c p.1 p.2 ⟨(A0.1 e).2,(A0.1 d).2⟩)];rfl
lemma JN{n}(A B b a:Ah n)(v):A8 (CS A (CS B b)) v\A8 (CS A (CS B a)) v⊆A8 b v\A8 a v:=λ _ h=>by simp only[Ag,Ad,Ei] at h ⊢;tauto
lemma Lj{n}(G:Ah n){S T b a:A6 n}(e:b⊆S)(d:a⊆T) :(Ay G b a:J)<=Ay G S T/\(Ay G S T:J)-Ay G b a<=(#(S\b):J)*#T+#S*#(T\a):=by let P:=(S ×ˢ T).filter λ p=>G.Adj p.1 p.2;let Q:=(b ×ˢ a).filter λ p=>G.Adj p.1 p.2;have c:Q⊆P:=λ _ h=>A0.2 ⟨Dw.2 ⟨e (Dw.1 (A0.1 h).1).1,d (Dw.1 (A0.1 h).1).2⟩,(A0.1 h).2⟩;refine⟨Bf c,?_⟩;change (#P:J)-#Q<=_;rw[<- B0 c];exact (Bf (B:=((S\b) ×ˢ T)∪(S ×ˢ (T\a))) λ⟨_,_⟩ h=>by simp only[P,Q,Ag,A0,Dw,BC] at h ⊢;tauto).trans ((BF _ _).trans_eq (by simp[Yx]))
set_option maxHeartbeats 600000 in
lemma GH{n:ℕ}(G d:Ah n)(h0:d<=G){p δ:J}(p0:0<=p)(p1:p<=1)(d0:0 < δ)(d1:δ<=1)(Vf:Cj n)(vf:#Vf<=3*n)(bg:10^6/δ^6<=n)(n1:100<=n) :∃ R ≤ G,(∀ v,|(Ac R v:J)-p*Ac G v|<=δ*n)/\Kf d (R ⊓ d) p δ Vf/\DE d (R ⊓ d) p δ/\Ey d (R ⊓ d) p δ:=by
 have z:(0:J) < n:=by exact_mod_cast (by omega : 0 < n)
 have a0:(100:J)<=n:=(by exact_mod_cast n1);let E:=Bw G;let m:=#E;let o:=E.equivFin;let P:=AL m (λ _=>p) (λ _=>p0) (λ _=>p1)
 let BY (f:Fin m->Bool) (e:A6 n):=∃ h:e∈E,f (o ⟨e,h⟩)=true;let l (f):Ah n:=⟨λ u v=>BY f {u,v},⟨λ u v h=>Wf u v ▸ h⟩,⟨λ _ ⟨h,_⟩=>G.loopless.irrefl _ (Bz.1 h)⟩⟩;have le (f):l f<=G:=λ _ _ ⟨h,_⟩=>Bz.1 h
 have hM {α:Type} [Z5 α] (A:O α) (g:α->A6 n) (r:Set.InjOn g A) (hE:∀ a∈A,g a∈E) (M:J) (Mp:0 < M) (AM:(#A:J)<=M) :P.prob (λ f=>δ*M < |(#(A.filter λ a=>BY f (g a)):J)-p*#A|)<=2*Z6 (-δ^2*M/4):=by
  let S:=A.attach.image λ a=>o ⟨g a.1,hE a.1 a.2⟩;let c (i:Fin m) : J:=if i∈S then 1 else 0;have bj (Q:A6 n->Prop) [Zs Q]:#(A.filter λ a=>Q (g a))=#(S.filter λ i=>Q (o.symm i).1):=J3 (λ a s=>o ⟨g a,hE a (A0.1 s).1⟩) (λ a s=>A0.2 ⟨Z9.2 ⟨⟨a,(A0.1 s).1⟩,Qy _ _,rfl⟩,by simpa using (A0.1 s).2⟩)
    (λ _ k _ a1 e=>r (Jg.2 (A0.1 k).1) (Jg.2 (A0.1 a1).1) (Z8 Ju (o.injective e)))
    (λ i r=>by obtain⟨⟨a,s⟩,_,rfl⟩:=Z9.1 (A0.1 r).1;exact⟨a,A0.2 ⟨s,by simpa using (A0.1 r).2⟩,rfl⟩)
  have ce (f) : (#(A.filter λ a=>BY f (g a)) : J)=∑ i,c i*if f i=true then 1 else 0:=by
   rw[bj (BY f),Yo,Yy,<- sum_subset (Y6 S) λ _ _ h=>by simp[c,h]]
   refine Zb rfl λ i r=>?_;simp[c,r,show BY f (o.symm i).1↔f i=true from ⟨λ⟨_,h⟩=>by simpa using h,λ h=>⟨(o.symm i).2,by simpa using h⟩⟩]
  have me:∑ i,c i*p=p*#A:=(by have h:=bj λ _=>True;simp only[filter_true] at h;rw[<- Jh,Y8,h];congr 1;simp[c]);have hc (i):0<=c i/\c i<=1:=by dsimp [c];split_ifs <;> norm_num
  refine (P.mu λ f h=>by rw[<- ce f,me];exact h.le).trans
   (((DR (λ _=>p0) (λ _=>p1) (λ i=>(hc i).1) (by norm_num : (0 : J) < 1) (λ i=>(hc i).2) (by positivity : 0 < δ*M)).trans_eq (by rw[me,mul_one])).trans ?_)
  have ht:=Ig (t:=δ*M) (ρ:=p) (m:=#A) (c:=4*M) (by positivity) p0 (CR _) (by positivity) (by nlinarith only[p1,d1,AM,Mp])
  rwa[show -(δ*M)^2/(4*M)=-δ^2*M/4 by field_simp] at ht
 let y (K:Ah n) (v:Fin n) (X:A6 n) (f):=δ*n < |(#(A8 (l f ⊓ K) v∩X):J)-p*#(A8 K v∩X)|
 have pI (K:Ah n) (KG:K<=G) (v X):P.prob (y K v X)<=2*Z6 (-δ^2*n/4):=by
  let A:=A8 K v∩X
  refine We ?_ (hM A (λ u:Fin n=>({v,u}:A6 n)) (λ _ k _ _=>K7 (K.ne_of_adj (Ad.1 (AX.1 (Jg.1 k)).1)).symm)
   (λ _ hu=>Bz.2 (KG (Ad.1 (AX.1 hu).1))) n z (B8 A))
  exact P.mu λ f h=>by rwa[show #(A.filter λ u:Fin n=>BY f {v,u})=#(A8 (l f ⊓ K) v∩X) by congr 1;ext u;simp only[A,A0,AX,Ad,SimpleGraph.inf_adj,l];tauto]
 let BR (q:A6 n × A6 n) (f):=F q.1 q.2/\δ*n<=#q.1/\δ*n<=#q.2/\δ*#q.1*#q.2 < |(Ay (l f ⊓ d) q.1 q.2:J)-p*Ay d q.1 q.2|
 have pR (q):P.prob (BR q)<=2*Z6 (-δ^4*n^2/4):=by
  rcases q with ⟨S,T⟩;by_cases hc : F S T/\δ*n<=#S/\δ*n<=#T
  .
   obtain⟨hd,x,w⟩:=hc;let A:=(S ×ˢ T).filter λ q=>d.Adj q.1 q.2
   refine We ?_ ((hM A (λ q:Fin n × Fin n=>({q.1,q.2}:A6 n)) (injOn_of_card_image_eq (Hn hd λ q=>d.Adj q.1 q.2))
    (λ _ hq=>Bz.2 (h0 (A0.1 hq).2)) ((#S:J)*#T) (Wv (Ya (by positivity) x) (Ya (by positivity) w)) (Hz d S T)).trans
    (Ar (Wp.2 (by nlinarith only[Wi x w (by positivity) (CR _),Yd δ])) (by norm_num)))
   exact P.mu λ f h=>by rw[show #(A.filter λ q:Fin n × Fin n=>BY f {q.1,q.2})=Ay (l f ⊓ d) S T by dsimp [A,Ay,Ab];rw[filter_filter];congr 1;ext q;simp only[A0,SimpleGraph.inf_adj,l];tauto,<- W8];exact h.2.2.2
  . exact (P.mu (E₂:=λ _=>False) λ _ h=>hc ⟨h.1,h.2.1,h.2.2.1⟩).trans (by unfold Az.prob;simp;positivity)
 let TI:=Vf ×ˢ ((I:A6 n) ×ˢ (I:O Bool));let BT (q:A6 n × Fin n × Bool):=y d q.2.1 (if q.2.2 then q.1 else I\q.1);have bm:=(Ze (Wn d0 6)).1 bg
 have dt:P.prob (λ f=>(∃ v∈(I:A6 n),y G v I f)\/∃ q∈TI,BT q f) < 1/2:=by
  have a2:(#TI:J)<=6*n^2:=by dsimp [TI];rw[Yx,Yx,Y2,Zt,show #({true,false} : O Bool)=2 by decide];push_cast;nlinarith only[show (#Vf:J)<=3*n by exact_mod_cast vf,z]
  have hx:0 < δ^2*n/4:=(by positivity);have he:Z6 (-δ^2*n/4)<=6/(δ^2*n/4)^3:=by simpa[J0,neg_div,neg_mul] using AN 3 hx
  refine (I1 P _ _).trans_lt (((Q7 ((P.nc _ (y G · I)).trans ((Ax λ v _=>pI G le_rfl v I).trans_eq (by rw[Y2,Zt])))
   ((P.nc TI BT).trans (Ax λ _ _=>pI d h0 _ _))).trans (show _<=14*(n:J)^2*Z6 (-δ^2*n/4) by
   nlinarith only[a2,show (n:J)<=n^2 by nlinarith only[a0],exp_nonneg (-δ^2*n/4)])).trans_lt ((Ar he (by positivity)).trans_lt ?_))
  rw[mul_div_assoc',div_lt_iff₀ (Wn hx 3),show (δ^2*n/4)^3=(n:J)*δ^6*n^2/64 by ring];nlinarith only[bm,Wn z 2]
 have rg:P.prob (λ f=>∃ q∈(I:O (A6 n × A6 n)),BR q f) < 1/2:=by
  refine (P.nc _ BR).trans_lt ((Ax λ q _=>pR q).trans_lt ?_);rw[show (#(I:O (A6 n × A6 n)) : J)=4^n by rw[Y2,Fintype.card_prod,Fintype.card_finset,Zt];push_cast;rw[<- mul_pow];norm_num]
  have d4:(48:J)<=δ^4*n:=by nlinarith only[bm,z,AS (show δ^2<=1 by nlinarith only[d0,d1]) (Jp d0.le 4)]
  have h1:(4:J)^n*(2*Z6 (-δ^4*n^2/4))<=2*Z6 (-(10*n)):=by linarith [Ar ((AS (DN n) (exp_nonneg (-δ^4*n^2/4))).trans (show _<=Z6 (-(10*n)) by rw[<- W5];exact Wp.2 (by nlinarith only[d4,z]))) (by norm_num : (0 : J)<=2)]
  have h2:Z6 (-(10*(n:J)))<=1/(10*n):=by simpa using AN 1 (show 0 < 10*(n:J) by positivity)
  exact h1.trans_lt ((Ar h2 (by norm_num)).trans_lt (by rw[mul_one_div,div_lt_iff₀ (by positivity)];linarith [a0]))
 obtain⟨f,j⟩:=P.exists_not_of_prob_lt_one ((I1 P _ _).trans_lt ((add_lt_add dt rg).trans_eq (by norm_num)));push Not at j
 refine⟨l f,le f,λ v=>by have h:=le_of_not_gt (j.1.1 v Cz);rwa[inf_eq_left.2 (le f),Q4,Q4] at h,⟨inf_le_right,λ X hX v=>by
   have hq (b:Bool):=le_of_not_gt (j.1.2 (X,v,b) (Dw.2 ⟨hX,Dw.2 ⟨Cz,Cz⟩⟩))
   exact⟨by simpa only[BT,y,ite_true] using hq true,by simpa only[BT,y,Bool.false_eq_true,ite_false,show ∀ K : Ah n,A8 K v∩(I\X)=A8 K v\X by intro K;ext u;simp] using hq false⟩⟩,
  ⟨inf_le_right,λ S T hd x w=>by linarith [(Be.1 (le_of_not_gt λ h=>j.2 (S,T) Cz ⟨hd,x,w,h⟩)).2]⟩,
  ⟨inf_le_right,λ S T hd x w=>by linarith [(Be.1 (le_of_not_gt λ h=>j.2 (S,T) Cz ⟨hd,x,w,h⟩)).1]⟩⟩
lemma CY{ρ d r:J}(l:0 < ρ)(k:ρ<=1)(o:0 < d)(m:d<=1)(p:0 < r) :∃ j:ℕ,∀(n:ℕ),j<=n ->∀(H:Af n) (e:O (O (Fin n))),#e<=3*n ->
  let G:=H.m4;let U:=B5 G r;let G':=AR G U
  ∃ R:Z1 (Fin n),R<=G/\(∀ v:Fin n,|(A9 R v:J)-ρ*(A9 G v:J)|<=d*(n:J))/\Bv H (AR R U) ρ d d r e/\Ey G' (AR R U) ρ d:=by
 refine⟨⌈10^6/d^6⌉₊+100,λ n x H w t=>?_⟩;let _:=p;let G:=H.m4;let U:=B5 G r;let G':=AR G U;obtain⟨R,i,q,c,f,g⟩:=GH G G' (λ _ _ h=>h.1) l.le k o m w t ((W1 _).trans (E6 (by omega : ⌈10^6/d^6⌉₊<=n))) (by omega)
 have s:R ⊓ G'=AR R U:=(by ext u v;simp only[SimpleGraph.inf_adj,AR,G'];exact⟨λ⟨a,_,b⟩=>⟨a,b⟩,λ⟨a,b⟩=>⟨a,i a,b⟩⟩);rw[s] at c f g;exact⟨R,i,q,⟨c.1,c,f⟩,g⟩
lemma HA{n}(S T:A6 n)(P Q:Fin n->Fin n->Prop)(D:Fin n->A6 n)(h:∀ a∈S,∀ b∈T,P a b->¬ Q a b->b∈D a) :#((S ×ˢ T).filter λ p=>P p.1 p.2)<=#((S ×ˢ T).filter λ p=>Q p.1 p.2)+∑ a∈S,#(D a):=(AP λ⟨a,b⟩ hab=>by simp only[A0,Dw,BC,Zk,Z9] at hab ⊢;by_cases c : Q a b;exact Or.inl ⟨hab.1,c⟩;exact Or.inr ⟨a,hab.1.1,b,h a hab.1.1 b hab.1.2 hab.2 c,rfl⟩).trans
 ((Zw _ _).trans (Nat.add_le_add_left (W6.trans (Zl λ _ _=>Yt)) _))
lemma Iy{n}(G:Ah n)(S T:A6 n)(c:J)(d:∀ a∈S,(n:J)-c<=Ac G a):(#S:J)*#T-c*#S<=Ay G S T:=by
 have h:=HA S T (λ _ _=>True) G.Adj (λ a=>I\A8 G a) λ _ _ b _ _ f=>Ag.2 ⟨Cz,(f <| Ad.1 ·)⟩;rw[filter_true,Yx] at h;have i:(#S:J)*#T<=Ay G S T+∑ a∈S,(#(I\A8 G a):J):=by dsimp [Ay,Ab];exact_mod_cast h
 have g:∑ a∈S,(#(I\A8 G a):J)<=#S*c:=Ax λ a e=>by rw[B0 (Y6 _),Y2,Zt];have:=d a e;change (n:J)-c<=#(A8 G a) at this;linarith
 linarith
def CK{n}(w x y v:Fin n):A6 n:=if v=w then {x,y} else if v=x then {w,y} else if v=y then {w,x} else ∅
def LG{n}(R:Ah n)(w x y:Fin n)(c:x≠y)(d:x≠w)(b:y≠w):Ah n:=
 ⟨λ u v=>(R.Adj u v/\v∉CK w x y u)\/(v∈CK w x y u/\¬ R.Adj u v),⟨λ u v h=>by have : v∈CK w x y u↔u∈CK w x y v:=(by simp only[CK];split_ifs <;> simp_all);tauto⟩,⟨λ u h=>by have a : u∉CK w x y u:=(by simp only[CK];split_ifs <;> simp_all [ne_comm]);exact h.elim (R.loopless.irrefl u ·.1) (a ·.1)⟩⟩
section
variable {α:Type*} [Z5 α] {A:O α} {a b:α}
lemma JM(c:a∈A)(d:b∉A):#(symmDiff A {a,b})=#A:=by rw[show symmDiff A {a,b}=insert b (A.erase a) by ext u;simp[mem_symmDiff];grind,Yn (by simp[d]),Zm c];have:=Zv.2 ⟨a,c⟩;omega
lemma L0(c:a≠b)(e:a∈A)(d:b∈A):#(symmDiff A {a,b})=#A-2:=by rw[show symmDiff A {a,b}=(A.erase a).erase b by ext u;simp[mem_symmDiff];grind,Zm (Yh.2 ⟨c.symm,d⟩),Zm e];omega
lemma L1(c:a≠b)(e:a∉A)(d:b∉A):#(symmDiff A {a,b})=#A+2:=by rw[show symmDiff A {a,b}=insert a (insert b A) by ext u;simp[mem_symmDiff];grind,Yn (by simp[c,e]),Yn d]
lemma KZ(A B C:O α):#(symmDiff (symmDiff A B) C)<=#(symmDiff A C)+#B:=(AP λ _ h=>by simp only[mem_symmDiff,BC] at h ⊢;tauto).trans (Zw _ _)
end
lemma L2{ρ e k d f n s t h i er j w l g:J}(v:0 < ρ)(r1:ρ<=1/4)(r:0 < e)(x0:0 < k)(xl:k<=e/100)(hn:0 < n)(p0:0 < d)(p1:d<=1/2)(a0:(1-d)*(ρ/2)+d=ρ)(z:0<=f)(a2:f*f=e/ρ^2)(a4:e<=f)(s0:0<=h)(t0:0<=i)(sS:h<=s)(tT:i<=t)(Sd:s-h<=10*e*n)(Td:t-i<=10*e*n)(hS:100*f*n<=s)(hT:100*f*n<=t)(ST:|er-(j+w)|<=10*e*n*(s+t))(Gl:h*i-20*((e/ρ)*n)*h<=l)(Gh:l<=h*i)(a6:l-10*e*n*i<=g)(a7:g<=l)(Au:j<=(ρ/2)*g+k*h*i)(Al:(ρ/2)*g-k*h*i<=j)(a3:w<=d*(l-j)+e*h*i)(a1:d*(l-j)-e*h*i<=w):|er-ρ*s*t|<=100*f*s*t:=by
 set q:=1-d;set c:=q*(ρ/2);set x:=h*i;set y:=s*t;set u:=(e/ρ)*n;rw[W8 k] at Au Al;rw[W8 e] at a3 a1;have eu:e*n<=u:=AS ((Zr v).2 (by nlinarith only[r1,r])) hn.le
 have u0:0<=u:=(by positivity);have o:0<=s:=by linarith
 have m:0<=t:=(by linarith);have xy:=Wi sS tT t0 o;have q0 : 0<=q:=by linarith
 have qp:q*j+d*j=j:=(by dsimp [q];ring);have cp:c*x+d*x=ρ*x:=by rw[<- Qn,a0]
 have pe:d*(l-j)=d*l-d*j:=(by ring);have qx:=mul_le_of_le_one_left (Ye x0.le (Ye s0 t0)) (by linarith : q<=1)
 have up:j+w<=(ρ+k+e)*x:=by
  have p:=Ar (show j<=(ρ/2)*x+k*x by nlinarith only[Au,a7,Gh,v]) q0;rw[Qr,<- W8] at p
  linarith [p.trans (Q7 le_rfl qx),Ar Gh p0.le,show q*(ρ/2)*x=c*x from rfl,show (ρ+k+e)*x=ρ*x+k*x+e*x by ring]
 have lo:(ρ-k-e)*x-30*(u*h+u*i)<=j+w:=by
  set a:=u*h;set b:=u*i;have p:=Ar Al q0;rw[mul_sub,<- W8] at p;have c0 : 0<=c:=Ye q0 (by linarith)
  have a5:x-20*a-10*b<=g:=(by nlinarith only[Gl,a6,eu,t0]);nlinarith only[(sub_le_sub le_rfl qx).trans p,show q*(ρ/2)*g=c*g from rfl,show c*x-20*c*a-10*c*b<=c*g by nlinarith only[a5,c0],show d*x-20*d*a<=d*l by nlinarith only[Gl,p0],a1,qp,cp,a0,c0,p0,r1,Ye u0 s0,Ye u0 t0,pe]
 have yx:y-x<=10*u*(s+t):=by nlinarith only[Sd,Td,eu,s0,m,sS,u0,show y-x=(s-h)*t+h*(t-i) by dsimp [x,y];ring]
 have hA:=Be.1 (ST.trans (by nlinarith only[eu,o,m] : 10*e*n*(s+t)<=10*(u*s+u*t)))
 have tt:|er-ρ*y|<=(k+e)*y+50*(u*s+u*t):=by rw[Be];constructor <;> nlinarith only[hA.1,hA.2,up,lo,Ye v.le (by linarith : 0<=y-x),show ρ*(y-x)<=10*(u*s+u*t) by nlinarith only[yx,v,r1,show 0<=u*(s+t) by positivity],xy,sS,tT,x0,r,u0]
 have dv:50*u<=f*(100*f*n):=by
  have p:e/ρ=ρ*(e/ρ^2):=(by field_simp [v.ne']);rw[show f*(100*f*n)=100*(f*f)*n by ring,a2]
  nlinarith only[show 50*(e/ρ)<=100*(e/ρ^2) by nlinarith only[p,r1,show 0<=e/ρ^2 by positivity],hn,show u=e/ρ*n from rfl]
 have:=tt.trans (show _<=100*f*y by nlinarith only[AS (show 50*u<=f*t by nlinarith only[dv,hT,z]) o,AS (show 50*u<=f*s by nlinarith only[dv,hS,z]) m,xl,a4,Ye o m,r,show y=s*t from rfl])
 rwa[show ρ*s*t=ρ*y by ring,show 100*f*s*t=100*f*y by ring]
set_option maxHeartbeats 600000 in
lemma JZ{n:ℕ}{ρ j o:J}(r0:0 < ρ)(r1:ρ<=1/4)(e0:0 < j)(es:j<=ρ/10^7)(e2:j/ρ<=ρ^2/10^7)(s:(0:J) < n)(en:(1000:J)<=j*n)(p0:0 < o)(p1:o<=1/2)(pg:ρ/2<=o)
  {W:A6 n} {i e:Ah n} (al:e<=i) (a8:∀ u v,i.Adj u v->u∈W/\v∈W) (ai:DE i e o j) (aj:Ey i e o j)
  (dn:∀ S T:A6 n,S⊆W->T⊆W->F S T->(ρ/10)*n<=#S->(ρ/10)*n<=#T->(1/2:J)*#S*#T<=Ay i S T)
  (am:∀ w∈W,(1-ρ/2)*n-46*((j/ρ)*n)<=Ac i w) {f:Fin n->ℕ}
  (hf:∀ w∈W,|(f w:J)-(ρ/2)*n|<=47*j*n)
  (a7:∀ w∈W,(((Ac e w-f w)+((f w-1)-Ac e w):ℕ):J)<=100*j*n) :
  ∃ l ≤ i,(∀ w∈W,(Ac l w-f w)+((f w-1)-Ac l w)=0)/\∀ v∈W,(#(symmDiff (A8 l v) (A8 e v)):J)<=6500*((j/ρ)*n):=by
 have er:j<=j/ρ:=(Zr r0).2 (by nlinarith only[r1,e0])
 let r (R:Ah n) (w:Fin n):=(Ac R w-f w)+((f w-1)-Ac R w);let t (R:Ah n):=∑ w∈W,r R w;let T (R:Ah n) (v:Fin n):=#(symmDiff (A8 R v) (A8 e v));have aq:(t e:J)<=100*j*n^2:=by rw[show (t e:J)=∑ w∈W,(r e w:J) by simp[t]];exact (Ax a7).trans (by nlinarith only[B8 W,show 0<=j*n by positivity])
 let B:=⌈6000*((j/ρ)*n)⌉₊;have Bl:(B:J)<=6001*((j/ρ)*n):=by linarith [Nat.ceil_lt_add_one (show 0<=6000*((j/ρ)*n) by positivity),show (1 : J)<=(j/ρ)*n by nlinarith only[en,er,s]]
 have aa:(B:J) < (ρ^2/40)*n:=by nlinarith only[show 6001*(j/ρ) < ρ^2/40 by nlinarith only[e2,r0],Bl,s]
 suffices ∀(k:ℕ) (R:Ah n),R<=i->t R=k->(∑ v:Fin n,T R v)+6*t R<=6*t e ->(∀ v∈W,T R v+2*r R v<=B+2+2*r e v)->(∀ v∈W,r R v<=r e v)->∃ l ≤ i,t l=0/\∀ v∈W,T l v<=B+2+2*r e v by
  obtain⟨l,ab,ad,Tf⟩:=this (t e) e al rfl (by simp[T]) (λ _ _=>by simp[T]) (λ _ _=>le_rfl)
  refine⟨l,ab,λ w hw=>by have h:=single_le_sum (f:=r l) (λ _ _=>Nat.zero_le _) hw;dsimp [r,t] at h ad;omega,λ v q=>by linarith [show (T l v:J)<=B+2+2*r e v by exact_mod_cast Tf v q,a7 v q,AS er s.le]⟩
 intro k;induction k using Nat.strong_induction_on with | h k ih=>
 intro R hR ao i1 i2 i3
 by_cases k0 : k=0;· exact⟨R,hR,by omega,λ v q=>by have:=i2 v q;omega⟩
 obtain⟨w,wW,wr⟩:∃ w∈W,1<=r R w:=by by_contra h;push Not at h;have : t R=0:=sum_eq_zero λ w hw=>(by have:=h w hw;omega);omega
 let Q:=W.filter λ v=>B<=T R v
 have hQ:(#Q:J)<=(ρ/10)*n:=by
  have h1:(#Q:J)*B<=6*t e:=by exact_mod_cast (by have:=(by rw[Ys,smul_eq_mul] : #Q*B=∑ _∈Q,B).trans_le ((Zl λ _ q=>(A0.1 q).2).trans (sum_le_sum_of_subset (Y6 _)));omega : #Q*B<=6*t e)
  exact le_of_mul_le_mul_right (by linarith [Ar (W1 (6000*((j/ρ)*n))) (CR #Q),show ((ρ/10)*n)*(6000*((j/ρ)*n))=600*j*n^2 by field_simp [r0.ne'];ring]) (by positivity : 0 < 6000*((j/ρ)*n))
 have sB (S:A6 n) (D:Fin n->A6 n) (hD:∀ a∈S,a∈W/\a∉Q/\#(D a)<=T R a):∑ a∈S,#(D a)<=#S*B:=(Zl λ a ha=>(hD a ha).2.2.trans (by by_contra h;exact (hD a ha).2.1 (A0.2 ⟨(hD a ha).1,by omega⟩) : T R a<=B)).trans_eq (by rw[Ys,smul_eq_mul])
 have fd (A:A6 n) (AW:A⊆W) (hA:(3*ρ/10)*n<=#A) (P:Fin n->Fin n->Prop)
   (hP:∀ d g:A6 n,d⊆A->F d g->j*n<=#d->j*n<=#g->(ρ/8)*n<=#g ->(0:J) < #d->(0:J) < #g->(1/2:J)*#d*#g<=Ay i d g->(0:J) < #((d ×ˢ g).filter λ p=>P p.1 p.2)):∃ x∈A,∃ y∈A,P x y:=by
  obtain⟨d,s1,c1⟩:=Yi (Nat.div_le_self #A 2);have:=Zn s1;have hh (X:A6 n) (hX:(#A:J)<=2*#X+1):(ρ/8)*n<=#X:=by nlinarith only[hA,hX,en,es,s]
  have g1:=hh d (by exact_mod_cast (by omega : #A<=2*#d+1));have g2:=hh (A\d) (by exact_mod_cast (by omega : #A<=2*#(A\d)+1))
  obtain⟨⟨x,y⟩,z⟩:=Zv.1 (J9.1 (hP d (A\d) s1 disjoint_sdiff_self_right (by nlinarith only[g1,es,s]) (by nlinarith only[g2,es,s]) g2
   (by nlinarith only[g1,r0,s]) (by nlinarith only[g2,r0,s])
   (dn d (A\d) (s1.trans AW) (Yq.trans AW) disjoint_sdiff_self_right (by nlinarith only[g1,r0,s]) (by nlinarith only[g2,r0,s]))))
  obtain⟨hp,ac⟩:=A0.1 z;exact⟨x,s1 (Dw.1 hp).1,y,Yq (Dw.1 hp).2,ac⟩
 have ak:∃ x y,x∉Q/\y∉Q/\i.Adj w x/\i.Adj w y/\i.Adj x y/\((f w+1<=Ac R w/\R.Adj w x/\R.Adj w y/\¬ R.Adj x y)\/(Ac R w+2<=f w/\¬ R.Adj w x/\¬ R.Adj w y/\R.Adj x y)):=by
  by_cases hi : f w+1<=Ac R w
  .
   let A:=A8 R w\Q;have AW:A⊆W:=λ _ hu=>(a8 _ _ (hR (Ad.1 (Ag.1 hu).1))).2;obtain⟨x,a1,y,a0,an,nR⟩:=fd A AW (by nlinarith only[show (Ac R w:J)<=#A+#Q from FM (A8 R w) Q,E6 (by omega : f w<=Ac R w),hQ,(Be.1 (hf w wW)).1,es,s])
    (λ a b=>i.Adj a b/\¬ R.Adj a b) λ d g s1 hd a6 a5 g2 q1 q2 eH=>by
     let E (P:Fin n->Fin n->Prop):=(d ×ˢ g).filter λ p=>P p.1 p.2;have h1:=HA d g i.Adj (λ a b=>(i.Adj a b/\¬ R.Adj a b)\/e.Adj a b) (λ a=>A8 R a\A8 e a)
      λ _ _ _ _ _ hq=>Ag.2 ⟨Ad.2 (by tauto),(hq <| Or.inr <| Ad.1 ·)⟩
     have h2:#(E λ a b=>(i.Adj a b/\¬ R.Adj a b)\/e.Adj a b)<=#(E λ a b=>i.Adj a b/\¬ R.Adj a b)+Ay e d g:=by dsimp [E,Ay,Ab];exact (AP λ _ hp=>by simp only[A0,BC] at hp ⊢;tauto).trans (Zw _ _)
     have dr:(Ay i d g:J)<=#(E λ a b=>i.Adj a b/\¬ R.Adj a b)+Ay e d g+#d*B:=by
      exact_mod_cast (show Ay i d g<=_ by dsimp [Ay,Ab];convert h1).trans
       (Qb h2 (sB d _ λ a ha=>⟨AW (s1 ha),(Ag.1 (s1 ha)).2,by dsimp [T];rw[symmDiff_def,sup_eq_union];exact AP W4⟩))
     have h4:=Wi (show (1/2 : J)<=1-o by linarith) eH (by positivity) (by linarith)
     rw[sub_mul,one_mul,show (1/2 : J)*(1/2*#d*#g)=1/4*(#d*#g) by ring] at h4
     suffices (0 : J) < #(E λ a b=>i.Adj a b/\¬ R.Adj a b) by convert this
     linarith [h4,show (#d:J)*B < 1/5*(#d*#g) by nlinarith only[show (B:J) < 1/5*#g by nlinarith only[aa,g2,r0,r1,s],q1],show j*#d*#g<=1/100*(#d*#g) by nlinarith only[show j<=1/100 by linarith,Wv q1 q2],ai.2 d g hd a6 a5,dr,Wv q1 q2]
   have wx:=Ad.1 (Ag.1 a1).1;have wy:=Ad.1 (Ag.1 a0).1;exact⟨x,y,(Ag.1 a1).2,(Ag.1 a0).2,hR wx,hR wy,an,Or.inl ⟨hi,wx,wy,nR⟩⟩
  .
   have lo:Ac R w+2<=f w:=by dsimp [r] at wr;omega
   let A:=(A8 i w\A8 R w)\Q;have AW:A⊆W:=λ _ hu=>(a8 _ _ (Ad.1 (Ag.1 (Ag.1 hu).1).1)).2;obtain⟨x,a1,y,a0,a9⟩:=fd A AW (by nlinarith only[show (Ac i w:J)<=#(A8 i w\A8 R w)+Ac R w from FM (A8 i w) (A8 R w),show (#(A8 i w\A8 R w) : J)<=#A+#Q from FM _ Q,E6 (by omega : Ac R w<=f w),am w wW,(Be.1 (hf w wW)).2,hQ,r1,e2,es,s])
    R.Adj λ d g s1 hd a6 a5 g2 q1 q2 eH=>by
     have dr:(Ay e d g:J)<=Ay R d g+#d*B:=by
      exact_mod_cast (HA d g e.Adj R.Adj (λ a=>A8 e a\A8 R a) λ _ _ _ _ h0 nR=>Ag.2 ⟨Ad.2 h0,nR ∘ Ad.1⟩).trans
       (Nat.add_le_add_left (sB d (λ a=>A8 e a\A8 R a) λ a ha=>⟨AW (s1 ha),(Ag.1 (s1 ha)).2,by dsimp [T];rw[symmDiff_def,sup_eq_union];exact AP Q3⟩) _)
     change (0:J) < Ay R d g;nlinarith only[Wi pg eH (by positivity) p0.le,aj.2 d g hd a6 a5,dr,show (B:J) < (ρ/5 : J)*#g by nlinarith only[aa,g2,r0],q1,Wv q1 q2,es,r0]
   have xs:=Ag.1 (Ag.1 a1).1;have ys:=Ag.1 (Ag.1 a0).1;exact⟨x,y,(Ag.1 a1).2,(Ag.1 a0).2,Ad.1 xs.1,Ad.1 ys.1,hR a9,Or.inr ⟨lo,xs.2 ∘ Ad.2,ys.2 ∘ Ad.2,a9⟩⟩
 obtain⟨x,y,xQ,yQ,wx,wy,xy,fl⟩:=ak;have z:=i.ne_of_adj xy;have a3:=(i.ne_of_adj wx).symm;have a2:=(i.ne_of_adj wy).symm;let m:=LG R w x y z a3 a2
 have nR:m<=i:=by
  rintro u v (⟨h,_⟩|⟨h,_⟩);· exact hR h
  simp only[CK] at h;split_ifs at h <;> subst_vars <;> simp at h <;> rcases h with rfl | rfl <;> first | exact wx | exact wy | exact xy | exact wx.symm | exact wy.symm | exact xy.symm
 have nb (v):A8 m v=symmDiff (A8 R v) (CK w x y v):=(by ext u;simp[Ad,mem_symmDiff,m,LG]);have a4 (v) (h1:v≠w) (h2:v≠x) (h3:v≠y):A8 m v=A8 R v:=by rw[nb];simp[CK,h1,h2,h3]
 have sw (a b c:Fin n) (h1:CK w x y a={b,c}) (h2:(R.Adj a b/\¬ R.Adj a c)\/(¬ R.Adj a b/\R.Adj a c)):Ac m a=Ac R a:=by change #(A8 m a)=#(A8 R a);rw[nb,h1];exact h2.elim (λ⟨h,s⟩=>JM (Ad.2 h) (s ∘ Ad.1)) (λ⟨s,h⟩=>by rw[Wf];exact JM (Ad.2 h) (s ∘ Ad.1))
 have re (v) (vw:v≠w):r m v=r R v:=by
  suffices Ac m v=Ac R v by dsimp [r];rw[this]
  by_cases hx : v=x;· subst hx;exact sw v w y (by simp[CK,a3]) (fl.imp (λ h=>⟨h.2.1.symm,h.2.2.2⟩) (λ h=>⟨(h.2.1 ·.symm),h.2.2.2⟩))
  by_cases hy : v=y;· subst hy;exact sw v w x (by simp[CK,a2,z.symm]) (fl.imp (λ h=>⟨h.2.2.1.symm,(h.2.2.2 ·.symm)⟩) (λ h=>⟨(h.2.2.1 ·.symm),h.2.2.2.symm⟩))
  change #(A8 m v)=#(A8 R v);rw[a4 v vw hx hy]
 have rw':r m w+1<=r R w:=by
  dsimp [r];rw[show Ac m w=#(symmDiff (A8 R w) {x,y}) by change #(A8 m w)=_;rw[nb];simp[CK]]
  rcases fl with ⟨hi,ah,ag,_⟩ | ⟨lo,af,ae,_⟩
  . rw[L0 z (Ad.2 ah) (Ad.2 ag)];dsimp [Ac,A8,A9] at hi ⊢;omega
  . rw[L1 z (af ∘ Ad.1) (ae ∘ Ad.1)];dsimp [Ac,A8,A9] at lo ⊢;omega
 have ap:t m+1<=t R:=(by dsimp [t];rw[<- add_sum_erase W (r m) wW,<- add_sum_erase W (r R) wW,Zb rfl λ v q=>re v (Yh.1 q).1,add_right_comm];exact Nat.add_le_add_right rw' _);have T2 (v):T m v<=T R v+2:=by dsimp [T];rw[nb];have : #(CK w x y v)<=2:=(by simp only[CK];split_ifs <;> simp[z,a3.symm,a2.symm]);exact (KZ _ _ _).trans (by omega)
 have Ts:∑ v:Fin n,T m v<=(∑ v:Fin n,T R v)+6:=by
  have h1:=Zl λ v (_:v∈(I:A6 n))=>show T m v<=T R v+if v∈({w,x,y} : A6 n) then 2 else 0 by
   split_ifs with q
   . exact T2 v
   . simp only[Zd,Z2,not_or] at q;dsimp [T];rw[a4 v q.1 q.2.1 q.2.2]
  rw[Yg,sum_ite_mem,univ_inter,Ys,smul_eq_mul] at h1;have:#({w,x,y}:A6 n)<=3:=(J8 _ _).trans (Nat.add_le_add_right card_le_two _);omega
 refine ih (t m) (by omega) m nR rfl (by omega) (λ v vW=>?_) (λ v vW=>?_)
 .
  by_cases vw : v=w;· subst vw;have:=T2 v;have:=i2 v vW;omega
  rw[re v vw]
  by_cases q : v=x\/v=y
  .
   have:T R v < B:=by rcases q with rfl | rfl <;> (by_contra h;exact (by assumption : _∉Q) (A0.2 ⟨vW,by omega⟩))
   have:=T2 v;have:=i3 v vW;omega
  .
   push Not at q;have:T m v=T R v:=by dsimp [T];rw[a4 v vw q.1 q.2]
   have:=i2 v vW;omega
 .
  by_cases vw : v=w;· subst vw;have:=i3 v vW;omega
  rw[re v vw];exact i3 v vW
set_option maxHeartbeats 600000 in
lemma HE{ρ i ξ:J}(g:0 < ρ)(m:ρ<=1/4)(j:0 < i)(a9:i<=ρ^4/10^7)(a4:0 < ξ)(l:ξ<=i/100) :∃ ao:ℕ,∀(n:ℕ),ao<=n ->∀(H:Af n),LW H ρ i ->
    let G:=H.m4;let U:=B5 G i;let G':=AR G U
    ∀(y:Z1 (Fin n)),y<=G' ->DE G' y (ρ/2) ξ ->Ey G' y (ρ/2) ξ ->(∀ v:Fin n,|(A9 y v:J)-(ρ/2)*(A9 G' v:J)|<=ξ*(n:J)) ->∃ a3:Z1 (Fin n),a3<=G/\(∀ u v,¬ (y.Adj u v/\a3.Adj u v))/\
     let a1:=Ei y a3
     (∀ w∈U,ρ*(A9 G w:J)+ξ*(n:J)-2<=(A9 a1 w:J)/\(A9 a1 w:J)<=ρ*(A9 G w:J)+ξ*(n:J))/\
     (∀ w∉U,max (ρ*(A9 G w:J)) ((ρ-20*i)*(n:J))<=(A9 a1 w:J)/\(A9 a1 w:J)<=ρ*(1-i)*(n:J)+ξ*(n:J))/\
     BJ a1 ρ (200*Y3 (i/ρ^2)):=by
 refine⟨max (⌈10^6/i^6⌉₊+1000) (⌈10/ξ⌉₊+10),?_⟩;intro n hn H ⟨Ub,Fb⟩ G U G' o al au lo ad;have n1:1000<=n:=We (by omega) ((Yp _ _).trans hn);have np : (0 : J) < n:=by exact_mod_cast (by omega : 0 < n)
 have nb:10^6/i^6<=n:=(W1 _).trans (E6 (b:=n) (by have:=(Yp _ _).trans hn;omega))
 have xn:(2:J)<=ξ*n:=by linarith [(Ze a4).1 ((W1 (10/ξ)).trans (E6 (b:=n) (by have:=(Yj _ _).trans hn;omega)))]
 have r2:ρ^2<=1/16:=(by nlinarith only[g,m]);have e2:i/ρ<=ρ^2/10^7:=by nlinarith only[(show i/ρ<=ρ^3/10^7 from (Ze g).2 (by linarith [show ρ^3/10^7*ρ=ρ^4/10^7 by ring])),g,m,r2]
 have es:i<=ρ/10^7:=(by nlinarith only[a9,g,m,r2]);have e1:i<=1/10^7:=by linarith
 have er:i<=i/ρ:=(Zr g).2 (by nlinarith only[m,j])
 have a8:ρ*((i/ρ)*n)=i*n:=(by rw[<- W8,mul_div_cancel₀ _ g.ne']);have en:(1000:J)<=i*n:=by nlinarith only[(Ze (Wn j 6)).1 nb,AS (pow_le_one₀ j.le (by linarith : i<=1) (n:=5)) (Ye j.le np.le)]
 let f9:=I.filter λ v:Fin n=>Ac G v=n-1;have FU:f9⊆U:=λ v r=>A0.2 ⟨Cz,by change (1-i)*n<=Ac G v;rw[(A0.1 r).2,Yf (by omega : 1<=n),Wh];linarith⟩
 have Fa (u) (z:u∈f9) (v) (uv:u≠v):G.Adj u v:=Ad.1 ((eq_of_subset_of_card_le (λ _ hx=>Yh.2 ⟨(G.ne_of_adj (Ad.1 hx)).symm,Cz⟩:A7 G u⊆I.erase u)
   (by rw[Zm Cz,Y2,Zt];exact (A0.1 z).2.ge)).symm ▸ Yh.2 ⟨uv.symm,Cz⟩)
 have Uc:(#(I\U):J)<=10*i*n:=(by rw[B0 (Y6 _),Y2,Zt];linarith);let U':=I.filter λ w:Fin n=>w∉U/\n-20*((i/ρ)*n)<=Ac G w;let W:=U∪U'
 have Wd (w) (q:w∈W):n-20*((i/ρ)*n)<=Ac G w:=(BC.1 q).elim (λ h=>by nlinarith only[(A0.1 h).2,er,j,np]) (λ h=>(A0.1 h).2.2)
 have Wc:(#(I\W):J)<=10*i*n:=(Bf (J1 Subset.rfl W4)).trans Uc;let tL:=⌈(ρ-20*i)*n⌉₊;have ai : 0<=(ρ-20*i)*n:=by nlinarith only[g,es,np]
 choose Sw Sws Swc using λ(w:Fin n) (_:w∈I\W)=>Yi (s:=f9\A8 o w) (n:=tL-Ac o w) (by
  have:tL<=#(f9\A8 o w)+Ac o w:=by exact_mod_cast (by change (tL:J)<=_+(#(A8 o w) : J);linarith [FM f9 (A8 o w),Nat.ceil_lt_add_one ai] : (tL:J)<=#(f9\A8 o w)+Ac o w)
  omega)
 let R':Ah n:=⟨λ u v=>(∃ z:u∈I\W,v∈Sw u z)\/(∃ r:v∈I\W,u∈Sw v r),⟨λ _ _ h=>h.symm⟩,⟨λ u h=>by rcases h with ⟨z,hm⟩ | ⟨z,hm⟩ <;> exact (Ag.1 z).2 (Zg _ (FU (Ag.1 (Sws u z hm)).1))⟩⟩
 have Rl:R'<=G:=by have hG (u) (z:u∈I\W) (v) (hm:v∈Sw u z):G.Adj u v:=(Fa v (Ag.1 (Sws u z hm)).1 u λ e=>(Ag.1 z).2 (Zg _ (e ▸ FU (Ag.1 (Sws u z hm)).1))).symm;exact λ u v h=>h.elim (λ⟨z,hm⟩=>hG u z v hm) (λ⟨r,hm⟩=>(hG v r u hm).symm)
 have Rd (u v):¬ (o.Adj u v/\R'.Adj u v):=λ⟨h1,h2⟩=>h2.elim (λ⟨z,hm⟩=>(Ag.1 (Sws u z hm)).2 (Ad.2 h1)) (λ⟨r,hm⟩=>(Ag.1 (Sws v r hm)).2 (Ad.2 h1.symm))
 have Ro (w) (q:w∈I\W):Ac R' w=tL-Ac o w:=by change #(A8 R' w)=_;rw[show A8 R' w=Sw w q by ext v;simp only[Ad,R'];exact⟨λ h=>h.elim (·.2) (λ⟨r,hm⟩=>Zc (Zg _ (FU (Ag.1 (Sws v r hm)).1)) (Ag.1 q).2),(Or.inl ⟨q,·⟩)⟩,Swc w q]
 have Ri (w) (q:w∈W):(Ac R' w:J)<=10*i*n:=(Bf (show A8 R' w⊆I\W from λ _ r=>(Ad.1 r).elim (λ⟨hw',_⟩=>Zc q (Ag.1 hw').2) (·.1))).trans Wc;let Hb:Ah n:=⟨λ u v=>G.Adj u v/\u∈W/\v∈W/\¬ o.Adj u v,⟨λ _ _ ⟨a,b,c,d⟩=>⟨a.symm,c,b,(d ·.symm)⟩⟩,⟨λ u ⟨h,_⟩=>G.loopless.irrefl u h⟩⟩;let x:J:=(ρ/2)/(1-ρ/2);have p0:0 < x:=Qq (by positivity) (by linarith);have p1 : x<=1/2:=(Ze (by linarith)).2 (by linarith)
 have pg:ρ/2<=x:=(Zr (by linarith)).2 (by nlinarith only[g,m]);have pr : x<=ρ:=(Ze (by linarith)).2 (by nlinarith only[g,m])
 have pi:(1-x)*(ρ/2)+x=ρ:=by have h1 : (2-ρ : J)≠0:=(by linarith);dsimp [x];field_simp [h1];ring
 have aW (w) (q:w∈W):|(Ac o w:J)-(ρ/2)*n|<=16*i*n:=by
  have h1:(Ac G w:J)-10*i*n<=Ac G' w:=by change (#(A8 G w):J)-_<=#(A8 G' w);linarith [(Bf (show A8 G w\A8 G' w⊆I\U from λ _ r=>Ag.2 ⟨Cz,λ h=>(Ag.1 r).2 (Ad.2 ⟨Ad.1 (Ag.1 r).1,Or.inr h⟩)⟩)).trans Uc,FM (A8 G w) (A8 G' w)]
  have hl:=Ar (by linarith only[Wd w q,h1] : (n:J)-20*((i/ρ)*n)-10*i*n<=Ac G' w) (by linarith only[g] : 0<=ρ/2)
  rw[show ρ/2*((n:J)-20*((i/ρ)*n)-10*i*n)=ρ/2*n-10*(i*n)-5*(ρ*(i*n)) by field_simp [g.ne'];ring] at hl
  rw[Be];constructor <;> nlinarith only[(Be.1 (ad w)).1,(Be.1 (ad w)).2,hl,Ar (Hy G' w) (by linarith only[g] : 0<=ρ/2),l,m,show 0 < i*n by positivity,np]
 have bW (w) (q:w∈W):(1-ρ/2)*n-46*((i/ρ)*n)<=Ac Hb w/\(Ac Hb w:J)<=(1-ρ/2)*n+16*i*n:=by
  have cu:(Ac Hb w:J)+Ac o w<=Ac G w:=by exact_mod_cast ((Zj ((AO (s:=A8 Hb w) (t:=A8 o w)).2 λ _ h1 h2=>(Ad.1 h1).2.2.2 (Ad.1 h2))).symm.trans_le (AP (Wg (λ _ r=>Ad.2 (Ad.1 r).1) (λ _ r=>Ad.2 (al (Ad.1 r)).1))) : Ac Hb w+Ac o w<=Ac G w)
  have cl:(Ac G w:J)-10*i*n<=(Ac Hb w:J)+Ac o w:=by change (#(A8 G w):J)-_<=(#(A8 Hb w):J)+#(A8 o w);linarith only[(Bf (show A8 G w\(A8 Hb w∪A8 o w)⊆I\W from λ v r=>Ag.2 ⟨Cz,λ ae=>(Ag.1 r).2 (if ha:o.Adj w v then Zp _ (Ad.2 ha) else Zg _ (Ad.2 ⟨Ad.1 (Ag.1 r).1,q,ae,ha⟩))⟩)).trans Wc,FM (A8 G w) (A8 Hb w∪A8 o w),BF (A8 Hb w) (A8 o w)]
  have ha:=Be.1 (aW w q);exact⟨by nlinarith only[cl,Wd w q,ha.2,er,np],by linarith only[cu,Hy G w,ha.1]⟩
 let val (w:Fin n):J:=ρ*Ac G w+ξ*n-Ac o w-Ac R' w;let f (w:Fin n):ℕ:=⌊val w⌋₊
 have hf (w) (q:w∈W):|(f w:J)-(ρ/2)*n|<=47*i*n:=by have ha:=Be.1 (aW w q);have a5:(ρ/2)*n-46*i*n<=val w:=(by dsimp [val];nlinarith only[Wd w q,Ri w q,a8,ha.2,g,a4,j,np]);rw[Be];constructor <;> linarith only[a5,en,Wt (by nlinarith only[a5,g,es,np] : 0<=val w),Yu (val w),show val w<=(ρ/2)*n+17*i*n by dsimp [val];nlinarith only[Hy G w,ha.1,CR (Ac R' w),l,g,j,np]]
 obtain⟨k,a6,an,_,ag,ah⟩:=GH Hb Hb le_rfl p0.le (by linarith) j (by linarith) ∅ (by simp) nb (by omega)
 rw[inf_eq_left.2 a6] at ag ah
 have sp (A B:A6 n) (hA:A⊆W) (hB:B⊆W):(Ay Hb A B:J)+Ay o A B=Ay G A B:=by
  let P (K:Ah n):=(A ×ˢ B).filter λ p=>K.Adj p.1 p.2;have eq (K):Ay K A B=#(P K):=Z8 card (filter_congr_decidable ..);have hd:F (P Hb) (P o):=AO.2 λ _ h1 h2=>by simp only[P,A0] at h1 h2;exact h1.2.2.2.2 h2.2
  have z:P Hb∪P o=P G:=(by ext ⟨a,b⟩;simp only[P,BC,A0,Dw,Hb];exact⟨λ h=>h.elim (λ h1=>⟨h1.1,h1.2.1⟩) (λ h2=>⟨h2.1,(al h2.2).1⟩),λ⟨⟨ha,hb⟩,hG⟩=>if hR : o.Adj a b then Or.inr ⟨⟨ha,hb⟩,hR⟩ else Or.inl ⟨⟨ha,hb⟩,hG,hA ha,hB hb,hR⟩⟩);exact_mod_cast (by rw[eq,eq,eq,<- Zj hd,z] : Ay Hb A B+Ay o A B=Ay G A B)
 have r0 (w) (q:w∈W):(((Ac k w-f w)+((f w-1)-Ac k w):ℕ):J)<=100*i*n:=by
  have hd:|(Ac k w:J)-f w|<=95*i*n:=by rw[Be];constructor <;> nlinarith only[(Be.1 (an w)).1,(Be.1 (an w)).2,(Be.1 (hf w q)).1,(Be.1 (hf w q)).2,show x*((1-ρ/2)*n)=(ρ/2)*n by dsimp [x];rw[<- W8,div_mul_cancel₀ _ (by linarith)],p1,pr,a8,j,np,Ar (bW w q).1 p0.le,Ar (bW w q).2 p0.le,show 0<=(i/ρ)*n by positivity]
  by_cases gt : f w<=Ac k w
  . rw[Nat.sub_eq_zero_of_le (by omega : f w-1<=Ac k w),add_zero,Yf gt];linarith only[(Be.1 hd).2,en]
  . rw[Nat.sub_eq_zero_of_le (by omega : Ac k w<=f w),zero_add];exact (E6 (by omega : f w-1-Ac k w<=f w-Ac k w)).trans (by rw[Yf (by omega)];linarith only[(Be.1 hd).1,en])
 have dn (S T:A6 n) (SW:S⊆W) (TW:T⊆W) (hd:F S T) (hS:(ρ/10)*n<=#S) (hT:(ρ/10)*n<=#T):(1/2:J)*#S*#T<=Ay Hb S T:=by nlinarith only[Iy G S T (20*((i/ρ)*n)) λ a ha=>Wd a (SW ha),show 20*((i/ρ)*n)<=(1/4 : J)*#T by nlinarith only[e2,hT,g,m,np],au.2 S T hd (by nlinarith only[hS,l,es,np]) (by nlinarith only[hT,l,es,np]),Hz G' S T,sp S T SW TW,g,m,l,e1,CR #S,Ye (CR #S) (CR #T)]
 obtain⟨a0,a2,ar,Tf⟩:=JZ g m j es e2 np en p0 p1 pg a6 (λ _ _ h=>⟨h.2.1,h.2.2.1⟩) ag ah dn (λ w q=>(bW w q).1) hf r0;let Rg:=CS R' a0;let Rr:=CS o Rg;have d1 {K:Ah n} (hK:K<=Hb) (u v):¬ (R'.Adj u v/\K.Adj u v):=λ⟨h1,h2⟩=>h1.elim (λ⟨z,_⟩=>(Ag.1 z).2 (hK h2).2.1) (λ⟨r,_⟩=>(Ag.1 r).2 (hK h2).2.2.1);have d2 {K:Ah n} (hK:K<=Hb) (u v):¬ (o.Adj u v/\(CS R' K).Adj u v):=λ⟨h1,h2⟩=>h2.elim (λ h=>Rd u v ⟨h1,h⟩) (λ h=>(hK h).2.2.2 h1);have dr (v):Ac Rr v=Ac o v+Ac R' v+Ac a0 v:=by rw[JO (d2 a2),JO (d1 a2)];omega
 have ro (w) (q:w∉W):Ac a0 w=0:=Jf.2 (Zx.2 λ _ r=>q (a2 (Ad.1 r)).2.1)
 have rW (w) (q:w∈W):ρ*(Ac G w:J)+ξ*n-2<=Ac Rr w/\(Ac Rr w:J)<=ρ*Ac G w+ξ*n:=by
  have h0:=ar w q;have aq : 1<=f w:=by exact_mod_cast (show (1 : J)<=f w by nlinarith only[(Be.1 (hf w q)).1,g,es,en,np])
  have f1:(f w:J)<=val w:=Wt (by by_contra h;push Not at h;have : f w=0:=Nat.floor_eq_zero.2 (by linarith);omega)
  have f2:=Yu (val w);have hc : (Ac Rr w:J)=(Ac o w:J)+Ac R' w+Ac a0 w:=(by exact_mod_cast dr w);have hl:(f w:J)-1<=Ac a0 w:=by have h:=E6 (by omega : f w-1<=Ac a0 w);rwa[Yf aq,Wh] at h
  dsimp [val] at f1 f2;exact⟨by linarith only[f2,hc,hl],by linarith only[f1,hc,E6 (by omega : Ac a0 w<=f w)]⟩
 refine⟨Rg,λ _ _ h=>h.elim (Rl ·) λ h=>(a2 h).1,d2 a2,λ w q=>rW w (Zg _ q),?_,?_⟩
 .
  intro w ac;have aj:(Ac G w:J) < (1-i)*n:=by by_contra h;exact ac (A0.2 ⟨Cz,by linarith only[h]⟩)
  by_cases a7 : w∈U'
  .
   obtain⟨a5,ap⟩:=rW w (Zp _ a7);have : (ρ-20*i)*n<=ρ*Ac G w:=by nlinarith only[(A0.1 a7).2.2,a8,g]
   exact⟨max_le (by linarith only[a5,xn]) (by linarith only[a5,xn,this]),by nlinarith only[ap,aj,g]⟩
  .
   have wo:w∈I\W:=Ag.2 ⟨Cz,λ h=>(BC.1 h).elim ac a7⟩;have lt:(Ac G w:J) < n-20*((i/ρ)*n):=by by_contra h;exact a7 (A0.2 ⟨Cz,ac,by linarith only[h]⟩)
   change max _ _<=(Ac Rr w:J)/\(Ac Rr w:J)<=_;rw[show Ac Rr w=max (Ac o w) tL by rw[dr w,Ro w wo,ro w (Ag.1 wo).2];omega,Nat.cast_max]
   exact⟨(max_le (by nlinarith only[lt,a8,g]) le_rfl).trans ((W1 _).trans (Yj _ _)),max_le ((sub_le_iff_le_add'.1 (Be.1 (ad w)).2).trans (Q7 ((Ar (We (Bf λ _ z=>Ad.2 (Ad.1 z).1 : (Ac G' w:J)<=Ac G w) aj.le) (by linarith only[g] : 0<=ρ/2)).trans (by rw[W8];nlinarith only[g,show (0 : J)<=(1-i)*n by nlinarith only[e1,np]])) le_rfl)) (by nlinarith only[Nat.ceil_lt_add_one ai,m,en,a4,np])⟩
 let R₀':=CS o (CS R' k);let sq:=Y3 (i/ρ^2);let α:=6500*(i/ρ^2);have af:i<=sq:=by simpa[Qc j.le] using Js ((Zr (Yl g)).2 (by nlinarith only[j,e1,r2] : i^2*ρ^2<=i))
 have dW (A:A6 n):(#(A\(A∩W)):J)<=10*i*n:=(Bf λ _ r=>Ag.2 ⟨Cz,λ ae=>(Ag.1 r).2 (AX.2 ⟨(Ag.1 r).1,ae⟩)⟩).trans Wc;have Ws (A:A6 n):(#A:J)-#(A∩W)<=10*i*n:=by rw[<- B0 CW];exact dW A
 have q0:BJ R₀' ρ (100*sq):=by
  have all (S T:A6 n) (hd:F S T) (hS:100*sq*n<=#S) (hT:100*sq*n<=#T):|(Ay R₀' S T:J)-ρ*#S*#T|<=100*sq*#S*#T:=by
   let S':=S∩W;let T':=T∩W;have hd':F S' T':=hd.mono CW CW;have ab:i*n<=#S':=(by nlinarith only[hS,Ws S,af,np]);have aa:i*n<=#T':=by nlinarith only[hT,Ws T,af,np]
   have xS:ξ*n<=#S':=(by nlinarith only[ab,l,j,np]);have xT:ξ*n<=#T':=by nlinarith only[aa,l,j,np]
   have ST:|(Ay R₀' S T:J)-Ay R₀' S' T'|<=10*i*n*(#S+#T):=by obtain⟨l1,l2⟩:=Lj R₀' (CW (s₁:=S) (s₂:=W)) (CW (s₁:=T) (s₂:=W));rw[Be];constructor <;> nlinarith only[l1,l2,dW S,dW T,j,np,CR #S,CR #T]
   have er':(Ay R₀' S' T':J)=Ay o S' T'+Ay k S' T':=by
    have h0:Ay R' S' T'=0:=Jf.2 (Zx.2 λ p hp=>by simp only[A0] at hp;exact hp.2.elim (λ⟨ha,_⟩=>(Ag.1 ha).2 (AX.1 (Dw.1 hp.1).1).2) (λ⟨hb,_⟩=>(Ag.1 hb).2 (AX.1 (Dw.1 hp.1).2).2))
    exact_mod_cast (by rw[K8 (d2 a6),K8 (d1 a6),h0,zero_add] : Ay R₀' S' T'=_)
   rw[er'] at ST
   have Gv:(Ay G S' T':J)-10*i*n*#T'<=Ay G' S' T'/\(Ay G' S' T':J)<=Ay G S' T':=by
    let Q (K:Ah n):=(S' ×ˢ T').filter λ p=>K.Adj p.1 p.2;have hs:Q G'⊆Q G:=λ _ hp=>A0.2 ⟨(A0.1 hp).1,(A0.1 hp).2.1⟩
    have hl:(Ay G S' T':J)-Ay G' S' T'<=(#(I\U):J)*#T':=by change (#(Q G):J)-#(Q G')<=_;rw[<- B0 hs];exact (Bf (B:=(I\U) ×ˢ T') λ _ h=>by simp only[Q,Ag,A0,Dw] at h ⊢;exact⟨⟨Cz,λ ha=>h.2 ⟨h.1.1,h.1.2,Or.inl ha⟩⟩,h.1.1.2⟩).trans_eq (by simp[Yx])
    exact⟨by nlinarith only[hl,Uc,CR #T'],Bf hs⟩
   have ak:=ag.2 S' T' hd' ab aa;have am:=ah.2 S' T' hd' ab aa;rw[show (Ay Hb S' T':J)=Ay G S' T'-Ay o S' T' by linarith only[sp S' T' BY BY]] at ak am
   exact L2 g m j a4 l np p0 p1 pi (J2 _) (Q0 (by positivity)) af (CR _) (CR _) (Bf CW) (Bf CW) (Ws S) (Ws T) hS hT ST
    (Iy G S' T' (20*((i/ρ)*n)) λ a ha=>Wd a (AX.1 ha).2) (Hz G S' T') Gv.1 Gv.2 (au.2 S' T' hd' xS xT) (lo.2 S' T' hd' xS xT) ak am
  exact⟨λ S T hd hS hT=>by linarith only[(Be.1 (all S T hd hS hT)).1],λ S T hd hS hT=>by linarith only[(Be.1 (all S T hd hS hT)).2]⟩
 have df (v:Fin n):((#(A8 R₀' v\A8 Rr v)+#(A8 Rr v\A8 R₀' v):ℕ):J)<=α*n:=by
  refine (E6 (show #(A8 R₀' v\A8 Rr v)+#(A8 Rr v\A8 R₀' v)<=#(symmDiff (A8 a0 v) (A8 k v)) by
   rw[symmDiff_def,sup_eq_union,Zj (AO.2 λ _ h1 h2=>(Ag.1 h1).2 (Ag.1 h2).1)]
   dsimp [R₀',Rr,Rg];exact (Qb (AP (JN o R' k a0 v)) (AP (JN o R' a0 k v))).trans_eq (Qd _ _))).trans ?_
  by_cases r : v∈W
  . refine (Tf v r).trans (by dsimp [α];nlinarith only[show i/ρ<=i/ρ^2 by rw[show i/ρ^2=(i/ρ)/ρ by ring];exact (Zr g).2 (by nlinarith only[m,show 0<=i/ρ by positivity]),np])
  .
   rw[show symmDiff (A8 a0 v) (A8 k v)=∅ from Zx.2 λ _ z=>
    (mem_symmDiff.1 z).elim (λ⟨h,_⟩=>r (a2 (Ad.1 h)).2.1) (λ⟨h,_⟩=>r (a6 (Ad.1 h)).2.1),Jv,Qv];positivity
 refine BZ (Co (by positivity) (by positivity) q0 df) ?_
 have:α<=(100*sq)^2:=by rw[mul_pow,Jj (by positivity)];dsimp [α];nlinarith only[Qj j.le (Yd ρ)]
 linarith only[show Y3 α<=100*sq by simpa[Qc (by positivity : 0<=100*sq)] using Js this]
lemma E7{n}(H:Af n){R:Ah n}(j:R<=H.m4)(w:Fin n):#(H.m3 w∩Bw R)=Ac R w:=(J3 (λ u _=>({w,u}:A6 n)) (λ _ f=>AX.2 ⟨A0.2 ⟨(j (Ad.1 f)).2,Zu _ _⟩,Bz.2 (Ad.1 f)⟩)
 (λ _ d _ _=>K7 (R.ne_of_adj (Ad.1 d)).symm)
 (λ _ i=>by
  obtain⟨g,e⟩:=AX.1 i;obtain⟨a,b,rfl,c⟩:=AY.1 e
  exact (Zd.1 (A0.1 g).2).elim (λ h=>⟨b,Ad.2 (h ▸ c),h ▸ rfl⟩) (λ h=>⟨a,Ad.2 (Z2.1 h ▸ c.symm),Z2.1 h ▸ Wf _ _⟩))).symm
lemma I2{n}(H:Af n)(w:Fin n)(b:1<=n)(S:Cj n)(i:S⊆H.m3 w)(f:F (H.m3 w∩Bw H.m4) S)(d:ℕ)(g:∀ e∈S,d+1<=#e):(Ac H.m4 w:J)+d*#S<=n-1:=by
 have c:=(sum_le_sum_of_subset (Wg (CW (s₂:=Bw H.m4)) i)).trans (H.m9 w);rw[Qh f] at c
 have k:Ac H.m4 w<=∑ e∈H.m3 w∩Bw H.m4,(#e-1):=by rw[<- E7 H le_rfl w];exact (by simp : #(H.m3 w∩Bw H.m4)=∑ _∈_,1).trans_le (Zl λ e a=>by have:=H.card_ge_two e (A0.1 (AX.1 a).1).1;omega)
 have j:d*#S<=∑ e∈S,(#e-1):=(by rw[Ys,smul_eq_mul,Y8] : d*#S=∑ _∈S,d).trans_le (Zl λ e a=>by have:=g e a;omega)
 have h:=E6 (by omega : Ac H.m4 w+d*#S<=n-1)
 rwa[J5,Ji,Yf b,Wh] at h
lemma FH{g:ℕ}{ρ z β r:J}(a6:2<=g)(i:0 < ρ)(f:ρ<=1/4)(a4:0 < z)(a3:z<=1/4)(p:0 < β)(t:β<=1/4)(a2:0 < r)(l:r<=β/20)(x:1/ρ<=(g:J)) :∃ a1:ℕ,∀(n:ℕ),a1<=n ->∀(H:Af n) (c:Z1 (Fin n)),
    let G:=H.m4;let U:=B5 G z;let v:=AR G U
    c<=G ->
    (∀ w∈U,(A9 c w:J)<=ρ*(A9 G w:J)+r*(n:J)) ->
    ((∀ w:Fin n,ρ*(A9 G w:J)-r*(n:J)<=(A9 c w:J)/\(A9 c w:J)<=(ρ+r)*(n:J))\/(3*ρ<=z/\c<=v/\∀ w:Fin n,|(A9 c w:J)-ρ*(A9 v w:J)|<=r*(n:J))) ->
    let j:O (O (Fin n)):=(H.edges.filter (λ e=>#e<=g))\Aj c
    ∃ d:Fin n->ℕ,
     let H':C5 n:=⟨H.sub j (Yq.trans (Zh _ _)),d⟩
     (∀ w∈U,d w<=(n-3)-H.deg w)/\
     (∀ w:Fin n,(1-ρ)*((n:J)-1-β*(n:J))<=(H'.deg w:J)/\(H'.deg w:J)<=(1-ρ)*((n:J)-1+β*(n:J))):=by
 refine⟨⌈1000/(β*ρ)⌉₊+100,?_⟩;let _:=And.intro a4 (And.intro a3 a2);intro n hn H q G U v Rl RU y Hr;have np:(0:J) < n:=by exact_mod_cast (by omega : 0 < n)
 have hm:=(Ze (Wv p i)).1 ((W1 (1000/(β*ρ))).trans (E6 (b:=n) (by omega : ⌈1000/(β*ρ)⌉₊<=n)))
 have bn:(1000:J)<=β*n:=by nlinarith only[hm,Wv p np,f,show (n:J)*(β*ρ)=(β*n)*ρ by ring]
 have rn:(1000:J)<=ρ*n:=by nlinarith only[hm,Wv i np,t,show (n:J)*(β*ρ)=(ρ*n)*β by ring]
 let m (w):=H.m3 w
 have ng (w):2*(#(m w\Bw G):J)+Ac G w<=n-1:=by
  have h:=I2 H w (by omega) (m w\Bw G) Yq (disjoint_sdiff_self_right.mono_left BY) 2 λ e o=>by
   have a0:=(A0.1 (Ag.1 o).1).1;have : #e≠2:=λ h2=>by obtain⟨a,b,a7,rfl⟩:=card_eq_two.1 h2;exact (Ag.1 o).2 (Bz.2 ⟨a7,a0⟩)
   have:=H.card_ge_two e a0;omega
  push_cast at h;linarith
 have sp (w):(#(m w\Bw q):J)=(Ac G w-Ac q w)+#(m w\Bw G):=by have h1:=Y1 (m w) (Bw q);have h2:=Y1 (m w) (Bw G);rw[E7 H Rl w] at h1;rw[E7 H (le_rfl:G<=H.m4) w] at h2;linarith [show (#(m w\Bw q) : J)+Ac q w=(Ac G w:J)+#(m w\Bw G) by exact_mod_cast (by omega : _=_)]
 have ub (w):(#(m w\Bw q):J)<=(1-ρ)*(n-1)+r*n:=by
  have Gl:(Ac G w:J)<=n-1:=(by linarith [ng w,CR #(m w\Bw G)]);rcases y with hA | ⟨a5,_,hB⟩;· nlinarith only[sp w,ng w,(hA w).1,f,Gl]
  have Bl:=(Be.1 (hB w)).1
  by_cases wU : w∈U
  .
   rw[show A9 v w=A9 G w by change #(A8 v w)=#(A8 G w);congr 1;ext u;simp only[Ad,v,AR];exact⟨(·.1),(⟨·,Or.inl wU⟩)⟩] at Bl
   nlinarith only[sp w,ng w,Bl,f,Gl]
  .
   have Gh:(Ac G w:J) < (1-z)*n:=by by_contra h;exact wU (A0.2 ⟨Cz,by linarith⟩)
   nlinarith only[sp w,ng w,show (Ac G w:J)-Ac q w<=(1-ρ)*Ac G w+ρ*(1-z)*n+r*n by nlinarith only[Bl,Gh,CR (Ac v w),i],Ar Gh.le (show 0<=1/2-ρ by linarith),a5,rn,i,f,np]
 let k:=⌊(1-ρ)*((n:J)-1)-β*n/2⌋₊;let s:=H.sub Hr (Yq.trans (Zh _ _));let d (w):=k-s.deg w;have kl:(k:J)<=(1-ρ)*(n-1)-β*n/2:=Wt (by nlinarith only[f,p,t,bn,np])
 have kg:(1-ρ)*(n-1)-β*n/2-1 < k:=Yu _;refine⟨d,λ w wU=>?_,λ w=>?_⟩
 .
  by_cases lt : s.deg w < k
  .
   let Lg:=(m w).filter λ e=>g < #e;have ll:=I2 H w (by omega) Lg (Zh _ _) (AO.2 λ _ h1 h2=>by obtain⟨a,b,rfl,a8⟩:=AY.1 (AX.1 h1).2;have:=Yr (G.ne_of_adj a8);have:=(A0.1 h2).2;omega) g λ _ o=>by have:=(A0.1 o).2;omega
   have Hr':(H.deg w:J)<=s.deg w+Ac q w+#Lg:=by
    exact_mod_cast ((AP (show m w⊆s.m3 w∪(m w∩Bw q)∪Lg from λ e o=>by
     by_cases sm : #e<=g;· by_cases hR : e∈Bw q;exact Zg _ (Zp _ (AX.2 ⟨o,hR⟩));exact Zg _ (Zg _ (A0.2 ⟨Ag.2 ⟨A0.2 ⟨(A0.1 o).1,sm⟩,hR⟩,(A0.1 o).2⟩))
     exact Zp _ (A0.2 ⟨o,by omega⟩))).trans ((Zw _ _).trans (Nat.add_le_add_right ((Zw _ _).trans (Nat.add_le_add_left (E7 H Rl w).le _)) _)))
   suffices (k-s.deg w)+H.deg w<=n-3 by dsimp [d];omega
   refine J6 (α:=J).1 ?_;rw[J5,Yf lt.le,Yf (by omega : 3<=n),Qz]
   nlinarith only[kl,Hr',RU w wU,show (#Lg:J)<=ρ*(n-1-Ac G w) by nlinarith only[ll,(Ze i).1 x,i,CR #Lg],l,bn,np]
  . dsimp [d];omega
 .
  have bl:(s.deg w:J)<=(1-ρ)*(n-1)+r*n:=(Bf λ _ o=>by obtain⟨hB,hw⟩:=A0.1 o;obtain⟨sm,nR⟩:=Ag.1 hB;exact Ag.2 ⟨A0.2 ⟨(A0.1 sm).1,hw⟩,nR⟩).trans (ub w)
  dsimp [C5.deg];rw[show s.deg w+d w=max k (s.deg w) by dsimp [d];omega,Nat.cast_max]
  exact⟨(show (1-ρ)*(n-1-β*n)<=k by nlinarith only[kg,f,bn]).trans (Yp _ _),max_le (by nlinarith only[kl,f,bn]) (by nlinarith only[bl,l,f,bn,np])⟩
abbrev Cs n:=O (A6 n)
abbrev HZ{n}:=@AR n
abbrev Gi{n k}:=@Bk n k
abbrev Dv{a}:=@Aq a
section
variable {a b:Type*} {n k:ℕ} {s t:O a} {x:a}
lemma Ae{p}[Zs p]:x∈s.filter p↔x∈s/\p x:=Y
abbrev AE{p}[Zs p](h:x∈s.filter p):=(Ae.1 h).1
lemma BS[Z5 b]{f:a->O b}{y}:y∈s.biUnion f↔∃ z∈s,y∈f z:=Zk
lemma By:F s t↔∀ ⦃z⦄,z∈s->z∉t:=Za
lemma DF:F s t↔∀ ⦃z⦄,z∈t->z∉s:=J7
lemma C2{p}[Zs p]:s.filter p⊆s:=Zh _ _
abbrev DH(h:s⊆t):=Zf h
abbrev LC(c:x∈s)(d:#s<=1):=(eq_of_subset_of_card_le (Wk.2 c) (by simpa)).symm
abbrev Ge{u v w:J}(h:u<=v)(c:0<=w):=Zi h c
abbrev KA(u:A6 n):=(Yv u).trans_eq (Zt n)
lemma GG(u:A6 n):#(I\u)+#u=n:=by rw[Zn (Y6 u),Y2,Zt]
lemma Gc{u v:ℕ}(h:u<=v):(u:J)<=v:=J6.2 h
abbrev II{u v:ℕ}(h:(u:J)<=v):=J6.1 h
abbrev E3(u:ℕ):(0:J)<=u:=Y7 u
abbrev EB{u v:J}(d:0<=u)(c:0<=v):=Ye d c
lemma Dd[W2 a]:x∈(I:O a):=Z0 x
lemma IM:s=∅↔∀ y,y∉s:=Zx
lemma ET(y:J)(c:0 < y):∃ z,0 < z/\z<=y:=⟨y,c,le_rfl⟩
lemma IJ(y:ℕ):∃ z,y<=z:=⟨y,le_rfl⟩
lemma IN{u v:J}(c:0 < v)(h:⌈u/v⌉₊<=k):u<=v*k:=by have:=(Ze c).1 ((W1 _).trans (Gc h));linarith only[this]
abbrev H1{u v:J}(c:0<=v)(h:u<=v^2):=(Js h).trans_eq (Qc c)
lemma Kv{c:Fin k->A6 n}{U S:A6 n}{q:J}(e:(#U:J)<=q->CE c U)(d:q < #U->Gi c U S) :Gi c U S:=if h : (#U:J)<=q then DP (e h) else d (lt_of_not_ge h)
variable [Z5 a]
abbrev C9:=@Y0 a _ s t x
abbrev BW(h:x∈s\t):=(C9.1 h).1
abbrev C3(h:x∈s\t):=(C9.1 h).2
abbrev Cq:=@Y9 a _ s t x
lemma E4:x∈s∩t↔x∈s/\x∈t:=Z4
abbrev Br(h:x∈s):=Zg t h
abbrev Dc(h:x∈t):=Zp s h
abbrev DG(h:F s t):=Zj h
abbrev Ky(h:s⊆t):=Zn h
abbrev C7:=@Yq a _ s t
abbrev EV:=@Zw a _
lemma CJ:x∈insert x s:=Zu x s
lemma Dg{y}:x∈({y,x}:O a):=W3 (Jc x)
lemma JL{u:O a}(h:s⊆t\u):F u s:=disjoint_sdiff_self_right.mono_right h
end
section
variable {n:ℕ} {G:Ah n}
abbrev E5{e}:=@AY n G e
abbrev C8{v u}:=@AT n G v u
abbrev ES{u v}:=@B4 n G u v
lemma FL{e}(a:e∈Bc G):#e=2:=by obtain⟨_,_,rfl,h⟩:=E5.1 a;exact Yr (G.ne_of_adj h)
end
def EU{n}(H:Af n)(r:ℕ):=H.edges.filter (r < ·.card)
def Eu{n}(H:Af n)(b:J):=H.edges.filter (b*n/4<=·.card)
def HX{n}(H:Af n)(r:ℕ)(f:A6 n->Fin n)(c:Fin n):=(EU H r).filter (f ·=c)
def Gf{n}(U:A6 n)(f:Fin n->Cs n):Cs n:={U,I}∪I.biUnion λ c=>{U∪Ai (f c),U\Ai (f c)}
def H2{n}(G:Ah n)(P:A6 n->Prop):Ah n:=⟨λ u v=>G.Adj u v/\¬ P {u,v},⟨λ _ _ h=>⟨h.1.symm,λ p=>h.2 (by rwa[Wf])⟩⟩,⟨λ u h=>G.loopless.irrefl u h.1⟩⟩
lemma IL{n k}{S:Cs n}{f:A6 n->Fin k}(h:AD S k f)(c:Fin k):Dv (S.filter (f ·=c)):=λ _ e _ d a=>by_contra λ b=>h _ (AE e) _ (AE d) a (Zy.1 b) ((Ae.1 e).2.trans (Ae.1 d).2.symm)
lemma KW{a}[Z5 a]{A B:O (O a)}(h:Dv A)(g:Dv B)(f:F (Ai A) (Ai B)):Dv (A∪B):=by
 have c:∀ u∈A,∀ v∈B,F u v:=λ u e v d=>By.2 λ _ h1 h2=>By.1 f (BS.2 ⟨u,e,h1⟩) (BS.2 ⟨v,d,h2⟩);intro _ h1 _ h2 b;rcases Cq.1 h1 with h1 | h1 <;> rcases Cq.1 h2 with h2 | h2
 exacts [h _ h1 _ h2 b,c _ h1 _ h2,(c _ h2 _ h1).symm,g _ h1 _ h2 b]
lemma KB{a}[Z5 a]{k}{C:O a}(e:Fin k ≃ C){P:a->Prop}{Q:Fin k->Prop}[Zs P][Zs Q](h:∀ i,P (e i).1->Q i):#(C.filter P)<=#(I.filter Q):=(J3 (λ i _=>(e i).1) (λ i b=>Ae.2 ⟨(e i).2,(Ae.1 b).2⟩) (λ _ _ _ _ h=>e.injective (Jb h)) (λ c d=>⟨e.symm ⟨c,AE d⟩,Ae.2 ⟨Dd,by simpa using (Ae.1 d).2⟩,by simp⟩)).symm.le.trans (DH λ i b=>Ae.2 ⟨Dd,h i (Ae.1 b).2⟩)
lemma LF{n}(a:2<=n)(U:A6 n)(f:Fin n->Cs n):#(Gf U f)<=3*n:=by
 have:#({U,I}:Cs n)<=2:=(J8 _ _).trans (by simp)
 have:#(I.biUnion λ c=>({U∪Ai (f c),U\Ai (f c)}:Cs n))<=2*n:=W6.trans ((Zl (g:=λ _=>2) λ _ _=>(J8 _ _).trans (by simp)).trans (by simp[Y8]))
 unfold Gf;exact (EV _ _).trans (by omega)
lemma IK{n}(G:Ah n)(P:A6 n->Prop)(v:Fin n)[Zs (P {v,·})]:Aa G v\Aa (H2 G P) v=(Aa G v).filter (P {v,·}):=by ext u;simp only[C9,Ae,C8,H2];tauto
lemma Kt{n}{G:Ah n}{v a c:Fin n}(d:a∈Aa G v)(b:({v,a}:A6 n)={v,c}):a=c:=(Zd.1 (b ▸ (Dg (x:=a)))).elim (λ h=>Zc (by simpa[h] using C8.1 d) (G.loopless.irrefl v)) Z2.1
lemma BU{n}(G:Ah n)(v:Fin n){M:Cs n}(c:Dv M):#((Aa G v).filter λ u=>({v,u}:A6 n)∈M)<=1:=card_le_one.2 λ _ b _ d=>Kt (AE b) <| by_contra λ a=>By.1 (c _ (Ae.1 b).2 _ (Ae.1 d).2 a) CJ CJ
lemma Kx{n k}(G:Ah n)(v:Fin n)(M:Fin k->Cs n)(c:∀ i,Dv (M i)):#((Aa G v).filter λ u=>∃ i,({v,u}:A6 n)∈M i)<=k:=(DH λ _ a=>by have⟨i,b⟩:=(Ae.1 a).2;exact BS.2 ⟨i,Dd,Ae.2 ⟨AE a,b⟩⟩).trans <| W6.trans <| (Zl λ i _=>BU G v (c i)).trans (by simp)
lemma IP{n}{H:Af n}{G:Ah n}{r g f b a e:J}{j i:Cs n}(h:Bv H G r g b e j)(q:g<=f)(c:b<=a)(m:i⊆j):Bv H G r f a e i:=by
 refine⟨h.1,⟨h.2.1.1,λ X l v=>?_⟩,⟨h.2.2.1,λ S T k p o=>?_⟩⟩
 . have d:=h.2.1.2 X (m l) v;exact⟨d.1.trans (by nlinarith [E3 n]),d.2.trans (by nlinarith [E3 n])⟩
 . have:=h.2.2.2 S T k ((Ge c (E3 n)).trans p) ((Ge c (E3 n)).trans o);have:=EB (E3 #S) (E3 #T);nlinarith
lemma LD{n}{H:Af n}{G:Ah n}{r g x e:J}{U:A6 n}{f:Fin n->Cs n}(h:Bv H G r g x e (Gf U f))(v:Fin n) :
 |(Ak G v:J)-r*Ak (HZ H.m4 (B5 H.m4 e)) v|<=g*n:=by simpa[A9] using (h.2.1.2 I (Br Dg) v).1
lemma KX{n a}(H:Af n)(w:Fin n):#((H.m3 w).filter (a < ·.card))*a<=n:=by have h:=H.mg (W:=H.edges.filter (a < ·.card)) C2 (r:=a+1) (λ _ b=>(Ae.1 b).2) w;rw[filter_comm] at h;exact (by simpa[Af.m3] using h : _<=n-1).trans (Nat.sub_le n 1)
lemma KY{n a}(b:0 < a)(H:Af n){C:A6 n}{f:Fin n->Cs n}(d:∀ c∈C,∀ e∈f c,e∈H.edges/\a < #e)(w:Fin n):(#((C.biUnion f).filter (w∈·)):J)<=(1/(a:J))*n:=by
 rw[one_div_mul_eq_div,Zr (by exact_mod_cast b)]
 exact_mod_cast (Nat.mul_le_mul_right a (DH λ _ g=>by have⟨c,i,h⟩:=BS.1 (AE g);exact Ae.2 ⟨Ae.2 ⟨(d c i _ h).1,(Ae.1 g).2⟩,(d c i _ h).2⟩)).trans (KX H w)
lemma Kz{n r1 b k}(m:0 < b)(H:Af n)(M:Fin k->Cs n)(d:∀ i,M i⊆H.edges)(t:∀ i,∀ f∈M i,b < #f)(y:∀ CJ Dg,CJ≠Dg->F (M CJ) (M Dg)){e:A6 n}(x:#e<=r1) :(#(I.filter λ i:Fin k=>(e∩Ai (M i)).Nonempty):J)<=((r1:J)/b)*n:=by
 let S:=I.filter λ i:Fin k=>(e∩Ai (M i)).Nonempty;have a:∀ i∈S,∃ f∈M i,(e∩f).Nonempty:=λ i g=>by have⟨v,q⟩:=(Ae.1 g).2;have⟨f,u,l⟩:=BS.1 (E4.1 q).2;exact⟨f,u,v,E4.2 ⟨(E4.1 q).1,l⟩⟩
 have z:#S<=#(e.biUnion λ w=>(H.m3 w).filter (b < ·.card)):=Bt (λ i=>if h : i∈S then (a i h).choose else ∅)
  (λ i g=>by rw[Zz g];have j:=(a i g).choose_spec;have⟨w,p⟩:=j.2;exact BS.2 ⟨w,(E4.1 p).1,Ae.2 ⟨Ae.2 ⟨d i j.1,(E4.1 p).2⟩,t i _ j.1⟩⟩)
  (λ CJ s Dg r c=>by rw[Zz s,Zz r] at c;by_contra o;exact By.1 (y CJ Dg o) (a CJ s).choose_spec.1 (c ▸ (a Dg r).choose_spec.1))
 rw[div_mul_eq_mul_div,Zr (by exact_mod_cast m)]
 exact_mod_cast (Nat.mul_le_mul_right b (z.trans W6)).trans <| (Jh _ _ _).le.trans <| (Zl λ w _=>KX H w).trans <| by rw[Ys,smul_eq_mul];exact Nat.mul_le_mul_right n x
lemma I0{n}(G:Ah n)(w:Fin n):#((Bc G).filter (w∈·))=A9 G w:=(J3 (λ u _=>({w,u}:A6 n)) (λ _ c=>Ae.2 ⟨ES.2 (C8.1 c),CJ⟩) (λ _ d _ _=>Kt d)
 (λ _ a=>by obtain⟨u,v,rfl,b⟩:=E5.1 (AE a);exact (Zd.1 (Ae.1 a).2).elim (λ h=>⟨v,C8.2 (h ▸ b),h ▸ rfl⟩) λ h=>⟨u,C8.2 ((Z2.1 h) ▸ b.symm),(Z2.1 h) ▸ Wf _ _⟩)).symm
lemma HY{n k}{a:Fin k->A6 n}{U S:A6 n}(h:Gi a U S):#(I.biUnion λ i=>U\a i)<=k:=W6.trans <| (Zl λ i _=>(h.1 i).1).trans (by simp)
lemma Kw{n k}{a:Fin k->A6 n}{U S:A6 n}(h:Gi a U S){w:Fin n}(b:w∈U) :#(I.filter λ i : Fin k=>w∉a i)<=if w∈I.biUnion (λ i=>U\a i) then 1 else 0:=by
 split_ifs with hm;· exact card_le_one.2 λ i e j d=>h.2 w b i j (Ae.1 e).2 (Ae.1 d).2
 . exact Nat.le_zero.2 <| Jf.2 <| IM.2 λ i c=>hm <| BS.2 ⟨i,Dd,C9.2 ⟨b,(Ae.1 c).2⟩⟩
lemma Ly{n}(j:0 < n)(H:Af n)(b:A6 n)(f i:Fin n->Cs n)(m:∀ c∈b,Dv (i c))(l:∀ c∉b,Dv (f c))(d:∀ e∈H.edges\(I\b).biUnion f,∃ c∈b,e∈i c):BQ H.edges n:=F8 j (λ c=>if c∈b then i c else f c) (λ c=>by split_ifs with a;exact m c a;exact l c a) λ e k=>by
 by_cases h : e∈(I\b).biUnion f;· have⟨c,a,g⟩:=BS.1 h;exact⟨c,by rw[if_neg (C3 a)];exact g⟩
 . have⟨c,a,g⟩:=d e (C9.2 ⟨k,h⟩);exact⟨c,by rw[if_pos a];exact g⟩
lemma Lz{n k}(j:0 < n)(H:Af n)(a:A6 n)(l:#a=k)(g:Fin n->Cs n)(h:Fin k->Cs n)(q:∀ i,Dv (h i))(p:∀ c∉a,Dv (g c))(d:∀ e∈H.edges\(I\a).biUnion g,∃ i,e∈h i):BQ H.edges n:=
 let b:Fin k ≃ a:=(a.equivFin.trans (finCongr l)).symm
 Ly j H a g (λ c=>if f : c∈a then h (b.symm ⟨c,f⟩) else ∅) (λ c f=>by rw[Zz f];exact q _) p λ e o=>by have⟨i,m⟩:=d e o;exact⟨(b i).1,(b i).2,by rw[Zz (b i).2,b.symm_apply_apply];exact m⟩
set_option maxHeartbeats 3200000 in
lemma Ku{r1:ℕ}{r ra e g:J}(ag:2<=r1)(ao:0 < r)(a6:r<=1/4)(be:0 < ra)(ce:ra<=r)(a9:0 < e)(a0:e<=1/10000)(a7:0 < g)(al:10*√g<=ra*e/10000) :∃(bc xc:J) (ei:ℕ),0 < bc/\0 < xc/\∀{r0:ℕ} {b x:J},ei<=r0->0 < b->b<=bc->0 < x->x<=xc ->∃ n0:ℕ,∀{n},n0<=n->∀(H:Af n) cl a8 (tA:Bool),
   let f:=HX H r1 cl;let U:=B5 H.m4 e
   AD (EU H r1) n cl->(#a8:J)<=g*n->(∀ h∈H.edges.filter λ h=>r1 < #h/\#h<=r0,cl h∈a8) ->
   (∀ c∈a8,(#(Ai (f c)):J)<=g*n)->(∀ c,c∉a8->(∀ h∈Eu H b,cl h≠c)->(#(Ai (f c)):J)<=b*n) ->
   ((tA=true->(∀ h∈Eu H b,#(f (cl h))=1)/\#((EU H r1).image cl\(a8∪(Eu H b).image cl))<=⌊(1-r)*((n:J)-1)⌋₊)/\(tA=false->∀ c,(∃ h∈Eu H b,cl h=c)->(#(Ai (f c)):J)<=e*n/\¬ Dq (Ai (f c)) U)) ->
  ∀ Rr Ra S,Ra<=Rr->Rr<=H.m4->Bv H Ra ra x x e (Gf U f)->(∀ w∉U,(Ak Rr w:J)<=r*(1-e)*n+x*n) ->S⊆U->((1-10*e)*n < #U->(1-r)*n+5*e*n<=#S) ->
  ∀(sg:Fin n->ℕ),(∀ w∈U,sg w<=(n-3)-H.deg w) ->(∀ w,let d:=(H.sub (H.edges.filter (·.card<=r1)\Bc Rr) (C7.trans C2)).deg w+sg w;(1-r)*((n:J)-1-b*n)<=d/\(d:J)<=(1-r)*((n:J)-1+b*n)) ->
  BQ H.edges n\/
  ∃ q Mp Rf,let Hf:=Bc Rf∪q.biUnion f
   Rf<=Rr/\(∀ c∉q,Dv (Mp c))/\F (Bc Rf) (q.biUnion f)/\Hf=H.edges\(I\q).biUnion Mp/\(tA=true->q.biUnion f=∅)/\
   (∀ c∈q,∀ h∈f c,r0 < #h)/\(∀ c∈q,(#(Ai (f c)):J)<=b*n)/\
   ((r-15*√g)*n<=#q/\(#q:J)<=r*n)/\(∀ w,(#(Aa Rr w\Aa Rf w):J)<=15*√g*n)/\
   (∀ w,#(Hf.filter (w∈·))<=#q)/\#q<=#(I.filter λ w=>#(Hf.filter (w∈·)) < #q)/\((∀ w∈S,H.deg w≠n-1)->∀ w,#(Hf.filter (w∈·))+1<=#q):=by
 have ab:=Q2.2 a7;have ay : 10*√g<=e/10:=(by nlinarith only[al,ce,a6,a9]);have c1:=al.trans (Yk (Ge ce a9.le) (by norm_num))
 have ah:g<=√g:=(by nlinarith only[Jj a7.le,ab,ay,a0]);have du : 2*g<=ra*e/10000:=(by linarith only[ah,al,ab]);have c8 : ra<=1:=(by linarith only[ce,a6])
 have⟨ee,bb,fz,hb,ej,f6⟩:=KJ ag be c8 a9 a0 (by positivity) du
 have⟨ef,g0,ek,fd⟩:=Kg ag be c8 a9 a0 (by positivity) al
 have⟨tr,dz,ax⟩:=ET (min (bb/4) (min (g/10) (r*e/4))) (by positivity);simp only[Jq] at ax
 refine⟨min (bb/4) (5*√g),min (min ee ef) (min (g/10) (min (r*e/100) (ra^2/10000))),max r1 (⌈(r1:J)/tr⌉₊+1),by positivity,by positivity,?_⟩
 intro r0 b x rm cs dl et d1;simp only[Wx] at rm;simp only[Jq] at dl d1;have⟨g2,rt⟩:=rm;have⟨b',e6⟩:=dl;have⟨⟨x1,x2⟩,hxg,hxre,hxra⟩:=d1;have bi:(r1:J)/r0<=tr:=(Ze (J9.2 (by omega))).2 (IN dz (by omega))
 have eg:(1:J)/r0<=r*e/4:=((Yk (by exact_mod_cast (show 1<=r1 by omega)) (by positivity)).trans bi).trans ax.2.2
 have⟨el,ff⟩:=Dj (γ:=3*g/2) be c8 a9 a0 (by positivity) (by linarith only[du,a7]) et hxra
 have⟨m,fc,hm⟩:=ET (min (b*g) (min (b^2) (min (r*e) (min x (min √g (min b (min e (b/(4*r1+1))))))))) (by positivity)
 simp only[Jq] at hm;have⟨er,es,eo,mx,en,mb,me,ep⟩:=hm;have⟨n0,f7⟩:=IJ (max el (max ej (max ek (⌈10000/m⌉₊+100))));refine⟨n0,?_⟩;intro n hn H cl a8 tA f U fl fw fs fu fr bv Rr Ra S bw cx ha ro cu dp sg ez d3;have d6:=f7.trans hn;simp only[Wx] at d6;have⟨ng,nb,nl,d5⟩:=d6;have h0:(100:J)<=n:=(by exact_mod_cast (show 100<=n by omega));have hp : (0 : J) < n:=(by linarith only[h0])
 have mn:∀{u v:J},u<=v->u*n<=v*n:=λ h=>Ge h hp.le;have hm : ∀ t,m<=t->10000<=t*n:=λ t ht=>(IN fc (by omega)).trans (mn ht)
 have sq:=hm _ en;have cm:=hm _ me;have dk:=hm _ mb;have re:=hm _ eo;have rh:(r1:J) < b*n/4:=(by have:=Ge (hm _ ep) (show (0 : J)<=4*r1+1 by positivity);rw[mul_right_comm,div_mul_cancel₀ _ (by positivity)] at this;linarith only[this])
 let Hl:=EU H r1;let Hh:=Eu H b;let Hm:=H.edges.filter (·.card<=r1)\Bc Rr;let Vf:=Gf U f;let D:=⌊(1-r)*((n:J)-1)⌋₊;let D':=⌊10*√g*D⌋₊;have bz:(1-r)*((n:J)-1)=(1-r)*n-1+r:=(by ring);have ae : (1-r)*((n:J)-1)-1 < D/\(D:J)<=(1-r)*((n:J)-1):=⟨Yu _,Wt (by nlinarith only[a6,h0])⟩
 have aa:(1/2:J)*n<=D:=(by nlinarith only[ae.1,a6,h0]);have b9 : (D:J)<=n:=(by nlinarith only[ae.2,ao,h0])
 have c7:(n:J)^(2/3:J)<=D:=by refine We (le_of_pow_le_pow_left₀ (by norm_num : 3≠0) (by positivity) ?_) aa;rw[<- rpow_natCast,<- rpow_mul hp.le,show (2/3 : J)*(3 : ℕ)=2 by norm_num,rpow_two,show ((1/2 : J)*n)^3=(1/8 : J)*n*(n:J)^2 by ring];nlinarith only[h0,Yd (n:J)]
 have an:(10*√g)*D/2<=D'/\(D':J)<=10*√g*D:=⟨by nlinarith only[Yu (10*√g*D),aa,sq,ab],Wt (by positivity)⟩
 have hD':=an.2.trans (Z3 b9 (by positivity))
 have ck:=IL fl;have bp:∀ BU c2,BU≠c2->F (f BU) (f c2):=λ _ _ l=>By.2 λ _ o h2=>l ((Ae.1 o).2.symm.trans (Ae.1 h2).2);have ac:∀ c,f c⊆H.edges:=λ _=>C2.trans C2;have am : ∀ c T,(∀ h∈T,#h<=r1)->F (f c) T:=λ _ _ ex=>By.2 λ h o h2=>by have:=(Ae.1 (AE o)).2;have:=ex h h2;omega
 have ct:U∈Vf:=Br CJ;have cb:I∈Vf:=Br Dg;let Cr:=Hh.image cl\a8;let y : A6 n:=if tA=true then Cr.filter (λ c=>Dq (Ai (f c)) U) else ∅;let Ch:=a8∪(Cr\y);have cr:y⊆Cr:=(by dsimp [y];split_ifs;exact C2;exact Jt _)
 have bo:tA=true->∀ h∈Hh,f (cl h)={h}:=λ hA h l=>LC (Ae.2 ⟨Ae.2 ⟨AE l,by exact_mod_cast Ya rh (Ae.1 l).2⟩,rfl⟩) ((bv.1 hA).1 h l).le
 have cc:#y<=1:=by
  dsimp [y];split_ifs with hA
  .
    refine card_le_one.2 λ _ o _ h2=>?_;obtain⟨e1,a0,rfl⟩:=Z9.1 (BW (AE o));obtain⟨e2,ad,rfl⟩:=Z9.1 (BW (AE h2));have au:=(Ae.1 o).2;have b6:=(Ae.1 h2).2;rw[bo hA e1 a0] at au;rw[bo hA e2 ad] at b6;simp only[Ai,A5,singleton_biUnion,id_eq] at au b6;suffices e1=e2 by rw[this]
    by_contra l;have:=H.linear e1 (AE a0) e2 (AE ad) l;have:=card_union_add_card_inter (e1\U) (e2\U);have:=DH (Wg (J1 (Y6 e1) (Subset.refl U)) (J1 (Y6 e2) (Subset.refl U)));have:=DH (show (e1\U)∩(e2\U)⊆e1∩e2 from λ _ hv=>E4.2 ⟨BW (E4.1 hv).1,BW (E4.1 hv).2⟩);have⟨_,_⟩:=au;have⟨_,_⟩:=b6;omega
  . simp
 have c1':(#y:J)<=1:=(by exact_mod_cast cc)
 have a:(#Ch:J)<=(3*g/2)*n:=by
  have fv:(#Hh:J)<=(g/4)*n:=by
   have di:=H.mm (W:=Hh) C2 (show 0 < b/4 by positivity) (by linarith only[hm _ es,show (b/4)^2*n=b^2*n/16 by ring]) (λ _ l=>by linarith only[(Ae.1 l).2])
   rw[show (2 : J)/(b/4)=8/b by field_simp [cs.ne'];norm_num] at di;exact di.trans ((Ze cs).2 (by linarith only[hm _ er,show (g/4)*n*b=(1/4 : J)*(b*g*n) by ring]))
  have hc':(#Ch:J)<=#a8+#Hh:=(by exact_mod_cast (EV _ _).trans (Nat.add_le_add_left ((DH (C7.trans C7)).trans Yt) _));nlinarith only[hc',fw,fv,a7,hp]
 have d0:=a.trans (mn (show 3*g/2<=3/2*√g by linarith only[ah]))
 have dh:F y Ch:=By.2 λ _ o h2=>(Cq.1 h2).elim (C3 (cr o)) λ hh=>C3 hh o;have d2:y∪Ch=a8∪Hh.image cl:=(by ext c;have h:=@cr c;simp only[Ch,Cr,Cq,C9] at h ⊢;clear*- h;tauto)
 have:#y+#Ch+D+D'<=n:=by
  have aw:10*√g<=r/4:=(by nlinarith only[c1,a0,ao]);have f0 : 100<=r*n:=(by nlinarith only[re,a0,EB ao.le hp.le])
  exact_mod_cast (by linarith only[c1',d0.trans (mn (show 3/2*√g<=r/4 by linarith only[aw,ab])),ae.2,bz,hD'.trans (mn aw),f0,a6] : (#y:J)+#Ch+D+D'<=n)
 have:D+D'<=#(I\(y∪Ch)):=(by have:=GG (y∪Ch);rw[DG dh] at this;omega);let ak:=Hl.image cl\(y∪Ch)
 have⟨Cm,ms,c9,mA⟩:∃ Cm:A6 n,Cm⊆I\(y∪Ch)/\#Cm=D/\(tA=true->ak⊆Cm):=by
  by_cases hA : tA=true
  .
    have hs:ak⊆I\(y∪Ch):=λ c a=>C9.2 ⟨Dd,C3 a⟩;have hl : #ak<=D:=(by dsimp [ak];rw[d2];exact (bv.1 hA).2)
    have:=Ky hs;have⟨Cp,d4,f1⟩:=Yi (show D-#ak<=#((I\(y∪Ch))\ak) by omega)
    exact⟨ak∪Cp,Wg hs (d4.trans C7),by rw[DG (JL d4),f1];omega,λ _=>W4⟩
  . have⟨Cm,hs,a⟩:=Yi (show D<=#(I\(y∪Ch)) by omega);exact⟨Cm,hs,a,λ h=>Zc h hA⟩
 have dm:F (y∪Ch) Cm:=JL ms;let c0:=I\(y∪Ch∪Cm);have⟨Cb,bs,dx⟩:=Yi (show D'<=#c0 by have:=GG (y∪Ch∪Cm);rw[DG dm,DG dh,c9] at this;dsimp [c0];omega)
 let q:=c0\Cb;have db:F (y∪Ch∪Cm) Cb:=JL bs;have bl:y∪Ch∪Cm∪Cb=I\q:=(by ext c;simp only[q,c0,Cq,C9,Z0,Yc];clear*-;tauto);have b5 : F (y∪Ch∪Cm∪Cb) q:=bl ▸ disjoint_sdiff_self_left
 have ey:#q+#y+#Ch+D+D'=n:=(by have:=GG q;rw[<- bl,DG db,DG dm,DG dh,c9,dx] at this;omega)
 have dt:(r-15*√g)*n<=#q/\(#q:J)<=r*n:=by
  have ea:(2:J)<=D':=(by nlinarith only[an.1,aa,sq,ab]);have hsc' : (#q:J)+#y+#Ch+D+D'=n:=(by exact_mod_cast ey)
  exact⟨by linarith only[hsc',c1',d0,ae.2,bz,hD',sq,a6],by linarith only[hsc',ae.1,bz,ea,ao,E3 #y,E3 #Ch]⟩
 have av:∀ c∉y∪Ch,(∀ h∈f c,r0 < #h)/\(#(Ai (f c)):J)<=b*n:=λ c hn=>by rw[d2] at hn;exact⟨λ h l=>by by_contra d9;push Not at d9;exact hn (Br ((Ae.1 l).2 ▸ fs h (Ae.2 ⟨AE (AE l),(Ae.1 (AE l)).2,d9⟩))),fr c (λ h=>hn (Br h)) λ h l bq=>hn (Dc (Z9.2 ⟨h,l,bq⟩))⟩
 have dj:∀ c∉q,c∈y\/c∈Ch\/c∈Cm\/c∈Cb:=λ c a=>by have h:=bl ▸ C9.2 ⟨Dd,a⟩;simp only[Cq] at h;clear*- h;tauto
 have fq:BQ H.edges n\/∃ Md:Cs n,Dv Md/\Md⊆H.edges/\(y=∅->Md=∅)/\(∀ c∈y,f c⊆Md/\∀ h∈Md,h∉f c->#h=2)/\(∀ w,H.deg w=n-1->∀ c∈y,w∈Ai Md)/\(y≠∅->#(I.filter (H.deg ·=n-2)\Ai Md)<=5):=by
  by_cases ba : y=∅
  . exact Or.inr ⟨∅,by simp[Aq],Jt _,λ _=>rfl,λ _ a=>by simp[ba] at a,λ _ _ _ a=>by simp[ba] at a,λ h=>Zc ba h⟩
  .
    have⟨cd,aj⟩:=W0.2 ba;have ec:=LC aj cc;have hA : tA=true:=(by by_contra h;dsimp [y] at aj;simp[h] at aj);obtain⟨ed,cn,rfl⟩:=Z9.1 (BW (cr aj))
    rcases Fo (by omega) H (AE cn) (by exact_mod_cast (by linarith only[(Ae.1 cn).2,dk] : (4 : J)<=#ed)) with ⟨Md,hm,bd,fe,h2,ci,cg⟩ | hC
    . refine Or.inr ⟨Md,hm,bd,λ h=>Zc h ba,λ c a=>?_,λ w hw _ _=>ci w hw,λ _=>cg⟩;rw[ec,Z2] at a;rw[a,bo hA ed cn];exact⟨Wk.2 fe,λ h hf f4=>h2 h hf λ z=>f4 (Z2.2 z)⟩
    . exact Or.inl hC
 rcases fq with hC | ⟨Md,br,fh,fi,dg,ci,cg⟩;· exact Or.inl hC
 let R1:=H2 Ra (·∈Md);have b7:R1<=Ra:=λ _ _ h=>h.1;have c6:Bv H R1 ra (2*x) x e Vf:=by have:=CF (α:=x) ha b7 (λ v=>by rw[IK];exact (Gc (BU Ra v br)).trans (by rw[Wh];linarith only[hm _ mx]));rwa[show x+x=2*x by ring] at this
 let b2:=if y=∅ then ∅ else I.filter (H.deg ·=n-2)\Ai Md;let S1:=S\b2;have e8:#S<=#S1+5:=by have : #b2<=5:=(by dsimp [b2];split_ifs with h;simp;exact cg h);have:=le_card_sdiff b2 S;dsimp [S1];omega
 let kh:=#Ch;let eh:Fin kh ≃ Ch:=Ch.equivFin.symm;let ch:Fin kh->A6 n:=λ i=>Ai (f (eh i).1);have⟨Nh,b3,e4,f5,e3,f3⟩:=ff n kh ng a H R1 Vf S1 ct cb (IP c6 (by linarith only[hxg,a7]) le_rfl Subset.rfl) (C7.trans cu)
  (λ hU=>by have hc' : (#S : J)<=#S1+5:=(by exact_mod_cast e8);linarith only[dp hU,hc',mn (by linarith only[ah,ay,ab] : 3*g/2<=e),mn (by linarith only[a6] : (3/4 : J)<=1-r),cm]) ch
  (λ i=>by
   rcases Cq.1 (eh i).2 with cj | hh;· exact Or.inl ((fu _ cj).trans (by nlinarith only[a7,hp]))
   .
     have hr:=BW hh;refine Or.inr ⟨?_,Dc (BS.2 ⟨(eh i).1,Dd,CJ⟩),Dc (BS.2 ⟨(eh i).1,Dd,Dg⟩),?_⟩
     .
       cases hA : tA;· exact (AC Zq).trans (bv.2 hA _ (Z9.1 (BW hr))).1
       .
         have⟨h,ar,fk⟩:=Z9.1 (BW hr);have co : ch i=h:=(by dsimp [ch];rw[<- fk,bo hA h ar];simp[Ai,A5])
         rw[co];by_cases l : (h∩U).Nonempty
         .
           refine (AC Zq).trans ?_;have⟨w,hw⟩:=l;have⟨ca,hU⟩:=E4.1 hw
           by_cases dv : #h=2;· rw[dv];norm_num;linarith only[cm]
           have hd:F (Aa H.m4 w) h:=By.2 λ u hu ev=>by have ha':=C8.1 hu;have:=H.linear _ ha'.2 h (AE ar) λ z=>dv (z ▸ Yr ha'.1);have:=(Yr ha'.1).symm.trans_le (DH (show ({w,u}:A6 n)⊆{w,u}∩h from Wz (E4.2 ⟨CJ,ca⟩) (Wk.2 (E4.2 ⟨Dg,ev⟩))));omega
           have hc':(Ak H.m4 w:J)+#h<=n:=(by exact_mod_cast (DG hd ▸ KA _));linarith only[hc',(Ae.1 hU).2]
         . rw[not_nonempty_iff_eq_empty.1 l,Jv,Qv];positivity
     .
       cases hA : tA;· exact (bv.2 hA _ (Z9.1 (BW hr))).2
       . intro hd;exact C3 hh (by dsimp [y];rw[if_pos hA];exact Ae.2 ⟨hr,hd⟩))
 have hph':Gi (λ i=>ch i∪Ai (Nh i)) U S1:=Kv e3 f3;let R2:=H2 R1 (λ h=>∃ i:Fin kh,h∈Nh i);have bx:R2<=R1:=λ _ _ h=>h.1;have c5:Bv H R2 ra (2*g) x e Vf:=IP (CF (α:=3*g/2) c6 bx λ v=>by rw[IK];exact (Gc (Kx R1 v Nh λ i=>(b3 i).1)).trans a) (by linarith only[hxg,a7]) le_rfl Subset.rfl
 let Xh:A6 n:=I.biUnion λ i=>U\(ch i∪Ai (Nh i));let S2:=S1\Xh
 have bh:(1-10*e)*n < #U->(D:J)+4*e*n<=#S2:=λ hU=>by
  have:=le_card_sdiff Xh S1;have:=HY hph';have hc' : (#S:J)<=#S2+5+kh:=(by exact_mod_cast (show #S<=#S2+5+kh by dsimp [S2,Xh] at *;omega))
  linarith only[dp hU,hc',a.trans (mn (by linarith only[ah,ay,ab] : 3*g/2<=e/2)),ae.2,bz,a6,cm]
 let em:Fin D ≃ Cm:=(Cm.equivFin.trans (finCongr c9)).symm;let Mi:Fin D->Cs n:=λ i=>f (em i).1;let He:=Hm\Md;have az:He⊆H.edges:=C7.trans (C7.trans C2);let Hs:C5 n:=⟨H.sub He az,sg⟩;have ds:F Hs.base.edges (Bc R2):=By.2 λ _ o h2=>by obtain⟨_,_,rfl,h⟩:=E5.1 h2;exact C3 (BW o) (ES.2 (bw (b7 (bx h))))
 have b8:∀ h∈Hs.base.edges,#h<=r1:=λ _ l=>(Ae.1 (BW (BW l))).2;have dr:∀ i:Fin D,∀ h∈Mi i,r0 < #h:=λ i=>(av _ (DF.1 dm (em i).2)).1;have hMd':∀ CJ Dg:Fin D,CJ≠Dg->F (Mi CJ) (Mi Dg):=λ _ _ l=>bp _ _ λ h=>l (em.injective (Jb h));have⟨Nm,cf,bm,f8,fb,f9,fa,af⟩:=f6 n D nb c7 (II b9) H R2 Vf S2 ct cb (IP c5 le_rfl x1 Subset.rfl) (C7.trans (C7.trans cu))
  (λ fp=>by linarith only[bh (by nlinarith only[fp,a9,hp]),mn (by linarith only[ah,ay,a9] : 2*g<=4*e)]) Hs az ds b8
  (λ w=>by
   let H0:=H.sub Hm (C7.trans C2)
   have:#(H0.m3 w\Hs.base.m3 w)<=1:=card_le_one.2 λ e1 o e2 h2=>by have bm:∀ h∈H0.m3 w\Hs.base.m3 w,h∈Md:=λ h hh=>by_contra λ hn=>C3 hh (Ae.2 ⟨C9.2 ⟨AE (BW hh),hn⟩,(Ae.1 (BW hh)).2⟩);by_contra l;exact By.1 (br e1 (bm e1 o) e2 (bm e2 h2) l) (Ae.1 (BW o)).2 (Ae.1 (BW h2)).2
   have:=Ky (show Hs.base.m3 w⊆H0.m3 w from λ _ l=>Ae.2 ⟨BW (AE l),(Ae.1 l).2⟩);have bu:(Hs.deg w:J)<=((H0.deg w+sg w:ℕ):J):=Gc (by dsimp [C5.deg,Af.deg,Hs] at *;omega)
   have bt:((H0.deg w+sg w:ℕ):J)<=Hs.deg w+1:=(by exact_mod_cast (show H0.deg w+sg w<=Hs.deg w+1 by dsimp [C5.deg,Af.deg,Hs] at *;omega))
   have dw:(1:J)<=(bb/4)*D:=(by nlinarith only[b',aa,hb,dk])
   have dn:(1-r)*(b*n)<=(bb/2)*D:=(by nlinarith only[show b*n<=(bb/2)*D by nlinarith only[b',aa,hb,hp],ao,EB cs.le hp.le])
   exact⟨by linarith only[(d3 w).1,show (1-r)*((n:J)-1-b*n)=(1-r)*((n:J)-1)-(1-r)*(b*n) by ring,bt,ae.2,dn,dw],
    by linarith only[(d3 w).2,show (1-r)*((n:J)-1+b*n)=(1-r)*((n:J)-1)+(1-r)*(b*n) by ring,bu,ae.1,dn,dw]⟩)
  Mi (λ _=>ac _) (λ _=>ck _) hMd' (λ _=>am _ _ b8) (λ _=>am _ _ λ h l=>by rw[FL l];exact ag)
  (λ i=>by nlinarith only[(av _ (DF.1 dm (em i).2)).2,b',aa,hb])
  (λ h l=>by nlinarith only[Kz (by omega) H Mi (λ _=>ac _) dr hMd' (b8 h l),bi.trans ax.1,aa,hb,hp])
  (λ w=>by have h:=Kz (r1:=r1) (by omega) H Mi (λ _=>ac _) dr hMd' (e:={w}) (by rw[Q5];omega);rw[show I.filter (λ i:Fin D=>w∈Ai (Mi i))=I.filter (λ i:Fin D=>({w}∩Ai (Mi i)).Nonempty) by ext i;simp[Finset.Nonempty]];nlinarith only[h,bi.trans ax.1,aa,hb,hp])
 have b0:Gi (λ i=>(Nm i).verts) U S2:=Kv fa af;let R3:=H2 R2 (λ h=>∃ i:Fin D,h∈(Nm i).edges);have cy:R3<=R2:=λ _ _ h=>h.1;have c4:∀ v,(#(Aa R2 v\Aa R3 v):J)<=(2*g)*D:=λ v=>by rw[IK];exact (Gc (Bt (λ u=>({v,u} : A6 n)) (λ _ hu=>by have⟨o,aq⟩:=Ae.1 hu;exact Ae.2 ⟨ES.2 (C8.1 o),CJ,aq⟩) (λ _ o _ _=>Kt (AE o)))).trans (fb v)
 let Xm:A6 n:=I.biUnion λ i=>U\(Nm i).verts;let S3:=S2\Xm;let eb:Fin D' ≃ Cb:=(Cb.equivFin.trans (finCongr dx)).symm;let Mb:Fin D'->Cs n:=λ j=>f (eb j).1;let dy:=He.filter (λ h=>∀ i:Fin D,h∉(Nm i).edges);let Hr:Af n:=H.sub dy (C2.trans az);have cw:∀ h∈Hr.edges,#h<=r1:=λ h l=>b8 h (AE l);have aw : (10*√g)^2=100*g:=(by rw[mul_pow,Jj a7.le];norm_num)
 have hbd':∀ j1 j2:Fin D',j1≠j2->F (Mb j1) (Mb j2):=λ _ _ l=>bp _ _ λ h=>l (eb.injective (Jb h));have⟨Nb,cq,fo,fm,cp,fn,e7⟩:=fd n D D' nl c7 (II b9) an.1 an.2 H R3 S3
  (IP (CF c5 cy λ v=>(c4 v).trans (Z3 b9 (by positivity))) (by linarith only[ah,ab]) x2 (λ _ hX=>(Zd.1 hX).elim (λ h=>h ▸ cb) λ h=>(Z2.1 h) ▸ ct))
  (C7.trans (C7.trans (C7.trans cu)))
  (λ hU=>by have:=le_card_sdiff Xm S2;have:=HY b0;have hc' : (#S2:J)<=#S3+D:=(by exact_mod_cast (show #S2<=#S3+D by dsimp [S3,Xm] at *;omega));nlinarith only[bh hU,hc',ay,a9,hp])
  Mb (λ _=>ac _) (λ _=>ck _) hbd' (λ _=>am _ _ λ h l=>by rw[FL l];exact ag)
  (λ j=>(av _ λ h=>DF.1 db (eb j).2 (Br h)).2.trans (by nlinarith only[e6,hp]))
  Hr (C2.trans az) (By.2 λ _ o h2=>by obtain⟨_,_,rfl,h⟩:=E5.1 h2;exact By.1 ds (AE o) (ES.2 (cy h))) (λ _=>(am _ _ cw).symm) cw
  (λ w=>by have o : (Hr.deg w : J)<=(2*g)*D:=(by unfold Af.deg Af.m3;dsimp [Hr,dy,Af.sub];rw[filter_comm (λ h=>∀ i : Fin D,h∉(Nm i).edges) (w∈·) He];exact f9 w);rw[aw];nlinarith only[o,a7,E3 D])
  (λ h l=>by rw[aw];nlinarith only[Kz (by omega) H Mb (λ _=>ac _) (λ j=>(av _ λ h=>DF.1 db (eb j).2 (Br h)).1) hbd' (cw h l),bi.trans ax.2.1,aa,a7,hp])
 let Mp:Fin n->Cs n:=λ c=>if c∈y then Md else if a : c∈Ch then f c∪Nh (eh.symm ⟨c,a⟩) else if a : c∈Cm then (Nm (em.symm ⟨c,a⟩)).edges else if a : c∈Cb then Nb (eb.symm ⟨c,a⟩) else ∅;let Rf:=H2 Rr (λ h=>∃ c∉q,h∈Mp c);have dq:Rf<=Rr:=λ _ _ h=>h.1;have bj:∀ c∈y,Mp c=Md:=λ c a=>by dsimp [Mp];rw[if_pos a]
 have b1:∀ c (a:c∈Ch),Mp c=f c∪Nh (eh.symm ⟨c,a⟩):=λ c a=>by dsimp [Mp];rw[if_neg (DF.1 dh a),Zz a]
 have hpm':∀ c (a:c∈Cm),Mp c=(Nm (em.symm ⟨c,a⟩)).edges:=λ c a=>by dsimp [Mp];rw[if_neg λ h=>DF.1 dm a (Br h),Jm λ h=>DF.1 dm a (Dc h),Zz a]
 have hpb':∀ c (a:c∈Cb),Mp c=Nb (eb.symm ⟨c,a⟩):=λ c a=>by dsimp [Mp];rw[if_neg λ h=>DF.1 db a (Br (Br h)),Jm λ h=>DF.1 db a (Br (Dc h)),Jm λ h=>DF.1 db a (Dc h),Zz a]
 let st (h:A6 n):ℕ:=if h∈Md then 0 else if ∃ i,h∈Nh i then 1 else if ∃ i,h∈(Nm i).edges then 2 else 3
 have hP:∀ c∉q,Dv (Mp c)/\f c⊆Mp c/\∀ h∈Mp c,h∉f c->h∈H.edges/\#h<=r1/\((c∈y/\st h=0)\/(c∈Ch/\st h=1)\/(c∈Cm/\st h=2)\/(c∈Cb/\st h=3)):=λ c a=>by
  have h2:∀ h∈He∪Bc R2,h∈H.edges/\#h<=r1/\h∉Md/\∀ i,h∉Nh i:=λ h hh=>(Cq.1 hh).elim
   (λ hs=>⟨az hs,b8 h hs,C3 hs,λ i hi=>by obtain⟨_,_,rfl,z⟩:=(b3 i).2 h hi;exact C3 (BW hs) (ES.2 (bw (b7 z)))⟩)
   λ hr=>by obtain⟨_,_,rfl,z⟩:=E5.1 hr;exact⟨(cx (bw (b7 (bx z)))).2,by rw[Yr (R2.ne_of_adj z)];exact ag,(bx z).2,λ i hi=>z.2 ⟨i,hi⟩⟩
  rcases dj c a with hc' | hc' | hc' | hc'
  . rw[bj c hc'];exact⟨br,(dg c hc').1,λ h l hf=>⟨fh l,by rw[(dg c hc').2 h l hf];exact ag,Or.inl ⟨hc',by dsimp [st];rw[if_pos l]⟩⟩⟩
  .
    rw[b1 c hc'];let i:=eh.symm ⟨c,hc'⟩;have co : ch i=Ai (f c):=(by simp[ch,i]);refine⟨KW (ck c) (b3 i).1 (co ▸ e4 i).symm,W4,λ h l hf=>?_⟩
    have o:=(Cq.1 l).resolve_left hf;obtain⟨_,_,rfl,z⟩:=(b3 i).2 h o;exact⟨(cx (bw (b7 z))).2,by rw[Yr (R1.ne_of_adj z)];exact ag,Or.inr <| Or.inl ⟨hc',by dsimp [st];rw[if_neg z.2,if_pos ⟨i,o⟩]⟩⟩
  .
    rw[hpm' c hc'];let i:=em.symm ⟨c,hc'⟩;have d7 : Mi i=f c:=(by simp[Mi,i]);refine⟨(Nm i).isMatch,d7 ▸ (cf i).1,λ h l hf=>?_⟩
    have⟨a1,a2,a3,a4⟩:=h2 h ((cf i).2 (C9.2 ⟨l,d7.symm ▸ hf⟩));exact⟨a1,a2,Or.inr <| Or.inr <| Or.inl ⟨hc',by dsimp [st];rw[if_neg a3,if_neg λ⟨k,hk⟩=>a4 k hk,if_pos ⟨i,l⟩]⟩⟩
  .
    rw[hpb' c hc'];let j:=eb.symm ⟨c,hc'⟩;have d8 : Mb j=f c:=(by simp[Mb,j]);refine⟨(cq j).2,d8 ▸ (cq j).1,λ h l hf=>?_⟩;have h3:=fm j (C9.2 ⟨l,d8.symm ▸ hf⟩)
    have a5:∀ i,h∉(Nm i).edges:=(Cq.1 h3).elim (λ hs=>(Ae.1 hs).2) λ hr=>by obtain⟨_,_,rfl,z⟩:=E5.1 hr;exact λ i hi=>z.2 ⟨i,hi⟩
    have⟨a1,a2,a3,a4⟩:=h2 h <| (Cq.1 h3).elim (λ hs=>Br (AE hs)) λ hr=>by obtain⟨_,_,rfl,z⟩:=E5.1 hr;exact Dc (ES.2 (cy z))
    exact⟨a1,a2,Or.inr <| Or.inr <| Or.inr ⟨hc',by dsimp [st];rw[if_neg a3,if_neg λ⟨k,hk⟩=>a4 k hk,if_neg λ⟨k,hk⟩=>a5 k hk]⟩⟩
 have ft:∀ BU c2,BU∉q->c2∉q->BU≠c2->F (Mp BU) (Mp c2):=λ BU c2 bu bt l=>By.2 λ h a0 ad=>by
  have hf:∀ u v,v∉q->u≠v->h∈Mp v->h∉f u:=λ u v hv eu cp dc=>by by_cases da : h∈f v;exact By.1 (bp u v eu) dc da;have:=((hP v hv).2.2 h cp da).2.1;have:=(Ae.1 (AE dc)).2;omega
  have hn1':=hf BU c2 bt l ad;have hn2':=hf c2 BU bu l.symm a0
  rcases ((hP BU bu).2.2 h a0 hn1').2.2 with ⟨o,s1⟩ | ⟨o,s1⟩ | ⟨o,s1⟩ | ⟨o,s1⟩ <;>
  rcases ((hP c2 bt).2.2 h ad hn2').2.2 with ⟨h2,s2⟩ | ⟨h2,s2⟩ | ⟨h2,s2⟩ | ⟨h2,s2⟩ <;> try exact Zc (s1.symm.trans s2) (by decide)
  . exact l (card_le_one.1 cc _ o _ h2)
  . exact By.1 (f5 _ _ λ z=>l (Z8 Ju (eh.symm.injective z))) ((Cq.1 (b1 BU o ▸ a0)).resolve_left hn1') ((Cq.1 (b1 c2 h2 ▸ ad)).resolve_left hn2')
  . exact By.1 (bm _ _ λ z=>l (Z8 Ju (em.symm.injective z))) (hpm' BU o ▸ a0) (hpm' c2 h2 ▸ ad)
  . exact By.1 (fo _ _ λ z=>l (Z8 Ju (eb.symm.injective z))) (hpb' BU o ▸ a0) (hpb' c2 h2 ▸ ad)
 have cz:Bc Rf∪q.biUnion f=H.edges\(I\q).biUnion Mp:=by
  ext h;simp only[Cq,BS,C9,Z0,Yc];constructor
  .
    rintro (hR|⟨c,a,ai⟩)
    . obtain⟨_,_,rfl,z⟩:=E5.1 hR;exact⟨(cx z.1).2,λ⟨c,a,hm⟩=>z.2 ⟨c,a,hm⟩⟩
    . refine⟨ac c ai,λ⟨c',hc',hm⟩=>?_⟩;by_cases hf : h∈f c';exact By.1 (bp c' c λ z=>hc' (z ▸ a)) hf ai;have:=((hP c' hc').2.2 h hm hf).2.1;have:=(Ae.1 (AE ai)).2;omega
  .
    rintro⟨ar,b4⟩
    by_cases bn : r1 < #h
    . have fj:cl h∈q:=(by by_contra hn;exact b4 ⟨cl h,hn,(hP _ hn).2.1 (Ae.2 ⟨Ae.2 ⟨ar,bn⟩,rfl⟩)⟩);exact Or.inr ⟨cl h,fj,Ae.2 ⟨Ae.2 ⟨ar,bn⟩,rfl⟩⟩
    .
      push Not at bn;by_cases hR : h∈Bc Rr
      . obtain⟨_,_,rfl,z⟩:=E5.1 hR;exact Or.inl (ES.2 ⟨z,λ⟨c,a,hm⟩=>b4 ⟨c,a,hm⟩⟩)
      .
        exfalso;have ew:h∈Hm:=C9.2 ⟨Ae.2 ⟨ar,bn⟩,hR⟩
        by_cases bf : h∈Md;· have⟨cd,aj⟩:=W0.2 (show y≠∅ from λ z=>by simp[fi z] at bf);exact b4 ⟨cd,By.1 b5 (Br (Br (Br aj))),bj cd aj ▸ bf⟩
        .
          by_cases af : ∃ i : Fin D,h∈(Nm i).edges;· have⟨i,hi⟩:=af;exact b4 ⟨(em i).1,By.1 b5 (Br (Dc (em i).2)),by rw[hpm' _ (em i).2,em.symm_apply_apply];exact hi⟩
          . push Not at af;have⟨j,hj⟩:=cp h (Ae.2 ⟨C9.2 ⟨ew,bf⟩,af⟩);exact b4 ⟨(eb j).1,By.1 b5 (Dc (eb j).2),by rw[hpb' _ (eb j).2,eb.symm_apply_apply];exact hj⟩
 have hlo':∀ w,(#(Aa Rr w\Aa Rf w):J)<=15*√g*n:=λ w=>by
  let Ld:=(Aa Rr w).filter λ u=>({w,u}:A6 n)∈Md;let Lh:=(Aa Rr w).filter λ u=>∃ i:Fin kh,({w,u}:A6 n)∈Nh i;let Lm:=Aa R2 w\Aa R3 w;let Lb:=(Aa Rr w).filter λ u=>∃ j:Fin D',({w,u}:A6 n)∈Nb j
  have bd:Aa Rr w\Aa Rf w⊆Ld∪Lh∪Lm∪Lb:=λ u hu=>by
   rw[IK] at hu;have⟨o,c,a,ap⟩:=Ae.1 hu;have hf : ({w,u} : A6 n)∉f c:=λ hf=>by have:=Yr (Rr.ne_of_adj (C8.1 o));have:=(Ae.1 (AE hf)).2;omega
   rcases dj c a with h | h | h | h
   . exact Br (Br (Br (Ae.2 ⟨o,bj c h ▸ ap⟩)))
   . exact Br (Br (Dc (Ae.2 ⟨o,_,(Cq.1 (b1 c h ▸ ap)).resolve_left hf⟩)))
   .
     rw[hpm' c h] at ap;let i:=em.symm ⟨c,h⟩;have e9 : ({w,u} : A6 n)∈Bc R2:=(Cq.1 ((cf i).2 (C9.2 ⟨ap,by simpa[Mi,i] using hf⟩))).elim (λ hs=>Zc (ES.2 (C8.1 o)) (C3 (BW hs))) id
     exact Br (Dc (C9.2 ⟨C8.2 (ES.1 e9),λ h=>(C8.1 h).2 ⟨i,ap⟩⟩))
   . exact Dc (Ae.2 ⟨o,_,hpb' c h ▸ ap⟩)
  have:=BU Rr w br;have:=Kx Rr w Nh λ i=>(b3 i).1;have:=Kx Rr w Nb λ j=>(cq j).2;have:=DH bd;have:=EV (Ld∪Lh∪Lm) Lb;have:=EV (Ld∪Lh) Lm;have:=EV Ld Lh;have hc':(#(Aa Rr w\Aa Rf w):J)<=1+kh+#Lm+D':=(by exact_mod_cast (show #(Aa Rr w\Aa Rf w)<=1+kh+#Lm+D' by dsimp [Ld,Lh,Lb] at *;omega))
  linarith only[hc',d0,(c4 w).trans (by nlinarith only[b9,ah,a7,hp] : (2*g)*D<=2*√g*n),hD',sq]
 let Xb:A6 n:=I.biUnion λ j=>U\Ai (Nb j);let X:A6 n:=Xh∪Xm∪Xb;have bk:Gi (λ j=>Ai (Nb j)) U S3:=Kv fn e7;have xs:X⊆S1:=Wg (Wg (Ww.2 λ i _=>(hph'.1 i).2) (Ww.2 λ i _=>(b0.1 i).2.trans C7)) (Ww.2 λ j _=>(bk.1 j).2.trans (C7.trans C7));let Hf:=Bc Rf∪q.biUnion f;let df w:=#(Hf.filter (w∈·));have dd:∀ c∈q,∀ h∈f c,h∈H.edges/\r0 < #h:=λ c a h l=>⟨ac c l,(av c λ z=>DF.1 b5 a (Br (Br z))).1 h l⟩
 have bg:∀ w,df w<=#q/\((w∉X\/H.deg w≠n-1)->df w+1<=#q):=λ w=>by
  by_cases hU : w∈U
  .
    let P:Fin n->Prop:=λ c=>w∉Ai (Mp c);have:#((I\q).filter P)=#(y.filter P)+#(Ch.filter P)+#(Cm.filter P)+#(Cb.filter P):=(by rw[<- bl,filter_union,DG (db.mono C2 C2),filter_union,DG (dm.mono C2 C2),filter_union,DG (dh.mono C2 C2)])
    have:=(KB eh (P:=P) (Q:=λ i=>w∉ch i∪Ai (Nh i)) λ i hi h=>hi (by have o:=b1 (eh i).1 (eh i).2;rw[eh.symm_apply_apply] at o;rw[o,Ai,A5,union_biUnion];exact h)).trans (Kw hph' hU)
    have : #(Cm.filter P)<=(if w∈Xm then 1 else 0)+sg w:=by
     have o:=KB em (P:=P) (Q:=λ i=>w∉(Nm i).verts\/w∈(Nm i).sVerts) λ i hi=>if hs : w∈(Nm i).sVerts then Or.inr hs else Or.inl λ h=>(Cq.1 h).elim (by dsimp [P] at hi;rwa[hpm' (em i).1 (em i).2,em.symm_apply_apply] at hi) hs
     rw[filter_or] at o;have:=o.trans (EV _ _);have:=Kw b0 hU;have:=f8 w;dsimp [Xm,Hs] at *;omega
    have:=(KB eb (P:=P) (Q:=λ j=>w∉Ai (Nb j)) λ j hj=>by dsimp [P] at hj;rwa[hpb' (eb j).1 (eb j).2,eb.symm_apply_apply] at hj).trans (Kw bk hU)
    have : (if w∈Xh then 1 else 0)+(if w∈Xm then 1 else 0)+(if w∈Xb then 1 else 0)<=if w∈X then 1 else 0:=by have fy:w∈Xm->w∉Xh:=λ h=>C3 (Ww.2 (λ i _=>(b0.1 i).2) h);have h3:w∈Xb->w∉Xh/\w∉Xm:=λ h=>have z:=Ww.2 (λ j _=>(bk.1 j).2) h;⟨C3 (BW z),C3 z⟩;have cj:(w∈Xh\/w∈Xm\/w∈Xb)↔w∈X:=(by simp only[X,Cq];clear*-;tauto);clear*- cj fy h3;by_cases o : w∈Xh <;> by_cases h2 : w∈Xm <;> by_cases g1 : w∈Xb <;> simp_all
    let cv:=(I\q).filter λ c=>w∈Ai (Mp c);have:#cv+#((I\q).filter P)=n-#q:=(by have:=Zo (s:=I\q) (p:=λ c=>w∈Ai (Mp c));have:=GG q;dsimp [cv,P];omega)
    have aq:∀ c∈cv,∃ h∈H.m3 w,h∈Mp c:=λ c a=>by have⟨h,de,ca⟩:=BS.1 (Ae.1 a).2;exact⟨h,Ae.2 ⟨if hf : h∈f c then ac c hf else ((hP c (C3 (AE a))).2.2 h de hf).1,ca⟩,de⟩
    have:#cv<=#(H.m3 w\Hf.filter (w∈·)):=Bt (λ c=>if a : c∈cv then (aq c a).choose else ∅)
     (λ c a=>by rw[Zz a];have hs:=(aq c a).choose_spec;refine C9.2 ⟨hs.1,λ hf=>?_⟩;have o:=AE hf;dsimp [Hf] at o;rw[cz] at o;exact C3 o (BS.2 ⟨c,AE a,hs.2⟩))
     (λ BU o c2 h2 bq=>by rw[Zz o,Zz h2] at bq;by_contra l;exact By.1 (ft BU c2 (C3 (AE o)) (C3 (AE h2)) l) (aq BU o).choose_spec.2 (bq ▸ (aq c2 h2).choose_spec.2))
    have:=Ky (show Hf.filter (w∈·)⊆H.m3 w from λ _ l=>by have⟨o,h2⟩:=Ae.1 l;dsimp [Hf] at o;rw[cz] at o;exact Ae.2 ⟨BW o,h2⟩)
    have hb' : df w+(n-#q)<=H.deg w+#(y.filter P)+(if w∈X then 1 else 0)+sg w:=(by unfold Af.deg;dsimp [df,Xh,Xm,Xb] at *;omega)
    have:=ez w hU;have:=H.ma w;have:#(y.filter P)<=1:=(DH C2).trans cc;have c3:(∀ c∈y,w∈Ai Md)->#(y.filter P)=0:=λ h=>Jf.2 (IM.2 λ c a=>(Ae.1 a).2 (bj c (AE a) ▸ h c (AE a)))
    by_cases au : H.deg w=n-1
    .
      have:=c3 (ci w au);by_cases hM : w∈X <;> simp only[hM,↓reduceIte] at hb'
      . exact⟨by omega,λ h=>h.elim (Zc hM) (Zc au)⟩
      . exact⟨by omega,λ _=>by omega⟩
    .
      by_cases hM : w∈X <;> simp only[hM,↓reduceIte] at hb'
      .
        refine⟨by omega,λ _=>?_⟩;by_cases b6 : H.deg w=n-2;· have:=c3 λ _ a=>by_contra λ d5=>C3 (xs hM) (by dsimp [b2];rw[if_neg (ne_empty_of_mem a)];exact C9.2 ⟨Ae.2 ⟨Dd,b6⟩,d5⟩);omega
        . omega
      . exact⟨by omega,λ _=>by omega⟩
  .
    have fx:(df w:J)<=(Ak Rr w:J)+#((q.biUnion f).filter (w∈·)):=(by exact_mod_cast (show df w<=Ak Rr w+#((q.biUnion f).filter (w∈·)) by dsimp [df,Hf];rw[filter_union];refine (EV _ _).trans (Nat.add_le_add_right ?_ _);rw[I0];exact DH λ _ hu=>C8.2 (dq (C8.1 hu))))
    have e0:df w+1<=#q:=(by exact_mod_cast (by linarith only[fx,ro w hU,(KY (by omega) H dd w).trans (mn eg),dt.1,mn hxre,mn (show 15*√g<=r*e/4 by linarith only[c1,EB ao.le a9.le]),re] : (df w:J)+1<=#q))
    exact⟨by omega,λ _=>e0⟩
 refine Or.inr ⟨q,Mp,Rf,dq,λ c a=>(hP c a).1,By.2 λ h o h2=>by have⟨_,_,ai⟩:=BS.1 h2;have:=FL o;have:=(Ae.1 (AE ai)).2;omega,cz,?_,λ c a h l=>(dd c a h l).2,λ c a=>(av c λ h=>DF.1 b5 a (Br (Br h))).2,dt,hlo',λ w=>(bg w).1,?_,λ f2 w=>(bg w).2 (if hwM:w∈X then Or.inr (f2 w (C7 (xs hwM))) else Or.inl hwM)⟩
 . intro hA;refine IM.2 λ h l=>?_;have⟨c,a,ai⟩:=BS.1 l;have⟨fg,e5⟩:=Ae.1 ai;have hn:c∉y∪Ch∪Cm:=C3 (BW a);exact hn (Dc (mA hA (C9.2 ⟨Z9.2 ⟨h,fg,e5⟩,λ z=>hn (Br z)⟩)))
 . have:=(EV (Xh∪Xm) Xb).trans (Nat.add_le_add_right (EV Xh Xm) _);have:=HY hph';have:=HY b0;have:=HY bk;have:=GG X;have:=KA q;have:=DH (show I\X⊆I.filter λ w=>df w < #q from λ w hw=>Ae.2 ⟨Dd,by have:=(bg w).2 (Or.inl (C3 hw));omega⟩);dsimp [df,Hf,X,Xh,Xm,Xb] at *;omega
set_option maxHeartbeats 3200000 in
lemma erdos_19_large_n :∀ᶠ n in Filter.atTop,∀(V:Type) (C:Erdos19.EFLConfig V n),C.graph.chromaticNumber=n:=by
 let o:J:=1/10000;let r2:J:=1/100000;let g2:J:=(r2*o/200000)^2;have a2:0 < o:=(by positivity);have a3 : 0 < r2:=(by positivity);have b3 : 0 < g2:=(by positivity);have aw : √g2=r2*o/200000:=Qc (by positivity)
 have ax:r2<=1/4:=(by norm_num [r2]);have b4 : o<=1/10000:=(by norm_num [o])
 have⟨d,bx,hd⟩:=ET (min (min (g2^20/2) (1/(10 : J)^10)) (min (r2/100) (o/100))) (by positivity);simp only[Jq] at hd;have⟨⟨es,et⟩,dr2,de2⟩:=hd
 have⟨s0,bm,ck⟩:=IU b3 (by norm_num [g2,r2,o]) bx (le_min es et)
 have⟨r1,j,ay⟩:=ET (min (s0/10) (1/100)) (by positivity);have a1:=ay.trans (Wl _ _);have an : r1<=1/4:=(by linarith only[a1])
 have⟨yo,vo,dm,ex,c8,cj⟩:=FZ (show 0 < r1/4 by positivity) (by linarith only[a1])
 have⟨m,l,ah⟩:=ET (min (1/10000) (min (r1^4/10^7) (min (vo/25) (min ((yo*r1/800)^2) (r1/100))))) (by positivity);simp only[Jq] at ah;have⟨a9,cq,cp,co,am⟩:=ah
 have⟨g1,ak,bt⟩:=ET (min (s0/10) (min g2 (min ((r1*m/200000)^2) (min (((yo/4)^2/15)^2) (min ((yo/30)^2) ((m/100)^2)))))) (by positivity)
 simp only[Jq] at bt;have⟨eo,er,d3,d2,d1,ep⟩:=bt;have au:=H1 (by positivity) d3;have bj:=H1 (by positivity) ep
 have⟨dg,du,l1⟩:=ck bm le_rfl ak eo;have⟨k1,bq⟩:=IJ (max dg (max (⌈1/r1⌉₊+1) (⌈1/r2⌉₊+1)));simp only[Wx] at bq;have⟨bo,f0,ez⟩:=bq;have af:2<=k1:=du.trans bo;have⟨b1,x1,j1,q1,q2,p1⟩:=Ku af j an j le_rfl l a9 ak (by nlinarith only[au,j,l])
 have⟨b2,x2,j2,q3,q4,d4⟩:=Ku (ra:=r1/2) af j an (by positivity) (by linarith only[j]) l a9 ak (by linarith only[au])
 have⟨bB,xB,jB,q5,q6,pB⟩:=Ku af a3 ax a3 le_rfl a2 b4 b3 (by rw[aw];nlinarith only[a3,a2])
 have⟨b,ab,hb⟩:=ET (min (g1/10) (min b1 (min b2 (min bB (min (2*d) (1/100)))))) (by positivity);simp only[Jq] at hb;have⟨eu,cx,cw,cu,cv,bz⟩:=hb
 have⟨dh,dx,l0⟩:=l1 k1 bo ab eu;have⟨k0,br⟩:=IJ (max dh (max j1 (max j2 (max jB (⌈1/(2*d)⌉₊+1)))));simp only[Wx] at br;have⟨bs,dl,dk,di,jD⟩:=br;have jp:0 < k0:=(by have:=dx.trans bs;omega);have dj : (1 : J)/k0<=2*d:=(Ze (by exact_mod_cast jp)).2 (IN (by positivity) (by omega));have⟨db,dv⟩:=l0 k0 bs
 have⟨x,r,hx⟩:=ET (min x1 (min x2 (min xB (min (b/20) (m/100))))) (by positivity);simp only[Jq] at hx;have⟨cb,ca,c9,bk,av⟩:=hx;have ba : x<=1:=av.trans (by linarith only[a9])
 have⟨d7,cf⟩:=CY j (by linarith only[a1]) r ba l;have⟨d6,ce⟩:=CY (show 0 < r1/2 by positivity) (by linarith only[a1]) r ba l
 have⟨d5,dq⟩:=CY a3 (by norm_num [r2]) r ba a2;have⟨dc,cn⟩:=HE j an l cq r av
 have⟨de,bw⟩:=FH af j an l (by linarith only[a9]) ab (by linarith only[bz]) r bk ((W1 _).trans (Gc (by omega)))
 have⟨dd,e0⟩:=FH af a3 ax a2 (by linarith only[b4]) ab (by linarith only[bz]) r bk ((W1 _).trans (Gc (by omega)))
 have⟨da,en⟩:=p1 dl ab cx r cb;have⟨d9,em⟩:=d4 dk ab cw r ca;have⟨d8,hB⟩:=pB di ab cu r c9;have:0 < 1-d:=(by linarith only[de2,show o=1/10000 from rfl])
 have⟨m0,mp,bp⟩:=ET (min s0 (min m (min x (min (b/(4*k1+1)) ((1-d)^2))))) (by positivity);simp only[Jq] at bp;have⟨ms,me,mx,df,md⟩:=bp
 have⟨N0,eb⟩:=IJ (max db (max c8 (max d7 (max d6 (max d5 (max dc (max de (max dd (max da (max d9 (max d8 (⌈100/m0⌉₊+100))))))))))));refine Filter.eventually_atTop.2 ⟨N0,λ n hn V C=>?_⟩;have bn:=eb.trans hn;simp only[Wx] at bn;have⟨n1,n2,n3,n4,n5,n6,n7,n8,n9,nA,nB,nC⟩:=bn;have hp:(0:J) < n:=(J9.2 (by omega));have mn : ∀{u v : J},u<=v->u*n<=v*n:=λ h=>Ge h hp.le
 have aa:∀ t,m0<=t->100<=t*n:=λ t ht=>(IN mp (by omega)).trans (mn ht)
 have cl:(k1:J) < b*n/4:=(by have:=Ge (aa _ df) (show (0 : J)<=4*k1+1 by positivity);rw[mul_right_comm,div_mul_cancel₀ _ (by positivity)] at this;linarith only[this])
 let H:Af n:=Hk C;refine CZ C ?_;let a6:Af n:=H.sub (EU H k1) C2;let G:=H.m4;have az:a6.edges.filter (·.card<=k0)=H.edges.filter λ h=>k1 < #h/\#h<=k0:=(by ext h;simp only[a6,Af.sub,EU,Ae];exact and_assoc)
 have a8:a6.edges.filter (b*(n:J)/4<=·.card)=Eu H b:=(by ext h;simp only[a6,Af.sub,EU,Eu,Ae];exact⟨λ⟨⟨h1,_⟩,h2⟩=>⟨h1,h2⟩,λ⟨h1,h2⟩=>⟨⟨h1,by exact_mod_cast Ya cl h2⟩,h2⟩⟩)
 rcases dv n n1 a6 (λ _ a=>(Ae.1 a).2) with ⟨Q,cQ,ev,c1,cs,ed,eh,e9,ea,e8⟩ | ⟨W,cB,ew,e4,cy,e3,b6,ee,ei,ek,el,ej⟩
 .
  have c0:Q<=n:=II (c1.trans (by nlinarith only[bm,hp]))
  let lQ:Fin Q ↪ Fin n:=⟨Fin.castLE c0,Fin.castLE_injective c0⟩;let cA:A6 n->Fin n:=λ h=>lQ (cQ h);let a7:=ev.map lQ;let fA:=HX H k1 cA;have b7:AD (EU H k1) n cA:=λ m h1 o h2 a cm bf=>cs m h1 o h2 a cm (lQ.injective bf);have al:∀ q:Fin Q,fA (lQ q)=a6.edges.filter (cQ ·=q):=λ q=>by ext h;simp only[fA,HX,a6,Af.sub,Ae,cA,lQ.injective.eq_iff]
  have c5:∀ h∈H.edges.filter λ h=>k1 < #h/\#h<=k0,cA h∈a7:=λ h a=>mem_map.2 ⟨cQ h,e9 h (az.symm ▸ a),rfl⟩;have c6:∀ c∈a7,(#(Ai (fA c)):J)<=g1*n:=λ _ k=>by obtain⟨q,hq,rfl⟩:=mem_map.1 k;rw[al q];exact ea q hq
  have c4:∀ c,c∉a7->(∀ h∈Eu H b,cA h≠c)->(#(Ai (fA c)):J)<=b*n:=λ c bc bb=>by
   by_cases be : ∃ q : Fin Q,lQ q=c;· obtain⟨q,rfl⟩:=be;rw[al q];exact e8 q (λ hq=>bc (mem_map.2 ⟨q,hq,rfl⟩)) λ h a bf=>bb h (a8 ▸ a) (Z8 lQ bf)
   . push Not at be;dsimp [fA,HX];rw[IM.2 λ h a=>be (cQ h) (Ae.1 a).2];simp[Ai,A5];positivity
  have c3:(#a7:J)<=g1*n:=(by rw[card_map];exact eh)
  have hT:(∀ h∈Eu H b,#(fA (cA h))=1)/\#((EU H k1).image cA\(a7∪(Eu H b).image cA))<=⌊(1-r1)*((n:J)-1)⌋₊:=⟨λ h a=>by dsimp [cA];rw[al];exact ed h (a8.symm ▸ a),((DH (C7.trans λ _ k=>by obtain⟨h,_,rfl⟩:=Z9.1 k;exact mem_map.2 ⟨cQ h,Dd,rfl⟩)).trans (by rw[card_map,Y2,Zt])).trans
     (II (by linarith only[c1,Yu ((1-r1)*((n:J)-1)),mn (ay.trans (W9 _ _)),aa _ ms,j,show (1-r1)*((n:J)-1)=(1-r1)*n-1+r1 by ring]))⟩
  let U1:=B5 G m;let c7:=Gf U1 fA;have b9:=LF (by omega) U1 fA
  by_cases hF : LW H r1 m
  .
    have⟨Rh,_,_,hA,hL⟩:=ce n n4 H c7 b9;let Ra:=HZ Rh U1;have⟨Rg,eg,_,ap,ao,e7⟩:=cn n n6 H hF Ra hA.1 hA.2.2 hL (LD hA);let Rr:=Ei Ra Rg;have ai:Rr<=G:=λ _ _ h=>h.elim (λ h1=>(hA.1 h1).1) λ h2=>eg h2
    have⟨sg,ae,ad⟩:=bw n n7 H Rr ai (λ w hw=>(ap w hw).2) (Or.inl λ w=>by
     by_cases z : w∈U1;· exact⟨by linarith only[(ap w z).1,aa _ mx],by nlinarith only[(ap w z).2,show (Ak G w:J)<=n from B8 (Aa G w),j]⟩
     . exact⟨by nlinarith only[(ao w z).1,Yp (r1*Ak G w) ((r1-20*m)*n),r,hp],by linarith only[(ao w z).2,EB (EB j.le l.le) hp.le,show r1*(1-m)*n+x*n=(r1+x)*n-r1*m*n by ring]⟩)
    rcases em nA H cA a7 true b7 c3 c5 c6 c4 ⟨λ _=>hT,by simp⟩ Rr Ra U1 (λ _ _ h=>Or.inl h) ai hA (λ w hw=>(ao w hw).2) Subset.rfl (λ z=>by linarith only[z,mn (by linarith only[am,l] : 15*m<=r1)]) sg ae ad with
     hC|⟨Cf,Mp,Rf,ar,aj,_,a5,bi,_,_,ac,b0,h1,h3,_⟩;· exact hC
    .
      simp only[bi rfl,Jr,I0] at a5 h1 h3;have⟨Mf,ec,_,d0⟩:=cj n #Cf n2 (by nlinarith only[ac.1,bj,am,j,hp]) (KA Cf) Rf h1
       (λ v=>by
        have dw:(r1-20*m)*n-2<=Ak Rr v:=by
         by_cases z : v∈U1;· nlinarith only[(ap v z).1,Z3 (Ae.1 z).2 j.le,show r1*m<=20*m by nlinarith only[a1,l],EB r.le hp.le,hp]
         . linarith only[(ao v z).1,Yj (r1*Ak G v) ((r1-20*m)*n)]
        have hd:(Ak Rr v:J)-Ak Rf v=#(Aa Rr v\Aa Rf v):=(B0 λ _ hu=>C8.2 (ar (C8.1 hu))).symm
        linarith only[hd,dw,b0 v,ac.2,aa _ me,mn (by linarith only[bj,l] : 15*√g1<=m),mn (by linarith only[cp,l] : 22*m<=vo)])
       h3 (by
        have dr:=Co (by positivity) (show 0 < 15*√g1 by positivity) e7 λ v=>by rw[sdiff_eq_empty_iff_subset.2 (λ _ hu=>C8.2 (ar (C8.1 hu))),Jv,add_zero];exact b0 v
        have dy:200*√(m/r1^2)<=yo/4:=(by linarith only[H1 (by positivity : (0 : J)<=yo/800) (show m/r1^2<=(yo/800)^2 from (Ze (Yl j)).2 (by linarith only[co,show (yo/800)^2*r1^2=(yo*r1/800)^2 by ring]))])
        have cd:√(15*√g1)<=yo/4:=H1 (by positivity) (by linarith only[H1 (by positivity) d2])
        have hp':|r1-(#Cf:J)/n|<=yo/2:=Yb.2 ⟨by linarith only[(Ze hp).2 ac.2,dm],by linarith only[(Zr hp).2 ac.1,H1 (by positivity) d1]⟩
        simpa[show 2*(yo/2)=yo by ring] using Dy (BZ dr (by linarith only[dy,cd])) hp')
      exact Lz (by omega) H Cf rfl Mp Mf (λ i=>(ec i).1) aj λ h a=>d0 h (by rw[<- a5] at a;exact a)
  .
    have⟨Rr,ai,a0,hA,_⟩:=cf n n3 H c7 b9;have⟨sg,ae,ad⟩:=bw n n7 H Rr ai (λ w _=>by linarith only[(Yb.1 (a0 w)).2]) (Or.inl λ w=>⟨by linarith only[(Yb.1 (a0 w)).1],by nlinarith only[(Yb.1 (a0 w)).2,show (Ak G w:J)<=n from B8 (Aa G w),j]⟩)
    let f9:=I.filter (A9 G ·=n-1);rcases en n9 H cA a7 true b7 c3 c5 c6 c4 ⟨λ _=>hT,by simp⟩ Rr (HZ Rr U1) (U1\f9) (λ _ _ h=>h.1) ai hA
      (λ w z=>by have ef : (Ak G w : J) < (1-m)*n:=(by by_contra h;push Not at h;exact z (Ae.2 ⟨Dd,h⟩));nlinarith only[(Yb.1 (a0 w)).2,ef,j])
      C7 (λ z=>by have hF' : (#f9 : J) < (r1-15*m)*n:=(by by_contra h;push Not at h;exact hF ⟨z.le,h⟩);have k:=B0 (show f9⊆U1 from λ v hv=>Ae.2 ⟨Dd,by rw[(Ae.1 hv).2,Yf (by omega : 1<=n),Wh];linarith only[aa _ me]⟩);linarith only[z,hF',k]) sg ae ad with
     hC|⟨Cf,Mp,Rf,_,aj,_,a5,bi,_,_,_,_,_,_,h4⟩;· exact hC
    .
      have bg:=h4 λ w hw ey=>C3 hw <| Ae.2 ⟨Dd,by have:=H.mf w;have : ((H.m3 w).filter λ e=>3<=#e).card+H.m6 w=H.deg w:=(by rw[H.mc w,<- Qw (s:=H.m3 w) (p:=λ e=>¬ 3<=#e) (q:=(·.card=2)) λ h a=>by have:=H.card_ge_two h (AE a);omega];exact Zo _);change H.m6 w=n-1;omega⟩
      simp only[bi rfl,Jr,I0] at a5 bg;have:=bg ⟨0,by omega⟩;have⟨p,dt⟩:=CX Rf (D:=#Cf-1) (λ w=>by have:=bg w;omega)
      exact Lz (by omega) H Cf (by omega) Mp (λ i=>(Bc Rf).filter (p ·=i)) (IL dt) aj λ h a=>⟨p h,Ae.2 ⟨by rw[a5];exact a,rfl⟩⟩
 .
  let y:=B5 G o;let G2:=HZ G y;let fB':=HX H k1 cB
  have bh:(#y:J)<=2*d*n:=by
   have e5:∀ h∈W,2 < #h:=λ h a=>by exact_mod_cast (lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw[mul_pow,Jj hp.le];linarith only[aa _ md]) : 2 < (1-d)*√n).trans_le (cy h a).1
   have hd:F W (Bc G):=By.2 λ _ hW hG=>by have:=e5 _ hW;have:=FL hG;omega
   have ci:(Af.m7 W:J)+#(Bc G)<=n.choose 2:=by
    have h:=H.mh (Wg (e4.trans C2) (show Bc G⊆H.edges from λ _ a=>by obtain⟨_,_,rfl,h⟩:=E5.1 a;exact h.2))
    have hg:Af.m7 (Bc G)=#(Bc G):=(Zb rfl (g:=λ _=>1) λ _ a=>by rw[FL a];rfl).trans (by simp)
    rw[Af.m7,Qh hd,<- Af.m7,<- Af.m7,hg] at h;exact_mod_cast h
   have cz:(1-d)*n.choose 2<=Af.m7 W:=(Zr (J9.2 (Nat.choose_pos (by omega)))).1 e3
   have dz:∑ v:Fin n,A9 G v=2*#(Bc G):=by simp_rw [<- I0,Yo];rw[J4];exact (Zb rfl (g:=λ _=>2) λ h a=>by rw[<- Yo];convert FL a;ext;simp).trans (by simp[Y8])
   have e6:(#y:J)*((1-o)*n)<=2*#(Bc G):=(BE (A:=y) (f:=λ v=>(Ak G v:J)) λ _ hv=>(Ae.1 hv).2).trans <| (sum_le_sum_of_subset_of_nonneg (Y6 y) λ _ _ _=>E3 _).trans_eq (by exact_mod_cast dz)
   have h1:(#y:J)*n<=2*(#y*((1-o)*n)):=(by dsimp [o];nlinarith only[E3 #y,hp])
   have h2:2*(#(Bc G):J)<=d*(n:J)^2:=(by nlinarith only[ci,cz,bx,C1 n])
   exact le_of_mul_le_mul_right ((h1.trans (Z3 (e6.trans h2) zero_le_two)).trans_eq (by ring)) hp
  have b8:(#y:J)<=(1-10*o)*n:=bh.trans (mn (by dsimp [o] at de2 ⊢;linarith only[de2]))
  have⟨Rh,_,_,hA,_⟩:=dq n n5 H (Gf y fB') (LF (by omega) y fB');let Rr:=HZ Rh y;have aq : Rr<=G2:=hA.1;have a0 : ∀ v,|(Ak Rr v:J)-r2*Ak G2 v|<=x*n:=LD hA
  have⟨sg,ae,ad⟩:=e0 n n8 H Rr (λ _ _ h=>(aq h).1) (λ w _=>by have bd : (Ak G2 w:J)<=Ak G w:=AC λ _ hu=>C8.2 ((C8 (G:=G2)).1 hu).1;nlinarith only[(Yb.1 (a0 w)).2,bd,a3]) (Or.inr ⟨by norm_num [r2,o],aq,a0⟩)
  rcases hB nB H cB ew false b6 ei (λ h a=>ek h (az.symm ▸ a)) (λ c k=>(el c k).trans (mn er)) (λ c bc bb=>ej c bc λ h a=>bb h (a8 ▸ a))
    ⟨by simp,λ _ c ⟨h,a,hce⟩=>by
     have b5:(#(Ai (fB' c)):J)<=d*n:=ee c ⟨h,a8.symm ▸ a,hce⟩;refine⟨b5.trans (mn (de2.trans (by norm_num [o]))),λ hd=>?_⟩
     have hUc':(1-2*d)*n<=#(I\y):=(by have k:=B0 (Y6 y);rw[Y2,Zt] at k;linarith only[bh,k])
     have hd':3*(#(I\y):J) < 4*#(Ai (fB' c)\y):=(by exact_mod_cast hd.2);linarith only[hd',(AC (C7 (t:=y))).trans b5,hUc',mn (show 10*d<=1 by dsimp [o] at de2;linarith only[de2])]⟩
    Rr Rr ∅ le_rfl (λ _ _ h=>(aq h).1) hA (λ w z=>by have bd : (Ak G2 w : J)<=#y:=AC λ _ hu=>(C8.1 hu).2.resolve_left z;nlinarith only[(Yb.1 (a0 w)).2,bd,b8,a3,EB a2.le hp.le])
    (Jt _) (λ h=>Zc h (not_lt.2 b8)) sg ae ad with
   hC|⟨Cf,Mp,Rf,ar,aj,hdRf,a5,_,hfk0,hfc,ac,_,h1,_,_⟩;· exact hC
  .
    let fb:Fin n->A6 n:=λ w=>Cf.filter λ c=>w∈Ai (fB' c);have bu:=IL b6;have bv:∀ w,#((Cf.biUnion fB').filter (w∈·))=#(fb w):=λ w=>J3 (λ h _=>cB h) (λ h a=>by have⟨c,k,a4⟩:=BS.1 (AE a);rw[(Ae.1 a4).2];exact Ae.2 ⟨k,BS.2 ⟨h,a4,(Ae.1 a).2⟩⟩)
      (λ m h1 o h2 cr=>by have⟨BU,_,ah⟩:=BS.1 (AE h1);have⟨c2,_,ag⟩:=BS.1 (AE h2);have ct : BU=c2:=((Ae.1 ah).2.symm.trans cr).trans (Ae.1 ag).2;subst ct;by_contra a;exact By.1 (bu BU m ah o ag a) (Ae.1 h1).2 (Ae.1 h2).2)
      (λ c k=>by have⟨h,a4,dn⟩:=BS.1 (Ae.1 k).2;exact⟨h,Ae.2 ⟨BS.2 ⟨c,AE k,a4⟩,dn⟩,(Ae.1 a4).2⟩)
    have⟨p,cg,ch,ds⟩:=F7 (by omega) Rf Cf fb y (δ:=2*d) (by positivity)
     (by linarith only[mn (show 14*d<=r2-15*√g2 by rw[aw];dsimp [r2,o] at dr2 ⊢;linarith only[dr2]),ac.1])
     (λ w=>by have h1':=h1 w;rw[filter_union,DG (hdRf.mono C2 C2),I0,bv w] at h1';omega) bh (λ _ _ h=>(aq (ar h)).2)
     (λ w=>by rw[<- bv w];exact (KY jp H (λ c k h a=>⟨AE (AE a),hfk0 c k h a⟩) w).trans (mn dj))
     (λ c k=>by rw[show I.filter (c∈fb ·)=Ai (fB' c) by ext w;simp only[Ae,Z0,Yc,fb,k]];exact (hfc c k).trans (mn cv))
    exact Ly (by omega) H Cf Mp (λ c=>fB' c∪(Bc Rf).filter (p ·=c)) (λ c k=>KW (bu c) (IL ds c) (By.2 λ w bl dp=>by have⟨o,ag,cc⟩:=BS.1 dp;obtain⟨u,v,rfl,ha⟩:=E5.1 (AE ag);have hf:=ch u v ha;rw[(Ae.1 ag).2] at hf;exact (Zd.1 cc).elim (λ h=>hf.1 (Ae.2 ⟨k,h ▸ bl⟩)) λ h=>hf.2 (Ae.2 ⟨k,Z2.1 h ▸ bl⟩)))
     aj λ h a=>(Cq.1 (a5 ▸ a)).elim (λ hR=>⟨p h,cg h hR,Dc (Ae.2 ⟨hR,rfl⟩)⟩) λ hf=>by have⟨c,k,a4⟩:=BS.1 hf;exact⟨c,k,Br a4⟩
end
end E
theorem OMA.solution : type_of% @Erdos19.erdos_19.variants.large_n := E.erdos_19_large_n
